/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    http://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import PNP.Kummer92CardEnumAndTreeCore

/-!
# Kummer's (1992) General Cardinality Theorem (All `n ≥ 1`)

This module proves the general all-`n` Cardinality Theorem of Martin Kummer (1992),
*"A proof of Beigel's cardinality conjecture"*, *The Journal of Symbolic Logic* 57(2):677–681
(June 1992), `doi:10.2307/2275299`, for computable total `n`-cardinality enumerators and
excluders across every `n ≥ 1`, together with the general-`n` r.e. tree dichotomy, monotone
`≤ n`-mind-change limit excluder, and non-uniformity sharpness theorem.

## Proof Architecture

For the general `n ≥ 1` total cardinality theorem (`kummer92_cardinality_theorem` and
`kummer92_cardExclTotal_computable`), we proceed by induction on `n ≥ 1`:

1. **Base case (`n = 1`):** Handled directly by `cardExclTotal_one_computable`.
2. **Inductive step (`n = k + 1 ≥ 2`):** Given a computable `n`-cardinality excluder `excl` for
   `A`, form the computable prefix-closed binary tree `T := exclTree excl (k + 1)` containing `A`
   as an infinite path. Case-split on whether every strictly increasing `k`-tuple `S` avoids at
   least one cardinality `m ≤ k` across all infinite paths of `T`:
   - **Case 1 (Tree avoidance holds):** By König compactness (`konig_compactness_avoidance`),
     every `Nodup` `k`-tuple `S` has an effective height `h` and cardinality `m ≤ k` such that
     every length-`h` string in `T` avoids `bitCard σ (sortList S) = m`. Unbounded computable
     search (`Computable.find`) yields `CardExclTotal k A`, closing by the induction hypothesis.
   - **Case 2 (A full `k`-tuple `F` witnesses all cardinalities `0, …, k`):** There exist a
     strictly increasing `k`-tuple `F` and `k + 1` infinite paths `X₀, …, X_k` in `T` with
     `cardA (X i) F = i`. Partitioning `ℕ \ F` into the `k + 2` computable classes
     `C_m = {z ∉ F | excl (insertSorted z F) = m}` (`0 ≤ m ≤ k + 1`):
     - For `m ≤ k`, every `z ∈ C_m` forces `X_m z = true`, so `excl` never outputs `k + 1` on
       sorted `(k + 1)`-tuples inside `C_m`. Either `A` is identically `true` on `C_m` (hence
       `C_m && A = C_m` is computable), or picking `u ∈ C_m` with `A u = false` and pulling back
       along `enumInfComp` on `C_m \ {u}` produces `CardExclTotal k (A ∘ e)`, closing by IH.
     - For `m = k + 1`, every `z ∈ C_{k+1}` forces `X_k z = false`, so `excl` never outputs `0`
       on sorted `(k + 1)`-tuples inside `C_{k+1}`. Either `A` is identically `false` on
       `C_{k+1}`, or picking `u ∈ C_{k+1}` with `A u = true` and subtracting `1` from the pulled-back
       excluder produces `CardExclTotal k (A ∘ e)`, closing by IH.
     Combining the `k + 2` computable pieces and correcting on the finite set `F` gives
     `Computable A`.

## Honest Scope Notes (Total vs. R.E. Enumerators)

- **Computable total `n`-cardinality enumerators (`CardEnumTotal n A` / `CardExclTotal n A`):**
  Proved in full generality for EVERY `n ≥ 1` and EVERY `A : ℕ → Bool`
  (`kummer92_cardinality_theorem`, `kummer92_cardinality_iff`). Because Beigel's bounded-query
  tree produces a finite list of `≤ 2^k` candidate outputs on every tuple, this yields the full
  all-`k` Beigel Nonspeedup Theorem with zero restrictions on `A` or the oracle `B`.
- **R.E. `n`-cardinality enumerators (`CardEnumRE n A`):**
  Proved in full for `n = 1` (all `A`), `n = 2` (all `A`, Owings 1989), ALL `n ≥ 1` for r.e. and
  co-r.e. sets `A` (covering both the Halting Problem and Peano theoremhood), ALL `n ≥ 1` when
  tree avoidance holds on `reTree enum n`, and ALL `n ≥ 1` when all but finitely many tuples
  enumerate `n` distinct values (`kummer92_re_complete_tuples_computable`), alongside the general
  `≤ n`-mind-change monotone limit excluder (`reMinMissing_mono_and_limit`) and tree dichotomy
  (`kummer92_re_tree_dichotomy`). The unrestricted r.e. case for arbitrary non-r.e., non-co-r.e.
  sets `A` at `n ≥ 3` with infinitely many incomplete tuples is outside this module's scope.
-/

namespace PNP.Kummer92GeneralCardinalityTheoremCore

open Encodable
open PNP.Kummer92CardEnumAndTreeCore

/-! ## Section 1: Effective Tree-Avoidance Search (Case 1 Reduction) -/

/-- Decidable check that code `p = Nat.pair h m` witnesses `m ≤ k`, every coordinate of `S` lies
strictly below `h`, and every length-`h` bitstring `σ` in `T` avoids `bitCard σ S = m`. -/
def treeAvoidsTuple (T : List Bool → Bool) (k : ℕ) (S : List ℕ) (p : ℕ) : Bool :=
  decide (p.unpair.2 ≤ k) &&
    (S.all (fun y => decide (y < p.unpair.1)) &&
      (allBitstrings p.unpair.1).all
        (fun σ => !T σ || !decide (bitCard σ S = p.unpair.2)))

/-- `treeAvoidsTuple T k` is computable on `List ℕ × ℕ` whenever `T` is computable. -/
theorem computable_treeAvoidsTuple {T : List Bool → Bool} (hT : Computable T) (k : ℕ) :
    Computable (fun q : List ℕ × ℕ => treeAvoidsTuple T k q.1 q.2) := by
  have hpack : Computable (fun q : List ℕ × ℕ => Nat.pair (encode q.1) q.2) :=
    (Primrec₂.natPair.to_comp.comp
      (Computable.encode.comp (Computable.fst : Computable (Prod.fst : List ℕ × ℕ → List ℕ)))
      (Computable.snd : Computable (Prod.snd : List ℕ × ℕ → ℕ))).of_eq fun _ => rfl
  have hS_of_z : Computable (fun z : ℕ => (decode (α := List ℕ) z.unpair.1).getD []) :=
    (Computable.option_getD
      (Computable.decode.comp (Computable.fst.comp Computable.unpair))
      (Computable.const ([] : List ℕ))).of_eq fun _ => rfl
  have hh_of_z : Computable (fun z : ℕ => z.unpair.2.unpair.1) :=
    (Computable.fst.comp (Computable.unpair.comp
      (Computable.snd.comp Computable.unpair))).of_eq fun _ => rfl
  have hm_of_z : Computable (fun z : ℕ => z.unpair.2.unpair.2) :=
    (Computable.snd.comp (Computable.unpair.comp
      (Computable.snd.comp Computable.unpair))).of_eq fun _ => rfl
  have hlt_step : Computable (fun r : ℕ × ℕ => decide (r.2 < r.1.unpair.2.unpair.1)) :=
    (computable_lt
      (Computable.snd : Computable (Prod.snd : ℕ × ℕ → ℕ))
      (hh_of_z.comp (Computable.fst : Computable (Prod.fst : ℕ × ℕ → ℕ)))).of_eq fun _ => rfl
  have hallLt_z : Computable (fun z : ℕ =>
      ((decode (α := List ℕ) z.unpair.1).getD []).all
        (fun y => decide (y < z.unpair.2.unpair.1))) :=
    (computable_list_all hS_of_z hlt_step).of_eq fun _ => rfl
  have hS_r : Computable (fun r : ℕ × List Bool => (decode (α := List ℕ) r.1.unpair.1).getD []) :=
    (hS_of_z.comp (Computable.fst : Computable (Prod.fst : ℕ × List Bool → ℕ))).of_eq fun _ => rfl
  have hm_r : Computable (fun r : ℕ × List Bool => r.1.unpair.2.unpair.2) :=
    (hm_of_z.comp (Computable.fst : Computable (Prod.fst : ℕ × List Bool → ℕ))).of_eq fun _ => rfl
  have hbc_r : Computable (fun r : ℕ × List Bool =>
      bitCard r.2 ((decode (α := List ℕ) r.1.unpair.1).getD [])) :=
    (computable_bitCard.comp
      ((Computable.snd : Computable (Prod.snd : ℕ × List Bool → List Bool)).pair hS_r)).of_eq
      fun _ => rfl
  have hT_r : Computable (fun r : ℕ × List Bool => !T r.2) :=
    (computable_bnot (hT.comp
      (Computable.snd : Computable (Prod.snd : ℕ × List Bool → List Bool)))).of_eq fun _ => rfl
  have hcheck_r : Computable (fun r : ℕ × List Bool =>
      !T r.2 || !decide (bitCard r.2 ((decode (α := List ℕ) r.1.unpair.1).getD []) =
        r.1.unpair.2.unpair.2)) :=
    (computable_bor hT_r (computable_bnot (computable_beq hbc_r hm_r))).of_eq fun _ => rfl
  have hallBits_z : Computable (fun z : ℕ => allBitstrings z.unpair.2.unpair.1) :=
    (computable_allBitstrings.comp hh_of_z).of_eq fun _ => rfl
  have hallStr_z : Computable (fun z : ℕ =>
      (allBitstrings z.unpair.2.unpair.1).all
        (fun σ => !T σ || !decide (bitCard σ ((decode (α := List ℕ) z.unpair.1).getD []) =
          z.unpair.2.unpair.2))) :=
    (computable_list_all hallBits_z hcheck_r).of_eq fun _ => rfl
  have hle_z : Computable (fun z : ℕ => decide (z.unpair.2.unpair.2 ≤ k)) :=
    (computable_le hm_of_z (Computable.const k)).of_eq fun _ => rfl
  have hfull_z : Computable (fun z : ℕ =>
      decide (z.unpair.2.unpair.2 ≤ k) &&
        (((decode (α := List ℕ) z.unpair.1).getD []).all
            (fun y => decide (y < z.unpair.2.unpair.1)) &&
          (allBitstrings z.unpair.2.unpair.1).all
            (fun σ => !T σ || !decide (bitCard σ ((decode (α := List ℕ) z.unpair.1).getD []) =
              z.unpair.2.unpair.2)))) :=
    (computable_band hle_z (computable_band hallLt_z hallStr_z)).of_eq fun _ => rfl
  exact (hfull_z.comp hpack).of_eq fun q => by
    simp only [Nat.unpair_pair, encodek, Option.getD_some, treeAvoidsTuple]

/-- Totalized search predicate for Case 1: immediately accepts malformed tuples (length `≠ k` or
duplicate entries) and otherwise tests `treeAvoidsTuple T k (sortList S) p`. -/
def treeAvoidsTupleSafe (T : List Bool → Bool) (k : ℕ) (S : List ℕ) (p : ℕ) : Bool :=
  !(decide (S.length = k) && decide S.Nodup) || treeAvoidsTuple T k (sortList S) p

/-- `treeAvoidsTupleSafe T k` is computable whenever `T` is computable. -/
theorem computable_treeAvoidsTupleSafe {T : List Bool → Bool} (hT : Computable T) (k : ℕ) :
    Computable (fun q : List ℕ × ℕ => treeAvoidsTupleSafe T k q.1 q.2) := by
  have hfst : Computable (Prod.fst : List ℕ × ℕ → List ℕ) := Computable.fst
  have hsnd : Computable (Prod.snd : List ℕ × ℕ → ℕ) := Computable.snd
  have hlen : Computable (fun q : List ℕ × ℕ => decide (q.1.length = k)) :=
    (computable_beq (Computable.list_length.comp hfst) (Computable.const k)).of_eq fun _ => rfl
  have hnd : Computable (fun q : List ℕ × ℕ => decide q.1.Nodup) :=
    (computable_list_nodup.comp hfst).of_eq fun _ => rfl
  have hbad : Computable (fun q : List ℕ × ℕ => !(decide (q.1.length = k) && decide q.1.Nodup)) :=
    (computable_bnot (computable_band hlen hnd)).of_eq fun _ => rfl
  have hsort : Computable (fun q : List ℕ × ℕ => sortList q.1) :=
    (primrec_sortList.to_comp.comp hfst).of_eq fun _ => rfl
  have havoid : Computable (fun q : List ℕ × ℕ => treeAvoidsTuple T k (sortList q.1) q.2) :=
    ((computable_treeAvoidsTuple hT k).comp (hsort.pair hsnd)).of_eq fun _ => rfl
  exact (computable_bor hbad havoid).of_eq fun _ => rfl

/-- **Case 1 Reduction (König Compactness to Lower-Arity Total Excluder):** If `T` is a computable
prefix-closed binary tree containing `A` as an infinite path, and every strictly increasing
`k`-tuple `S` omits at least one cardinality `m ≤ k` across all infinite paths of `T`, then `A`
admits a total computable `k`-cardinality excluder (`CardExclTotal k A`). -/
theorem cardExclTotal_of_tree_avoidance {T : List Bool → Bool} (hT_comp : Computable T)
    (hT_closed : PrefixClosed T) {A : ℕ → Bool} (hA : IsInfPath T A) (k : ℕ)
    (hAvoid : ∀ S : List ℕ, S.length = k → S.Pairwise (· < ·) →
      ∃ m ≤ k, ∀ X : ℕ → Bool, IsInfPath T X → cardA X S ≠ m) :
    CardExclTotal k A := by
  have hex : ∀ S : List ℕ, ∃ p : ℕ, treeAvoidsTupleSafe T k S p = true := by
    intro S
    by_cases hvalid : S.length = k ∧ S.Nodup
    · let S' := sortList S
      have hS'len : S'.length = k := by simp [S', sortList_length, hvalid.1]
      have hS'pw : S'.Pairwise (· < ·) := sortList_pairwise_lt hvalid.2
      rcases hAvoid S' hS'len hS'pw with ⟨m, hmk, hNo⟩
      rcases konig_compactness_avoidance hT_closed S' m hNo with ⟨h, hlt, hall⟩
      refine ⟨Nat.pair h m, ?_⟩
      simp only [treeAvoidsTupleSafe, treeAvoidsTuple, Nat.unpair_pair, Bool.or_eq_true,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
        decide_eq_false_iff_not]
      refine Or.inr ⟨hmk, fun y hy => hlt y hy, fun σ hσ => ?_⟩
      by_cases hTσ : T σ = true
      · exact Or.inr (hall σ hσ hTσ)
      · exact Or.inl (by cases h' : T σ <;> simp_all)
    · refine ⟨0, ?_⟩
      simp only [treeAvoidsTupleSafe, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      exact Or.inl (by tauto)
  let findCode : List ℕ → ℕ := fun S => Nat.find (hex S)
  have hfind_spec : ∀ S, treeAvoidsTupleSafe T k S (findCode S) = true :=
    fun S => Nat.find_spec (hex S)
  have hfind_comp : Computable findCode :=
    Computable.find (P := fun S p => treeAvoidsTupleSafe T k S p = true)
      (Computable.computablePred (p := fun q : List ℕ × ℕ => treeAvoidsTupleSafe T k q.1 q.2 = true)
        ((computable_treeAvoidsTupleSafe hT_comp k).of_eq fun q => by
          cases treeAvoidsTupleSafe T k q.1 q.2 <;> rfl)) hex
  refine ⟨fun S => (findCode S).unpair.2,
    (Computable.snd.comp (Computable.unpair.comp hfind_comp)).of_eq fun _ => rfl, ?_⟩
  intro S hlen hnd
  have hspec := hfind_spec S
  simp only [treeAvoidsTupleSafe, hlen, hnd, decide_true, Bool.and_self, Bool.not_true,
    Bool.false_or, treeAvoidsTuple, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hspec
  rcases hspec with ⟨hmk, hlt, hall⟩
  refine ⟨hmk, ?_⟩
  have hmem : bitPrefix A (findCode S).unpair.1 ∈ allBitstrings (findCode S).unpair.1 :=
    mem_allBitstrings.mpr (bitPrefix_length A _)
  rcases hall (bitPrefix A (findCode S).unpair.1) hmem with hF | hne
  · exact absurd (hA (findCode S).unpair.1) (by rw [hF]; decide)
  · intro heq
    apply hne
    rw [bitCard_bitPrefix A hlt, cardA_perm A (sortList_perm S)]
    exact heq.symm

/-! ## Section 2: Case-2 Computable Partition & Pullback Reduction -/

/-- The `m`-th computable partition class relative to a strictly increasing `k`-tuple `F` and an
excluder `excl`: `z ∉ F` with `excl (insertSorted z F) = m`. -/
def exclPiece (excl : List ℕ → ℕ) (F : List ℕ) (m : ℕ) (z : ℕ) : Bool :=
  !decide (z ∈ F) && decide (excl (insertSorted z F) = m)

/-- Each partition class `exclPiece excl F m` is computable whenever `excl` is computable. -/
theorem computable_exclPiece {excl : List ℕ → ℕ} (hexcl : Computable excl) (F : List ℕ) (m : ℕ) :
    Computable (exclPiece excl F m) := by
  have hnm : Computable (fun z : ℕ => !decide (z ∈ F)) :=
    (computable_bnot (computable_list_mem Computable.id (Computable.const F))).of_eq fun _ => rfl
  have hins : Computable (fun z : ℕ => insertSorted z F) :=
    (computable_insertSorted Computable.id (Computable.const F)).of_eq fun _ => rfl
  have heq : Computable (fun z : ℕ => decide (excl (insertSorted z F) = m)) :=
    (computable_beq (hexcl.comp hins) (Computable.const m)).of_eq fun _ => rfl
  exact (computable_band hnm heq).of_eq fun _ => rfl

/-- On a lower piece (`m ≤ k`), if `X` is an infinite path of `exclTree excl (k + 1)` with
`cardA X F = m`, then `X` must be `true` on every element of `exclPiece excl F m`. -/
theorem path_true_on_lower_piece {excl : List ℕ → ℕ} {k m : ℕ} {F : List ℕ} {X : ℕ → Bool}
    (hFlen : F.length = k) (hFpw : F.Pairwise (· < ·))
    (hX : IsInfPath (exclTree excl (k + 1)) X) (hcardX : cardA X F = m)
    {z : ℕ} (hz : exclPiece excl F m z = true) :
    X z = true := by
  simp only [exclPiece, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hz
  rcases hz with ⟨hnm, hexcl_eq⟩
  have hlen' : (insertSorted z F).length = k + 1 := by rw [insertSorted_length, hFlen]
  have hpw' : (insertSorted z F).Pairwise (· < ·) := insertSorted_pairwise_lt hFpw hnm
  have hne := (isInfPath_exclTree_iff.mp hX) (insertSorted z F) hlen' hpw'
  rw [hexcl_eq, cardA_perm X (insertSorted_perm z F), cardA_cons, hcardX] at hne
  cases hXz : X z with
  | true => rfl
  | false => simp [hXz] at hne

/-- On the top piece (`m = k + 1`), if `X` is an infinite path of `exclTree excl (k + 1)` with
`cardA X F = k`, then `X` must be `false` on every element of `exclPiece excl F (k + 1)`. -/
theorem path_false_on_top_piece {excl : List ℕ → ℕ} {k : ℕ} {F : List ℕ} {X : ℕ → Bool}
    (hFlen : F.length = k) (hFpw : F.Pairwise (· < ·))
    (hX : IsInfPath (exclTree excl (k + 1)) X) (hcardX : cardA X F = k)
    {z : ℕ} (hz : exclPiece excl F (k + 1) z = true) :
    X z = false := by
  simp only [exclPiece, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq] at hz
  rcases hz with ⟨hnm, hexcl_eq⟩
  have hlen' : (insertSorted z F).length = k + 1 := by rw [insertSorted_length, hFlen]
  have hpw' : (insertSorted z F).Pairwise (· < ·) := insertSorted_pairwise_lt hFpw hnm
  have hne := (isInfPath_exclTree_iff.mp hX) (insertSorted z F) hlen' hpw'
  rw [hexcl_eq, cardA_perm X (insertSorted_perm z F), cardA_cons, hcardX] at hne
  cases hXz : X z with
  | false => rfl
  | true =>
    simp only [hXz, ↓reduceIte] at hne
    omega

/-- Pullback of `cardA` along a map `e : ℕ → ℕ`. -/
theorem cardA_comp_map (A : ℕ → Bool) (e : ℕ → ℕ) (ys : List ℕ) :
    cardA (fun i => A (e i)) ys = cardA A (ys.map e) := by
  unfold cardA
  rw [List.filter_map]
  simp [Function.comp_def]

/-- Restriction of `A` to a lower piece `C := exclPiece excl F m` (`m ≤ k`) is computable, given
the induction hypothesis `∀ B, CardExclTotal k B → Computable B`. -/
theorem computable_restrict_lower_piece {excl : List ℕ → ℕ} (hexcl : Computable excl)
    {k : ℕ} {A : ℕ → Bool}
    (hspec : ∀ xs : List ℕ, xs.length = k + 1 → xs.Nodup →
      excl xs ≤ k + 1 ∧ excl xs ≠ cardA A xs)
    {F : List ℕ} (hFlen : F.length = k) (hFpw : F.Pairwise (· < ·))
    {m : ℕ} {X : ℕ → Bool} (hX : IsInfPath (exclTree excl (k + 1)) X) (hcardX : cardA X F = m)
    (ih : ∀ B : ℕ → Bool, CardExclTotal k B → Computable B) :
    Computable (fun z => exclPiece excl F m z && A z) := by
  let C : ℕ → Bool := exclPiece excl F m
  have hC_comp : Computable C := computable_exclPiece hexcl F m
  by_cases hall : ∀ z, C z = true → A z = true
  · exact hC_comp.of_eq fun z => by
      cases hCz : C z with
      | false => simp [C, hCz]
      | true => simp [C, hCz, hall z hCz]
  · push Not at hall
    rcases hall with ⟨u, hCu, hAu_ne⟩
    have hAu : A u = false := by cases h : A u <;> simp_all
    let P : ℕ → Bool := fun z => C z && !decide (z = u)
    have hP_comp : Computable P :=
      (computable_band hC_comp
        (computable_bnot (computable_beq Computable.id (Computable.const u)))).of_eq fun _ => rfl
    have hP_eq : ∀ z, (P z && A z) = (C z && A z) := by
      intro z
      by_cases hzu : z = u
      · subst hzu; simp [P, hAu]
      · simp [P, hzu]
    by_cases hInf : ∀ M, ∃ z ≥ M, P z = true
    · let e : ℕ → ℕ := enumInfComp P hInf
      have he_comp : Computable e := computable_enumInfComp hP_comp hInf
      have he_inj : Function.Injective e := (enumInfComp_strictMono P hInf).injective
      have he_P : ∀ i, P (e i) = true := enumInfComp_mem P hInf
      have he_C : ∀ i, C (e i) = true := fun i => (Bool.and_eq_true _ _ |>.mp (he_P i)).1
      have he_ne_u : ∀ i, e i ≠ u := by
        intro i
        have h := (Bool.and_eq_true _ _ |>.mp (he_P i)).2
        simpa using h
      have hCard_pull : CardExclTotal k (fun i => A (e i)) := by
        let excl' : List ℕ → ℕ := fun ys => excl (sortList (u :: ys.map e))
        have hmap_e : Computable (fun ys : List ℕ => ys.map e) :=
          (computable_list_map Computable.id (he_comp.comp Computable.snd)).of_eq fun _ => rfl
        have hexcl'_comp : Computable excl' :=
          (hexcl.comp (primrec_sortList.to_comp.comp
            (Computable.list_cons.comp (Computable.const u) hmap_e))).of_eq fun _ => rfl
        refine ⟨excl', hexcl'_comp, ?_⟩
        intro ys hys_len hys_nd
        let raw := u :: ys.map e
        have hraw_len : raw.length = k + 1 := by simp [raw, hys_len]
        have hu_nm : u ∉ ys.map e := by
          simp only [List.mem_map, not_exists, not_and]
          intro i _ hi
          exact he_ne_u i hi
        have hraw_nd : raw.Nodup := List.nodup_cons.mpr ⟨hu_nm, hys_nd.map he_inj⟩
        let S' := sortList raw
        have hS'_len : S'.length = k + 1 := by simp [S', sortList_length, hraw_len]
        have hS'_pw : S'.Pairwise (· < ·) := sortList_pairwise_lt hraw_nd
        have hS'_nd : S'.Nodup := hS'_pw.imp fun {a b} h => ne_of_lt h
        have hS'_in_C : ∀ w ∈ S', C w = true := by
          intro w hw
          have hw' : w ∈ raw := (sortList_perm raw).mem_iff.mp hw
          rcases List.mem_cons.mp hw' with rfl | hmem
          · exact hCu
          · rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
            exact he_C i
        have hX_all : ∀ w ∈ S', X w = true := fun w hw =>
          path_true_on_lower_piece hFlen hFpw hX hcardX (hS'_in_C w hw)
        have hX_card : cardA X S' = k + 1 := by
          rw [cardA_eq_length_of_all_true hX_all, hS'_len]
        have hX_ne : cardA X S' ≠ excl S' := (isInfPath_exclTree_iff.mp hX) S' hS'_len hS'_pw
        rcases hspec S' hS'_len hS'_nd with ⟨hle_succ, hneA⟩
        have hle_k : excl S' ≤ k := by omega
        have hcard_eq : cardA (fun i => A (e i)) ys = cardA A S' := by
          rw [cardA_perm A (sortList_perm raw), cardA_cons, hAu]
          simp [cardA_comp_map]
        exact ⟨hle_k, by rw [hcard_eq]; exact hneA⟩
      have hcomp_pull : Computable (fun i => A (e i)) := ih (fun i => A (e i)) hCard_pull
      exact (computable_restrict_of_enumInfComp hP_comp hInf hcomp_pull).of_eq hP_eq
    · push Not at hInf
      rcases hInf with ⟨M, hM⟩
      have hM' : ∀ z ≥ M, P z = false := fun z hz => by
        cases h : P z <;> simp_all
      exact (computable_restrict_of_finite_set (A := A) M hM').of_eq hP_eq

/-- Restriction of `A` to the top piece `C := exclPiece excl F (k + 1)` is computable, given the
induction hypothesis `∀ B, CardExclTotal k B → Computable B`. -/
theorem computable_restrict_top_piece {excl : List ℕ → ℕ} (hexcl : Computable excl)
    {k : ℕ} {A : ℕ → Bool}
    (hspec : ∀ xs : List ℕ, xs.length = k + 1 → xs.Nodup →
      excl xs ≤ k + 1 ∧ excl xs ≠ cardA A xs)
    {F : List ℕ} (hFlen : F.length = k) (hFpw : F.Pairwise (· < ·))
    {X : ℕ → Bool} (hX : IsInfPath (exclTree excl (k + 1)) X) (hcardX : cardA X F = k)
    (ih : ∀ B : ℕ → Bool, CardExclTotal k B → Computable B) :
    Computable (fun z => exclPiece excl F (k + 1) z && A z) := by
  let C : ℕ → Bool := exclPiece excl F (k + 1)
  have hC_comp : Computable C := computable_exclPiece hexcl F (k + 1)
  by_cases hall : ∀ z, C z = true → A z = false
  · exact (Computable.const false).of_eq fun z => by
      cases hCz : C z with
      | false => simp [C, hCz]
      | true => simp [C, hCz, hall z hCz]
  · push Not at hall
    rcases hall with ⟨u, hCu, hAu_ne⟩
    have hAu : A u = true := by cases h : A u <;> simp_all
    let P : ℕ → Bool := fun z => C z && !decide (z = u)
    have hP_comp : Computable P :=
      (computable_band hC_comp
        (computable_bnot (computable_beq Computable.id (Computable.const u)))).of_eq fun _ => rfl
    have hP_diff : ∀ z, z ≠ u → (C z && A z) = (P z && A z) := by
      intro z hzu
      simp [P, hzu]
    by_cases hInf : ∀ M, ∃ z ≥ M, P z = true
    · let e : ℕ → ℕ := enumInfComp P hInf
      have he_comp : Computable e := computable_enumInfComp hP_comp hInf
      have he_inj : Function.Injective e := (enumInfComp_strictMono P hInf).injective
      have he_P : ∀ i, P (e i) = true := enumInfComp_mem P hInf
      have he_C : ∀ i, C (e i) = true := fun i => (Bool.and_eq_true _ _ |>.mp (he_P i)).1
      have he_ne_u : ∀ i, e i ≠ u := by
        intro i
        have h := (Bool.and_eq_true _ _ |>.mp (he_P i)).2
        simpa using h
      have hCard_pull : CardExclTotal k (fun i => A (e i)) := by
        let excl' : List ℕ → ℕ := fun ys => excl (sortList (u :: ys.map e)) - 1
        have hmap_e : Computable (fun ys : List ℕ => ys.map e) :=
          (computable_list_map Computable.id (he_comp.comp Computable.snd)).of_eq fun _ => rfl
        have hexcl'_comp : Computable excl' :=
          (computable_sub
            (hexcl.comp (primrec_sortList.to_comp.comp
              (Computable.list_cons.comp (Computable.const u) hmap_e)))
            (Computable.const 1)).of_eq fun _ => rfl
        refine ⟨excl', hexcl'_comp, ?_⟩
        intro ys hys_len hys_nd
        let raw := u :: ys.map e
        have hraw_len : raw.length = k + 1 := by simp [raw, hys_len]
        have hu_nm : u ∉ ys.map e := by
          simp only [List.mem_map, not_exists, not_and]
          intro i _ hi
          exact he_ne_u i hi
        have hraw_nd : raw.Nodup := List.nodup_cons.mpr ⟨hu_nm, hys_nd.map he_inj⟩
        let S' := sortList raw
        have hS'_len : S'.length = k + 1 := by simp [S', sortList_length, hraw_len]
        have hS'_pw : S'.Pairwise (· < ·) := sortList_pairwise_lt hraw_nd
        have hS'_nd : S'.Nodup := hS'_pw.imp fun {a b} h => ne_of_lt h
        have hS'_in_C : ∀ w ∈ S', C w = true := by
          intro w hw
          have hw' : w ∈ raw := (sortList_perm raw).mem_iff.mp hw
          rcases List.mem_cons.mp hw' with rfl | hmem
          · exact hCu
          · rcases List.mem_map.mp hmem with ⟨i, _, rfl⟩
            exact he_C i
        have hX_all : ∀ w ∈ S', X w = false := fun w hw =>
          path_false_on_top_piece hFlen hFpw hX hcardX (hS'_in_C w hw)
        have hX_card : cardA X S' = 0 := cardA_eq_zero_of_all_false hX_all
        have hX_ne : cardA X S' ≠ excl S' := (isInfPath_exclTree_iff.mp hX) S' hS'_len hS'_pw
        rcases hspec S' hS'_len hS'_nd with ⟨hle_succ, hneA⟩
        have hpos : 1 ≤ excl S' := by omega
        have hcard_eq : cardA A S' = 1 + cardA (fun i => A (e i)) ys := by
          rw [cardA_perm A (sortList_perm raw), cardA_cons, hAu]
          simp [cardA_comp_map]
        refine ⟨by change excl S' - 1 ≤ k; omega, ?_⟩
        change excl S' - 1 ≠ cardA (fun i => A (e i)) ys
        omega
      have hcomp_pull : Computable (fun i => A (e i)) := ih (fun i => A (e i)) hCard_pull
      have hcomp_P : Computable (fun z => P z && A z) :=
        computable_restrict_of_enumInfComp hP_comp hInf hcomp_pull
      exact computable_update_single hcomp_P u hP_diff
    · push Not at hInf
      rcases hInf with ⟨M, hM⟩
      have hM' : ∀ z ≥ M, P z = false := fun z hz => by
        cases h : P z <;> simp_all
      exact computable_update_single (computable_restrict_of_finite_set M hM') u hP_diff

/-- Finite Boolean union of computable predicates `f 0, …, f (r - 1)` is computable. -/
theorem computable_anyBelow_family (f : ℕ → ℕ → Bool) (r : ℕ)
    (hf : ∀ m < r, Computable (f m)) :
    Computable (fun z => anyBelow (fun m => f m z) r) := by
  induction r with
  | zero => exact (Computable.const false).of_eq fun _ => rfl
  | succ j ih =>
    have hprev := ih (fun m hm => hf m (Nat.lt_succ_of_lt hm))
    have hcur := hf j (Nat.lt_succ_self j)
    exact (computable_bor hprev hcur).of_eq fun z => rfl

/-! ## Section 3: Kummer's (1992) General Cardinality Theorem (All `n ≥ 1`) -/

/-- **Kummer's (1992) General Cardinality Theorem (Excluder Form, All `n ≥ 1`):**
For every `n ≥ 1` and every set `A : ℕ → Bool`, if `A` admits a total computable `n`-cardinality
excluder (`CardExclTotal n A`), then `A` is computable. -/
theorem kummer92_cardExclTotal_computable :
    ∀ n : ℕ, 1 ≤ n → ∀ A : ℕ → Bool, CardExclTotal n A → Computable A := by
  intro n
  induction n with
  | zero => intro h0; omega
  | succ k ih =>
    cases k with
    | zero =>
      intro _ A hCard
      exact cardExclTotal_one_computable hCard
    | succ k' =>
      intro _ A hCard
      let k := k' + 1
      have hk_pos : 1 ≤ k := Nat.succ_pos k'
      rcases hCard with ⟨excl, hexcl, hspec⟩
      let T := exclTree excl (k + 1)
      have hT_comp : Computable T := computable_exclTree hexcl (k + 1)
      have hT_closed : PrefixClosed T := exclTree_prefixClosed excl (k + 1)
      have hA_path : IsInfPath T A := isInfPath_exclTree hspec
      by_cases hCase1 :
          ∀ S : List ℕ, S.length = k → S.Pairwise (· < ·) →
            ∃ m ≤ k, ∀ X : ℕ → Bool, IsInfPath T X → cardA X S ≠ m
      · exact ih hk_pos A (cardExclTotal_of_tree_avoidance hT_comp hT_closed hA_path k hCase1)
      · push Not at hCase1
        rcases hCase1 with ⟨F, hFlen, hFpw, hAllCard⟩
        have hpiece_comp : ∀ m < k + 2,
            Computable (fun z => exclPiece excl F m z && A z) := by
          intro m hm
          by_cases hlow : m ≤ k
          · rcases hAllCard m hlow with ⟨Xm, hXm, hcardXm⟩
            exact computable_restrict_lower_piece hexcl hspec hFlen hFpw hXm hcardXm
              (fun B hB => ih hk_pos B hB)
          · have hm_top : m = k + 1 := by omega
            subst hm_top
            rcases hAllCard k (le_refl k) with ⟨Xk, hXk, hcardXk⟩
            exact computable_restrict_top_piece hexcl hspec hFlen hFpw hXk hcardXk
              (fun B hB => ih hk_pos B hB)
        have hunion_comp : Computable (fun z =>
            anyBelow (fun m => exclPiece excl F m z && A z) (k + 2)) :=
          computable_anyBelow_family (fun m z => exclPiece excl F m z && A z) (k + 2) hpiece_comp
        refine computable_of_finite_diff hunion_comp F fun z hz => ?_
        have hins_len : (insertSorted z F).length = k + 1 := by rw [insertSorted_length, hFlen]
        have hins_pw : (insertSorted z F).Pairwise (· < ·) := insertSorted_pairwise_lt hFpw hz
        have hins_nd : (insertSorted z F).Nodup := hins_pw.imp fun {a b} h => ne_of_lt h
        have hm0_le : excl (insertSorted z F) ≤ k + 1 := (hspec _ hins_len hins_nd).1
        apply Bool.eq_iff_iff.mpr
        rw [anyBelow_eq_true]
        constructor
        · intro hAz
          refine ⟨excl (insertSorted z F), by omega, ?_⟩
          simp [exclPiece, hz, hAz]
        · rintro ⟨m, _, hm⟩
          exact (Bool.and_eq_true _ _ |>.mp hm).2

/-- **Kummer's (1992) General Cardinality Theorem (Enumerator Form, All `n ≥ 1`):**
For every `n ≥ 1` and every set `A : ℕ → Bool`, if `A` admits a computable total `n`-cardinality
enumerator (`CardEnumTotal n A`), then `A` is computable. -/
theorem kummer92_cardinality_theorem {n : ℕ} (hn : 1 ≤ n) {A : ℕ → Bool}
    (hCard : CardEnumTotal n A) : Computable A :=
  kummer92_cardExclTotal_computable n hn A ((cardEnumTotal_iff_cardExclTotal n A).mp hCard)

/-- Exact computability characterization via total `n`-cardinality excluders for every `n ≥ 1`. -/
theorem kummer92_cardExclTotal_iff {n : ℕ} (hn : 1 ≤ n) (A : ℕ → Bool) :
    CardExclTotal n A ↔ Computable A :=
  ⟨kummer92_cardExclTotal_computable n hn A, fun hA => cardExclTotal_of_computable hA hn⟩

/-- Exact computability characterization via total `n`-cardinality enumerators for every `n ≥ 1`. -/
theorem kummer92_cardinality_iff {n : ℕ} (hn : 1 ≤ n) (A : ℕ → Bool) :
    CardEnumTotal n A ↔ Computable A :=
  (cardEnumTotal_iff_cardExclTotal n A).trans (kummer92_cardExclTotal_iff hn A)

/-! ## Section 4: R.E. Monotone Limit Excluder, Tree Dichotomy & Complete-Tuple Theorem -/

/-- Stage-`s` finite prefix of values enumerated by `enum xs 0, …, enum xs (s - 1)`. -/
def reEnumPrefix (enum : List ℕ → ℕ → Option ℕ) : ℕ → List ℕ → List ℕ
  | 0, _ => []
  | s + 1, xs =>
    match enum xs s with
    | none => reEnumPrefix enum s xs
    | some v => v :: reEnumPrefix enum s xs

/-- Membership in `reEnumPrefix enum s xs` is equivalent to enumeration at some step `t < s`. -/
theorem mem_reEnumPrefix {enum : List ℕ → ℕ → Option ℕ} {s : ℕ} {xs : List ℕ} {v : ℕ} :
    v ∈ reEnumPrefix enum s xs ↔ ∃ t < s, enum xs t = some v := by
  induction s with
  | zero => simp [reEnumPrefix]
  | succ j ih =>
    simp only [reEnumPrefix]
    cases he : enum xs j with
    | none =>
      rw [ih]
      constructor
      · rintro ⟨t, ht, h⟩; exact ⟨t, Nat.lt_succ_of_lt ht, h⟩
      · rintro ⟨t, ht, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · exact ⟨t, hlt, h⟩
        · rw [he] at h; cases h
    | some w =>
      simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨t, ht, h⟩)
        · exact ⟨j, Nat.lt_succ_self j, he⟩
        · exact ⟨t, Nat.lt_succ_of_lt ht, h⟩
      · rintro ⟨t, ht, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with hlt | rfl
        · exact Or.inr ⟨t, hlt, h⟩
        · rw [he] at h; exact Or.inl (Option.some.inj h).symm

/-- Monotonicity of `reEnumPrefix` in the stage parameter `s`. -/
theorem reEnumPrefix_mono {enum : List ℕ → ℕ → Option ℕ} {s₁ s₂ : ℕ} (hle : s₁ ≤ s₂)
    {xs : List ℕ} {v : ℕ} (hv : v ∈ reEnumPrefix enum s₁ xs) :
    v ∈ reEnumPrefix enum s₂ xs := by
  rcases mem_reEnumPrefix.mp hv with ⟨t, ht, h⟩
  exact mem_reEnumPrefix.mpr ⟨t, lt_of_lt_of_le ht hle, h⟩

/-- Stage-`s` least omitted candidate `reMinMissingStage enum n s xs`: the smallest `m ≤ n` not yet
enumerated by `enum xs` before step `s` (defaulting to `n` if all `0..n` appeared). -/
def reMinMissingStage (enum : List ℕ → ℕ → Option ℕ) (n s : ℕ) (xs : List ℕ) : ℕ :=
  firstOmitted n (reEnumPrefix enum s xs)

/-- `reMinMissingStage` is computable in `(xs, s)` whenever `enum` is computable. -/
theorem computable_reMinMissingStage {enum : List ℕ → ℕ → Option ℕ}
    (henum : Computable (fun p : List ℕ × ℕ => enum p.1 p.2)) (n : ℕ) :
    Computable (fun p : List ℕ × ℕ => reMinMissingStage enum n p.2 p.1) := by
  have hstep : Computable (fun q : (List ℕ × ℕ) × (ℕ × List ℕ) =>
      optElim (enum q.1.1 q.2.1) q.2.2 (fun v => v :: q.2.2)) :=
    (computable_optElim
      (henum.comp
        (((Computable.fst : Computable (Prod.fst : List ℕ × ℕ → List ℕ)).comp
            (Computable.fst : Computable (Prod.fst : (List ℕ × ℕ) × (ℕ × List ℕ) → List ℕ × ℕ))).pair
          (Computable.fst.comp Computable.snd)))
      (Computable.snd.comp Computable.snd)
      (Computable.list_cons.comp Computable.snd
        (Computable.snd.comp (Computable.snd.comp Computable.fst)))).of_eq fun _ => rfl
  have hpref : Computable (fun p : List ℕ × ℕ => reEnumPrefix enum p.2 p.1) := by
    refine (Computable.nat_rec (Computable.snd : Computable (Prod.snd : List ℕ × ℕ → ℕ))
      (Computable.const ([] : List ℕ)) hstep.to₂).of_eq fun p => ?_
    induction p.2 with
    | zero => rfl
    | succ j ih =>
      change optElim (enum p.1 j)
          (Nat.rec ([] : List ℕ) (fun i acc => optElim (enum p.1 i) acc (fun v => v :: acc)) j)
          (fun v => v :: Nat.rec ([] : List ℕ)
            (fun i acc => optElim (enum p.1 i) acc (fun v => v :: acc)) j) =
        reEnumPrefix enum (j + 1) p.1
      rw [ih]
      simp only [reEnumPrefix]
      cases enum p.1 j <;> rfl
  exact ((computable_firstOmitted n).comp hpref).of_eq fun _ => rfl

/-- Helper: for any strictly increasing list `L`, weakening a Boolean filter predicate cannot
increase the head of the filtered list. -/
theorem filter_head_le_of_imp {p₁ p₂ : ℕ → Bool} (himp : ∀ x, p₂ x = true → p₁ x = true) :
    ∀ L : List ℕ, L.Pairwise (· < ·) →
      ∀ a b t₁ t₂, L.filter p₁ = a :: t₁ → L.filter p₂ = b :: t₂ → a ≤ b
  | [], _, _, _, _, _, h1, _ => by simp at h1
  | x :: xs, hpw, a, b, t₁, t₂, h1, h2 => by
    rcases List.pairwise_cons.mp hpw with ⟨hxs_gt, hxs_pw⟩
    cases hp1 : p₁ x with
    | true =>
      simp only [List.filter_cons, hp1, ↓reduceIte] at h1
      have ha : x = a := (List.cons.inj h1).1
      subst ha
      have hb_mem : b ∈ x :: xs := by
        have : b ∈ (x :: xs).filter p₂ := by rw [h2]; simp
        exact (List.mem_filter.mp this).1
      rcases List.mem_cons.mp hb_mem with rfl | hb_xs
      · exact le_refl _
      · exact le_of_lt (hxs_gt b hb_xs)
    | false =>
      have hp2 : p₂ x = false := by
        cases h : p₂ x with
        | false => rfl
        | true => exact absurd (himp x h) (by rw [hp1]; decide)
      simp only [List.filter_cons, hp1, hp2, Bool.false_eq_true, ↓reduceIte] at h1 h2
      exact filter_head_le_of_imp himp xs hxs_pw a b t₁ t₂ h1 h2

/-- Helper: `firstOmitted` is monotone under list inclusion whenever the larger list still omits
some element in `{0, …, n}`. -/
theorem firstOmitted_mono {n : ℕ} {l₁ l₂ : List ℕ}
    (hsub : ∀ v, v ∈ l₁ → v ∈ l₂) (hmiss : ∃ m ≤ n, m ∉ l₂) :
    firstOmitted n l₁ ≤ firstOmitted n l₂ ∧
    firstOmitted n l₂ ≤ n ∧ firstOmitted n l₂ ∉ l₂ := by
  rcases hmiss with ⟨m, hmn, hm⟩
  have hmem2 : m ∈ (List.range (n + 1)).filter (fun v => !decide (v ∈ l₂)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hmn), by simp [hm]⟩
  have hmem1 : m ∈ (List.range (n + 1)).filter (fun v => !decide (v ∈ l₁)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hmn), by
      simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      exact fun h => hm (hsub m h)⟩
  cases hf1 : (List.range (n + 1)).filter (fun v => !decide (v ∈ l₁)) with
  | nil => rw [hf1] at hmem1; simp at hmem1
  | cons a t₁ =>
    cases hf2 : (List.range (n + 1)).filter (fun v => !decide (v ∈ l₂)) with
    | nil => rw [hf2] at hmem2; simp at hmem2
    | cons b t₂ =>
      have hpw : (List.range (n + 1)).Pairwise (· < ·) := List.pairwise_lt_range
      have himp : ∀ x, (!decide (x ∈ l₂)) = true → (!decide (x ∈ l₁)) = true := by
        intro x hx
        simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hx ⊢
        exact fun h => hx (hsub x h)
      have hle : a ≤ b := filter_head_le_of_imp himp (List.range (n + 1)) hpw a b t₁ t₂ hf1 hf2
      have hb_mem : b ∈ (List.range (n + 1)).filter (fun v => !decide (v ∈ l₂)) := by
        rw [hf2]; simp
      rcases List.mem_filter.mp hb_mem with ⟨hb_rng, hb_nm⟩
      have hb_lt : b < n + 1 := List.mem_range.mp hb_rng
      have hb_not : b ∉ l₂ := by simpa using hb_nm
      unfold firstOmitted
      rw [hf1, hf2]
      exact ⟨hle, Nat.lt_succ_iff.mp hb_lt, hb_not⟩

/-- **Monotone `≤ n`-Mind-Change Limit Excluder:** For any r.e. `n`-cardinality enumerator `enum`
of `A`, the computable approximation `s ↦ reMinMissingStage enum n s xs` is monotonically
nondecreasing in `s`, bounded by `n` (hence makes at most `n` mind changes), and stabilizes at
some finite stage `s₀` to a limit value `m ≤ n` with `m ≠ cardA A xs`. -/
theorem reMinMissing_mono_and_limit {enum : List ℕ → ℕ → Option ℕ} {n : ℕ} {A : ℕ → Bool}
    (hspec : ∀ xs : List ℕ, xs.length = n → xs.Nodup →
      (∀ s v, enum xs s = some v → v ≤ n) ∧
      (∃ s, enum xs s = some (cardA A xs)) ∧
      (∃ m ≤ n, ∀ s, enum xs s ≠ some m))
    {xs : List ℕ} (hlen : xs.length = n) (hnd : xs.Nodup) :
    (∀ s₁ s₂, s₁ ≤ s₂ →
      reMinMissingStage enum n s₁ xs ≤ reMinMissingStage enum n s₂ xs) ∧
    (∀ s, reMinMissingStage enum n s xs ≤ n) ∧
    ∃ m ≤ n, m ≠ cardA A xs ∧ ∃ s₀, ∀ s ≥ s₀, reMinMissingStage enum n s xs = m := by
  rcases hspec xs hlen hnd with ⟨_, ⟨sA, hsA⟩, ⟨m_om, hm_om_le, hm_om_miss⟩⟩
  have hmiss : ∀ s, ∃ m ≤ n, m ∉ reEnumPrefix enum s xs := by
    intro s
    refine ⟨m_om, hm_om_le, fun hmem => ?_⟩
    rcases mem_reEnumPrefix.mp hmem with ⟨t, _, ht⟩
    exact hm_om_miss t ht
  have hmono : ∀ s₁ s₂, s₁ ≤ s₂ →
      reMinMissingStage enum n s₁ xs ≤ reMinMissingStage enum n s₂ xs := by
    intro s₁ s₂ hle
    exact (firstOmitted_mono (fun v hv => reEnumPrefix_mono hle hv) (hmiss s₂)).1
  have hbd : ∀ s, reMinMissingStage enum n s xs ≤ n := fun s =>
    (firstOmitted_mono (fun _ h => h) (hmiss s)).2.1
  have hnotmem : ∀ s, reMinMissingStage enum n s xs ∉ reEnumPrefix enum s xs := fun s =>
    (firstOmitted_mono (fun _ h => h) (hmiss s)).2.2
  have hstab : ∃ s₀, ∀ s ≥ s₀,
      reMinMissingStage enum n s xs = reMinMissingStage enum n s₀ xs := by
    have haux : ∀ B : ℕ, (∀ s, reMinMissingStage enum n s xs ≤ B) →
        ∃ s₀, ∀ s ≥ s₀, reMinMissingStage enum n s xs = reMinMissingStage enum n s₀ xs := by
      intro B
      induction B with
      | zero =>
        intro hB
        exact ⟨0, fun s _ => by have h1 := hB s; have h2 := hB 0; omega⟩
      | succ b ihb =>
        intro hB
        by_cases hhit : ∃ s₁, reMinMissingStage enum n s₁ xs = b + 1
        · rcases hhit with ⟨s₁, hs₁⟩
          refine ⟨s₁, fun s hs => ?_⟩
          have h1 := hmono s₁ s hs
          have h2 := hB s
          omega
        · push Not at hhit
          exact ihb (fun s => by have h1 := hB s; have h2 := hhit s; omega)
    exact haux n hbd
  rcases hstab with ⟨s₀, hs₀⟩
  let m := reMinMissingStage enum n s₀ xs
  refine ⟨hmono, hbd, m, hbd s₀, ?_, s₀, hs₀⟩
  intro heq
  let s₁ := max s₀ (sA + 1)
  have hm_eq : reMinMissingStage enum n s₁ xs = m := hs₀ s₁ (le_max_left _ _)
  have hmem : cardA A xs ∈ reEnumPrefix enum s₁ xs :=
    mem_reEnumPrefix.mpr ⟨sA, lt_of_lt_of_le (Nat.lt_succ_self sA) (le_max_right _ _), hsA⟩
  rw [← heq, ← hm_eq] at hmem
  exact hnotmem s₁ hmem

/-- **R.E. Tree-Avoidance Theorem (All `n ≥ 2`):** If `A` has an r.e. `n`-cardinality enumerator
`enum` whose tree `reTree enum n` avoids at least one cardinality on every strictly increasing
`(n - 1)`-tuple, then `A` is computable. -/
theorem kummer92_re_tree_avoidance_computable {enum : List ℕ → ℕ → Option ℕ}
    (henum : Computable (fun p : List ℕ × ℕ => enum p.1 p.2))
    {k : ℕ} (hk : 1 ≤ k) {A : ℕ → Bool}
    (hspec : ∀ xs : List ℕ, xs.length = k + 1 → xs.Nodup →
      (∀ s v, enum xs s = some v → v ≤ k + 1) ∧
      (∃ s, enum xs s = some (cardA A xs)) ∧
      (∃ m ≤ k + 1, ∀ s, enum xs s ≠ some m))
    (hAvoid : ∀ S : List ℕ, S.length = k → S.Pairwise (· < ·) →
      ∃ m ≤ k, ∀ X : ℕ → Bool, IsInfPath (reTree enum (k + 1)) X → cardA X S ≠ m) :
    Computable A :=
  kummer92_cardExclTotal_computable k hk A
    (cardExclTotal_of_tree_avoidance (computable_reTree henum (k + 1))
      (reTree_prefixClosed enum (k + 1)) (isInfPath_reTree hspec) k hAvoid)

/-- **General All-`n` R.E. Tree Dichotomy:** For every `n = k + 1 ≥ 2` and every r.e.
`n`-cardinality enumerator `enum` of `A`, EITHER `A` is computable (via König compactness on
`reTree enum n`), OR there exist a strictly increasing `k`-tuple `F` and `k + 1` infinite paths
`X₀, …, X_k` in `reTree enum n` realizing every cardinality `0, …, k` on `F`, such that every
`z ∉ F` whose extension `insertSorted z F` enumerates all `k + 1` values other than `m` forces
`X_m z = true` (for `m ≤ k`) and `X_k z = false` (for `m = k + 1`). -/
theorem kummer92_re_tree_dichotomy {enum : List ℕ → ℕ → Option ℕ}
    (henum : Computable (fun p : List ℕ × ℕ => enum p.1 p.2))
    {k : ℕ} (hk : 1 ≤ k) {A : ℕ → Bool}
    (hspec : ∀ xs : List ℕ, xs.length = k + 1 → xs.Nodup →
      (∀ s v, enum xs s = some v → v ≤ k + 1) ∧
      (∃ s, enum xs s = some (cardA A xs)) ∧
      (∃ m ≤ k + 1, ∀ s, enum xs s ≠ some m)) :
    Computable A ∨
    ∃ F : List ℕ, F.length = k ∧ F.Pairwise (· < ·) ∧
      ∃ X : ℕ → (ℕ → Bool),
        (∀ i ≤ k, IsInfPath (reTree enum (k + 1)) (X i) ∧ cardA (X i) F = i) ∧
        (∀ z, z ∉ F → ∀ m ≤ k,
          (∀ v ≤ k + 1, v ≠ m → ∃ s, enum (insertSorted z F) s = some v) →
          X m z = true) ∧
        (∀ z, z ∉ F →
          (∀ v ≤ k + 1, v ≠ k + 1 → ∃ s, enum (insertSorted z F) s = some v) →
          X k z = false) := by
  by_cases hAvoid :
      ∀ S : List ℕ, S.length = k → S.Pairwise (· < ·) →
        ∃ m ≤ k, ∀ X : ℕ → Bool, IsInfPath (reTree enum (k + 1)) X → cardA X S ≠ m
  · exact Or.inl (kummer92_re_tree_avoidance_computable henum hk hspec hAvoid)
  · right
    push Not at hAvoid
    rcases hAvoid with ⟨F, hFlen, hFpw, hAll⟩
    let X : ℕ → (ℕ → Bool) := fun i =>
      if h : i ≤ k then Classical.choose (hAll i h) else fun _ => false
    have hX : ∀ i ≤ k, IsInfPath (reTree enum (k + 1)) (X i) ∧ cardA (X i) F = i := by
      intro i hi
      simp only [X, hi, ↓reduceDIte]
      exact Classical.choose_spec (hAll i hi)
    refine ⟨F, hFlen, hFpw, X, hX, ?_, ?_⟩
    · intro z hnm m hm hallv
      have hlen' : (insertSorted z F).length = k + 1 := by rw [insertSorted_length, hFlen]
      have hpw' : (insertSorted z F).Pairwise (· < ·) := insertSorted_pairwise_lt hFpw hnm
      have hforb := (isInfPath_reTree_iff.mp (hX m hm).1) (insertSorted z F) hlen' hpw' m
        (by omega) hallv
      rw [cardA_perm (X m) (insertSorted_perm z F), cardA_cons, (hX m hm).2] at hforb
      cases hXz : X m z with
      | true => rfl
      | false => simp [hXz] at hforb
    · intro z hnm hallv
      have hlen' : (insertSorted z F).length = k + 1 := by rw [insertSorted_length, hFlen]
      have hpw' : (insertSorted z F).Pairwise (· < ·) := insertSorted_pairwise_lt hFpw hnm
      have hforb := (isInfPath_reTree_iff.mp (hX k (le_refl k)).1) (insertSorted z F) hlen' hpw'
        (k + 1) (le_refl _) hallv
      rw [cardA_perm (X k) (insertSorted_perm z F), cardA_cons, (hX k (le_refl k)).2] at hforb
      cases hXz : X k z with
      | false => rfl
      | true =>
        simp only [hXz, ↓reduceIte] at hforb
        omega

/-- Decidable check that code `p = Nat.pair b m` witnesses `m ≤ n` and `enum S` has enumerated all
other values `v ∈ {0, …, n} \ {m}` before step `b`. -/
def enumCompleteWitness (enum : List ℕ → ℕ → Option ℕ) (n : ℕ) (S : List ℕ) (p : ℕ) : Bool :=
  decide (p.unpair.2 ≤ n) &&
    enumExcludesBy enum n S p.unpair.1 p.unpair.2

/-- `enumCompleteWitness` is computable whenever `enum` is computable. -/
theorem computable_enumCompleteWitness {enum : List ℕ → ℕ → Option ℕ}
    (henum : Computable (fun p : List ℕ × ℕ => enum p.1 p.2)) (n : ℕ) :
    Computable (fun q : List ℕ × ℕ => enumCompleteWitness enum n q.1 q.2) := by
  have hm : Computable (fun q : List ℕ × ℕ => q.2.unpair.2) :=
    (Computable.snd.comp (Computable.unpair.comp
      (Computable.snd : Computable (Prod.snd : List ℕ × ℕ → ℕ)))).of_eq fun _ => rfl
  have hle : Computable (fun q : List ℕ × ℕ => decide (q.2.unpair.2 ≤ n)) :=
    (computable_le hm (Computable.const n)).of_eq fun _ => rfl
  have hpack : Computable (fun q : List ℕ × ℕ => (q.1, q.2)) := Computable.id
  have hexcl := (computable_enumExcludesBy_packed henum n).comp hpack
  exact (computable_band hle hexcl).of_eq fun q => by
    simp [enumCompleteWitness]

/-- **Complete-Tuple R.E. Cardinality Theorem (All `n ≥ 1`):** If `A` admits an r.e.
`n`-cardinality enumerator `enum` that enumerates all `n` values other than a single omitted value
on every `Nodup` `n`-tuple `xs` whose entries are all `≥ M`, then `A` is computable. -/
theorem kummer92_re_complete_tuples_computable {n : ℕ} (hn : 1 ≤ n) {A : ℕ → Bool}
    {enum : List ℕ → ℕ → Option ℕ}
    (henum : Computable (fun p : List ℕ × ℕ => enum p.1 p.2))
    (hspec : ∀ xs : List ℕ, xs.length = n → xs.Nodup →
      (∀ s v, enum xs s = some v → v ≤ n) ∧
      (∃ s, enum xs s = some (cardA A xs)) ∧
      (∃ m ≤ n, ∀ s, enum xs s ≠ some m))
    (M : ℕ)
    (hComp : ∀ xs : List ℕ, xs.length = n → xs.Nodup → (∀ x ∈ xs, M ≤ x) →
      ∃ m ≤ n, ∀ v ≤ n, v ≠ m → ∃ s, enum xs s = some v) :
    Computable A := by
  let shift : ℕ → ℕ := fun x => x + M
  have hshift_comp : Computable shift :=
    (computable_add Computable.id (Computable.const M)).of_eq fun _ => rfl
  have hshift_inj : Function.Injective shift := fun a b h => by dsimp [shift] at h; omega
  let A' : ℕ → Bool := fun x => A (x + M)
  let hvalid_pred : List ℕ × ℕ → Bool := fun q =>
    !(decide (q.1.length = n) && decide q.1.Nodup) ||
      enumCompleteWitness enum n (q.1.map shift) q.2
  have hmapShift : Computable (fun l : List ℕ => l.map shift) :=
    (computable_list_map Computable.id (hshift_comp.comp Computable.snd)).of_eq fun _ => rfl
  have hvalid_comp : Computable hvalid_pred := by
    have hfst : Computable (Prod.fst : List ℕ × ℕ → List ℕ) := Computable.fst
    have hsnd : Computable (Prod.snd : List ℕ × ℕ → ℕ) := Computable.snd
    have hbad : Computable (fun q : List ℕ × ℕ =>
        !(decide (q.1.length = n) && decide q.1.Nodup)) :=
      (computable_bnot (computable_band
        (computable_beq (Computable.list_length.comp hfst) (Computable.const n))
        (computable_list_nodup.comp hfst))).of_eq fun _ => rfl
    have hw : Computable (fun q : List ℕ × ℕ =>
        enumCompleteWitness enum n (q.1.map shift) q.2) :=
      ((computable_enumCompleteWitness henum n).comp
        ((hmapShift.comp hfst).pair hsnd)).of_eq fun _ => rfl
    exact (computable_bor hbad hw).of_eq fun _ => rfl
  have hex : ∀ xs : List ℕ, ∃ p : ℕ, hvalid_pred (xs, p) = true := by
    intro xs
    by_cases hv : xs.length = n ∧ xs.Nodup
    · let ys := xs.map shift
      have hylen : ys.length = n := by simp [ys, hv.1]
      have hynd : ys.Nodup := hv.2.map hshift_inj
      have hyge : ∀ y ∈ ys, M ≤ y := by
        intro y hy
        rcases List.mem_map.mp hy with ⟨x, _, rfl⟩
        dsimp [shift]; omega
      rcases hComp ys hylen hynd hyge with ⟨m, hmn, hallv⟩
      have hexB : ∀ k ≤ n + 1, ∃ B, ∀ v < k, v ≠ m → ∃ s < B, enum ys s = some v := by
        intro k
        induction k with
        | zero => intro _; exact ⟨0, fun _ h => by omega⟩
        | succ j ihj =>
          intro hj
          rcases ihj (by omega) with ⟨B₁, hB₁⟩
          by_cases hjm : j = m
          · refine ⟨B₁, fun v hv hvm => hB₁ v (by omega) hvm⟩
          · rcases hallv j (by omega) hjm with ⟨s, hs⟩
            refine ⟨max B₁ (s + 1), fun v hv hvm => ?_⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | rfl
            · rcases hB₁ v hlt hvm with ⟨t, ht, htv⟩
              exact ⟨t, lt_of_lt_of_le ht (le_max_left _ _), htv⟩
            · exact ⟨s, lt_of_lt_of_le (Nat.lt_succ_self s) (le_max_right _ _), hs⟩
      rcases hexB (n + 1) (le_refl _) with ⟨B, hB⟩
      refine ⟨Nat.pair B m, ?_⟩
      simp only [hvalid_pred, enumCompleteWitness, enumExcludesBy, enumHitsBy, Nat.unpair_pair,
        Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, allBelow_eq_true, anyBelow_eq_true]
      refine Or.inr ⟨hmn, fun v hv => ?_⟩
      by_cases hvm : v = m
      · exact Or.inl hvm
      · rcases hB v hv hvm with ⟨s, hs, hsv⟩
        exact Or.inr ⟨s, hs, hsv⟩
    · refine ⟨0, ?_⟩
      simp only [hvalid_pred, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not]
      exact Or.inl (by tauto)
  let findW : List ℕ → ℕ := fun xs => Nat.find (hex xs)
  have hfind_spec : ∀ xs, hvalid_pred (xs, findW xs) = true := fun xs => Nat.find_spec (hex xs)
  have hfind_comp : Computable findW :=
    Computable.find (P := fun xs p => hvalid_pred (xs, p) = true)
      (Computable.computablePred (p := fun q : List ℕ × ℕ => hvalid_pred q = true)
        (hvalid_comp.of_eq fun q => by cases hvalid_pred q <;> rfl)) hex
  have hCard' : CardExclTotal n A' := by
    refine ⟨fun xs => (findW xs).unpair.2,
      (Computable.snd.comp (Computable.unpair.comp hfind_comp)).of_eq fun _ => rfl, ?_⟩
    intro xs hlen hnd
    have hsp := hfind_spec xs
    simp only [hvalid_pred, hlen, hnd, decide_true, Bool.and_self, Bool.not_true, Bool.false_or,
      enumCompleteWitness, enumExcludesBy, enumHitsBy, Bool.and_eq_true, decide_eq_true_eq,
      allBelow_eq_true, anyBelow_eq_true, Bool.or_eq_true] at hsp
    rcases hsp with ⟨hmn, hallv⟩
    refine ⟨hmn, ?_⟩
    intro heq
    let ys := xs.map shift
    have hylen : ys.length = n := by simp [ys, hlen]
    have hynd : ys.Nodup := hnd.map hshift_inj
    rcases hspec ys hylen hynd with ⟨_, ⟨sA, hsA⟩, ⟨m₀, hm₀_le, hm₀_miss⟩⟩
    have hcard_eq : cardA A' xs = cardA A ys := cardA_comp_map A shift xs
    rw [hcard_eq] at heq
    by_cases hsame : m₀ = (findW xs).unpair.2
    · dsimp only at heq
      rw [← hsame] at heq
      rw [← heq] at hsA
      exact hm₀_miss sA hsA
    · rcases hallv m₀ (Nat.lt_succ_of_le hm₀_le) with hbad | ⟨s, _, hs⟩
      · exact hsame hbad
      · exact hm₀_miss s hs
  have hA'_comp : Computable A' := kummer92_cardExclTotal_computable n hn A' hCard'
  have hsub : Computable (fun x : ℕ => x - M) :=
    (computable_sub Computable.id (Computable.const M)).of_eq fun _ => rfl
  refine computable_of_ge_diff (hA'_comp.comp hsub) M fun x hx => ?_
  show A x = A (x - M + M)
  rw [Nat.sub_add_cancel hx]

/-! ## Section 5: Non-Uniformity Sharpness (Kummer 1992 Remark) -/

/-- **Non-Uniformity Witness (Kummer 1992):** For every `n ≥ 2` and every prefix length `M`, the
single constant computable `n`-cardinality excluder `fun _ => n` is valid for BOTH the empty set
`fun _ => false` and the singleton `fun x => decide (x = M)`, which agree on all inputs `< M` and
disagree at `M`. Thus Kummer's cardinality theorem is inherently non-uniform. -/
theorem kummer92_excluder_nonunique (n : ℕ) (hn : 2 ≤ n) (M : ℕ) :
    ∃ (excl : List ℕ → ℕ) (A B : ℕ → Bool),
      Computable excl ∧
      (∀ xs : List ℕ, xs.length = n → xs.Nodup → excl xs ≤ n ∧ excl xs ≠ cardA A xs) ∧
      (∀ xs : List ℕ, xs.length = n → xs.Nodup → excl xs ≤ n ∧ excl xs ≠ cardA B xs) ∧
      bitPrefix A M = bitPrefix B M ∧
      A M ≠ B M := by
  refine ⟨fun _ => n, fun _ => false, fun x => decide (x = M), Computable.const n, ?_, ?_, ?_, ?_⟩
  · intro xs hlen _
    refine ⟨le_refl n, ?_⟩
    rw [cardA_eq_zero_of_all_false (fun _ _ => rfl)]
    dsimp only
    omega
  · intro xs hlen hnd
    refine ⟨le_refl n, ?_⟩
    intro heq
    have hall : ∀ y ∈ xs, decide (y = M) = true := by
      intro y hy
      by_contra hny
      have hlt : (xs.filter (fun z => decide (z = M))).length < xs.length :=
        List.length_filter_lt_length_iff_exists.mpr ⟨y, hy, hny⟩
      unfold cardA at heq
      dsimp only at heq
      omega
    cases xs with
    | nil => simp at hlen; omega
    | cons a rest =>
      cases rest with
      | nil => simp at hlen; omega
      | cons b tail =>
        have ha : a = M := decide_eq_true_eq.mp (hall a (by simp))
        have hb : b = M := decide_eq_true_eq.mp (hall b (by simp))
        have hne : a ≠ b := by
          have h := List.nodup_cons.mp hnd
          intro hab
          exact h.1 (hab ▸ by simp)
        exact hne (ha.trans hb.symm)
  · apply List.ext_getElem (by simp)
    intro i hi _
    have hiM : i < M := by simpa using hi
    have hne : i ≠ M := Nat.ne_of_lt hiM
    simp [bitPrefix, hne]
  · simp

/-- **No Uniform Reconstruction Operator:** For every `n ≥ 2`, no operator `Φ` (computable or not)
can reconstruct `A` from a valid total `n`-cardinality excluder `excl` and any finite prefix
`bitPrefix A M`. -/
theorem kummer92_no_uniform_from_prefix (n : ℕ) (hn : 2 ≤ n) :
    ¬ ∃ Φ : (List ℕ → ℕ) → List Bool → (ℕ → Bool),
      ∀ (A : ℕ → Bool) (excl : List ℕ → ℕ) (M : ℕ),
        Computable excl →
        (∀ xs : List ℕ, xs.length = n → xs.Nodup → excl xs ≤ n ∧ excl xs ≠ cardA A xs) →
        Φ excl (bitPrefix A M) = A := by
  rintro ⟨Φ, hΦ⟩
  rcases kummer92_excluder_nonunique n hn 0 with ⟨excl, A, B, hexcl, hA, hB, hpref, hdiff⟩
  have h1 : Φ excl (bitPrefix A 0) = A := hΦ A excl 0 hexcl hA
  have h2 : Φ excl (bitPrefix B 0) = B := hΦ B excl 0 hexcl hB
  rw [hpref] at h1
  have hAB : A = B := h1.symm.trans h2
  exact hdiff (congrFun hAB 0)

end PNP.Kummer92GeneralCardinalityTheoremCore
