/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import PNP.PiovezanHT19DLSAModelCore
import PNP.PiovezanHT19InitAndTaskImpossCore
import PNP.PiovezanHT19TaskImpossibilityCore
import PNP.PiovezanHT19ObliviousThreeTwoTheorem
import PNP.PiovezanHT19ObliviousSepTheorem

/-!
# `(4, 2)`-DLSA Separation Theorem (OPODIS 2019, Section 4)

Mechanization of Section 4 of:
- Felipe de Azevedo Piovezan, Vassos Hadzilacos, and Sam Toueg,
  *"On Deterministic Linearizable Set Agreement Objects"*,
  *23rd International Conference on Principles of Distributed Systems (OPODIS 2019)*,
  LIPIcs Vol. 153, Article No. 16, pp. 16:1–16:15,
  `doi:10.4230/LIPIcs.OPODIS.2019.16`.

## Contents

1. **Ported Notice Relation, `Observation 25`, `IsGoodPorted`, and `Lemma 27` (Section 4):**
   - `NoticesPortedAfter`, `NoticesPorted`, `observation25`, `observation25_dichotomy`,
     `IsGoodPorted`, and `lemma27_ported_good_solves_2consensus` (via `twoOpConsensusProto` and
     `bga94UninitProto`).
2. **`(4, 2)`-DLSA Consensus Power and Task Separation (`Lemma 28` – `Theorem 31`):**
   - `lemma28_ported_not_good_notice` (requiring distinct ports `pj ≠ pk`), `claim29_1`,
     `theorem29_dlsa_4_2_solves_2consensus`, `corollary30_dlsa_n_2_solves_2consensus`, and
     `theorem31_no_dlsa_equiv_n_2_task`.
3. **Port-Count, Distinct-Port, and Two-Value Domain Sharpness Controls:**
   - `threePortNonGoodPorted` / `threePortNonGoodDLSA`: explicit `(3, 2)`-DLSA counterexample that
     is not good, satisfies `Lemma 28` when `pj ≠ pk`, realizes the `Claim 29.1` 3-cycle, and shows
     dropping `pj ≠ pk` breaks `Lemma 28`.
   - `four_two_two_val_no_2consensus`: `idDLSASpec 4` (`|V| = 2`) cannot solve 2-consensus.

Section 5 (`Figure 1` deterministic SA object `O_D` and `Theorem 32`) is mechanized in
`PNP.PiovezanHT19DetObjTheorem`.
-/

set_option autoImplicit false

namespace PNP.PiovezanHT19FourTwoAndDetObjTheorem

open PNP.PiovezanHT19DLSAModelCore
open PNP.PiovezanHT19InitAndTaskImpossCore
open PNP.PiovezanHT19TaskImpossibilityCore
open PNP.PiovezanHT19ObliviousThreeTwoTheorem
open PNP.PiovezanHT19ObliviousSepTheorem

/-! ## Section 1: Ported Notice Relation, `Observation 25`, `IsGoodPorted`, and `Lemma 27` -/

section PortedNoticeAndLemma27

/-- Ported notice relation after sequential prefix `S` (`Definition 24`, OPODIS 2019):
`(pi, a) -S-> (pj, b)` when a sequential `ProposeSA(b)` on port `pj` immediately preceding
`ProposeSA(a)` on port `pi` changes `ProposeSA(a)`'s return value compared to invoking it directly
after `S`. Both ports `pi, pj` and proposals `a, b` are unconstrained (`pi = pj` and `a = b` are
allowed). -/
def NoticesPortedAfter {n : ℕ} {V : Type} (O : PortedSpec n V) (S : SeqExec n V)
    (pi : Fin n) (a : V) (pj : Fin n) (b : V) : Prop :=
  ∀ b' a' a'' : V,
    validSeq O (S ++ [(pj, b, b'), (pi, a, a')]) →
    validSeq O (S ++ [(pi, a, a'')]) →
    a' ≠ a''

/-- Uninitialized ported notice relation `(pi, a) → (pj, b)` (`NoticesPortedAfter O []`). -/
def NoticesPorted {n : ℕ} {V : Type} (O : PortedSpec n V)
    (pi : Fin n) (a : V) (pj : Fin n) (b : V) : Prop :=
  NoticesPortedAfter O [] pi a pj b

/-- Over a valid sequential prefix `S`, `NoticesPortedAfter` is equivalent to the existence of
witnessing extensions with differing responses for `(pi, a)`. -/
theorem noticesPortedAfter_iff_exists {n : ℕ} {V : Type} {O : PortedSpec n V}
    {S : SeqExec n V} (hS : validSeq O S) (pi : Fin n) (a : V) (pj : Fin n) (b : V) :
    NoticesPortedAfter O S pi a pj b ↔
      ∃ b' a' a'' : V,
        validSeq O (S ++ [(pj, b, b'), (pi, a, a')]) ∧
        validSeq O (S ++ [(pi, a, a'')]) ∧ a' ≠ a'' := by
  constructor
  · intro hnot
    obtain ⟨b', hb'⟩ := seq_total O hS pj b
    obtain ⟨a', ha'⟩ := seq_total O hb' pi a
    obtain ⟨a'', ha''⟩ := seq_total O hS pi a
    have htwo : validSeq O (S ++ [(pj, b, b'), (pi, a, a')]) := by
      simpa [List.append_assoc] using ha'
    exact ⟨b', a', a'', htwo, ha'', hnot b' a' a'' htwo ha''⟩
  · rintro ⟨b', a', a'', htwo, ha'', hne⟩ b₁ a₁ a₁'' htwo₁ ha₁''
    have hpre₁ : validSeq O ((S ++ [(pj, b, b₁)]) ++ [(pi, a, a₁)]) := by
      simpa [List.append_assoc] using htwo₁
    have hpre : validSeq O ((S ++ [(pj, b, b')]) ++ [(pi, a, a')]) := by
      simpa [List.append_assoc] using htwo
    have hb_eq : b₁ = b' :=
      seq_deterministic O (validSeq_prefix O hpre₁) (validSeq_prefix O hpre)
    subst hb_eq
    have ha₁_eq : a₁ = a' := seq_deterministic O hpre₁ hpre
    have ha₁''_eq : a₁'' = a'' := seq_deterministic O ha₁'' ha''
    rw [ha₁_eq, ha₁''_eq]
    exact hne

/-- Elimination of `¬ NoticesPortedAfter` over a valid prefix `S`: the two responses for `(pi, a)`
must be equal. -/
theorem not_noticesPortedAfter_eq {n : ℕ} {V : Type} {O : PortedSpec n V}
    {S : SeqExec n V} (hS : validSeq O S) {pi : Fin n} {a : V} {pj : Fin n} {b : V}
    (hno : ¬ NoticesPortedAfter O S pi a pj b) {b' a' a'' : V}
    (h₁ : validSeq O (S ++ [(pj, b, b'), (pi, a, a')]))
    (h₂ : validSeq O (S ++ [(pi, a, a'')])) :
    a' = a'' := by
  by_contra hne
  exact hno ((noticesPortedAfter_iff_exists hS pi a pj b).2 ⟨b', a', a'', h₁, h₂, hne⟩)

/-- Uninitialized first-operation validity for any `DLSASpec`: `[(p, a, a'')] ∈ O` forces
`a'' = a`. -/
theorem ported_first_resp_eq {n k : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n k V)
    {p : Fin n} {a a'' : V} (h : validSeq O.toPortedSpec [(p, a, a'')]) :
    a'' = a := by
  have hv := O.seq_validity [(p, a, a'')] h
  simp only [SeqValidity, SeqValidityFrom, List.not_mem_nil, or_false] at hv
  exact hv.1

/-- **`Observation 25` (OPODIS 2019, Section 4):**
For any `(n, k)`-DLSA object `O`, any ports `pi, pj` (not necessarily distinct), and distinct
proposals `a ≠ b`:
1. `(pi, a) → (pj, b)` iff `[(pj, b, b), (pi, a, b)]` is sequentially valid;
2. `(pi, a) ↛ (pj, b)` iff `[(pj, b, b), (pi, a, a)]` is sequentially valid. -/
theorem observation25 {n k : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n k V)
    (pi pj : Fin n) {a b : V} (hab : a ≠ b) :
    (NoticesPorted O.toPortedSpec pi a pj b ↔
      validSeq O.toPortedSpec [(pj, b, b), (pi, a, b)]) ∧
    (¬ NoticesPorted O.toPortedSpec pi a pj b ↔
      validSeq O.toPortedSpec [(pj, b, b), (pi, a, a)]) := by
  have hInit : validSeq O.toPortedSpec [] := trivial
  obtain ⟨b', hb'⟩ := seq_total O.toPortedSpec hInit pj b
  obtain ⟨a', ha'⟩ := seq_total O.toPortedSpec hb' pi a
  have htwo : validSeq O.toPortedSpec [(pj, b, b'), (pi, a, a')] := by simpa using ha'
  obtain ⟨hb_eq, ha_cases⟩ := observation23 O htwo
  subst b'
  obtain ⟨a'', ha''⟩ := seq_total O.toPortedSpec hInit pi a
  have ha''_eq : a'' = a := ported_first_resp_eq O (by simpa using ha'')
  subst a''
  have ha1 : validSeq O.toPortedSpec [(pi, a, a)] := by simpa using ha''
  constructor
  · constructor
    · intro hnot
      have hne : a' ≠ a := hnot b a' a (by simpa using htwo) (by simpa using ha1)
      have ha'_eq : a' = b := ha_cases.elim id (fun h => False.elim (hne h))
      subst a'
      exact htwo
    · intro hval
      rw [NoticesPorted, noticesPortedAfter_iff_exists hInit pi a pj b]
      exact ⟨b, b, a, by simpa using hval, by simpa using ha1, hab.symm⟩
  · constructor
    · intro hno
      have heq : a' = a :=
        not_noticesPortedAfter_eq hInit hno (by simpa using htwo) (by simpa using ha1)
      subst heq
      exact htwo
    · intro hval hnot
      exact absurd (hnot b a a (by simpa using hval) (by simpa using ha1)) (fun h => h rfl)

/-- Dichotomy wrapper for `Observation 25` when `a ≠ b`: either `(pi, a) → (pj, b)` with
`[(pj, b, b), (pi, a, b)] ∈ O`, or `(pi, a) ↛ (pj, b)` with `[(pj, b, b), (pi, a, a)] ∈ O`. -/
theorem observation25_dichotomy {n k : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n k V)
    (pi pj : Fin n) {a b : V} (hab : a ≠ b) :
    (NoticesPorted O.toPortedSpec pi a pj b ∧
      validSeq O.toPortedSpec [(pj, b, b), (pi, a, b)]) ∨
    (¬ NoticesPorted O.toPortedSpec pi a pj b ∧
      validSeq O.toPortedSpec [(pj, b, b), (pi, a, a)]) := by
  by_cases h : NoticesPorted O.toPortedSpec pi a pj b
  · exact Or.inl ⟨h, ((observation25 O pi pj hab).1).1 h⟩
  · exact Or.inr ⟨h, ((observation25 O pi pj hab).2).1 h⟩

/-- `Good` predicate for a ported specification `O` (`Definition 26`, OPODIS 2019): there exist
a valid sequential prefix `S`, proposals `a, b`, and **distinct** ports `pi ≠ pj` such that
`(pi, a) -S-> (pj, b)` and `(pj, b) -S-> (pi, a)`. -/
def IsGoodPorted {n : ℕ} {V : Type} (O : PortedSpec n V) : Prop :=
  ∃ S : SeqExec n V, validSeq O S ∧ ∃ a b : V, ∃ pi pj : Fin n,
    pi ≠ pj ∧ NoticesPortedAfter O S pi a pj b ∧ NoticesPortedAfter O S pj b pi a

/-- If `O` is not good (`¬ IsGoodPorted O`), then `NoticesPortedAfter O S` has no symmetric pairs
across distinct ports `pi ≠ pj`. -/
theorem not_good_ported_not_symm {n : ℕ} {V : Type} {O : PortedSpec n V}
    (hNotGood : ¬ IsGoodPorted O) {S : SeqExec n V} (hS : validSeq O S)
    {pi pj : Fin n} (hne : pi ≠ pj) {a b : V}
    (hab : NoticesPortedAfter O S pi a pj b) : ¬ NoticesPortedAfter O S pj b pi a :=
  fun hba => hNotGood ⟨S, hS, a, b, pi, pj, hne, hab, hba⟩

/-- **`Lemma 27` (OPODIS 2019, Section 4):**
Any `Good` ported specification `O` solves 2-consensus from `[]` via a `ClientWellFormed`
2-process protocol (`twoOpConsensusProto` composed with `bga94UninitProto`). -/
theorem lemma27_ported_good_solves_2consensus {n : ℕ} {V : Type} [DecidableEq V]
    (O : PortedSpec n V) (hGood : IsGoodPorted O) :
    CanSolve2Consensus O ∧ CanSolve2ConsensusWF O := by
  rcases hGood with ⟨S₀, hS₀, a, b, pi, pj, hne, hab, hba⟩
  obtain ⟨a0, ha0⟩ := seq_total O hS₀ pi a
  obtain ⟨b0, hb0⟩ := seq_total O hS₀ pj b
  obtain ⟨a00, ha00⟩ := seq_total O hb0 pi a
  obtain ⟨b00, hb00⟩ := seq_total O ha0 pj b
  have h1 : validSeq O (S₀ ++ [(pi, a, a0), (pj, b, b00)]) := by
    simpa [List.append_assoc] using hb00
  have h2 : validSeq O (S₀ ++ [(pj, b, b0), (pi, a, a00)]) := by
    simpa [List.append_assoc] using ha00
  have ha_ne : a0 ≠ a00 := (hab b0 a00 a0 h2 ha0).symm
  have hb_ne : b0 ≠ b00 := (hba a0 b00 b0 h1 hb0).symm
  have hInit := twoOpConsensusProto_solves_2consensus O hS₀ hne ha_ne hb_ne h1 h2
  exact canSolve2Consensus_and_wf_of_bgaSafe hS₀
    (twoOpConsensusProto_bgaPortSafe hne a a0 b b0) hInit

end PortedNoticeAndLemma27

/-! ## Section 2: `(4, 2)`-DLSA Consensus Power (`Lemma 28` – `Theorem 31`) -/

section FourTwoSeparation

/-- From `2`-agreement on a valid sequence `S` containing distinct responses `r₁ ≠ r₂`, any third
response `x` in `S` must equal `r₁` or `r₂`. -/
private theorem dlsa_two_agree_mem {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    {S : SeqExec n V} (hS : validSeq O.toPortedSpec S)
    (t₁ t₂ t₃ : SeqStep n V) (ht₁ : t₁ ∈ S) (ht₂ : t₂ ∈ S) (ht₃ : t₃ ∈ S)
    (hne : t₁.2.2 ≠ t₂.2.2) : t₃.2.2 = t₁.2.2 ∨ t₃.2.2 = t₂.2.2 := by
  by_contra hno
  have h13 : t₃.2.2 ≠ t₁.2.2 := fun h => hno (Or.inl h)
  have h23 : t₃.2.2 ≠ t₂.2.2 := fun h => hno (Or.inr h)
  have hsub : ({t₁.2.2, t₂.2.2, t₃.2.2} : Finset V) ⊆ (S.map (fun t => t.2.2)).toFinset := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    simp only [List.mem_toFinset, List.mem_map]
    rcases hz with rfl | rfl | rfl
    · exact ⟨t₁, ht₁, rfl⟩
    · exact ⟨t₂, ht₂, rfl⟩
    · exact ⟨t₃, ht₃, rfl⟩
  have hcard3 : ({t₁.2.2, t₂.2.2, t₃.2.2} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [h23.symm]
    · simp [hne, h13.symm]
  have hagree := O.seq_agreement S hS
  have hle := Finset.card_le_card hsub
  rw [hcard3] at hle
  exact absurd (le_trans hle hagree) (by omega)

/-- **`Lemma 28` (OPODIS 2019, Section 4):**
If an `(n, 2)`-DLSA object `O` is not good (`¬ IsGoodPorted O.toPortedSpec`), then for all
pairwise distinct proposals `u, v, w` and all ports `pi, pj, pk` with `pj ≠ pk`,
`(pj, v) ↛ (pi, u)` implies `(pk, w) → (pi, u)`. -/
theorem lemma28_ported_not_good_notice {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    (hNotGood : ¬ IsGoodPorted O.toPortedSpec)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {pi pj pk : Fin n} (hpjk : pj ≠ pk)
    (hvNo : ¬ NoticesPorted O.toPortedSpec pj v pi u) :
    NoticesPorted O.toPortedSpec pk w pi u := by
  have huvSeq : validSeq O.toPortedSpec [(pi, u, u), (pj, v, v)] :=
    ((observation25 O pj pi huv.symm).2.1 hvNo)
  obtain ⟨x, hx⟩ := seq_total O.toPortedSpec huvSeq pk w
  have hxEq : x = u ∨ x = v :=
    dlsa_two_agree_mem O hx (pi, u, u) (pj, v, v) (pk, w, x)
      (by simp) (by simp) (by simp) huv
  have hxw : x ≠ w := hxEq.elim (fun h => h ▸ huw) (fun h => h ▸ hvw)
  by_contra hwNo
  have huwSeq : validSeq O.toPortedSpec [(pi, u, u), (pk, w, w)] :=
    ((observation25 O pk pi huw.symm).2.1 hwNo)
  obtain ⟨y, hy⟩ := seq_total O.toPortedSpec huwSeq pj v
  have hyEq : y = u ∨ y = w :=
    dlsa_two_agree_mem O hy (pi, u, u) (pk, w, w) (pj, v, y)
      (by simp) (by simp) (by simp) huw
  have hyv : y ≠ v := hyEq.elim (fun h => h ▸ huv) (fun h => h ▸ hvw.symm)
  let S : SeqExec n V := [(pi, u, u)]
  have hS : validSeq O.toPortedSpec S :=
    validSeq_prefix O.toPortedSpec (S₁ := S) (S₂ := [(pj, v, v)]) huvSeq
  have hvwS : NoticesPortedAfter O.toPortedSpec S pj v pk w := by
    rw [noticesPortedAfter_iff_exists hS pj v pk w]
    exact ⟨w, y, v, by simpa [S] using hy, by simpa [S] using huvSeq, hyv⟩
  have hwvS : NoticesPortedAfter O.toPortedSpec S pk w pj v := by
    rw [noticesPortedAfter_iff_exists hS pk w pj v]
    exact ⟨v, x, w, by simpa [S] using hx, by simpa [S] using huwSeq, hxw⟩
  exact hNotGood ⟨S, hS, v, w, pj, pk, hpjk, hvwS, hwvS⟩

/-- **`Claim 29.1` (OPODIS 2019, Section 4):**
If an `(n, 2)`-DLSA `O` is not good and `(p2, b) ↛ (p1, a)` for distinct ports `p1, p2, p3` and
distinct values `a, b, c`, then the ported notice relation forms the directed 3-cycle
`(p3, c) → (p1, a) → (p2, b) → (p3, c)` with no reverse edges. -/
theorem claim29_1 {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    (hNotGood : ¬ IsGoodPorted O.toPortedSpec)
    {p1 p2 p3 : Fin n} (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp23 : p2 ≠ p3)
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h21 : ¬ NoticesPorted O.toPortedSpec p2 b p1 a) :
    NoticesPorted O.toPortedSpec p3 c p1 a ∧
    ¬ NoticesPorted O.toPortedSpec p1 a p3 c ∧
    NoticesPorted O.toPortedSpec p2 b p3 c ∧
    ¬ NoticesPorted O.toPortedSpec p3 c p2 b ∧
    NoticesPorted O.toPortedSpec p1 a p2 b := by
  have hInit : validSeq O.toPortedSpec [] := trivial
  have h31 : NoticesPorted O.toPortedSpec p3 c p1 a :=
    lemma28_ported_not_good_notice O hNotGood hab hac hbc hp23 h21
  have h13 : ¬ NoticesPorted O.toPortedSpec p1 a p3 c :=
    not_good_ported_not_symm hNotGood hInit hp13.symm h31
  have h23 : NoticesPorted O.toPortedSpec p2 b p3 c :=
    lemma28_ported_not_good_notice O hNotGood hac.symm hbc.symm hab hp12 h13
  have h32 : ¬ NoticesPorted O.toPortedSpec p3 c p2 b :=
    not_good_ported_not_symm hNotGood hInit hp23 h23
  have h12 : NoticesPorted O.toPortedSpec p1 a p2 b :=
    lemma28_ported_not_good_notice O hNotGood hbc hab.symm hac.symm hp13.symm h32
  exact ⟨h31, h13, h23, h32, h12⟩

private theorem theorem29_directed {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    (hNotGood : ¬ IsGoodPorted O.toPortedSpec)
    {p1 p2 p3 p4 : Fin n}
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp14 : p1 ≠ p4)
    (hp23 : p2 ≠ p3) (hp24 : p2 ≠ p4) (hp34 : p3 ≠ p4)
    {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (h21 : ¬ NoticesPorted O.toPortedSpec p2 b p1 a) : False := by
  have hInit : validSeq O.toPortedSpec [] := trivial
  have hC := claim29_1 O hNotGood hp12 hp13 hp23 hab hac hbc h21
  have h32 : ¬ NoticesPorted O.toPortedSpec p3 c p2 b := hC.2.2.2.1
  have h42 : NoticesPorted O.toPortedSpec p4 d p2 b :=
    lemma28_ported_not_good_notice O hNotGood hbc hbd hcd hp34 h32
  have h24 : ¬ NoticesPorted O.toPortedSpec p2 b p4 d :=
    not_good_ported_not_symm hNotGood hInit hp24.symm h42
  have h14 : NoticesPorted O.toPortedSpec p1 a p4 d :=
    lemma28_ported_not_good_notice O hNotGood hbd.symm had.symm hab.symm hp12.symm h24
  have h41 : NoticesPorted O.toPortedSpec p4 d p1 a :=
    lemma28_ported_not_good_notice O hNotGood hab had hbd hp24 h21
  exact hNotGood ⟨[], hInit, a, d, p1, p4, hp14, h14, h41⟩

/-- Every `(n, 2)`-DLSA object with at least 4 distinct ports and 4 distinct proposal values is
good (`IsGoodPorted`). -/
theorem n_two_dlsa_isGoodPorted {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    {p1 p2 p3 p4 : Fin n}
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp14 : p1 ≠ p4)
    (hp23 : p2 ≠ p3) (hp24 : p2 ≠ p4) (hp34 : p3 ≠ p4)
    {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    IsGoodPorted O.toPortedSpec := by
  by_contra hNotGood
  have hInit : validSeq O.toPortedSpec [] := trivial
  by_cases h21 : NoticesPorted O.toPortedSpec p2 b p1 a
  · have h12 : ¬ NoticesPorted O.toPortedSpec p1 a p2 b :=
      not_good_ported_not_symm hNotGood hInit hp12.symm h21
    exact theorem29_directed O hNotGood hp12.symm hp23 hp24 hp13 hp14 hp34
      hab.symm hbc hbd hac had hcd h12
  · exact theorem29_directed O hNotGood hp12 hp13 hp14 hp23 hp24 hp34
      hab hac had hbc hbd hcd h21

/-- Any `(n, 2)`-DLSA object with 4 distinct ports and 4 distinct proposal values solves 2-consensus
from `[]` via a `ClientWellFormed` protocol. -/
theorem dlsa_n_2_solves_2consensus {n : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n 2 V)
    {p1 p2 p3 p4 : Fin n}
    (hp12 : p1 ≠ p2) (hp13 : p1 ≠ p3) (hp14 : p1 ≠ p4)
    (hp23 : p2 ≠ p3) (hp24 : p2 ≠ p4) (hp34 : p3 ≠ p4)
    {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    CanSolve2Consensus O.toPortedSpec ∧ CanSolve2ConsensusWF O.toPortedSpec :=
  lemma27_ported_good_solves_2consensus O.toPortedSpec
    (n_two_dlsa_isGoodPorted O hp12 hp13 hp14 hp23 hp24 hp34 hab hac had hbc hbd hcd)

/-- **`Theorem 29` (OPODIS 2019, Section 4):**
Every `(4, 2)`-DLSA object with at least four distinct proposal values solves 2-consensus from `[]`
via a `ClientWellFormed` protocol. -/
theorem theorem29_dlsa_4_2_solves_2consensus {V : Type} [DecidableEq V] (O : DLSASpec 4 2 V)
    {a b c d : V}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    CanSolve2Consensus O.toPortedSpec ∧ CanSolve2ConsensusWF O.toPortedSpec := by
  let p1 : Fin 4 := 0
  let p2 : Fin 4 := 1
  let p3 : Fin 4 := 2
  let p4 : Fin 4 := 3
  exact dlsa_n_2_solves_2consensus O (by decide : p1 ≠ p2) (by decide : p1 ≠ p3)
    (by decide : p1 ≠ p4) (by decide : p2 ≠ p3) (by decide : p2 ≠ p4) (by decide : p3 ≠ p4)
    hab hac had hbc hbd hcd

/-- Extract four pairwise distinct elements from any finite type of cardinality `≥ 4`. -/
theorem exists_four_distinct_of_card_ge {V : Type} [Fintype V] [DecidableEq V]
    (hcard : 4 ≤ Fintype.card V) :
    ∃ a b c d : V, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  obtain ⟨a, ha⟩ := Finset.card_pos.1 (by rw [Finset.card_univ]; omega : 0 < (Finset.univ : Finset V).card)
  let s1 := (Finset.univ : Finset V).erase a
  have h1 : 3 ≤ s1.card := by rw [Finset.card_erase_of_mem ha, Finset.card_univ]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.1 (by omega : 0 < s1.card)
  have hba : b ≠ a := (Finset.mem_erase.1 hb).1
  let s2 := s1.erase b
  have h2 : 2 ≤ s2.card := by rw [Finset.card_erase_of_mem hb]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.1 (by omega : 0 < s2.card)
  have hcb : c ≠ b := (Finset.mem_erase.1 hc).1
  have hca : c ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hc).2).1
  let s3 := s2.erase c
  have h3 : 1 ≤ s3.card := by rw [Finset.card_erase_of_mem hc]; omega
  obtain ⟨d, hd⟩ := Finset.card_pos.1 (by omega : 0 < s3.card)
  have hdc : d ≠ c := (Finset.mem_erase.1 hd).1
  have hd2 := (Finset.mem_erase.1 hd).2
  have hdb : d ≠ b := (Finset.mem_erase.1 hd2).1
  have hda : d ≠ a := (Finset.mem_erase.1 (Finset.mem_erase.1 hd2).2).1
  exact ⟨a, b, c, d, hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm⟩

/-- **`Corollary 30` (OPODIS 2019, Section 4):**
For all `n ≥ 4` and `|V| ≥ n`, every `(n, 2)`-DLSA object solves 2-consensus from `[]` via a
`ClientWellFormed` protocol. -/
theorem corollary30_dlsa_n_2_solves_2consensus {n : ℕ} {V : Type}
    [Fintype V] [DecidableEq V]
    (hn : 4 ≤ n) (hcard : n ≤ Fintype.card V) (O : DLSASpec n 2 V) :
    CanSolve2Consensus O.toPortedSpec ∧ CanSolve2ConsensusWF O.toPortedSpec := by
  let p1 : Fin n := ⟨0, by omega⟩
  let p2 : Fin n := ⟨1, by omega⟩
  let p3 : Fin n := ⟨2, by omega⟩
  let p4 : Fin n := ⟨3, by omega⟩
  have hp12 : p1 ≠ p2 := by simp [p1, p2, Fin.ext_iff]
  have hp13 : p1 ≠ p3 := by simp [p1, p3, Fin.ext_iff]
  have hp14 : p1 ≠ p4 := by simp [p1, p4, Fin.ext_iff]
  have hp23 : p2 ≠ p3 := by simp [p2, p3, Fin.ext_iff]
  have hp24 : p2 ≠ p4 := by simp [p2, p4, Fin.ext_iff]
  have hp34 : p3 ≠ p4 := by simp [p3, p4, Fin.ext_iff]
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩ :=
    exists_four_distinct_of_card_ge (V := V) (by omega)
  exact dlsa_n_2_solves_2consensus O hp12 hp13 hp14 hp23 hp24 hp34
    hab hac had hbc hbd hcd

/-- **`Theorem 31` (OPODIS 2019, Section 4):**
For all `n ≥ 4` and `|V| ≥ n`, no `(n, 2)`-DLSA object `O` is equivalent to the `(n, 2)`-SA task:
specifically, `aStarPortedSpec n V` is a valid `(n, 2)`-SA task, yet `O` admits no valid wait-free
linearizable implementation from one-shot copies of `aStarPortedSpec n V`. -/
theorem theorem31_no_dlsa_equiv_n_2_task {n : ℕ} {V : Type}
    [Fintype V] [DecidableEq V]
    (hn : 4 ≤ n) (hcard : n ≤ Fintype.card V) (O : DLSASpec n 2 V) :
    ValidSATaskSpec n 2 V (aStarPortedSpec n V) ∧
    ¬ ∃ Impl : ObjImplFromSATask O.toPortedSpec (aStarPortedSpec n V), ImplValid Impl := by
  let p1 : Fin n := ⟨0, by omega⟩
  let p2 : Fin n := ⟨1, by omega⟩
  let p3 : Fin n := ⟨2, by omega⟩
  let p4 : Fin n := ⟨3, by omega⟩
  have hp12 : p1 ≠ p2 := by simp [p1, p2, Fin.ext_iff]
  have hp13 : p1 ≠ p3 := by simp [p1, p3, Fin.ext_iff]
  have hp14 : p1 ≠ p4 := by simp [p1, p4, Fin.ext_iff]
  have hp23 : p2 ≠ p3 := by simp [p2, p3, Fin.ext_iff]
  have hp24 : p2 ≠ p4 := by simp [p2, p4, Fin.ext_iff]
  have hp34 : p3 ≠ p4 := by simp [p3, p4, Fin.ext_iff]
  obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd⟩ :=
    exists_four_distinct_of_card_ge (V := V) (by omega)
  obtain ⟨_, RegIdx, RegVal, _, P, hWF, hSol⟩ :=
    dlsa_n_2_solves_2consensus O hp12 hp13 hp14 hp23 hp24 hp34
      hab hac had hbc hbd hcd
  exact ⟨aStar_validSATaskSpec n 2 (by omega) (by omega) V,
    no_impl_from_aStar_of_wellFormed_2consensus (k := 2) (by omega) (by omega) hab P hWF hSol⟩

end FourTwoSeparation

/-! ## Section 3: Port-Count, Distinct-Port, and Two-Value Domain Sharpness Controls -/

section PortAndDomainSharpness

/-- Three-ported object specification demonstrating why `n = 4` and `pj ≠ pk` are sharp in
Section 4: after first step `(p₁, v₁)`, the second step on port `p₂` returns `v₁` iff
`p₂ = p₁ ∨ p₂ = p₁ + 1 (mod 3)`, otherwise returning its own proposal `v₂`; all later steps
return `v₁`. -/
def threePortNonGoodPorted (V : Type) : PortedSpec 3 V where
  Dom := Option (Fin 3 × V) × Bool
  init := (none, false)
  spec s pv :=
    match s.1, s.2 with
    | none, _ => ((some pv, false), pv.2)
    | some (p₁, v₁), false =>
      if pv.1 = p₁ ∨ pv.1.val = (p₁.val + 1) % 3 then
        ((some (p₁, v₁), true), v₁)
      else
        ((some (p₁, v₁), true), pv.2)
    | some (p₁, v₁), true => ((some (p₁, v₁), true), v₁)

private theorem threePort_validSeqFrom_props {V : Type} :
    ∀ (s : Option (Fin 3 × V) × Bool) (S : SeqExec 3 V) (seen : List V),
      (∀ p₁ v₁, s.1 = some (p₁, v₁) → v₁ ∈ seen) →
      (s.1 = none → s.2 = false) →
      validSeqFrom (threePortNonGoodPorted V) s S →
      SeqValidityFrom seen S ∧
      match s with
      | (none, false) =>
        match S with
        | [] => True
        | [t₁] => t₁.2.2 = t₁.2.1
        | t₁ :: t₂ :: rest =>
          t₁.2.2 = t₁.2.1 ∧ (t₂.2.2 = t₁.2.1 ∨ t₂.2.2 = t₂.2.1) ∧
          ∀ t ∈ rest, t.2.2 = t₁.2.2
      | (none, true) => True
      | (some (_p₁, v₁), false) =>
        match S with
        | [] => True
        | t₂ :: rest => (t₂.2.2 = v₁ ∨ t₂.2.2 = t₂.2.1) ∧ ∀ t ∈ rest, t.2.2 = v₁
      | (some (_p₁, v₁), true) => ∀ t ∈ S, t.2.2 = v₁
  | (none, true), _, _, _, hnone, _ => False.elim (by cases (hnone rfl))
  | s, [], _, _, _, _ => by
    refine ⟨trivial, ?_⟩
    rcases s with ⟨ov, b⟩
    cases ov with
    | none => cases b <;> simp
    | some pv => cases b <;> simp
  | (none, false), (p, v, u) :: rest, seen, _, _, hval => by
    simp only [validSeqFrom, threePortNonGoodPorted] at hval
    rcases hval with ⟨rfl, hrest⟩
    have ih := threePort_validSeqFrom_props (some (p, v), false) rest (v :: seen)
      (fun q w hq => by
        injection hq with hq'
        injection hq' with _ hv
        subst hv
        exact List.mem_cons_self)
      (fun h => by cases h) hrest
    refine ⟨⟨Or.inl rfl, ih.1⟩, ?_⟩
    cases rest with
    | nil => rfl
    | cons t₂ rest' => exact ⟨rfl, ih.2⟩
  | (some (p₁, v₁), false), (p, v, u) :: rest, seen, hseen, _, hval => by
    simp only [validSeqFrom, threePortNonGoodPorted] at hval
    have hv₁ := hseen p₁ v₁ rfl
    by_cases hc : p = p₁ ∨ p.val = (p₁.val + 1) % 3
    · simp only [hc, ↓reduceIte] at hval
      rcases hval with ⟨hu, hrest⟩
      have ih := threePort_validSeqFrom_props (some (p₁, v₁), true) rest (v :: seen)
        (fun q w hq => by
          injection hq with hq'
          injection hq' with _ hv
          subst hv
          exact List.mem_cons_of_mem v hv₁)
        (fun h => by cases h) hrest
      exact ⟨⟨Or.inr (hu ▸ hv₁), ih.1⟩, Or.inl hu.symm, ih.2⟩
    · simp only [hc, ↓reduceIte] at hval
      rcases hval with ⟨hu, hrest⟩
      have ih := threePort_validSeqFrom_props (some (p₁, v₁), true) rest (v :: seen)
        (fun q w hq => by
          injection hq with hq'
          injection hq' with _ hv
          subst hv
          exact List.mem_cons_of_mem v hv₁)
        (fun h => by cases h) hrest
      exact ⟨⟨Or.inl hu.symm, ih.1⟩, Or.inr hu.symm, ih.2⟩
  | (some (p₁, v₁), true), (p, v, u) :: rest, seen, hseen, _, hval => by
    simp only [validSeqFrom, threePortNonGoodPorted] at hval
    rcases hval with ⟨rfl, hrest⟩
    have hv₁ := hseen p₁ v₁ rfl
    have ih := threePort_validSeqFrom_props (some (p₁, v₁), true) rest (v :: seen)
      (fun q w hq => by
        injection hq with hq'
        injection hq' with _ hv
        subst hv
        exact List.mem_cons_of_mem v hv₁)
      (fun h => by cases h) hrest
    refine ⟨⟨Or.inr hv₁, ih.1⟩, fun t ht => ?_⟩
    rcases List.mem_cons.1 ht with rfl | ht'
    · rfl
    · exact ih.2 t ht'

/-- `threePortNonGoodPorted V` is a valid `(3, 2)`-DLSA object for every `[DecidableEq V]`. -/
def threePortNonGoodDLSA (V : Type) [DecidableEq V] : DLSASpec 3 2 V where
  toPortedSpec := threePortNonGoodPorted V
  hn := by decide
  hk := by decide
  seq_validity S hS :=
    (threePort_validSeqFrom_props (none, false) S [] (fun _ _ h => by cases h)
      (fun _ => rfl) hS).1
  seq_agreement S hS := by
    have hp := (threePort_validSeqFrom_props (none, false) S [] (fun _ _ h => by cases h)
      (fun _ => rfl) hS).2
    cases S with
    | nil => simp [SeqKAgreement]
    | cons t₁ rest =>
      cases rest with
      | nil => simp [SeqKAgreement]
      | cons t₂ rest' =>
        simp only at hp
        have hsub : ((t₁ :: t₂ :: rest').map (·.2.2)).toFinset ⊆ {t₁.2.2, t₂.2.2} := by
          intro x hx
          simp only [List.mem_toFinset, List.mem_map] at hx
          rcases hx with ⟨t, ht, rfl⟩
          rcases List.mem_cons.1 ht with rfl | ht
          · simp
          · rcases List.mem_cons.1 ht with rfl | ht
            · simp
            · rw [hp.2.2 t ht]; simp
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

private theorem threePort_after_two {V : Type} (s₀ : SeqStep 3 V) (s₁ : SeqStep 3 V)
    (rest : SeqExec 3 V) :
    (afterSeq (threePortNonGoodPorted V) (threePortNonGoodPorted V).init
      (s₀ :: s₁ :: rest)).2 = true := by
  have hgen : ∀ (p₁ : Fin 3) (v₁ : V) (xs : SeqExec 3 V),
      (afterSeq (threePortNonGoodPorted V) (some (p₁, v₁), true) xs).1 = some (p₁, v₁) ∧
      (afterSeq (threePortNonGoodPorted V) (some (p₁, v₁), true) xs).2 = true := by
    intro p₁ v₁ xs
    induction xs with
    | nil => simp [afterSeq]
    | cons x xs ih => exact ih
  rcases s₀ with ⟨p₀, v₀, u₀⟩
  rcases s₁ with ⟨p₁, v₁, u₁⟩
  simp only [afterSeq, threePortNonGoodPorted]
  by_cases hc : p₁ = p₀ ∨ p₁.val = (p₀.val + 1) % 3
  · simp only [hc, ↓reduceIte]
    exact (hgen p₀ v₀ rest).2
  · simp only [hc, ↓reduceIte]
    exact (hgen p₀ v₀ rest).2

private theorem threePort_after_two_dom {V : Type} (s₀ : SeqStep 3 V) (s₁ : SeqStep 3 V)
    (rest : SeqExec 3 V) :
    ∃ p₀ v₀, afterSeq (threePortNonGoodPorted V) (threePortNonGoodPorted V).init
      (s₀ :: s₁ :: rest) = (some (p₀, v₀), true) := by
  have hgen : ∀ (p₀ : Fin 3) (v₀ : V) (xs : SeqExec 3 V),
      afterSeq (threePortNonGoodPorted V) (some (p₀, v₀), true) xs = (some (p₀, v₀), true) := by
    intro p₀ v₀ xs
    induction xs with
    | nil => rfl
    | cons x xs ih => exact ih
  rcases s₀ with ⟨p₀, v₀, u₀⟩
  rcases s₁ with ⟨p₁, v₁, u₁⟩
  refine ⟨p₀, v₀, ?_⟩
  simp only [afterSeq, threePortNonGoodPorted]
  by_cases hc : p₁ = p₀ ∨ p₁.val = (p₀.val + 1) % 3
  · simp only [hc, ↓reduceIte]; exact hgen p₀ v₀ rest
  · simp only [hc, ↓reduceIte]; exact hgen p₀ v₀ rest

private theorem fin3_not_succ_cycle (p q : Fin 3)
    (hpq : p.val = (q.val + 1) % 3) (hqp : q.val = (p.val + 1) % 3) : False := by
  omega

private theorem fin3_eq_of_two_avoid (p₁ pi pj : Fin 3)
    (hi : ¬ (pi = p₁ ∨ pi.val = (p₁.val + 1) % 3))
    (hj : ¬ (pj = p₁ ∨ pj.val = (p₁.val + 1) % 3)) : pi = pj := by
  have hi1 : pi ≠ p₁ := fun h => hi (Or.inl h)
  have hi2 : pi.val ≠ (p₁.val + 1) % 3 := fun h => hi (Or.inr h)
  have hj1 : pj ≠ p₁ := fun h => hj (Or.inl h)
  have hj2 : pj.val ≠ (p₁.val + 1) % 3 := fun h => hj (Or.inr h)
  apply Fin.ext
  have hp1v : p₁.val < 3 := p₁.isLt
  have piv : pi.val < 3 := pi.isLt
  have pjv : pj.val < 3 := pj.isLt
  have hpi_ne : pi.val ≠ p₁.val := fun h => hi1 (Fin.ext h)
  have hpj_ne : pj.val ≠ p₁.val := fun h => hj1 (Fin.ext h)
  omega

/-- **`3`-Port Sharpness Control (`¬ IsGoodPorted`):**
For every nonempty domain `V`, `threePortNonGoodPorted V` is NOT good (`¬ IsGoodPorted`),
showing `Theorem 29`'s requirement `n ≥ 4` is tight. -/
theorem threePortNonGood_not_good (V : Type) : ¬ IsGoodPorted (threePortNonGoodPorted V) := by
  rintro ⟨S, hS, a, b, pi, pj, hne, hab, hba⟩
  cases S with
  | nil =>
    have hb1 : validSeq (threePortNonGoodPorted V) [(pj, b, b), (pi, a,
        if pi = pj ∨ pi.val = (pj.val + 1) % 3 then b else a)] := by
      simp only [validSeq, validSeqFrom, threePortNonGoodPorted]
      refine ⟨trivial, ?_, trivial⟩
      split_ifs <;> rfl
    have ha1 : validSeq (threePortNonGoodPorted V) [(pi, a, a)] := by
      simp [validSeq, validSeqFrom, threePortNonGoodPorted]
    have hneq := hab b _ a (by simpa using hb1) (by simpa using ha1)
    have hci : pi = pj ∨ pi.val = (pj.val + 1) % 3 := by
      by_contra hno
      simp [hno] at hneq
    have hpi : pi.val = (pj.val + 1) % 3 := hci.elim (fun h => False.elim (hne h)) id
    have ha2 : validSeq (threePortNonGoodPorted V) [(pi, a, a), (pj, b,
        if pj = pi ∨ pj.val = (pi.val + 1) % 3 then a else b)] := by
      simp only [validSeq, validSeqFrom, threePortNonGoodPorted]
      refine ⟨trivial, ?_, trivial⟩
      split_ifs <;> rfl
    have hb2 : validSeq (threePortNonGoodPorted V) [(pj, b, b)] := by
      simp [validSeq, validSeqFrom, threePortNonGoodPorted]
    have hneq2 := hba a _ b (by simpa using ha2) (by simpa using hb2)
    have hcj : pj = pi ∨ pj.val = (pi.val + 1) % 3 := by
      by_contra hno
      simp [hno] at hneq2
    have hpj : pj.val = (pi.val + 1) % 3 := hcj.elim (fun h => False.elim (hne h.symm)) id
    exact fin3_not_succ_cycle pi pj hpi hpj
  | cons s₀ rest =>
    cases rest with
    | nil =>
      rcases s₀ with ⟨p₁, v₁, u₁⟩
      have hu₁ : u₁ = v₁ := by
        simp [validSeq, validSeqFrom, threePortNonGoodPorted] at hS
        exact hS.symm
      subst u₁
      obtain ⟨b', hb'⟩ := seq_total (threePortNonGoodPorted V) hS pj b
      obtain ⟨a', ha'⟩ := seq_total (threePortNonGoodPorted V) hb' pi a
      obtain ⟨a'', ha''⟩ := seq_total (threePortNonGoodPorted V) hS pi a
      have ha'v : a' = v₁ := by
        rw [validSeq_append] at ha'
        have hdom := threePort_after_two_dom (p₁, v₁, v₁) (pj, b, b') []
        rcases hdom with ⟨p₀, v₀, hp₀⟩
        have heq0 : (p₀, v₀) = (p₁, v₁) := by
          simp only [afterSeq, threePortNonGoodPorted] at hp₀
          by_cases hc : pj = p₁ ∨ pj.val = (p₁.val + 1) % 3 <;>
            simp only [hc, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hp₀ <;>
            exact Prod.ext hp₀.1.1.symm hp₀.1.2.symm
        rw [heq0] at hp₀
        have ha'2 := ha'.2
        simp only [List.singleton_append] at ha'2
        rw [hp₀] at ha'2
        simp [validSeqFrom, threePortNonGoodPorted] at ha'2
        exact ha'2.symm
      have hne_i : a' ≠ a'' := hab b' a' a'' (by simpa [List.append_assoc] using ha') ha''
      have hi : ¬ (pi = p₁ ∨ pi.val = (p₁.val + 1) % 3) := by
        intro hc
        rw [validSeq_append] at ha''
        simp only [afterSeq, validSeqFrom, threePortNonGoodPorted, hc, ↓reduceIte] at ha''
        exact hne_i (ha'v.trans ha''.2.1)
      obtain ⟨a0', ha0'⟩ := seq_total (threePortNonGoodPorted V) hS pi a
      obtain ⟨b0', hb0'⟩ := seq_total (threePortNonGoodPorted V) ha0' pj b
      obtain ⟨b0'', hb0''⟩ := seq_total (threePortNonGoodPorted V) hS pj b
      have hb0'v : b0' = v₁ := by
        rw [validSeq_append] at hb0'
        have hdom := threePort_after_two_dom (p₁, v₁, v₁) (pi, a, a0') []
        rcases hdom with ⟨p₀, v₀, hp₀⟩
        have heq0 : (p₀, v₀) = (p₁, v₁) := by
          simp only [afterSeq, threePortNonGoodPorted] at hp₀
          by_cases hc : pi = p₁ ∨ pi.val = (p₁.val + 1) % 3 <;>
            simp only [hc, ↓reduceIte, Prod.mk.injEq, Option.some.injEq] at hp₀ <;>
            exact Prod.ext hp₀.1.1.symm hp₀.1.2.symm
        rw [heq0] at hp₀
        have hb0'2 := hb0'.2
        simp only [List.singleton_append] at hb0'2
        rw [hp₀] at hb0'2
        simp [validSeqFrom, threePortNonGoodPorted] at hb0'2
        exact hb0'2.symm
      have hne_j : b0' ≠ b0'' := hba a0' b0' b0'' (by simpa [List.append_assoc] using hb0') hb0''
      have hj : ¬ (pj = p₁ ∨ pj.val = (p₁.val + 1) % 3) := by
        intro hc
        rw [validSeq_append] at hb0''
        simp only [afterSeq, validSeqFrom, threePortNonGoodPorted, hc, ↓reduceIte] at hb0''
        exact hne_j (hb0'v.trans hb0''.2.1)
      exact hne (fin3_eq_of_two_avoid p₁ pi pj hi hj)
    | cons s₁ rest' =>
      obtain ⟨p₀, v₀, hs⟩ := threePort_after_two_dom s₀ s₁ rest'
      obtain ⟨b', hb'⟩ := seq_total (threePortNonGoodPorted V) hS pj b
      obtain ⟨a', ha'⟩ := seq_total (threePortNonGoodPorted V) hb' pi a
      obtain ⟨a'', ha''⟩ := seq_total (threePortNonGoodPorted V) hS pi a
      have ha''v : a'' = v₀ := by
        rw [validSeq_append] at ha''
        rw [hs] at ha''
        simp [validSeqFrom, threePortNonGoodPorted] at ha''
        exact ha''.2.symm
      have ha'v : a' = v₀ := by
        rw [validSeq_append] at hb'
        rw [validSeq_append] at ha'
        have hstep : afterSeq (threePortNonGoodPorted V) (threePortNonGoodPorted V).init
            ((s₀ :: s₁ :: rest') ++ [(pj, b, b')]) = (some (p₀, v₀), true) := by
          rw [afterSeq_append, hs]
          rfl
        rw [hstep] at ha'
        simp [validSeqFrom, threePortNonGoodPorted] at ha'
        exact ha'.2.symm
      exact hab b' a' a'' (by simpa [List.append_assoc] using ha') ha'' (ha'v.trans ha''v.symm)

/-- **Combined `3`-Port & `pj ≠ pk` Negative Control:**
On `threePortNonGoodDLSA (Fin 3)` (`n = 3`, not good):
1. `Claim 29.1`'s full 3-cycle holds on `(p1 = 0, a = 0)`, `(p2 = 2, b = 1)`, `(p3 = 1, c = 2)`
   while `Lemma 28` itself holds whenever `pj ≠ pk`;
2. Dropping `pj ≠ pk` (`pj = pk = 2`) violates `Lemma 28`, because both `(2, 1) ↛ (0, 0)` and
   `(2, 2) ↛ (0, 0)` hold for distinct `0, 1, 2`. -/
theorem threePortNonGood_pj_eq_pk_and_3port_control :
    ¬ IsGoodPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec ∧
    (¬ NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 2 1 0 0 ∧
      NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 1 2 0 0 ∧
      ¬ NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 0 0 1 2 ∧
      NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 2 1 1 2 ∧
      ¬ NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 1 2 2 1 ∧
      NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 0 0 2 1) ∧
    (¬ NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 2 1 0 0 ∧
      ¬ NoticesPorted (threePortNonGoodDLSA (Fin 3)).toPortedSpec 2 2 0 0) := by
  let O := threePortNonGoodDLSA (Fin 3)
  have hNG : ¬ IsGoodPorted O.toPortedSpec := threePortNonGood_not_good (Fin 3)
  have h21_00 : ¬ NoticesPorted O.toPortedSpec 2 1 0 0 := by
    rw [(observation25 O 2 0 (by decide : (1 : Fin 3) ≠ 0)).2]
    simp [O, threePortNonGoodDLSA, validSeq, validSeqFrom, threePortNonGoodPorted]
  have hC := claim29_1 O hNG (by decide : (0 : Fin 3) ≠ 2) (by decide : (0 : Fin 3) ≠ 1)
    (by decide : (2 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 1) (by decide : (0 : Fin 3) ≠ 2)
    (by decide : (1 : Fin 3) ≠ 2) h21_00
  have h22_00 : ¬ NoticesPorted O.toPortedSpec 2 2 0 0 := by
    rw [(observation25 O 2 0 (by decide : (2 : Fin 3) ≠ 0)).2]
    simp [O, threePortNonGoodDLSA, validSeq, validSeqFrom, threePortNonGoodPorted]
  exact ⟨hNG, ⟨h21_00, hC.1, hC.2.1, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩, ⟨h21_00, h22_00⟩⟩

/-- **`|I| = 2` Domain Sharpness Control for `(4, 2)`-DLSA (`Theorem 29` / `Theorem 31`):**
Over the 2-element value domain `Bool`, `idDLSASpec 4` is a valid `(4, 2)`-DLSA object that cannot
solve 2-consensus via any `ClientWellFormed` protocol. -/
theorem four_two_two_val_no_2consensus :
    (idDLSASpec 4 (by decide)).hn = (by decide : 1 ≤ 4) ∧
    (idDLSASpec 4 (by decide)).hk = (by decide : 1 ≤ 2) ∧
    ¬ CanSolve2ConsensusWF (idDLSASpec 4 (by decide)).toPortedSpec :=
  ⟨rfl, rfl, (idDLSASpec_no_2consensus 4 (by decide)).2⟩

end PortAndDomainSharpness

end PNP.PiovezanHT19FourTwoAndDetObjTheorem
