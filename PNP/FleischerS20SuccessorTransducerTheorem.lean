/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ang87DFAMyhillNerodeCore
import PNP.EM65FiniteTransducerCore
import PNP.FleischerS20LexSmallestFactorCore
import PNP.FleischerS20LexSmallestStateComplexityTheorem
import PNP.KutribMW24NFAtoXNFAHankelTheorem
import PNP.KutribMW24UnaryXNFACore
import PNP.KutribMW24UnaryXNFADeterminizationCore
import PNP.RS59FiniteAutomataCore

/-!
# State Complexity of Computing `L`-Successors (Fleischer & Shallit 2020, Section 4)

This module formalizes Section 4 (Theorem 12, Corollaries 13–14, Theorem 15, Lemma 16,
Theorems 17–18, and Corollary 19) of:
- Lukas Fleischer and Jeffrey Shallit,
  *The State Complexity of Lexicographically Smallest Words and Computing Successors*,
  DLT 2020 (`doi:10.1007/978-3-030-48516-0_7`), IJFCS 2021 (`doi:10.1142/s0129054121420028`),
  and `arXiv:2003.08249v1` (`doi:10.48550/arXiv.2003.08249`).

## Main Contents

1. **`L`-Successors and Unambiguous Automata/Transducers (`Section 1`):**
   Defines `IsLSuccessor`, `IsLMaximal`, `IsLengthPreserving`, `IsLengthIncreasing`,
   concrete run semantics and unambiguity for `RS59NFA` (`IsUnambiguousNFA`) and normalized
   finite-state transducers `NormFST` (`NormFSTRun`, `IsAcceptingFSTRun`,
   `IsUnambiguousNormFST`), plus the exact factorization of length-preserving `L`-successors.
2. **Thin-Language Comparison UFAs (`Section 2`, Theorem 12):**
   Constructs `2n`-state unambiguous finite automata (`ufaLe`, `ufaGe`) recognizing
   `L_≤` and `L_≥` for any thin language accepted by an `n`-state DFA.
3. **Missing-Length DFA and Repaired `B_≥(L)` UFA (`Section 3`, Corollaries 14 & 13):**
   Constructs a Chrobak-determinized `(2n^2 + 1 + landauF n)`-state DFA for
   `X(L) = { u | ∀ v ∈ L, |v| ≠ |u| }` (Corollary 14) and repairs Corollary 13 for
   `B_≥(L) = { v | ∀ u ∈ L, |u| = |v| → u ≤ v }` as the strictly disjoint union
   `(B(L))_≥ ⊔ X(L)`, preserving exactness on lengths absent from `L` and unambiguity.
4. **Repaired Length-Preserving Successor Transducer (`Section 4`, Theorem 15):**
   Avoids the `F(n)^{|Σ|-2}` product blowup across intermediate letters `a < c < b` by
   building a single `(n + 1)`-state union unary NFA per `(q, a, b)` and determinizing once
   via Chrobak normal form, yielding an unambiguous length-preserving `NormFST` with
   subexponential state complexity for every fixed finite alphabet.
5. **Padding and Full Unambiguous Successor Transducer (`Section 5`, Lemma 16 & Theorem 17):**
   Formalizes the `(n + 2)`-state padded DFA `padDFA M` for `⋄^* L(M)`, proves Lemma 16
   (`|v| ≤ |u| + n` and exact padded-successor correspondence), and proves Theorem 17 via
   product with an `(n + 1)`-state input filter for `⋄^n Σ^*` and injective `⋄ ↦ ε`
   stripping (free of ε-input cycles and strictly unambiguous).
6. **Repaired Primorial Transducer Lower Bound and Summary (`Section 6`, Thm 18 & Cor 19):**
   Constructs the `(2 + ∑_{i < k} p_i)`-state DFA `thm18DFA k` over `{#, d_0, ..., d_{k-1}}`
   and proves that any `NormFST` computing the `L`-successor relation has at least
   `∏_{i < k} p_i` states via the repaired input `d_{k-1} #^{3 P_k} ↦ d_0 #^{3 P_k + 2}`,
   yielding matching `landauG (n - 2)`, `2 ^ √((n - 2) / 4)`, and superpolynomial bounds.
-/

set_option autoImplicit false

namespace PNP.FleischerS20SuccessorTransducerTheorem

open PNP.Ang87DFAMyhillNerodeCore
open PNP.RS59FiniteAutomataCore
open PNP.EM65FiniteTransducerCore
open PNP.KutribMW24UnaryXNFACore
open PNP.KutribMW24UnaryXNFADeterminizationCore
open PNP.KutribMW24NFAtoXNFAHankelTheorem
open PNP.FleischerS20LexSmallestFactorCore
open PNP.FleischerS20LexSmallestStateComplexityTheorem

/-! ## Section 1: `L`-Successors and Unambiguous Runs for `RS59NFA` and `NormFST` -/

-- Helper: negation equivalence for `radixLt` and `radixLe`.
private theorem radixLt_iff_not_radixLe {α : Type} [LinearOrder α] (u v : List α) :
    radixLt u v ↔ ¬ radixLe v u := by
  rw [radixLe_iff_not_radixLt, not_not]

-- Helper: `dfaLangProp` unfolds directly to `M.accept (M.runFrom M.start w) = true`.
private theorem dfaLangProp_iff_accept_runFrom {α Q : Type} (M : AngDFA α Q) (w : List α) :
    dfaLangProp M w ↔ M.accept (M.runFrom M.start w) = true := Iff.rfl

/-- `v` is the `L`-successor of `u` in radix order: `v ∈ L`, `u <_{rad} v`, and every
word `w ∈ L` with `u <_{rad} w` satisfies `v ≤_{rad} w`. -/
def IsLSuccessor {α : Type} [LinearOrder α] (L : List α → Prop) (u v : List α) : Prop :=
  L v ∧ radixLt u v ∧ ∀ w : List α, L w → radixLt u w → radixLe v w

/-- `u` is `L`-maximal if no word in `L` is strictly larger than `u` in radix order. -/
def IsLMaximal {α : Type} [LinearOrder α] (L : List α → Prop) (u : List α) : Prop :=
  ∀ w : List α, L w → radixLe w u

/-- `u` is `L`-length-preserving if its `L`-successor exists and has the same length as `u`. -/
def IsLengthPreserving {α : Type} [LinearOrder α] (L : List α → Prop) (u : List α) : Prop :=
  ∃ v : List α, IsLSuccessor L u v ∧ v.length = u.length

/-- `u` is `L`-length-increasing if its `L`-successor exists and is strictly longer than `u`. -/
def IsLengthIncreasing {α : Type} [LinearOrder α] (L : List α → Prop) (u : List α) : Prop :=
  ∃ v : List α, IsLSuccessor L u v ∧ u.length < v.length

/-- The `L`-successor of any word `u` is unique if it exists. -/
theorem isLSuccessor_unique {α : Type} [LinearOrder α] {L : List α → Prop} {u v₁ v₂ : List α}
    (h₁ : IsLSuccessor L u v₁) (h₂ : IsLSuccessor L u v₂) : v₁ = v₂ :=
  radixLe_antisymm (h₁.2.2 v₂ h₂.1 h₂.2.1) (h₂.2.2 v₁ h₁.1 h₁.2.1)

/-- Over any finite linearly ordered alphabet, every non-`L`-maximal word admits an
`L`-successor. -/
theorem exists_isLSuccessor_of_exists_gt {α : Type} [Fintype α] [LinearOrder α]
    {L : List α → Prop} {u : List α} (hex : ∃ w : List α, L w ∧ radixLt u w) :
    ∃ v : List α, IsLSuccessor L u v := by
  classical
  have hex_len : ∃ k : ℕ, ∃ w : List α, L w ∧ radixLt u w ∧ w.length = k := by
    obtain ⟨w, hwL, hwgt⟩ := hex; exact ⟨w.length, w, hwL, hwgt, rfl⟩
  let k₀ := Nat.find hex_len
  obtain ⟨w₀, hw₀L, hw₀gt, hw₀len⟩ := Nat.find_spec hex_len
  let L' : List α → Prop := fun w => L w ∧ radixLt u w
  obtain ⟨v, hv_min, hv_len, _⟩ := exists_lexSmallest_of_mem (L := L') ⟨hw₀L, hw₀gt⟩
  refine ⟨v, hv_min.1.1, hv_min.1.2, fun w hwL hwgt => ?_⟩
  have hk₀_le : k₀ ≤ w.length := Nat.find_min' hex_len ⟨w, hwL, hwgt, rfl⟩
  have hv_k₀ : v.length = k₀ := hv_len.trans hw₀len
  rcases Nat.eq_or_lt_of_le hk₀_le with hlen_eq | hlen_lt
  · exact hv_min.2 w ⟨hwL, hwgt⟩ (hlen_eq.symm.trans hv_k₀.symm)
  · exact Or.inr (Or.inl (hv_k₀.symm ▸ hlen_lt))

/-- Every non-`L`-maximal word has a unique `L`-successor that is either length-preserving or
length-increasing. -/
theorem lengthPreserving_or_lengthIncreasing_of_not_maximal {α : Type} [Fintype α]
    [LinearOrder α] {L : List α → Prop} {u : List α} (h : ¬ IsLMaximal L u) :
    IsLengthPreserving L u ∨ IsLengthIncreasing L u := by
  have hex : ∃ w : List α, L w ∧ radixLt u w := by
    unfold IsLMaximal at h; push Not at h
    obtain ⟨w, hwL, hnotle⟩ := h
    exact ⟨w, hwL, (radixLt_iff_not_radixLe u w).mpr hnotle⟩
  obtain ⟨v, hv⟩ := exists_isLSuccessor_of_exists_gt hex
  have hle : u.length ≤ v.length := by
    rcases hv.2.1 with hlt | ⟨heq, _⟩
    · exact Nat.le_of_lt hlt
    · exact le_of_eq heq
  rcases Nat.eq_or_lt_of_le hle with heq | hlt
  · exact Or.inl ⟨v, hv, heq.symm⟩
  · exact Or.inr ⟨v, hv, hlt⟩

private theorem lexLt_append_left_iff {α : Type} [LinearOrder α] (p u v : List α) :
    lexLt (p ++ u) (p ++ v) ↔ lexLt u v := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, lexLt_cons_cons, lt_self_iff_false, false_or, true_and]; exact ih

private theorem radixLe_append_left_iff {α : Type} [LinearOrder α] (p : List α) {u v : List α}
    (hlen : u.length = v.length) : radixLe (p ++ u) (p ++ v) ↔ radixLe u v := by
  unfold radixLe radixLt
  simp only [List.length_append, hlen, lt_self_iff_false, false_or, true_and,
    List.append_cancel_left_eq, lexLt_append_left_iff]

private theorem mismatch_factor_unique {α : Type} {p₁ p₂ s₁ s₂ t₁ t₂ : List α} {a₁ a₂ b₁ b₂ : α}
    (hu : p₁ ++ a₁ :: s₁ = p₂ ++ a₂ :: s₂) (hv : p₁ ++ b₁ :: t₁ = p₂ ++ b₂ :: t₂)
    (h1 : a₁ ≠ b₁) (h2 : a₂ ≠ b₂) : p₁ = p₂ ∧ a₁ = a₂ ∧ b₁ = b₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
      cases p₂ with
      | nil => simp only [List.nil_append, List.cons.injEq] at hu hv; exact ⟨rfl, hu.1, hv.1, hu.2, hv.2⟩
      | cons _ _ =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hu hv
          exact False.elim (h1 (hu.1.trans hv.1.symm))
  | cons c p₁ ih =>
      cases p₂ with
      | nil =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at hu hv
          exact False.elim (h2 (hu.1.symm.trans hv.1))
      | cons d p₂ =>
          simp only [List.cons_append, List.cons.injEq] at hu hv
          rcases hu with ⟨rfl, hu'⟩
          obtain ⟨hp, ha, hb, hs, ht⟩ := ih hu' hv.2
          exact ⟨congrArg (c :: ·) hp, ha, hb, hs, ht⟩

/-- Exact characterization of length-preserving `L`-successors via the split position
`u = p ++ a :: s₁`, `v = p ++ b :: s₂` (`a < b`). -/
theorem isLSuccessor_length_preserving_iff {α : Type} [LinearOrder α]
    (L : List α → Prop) (u v : List α) :
    (IsLSuccessor L u v ∧ v.length = u.length) ↔
      ∃ (p s₁ s₂ : List α) (a b : α),
        u = p ++ a :: s₁ ∧ v = p ++ b :: s₂ ∧ a < b ∧ s₁.length = s₂.length ∧
        (∀ t₁ : List α, L (p ++ a :: t₁) → t₁.length = s₁.length → radixLe t₁ s₁) ∧
        lexSmallest (fun t₂ => L (p ++ b :: t₂)) s₂ ∧
        (∀ c : α, a < c → c < b → ∀ t : List α, L (p ++ c :: t) → t.length ≠ s₁.length) := by
  constructor
  · rintro ⟨⟨hvL, huv, hmin⟩, hvlen⟩
    have hlex : lexLt u v := match huv with | Or.inl hlt => by omega | Or.inr h => h.2
    obtain ⟨p, a, b, s₁, s₂, hu_eq, hv_eq, hslen, hab⟩ := (lexLt_iff_factor hvlen.symm).mp hlex
    refine ⟨p, s₁, s₂, a, b, hu_eq, hv_eq, hab, hslen, ?_, ?_, ?_⟩
    · intro t₁ ht₁L ht₁len
      by_contra hnot
      have hlt_s₁ : radixLt s₁ t₁ := (radixLt_iff_not_radixLe s₁ t₁).mpr hnot
      have hlt_lex : lexLt s₁ t₁ := match hlt_s₁ with | Or.inl hlt => by omega | Or.inr h => h.2
      have hlen_w : (p ++ a :: t₁).length = u.length := by rw [hu_eq]; simp [ht₁len]
      have hu_lt_w : radixLt u (p ++ a :: t₁) := Or.inr ⟨hlen_w.symm, by
        rw [hu_eq, lexLt_append_left_iff, lexLt_cons_cons]; exact Or.inr ⟨rfl, hlt_lex⟩⟩
      have hw_lt_v : radixLt (p ++ a :: t₁) v := Or.inr ⟨by rw [hlen_w, hvlen], by
        rw [hv_eq, lexLt_append_left_iff, lexLt_cons_cons]; exact Or.inl hab⟩
      exact (radixLe_iff_not_radixLt _ _).mp (hmin _ ht₁L hu_lt_w) hw_lt_v
    · refine ⟨by show L (p ++ b :: s₂); rw [← hv_eq]; exact hvL, fun t₂ ht₂L ht₂len => ?_⟩
      have hlen_w : (p ++ b :: t₂).length = u.length := by rw [hu_eq]; simp [ht₂len, hslen]
      have hu_lt_w : radixLt u (p ++ b :: t₂) := Or.inr ⟨hlen_w.symm, by
        rw [hu_eq, lexLt_append_left_iff, lexLt_cons_cons]; exact Or.inl hab⟩
      have hle_vw := hmin _ ht₂L hu_lt_w
      rw [hv_eq, radixLe_append_left_iff p (by simp [ht₂len])] at hle_vw
      have hnot_lt : ¬ radixLt (b :: t₂) (b :: s₂) := (radixLe_iff_not_radixLt _ _).mp hle_vw
      rw [radixLe_iff_not_radixLt]
      intro hlt; apply hnot_lt
      rcases hlt with hbad | ⟨_, hlex⟩
      · omega
      · exact Or.inr ⟨by simp [ht₂len], by rw [lexLt_cons_cons]; exact Or.inr ⟨rfl, hlex⟩⟩
    · intro c hac hcb t htL htlen
      have hlen_w : (p ++ c :: t).length = u.length := by rw [hu_eq]; simp [htlen]
      have hu_lt_w : radixLt u (p ++ c :: t) := Or.inr ⟨hlen_w.symm, by
        rw [hu_eq, lexLt_append_left_iff, lexLt_cons_cons]; exact Or.inl hac⟩
      have hw_lt_v : radixLt (p ++ c :: t) v := Or.inr ⟨by rw [hlen_w, hvlen], by
        rw [hv_eq, lexLt_append_left_iff, lexLt_cons_cons]; exact Or.inl hcb⟩
      exact (radixLe_iff_not_radixLt _ _).mp (hmin _ htL hu_lt_w) hw_lt_v
  · rintro ⟨p, s₁, s₂, a, b, rfl, rfl, hab, hslen, hB, hS, hX⟩
    have hvlen : (p ++ b :: s₂).length = (p ++ a :: s₁).length := by simp [hslen]
    refine ⟨⟨hS.1, Or.inr ⟨hvlen.symm, by
        rw [lexLt_append_left_iff, lexLt_cons_cons]; exact Or.inl hab⟩, ?_⟩, hvlen⟩
    intro w hwL huw
    rcases huw with hlen_lt | ⟨hlen_eq, hlex_uw⟩
    · exact Or.inr (Or.inl (by omega))
    · obtain ⟨q, x, y, r₁, r₂, hu_q, hw_q, hrlen, hxy⟩ := (lexLt_iff_factor hlen_eq).mp hlex_uw
      rcases lt_trichotomy q.length p.length with hlt | heq | hgt
      · have hp_eq : p = q ++ x :: (p.drop (q.length + 1)) := by
          have hqp : p.take q.length = q := by
            have h1 := congrArg (List.take q.length) hu_q
            rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at h1; simpa using h1
          have hget : p[q.length]'hlt = x := by
            have h1 : (p ++ a :: s₁)[q.length]'(by simp; omega) = p[q.length]'hlt :=
              List.getElem_append_left hlt
            have h2 : (q ++ x :: r₁)[q.length]'(by simp) = x := by simp
            rw [← h1, ← h2]; congr 1
          conv_lhs => rw [← List.take_append_drop q.length p, hqp, List.drop_eq_getElem_cons hlt, hget]
        refine Or.inr (Or.inr ⟨by omega, ?_⟩)
        rw [hp_eq, List.append_assoc, List.cons_append, hw_q, lexLt_append_left_iff, lexLt_cons_cons]
        exact Or.inl hxy
      · have hqp : p = q := by
          have h1 := congrArg (List.take p.length) hu_q
          rw [List.take_left, heq.symm, List.take_left] at h1
          exact h1
        subst hqp
        rw [List.append_cancel_left_eq, List.cons.injEq] at hu_q
        rcases hu_q with ⟨rfl, rfl⟩
        rcases lt_trichotomy y b with hyb | rfl | hby
        · exact False.elim (hX y hxy hyb r₂ (by rw [← hw_q]; exact hwL) hrlen.symm)
        · rw [hw_q, radixLe_append_left_iff p (by simp; omega)]
          have hle := hS.2 r₂ (by show L (p ++ y :: r₂); rw [← hw_q]; exact hwL) (by omega)
          rcases hle with rfl | hlt_s₂
          · exact Or.inl rfl
          · rcases hlt_s₂ with hbad | ⟨_, hlex_s₂⟩
            · omega
            · exact Or.inr (Or.inr ⟨by simp; omega, by rw [lexLt_cons_cons]; exact Or.inr ⟨rfl, hlex_s₂⟩⟩)
        · exact Or.inr (Or.inr ⟨by omega, by
            rw [hw_q, lexLt_append_left_iff, lexLt_cons_cons]; exact Or.inl hby⟩)
      · have hpa : q.take (p.length + 1) = p ++ [a] := by
          have h1 := congrArg (List.take (p.length + 1)) hu_q
          rw [List.take_append_of_le_length hgt] at h1
          rw [← h1, show p ++ a :: s₁ = (p ++ [a]) ++ s₁ by simp,
            List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        let q' := q.drop (p.length + 1)
        have hq_eq : q = p ++ a :: q' := by
          have := (List.take_append_drop (p.length + 1) q).symm; rw [hpa] at this; simpa [q'] using this
        have hs₁_eq : s₁ = q' ++ x :: r₁ := by
          rw [hq_eq, List.append_assoc, List.cons_append, List.append_cancel_left_eq,
            List.cons.injEq] at hu_q; exact hu_q.2
        let t₁ := q' ++ y :: r₂
        have hw_eq' : w = p ++ a :: t₁ := by rw [hw_q, hq_eq]; simp [t₁]
        have ht₁_len : t₁.length = s₁.length := by rw [hs₁_eq]; simp [t₁, hrlen]
        have hle_t₁ := hB t₁ (by rw [← hw_eq']; exact hwL) ht₁_len
        have hlt_s₁ : radixLt s₁ t₁ := Or.inr ⟨ht₁_len.symm, by
          rw [hs₁_eq]; dsimp only [t₁]; rw [lexLt_append_left_iff, lexLt_cons_cons]; exact Or.inl hxy⟩
        exact False.elim ((radixLe_iff_not_radixLt _ _).mp hle_t₁ hlt_s₁)

/-- A concrete accepting run of an `RS59NFA` on word `w`: a state trace
`r : Fin (w.length + 1) → Q` starting in `N.start`, ending in `N.accept`, and following
valid transitions at every index. -/
def IsAcceptingNFARun {Q α : Type} (N : RS59NFA Q α) (w : List α)
    (r : Fin (w.length + 1) → Q) : Prop :=
  N.start (r 0) = true ∧ N.accept (r (Fin.last w.length)) = true ∧
    ∀ i : Fin w.length, N.step (r i.castSucc) w[i] (r i.succ) = true

/-- An `RS59NFA` is unambiguous (a UFA) if every input word has at most one accepting run. -/
def IsUnambiguousNFA {Q α : Type} (N : RS59NFA Q α) : Prop :=
  ∀ (w : List α) (r₁ r₂ : Fin (w.length + 1) → Q),
    IsAcceptingNFARun N w r₁ → IsAcceptingNFARun N w r₂ → r₁ = r₂

/-- Bridge between `RS59NFA.reaches` and explicit state traces. -/
theorem nfa_reaches_iff_exists_trace {Q α : Type} (N : RS59NFA Q α) (q₀ q₁ : Q) (w : List α) :
    N.reaches q₀ w q₁ ↔
      ∃ r : Fin (w.length + 1) → Q,
        r 0 = q₀ ∧ r (Fin.last w.length) = q₁ ∧
        ∀ i : Fin w.length, N.step (r i.castSucc) w[i] (r i.succ) = true := by
  induction w generalizing q₀ with
  | nil =>
      constructor
      · intro h; exact ⟨fun _ => q₀, rfl, h, fun i => Fin.elim0 i⟩
      · rintro ⟨r, hr0, hrl, _⟩; exact hr0.symm.trans hrl
  | cons a w ih =>
      constructor
      · rintro ⟨qm, hstep, hrest⟩
        obtain ⟨r, hr0, hrl, hrstep⟩ := (ih qm).mp hrest
        refine ⟨Fin.cons q₀ r, by simp, by simpa using hrl, fun i => ?_⟩
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa [hr0] using hstep
        · simpa using hrstep j
      · rintro ⟨r, hr0, hrl, hrstep⟩
        refine ⟨r ⟨1, by simp⟩, ?_, (ih (r ⟨1, by simp⟩)).mpr ⟨fun j => r j.succ, rfl, ?_, ?_⟩⟩
        · simpa [hr0] using hrstep ⟨0, by simp⟩
        · simpa using hrl
        · intro j; simpa using hrstep j.succ

/-- Bridge between `RS59NFA.accepts` and `IsAcceptingNFARun`. -/
theorem nfa_accepts_iff_exists_run {Q α : Type} (N : RS59NFA Q α) (w : List α) :
    N.accepts w ↔ ∃ r : Fin (w.length + 1) → Q, IsAcceptingNFARun N w r := by
  constructor
  · rintro ⟨q₀, q₁, hst, hreach, hfin⟩
    obtain ⟨r, hr0, hrl, hrstep⟩ := (nfa_reaches_iff_exists_trace N q₀ q₁ w).mp hreach
    exact ⟨r, hr0.symm ▸ hst, hrl.symm ▸ hfin, hrstep⟩
  · rintro ⟨r, hst, hfin, hrstep⟩
    exact ⟨r 0, r (Fin.last w.length), hst,
      (nfa_reaches_iff_exists_trace N _ _ w).mpr ⟨r, rfl, rfl, hrstep⟩, hfin⟩

/-- Embeds any `AngDFA` into an unambiguous `RS59NFA` on the same state space. -/
def angDFAToNFA {α Q : Type} [DecidableEq Q] (M : AngDFA α Q) : RS59NFA Q α where
  start := fun q => decide (q = M.start)
  step := fun q a q' => decide (M.step q a = q')
  accept := M.accept

/-- Every accepting run of `angDFAToNFA M` on `w` equals the deterministic state trace of `M`. -/
theorem angDFAToNFA_run_eq {α Q : Type} [DecidableEq Q] (M : AngDFA α Q) (w : List α)
    (r : Fin (w.length + 1) → Q) (hr : IsAcceptingNFARun (angDFAToNFA M) w r)
    (i : Fin (w.length + 1)) : r i = M.runFrom M.start (w.take i.val) := by
  rcases hr with ⟨hst, _, hstep⟩
  simp only [angDFAToNFA, decide_eq_true_eq] at hst hstep
  have haux : ∀ k : ℕ, (hk : k ≤ w.length) →
      r ⟨k, Nat.lt_succ_of_le hk⟩ = M.runFrom M.start (w.take k) := by
    intro k
    induction k with
    | zero => intro _; simpa using hst
    | succ k ih =>
        intro hk
        rw [List.take_succ_eq_append_getElem hk, AngDFA.runFrom_append, AngDFA.runFrom_cons,
          AngDFA.runFrom_nil, ← ih (Nat.le_of_lt hk)]
        exact (hstep ⟨k, hk⟩).symm
  exact haux i.val (Nat.le_of_lt_succ i.isLt)

/-- `angDFAToNFA M` accepts `dfaLangProp M`. -/
theorem angDFAToNFA_accepts {α Q : Type} [DecidableEq Q] (M : AngDFA α Q) (w : List α) :
    (angDFAToNFA M).accepts w ↔ dfaLangProp M w := by
  rw [nfa_accepts_iff_exists_run, dfaLangProp_iff_accept_runFrom]
  constructor
  · rintro ⟨r, hr⟩
    have hlast := angDFAToNFA_run_eq M w r hr (Fin.last w.length)
    simp only [Fin.val_last, List.take_length] at hlast
    rw [← hlast]; exact hr.2.1
  · intro hw
    refine ⟨fun i => M.runFrom M.start (w.take i.val), by simp [angDFAToNFA], ?_, fun i => ?_⟩
    · simpa [angDFAToNFA] using hw
    · simp only [angDFAToNFA, decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ]
      rw [List.take_succ_eq_append_getElem i.isLt, AngDFA.runFrom_append,
        AngDFA.runFrom_cons, AngDFA.runFrom_nil]
      rfl

/-- `angDFAToNFA M` is unambiguous. -/
theorem angDFAToNFA_unambiguous {α Q : Type} [DecidableEq Q] (M : AngDFA α Q) :
    IsUnambiguousNFA (angDFAToNFA M) := fun w r₁ r₂ h₁ h₂ =>
  funext fun i => (angDFAToNFA_run_eq M w r₁ h₁ i).trans (angDFAToNFA_run_eq M w r₂ h₂ i).symm

/-- A concrete run of a normalized finite-state transducer `NormFST Q α β`, given by its
starting state and exact list of normalized transitions. -/
structure NormFSTRun (Q α β : Type) where
  -- Initial state of the run.
  startState : Q
  -- Sequence of transitions traversed by the run.
  edges : List (NormTrans Q α β)
  deriving DecidableEq

/-- Input word consumed along a `NormFSTRun`. -/
def NormFSTRun.inputWord {Q α β : Type} (r : NormFSTRun Q α β) : List α :=
  r.edges.flatMap fun e => optToList e.inp

/-- Output word emitted along a `NormFSTRun`. -/
def NormFSTRun.outputWord {Q α β : Type} (r : NormFSTRun Q α β) : List β :=
  r.edges.flatMap fun e => optToList e.out

/-- Inductive validity predicate asserting that `es` is a valid edge path in `T` from `q` to `q'`. -/
def validFSTEdges {Q α β : Type} (T : NormFST Q α β) :
    Q → List (NormTrans Q α β) → Q → Prop
  | q, [], q' => q = q'
  | q, e :: es, q' => e ∈ T.trans ∧ e.src = q ∧ validFSTEdges T e.dst es q'

/-- Concatenation of valid `NormFST` edge sequences. -/
theorem validFSTEdges_append {Q α β : Type} (T : NormFST Q α β)
    {q₁ q₂ : Q} {es₁ es₂ : List (NormTrans Q α β)} :
    validFSTEdges T q₁ (es₁ ++ es₂) q₂ ↔
      ∃ qm : Q, validFSTEdges T q₁ es₁ qm ∧ validFSTEdges T qm es₂ q₂ := by
  induction es₁ generalizing q₁ with
  | nil => exact ⟨fun h => ⟨q₁, rfl, h⟩, fun ⟨_, rfl, h⟩ => h⟩
  | cons e es₁ ih =>
      simp only [List.cons_append, validFSTEdges]
      constructor
      · rintro ⟨he, hsrc, hrest⟩
        obtain ⟨qm, h1, h2⟩ := (ih (q₁ := e.dst)).mp hrest
        exact ⟨qm, ⟨he, hsrc, h1⟩, h2⟩
      · rintro ⟨qm, ⟨he, hsrc, h1⟩, h2⟩
        exact ⟨he, hsrc, (ih (q₁ := e.dst)).mpr ⟨qm, h1, h2⟩⟩

/-- A `NormFSTRun` is accepting in `T` if it starts in `T.init` and traverses a valid edge
sequence in `T` ending in some state of `T.accept`. -/
def IsAcceptingFSTRun {Q α β : Type} (T : NormFST Q α β) (r : NormFSTRun Q α β) : Prop :=
  r.startState ∈ T.init ∧ ∃ qf ∈ T.accept, validFSTEdges T r.startState r.edges qf

/-- A normalized transducer `T : NormFST Q α β` is unambiguous if every input word admits at
most one accepting run (which in particular uniquely determines the output word). -/
def IsUnambiguousNormFST {Q α β : Type} (T : NormFST Q α β) : Prop :=
  ∀ r₁ r₂ : NormFSTRun Q α β,
    IsAcceptingFSTRun T r₁ → IsAcceptingFSTRun T r₂ → r₁.inputWord = r₂.inputWord → r₁ = r₂

private theorem normFST_run_iff_validEdges {Q α β : Type} (T : NormFST Q α β)
    (q₁ q₂ : Q) (u : List α) (v : List β) :
    T.Run q₁ q₂ u v ↔
      ∃ es : List (NormTrans Q α β),
        validFSTEdges T q₁ es q₂ ∧
        es.flatMap (fun e => optToList e.inp) = u ∧
        es.flatMap (fun e => optToList e.out) = v := by
  constructor
  · intro h
    induction h with
    | nil q => exact ⟨[], rfl, rfl, rfl⟩
    | @step qa qb qc a b u' v' ht _ ih =>
        obtain ⟨es, hval, hin, hout⟩ := ih
        exact ⟨⟨qa, a, b, qb⟩ :: es, ⟨ht, rfl, hval⟩, by simp [hin], by simp [hout]⟩
  · rintro ⟨es, hval, rfl, rfl⟩
    induction es generalizing q₁ with
    | nil => cases hval; exact NormFST.Run.nil _
    | cons e es ih =>
        rcases hval with ⟨he, hsrc, hrest⟩
        subst hsrc
        exact NormFST.Run.step he (ih e.dst hrest)

/-- Exact bridge between `NormFST.rel` and `IsAcceptingFSTRun`. -/
theorem normFST_rel_iff_exists_run {Q α β : Type} (T : NormFST Q α β)
    (u : List α) (v : List β) :
    (u, v) ∈ T.rel ↔
      ∃ r : NormFSTRun Q α β,
        IsAcceptingFSTRun T r ∧ r.inputWord = u ∧ r.outputWord = v := by
  rw [NormFST.mem_rel_iff]
  constructor
  · rintro ⟨q₀, hq₀, qf, hqf, hrun⟩
    obtain ⟨es, hval, hin, hout⟩ := (normFST_run_iff_validEdges T q₀ qf u v).mp hrun
    exact ⟨⟨q₀, es⟩, ⟨hq₀, qf, hqf, hval⟩, hin, hout⟩
  · rintro ⟨⟨q₀, es⟩, ⟨hq₀, qf, hqf, hval⟩, hin, hout⟩
    exact ⟨q₀, hq₀, qf, hqf, (normFST_run_iff_validEdges T q₀ qf u v).mpr ⟨es, hval, hin, hout⟩⟩

/-! ## Section 2: Thin-Language Comparison UFAs (`Theorem 12`) -/

/-- Words `v` admitting a same-length word `u ∈ L` with `v ≤_{rad} u`. -/
def langSameLenLe {α : Type} [LinearOrder α] (L : List α → Prop) (v : List α) : Prop :=
  ∃ u : List α, L u ∧ u.length = v.length ∧ radixLe v u

/-- Words `v` admitting a same-length word `u ∈ L` with `u ≤_{rad} v`. -/
def langSameLenGe {α : Type} [LinearOrder α] (L : List α → Prop) (v : List α) : Prop :=
  ∃ u : List α, L u ∧ u.length = v.length ∧ radixLe u v

/-- Words `v` admitting no strictly larger same-length word in `L` (`B_≥(L)`). -/
def noLargerSameLen {α : Type} [LinearOrder α] (L : List α → Prop) (v : List α) : Prop :=
  ∀ u : List α, L u → u.length = v.length → radixLe u v

/-- The `2n`-state comparison NFA for `L_≤` (Fleischer & Shallit 2020, Theorem 12). -/
def ufaLe {α Q : Type} [Fintype α] [LinearOrder α] [DecidableEq Q]
    (M : AngDFA α Q) : RS59NFA (Q × Bool) α where
  start := fun p => decide (p = (M.start, false))
  step := fun p a p' =>
    match p.2, p'.2 with
    | false, false => decide (M.step p.1 a = p'.1)
    | false, true => decide (∃ b : α, a < b ∧ M.step p.1 b = p'.1)
    | true, false => false
    | true, true => decide (∃ b : α, M.step p.1 b = p'.1)
  accept := fun p => M.accept p.1

private theorem ufaLe_run_induces_word {α Q : Type} [Fintype α] [LinearOrder α] [DecidableEq Q]
    (M : AngDFA α Q) (v : List α) (r : Fin (v.length + 1) → Q × Bool)
    (hr : IsAcceptingNFARun (ufaLe M) v r) :
    ∃ u : List α, dfaLangProp M u ∧ ∃ hlen : u.length = v.length, radixLe v u ∧
      (∀ i : Fin (v.length + 1), (r i).1 = M.runFrom M.start (u.take i.val)) ∧
      (∀ i : Fin v.length, (r i.castSucc).2 = false → (r i.succ).2 = false →
        u[i.val]'(by rw [hlen]; exact i.isLt) = v[i.val]) ∧
      (∀ i : Fin v.length, (r i.castSucc).2 = false → (r i.succ).2 = true →
        v[i.val] < u[i.val]'(by rw [hlen]; exact i.isLt)) ∧
      (∀ i : Fin v.length, (r i.castSucc).2 = true → (r i.succ).2 = true) := by
  classical
  rcases hr with ⟨hst, hfin, hstep⟩
  have hr0 : r 0 = (M.start, false) := by simpa [ufaLe] using hst
  have hchar_ex : ∀ i : Fin v.length,
      ∃ b : α, M.step (r i.castSucc).1 b = (r i.succ).1 ∧
        ((r i.castSucc).2 = false → (r i.succ).2 = false → b = v[i]) ∧
        ((r i.castSucc).2 = false → (r i.succ).2 = true → v[i] < b) ∧
        ((r i.castSucc).2 = true → (r i.succ).2 = true) := by
    intro i
    have hsi := hstep i
    dsimp only [ufaLe] at hsi
    cases h1 : (r i.castSucc).2 <;> cases h2 : (r i.succ).2 <;> simp only [h1, h2] at hsi
    · simp only [decide_eq_true_eq] at hsi
      exact ⟨v[i], hsi, fun _ _ => rfl, fun _ h => by simp at h, fun h => by simp at h⟩
    · simp only [decide_eq_true_eq] at hsi
      obtain ⟨b, hlt, hst_b⟩ := hsi
      exact ⟨b, hst_b, fun _ h => by simp at h, fun _ _ => hlt, fun h => by simp at h⟩
    · simp at hsi
    · simp only [decide_eq_true_eq] at hsi
      obtain ⟨b, hst_b⟩ := hsi
      exact ⟨b, hst_b, fun h => by simp at h, fun h => by simp at h, fun _ => rfl⟩
  let u : List α := List.ofFn fun i : Fin v.length => Classical.choose (hchar_ex i)
  have hu_len : u.length = v.length := by simp [u]
  have hu_get : ∀ i : Fin v.length,
      M.step (r i.castSucc).1 (u[i.val]'(by rw [hu_len]; exact i.isLt)) = (r i.succ).1 ∧
      ((r i.castSucc).2 = false → (r i.succ).2 = false → u[i.val]'(by rw [hu_len]; exact i.isLt) = v[i]) ∧
      ((r i.castSucc).2 = false → (r i.succ).2 = true → v[i] < u[i.val]'(by rw [hu_len]; exact i.isLt)) ∧
      ((r i.castSucc).2 = true → (r i.succ).2 = true) := fun i => by
    simpa [u] using Classical.choose_spec (hchar_ex i)
  have htrace : ∀ k : ℕ, (hk : k ≤ v.length) →
      (r ⟨k, Nat.lt_succ_of_le hk⟩).1 = M.runFrom M.start (u.take k) := by
    intro k
    induction k with
    | zero => intro _; simp [hr0]
    | succ k ih =>
        intro hk
        rw [List.take_succ_eq_append_getElem (by omega), AngDFA.runFrom_append,
          AngDFA.runFrom_cons, AngDFA.runFrom_nil, ← ih (Nat.le_of_lt hk)]
        exact (hu_get ⟨k, hk⟩).1.symm
  have hu_mem : dfaLangProp M u := by
    rw [dfaLangProp_iff_accept_runFrom]
    have hlast := htrace v.length (le_refl _)
    have htl : u.take v.length = u := by rw [← hu_len, List.take_length]
    rw [htl] at hlast
    rw [← hlast]; exact hfin
  have hle_vu : radixLe v u := by
    by_cases hall : ∀ k : ℕ, (hk : k ≤ v.length) → (r ⟨k, Nat.lt_succ_of_le hk⟩).2 = false
    · left
      apply List.ext_getElem hu_len.symm
      intro j hj1 _
      exact ((hu_get ⟨j, hj1⟩).2.1 (hall j (Nat.le_of_lt hj1)) (hall (j + 1) hj1)).symm
    · push Not at hall
      have hex_true : ∃ k : ℕ, ∃ hk : k ≤ v.length, (r ⟨k, Nat.lt_succ_of_le hk⟩).2 = true := by
        obtain ⟨k, hk, hne⟩ := hall; exact ⟨k, hk, Bool.eq_true_of_not_eq_false hne⟩
      let k₀ := Nat.find hex_true
      obtain ⟨hk₀_le, hk₀_true⟩ := Nat.find_spec hex_true
      have hk₀_pos : 0 < k₀ := by
        by_contra h0
        have hk0 : k₀ = 0 := by omega
        have hfin0 : (⟨k₀, Nat.lt_succ_of_le hk₀_le⟩ : Fin (v.length + 1)) = 0 := Fin.ext hk0
        rw [hfin0, hr0] at hk₀_true; simp at hk₀_true
      let j₀ := k₀ - 1
      have hj₀_lt : j₀ < v.length := by omega
      have hbefore : ∀ j : ℕ, (hj : j ≤ j₀) → (r ⟨j, by omega⟩).2 = false := by
        intro j hj
        have hnot := Nat.find_min hex_true (show j < k₀ by omega)
        push Not at hnot
        exact Bool.eq_false_iff.mpr (hnot (by omega))
      right
      refine Or.inr ⟨hu_len.symm, (lexLt_iff_exists_diff hu_len.symm).mpr
        ⟨j₀, hj₀_lt, hu_len.symm ▸ hj₀_lt, fun i hi => ?_, ?_⟩⟩
      · exact ((hu_get ⟨i, by omega⟩).2.1 (hbefore i (by omega)) (hbefore (i + 1) (by omega))).symm
      · have hsucc_true : (r (⟨j₀, hj₀_lt⟩ : Fin v.length).succ).2 = true := by
          have : (⟨j₀, hj₀_lt⟩ : Fin v.length).succ = ⟨k₀, Nat.lt_succ_of_le hk₀_le⟩ :=
            Fin.ext (by simp [j₀]; omega)
          rw [this]; exact hk₀_true
        exact (hu_get ⟨j₀, hj₀_lt⟩).2.2.1 (hbefore j₀ (le_refl _)) hsucc_true
  exact ⟨u, hu_mem, hu_len, hle_vu, fun i => htrace i.val (Nat.le_of_lt_succ i.isLt),
    fun i => (hu_get i).2.1, fun i => (hu_get i).2.2.1, fun i => (hu_get i).2.2.2⟩

/-- `ufaLe M` recognizes `langSameLenLe (dfaLangProp M)` for every DFA `M`. -/
theorem ufaLe_accepts {α Q : Type} [Fintype α] [LinearOrder α] [DecidableEq Q]
    (M : AngDFA α Q) (v : List α) :
    (ufaLe M).accepts v ↔ langSameLenLe (dfaLangProp M) v := by
  rw [nfa_accepts_iff_exists_run]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨u, huM, hulen, hle, _⟩ := ufaLe_run_induces_word M v r hr
    exact ⟨u, huM, hulen, hle⟩
  · rintro ⟨u, huM, hulen, hle⟩
    rcases hle with hvu | hlt
    · subst hvu
      refine ⟨fun i => (M.runFrom M.start (v.take i.val), false), by simp [ufaLe], ?_, fun i => ?_⟩
      · simpa [ufaLe, dfaLangProp_iff_accept_runFrom] using huM
      · simp only [ufaLe, decide_eq_true_eq, Fin.val_castSucc, Fin.val_succ]
        rw [List.take_succ_eq_append_getElem i.isLt, AngDFA.runFrom_append,
          AngDFA.runFrom_cons, AngDFA.runFrom_nil]; rfl
    · have hlex : lexLt v u := match hlt with | Or.inl hbad => by omega | Or.inr h => h.2
      obtain ⟨j₀, hj₀, _, hpre, hlt_j₀⟩ := (lexLt_iff_exists_diff hulen.symm).mp hlex
      refine ⟨fun i => (M.runFrom M.start (u.take i.val), decide (j₀ < i.val)),
        by simp [ufaLe], ?_, fun i => ?_⟩
      · have htl : u.take v.length = u := by rw [← hulen, List.take_length]
        simpa [ufaLe, htl] using (dfaLangProp_iff_accept_runFrom M u).mp huM
      · have hstep_u : M.step (M.runFrom M.start (u.take i.val)) (u[i.val]'(by omega)) =
            M.runFrom M.start (u.take (i.val + 1)) := by
          rw [List.take_succ_eq_append_getElem (by omega), AngDFA.runFrom_append,
            AngDFA.runFrom_cons, AngDFA.runFrom_nil]
        dsimp only [ufaLe, Fin.val_castSucc, Fin.val_succ]
        rcases lt_trichotomy i.val j₀ with hilt | hieq | higt
        · simp only [show ¬ (j₀ < i.val) by omega, show ¬ (j₀ < i.val + 1) by omega,
            decide_false, decide_eq_true_eq]
          rw [show v[i] = u[i.val]'(by omega) from hpre i.val hilt, hstep_u]
        · simp only [show ¬ (j₀ < i.val) by omega, show j₀ < i.val + 1 by omega,
            decide_false, decide_true, decide_eq_true_eq]
          refine ⟨u[i.val]'(by omega), ?_, hstep_u⟩
          have hvi : v[i] = v[j₀]'hj₀ := by simp only [Fin.getElem_fin, hieq]
          have hui : u[i.val]'(by omega) = u[j₀]'(by omega) := by simp only [hieq]
          rw [hvi, hui]; exact hlt_j₀
        · simp only [show j₀ < i.val from higt, show j₀ < i.val + 1 by omega,
            decide_true, decide_eq_true_eq]
          exact ⟨u[i.val]'(by omega), hstep_u⟩

/-- When `L(M)` is thin, `ufaLe M` is unambiguous (`IsUnambiguousNFA`). -/
theorem ufaLe_unambiguous {α Q : Type} [Fintype α] [LinearOrder α] [DecidableEq Q]
    (M : AngDFA α Q) (hthin : IsThin (dfaLangProp M)) :
    IsUnambiguousNFA (ufaLe M) := by
  intro v r₁ r₂ hr₁ hr₂
  obtain ⟨u₁, hu₁M, hu₁len, _, htr₁, heq₁, hlt₁, hmono₁⟩ := ufaLe_run_induces_word M v r₁ hr₁
  obtain ⟨u₂, hu₂M, hu₂len, _, htr₂, heq₂, hlt₂, hmono₂⟩ := ufaLe_run_induces_word M v r₂ hr₂
  have hu_eq : u₁ = u₂ := hthin u₁ u₂ hu₁M hu₂M (hu₁len.trans hu₂len.symm)
  subst hu_eq
  have hsnd : ∀ k : ℕ, (hk : k ≤ v.length) →
      (r₁ ⟨k, Nat.lt_succ_of_le hk⟩).2 = (r₂ ⟨k, Nat.lt_succ_of_le hk⟩).2 := by
    intro k
    induction k with
    | zero =>
        intro _
        have h1 : r₁ 0 = (M.start, false) := by simpa [ufaLe] using hr₁.1
        have h2 : r₂ 0 = (M.start, false) := by simpa [ufaLe] using hr₂.1
        change (r₁ 0).2 = (r₂ 0).2; rw [h1, h2]
    | succ k ih =>
        intro hk
        have hprev := ih (Nat.le_of_lt hk)
        cases hb : (r₁ ⟨k, by omega⟩).2
        · have hb2 : (r₂ ⟨k, by omega⟩).2 = false := hprev.symm.trans hb
          cases h1 : (r₁ ⟨k + 1, Nat.lt_succ_of_le hk⟩).2 <;>
            cases h2 : (r₂ ⟨k + 1, Nat.lt_succ_of_le hk⟩).2
          · rfl
          · have heq := heq₁ ⟨k, hk⟩ hb h1; have hlt := hlt₂ ⟨k, hk⟩ hb2 h2
            rw [heq] at hlt; exact False.elim (lt_irrefl _ hlt)
          · have hlt := hlt₁ ⟨k, hk⟩ hb h1; have heq := heq₂ ⟨k, hk⟩ hb2 h2
            rw [heq] at hlt; exact False.elim (lt_irrefl _ hlt)
          · rfl
        · have hb2 : (r₂ ⟨k, by omega⟩).2 = true := hprev.symm.trans hb
          exact (hmono₁ ⟨k, hk⟩ hb).trans (hmono₂ ⟨k, hk⟩ hb2).symm
  funext i
  exact Prod.ext ((htr₁ i).trans (htr₂ i).symm) (hsnd i.val (Nat.le_of_lt_succ i.isLt))

/-- The `2n`-state comparison NFA for `L_≥`, dual to `ufaLe`. -/
def ufaGe {α Q : Type} [Fintype α] [LinearOrder α] [DecidableEq Q]
    (M : AngDFA α Q) : RS59NFA (Q × Bool) α where
  start := fun p => decide (p = (M.start, false))
  step := fun p a p' =>
    match p.2, p'.2 with
    | false, false => decide (M.step p.1 a = p'.1)
    | false, true => decide (∃ b : α, b < a ∧ M.step p.1 b = p'.1)
    | true, false => false
    | true, true => decide (∃ b : α, M.step p.1 b = p'.1)
  accept := fun p => M.accept p.1

private def dualAlphabetDFA {α Q : Type} (M : AngDFA α Q) : AngDFA (OrderDual α) Q where
  start := M.start
  step := fun q a => M.step q (OrderDual.ofDual a)
  accept := M.accept

private theorem dualAlphabetDFA_lang {α Q : Type} (M : AngDFA α Q) (w : List (OrderDual α)) :
    dfaLangProp (dualAlphabetDFA M) w ↔ dfaLangProp M (ofDualWord w) := by
  have haux : ∀ (w : List (OrderDual α)) (q : Q),
      (dualAlphabetDFA M).runFrom q w = M.runFrom q (ofDualWord w) := by
    intro w; induction w with
    | nil => intro _; rfl
    | cons a w ih => intro q; exact ih (M.step q (OrderDual.ofDual a))
  rw [dfaLangProp_iff_accept_runFrom, dfaLangProp_iff_accept_runFrom, haux]; rfl

private theorem ufaGe_run_iff_dual {α Q : Type} [Fintype α] [LinearOrder α] [DecidableEq Q]
    (M : AngDFA α Q) (v : List α) (r : Fin (v.length + 1) → Q × Bool) :
    IsAcceptingNFARun (ufaGe M) v r ↔
      IsAcceptingNFARun (ufaLe (dualAlphabetDFA M)) (toDualWord v)
        (fun i => r ⟨i.val, by simpa [toDualWord] using i.isLt⟩) := by
  have hlen : (toDualWord v).length = v.length := by simp [toDualWord]
  unfold IsAcceptingNFARun
  refine and_congr Iff.rfl (and_congr ?_ ⟨?_, ?_⟩)
  · have hlast : (⟨(Fin.last (toDualWord v).length).val, by rw [hlen]; exact Nat.lt_succ_self _⟩ :
        Fin (v.length + 1)) = Fin.last v.length := Fin.ext (by simp [hlen])
    dsimp only [ufaGe, ufaLe, dualAlphabetDFA]; rw [hlast]
  · intro h i
    have hi : i.val < v.length := hlen ▸ i.isLt
    have h1 := h ⟨i.val, hi⟩
    have hget : (toDualWord v)[i] = OrderDual.toDual (v[i.val]'hi) := by
      unfold toDualWord; exact List.getElem_map (f := OrderDual.toDual)
    rw [hget]
    dsimp only [ufaGe, ufaLe, dualAlphabetDFA] at h1 ⊢
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.castSucc_mk, Fin.succ_mk] at h1 ⊢
    cases hc1 : (r ⟨i.val, by omega⟩).2 <;> cases hc2 : (r ⟨i.val + 1, by omega⟩).2 <;>
      simp only [hc1, hc2] at h1 ⊢
    · exact h1
    · rw [decide_eq_true_eq] at h1 ⊢; obtain ⟨b, hlt, hst⟩ := h1; exact ⟨OrderDual.toDual b, hlt, hst⟩
    · exact h1
    · rw [decide_eq_true_eq] at h1 ⊢; obtain ⟨b, hst⟩ := h1; exact ⟨OrderDual.toDual b, hst⟩
  · intro h i
    have hi : i.val < (toDualWord v).length := hlen.symm ▸ i.isLt
    have h1 := h ⟨i.val, hi⟩
    have hget : (toDualWord v)[i.val]'hi = OrderDual.toDual v[i] := by simp [toDualWord]
    change (ufaLe (dualAlphabetDFA M)).step (r ⟨i.val, _⟩) ((toDualWord v)[i.val]'hi) (r ⟨i.val + 1, _⟩) = true at h1
    rw [hget] at h1
    dsimp only [ufaGe, ufaLe, dualAlphabetDFA] at h1 ⊢
    have hcs : i.castSucc = ⟨i.val, by omega⟩ := rfl
    have hsc : i.succ = ⟨i.val + 1, by omega⟩ := rfl
    rw [hcs, hsc]
    cases hc1 : (r ⟨i.val, by omega⟩).2 <;> cases hc2 : (r ⟨i.val + 1, by omega⟩).2 <;>
      simp only [hc1, hc2] at h1 ⊢
    · exact h1
    · rw [decide_eq_true_eq] at h1 ⊢; obtain ⟨b, hlt, hst⟩ := h1; exact ⟨OrderDual.ofDual b, hlt, hst⟩
    · exact h1
    · rw [decide_eq_true_eq] at h1 ⊢; obtain ⟨b, hst⟩ := h1; exact ⟨OrderDual.ofDual b, hst⟩

/-- `ufaGe M` recognizes `langSameLenGe (dfaLangProp M)` for every DFA `M`. -/
theorem ufaGe_accepts {α Q : Type} [Fintype α] [LinearOrder α] [DecidableEq Q]
    (M : AngDFA α Q) (v : List α) :
    (ufaGe M).accepts v ↔ langSameLenGe (dfaLangProp M) v := by
  have hlen_to : ∀ w : List α, (toDualWord w).length = w.length := fun w => by simp [toDualWord]
  have hlen_of : ∀ w : List (OrderDual α), (ofDualWord w).length = w.length := fun w => by simp [ofDualWord]
  rw [nfa_accepts_iff_exists_run]
  constructor
  · rintro ⟨r, hr⟩
    have hdual := (ufaLe_accepts (dualAlphabetDFA M) (toDualWord v)).mp
      ((nfa_accepts_iff_exists_run _ _).mpr ⟨_, (ufaGe_run_iff_dual M v r).mp hr⟩)
    obtain ⟨u', hu'M, hu'len, hle'⟩ := hdual
    have hulen : (ofDualWord u').length = v.length := by rw [hlen_of, hu'len, hlen_to]
    refine ⟨ofDualWord u', (dualAlphabetDFA_lang M u').mp hu'M, hulen, ?_⟩
    exact (radixLe_toDualWord_iff hulen.symm).mp (by simpa [toDualWord_ofDualWord] using hle')
  · rintro ⟨u, huM, hulen, hle⟩
    have hdual_mem : langSameLenLe (dfaLangProp (dualAlphabetDFA M)) (toDualWord v) :=
      ⟨toDualWord u, (dualAlphabetDFA_lang M _).mpr (by simpa [ofDualWord_toDualWord] using huM),
        by simp [hlen_to, hulen], (radixLe_toDualWord_iff hulen.symm).mpr hle⟩
    obtain ⟨r', hr'⟩ := (nfa_accepts_iff_exists_run _ _).mp
      ((ufaLe_accepts (dualAlphabetDFA M) (toDualWord v)).mpr hdual_mem)
    refine ⟨fun i => r' ⟨i.val, by rw [hlen_to]; exact i.isLt⟩, (ufaGe_run_iff_dual M v _).mpr ?_⟩
    convert hr' using 1

/-- When `L(M)` is thin, `ufaGe M` is unambiguous (`IsUnambiguousNFA`). -/
theorem ufaGe_unambiguous {α Q : Type} [Fintype α] [LinearOrder α] [DecidableEq Q]
    (M : AngDFA α Q) (hthin : IsThin (dfaLangProp M)) :
    IsUnambiguousNFA (ufaGe M) := by
  have hthin_dual : IsThin (dfaLangProp (dualAlphabetDFA M)) := fun u₁ u₂ h1 h2 hlen => by
    have heq := hthin (ofDualWord u₁) (ofDualWord u₂)
      ((dualAlphabetDFA_lang M u₁).mp h1) ((dualAlphabetDFA_lang M u₂).mp h2)
      (by simp [ofDualWord, hlen])
    simpa [toDualWord_ofDualWord] using congrArg toDualWord heq
  intro v r₁ r₂ h₁ h₂
  have hd := ufaLe_unambiguous (dualAlphabetDFA M) hthin_dual (toDualWord v) _ _
    ((ufaGe_run_iff_dual M v r₁).mp h₁) ((ufaGe_run_iff_dual M v r₂).mp h₂)
  funext i
  exact congrFun hd ⟨i.val, by simpa [toDualWord] using i.isLt⟩

/-- **Theorem 12 (`Fleischer & Shallit 2020`, p. 9):**
For any thin language `L` recognized by an `n`-state DFA, both `L_≤` and `L_≥` are recognized
by unambiguous finite automata with `2n` states. -/
theorem fleischerS20_theorem12 {α Q : Type} [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) (hthin : IsThin (dfaLangProp M)) :
    Fintype.card (Q × Bool) = 2 * Fintype.card Q ∧
    IsUnambiguousNFA (ufaLe M) ∧
    (∀ v : List α, (ufaLe M).accepts v ↔ langSameLenLe (dfaLangProp M) v) ∧
    IsUnambiguousNFA (ufaGe M) ∧
    (∀ v : List α, (ufaGe M).accepts v ↔ langSameLenGe (dfaLangProp M) v) :=
  ⟨by rw [Fintype.card_prod, Fintype.card_bool, mul_comm],
   ufaLe_unambiguous M hthin, ufaLe_accepts M,
   ufaGe_unambiguous M hthin, ufaGe_accepts M⟩

/-! ## Section 3: Missing-Length DFA (`Corollary 14`) and Repaired `B_≥(L)` UFA (`Corollary 13`) -/

/-- `noSameLen L u` (`u ∈ X(L)`): no word in `L` has the same length as `u`. -/
def noSameLen {α : Type} (L : List α → Prop) (u : List α) : Prop :=
  ∀ v : List α, L v → v.length ≠ u.length

/-- Projects a multi-letter DFA `M` to a unary NFA on the same state set by identifying
all alphabet symbols into a single unary letter. -/
def toUnaryNFA {α Q : Type} [Fintype α] [DecidableEq Q] (M : AngDFA α Q) : UnaryXNFA Q where
  start := M.start
  step := fun q q' => decide (∃ a : α, M.step q a = q')
  accept := M.accept

private theorem toUnaryNFA_pathCount_pos_iff {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) (q : Q) (k : ℕ) (q' : Q) :
    0 < (toUnaryNFA M).pathCount q k q' ↔
      ∃ w : List α, w.length = k ∧ M.runFrom q w = q' := by
  induction k generalizing q with
  | zero =>
      simp only [UnaryXNFA.pathCount_zero]
      constructor
      · intro h
        by_cases hqq : q = q'
        · exact ⟨[], rfl, hqq⟩
        · simp [hqq] at h
      · rintro ⟨w, hlen, hrun⟩
        cases w with
        | nil => rw [show q = q' from hrun]; simp
        | cons _ _ => simp at hlen
  | succ k ih =>
      simp only [UnaryXNFA.pathCount_succ, Nat.pos_iff_ne_zero, ne_eq,
        Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
      push Not
      constructor
      · rintro ⟨r, hr_ne⟩
        by_cases hst : (toUnaryNFA M).step q r = true
        · simp only [hst, ↓reduceIte] at hr_ne
          obtain ⟨w, hlen, hrun⟩ := (ih r).mp (Nat.pos_of_ne_zero hr_ne)
          simp only [toUnaryNFA, decide_eq_true_eq] at hst
          obtain ⟨a, ha⟩ := hst
          exact ⟨a :: w, by simp [hlen], by simpa [ha] using hrun⟩
        · simp [hst] at hr_ne
      · rintro ⟨w, hlen, hrun⟩
        cases w with
        | nil => simp at hlen
        | cons a w =>
            refine ⟨M.step q a, ?_⟩
            have hst : (toUnaryNFA M).step q (M.step q a) = true := by
              simp only [toUnaryNFA, decide_eq_true_eq]; exact ⟨a, rfl⟩
            simp only [hst, ↓reduceIte]
            exact ((ih (M.step q a)).mpr ⟨w, by simpa using hlen, hrun⟩).ne'

private theorem toUnaryNFA_acceptPathCount_pos_iff {α Q : Type} [Fintype α] [Fintype Q]
    [DecidableEq Q] (M : AngDFA α Q) (k : ℕ) :
    0 < (toUnaryNFA M).acceptPathCount k ↔
      ∃ w : List α, w.length = k ∧ dfaLangProp M w := by
  simp only [UnaryXNFA.acceptPathCount, UnaryXNFA.acceptPathCountFrom,
    Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  push Not
  constructor
  · rintro ⟨q', hne⟩
    by_cases hacc : (toUnaryNFA M).accept q' = true
    · simp only [hacc, ↓reduceIte] at hne
      obtain ⟨w, hlen, hrun⟩ := (toUnaryNFA_pathCount_pos_iff M M.start k q').mp (Nat.pos_of_ne_zero hne)
      refine ⟨w, hlen, ?_⟩
      rw [dfaLangProp_iff_accept_runFrom, hrun]; exact hacc
    · simp [hacc] at hne
  · rintro ⟨w, hlen, hw⟩
    refine ⟨M.runFrom M.start w, ?_⟩
    have hacc : (toUnaryNFA M).accept (M.runFrom M.start w) = true :=
      (dfaLangProp_iff_accept_runFrom M w).mp hw
    simp only [hacc, ↓reduceIte]
    exact ((toUnaryNFA_pathCount_pos_iff M M.start k _).mpr ⟨w, hlen, rfl⟩).ne'

private theorem sum_fin_getElem_eq_map_sum {β : Type} (l : List β) (f : β → ℕ) :
    (∑ i : Fin l.length, f l[i]) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
      have h1 : (∑ i : Fin (a :: l).length, f (a :: l)[i]) =
          ∑ i : Fin (l.length + 1), f (a :: l)[i.val] := rfl
      rw [h1, Fin.sum_univ_succ, List.map_cons, List.sum_cons, ← ih]
      rfl

private theorem unaryDFA_complement_of_unaryNFA {R : Type} [Fintype R] [DecidableEq R]
    (U : UnaryXNFA R) :
    ∃ (k : ℕ) (D : UnaryDFA (Fin k)),
      k ≤ 2 * Fintype.card R ^ 2 + 1 + landauF (Fintype.card R) ∧
      ∀ z : ℕ, D.acceptsLen z = true ↔ U.acceptPathCount z = 0 := by
  classical
  obtain ⟨C, htail, hcyc_sum, _, heq⟩ := unaryNFA_to_chrobakNormalForm U
  let L : ℕ := (Finset.univ : Finset (Fin C.cycles.length)).lcm fun i => (C.cycles[i]).len
  have hL_pos : 0 < L :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun i _ => (C.cycles[i]).len_pos.ne')
  have hL_dvd : ∀ c ∈ C.cycles, c.len ∣ L := fun c hc => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
    exact Finset.dvd_lcm (Finset.mem_univ (⟨i, hi⟩ : Fin C.cycles.length))
  have hL_le : L ≤ landauF (Fintype.card R) := by
    refine finset_lcm_le_landauF (Fintype.card R) Finset.univ
      (fun i : Fin C.cycles.length => (C.cycles[i]).len) (fun i _ => (C.cycles[i]).len_pos) ?_
    rw [sum_fin_getElem_eq_map_sum C.cycles ChrobakCycle.len]; exact hcyc_sum
  let D₀ := determinizeChrobak C L hL_pos hL_dvd false
  let e : (Fin (C.tailLen + 1) ⊕ Fin L) ≃ Fin (C.tailLen + 1 + L) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum])
  let D : UnaryDFA (Fin (C.tailLen + 1 + L)) :=
    { start := e D₀.start, step := fun q => e (D₀.step (e.symm q)), accept := fun q => !D₀.accept (e.symm q) }
  have heval : ∀ (z : ℕ) (q : Fin (C.tailLen + 1) ⊕ Fin L), D.evalFrom (e q) z = e (D₀.evalFrom q z) := by
    intro z; induction z with
    | zero => intro _; rfl
    | succ z ih => intro q; change D.evalFrom (e (D₀.step (e.symm (e q)))) z = _; rw [e.symm_apply_apply]; exact ih _
  refine ⟨C.tailLen + 1 + L, D, by omega, fun z => ?_⟩
  have hacc : D.acceptsLen z = !D₀.acceptsLen z := by
    unfold UnaryDFA.acceptsLen UnaryDFA.eval
    change (!D₀.accept (e.symm (D.evalFrom (e D₀.start) z))) = (!D₀.accept (D₀.evalFrom D₀.start z))
    rw [heval z D₀.start, e.symm_apply_apply]
  rw [hacc, Bool.not_eq_true', determinizeChrobak_acceptsLen C L hL_pos hL_dvd false z]
  simp only [Bool.false_eq_true, ↓reduceIte, UnaryXNFA.nfaAcceptsLen, decide_eq_false_iff_not,
    heq z, Nat.pos_iff_ne_zero, not_not]

private def unaryDFAToAngDFA {α Q_U : Type} (D : UnaryDFA Q_U) : AngDFA α Q_U where
  start := D.start
  step := fun q _ => D.step q
  accept := D.accept

private theorem unaryDFAToAngDFA_lang {α Q_U : Type} (D : UnaryDFA Q_U) (w : List α) :
    (unaryDFAToAngDFA D).lang w = D.acceptsLen w.length := by
  have haux : ∀ (w : List α) (q : Q_U), (unaryDFAToAngDFA D).runFrom q w = D.evalFrom q w.length := by
    intro w; induction w with
    | nil => intro _; rfl
    | cons _ _ ih => intro q; exact ih (D.step q)
  unfold AngDFA.lang AngDFA.eval AngDFA.run UnaryDFA.acceptsLen UnaryDFA.eval
  rw [haux]; rfl

/-- **Corollary 14 (`Fleischer & Shallit 2020`, p. 10) — Explicit Chrobak Upper Bound:**
For any `n`-state DFA `M`, there exists a DFA with at most `2 * n^2 + 1 + landauF n` states
recognizing `X(L(M)) = { u | ∀ v ∈ L(M), |v| ≠ |u| }`. -/
theorem fleischerS20_corollary14_exact {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (M : AngDFA α Q) :
    ∃ (k : ℕ) (D : AngDFA α (Fin k)),
      k ≤ 2 * Fintype.card Q ^ 2 + 1 + landauF (Fintype.card Q) ∧
      ∀ u : List α, D.lang u = true ↔ noSameLen (dfaLangProp M) u := by
  obtain ⟨k, U, hcard, hacc⟩ := unaryDFA_complement_of_unaryNFA (toUnaryNFA M)
  refine ⟨k, unaryDFAToAngDFA U, hcard, fun u => ?_⟩
  rw [unaryDFAToAngDFA_lang, hacc u.length]
  have hpos := toUnaryNFA_acceptPathCount_pos_iff M u.length
  constructor
  · intro h0 v hv hlen; have hgt := hpos.mpr ⟨v, hlen, hv⟩; omega
  · intro hno; by_contra hne; obtain ⟨v, hvlen, hvM⟩ := hpos.mp (Nat.pos_of_ne_zero hne); exact hno v hvM hvlen

private theorem exists_lexLargest_of_mem {α : Type} [Fintype α] [LinearOrder α]
    {L : List α → Prop} {w₀ : List α} (hw₀ : L w₀) :
    ∃ v : List α, v.length = w₀.length ∧ lexLargest L v := by
  let L_dual : List (OrderDual α) → Prop := fun w => L (ofDualWord w)
  have hw₀' : L_dual (toDualWord w₀) := by simpa [L_dual, ofDualWord_toDualWord] using hw₀
  obtain ⟨v', hv'min, hv'len, _⟩ := exists_lexSmallest_of_mem (L := L_dual) hw₀'
  refine ⟨ofDualWord v', by simp [ofDualWord, hv'len, toDualWord], ?_⟩
  rw [lexLargest_iff_lexSmallest_dual, toDualWord_ofDualWord]; exact hv'min

/-- Exact disjoint-union decomposition of `noLargerSameLen L` (`B_≥(L)`):
`B_≥(L) = (B(L))_≥ ⊔ X(L)`, fixing the empty-length gap where `(B(L))_≥` alone misses words
whose length does not occur in `L`. -/
theorem noLargerSameLen_iff_disjoint_union {α : Type} [Fintype α] [LinearOrder α]
    (L : List α → Prop) (v : List α) :
    (noLargerSameLen L v ↔ langSameLenGe (lexLargest L) v ∨ noSameLen L v) ∧
    ¬ (langSameLenGe (lexLargest L) v ∧ noSameLen L v) := by
  refine ⟨⟨?_, ?_⟩, fun ⟨⟨u, hum, hulen, _⟩, hX⟩ => hX u hum.1 hulen⟩
  · intro hno
    by_cases hex : ∃ u : List α, L u ∧ u.length = v.length
    · left
      obtain ⟨u₀, hu₀L, hu₀len⟩ := hex
      obtain ⟨u_max, humlen, hum_max⟩ := exists_lexLargest_of_mem hu₀L
      exact ⟨u_max, hum_max, humlen.trans hu₀len, hno u_max hum_max.1 (humlen.trans hu₀len)⟩
    · right; intro u huL hulen; exact hex ⟨u, huL, hulen⟩
  · rintro (⟨u_max, hum_max, humlen, hle⟩ | hX) u huL hulen
    · exact radixLe_trans (hum_max.2 u huL (hulen.trans humlen.symm)) hle
    · exact False.elim (hX u huL hulen)

/-- Disjoint union of two NFAs on state sum `Q₁ ⊕ Q₂`. -/
def nfaDisjointUnion {Q₁ Q₂ α : Type} (N₁ : RS59NFA Q₁ α) (N₂ : RS59NFA Q₂ α) :
    RS59NFA (Q₁ ⊕ Q₂) α where
  start := Sum.elim N₁.start N₂.start
  step := fun q a q' =>
    match q, q' with
    | Sum.inl x, Sum.inl y => N₁.step x a y
    | Sum.inr x, Sum.inr y => N₂.step x a y
    | _, _ => false
  accept := Sum.elim N₁.accept N₂.accept

private theorem nfaDisjointUnion_run_iff {Q₁ Q₂ α : Type}
    (N₁ : RS59NFA Q₁ α) (N₂ : RS59NFA Q₂ α) (w : List α) (r : Fin (w.length + 1) → Q₁ ⊕ Q₂) :
    IsAcceptingNFARun (nfaDisjointUnion N₁ N₂) w r ↔
      (∃ r₁ : Fin (w.length + 1) → Q₁, r = Sum.inl ∘ r₁ ∧ IsAcceptingNFARun N₁ w r₁) ∨
      (∃ r₂ : Fin (w.length + 1) → Q₂, r = Sum.inr ∘ r₂ ∧ IsAcceptingNFARun N₂ w r₂) := by
  constructor
  · rintro ⟨hst, hfin, hstep⟩
    cases h0 : r 0 with
    | inl q0 =>
        have hinl : ∀ k : ℕ, (hk : k ≤ w.length) → ∃ q : Q₁, r ⟨k, Nat.lt_succ_of_le hk⟩ = Sum.inl q := by
          intro k; induction k with
          | zero => intro _; exact ⟨q0, h0⟩
          | succ k ih =>
              intro hk; obtain ⟨qk, hqk⟩ := ih (Nat.le_of_lt hk)
              cases hnext : r ⟨k + 1, Nat.lt_succ_of_le hk⟩ with
              | inl q' => exact ⟨q', rfl⟩
              | inr q' =>
                  have hbad := hstep ⟨k, hk⟩
                  simp only [Fin.castSucc_mk, Fin.succ_mk, hqk, hnext, nfaDisjointUnion] at hbad
                  simp at hbad
        let r₁ : Fin (w.length + 1) → Q₁ := fun i => Classical.choose (hinl i.val (Nat.le_of_lt_succ i.isLt))
        have hr_eq : r = Sum.inl ∘ r₁ := funext fun i => Classical.choose_spec (hinl i.val (Nat.le_of_lt_succ i.isLt))
        exact Or.inl ⟨r₁, hr_eq, by simpa [nfaDisjointUnion, hr_eq] using hst,
          by simpa [nfaDisjointUnion, hr_eq] using hfin, fun i => by simpa [nfaDisjointUnion, hr_eq] using hstep i⟩
    | inr q0 =>
        have hinr : ∀ k : ℕ, (hk : k ≤ w.length) → ∃ q : Q₂, r ⟨k, Nat.lt_succ_of_le hk⟩ = Sum.inr q := by
          intro k; induction k with
          | zero => intro _; exact ⟨q0, h0⟩
          | succ k ih =>
              intro hk; obtain ⟨qk, hqk⟩ := ih (Nat.le_of_lt hk)
              cases hnext : r ⟨k + 1, Nat.lt_succ_of_le hk⟩ with
              | inl q' =>
                  have hbad := hstep ⟨k, hk⟩
                  simp only [Fin.castSucc_mk, Fin.succ_mk, hqk, hnext, nfaDisjointUnion] at hbad
                  simp at hbad
              | inr q' => exact ⟨q', rfl⟩
        let r₂ : Fin (w.length + 1) → Q₂ := fun i => Classical.choose (hinr i.val (Nat.le_of_lt_succ i.isLt))
        have hr_eq : r = Sum.inr ∘ r₂ := funext fun i => Classical.choose_spec (hinr i.val (Nat.le_of_lt_succ i.isLt))
        exact Or.inr ⟨r₂, hr_eq, by simpa [nfaDisjointUnion, hr_eq] using hst,
          by simpa [nfaDisjointUnion, hr_eq] using hfin, fun i => by simpa [nfaDisjointUnion, hr_eq] using hstep i⟩
  · rintro (⟨r₁, rfl, h1⟩ | ⟨r₂, rfl, h2⟩)
    · exact h1
    · exact h2

/-- `nfaDisjointUnion N₁ N₂` accepts `L(N₁) ∪ L(N₂)`. -/
theorem nfaDisjointUnion_accepts {Q₁ Q₂ α : Type}
    (N₁ : RS59NFA Q₁ α) (N₂ : RS59NFA Q₂ α) (w : List α) :
    (nfaDisjointUnion N₁ N₂).accepts w ↔ N₁.accepts w ∨ N₂.accepts w := by
  rw [nfa_accepts_iff_exists_run, nfa_accepts_iff_exists_run, nfa_accepts_iff_exists_run]
  constructor
  · rintro ⟨r, hr⟩
    rcases (nfaDisjointUnion_run_iff N₁ N₂ w r).mp hr with ⟨r₁, _, h1⟩ | ⟨r₂, _, h2⟩
    · exact Or.inl ⟨r₁, h1⟩
    · exact Or.inr ⟨r₂, h2⟩
  · rintro (⟨r₁, h1⟩ | ⟨r₂, h2⟩)
    · exact ⟨Sum.inl ∘ r₁, (nfaDisjointUnion_run_iff N₁ N₂ w _).mpr (Or.inl ⟨r₁, rfl, h1⟩)⟩
    · exact ⟨Sum.inr ∘ r₂, (nfaDisjointUnion_run_iff N₁ N₂ w _).mpr (Or.inr ⟨r₂, rfl, h2⟩)⟩

/-- Disjoint union of two unambiguous NFAs with disjoint languages is unambiguous. -/
theorem nfaDisjointUnion_unambiguous {Q₁ Q₂ α : Type}
    (N₁ : RS59NFA Q₁ α) (N₂ : RS59NFA Q₂ α)
    (hU₁ : IsUnambiguousNFA N₁) (hU₂ : IsUnambiguousNFA N₂)
    (hdisj : ∀ w : List α, ¬ (N₁.accepts w ∧ N₂.accepts w)) :
    IsUnambiguousNFA (nfaDisjointUnion N₁ N₂) := by
  intro w r₁ r₂ h₁ h₂
  rcases (nfaDisjointUnion_run_iff N₁ N₂ w r₁).mp h₁ with ⟨a₁, rfl, ha₁⟩ | ⟨b₁, rfl, hb₁⟩ <;>
    rcases (nfaDisjointUnion_run_iff N₁ N₂ w r₂).mp h₂ with ⟨a₂, rfl, ha₂⟩ | ⟨b₂, rfl, hb₂⟩
  · rw [hU₁ w a₁ a₂ ha₁ ha₂]
  · exact False.elim (hdisj w ⟨(nfa_accepts_iff_exists_run N₁ w).mpr ⟨a₁, ha₁⟩,
      (nfa_accepts_iff_exists_run N₂ w).mpr ⟨b₂, hb₂⟩⟩)
  · exact False.elim (hdisj w ⟨(nfa_accepts_iff_exists_run N₁ w).mpr ⟨a₂, ha₂⟩,
      (nfa_accepts_iff_exists_run N₂ w).mpr ⟨b₁, hb₁⟩⟩)
  · rw [hU₂ w b₁ b₂ hb₁ hb₂]

private def reindexNFA {Q Q' α : Type} (e : Q ≃ Q') (N : RS59NFA Q α) : RS59NFA Q' α where
  start q := N.start (e.symm q)
  step q a q' := N.step (e.symm q) a (e.symm q')
  accept q := N.accept (e.symm q)

private theorem reindexNFA_accepts {Q Q' α : Type} (e : Q ≃ Q') (N : RS59NFA Q α) (w : List α) :
    (reindexNFA e N).accepts w ↔ N.accepts w := by
  rw [nfa_accepts_iff_exists_run, nfa_accepts_iff_exists_run]
  exact ⟨fun ⟨r, hr⟩ => ⟨e.symm ∘ r, hr⟩, fun ⟨r, hr⟩ => ⟨e ∘ r, by simpa [reindexNFA, IsAcceptingNFARun] using hr⟩⟩

private theorem reindexNFA_unambiguous {Q Q' α : Type} (e : Q ≃ Q') (N : RS59NFA Q α)
    (hU : IsUnambiguousNFA N) : IsUnambiguousNFA (reindexNFA e N) := fun w r₁ r₂ h₁ h₂ =>
  funext fun i => e.symm.injective (congrFun (hU w (e.symm ∘ r₁) (e.symm ∘ r₂) h₁ h₂) i)

/-- **Repaired Corollary 13 (`Fleischer & Shallit 2020`, p. 10) — Explicit UFA Bound:**
For any `n`-state DFA `M`, `B_≥(L(M)) = noLargerSameLen (dfaLangProp M)` is recognized by an
unambiguous NFA on at most `2 * lexSmallestDFABound n + 2 * n^2 + 1 + landauF n` states,
constructed as the disjoint union `(B(L))_≥ ⊔ X(L)`. -/
theorem fleischerS20_corollary13_repaired_exact {α Q : Type} [Fintype α] [LinearOrder α]
    [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) :
    ∃ (k : ℕ) (N : RS59NFA (Fin k) α),
      k ≤ 2 * lexSmallestDFABound (Fintype.card Q) + 2 * Fintype.card Q ^ 2 + 1 +
          landauF (Fintype.card Q) ∧
      IsUnambiguousNFA N ∧
      ∀ v : List α, N.accepts v ↔ noLargerSameLen (dfaLangProp M) v := by
  obtain ⟨kB, DB, hkB, hDB⟩ := fleischerS20_theorem8_lexLargest_exact M
  obtain ⟨kX, DX, hkX, hDX⟩ := fleischerS20_corollary14_exact M
  have hthinB : IsThin (dfaLangProp DB) := fun u₁ u₂ h1 h2 hlen =>
    lexLargest_isThin (dfaLangProp M) u₁ u₂ ((hDB u₁).mp h1) ((hDB u₂).mp h2) hlen
  let N₁ := ufaGe DB
  let N₂ := angDFAToNFA DX
  have hN₁_acc : ∀ v, N₁.accepts v ↔ langSameLenGe (lexLargest (dfaLangProp M)) v := fun v => by
    rw [ufaGe_accepts]; exact exists_congr fun u => and_congr_left fun _ => hDB u
  have hN₂_acc : ∀ v, N₂.accepts v ↔ noSameLen (dfaLangProp M) v := fun v => by
    rw [angDFAToNFA_accepts]; exact hDX v
  let N_sum := nfaDisjointUnion N₁ N₂
  have hU_sum : IsUnambiguousNFA N_sum :=
    nfaDisjointUnion_unambiguous N₁ N₂ (ufaGe_unambiguous DB hthinB) (angDFAToNFA_unambiguous DX)
      fun v ⟨h1, h2⟩ => (noLargerSameLen_iff_disjoint_union (dfaLangProp M) v).2
        ⟨(hN₁_acc v).mp h1, (hN₂_acc v).mp h2⟩
  let e : ((Fin kB × Bool) ⊕ Fin kX) ≃ Fin (2 * kB + kX) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_prod, mul_comm])
  refine ⟨2 * kB + kX, reindexNFA e N_sum, by omega, reindexNFA_unambiguous e N_sum hU_sum, fun v => ?_⟩
  rw [reindexNFA_accepts, nfaDisjointUnion_accepts, hN₁_acc, hN₂_acc]
  exact (noLargerSameLen_iff_disjoint_union (dfaLangProp M) v).1.symm

private theorem sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
      rcases Nat.eq_or_lt_of_le hm with h4 | hgt
      · have : m = 3 := by omega
        subst this; decide
      · have hih := ih (by omega)
        have h2m : 2 * m + 1 ≤ m * m := by nlinarith
        calc (m + 1) * (m + 1) = m * m + (2 * m + 1) := by ring
          _ ≤ 2 * (m * m) := by omega
          _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem nat_poly_le_two_pow (C d : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C * n ^ d ≤ 2 ^ n := by
  let e := d + 1
  let Q₀ := 4 + C + 2 * e
  refine ⟨e * Q₀, fun n hn => ?_⟩
  let q := n / e
  have hq_ge : 4 + C + 2 * e ≤ q :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos d)).mpr (by rw [mul_comm]; exact hn)
  have hq_pow : q * q ≤ 2 ^ q := sq_le_two_pow (by omega)
  have hC_le : C ≤ 2 ^ q := le_trans (by nlinarith : C ≤ q * q) hq_pow
  have hn_lt : n < e * (q + 1) := by
    have hdiv := Nat.div_add_mod n e
    have hmod : n % e < e := Nat.mod_lt n (Nat.succ_pos d)
    have hmul : e * (q + 1) = e * q + e := by ring
    dsimp only [q] at hmul ⊢
    omega
  have hn_le_2q : n ≤ 2 ^ q := by
    have h1 : e * (q + 1) = e * q + e := by ring
    have h2 : e * q + e ≤ 2 * e * q := by nlinarith
    have h3 : 2 * e * q ≤ q * q := by nlinarith
    exact le_trans (by omega : n ≤ q * q) hq_pow
  have hqe_le : q * e ≤ n := by rw [mul_comm]; exact Nat.mul_div_le n e
  calc C * n ^ d ≤ 2 ^ q * (2 ^ q) ^ d := Nat.mul_le_mul hC_le (Nat.pow_le_pow_left hn_le_2q d)
    _ = (2 ^ q) ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    _ = 2 ^ (q * e) := by rw [← Nat.pow_mul]
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hqe_le

private theorem prod_finset_dvd_of_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (g : ι → ℕ) (M : ℕ) (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (g i) (g j))
    (hdvd : ∀ i ∈ s, g i ∣ M) : (∏ i ∈ s, g i) ∣ M := by
  have hcop_r : ∀ (a : ι) (t : Finset ι), (∀ x ∈ t, Nat.Coprime (g a) (g x)) →
      Nat.Coprime (g a) (∏ x ∈ t, g x) := by
    intro a t; induction t using Finset.induction_on with
    | empty => intro _; simp
    | @insert b t hb ih =>
        intro h; rw [Finset.prod_insert hb, Nat.coprime_mul_iff_right]
        exact ⟨h b (Finset.mem_insert_self b t), ih fun x hx => h x (Finset.mem_insert_of_mem hx)⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hca : Nat.Coprime (g a) (∏ x ∈ s, g x) := hcop_r a s fun x hx =>
        hcop a (Finset.mem_insert_self a s) x (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx))
      exact hca.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
        (ih (fun x hx y hy hxy => hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
          fun x hx => hdvd x (Finset.mem_insert_of_mem hx))

private theorem landauF_mono {m n : ℕ} (hmn : m ≤ n) : landauF m ≤ landauF n := by
  obtain ⟨S, hge2, hcop, hsum, hprod⟩ := landauF_attained_coprime m
  have hprod_dvd : (∏ a ∈ S, a) ∣ S.lcm id :=
    prod_finset_dvd_of_coprime S id (S.lcm id) hcop fun a ha => Finset.dvd_lcm ha
  have hlcm_pos : 0 < S.lcm id :=
    Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr fun a ha => by have := hge2 a ha; change a ≠ 0; omega)
  rw [← hprod]
  exact (Nat.le_of_dvd hlcm_pos hprod_dvd).trans
    (finset_lcm_le_landauF n S id (fun a ha => by have := hge2 a ha; change 1 ≤ a; omega) (hsum.trans hmn))

private theorem subexp_poly_mul_landauF (C d p r c : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (C * n ^ d * landauF (n + r) ^ p) ^ c ≤ 2 ^ n := by
  obtain ⟨N₁, hN₁⟩ := nat_poly_le_two_pow (C ^ c * 3 ^ (d * c)) (d * c)
  obtain ⟨N₂, hN₂⟩ := landauF_subexponential (2 * p * c + 2 * r + 2)
  refine ⟨max 4 (max (2 * N₁) (N₂ + 2 * r + 4)), fun n hn => ?_⟩
  have h1 : C ^ c * n ^ (d * c) ≤ 2 ^ (n / 2) := by
    have h3 : n ≤ 3 * (n / 2) := by omega
    calc C ^ c * n ^ (d * c) ≤ C ^ c * (3 * (n / 2)) ^ (d * c) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
      _ = (C ^ c * 3 ^ (d * c)) * (n / 2) ^ (d * c) := by rw [Nat.mul_pow]; ring
      _ ≤ 2 ^ (n / 2) := hN₁ (n / 2) (by omega)
  have h2 : landauF (n + r) ^ (p * c) ≤ 2 ^ (n - n / 2) := by
    by_cases hF1 : landauF (n + r) ≤ 1
    · exact ((Nat.pow_le_pow_left hF1 (p * c)).trans (by simp)).trans Nat.one_le_two_pow
    · have hF2 : 2 ≤ landauF (n + r) := by omega
      have hmul : (landauF (n + r) ^ (p * c)) ^ 2 * 2 ^ (2 * r + 2) ≤ 2 ^ (n + r) := by
        calc (landauF (n + r) ^ (p * c)) ^ 2 * 2 ^ (2 * r + 2)
            ≤ (landauF (n + r) ^ (p * c)) ^ 2 * landauF (n + r) ^ (2 * r + 2) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hF2 _)
          _ = landauF (n + r) ^ (2 * p * c + 2 * r + 2) := by rw [← Nat.pow_mul, ← Nat.pow_add]; ring_nf
          _ ≤ 2 ^ (n + r) := hN₂ (n + r) (by omega)
      have hpow_le : (landauF (n + r) ^ (p * c)) ^ 2 * 2 ^ (2 * r + 2) ≤
          (2 ^ (n - n / 2)) ^ 2 * 2 ^ (2 * r + 2) := by
        calc (landauF (n + r) ^ (p * c)) ^ 2 * 2 ^ (2 * r + 2) ≤ 2 ^ (n + r) := hmul
          _ ≤ 2 ^ (2 * (n - n / 2) + (2 * r + 2)) := Nat.pow_le_pow_right (by omega) (by omega)
          _ = (2 ^ (n - n / 2)) ^ 2 * 2 ^ (2 * r + 2) := by rw [Nat.pow_add, ← Nat.pow_mul, mul_comm 2 _]
      have hsq : (landauF (n + r) ^ (p * c)) ^ 2 ≤ (2 ^ (n - n / 2)) ^ 2 :=
        Nat.le_of_mul_le_mul_right hpow_le (Nat.pos_of_ne_zero (by positivity))
      by_contra hgt
      have hlt : 2 ^ (n - n / 2) < landauF (n + r) ^ (p * c) := by omega
      have hsq_lt : (2 ^ (n - n / 2)) ^ 2 < (landauF (n + r) ^ (p * c)) ^ 2 := by
        rw [sq, sq]; exact Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      omega
  calc (C * n ^ d * landauF (n + r) ^ p) ^ c
      = (C ^ c * n ^ (d * c)) * landauF (n + r) ^ (p * c) := by
        rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    _ ≤ 2 ^ (n / 2) * 2 ^ (n - n / 2) := Nat.mul_le_mul h1 h2
    _ = 2 ^ n := by rw [← Nat.pow_add, Nat.add_sub_of_le (Nat.div_le_self n 2)]

/-- **Corollary 14 (Subexponential Form):** For every `c : ℕ`, every sufficiently large
`n`-state DFA has a DFA for `X(L(M))` on `k` states with `k^c ≤ 2^n`. -/
theorem fleischerS20_corollary14_subexponential (c : ℕ) :
    ∃ N : ℕ, ∀ (α Q : Type) [Fintype α] [Fintype Q] [DecidableEq Q] (M : AngDFA α Q),
      N ≤ Fintype.card Q →
      ∃ (k : ℕ) (D : AngDFA α (Fin k)),
        k ^ c ≤ 2 ^ Fintype.card Q ∧
        ∀ u : List α, D.lang u = true ↔ noSameLen (dfaLangProp M) u := by
  obtain ⟨N₀, hN₀⟩ := subexp_poly_mul_landauF 4 2 1 0 c
  refine ⟨max 1 N₀, fun α Q _ _ _ M hn => ?_⟩
  obtain ⟨k, D, hk, hlang⟩ := fleischerS20_corollary14_exact M
  set n := Fintype.card Q
  have hF : 1 ≤ landauF n := one_le_landauF n
  have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow 2 n (by omega)
  have hk_le : k ≤ 4 * n ^ 2 * landauF (n + 0) ^ 1 := by simp only [Nat.add_zero, pow_one]; nlinarith
  exact ⟨k, D, (Nat.pow_le_pow_left hk_le c).trans (hN₀ n (by omega)), hlang⟩

/-- **Repaired Corollary 13 (Subexponential Form):** For every `c : ℕ`, every sufficiently
large `n`-state DFA has a UFA for `B_≥(L(M)) = noLargerSameLen (dfaLangProp M)` on `k` states
with `k^c ≤ 2^n`. -/
theorem fleischerS20_corollary13_subexponential (c : ℕ) :
    ∃ N : ℕ, ∀ (α Q : Type) [Fintype α] [LinearOrder α] [Fintype Q] [DecidableEq Q]
      (M : AngDFA α Q), N ≤ Fintype.card Q →
      ∃ (k : ℕ) (NFA : RS59NFA (Fin k) α),
        k ^ c ≤ 2 ^ Fintype.card Q ∧
        IsUnambiguousNFA NFA ∧
        ∀ v : List α, NFA.accepts v ↔ noLargerSameLen (dfaLangProp M) v := by
  obtain ⟨N₀, hN₀⟩ := subexp_poly_mul_landauF 32 6 1 0 c
  refine ⟨max 3 N₀, fun α Q _ _ _ _ M hn => ?_⟩
  obtain ⟨k, NFA, hk, hU, hacc⟩ := fleischerS20_corollary13_repaired_exact M
  set n := Fintype.card Q
  have hn3 : 3 ≤ n := by omega
  have hB_le : lexSmallestDFABound n ≤ 14 * n ^ 6 * landauF n := by
    unfold lexSmallestDFABound; rw [Nat.max_eq_left hn3]; exact lexSmallestDFABoundCore_le hn3
  have hF : 1 ≤ landauF n := one_le_landauF n
  have hn2_6 : n ^ 2 ≤ n ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
  have h1_6 : 1 ≤ n ^ 6 := Nat.one_le_pow 6 n (by omega)
  have hk_le : k ≤ 32 * n ^ 6 * landauF (n + 0) ^ 1 := by simp only [Nat.add_zero, pow_one]; nlinarith
  exact ⟨k, NFA, (Nat.pow_le_pow_left hk_le c).trans (hN₀ n (by omega)), hU, hacc⟩

/-! ## Section 4: Repaired Length-Preserving Successor Transducer (`Theorem 15`) -/

/-- Re-rooted DFA `M_q` starting from state `q` of `M`. -/
def dfaFromState {α Q : Type} (M : AngDFA α Q) (q : Q) : AngDFA α Q where
  start := q
  step := M.step
  accept := M.accept

/-- Single `(n + 1)`-state union unary NFA for lengths occurring in `⋃_{a < c < b} L(M_{q · c})`
shifted by `+1`, avoiding the `F(n)^{|Σ|-2}` product blowup in Theorem 15. -/
def unionBetweenUnaryNFA {α Q : Type} [Fintype α] [LinearOrder α] [DecidableEq Q]
    (M : AngDFA α Q) (q : Q) (a b : α) : UnaryXNFA (Option Q) where
  start := none
  step := fun s s' =>
    match s, s' with
    | none, some q' => decide (∃ c : α, a < c ∧ c < b ∧ M.step q c = q')
    | some q₁, some q₂ => decide (∃ d : α, M.step q₁ d = q₂)
    | _, none => false
  accept := fun s => match s with | none => false | some q' => M.accept q'

private theorem unionBetweenUnaryNFA_pathCount_some {α Q : Type} [Fintype α] [LinearOrder α]
    [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) (q : Q) (a b : α)
    (q₁ : Q) (ℓ : ℕ) (q₂ : Q) :
    0 < (unionBetweenUnaryNFA M q a b).pathCount (some q₁) ℓ (some q₂) ↔
      ∃ t : List α, t.length = ℓ ∧ M.runFrom q₁ t = q₂ := by
  induction ℓ generalizing q₁ with
  | zero =>
      simp only [UnaryXNFA.pathCount_zero, Option.some.injEq]
      constructor
      · intro h
        by_cases hEq : q₁ = q₂
        · exact ⟨[], rfl, hEq⟩
        · simp [hEq] at h
      · rintro ⟨t, hlen, hrun⟩
        cases t with
        | nil => rw [show q₁ = q₂ from hrun]; simp
        | cons _ _ => simp at hlen
  | succ ℓ ih =>
      simp only [UnaryXNFA.pathCount_succ, Nat.pos_iff_ne_zero, ne_eq,
        Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
      push Not
      constructor
      · rintro ⟨r, hr⟩
        cases r with
        | none => simp [unionBetweenUnaryNFA] at hr
        | some qm =>
            by_cases hst : (unionBetweenUnaryNFA M q a b).step (some q₁) (some qm) = true
            · simp only [hst, ↓reduceIte] at hr
              obtain ⟨t, hlen, hrun⟩ := (ih qm).mp (Nat.pos_of_ne_zero hr)
              simp only [unionBetweenUnaryNFA, decide_eq_true_eq] at hst
              obtain ⟨d, hd⟩ := hst
              exact ⟨d :: t, by simp [hlen], by simpa [hd] using hrun⟩
            · simp [hst] at hr
      · rintro ⟨t, hlen, hrun⟩
        cases t with
        | nil => simp at hlen
        | cons d t =>
            refine ⟨some (M.step q₁ d), ?_⟩
            have hst : (unionBetweenUnaryNFA M q a b).step (some q₁) (some (M.step q₁ d)) = true := by
              simp only [unionBetweenUnaryNFA, decide_eq_true_eq]; exact ⟨d, rfl⟩
            simp only [hst, ↓reduceIte]
            exact ((ih (M.step q₁ d)).mpr ⟨t, by simpa using hlen, hrun⟩).ne'

private theorem unionBetweenUnaryNFA_acceptPathCount_succ_pos {α Q : Type} [Fintype α]
    [LinearOrder α] [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) (q : Q) (a b : α) (ℓ : ℕ) :
    0 < (unionBetweenUnaryNFA M q a b).acceptPathCount (ℓ + 1) ↔
      ∃ c : α, a < c ∧ c < b ∧ ∃ t : List α, t.length = ℓ ∧
        M.accept (M.runFrom (M.step q c) t) = true := by
  simp only [UnaryXNFA.acceptPathCount, UnaryXNFA.acceptPathCountFrom, UnaryXNFA.pathCount_succ,
    Nat.pos_iff_ne_zero, ne_eq, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies]
  push Not
  constructor
  · rintro ⟨s', hs'⟩
    cases s' with
    | none => simp [unionBetweenUnaryNFA] at hs'
    | some qf =>
        by_cases hacc : M.accept qf = true
        · simp only [unionBetweenUnaryNFA, hacc, ↓reduceIte] at hs'
          have hex : ∃ r : Option Q, (if (unionBetweenUnaryNFA M q a b).step none r then
              (unionBetweenUnaryNFA M q a b).pathCount r ℓ (some qf) else 0) ≠ 0 := by
            by_contra hall; push Not at hall
            exact hs' (Finset.sum_eq_zero fun r _ => hall r)
          obtain ⟨r, hr⟩ := hex
          cases r with
          | none => simp [unionBetweenUnaryNFA] at hr
          | some q₁ =>
              by_cases hst : (unionBetweenUnaryNFA M q a b).step none (some q₁) = true
              · simp only [hst, ↓reduceIte] at hr
                simp only [unionBetweenUnaryNFA, decide_eq_true_eq] at hst
                obtain ⟨c, hac, hcb, hqc⟩ := hst
                obtain ⟨t, hlen, hrun⟩ :=
                  (unionBetweenUnaryNFA_pathCount_some M q a b q₁ ℓ qf).mp (Nat.pos_of_ne_zero hr)
                exact ⟨c, hac, hcb, t, hlen, by simpa [hqc, hrun] using hacc⟩
              · simp [hst] at hr
        · simp [unionBetweenUnaryNFA, hacc] at hs'
  · rintro ⟨c, hac, hcb, t, hlen, hacc⟩
    refine ⟨some (M.runFrom (M.step q c) t), ?_⟩
    simp only [unionBetweenUnaryNFA, hacc, ↓reduceIte]
    intro hsum
    have h0 := Finset.sum_eq_zero_iff.mp hsum (some (M.step q c)) (Finset.mem_univ _)
    have hst : decide (∃ c' : α, a < c' ∧ c' < b ∧ M.step q c' = M.step q c) = true := by
      rw [decide_eq_true_eq]; exact ⟨c, hac, hcb, rfl⟩
    simp only [hst, ↓reduceIte] at h0
    exact ((unionBetweenUnaryNFA_pathCount_some M q a b (M.step q c) ℓ _).mpr ⟨t, hlen, rfl⟩).ne' h0

private theorem exists_between_exclusion_unaryDFA {α Q : Type} [Fintype α] [LinearOrder α]
    [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) (q : Q) (a b : α) :
    ∃ (k : ℕ) (U : UnaryDFA (Fin k)),
      k ≤ 2 * (Fintype.card Q + 1) ^ 2 + 1 + landauF (Fintype.card Q + 1) ∧
      ∀ ℓ : ℕ, U.acceptsLen ℓ = true ↔
        ∀ c : α, a < c → c < b → ∀ t : List α, t.length = ℓ →
          M.accept (M.runFrom (M.step q c) t) ≠ true := by
  obtain ⟨k, D, hk, hacc⟩ := unaryDFA_complement_of_unaryNFA (unionBetweenUnaryNFA M q a b)
  rw [Fintype.card_option] at hk
  let U : UnaryDFA (Fin k) := { start := D.step D.start, step := D.step, accept := D.accept }
  refine ⟨k, U, hk, fun ℓ => ?_⟩
  have hshift : U.acceptsLen ℓ = D.acceptsLen (ℓ + 1) := by
    have haux : ∀ (m : ℕ) (s : Fin k), U.evalFrom s m = D.evalFrom s m := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ _ ih => intro s; exact ih (D.step s)
    unfold UnaryDFA.acceptsLen UnaryDFA.eval
    change D.accept (U.evalFrom (D.step D.start) ℓ) = D.accept (D.evalFrom D.start (ℓ + 1))
    rw [haux ℓ (D.step D.start)]; rfl
  rw [hshift, hacc (ℓ + 1)]
  have hpos := unionBetweenUnaryNFA_acceptPathCount_succ_pos M q a b ℓ
  constructor
  · intro h0 c hac hcb t htlen htacc; have hgt := hpos.mpr ⟨c, hac, hcb, t, htlen, htacc⟩; omega
  · intro hno; by_contra hne
    obtain ⟨c, hac, hcb, t, htlen, htacc⟩ := hpos.mp (Nat.pos_of_ne_zero hne)
    exact hno c hac hcb t htlen htacc

private structure LPSuffixState {α Q : Type} (kB kS : Q → ℕ) (kX : Q → α → α → ℕ)
    (step : Q → α → Q) where
  q : Q
  a : α
  b : α
  qB : Fin (kB (step q a))
  qS : Fin (kS (step q b))
  qX : Fin (kX q a b)
  deriving DecidableEq

private def lpSuffixStateEquiv {α Q : Type} (kB kS : Q → ℕ) (kX : Q → α → α → ℕ)
    (step : Q → α → Q) :
    LPSuffixState kB kS kX step ≃
      (q : Q) × (a : α) × (b : α) × (Fin (kB (step q a)) × Fin (kS (step q b)) × Fin (kX q a b)) where
  toFun s := ⟨s.q, s.a, s.b, s.qB, s.qS, s.qX⟩
  invFun s := ⟨s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable instance instFintypeLPSuffixState {α Q : Type} [Fintype α] [Fintype Q]
    (kB kS : Q → ℕ) (kX : Q → α → α → ℕ) (step : Q → α → Q) :
    Fintype (LPSuffixState kB kS kX step) :=
  Fintype.ofEquiv _ (lpSuffixStateEquiv kB kS kX step).symm

private def reindexNormFST {Q Q' α β : Type} (e : Q ≃ Q') (T : NormFST Q α β) :
    NormFST Q' α β where
  init := T.init.map e
  accept := T.accept.map e
  trans := T.trans.map fun t => ⟨e t.src, t.inp, t.out, e t.dst⟩

private def reindexNormFSTRun {Q Q' α β : Type} (e : Q ≃ Q') (r : NormFSTRun Q α β) :
    NormFSTRun Q' α β where
  startState := e r.startState
  edges := r.edges.map fun t => ⟨e t.src, t.inp, t.out, e t.dst⟩

private theorem reindexNormFST_validEdges {Q Q' α β : Type} (e : Q ≃ Q') (T : NormFST Q α β)
    (q₁ q₂ : Q) (es : List (NormTrans Q α β)) :
    validFSTEdges (reindexNormFST e T) (e q₁) (es.map fun t => ⟨e t.src, t.inp, t.out, e t.dst⟩)
      (e q₂) ↔ validFSTEdges T q₁ es q₂ := by
  induction es generalizing q₁ with
  | nil => simp [validFSTEdges]
  | cons t es ih =>
      simp only [List.map_cons, validFSTEdges, reindexNormFST, List.mem_map]
      constructor
      · rintro ⟨⟨t', ht', heq⟩, hsrc, hrest⟩
        have ht_eq : t' = t := by
          cases t; cases t'
          simp only [NormTrans.mk.injEq] at heq
          rcases heq with ⟨h1, h2, h3, h4⟩
          rw [e.injective h1, h2, h3, e.injective h4]
        rw [ht_eq] at ht'
        exact ⟨ht', e.injective hsrc, (ih t.dst).mp hrest⟩
      · rintro ⟨ht, hsrc, hrest⟩
        exact ⟨⟨t, ht, rfl⟩, congrArg e hsrc, (ih t.dst).mpr hrest⟩

private theorem reindexNormFST_run_back {Q Q' α β : Type} (e : Q ≃ Q') (r' : NormFSTRun Q' α β) :
    reindexNormFSTRun e (reindexNormFSTRun e.symm r') = r' := by
  cases r' with
  | mk q0 es =>
      simp only [reindexNormFSTRun, Equiv.apply_symm_apply, List.map_map, NormFSTRun.mk.injEq, true_and]
      induction es with
      | nil => rfl
      | cons t es ih => cases t; simp [ih]

private theorem reindexNormFST_accepting_iff {Q Q' α β : Type} (e : Q ≃ Q') (T : NormFST Q α β)
    (r' : NormFSTRun Q' α β) :
    IsAcceptingFSTRun (reindexNormFST e T) r' ↔
      IsAcceptingFSTRun T (reindexNormFSTRun e.symm r') := by
  have hback := reindexNormFST_run_back e r'
  constructor
  · rintro ⟨hinit, qf', hacc, hval⟩
    simp only [reindexNormFST, List.mem_map] at hinit hacc
    obtain ⟨q₀, hq₀, hq₀eq⟩ := hinit
    obtain ⟨qf, hqf, hqfeq⟩ := hacc
    have hed : ((reindexNormFSTRun e.symm r').edges.map fun t => ⟨e t.src, t.inp, t.out, e t.dst⟩) =
        r'.edges := congrArg NormFSTRun.edges hback
    have hvalT := (reindexNormFST_validEdges e T (e.symm r'.startState) qf _).mp
      (by rw [hed, Equiv.apply_symm_apply, hqfeq]; exact hval)
    exact ⟨by simpa [reindexNormFSTRun, ← hq₀eq] using hq₀, qf, hqf, hvalT⟩
  · rintro ⟨hinit, qf, hqf, hval⟩
    rw [← hback]
    exact ⟨List.mem_map.mpr ⟨_, hinit, rfl⟩, e qf, List.mem_map.mpr ⟨qf, hqf, rfl⟩,
      (reindexNormFST_validEdges e T _ qf _).mpr hval⟩

private theorem reindexNormFST_run_symm_apply {Q Q' α β : Type} (e : Q ≃ Q') (r : NormFSTRun Q α β) :
    reindexNormFSTRun e.symm (reindexNormFSTRun e r) = r := by
  cases r with
  | mk q0 es =>
      simp only [reindexNormFSTRun, Equiv.symm_apply_apply, List.map_map, NormFSTRun.mk.injEq, true_and]
      induction es with
      | nil => rfl
      | cons t es ih => cases t; simp [ih]

private theorem reindexNormFST_rel {Q Q' α β : Type} (e : Q ≃ Q') (T : NormFST Q α β)
    (u : List α) (v : List β) : (u, v) ∈ (reindexNormFST e T).rel ↔ (u, v) ∈ T.rel := by
  rw [normFST_rel_iff_exists_run, normFST_rel_iff_exists_run]
  constructor
  · rintro ⟨r', hr', hin, hout⟩
    exact ⟨reindexNormFSTRun e.symm r', (reindexNormFST_accepting_iff e T r').mp hr',
      by simpa [NormFSTRun.inputWord, reindexNormFSTRun, List.flatMap_map] using hin,
      by simpa [NormFSTRun.outputWord, reindexNormFSTRun, List.flatMap_map] using hout⟩
  · rintro ⟨r, hr, hin, hout⟩
    refine ⟨reindexNormFSTRun e r, (reindexNormFST_accepting_iff e T _).mpr ?_,
      by simpa [NormFSTRun.inputWord, reindexNormFSTRun, List.flatMap_map] using hin,
      by simpa [NormFSTRun.outputWord, reindexNormFSTRun, List.flatMap_map] using hout⟩
    rwa [reindexNormFST_run_symm_apply]

private theorem reindexNormFST_unambiguous {Q Q' α β : Type} (e : Q ≃ Q') (T : NormFST Q α β)
    (hU : IsUnambiguousNormFST T) : IsUnambiguousNormFST (reindexNormFST e T) := by
  intro r₁' r₂' h₁' h₂' hin
  have heq := hU _ _ ((reindexNormFST_accepting_iff e T r₁').mp h₁')
    ((reindexNormFST_accepting_iff e T r₂').mp h₂')
    (by simpa [NormFSTRun.inputWord, reindexNormFSTRun, List.flatMap_map] using hin)
  rw [← reindexNormFST_run_back e r₁', ← reindexNormFST_run_back e r₂', heq]

private def lpCopyEdges {α Q : Type} {kB kS : Q → ℕ} {kX : Q → α → α → ℕ}
    (step : Q → α → Q) (q : Q) :
    List α → List (NormTrans (Q ⊕ LPSuffixState kB kS kX step) α α)
  | [] => []
  | c :: p => ⟨Sum.inl q, some c, some c, Sum.inl (step q c)⟩ :: lpCopyEdges step (step q c) p

private def lpSufEdges {α Q : Type} {kB kS : Q → ℕ} {kX : Q → α → α → ℕ}
    (step : Q → α → Q) (AS : (q : Q) → AngDFA α (Fin (kS q)))
    (AX : (q : Q) → (a b : α) → UnaryDFA (Fin (kX q a b)))
    (q : Q) (a b : α) :
    ∀ (x y : List α), x.length = y.length →
    (Fin (x.length + 1) → Fin (kB (step q a))) →
    Fin (kS (step q b)) → Fin (kX q a b) →
    List (NormTrans (Q ⊕ LPSuffixState kB kS kX step) α α)
  | [], [], _, _, _, _ => []
  | x0 :: xs, y0 :: ys, hlen, rB, qS, qX =>
      let s0 : LPSuffixState kB kS kX step := ⟨q, a, b, rB 0, qS, qX⟩
      let qS' := (AS (step q b)).step qS y0
      let qX' := (AX q a b).step qX
      let s1 : LPSuffixState kB kS kX step := ⟨q, a, b, rB (Fin.succ 0), qS', qX'⟩
      ⟨Sum.inr s0, some x0, some y0, Sum.inr s1⟩ ::
        lpSufEdges step AS AX q a b xs ys (Nat.succ.inj hlen) (fun i => rB i.succ) qS' qX'

/-- **Repaired Theorem 15 (`Fleischer & Shallit 2020`, p. 10) — Explicit Length-Preserving
Unambiguous Successor Transducer:**
Given an `n`-state DFA `M` over a finite linearly ordered alphabet `α`, constructs a
letter-to-letter unambiguous normalized transducer `T` on at most
`n + n * |α|^2 * (2 * B_S + 2 * n^2 + 1 + F(n)) * B_S * (2 * (n + 1)^2 + 1 + F(n + 1))`
states (`B_S = lexSmallestDFABound n`) mapping every `L(M)`-length-preserving word to its
`L(M)`-successor and rejecting all other words. -/
theorem fleischerS20_theorem15_explicit {α Q : Type} [Fintype α] [LinearOrder α]
    [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) :
    ∃ (k : ℕ) (T : NormFST (Fin k) α α),
      k ≤ Fintype.card Q + Fintype.card Q * Fintype.card α ^ 2 *
          (2 * lexSmallestDFABound (Fintype.card Q) + 2 * Fintype.card Q ^ 2 + 1 +
            landauF (Fintype.card Q)) *
          lexSmallestDFABound (Fintype.card Q) *
          (2 * (Fintype.card Q + 1) ^ 2 + 1 + landauF (Fintype.card Q + 1)) ∧
      (∀ e ∈ T.trans, (∃ a : α, e.inp = some a) ∧ (∃ b : α, e.out = some b)) ∧
      IsUnambiguousNormFST T ∧
      ∀ u v : List α, (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp M) u v ∧ v.length = u.length := by
  classical
  set n := Fintype.card Q
  have hB_ex := fun q : Q => fleischerS20_corollary13_repaired_exact (dfaFromState M q)
  have hS_ex := fun q : Q => fleischerS20_theorem8_exact (dfaFromState M q)
  have hX_ex := fun (q : Q) (a b : α) => exists_between_exclusion_unaryDFA M q a b
  let kB : Q → ℕ := fun q => Classical.choose (hB_ex q)
  let AB : (q : Q) → RS59NFA (Fin (kB q)) α := fun q => Classical.choose (Classical.choose_spec (hB_ex q))
  have hB_spec := fun q : Q => Classical.choose_spec (Classical.choose_spec (hB_ex q))
  let kS : Q → ℕ := fun q => Classical.choose (hS_ex q)
  let AS : (q : Q) → AngDFA α (Fin (kS q)) := fun q => Classical.choose (Classical.choose_spec (hS_ex q))
  have hS_spec := fun q : Q => Classical.choose_spec (Classical.choose_spec (hS_ex q))
  let kX : Q → α → α → ℕ := fun q a b => Classical.choose (hX_ex q a b)
  let AX : (q : Q) → (a b : α) → UnaryDFA (Fin (kX q a b)) :=
    fun q a b => Classical.choose (Classical.choose_spec (hX_ex q a b))
  have hX_spec := fun (q : Q) (a b : α) => Classical.choose_spec (Classical.choose_spec (hX_ex q a b))
  let Suf := LPSuffixState kB kS kX M.step
  let St := Q ⊕ Suf
  let isCopyEdge : NormTrans St α α → Prop := fun e =>
    ∃ (q : Q) (c : α), e = ⟨Sum.inl q, some c, some c, Sum.inl (M.step q c)⟩
  let isSplitEdge : NormTrans St α α → Prop := fun e =>
    ∃ (q : Q) (a b : α) (qB0 : Fin (kB (M.step q a))),
      a < b ∧ (AB (M.step q a)).start qB0 = true ∧
      e = ⟨Sum.inl q, some a, some b,
        Sum.inr ⟨q, a, b, qB0, (AS (M.step q b)).start, (AX q a b).start⟩⟩
  let isSufEdge : NormTrans St α α → Prop := fun e =>
    ∃ (s : Suf) (x y : α) (qB' : Fin (kB (M.step s.q s.a))),
      (AB (M.step s.q s.a)).step s.qB x qB' = true ∧
      e = ⟨Sum.inr s, some x, some y,
        Sum.inr ⟨s.q, s.a, s.b, qB', (AS (M.step s.q s.b)).step s.qS y,
          (AX s.q s.a s.b).step s.qX⟩⟩
  let isAccSt : St → Prop := fun st =>
    match st with
    | Sum.inl _ => False
    | Sum.inr s =>
        (AB (M.step s.q s.a)).accept s.qB = true ∧
        (AS (M.step s.q s.b)).accept s.qS = true ∧
        (AX s.q s.a s.b).accept s.qX = true
  let copyEdges : List (NormTrans St α α) :=
    (Finset.univ : Finset (Q × α)).toList.map fun p =>
      ⟨Sum.inl p.1, some p.2, some p.2, Sum.inl (M.step p.1 p.2)⟩
  let splitEdges : List (NormTrans St α α) :=
    (Finset.univ : Finset ((q : Q) × (a : α) × (b : α) × Fin (kB (M.step q a)))).toList.filterMap
      fun p => if p.2.1 < p.2.2.1 ∧ (AB (M.step p.1 p.2.1)).start p.2.2.2 = true then
        some ⟨Sum.inl p.1, some p.2.1, some p.2.2.1,
          Sum.inr ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, (AS (M.step p.1 p.2.2.1)).start,
            (AX p.1 p.2.1 p.2.2.1).start⟩⟩ else none
  let sufEdges : List (NormTrans St α α) :=
    (Finset.univ : Finset ((s : Suf) × (x : α) × (y : α) × Fin (kB (M.step s.q s.a)))).toList.filterMap
      fun p => if (AB (M.step p.1.q p.1.a)).step p.1.qB p.2.1 p.2.2.2 = true then
        some ⟨Sum.inr p.1, some p.2.1, some p.2.2.1,
          Sum.inr ⟨p.1.q, p.1.a, p.1.b, p.2.2.2, (AS (M.step p.1.q p.1.b)).step p.1.qS p.2.2.1,
            (AX p.1.q p.1.a p.1.b).step p.1.qX⟩⟩ else none
  let T₀ : NormFST St α α :=
    { init := [Sum.inl M.start]
      accept := (Finset.univ : Finset St).toList.filter (fun st => decide (isAccSt st))
      trans := copyEdges ++ splitEdges ++ sufEdges }
  have hmem_trans : ∀ e : NormTrans St α α, e ∈ T₀.trans ↔ isCopyEdge e ∨ isSplitEdge e ∨ isSufEdge e := by
    intro e
    simp only [T₀, List.mem_append, copyEdges, splitEdges, sufEdges, List.mem_map,
      List.mem_filterMap, Finset.mem_toList, Finset.mem_univ, true_and]
    constructor
    · rintro ((⟨⟨q, c⟩, rfl⟩ | ⟨⟨q, a, b, qB0⟩, h⟩) | ⟨⟨s, x, y, qB'⟩, h⟩)
      · exact Or.inl ⟨q, c, rfl⟩
      · split_ifs at h with hc; cases h; exact Or.inr (Or.inl ⟨q, a, b, qB0, hc.1, hc.2, rfl⟩)
      · split_ifs at h with hc; cases h; exact Or.inr (Or.inr ⟨s, x, y, qB', hc, rfl⟩)
    · rintro (⟨q, c, rfl⟩ | ⟨q, a, b, qB0, hab, hst, rfl⟩ | ⟨s, x, y, qB', hst, rfl⟩)
      · exact Or.inl (Or.inl ⟨⟨q, c⟩, rfl⟩)
      · exact Or.inl (Or.inr ⟨⟨q, a, b, qB0⟩, by simp [hab, hst]⟩)
      · exact Or.inr ⟨⟨s, x, y, qB'⟩, by simp [hst]⟩
  have hmem_acc : ∀ st : St, st ∈ T₀.accept ↔ isAccSt st := fun st => by simp [T₀]
  -- Suffix run decomposition with exact canonical edge list `lpSufEdges`.
  have hsuf_dec : ∀ (es : List (NormTrans St α α)) (s0 : Suf) (st_end : St),
      validFSTEdges T₀ (Sum.inr s0) es st_end →
      ∃ (qBf : Fin (kB (M.step s0.q s0.a))) (qSf : Fin (kS (M.step s0.q s0.b))) (qXf : Fin (kX s0.q s0.a s0.b))
        (x y : List α) (hlen : x.length = y.length)
        (rB : Fin (x.length + 1) → Fin (kB (M.step s0.q s0.a))),
        st_end = Sum.inr ⟨s0.q, s0.a, s0.b, qBf, qSf, qXf⟩ ∧
        es.flatMap (fun e => optToList e.inp) = x ∧ es.flatMap (fun e => optToList e.out) = y ∧
        rB 0 = s0.qB ∧ rB (Fin.last x.length) = qBf ∧
        (∀ i : Fin x.length, (AB (M.step s0.q s0.a)).step (rB i.castSucc) x[i] (rB i.succ) = true) ∧
        qSf = (AS (M.step s0.q s0.b)).runFrom s0.qS y ∧
        qXf = (AX s0.q s0.a s0.b).evalFrom s0.qX x.length ∧
        es = lpSufEdges M.step AS AX s0.q s0.a s0.b x y hlen rB s0.qS s0.qX := by
    intro es; induction es with
    | nil =>
        intro s0 st_end hval; cases hval
        exact ⟨s0.qB, s0.qS, s0.qX, [], [], rfl, fun _ => s0.qB, rfl, rfl, rfl, rfl, rfl,
          fun i => Fin.elim0 i, rfl, rfl, rfl⟩
    | cons e es ih =>
        intro s0 st_end ⟨he, hsrc, hrest⟩
        rcases (hmem_trans e).mp he with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩ | ⟨s, x0, y0, qB', hst, rfl⟩
        · simp at hsrc
        · simp at hsrc
        · have hs_eq : s = s0 := Sum.inr.inj hsrc; subst hs_eq
          let s1 : Suf := ⟨s.q, s.a, s.b, qB', (AS (M.step s.q s.b)).step s.qS y0, (AX s.q s.a s.b).step s.qX⟩
          obtain ⟨qBf, qSf, qXf, xt, yt, hlen, rBt, hst_end, hin, hout, hr0, hrl, hrst, hqS, hqX, hed⟩ :=
            ih s1 st_end hrest
          refine ⟨qBf, qSf, qXf, x0 :: xt, y0 :: yt, by simp [hlen], Fin.cons s.qB rBt, hst_end,
            by rw [List.flatMap_cons, hin]; rfl, by rw [List.flatMap_cons, hout]; rfl,
            by simp, by simpa using hrl,
            fun i => Fin.cases (by simpa [hr0] using hst) (fun j => by simpa using hrst j) i,
            by simpa [s1] using hqS,
            by simpa [s1, UnaryDFA.evalFrom] using hqX, ?_⟩
          simp only [lpSufEdges, Fin.cons_zero, Fin.cons_succ]
          rw [hr0, ← hed]
  -- Full accepting run decomposition with canonical edge list.
  have hacc_decomp : ∀ (r : NormFSTRun St α α), IsAcceptingFSTRun T₀ r →
      ∃ (p s₁ s₂ : List α) (hlen : s₁.length = s₂.length) (a b : α)
        (rB : Fin (s₁.length + 1) → Fin (kB (M.step (M.runFrom M.start p) a))),
        r.startState = Sum.inl M.start ∧
        r.inputWord = p ++ a :: s₁ ∧ r.outputWord = p ++ b :: s₂ ∧ a < b ∧
        IsAcceptingNFARun (AB (M.step (M.runFrom M.start p) a)) s₁ rB ∧
        (AS (M.step (M.runFrom M.start p) b)).lang s₂ = true ∧
        (AX (M.runFrom M.start p) a b).acceptsLen s₁.length = true ∧
        r.edges = lpCopyEdges M.step M.start p ++
          [⟨Sum.inl (M.runFrom M.start p), some a, some b,
            Sum.inr ⟨M.runFrom M.start p, a, b, rB 0,
              (AS (M.step (M.runFrom M.start p) b)).start, (AX (M.runFrom M.start p) a b).start⟩⟩] ++
          lpSufEdges M.step AS AX (M.runFrom M.start p) a b s₁ s₂ hlen rB
            (AS (M.step (M.runFrom M.start p) b)).start (AX (M.runFrom M.start p) a b).start := by
    have haux : ∀ (es : List (NormTrans St α α)) (q0 : Q) (st_f : St),
        validFSTEdges T₀ (Sum.inl q0) es st_f → isAccSt st_f →
        ∃ (p s₁ s₂ : List α) (hlen : s₁.length = s₂.length) (a b : α)
          (rB : Fin (s₁.length + 1) → Fin (kB (M.step (M.runFrom q0 p) a))),
          es.flatMap (fun e => optToList e.inp) = p ++ a :: s₁ ∧
          es.flatMap (fun e => optToList e.out) = p ++ b :: s₂ ∧ a < b ∧
          IsAcceptingNFARun (AB (M.step (M.runFrom q0 p) a)) s₁ rB ∧
          (AS (M.step (M.runFrom q0 p) b)).lang s₂ = true ∧
          (AX (M.runFrom q0 p) a b).acceptsLen s₁.length = true ∧
          es = lpCopyEdges M.step q0 p ++
            [⟨Sum.inl (M.runFrom q0 p), some a, some b,
              Sum.inr ⟨M.runFrom q0 p, a, b, rB 0,
                (AS (M.step (M.runFrom q0 p) b)).start, (AX (M.runFrom q0 p) a b).start⟩⟩] ++
            lpSufEdges M.step AS AX (M.runFrom q0 p) a b s₁ s₂ hlen rB
              (AS (M.step (M.runFrom q0 p) b)).start (AX (M.runFrom q0 p) a b).start := by
      intro es; induction es with
      | nil => intro _ _ hval hacc; cases hval; simp [isAccSt] at hacc
      | cons e es ih =>
          intro q0 st_f ⟨he, hsrc, hrest⟩ hacc
          rcases (hmem_trans e).mp he with ⟨q, c, rfl⟩ | ⟨q, a, b, qB0, hab, hstB, rfl⟩ | ⟨_, _, _, _, _, rfl⟩
          · have hq : q = q0 := Sum.inl.inj hsrc; subst hq
            obtain ⟨p, s₁, s₂, hlen, a, b, rB, hin, hout, hab, hrB, hAS, hAX, hed⟩ :=
              ih (M.step q c) st_f hrest hacc
            exact ⟨c :: p, s₁, s₂, hlen, a, b, rB,
              by rw [List.flatMap_cons, hin]; rfl, by rw [List.flatMap_cons, hout]; rfl,
              hab, hrB, hAS, hAX, by simp only [lpCopyEdges, AngDFA.runFrom_cons, List.cons_append, ← hed]⟩
          · have hq : q = q0 := Sum.inl.inj hsrc; subst hq
            let s0 : Suf := ⟨q, a, b, qB0, (AS (M.step q b)).start, (AX q a b).start⟩
            obtain ⟨qBf, qSf, qXf, s₁, s₂, hlen, rB, hst_f, hin, hout, hr0, hrl, hrst,
              hqS, hqX, hed⟩ := hsuf_dec es s0 st_f hrest
            subst hst_f; rcases hacc with ⟨haccB, haccS, haccX⟩
            have hsfB : (AB (M.step q a)).accept (rB (Fin.last s₁.length)) = true := by rw [hrl]; exact haccB
            have hsfS : (AS (M.step q b)).lang s₂ = true := by
              rw [show (AS (M.step q b)).lang s₂ = (AS (M.step q b)).accept ((AS (M.step q b)).runFrom _ s₂) from rfl,
                ← hqS]
              exact haccS
            have hsfX : (AX q a b).acceptsLen s₁.length = true := by
              unfold UnaryDFA.acceptsLen UnaryDFA.eval; rw [← hqX]; exact haccX
            refine ⟨[], s₁, s₂, hlen, a, b, rB,
              by rw [List.flatMap_cons, hin]; rfl, by rw [List.flatMap_cons, hout]; rfl,
              hab, ⟨by simpa [hr0] using hstB, hsfB, hrst⟩, hsfS, hsfX, ?_⟩
            simp only [lpCopyEdges, List.nil_append, List.singleton_append, AngDFA.runFrom_nil]
            rw [hr0, ← hed]
          · simp at hsrc
    intro r ⟨hinit, qf, hqf, hval⟩
    have hst : r.startState = Sum.inl M.start := by simpa [T₀] using hinit
    obtain ⟨p, s₁, s₂, hlen, a, b, rB, hin, hout, hab, hrB, hAS, hAX, hed⟩ :=
      haux r.edges M.start qf (hst ▸ hval) ((hmem_acc qf).mp hqf)
    exact ⟨p, s₁, s₂, hlen, a, b, rB, hst, hin, hout, hab, hrB, hAS, hAX, hed⟩
  -- Canonical forward validity of `lpCopyEdges` and `lpSufEdges`.
  have hcopy_ok : ∀ (p : List α) (q : Q),
      validFSTEdges T₀ (Sum.inl q) (lpCopyEdges (kB := kB) (kS := kS) (kX := kX) M.step q p)
        (Sum.inl (M.runFrom q p)) ∧
      (lpCopyEdges (kB := kB) (kS := kS) (kX := kX) M.step q p).flatMap (fun e => optToList e.inp) = p ∧
      (lpCopyEdges (kB := kB) (kS := kS) (kX := kX) M.step q p).flatMap (fun e => optToList e.out) = p := by
    intro p; induction p with
    | nil => intro q; exact ⟨rfl, rfl, rfl⟩
    | cons c p ih =>
        intro q; obtain ⟨hv, hi, ho⟩ := ih (M.step q c)
        exact ⟨⟨(hmem_trans _).mpr (Or.inl ⟨q, c, rfl⟩), rfl, hv⟩,
          by rw [lpCopyEdges, List.flatMap_cons, hi]; rfl,
          by rw [lpCopyEdges, List.flatMap_cons, ho]; rfl⟩
  have hsuf_ok : ∀ (q : Q) (a b : α) (x y : List α) (hlen : x.length = y.length)
      (rB : Fin (x.length + 1) → Fin (kB (M.step q a)))
      (qS : Fin (kS (M.step q b))) (qX : Fin (kX q a b)),
      (∀ i : Fin x.length, (AB (M.step q a)).step (rB i.castSucc) x[i] (rB i.succ) = true) →
      validFSTEdges T₀ (Sum.inr ⟨q, a, b, rB 0, qS, qX⟩) (lpSufEdges M.step AS AX q a b x y hlen rB qS qX)
        (Sum.inr ⟨q, a, b, rB (Fin.last x.length), (AS (M.step q b)).runFrom qS y, (AX q a b).evalFrom qX x.length⟩) ∧
      (lpSufEdges M.step AS AX q a b x y hlen rB qS qX).flatMap (fun e => optToList e.inp) = x ∧
      (lpSufEdges M.step AS AX q a b x y hlen rB qS qX).flatMap (fun e => optToList e.out) = y := by
    intro q a b x; induction x with
    | nil =>
        intro y hlen rB qS qX _
        cases y with
        | nil => exact ⟨rfl, rfl, rfl⟩
        | cons _ _ => simp at hlen
    | cons x0 xs ih =>
        intro y hlen rB qS qX hst
        cases y with
        | nil => simp at hlen
        | cons y0 ys =>
            obtain ⟨hv, hi, ho⟩ := ih ys (Nat.succ.inj hlen) (fun i => rB i.succ)
              ((AS (M.step q b)).step qS y0) ((AX q a b).step qX) (fun i => hst i.succ)
            have hstep0 : (AB (M.step q a)).step (rB 0) x0 (rB (Fin.succ 0)) = true := hst 0
            have hval0 : validFSTEdges T₀ (Sum.inr ⟨q, a, b, rB 0, qS, qX⟩)
                (lpSufEdges M.step AS AX q a b (x0 :: xs) (y0 :: ys) hlen rB qS qX)
                (Sum.inr ⟨q, a, b, rB (Fin.last (x0 :: xs).length),
                  (AS (M.step q b)).runFrom qS (y0 :: ys), (AX q a b).evalFrom qX (x0 :: xs).length⟩) := by
              refine ⟨(hmem_trans _).mpr (Or.inr (Or.inr ⟨⟨q, a, b, rB 0, qS, qX⟩, x0, y0, rB (Fin.succ 0),
                hstep0, rfl⟩)), rfl, ?_⟩
              simpa [UnaryDFA.evalFrom] using hv
            exact ⟨hval0, by rw [lpSufEdges, List.flatMap_cons, hi]; rfl,
              by rw [lpSufEdges, List.flatMap_cons, ho]; rfl⟩
  -- Exact relation equivalence for `T₀`.
  have hdfa_suf : ∀ (p : List α) (c : α) (t : List α),
      dfaLangProp (dfaFromState M (M.step (M.runFrom M.start p) c)) t ↔ dfaLangProp M (p ++ c :: t) := by
    intro p c t
    have hrun : ∀ (t : List α) (q' : Q),
        (dfaFromState M (M.step (M.runFrom M.start p) c)).runFrom q' t = M.runFrom q' t := by
      intro t; induction t with | nil => intro _; rfl | cons _ _ ih => intro _; exact ih _
    rw [dfaLangProp_iff_accept_runFrom, dfaLangProp_iff_accept_runFrom, AngDFA.runFrom_append, AngDFA.runFrom_cons]
    change M.accept ((dfaFromState M _).runFrom _ t) = true ↔ _
    rw [hrun]; rfl
  have hrel₀ : ∀ u v : List α, (u, v) ∈ T₀.rel ↔ IsLSuccessor (dfaLangProp M) u v ∧ v.length = u.length := by
    intro u v
    rw [isLSuccessor_length_preserving_iff]
    constructor
    · intro hmem
      obtain ⟨r, hr, hin, hout⟩ := (normFST_rel_iff_exists_run T₀ u v).mp hmem
      obtain ⟨p, s₁, s₂, hlen, a, b, rB, _, hin', hout', hab, hrB, hAS, hAX, _⟩ := hacc_decomp r hr
      refine ⟨p, s₁, s₂, a, b, hin.symm.trans hin', hout.symm.trans hout', hab, hlen, ?_, ?_, ?_⟩
      · have hB := ((hB_spec (M.step (M.runFrom M.start p) a)).2.2 s₁).mp
          ((nfa_accepts_iff_exists_run _ _).mpr ⟨rB, hrB⟩)
        intro t₁ ht₁ ht₁len
        exact hB t₁ ((hdfa_suf p a t₁).mpr ht₁) ht₁len
      · have hS := ((hS_spec (M.step (M.runFrom M.start p) b)).2 s₂).mp hAS
        have hpred : dfaLangProp (dfaFromState M (M.step (M.runFrom M.start p) b)) =
            (fun t₂ => dfaLangProp M (p ++ b :: t₂)) := funext fun t₂ => propext (hdfa_suf p b t₂)
        rwa [hpred] at hS
      · have hX := ((hX_spec (M.runFrom M.start p) a b).2 s₁.length).mp hAX
        intro c hac hcb t htL htlen
        rw [dfaLangProp_iff_accept_runFrom, AngDFA.runFrom_append, AngDFA.runFrom_cons] at htL
        exact hX c hac hcb t htlen htL
    · rintro ⟨p, s₁, s₂, a, b, rfl, rfl, hab, hslen, hB, hS, hX⟩
      have hB_acc : (AB (M.step (M.runFrom M.start p) a)).accepts s₁ := by
        rw [(hB_spec _).2.2]
        intro t₁ ht₁ ht₁len
        exact hB t₁ ((hdfa_suf p a t₁).mp ht₁) ht₁len
      obtain ⟨rB, hrB⟩ := (nfa_accepts_iff_exists_run _ _).mp hB_acc
      have hAS_acc : (AS (M.step (M.runFrom M.start p) b)).lang s₂ = true := by
        rw [(hS_spec _).2]
        have hpred : dfaLangProp (dfaFromState M (M.step (M.runFrom M.start p) b)) =
            (fun t₂ => dfaLangProp M (p ++ b :: t₂)) := funext fun t₂ => propext (hdfa_suf p b t₂)
        rwa [hpred]
      have hAX_acc : (AX (M.runFrom M.start p) a b).acceptsLen s₁.length = true := by
        rw [(hX_spec _ _ _).2]
        intro c hac hcb t htlen htacc
        have htL : dfaLangProp M (p ++ c :: t) := by
          rw [dfaLangProp_iff_accept_runFrom, AngDFA.runFrom_append, AngDFA.runFrom_cons]; exact htacc
        exact hX c hac hcb t htL htlen
      let q := M.runFrom M.start p
      let splitE : NormTrans St α α :=
        ⟨Sum.inl q, some a, some b, Sum.inr ⟨q, a, b, rB 0, (AS (M.step q b)).start, (AX q a b).start⟩⟩
      obtain ⟨hcv, hci, hco⟩ := hcopy_ok p M.start
      obtain ⟨hsv, hsi, hso⟩ := hsuf_ok q a b s₁ s₂ hslen rB (AS (M.step q b)).start (AX q a b).start hrB.2.2
      rw [normFST_rel_iff_exists_run]
      refine ⟨⟨Sum.inl M.start, lpCopyEdges M.step M.start p ++ [splitE] ++
          lpSufEdges M.step AS AX q a b s₁ s₂ hslen rB (AS (M.step q b)).start (AX q a b).start⟩,
        ⟨by simp [T₀], Sum.inr ⟨q, a, b, rB (Fin.last s₁.length),
          (AS (M.step q b)).runFrom (AS (M.step q b)).start s₂,
          (AX q a b).evalFrom (AX q a b).start s₁.length⟩,
          (hmem_acc _).mpr ⟨hrB.2.1, hAS_acc, hAX_acc⟩, ?_⟩, ?_, ?_⟩
      · have hsp : splitE ∈ T₀.trans := (hmem_trans splitE).mpr (Or.inr (Or.inl ⟨q, a, b, rB 0, hab, hrB.1, rfl⟩))
        exact (validFSTEdges_append ..).mpr ⟨_, (validFSTEdges_append ..).mpr ⟨Sum.inl q, hcv, hsp, rfl, rfl⟩, hsv⟩
      · rw [NormFSTRun.inputWord, List.flatMap_append, List.flatMap_append, hci, hsi,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; rfl
      · rw [NormFSTRun.outputWord, List.flatMap_append, List.flatMap_append, hco, hso,
          List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]; rfl
  -- Unambiguity of `T₀`.
  have hU₀ : IsUnambiguousNormFST T₀ := by
    intro r₁ r₂ hr₁ hr₂ hin
    obtain ⟨p₁, s₁, t₁, hlen₁, a₁, b₁, rB₁, hst₁, hin₁, hout₁, hab₁, hrB₁, _, _, hed₁⟩ := hacc_decomp r₁ hr₁
    obtain ⟨p₂, s₂, t₂, hlen₂, a₂, b₂, rB₂, hst₂, hin₂, hout₂, hab₂, hrB₂, _, _, hed₂⟩ := hacc_decomp r₂ hr₂
    have hout_eq : r₁.outputWord = r₂.outputWord :=
      isLSuccessor_unique
        ((hrel₀ _ _).mp ((normFST_rel_iff_exists_run T₀ _ _).mpr ⟨r₁, hr₁, rfl, rfl⟩)).1
        ((hrel₀ _ _).mp ((normFST_rel_iff_exists_run T₀ _ _).mpr ⟨r₂, hr₂, hin.symm, rfl⟩)).1
    obtain ⟨hp, ha, hb, hs, ht⟩ := mismatch_factor_unique
      (hin₁.symm.trans (hin.trans hin₂)) (hout₁.symm.trans (hout_eq.trans hout₂))
      (ne_of_lt hab₁) (ne_of_lt hab₂)
    subst hp ha hb hs ht
    have hrB_eq : rB₁ = rB₂ := (hB_spec (M.step (M.runFrom M.start p₁) a₁)).2.1 s₁ rB₁ rB₂ hrB₁ hrB₂
    subst hrB_eq
    cases r₁; cases r₂
    dsimp only at hst₁ hst₂ hed₁ hed₂
    rw [hst₁, hst₂, hed₁, hed₂]
  -- Cardinality bound and reindexing to `Fin (Fintype.card St)`.
  have hcard_St : Fintype.card St ≤
      n + n * Fintype.card α ^ 2 *
        (2 * lexSmallestDFABound n + 2 * n ^ 2 + 1 + landauF n) *
        lexSmallestDFABound n * (2 * (n + 1) ^ 2 + 1 + landauF (n + 1)) := by
    rw [Fintype.card_sum, Fintype.card_congr (lpSuffixStateEquiv kB kS kX M.step)]
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    set BB := 2 * lexSmallestDFABound n + 2 * n ^ 2 + 1 + landauF n
    set BS := lexSmallestDFABound n
    set BX := 2 * (n + 1) ^ 2 + 1 + landauF (n + 1)
    have hle_sum : (∑ q : Q, ∑ a : α, ∑ b : α, kB (M.step q a) * (kS (M.step q b) * kX q a b)) ≤
        ∑ _q : Q, ∑ _a : α, ∑ _b : α, BB * BS * BX :=
      Finset.sum_le_sum fun q _ => Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
        have h1 : kB (M.step q a) ≤ BB := (hB_spec (M.step q a)).1
        have h2 : kS (M.step q b) ≤ BS := (hS_spec (M.step q b)).1
        have h3 : kX q a b ≤ BX := (hX_spec q a b).1
        calc kB (M.step q a) * (kS (M.step q b) * kX q a b)
            ≤ BB * (BS * BX) := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
          _ = BB * BS * BX := by ring
    have hconst : (∑ _q : Q, ∑ _a : α, ∑ _b : α, BB * BS * BX) = n * Fintype.card α ^ 2 * BB * BS * BX := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]; dsimp only [n]; ring
    rw [hconst] at hle_sum
    have hq_eq : Fintype.card Q = n := rfl
    rw [hq_eq]
    exact Nat.add_le_add_left hle_sum n
  let e : St ≃ Fin (Fintype.card St) := Fintype.equivFin St
  refine ⟨Fintype.card St, reindexNormFST e T₀, hcard_St, ?_, reindexNormFST_unambiguous e T₀ hU₀,
    fun u v => (reindexNormFST_rel e T₀ u v).trans (hrel₀ u v)⟩
  intro tr htr
  simp only [reindexNormFST, List.mem_map] at htr
  obtain ⟨t, ht, rfl⟩ := htr
  rcases (hmem_trans t).mp ht with ⟨_, c, rfl⟩ | ⟨_, a, b, _, _, _, rfl⟩ | ⟨_, x, y, _, _, rfl⟩
  · exact ⟨⟨c, rfl⟩, ⟨c, rfl⟩⟩
  · exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
  · exact ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩

-- Shared polynomial-times-Landau bound helper for Theorems 15 and 17.
private theorem thm15_bound_le_poly {m A : ℕ} (hm : 3 ≤ m) :
    m + m * A ^ 2 * (2 * lexSmallestDFABound m + 2 * m ^ 2 + 1 + landauF m) *
        lexSmallestDFABound m * (2 * (m + 1) ^ 2 + 1 + landauF (m + 1)) ≤
      (1 + 4096 * (A ^ 2 + 1)) * m ^ 15 * landauF (m + 1) ^ 3 := by
  have hF : 1 ≤ landauF m := one_le_landauF m
  have hF1 : 1 ≤ landauF (m + 1) := one_le_landauF (m + 1)
  have hF_le : landauF m ≤ landauF (m + 1) := landauF_mono (Nat.le_succ m)
  have hBS_le : lexSmallestDFABound m ≤ 14 * m ^ 6 * landauF (m + 1) := by
    unfold lexSmallestDFABound; rw [Nat.max_eq_left hm]
    exact (lexSmallestDFABoundCore_le hm).trans (Nat.mul_le_mul_left (14 * m ^ 6) hF_le)
  have hBB_le : 2 * lexSmallestDFABound m + 2 * m ^ 2 + 1 + landauF m ≤ 32 * m ^ 6 * landauF (m + 1) := by
    have hm2_6 : m ^ 2 ≤ m ^ 6 := Nat.pow_le_pow_right (by omega) (by omega)
    have h1_6 : 1 ≤ m ^ 6 := Nat.one_le_pow 6 m (by omega)
    nlinarith
  have hBX_le : 2 * (m + 1) ^ 2 + 1 + landauF (m + 1) ≤ 9 * m ^ 2 * landauF (m + 1) := by
    have h1 : 2 * (m + 1) ^ 2 + 1 ≤ 8 * m ^ 2 := by nlinarith
    have h2 : 1 ≤ m ^ 2 := by nlinarith
    nlinarith
  have hprod : (2 * lexSmallestDFABound m + 2 * m ^ 2 + 1 + landauF m) *
      lexSmallestDFABound m * (2 * (m + 1) ^ 2 + 1 + landauF (m + 1)) ≤
      4032 * m ^ 14 * landauF (m + 1) ^ 3 := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul hBB_le hBS_le) hBX_le
    have h2 : (32 * m ^ 6 * landauF (m + 1)) * (14 * m ^ 6 * landauF (m + 1)) *
        (9 * m ^ 2 * landauF (m + 1)) = 4032 * m ^ 14 * landauF (m + 1) ^ 3 := by ring
    rwa [h2] at h1
  have hterm2 : m * A ^ 2 * (2 * lexSmallestDFABound m + 2 * m ^ 2 + 1 + landauF m) *
      lexSmallestDFABound m * (2 * (m + 1) ^ 2 + 1 + landauF (m + 1)) ≤
      4032 * A ^ 2 * m ^ 15 * landauF (m + 1) ^ 3 := by
    have hmul := Nat.mul_le_mul_left (m * A ^ 2) hprod
    have r1 : m * A ^ 2 * ((2 * lexSmallestDFABound m + 2 * m ^ 2 + 1 + landauF m) *
        lexSmallestDFABound m * (2 * (m + 1) ^ 2 + 1 + landauF (m + 1))) =
        m * A ^ 2 * (2 * lexSmallestDFABound m + 2 * m ^ 2 + 1 + landauF m) *
        lexSmallestDFABound m * (2 * (m + 1) ^ 2 + 1 + landauF (m + 1)) := by ring
    have r2 : m * A ^ 2 * (4032 * m ^ 14 * landauF (m + 1) ^ 3) =
        4032 * A ^ 2 * m ^ 15 * landauF (m + 1) ^ 3 := by ring
    rwa [r1, r2] at hmul
  have hm_le_big : m ≤ m ^ 15 * landauF (m + 1) ^ 3 := by
    have h1 : m ≤ m ^ 15 := le_self_pow₀ (by omega) (by omega)
    have h2 : 1 ≤ landauF (m + 1) ^ 3 := Nat.one_le_pow 3 _ hF1
    nlinarith
  have h4032 : 4032 * A ^ 2 ≤ 4096 * (A ^ 2 + 1) := by omega
  have hmul4 : 4032 * A ^ 2 * (m ^ 15 * landauF (m + 1) ^ 3) ≤
      4096 * (A ^ 2 + 1) * (m ^ 15 * landauF (m + 1) ^ 3) := Nat.mul_le_mul_right _ h4032
  nlinarith

/-- **Repaired Theorem 15 (Subexponential Form):**
For every fixed finite linearly ordered alphabet `α` and exponent `c : ℕ`, every sufficiently
large `n`-state DFA over `α` admits an unambiguous length-preserving successor transducer on
`k` states with `k^c ≤ 2^n`. -/
theorem fleischerS20_theorem15_subexponential (α : Type) [Fintype α] [LinearOrder α] (c : ℕ) :
    ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (M : AngDFA α Q),
      N ≤ Fintype.card Q →
      ∃ (k : ℕ) (T : NormFST (Fin k) α α),
        k ^ c ≤ 2 ^ Fintype.card Q ∧
        IsUnambiguousNormFST T ∧
        ∀ u v : List α, (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp M) u v ∧ v.length = u.length := by
  obtain ⟨N₀, hN₀⟩ := subexp_poly_mul_landauF (1 + 4096 * (Fintype.card α ^ 2 + 1)) 15 3 1 c
  refine ⟨max 3 N₀, fun Q _ _ M hn => ?_⟩
  obtain ⟨k, T, hk, _, hU, hrel⟩ := fleischerS20_theorem15_explicit M
  have hk_le := hk.trans (thm15_bound_le_poly (m := Fintype.card Q) (A := Fintype.card α) (by omega))
  exact ⟨k, T, (Nat.pow_le_pow_left hk_le c).trans (hN₀ (Fintype.card Q) (by omega)), hU, hrel⟩

/-! ## Section 5: Padding and Full Unambiguous Successor Transducer (`Lemma 16` & `Theorem 17`) -/

/-- Extended alphabet adjoining a new smallest padding symbol `pad` (`⋄`) to `α`. -/
inductive PadSym (α : Type) where
  -- Smallest padding symbol `⋄`.
  | pad : PadSym α
  -- Embedded original alphabet symbol.
  | sym : α → PadSym α
  deriving DecidableEq

/-- Equivalence between `PadSym α` and `Option α`. -/
def padSymEquivOption (α : Type) : PadSym α ≃ Option α where
  toFun | .pad => none | .sym a => some a
  invFun | none => .pad | some a => .sym a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance instFintypePadSym {α : Type} [Fintype α] : Fintype (PadSym α) :=
  Fintype.ofEquiv (Option α) (padSymEquivOption α).symm

/-- `PadSym α` inherits a linear order with `pad < sym a` for all `a : α`. -/
instance instLinearOrderPadSym {α : Type} [LinearOrder α] : LinearOrder (PadSym α) where
  le x y := match x, y with | .pad, _ => True | .sym _, .pad => False | .sym a, .sym b => a ≤ b
  lt x y := match x, y with | .pad, .sym _ => True | .sym a, .sym b => a < b | _, _ => False
  le_refl x := by cases x <;> simp
  le_trans x y z := by cases x <;> cases y <;> cases z <;> simp; exact le_trans
  lt_iff_le_not_ge x y := by
    cases x <;> cases y
    · simp
    · simp
    · simp
    · exact lt_iff_le_not_ge
  le_antisymm x y := by cases x <;> cases y <;> simp; intro h1 h2; exact le_antisymm h1 h2
  le_total x y := by cases x <;> cases y <;> simp; exact le_total _ _
  toDecidableLE x y := match x, y with
    | .pad, _ => isTrue trivial | .sym _, .pad => isFalse id
    | .sym a, .sym b => inferInstanceAs (Decidable (a ≤ b))

/-- Exact cardinality of `PadSym α` is `|α| + 1`. -/
theorem padSym_card (α : Type) [Fintype α] : Fintype.card (PadSym α) = Fintype.card α + 1 := by
  rw [Fintype.card_congr (padSymEquivOption α), Fintype.card_option]

/-- State space for the `(n + 2)`-state DFA `padDFA M` recognizing `⋄^* L(M)`. -/
inductive PadState (Q : Type) where
  -- Initial state absorbing leading padding symbols `⋄^*`.
  | padStart : PadState Q
  -- Active simulation state inside `M` after reading at least one non-pad symbol.
  | active : Q → PadState Q
  -- Dead sink entered upon reading `⋄` after a non-pad symbol.
  | dead : PadState Q
  deriving DecidableEq

/-- Equivalence between `PadState Q` and `Unit ⊕ Q ⊕ Unit`. -/
def padStateEquiv (Q : Type) : PadState Q ≃ Unit ⊕ Q ⊕ Unit where
  toFun | .padStart => Sum.inl () | .active q => Sum.inr (Sum.inl q) | .dead => Sum.inr (Sum.inr ())
  invFun | Sum.inl () => .padStart | Sum.inr (Sum.inl q) => .active q | Sum.inr (Sum.inr ()) => .dead
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | q | ⟨⟩ <;> rfl

instance instFintypePadState {Q : Type} [Fintype Q] : Fintype (PadState Q) :=
  Fintype.ofEquiv _ (padStateEquiv Q).symm

/-- Exact state count of `PadState Q` is `|Q| + 2`. -/
theorem padState_card (Q : Type) [Fintype Q] : Fintype.card (PadState Q) = Fintype.card Q + 2 := by
  rw [Fintype.card_congr (padStateEquiv Q)]; simp [Fintype.card_sum]; omega

/-- The `(n + 2)`-state DFA recognizing `⋄^* L(M)`. -/
def padDFA {α Q : Type} (M : AngDFA α Q) : AngDFA (PadSym α) (PadState Q) where
  start := .padStart
  step s a := match s, a with
    | .padStart, .pad => .padStart
    | .padStart, .sym x => .active (M.step M.start x)
    | .active _, .pad => .dead
    | .active q, .sym x => .active (M.step q x)
    | .dead, _ => .dead
  accept s := match s with | .padStart => M.accept M.start | .active q => M.accept q | .dead => false

private theorem padDFA_runFrom_dead {α Q : Type} (M : AngDFA α Q) (w : List (PadSym α)) :
    (padDFA M).runFrom .dead w = .dead := by
  induction w with | nil => rfl | cons _ _ ih => exact ih

private theorem padDFA_runFrom_active_accept {α Q : Type} (M : AngDFA α Q) (q : Q)
    (w : List (PadSym α)) :
    (padDFA M).accept ((padDFA M).runFrom (.active q) w) = true ↔
      ∃ u : List α, w = u.map .sym ∧ M.accept (M.runFrom q u) = true := by
  induction w generalizing q with
  | nil =>
      constructor
      · intro h; exact ⟨[], rfl, h⟩
      · rintro ⟨u, hu, hacc⟩
        cases u with
        | nil => exact hacc
        | cons _ _ => simp at hu
  | cons s w ih =>
      cases s with
      | pad =>
          have h1 : (padDFA M).runFrom (.active q) (.pad :: w) = .dead := padDFA_runFrom_dead M w
          rw [h1]
          exact ⟨fun h => (by cases h), fun ⟨u, hu, _⟩ => by cases u <;> simp at hu⟩
      | sym a =>
          have hstep : (padDFA M).runFrom (.active q) (.sym a :: w) =
              (padDFA M).runFrom (.active (M.step q a)) w := rfl
          rw [hstep, ih (M.step q a)]
          constructor
          · rintro ⟨u, rfl, hacc⟩; exact ⟨a :: u, rfl, hacc⟩
          · rintro ⟨u, hu, hacc⟩
            cases u with
            | nil => simp at hu
            | cons a' u =>
                simp only [List.map_cons, List.cons.injEq, PadSym.sym.injEq] at hu
                rcases hu with ⟨rfl, rfl⟩; exact ⟨u, rfl, hacc⟩

/-- Exact language of `padDFA M`: `⋄^* L(M)`. -/
theorem padDFA_lang_iff {α Q : Type} (M : AngDFA α Q) (w : List (PadSym α)) :
    dfaLangProp (padDFA M) w ↔
      ∃ (k : ℕ) (u : List α), dfaLangProp M u ∧ w = List.replicate k .pad ++ u.map .sym := by
  induction w with
  | nil =>
      constructor
      · intro h; exact ⟨0, [], h, rfl⟩
      · rintro ⟨k, u, hu, hnil⟩
        have hlen := congrArg List.length hnil
        simp only [List.length_nil, List.length_append, List.length_replicate, List.length_map] at hlen
        have hk0 : k = 0 := by omega
        have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hk0 hu0; exact hu
  | cons s w ih =>
      cases s with
      | pad =>
          have hstep : dfaLangProp (padDFA M) (.pad :: w) ↔ dfaLangProp (padDFA M) w := Iff.rfl
          rw [hstep, ih]
          constructor
          · rintro ⟨k, u, hu, rfl⟩; exact ⟨k + 1, u, hu, by rw [List.replicate_succ, List.cons_append]⟩
          · rintro ⟨k, u, hu, heq⟩
            cases k with
            | zero => cases u <;> simp at heq
            | succ k => rw [List.replicate_succ, List.cons_append, List.cons.injEq] at heq; exact ⟨k, u, hu, heq.2⟩
      | sym a =>
          have hstep : dfaLangProp (padDFA M) (.sym a :: w) ↔
              (padDFA M).accept ((padDFA M).runFrom (.active (M.step M.start a)) w) = true := Iff.rfl
          rw [hstep, padDFA_runFrom_active_accept]
          constructor
          · rintro ⟨u, rfl, hacc⟩; exact ⟨0, a :: u, hacc, rfl⟩
          · rintro ⟨k, u, hu, heq⟩
            cases k with
            | zero =>
                cases u with
                | nil => simp at heq
                | cons a' u =>
                    simp only [List.replicate_zero, List.nil_append, List.map_cons,
                      List.cons.injEq, PadSym.sym.injEq] at heq
                    rcases heq with ⟨rfl, rfl⟩; exact ⟨u, rfl, hu⟩
            | succ k => rw [List.replicate_succ, List.cons_append, List.cons.injEq] at heq; cases heq.1

private theorem padded_radixLt_iff {α : Type} [LinearOrder α] {L : ℕ} {u v : List α}
    (hu : u.length ≤ L) (hv : v.length ≤ L) :
    radixLt (List.replicate (L - u.length) (.pad : PadSym α) ++ u.map .sym)
            (List.replicate (L - v.length) (.pad : PadSym α) ++ v.map .sym) ↔ radixLt u v := by
  let up := List.replicate (L - u.length) (.pad : PadSym α) ++ u.map .sym
  let vp := List.replicate (L - v.length) (.pad : PadSym α) ++ v.map .sym
  have hup_len : up.length = L := by simp [up]; omega
  have hvp_len : vp.length = L := by simp [vp]; omega
  have hmap_lex : ∀ {x y : List α}, x.length = y.length →
      (lexLt (x.map (PadSym.sym : α → PadSym α)) (y.map .sym) ↔ lexLt x y) := by
    intro x; induction x with
    | nil => intro y hy; cases y <;> simp_all
    | cons a x ih =>
        intro y hy; cases y with
        | nil => simp at hy
        | cons b y =>
            simp only [List.map_cons, lexLt_cons_cons, PadSym.sym.injEq]
            have hlt_iff : ((PadSym.sym a : PadSym α) < .sym b) ↔ a < b := Iff.rfl
            rw [hlt_iff, ih (Nat.succ.inj hy)]
  change radixLt up vp ↔ radixLt u v
  unfold radixLt; simp only [hup_len, hvp_len, lt_self_iff_false, false_or, true_and]
  rcases lt_trichotomy u.length v.length with hlt | heq | hgt
  · have hpos : 0 < v.length := by omega
    have hsplit_u : up = List.replicate (L - v.length) .pad ++
        (.pad :: (List.replicate (v.length - u.length - 1) .pad ++ u.map .sym)) := by
      dsimp only [up]
      rw [show L - u.length = (L - v.length) + ((v.length - u.length - 1) + 1) by omega,
        List.replicate_add, List.replicate_succ, List.append_assoc, List.cons_append]
    have hv_cons : v = v[0]'hpos :: v.tail := by
      have hne : v ≠ [] := List.ne_nil_of_length_pos hpos
      rw [← List.head_eq_getElem_zero hne]; exact (List.cons_head_tail hne).symm
    have hsplit_v : vp = List.replicate (L - v.length) .pad ++ (.sym (v[0]'hpos) :: v.tail.map .sym) := by
      dsimp only [vp]; rw [List.append_cancel_left_eq]; conv_lhs => rw [hv_cons, List.map_cons]
    exact ⟨fun _ => Or.inl hlt, fun _ => by
      rw [hsplit_u, hsplit_v, lexLt_append_left_iff, lexLt_cons_cons]; exact Or.inl trivial⟩
  · have hru : List.replicate (L - u.length) (.pad : PadSym α) =
        List.replicate (L - v.length) .pad := by rw [heq]
    dsimp only [up, vp]; rw [hru, lexLt_append_left_iff, hmap_lex heq]; simp [heq]
  · have hpos : 0 < u.length := by omega
    have hu_cons : u = u[0]'hpos :: u.tail := by
      have hne : u ≠ [] := List.ne_nil_of_length_pos hpos
      rw [← List.head_eq_getElem_zero hne]; exact (List.cons_head_tail hne).symm
    have hsplit_u : up = List.replicate (L - u.length) .pad ++ (.sym (u[0]'hpos) :: u.tail.map .sym) := by
      dsimp only [up]; rw [List.append_cancel_left_eq]; conv_lhs => rw [hu_cons, List.map_cons]
    have hsplit_v : vp = List.replicate (L - u.length) .pad ++
        (.pad :: (List.replicate (u.length - v.length - 1) .pad ++ v.map .sym)) := by
      dsimp only [vp]
      rw [show L - v.length = (L - u.length) + ((u.length - v.length - 1) + 1) by omega,
        List.replicate_add, List.replicate_succ, List.append_assoc, List.cons_append]
    have hnot_lex : ¬ lexLt up vp := by
      rw [hsplit_u, hsplit_v, lexLt_append_left_iff, lexLt_cons_cons]
      rintro (hbad | ⟨hbad, _⟩)
      · exact hbad
      · cases hbad
    exact ⟨fun h => False.elim (hnot_lex h), fun h => by rcases h with h | ⟨h, _⟩ <;> omega⟩

/-- **Lemma 16 (`Fleischer & Shallit 2020`, p. 11) — Length Bound & Exact Padded Successor:**
For any `n`-state DFA `M` and word `u`:
1. If `v` is the `L(M)`-successor of `u`, then `|u| ≤ |v| ≤ |u| + n`.
2. For every word `w` over `PadSym α`, `w` is the length-preserving `L(padDFA M)`-successor of
   `⋄^n u` iff `w = ⋄^{n + |u| - |v|} v` where `v` is the `L(M)`-successor of `u`. -/
theorem fleischerS20_lemma16 {α Q : Type} [LinearOrder α] [Fintype Q]
    (M : AngDFA α Q) (u : List α) :
    (∀ v : List α, IsLSuccessor (dfaLangProp M) u v →
      u.length ≤ v.length ∧ v.length ≤ u.length + Fintype.card Q) ∧
    (∀ w : List (PadSym α),
      (IsLSuccessor (dfaLangProp (padDFA M))
          (List.replicate (Fintype.card Q) PadSym.pad ++ u.map PadSym.sym) w ∧
        w.length = (List.replicate (Fintype.card Q) PadSym.pad ++ u.map PadSym.sym).length) ↔
      ∃ v : List α, IsLSuccessor (dfaLangProp M) u v ∧
        w = List.replicate (Fintype.card Q + u.length - v.length) PadSym.pad ++ v.map PadSym.sym) := by
  set n := Fintype.card Q
  have hlen_bound : ∀ v : List α, IsLSuccessor (dfaLangProp M) u v →
      u.length ≤ v.length ∧ v.length ≤ u.length + n := by
    intro v ⟨hvM, huv, hmin⟩
    have hle_uv : u.length ≤ v.length :=
      match huv with | Or.inl h => Nat.le_of_lt h | Or.inr h => le_of_eq h.1
    refine ⟨hle_uv, ?_⟩
    by_contra hgt
    let f : Fin (n + 1) → Q := fun t => M.runFrom M.start (v.take t.val)
    obtain ⟨a, b, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [n])
    obtain ⟨i, j, hij_lt, hij_eq⟩ : ∃ i j : Fin (n + 1), i.val < j.val ∧ f i = f j := by
      rcases Nat.lt_trichotomy a.val b.val with hlt | heq | hgt'
      · exact ⟨a, b, hlt, hfeq⟩
      · exact False.elim (hne (Fin.ext heq))
      · exact ⟨b, a, hgt', hfeq.symm⟩
    let v' := v.take i.val ++ v.drop j.val
    have hv'_len : v'.length = v.length - (j.val - i.val) := by
      simp only [v', List.length_append, List.length_take, List.length_drop,
        Nat.min_eq_left (by omega : i.val ≤ v.length)]; omega
    have hv'_M : dfaLangProp M v' := by
      rw [dfaLangProp_iff_accept_runFrom]; dsimp only [v']; rw [AngDFA.runFrom_append]
      change M.accept (M.runFrom (f i) (v.drop j.val)) = true
      rw [hij_eq]; dsimp only [f]; rw [← AngDFA.runFrom_append, List.take_append_drop]
      exact (dfaLangProp_iff_accept_runFrom M v).mp hvM
    exact (radixLe_iff_not_radixLt _ _).mp (hmin v' hv'_M (Or.inl (by omega))) (Or.inl (by omega))
  refine ⟨hlen_bound, fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨⟨hwM, huw, hmin⟩, hwlen⟩
    obtain ⟨k, v, hvM, rfl⟩ := (padDFA_lang_iff M w).mp hwM
    have hk_eq : k + v.length = n + u.length := by
      simp only [List.length_append, List.length_replicate, List.length_map] at hwlen; exact hwlen
    have hv_le : v.length ≤ n + u.length := by omega
    have hk_sub : k = n + u.length - v.length := by omega
    have huv : radixLt u v := by
      have h1 := (padded_radixLt_iff (L := n + u.length) (u := u) (v := v) (by omega) hv_le).mp
      rw [show n + u.length - u.length = n by omega, ← hk_sub] at h1
      exact h1 huw
    refine ⟨v, ⟨hvM, huv, fun v' hv'M huv' => ?_⟩, by rw [hk_sub]⟩
    by_contra hnot
    have hv'_lt_v : radixLt v' v := (radixLt_iff_not_radixLe v' v).mpr hnot
    have hv'_len : v'.length ≤ n + u.length := by rcases hv'_lt_v with h | ⟨h, _⟩ <;> omega
    let w' := List.replicate (n + u.length - v'.length) (.pad : PadSym α) ++ v'.map .sym
    have hu_lt_w' : radixLt (List.replicate n .pad ++ u.map .sym) w' := by
      have h1 := (padded_radixLt_iff (L := n + u.length) (u := u) (v := v') (by omega) hv'_len).mpr huv'
      simpa [w', show n + u.length - u.length = n by omega] using h1
    have hw'_lt_w : radixLt w' (List.replicate k .pad ++ v.map .sym) := by
      have h1 := (padded_radixLt_iff (L := n + u.length) (u := v') (v := v) hv'_len hv_le).mpr hv'_lt_v
      simpa [w', ← hk_sub] using h1
    exact (radixLe_iff_not_radixLt _ _).mp
      (hmin w' ((padDFA_lang_iff M w').mpr ⟨_, v', hv'M, rfl⟩) hu_lt_w') hw'_lt_w
  · rintro ⟨v, hv_succ, rfl⟩
    have hv_b := hlen_bound v hv_succ
    have hv_le : v.length ≤ n + u.length := by omega
    have hwlen : (List.replicate (n + u.length - v.length) (PadSym.pad : PadSym α) ++ v.map PadSym.sym).length =
        (List.replicate n (PadSym.pad : PadSym α) ++ u.map PadSym.sym).length := by simp; omega
    refine ⟨⟨(padDFA_lang_iff M _).mpr ⟨_, v, hv_succ.1, rfl⟩, ?_, ?_⟩, hwlen⟩
    · have h1 := (padded_radixLt_iff (L := n + u.length) (u := u) (v := v) (by omega) hv_le).mpr hv_succ.2.1
      simpa [show n + u.length - u.length = n by omega] using h1
    · intro w' hw'M hu_lt_w'
      obtain ⟨k', v', hv'M, rfl⟩ := (padDFA_lang_iff M w').mp hw'M
      rcases hu_lt_w' with hlen_lt | ⟨hlen_eq, hlex⟩
      · exact Or.inr (Or.inl (by rw [hwlen]; exact hlen_lt))
      · have hk'_eq : k' + v'.length = n + u.length := by
          simp only [List.length_append, List.length_replicate, List.length_map] at hlen_eq; omega
        have hv'_le : v'.length ≤ n + u.length := by omega
        have hk'_sub : k' = n + u.length - v'.length := by omega
        have huv' : radixLt u v' := by
          have h1 := (padded_radixLt_iff (L := n + u.length) (u := u) (v := v') (by omega) hv'_le).mp
          rw [show n + u.length - u.length = n by omega, ← hk'_sub] at h1
          exact h1 (Or.inr ⟨hlen_eq, hlex⟩)
        rcases hv_succ.2.2 v' hv'M huv' with rfl | hlt_vv'
        · rw [hk'_sub]; exact Or.inl rfl
        · right
          have h1 := (padded_radixLt_iff (L := n + u.length) (u := v) (v := v') hv_le hv'_le).mpr hlt_vv'
          simpa [← hk'_sub] using h1

private def stripPadOpt {α : Type} : Option (PadSym α) → Option α
  | none => none | some .pad => none | some (.sym a) => some a

private theorem stripPadOpt_some_inj {α : Type} {x y : PadSym α}
    (h : stripPadOpt (some x) = stripPadOpt (some y)) : x = y := by
  cases x <;> cases y <;> simp [stripPadOpt] at h
  · rfl
  · rw [h]

private theorem flatMap_stripPadOpt_padded {α : Type} (k : ℕ) (v : List α) :
    (List.replicate k (PadSym.pad : PadSym α) ++ v.map PadSym.sym).flatMap
      (fun x => optToList (stripPadOpt (some x))) = v := by
  rw [List.flatMap_append]
  have h1 : (List.replicate k (.pad : PadSym α)).flatMap (fun x => optToList (stripPadOpt (some x))) = [] := by
    induction k with | zero => rfl | succ _ ih => rw [List.replicate_succ, List.flatMap_cons, ih]; rfl
  have h2 : (v.map (PadSym.sym : α → PadSym α)).flatMap (fun x => optToList (stripPadOpt (some x))) = v := by
    induction v with | nil => rfl | cons _ _ ih => simpa [stripPadOpt, optToList] using ih
  rw [h1, h2, List.nil_append]

/-- **Repaired Theorem 17 (`Fleischer & Shallit 2020`, p. 11–12) — Explicit Full Unambiguous
Successor Transducer:**
Given any `n`-state DFA `M` over a finite linearly ordered alphabet `α`, constructs an
unambiguous normalized finite-state transducer `T` (via the `(n + 2)`-state padded DFA `padDFA M`,
Theorem 15, product with the `(n + 1)`-state input filter for `⋄^n Σ^*`, and injective
`⋄ ↦ ε` stripping) mapping every word `u` to its `L(M)`-successor. -/
theorem fleischerS20_theorem17_explicit {α Q : Type} [Fintype α] [LinearOrder α]
    [Fintype Q] [DecidableEq Q] (M : AngDFA α Q) :
    ∃ (k : ℕ) (T : NormFST (Fin k) α α),
      k ≤ (Fintype.card Q + 1) *
          ((Fintype.card Q + 2) + (Fintype.card Q + 2) * (Fintype.card α + 1) ^ 2 *
            (2 * lexSmallestDFABound (Fintype.card Q + 2) + 2 * (Fintype.card Q + 2) ^ 2 + 1 +
              landauF (Fintype.card Q + 2)) *
            lexSmallestDFABound (Fintype.card Q + 2) *
            (2 * (Fintype.card Q + 3) ^ 2 + 1 + landauF (Fintype.card Q + 3))) ∧
      IsUnambiguousNormFST T ∧
      ∀ u v : List α, (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp M) u v := by
  classical
  set n := Fintype.card Q
  obtain ⟨k_pad, T_pad, hk_pad, hL2L, hU_pad, hrel_pad⟩ := fleischerS20_theorem15_explicit (padDFA M)
  rw [padState_card Q, padSym_card α] at hk_pad
  let St := Fin k_pad × Fin (n + 1)
  let mkPadEdge (e : NormTrans (Fin k_pad) (PadSym α) (PadSym α)) (i : Fin n) : NormTrans St α α :=
    ⟨(e.src, ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩), none, stripPadOpt e.out,
      (e.dst, ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)⟩
  let mkSymEdge (e : NormTrans (Fin k_pad) (PadSym α) (PadSym α)) (a : α) : NormTrans St α α :=
    ⟨(e.src, Fin.last n), some a, stripPadOpt e.out, (e.dst, Fin.last n)⟩
  let T₀ : NormFST St α α :=
    { init := T_pad.init.map fun q => (q, ⟨0, Nat.succ_pos n⟩)
      accept := T_pad.accept.map fun q => (q, Fin.last n)
      trans := (T_pad.trans.flatMap fun e => match e.inp with
          | some .pad => (Finset.univ : Finset (Fin n)).toList.map (mkPadEdge e) | _ => []) ++
        (T_pad.trans.filterMap fun e => match e.inp with
          | some (.sym a) => some (mkSymEdge e a) | _ => none) }
  have hmem_trans : ∀ tr : NormTrans St α α, tr ∈ T₀.trans ↔
      (∃ (e : NormTrans (Fin k_pad) (PadSym α) (PadSym α)) (i : Fin n),
        e ∈ T_pad.trans ∧ e.inp = some .pad ∧ tr = mkPadEdge e i) ∨
      (∃ (e : NormTrans (Fin k_pad) (PadSym α) (PadSym α)) (a : α),
        e ∈ T_pad.trans ∧ e.inp = some (.sym a) ∧ tr = mkSymEdge e a) := by
    intro tr
    simp only [T₀, List.mem_append, List.mem_flatMap, List.mem_filterMap]
    constructor
    · rintro (⟨e, he, h⟩ | ⟨e, he, h⟩)
      · cases hinp : e.inp with
        | none => simp [hinp] at h
        | some s => cases s with
          | pad =>
              simp only [hinp, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and] at h
              obtain ⟨i, rfl⟩ := h; exact Or.inl ⟨e, i, he, hinp, rfl⟩
          | sym _ => simp [hinp] at h
      · cases hinp : e.inp with
        | none => simp [hinp] at h
        | some s => cases s with
          | pad => simp [hinp] at h
          | sym a => simp only [hinp, Option.some.injEq] at h; exact Or.inr ⟨e, a, he, hinp, h.symm⟩
    · rintro (⟨e, i, he, hinp, rfl⟩ | ⟨e, a, he, hinp, rfl⟩)
      · exact Or.inl ⟨e, he, by simp [hinp]⟩
      · exact Or.inr ⟨e, he, by simp [hinp]⟩
  have hlift_valid : ∀ (es : List (NormTrans St α α)) (q₀ qf : Fin k_pad) (j : Fin (n + 1)),
      validFSTEdges T₀ (q₀, j) es (qf, Fin.last n) →
      ∃ ep : List (NormTrans (Fin k_pad) (PadSym α) (PadSym α)),
        validFSTEdges T_pad q₀ ep qf ∧ ∃ hlen : ep.length = es.length,
        (∀ (t : ℕ) (ht : t < es.length),
          let tr := es[t]'ht; let e := ep[t]'(by rw [hlen]; exact ht)
          e.src = tr.src.1 ∧ e.dst = tr.dst.1 ∧ stripPadOpt e.out = tr.out ∧
          ((tr.src.2.val < n ∧ tr.dst.2.val = tr.src.2.val + 1 ∧ tr.inp = none ∧ e.inp = some .pad) ∨
           (tr.src.2 = Fin.last n ∧ tr.dst.2 = Fin.last n ∧
             ∃ a : α, tr.inp = some a ∧ e.inp = some (.sym a)))) ∧
        ep.flatMap (fun e => optToList e.inp) =
          List.replicate (n - j.val) .pad ++ (es.flatMap fun e => optToList e.inp).map .sym ∧
        (ep.flatMap fun e => optToList e.out).flatMap (fun s => optToList (stripPadOpt (some s))) =
          es.flatMap (fun e => optToList e.out) := by
    intro es; induction es with
    | nil =>
        intro q₀ qf j hval
        have hp := Prod.mk.inj hval
        exact ⟨[], hp.1, rfl, fun _ ht => by simp at ht, by simp [congrArg Fin.val hp.2], rfl⟩
    | cons tr es ih =>
        intro q₀ qf j ⟨htr, hsrc, hrest⟩
        rcases (hmem_trans tr).mp htr with ⟨e, i, het, hinp, rfl⟩ | ⟨e, a, het, hinp, rfl⟩
        · have hq0 : e.src = q₀ := congrArg Prod.fst hsrc
          have hj_eq : i.val = j.val := congrArg (fun p : St => p.2.val) hsrc
          obtain ⟨ep, hval_ep, hlen_ep, hmatch_ep, hin_ep, hout_ep⟩ := ih e.dst qf ⟨i.val + 1, _⟩ hrest
          obtain ⟨_, b, hb⟩ := hL2L e het
          refine ⟨e :: ep, ⟨het, hq0, hval_ep⟩, by simp [hlen_ep],
            fun t ht => (by cases t with
              | zero => exact ⟨rfl, rfl, rfl, Or.inl ⟨i.isLt, rfl, rfl, hinp⟩⟩
              | succ t => exact hmatch_ep t (by simpa using ht)), ?_, ?_⟩
          · rw [List.flatMap_cons, List.flatMap_cons, hinp, hin_ep, ← hj_eq]
            rw [show n - i.val = (n - (i.val + 1)) + 1 by omega, List.replicate_succ]; rfl
          · rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, hout_ep]; congr 1
            dsimp only [mkPadEdge]; rw [hb]; exact List.append_nil _
        · have hq0 : e.src = q₀ := congrArg Prod.fst hsrc
          have hj_eq : j.val = n := (congrArg (fun p : St => p.2.val) hsrc).symm
          obtain ⟨ep, hval_ep, hlen_ep, hmatch_ep, hin_ep, hout_ep⟩ := ih e.dst qf (Fin.last n) hrest
          obtain ⟨_, b, hb⟩ := hL2L e het
          refine ⟨e :: ep, ⟨het, hq0, hval_ep⟩, by simp [hlen_ep],
            fun t ht => (by cases t with
              | zero => exact ⟨rfl, rfl, rfl, Or.inr ⟨rfl, rfl, a, rfl, hinp⟩⟩
              | succ t => exact hmatch_ep t (by simpa using ht)), ?_, ?_⟩
          · rw [List.flatMap_cons, List.flatMap_cons, hinp, hin_ep, hj_eq, Fin.val_last,
              Nat.sub_self, List.replicate_zero]; rfl
          · rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, hout_ep]; congr 1
            dsimp only [mkSymEdge]; rw [hb]; exact List.append_nil _
  have hproj_valid : ∀ (ep : List (NormTrans (Fin k_pad) (PadSym α) (PadSym α)))
      (q₀ qf : Fin k_pad) (j : Fin (n + 1)) (u : List α),
      validFSTEdges T_pad q₀ ep qf →
      ep.flatMap (fun e => optToList e.inp) = List.replicate (n - j.val) .pad ++ u.map .sym →
      ∃ es : List (NormTrans St α α),
        validFSTEdges T₀ (q₀, j) es (qf, Fin.last n) ∧
        es.flatMap (fun e => optToList e.inp) = u ∧
        es.flatMap (fun e => optToList e.out) =
          (ep.flatMap fun e => optToList e.out).flatMap (fun s => optToList (stripPadOpt (some s))) := by
    intro ep; induction ep with
    | nil =>
        intro q₀ qf j u hval hin; cases hval
        have hlen := congrArg List.length hin
        simp only [List.flatMap_nil, List.length_nil, List.length_append,
          List.length_replicate, List.length_map] at hlen
        have hj : j = Fin.last n := Fin.ext (by simp; omega)
        have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hj hu; exact ⟨[], rfl, rfl, rfl⟩
    | cons e ep ih =>
        intro q₀ qf j u ⟨het, hsrc, hrest⟩ hin
        obtain ⟨⟨s_in, hs_in⟩, ⟨s_out, hs_out⟩⟩ := hL2L e het
        rw [List.flatMap_cons, hs_in] at hin
        change s_in :: ep.flatMap (fun e => optToList e.inp) = _ at hin
        by_cases hjlt : j.val < n
        · rw [show n - j.val = (n - (j.val + 1)) + 1 by omega, List.replicate_succ, List.cons_append,
            List.cons.injEq] at hin
          rcases hin with ⟨rfl, hin_tail⟩
          obtain ⟨es, hval_es, hin_es, hout_es⟩ := ih e.dst qf ⟨j.val + 1, Nat.succ_lt_succ hjlt⟩ u hrest hin_tail
          exact ⟨mkPadEdge e ⟨j.val, hjlt⟩ :: es,
            ⟨(hmem_trans _).mpr (Or.inl ⟨e, ⟨j.val, hjlt⟩, het, hs_in, rfl⟩), Prod.ext hsrc (Fin.ext rfl), hval_es⟩,
            by rw [List.flatMap_cons, hin_es]; rfl,
            by rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, hout_es]; congr 1
               dsimp only [mkPadEdge]; rw [hs_out]; exact (List.append_nil _).symm⟩
        · have hj_eq : j = Fin.last n := Fin.ext (by simp; omega); subst hj_eq
          simp only [Fin.val_last, Nat.sub_self, List.replicate_zero, List.nil_append] at hin
          cases u with
          | nil => simp at hin
          | cons a u =>
              simp only [List.map_cons, List.cons.injEq] at hin; rcases hin with ⟨rfl, hin_tail⟩
              obtain ⟨es, hval_es, hin_es, hout_es⟩ := ih e.dst qf (Fin.last n) u hrest
                (by rw [Fin.val_last, Nat.sub_self, List.replicate_zero, List.nil_append]; exact hin_tail)
              exact ⟨mkSymEdge e a :: es,
                ⟨(hmem_trans _).mpr (Or.inr ⟨e, a, het, hs_in, rfl⟩), Prod.ext hsrc rfl, hval_es⟩,
                by rw [List.flatMap_cons, hin_es]; rfl,
                by rw [List.flatMap_cons, List.flatMap_cons, List.flatMap_append, hout_es]; congr 1
                   dsimp only [mkSymEdge]; rw [hs_out]; exact (List.append_nil _).symm⟩
  have hrel₀ : ∀ u v : List α, (u, v) ∈ T₀.rel ↔ IsLSuccessor (dfaLangProp M) u v := by
    intro u v; rw [normFST_rel_iff_exists_run]
    constructor
    · rintro ⟨⟨⟨q₀, j₀⟩, es⟩, ⟨hinit, ⟨qf, jf⟩, hacc, hval⟩, hin, hout⟩
      simp only [T₀, List.mem_map] at hinit hacc
      obtain ⟨q₀', hq₀', h1⟩ := hinit; obtain ⟨qf', hqf', h2⟩ := hacc
      rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩
      obtain ⟨ep, hval_ep, _, _, hin_ep, hout_ep⟩ := hlift_valid es q₀' qf' ⟨0, Nat.succ_pos n⟩ hval
      let v_pad := ep.flatMap fun e => optToList e.out
      have hpad_in : ep.flatMap (fun e => optToList e.inp) = List.replicate n PadSym.pad ++ u.map PadSym.sym := by
        rw [hin_ep]; exact congrArg (fun x => List.replicate n PadSym.pad ++ x.map PadSym.sym) hin
      have hpad_succ : IsLSuccessor (dfaLangProp (padDFA M))
          (List.replicate n PadSym.pad ++ u.map PadSym.sym) v_pad ∧
          v_pad.length = (List.replicate n PadSym.pad ++ u.map PadSym.sym).length :=
        (hrel_pad _ _).mp ((normFST_rel_iff_exists_run T_pad _ _).mpr
          ⟨⟨q₀', ep⟩, ⟨hq₀', qf', hqf', hval_ep⟩, hpad_in, rfl⟩)
      obtain ⟨v', hv'_succ, hv_pad_eq⟩ := ((fleischerS20_lemma16 M u).2 v_pad).mp hpad_succ
      have hv_eq : v' = v := by
        calc v' = v_pad.flatMap (fun s => optToList (stripPadOpt (some s))) := by
              rw [hv_pad_eq, flatMap_stripPadOpt_padded]
          _ = es.flatMap (fun e => optToList e.out) := hout_ep
          _ = v := hout
      rwa [← hv_eq]
    · intro hv_succ
      let v_pad := List.replicate (n + u.length - v.length) (.pad : PadSym α) ++ v.map .sym
      have hpad_succ := ((fleischerS20_lemma16 M u).2 v_pad).mpr ⟨v, hv_succ, rfl⟩
      obtain ⟨⟨q₀, ep⟩, ⟨hq₀, qf, hqf, hval_ep⟩, hin_ep, hout_ep⟩ :=
        (normFST_rel_iff_exists_run T_pad _ _).mp ((hrel_pad _ _).mpr hpad_succ)
      obtain ⟨es, hval_es, hin_es, hout_es⟩ :=
        hproj_valid ep q₀ qf ⟨0, Nat.succ_pos n⟩ u hval_ep (by simpa [NormFSTRun.inputWord] using hin_ep)
      refine ⟨⟨(q₀, ⟨0, Nat.succ_pos n⟩), es⟩,
        ⟨List.mem_map.mpr ⟨q₀, hq₀, rfl⟩, (qf, Fin.last n), List.mem_map.mpr ⟨qf, hqf, rfl⟩, hval_es⟩, hin_es, ?_⟩
      change es.flatMap (fun e => optToList e.out) = v
      rw [hout_es, show ep.flatMap (fun e => optToList e.out) = v_pad from hout_ep, flatMap_stripPadOpt_padded]
  have hU₀ : IsUnambiguousNormFST T₀ := by
    intro r₁ r₂ hr₁ hr₂ hin
    rcases r₁ with ⟨⟨q₁, j₁⟩, es₁⟩; rcases r₂ with ⟨⟨q₂, j₂⟩, es₂⟩
    rcases hr₁ with ⟨hinit₁, ⟨qf₁, jf₁⟩, hacc₁, hval₁⟩; rcases hr₂ with ⟨hinit₂, ⟨qf₂, jf₂⟩, hacc₂, hval₂⟩
    simp only [T₀, List.mem_map] at hinit₁ hacc₁ hinit₂ hacc₂
    obtain ⟨q₁', hq₁', h1⟩ := hinit₁; obtain ⟨qf₁', hqf₁', h1f⟩ := hacc₁
    obtain ⟨q₂', hq₂', h2⟩ := hinit₂; obtain ⟨qf₂', hqf₂', h2f⟩ := hacc₂
    rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h1f with ⟨rfl, rfl⟩
    rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rcases Prod.mk.inj h2f with ⟨rfl, rfl⟩
    obtain ⟨ep₁, hval_ep₁, hlen₁, hmatch₁, hin_ep₁, _⟩ := hlift_valid es₁ q₁' qf₁' ⟨0, Nat.succ_pos n⟩ hval₁
    obtain ⟨ep₂, hval_ep₂, hlen₂, hmatch₂, hin_ep₂, _⟩ := hlift_valid es₂ q₂' qf₂' ⟨0, Nat.succ_pos n⟩ hval₂
    have hpad_eq := hU_pad ⟨q₁', ep₁⟩ ⟨q₂', ep₂⟩ ⟨hq₁', qf₁', hqf₁', hval_ep₁⟩ ⟨hq₂', qf₂', hqf₂', hval_ep₂⟩
      (by
        change ep₁.flatMap (fun e => optToList e.inp) = ep₂.flatMap (fun e => optToList e.inp)
        rw [hin_ep₁, hin_ep₂]
        have hin' : es₁.flatMap (fun e => optToList e.inp) = es₂.flatMap (fun e => optToList e.inp) := hin
        rw [hin'])
    have hq_eq : q₁' = q₂' := congrArg NormFSTRun.startState hpad_eq
    have hep_eq : ep₁ = ep₂ := congrArg NormFSTRun.edges hpad_eq
    subst hq_eq hep_eq
    have hcoord : ∀ (es : List (NormTrans St α α)) (q0 qf : Fin k_pad) (j0 : Fin (n + 1)),
        validFSTEdges T₀ (q0, j0) es (qf, Fin.last n) →
        ∀ (t : ℕ) (ht : t < es.length), (es[t]'ht).src.2.val = min (j0.val + t) n := by
      intro es; induction es with
      | nil => intro _ _ _ _ _ ht; simp at ht
      | cons tr es ih =>
          intro q0 qf j0 ⟨htr, hsrc, hrest⟩ t ht
          cases t with
          | zero =>
              have hj : tr.src.2 = j0 := congrArg Prod.snd hsrc
              simp [hj, Nat.min_eq_left (Nat.le_of_lt_succ j0.isLt)]
          | succ t =>
              simp only [List.getElem_cons_succ]; rw [ih tr.dst.1 qf tr.dst.2 hrest t (by simpa using ht)]
              rcases (hmem_trans tr).mp htr with ⟨_, i, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
              · have hj : i.val = j0.val := congrArg (fun p : St => p.2.val) hsrc
                dsimp [mkPadEdge]; omega
              · have hj : n = j0.val := congrArg (fun p : St => p.2.val) hsrc
                dsimp [mkSymEdge]; omega
    have hes_eq : es₁ = es₂ := by
      apply List.ext_getElem (hlen₁.symm.trans hlen₂)
      intro t ht1 ht2
      have hm1 := hmatch₁ t ht1; have hm2 := hmatch₂ t ht2
      have hs1 : (es₁[t]'ht1).src.2 = (es₂[t]'ht2).src.2 := Fin.ext (by
        rw [hcoord es₁ q₁' qf₁' ⟨0, _⟩ hval₁ t ht1, hcoord es₂ q₁' qf₂' ⟨0, _⟩ hval₂ t ht2])
      have hsrc_eq : (es₁[t]'ht1).src = (es₂[t]'ht2).src := Prod.ext (hm1.1.symm.trans hm2.1) hs1
      have hout_eq : (es₁[t]'ht1).out = (es₂[t]'ht2).out := hm1.2.2.1.symm.trans hm2.2.2.1
      rcases hm1.2.2.2 with ⟨_, hdst1, hinp1, he1⟩ | ⟨_, hdst1, a1, hinp1, he1⟩ <;>
        rcases hm2.2.2.2 with ⟨_, hdst2, hinp2, he2⟩ | ⟨_, hdst2, a2, hinp2, he2⟩
      · have hdst_eq : (es₁[t]'ht1).dst = (es₂[t]'ht2).dst :=
          Prod.ext (hm1.2.1.symm.trans hm2.2.1) (Fin.ext (by rw [hdst1, hdst2, hs1]))
        have hinp_eq : (es₁[t]'ht1).inp = (es₂[t]'ht2).inp := hinp1.trans hinp2.symm
        cases h1 : es₁[t]'ht1; cases h2 : es₂[t]'ht2
        rw [h1] at hsrc_eq hdst_eq hinp_eq hout_eq; rw [h2] at hsrc_eq hdst_eq hinp_eq hout_eq; simp_all
      · rw [he1] at he2; cases he2
      · rw [he1] at he2; cases he2
      · have ha_eq : a1 = a2 := by
          have := he1.symm.trans he2; simp only [Option.some.injEq, PadSym.sym.injEq] at this; exact this
        have hdst_eq : (es₁[t]'ht1).dst = (es₂[t]'ht2).dst :=
          Prod.ext (hm1.2.1.symm.trans hm2.2.1) (hdst1.trans hdst2.symm)
        have hinp_eq : (es₁[t]'ht1).inp = (es₂[t]'ht2).inp := by rw [hinp1, hinp2, ha_eq]
        cases h1 : es₁[t]'ht1; cases h2 : es₂[t]'ht2
        rw [h1] at hsrc_eq hdst_eq hinp_eq hout_eq; rw [h2] at hsrc_eq hdst_eq hinp_eq hout_eq; simp_all
    rw [hes_eq]
  let e : St ≃ Fin (Fintype.card St) := Fintype.equivFin St
  refine ⟨Fintype.card St, reindexNormFST e T₀, ?_, reindexNormFST_unambiguous e T₀ hU₀,
    fun u v => (reindexNormFST_rel e T₀ u v).trans (hrel₀ u v)⟩
  rw [show Fintype.card St = (n + 1) * k_pad by simp [St, Fintype.card_prod, mul_comm]]
  exact Nat.mul_le_mul_left (n + 1) hk_pad

/-- **Repaired Theorem 17 (Subexponential Form):**
For every fixed finite linearly ordered alphabet `α` and exponent `c : ℕ`, every sufficiently
large `n`-state DFA over `α` admits an unambiguous successor transducer on `k` states with
`k^c ≤ 2^n`. -/
theorem fleischerS20_theorem17_subexponential (α : Type) [Fintype α] [LinearOrder α] (c : ℕ) :
    ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (M : AngDFA α Q),
      N ≤ Fintype.card Q →
      ∃ (k : ℕ) (T : NormFST (Fin k) α α),
        k ^ c ≤ 2 ^ Fintype.card Q ∧
        IsUnambiguousNormFST T ∧
        ∀ u v : List α, (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp M) u v := by
  let C_const := 2 * (1 + 4096 * ((Fintype.card α + 1) ^ 2 + 1)) * 2 ^ 15
  obtain ⟨N₀, hN₀⟩ := subexp_poly_mul_landauF C_const 16 3 3 c
  refine ⟨max 3 N₀, fun Q _ _ M hn => ?_⟩
  obtain ⟨k, T, hk, hU, hrel⟩ := fleischerS20_theorem17_explicit M
  set n := Fintype.card Q
  have hinner := thm15_bound_le_poly (m := n + 2) (A := Fintype.card α + 1) (by omega)
  have hk_le : k ≤ C_const * n ^ 16 * landauF (n + 3) ^ 3 := by
    have hm15 : (n + 2) ^ 15 ≤ 2 ^ 15 * n ^ 15 := by
      calc (n + 2) ^ 15 ≤ (2 * n) ^ 15 := Nat.pow_le_pow_left (by omega) 15
        _ = 2 ^ 15 * n ^ 15 := Nat.mul_pow 2 n 15
    have h1 := hk.trans (Nat.mul_le_mul_left (n + 1) hinner)
    calc k ≤ (2 * n) * ((1 + 4096 * ((Fintype.card α + 1) ^ 2 + 1)) * (2 ^ 15 * n ^ 15) *
            landauF (n + 3) ^ 3) :=
          h1.trans (Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm15)))
      _ = C_const * n ^ 16 * landauF (n + 3) ^ 3 := by dsimp only [C_const]; ring
  exact ⟨k, T, (Nat.pow_le_pow_left hk_le c).trans (hN₀ n (by omega)), hU, hrel⟩

/-! ## Section 6: Repaired Primorial Transducer Lower Bound (`Theorem 18` & `Corollary 19`) -/

/-- Alphabet `Σ_k = { #, d_0, ..., d_{k-1} }` for Theorem 18, ordered by
`hash < digit 0 < digit 1 < ... < digit (k - 1)`. -/
inductive SuccSym (k : ℕ) where
  -- Separator symbol `#`.
  | hash : SuccSym k
  -- Indexed leading digit `d_i` (`0 ≤ i < k`).
  | digit : Fin k → SuccSym k
  deriving DecidableEq

/-- Equivalence between `SuccSym k` and `Option (Fin k)`. -/
def succSymEquiv (k : ℕ) : SuccSym k ≃ Option (Fin k) where
  toFun | .hash => none | .digit i => some i
  invFun | none => .hash | some i => .digit i
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance instFintypeSuccSym (k : ℕ) : Fintype (SuccSym k) :=
  Fintype.ofEquiv _ (succSymEquiv k).symm

/-- Linear order on `SuccSym k` with `hash < digit 0 < ... < digit (k - 1)`. -/
instance instLinearOrderSuccSym (k : ℕ) : LinearOrder (SuccSym k) where
  le x y := match x, y with | .hash, _ => True | .digit _, .hash => False | .digit i, .digit j => i.val ≤ j.val
  lt x y := match x, y with | .hash, .digit _ => True | .digit i, .digit j => i.val < j.val | _, _ => False
  le_refl x := by cases x <;> simp
  le_trans x y z := by cases x <;> cases y <;> cases z <;> simp; omega
  lt_iff_le_not_ge x y := by cases x <;> cases y <;> simp; omega
  le_antisymm x y := by cases x <;> cases y <;> simp; intro h1 h2; exact Fin.ext (by omega)
  le_total x y := by cases x <;> cases y <;> simp; omega
  toDecidableLE x y := match x, y with
    | .hash, _ => isTrue trivial | .digit _, .hash => isFalse id
    | .digit i, .digit j => inferInstanceAs (Decidable (i.val ≤ j.val))

/-- Witness language `L_k = { d_i #^m | i < k ∧ p_i ∣ m }` of Theorem 18. -/
def thm18Lang (k : ℕ) (w : List (SuccSym k)) : Prop :=
  ∃ (i : Fin k) (m : ℕ), nthPrime i.val ∣ m ∧ w = .digit i :: List.replicate m .hash

/-- Exact `(2 + ∑_{i < k} p_i)`-state space of the Theorem 18 DFA. -/
inductive Thm18State (k : ℕ) where
  -- Initial state before reading the leading digit `d_i`.
  | init : Thm18State k
  -- Dead error state.
  | err : Thm18State k
  -- Modular counter `(i, r)` tracking `#`-count modulo `nthPrime i.val`.
  | mod : (i : Fin k) → Fin (nthPrime i.val) → Thm18State k

noncomputable instance instDecidableEqThm18State (k : ℕ) : DecidableEq (Thm18State k) :=
  Classical.decEq _

/-- Equivalence between `Thm18State k` and `Unit ⊕ Unit ⊕ (i : Fin k) × Fin (nthPrime i.val)`. -/
def thm18StateEquiv (k : ℕ) :
    Thm18State k ≃ Unit ⊕ Unit ⊕ (i : Fin k) × Fin (nthPrime i.val) where
  toFun
    | .init => Sum.inl ()
    | .err => Sum.inr (Sum.inl ())
    | .mod i r => Sum.inr (Sum.inr ⟨i, r⟩)
  invFun
    | Sum.inl () => .init
    | Sum.inr (Sum.inl ()) => .err
    | Sum.inr (Sum.inr ⟨i, r⟩) => .mod i r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨⟩ | ⟨⟩ | ⟨i, r⟩ <;> rfl

noncomputable instance instFintypeThm18State (k : ℕ) : Fintype (Thm18State k) :=
  Fintype.ofEquiv _ (thm18StateEquiv k).symm

/-- Exact state count of `Thm18State k` is `2 + ∑ i : Fin k, nthPrime i.val`. -/
theorem thm18State_card (k : ℕ) :
    Fintype.card (Thm18State k) = 2 + ∑ i : Fin k, nthPrime i.val := by
  rw [Fintype.card_congr (thm18StateEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_unit, Fintype.card_sigma, Fintype.card_fin]; omega

/-- The `(2 + ∑_{i < k} p_i)`-state DFA recognizing `thm18Lang k`. -/
noncomputable def thm18DFA (k : ℕ) : AngDFA (SuccSym k) (Thm18State k) where
  start := .init
  step s a := match s, a with
    | .init, .digit i => .mod i ⟨0, (nthPrime_prime i.val).pos⟩
    | .init, .hash => .err
    | .mod i r, .hash => .mod i ⟨(r.val + 1) % nthPrime i.val, Nat.mod_lt _ (nthPrime_prime i.val).pos⟩
    | .mod _ _, .digit _ => .err
    | .err, _ => .err
  accept s := match s with | .mod _ r => decide (r.val = 0) | _ => false

private theorem thm18DFA_runFrom_err (k : ℕ) (w : List (SuccSym k)) :
    (thm18DFA k).runFrom .err w = .err := by
  induction w with | nil => rfl | cons _ _ ih => exact ih

private theorem thm18DFA_runFrom_mod_accept (k : ℕ) (i : Fin k) (r : Fin (nthPrime i.val))
    (w : List (SuccSym k)) :
    (thm18DFA k).accept ((thm18DFA k).runFrom (.mod i r) w) = true ↔
      ∃ m : ℕ, (r.val + m) % nthPrime i.val = 0 ∧ w = List.replicate m .hash := by
  induction w generalizing r with
  | nil =>
      constructor
      · intro h; simp only [AngDFA.runFrom_nil, thm18DFA, decide_eq_true_eq] at h
        exact ⟨0, by simp [h], rfl⟩
      · rintro ⟨m, hmod, hnil⟩
        have hm0 : m = 0 := by have := congrArg List.length hnil; simp at this; omega
        subst hm0
        simp only [Nat.add_zero, Nat.mod_eq_of_lt r.isLt] at hmod
        simp [thm18DFA, hmod]
  | cons a w ih =>
      cases a with
      | hash =>
          have hstep : (thm18DFA k).runFrom (.mod i r) (.hash :: w) =
              (thm18DFA k).runFrom (.mod i ⟨(r.val + 1) % nthPrime i.val,
                Nat.mod_lt _ (nthPrime_prime i.val).pos⟩) w := rfl
          rw [hstep, ih ⟨(r.val + 1) % nthPrime i.val, Nat.mod_lt _ (nthPrime_prime i.val).pos⟩]
          constructor
          · rintro ⟨m, hmod, rfl⟩
            refine ⟨m + 1, ?_, by rw [List.replicate_succ]⟩
            simpa [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m] using hmod
          · rintro ⟨m, hmod, heq⟩
            cases m with
            | zero => simp at heq
            | succ m =>
                rw [List.replicate_succ, List.cons.injEq] at heq
                refine ⟨m, ?_, heq.2⟩
                simpa [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 m] using hmod
      | digit j =>
          have hstep : (thm18DFA k).runFrom (.mod i r) (.digit j :: w) = .err := thm18DFA_runFrom_err k w
          rw [hstep]
          exact ⟨fun h => (by cases h), fun ⟨m, _, heq⟩ => by cases m <;> simp [List.replicate_succ] at heq⟩

/-- `thm18DFA k` recognizes `thm18Lang k` exactly. -/
theorem thm18DFA_lang_iff (k : ℕ) (w : List (SuccSym k)) :
    dfaLangProp (thm18DFA k) w ↔ thm18Lang k w := by
  rw [dfaLangProp_iff_accept_runFrom]
  cases w with
  | nil =>
      simp only [AngDFA.runFrom_nil, thm18DFA, Bool.false_eq_true, false_iff, thm18Lang]
      rintro ⟨_, _, _, h⟩; cases h
  | cons a w =>
      cases a with
      | hash =>
          have hstep : (thm18DFA k).runFrom (thm18DFA k).start (.hash :: w) = .err := thm18DFA_runFrom_err k w
          rw [hstep]
          exact ⟨fun h => (by cases h), fun ⟨_, _, _, h⟩ => by cases h⟩
      | digit i =>
          have hstep : (thm18DFA k).runFrom (thm18DFA k).start (.digit i :: w) =
              (thm18DFA k).runFrom (.mod i ⟨0, (nthPrime_prime i.val).pos⟩) w := rfl
          rw [hstep, thm18DFA_runFrom_mod_accept]
          constructor
          · rintro ⟨m, hmod, rfl⟩
            exact ⟨i, m, Nat.dvd_of_mod_eq_zero (by simpa using hmod), rfl⟩
          · rintro ⟨j, m, hdvd, heq⟩
            simp only [List.cons.injEq, SuccSym.digit.injEq] at heq
            rcases heq with ⟨rfl, rfl⟩
            exact ⟨m, by simpa using Nat.mod_eq_zero_of_dvd hdvd, rfl⟩

-- Helper: splitting a list at the unique element producing the head of `flatMap`.
private theorem list_flatMap_cons_split {γ δ : Type} (f : γ → Option δ) (es : List γ)
    {x : δ} {xs : List δ} (h : es.flatMap (fun e => optToList (f e)) = x :: xs) :
    ∃ (pre post : List γ) (e₀ : γ),
      es = pre ++ e₀ :: post ∧
      pre.flatMap (fun e => optToList (f e)) = [] ∧
      f e₀ = some x ∧
      post.flatMap (fun e => optToList (f e)) = xs := by
  induction es with
  | nil => simp at h
  | cons e es ih =>
      rw [List.flatMap_cons] at h
      cases hf : f e with
      | none =>
          rw [hf] at h
          have h' : es.flatMap (fun e => optToList (f e)) = x :: xs := h
          obtain ⟨pre, post, e₀, rfl, hpre, he₀, hpost⟩ := ih h'
          refine ⟨e :: pre, post, e₀, rfl, ?_, he₀, hpost⟩
          rw [List.flatMap_cons, hf, hpre]; rfl
      | some y =>
          rw [hf] at h
          have hy : y :: es.flatMap (fun e => optToList (f e)) = x :: xs := h
          rcases List.cons.inj hy with ⟨rfl, htail⟩
          exact ⟨[], es, e, rfl, rfl, hf, htail⟩

-- Helper: `es.flatMap (optToList ∘ f) = List.replicate m a` characterizes letter filter counts.
private theorem flatMap_opt_eq_replicate_iff {γ δ : Type} [DecidableEq δ] (f : γ → Option δ)
    (a : δ) (es : List γ) (m : ℕ) :
    es.flatMap (fun e => optToList (f e)) = List.replicate m a ↔
      (∀ e ∈ es, f e = none ∨ f e = some a) ∧ (es.filter fun e => decide (f e = some a)).length = m := by
  induction es generalizing m with
  | nil =>
      constructor
      · intro h; refine ⟨fun _ hm => by simp at hm, ?_⟩
        have hm0 : m = 0 := by have := congrArg List.length h; simp at this; omega
        simp [hm0]
      · rintro ⟨_, hm⟩; simp at hm; subst hm; rfl
  | cons e es ih =>
      rw [List.flatMap_cons]
      cases hf : f e with
      | none =>
          have hflt : ((e :: es).filter fun e => decide (f e = some a)) =
              es.filter fun e => decide (f e = some a) := by simp [hf]
          change es.flatMap (fun e => optToList (f e)) = List.replicate m a ↔ _
          rw [hflt, ih m]
          exact ⟨fun ⟨ha, hc⟩ => ⟨fun e' he' =>
              match List.mem_cons.mp he' with | Or.inl h => h ▸ Or.inl hf | Or.inr h => ha e' h, hc⟩,
            fun ⟨ha, hc⟩ => ⟨fun e' he' => ha e' (List.mem_cons_of_mem e he'), hc⟩⟩
      | some b =>
          change b :: es.flatMap (fun e => optToList (f e)) = List.replicate m a ↔ _
          constructor
          · intro h
            cases m with
            | zero => simp at h
            | succ m =>
                rw [List.replicate_succ, List.cons.injEq] at h
                rcases h with ⟨rfl, htail⟩
                obtain ⟨ha, hc⟩ := (ih m).mp htail
                refine ⟨fun e' he' =>
                  match List.mem_cons.mp he' with | Or.inl h => h ▸ Or.inr hf | Or.inr h => ha e' h, ?_⟩
                simp [hf, hc]
          · rintro ⟨ha, hc⟩
            have hb : b = a := by
              rcases ha e (List.mem_cons_self ..) with hbad | hok
              · rw [hf] at hbad; cases hbad
              · rw [hf] at hok; exact Option.some.inj hok
            subst hb
            simp only [List.filter_cons, hf, decide_true, ↓reduceIte, List.length_cons] at hc
            cases m with
            | zero => omega
            | succ m =>
                rw [List.replicate_succ, List.cons.injEq]
                exact ⟨rfl, (ih m).mpr ⟨fun e' he' => ha e' (List.mem_cons_of_mem e he'), by omega⟩⟩

-- Helper: decompose any edge list `S` into `countHashIn S` nonempty chunks each containing
-- exactly one edge with `p e = true`, plus a trailing chunk with zero such edges.
private theorem decompose_by_pred {γ : Type} (p : γ → Bool) (S : List γ) :
    ∃ (chunks : List (List γ)) (tail : List γ),
      chunks.length = (S.filter p).length ∧
      S = chunks.flatten ++ tail ∧
      (∀ c ∈ chunks, (c.filter p).length = 1) ∧
      (tail.filter p).length = 0 := by
  induction S with
  | nil => exact ⟨[], [], rfl, rfl, fun _ h => by simp at h, rfl⟩
  | cons e S ih =>
      obtain ⟨chunks, tail, hlen, hflat, h1, h0⟩ := ih
      cases hp : p e
      · cases chunks with
        | nil =>
            exact ⟨[], e :: tail, by simpa [hp] using hlen, by simpa using hflat,
              fun _ h => by simp at h, by simpa [hp] using h0⟩
        | cons c chunks =>
            refine ⟨(e :: c) :: chunks, tail, by simpa [hp] using hlen, by simpa using hflat, ?_, h0⟩
            intro c' hc'
            rcases List.mem_cons.mp hc' with rfl | hmem
            · simpa [hp] using h1 c (List.mem_cons_self ..)
            · exact h1 c' (List.mem_cons_of_mem c hmem)
      · refine ⟨[e] :: chunks, tail, by simpa [hp] using hlen, by simpa using hflat, ?_, h0⟩
        intro c' hc'
        rcases List.mem_cons.mp hc' with rfl | hmem
        · simp [hp]
        · exact h1 c' hmem

-- Helper: repeat a closed edge sequence `m` times.
private def repeatEdges {Q α β : Type} (C : List (NormTrans Q α β)) : ℕ → List (NormTrans Q α β)
  | 0 => []
  | m + 1 => C ++ repeatEdges C m

private theorem validFSTEdges_repeat {Q α β : Type} (T : NormFST Q α β) (q : Q)
    (C : List (NormTrans Q α β)) (hC : validFSTEdges T q C q) (m : ℕ) :
    validFSTEdges T q (repeatEdges C m) q := by
  induction m with
  | zero => rfl
  | succ m ih => rw [repeatEdges, validFSTEdges_append]; exact ⟨q, hC, ih⟩

private theorem flatMap_repeatEdges_replicate {Q α β δ : Type} (f : NormTrans Q α β → List δ)
    (C : List (NormTrans Q α β)) (r : ℕ) (a : δ) (hC : C.flatMap f = List.replicate r a) (m : ℕ) :
    (repeatEdges C m).flatMap f = List.replicate (m * r) a := by
  induction m with
  | zero => simp [repeatEdges]
  | succ m ih =>
      rw [repeatEdges, List.flatMap_append, hC, ih, ← List.replicate_add]
      congr 1; ring

-- Helper: decompose `validFSTEdges` across `chunks.flatten` into boundary states `st : Fin (chunks.length + 1) → Q`.
private theorem validFSTEdges_flatten_states {Q α β : Type} (T : NormFST Q α β)
    (chunks : List (List (NormTrans Q α β))) (q₀ q₁ : Q)
    (hval : validFSTEdges T q₀ chunks.flatten q₁) :
    ∃ st : Fin (chunks.length + 1) → Q,
      st 0 = q₀ ∧ st (Fin.last chunks.length) = q₁ ∧
      ∀ (a b : ℕ) (hab : a ≤ b) (hb : b ≤ chunks.length),
        validFSTEdges T (st ⟨a, by omega⟩) ((chunks.drop a).take (b - a)).flatten (st ⟨b, by omega⟩) := by
  have hstep : ∀ (cs : List (List (NormTrans Q α β))) (qa qb : Q),
      validFSTEdges T qa cs.flatten qb →
      ∃ st : Fin (cs.length + 1) → Q, st 0 = qa ∧ st (Fin.last cs.length) = qb ∧
        ∀ i : Fin cs.length, validFSTEdges T (st i.castSucc) cs[i] (st i.succ) := by
    intro cs; induction cs with
    | nil =>
        intro qa qb h; cases h; exact ⟨fun _ => qa, rfl, rfl, fun i => Fin.elim0 i⟩
    | cons c cs ih =>
        intro qa qb h
        rw [List.flatten_cons, validFSTEdges_append] at h
        obtain ⟨qm, hc, hrest⟩ := h
        obtain ⟨st, h0, hl, hst⟩ := ih qm qb hrest
        refine ⟨Fin.cons qa st, by simp, by simpa using hl, fun i => ?_⟩
        refine Fin.cases (by simpa [h0] using hc) (fun j => by simpa using hst j) i
  obtain ⟨st, h0, hl, hst⟩ := hstep chunks q₀ q₁ hval
  refine ⟨st, h0, hl, fun a b hab hb => ?_⟩
  have haux : ∀ d : ℕ, (hd : a + d ≤ chunks.length) →
      validFSTEdges T (st ⟨a, by omega⟩) ((chunks.drop a).take d).flatten (st ⟨a + d, by omega⟩) := by
    intro d; induction d with
    | zero => intro _; simp [validFSTEdges]
    | succ d ih =>
        intro hd
        have hlt : a + d < chunks.length := by omega
        have htk : (chunks.drop a).take (d + 1) = (chunks.drop a).take d ++ [chunks[a + d]'hlt] := by
          have h1 := List.take_succ_eq_append_getElem (l := chunks.drop a) (i := d) (by simp; omega)
          simpa [List.getElem_drop] using h1
        rw [htk, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil,
          validFSTEdges_append]
        exact ⟨st ⟨a + d, by omega⟩, ih (by omega), hst ⟨a + d, hlt⟩⟩
  have hb_eq : a + (b - a) = b := by omega
  simpa [hb_eq] using haux (b - a) (by omega)

-- Helper: `((chunks.filter_len))` sum over `flatten` equals sum of filter lengths.
private theorem filter_flatten_length_eq_one {γ : Type} (p : γ → Bool) (cs : List (List γ))
    (h1 : ∀ c ∈ cs, (c.filter p).length = 1) : (cs.flatten.filter p).length = cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
      rw [List.flatten_cons, List.filter_append, List.length_append, List.length_cons,
        h1 c (List.mem_cons_self ..), ih fun c' hc' => h1 c' (List.mem_cons_of_mem c hc')]
      omega

/-- **Theorem 18 — Exact Repaired Primorial Transducer Lower Bound (`Fleischer & Shallit 2020`, p. 12–13):**
For every `k ≥ 1`, any `NormFST` (even nondeterministic) computing the `thm18Lang k`-successor
relation has at least `∏ i : Fin k, nthPrime i.val` states. Uses the repaired witness
`d_{k-1} #^{3 P_k} ↦ d_0 #^{3 P_k + 2}` (avoiding the `k = 3` witness defect at `2 #^{30} ↦ 2 #^{32}`). -/
theorem thm18_transducer_lb (k : ℕ) (hk : 1 ≤ k) {Q : Type} [Fintype Q]
    (T : NormFST Q (SuccSym k) (SuccSym k))
    (hrel : ∀ u v : List (SuccSym k), (u, v) ∈ T.rel ↔ IsLSuccessor (thm18Lang k) u v) :
    (∏ i : Fin k, nthPrime i.val) ≤ Fintype.card Q := by
  classical
  set P := ∏ i : Fin k, nthPrime i.val
  have h0k : 0 < k := by omega
  set p₀ := nthPrime 0
  have hp₀_prime : Nat.Prime p₀ := nthPrime_prime 0
  have hp₀_ge2 : 2 ≤ p₀ := hp₀_prime.two_le
  have hp₀_dvd_P : p₀ ∣ P := Finset.dvd_prod_of_mem (fun i : Fin k => nthPrime i.val) (Finset.mem_univ ⟨0, h0k⟩)
  have hP_ge2 : 2 ≤ P := hp₀_ge2.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero
    (Finset.prod_ne_zero_iff.mpr fun i _ => (nthPrime_prime i.val).ne_zero)) hp₀_dvd_P)
  have hp₀_le : ∀ i : Fin k, p₀ ≤ nthPrime i.val := fun i => by
    rcases Nat.eq_zero_or_pos i.val with h0 | hpos
    · rw [h0]
    · exact Nat.le_of_lt (nthPrime_strictMono hpos)
  let dLast : SuccSym k := .digit ⟨k - 1, by omega⟩
  let dFirst : SuccSym k := .digit ⟨0, h0k⟩
  let u₀ : List (SuccSym k) := dLast :: List.replicate (3 * P) .hash
  let v₀ : List (SuccSym k) := dFirst :: List.replicate (3 * P + p₀) .hash
  -- Step 1: Prove `IsLSuccessor (thm18Lang k) u₀ v₀`.
  have hsucc₀ : IsLSuccessor (thm18Lang k) u₀ v₀ := by
    refine ⟨⟨⟨0, h0k⟩, 3 * P + p₀, dvd_add (dvd_mul_of_dvd_right hp₀_dvd_P 3) (dvd_refl p₀), rfl⟩,
      Or.inl (by simp [u₀, v₀]; omega), ?_⟩
    rintro w ⟨i, m, hi_dvd, rfl⟩ huw
    have hge : 3 * P ≤ m := by
      rcases huw with hlt | ⟨heq, _⟩
      · simp only [u₀, List.length_cons, List.length_replicate] at hlt; omega
      · simp only [u₀, List.length_cons, List.length_replicate] at heq; omega
    rcases lt_trichotomy m (3 * P + p₀) with hlt | heq | hgt
    · rcases Nat.eq_or_lt_of_le hge with rfl | hm_gt
      · exfalso
        rcases huw with hbad | ⟨_, hlex⟩
        · simp [u₀] at hbad
        · rw [lexLt_cons_cons] at hlex
          rcases hlex with hdl | ⟨_, hrep⟩
          · have h1 : k - 1 < i.val := hdl
            have h2 := i.isLt; omega
          · exact lexLt_irrefl _ hrep
      · exfalso
        have hs_pos : 1 ≤ m - 3 * P := by omega
        have hs_lt : m - 3 * P < nthPrime i.val := lt_of_lt_of_le (by omega) (hp₀_le i)
        have hiP : nthPrime i.val ∣ 3 * P :=
          dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun j : Fin k => nthPrime j.val) (Finset.mem_univ i)) 3
        have hdvd_s : nthPrime i.val ∣ (m - 3 * P) := (Nat.dvd_sub_iff_left (by omega : 3 * P ≤ m) hiP).mpr hi_dvd
        have := Nat.le_of_dvd hs_pos hdvd_s
        omega
    · subst heq
      by_cases hi0 : i.val = 0
      · have : i = ⟨0, h0k⟩ := Fin.ext hi0; subst this; exact Or.inl rfl
      · right; refine Or.inr ⟨by simp [v₀], ?_⟩
        rw [lexLt_cons_cons]; exact Or.inl (show (0 : ℕ) < i.val by omega)
    · exact Or.inr (Or.inl (by simp [v₀]; omega))
  -- Step 2: Assume `|Q| < P`; extract a pumped pure-`#` cycle from an accepting run on `(u₀, v₀)`.
  by_contra hlt_Q
  have hQ_lt_P : Fintype.card Q < P := by omega
  obtain ⟨⟨q₀, es⟩, ⟨hq₀, qf, hqf, hval⟩, hin, hout⟩ :=
    (normFST_rel_iff_exists_run T u₀ v₀).mp ((hrel u₀ v₀).mpr hsucc₀)
  obtain ⟨pre_in, suf_in, e_in, hes_eq, hpre_in, he_in, hsuf_in⟩ :=
    list_flatMap_cons_split NormTrans.inp es hin
  subst hes_eq
  -- Split `suf_in` against the output letter `dFirst` so we isolate a pure-`#` segment with `≥ P` `#`-inputs.
  have hseg_ex : ∃ (L_pre seg R_post : List (NormTrans Q (SuccSym k) (SuccSym k))),
      pre_in ++ e_in :: suf_in = L_pre ++ seg ++ R_post ∧
      (∀ e ∈ seg, (e.inp = none ∨ e.inp = some .hash) ∧ (e.out = none ∨ e.out = some .hash)) ∧
      P ≤ (seg.filter fun e => decide (e.inp = some .hash)).length ∧
      (∃ a_in b_in : ℕ,
        L_pre.flatMap (fun e => optToList e.inp) = dLast :: List.replicate a_in .hash ∧
        R_post.flatMap (fun e => optToList e.inp) = List.replicate b_in .hash ∧
        a_in + (seg.filter fun e => decide (e.inp = some .hash)).length + b_in = 3 * P) ∧
      ((∃ a_out b_out : ℕ,
          L_pre.flatMap (fun e => optToList e.out) = dFirst :: List.replicate a_out .hash ∧
          R_post.flatMap (fun e => optToList e.out) = List.replicate b_out .hash ∧
          a_out + (seg.filter fun e => decide (e.out = some .hash)).length + b_out = 3 * P + p₀) ∨
       (L_pre.flatMap (fun e => optToList e.out) = [] ∧
        seg.flatMap (fun e => optToList e.out) = [] ∧
        R_post.flatMap (fun e => optToList e.out) = dFirst :: List.replicate (3 * P + p₀) .hash)) := by
    have hsuf_in_props := (flatMap_opt_eq_replicate_iff NormTrans.inp .hash suf_in (3 * P)).mp hsuf_in
    let pre1 := pre_in ++ [e_in]
    have hpre1_in : pre1.flatMap (fun e => optToList e.inp) = [dLast] := by
      dsimp only [pre1]; rw [List.flatMap_append, hpre_in, List.flatMap_cons, List.flatMap_nil, he_in]; rfl
    have htot_eq : pre_in ++ e_in :: suf_in = pre1 ++ suf_in := by simp [pre1]
    have hout' : (pre1 ++ suf_in).flatMap (fun e => optToList e.out) = dFirst :: List.replicate (3 * P + p₀) .hash := by
      rw [← htot_eq]; exact hout
    rw [List.flatMap_append] at hout'
    cases hpre1_out : pre1.flatMap (fun e => optToList e.out) with
    | cons y ys =>
        rw [hpre1_out, List.cons_append, List.cons.injEq] at hout'
        rcases hout' with ⟨rfl, hys_app⟩
        have hsum_len : ys.length + (suf_in.flatMap fun e => optToList e.out).length = 3 * P + p₀ := by
          have := congrArg List.length hys_app
          simp only [List.length_append, List.length_replicate] at this
          exact this
        have hys_rep : ys = List.replicate ys.length .hash := by
          apply List.ext_getElem (by simp)
          intro j hj1 _; simp only [List.getElem_replicate]
          have h1 : (ys ++ suf_in.flatMap (fun e => optToList e.out))[j]'(by rw [List.length_append]; omega) =
              ys[j]'hj1 := List.getElem_append_left hj1
          rw [← h1, show (ys ++ suf_in.flatMap (fun e => optToList e.out))[j]'(by rw [List.length_append]; omega) =
            (List.replicate (3 * P + p₀) .hash)[j]'(by rw [List.length_replicate]; omega) by simp [hys_app]]
          simp
        have hsuf_out_rep : suf_in.flatMap (fun e => optToList e.out) =
            List.replicate (3 * P + p₀ - ys.length) .hash := by
          apply List.ext_getElem
          · rw [List.length_replicate]; omega
          · intro j hj1 _; simp only [List.getElem_replicate]
            have h1 : (ys ++ suf_in.flatMap (fun e => optToList e.out))[ys.length + j]'(by
                rw [List.length_append]; omega) =
                (suf_in.flatMap (fun e => optToList e.out))[j]'hj1 := by simp
            rw [← h1, show (ys ++ suf_in.flatMap (fun e => optToList e.out))[ys.length + j]'(by
                rw [List.length_append]; omega) =
              (List.replicate (3 * P + p₀) .hash)[ys.length + j]'(by
                rw [List.length_replicate]; omega) by simp [hys_app]]
            simp
        have hsuf_out_props := (flatMap_opt_eq_replicate_iff NormTrans.out .hash suf_in _).mp hsuf_out_rep
        refine ⟨pre1, suf_in, [], by simp [htot_eq], fun e he => ⟨hsuf_in_props.1 e he, hsuf_out_props.1 e he⟩,
          by omega, ⟨0, 0, by simpa using hpre1_in, rfl, by omega⟩,
          Or.inl ⟨ys.length, 0, by rw [hpre1_out, ← hys_rep], rfl, by omega⟩⟩
    | nil =>
        rw [hpre1_out, List.nil_append] at hout'
        obtain ⟨S₁, S₂, e_out, hsuf_eq, hS₁_out, he_out, hS₂_out⟩ :=
          list_flatMap_cons_split NormTrans.out suf_in hout'
        have hS₁_in_mem : ∀ e ∈ S₁, e.inp = none ∨ e.inp = some .hash := fun e he =>
          hsuf_in_props.1 e (by rw [hsuf_eq]; simp [he])
        have hS₂_in_mem : ∀ e ∈ S₂, e.inp = none ∨ e.inp = some .hash := fun e he =>
          hsuf_in_props.1 e (by rw [hsuf_eq]; simp [he])
        have hS₁_out_none : ∀ e ∈ S₁, e.out = none := fun e he => by
          cases ho : e.out with
          | none => rfl
          | some x =>
              have hx : x ∈ S₁.flatMap (fun t => optToList t.out) :=
                List.mem_flatMap.mpr ⟨e, he, by simp [ho, optToList]⟩
              rw [hS₁_out] at hx; simp at hx
        have hS₂_out_props := (flatMap_opt_eq_replicate_iff NormTrans.out .hash S₂ (3 * P + p₀)).mp hS₂_out
        have hcnt_sum : (S₁.filter fun e => decide (e.inp = some .hash)).length +
            (if e_out.inp = some .hash then 1 else 0) +
            (S₂.filter fun e => decide (e.inp = some .hash)).length = 3 * P := by
          have hc := hsuf_in_props.2
          rw [hsuf_eq, List.filter_append, List.filter_cons, List.length_append] at hc
          split_ifs at hc with hdec
          · simp only [List.length_cons] at hc; rw [decide_eq_true_eq] at hdec; simp [hdec]; omega
          · rw [decide_eq_true_eq] at hdec; simp [hdec]; omega
        by_cases hS₁_big : P ≤ (S₁.filter fun e => decide (e.inp = some .hash)).length
        · have hR_in_cnt : ((e_out :: S₂).filter fun e => decide (e.inp = some .hash)).length =
              3 * P - (S₁.filter fun e => decide (e.inp = some .hash)).length := by
            rw [List.filter_cons]; split_ifs with hdec
            · simp only [List.length_cons]; rw [decide_eq_true_eq] at hdec; simp [hdec] at hcnt_sum; omega
            · rw [decide_eq_true_eq] at hdec; simp [hdec] at hcnt_sum; omega
          have hR_in_rep : (e_out :: S₂).flatMap (fun e => optToList e.inp) =
              List.replicate (3 * P - (S₁.filter fun e => decide (e.inp = some .hash)).length) .hash :=
            (flatMap_opt_eq_replicate_iff NormTrans.inp .hash (e_out :: S₂) _).mpr
              ⟨fun e he => hsuf_in_props.1 e (by rw [hsuf_eq]; simp [he]), hR_in_cnt⟩
          refine ⟨pre1, S₁, e_out :: S₂, by rw [htot_eq, hsuf_eq]; simp,
            fun e he => ⟨hS₁_in_mem e he, Or.inl (hS₁_out_none e he)⟩, hS₁_big,
            ⟨0, 3 * P - (S₁.filter fun e => decide (e.inp = some .hash)).length,
              by simpa using hpre1_in, hR_in_rep, by omega⟩,
            Or.inr ⟨hpre1_out, hS₁_out, by rw [List.flatMap_cons, he_out, hS₂_out]; rfl⟩⟩
        · have hS₂_big : P ≤ (S₂.filter fun e => decide (e.inp = some .hash)).length := by
            split_ifs at hcnt_sum <;> omega
          have hL_in_rep : (pre1 ++ S₁ ++ [e_out]).flatMap (fun e => optToList e.inp) =
              dLast :: List.replicate (3 * P - (S₂.filter fun e => decide (e.inp = some .hash)).length) .hash := by
            have hS1e_cnt : ((S₁ ++ [e_out]).filter fun e => decide (e.inp = some .hash)).length =
                3 * P - (S₂.filter fun e => decide (e.inp = some .hash)).length := by
              rw [List.filter_append, List.length_append, List.filter_cons, List.filter_nil]
              split_ifs with hdec
              · rw [decide_eq_true_eq] at hdec; simp [hdec] at hcnt_sum ⊢; omega
              · rw [decide_eq_true_eq] at hdec; simp [hdec] at hcnt_sum ⊢; omega
            have hS1e_rep := (flatMap_opt_eq_replicate_iff NormTrans.inp .hash (S₁ ++ [e_out]) _).mpr
              ⟨fun e he => hsuf_in_props.1 e (by
                  rw [hsuf_eq]; rcases List.mem_append.mp he with h | h
                  · exact List.mem_append_left _ h
                  · rw [List.mem_singleton.mp h]; exact List.mem_append_right _ (List.mem_cons_self ..)),
                hS1e_cnt⟩
            rw [List.append_assoc, List.flatMap_append, hpre1_in, hS1e_rep]; rfl
          have hL_out_rep : (pre1 ++ S₁ ++ [e_out]).flatMap (fun e => optToList e.out) = [dFirst] := by
            rw [List.flatMap_append, List.flatMap_append, hpre1_out, hS₁_out, List.flatMap_cons,
              List.flatMap_nil, he_out]; rfl
          refine ⟨pre1 ++ S₁ ++ [e_out], S₂, [], by rw [htot_eq, hsuf_eq]; simp,
            fun e he => ⟨hS₂_in_mem e he, hS₂_out_props.1 e he⟩, hS₂_big,
            ⟨3 * P - (S₂.filter fun e => decide (e.inp = some .hash)).length, 0, hL_in_rep, rfl, by omega⟩,
            Or.inl ⟨0, 0, hL_out_rep, rfl, by omega⟩⟩
  obtain ⟨L_pre, seg, R_post, hes_split, hseg_mem, hseg_big, ⟨a_in, b_in, hL_in, hR_in, hsum_in⟩, hout_cases⟩ :=
    hseg_ex
  -- Step 3: Extract a pure-`#` cycle `C` inside `seg` with `1 ≤ r_in ≤ |Q| < P`.
  change validFSTEdges T q₀ (pre_in ++ e_in :: suf_in) qf at hval
  rw [hes_split, validFSTEdges_append] at hval
  obtain ⟨q_segR, hval_Ls, hval_R⟩ := hval
  rw [validFSTEdges_append] at hval_Ls
  obtain ⟨q_segL, hval_L, hval_seg⟩ := hval_Ls
  obtain ⟨chunks, tail, hch_len, hseg_eq, hch_one, htail_zero⟩ :=
    decompose_by_pred (fun e : NormTrans Q (SuccSym k) (SuccSym k) => decide (e.inp = some .hash)) seg
  rw [hseg_eq, validFSTEdges_append] at hval_seg
  obtain ⟨q_tail, hval_flat, hval_tail⟩ := hval_seg
  obtain ⟨st, hst0, hstlast, hst_slice⟩ := validFSTEdges_flatten_states T chunks q_segL q_tail hval_flat
  have hM_le : Fintype.card Q + 1 ≤ chunks.length + 1 := by omega
  let f : Fin (Fintype.card Q + 1) → Q := fun t => st ⟨t.val, by omega⟩
  obtain ⟨ta, tb, hne, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  obtain ⟨t₁, t₂, ht_lt, ht_eq⟩ : ∃ t₁ t₂ : Fin (Fintype.card Q + 1), t₁.val < t₂.val ∧ f t₁ = f t₂ := by
    rcases Nat.lt_trichotomy ta.val tb.val with hlt | heq | hgt
    · exact ⟨ta, tb, hlt, hfeq⟩
    · exact False.elim (hne (Fin.ext heq))
    · exact ⟨tb, ta, hgt, hfeq.symm⟩
  let S_left := (chunks.take t₁.val).flatten
  let C := ((chunks.drop t₁.val).take (t₂.val - t₁.val)).flatten
  let S_right := (chunks.drop t₂.val).flatten ++ tail
  have hseg_parts : seg = S_left ++ C ++ S_right := by
    rw [hseg_eq]
    have hch_split : chunks = chunks.take t₁.val ++ (chunks.drop t₁.val).take (t₂.val - t₁.val) ++
        chunks.drop t₂.val := by
      have h1 := (List.take_append_drop t₁.val chunks).symm
      have h2 := (List.take_append_drop (t₂.val - t₁.val) (chunks.drop t₁.val)).symm
      rw [List.drop_drop, show t₁.val + (t₂.val - t₁.val) = t₂.val by omega] at h2
      rw [List.append_assoc, ← h2, ← h1]
    conv_lhs => rw [hch_split, List.flatten_append, List.flatten_append]
    simp [S_left, C, S_right, List.append_assoc]
  have hC_val : validFSTEdges T (f t₁) C (f t₁) := by
    have hv := hst_slice t₁.val t₂.val (Nat.le_of_lt ht_lt) (by omega)
    simpa [f, C, ht_eq] using hv
  have hL_val' : validFSTEdges T q_segL S_left (f t₁) := by
    have hv := hst_slice 0 t₁.val (Nat.zero_le _) (by omega)
    simpa [f, S_left, hst0] using hv
  have hR_val' : validFSTEdges T (f t₁) S_right q_segR := by
    have hv := hst_slice t₂.val chunks.length (by omega) (le_refl _)
    rw [validFSTEdges_append]
    refine ⟨q_tail, ?_, hval_tail⟩
    have htk : (chunks.drop t₂.val).take (chunks.length - t₂.val) = chunks.drop t₂.val :=
      List.take_of_length_le (by simp)
    have hlast : (⟨chunks.length, Nat.lt_succ_self _⟩ : Fin (chunks.length + 1)) = Fin.last chunks.length := rfl
    rw [hlast, hstlast] at hv
    simpa [f, ht_eq, htk] using hv
  -- Compute input/output `#`-counts on `C`.
  let r_in := t₂.val - t₁.val
  have hr_in_pos : 1 ≤ r_in := by omega
  have hr_in_lt : r_in < P := by omega
  have hC_sub_seg : ∀ e ∈ C, e ∈ seg := fun e he => by rw [hseg_parts]; simp [he]
  have hC_in_cnt : (C.filter fun e => decide (e.inp = some .hash)).length = r_in := by
    dsimp only [C]
    rw [filter_flatten_length_eq_one _ _ (fun c hc =>
      hch_one c (List.mem_of_mem_drop (List.mem_of_mem_take hc)))]
    simp [r_in]; omega
  have hC_in_rep : C.flatMap (fun e => optToList e.inp) = List.replicate r_in .hash :=
    (flatMap_opt_eq_replicate_iff NormTrans.inp .hash C r_in).mpr
      ⟨fun e he => (hseg_mem e (hC_sub_seg e he)).1, hC_in_cnt⟩
  let r_out := (C.filter fun e => decide (e.out = some .hash)).length
  have hC_out_rep : C.flatMap (fun e => optToList e.out) = List.replicate r_out .hash :=
    (flatMap_opt_eq_replicate_iff NormTrans.out .hash C r_out).mpr
      ⟨fun e he => (hseg_mem e (hC_sub_seg e he)).2, rfl⟩
  -- Step 4: Pumping `C` `j + 1` times yields `(dLast #^{3P + j r_in}, dFirst #^{3P + p₀ + j r_out}) ∈ T.rel`.
  have hpump : ∀ j : ℕ,
      IsLSuccessor (thm18Lang k)
        (dLast :: List.replicate (3 * P + j * r_in) .hash)
        (dFirst :: List.replicate (3 * P + p₀ + j * r_out) .hash) := by
    intro j
    rw [← hrel, normFST_rel_iff_exists_run]
    let es_j := L_pre ++ S_left ++ repeatEdges C (j + 1) ++ S_right ++ R_post
    have hval_j : validFSTEdges T q₀ es_j qf :=
      (validFSTEdges_append ..).mpr ⟨q_segR,
        (validFSTEdges_append ..).mpr ⟨f t₁,
          (validFSTEdges_append ..).mpr ⟨f t₁,
            (validFSTEdges_append ..).mpr ⟨q_segL, hval_L, hL_val'⟩,
            validFSTEdges_repeat T (f t₁) C hC_val (j + 1)⟩,
          hR_val'⟩,
        hval_R⟩
    have hSL_in := (flatMap_opt_eq_replicate_iff NormTrans.inp .hash S_left _).mpr
      ⟨fun e he => (hseg_mem e (by rw [hseg_parts]; simp [he])).1, rfl⟩
    have hSR_in := (flatMap_opt_eq_replicate_iff NormTrans.inp .hash S_right _).mpr
      ⟨fun e he => (hseg_mem e (by rw [hseg_parts]; simp [he])).1, rfl⟩
    have hseg_in_split : (S_left.filter fun e => decide (e.inp = some .hash)).length + r_in +
        (S_right.filter fun e => decide (e.inp = some .hash)).length =
        (seg.filter fun e => decide (e.inp = some .hash)).length := by
      conv_rhs => rw [hseg_parts, List.filter_append, List.filter_append,
        List.length_append, List.length_append, hC_in_cnt]
    have hin_j : es_j.flatMap (fun e => optToList e.inp) = dLast :: List.replicate (3 * P + j * r_in) .hash := by
      have hC_in_pump : (repeatEdges C (j + 1)).flatMap (fun e => optToList e.inp) =
          List.replicate ((j + 1) * r_in) SuccSym.hash :=
        flatMap_repeatEdges_replicate (fun e => optToList e.inp) C r_in SuccSym.hash hC_in_rep (j + 1)
      dsimp only [es_j]
      simp only [List.flatMap_append, hL_in, hSL_in, hSR_in, hR_in, hC_in_pump,
        List.cons_append, ← List.replicate_add]
      apply congrArg (List.cons dLast); apply congrArg (fun m => List.replicate m SuccSym.hash)
      have : (j + 1) * r_in = j * r_in + r_in := by ring
      omega
    have hout_j : es_j.flatMap (fun e => optToList e.out) =
        dFirst :: List.replicate (3 * P + p₀ + j * r_out) .hash := by
      rcases hout_cases with ⟨a_out, b_out, hL_out, hR_out, hsum_out⟩ | ⟨hL_nil, hseg_nil, hR_full⟩
      · have hSL_out := (flatMap_opt_eq_replicate_iff NormTrans.out .hash S_left _).mpr
          ⟨fun e he => (hseg_mem e (by rw [hseg_parts]; simp [he])).2, rfl⟩
        have hSR_out := (flatMap_opt_eq_replicate_iff NormTrans.out .hash S_right _).mpr
          ⟨fun e he => (hseg_mem e (by rw [hseg_parts]; simp [he])).2, rfl⟩
        have hseg_out_split : (S_left.filter fun e => decide (e.out = some .hash)).length + r_out +
            (S_right.filter fun e => decide (e.out = some .hash)).length =
            (seg.filter fun e => decide (e.out = some .hash)).length := by
          conv_rhs => rw [hseg_parts, List.filter_append, List.filter_append,
            List.length_append, List.length_append]
        have hC_out_pump : (repeatEdges C (j + 1)).flatMap (fun e => optToList e.out) =
            List.replicate ((j + 1) * r_out) SuccSym.hash :=
          flatMap_repeatEdges_replicate (fun e => optToList e.out) C r_out SuccSym.hash hC_out_rep (j + 1)
        dsimp only [es_j]
        simp only [List.flatMap_append, hL_out, hSL_out, hSR_out, hR_out, hC_out_pump,
          List.cons_append, ← List.replicate_add]
        apply congrArg (List.cons dFirst); apply congrArg (fun m => List.replicate m SuccSym.hash)
        have : (j + 1) * r_out = j * r_out + r_out := by ring
        omega
      · rw [hseg_parts, List.flatMap_append, List.flatMap_append, List.append_eq_nil_iff,
          List.append_eq_nil_iff] at hseg_nil
        rcases hseg_nil with ⟨⟨hSL_nil, hC_nil⟩, hSR_nil⟩
        have hr_out0 : r_out = 0 := by
          have := congrArg List.length (hC_nil.symm.trans hC_out_rep); simp at this; exact this.symm
        have hrepC : ∀ m, (repeatEdges C m).flatMap (fun e => optToList e.out) = [] := fun m => by
          induction m with | zero => rfl | succ m ih => rw [repeatEdges, List.flatMap_append, ih, hC_nil]; rfl
        dsimp only [es_j]
        rw [List.flatMap_append, List.flatMap_append, List.flatMap_append, List.flatMap_append,
          hL_nil, hSL_nil, hrepC (j + 1), hSR_nil, hR_full, hr_out0]
        simp
    exact ⟨⟨q₀, es_j⟩, ⟨hq₀, qf, hqf, hval_j⟩, hin_j, hout_j⟩
  -- Step 5: Force `r_out = r_in` from length comparisons against `dFirst #^{p₀ * m} ∈ thm18Lang k`.
  have hr_le : r_out ≤ r_in := by
    have hs1 := hpump 1
    let m1 := 3 * P + r_in
    let rem := m1 % p₀
    let m_mult := m1 + (p₀ - rem)
    have hmult_dvd : p₀ ∣ m_mult := by
      have hdiv := Nat.div_add_mod m1 p₀
      have hrem_lt : rem < p₀ := Nat.mod_lt m1 hp₀_prime.pos
      refine ⟨m1 / p₀ + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]; dsimp only [m_mult, rem]; omega
    have hmult_gt : m1 < m_mult := by
      have hrem_lt : rem < p₀ := Nat.mod_lt m1 hp₀_prime.pos
      dsimp only [m_mult, rem]; omega
    have hmult_le : m_mult ≤ m1 + p₀ := by dsimp only [m_mult]; omega
    have hle := hs1.2.2 (dFirst :: List.replicate m_mult .hash)
      ⟨⟨0, h0k⟩, m_mult, hmult_dvd, rfl⟩ (Or.inl (by simp; omega))
    have hlen_le : 3 * P + p₀ + 1 * r_out ≤ m_mult := by
      rcases hle with heq | (hlt | ⟨heq, _⟩)
      · have := congrArg List.length heq; simp at this; omega
      · simp at hlt; omega
      · simp at heq; omega
    dsimp only [m1] at hmult_le; omega
  have hr_ge : r_in ≤ r_out := by
    have hsp := hpump p₀
    have hlt := hsp.2.1
    rcases hlt with hlen_lt | ⟨hlen_eq, hlex⟩
    · simp only [List.length_cons, List.length_replicate] at hlen_lt
      have : p₀ * r_in < p₀ + p₀ * r_out := by omega
      have : p₀ * r_in < p₀ * (r_out + 1) := by linarith
      have := Nat.lt_of_mul_lt_mul_left this
      omega
    · exfalso
      rw [lexLt_cons_cons] at hlex
      rcases hlex with hdl | ⟨heq_d, hrep⟩
      · have : k - 1 < 0 := hdl; omega
      · simp only [List.length_cons, List.length_replicate] at hlen_eq
        rw [show 3 * P + p₀ * r_in = 3 * P + p₀ + p₀ * r_out by omega] at hrep
        exact lexLt_irrefl _ hrep
  have hr_eq : r_out = r_in := le_antisymm hr_le hr_ge
  -- Step 6: Pick `p_i ∤ r_in` and choose `j < p_i` with `p_i ∣ (j * r_in + 1)` → contradiction!
  have hex_i : ∃ i : Fin k, ¬ (nthPrime i.val ∣ r_in) := by
    by_contra hall; push Not at hall
    have hdvd : P ∣ r_in := prod_finset_dvd_of_coprime Finset.univ (fun i : Fin k => nthPrime i.val) r_in
      (fun i _ j _ hij => nthPrime_coprime fun h => hij (Fin.ext h)) fun i _ => hall i
    have := Nat.le_of_dvd hr_in_pos hdvd; omega
  obtain ⟨i, hi_ndvd⟩ := hex_i
  set pi := nthPrime i.val
  have hpi_prime : Nat.Prime pi := nthPrime_prime i.val
  have hcop : Nat.Coprime r_in pi := (hpi_prime.coprime_iff_not_dvd.mpr hi_ndvd).symm
  let g : Fin pi → Fin pi := fun j => ⟨(j.val * r_in) % pi, Nat.mod_lt _ hpi_prime.pos⟩
  have hg_inj : Function.Injective g := by
    intro a b hab
    have hmod : (a.val * r_in) % pi = (b.val * r_in) % pi := congrArg Fin.val hab
    have hsub_dvd : ∀ x y : ℕ, x ≤ y → (x * r_in) % pi = (y * r_in) % pi → pi ∣ (y - x) := by
      intro x y hxy hmeq
      have hmul_dvd : pi ∣ (y - x) * r_in := by
        rw [Nat.sub_mul]
        have h1 := Nat.div_add_mod (x * r_in) pi
        have h2 := Nat.div_add_mod (y * r_in) pi
        rw [hmeq] at h1
        refine ⟨y * r_in / pi - x * r_in / pi, ?_⟩
        have hdiv_le : x * r_in / pi ≤ y * r_in / pi := Nat.div_le_div_right (Nat.mul_le_mul_right r_in hxy)
        zify [hdiv_le, Nat.mul_le_mul_right r_in hxy]
        zify at h1 h2; nlinarith
      exact hcop.symm.dvd_of_dvd_mul_right hmul_dvd
    rcases le_total a.val b.val with hle | hle
    · have hd := hsub_dvd a.val b.val hle hmod
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · exact Fin.ext heq
      · have := Nat.le_of_dvd (by omega) hd; omega
    · have hd := hsub_dvd b.val a.val hle hmod.symm
      rcases Nat.eq_or_lt_of_le hle with heq | hlt
      · exact Fin.ext heq.symm
      · have := Nat.le_of_dvd (by omega) hd; omega
  have hg_surj : Function.Surjective g := Finite.injective_iff_surjective.mp hg_inj
  obtain ⟨j, hj⟩ := hg_surj ⟨pi - 1, Nat.sub_lt hpi_prime.pos Nat.zero_lt_one⟩
  have hj_mod : (j.val * r_in) % pi = pi - 1 := congrArg Fin.val hj
  have hpi_dvd_mid : pi ∣ (3 * P + j.val * r_in + 1) := by
    have h1 : pi ∣ 3 * P := dvd_mul_of_dvd_right
      (Finset.dvd_prod_of_mem (fun t : Fin k => nthPrime t.val) (Finset.mem_univ i)) 3
    have h2 : pi ∣ (j.val * r_in + 1) := by
      have hdiv := Nat.div_add_mod (j.val * r_in) pi
      rw [hj_mod] at hdiv
      refine ⟨j.val * r_in / pi + 1, ?_⟩
      rw [Nat.mul_add, Nat.mul_one]; have hpos := hpi_prime.pos; omega
    rw [Nat.add_assoc]
    exact dvd_add h1 h2
  have hsj := hpump j.val
  rw [hr_eq] at hsj
  let w_mid : List (SuccSym k) := .digit i :: List.replicate (3 * P + j.val * r_in + 1) .hash
  have hle_mid := hsj.2.2 w_mid ⟨i, 3 * P + j.val * r_in + 1, hpi_dvd_mid, rfl⟩
    (Or.inl (by simp [w_mid]))
  have hlt_mid : radixLt w_mid (dFirst :: List.replicate (3 * P + p₀ + j.val * r_in) .hash) :=
    Or.inl (by simp [w_mid]; omega)
  exact (radixLe_iff_not_radixLt _ _).mp hle_mid hlt_mid

-- Helper: pad any `AngDFA α Q` with unreachable states to `Fin n`.
private noncomputable def padAngDFA {α Q : Type} [Fintype Q] (M : AngDFA α Q) (n : ℕ)
    (hcard : Fintype.card Q ≤ n) : AngDFA α (Fin n) :=
  let e : (Q ⊕ Fin (n - Fintype.card Q)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum]; omega)
  { start := e (Sum.inl M.start)
    step s a := match e.symm s with | Sum.inl q => e (Sum.inl (M.step q a)) | Sum.inr d => e (Sum.inr d)
    accept s := match e.symm s with | Sum.inl q => M.accept q | Sum.inr _ => false }

private theorem padAngDFA_lang {α Q : Type} [Fintype Q] (M : AngDFA α Q) (n : ℕ)
    (hcard : Fintype.card Q ≤ n) (w : List α) :
    dfaLangProp (padAngDFA M n hcard) w ↔ dfaLangProp M w := by
  let e : (Q ⊕ Fin (n - Fintype.card Q)) ≃ Fin n :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum]; omega)
  have haux : ∀ (w : List α) (q : Q),
      (padAngDFA M n hcard).runFrom (e (Sum.inl q)) w = e (Sum.inl (M.runFrom q w)) := by
    intro w; induction w with
    | nil => intro _; rfl
    | cons a w ih =>
        intro q
        change (padAngDFA M n hcard).runFrom (match e.symm (e (Sum.inl q)) with
          | Sum.inl q' => e (Sum.inl (M.step q' a)) | Sum.inr d => e (Sum.inr d)) w = _
        rw [e.symm_apply_apply]; exact ih (M.step q a)
  rw [dfaLangProp_iff_accept_runFrom, dfaLangProp_iff_accept_runFrom]
  change (match e.symm ((padAngDFA M n hcard).runFrom (e (Sum.inl M.start)) w) with
    | Sum.inl q => M.accept q | Sum.inr _ => false) = true ↔ _
  rw [haux, e.symm_apply_apply]

/-- **Theorem 18 — `landauG (n - 2)` Lower Bound (`Fleischer & Shallit 2020`, p. 12–13):**
For every `n ≥ 4`, there exists a finite linearly ordered alphabet `α` (`SuccSym k`) and an
`n`-state DFA `A` over `α` such that every `NormFST` computing the `L(A)`-successor relation
has at least `landauG (n - 2)` states. -/
theorem fleischerS20_theorem18_landauG (n : ℕ) (hn : 4 ≤ n) :
    ∃ (k : ℕ) (A : AngDFA (SuccSym k) (Fin n)),
      ∀ (Q : Type) [Fintype Q] (T : NormFST Q (SuccSym k) (SuccSym k)),
        (∀ u v : List (SuccSym k), (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp A) u v) →
        landauG (n - 2) ≤ Fintype.card Q := by
  set k := landauGPrefixLen (n - 2)
  have hk_spec := landauGPrefixLen_spec (n - 2)
  have hk_pos : 1 ≤ k := by
    have h1 : 1 ∈ (Finset.range (n - 2 + 1)).filter fun r => (∑ i ∈ Finset.range r, nthPrime i) ≤ n - 2 := by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.sum_range_one]
      have hp0 : nthPrime 0 ≤ 2 := by
        -- Use `Nat.nth_prime_zero_eq_two` or note `nthPrime 0 = 2` directly from `landauG 2`:
        -- Actually `n ≥ 4` gives `n - 2 ≥ 2`; let's check `nthPrime 0 = 2` via `Nat.nth_count`!
        have h2p : Nat.Prime 2 := Nat.prime_two
        have hcount : Nat.count Nat.Prime 2 = 0 := by decide
        have hnth : Nat.nth Nat.Prime 0 = 2 := by rw [← hcount]; exact Nat.nth_count h2p
        exact le_of_eq hnth
      omega
    exact Finset.le_sup (f := id) h1
  have hcard : Fintype.card (Thm18State k) ≤ n := by
    rw [thm18State_card, Fin.sum_univ_eq_sum_range]
    have hsum_le : ∑ i ∈ Finset.range k, nthPrime i ≤ n - 2 := hk_spec.2
    omega
  refine ⟨k, padAngDFA (thm18DFA k) n hcard, fun Q _ T hrel => ?_⟩
  have hprod_eq : (∏ i : Fin k, nthPrime i.val) = landauG (n - 2) := by
    unfold landauG; exact Fin.prod_univ_eq_prod_range nthPrime k
  rw [← hprod_eq]
  refine thm18_transducer_lb k hk_pos T fun u v => ?_
  rw [hrel u v]
  have hlang : dfaLangProp (padAngDFA (thm18DFA k) n hcard) = thm18Lang k :=
    funext fun w => propext ((padAngDFA_lang (thm18DFA k) n hcard w).trans (thm18DFA_lang_iff k w))
  rw [hlang]

/-- **Theorem 18 — Explicit `2 ^ √((n - 2) / 4)` Transducer Lower Bound:**
For all sufficiently large `n`, there exists an `n`-state DFA whose successor transducer
requires at least `2 ^ Nat.sqrt ((n - 2) / 4)` states. -/
theorem fleischerS20_theorem18_exp_sqrt_lb :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (k : ℕ) (A : AngDFA (SuccSym k) (Fin n)),
        ∀ (Q : Type) [Fintype Q] (T : NormFST Q (SuccSym k) (SuccSym k)),
          (∀ u v : List (SuccSym k), (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp A) u v) →
          2 ^ Nat.sqrt ((n - 2) / 4) ≤ Fintype.card Q := by
  obtain ⟨N₀, hN₀⟩ := landauG_exp_sqrt_lb
  refine ⟨max 4 (N₀ + 2), fun n hn => ?_⟩
  obtain ⟨k, A, hA⟩ := fleischerS20_theorem18_landauG n (by omega)
  exact ⟨k, A, fun Q _ T hrel => (hN₀ (n - 2) (by omega)).trans (hA Q T hrel)⟩

/-- **Theorem 18 — Superpolynomial Transducer Lower Bound (`n^c`):**
For every exponent `c : ℕ` and all sufficiently large `n`, there exists an `n`-state DFA whose
successor transducer requires at least `n ^ c` states. -/
theorem fleischerS20_theorem18_superpolynomial (c : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (k : ℕ) (A : AngDFA (SuccSym k) (Fin n)),
        ∀ (Q : Type) [Fintype Q] (T : NormFST Q (SuccSym k) (SuccSym k)),
          (∀ u v : List (SuccSym k), (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp A) u v) →
          n ^ c ≤ Fintype.card Q := by
  obtain ⟨N₀, hN₀⟩ := landauG_superpolynomial (c + 1)
  refine ⟨max 6 (max (N₀ + 2) (2 ^ c + 2)), fun n hn => ?_⟩
  obtain ⟨k, A, hA⟩ := fleischerS20_theorem18_landauG n (by omega)
  refine ⟨k, A, fun Q _ T hrel => ?_⟩
  have hlb := hN₀ (n - 2) (by omega)
  have hnc : n ^ c ≤ (n - 2) ^ (c + 1) := by
    have h2 : n ≤ 2 * (n - 2) := by omega
    have h2c : 2 ^ c ≤ n - 2 := by omega
    calc n ^ c ≤ (2 * (n - 2)) ^ c := Nat.pow_le_pow_left h2 c
      _ = 2 ^ c * (n - 2) ^ c := Nat.mul_pow 2 (n - 2) c
      _ ≤ (n - 2) * (n - 2) ^ c := Nat.mul_le_mul_right _ h2c
      _ = (n - 2) ^ (c + 1) := by rw [Nat.pow_succ, mul_comm]
  exact hnc.trans (hlb.trans (hA Q T hrel))

/-- **Corollary 19 (`Fleischer & Shallit 2020`, p. 13):**
Matching subexponential upper bound (Theorem 17, for every fixed finite alphabet) and
`2 ^ √((n - 2) / 4)` / superpolynomial lower bounds (Theorem 18) for unambiguous finite-state
transducers computing the `L`-successor function of an `n`-state DFA. -/
theorem fleischerS20_corollary19 :
    (∀ (α : Type) [Fintype α] [LinearOrder α] (c : ℕ),
      ∃ N : ℕ, ∀ (Q : Type) [Fintype Q] [DecidableEq Q] (M : AngDFA α Q),
        N ≤ Fintype.card Q →
        ∃ (k : ℕ) (T : NormFST (Fin k) α α),
          k ^ c ≤ 2 ^ Fintype.card Q ∧
          IsUnambiguousNormFST T ∧
          ∀ u v : List α, (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp M) u v) ∧
    (∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (k : ℕ) (A : AngDFA (SuccSym k) (Fin n)),
        ∀ (Q : Type) [Fintype Q] (T : NormFST Q (SuccSym k) (SuccSym k)),
          (∀ u v : List (SuccSym k), (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp A) u v) →
          2 ^ Nat.sqrt ((n - 2) / 4) ≤ Fintype.card Q) ∧
    (∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ (k : ℕ) (A : AngDFA (SuccSym k) (Fin n)),
        ∀ (Q : Type) [Fintype Q] (T : NormFST Q (SuccSym k) (SuccSym k)),
          (∀ u v : List (SuccSym k), (u, v) ∈ T.rel ↔ IsLSuccessor (dfaLangProp A) u v) →
          n ^ c ≤ Fintype.card Q) :=
  ⟨fun α _ _ c => fleischerS20_theorem17_subexponential α c,
   fleischerS20_theorem18_exp_sqrt_lb,
   fleischerS20_theorem18_superpolynomial⟩

end PNP.FleischerS20SuccessorTransducerTheorem
