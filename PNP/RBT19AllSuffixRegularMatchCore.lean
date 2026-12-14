/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import PNP.RBT19MultiHeadTransducerCore
import PNP.RS59FiniteAutomataCore

/-!
# All-Suffix Regular Matching via Multi-Head Transducers (Raszyk–Basin–Traytel 2019, Section 3)

Constructs and verifies the `(|Q| + 1)`-head deterministic finite-state transducer `Ã_L` solving
the all-suffix regular matching problem `t_L : α* → {0, 1}*`, following Section 3 of
Martin Raszyk, David Basin, and Dmitriy Traytel, *"From Nondeterministic to Multi-Head
Deterministic Finite-State Transducers"* (*ICALP 2019*, *LIPIcs* Vol. 132, Art. 127,
pp. 127:1–127:14, 2019, `doi:10.4230/LIPIcs.ICALP.2019.127`):

1. **All-suffix matching target `t_L` (`allSuffixMatch`):**
   maps every word `w` to the length-`(|w| + 1)` Boolean list whose `i`-th entry indicates whether
   the suffix `w.drop i` is accepted by the `1DFA` `A`.
2. **Total `(|Q| + 1)`-head `mh-1DFT` `allSuffixMH1DFT` (Figure 4):**
   incorporates canonical deterministic merging of concurrent `qbs'` writes (order-independent
   under invariant `c2`), corrected `else`-branch return placement, and the global boundary guard
   `ms_h := decide (k̃ ≤ h ∧ (es h).isSome)` so that both Definition 2 axioms hold globally on all
   inputs (including unreachable tuples, where unguarded Line 13 violates Definition 2 axiom 1).
3. **Invariant `I` (`c0` and `c1..c8`), Lemmas 5–6, and Theorem 7:**
   proves that the 8-conjunct monotone head-profile invariant `AllSuffixInv` holds initially
   (`lemma5_initial_invariant`), is preserved by every transition (`lemma6_step_invariant`), and
   yields `((allSuffixMH1DFT A).eval w) = some (allSuffixMatch A w)` (`theorem7_all_suffix_match`).
4. **Example 4 (Figures 3 and 5):**
   the 2-state zero-free binary `1DFA` `ex4DFA` and its 3-head `mh-1DFT`, including kernel-checked
   evaluation on `w = 01101 ↦ 000011`.
-/

set_option autoImplicit false

namespace PNP.RBT19AllSuffixRegularMatchCore

open PNP.RS59FiniteAutomataCore
open PNP.RBT19MultiHeadTransducerCore

/-! ## Section 1: All-Suffix Target `t_L`, Subwords, and Suffix Verdicts -/

section Subwords

variable {Q α : Type}

/-- The all-suffix regular matching target `t_L(w) ∈ {0, 1}^{|w|+1}` (Section 3): entry `i`
(`0 ≤ i ≤ |w|`) is `true` iff `A` accepts the suffix `w.drop i` (with entry `|w|` testing `[]`). -/
def allSuffixMatch (A : RS59DFA Q α) (w : List α) : List Bool :=
  (List.range (w.length + 1)).map (fun i => A.acceptsBool (w.drop i))

/-- `allSuffixMatch A w` has exact length `|w| + 1`. -/
@[simp] theorem allSuffixMatch_length (A : RS59DFA Q α) (w : List α) :
    (allSuffixMatch A w).length = w.length + 1 := by
  simp [allSuffixMatch]

/-- Entry `i` (`i ≤ |w|`) of `allSuffixMatch A w` is `A.acceptsBool (w.drop i)`. -/
theorem allSuffixMatch_getElem (A : RS59DFA Q α) (w : List α) (i : ℕ)
    (hi : i < (allSuffixMatch A w).length) :
    (allSuffixMatch A w)[i]'hi = A.acceptsBool (w.drop i) := by
  simp [allSuffixMatch]

/-- Suffix acceptance verdict `β_{w, i}(q)` (Section 3.2): `true` iff `A` accepts `w.drop i` when
started from state `q`. -/
def suffixBit (A : RS59DFA Q α) (w : List α) (i : ℕ) (q : Q) : Bool :=
  A.accept (A.evalFrom q (w.drop i))

/-- From `A.start`, `suffixBit A w i A.start` equals `A.acceptsBool (w.drop i)`. -/
@[simp] theorem suffixBit_start (A : RS59DFA Q α) (w : List α) (i : ℕ) :
    suffixBit A w i A.start = A.acceptsBool (w.drop i) := rfl

/-- Half-open subword `w[i..j)` (`0`-indexed), defined as `(w.drop i).take (j - i)`. -/
def subword (w : List α) (i j : ℕ) : List α :=
  (w.drop i).take (j - i)

/-- Empty subword when `j ≤ i`. -/
theorem subword_eq_nil_of_le (w : List α) {i j : ℕ} (h : j ≤ i) :
    subword w i j = [] := by
  unfold subword
  rw [Nat.sub_eq_zero_of_le h]
  rfl

/-- Empty subword at identical endpoints `i = j`. -/
@[simp] theorem subword_self (w : List α) (i : ℕ) : subword w i i = [] :=
  subword_eq_nil_of_le w (le_refl i)

/-- Factoring `w.drop i` at an intermediate position `j ≥ i`. -/
theorem subword_append_drop (w : List α) {i j : ℕ} (hij : i ≤ j) :
    subword w i j ++ w.drop j = w.drop i := by
  unfold subword
  have hd : (w.drop i).drop (j - i) = w.drop j := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [← hd, List.take_append_drop]

/-- Concatenation of adjacent subwords `w[i..j) ++ w[j..k) = w[i..k)` for `i ≤ j ≤ k`. -/
theorem subword_append_subword (w : List α) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    subword w i j ++ subword w j k = subword w i k := by
  unfold subword
  have hdrop : w.drop j = (w.drop i).drop (j - i) := by
    rw [List.drop_drop]
    congr 1
    omega
  rw [hdrop]
  have h1 : (w.drop i).take (j - i) ++ ((w.drop i).drop (j - i)).take (k - j) =
      (w.drop i).take ((j - i) + (k - j)) := by
    rw [List.take_add]
  rw [h1]
  congr 1
  omega

/-- Extending `subword w i j` by one symbol on the right when `i ≤ j < |w|`. -/
theorem subword_succ_right (w : List α) {i j : ℕ} (hij : i ≤ j) (hj : j < w.length) :
    subword w i (j + 1) = subword w i j ++ [w[j]'hj] := by
  rw [← subword_append_subword w hij (Nat.le_succ j)]
  congr 1
  unfold subword
  rw [show j + 1 - j = 1 by omega]
  have hcons : w.drop j = w[j]'hj :: w.drop (j + 1) := List.drop_eq_getElem_cons hj
  rw [hcons]
  rfl

/-- Splitting off the leftmost symbol of `subword w i j` when `i < j` and `i < |w|`. -/
theorem subword_cons_left (w : List α) {i j : ℕ} (hi : i < w.length) (hij : i < j) :
    subword w i j = w[i]'hi :: subword w (i + 1) j := by
  have h1 : subword w i (i + 1) = [w[i]'hi] := by
    rw [subword_succ_right w (le_refl i) hi, subword_self, List.nil_append]
  rw [← subword_append_subword w (Nat.le_succ i) hij, h1]
  rfl

/-- Running `A` on `subword w i k` composes through any intermediate `j` with `i ≤ j ≤ k`. -/
theorem evalFrom_subword_append (A : RS59DFA Q α) (w : List α) (q : Q) {i j k : ℕ}
    (hij : i ≤ j) (hjk : j ≤ k) :
    A.evalFrom q (subword w i k) = A.evalFrom (A.evalFrom q (subword w i j)) (subword w j k) := by
  rw [← subword_append_subword w hij hjk, RS59DFA.evalFrom_append]

/-- Invariance of `suffixBit` along `A.evalFrom q (subword w i j)`. -/
theorem suffixBit_evalFrom_subword (A : RS59DFA Q α) (w : List α) (q : Q) {i j : ℕ}
    (hij : i ≤ j) :
    suffixBit A w j (A.evalFrom q (subword w i j)) = suffixBit A w i q := by
  unfold suffixBit
  rw [← RS59DFA.evalFrom_append, subword_append_drop w hij]

/-- One-step suffix-verdict recurrence `β_{w, i+1}(δ(q, w[i])) = β_{w, i}(q)`. -/
theorem suffixBit_step (A : RS59DFA Q α) (w : List α) (q : Q) {i : ℕ} (hi : i < w.length) :
    suffixBit A w (i + 1) (A.step q (w[i]'hi)) = suffixBit A w i q := by
  unfold suffixBit
  rw [List.drop_eq_getElem_cons hi, RS59DFA.evalFrom_cons]

end Subwords

/-! ## Section 2: Past-Suffix State Sets `Q̃_i`, `Q̃_{i, j}`, and `Q̃'_j` -/

section PastStates

variable {Q α : Type} [DecidableEq Q]

/-- Set `Q̃_i = {δ*(q_s, w[r..i)) | r < i}` of states reached at position `i` by past suffixes. -/
def pastStates (A : RS59DFA Q α) (w : List α) (i : ℕ) : Finset Q :=
  (Finset.range i).image (fun r => A.evalFrom A.start (subword w r i))

/-- Set `Q̃_{i, j} = {δ*(q, w[i..j)) | q ∈ Q̃_i}` obtained by running stored past states from `i`
up to `j`. -/
def advPastStates (A : RS59DFA Q α) (w : List α) (i j : ℕ) : Finset Q :=
  (pastStates A w i).image (fun q => A.evalFrom q (subword w i j))

/-- Expanded past-state profile `Q̃'_j` (Section 3.3): `Q̃_{i, j} ∪ {δ*(q_s, w[i..j))}` when
`j < i'`, and `Q̃_{i, j}` when `i' ≤ j`. -/
def expPastStates (A : RS59DFA Q α) (w : List α) (i i' j : ℕ) : Finset Q :=
  if j < i' then
    insert (A.evalFrom A.start (subword w i j)) (advPastStates A w i j)
  else
    advPastStates A w i j

/-- At position `0`, there are no past suffixes (`Q̃_0 = ∅`). -/
@[simp] theorem pastStates_zero (A : RS59DFA Q α) (w : List α) :
    pastStates A w 0 = ∅ := by
  simp [pastStates]

/-- At `j = i`, `Q̃_{i, i} = Q̃_i`. -/
@[simp] theorem advPastStates_self (A : RS59DFA Q α) (w : List α) (i : ℕ) :
    advPastStates A w i i = pastStates A w i := by
  simp [advPastStates]

/-- At `i = 0`, `Q̃_{0, j} = ∅`. -/
@[simp] theorem advPastStates_zero (A : RS59DFA Q α) (w : List α) (j : ℕ) :
    advPastStates A w 0 j = ∅ := by
  simp [advPastStates]

/-- One-step update of `pastStates`: `Q̃_{i+1} = δ(Q̃_i ∪ {q_s}, w[i])`. -/
theorem pastStates_succ (A : RS59DFA Q α) (w : List α) {i : ℕ} (hi : i < w.length) :
    pastStates A w (i + 1) = (insert A.start (pastStates A w i)).image (fun q => A.step q (w[i]'hi)) := by
  ext s
  simp only [pastStates, Finset.mem_image, Finset.mem_range, Finset.mem_insert]
  constructor
  · rintro ⟨r, hr, rfl⟩
    by_cases hri : r = i
    · subst hri
      refine ⟨A.start, Or.inl rfl, ?_⟩
      rw [subword_succ_right w (le_refl r) hi, subword_self, List.nil_append]
      rfl
    · have hlt : r < i := by omega
      refine ⟨A.evalFrom A.start (subword w r i), Or.inr ⟨r, hlt, rfl⟩, ?_⟩
      rw [subword_succ_right w (le_of_lt hlt) hi, RS59DFA.evalFrom_append]
      rfl
  · rintro ⟨q, rfl | ⟨r, hr, rfl⟩, rfl⟩
    · refine ⟨i, Nat.lt_succ_self i, ?_⟩
      rw [subword_succ_right w (le_refl i) hi, subword_self, List.nil_append]
      rfl
    · refine ⟨r, Nat.lt_succ_of_lt hr, ?_⟩
      rw [subword_succ_right w (le_of_lt hr) hi, RS59DFA.evalFrom_append]
      rfl

/-- Shifting the left index of `advPastStates` from `i` to `i + 1` adds the current suffix state
`δ*(q_s, w[i..j))` for every `j ≥ i + 1`. -/
theorem advPastStates_succ_left (A : RS59DFA Q α) (w : List α) {i j : ℕ}
    (hi : i < w.length) (hij : i + 1 ≤ j) :
    advPastStates A w (i + 1) j =
      insert (A.evalFrom A.start (subword w i j)) (advPastStates A w i j) := by
  ext s
  simp only [advPastStates, pastStates_succ A w hi, Finset.mem_image, Finset.mem_insert]
  constructor
  · rintro ⟨q₁, ⟨q₀, rfl | hq₀, rfl⟩, rfl⟩
    · left
      rw [subword_cons_left w hi (by omega), RS59DFA.evalFrom_cons]
    · right
      refine ⟨q₀, hq₀, ?_⟩
      rw [subword_cons_left w hi (by omega), RS59DFA.evalFrom_cons]
  · rintro (rfl | ⟨q₀, hq₀, rfl⟩)
    · refine ⟨A.step A.start (w[i]'hi), ⟨A.start, Or.inl rfl, rfl⟩, ?_⟩
      rw [subword_cons_left w hi (by omega), RS59DFA.evalFrom_cons]
    · refine ⟨A.step q₀ (w[i]'hi), ⟨q₀, Or.inr hq₀, rfl⟩, ?_⟩
      rw [subword_cons_left w hi (by omega), RS59DFA.evalFrom_cons]

/-- Advancing the right index of `advPastStates` from `j` to `j + 1` applies `A.step · w[j]`. -/
theorem advPastStates_succ_right (A : RS59DFA Q α) (w : List α) {i j : ℕ}
    (hij : i ≤ j) (hj : j < w.length) :
    advPastStates A w i (j + 1) = (advPastStates A w i j).image (fun q => A.step q (w[j]'hj)) := by
  ext s
  simp only [advPastStates, Finset.mem_image]
  constructor
  · rintro ⟨q₀, hq₀, rfl⟩
    refine ⟨A.evalFrom q₀ (subword w i j), ⟨q₀, hq₀, rfl⟩, ?_⟩
    rw [subword_succ_right w hij hj, RS59DFA.evalFrom_append]
    rfl
  · rintro ⟨q₁, ⟨q₀, hq₀, rfl⟩, rfl⟩
    refine ⟨q₀, hq₀, ?_⟩
    rw [subword_succ_right w hij hj, RS59DFA.evalFrom_append]
    rfl

/-- Forward transport of membership in `advPastStates`: if `q ∈ Q̃_{i, j}` and `i ≤ j ≤ k`, then
`δ*(q, w[j..k)) ∈ Q̃_{i, k}`. -/
theorem mem_advPastStates_mono (A : RS59DFA Q α) (w : List α) {i j k : ℕ} {q : Q}
    (hij : i ≤ j) (hjk : j ≤ k) (hq : q ∈ advPastStates A w i j) :
    A.evalFrom q (subword w j k) ∈ advPastStates A w i k := by
  simp only [advPastStates, Finset.mem_image] at hq ⊢
  rcases hq with ⟨q₀, hq₀, rfl⟩
  exact ⟨q₀, hq₀, evalFrom_subword_append A w q₀ hij hjk⟩

/-- When the current-suffix state at `i'` already merges into `Q̃_{i, i'}`, `Q̃_{i+1, j} = Q̃_{i, j}`
for all `j ≥ max (i + 1) i'`. -/
theorem advPastStates_succ_left_eq_of_mem (A : RS59DFA Q α) (w : List α) {i i' j : ℕ}
    (hi : i < w.length) (hij : i + 1 ≤ j) (hii' : i ≤ i') (hi'j : i' ≤ j)
    (hmem : A.evalFrom A.start (subword w i i') ∈ advPastStates A w i i') :
    advPastStates A w (i + 1) j = advPastStates A w i j := by
  rw [advPastStates_succ_left A w hi hij]
  apply Finset.insert_eq_of_mem
  have hm := mem_advPastStates_mono A w hii' hi'j hmem
  rwa [← evalFrom_subword_append A w A.start hii' hi'j] at hm

end PastStates

/-! ## Section 3: Antitone Head-Profile Combinatorics -/

/-- Cardinality of the initial segment `{h : Fin (n + 1) | h.val < m}` equals `m` for `m ≤ n + 1`. -/
theorem card_filter_fin_lt (n m : ℕ) (hm : m ≤ n + 1) :
    (Finset.univ.filter (fun h : Fin (n + 1) => h.val < m)).card = m := by
  have hbij :
      Finset.univ.filter (fun h : Fin (n + 1) => h.val < m) =
        (Finset.range m).attach.image (fun x => ⟨x.1, Nat.lt_of_lt_of_le (Finset.mem_range.mp x.2) hm⟩) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
    constructor
    · intro hlt
      exact ⟨h.val, hlt, Fin.ext rfl⟩
    · rintro ⟨x, hx, hEq⟩
      rw [← hEq]
      exact hx
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro x y hxy
    exact Subtype.ext (congrArg Fin.val hxy)

/-- **Downward-Closed Counting Characterization (`antitone_filter_gt_iff`):**
For any antitone head profile `ps : Fin (n + 1) → ℕ`, if exactly `m` heads lie strictly past `j`,
then those heads are precisely `0, 1, ..., m - 1`. -/
theorem antitone_filter_gt_iff {n : ℕ} {ps : Fin (n + 1) → ℕ} (hanti : Antitone ps)
    {j m : ℕ} (hcard : (Finset.univ.filter (fun h : Fin (n + 1) => j < ps h)).card = m) :
    ∀ h : Fin (n + 1), j < ps h ↔ h.val < m := by
  set S := Finset.univ.filter (fun h : Fin (n + 1) => j < ps h)
  set T := Finset.univ.filter (fun h : Fin (n + 1) => h.val < m)
  have hm : m ≤ n + 1 := by
    rw [← hcard]
    calc
      S.card ≤ (Finset.univ : Finset (Fin (n + 1))).card := Finset.card_filter_le _ _
      _ = n + 1 := by simp
  have hTcard : T.card = m := card_filter_fin_lt n m hm
  have hST : S = T := by
    by_cases hsub : S ⊆ T
    · exact Finset.eq_of_subset_of_card_le hsub (by omega)
    · have hTsub : T ⊆ S := by
        rw [Finset.not_subset] at hsub
        rcases hsub with ⟨x, hxS, hxT⟩
        intro y hyT
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hxS ⊢
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hxT hyT
        have hyx : y ≤ x := Fin.le_def.mpr (by omega)
        exact lt_of_lt_of_le hxS (hanti hyx)
      exact (Finset.eq_of_subset_of_card_le hTsub (by omega)).symm
  intro h
  have hmem : h ∈ S ↔ h ∈ T := by rw [hST]
  simpa [S, T] using hmem

/-- Corollary: for antitone `ps` with `ps n = i` and `m ≤ n` heads strictly past `i`, heads `< m`
are strictly past `i` and heads `≥ m` sit at exact position `i`. -/
theorem antitone_pos_eq_of_card {n : ℕ} {ps : Fin (n + 1) → ℕ} (hanti : Antitone ps)
    {i m : ℕ} (hlast : ps ⟨n, Nat.lt_succ_self n⟩ = i)
    (hcard : (Finset.univ.filter (fun h : Fin (n + 1) => i < ps h)).card = m) :
    (∀ h : Fin (n + 1), h.val < m → i < ps h) ∧
    (∀ h : Fin (n + 1), m ≤ h.val → ps h = i) := by
  have hiff := antitone_filter_gt_iff hanti hcard
  refine ⟨fun h hlt => (hiff h).mpr hlt, fun h hge => ?_⟩
  have hle : ps h ≤ i := by
    have hnot : ¬ (i < ps h) := fun hgt => by
      have := (hiff h).mp hgt
      omega
    omega
  have hge_i : i ≤ ps h := by
    rw [← hlast]
    exact hanti (Fin.le_def.mpr (Nat.lt_succ_iff.mp h.isLt))
  omega

/-! ## Section 4: The `(|Q| + 1)`-Head All-Suffix `mh-1DFT` `allSuffixMH1DFT` (Figure 4) -/

/-- State space `Q̃ = (((Q × {0, 1}) ∪ {⊥})^|Q| × Q) ∪ {q̃_f}` of the all-suffix matching
transducer `Ã_L` (Section 3.2). -/
inductive AllSuffixState (Q : Type) where
  -- Designated accepting state `q̃_f`.
  | accept
  -- Running state `(qbs, q)` storing tracked past-suffix `(state, verdict)` entries and current `q`.
  | running (qbs : Q → Option (Q × Bool)) (cur : Q)

/-- Equivalence between `AllSuffixState Q` and `Option ((Q → Option (Q × Bool)) × Q)` witnessing
finiteness. -/
def allSuffixStateEquiv (Q : Type) :
    AllSuffixState Q ≃ Option ((Q → Option (Q × Bool)) × Q) where
  toFun
    | .accept => none
    | .running qbs q => some (qbs, q)
  invFun
    | none => .accept
    | some (qbs, q) => .running qbs q
  left_inv := fun s => by cases s <;> rfl
  right_inv := fun o => by cases o <;> rfl

instance instDecidableEqAllSuffixState {Q : Type} [Fintype Q] [DecidableEq Q] :
    DecidableEq (AllSuffixState Q) :=
  fun a b => decidable_of_iff (allSuffixStateEquiv Q a = allSuffixStateEquiv Q b)
    (allSuffixStateEquiv Q).injective.eq_iff

instance instFintypeAllSuffixState {Q : Type} [Fintype Q] [DecidableEq Q] :
    Fintype (AllSuffixState Q) :=
  Fintype.ofEquiv _ (allSuffixStateEquiv Q).symm

section AllSuffixTransducer

variable {Q α : Type} [Fintype Q] [DecidableEq Q]

/-- Set `D := {q_j | qbs q_j ≠ none}` of currently stored past states (Figure 4, Line 2). -/
def domSet (qbs : Q → Option (Q × Bool)) : Finset Q :=
  Finset.univ.filter (fun qj => (qbs qj).isSome)

/-- Set `D' := {q_{j'} | ∃ q_j, β. qbs q_j = some (q_{j'}, β)}` of advanced stored states
(Figure 4, Line 2). -/
def imgSet (qbs : Q → Option (Q × Bool)) : Finset Q :=
  Finset.univ.filter (fun qj' => ∃ qj : Q, ∃ β : Bool, qbs qj = some (qj', β))

/-- `0`-indexed head index `k' := |D'|` for the current suffix (paper's 1-indexed `|D'| + 1`). -/
def kPrimeIdx (qbs : Q → Option (Q × Bool)) : Fin (Fintype.card Q + 1) :=
  ⟨(imgSet qbs).card, Nat.lt_succ_of_le (Finset.card_le_univ _)⟩

/-- `0`-indexed last head `n = |Q|` sitting at the current suffix position `i`
(paper's 1-indexed `n + 1`). -/
def lastHead : Fin (Fintype.card Q + 1) :=
  ⟨Fintype.card Q, Nat.lt_succ_self _⟩

/-- Threshold index `k̃ := |D| + (q_s ∉ D)` (`0`-indexed) of heads advancing when a verdict `b`
is determined (Figure 4, Line 13). -/
def kTilde (A : RS59DFA Q α) (qbs : Q → Option (Q × Bool)) : ℕ :=
  (domSet qbs).card + if A.start ∈ domSet qbs then 0 else 1

/-- `kTilde A qbs` equals `|insert A.start (domSet qbs)|`. -/
theorem kTilde_eq_card_insert (A : RS59DFA Q α) (qbs : Q → Option (Q × Bool)) :
    kTilde A qbs = (insert A.start (domSet qbs)).card := by
  unfold kTilde
  by_cases h : A.start ∈ domSet qbs
  · simp [h, Finset.insert_eq_of_mem h]
  · simp [h, Finset.card_insert_of_notMem h]

/-- `kTilde A qbs ≤ |Q|`, so the last head `lastHead` always satisfies `kTilde A qbs ≤ lastHead`. -/
theorem kTilde_le_card (A : RS59DFA Q α) (qbs : Q → Option (Q × Bool)) :
    kTilde A qbs ≤ Fintype.card Q := by
  rw [kTilde_eq_card_insert]
  exact Finset.card_le_univ _

/-- `|imgSet qbs| ≤ |domSet qbs|` since `imgSet` is the image of `domSet` under the first entry. -/
theorem imgSet_card_le_domSet_card (qbs : Q → Option (Q × Bool)) :
    (imgSet qbs).card ≤ (domSet qbs).card := by
  have hsub : imgSet qbs ⊆ (domSet qbs).image
      (fun qj => match qbs qj with | some p => p.1 | none => qj) := by
    intro qj' hmem
    simp only [imgSet, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    rcases hmem with ⟨qj, β, hqbs⟩
    simp only [Finset.mem_image, domSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨qj, by simp [hqbs], by simp [hqbs]⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

/-- Lines 4–6 of Figure 4: determines verdict `b ∈ Option Bool` if head `k'` sees `⊣` or if `q`
matches a stored advanced state in `qbs` (using canonical order-independent Boolean lookup). -/
def computeBit (A : RS59DFA Q α) (qbs : Q → Option (Q × Bool)) (q : Q)
    (es : Fin (Fintype.card Q + 1) → Option α) : Option Bool :=
  if (es (kPrimeIdx qbs)).isNone then
    some (A.accept q)
  else if ∃ qj : Q, ∃ β : Bool, qbs qj = some (q, β) then
    some (decide (∃ qj : Q, qbs qj = some (q, true)))
  else
    none

/-- Lines 9–11 of Figure 4: canonical deterministic merge constructing `qbs'` after verdict `b`
is produced on symbol `a = es_{n+1}` (giving priority to `q_s`, then taking canonical Boolean
disjunction over colliding `q_j ∈ D`; order-independent whenever colliding verdicts agree). -/
def mergeQbs (A : RS59DFA Q α) (qbs : Q → Option (Q × Bool)) (a : α) (b : Bool) :
    Q → Option (Q × Bool) :=
  fun qj' =>
    if A.step A.start a = qj' then
      some (qj', b)
    else if ∃ qj : Q, ∃ q1 : Q, ∃ β : Bool, qbs qj = some (q1, β) ∧ A.step qj a = qj' then
      some (qj', decide (∃ qj : Q, ∃ q1 : Q, qbs qj = some (q1, true) ∧ A.step qj a = qj'))
    else
      none

/-- Order-independence of `mergeQbs`: if `b = target (A.step A.start a)` and every stored entry
`qbs qj = some (_, β)` has `β = target (A.step qj a)`, then `mergeQbs A qbs a b qj'` depends
only on `target qj'` and membership in `(insert A.start (domSet qbs)).image (A.step · a)`. -/
theorem mergeQbs_eq_of_consistent (A : RS59DFA Q α) (qbs : Q → Option (Q × Bool)) (a : α)
    (b : Bool) (target : Q → Bool)
    (hb : b = target (A.step A.start a))
    (hcons : ∀ qj q1 β, qbs qj = some (q1, β) → β = target (A.step qj a)) (qj' : Q) :
    mergeQbs A qbs a b qj' =
      if qj' ∈ (insert A.start (domSet qbs)).image (fun q => A.step q a) then
        some (qj', target qj')
      else
        none := by
  unfold mergeQbs
  by_cases hs : A.step A.start a = qj'
  · have hmem : qj' ∈ (insert A.start (domSet qbs)).image (fun q => A.step q a) := by
      simp only [Finset.mem_image, Finset.mem_insert]
      exact ⟨A.start, Or.inl rfl, hs⟩
    simp only [hs, ↓reduceIte, hmem, hb]
  · simp only [hs, ↓reduceIte]
    by_cases hex : ∃ qj q1 β, qbs qj = some (q1, β) ∧ A.step qj a = qj'
    · rcases hex with ⟨qj₀, q1₀, β₀, hq₀, hst₀⟩
      have hmem : qj' ∈ (insert A.start (domSet qbs)).image (fun q => A.step q a) := by
        simp only [Finset.mem_image, Finset.mem_insert, domSet, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨qj₀, Or.inr (by simp [hq₀]), hst₀⟩
      have hbit : decide (∃ qj q1, qbs qj = some (q1, true) ∧ A.step qj a = qj') = target qj' := by
        cases ht : target qj' with
        | true =>
            rw [decide_eq_true_eq]
            have hβ : β₀ = true := by rw [hcons qj₀ q1₀ β₀ hq₀, hst₀, ht]
            subst hβ
            exact ⟨qj₀, q1₀, hq₀, hst₀⟩
        | false =>
            rw [decide_eq_false_iff_not]
            rintro ⟨qj, q1, hq, hst⟩
            have hβ := hcons qj q1 true hq
            rw [hst, ht] at hβ
            cases hβ
      have hex_p : ∃ qj q1 β, qbs qj = some (q1, β) ∧ A.step qj a = qj' :=
        ⟨qj₀, q1₀, β₀, hq₀, hst₀⟩
      simp only [hmem, ↓reduceIte, hex_p, hbit]
    · have hnot : qj' ∉ (insert A.start (domSet qbs)).image (fun q => A.step q a) := by
        simp only [Finset.mem_image, Finset.mem_insert, domSet, Finset.mem_filter,
          Finset.mem_univ, true_and]
        rintro ⟨qj, rfl | hdom, hst⟩
        · exact hs hst
        · cases hq : qbs qj with
          | none => simp [hq] at hdom
          | some p => exact hex ⟨qj, p.1, p.2, hq, hst⟩
      simp only [hex, ↓reduceIte, hnot]

/-- Lines 16–17 of Figure 4: advances every stored advanced state in `qbs` by one step on `a`. -/
def advanceQbs (A : RS59DFA Q α) (qbs : Q → Option (Q × Bool)) (a : α) :
    Q → Option (Q × Bool) :=
  fun qj => (qbs qj).map (fun p => (A.step p.1 a, p.2))

/-- `domSet` is unchanged by `advanceQbs`. -/
theorem domSet_advanceQbs (A : RS59DFA Q α) (qbs : Q → Option (Q × Bool)) (a : α) :
    domSet (advanceQbs A qbs a) = domSet qbs := by
  let _ : DecidableEq Q := inferInstance
  ext qj
  simp [domSet, advanceQbs]

/-- `imgSet` of `advanceQbs A qbs a` is the image of `imgSet qbs` under `A.step · a`. -/
theorem imgSet_advanceQbs (A : RS59DFA Q α) (qbs : Q → Option (Q × Bool)) (a : α) :
    imgSet (advanceQbs A qbs a) = (imgSet qbs).image (fun q => A.step q a) := by
  ext s
  simp only [imgSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · rintro ⟨qj, β, hmap⟩
    unfold advanceQbs at hmap
    cases hq : qbs qj with
    | none => simp [hq] at hmap
    | some p =>
        simp only [hq, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
        rcases hmap with ⟨h1, h2⟩
        exact ⟨p.1, ⟨qj, p.2, hq⟩, h1⟩
  · rintro ⟨q1, ⟨qj, β, hq⟩, rfl⟩
    exact ⟨qj, β, by simp [advanceQbs, hq]⟩

/-- Transition function `δ̃` of the all-suffix matching transducer `Ã_L` (Figure 4), incorporating:
1. Canonical deterministic merge `mergeQbs`;
2. Corrected `else`-branch return placement;
3. Global Definition 2 boundary guard `ms_h := decide (k̃ ≤ h.val ∧ (es h).isSome)`. -/
def allSuffixStep (A : RS59DFA Q α) (s : AllSuffixState Q)
    (es : Fin (Fintype.card Q + 1) → Option α) :
    Option (AllSuffixState Q × List Bool × (Fin (Fintype.card Q + 1) → Bool)) :=
  match s with
  | .accept => none
  | .running qbs q =>
      match computeBit A qbs q es with
      | some b =>
          match es lastHead with
          | none => some (.accept, [b], fun _ => false)
          | some a =>
              let kt := kTilde A qbs
              some (.running (mergeQbs A qbs a b) A.start, [b],
                fun h => decide (kt ≤ h.val ∧ (es h).isSome))
      | none =>
          match es (kPrimeIdx qbs) with
          | none => none
          | some a =>
              some (.running (advanceQbs A qbs a) (A.step q a), [],
                fun h => decide (h = kPrimeIdx qbs))

/-- If `computeBit A qbs q es = none`, then head `k'` is not at `⊣` and `q ∉ imgSet qbs`. -/
theorem computeBit_eq_none_iff (A : RS59DFA Q α) (qbs : Q → Option (Q × Bool)) (q : Q)
    (es : Fin (Fintype.card Q + 1) → Option α) :
    computeBit A qbs q es = none ↔
      (es (kPrimeIdx qbs)).isSome = true ∧ q ∉ imgSet qbs := by
  unfold computeBit imgSet
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases he : es (kPrimeIdx qbs) with
  | none => simp
  | some a =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Option.isSome_some, true_and]
      by_cases hex : ∃ qj : Q, ∃ β : Bool, qbs qj = some (q, β)
      · simp only [hex, ↓reduceIte, not_true_eq_false, iff_false]
        intro h; cases h
      · simp only [hex, ↓reduceIte, not_false_eq_true]

/-- The `(|Q| + 1)`-head all-suffix regular matching `mh-1DFT` `Ã_L` (Section 3.2, Figure 4)
with globally verified Definition 2 axioms. -/
def allSuffixMH1DFT (A : RS59DFA Q α) :
    MH1DFT (AllSuffixState Q) α Bool (Fintype.card Q + 1) where
  start := .running (fun _ => none) A.start
  accept := fun s =>
    match s with
    | .accept => true
    | .running _ _ => false
  step := allSuffixStep A
  accept_no_step := by
    intro s es hs
    cases s with
    | accept => rfl
    | running _ _ => cases hs
  endmarker_no_adv := by
    intro s es s' out ms hst h hh
    cases s with
    | accept => cases hst
    | running qbs q =>
        unfold allSuffixStep at hst
        dsimp only at hst
        cases hcb : computeBit A qbs q es with
        | some b =>
            rw [hcb] at hst
            dsimp only at hst
            cases hlast : es lastHead with
            | none =>
                rw [hlast] at hst
                cases hst
                rfl
            | some a =>
                rw [hlast] at hst
                cases hst
                simp [hh]
        | none =>
            rw [hcb] at hst
            dsimp only at hst
            cases hk : es (kPrimeIdx qbs) with
            | none => rw [hk] at hst; cases hst
            | some a =>
                rw [hk] at hst
                cases hst
                have hne : h ≠ kPrimeIdx qbs := by
                  intro heq
                  subst heq
                  rw [hk] at hh
                  cases hh
                simp [hne]
  no_adv_implies_accept := by
    intro s es s' out ms hst hall
    cases s with
    | accept => cases hst
    | running qbs q =>
        unfold allSuffixStep at hst
        dsimp only at hst
        cases hcb : computeBit A qbs q es with
        | some b =>
            rw [hcb] at hst
            dsimp only at hst
            cases hlast : es lastHead with
            | none =>
                rw [hlast] at hst
                cases hst
                rfl
            | some a =>
                rw [hlast] at hst
                cases hst
                have hlast_f := hall lastHead
                have hle : kTilde A qbs ≤ (lastHead : Fin (Fintype.card Q + 1)).val :=
                  kTilde_le_card A qbs
                simp [hlast, hle] at hlast_f
        | none =>
            rw [hcb] at hst
            dsimp only at hst
            cases hk : es (kPrimeIdx qbs) with
            | none => rw [hk] at hst; cases hst
            | some a =>
                rw [hk] at hst
                cases hst
                have hk_f := hall (kPrimeIdx qbs)
                simp at hk_f

/-- `allSuffixMH1DFT A` is a total `mh-1DFT` (defined on every non-accepting state and input
symbol tuple). -/
theorem allSuffixMH1DFT_isTotal (A : RS59DFA Q α) :
    (allSuffixMH1DFT A).IsTotal := by
  intro s es hs
  cases s with
  | accept => cases hs
  | running qbs q =>
      change (allSuffixStep A (.running qbs q) es).isSome = true
      unfold allSuffixStep
      dsimp only
      cases hcb : computeBit A qbs q es with
      | some b =>
          dsimp only
          cases es lastHead <;> rfl
      | none =>
          have hsome := ((computeBit_eq_none_iff A qbs q es).mp hcb).1
          dsimp only
          cases he : es (kPrimeIdx qbs) with
          | none => simp [he] at hsome
          | some a => rfl

/-- On any running state with `(es lastHead).isSome = true`, `allSuffixStep` returns a non-accepting
running state, emits at most `1` Boolean symbol, and strictly advances at least one head. -/
theorem allSuffixStep_of_last_isSome (A : RS59DFA Q α) (qbs : Q → Option (Q × Bool)) (q : Q)
    (es : Fin (Fintype.card Q + 1) → Option α) (hlast : (es lastHead).isSome = true) :
    ∃ (qbs' : Q → Option (Q × Bool)) (q' : Q) (out : List Bool)
      (ms : Fin (Fintype.card Q + 1) → Bool),
      allSuffixStep A (.running qbs q) es = some (.running qbs' q', out, ms) ∧
      out.length ≤ 1 ∧
      ∃ h : Fin (Fintype.card Q + 1), ms h = true := by
  unfold allSuffixStep
  dsimp only
  cases hcb : computeBit A qbs q es with
  | some b =>
      dsimp only
      cases hl : es lastHead with
      | none => simp [hl] at hlast
      | some a =>
          refine ⟨mergeQbs A qbs a b, A.start, [b],
            fun h => decide (kTilde A qbs ≤ h.val ∧ (es h).isSome), rfl, le_refl 1,
            lastHead, ?_⟩
          simp only [decide_eq_true_eq, hl, Option.isSome_some, and_true]
          exact kTilde_le_card A qbs
  | none =>
      have hsome := ((computeBit_eq_none_iff A qbs q es).mp hcb).1
      dsimp only
      cases hk : es (kPrimeIdx qbs) with
      | none => simp [hk] at hsome
      | some a =>
          exact ⟨advanceQbs A qbs a, A.step q a, [],
            fun h => decide (h = kPrimeIdx qbs), rfl, Nat.zero_le 1,
            kPrimeIdx qbs, by simp⟩

/-! ## Section 5: 8-Conjunct Invariant `I` (`c0` and `c1..c8`), Lemmas 5–6, and Theorem 7 -/

/-- The 8-conjunct configuration invariant `I` of Raszyk–Basin–Traytel (2019), Section 3.3:
- `(c0)` on accepting state `q̃_f`: `c.out = t_L(w)`;
- `(c1..c8)` on running state `(qbs, q)` with `i = ps_{n+1}` and `i' = ps_{k'}`:
  exact prefix output (`c1`), stored advanced states and suffix verdicts (`c2`), current suffix
  state (`c3`), stored domain `D = Q̃_i` (`c4`), advanced image `D' = Q̃_{i, i'}` (`c5`), strict
  expansion on `[i..i')` (`c6`), monotone head ordering `ps_{n+1} ≤ ... ≤ ps_1` (`c7`), and
  head-count profile `|{h | ps_h > j}| = |Q̃'_j|` for all `j ∈ [i..|w|)` (`c8`). -/
def AllSuffixInv (A : RS59DFA Q α) (w : List α)
    (c : MH1DFT.Config (AllSuffixState Q) Bool (Fintype.card Q + 1)) : Prop :=
  match c.state with
  | .accept => c.out = allSuffixMatch A w
  | .running qbs q =>
      let i := c.pos lastHead
      let i' := c.pos (kPrimeIdx qbs)
      (c.out.length = i ∧
        ∀ j (hj : j < c.out.length), c.out[j]'hj = A.acceptsBool (w.drop j)) ∧
      (∀ qj qj' β, qbs qj = some (qj', β) →
        qj' = A.evalFrom qj (subword w i i') ∧ β = suffixBit A w i qj) ∧
      q = A.evalFrom A.start (subword w i i') ∧
      domSet qbs = pastStates A w i ∧
      imgSet qbs = advPastStates A w i i' ∧
      (∀ j, i ≤ j → j < i' → advPastStates A w i j ⊂ expPastStates A w i i' j) ∧
      Antitone c.pos ∧
      (∀ j, i ≤ j → j < w.length →
        (Finset.univ.filter (fun h : Fin (Fintype.card Q + 1) => j < c.pos h)).card =
          (expPastStates A w i i' j).card)

/-- **Lemma 5 (Initial Invariant):** for every word `w`, the initial configuration of `Ã_L`
satisfies `AllSuffixInv`. -/
theorem lemma5_initial_invariant (A : RS59DFA Q α) (w : List α) :
    AllSuffixInv A w (allSuffixMH1DFT A).initCfg := by
  unfold AllSuffixInv MH1DFT.initCfg allSuffixMH1DFT
  dsimp only
  have hdom : domSet (fun _ : Q => (none : Option (Q × Bool))) = ∅ := by
    ext q; simp [domSet]
  have himg : imgSet (fun _ : Q => (none : Option (Q × Bool))) = ∅ := by
    ext q; simp [imgSet]
  refine ⟨⟨rfl, fun j hj => by simp at hj⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro qj qj' β h; cases h
  · simp
  · simpa using hdom
  · simpa using himg
  · intro j h1 h2; omega
  · intro h₁ h₂ _; exact le_refl 0
  · intro j _ _
    simp [expPastStates]

/-- Fact `(f1)` in the proof of Lemma 6: whenever `computeBit A qbs q (tapeVec w ps) = some b`
under invariant `I`, `b = A.acceptsBool (w.drop i)`. -/
theorem lemma6_fact1 (A : RS59DFA Q α) (w : List α)
    {o : List Bool} {qbs : Q → Option (Q × Bool)} {q : Q}
    {ps : Fin (Fintype.card Q + 1) → ℕ} {b : Bool}
    (hv : MH1DFT.ValidPos w ⟨o, AllSuffixState.running qbs q, ps⟩)
    (hinv : AllSuffixInv A w ⟨o, AllSuffixState.running qbs q, ps⟩)
    (hcb : computeBit A qbs q (MH1DFT.tapeVec w ps) = some b) :
    b = A.acceptsBool (w.drop (ps lastHead)) := by
  dsimp only [AllSuffixInv] at hinv
  rcases hinv with ⟨_, hc2, hc3, _, _, _, hc7, _⟩
  have hii' : ps lastHead ≤ ps (kPrimeIdx qbs) :=
    hc7 (Fin.le_def.mpr (Nat.lt_succ_iff.mp (kPrimeIdx qbs).isLt))
  unfold computeBit at hcb
  cases hnone : (MH1DFT.tapeVec w ps (kPrimeIdx qbs)).isNone with
  | true =>
      simp only [hnone, ↓reduceIte, Option.some.injEq] at hcb
      subst hcb
      have hi'_eq : ps (kPrimeIdx qbs) = w.length := by
        have hle : ps (kPrimeIdx qbs) ≤ w.length := hv (kPrimeIdx qbs)
        have hge : w.length ≤ ps (kPrimeIdx qbs) := by
          unfold MH1DFT.tapeVec at hnone
          rw [Option.isNone_iff_eq_none, List.getElem?_eq_none_iff] at hnone
          exact hnone
        omega
      have hsub : subword w (ps lastHead) w.length = w.drop (ps lastHead) := by
        have h := subword_append_drop w (hv lastHead)
        rw [List.drop_length, List.append_nil] at h
        exact h
      rw [hc3, hi'_eq, hsub]
      rfl
  | false =>
      simp only [hnone, Bool.false_eq_true, ↓reduceIte] at hcb
      by_cases hex : ∃ qj : Q, ∃ β : Bool, qbs qj = some (q, β)
      · simp only [hex, ↓reduceIte, Option.some.injEq] at hcb
        rcases hex with ⟨qj₀, β₀, hq₀⟩
        have hsame : ∀ qj β, qbs qj = some (q, β) → β = A.acceptsBool (w.drop (ps lastHead)) := by
          intro qj β hq
          obtain ⟨hq_eq, hβ_eq⟩ := hc2 qj q β hq
          rw [hβ_eq, ← suffixBit_evalFrom_subword A w qj hii', ← hq_eq, hc3,
            suffixBit_evalFrom_subword A w A.start hii', suffixBit_start]
        rw [← hcb]
        cases hval : A.acceptsBool (w.drop (ps lastHead)) with
        | true =>
            rw [decide_eq_true_eq]
            have hβ₀ : β₀ = true := by rw [hsame qj₀ β₀ hq₀, hval]
            subst hβ₀
            exact ⟨qj₀, hq₀⟩
        | false =>
            rw [decide_eq_false_iff_not]
            rintro ⟨qj, hq⟩
            have ht := hsame qj true hq
            rw [hval] at ht
            cases ht
      · simp only [hex, ↓reduceIte] at hcb
        cases hcb

/-- Helper: in the `b = some bv` branch with `i₁ < |w|`, `|expPastStates A w i₁ i'₁ i₁| = kTilde`. -/
theorem lemma6_exp_at_i1_card (A : RS59DFA Q α) (w : List α)
    {o : List Bool} {qbs : Q → Option (Q × Bool)} {q : Q}
    {ps : Fin (Fintype.card Q + 1) → ℕ} {b : Bool}
    (hinv : AllSuffixInv A w ⟨o, AllSuffixState.running qbs q, ps⟩)
    (hcb : computeBit A qbs q (MH1DFT.tapeVec w ps) = some b)
    (hi1_lt : ps lastHead < w.length) :
    (expPastStates A w (ps lastHead) (ps (kPrimeIdx qbs)) (ps lastHead)).card =
      kTilde A qbs := by
  dsimp only [AllSuffixInv] at hinv
  rcases hinv with ⟨_, _, hc3, hc4, hc5, _, hc7, _⟩
  rw [kTilde_eq_card_insert, hc4]
  by_cases hlt : ps lastHead < ps (kPrimeIdx qbs)
  · simp [expPastStates, hlt]
  · have hii' : ps lastHead ≤ ps (kPrimeIdx qbs) :=
      hc7 (Fin.le_def.mpr (Nat.lt_succ_iff.mp (kPrimeIdx qbs).isLt))
    have heq : ps (kPrimeIdx qbs) = ps lastHead := by omega
    have hnotnone : (MH1DFT.tapeVec w ps (kPrimeIdx qbs)).isNone = false := by
      unfold MH1DFT.tapeVec
      rw [heq, List.getElem?_eq_getElem hi1_lt]
      rfl
    unfold computeBit at hcb
    simp only [hnotnone, Bool.false_eq_true, ↓reduceIte] at hcb
    have hmem_img : q ∈ imgSet qbs := by
      by_cases hex : ∃ qj : Q, ∃ β : Bool, qbs qj = some (q, β)
      · simp only [imgSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hex
      · simp only [hex, ↓reduceIte] at hcb
        cases hcb
    have hstart_mem : A.start ∈ pastStates A w (ps lastHead) := by
      rw [hc5, heq, advPastStates_self] at hmem_img
      rw [hc3, heq, subword_self, RS59DFA.evalFrom_nil] at hmem_img
      exact hmem_img
    simp [expPastStates, heq, Finset.insert_eq_of_mem hstart_mem]

/-- Helper: in the `b = some bv` branch with `i₁ < |w|`, `expPastStates A w i₁ i'₁ j = Q̃_{i₁+1, j}`
for all `j` with `i₁ + 1 ≤ j < |w|`. -/
theorem lemma6_exp_eq_next_adv (A : RS59DFA Q α) (w : List α)
    {o : List Bool} {qbs : Q → Option (Q × Bool)} {q : Q}
    {ps : Fin (Fintype.card Q + 1) → ℕ} {b : Bool}
    (hinv : AllSuffixInv A w ⟨o, AllSuffixState.running qbs q, ps⟩)
    (hcb : computeBit A qbs q (MH1DFT.tapeVec w ps) = some b)
    (hi1_lt : ps lastHead < w.length)
    {j : ℕ} (hj_ge : ps lastHead + 1 ≤ j) (hj_lt : j < w.length) :
    expPastStates A w (ps lastHead) (ps (kPrimeIdx qbs)) j =
      advPastStates A w (ps lastHead + 1) j := by
  dsimp only [AllSuffixInv] at hinv
  rcases hinv with ⟨_, _, hc3, _, hc5, _, hc7, _⟩
  have hii' : ps lastHead ≤ ps (kPrimeIdx qbs) :=
    hc7 (Fin.le_def.mpr (Nat.lt_succ_iff.mp (kPrimeIdx qbs).isLt))
  unfold expPastStates
  by_cases hjlt : j < ps (kPrimeIdx qbs)
  · simp only [hjlt, ↓reduceIte]
    exact (advPastStates_succ_left A w hi1_lt hj_ge).symm
  · simp only [hjlt, ↓reduceIte]
    have hi'le : ps (kPrimeIdx qbs) ≤ j := by omega
    have hi'lt : ps (kPrimeIdx qbs) < w.length := lt_of_le_of_lt hi'le hj_lt
    have hnotnone : (MH1DFT.tapeVec w ps (kPrimeIdx qbs)).isNone = false := by
      unfold MH1DFT.tapeVec
      rw [List.getElem?_eq_getElem hi'lt]
      rfl
    unfold computeBit at hcb
    simp only [hnotnone, Bool.false_eq_true, ↓reduceIte] at hcb
    have hmem_img : q ∈ imgSet qbs := by
      by_cases hex : ∃ qj : Q, ∃ β : Bool, qbs qj = some (q, β)
      · simp only [imgSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hex
      · simp only [hex, ↓reduceIte] at hcb
        cases hcb
    rw [hc5, hc3] at hmem_img
    exact (advPastStates_succ_left_eq_of_mem A w hi1_lt hj_ge hii' hi'le hmem_img).symm

/-- Case 1 (`b = some bv`) of Lemma 6. -/
theorem lemma6_case_some (A : RS59DFA Q α) (w : List α)
    {o : List Bool} {qbs : Q → Option (Q × Bool)} {q : Q}
    {ps : Fin (Fintype.card Q + 1) → ℕ}
    {c₂ : MH1DFT.Config (AllSuffixState Q) Bool (Fintype.card Q + 1)}
    {b : Bool}
    (hv : MH1DFT.ValidPos w ⟨o, AllSuffixState.running qbs q, ps⟩)
    (hinv : AllSuffixInv A w ⟨o, AllSuffixState.running qbs q, ps⟩)
    (hcb : computeBit A qbs q (MH1DFT.tapeVec w ps) = some b)
    (hstep : (allSuffixMH1DFT A).stepCfg w ⟨o, AllSuffixState.running qbs q, ps⟩ = some c₂) :
    AllSuffixInv A w c₂ := by
  have hf1 : b = A.acceptsBool (w.drop (ps lastHead)) :=
    lemma6_fact1 A w hv hinv hcb
  have hinv_copy := hinv
  dsimp only [AllSuffixInv] at hinv
  rcases hinv with ⟨⟨hc1_len, hc1_get⟩, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
  unfold MH1DFT.stepCfg at hstep
  dsimp only [allSuffixMH1DFT] at hstep
  unfold allSuffixStep at hstep
  dsimp only at hstep
  rw [hcb] at hstep
  dsimp only at hstep
  cases hlast : MH1DFT.tapeVec w ps lastHead with
  | none =>
      rw [hlast] at hstep
      cases hstep
      unfold AllSuffixInv
      dsimp only
      have hi1_eq : ps lastHead = w.length := by
        have hle : ps lastHead ≤ w.length := hv lastHead
        have hge : w.length ≤ ps lastHead := by
          unfold MH1DFT.tapeVec at hlast
          exact List.getElem?_eq_none_iff.mp hlast
        omega
      apply List.ext_getElem
      · simp [hc1_len, hi1_eq]
      · intro j hj₁ hj₂
        rw [allSuffixMatch_getElem]
        by_cases hjlt : j < o.length
        · rw [List.getElem_append_left hjlt]
          exact hc1_get j hjlt
        · have hjeq : j = o.length := by simp at hj₁; omega
          subst hjeq
          rw [List.getElem_append_right (le_refl _)]
          simp [hf1, hc1_len]
  | some a =>
      rw [hlast] at hstep
      cases hstep
      have hi1_lt : ps lastHead < w.length := by
        unfold MH1DFT.tapeVec at hlast
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hlast
        cases hlast
      have ha_eq : w[ps lastHead]'hi1_lt = a := by
        unfold MH1DFT.tapeVec at hlast
        rw [List.getElem?_eq_getElem hi1_lt] at hlast
        exact Option.some.inj hlast
      set i₁ := ps lastHead
      set kt := kTilde A qbs
      set ms : Fin (Fintype.card Q + 1) → Bool :=
        fun h => decide (kt ≤ h.val ∧ (MH1DFT.tapeVec w ps h).isSome)
      set ps₂ := MH1DFT.advPos ps ms
      set qbs₂ := mergeQbs A qbs a b
      have hf3_card :
          (Finset.univ.filter (fun h : Fin (Fintype.card Q + 1) => i₁ < ps h)).card = kt := by
        rw [hc8 i₁ (le_refl i₁) hi1_lt]
        exact lemma6_exp_at_i1_card A w hinv_copy hcb hi1_lt
      have hsplit := antitone_pos_eq_of_card hc7 (i := i₁) (m := kt) rfl hf3_card
      have hps₂_eq : ∀ h : Fin (Fintype.card Q + 1),
          ps₂ h = if h.val < kt then ps h else i₁ + 1 := by
        intro h
        unfold ps₂ MH1DFT.advPos ms
        by_cases hlt : h.val < kt
        · have hnot : ¬ (kt ≤ h.val) := by omega
          simp [hlt, hnot]
        · have hge : kt ≤ h.val := by omega
          have hpos : ps h = i₁ := hsplit.2 h hge
          have hsome : (MH1DFT.tapeVec w ps h).isSome = true := by
            unfold MH1DFT.tapeVec
            rw [hpos, List.getElem?_eq_getElem hi1_lt]
            rfl
          simp [hlt, hge, hsome, hpos]
      have hf2 : ps₂ lastHead = i₁ + 1 := by
        rw [hps₂_eq lastHead]
        have hkt_le : kt ≤ Fintype.card Q := kTilde_le_card A qbs
        have hnot : ¬ ((lastHead : Fin (Fintype.card Q + 1)).val < kt) := by
          change ¬ (Fintype.card Q < kt); omega
        simp [hnot]
      have hc7' : Antitone ps₂ := by
        intro h₁ h₂ hle
        rw [hps₂_eq h₁, hps₂_eq h₂]
        by_cases h1 : h₁.val < kt <;> by_cases h2 : h₂.val < kt <;>
          simp only [h1, h2, ↓reduceIte]
        · exact hc7 hle
        · have := hsplit.1 h₁ h1; omega
        · have : h₁.val ≤ h₂.val := hle; omega
        · exact le_refl _
      have hgt_eq : ∀ j, i₁ + 1 ≤ j →
          ∀ h : Fin (Fintype.card Q + 1), (j < ps₂ h) ↔ (j < ps h) := by
        intro j hj h
        rw [hps₂_eq h]
        split_ifs with hlt
        · exact Iff.rfl
        · have hpos := hsplit.2 h (by omega)
          rw [hpos]
          omega
      have hqbs₂_spec : ∀ qj',
          qbs₂ qj' = if qj' ∈ pastStates A w (i₁ + 1) then
            some (qj', suffixBit A w (i₁ + 1) qj') else none := by
        intro qj'
        have hcons := mergeQbs_eq_of_consistent A qbs a b (suffixBit A w (i₁ + 1))
          (by rw [hf1, ← suffixBit_start, ← suffixBit_step A w A.start hi1_lt, ha_eq])
          (fun qj q1 β hq => by
            rw [(hc2 qj q1 β hq).2, ← suffixBit_step A w qj hi1_lt, ha_eq])
          qj'
        have hps_eq :
            Finset.image (fun q => A.step q a) (insert A.start (domSet qbs)) =
              pastStates A w (i₁ + 1) := by
          rw [hc4, ← ha_eq, ← pastStates_succ A w hi1_lt]
        rw [hps_eq] at hcons
        exact hcons
      have hdom₂ : domSet qbs₂ = pastStates A w (i₁ + 1) := by
        ext qj'
        simp only [domSet, Finset.mem_filter, Finset.mem_univ, true_and, hqbs₂_spec]
        split_ifs with hm <;> simp [hm]
      have himg₂ : imgSet qbs₂ = pastStates A w (i₁ + 1) := by
        ext qj'
        simp only [imgSet, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨qj, β, hq⟩
          rw [hqbs₂_spec qj] at hq
          split_ifs at hq with hm
          · cases hq; exact hm
        · intro hm
          refine ⟨qj', suffixBit A w (i₁ + 1) qj', ?_⟩
          simp [hqbs₂_spec qj', hm]
      have hf5 : ps₂ (kPrimeIdx qbs₂) = i₁ + 1 := by
        have hge : i₁ + 1 ≤ ps₂ (kPrimeIdx qbs₂) := by
          rw [← hf2]
          exact hc7' (Fin.le_def.mpr (Nat.lt_succ_iff.mp (kPrimeIdx qbs₂).isLt))
        by_cases hlt_w : i₁ + 1 < w.length
        · have hcard₂ : (Finset.univ.filter (fun h => i₁ + 1 < ps₂ h)).card = (imgSet qbs₂).card := by
            have hfilt :
                Finset.univ.filter (fun h => i₁ + 1 < ps₂ h) =
                  Finset.univ.filter (fun h => i₁ + 1 < ps h) := by
              ext h; simp [hgt_eq (i₁ + 1) (le_refl _) h]
            rw [hfilt, hc8 (i₁ + 1) (Nat.le_succ i₁) hlt_w,
              lemma6_exp_eq_next_adv A w hinv_copy hcb hi1_lt (le_refl _) hlt_w,
              advPastStates_self, himg₂]
          have hsp₂ := antitone_pos_eq_of_card hc7' hf2 hcard₂
          exact hsp₂.2 (kPrimeIdx qbs₂) (le_refl _)
        · have heq_w : i₁ + 1 = w.length := by omega
          have hle_w : ps₂ (kPrimeIdx qbs₂) ≤ w.length := by
            rw [hps₂_eq (kPrimeIdx qbs₂)]
            split_ifs
            · exact hv (kPrimeIdx qbs₂)
            · omega
          omega
      unfold AllSuffixInv
      dsimp only
      refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hc7', ?_⟩
      · simp [hc1_len, hf2]
      · intro j hj
        by_cases hjlt : j < o.length
        · rw [List.getElem_append_left hjlt]
          exact hc1_get j hjlt
        · have hjeq : j = o.length := by simp at hj; omega
          subst hjeq
          rw [List.getElem_append_right (le_refl _)]
          simp [hf1, hc1_len]
      · intro qj qj' β hq
        rw [hqbs₂_spec qj] at hq
        split_ifs at hq with hm
        · cases hq
          rw [hf2, hf5, subword_self, RS59DFA.evalFrom_nil]
          exact ⟨rfl, rfl⟩
      · rw [hf2, hf5, subword_self, RS59DFA.evalFrom_nil]
      · rw [hf2]; exact hdom₂
      · rw [hf2, hf5, advPastStates_self]; exact himg₂
      · intro j h1 h2; rw [hf2] at h1; rw [hf5] at h2; omega
      · intro j hj_ge hj_lt
        rw [hf2] at hj_ge ⊢
        rw [hf5]
        have hfilt :
            Finset.univ.filter (fun h => j < ps₂ h) =
              Finset.univ.filter (fun h => j < ps h) := by
          ext h; simp [hgt_eq j hj_ge h]
        have hexp :
            expPastStates A w i₁ (ps (kPrimeIdx qbs)) j = advPastStates A w (i₁ + 1) j :=
          lemma6_exp_eq_next_adv A w hinv_copy hcb hi1_lt hj_ge hj_lt
        rw [hfilt, hc8 j (by omega) hj_lt, hexp]
        have hnotlt : ¬ (j < i₁ + 1) := by omega
        simp [expPastStates, hnotlt]

/-- Case 2 (`b = none`) of Lemma 6. -/
theorem lemma6_case_none (A : RS59DFA Q α) (w : List α)
    {o : List Bool} {qbs : Q → Option (Q × Bool)} {q : Q}
    {ps : Fin (Fintype.card Q + 1) → ℕ}
    {c₂ : MH1DFT.Config (AllSuffixState Q) Bool (Fintype.card Q + 1)}
    (hv : MH1DFT.ValidPos w ⟨o, AllSuffixState.running qbs q, ps⟩)
    (hinv : AllSuffixInv A w ⟨o, AllSuffixState.running qbs q, ps⟩)
    (hcb : computeBit A qbs q (MH1DFT.tapeVec w ps) = none)
    (hstep : (allSuffixMH1DFT A).stepCfg w ⟨o, AllSuffixState.running qbs q, ps⟩ = some c₂) :
    AllSuffixInv A w c₂ := by
  have ⟨_, hq_not_mem⟩ := (computeBit_eq_none_iff A qbs q (MH1DFT.tapeVec w ps)).mp hcb
  dsimp only [AllSuffixInv] at hinv
  rcases hinv with ⟨⟨hc1_len, hc1_get⟩, hc2, hc3, hc4, hc5, hc6, hc7, hc8⟩
  unfold MH1DFT.stepCfg at hstep
  dsimp only [allSuffixMH1DFT] at hstep
  unfold allSuffixStep at hstep
  dsimp only at hstep
  rw [hcb] at hstep
  dsimp only at hstep
  cases hk' : MH1DFT.tapeVec w ps (kPrimeIdx qbs) with
  | none => rw [hk'] at hstep; cases hstep
  | some a =>
      rw [hk'] at hstep
      cases hstep
      set i₁ := ps lastHead
      set k'₁ := kPrimeIdx qbs
      set i'₁ := ps k'₁
      have hii' : i₁ ≤ i'₁ := hc7 (Fin.le_def.mpr (Nat.lt_succ_iff.mp k'₁.isLt))
      have hi'₁_lt : i'₁ < w.length := by
        unfold MH1DFT.tapeVec at hk'
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hk'
        cases hk'
      have ha_eq : w[i'₁]'hi'₁_lt = a := by
        unfold MH1DFT.tapeVec at hk'
        rw [List.getElem?_eq_getElem hi'₁_lt] at hk'
        exact Option.some.inj hk'
      have hcard_lt : (imgSet qbs).card < Fintype.card Q := by
        have hss : imgSet qbs ⊂ Finset.univ :=
          Finset.ssubset_univ_iff.mpr (fun h => hq_not_mem (by rw [h]; exact Finset.mem_univ q))
        simpa using Finset.card_lt_card hss
      set ms : Fin (Fintype.card Q + 1) → Bool := fun h => decide (h = k'₁)
      set ps₂ := MH1DFT.advPos ps ms
      set qbs₂ := advanceQbs A qbs a
      have hps₂_eq : ∀ h : Fin (Fintype.card Q + 1),
          ps₂ h = if h = k'₁ then i'₁ + 1 else ps h := by
        intro h
        by_cases heq : h = k'₁
        · subst heq; simp [ps₂, MH1DFT.advPos, ms, i'₁]
        · simp [ps₂, MH1DFT.advPos, ms, heq]
      have hf6 : ps₂ lastHead = i₁ := by
        rw [hps₂_eq lastHead]
        have hne : (lastHead : Fin (Fintype.card Q + 1)) ≠ k'₁ := by
          intro heq
          have hv := congrArg Fin.val heq
          change Fintype.card Q = (imgSet qbs).card at hv
          omega
        simp [hne, i₁]
      have hf8_card : (Finset.univ.filter (fun h => i'₁ < ps h)).card = k'₁.val := by
        rw [hc8 i'₁ hii' hi'₁_lt]
        simp [expPastStates, ← hc5, k'₁, kPrimeIdx]
      have hf8_iff := antitone_filter_gt_iff hc7 hf8_card
      have hc7' : Antitone ps₂ := by
        intro h₁ h₂ hle
        rw [hps₂_eq h₁, hps₂_eq h₂]
        by_cases e1 : h₁ = k'₁ <;> by_cases e2 : h₂ = k'₁ <;>
          simp only [e1, e2, ↓reduceIte]
        · exact le_refl _
        · have hlt_val : k'₁.val < h₂.val := by
            subst e1
            exact lt_of_le_of_ne hle (fun h => e2 (Fin.ext h).symm)
          have hle_i' : ps h₂ ≤ i'₁ := by
            have hnot : ¬ (i'₁ < ps h₂) := fun hgt => by
              have := (hf8_iff h₂).mp hgt; omega
            omega
          omega
        · have hlt_val : h₁.val < k'₁.val := by
            subst e2
            exact lt_of_le_of_ne hle (fun h => e1 (Fin.ext h))
          have hgt_i' : i'₁ < ps h₁ := (hf8_iff h₁).mpr hlt_val
          omega
        · exact hc7 hle
      have himg₂ : imgSet qbs₂ = advPastStates A w i₁ (i'₁ + 1) := by
        rw [imgSet_advanceQbs, hc5, ← ha_eq, advPastStates_succ_right A w hii' hi'₁_lt]
      have hk₂_le : (kPrimeIdx qbs₂).val ≤ k'₁.val := by
        change (imgSet qbs₂).card ≤ (imgSet qbs).card
        rw [imgSet_advanceQbs]
        exact Finset.card_image_le
      have hgt_ne : ∀ j, j ≠ i'₁ →
          ∀ h : Fin (Fintype.card Q + 1), (j < ps₂ h) ↔ (j < ps h) := by
        intro j hjne h
        rw [hps₂_eq h]
        split_ifs with heq
        · subst heq; omega
        · exact Iff.rfl
      have hf7 : ps₂ (kPrimeIdx qbs₂) = i'₁ + 1 := by
        have hge : i'₁ + 1 ≤ ps₂ (kPrimeIdx qbs₂) := by
          have h1 : ps₂ k'₁ = i'₁ + 1 := by rw [hps₂_eq k'₁]; simp
          rw [← h1]
          exact hc7' (Fin.le_def.mpr hk₂_le)
        by_cases hlt_w : i'₁ + 1 < w.length
        · have hcard_next :
              (Finset.univ.filter (fun h => i'₁ + 1 < ps₂ h)).card = (kPrimeIdx qbs₂).val := by
            have hfilt :
                Finset.univ.filter (fun h => i'₁ + 1 < ps₂ h) =
                  Finset.univ.filter (fun h => i'₁ + 1 < ps h) := by
              ext h; simp [hgt_ne (i'₁ + 1) (by omega) h]
            rw [hfilt, hc8 (i'₁ + 1) (by omega) hlt_w]
            have hnotlt : ¬ (i'₁ + 1 < i'₁) := by omega
            simp [expPastStates, hnotlt, ← himg₂, kPrimeIdx]
          have hiff_next := antitone_filter_gt_iff hc7' hcard_next
          have hnot : ¬ (i'₁ + 1 < ps₂ (kPrimeIdx qbs₂)) := fun hgt => by
            have := (hiff_next (kPrimeIdx qbs₂)).mp hgt; omega
          omega
        · have heq_w : i'₁ + 1 = w.length := by omega
          have hle_w : ps₂ (kPrimeIdx qbs₂) ≤ w.length := by
            rw [hps₂_eq (kPrimeIdx qbs₂)]
            split_ifs
            · omega
            · exact hv (kPrimeIdx qbs₂)
          omega
      unfold AllSuffixInv
      dsimp only
      refine ⟨⟨by simp [hc1_len, hf6], fun j hj => by simpa using hc1_get j (by simpa using hj)⟩,
        ?_, ?_, ?_, ?_, ?_, hc7', ?_⟩
      · intro qj qj' β hq
        unfold qbs₂ advanceQbs at hq
        cases hq0 : qbs qj with
        | none => simp [hq0] at hq
        | some p =>
            simp only [hq0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hq
            rcases hq with ⟨h1, h2⟩
            obtain ⟨hp1, hp2⟩ := hc2 qj p.1 p.2 hq0
            rw [hf6, hf7, subword_succ_right w hii' hi'₁_lt, RS59DFA.evalFrom_append, ha_eq]
            exact ⟨by rw [← h1, hp1]; rfl, by rw [← h2, hp2]⟩
      · rw [hf6, hf7, subword_succ_right w hii' hi'₁_lt, RS59DFA.evalFrom_append, ha_eq, hc3]
        rfl
      · rw [hf6, domSet_advanceQbs]; exact hc4
      · rw [hf6, hf7]; exact himg₂
      · intro j hj1 hj2
        rw [hf6] at hj1 ⊢
        rw [hf7] at hj2 ⊢
        by_cases hjeq : j = i'₁
        · subst hjeq
          simp only [expPastStates, Nat.lt_succ_self, ↓reduceIte]
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨Finset.subset_insert _ _, fun hEq => hq_not_mem ?_⟩
          rw [hc5, hc3, hEq]
          exact Finset.mem_insert_self _ _
        · have hjlt : j < i'₁ := by omega
          have hsub := hc6 j hj1 hjlt
          simpa [expPastStates, hjlt, Nat.lt_succ_of_lt hjlt] using hsub
      · intro j hj_ge hj_lt
        rw [hf6] at hj_ge ⊢
        rw [hf7]
        by_cases hjeq : j = i'₁
        · subst hjeq
          have hfilt_eq :
              Finset.univ.filter (fun h => i'₁ < ps₂ h) =
                insert k'₁ (Finset.univ.filter (fun h => i'₁ < ps h)) := by
            ext h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            rw [hps₂_eq h]
            by_cases heq : h = k'₁
            · subst heq; simp
            · simp [heq]
          have hnot_in : k'₁ ∉ Finset.univ.filter (fun h => i'₁ < ps h) := by
            simp [i'₁]
          rw [hfilt_eq, Finset.card_insert_of_notMem hnot_in, hf8_card]
          have hnot_mem_adv : A.evalFrom A.start (subword w i₁ i'₁) ∉ advPastStates A w i₁ i'₁ := by
            rw [← hc5, ← hc3]; exact hq_not_mem
          simp only [expPastStates, Nat.lt_succ_self, ↓reduceIte,
            Finset.card_insert_of_notMem hnot_mem_adv]
          rw [← hc5]
          rfl
        · have hfilt :
              Finset.univ.filter (fun h => j < ps₂ h) =
                Finset.univ.filter (fun h => j < ps h) := by
            ext h; simp [hgt_ne j hjeq h]
          rw [hfilt, hc8 j hj_ge hj_lt]
          have hiff_lt : (j < i'₁ + 1) ↔ (j < i'₁) := by omega
          simp [expPastStates, hiff_lt]

/-- **Lemma 6 (Step Preservation of Invariant `I`):** every valid step of `Ã_L` preserves the
8-conjunct configuration invariant `AllSuffixInv`. -/
theorem lemma6_step_invariant (A : RS59DFA Q α) (w : List α)
    (c₁ c₂ : MH1DFT.Config (AllSuffixState Q) Bool (Fintype.card Q + 1))
    (hv : MH1DFT.ValidPos w c₁) (hinv : AllSuffixInv A w c₁)
    (hstep : (allSuffixMH1DFT A).stepCfg w c₁ = some c₂) :
    AllSuffixInv A w c₂ := by
  rcases c₁ with ⟨o, s, ps⟩
  cases s with
  | accept =>
      unfold MH1DFT.stepCfg at hstep
      simp [allSuffixMH1DFT, allSuffixStep] at hstep
  | running qbs q =>
      cases hcb : computeBit A qbs q (MH1DFT.tapeVec w ps) with
      | some b => exact lemma6_case_some A w hv hinv hcb hstep
      | none => exact lemma6_case_none A w hv hinv hcb hstep

/-- **Theorem 7 (All-Suffix Regular Matching):** for every `RS59DFA` `A` and every input word `w`,
the `(|Q| + 1)`-head `mh-1DFT` `allSuffixMH1DFT A` accepts `w` and outputs exact
`allSuffixMatch A w` (`t_L(w)`). -/
theorem theorem7_all_suffix_match_eval (A : RS59DFA Q α) (w : List α) :
    (allSuffixMH1DFT A).eval w = some (allSuffixMatch A w) := by
  have hinv := (allSuffixMH1DFT A).run_invariant w (AllSuffixInv A w)
    (lemma5_initial_invariant A w) (lemma6_step_invariant A w)
  have hacc := (allSuffixMH1DFT A).accept_of_isTotal (allSuffixMH1DFT_isTotal A) w
  unfold MH1DFT.eval
  dsimp only
  rw [hacc]
  simp only [↓reduceIte, Option.some.injEq]
  cases hs : ((allSuffixMH1DFT A).run w).state with
  | accept =>
      unfold AllSuffixInv at hinv
      rw [hs] at hinv
      exact hinv
  | running _ _ =>
      change (match ((allSuffixMH1DFT A).run w).state with
        | .accept => true | .running _ _ => false) = true at hacc
      rw [hs] at hacc
      cases hacc

/-- Relational form of Theorem 7: `allSuffixMH1DFT A` accepts `(w, o)` iff `o = t_L(w)`. -/
theorem theorem7_all_suffix_match (A : RS59DFA Q α) (w : List α) (o : List Bool) :
    (allSuffixMH1DFT A).accepts w o ↔ o = allSuffixMatch A w := by
  rw [MH1DFT.accepts_iff_eval, theorem7_all_suffix_match_eval]
  simp [eq_comm]

end AllSuffixTransducer

/-! ## Section 6: Example 4 (Figures 3 and 5) and Global Boundary-Guard Witness -/

/-- The 2-state `1DFA` from Example 4 (Figure 3) accepting binary words without zero (`false`):
state `true` = `q₀` (initial and accepting), state `false` = `q₁` (rejecting sink). -/
def ex4DFA : RS59DFA Bool Bool where
  start := true
  step := fun q b => q && b
  accept := fun q => q

/-- `ex4DFA.evalFrom q w` stays `true` iff `q = true` and `false ∉ w`. -/
theorem ex4DFA_evalFrom (q : Bool) (w : List Bool) :
    ex4DFA.evalFrom q w = true ↔ q = true ∧ false ∉ w := by
  induction w generalizing q with
  | nil => simp [RS59DFA.evalFrom]
  | cons a w ih =>
      rw [RS59DFA.evalFrom_cons, ih]
      cases q <;> cases a <;> simp [ex4DFA]

/-- **Example 4 Language Characterization:** `ex4DFA` accepts `w` iff `false ∉ w` (no zero). -/
theorem ex4DFA_accepts_iff (w : List Bool) :
    ex4DFA.accepts w ↔ false ∉ w := by
  unfold RS59DFA.accepts RS59DFA.eval
  simpa [ex4DFA] using ex4DFA_evalFrom true w

/-- The 5-bit input word `w = 01101` from Example 4 (Figure 3). -/
def ex4Word : List Bool := [false, true, true, false, true]

/-- Concrete witness for Example 4: the 3-head `mh-1DFT` `allSuffixMH1DFT ex4DFA` maps
`01101` to `000011` (verified by kernel `decide`). -/
theorem ex4_eval_witness :
    (allSuffixMH1DFT ex4DFA).eval ex4Word = some [false, false, false, false, true, true] := by
  decide

/-- Concrete witness demonstrating why the global boundary guard `es_h ≠ ⊣` in `allSuffixStep`
is necessary for Definition 2 axiom 1 on unreachable inputs: on `ex4DFA` (`|Q| = 2`), with
`qbs = ⊥²` (`k̃ = 1`) and unreachable tape vector `es = ![some true, none, some true]`,
the unguarded move `decide (k̃ ≤ h.val)` sets `ms 1 = true` despite `es 1 = none`, whereas
`allSuffixStep` sets `ms 1 = false` and still advances head `2`. -/
theorem figure4_unguarded_line13_boundary_violation_witness :
    let qbs : Bool → Option (Bool × Bool) := fun _ => none
    let es : Fin (Fintype.card Bool + 1) → Option Bool :=
      fun h => if h.val = 1 then none else some true
    kTilde ex4DFA qbs = 1 ∧
    es ⟨1, by decide⟩ = none ∧
    decide (kTilde ex4DFA qbs ≤ (⟨1, by decide⟩ : Fin (Fintype.card Bool + 1)).val) = true ∧
    decide (kTilde ex4DFA qbs ≤ (⟨1, by decide⟩ : Fin (Fintype.card Bool + 1)).val ∧
      (es ⟨1, by decide⟩).isSome) = false := by
  decide

end PNP.RBT19AllSuffixRegularMatchCore
