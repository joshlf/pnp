/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Computability.NFA
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.Primorial
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Separating Words via Cycles, CRT, Hamming Distance, NFAs, `2DPDA`, and `S_4` Witnesses

This module establishes the foundational separation theory for deterministic finite automata (`DFA`),
nondeterministic finite automata (`NFA`), and two-way deterministic pushdown automata (`2DPDA`),
corresponding to Goralčík–Koubek (`1986`, `doi:10.1007/3-540-16761-7_61`) and
Demaine–Eisenstat–Shallit–Wilson (`2011`, `doi:10.1007/978-3-642-22600-7_12`):

1. **Designated-Start Separation and `SeparatingWordsWanted` Discharge (`Section 1`):**
   - Defines `Separates`, proves constructive existence via prefix-matching DFAs (`|w| + 2` states),
     and constructs `sep` discharging the open wanted specification
     `WantedExt/TheoryOfComputation/SeparatingWordsWanted.lean` (`L22-L40`), strictly beyond
     universal-start `ForallSeparates` / `forallSepDist` (`sep < forallSepDist` on `000` vs. `110`).
   - Proves `sep_symm`, `two_le_sepNat`, alphabet-size independence (`worstCaseSep_alphabet_indep`),
     average-case constant bound `≤ 4` (DESW Proposition 3), and prefix/suffix bounds (`d + 2`,
     `d + 1`, DESW Propositions 4–5).
2. **`4.4 ln n` Prime Lemma, Unequal-Length `O(log n)`, and `GK '86` `o(n)` Separation (`Section 2`):**
   - Proves `exists_prime_ne_mod_le_44_ln` for every `n ≥ 2` using explicit primorial checkpoints
     `[3, 7, 29, 89, 131]` paired with Chebyshev's `θ` lower bound (`CostaPereira` / `psi_ge`).
   - Proves DESW Proposition 1 (`sepNat w x ≤ ⌊4.4 ln n⌋` for `|w| ≠ |x|`), builds modular cycle
     and CRT translator DFAs (`cycleDFA`, `crtDFA`), and proves `gk86_sublinear_worstCaseSep_littleO`
     (`S(n) = o(n)`) via prime-avoiding cycles and nonperiodic mismatch blocks.
3. **Equal-Length `Ω(log N)` Lower Bounds, Reversals, and Conjugates (`Section 3`):**
   - Proves general DFA ultimate periodicity and DESW Theorem 1 (`0^{t-1} 1^{t-1 + lcm(1..t)}` vs.
     `0^{t-1 + lcm(1..t)} 1^{t-1}`), Proposition 8 reversal `Ω(log N)` lower bound, explicit
     reversal asymmetry (`sep(1000, 0010) = 3` vs. `sep(0001, 0100) = 2`), and Proposition 9
     conjugate `Ω(log N)` lower bound.
4. **Fingerprints and Bounded Hamming Distance (`Section 4`):**
   - Proves DESW Propositions 6–7 (`O(log n)` differing symbol counts and `O(d log n)` pattern
     counts via `KMP` failure automata) and Theorem 2 (`hammingDist w x ≤ d → sep = O(d log n)`).
5. **Nondeterministic Separation (`nsep`), `2DPDA`, and Length-`11` `S_4` Witness (`Section 5`):**
   - Proves `nsepNat` reversal symmetry (Theorem 5), the `nsep` asymmetry witness
     (`nsep(000100, 010000) = 2 < 3 ≤ nsep(010000, 000100)`), `sep / nsep = Ω(√(log |x|))` via the
     `2m`-state Frobenius NFA (Theorem 3), `O(log n)` `2DPDA` binary-addressing separation
     (Proposition 10), and the length-`11` `S_4` inseparability witness `00000011011` vs.
     `11011000000` (Section 8).
-/

set_option autoImplicit false

namespace PNP.SeparatingWordsCyclesAndHammingTheorem

open scoped Computability BigOperators

universe u v

/-! ## Section 1: Designated-Start Separation, `SeparatingWordsWanted`, & `ForallSeparates` -/

/-- A `DFA α Q` separates `w` and `x` iff it accepts exactly one of them. -/
def Separates {α : Type u} {Q : Type v} (M : DFA α Q) (w x : List α) : Prop :=
  (w ∈ M.accepts ∧ x ∉ M.accepts) ∨ (x ∈ M.accepts ∧ w ∉ M.accepts)

/-- If a `DFA` separates `w` and `x`, then it ends in distinct states on `w` and `x`. -/
theorem eval_ne_of_separates {α : Type u} {Q : Type v} {M : DFA α Q} {w x : List α}
    (h : Separates M w x) : M.eval w ≠ M.eval x := by
  intro heq
  rcases h with ⟨hw, hx⟩ | ⟨hx, hw⟩
  · exact hx (by simpa [DFA.mem_accepts, heq] using hw)
  · exact hw (by simpa [DFA.mem_accepts, heq] using hx)

/-- Complementing the accepting set flips acceptance without changing state cardinality. -/
def complementDFA {α : Type u} {Q : Type v} (M : DFA α Q) : DFA α Q where
  step := M.step
  start := M.start
  accept := M.acceptᶜ

/-- `complementDFA` preserves `evalFrom`. -/
@[simp] theorem complementDFA_evalFrom {α : Type u} {Q : Type v} (M : DFA α Q) (q : Q) (w : List α) :
    (complementDFA M).evalFrom q w = M.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q a)

/-- `complementDFA` accepts a word iff `M` rejects it. -/
@[simp] theorem mem_accepts_complementDFA {α : Type u} {Q : Type v} (M : DFA α Q) (w : List α) :
    w ∈ (complementDFA M).accepts ↔ w ∉ M.accepts := by
  rw [DFA.mem_accepts, DFA.eval, complementDFA_evalFrom, DFA.mem_accepts, DFA.eval]; rfl

/-- Reindexing states along a bijection preserves acceptance. -/
@[simp] theorem mem_accepts_reindex {α : Type u} {Q Q' : Type*} (e : Q ≃ Q') (M : DFA α Q)
    (w : List α) : w ∈ (DFA.reindex e M).accepts ↔ w ∈ M.accepts := by
  simp [DFA.mem_accepts]

/-- Exact prefix matcher on `Fin (w.length + 2)`: state `i ≤ w.length` matches `w.take i`, and
`w.length + 1` is the dead sink state. -/
def exactWordDFA {α : Type u} [DecidableEq α] (w : List α) : DFA α (Fin (w.length + 2)) where
  step s a := if h : s.val < w.length then
      if a = w[s.val] then ⟨s.val + 1, by omega⟩ else ⟨w.length + 1, by omega⟩
    else ⟨w.length + 1, by omega⟩
  start := ⟨0, by omega⟩
  accept := {⟨w.length, by omega⟩}

private theorem exactWordDFA_evalFrom_prefix {α : Type u} [DecidableEq α] (w u : List α) (hpref : u <+: w) :
    (exactWordDFA w).evalFrom ⟨0, by omega⟩ u = ⟨u.length, by have := hpref.length_le; omega⟩ := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    have hu : u <+: w := List.IsPrefix.trans ⟨[a], rfl⟩ hpref
    have hulen : u.length < w.length := by
      have := hpref.length_le
      simp only [List.length_append, List.length_singleton] at this; omega
    rw [DFA.evalFrom_append_singleton, ih hu]
    obtain ⟨t, ht⟩ := hpref
    have hwa : w[u.length]'hulen = a := by
      have hlen_w : (u ++ [a] ++ t).length = w.length := congrArg List.length ht
      have h1 : (u ++ [a] ++ t)[u.length]'(by rw [hlen_w]; exact hulen) = a := by simp [List.append_assoc]
      have h2 : (u ++ [a] ++ t)[u.length]'(by rw [hlen_w]; exact hulen) = w[u.length]'hulen := by congr 1
      exact h2.symm.trans h1
    simp [exactWordDFA, hulen, hwa]

private theorem exactWordDFA_eval_sink_absorb {α : Type u} [DecidableEq α] (w u : List α) :
    (exactWordDFA w).evalFrom ⟨w.length + 1, by omega⟩ u = ⟨w.length + 1, by omega⟩ := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [DFA.evalFrom_cons]
    have hstep : (exactWordDFA w).step ⟨w.length + 1, by omega⟩ a = ⟨w.length + 1, by omega⟩ := by
      simp [exactWordDFA]
    rw [hstep]; exact ih

private theorem exactWordDFA_eval_accept_absorb {α : Type u} [DecidableEq α] (w : List α) (a : α) (u : List α) :
    (exactWordDFA w).evalFrom ⟨w.length, by omega⟩ (a :: u) = ⟨w.length + 1, by omega⟩ := by
  rw [DFA.evalFrom_cons]
  have hstep : (exactWordDFA w).step ⟨w.length, by omega⟩ a = ⟨w.length + 1, by omega⟩ := by simp [exactWordDFA]
  rw [hstep]; exact exactWordDFA_eval_sink_absorb w u

private theorem list_take_eq_or_first_diff {α : Type u} [DecidableEq α] (x y : List α) (n : ℕ)
    (hnx : n ≤ x.length) (hny : n ≤ y.length) :
    x.take n = y.take n ∨ ∃ (i : ℕ) (hi : i < n), x.take i = y.take i ∧ x[i]'(by omega) ≠ y[i]'(by omega) := by
  by_cases htake : x.take n = y.take n
  · exact Or.inl htake
  · right
    by_contra hno
    push Not at hno
    have heq : ∀ i, ∀ (hi : i < n), x[i]'(by omega) = y[i]'(by omega) := by
      intro i
      induction i using Nat.strong_induction_on with
      | h i ih =>
        intro hi
        have hti : x.take i = y.take i := by
          apply List.ext_getElem (by simp [List.length_take]; omega); intro k hk1 _; simp only [List.getElem_take]
          have hk_lt : k < i := by
            simp only [List.length_take] at hk1; exact lt_of_lt_of_le hk1 (min_le_left _ _)
          exact ih k hk_lt (by omega)
        exact hno i hi hti
    apply htake; apply List.ext_getElem (by simp [List.length_take]; omega); intro i hi1 _
    simp only [List.getElem_take]
    have hi_lt : i < n := by
      simp only [List.length_take] at hi1; exact lt_of_lt_of_le hi1 (min_le_left _ _)
    exact heq i hi_lt

/-- `exactWordDFA w` accepts a word `x` iff `x = w`. -/
theorem exactWordDFA_mem_accepts_iff {α : Type u} [DecidableEq α] (w x : List α) :
    x ∈ (exactWordDFA w).accepts ↔ x = w := by
  refine ⟨fun hx => ?_, fun hxw => by subst hxw; exact exactWordDFA_evalFrom_prefix x x (List.prefix_refl x)⟩
  rw [DFA.mem_accepts, DFA.eval] at hx
  change (exactWordDFA w).evalFrom ⟨0, by omega⟩ x = ⟨w.length, by omega⟩ at hx
  have hbad_pref : ∀ i (hiw : i < w.length) (hix : i < x.length), x.take i = w.take i → x[i] ≠ w[i] → False := by
    intro i hiw hix hti hdi
    have hsplit : x = x.take i ++ x[i] :: x.drop (i + 1) := by
      conv_lhs => rw [← List.take_append_drop i x]
      congr 1; rw [List.drop_eq_getElem_cons hix]
    rw [hsplit, DFA.evalFrom_of_append, exactWordDFA_evalFrom_prefix w (x.take i) (hti ▸ List.take_prefix i w),
      DFA.evalFrom_cons] at hx
    have hlt := List.length_take_of_le (l := x) hix.le
    have hstep : (exactWordDFA w).step ⟨(x.take i).length, by omega⟩ x[i] = ⟨w.length + 1, by omega⟩ := by
      simp [exactWordDFA, hlt, hiw, hdi]
    rw [hstep, exactWordDFA_eval_sink_absorb] at hx
    have hbad : w.length + 1 = w.length := congrArg Fin.val hx
    omega
  by_contra hne
  by_cases hlen : x.length ≤ w.length
  · rcases list_take_eq_or_first_diff x w x.length le_rfl hlen with htake | ⟨i, hix, hti, hdi⟩
    · have hval := exactWordDFA_evalFrom_prefix w x (List.prefix_iff_eq_take.mpr (by simpa using htake))
      rw [hval] at hx
      have hlen_eq : x.length = w.length := congrArg Fin.val hx
      exact hne (by rw [List.take_length, hlen_eq, List.take_length] at htake; exact htake)
    · exact hbad_pref i (by omega) hix hti hdi
  · have hgt : w.length < x.length := Nat.lt_of_not_ge hlen
    rcases list_take_eq_or_first_diff x w w.length (le_of_lt hgt) le_rfl with htake | ⟨i, hiw, hti, hdi⟩
    · have hpre : x.take w.length = w := by simpa using htake
      have hsplit : x = x.take w.length ++ x[w.length] :: x.drop (w.length + 1) := by
        conv_lhs => rw [← List.take_append_drop w.length x]
        congr 1; rw [List.drop_eq_getElem_cons hgt]
      rw [hsplit, DFA.evalFrom_of_append, exactWordDFA_evalFrom_prefix w _ (by rw [hpre])] at hx
      have hx' : (exactWordDFA w).evalFrom ⟨w.length, by omega⟩
          (x[w.length] :: x.drop (w.length + 1)) = ⟨w.length, by omega⟩ := by
        simpa [show (x.take w.length).length = w.length by rw [hpre]] using hx
      rw [exactWordDFA_eval_accept_absorb] at hx'
      have hbad : w.length + 1 = w.length := congrArg Fin.val hx'
      omega
    · exact hbad_pref i hiw (by omega) hti hdi

/-- Any two distinct words over any alphabet can be separated by a `DFA` with `|w| + 2` states. -/
theorem exists_fin_dfa_separates {α : Type u} (w x : List α) (hne : w ≠ x) :
    ∃ n : ℕ, ∃ M : DFA α (Fin n), w ∈ M.accepts ∧ x ∉ M.accepts := by
  classical
  refine ⟨w.length + 2, exactWordDFA w, ?_, ?_⟩
  · exact (exactWordDFA_mem_accepts_iff w w).mpr rfl
  · rw [exactWordDFA_mem_accepts_iff]
    exact hne.symm

/-- Scalar extraction of the minimum separating `DFA` state count `sep(w, x)`. -/
noncomputable def sepNat {α : Type u} [Fintype α] [Nonempty α] (w x : List α) (hne : w ≠ x) : ℕ :=
  @Nat.find (fun m => ∃ M : DFA α (Fin m), w ∈ M.accepts ∧ x ∉ M.accepts)
    (Classical.decPred _) (exists_fin_dfa_separates w x hne)

private theorem sepNat_spec {α : Type u} [Fintype α] [Nonempty α] (w x : List α) (hne : w ≠ x) :
    ∃ M : DFA α (Fin (sepNat w x hne)), w ∈ M.accepts ∧ x ∉ M.accepts :=
  @Nat.find_spec (fun m => ∃ M : DFA α (Fin m), w ∈ M.accepts ∧ x ∉ M.accepts)
    (Classical.decPred _) (exists_fin_dfa_separates w x hne)

/-- Any concrete `Q`-state `DFA` accepting `w` and rejecting `x` witnesses `sepNat w x ≤ |Q|`. -/
theorem sepNat_le_card {α : Type u} [Fintype α] [Nonempty α] {w x : List α} (hne : w ≠ x)
    {Q : Type*} [Fintype Q] (M : DFA α Q) (hw : w ∈ M.accepts) (hx : x ∉ M.accepts) :
    sepNat w x hne ≤ Fintype.card Q := by
  refine @Nat.find_min' (fun m => ∃ M : DFA α (Fin m), w ∈ M.accepts ∧ x ∉ M.accepts)
    (Classical.decPred _) (exists_fin_dfa_separates w x hne) (Fintype.card Q) ?_
  refine ⟨DFA.reindex (Fintype.equivFin Q) M, ?_, ?_⟩
  · simpa using hw
  · simpa using hx

/-- **Discharge of `atlas-lean` `WantedExt/TheoryOfComputation/SeparatingWordsWanted.lean` (`L22-L40`):**
Constructs the exact minimum number of states in any `DFA` accepting `w` and rejecting `x`
with a designated initial state `q₀`, strictly generalizing universal-start `ForallSeparates`. -/
noncomputable def sep {α : Type u} [Fintype α] [Nonempty α] (w x : List α) (hne : w ≠ x) :
    {n : ℕ // (∃ M : DFA α (Fin n), w ∈ M.accepts ∧ x ∉ M.accepts) ∧ ∀ (Q : Type v) [Fintype Q] (M : DFA α Q),
        w ∈ M.accepts → x ∉ M.accepts → n ≤ Fintype.card Q} :=
  ⟨sepNat w x hne, sepNat_spec w x hne, fun _ _ M hw hx => sepNat_le_card hne M hw hx⟩

/-- Any concrete `Q`-state `DFA` separating `w` and `x` witnesses `sepNat w x ≤ |Q|`. -/
theorem sepNat_le_card_of_separates {α : Type u} [Fintype α] [Nonempty α] {w x : List α}
    (hne : w ≠ x) {Q : Type*} [Fintype Q] (M : DFA α Q) (hsep : Separates M w x) :
    sepNat w x hne ≤ Fintype.card Q := by
  rcases hsep with ⟨hw, hx⟩ | ⟨hx, hw⟩
  · exact sepNat_le_card hne M hw hx
  · exact sepNat_le_card hne (complementDFA M) (by simpa using hw) (by simpa using hx)

/-- Symmetry of separating state complexity (`DESW '11` Section 1): `sep(w, x) = sep(x, w)`. -/
theorem sepNat_symm {α : Type u} [Fintype α] [Nonempty α] (w x : List α) (hne : w ≠ x) :
    sepNat w x hne = sepNat x w hne.symm := by
  apply le_antisymm
  · obtain ⟨M, hx, hw⟩ := sepNat_spec x w hne.symm
    exact (sepNat_le_card hne (complementDFA M) (by simpa using hw) (by simpa using hx)).trans_eq
      (Fintype.card_fin _)
  · obtain ⟨M, hw, hx⟩ := sepNat_spec w x hne
    exact (sepNat_le_card hne.symm (complementDFA M) (by simpa using hx) (by simpa using hw)).trans_eq
      (Fintype.card_fin _)

/-- Separating two distinct words requires at least `2` states. -/
theorem two_le_sepNat {α : Type u} [Fintype α] [Nonempty α] (w x : List α) (hne : w ≠ x) :
    2 ≤ sepNat w x hne := by
  obtain ⟨M, hw, hx⟩ := sepNat_spec w x hne
  have hne_eval : M.eval w ≠ M.eval x := by
    intro h; exact hx (by simpa [DFA.mem_accepts, h] using hw)
  have hcard : 2 ≤ Fintype.card (Fin (sepNat w x hne)) :=
    Fintype.one_lt_card_iff.mpr ⟨M.eval w, M.eval x, hne_eval⟩
  simpa using hcard

/-- If `M` accepts `w` and rejects `x` with `k` states, `sepNat ≤ k`. -/
theorem sepNat_le_of_fin {α : Type u} [Fintype α] [Nonempty α] {w x : List α} (hne : w ≠ x)
    {k : ℕ} (M : DFA α (Fin k)) (hw : w ∈ M.accepts) (hx : x ∉ M.accepts) :
    sepNat w x hne ≤ k := by
  simpa using sepNat_le_card hne M hw hx

/-- Universal-start separation (`cslib-frontier` `ForallSeparates`): from every initial state `q`,
`M.evalFrom q w ≠ M.evalFrom q x`. -/
def ForallSeparates {α : Type u} {Q : Type v} (M : DFA α Q) (w x : List α) : Prop :=
  ∀ q : Q, M.evalFrom q w ≠ M.evalFrom q x

open Classical in
/-- Minimum state count for universal-start `ForallSeparates` (`0` if unseparated, though prefix/all-states
DFAs give an upper bound for distinct equal-length words). -/
noncomputable def forallSepDist {α : Type u} [Fintype α] [Nonempty α] (w x : List α) : ℕ :=
  if hex : ∃ m : ℕ, 0 < m ∧ ∃ M : DFA α (Fin m), ForallSeparates M w x then
    Nat.find hex
  else 0

open Classical in
/-- Designated-start separation `sepNat` is always bounded above by universal-start `forallSepDist`
whenever a universal-start separator exists. -/
theorem sepNat_le_forallSepDist {α : Type u} [Fintype α] [Nonempty α] (w x : List α)
    (hne : w ≠ x) (hex : ∃ m : ℕ, 0 < m ∧ ∃ M : DFA α (Fin m), ForallSeparates M w x) :
    sepNat w x hne ≤ forallSepDist w x := by
  obtain ⟨hm, M, hfor⟩ := Nat.find_spec hex
  let s₀ : Fin (Nat.find hex) := ⟨0, hm⟩
  let M' : DFA α (Fin (Nat.find hex)) := { step := M.step, start := s₀, accept := {M.evalFrom s₀ w} }
  have heval_eq : ∀ q (u : List α), M'.evalFrom q u = M.evalFrom q u := by
    intro q u
    induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih (M.step q a)
  have hw' : w ∈ M'.accepts := by
    rw [DFA.mem_accepts, DFA.eval]; change M'.evalFrom s₀ w = M.evalFrom s₀ w; exact heval_eq s₀ w
  have hx' : x ∉ M'.accepts := by
    rw [DFA.mem_accepts, DFA.eval]; change M'.evalFrom s₀ x ≠ M.evalFrom s₀ w; rw [heval_eq s₀ x]
    exact (hfor s₀).symm
  have hsep : sepNat w x hne ≤ Nat.find hex := sepNat_le_of_fin hne M' hw' hx'
  have hval : forallSepDist w x = Nat.find hex := by
    dsimp only [forallSepDist]
    split_ifs
    rfl
  exact hval ▸ hsep

private theorem perm_fin2_sq_id (f : Fin 2 → Fin 2) (hf : Function.Injective f) :
    ∀ q : Fin 2, f (f q) = q := by
  have hmem : ∀ q : Fin 2, q = 0 ∨ q = 1 := fun q => by fin_cases q <;> simp
  intro q
  rcases hmem (f 0) with h0 | h0 <;> rcases hmem (f 1) with h1 | h1
  · exact absurd (hf (h0.trans h1.symm)) (by decide)
  · fin_cases q
    · exact Eq.trans (congrArg f h0) h0
    · exact Eq.trans (congrArg f h1) h1
  · fin_cases q
    · exact Eq.trans (congrArg f h0) h1
    · exact Eq.trans (congrArg f h1) h0
  · exact absurd (hf (h0.trans h1.symm)) (by decide)

/-- Strict separation gap between designated-start `sep` and universal-start `ForallSeparates`:
for `w = [false, false, false]` (`000`) and `x = [true, true, false]` (`110`), `sepNat w x = 2`
while no `2`-state `DFA` satisfies `ForallSeparates` (`3 ≤ forallSepDist w x`, in fact `= 3`). -/
theorem sep_strictly_lt_forallSepDist_witness :
    let w : List Bool := [false, false, false]
    let x : List Bool := [true, true, false]
    (∃ hne : w ≠ x, sepNat w x hne = 2) ∧ ∀ (M : DFA Bool (Fin 2)), ¬ ForallSeparates M w x := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩
  · apply le_antisymm
    · let M : DFA Bool (Fin 2) := { step := fun s b => if s = 0 ∧ b = false then 0 else 1, start := 0, accept := {0} }
      have hw : [false, false, false] ∈ M.accepts := by rw [DFA.mem_accepts, DFA.eval]; simp [M]
      have hx : [true, true, false] ∉ M.accepts := by rw [DFA.mem_accepts, DFA.eval]; simp [M]
      exact sepNat_le_of_fin (by decide) M hw hx
    · exact two_le_sepNat _ _ (by decide)
  · intro M hfor
    have h0 := hfor 0; have h1 := hfor 1
    simp only [DFA.evalFrom_cons, DFA.evalFrom_nil] at h0 h1
    let f : Fin 2 → Fin 2 := fun s => M.step s false
    let g : Fin 2 → Fin 2 := fun s => M.step s true
    have hf_inj : Function.Injective f := fun a b hab => by
      by_contra hne
      have hmem : ∀ q : Fin 2, q = 0 ∨ q = 1 := fun q => by fin_cases q <;> simp
      have h01 : f 0 = f 1 := by
        rcases hmem a with rfl | rfl <;> rcases hmem b with rfl | rfl <;>
          first | exact absurd rfl hne | exact hab | exact hab.symm
      exact h0 ((show ∀ x y : Fin 2, f x = f y from fun x y => by
        rcases hmem x with rfl | rfl <;> rcases hmem y with rfl | rfl <;>
          first | rfl | exact h01 | exact h01.symm) _ _)
    have hf2 := perm_fin2_sq_id f hf_inj
    have hne0 : (0 : Fin 2) ≠ g (g 0) := fun h => h0 (by
      change f (f (f 0)) = f (g (g 0)); rw [hf2, ← h])
    have hne1 : (1 : Fin 2) ≠ g (g 1) := fun h => h1 (by
      change f (f (f 1)) = f (g (g 1)); rw [hf2, ← h])
    have hmem : ∀ q : Fin 2, q = 0 ∨ q = 1 := fun q => by fin_cases q <;> simp
    rcases hmem (g 0) with h0v | h0v <;> rcases hmem (g 1) with h1v | h1v <;> simp [h0v, h1v] at hne0 hne1

open Classical in
/-- Worst-case DFA separating state complexity `S_α(n)` over equal-length words of length `n`. -/
noncomputable def worstCaseSep (α : Type*) [Fintype α] [Nonempty α] (n : ℕ) : ℕ :=
  let pairs := (Finset.univ : Finset ((Fin n → α) × (Fin n → α))).filter fun p => p.1 ≠ p.2
  pairs.sup fun p =>
    if h : List.ofFn p.1 ≠ List.ofFn p.2 then sepNat (List.ofFn p.1) (List.ofFn p.2) h else 0

private theorem list_ofFn_ne_iff {α : Type*} {n : ℕ} {f g : Fin n → α} :
    List.ofFn f ≠ List.ofFn g ↔ f ≠ g := by
  constructor
  · intro h heq; exact h (by rw [heq])
  · intro h heq; exact h (List.ofFn_injective heq)

private theorem sepNat_eq_of_eq {α : Type u} [Fintype α] [Nonempty α]
    {w w' x x' : List α} (hw : w = w') (hx : x = x') (hne : w ≠ x) (hne' : w' ≠ x') :
    sepNat w x hne = sepNat w' x' hne' := by
  subst hw; subst hx; rfl

private theorem dfa_comap_evalFrom {α β Q : Type*} (M : DFA β Q) (f : α → β)
    (q : Q) (w : List α) : (M.comap f).evalFrom q w = M.evalFrom q (w.map f) := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (M.step q (f a))

private theorem dfa_comap_mem_accepts {α β Q : Type*} (M : DFA β Q) (f : α → β)
    (w : List α) : w ∈ (M.comap f).accepts ↔ w.map f ∈ M.accepts := by
  rw [DFA.mem_accepts, DFA.mem_accepts, DFA.eval, DFA.eval, dfa_comap_evalFrom]; rfl

open Classical in
/-- If `w, x : List α` have length `n` and `w ≠ x`, then `sepNat w x ≤ worstCaseSep α n`. -/
theorem sepNat_le_worstCaseSep {α : Type*} [Fintype α] [Nonempty α] {n : ℕ}
    {w x : List α} (hw : w.length = n) (hx : x.length = n) (hne : w ≠ x) :
    sepNat w x hne ≤ worstCaseSep α n := by
  let fw : Fin n → α := fun i => w[i.val]'(by omega)
  let fx : Fin n → α := fun i => x[i.val]'(by omega)
  have hfw : List.ofFn fw = w := by
    apply List.ext_getElem (by simp [hw]); intro i _ _; simp [fw]
  have hfx : List.ofFn fx = x := by
    apply List.ext_getElem (by simp [hx]); intro i _ _; simp [fx]
  have hp : (fw, fx) ∈ (Finset.univ : Finset ((Fin n → α) × (Fin n → α))).filter fun p => p.1 ≠ p.2 := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]; intro heq; exact hne (by rw [← hfw, ← hfx, heq])
  unfold worstCaseSep
  have hle := Finset.le_sup (f := fun p : (Fin n → α) × (Fin n → α) =>
    if h : List.ofFn p.1 ≠ List.ofFn p.2 then sepNat (List.ofFn p.1) (List.ofFn p.2) h else 0) hp
  dsimp only at hle
  have hne' : List.ofFn fw ≠ List.ofFn fx := by rwa [hfw, hfx]
  split_ifs at hle
  rw [sepNat_eq_of_eq hfw.symm hfx.symm hne hne']; exact hle

open Classical in
/-- Every pair witnessing `worstCaseSep α n` when `2 ≤ |α|` and `1 ≤ n` gives `sepNat ≤ worstCaseSep`. -/
theorem worstCaseSep_eq_zero_of_card_le_one {α : Type*} [Fintype α] [Nonempty α]
    (hcard : Fintype.card α ≤ 1) (n : ℕ) : worstCaseSep α n = 0 := by
  unfold worstCaseSep
  have hsub : Subsingleton α := Fintype.card_le_one_iff_subsingleton.mp hcard
  have hemp : ((Finset.univ : Finset ((Fin n → α) × (Fin n → α))).filter fun p => p.1 ≠ p.2) = ∅ := by
    ext ⟨a, b⟩; simp [Subsingleton.elim a b]
  rw [hemp, Finset.sup_empty]; rfl

/-- **DESW '11 Proposition 2 (Alphabet Independence):** For every finite alphabet `α` with
`|α| ≥ 2` and every `n : ℕ`, `S_α(n) = S_2(n)`. -/
theorem worstCaseSep_alphabet_indep (α : Type*) [Fintype α] [Nonempty α]
    (hcard : 2 ≤ Fintype.card α) (n : ℕ) :
    worstCaseSep α n = worstCaseSep Bool n := by
  classical
  apply le_antisymm
  · unfold worstCaseSep
    apply Finset.sup_le; intro ⟨f, g⟩ hfg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfg
    split_ifs with hne
    · have hex : ∃ i : Fin n, f i ≠ g i := by
        by_contra hno; push Not at hno; exact hfg (funext hno)
      obtain ⟨i₀, hi₀⟩ := hex
      let proj : α → Bool := fun c => decide (c = f i₀)
      let f' : Fin n → Bool := proj ∘ f
      let g' : Fin n → Bool := proj ∘ g
      have hne' : List.ofFn f' ≠ List.ofFn g' := by
        rw [list_ofFn_ne_iff]; intro heq
        have h0 := congrFun heq i₀
        dsimp only [f', g', Function.comp_apply, proj] at h0
        have htrue : decide (g i₀ = f i₀) = true := h0 ▸ decide_eq_true rfl
        exact hi₀ (of_decide_eq_true htrue).symm
      obtain ⟨M, hw, hx⟩ := sepNat_spec (List.ofFn f') (List.ofFn g') hne'
      let M' := M.comap proj
      have hw' : List.ofFn f ∈ M'.accepts := by
        have hmap : (List.ofFn f).map proj = List.ofFn f' := List.map_ofFn
        rw [dfa_comap_mem_accepts M proj (List.ofFn f), hmap]; exact hw
      have hx' : List.ofFn g ∉ M'.accepts := by
        have hmap : (List.ofFn g).map proj = List.ofFn g' := List.map_ofFn
        rw [dfa_comap_mem_accepts M proj (List.ofFn g), hmap]; exact hx
      have hle1 : sepNat (List.ofFn f) (List.ofFn g) hne ≤ sepNat (List.ofFn f') (List.ofFn g') hne' := by
        simpa using sepNat_le_card hne M' hw' hx'
      exact hle1.trans (sepNat_le_worstCaseSep (by simp) (by simp) hne')
    · exact Nat.zero_le _
  · obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card α)
    let emb : Bool → α := fun t => if t then a else b
    have hemb_inj : Function.Injective emb := by
      intro x y hxy
      cases x <;> cases y <;> simp_all [emb, hab.symm]
    unfold worstCaseSep
    apply Finset.sup_le; intro ⟨f, g⟩ hfg; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfg
    split_ifs with hne
    · let f' : Fin n → α := emb ∘ f
      let g' : Fin n → α := emb ∘ g
      have hne' : List.ofFn f' ≠ List.ofFn g' := by
        rw [list_ofFn_ne_iff]; intro heq; apply hfg
        funext i
        exact hemb_inj (congrFun heq i)
      obtain ⟨M, hw, hx⟩ := sepNat_spec (List.ofFn f') (List.ofFn g') hne'
      let M' := M.comap emb
      have hw' : List.ofFn f ∈ M'.accepts := by
        have hmap : (List.ofFn f).map emb = List.ofFn f' := List.map_ofFn
        rw [dfa_comap_mem_accepts M emb (List.ofFn f), hmap]; exact hw
      have hx' : List.ofFn g ∉ M'.accepts := by
        have hmap : (List.ofFn g).map emb = List.ofFn g' := List.map_ofFn
        rw [dfa_comap_mem_accepts M emb (List.ofFn g), hmap]; exact hx
      have hle1 : sepNat (List.ofFn f) (List.ofFn g) hne ≤ sepNat (List.ofFn f') (List.ofFn g') hne' := by
        simpa using sepNat_le_card hne M' hw' hx'
      exact hle1.trans (sepNat_le_worstCaseSep (by simp) (by simp) hne')
    · exact Nat.zero_le _

/-- Prefix-accepting DFA for a pattern `p`: accepts iff `p` is a prefix of the input,
using `p.length + 2` states. -/
def prefixDFA {α : Type u} [DecidableEq α] (p : List α) : DFA α (Fin (p.length + 2)) where
  step s a := if h : s.val < p.length then
      if a = p[s.val] then ⟨s.val + 1, by omega⟩ else ⟨p.length + 1, by omega⟩
    else if s.val = p.length then ⟨p.length, by omega⟩
    else ⟨p.length + 1, by omega⟩
  start := ⟨0, by omega⟩
  accept := {⟨p.length, by omega⟩}

private theorem prefixDFA_evalFrom_prefix {α : Type u} [DecidableEq α] (p u : List α) (hu : u <+: p) :
    (prefixDFA p).evalFrom ⟨0, by omega⟩ u = ⟨u.length, by have := hu.length_le; omega⟩ := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    have hu0 : u <+: p := List.IsPrefix.trans ⟨[a], rfl⟩ hu
    have hulen : u.length < p.length := by
      have := hu.length_le; simp at this; omega
    rw [DFA.evalFrom_append_singleton, ih hu0]
    obtain ⟨t, ht⟩ := hu
    have hpa : p[u.length]'hulen = a := by
      have hlen_p : (u ++ [a] ++ t).length = p.length := congrArg List.length ht
      have h1 : (u ++ [a] ++ t)[u.length]'(by rw [hlen_p]; exact hulen) = a := by simp [List.append_assoc]
      have h2 : (u ++ [a] ++ t)[u.length]'(by rw [hlen_p]; exact hulen) = p[u.length]'hulen := by congr 1
      exact h2.symm.trans h1
    simp [prefixDFA, hulen, hpa]

private theorem prefixDFA_evalFrom_accept_absorb {α : Type u} [DecidableEq α] (p t : List α) :
    (prefixDFA p).evalFrom ⟨p.length, by omega⟩ t = ⟨p.length, by omega⟩ := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [DFA.evalFrom_cons]
    have hs : (prefixDFA p).step ⟨p.length, by omega⟩ a = ⟨p.length, by omega⟩ := by simp [prefixDFA]
    rw [hs]; exact ih

private theorem prefixDFA_evalFrom_sink_absorb {α : Type u} [DecidableEq α] (p t : List α) :
    (prefixDFA p).evalFrom ⟨p.length + 1, by omega⟩ t = ⟨p.length + 1, by omega⟩ := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    rw [DFA.evalFrom_cons]
    have hs : (prefixDFA p).step ⟨p.length + 1, by omega⟩ a = ⟨p.length + 1, by omega⟩ := by simp [prefixDFA]
    rw [hs]; exact ih

/-- `prefixDFA p` accepts `w` iff `p` is a prefix of `w`. -/
theorem prefixDFA_mem_accepts_iff {α : Type u} [DecidableEq α] (p w : List α) :
    w ∈ (prefixDFA p).accepts ↔ p <+: w := by
  constructor
  · intro hw
    rw [DFA.mem_accepts, DFA.eval] at hw
    change (prefixDFA p).evalFrom ⟨0, by omega⟩ w = ⟨p.length, by omega⟩ at hw
    by_contra hnot
    by_cases hlen : w.length < p.length
    · rcases list_take_eq_or_first_diff w p w.length le_rfl (le_of_lt hlen) with htake | ⟨i, hiw, hti, hne⟩
      · have hp : w <+: p := by rw [List.prefix_iff_eq_take]; simpa using htake
        rw [prefixDFA_evalFrom_prefix p w hp] at hw
        have : w.length = p.length := congrArg Fin.val hw
        omega
      · have hsplit : w = w.take i ++ w[i] :: w.drop (i + 1) := by
          conv_lhs => rw [← List.take_append_drop i w]
          congr 1; rw [List.drop_eq_getElem_cons hiw]
        have hp' : w.take i <+: p := by rw [hti]; exact List.take_prefix i p
        rw [hsplit] at hw
        rw [DFA.evalFrom_of_append, prefixDFA_evalFrom_prefix p (w.take i) hp', DFA.evalFrom_cons] at hw
        have hlen_t : (w.take i).length = i := List.length_take_of_le hiw.le
        have hstep : (prefixDFA p).step ⟨(w.take i).length, by omega⟩ w[i] = ⟨p.length + 1, by omega⟩ := by
          simp [prefixDFA, hlen_t, show i < p.length by omega, hne]
        rw [hstep, prefixDFA_evalFrom_sink_absorb] at hw
        have : p.length + 1 = p.length := congrArg Fin.val hw
        omega
    · have hle : p.length ≤ w.length := Nat.le_of_not_lt hlen
      rcases list_take_eq_or_first_diff w p p.length hle le_rfl with htake | ⟨i, hip, hti, hne⟩
      · apply hnot; rw [List.prefix_iff_eq_take]; exact (by simpa using htake : w.take p.length = p).symm
      · have hiw : i < w.length := by omega
        have hsplit : w = w.take i ++ w[i] :: w.drop (i + 1) := by
          conv_lhs => rw [← List.take_append_drop i w]
          congr 1; rw [List.drop_eq_getElem_cons hiw]
        have hp' : w.take i <+: p := by rw [hti]; exact List.take_prefix i p
        rw [hsplit] at hw
        rw [DFA.evalFrom_of_append, prefixDFA_evalFrom_prefix p (w.take i) hp', DFA.evalFrom_cons] at hw
        have hlen_t : (w.take i).length = i := List.length_take_of_le hiw.le
        have hstep : (prefixDFA p).step ⟨(w.take i).length, by omega⟩ w[i] = ⟨p.length + 1, by omega⟩ := by
          simp [prefixDFA, hlen_t, hip, hne]
        rw [hstep, prefixDFA_evalFrom_sink_absorb] at hw
        have : p.length + 1 = p.length := congrArg Fin.val hw
        omega
  · rintro ⟨t, rfl⟩
    rw [DFA.mem_accepts, DFA.eval, DFA.evalFrom_of_append]
    change (prefixDFA p).evalFrom ((prefixDFA p).evalFrom ⟨0, by omega⟩ p) t = ⟨p.length, by omega⟩
    rw [prefixDFA_evalFrom_prefix p p (List.prefix_refl p)]; exact prefixDFA_evalFrom_accept_absorb p t

/-- **DESW '11 Proposition 4:** If `w` and `x` differ at `0`-based index `i` (i.e., `d = i + 1`
symbols from the start), then `sepNat w x ≤ i + 3` (`= d + 2`). -/
theorem sep_le_prefix_diff {α : Type u} [Fintype α] [Nonempty α] {w x : List α} (hne : w ≠ x)
    {i : ℕ} (hiw : i < w.length) (hix : i < x.length) (hdiff : w[i] ≠ x[i]) :
    sepNat w x hne ≤ i + 3 := by
  classical
  let p := w.take (i + 1)
  have hlen_p : p.length = i + 1 := List.length_take_of_le hiw
  have hpw : p <+: w := List.take_prefix (i + 1) w
  have hpx : ¬ (p <+: x) := by
    intro ⟨t, ht⟩
    have h1 : p[i]'(by omega) = w[i] := List.getElem_take
    have h2 : p[i]'(by omega) = x[i] := by
      have : (p ++ t)[i]'(by simp [ht] at hix ⊢; omega) = x[i] := by congr 1
      rw [← this]; simp [List.getElem_append_left (by omega : i < p.length)]
    exact hdiff (h1.symm.trans h2)
  have hsep := sepNat_le_of_fin hne (prefixDFA p) ((prefixDFA_mem_accepts_iff p w).mpr hpw)
    (fun hx => hpx ((prefixDFA_mem_accepts_iff p x).mp hx))
  omega

/-- Largest `j ≤ s.length` such that `s.take j` is a suffix of `u`, computed constructively via
`Finset.max`. -/
def longestPrefSuffix {α : Type*} [DecidableEq α] (s u : List α) : Fin (s.length + 1) :=
  let good : Finset ℕ := (Finset.range (s.length + 1)).filter fun j => s.take j <:+ u
  have h0 : 0 ∈ good := by simp [good]
  ⟨good.max' ⟨0, h0⟩, by
    have hm := good.max'_mem ⟨0, h0⟩
    simp only [good, Finset.mem_filter, Finset.mem_range] at hm; exact hm.1⟩

private theorem longestPrefSuffix_isSuffix {α : Type*} [DecidableEq α] (s u : List α) :
    s.take (longestPrefSuffix s u).val <:+ u := by
  unfold longestPrefSuffix
  have h0 : 0 ∈ (Finset.range (s.length + 1)).filter fun j => s.take j <:+ u := by simp
  exact ((Finset.mem_filter.mp (Finset.max'_mem _ ⟨0, h0⟩))).2

private theorem le_longestPrefSuffix {α : Type*} [DecidableEq α] (s u : List α) {j : ℕ}
    (hj : j ≤ s.length) (hsuf : s.take j <:+ u) : j ≤ (longestPrefSuffix s u).val := by
  unfold longestPrefSuffix
  apply Finset.le_max'; simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨Nat.lt_succ_of_le hj, hsuf⟩

private theorem longestPrefSuffix_eq_length_iff {α : Type*} [DecidableEq α] (s u : List α) :
    (longestPrefSuffix s u).val = s.length ↔ s <:+ u := by
  constructor
  · intro h
    have hs := longestPrefSuffix_isSuffix s u
    rwa [h, List.take_length] at hs
  · intro hs
    exact le_antisymm (Nat.lt_succ_iff.mp (longestPrefSuffix s u).isLt)
      (le_longestPrefSuffix s u le_rfl (by simpa using hs))

private theorem longestPrefSuffix_append_singleton {α : Type*} [DecidableEq α] (s u : List α) (a : α) :
    longestPrefSuffix s (u ++ [a]) = longestPrefSuffix s (s.take (longestPrefSuffix s u).val ++ [a]) := by
  ext; apply le_antisymm
  · have hstep := longestPrefSuffix_isSuffix s (u ++ [a])
    have hj_le : (longestPrefSuffix s (u ++ [a])).val ≤ s.length :=
      Nat.lt_succ_iff.mp (longestPrefSuffix s (u ++ [a])).isLt
    by_cases hj0 : (longestPrefSuffix s (u ++ [a])).val = 0
    · rw [hj0]; exact Nat.zero_le _
    · obtain ⟨j', hj_val'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
      have hj_val : (longestPrefSuffix s (u ++ [a])).val = j' + 1 := by simpa [Nat.succ_eq_add_one] using hj_val'
      have hj1_le : j' + 1 ≤ s.length := by rw [← hj_val]; exact hj_le
      have hj'_lt : j' < s.length := by omega
      have hsuf_succ : s.take (j' + 1) <:+ u ++ [a] := by rw [← hj_val]; exact hstep
      have htake_split : s.take (j' + 1) = s.take j' ++ [s[j']'hj'_lt] := List.take_succ_eq_append_getElem hj'_lt
      have hsuf_a : s.take j' ++ [s[j']'hj'_lt] <:+ u ++ [a] := by rwa [← htake_split]
      obtain ⟨p, hp⟩ := hsuf_a
      have hleft : (p ++ s.take j') ++ [s[j']'hj'_lt] = u ++ [a] := by simpa [List.append_assoc] using hp
      have hsuf_j' : s.take j' <:+ u := ⟨p, List.append_inj_left' hleft (by simp)⟩
      have ha_eq : s[j']'hj'_lt = a := by
        have hsing : [s[j']'hj'_lt] = [a] := List.append_inj_right' hleft (by simp)
        simpa using hsing
      have hj'_le_lps : j' ≤ (longestPrefSuffix s u).val := le_longestPrefSuffix s u (by omega) hsuf_j'
      have hsuf_k := longestPrefSuffix_isSuffix s u
      have hsuf_in : s.take j' <:+ s.take (longestPrefSuffix s u).val := by
        obtain ⟨q, hq⟩ := hsuf_k
        obtain ⟨p0, hp0⟩ := hsuf_j'
        have hlen_j' : (s.take j').length ≤ (s.take (longestPrefSuffix s u).val).length := by
          simp only [List.length_take]; exact min_le_min hj'_le_lps le_rfl
        have heq_len : p0.length + (s.take j').length =
            q.length + (s.take (longestPrefSuffix s u).val).length := by
          have := congrArg List.length (hp0.trans hq.symm)
          simpa [List.length_append] using this
        have hdrop := congrArg (List.drop q.length) (hp0.trans hq.symm)
        have hdrop_r : List.drop q.length (q ++ s.take (longestPrefSuffix s u).val) =
            s.take (longestPrefSuffix s u).val := by simp
        have hdrop_l : List.drop q.length (p0 ++ s.take j') =
            List.drop q.length p0 ++ s.take j' := List.drop_append_of_le_length (by omega)
        rw [hdrop_l, hdrop_r] at hdrop; exact ⟨List.drop q.length p0, hdrop⟩
      have hj'_suf : s.take (j' + 1) <:+ s.take (longestPrefSuffix s u).val ++ [a] := by
        rw [htake_split, ha_eq]
        obtain ⟨t, ht⟩ := hsuf_in
        refine ⟨t, ?_⟩
        rw [← List.append_assoc, ht]
      rw [hj_val]; exact le_longestPrefSuffix s _ hj1_le hj'_suf
  · exact le_longestPrefSuffix s (u ++ [a]) (Nat.lt_succ_iff.mp (longestPrefSuffix s _).isLt)
      (List.IsSuffix.trans (longestPrefSuffix_isSuffix s _) (by
        obtain ⟨q, hq⟩ := longestPrefSuffix_isSuffix s u
        refine ⟨q, ?_⟩
        rw [← List.append_assoc, hq]))

/-- Suffix-recognizing `DFA` for pattern `s` with `s.length + 1` states: after reading `u`,
the state is `longestPrefSuffix s u`. -/
def suffixMatcherDFA {α : Type*} [DecidableEq α] (s : List α) : DFA α (Fin (s.length + 1)) where
  step k a := longestPrefSuffix s (s.take k.val ++ [a])
  start := ⟨0, Nat.zero_lt_succ s.length⟩
  accept := {⟨s.length, Nat.lt_succ_self s.length⟩}

private theorem suffixMatcherDFA_eval {α : Type*} [DecidableEq α] (s u : List α) :
    (suffixMatcherDFA s).eval u = longestPrefSuffix s u := by
  induction u using List.reverseRecOn with
  | nil =>
    simp only [DFA.eval, DFA.evalFrom_nil, suffixMatcherDFA]; ext; dsimp only
    symm
    have hs := longestPrefSuffix_isSuffix s []
    obtain ⟨q, hq⟩ := hs
    have hlen := congrArg List.length hq
    simp only [List.length_append, List.length_nil, List.length_take] at hlen
    have hj : (longestPrefSuffix s []).val ≤ s.length := Nat.lt_succ_iff.mp (longestPrefSuffix s []).isLt
    omega
  | append_singleton u a ih =>
    rw [DFA.eval_append_singleton, ih]; exact (longestPrefSuffix_append_singleton s u a).symm

/-- `suffixMatcherDFA s` accepts `w` iff `s` is a suffix of `w`. -/
theorem suffixMatcherDFA_mem_accepts_iff {α : Type*} [DecidableEq α] (s w : List α) :
    w ∈ (suffixMatcherDFA s).accepts ↔ s <:+ w := by
  rw [DFA.mem_accepts, suffixMatcherDFA_eval]; simp only [suffixMatcherDFA, Set.mem_singleton_iff, Fin.ext_iff]
  exact longestPrefSuffix_eq_length_iff s w

/-- **DESW '11 Proposition 5:** If `w` and `x` differ in a symbol `d` positions from the end
(i.e. `s = w.drop (w.length - d)` has length `d`, `s <:+ w`, and `¬ (s <:+ x)`), then
`sepNat w x ≤ d + 1`. -/
theorem sep_le_suffix_diff {α : Type u} [Fintype α] [Nonempty α] {w x : List α} (hne : w ≠ x)
    {s : List α} (hsw : s <:+ w) (hsx : ¬ (s <:+ x)) :
    sepNat w x hne ≤ s.length + 1 := by
  classical
  exact sepNat_le_of_fin hne (suffixMatcherDFA s) ((suffixMatcherDFA_mem_accepts_iff s w).mpr hsw)
    (fun hx => hsx ((suffixMatcherDFA_mem_accepts_iff s x).mp hx))

private lemma desw_avg_sum_identity (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range n, (i + 3) * (k - 1) * k ^ (n - 1 - i)) + (n + 2) =
      3 * k ^ n + ∑ j ∈ Finset.Ico 1 n, k ^ j := by
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [Finset.range_one, Finset.sum_singleton, zero_add, Nat.sub_self, pow_zero, mul_one,
      Finset.Ico_self, Finset.sum_empty, add_zero, pow_one]
    omega
  | succ m hm ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ i ∈ Finset.range m, (i + 3) * (k - 1) * k ^ (m + 1 - 1 - i) =
        k * ∑ i ∈ Finset.range m, (i + 3) * (k - 1) * k ^ (m - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      simp only [Finset.mem_range] at hi
      have hexp : m + 1 - 1 - i = (m - 1 - i) + 1 := by omega
      rw [hexp, pow_succ']; ring
    have hlast : (m + 3) * (k - 1) * k ^ (m + 1 - 1 - m) = (m + 3) * (k - 1) := by simp
    have hico : ∑ j ∈ Finset.Ico 1 (m + 1), k ^ j = (∑ j ∈ Finset.Ico 1 m, k ^ j) + k ^ m := by
      rw [Finset.sum_Ico_succ_top hm]
    have hgeom : (k - 1) * ∑ j ∈ Finset.Ico 1 m, k ^ j + k = k ^ m := by
      clear ih hsplit hlast hico
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ r hr ihr =>
        rw [Finset.sum_Ico_succ_top hr, mul_add, add_right_comm, ihr, pow_succ']
        zify [show 1 ≤ k by omega]
        ring
    rw [hsplit, hlast, hico, pow_succ']
    have ihk := congrArg (k * ·) ih
    zify [show 1 ≤ k by omega] at ih ihk hgeom ⊢
    nlinarith

private lemma desw_geom_ico_le (k n : ℕ) (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (∑ j ∈ Finset.Ico 1 n, k ^ j) + 1 ≤ k ^ n := by
  induction n, hn using Nat.le_induction with
  | base => simp; omega
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    have hk_pow : k ^ m + k ^ m ≤ k ^ (m + 1) := by
      rw [pow_succ']
      nlinarith [show 0 < k ^ m by positivity]
    have h2 : 1 ≤ k ^ m := Nat.one_le_pow m k (by omega)
    omega

open Classical in
/-- **DESW '11 Proposition 3 (Average Case):** Over any finite alphabet `α` of size `k ≥ 2` and
any length `n ≥ 1`, the sum of `sepNat` over all pairs of distinct length-`n` words is at most
`4` times the number of such pairs (expected separating DFA size `≤ 4`). -/
theorem average_case_sep_le_4 (α : Type*) [Fintype α] [Nonempty α] (hcard : 2 ≤ Fintype.card α)
    (n : ℕ) (hn : 1 ≤ n) :
    let pairs := (Finset.univ : Finset ((Fin n → α) × (Fin n → α))).filter fun p => p.1 ≠ p.2
    ∑ p ∈ pairs, (if h : List.ofFn p.1 ≠ List.ofFn p.2
        then sepNat (List.ofFn p.1) (List.ofFn p.2) h else 0) ≤ 4 * pairs.card := by
  intro pairs
  let k := Fintype.card α
  let diffSet (p : (Fin n → α) × (Fin n → α)) : Finset (Fin n) := Finset.univ.filter fun i : Fin n => p.1 i ≠ p.2 i
  let firstDiff (p : (Fin n → α) × (Fin n → α)) : ℕ :=
    if h : (diffSet p).Nonempty then ((diffSet p).min' h).val else n
  have hbound : ∀ p ∈ pairs, (if h : List.ofFn p.1 ≠ List.ofFn p.2
        then sepNat (List.ofFn p.1) (List.ofFn p.2) h else 0) ≤ firstDiff p + 3 := by
    intro ⟨f, g⟩ hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : List.ofFn f ≠ List.ofFn g := list_ofFn_ne_iff.mpr hp
    split_ifs with hc
    · have hds : (diffSet (f, g)).Nonempty := by
        by_contra hem
        rw [Finset.not_nonempty_iff_eq_empty] at hem; apply hp; funext i
        by_contra hi
        have : i ∈ diffSet (f, g) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
        rw [hem] at this; exact Finset.notMem_empty i this
      have hmem : (diffSet (f, g)).min' hds ∈ diffSet (f, g) := Finset.min'_mem _ hds
      have hdiff_i : f ((diffSet (f, g)).min' hds) ≠ g ((diffSet (f, g)).min' hds) := (Finset.mem_filter.mp hmem).2
      have hfd : firstDiff (f, g) = ((diffSet (f, g)).min' hds).val := by simp [firstDiff, hds]
      rw [hfd]; exact sep_le_prefix_diff hc
        (i := ((diffSet (f, g)).min' hds).val) (by simp) (by simp) (by simpa using hdiff_i)
    · exact absurd hne hc
  have hsum_le : (∑ p ∈ pairs, if h : List.ofFn p.1 ≠ List.ofFn p.2
      then sepNat (List.ofFn p.1) (List.ofFn p.2) h else 0) ≤
      ∑ i ∈ Finset.range n, (i + 3) * (pairs.filter fun p => firstDiff p = i).card := by
    calc _ ≤ ∑ p ∈ pairs, (firstDiff p + 3) := Finset.sum_le_sum hbound
      _ = ∑ i ∈ Finset.range n, ∑ p ∈ pairs.filter (fun p => firstDiff p = i), (firstDiff p + 3) := by
          rw [← Finset.sum_fiberwise_of_maps_to (t := Finset.range n) (g := firstDiff)
            (f := fun p => firstDiff p + 3)]
          intro ⟨f, g⟩ hp; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_range, firstDiff]
          split_ifs with h
          · exact (Finset.min' _ h).isLt
          · exfalso; apply h; by_contra hem
            apply hp; funext i; by_contra hi
            exact hem ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
      _ = _ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_congr rfl (fun p hp => by
            have := (Finset.mem_filter.mp hp).2; rw [this])]
          simp [Finset.sum_const, smul_eq_mul, mul_comm]
  have hfiber_card : ∀ i ∈ Finset.range n,
      (pairs.filter fun p => firstDiff p = i).card = k ^ n * (k - 1) * k ^ (n - 1 - i) := by
    intro i hi; simp only [Finset.mem_range] at hi
    let S_i := Finset.univ.filter fun p : (Fin n → α) × (Fin n → α) =>
      (∀ j : Fin n, j.val < i → p.1 j = p.2 j) ∧ p.1 ⟨i, hi⟩ ≠ p.2 ⟨i, hi⟩
    have hEq : pairs.filter (fun p => firstDiff p = i) = S_i := by
      ext ⟨f, g⟩; simp only [pairs, Finset.mem_filter, Finset.mem_univ, true_and, S_i]; constructor
      · rintro ⟨hne, hfd⟩
        have hds : (diffSet (f, g)).Nonempty := by
          by_contra hno; apply hne; funext j; by_contra hj
          exact hno ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
        have hm : (diffSet (f, g)).min' hds = ⟨i, hi⟩ := by ext; simpa [firstDiff, hds] using hfd
        refine ⟨fun j hj => ?_, ?_⟩
        · by_contra hne_j
          have hmem_j : j ∈ diffSet (f, g) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne_j⟩
          have hle := Finset.min'_le (diffSet (f, g)) j hmem_j
          rw [hm] at hle
          have hle_val : i ≤ j.val := hle
          omega
        · have hmem := Finset.min'_mem (diffSet (f, g)) hds
          rw [hm] at hmem; exact (Finset.mem_filter.mp hmem).2
      · rintro ⟨hpre, hdiff⟩
        have hne : f ≠ g := fun h => hdiff (congrFun h ⟨i, hi⟩)
        refine ⟨hne, ?_⟩
        have hmem_i : (⟨i, hi⟩ : Fin n) ∈ diffSet (f, g) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨i, hi⟩ : Fin n), hdiff⟩
        have hds : (diffSet (f, g)).Nonempty := ⟨⟨i, hi⟩, hmem_i⟩
        have hm_le : ((diffSet (f, g)).min' hds).val ≤ i :=
          Fin.val_le_of_le (Finset.min'_le (diffSet (f, g)) ⟨i, hi⟩ hmem_i)
        have hm_ge : i ≤ ((diffSet (f, g)).min' hds).val := by
          by_contra hlt
          have hlt' : ((diffSet (f, g)).min' hds).val < i := Nat.lt_of_not_ge hlt
          have hmem := (Finset.mem_filter.mp (Finset.min'_mem (diffSet (f, g)) hds)).2
          exact hmem (hpre _ hlt')
        simp only [firstDiff, hds, ↓reduceDIte]; omega
    rw [hEq]
    let toEmb (p : (Fin n → α) × (Fin n → α)) : (Fin n → α) × α × (Fin (n - 1 - i) → α) :=
      (p.1, p.2 ⟨i, hi⟩, fun j => p.2 ⟨i + 1 + j.val, by omega⟩)
    let T_i : Finset ((Fin n → α) × α × (Fin (n - 1 - i) → α)) :=
      Finset.univ.filter fun q => q.1 ⟨i, hi⟩ ≠ q.2.1
    have hcard_Si : S_i.card = T_i.card := by
      refine Finset.card_bij (fun p _ => toEmb p)
        (fun p hp => by
          simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and] at hp; simpa [T_i, toEmb] using hp.2)
        (fun ⟨p1, p2⟩ hp ⟨q1, q2⟩ hq hpq => by
          simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
          simp only [toEmb, Prod.mk.injEq] at hpq
          obtain ⟨rfl, ha, htail⟩ := hpq
          congr 1; funext j
          rcases lt_trichotomy j.val i with hj | hji | hj
          · exact (hp.1 j hj).symm.trans (hq.1 j hj)
          · have : j = ⟨i, hi⟩ := Fin.ext hji; subst this; exact ha
          · have hj_gt : i < j.val := hj
            have hji : j.val - i - 1 < n - 1 - i := by omega
            have happ := congrFun htail ⟨j.val - i - 1, hji⟩
            have hj_eq : (⟨i + 1 + (j.val - i - 1), by omega⟩ : Fin n) = j := Fin.ext (by dsimp; omega)
            simpa [hj_eq] using happ)
        (fun ⟨q1, a, q2⟩ hq => by
          simp only [T_i, Finset.mem_filter, Finset.mem_univ, true_and] at hq
          let g : Fin n → α := fun j =>
            if h1 : j.val < i then q1 j else if h2 : j.val = i then a else q2 ⟨j.val - i - 1, by omega⟩
          refine ⟨(q1, g), ?_, ?_⟩
          · simp only [S_i, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun j hj => by simp [g, hj], by simpa [g] using hq⟩
          · simp only [toEmb, Prod.mk.injEq, true_and]
            refine ⟨by simp [g], funext fun j => ?_⟩
            have h1 : ¬ i + 1 + j.val < i := by omega
            have h2 : i + 1 + j.val ≠ i := by omega
            simp only [g, h1, h2, ↓reduceDIte]
            congr 1; ext; dsimp; omega)
    have hcard_Ti : T_i.card = k ^ n * (k - 1) * k ^ (n - 1 - i) := by
      let T_eq := Finset.univ.filter fun q : (Fin n → α) × α × (Fin (n - 1 - i) → α) => q.1 ⟨i, hi⟩ = q.2.1
      have hsub : T_i.card + T_eq.card = k ^ n * k * k ^ (n - 1 - i) := by
        have hu := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset
            ((Fin n → α) × α × (Fin (n - 1 - i) → α)))) (p := fun q => q.1 ⟨i, hi⟩ ≠ q.2.1)
        simpa [T_i, T_eq, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, k, not_not, mul_assoc] using hu
      have heq_card : T_eq.card = k ^ n * k ^ (n - 1 - i) := by
        trans (Finset.univ : Finset ((Fin n → α) × (Fin (n - 1 - i) → α))).card
        · refine Finset.card_bij (fun q _ => (q.1, q.2.2)) (fun _ _ => Finset.mem_univ _)
            (fun ⟨a1, a2, a3⟩ ha ⟨b1, b2, b3⟩ hb h => by
              simp only [T_eq, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
              exact Prod.ext rfl (Prod.ext (ha.symm.trans hb) rfl))
            (fun ⟨q1, q2⟩ _ => ⟨(q1, q1 ⟨i, hi⟩, q2), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
        · simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, k]
      rw [heq_card] at hsub
      have hk1 : 1 ≤ k := by omega
      zify [hk1] at hsub ⊢
      linear_combination hsub
    rw [hcard_Si, hcard_Ti]
  have hpairs_card : pairs.card = k ^ n * (k ^ n - 1) := by
    let Peq := Finset.univ.filter fun p : (Fin n → α) × (Fin n → α) => p.1 = p.2
    have hdiag : Peq.card = k ^ n := by
      trans (Finset.univ : Finset (Fin n → α)).card
      · refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
          (fun ⟨a1, a2⟩ ha ⟨b1, b2⟩ hb h => by
            simp only [Peq, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
            cases h; exact Prod.ext rfl (ha.symm.trans hb))
          (fun f _ => ⟨(f, f), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      · simp [Finset.card_univ, Fintype.card_fin, k]
    have hu := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset
        ((Fin n → α) × (Fin n → α)))) (p := fun p => p.1 ≠ p.2)
    have hu' : pairs.card + Peq.card = k ^ n * k ^ n := by
      simpa [pairs, Peq, not_not, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, k] using hu
    rw [hdiag] at hu'
    have h1 : 1 ≤ k ^ n := Nat.one_le_pow n k (by omega)
    zify [h1] at hu' ⊢
    linear_combination hu'
  have hfinal_alg : ∑ i ∈ Finset.range n, (i + 3) * (k ^ n * (k - 1) * k ^ (n - 1 - i)) ≤
      4 * (k ^ n * (k ^ n - 1)) := by
    have hfactor : ∑ i ∈ Finset.range n, (i + 3) * (k ^ n * (k - 1) * k ^ (n - 1 - i)) =
        k ^ n * ∑ i ∈ Finset.range n, (i + 3) * (k - 1) * k ^ (n - 1 - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hfactor, mul_left_comm]
    refine Nat.mul_le_mul_left _ ?_
    have h1 := desw_avg_sum_identity k n hcard hn
    have h2 := desw_geom_ico_le k n hcard hn
    omega
  calc _ ≤ ∑ i ∈ Finset.range n, (i + 3) * (pairs.filter fun p => firstDiff p = i).card := hsum_le
    _ = ∑ i ∈ Finset.range n, (i + 3) * (k ^ n * (k - 1) * k ^ (n - 1 - i)) := by
        refine Finset.sum_congr rfl fun i hi => by rw [hfiber_card i hi]
    _ ≤ 4 * (k ^ n * (k ^ n - 1)) := hfinal_alg
    _ = 4 * pairs.card := by rw [hpairs_card]

/-! ## Section 2: `4.4 ln n` Prime Lemma, Unequal-Length `O(log n)`, & `GK '86` `o(n)` Separation -/

private theorem primes_131_all_prime :
    ∀ p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73,
      79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] : List ℕ), Nat.Prime p := by
  intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl <;> norm_num

private theorem list_prod_dvd_finset_prod (s : Finset ℕ) :
    ∀ (L : List ℕ), L.Nodup → (∀ p ∈ L, p ∈ s) → L.prod ∣ ∏ p ∈ s, p
  | [], _, _ => one_dvd _
  | p :: L, hnd, hmem => by
    have hp_s : p ∈ s := hmem p (by simp)
    have hnot : p ∉ L := (List.nodup_cons.mp hnd).1
    have hdvd : L.prod ∣ ∏ q ∈ s.erase p, q :=
      list_prod_dvd_finset_prod (s.erase p) L (List.nodup_cons.mp hnd).2 fun q hq =>
        Finset.mem_erase.mpr ⟨fun heq => hnot (heq ▸ hq), hmem q (by simp [hq])⟩
    have hmul := Finset.mul_prod_erase s (fun q : ℕ => q) hp_s
    rw [List.prod_cons, ← hmul]; exact mul_dvd_mul_left p hdvd

private theorem primorial_ge_of_list (k : ℕ) (L : List ℕ) (hnd : L.Nodup)
    (hmem : ∀ p ∈ L, Nat.Prime p ∧ p ≤ k) : L.prod ≤ _root_.primorial k := by
  apply Nat.le_of_dvd (_root_.primorial_pos k); rw [_root_.primorial]; apply list_prod_dvd_finset_prod
  · exact hnd
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_range]; exact ⟨Nat.lt_succ_of_le (hmem p hp).2, (hmem p hp).1⟩

private theorem mem_primes131_le {k : ℕ} {L : List ℕ}
    (h1 : L.all (fun p => decide (p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
      59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131] : List ℕ))) = true)
    (h2 : L.all (fun p => decide (p ≤ k)) = true) :
    ∀ p ∈ L, Nat.Prime p ∧ p ≤ k := fun p hp =>
  ⟨primes_131_all_prime p (of_decide_eq_true (List.all_eq_true.mp h1 p hp)),
    of_decide_eq_true (List.all_eq_true.mp h2 p hp)⟩

private theorem primorial_3_ge : 6 ≤ _root_.primorial 3 := by
  have h := primorial_ge_of_list 3 [2, 3] (by decide) (mem_primes131_le (by decide) (by decide))
  norm_num at h; exact h

private theorem primorial_7_ge : 210 ≤ _root_.primorial 7 := by
  have h := primorial_ge_of_list 7 [2, 3, 5, 7] (by decide) (mem_primes131_le (by decide) (by decide))
  norm_num at h; exact h

private theorem primorial_23_ge : 223092870 ≤ _root_.primorial 23 := by
  have h := primorial_ge_of_list 23 [2, 3, 5, 7, 11, 13, 17, 19, 23] (by decide)
    (mem_primes131_le (by decide) (by decide))
  norm_num at h; exact h

private theorem primorial_29_ge : 6469693230 ≤ _root_.primorial 29 := by
  have h := primorial_ge_of_list 29 [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] (by decide)
    (mem_primes131_le (by decide) (by decide))
  norm_num at h; exact h

private theorem primorial_89_ge : 23768741896345550770650537601358310 ≤ _root_.primorial 89 := by
  have h := primorial_ge_of_list 89
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]
      (by decide) (mem_primes131_le (by decide) (by decide))
  norm_num at h; exact h

private theorem primorial_131_ge :
    525896479052627740771371797072411912900610967452630 ≤ _root_.primorial 131 := by
  have h := primorial_ge_of_list 131
      [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89,
       97, 101, 103, 107, 109, 113, 127, 131] (by decide) (mem_primes131_le (by decide) (by decide))
  norm_num at h; exact h

private theorem dvd_sub_of_mod_eq {a b p : ℕ} (hab : a ≤ b) (hm : a % p = b % p) :
    p ∣ b - a := by
  rw [← Nat.ModEq, Nat.modEq_iff_dvd' hab] at hm; exact hm

private theorem costa_pereira_44_tail {M : ℕ} (hM : 500 ≤ M) :
    ((M : ℝ) + 1) / (44 / 10 : ℝ) < Chebyshev.theta (M : ℝ) := by
  have hx : (500 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hx1 : (1 : ℝ) ≤ (M : ℝ) := by linarith
  have hpsi := Chebyshev.psi_ge M
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (M : ℝ)
  have h2 : Chebyshev.psi ((M : ℝ) ^ ((2 : ℝ)⁻¹)) ≤ (Real.log 4 + 4) * Real.sqrt (M : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have hb := Chebyshev.psi_le_const_mul_self (x := (M : ℝ) ^ ((2 : ℝ)⁻¹)) (by positivity)
    simpa [one_div] using hb
  have h3 : Chebyshev.psi ((M : ℝ) ^ ((3 : ℝ)⁻¹)) ≤ (Real.log 4 + 4) * ((2 / 5 : ℝ) * Real.sqrt (M : ℝ)) := by
    have hpow : (M : ℝ) ^ ((3 : ℝ)⁻¹) ≤ (2 / 5 : ℝ) * Real.sqrt (M : ℝ) := by
      have hroot6 : (5 / 2 : ℝ) ≤ (M : ℝ) ^ (1 / 6 : ℝ) := by
        rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 6 ≠ 0),
          ← Real.rpow_natCast ((M : ℝ) ^ (1 / 6 : ℝ)) 6, ← Real.rpow_mul (by positivity)]
        norm_num; linarith
      calc (M : ℝ) ^ ((3 : ℝ)⁻¹) = (M : ℝ) ^ ((1 / 2 : ℝ) - (1 / 6 : ℝ)) := by congr 1; norm_num
        _ = (M : ℝ) ^ (1 / 2 : ℝ) / (M : ℝ) ^ (1 / 6 : ℝ) := Real.rpow_sub (by linarith) _ _
        _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) / (5 / 2 : ℝ) := by
            gcongr
        _ = (2 / 5 : ℝ) * Real.sqrt (M : ℝ) := by rw [Real.sqrt_eq_rpow]; ring
    have := Chebyshev.psi_le_const_mul_self (x := (M : ℝ) ^ ((3 : ℝ)⁻¹)) (by positivity)
    nlinarith [show 0 ≤ Real.log 4 + 4 by positivity]
  have h5 : Chebyshev.psi ((M : ℝ) ^ ((5 : ℝ)⁻¹)) ≤ (Real.log 4 + 4) * ((1 / 5 : ℝ) * Real.sqrt (M : ℝ)) := by
    have hpow : (M : ℝ) ^ ((5 : ℝ)⁻¹) ≤ (1 / 5 : ℝ) * Real.sqrt (M : ℝ) := by
      have hroot10 : (5 : ℝ) ≤ (M : ℝ) ^ (3 / 10 : ℝ) := by
        rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 10 ≠ 0),
          ← Real.rpow_natCast ((M : ℝ) ^ (3 / 10 : ℝ)) 10, ← Real.rpow_mul (by positivity)]
        norm_num; nlinarith [sq_nonneg ((M : ℝ) - 500)]
      calc (M : ℝ) ^ ((5 : ℝ)⁻¹) = (M : ℝ) ^ ((1 / 2 : ℝ) - (3 / 10 : ℝ)) := by congr 1; norm_num
        _ = (M : ℝ) ^ (1 / 2 : ℝ) / (M : ℝ) ^ (3 / 10 : ℝ) := Real.rpow_sub (by linarith) _ _
        _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) / (5 : ℝ) := by
            gcongr
        _ = (1 / 5 : ℝ) * Real.sqrt (M : ℝ) := by rw [Real.sqrt_eq_rpow]; ring
    have := Chebyshev.psi_le_const_mul_self (x := (M : ℝ) ^ ((5 : ℝ)⁻¹)) (by positivity)
    nlinarith [show 0 ≤ Real.log 4 + 4 by positivity]
  have hlog_m1 : Real.log ((M : ℝ) + 1) ≤ (3 / 2 : ℝ) * Real.sqrt (M : ℝ) := by
    have h1 := Real.log_le_rpow_div (x := (M : ℝ) + 1) (by positivity) (by norm_num : (0 : ℝ) < 1 / 4)
    have hrpow : ((M : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (3 / 8 : ℝ) * Real.sqrt (M : ℝ) := by
      rw [← pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 4 ≠ 0),
        ← Real.rpow_natCast (((M : ℝ) + 1) ^ (1 / 4 : ℝ)) 4, ← Real.rpow_mul (by positivity),
        mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((M : ℝ) ^ (1 / 2 : ℝ)) 4,
        ← Real.rpow_mul (by positivity)]
      norm_num; nlinarith
    linarith
  have hlog2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hlog4 : Real.log 4 < 1.386294362 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hsqrt_le : 22 * Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
    have h484 : (22 : ℝ) ^ 2 * (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have hs : Real.sqrt ((22 : ℝ) ^ 2 * (M : ℝ)) ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt h484
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num),
      Real.sqrt_sq (by linarith : (0 : ℝ) ≤ (M : ℝ))] at hs
    exact hs
  have hsum_psi_le : Chebyshev.psi ((M : ℝ) ^ ((2 : ℝ)⁻¹)) +
      Chebyshev.psi ((M : ℝ) ^ ((3 : ℝ)⁻¹)) + Chebyshev.psi ((M : ℝ) ^ ((5 : ℝ)⁻¹)) ≤
      (5.386294362 : ℝ) * ((1.6 : ℝ) * Real.sqrt (M : ℝ)) := by
    have h1 : (Real.log 4 + 4) * ((1.6 : ℝ) * Real.sqrt (M : ℝ)) ≤
        (5.386294362 : ℝ) * ((1.6 : ℝ) * Real.sqrt (M : ℝ)) := by
      gcongr; linarith
    have hsq_nn : 0 ≤ Real.sqrt (M : ℝ) := Real.sqrt_nonneg _
    linarith
  have hsqrt_rel : (10.1180709792 : ℝ) * Real.sqrt (M : ℝ) ≤ (0.46 : ℝ) * (M : ℝ) := by nlinarith
  nlinarith

/-- **Explicit `4.4 ln n` Prime Separation Lemma (`DESW '11` Lemma 1 / Section 1):**
For every `n ≥ 2` and distinct `0 ≤ i, j ≤ n`, there exists a prime `p ≤ 4.4 * Real.log n`
such that `i % p ≠ j % p`. -/
theorem exists_prime_ne_mod_le_44_ln {n i j : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) (hj : j ≤ n)
    (hij : i ≠ j) :
    ∃ p : ℕ, Nat.Prime p ∧ (p : ℝ) ≤ (44 / 10 : ℝ) * Real.log (n : ℝ) ∧ i % p ≠ j % p := by
  let M : ℕ := Nat.floor ((44 / 10 : ℝ) * Real.log (n : ℝ))
  have hprim_gt : n < _root_.primorial M := by
    by_cases hM_big : 500 ≤ M
    · have hlt := costa_pereira_44_tail hM_big
      have hM_lt : (44 / 10 : ℝ) * Real.log (n : ℝ) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      have hlog_lt : Real.log (n : ℝ) < ((M : ℝ) + 1) / (44 / 10 : ℝ) := by linarith
      have hθ : Real.log (n : ℝ) < Real.log (_root_.primorial M : ℝ) := by
        have hth_eq : Chebyshev.theta (M : ℝ) = Real.log (_root_.primorial M : ℝ) := by
          simpa [Nat.floor_natCast] using Chebyshev.theta_eq_log_primorial (M : ℝ)
        rw [← hth_eq]; exact lt_trans hlog_lt hlt
      exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast (by omega : 0 < n))
        (by exact_mod_cast _root_.primorial_pos M)).mp hθ
    · have hM_lt_500 : M < 500 := Nat.lt_of_not_ge hM_big
      have hM3 : 3 ≤ M := by
        apply Nat.le_floor
        have h2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hln : (0.6931471803 : ℝ) < Real.log (n : ℝ) :=
          lt_of_lt_of_le Real.log_two_gt_d9 (Real.log_le_log (by norm_num) h2)
        linarith
      have hexp5 : Real.exp 5 < (149 : ℝ) := by
        have h1 : Real.exp 1 < (68 / 25 : ℝ) := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have h5 : Real.exp ((5 : ℕ) * 1 : ℝ) < (68 / 25 : ℝ) ^ 5 := by
          rw [Real.exp_nat_mul]; exact pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
        have h5' : (68 / 25 : ℝ) ^ 5 < 149 := by norm_num
        simpa using lt_trans h5 h5'
      have hn_lt_pow : ∀ m : ℕ, 0 < m → M < m → (n : ℕ) ^ 22 < 149 ^ m := by
        intro m hm_pos hm
        have hfloor : (44 / 10 : ℝ) * Real.log (n : ℝ) < (m : ℝ) :=
          lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hm)
        have h22 : Real.log ((n : ℝ) ^ 22) < (m : ℝ) * 5 := by rw [Real.log_pow]; norm_num; linarith
        have hexp_n : ((n : ℝ) ^ 22) < Real.exp ((m : ℕ) * (5 : ℝ)) := by
          have hn22_pos : (0 : ℝ) < (n : ℝ) ^ 22 := by positivity
          rw [← Real.exp_log hn22_pos]; exact Real.exp_lt_exp.mpr h22
        have hexp_m : Real.exp ((m : ℕ) * (5 : ℝ)) < (149 : ℝ) ^ m := by
          rw [Real.exp_nat_mul]; exact pow_lt_pow_left₀ hexp5 (Real.exp_pos _).le hm_pos.ne'
        exact_mod_cast lt_trans hexp_n hexp_m
      have hn_lt_of_pow22 : ∀ P : ℕ, (n : ℕ) ^ 22 < P ^ 22 → n < P := by
        intro P hpow
        by_contra hge
        have : P ^ 22 ≤ n ^ 22 := Nat.pow_le_pow_left (by omega) 22
        omega
      rcases lt_or_ge M 7 with h7 | h7
      · have h22 : n ^ 22 < 5 ^ 22 := lt_trans (hn_lt_pow 7 (by omega) h7) (by norm_num)
        have hn_lt5 := hn_lt_of_pow22 5 h22
        have hprim3 : 6 ≤ _root_.primorial M := primorial_3_ge.trans (_root_.primorial_mono hM3)
        omega
      · rcases lt_or_ge M 23 with h23 | h23
        · have h22 : n ^ 22 < 210 ^ 22 := lt_trans (hn_lt_pow 23 (by omega) h23) (by norm_num)
          have hn_lt := hn_lt_of_pow22 210 h22
          have hprim7 : 210 ≤ _root_.primorial M := primorial_7_ge.trans (_root_.primorial_mono h7)
          omega
        · rcases lt_or_ge M 29 with h29 | h29
          · have h22 : n ^ 22 < 223092870 ^ 22 := lt_trans (hn_lt_pow 29 (by omega) h29) (by norm_num)
            have hn_lt := hn_lt_of_pow22 223092870 h22
            have hprim23 : 223092870 ≤ _root_.primorial M := primorial_23_ge.trans (_root_.primorial_mono h23)
            omega
          · rcases lt_or_ge M 89 with h89 | h89
            · have h22 : n ^ 22 < 6469693230 ^ 22 := lt_trans (hn_lt_pow 89 (by omega) h89) (by norm_num)
              have hn_lt := hn_lt_of_pow22 6469693230 h22
              have hprim29 : 6469693230 ≤ _root_.primorial M := primorial_29_ge.trans (_root_.primorial_mono h29)
              omega
            · rcases lt_or_ge M 131 with h131 | h131
              · have h22 : n ^ 22 < 23768741896345550770650537601358310 ^ 22 :=
                  lt_trans (hn_lt_pow 131 (by omega) h131) (by norm_num)
                have hn_lt := hn_lt_of_pow22 23768741896345550770650537601358310 h22
                have hprim89 : 23768741896345550770650537601358310 ≤ _root_.primorial M :=
                  primorial_89_ge.trans (_root_.primorial_mono h89)
                omega
              · have hpow500 : (149 : ℕ) ^ 500 < 525896479052627740771371797072411912900610967452630 ^ 22 := by
                  rw [show (500 : ℕ) = 125 * 4 by decide, Nat.pow_mul]
                  norm_num
                have h22 : n ^ 22 < 525896479052627740771371797072411912900610967452630 ^ 22 :=
                  lt_trans (hn_lt_pow 500 (by omega) hM_lt_500) hpow500
                have hn_lt := hn_lt_of_pow22 525896479052627740771371797072411912900610967452630 h22
                have hprim131 :
                    525896479052627740771371797072411912900610967452630 ≤ _root_.primorial M :=
                  primorial_131_ge.trans (_root_.primorial_mono h131)
                omega
  let d : ℕ := if i < j then j - i else i - j
  have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> omega
  have hd_le : d ≤ n := by dsimp [d]; split_ifs <;> omega
  have hnot_dvd : ¬ (_root_.primorial M ∣ d) := by
    intro hdvd
    have := Nat.le_of_dvd hd_pos hdvd
    omega
  let primesM := (Finset.range (M + 1)).filter Nat.Prime
  have hex_prime : ∃ p ∈ primesM, ¬ (p ∣ d) := by
    by_contra hno
    push Not at hno
    apply hnot_dvd; rw [_root_.primorial]; apply Finset.prod_primes_dvd
    · exact fun p hp => (Finset.mem_filter.mp hp).2.prime
    · exact fun p hp => hno p hp
  obtain ⟨p, hpM, hndvd⟩ := hex_prime
  rw [Finset.mem_filter, Finset.mem_range] at hpM
  have hp : Nat.Prime p := hpM.2
  have hp_le_M : p ≤ M := Nat.lt_succ_iff.mp hpM.1
  have hp_real : (p : ℝ) ≤ (44 / 10 : ℝ) * Real.log (n : ℝ) := by
    have hlog_nn : 0 ≤ (44 / 10 : ℝ) * Real.log (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      exact mul_nonneg (by norm_num) (Real.log_nonneg this)
    exact (by exact_mod_cast hp_le_M : (p : ℝ) ≤ (M : ℝ)).trans (Nat.floor_le hlog_nn)
  have hmod_ne : i % p ≠ j % p := by
    intro hmod; apply hndvd; dsimp [d]
    split_ifs with hlt
    · exact dvd_sub_of_mod_eq hlt.le hmod
    · exact dvd_sub_of_mod_eq (Nat.le_of_not_lt hlt) hmod.symm
  exact ⟨p, hp, hp_real, hmod_ne⟩

/-- Pure modular length-cycle `DFA` on `Fin m` (`m ≥ 1`) accepting words of length `≡ r (mod m)`. -/
def cycleDFA (α : Type u) (m : ℕ) (hm : 0 < m) (r : Fin m) : DFA α (Fin m) where
  step s _ := ⟨(s.val + 1) % m, Nat.mod_lt _ hm⟩
  start := ⟨0, hm⟩
  accept := {r}

/-- `cycleDFA` lands at `(w.length % m)` on any word `w`. -/
@[simp] theorem cycleDFA_eval {α : Type u} (m : ℕ) (hm : 0 < m) (r : Fin m) (w : List α) :
    ((cycleDFA α m hm r).eval w).val = w.length % m := by
  induction w using List.reverseRecOn with
  | nil => simp [DFA.eval, cycleDFA]
  | append_singleton w a ih =>
    rw [DFA.eval_append_singleton]; change (((cycleDFA α m hm r).eval w).val + 1) % m = (w ++ [a]).length % m
    rw [ih, List.length_append, List.length_singleton, Nat.mod_add_mod]

/-- **DESW '11 Proposition 1 (Unequal-Length Upper Bound):** If `w, x : List α` have distinct
lengths bounded by `n ≥ 2`, then `sepNat w x ≤ Nat.floor (4.4 * Real.log n)` (hence `≤ 4.4 ln n`). -/
theorem sep_unequal_length_le_44_ln {α : Type u} [Fintype α] [Nonempty α]
    {w x : List α} {n : ℕ} (hn : 2 ≤ n) (hw : w.length ≤ n) (hx : x.length ≤ n)
    (hdiff : w.length ≠ x.length) (hne : w ≠ x) :
    sepNat w x hne ≤ Nat.floor ((44 / 10 : ℝ) * Real.log (n : ℝ)) ∧
      (sepNat w x hne : ℝ) ≤ (44 / 10 : ℝ) * Real.log (n : ℝ) := by
  obtain ⟨p, hp, hp_real, hmod⟩ := exists_prime_ne_mod_le_44_ln hn hw hx hdiff
  have hp_pos : 0 < p := hp.pos
  let r : Fin p := ⟨w.length % p, Nat.mod_lt _ hp_pos⟩
  let M := cycleDFA α p hp_pos r
  have hw_acc : w ∈ M.accepts := by
    rw [DFA.mem_accepts]; ext; simp [M, r]
  have hx_rej : x ∉ M.accepts := by
    rw [DFA.mem_accepts]; intro h
    have hval := congrArg Fin.val h
    change ((cycleDFA α p hp_pos r).eval x).val = r.val at hval; rw [cycleDFA_eval] at hval; exact hmod (hval.symm)
  have hsep : sepNat w x hne ≤ p := sepNat_le_of_fin hne M hw_acc hx_rej
  have h1 : (sepNat w x hne : ℝ) ≤ (44 / 10 : ℝ) * Real.log (n : ℝ) := le_trans (by exact_mod_cast hsep) hp_real
  exact ⟨Nat.le_floor h1, h1⟩

/-- Product (`CRT`) translator DFA combining a pair of modular cycles `m₁, m₂` accepting words
matching `r₁ mod m₁` and `r₂ mod m₂`. -/
def crtDFA (α : Type u) (m₁ m₂ : ℕ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (r₁ : Fin m₁) (r₂ : Fin m₂) : DFA α (Fin m₁ × Fin m₂) where
  step s a := ((cycleDFA α m₁ hm₁ r₁).step s.1 a, (cycleDFA α m₂ hm₂ r₂).step s.2 a)
  start := (⟨0, hm₁⟩, ⟨0, hm₂⟩)
  accept := {(r₁, r₂)}

/-- Exact CRT acceptance characterization for `crtDFA`. -/
theorem crtDFA_mem_accepts_iff {α : Type u} (m₁ m₂ : ℕ) (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    (r₁ : Fin m₁) (r₂ : Fin m₂) (w : List α) :
    w ∈ (crtDFA α m₁ m₂ hm₁ hm₂ r₁ r₂).accepts ↔ w.length % m₁ = r₁.val ∧ w.length % m₂ = r₂.val := by
  have heval : ∀ u : List α, (crtDFA α m₁ m₂ hm₁ hm₂ r₁ r₂).eval u =
      ((cycleDFA α m₁ hm₁ r₁).eval u, (cycleDFA α m₂ hm₂ r₂).eval u) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => rfl
    | append_singleton u a ih =>
      rw [DFA.eval_append_singleton, ih, DFA.eval_append_singleton, DFA.eval_append_singleton]; rfl
  rw [DFA.mem_accepts, heval]; simp only [crtDFA, Set.mem_singleton_iff, Prod.mk.injEq, Fin.ext_iff, cycleDFA_eval]

/-- Periodicity of a word `u` with period `p > 0`: `u[i] = u[i + p]` for all `i + p < u.length`. -/
def HasPeriod {α : Type*} (u : List α) (p : ℕ) : Prop :=
  0 < p ∧ ∀ i : ℕ, (hi : i + p < u.length) → u[i]'(by omega) = u[i + p]'hi

/-- Nonperiodicity (`Robson '89` Section 2): `u` has no period `p` with `0 < p` and `2 * p ≤ u.length`. -/
def IsNonperiodic {α : Type*} (u : List α) : Prop :=
  ∀ p : ℕ, 0 < p → 2 * p ≤ u.length → ¬ HasPeriod u p

private lemma hasPeriod_sub {α : Type*} {u : List α} {p q : ℕ}
    (hp : HasPeriod u p) (hq : HasPeriod u q) (hpq_lt : p < q) (hpq_le : p + q ≤ u.length) :
    HasPeriod u (q - p) := by
  refine ⟨Nat.sub_pos_of_lt hpq_lt, fun i hi => ?_⟩
  by_cases hip : p ≤ i
  · have h1 := hp.2 (i - p) (by omega)
    have h2 := hq.2 (i - p) (by omega)
    have hsub1 : u[i - p]'(by omega) = u[i]'(by omega) := by
      convert h1 using 2; omega
    have hsub2 : u[i - p]'(by omega) = u[i + (q - p)]'hi := by
      convert h2 using 2; omega
    exact hsub1.symm.trans hsub2
  · have h1 := hq.2 i (by omega)
    have h2 := hp.2 (i + (q - p)) (by omega)
    have hsub2 : u[i + (q - p)]'(by omega) = u[i + q]'(by omega) := by
      convert h2 using 2; omega
    exact h1.trans hsub2.symm

private lemma hasPeriod_gcd {α : Type*} {u : List α} :
    ∀ (s p q : ℕ), p + q ≤ s → HasPeriod u p → HasPeriod u q → p + q ≤ u.length → HasPeriod u (Nat.gcd p q) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro p q hsum hp hq hlen
    have hp_pos := hp.1
    have hq_pos := hq.1
    rcases lt_trichotomy p q with hpq | rfl | hqp
    · have hsub := hasPeriod_sub hp hq hpq hlen
      have hgcd : Nat.gcd p q = Nat.gcd p (q - p) := (Nat.gcd_sub_self_right hpq.le).symm
      rw [hgcd]; exact ih q (by omega) p (q - p) (by omega) hp hsub (by omega)
    · simpa using hp
    · have hsub := hasPeriod_sub hq hp hqp (by omega)
      have hgcd : Nat.gcd p q = Nat.gcd (p - q) q := (Nat.gcd_sub_self_left hqp.le).symm
      rw [hgcd]; exact ih p (by omega) (p - q) q (by omega) hsub hq (by omega)

private lemma hasPeriod_mul {α : Type*} {u : List α} {g : ℕ} (hg : HasPeriod u g) :
    ∀ k i : ℕ, (hi : i + k * g < u.length) → u[i]'(by omega) = u[i + k * g]'hi := by
  intro k
  induction k with
  | zero => intro i hi; simp
  | succ k ih =>
    intro i hi
    have hi_mul : i + (k + 1) * g = (i + k * g) + g := by rw [Nat.succ_mul, add_assoc]
    have hi2 : (i + k * g) + g < u.length := by rw [← hi_mul]; exact hi
    have hi1 : i + k * g < u.length := by have := hg.1; omega
    have h1 := ih i hi1
    have h2 := hg.2 (i + k * g) hi2
    have h3 : u[(i + k * g) + g]'hi2 = u[i + (k + 1) * g]'hi := by congr 1; exact hi_mul.symm
    exact h1.trans (h2.trans h3)

private lemma robson89_lemma1_lt {α : Type*} {s : List α} {a b : α} (hab : a ≠ b)
    {p q : ℕ} (hp_pos : 0 < p) (hp2 : 2 * p ≤ s.length + 1) (hp : HasPeriod (s ++ [a]) p)
    (hq_pos : 0 < q) (hq2 : 2 * q ≤ s.length + 1) (hq : HasPeriod (s ++ [b]) q)
    (hpq_lt : p < q) : False := by
  have hpq_le : p + q ≤ s.length := by omega
  have hps : HasPeriod s p := by
    refine ⟨hp_pos, fun i hi => ?_⟩
    have := hp.2 i (by simp; omega)
    simpa [List.getElem_append_left (by omega : i < s.length), List.getElem_append_left hi] using this
  have hqs : HasPeriod s q := by
    refine ⟨hq_pos, fun i hi => ?_⟩
    have := hq.2 i (by simp; omega)
    simpa [List.getElem_append_left (by omega : i < s.length), List.getElem_append_left hi] using this
  have hgs := hasPeriod_gcd (p + q) p q le_rfl hps hqs hpq_le
  let g := Nat.gcd p q
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left q hp_pos
  have hgp : g ∣ p := Nat.gcd_dvd_left p q
  have hgq : g ∣ q := Nat.gcd_dvd_right p q
  have hdvd : g ∣ (q - p) := Nat.dvd_sub hgq hgp
  obtain ⟨k, hk⟩ := hdvd
  have hk' : k * g = q - p := by rw [mul_comm]; exact hk.symm
  have hwalk := hasPeriod_mul hgs k (s.length - q) (by change s.length - q + k * g < s.length; omega)
  have ha1 := hp.2 (s.length - p) (by simp only [List.length_append, List.length_singleton]; omega)
  have hb1 := hq.2 (s.length - q) (by simp only [List.length_append, List.length_singleton]; omega)
  have hs1 : s[s.length - p]'(by omega) = a := by
    have hi1 : (s ++ [a])[s.length - p]'(by simp only [List.length_append, List.length_singleton]; omega) =
        s[s.length - p]'(by omega) :=
      List.getElem_append_left (by omega)
    have he1 : (s ++ [a])[s.length - p + p]'(by simp only [List.length_append, List.length_singleton]; omega) = a := by
      have : s.length - p + p = s.length := by omega
      simp [this]
    rw [← hi1, ha1, he1]
  have hs2 : s[s.length - q]'(by omega) = b := by
    have hi2 : (s ++ [b])[s.length - q]'(by simp only [List.length_append, List.length_singleton]; omega) =
        s[s.length - q]'(by omega) :=
      List.getElem_append_left (by omega)
    have he2 : (s ++ [b])[s.length - q + q]'(by simp only [List.length_append, List.length_singleton]; omega) = b := by
      have : s.length - q + q = s.length := by omega
      simp [this]
    rw [← hi2, hb1, he2]
  have hs_eq : s[s.length - q]'(by omega) = s[s.length - p]'(by omega) := by
    convert hwalk using 2
    change s.length - p = s.length - q + k * g; omega
  exact hab (hs1.symm.trans (hs_eq.symm.trans hs2))

/-- **Robson '89 Lemma 1:** If `s ++ [a]` and `s ++ [b]` with `a ≠ b` are concatenated onto the same
prefix `s`, they cannot both be periodic (`2 * p ≤ s.length + 1` and `2 * q ≤ s.length + 1`). -/
theorem robson89_lemma1 {α : Type*} {s : List α} {a b : α} (hab : a ≠ b) :
    IsNonperiodic (s ++ [a]) ∨ IsNonperiodic (s ++ [b]) := by
  by_contra hboth
  rw [not_or] at hboth; simp only [IsNonperiodic, not_forall, not_not] at hboth
  obtain ⟨⟨p, hp_pos, hp2, hp⟩, ⟨q, hq_pos, hq2, hq⟩⟩ := hboth
  have hlen1 : (s ++ [a]).length = s.length + 1 := by simp
  have hlen2 : (s ++ [b]).length = s.length + 1 := by simp
  rw [hlen1] at hp2; rw [hlen2] at hq2
  rcases lt_trichotomy p q with hpq_lt | rfl | hqp_lt
  · exact robson89_lemma1_lt hab hp_pos hp2 hp hq_pos hq2 hq hpq_lt
  · have h1 := hp.2 (s.length - p) (by simp only [List.length_append, List.length_singleton]; omega)
    have h2 := hq.2 (s.length - p) (by simp only [List.length_append, List.length_singleton]; omega)
    have hi1 : (s ++ [a])[s.length - p]'(by simp only [List.length_append, List.length_singleton]; omega) =
        s[s.length - p]'(by omega) :=
      List.getElem_append_left (by omega)
    have hi2 : (s ++ [b])[s.length - p]'(by simp only [List.length_append, List.length_singleton]; omega) =
        s[s.length - p]'(by omega) :=
      List.getElem_append_left (by omega)
    have he1 : (s ++ [a])[s.length - p + p]'(by simp; omega) = a := by
      have : s.length - p + p = s.length := by omega
      simp [this]
    have he2 : (s ++ [b])[s.length - p + p]'(by simp; omega) = b := by
      have : s.length - p + p = s.length := by omega
      simp [this]
    rw [hi1, he1] at h1; rw [hi2, he2] at h2; exact hab (h1.symm.trans h2)
  · exact robson89_lemma1_lt hab.symm hq_pos hq2 hq hp_pos hp2 hp hqp_lt

/-- **Robson '89 Lemma 2:** Any two distinct occurrences of a nonperiodic substring `S` in `U`
have starting positions differing by strictly more than `S.length / 2`. -/
theorem nonperiodic_occurrences_spaced {α : Type*} {U S : List α} (hnp : IsNonperiodic S)
    {i j : ℕ} (hij : i < j)
    (hi : S = (U.drop i).take S.length) (hj : S = (U.drop j).take S.length)
    (hi_end : i + S.length ≤ U.length) (hj_end : j + S.length ≤ U.length) :
    S.length / 2 < j - i := by
  by_contra hle
  have hd_le : 2 * (j - i) ≤ S.length := by omega
  apply hnp (j - i) (by omega) hd_le
  refine ⟨by omega, fun t ht => ?_⟩
  have hlt1 : t < ((U.drop j).take S.length).length := by simp only [List.length_take, List.length_drop]; omega
  have hlt2 : t + (j - i) < ((U.drop i).take S.length).length := by
    simp only [List.length_take, List.length_drop]; omega
  have h1 : S[t]'(by omega) = U[j + t]'(by omega) := by
    have hidx : S[t]'(by omega) = ((U.drop j).take S.length)[t]'hlt1 := by congr 1
    rw [hidx]; simp [List.getElem_take, List.getElem_drop]
  have h2 : S[t + (j - i)]'ht = U[i + (t + (j - i))]'(by omega) := by
    have hidx : S[t + (j - i)]'ht = ((U.drop i).take S.length)[t + (j - i)]'hlt2 := by congr 1
    rw [hidx]; simp [List.getElem_take, List.getElem_drop]
  rw [h1, h2]; congr 1; omega

private theorem theta_ge_one_third {B : ℕ} (hB : 3600 ≤ B) :
    (1 / 3 : ℝ) * B ≤ Chebyshev.theta B := by
  have hB_nn : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg B
  have hB_ge3600 : (3600 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hB
  have hB_ge1 : (1 : ℝ) ≤ (B : ℝ) := by linarith
  have hpsi := Chebyshev.psi_ge B
  have hdiff := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi (B : ℝ)
  have hb2 : Chebyshev.psi ((B : ℝ) ^ (2 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt B := by
    rw [Real.sqrt_eq_rpow]
    have h := Chebyshev.psi_le_const_mul_self (x := (B : ℝ) ^ (1 / 2 : ℝ)) (Real.rpow_nonneg hB_nn _)
    simpa [one_div] using h
  have hle_sqrt (k : ℕ) (hk : 2 ≤ k) :
      (B : ℝ) ^ (k : ℝ)⁻¹ ≤ Real.sqrt B := by
    rw [Real.sqrt_eq_rpow]; apply Real.rpow_le_rpow_of_exponent_le hB_ge1
    simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hk)
  have hlog4_pos : 0 ≤ Real.log 4 + 4 := by
    have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  have hb3 : Chebyshev.psi ((B : ℝ) ^ (3 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt B := by
    have h1 := Chebyshev.psi_le_const_mul_self (x := (B : ℝ) ^ (3 : ℝ)⁻¹) (Real.rpow_nonneg hB_nn _)
    have h2 := hle_sqrt 3 (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hlog4_pos)
  have hb5 : Chebyshev.psi ((B : ℝ) ^ (5 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt B := by
    have h1 := Chebyshev.psi_le_const_mul_self (x := (B : ℝ) ^ (5 : ℝ)⁻¹) (Real.rpow_nonneg hB_nn _)
    have h2 := hle_sqrt 5 (by norm_num)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hlog4_pos)
  have hlog_b : Real.log ((B : ℝ) + 1) ≤ 4 * Real.sqrt B := by
    have h1 := Real.log_le_rpow_div (x := (B : ℝ) + 1) (by linarith) (by norm_num : (0 : ℝ) < 1 / 2)
    have hr : ((B : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ 2 * Real.sqrt B := by
      rw [← Real.sqrt_eq_rpow, show (2 : ℝ) * Real.sqrt B = Real.sqrt (4 * B) by
        rw [Real.sqrt_mul (by norm_num)]; norm_num]
      apply Real.sqrt_le_sqrt; linarith
    linarith
  have hlog2 := Real.log_two_gt_d9
  have hlog4 : Real.log 4 < 1.386294362 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have h60 : 60 * Real.sqrt B ≤ (B : ℝ) := by
    have hsq : (60 : ℝ) ^ 2 * B ≤ (B : ℝ) ^ 2 := by nlinarith
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_sq hB_nn] at hs; exact hs
  have hsum_psi : Chebyshev.psi ((B : ℝ) ^ (2 : ℝ)⁻¹) +
      Chebyshev.psi ((B : ℝ) ^ (3 : ℝ)⁻¹) + Chebyshev.psi ((B : ℝ) ^ (5 : ℝ)⁻¹) ≤
      (16.16 : ℝ) * Real.sqrt B := by
    have h1 : 3 * (Real.log 4 + 4) ≤ 16.16 := by linarith
    have h2 : 3 * (Real.log 4 + 4) * Real.sqrt B ≤ (16.16 : ℝ) * Real.sqrt B :=
      mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
    linarith
  have hB_log2 : (0.6931471803 : ℝ) * B ≤ B * Real.log 2 := by
    rw [mul_comm (0.6931471803 : ℝ) B]; exact mul_le_mul_of_nonneg_left hlog2.le hB_nn
  have hsqrt_rel : (20.16 : ℝ) * Real.sqrt B ≤ (0.336 : ℝ) * B := by linarith
  linarith

/-- **Prime-Avoidance Cycle Lemma (`GK '86` / `Robson '89` Lemma 3):**
Given a base position `s₀ ≤ n` and a finite set `s` of at most `m` distinct indices `k ≠ s₀`
with `k ≤ n` (`n ≥ 2`), for any floor `L ≥ 2`, there exists a prime `p` with
`L < p ≤ max 3600 (5 * L + 4 * Nat.ceil (m * Real.log n) + 10)` such that `k % p ≠ s₀ % p`
for every `k ∈ s`. -/
theorem exists_prime_avoiding_finset {n L m s₀ : ℕ} (hn : 2 ≤ n) (hL : 2 ≤ L)
    (hs₀ : s₀ ≤ n) {s : Finset ℕ} (hs_sub : ∀ k ∈ s, k ≤ n ∧ k ≠ s₀) (hm : s.card ≤ m) :
    ∃ p : ℕ, Nat.Prime p ∧ L < p ∧ p ≤ max 3600 (5 * L + 4 * Nat.ceil ((m : ℝ) * Real.log (n : ℝ)) + 10) ∧
      ∀ k ∈ s, k % p ≠ s₀ % p := by
  let B := max 3600 (5 * L + 4 * Nat.ceil ((m : ℝ) * Real.log (n : ℝ)) + 10)
  let diff (k : ℕ) : ℕ := if k < s₀ then s₀ - k else k - s₀
  let N : ℕ := ∏ k ∈ s, diff k
  have hdiff_pos : ∀ k ∈ s, 0 < diff k := by
    intro k hk; have hne := (hs_sub k hk).2; dsimp [diff]; split_ifs <;> omega
  have hdiff_le : ∀ k ∈ s, diff k ≤ n := by
    intro k hk; have hle := (hs_sub k hk).1; dsimp [diff]; split_ifs <;> omega
  have hN_pos : 0 < N := Finset.prod_pos hdiff_pos
  have hN_le : N ≤ n ^ s.card := by
    calc N = ∏ k ∈ s, diff k := rfl
      _ ≤ ∏ _k ∈ s, n := Finset.prod_le_prod (fun k hk => hdiff_le k hk)
      _ = n ^ s.card := by simp
  have hN_le_m : (N : ℝ) ≤ (n : ℝ) ^ m := by
    have h1 : (N : ℝ) ≤ (n : ℝ) ^ s.card := by exact_mod_cast hN_le
    have h2 : (n : ℝ) ^ s.card ≤ (n : ℝ) ^ m := pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ n)) hm
    exact h1.trans h2
  have hprim_lt : _root_.primorial L * N < _root_.primorial B := by
    have hlogN : Real.log ((_root_.primorial L * N : ℕ) : ℝ) < Real.log (_root_.primorial B : ℝ) := by
      have hpL_ne : (_root_.primorial L : ℝ) ≠ 0 := by exact_mod_cast (_root_.primorial_pos L).ne'
      have hN_ne : (N : ℝ) ≠ 0 := by exact_mod_cast hN_pos.ne'
      rw [Nat.cast_mul, Real.log_mul hpL_ne hN_ne]
      have hthL_eq : Chebyshev.theta (L : ℝ) = Real.log (_root_.primorial L : ℝ) := by
        simpa [Nat.floor_natCast] using Chebyshev.theta_eq_log_primorial (L : ℝ)
      have hthB_eq : Chebyshev.theta (B : ℝ) = Real.log (_root_.primorial B : ℝ) := by
        simpa [Nat.floor_natCast] using Chebyshev.theta_eq_log_primorial (B : ℝ)
      rw [← hthL_eq, ← hthB_eq]
      have hθL : Chebyshev.theta L ≤ Real.log 4 * L := Chebyshev.theta_le_log4_mul_x (by positivity)
      have hθB : (1 / 3 : ℝ) * B ≤ Chebyshev.theta B := theta_ge_one_third (le_max_left _ _)
      have hlogN_le : Real.log (N : ℝ) ≤ (m : ℝ) * Real.log (n : ℝ) := by
        calc Real.log (N : ℝ) ≤ Real.log ((n : ℝ) ^ m) := Real.log_le_log (by exact_mod_cast hN_pos) hN_le_m
          _ = (m : ℝ) * Real.log (n : ℝ) := by rw [Real.log_pow]
      have hceil : (m : ℝ) * Real.log (n : ℝ) ≤ Nat.ceil ((m : ℝ) * Real.log (n : ℝ)) := Nat.le_ceil _
      have hB_ge : (5 * L + 4 * Nat.ceil ((m : ℝ) * Real.log (n : ℝ)) + 10 : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast le_max_right 3600 _
      have hlog4 : Real.log 4 < 1.3863 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; linarith [Real.log_two_lt_d9]
      nlinarith [show (0 : ℝ) ≤ L by positivity, show (2 : ℝ) ≤ L by exact_mod_cast hL]
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast mul_pos (_root_.primorial_pos L) hN_pos)
      (by exact_mod_cast _root_.primorial_pos B)).mp hlogN
  have hL_le_B : L ≤ B := by omega
  let primesB := (Finset.range (B + 1)).filter Nat.Prime
  let primesL := (Finset.range (L + 1)).filter Nat.Prime
  let Pdiff : Finset ℕ := primesB \ primesL
  have hsub_BL : primesL ⊆ primesB := Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  have hprod_eq : _root_.primorial B = _root_.primorial L * ∏ p ∈ Pdiff, p := by
    calc _root_.primorial B = ∏ p ∈ primesB, p := rfl
      _ = (∏ p ∈ primesB \ primesL, p) * ∏ p ∈ primesL, p := (Finset.prod_sdiff hsub_BL).symm
      _ = _root_.primorial L * ∏ p ∈ Pdiff, p := by rw [mul_comm]; rfl
  rw [hprod_eq] at hprim_lt
  have hPdiff_gt : N < ∏ p ∈ Pdiff, p := Nat.lt_of_mul_lt_mul_left hprim_lt
  have hndvd : ¬ (∏ p ∈ Pdiff, p ∣ N) := by
    intro hdvd
    have := Nat.le_of_dvd hN_pos hdvd
    omega
  have hex : ∃ p ∈ Pdiff, ¬ (p ∣ N) := by
    by_contra hno
    push Not at hno
    apply hndvd; apply Finset.prod_primes_dvd
    · exact fun p hp => (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.prime
    · exact fun p hp => hno p hp
  obtain ⟨p, hpP, hndvd_p⟩ := hex
  simp only [Pdiff, primesB, primesL, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range] at hpP
  have hp : Nat.Prime p := hpP.1.2
  have hp_gt_L : L < p := by
    by_contra hle
    exact hpP.2 ⟨by omega, hp⟩
  have hp_le_B : p ≤ B := Nat.lt_succ_iff.mp hpP.1.1
  refine ⟨p, hp, hp_gt_L, hp_le_B, fun k hk hmod => ?_⟩
  apply hndvd_p
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hk)
  dsimp [diff]
  split_ifs with hlt
  · exact dvd_sub_of_mod_eq hlt.le hmod
  · exact dvd_sub_of_mod_eq (Nat.le_of_not_lt hlt) hmod.symm

/-! ## Section 2b: Modular Nonperiodic-Block Automaton, Robson '89 `O(√(n log n))`, & `GK '86` `o(n)` -/

private def matchStart (j l k : ℕ) (hl : 0 < l) (r : Fin j) : Fin j ⊕ Fin l :=
  if r.val = k then Sum.inr ⟨0, hl⟩ else Sum.inl r

private def advanceMod {α : Type*} [DecidableEq α] (β : List α) (k j : ℕ)
    (hj : 0 < j) (hβ : 0 < β.length) (hk : k < j) (rem : List α) : Fin j ⊕ Fin β.length :=
  if h : rem.length < β.length ∧ rem <+: β then
    Sum.inr ⟨rem.length, h.1⟩
  else if _hlen : rem.length < j then
    matchStart j β.length k hβ ⟨(k + rem.length) % j, Nat.mod_lt _ hj⟩
  else
    advanceMod β k j hj hβ hk (rem.drop j)
termination_by rem.length
decreasing_by
  simp only [List.length_drop]; omega

/-- Single-scan modulo-`j` pattern-finder DFA (`Robson '89` Figure 1) of size `j + β.length + 1`:
enters `Sum.inr ()` upon completing the first occurrence of `β` starting at a position `≡ k (mod j)`. -/
def findModDFA {α : Type*} [DecidableEq α] (β : List α) (k j : ℕ)
    (hj : 0 < j) (hβ : 0 < β.length) (hk : k < j) :
    DFA α ((Fin j ⊕ Fin β.length) ⊕ Fin 1) where
  step s a := match s with
    | Sum.inr _ => Sum.inr 0
    | Sum.inl (Sum.inl r) =>
      Sum.inl (matchStart j β.length k hβ ⟨(r.val + 1) % j, Nat.mod_lt _ hj⟩)
    | Sum.inl (Sum.inr t) =>
      let rem := β.take t.val ++ [a]
      if rem = β then Sum.inr 0
      else Sum.inl (advanceMod β k j hj hβ hk rem)
  start := Sum.inl (matchStart j β.length k hβ ⟨0, hj⟩)
  accept := {Sum.inr 0}

/-- Predicate asserting `u` contains a full factor `β` starting at some `p ≡ k (mod j)`. -/
def HasModOccurrence {α : Type*} (β : List α) (k j : ℕ) (u : List α) : Prop :=
  ∃ p : ℕ, p + β.length ≤ u.length ∧ p % j = k ∧ (u.drop p).take β.length = β

private def GoodPrefixPos {α : Type*} (β : List α) (k j : ℕ) (u : List α) (p : ℕ) : Prop :=
  p ≤ u.length ∧ p % j = k ∧ u.drop p <+: β ∧ (u.drop p).length < β.length

private def GoodRemSuffix {α : Type*} (β : List α) (j : ℕ) (rem : List α) (c : ℕ) : Prop :=
  c * j ≤ rem.length ∧ rem.drop (c * j) <+: β ∧ (rem.drop (c * j)).length < β.length

private lemma goodRemSuffix_succ_iff {α : Type*} {β : List α} {j : ℕ} {rem : List α} {d : ℕ}
    (hj : j ≤ rem.length) :
    GoodRemSuffix β j (rem.drop j) d ↔ GoodRemSuffix β j rem (d + 1) := by
  simp only [GoodRemSuffix, List.length_drop, List.drop_drop, Nat.succ_mul]; rw [Nat.add_comm j (d * j)]
  refine ⟨fun ⟨h1, h2, h3⟩ => ⟨by omega, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨by omega, h2, h3⟩⟩

private lemma hasModOccurrence_take_mono {α : Type*} {β : List α} {k j m₁ m₂ : ℕ}
    {u : List α} (hm : m₁ ≤ m₂) (h : HasModOccurrence β k j (u.take m₁)) :
    HasModOccurrence β k j (u.take m₂) := by
  obtain ⟨p, hp_len, hp_mod, hp_eq⟩ := h
  simp only [List.length_take] at hp_len
  have hm1 : p + β.length ≤ m₁ := (Nat.le_min.mp hp_len).1
  refine ⟨p, ?_, hp_mod, ?_⟩
  · simp only [List.length_take]
    exact Nat.le_min.mpr ⟨hm1.trans hm, (Nat.le_min.mp hp_len).2⟩
  · have htake : (u.take m₂).take m₁ = u.take m₁ := List.take_take.trans (by simp [Nat.min_eq_left hm])
    have hdrop1 : (u.take m₁).drop p = ((u.take m₂).drop p).take (m₁ - p) := by rw [← htake, List.drop_take]
    have heq : ((u.take m₁).drop p).take β.length = ((u.take m₂).drop p).take β.length := by
      rw [hdrop1, List.take_take, Nat.min_eq_left (by omega)]
    exact heq.symm.trans hp_eq

private lemma goodRemSuffix_spec {α : Type*} [DecidableEq α] (β : List α) (k j : ℕ)
    (hj : 0 < j) (hβ : 0 < β.length) (hk : k < j) :
    ∀ (m : ℕ) (rem : List α), rem.length ≤ m → (∃ t : Fin β.length, advanceMod β k j hj hβ hk rem = Sum.inr t ∧
        ∃ c : ℕ, GoodRemSuffix β j rem c ∧ (∀ c' : ℕ, GoodRemSuffix β j rem c' → c ≤ c') ∧
          t.val = rem.length - c * j) ∨
      (∃ r : Fin j, advanceMod β k j hj hβ hk rem = Sum.inl r ∧ (∀ c : ℕ, ¬ GoodRemSuffix β j rem c) ∧
        r.val = (k + rem.length) % j ∧ r.val ≠ k) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro rem hlen_m
    unfold advanceMod
    split_ifs with h0 h1
    · left
      refine ⟨⟨rem.length, h0.1⟩, rfl, 0, ?_, fun _ _ => Nat.zero_le _, by simp⟩
      exact ⟨by simp, by simpa using h0.2, by simpa using h0.1⟩
    · right
      have hne0 : rem.length ≠ 0 := by
        intro h0z
        exact h0 ⟨by omega, by rw [List.length_eq_zero_iff.mp h0z]; exact List.nil_prefix⟩
      have hne_k : (k + rem.length) % j ≠ k := by
        intro heq
        rcases lt_or_ge (k + rem.length) j with hlt | hge
        · rw [Nat.mod_eq_of_lt hlt] at heq; omega
        · have hmod : (k + rem.length) % j = k + rem.length - j := by
            conv_lhs => rw [show k + rem.length = (k + rem.length - j) + j by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at heq; omega
      refine ⟨⟨(k + rem.length) % j, Nat.mod_lt _ hj⟩, by simp [matchStart, hne_k], ?_, rfl, hne_k⟩
      intro c hc
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · exact h0 ⟨by simpa [GoodRemSuffix] using hc.2.2, by simpa [GoodRemSuffix] using hc.2.1⟩
      · have := Nat.mul_le_mul_right j hcpos
        have := hc.1
        omega
    · have hge_j : j ≤ rem.length := Nat.le_of_not_lt h1
      have hdrop_len : (rem.drop j).length < m := by simp only [List.length_drop]; omega
      rcases ih (rem.drop j).length hdrop_len (rem.drop j) le_rfl with
        ⟨t, ht, c', hc'_good, hc'_min, ht_val⟩ | ⟨r, hr, hnone, hr_val, hr_ne⟩
      · left
        refine ⟨t, ht, c' + 1, (goodRemSuffix_succ_iff hge_j).mp hc'_good, ?_, ?_⟩
        · intro c'' hc''
          rcases Nat.eq_zero_or_pos c'' with rfl | hc''pos
          · exact absurd ⟨by simpa using hc''.2.2, by simpa using hc''.2.1⟩ h0
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc''pos.ne'
            exact Nat.succ_le_succ (hc'_min d ((goodRemSuffix_succ_iff hge_j).mpr hc''))
        · rw [ht_val, List.length_drop, Nat.succ_mul]; omega
      · right
        refine ⟨r, hr, ?_, ?_, hr_ne⟩
        · intro c'' hc''
          rcases Nat.eq_zero_or_pos c'' with rfl | hc''pos
          · exact h0 ⟨by simpa using hc''.2.2, by simpa using hc''.2.1⟩
          · obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hc''pos.ne'
            exact hnone d ((goodRemSuffix_succ_iff hge_j).mpr hc'')
        · rw [hr_val, List.length_drop]
          conv_rhs => rw [show k + rem.length = (k + (rem.length - j)) + j by omega]
          rw [Nat.add_mod_right]

private lemma prefix_of_take_of_prefix {α : Type*} {v w : List α} {m : ℕ}
    (hvw : v <+: w) (hlen : v.length ≤ m) : v <+: w.take m := by
  obtain ⟨t, ht⟩ := hvw
  have htake := congrArg (List.take m) ht
  rw [List.take_append, List.take_of_length_le hlen] at htake; rw [← htake]; exact ⟨t.take (m - v.length), rfl⟩

private lemma findModDFA_invariant {α : Type*} [DecidableEq α] (β : List α) (k j : ℕ)
    (hj : 0 < j) (hβ : 0 < β.length) (hk : k < j) (u : List α) :
    (HasModOccurrence β k j u ∧ (findModDFA β k j hj hβ hk).eval u = Sum.inr 0) ∨
    (¬ HasModOccurrence β k j u ∧ ((∃ t : Fin β.length, (findModDFA β k j hj hβ hk).eval u = Sum.inl (Sum.inr t) ∧
          ∃ p₀ : ℕ, GoodPrefixPos β k j u p₀ ∧ (∀ p, GoodPrefixPos β k j u p → p₀ ≤ p) ∧ t.val = u.length - p₀) ∨
       (∃ r : Fin j, (findModDFA β k j hj hβ hk).eval u = Sum.inl (Sum.inl r) ∧
          (∀ p, ¬ GoodPrefixPos β k j u p) ∧ r.val = u.length % j ∧ r.val ≠ k))) := by
  induction u using List.reverseRecOn with
  | nil =>
    right; refine ⟨fun ⟨p, hp, _⟩ => by rw [List.length_nil] at hp; omega, ?_⟩
    by_cases hk0 : k = 0
    · subst hk0
      exact Or.inl ⟨⟨0, hβ⟩, by simp [DFA.eval, findModDFA, matchStart],
        0, ⟨le_rfl, by simp, List.nil_prefix, by simpa using hβ⟩, fun _ _ => Nat.zero_le _, rfl⟩
    · refine Or.inr ⟨⟨0, hj⟩, by simp [DFA.eval, findModDFA, matchStart, Ne.symm hk0],
        fun p ⟨hp0, hmod, _⟩ => by simp at hp0; subst hp0; exact hk0 (by simpa using hmod.symm),
        by simp, Ne.symm hk0⟩
  | append_singleton u a ih =>
    have hnot_old_fn : ¬ HasModOccurrence β k j u → ∀ p, p + β.length ≤ u.length →
        p % j = k → ((u ++ [a]).drop p).take β.length ≠ β := fun hnocc p hle hm h =>
      hnocc ⟨p, hle, hm, by
        have hdrop_u : u.drop p = ((u ++ [a]).drop p).take (u.length - p) := by
          rw [List.drop_append_of_le_length (by omega),
            List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
        have hmin : min β.length (u.length - p) = β.length := Nat.min_eq_left (by omega)
        rw [hdrop_u, List.take_take, hmin, h]⟩
    have hnocc_step : (∀ p, ¬ GoodPrefixPos β k j u p) → ¬ HasModOccurrence β k j u →
        ¬ HasModOccurrence β k j (u ++ [a]) := by
      intro hno_good hnocc ⟨p, hp_len, hp_mod, hp_eq⟩
      have hnot_old : ¬ p + β.length ≤ u.length := fun hle => hnot_old_fn hnocc p hle hp_mod hp_eq
      have hp_exact : p + β.length = u.length + 1 := by
        simp only [List.length_append, List.length_singleton] at hp_len; omega
      have hsub : u.drop p <+: ((u ++ [a]).drop p).take β.length := prefix_of_take_of_prefix
        (by rw [List.drop_append_of_le_length (by omega)]; exact ⟨[a], rfl⟩)
        (by simp; omega)
      rw [hp_eq] at hsub; exact hno_good p ⟨by omega, hp_mod, hsub, by simp; omega⟩
    rcases ih with ⟨hocc, heval⟩ | ⟨hnocc, ih⟩
    · left; refine ⟨?_, by rw [DFA.eval_append_singleton, heval]; rfl⟩
      have h1 := hasModOccurrence_take_mono (m₁ := u.length) (m₂ := u.length + 1) (Nat.le_succ _)
        (by simpa using hocc : HasModOccurrence β k j ((u ++ [a]).take u.length))
      rwa [← show (u ++ [a]).length = u.length + 1 by simp, List.take_length] at h1
    · rcases ih with ⟨t, heval, p₀, hp₀_good, hp₀_min, ht_val⟩ | ⟨r, heval, hno_good, hr_val, hr_ne⟩
      · have hu_drop : u.drop p₀ = β.take t.val := by
          obtain ⟨q, hq⟩ := hp₀_good.2.2.1
          have h1 : (u.drop p₀ ++ q).take t.val = u.drop p₀ := by
            rw [List.take_append_of_le_length (by simp [ht_val]), List.take_of_length_le (by simp [ht_val])]
          exact h1.symm.trans (congrArg (fun l : List α => l.take t.val) hq)
        let rem := β.take t.val ++ [a]
        by_cases hrem : rem = β
        · left
          refine ⟨⟨p₀, ?_, hp₀_good.2.1, ?_⟩, ?_⟩
          · have hlen_b : β.length = t.val + 1 := by
              have := congrArg List.length hrem; simp [rem, List.length_take] at this; omega
            have := hp₀_good.1; simp only [List.length_append, List.length_singleton]; omega
          · have hrem' : β.take t.val ++ [a] = β := hrem
            rw [List.drop_append_of_le_length hp₀_good.1, hu_drop, hrem', List.take_length]
          · rw [DFA.eval_append_singleton, heval]; dsimp [findModDFA]
            have hrem' : β.take t.val ++ [a] = β := hrem; simp only [hrem', ↓reduceIte]
        · right
          have hnocc' : ¬ HasModOccurrence β k j (u ++ [a]) := by
            rintro ⟨p, hp_len, hp_mod, hp_eq⟩
            have hnot_old : ¬ p + β.length ≤ u.length := fun hle => hnot_old_fn hnocc p hle hp_mod hp_eq
            have hp_exact : p + β.length = u.length + 1 := by
              simp only [List.length_append, List.length_singleton] at hp_len; omega
            have hp_le_u : p ≤ u.length := by omega
            have hsub : u.drop p <+: ((u ++ [a]).drop p).take β.length := prefix_of_take_of_prefix
              (by rw [List.drop_append_of_le_length hp_le_u]; exact ⟨[a], rfl⟩)
              (by simp; omega)
            have hle_p₀ := hp₀_min p ⟨hp_le_u, hp_mod, by rwa [hp_eq] at hsub, by simp; omega⟩
            have ht_eq : t.val = β.length - 1 := by have := t.isLt; omega
            have hp_eq_p₀ : p = p₀ := by omega
            subst hp_eq_p₀; rw [List.drop_append_of_le_length hp_le_u, hu_drop] at hp_eq
            have hlen_rem : rem.length = β.length := by simp [rem, List.length_take, ht_eq]; omega
            change rem.take β.length = β at hp_eq; rw [List.take_of_length_le hlen_rem.le] at hp_eq; exact hrem hp_eq
          refine ⟨hnocc', ?_⟩
          have hrem_eq : (u ++ [a]).drop p₀ = rem := by rw [List.drop_append_of_le_length hp₀_good.1, hu_drop]
          have hrem_len : rem.length = u.length + 1 - p₀ := by
            simpa [List.length_drop, List.length_append, List.length_singleton] using
              (congrArg List.length hrem_eq).symm
          have hgood_iff : ∀ p, GoodPrefixPos β k j (u ++ [a]) p ↔
              ∃ c : ℕ, GoodRemSuffix β j rem c ∧ p = p₀ + c * j := by
            intro p; constructor
            · rintro ⟨hp_len, hp_mod, hp_pref, hp_lt⟩
              have hp_ge_p₀ : p₀ ≤ p := by
                by_cases hpu : p ≤ u.length
                · exact hp₀_min p ⟨hpu, hp_mod,
                    List.IsPrefix.trans ⟨[a], by rw [List.drop_append_of_le_length hpu]⟩ hp_pref,
                    by simp only [List.length_drop, List.length_append, List.length_singleton] at hp_lt ⊢; omega⟩
                · simp only [List.length_append, List.length_singleton] at hp_len; have := hp₀_good.1; omega
              obtain ⟨c, hc⟩ := dvd_sub_of_mod_eq hp_ge_p₀ (hp₀_good.2.1.trans hp_mod.symm)
              have hp_eq : p = p₀ + c * j := by rw [mul_comm] at hc; omega
              have hdrop_cj : (u ++ [a]).drop p = rem.drop (c * j) := by rw [hp_eq, ← List.drop_drop, hrem_eq]
              refine ⟨c, ⟨by simp only [List.length_append, List.length_singleton] at hp_len; omega,
                by rwa [← hdrop_cj], by rwa [← hdrop_cj]⟩, hp_eq⟩
            · rintro ⟨c, ⟨hc_le, hc_pref, hc_lt⟩, rfl⟩
              have hdrop_cj : (u ++ [a]).drop (p₀ + c * j) = rem.drop (c * j) := by
                rw [← List.drop_drop, hrem_eq]
              have hp₀_u := hp₀_good.1
              refine ⟨by simp only [List.length_append, List.length_singleton]; omega,
                by rw [Nat.add_mul_mod_self_right, hp₀_good.2.1], by rwa [hdrop_cj], by rwa [hdrop_cj]⟩
          rcases goodRemSuffix_spec β k j hj hβ hk rem.length rem le_rfl with
            ⟨t', ht', c₀, hc₀_good, hc₀_min, ht'_val⟩ | ⟨r', hr', hnone', hr'_val, hr'_ne⟩
          · refine Or.inl ⟨t', ?_, p₀ + c₀ * j, (hgood_iff _).mpr ⟨c₀, hc₀_good, rfl⟩,
              fun p hp => let ⟨c, hc, hpe⟩ := (hgood_iff p).mp hp
                hpe ▸ Nat.add_le_add_left (Nat.mul_le_mul_right j (hc₀_min c hc)) p₀,
              by have hp₀_u := hp₀_good.1; simp only [List.length_append, List.length_singleton]; omega⟩
            rw [DFA.eval_append_singleton, heval]; simp only [findModDFA, rem, hrem, ite_false]
            exact congrArg Sum.inl ht'
          · refine Or.inr ⟨r', ?_, fun p hp => let ⟨c, hc, _⟩ := (hgood_iff p).mp hp; hnone' c hc, ?_, hr'_ne⟩
            · rw [DFA.eval_append_singleton, heval]; simp only [findModDFA, rem, hrem, ite_false]
              exact congrArg Sum.inl hr'
            · have hp₀_u := hp₀_good.1
              have hmod_ua : (u ++ [a]).length = p₀ + rem.length := by
                simp only [List.length_append, List.length_singleton]; omega
              rw [hr'_val, hmod_ua, Nat.add_mod, ← hp₀_good.2.1, Nat.mod_mod, ← Nat.add_mod]
      · right; refine ⟨hnocc_step hno_good hnocc, ?_⟩
        by_cases hmod_eq : (u.length + 1) % j = k
        · refine Or.inl ⟨⟨0, hβ⟩, ?_, u.length + 1, ⟨by simp, by simpa using hmod_eq,
              by simp [List.nil_prefix], by simpa using hβ⟩, fun p ⟨hp_len, hp_mod, hp_pref, hp_lt⟩ => by
            by_cases hpu : p ≤ u.length
            · exact absurd ⟨hpu, hp_mod,
                List.IsPrefix.trans ⟨[a], by rw [List.drop_append_of_le_length hpu]⟩ hp_pref,
                by simp only [List.length_drop, List.length_append, List.length_singleton] at hp_lt ⊢; omega⟩
                (hno_good p)
            · simp only [List.length_append, List.length_singleton] at hp_len; omega, by simp⟩
          rw [DFA.eval_append_singleton, heval]
          have hmod_r : (r.val + 1) % j = k := by rw [hr_val, Nat.mod_add_mod]; exact hmod_eq
          simp [findModDFA, matchStart, hmod_r]
        · have hmod_r : (r.val + 1) % j = (u.length + 1) % j := by rw [hr_val, Nat.mod_add_mod]
          refine Or.inr ⟨⟨(u.length + 1) % j, Nat.mod_lt _ hj⟩, ?_, fun p ⟨hp_len, hp_mod, hp_pref, hp_lt⟩ => by
            by_cases hpu : p ≤ u.length
            · exact hno_good p ⟨hpu, hp_mod,
                List.IsPrefix.trans ⟨[a], by rw [List.drop_append_of_le_length hpu]⟩ hp_pref,
                by simp only [List.length_drop, List.length_append, List.length_singleton] at hp_lt ⊢; omega⟩
            · have hpeq : p = u.length + 1 := by
                simp only [List.length_append, List.length_singleton] at hp_len; omega
              subst hpeq; exact hmod_eq (by simpa using hp_mod), by simp, hmod_eq⟩
          rw [DFA.eval_append_singleton, heval]; simp only [findModDFA, matchStart]
          split_ifs with hif
          · exact absurd (hmod_r ▸ hif) hmod_eq
          · exact congrArg Sum.inl (congrArg Sum.inl (Fin.ext hmod_r))

/-- Exact hit characterization of `findModDFA`. -/
theorem findModDFA_mem_accepts_iff {α : Type*} [DecidableEq α] (β : List α) (k j : ℕ)
    (hj : 0 < j) (hβ : 0 < β.length) (hk : k < j) (u : List α) :
    u ∈ (findModDFA β k j hj hβ hk).accepts ↔ HasModOccurrence β k j u := by
  rw [DFA.mem_accepts]
  rcases findModDFA_invariant β k j hj hβ hk u with ⟨hocc, heval⟩ | ⟨hnocc, hrest⟩
  · rw [heval]; simp [findModDFA, hocc]
  · constructor
    · intro heq; rcases hrest with ⟨_, he, _⟩ | ⟨_, he, _⟩ <;> rw [he] at heq <;> cases heq
    · intro h; exact absurd h hnocc

/-- Sequential composition of a trigger DFA `M : DFA α (Q₀ ⊕ Fin 1)` with a length-counting
`cycleDFA` of `q` states (`q ≥ 1`). State space is `Q₀ ⊕ Fin q`. -/
def seqCycleDFA {α Q₀ : Type*} (M : DFA α (Q₀ ⊕ Fin 1)) (q : ℕ) (hq : 0 < q)
    (r : Fin q) : DFA α (Q₀ ⊕ Fin q) where
  step s a := match s with
    | Sum.inl q₀ => match M.step (Sum.inl q₀) a with
      | Sum.inl q₁ => Sum.inl q₁ | Sum.inr _ => Sum.inr ⟨0, hq⟩
    | Sum.inr c => Sum.inr ⟨(c.val + 1) % q, Nat.mod_lt _ hq⟩
  start := match M.start with | Sum.inl q₀ => Sum.inl q₀ | Sum.inr _ => Sum.inr ⟨0, hq⟩
  accept := {Sum.inr r}

private lemma seqCycleDFA_evalFrom_inl {α Q₀ : Type*} (M : DFA α (Q₀ ⊕ Fin 1)) (q : ℕ)
    (hq : 0 < q) (r : Fin q) (c : Fin q) (v : List α) :
    (seqCycleDFA M q hq r).evalFrom (Sum.inr c) v = Sum.inr ⟨(c.val + v.length) % q, Nat.mod_lt _ hq⟩ := by
  induction v generalizing c with
  | nil => simp [seqCycleDFA, Nat.mod_eq_of_lt c.isLt]
  | cons a v ih =>
    rw [DFA.evalFrom_cons]
    change (seqCycleDFA M q hq r).evalFrom (Sum.inr ⟨(c.val + 1) % q, Nat.mod_lt _ hq⟩) v = _; rw [ih]
    simp only [List.length_cons, Sum.inr.injEq, Fin.ext_iff, Nat.mod_add_mod]
    rw [show c.val + 1 + v.length = c.val + (v.length + 1) by omega]

private lemma seqCycleDFA_no_hit {α Q₀ : Type*} (M : DFA α (Q₀ ⊕ Fin 1))
    (hstart : ∃ q₀, M.start = Sum.inl q₀) (q : ℕ) (hq : 0 < q) (r : Fin q) (u : List α)
    (hno : ∀ m ≤ u.length, ∃ q₀, M.eval (u.take m) = Sum.inl q₀) :
    ∃ q₀, (seqCycleDFA M q hq r).eval u = Sum.inl q₀ ∧ M.eval u = Sum.inl q₀ := by
  induction u using List.reverseRecOn with
  | nil => obtain ⟨q₀, hq₀⟩ := hstart; exact ⟨q₀, by simp [DFA.eval, seqCycleDFA, hq₀], hq₀⟩
  | append_singleton u a ih =>
    obtain ⟨q₀, hseq_u, hM_u⟩ := ih fun m hm => by
      have h1 := hno m (by simp; omega); rwa [List.take_append_of_le_length hm] at h1
    obtain ⟨q₁, hM_ua⟩ := hno (u.length + 1) (by simp)
    have hM_eq : M.eval (u ++ [a]) = Sum.inl q₁ := by
      rwa [List.take_of_length_le (by simp)] at hM_ua
    have hstep : M.step (Sum.inl q₀) a = Sum.inl q₁ := by
      have he := M.eval_append_singleton u a; rw [hM_u] at he; exact he.symm.trans hM_eq
    refine ⟨q₁, ?_, hM_eq⟩; rw [DFA.eval_append_singleton, hseq_u]; simp [seqCycleDFA, hstep]

private lemma seqCycleDFA_first_hit {α Q₀ : Type*} (M : DFA α (Q₀ ⊕ Fin 1))
    (hstart : ∃ q₀, M.start = Sum.inl q₀) (q : ℕ) (hq : 0 < q) (r : Fin q)
    (u : List α) {t : ℕ} (ht_pos : 0 < t) (ht_le : t ≤ u.length)
    (hbefore : ∀ m < t, ∃ q₀, M.eval (u.take m) = Sum.inl q₀) (hat : M.eval (u.take t) = Sum.inr 0) :
    (seqCycleDFA M q hq r).eval u = Sum.inr ⟨(u.length - t) % q, Nat.mod_lt _ hq⟩ := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
  have ht'_lt : t' < u.length := Nat.lt_of_succ_le ht_le
  have hsplit : u = u.take t' ++ u[t'] :: u.drop (t' + 1) := by
    conv_lhs => rw [← List.take_append_drop t' u]
    congr 1; rw [List.drop_eq_getElem_cons ht'_lt]
  obtain ⟨q₀, hseq_pre, hM_pre⟩ := seqCycleDFA_no_hit M hstart q hq r (u.take t') fun m hm => by
    have hm' : m ≤ t' := by simp only [List.length_take] at hm; omega
    rw [List.take_take, Nat.min_eq_left hm']; exact hbefore m (Nat.lt_succ_of_le hm')
  have hstep : M.step (Sum.inl q₀) u[t'] = Sum.inr 0 := by
    rw [List.take_succ_eq_append_getElem ht'_lt, DFA.eval_append_singleton, hM_pre] at hat; exact hat
  conv_lhs => rw [hsplit]
  rw [DFA.eval, DFA.evalFrom_of_append]
  change (seqCycleDFA M q hq r).evalFrom ((seqCycleDFA M q hq r).eval (u.take t'))
    (u[t'] :: u.drop (t' + 1)) = _
  rw [hseq_pre, DFA.evalFrom_cons,
    show (seqCycleDFA M q hq r).step (Sum.inl q₀) u[t'] = Sum.inr ⟨0, hq⟩ by simp [seqCycleDFA, hstep],
    seqCycleDFA_evalFrom_inl]; simp [List.length_drop]

private lemma card_spaced_occurrences_le {s : Finset ℕ} {n d : ℕ} (hd : 0 < d)
    (hs_sub : ∀ k ∈ s, k < n) (hs_gap : ∀ i ∈ s, ∀ j ∈ s, i < j → d ≤ j - i) :
    s.card ≤ n / d + 1 := by
  have hinj : Set.InjOn (fun k => k / d) (s : Set ℕ) := fun i hi j hj hij => by
    by_contra hne
    have hmul : d * (i / d) = d * (j / d) := congrArg (d * ·) hij
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hs_gap i hi j hj hlt; have := (Nat.div_add_mod i d).symm
      have := (Nat.div_add_mod j d).symm; have := Nat.mod_lt j hd; omega
    · have := hs_gap j hj i hi hgt; have := (Nat.div_add_mod i d).symm
      have := (Nat.div_add_mod j d).symm; have := Nat.mod_lt i hd; omega
  exact (Finset.card_le_card_of_injOn (fun k => k / d) (fun k hk => Finset.mem_coe.mpr
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs_sub k hk).le)))) hinj).trans (by simp)

/-- **Robson '89 Theorem 1 (`O(√(n log n))` Explicit Upper Bound):** For all `n ≥ 4` and any
two distinct length-`n` words `w, x : List α` over a finite alphabet `α`,
`sepNat w x ≤ 18 * √(n * log n) + 3700`. -/
theorem robson89_thm1_sqrt_log_bound {α : Type*} [Fintype α] [Nonempty α]
    {n : ℕ} (hn : 4 ≤ n) {w x : List α} (hw : w.length = n) (hx : x.length = n) (hne : w ≠ x) :
    (sepNat w x hne : ℝ) ≤ 18 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 3700 := by
  classical
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_ge1 : (1 : ℝ) < Real.log (n : ℝ) := by
    have hpow : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    exact lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hn_real)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
  have hlog_le_n : Real.log (n : ℝ) ≤ (n : ℝ) := by
    have h := Real.log_le_rpow_div (x := (n : ℝ)) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at h
    have hsq : (2 * Real.sqrt (n : ℝ)) ^ 2 ≤ (n : ℝ) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    have : 2 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
    linarith
  have hrad_ge4 : (4 : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by nlinarith
  have hrad_le_n2 : (n : ℝ) * Real.log (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  let L₀ : ℕ := Nat.ceil (Real.sqrt ((n : ℝ) * Real.log (n : ℝ)))
  have hL₀_ge2 : 2 ≤ L₀ := by
    have hsq : (2 : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
      (show (2 : ℝ) = Real.sqrt 4 by norm_num) ▸ Real.sqrt_le_sqrt hrad_ge4
    exact_mod_cast le_trans hsq (Nat.le_ceil _)
  have hL₀_le_n : L₀ ≤ n := Nat.ceil_le.mpr ((Real.sqrt_le_sqrt hrad_le_n2).trans_eq (Real.sqrt_sq (by positivity)))
  have hL₀_pos : 0 < L₀ := by omega
  have hL₀_real_ge : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) ≤ (L₀ : ℝ) := Nat.le_ceil _
  have hL₀_real_lt : (L₀ : ℝ) < Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hmain : ∀ {u v : List α} (hu : u.length = n) (hv : v.length = n) (huv : u ≠ v)
      {i₀ : ℕ} (hi₀ : i₀ < n) (hpre : u.take i₀ = v.take i₀) (hdiff : u[i₀] ≠ v[i₀])
      (hnp : L₀ ≤ i₀ + 1 → IsNonperiodic ((u.drop (i₀ + 1 - L₀)).take L₀)),
      (sepNat u v huv : ℝ) ≤ 18 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 3700 := by
    intro u v hu hv huv i₀ hi₀ hpre hdiff hnp_fn
    by_cases hshort : i₀ + 1 < L₀
    · have hsep := sep_le_prefix_diff huv (by omega) (by omega) hdiff
      have h1 : (sepNat u v huv : ℝ) ≤ (L₀ : ℝ) + 1 := by exact_mod_cast (by omega : sepNat u v huv ≤ L₀ + 1)
      nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))]
    · have hlong : L₀ ≤ i₀ + 1 := Nat.le_of_not_lt hshort
      let s₀ := i₀ + 1 - L₀; let β := (u.drop s₀).take L₀
      have hβ_len : β.length = L₀ := by simp [β, List.length_take, List.length_drop]; omega
      have hβ_pos : 0 < β.length := by omega
      have hnp : IsNonperiodic β := hnp_fn hlong
      let occU : Finset ℕ := (Finset.range n).filter fun k => k + L₀ ≤ n ∧ (u.drop k).take L₀ = β
      let occU' := occU.erase s₀
      have hcard_occ : occU'.card ≤ n / (L₀ / 2 + 1) + 1 := card_spaced_occurrences_le (by omega)
        (fun k hk => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).1)
        (fun a ha b hb hab => by
          rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at ha hb
          have h1 := nonperiodic_occurrences_spaced hnp hab (by rw [hβ_len]; exact ha.2.2.2.symm)
            (by rw [hβ_len]; exact hb.2.2.2.symm) (by rw [hβ_len]; omega) (by rw [hβ_len]; omega)
          rw [hβ_len] at h1; omega)
      obtain ⟨j, hj_prime, _, hj_le_B, hj_avoid⟩ := exists_prime_avoiding_finset
        (n := n) (L := 2) (m := n / (L₀ / 2 + 1) + 1) (s₀ := s₀) (by omega) le_rfl (by omega)
        (fun k hk => by rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk; exact ⟨hk.2.1.le, hk.1⟩)
        hcard_occ
      have hj_pos : 0 < j := hj_prime.pos
      let kmod := s₀ % j; have hkmod : kmod < j := Nat.mod_lt s₀ hj_pos
      let M := findModDFA β kmod j hj_pos hβ_pos hkmod
      have hocc_u_at : HasModOccurrence β kmod j (u.take (i₀ + 1)) :=
        ⟨s₀, by simp [List.length_take, hβ_len]; omega, rfl, by
          rw [List.drop_take, show i₀ + 1 - s₀ = L₀ by omega, List.take_length]⟩
      have hnot_u_before : ∀ m < i₀ + 1, ¬ HasModOccurrence β kmod j (u.take m) :=
        fun m hm ⟨p, hp_len, hp_mod, hp_eq⟩ => by
          simp only [List.length_take, hβ_len] at hp_len
          have hp_le_m : p + L₀ ≤ m := (Nat.le_min.mp hp_len).1
          have hp_in : p ∈ occU' := by
            rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
            refine ⟨by omega, by omega, by omega, ?_⟩
            have htake_p : ((u.take m).drop p).take β.length = (u.drop p).take L₀ := by
              rw [List.drop_take, List.take_take, hβ_len, Nat.min_eq_left (by omega)]
            rwa [htake_p] at hp_eq
          exact hj_avoid p hp_in hp_mod
      have hM_u_hit : M.eval (u.take (i₀ + 1)) = Sum.inr 0 := by
        rcases findModDFA_invariant β kmod j hj_pos hβ_pos hkmod (u.take (i₀ + 1)) with ⟨_, he⟩ | ⟨hnocc, _⟩
        · exact he
        · exact absurd hocc_u_at hnocc
      have hno_hit_eval : ∀ w0 : List α, ¬ HasModOccurrence β kmod j w0 → ∃ q₀, M.eval w0 = Sum.inl q₀ :=
        fun w0 hw0 => by
          rcases findModDFA_invariant β kmod j hj_pos hβ_pos hkmod w0 with ⟨h1, _⟩ | ⟨_, ⟨t, ht, _⟩ | ⟨r, hr, _⟩⟩
          · exact absurd h1 hw0
          · exact ⟨Sum.inr t, ht⟩
          · exact ⟨Sum.inl r, hr⟩
      have hnot_v_before : ∀ m ≤ i₀, ¬ HasModOccurrence β kmod j (v.take m) := fun m hm => by
        have htake_eq : v.take m = u.take m := by
          rw [← Nat.min_eq_left hm, ← List.take_take, ← hpre, List.take_take, Nat.min_eq_left hm]
        rw [htake_eq]; exact hnot_u_before m (Nat.lt_succ_of_le hm)
      have hnot_v_at : ¬ HasModOccurrence β kmod j (v.take (i₀ + 1)) := by
        rintro ⟨p, hp_len, hp_mod, hp_eq⟩; simp only [List.length_take, hβ_len] at hp_len
        have hp_le : p + L₀ ≤ i₀ + 1 := (Nat.le_min.mp hp_len).1
        rcases lt_or_eq_of_le (show p ≤ s₀ by omega) with hp_lt | rfl
        · apply hnot_v_before i₀ le_rfl ⟨p, by simp [List.length_take, hβ_len]; omega, hp_mod, ?_⟩
          have htake_v : ((v.take (i₀ + 1)).drop p).take β.length = ((v.take i₀).drop p).take β.length := by
            rw [List.drop_take, List.drop_take, List.take_take, List.take_take, hβ_len,
              Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
          rwa [← htake_v]
        · have hv_get : (((v.take (i₀ + 1)).drop s₀).take β.length)[L₀ - 1]'(by
              simp [List.length_take, List.length_drop, hβ_len]; omega) = v[i₀]'(by omega) := by
            simp [List.getElem_take, List.getElem_drop, show s₀ + (L₀ - 1) = i₀ by omega]
          have hβ_get : β[L₀ - 1]'(by omega) = u[i₀]'(by omega) := by
            simp [β, List.getElem_take, List.getElem_drop, show s₀ + (L₀ - 1) = i₀ by omega]
          have hcon := congrArg (fun l => l[L₀ - 1]?) hp_eq
          rw [List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop, hβ_len]; omega),
            List.getElem?_eq_getElem (by omega), Option.some.injEq, hv_get, hβ_get] at hcon
          exact hdiff hcon.symm
      have hsep_bound : sepNat u v huv ≤ j + L₀ + Nat.floor ((44 / 10 : ℝ) * Real.log (n : ℝ)) + 1 := by
        by_cases hv_occ : HasModOccurrence β kmod j v
        · have hex_t : ∃ m : ℕ, m ≤ v.length ∧ HasModOccurrence β kmod j (v.take m) :=
            ⟨v.length, le_rfl, by simpa using hv_occ⟩
          let t₂ := Nat.find hex_t; have ht₂_spec := Nat.find_spec hex_t
          have ht₂_gt : i₀ + 1 < t₂ := by
            by_contra hle; rcases lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
            · exact hnot_v_before t₂ (Nat.lt_succ_iff.mp hlt) ht₂_spec.2
            · exact hnot_v_at (heq ▸ ht₂_spec.2)
          have ht₂_before : ∀ m < t₂, ¬ HasModOccurrence β kmod j (v.take m) := fun m hm hocc_m =>
            Nat.find_min hex_t hm ⟨Nat.le_trans hm.le ht₂_spec.1, hocc_m⟩
          obtain ⟨q, hq_prime, hq_real, hq_mod⟩ := exists_prime_ne_mod_le_44_ln
            (n := n) (by omega) (Nat.sub_le n (i₀ + 1)) (Nat.sub_le n t₂) (by have := ht₂_spec.1; omega)
          have hq_pos : 0 < q := hq_prime.pos; let r_acc : Fin q := ⟨(n - (i₀ + 1)) % q, Nat.mod_lt _ hq_pos⟩
          let D := seqCycleDFA M q hq_pos r_acc
          have hD_u : D.eval u = Sum.inr r_acc := by
            rw [seqCycleDFA_first_hit M ⟨_, rfl⟩ q hq_pos r_acc u (Nat.succ_pos _) (by omega)
              (fun m hm => hno_hit_eval _ (hnot_u_before m hm)) hM_u_hit]; congr 1; ext; simp [hu, r_acc]
          have hD_v : D.eval v = Sum.inr ⟨(n - t₂) % q, Nat.mod_lt _ hq_pos⟩ := by
            have hM_v_hit : M.eval (v.take t₂) = Sum.inr 0 := by
              rcases findModDFA_invariant β kmod j hj_pos hβ_pos hkmod (v.take t₂) with ⟨_, he⟩ | ⟨hn, _⟩
              · exact he
              · exact absurd ht₂_spec.2 hn
            rw [seqCycleDFA_first_hit M ⟨_, rfl⟩ q hq_pos r_acc v (by omega) ht₂_spec.1
              (fun m hm => hno_hit_eval _ (ht₂_before m hm)) hM_v_hit]; congr 1; ext; simp [hv, t₂]
          have hle_card := sepNat_le_card huv D (by rw [DFA.mem_accepts, hD_u]; rfl) (by
            rw [DFA.mem_accepts, hD_v]; intro h
            simp only [D, seqCycleDFA, Set.mem_singleton_iff, Sum.inr.injEq, Fin.ext_iff, r_acc] at h
            exact hq_mod h.symm)
          have hcard_val : Fintype.card ((Fin j ⊕ Fin β.length) ⊕ Fin q) = j + L₀ + q := by simp [hβ_len]
          have hq_floor : q ≤ Nat.floor ((44 / 10 : ℝ) * Real.log (n : ℝ)) := Nat.le_floor hq_real
          rw [hcard_val] at hle_card; omega
        · have hu_acc : u ∈ M.accepts := by
            rw [findModDFA_mem_accepts_iff]
            simpa [List.take_length] using
              hasModOccurrence_take_mono (m₁ := i₀ + 1) (m₂ := u.length) (by omega) hocc_u_at
          have hle_card := sepNat_le_card huv M hu_acc (by rw [findModDFA_mem_accepts_iff]; exact hv_occ)
          have hcard_val : Fintype.card ((Fin j ⊕ Fin β.length) ⊕ Fin 1) = j + L₀ + 1 := by simp [hβ_len]
          rw [hcard_val] at hle_card; omega
      have hj_real : (j : ℝ) ≤ 3624 + 8 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 4 * Real.log (n : ℝ) := by
        have hdiv_r : ((n / (L₀ / 2 + 1) : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (L₀ : ℝ) := by
          have hhalf : (L₀ : ℝ) / 2 ≤ ((L₀ / 2 : ℕ) : ℝ) + 1 := by
            have : (L₀ : ℝ) ≤ 2 * ((L₀ / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast (by omega : L₀ ≤ 2 * (L₀ / 2) + 2)
            linarith
          have hcast : ((n / (L₀ / 2 + 1) : ℕ) : ℝ) * (((L₀ / 2 : ℕ) : ℝ) + 1) ≤ (n : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self n (L₀ / 2 + 1)
          have hmul := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (n / (L₀ / 2 + 1)))
          have hL₀_pos_r : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_pos
          rw [le_div_iff₀ hL₀_pos_r]; linarith
        have hm_real : ((n / (L₀ / 2 + 1) + 1 : ℕ) : ℝ) * Real.log (n : ℝ) ≤
            2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ) := by
          have hmul1 := mul_le_mul_of_nonneg_right (by push_cast; linarith : ((n / (L₀ / 2 + 1) + 1 : ℕ) : ℝ) ≤
            2 * (n : ℝ) / (L₀ : ℝ) + 1) hlog_nn
          have hdiv_sqrt : (n : ℝ) / (L₀ : ℝ) * Real.log (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) := by
            have hL₀_pos_r : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_pos
            have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ (n : ℝ) * Real.log (n : ℝ))
            have hmul_l := mul_le_mul_of_nonneg_right hL₀_real_ge (Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ)))
            rw [div_mul_eq_mul_div, div_le_iff₀ hL₀_pos_r]; linarith
          linarith [show (2 * (n : ℝ) / (L₀ : ℝ) + 1) * Real.log (n : ℝ) =
            2 * ((n : ℝ) / (L₀ : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ) by ring]
        have hceil_r : (Nat.ceil (((n / (L₀ / 2 + 1) + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) : ℝ) ≤
            2 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + Real.log (n : ℝ) + 1 :=
          (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
        have hB_r : (max 3600 (5 * 2 + 4 * Nat.ceil
            (((n / (L₀ / 2 + 1) + 1 : ℕ) : ℝ) * Real.log (n : ℝ)) + 10) : ℝ) ≤
            3624 + 8 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 4 * Real.log (n : ℝ) := by
          push_cast; apply max_le
          · linarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))]
          · push_cast at hceil_r; linarith
        exact (by exact_mod_cast hj_le_B : (j : ℝ) ≤ _).trans hB_r
      have hlog_le_rad : Real.log (n : ℝ) ≤ Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) :=
        (Real.sqrt_sq hlog_nn).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
      have hq_floor_r : (Nat.floor ((44 / 10 : ℝ) * Real.log (n : ℝ)) : ℝ) ≤ (44 / 10 : ℝ) * Real.log (n : ℝ) :=
        Nat.floor_le (mul_nonneg (by norm_num) hlog_nn)
      have hsep_r : (sepNat u v huv : ℝ) ≤ (j : ℝ) + (L₀ : ℝ) +
          (Nat.floor ((44 / 10 : ℝ) * Real.log (n : ℝ)) : ℝ) + 1 := by exact_mod_cast hsep_bound
      linarith
  have hfirst : ∃ (i₀ : ℕ) (_ : i₀ < n), w.take i₀ = x.take i₀ ∧ w[i₀] ≠ x[i₀] := by
    rcases list_take_eq_or_first_diff w x n hw.symm.le hx.symm.le with heq | hex
    · exfalso; exact hne ((List.take_of_length_le hw.le).symm.trans (heq.trans (List.take_of_length_le hx.le)))
    · exact hex
  obtain ⟨i₀, hi₀, hpre, hdiff⟩ := hfirst
  rcases Nat.lt_or_ge (i₀ + 1) L₀ with hshort | hlong
  · have hsep := sep_le_prefix_diff hne (by omega) (by omega) hdiff
    have h1 : (sepNat w x hne : ℝ) ≤ (L₀ : ℝ) + 1 := by exact_mod_cast (by omega : sepNat w x hne ≤ L₀ + 1)
    nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (n : ℝ))]
  · let s₀ := i₀ + 1 - L₀; let pref := (w.take i₀).drop s₀
    have hw_sub : (w.drop s₀).take L₀ = pref ++ [w[i₀]'(by omega)] := by
      have htake_w : (w.take (i₀ + 1)).drop s₀ = pref ++ [w[i₀]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by omega),
          List.drop_append_of_le_length (by simp [List.length_take]; omega)]
      rwa [List.drop_take, show i₀ + 1 - s₀ = L₀ by omega] at htake_w
    have hx_sub : (x.drop s₀).take L₀ = pref ++ [x[i₀]'(by omega)] := by
      have htake_x : (x.take (i₀ + 1)).drop s₀ = pref ++ [x[i₀]'(by omega)] := by
        rw [List.take_succ_eq_append_getElem (by omega),
          List.drop_append_of_le_length (by simp [List.length_take]; omega)]
        dsimp [pref]; rw [hpre]
      rwa [List.drop_take, show i₀ + 1 - s₀ = L₀ by omega] at htake_x
    rcases robson89_lemma1 hdiff with hnp_w | hnp_x
    · exact hmain hw hx hne hi₀ hpre hdiff (fun _ => by rw [hw_sub]; exact hnp_w)
    · rw [sepNat_symm w x hne]
      exact hmain hx hw hne.symm hi₀ hpre.symm hdiff.symm (fun _ => by rw [hx_sub]; exact hnp_x)

/-- **Goralčík–Koubek '86 (`S(n) = o(n)`):** The worst-case binary DFA separating state
complexity satisfies `worstCaseSep Bool n / n → 0` as `n → ∞`. -/
theorem gk86_sublinear_worstCaseSep_littleO :
    Filter.Tendsto (fun n : ℕ => (worstCaseSep Bool n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
  have hbound : ∀ n : ℕ, 4 ≤ n → (worstCaseSep Bool n : ℝ) / (n : ℝ) ≤
        18 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) + (3700 : ℝ) / (n : ℝ) := by
    intro n hn
    have hsup : worstCaseSep Bool n ≤ Nat.floor (18 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 3700) := by
      unfold worstCaseSep; apply Finset.sup_le; intro p _
      split_ifs with hne
      · exact Nat.le_floor (robson89_thm1_sqrt_log_bound hn (by simp) (by simp) hne)
      · exact Nat.zero_le _
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have h1 : (worstCaseSep Bool n : ℝ) ≤ 18 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 3700 :=
      (by exact_mod_cast hsup : (worstCaseSep Bool n : ℝ) ≤ _).trans (Nat.floor_le (by positivity))
    have hsqrt_div : Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) / (n : ℝ) = Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) := by
      have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
      rw [Real.sqrt_div hlog_nn, div_eq_iff hn_pos.ne']
      have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
      calc Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) = Real.sqrt (n : ℝ) * Real.sqrt (Real.log (n : ℝ)) :=
            Real.sqrt_mul hn_pos.le _
        _ = (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by
            field_simp [hs_ne]
        _ = (Real.sqrt (Real.log (n : ℝ)) / Real.sqrt (n : ℝ)) * (n : ℝ) := by rw [Real.mul_self_sqrt hn_pos.le]
    calc (worstCaseSep Bool n : ℝ) / (n : ℝ) ≤ (18 * Real.sqrt ((n : ℝ) * Real.log (n : ℝ)) + 3700) / (n : ℝ) :=
          div_le_div_of_nonneg_right h1 hn_pos.le
      _ = 18 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) + (3700 : ℝ) / (n : ℝ) := by rw [← hsqrt_div]; ring
  have hlog_div_tendsto : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun n : ℕ => (2 : ℝ) / Real.sqrt (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using Filter.Tendsto.const_mul 2
        (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (by filter_upwards [Filter.eventually_ge_atTop 1] with n hn
          exact div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (by positivity))
      (by
        filter_upwards [Filter.eventually_ge_atTop 1] with n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
        have hlog := Real.log_le_rpow_div (x := (n : ℝ)) hn_pos.le (by norm_num : (0 : ℝ) < 1 / 2)
        rw [← Real.sqrt_eq_rpow] at hlog
        have hs : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
        have hs_ne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn_pos).ne'
        have hdiv := div_le_div_of_nonneg_right hlog hn_pos.le
        have heq : (Real.sqrt (n : ℝ) / (1 / 2 : ℝ)) / (n : ℝ) = 2 / Real.sqrt (n : ℝ) := by
          calc (Real.sqrt (n : ℝ) / (1 / 2 : ℝ)) / (n : ℝ) =
              (2 * Real.sqrt (n : ℝ)) / (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by rw [hs]; ring
            _ = 2 / Real.sqrt (n : ℝ) := by field_simp [hs_ne]
        linarith)
  have hrhs_tendsto :
      Filter.Tendsto (fun n : ℕ => 18 * Real.sqrt (Real.log (n : ℝ) / (n : ℝ)) + (3700 : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
    have h1 := Filter.Tendsto.const_mul 18 ((Real.continuous_sqrt.tendsto 0).comp hlog_div_tendsto)
    have h2 : Filter.Tendsto (fun n : ℕ => (3700 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      simpa [div_eq_mul_inv] using
        Filter.Tendsto.const_mul (3700 : ℝ) (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
    simpa [Real.sqrt_zero] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto
    (by filter_upwards [Filter.eventually_ge_atTop 1] with n _; positivity)
    (by filter_upwards [Filter.eventually_ge_atTop 4] with n hn; exact hbound n hn)

/-! ## Section 3: Equal-Length `Ω(log N)` Lower Bounds, Reversals, and Conjugates -/

/-- For any `m`-state `DFA` (`m ≥ 1`), symbol `a`, and starting state `q`, iterating `a` becomes
periodic with period `Nat.lcmUpto m` once length reaches `m - 1`. -/
theorem dfa_evalFrom_pow_periodic {α : Type*} {m : ℕ} (hm : 1 ≤ m) (M : DFA α (Fin m))
    (q : Fin m) (a : α) {k : ℕ} (hk : m - 1 ≤ k) :
    M.evalFrom q (List.replicate k a) = M.evalFrom q (List.replicate (k + Nat.lcmUpto m) a) := by
  let f : Fin (m + 1) → Fin m := fun i => M.evalFrom q (List.replicate i.val a)
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : i.val < j.val with H
  · exact H hm M q a hk j i hij.symm heq.symm (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
      (fun h => hij (Fin.ext h.symm)))
  let d := j.val - i.val
  have hd_pos : 0 < d := by omega
  have hd_le : d ≤ m := by omega
  have hd_dvd : d ∣ Nat.lcmUpto m := Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩)
  obtain ⟨c, hc⟩ := hd_dvd
  have hstep : M.evalFrom (M.evalFrom q (List.replicate i.val a)) (List.replicate d a) =
      M.evalFrom q (List.replicate i.val a) := by
    rw [← DFA.evalFrom_of_append, ← List.replicate_add, show i.val + d = j.val by omega]
    exact heq.symm
  have hloop : ∀ c' : ℕ, M.evalFrom q (List.replicate (i.val + c' * d) a) =
      M.evalFrom q (List.replicate i.val a) := fun c' => by
    induction c' with
    | zero => simp
    | succ c' ih =>
      rw [Nat.succ_mul, ← add_assoc, List.replicate_add, DFA.evalFrom_of_append, ih]; exact hstep
  have hlcm : M.evalFrom q (List.replicate (i.val + Nat.lcmUpto m) a) =
      M.evalFrom q (List.replicate i.val a) := by rw [hc, mul_comm]; exact hloop c
  have hk_eq1 : List.replicate k a = List.replicate i.val a ++ List.replicate (k - i.val) a := by
    rw [← List.replicate_add, Nat.add_sub_cancel' (by omega)]
  have hk_eq2 : List.replicate (k + Nat.lcmUpto m) a =
      List.replicate (i.val + Nat.lcmUpto m) a ++ List.replicate (k - i.val) a := by
    rw [← List.replicate_add, show i.val + Nat.lcmUpto m + (k - i.val) = k + Nat.lcmUpto m by omega]
  rw [hk_eq1, hk_eq2, DFA.evalFrom_of_append, DFA.evalFrom_of_append, hlcm]

private lemma dfa_evalFrom_pow_lcm_le {α : Type*} {m t : ℕ} (hm : 1 ≤ m) (hmt : m ≤ t)
    (M : DFA α (Fin m)) (q : Fin m) (a : α) :
    M.evalFrom q (List.replicate (t - 1) a) = M.evalFrom q (List.replicate (t - 1 + Nat.lcmUpto t) a) := by
  have hdiv : Nat.lcmUpto m ∣ Nat.lcmUpto t := Finset.lcm_mono (Finset.Icc_subset_Icc_right hmt)
  obtain ⟨c, hc⟩ := hdiv
  have hstep : ∀ s : ℕ, M.evalFrom q (List.replicate ((t - 1) + s * Nat.lcmUpto m) a) =
      M.evalFrom q (List.replicate (t - 1) a) := fun s => by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.succ_mul, ← add_assoc]; exact (dfa_evalFrom_pow_periodic hm M q a (by omega)).symm.trans ih
  rw [hc, mul_comm]; exact (hstep c).symm

private lemma lcmUpto_log_le_seven_t {t : ℕ} (ht : 2 ≤ t) :
    Real.log ((2 * (t - 1) + Nat.lcmUpto t : ℕ) : ℝ) ≤ 7 * (t : ℝ) := by
  have hψ_eq : Chebyshev.psi (t : ℝ) = Real.log (Nat.lcmUpto t : ℝ) := Chebyshev.psi_eq_log_lcmUpto t
  have hψ_le : Chebyshev.psi (t : ℝ) ≤ (Real.log 4 + 4) * (t : ℝ) := Chebyshev.psi_le_const_mul_self (by positivity)
  have hlog4 : Real.log (4 : ℝ) < 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
  have hlog_lcm : Real.log (Nat.lcmUpto t : ℝ) ≤ (5.4 : ℝ) * (t : ℝ) := by
    linarith [mul_le_mul_of_nonneg_right (show Real.log 4 + 4 ≤ 5.4 by linarith) (by positivity : (0 : ℝ) ≤ (t : ℝ))]
  have ht_dvd_lcm : t ≤ Nat.lcmUpto t :=
    Nat.le_of_dvd (Nat.lcmUpto_pos t) (Finset.dvd_lcm (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hlog3 : Real.log 3 < 1.2 := (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by
    have := Real.exp_one_gt_d9
    have hexp : Real.exp (1.2 : ℝ) = Real.exp 1 * Real.exp (0.2 : ℝ) := by rw [← Real.exp_add]; norm_num
    have h02 : (1.2 : ℝ) ≤ Real.exp (0.2 : ℝ) := by linarith [Real.add_one_le_exp (0.2 : ℝ)]
    nlinarith)
  have hN_pos : (0 : ℝ) < ((2 * (t - 1) + Nat.lcmUpto t : ℕ) : ℝ) := by
    exact_mod_cast (by have := Nat.lcmUpto_pos t; omega : 0 < 2 * (t - 1) + Nat.lcmUpto t)
  calc Real.log ((2 * (t - 1) + Nat.lcmUpto t : ℕ) : ℝ)
      ≤ Real.log (3 * (Nat.lcmUpto t : ℝ)) := Real.log_le_log hN_pos (by exact_mod_cast (by omega :
          2 * (t - 1) + Nat.lcmUpto t ≤ 3 * Nat.lcmUpto t))
    _ = Real.log 3 + Real.log (Nat.lcmUpto t : ℝ) :=
        Real.log_mul (by norm_num) (by exact_mod_cast (Nat.lcmUpto_ne_zero t))
    _ ≤ 1.2 + 5.4 * (t : ℝ) := by linarith
    _ ≤ 7 * (t : ℝ) := by linarith [show (2 : ℝ) ≤ (t : ℝ) by exact_mod_cast ht]

/-- **DESW '11 Theorem 1 (Equal-Length Binary `Ω(log N)` Lower Bound):**
For every `t ≥ 2`, `w = 0^{t-1} 1^{t-1+lcm(1..t)}` and `x = 0^{t-1+lcm(1..t)} 1^{t-1}` have equal
length `N = 2(t - 1) + lcm(1..t)` and satisfy `sepNat w x ≥ t + 1 ≥ (1 / 7) * log N`. -/
theorem desw11_thm1_equal_length_lower_bound {t : ℕ} (ht : 2 ≤ t) :
    let L := Nat.lcmUpto t
    let w : List Bool := List.replicate (t - 1) false ++ List.replicate (t - 1 + L) true
    let x : List Bool := List.replicate (t - 1 + L) false ++ List.replicate (t - 1) true
    w.length = x.length ∧
    ∃ hne : w ≠ x, t + 1 ≤ sepNat w x hne ∧ (1 / 7 : ℝ) * Real.log (w.length : ℝ) ≤ (sepNat w x hne : ℝ) := by
  intro L w x
  have hL_pos : 0 < L := Nat.lcmUpto_pos t
  have hne : w ≠ x := by
    intro h; have hidx := congrArg (fun l : List Bool => l[t - 1]?) h
    have hw_idx : w[t - 1]? = some true := by
      rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self, List.getElem?_replicate]
      simp [hL_pos]
    have hx_idx : x[t - 1]? = some false := by
      rw [List.getElem?_append_left (by simp; omega), List.getElem?_replicate]
      simp [show t - 1 < t - 1 + L by omega]
    rw [hw_idx, hx_idx] at hidx; cases hidx
  have ht_ge : t + 1 ≤ sepNat w x hne := by
    by_contra hlt; obtain ⟨M, hw_acc, hx_rej⟩ := sepNat_spec w x hne
    have hm_pos : 1 ≤ sepNat w x hne := by have := two_le_sepNat w x hne; omega
    have h0 := dfa_evalFrom_pow_lcm_le hm_pos (by omega : sepNat w x hne ≤ t) M M.start false
    have h1 := dfa_evalFrom_pow_lcm_le hm_pos (by omega : sepNat w x hne ≤ t) M
      (M.evalFrom M.start (List.replicate (t - 1) false)) true
    have heval_eq : M.eval w = M.eval x := by simp only [DFA.eval, w, x, DFA.evalFrom_of_append]; rw [← h0, ← h1]
    exact hx_rej (by simpa [DFA.mem_accepts, heval_eq] using hw_acc)
  refine ⟨by simp [w, x]; omega, hne, ht_ge, ?_⟩
  have hsep_ge : (t : ℝ) + 1 ≤ (sepNat w x hne : ℝ) := by exact_mod_cast ht_ge
  have hlog := lcmUpto_log_le_seven_t ht
  rw [show w.length = 2 * (t - 1) + L by simp [w]; omega]; linarith

/-- **DESW '11 Proposition 8 (Reversal `Ω(log n)` Lower Bound):**
For `t ≥ 2`, `w = 0^{t-1} 1 0^{t-1+lcm(1..t)}` differs from `w.reverse`, yet requires
`sepNat w w.reverse ≥ t + 1 ≥ (1 / 7) * log |w|`. -/
theorem desw11_prop8_reversal_lower_bound {t : ℕ} (ht : 2 ≤ t) :
    let L := Nat.lcmUpto t
    let w : List Bool := List.replicate (t - 1) false ++ [true] ++ List.replicate (t - 1 + L) false
    ∃ hne : w ≠ w.reverse, t + 1 ≤ sepNat w w.reverse hne ∧
      (1 / 7 : ℝ) * Real.log (w.length : ℝ) ≤ (sepNat w w.reverse hne : ℝ) := by
  intro L w
  have hL_pos : 0 < L := Nat.lcmUpto_pos t
  have hrev : w.reverse = List.replicate (t - 1 + L) false ++ [true] ++ List.replicate (t - 1) false := by
    simp [w, List.reverse_append, List.reverse_replicate, List.append_assoc]
  have hne : w ≠ w.reverse := by
    intro h; rw [hrev] at h; have hidx := congrArg (fun l : List Bool => l[t - 1]?) h
    have hw_idx : w[t - 1]? = some true := by simp [w, List.append_assoc]
    have hr_idx : (List.replicate (t - 1 + L) false ++ [true] ++ List.replicate (t - 1) false)[t - 1]? =
        some false := by simp [List.append_assoc, List.getElem?_append_left, show t - 1 < t - 1 + L by omega]
    rw [hw_idx, hr_idx] at hidx; cases hidx
  have ht_ge : t + 1 ≤ sepNat w w.reverse hne := by
    by_contra hlt; obtain ⟨M, hw_acc, hr_rej⟩ := sepNat_spec w w.reverse hne
    have hm_pos : 1 ≤ sepNat w w.reverse hne := by have := two_le_sepNat w w.reverse hne; omega
    have h0 := dfa_evalFrom_pow_lcm_le hm_pos (by omega : sepNat w w.reverse hne ≤ t) M M.start false
    let q := M.step (M.evalFrom M.start (List.replicate (t - 1) false)) true
    have h1 := dfa_evalFrom_pow_lcm_le hm_pos (by omega : sepNat w w.reverse hne ≤ t) M q false
    have heval_eq : M.eval w = M.eval w.reverse := by
      have hL : M.eval w = M.evalFrom q (List.replicate (t - 1 + L) false) := by
        simp only [DFA.eval, w, List.append_assoc, DFA.evalFrom_of_append, DFA.evalFrom_cons, DFA.evalFrom_nil]; rfl
      have hR : M.eval w.reverse = M.evalFrom q (List.replicate (t - 1) false) := by
        let wRev : List Bool := List.replicate (t - 1 + L) false ++ [true] ++ List.replicate (t - 1) false
        calc M.eval w.reverse = M.eval wRev := congrArg M.eval hrev
          _ = M.evalFrom q (List.replicate (t - 1) false) := by
              simp only [DFA.eval, wRev, List.append_assoc, DFA.evalFrom_of_append, DFA.evalFrom_cons,
                DFA.evalFrom_nil]; rw [← h0]
      rw [hL, ← h1, hR]
    exact hr_rej (by simpa [DFA.mem_accepts, heval_eq] using hw_acc)
  refine ⟨hne, ht_ge, ?_⟩
  have hlog : Real.log ((2 * (t - 1) + L + 1 : ℕ) : ℝ) ≤ 7 * (t : ℝ) + 1 := by
    have hlt := Real.log_le_log (by positivity : (0 : ℝ) < (2 * (t - 1) + L + 1 : ℕ))
      (by exact_mod_cast (by omega : 2 * (t - 1) + L + 1 ≤ 2 * (2 * (t - 1) + L)) :
        ((2 * (t - 1) + L + 1 : ℕ) : ℝ) ≤ (2 * (2 * (t - 1) + L : ℕ) : ℝ))
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : 2 * (t - 1) + L ≠ 0))] at hlt
    linarith [lcmUpto_log_le_seven_t ht, Real.log_two_lt_d9]
  have hsep_r : (t : ℝ) + 1 ≤ (sepNat w w.reverse hne : ℝ) := by exact_mod_cast ht_ge
  rw [show w.length = 2 * (t - 1) + L + 1 by simp [w]; omega]; linarith

private lemma dfa_fin2_1000_eq_0010 {m : ℕ} (hm : m = 2) (M : DFA Bool (Fin m)) :
    M.eval [true, false, false, false] = M.eval [false, false, true, false] := by
  subst hm; let f : Fin 2 → Fin 2 := fun s => M.step s false
  have hfin2 : ∀ y : Fin 2, y = 0 ∨ y = 1 := fun y => by
    by_cases hy : y = 0
    · exact Or.inl hy
    · right; ext; have hlt := y.isLt; have hne : y.val ≠ 0 := fun hz => hy (Fin.ext hz); omega
  have hconst_or_invol : (∀ u v, f u = f v) ∨ (∀ u, f (f u) = u) := by
    rcases hfin2 (f 0) with ha | ha <;> rcases hfin2 (f 1) with hb | hb
    · left; intro u v; rcases hfin2 u with rfl | rfl <;> rcases hfin2 v with rfl | rfl <;> simp [ha, hb]
    · right; intro u; rcases hfin2 u with rfl | rfl <;> simp [ha, hb]
    · right; intro u; rcases hfin2 u with rfl | rfl <;> simp [ha, hb]
    · left; intro u v; rcases hfin2 u with rfl | rfl <;> rcases hfin2 v with rfl | rfl <;> simp [ha, hb]
  change f (f (f (M.step M.start true))) = f (M.step (f (f M.start)) true)
  rcases hconst_or_invol with hc | hi
  · exact hc _ _
  · rw [hi, hi]

/-- **DESW '11 Reversal Asymmetry Witness:** `sep(1000, 0010) = 3` while `sep(0001, 0100) = 2`. -/
theorem desw11_prop8_asymmetry :
    let w : List Bool := [true, false, false, false]
    let x : List Bool := [false, false, true, false]
    (∃ hne : w ≠ x, sepNat w x hne = 3) ∧
      (∃ hneR : w.reverse ≠ x.reverse, sepNat w.reverse x.reverse hneR = 2) := by
  refine ⟨⟨by decide, le_antisymm ?_ ?_⟩, ⟨by decide, le_antisymm ?_ ?_⟩⟩
  · let M3 : DFA Bool (Fin 3) := {
      step := fun s b => if s = 0 then (if b then 1 else 2) else if s = 1 then 1 else 2
      start := 0, accept := {1}
    }
    exact sepNat_le_of_fin (by decide) M3
      (by rw [DFA.mem_accepts, DFA.eval]; simp [M3]) (by rw [DFA.mem_accepts, DFA.eval]; simp [M3])
  · by_contra hlt
    have hge := two_le_sepNat [true, false, false, false] [false, false, true, false] (by decide)
    have heq2 : sepNat [true, false, false, false] [false, false, true, false] (by decide) = 2 := by omega
    obtain ⟨M, hw, hx⟩ := sepNat_spec [true, false, false, false] [false, false, true, false] (by decide)
    rw [DFA.mem_accepts, dfa_fin2_1000_eq_0010 heq2 M] at hw; exact hx hw
  · let M2 : DFA Bool (Fin 2) := { step := fun _ b => if b then 1 else 0, start := 0, accept := {1} }
    exact sepNat_le_of_fin (by decide) M2
      (by rw [DFA.mem_accepts, DFA.eval]; simp [M2]) (by rw [DFA.mem_accepts, DFA.eval]; simp [M2])
  · exact two_le_sepNat _ _ (by decide)

/-- Two words `w` and `x` are conjugates (cyclic shifts of each other) if `w = u ++ v` and
`x = v ++ u` for some prefix `u` and suffix `v`. -/
def IsConjugate {α : Type*} (w x : List α) : Prop :=
  ∃ u v : List α, w = u ++ v ∧ x = v ++ u

/-- **DESW '11 Proposition 9 (Conjugate `Ω(log n)` Lower Bound):**
For `t ≥ 2`, `w = 0^{t-1} 1 0^{t-1+lcm(1..t)} 1` and `x = 0^{t-1+lcm(1..t)} 1 0^{t-1} 1` are
distinct conjugates satisfying `sepNat w x ≥ t + 1 ≥ (1 / 7) * log |w|`. -/
theorem desw11_prop9_conjugate_lower_bound {t : ℕ} (ht : 2 ≤ t) :
    let L := Nat.lcmUpto t
    let w : List Bool := List.replicate (t - 1) false ++ [true] ++ List.replicate (t - 1 + L) false ++ [true]
    let x : List Bool := List.replicate (t - 1 + L) false ++ [true] ++ List.replicate (t - 1) false ++ [true]
    IsConjugate w x ∧ ∃ hne : w ≠ x, t + 1 ≤ sepNat w x hne ∧
      (1 / 7 : ℝ) * Real.log (w.length : ℝ) ≤ (sepNat w x hne : ℝ) := by
  intro L w x
  have hL_pos : 0 < L := Nat.lcmUpto_pos t
  have hconj : IsConjugate w x :=
    ⟨List.replicate (t - 1) false ++ [true], List.replicate (t - 1 + L) false ++ [true],
      by simp [w, List.append_assoc], by simp [x, List.append_assoc]⟩
  have hne : w ≠ x := by
    intro h; have hidx := congrArg (fun l : List Bool => l[t - 1]?) h
    have hw_idx : w[t - 1]? = some true := by simp [w, List.append_assoc]
    have hx_idx : x[t - 1]? = some false := by
      simp [x, List.append_assoc, List.getElem?_append_left, show t - 1 < t - 1 + L by omega]
    rw [hw_idx, hx_idx] at hidx; cases hidx
  have ht_ge : t + 1 ≤ sepNat w x hne := by
    by_contra hlt; obtain ⟨M, hw_acc, hx_rej⟩ := sepNat_spec w x hne
    have hm_pos : 1 ≤ sepNat w x hne := by have := two_le_sepNat w x hne; omega
    have h0 := dfa_evalFrom_pow_lcm_le hm_pos (by omega : sepNat w x hne ≤ t) M M.start false
    let q := M.step (M.evalFrom M.start (List.replicate (t - 1) false)) true
    have h1 := dfa_evalFrom_pow_lcm_le hm_pos (by omega : sepNat w x hne ≤ t) M q false
    have hpre : M.eval (List.replicate (t - 1) false ++ [true] ++ List.replicate (t - 1 + L) false) =
        M.eval (List.replicate (t - 1 + L) false ++ [true] ++ List.replicate (t - 1) false) := by
      have hL : M.eval (List.replicate (t - 1) false ++ [true] ++ List.replicate (t - 1 + L) false) =
          M.evalFrom q (List.replicate (t - 1 + L) false) := by
        simp only [DFA.eval, List.append_assoc, DFA.evalFrom_of_append, DFA.evalFrom_cons, DFA.evalFrom_nil]; rfl
      have hR : M.eval (List.replicate (t - 1 + L) false ++ [true] ++ List.replicate (t - 1) false) =
          M.evalFrom q (List.replicate (t - 1) false) := by
        simp only [DFA.eval, List.append_assoc, DFA.evalFrom_of_append, DFA.evalFrom_cons, DFA.evalFrom_nil]; rw [← h0]
      rw [hL, ← h1, hR]
    have heval_eq : M.eval w = M.eval x := by
      change M.eval ((List.replicate (t - 1) false ++ [true] ++ List.replicate (t - 1 + L) false) ++ [true]) =
        M.eval ((List.replicate (t - 1 + L) false ++ [true] ++ List.replicate (t - 1) false) ++ [true])
      rw [DFA.eval_append_singleton, DFA.eval_append_singleton, hpre]
    exact hx_rej (by simpa [DFA.mem_accepts, heval_eq] using hw_acc)
  refine ⟨hconj, hne, ht_ge, ?_⟩
  have hlog : Real.log ((2 * (t - 1) + L + 2 : ℕ) : ℝ) ≤ 7 * (t : ℝ) + 1 := by
    have hlt := Real.log_le_log (by positivity : (0 : ℝ) < (2 * (t - 1) + L + 2 : ℕ))
      (by exact_mod_cast (by omega : 2 * (t - 1) + L + 2 ≤ 2 * (2 * (t - 1) + L)) :
        ((2 * (t - 1) + L + 2 : ℕ) : ℝ) ≤ (2 * (2 * (t - 1) + L : ℕ) : ℝ))
    rw [Real.log_mul (by norm_num) (by exact_mod_cast (by omega : 2 * (t - 1) + L ≠ 0))] at hlt
    linarith [lcmUpto_log_le_seven_t ht, Real.log_two_lt_d9]
  have hsep_r : (t : ℝ) + 1 ≤ (sepNat w x hne : ℝ) := by exact_mod_cast ht_ge
  rw [show w.length = 2 * (t - 1) + L + 2 by simp [w]; omega]; linarith

/-! ## Section 4: Fingerprints (`O(log n)` / `O(d log n)`) and Bounded Hamming Distance -/

/-- Number of occurrences of symbol `a` in word `w`, using `DecidableEq α`. -/
def symbolCount {α : Type*} [DecidableEq α] (a : α) (w : List α) : ℕ :=
  w.countP (fun b => decide (b = a))

/-- `p`-state modular counter `DFA` tracking `symbolCount a w % p` and accepting residue `r`. -/
def modCountDFA {α : Type*} [DecidableEq α] (a : α) (p : ℕ) (hp : 0 < p) (r : Fin p) :
    DFA α (Fin p) where
  step c b := ⟨(c.val + if b = a then 1 else 0) % p, Nat.mod_lt _ hp⟩
  start := ⟨0, hp⟩
  accept := {r}

private lemma modCountDFA_eval {α : Type*} [DecidableEq α] (a : α) (p : ℕ) (hp : 0 < p)
    (r : Fin p) (w : List α) :
    (modCountDFA a p hp r).eval w = ⟨symbolCount a w % p, Nat.mod_lt _ hp⟩ := by
  induction w using List.reverseRecOn with
  | nil => ext; simp [DFA.eval, modCountDFA, symbolCount]
  | append_singleton u b ih =>
    rw [DFA.eval_append_singleton, ih]; ext; dsimp [modCountDFA, symbolCount]; rw [List.countP_append]
    by_cases h : b = a <;> simp [h, Nat.mod_add_mod]

/-- **DESW '11 Proposition 6 (Symbol-Count `O(log n)` Bound):** If `w, x : List α` have length at
most `n` (`n ≥ 2`) and differ in the count of some symbol `a`, then `sepNat w x ≤ 4.4 * log n`. -/
theorem desw11_prop6_symbol_count {α : Type u} [Fintype α] [Nonempty α] [DecidableEq α]
    {n : ℕ} (hn : 2 ≤ n) {w x : List α} (hw : w.length ≤ n) (hx : x.length ≤ n)
    {a : α} (hdiff : symbolCount a w ≠ symbolCount a x) :
    ∃ hne : w ≠ x, (sepNat w x hne : ℝ) ≤ (44 / 10 : ℝ) * Real.log (n : ℝ) := by
  have hne : w ≠ x := fun h => hdiff (h ▸ rfl)
  have hcw : symbolCount a w ≤ n := (List.countP_le_length).trans hw
  have hcx : symbolCount a x ≤ n := (List.countP_le_length).trans hx
  obtain ⟨p, hp_prime, hp_real, hp_mod⟩ := exists_prime_ne_mod_le_44_ln hn hcw hcx hdiff
  have hp_pos : 0 < p := hp_prime.pos
  let r : Fin p := ⟨symbolCount a w % p, Nat.mod_lt _ hp_pos⟩
  let M := modCountDFA a p hp_pos r
  have hw_acc : w ∈ M.accepts := by rw [DFA.mem_accepts, modCountDFA_eval]; rfl
  have hx_rej : x ∉ M.accepts := by
    rw [DFA.mem_accepts, modCountDFA_eval]; intro h
    simp only [M, modCountDFA, Set.mem_singleton_iff, Fin.ext_iff, r] at h; exact hp_mod h.symm
  have hsep : sepNat w x hne ≤ p := by simpa [Fintype.card_fin] using sepNat_le_card hne M hw_acc hx_rej
  exact ⟨hne, le_trans (by exact_mod_cast hsep) hp_real⟩

/-- Number of ending positions `0 ≤ i < w.length` at which pattern `β` occurs as a suffix of
`w.take (i + 1)`. -/
def countPatternOccurrences {α : Type*} [DecidableEq α] (β w : List α) : ℕ :=
  ((Finset.range w.length).filter fun i => β <:+ w.take (i + 1)).card

private lemma countPatternOccurrences_le_length {α : Type*} [DecidableEq α] (β w : List α) :
    countPatternOccurrences β w ≤ w.length :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range w.length)

private lemma countPatternOccurrences_append_singleton {α : Type*} [DecidableEq α]
    (β u : List α) (a : α) :
    countPatternOccurrences β (u ++ [a]) = countPatternOccurrences β u + if β <:+ u ++ [a] then 1 else 0 := by
  simp only [countPatternOccurrences, List.length_append, List.length_singleton,
    Finset.range_add_one, Finset.filter_insert]
  have hsub : (Finset.range u.length).filter (fun i => β <:+ (u ++ [a]).take (i + 1)) =
      (Finset.range u.length).filter (fun i => β <:+ u.take (i + 1)) :=
    Finset.filter_congr fun i hi => by rw [List.take_append_of_le_length (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
  have hnot : u.length ∉ (Finset.range u.length).filter (fun i => β <:+ (u ++ [a]).take (i + 1)) := by simp
  rw [show (u ++ [a]).take (u.length + 1) = u ++ [a] from List.take_of_length_le (by simp)]
  split_ifs with hsuf
  · rw [Finset.card_insert_of_notMem hnot, hsub]
  · rw [hsub, Nat.add_zero]

/-- Product `(β.length + 1) * p`-state DFA pairing `suffixMatcherDFA β` with a modulo-`p`
occurrence counter that increments whenever `β` completes a suffix match. -/
def suffixCountDFA {α : Type*} [DecidableEq α] (β : List α) (p : ℕ) (hp : 0 < p)
    (r : Fin p) : DFA α (Fin (β.length + 1) × Fin p) where
  step s a :=
    let q' := longestPrefSuffix β (β.take s.1.val ++ [a])
    (q', ⟨(s.2.val + if q'.val = β.length then 1 else 0) % p, Nat.mod_lt _ hp⟩)
  start := (⟨0, Nat.zero_lt_succ _⟩, ⟨0, hp⟩)
  accept := { s | s.2 = r }

private lemma suffixCountDFA_eval {α : Type*} [DecidableEq α] (β : List α) (p : ℕ) (hp : 0 < p)
    (r : Fin p) (u : List α) :
    (suffixCountDFA β p hp r).eval u =
      (longestPrefSuffix β u, ⟨countPatternOccurrences β u % p, Nat.mod_lt _ hp⟩) := by
  induction u using List.reverseRecOn with
  | nil =>
    have h0 : longestPrefSuffix β ([] : List α) = ⟨0, Nat.zero_lt_succ _⟩ := by
      simpa [DFA.eval, suffixMatcherDFA] using (suffixMatcherDFA_eval β []).symm
    exact Prod.ext h0.symm (Fin.ext (by simp [DFA.eval, suffixCountDFA, countPatternOccurrences]))
  | append_singleton u a ih =>
    rw [DFA.eval_append_singleton, ih]; dsimp [suffixCountDFA]
    have hlps := (longestPrefSuffix_append_singleton β u a).symm
    have hcnt := countPatternOccurrences_append_singleton β u a
    have hsuf_iff := longestPrefSuffix_eq_length_iff β (u ++ [a])
    refine Prod.ext hlps (Fin.ext ?_); dsimp only; rw [hlps, hcnt]
    by_cases hs : β <:+ u ++ [a]
    · simp [hs, hsuf_iff.mpr hs, Nat.mod_add_mod]
    · have hne_suf : (longestPrefSuffix β (u ++ [a])).val ≠ β.length := fun h => hs (hsuf_iff.mp h)
      simp [hs, hne_suf]

/-- **DESW '11 Proposition 7 (Pattern-Count `O(d log n)` Bound):** If pattern `β` of length `d`
occurs a different number of times in words `w, x` of length at most `n` (`n ≥ 2`), then
`sepNat w x ≤ 4.4 * (d + 1) * log n` (and `≤ 9 * d * log n` when `1 ≤ d`). -/
theorem desw11_prop7_pattern_count {α : Type u} [Fintype α] [Nonempty α] [DecidableEq α]
    {n : ℕ} (hn : 2 ≤ n) {β w x : List α} (hw : w.length ≤ n) (hx : x.length ≤ n)
    (hdiff : countPatternOccurrences β w ≠ countPatternOccurrences β x) :
    ∃ hne : w ≠ x,
      (sepNat w x hne : ℝ) ≤ ((β.length + 1 : ℕ) : ℝ) * ((44 / 10 : ℝ) * Real.log (n : ℝ)) ∧
      (1 ≤ β.length → (sepNat w x hne : ℝ) ≤ 9 * (β.length : ℝ) * Real.log (n : ℝ)) := by
  have hne : w ≠ x := fun h => hdiff (h ▸ rfl)
  obtain ⟨p, hp_prime, hp_real, hp_mod⟩ := exists_prime_ne_mod_le_44_ln hn
    ((countPatternOccurrences_le_length β w).trans hw) ((countPatternOccurrences_le_length β x).trans hx) hdiff
  have hp_pos : 0 < p := hp_prime.pos
  let r : Fin p := ⟨countPatternOccurrences β w % p, Nat.mod_lt _ hp_pos⟩
  let M := suffixCountDFA β p hp_pos r
  have hw_acc : w ∈ M.accepts := by rw [DFA.mem_accepts, suffixCountDFA_eval]; rfl
  have hx_rej : x ∉ M.accepts := by
    rw [DFA.mem_accepts, suffixCountDFA_eval]; intro h
    simp only [M, suffixCountDFA, Set.mem_ofPred_eq, Fin.ext_iff, r] at h; exact hp_mod h.symm
  have hsep : sepNat w x hne ≤ (β.length + 1) * p := by
    simpa [Fintype.card_prod, Fintype.card_fin] using sepNat_le_card hne M hw_acc hx_rej
  have hbound : (sepNat w x hne : ℝ) ≤ ((β.length + 1 : ℕ) : ℝ) * ((44 / 10 : ℝ) * Real.log (n : ℝ)) :=
    le_trans (by exact_mod_cast hsep) (mul_le_mul_of_nonneg_left hp_real (by positivity))
  refine ⟨hne, hbound, fun hd => ?_⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hd_r : (1 : ℝ) ≤ (β.length : ℝ) := by exact_mod_cast hd
  have hdp : ((β.length + 1 : ℕ) : ℝ) ≤ 2 * (β.length : ℝ) := by push_cast; linarith
  have h1 := mul_le_mul_of_nonneg_right hdp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 44 / 10) hlog_nn)
  have h2 := mul_nonneg (by linarith : (0 : ℝ) ≤ (β.length : ℝ)) hlog_nn
  linarith

/-- Hamming distance between `w` and `x` on their common length `min w.length x.length`. -/
def hammingDist {α : Type*} [DecidableEq α] (w x : List α) : ℕ :=
  ((Finset.range (min w.length x.length)).filter fun i => w[i]? ≠ x[i]?).card

/-- `2p`-state DFA counting modulo-`2` occurrences of symbol `a` at indices congruent to `k (mod p)`. -/
def parityModPosDFA {α : Type*} [DecidableEq α] (a : α) (k p : ℕ) (hp : 0 < p)
    (b₀ : Fin 2) : DFA α (Fin p × Fin 2) where
  step s b :=
    (⟨(s.1.val + 1) % p, Nat.mod_lt _ hp⟩,
      if s.1.val = k ∧ b = a then ⟨(s.2.val + 1) % 2, by omega⟩ else s.2)
  start := (⟨0, hp⟩, 0)
  accept := { s | s.2 = b₀ }

private lemma parityModPosDFA_eval {α : Type*} [DecidableEq α] (a : α) (k p : ℕ) (hp : 0 < p)
    (b₀ : Fin 2) (u : List α) :
    (parityModPosDFA a k p hp b₀).eval u =
      (⟨u.length % p, Nat.mod_lt _ hp⟩,
        ⟨((Finset.range u.length).filter fun i => i % p = k ∧ u[i]? = some a).card % 2, by omega⟩) := by
  induction u using List.reverseRecOn with
  | nil => refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> simp [DFA.eval, parityModPosDFA]
  | append_singleton u b ih =>
    rw [DFA.eval_append_singleton, ih]; dsimp [parityModPosDFA]
    refine Prod.ext (Fin.ext (by simp [Nat.mod_add_mod])) (Fin.ext ?_)
    have hsub : ∀ c : α, (Finset.range u.length).filter (fun i => i % p = k ∧ (u ++ [c])[i]? = some a) =
        (Finset.range u.length).filter (fun i => i % p = k ∧ u[i]? = some a) := fun c =>
      Finset.filter_congr fun i hi => by rw [List.getElem?_append_left (Finset.mem_range.mp hi)]
    have hfilt : (Finset.range (u ++ [b]).length).filter (fun i => i % p = k ∧ (u ++ [b])[i]? = some a) =
        (if u.length % p = k ∧ b = a then fun s => insert u.length s else id)
          ((Finset.range u.length).filter (fun i => i % p = k ∧ u[i]? = some a)) := by
      simp only [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert]
      rw [show (u ++ [b])[u.length]? = some b by rw [List.getElem?_append_right le_rfl]; simp]
      by_cases hc : u.length % p = k ∧ b = a
      · simp [hc.1, hc.2, hsub]
      · simp only [Option.some.injEq]; simp [hc, hsub b]
    have hnot : u.length ∉ (Finset.range u.length).filter (fun i => i % p = k ∧ u[i]? = some a) := by simp
    have hcard := congrArg Finset.card hfilt; dsimp only; rw [hcard]
    by_cases hc : u.length % p = k ∧ b = a
    · simp [hc, Finset.card_insert_of_notMem hnot, Nat.mod_add_mod]
    · simp [hc]

/-- **DESW '11 Theorem 2 (Bounded Hamming Distance `O(d log n)` Upper Bound):**
Any two distinct length-`n` words (`n ≥ 4`) at Hamming distance at most `d` satisfy
`sepNat w x ≤ 7250 * d * log n`. -/
theorem desw11_thm2_hamming_dist {α : Type u} [Fintype α] [Nonempty α] [DecidableEq α]
    {n d : ℕ} (hn : 4 ≤ n) {w x : List α} (hw : w.length = n) (hx : x.length = n)
    (hne : w ≠ x) (hd : hammingDist w x ≤ d) :
    (sepNat w x hne : ℝ) ≤ 7250 * (d : ℝ) * Real.log (n : ℝ) := by
  have hfirst : ∃ (i₁ : ℕ) (_ : i₁ < n), w.take i₁ = x.take i₁ ∧ w[i₁] ≠ x[i₁] := by
    rcases list_take_eq_or_first_diff w x n hw.symm.le hx.symm.le with heq | hex
    · exfalso; exact hne ((List.take_of_length_le hw.le).symm.trans (heq.trans (List.take_of_length_le hx.le)))
    · exact hex
  obtain ⟨i₁, hi₁, _, hdiff_i₁⟩ := hfirst
  let diffSet : Finset ℕ := (Finset.range n).filter fun i => w[i]? ≠ x[i]?
  have hi₁_mem : i₁ ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi₁, by
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
    exact fun h => hdiff_i₁ (Option.some.inj h)⟩
  have hdiff_eq : diffSet.card = hammingDist w x := by simp [hammingDist, diffSet, hw, hx]
  have hd_pos : 1 ≤ d := by have := Finset.card_pos.mpr ⟨i₁, hi₁_mem⟩; omega
  let s' := diffSet.erase i₁
  have hs'_card : s'.card ≤ d - 1 := by
    have h1 := Finset.card_erase_of_mem hi₁_mem; change (diffSet.erase i₁).card ≤ d - 1; rw [h1, hdiff_eq]; omega
  obtain ⟨p, hp_prime, _, hp_le_B, hp_avoid⟩ := exists_prime_avoiding_finset
    (n := n) (L := 2) (m := d - 1) (s₀ := i₁) (by omega) le_rfl hi₁.le
    (fun k hk => by rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk; exact ⟨hk.2.1.le, hk.1⟩)
    hs'_card
  have hp_pos : 0 < p := hp_prime.pos
  let a := w[i₁]'(by omega); let kmod := i₁ % p
  let Sw := (Finset.range w.length).filter fun i => i % p = kmod ∧ w[i]? = some a
  let Sx := (Finset.range x.length).filter fun i => i % p = kmod ∧ x[i]? = some a
  have hcw_eq : Sw.card = Sx.card + 1 := by
    have hagree : ∀ i, i < n → i ≠ i₁ → i % p = kmod → w[i]? = x[i]? := fun i hi_n heq hi_mod => by
      by_contra hne_i
      exact hp_avoid i (Finset.mem_erase.mpr ⟨heq, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_n, hne_i⟩⟩) hi_mod
    have hset : Sw = insert i₁ Sx := by
      ext i; simp only [Sw, Sx, Finset.mem_insert, Finset.mem_filter, Finset.mem_range, hw, hx]; constructor
      · rintro ⟨hi_n, hi_mod, hi_a⟩
        by_cases heq : i = i₁
        · exact Or.inl heq
        · exact Or.inr ⟨hi_n, hi_mod, hagree i hi_n heq hi_mod ▸ hi_a⟩
      · rintro (rfl | ⟨hi_n, hi_mod, hi_a⟩)
        · exact ⟨hi₁, rfl, List.getElem?_eq_getElem (by omega)⟩
        · have heq : i ≠ i₁ := fun h => by
            subst h; rw [List.getElem?_eq_getElem (by omega)] at hi_a; exact hdiff_i₁ (Option.some.inj hi_a).symm
          exact ⟨hi_n, hi_mod, (hagree i hi_n heq hi_mod).symm ▸ hi_a⟩
    have hi₁_not : i₁ ∉ Sx := fun hm => by
      simp only [Sx, Finset.mem_filter, Finset.mem_range, hx] at hm
      rw [List.getElem?_eq_getElem (by omega)] at hm; exact hdiff_i₁ (Option.some.inj hm.2.2).symm
    rw [hset, Finset.card_insert_of_notMem hi₁_not]
  let b₀ : Fin 2 := ⟨Sw.card % 2, by omega⟩; let M := parityModPosDFA a kmod p hp_pos b₀
  have hsep : sepNat w x hne ≤ 2 * p := by
    have := sepNat_le_card hne M (by rw [DFA.mem_accepts, parityModPosDFA_eval]; rfl) (by
      rw [DFA.mem_accepts, parityModPosDFA_eval]; intro h
      simp only [M, parityModPosDFA, Set.mem_ofPred_eq, Fin.ext_iff, b₀] at h
      change Sx.card % 2 = Sw.card % 2 at h; omega)
    simp only [Fintype.card_prod, Fintype.card_fin] at this; omega
  have hlog_gt1 : (1 : ℝ) < Real.log (n : ℝ) := by
    have hpow : Real.log (4 : ℝ) = 2 * Real.log 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have hlog4 : (1 : ℝ) < Real.log 4 := by linarith [Real.log_two_gt_d9]
    exact lt_of_lt_of_le hlog4 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hB_r : (max 3600 (5 * 2 + 4 * Nat.ceil (((d - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) + 10) : ℝ) ≤
      3625 * (d : ℝ) * Real.log (n : ℝ) := by
    have hceil : (Nat.ceil (((d - 1 : ℕ) : ℝ) * Real.log (n : ℝ)) : ℝ) ≤ ((d - 1 : ℕ) : ℝ) * Real.log (n : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hd_r : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_pos
    have hdm1 : ((d - 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.sub_le d 1
    have hdn : (1 : ℝ) ≤ (d : ℝ) * Real.log (n : ℝ) := by nlinarith
    apply max_le
    · nlinarith
    · have := mul_le_mul_of_nonneg_right hdm1 (by linarith : 0 ≤ Real.log (n : ℝ)); nlinarith
  have hp_r : (p : ℝ) ≤ 3625 * (d : ℝ) * Real.log (n : ℝ) := le_trans (by exact_mod_cast hp_le_B) hB_r
  have hsep_r : (sepNat w x hne : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hsep
  linarith

/-! ## Section 5: NFA Separation (`nsep`), Frobenius Gap, `2DPDA`, and `S_4` -/

/-- `M : NFA α Q` separates `w` from `x` if `M` accepts `w` and rejects `x`. -/
def NFASeparates {α Q : Type*} (M : NFA α Q) (w x : List α) : Prop :=
  w ∈ M.accepts ∧ x ∉ M.accepts

/-- Every pair of distinct words is separated by a finite-state `NFA`. -/
theorem exists_fin_nfa_separating {α : Type u} (w x : List α) (hne : w ≠ x) :
    ∃ n : ℕ, ∃ M : NFA α (Fin n), NFASeparates M w x := by
  obtain ⟨n, M, hw, hx⟩ := exists_fin_dfa_separates w x hne
  exact ⟨n, M.toNFA, by simpa [NFASeparates, DFA.toNFA_correct] using ⟨hw, hx⟩⟩

/-- Minimum state count `nsep(w, x)` of an `NFA` accepting `w` and rejecting `x`. -/
noncomputable def nsepNat {α : Type u} [Fintype α] [Nonempty α] (w x : List α) (hne : w ≠ x) : ℕ :=
  @Nat.find (fun m => ∃ M : NFA α (Fin m), NFASeparates M w x)
    (Classical.decPred _) (exists_fin_nfa_separating w x hne)

/-- Specification witness for `nsepNat w x hne`. -/
theorem nsepNat_spec {α : Type u} [Fintype α] [Nonempty α] (w x : List α) (hne : w ≠ x) :
    ∃ M : NFA α (Fin (nsepNat w x hne)), NFASeparates M w x :=
  @Nat.find_spec (fun m => ∃ M : NFA α (Fin m), NFASeparates M w x)
    (Classical.decPred _) (exists_fin_nfa_separating w x hne)

/-- Upper bound `nsepNat w x ≤ m` from any separating `Fin m` NFA. -/
theorem nsepNat_le_of_fin {α : Type u} [Fintype α] [Nonempty α] {w x : List α} (hne : w ≠ x)
    {m : ℕ} (M : NFA α (Fin m)) (hsep : NFASeparates M w x) :
    nsepNat w x hne ≤ m :=
  @Nat.find_min' (fun k => ∃ N : NFA α (Fin k), NFASeparates N w x)
    (Classical.decPred _) (exists_fin_nfa_separating w x hne) m ⟨M, hsep⟩

/-- Upper bound `nsepNat w x ≤ Fintype.card Q` from any separating finite-state `NFA`. -/
theorem nsepNat_le_card {α : Type u} [Fintype α] [Nonempty α] {Q : Type*} [Fintype Q]
    {w x : List α} (hne : w ≠ x) (M : NFA α Q) (hsep : NFASeparates M w x) :
    nsepNat w x hne ≤ Fintype.card Q := by
  let e := Fintype.equivFin Q
  let M' : NFA α (Fin (Fintype.card Q)) :=
    { step s a := e '' M.step (e.symm s) a, start := e '' M.start, accept := e '' M.accept }
  have heval : ∀ (u : List α) (S : Set Q), M'.evalFrom (e '' S) u = e '' M.evalFrom S u := fun u => by
    induction u using List.reverseRecOn with
    | nil => intro S; rfl
    | append_singleton u a ih =>
      intro S; rw [NFA.evalFrom_append, ih S, NFA.evalFrom_append]
      ext s; simp only [NFA.evalFrom_singleton, NFA.mem_stepSet, Set.mem_image, M']
      exact ⟨fun ⟨t, ⟨q, hq, hqt⟩, ⟨y, hy, hys⟩⟩ => by subst hqt; subst hys; exact ⟨y, ⟨q, hq, by simpa using hy⟩, rfl⟩,
        fun ⟨y, ⟨q, hq, hy⟩, hys⟩ => by subst hys; exact ⟨e q, ⟨q, hq, rfl⟩, ⟨y, by simpa using hy, rfl⟩⟩⟩
  refine nsepNat_le_of_fin hne M' ⟨?_, ?_⟩
  · obtain ⟨s, hs, hse⟩ := hsep.1
    rw [NFA.mem_accepts]
    exact ⟨e s, ⟨s, hs, rfl⟩, by rw [show M'.start = e '' M.start from rfl, heval]; exact ⟨s, hse, rfl⟩⟩
  · rintro ⟨s, ⟨t, ht, hst⟩, hte⟩
    change _ ∈ M'.evalFrom M'.start x at hte
    rw [show M'.start = e '' M.start from rfl, heval] at hte
    obtain ⟨u, hu, hue⟩ := hte
    have hut : u = t := e.injective (hue.trans hst.symm); subst hut
    exact hsep.2 ⟨u, ht, hu⟩

/-- Deterministic separation always bounds nondeterministic separation: `nsepNat ≤ sepNat`. -/
theorem nsepNat_le_sepNat {α : Type u} [Fintype α] [Nonempty α] (w x : List α) (hne : w ≠ x) :
    nsepNat w x hne ≤ sepNat w x hne := by
  obtain ⟨M, hw, hx⟩ := sepNat_spec w x hne
  exact nsepNat_le_of_fin hne M.toNFA (by simpa [NFASeparates, DFA.toNFA_correct] using ⟨hw, hx⟩)

/-- **DESW '11 Theorem 5 (NFA Reversal Symmetry):** `nsep(w, x) = nsep(wᴿ, xᴿ)` for any distinct
words `w, x`. -/
theorem desw11_thm5_nsep_reverse_eq {α : Type u} [Fintype α] [Nonempty α]
    (w x : List α) (hne : w ≠ x) :
    nsepNat w x hne = nsepNat w.reverse x.reverse
      (fun h => hne (by have := congrArg List.reverse h; simpa using this)) := by
  let hneR : w.reverse ≠ x.reverse := fun h => hne (by have := congrArg List.reverse h; simpa using this)
  apply le_antisymm
  · obtain ⟨M, hw, hx⟩ := nsepNat_spec w.reverse x.reverse hneR
    exact nsepNat_le_of_fin hne M.reverse ⟨by rwa [NFA.mem_accepts_reverse], by rwa [NFA.mem_accepts_reverse]⟩
  · obtain ⟨M, hw, hx⟩ := nsepNat_spec w x hne
    exact nsepNat_le_of_fin hneR M.reverse
      ⟨by simpa [NFA.mem_accepts_reverse] using hw, by simpa [NFA.mem_accepts_reverse] using hx⟩

private lemma nfa_fin1_accepts_iff_of_same_supp {α : Type*} (M : NFA α (Fin 1)) (w x : List α)
    (hsame : ∀ a, a ∈ w ↔ a ∈ x) : w ∈ M.accepts ↔ x ∈ M.accepts := by
  have hmem : ∀ (u : List α) (S : Set (Fin 1)),
      (0 : Fin 1) ∈ M.evalFrom S u ↔ (0 : Fin 1) ∈ S ∧ ∀ a ∈ u, (0 : Fin 1) ∈ M.step 0 a := fun u => by
    induction u with
    | nil => intro S; simp
    | cons a u ih =>
      intro S; rw [NFA.evalFrom_cons, ih]; simp only [NFA.mem_stepSet, List.mem_cons, forall_eq_or_imp]
      exact ⟨fun ⟨⟨t, ht, hs⟩, hu⟩ => by rw [Fin.eq_zero t] at ht hs; exact ⟨ht, hs, hu⟩,
        fun ⟨hS, ha, hu⟩ => ⟨⟨0, hS, ha⟩, hu⟩⟩
  have hacc : ∀ u : List α, u ∈ M.accepts ↔
      (0 : Fin 1) ∈ M.accept ∧ (0 : Fin 1) ∈ M.start ∧ ∀ a ∈ u, (0 : Fin 1) ∈ M.step 0 a := fun u => by
    rw [NFA.mem_accepts]
    exact ⟨fun ⟨s, hs, hsu⟩ => by rw [Fin.eq_zero s] at hs hsu; exact ⟨hs, (hmem u M.start).mp hsu⟩,
      fun ⟨ha, hs, hu⟩ => ⟨0, ha, (hmem u M.start).mpr ⟨hs, hu⟩⟩⟩
  rw [hacc w, hacc x]
  exact ⟨fun ⟨ha, hs, h⟩ => ⟨ha, hs, fun a ha' => h a ((hsame a).mpr ha')⟩,
    fun ⟨ha, hs, h⟩ => ⟨ha, hs, fun a ha' => h a ((hsame a).mp ha')⟩⟩

private lemma fin2_rel_pow4_subset :
    ∀ a b c d : Bool,
      let f : Fin 2 → Fin 2 → Bool := fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
      (∀ u v w : Fin 2, f u v = true → f v w = true → False) ∨
      ((∀ u v : Fin 2, f u v = true → ∃ x y : Fin 2, f u x = true ∧ f x y = true ∧ f y v = true) ∧
       (∀ u v : Fin 2, (∃ x y z : Fin 2, f u x = true ∧ f x y = true ∧ f y z = true ∧ f z v = true) →
         ∃ x : Fin 2, f u x = true ∧ f x v = true)) := by decide

private lemma nfa_fin0_not_accepts {α : Type*} {m : ℕ} (hm : m = 0) (M : NFA α (Fin m)) (w : List α) :
    w ∉ M.accepts := fun h => by subst hm; obtain ⟨s, _⟩ := NFA.mem_accepts.mp h; exact Fin.elim0 s

private lemma nfa_fin1_accepts_iff_eq {α : Type*} {m : ℕ} (hm : m = 1) (M : NFA α (Fin m))
    (w x : List α) (hsame : ∀ a, a ∈ w ↔ a ∈ x) : w ∈ M.accepts ↔ x ∈ M.accepts := by
  subst hm; exact nfa_fin1_accepts_iff_of_same_supp M w x hsame

private lemma nfa_fin2_010000_imp_000100 {m : ℕ} (hm : m ≤ 2) (M : NFA Bool (Fin m))
    (hx : [false, true, false, false, false, false] ∈ M.accepts) :
    [false, false, false, true, false, false] ∈ M.accepts := by
  classical
  rcases Nat.lt_or_eq_of_le hm with hlt | rfl
  · by_cases hm0 : m = 0
    · exact absurd hx (nfa_fin0_not_accepts hm0 M _)
    · exact (nfa_fin1_accepts_iff_eq (by omega) M _ _ (fun a => by cases a <;> decide)).mp hx
  · obtain ⟨s₀, hs₀, s₆, hs₆, ⟨p⟩⟩ := NFA.accepts_iff_exists_path.mp hx
    cases p with | cons s₁ _ _ _ _ h01 p1 => cases p1 with | cons s₂ _ _ _ _ h12 p2 =>
    cases p2 with | cons s₃ _ _ _ _ h23 p3 => cases p3 with | cons s₄ _ _ _ _ h34 p4 =>
    cases p4 with | cons s₅ _ _ _ _ h45 p5 => cases p5 with | cons _ _ _ _ _ h56 p6 =>
    cases p6
    let a := decide ((0 : Fin 2) ∈ M.step 0 false); let b := decide ((1 : Fin 2) ∈ M.step 0 false)
    let c := decide ((0 : Fin 2) ∈ M.step 1 false); let d := decide ((1 : Fin 2) ∈ M.step 1 false)
    let f : Fin 2 → Fin 2 → Bool := fun i j => if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)
    have hf : ∀ u v : Fin 2, f u v = true ↔ v ∈ M.step u false := fun u v => by
      fin_cases u <;> fin_cases v <;> simp [f, a, b, c, d]
    rcases fin2_rel_pow4_subset a b c d with hnil | ⟨h13, h42⟩
    · exact False.elim (hnil s₃ s₄ s₅ ((hf s₃ s₄).mpr h34) ((hf s₄ s₅).mpr h45))
    · obtain ⟨x₁, x₂, hx0, hx1, hx2⟩ := h13 s₀ s₁ ((hf s₀ s₁).mpr h01)
      obtain ⟨y₁, hy2, hy6⟩ := h42 s₂ s₆
        ⟨s₃, s₄, s₅, (hf s₂ s₃).mpr h23, (hf s₃ s₄).mpr h34, (hf s₄ s₅).mpr h45, (hf s₅ s₆).mpr h56⟩
      exact NFA.accepts_iff_exists_path.mpr ⟨s₀, hs₀, s₆, hs₆, ⟨NFA.Path.cons x₁ s₀ s₆ false _ ((hf s₀ x₁).mp hx0)
        (NFA.Path.cons x₂ x₁ s₆ false _ ((hf x₁ x₂).mp hx1)
          (NFA.Path.cons s₁ x₂ s₆ false _ ((hf x₂ s₁).mp hx2) (NFA.Path.cons s₂ s₁ s₆ true _ h12
            (NFA.Path.cons y₁ s₂ s₆ false _ ((hf s₂ y₁).mp hy2)
              (NFA.Path.cons s₆ y₁ s₆ false _ ((hf y₁ s₆).mp hy6) (NFA.Path.nil s₆))))))⟩⟩

/-- **DESW '11 Asymmetric NFA Separation Witness:** `nsep(000100, 010000) = 2` while
`3 ≤ nsep(010000, 000100)`. -/
theorem desw11_nsep_asymmetry :
    let w : List Bool := [false, false, false, true, false, false]
    let x : List Bool := [false, true, false, false, false, false]
    (∃ hne : w ≠ x, nsepNat w x hne = 2) ∧ (∃ hne' : x ≠ w, 3 ≤ nsepNat x w hne') := by
  intro w x
  have hw_ne : w ≠ x := by decide
  have hx_ne : x ≠ w := by decide
  have h2_ub : nsepNat w x hw_ne ≤ 2 := by
    let M2 : NFA Bool (Fin 2) := {
      step s b := if b then (if s = 0 then {0} else ∅) else (if s = 0 then {1} else Set.univ)
      start := {0}, accept := {0}
    }
    refine nsepNat_le_of_fin hw_ne M2 ⟨NFA.accepts_iff_exists_path.mpr ⟨0, rfl, 0, rfl,
      ⟨NFA.Path.cons 1 0 0 false _ (by simp [M2]) (NFA.Path.cons 1 1 0 false _ (by simp [M2])
        (NFA.Path.cons 0 1 0 false _ (by simp [M2]) (NFA.Path.cons 0 0 0 true _ (by simp [M2])
          (NFA.Path.cons 1 0 0 false _ (by simp [M2])
            (NFA.Path.cons 0 1 0 false _ (by simp [M2]) (NFA.Path.nil 0))))))⟩⟩, ?_⟩
    intro hx; obtain ⟨s, _, hsu⟩ := NFA.mem_accepts.mp hx
    change s ∈ M2.evalFrom {0} (false :: true :: [false, false, false, false]) at hsu
    rw [NFA.evalFrom_cons, show M2.stepSet {0} false = {1} from by ext q; simp [M2],
      NFA.evalFrom_cons, show M2.stepSet {1} true = ∅ from by ext q; simp [M2]] at hsu
    obtain ⟨q, hq, _⟩ := NFA.mem_evalFrom_iff_exists.mp hsu; exact hq
  have h2_lb : 2 ≤ nsepNat w x hw_ne := by
    by_contra hlt
    obtain ⟨M, hw_a, hx_r⟩ := nsepNat_spec w x hw_ne
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : nsepNat w x hw_ne ≤ 1) with h0 | h1
    · exact nfa_fin0_not_accepts h0 M w hw_a
    · exact hx_r ((nfa_fin1_accepts_iff_eq h1 M w x (fun a => by cases a <;> decide)).mp hw_a)
  have h3_lb : 3 ≤ nsepNat x w hx_ne := by
    by_contra hlt
    obtain ⟨M, hx_a, hw_r⟩ := nsepNat_spec x w hx_ne
    exact hw_r (nfa_fin2_010000_imp_000100 (by omega) M hx_a)
  exact ⟨⟨hw_ne, le_antisymm h2_ub h2_lb⟩, ⟨hx_ne, h3_lb⟩⟩

/-- `2m`-state Frobenius coin-problem NFA (`m ≥ 3`) combining an `m`-cycle and an `(m - 1)`-cycle
on `false` at hub `0`, followed by a `true*` sink at `2m - 1`. Recognizes `{0^a 1^b | ∃ c d, a = c*m + d*(m-1)}`. -/
def frobeniusNFA (m : ℕ) (hm : 3 ≤ m) : NFA Bool (Fin (2 * m)) where
  step s b :=
    if b then if s.val = 0 ∨ s.val = 2 * m - 1 then {⟨2 * m - 1, by omega⟩} else ∅
    else if s.val = 0 then {⟨1, by omega⟩, ⟨m, by omega⟩}
      else if h1 : s.val < m - 1 then {⟨s.val + 1, by omega⟩}
      else if s.val = m - 1 then {⟨0, by omega⟩}
      else if h2 : s.val < 2 * m - 3 then {⟨s.val + 1, by omega⟩}
      else if s.val = 2 * m - 3 then {⟨0, by omega⟩}
      else ∅
  start := {⟨0, by omega⟩}
  accept := {⟨0, by omega⟩, ⟨2 * m - 1, by omega⟩}

private def frobWt (m : ℕ) (s : Fin (2 * m)) : ℕ :=
  if s.val < m then s.val else if s.val ≤ 2 * m - 3 then s.val - (m - 1) else 0

private lemma frobeniusNFA_false_cycles {m : ℕ} (hm : 3 ≤ m) :
    ⟨0, by omega⟩ ∈ (frobeniusNFA m hm).evalFrom {⟨0, by omega⟩} (List.replicate m false) ∧
    ⟨0, by omega⟩ ∈ (frobeniusNFA m hm).evalFrom {⟨0, by omega⟩} (List.replicate (m - 1) false) := by
  have h1 : ∀ k (hk : k < m), ⟨k, by omega⟩ ∈ (frobeniusNFA m hm).evalFrom {⟨0, by omega⟩}
      (List.replicate k false) := fun k => by
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; rw [List.replicate_succ', NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
      refine ⟨⟨k, by omega⟩, ih (by omega), ?_⟩
      by_cases hk0 : k = 0 <;> simp [frobeniusNFA, hk0, show k < m - 1 by omega]
  have h2 : ∀ k (hk : 1 ≤ k) (hk' : k ≤ m - 2),
      ⟨m - 1 + k, by omega⟩ ∈ (frobeniusNFA m hm).evalFrom {⟨0, by omega⟩} (List.replicate k false) := fun k => by
    induction k with
    | zero => intro h _; omega
    | succ k ih =>
      intro _ hk'; rw [List.replicate_succ', NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨⟨0, by omega⟩, by simp, by simp [frobeniusNFA]; right; omega⟩
      · refine ⟨⟨m - 1 + k, by omega⟩, ih (by omega) (by omega), ?_⟩
        have hlt : m - 1 + k < 2 * m - 3 := by omega
        simp [frobeniusNFA, show ¬ m - 1 + k < m - 1 by omega, hlt, hk0]
        rfl
  refine ⟨?_, ?_⟩
  · rw [show List.replicate m false = List.replicate (m - 1) false ++ [false] by
        rw [← List.replicate_succ', show m - 1 + 1 = m by omega],
      NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    exact ⟨⟨m - 1, by omega⟩, h1 (m - 1) (by omega), by simp [frobeniusNFA, show m - 1 ≠ 0 by omega]⟩
  · rw [show List.replicate (m - 1) false = List.replicate (m - 2) false ++ [false] by
        rw [← List.replicate_succ', show m - 2 + 1 = m - 1 by omega],
      NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
    refine ⟨⟨2 * m - 3, by omega⟩, ?_,
      by simp [frobeniusNFA, show ¬ 2 * m - 3 < m - 1 by omega, show 2 * m - 3 ≠ 0 by omega]⟩
    have := h2 (m - 2) (by omega) le_rfl
    rwa [show (⟨m - 1 + (m - 2), by omega⟩ : Fin (2 * m)) = ⟨2 * m - 3, by omega⟩ by ext; dsimp; omega] at this

private lemma frobeniusNFA_accepts_iff {m : ℕ} (hm : 3 ≤ m) (a b : ℕ) :
    (List.replicate a false ++ List.replicate b true) ∈ (frobeniusNFA m hm).accepts ↔
      ∃ c d : ℕ, c * m + d * (m - 1) = a := by
  constructor
  · intro hacc
    rw [NFA.mem_accepts, show (frobeniusNFA m hm).start = {⟨0, by omega⟩} from rfl, NFA.evalFrom_append] at hacc
    obtain ⟨s₁, hs₁, hs₁_eval⟩ := hacc; obtain ⟨s₀, hs₀, hs₀_true⟩ := NFA.mem_evalFrom_iff_exists.mp hs₁_eval
    have hinv : ∀ k (q : Fin (2 * m)), q ∈ (frobeniusNFA m hm).evalFrom {⟨0, by omega⟩} (List.replicate k false) →
        q.val < 2 * m - 2 ∧ ∃ c d : ℕ, c * m + d * (m - 1) + frobWt m q = k := fun k => by
      induction k with
      | zero =>
        intro q hq; simp only [List.replicate_zero, NFA.evalFrom_nil, Set.mem_singleton_iff] at hq
        subst hq; have hm0 : 0 < m := by omega
        exact ⟨by dsimp only; omega, 0, 0, by simp [frobWt, hm0]⟩
      | succ k ih =>
        intro q hq; rw [List.replicate_succ', NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet] at hq
        obtain ⟨q', hq', hstep⟩ := hq; obtain ⟨hq'_lt, c, d, hcd⟩ := ih q' hq'
        dsimp [frobeniusNFA] at hstep
        split_ifs at hstep with h0 h1 h2 h3 h4
        · rcases hstep with rfl | rfl
          · exact ⟨by dsimp only; omega, c, d, by simp [frobWt, h0, show 1 < m by omega] at hcd ⊢; omega⟩
          · exact ⟨by dsimp only; omega, c, d, by simp [frobWt, h0, show m ≤ 2 * m - 3 by omega] at hcd ⊢; omega⟩
        · obtain rfl := hstep
          exact ⟨by dsimp only; omega, c, d, by
            simp [frobWt, show q'.val + 1 < m by omega, show q'.val < m by omega] at hcd ⊢; omega⟩
        · obtain rfl := hstep; refine ⟨by dsimp only; omega, c + 1, d, ?_⟩
          simp [frobWt, show 0 < m by omega, show q'.val < m by omega] at hcd ⊢
          rw [Nat.succ_mul]; omega
        · obtain rfl := hstep; refine ⟨by dsimp only; omega, c, d, ?_⟩
          simp [frobWt, show ¬ q'.val < m by omega, show ¬ q'.val + 1 < m by omega,
            show q'.val ≤ 2 * m - 3 by omega, show q'.val + 1 ≤ 2 * m - 3 by omega] at hcd ⊢; omega
        · obtain rfl := hstep; refine ⟨by dsimp only; omega, c, d + 1, ?_⟩
          simp [frobWt, show 0 < m by omega, show ¬ q'.val < m by omega,
            show q'.val ≤ 2 * m - 3 by omega] at hcd ⊢; rw [Nat.succ_mul]; omega
        · exact False.elim hstep
    obtain ⟨hs₀_lt, c, d, hcd⟩ := hinv a s₀ hs₀
    have hs₀_zero : s₀.val = 0 := by
      cases b with
      | zero =>
        simp only [List.replicate_zero, NFA.evalFrom_nil, Set.mem_singleton_iff] at hs₀_true; subst hs₀_true
        simp only [frobeniusNFA, Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff] at hs₁
        rcases hs₁ with h | h <;> omega
      | succ b' =>
        rw [List.replicate_succ, NFA.evalFrom_cons, NFA.stepSet_singleton] at hs₀_true
        have hstep_ne : (frobeniusNFA m hm).step s₀ true ≠ ∅ := fun hemp => by
          rw [hemp] at hs₀_true; clear * - hs₀_true
          induction b' generalizing s₁ with
          | zero => exact hs₀_true
          | succ _ ih => rw [List.replicate_succ, NFA.evalFrom_cons, NFA.stepSet_empty] at hs₀_true; exact ih _ hs₀_true
        dsimp [frobeniusNFA] at hstep_ne
        split_ifs at hstep_ne with h0
        · rcases h0 with hz | hl <;> omega
        · exact absurd rfl hstep_ne
    have hwt0 : frobWt m s₀ = 0 := by dsimp [frobWt]; simp [hs₀_zero, show 0 < m by omega]
    rw [hwt0] at hcd; exact ⟨c, d, by omega⟩
  · rintro ⟨c, d, rfl⟩
    let M := frobeniusNFA m hm
    have hpow : ∀ k d₀, ⟨0, by omega⟩ ∈ M.evalFrom {⟨0, by omega⟩} (List.replicate d₀ false) →
        ⟨0, by omega⟩ ∈ M.evalFrom {⟨0, by omega⟩} (List.replicate (k * d₀) false) := fun k d₀ h => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show (k + 1) * d₀ = k * d₀ + d₀ from Nat.succ_mul k d₀, List.replicate_add,
          NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
        exact ⟨⟨0, by omega⟩, ih, h⟩
    have h0_ab : ⟨0, by omega⟩ ∈ M.evalFrom {⟨0, by omega⟩} (List.replicate (c * m + d * (m - 1)) false) := by
      rw [List.replicate_add, NFA.evalFrom_append, NFA.mem_evalFrom_iff_exists]
      exact ⟨⟨0, by omega⟩, hpow c m (frobeniusNFA_false_cycles hm).1,
        hpow d (m - 1) (frobeniusNFA_false_cycles hm).2⟩
    rw [NFA.mem_accepts, show M.start = {⟨0, by omega⟩} from rfl, NFA.evalFrom_append]
    cases b with
    | zero => exact ⟨⟨0, by omega⟩, by simp [frobeniusNFA], by simpa using h0_ab⟩
    | succ b' =>
      have htrue : ∀ r : ℕ,
          ⟨2 * m - 1, by omega⟩ ∈ M.evalFrom {⟨0, by omega⟩} (List.replicate (r + 1) true) := fun r => by
        induction r with
        | zero => simp [M, frobeniusNFA]
        | succ r ih =>
          rw [List.replicate_succ', NFA.evalFrom_append, NFA.evalFrom_singleton, NFA.mem_stepSet]
          exact ⟨⟨2 * m - 1, by omega⟩, ih, by simp [M, frobeniusNFA]⟩
      exact ⟨⟨2 * m - 1, by omega⟩, by simp [frobeniusNFA],
        NFA.mem_evalFrom_iff_exists.mpr ⟨⟨0, by omega⟩, h0_ab, htrue b'⟩⟩

private lemma frobenius_coin_rep {m a : ℕ} (hm : 3 ≤ m) (ha : m ^ 2 - 3 * m + 2 ≤ a) :
    ∃ c d : ℕ, c * m + d * (m - 1) = a := by
  have h3m : 3 * m ≤ m ^ 2 := by nlinarith
  have hmul : (m - 1) * (m - 2) = m ^ 2 - 3 * m + 2 := by
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega, h3m]; ring
  let q := a / (m - 1); let r := a % (m - 1)
  have hmod : r ≤ m - 2 := by have := Nat.mod_lt a (by omega : 0 < m - 1); omega
  have hqr_eq : q * (m - 1) + r = a := by rw [mul_comm]; exact Nat.div_add_mod a (m - 1)
  have hdiv : m - 2 ≤ q := by
    by_contra hlt
    have h1 : q * (m - 1) ≤ (m - 3) * (m - 1) := Nat.mul_le_mul_right _ (by omega : q ≤ m - 3)
    have h2 : (m - 3) * (m - 1) + (m - 2) + 1 = m ^ 2 - 3 * m + 2 := by
      zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega, h3m]; ring
    omega
  refine ⟨r, q - r, ?_⟩
  have hle : r ≤ q := by omega
  zify [show 1 ≤ m by omega, hle] at hqr_eq ⊢; linear_combination hqr_eq

private lemma frobenius_coin_nonrep {m c d : ℕ} (hm : 3 ≤ m) :
    c * m + d * (m - 1) ≠ m ^ 2 - 3 * m + 1 := by
  intro hcd
  have h3m : 3 * m ≤ m ^ 2 := by nlinarith
  have hcd_ge : m - 2 ≤ c + d := by
    by_contra hlt
    have h1 : c + d ≤ m - 3 := by omega
    have h2 : c * m + d * (m - 1) ≤ (c + d) * m := by
      nlinarith [show d * (m - 1) ≤ d * m from Nat.mul_le_mul_left d (Nat.sub_le m 1)]
    have h3 : (c + d) * m ≤ (m - 3) * m := Nat.mul_le_mul_right m h1
    have h4 : (m - 3) * m = m ^ 2 - 3 * m := by zify [show 3 ≤ m by omega, h3m]; ring
    omega
  have hd_dvd : m ∣ d + 1 := by
    refine ⟨c + d - (m - 3), ?_⟩
    zify [show 1 ≤ m by omega, show 2 ≤ m by omega, show 3 ≤ m by omega, h3m,
      show m - 3 ≤ c + d by omega] at hcd ⊢
    linear_combination -hcd
  have hd_ge : m - 1 ≤ d := by have := Nat.le_of_dvd (Nat.succ_pos d) hd_dvd; omega
  have hlb : (m - 1) * (m - 1) ≤ d * (m - 1) := Nat.mul_le_mul_right _ hd_ge
  have hlt : m ^ 2 - 3 * m + 1 < (m - 1) * (m - 1) := by
    zify [show 1 ≤ m by omega, show 3 ≤ m by omega, h3m]; nlinarith
  omega

/-- **DESW '11 Theorem 3 (Unbounded `sep / nsep = Ω(√(log |w|))` Gap via Frobenius Coin NFA):**
For every `m ≥ 4` with `t = m² - 3m + 2` and `L = lcm(1..t)`, `w = 0^{t-1+L} 1^{t-1}` and
`x = 0^{t-1} 1^{t-1+L}` satisfy `nsepNat w x ≤ 2 * m` while `sepNat w x ≥ t + 1`, giving
`(1 / 24) * √(log |w|) ≤ sepNat w x / nsepNat w x`. -/
theorem desw11_thm3_frobenius_nfa_gap {m : ℕ} (hm : 4 ≤ m) :
    let t := m ^ 2 - 3 * m + 2; let L := Nat.lcmUpto t
    let w : List Bool := List.replicate (t - 1 + L) false ++ List.replicate (t - 1) true
    let x : List Bool := List.replicate (t - 1) false ++ List.replicate (t - 1 + L) true
    ∃ hne : w ≠ x, nsepNat w x hne ≤ 2 * m ∧ t + 1 ≤ sepNat w x hne ∧
      (1 / 24 : ℝ) * Real.sqrt (Real.log (w.length : ℝ)) ≤ (sepNat w x hne : ℝ) / (nsepNat w x hne : ℝ) := by
  intro t L w x
  have h3m : 3 * m + 4 ≤ m ^ 2 := by nlinarith
  have ht2 : 2 ≤ t := by dsimp [t]; omega
  obtain ⟨hlen_xw, hne_xw, hsep_xw, _⟩ := desw11_thm1_equal_length_lower_bound ht2
  have hne : w ≠ x := hne_xw.symm
  have hsep_ge : t + 1 ≤ sepNat w x hne := by rw [sepNat_symm w x hne]; exact hsep_xw
  have hm3 : 3 ≤ m := by omega
  have hL_pos : 0 < L := Nat.lcmUpto_pos t
  have hw_acc : w ∈ (frobeniusNFA m hm3).accepts :=
    (frobeniusNFA_accepts_iff hm3 _ _).mpr (frobenius_coin_rep hm3 (by dsimp [t]; omega))
  have hx_rej : x ∉ (frobeniusNFA m hm3).accepts := by
    rw [frobeniusNFA_accepts_iff hm3]; rintro ⟨c, d, hcd⟩
    exact frobenius_coin_nonrep hm3 (hcd.trans (by dsimp [t]))
  have hnsep_le : nsepNat w x hne ≤ 2 * m := by
    simpa [Fintype.card_fin] using nsepNat_le_of_fin hne (frobeniusNFA m hm3) ⟨hw_acc, hx_rej⟩
  have hnsep_pos : 0 < nsepNat w x hne := by
    by_contra hz; obtain ⟨M, hwa, _⟩ := nsepNat_spec w x hne; exact nfa_fin0_not_accepts (by omega) M w hwa
  refine ⟨hne, hnsep_le, hsep_ge, ?_⟩
  have hm_r : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht_ge_m2 : (m : ℝ) ^ 2 / 4 ≤ (t : ℝ) + 1 := by
    have h4 : m ^ 2 ≤ 4 * (t + 1) := by dsimp [t]; zify [show 3 * m ≤ m ^ 2 by omega]; nlinarith
    have h4r : (m : ℝ) ^ 2 ≤ 4 * ((t : ℝ) + 1) := by exact_mod_cast h4
    linarith
  have ht_le_m2 : (t : ℝ) + 1 ≤ (m : ℝ) ^ 2 := by
    exact_mod_cast (by dsimp [t]; zify [show 3 * m ≤ m ^ 2 by omega]; nlinarith : t + 1 ≤ m ^ 2)
  have hsqrt_t_le_m : Real.sqrt ((t : ℝ) + 1) ≤ (m : ℝ) :=
    (Real.sqrt_le_sqrt ht_le_m2).trans_eq (Real.sqrt_sq (by linarith))
  have hlog_le_7t : Real.log (w.length : ℝ) ≤ 7 * ((t : ℝ) + 1) := by
    have hlog7 : Real.log ((2 * (t - 1) + L : ℕ) : ℝ) ≤ 7 * (t : ℝ) := lcmUpto_log_le_seven_t ht2
    have hwl : w.length = 2 * (t - 1) + L := by simp [w]; omega
    rw [hwl]; linarith
  have hsqrt_log_le : Real.sqrt (Real.log (w.length : ℝ)) ≤ Real.sqrt 7 * (m : ℝ) := by
    have h2 := Real.sqrt_le_sqrt hlog_le_7t; rw [Real.sqrt_mul (by norm_num)] at h2
    exact h2.trans (mul_le_mul_of_nonneg_left hsqrt_t_le_m (Real.sqrt_nonneg 7))
  have hnsep_r_pos : (0 : ℝ) < (nsepNat w x hne : ℝ) := by exact_mod_cast hnsep_pos
  have hnsep_r_le : (nsepNat w x hne : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hnsep_le
  have hsep_r : (t : ℝ) + 1 ≤ (sepNat w x hne : ℝ) := by exact_mod_cast hsep_ge
  have hsqrt7_lt3 : Real.sqrt 7 ≤ (3 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  rw [le_div_iff₀ hnsep_r_pos]
  calc (1 / 24 : ℝ) * Real.sqrt (Real.log (w.length : ℝ)) * (nsepNat w x hne : ℝ)
      ≤ (1 / 24 : ℝ) * (Real.sqrt 7 * (m : ℝ)) * (2 * (m : ℝ)) := by gcongr
    _ ≤ (1 / 24 : ℝ) * (3 * (m : ℝ)) * (2 * (m : ℝ)) := by gcongr
    _ = (m : ℝ) ^ 2 / 4 := by ring
    _ ≤ (t : ℝ) + 1 := ht_ge_m2
    _ ≤ (sepNat w x hne : ℝ) := hsep_r

/-- Tape symbol alphabet with left (`⊢`) and right (`⊣`) endmarkers for `2DPDA` simulation. -/
inductive TwoWayTapeSym (α : Type*) | leftEnd | sym (a : α) | rightEnd deriving DecidableEq

/-- Head movement direction for a two-way automaton. -/
inductive TwoWayDir | left | stay | right deriving DecidableEq

/-- Two-way deterministic pushdown automaton (`2DPDA`) with input endmarkers and finite stack
replacement per transition. -/
structure TwoWayDPDA (α Q Γ : Type*) where
  step : Q → TwoWayTapeSym α → Γ → Q × TwoWayDir × List Γ
  start : Q
  accept : Q
  reject : Q
  initStack : Γ
  acc_ne_rej : accept ≠ reject

/-- Read the `TwoWayTapeSym` at `0`-based tape coordinate `pos` (`0 = ⊢`, `1..w.length = w`,
`> w.length = ⊣`). -/
def readTwoWayTape {α : Type*} (w : List α) (pos : ℕ) : TwoWayTapeSym α :=
  if pos = 0 then TwoWayTapeSym.leftEnd
  else if h : pos - 1 < w.length then TwoWayTapeSym.sym (w[pos - 1]'h) else TwoWayTapeSym.rightEnd

/-- Single deterministic step of a `TwoWayDPDA` on word `w`, holding configuration `(state, pos, stack)`. -/
def twoWayStep {α Q Γ : Type*} (M : TwoWayDPDA α Q Γ) (w : List α) (cfg : Q × ℕ × List Γ) :
    Q × ℕ × List Γ :=
  match cfg.2.2 with
  | [] => cfg
  | top :: rest =>
    let (q', dir, push) := M.step cfg.1 (readTwoWayTape w cfg.2.1) top
    (q', match dir with | .left => cfg.2.1 - 1 | .stay => cfg.2.1 | .right => cfg.2.1 + 1, push ++ rest)

/-- Run a `TwoWayDPDA` for `t` steps from `(M.start, 1, [M.initStack])`. -/
def twoWayEval {α Q Γ : Type*} (M : TwoWayDPDA α Q Γ) (w : List α) (t : ℕ) : Q × ℕ × List Γ :=
  (twoWayStep M w)^[t] (M.start, 1, [M.initStack])

private def bitsOfPosAux (k : ℕ) : List Bool :=
  if _hk : k ≤ 1 then [] else bitsOfPosAux (k / 2) ++ [decide (k % 2 = 1)]
  termination_by k
  decreasing_by omega

private lemma bitsOfPosAux_foldl {k : ℕ} (hk : 1 ≤ k) :
    (bitsOfPosAux k).foldl (fun acc b => 2 * acc + if b then 1 else 0) 1 = k := by
  induction k using Nat.strong_induction_on with | h k ih =>
    unfold bitsOfPosAux; split_ifs with h1
    · simp; omega
    · rw [List.foldl_append, ih (k / 2) (by omega) (by omega)]; simp only [List.foldl_cons, List.foldl_nil]
      rcases Nat.mod_two_eq_zero_or_one k with hm | hm <;> simp [hm] <;> omega

private lemma bitsOfPosAux_length {k : ℕ} : (bitsOfPosAux k).length ≤ Nat.log2 k := by
  induction k using Nat.strong_induction_on with | h k ih =>
    unfold bitsOfPosAux; split_ifs with h1
    · simp
    · simp only [List.length_append, List.length_singleton]
      have hlog : Nat.log2 k = Nat.log2 (k / 2) + 1 := by rw [Nat.log2_def]; simp [show 2 ≤ k by omega]
      have := ih (k / 2) (by omega); omega

private lemma log2_le_of_le {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  induction b using Nat.strong_induction_on generalizing a with | h b ih =>
    by_cases ha : a ≤ 1
    · rw [Nat.log2_def]; split_ifs <;> [omega; exact Nat.zero_le _]
    · have h1 : Nat.log2 a = Nat.log2 (a / 2) + 1 := by rw [Nat.log2_def]; simp [show 2 ≤ a by omega]
      have h2 : Nat.log2 b = Nat.log2 (b / 2) + 1 := by rw [Nat.log2_def]; simp [show 2 ≤ b by omega]
      rw [h1, h2]; exact Nat.succ_le_succ (ih (b / 2) (by omega) (Nat.div_le_div_right hab))

private def twoWayPosDPDA {α : Type*} [DecidableEq α] (bits : List Bool) (target : α) :
    TwoWayDPDA α (Fin (bits.length + 1) × Fin 2 ⊕ Fin 2) Bool where
  step q sym top := match q with
    | Sum.inr a => (Sum.inr a, TwoWayDir.stay, [top])
    | Sum.inl (k, s) =>
      if _hk : k.val = bits.length then match sym with
        | TwoWayTapeSym.sym c => (if c = target then Sum.inr 0 else Sum.inr 1, TwoWayDir.stay, [top])
        | _ => (Sum.inr 1, TwoWayDir.stay, [top])
      else if s.val = 0 then match sym with
        | TwoWayTapeSym.leftEnd => (Sum.inl (k, 1), TwoWayDir.stay, [top])
        | _ => (Sum.inl (k, 0), TwoWayDir.left, [true, true, top])
      else if top then (Sum.inl (k, 1), TwoWayDir.right, [])
      else (Sum.inl (⟨k.val + 1, by have := k.isLt; omega⟩, 0),
        if bits[k.val]'(by have := k.isLt; omega) then TwoWayDir.right else TwoWayDir.stay, [false])
  start := Sum.inl (⟨0, Nat.zero_lt_succ _⟩, 0)
  accept := Sum.inr 0
  reject := Sum.inr 1
  initStack := false
  acc_ne_rej := by intro h; cases h

private lemma twoWayPosDPDA_phase {α : Type*} [DecidableEq α] (bits : List Bool) (target : α)
    (w : List α) {k : ℕ} (hk : k < bits.length) {acc : ℕ} (hacc_pos : 1 ≤ acc) (hacc_le : acc ≤ w.length) :
    ∃ t : ℕ, (twoWayStep (twoWayPosDPDA bits target) w)^[t] (Sum.inl (⟨k, by omega⟩, 0), acc, [false]) =
      (Sum.inl (⟨k + 1, by omega⟩, 0), 2 * acc + (if bits[k] then 1 else 0), [false]) := by
  have hleft : ∀ j (hj : j ≤ acc) (c : ℕ), (twoWayStep (twoWayPosDPDA bits target) w)^[j]
        (Sum.inl (⟨k, by omega⟩, 0), j, List.replicate c true ++ [false]) =
      (Sum.inl (⟨k, by omega⟩, 0), 0, List.replicate (2 * j + c) true ++ [false]) := fun j => by
    induction j with | zero => intro _ c; simp | succ j ih =>
      intro hj c; rw [Function.iterate_succ_apply]
      have hread : readTwoWayTape w (j + 1) = TwoWayTapeSym.sym (w[j]'(by omega)) := by
        simp [readTwoWayTape, show j < w.length by omega]
      have hstep : twoWayStep (twoWayPosDPDA bits target) w
          (Sum.inl (⟨k, by omega⟩, 0), j + 1, List.replicate c true ++ [false]) =
          (Sum.inl (⟨k, by omega⟩, 0), j, List.replicate (c + 2) true ++ [false]) := by
        cases c with
        | zero => simp [twoWayStep, twoWayPosDPDA, hread, show k ≠ bits.length by omega]
        | succ c =>
          simp only [List.replicate_succ, List.cons_append, twoWayStep, twoWayPosDPDA, hread,
            show k ≠ bits.length by omega, ↓reduceDIte]; rfl
      rw [hstep, ih (by omega) (c + 2), show 2 * j + (c + 2) = 2 * (j + 1) + c by omega]
  have hmid : twoWayStep (twoWayPosDPDA bits target) w
      (Sum.inl (⟨k, by omega⟩, 0), 0, List.replicate (2 * acc) true ++ [false]) =
      (Sum.inl (⟨k, by omega⟩, 1), 0, List.replicate (2 * acc) true ++ [false]) := by
    have hread : readTwoWayTape w 0 = TwoWayTapeSym.leftEnd := by simp [readTwoWayTape]
    obtain ⟨m, hm2⟩ : ∃ m, 2 * acc = m + 1 := ⟨2 * acc - 1, by omega⟩
    simp only [hm2, List.replicate_succ, List.cons_append, twoWayStep, twoWayPosDPDA, hread,
      show k ≠ bits.length by omega, ↓reduceDIte]; rfl
  have hright : ∀ r (pos : ℕ), (twoWayStep (twoWayPosDPDA bits target) w)^[r]
        (Sum.inl (⟨k, by omega⟩, 1), pos, List.replicate r true ++ [false]) =
      (Sum.inl (⟨k, by omega⟩, 1), pos + r, [false]) := fun r => by
    induction r with | zero => intro pos; simp | succ r ih =>
      intro pos; rw [Function.iterate_succ_apply]
      have hstep : twoWayStep (twoWayPosDPDA bits target) w
          (Sum.inl (⟨k, by omega⟩, 1), pos, List.replicate (r + 1) true ++ [false]) =
          (Sum.inl (⟨k, by omega⟩, 1), pos + 1, List.replicate r true ++ [false]) := by
        simp [List.replicate_succ, twoWayStep, twoWayPosDPDA, show k ≠ bits.length by omega]
      rw [hstep, ih (pos + 1), show pos + 1 + r = pos + (r + 1) by omega]
  have hlast : twoWayStep (twoWayPosDPDA bits target) w (Sum.inl (⟨k, by omega⟩, 1), 2 * acc, [false]) =
      (Sum.inl (⟨k + 1, by omega⟩, 0), 2 * acc + (if bits[k] then 1 else 0), [false]) := by
    cases hb : bits[k] <;> simp [twoWayStep, twoWayPosDPDA, show k ≠ bits.length by omega, hb]
  refine ⟨acc + 1 + 2 * acc + 1, ?_⟩
  rw [show acc + 1 + 2 * acc + 1 = 1 + (2 * acc + (1 + acc)) by omega]
  simp only [Function.iterate_add_apply, Function.iterate_one]
  have hl := hleft acc le_rfl 0; simp only [List.replicate_zero, List.nil_append, add_zero] at hl
  have hr := hright (2 * acc) 0; rw [zero_add] at hr
  rw [hl, hmid, hr, hlast]

/-- **DESW '11 Proposition 10 (`O(log n)`-State `2DPDA` Separation):**
For any distinct length-`n` words (`n ≥ 2`), there exists a `2DPDA` over `Q` with
`Fintype.card Q ≤ 2 * Nat.log2 n + 4 ≤ 4 * Real.log n + 4` halting in `accept` on `w`
and halting in `reject` on `x`. -/
theorem desw11_prop10_2dpda_log_sep {α : Type u} [DecidableEq α] {n : ℕ} (hn : 2 ≤ n)
    {w x : List α} (hw : w.length = n) (hx : x.length = n) (hne : w ≠ x) :
    ∃ (Q : Type) (_ : Fintype Q) (Γ : Type) (M : TwoWayDPDA α Q Γ) (t : ℕ),
      Fintype.card Q ≤ 2 * Nat.log2 n + 4 ∧ (Fintype.card Q : ℝ) ≤ 4 * Real.log (n : ℝ) + 4 ∧
      (twoWayEval M w t).1 = M.accept ∧ (twoWayEval M x t).1 = M.reject := by
  have hfirst : ∃ (i₀ : ℕ) (_ : i₀ < n), w.take i₀ = x.take i₀ ∧ w[i₀] ≠ x[i₀] := by
    rcases list_take_eq_or_first_diff w x n hw.symm.le hx.symm.le with heq | hex
    · exfalso; exact hne ((List.take_of_length_le hw.le).symm.trans (heq.trans (List.take_of_length_le hx.le)))
    · exact hex
  obtain ⟨i₀, hi₀, _, hdiff⟩ := hfirst
  let p₁ := i₀ + 1; let bits := bitsOfPosAux p₁; let M := twoWayPosDPDA bits (w[i₀]'(by omega))
  have hfold_ge : ∀ (l : List Bool) (a : ℕ), 1 ≤ a →
      a ≤ l.foldl (fun x b => 2 * x + if b then 1 else 0) a := fun l => by
    induction l with | nil => intro a _; exact le_rfl | cons b l ih' =>
      intro a ha; have hstep : a ≤ 2 * a + if b then 1 else 0 := by cases b <;> simp <;> omega
      exact hstep.trans (ih' _ (by omega))
  have hprefix_run : ∀ u : List α, u.length = n → ∀ m (hm : m ≤ bits.length),
      ∃ t : ℕ, (twoWayStep M u)^[t] (M.start, 1, [M.initStack]) =
        (Sum.inl (⟨m, by omega⟩, 0), (bits.take m).foldl (fun acc b => 2 * acc + if b then 1 else 0) 1, [false]) := by
    intro u hu m
    induction m with | zero => intro _; exact ⟨0, rfl⟩ | succ m ih =>
      intro hm; obtain ⟨t₁, ht₁⟩ := ih (by omega)
      let acc := (bits.take m).foldl (fun a b => 2 * a + if b then 1 else 0) 1
      have hacc_ge : 1 ≤ acc := hfold_ge (bits.take m) 1 le_rfl
      have hacc_le : acc ≤ u.length := by
        have hdrop := hfold_ge (bits.drop m) acc hacc_ge
        change acc ≤ (bits.drop m).foldl (fun x b => 2 * x + if b then 1 else 0)
          ((bits.take m).foldl (fun x b => 2 * x + if b then 1 else 0) 1) at hdrop
        rw [← List.foldl_append, List.take_append_drop, bitsOfPosAux_foldl (by dsimp [p₁]; omega : 1 ≤ p₁)] at hdrop
        rw [hu]; dsimp [p₁] at hdrop; omega
      obtain ⟨t₂, ht₂⟩ := twoWayPosDPDA_phase bits (w[i₀]'(by omega)) u (k := m) (by omega) hacc_ge hacc_le
      refine ⟨t₂ + t₁, ?_⟩
      rw [Function.iterate_add_apply, ht₁, ht₂, List.take_succ_eq_append_getElem (by omega), List.foldl_append]; rfl
  obtain ⟨tw, htw⟩ := hprefix_run w hw bits.length le_rfl
  obtain ⟨tx, htx⟩ := hprefix_run x hx bits.length le_rfl
  have hfold_eq : (bits.take bits.length).foldl (fun acc b => 2 * acc + if b then 1 else 0) 1 = p₁ := by
    rw [List.take_length]; exact bitsOfPosAux_foldl (by dsimp [p₁]; omega : 1 ≤ p₁)
  rw [hfold_eq] at htw htx
  have hstay_acc : ∀ r, (twoWayStep M w)^[r] (M.accept, p₁, [false]) = (M.accept, p₁, [false]) := fun r => by
    induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hstay_rej : ∀ r, (twoWayStep M x)^[r] (M.reject, p₁, [false]) = (M.reject, p₁, [false]) := fun r => by
    induction r with | zero => rfl | succ r ih => rw [Function.iterate_succ_apply', ih]; rfl
  have hfinal_w : twoWayStep M w (Sum.inl (⟨bits.length, Nat.lt_succ_self _⟩, 0), p₁, [false]) =
      (M.accept, p₁, [false]) := by
    have hread : readTwoWayTape w p₁ = TwoWayTapeSym.sym (w[i₀]'(by omega)) := by
      simp [readTwoWayTape, p₁, hw, show i₀ < n by omega]
    simp [twoWayStep, twoWayPosDPDA, M, hread]
  have hfinal_x : twoWayStep M x (Sum.inl (⟨bits.length, Nat.lt_succ_self _⟩, 0), p₁, [false]) =
      (M.reject, p₁, [false]) := by
    have hread : readTwoWayTape x p₁ = TwoWayTapeSym.sym (x[i₀]'(by omega)) := by
      simp [readTwoWayTape, p₁, hx, show i₀ < n by omega]
    simp [twoWayStep, twoWayPosDPDA, M, hread, hdiff.symm]
  have hbits : bits.length ≤ Nat.log2 n :=
    (bitsOfPosAux_length (k := p₁)).trans (log2_le_of_le (by dsimp [p₁]; omega : p₁ ≤ n))
  refine ⟨Fin (bits.length + 1) × Fin 2 ⊕ Fin 2, inferInstance, Bool, M, tw + 1 + tx, ?_, ?_, ?_, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; omega
  · have hpow2 : (2 : ℝ) ^ Nat.log2 n ≤ (n : ℝ) := by exact_mod_cast Nat.log2_self_le (by omega : n ≠ 0)
    have h1 : (Nat.log2 n : ℝ) * Real.log 2 ≤ Real.log (n : ℝ) := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) hpow2
    have h2 : (69 / 100 : ℝ) * (Nat.log2 n : ℝ) ≤ (Nat.log2 n : ℝ) * Real.log 2 := by
      have h69 : (69 / 100 : ℝ) ≤ Real.log 2 := Real.log_two_gt_d9.le.trans' (by norm_num1)
      rw [mul_comm (69 / 100 : ℝ)]; exact mul_le_mul_of_nonneg_left h69 (Nat.cast_nonneg _)
    have hcard_le : (Fintype.card (Fin (bits.length + 1) × Fin 2 ⊕ Fin 2) : ℝ) ≤ 2 * (Nat.log2 n : ℝ) + 4 := by
      simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
      exact_mod_cast (by omega : (bits.length + 1) * 2 + 2 ≤ 2 * Nat.log2 n + 4)
    linarith [h1, h2, hcard_le]
  · rw [twoWayEval, show tw + 1 + tx = tx + (1 + tw) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, htw, Function.iterate_one, hfinal_w, hstay_acc]
  · rw [twoWayEval, show tw + 1 + tx = tw + (1 + tx) by omega, Function.iterate_add_apply,
      Function.iterate_add_apply, htx, Function.iterate_one, hfinal_x, hstay_rej]

private def perm4Tails : Fin 4 → List (Fin 4 × Fin 4 × Fin 4)
  | 0 => [(1,2,3),(1,3,2),(2,1,3),(2,3,1),(3,1,2),(3,2,1)]
  | 1 => [(0,2,3),(0,3,2),(2,0,3),(2,3,0),(3,0,2),(3,2,0)]
  | 2 => [(0,1,3),(0,3,1),(1,0,3),(1,3,0),(3,0,1),(3,1,0)]
  | 3 => [(0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)]

private def applyT4 (a : Fin 4) (t : Fin 4 × Fin 4 × Fin 4) (i : Fin 4) : Fin 4 :=
  if i = 0 then a else if i = 1 then t.1 else if i = 2 then t.2.1 else t.2.2

private lemma tup_mem_perm4Tails : ∀ a b c d : Fin 4,
    a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d → (b, c, d) ∈ perm4Tails a := by
  intro a b c d; revert c d; fin_cases a <;> fin_cases b <;> decide

private lemma perm4_eq_relation (a b : Fin 4) :
    ∀ t₁ ∈ perm4Tails a, ∀ t₂ ∈ perm4Tails b, ∀ i : Fin 4,
      let f := applyT4 a t₁; let g := applyT4 b t₂
      f (f (f (f (f (f (g (g (f (g (g i)))))))))) = g (g (f (g (g (f (f (f (f (f (f i)))))))))) := by
  fin_cases a <;> fin_cases b <;> decide +kernel

/-- **DESW '11 §8 Length-`11` `S_4` Inseparability Witness:**
`w = 00000011011` and `x = 11011000000` are distinct words of length `11` (`< lcm(1..4) = 12`)
inducing the identical permutation (both under group-homomorphism products and under `DFA` state
folds) for every morphism `σ : Bool → Equiv.Perm (Fin 4)`. -/
theorem desw11_s4_len11_witness :
    let w : List Bool := [false, false, false, false, false, false, true, true, false, true, true]
    let x : List Bool := [true, true, false, true, true, false, false, false, false, false, false]
    w ≠ x ∧ w.length = 11 ∧ x.length = 11 ∧
    (∀ σ : Bool → Equiv.Perm (Fin 4), (w.map σ).prod = (x.map σ).prod ∧
      ∀ s : Fin 4, w.foldl (fun q b => σ b q) s = x.foldl (fun q b => σ b q) s) := by
  intro w x; refine ⟨by decide, by decide, by decide, fun σ => ?_⟩
  have hf_mem := tup_mem_perm4Tails (σ false 0) (σ false 1) (σ false 2) (σ false 3)
    ((σ false).injective.ne (by decide)) ((σ false).injective.ne (by decide))
    ((σ false).injective.ne (by decide)) ((σ false).injective.ne (by decide))
    ((σ false).injective.ne (by decide)) ((σ false).injective.ne (by decide))
  have hg_mem := tup_mem_perm4Tails (σ true 0) (σ true 1) (σ true 2) (σ true 3)
    ((σ true).injective.ne (by decide)) ((σ true).injective.ne (by decide))
    ((σ true).injective.ne (by decide)) ((σ true).injective.ne (by decide))
    ((σ true).injective.ne (by decide)) ((σ true).injective.ne (by decide))
  have hfp : ∀ i : Fin 4, applyT4 (σ false 0) (σ false 1, σ false 2, σ false 3) i = σ false i :=
    fun i => by fin_cases i <;> rfl
  have hgp : ∀ i : Fin 4, applyT4 (σ true 0) (σ true 1, σ true 2, σ true 3) i = σ true i :=
    fun i => by fin_cases i <;> rfl
  have hact : ∀ i : Fin 4,
      (σ false) ((σ false) ((σ false) ((σ false) ((σ false) ((σ false)
        ((σ true) ((σ true) ((σ false) ((σ true) ((σ true) i)))))))))) =
      (σ true) ((σ true) ((σ false) ((σ true) ((σ true)
        ((σ false) ((σ false) ((σ false) ((σ false) ((σ false) ((σ false) i)))))))))) := fun i => by
    simpa only [hfp, hgp] using perm4_eq_relation (σ false 0) (σ true 0) _ hf_mem _ hg_mem i
  exact ⟨Equiv.Perm.ext fun i => by simpa [w, x, Equiv.Perm.mul_apply] using hact i,
    fun s => by simpa [w, x] using (hact s).symm⟩
