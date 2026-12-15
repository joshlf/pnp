/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Interval.Finset.Nat
import PNP.RS59FiniteAutomataCore

/-!
# Quantitative Semantics for Jumping Finite Automata (`AlmagorDS25`)

Formalizes the foundational definitions, combinatorial jump identities, polynomial certificate
bounds, and `NP` membership upper bounds from:

- Shaull Almagor, Neta Dafni, and Ishai Salgado, *"Quantitative Semantics for Jumping Automata"*,
  *Logical Methods in Computer Science* (**LMCS**) 21(4:31):1–35, December 2025,
  `https://doi.org/10.46298/lmcs-21(4:31)2025` (`arXiv:2405.11849`).

## Contents

1. **Jump Sequences & Permuted Words (`Section 1`):**
   - `JumpSeq n`: injective position maps `Fin n → Fin n` representing bijections on `{1, ..., n}`
     flanked by endmarkers `0` and `n + 1` (`JumpSeq.idx`, `JumpSeq.id`, `JumpSeq.comp`,
     `JumpSeq.swap`, `JumpSeq.invPos`).
   - `permWord w a` (`w_a`): permuted input word read along `a`, with equivalence to `List.Perm`.
2. **Four Quantitative Cost Measures (`Section 2`):**
   - Pure `ℕ`-valued cost functions `jumpCostABS` (sum of step distances `|a_i - a_{i-1}| - 1`),
     `jumpCostREV` (number of direction reversals `#rev(a)`), `jumpCostHAM` (Hamming distance
     `d_H(w_a, w)`), and `jumpCostMAX` (maximum single-step jump distance).
   - Bounded JFA acceptance predicates (`jfaAcceptsABS`, `jfaAcceptsREV`, `jfaAcceptsHAM`,
     `jfaAcceptsMAX`) and boundedness predicates (`jfaBounded*`, `jfaUnivBounded*`), including
     exact `k = 0` equivalence with ordinary NFA acceptance `A.accepts`.
3. **Combinatorial Identities & Sharp Bounds (`Section 3`):**
   - Backward-jump identity (`jumpCostABS_eq_two_mul_backJumpCost`), proving `Lemma 4.7` (every
     `jumpCostABS` is even) and `jumpCostREV_le_jumpCostABS`.
   - `Lemma 4.1`: `jumpCostABS a ≤ n^2` (and `< n^2` for `n > 0`).
   - Sharp `Lemma 4.3`: `2 * |a_j - j| ≤ jumpCostABS a` (head lag at most `k / 2`).
   - `Remark 5.2`: `jumpCostREV a` is always even.
4. **Computable `NP` Certificate Verifiers (`Section 4`):**
   - `Theorems 4.2, 5.1, 6.2` (membership upper bounds): computable polynomial-time certificate
     verifiers with polynomial search bounds (`n^2` for `abs`, `n` for `rev`, `ham`, `max`).
     (The external JFA-membership `NP`-hardness lower bound is excluded.)
-/

set_option autoImplicit false

namespace PNP.AlmagorDS25JumpingAutomataCore

open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Jump Sequences and Permuted Words -/

/-- A jump sequence on input length `n` represents a permutation `pos : Fin n → Fin n` of
the `1`-based positions `{1, ..., n}`, flanked by virtual endmarkers `0` and `n + 1`. -/
@[ext]
structure JumpSeq (n : ℕ) where
  -- Bijective position order on `0`-based indices `Fin n`.
  pos : Fin n → Fin n
  -- Distinct steps visit distinct input positions.
  inj : Function.Injective pos

namespace JumpSeq

/-- Computable decidable equality on `JumpSeq n` via pointwise equality of `pos`. -/
instance decidableEq (n : ℕ) : DecidableEq (JumpSeq n) := fun a b =>
  if h : a.pos = b.pos then isTrue (JumpSeq.ext h) else isFalse (fun hab => h (congrArg pos hab))

/-- The sequential identity jump sequence visiting `1, 2, ..., n` in order. -/
def id (n : ℕ) : JumpSeq n where
  pos := fun i => i
  inj := Function.injective_id

/-- Composes two jump sequences `a` and `b` on `n` positions (`i ↦ a.pos (b.pos i)`). -/
def comp {n : ℕ} (a b : JumpSeq n) : JumpSeq n where
  pos := fun i => a.pos (b.pos i)
  inj := a.inj.comp b.inj

/-- Transposition involution on `Fin n` swapping `u` and `v`. -/
private def swapFun {n : ℕ} (u v i : Fin n) : Fin n :=
  if i = u then v else if i = v then u else i

private theorem swapFun_invol {n : ℕ} (u v i : Fin n) :
    swapFun u v (swapFun u v i) = i := by
  by_cases h1 : i = u <;> by_cases h2 : i = v <;> by_cases h3 : u = v <;>
    simp [swapFun, h1, h2, h3]

/-- Transposes two positions `u` and `v` in a jump sequence `a`. -/
def swap {n : ℕ} (a : JumpSeq n) (u v : Fin n) : JumpSeq n where
  pos := fun i => a.pos (swapFun u v i)
  inj := by
    refine a.inj.comp ?_
    intro i j hij
    have h := congrArg (swapFun u v) hij
    rwa [swapFun_invol, swapFun_invol] at h

/-- Extends a jump sequence `a` on `n` positions to `n + 1` positions by prepending a fixed `0`. -/
def consZero {n : ℕ} (a : JumpSeq n) : JumpSeq (n + 1) where
  pos := Fin.cases 0 (fun i => (a.pos i).succ)
  inj := by
    intro i j hij
    cases i using Fin.cases with
    | zero =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' =>
            simp only [Fin.cases_zero, Fin.cases_succ] at hij
            exact absurd hij.symm (Fin.succ_ne_zero _)
    | succ i' =>
        cases j using Fin.cases with
        | zero =>
            simp only [Fin.cases_zero, Fin.cases_succ] at hij
            exact absurd hij (Fin.succ_ne_zero _)
        | succ j' =>
            simp only [Fin.cases_succ, Fin.succ_inj] at hij
            exact congrArg Fin.succ (a.inj hij)

/-- Adjacent swap of indices `0` and `1` on `n + 2` positions. -/
def swapZeroOne (n : ℕ) : JumpSeq (n + 2) :=
  (JumpSeq.id (n + 2)).swap ⟨0, by omega⟩ ⟨1, by omega⟩

/-- Every jump sequence `a : JumpSeq n` is surjective on `Fin n` by finite pigeonhole. -/
theorem surj {n : ℕ} (a : JumpSeq n) : Function.Surjective a.pos :=
  (Fintype.bijective_iff_injective_and_card a.pos).mpr ⟨a.inj, rfl⟩ |>.2

/-- Every jump sequence `a : JumpSeq n` is bijective on `Fin n`. -/
theorem bijective {n : ℕ} (a : JumpSeq n) : Function.Bijective a.pos :=
  ⟨a.inj, a.surj⟩

/-- Computable inverse search over `Fin n` finding the unique step `i` with `a.pos i = j`. -/
private def invSearchAux {n : ℕ} (a : JumpSeq n) (j : Fin n) :
    ∀ k : ℕ, k ≤ n → Option (Fin n)
  | 0, _ => none
  | k + 1, hk =>
      match invSearchAux a j k (by omega) with
      | some i => some i
      | none =>
          let cand : Fin n := ⟨k, hk⟩
          if a.pos cand = j then some cand else none

private theorem invSearchAux_sound {n : ℕ} (a : JumpSeq n) (j : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n) (i : Fin n), invSearchAux a j k hk = some i → a.pos i = j
  | 0, _, _, h => by simp [invSearchAux] at h
  | k + 1, hk, i, h => by
      simp only [invSearchAux] at h
      cases hprev : invSearchAux a j k (by omega) with
      | some i' =>
          rw [hprev] at h
          injection h with heq
          subst heq
          exact invSearchAux_sound a j k (by omega) i' hprev
      | none =>
          rw [hprev] at h
          dsimp only at h
          split_ifs at h with heq
          · injection h with hieq
            subst hieq
            exact heq

private theorem invSearchAux_none {n : ℕ} (a : JumpSeq n) (j : Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n), invSearchAux a j k hk = none →
      ∀ r : Fin n, r.val < k → a.pos r ≠ j
  | 0, _, _, r, hr => by omega
  | k + 1, hk, h, r, hr => by
      simp only [invSearchAux] at h
      cases hprev : invSearchAux a j k (by omega) with
      | some i' => rw [hprev] at h; cases h
      | none =>
          rw [hprev] at h
          dsimp only at h
          by_cases heq : a.pos ⟨k, hk⟩ = j
          · simp [heq] at h
          · by_cases hrk : r.val < k
            · exact invSearchAux_none a j k (by omega) hprev r hrk
            · have r_eq : r = ⟨k, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [r_eq]
              exact heq

private theorem invSearchAux_eq_some {n : ℕ} (a : JumpSeq n) (j : Fin n) :
    ∃ i : Fin n, invSearchAux a j n (le_refl n) = some i ∧ a.pos i = j := by
  cases h : invSearchAux a j n (le_refl n) with
  | some i => exact ⟨i, rfl, invSearchAux_sound a j n (le_refl n) i h⟩
  | none =>
      exfalso
      obtain ⟨i, hi⟩ := a.surj j
      exact invSearchAux_none a j n (le_refl n) h i i.isLt hi

/-- Computable inverse position map `a⁻¹ : Fin n → Fin n` satisfying `a.pos (a.invPos j) = j`. -/
def invPos {n : ℕ} (a : JumpSeq n) (j : Fin n) : Fin n :=
  match h : invSearchAux a j n (le_refl n) with
  | some i => i
  | none => Fin.elim0 (by
      exfalso
      obtain ⟨i, hi, _⟩ := invSearchAux_eq_some a j
      rw [h] at hi
      cases hi)

/-- `a.pos (a.invPos j) = j` for every position `j : Fin n`. -/
@[simp] theorem pos_invPos {n : ℕ} (a : JumpSeq n) (j : Fin n) : a.pos (a.invPos j) = j := by
  unfold invPos
  obtain ⟨i, hi, hpos⟩ := invSearchAux_eq_some a j
  split
  next i' heq =>
    rw [hi] at heq
    injection heq with h_eq
    subst h_eq
    exact hpos
  next heq =>
    rw [hi] at heq
    cases heq

/-- `a.invPos (a.pos i) = i` for every step `i : Fin n`. -/
@[simp] theorem invPos_pos {n : ℕ} (a : JumpSeq n) (i : Fin n) : a.invPos (a.pos i) = i :=
  a.inj (a.pos_invPos (a.pos i))

/-- `invPos` is injective. -/
theorem invPos_inj {n : ℕ} (a : JumpSeq n) : Function.Injective a.invPos := by
  intro x y h
  have := congrArg a.pos h
  simpa using this

/-- `1`-based extended jump sequence `a_0, a_1, ..., a_n, a_{n+1}` with `a_0 = 0` and
`a_t = n + 1` for `t ≥ n + 1`. -/
def idx {n : ℕ} (a : JumpSeq n) (t : ℕ) : ℕ :=
  if h0 : t = 0 then 0
  else if h : t ≤ n then (a.pos ⟨t - 1, by omega⟩).val + 1
  else n + 1

/-- At `t = 0`, `a.idx 0 = 0`. -/
@[simp] theorem idx_zero {n : ℕ} (a : JumpSeq n) : a.idx 0 = 0 := by
  simp [idx]

/-- At `t = n + 1`, `a.idx (n + 1) = n + 1`. -/
@[simp] theorem idx_succ_n {n : ℕ} (a : JumpSeq n) : a.idx (n + 1) = n + 1 := by
  simp [idx]

/-- For `1 ≤ t ≤ n`, `a.idx t` lies strictly inside `{1, ..., n}`. -/
theorem idx_mem_range {n : ℕ} (a : JumpSeq n) {t : ℕ} (ht1 : 1 ≤ t) (ht2 : t ≤ n) :
    1 ≤ a.idx t ∧ a.idx t ≤ n := by
  have ht0 : t ≠ 0 := by omega
  simp only [idx, ht0, ht2, ↓reduceDIte]
  have hlt := (a.pos ⟨t - 1, by omega⟩).isLt
  omega

/-- For every `t ≤ n + 1`, `a.idx t ≤ n + 1`. -/
theorem idx_le_succ {n : ℕ} (a : JumpSeq n) {t : ℕ} (ht : t ≤ n + 1) : a.idx t ≤ n + 1 := by
  by_cases h0 : t = 0
  · subst h0; simp
  · by_cases hn : t ≤ n
    · exact Nat.le_trans (a.idx_mem_range (by omega) hn).2 (Nat.le_succ n)
    · have : t = n + 1 := by omega
      subst this; simp

/-- Injectivity of `a.idx` on `{0, ..., n + 1}`. -/
theorem idx_inj {n : ℕ} (a : JumpSeq n) {s t : ℕ} (hs : s ≤ n + 1) (ht : t ≤ n + 1)
    (heq : a.idx s = a.idx t) : s = t := by
  by_cases hs0 : s = 0 <;> by_cases ht0 : t = 0
  · omega
  · subst hs0
    by_cases htn : t ≤ n
    · have h1 := (a.idx_mem_range (by omega) htn).1
      rw [idx_zero] at heq; omega
    · have htn' : t = n + 1 := by omega
      subst htn'; simp at heq
  · subst ht0
    by_cases hsn : s ≤ n
    · have h1 := (a.idx_mem_range (by omega) hsn).1
      rw [idx_zero] at heq; omega
    · have hsn' : s = n + 1 := by omega
      subst hsn'; simp at heq
  · by_cases hsn : s ≤ n <;> by_cases htn : t ≤ n
    · simp only [idx, hs0, ht0, hsn, htn, ↓reduceDIte] at heq
      have hpos : a.pos ⟨s - 1, by omega⟩ = a.pos ⟨t - 1, by omega⟩ := Fin.ext (by omega)
      have hfin := congrArg Fin.val (a.inj hpos)
      dsimp only at hfin
      omega
    · have htn' : t = n + 1 := by omega
      subst htn'
      have h1 := (a.idx_mem_range (by omega) hsn).2
      rw [idx_succ_n] at heq; omega
    · have hsn' : s = n + 1 := by omega
      subst hsn'
      have h1 := (a.idx_mem_range (by omega) htn).2
      rw [idx_succ_n] at heq; omega
    · omega

/-- Distinct steps in `{0, ..., n + 1}` visit distinct tape indices. -/
theorem idx_ne_of_lt {n : ℕ} (a : JumpSeq n) {s t : ℕ} (hst : s < t) (ht : t ≤ n + 1) :
    a.idx s ≠ a.idx t :=
  fun heq => Nat.ne_of_lt hst (a.idx_inj (by omega) ht heq)

/-- The identity jump sequence satisfies `(JumpSeq.id n).idx t = min t (n + 1)`. -/
@[simp] theorem idx_id (n t : ℕ) : (JumpSeq.id n).idx t = min t (n + 1) := by
  simp only [idx, JumpSeq.id]
  split_ifs <;> omega

/-- Value of `a.idx (i.val + 1)` in terms of `a.pos i`. -/
@[simp] theorem idx_succ_fin {n : ℕ} (a : JumpSeq n) (i : Fin n) :
    a.idx (i.val + 1) = (a.pos i).val + 1 := by
  have h2 : i.val + 1 ≤ n := i.isLt
  simp [idx, h2]

/-- Transporting a `JumpSeq` across a length equality. -/
def castLen {m n : ℕ} (h : m = n) (a : JumpSeq m) : JumpSeq n :=
  h ▸ a

/-- `castLen` preserves `pos` values. -/
@[simp] theorem castLen_pos_val {m n : ℕ} (h : m = n) (a : JumpSeq m) (i : Fin n) :
    ((a.castLen h).pos i).val = (a.pos ⟨i.val, by omega⟩).val := by
  subst h; rfl

end JumpSeq

/-! ### Permuted Words (`permWord`) and Equivalence with `List.Perm` -/

/-- The word `w_a = w_{a_1} ... w_{a_n}` read along jump sequence `a`. -/
def permWord {α : Type} (w : List α) (a : JumpSeq w.length) : List α :=
  List.ofFn fun i : Fin w.length => w[a.pos i]

/-- `permWord w a` has the exact same length as `w`. -/
@[simp] theorem permWord_length {α : Type} (w : List α) (a : JumpSeq w.length) :
    (permWord w a).length = w.length := by
  simp [permWord]

/-- Indexing into `permWord w a`. -/
@[simp] theorem permWord_getElem {α : Type} (w : List α) (a : JumpSeq w.length)
    (i : ℕ) (hi : i < (permWord w a).length) :
    (permWord w a)[i] = w[(a.pos ⟨i, by simpa using hi⟩).val] := by
  simp [permWord]

/-- The identity jump sequence leaves `w` unchanged. -/
@[simp] theorem permWord_id {α : Type} (w : List α) : permWord w (JumpSeq.id w.length) = w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [permWord, JumpSeq.id]

/-- Composition of jump sequences acts cleanly on `permWord`. -/
theorem permWord_comp {α : Type} (w : List α) (a b : JumpSeq w.length) :
    permWord w (a.comp b) = permWord (permWord w a) (b.castLen (permWord_length w a).symm) := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [permWord_getElem, JumpSeq.comp]
    refine congrArg (fun j : Fin w.length => w[j.val]) (congrArg a.pos (Fin.ext ?_))
    exact (JumpSeq.castLen_pos_val (permWord_length w a).symm b ⟨i, by simpa using h2⟩).symm

/-- Helper connecting `List.ofFn` on a bijection `Fin w.length → Fin w.length` to `List.Perm`. -/
theorem permWord_count {α : Type} [DecidableEq α] (w : List α) (a : JumpSeq w.length) (x : α) :
    (permWord w a).count x = w.count x := by
  have hof : ∀ (u : List α) (f : Fin u.length → Fin u.length),
      Function.Bijective f → (List.ofFn (fun i => u[f i])).count x = u.count x := by
    intro u f hf
    have hc_ofFn : ∀ (n : ℕ) (g : Fin n → α),
        (List.ofFn g).count x = (Finset.univ.filter (fun i : Fin n => g i = x)).card := by
      intro n g
      induction n with
      | zero => simp
      | succ n ih =>
          rw [List.ofFn_succ, List.count_cons, ih]
          let s0 : Finset (Fin (n + 1)) :=
            Finset.univ.filter (fun i : Fin (n + 1) => i = 0 ∧ g 0 = x)
          let s1 : Finset (Fin (n + 1)) :=
            (Finset.univ.filter (fun j : Fin n => g j.succ = x)).map
              ⟨Fin.succ, Fin.succ_injective n⟩
          have hdisj : Disjoint s0 s1 := by
            rw [Finset.disjoint_left]
            intro y hy0 hy1
            simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and] at hy0
            simp only [s1, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk] at hy1
            obtain ⟨j, _, hj⟩ := hy1
            rw [hy0.1] at hj
            exact Fin.succ_ne_zero j hj
          have hunion : Finset.univ.filter (fun i : Fin (n + 1) => g i = x) = s0 ∪ s1 := by
            ext y
            cases y using Fin.cases with
            | zero => simp [s0, s1]
            | succ j => simp [s0, s1]
          rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
          have hs0 : s0.card = if g 0 = x then 1 else 0 := by
            split_ifs with hgx
            · have hs : s0 = {0} := by ext y; simp [s0, hgx]
              rw [hs, Finset.card_singleton]
            · have hs : s0 = ∅ := by ext y; simp [s0, hgx]
              rw [hs, Finset.card_empty]
          rw [hs0]
          by_cases hgx : g 0 = x
          · simp [hgx, Nat.add_comm]
          · simp [hgx]
    rw [hc_ofFn u.length (fun i => u[f i])]
    have hbij : (Finset.univ.filter (fun i : Fin u.length => u[f i] = x)).card =
        (Finset.univ.filter (fun j : Fin u.length => u[j] = x)).card := by
      refine Finset.card_bij (fun i _ => f i) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact hi
      · intro i₁ _ i₂ _ h
        exact hf.1 h
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        obtain ⟨i, hi⟩ := hf.2 j
        exact ⟨i, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, hi, hj], hi⟩
    rw [hbij, ← hc_ofFn u.length (fun j : Fin u.length => u[j])]
    congr 1
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp
  exact hof w a.pos a.bijective

/-- Every `permWord w a` is a list permutation of `w`. -/
theorem permWord_perm {α : Type} (w : List α) (a : JumpSeq w.length) :
    (permWord w a).Perm w := by
  classical
  exact List.perm_iff_count.mpr (permWord_count w a)

/-- Conversely, every list permutation of `w` is realized by some `JumpSeq w.length`. -/
theorem exists_jumpSeq_of_perm {α : Type} {u w : List α} (h : u.Perm w) :
    ∃ a : JumpSeq w.length, permWord w a = u := by
  induction h with
  | nil =>
      exact ⟨JumpSeq.id 0, by simp [permWord]⟩
  | @cons x u' w' hperm ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a.consZero, ?_⟩
      apply List.ext_getElem
      · simp [hperm.length_eq]
      · intro i h1 h2
        cases i with
        | zero => simp [permWord, JumpSeq.consZero]
        | succ i' =>
            have h1' : i' < (permWord w' a).length := by
              simp only [permWord_length]
              simp only [permWord_length, List.length_cons] at h1
              omega
            have hu' : i' < u'.length := by simpa [ha] using h1'
            have hget := congrArg (fun l => l[i']?) ha
            rw [List.getElem?_eq_getElem h1', List.getElem?_eq_getElem hu'] at hget
            have heq : (permWord w' a)[i'] = u'[i'] := Option.some.inj hget
            simpa [permWord, JumpSeq.consZero] using heq
  | @swap x y l =>
      refine ⟨JumpSeq.swapZeroOne l.length, ?_⟩
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        cases i with
        | zero => simp [permWord, JumpSeq.swapZeroOne, JumpSeq.swap, JumpSeq.swapFun, JumpSeq.id]
        | succ i' =>
            cases i' with
            | zero =>
                simp [permWord, JumpSeq.swapZeroOne, JumpSeq.swap, JumpSeq.swapFun, JumpSeq.id]
            | succ j =>
                simp [permWord, JumpSeq.swapZeroOne, JumpSeq.swap, JumpSeq.swapFun, JumpSeq.id]
  | @trans l₁ l₂ l₃ h₁₂ h₂₃ ih₁₂ ih₂₃ =>
      obtain ⟨a₁, ha₁⟩ := ih₁₂
      obtain ⟨a₂, ha₂⟩ := ih₂₃
      have hlen : l₂.length = l₃.length := h₂₃.length_eq
      have hlen12 : l₁.length = l₂.length := h₁₂.length_eq
      refine ⟨a₂.comp (a₁.castLen hlen), ?_⟩
      apply List.ext_getElem
      · simp [hlen, hlen12]
      · intro i h1 h2
        have h1' : i < l₁.length := h2
        have h1_l2 : i < l₂.length := by omega
        have h1_p1 : i < (permWord l₂ a₁).length := by simpa using h1_l2
        have ha1i := congrArg (fun l => l[i]?) ha₁
        rw [List.getElem?_eq_getElem h1_p1, List.getElem?_eq_getElem h1'] at ha1i
        have e1 : l₂[(a₁.pos ⟨i, h1_l2⟩).val] = l₁[i] := by
          simpa using Option.some.inj ha1i
        have hpos1 : (a₁.pos ⟨i, h1_l2⟩).val < l₂.length := (a₁.pos _).isLt
        have hpos1_p2 : (a₁.pos ⟨i, h1_l2⟩).val < (permWord l₃ a₂).length := by
          simp only [permWord_length]; omega
        have ha2i := congrArg (fun l => l[(a₁.pos ⟨i, h1_l2⟩).val]?) ha₂
        rw [List.getElem?_eq_getElem hpos1_p2, List.getElem?_eq_getElem hpos1] at ha2i
        have e2 : l₃[(a₂.pos ⟨(a₁.pos ⟨i, h1_l2⟩).val, by omega⟩).val] =
            l₂[(a₁.pos ⟨i, h1_l2⟩).val] := by
          simpa using Option.some.inj ha2i
        have hidx_eq : ((a₂.comp (a₁.castLen hlen)).pos ⟨i, by omega⟩).val =
            (a₂.pos ⟨(a₁.pos ⟨i, h1_l2⟩).val, by omega⟩).val := by
          simp only [JumpSeq.comp]
          exact congrArg Fin.val (congrArg a₂.pos (Fin.ext (JumpSeq.castLen_pos_val hlen a₁ ⟨i, by omega⟩)))
        simp only [permWord_getElem, hidx_eq]
        exact e2.trans e1

/-! ## Section 2: Four Quantitative Cost Measures & Boundedness Predicates -/

/-- Single-step jump distance `⟦x - y⟧ = |x - y| - 1` in `ℕ`. -/
def stepJumpCost (x y : ℕ) : ℕ :=
  (if x ≤ y then y - x else x - y) - 1

/-- `stepJumpCost` is symmetric. -/
theorem stepJumpCost_symm (x y : ℕ) : stepJumpCost x y = stepJumpCost y x := by
  unfold stepJumpCost
  split_ifs <;> omega

/-- `stepJumpCost` equals `Int.natAbs (x - y) - 1`. -/
theorem stepJumpCost_eq_natAbs (x y : ℕ) :
    stepJumpCost x y = Int.natAbs ((x : ℤ) - (y : ℤ)) - 1 := by
  unfold stepJumpCost
  split_ifs <;> omega

/-- Computable sum `∑_{i=0}^{m-1} f i` in `ℕ`. -/
def natRangeSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => natRangeSum f m + f m

/-- Computable interval sum `∑_{i=lo}^{hi-1} f i` in `ℕ` (`0` when `hi ≤ lo`). -/
def natIcoSum (lo hi : ℕ) (f : ℕ → ℕ) : ℕ :=
  natRangeSum (fun k => f (lo + k)) (hi - lo)

/-- Computable sum `∑_{i=0}^{m-1} f i` in `ℤ`. -/
def intRangeSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | m + 1 => intRangeSum f m + f m

/-- `natRangeSum f m = 0` when every summand below `m` vanishes. -/
theorem natRangeSum_zero_of (f : ℕ → ℕ) (m : ℕ) (h : ∀ i < m, f i = 0) :
    natRangeSum f m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [natRangeSum, ih (fun i hi => h i (by omega)), h m (by omega)]

/-- Pointwise monotonicity of `natRangeSum`. -/
theorem natRangeSum_le {f g : ℕ → ℕ} {m : ℕ} (h : ∀ i < m, f i ≤ g i) :
    natRangeSum f m ≤ natRangeSum g m := by
  induction m with
  | zero => exact le_refl 0
  | succ m ih =>
      simp only [natRangeSum]
      exact Nat.add_le_add (ih (fun i hi => h i (by omega))) (h m (by omega))

/-- Every summand at `i < m` is bounded above by `natRangeSum f m`. -/
theorem single_le_natRangeSum (f : ℕ → ℕ) {i m : ℕ} (h : i < m) :
    f i ≤ natRangeSum f m := by
  induction m with
  | zero => omega
  | succ m ih =>
      simp only [natRangeSum]
      by_cases him : i = m
      · subst him; omega
      · exact Nat.le_trans (ih (by omega)) (Nat.le_add_right _ _)

/-- `natRangeSum` of a constant function equals `m * c`. -/
theorem natRangeSum_const (c m : ℕ) : natRangeSum (fun _ => c) m = m * c := by
  induction m with
  | zero => simp [natRangeSum]
  | succ m ih =>
      simp only [natRangeSum, ih, Nat.succ_mul]

/-- Additivity of `natRangeSum`. -/
theorem natRangeSum_add (f g : ℕ → ℕ) (m : ℕ) :
    natRangeSum (fun i => f i + g i) m = natRangeSum f m + natRangeSum g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [natRangeSum, ih]; omega

/-- Empty interval sum `natIcoSum lo lo f = 0`. -/
theorem natIcoSum_refl (lo : ℕ) (f : ℕ → ℕ) : natIcoSum lo lo f = 0 := by
  simp [natIcoSum, natRangeSum]

/-- `natIcoSum 0 m f = natRangeSum f m`. -/
theorem natIcoSum_zero (m : ℕ) (f : ℕ → ℕ) : natIcoSum 0 m f = natRangeSum f m := by
  simp [natIcoSum]

/-- Right-endpoint step identity for `natIcoSum`. -/
theorem natIcoSum_succ_top {lo hi : ℕ} (h : lo ≤ hi) (f : ℕ → ℕ) :
    natIcoSum lo (hi + 1) f = natIcoSum lo hi f + f hi := by
  unfold natIcoSum
  have hsub : hi + 1 - lo = (hi - lo) + 1 := by omega
  rw [hsub, natRangeSum]
  have hadd : lo + (hi - lo) = hi := by omega
  rw [hadd]

/-- Interval splitting for `natIcoSum` at `lo ≤ m ≤ hi`. -/
theorem natIcoSum_split {lo m hi : ℕ} (h1 : lo ≤ m) (h2 : m ≤ hi) (f : ℕ → ℕ) :
    natIcoSum lo hi f = natIcoSum lo m f + natIcoSum m hi f := by
  induction hi, h2 using Nat.le_induction with
  | base => simp [natIcoSum_refl]
  | succ k hk ih =>
      rw [natIcoSum_succ_top (by omega), natIcoSum_succ_top hk, ih]
      omega

/-- Pointwise monotonicity of `natIcoSum`. -/
theorem natIcoSum_le {lo hi : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i, lo ≤ i → i < hi → f i ≤ g i) :
    natIcoSum lo hi f ≤ natIcoSum lo hi g := by
  unfold natIcoSum
  refine natRangeSum_le (fun k hk => h (lo + k) (by omega) (by omega))

/-- `natIcoSum` of a constant equals `(hi - lo) * c`. -/
theorem natIcoSum_const {lo hi : ℕ} (_h : lo ≤ hi) (c : ℕ) :
    natIcoSum lo hi (fun _ => c) = (hi - lo) * c :=
  natRangeSum_const c (hi - lo)

/-- Additivity of `natIcoSum`. -/
theorem natIcoSum_add (lo hi : ℕ) (f g : ℕ → ℕ) :
    natIcoSum lo hi (fun i => f i + g i) = natIcoSum lo hi f + natIcoSum lo hi g :=
  natRangeSum_add _ _ _

private theorem natRangeSum_cast_int (f : ℕ → ℕ) (m : ℕ) :
    (natRangeSum f m : ℤ) = intRangeSum (fun i => (f i : ℤ)) m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [natRangeSum, intRangeSum, ih]

private theorem intRangeSum_telescope (f : ℕ → ℤ) (m : ℕ) :
    intRangeSum (fun i => f (i + 1) - f i) m = f m - f 0 := by
  induction m with
  | zero => simp [intRangeSum]
  | succ m ih => simp [intRangeSum, ih]

private theorem intRangeSum_add (f g : ℕ → ℤ) (m : ℕ) :
    intRangeSum (fun i => f i + g i) m = intRangeSum f m + intRangeSum g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [intRangeSum, ih]; omega

private theorem intRangeSum_sub (f g : ℕ → ℤ) (m : ℕ) :
    intRangeSum (fun i => f i - g i) m = intRangeSum f m - intRangeSum g m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [intRangeSum, ih]; omega

private theorem intRangeSum_const (c : ℤ) (m : ℕ) :
    intRangeSum (fun _ => c) m = (m : ℤ) * c := by
  induction m with
  | zero => simp [intRangeSum]
  | succ m ih => simp [intRangeSum, ih, Int.add_mul]

private theorem intRangeSum_two_mul (f : ℕ → ℤ) (m : ℕ) :
    intRangeSum (fun i => 2 * f i) m = 2 * intRangeSum f m := by
  induction m with
  | zero => simp [intRangeSum]
  | succ m ih => simp [intRangeSum, ih, Int.mul_add]

private theorem intRangeSum_congr {f g : ℕ → ℤ} {m : ℕ} (h : ∀ i < m, f i = g i) :
    intRangeSum f m = intRangeSum g m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [intRangeSum]
      rw [ih (fun i hi => h i (by omega)), h m (by omega)]

/-- **Absolute-Distance Semantics (`abs`):** `⟦a⟧ = ∑_{i=0}^n (|a_{i+1} - a_i| - 1)`. -/
def jumpCostABS {n : ℕ} (a : JumpSeq n) : ℕ :=
  natRangeSum (fun i => stepJumpCost (a.idx i) (a.idx (i + 1))) (n + 1)

/-- **Maximum-Jump Semantics (`max`):** `⟦a⟧_max = max_{0 ≤ i ≤ n} (|a_{i+1} - a_i| - 1)`. -/
def jumpCostMAX {n : ℕ} (a : JumpSeq n) : ℕ :=
  (Finset.univ : Finset (Fin (n + 1))).sup (fun i => stepJumpCost (a.idx i.val) (a.idx (i.val + 1)))

/-- Predicate testing whether step `i + 1` (`1 ≤ i + 1 ≤ n`) is a direction-reversal turning
index of `a`: either a peak (`a_i < a_{i+1} ∧ a_{i+2} < a_{i+1}`) or a valley
(`a_{i+1} < a_i ∧ a_{i+1} < a_{i+2}`). -/
def isTurnIdx {n : ℕ} (a : JumpSeq n) (i : Fin n) : Bool :=
  let x0 := a.idx i.val
  let x1 := a.idx (i.val + 1)
  let x2 := a.idx (i.val + 2)
  (decide (x0 < x1) && decide (x2 < x1)) || (decide (x1 < x0) && decide (x1 < x2))

/-- **Reversal Semantics (`rev`):** `#rev(a)` counts the turning indices in `{1, ..., n}`. -/
def jumpCostREV {n : ℕ} (a : JumpSeq n) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => isTurnIdx a i = true)).card

/-- Hamming distance `d_H(u, v) = |{i | u_i ≠ v_i}|` for words of equal length. -/
def hammingDist {α : Type} [DecidableEq α] (u v : List α) : ℕ :=
  (List.zip u v).countP (fun p => decide (p.1 ≠ p.2))

/-- **Hamming Semantics (`ham`):** `d_H(w_a, w)` along jump sequence `a`. -/
def jumpCostHAM {α : Type} [DecidableEq α] (w : List α) (a : JumpSeq w.length) : ℕ :=
  hammingDist (permWord w a) w

/-- Boolean JFA language `J(A)`: `w ∈ J(A)` iff `w_a ∈ L(A)` for some jump sequence `a`. -/
def jfaAccepts {Q α : Type} (A : RS59NFA Q α) (w : List α) : Prop :=
  ∃ a : JumpSeq w.length, A.accepts (permWord w a)

/-- `A_abs(w) ≤ k`: `w` is accepted by `A` with absolute jump distance at most `k`. -/
def jfaAcceptsABS {Q α : Type} (A : RS59NFA Q α) (k : ℕ) (w : List α) : Prop :=
  ∃ a : JumpSeq w.length, A.accepts (permWord w a) ∧ jumpCostABS a ≤ k

/-- `A_rev(w) ≤ k`: `w` is accepted by `A` with at most `k` head reversals. -/
def jfaAcceptsREV {Q α : Type} (A : RS59NFA Q α) (k : ℕ) (w : List α) : Prop :=
  ∃ a : JumpSeq w.length, A.accepts (permWord w a) ∧ jumpCostREV a ≤ k

/-- `A_ham(w) ≤ k`: `w` is accepted by `A` within Hamming edit cost at most `k`. -/
def jfaAcceptsHAM {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) (w : List α) : Prop :=
  ∃ a : JumpSeq w.length, A.accepts (permWord w a) ∧ jumpCostHAM w a ≤ k

/-- `A_max(w) ≤ k`: `w` is accepted by `A` with maximum single jump at most `k`. -/
def jfaAcceptsMAX {Q α : Type} (A : RS59NFA Q α) (k : ℕ) (w : List α) : Prop :=
  ∃ a : JumpSeq w.length, A.accepts (permWord w a) ∧ jumpCostMAX a ≤ k

/-- Boundedness on `J(A)` (`k-Bnd` / `Param-Bnd`) under `abs`: every `w ∈ J(A)` has cost `≤ k`. -/
def jfaBoundedABS {Q α : Type} (A : RS59NFA Q α) (k : ℕ) : Prop :=
  ∀ w, jfaAccepts A w → jfaAcceptsABS A k w

/-- Boundedness on `J(A)` under `rev`: every `w ∈ J(A)` has `A_rev(w) ≤ k`. -/
def jfaBoundedREV {Q α : Type} (A : RS59NFA Q α) (k : ℕ) : Prop :=
  ∀ w, jfaAccepts A w → jfaAcceptsREV A k w

/-- Boundedness on `J(A)` under `ham`: every `w ∈ J(A)` has `A_ham(w) ≤ k`. -/
def jfaBoundedHAM {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) : Prop :=
  ∀ w, jfaAccepts A w → jfaAcceptsHAM A k w

/-- Boundedness on `J(A)` under `max`: every `w ∈ J(A)` has `A_max(w) ≤ k`. -/
def jfaBoundedMAX {Q α : Type} (A : RS59NFA Q α) (k : ℕ) : Prop :=
  ∀ w, jfaAccepts A w → jfaAcceptsMAX A k w

/-- Universal `k`-boundedness (`Univ-k-Bnd` / `Univ-Param-Bnd`) under `abs`: `∀ w, A_abs(w) ≤ k`. -/
def jfaUnivBoundedABS {Q α : Type} (A : RS59NFA Q α) (k : ℕ) : Prop :=
  ∀ w, jfaAcceptsABS A k w

/-- Universal `k`-boundedness under `rev`: `∀ w, A_rev(w) ≤ k`. -/
def jfaUnivBoundedREV {Q α : Type} (A : RS59NFA Q α) (k : ℕ) : Prop :=
  ∀ w, jfaAcceptsREV A k w

/-- Universal `k`-boundedness under `ham`: `∀ w, A_ham(w) ≤ k`. -/
def jfaUnivBoundedHAM {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) : Prop :=
  ∀ w, jfaAcceptsHAM A k w

/-- Universal `k`-boundedness under `max`: `∀ w, A_max(w) ≤ k`. -/
def jfaUnivBoundedMAX {Q α : Type} (A : RS59NFA Q α) (k : ℕ) : Prop :=
  ∀ w, jfaAcceptsMAX A k w

/-- Exact index-wise characterization of `hammingDist` for words of equal length. -/
theorem hammingDist_eq_card {α : Type} [DecidableEq α] {u v : List α} (hlen : u.length = v.length) :
    hammingDist u v = (Finset.univ.filter (fun i : Fin u.length =>
      u[i.val] ≠ v[i.val]'(by rw [← hlen]; exact i.isLt))).card := by
  unfold hammingDist
  induction u generalizing v with
  | nil =>
      cases v with
      | nil => simp
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases v with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [List.zip_cons_cons, List.countP_cons, ih hlen]
          dsimp only
          let s0 : Finset (Fin (xs.length + 1)) :=
            Finset.univ.filter (fun i : Fin (xs.length + 1) => i = 0 ∧ x ≠ y)
          let s1 : Finset (Fin (xs.length + 1)) :=
            (Finset.univ.filter (fun j : Fin xs.length =>
              xs[j.val] ≠ ys[j.val]'(by rw [← hlen]; exact j.isLt))).map
                ⟨Fin.succ, Fin.succ_injective xs.length⟩
          have hdisj : Disjoint s0 s1 := by
            rw [Finset.disjoint_left]
            intro z hz0 hz1
            simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and] at hz0
            simp only [s1, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk] at hz1
            obtain ⟨j, _, hj⟩ := hz1
            rw [hz0.1] at hj
            exact Fin.succ_ne_zero j hj
          let lhsSet : Finset (Fin (x :: xs).length) :=
            Finset.univ.filter (fun i : Fin (x :: xs).length =>
              (x :: xs)[i.val] ≠ (y :: ys)[i.val]'(by
                have hi := i.isLt
                simp only [List.length_cons] at hi ⊢
                omega))
          have hunion : lhsSet = s0 ∪ s1 := by
            ext z
            cases z using Fin.cases with
            | zero => simp [lhsSet, s0, s1]
            | succ j => simp [lhsSet, s0, s1]
          change _ = lhsSet.card
          rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map]
          have hs0 : s0.card = if x ≠ y then 1 else 0 := by
            by_cases hxy : x = y
            · have hs : s0 = ∅ := by ext z; simp [s0, hxy]
              simp [hs, hxy]
            · have hs : s0 = {0} := by ext z; simp [s0, hxy]
              simp [hs, hxy]
          rw [hs0]
          by_cases hxy : x = y
          · simp [hxy]
          · simp [hxy]; omega

/-- `hammingDist u v = 0 ↔ u = v` when `u.length = v.length`. -/
theorem hammingDist_eq_zero_iff {α : Type} [DecidableEq α] {u v : List α} (hlen : u.length = v.length) :
    hammingDist u v = 0 ↔ u = v := by
  rw [hammingDist_eq_card hlen, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h
    apply List.ext_getElem hlen
    intro i hi1 hi2
    have hnot := h ⟨i, hi1⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
    exact hnot
  · intro heq i hi
    subst heq
    simp at hi

/-- Any monotone jump sequence `∀ i, a.idx i < a.idx (i + 1)` equals `JumpSeq.id n`. -/
private theorem eq_id_of_step_lt {n : ℕ} (a : JumpSeq n)
    (hlt : ∀ i : Fin (n + 1), a.idx i.val < a.idx (i.val + 1)) :
    a = JumpSeq.id n := by
  have hmono : ∀ t : ℕ, t ≤ n + 1 → t ≤ a.idx t := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        have hstep := hlt ⟨t, by omega⟩
        have ih' := ih (by omega)
        dsimp only at hstep
        omega
  have hrev : ∀ t : ℕ, t ≤ n + 1 → a.idx t ≤ t := by
    intro t ht
    have hdiff : ∀ d : ℕ, d ≤ n + 1 → a.idx (n + 1 - d) ≤ n + 1 - d := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ihd =>
          have hstep := hlt ⟨n - d, by omega⟩
          have ih' := ihd (by omega)
          have heq1 : n - d + 1 = n + 1 - d := by omega
          have heq2 : n + 1 - (d + 1) = n - d := by omega
          dsimp only at hstep
          rw [heq1] at hstep
          rw [heq2]
          omega
    have := hdiff (n + 1 - t) (by omega)
    have hsub : n + 1 - (n + 1 - t) = t := by omega
    rwa [hsub] at this
  ext i
  have h1 := hmono (i.val + 1) (by omega)
  have h2 := hrev (i.val + 1) (by omega)
  rw [JumpSeq.idx_succ_fin] at h1 h2
  dsimp only [JumpSeq.id]
  omega

/-- Every `jumpCost` vanishes on `JumpSeq.id n`. -/
@[simp] theorem jumpCostABS_id (n : ℕ) : jumpCostABS (JumpSeq.id n) = 0 := by
  unfold jumpCostABS
  apply natRangeSum_zero_of
  intro i hi
  have h1 : i ≤ n + 1 := by omega
  have h2 : i + 1 ≤ n + 1 := by omega
  simp [stepJumpCost, Nat.min_eq_left h1, Nat.min_eq_left h2]

/-- `jumpCostMAX (JumpSeq.id n) = 0`. -/
@[simp] theorem jumpCostMAX_id (n : ℕ) : jumpCostMAX (JumpSeq.id n) = 0 := by
  unfold jumpCostMAX
  apply le_antisymm _ (Nat.zero_le _)
  apply Finset.sup_le
  intro i _
  have h1 : i.val ≤ n + 1 := by omega
  have h2 : i.val + 1 ≤ n + 1 := by omega
  simp [stepJumpCost, Nat.min_eq_left h2]

/-- `jumpCostREV (JumpSeq.id n) = 0`. -/
@[simp] theorem jumpCostREV_id (n : ℕ) : jumpCostREV (JumpSeq.id n) = 0 := by
  unfold jumpCostREV
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _
  simp only [isTurnIdx, JumpSeq.idx_id, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- `jumpCostHAM w (JumpSeq.id w.length) = 0`. -/
@[simp] theorem jumpCostHAM_id {α : Type} [DecidableEq α] (w : List α) :
    jumpCostHAM w (JumpSeq.id w.length) = 0 := by
  unfold jumpCostHAM
  rw [permWord_id]
  exact (hammingDist_eq_zero_iff rfl).mpr rfl

/-- `jumpCostMAX a ≤ k` iff every adjacent jump has `stepJumpCost ≤ k`. -/
theorem jumpCostMAX_le_iff {n : ℕ} (a : JumpSeq n) (k : ℕ) :
    jumpCostMAX a ≤ k ↔ ∀ i : Fin (n + 1), stepJumpCost (a.idx i.val) (a.idx (i.val + 1)) ≤ k := by
  unfold jumpCostMAX
  constructor
  · intro h i
    exact le_trans (Finset.le_sup (f := fun j : Fin (n + 1) =>
      stepJumpCost (a.idx j.val) (a.idx (j.val + 1))) (Finset.mem_univ i)) h
  · intro h
    exact Finset.sup_le (fun i _ => h i)

/-- `jumpCostMAX a = 0 ↔ a = JumpSeq.id n`. -/
theorem jumpCostMAX_eq_zero_iff {n : ℕ} (a : JumpSeq n) :
    jumpCostMAX a = 0 ↔ a = JumpSeq.id n := by
  constructor
  · intro h
    have hle : jumpCostMAX a ≤ 0 := h ▸ le_rfl
    rw [jumpCostMAX_le_iff] at hle
    apply eq_id_of_step_lt a
    intro i
    have hi := hle i
    have hne : a.idx i.val ≠ a.idx (i.val + 1) := a.idx_ne_of_lt (Nat.lt_succ_self _) i.isLt
    unfold stepJumpCost at hi
    by_cases hlt : a.idx i.val ≤ a.idx (i.val + 1)
    · omega
    · have hgt : a.idx (i.val + 1) < a.idx i.val := by omega
      -- If `a` steps backward, `a` can never descend monotonically to `n + 1` while `a_0 = 0`,
      -- forcing `a.idx (i+1) = a.idx i - 1` everywhere; in particular at `0` it is impossible.
      exfalso
      have hdesc : ∀ t0 : ℕ, t0 ≤ n + 1 →
          (∀ j : Fin (n + 1), stepJumpCost (a.idx j.val) (a.idx (j.val + 1)) ≤ 0) →
          t0 = a.idx t0 := by
        intro t0
        induction t0 using Nat.strong_induction_on with
        | h k ihk =>
            intro hk hstep
            cases k with
            | zero => simp
            | succ s =>
                have hs := hstep ⟨s, by omega⟩
                have ih := ihk s (Nat.lt_succ_self s) (by omega) hstep
                have hne' := a.idx_ne_of_lt (Nat.lt_succ_self s) (by omega)
                have hsucc_eq : a.idx s.succ = a.idx (s + 1) := rfl
                rw [hsucc_eq] at hne'
                have hidx_pos : a.idx (s + 1) = a.idx s + 1 ∨ a.idx s = a.idx (s + 1) + 1 := by
                  simp only [stepJumpCost] at hs
                  by_cases hlt : a.idx s ≤ a.idx (s + 1) <;> simp only [hlt, ↓reduceIte] at hs <;> omega
                rcases hidx_pos with h1 | h2
                · omega
                · cases s with
                  | zero => rw [JumpSeq.idx_zero] at h2; omega
                  | succ u =>
                      have h_prev : u = a.idx u := ihk u (by omega) (by omega) hstep
                      have hadd1 : u.succ = u + 1 := rfl
                      have hadd2 : u + 1 + 1 = u + 2 := rfl
                      have h2' : a.idx (u + 1) = a.idx (u + 2) + 1 := by
                        simpa [hadd1, hadd2] using h2
                      have ih' : u + 1 = a.idx (u + 1) := by
                        simpa [hadd1] using ih
                      have heq_prev : a.idx (u + 2) = a.idx u := by omega
                      have hne_prev := a.idx_ne_of_lt (s := u) (t := u + 2) (by omega) (by omega)
                      exact absurd heq_prev.symm hne_prev
      have hi1 := hdesc i.val (by omega) hle
      have hi2 := hdesc (i.val + 1) (by omega) hle
      omega
  · rintro rfl; exact jumpCostMAX_id n

/-- `jumpCostABS a = 0 ↔ a = JumpSeq.id n`. -/
theorem jumpCostABS_eq_zero_iff {n : ℕ} (a : JumpSeq n) :
    jumpCostABS a = 0 ↔ a = JumpSeq.id n := by
  constructor
  · intro h
    have hle : jumpCostMAX a = 0 := by
      rw [← Nat.le_zero, jumpCostMAX_le_iff]
      intro i
      have hterm := single_le_natRangeSum
        (fun j => stepJumpCost (a.idx j) (a.idx (j + 1))) i.isLt
      unfold jumpCostABS at h
      omega
    exact (jumpCostMAX_eq_zero_iff a).mp hle
  · rintro rfl; exact jumpCostABS_id n

/-- `jumpCostREV a = 0 ↔ a = JumpSeq.id n`. -/
theorem jumpCostREV_eq_zero_iff {n : ℕ} (a : JumpSeq n) :
    jumpCostREV a = 0 ↔ a = JumpSeq.id n := by
  constructor
  · intro h
    unfold jumpCostREV at h
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at h
    have hno : ∀ i : Fin n, isTurnIdx a i = false := by
      intro i
      cases hval : isTurnIdx a i
      · rfl
      · have hnot := h i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hval] at hnot
        exact False.elim (hnot trivial)
    -- With zero turns and `0 < a.idx 1`, every step is strictly increasing.
    have hinc' : ∀ k : ℕ, k < n + 1 → a.idx k < a.idx (k + 1) := by
      intro k hk
      induction k with
      | zero =>
          cases n with
          | zero => simp
          | succ n' =>
              have h1 := (a.idx_mem_range (t := 1) (by omega) (by omega)).1
              simp only [JumpSeq.idx_zero]
              exact h1
      | succ k ih =>
          have ih' := ih (by omega)
          have hturn := hno ⟨k, by omega⟩
          simp only [isTurnIdx, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
            decide_eq_false_iff_not, not_lt] at hturn
          have hne := a.idx_ne_of_lt (Nat.lt_succ_self (k + 1)) (by omega)
          have h_succ : (k + 1).succ = k + 2 := rfl
          rw [h_succ] at hne
          change a.idx (k + 1) < a.idx (k + 2)
          omega
    exact eq_id_of_step_lt a (fun i => hinc' i.val i.isLt)
  · rintro rfl; exact jumpCostREV_id n

/-- `jumpCostHAM w a = 0 ↔ permWord w a = w`. -/
theorem jumpCostHAM_eq_zero_iff {α : Type} [DecidableEq α] (w : List α) (a : JumpSeq w.length) :
    jumpCostHAM w a = 0 ↔ permWord w a = w :=
  hammingDist_eq_zero_iff (permWord_length w a)

/-- At `k = 0`, all four quantitative JFA semantics collapse to sequential NFA acceptance `A.accepts`. -/
theorem jfaAccepts_zero_iff {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (w : List α) :
    (jfaAcceptsABS A 0 w ↔ A.accepts w) ∧
    (jfaAcceptsREV A 0 w ↔ A.accepts w) ∧
    (jfaAcceptsHAM A 0 w ↔ A.accepts w) ∧
    (jfaAcceptsMAX A 0 w ↔ A.accepts w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨a, ha, h0⟩
      have ha_id := (jumpCostABS_eq_zero_iff a).mp (Nat.le_zero.mp h0)
      subst ha_id
      simpa using ha
    · intro hw
      exact ⟨JumpSeq.id w.length, by simpa using hw, by simp⟩
  · constructor
    · rintro ⟨a, ha, h0⟩
      have ha_id := (jumpCostREV_eq_zero_iff a).mp (Nat.le_zero.mp h0)
      subst ha_id
      simpa using ha
    · intro hw
      exact ⟨JumpSeq.id w.length, by simpa using hw, by simp⟩
  · constructor
    · rintro ⟨a, ha, h0⟩
      have heq := (jumpCostHAM_eq_zero_iff w a).mp (Nat.le_zero.mp h0)
      rwa [heq] at ha
    · intro hw
      exact ⟨JumpSeq.id w.length, by simpa using hw, by simp⟩
  · constructor
    · rintro ⟨a, ha, h0⟩
      have ha_id := (jumpCostMAX_eq_zero_iff a).mp (Nat.le_zero.mp h0)
      subst ha_id
      simpa using ha
    · intro hw
      exact ⟨JumpSeq.id w.length, by simpa using hw, by simp⟩

/-- At `k = 0`, universal `0`-boundedness reduces identically to NFA universality `∀ w, A.accepts w`. -/
theorem jfaUnivBounded_zero_iff {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) :
    (jfaUnivBoundedABS A 0 ↔ ∀ w, A.accepts w) ∧
    (jfaUnivBoundedREV A 0 ↔ ∀ w, A.accepts w) ∧
    (jfaUnivBoundedHAM A 0 ↔ ∀ w, A.accepts w) ∧
    (jfaUnivBoundedMAX A 0 ↔ ∀ w, A.accepts w) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> intro h w
    · exact (jfaAccepts_zero_iff A w).1.mp (h w)
    · exact (jfaAccepts_zero_iff A w).1.mpr (h w)
  · constructor <;> intro h w
    · exact (jfaAccepts_zero_iff A w).2.1.mp (h w)
    · exact (jfaAccepts_zero_iff A w).2.1.mpr (h w)
  · constructor <;> intro h w
    · exact (jfaAccepts_zero_iff A w).2.2.1.mp (h w)
    · exact (jfaAccepts_zero_iff A w).2.2.1.mpr (h w)
  · constructor <;> intro h w
    · exact (jfaAccepts_zero_iff A w).2.2.2.mp (h w)
    · exact (jfaAccepts_zero_iff A w).2.2.2.mpr (h w)

/-! ## Section 3: Combinatorial Identities, Parity, and Sharp Bounds -/

/-- Total backward jump length `∑_{a_{i+1} < a_i} (a_i - a_{i+1})`. -/
def backJumpCost {n : ℕ} (a : JumpSeq n) : ℕ :=
  natRangeSum (fun i => if a.idx (i + 1) < a.idx i then a.idx i - a.idx (i + 1) else 0) (n + 1)

/-- Cardinality of a `Fin k` predicate filter as a computable `natRangeSum`. -/
theorem card_filter_fin_eq_natRangeSum (P : ℕ → Prop) [DecidablePred P] :
    ∀ k : ℕ, (Finset.univ.filter (fun i : Fin k => P i.val)).card =
      natRangeSum (fun i => if P i then 1 else 0) k
  | 0 => by simp [natRangeSum]
  | k + 1 => by
      let s0 : Finset (Fin (k + 1)) :=
        (Finset.univ.filter (fun i : Fin k => P i.val)).map
          ⟨Fin.castSucc, Fin.castSucc_injective k⟩
      let s1 : Finset (Fin (k + 1)) :=
        Finset.univ.filter (fun i : Fin (k + 1) => i.val = k ∧ P k)
      have hdisj : Disjoint s0 s1 := by
        rw [Finset.disjoint_left]
        intro y hy0 hy1
        simp only [s0, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk] at hy0
        simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at hy1
        obtain ⟨j, _, rfl⟩ := hy0
        exact absurd hy1.1 (Nat.ne_of_lt j.isLt)
      have hunion : Finset.univ.filter (fun i : Fin (k + 1) => P i.val) = s0 ∪ s1 := by
        ext y
        cases y using Fin.lastCases with
        | last => simp [s0, s1]
        | cast j =>
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc,
              Finset.mem_union, s0, Finset.mem_map, Function.Embedding.coeFn_mk, s1]
            constructor
            · intro hP; exact Or.inl ⟨j, hP, rfl⟩
            · rintro (⟨j', hj', hjeq⟩ | ⟨hjk, _⟩)
              · have := Fin.castSucc_injective k hjeq; subst this; exact hj'
              · exact absurd hjk (Nat.ne_of_lt j.isLt)
      have hs1 : s1.card = if P k then 1 else 0 := by
        split_ifs with hPk
        · have hs : s1 = {Fin.last k} := by ext y; simp [s1, hPk, Fin.ext_iff]
          rw [hs, Finset.card_singleton]
        · have hs : s1 = ∅ := by ext y; simp [s1, hPk]
          rw [hs, Finset.card_empty]
      rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_map,
          card_filter_fin_eq_natRangeSum P k, hs1, natRangeSum]

/-- **Backward-Jump Identity:** `jumpCostABS a = 2 * backJumpCost a`. -/
theorem jumpCostABS_eq_two_mul_backJumpCost {n : ℕ} (a : JumpSeq n) :
    jumpCostABS a = 2 * backJumpCost a := by
  have hz : (jumpCostABS a : ℤ) = 2 * (backJumpCost a : ℤ) := by
    unfold jumpCostABS backJumpCost
    rw [natRangeSum_cast_int, natRangeSum_cast_int]
    have htele := intRangeSum_telescope (fun t => (a.idx t : ℤ)) (n + 1)
    simp only [JumpSeq.idx_zero, JumpSeq.idx_succ_n] at htele
    have hterm : ∀ i < n + 1,
        (stepJumpCost (a.idx i) (a.idx (i + 1)) : ℤ) =
          (((a.idx (i + 1) : ℤ) - (a.idx i : ℤ)) - 1) +
            2 * (if a.idx (i + 1) < a.idx i
                 then ((a.idx i : ℤ) - (a.idx (i + 1) : ℤ)) else 0) := by
      intro i hi
      have hne := a.idx_ne_of_lt (Nat.lt_succ_self i) hi
      have hsucc : i.succ = i + 1 := rfl
      rw [hsucc] at hne
      unfold stepJumpCost
      split_ifs <;> omega
    have hite : ∀ i < n + 1,
        (if a.idx (i + 1) < a.idx i
         then ((a.idx i : ℤ) - (a.idx (i + 1) : ℤ)) else 0) =
          ((if a.idx (i + 1) < a.idx i
            then a.idx i - a.idx (i + 1) else 0 : ℕ) : ℤ) := by
      intro i _; split_ifs <;> omega
    calc
      intRangeSum (fun i => (stepJumpCost (a.idx i) (a.idx (i + 1)) : ℤ)) (n + 1)
          = intRangeSum (fun i =>
              (((a.idx (i + 1) : ℤ) - (a.idx i : ℤ)) - 1) +
                2 * (if a.idx (i + 1) < a.idx i
                     then ((a.idx i : ℤ) - (a.idx (i + 1) : ℤ)) else 0)) (n + 1) :=
            intRangeSum_congr hterm
      _ = (intRangeSum (fun i => (a.idx (i + 1) : ℤ) - (a.idx i : ℤ)) (n + 1) -
            intRangeSum (fun _ => (1 : ℤ)) (n + 1)) +
            2 * intRangeSum (fun i => if a.idx (i + 1) < a.idx i
              then ((a.idx i : ℤ) - (a.idx (i + 1) : ℤ)) else 0) (n + 1) := by
            rw [intRangeSum_add, intRangeSum_sub, intRangeSum_two_mul]
      _ = 2 * intRangeSum (fun i => if a.idx (i + 1) < a.idx i
            then ((a.idx i : ℤ) - (a.idx (i + 1) : ℤ)) else 0) (n + 1) := by
            rw [htele, intRangeSum_const]; omega
      _ = 2 * intRangeSum (fun i =>
            ((if a.idx (i + 1) < a.idx i
              then a.idx i - a.idx (i + 1) else 0 : ℕ) : ℤ)) (n + 1) := by
            rw [intRangeSum_congr hite]
  exact Int.ofNat.inj hz

/-- **Lemma 4.7:** For every jump sequence `a`, `jumpCostABS a` is even. -/
theorem lemma4_7_jumpCostABS_even {n : ℕ} (a : JumpSeq n) : ∃ b : ℕ, jumpCostABS a = 2 * b :=
  ⟨backJumpCost a, jumpCostABS_eq_two_mul_backJumpCost a⟩

/-- Odd absolute-distance budgets reduce to the preceding even budget:
`A_abs(w) ≤ 2m + 1 ↔ A_abs(w) ≤ 2m`. -/
theorem jfaAcceptsABS_odd_iff {Q α : Type} (A : RS59NFA Q α) (m : ℕ) (w : List α) :
    jfaAcceptsABS A (2 * m + 1) w ↔ jfaAcceptsABS A (2 * m) w := by
  constructor
  · rintro ⟨a, ha, hle⟩
    obtain ⟨b, hb⟩ := lemma4_7_jumpCostABS_even a
    exact ⟨a, ha, by omega⟩
  · rintro ⟨a, ha, hle⟩
    exact ⟨a, ha, by omega⟩

/-- **Lemma 4.1:** Every jump sequence `a : JumpSeq n` satisfies `jumpCostABS a ≤ n^2`, and
strictly `jumpCostABS a < n^2` whenever `n > 0`. -/
theorem lemma4_1_jumpCostABS_le_sq {n : ℕ} (a : JumpSeq n) :
    jumpCostABS a ≤ n ^ 2 ∧ (0 < n → jumpCostABS a < n ^ 2) := by
  cases n with
  | zero =>
      have : a = JumpSeq.id 0 := by ext i; exact Fin.elim0 i
      subst this
      simp
  | succ m =>
      have hstep : ∀ i < m + 2, stepJumpCost (a.idx i) (a.idx (i + 1)) ≤ m := by
        intro i hi
        unfold stepJumpCost
        have h0 : a.idx i ≤ m + 2 := a.idx_le_succ (by omega)
        have h1 : a.idx (i + 1) ≤ m + 2 := a.idx_le_succ (by omega)
        by_cases hi0 : i = 0
        · subst hi0
          have hmem := a.idx_mem_range (t := 1) (by omega) (by omega)
          rw [JumpSeq.idx_zero]
          have hadd : (0 : ℕ) + 1 = 1 := rfl
          rw [hadd]
          split_ifs <;> omega
        · by_cases hi1 : i = m + 1
          · subst hi1
            have hmem := a.idx_mem_range (t := m + 1) (by omega) (by omega)
            rw [JumpSeq.idx_succ_n]
            split_ifs <;> omega
          · have hm1 := a.idx_mem_range (t := i) (by omega) (by omega)
            have hm2 := a.idx_mem_range (t := i + 1) (by omega) (by omega)
            split_ifs <;> omega
      have hsum : jumpCostABS a ≤ (m + 2) * m := by
        calc
          jumpCostABS a
              = natRangeSum (fun i => stepJumpCost (a.idx i) (a.idx (i + 1))) (m + 2) := rfl
          _ ≤ natRangeSum (fun _ => m) (m + 2) := natRangeSum_le hstep
          _ = (m + 2) * m := natRangeSum_const m (m + 2)
      have hlt : (m + 2) * m < (m + 1) ^ 2 := by
        have hsq : (m + 1) ^ 2 = (m + 2) * m + 1 := by
          rw [Nat.pow_two, Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
          omega
        omega
      exact ⟨le_trans hsum (Nat.le_of_lt hlt), fun _ => lt_of_le_of_lt hsum hlt⟩

/-- `jumpCostMAX a ≤ jumpCostABS a` for every jump sequence `a`. -/
theorem jumpCostMAX_le_jumpCostABS {n : ℕ} (a : JumpSeq n) : jumpCostMAX a ≤ jumpCostABS a := by
  unfold jumpCostMAX jumpCostABS
  apply Finset.sup_le
  intro i _
  exact single_le_natRangeSum (fun j => stepJumpCost (a.idx j) (a.idx (j + 1))) i.isLt

/-- Triangle-inequality lower bound on a sub-interval `[lo, hi]` of a jump sequence. -/
private theorem sum_step_abs_ge {n : ℕ} (a : JumpSeq n) {lo hi : ℕ} (h : lo ≤ hi) :
    Int.natAbs ((a.idx hi : ℤ) - (a.idx lo : ℤ)) ≤
      natIcoSum lo hi (fun i => stepJumpCost (a.idx i) (a.idx (i + 1)) + 1) := by
  have hz : Int.natAbs ((a.idx hi : ℤ) - (a.idx lo : ℤ)) ≤
      natIcoSum lo hi (fun i => Int.natAbs ((a.idx (i + 1) : ℤ) - (a.idx i : ℤ))) := by
    induction hi, h using Nat.le_induction with
    | base => simp [natIcoSum_refl]
    | succ k hk ih =>
        rw [natIcoSum_succ_top hk]
        have hsplit : (a.idx (k + 1) : ℤ) - (a.idx lo : ℤ) =
            ((a.idx k : ℤ) - (a.idx lo : ℤ)) + ((a.idx (k + 1) : ℤ) - (a.idx k : ℤ)) := by omega
        rw [hsplit]
        have htri := Int.natAbs_add_le ((a.idx k : ℤ) - (a.idx lo : ℤ))
          ((a.idx (k + 1) : ℤ) - (a.idx k : ℤ))
        omega
  refine le_trans hz (natIcoSum_le fun i _ _ => ?_)
  have heq : stepJumpCost (a.idx i) (a.idx (i + 1)) =
      Int.natAbs ((a.idx (i + 1) : ℤ) - (a.idx i : ℤ)) - 1 := by
    rw [stepJumpCost_symm, stepJumpCost_eq_natAbs]
  omega

/-- Splitting the full sum `jumpCostABS a` at an intermediate index `m ≤ n + 1`. -/
private theorem jumpCostABS_split {n : ℕ} (a : JumpSeq n) {m : ℕ} (hm : m ≤ n + 1) :
    jumpCostABS a =
      natIcoSum 0 m (fun i => stepJumpCost (a.idx i) (a.idx (i + 1))) +
        natIcoSum m (n + 1) (fun i => stepJumpCost (a.idx i) (a.idx (i + 1))) := by
  unfold jumpCostABS
  rw [← natIcoSum_zero (n + 1)]
  exact natIcoSum_split (Nat.zero_le m) hm _

/-- Pigeonhole helper: if `a.idx j > j` for `1 ≤ j ≤ n`, some later step `t ∈ [j, n]` visits `a.idx t ≤ j`. -/
private theorem exists_le_after_of_gt {n : ℕ} (a : JumpSeq n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∃ t : ℕ, j ≤ t ∧ t ≤ n ∧ a.idx t ≤ j := by
  by_contra hnone
  push Not at hnone
  let f : Fin (n - j + 1) → Fin (n - j) := fun k =>
    let t := j + k.val
    have htn : t ≤ n := by omega
    have hgt : j < a.idx t := hnone t (by omega) htn
    have hle : a.idx t ≤ n := (a.idx_mem_range (by omega) htn).2
    ⟨a.idx t - (j + 1), by omega⟩
  have hlt : Fintype.card (Fin (n - j)) < Fintype.card (Fin (n - j + 1)) := by
    simp
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hval := congrArg Fin.val heq
  dsimp only [f] at hval
  have hgt1 : j < a.idx (j + k₁.val) := hnone (j + k₁.val) (by omega) (by omega)
  have hgt2 : j < a.idx (j + k₂.val) := hnone (j + k₂.val) (by omega) (by omega)
  have hidx_eq : a.idx (j + k₁.val) = a.idx (j + k₂.val) := by omega
  have hstep_eq := a.idx_inj (by omega) (by omega) hidx_eq
  exact hne (Fin.ext (by omega))

/-- Symmetric pigeonhole helper: if `1 ≤ j ≤ n`, some step `s ∈ [1, j]` visits `a.idx s ≥ j`. -/
private theorem exists_ge_before {n : ℕ} (a : JumpSeq n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j ≤ n) :
    ∃ s : ℕ, 1 ≤ s ∧ s ≤ j ∧ j ≤ a.idx s := by
  by_contra hnone
  push Not at hnone
  let f : Fin j → Fin (j - 1) := fun k =>
    let s := k.val + 1
    have hsj : s ≤ j := by omega
    have hlt_s : a.idx s < j := hnone s (by omega) hsj
    have hge1 : 1 ≤ a.idx s := (a.idx_mem_range (by omega) (by omega)).1
    ⟨a.idx s - 1, by omega⟩
  have hlt : Fintype.card (Fin (j - 1)) < Fintype.card (Fin j) := by
    simp; omega
  obtain ⟨k₁, k₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hval := congrArg Fin.val heq
  dsimp only [f] at hval
  have hge1 : 1 ≤ a.idx (k₁.val + 1) := (a.idx_mem_range (by omega) (by omega)).1
  have hge2 : 1 ≤ a.idx (k₂.val + 1) := (a.idx_mem_range (by omega) (by omega)).1
  have hidx_eq : a.idx (k₁.val + 1) = a.idx (k₂.val + 1) := by omega
  have hstep_eq := a.idx_inj (by omega) (by omega) hidx_eq
  exact hne (Fin.ext (by omega))

/-- **Sharp Lemma 4.3 (Head-Lag Bound):** For every `j : Fin n`, `2 * |a_{j+1} - (j + 1)| ≤ ⟦a⟧`,
so the jumping head never drifts farther than `k / 2` cells from the sequential head. -/
theorem lemma4_3_head_lag_sharp {n : ℕ} (a : JumpSeq n) (j : Fin n) :
    2 * Int.natAbs (((a.pos j).val : ℤ) - (j.val : ℤ)) ≤ jumpCostABS a := by
  let p := j.val + 1
  have hp1 : 1 ≤ p := by omega
  have hpn : p ≤ n := j.isLt
  have hsplit := jumpCostABS_split a (m := p) (by omega)
  have hap : a.idx p = (a.pos j).val + 1 := a.idx_succ_fin j
  have hnat : Int.natAbs (((a.pos j).val : ℤ) - (j.val : ℤ)) =
      Int.natAbs ((a.idx p : ℤ) - (p : ℤ)) := by
    rw [hap]; omega
  rw [hnat]
  by_cases hge : p ≤ a.idx p
  · have hL : a.idx p - p ≤ natIcoSum 0 p (fun i => stepJumpCost (a.idx i) (a.idx (i + 1))) := by
      have htri := sum_step_abs_ge a (lo := 0) (hi := p) (Nat.zero_le p)
      rw [JumpSeq.idx_zero, natIcoSum_add, natIcoSum_const (Nat.zero_le p) 1] at htri
      omega
    obtain ⟨t, hpt, htn, hat⟩ := exists_le_after_of_gt a hp1 hpn
    have hR : a.idx p - p ≤
        natIcoSum p (n + 1) (fun i => stepJumpCost (a.idx i) (a.idx (i + 1))) := by
      have htri1 := sum_step_abs_ge a (lo := p) (hi := t) hpt
      have htri2 := sum_step_abs_ge a (lo := t) (hi := n + 1) (by omega)
      rw [JumpSeq.idx_succ_n] at htri2
      have hcomb := natIcoSum_split hpt (show t ≤ n + 1 by omega)
        (fun i => stepJumpCost (a.idx i) (a.idx (i + 1)) + 1)
      rw [natIcoSum_add, natIcoSum_const (by omega) 1] at hcomb
      have hat_le_n1 : a.idx t ≤ n + 1 :=
        Nat.le_trans (a.idx_mem_range (by omega) htn).2 (Nat.le_succ n)
      omega
    omega
  · obtain ⟨s, hs1, hsp, has⟩ := exists_ge_before a hp1 hpn
    have hL : p - a.idx p ≤ natIcoSum 0 p (fun i => stepJumpCost (a.idx i) (a.idx (i + 1))) := by
      have htri1 := sum_step_abs_ge a (lo := 0) (hi := s) (Nat.zero_le s)
      have htri2 := sum_step_abs_ge a (lo := s) (hi := p) hsp
      rw [JumpSeq.idx_zero] at htri1
      have hcomb := natIcoSum_split (Nat.zero_le s) hsp
        (fun i => stepJumpCost (a.idx i) (a.idx (i + 1)) + 1)
      rw [natIcoSum_add, natIcoSum_const (Nat.zero_le p) 1] at hcomb
      omega
    have hR : p - a.idx p ≤
        natIcoSum p (n + 1) (fun i => stepJumpCost (a.idx i) (a.idx (i + 1))) := by
      have htri := sum_step_abs_ge a (lo := p) (hi := n + 1) (by omega)
      rw [JumpSeq.idx_succ_n, natIcoSum_add, natIcoSum_const (by omega) 1] at htri
      have hap_le : a.idx p ≤ n + 1 := Nat.le_trans (a.idx_mem_range hp1 hpn).2 (Nat.le_succ n)
      omega
    omega

/-- **Lemma 4.3 (Standard Form):** `|a_j - j| ≤ ⟦a⟧` for every `1 ≤ j ≤ n`. -/
theorem lemma4_3_head_lag {n : ℕ} (a : JumpSeq n) (j : Fin n) :
    Int.natAbs (((a.pos j).val : ℤ) - (j.val : ℤ)) ≤ jumpCostABS a := by
  have h := lemma4_3_head_lag_sharp a j
  omega

/-- Parity helper: for any Boolean sequence `f : ℕ → Bool` with `f 0 = f m`, the number of
flips `i < m` with `f i ≠ f (i + 1)` is even. -/
theorem even_bool_flips_of_eq (f : ℕ → Bool) (m : ℕ) (heq : f 0 = f m) :
    ∃ b : ℕ, (Finset.univ.filter (fun i : Fin m => f i.val ≠ f (i.val + 1))).card = 2 * b := by
  suffices h : ∀ k : ℕ,
      (Finset.univ.filter (fun i : Fin k => f i.val ≠ f (i.val + 1))).card % 2 =
        if f 0 = f k then 0 else 1 by
    have hk := h m
    simp only [heq, ↓reduceIte] at hk
    exact ⟨(Finset.univ.filter (fun i : Fin m => f i.val ≠ f (i.val + 1))).card / 2, by omega⟩
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
      rw [card_filter_fin_eq_natRangeSum (fun i => f i ≠ f (i + 1)) (k + 1), natRangeSum,
          ← card_filter_fin_eq_natRangeSum (fun i => f i ≠ f (i + 1)) k]
      cases h0k : f 0 <;> cases hkk : f k <;> cases hk1 : f (k + 1) <;>
        simp only [h0k, hkk, ne_eq, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte,
          not_false_eq_true, not_true_eq_false] at ih ⊢ <;> omega

/-- Turning predicate equivalence with consecutive-step direction change for distinct steps. -/
theorem turn_iff_dir_ne (x0 x1 x2 : ℕ) (h01 : x0 ≠ x1) (h12 : x1 ≠ x2) :
    ((x0 < x1 ∧ x2 < x1) ∨ (x1 < x0 ∧ x1 < x2)) ↔
      (decide (x0 < x1) ≠ decide (x1 < x2)) := by
  by_cases h1 : x0 < x1
  · by_cases h2 : x1 < x2
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega
  · by_cases h2 : x1 < x2
    · simp [h1, h2]; omega
    · simp [h1, h2]

/-- **Remark 5.2:** For every jump sequence `a`, the reversal count `jumpCostREV a` is even. -/
theorem remark5_2_jumpCostREV_even {n : ℕ} (a : JumpSeq n) : ∃ b : ℕ, jumpCostREV a = 2 * b := by
  cases n with
  | zero => exact ⟨0, by simp [jumpCostREV]⟩
  | succ m =>
      let dir : ℕ → Bool := fun i => decide (a.idx i < a.idx (i + 1))
      have h0 : dir 0 = true := by
        simp only [dir, decide_eq_true_eq, JumpSeq.idx_zero]
        exact (a.idx_mem_range (t := 1) (by omega) (by omega)).1
      have hm1 : dir (m + 1) = true := by
        simp only [dir, decide_eq_true_eq, JumpSeq.idx_succ_n]
        have := (a.idx_mem_range (t := m + 1) (by omega) (by omega)).2
        have hpos : a.idx (m + 2) = m + 2 := by simp [JumpSeq.idx]
        omega
      have heven := even_bool_flips_of_eq dir (m + 1) (h0.trans hm1.symm)
      have heq_card : jumpCostREV a =
          (Finset.univ.filter (fun i : Fin (m + 1) => dir i.val ≠ dir (i.val + 1))).card := by
        unfold jumpCostREV
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTurnIdx, dir,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq]
        have hne1 := a.idx_ne_of_lt (Nat.lt_succ_self i.val) (by omega)
        have hne2 := a.idx_ne_of_lt (Nat.lt_succ_self (i.val + 1)) (by omega)
        have hsucc1 : i.val.succ = i.val + 1 := rfl
        have hsucc : (i.val + 1).succ = i.val + 2 := rfl
        have hadd : i.val + 1 + 1 = i.val + 2 := rfl
        rw [hsucc1] at hne1
        rw [hsucc] at hne2
        rw [hadd]
        exact turn_iff_dir_ne (a.idx i.val) (a.idx (i.val + 1)) (a.idx (i.val + 2)) hne1 hne2
      rw [heq_card]
      exact heven

/-- Odd reversal budgets collapse to the preceding even budget:
`A_rev(w) ≤ 2m + 1 ↔ A_rev(w) ≤ 2m`. -/
theorem jfaAcceptsREV_odd_iff {Q α : Type} (A : RS59NFA Q α) (m : ℕ) (w : List α) :
    jfaAcceptsREV A (2 * m + 1) w ↔ jfaAcceptsREV A (2 * m) w := by
  constructor
  · rintro ⟨a, ha, hle⟩
    obtain ⟨b, hb⟩ := remark5_2_jumpCostREV_even a
    exact ⟨a, ha, by omega⟩
  · rintro ⟨a, ha, hle⟩
    exact ⟨a, ha, by omega⟩

/-- Every jump sequence satisfies `jumpCostREV a ≤ jumpCostABS a`. -/
theorem jumpCostREV_le_jumpCostABS {n : ℕ} (a : JumpSeq n) : jumpCostREV a ≤ jumpCostABS a := by
  cases n with
  | zero => simp [jumpCostREV]
  | succ m =>
      rw [jumpCostABS_eq_two_mul_backJumpCost]
      let dir : ℕ → Bool := fun i => decide (a.idx i < a.idx (i + 1))
      have h0 : dir 0 = true := by
        simp only [dir, decide_eq_true_eq, JumpSeq.idx_zero]
        exact (a.idx_mem_range (t := 1) (by omega) (by omega)).1
      have hm1 : dir (m + 1) = true := by
        simp only [dir, decide_eq_true_eq, JumpSeq.idx_succ_n]
        have := (a.idx_mem_range (t := m + 1) (by omega) (by omega)).2
        have hpos : a.idx (m + 2) = m + 2 := by simp [JumpSeq.idx]
        omega
      have hdouble : ∀ k : ℕ, dir 0 = true → dir k = true →
          (Finset.univ.filter (fun i : Fin k => dir i.val ≠ dir (i.val + 1))).card =
            2 * (Finset.univ.filter (fun i : Fin k =>
              dir i.val = true ∧ dir (i.val + 1) = false)).card := by
        intro k _ hdk
        have hdiff : ∀ t : ℕ,
            ((Finset.univ.filter (fun i : Fin t =>
                dir i.val = true ∧ dir (i.val + 1) = false)).card : ℤ) -
              ((Finset.univ.filter (fun i : Fin t =>
                dir i.val = false ∧ dir (i.val + 1) = true)).card : ℤ) =
              if dir t = true then 0 else 1 := by
          intro t
          induction t with
          | zero => simp [h0]
          | succ t iht =>
              rw [card_filter_fin_eq_natRangeSum (fun i => dir i = true ∧ dir (i + 1) = false) (t + 1),
                  card_filter_fin_eq_natRangeSum (fun i => dir i = false ∧ dir (i + 1) = true) (t + 1),
                  natRangeSum, natRangeSum,
                  ← card_filter_fin_eq_natRangeSum (fun i => dir i = true ∧ dir (i + 1) = false) t,
                  ← card_filter_fin_eq_natRangeSum (fun i => dir i = false ∧ dir (i + 1) = true) t]
              push_cast
              cases hdt : dir t <;> cases hdt1 : dir (t + 1) <;>
                simp only [hdt, Bool.false_eq_true, Bool.true_eq_false, and_self, and_false,
                  false_and, ↓reduceIte] at iht ⊢ <;> omega
        have hpart :
            (Finset.univ.filter (fun i : Fin k => dir i.val ≠ dir (i.val + 1))).card =
              (Finset.univ.filter (fun i : Fin k =>
                dir i.val = true ∧ dir (i.val + 1) = false)).card +
              (Finset.univ.filter (fun i : Fin k =>
                dir i.val = false ∧ dir (i.val + 1) = true)).card := by
          rw [← Finset.card_union_of_disjoint]
          · congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ne_eq]
            cases dir i.val <;> cases dir (i.val + 1) <;> simp
          · rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
            rw [hi1.1] at hi2
            cases hi2.1
        have hd_eq := hdiff k
        simp only [hdk, ↓reduceIte] at hd_eq
        omega
      have hrev_eq : jumpCostREV a =
          (Finset.univ.filter (fun i : Fin (m + 1) => dir i.val ≠ dir (i.val + 1))).card := by
        unfold jumpCostREV
        congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTurnIdx, dir,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq]
        have hne1 := a.idx_ne_of_lt (Nat.lt_succ_self i.val) (by omega)
        have hne2 := a.idx_ne_of_lt (Nat.lt_succ_self (i.val + 1)) (by omega)
        have hsucc1 : i.val.succ = i.val + 1 := rfl
        have hsucc : (i.val + 1).succ = i.val + 2 := rfl
        have hadd : i.val + 1 + 1 = i.val + 2 := rfl
        rw [hsucc1] at hne1
        rw [hsucc] at hne2
        rw [hadd]
        exact turn_iff_dir_ne (a.idx i.val) (a.idx (i.val + 1)) (a.idx (i.val + 2)) hne1 hne2
      rw [hrev_eq, hdouble (m + 1) h0 hm1]
      apply Nat.mul_le_mul_left 2
      let sTF := Finset.univ.filter (fun i : Fin (m + 1) =>
        dir i.val = true ∧ dir (i.val + 1) = false)
      have hinj : sTF.card ≤ (Finset.univ.filter (fun j : Fin (m + 2) =>
          a.idx (j.val + 1) < a.idx j.val)).card := by
        refine Finset.card_le_card_of_injOn (fun i : Fin (m + 1) => i.succ) ?_ ?_
        · intro i hi
          simp only [sTF, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, dir,
            decide_eq_true_eq, decide_eq_false_iff_not, not_lt] at hi
          have hne := a.idx_ne_of_lt (Nat.lt_succ_self (i.val + 1)) (by omega)
          have hsucc : (i.val + 1).succ = i.val + 2 := rfl
          have hadd : i.val + 1 + 1 = i.val + 2 := rfl
          rw [hsucc] at hne
          rw [hadd] at hi
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
          rw [hadd]
          omega
        · intro i₁ _ i₂ _ h
          exact Fin.succ_injective (m + 1) h
      have hback : (Finset.univ.filter (fun j : Fin (m + 2) =>
          a.idx (j.val + 1) < a.idx j.val)).card ≤ backJumpCost a := by
        rw [card_filter_fin_eq_natRangeSum (fun j => a.idx (j + 1) < a.idx j) (m + 2)]
        unfold backJumpCost
        refine natRangeSum_le fun j _ => ?_
        split_ifs with hj
        · omega
        · exact Nat.zero_le _
      exact le_trans hinj hback

/-! ## Section 4: Computable `NP` Certificate Verifiers (`Theorems 4.2, 5.1, 6.2` Upper Bounds) -/

/-- Computable Boolean acceptance test for `RS59NFA` via Rabin–Scott subset construction. -/
def nfaAcceptsBool {Q α : Type} [Fintype Q] [DecidableEq Q] (A : RS59NFA Q α) (w : List α) : Bool :=
  (RS59NFA.subsetDFA A).acceptsBool w

/-- `nfaAcceptsBool A w = true` iff `A.accepts w`. -/
theorem nfaAcceptsBool_eq_true_iff {Q α : Type} [Fintype Q] [DecidableEq Q]
    (A : RS59NFA Q α) (w : List α) :
    nfaAcceptsBool A w = true ↔ A.accepts w := by
  unfold nfaAcceptsBool
  exact (RS59DFA.accepts_iff_acceptsBool (RS59NFA.subsetDFA A) w).symm.trans
    (RS59NFA.subsetDFA_accepts A w)

/-- Polynomial-time certificate verifier for `A_abs(w) ≤ k` given witness `a : JumpSeq w.length`. -/
def absCertBool {Q α : Type} [Fintype Q] [DecidableEq Q]
    (A : RS59NFA Q α) (k : ℕ) (w : List α) (a : JumpSeq w.length) : Bool :=
  nfaAcceptsBool A (permWord w a) && decide (jumpCostABS a ≤ k)

/-- Polynomial-time certificate verifier for `A_rev(w) ≤ k` given witness `a : JumpSeq w.length`. -/
def revCertBool {Q α : Type} [Fintype Q] [DecidableEq Q]
    (A : RS59NFA Q α) (k : ℕ) (w : List α) (a : JumpSeq w.length) : Bool :=
  nfaAcceptsBool A (permWord w a) && decide (jumpCostREV a ≤ k)

/-- Polynomial-time certificate verifier for `A_ham(w) ≤ k` given witness `a : JumpSeq w.length`. -/
def hamCertBool {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    (A : RS59NFA Q α) (k : ℕ) (w : List α) (a : JumpSeq w.length) : Bool :=
  nfaAcceptsBool A (permWord w a) && decide (jumpCostHAM w a ≤ k)

/-- Polynomial-time certificate verifier for `A_max(w) ≤ k` given witness `a : JumpSeq w.length`. -/
def maxCertBool {Q α : Type} [Fintype Q] [DecidableEq Q]
    (A : RS59NFA Q α) (k : ℕ) (w : List α) (a : JumpSeq w.length) : Bool :=
  nfaAcceptsBool A (permWord w a) && decide (jumpCostMAX a ≤ k)

/-- Polynomial reversal bound: every `a : JumpSeq n` satisfies `jumpCostREV a ≤ n`. -/
theorem jumpCostREV_le_length {n : ℕ} (a : JumpSeq n) : jumpCostREV a ≤ n := by
  unfold jumpCostREV
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- Polynomial Hamming bound: every `a : JumpSeq w.length` satisfies `jumpCostHAM w a ≤ w.length`. -/
theorem jumpCostHAM_le_length {α : Type} [DecidableEq α] (w : List α) (a : JumpSeq w.length) :
    jumpCostHAM w a ≤ w.length := by
  unfold jumpCostHAM
  rw [hammingDist_eq_card (permWord_length w a)]
  exact le_trans (Finset.card_filter_le _ _) (by simp)

/-- **Theorems 4.2, 5.1, 6.2 (`NP` Membership Upper Bounds):**
Each quantitative membership predicate (`A_sem(w) ≤ k`) reduces to existence of a polynomial-size
certificate `a : JumpSeq w.length` verified in polynomial time by `{abs,rev,ham,max}CertBool`
with effective cost clamps (`w.length^2` for `abs`, `w.length` for `rev`/`ham`).
(External `JFA`-membership `NP`-hardness lower bounds are excluded.) -/
theorem jfa_membership_np_verifiers {Q α : Type} [Fintype Q] [DecidableEq Q] [DecidableEq α]
    (A : RS59NFA Q α) (k : ℕ) (w : List α) :
    (jfaAcceptsABS A k w ↔ ∃ a : JumpSeq w.length, absCertBool A (min k (w.length ^ 2)) w a = true) ∧
    (jfaAcceptsREV A k w ↔ ∃ a : JumpSeq w.length, revCertBool A (min k w.length) w a = true) ∧
    (jfaAcceptsHAM A k w ↔ ∃ a : JumpSeq w.length, hamCertBool A (min k w.length) w a = true) ∧
    (jfaAcceptsMAX A k w ↔ ∃ a : JumpSeq w.length, maxCertBool A k w a = true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · rintro ⟨a, ha, hle⟩
      refine ⟨a, ?_⟩
      simp only [absCertBool, Bool.and_eq_true, decide_eq_true_eq, nfaAcceptsBool_eq_true_iff]
      exact ⟨ha, le_min hle (lemma4_1_jumpCostABS_le_sq a).1⟩
    · rintro ⟨a, ha⟩
      simp only [absCertBool, Bool.and_eq_true, decide_eq_true_eq, nfaAcceptsBool_eq_true_iff] at ha
      exact ⟨a, ha.1, le_trans ha.2 (Nat.min_le_left _ _)⟩
  · constructor
    · rintro ⟨a, ha, hle⟩
      refine ⟨a, ?_⟩
      simp only [revCertBool, Bool.and_eq_true, decide_eq_true_eq, nfaAcceptsBool_eq_true_iff]
      exact ⟨ha, le_min hle (jumpCostREV_le_length a)⟩
    · rintro ⟨a, ha⟩
      simp only [revCertBool, Bool.and_eq_true, decide_eq_true_eq, nfaAcceptsBool_eq_true_iff] at ha
      exact ⟨a, ha.1, le_trans ha.2 (Nat.min_le_left _ _)⟩
  · constructor
    · rintro ⟨a, ha, hle⟩
      refine ⟨a, ?_⟩
      simp only [hamCertBool, Bool.and_eq_true, decide_eq_true_eq, nfaAcceptsBool_eq_true_iff]
      exact ⟨ha, le_min hle (jumpCostHAM_le_length w a)⟩
    · rintro ⟨a, ha⟩
      simp only [hamCertBool, Bool.and_eq_true, decide_eq_true_eq, nfaAcceptsBool_eq_true_iff] at ha
      exact ⟨a, ha.1, le_trans ha.2 (Nat.min_le_left _ _)⟩
  · constructor
    · rintro ⟨a, ha, hle⟩
      exact ⟨a, by simpa [maxCertBool, nfaAcceptsBool_eq_true_iff] using ⟨ha, hle⟩⟩
    · rintro ⟨a, ha⟩
      simp only [maxCertBool, Bool.and_eq_true, decide_eq_true_eq, nfaAcceptsBool_eq_true_iff] at ha
      exact ⟨a, ha.1, ha.2⟩

end PNP.AlmagorDS25JumpingAutomataCore
