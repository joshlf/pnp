/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SeparatingWordsCyclesAndHammingTheorem
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Separating Words: Periods, Group Automata, and Robson's Parity Machines

This module formalizes separation theory for group and permutation automata together with
periodicity and alignment machinery, covering three papers (importing foundational `DFA`,
`cycleDFA`, `HasPeriod`, `IsNonperiodic`, `robson89_lemma1`, `nonperiodic_occurrences_spaced`,
`exists_prime_ne_mod_le_44_ln`, `exists_prime_avoiding_finset`, `findModDFA`, and
`desw11_s4_len11_witness` from `PNP.SeparatingWordsCyclesAndHammingTheorem`):

1. **Gimadeev–Vyalyi '10 (`doi:10.1007/978-3-642-13182-0_14`, Sections 1, 5, 8):**
   - Group and permutation automata (`groupDFA`, `IsPermDFA`, `letterPerm`, `permSepNat`,
     `sepNat_le_permSepNat`), identity obstructions (`groupDFA_not_separates_of_wordAct_eq`,
     `permDFA_not_separates_of_wordAct_eq`), and unequal-length `O(log n)` separation via
     `cycleDFA` (`permSepNat_le_of_length_ne`).
   - Algebraic obstructions: abelian / commuting automata cannot separate permutations of the
     same word (`not_separates_of_perm_of_comm`, `commGroupDFA_not_separates_of_perm`);
     exponent-`e` groups cannot separate `u^e v` from `v` (`expGroupDFA_not_separates`,
     `permDFA_not_separates_wordPow_lcm` for `e = lcm(1..n)`); dihedral groups satisfy
     `a² b² = b² a²` (`dihedralDFA_not_separates`, `dihedral_witness_0011_1100`); abelian-kernel
     bounded-exponent groups satisfy `a^e b^e = b^e a^e` (`abelianKerExpDFA_not_separates`,
     `affineSubgroup_pow_comm`); nilpotent groups of class `≤ c` satisfy Mal'cev's length-`2^c`
     Thue–Morse positive-word law (`nilpotentDFA_not_separates_malcev`).
   - Exact `L ≥ n` length lower bound for nontrivial positive-word identities in `S_n`
     (`exists_permDFA_separates_le_length_add_one`, `permSepNat_le_length_add_one`,
     `gv10_identity_length_ge_card`), the solvability threshold at `n = 5`
     (`alternatingGroup_fin5_not_isSolvable`), and the `S_4` length-`11` bridge
     (`permDFA_le4_not_separates_len11`, `permSepNat_len11_bounds`: `5 ≤ permSep ≤ 10`).
2. **Robson '96 (`doi:10.1051/ita/1996300100811`, Sections 2–5, 7, 9):**
   - Positional-parity permutation machines `M_{r,m}` (`robsonMachine`, `2m` states,
     `robsonMachine_isPermDFA`) with metabelian / solvable transition groups
     (`affineSubgroup_isSolvable`, `robsonMachine_transitionGroup_isSolvable`,
     `robsonMachine_two_not_comm`).
   - Abstract shift-invariant parity-family engine (`ShiftClosed`, `res_reduce`,
     `card_le_of_res_eq_zero`, `engine_separates`, `engine_tight`, `res_surjective_of_basis`)
     instantiated to the cyclic (`robson96_cyclic_separates`), prime-modulus
     (`robson96_prime_parity_machines_separate`), and full squarefree families
     (`sqfreeFamily`, `sqfreeChi_shiftClosed`, `sqfreeChi_surjective`,
     `robson96_sqfree_parity_machines_separate`).
   - Elementary counting proof of Lemma 6 (`card_sqfreeFamily_ge`: `l² ≤ 40 |S(l)|` for
     `l ≥ 4000`) yielding the full **Robson '96 Main Theorem** (`robson96_main_sqrt_bound`):
     every distinct equal-length binary pair of length `N` is separated by a solvable-group
     permutation automaton `M_{r,m}` with `2m ≤ 14 √N + 8000` states.
3. **Robson '89 (`doi:10.1016/0020-0190(89)90215-9`, Sections 6, 10):**
   - Mirror of Lemma 1 (`robson89_lemma1_mirror`), nonperiodic block alignment in `s^k`
     (`robson89_occurrence_in_power_aligned`), coprime window selection
     (`robson89_exists_coprime_in_window`), and full Lemma 4 `SKIP(s, k)` DFA construction
     (`robson89_lemma4_skip_core`, `robson89_lemma4_skip_dfa`).
   - `Finds` / sequential composition (`composeDFA_finds`), separation-from-finding
     (`robson89_sep_of_finds_prefix`), **Corollary 1** (`robson89_cor1_mismatch_bound`:
     `O(√((j+1) log(j+1)) + log n)` from a mismatch at `j`), Theorem 2 Case B2 prime separation
     (`robson89_exists_prime_separating_finset`), Section 3 sentinel completion existence
     (`robson89_completion_exists`), and Theorem 3's two-level nonperiodic block lemma
     (`robson89_two_level_nonperiodic`). Note: the full `O(n^{2/5} (log n)^{3/5})` synthesis
     of Robson '89 Theorems 2 and 3 (multi-part identification automaton assembly) is not
     formalized here; only the cited structural lemmas and Corollary 1 are proved.
-/

set_option autoImplicit false

namespace PNP.SeparatingWordsPeriodsAndGroupAutomataCore

open PNP.SeparatingWordsCyclesAndHammingTheorem

open scoped BigOperators

/-! ## Section 1: Group Automata and Identity Obstructions -/

/-- The action of a word `w` read left to right under a letter map `σ : α → G`: reading `a₁ ⋯ aₙ`
from a state `q` with left action `q ↦ σ a • q` yields `(σ aₙ * ⋯ * σ a₁) • q`. -/
def wordAct {α G : Type*} [Monoid G] (σ : α → G) (w : List α) : G :=
  (w.reverse.map σ).prod

/-- `wordAct` of the empty word is the identity. -/
@[simp] theorem wordAct_nil {α G : Type*} [Monoid G] (σ : α → G) : wordAct σ [] = 1 := by
  simp [wordAct]

/-- `wordAct` is an anti-homomorphism from concatenation: `act(u v) = act(v) * act(u)`. -/
theorem wordAct_append {α G : Type*} [Monoid G] (σ : α → G) (u v : List α) :
    wordAct σ (u ++ v) = wordAct σ v * wordAct σ u := by
  simp [wordAct, List.reverse_append, List.prod_append]

/-- `wordAct` of a single letter. -/
@[simp] theorem wordAct_singleton {α G : Type*} [Monoid G] (σ : α → G) (a : α) :
    wordAct σ [a] = σ a := by
  simp [wordAct]

/-- A group (or monoid) automaton: letters act on the state set `Q` through `σ : α → G` and a
`MulAction G Q`, with start state `q₀` and accepting set `F`. -/
def groupDFA {α G Q : Type*} [Monoid G] [MulAction G Q] (σ : α → G) (q₀ : Q) (F : Set Q) :
    DFA α Q where
  step q a := σ a • q
  start := q₀
  accept := F

/-- The run of a group automaton from `q` on `w` ends in `wordAct σ w • q`. -/
theorem groupDFA_evalFrom {α G Q : Type*} [Monoid G] [MulAction G Q] (σ : α → G) (q₀ : Q)
    (F : Set Q) (q : Q) (w : List α) :
    (groupDFA σ q₀ F).evalFrom q w = wordAct σ w • q := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [DFA.evalFrom_append_singleton, ih, wordAct_append, wordAct_singleton, mul_smul]
    rfl

/-- **Identity obstruction:** if `w` and `x` act identically under `σ`, then no automaton driven
by `σ` (any action, start state, or accepting set) separates them. -/
theorem groupDFA_not_separates_of_wordAct_eq {α G Q : Type*} [Monoid G] [MulAction G Q]
    (σ : α → G) (q₀ : Q) (F : Set Q) {w x : List α} (h : wordAct σ w = wordAct σ x) :
    ¬ Separates (groupDFA σ q₀ F) w x := by
  intro hs
  apply eval_ne_of_separates hs
  simp only [DFA.eval, groupDFA_evalFrom, h]

/-- A `DFA` is a *permutation automaton* when every letter acts bijectively on the states. -/
def IsPermDFA {α Q : Type*} (M : DFA α Q) : Prop :=
  ∀ a : α, Function.Bijective (fun q => M.step q a)

/-- The letter permutations of a permutation automaton. -/
noncomputable def letterPerm {α Q : Type*} (M : DFA α Q) (hM : IsPermDFA M) (a : α) :
    Equiv.Perm Q :=
  Equiv.ofBijective _ (hM a)

/-- A permutation automaton runs as the group automaton of its letter permutations. -/
theorem permDFA_evalFrom {α Q : Type*} (M : DFA α Q) (hM : IsPermDFA M) (q : Q) (w : List α) :
    M.evalFrom q w = wordAct (letterPerm M hM) w q := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w a ih =>
    rw [DFA.evalFrom_append_singleton, ih, wordAct_append, wordAct_singleton,
      Equiv.Perm.mul_apply]
    rfl

/-- **Identity obstruction for permutation automata:** if the letter permutations of `M` give
`w` and `x` the same action, then `M` does not separate `w` and `x`. -/
theorem permDFA_not_separates_of_wordAct_eq {α Q : Type*} (M : DFA α Q) (hM : IsPermDFA M)
    {w x : List α} (h : wordAct (letterPerm M hM) w = wordAct (letterPerm M hM) x) :
    ¬ Separates M w x := by
  intro hs
  apply eval_ne_of_separates hs
  simp only [DFA.eval, permDFA_evalFrom M hM, h]

/-- Runs of an automaton whose letter transitions pairwise commute depend only on the multiset
of letters: permuted words reach the same state from every start state. -/
theorem evalFrom_eq_of_perm_of_comm {α Q : Type*} (M : DFA α Q)
    (hcomm : ∀ (a b : α) (q : Q), M.step (M.step q a) b = M.step (M.step q b) a)
    {w x : List α} (h : w.Perm x) : ∀ q : Q, M.evalFrom q w = M.evalFrom q x := by
  induction h with
  | nil => intro q; rfl
  | cons a _ ih => intro q; exact ih (M.step q a)
  | swap a b l =>
    intro q
    change M.evalFrom (M.step (M.step q b) a) l = M.evalFrom (M.step (M.step q a) b) l
    rw [hcomm]
  | trans _ _ ih₁ ih₂ => intro q; exact (ih₁ q).trans (ih₂ q)

/-- **Abelian obstruction (Gimadeev–Vyalyi '10):** an automaton whose letter transitions commute
(in particular any automaton over an abelian transition group) cannot separate two words with the
same Parikh vector (i.e. two words that are permutations of each other). -/
theorem not_separates_of_perm_of_comm {α Q : Type*} (M : DFA α Q)
    (hcomm : ∀ (a b : α) (q : Q), M.step (M.step q a) b = M.step (M.step q b) a)
    {w x : List α} (h : w.Perm x) : ¬ Separates M w x := by
  intro hs
  exact eval_ne_of_separates hs (evalFrom_eq_of_perm_of_comm M hcomm h M.start)

/-- Abelian obstruction for group automata over a commutative monoid. -/
theorem commGroupDFA_not_separates_of_perm {α G Q : Type*} [CommMonoid G] [MulAction G Q]
    (σ : α → G) (q₀ : Q) (F : Set Q) {w x : List α} (h : w.Perm x) :
    ¬ Separates (groupDFA σ q₀ F) w x := by
  apply groupDFA_not_separates_of_wordAct_eq
  exact (((List.reverse_perm w).trans (h.trans (List.reverse_perm x).symm)).map σ).prod_eq

/-- The `e`-fold concatenation `u^e`. -/
def wordPow {α : Type*} (u : List α) (e : ℕ) : List α :=
  (List.replicate e u).flatten

/-- `wordAct` of a power is the power of `wordAct`. -/
theorem wordAct_wordPow {α G : Type*} [Monoid G] (σ : α → G) (u : List α) (e : ℕ) :
    wordAct σ (wordPow u e) = wordAct σ u ^ e := by
  induction e with
  | zero => simp [wordPow]
  | succ e ih =>
    have h : wordPow u (e + 1) = u ++ wordPow u e := by
      simp [wordPow, List.replicate_succ, List.flatten_cons]
    rw [h, wordAct_append, ih, pow_succ]

/-- **Bounded-exponent obstruction (Gimadeev–Vyalyi '10):** if every element of `G` satisfies
`g ^ e = 1`, no `G`-automaton separates `u^e v` from `v`. -/
theorem expGroupDFA_not_separates {α G Q : Type*} [Monoid G] [MulAction G Q] (σ : α → G)
    (q₀ : Q) (F : Set Q) {e : ℕ} (he : ∀ g : G, g ^ e = 1) (u v : List α) :
    ¬ Separates (groupDFA σ q₀ F) (wordPow u e ++ v) v := by
  apply groupDFA_not_separates_of_wordAct_eq
  rw [wordAct_append, wordAct_wordPow, he, mul_one]

/-- `lcm(1, …, n)` as a `Finset.lcm`. -/
def lcmUpTo (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).lcm id

/-- Every permutation of an `n`-element set satisfies `g ^ lcm(1..n) = 1` (its order is the lcm of
its cycle lengths, each at most `n`). -/
theorem perm_pow_lcmUpTo {Q : Type*} [Fintype Q] [DecidableEq Q] (g : Equiv.Perm Q) :
    g ^ lcmUpTo (Fintype.card Q) = 1 := by
  rw [← orderOf_dvd_iff_pow_eq_one, ← Equiv.Perm.lcm_cycleType]
  apply Multiset.lcm_dvd.mpr
  intro b hb
  have h2 : 2 ≤ b := Equiv.Perm.two_le_of_mem_cycleType hb
  have hle : b ≤ Fintype.card Q :=
    (Equiv.Perm.le_card_support_of_mem_cycleType hb).trans (Finset.card_le_univ _)
  exact Finset.dvd_lcm (s := Finset.Icc 1 (Fintype.card Q)) (f := id)
    (Finset.mem_Icc.mpr ⟨by omega, hle⟩)

/-- **Permutation-automaton exponent obstruction:** no permutation automaton with `n` states
separates `u^{lcm(1..n)} v` from `v`, for any words `u, v`. -/
theorem permDFA_not_separates_wordPow_lcm {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) (hM : IsPermDFA M) (u v : List α) :
    ¬ Separates M (wordPow u (lcmUpTo (Fintype.card Q)) ++ v) v := by
  apply permDFA_not_separates_of_wordAct_eq M hM
  rw [wordAct_append, wordAct_wordPow, perm_pow_lcmUpTo, mul_one]

/-- Every square in a dihedral group is a rotation. -/
theorem dihedral_sq_eq_r {n : ℕ} (a : DihedralGroup n) : ∃ k : ZMod n, a ^ 2 = DihedralGroup.r k := by
  rcases a with i | i
  · exact ⟨i + i, by rw [sq, DihedralGroup.r_mul_r]⟩
  · exact ⟨0, by rw [sq, DihedralGroup.sr_mul_sr, sub_self]⟩

/-- **Dihedral identity:** in every dihedral group, squares commute: `a² b² = b² a²`. -/
theorem dihedral_sq_comm {n : ℕ} (a b : DihedralGroup n) : a ^ 2 * b ^ 2 = b ^ 2 * a ^ 2 := by
  obtain ⟨i, hi⟩ := dihedral_sq_eq_r a
  obtain ⟨j, hj⟩ := dihedral_sq_eq_r b
  rw [hi, hj, DihedralGroup.r_mul_r, DihedralGroup.r_mul_r, add_comm]

/-- **Dihedral obstruction (Gimadeev–Vyalyi '10):** no automaton over a dihedral transition group
(any `n`, any action, start state, accepting set) separates `u u v v` from `v v u u`. -/
theorem dihedralDFA_not_separates {α Q : Type*} {n : ℕ} [MulAction (DihedralGroup n) Q]
    (σ : α → DihedralGroup n) (q₀ : Q) (F : Set Q) (u v : List α) :
    ¬ Separates (groupDFA σ q₀ F) (u ++ u ++ v ++ v) (v ++ v ++ u ++ u) := by
  apply groupDFA_not_separates_of_wordAct_eq
  simp only [wordAct_append]
  have h := dihedral_sq_comm (wordAct σ v) (wordAct σ u)
  simp only [sq] at h
  simpa only [mul_assoc] using h

/-- Concrete dihedral witness: `0011 ≠ 1100`, yet no dihedral-group automaton separates them,
while (by the abelian obstruction) no abelian automaton does either. -/
theorem dihedral_witness_0011_1100 {Q : Type*} {n : ℕ} [MulAction (DihedralGroup n) Q]
    (σ : Bool → DihedralGroup n) (q₀ : Q) (F : Set Q) :
    [false, false, true, true] ≠ [true, true, false, false] ∧
      ¬ Separates (groupDFA σ q₀ F) [false, false, true, true] [true, true, false, false] :=
  ⟨by decide, dihedralDFA_not_separates σ q₀ F [false] [true]⟩

/-- Folding letter permutations transported along an embedding `e : Q ↪ Fin 4` tracks the run of
the original permutation automaton. -/
private theorem foldl_viaEmbedding {Q : Type*} [Fintype Q] (M : DFA Bool Q) (hM : IsPermDFA M)
    (e : Q ↪ Fin 4) (w : List Bool) (q : Q) :
    w.foldl (fun s b => (letterPerm M hM b).viaFintypeEmbedding e s) (e q) = e (M.evalFrom q w) := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    simp only [List.foldl_cons, Equiv.Perm.viaFintypeEmbedding_apply_image]
    exact ih _

/-- **Bridge to the `DESW '11` length-`11` `S_4` witness:** no permutation automaton with at most
`4` states separates `00000011011` from `11011000000`. -/
theorem permDFA_le4_not_separates_len11 {Q : Type*} [Fintype Q] (M : DFA Bool Q) (hM : IsPermDFA M)
    (hQ : Fintype.card Q ≤ 4) :
    ¬ Separates M [false, false, false, false, false, false, true, true, false, true, true]
      [true, true, false, true, true, false, false, false, false, false, false] := by
  intro hs
  obtain ⟨e⟩ : Nonempty (Q ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by simpa using hQ)
  have hw := (desw11_s4_len11_witness).2.2.2
    (fun b => (letterPerm M hM b).viaFintypeEmbedding e)
  have h := hw.2 (e M.start)
  rw [foldl_viaEmbedding, foldl_viaEmbedding] at h
  exact eval_ne_of_separates hs (e.injective h)

/-! ## Section 2: Positional Parities and Robson's Permutation Machines `M_{x,m}` -/

/-- Every element of `ZMod 2` is `0` or `1`. -/
theorem zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  revert z; decide

/-- Characteristic two: `z + z = 0` in `ZMod 2`. -/
theorem zmod2_add_self (z : ZMod 2) : z + z = 0 := by
  revert z; decide

/-- Positional parity of a binary word: `par P u = Σ_{i < |u|, uᵢ = 1} P i` in `ZMod 2`. -/
def par : (ℕ → ZMod 2) → List Bool → ZMod 2
  | _, [] => 0
  | P, b :: u => (if b then P 0 else 0) + par (fun i => P (i + 1)) u

/-- `par` of the empty word. -/
@[simp] theorem par_nil (P : ℕ → ZMod 2) : par P [] = 0 := rfl

/-- Unfolding `par` on a cons. -/
theorem par_cons (P : ℕ → ZMod 2) (b : Bool) (u : List Bool) :
    par P (b :: u) = (if b then P 0 else 0) + par (fun i => P (i + 1)) u := rfl

/-- `par` of a concatenation: the second block is read with positions shifted by `|u|`. -/
theorem par_append (P : ℕ → ZMod 2) (u v : List Bool) :
    par P (u ++ v) = par P u + par (fun i => P (i + u.length)) v := by
  induction u generalizing P with
  | nil => simp
  | cons b u ih =>
    rw [List.cons_append, par_cons, par_cons, ih, add_assoc, List.length_cons]
    simp only [Nat.add_assoc]

/-- An all-`0` word has parity `0`. -/
@[simp] theorem par_replicate_false (P : ℕ → ZMod 2) (k : ℕ) :
    par P (List.replicate k false) = 0 := by
  induction k generalizing P with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, par_cons, ih]; simp

/-- `par` of the one-letter word `1`. -/
@[simp] theorem par_singleton_true (P : ℕ → ZMod 2) : par P [true] = P 0 := by
  simp [par_cons]

/-- Prefixing `k` zeros shifts positions by `k`. -/
theorem par_replicate_false_append (P : ℕ → ZMod 2) (k : ℕ) (v : List Bool) :
    par P (List.replicate k false ++ v) = par (fun i => P (i + k)) v := by
  rw [par_append]; simp

/-- Appending zeros does not change `par`. -/
@[simp] theorem par_append_replicate_false (P : ℕ → ZMod 2) (u : List Bool) (k : ℕ) :
    par P (u ++ List.replicate k false) = par P u := by
  rw [par_append]; simp

/-- Selecting a sum through a bit distributes over the sum. -/
private theorem ite_add_zmod2 (b : Bool) (x y : ZMod 2) :
    (if b = true then x + y else 0) = (if b = true then x else 0) + (if b = true then y else 0) := by
  cases b <;> simp

/-- `par` is additive in the position weight. -/
theorem par_add (P R : ℕ → ZMod 2) (u : List Bool) :
    par (fun i => P i + R i) u = par P u + par R u := by
  induction u generalizing P R with
  | nil => simp
  | cons b u ih =>
    simp only [par_cons, ih]
    rw [ite_add_zmod2]
    ring

/-- `par` of the zero weight vanishes. -/
@[simp] theorem par_zero (u : List Bool) : par (fun _ => 0) u = 0 := by
  induction u with
  | nil => rfl
  | cons b u ih => simp [par_cons, ih]

/-- `par` commutes with finite sums of weights. -/
theorem par_sum {ι : Type*} (T : Finset ι) (f : ι → ℕ → ZMod 2) (u : List Bool) :
    par (fun i => ∑ t ∈ T, f t i) u = ∑ t ∈ T, par (f t) u := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    simp only [Finset.sum_insert ha]
    rw [par_add, ih]

/-- Selecting a weight through `xor` of two bits is additive in `ZMod 2`. -/
private theorem ite_xor_zmod2 (a b : Bool) (p : ZMod 2) :
    (if (a ^^ b) then p else 0) = (if a then p else 0) + (if b then p else 0) := by
  cases a <;> cases b <;> simp [zmod2_add_self]

/-- **Robson '96 Lemma 1 (linearity):** for equal-length words, the parity of the bitwise `xor` is
the sum of the parities. -/
theorem par_zipWith_xor (P : ℕ → ZMod 2) (u v : List Bool) (h : u.length = v.length) :
    par P (List.zipWith xor u v) = par P u + par P v := by
  induction u generalizing P v with
  | nil => cases v with
    | nil => simp
    | cons _ _ => simp at h
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v =>
      rw [List.zipWith_cons_cons, par_cons, par_cons, par_cons, ih _ v (by simpa using h),
        ite_xor_zmod2]
      ring

/-- The weight of the residue class `r (mod m)`: `resClass m r i = 1` iff `i ≡ r (mod m)`. -/
def resClass (m r i : ℕ) : ZMod 2 :=
  if i % m = r % m then 1 else 0

/-- Shifting the position by a multiple-reduced offset does not change `resClass`. -/
theorem resClass_mod_add (m r a i : ℕ) : resClass m r (a % m + i) = resClass m r (a + i) := by
  simp only [resClass, Nat.mod_add_mod]

/-- **Robson's machine `M_{r,m}` (Robson '96 §2.2):** `2m` states `(c, p)` with `c ∈ Fin m`
counting input length mod `m` and `p ∈ ZMod 2` the parity of `1`s read at positions `≡ r (mod m)`;
it accepts iff `p = 1`. Both letters act as permutations of the states. -/
def robsonMachine (m : ℕ) (hm : 0 < m) (r : ℕ) : DFA Bool (Fin m × ZMod 2) where
  step s b := (⟨(s.1.val + 1) % m, Nat.mod_lt _ hm⟩,
    s.2 + (if b = true ∧ s.1.val = r % m then 1 else 0))
  start := (⟨0, hm⟩, 0)
  accept := {s | s.2 = 1}

/-- The run of `M_{r,m}` from `(c, z)` on `u` ends at `((c + |u|) mod m, z + Σ …)`. -/
theorem robsonMachine_evalFrom (m : ℕ) (hm : 0 < m) (r : ℕ) (c : Fin m) (z : ZMod 2)
    (u : List Bool) :
    (robsonMachine m hm r).evalFrom (c, z) u =
      (⟨(c.val + u.length) % m, Nat.mod_lt _ hm⟩, z + par (fun i => resClass m r (c.val + i)) u) := by
  induction u generalizing c z with
  | nil =>
    refine Prod.ext (Fin.ext ?_) ?_
    · simp [Nat.mod_eq_of_lt c.isLt]
    · simp
  | cons b u ih =>
    change (robsonMachine m hm r).evalFrom ((robsonMachine m hm r).step (c, z) b) u = _
    rw [show (robsonMachine m hm r).step (c, z) b = (⟨(c.val + 1) % m, Nat.mod_lt _ hm⟩,
      z + (if b = true ∧ c.val = r % m then 1 else 0)) from rfl, ih]
    refine Prod.ext (Fin.ext ?_) ?_
    · simp only [List.length_cons, Nat.mod_add_mod]
      congr 1; omega
    · simp only [par_cons, resClass_mod_add]
      have hc : c.val % m = c.val := Nat.mod_eq_of_lt c.isLt
      have hpar : (fun i => resClass m r (c.val + 1 + i)) = (fun i => resClass m r (c.val + (i + 1))) := by
        funext i; congr 1; omega
      rw [hpar, add_assoc]
      congr 2
      cases b <;> simp [resClass, hc]

/-- **Acceptance criterion of `M_{r,m}`:** it accepts `u` iff `u` has an odd number of `1`s at
positions `≡ r (mod m)`. -/
theorem robsonMachine_mem_accepts (m : ℕ) (hm : 0 < m) (r : ℕ) (u : List Bool) :
    u ∈ (robsonMachine m hm r).accepts ↔ par (resClass m r) u = 1 := by
  rw [DFA.mem_accepts]
  change (robsonMachine m hm r).evalFrom (⟨0, hm⟩, 0) u ∈ {s : Fin m × ZMod 2 | s.2 = 1} ↔ _
  rw [robsonMachine_evalFrom]
  simp

/-- `M_{r,m}` separates any two words whose `r (mod m)` parities differ. -/
theorem robsonMachine_separates_of_par_ne (m : ℕ) (hm : 0 < m) (r : ℕ) {w x : List Bool}
    (h : par (resClass m r) w ≠ par (resClass m r) x) : Separates (robsonMachine m hm r) w x := by
  unfold Separates
  rw [robsonMachine_mem_accepts, robsonMachine_mem_accepts]
  rcases zmod2_cases (par (resClass m r) w) with hw | hw <;>
    rcases zmod2_cases (par (resClass m r) x) with hx | hx
  · exact absurd (hw.trans hx.symm) h
  · right; exact ⟨hx, by rw [hw]; decide⟩
  · left; exact ⟨hw, by rw [hx]; decide⟩
  · exact absurd (hw.trans hx.symm) h

/-- `M_{r,m}` is a permutation automaton: both letters act bijectively on its `2m` states. -/
theorem robsonMachine_isPermDFA (m : ℕ) (hm : 0 < m) (r : ℕ) : IsPermDFA (robsonMachine m hm r) := by
  intro b
  rw [← Finite.injective_iff_bijective]
  rintro ⟨c, z⟩ ⟨c', z'⟩ h
  simp only [robsonMachine, Prod.mk.injEq, Fin.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have hcc : c = c' := by
    have hmod : c.val ≡ c'.val [MOD m] := Nat.ModEq.add_right_cancel' 1 h1
    exact Fin.ext (by
      rw [Nat.ModEq, Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt c'.isLt] at hmod; exact hmod)
  subst hcc
  rw [add_left_inj] at h2
  rw [h2]

/-- `M_{r,m}` has exactly `2m` states. -/
theorem card_robsonMachine_states (m : ℕ) : Fintype.card (Fin m × ZMod 2) = 2 * m := by
  simp [Fintype.card_prod, ZMod.card, mul_comm]

/-! ## Section 3: Robson's Shift-Invariant Parity-Family Engine (Robson '96 §2.4–2.6) -/

/-- The result vector `res(u)` of a word under a finite family of position weights `χ`. -/
def res {ι : Type*} (χ : ι → ℕ → ZMod 2) (u : List Bool) : ι → ZMod 2 :=
  fun s => par (χ s) u

/-- Shift-invariance of a weight family: every shifted weight `i ↦ χ s (i + 1)` is a finite
`ZMod 2`-combination of the family. -/
def ShiftClosed {ι : Type*} (χ : ι → ℕ → ZMod 2) : Prop :=
  ∀ s : ι, ∃ T : Finset ι, ∀ i : ℕ, χ s (i + 1) = ∑ t ∈ T, χ t i

/-- **Robson '96 Lemma 3 (one step):** for a shift-closed family, if `v ≡ ε` then `0v ≡ ε`. -/
theorem res_false_cons {ι : Type*} {χ : ι → ℕ → ZMod 2} (hχ : ShiftClosed χ) {v : List Bool}
    (hv : res χ v = 0) : res χ (false :: v) = 0 := by
  funext s
  obtain ⟨T, hT⟩ := hχ s
  simp only [res, par_cons, Bool.false_eq_true, ite_false, zero_add, Pi.zero_apply]
  rw [show (fun i => χ s (i + 1)) = fun i => ∑ t ∈ T, χ t i from funext hT, par_sum]
  exact Finset.sum_eq_zero fun t _ => congrFun hv t

/-- **Robson '96 Lemma 3:** for a shift-closed family, every word `0^k v` with `v ≡ ε` is `≡ ε`. -/
theorem res_replicate_false_append {ι : Type*} {χ : ι → ℕ → ZMod 2} (hχ : ShiftClosed χ)
    {v : List Bool} (hv : res χ v = 0) (k : ℕ) : res χ (List.replicate k false ++ v) = 0 := by
  induction k with
  | zero => simpa using hv
  | succ k ih => rw [List.replicate_succ, List.cons_append]; exact res_false_cons hχ ih

/-- Appending zeros does not change the result vector. -/
@[simp] theorem res_append_replicate_false {ι : Type*} (χ : ι → ℕ → ZMod 2) (u : List Bool)
    (k : ℕ) : res χ (u ++ List.replicate k false) = res χ u := by
  funext s; simp [res]

/-- Appending a single `0` does not change the result vector. -/
@[simp] theorem res_append_false {ι : Type*} (χ : ι → ℕ → ZMod 2) (u : List Bool) :
    res χ (u ++ [false]) = res χ u := by
  simpa using res_append_replicate_false χ u 1

/-- **Robson '96 Lemma 1:** `res(u ⊕ v) = res(u) + res(v)` for equal-length words. -/
theorem res_zipWith_xor {ι : Type*} (χ : ι → ℕ → ZMod 2) {u v : List Bool}
    (h : u.length = v.length) : res χ (List.zipWith xor u v) = res χ u + res χ v := by
  funext s; simp [res, par_zipWith_xor _ _ _ h]

/-- **Robson '96 Lemma 4 (reduction):** given a word `D₀ 1 ≡ ε` for a shift-closed family, every
word is equivalent to some word of length exactly `|D₀|`. -/
theorem res_reduce {ι : Type*} {χ : ι → ℕ → ZMod 2} (hχ : ShiftClosed χ) {D₀ : List Bool}
    (hD : res χ (D₀ ++ [true]) = 0) :
    ∀ n : ℕ, ∀ u : List Bool, u.length = n → ∃ u' : List Bool, u'.length = D₀.length ∧ res χ u' = res χ u := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu
    by_cases hsmall : n ≤ D₀.length
    · exact ⟨u ++ List.replicate (D₀.length - n) false, by simp; omega, by simp⟩
    · rcases List.eq_nil_or_concat u with rfl | ⟨u₀, b, rfl⟩
      · simp at hu; omega
      · rw [List.concat_eq_append] at hu ⊢
        have hu₀ : u₀.length = n - 1 := by simp at hu; omega
        cases b with
        | false =>
          obtain ⟨u', h1, h2⟩ := ih (n - 1) (by omega) u₀ hu₀
          exact ⟨u', h1, by rw [h2, res_append_false]⟩
        | true =>
          let z₀ := List.replicate (u₀.length - D₀.length) false ++ D₀
          have hz₀ : u₀.length = z₀.length := by simp [z₀]; omega
          have hz : res χ (z₀ ++ [true]) = 0 := by
            simp only [z₀, List.append_assoc]
            exact res_replicate_false_append hχ hD _
          have hxor : List.zipWith xor (u₀ ++ [true]) (z₀ ++ [true]) =
              List.zipWith xor u₀ z₀ ++ [false] := by
            rw [List.zipWith_append hz₀]; rfl
          have hlen : (List.zipWith xor u₀ z₀).length = n - 1 := by
            simp [List.length_zipWith, ← hz₀, hu₀]
          obtain ⟨u', h1, h2⟩ := ih (n - 1) (by omega) _ hlen
          refine ⟨u', h1, ?_⟩
          have key := res_zipWith_xor χ (u := u₀ ++ [true]) (v := z₀ ++ [true]) (by simp [hz₀])
          rw [hxor, res_append_false, hz, add_zero] at key
          rw [h2, key]

/-- **Robson '96 Lemmas 2+4+5 (rank bound):** if the family is shift-closed and its result map
is surjective onto `ι → ZMod 2` (`2^{|ι|}` classes), then every nonzero word `D₀ 1 ≡ ε` has
`|D₀| ≥ |ι|`, i.e. the shortest nontrivial word equivalent to `ε` has length `> |ι|`. -/
theorem card_le_of_res_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ι → ℕ → ZMod 2}
    (hχ : ShiftClosed χ) (hsurj : Function.Surjective (res χ)) {D₀ : List Bool}
    (hD : res χ (D₀ ++ [true]) = 0) : Fintype.card ι ≤ D₀.length := by
  let f : List.Vector Bool D₀.length → (ι → ZMod 2) := fun v => res χ v.toList
  have hf : Function.Surjective f := by
    intro y
    obtain ⟨u, rfl⟩ := hsurj y
    obtain ⟨u', h1, h2⟩ := res_reduce hχ hD u.length u rfl
    exact ⟨⟨u', h1⟩, h2⟩
  have hcard := Fintype.card_le_of_surjective f hf
  simp only [Fintype.card_fun, ZMod.card, card_vector, Fintype.card_bool] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num)).mp hcard

/-- A word equivalent to `ε` that is not all zeros is longer than `|ι|`. -/
theorem card_lt_length_of_res_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {χ : ι → ℕ → ZMod 2} (hχ : ShiftClosed χ) (hsurj : Function.Surjective (res χ))
    (d : List Bool) (hd : res χ d = 0) (hne : d ≠ List.replicate d.length false) :
    Fintype.card ι < d.length := by
  induction d using List.reverseRecOn with
  | nil => simp at hne
  | append_singleton d₀ b ih =>
    cases b with
    | true =>
      have := card_le_of_res_eq_zero hχ hsurj hd
      simp; omega
    | false =>
      rw [res_append_false] at hd
      have hne₀ : d₀ ≠ List.replicate d₀.length false := by
        intro h; apply hne; rw [h]; simp [List.replicate_succ']
      have := ih hd hne₀
      simp; omega

/-- If the bitwise `xor` of two equal-length words is all zeros, the words are equal. -/
theorem eq_of_zipWith_xor_eq_replicate : ∀ (u v : List Bool), u.length = v.length →
    List.zipWith xor u v = List.replicate u.length false → u = v
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: u, b :: v, h, hz => by
    simp only [List.zipWith_cons_cons, List.length_cons, List.replicate_succ, List.cons.injEq] at hz
    have hab : a = b := by cases a <;> cases b <;> simp_all
    rw [hab, eq_of_zipWith_xor_eq_replicate u v (by simpa using h) hz.2]

/-- **Robson '96 §2.6 conclusion (abstract engine):** for a shift-closed family of position
weights whose result map is surjective, any two distinct words of the same length `N ≤ |ι|` are
separated by some member of the family. -/
theorem engine_separates {ι : Type*} [Fintype ι] [DecidableEq ι] {χ : ι → ℕ → ZMod 2}
    (hχ : ShiftClosed χ) (hsurj : Function.Surjective (res χ)) {w x : List Bool}
    (hlen : w.length = x.length) (hN : w.length ≤ Fintype.card ι) (hne : w ≠ x) :
    ∃ s : ι, par (χ s) w ≠ par (χ s) x := by
  by_contra hall
  push Not at hall
  have hres : res χ (List.zipWith xor w x) = 0 := by
    rw [res_zipWith_xor χ hlen]; funext s; simp [res, hall s, zmod2_add_self]
  have hdlen : (List.zipWith xor w x).length = w.length := by simp [hlen]
  by_cases hz : List.zipWith xor w x = List.replicate (List.zipWith xor w x).length false
  · rw [hdlen] at hz
    exact hne (eq_of_zipWith_xor_eq_replicate w x hlen hz)
  · have := card_lt_length_of_res_eq_zero hχ hsurj _ hres hz
    omega

/-- **Tightness of the engine:** for *any* finite weight family there are two distinct words of
length `|ι| + 1` with the same result vector, so `N ≤ |ι|` in `engine_separates` is optimal. -/
theorem engine_tight {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → ℕ → ZMod 2) :
    ∃ w x : List Bool, w ≠ x ∧ w.length = Fintype.card ι + 1 ∧ x.length = Fintype.card ι + 1 ∧
      ∀ s : ι, par (χ s) w = par (χ s) x := by
  let f : List.Vector Bool (Fintype.card ι + 1) → (ι → ZMod 2) := fun v => res χ v.toList
  have hlt : Fintype.card (ι → ZMod 2) < Fintype.card (List.Vector Bool (Fintype.card ι + 1)) := by
    simp only [Fintype.card_fun, ZMod.card, card_vector, Fintype.card_bool]
    exact Nat.pow_lt_pow_right (by norm_num) (by omega)
  obtain ⟨v, v', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  refine ⟨v.toList, v'.toList, fun h => hne (List.Vector.eq _ _ h), v.toList_length,
    v'.toList_length, fun s => congrFun heq s⟩

/-- Padding-and-`xor` shows the set of achievable result vectors is closed under addition. -/
private theorem res_add_achievable {ι : Type*} (χ : ι → ℕ → ZMod 2) (u v : List Bool) :
    ∃ t : List Bool, res χ t = res χ u + res χ v := by
  let u' := u ++ List.replicate (v.length - u.length) false
  let v' := v ++ List.replicate (u.length - v.length) false
  have hl : u'.length = v'.length := by simp [u', v']; omega
  refine ⟨List.zipWith xor u' v', ?_⟩
  rw [res_zipWith_xor χ hl]
  simp [u', v']

/-- **Robson '96 Lemma 2 (abstract form):** if each unit vector `e_s` is a result vector, then
the result map is surjective, so there are exactly `2^{|ι|}` classes. -/
theorem res_surjective_of_basis {ι : Type*} [Fintype ι] [DecidableEq ι] (χ : ι → ℕ → ZMod 2)
    (hb : ∀ s : ι, ∃ u : List Bool, res χ u = Pi.single s 1) : Function.Surjective (res χ) := by
  have hT : ∀ T : Finset ι, ∃ u : List Bool, res χ u = ∑ s ∈ T, Pi.single s 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨[], by funext s; simp [res]⟩
    | insert a T ha ih =>
      obtain ⟨u, hu⟩ := ih
      obtain ⟨v, hv⟩ := hb a
      obtain ⟨t, ht⟩ := res_add_achievable χ v u
      exact ⟨t, by rw [ht, hu, hv, Finset.sum_insert ha]⟩
  intro y
  obtain ⟨u, hu⟩ := hT (Finset.univ.filter fun s => y s = 1)
  refine ⟨u, ?_⟩
  rw [hu]
  funext t
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rcases zmod2_cases (y t) with h | h <;> simp [h]

/-! ## Section 4: Instantiations — Cyclic and Prime-Modulus Families of `M_{x,m}` -/

/-- Successor modulo `p`: either it increments the residue, or it wraps around to `0`. -/
private theorem succ_mod_cases (i p : ℕ) (hp : 0 < p) :
    ((i + 1) % p = i % p + 1 ∧ i % p + 1 < p) ∨ ((i + 1) % p = 0 ∧ i % p + 1 = p) := by
  have hlt := Nat.mod_lt i hp
  have h : (i % p + 1) % p = (i + 1) % p := Nat.mod_add_mod i p 1
  rcases Nat.lt_or_ge (i % p + 1) p with h1 | h1
  · left; rw [← h, Nat.mod_eq_of_lt h1]; exact ⟨rfl, h1⟩
  · right
    have he : i % p + 1 = p := by omega
    rw [← h, he, Nat.mod_self]; exact ⟨rfl, rfl⟩

/-- The predecessor residue `(j - 1) mod m`, computed as `(j + m - 1) mod m`. -/
private theorem pred_mod_eq (j m : ℕ) (hj : j < m) :
    (j + m - 1) % m = if j = 0 then m - 1 else j - 1 := by
  split_ifs with h
  · subst h; rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show j + m - 1 = (j - 1) + m by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

/-- The full cyclic family `{resClass m r : r < m}` (all residues mod `m`) is shift-closed. -/
theorem cyclicChi_shiftClosed (m : ℕ) (hm : 0 < m) :
    ShiftClosed (fun j : Fin m => resClass m j.val) := by
  intro j
  refine ⟨{⟨(j.val + m - 1) % m, Nat.mod_lt _ hm⟩}, fun i => ?_⟩
  rw [Finset.sum_singleton]
  simp only [resClass, Nat.mod_mod, Nat.mod_eq_of_lt j.isLt]
  rw [pred_mod_eq j.val m j.isLt]
  have hj := j.isLt
  have ha := Nat.mod_lt i hm
  rcases succ_mod_cases i m hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;>
    generalize i % m = a at * <;> split_ifs <;> first | rfl | omega

/-- The word `0^j 1` has result vector `e_j` for the cyclic family. -/
theorem cyclicChi_basis (m : ℕ) (j : Fin m) :
    res (fun j : Fin m => resClass m j.val) (List.replicate j.val false ++ [true]) = Pi.single j 1 := by
  funext t
  simp only [res, par_replicate_false_append, par_singleton_true, zero_add, resClass,
    Nat.mod_eq_of_lt j.isLt, Nat.mod_eq_of_lt t.isLt, Pi.single_apply]
  by_cases h : t = j
  · subst h; simp
  · have h' : j.val ≠ t.val := fun h' => h (Fin.ext h'.symm)
    simp [h, h']

/-- **Cyclic-family separation:** two distinct words of the same length `N ≤ m` are separated by
one of Robson's permutation machines `M_{r,m}` (`r < m`), which has `2m` states. -/
theorem robson96_cyclic_separates {m : ℕ} (hm : 0 < m) {w x : List Bool}
    (hlen : w.length = x.length) (hN : w.length ≤ m) (hne : w ≠ x) :
    ∃ r < m, Separates (robsonMachine m hm r) w x := by
  obtain ⟨s, hs⟩ := engine_separates (cyclicChi_shiftClosed m hm)
    (res_surjective_of_basis _ fun j => ⟨_, cyclicChi_basis m j⟩) hlen (by simpa using hN) hne
  exact ⟨s.val, s.isLt, robsonMachine_separates_of_par_ne m hm s.val hs⟩

/-- Index pairs `(x, p)` of the prime-modulus family: `p ≤ l` prime and `1 ≤ x < p`. -/
def primeFamily (l : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (l + 1) ×ˢ Finset.range (l + 1)).filter fun xp => xp.2.Prime ∧ 1 ≤ xp.1 ∧ xp.1 < xp.2

/-- Membership in the prime-modulus family. -/
theorem mem_primeFamily {l : ℕ} {xp : ℕ × ℕ} :
    xp ∈ primeFamily l ↔ xp.2.Prime ∧ 1 ≤ xp.1 ∧ xp.1 < xp.2 ∧ xp.2 ≤ l := by
  simp only [primeFamily, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, hp, h3, h4⟩; exact ⟨hp, h3, h4, by omega⟩
  · rintro ⟨hp, h3, h4, h5⟩; exact ⟨⟨by omega, by omega⟩, hp, h3, h4⟩

/-- The prime-modulus weight family: `none` is the all-positions weight (machine `M_{0,1}`), and
`(x, p)` is the residue class `x (mod p)` (machine `M_{x,p}`). -/
def primeChi (l : ℕ) : Option (primeFamily l) → ℕ → ZMod 2
  | none => resClass 1 0
  | some a => resClass a.1.2 a.1.1

/-- Within one prime `p`, the nonzero residue classes sum to the indicator of `i ≢ 0 (mod p)`. -/
private theorem primeFamily_fiber_sum {l p : ℕ} (hp : p.Prime) (hpl : p ≤ l) (i : ℕ) :
    (∑ a : primeFamily l, if a.1.2 = p then resClass a.1.2 a.1.1 i else 0) =
      if i % p = 0 then 0 else 1 := by
  have hp0 := hp.pos
  split_ifs with hi
  · apply Finset.sum_eq_zero
    intro a _
    split_ifs with hap
    · have ha := mem_primeFamily.mp a.2
      have hlt : a.1.1 < p := hap ▸ ha.2.2.1
      simp only [resClass, hap, hi, Nat.mod_eq_of_lt hlt]
      rw [ite_eq_right_iff]; intro h0; exact absurd h0 (by omega)
    · rfl
  · have hmem : (i % p, p) ∈ primeFamily l :=
      mem_primeFamily.mpr ⟨hp, by omega, Nat.mod_lt _ hp0, hpl⟩
    rw [Finset.sum_eq_single ⟨(i % p, p), hmem⟩]
    · simp [resClass]
    · intro a _ hne
      split_ifs with hap
      · have ha := mem_primeFamily.mp a.2
        have hlt : a.1.1 < p := hap ▸ ha.2.2.1
        simp only [resClass, hap, Nat.mod_eq_of_lt hlt]
        rw [ite_eq_right_iff]
        intro h
        exact absurd (Subtype.ext (Prod.ext h.symm hap)) hne
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h

/-- **Robson '96 Lemma 3 shift identities for prime moduli:** the prime-modulus family is
shift-closed (`(x, p) ↦ (x - 1, p)` for `x ≥ 2`, and `(1, p) ↦ none + Σ_{y ≥ 1} (y, p)`). -/
theorem primeChi_shiftClosed (l : ℕ) : ShiftClosed (primeChi l) := by
  intro s
  rcases s with _ | ⟨⟨x, p⟩, h⟩
  · exact ⟨{none}, fun i => by simp [primeChi, resClass]⟩
  · obtain ⟨hp, hx1, hxp, hpl⟩ := mem_primeFamily.mp h
    dsimp only at hp hx1 hxp hpl
    have hp0 := hp.pos
    by_cases hx : x = 1
    · subst hx
      refine ⟨Finset.univ.filter (fun t => Option.elim t true (fun a => decide (a.1.2 = p)) = true),
        fun i => ?_⟩
      rw [Finset.sum_filter, Fintype.sum_option]
      simp only [Option.elim, ite_true, decide_eq_true_eq, primeChi]
      rw [primeFamily_fiber_sum hp hpl i]
      have h1 : resClass 1 0 i = 1 := by simp [resClass, Nat.mod_one]
      rw [h1]
      simp only [resClass, Nat.mod_eq_of_lt hp.one_lt]
      have ha := Nat.mod_lt i hp0
      have hp1 := hp.one_lt
      rcases succ_mod_cases i p hp0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] <;>
        generalize i % p = a at * <;> split_ifs <;> first | decide | omega | contradiction
    · have hmem : (x - 1, p) ∈ primeFamily l := mem_primeFamily.mpr ⟨hp, by omega, by omega, hpl⟩
      refine ⟨{some ⟨(x - 1, p), hmem⟩}, fun i => ?_⟩
      rw [Finset.sum_singleton]
      simp only [primeChi, resClass]
      rw [Nat.mod_eq_of_lt hxp, Nat.mod_eq_of_lt (by omega : x - 1 < p)]
      have ha := Nat.mod_lt i hp0
      rcases succ_mod_cases i p hp0 with ⟨e1, e2⟩ | ⟨e1, e2⟩ <;> rw [e1] <;>
        generalize i % p = a at * <;> split_ifs <;> first | rfl | omega

/-- The word `1` has result vector `e_none` for the prime-modulus family. -/
private theorem primeChi_basis_none (l : ℕ) : res (primeChi l) [true] = Pi.single none 1 := by
  funext t
  rcases t with _ | ⟨⟨x, p⟩, h⟩
  · simp [res, primeChi, resClass]
  · obtain ⟨_, hx1, hxp, _⟩ := mem_primeFamily.mp h
    dsimp only at hx1 hxp
    simp [res, primeChi, resClass, Nat.mod_eq_of_lt hxp, show (0 : ℕ) ≠ x by omega]

/-- **Robson '96 Lemma 2 for prime moduli (Chinese remainder construction):** for `(x, p)` in the
family, the two-`1` word with `1`s at position `0` and at a position `A ≡ x (mod p)`,
`A ≡ 0 (mod q)` for all other primes `q ≤ l`, has result vector `e_{(x,p)}`. -/
private theorem primeChi_basis_some (l : ℕ) (a : primeFamily l) :
    ∃ u : List Bool, res (primeChi l) u = Pi.single (some a) 1 := by
  obtain ⟨⟨x, p⟩, h⟩ := a
  obtain ⟨hp, hx1, hxp, hpl⟩ := mem_primeFamily.mp h
  dsimp only at hp hx1 hxp hpl
  let Qs := (Finset.range (l + 1)).filter (fun q => q.Prime ∧ q ≠ p)
  have hco : Nat.Coprime p (∏ q ∈ Qs, q) := Nat.Coprime.prod_right fun q hq => by
    simp only [Qs, Finset.mem_filter] at hq
    exact (Nat.coprime_primes hp hq.2.1).mpr (Ne.symm hq.2.2)
  obtain ⟨A, hA1, hA2⟩ := Nat.chineseRemainder hco x 0
  have hAp : A % p = x := by
    have : A % p = x % p := hA1
    rw [this, Nat.mod_eq_of_lt hxp]
  have hQA : (∏ q ∈ Qs, q) ∣ A := Nat.modEq_zero_iff_dvd.mp hA2
  have hAq : ∀ q, q.Prime → q ≤ l → q ≠ p → A % q = 0 := by
    intro q hq hql hqp
    have hmem : q ∈ Qs := by simp only [Qs, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, hq, hqp⟩
    exact Nat.mod_eq_zero_of_dvd ((Finset.dvd_prod_of_mem _ hmem).trans hQA)
  have hA0 : 1 ≤ A := by
    rcases Nat.eq_zero_or_pos A with h0 | h0
    · rw [h0, Nat.zero_mod] at hAp; omega
    · exact h0
  have hpar : ∀ P : ℕ → ZMod 2, par P (true :: (List.replicate (A - 1) false ++ [true])) = P 0 + P A := by
    intro P
    rw [par_cons, par_replicate_false_append, par_singleton_true]
    have e : 0 + (A - 1) + 1 = A := by omega
    simp only [ite_true, e]
  refine ⟨true :: (List.replicate (A - 1) false ++ [true]), ?_⟩
  funext t
  simp only [res, hpar]
  rcases t with _ | ⟨⟨y, q⟩, hb⟩
  · simp only [primeChi, resClass, Nat.mod_one]
    simp
    decide
  · obtain ⟨hq, hy1, hyq, hql⟩ := mem_primeFamily.mp hb
    dsimp only at hq hy1 hyq hql
    have hy0 : resClass q y 0 = 0 := by
      simp only [resClass, Nat.zero_mod, Nat.mod_eq_of_lt hyq]
      rw [ite_eq_right_iff]; intro h0; exact absurd h0 (by omega)
    simp only [primeChi, hy0, zero_add, Pi.single_apply, Option.some.injEq, Subtype.mk.injEq,
      Prod.mk.injEq]
    by_cases hqp : q = p
    · subst hqp
      simp only [resClass, hAp, Nat.mod_eq_of_lt hyq, and_true]
      by_cases hyx : y = x
      · simp [hyx]
      · simp [hyx, Ne.symm hyx]
    · simp only [resClass, hAq q hq hql hqp, Nat.mod_eq_of_lt hyq, hqp, and_false, ite_false]
      rw [ite_eq_right_iff]; intro h0; exact absurd h0 (by omega)

/-- The prime-modulus family has `Σ_{p ≤ l prime} (p - 1)` index pairs. -/
theorem card_primeFamily (l : ℕ) :
    (primeFamily l).card = ∑ p ∈ (Finset.range (l + 1)).filter Nat.Prime, (p - 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := (Finset.range (l + 1)).filter Nat.Prime)]
  · apply Finset.sum_congr rfl
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    have hfib : (primeFamily l).filter (fun xp => xp.2 = p) = (Finset.Ico 1 p).image (fun x => (x, p)) := by
      ext ⟨y, q⟩
      simp only [Finset.mem_filter, mem_primeFamily, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨_, h1, h2, _⟩, rfl⟩; exact ⟨y, ⟨h1, h2⟩, rfl, rfl⟩
      · rintro ⟨z, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨⟨hp.2, h1, h2, by omega⟩, rfl⟩
    rw [hfib, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Nat.card_Ico]
  · intro xp hxp
    obtain ⟨hp, _, _, hpl⟩ := mem_primeFamily.mp hxp
    apply Finset.mem_coe.mpr
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, hp⟩

/-- **Robson '96 Main Theorem, prime-modulus form (fully proved):** two distinct binary words of the
same length `N ≤ 1 + Σ_{p ≤ l prime} (p - 1)` are separated by one of Robson's permutation machines
`M_{r,m}` with either `m = 1` (overall parity of `1`s) or `m = p ≤ l` prime, `r < m`; such a machine
has `2m ≤ 2 max(l, 1)` states. (Robson notes restricting to prime `m` gives `O(√(N log N))`; his
squarefree refinement to `O(√N)` is not formalized here.) -/
theorem robson96_prime_parity_machines_separate {l : ℕ} {w x : List Bool}
    (hlen : w.length = x.length)
    (hN : w.length ≤ (∑ p ∈ (Finset.range (l + 1)).filter Nat.Prime, (p - 1)) + 1) (hne : w ≠ x) :
    ∃ (m r : ℕ) (hm : 0 < m), (m = 1 ∨ (m.Prime ∧ m ≤ l)) ∧ r < m ∧
      Separates (robsonMachine m hm r) w x := by
  have hsurj : Function.Surjective (res (primeChi l)) := res_surjective_of_basis _ fun s => by
    rcases s with _ | a
    · exact ⟨[true], primeChi_basis_none l⟩
    · exact primeChi_basis_some l a
  have hcard : Fintype.card (Option (primeFamily l)) =
      (∑ p ∈ (Finset.range (l + 1)).filter Nat.Prime, (p - 1)) + 1 := by
    simp [Fintype.card_option, card_primeFamily]
  obtain ⟨s, hs⟩ := engine_separates (primeChi_shiftClosed l) hsurj hlen (hcard ▸ hN) hne
  rcases s with _ | ⟨⟨r, p⟩, h⟩
  · exact ⟨1, 0, Nat.one_pos, Or.inl rfl, Nat.one_pos, robsonMachine_separates_of_par_ne 1 _ 0 hs⟩
  · obtain ⟨hp, _, hrp, hpl⟩ := mem_primeFamily.mp h
    exact ⟨p, r, hp.pos, Or.inr ⟨hp, hpl⟩, hrp, robsonMachine_separates_of_par_ne p hp.pos r hs⟩

/-! ## Section 5: Permutation-Automaton Separation Complexity `permSepNat` -/

/-- M1's modular length cycle is a permutation automaton. -/
theorem isPermDFA_cycleDFA (m : ℕ) (hm : 0 < m) (r : Fin m) : IsPermDFA (cycleDFA Bool m hm r) := by
  intro b
  rw [← Finite.injective_iff_bijective]
  intro c c' h
  simp only [cycleDFA, Fin.mk.injEq] at h
  have hmod : c.val ≡ c'.val [MOD m] := Nat.ModEq.add_right_cancel' 1 h
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt c.isLt, Nat.mod_eq_of_lt c'.isLt] at hmod)

/-- Reindexing preserves being a permutation automaton. -/
theorem isPermDFA_reindex {α Q Q' : Type*} (g : Q ≃ Q') (M : DFA α Q) (hM : IsPermDFA M) :
    IsPermDFA (DFA.reindex g M) := by
  intro a
  change Function.Bijective (g ∘ (fun q => M.step q a) ∘ g.symm)
  exact g.bijective.comp ((hM a).comp g.symm.bijective)

/-- A separating permutation automaton on `Q` yields one on `Fin |Q|` accepting `w`, rejecting `x`. -/
theorem exists_fin_permDFA_of_separates {Q : Type*} [Fintype Q] (M : DFA Bool Q) (hM : IsPermDFA M)
    {w x : List Bool} (hs : Separates M w x) :
    ∃ M' : DFA Bool (Fin (Fintype.card Q)), IsPermDFA M' ∧ w ∈ M'.accepts ∧ x ∉ M'.accepts := by
  rcases hs with ⟨hw, hx⟩ | ⟨hx, hw⟩
  · exact ⟨DFA.reindex (Fintype.equivFin Q) M, isPermDFA_reindex _ M hM, by simpa using hw,
      by simpa using hx⟩
  · exact ⟨DFA.reindex (Fintype.equivFin Q) (complementDFA M), isPermDFA_reindex _ _ hM,
      by simpa using hw, by simpa using hx⟩

/-- Any two distinct binary words are separated by some finite permutation automaton. -/
theorem exists_permDFA_separates (w x : List Bool) (hne : w ≠ x) :
    ∃ n : ℕ, ∃ M : DFA Bool (Fin n), IsPermDFA M ∧ w ∈ M.accepts ∧ x ∉ M.accepts := by
  by_cases hlen : w.length = x.length
  · obtain ⟨r, _, hs⟩ := robson96_cyclic_separates (m := w.length + 1) (Nat.succ_pos _) hlen
      (by omega) hne
    exact ⟨_, exists_fin_permDFA_of_separates _ (robsonMachine_isPermDFA _ _ r) hs⟩
  · let m := w.length + x.length + 1
    have hm : 0 < m := by omega
    refine ⟨m, cycleDFA Bool m hm ⟨w.length % m, Nat.mod_lt _ hm⟩, isPermDFA_cycleDFA _ _ _, ?_, ?_⟩
    · rw [DFA.mem_accepts]
      change (cycleDFA Bool m hm _).eval w ∈ ({_} : Set (Fin m))
      rw [Set.mem_singleton_iff]
      exact Fin.ext (by rw [cycleDFA_eval])
    · rw [DFA.mem_accepts]
      change (cycleDFA Bool m hm _).eval x ∉ ({_} : Set (Fin m))
      rw [Set.mem_singleton_iff]
      intro h
      have h' := congrArg Fin.val h
      rw [cycleDFA_eval] at h'
      simp only at h'
      rw [Nat.mod_eq_of_lt (by omega : x.length < m), Nat.mod_eq_of_lt (by omega : w.length < m)] at h'
      exact hlen h'.symm

/-- `permSep(w, x)`: the minimum number of states of a permutation automaton (all letters acting
bijectively) that accepts `w` and rejects `x`. -/
noncomputable def permSepNat (w x : List Bool) (hne : w ≠ x) : ℕ :=
  @Nat.find (fun n => ∃ M : DFA Bool (Fin n), IsPermDFA M ∧ w ∈ M.accepts ∧ x ∉ M.accepts)
    (Classical.decPred _) (exists_permDFA_separates w x hne)

/-- A minimum-size permutation automaton witnessing `permSepNat`. -/
theorem permSepNat_spec (w x : List Bool) (hne : w ≠ x) :
    ∃ M : DFA Bool (Fin (permSepNat w x hne)), IsPermDFA M ∧ w ∈ M.accepts ∧ x ∉ M.accepts :=
  @Nat.find_spec (fun n => ∃ M : DFA Bool (Fin n), IsPermDFA M ∧ w ∈ M.accepts ∧ x ∉ M.accepts)
    (Classical.decPred _) (exists_permDFA_separates w x hne)

/-- Any separating permutation automaton on `Q` witnesses `permSepNat w x ≤ |Q|`. -/
theorem permSepNat_le_card_of_separates {w x : List Bool} (hne : w ≠ x) {Q : Type*} [Fintype Q]
    (M : DFA Bool Q) (hM : IsPermDFA M) (hs : Separates M w x) :
    permSepNat w x hne ≤ Fintype.card Q :=
  @Nat.find_min' (fun n => ∃ M : DFA Bool (Fin n), IsPermDFA M ∧ w ∈ M.accepts ∧ x ∉ M.accepts)
    (Classical.decPred _) (exists_permDFA_separates w x hne) _
    (exists_fin_permDFA_of_separates M hM hs)

/-- Restricting to permutation automata can only increase separation complexity:
`sep(w, x) ≤ permSep(w, x)`. -/
theorem sepNat_le_permSepNat (w x : List Bool) (hne : w ≠ x) :
    sepNat w x hne ≤ permSepNat w x hne := by
  obtain ⟨M, _, hw, hx⟩ := permSepNat_spec w x hne
  exact (sepNat_le_card hne M hw hx).trans_eq (Fintype.card_fin _)

/-- **Cyclic bound:** two distinct binary words of the same length `L` have `permSep ≤ 2L`. -/
theorem permSepNat_le_two_mul_length {w x : List Bool} (hne : w ≠ x) (hlen : w.length = x.length) :
    permSepNat w x hne ≤ 2 * w.length := by
  have hpos : 0 < w.length := by
    rcases Nat.eq_zero_or_pos w.length with h | h
    · exfalso; apply hne
      rw [List.length_eq_zero_iff.mp h, List.length_eq_zero_iff.mp (show x.length = 0 by omega)]
    · exact h
  obtain ⟨r, _, hs⟩ := robson96_cyclic_separates hpos hlen le_rfl hne
  exact (permSepNat_le_card_of_separates hne _ (robsonMachine_isPermDFA _ _ r) hs).trans_eq
    (card_robsonMachine_states _)

/-- **Robson '96 (prime-modulus form) as a `permSep` bound:** if `|w| = |x| ≤ 1 + Σ_{p ≤ l} (p-1)`
then `sep(w, x) ≤ permSep(w, x) ≤ 2 max(l, 1)`. -/
theorem robson96_permSepNat_le {l : ℕ} {w x : List Bool} (hne : w ≠ x) (hlen : w.length = x.length)
    (hN : w.length ≤ (∑ p ∈ (Finset.range (l + 1)).filter Nat.Prime, (p - 1)) + 1) :
    sepNat w x hne ≤ permSepNat w x hne ∧ permSepNat w x hne ≤ 2 * max l 1 := by
  refine ⟨sepNat_le_permSepNat w x hne, ?_⟩
  obtain ⟨m, r, hm, hml, _, hs⟩ := robson96_prime_parity_machines_separate hlen hN hne
  refine (permSepNat_le_card_of_separates hne _ (robsonMachine_isPermDFA m hm r) hs).trans ?_
  rw [card_robsonMachine_states]
  rcases hml with rfl | ⟨_, hl⟩
  · omega
  · omega

/-- **Length-`11` witness for permutation automata:** `5 ≤ permSep(00000011011, 11011000000) ≤ 10`
(lower bound from the `S_4` identity, upper bound from Robson's machine `M_{2,5}`). -/
theorem permSepNat_len11_bounds :
    let w : List Bool := [false, false, false, false, false, false, true, true, false, true, true]
    let x : List Bool := [true, true, false, true, true, false, false, false, false, false, false]
    ∃ hne : w ≠ x, 5 ≤ permSepNat w x hne ∧ permSepNat w x hne ≤ 10 := by
  intro w x
  have hne : w ≠ x := by decide
  refine ⟨hne, ?_, ?_⟩
  · by_contra hlt
    obtain ⟨M, hM, hw, hx⟩ := permSepNat_spec w x hne
    exact permDFA_le4_not_separates_len11 M hM (by simp; omega) (Or.inl ⟨hw, hx⟩)
  · have hs : Separates (robsonMachine 5 (by norm_num) 2) w x :=
      robsonMachine_separates_of_par_ne 5 _ 2 (by decide)
    exact (permSepNat_le_card_of_separates hne _ (robsonMachine_isPermDFA _ _ 2) hs).trans_eq
      (card_robsonMachine_states 5)

/-! ## Section 6: Robson '89 Period and Alignment Machinery -/

/-- Periods are preserved by reversal. -/
theorem hasPeriod_reverse {α : Type*} {u : List α} {p : ℕ} (h : HasPeriod u p) :
    HasPeriod u.reverse p := by
  refine ⟨h.1, fun i hi => ?_⟩
  have hi' : i + p < u.length := by simpa using hi
  rw [List.getElem_reverse, List.getElem_reverse]
  have key := h.2 (u.length - 1 - (i + p)) (by omega)
  calc u[u.length - 1 - i] = u[u.length - 1 - (i + p) + p]'(by omega) := by congr 1; omega
    _ = u[u.length - 1 - (i + p)] := key.symm

/-- Nonperiodicity is preserved by reversal. -/
theorem isNonperiodic_reverse {α : Type*} {u : List α} (h : IsNonperiodic u) :
    IsNonperiodic u.reverse := by
  intro p hp h2 hper
  exact h p hp (by simpa using h2) (by simpa using hasPeriod_reverse hper)

/-- **Robson '89 Lemma 1, mirror image** (used in the proof of Theorem 3): if `a ≠ b` then at
least one of `a S` and `b S` is nonperiodic. -/
theorem robson89_lemma1_mirror {α : Type*} {s : List α} {a b : α} (hab : a ≠ b) :
    IsNonperiodic (a :: s) ∨ IsNonperiodic (b :: s) := by
  rcases robson89_lemma1 (s := s.reverse) hab with h | h
  · left; simpa using isNonperiodic_reverse h
  · right; simpa using isNonperiodic_reverse h

/-- Unfolding `wordPow` once. -/
theorem wordPow_succ {α : Type*} (s : List α) (k : ℕ) : wordPow s (k + 1) = s ++ wordPow s k := by
  simp [wordPow, List.replicate_succ, List.flatten_cons]

/-- `|s^k| = k |s|`. -/
theorem length_wordPow {α : Type*} (s : List α) (k : ℕ) : (wordPow s k).length = k * s.length := by
  induction k with
  | zero => simp [wordPow]
  | succ k ih => rw [wordPow_succ, List.length_append, ih]; ring

/-- The `P`-th letter of `s^k` is `s[P mod |s|]`. -/
theorem getElem_wordPow {α : Type*} (s : List α) (hs : 0 < s.length) (k P : ℕ)
    (hP : P < (wordPow s k).length) :
    (wordPow s k)[P] = s[P % s.length]'(Nat.mod_lt _ hs) := by
  induction k generalizing P with
  | zero => simp [wordPow] at hP
  | succ k ih =>
    rw [List.getElem_of_eq (wordPow_succ s k) hP]
    by_cases hlt : P < s.length
    · rw [List.getElem_append_left hlt]
      congr 1; exact (Nat.mod_eq_of_lt hlt).symm
    · rw [List.getElem_append_right (by omega), ih]
      congr 1; exact (Nat.mod_eq_sub_mod (by omega)).symm

/-- **Alignment of nonperiodic blocks (core of Robson '89 Lemma 4):** if `s` is nonperiodic, every
occurrence of `s` inside `s^k` starts at a multiple of `|s|`. (An occurrence at offset
`d = P mod |s| ≠ 0` would give `s` both periods `d` and `|s| - d`, one of which is `≤ |s| / 2`.) -/
theorem robson89_occurrence_in_power_aligned {α : Type*} {s : List α} (hnp : IsNonperiodic s)
    (hs : 0 < s.length) {k P : ℕ} (hend : P + s.length ≤ (wordPow s k).length)
    (hocc : ((wordPow s k).drop P).take s.length = s) : s.length ∣ P := by
  have hget : ∀ i (hi : i < s.length), s[i] = s[(P + i) % s.length]'(Nat.mod_lt _ hs) := by
    intro i hi
    have h1 : s[i] = (((wordPow s k).drop P).take s.length)[i]'(by simp; omega) :=
      List.getElem_of_eq hocc.symm hi
    rw [h1, List.getElem_take, List.getElem_drop, getElem_wordPow s hs]
  by_contra hndvd
  have hd : 0 < P % s.length := Nat.pos_of_ne_zero (fun h => hndvd (Nat.dvd_of_mod_eq_zero h))
  have hdl := Nat.mod_lt P hs
  have hmodadd : ∀ i, (P + i) % s.length = (P % s.length + i) % s.length :=
    fun i => (Nat.mod_add_mod P s.length i).symm
  have hper1 : HasPeriod s (P % s.length) := by
    refine ⟨hd, fun i hi => ?_⟩
    rw [hget i (by omega)]
    congr 1
    rw [hmodadd, Nat.mod_eq_of_lt (by omega)]; omega
  have hper2 : HasPeriod s (s.length - P % s.length) := by
    refine ⟨by omega, fun j hj => ?_⟩
    rw [hget (j + (s.length - P % s.length)) hj]
    congr 1
    rw [hmodadd, show P % s.length + (j + (s.length - P % s.length)) = j + s.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rcases le_total (P % s.length) (s.length - P % s.length) with h | h
  · exact hnp _ hd (by omega) hper1
  · exact hnp _ (by omega) (by omega) hper2

/-- **Robson '89 Lemma 4 (number theory):** among the `ℓ` consecutive integers `k, …, k + ℓ - 1`
some `j` is coprime to `ℓ` (namely the one `≡ 1 (mod ℓ)`). -/
theorem robson89_exists_coprime_in_window (k ℓ : ℕ) (hℓ : 0 < ℓ) :
    ∃ j, k ≤ j ∧ j < k + ℓ ∧ Nat.Coprime ℓ j := by
  have hr := Nat.mod_lt (ℓ + 1 - k % ℓ) hℓ
  have hk := Nat.mod_lt k hℓ
  refine ⟨k + (ℓ + 1 - k % ℓ) % ℓ, by omega, by omega, ?_⟩
  have hj : (k + (ℓ + 1 - k % ℓ) % ℓ) % ℓ = 1 % ℓ := by
    rw [Nat.add_mod k, Nat.mod_mod, Nat.add_mod_mod,
      show k % ℓ + (ℓ + 1 - k % ℓ) = 1 + ℓ by omega, Nat.add_mod_right]
  rw [Nat.Coprime, Nat.gcd_rec, hj]
  rcases Nat.lt_or_ge 1 ℓ with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.gcd_one_left]
  · obtain rfl : ℓ = 1 := by omega
    rfl

/-- **Robson '89 Lemma 4 (`SKIP(s, k)` correctness core):** let `s` be nonperiodic and `j ≥ k`
coprime to `|s|`. Then the only occurrence of `s` in `s^k` starting at a position
`≡ (k - 1)|s| (mod j)` is the last block. Hence a machine that counts positions mod `j` and checks
for `s` at that residue finds exactly the end of `s^k` (this is the device that lets Robson skip
over `k` repetitions with `O(k + |s|)` states). -/
theorem robson89_lemma4_skip_core {α : Type*} {s : List α} (hnp : IsNonperiodic s)
    (hs : 0 < s.length) {k j P : ℕ} (hkj : k ≤ j) (hco : Nat.Coprime s.length j)
    (hend : P + s.length ≤ (wordPow s k).length) (hocc : ((wordPow s k).drop P).take s.length = s)
    (hmod : P ≡ (k - 1) * s.length [MOD j]) : P = (k - 1) * s.length := by
  obtain ⟨t, rfl⟩ := robson89_occurrence_in_power_aligned hnp hs hend hocc
  rw [length_wordPow] at hend
  have h1 : (t + 1) * s.length ≤ k * s.length := by rw [add_mul, one_mul, mul_comm]; exact hend
  have htk : t + 1 ≤ k := Nat.le_of_mul_le_mul_right h1 hs
  have hmod' : t * s.length ≡ (k - 1) * s.length [MOD j] := by rwa [mul_comm] at hmod
  have hc : t ≡ k - 1 [MOD j] := Nat.ModEq.cancel_right_of_coprime hco.symm hmod'
  have ht : t = k - 1 := by
    unfold Nat.ModEq at hc
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hc
  rw [ht, mul_comm]

/-- **Robson '89 Theorem 2, Case B2 modulus selection:** for any set `T` of `X ≥ 2` naturals
`≤ n` there is a prime `q ≤ 4.4 X² ln n` whose residues separate all of `T` (no `τᵢ ≡ τⱼ (mod q)`
unless `τᵢ = τⱼ`). Proved by applying M1's prime lemma to the product of all differences. -/
theorem robson89_exists_prime_separating_finset {n : ℕ} (hn : 2 ≤ n) (T : Finset ℕ)
    (hT : ∀ t ∈ T, t ≤ n) (h2 : 2 ≤ T.card) :
    ∃ q : ℕ, q.Prime ∧ (q : ℝ) ≤ (44 / 10 : ℝ) * ((T.card : ℝ) ^ 2 * Real.log n) ∧
      Set.InjOn (· % q) (T : Set ℕ) := by
  classical
  let pairs := T.offDiag.filter (fun ab => ab.1 < ab.2)
  let P := ∏ ab ∈ pairs, (ab.2 - ab.1)
  have hPpos : 0 < P := Finset.prod_pos fun ab hab => by
    simp only [pairs, Finset.mem_filter] at hab; omega
  have hcard : pairs.card ≤ T.card ^ 2 :=
    calc pairs.card ≤ T.offDiag.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ T.card ^ 2 := by rw [Finset.offDiag_card, sq]; omega
  have hPle : P ≤ n ^ (T.card ^ 2) :=
    calc P ≤ n ^ pairs.card := Finset.prod_le_pow_card _ _ _ fun ab hab => by
          simp only [pairs, Finset.mem_filter, Finset.mem_offDiag] at hab
          have := hT _ hab.1.2.1; omega
      _ ≤ n ^ (T.card ^ 2) := Nat.pow_le_pow_right (by omega) hcard
  let N := max P 2
  have hN2 : 2 ≤ N := le_max_right _ _
  obtain ⟨q, hq, hqle, hqmod⟩ :=
    exists_prime_ne_mod_le_44_ln (n := N) (i := 0) (j := P) hN2 (Nat.zero_le _) (le_max_left _ _)
      (by omega)
  have hqP : ¬ q ∣ P := fun h => hqmod (by rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd h])
  refine ⟨q, hq, ?_, ?_⟩
  · have hNle : N ≤ n ^ (T.card ^ 2) :=
      max_le hPle (le_trans hn (Nat.le_self_pow (by positivity) n))
    have hlog : Real.log (N : ℝ) ≤ ((T.card ^ 2 : ℕ) : ℝ) * Real.log n := by
      rw [← Real.log_pow]
      exact Real.log_le_log (by exact_mod_cast (show 0 < N by omega)) (by exact_mod_cast hNle)
    push_cast at hlog
    calc (q : ℝ) ≤ (44 / 10 : ℝ) * Real.log (N : ℝ) := hqle
      _ ≤ (44 / 10 : ℝ) * ((T.card : ℝ) ^ 2 * Real.log n) :=
        mul_le_mul_of_nonneg_left hlog (by norm_num)
  · intro a ha b hb hab
    by_contra hne
    have hab' : a % q = b % q := hab
    rcases lt_or_gt_of_ne hne with h | h
    · have hmem : (a, b) ∈ pairs := by
        simp only [pairs, Finset.mem_filter, Finset.mem_offDiag]; exact ⟨⟨ha, hb, hne⟩, h⟩
      exact hqP (((Nat.modEq_iff_dvd' h.le).mp hab').trans (Finset.dvd_prod_of_mem _ hmem))
    · have hmem : (b, a) ∈ pairs := by
        simp only [pairs, Finset.mem_filter, Finset.mem_offDiag]; exact ⟨⟨hb, ha, Ne.symm hne⟩, h⟩
      exact hqP (((Nat.modEq_iff_dvd' h.le).mp hab'.symm).trans (Finset.dvd_prod_of_mem _ hmem))

/-! ## Section 7: Robson's Machines Have Solvable (Metabelian) Transition Groups -/

/-- The affine group of maps `(c, z) ↦ (c + k, z + f c)` on `Fin m × ZMod 2`. -/
def affineSubgroup (m : ℕ) [NeZero m] : Subgroup (Equiv.Perm (Fin m × ZMod 2)) where
  carrier := {g | ∃ (k : Fin m) (f : Fin m → ZMod 2), ∀ c z, g (c, z) = (c + k, z + f c)}
  one_mem' := ⟨0, fun _ => 0, fun c z => by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨k₁, f₁, h₁⟩ ⟨k₂, f₂, h₂⟩
    refine ⟨k₂ + k₁, fun c => f₂ c + f₁ (c + k₂), fun c z => ?_⟩
    rw [Equiv.Perm.mul_apply, h₂, h₁]
    refine Prod.ext ?_ ?_ <;> simp [add_assoc]
  inv_mem' := by
    rintro g ⟨k, f, h⟩
    refine ⟨-k, fun c => f (c - k), fun c z => ?_⟩
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, h]
    refine Prod.ext ?_ ?_
    · simp
    · simp [sub_eq_add_neg, add_assoc, zmod2_add_self]

/-- The translation part `k` of an affine map, as a homomorphism to `Multiplicative (Fin m)`. -/
def affineShift (m : ℕ) [NeZero m] : affineSubgroup m →* Multiplicative (Fin m) where
  toFun g := Multiplicative.ofAdd (g.1 (0, 0)).1
  map_one' := rfl
  map_mul' := by
    rintro ⟨g₁, k₁, f₁, h₁⟩ ⟨g₂, k₂, f₂, h₂⟩
    change Multiplicative.ofAdd (g₁ (g₂ (0, 0))).1 =
      Multiplicative.ofAdd (g₁ (0, 0)).1 * Multiplicative.ofAdd (g₂ (0, 0)).1
    rw [h₂ 0 0, h₁ (0 + k₂) (0 + f₂ 0), h₁ 0 0, ← ofAdd_add]
    simp [add_comm]

/-- Affine maps with trivial translation commute (they only add `c`-dependent bits). -/
theorem affineShift_ker_comm (m : ℕ) [NeZero m] (a b : (affineShift m).ker) : a * b = b * a := by
  obtain ⟨⟨ga, ka, fa, ha⟩, hka⟩ := a
  obtain ⟨⟨gb, kb, fb, hb⟩, hkb⟩ := b
  have hk : ∀ (g : Equiv.Perm (Fin m × ZMod 2)) (k : Fin m) (f : Fin m → ZMod 2)
      (hg : ∀ c z, g (c, z) = (c + k, z + f c)) (hmem : g ∈ affineSubgroup m),
      (⟨g, hmem⟩ : affineSubgroup m) ∈ (affineShift m).ker → k = 0 := by
    intro g k f hg hmem hker
    rw [MonoidHom.mem_ker] at hker
    change Multiplicative.ofAdd (g (0, 0)).1 = 1 at hker
    rw [hg] at hker
    simpa using hker
  have hka0 := hk ga ka fa ha _ hka
  have hkb0 := hk gb kb fb hb _ hkb
  subst hka0 hkb0
  apply Subtype.ext; apply Subtype.ext
  ext ⟨c, z⟩ : 1
  change ga (gb (c, z)) = gb (ga (c, z))
  rw [hb, ha, ha, hb]
  refine Prod.ext ?_ ?_ <;> simp only [add_zero]
  ring

/-- **The affine group is solvable** (an abelian kernel extended by the cyclic group `Fin m`). -/
instance affineSubgroup_isSolvable (m : ℕ) [NeZero m] : Group.IsSolvable (affineSubgroup m) := by
  have : Group.IsSolvable (affineShift m).ker := Group.isSolvable_of_comm (affineShift_ker_comm m)
  have : Group.IsSolvable (Multiplicative (Fin m)) :=
    Group.isSolvable_of_comm (fun a b => mul_comm a b)
  exact Group.isSolvable_of_ker_le_range (affineShift m).ker.subtype (affineShift m)
    (by rw [Subgroup.range_subtype])

/-- Both letters of `M_{r,m}` act by affine maps. -/
theorem letterPerm_robsonMachine_mem (m : ℕ) [NeZero m] (r : ℕ) (b : Bool) :
    letterPerm (robsonMachine m (NeZero.pos m) r) (robsonMachine_isPermDFA _ _ r) b ∈
      affineSubgroup m := by
  refine ⟨⟨1 % m, Nat.mod_lt _ (NeZero.pos m)⟩, fun c => if b = true ∧ c.val = r % m then 1 else 0,
    fun c z => ?_⟩
  change (robsonMachine m (NeZero.pos m) r).step (c, z) b = _
  refine Prod.ext (Fin.ext ?_) rfl
  simp [robsonMachine, Fin.val_add, Nat.add_mod_mod]

/-- **Robson '96 machines are solvable-group automata:** the transition group of `M_{r,m}`
(generated by its two letter permutations) is solvable (indeed metabelian). Together with
`robson96_prime_parity_machines_separate` and `robson96_main_sqrt_bound`, solvable-group automata
separate any two equal-length binary words of length `N` with `O(√N)` states. -/
theorem robsonMachine_transitionGroup_isSolvable (m : ℕ) [NeZero m] (r : ℕ) :
    Group.IsSolvable (Subgroup.closure (Set.range
      (letterPerm (robsonMachine m (NeZero.pos m) r) (robsonMachine_isPermDFA _ _ r)))) := by
  have hle : Subgroup.closure (Set.range
      (letterPerm (robsonMachine m (NeZero.pos m) r) (robsonMachine_isPermDFA _ _ r))) ≤
        affineSubgroup m :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨b, rfl⟩; exact letterPerm_robsonMachine_mem m r b)
  exact Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)

/-- Robson's machines are genuinely non-abelian: `M_{0,2}` separates `01` from its permutation
`10`, so (by the abelian obstruction) its letter transitions do not commute. -/
theorem robsonMachine_two_not_comm :
    ¬ ∀ (a b : Bool) (q : Fin 2 × ZMod 2), (robsonMachine 2 (by norm_num) 0).step
      ((robsonMachine 2 (by norm_num) 0).step q a) b =
        (robsonMachine 2 (by norm_num) 0).step ((robsonMachine 2 (by norm_num) 0).step q b) a := by
  intro hcomm
  exact not_separates_of_perm_of_comm _ hcomm (List.Perm.swap true false [])
    (robsonMachine_separates_of_par_ne 2 _ 0 (by decide))

/-! ## Section 8: Gimadeev–Vyalyi '10 — `L ≥ n` Lower Bound, Nilpotent/Mal'cev Laws, & `S_5` Threshold -/

/-- **Abelian-kernel bounded-exponent commuting law:** if `φ : G →* H` has abelian kernel and `H`
has exponent dividing `e`, then `e`-th powers commute in `G`: `a^e b^e = b^e a^e`. -/
theorem comm_pow_of_abelian_ker_exp {G H : Type*} [Group G] [Group H] (φ : G →* H)
    (hker : ∀ x ∈ φ.ker, ∀ y ∈ φ.ker, x * y = y * x) {e : ℕ} (he : ∀ h : H, h ^ e = 1)
    (a b : G) : a ^ e * b ^ e = b ^ e * a ^ e := by
  apply hker
  · rw [MonoidHom.mem_ker, map_pow, he]
  · rw [MonoidHom.mem_ker, map_pow, he]

/-- **Abelian-kernel bounded-exponent automaton obstruction:** no automaton over a group `G`
admitting `φ : G →* H` with abelian kernel and `H` of exponent dividing `e` separates `u^e v^e`
from `v^e u^e`. (Specializes to dihedral groups with `e = 2` and to Robson's `affineSubgroup m`
with `e = m`.) -/
theorem abelianKerExpDFA_not_separates {α G H Q : Type*} [Group G] [Group H] [MulAction G Q]
    (φ : G →* H) (hker : ∀ x ∈ φ.ker, ∀ y ∈ φ.ker, x * y = y * x) {e : ℕ}
    (he : ∀ h : H, h ^ e = 1) (σ : α → G) (q₀ : Q) (F : Set Q) (u v : List α) :
    ¬ Separates (groupDFA σ q₀ F) (wordPow u e ++ wordPow v e) (wordPow v e ++ wordPow u e) := by
  apply groupDFA_not_separates_of_wordAct_eq
  rw [wordAct_append, wordAct_append, wordAct_wordPow, wordAct_wordPow]
  exact comm_pow_of_abelian_ker_exp φ hker he (wordAct σ v) (wordAct σ u)

/-- In particular, every Robson affine group `affineSubgroup m` satisfies `a^m b^m = b^m a^m`, so
no automaton with transitions in `affineSubgroup m` separates `u^m v^m` from `v^m u^m`. -/
theorem affineSubgroup_pow_comm (m : ℕ) [NeZero m] (a b : affineSubgroup m) :
    a ^ m * b ^ m = b ^ m * a ^ m := by
  refine comm_pow_of_abelian_ker_exp (affineShift m) (fun x hx y hy => ?_) (fun h => ?_) a b
  · exact congrArg Subtype.val (affineShift_ker_comm m ⟨x, hx⟩ ⟨y, hy⟩)
  · change Multiplicative.ofAdd (m • Multiplicative.toAdd h) = Multiplicative.ofAdd (0 : Fin m)
    congr 1
    have hdvd : addOrderOf (Multiplicative.toAdd h) ∣ m := by
      simpa only [Fintype.card_fin] using addOrderOf_dvd_card (x := Multiplicative.toAdd h)
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp hdvd

/-- The `c`-th Mal'cev (Thue–Morse) positive word pair `(U_c, V_c)`:
`U_0 = u, V_0 = v`; `U_{k+1} = U_k V_k`, `V_{k+1} = V_k U_k`. -/
def malcevPair {α : Type*} (u v : List α) : ℕ → List α × List α
  | 0 => (u, v)
  | k + 1 =>
    let p := malcevPair u v k
    (p.1 ++ p.2, p.2 ++ p.1)

/-- Both words in `malcevPair u v c` have length `2^c * |u|` when `|u| = |v|`. -/
theorem malcevPair_length {α : Type*} (u v : List α) (h : u.length = v.length) (c : ℕ) :
    (malcevPair u v c).1.length = 2 ^ c * u.length ∧
      (malcevPair u v c).2.length = 2 ^ c * u.length := by
  induction c with
  | zero => simp [malcevPair, h]
  | succ c ih =>
    simp only [malcevPair, List.length_append, ih.1, ih.2]
    constructor <;> ring

/-- For single-letter seeds `a` and `b`, the two Mal'cev words `malcevPair [a] [b] c` start with
`a` and `b` respectively. -/
theorem malcevPair_head {α : Type*} (a b : α) (c : ℕ) :
    (malcevPair [a] [b] c).1.head? = some a ∧ (malcevPair [a] [b] c).2.head? = some b := by
  induction c with
  | zero => simp [malcevPair]
  | succ c ih =>
    simp only [malcevPair, List.head?_append, ih.1, ih.2]
    exact ⟨rfl, rfl⟩

/-- **Mal'cev's commutator invariant (1953):** in any group `G`, the ratio
`wordAct σ (U_c) * (wordAct σ (V_c))⁻¹` lies in the `c`-th term of the lower central series
`(⊤ : Subgroup G).lowerCentralSeries c`. -/
theorem malcevPair_ratio_mem_lowerCentralSeries {α G : Type*} [Group G] (σ : α → G)
    (u v : List α) (c : ℕ) :
    wordAct σ (malcevPair u v c).1 * (wordAct σ (malcevPair u v c).2)⁻¹ ∈
      (⊤ : Subgroup G).lowerCentralSeries c := by
  induction c with
  | zero => exact Subgroup.mem_top _
  | succ c ih =>
    simp only [malcevPair, wordAct_append]
    set X := wordAct σ (malcevPair u v c).1
    set Y := wordAct σ (malcevPair u v c).2
    set d := X * Y⁻¹
    have hX : X = d * Y := by simp [d]
    have hcomm : (Y * X) * (X * Y)⁻¹ = (d * Y * d⁻¹ * Y⁻¹)⁻¹ := by
      rw [hX]; group
    rw [hcomm, Subgroup.inv_mem_iff, Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator ih (Subgroup.mem_top Y)

/-- **Nilpotent-automaton Mal'cev obstruction:** if `G` is nilpotent of class `≤ c`
(`(⊤ : Subgroup G).lowerCentralSeries c = ⊥`), then no `G`-automaton separates the `c`-th
Mal'cev pair `malcevPair u v c` (of length `2^c` on single-letter seeds `0, 1`). -/
theorem nilpotentDFA_not_separates_malcev {α G Q : Type*} [Group G] [MulAction G Q]
    {c : ℕ} (hnil : (⊤ : Subgroup G).lowerCentralSeries c = ⊥) (σ : α → G) (q₀ : Q) (F : Set Q)
    (u v : List α) :
    ¬ Separates (groupDFA σ q₀ F) (malcevPair u v c).1 (malcevPair u v c).2 := by
  apply groupDFA_not_separates_of_wordAct_eq
  have hmem := malcevPair_ratio_mem_lowerCentralSeries σ u v c
  rw [hnil, Subgroup.mem_bot] at hmem
  exact mul_inv_eq_one.mp hmem

/-- Concrete binary Mal'cev/Thue–Morse obstruction: for every `c`, there are distinct binary words
of length `2^c` inseparable by every group automaton of nilpotency class `≤ c`. -/
theorem nilpotent_malcev_binary_witness (c : ℕ) :
    let p := malcevPair [false] [true] c
    p.1 ≠ p.2 ∧ p.1.length = 2 ^ c ∧ p.2.length = 2 ^ c ∧
      ∀ (G Q : Type) [Group G] [MulAction G Q] (_ : (⊤ : Subgroup G).lowerCentralSeries c = ⊥)
        (σ : Bool → G) (q₀ : Q) (F : Set Q), ¬ Separates (groupDFA σ q₀ F) p.1 p.2 := by
  intro p
  have hhead := malcevPair_head false true c
  have hlen := malcevPair_length [false] [true] rfl c
  refine ⟨fun h => by rw [h] at hhead; exact Bool.false_ne_true (Option.some.inj (hhead.1.symm.trans hhead.2)),
    by simpa [p] using hlen.1, by simpa [p] using hlen.2,
    fun _ _ _ _ hnil σ q₀ F => nilpotentDFA_not_separates_malcev hnil σ q₀ F [false] [true]⟩

/-- **Solvability threshold at `n = 5`:** `S_5` is not solvable (re-exporting Mathlib's
`Equiv.Perm.not_isSolvable_fin_5`), and neither is `A_5` (`alternatingGroup (Fin 5)`). -/
theorem alternatingGroup_fin5_not_isSolvable :
    ¬ Group.IsSolvable (alternatingGroup (Fin 5)) := by
  intro hA5
  have : Group.IsSolvable (alternatingGroup (Fin 5)) := hA5
  have : Group.IsSolvable ℤˣ := Group.isSolvable_of_comm mul_comm
  have hS5 : Group.IsSolvable (Equiv.Perm (Fin 5)) :=
    Group.isSolvable_of_ker_le_range (alternatingGroup (Fin 5)).subtype
      (Equiv.Perm.sign (α := Fin 5)) (by rw [Subgroup.range_subtype]; exact le_rfl)
  exact Equiv.Perm.not_isSolvable_fin_5 hS5

/-- Helper permutation on `Fin (i + 2)`: the `(i + 1)`-cycle `(0 1 … i)` fixing `i + 1`. -/
private def shortCycleStep (i : ℕ) (k : Fin (i + 2)) : Fin (i + 2) :=
  if h : k.val < i then ⟨k.val + 1, by omega⟩
  else if k.val = i then ⟨0, by omega⟩
  else ⟨i + 1, by omega⟩

/-- `shortCycleStep i` is a bijection on `Fin (i + 2)`. -/
private theorem shortCycleStep_bijective (i : ℕ) : Function.Bijective (shortCycleStep i) := by
  rw [← Finite.injective_iff_bijective]
  intro a b h
  apply Fin.ext
  have ha := a.isLt
  have hb := b.isLt
  simp only [shortCycleStep] at h
  split_ifs at h <;> simp only [Fin.mk.injEq] at h <;> omega

/-- Full cycle `k ↦ (k + 1) mod (i + 2)` on `Fin (i + 2)` is a bijection. -/
private theorem fullCycleStep_bijective (i : ℕ) :
    Function.Bijective (fun k : Fin (i + 2) => (⟨(k.val + 1) % (i + 2), Nat.mod_lt _ (by omega)⟩ : Fin (i + 2))) := by
  rw [← Finite.injective_iff_bijective]
  intro a b h
  simp only [Fin.mk.injEq] at h
  have hmod : a.val ≡ b.val [MOD i + 2] := Nat.ModEq.add_right_cancel' 1 h
  exact Fin.ext (by rwa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] at hmod)

/-- **Gimadeev–Vyalyi '10 separating permutation automaton at the last mismatch `i`:**
on `Fin (i + 2)`, letter `target` acts by the `(i + 1)`-cycle `(0 1 … i)` fixing `i + 1`, and
every other letter acts by the `(i + 2)`-cycle `(0 1 … i + 1)`. Every prefix of length `i` lands
at state `i`, the mismatching letter at index `i` splits into `0 ≠ i + 1`, and the shared suffix
preserves distinctness by bijectivity. -/
def lastDiffPermDFA {α : Type*} [DecidableEq α] (i : ℕ) (target : α) (acc : Fin (i + 2)) :
    DFA α (Fin (i + 2)) where
  step k a := if a = target then shortCycleStep i k
    else ⟨(k.val + 1) % (i + 2), Nat.mod_lt _ (by omega)⟩
  start := ⟨0, by omega⟩
  accept := {acc}

/-- `lastDiffPermDFA` is a permutation automaton. -/
theorem lastDiffPermDFA_isPermDFA {α : Type*} [DecidableEq α] (i : ℕ) (target : α)
    (acc : Fin (i + 2)) : IsPermDFA (lastDiffPermDFA i target acc) := by
  intro a
  change Function.Bijective (fun k => if a = target then shortCycleStep i k
    else ⟨(k.val + 1) % (i + 2), Nat.mod_lt _ (by omega)⟩)
  split_ifs
  · exact shortCycleStep_bijective i
  · exact fullCycleStep_bijective i

/-- Reading any word `u` of length `m ≤ i` from `0` in `lastDiffPermDFA` lands at `m`. -/
private theorem lastDiffPermDFA_eval_prefix {α : Type*} [DecidableEq α] (i : ℕ) (target : α)
    (acc : Fin (i + 2)) (u : List α) (hu : u.length ≤ i) :
    (lastDiffPermDFA i target acc).eval u = ⟨u.length, by omega⟩ := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih =>
    rw [List.length_append, List.length_singleton] at hu
    rw [DFA.eval, DFA.evalFrom_append_singleton, ← DFA.eval, ih (by omega)]
    apply Fin.ext
    simp only [lastDiffPermDFA, shortCycleStep, List.length_append, List.length_singleton]
    split_ifs <;> first | rfl | exact Nat.mod_eq_of_lt (by omega) | omega

/-- Every permutation automaton has injective `evalFrom · t` for every word `t`. -/
theorem permDFA_evalFrom_injective {α Q : Type*} (M : DFA α Q) (hM : IsPermDFA M) (t : List α) :
    Function.Injective (fun q => M.evalFrom q t) := by
  induction t with
  | nil => exact Function.injective_id
  | cons a t ih =>
    intro q₁ q₂ h
    exact (hM a).1 (ih h)

/-- Existence of a last mismatching index for two distinct equal-length lists. -/
private theorem exists_last_diff {α : Type*} {w x : List α} (hlen : w.length = x.length)
    (hne : w ≠ x) :
    ∃ (i : ℕ) (hiw : i < w.length) (hix : i < x.length),
      w[i]'hiw ≠ x[i]'hix ∧ w.drop (i + 1) = x.drop (i + 1) := by
  classical
  let D := (Finset.range w.length).filter (fun j =>
    ∃ (hjw : j < w.length) (hjx : j < x.length), w[j]'hjw ≠ x[j]'hjx)
  have hneD : D.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    apply hne
    apply List.ext_getElem hlen
    intro j hjw hjx
    by_contra hdiff
    have : j ∈ D := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hjw, hjw, hjx, hdiff⟩
    rw [hemp] at this
    exact Finset.notMem_empty j this
  let i := D.max' hneD
  have hiD : i ∈ D := Finset.max'_mem D hneD
  rw [Finset.mem_filter, Finset.mem_range] at hiD
  obtain ⟨_, hiw, hix, hdiff⟩ := hiD
  refine ⟨i, hiw, hix, hdiff, ?_⟩
  apply List.ext_getElem (by simp [hlen])
  intro k hk₁ hk₂
  simp only [List.getElem_drop]
  by_contra hkd
  have hmem : i + 1 + k ∈ D := by
    rw [Finset.mem_filter, Finset.mem_range]
    have hlt : i + 1 + k < w.length := by simp at hk₁; omega
    exact ⟨hlt, hlt, by omega, hkd⟩
  have hle := Finset.le_max' D _ hmem
  omega

/-- **Equal-length `L + 1` permutation-automaton upper bound (arbitrary alphabet):**
any two distinct equal-length words `w, x` of length `L` are separated by a permutation automaton
with `i + 2 ≤ L + 1` states, where `i` is the last mismatch index. -/
theorem exists_permDFA_separates_le_length_add_one {α : Type*} [DecidableEq α] {w x : List α}
    (hlen : w.length = x.length) (hne : w ≠ x) :
    ∃ (n : ℕ) (M : DFA α (Fin n)), n ≤ w.length + 1 ∧ IsPermDFA M ∧ Separates M w x := by
  obtain ⟨i, hiw, hix, hdiff, hdrop⟩ := exists_last_diff hlen hne
  let M₀ := lastDiffPermDFA i (w[i]'hiw) ⟨0, by omega⟩
  let M := lastDiffPermDFA i (w[i]'hiw) (M₀.eval w)
  have hM : IsPermDFA M := lastDiffPermDFA_isPermDFA i _ _
  have hev : ∀ u, M.eval u = M₀.eval u := fun u => by
    have : ∀ q, M.evalFrom q u = M₀.evalFrom q u := by
      induction u with
      | nil => intro _; rfl
      | cons a u ih => intro q; exact ih _
    exact this _
  have hsplit : ∀ (u : List α) (hiu : i < u.length),
      u = u.take i ++ [u[i]'hiu] ++ u.drop (i + 1) := fun u hiu => by
    rw [List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons hiu,
      List.take_append_drop]
  have hw_split := hsplit w hiw
  have hx_split := hsplit x hix
  have hstep_w : M.eval (w.take i ++ [w[i]'hiw]) = ⟨0, by omega⟩ := by
    change M.evalFrom M.start (w.take i ++ [w[i]'hiw]) = _
    rw [DFA.evalFrom_append_singleton]
    have hpre : M.evalFrom M.start (w.take i) = ⟨i, by omega⟩ := by
      have h := lastDiffPermDFA_eval_prefix i (w[i]'hiw) (M₀.eval w) (w.take i) (by simp)
      have hlen_t : (w.take i).length = i := by simp [Nat.min_eq_left hiw.le]
      change M.eval (w.take i) = ⟨i, by omega⟩
      rw [h]; exact Fin.ext hlen_t
    rw [hpre]
    simp [M, lastDiffPermDFA, shortCycleStep]
  have hstep_x : M.eval (x.take i ++ [x[i]'hix]) = ⟨i + 1, by omega⟩ := by
    change M.evalFrom M.start (x.take i ++ [x[i]'hix]) = _
    rw [DFA.evalFrom_append_singleton]
    have hpre : M.evalFrom M.start (x.take i) = ⟨i, by omega⟩ := by
      have h := lastDiffPermDFA_eval_prefix i (w[i]'hiw) (M₀.eval w) (x.take i) (by simp)
      have hlen_t : (x.take i).length = i := by simp [Nat.min_eq_left hix.le]
      change M.eval (x.take i) = ⟨i, by omega⟩
      rw [h]; exact Fin.ext hlen_t
    rw [hpre]
    simp only [M, lastDiffPermDFA]
    rw [ite_eq_right_iff.mpr (fun h => absurd h.symm hdiff)]
    apply Fin.ext; exact Nat.mod_eq_of_lt (by omega)
  have hne_eval : M.eval w ≠ M.eval x := by
    have heval_app : ∀ a b, M.eval (a ++ b) = M.evalFrom (M.eval a) b :=
      fun a b => DFA.evalFrom_of_append M M.start a b
    rw [hw_split, hx_split, hdrop, heval_app (w.take i ++ [w[i]'hiw]),
      heval_app (x.take i ++ [x[i]'hix]), hstep_w, hstep_x]
    intro h
    have h0 := permDFA_evalFrom_injective M hM _ h
    have hval := congrArg Fin.val h0
    simp at hval
  refine ⟨i + 2, M, by omega, hM, Or.inl ⟨?_, ?_⟩⟩
  · rw [DFA.mem_accepts, hev]; rfl
  · rw [DFA.mem_accepts]; intro h; exact hne_eval (by rw [hev]; exact h.symm)

/-- **Sharp `L + 1` bound for `permSepNat`:** for distinct equal-length binary words,
`permSepNat w x ≤ |w| + 1`. -/
theorem permSepNat_le_length_add_one {w x : List Bool} (hne : w ≠ x) (hlen : w.length = x.length) :
    permSepNat w x hne ≤ w.length + 1 := by
  obtain ⟨n, M, hn, hM, hs⟩ := exists_permDFA_separates_le_length_add_one hlen hne
  exact (permSepNat_le_card_of_separates hne M hM hs).trans (by simpa using hn)

/-- **Gimadeev–Vyalyi '10 `L ≥ n` lower bound on identical relations in `S_n`:**
if two distinct equal-length words `w, x` over any decidable alphabet satisfy the same
word-product identity in `Equiv.Perm (Fin n)` for every letter assignment `σ : α → Equiv.Perm (Fin n)`,
then their length must be at least `n` (`n ≤ |w|`). -/
theorem gv10_identity_length_ge_card {α : Type*} [DecidableEq α] {n : ℕ} {w x : List α}
    (hlen : w.length = x.length) (hne : w ≠ x)
    (hid : ∀ σ : α → Equiv.Perm (Fin n), wordAct σ w = wordAct σ x) :
    n ≤ w.length := by
  by_contra hlt
  obtain ⟨m, M, hm, hM, hs⟩ := exists_permDFA_separates_le_length_add_one hlen hne
  have hmn : m ≤ n := by omega
  let emb : Fin m ↪ Fin n := ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩
  let σ : α → Equiv.Perm (Fin n) := fun a => (letterPerm M hM a).viaFintypeEmbedding emb
  have htrack : ∀ u q, wordAct σ u (emb q) = emb (M.evalFrom q u) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => intro q; simp
    | append_singleton u a ih =>
      intro q
      rw [wordAct_append, wordAct_singleton, Equiv.Perm.mul_apply, ih,
        DFA.evalFrom_append_singleton]
      exact Equiv.Perm.viaFintypeEmbedding_apply_image (letterPerm M hM a) (f := emb) _
  have heq : M.eval w = M.eval x := emb.injective (by
    change emb (M.evalFrom M.start w) = emb (M.evalFrom M.start x)
    rw [← htrack w M.start, ← htrack x M.start, hid σ])
  exact eval_ne_of_separates hs heq

/-- **Unequal-length `O(log n)` permutation-automaton bound:** if `|w| ≠ |x|` and
`2 ≤ max |w| |x|`, then `permSepNat w x ≤ ⌊4.4 ln (max |w| |x|)⌋` (via M1's `cycleDFA` and
`exists_prime_ne_mod_le_44_ln`). -/
theorem permSepNat_le_of_length_ne {w x : List Bool} (hne_len : w.length ≠ x.length)
    (hn : 2 ≤ max w.length x.length) :
    (permSepNat w x (fun h => hne_len (congrArg List.length h)) : ℝ) ≤
      (44 / 10 : ℝ) * Real.log (max w.length x.length : ℕ) := by
  have hne : w ≠ x := fun h => hne_len (congrArg List.length h)
  obtain ⟨p, hp, hple, hmod⟩ := exists_prime_ne_mod_le_44_ln hn (le_max_left _ _) (le_max_right _ _)
    hne_len
  let M := cycleDFA Bool p hp.pos ⟨w.length % p, Nat.mod_lt _ hp.pos⟩
  have hs : Separates M w x := Or.inl ⟨by
    rw [DFA.mem_accepts]
    change M.eval w ∈ ({_} : Set (Fin p))
    rw [Set.mem_singleton_iff]
    exact Fin.ext (cycleDFA_eval _ _ _ _), by
    rw [DFA.mem_accepts]
    change M.eval x ∉ ({_} : Set (Fin p))
    rw [Set.mem_singleton_iff]
    intro h
    have h' := congrArg Fin.val h
    rw [cycleDFA_eval] at h'
    exact hmod h'.symm⟩
  have hle : permSepNat w x hne ≤ p :=
    (permSepNat_le_card_of_separates hne M (isPermDFA_cycleDFA _ _ _) hs).trans_eq
      (Fintype.card_fin p)
  exact (Nat.cast_le.mpr hle).trans hple

/-! ## Section 9: Full Robson '96 `O(√N)` Theorem via Squarefree Moduli -/

/-- Shifting a residue-class weight by `1` produces the predecessor residue class. -/
private theorem resClass_succ (m : ℕ) (hm : 0 < m) (r i : ℕ) :
    resClass m r (i + 1) = resClass m ((r % m + m - 1) % m) i := by
  simp only [resClass, Nat.mod_mod]
  have hr : r % m < m := Nat.mod_lt r hm
  rw [pred_mod_eq (r % m) m hr]
  have ha := Nat.mod_lt i hm
  rcases succ_mod_cases i m hm with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1] <;>
    generalize i % m = a at * <;> generalize r % m = b at * <;>
    split_ifs <;> first | rfl | omega

/-- Membership in the `ZMod 2`-span of a weight family `χ`. -/
def InSpan {ι : Type*} (χ : ι → ℕ → ZMod 2) (P : ℕ → ZMod 2) : Prop :=
  ∃ T : Finset ι, ∀ i : ℕ, P i = ∑ t ∈ T, χ t i

/-- The zero weight is in every span. -/
private theorem inSpan_zero {ι : Type*} (χ : ι → ℕ → ZMod 2) : InSpan χ (fun _ => 0) :=
  ⟨∅, fun _ => by simp⟩

/-- Every basis weight is in the span. -/
private theorem inSpan_single {ι : Type*} (χ : ι → ℕ → ZMod 2) (s : ι) : InSpan χ (χ s) :=
  ⟨{s}, fun _ => by simp⟩

/-- In `ZMod 2`, adding two Finset sums reduces to summing over their symmetric difference. -/
private theorem sum_add_sum_zmod2 {ι : Type*} [DecidableEq ι] (T₁ T₂ : Finset ι) (f : ι → ZMod 2) :
    (∑ t ∈ T₁, f t) + (∑ t ∈ T₂, f t) = ∑ t ∈ symmDiff T₁ T₂, f t := by
  have hsub : ∀ S ⊆ T₁ ∪ T₂, ∑ t ∈ S, f t = ∑ t ∈ T₁ ∪ T₂, if t ∈ S then f t else 0 := by
    intro S hS
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  rw [hsub T₁ Finset.subset_union_left, hsub T₂ Finset.subset_union_right,
    hsub (symmDiff T₁ T₂) (fun x hx => by
      simp only [Finset.mem_symmDiff, Finset.mem_union] at hx ⊢
      tauto),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h1 : t ∈ T₁ <;> by_cases h2 : t ∈ T₂ <;>
    simp [Finset.mem_symmDiff, h1, h2, zmod2_add_self]

/-- The `ZMod 2`-span is closed under pointwise addition. -/
private theorem inSpan_add {ι : Type*} [DecidableEq ι] {χ : ι → ℕ → ZMod 2} {P R : ℕ → ZMod 2}
    (hP : InSpan χ P) (hR : InSpan χ R) : InSpan χ (fun i => P i + R i) := by
  obtain ⟨T₁, h1⟩ := hP
  obtain ⟨T₂, h2⟩ := hR
  exact ⟨symmDiff T₁ T₂, fun i => by dsimp only; rw [h1 i, h2 i, sum_add_sum_zmod2]⟩

/-- The `ZMod 2`-span is closed under finite sums. -/
private theorem inSpan_sum {ι α : Type*} [DecidableEq ι] {χ : ι → ℕ → ZMod 2}
    (S : Finset α) (F : α → ℕ → ZMod 2) (hF : ∀ a ∈ S, InSpan χ (F a)) :
    InSpan χ (fun i => ∑ a ∈ S, F a i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using inSpan_zero χ
  | insert a S ha ih =>
    have h1 := hF a (Finset.mem_insert_self a S)
    have h2 := ih (fun b hb => hF b (Finset.mem_insert_of_mem hb))
    simpa only [Finset.sum_insert ha] using inSpan_add h1 h2

/-- Multi-prime Chinese Remainder Theorem: for any finite set `S` of primes and any target residues
`f`, there exists `A : ℕ` with `A % p = f p % p` for all `p ∈ S`. -/
private theorem crt_prime_finset (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (f : ℕ → ℕ) :
    ∃ A : ℕ, ∀ p ∈ S, A % p = f p % p := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert p S hp ih =>
    have hp_prime : p.Prime := hS p (Finset.mem_insert_self p S)
    have hS_prime : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨A₀, hA₀⟩ := ih hS_prime
    have hco : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp_prime (hS_prime q hq)).mpr (fun h => hp (h ▸ hq))
    obtain ⟨A, hAp, hAS⟩ := Nat.chineseRemainder hco (f p) A₀
    refine ⟨A, fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hqS
    · exact hAp
    · have hq_dvd : q ∣ ∏ r ∈ S, r := Finset.dvd_prod_of_mem _ hqS
      exact (Nat.ModEq.of_dvd hq_dvd hAS).trans (hA₀ q hqS)

/-- If two numbers agree modulo every prime factor of a squarefree `m`, they agree modulo `m`. -/
private theorem mod_eq_of_forall_primeFactors_squarefree {m a b : ℕ} (hsq : Squarefree m)
    (h : ∀ p ∈ m.primeFactors, a % p = b % p) : a % m = b % m := by
  have hprod : ∏ p ∈ m.primeFactors, p = m := Nat.prod_primeFactors_of_squarefree hsq
  rw [← hprod]
  change a ≡ b [MOD ∏ p ∈ m.primeFactors, p]
  have aux : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) → (∀ p ∈ S, a ≡ b [MOD p]) →
      a ≡ b [MOD ∏ p ∈ S, p] := by
    intro S
    classical
    induction S using Finset.induction_on with
    | empty => intro _ _; simp [Nat.ModEq, Nat.mod_one]
    | insert p S hp ih =>
      intro hSp hmod
      rw [Finset.prod_insert hp]
      have hp_prime : p.Prime := hSp p (Finset.mem_insert_self p S)
      have hco : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hp_prime (hSp q (Finset.mem_insert_of_mem hq))).mpr
          (fun heq => hp (heq ▸ hq))
      exact (Nat.modEq_and_modEq_iff_modEq_mul hco).mp
        ⟨hmod p (Finset.mem_insert_self p S),
          ih (fun q hq => hSp q (Finset.mem_insert_of_mem hq))
            (fun q hq => hmod q (Finset.mem_insert_of_mem hq))⟩
  exact aux m.primeFactors (fun p hp => (Nat.mem_primeFactors.mp hp).1) (fun p hp => h p hp)

/-- Bounded decidable characterization of `Squarefree m` for `1 ≤ m`. -/
private theorem squarefree_iff_range {m : ℕ} (hm : 1 ≤ m) :
    Squarefree m ↔ ∀ p ∈ Finset.range (m + 1), p.Prime → ¬ p * p ∣ m := by
  rw [Nat.squarefree_iff_prime_squarefree]
  constructor
  · intro h p _ hp; exact h p hp
  · intro h p hp hdvd
    have hle : p ≤ m := (Nat.le_mul_self p).trans (Nat.le_of_dvd (by omega) hdvd)
    exact h p (Finset.mem_range.mpr (by omega)) hp hdvd

/-- **Robson '96 squarefree family `S(l)` (§2.3):** pairs `(x, m)` with `2 ≤ m ≤ l` squarefree,
`x < m`, and either `gcd(x, m) = 1` or `(m = 2 ∧ x = 0)`. -/
def sqfreeFamily (l : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (l + 1) ×ˢ Finset.range (l + 1)).filter fun xm =>
    2 ≤ xm.2 ∧ xm.1 < xm.2 ∧
      (∀ p ∈ Finset.range (xm.2 + 1), p.Prime → ¬ p * p ∣ xm.2) ∧
      (Nat.Coprime xm.1 xm.2 ∨ (xm.2 = 2 ∧ xm.1 = 0))

/-- Membership characterization of `sqfreeFamily l`. -/
theorem mem_sqfreeFamily {l : ℕ} {xm : ℕ × ℕ} :
    xm ∈ sqfreeFamily l ↔
      2 ≤ xm.2 ∧ xm.2 ≤ l ∧ xm.1 < xm.2 ∧ Squarefree xm.2 ∧
        (Nat.Coprime xm.1 xm.2 ∨ (xm.2 = 2 ∧ xm.1 = 0)) := by
  simp only [sqfreeFamily, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  constructor
  · rintro ⟨⟨_, h2⟩, hm2, hlt, hsq, hco⟩
    exact ⟨hm2, by omega, hlt,
      (squarefree_iff_range (by omega)).mpr (fun p hp => hsq p (Finset.mem_range.mp hp)), hco⟩
  · rintro ⟨hm2, hml, hlt, hsq, hco⟩
    exact ⟨⟨by omega, by omega⟩, hm2, hlt,
      fun p hp => (squarefree_iff_range (by omega)).mp hsq p (Finset.mem_range.mpr hp), hco⟩

/-- The weight family of Robson's squarefree permutation machines `S(l)`. -/
def sqfreeChi (l : ℕ) (a : sqfreeFamily l) : ℕ → ZMod 2 :=
  resClass a.1.2 a.1.1

/-- Splitting a residue class `y (mod m')` into `p` residue classes modulo `m = m' * p` when
`gcd(m', p) = 1` and `p` is prime. -/
private theorem resClass_split_prime {m' p : ℕ} (hp : p.Prime) (hco : Nat.Coprime m' p)
    (y i : ℕ) :
    resClass m' y i =
      ∑ r ∈ Finset.range p, resClass (m' * p) (Nat.chineseRemainder hco y r).val i := by
  by_cases hmod : i % m' = y % m'
  · have hlhs : resClass m' y i = 1 := by simp [resClass, hmod]
    rw [hlhs]
    have hmem : i % p ∈ Finset.range p := Finset.mem_range.mpr (Nat.mod_lt i hp.pos)
    symm
    rw [Finset.sum_eq_single (i % p)]
    · have hcr := (Nat.chineseRemainder hco y (i % p)).property
      have h1 : i ≡ (Nat.chineseRemainder hco y (i % p)).val [MOD m'] :=
        Nat.ModEq.trans hmod hcr.1.symm
      have h2 : i ≡ (Nat.chineseRemainder hco y (i % p)).val [MOD p] := by
        have : i % p = (i % p) % p := (Nat.mod_mod i p).symm
        exact Nat.ModEq.trans this hcr.2.symm
      have h3 : i ≡ (Nat.chineseRemainder hco y (i % p)).val [MOD m' * p] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨h1, h2⟩
      simp [resClass, show i % (m' * p) = (Nat.chineseRemainder hco y (i % p)).val % (m' * p) from h3]
    · intro r hr hne
      have hcr := (Nat.chineseRemainder hco y r).property
      have hrlt : r < p := Finset.mem_range.mp hr
      simp only [resClass]
      rw [ite_eq_right_iff]
      intro heq
      have hmp : i ≡ (Nat.chineseRemainder hco y r).val [MOD p] :=
        Nat.ModEq.of_dvd (dvd_mul_left p m') heq
      have hrip : i % p = r := by
        have h' : i % p = (Nat.chineseRemainder hco y r).val % p := hmp
        rw [h', show (Nat.chineseRemainder hco y r).val % p = r % p from hcr.2,
          Nat.mod_eq_of_lt hrlt]
      exact absurd hrip.symm hne
    · intro h; exact absurd hmem h
  · have hlhs : resClass m' y i = 0 := by simp [resClass, hmod]
    rw [hlhs]
    symm
    apply Finset.sum_eq_zero
    intro r _
    have hcr := (Nat.chineseRemainder hco y r).property
    simp only [resClass]
    rw [ite_eq_right_iff]
    intro heq
    have hm' : i ≡ (Nat.chineseRemainder hco y r).val [MOD m'] :=
      Nat.ModEq.of_dvd (dvd_mul_right m' p) heq
    exact absurd (hm'.trans hcr.1) hmod

/-- **Robson '96 Lemma 3 (core induction):** for every `2 ≤ m ≤ l` squarefree and every `y : ℕ`,
`resClass m y` lies in the `ZMod 2`-span of `sqfreeChi l`. -/
private theorem resClass_inSpan_sqfree {l : ℕ} (hl : 2 ≤ l) :
    ∀ c : ℕ, ∀ m y : ℕ, 2 ≤ m → m ≤ l → Squarefree m →
      (m.primeFactors.filter (fun p => p ∣ y)).card = c →
      InSpan (sqfreeChi l) (resClass m y) := by
  intro c
  induction c with
  | zero =>
    intro m y hm2 hml hsq hc
    have hco : Nat.Coprime (y % m) m := by
      apply Nat.coprime_of_dvd
      intro p hp hpy hpm
      have hpmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpm, by omega⟩
      have hpy' : p ∣ y := (Nat.dvd_mod_iff hpm).mp hpy
      have hmem : p ∈ m.primeFactors.filter (fun q => q ∣ y) :=
        Finset.mem_filter.mpr ⟨hpmem, hpy'⟩
      have hpos : 0 < (m.primeFactors.filter (fun q => q ∣ y)).card :=
        Finset.card_pos.mpr ⟨p, hmem⟩
      omega
    have hmem : (y % m, m) ∈ sqfreeFamily l :=
      mem_sqfreeFamily.mpr ⟨hm2, hml, Nat.mod_lt y (by omega), hsq, Or.inl hco⟩
    refine ⟨{⟨(y % m, m), hmem⟩}, fun i => ?_⟩
    rw [Finset.sum_singleton]
    simp only [sqfreeChi, resClass, Nat.mod_mod]
  | succ c ih =>
    intro m y hm2 hml hsq hc
    have hne : (m.primeFactors.filter (fun p => p ∣ y)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨p, hp_filt⟩ := hne
    have hp_mem : p ∈ m.primeFactors := (Finset.mem_filter.mp hp_filt).1
    have hpy : p ∣ y := (Finset.mem_filter.mp hp_filt).2
    have hp : p.Prime := (Nat.mem_primeFactors.mp hp_mem).1
    have hpm : p ∣ m := (Nat.mem_primeFactors.mp hp_mem).2.1
    set m' := m / p
    have hm_eq : m' * p = m := Nat.div_mul_cancel hpm
    have hsq_m' : Squarefree m' := by
      rw [Nat.squarefree_iff_prime_squarefree] at hsq ⊢
      intro q hq hqd
      exact hsq q hq (hqd.trans (hm_eq ▸ dvd_mul_right m' p))
    have hp_ndvd : ¬ p ∣ m' := fun h =>
      (Nat.squarefree_iff_prime_squarefree.mp hsq p hp) (hm_eq ▸ mul_dvd_mul_right h p)
    have hco : Nat.Coprime m' p := (hp.coprime_iff_not_dvd.mpr hp_ndvd).symm
    have hm'_pos : 1 ≤ m' := by
      rcases Nat.eq_zero_or_pos m' with h0 | h0
      · rw [h0, zero_mul] at hm_eq; omega
      · exact h0
    -- Span membership for `resClass m' y`
    have hspan_m' : InSpan (sqfreeChi l) (resClass m' y) := by
      by_cases hm'1 : m' = 1
      · rw [hm'1]
        have h02 : (0, 2) ∈ sqfreeFamily l :=
          mem_sqfreeFamily.mpr ⟨le_rfl, hl, by omega, Nat.prime_two.squarefree, Or.inr ⟨rfl, rfl⟩⟩
        have h12 : (1, 2) ∈ sqfreeFamily l :=
          mem_sqfreeFamily.mpr ⟨le_rfl, hl, by omega, Nat.prime_two.squarefree, Or.inl (by decide)⟩
        have hne01 : (⟨(0, 2), h02⟩ : sqfreeFamily l) ≠ ⟨(1, 2), h12⟩ := by
          intro h; have := congrArg (fun t => t.1.1) h; norm_num at this
        refine ⟨{⟨(0, 2), h02⟩, ⟨(1, 2), h12⟩}, fun i => ?_⟩
        rw [Finset.sum_pair hne01]
        simp only [sqfreeChi, resClass, Nat.mod_one, ite_true]
        have h2 := Nat.mod_lt i (by omega : 0 < 2)
        generalize i % 2 = b at *
        interval_cases b <;> simp
      · have hm'2 : 2 ≤ m' := by omega
        have hm'l : m' ≤ l := (Nat.div_le_self m p).trans hml
        have hpf_m' : m'.primeFactors.filter (fun q => q ∣ y) =
            (m.primeFactors.filter (fun q => q ∣ y)).erase p := by
          ext q
          simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
          constructor
          · rintro ⟨⟨hq, hqm', _⟩, hqy⟩
            refine ⟨fun hqp => hp_ndvd (hqp ▸ hqm'), ⟨hq, hm_eq ▸ dvd_mul_of_dvd_left hqm' p,
              by omega⟩, hqy⟩
          · rintro ⟨hqp, ⟨hq, hqm, _⟩, hqy⟩
            have hqm' : q ∣ m' := by
              rw [← hm_eq] at hqm
              exact (hq.dvd_mul.mp hqm).resolve_right (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
            exact ⟨⟨hq, hqm', by omega⟩, hqy⟩
        have hcard_m' : (m'.primeFactors.filter (fun q => q ∣ y)).card = c := by
          rw [hpf_m', Finset.card_erase_of_mem hp_filt, hc]; omega
        exact ih m' y hm'2 hm'l hsq_m' hcard_m'
    -- Span membership for each nonzero `r ∈ Ico 1 p`
    have hspan_r : ∀ r ∈ Finset.Ico 1 p,
        InSpan (sqfreeChi l) (resClass m (Nat.chineseRemainder hco y r).val) := by
      intro r hr
      have hr1 : 1 ≤ r := (Finset.mem_Ico.mp hr).1
      have hrp : r < p := (Finset.mem_Ico.mp hr).2
      set yr := (Nat.chineseRemainder hco y r).val
      have hyr := (Nat.chineseRemainder hco y r).property
      have hpf_r : m.primeFactors.filter (fun q => q ∣ yr) =
          (m.primeFactors.filter (fun q => q ∣ y)).erase p := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors]
        constructor
        · rintro ⟨⟨hq, hqm, _⟩, hqyr⟩
          have hqp : q ≠ p := by
            intro heq
            have hpyr : p ∣ yr := heq ▸ hqyr
            have h0 : yr % p = 0 := Nat.mod_eq_zero_of_dvd hpyr
            have h1 : yr % p = r % p := hyr.2
            rw [Nat.mod_eq_of_lt hrp] at h1
            omega
          have hqm' : q ∣ m' := by
            rw [← hm_eq] at hqm
            exact (hq.dvd_mul.mp hqm).resolve_right (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
          have hqy : q ∣ y := by
            have hmod : yr % q = y % q := Nat.ModEq.of_dvd hqm' hyr.1
            exact Nat.dvd_of_mod_eq_zero (hmod.symm.trans (Nat.mod_eq_zero_of_dvd hqyr))
          exact ⟨hqp, ⟨hq, hqm, by omega⟩, hqy⟩
        · rintro ⟨hqp, ⟨hq, hqm, _⟩, hqy⟩
          have hqm' : q ∣ m' := by
            rw [← hm_eq] at hqm
            exact (hq.dvd_mul.mp hqm).resolve_right (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h))
          have hqyr : q ∣ yr := by
            have hmod : yr % q = y % q := Nat.ModEq.of_dvd hqm' hyr.1
            exact Nat.dvd_of_mod_eq_zero (hmod.trans (Nat.mod_eq_zero_of_dvd hqy))
          exact ⟨⟨hq, hqm, by omega⟩, hqyr⟩
      have hcard_r : (m.primeFactors.filter (fun q => q ∣ yr)).card = c := by
        rw [hpf_r, Finset.card_erase_of_mem hp_filt, hc]; omega
      exact ih m yr hm2 hml hsq hcard_r
    -- Combine via `resClass_split_prime`
    have hcomb := inSpan_add hspan_m' (inSpan_sum (Finset.Ico 1 p)
      (fun r => resClass m (Nat.chineseRemainder hco y r).val) hspan_r)
    have heq_fn : (fun i => resClass m' y i +
        ∑ r ∈ Finset.Ico 1 p, resClass m (Nat.chineseRemainder hco y r).val i) = resClass m y := by
      funext i
      have hsp := resClass_split_prime hp hco y i
      rw [hm_eq] at hsp
      have hrange : Finset.range p = insert 0 (Finset.Ico 1 p) := by
        have hp_pos := hp.pos
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      have h0not : (0 : ℕ) ∉ Finset.Ico 1 p := by simp
      rw [hrange, Finset.sum_insert h0not] at hsp
      -- Show `y₀ ≡ y [MOD m]` since `p ∣ y`
      have hy0_eq : resClass m (Nat.chineseRemainder hco y 0).val i = resClass m y i := by
        have hcr0 := (Nat.chineseRemainder hco y 0).property
        have hmodp : (Nat.chineseRemainder hco y 0).val ≡ y [MOD p] := by
          have : (0 : ℕ) ≡ y [MOD p] := by
            show 0 % p = y % p; rw [Nat.zero_mod, Nat.mod_eq_zero_of_dvd hpy]
          exact hcr0.2.trans this
        have hmodm : (Nat.chineseRemainder hco y 0).val ≡ y [MOD m] :=
          hm_eq ▸ (Nat.modEq_and_modEq_iff_modEq_mul hco).mp ⟨hcr0.1, hmodp⟩
        simp only [resClass, show (Nat.chineseRemainder hco y 0).val % m = y % m from hmodm]
      rw [hy0_eq] at hsp
      rw [hsp, add_assoc, zmod2_add_self, add_zero]
    rwa [heq_fn] at hcomb

/-- **Robson '96 Lemma 3 (`ShiftClosed` for the squarefree family):** whenever `2 ≤ l`,
`sqfreeChi l` is shift-closed. -/
theorem sqfreeChi_shiftClosed {l : ℕ} (hl : 2 ≤ l) : ShiftClosed (sqfreeChi l) := by
  intro a
  obtain ⟨hm2, hml, _, hsq, _⟩ := mem_sqfreeFamily.mp a.2
  have hspan := resClass_inSpan_sqfree hl _ a.1.2 ((a.1.1 % a.1.2 + a.1.2 - 1) % a.1.2)
    hm2 hml hsq rfl
  obtain ⟨T, hT⟩ := hspan
  exact ⟨T, fun i => by rw [sqfreeChi, resClass_succ a.1.2 (by omega), hT i]⟩

/-- A word with a single `1` at position `k` (`0^k 1`). -/
private def wordAt (k : ℕ) : List Bool :=
  List.replicate k false ++ [true]

/-- `par P (wordAt k) = P k`. -/
@[simp] private theorem par_wordAt (P : ℕ → ZMod 2) (k : ℕ) : par P (wordAt k) = P k := by
  simp [wordAt, par_replicate_false_append]

/-- Any finite sum of achievable result vectors is achievable. -/
private theorem res_sum_achievable {ι α : Type*} (χ : ι → ℕ → ZMod 2) (S : Finset α)
    (w : α → List Bool) : ∃ u : List Bool, res χ u = ∑ a ∈ S, res χ (w a) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by funext s; simp [res]⟩
  | insert a S ha ih =>
    obtain ⟨u, hu⟩ := ih
    obtain ⟨t, ht⟩ := res_add_achievable χ (w a) u
    exact ⟨t, by rw [ht, hu, Finset.sum_insert ha]⟩

/-- **Robson '96 Lemma 2 for the squarefree family:** every unit vector `e_a` is achieved by a
binary word, so `res (sqfreeChi l)` is surjective (`2^{|S(l)|}` equivalence classes). -/
theorem sqfreeChi_surjective {l : ℕ} (hl : 2 ≤ l) : Function.Surjective (res (sqfreeChi l)) := by
  apply res_surjective_of_basis
  intro a
  obtain ⟨⟨x, m⟩, ha⟩ := a
  obtain ⟨hm2, hml, hxm, hsq, hco_or⟩ := mem_sqfreeFamily.mp ha
  dsimp only at hm2 hml hxm hsq hco_or
  -- Case 1: `(0, 2)` is hit uniquely by `[true]` (single `1` at position `0`)
  by_cases h02 : m = 2 ∧ x = 0
  · obtain ⟨rfl, rfl⟩ := h02
    refine ⟨[true], ?_⟩
    funext ⟨⟨y, m'⟩, hb⟩
    obtain ⟨hm'2, _, hym', _, hco'⟩ := mem_sqfreeFamily.mp hb
    dsimp only at hm'2 hym' hco'
    simp only [res, sqfreeChi, par_singleton_true, Pi.single_apply, Subtype.mk.injEq, Prod.mk.injEq]
    rcases hco' with hco' | ⟨rfl, rfl⟩
    · have hy0 : y ≠ 0 := by
        intro h; subst h; rw [Nat.coprime_zero_left] at hco'; omega
      have hne : ¬ (y = 0 ∧ m' = 2) := fun h => hy0 h.1
      simp only [resClass, Nat.zero_mod, Nat.mod_eq_of_lt hym', hne, ite_false]
      rw [ite_eq_right_iff]; intro h0; exact absurd h0.symm hy0
    · simp [resClass]
  -- Case 2: `(1, 2)` is hit uniquely by `wordAt A` with `A ≡ 1 (mod 2)` and `A ≡ 0 (mod q)` for odd primes `q ≤ l`
  by_cases h12 : m = 2 ∧ x = 1
  · obtain ⟨rfl, rfl⟩ := h12
    let L := (Finset.range (l + 1)).filter Nat.Prime
    obtain ⟨A, hA⟩ := crt_prime_finset L (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q => if q = 2 then 1 else 0)
    have hA2 : A % 2 = 1 := by
      have h2L : 2 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
      simpa using hA 2 h2L
    refine ⟨wordAt A, ?_⟩
    funext ⟨⟨y, m'⟩, hb⟩
    obtain ⟨hm'2, hm'l, hym', hsq', hco'⟩ := mem_sqfreeFamily.mp hb
    dsimp only at hm'2 hm'l hym' hsq' hco'
    simp only [res, sqfreeChi, par_wordAt, Pi.single_apply, Subtype.mk.injEq, Prod.mk.injEq]
    by_cases hm'eq : m' = 2
    · subst hm'eq
      have hy : y = 0 ∨ y = 1 := by omega
      rcases hy with rfl | rfl <;> simp [resClass, hA2]
    · have hne : ¬ (y = 1 ∧ m' = 2) := fun h => hm'eq h.2
      simp only [hne, ite_false]
      -- `m' ≠ 2` squarefree and `≥ 2` has an odd prime factor `q ≤ l`
      have hodd : ∃ q ∈ m'.primeFactors, q ≠ 2 := by
        by_contra hall
        push Not at hall
        have hsub : m'.primeFactors ⊆ {2} := fun q hq => Finset.mem_singleton.mpr (hall q hq)
        have hne_pf : m'.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
        have hpeq : m'.primeFactors = {2} :=
          Finset.Subset.antisymm hsub (fun q hq => by
            obtain ⟨r, hr⟩ := hne_pf
            rw [Finset.mem_singleton.mp hq, ← hall r hr]; exact hr)
        have hm'2eq := Nat.prod_primeFactors_of_squarefree hsq'
        rw [hpeq, Finset.prod_singleton] at hm'2eq
        exact hm'eq hm'2eq.symm
      obtain ⟨q, hq_pf, hq2⟩ := hodd
      have hq : q.Prime := (Nat.mem_primeFactors.mp hq_pf).1
      have hqm' : q ∣ m' := (Nat.mem_primeFactors.mp hq_pf).2.1
      have hqL : q ∈ L := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega) hqm'; omega), hq⟩
      have hAq : A % q = 0 := by simpa [hq2] using hA q hqL
      have hco_ym' : Nat.Coprime y m' := hco'.resolve_right (fun h => hm'eq h.1)
      have hqy : ¬ q ∣ y := fun hd =>
        hq.ne_one (Nat.dvd_one.mp (hco_ym'.gcd_eq_one ▸ Nat.dvd_gcd hd hqm'))
      simp only [resClass]
      rw [ite_eq_right_iff]
      intro heq
      have hmodq : A % q = y % q := Nat.ModEq.of_dvd hqm' heq
      exact False.elim (hqy (Nat.dvd_of_mod_eq_zero (hmodq.symm.trans hAq)))
  -- Case 3: `m ≠ 2` and `Nat.Coprime x m`
  · have hm_ne2 : m ≠ 2 := by
      intro h; subst h; omega
    have hco_xm : Nat.Coprime x m := hco_or.resolve_right (fun h => hm_ne2 h.1)
    let P := m.primeFactors
    let L := (Finset.range (l + 1)).filter Nat.Prime
    have hPL : P ⊆ L := fun p hp => by
      have hp' := Nat.mem_primeFactors.mp hp
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega) hp'.2.1; omega), hp'.1⟩
    have hpos_ex : ∀ A : Finset ℕ, ∃ k : ℕ, ∀ q ∈ L, k % q = (if q ∈ A then x else 0) % q :=
      fun A => crt_prime_finset L (fun q hq => (Finset.mem_filter.mp hq).2)
        (fun q => if q ∈ A then x else 0)
    choose pos hpos using hpos_ex
    obtain ⟨u, hu⟩ := res_sum_achievable (sqfreeChi l) P.powerset (fun A => wordAt (pos A))
    refine ⟨u, ?_⟩
    rw [hu]
    funext ⟨⟨y, m'⟩, hb⟩
    rw [Finset.sum_apply]
    simp only [res, sqfreeChi, par_wordAt, Pi.single_apply, Subtype.mk.injEq, Prod.mk.injEq]
    obtain ⟨hm'2, hm'l, hym', hsq', hco'⟩ := mem_sqfreeFamily.mp hb
    dsimp only at hm'2 hm'l hym' hsq' hco'
    -- Subcase 3a: `(y, m') = (0, 2)`
    by_cases hb02 : m' = 2 ∧ y = 0
    · obtain ⟨rfl, rfl⟩ := hb02
      have hne : ¬ (0 = x ∧ 2 = m) := fun h => hm_ne2 h.2.symm
      simp only [hne, ite_false]
      have h2L : 2 ∈ L := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩
      by_cases h2P : 2 ∈ P
      · -- `2 ∈ P` and `m ≠ 2` squarefree, so `|P| ≥ 2` and `x % 2 = 1`
        have hx2 : x % 2 = 1 := by
          have h2m : 2 ∣ m := (Nat.mem_primeFactors.mp h2P).2.1
          have h2nx : ¬ 2 ∣ x := fun hd =>
            Nat.prime_two.ne_one (Nat.dvd_one.mp (hco_xm.gcd_eq_one ▸ Nat.dvd_gcd hd h2m))
          omega
        have hP2 : 2 ≤ P.card := by
          by_contra hlt
          have hcard1 : P.card = 1 := by
            have := Finset.card_pos.mpr ⟨2, h2P⟩; omega
          have hPeq : P = {2} := (Finset.eq_singleton_iff_unique_mem.mpr ⟨h2P, fun q hq => by
            by_contra hq2
            have h2le : 2 ≤ P.card := Finset.one_lt_card.mpr ⟨2, h2P, q, hq, Ne.symm hq2⟩
            omega⟩)
          have hpm := Nat.prod_primeFactors_of_squarefree hsq
          change ∏ p ∈ P, p = m at hpm
          rw [hPeq, Finset.prod_singleton] at hpm
          exact hm_ne2 hpm.symm
        have hsum_eq : ∑ A ∈ P.powerset, resClass 2 0 (pos A) =
            ((P.powerset.filter (fun A => 2 ∉ A)).card : ZMod 2) := by
          rw [Finset.card_filter, Nat.cast_sum]
          apply Finset.sum_congr rfl
          intro A _
          have hA2 := hpos A 2 h2L
          by_cases h2A : 2 ∈ A <;> simp [resClass, hA2, h2A, hx2]
        rw [hsum_eq]
        have hfilt_eq : P.powerset.filter (fun A => 2 ∉ A) = (P.erase 2).powerset := by
          ext A
          simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
        rw [hfilt_eq, Finset.card_powerset, Finset.card_erase_of_mem h2P]
        have heven : 2 ∣ 2 ^ (P.card - 1) := dvd_pow_self 2 (by omega)
        exact (ZMod.natCast_eq_zero_iff _ 2).mpr heven
      · -- `2 ∉ P`, so every `A ∈ P.powerset` has `2 ∉ A`, hence `pos A % 2 = 0`
        have hsum_eq : ∑ A ∈ P.powerset, resClass 2 0 (pos A) = (P.powerset.card : ZMod 2) := by
          trans ∑ _A ∈ P.powerset, (1 : ZMod 2)
          · apply Finset.sum_congr rfl
            intro A hA
            have h2nA : 2 ∉ A := fun h => h2P (Finset.mem_powerset.mp hA h)
            have hA2 := hpos A 2 h2L
            simp [resClass, hA2, h2nA]
          · simp

        rw [hsum_eq, Finset.card_powerset]
        have hPpos : 0 < P.card := Finset.card_pos.mpr (Nat.nonempty_primeFactors.mpr (by omega))
        exact (ZMod.natCast_eq_zero_iff _ 2).mpr (dvd_pow_self 2 (by omega))
    -- Subcase 3b: `Nat.Coprime y m'`
    · have hco_ym' : Nat.Coprime y m' := hco'.resolve_right (fun h => hb02 h)
      -- Split on `m' = m` vs `∃ p ∈ P, p ∉ m'.primeFactors` vs `∃ q ∈ m'.primeFactors, q ∉ P`
      by_cases hm_eq : m' = m
      · rw [hm_eq] at hym' hco_ym' ⊢
        rw [Finset.sum_eq_single P]
        · have hmodP : pos P % m = x % m :=
            mod_eq_of_forall_primeFactors_squarefree hsq fun p hp => by
              have hpP : p ∈ P := hp
              simpa [hpP] using hpos P p (hPL hp)
          simp only [resClass, hmodP, Nat.mod_eq_of_lt hxm, Nat.mod_eq_of_lt hym', and_true]
          by_cases hxy : y = x
          · subst hxy; simp
          · simp [hxy, Ne.symm hxy]
        · intro A hA hAP
          have hne_sub : ∃ p ∈ P, p ∉ A := by
            by_contra hall
            push Not at hall
            exact hAP (Finset.Subset.antisymm (Finset.mem_powerset.mp hA) hall)
          obtain ⟨p, hpP, hpnA⟩ := hne_sub
          have hp : p.Prime := (Nat.mem_primeFactors.mp hpP).1
          have hpm : p ∣ m := (Nat.mem_primeFactors.mp hpP).2.1
          have hAp : pos A % p = 0 := by simpa [hpnA] using hpos A p (hPL hpP)
          have hpy : ¬ p ∣ y := fun hd =>
            hp.ne_one (Nat.dvd_one.mp (hco_ym'.gcd_eq_one ▸ Nat.dvd_gcd hd hpm))
          simp only [resClass]
          rw [ite_eq_right_iff]
          intro heq
          have hmodp : pos A % p = y % p := Nat.ModEq.of_dvd hpm heq
          exact False.elim (hpy (Nat.dvd_of_mod_eq_zero (hmodp.symm.trans hAp)))
        · intro h; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h
      · have hne : ¬ (y = x ∧ m' = m) := fun h => hm_eq h.2
        simp only [hne, ite_false]
        by_cases hex_p : ∃ p ∈ P, p ∉ m'.primeFactors
        · -- Involution: pair `A` (with `p ∉ A`) with `insert p A`
          obtain ⟨p, hpP, hpn⟩ := hex_p
          rw [← Finset.sum_filter_add_sum_filter_not P.powerset (fun A => p ∈ A)]
          have hbij : ∑ A ∈ P.powerset.filter (fun A => p ∈ A), resClass m' y (pos A) =
              ∑ A ∈ P.powerset.filter (fun A => p ∉ A), resClass m' y (pos A) := by
            refine Finset.sum_nbij (fun A => A.erase p) ?_ ?_ ?_ ?_
            · intro A hA
              simp only [Finset.mem_filter, Finset.mem_powerset] at hA ⊢
              exact ⟨(Finset.erase_subset p A).trans hA.1, Finset.notMem_erase p A⟩
            · intro A₁ hA₁ A₂ hA₂ heq
              rw [Finset.mem_coe, Finset.mem_filter] at hA₁ hA₂
              have h1 := Finset.insert_erase hA₁.2
              have h2 := Finset.insert_erase hA₂.2
              dsimp only at heq
              rw [← h1, ← h2, heq]
            · intro B hB
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset] at hB
              refine ⟨insert p B, ?_, Finset.erase_insert hB.2⟩
              rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.insert_subset hpP hB.1, Finset.mem_insert_self p B⟩
            · intro A _
              have hmod : pos A % m' = pos (A.erase p) % m' :=
                mod_eq_of_forall_primeFactors_squarefree hsq' fun q hq => by
                  have hq_info := Nat.mem_primeFactors.mp hq
                  have hqL : q ∈ L := Finset.mem_filter.mpr
                    ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega) hq_info.2.1; omega),
                      hq_info.1⟩
                  have hqp : q ≠ p := fun h => hpn (h ▸ hq)
                  rw [hpos A q hqL, hpos (A.erase p) q hqL]
                  simp [Finset.mem_erase, hqp]
              simp only [resClass, hmod]
          rw [hbij, zmod2_add_self]
        · -- `P ⊆ m'.primeFactors`, and since `m' ≠ m` squarefree, `∃ q ∈ m'.primeFactors \ P`
          push Not at hex_p
          have hex_q : ∃ q ∈ m'.primeFactors, q ∉ P := by
            by_contra hall
            push Not at hall
            have hpeq : m'.primeFactors = P := Finset.Subset.antisymm hall hex_p
            have h1 := Nat.prod_primeFactors_of_squarefree hsq'
            have h2 := Nat.prod_primeFactors_of_squarefree hsq
            rw [hpeq] at h1
            exact hm_eq (h1.symm.trans h2)
          obtain ⟨q, hqm'_pf, hqnP⟩ := hex_q
          have hq : q.Prime := (Nat.mem_primeFactors.mp hqm'_pf).1
          have hqm' : q ∣ m' := (Nat.mem_primeFactors.mp hqm'_pf).2.1
          have hqL : q ∈ L := Finset.mem_filter.mpr
            ⟨Finset.mem_range.mpr (by have := Nat.le_of_dvd (by omega) hqm'; omega), hq⟩
          have hqy : ¬ q ∣ y := fun hd =>
            hq.ne_one (Nat.dvd_one.mp (hco_ym'.gcd_eq_one ▸ Nat.dvd_gcd hd hqm'))
          apply Finset.sum_eq_zero
          intro A hA
          have hqnA : q ∉ A := fun h => hqnP (Finset.mem_powerset.mp hA h)
          have hAq : pos A % q = 0 := by simpa [hqnA] using hpos A q hqL
          simp only [resClass]
          rw [ite_eq_right_iff]
          intro heq
          have hmodq : pos A % q = y % q := Nat.ModEq.of_dvd hqm' heq
          exact False.elim (hqy (Nat.dvd_of_mod_eq_zero (hmodq.symm.trans hAq)))

/-- **Robson '96 Main Theorem (squarefree family, combinatorial form):**
for any `l ≥ 2` and any two distinct binary words of equal length `N ≤ (sqfreeFamily l).card`,
there exists a squarefree modulus `2 ≤ m ≤ l` and residue `r < m` (with `gcd(r, m) = 1` or
`(m = 2, r = 0)`) such that Robson's `2m`-state solvable-group permutation machine `M_{r,m}`
separates `w` and `x`. -/
theorem robson96_sqfree_parity_machines_separate {l : ℕ} (hl : 2 ≤ l) {w x : List Bool}
    (hlen : w.length = x.length) (hN : w.length ≤ (sqfreeFamily l).card) (hne : w ≠ x) :
    ∃ (m r : ℕ) (hm : 0 < m), 2 ≤ m ∧ m ≤ l ∧ Squarefree m ∧ r < m ∧
      (Nat.Coprime r m ∨ (m = 2 ∧ r = 0)) ∧ Separates (robsonMachine m hm r) w x := by
  have hcard : Fintype.card (sqfreeFamily l) = (sqfreeFamily l).card := Fintype.card_coe _
  obtain ⟨⟨⟨r, m⟩, ha⟩, hs⟩ := engine_separates (sqfreeChi_shiftClosed hl) (sqfreeChi_surjective hl)
    hlen (hcard.symm ▸ hN) hne
  obtain ⟨hm2, hml, hrm, hsq, hco⟩ := mem_sqfreeFamily.mp ha
  exact ⟨m, r, by omega, hm2, hml, hsq, hrm, hco, robsonMachine_separates_of_par_ne m (by omega) r hs⟩

/-! ### Elementary Counting Proof of Robson '96 Lemma 6 (`|sqfreeFamily l| ≥ l² / 40`) -/

/-- All candidate pairs `(x, m)` with `2 ≤ m ≤ l` and `0 ≤ x < m`. -/
private def allPairs (l : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (l + 1) ×ˢ Finset.range (l + 1)).filter fun xm => 2 ≤ xm.2 ∧ xm.1 < xm.2

/-- Exact cardinality of `allPairs l`: `2 * |allPairs l| + 2 = l * (l + 1)` for `l ≥ 1`. -/
private theorem two_mul_card_allPairs {l : ℕ} (hl : 1 ≤ l) :
    2 * (allPairs l).card + 2 = l * (l + 1) := by
  have hfib : (allPairs l).card = ∑ m ∈ Finset.Icc 2 l, m := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.snd) (t := Finset.Icc 2 l)]
    · apply Finset.sum_congr rfl
      intro m hm
      have hml : 2 ≤ m ∧ m ≤ l := Finset.mem_Icc.mp hm
      have heq : (allPairs l).filter (fun xm => xm.2 = m) = (Finset.range m).image (fun x => (x, m)) := by
        ext ⟨x, m'⟩
        simp only [Finset.mem_filter, allPairs, Finset.mem_product, Finset.mem_range,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, _⟩, _, hlt⟩, rfl⟩; exact ⟨x, hlt, rfl, rfl⟩
        · rintro ⟨y, hlt, rfl, rfl⟩; exact ⟨⟨⟨by omega, by omega⟩, hml.1, hlt⟩, rfl⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
    · intro xm hxm
      rw [Finset.mem_coe] at hxm
      simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hxm
      apply Finset.mem_coe.mpr
      exact Finset.mem_Icc.mpr ⟨hxm.2.1, by omega⟩
  rw [hfib]
  have hsum : ∀ n : ℕ, 1 ≤ n → 2 * ∑ m ∈ Finset.Icc 2 n, m + 2 = n * (n + 1) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ n ih =>
      intro _
      rcases Nat.eq_zero_or_pos n with rfl | hn'
      · decide
      · have hIcc : Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have h := ih hn'
        nlinarith
  exact hsum l hl

/-- Triangular sum `2 * ∑_{k=1}^K k = K * (K + 1)`. -/
private theorem two_mul_sum_Icc (K : ℕ) : 2 * ∑ k ∈ Finset.Icc 1 K, k = K * (K + 1) := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hIcc : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
    ring

/-- Sum of odd numbers `∑_{k=0}^{K-1} (2k + 1) = K^2`. -/
private theorem sum_range_odd (K : ℕ) : ∑ k ∈ Finset.range K, (2 * k + 1) = K * K := by
  induction K with
  | zero => simp
  | succ K ih => rw [Finset.sum_range_succ, ih]; ring

/-- Telescoping bound on reciprocal odd squares:
`∑_{j ∈ Ico 3 n} 1 / (2j + 1)^2 ≤ 1 / 10 - 1 / (2 * (2 * n - 1))` for `3 ≤ n`. -/
private theorem sum_inv_odd_sq_le {n : ℕ} (hn : 3 ≤ n) :
    ∑ j ∈ Finset.Ico 3 n, (1 : ℚ) / ((2 * j + 1 : ℚ) ^ 2) ≤
      (1 : ℚ) / 10 - 1 / (2 * (2 * (n : ℚ) - 1)) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h3 | hgt
    · have hn2 : n = 2 := by omega
      subst hn2; norm_num
    · have hIco : Finset.Ico 3 (n + 1) = insert n (Finset.Ico 3 n) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp)]
      have h1 := ih (by omega)
      have hn3 : (3 : ℚ) ≤ (n : ℚ) := by exact_mod_cast (show 3 ≤ n by omega)
      have hstep : (1 : ℚ) / ((2 * (n : ℚ) + 1) ^ 2) ≤
          1 / (2 * (2 * (n : ℚ) - 1)) - 1 / (2 * (2 * ((n + 1 : ℕ) : ℚ) - 1)) := by
        push_cast
        have hp1 : (0 : ℚ) < 2 * (n : ℚ) + 1 := by linarith
        have hp2 : (0 : ℚ) < 2 * (n : ℚ) - 1 := by linarith
        have hp3 : (0 : ℚ) < 2 * (2 * (n : ℚ) - 1) := by linarith
        have hp4 : (0 : ℚ) < 2 * (2 * ((n : ℚ) + 1) - 1) := by linarith
        rw [div_sub_div _ _ hp3.ne' hp4.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

/-- Bad pairs with `p² ∣ m`: cardinality is `p² * K * (K + 1) / 2` where `K = l / (p * p)`. -/
private theorem card_badSq_le (l p : ℕ) (hp : 1 ≤ p) :
    (((allPairs l).filter (fun xm => p * p ∣ xm.2)).card : ℚ) ≤
      (l : ℚ) ^ 2 / (2 * (p : ℚ) ^ 2) + (l : ℚ) / 2 := by
  let K := l / (p * p)
  have hcard : ((allPairs l).filter (fun xm => p * p ∣ xm.2)).card ≤
      ∑ k ∈ Finset.Icc 1 K, k * (p * p) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun xm => xm.2 / (p * p)) (t := Finset.Icc 1 K)]
    · apply Finset.sum_le_sum
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hsub : ((allPairs l).filter (fun xm => p * p ∣ xm.2)).filter
          (fun xm => xm.2 / (p * p) = k) ⊆ (Finset.range (k * (p * p))).image (fun x => (x, k * (p * p))) := by
        intro ⟨x, m⟩ h
        simp only [Finset.mem_filter, allPairs, Finset.mem_product, Finset.mem_range] at h
        have hm : m = k * (p * p) := by
          have := Nat.div_mul_cancel h.1.2
          rw [h.2] at this; exact this.symm
        exact Finset.mem_image.mpr ⟨x, Finset.mem_range.mpr (hm ▸ h.1.1.2.2), Prod.ext rfl hm.symm⟩
      exact (Finset.card_le_card hsub).trans (by
        rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range])
    · intro ⟨x, m⟩ h
      rw [Finset.mem_coe] at h
      simp only [Finset.mem_filter, allPairs, Finset.mem_product, Finset.mem_range] at h
      apply Finset.mem_coe.mpr
      apply Finset.mem_Icc.mpr
      have hpp : 0 < p * p := by positivity
      have h1 : 1 ≤ m / (p * p) := by
        obtain ⟨q, rfl⟩ := h.2
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · simp at h
        · rw [Nat.mul_div_cancel_left q hpp]; exact hq
      exact ⟨h1, Nat.div_le_div_right (by omega)⟩
  have hsum : 2 * ∑ k ∈ Finset.Icc 1 K, k * (p * p) = (p * p) * (K * (K + 1)) := by
    rw [← Finset.sum_mul, mul_comm (∑ _ ∈ _, _), ← mul_assoc, mul_comm 2, mul_assoc,
      two_mul_sum_Icc]
  have hK : (K : ℚ) * ((p : ℚ) ^ 2) ≤ (l : ℚ) := by
    have hnat : K * (p * p) ≤ l := Nat.div_mul_le_self l (p * p)
    have hq : ((K * (p * p) : ℕ) : ℚ) ≤ (l : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    nlinarith
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hcard_q : (2 : ℚ) * (((allPairs l).filter (fun xm => p * p ∣ xm.2)).card : ℚ) ≤
      (p : ℚ) ^ 2 * ((K : ℚ) * ((K : ℚ) + 1)) := by
    have hnat : 2 * ((allPairs l).filter (fun xm => p * p ∣ xm.2)).card ≤
        (p * p) * (K * (K + 1)) := hsum ▸ Nat.mul_le_mul_left 2 hcard
    have hq : ((2 * ((allPairs l).filter (fun xm => p * p ∣ xm.2)).card : ℕ) : ℚ) ≤
        (((p * p) * (K * (K + 1)) : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    linarith
  have hsq_b : (p : ℚ) ^ 2 * (K : ℚ) ^ 2 ≤ (l : ℚ) ^ 2 / (p : ℚ) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    have h0 : ((K : ℚ) * (p : ℚ) ^ 2) ^ 2 ≤ (l : ℚ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hK 2
    nlinarith
  have hstep : (p : ℚ) ^ 2 * ((K : ℚ) * ((K : ℚ) + 1)) =
      (p : ℚ) ^ 2 * (K : ℚ) ^ 2 + (K : ℚ) * (p : ℚ) ^ 2 := by ring
  have h2 : (l : ℚ) ^ 2 / (2 * (p : ℚ) ^ 2) = (l : ℚ) ^ 2 / (p : ℚ) ^ 2 / 2 := by ring
  linarith

/-- Bad pairs with `p ∣ m` and `p ∣ x`: cardinality is `≤ K * (K + 1) / 2` where `K = l / p`. -/
private theorem card_badGcd_le (l p : ℕ) (hp : 1 ≤ p) :
    (((allPairs l).filter (fun xm => p ∣ xm.2 ∧ p ∣ xm.1)).card : ℚ) ≤
      (l : ℚ) ^ 2 / (2 * (p : ℚ) ^ 2) + (l : ℚ) / (2 * (p : ℚ)) := by
  let K := l / p
  have hcard : ((allPairs l).filter (fun xm => p ∣ xm.2 ∧ p ∣ xm.1)).card ≤
      ∑ k ∈ Finset.Icc 1 K, k := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun xm => xm.2 / p) (t := Finset.Icc 1 K)]
    · apply Finset.sum_le_sum
      intro k hk
      have hsub : ((allPairs l).filter (fun xm => p ∣ xm.2 ∧ p ∣ xm.1)).filter
          (fun xm => xm.2 / p = k) ⊆ (Finset.range k).image (fun j => (j * p, k * p)) := by
        intro ⟨x, m⟩ h
        simp only [Finset.mem_filter, allPairs, Finset.mem_product, Finset.mem_range] at h
        have hm : m = k * p := by
          have := Nat.div_mul_cancel h.1.2.1; rw [h.2] at this; exact this.symm
        obtain ⟨j, hj⟩ := h.1.2.2
        have hjlt : j < k := by
          have : p * j < k * p := hj ▸ hm ▸ h.1.1.2.2
          rw [mul_comm] at this
          exact Nat.lt_of_mul_lt_mul_right this
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hjlt,
          Prod.ext (by rw [hj, mul_comm]) hm.symm⟩
      exact (Finset.card_le_card hsub).trans (by
        rw [Finset.card_image_of_injective _ (fun a b h =>
          Nat.eq_of_mul_eq_mul_right hp (Prod.mk.inj h).1), Finset.card_range])
    · intro ⟨x, m⟩ h
      rw [Finset.mem_coe] at h
      simp only [Finset.mem_filter, allPairs, Finset.mem_product, Finset.mem_range] at h
      apply Finset.mem_coe.mpr
      apply Finset.mem_Icc.mpr
      have h1 : 1 ≤ m / p := by
        obtain ⟨q, rfl⟩ := h.2.1
        rcases Nat.eq_zero_or_pos q with rfl | hq
        · simp at h
        · rw [Nat.mul_div_cancel_left q hp]; exact hq
      exact ⟨h1, Nat.div_le_div_right (by omega)⟩
  have hK : (K : ℚ) ≤ (l : ℚ) / (p : ℚ) := by
    rw [le_div_iff₀ (by exact_mod_cast hp)]
    have : K * p ≤ l := Nat.div_mul_le_self l p
    exact_mod_cast this
  have hcard_q : (2 : ℚ) * (((allPairs l).filter (fun xm => p ∣ xm.2 ∧ p ∣ xm.1)).card : ℚ) ≤
      (K : ℚ) * ((K : ℚ) + 1) := by
    have hnat : 2 * ((allPairs l).filter (fun xm => p ∣ xm.2 ∧ p ∣ xm.1)).card ≤ K * (K + 1) :=
      (two_mul_sum_Icc K) ▸ Nat.mul_le_mul_left 2 hcard
    have hq : ((2 * ((allPairs l).filter (fun xm => p ∣ xm.2 ∧ p ∣ xm.1)).card : ℕ) : ℚ) ≤
        ((K * (K + 1) : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    exact hq
  have hpq : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have hK2 : (K : ℚ) ^ 2 ≤ (l : ℚ) ^ 2 / (p : ℚ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) hK 2
    rwa [div_pow] at this
  have h1 : (K : ℚ) * ((K : ℚ) + 1) = (K : ℚ) ^ 2 + (K : ℚ) := by ring
  rw [h1] at hcard_q
  have h2 : (l : ℚ) ^ 2 / (2 * (p : ℚ) ^ 2) + (l : ℚ) / (2 * (p : ℚ)) =
      ((l : ℚ) ^ 2 / (p : ℚ) ^ 2 + (l : ℚ) / (p : ℚ)) / 2 := by ring
  linarith

/-- Combined `p = 2` bad pairs (`4 ∣ m` or `m % 4 = 2 ∧ 2 ∣ x`): avoids double-counting
`4 ∣ m ∧ 2 ∣ x`, giving `(3 / 16) l² + (3 / 4) l + 1 / 4`. -/
private theorem card_bad2_le (l : ℕ) :
    (((allPairs l).filter (fun xm => 4 ∣ xm.2 ∨ (2 ∣ xm.2 ∧ 2 ∣ xm.1))).card : ℚ) ≤
      (3 : ℚ) / 16 * (l : ℚ) ^ 2 + (3 : ℚ) / 4 * (l : ℚ) + 1 / 4 := by
  let A := (allPairs l).filter (fun xm => 4 ∣ xm.2)
  let B := (allPairs l).filter (fun xm => xm.2 % 4 = 2 ∧ 2 ∣ xm.1)
  have hsub : (allPairs l).filter (fun xm => 4 ∣ xm.2 ∨ (2 ∣ xm.2 ∧ 2 ∣ xm.1)) ⊆ A ∪ B := by
    intro ⟨x, m⟩ h
    simp only [Finset.mem_filter, Finset.mem_union, A, B] at h ⊢
    rcases h.2 with h4 | ⟨h2m, h2x⟩
    · left; exact ⟨h.1, h4⟩
    · by_cases h4 : 4 ∣ m
      · left; exact ⟨h.1, h4⟩
      · right; exact ⟨h.1, by omega, h2x⟩
  have hA : (A.card : ℚ) ≤ (l : ℚ) ^ 2 / 8 + (l : ℚ) / 2 := by
    have h := card_badSq_le l 2 (by omega)
    norm_num at h
    exact h
  let K' := (l + 2) / 4
  have hB_nat : B.card ≤ K' * K' := by
    rw [← sum_range_odd K']
    rw [Finset.card_eq_sum_card_fiberwise (f := fun xm => xm.2 / 4) (t := Finset.range K')]
    · apply Finset.sum_le_sum
      intro k _
      have hsubk : B.filter (fun xm => xm.2 / 4 = k) ⊆
          (Finset.range (2 * k + 1)).image (fun j => (2 * j, 4 * k + 2)) := by
        intro ⟨x, m⟩ h
        simp only [Finset.mem_filter, B, allPairs, Finset.mem_product, Finset.mem_range] at h
        have hm : m = 4 * k + 2 := by omega
        obtain ⟨j, hj⟩ := h.1.2.2
        exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), Prod.ext hj.symm hm.symm⟩
      exact (Finset.card_le_card hsubk).trans (by
        rw [Finset.card_image_of_injective _ (fun a b h => by have := (Prod.mk.inj h).1; omega),
          Finset.card_range])
    · intro ⟨x, m⟩ h
      rw [Finset.mem_coe] at h
      simp only [B, Finset.mem_filter, allPairs, Finset.mem_product, Finset.mem_range] at h
      apply Finset.mem_coe.mpr
      exact Finset.mem_range.mpr (by dsimp only [K']; omega)
  have hK' : (K' : ℚ) ≤ ((l : ℚ) + 2) / 4 := by
    have : 4 * K' ≤ l + 2 := by omega
    have hq : ((4 * K' : ℕ) : ℚ) ≤ ((l + 2 : ℕ) : ℚ) := by exact_mod_cast this
    push_cast at hq
    linarith
  have hB : (B.card : ℚ) ≤ (l : ℚ) ^ 2 / 16 + (l : ℚ) / 4 + 1 / 4 := by
    have h1 : (B.card : ℚ) ≤ (K' : ℚ) ^ 2 := by
      have : (B.card : ℚ) ≤ ((K' * K' : ℕ) : ℚ) := by exact_mod_cast hB_nat
      push_cast at this; linarith
    have h2 : (K' : ℚ) ^ 2 ≤ (((l : ℚ) + 2) / 4) ^ 2 := pow_le_pow_left₀ (by positivity) hK' 2
    nlinarith
  have hunion : (((allPairs l).filter (fun xm => 4 ∣ xm.2 ∨ (2 ∣ xm.2 ∧ 2 ∣ xm.1))).card : ℚ) ≤
      (A.card : ℚ) + (B.card : ℚ) := by
    have hnat : ((allPairs l).filter (fun xm => 4 ∣ xm.2 ∨ (2 ∣ xm.2 ∧ 2 ∣ xm.1))).card ≤
        A.card + B.card := (Finset.card_le_card hsub).trans (Finset.card_union_le A B)
    exact_mod_cast hnat
  linarith

/-- **Robson '96 Lemma 6 (`|S(l)| = Ω(l²)`):** for every `l ≥ 4000`,
`40 * (sqfreeFamily l).card ≥ l * l`. -/
theorem card_sqfreeFamily_ge {l : ℕ} (hl : 4000 ≤ l) :
    l * l ≤ 40 * (sqfreeFamily l).card := by
  let oddP := (Finset.range (l + 1)).filter (fun p => p.Prime ∧ 3 ≤ p)
  let bad2 := (allPairs l).filter (fun xm => 4 ∣ xm.2 ∨ (2 ∣ xm.2 ∧ 2 ∣ xm.1))
  let badSq := fun p => (allPairs l).filter (fun xm => p * p ∣ xm.2)
  let badGcd := fun p => (allPairs l).filter (fun xm => p ∣ xm.2 ∧ p ∣ xm.1)
  have hcover : allPairs l \ sqfreeFamily l ⊆
      bad2 ∪ (oddP.biUnion badSq) ∪ (oddP.biUnion badGcd) := by
    intro ⟨x, m⟩ h
    rw [Finset.mem_sdiff] at h
    obtain ⟨hall, hnot⟩ := h
    simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hall
    obtain ⟨⟨_, hml⟩, hm2, hxm⟩ := hall
    have hbad : ¬ Squarefree m ∨ ¬ Nat.Coprime x m := by
      by_contra hok
      push Not at hok
      exact hnot (mem_sqfreeFamily.mpr ⟨hm2, by omega, hxm, hok.1, Or.inl hok.2⟩)
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, bad2, badSq, badGcd, oddP,
      Finset.mem_range]
    have hall' : (x, m) ∈ allPairs l := by
      simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, hml⟩, hm2, hxm⟩
    rcases hbad with hnsq | hnco
    · rw [Nat.squarefree_iff_prime_squarefree] at hnsq
      push Not at hnsq
      obtain ⟨p, hp, hpp⟩ := hnsq
      by_cases hp2 : p = 2
      · subst hp2; left; left; exact ⟨hall', Or.inl hpp⟩
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hpl : p ≤ l := (Nat.le_mul_self p).trans ((Nat.le_of_dvd (by omega) hpp).trans (by omega))
        left; right; exact ⟨p, ⟨by omega, hp, hp3⟩, hall', hpp⟩
    · have hgcd : 1 < Nat.gcd x m := by
        have hpos : 0 < Nat.gcd x m := Nat.gcd_pos_of_pos_right x (by omega)
        have hne1 : Nat.gcd x m ≠ 1 := hnco
        omega
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd x m ≠ 1)
      have hpx : p ∣ x := hpd.trans (Nat.gcd_dvd_left x m)
      have hpm : p ∣ m := hpd.trans (Nat.gcd_dvd_right x m)
      by_cases hp2 : p = 2
      · subst hp2; left; left; exact ⟨hall', Or.inr ⟨hpm, hpx⟩⟩
      · have hp3 : 3 ≤ p := by have := hp.two_le; omega
        have hpl : p ≤ l := (Nat.le_of_dvd (by omega) hpm).trans (by omega)
        right; exact ⟨p, ⟨by omega, hp, hp3⟩, hall', hpm, hpx⟩
  -- Sum of `1 / p^2` over odd primes `p ≤ l` is `≤ 1/9 + 1/25 + 1/10`
  have hsum_inv_sq : ∑ p ∈ oddP, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / 9 + 1 / 25 + 1 / 10 := by
    let S := ({3, 5} : Finset ℕ) ∪ (Finset.Ico 3 (l + 1)).image (fun j => 2 * j + 1)
    have hsub : oddP ⊆ S := by
      intro p hp
      simp only [oddP, Finset.mem_filter, Finset.mem_range] at hp
      simp only [S, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_Ico]
      by_cases h3 : p = 3
      · left; left; exact h3
      · by_cases h5 : p = 5
        · left; right; exact h5
        · right
          have hodd : p % 2 = 1 := by
            have := hp.2.1.eq_two_or_odd; omega
          have hp7 : 7 ≤ p := by
            have : p ≠ 4 := by intro h; subst h; exact absurd hp.2.1 (by decide)
            have : p ≠ 6 := by intro h; subst h; exact absurd hp.2.1 (by decide)
            omega
          exact ⟨p / 2, ⟨by omega, by omega⟩, by omega⟩
    have hle1 : ∑ p ∈ oddP, (1 : ℚ) / (p : ℚ) ^ 2 ≤ ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    have hdisj : Disjoint ({3, 5} : Finset ℕ) ((Finset.Ico 3 (l + 1)).image (fun j => 2 * j + 1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp1
      simp only [Finset.mem_image, Finset.mem_Ico] at hp2
      obtain ⟨j, ⟨hj3, _⟩, rfl⟩ := hp2
      omega
    have hS_eq : ∑ p ∈ S, (1 : ℚ) / (p : ℚ) ^ 2 =
        1 / 9 + 1 / 25 + ∑ j ∈ Finset.Ico 3 (l + 1), (1 : ℚ) / ((2 * j + 1 : ℚ) ^ 2) := by
      rw [Finset.sum_union hdisj, Finset.sum_pair (by decide : (3 : ℕ) ≠ 5),
        Finset.sum_image (fun a _ b _ h => by omega)]
      norm_num
    have htel := sum_inv_odd_sq_le (n := l + 1) (by omega)
    have htail_pos : (0 : ℚ) ≤ 1 / (2 * (2 * ((l + 1 : ℕ) : ℚ) - 1)) := by
      have h3 : (3 : ℚ) ≤ ((l + 1 : ℕ) : ℚ) := by exact_mod_cast (show 3 ≤ l + 1 by omega)
      have hd : (0 : ℚ) < 2 * (2 * ((l + 1 : ℕ) : ℚ) - 1) := by linarith
      exact div_nonneg zero_le_one hd.le
    linarith
  -- Bound `∑_{p ∈ oddP} (badSq p).card`
  have hbadSq_sum : (∑ p ∈ oddP, ((badSq p).card : ℚ)) ≤
      (l : ℚ) ^ 2 / 2 * (1 / 9 + 1 / 25 + 1 / 10) + (Nat.sqrt l : ℚ) * (l : ℚ) / 2 := by
    let smallP := oddP.filter (fun p => p * p ≤ l)
    have hzero : ∀ p ∈ oddP, ¬ p * p ≤ l → (badSq p).card = 0 := by
      intro p _ hgt
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro ⟨x, m⟩ h
      simp only [badSq, Finset.mem_filter, allPairs, Finset.mem_product, Finset.mem_range] at h
      have := Nat.le_of_dvd (by omega) h.2
      omega
    have hsum_split : ∑ p ∈ oddP, ((badSq p).card : ℚ) = ∑ p ∈ smallP, ((badSq p).card : ℚ) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hns
      have hnot : ¬ p * p ≤ l := fun hle => hns (Finset.mem_filter.mpr ⟨hp, hle⟩)
      simp [hzero p hp hnot]
    rw [hsum_split]
    have h1 : ∑ p ∈ smallP, ((badSq p).card : ℚ) ≤
        ∑ p ∈ smallP, ((l : ℚ) ^ 2 / (2 * (p : ℚ) ^ 2) + (l : ℚ) / 2) :=
      Finset.sum_le_sum fun p hp => card_badSq_le l p (by
        have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2; omega)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at h1
    have hsmall_card : smallP.card ≤ Nat.sqrt l := by
      have hsub : smallP ⊆ Finset.Icc 1 (Nat.sqrt l) := by
        intro p hp
        simp only [smallP, oddP, Finset.mem_filter, Finset.mem_range] at hp
        exact Finset.mem_Icc.mpr ⟨by omega, Nat.le_sqrt.mpr hp.2⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    have hsmall_q : (smallP.card : ℚ) ≤ (Nat.sqrt l : ℚ) := by exact_mod_cast hsmall_card
    have hsq_part : ∑ p ∈ smallP, (l : ℚ) ^ 2 / (2 * (p : ℚ) ^ 2) ≤
        (l : ℚ) ^ 2 / 2 * (1 / 9 + 1 / 25 + 1 / 10) := by
      calc ∑ p ∈ smallP, (l : ℚ) ^ 2 / (2 * (p : ℚ) ^ 2)
          ≤ ∑ p ∈ oddP, (l : ℚ) ^ 2 / (2 * (p : ℚ) ^ 2) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
        _ = (l : ℚ) ^ 2 / 2 * ∑ p ∈ oddP, (1 : ℚ) / (p : ℚ) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ (l : ℚ) ^ 2 / 2 * (1 / 9 + 1 / 25 + 1 / 10) :=
            mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity)
    have hlin_part : (smallP.card : ℚ) * ((l : ℚ) / 2) ≤ (Nat.sqrt l : ℚ) * (l : ℚ) / 2 := by
      have hl0 : (0 : ℚ) ≤ (l : ℚ) := Nat.cast_nonneg l
      nlinarith
    linarith
  -- Bound `∑_{p ∈ oddP} (badGcd p).card`
  have hbadGcd_sum : (∑ p ∈ oddP, ((badGcd p).card : ℚ)) ≤
      (l : ℚ) ^ 2 / 2 * (1 / 9 + 1 / 25 + 1 / 10) + 50 * (l : ℚ) + (l : ℚ) ^ 2 / 200 := by
    have h1 : ∑ p ∈ oddP, ((badGcd p).card : ℚ) ≤
        ∑ p ∈ oddP, ((l : ℚ) ^ 2 / (2 * (p : ℚ) ^ 2) + (l : ℚ) / (2 * (p : ℚ))) :=
      Finset.sum_le_sum fun p hp => card_badGcd_le l p (by
        have := (Finset.mem_filter.mp hp).2.2; omega)
    rw [Finset.sum_add_distrib] at h1
    have hsq_part : ∑ p ∈ oddP, (l : ℚ) ^ 2 / (2 * (p : ℚ) ^ 2) ≤
        (l : ℚ) ^ 2 / 2 * (1 / 9 + 1 / 25 + 1 / 10) := by
      calc ∑ p ∈ oddP, (l : ℚ) ^ 2 / (2 * (p : ℚ) ^ 2)
          = (l : ℚ) ^ 2 / 2 * ∑ p ∈ oddP, (1 : ℚ) / (p : ℚ) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; ring
        _ ≤ (l : ℚ) ^ 2 / 2 * (1 / 9 + 1 / 25 + 1 / 10) :=
            mul_le_mul_of_nonneg_left hsum_inv_sq (by positivity)
    -- Split `∑_{p ∈ oddP} l / (2 p)` at `p ≤ 100` vs `p > 100`
    have hlin_split : ∑ p ∈ oddP, (l : ℚ) / (2 * (p : ℚ)) =
        ∑ p ∈ oddP.filter (fun p => p ≤ 100), (l : ℚ) / (2 * (p : ℚ)) +
        ∑ p ∈ oddP.filter (fun p => ¬ p ≤ 100), (l : ℚ) / (2 * (p : ℚ)) :=
      (Finset.sum_filter_add_sum_filter_not oddP (fun p => p ≤ 100) _).symm
    have hlo : ∑ p ∈ oddP.filter (fun p => p ≤ 100), (l : ℚ) / (2 * (p : ℚ)) ≤ 50 * (l : ℚ) := by
      have hterm : ∀ p ∈ oddP.filter (fun p => p ≤ 100), (l : ℚ) / (2 * (p : ℚ)) ≤ (l : ℚ) / 2 := by
        intro p hp
        have hp1 : (1 : ℚ) ≤ (p : ℚ) := by
          have := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.2; exact_mod_cast (show 1 ≤ p by omega)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hcard : (oddP.filter (fun p => p ≤ 100)).card ≤ 100 := by
        have hsub : oddP.filter (fun p => p ≤ 100) ⊆ Finset.Icc 1 100 := fun p hp => by
          have h1 := (Finset.mem_filter.mp hp).1
          have h2 := (Finset.mem_filter.mp hp).2
          have h3 := (Finset.mem_filter.mp h1).2.2
          exact Finset.mem_Icc.mpr ⟨by omega, h2⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      calc ∑ p ∈ oddP.filter (fun p => p ≤ 100), (l : ℚ) / (2 * (p : ℚ))
          ≤ ∑ _ ∈ oddP.filter (fun p => p ≤ 100), (l : ℚ) / 2 := Finset.sum_le_sum hterm
        _ = ((oddP.filter (fun p => p ≤ 100)).card : ℚ) * ((l : ℚ) / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 100 * ((l : ℚ) / 2) := by
            have : ((oddP.filter (fun p => p ≤ 100)).card : ℚ) ≤ 100 := by exact_mod_cast hcard
            have hl0 : (0 : ℚ) ≤ (l : ℚ) := Nat.cast_nonneg l
            nlinarith
        _ = 50 * (l : ℚ) := by ring
    have hhi : ∑ p ∈ oddP.filter (fun p => ¬ p ≤ 100), (l : ℚ) / (2 * (p : ℚ)) ≤
        (l : ℚ) ^ 2 / 200 := by
      have hterm : ∀ p ∈ oddP.filter (fun p => ¬ p ≤ 100),
          (l : ℚ) / (2 * (p : ℚ)) ≤ (l : ℚ) / 200 := by
        intro p hp
        have hp100 : (100 : ℚ) ≤ (p : ℚ) := by
          have := (Finset.mem_filter.mp hp).2; exact_mod_cast (show 100 ≤ p by omega)
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      have hcard : (oddP.filter (fun p => ¬ p ≤ 100)).card ≤ l := by
        have hsub : oddP.filter (fun p => ¬ p ≤ 100) ⊆ Finset.Icc 1 l := fun p hp => by
          have h1 := (Finset.mem_filter.mp hp).1
          simp only [oddP, Finset.mem_filter, Finset.mem_range] at h1
          exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        exact (Finset.card_le_card hsub).trans (by simp)
      calc ∑ p ∈ oddP.filter (fun p => ¬ p ≤ 100), (l : ℚ) / (2 * (p : ℚ))
          ≤ ∑ _ ∈ oddP.filter (fun p => ¬ p ≤ 100), (l : ℚ) / 200 := Finset.sum_le_sum hterm
        _ = ((oddP.filter (fun p => ¬ p ≤ 100)).card : ℚ) * ((l : ℚ) / 200) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (l : ℚ) * ((l : ℚ) / 200) := by
            have : ((oddP.filter (fun p => ¬ p ≤ 100)).card : ℚ) ≤ (l : ℚ) := by exact_mod_cast hcard
            have hl0 : (0 : ℚ) ≤ (l : ℚ) := Nat.cast_nonneg l
            nlinarith
        _ = (l : ℚ) ^ 2 / 200 := by ring
    linarith
  -- Combine all bounds
  have hsub_sq : sqfreeFamily l ⊆ allPairs l := fun ⟨x, m⟩ h => by
    obtain ⟨hm2, hml, hxm, _, _⟩ := mem_sqfreeFamily.mp h
    simp only [allPairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    exact ⟨⟨by omega, by omega⟩, hm2, hxm⟩
  have hdiff_nat : (allPairs l).card - (sqfreeFamily l).card ≤
      bad2.card + ∑ p ∈ oddP, (badSq p).card + ∑ p ∈ oddP, (badGcd p).card := by
    rw [← Finset.card_sdiff_of_subset hsub_sq]
    calc (allPairs l \ sqfreeFamily l).card
        ≤ (bad2 ∪ oddP.biUnion badSq ∪ oddP.biUnion badGcd).card := Finset.card_le_card hcover
      _ ≤ (bad2 ∪ oddP.biUnion badSq).card + (oddP.biUnion badGcd).card := Finset.card_union_le _ _
      _ ≤ bad2.card + (oddP.biUnion badSq).card + (oddP.biUnion badGcd).card :=
          Nat.add_le_add_right (Finset.card_union_le _ _) _
      _ ≤ bad2.card + ∑ p ∈ oddP, (badSq p).card + ∑ p ∈ oddP, (badGcd p).card :=
          Nat.add_le_add (Nat.add_le_add_left Finset.card_biUnion_le _) Finset.card_biUnion_le
  have hall_q : ((allPairs l).card : ℚ) = (l : ℚ) * ((l : ℚ) + 1) / 2 - 1 := by
    have hnat := two_mul_card_allPairs (l := l) (by omega)
    have hq : ((2 * (allPairs l).card + 2 : ℕ) : ℚ) = ((l * (l + 1) : ℕ) : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    linarith
  have hsqrt_le : (Nat.sqrt l : ℚ) ≤ (l : ℚ) / 60 := by
    have hnat : 60 * Nat.sqrt l ≤ l := by
      have h1 : (60 * Nat.sqrt l) ^ 2 ≤ l ^ 2 := by
        have hsq : Nat.sqrt l * Nat.sqrt l ≤ l := Nat.sqrt_le l
        nlinarith
      nlinarith
    have hq : ((60 * Nat.sqrt l : ℕ) : ℚ) ≤ (l : ℚ) := by exact_mod_cast hnat
    push_cast at hq
    linarith
  have hcard_le : (sqfreeFamily l).card ≤ (allPairs l).card := Finset.card_le_card hsub_sq
  have hdiff_q : ((allPairs l).card : ℚ) - ((sqfreeFamily l).card : ℚ) ≤
      (bad2.card : ℚ) + (∑ p ∈ oddP, ((badSq p).card : ℚ)) + (∑ p ∈ oddP, ((badGcd p).card : ℚ)) := by
    have hq : (((allPairs l).card - (sqfreeFamily l).card : ℕ) : ℚ) ≤
        ((bad2.card + ∑ p ∈ oddP, (badSq p).card + ∑ p ∈ oddP, (badGcd p).card : ℕ) : ℚ) := by
      exact_mod_cast hdiff_nat
    rw [Nat.cast_sub hcard_le] at hq
    push_cast at hq
    exact hq
  have hbad2 := card_bad2_le l
  have hl_q : (4000 : ℚ) ≤ (l : ℚ) := by exact_mod_cast hl
  have hres_q : (l : ℚ) ^ 2 ≤ 40 * ((sqfreeFamily l).card : ℚ) := by nlinarith
  have hres_nat : ((l * l : ℕ) : ℚ) ≤ ((40 * (sqfreeFamily l).card : ℕ) : ℚ) := by
    push_cast; linarith
  exact_mod_cast hres_nat

/-- **Robson '96 Main Theorem (`O(√N)` separation by solvable-group permutation automata):**
every two distinct binary words `w, x` of equal length `N` are separated by a squarefree-modulus
Robson machine `M_{r,m}` (a permutation automaton with solvable/metabelian transition group) with
`m ≤ 7 * √N + 4000` (so `2m ≤ 14 * √N + 8000` states). Consequently,
`sepNat w x ≤ permSepNat w x ≤ 14 * √N + 8000`. -/
theorem robson96_main_sqrt_bound {w x : List Bool} (hlen : w.length = x.length) (hne : w ≠ x) :
    (∃ (m r : ℕ) (hm : 0 < m), Squarefree m ∧ r < m ∧ m ≤ 7 * Nat.sqrt w.length + 4000 ∧
      IsPermDFA (robsonMachine m hm r) ∧
      (∀ [NeZero m], Group.IsSolvable (Subgroup.closure (Set.range
        (letterPerm (robsonMachine m (NeZero.pos m) r) (robsonMachine_isPermDFA _ _ r))))) ∧
      Separates (robsonMachine m hm r) w x) ∧
    (permSepNat w x hne : ℝ) ≤ 14 * Real.sqrt (w.length : ℝ) + 8000 := by
  let l := 7 * Nat.sqrt w.length + 4000
  have hl : 4000 ≤ l := by omega
  have hN_le : w.length ≤ (sqfreeFamily l).card := by
    have h40 := card_sqfreeFamily_ge hl
    have hsq : w.length < (Nat.sqrt w.length + 1) * (Nat.sqrt w.length + 1) :=
      Nat.lt_succ_sqrt w.length
    have hmul : 40 * w.length ≤ l * l := by
      dsimp only [l]
      nlinarith
    omega
  obtain ⟨m, r, hm, hm2, hml, hsq, hrm, _, hs⟩ :=
    robson96_sqfree_parity_machines_separate (by omega) hlen hN_le hne
  refine ⟨⟨m, r, hm, hsq, hrm, hml, robsonMachine_isPermDFA m hm r,
    robsonMachine_transitionGroup_isSolvable m r, hs⟩, ?_⟩
  have hperm : permSepNat w x hne ≤ 2 * l :=
    ((permSepNat_le_card_of_separates hne _ (robsonMachine_isPermDFA m hm r) hs).trans_eq
      (card_robsonMachine_states m)).trans (by omega)
  have hsqrt_le : (Nat.sqrt w.length : ℝ) ≤ Real.sqrt (w.length : ℝ) := by
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hnat : Nat.sqrt w.length * Nat.sqrt w.length ≤ w.length := Nat.sqrt_le w.length
    have hr : ((Nat.sqrt w.length * Nat.sqrt w.length : ℕ) : ℝ) ≤ (w.length : ℝ) := by
      exact_mod_cast hnat
    push_cast at hr
    linarith
  have hperm_r : (permSepNat w x hne : ℝ) ≤ 14 * (Nat.sqrt w.length : ℝ) + 8000 := by
    have hr : (permSepNat w x hne : ℝ) ≤ ((2 * l : ℕ) : ℝ) := by exact_mod_cast hperm
    dsimp only [l] at hr
    push_cast at hr
    linarith
  linarith

/-! ## Section 10: Robson '89 Automaton Primitives — `Finds`, `SKIP`, Corollary 1, & `§3` Blocks -/

/-- **Robson '89 §2 "finds" predicate:** a `DFA` finds a string `S` iff it accepts `S` and
accepts no proper prefix of `S` (i.e. it enters an accepting state for the first time upon
reading the last symbol of `S`). -/
def Finds {α Q : Type*} (M : DFA α Q) (S : List α) : Prop :=
  S ∈ M.accepts ∧ ∀ m < S.length, S.take m ∉ M.accepts

/-- **Sequential composition of a single-exit finder `M₁` with `M₂` (Robson '89 §2):**
identifies the unique accepting state `Sum.inr 0` of `M₁` with `M₂.start`, yielding a `DFA` on
`Q₁ ⊕ Q₂` (of size `|Q₁| + |Q₂|`). -/
def composeDFA {α Q₁ Q₂ : Type*} (M₁ : DFA α (Q₁ ⊕ Fin 1)) (M₂ : DFA α Q₂) :
    DFA α (Q₁ ⊕ Q₂) where
  step s a := match s with
    | Sum.inl q₁ => match M₁.step (Sum.inl q₁) a with
      | Sum.inl q₁' => Sum.inl q₁'
      | Sum.inr _ => Sum.inr M₂.start
    | Sum.inr q₂ => Sum.inr (M₂.step q₂ a)
  start := match M₁.start with
    | Sum.inl q₁ => Sum.inl q₁
    | Sum.inr _ => Sum.inr M₂.start
  accept := Sum.inr '' M₂.accept

/-- Once `composeDFA M₁ M₂` has entered the `M₂` component, it runs `M₂`. -/
private theorem composeDFA_evalFrom_inr {α Q₁ Q₂ : Type*} (M₁ : DFA α (Q₁ ⊕ Fin 1))
    (M₂ : DFA α Q₂) (q₂ : Q₂) (v : List α) :
    (composeDFA M₁ M₂).evalFrom (Sum.inr q₂) v = Sum.inr (M₂.evalFrom q₂ v) := by
  induction v generalizing q₂ with
  | nil => rfl
  | cons a v ih => exact ih (M₂.step q₂ a)

/-- While `M₁` has not yet entered `{Sum.inr 0}`, `composeDFA M₁ M₂` tracks `M₁` in `Sum.inl`. -/
private theorem composeDFA_eval_no_hit {α Q₁ Q₂ : Type*} (M₁ : DFA α (Q₁ ⊕ Fin 1)) (M₂ : DFA α Q₂)
    (hacc : M₁.accept = {Sum.inr 0}) (u : List α) (hno : ∀ m ≤ u.length, u.take m ∉ M₁.accepts) :
    ∃ q₁ : Q₁, (composeDFA M₁ M₂).eval u = Sum.inl q₁ ∧ M₁.eval u = Sum.inl q₁ := by
  induction u using List.reverseRecOn with
  | nil =>
    have h0 := hno 0 le_rfl
    rw [List.take_zero, DFA.mem_accepts, hacc, Set.mem_singleton_iff] at h0
    cases hst : M₁.start with
    | inl q₁ => exact ⟨q₁, by simp [DFA.eval, composeDFA, hst], by simp [DFA.eval, hst]⟩
    | inr z =>
      have hz : z = 0 := Fin.eq_zero z
      subst hz
      exact absurd hst h0
  | append_singleton u a ih =>
    obtain ⟨q₁, hc, h1⟩ := ih (fun m hm => by
      have h := hno m (by simp; omega)
      rwa [List.take_append_of_le_length hm] at h)
    have hlast := hno (u ++ [a]).length le_rfl
    rw [List.take_length, DFA.mem_accepts, hacc, Set.mem_singleton_iff] at hlast
    have hstep_eq : M₁.eval (u ++ [a]) = M₁.step (Sum.inl q₁) a := by
      rw [DFA.eval_append_singleton, h1]
    cases hs : M₁.step (Sum.inl q₁) a with
    | inl q₁' =>
      refine ⟨q₁', ?_, by rw [hstep_eq, hs]⟩
      rw [DFA.eval_append_singleton, hc]
      simp [composeDFA, hs]
    | inr z =>
      have hz : z = 0 := Fin.eq_zero z
      subst hz
      exact absurd (hstep_eq.trans hs) hlast

/-- When `M₁` finds `u.take t` (`0 < t ≤ |u|`), `composeDFA M₁ M₂` evaluates `u` by switching to
`M₂.start` at step `t` and running `M₂` on `u.drop t`. -/
private theorem composeDFA_eval_first_hit {α Q₁ Q₂ : Type*} (M₁ : DFA α (Q₁ ⊕ Fin 1))
    (M₂ : DFA α Q₂) (hacc : M₁.accept = {Sum.inr 0}) (u : List α) {t : ℕ} (ht_pos : 0 < t)
    (ht_le : t ≤ u.length) (hfind : Finds M₁ (u.take t)) :
    (composeDFA M₁ M₂).eval u = Sum.inr (M₂.eval (u.drop t)) := by
  obtain ⟨t', rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht_pos.ne'
  have ht'_lt : t' < u.length := Nat.lt_of_succ_le ht_le
  have hno_pre : ∀ m ≤ (u.take t').length, (u.take t').take m ∉ M₁.accepts := by
    intro m hm
    have hmt' : m ≤ t' := by simp only [List.length_take] at hm; omega
    have htake : (u.take t').take m = (u.take (t' + 1)).take m := by
      rw [List.take_take, List.take_take, Nat.min_eq_left hmt', Nat.min_eq_left (by omega)]
    rw [htake]
    exact hfind.2 m (by simp [List.length_take]; omega)
  obtain ⟨q₁, hc, h1⟩ := composeDFA_eval_no_hit M₁ M₂ hacc (u.take t') hno_pre
  have hstep : M₁.step (Sum.inl q₁) (u[t']'ht'_lt) = Sum.inr 0 := by
    have hhit := hfind.1
    rw [DFA.mem_accepts, hacc, Set.mem_singleton_iff,
      List.take_succ_eq_append_getElem ht'_lt, DFA.eval_append_singleton, h1] at hhit
    exact hhit
  have hsplit : u = u.take t' ++ u[t']'ht'_lt :: u.drop (t' + 1) := by
    rw [← List.drop_eq_getElem_cons ht'_lt, List.take_append_drop]
  conv_lhs => rw [hsplit]
  rw [DFA.eval, DFA.evalFrom_of_append]
  change (composeDFA M₁ M₂).evalFrom ((composeDFA M₁ M₂).eval (u.take t'))
    (u[t']'ht'_lt :: u.drop (t' + 1)) = _
  rw [hc, DFA.evalFrom_cons]
  have hcstep : (composeDFA M₁ M₂).step (Sum.inl q₁) (u[t']'ht'_lt) = Sum.inr M₂.start := by
    simp [composeDFA, hstep]
  rw [hcstep, composeDFA_evalFrom_inr]
  rfl

/-- **Robson '89 §2 Composition Lemma:** if `M₁` finds nonempty `S₁` (with unique accepting state
`Sum.inr 0`) and `M₂` finds nonempty `S₂`, then `composeDFA M₁ M₂` finds `S₁ ++ S₂` using
`|Q₁| + |Q₂|` states. -/
theorem composeDFA_finds {α Q₁ Q₂ : Type*} (M₁ : DFA α (Q₁ ⊕ Fin 1)) (M₂ : DFA α Q₂)
    (hacc : M₁.accept = {Sum.inr 0}) {S₁ S₂ : List α} (hS₁ : 0 < S₁.length)
    (hf₁ : Finds M₁ S₁) (hf₂ : Finds M₂ S₂) :
    Finds (composeDFA M₁ M₂) (S₁ ++ S₂) := by
  refine ⟨?_, ?_⟩
  · rw [DFA.mem_accepts, composeDFA_eval_first_hit M₁ M₂ hacc (S₁ ++ S₂) hS₁ (by simp)
      (by simpa [List.take_left] using hf₁)]
    rw [List.drop_left]
    exact ⟨M₂.eval S₂, hf₂.1, rfl⟩
  · intro m hm
    rw [List.length_append] at hm
    by_cases hlt : m < S₁.length
    · have htake : (S₁ ++ S₂).take m = S₁.take m := by
        rw [List.take_append_of_le_length hlt.le]
      rw [htake, DFA.mem_accepts]
      obtain ⟨q₁, hc, _⟩ := composeDFA_eval_no_hit M₁ M₂ hacc (S₁.take m) (fun r hr => by
        have hrm : r ≤ m := by simp only [List.length_take] at hr; omega
        rw [List.take_take, Nat.min_eq_left hrm]
        exact hf₁.2 r (by omega))
      rw [hc]
      rintro ⟨_, _, h⟩; cases h
    · have hge : S₁.length ≤ m := Nat.le_of_not_lt hlt
      have hfind_take : Finds M₁ (((S₁ ++ S₂).take m).take S₁.length) := by
        rw [List.take_take, Nat.min_eq_left hge, List.take_left]
        exact hf₁
      have hdrop_take : ((S₁ ++ S₂).take m).drop S₁.length = S₂.take (m - S₁.length) := by
        rw [List.take_append, List.take_of_length_le hge, List.drop_left]
      rw [DFA.mem_accepts, composeDFA_eval_first_hit M₁ M₂ hacc ((S₁ ++ S₂).take m) hS₁
        (by simp; omega) hfind_take, hdrop_take]
      rintro ⟨q₂, hq₂, heq⟩
      have hq : M₂.eval (S₂.take (m - S₁.length)) ∈ M₂.accept := by
        cases heq; exact hq₂
      exact hf₂.2 (m - S₁.length) (by omega) hq

/-- **Robson '89 §2 Separation-from-Finding Principle:** if a single-exit absorbing `DFA` `M` on
`Q₁ ⊕ Fin 1` finds a nonempty prefix `w.take t` of `w` while accepting no prefix `x.take m` for
`m ≤ t`, then `w` and `x` (of equal length `n ≥ 2`) can be separated in at most
`|Q₁| + max 1 ⌊4.4 ln n⌋` states (either by `M` itself if `x` never triggers `M`, or by
`composeDFA M (cycleDFA ...)` distinguishing the unequal remaining lengths). -/
theorem robson89_sep_of_finds_prefix {α Q₁ : Type*} [Fintype α] [Nonempty α] [Fintype Q₁]
    (M : DFA α (Q₁ ⊕ Fin 1)) (hacc : M.accept = {Sum.inr 0})
    (habs : ∀ a : α, M.step (Sum.inr 0) a = Sum.inr 0)
    {w x : List α} (hlen : w.length = x.length) (hn : 2 ≤ w.length) (hne : w ≠ x)
    {t : ℕ} (ht_pos : 0 < t) (ht_le : t ≤ w.length)
    (hfind : Finds M (w.take t)) (hx_no : ∀ m ≤ t, x.take m ∉ M.accepts) :
    sepNat w x hne ≤ Fintype.card Q₁ + max 1 (Nat.floor ((44 / 10 : ℝ) * Real.log (w.length : ℝ))) := by
  classical
  by_cases hx_hit : ∃ m : ℕ, m ≤ x.length ∧ x.take m ∈ M.accepts
  · let t₂ := Nat.find hx_hit
    have ht₂_spec : t₂ ≤ x.length ∧ x.take t₂ ∈ M.accepts := Nat.find_spec hx_hit
    have ht₂_gt : t < t₂ := by
      by_contra hle; exact hx_no t₂ (Nat.le_of_not_lt hle) ht₂_spec.2
    have hfind_x : Finds M (x.take t₂) := by
      refine ⟨ht₂_spec.2, fun m hm => ?_⟩
      have hmt₂ : m < t₂ := by simp only [List.length_take] at hm; omega
      rw [List.take_take, Nat.min_eq_left hmt₂.le]
      exact fun hmem => Nat.find_min hx_hit hmt₂ ⟨hmt₂.le.trans ht₂_spec.1, hmem⟩
    obtain ⟨q, hq_prime, hq_real, hq_mod⟩ := exists_prime_ne_mod_le_44_ln (n := w.length) hn
      (Nat.sub_le w.length t) (Nat.sub_le w.length t₂) (by omega)
    let r_acc : Fin q := ⟨(w.length - t) % q, Nat.mod_lt _ hq_prime.pos⟩
    let D := composeDFA M (cycleDFA α q hq_prime.pos r_acc)
    have hD_w : w ∈ D.accepts := by
      rw [DFA.mem_accepts, composeDFA_eval_first_hit M _ hacc w ht_pos ht_le hfind]
      refine ⟨(cycleDFA α q hq_prime.pos r_acc).eval (w.drop t), ?_, rfl⟩
      show (cycleDFA α q hq_prime.pos r_acc).eval (w.drop t) ∈ ({r_acc} : Set (Fin q))
      rw [Set.mem_singleton_iff]
      apply Fin.ext
      rw [cycleDFA_eval, List.length_drop]
    have hD_x : x ∉ D.accepts := by
      rw [DFA.mem_accepts, composeDFA_eval_first_hit M _ hacc x (by omega) ht₂_spec.1 hfind_x]
      rintro ⟨c, hc, heq⟩
      have hceq : c = (cycleDFA α q hq_prime.pos r_acc).eval (x.drop t₂) := Sum.inr.inj heq
      rw [hceq] at hc
      change (cycleDFA α q hq_prime.pos r_acc).eval (x.drop t₂) ∈ ({r_acc} : Set (Fin q)) at hc
      rw [Set.mem_singleton_iff] at hc
      have hval := congrArg Fin.val hc
      rw [cycleDFA_eval, List.length_drop, ← hlen] at hval
      exact hq_mod hval.symm
    have hle := sepNat_le_card hne D hD_w hD_x
    have hq_floor : q ≤ Nat.floor ((44 / 10 : ℝ) * Real.log (w.length : ℝ)) := Nat.le_floor hq_real
    simp only [Fintype.card_sum, Fintype.card_fin] at hle
    omega
  · push Not at hx_hit
    have hx_not : x ∉ M.accepts := by simpa [List.take_length] using hx_hit x.length le_rfl
    have habs_eval : ∀ v : List α, M.evalFrom (Sum.inr 0) v = Sum.inr 0 := by
      intro v; induction v with
      | nil => rfl
      | cons a v ih => rw [DFA.evalFrom_cons, habs a, ih]
    have hw_acc : w ∈ M.accepts := by
      rw [DFA.mem_accepts, ← List.take_append_drop t w, DFA.eval, DFA.evalFrom_of_append]
      have hwt : M.evalFrom M.start (w.take t) = Sum.inr 0 := by
        have h := hfind.1; rw [DFA.mem_accepts, hacc, Set.mem_singleton_iff] at h; exact h
      rw [hwt, habs_eval, hacc]
      exact Set.mem_singleton _
    have hle := sepNat_le_card hne M hw_acc hx_not
    simp only [Fintype.card_sum, Fintype.card_fin] at hle
    omega

/-- The `t`-th block of `wordPow s k` (`t < k`) equals `s`. -/
private theorem drop_take_wordPow_mul {α : Type*} (s : List α) {k t : ℕ} (ht : t < k) :
    ((wordPow s k).drop (t * s.length)).take s.length = s := by
  induction k generalizing t with
  | zero => omega
  | succ k ih =>
    rw [wordPow_succ]
    cases t with
    | zero => simp
    | succ t =>
      rw [Nat.succ_mul, Nat.add_comm, List.drop_append,
        List.drop_eq_nil_of_le (Nat.le_add_right _ _), List.nil_append, Nat.add_sub_cancel_left]
      exact ih (by omega)

/-- **Robson '89 Lemma 4 (`SKIP(s, k)` DFA):** for any nonperiodic string `s` (`0 < |s|`) and any
`k ≥ 1`, there exists `j ∈ [k, k + |s| - 1]` coprime to `|s|` such that M1's modulo-`j` finder
`findModDFA s (((k - 1) * |s|) % j) j` **finds** `s^k` using `j + |s| + 1 ≤ k + 2|s|` states. -/
theorem robson89_lemma4_skip_dfa {α : Type*} [DecidableEq α] {s : List α} (hnp : IsNonperiodic s)
    (hs : 0 < s.length) {k : ℕ} (hk : 1 ≤ k) :
    ∃ (j : ℕ) (hj : 0 < j) (hr : ((k - 1) * s.length) % j < j),
      k ≤ j ∧ j < k + s.length ∧ Nat.Coprime s.length j ∧
      Finds (findModDFA s (((k - 1) * s.length) % j) j hj hs hr) (wordPow s k) ∧
      Fintype.card ((Fin j ⊕ Fin s.length) ⊕ Fin 1) ≤ k + 2 * s.length := by
  obtain ⟨j, hkj, hjlt, hco⟩ := robson89_exists_coprime_in_window k s.length hs
  have hj : 0 < j := by omega
  have hr : ((k - 1) * s.length) % j < j := Nat.mod_lt _ hj
  refine ⟨j, hj, hr, hkj, hjlt, hco, ⟨?_, ?_⟩, ?_⟩
  · rw [findModDFA_mem_accepts_iff]
    refine ⟨(k - 1) * s.length, ?_, rfl, drop_take_wordPow_mul s (by omega)⟩
    rw [length_wordPow]
    have hmul : (k - 1) * s.length + s.length = k * s.length := by
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    omega
  · intro m hm hacc
    rw [findModDFA_mem_accepts_iff] at hacc
    obtain ⟨p, hp_len, hp_mod, hp_eq⟩ := hacc
    simp only [List.length_take] at hp_len
    have hp_m : p + s.length ≤ m := (Nat.le_min.mp hp_len).1
    have hocc : ((wordPow s k).drop p).take s.length = s := by
      have htake : (((wordPow s k).take m).drop p).take s.length =
          ((wordPow s k).drop p).take s.length := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      rwa [htake] at hp_eq
    have hp_eq_last := robson89_lemma4_skip_core hnp hs hkj hco (by omega) hocc hp_mod
    rw [length_wordPow] at hm
    have hmul : (k - 1) * s.length + s.length = k * s.length := by
      have : k = (k - 1) + 1 := by omega
      conv_rhs => rw [this, add_mul, one_mul]
    omega
  · simp only [Fintype.card_sum, Fintype.card_fin]; omega

/-- Counting bound on `d`-spaced subsets of `{0, …, m - 1}`. -/
private theorem card_spaced_le {s : Finset ℕ} {m d : ℕ} (hd : 0 < d)
    (hs_sub : ∀ k ∈ s, k < m) (hs_gap : ∀ i ∈ s, ∀ j ∈ s, i < j → d ≤ j - i) :
    s.card ≤ m / d + 1 := by
  have hinj : Set.InjOn (fun k => k / d) (s : Set ℕ) := fun i hi j hj hij => by
    by_contra hne
    have hmul : d * (i / d) = d * (j / d) := congrArg (d * ·) hij
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hs_gap i hi j hj hlt; have := (Nat.div_add_mod i d).symm
      have := (Nat.div_add_mod j d).symm; have := Nat.mod_lt j hd; omega
    · have := hs_gap j hj i hi hgt; have := (Nat.div_add_mod i d).symm
      have := (Nat.div_add_mod j d).symm; have := Nat.mod_lt i hd; omega
  exact (Finset.card_le_card_of_injOn (fun k => k / d) (fun k hk => Finset.mem_coe.mpr
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (hs_sub k hk).le))))
    hinj).trans (by simp)

/-- **Robson '89 Corollary 1 (`O(√((j+1) log(j+1)) + log n)` separation from mismatch at `j`):**
if two length-`n` words (`n ≥ 4`) differ at position `j < n`, they can be separated in at most
`14 * √((j + 1) * log(j + 1)) + 4.4 * log n + 3700` states. -/
theorem robson89_cor1_mismatch_bound {α : Type*} [Fintype α] [Nonempty α]
    {n j : ℕ} (hn : 4 ≤ n) (hj : j < n) {w x : List α} (hw : w.length = n) (hx : x.length = n)
    (hne : w ≠ x) (hdiff_j : w[j]'(hw ▸ hj) ≠ x[j]'(hx ▸ hj)) :
    (sepNat w x hne : ℝ) ≤
      14 * Real.sqrt (((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)) +
        (44 / 10 : ℝ) * Real.log (n : ℝ) + 3700 := by
  classical
  have hex : ∃ i : ℕ, ∃ (hiw : i < w.length) (hix : i < x.length), w[i]'hiw ≠ x[i]'hix :=
    ⟨j, hw ▸ hj, hx ▸ hj, hdiff_j⟩
  let i₀ := Nat.find hex
  obtain ⟨hi₀w, hi₀x, hdiff⟩ := Nat.find_spec hex
  have hi₀_le_j : i₀ ≤ j := Nat.find_min' hex ⟨hw ▸ hj, hx ▸ hj, hdiff_j⟩
  have hpre : w.take i₀ = x.take i₀ := by
    apply List.ext_getElem (by simp [hw, hx])
    intro k hk₁ hk₂
    simp only [List.getElem_take]
    have hk_lt : k < i₀ := by simp only [List.length_take] at hk₁; omega
    by_contra hne_k
    exact Nat.find_min hex hk_lt ⟨by omega, by omega, hne_k⟩
  have hlog_n_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  have hlog_j_nn : 0 ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ j + 1))
  have hsqrt_j_nn : 0 ≤ Real.sqrt (((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)) :=
    Real.sqrt_nonneg _
  let m₀ := i₀ + 1
  by_cases hm₀_small : m₀ < 4
  · have hsep := sep_le_prefix_diff hne hi₀w hi₀x hdiff
    have hsep_r : (sepNat w x hne : ℝ) ≤ 5 := by exact_mod_cast (show sepNat w x hne ≤ 5 by omega)
    linarith
  · have hm₀_ge4 : 4 ≤ m₀ := Nat.le_of_not_lt hm₀_small
    have hm₀_r : (4 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_ge4
    have hlog_m_ge1 : (1 : ℝ) < Real.log (m₀ : ℝ) := by
      have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      exact lt_of_lt_of_le (by linarith [Real.log_two_gt_d9]) (Real.log_le_log (by norm_num) hm₀_r)
    have hlog_m_nn : 0 ≤ Real.log (m₀ : ℝ) := by linarith
    have hlog_m_le : Real.log (m₀ : ℝ) ≤ (m₀ : ℝ) := by
      have h := Real.log_le_rpow_div (x := (m₀ : ℝ)) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
      rw [← Real.sqrt_eq_rpow] at h
      have hsq : (2 * Real.sqrt (m₀ : ℝ)) ^ 2 ≤ (m₀ : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
      have : 2 * Real.sqrt (m₀ : ℝ) ≤ (m₀ : ℝ) := by nlinarith [Real.sqrt_nonneg (m₀ : ℝ)]
      linarith
    have hrad_ge4 : (4 : ℝ) ≤ (m₀ : ℝ) * Real.log (m₀ : ℝ) := by nlinarith
    have hrad_le_sq : (m₀ : ℝ) * Real.log (m₀ : ℝ) ≤ (m₀ : ℝ) ^ 2 := by nlinarith
    let L₀ := Nat.ceil (Real.sqrt ((m₀ : ℝ) * Real.log (m₀ : ℝ)))
    have hL₀_ge2 : 2 ≤ L₀ := by
      have hsq : (2 : ℝ) ≤ Real.sqrt ((m₀ : ℝ) * Real.log (m₀ : ℝ)) :=
        (show (2 : ℝ) = Real.sqrt 4 by norm_num) ▸ Real.sqrt_le_sqrt hrad_ge4
      exact_mod_cast le_trans hsq (Nat.le_ceil _)
    have hL₀_le_m : L₀ ≤ m₀ :=
      Nat.ceil_le.mpr ((Real.sqrt_le_sqrt hrad_le_sq).trans_eq (Real.sqrt_sq (by positivity)))
    have hL₀_pos : 0 < L₀ := by omega
    have hL₀_real_ge : Real.sqrt ((m₀ : ℝ) * Real.log (m₀ : ℝ)) ≤ (L₀ : ℝ) := Nat.le_ceil _
    have hL₀_real_lt : (L₀ : ℝ) < Real.sqrt ((m₀ : ℝ) * Real.log (m₀ : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    -- WLOG helper given nonperiodicity of `β = (u.drop s₀).take L₀`
    have hcore : ∀ {u v : List α} (hu : u.length = n) (hv : v.length = n) (huv : u ≠ v)
        (hpre_uv : u.take i₀ = v.take i₀) (hdiff_uv : u[i₀]'(by omega) ≠ v[i₀]'(by omega))
        (hnp : IsNonperiodic ((u.drop (m₀ - L₀)).take L₀)),
        (sepNat u v huv : ℝ) ≤
          14 * Real.sqrt (((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)) +
            (44 / 10 : ℝ) * Real.log (n : ℝ) + 3700 := by
      intro u v hu hv huv hpre_uv hdiff_uv hnp
      let s₀ := m₀ - L₀
      let β := (u.drop s₀).take L₀
      have hβ_len : β.length = L₀ := by simp [β, List.length_take, List.length_drop]; omega
      have hβ_pos : 0 < β.length := by omega
      let occU : Finset ℕ :=
        (Finset.range m₀).filter fun k => k + L₀ ≤ m₀ ∧ (u.drop k).take L₀ = β
      let occU' := occU.erase s₀
      have hcard_occ : occU'.card ≤ m₀ / (L₀ / 2 + 1) + 1 := card_spaced_le (by omega)
        (fun k hk => Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).1)
        (fun a ha b hb hab => by
          rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at ha hb
          have h1 := nonperiodic_occurrences_spaced hnp hab
            (by rw [hβ_len]; exact ha.2.2.2.symm) (by rw [hβ_len]; exact hb.2.2.2.symm)
            (by rw [hβ_len]; omega) (by rw [hβ_len]; omega)
          rw [hβ_len] at h1; omega)
      obtain ⟨p, hp_prime, _, hp_le_B, hp_avoid⟩ := exists_prime_avoiding_finset
        (n := m₀) (L := 2) (m := m₀ / (L₀ / 2 + 1) + 1) (s₀ := s₀) (by omega) le_rfl (by omega)
        (fun k hk => by
          rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range] at hk
          exact ⟨hk.2.1.le, hk.1⟩) hcard_occ
      have hp_pos : 0 < p := hp_prime.pos
      let kmod := s₀ % p
      have hkmod : kmod < p := Nat.mod_lt s₀ hp_pos
      let M := findModDFA β kmod p hp_pos hβ_pos hkmod
      have hnot_u_before : ∀ r < m₀, u.take r ∉ M.accepts := by
        intro r hr hacc
        rw [findModDFA_mem_accepts_iff] at hacc
        obtain ⟨q, hq_len, hq_mod, hq_eq⟩ := hacc
        simp only [List.length_take, hβ_len] at hq_len
        have hq_le : q + L₀ ≤ r := (Nat.le_min.mp hq_len).1
        have hq_in : q ∈ occU' := by
          rw [Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, by omega, by omega, ?_⟩
          have htake_q : ((u.take r).drop q).take β.length = (u.drop q).take L₀ := by
            rw [List.drop_take, List.take_take, hβ_len, Nat.min_eq_left (by omega)]
          rwa [htake_q] at hq_eq
        exact hp_avoid q hq_in hq_mod
      have hfind_u : Finds M (u.take m₀) := by
        refine ⟨?_, fun r hr => ?_⟩
        · rw [findModDFA_mem_accepts_iff]
          refine ⟨s₀, by simp [List.length_take, hβ_len]; omega, rfl, ?_⟩
          rw [List.drop_take, show m₀ - s₀ = L₀ by omega, hβ_len, List.take_take, min_self]
        · have hrm : r < m₀ := by simp only [List.length_take] at hr; omega
          rw [List.take_take, Nat.min_eq_left hrm.le]
          exact hnot_u_before r hrm
      have hnot_v : ∀ r ≤ m₀, v.take r ∉ M.accepts := by
        intro r hr
        by_cases hlt : r < m₀
        · have heq : v.take r = u.take r := by
            rw [← Nat.min_eq_left (show r ≤ i₀ by omega), ← List.take_take, ← hpre_uv,
              List.take_take, Nat.min_eq_left (show r ≤ i₀ by omega)]
          rw [heq]; exact hnot_u_before r hlt
        · have rfl_r : r = m₀ := by omega
          subst rfl_r
          rw [findModDFA_mem_accepts_iff]
          rintro ⟨q, hq_len, hq_mod, hq_eq⟩
          simp only [List.length_take, hβ_len] at hq_len
          have hq_le : q + L₀ ≤ m₀ := (Nat.le_min.mp hq_len).1
          rcases lt_or_eq_of_le (show q ≤ s₀ by omega) with hq_lt | rfl
          · apply hnot_u_before i₀ (by omega)
            rw [findModDFA_mem_accepts_iff]
            refine ⟨q, by simp [List.length_take, hβ_len]; omega, hq_mod, ?_⟩
            have hv_eq_u : ((v.take m₀).drop q).take β.length = ((u.take i₀).drop q).take β.length := by
              rw [List.drop_take, List.drop_take, List.take_take, List.take_take, hβ_len,
                Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
              have h1 : (v.drop q).take L₀ = ((v.take i₀).drop q).take L₀ := by
                rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
              have h2 : (u.drop q).take L₀ = ((u.take i₀).drop q).take L₀ := by
                rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
              rw [h1, h2, hpre_uv]
            rwa [hv_eq_u] at hq_eq
          · have hv_get : (((v.take m₀).drop s₀).take β.length)[L₀ - 1]'(by
                simp [List.length_take, List.length_drop, hβ_len]; omega) = v[i₀]'(by omega) := by
              simp [List.getElem_take, List.getElem_drop, show s₀ + (L₀ - 1) = i₀ by omega]
            have hβ_get : β[L₀ - 1]'(by omega) = u[i₀]'(by omega) := by
              simp [β, List.getElem_take, List.getElem_drop, show s₀ + (L₀ - 1) = i₀ by omega]
            have hcon := congrArg (fun l => l[L₀ - 1]?) hq_eq
            rw [List.getElem?_eq_getElem (by simp [List.length_take, List.length_drop, hβ_len]; omega),
              List.getElem?_eq_getElem (by omega), Option.some.injEq, hv_get, hβ_get] at hcon
            exact hdiff_uv hcon.symm
      have hsep := robson89_sep_of_finds_prefix M rfl (fun _ => rfl) (hu.trans hv.symm)
        (by omega) huv (by omega) (by omega) hfind_u hnot_v
      simp only [Fintype.card_sum, Fintype.card_fin, hβ_len, hu] at hsep
      -- Bound `p`, `L₀`, and `max 1 ⌊4.4 ln n⌋`
      have hdiv_r : ((m₀ / (L₀ / 2 + 1) : ℕ) : ℝ) ≤ 2 * (m₀ : ℝ) / (L₀ : ℝ) := by
        have hhalf : (L₀ : ℝ) / 2 ≤ ((L₀ / 2 : ℕ) : ℝ) + 1 := by
          have : (L₀ : ℝ) ≤ 2 * ((L₀ / 2 : ℕ) : ℝ) + 2 := by
            exact_mod_cast (by omega : L₀ ≤ 2 * (L₀ / 2) + 2)
          linarith
        have hcast : ((m₀ / (L₀ / 2 + 1) : ℕ) : ℝ) * (((L₀ / 2 : ℕ) : ℝ) + 1) ≤ (m₀ : ℝ) := by
          exact_mod_cast Nat.div_mul_le_self m₀ (L₀ / 2 + 1)
        have hmul := mul_le_mul_of_nonneg_left hhalf (Nat.cast_nonneg (m₀ / (L₀ / 2 + 1)))
        have hL₀_pos_r : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_pos
        rw [le_div_iff₀ hL₀_pos_r]; linarith
      have hm_real : ((m₀ / (L₀ / 2 + 1) + 1 : ℕ) : ℝ) * Real.log (m₀ : ℝ) ≤
          2 * Real.sqrt ((m₀ : ℝ) * Real.log (m₀ : ℝ)) + Real.log (m₀ : ℝ) := by
        have hmul1 := mul_le_mul_of_nonneg_right
          (by push_cast; linarith : ((m₀ / (L₀ / 2 + 1) + 1 : ℕ) : ℝ) ≤
            2 * (m₀ : ℝ) / (L₀ : ℝ) + 1) hlog_m_nn
        have hdiv_sqrt : (m₀ : ℝ) / (L₀ : ℝ) * Real.log (m₀ : ℝ) ≤
            Real.sqrt ((m₀ : ℝ) * Real.log (m₀ : ℝ)) := by
          have hL₀_pos_r : (0 : ℝ) < (L₀ : ℝ) := by exact_mod_cast hL₀_pos
          have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ (m₀ : ℝ) * Real.log (m₀ : ℝ))
          have hmul_l := mul_le_mul_of_nonneg_right hL₀_real_ge
            (Real.sqrt_nonneg ((m₀ : ℝ) * Real.log (m₀ : ℝ)))
          rw [div_mul_eq_mul_div, div_le_iff₀ hL₀_pos_r]; linarith
        linarith [show (2 * (m₀ : ℝ) / (L₀ : ℝ) + 1) * Real.log (m₀ : ℝ) =
          2 * ((m₀ : ℝ) / (L₀ : ℝ) * Real.log (m₀ : ℝ)) + Real.log (m₀ : ℝ) by ring]
      have hceil_r : (Nat.ceil (((m₀ / (L₀ / 2 + 1) + 1 : ℕ) : ℝ) * Real.log (m₀ : ℝ)) : ℝ) ≤
          2 * Real.sqrt ((m₀ : ℝ) * Real.log (m₀ : ℝ)) + Real.log (m₀ : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith)
      have hp_r : (p : ℝ) ≤
          3624 + 8 * Real.sqrt ((m₀ : ℝ) * Real.log (m₀ : ℝ)) + 4 * Real.log (m₀ : ℝ) := by
        have hB_r : (max 3600 (5 * 2 + 4 * Nat.ceil
            (((m₀ / (L₀ / 2 + 1) + 1 : ℕ) : ℝ) * Real.log (m₀ : ℝ)) + 10) : ℝ) ≤
            3624 + 8 * Real.sqrt ((m₀ : ℝ) * Real.log (m₀ : ℝ)) + 4 * Real.log (m₀ : ℝ) := by
          push_cast; apply max_le
          · linarith [Real.sqrt_nonneg ((m₀ : ℝ) * Real.log (m₀ : ℝ))]
          · push_cast at hceil_r; linarith
        exact (by exact_mod_cast hp_le_B : (p : ℝ) ≤ _).trans hB_r
      have hlog_le_rad : Real.log (m₀ : ℝ) ≤ Real.sqrt ((m₀ : ℝ) * Real.log (m₀ : ℝ)) :=
        (Real.sqrt_sq hlog_m_nn).symm.trans_le (Real.sqrt_le_sqrt (by nlinarith))
      have hrad_mono : Real.sqrt ((m₀ : ℝ) * Real.log (m₀ : ℝ)) ≤
          Real.sqrt (((j + 1 : ℕ) : ℝ) * Real.log ((j + 1 : ℕ) : ℝ)) := by
        apply Real.sqrt_le_sqrt
        have hm_le_j : (m₀ : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast (show m₀ ≤ j + 1 by omega)
        have hlog_le_j : Real.log (m₀ : ℝ) ≤ Real.log ((j + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) hm_le_j
        exact mul_le_mul hm_le_j hlog_le_j hlog_m_nn (by positivity)
      have hmax_r : ((max 1 (Nat.floor ((44 / 10 : ℝ) * Real.log (n : ℝ))) : ℕ) : ℝ) ≤
          (44 / 10 : ℝ) * Real.log (n : ℝ) + 1 := by
        have hfl : (Nat.floor ((44 / 10 : ℝ) * Real.log (n : ℝ)) : ℝ) ≤
            (44 / 10 : ℝ) * Real.log (n : ℝ) := Nat.floor_le (by positivity)
        push_cast; apply max_le <;> linarith
      have hsep_r : (sepNat u v huv : ℝ) ≤
          (p : ℝ) + (L₀ : ℝ) + ((max 1 (Nat.floor ((44 / 10 : ℝ) * Real.log (n : ℝ))) : ℕ) : ℝ) := by
        exact_mod_cast hsep
      linarith
    let s₀ := m₀ - L₀
    let pref := (w.take i₀).drop s₀
    have hs₀_le_i₀ : s₀ ≤ i₀ := by dsimp only [s₀, m₀]; omega
    have hw_sub : (w.drop s₀).take L₀ = pref ++ [w[i₀]'hi₀w] := by
      have htake_w : (w.take m₀).drop s₀ = pref ++ [w[i₀]'hi₀w] := by
        rw [List.take_succ_eq_append_getElem hi₀w,
          List.drop_append_of_le_length (by rw [List.length_take, Nat.min_eq_left hi₀w.le]; exact hs₀_le_i₀)]
      rwa [List.drop_take, show m₀ - s₀ = L₀ by omega] at htake_w
    have hx_sub : (x.drop s₀).take L₀ = pref ++ [x[i₀]'hi₀x] := by
      have htake_x : (x.take m₀).drop s₀ = pref ++ [x[i₀]'hi₀x] := by
        rw [List.take_succ_eq_append_getElem hi₀x,
          List.drop_append_of_le_length (by rw [List.length_take, Nat.min_eq_left hi₀x.le]; exact hs₀_le_i₀)]
        dsimp [pref]; rw [hpre]
      rwa [List.drop_take, show m₀ - s₀ = L₀ by omega] at htake_x
    rcases robson89_lemma1 hdiff with hnp_w | hnp_x
    · exact hcore hw hx hne hpre hdiff (by rw [hw_sub]; exact hnp_w)
    · rw [sepNat_symm w x hne]
      exact hcore hx hw hne.symm hpre.symm hdiff.symm (by rw [hx_sub]; exact hnp_x)

/-- **Robson '89 §3 Completion Existence (sentinel `# = none`):**
in the sentinel-terminated word `U = u.map some ++ [none]`, every substring `(U.drop a).take (b - a)`
having period `p ≥ 1` admits a unique shortest extension `(U.drop a).take (k + 1 - a)` (`b ≤ k ≤ |u|`)
that breaks period `p` (while `(U.drop a).take (k - a)` still has period `p`). -/
theorem robson89_completion_exists {α : Type*} (u : List α) {a b p : ℕ} (hp : 1 ≤ p)
    (hab : a + p ≤ b) (hb : b ≤ u.length)
    (hper : HasPeriod (((u.map some ++ [none]).drop a).take (b - a)) p) :
    ∃ k : ℕ, b ≤ k ∧ k ≤ u.length ∧
      HasPeriod (((u.map some ++ [none]).drop a).take (k - a)) p ∧
      ¬ HasPeriod (((u.map some ++ [none]).drop a).take (k + 1 - a)) p := by
  classical
  let U := u.map some ++ [none]
  have hU_len : U.length = u.length + 1 := by simp [U]
  have hbreak_end : ¬ HasPeriod ((U.drop a).take (u.length + 1 - a)) p := by
    intro h
    have hi : u.length - a - p + p < ((U.drop a).take (u.length + 1 - a)).length := by
      simp only [List.length_take, List.length_drop, hU_len]; omega
    have heq := h.2 (u.length - a - p) hi
    simp only [List.getElem_take, List.getElem_drop] at heq
    have hidx1 : a + (u.length - a - p) < u.length := by omega
    have hidx2 : a + (u.length - a - p + p) = u.length := by omega
    have hlhs : U[a + (u.length - a - p)]'(by rw [hU_len]; omega) =
        some (u[a + (u.length - a - p)]'hidx1) := by
      dsimp only [U]
      rw [List.getElem_append_left (by simp; omega), List.getElem_map]
    have hrhs : U[a + (u.length - a - p + p)]'(by rw [hU_len]; omega) = none := by
      dsimp only [U]
      rw [List.getElem_append_right (by simp; omega)]
      simp [hidx2]
    rw [hlhs, hrhs] at heq
    cases heq
  have hex : ∃ k : ℕ, b ≤ k ∧ ¬ HasPeriod ((U.drop a).take (k + 1 - a)) p :=
    ⟨u.length, hb, hbreak_end⟩
  let k := Nat.find hex
  obtain ⟨hbk, hk_break⟩ := Nat.find_spec hex
  have hkle : k ≤ u.length := Nat.find_min' hex ⟨hb, hbreak_end⟩
  refine ⟨k, hbk, hkle, ?_, hk_break⟩
  rcases eq_or_lt_of_le hbk with hbk_eq | hlt
  · have hbk' : b = k := hbk_eq
    rw [← hbk']; exact hper
  · by_contra hno
    exact Nat.find_min hex (show k - 1 < k by omega) ⟨by omega, by
      rwa [show k - 1 + 1 = k by omega]⟩

/-- Any period of a word is also a period of every contiguous factor of that word. -/
private theorem hasPeriod_drop_take {α : Type*} {u : List α} {p d len : ℕ}
    (h : HasPeriod u p) : HasPeriod ((u.drop d).take len) p := by
  refine ⟨h.1, fun i hi => ?_⟩
  simp only [List.length_take, List.length_drop] at hi
  simp only [List.getElem_take, List.getElem_drop]
  have h1 := h.2 (d + i) (by omega)
  convert h1 using 2; omega

/-- Prepending `u[k - 1 + p]` to `(u.drop k).take (L - 1)` has period `p` whenever
`(u.drop k).take L` has period `p` and `p < L`. -/
private theorem hasPeriod_cons_of_drop_take {α : Type*} {u : List α} {k L p : ℕ}
    (hk : 1 ≤ k) (hp : 0 < p) (hpL : p < L) (hend : k + L ≤ u.length)
    (hper : HasPeriod ((u.drop k).take L) p) :
    HasPeriod (u[k - 1 + p]'(by omega) :: (u.drop k).take (L - 1)) p := by
  obtain ⟨p', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp.ne'
  refine ⟨hp, fun i hi => ?_⟩
  simp only [List.length_cons, List.length_take, List.length_drop] at hi
  cases i with
  | zero =>
    simp only [List.getElem_cons_zero, zero_add, List.getElem_cons_succ, List.getElem_take,
      List.getElem_drop]
    congr 1; omega
  | succ i =>
    have hsum : i + 1 + (p' + 1) = (i + (p' + 1)) + 1 := by omega
    simp only [hsum, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
    have h1 := hper.2 i (by simp only [List.length_take, List.length_drop]; omega)
    simp only [List.getElem_take, List.getElem_drop] at h1
    convert h1 using 2

/-- Helper for `robson89_two_level_nonperiodic`: given a nonperiodic length-`L₂` block ending at
`i` in `u`, walking backward from `s₀ = i + 1 - L₂` produces either a two-level nonperiodic block
`(k, len)` or a periodic prefix `u.take (s₀ + L₁)` of period `p ≤ L₁ / 2`. -/
private theorem two_level_of_nonperiodic_end {α : Type*} {u : List α} {i L₁ L₂ : ℕ}
    (hi : i < u.length) (hL₁ : 2 ≤ L₁) (hL₁₂ : L₁ ≤ L₂) (hL₂ : L₂ ≤ i + 1)
    (hnp : IsNonperiodic ((u.drop (i + 1 - L₂)).take L₂)) :
    (∃ k len : ℕ, k + len ≤ i + 1 ∧ L₂ ≤ len ∧ len ≤ 2 * L₂ ∧
        IsNonperiodic ((u.drop k).take L₁) ∧
        ∀ q : ℕ, 0 < q → 2 * q ≤ L₂ → ¬ HasPeriod ((u.drop k).take len) q) ∨
      (∃ p : ℕ, 0 < p ∧ 2 * p ≤ L₁ ∧ HasPeriod (u.take (i + 1 - L₂ + L₁)) p) := by
  classical
  let s₀ := i + 1 - L₂
  by_cases hnp_pref : IsNonperiodic ((u.drop s₀).take L₁)
  · left
    refine ⟨s₀, L₂, by omega, le_rfl, by omega, hnp_pref, fun q hq h2q hper => hnp q hq ?_ hper⟩
    simp only [List.length_take, List.length_drop]; omega
  · simp only [IsNonperiodic, not_forall, not_not] at hnp_pref
    obtain ⟨p, hp_pos, hp2, hper_pref⟩ := hnp_pref
    have hpref_len : ((u.drop s₀).take L₁).length = L₁ := by
      simp only [List.length_take, List.length_drop]; omega
    rw [hpref_len] at hp2
    have hex_k : ∃ k : ℕ, k ≤ s₀ ∧ HasPeriod ((u.drop k).take (s₀ + L₁ - k)) p :=
      ⟨s₀, le_rfl, by simpa [show s₀ + L₁ - s₀ = L₁ by omega] using hper_pref⟩
    let k := Nat.find hex_k
    obtain ⟨hks₀, hk_per⟩ := Nat.find_spec hex_k
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · right
      refine ⟨p, hp_pos, hp2, ?_⟩
      change HasPeriod ((u.drop k).take (s₀ + L₁ - k)) p at hk_per
      rw [hk0] at hk_per
      simpa [s₀] using hk_per
    · left
      have hbreak : ¬ HasPeriod ((u.drop (k - 1)).take (s₀ + L₁ - (k - 1))) p :=
        fun h => Nat.find_min hex_k (by omega) ⟨by omega, h⟩
      -- Since `(u.drop k).take (s₀ + L₁ - k)` has period `p` but starting at `k - 1` breaks it,
      -- the mismatch MUST occur at index `0`, i.e., `u[k - 1] ≠ u[k - 1 + p]`.
      have hdiff_k : u[k - 1]'(by omega) ≠ u[k - 1 + p]'(by omega) := by
        intro heq
        apply hbreak
        refine ⟨hp_pos, fun r hr => ?_⟩
        simp only [List.length_take, List.length_drop] at hr
        simp only [List.getElem_take, List.getElem_drop]
        cases r with
        | zero => simpa [Nat.add_zero] using heq
        | succ r =>
          have h1 := hk_per.2 r (by simp only [List.length_take, List.length_drop]; omega)
          simp only [List.getElem_take, List.getElem_drop] at h1
          have e1 : k - 1 + (r + 1) = k + r := by omega
          have e2 : k - 1 + (r + 1 + p) = k + (r + p) := by omega
          convert h1 using 2
      -- Any length `L` with `2 * p ≤ L ≤ s₀ + L₁ - (k - 1)` gives `IsNonperiodic ((u.drop (k - 1)).take L)`
      have hnp_at : ∀ L : ℕ, 2 * p ≤ L → L ≤ s₀ + L₁ - k →
          IsNonperiodic ((u.drop (k - 1)).take L) := by
        intro L h2pL hL_le
        have hdrop_eq : (u.drop (k - 1)).take L =
            u[k - 1]'(by omega) :: (u.drop k).take (L - 1) := by
          have h1 := List.drop_eq_getElem_cons (show k - 1 < u.length by omega)
          rw [show k - 1 + 1 = k by omega] at h1
          cases L with
          | zero => omega
          | succ L' => rw [h1, List.take_succ_cons]; rfl
        have hper_L : HasPeriod ((u.drop k).take L) p := by
          change HasPeriod ((u.drop k).take (s₀ + L₁ - k)) p at hk_per
          have hsub := hasPeriod_drop_take (d := 0) (len := L) hk_per
          simpa [List.take_take, Nat.min_eq_left hL_le] using hsub
        have hper_alt := hasPeriod_cons_of_drop_take hk_pos hp_pos (by omega) (by omega) hper_L
        have hnot_alt : ¬ IsNonperiodic (u[k - 1 + p]'(by omega) :: (u.drop k).take (L - 1)) := by
          intro hnp_a
          apply hnp_a p hp_pos ?_ hper_alt
          simp only [List.length_cons, List.length_take, List.length_drop]; omega
        rw [hdrop_eq]
        exact (robson89_lemma1_mirror hdiff_k).resolve_right hnot_alt
      have hnp_L₁ : IsNonperiodic ((u.drop (k - 1)).take L₁) := hnp_at L₁ hp2 (by omega)
      by_cases hclose : i + 1 - (k - 1) ≤ 2 * L₂
      · refine ⟨k - 1, i + 1 - (k - 1), by omega, by omega, hclose, hnp_L₁,
          fun q hq h2q hper => ?_⟩
        -- `(u.drop s₀).take L₂` is a suffix of `(u.drop (k - 1)).take (i + 1 - (k - 1))`
        have hsuf : HasPeriod ((u.drop s₀).take L₂) q := by
          have hsub := hasPeriod_drop_take (d := s₀ - (k - 1)) (len := L₂) hper
          have heq_f : (((u.drop (k - 1)).take (i + 1 - (k - 1))).drop (s₀ - (k - 1))).take L₂ =
              (u.drop s₀).take L₂ := by
            rw [List.drop_take, List.take_take, List.drop_drop,
              show k - 1 + (s₀ - (k - 1)) = s₀ by omega,
              Nat.min_eq_left (by omega : L₂ ≤ i + 1 - (k - 1) - (s₀ - (k - 1)))]
          rwa [heq_f] at hsub
        exact hnp q hq (by simp [List.length_take, List.length_drop]; omega) hsuf
      · refine ⟨k - 1, L₂, by omega, le_rfl, by omega, hnp_L₁, fun q hq h2q hper => ?_⟩
        have hnp_L₂ : IsNonperiodic ((u.drop (k - 1)).take L₂) := hnp_at L₂ (by omega) (by omega)
        exact hnp_L₂ q hq (by simp [List.length_take, List.length_drop]; omega) hper

/-- **Robson '89 Theorem 3 Two-Level Nonperiodic Block Lemma:**
given equal-length words `w, x` first differing at `i` and target block lengths `2 ≤ L₁ ≤ L₂ ≤ i + 1`,
either one of `w, x` contains a substring `S = (u.drop k).take len` ending at or before `i` with
`L₂ ≤ len ≤ 2 L₂`, nonperiodic `L₁`-prefix, and no period `≤ L₂ / 2`; OR `w.take (i + 1 - L₂ + L₁)`
(hence also `x.take (i + 1 - L₂ + L₁)` when `L₁ < L₂`) has a period `p ≤ L₁ / 2`. -/
theorem robson89_two_level_nonperiodic {α : Type*} {w x : List α} {i L₁ L₂ : ℕ}
    (hiw : i < w.length) (hix : i < x.length) (hpre : w.take i = x.take i)
    (hdiff : w[i]'hiw ≠ x[i]'hix) (hL₁ : 2 ≤ L₁) (hL₁₂ : L₁ ≤ L₂) (hL₂ : L₂ ≤ i + 1) :
    (∃ u : List α, (u = w ∨ u = x) ∧ ∃ k len : ℕ, k + len ≤ i + 1 ∧ L₂ ≤ len ∧ len ≤ 2 * L₂ ∧
        IsNonperiodic ((u.drop k).take L₁) ∧
        ∀ q : ℕ, 0 < q → 2 * q ≤ L₂ → ¬ HasPeriod ((u.drop k).take len) q) ∨
      (∃ u : List α, (u = w ∨ u = x) ∧ ∃ p : ℕ, 0 < p ∧ 2 * p ≤ L₁ ∧
        HasPeriod (u.take (i + 1 - L₂ + L₁)) p) := by
  let s₀ := i + 1 - L₂
  let pref := (w.take i).drop s₀
  have hw_sub : (w.drop s₀).take L₂ = pref ++ [w[i]'hiw] := by
    have htake_w : (w.take (i + 1)).drop s₀ = pref ++ [w[i]'hiw] := by
      rw [List.take_succ_eq_append_getElem hiw,
        List.drop_append_of_le_length (by simp [List.length_take]; omega)]
    rwa [List.drop_take, show i + 1 - s₀ = L₂ by omega] at htake_w
  have hx_sub : (x.drop s₀).take L₂ = pref ++ [x[i]'hix] := by
    have htake_x : (x.take (i + 1)).drop s₀ = pref ++ [x[i]'hix] := by
      rw [List.take_succ_eq_append_getElem hix,
        List.drop_append_of_le_length (by simp [List.length_take]; omega)]
      dsimp [pref]; rw [hpre]
    rwa [List.drop_take, show i + 1 - s₀ = L₂ by omega] at htake_x
  rcases robson89_lemma1 hdiff with hnp_w | hnp_x
  · rcases two_level_of_nonperiodic_end hiw hL₁ hL₁₂ hL₂ (by rw [hw_sub]; exact hnp_w) with h1 | h2
    · exact Or.inl ⟨w, Or.inl rfl, h1⟩
    · exact Or.inr ⟨w, Or.inl rfl, h2⟩
  · rcases two_level_of_nonperiodic_end hix hL₁ hL₁₂ hL₂ (by rw [hx_sub]; exact hnp_x) with h1 | h2
    · exact Or.inl ⟨x, Or.inr rfl, h1⟩
    · exact Or.inr ⟨x, Or.inr rfl, h2⟩

end PNP.SeparatingWordsPeriodsAndGroupAutomataCore
