/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import PNP.INW94RecursiveGeneratorCore

/-!
# The INW generator fools read-once branching programs and communication networks

This module proves the main theorems of Impagliazzo, Nisan, and Wigderson,
*Pseudorandomness for network algorithms* (STOC 1994, `doi:10.1145/195058.195190`), for the
generator `inwGen` of `PNP.INW94RecursiveGeneratorCore`.

## Main results

* `inw94_fools_robp_matrix`: for every INW tower, every width-`w` program of length `2 ^ k`, and
  every start state, the end-state distributions under the generator and under uniform input differ
  by at most `inwErr lam w k` in total variation (max-row `L₁` norm). Here
  `inwErr 0 = 0` and `inwErr (k + 1) = 2 * inwErr k + lam k * w`.
* `inw94_fools_robp` and `inw94_fools_layered_robp`: the acceptance probabilities differ by at
  most the same amount. The second version is stated for an arbitrary list of `2 ^ k` layers and
  the uniform distribution on `List.Vector Sym (2 ^ k)`.
* `concreteTower b ℓ`: the tower whose level-`k` graph is the explicit AGHP Cayley expander of
  `PNP.INW94SpectralExpanderCore`, transported onto the level-`k` seed set. Its seeds have
  exactly `b + 2 ℓ k` bits (`card_concreteSeed`).
* `inw94_fools_robp_explicit`: for blocks of `b` bits, depth `k`, width `w ≤ 2 ^ c` and error
  `2 ^ (-e)`, the parameter choice `ℓ = inwEll b k c e` makes the generator fool every such
  program within `2 ^ (-e)` using `inwSeedBits b k c e = b + 2 ℓ k` seed bits, where
  `ℓ = k + c + e + s` and `2 ^ s ≤ 4 (b + 2k(k + c + e) + 2k + 1)²`. Thus the seed length is
  `O(log n · log(n w / ε))` for `n = 2 ^ k` blocks.
* `inwSeedBits_le_sq`: if `b, c, e ≤ C (k + 1)` then the seed length is at most
  `(25 C + 30) (k + 1)²`, i.e. `O(log² n)` for polynomial width and inverse-polynomial error.
* `inw94_fools_bounded_comm_network`: a pipeline network of `2 ^ k` processors that pass `c`-bit
  messages across every cut is a width-`2 ^ c` program, so it is fooled with the same error and
  seed length `O(log n · (c + log(n / ε)))`. `inw94_network_cut_fooled` is the INW cut lemma:
  replacing independent halves by expander-correlated halves changes the acceptance probability
  of the network by at most `lam_k * √(2 ^ (c + 1))`.
* `inw94_rl_deterministic_space_sim`: enumerating all `2 ^ (b + 2 ℓ k)` seeds estimates the
  acceptance probability of a width-`w` program within `1 / 6` and so decides every
  bounded-error program correctly. `inwEnumerationRegisterBits` counts the registers of the
  enumeration and is `O(log² n)` in the polynomial regime.

## Scope

The machine model is the layered read-once branching program (`Prog`, `runList`). The usual
translation from space-bounded randomized Turing machines to such programs (configurations as
states) is not formalized here, and `inwEnumerationRegisterBits` is register accounting for the
enumeration, not a theorem about a space-bounded machine.
-/

namespace PNP.INW94ROBPAndNetworkFoolingTheorem

open Finset PNP.INW94SpectralExpanderCore PNP.INW94RecursiveGeneratorCore

section Generic

variable {Sym : Type} [Fintype Sym] [Nonempty Sym] {Lab : ℕ → Type} [∀ k, Fintype (Lab k)]
  [∀ k, Nonempty (Lab k)] (T : INWTower Sym Lab) {w : ℕ}

/-- The expected transition matrix of `P` on the output of the level-`k` generator. -/
noncomputable def genMat (k : ℕ) (P : Prog w Sym k) : Matrix (Fin w) (Fin w) ℝ :=
  avgMat (fun z : Seed Sym Lab k => transMat P (inwGen T k z))

omit [Nonempty Sym] [∀ k, Nonempty (Lab k)] in
/-- The expected transition matrix of `P` on uniformly random input. -/
noncomputable def uniMat {k : ℕ} (P : Prog w Sym k) : Matrix (Fin w) (Fin w) ℝ :=
  avgMat (fun x : Word Sym k => transMat P x)

/-- The INW error recurrence: `inwErr 0 = 0` and `inwErr (k + 1) = 2 inwErr k + lam k * w`. -/
def inwErr (lam : ℕ → ℝ) (w : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => 2 * inwErr lam w k + lam k * w

/-- The INW error is nonnegative when the mixing parameters are. -/
theorem inwErr_nonneg {lam : ℕ → ℝ} (hlam : ∀ k, 0 ≤ lam k) : ∀ k, 0 ≤ inwErr lam w k
  | 0 => le_rfl
  | k + 1 => by
    have := inwErr_nonneg hlam k
    simp only [inwErr]
    have : 0 ≤ lam k * w := mul_nonneg (hlam k) (Nat.cast_nonneg _)
    linarith

/-- Closed form: if `lam j ≤ Λ` for every level `j < k`, then `inwErr k ≤ (2 ^ k - 1) Λ w`. -/
theorem inwErr_le {lam : ℕ → ℝ} {Λ : ℝ} :
    ∀ k, (∀ j, j < k → lam j ≤ Λ) → inwErr lam w k ≤ (2 ^ k - 1) * Λ * w
  | 0, _ => by simp [inwErr]
  | k + 1, h => by
    have ih := inwErr_le k fun j hj => h j (by omega)
    have hk : lam k * w ≤ Λ * w := mul_le_mul_of_nonneg_right (h k (by omega)) (Nat.cast_nonneg _)
    simp only [inwErr, pow_succ]
    nlinarith

omit [Nonempty Sym] [∀ k, Nonempty (Lab k)] in
/-- Generator transition matrices are stochastic. -/
theorem genMat_stochastic [Nonempty Sym] [∀ k, Nonempty (Lab k)] (k : ℕ) (P : Prog w Sym k) :
    IsStochastic (genMat T k P) :=
  avgMat_stochastic fun _ => transMat_stochastic _ _

omit [∀ k, Nonempty (Lab k)] in
/-- Uniform transition matrices are stochastic. -/
theorem uniMat_stochastic {k : ℕ} (P : Prog w Sym k) : IsStochastic (uniMat P) :=
  avgMat_stochastic fun _ => transMat_stochastic _ _

omit [Nonempty Sym] [∀ k, Nonempty (Lab k)] in
/-- Uniform input on a concatenation is a pair of independent uniform halves, so the uniform
transition matrix of a concatenated program is the product of the two halves' matrices. -/
theorem uniMat_succ {k : ℕ} (P1 P2 : Prog w Sym k) :
    uniMat (k := k + 1) ((P1, P2) : Prog w Sym k × Prog w Sym k) = uniMat P1 * uniMat P2 := by
  unfold uniMat
  rw [← avgMat_prod_mul]
  show avgMat (X := Word Sym k × Word Sym k) (fun x => transMat (k := k + 1)
    ((P1, P2) : Prog w Sym k × Prog w Sym k) x) = _
  congr 1
  funext x
  exact transMat_succ P1 P2 x.1 x.2

omit [Nonempty Sym] [∀ k, Nonempty (Lab k)] in
/-- On a level-`k + 1` seed `(z, e)`, the generator transition matrix is the expected product of
the halves' matrices over a uniformly random edge of `Γ_k`. -/
theorem genMat_succ {k : ℕ} (P1 P2 : Prog w Sym k) :
    genMat T (k + 1) ((P1, P2) : Prog w Sym k × Prog w Sym k)
      = edgeMat (T.graph k) (fun z => transMat P1 (inwGen T k z))
          (fun z => transMat P2 (inwGen T k z)) := by
  ext s t
  unfold genMat edgeMat avgMat
  show avg (fun z : Seed Sym Lab k × Lab k =>
    transMat (k := k + 1) ((P1, P2) : Prog w Sym k × Prog w Sym k) (inwGen T (k + 1) z) s t) = _
  rw [avg_prod]
  simp only [inwGen_succ, transMat_succ]

/-- **INW94 Main Theorem 1, matrix form.** For every program `P` of width `w` and length `2 ^ k`
and every start state, the end-state distribution under the generator is within
`inwErr T.lam w k` of the uniform one in total variation (max-row `L₁` norm). -/
theorem inw94_fools_robp_matrix :
    ∀ (k : ℕ) (P : Prog w Sym k), RowL1Le (genMat T k P - uniMat P) (inwErr T.lam w k)
  | 0, P => by
    have h : genMat T 0 P = uniMat P := rfl
    intro s
    simp [h, inwErr]
  | k + 1, P => by
    obtain ⟨P1, P2⟩ := (P : Prog w Sym k × Prog w Sym k)
    set A : Seed Sym Lab k → Matrix (Fin w) (Fin w) ℝ := fun z => transMat P1 (inwGen T k z)
    set B : Seed Sym Lab k → Matrix (Fin w) (Fin w) ℝ := fun z => transMat P2 (inwGen T k z)
    have hA : avgMat A = genMat T k P1 := rfl
    have hB : avgMat B = genMat T k P2 := rfl
    have hdecomp : genMat T (k + 1) ((P1, P2) : Prog w Sym k × Prog w Sym k)
          - uniMat (k := k + 1) ((P1, P2) : Prog w Sym k × Prog w Sym k)
        = (edgeMat (T.graph k) A B - avgMat A * avgMat B)
          + ((genMat T k P1 - uniMat P1) * genMat T k P2
            + uniMat P1 * (genMat T k P2 - uniMat P2)) := by
      rw [genMat_succ, uniMat_succ, hA, hB]
      simp only [sub_mul, mul_sub]
      abel
    show RowL1Le (genMat T (k + 1) ((P1, P2) : Prog w Sym k × Prog w Sym k)
      - uniMat (k := k + 1) ((P1, P2) : Prog w Sym k × Prog w Sym k)) _
    rw [hdecomp]
    have h1 := inw_one_step_error (T.mixing k) (T.lam_nonneg k) A B
      (fun _ => transMat_stochastic _ _) (fun _ => transMat_stochastic _ _)
    have h2 := (inw94_fools_robp_matrix k P1).mul (genMat_stochastic T k P2).rowL1 zero_le_one
    have h3 := (uniMat_stochastic P1).rowL1.mul (inw94_fools_robp_matrix k P2)
      (inwErr_nonneg T.lam_nonneg k)
    refine (h1.add (h2.add h3)).mono (le_of_eq ?_)
    simp only [inwErr]
    ring

/-- The probability that `P`, started at `s`, ends in `acc` on the generator's output. -/
noncomputable def genAccept (k : ℕ) (P : Prog w Sym k) (s : Fin w) (acc : Finset (Fin w)) : ℝ :=
  avg (fun z : Seed Sym Lab k => if run P s (inwGen T k z) ∈ acc then 1 else 0)

omit [Nonempty Sym] [∀ k, Nonempty (Lab k)] in
/-- The probability that `P`, started at `s`, ends in `acc` on uniformly random input. -/
noncomputable def uniAccept {k : ℕ} (P : Prog w Sym k) (s : Fin w) (acc : Finset (Fin w)) : ℝ :=
  avg (fun x : Word Sym k => if run P s x ∈ acc then 1 else 0)

omit [Fintype Sym] [Nonempty Sym] [∀ k, Nonempty (Lab k)] in
/-- An acceptance probability is a sum of entries of the expected transition matrix. -/
theorem avg_accept_eq_sum {X : Type} [Fintype X] {k : ℕ} (P : Prog w Sym k) (φ : X → Word Sym k)
    (s : Fin w) (acc : Finset (Fin w)) :
    avg (fun x => if run P s (φ x) ∈ acc then (1 : ℝ) else 0)
      = ∑ t ∈ acc, avgMat (fun x => transMat P (φ x)) s t := by
  simp only [avgMat]
  rw [← avg_sum]
  congr 1
  funext x
  simp only [transMat]
  rw [Finset.sum_ite_eq]

omit [Nonempty Sym] [∀ k, Nonempty (Lab k)] in
/-- A row-`L₁` bound controls the difference of acceptance probabilities for every accepting
set. -/
theorem abs_sum_le_of_rowL1 {M : Matrix (Fin w) (Fin w) ℝ} {ε : ℝ} (hM : RowL1Le M ε) (s : Fin w)
    (acc : Finset (Fin w)) : |∑ t ∈ acc, M s t| ≤ ε := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ acc) fun t _ _ => abs_nonneg _).trans (hM s))

/-- **INW94 Main Theorem 1** (`inw94_fools_robp`). The generator fools every width-`w`,
length-`2 ^ k` read-once branching program within `inwErr T.lam w k`: for every start state and
every accepting set, the acceptance probabilities differ by at most that amount. -/
theorem inw94_fools_robp (k : ℕ) (P : Prog w Sym k) (s : Fin w) (acc : Finset (Fin w)) :
    |genAccept T k P s acc - uniAccept P s acc| ≤ inwErr T.lam w k := by
  unfold genAccept uniAccept
  rw [avg_accept_eq_sum, avg_accept_eq_sum P (fun x => x), ← Finset.sum_sub_distrib]
  exact abs_sum_le_of_rowL1 (inw94_fools_robp_matrix T k P) s acc

/-- **INW94 Main Theorem 1, list form.** For every list of `2 ^ k` layers of width `w`, every
start state, and every accepting set, the acceptance probability of the usual left-to-right
evaluation on the generator's output is within `inwErr T.lam w k` of its acceptance probability
on a uniformly random string of `2 ^ k` symbols. -/
theorem inw94_fools_layered_robp (k : ℕ) (layers : List (Layer w Sym))
    (hl : layers.length = 2 ^ k) (s : Fin w) (acc : Finset (Fin w)) :
    |avg (fun z : Seed Sym Lab k =>
        if runList layers s (Word.toList (inwGen T k z)) ∈ acc then (1 : ℝ) else 0)
      - avg (fun v : List.Vector Sym (2 ^ k) =>
        if runList layers s v.toList ∈ acc then (1 : ℝ) else 0)| ≤ inwErr T.lam w k := by
  obtain ⟨P, rfl⟩ := Word.exists_of_list k layers hl
  have h := inw94_fools_robp T k P s acc
  rw [← avg_word_eq_avg_vector k]
  unfold genAccept uniAccept at h
  simp only [run_eq_runList] at h
  exact h

end Generic

section Concrete

/-- Input blocks of `b` bits. -/
abbrev Block (b : ℕ) : Type := Fin b → Bool

/-- The labels of the concrete tower at every level: pairs of elements of `𝔽_{2^ℓ}`. -/
abbrev ConcreteLab (ℓ : ℕ) (_k : ℕ) : Type := GF2 ℓ × GF2 ℓ

/-- Seeds of the level-`k` concrete generator. -/
abbrev ConcreteSeed (b ℓ k : ℕ) : Type := Seed (Block b) (ConcreteLab ℓ) k

/-- A level-`k` concrete seed has exactly `b + 2 ℓ k` bits. -/
theorem card_concreteSeed (b : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    ∀ k, Fintype.card (ConcreteSeed b ℓ k) = 2 ^ (b + 2 * ℓ * k)
  | 0 => by
    show Fintype.card (Block b) = _
    simp
  | k + 1 => by
    rw [Seed.card_succ, card_concreteSeed b hℓ k]
    show 2 ^ (b + 2 * ℓ * k) * Fintype.card (GF2 ℓ × GF2 ℓ) = _
    rw [card_cubeExpander_labels hℓ, ← pow_add]
    congr 1
    ring

/-- A chosen identification of level-`k` concrete seeds with the cube `𝔽₂^(b + 2 ℓ k)`. -/
noncomputable def seedEquiv (b : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) (k : ℕ) :
    ConcreteSeed b ℓ k ≃ Cube (b + 2 * ℓ * k) :=
  Fintype.equivOfCardEq (by rw [card_concreteSeed b hℓ k, card_cube])

/-- **The concrete INW tower.** The level-`k` graph is the AGHP Cayley expander on
`𝔽₂^(b + 2 ℓ k)` over `𝔽_{2^ℓ}`, transported onto the level-`k` seeds. It has mixing parameter
`(b + 2 ℓ k - 1) / 2 ^ ℓ` and `2 ℓ` label bits. -/
noncomputable def concreteTower (b : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) :
    INWTower (Block b) (ConcreteLab ℓ) where
  graph k := (cubeExpander (b + 2 * ℓ * k) ℓ).transport (seedEquiv b hℓ k).symm
  lam k := ((b + 2 * ℓ * k - 1 : ℕ) : ℝ) / 2 ^ ℓ
  lam_nonneg k := by positivity
  mixing k := (cubeExpander_hasMixing _ hℓ).transport _

/-- The mixing parameters of all levels below `k` are at most `(b + 2 ℓ k) / 2 ^ ℓ`. -/
theorem concreteTower_lam_le (b : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) {j k : ℕ} (hj : j < k) :
    (concreteTower b hℓ).lam j ≤ ((b + 2 * ℓ * k : ℕ) : ℝ) / 2 ^ ℓ := by
  show ((b + 2 * ℓ * j - 1 : ℕ) : ℝ) / 2 ^ ℓ ≤ _
  have h : b + 2 * ℓ * j - 1 ≤ b + 2 * ℓ * k := by
    have : 2 * ℓ * j ≤ 2 * ℓ * k := Nat.mul_le_mul_left _ hj.le
    omega
  gcongr

/-- The concrete generator fools every width-`w`, length-`2 ^ k` program within
`(2 ^ k - 1) * ((b + 2 ℓ k) / 2 ^ ℓ) * w`. -/
theorem concrete_inw94_fools (b : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) (k w : ℕ) (P : Prog w (Block b) k)
    (s : Fin w) (acc : Finset (Fin w)) :
    |genAccept (concreteTower b hℓ) k P s acc - uniAccept P s acc|
      ≤ (2 ^ k - 1) * (((b + 2 * ℓ * k : ℕ) : ℝ) / 2 ^ ℓ) * w :=
  (inw94_fools_robp _ k P s acc).trans
    (inwErr_le k fun _ hj => concreteTower_lam_le b hℓ hj)

/-- The slack exponent `s` of the explicit parameter choice. It satisfies
`b + 2 k (k + c + e + s) ≤ 2 ^ s` (`seedBits_le_two_pow_slack`) and
`2 ^ s ≤ 4 (b + 2 k (k + c + e) + 2 k + 1)²` (`two_pow_inwSlack_le`). -/
def inwSlack (b k c e : ℕ) : ℕ := 2 * (Nat.log 2 (b + 2 * k * (k + c + e) + 2 * k) + 1)

/-- The field size exponent `ℓ = k + c + e + s` used at every level. -/
def inwEll (b k c e : ℕ) : ℕ := k + c + e + inwSlack b k c e

/-- The seed length `b + 2 ℓ k` of the explicit generator. -/
def inwSeedBits (b k c e : ℕ) : ℕ := b + 2 * inwEll b k c e * k

/-- The explicit field exponent is positive. -/
theorem inwEll_ne_zero (b k c e : ℕ) : inwEll b k c e ≠ 0 := by
  unfold inwEll inwSlack
  omega

/-- `2 q ≤ 2 ^ q` for every natural number `q`. -/
theorem two_mul_le_two_pow : ∀ q : ℕ, 2 * q ≤ 2 ^ q
  | 0 => by norm_num
  | 1 => by norm_num
  | q + 2 => by
    have := two_mul_le_two_pow (q + 1)
    rw [pow_succ]
    omega

/-- The slack absorbs the level count: `b + 2 ℓ k ≤ 2 ^ s`. -/
theorem seedBits_le_two_pow_slack (b k c e : ℕ) :
    b + 2 * inwEll b k c e * k ≤ 2 ^ inwSlack b k c e := by
  set X := b + 2 * k * (k + c + e) + 2 * k with hX
  set q := Nat.log 2 X + 1 with hq
  have hXq : X < 2 ^ q := Nat.lt_pow_succ_log_self (by norm_num) X
  have h1 : 2 * q ≤ 2 ^ q := two_mul_le_two_pow q
  have h2 : 1 ≤ 2 ^ q := Nat.one_le_two_pow
  have hs : inwSlack b k c e = 2 * q := rfl
  have heq : b + 2 * inwEll b k c e * k = (b + 2 * k * (k + c + e)) + 2 * k * (2 * q) := by
    unfold inwEll
    rw [hs]
    ring
  rw [heq, hs]
  calc (b + 2 * k * (k + c + e)) + 2 * k * (2 * q)
      ≤ (b + 2 * k * (k + c + e)) * 2 ^ q + 2 * k * 2 ^ q :=
        add_le_add (Nat.le_mul_of_pos_right _ h2) (Nat.mul_le_mul_left _ h1)
    _ = X * 2 ^ q := by rw [hX]; ring
    _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul_right _ hXq.le
    _ = 2 ^ (2 * q) := by rw [← pow_add, two_mul]

/-- The slack is logarithmic: `2 ^ s ≤ 4 (b + 2 k (k + c + e) + 2 k + 1)²`. -/
theorem two_pow_inwSlack_le (b k c e : ℕ) :
    2 ^ inwSlack b k c e ≤ 4 * (b + 2 * k * (k + c + e) + 2 * k + 1) ^ 2 := by
  set X := b + 2 * k * (k + c + e) + 2 * k
  have hpow : 2 ^ Nat.log 2 X ≤ X + 1 := by
    rcases Nat.eq_zero_or_pos X with h | h
    · rw [h]
      simp
    · exact (Nat.pow_log_le_self 2 h.ne').trans (Nat.le_succ _)
  have : 2 ^ inwSlack b k c e = 4 * (2 ^ Nat.log 2 X) ^ 2 := by
    unfold inwSlack
    rw [show 2 * (Nat.log 2 X + 1) = 2 * Nat.log 2 X + 2 by ring, pow_add, pow_mul']
    ring
  rw [this]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpow 2)

/-- **INW94 Main Theorem 1 with explicit parameters.** With blocks of `b` bits, `2 ^ k` blocks,
width `w ≤ 2 ^ c`, and target error `2 ^ (-e)`, the concrete generator with
`ℓ = inwEll b k c e` fools every width-`w` program of length `2 ^ k` within `2 ^ (-e)`. Its seeds
have exactly `inwSeedBits b k c e = b + 2 ℓ k` bits. -/
theorem inw94_fools_robp_explicit (b k c e w : ℕ) (hw : w ≤ 2 ^ c) (P : Prog w (Block b) k)
    (s : Fin w) (acc : Finset (Fin w)) :
    |genAccept (concreteTower b (inwEll_ne_zero b k c e)) k P s acc - uniAccept P s acc|
        ≤ 1 / 2 ^ e ∧
      Fintype.card (ConcreteSeed b (inwEll b k c e) k) = 2 ^ inwSeedBits b k c e := by
  refine ⟨(concrete_inw94_fools b (inwEll_ne_zero b k c e) k w P s acc).trans ?_,
    card_concreteSeed b (inwEll_ne_zero b k c e) k⟩
  set ℓ := inwEll b k c e
  set sl := inwSlack b k c e
  have hN : ((b + 2 * ℓ * k : ℕ) : ℝ) ≤ 2 ^ sl := by
    exact_mod_cast seedBits_le_two_pow_slack b k c e
  have hw' : (w : ℝ) ≤ 2 ^ c := by exact_mod_cast hw
  have hℓ : (2 : ℝ) ^ ℓ = 2 ^ k * 2 ^ c * 2 ^ e * 2 ^ sl := by
    simp only [ℓ, inwEll, sl, pow_add]
  have hk : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hfac : (0 : ℝ) ≤ ((b + 2 * ℓ * k : ℕ) : ℝ) / 2 ^ ℓ := by positivity
  calc (2 ^ k - 1) * (((b + 2 * ℓ * k : ℕ) : ℝ) / 2 ^ ℓ) * w
      ≤ 2 ^ k * (2 ^ sl / 2 ^ ℓ) * 2 ^ c := by
        apply mul_le_mul _ hw' (Nat.cast_nonneg _) (by positivity)
        apply mul_le_mul (by linarith) _ hfac (by positivity)
        gcongr
    _ = 1 / 2 ^ e := by
        rw [hℓ]
        field_simp

/-- **Polynomial regime: seed length `O(log² n)`.** If the block length, the width exponent, and
the error exponent are all at most `C (k + 1)`, the seed length is at most
`(25 C + 30) (k + 1)²`, i.e. `O(log² n)` for `n = 2 ^ k` blocks. -/
theorem inwSeedBits_le_sq (C b k c e : ℕ) (hb : b ≤ C * (k + 1)) (hc : c ≤ C * (k + 1))
    (he : e ≤ C * (k + 1)) : inwSeedBits b k c e ≤ (25 * C + 30) * (k + 1) ^ 2 := by
  set K := k + 1 with hK
  have hK1 : 1 ≤ K := by omega
  set X := b + 2 * k * (k + c + e) + 2 * k with hX
  have hXle : X ≤ (5 * C + 4) * K ^ 2 := by
    have hk : k ≤ K := by omega
    have h1 : 2 * k * (k + c + e) ≤ 2 * K * (K + 2 * C * K) := by
      apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hk)
      nlinarith
    nlinarith
  have hpow : (5 * C + 4) * K ^ 2 ≤ 2 ^ (5 * C + 4 + 2 * K) := by
    have h1 : 5 * C + 4 ≤ 2 ^ (5 * C + 4) := (Nat.lt_two_pow_self).le
    have h2 : K ^ 2 ≤ 2 ^ (2 * K) := by
      rw [pow_mul', pow_two, pow_two]
      have := (Nat.lt_two_pow_self (n := K)).le
      exact Nat.mul_le_mul this this
    rw [pow_add]
    exact Nat.mul_le_mul h1 h2
  have hlog : Nat.log 2 X ≤ 5 * C + 4 + 2 * K := by
    have := Nat.log_mono_right (b := 2) (hXle.trans hpow)
    rwa [Nat.log_pow (by norm_num)] at this
  have hs : inwSlack b k c e ≤ (10 * C + 14) * K := by
    unfold inwSlack
    rw [← hX]
    nlinarith
  have hl : inwEll b k c e ≤ (12 * C + 15) * K := by
    unfold inwEll
    nlinarith
  unfold inwSeedBits
  have hkK : k ≤ K := by omega
  nlinarith

end Concrete

section Network

variable {Sym : Type}

/-- `c`-bit messages. -/
abbrev Msg (c : ℕ) : Type := Fin c → Bool

/-- A pipeline network of processors with `c`-bit links. Processor `i` receives a `c`-bit
message from processor `i - 1`, reads its own input block, and sends a `c`-bit message to
processor `i + 1`. The last message is decoded into the output. Exactly `c` bits cross every cut
between consecutive processors. -/
structure ChainNetwork (c : ℕ) (Sym : Type) where
  -- The processors, in pipeline order.
  procs : List (Msg c → Sym → Msg c)
  -- The message received by the first processor.
  init : Msg c
  -- The decoding of the final message.
  out : Msg c → Bool

/-- The message emitted by the last of the processors `ps` on the input blocks `xs`, when the
first processor receives `m`. -/
def passMsgs {c : ℕ} : List (Msg c → Sym → Msg c) → Msg c → List Sym → Msg c
  | p :: ps, m, a :: as => passMsgs ps (p m a) as
  | [], m, _ => m
  | _ :: _, m, [] => m

/-- The output of a pipeline network on a list of input blocks. -/
def ChainNetwork.eval {c : ℕ} (N : ChainNetwork c Sym) (x : List Sym) : Bool :=
  N.out (passMsgs N.procs N.init x)

/-- Message passing across a cut: the processors after the cut see the processors before it only
through the single `c`-bit message crossing the cut. -/
theorem passMsgs_append {c : ℕ} :
    (ps₁ ps₂ : List (Msg c → Sym → Msg c)) → (m : Msg c) → (x₁ x₂ : List Sym) →
      ps₁.length = x₁.length →
      passMsgs (ps₁ ++ ps₂) m (x₁ ++ x₂) = passMsgs ps₂ (passMsgs ps₁ m x₁) x₂
  | [], _, _, [], _, _ => rfl
  | [], _, _, _ :: _, _, h => by simp at h
  | _ :: _, _, _, [], _, h => by simp at h
  | p :: ps, ps₂, m, a :: as, x₂, h => by
    simp only [List.cons_append, passMsgs]
    exact passMsgs_append ps ps₂ (p m a) as x₂ (by simpa using h)

/-- **Cut decomposition.** Splitting the processors as `ps₁ ++ ps₂` and the input as `x₁ ++ x₂`
(with matching lengths), the output is a function of the `c`-bit cut message and of `x₂`. -/
theorem ChainNetwork.eval_cut {c : ℕ} (N : ChainNetwork c Sym) (ps₁ ps₂ : List (Msg c → Sym → Msg c))
    (hN : N.procs = ps₁ ++ ps₂) (x₁ x₂ : List Sym) (hl : ps₁.length = x₁.length) :
    N.eval (x₁ ++ x₂) = N.out (passMsgs ps₂ (passMsgs ps₁ N.init x₁) x₂) := by
  rw [ChainNetwork.eval, hN, passMsgs_append _ _ _ _ _ hl]

/-- A chosen bijection between `c`-bit messages and the `2 ^ c` states of a width-`2 ^ c`
program. -/
noncomputable def msgEquiv (c : ℕ) : Msg c ≃ Fin (2 ^ c) :=
  Fintype.equivOfCardEq (by simp)

/-- A processor viewed as a layer of a width-`2 ^ c` branching program. -/
noncomputable def procLayer {c : ℕ} (p : Msg c → Sym → Msg c) : Layer (2 ^ c) Sym :=
  fun s a => msgEquiv c (p ((msgEquiv c).symm s) a)

/-- Running the layers of a network is message passing, up to the state encoding. -/
theorem runList_procLayers {c : ℕ} :
    (ps : List (Msg c → Sym → Msg c)) → (m : Msg c) → (x : List Sym) →
      runList (ps.map procLayer) (msgEquiv c m) x = msgEquiv c (passMsgs ps m x)
  | [], _, _ => by simp [runList, passMsgs]
  | _ :: _, _, [] => by simp [runList, passMsgs]
  | p :: ps, m, a :: as => by
    simp only [List.map_cons, runList, passMsgs, procLayer, Equiv.symm_apply_apply]
    exact runList_procLayers ps (p m a) as

/-- The accepting states of the width-`2 ^ c` program attached to a network. -/
noncomputable def ChainNetwork.acceptSet {c : ℕ} (N : ChainNetwork c Sym) : Finset (Fin (2 ^ c)) :=
  Finset.univ.filter fun t => N.out ((msgEquiv c).symm t) = true

/-- A network's output is the acceptance of its width-`2 ^ c` program. -/
theorem ChainNetwork.boolReal_eval {c : ℕ} (N : ChainNetwork c Sym) (x : List Sym) :
    boolReal (N.eval x)
      = if runList (N.procs.map procLayer) (msgEquiv c N.init) x ∈ N.acceptSet then 1 else 0 := by
  rw [runList_procLayers]
  by_cases h : N.out (passMsgs N.procs N.init x) = true <;>
    simp [h, ChainNetwork.acceptSet, ChainNetwork.eval, boolReal]

variable [Fintype Sym] [Nonempty Sym] {Lab : ℕ → Type} [∀ k, Fintype (Lab k)]
  [∀ k, Nonempty (Lab k)] (T : INWTower Sym Lab)

/-- **INW94 Main Theorem 2** (`inw94_fools_bounded_comm_network`). The generator fools every
pipeline network of `2 ^ k` processors with `c`-bit links within `inwErr T.lam (2 ^ c) k`: such a
network is a width-`2 ^ c` read-once branching program. -/
theorem inw94_fools_bounded_comm_network {c k : ℕ} (N : ChainNetwork c Sym)
    (hN : N.procs.length = 2 ^ k) :
    |avg (fun z : Seed Sym Lab k => boolReal (N.eval (Word.toList (inwGen T k z))))
      - avg (fun v : List.Vector Sym (2 ^ k) => boolReal (N.eval v.toList))|
        ≤ inwErr T.lam (2 ^ c) k := by
  simp only [ChainNetwork.boolReal_eval]
  exact inw94_fools_layered_robp T k (N.procs.map procLayer) (by rw [List.length_map, hN]) _ _

/-- **INW cut lemma for networks** (`inw94_network_cut_fooled`). Consider a pipeline network whose
first `2 ^ k` processors read the left half of a `2 ^ (k + 1)`-block input. Feeding the halves
`inwGen k z` and `inwGen k (Γ_k(z, e))` along a random edge, instead of two independent
generator outputs, changes the acceptance probability by at most `lam_k * √(2 ^ (c + 1))`: the
`c`-bit cut message plus the one-bit output form a `(c + 1)`-bit two-party protocol. -/
theorem inw94_network_cut_fooled {c k : ℕ} (N : ChainNetwork c Sym)
    (ps₁ ps₂ : List (Msg c → Sym → Msg c)) (hN : N.procs = ps₁ ++ ps₂)
    (h₁ : ps₁.length = 2 ^ k) :
    |avg (fun z => avg (fun e => boolReal (N.eval
        (Word.toList (inwGen T k z) ++ Word.toList (inwGen T k ((T.graph k).nbr z e))))))
      - avg (fun z => avg (fun z' => boolReal (N.eval
        (Word.toList (inwGen T k z) ++ Word.toList (inwGen T k z')))))|
        ≤ T.lam k * √(2 ^ (c + 1)) := by
  set p : Protocol (Seed Sym Lab k) (Seed Sym Lab k) (c + 1) :=
    Protocol.oneWay c (fun m y => N.out (passMsgs ps₂ m (Word.toList (inwGen T k y))))
      (fun x => passMsgs ps₁ N.init (Word.toList (inwGen T k x)))
  have hp : ∀ x y, p.eval x y
      = N.eval (Word.toList (inwGen T k x) ++ Word.toList (inwGen T k y)) := by
    intro x y
    rw [Protocol.eval_oneWay, ChainNetwork.eval_cut N ps₁ ps₂ hN]
    rw [h₁, Word.toList_length]
  have h := inw_two_party_protocol (T.mixing k) (T.lam_nonneg k) p
  simp only [hp] at h
  exact h

end Network

section Simulation

/-- The number of level-`k` concrete seeds on which `P` accepts. -/
noncomputable def acceptingSeedCount (b : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) (k w : ℕ)
    (P : Prog w (Block b) k) (s : Fin w) (acc : Finset (Fin w)) : ℕ :=
  (Finset.univ.filter fun z : ConcreteSeed b ℓ k =>
    run P s (inwGen (concreteTower b hℓ) k z) ∈ acc).card

/-- The generator's acceptance probability is computed exactly by enumerating all seeds:
it is the number of accepting seeds divided by `2 ^ (b + 2 ℓ k)`. -/
theorem genAccept_eq_count (b : ℕ) {ℓ : ℕ} (hℓ : ℓ ≠ 0) (k w : ℕ) (P : Prog w (Block b) k)
    (s : Fin w) (acc : Finset (Fin w)) :
    genAccept (concreteTower b hℓ) k P s acc
      = (acceptingSeedCount b hℓ k w P s acc : ℝ) / 2 ^ (b + 2 * ℓ * k) := by
  unfold genAccept avg acceptingSeedCount
  rw [Finset.sum_boole, card_concreteSeed b hℓ k]
  push_cast
  rfl

/-- Register accounting for the exhaustive-enumeration simulation with error exponent `3`:
a seed counter (`m` bits), a counter of accepting seeds (`m + 1` bits), a working copy of the
current vertex while evaluating the generator (`m` bits), and the current program state (`c`
bits), where `m = inwSeedBits b k c 3`. This is a count of registers, not a theorem about a
space-bounded machine. -/
def inwEnumerationRegisterBits (b k c : ℕ) : ℕ := 3 * inwSeedBits b k c 3 + c + 1

/-- **INW94 Main Corollary** (`inw94_rl_deterministic_space_sim`). Fix blocks of `b` bits,
`2 ^ k` blocks, and width `w ≤ 2 ^ c`. Enumerating all `2 ^ m` seeds of the concrete generator,
with `m = inwSeedBits b k c 3`, computes the number `genAccept` exactly. This estimate is within
`1 / 6` of the true acceptance probability, so thresholding at `1 / 2` decides every program with
bounded error `1 / 3` correctly. -/
theorem inw94_rl_deterministic_space_sim (b k c w : ℕ) (hw : w ≤ 2 ^ c)
    (P : Prog w (Block b) k) (s : Fin w) (acc : Finset (Fin w)) :
    genAccept (concreteTower b (inwEll_ne_zero b k c 3)) k P s acc
        = (acceptingSeedCount b (inwEll_ne_zero b k c 3) k w P s acc : ℝ)
          / 2 ^ inwSeedBits b k c 3 ∧
      |genAccept (concreteTower b (inwEll_ne_zero b k c 3)) k P s acc - uniAccept P s acc|
        ≤ 1 / 6 ∧
      (2 / 3 ≤ uniAccept P s acc →
        1 / 2 < genAccept (concreteTower b (inwEll_ne_zero b k c 3)) k P s acc) ∧
      (uniAccept P s acc ≤ 1 / 3 →
        genAccept (concreteTower b (inwEll_ne_zero b k c 3)) k P s acc < 1 / 2) := by
  have h := (inw94_fools_robp_explicit b k c 3 w hw P s acc).1
  rw [abs_le] at h
  norm_num at h
  refine ⟨genAccept_eq_count b _ k w P s acc, ?_, fun hu => ?_, fun hu => ?_⟩
  · rw [abs_le]
    constructor <;> linarith [h.1, h.2]
  · linarith [h.1]
  · linarith [h.2]

/-- In the polynomial regime (`b, c ≤ C (k + 1)`), the enumeration registers number
`O(log² n)`: at most `(76 C + 346) (k + 1)²` bits. -/
theorem inwEnumerationRegisterBits_le_sq (C b k c : ℕ) (hb : b ≤ C * (k + 1))
    (hc : c ≤ C * (k + 1)) : inwEnumerationRegisterBits b k c ≤ (76 * C + 346) * (k + 1) ^ 2 := by
  have h3 : 3 ≤ (C + 3) * (k + 1) := by nlinarith
  have hs := inwSeedBits_le_sq (C + 3) b k c 3 (by nlinarith) (by nlinarith) h3
  unfold inwEnumerationRegisterBits
  nlinarith

end Simulation

end PNP.INW94ROBPAndNetworkFoolingTheorem
