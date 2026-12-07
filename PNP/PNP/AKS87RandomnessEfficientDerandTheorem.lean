/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKS87ExpanderWalkHittingCore
import PNP.AKS87ExpanderChernoffCore

/-!
# Randomness-efficient amplification and deterministic simulation by expander walks

This module derives the algorithmic consequences of the expander-walk hitting lemma of Ajtai,
Komlós, and Szemerédi, *Deterministic simulation in LOGSPACE* (STOC 1987, pp. 132–140,
`doi:10.1145/28395.28410`).

A randomized algorithm on a fixed input is a test `A : V → Bool` on its random string. When the
random strings are `m`-bit strings we take `V = 𝔽₂^m`, which is also the vertex set of the
explicit expander `cubeExpander m ℓ` from `AKS87ExpanderWalkHittingCore`. A walk of `n` steps
reuses one random string and `n` labels, so it costs `m + n · log₂ D` bits, where `D` is the
number of labels.

## Main results

* `aks87_rp_amp_general`: on any `lam`-spectral expander with `lam ≤ 1/4`, the
  "accept if some walk vertex is accepted" amplification of a one-sided test with rejection
  density at most `1/2` errs with probability at most `2 ^ (-(k + 1))` after `2 k` steps. It
  never accepts when the test never accepts. With a constant number `D` of labels this costs
  `m + 2 k log₂ D = m + O(k)` bits.
* `aks87_rp_randomness_efficient_amp`: the same on the explicit family, with exactly
  `m + 4 k (⌊log₂ m⌋ + 3)` random bits.
* `aks87_bpp_amp_general` and `aks87_bpp_randomness_efficient_amp`: majority vote over `2 k + 2`
  walk vertices reduces a two-sided error of `1/16` to `2 ^ (-(k + 1))`.
  `aks87_bpp_amp_from_third` starts from error `1/3` and uses the expander Chernoff bound: the
  error after `n` steps is at most `exp (-(n + 1) / 128)`, so `n + 1 = 128 k` gives `2 ^ (-k)`.
* `aks87_walk_fools_block_program`: a layered read-once program of width `w` that reads one
  vertex per layer accepts the reversed walk `vₙ, …, v₀` with probability within `n lam √w` of its
  acceptance probability on independent uniform vertices.
* `aks87_deterministic_logspace_sim`: enumerating all `|V| · Dⁿ` walks computes the acceptance
  frequency exactly. When `n lam √w ≤ 1/8` this frequency decides every bounded-error block
  program correctly, and when the uniform acceptance probability exceeds `n lam √w` some walk is
  accepted (a hitting set). `aks87_cube_logspace_sim` instantiates the explicit family: for width
  `w ≤ 4 ^ c` and spectral parameter `s = c + ⌊log₂ n⌋ + 4`, the seed has
  `m + 2 n (⌊log₂ m⌋ + 1 + s)` bits.

The block-program results concern layered read-once programs over `m`-bit blocks. The
compilation of space-bounded Turing machines into such programs is not formalized. Neither is
the full theorem of Ajtai, Komlós, and Szemerédi that hits logspace tests on
`(log n)² / log log n` random bits with an `O(log n)`-bit seed: a single walk with
`n lam √w ≤ 1/8` needs `Ω(log w)` label bits per step.
-/

namespace PNP.AKS87RandomnessEfficientDerandTheorem

open Finset PNP.AKS87ExpanderWalkHittingCore PNP.AKS87ExpanderChernoffCore

universe u v w

section Basics

variable {α : Type u} [Fintype α]

/-- The average of a `0/1` indicator is the fraction of points satisfying the predicate. -/
theorem avg_boole (p : α → Prop) [DecidablePred p] :
    avg (fun x => if p x then (1 : ℝ) else 0)
      = ((Finset.univ.filter p).card : ℝ) / (Fintype.card α : ℝ) := by
  unfold avg
  rw [Finset.sum_boole]

/-- `exp (-k) ≤ 2 ^ (-k)`. -/
theorem exp_neg_nat_le (k : ℕ) : Real.exp (-(k : ℝ)) ≤ (1 / 2) ^ k := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h2
  calc Real.exp (-(k : ℝ)) = Real.exp (-1) ^ k := by
        rw [← Real.exp_nat_mul]
        ring_nf
    _ ≤ (1 / 2) ^ k := pow_le_pow_left₀ (Real.exp_pos _).le he k

end Basics

section OneSided

variable {V : Type u} {L : Type v} [Fintype V] [Fintype L] [DecidableEq V]

/-- The random strings rejected by a test. -/
def rejectSet (A : V → Bool) : Finset V := Finset.univ.filter fun r => A r = false

/-- The OR-amplified algorithm: accept iff some vertex of the walk is accepted by `A`. -/
def ampOr (G : LabelledGraph V L) (n : ℕ) (A : V → Bool) (p : V × (Fin n → L)) : Bool :=
  decide (∃ i, A (walkPath G n p.1 p.2 i) = true)

/-- The probability that the OR-amplified algorithm rejects. -/
noncomputable def ampOrRejectProb (G : LabelledGraph V L) (n : ℕ) (A : V → Bool) : ℝ :=
  avg (fun p : V × (Fin n → L) => if ampOr G n A p = false then 1 else 0)

/-- The OR-amplified algorithm rejects exactly when the walk stays inside the rejection set. -/
theorem ampOrRejectProb_eq (G : LabelledGraph V L) (n : ℕ) (A : V → Bool) :
    ampOrRejectProb G n A = walkProb G n (fun _ => rejectSet A) := by
  unfold ampOrRejectProb walkProb
  congr 1
  funext p
  have h : ∀ i, ind (rejectSet A) (walkPath G n p.1 p.2 i)
      = if A (walkPath G n p.1 p.2 i) = false then 1 else 0 := by
    intro i
    simp [ind, rejectSet]
  simp_rw [h]
  rw [Finset.prod_boole]
  by_cases hall : ∀ i, A (walkPath G n p.1 p.2 i) = false
  · have : ampOr G n A p = false := by
      simp only [ampOr, decide_eq_false_iff_not, not_exists]
      intro i hi
      rw [hall i] at hi
      exact Bool.false_ne_true hi
    simp [this, hall]
  · have : ampOr G n A p = true := by
      simp only [ampOr, decide_eq_true_eq]
      push Not at hall
      obtain ⟨i, hi⟩ := hall
      exact ⟨i, by simpa using hi⟩
    simp only [this, Finset.mem_univ, true_implies]
    simp [hall]

omit [Fintype V] [Fintype L] [DecidableEq V] in
/-- One-sided error is preserved: if `A` never accepts, neither does its amplification. -/
theorem ampOr_false_of_never (G : LabelledGraph V L) (n : ℕ) {A : V → Bool}
    (hA : ∀ r, A r = false) (p : V × (Fin n → L)) : ampOr G n A p = false := by
  simp [ampOr, hA]

/-- **AKS87 one-sided amplification on any expander.** On a `lam`-spectral expander with
`lam ≤ 1/4`, if the test rejects at most half of all random strings, the OR over a `2 k`-step walk
rejects with probability at most `2 ^ (-(k + 1))`. -/
theorem aks87_rp_amp_general [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (hlam : lam ≤ 1 / 4) (A : V → Bool)
    (hA : density (rejectSet A) ≤ 1 / 2) (k : ℕ) :
    ampOrRejectProb G (2 * k) A ≤ (1 / 2) ^ (k + 1) := by
  have hl0 := hG.1
  rw [ampOrRejectProb_eq]
  refine (aks87_walk_hitting_varying hG (by linarith) (2 * k) _ (fun _ => hA)).trans ?_
  have hρ0 : 0 ≤ 1 / 2 + lam * (1 - 1 / 2) := by nlinarith
  have hρ : (1 / 2 + lam * (1 - 1 / 2)) ^ 2 ≤ 1 / 2 := by nlinarith
  calc 1 / 2 * (1 / 2 + lam * (1 - 1 / 2)) ^ (2 * k)
      = 1 / 2 * ((1 / 2 + lam * (1 - 1 / 2)) ^ 2) ^ k := by rw [pow_mul]
    _ ≤ 1 / 2 * (1 / 2) ^ k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hρ k) (by norm_num)
    _ = (1 / 2) ^ (k + 1) := by rw [pow_succ']

/-- The label bits used by the explicit one-sided amplifier: `⌊log₂ m⌋ + 3`. -/
theorem labelBits_two (m : ℕ) : labelBits m 2 = Nat.log 2 m + 3 := by
  unfold labelBits
  ring

/-- **AKS87 Main Theorem 1: randomness-efficient one-sided amplification.** For every one-sided
test `A` on `m` random bits that rejects at most half of all strings, the OR over a `2 k`-step walk
on `cubeExpander m (⌊log₂ m⌋ + 3)` rejects with probability at most `2 ^ (-(k + 1))`, never
accepts if `A` never accepts, and uses exactly `m + 4 k (⌊log₂ m⌋ + 3)` random bits. -/
theorem aks87_rp_randomness_efficient_amp (m k : ℕ) (A : Cube m → Bool)
    (hA : density (rejectSet A) ≤ 1 / 2) :
    ampOrRejectProb (cubeExpander m (labelBits m 2)) (2 * k) A ≤ (1 / 2) ^ (k + 1) ∧
      ((∀ r, A r = false) →
        ∀ p, ampOr (cubeExpander m (labelBits m 2)) (2 * k) A p = false) ∧
      Fintype.card (Cube m × (Fin (2 * k) → GF2 (labelBits m 2) × GF2 (labelBits m 2)))
        = 2 ^ (m + 4 * k * (Nat.log 2 m + 3)) := by
  obtain ⟨hG, -⟩ := cubeExpander_small_lambda m 2
  refine ⟨aks87_rp_amp_general hG (by norm_num) A hA k,
    fun h p => ampOr_false_of_never _ _ h p, ?_⟩
  rw [(aks87_cube_walk_hitting m 2 (2 * k) ∅).2, labelBits_two]
  ring_nf

end OneSided

section TwoSided

variable {V : Type u} {L : Type v} [Fintype V] [Fintype L] [DecidableEq V]

/-- The random strings on which a test gives the wrong answer `≠ ans`. -/
def errSet (A : V → Bool) (ans : Bool) : Finset V := Finset.univ.filter fun r => A r ≠ ans

/-- The number of walk vertices accepted by the test. -/
def acceptCount (G : LabelledGraph V L) (n : ℕ) (A : V → Bool) (p : V × (Fin n → L)) : ℕ :=
  (Finset.univ.filter fun i => A (walkPath G n p.1 p.2 i) = true).card

/-- The majority-amplified algorithm: accept iff more than half of the `n + 1` walk vertices are
accepted. -/
def ampMaj (G : LabelledGraph V L) (n : ℕ) (A : V → Bool) (p : V × (Fin n → L)) : Bool :=
  decide (n + 1 < 2 * acceptCount G n A p)

/-- The probability that the majority-amplified algorithm gives the wrong answer. -/
noncomputable def ampMajErrProb (G : LabelledGraph V L) (n : ℕ) (A : V → Bool) (ans : Bool) : ℝ :=
  avg (fun p : V × (Fin n → L) => if ampMaj G n A p ≠ ans then 1 else 0)

omit [Fintype L] in
/-- If majority vote errs, at least half of the walk vertices are wrong. -/
theorem maj_err_count (G : LabelledGraph V L) (n : ℕ) (A : V → Bool) (ans : Bool)
    (p : V × (Fin n → L)) (h : ampMaj G n A p ≠ ans) :
    n + 1 ≤ 2 * (Finset.univ.filter fun i => walkPath G n p.1 p.2 i ∈ errSet A ans).card := by
  have hmem : ∀ i, (walkPath G n p.1 p.2 i ∈ errSet A ans) ↔ A (walkPath G n p.1 p.2 i) ≠ ans := by
    intro i
    simp [errSet]
  simp_rw [hmem]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin (n + 1)))) (fun i => A (walkPath G n p.1 p.2 i) = true)
  rw [Finset.card_univ, Fintype.card_fin] at hsplit
  unfold ampMaj acceptCount at h
  cases ans with
  | true =>
      have h' : ¬ (n + 1 < 2 * (Finset.univ.filter fun i =>
          A (walkPath G n p.1 p.2 i) = true).card) := by simpa using h
      have : (Finset.univ.filter fun i => A (walkPath G n p.1 p.2 i) ≠ true)
          = Finset.univ.filter fun i => ¬ A (walkPath G n p.1 p.2 i) = true := rfl
      rw [this]
      omega
  | false =>
      have h' : n + 1 < 2 * (Finset.univ.filter fun i =>
          A (walkPath G n p.1 p.2 i) = true).card := by simpa using h
      have : (Finset.univ.filter fun i => A (walkPath G n p.1 p.2 i) ≠ false)
          = Finset.univ.filter fun i => A (walkPath G n p.1 p.2 i) = true := by
        refine Finset.filter_congr fun i _ => ?_
        simp
      rw [this]
      omega

/-- The majority error is bounded by a threshold probability on the error set. -/
theorem ampMajErrProb_le_threshold (G : LabelledGraph V L) (n : ℕ) (A : V → Bool) (ans : Bool)
    {θ : ℝ} (hθ : θ ≤ (n + 1) / 2) :
    ampMajErrProb G n A ans ≤ thresholdProb G n (fun _ => errSet A ans) θ := by
  unfold ampMajErrProb thresholdProb
  refine avg_mono fun p => ?_
  by_cases h : ampMaj G n A p ≠ ans
  · have hc := maj_err_count G n A ans p h
    have hle : θ ≤ hitSum (fun _ => errSet A ans) (walkPath G n p.1 p.2) := by
      rw [hitSum_eq_card]
      have : ((n + 1 : ℕ) : ℝ) ≤ 2 * ((Finset.univ.filter fun i =>
          walkPath G n p.1 p.2 i ∈ errSet A ans).card : ℝ) := by exact_mod_cast hc
      push_cast at this
      linarith
    split_ifs
    norm_num
  · split_ifs <;> norm_num

/-- **AKS87 two-sided amplification on any expander.** On a `lam`-spectral expander with
`lam ≤ 1/16`, if the test errs on at most a `1/16` fraction of random strings, majority vote over
`2 k + 2` walk vertices errs with probability at most `2 ^ (-(k + 1))`. -/
theorem aks87_bpp_amp_general [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (hlam : lam ≤ 1 / 16) (A : V → Bool) (ans : Bool)
    (hA : density (errSet A ans) ≤ 1 / 16) (k : ℕ) :
    ampMajErrProb G (2 * k + 1) A ans ≤ (1 / 2) ^ (k + 1) := by
  refine (ampMajErrProb_le_threshold G (2 * k + 1) A ans (θ := ((k + 1 : ℕ) : ℝ)) ?_).trans ?_
  · push_cast
    linarith
  · exact aks87_majority_error_sixteenth hG hlam (2 * k + 1) _ (fun _ => hA) le_rfl (k + 1)
      (by omega)

/-- **AKS87 Main Theorem 2: randomness-efficient two-sided amplification.** For every test `A` on
`m` random bits that errs on at most a `1/16` fraction of strings, majority vote over the
`2 k + 2` vertices of a walk on `cubeExpander m (⌊log₂ m⌋ + 5)` errs with probability at most
`2 ^ (-(k + 1))`, using exactly `m + 2 (2 k + 1) (⌊log₂ m⌋ + 5)` random bits. -/
theorem aks87_bpp_randomness_efficient_amp (m k : ℕ) (A : Cube m → Bool) (ans : Bool)
    (hA : density (errSet A ans) ≤ 1 / 16) :
    ampMajErrProb (cubeExpander m (labelBits m 4)) (2 * k + 1) A ans ≤ (1 / 2) ^ (k + 1) ∧
      Fintype.card (Cube m × (Fin (2 * k + 1) → GF2 (labelBits m 4) × GF2 (labelBits m 4)))
        = 2 ^ (m + 2 * (2 * k + 1) * (Nat.log 2 m + 5)) := by
  obtain ⟨hG, -⟩ := cubeExpander_small_lambda m 4
  refine ⟨aks87_bpp_amp_general hG (by norm_num) A ans hA k, ?_⟩
  rw [(aks87_cube_walk_hitting m 4 (2 * k + 1) ∅).2]
  unfold labelBits
  ring_nf

/-- **Two-sided amplification from error `1/3`.** On a `lam`-spectral expander with
`lam ≤ 1/32`, if the test errs on at most a `1/3` fraction of random strings, majority vote over
`n + 1` walk vertices errs with probability at most `exp (-(n + 1) / 128)`. -/
theorem aks87_bpp_amp_from_third [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (hlam : lam ≤ 1 / 32) (A : V → Bool) (ans : Bool)
    (hA : density (errSet A ans) ≤ 1 / 3) (n : ℕ) :
    ampMajErrProb G n A ans ≤ Real.exp (-((n + 1 : ℝ) / 128)) := by
  have hl0 := hG.1
  have hn : (0 : ℝ) ≤ n + 1 := by positivity
  refine (ampMajErrProb_le_threshold G n A ans (θ := (1 / 3 + lam + 1 / 8) * (n + 1))
    (by nlinarith)).trans ?_
  refine (aks87_expander_chernoff hG (by linarith) n _ (fun _ => hA) (ε := 1 / 8) (by norm_num)
    (by norm_num)).trans ?_
  apply Real.exp_le_exp.mpr
  nlinarith

/-- The two-sided amplifier from error `1/3` on the explicit family: with `n + 1 = 128 k` walk
vertices on `cubeExpander m (⌊log₂ m⌋ + 6)` the error is at most `2 ^ (-k)`. -/
theorem aks87_bpp_cube_from_third (m k : ℕ) (A : Cube m → Bool) (ans : Bool)
    (hA : density (errSet A ans) ≤ 1 / 3) :
    ampMajErrProb (cubeExpander m (labelBits m 5)) (128 * k - 1) A ans ≤ (1 / 2) ^ k := by
  obtain ⟨hG, -⟩ := cubeExpander_small_lambda m 5
  refine (aks87_bpp_amp_from_third hG (by norm_num) A ans hA (128 * k - 1)).trans ?_
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp only [pow_zero]
    rw [Real.exp_le_one_iff]
    have : (0 : ℝ) ≤ ((128 * 0 - 1 : ℕ) : ℝ) + 1 := by positivity
    linarith
  · have hcast : ((128 * k - 1 : ℕ) : ℝ) + 1 = 128 * k := by
      have : 1 ≤ 128 * k := by omega
      rw [Nat.cast_sub this]
      push_cast
      ring
    rw [hcast]
    have : -((128 * (k : ℝ)) / 128) = -(k : ℝ) := by ring
    rw [this]
    exact exp_neg_nat_le k

end TwoSided

section BlockPrograms

variable {V : Type u} {L : Type v} [Fintype V] [Fintype L] [DecidableEq V]
variable {S : Type w} [Fintype S] [DecidableEq S]

/-- A layered read-once program over blocks in `V`: layer `j` reads the `j`-th block and moves
from its current state by `trans j`. A program of width `w` has `|S| = w` states. -/
structure BlockProgram (S : Type w) (V : Type u) where
  -- The start state.
  start : S
  -- The transition of layer `j`.
  trans : ℕ → S → V → S
  -- The accepting states.
  accept : S → Bool

/-- The state after reading `j` blocks. -/
def BlockProgram.run (P : BlockProgram S V) : (j : ℕ) → (Fin j → V) → S
  | 0, _ => P.start
  | j + 1, x => P.trans j (P.run j (Fin.init x)) (x (Fin.last j))

/-- The acceptance probability of a block program on `n + 1` independent uniform blocks. -/
noncomputable def unifAccept (P : BlockProgram S V) (n : ℕ) : ℝ :=
  avg (fun x : Fin (n + 1) → V => if P.accept (P.run (n + 1) x) then 1 else 0)

/-- The expander-walk generator: the seed `(v, es)` produces the blocks `vₙ, …, v₁, v₀` of the walk
`walkPath G n v es`, read in reverse order. -/
def walkGen (G : LabelledGraph V L) (n : ℕ) (p : V × (Fin n → L)) : Fin (n + 1) → V :=
  fun i => walkPath G n p.1 p.2 (Fin.rev i)

/-- The acceptance probability of a block program on the output of the walk generator. -/
noncomputable def genAccept (G : LabelledGraph V L) (P : BlockProgram S V) (n : ℕ) : ℝ :=
  avg (fun p : V × (Fin n → L) => if P.accept (P.run (n + 1) (walkGen G n p)) then 1 else 0)

omit [Fintype V] [Fintype L] [DecidableEq V] in
/-- One step of the walk from `v` along `e` followed by a walk from `nbr v e`. -/
theorem walkPath_cons_succ (G : LabelledGraph V L) (n : ℕ) (v : V) (e : L) (es : Fin n → L)
    (i : Fin (n + 1)) :
    walkPath G (n + 1) v (Fin.cons e es) i.succ = walkPath G n (G.nbr v e) es i := by
  simp only [walkPath, Fin.cons_succ, Fin.cons_zero, Fin.tail_cons]

/-- The state reached by reading the `j` blocks that precede `v` in the reversed walk from `v`. -/
def stateBefore (G : LabelledGraph V L) (P : BlockProgram S V) (j : ℕ) (v : V)
    (es : Fin j → L) : S :=
  P.run j (fun i => walkPath G j v es (Fin.rev (Fin.castSucc i)))

omit [Fintype V] [Fintype L] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The recursion for `stateBefore`: the first label moves to the previous block. -/
theorem stateBefore_succ (G : LabelledGraph V L) (P : BlockProgram S V) (j : ℕ) (v : V) (e : L)
    (es : Fin j → L) :
    stateBefore G P (j + 1) v (Fin.cons e es)
      = P.trans j (stateBefore G P j (G.nbr v e) es) (G.nbr v e) := by
  unfold stateBefore
  show P.trans j (P.run j (fun i => walkPath G (j + 1) v (Fin.cons e es)
      (Fin.rev (Fin.castSucc (Fin.castSucc i)))))
      (walkPath G (j + 1) v (Fin.cons e es) (Fin.rev (Fin.castSucc (Fin.last j)))) = _
  have ha : ∀ i : Fin j, walkPath G (j + 1) v (Fin.cons e es)
      (Fin.rev (Fin.castSucc (Fin.castSucc i)))
      = walkPath G j (G.nbr v e) es (Fin.rev (Fin.castSucc i)) := by
    intro i
    rw [Fin.rev_castSucc (Fin.castSucc i), walkPath_cons_succ]
  have hb : walkPath G (j + 1) v (Fin.cons e es) (Fin.rev (Fin.castSucc (Fin.last j)))
      = G.nbr v e := by
    rw [Fin.rev_castSucc, Fin.rev_last, walkPath_cons_succ, walkPath_zero]
  simp only [ha, hb]

omit [Fintype V] [Fintype L] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The generator's run is one more transition after `stateBefore`. -/
theorem run_walkGen (G : LabelledGraph V L) (P : BlockProgram S V) (n : ℕ)
    (p : V × (Fin n → L)) :
    P.run (n + 1) (walkGen G n p) = P.trans n (stateBefore G P n p.1 p.2) p.1 := by
  show P.trans n (P.run n (Fin.init (walkGen G n p))) (walkGen G n p (Fin.last n)) = _
  rw [show walkGen G n p (Fin.last n) = p.1 by simp [walkGen, walkPath_zero]]
  rfl

/-- The `0/1` transition indicator `1[trans j s u = s']`. -/
def transInd (P : BlockProgram S V) (j : ℕ) (s s' : S) (u : V) : ℝ :=
  if P.trans j s u = s' then 1 else 0

omit [Fintype V] [DecidableEq V] in
/-- The transition indicators from a fixed state sum to `1`. -/
theorem sum_transInd (P : BlockProgram S V) (j : ℕ) (s : S) (u : V) :
    ∑ s', transInd P j s s' u = 1 := by
  unfold transInd
  rw [Finset.sum_ite_eq]
  simp

/-- Summing a function against the indicator of a single state evaluates it there. -/
theorem sum_ind_state_mul (x : S) (g : S → ℝ) :
    ∑ s, (if x = s then (1 : ℝ) else 0) * g s = g x := by
  simp [ite_mul]

/-- The forward mass `mass j s v`: the probability that the program is in state `s` after the
`j` blocks preceding `v` in the reversed walk from `v`. It is defined by the recursion
`mass (j + 1) s' = W (∑ₛ mass j s · 1[trans j s · = s'])`. -/
noncomputable def mass (G : LabelledGraph V L) (P : BlockProgram S V) : ℕ → S → V → ℝ
  | 0, s, _ => if s = P.start then 1 else 0
  | j + 1, s', v => walk G (fun u => ∑ s, mass G P j s u * transInd P j s s' u) v

/-- The mass after reading one more block, before the walk step. -/
noncomputable def preMass (G : LabelledGraph V L) (P : BlockProgram S V) (j : ℕ) (s' : S)
    (u : V) : ℝ :=
  ∑ s, mass G P j s u * transInd P j s s' u

omit [Fintype V] [DecidableEq V] in
/-- The forward mass is the probability over the walk labels. -/
theorem mass_eq (G : LabelledGraph V L) (P : BlockProgram S V) :
    ∀ (j : ℕ) (s : S) (v : V),
      mass G P j s v = avg (fun es : Fin j → L => if stateBefore G P j v es = s then 1 else 0)
  | 0, s, v => by
      show (if s = P.start then (1 : ℝ) else 0)
        = avg (fun _ : Fin 0 → L => if P.start = s then (1 : ℝ) else 0)
      rw [avg_const]
      rcases eq_or_ne s P.start with h | h
      · simp [h]
      · simp [h, Ne.symm h]
  | j + 1, s', v => by
      simp only [mass, walk]
      rw [← avg_equiv (Fin.consEquiv fun _ => L), avg_prod]
      congr 1
      funext e
      have hsum : ∀ es : Fin j → L,
          (if stateBefore G P (j + 1) v (Fin.consEquiv (fun _ => L) (e, es)) = s' then (1 : ℝ)
            else 0)
            = ∑ s, (if stateBefore G P j (G.nbr v e) es = s then (1 : ℝ) else 0)
                * transInd P j s s' (G.nbr v e) := by
        intro es
        rw [sum_ind_state_mul]
        show _ = transInd P j _ s' _
        unfold transInd
        rw [show (Fin.consEquiv (fun _ => L) (e, es)) = Fin.cons e es from rfl, stateBefore_succ]
      simp_rw [hsum]
      rw [avg_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [avg_mul_const, mass_eq G P j s (G.nbr v e)]

omit [DecidableEq V] in
/-- The generator acceptance probability in terms of the forward mass. -/
theorem genAccept_eq (G : LabelledGraph V L) (P : BlockProgram S V) (n : ℕ) :
    genAccept G P n
      = ∑ s, avg (fun v => mass G P n s v * (if P.accept (P.trans n s v) then 1 else 0)) := by
  unfold genAccept
  rw [avg_prod, ← avg_sum]
  congr 1
  funext v
  have h : ∀ es : Fin n → L,
      (if P.accept (P.run (n + 1) (walkGen G n (v, es))) then (1 : ℝ) else 0)
        = ∑ s, (if stateBefore G P n v es = s then (1 : ℝ) else 0)
            * (if P.accept (P.trans n s v) then 1 else 0) := by
    intro es
    rw [sum_ind_state_mul, run_walkGen]
  simp_rw [h]
  rw [avg_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [avg_mul_const, mass_eq]

/-- The state distribution of a block program on independent uniform blocks. -/
noncomputable def dist (P : BlockProgram S V) : ℕ → S → ℝ
  | 0, s => if s = P.start then 1 else 0
  | j + 1, s' => ∑ s, dist P j s * avg (transInd P j s s')

omit [DecidableEq V] in
/-- The state distribution is the probability over uniform blocks. -/
theorem dist_eq (P : BlockProgram S V) :
    ∀ (j : ℕ) (s : S), dist P j s = avg (fun x : Fin j → V => if P.run j x = s then 1 else 0)
  | 0, s => by
      show (if s = P.start then (1 : ℝ) else 0)
        = avg (fun _ : Fin 0 → V => if P.start = s then (1 : ℝ) else 0)
      rw [avg_const]
      rcases eq_or_ne s P.start with h | h
      · simp [h]
      · simp [h, Ne.symm h]
  | j + 1, s' => by
      simp only [dist]
      rw [← avg_equiv (Fin.snocEquiv fun _ => V), avg_prod]
      have h : ∀ (a : V) (x : Fin j → V),
          (if P.run (j + 1) (Fin.snocEquiv (fun _ => V) (a, x)) = s' then (1 : ℝ) else 0)
            = ∑ s, (if P.run j x = s then (1 : ℝ) else 0) * transInd P j s s' a := by
        intro a x
        rw [sum_ind_state_mul]
        show _ = transInd P j _ s' _
        unfold transInd
        simp only [Fin.snocEquiv, Equiv.coe_fn_mk, BlockProgram.run, Fin.init_snoc, Fin.snoc_last]
      simp_rw [h]
      have h2 : ∀ a : V, avg (fun x : Fin j → V =>
          ∑ s, (if P.run j x = s then (1 : ℝ) else 0) * transInd P j s s' a)
            = ∑ s, dist P j s * transInd P j s s' a := by
        intro a
        rw [avg_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [avg_mul_const, dist_eq P j s]
      simp_rw [h2]
      rw [avg_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [avg_const_mul]

omit [DecidableEq V] in
/-- The uniform acceptance probability in terms of the state distribution. -/
theorem unifAccept_eq (P : BlockProgram S V) (n : ℕ) :
    unifAccept P n = ∑ s, dist P n s * avg (fun v => if P.accept (P.trans n s v) then 1 else 0) := by
  unfold unifAccept
  rw [← avg_equiv (Fin.snocEquiv fun _ => V), avg_prod]
  have h : ∀ (a : V) (x : Fin n → V),
      (if P.accept (P.run (n + 1) (Fin.snocEquiv (fun _ => V) (a, x))) then (1 : ℝ) else 0)
        = ∑ s, (if P.run n x = s then (1 : ℝ) else 0)
            * (if P.accept (P.trans n s a) then 1 else 0) := by
    intro a x
    rw [sum_ind_state_mul]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, BlockProgram.run, Fin.init_snoc, Fin.snoc_last]
  simp_rw [h]
  have h2 : ∀ a : V, avg (fun x : Fin n → V =>
      ∑ s, (if P.run n x = s then (1 : ℝ) else 0) * (if P.accept (P.trans n s a) then 1 else 0))
        = ∑ s, dist P n s * (if P.accept (P.trans n s a) then 1 else 0) := by
    intro a
    rw [avg_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [avg_mul_const, dist_eq P n s]
  simp_rw [h2]
  rw [avg_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [avg_const_mul]

omit [Fintype V] [DecidableEq V] in
/-- The forward mass is nonnegative. -/
theorem mass_nonneg (G : LabelledGraph V L) (P : BlockProgram S V) :
    ∀ (j : ℕ) (s : S) (v : V), 0 ≤ mass G P j s v
  | 0, s, v => by
      simp only [mass]
      split_ifs <;> norm_num
  | j + 1, s', v => by
      simp only [mass, walk]
      refine avg_nonneg fun e => Finset.sum_nonneg fun s _ => ?_
      refine mul_nonneg (mass_nonneg G P j s _) ?_
      unfold transInd
      split_ifs <;> norm_num

omit [Fintype V] [DecidableEq V] in
/-- At every vertex the forward mass is a probability distribution over states. -/
theorem sum_mass [Nonempty L] (G : LabelledGraph V L) (P : BlockProgram S V) :
    ∀ (j : ℕ) (v : V), ∑ s, mass G P j s v = 1
  | 0, v => by
      simp [mass]
  | j + 1, v => by
      simp only [mass, walk]
      rw [← avg_sum]
      have h : ∀ e : L, ∑ s', ∑ s, mass G P j s (G.nbr v e) * transInd P j s s' (G.nbr v e) = 1 := by
        intro e
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, sum_transInd, mul_one]
        exact sum_mass G P j _
      simp_rw [h]
      exact avg_const 1

omit [Fintype V] [DecidableEq V] in
/-- The pre-walk mass is nonnegative. -/
theorem preMass_nonneg (G : LabelledGraph V L) (P : BlockProgram S V) (j : ℕ) (s' : S) (u : V) :
    0 ≤ preMass G P j s' u :=
  Finset.sum_nonneg fun s _ => mul_nonneg (mass_nonneg G P j s u)
    (by unfold transInd; split_ifs <;> norm_num)

omit [Fintype V] [DecidableEq V] in
/-- The pre-walk masses at a vertex sum to `1`. -/
theorem sum_preMass [Nonempty L] (G : LabelledGraph V L) (P : BlockProgram S V) (j : ℕ) (u : V) :
    ∑ s', preMass G P j s' u = 1 := by
  unfold preMass
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_transInd, mul_one]
  exact sum_mass G P j u

/-- The deviation of the mass of state `s` from its mean. -/
noncomputable def massDev (G : LabelledGraph V L) (P : BlockProgram S V) (j : ℕ) (s : S)
    (v : V) : ℝ :=
  mass G P j s v - avg (mass G P j s)

/-- The total `L₂` deviation `E j = ∑ₛ ‖mass j s - 𝔼 mass j s‖₂`. -/
noncomputable def devSum (G : LabelledGraph V L) (P : BlockProgram S V) (j : ℕ) : ℝ :=
  ∑ s, nrm (massDev G P j s)

/-- The total-variation distance `D j = ∑ₛ |𝔼 mass j s - dist j s|` between the state
distributions under the walk and under uniform blocks. -/
noncomputable def tvDist (G : LabelledGraph V L) (P : BlockProgram S V) (j : ℕ) : ℝ :=
  ∑ s, |avg (mass G P j s) - dist P j s|

omit [Fintype L] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The average absolute value is at most the norm: `𝔼 |f| ≤ ‖f‖₂`. -/
theorem avg_abs_le_nrm [Nonempty V] (f : V → ℝ) : avg (fun x => |f x|) ≤ nrm f := by
  have h := abs_avg_le_nrm (fun x => |f x|)
  have hn : nrm (fun x => |f x|) = nrm f := by
    unfold nrm
    simp_rw [sq_abs]
  rw [hn] at h
  exact (le_abs_self _).trans h

omit [Fintype L] [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The basic comparison: for `I ≥ 0`,
`|𝔼 (f I) - d 𝔼 I| ≤ 𝔼 (|f - 𝔼 f| I) + |𝔼 f - d| 𝔼 I`. -/
theorem abs_avg_mul_sub_le [Nonempty V] (f I : V → ℝ) (d : ℝ) (hI : ∀ u, 0 ≤ I u) :
    |avg (fun u => f u * I u) - d * avg I|
      ≤ avg (fun u => |f u - avg f| * I u) + |avg f - d| * avg I := by
  have hsplit : avg (fun u => f u * I u) - d * avg I
      = avg (fun u => (f u - avg f) * I u) + (avg f - d) * avg I := by
    have e : (fun u => f u * I u) = fun u => (f u - avg f) * I u + avg f * I u := by
      funext u
      ring
    rw [e, avg_add, avg_const_mul]
    ring
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (abs_avg_le _).trans (le_of_eq ?_)
    congr 1
    funext u
    rw [abs_mul, abs_of_nonneg (hI u)]
  · rw [abs_mul, abs_of_nonneg (avg_nonneg hI)]

omit [DecidableEq V] in
/-- The mean of the next mass is the mean of the pre-walk mass (in-regularity). -/
theorem avg_mass_succ [Nonempty L] {G : LabelledGraph V L} {lam : ℝ} (hG : IsSpectral G lam)
    (P : BlockProgram S V) (j : ℕ) (s' : S) :
    avg (mass G P (j + 1) s') = avg (preMass G P j s') := hG.2.1 _

omit [DecidableEq V] in
/-- **Total-variation recursion.** `D (j + 1) ≤ D j + E j`. -/
theorem tvDist_succ_le [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (P : BlockProgram S V) (j : ℕ) :
    tvDist G P (j + 1) ≤ tvDist G P j + devSum G P j := by
  have hI : ∀ s s' u, 0 ≤ transInd P j s s' u := fun s s' u => by
    unfold transInd
    split_ifs <;> norm_num
  have hterm : ∀ s', |avg (mass G P (j + 1) s') - dist P (j + 1) s'|
      ≤ ∑ s, (avg (fun u => |mass G P j s u - avg (mass G P j s)| * transInd P j s s' u)
          + |avg (mass G P j s) - dist P j s| * avg (transInd P j s s')) := by
    intro s'
    have hpre : preMass G P j s' = fun u => ∑ s, mass G P j s u * transInd P j s s' u := rfl
    rw [avg_mass_succ hG, hpre, avg_sum]
    simp only [dist]
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
    exact abs_avg_mul_sub_le _ _ _ (hI s s')
  unfold tvDist devSum
  calc ∑ s', |avg (mass G P (j + 1) s') - dist P (j + 1) s'|
      ≤ ∑ s', ∑ s, (avg (fun u => |mass G P j s u - avg (mass G P j s)| * transInd P j s s' u)
          + |avg (mass G P j s) - dist P j s| * avg (transInd P j s s')) :=
        Finset.sum_le_sum fun s' _ => hterm s'
    _ = ∑ s, (avg (fun u => |mass G P j s u - avg (mass G P j s)|)
          + |avg (mass G P j s) - dist P j s|) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.sum_add_distrib, ← avg_sum, ← Finset.mul_sum, ← avg_sum]
        simp_rw [← Finset.mul_sum, sum_transInd, mul_one]
        rw [avg_const, mul_one]
    _ ≤ ∑ s, (nrm (massDev G P j s) + |avg (mass G P j s) - dist P j s|) := by
        refine Finset.sum_le_sum fun s _ => ?_
        gcongr
        exact avg_abs_le_nrm _
    _ = ∑ s, |avg (mass G P j s) - dist P j s| + ∑ s, nrm (massDev G P j s) := by
        rw [Finset.sum_add_distrib, add_comm]

omit [DecidableEq V] in
/-- **Deviation bound.** After a walk step the total deviation is at most `lam √w`:
`E (j + 1) ≤ lam √|S|`. -/
theorem devSum_succ_le [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (P : BlockProgram S V) (j : ℕ) :
    devSum G P (j + 1) ≤ lam * √(Fintype.card S) := by
  have hT := walk_spectralOp hG
  -- Each deviation is the walk applied to a mean-zero function.
  have hdev : ∀ s', nrm (massDev G P (j + 1) s') ≤ lam * nrm (preMass G P j s') := by
    intro s'
    set h := preMass G P j s' with hh
    set c := avg h with hc
    have hmass : mass G P (j + 1) s' = walk G h := by
      funext v
      rfl
    have hshift : massDev G P (j + 1) s' = walk G (fun x => h x - c) := by
      funext v
      have := congrFun (hT.add_const (fun x => h x - c) c) v
      simp only [sub_add_cancel] at this
      unfold massDev
      rw [avg_mass_succ hG, ← hh, ← hc, hmass, this]
      ring
    have hz : avg (fun x => h x - c) = 0 := by
      rw [avg_sub, avg_const, hc]
      ring
    rw [hshift]
    refine (hT.nrm_le_of_avg_zero hz).trans ?_
    exact mul_le_mul_of_nonneg_left (nrm_le_of_sq_le (avg_sq_sub_avg_le h)) hT.nonneg
  -- Cauchy–Schwarz over states and `h² ≤ h`.
  have hsq : ∑ s', nrm (preMass G P j s') ^ 2 ≤ 1 := by
    simp_rw [nrm_sq]
    rw [← avg_sum]
    calc avg (fun u => ∑ s', preMass G P j s' u ^ 2)
        ≤ avg (fun u => ∑ s', preMass G P j s' u) := by
          refine avg_mono fun u => Finset.sum_le_sum fun s' _ => ?_
          have h0 := preMass_nonneg G P j s' u
          have h1 : preMass G P j s' u ≤ 1 := by
            rw [← sum_preMass G P j u]
            exact Finset.single_le_sum (fun t _ => preMass_nonneg G P j t u) (Finset.mem_univ _)
          nlinarith
      _ = 1 := by
          simp_rw [sum_preMass]
          exact avg_const 1
  have hcs : (∑ s', nrm (preMass G P j s')) ^ 2 ≤ Fintype.card S := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset S) (fun _ => (1 : ℝ))
      (fun s' => nrm (preMass G P j s'))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one] at this
    nlinarith
  have hroot : ∑ s', nrm (preMass G P j s') ≤ √(Fintype.card S) :=
    (le_abs_self _).trans (Real.abs_le_sqrt hcs)
  unfold devSum
  calc ∑ s', nrm (massDev G P (j + 1) s') ≤ ∑ s', lam * nrm (preMass G P j s') :=
        Finset.sum_le_sum fun s' _ => hdev s'
    _ = lam * ∑ s', nrm (preMass G P j s') := by rw [Finset.mul_sum]
    _ ≤ lam * √(Fintype.card S) := mul_le_mul_of_nonneg_left hroot hT.nonneg

omit [DecidableEq V] in
/-- **Accumulated error.** `D j + E j ≤ j lam √w`. -/
theorem tvDist_add_devSum_le [Nonempty V] [Nonempty L] {G : LabelledGraph V L} {lam : ℝ}
    (hG : IsSpectral G lam) (P : BlockProgram S V) :
    ∀ j : ℕ, tvDist G P j + devSum G P j ≤ j * (lam * √(Fintype.card S))
  | 0 => by
      have hD : tvDist G P 0 = 0 := by
        unfold tvDist
        refine Finset.sum_eq_zero fun s _ => ?_
        have : avg (mass G P 0 s) = dist P 0 s := by
          simp only [mass, dist]
          exact avg_const _
        rw [this, sub_self, abs_zero]
      have hE : devSum G P 0 = 0 := by
        unfold devSum
        refine Finset.sum_eq_zero fun s _ => ?_
        have : massDev G P 0 s = fun _ => 0 := by
          funext v
          unfold massDev
          simp only [mass]
          rw [avg_const, sub_self]
        rw [this]
        simp [nrm, avg_const]
      rw [hD, hE]
      simp
  | j + 1 => by
      have ih := tvDist_add_devSum_le hG P j
      have h1 := tvDist_succ_le hG P j
      have h2 := devSum_succ_le hG P j
      push_cast
      linarith

omit [DecidableEq V] in
/-- **AKS87 expander walks fool block programs.** On a `lam`-spectral expander, every layered
read-once program of width `w = |S|` reading `n + 1` blocks accepts the reversed walk with
probability within `n lam √w` of its acceptance probability on independent uniform blocks. -/
theorem aks87_walk_fools_block_program [Nonempty V] [Nonempty L] {G : LabelledGraph V L}
    {lam : ℝ} (hG : IsSpectral G lam) (P : BlockProgram S V) (n : ℕ) :
    |genAccept G P n - unifAccept P n| ≤ n * lam * √(Fintype.card S) := by
  rw [genAccept_eq, unifAccept_eq, ← Finset.sum_sub_distrib]
  have hacc : ∀ s v, 0 ≤ (if P.accept (P.trans n s v) then (1 : ℝ) else 0) := fun s v => by
    split_ifs <;> norm_num
  have hacc1 : ∀ s, avg (fun v => if P.accept (P.trans n s v) then (1 : ℝ) else 0) ≤ 1 := by
    intro s
    calc avg (fun v => if P.accept (P.trans n s v) then (1 : ℝ) else 0)
        ≤ avg (fun _ : V => (1 : ℝ)) := avg_mono fun v => by split_ifs <;> norm_num
      _ = 1 := avg_const 1
  calc |∑ s, (avg (fun v => mass G P n s v * (if P.accept (P.trans n s v) then 1 else 0))
          - dist P n s * avg (fun v => if P.accept (P.trans n s v) then 1 else 0))|
      ≤ ∑ s, |avg (fun v => mass G P n s v * (if P.accept (P.trans n s v) then 1 else 0))
          - dist P n s * avg (fun v => if P.accept (P.trans n s v) then 1 else 0)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ s, (nrm (massDev G P n s) + |avg (mass G P n s) - dist P n s|) := by
        refine Finset.sum_le_sum fun s _ => ?_
        refine (abs_avg_mul_sub_le _ _ _ (hacc s)).trans (add_le_add ?_ ?_)
        · refine le_trans (avg_mono fun v => ?_) (avg_abs_le_nrm (massDev G P n s))
          have := hacc s v
          have h1 : (if P.accept (P.trans n s v) then (1 : ℝ) else 0) ≤ 1 := by
            split_ifs <;> norm_num
          unfold massDev
          nlinarith [abs_nonneg (mass G P n s v - avg (mass G P n s))]
        · have := abs_nonneg (avg (mass G P n s) - dist P n s)
          nlinarith [hacc1 s]
    _ = tvDist G P n + devSum G P n := by
        unfold tvDist devSum
        rw [Finset.sum_add_distrib, add_comm]
    _ ≤ n * (lam * √(Fintype.card S)) := tvDist_add_devSum_le hG P n
    _ = n * lam * √(Fintype.card S) := by ring

omit [DecidableEq V] [Fintype S] [DecidableEq S] in
/-- The generator acceptance probability is the exact frequency of accepting seeds among all
`|V| · |L| ^ n` seeds; a deterministic procedure computes it by enumeration. -/
theorem genAccept_eq_count (G : LabelledGraph V L) (P : BlockProgram S V) (n : ℕ) :
    genAccept G P n
      = ((Finset.univ.filter fun p : V × (Fin n → L) =>
            P.accept (P.run (n + 1) (walkGen G n p)) = true).card : ℝ)
          / ((Fintype.card V * Fintype.card L ^ n : ℕ) : ℝ) := by
  unfold genAccept
  rw [avg_boole, card_walk_space]

/-- The deterministic simulation: enumerate all seeds and accept iff at least half of them lead
the program to accept. -/
noncomputable def detSim (G : LabelledGraph V L) (P : BlockProgram S V) (n : ℕ) : Bool :=
  decide (1 / 2 ≤ genAccept G P n)

omit [DecidableEq V] in
/-- **AKS87 Main Theorem 3: deterministic simulation by walk enumeration.** On a
`lam`-spectral expander with `n lam √w ≤ 1/8`, the deterministic simulation `detSim` (which
enumerates all `|V| · |L| ^ n` walks) accepts every block program of width `w` whose uniform
acceptance probability is at least `2/3` and rejects every one whose acceptance probability is at
most `1/3`. Moreover, if the uniform acceptance probability exceeds `n lam √w`, some enumerated
walk is accepted. -/
theorem aks87_deterministic_logspace_sim [Nonempty V] [Nonempty L] {G : LabelledGraph V L}
    {lam : ℝ} (hG : IsSpectral G lam) (P : BlockProgram S V) (n : ℕ)
    (herr : n * lam * √(Fintype.card S) ≤ 1 / 8) :
    (2 / 3 ≤ unifAccept P n → detSim G P n = true) ∧
      (unifAccept P n ≤ 1 / 3 → detSim G P n = false) ∧
      (n * lam * √(Fintype.card S) < unifAccept P n →
        ∃ p : V × (Fin n → L), P.accept (P.run (n + 1) (walkGen G n p)) = true) := by
  have hf := aks87_walk_fools_block_program hG P n
  have hab := abs_le.mp hf
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold detSim
    simp only [decide_eq_true_eq]
    linarith
  · unfold detSim
    simp only [decide_eq_false_iff_not, not_le]
    linarith
  · by_contra hno
    push Not at hno
    have h0 : genAccept G P n = 0 := by
      unfold genAccept
      have : (fun p : V × (Fin n → L) =>
          if P.accept (P.run (n + 1) (walkGen G n p)) then (1 : ℝ) else 0) = fun _ => 0 := by
        funext p
        simp [hno p]
      rw [this, avg_const]
    linarith

/-- The seed length of the explicit simulation: `m + 2 n (⌊log₂ m⌋ + 1 + s)` bits. -/
def aksSeedBits (m n s : ℕ) : ℕ := m + 2 * labelBits m s * n

/-- The explicit simulation enumerates exactly `2 ^ aksSeedBits m n s` seeds. -/
theorem card_cube_seeds (m n s : ℕ) :
    Fintype.card (Cube m × (Fin n → GF2 (labelBits m s) × GF2 (labelBits m s)))
      = 2 ^ aksSeedBits m n s :=
  (aks87_cube_walk_hitting m s n ∅).2

/-- The spectral parameter for width `w ≤ 4 ^ c` and `n` steps: `s = c + ⌊log₂ n⌋ + 4`. -/
def simSpectralBits (n c : ℕ) : ℕ := c + Nat.log 2 n + 4

/-- With `w ≤ 4 ^ c` and `s = c + ⌊log₂ n⌋ + 4`, the fooling error is at most `1/8`. -/
theorem sim_error_le (n c : ℕ) {w : ℕ} (hw : w ≤ 4 ^ c) :
    (n : ℝ) * (1 / 2 ^ simSpectralBits n c) * √(w : ℝ) ≤ 1 / 8 := by
  have hsq : √(w : ℝ) ≤ 2 ^ c := by
    have hw' : (w : ℝ) ≤ (2 ^ c) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      exact_mod_cast hw.trans (by norm_num)
    calc √(w : ℝ) ≤ √((2 ^ c) ^ 2) := Real.sqrt_le_sqrt hw'
      _ = 2 ^ c := Real.sqrt_sq (by positivity)
  have hn : (n : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n).le
  have hpow : (2 : ℝ) ^ simSpectralBits n c = 8 * (2 ^ (Nat.log 2 n + 1) * 2 ^ c) := by
    unfold simSpectralBits
    rw [← pow_add, show (8 : ℝ) = 2 ^ 3 by norm_num, ← pow_add]
    ring_nf
  rw [hpow]
  have h2c : (0 : ℝ) < 2 ^ c := by positivity
  have h2n : (0 : ℝ) < 2 ^ (Nat.log 2 n + 1) := by positivity
  have key : (n : ℝ) * √(w : ℝ) ≤ 2 ^ (Nat.log 2 n + 1) * 2 ^ c :=
    mul_le_mul hn hsq (Real.sqrt_nonneg _) h2n.le
  have e : (n : ℝ) * (1 / (8 * (2 ^ (Nat.log 2 n + 1) * 2 ^ c))) * √(w : ℝ)
      = ((n : ℝ) * √(w : ℝ)) / (8 * (2 ^ (Nat.log 2 n + 1) * 2 ^ c)) := by ring
  rw [e, div_le_iff₀ (by positivity)]
  linarith

/-- `𝔽₂^m` is nonempty. -/
instance instNonemptyCube (m : ℕ) : Nonempty (Cube m) := ⟨0⟩

/-- **Explicit deterministic simulation.** For a block program of width `w ≤ 4 ^ c` over
`m`-bit blocks reading `n + 1` blocks, the walk on `cubeExpander m (⌊log₂ m⌋ + 1 + s)` with
`s = c + ⌊log₂ n⌋ + 4` fools the program within `1/8`. The deterministic simulation decides every
bounded-error program correctly while enumerating `2 ^ (m + 2 n (⌊log₂ m⌋ + 1 + s))` seeds instead
of the `2 ^ (m (n + 1))` block strings. -/
theorem aks87_cube_logspace_sim (m n c : ℕ) (P : BlockProgram S (Cube m))
    (hw : Fintype.card S ≤ 4 ^ c) :
    |genAccept (cubeExpander m (labelBits m (simSpectralBits n c))) P n - unifAccept P n|
        ≤ 1 / 8 ∧
      (2 / 3 ≤ unifAccept P n →
        detSim (cubeExpander m (labelBits m (simSpectralBits n c))) P n = true) ∧
      (unifAccept P n ≤ 1 / 3 →
        detSim (cubeExpander m (labelBits m (simSpectralBits n c))) P n = false) ∧
      Fintype.card (Cube m × (Fin n → GF2 (labelBits m (simSpectralBits n c))
          × GF2 (labelBits m (simSpectralBits n c))))
        = 2 ^ aksSeedBits m n (simSpectralBits n c) := by
  obtain ⟨hG, -⟩ := cubeExpander_small_lambda m (simSpectralBits n c)
  have herr := sim_error_le n c hw
  obtain ⟨h1, h2, -⟩ := aks87_deterministic_logspace_sim hG P n herr
  exact ⟨(aks87_walk_fools_block_program hG P n).trans herr, h1, h2, card_cube_seeds m n _⟩

end BlockPrograms

end PNP.AKS87RandomnessEfficientDerandTheorem
