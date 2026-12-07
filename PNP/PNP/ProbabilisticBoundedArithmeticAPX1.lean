import PNP.ParallelKtAndWeakProofBarrier
import PNP.PigeonholeTreeResolution
import PNP.NaturalProofsBarrier

/-!
# Probabilistic Bounded Arithmetic `APX_1` vs. `APC_1` and the `rwPHP` Barrier

This module formalizes the relationship between probabilistic approximate counting (`APX_1`),
dual weak pigeonhole approximate counting (`APC_1`), and the retraction weak pigeonhole
principle (`rwPHP`) (following Jeřábek 2007, Riis 1994, Chen–Li–Oliveira–Williams, and
Korten–Li–Oliveira–Ren):

1. **`APX_1 ⊆ APC_1` via Dual Weak Pigeonhole Approximate Counting (`Classical.choice`-free):**
   - Formalizes finite counting primitives (`countPred`), constructive `dWPHP`
     (`finite_no_surjection_of_lt`, `finite_no_option_surjection_of_lt`), and Jeřábek's
     `dWPHP`-covering approximate counting predicates (`SurjUpper`, `SurjLower`), proving
     constructively (without `Classical.choice`) that `dWPHP` alone derives every
     approximate-counting axiom (normalization, consistency, monotonicity, union bound,
     disjoint additivity, complementation, Fubini product averaging, Markov slice witness,
     and positivity sampling) and that every finite predicate admits `1 / m`-tight coverings
     (`finite_surj_approx_exists`).
   - Formalizes explicit syntactic proof systems `APX1Proof` (`PV_1` + approximate counting
     axioms) and `APC1Proof` (`PV_1` + `dWPHP` axioms + finite covering existence), proving
     `apx1_axioms_derivable_in_apc1` and `apx1_subseteq_apc1` cleanly without `Classical.choice`.

2. **Relativized Unprovability of `rwPHP` in `APX_1` (`∀Σ_1^b` Separation `APC_1 ⊈ APX_1`):**
   - Formalizes the **retraction weak pigeonhole principle (`rwPHP`)** over `BitWord n` (`{0,1}^n`)
     and `BitWord m` (`{0,1}^m`, `n < m`, including `m = n + 1` and `m = 2 * n`), plus `TTWord`
     bitstrings.
   - Proves unconditional choice-free finite totality (`rwphp_total_choice_free`) and the
     quantitative half-density witness bound (`rwphp_witness_count_lower_bound`:
     `2 ^ m ≤ 2 ^ n + rwphpCount inst`).
   - Proves that `APC_1` derives `rwPHP` directly from `dWPHP` (`apc1_proves_rwphp`).
   - Proves bounded-query lower bounds against finite-approximation partial bijections
     (`rwphp_query_lower_bound`, `rwphp_half_exp_query_lower_bound`, and
     `apx1_bounded_witnessing_fails_rwphp` for any multi-tree candidate ensemble of total budget
     `< 2 ^ n`).
   - Constructs the explicit Riis-style infinite countermodel `riisRwphpCountermodel` (`Nat` vs.
     `Nat × Bool` with mutually inverse `riisF, riisG`), proving `apx1_sound_on_riis_model`,
     `apx1_cannot_prove_relativized_rwphp`, `apc1_strictly_stronger_than_apx1_relativized`,
     `riis_style_apx1_unprovability_criterion`, and the classical `LEM` variant
     `apx1_classical_cannot_prove_relativized_rwphp`.

3. **Proof-Complexity and Arithmetic Bridges:**
   - Bridges `rwPHP` directly to `PNP.ParallelKtAndWeakProofBarrier` (`weakPhpCNF_unsat`,
     `weakPhpWidthPseudoReduction`, `kp_high_complexity_large_density`) and
     `PNP.PigeonholeTreeResolution` (`phpFormula_unsat`, `php_tree_resolution_exp_lower_bound`).
   - Exposes `i13_choice_free_synthesis` (without `Classical.choice`) and
     `i13_apx1_vs_apc1_rwphp_synthesis` wiring `k12c_peano_d1d_d6_concrete_unprovability`
     (`Peano` non-collapse unprovability), strictly separating standard `ℕ` truth,
     `Peano`/`𝗜𝚺₁` provability, `APX_1`/`APC_1` derivability, and physical query-bounded
     computation.

**Scope boundary.** No unrelativized `P ≠ NP`, `NP ≠ coNP`, or unrelativized `APX_1 ⊬ rwPHP`
is claimed; all unprovability and separation results explicitly carry their relativized or
bounded-witnessing hypotheses.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ProbabilisticBoundedArithmeticAPX1

open PNP
open PNP.PigeonholeTreeResolution
open PNP.ParallelKtAndWeakProofBarrier
open PNP.NaturalProofsBarrier

/-! ## Section 1: Constructive Finite Counting, Pigeonhole, & `dWPHP` (`[propext, Quot.sound]`) -/

private theorem nat_div_lt_of_lt_mul {x a b : Nat} (h : x < a * b) : x / a < b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [Nat.zero_mul] at h; exact False.elim (Nat.not_lt_zero _ h)
  · rcases Nat.lt_or_ge (x / a) b with hlt | hge
    · exact hlt
    · exfalso
      have hmul : a * b ≤ a * (x / a) := Nat.mul_le_mul_left a hge
      have hdm := Nat.div_add_mod x a
      omega

private theorem list_filter_nil_of_forall_false {α : Type} (p : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, p x = false) → l.filter p = []
  | [], _ => rfl
  | x :: xs, h => by
      have hx : p x = false := h x List.mem_cons_self
      simp only [List.filter_cons, hx, Bool.false_eq_true, ↓reduceIte]
      exact list_filter_nil_of_forall_false p xs fun y hy => h y (List.mem_cons_of_mem x hy)

private theorem nat_two_pow_lt_pow : ∀ {n m : Nat}, n < m → 2 ^ n < 2 ^ m
  | n, 0, h => False.elim (Nat.not_lt_zero _ h)
  | n, m + 1, h => by
      rw [Nat.pow_succ]
      rcases Nat.lt_or_ge n m with hlt | hge
      · have hlt' := nat_two_pow_lt_pow hlt
        have := Nat.two_pow_pos m
        omega
      · have heq : n = m := by omega
        subst heq
        have := Nat.two_pow_pos n
        omega

/-- Canonical finite domain `{0,1}^n` represented by `Fin (2 ^ n)`. -/
abbrev BitWord (n : Nat) := Fin (2 ^ n)

/-- Encode a `BitWord n` as a length-`n` `TTWord` (`List Bool`, LSB-first). -/
def bitWordToTTWord : (n : Nat) → BitWord n → TTWord
  | 0, _ => []
  | n + 1, x =>
      let xv := x.val
      have hx : xv < 2 ^ n * 2 := Nat.lt_of_lt_of_eq x.isLt (Nat.pow_succ 2 n)
      decide (xv % 2 = 1) :: bitWordToTTWord n ⟨xv / 2, by
        rw [Nat.mul_comm] at hx
        exact nat_div_lt_of_lt_mul hx⟩

/-- Decode a `TTWord` into a natural number (LSB-first). -/
def ttWordToNat : TTWord → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ttWordToNat bs

/-- Converting a `BitWord n` to a `TTWord` produces a list of exact length `n`. -/
theorem bitWordToTTWord_length (n : Nat) (x : BitWord n) :
    (bitWordToTTWord n x).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [bitWordToTTWord, List.length_cons, ih]

/-- The natural-number value decoded from any `TTWord` `w` is strictly less than `2 ^ w.length`. -/
theorem ttWordToNat_lt_two_pow : ∀ w : TTWord, ttWordToNat w < 2 ^ w.length
  | [] => Nat.zero_lt_one
  | b :: bs => by
      have ih := ttWordToNat_lt_two_pow bs
      have hite : (if b then 1 else 0) ≤ 1 := by cases b <;> first | exact Nat.zero_le 1 | exact Nat.le_refl 1
      simp only [ttWordToNat, List.length_cons, Nat.pow_succ]
      omega

/-- Round-trip law: `ttWordToNat` recovers `x.val` from `bitWordToTTWord n x`. -/
theorem ttWordToNat_bitWordToTTWord (n : Nat) (x : BitWord n) :
    ttWordToNat (bitWordToTTWord n x) = x.val := by
  induction n with
  | zero =>
      have hx : x.val < 1 := x.isLt
      simp only [bitWordToTTWord, ttWordToNat]
      omega
  | succ n ih =>
      let xv := x.val
      have hx : xv < 2 ^ n * 2 := Nat.lt_of_lt_of_eq x.isLt (Nat.pow_succ 2 n)
      have hdiv_lt : xv / 2 < 2 ^ n := by rw [Nat.mul_comm] at hx; exact nat_div_lt_of_lt_mul hx
      have hsub : ttWordToNat (bitWordToTTWord n ⟨xv / 2, hdiv_lt⟩) = xv / 2 :=
        ih ⟨xv / 2, hdiv_lt⟩
      dsimp only [bitWordToTTWord, ttWordToNat]
      rw [hsub]
      have hdm := Nat.div_add_mod xv 2
      rcases Nat.mod_two_eq_zero_or_one xv with hm | hm
      · have h01 : (if decide (xv % 2 = 1) = true then 1 else 0) = 0 := by rw [hm]; rfl
        rw [h01]; omega
      · have h11 : (if decide (xv % 2 = 1) = true then 1 else 0) = 1 := by rw [hm]; rfl
        rw [h11]; omega

/-- Constructive count of elements in `Fin N` satisfying `P`. -/
def countPred {N : Nat} (P : Fin N → Bool) : Nat :=
  ((List.finRange N).filter (fun x => P x)).length

private theorem filter_length_add_not {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length + (l.filter (fun x => !p x)).length = l.length
  | [] => rfl
  | a :: l => by
      have ih := filter_length_add_not p l
      cases hp : p a <;>
        simp only [List.filter_cons, hp, Bool.not_true, Bool.not_false, Bool.false_eq_true,
          ↓reduceIte, List.length_cons] <;> omega

private theorem filter_length_mono {α : Type} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) :
    ∀ l : List α, (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | a :: l => by
      have ih := filter_length_mono h l
      cases hp : p a with
      | false =>
          cases hq : q a <;>
            simp only [List.filter_cons, hp, hq, Bool.false_eq_true, ↓reduceIte,
              List.length_cons] <;> omega
      | true =>
          have hq : q a = true := h a hp
          simp only [List.filter_cons, hp, hq, ↓reduceIte, List.length_cons]
          exact Nat.succ_le_succ ih

private theorem filter_or_length_le {α : Type} (p q : α → Bool) :
    ∀ l : List α, (l.filter (fun x => p x || q x)).length ≤
      (l.filter p).length + (l.filter q).length
  | [] => Nat.le_refl 0
  | a :: l => by
      have ih := filter_or_length_le p q l
      cases hp : p a <;> cases hq : q a <;>
        simp only [List.filter_cons, hp, hq, Bool.false_or, Bool.true_or, Bool.false_eq_true,
          ↓reduceIte, List.length_cons] <;> omega

private theorem filter_or_length_disjoint {α : Type} {p q : α → Bool}
    (hdisj : ∀ x, Bool.not (p x && q x) = true) :
    ∀ l : List α, (l.filter (fun x => p x || q x)).length =
      (l.filter p).length + (l.filter q).length
  | [] => rfl
  | a :: l => by
      have ih := filter_or_length_disjoint hdisj l
      have ha := hdisj a
      cases hp : p a <;> cases hq : q a <;>
        simp only [hp, hq, Bool.and_true, Bool.and_false, Bool.not_true, Bool.not_false] at ha
      · simp only [List.filter_cons, hp, hq, Bool.false_or, Bool.false_eq_true, ↓reduceIte]; exact ih
      · simp only [List.filter_cons, hp, hq, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]; omega
      · simp only [List.filter_cons, hp, hq, Bool.true_or, Bool.false_eq_true, ↓reduceIte,
          List.length_cons]; omega
      · cases ha

private theorem filter_length_le_list {α : Type} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length ≤ l.length
  | [] => Nat.le_refl 0
  | a :: l => by
      have ih := filter_length_le_list p l
      cases hp : p a <;>
        simp only [List.filter_cons, hp, Bool.false_eq_true, ↓reduceIte, List.length_cons] <;>
        omega

/-- The number of elements of `Fin N` satisfying `P` is at most `N`. -/
theorem countPred_le {N : Nat} (P : Fin N → Bool) : countPred P ≤ N := by
  unfold countPred
  simpa only [List.length_finRange] using filter_length_le_list P (List.finRange N)

/-- Complementation identity: `countPred P + countPred (!P) = N`. -/
theorem countPred_add_not {N : Nat} (P : Fin N → Bool) :
    countPred P + countPred (fun x => !P x) = N := by
  unfold countPred
  simpa only [List.length_finRange] using filter_length_add_not P (List.finRange N)

/-- Monotonicity of `countPred`: pointwise implication `P ≤ Q` implies `countPred P ≤ countPred Q`. -/
theorem countPred_mono {N : Nat} {P Q : Fin N → Bool}
    (h : ∀ x, P x = true → Q x = true) :
    countPred P ≤ countPred Q :=
  filter_length_mono h (List.finRange N)

/-- Finite union bound: `countPred (P || Q) ≤ countPred P + countPred Q`. -/
theorem countPred_or_le {N : Nat} (P Q : Fin N → Bool) :
    countPred (fun x => P x || Q x) ≤ countPred P + countPred Q :=
  filter_or_length_le P Q (List.finRange N)

/-- Finite disjoint additivity: when `P` and `Q` never both hold, `countPred (P || Q) = countPred P + countPred Q`. -/
theorem countPred_or_disjoint {N : Nat} {P Q : Fin N → Bool}
    (hdisj : ∀ x, Bool.not (P x && Q x) = true) :
    countPred (fun x => P x || Q x) = countPred P + countPred Q :=
  filter_or_length_disjoint hdisj (List.finRange N)

/-- The constantly `false` predicate on `Fin N` has count `0`. -/
theorem countPred_false (N : Nat) : countPred (fun _ : Fin N => false) = 0 := by
  unfold countPred
  have hnil : (List.finRange N).filter (fun _ => false) = [] :=
    list_filter_nil_of_forall_false _ _ fun _ _ => rfl
  rw [hnil]; rfl

/-- The constantly `true` predicate on `Fin N` has count `N`. -/
theorem countPred_true (N : Nat) : countPred (fun _ : Fin N => true) = N := by
  have hadd := countPred_add_not (fun _ : Fin N => true)
  have hneg : countPred (fun _ : Fin N => !true) = 0 := countPred_false N
  rw [hneg, Nat.add_zero] at hadd
  exact hadd

/-- Positivity sampling: a strictly positive count `0 < countPred P` yields an explicit witness `x : Fin N` with `P x = true`. -/
theorem exists_of_countPred_pos {N : Nat} {P : Fin N → Bool} (hpos : 0 < countPred P) :
    ∃ x : Fin N, P x = true := by
  unfold countPred at hpos
  cases hflt : (List.finRange N).filter P with
  | nil => rw [hflt] at hpos; cases hpos
  | cons x _ =>
      have hmem : x ∈ (List.finRange N).filter P := hflt ▸ List.mem_cons_self
      exact ⟨x, (List.mem_filter.mp hmem).2⟩

/-- If `P x = false` for all `x : Fin N`, then `countPred P = 0`. -/
theorem countPred_eq_zero_of_forall_false {N : Nat} {P : Fin N → Bool}
    (h : ∀ x : Fin N, P x = false) : countPred P = 0 := by
  unfold countPred
  have hnil : (List.finRange N).filter P = [] :=
    list_filter_nil_of_forall_false P (List.finRange N) fun x _ => h x
  rw [hnil]; rfl

/-- If `P x = true` for all `x : Fin N`, then `countPred P = N`. -/
theorem countPred_eq_self_of_forall_true {N : Nat} {P : Fin N → Bool}
    (h : ∀ x : Fin N, P x = true) : countPred P = N := by
  have hadd := countPred_add_not P
  have hz : countPred (fun x => !P x) = 0 :=
    countPred_eq_zero_of_forall_false fun x => by rw [h x]; rfl
  rw [hz, Nat.add_zero] at hadd
  exact hadd

/-- Sum of `f` over `List.finRange N`. -/
def sumFin {N : Nat} (f : Fin N → Nat) : Nat :=
  (List.finRange N).foldl (fun acc x => acc + f x) 0

private theorem foldl_add_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat), l.foldl (fun acc x => acc + f x) init =
      init + l.foldl (fun acc x => acc + f x) 0
  | [], _ => rfl
  | a :: l, init => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_init f l (init + f a), foldl_add_init f l (f a)]
      omega

/-- Pointwise upper bound on finite sums: `∀ x, f x ≤ B` implies `sumFin f ≤ N * B`. -/
theorem sumFin_le_mul {N : Nat} {f : Fin N → Nat} {B : Nat} (h : ∀ x, f x ≤ B) :
    sumFin f ≤ N * B := by
  unfold sumFin
  have hgen : ∀ l : List (Fin N), l.foldl (fun acc x => acc + f x) 0 ≤ l.length * B := by
    intro l
    induction l with
    | nil => exact Nat.zero_le _
    | cons a l ih =>
        simp only [List.foldl_cons, Nat.zero_add, List.length_cons, Nat.succ_mul]
        rw [foldl_add_init f l (f a)]
        have ha := h a
        omega
  simpa only [List.length_finRange] using hgen (List.finRange N)

/-- Pointwise lower bound on finite sums: `∀ x, B ≤ f x` implies `N * B ≤ sumFin f`. -/
theorem mul_le_sumFin {N : Nat} {f : Fin N → Nat} {B : Nat} (h : ∀ x, B ≤ f x) :
    N * B ≤ sumFin f := by
  unfold sumFin
  have hgen : ∀ l : List (Fin N), l.length * B ≤ l.foldl (fun acc x => acc + f x) 0 := by
    intro l
    induction l with
    | nil => rw [List.length_nil, Nat.zero_mul]; exact Nat.zero_le _
    | cons a l ih =>
        simp only [List.foldl_cons, Nat.zero_add, List.length_cons, Nat.succ_mul]
        rw [foldl_add_init f l (f a)]
        have ha := h a
        omega
  simpa only [List.length_finRange] using hgen (List.finRange N)

/-- If `sumFin f > 0`, then some index `x : Fin N` satisfies `f x > 0`. -/
theorem sumFin_pos_exists {N : Nat} {f : Fin N → Nat} (hpos : 0 < sumFin f) :
    ∃ x : Fin N, 0 < f x := by
  unfold sumFin at hpos
  have hgen : ∀ l : List (Fin N),
      0 < l.foldl (fun acc x => acc + f x) 0 → ∃ x ∈ l, 0 < f x := by
    intro l hl
    induction l with
    | nil => exact False.elim (Nat.not_lt_zero _ hl)
    | cons a l ih =>
        simp only [List.foldl_cons, Nat.zero_add] at hl
        rw [foldl_add_init f l (f a)] at hl
        rcases Nat.eq_zero_or_pos (f a) with hfa | hfa
        · rw [hfa, Nat.zero_add] at hl
          obtain ⟨x, hx, hfx⟩ := ih hl
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
        · exact ⟨a, List.mem_cons_self, hfa⟩
  obtain ⟨x, _, hfx⟩ := hgen (List.finRange N) hpos
  exact ⟨x, hfx⟩

/-- Pair indices `(i, j) : Fin A × Fin B` into `Fin (A * B)`. -/
def finPair {A B : Nat} (i : Fin A) (j : Fin B) : Fin (A * B) :=
  ⟨i.val * B + j.val, by
    have hi : i.val + 1 ≤ A := i.isLt
    have hj : j.val < B := j.isLt
    calc
      i.val * B + j.val < i.val * B + B := Nat.add_lt_add_left hj (i.val * B)
      _ = (i.val + 1) * B := by rw [Nat.succ_mul]
      _ ≤ A * B := Nat.mul_le_mul_right B hi⟩

/-- First projection out of `Fin (A * B)`. -/
def finFst {A B : Nat} (_hB : 0 < B) (z : Fin (A * B)) : Fin A :=
  ⟨z.val / B, by
    have hz : z.val < B * A := Nat.lt_of_lt_of_eq z.isLt (Nat.mul_comm A B)
    exact nat_div_lt_of_lt_mul hz⟩

/-- Second projection out of `Fin (A * B)`. -/
def finSnd {A B : Nat} (hB : 0 < B) (z : Fin (A * B)) : Fin B :=
  ⟨z.val % B, Nat.mod_lt z.val hB⟩

/-- First projection of the flattened product index `finPair i j` recovers `i`. -/
@[simp] theorem finFst_finPair {A B : Nat} (hB : 0 < B) (i : Fin A) (j : Fin B) :
    finFst hB (finPair i j) = i := by
  apply Fin.ext
  change (i.val * B + j.val) / B = i.val
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hB, Nat.div_eq_of_lt j.isLt, Nat.zero_add]

/-- Second projection of the flattened product index `finPair i j` recovers `j`. -/
@[simp] theorem finSnd_finPair {A B : Nat} (hB : 0 < B) (i : Fin A) (j : Fin B) :
    finSnd hB (finPair i j) = j := by
  apply Fin.ext
  change (i.val * B + j.val) % B = j.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]

/-- Surjectivity / inverse law for product flattening: `finPair (finFst z) (finSnd z) = z`. -/
@[simp] theorem finPair_finFst_finSnd {A B : Nat} (hB : 0 < B) (z : Fin (A * B)) :
    finPair (finFst hB z) (finSnd hB z) = z := by
  apply Fin.ext
  change (z.val / B) * B + z.val % B = z.val
  rw [Nat.mul_comm, Nat.div_add_mod]

private theorem countPred_pair_flatMap {N₁ N₂ : Nat} (hN₂ : 0 < N₂) (P : Fin N₁ → Fin N₂ → Bool) :
    countPred (fun z : Fin (N₁ * N₂) => P (finFst hN₂ z) (finSnd hN₂ z)) =
      sumFin (fun x : Fin N₁ => countPred (P x)) := by
  let allPairs : List (Fin (N₁ * N₂)) :=
    (List.finRange N₁).flatMap (fun x => (List.finRange N₂).map (fun y => finPair x y))
  have hnd : allPairs.Nodup := by
    refine List.nodup_flatMap.mpr ⟨?_, ?_⟩
    · intro x _
      exact (List.nodup_finRange N₂).map fun y₁ y₂ heq => by
        have := congrArg (finSnd hN₂) heq
        simpa only [finSnd_finPair] using this
    · refine List.Pairwise.imp ?_ (List.nodup_finRange N₁)
      intro x₁ x₂ hne z hz₁ hz₂
      rw [List.mem_map] at hz₁ hz₂
      rcases hz₁ with ⟨y₁, _, rfl⟩
      rcases hz₂ with ⟨y₂, _, heq⟩
      have hx := congrArg (finFst hN₂) heq
      simp only [finFst_finPair] at hx
      exact hne hx.symm
  have hmem_all : ∀ z : Fin (N₁ * N₂), z ∈ allPairs := fun z => by
    rw [List.mem_flatMap]
    refine ⟨finFst hN₂ z, List.mem_finRange _, List.mem_map.mpr ⟨finSnd hN₂ z, List.mem_finRange _, ?_⟩⟩
    exact finPair_finFst_finSnd hN₂ z
  let predZ : Fin (N₁ * N₂) → Bool := fun z => P (finFst hN₂ z) (finSnd hN₂ z)
  have hlen_sub1 : ((List.finRange (N₁ * N₂)).filter predZ).length ≤ (allPairs.filter predZ).length := by
    apply nodup_length_le_of_subset
    · exact (List.nodup_finRange _).filter _
    · intro z hz
      rw [List.mem_filter] at hz ⊢
      exact ⟨hmem_all z, hz.2⟩
  have hlen_sub2 : (allPairs.filter predZ).length ≤ ((List.finRange (N₁ * N₂)).filter predZ).length := by
    apply nodup_length_le_of_subset
    · exact hnd.filter _
    · intro z hz
      rw [List.mem_filter] at hz ⊢
      exact ⟨List.mem_finRange z, hz.2⟩
  have heq_len : countPred predZ = (allPairs.filter predZ).length :=
    Nat.le_antisymm hlen_sub1 hlen_sub2
  rw [heq_len]
  have hsum : ∀ l : List (Fin N₁),
      ((l.flatMap (fun x => (List.finRange N₂).map (fun y => finPair x y))).filter predZ).length =
        l.foldl (fun acc x => acc + countPred (P x)) 0 := by
    intro l
    induction l with
    | nil => rfl
    | cons x xs ih =>
        simp only [List.flatMap_cons, List.filter_append, List.length_append,
          List.foldl_cons, Nat.zero_add]
        rw [foldl_add_init (fun x => countPred (P x)) xs (countPred (P x)), ← ih]
        have hx_len : (((List.finRange N₂).map (fun y => finPair x y)).filter predZ).length =
            countPred (P x) := by
          unfold countPred
          rw [List.filter_map, List.length_map]
          congr 1
          apply List.filter_congr
          intro y _
          simp only [predZ, Function.comp_def, finFst_finPair, finSnd_finPair]
        rw [hx_len, Nat.add_comm]
  exact hsum (List.finRange N₁)

/-- Constructive (`[propext, Quot.sound]`) **Dual Weak Pigeonhole Principle (`dWPHP`)** on
finite sets: no function `F : Fin A → Fin B` with `A < B` can be surjective. -/
theorem finite_no_surjection_of_lt {A B : Nat} (hAB : A < B) (F : Fin A → Fin B) :
    ∃ y : Fin B, ∀ x : Fin A, F x ≠ y := by
  let p : Fin B → Bool := fun y => !(List.finRange A).any (fun x => decide (F x = y))
  cases hf : (List.finRange B).find? p with
  | some y =>
      refine ⟨y, fun x hx => ?_⟩
      have hs := List.find?_some hf
      simp only [p, Bool.not_eq_true'] at hs
      have hany : (List.finRange A).any (fun x => decide (F x = y)) = true :=
        List.any_eq_true.mpr ⟨x, List.mem_finRange x, decide_eq_true hx⟩
      rw [hany] at hs
      cases hs
  | none =>
      exfalso
      have hall : ∀ y : Fin B, ∃ x : Fin A, F x = y := fun y => by
        have hnone := List.find?_eq_none.mp hf y (List.mem_finRange y)
        cases hany : (List.finRange A).any (fun x => decide (F x = y)) with
        | false =>
            have hp : p y = true := by simp only [p, hany]; rfl
            exact absurd hp hnone
        | true =>
            obtain ⟨x, _, hx⟩ := List.any_eq_true.mp hany
            exact ⟨x, decide_eq_true_eq.mp hx⟩
      have hA_pos : 0 < A := by
        obtain ⟨x, _⟩ := hall ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le A) hAB⟩
        exact Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt
      let inv : Fin B → Fin A := fun y =>
        ((List.finRange A).find? (fun x => decide (F x = y))).getD ⟨0, hA_pos⟩
      have hinv_spec : ∀ y : Fin B, F (inv y) = y := fun y => by
        obtain ⟨x₀, _⟩ := hall y
        cases hg : (List.finRange A).find? (fun x => decide (F x = y)) with
        | none =>
            have hnone := List.find?_eq_none.mp hg x₀ (List.mem_finRange x₀)
            exact absurd (decide_eq_true ‹F x₀ = y›) hnone
        | some x =>
            have hs := List.find?_some hg
            simp only [inv, hg, Option.getD_some]
            exact decide_eq_true_eq.mp hs
      have hinv_inj : Function.Injective inv := fun y₁ y₂ heq => by
        have h1 := hinv_spec y₁
        have h2 := hinv_spec y₂
        rw [← heq] at h2
        exact h1.symm.trans h2
      have hnd : ((List.finRange B).map inv).Nodup :=
        (List.nodup_finRange B).map hinv_inj
      have hsub : ∀ x ∈ (List.finRange B).map inv, x ∈ List.finRange A := fun x _ =>
        List.mem_finRange x
      have hle := nodup_length_le_of_subset _ (List.finRange A) hnd hsub
      simp only [List.length_map, List.length_finRange] at hle
      omega

/-- Option-valued **`dWPHP`** on finite sets (`A < B`). -/
theorem finite_no_option_surjection_of_lt {A B : Nat} (hAB : A < B)
    (F : Fin A → Option (Fin B)) :
    ∃ y : Fin B, ∀ x : Fin A, F x ≠ some y := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le A) hAB
  let F' : Fin A → Fin B := fun x => (F x).getD ⟨0, hB⟩
  obtain ⟨y, hy⟩ := finite_no_surjection_of_lt hAB F'
  refine ⟨y, fun x hx => ?_⟩
  apply hy x
  dsimp only [F']
  rw [hx]
  rfl

/-! ## Section 2 (`I13a`): Jeřábek `dWPHP` Approximate Counting & `APX_1` Laws (`[propext, Quot.sound]`) -/

/-- Jeřábek's **`dWPHP` Surjection Upper Bound** (`|P| / N ≤ k / m`):
there exists a map from `Fin (k * N)` covering every pair `(y, j)` with `P y = true`. -/
def SurjUpper {N : Nat} (P : Fin N → Bool) (m k : Nat) : Prop :=
  ∃ f : Fin (k * N) → Option (Fin N × Fin m),
    ∀ y : Fin N, P y = true → ∀ j : Fin m, ∃ u : Fin (k * N), f u = some (y, j)

/-- Jeřábek's **`dWPHP` Surjection Lower Bound** (`k / m ≤ |P| / N`, with `k ≤ m`):
there exists a map from `Fin ((m - k) * N)` covering every complement pair `(y, j)` with `P y = false`. -/
def SurjLower {N : Nat} (P : Fin N → Bool) (m k : Nat) : Prop :=
  k ≤ m ∧ ∃ g : Fin ((m - k) * N) → Option (Fin N × Fin m),
    ∀ y : Fin N, P y = false → ∀ j : Fin m, ∃ u : Fin ((m - k) * N), g u = some (y, j)

/-- Abstract **`dWPHP`** principle on finite covering maps `Fin A → Option (Fin B)` (`A < B`),
used to verify that ALL `APX_1` approximate counting axioms derive directly from `dWPHP` alone. -/
structure DWPHPCoveringPrinciple : Prop where
  no_surj_lt : ∀ {A B : Nat}, A < B → ∀ F : Fin A → Option (Fin B),
    ∃ y : Fin B, ∀ x : Fin A, F x ≠ some y

/-- Constructive instantiation of `DWPHPCoveringPrinciple` (`[propext, Quot.sound]`). -/
theorem dwphpCoveringPrinciple_holds : DWPHPCoveringPrinciple where
  no_surj_lt hAB F := finite_no_option_surjection_of_lt hAB F

/-- Choice-free finite choice over `Fin N` (`[propext, Quot.sound]`). -/
private theorem fin_forall_exists_cf {N : Nat} {α : Type} {Q : Fin N → α → Prop}
    (h : ∀ x : Fin N, ∃ a : α, Q x a) :
    ∃ f : Fin N → α, ∀ x : Fin N, Q x (f x) := by
  induction N with
  | zero =>
      exact ⟨fun x => False.elim (Nat.not_lt_zero _ x.isLt),
        fun x => False.elim (Nat.not_lt_zero _ x.isLt)⟩
  | succ n ih =>
      obtain ⟨a₀, ha₀⟩ := h ⟨0, Nat.succ_pos n⟩
      obtain ⟨f', hf'⟩ := ih (fun i => h i.succ)
      refine ⟨Fin.cases a₀ f', fun x => ?_⟩
      cases x using Fin.cases with
      | zero => exact ha₀
      | succ i => exact hf' i

/-- Normalization of `SurjUpper` and `SurjLower` on `false` and `true`. -/
theorem surj_normalization (N m : Nat) :
    SurjUpper (fun _ : Fin N => false) m 0 ∧
    SurjLower (fun _ : Fin N => false) m 0 ∧
    SurjUpper (fun _ : Fin N => true) m m ∧
    SurjLower (fun _ : Fin N => true) m m := by
  refine ⟨⟨fun _ => none, fun _ h => by cases h⟩, ⟨Nat.zero_le m, ?_⟩, ?_,
    ⟨Nat.le_refl m, fun _ => none, fun _ h => by cases h⟩⟩
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨fun _ => none, fun _ _ j => False.elim (Nat.not_lt_zero _ j.isLt)⟩
    · have hlen_eq : (m - 0) * N = N * m := by rw [Nat.sub_zero, Nat.mul_comm]
      refine ⟨fun u =>
        let u' : Fin (N * m) := ⟨u.val, Nat.lt_of_lt_of_eq u.isLt hlen_eq⟩
        some (finFst hm u', finSnd hm u'), fun y _ j => ?_⟩
      let p := finPair y j
      refine ⟨⟨p.val, Nat.lt_of_lt_of_eq p.isLt hlen_eq.symm⟩, ?_⟩
      have hu'_eq : (⟨p.val, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq p.isLt hlen_eq.symm) hlen_eq⟩ :
          Fin (N * m)) = p := Fin.ext rfl
      dsimp only
      rw [hu'_eq]
      simp only [p, finFst_finPair, finSnd_finPair]
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨fun _ => none, fun _ _ j => False.elim (Nat.not_lt_zero _ j.isLt)⟩
    · refine ⟨fun u =>
        let u' : Fin (N * m) := ⟨u.val, Nat.lt_of_lt_of_eq u.isLt (Nat.mul_comm m N)⟩
        some (finFst hm u', finSnd hm u'), fun y _ j => ?_⟩
      let p := finPair y j
      refine ⟨⟨p.val, Nat.lt_of_lt_of_eq p.isLt (Nat.mul_comm N m)⟩, ?_⟩
      have hu'_eq : (⟨p.val, Nat.lt_of_lt_of_eq (Nat.lt_of_lt_of_eq p.isLt
        (Nat.mul_comm N m)) (Nat.mul_comm m N)⟩ : Fin (N * m)) = p :=
        Fin.ext rfl
      dsimp only
      rw [hu'_eq]
      simp only [p, finFst_finPair, finSnd_finPair]

/-- **Consistency (`SurjLower ≤ SurjUpper` via `dWPHP`):**
From `DWPHPCoveringPrinciple` alone, no predicate has `SurjLower P m k₁` and `SurjUpper P m k₂`
with `k₂ < k₁`. -/
theorem surjLower_le_surjUpper_of_dwphp (D : DWPHPCoveringPrinciple)
    {N m k₁ k₂ : Nat} (hN : 0 < N) (hm : 0 < m) {P : Fin N → Bool}
    (hlo : SurjLower P m k₁) (hhi : SurjUpper P m k₂) : k₁ ≤ k₂ := by
  rcases Nat.lt_or_ge k₂ k₁ with hgt | hle
  · exfalso
    rcases hlo with ⟨hk₁_le, g, hg⟩
    rcases hhi with ⟨f, hf⟩
    have hsum_lt : k₂ + (m - k₁) < m := by omega
    have hmul_lt : (k₂ + (m - k₁)) * N < N * m := by
      rw [Nat.mul_comm N m]
      exact Nat.mul_lt_mul_of_pos_right hsum_lt hN
    let comb : Fin ((k₂ + (m - k₁)) * N) → Option (Fin (N * m)) := fun u =>
      if hu : u.val < k₂ * N then
        (f ⟨u.val, hu⟩).map (fun p => finPair p.1 p.2)
      else
        have hu_tot : u.val < k₂ * N + (m - k₁) * N :=
          Nat.lt_of_lt_of_eq u.isLt (Nat.add_mul k₂ (m - k₁) N)
        (g ⟨u.val - k₂ * N, by omega⟩).map (fun p => finPair p.1 p.2)
    obtain ⟨z, hz⟩ := D.no_surj_lt hmul_lt comb
    let y := finFst hm z
    let j := finSnd hm z
    have hzy : finPair y j = z := finPair_finFst_finSnd hm z
    cases hpy : P y with
    | true =>
        obtain ⟨u, hu⟩ := hf y hpy j
        have hu_lt : u.val < (k₂ + (m - k₁)) * N := by
          rw [Nat.add_mul]; exact Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)
        apply hz ⟨u.val, hu_lt⟩
        dsimp only [comb]
        simp only [u.isLt, ↓reduceDIte, Fin.eta, hu, Option.map_some, hzy]
    | false =>
        obtain ⟨u, hu⟩ := hg y hpy j
        have hu_lt : k₂ * N + u.val < (k₂ + (m - k₁)) * N := by
          rw [Nat.add_mul]; exact Nat.add_lt_add_left u.isLt (k₂ * N)
        apply hz ⟨k₂ * N + u.val, hu_lt⟩
        dsimp only [comb]
        have hnot : ¬ (k₂ * N + u.val < k₂ * N) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, hu,
          Option.map_some, hzy]
  · exact hle

/-- **Positivity Witnessing (`Approx > 0 → ∃ x, P x` via `dWPHP`):**
From `DWPHPCoveringPrinciple` alone, `SurjLower P m k` with `0 < k` implies `∃ x, P x = true`. -/
theorem surjLower_witness_of_dwphp (D : DWPHPCoveringPrinciple)
    {N m k : Nat} (hN : 0 < N) (hm : 0 < m) (hk : 0 < k) {P : Fin N → Bool}
    (hlo : SurjLower P m k) : ∃ x : Fin N, P x = true := by
  let p : Fin N → Bool := fun x => P x
  cases hf : (List.finRange N).find? p with
  | some x => exact ⟨x, List.find?_some hf⟩
  | none =>
      exfalso
      rcases hlo with ⟨hk_le, g, hg⟩
      have hsub_lt : m - k < m := by omega
      have hmul_lt : (m - k) * N < N * m := by
        rw [Nat.mul_comm N m]
        exact Nat.mul_lt_mul_of_pos_right hsub_lt hN
      let F : Fin ((m - k) * N) → Option (Fin (N * m)) := fun u =>
        (g u).map (fun q => finPair q.1 q.2)
      obtain ⟨z, hz⟩ := D.no_surj_lt hmul_lt F
      let y := finFst hm z
      let j := finSnd hm z
      have hpy : P y = false := by
        have hnone := List.find?_eq_none.mp hf y (List.mem_finRange y)
        cases h : P y with
        | false => rfl
        | true => exact absurd h hnone
      obtain ⟨u, hu⟩ := hg y hpy j
      apply hz u
      dsimp only [F]
      rw [hu]
      simp only [Option.map_some]
      exact congrArg some (finPair_finFst_finSnd hm z)

/-- Monotonicity of `SurjUpper` and `SurjLower`. -/
theorem surjUpper_mono {N m k : Nat} {P Q : Fin N → Bool}
    (hPQ : ∀ x, P x = true → Q x = true) (hQ : SurjUpper Q m k) : SurjUpper P m k := by
  rcases hQ with ⟨f, hf⟩
  exact ⟨f, fun y hy j => hf y (hPQ y hy) j⟩

/-- Monotonicity of `SurjLower`: if `P` implies `Q` pointwise, any covering lower bound for `P` transfers to `Q`. -/
theorem surjLower_mono {N m k : Nat} {P Q : Fin N → Bool}
    (hPQ : ∀ x, P x = true → Q x = true) (hP : SurjLower P m k) : SurjLower Q m k := by
  rcases hP with ⟨hk, g, hg⟩
  refine ⟨hk, g, fun y hqy j => hg y ?_ j⟩
  cases hpy : P y with
  | false => rfl
  | true => rw [hPQ y hpy] at hqy; cases hqy

/-- **Union Bound (`SurjUpper (P || Q) m (k₁ + k₂)`):** constructive map pasting. -/
theorem surjUpper_or_add {N m k₁ k₂ : Nat} {P Q : Fin N → Bool}
    (h1 : SurjUpper P m k₁) (h2 : SurjUpper Q m k₂) :
    SurjUpper (fun x => P x || Q x) m (k₁ + k₂) := by
  rcases h1 with ⟨f₁, hf₁⟩
  rcases h2 with ⟨f₂, hf₂⟩
  refine ⟨fun u =>
    if hu : u.val < k₁ * N then f₁ ⟨u.val, hu⟩
    else
      have hu_tot : u.val < k₁ * N + k₂ * N := Nat.lt_of_lt_of_eq u.isLt (Nat.add_mul k₁ k₂ N)
      f₂ ⟨u.val - k₁ * N, by omega⟩,
    fun y hy j => ?_⟩
  rcases Bool.or_eq_true_iff.mp hy with hp | hq
  · obtain ⟨u, hu⟩ := hf₁ y hp j
    have hu_lt : u.val < (k₁ + k₂) * N := by
      rw [Nat.add_mul]; exact Nat.lt_of_lt_of_le u.isLt (Nat.le_add_right _ _)
    refine ⟨⟨u.val, hu_lt⟩, ?_⟩
    simp only [u.isLt, ↓reduceDIte, Fin.eta, hu]
  · obtain ⟨u, hu⟩ := hf₂ y hq j
    have hnot : ¬ (k₁ * N + u.val < k₁ * N) := by omega
    have hu_lt : k₁ * N + u.val < (k₁ + k₂) * N := by
      rw [Nat.add_mul]; exact Nat.add_lt_add_left u.isLt _
    refine ⟨⟨k₁ * N + u.val, hu_lt⟩, ?_⟩
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, hu]

/-- **Complementation (`SurjLower (!P) m (m - k) ↔ SurjUpper P m k`):** exact for `k ≤ m`. -/
theorem surjLower_not_iff_surjUpper {N m k : Nat} (hk : k ≤ m) (P : Fin N → Bool) :
    SurjLower (fun x => !P x) m (m - k) ↔ SurjUpper P m k := by
  have hsub : (m - (m - k)) * N = k * N := by rw [Nat.sub_sub_self hk]
  constructor
  · rintro ⟨_, g, hg⟩
    refine ⟨fun u => g ⟨u.val, Nat.lt_of_lt_of_eq u.isLt hsub.symm⟩, fun y hpy j => ?_⟩
    obtain ⟨u, hu⟩ := hg y (by dsimp only; rw [hpy]; rfl) j
    exact ⟨⟨u.val, Nat.lt_of_lt_of_eq u.isLt hsub⟩, by simpa only [Fin.eta] using hu⟩
  · rintro ⟨f, hf⟩
    refine ⟨Nat.sub_le m k, fun u => f ⟨u.val, Nat.lt_of_lt_of_eq u.isLt hsub⟩, fun y hny j => ?_⟩
    have hpy : P y = true := by cases h : P y <;> first | rfl | (dsimp only at hny; rw [h] at hny; cases hny)
    obtain ⟨u, hu⟩ := hf y hpy j
    exact ⟨⟨u.val, Nat.lt_of_lt_of_eq u.isLt hsub.symm⟩, by simpa only [Fin.eta] using hu⟩

private theorem bool_ite_lt_two (b : Bool) : (if b then 1 else 0) < 2 := by
  cases b <;> first | exact Nat.zero_lt_two | exact Nat.one_lt_two

/-- **Disjoint Additivity Lower Bound via `dWPHP`:**
For disjoint `P` and `Q`, if `SurjLower P m k₁`, `SurjLower Q m k₂`, and `SurjUpper (P || Q) m hi`,
then `DWPHPCoveringPrinciple` forces `k₁ + k₂ ≤ hi`. -/
theorem surjLower_disjoint_add_le_of_dwphp (D : DWPHPCoveringPrinciple)
    {N m k₁ k₂ hi : Nat} (hN : 0 < N) (hm : 0 < m) {P Q : Fin N → Bool}
    (hdisj : ∀ x, Bool.not (P x && Q x) = true)
    (h1 : SurjLower P m k₁) (h2 : SurjLower Q m k₂)
    (hhi : SurjUpper (fun x => P x || Q x) m hi) : k₁ + k₂ ≤ hi := by
  rcases Nat.lt_or_ge hi (k₁ + k₂) with hgt | hle
  · exfalso
    rcases h1 with ⟨hk₁, g₁, hg₁⟩
    rcases h2 with ⟨hk₂, g₂, hg₂⟩
    rcases hhi with ⟨f, hf⟩
    let a1 := m - k₁
    let a2 := m - k₂
    have hsum_lt : a1 + a2 + hi < 2 * m := by dsimp only [a1, a2]; omega
    have hmul_lt : (a1 + a2 + hi) * N < 2 * (N * m) := by
      have h2m : 2 * (N * m) = (2 * m) * N := by rw [Nat.mul_comm N m, ← Nat.mul_assoc]
      rw [h2m]; exact Nat.mul_lt_mul_of_pos_right hsum_lt hN
    let h2Nm : 0 < N * m := Nat.mul_pos hN hm
    let tagPair : Fin N × Fin m → Bool → Fin (2 * (N * m)) := fun p b =>
      finPair ⟨if b then 1 else 0, bool_ite_lt_two b⟩ (finPair p.1 p.2)
    let comb : Fin ((a1 + a2 + hi) * N) → Option (Fin (2 * (N * m))) := fun u =>
      if hA : u.val < a1 * N then
        (g₁ ⟨u.val, hA⟩).map (fun p => tagPair p false)
      else if hB : u.val < a1 * N + a2 * N then
        (g₂ ⟨u.val - a1 * N, by have hB' : u.val < a1 * N + (m - k₂) * N := hB; omega⟩).map
          (fun p => tagPair p true)
      else
        have hu_tot : u.val < a1 * N + a2 * N + hi * N := by
          have h0 := u.isLt; simp only [Nat.add_mul] at h0; exact h0
        (f ⟨u.val - (a1 * N + a2 * N), by omega⟩).map
          (fun p => tagPair p (if P p.1 then false else true))
    obtain ⟨z, hz⟩ := D.no_surj_lt hmul_lt comb
    let bitFin := finFst h2Nm z
    let inner := finSnd h2Nm z
    let y := finFst hm inner
    let j := finSnd hm inner
    have hz_eq : ∀ b : Bool, bitFin.val = (if b then 1 else 0) → tagPair (y, j) b = z := by
      intro b hb
      dsimp only [tagPair]
      rw [show (⟨if b then 1 else 0, bool_ite_lt_two b⟩ : Fin 2) = bitFin from Fin.ext hb.symm,
        finPair_finFst_finSnd hm inner]
      exact finPair_finFst_finSnd h2Nm z
    rcases Nat.eq_zero_or_pos bitFin.val with h0 | hpos
    · cases hpy : P y with
      | false =>
          obtain ⟨u, hu⟩ := hg₁ y hpy j
          have hu_a1 : u.val < a1 * N := u.isLt
          have hu_lt : u.val < (a1 + a2 + hi) * N := by
            rw [Nat.add_mul, Nat.add_mul]; omega
          apply hz ⟨u.val, hu_lt⟩
          dsimp only [comb]
          simp only [hu_a1, ↓reduceDIte, Fin.eta, hu, Option.map_some]
          exact congrArg some (hz_eq false h0)
      | true =>
          obtain ⟨u, hu⟩ := hf y (by simp only [hpy, Bool.true_or]) j
          have hu_lt : a1 * N + a2 * N + u.val < (a1 + a2 + hi) * N := by
            rw [Nat.add_mul, Nat.add_mul]; omega
          apply hz ⟨a1 * N + a2 * N + u.val, hu_lt⟩
          dsimp only [comb]
          have hnot1 : ¬ (a1 * N + a2 * N + u.val < a1 * N) := by omega
          have hnot2 : ¬ (a1 * N + a2 * N + u.val < a1 * N + a2 * N) := by omega
          simp only [hnot1, hnot2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, hu,
            Option.map_some, hpy, ↓reduceIte]
          exact congrArg some (hz_eq false h0)
    · have h1b : bitFin.val = 1 := by have := bitFin.isLt; omega
      cases hqy : Q y with
      | false =>
          obtain ⟨u, hu⟩ := hg₂ y hqy j
          have hu_a2 : u.val < a2 * N := u.isLt
          have hu_lt : a1 * N + u.val < (a1 + a2 + hi) * N := by
            rw [Nat.add_mul, Nat.add_mul]; omega
          apply hz ⟨a1 * N + u.val, hu_lt⟩
          dsimp only [comb]
          have hnot1 : ¬ (a1 * N + u.val < a1 * N) := by omega
          have hlt2 : a1 * N + u.val < a1 * N + a2 * N := Nat.add_lt_add_left hu_a2 _
          simp only [hnot1, hlt2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, hu,
            Option.map_some]
          exact congrArg some (hz_eq true h1b)
      | true =>
          have hpy : P y = false := by
            have hd := hdisj y
            cases hp : P y with
            | false => rfl
            | true => simp only [hp, hqy, Bool.and_true, Bool.not_true] at hd; cases hd
          obtain ⟨u, hu⟩ := hf y (by simp only [hqy, Bool.or_true]) j
          have hu_lt : a1 * N + a2 * N + u.val < (a1 + a2 + hi) * N := by
            rw [Nat.add_mul, Nat.add_mul]; omega
          apply hz ⟨a1 * N + a2 * N + u.val, hu_lt⟩
          dsimp only [comb]
          have hnot1 : ¬ (a1 * N + a2 * N + u.val < a1 * N) := by omega
          have hnot2 : ¬ (a1 * N + a2 * N + u.val < a1 * N + a2 * N) := by omega
          simp only [hnot1, hnot2, ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta, hu,
            Option.map_some, hpy, Bool.false_eq_true, ↓reduceIte]
          exact congrArg some (hz_eq true h1b)
  · exact hle

/-- **Fubini Product Lower Bound (Choice-Free):** uniform slice lower bounds lift to product coverings. -/
theorem surjLower_prod {N₁ N₂ m k : Nat} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂)
    {P : Fin N₁ → Fin N₂ → Bool}
    (hslices : ∀ x : Fin N₁, SurjLower (P x) m k) :
    SurjLower (fun z : Fin (N₁ * N₂) => P (finFst hN₂ z) (finSnd hN₂ z)) m k := by
  have hk_le : k ≤ m := (hslices ⟨0, hN₁⟩).1
  have hmaps : ∀ x : Fin N₁, ∃ g : Fin ((m - k) * N₂) → Option (Fin N₂ × Fin m),
      ∀ y : Fin N₂, P x y = false → ∀ j : Fin m, ∃ u, g u = some (y, j) := fun x =>
    (hslices x).2
  obtain ⟨G, hG⟩ := fin_forall_exists_cf hmaps
  refine ⟨hk_le, ?_⟩
  rcases Nat.eq_zero_or_pos (m - k) with hm_eq | hmk_pos
  · have hm_lt_zero : (m - k) * (N₁ * N₂) = 0 := by rw [hm_eq, Nat.zero_mul]
    have hzero : (m - k) * N₂ = 0 := by rw [hm_eq, Nat.zero_mul]
    refine ⟨fun u => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq u.isLt hm_lt_zero)),
      fun z hz j => ?_⟩
    exfalso
    obtain ⟨u, _⟩ := hG (finFst hN₂ z) (finSnd hN₂ z) hz j
    exact Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq u.isLt hzero)
  · have hstep_pos : 0 < (m - k) * N₂ := Nat.mul_pos hmk_pos hN₂
    let F : Fin ((m - k) * (N₁ * N₂)) → Option (Fin (N₁ * N₂) × Fin m) := fun w =>
      let w' : Fin (N₁ * ((m - k) * N₂)) :=
        ⟨w.val, Nat.lt_of_lt_of_eq w.isLt (Nat.mul_left_comm (m - k) N₁ N₂)⟩
      let x := finFst hstep_pos w'
      let u := finSnd hstep_pos w'
      (G x u).map (fun p => (finPair x p.1, p.2))
    refine ⟨F, fun z hz j => ?_⟩
    obtain ⟨u, hu⟩ := hG (finFst hN₂ z) (finSnd hN₂ z) hz j
    let p₀ := finPair (finFst hN₂ z) u
    let w : Fin ((m - k) * (N₁ * N₂)) :=
      ⟨p₀.val, Nat.lt_of_lt_of_eq p₀.isLt (Nat.mul_left_comm N₁ (m - k) N₂)⟩
    refine ⟨w, ?_⟩
    dsimp only [F]
    have hw_eq : (⟨w.val, Nat.lt_of_lt_of_eq w.isLt (Nat.mul_left_comm (m - k) N₁ N₂)⟩ :
        Fin (N₁ * ((m - k) * N₂))) = p₀ := Fin.ext rfl
    rw [hw_eq]
    dsimp only [p₀]
    rw [finFst_finPair, finSnd_finPair, hu, Option.map_some, finPair_finFst_finSnd]

/-- **Fubini Product Upper Bound (Choice-Free):** uniform slice upper bounds lift to product coverings. -/
theorem surjUpper_prod {N₁ N₂ m k : Nat} (hN₂ : 0 < N₂)
    {P : Fin N₁ → Fin N₂ → Bool}
    (hslices : ∀ x : Fin N₁, SurjUpper (P x) m k) :
    SurjUpper (fun z : Fin (N₁ * N₂) => P (finFst hN₂ z) (finSnd hN₂ z)) m k := by
  obtain ⟨F₀, hF₀⟩ := fin_forall_exists_cf hslices
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · have hzero1 : 0 * (N₁ * N₂) = 0 := Nat.zero_mul _
    have hzero2 : 0 * N₂ = 0 := Nat.zero_mul _
    refine ⟨fun u => False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq u.isLt hzero1)),
      fun z hz j => ?_⟩
    obtain ⟨u, _⟩ := hF₀ (finFst hN₂ z) (finSnd hN₂ z) hz j
    exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq u.isLt hzero2))
  · have hstep_pos : 0 < k * N₂ := Nat.mul_pos hk_pos hN₂
    let F : Fin (k * (N₁ * N₂)) → Option (Fin (N₁ * N₂) × Fin m) := fun w =>
      let w' : Fin (N₁ * (k * N₂)) :=
        ⟨w.val, Nat.lt_of_lt_of_eq w.isLt (Nat.mul_left_comm k N₁ N₂)⟩
      let x := finFst hstep_pos w'
      let u := finSnd hstep_pos w'
      (F₀ x u).map (fun p => (finPair x p.1, p.2))
    refine ⟨F, fun z hz j => ?_⟩
    obtain ⟨u, hu⟩ := hF₀ (finFst hN₂ z) (finSnd hN₂ z) hz j
    let p₀ := finPair (finFst hN₂ z) u
    let w : Fin (k * (N₁ * N₂)) :=
      ⟨p₀.val, Nat.lt_of_lt_of_eq p₀.isLt (Nat.mul_left_comm N₁ k N₂)⟩
    refine ⟨w, ?_⟩
    dsimp only [F]
    have hw_eq : (⟨w.val, Nat.lt_of_lt_of_eq w.isLt (Nat.mul_left_comm k N₁ N₂)⟩ :
        Fin (N₁ * (k * N₂))) = p₀ := Fin.ext rfl
    rw [hw_eq]
    dsimp only [p₀]
    rw [finFst_finPair, finSnd_finPair, hu, Option.map_some, finPair_finFst_finSnd]

/-- **Fubini Markov Slice Principle via `dWPHP`:**
If `SurjLower (prod P) m lo` and `u < lo`, not every slice `x` can satisfy `SurjUpper (P x) m u`. -/
theorem surjLower_prod_markov_of_dwphp (D : DWPHPCoveringPrinciple)
    {N₁ N₂ m lo u : Nat} (hN₁ : 0 < N₁) (hN₂ : 0 < N₂) (hm : 0 < m)
    {P : Fin N₁ → Fin N₂ → Bool}
    (hlo : SurjLower (fun z : Fin (N₁ * N₂) => P (finFst hN₂ z) (finSnd hN₂ z)) m lo)
    (hlt : u < lo) :
    ¬ (∀ x : Fin N₁, SurjUpper (P x) m u) := by
  intro hall
  have hhi := surjUpper_prod hN₂ hall
  have hle := surjLower_le_surjUpper_of_dwphp D (Nat.mul_pos hN₁ hN₂) hm hlo hhi
  omega

/-- Helper: constructive index lookup in a list of pairs `(Fin N × Fin m)`. -/
private def listFindIndex {α : Type} [DecidableEq α] (a : α) : List α → Nat
  | [] => 0
  | x :: xs => if x = a then 0 else listFindIndex a xs + 1

private theorem listFindIndex_lt {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → listFindIndex a l < l.length
  | [], ha => nomatch ha
  | x :: xs, ha => by
      dsimp only [listFindIndex]
      split_ifs with heq
      · simp only [List.length_cons]; omega
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact absurd rfl heq
        · simp only [List.length_cons]; exact Nat.succ_lt_succ (listFindIndex_lt ha')

private theorem listGetElem?_listFindIndex {α : Type} [DecidableEq α] {a : α} :
    ∀ {l : List α}, a ∈ l → l[listFindIndex a l]? = some a
  | [], ha => nomatch ha
  | x :: xs, ha => by
      dsimp only [listFindIndex]
      split_ifs with heq
      · subst heq; rfl
      · rcases List.mem_cons.mp ha with rfl | ha'
        · exact absurd rfl heq
        · exact listGetElem?_listFindIndex ha'

private theorem flatMap_finRange_length {N m : Nat} (l : List (Fin N)) :
    (l.flatMap (fun y => (List.finRange m).map (fun j => (y, j)))).length = l.length * m := by
  induction l with
  | nil => exact (Nat.zero_mul m).symm
  | cons y ys ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_finRange,
        List.length_cons, Nat.succ_mul, ih, Nat.add_comm]

/-- **Constructive `1 / m`-Tight Covering Existence (`[propext, Quot.sound]`):**
Every finite predicate `P : Fin N → Bool` (`0 < N`, `0 < m`) admits explicit `SurjLower` and
`SurjUpper` witnesses at `k = (countPred P * m) / N` and `k + 1`. -/
theorem finite_surj_approx_exists {N m : Nat} (hN : 0 < N) (_hm : 0 < m) (P : Fin N → Bool) :
    ∃ k : Nat, k ≤ m ∧ SurjLower P m k ∧ SurjUpper P m (k + 1) := by
  let c := countPred P
  let k := (c * m) / N
  have hc_le : c ≤ N := countPred_le P
  have hk_le : k ≤ m := by
    dsimp only [k]
    apply Nat.div_le_of_le_mul
    have h1 : c * m ≤ N * m := Nat.mul_le_mul_right m hc_le
    exact h1
  have hcm_lt : c * m < (k + 1) * N := by
    have hdm := Nat.div_add_mod (c * m) N
    have hmod := Nat.mod_lt (c * m) hN
    change N * k + (c * m) % N = c * m at hdm
    rw [Nat.mul_comm N k] at hdm
    rw [Nat.succ_mul]
    omega
  have hneg_le : (N - c) * m ≤ (m - k) * N := by
    have hkn : k * N ≤ c * m := by
      have hdm := Nat.div_add_mod (c * m) N
      change N * k + (c * m) % N = c * m at hdm
      rw [Nat.mul_comm k N]
      omega
    have h1 : (N - c) * m + c * m = N * m := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hc_le]
    have h2 : (m - k) * N + k * N = m * N := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hk_le]
    rw [Nat.mul_comm m N] at h2
    omega
  let posList : List (Fin N × Fin m) :=
    ((List.finRange N).filter (fun y => P y)).flatMap
      (fun y => (List.finRange m).map (fun j => (y, j)))
  let negList : List (Fin N × Fin m) :=
    ((List.finRange N).filter (fun y => !P y)).flatMap
      (fun y => (List.finRange m).map (fun j => (y, j)))
  have hpos_len : posList.length = c * m := flatMap_finRange_length _
  have hneg_len : negList.length = (N - c) * m := by
    rw [flatMap_finRange_length]
    have hadd := countPred_add_not P
    change c + countPred (fun x => !P x) = N at hadd
    have hsub : countPred (fun x => !P x) = N - c := by omega
    change countPred (fun x => !P x) * m = (N - c) * m
    rw [hsub]
  refine ⟨k, hk_le, ⟨hk_le, fun u => negList[u.val]?, fun y hpy j => ?_⟩,
      ⟨fun u => posList[u.val]?, fun y hpy j => ?_⟩⟩
  · have hy_mem : (y, j) ∈ negList := by
      rw [List.mem_flatMap]
      refine ⟨y, List.mem_filter.mpr ⟨List.mem_finRange y, by rw [hpy]; rfl⟩,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    have hidx_lt : listFindIndex (y, j) negList < (m - k) * N :=
      Nat.lt_of_lt_of_le (listFindIndex_lt hy_mem) (hneg_len ▸ hneg_le)
    exact ⟨⟨listFindIndex (y, j) negList, hidx_lt⟩, listGetElem?_listFindIndex hy_mem⟩
  · have hy_mem : (y, j) ∈ posList := by
      rw [List.mem_flatMap]
      refine ⟨y, List.mem_filter.mpr ⟨List.mem_finRange y, hpy⟩,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    have hidx_lt : listFindIndex (y, j) posList < (k + 1) * N :=
      Nat.lt_trans (listFindIndex_lt hy_mem) (hpos_len ▸ hcm_lt)
    exact ⟨⟨listFindIndex (y, j) posList, hidx_lt⟩, listGetElem?_listFindIndex hy_mem⟩

/-- **`I13a` Constructive Bundle (`apx1_axioms_derivable_in_dwphp`, `[propext, Quot.sound]`):**
From `DWPHPCoveringPrinciple` (`dWPHP`) alone, ALL approximate-counting axioms of `APX_1` hold on
`SurjLower` / `SurjUpper`:
1. Normalization (`0`, `1`);
2. Consistency (`SurjLower P m k₁ → SurjUpper P m k₂ → k₁ ≤ k₂`);
3. Monotonicity;
4. Union bound (`SurjUpper (P || Q) m (k₁ + k₂)`);
5. Disjoint additivity (`k₁ + k₂ ≤ hi`);
6. Exact complementation (`SurjLower (!P) m (m - k) ↔ SurjUpper P m k`);
7. Fubini product averaging & Markov slice witnessing;
8. Positivity witnessing (`0 < k → SurjLower P m k → ∃ x, P x = true`);
9. Constructive `1 / m`-tight existence (`finite_surj_approx_exists`). -/
theorem apx1_axioms_derivable_in_dwphp (D : DWPHPCoveringPrinciple) :
    (∀ N m : Nat, SurjUpper (fun _ : Fin N => false) m 0 ∧
      SurjLower (fun _ : Fin N => true) m m) ∧
    (∀ {N m k₁ k₂ : Nat} (_ : 0 < N) (_ : 0 < m) (P : Fin N → Bool),
      SurjLower P m k₁ → SurjUpper P m k₂ → k₁ ≤ k₂) ∧
    (∀ {N m k : Nat} (P Q : Fin N → Bool), (∀ x, P x = true → Q x = true) →
      SurjLower P m k → SurjLower Q m k) ∧
    (∀ {N m k₁ k₂ : Nat} (P Q : Fin N → Bool),
      SurjUpper P m k₁ → SurjUpper Q m k₂ → SurjUpper (fun x => P x || Q x) m (k₁ + k₂)) ∧
    (∀ {N m k₁ k₂ hi : Nat} (_ : 0 < N) (_ : 0 < m) (P Q : Fin N → Bool),
      (∀ x, Bool.not (P x && Q x) = true) →
      SurjLower P m k₁ → SurjLower Q m k₂ → SurjUpper (fun x => P x || Q x) m hi →
      k₁ + k₂ ≤ hi) ∧
    (∀ {N m k : Nat} (_ : k ≤ m) (P : Fin N → Bool),
      SurjLower (fun x => !P x) m (m - k) ↔ SurjUpper P m k) ∧
    (∀ {N₁ N₂ m lo u : Nat} (_ : 0 < N₁) (_ : 0 < N₂) (_ : 0 < m)
      (P : Fin N₁ → Fin N₂ → Bool),
      SurjLower (fun z : Fin (N₁ * N₂) => P (finFst ‹0 < N₂› z) (finSnd ‹0 < N₂› z)) m lo →
      u < lo → ¬ (∀ x : Fin N₁, SurjUpper (P x) m u)) ∧
    (∀ {N m k : Nat} (_ : 0 < N) (_ : 0 < m) (_ : 0 < k) (P : Fin N → Bool),
      SurjLower P m k → ∃ x : Fin N, P x = true) ∧
    (∀ {N m : Nat} (_ : 0 < N) (_ : 0 < m) (P : Fin N → Bool),
      ∃ k : Nat, k ≤ m ∧ SurjLower P m k ∧ SurjUpper P m (k + 1)) :=
  ⟨fun N m => ⟨(surj_normalization N m).1, (surj_normalization N m).2.2.2⟩,
   fun hN hm _ hlo hhi => surjLower_le_surjUpper_of_dwphp D hN hm hlo hhi,
   fun _ _ hPQ hP => surjLower_mono hPQ hP,
   fun _ _ h1 h2 => surjUpper_or_add h1 h2,
   fun hN hm _ _ hdisj h1 h2 hhi => surjLower_disjoint_add_le_of_dwphp D hN hm hdisj h1 h2 hhi,
   fun hk P => surjLower_not_iff_surjUpper hk P,
   fun hN₁ hN₂ hm _ hlo hlt => surjLower_prod_markov_of_dwphp D hN₁ hN₂ hm hlo hlt,
   fun hN hm hk _ hlo => surjLower_witness_of_dwphp D hN hm hk hlo,
   fun hN hm P => finite_surj_approx_exists hN hm P⟩

/-- Concrete approximate-counting verification on finite Boolean predicates:
if `countPred P * m ≥ k * N` (equivalently `countPred P / N ≥ k / m`), `SurjLower P m k` holds
explicitly; if `countPred P * m ≤ k * N`, `SurjUpper P m k` holds explicitly. -/
theorem concrete_approx_bounds_of_countPred {N m k : Nat} (_hN : 0 < N) (_hm : 0 < m)
    (P : Fin N → Bool) :
    (k * N ≤ countPred P * m → k ≤ m → SurjLower P m k) ∧
    (countPred P * m ≤ k * N → SurjUpper P m k) := by
  constructor
  · intro hmul hk_le
    let c := countPred P
    have hc_le : c ≤ N := countPred_le P
    have hneg_le : (N - c) * m ≤ (m - k) * N := by
      have h1 : (N - c) * m + c * m = N * m := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hc_le]
      have h2 : (m - k) * N + k * N = m * N := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hk_le]
      rw [Nat.mul_comm m N] at h2
      change k * N ≤ c * m at hmul
      omega
    let negList : List (Fin N × Fin m) :=
      ((List.finRange N).filter (fun y => !P y)).flatMap
        (fun y => (List.finRange m).map (fun j => (y, j)))
    have hneg_len : negList.length = (N - c) * m := by
      rw [flatMap_finRange_length]
      have hadd := countPred_add_not P
      change c + countPred (fun x => !P x) = N at hadd
      have hsub : countPred (fun x => !P x) = N - c := by omega
      change countPred (fun x => !P x) * m = (N - c) * m
      rw [hsub]
    refine ⟨hk_le, fun u => negList[u.val]?, fun y hpy j => ?_⟩
    have hy_mem : (y, j) ∈ negList := by
      rw [List.mem_flatMap]
      refine ⟨y, List.mem_filter.mpr ⟨List.mem_finRange y, by rw [hpy]; rfl⟩,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    have hidx_lt : listFindIndex (y, j) negList < (m - k) * N :=
      Nat.lt_of_lt_of_le (listFindIndex_lt hy_mem) (hneg_len ▸ hneg_le)
    exact ⟨⟨listFindIndex (y, j) negList, hidx_lt⟩, listGetElem?_listFindIndex hy_mem⟩
  · intro hmul
    let posList : List (Fin N × Fin m) :=
      ((List.finRange N).filter (fun y => P y)).flatMap
        (fun y => (List.finRange m).map (fun j => (y, j)))
    have hpos_len : posList.length = countPred P * m := flatMap_finRange_length _
    refine ⟨fun u => posList[u.val]?, fun y hpy j => ?_⟩
    have hy_mem : (y, j) ∈ posList := by
      rw [List.mem_flatMap]
      refine ⟨y, List.mem_filter.mpr ⟨List.mem_finRange y, hpy⟩,
        List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    have hidx_lt : listFindIndex (y, j) posList < k * N :=
      Nat.lt_of_lt_of_le (listFindIndex_lt hy_mem) (hpos_len ▸ hmul)
    exact ⟨⟨listFindIndex (y, j) posList, hidx_lt⟩, listGetElem?_listFindIndex hy_mem⟩


/-! ## Section 3 (`I13a` Formal Calculi): `PV_1`, `APX_1`, `APC_1` & `APX_1 ⊆ APC_1` (`[propext, Quot.sound]`) -/

/-- Two-sorted oracle combinatorial vocabulary (`Small` ~ `{0,1}^n`, `Large` ~ `{0,1}^{n+1}`). -/
inductive SortTy : Type
  | small : SortTy
  | large : SortTy
  deriving DecidableEq, Repr

/-- Typed de Bruijn variable membership in context `ctx`. -/
inductive Member : SortTy → List SortTy → Type
  | here {s : SortTy} {ctx : List SortTy} : Member s (s :: ctx)
  | there {s t : SortTy} {ctx : List SortTy} : Member s ctx → Member s (t :: ctx)

/-- Context renaming (`Ren ctx₁ ctx₂`). -/
abbrev Ren (ctx₁ ctx₂ : List SortTy) := ∀ {s : SortTy}, Member s ctx₁ → Member s ctx₂

/-- Identity variable renaming on sort context `ctx`. -/
def Ren.id {ctx : List SortTy} : Ren ctx ctx := fun m => m

/-- Lifts a renaming `r` under a single bound variable of sort `u`. -/
def Ren.lift {ctx₁ ctx₂ : List SortTy} (r : Ren ctx₁ ctx₂) {u : SortTy} :
    Ren (u :: ctx₁) (u :: ctx₂)
  | _, .here => .here
  | _, .there m => .there (r m)

/-- Relativized oracle terms (`f : Small → Large`, `g : Large → Small`, `Large ≃ Small × Bool`). -/
inductive RelTerm (ctx : List SortTy) : SortTy → Type
  | var {s : SortTy} : Member s ctx → RelTerm ctx s
  | fApp : RelTerm ctx .small → RelTerm ctx .large
  | gApp : RelTerm ctx .large → RelTerm ctx .small
  | in0 : RelTerm ctx .small → RelTerm ctx .large
  | in1 : RelTerm ctx .small → RelTerm ctx .large
  | fst : RelTerm ctx .large → RelTerm ctx .small

/-- Applies variable renaming `r` structurally to a two-sorted relational term `RelTerm`. -/
def renameT {ctx₁ ctx₂ : List SortTy} (r : Ren ctx₁ ctx₂) :
    ∀ {s : SortTy}, RelTerm ctx₁ s → RelTerm ctx₂ s
  | _, .var m => .var (r m)
  | _, .fApp t => .fApp (renameT r t)
  | _, .gApp t => .gApp (renameT r t)
  | _, .in0 t => .in0 (renameT r t)
  | _, .in1 t => .in1 (renameT r t)
  | _, .fst t => .fst (renameT r t)

/-- Weakens a term `t` by shifting its free de Bruijn indices under a fresh variable of sort `u`. -/
abbrev weakenT {ctx : List SortTy} {u s : SortTy} (t : RelTerm ctx s) : RelTerm (u :: ctx) s :=
  renameT Member.there t

/-- Well-sorted simultaneous substitution mapping variables in `ctx₁` to terms in `ctx₂`. -/
abbrev Subst (ctx₁ ctx₂ : List SortTy) := ∀ {s : SortTy}, Member s ctx₁ → RelTerm ctx₂ s

/-- Lifts a simultaneous substitution `σ` under a single binder of sort `u`. -/
def Subst.lift {ctx₁ ctx₂ : List SortTy} (σ : Subst ctx₁ ctx₂) {u : SortTy} :
    Subst (u :: ctx₁) (u :: ctx₂)
  | _, .here => .var .here
  | _, .there m => weakenT (σ m)

/-- Applies simultaneous substitution `σ` to a two-sorted term `RelTerm`. -/
def substT {ctx₁ ctx₂ : List SortTy} (σ : Subst ctx₁ ctx₂) :
    ∀ {s : SortTy}, RelTerm ctx₁ s → RelTerm ctx₂ s
  | _, .var m => σ m
  | _, .fApp t => .fApp (substT σ t)
  | _, .gApp t => .gApp (substT σ t)
  | _, .in0 t => .in0 (substT σ t)
  | _, .in1 t => .in1 (substT σ t)
  | _, .fst t => .fst (substT σ t)

/-- Single-variable substitution replacing the head variable `.here` with `t` and leaving all outer variables fixed. -/
def substOne {ctx : List SortTy} {u : SortTy} (t : RelTerm ctx u) : Subst (u :: ctx) ctx
  | _, .here => t
  | _, .there m => .var m

/-- Substitutes term `t` for the head variable in term `e`. -/
abbrev substOneT {ctx : List SortTy} {u s : SortTy} (t : RelTerm ctx u) (e : RelTerm (u :: ctx) s) :
    RelTerm ctx s :=
  substT (substOne t) e

/-- Quantifier-free bounded (`PV_1(α)`-computable / `Bool`-valued) oracle formulas. -/
inductive QFRelFormula (ctx : List SortTy) : Type
  | bot : QFRelFormula ctx
  | top : QFRelFormula ctx
  | eqS : RelTerm ctx .small → RelTerm ctx .small → QFRelFormula ctx
  | eqL : RelTerm ctx .large → RelTerm ctx .large → QFRelFormula ctx
  | isRight : RelTerm ctx .large → QFRelFormula ctx
  | predS : Nat → RelTerm ctx .small → QFRelFormula ctx
  | predL : Nat → RelTerm ctx .large → QFRelFormula ctx
  | neg : QFRelFormula ctx → QFRelFormula ctx
  | conj : QFRelFormula ctx → QFRelFormula ctx → QFRelFormula ctx
  | disj : QFRelFormula ctx → QFRelFormula ctx → QFRelFormula ctx
  | impl : QFRelFormula ctx → QFRelFormula ctx → QFRelFormula ctx

/-- Applies variable renaming `r` to a quantifier-free oracle formula `QFRelFormula`. -/
def renameQF {ctx₁ ctx₂ : List SortTy} (r : Ren ctx₁ ctx₂) :
    QFRelFormula ctx₁ → QFRelFormula ctx₂
  | .bot => .bot
  | .top => .top
  | .eqS a b => .eqS (renameT r a) (renameT r b)
  | .eqL a b => .eqL (renameT r a) (renameT r b)
  | .isRight t => .isRight (renameT r t)
  | .predS id t => .predS id (renameT r t)
  | .predL id t => .predL id (renameT r t)
  | .neg φ => .neg (renameQF r φ)
  | .conj φ ψ => .conj (renameQF r φ) (renameQF r ψ)
  | .disj φ ψ => .disj (renameQF r φ) (renameQF r ψ)
  | .impl φ ψ => .impl (renameQF r φ) (renameQF r ψ)

/-- Applies simultaneous substitution `σ` to a quantifier-free oracle formula `QFRelFormula`. -/
def substQF {ctx₁ ctx₂ : List SortTy} (σ : Subst ctx₁ ctx₂) :
    QFRelFormula ctx₁ → QFRelFormula ctx₂
  | .bot => .bot
  | .top => .top
  | .eqS a b => .eqS (substT σ a) (substT σ b)
  | .eqL a b => .eqL (substT σ a) (substT σ b)
  | .isRight t => .isRight (substT σ t)
  | .predS id t => .predS id (substT σ t)
  | .predL id t => .predL id (substT σ t)
  | .neg φ => .neg (substQF σ φ)
  | .conj φ ψ => .conj (substQF σ φ) (substQF σ ψ)
  | .disj φ ψ => .disj (substQF σ φ) (substQF σ ψ)
  | .impl φ ψ => .impl (substQF σ φ) (substQF σ ψ)

/-- Full bounded-arithmetic oracle formula language supporting quantifiers, `APX_1` approximate
counting (`approxGe*` / `approxLe*`), and `APC_1` Jeřábek `dWPHP`-covering witnesses (`surjGe*` /
`surjLe*`). -/
inductive RelFormula : List SortTy → Type
  | qf {ctx : List SortTy} : QFRelFormula ctx → RelFormula ctx
  | neg {ctx : List SortTy} : RelFormula ctx → RelFormula ctx
  | conj {ctx : List SortTy} : RelFormula ctx → RelFormula ctx → RelFormula ctx
  | disj {ctx : List SortTy} : RelFormula ctx → RelFormula ctx → RelFormula ctx
  | impl {ctx : List SortTy} : RelFormula ctx → RelFormula ctx → RelFormula ctx
  | allS {ctx : List SortTy} : RelFormula (.small :: ctx) → RelFormula ctx
  | exS {ctx : List SortTy} : RelFormula (.small :: ctx) → RelFormula ctx
  | allL {ctx : List SortTy} : RelFormula (.large :: ctx) → RelFormula ctx
  | exL {ctx : List SortTy} : RelFormula (.large :: ctx) → RelFormula ctx
  | approxGeS {ctx : List SortTy} : QFRelFormula (.small :: ctx) → Nat → Nat → RelFormula ctx
  | approxLeS {ctx : List SortTy} : QFRelFormula (.small :: ctx) → Nat → Nat → RelFormula ctx
  | approxGeL {ctx : List SortTy} : QFRelFormula (.large :: ctx) → Nat → Nat → RelFormula ctx
  | approxLeL {ctx : List SortTy} : QFRelFormula (.large :: ctx) → Nat → Nat → RelFormula ctx
  | approxGeSS {ctx : List SortTy} :
      QFRelFormula (.small :: .small :: ctx) → Nat → Nat → RelFormula ctx
  | approxLeSS {ctx : List SortTy} :
      QFRelFormula (.small :: .small :: ctx) → Nat → Nat → RelFormula ctx
  | surjGeS {ctx : List SortTy} : QFRelFormula (.small :: ctx) → Nat → Nat → RelFormula ctx
  | surjLeS {ctx : List SortTy} : QFRelFormula (.small :: ctx) → Nat → Nat → RelFormula ctx
  | surjGeL {ctx : List SortTy} : QFRelFormula (.large :: ctx) → Nat → Nat → RelFormula ctx
  | surjLeL {ctx : List SortTy} : QFRelFormula (.large :: ctx) → Nat → Nat → RelFormula ctx
  | surjGeSS {ctx : List SortTy} :
      QFRelFormula (.small :: .small :: ctx) → Nat → Nat → RelFormula ctx
  | surjLeSS {ctx : List SortTy} :
      QFRelFormula (.small :: .small :: ctx) → Nat → Nat → RelFormula ctx

/-- Applies variable renaming `r` structurally to a two-sorted formula `RelFormula`. -/
def renameF {ctx₁ ctx₂ : List SortTy} (r : Ren ctx₁ ctx₂) :
    RelFormula ctx₁ → RelFormula ctx₂
  | .qf q => .qf (renameQF r q)
  | .neg φ => .neg (renameF r φ)
  | .conj φ ψ => .conj (renameF r φ) (renameF r ψ)
  | .disj φ ψ => .disj (renameF r φ) (renameF r ψ)
  | .impl φ ψ => .impl (renameF r φ) (renameF r ψ)
  | .allS φ => .allS (renameF (Ren.lift r) φ)
  | .exS φ => .exS (renameF (Ren.lift r) φ)
  | .allL φ => .allL (renameF (Ren.lift r) φ)
  | .exL φ => .exL (renameF (Ren.lift r) φ)
  | .approxGeS q k m => .approxGeS (renameQF (Ren.lift r) q) k m
  | .approxLeS q k m => .approxLeS (renameQF (Ren.lift r) q) k m
  | .approxGeL q k m => .approxGeL (renameQF (Ren.lift r) q) k m
  | .approxLeL q k m => .approxLeL (renameQF (Ren.lift r) q) k m
  | .approxGeSS q k m => .approxGeSS (renameQF (Ren.lift (Ren.lift r)) q) k m
  | .approxLeSS q k m => .approxLeSS (renameQF (Ren.lift (Ren.lift r)) q) k m
  | .surjGeS q k m => .surjGeS (renameQF (Ren.lift r) q) k m
  | .surjLeS q k m => .surjLeS (renameQF (Ren.lift r) q) k m
  | .surjGeL q k m => .surjGeL (renameQF (Ren.lift r) q) k m
  | .surjLeL q k m => .surjLeL (renameQF (Ren.lift r) q) k m
  | .surjGeSS q k m => .surjGeSS (renameQF (Ren.lift (Ren.lift r)) q) k m
  | .surjLeSS q k m => .surjLeSS (renameQF (Ren.lift (Ren.lift r)) q) k m

/-- Weakens a formula `φ` by shifting its free variables under a fresh binder of sort `u`. -/
abbrev weakenF {ctx : List SortTy} {u : SortTy} (φ : RelFormula ctx) : RelFormula (u :: ctx) :=
  renameF Member.there φ

/-- Applies simultaneous substitution `σ` structurally to a two-sorted formula `RelFormula`. -/
def substF {ctx₁ ctx₂ : List SortTy} (σ : Subst ctx₁ ctx₂) :
    RelFormula ctx₁ → RelFormula ctx₂
  | .qf q => .qf (substQF σ q)
  | .neg φ => .neg (substF σ φ)
  | .conj φ ψ => .conj (substF σ φ) (substF σ ψ)
  | .disj φ ψ => .disj (substF σ φ) (substF σ ψ)
  | .impl φ ψ => .impl (substF σ φ) (substF σ ψ)
  | .allS φ => .allS (substF (Subst.lift σ) φ)
  | .exS φ => .exS (substF (Subst.lift σ) φ)
  | .allL φ => .allL (substF (Subst.lift σ) φ)
  | .exL φ => .exL (substF (Subst.lift σ) φ)
  | .approxGeS q k m => .approxGeS (substQF (Subst.lift σ) q) k m
  | .approxLeS q k m => .approxLeS (substQF (Subst.lift σ) q) k m
  | .approxGeL q k m => .approxGeL (substQF (Subst.lift σ) q) k m
  | .approxLeL q k m => .approxLeL (substQF (Subst.lift σ) q) k m
  | .approxGeSS q k m => .approxGeSS (substQF (Subst.lift (Subst.lift σ)) q) k m
  | .approxLeSS q k m => .approxLeSS (substQF (Subst.lift (Subst.lift σ)) q) k m
  | .surjGeS q k m => .surjGeS (substQF (Subst.lift σ) q) k m
  | .surjLeS q k m => .surjLeS (substQF (Subst.lift σ) q) k m
  | .surjGeL q k m => .surjGeL (substQF (Subst.lift σ) q) k m
  | .surjLeL q k m => .surjLeL (substQF (Subst.lift σ) q) k m
  | .surjGeSS q k m => .surjGeSS (substQF (Subst.lift (Subst.lift σ)) q) k m
  | .surjLeSS q k m => .surjLeSS (substQF (Subst.lift (Subst.lift σ)) q) k m

/-- Substitutes term `t` for the head variable in formula `φ`. -/
abbrev substOneF {ctx : List SortTy} {u : SortTy} (t : RelTerm ctx u) (φ : RelFormula (u :: ctx)) :
    RelFormula ctx :=
  substF (substOne t) φ

/-- Finite disjunction `⋁_{k < n} F k`. -/
def bigDisj (ctx : List SortTy) : Nat → (Nat → RelFormula ctx) → RelFormula ctx
  | 0, _ => .qf .bot
  | n + 1, F => .disj (F n) (bigDisj ctx n F)

/-- Compile `APX_1` approximate counting formulas into Jeřábek's `dWPHP` surjection witnesses,
leaving all quantifier-free, quantifier, and `rwPHP` / `dWPHP` sentences strictly unchanged. -/
def compileToAPC1 {ctx : List SortTy} : RelFormula ctx → RelFormula ctx
  | .qf q => .qf q
  | .neg φ => .neg (compileToAPC1 φ)
  | .conj φ ψ => .conj (compileToAPC1 φ) (compileToAPC1 ψ)
  | .disj φ ψ => .disj (compileToAPC1 φ) (compileToAPC1 ψ)
  | .impl φ ψ => .impl (compileToAPC1 φ) (compileToAPC1 ψ)
  | .allS φ => .allS (compileToAPC1 φ)
  | .exS φ => .exS (compileToAPC1 φ)
  | .allL φ => .allL (compileToAPC1 φ)
  | .exL φ => .exL (compileToAPC1 φ)
  | .approxGeS q k m => .surjGeS q k m
  | .approxLeS q k m => .surjLeS q k m
  | .approxGeL q k m => .surjGeL q k m
  | .approxLeL q k m => .surjLeL q k m
  | .approxGeSS q k m => .surjGeSS q k m
  | .approxLeSS q k m => .surjLeSS q k m
  | .surjGeS q k m => .surjGeS q k m
  | .surjLeS q k m => .surjLeS q k m
  | .surjGeL q k m => .surjGeL q k m
  | .surjLeL q k m => .surjLeL q k m
  | .surjGeSS q k m => .surjGeSS q k m
  | .surjLeSS q k m => .surjLeSS q k m

/-- The `APX_1`-to-`APC_1` formula translation `compileToAPC1` commutes with variable renaming `renameF`. -/
theorem compileToAPC1_renameF {ctx₁ ctx₂ : List SortTy} (r : Ren ctx₁ ctx₂) :
    ∀ φ : RelFormula ctx₁, compileToAPC1 (renameF r φ) = renameF r (compileToAPC1 φ)
  | .qf _ => rfl
  | .neg φ => congrArg RelFormula.neg (compileToAPC1_renameF r φ)
  | .conj φ ψ => congrArg₂ RelFormula.conj (compileToAPC1_renameF r φ) (compileToAPC1_renameF r ψ)
  | .disj φ ψ => congrArg₂ RelFormula.disj (compileToAPC1_renameF r φ) (compileToAPC1_renameF r ψ)
  | .impl φ ψ => congrArg₂ RelFormula.impl (compileToAPC1_renameF r φ) (compileToAPC1_renameF r ψ)
  | .allS φ => congrArg RelFormula.allS (compileToAPC1_renameF (Ren.lift r) φ)
  | .exS φ => congrArg RelFormula.exS (compileToAPC1_renameF (Ren.lift r) φ)
  | .allL φ => congrArg RelFormula.allL (compileToAPC1_renameF (Ren.lift r) φ)
  | .exL φ => congrArg RelFormula.exL (compileToAPC1_renameF (Ren.lift r) φ)
  | .approxGeS _ _ _ => rfl
  | .approxLeS _ _ _ => rfl
  | .approxGeL _ _ _ => rfl
  | .approxLeL _ _ _ => rfl
  | .approxGeSS _ _ _ => rfl
  | .approxLeSS _ _ _ => rfl
  | .surjGeS _ _ _ => rfl
  | .surjLeS _ _ _ => rfl
  | .surjGeL _ _ _ => rfl
  | .surjLeL _ _ _ => rfl
  | .surjGeSS _ _ _ => rfl
  | .surjLeSS _ _ _ => rfl

/-- The `APX_1`-to-`APC_1` formula translation `compileToAPC1` commutes with simultaneous substitution `substF`. -/
theorem compileToAPC1_substF {ctx₁ ctx₂ : List SortTy} (σ : Subst ctx₁ ctx₂) :
    ∀ φ : RelFormula ctx₁, compileToAPC1 (substF σ φ) = substF σ (compileToAPC1 φ)
  | .qf _ => rfl
  | .neg φ => congrArg RelFormula.neg (compileToAPC1_substF σ φ)
  | .conj φ ψ => congrArg₂ RelFormula.conj (compileToAPC1_substF σ φ) (compileToAPC1_substF σ ψ)
  | .disj φ ψ => congrArg₂ RelFormula.disj (compileToAPC1_substF σ φ) (compileToAPC1_substF σ ψ)
  | .impl φ ψ => congrArg₂ RelFormula.impl (compileToAPC1_substF σ φ) (compileToAPC1_substF σ ψ)
  | .allS φ => congrArg RelFormula.allS (compileToAPC1_substF (Subst.lift σ) φ)
  | .exS φ => congrArg RelFormula.exS (compileToAPC1_substF (Subst.lift σ) φ)
  | .allL φ => congrArg RelFormula.allL (compileToAPC1_substF (Subst.lift σ) φ)
  | .exL φ => congrArg RelFormula.exL (compileToAPC1_substF (Subst.lift σ) φ)
  | .approxGeS _ _ _ => rfl
  | .approxLeS _ _ _ => rfl
  | .approxGeL _ _ _ => rfl
  | .approxLeL _ _ _ => rfl
  | .approxGeSS _ _ _ => rfl
  | .approxLeSS _ _ _ => rfl
  | .surjGeS _ _ _ => rfl
  | .surjLeS _ _ _ => rfl
  | .surjGeL _ _ _ => rfl
  | .surjLeL _ _ _ => rfl
  | .surjGeSS _ _ _ => rfl
  | .surjLeSS _ _ _ => rfl

/-- `compileToAPC1` distributes over finite disjunctions `bigDisj`. -/
theorem compileToAPC1_bigDisj (ctx : List SortTy) (n : Nat) (F : Nat → RelFormula ctx) :
    compileToAPC1 (bigDisj ctx n F) = bigDisj ctx n (fun k => compileToAPC1 (F k)) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (RelFormula.disj _) ih

/-- The **`rwPHP`** $\forall\Sigma_1^b(\alpha)$ sentence: `∃ y : Large, f (g y) ≠ y`. -/
def rwphpSentence : RelFormula [] :=
  .exL (.qf (.neg (.eqL (.fApp (.gApp (.var .here))) (.var .here))))

/-- The **`dWPHP`** sentence for `f : Small → Large`: `∃ y : Large, ∀ x : Small, f x ≠ y`. -/
def dwphpSentence : RelFormula [] :=
  .exL (.allS (.qf (.neg (.eqL (.fApp (.var .here)) (.var (.there .here))))))

/-- `rwphpSentence` contains no approximate-counting atoms and is fixed verbatim by `compileToAPC1`. -/
theorem compileToAPC1_rwphpSentence : compileToAPC1 rwphpSentence = rwphpSentence := rfl
/-- `dwphpSentence` contains no approximate-counting atoms and is fixed verbatim by `compileToAPC1`. -/
theorem compileToAPC1_dwphpSentence : compileToAPC1 dwphpSentence = dwphpSentence := rfl

/-- Two-sorted structure interpreting `RelFormula` over finite or infinite domains. -/
structure RelStructure where
  Small : Type
  Large : Type
  decEqS : DecidableEq Small
  decEqL : DecidableEq Large
  in0 : Small → Large
  in1 : Small → Large
  fst : Large → Small
  isRightB : Large → Bool
  in0_fst : ∀ x, fst (in0 x) = x
  in1_fst : ∀ x, fst (in1 x) = x
  isRight_in0 : ∀ x, isRightB (in0 x) = false
  isRight_in1 : ∀ x, isRightB (in1 x) = true
  large_cases : ∀ y : Large,
    (isRightB y = false ∧ y = in0 (fst y)) ∨ (isRightB y = true ∧ y = in1 (fst y))
  f : Small → Large
  g : Large → Small
  predS : Nat → Small → Bool
  predL : Nat → Large → Bool
  approxGeS : (Small → Bool) → Nat → Nat → Prop
  approxLeS : (Small → Bool) → Nat → Nat → Prop
  approxGeL : (Large → Bool) → Nat → Nat → Prop
  approxLeL : (Large → Bool) → Nat → Nat → Prop
  approxGeSS : (Small → Small → Bool) → Nat → Nat → Prop
  approxLeSS : (Small → Small → Bool) → Nat → Nat → Prop
  surjGeS : (Small → Bool) → Nat → Nat → Prop
  surjLeS : (Small → Bool) → Nat → Nat → Prop
  surjGeL : (Large → Bool) → Nat → Nat → Prop
  surjLeL : (Large → Bool) → Nat → Nat → Prop
  surjGeSS : (Small → Small → Bool) → Nat → Nat → Prop
  surjLeSS : (Small → Small → Bool) → Nat → Nat → Prop

attribute [instance] RelStructure.decEqS RelStructure.decEqL

/-- Maps each syntactic sort (`.small` or `.large`) to its carrier type in `RelStructure` `M`. -/
abbrev SortVal (M : RelStructure) : SortTy → Type
  | .small => M.Small
  | .large => M.Large

/-- Well-sorted variable assignment interpreting every de Bruijn index in `ctx` inside `M`. -/
structure Env (M : RelStructure) (ctx : List SortTy) : Type where
  get : ∀ {s : SortTy}, Member s ctx → SortVal M s

/-- The unique environment for the empty sort context `[]`. -/
def Env.empty (M : RelStructure) : Env M [] := ⟨fun m => nomatch m⟩

/-- Lookup function for an environment extended by binding `v : SortVal M s` at index `.here`. -/
def Env.extendGet {M : RelStructure} {ctx : List SortTy} (ρ : Env M ctx) {s : SortTy}
    (v : SortVal M s) : ∀ {s' : SortTy}, Member s' (s :: ctx) → SortVal M s'
  | _, .here => v
  | _, .there m => ρ.get m

/-- Extends environment `ρ` with a new binding `v` at the head of the context. -/
def Env.extend {M : RelStructure} {ctx : List SortTy} (ρ : Env M ctx) {s : SortTy}
    (v : SortVal M s) : Env M (s :: ctx) :=
  ⟨Env.extendGet ρ v⟩

/-- Pulls back environment `ρ` along a variable renaming `r`. -/
def Env.compRen {M : RelStructure} {ctx₁ ctx₂ : List SortTy}
    (ρ : Env M ctx₂) (r : Ren ctx₁ ctx₂) : Env M ctx₁ :=
  ⟨fun m => ρ.get (r m)⟩

/-- Evaluates a two-sorted relational term `RelTerm` in structure `M` under environment `ρ`. -/
def evalT (M : RelStructure) {ctx : List SortTy} (ρ : Env M ctx) :
    ∀ {s : SortTy}, RelTerm ctx s → SortVal M s
  | _, .var m => ρ.get m
  | _, .fApp t => M.f (evalT M ρ t)
  | _, .gApp t => M.g (evalT M ρ t)
  | _, .in0 t => M.in0 (evalT M ρ t)
  | _, .in1 t => M.in1 (evalT M ρ t)
  | _, .fst t => M.fst (evalT M ρ t)

/-- Evaluates a simultaneous substitution `σ` in `(M, ρ)` to obtain an environment for `ctx₁`. -/
def Env.compSubst {M : RelStructure} {ctx₁ ctx₂ : List SortTy}
    (ρ : Env M ctx₂) (σ : Subst ctx₁ ctx₂) : Env M ctx₁ :=
  ⟨fun m => evalT M ρ (σ m)⟩

/-- Boolean semantics of a quantifier-free oracle formula `QFRelFormula` in `(M, ρ)`. -/
def evalB (M : RelStructure) {ctx : List SortTy} (ρ : Env M ctx) : QFRelFormula ctx → Bool
  | .bot => false
  | .top => true
  | .eqS a b => decide (evalT M ρ a = evalT M ρ b)
  | .eqL a b => decide (evalT M ρ a = evalT M ρ b)
  | .isRight t => M.isRightB (evalT M ρ t)
  | .predS id t => M.predS id (evalT M ρ t)
  | .predL id t => M.predL id (evalT M ρ t)
  | .neg φ => !(evalB M ρ φ)
  | .conj φ ψ => evalB M ρ φ && evalB M ρ ψ
  | .disj φ ψ => evalB M ρ φ || evalB M ρ ψ
  | .impl φ ψ => !(evalB M ρ φ) || evalB M ρ ψ

/-- Tarskian truth semantics of a two-sorted formula `RelFormula` in structure `M` under environment `ρ`. -/
def RelFormula.eval (M : RelStructure) : ∀ {ctx : List SortTy}, Env M ctx → RelFormula ctx → Prop
  | _, ρ, .qf q => evalB M ρ q = true
  | _, ρ, .neg φ => ¬ RelFormula.eval M ρ φ
  | _, ρ, .conj φ ψ => RelFormula.eval M ρ φ ∧ RelFormula.eval M ρ ψ
  | _, ρ, .disj φ ψ => RelFormula.eval M ρ φ ∨ RelFormula.eval M ρ ψ
  | _, ρ, .impl φ ψ => RelFormula.eval M ρ φ → RelFormula.eval M ρ ψ
  | _, ρ, .allS φ => ∀ x : M.Small, RelFormula.eval M (Env.extend ρ x) φ
  | _, ρ, .exS φ => ∃ x : M.Small, RelFormula.eval M (Env.extend ρ x) φ
  | _, ρ, .allL φ => ∀ y : M.Large, RelFormula.eval M (Env.extend ρ y) φ
  | _, ρ, .exL φ => ∃ y : M.Large, RelFormula.eval M (Env.extend ρ y) φ
  | _, ρ, .approxGeS q num den => M.approxGeS (fun x => evalB M (Env.extend ρ x) q) num den
  | _, ρ, .approxLeS q num den => M.approxLeS (fun x => evalB M (Env.extend ρ x) q) num den
  | _, ρ, .approxGeL q num den => M.approxGeL (fun y => evalB M (Env.extend ρ y) q) num den
  | _, ρ, .approxLeL q num den => M.approxLeL (fun y => evalB M (Env.extend ρ y) q) num den
  | _, ρ, .approxGeSS q num den =>
      M.approxGeSS (fun x₁ x₂ => evalB M (Env.extend (Env.extend ρ x₂) x₁) q) num den
  | _, ρ, .approxLeSS q num den =>
      M.approxLeSS (fun x₁ x₂ => evalB M (Env.extend (Env.extend ρ x₂) x₁) q) num den
  | _, ρ, .surjGeS q num den => M.surjGeS (fun x => evalB M (Env.extend ρ x) q) num den
  | _, ρ, .surjLeS q num den => M.surjLeS (fun x => evalB M (Env.extend ρ x) q) num den
  | _, ρ, .surjGeL q num den => M.surjGeL (fun y => evalB M (Env.extend ρ y) q) num den
  | _, ρ, .surjLeL q num den => M.surjLeL (fun y => evalB M (Env.extend ρ y) q) num den
  | _, ρ, .surjGeSS q num den =>
      M.surjGeSS (fun x₁ x₂ => evalB M (Env.extend (Env.extend ρ x₂) x₁) q) num den
  | _, ρ, .surjLeSS q num den =>
      M.surjLeSS (fun x₁ x₂ => evalB M (Env.extend (Env.extend ρ x₂) x₁) q) num den

private theorem evalT_congr (M : RelStructure) {ctx : List SortTy} {ρ₁ ρ₂ : Env M ctx}
    (h : ∀ {s} (m : Member s ctx), ρ₁.get m = ρ₂.get m) :
    ∀ {s} (t : RelTerm ctx s), evalT M ρ₁ t = evalT M ρ₂ t
  | _, .var m => h m
  | _, .fApp t => congrArg M.f (evalT_congr M h t)
  | _, .gApp t => congrArg M.g (evalT_congr M h t)
  | _, .in0 t => congrArg M.in0 (evalT_congr M h t)
  | _, .in1 t => congrArg M.in1 (evalT_congr M h t)
  | _, .fst t => congrArg M.fst (evalT_congr M h t)

private theorem evalB_congr (M : RelStructure) {ctx : List SortTy} {ρ₁ ρ₂ : Env M ctx}
    (h : ∀ {s} (m : Member s ctx), ρ₁.get m = ρ₂.get m) :
    ∀ q : QFRelFormula ctx, evalB M ρ₁ q = evalB M ρ₂ q
  | .bot => rfl
  | .top => rfl
  | .eqS a b => by simp only [evalB, evalT_congr M h a, evalT_congr M h b]
  | .eqL a b => by simp only [evalB, evalT_congr M h a, evalT_congr M h b]
  | .isRight t => congrArg M.isRightB (evalT_congr M h t)
  | .predS id t => congrArg (M.predS id) (evalT_congr M h t)
  | .predL id t => congrArg (M.predL id) (evalT_congr M h t)
  | .neg φ => congrArg Bool.not (evalB_congr M h φ)
  | .conj φ ψ => congrArg₂ Bool.and (evalB_congr M h φ) (evalB_congr M h ψ)
  | .disj φ ψ => congrArg₂ Bool.or (evalB_congr M h φ) (evalB_congr M h ψ)
  | .impl φ ψ => congrArg₂ (fun a b => !a || b) (evalB_congr M h φ) (evalB_congr M h ψ)

private theorem iff_of_pred_eq {β : Type} (P : β → Nat → Nat → Prop) {p₁ p₂ : β} {k m : Nat}
    (h : p₁ = p₂) : P p₁ k m ↔ P p₂ k m :=
  h ▸ Iff.rfl

private theorem envExtend_congr {M : RelStructure} {ctx : List SortTy} {s₀ : SortTy}
    {ρ₁ ρ₂ : Env M ctx} (h : ∀ {s} (m : Member s ctx), ρ₁.get m = ρ₂.get m) (x : SortVal M s₀) :
    ∀ {s} (m : Member s (s₀ :: ctx)), (Env.extend ρ₁ x).get m = (Env.extend ρ₂ x).get m
  | _, .here => rfl
  | _, .there m => h m

private theorem evalB_congr_ext1 (M : RelStructure) {ctx : List SortTy} {s₀ : SortTy}
    {ρ₁ ρ₂ : Env M ctx} (h : ∀ {s} (m : Member s ctx), ρ₁.get m = ρ₂.get m)
    (q : QFRelFormula (s₀ :: ctx)) :
    (fun x => evalB M (Env.extend ρ₁ x) q) = (fun x => evalB M (Env.extend ρ₂ x) q) :=
  funext fun x => evalB_congr M (envExtend_congr h x) q

private theorem evalB_congr_ext2 (M : RelStructure) {ctx : List SortTy} {s₀ s₁ : SortTy}
    {ρ₁ ρ₂ : Env M ctx} (h : ∀ {s} (m : Member s ctx), ρ₁.get m = ρ₂.get m)
    (q : QFRelFormula (s₁ :: s₀ :: ctx)) :
    (fun x₁ x₂ => evalB M (Env.extend (Env.extend ρ₁ x₂) x₁) q) =
      (fun x₁ x₂ => evalB M (Env.extend (Env.extend ρ₂ x₂) x₁) q) :=
  funext fun x₁ => funext fun x₂ => evalB_congr M (envExtend_congr (envExtend_congr h x₂) x₁) q

private theorem eval_congr (M : RelStructure) :
    ∀ {ctx : List SortTy} {ρ₁ ρ₂ : Env M ctx}, (∀ {s} (m : Member s ctx), ρ₁.get m = ρ₂.get m) →
      ∀ φ : RelFormula ctx, RelFormula.eval M ρ₁ φ ↔ RelFormula.eval M ρ₂ φ
  | _, _, _, h, .qf q => iff_of_eq (congrArg (· = true) (evalB_congr M h q))
  | _, _, _, h, .neg φ => not_congr (eval_congr M h φ)
  | _, _, _, h, .conj φ ψ => and_congr (eval_congr M h φ) (eval_congr M h ψ)
  | _, _, _, h, .disj φ ψ => or_congr (eval_congr M h φ) (eval_congr M h ψ)
  | _, _, _, h, .impl φ ψ => imp_congr (eval_congr M h φ) (eval_congr M h ψ)
  | _, _, _, h, .allS φ => forall_congr' fun x => eval_congr M (envExtend_congr (s₀ := .small) h x) φ
  | _, _, _, h, .exS φ => exists_congr fun x => eval_congr M (envExtend_congr (s₀ := .small) h x) φ
  | _, _, _, h, .allL φ => forall_congr' fun y => eval_congr M (envExtend_congr (s₀ := .large) h y) φ
  | _, _, _, h, .exL φ => exists_congr fun y => eval_congr M (envExtend_congr (s₀ := .large) h y) φ
  | _, _, _, h, .approxGeS q _ _ => iff_of_pred_eq M.approxGeS (evalB_congr_ext1 M h q)
  | _, _, _, h, .approxLeS q _ _ => iff_of_pred_eq M.approxLeS (evalB_congr_ext1 M h q)
  | _, _, _, h, .approxGeL q _ _ => iff_of_pred_eq M.approxGeL (evalB_congr_ext1 M h q)
  | _, _, _, h, .approxLeL q _ _ => iff_of_pred_eq M.approxLeL (evalB_congr_ext1 M h q)
  | _, _, _, h, .approxGeSS q _ _ => iff_of_pred_eq M.approxGeSS (evalB_congr_ext2 M h q)
  | _, _, _, h, .approxLeSS q _ _ => iff_of_pred_eq M.approxLeSS (evalB_congr_ext2 M h q)
  | _, _, _, h, .surjGeS q _ _ => iff_of_pred_eq M.surjGeS (evalB_congr_ext1 M h q)
  | _, _, _, h, .surjLeS q _ _ => iff_of_pred_eq M.surjLeS (evalB_congr_ext1 M h q)
  | _, _, _, h, .surjGeL q _ _ => iff_of_pred_eq M.surjGeL (evalB_congr_ext1 M h q)
  | _, _, _, h, .surjLeL q _ _ => iff_of_pred_eq M.surjLeL (evalB_congr_ext1 M h q)
  | _, _, _, h, .surjGeSS q _ _ => iff_of_pred_eq M.surjGeSS (evalB_congr_ext2 M h q)
  | _, _, _, h, .surjLeSS q _ _ => iff_of_pred_eq M.surjLeSS (evalB_congr_ext2 M h q)

private theorem evalT_rename (M : RelStructure) {ctx₁ ctx₂ : List SortTy} (r : Ren ctx₁ ctx₂)
    (ρ : Env M ctx₂) : ∀ {s} (t : RelTerm ctx₁ s),
      evalT M ρ (renameT r t) = evalT M (Env.compRen ρ r) t
  | _, .var _ => rfl
  | _, .fApp t => congrArg M.f (evalT_rename M r ρ t)
  | _, .gApp t => congrArg M.g (evalT_rename M r ρ t)
  | _, .in0 t => congrArg M.in0 (evalT_rename M r ρ t)
  | _, .in1 t => congrArg M.in1 (evalT_rename M r ρ t)
  | _, .fst t => congrArg M.fst (evalT_rename M r ρ t)

private theorem evalB_rename (M : RelStructure) {ctx₁ ctx₂ : List SortTy} (r : Ren ctx₁ ctx₂)
    (ρ : Env M ctx₂) : ∀ q : QFRelFormula ctx₁,
      evalB M ρ (renameQF r q) = evalB M (Env.compRen ρ r) q
  | .bot => rfl
  | .top => rfl
  | .eqS a b => by dsimp only [renameQF, evalB]; rw [evalT_rename, evalT_rename]
  | .eqL a b => by dsimp only [renameQF, evalB]; rw [evalT_rename, evalT_rename]
  | .isRight t => by dsimp only [renameQF, evalB]; rw [evalT_rename]
  | .predS id t => by dsimp only [renameQF, evalB]; rw [evalT_rename]
  | .predL id t => by dsimp only [renameQF, evalB]; rw [evalT_rename]
  | .neg φ => congrArg Bool.not (evalB_rename M r ρ φ)
  | .conj φ ψ => congrArg₂ Bool.and (evalB_rename M r ρ φ) (evalB_rename M r ρ ψ)
  | .disj φ ψ => congrArg₂ Bool.or (evalB_rename M r ρ φ) (evalB_rename M r ρ ψ)
  | .impl φ ψ => congrArg₂ (fun a b => !a || b) (evalB_rename M r ρ φ) (evalB_rename M r ρ ψ)

private theorem envExtend_compRen {M : RelStructure} {ctx₁ ctx₂ : List SortTy} {s₀ : SortTy}
    (r : Ren ctx₁ ctx₂) (ρ : Env M ctx₂) (x : SortVal M s₀) :
    ∀ {s} (m : Member s (s₀ :: ctx₁)),
      (Env.compRen (Env.extend ρ x) (Ren.lift r)).get m = (Env.extend (Env.compRen ρ r) x).get m
  | _, .here => rfl
  | _, .there _ => rfl

private theorem evalB_rename_ext1 (M : RelStructure) {ctx₁ ctx₂ : List SortTy} {s₀ : SortTy}
    (r : Ren ctx₁ ctx₂) (ρ : Env M ctx₂) (q : QFRelFormula (s₀ :: ctx₁)) :
    (fun x => evalB M (Env.extend ρ x) (renameQF (Ren.lift r) q)) =
      (fun x => evalB M (Env.extend (Env.compRen ρ r) x) q) :=
  funext fun x => (evalB_rename M (Ren.lift r) (Env.extend ρ x) q).trans
    (evalB_congr M (envExtend_compRen r ρ x) q)

private theorem evalB_rename_ext2 (M : RelStructure) {ctx₁ ctx₂ : List SortTy} {s₀ s₁ : SortTy}
    (r : Ren ctx₁ ctx₂) (ρ : Env M ctx₂) (q : QFRelFormula (s₁ :: s₀ :: ctx₁)) :
    (fun x₁ x₂ => evalB M (Env.extend (Env.extend ρ x₂) x₁) (renameQF (Ren.lift (Ren.lift r)) q)) =
      (fun x₁ x₂ => evalB M (Env.extend (Env.extend (Env.compRen ρ r) x₂) x₁) q) :=
  funext fun x₁ => funext fun x₂ =>
    (evalB_rename M (Ren.lift (Ren.lift r)) (Env.extend (Env.extend ρ x₂) x₁) q).trans
      (evalB_congr M (fun {s} m => by
        cases m with | here => rfl | there m' => exact envExtend_compRen r ρ x₂ m') q)

private theorem eval_rename (M : RelStructure) :
    ∀ {ctx₁ ctx₂ : List SortTy} (r : Ren ctx₁ ctx₂) (ρ : Env M ctx₂) (φ : RelFormula ctx₁),
      RelFormula.eval M ρ (renameF r φ) ↔ RelFormula.eval M (Env.compRen ρ r) φ
  | _, _, r, ρ, .qf q => iff_of_eq (congrArg (· = true) (evalB_rename M r ρ q))
  | _, _, r, ρ, .neg φ => not_congr (eval_rename M r ρ φ)
  | _, _, r, ρ, .conj φ ψ => and_congr (eval_rename M r ρ φ) (eval_rename M r ρ ψ)
  | _, _, r, ρ, .disj φ ψ => or_congr (eval_rename M r ρ φ) (eval_rename M r ρ ψ)
  | _, _, r, ρ, .impl φ ψ => imp_congr (eval_rename M r ρ φ) (eval_rename M r ρ ψ)
  | _, _, r, ρ, .allS φ => forall_congr' fun x =>
      (eval_rename M (Ren.lift r) (Env.extend ρ x) φ).trans (eval_congr M (envExtend_compRen (s₀ := .small) r ρ x) φ)
  | _, _, r, ρ, .exS φ => exists_congr fun x =>
      (eval_rename M (Ren.lift r) (Env.extend ρ x) φ).trans (eval_congr M (envExtend_compRen (s₀ := .small) r ρ x) φ)
  | _, _, r, ρ, .allL φ => forall_congr' fun y =>
      (eval_rename M (Ren.lift r) (Env.extend ρ y) φ).trans (eval_congr M (envExtend_compRen (s₀ := .large) r ρ y) φ)
  | _, _, r, ρ, .exL φ => exists_congr fun y =>
      (eval_rename M (Ren.lift r) (Env.extend ρ y) φ).trans (eval_congr M (envExtend_compRen (s₀ := .large) r ρ y) φ)
  | _, _, r, ρ, .approxGeS q _ _ => iff_of_pred_eq M.approxGeS (evalB_rename_ext1 M r ρ q)
  | _, _, r, ρ, .approxLeS q _ _ => iff_of_pred_eq M.approxLeS (evalB_rename_ext1 M r ρ q)
  | _, _, r, ρ, .approxGeL q _ _ => iff_of_pred_eq M.approxGeL (evalB_rename_ext1 M r ρ q)
  | _, _, r, ρ, .approxLeL q _ _ => iff_of_pred_eq M.approxLeL (evalB_rename_ext1 M r ρ q)
  | _, _, r, ρ, .approxGeSS q _ _ => iff_of_pred_eq M.approxGeSS (evalB_rename_ext2 M r ρ q)
  | _, _, r, ρ, .approxLeSS q _ _ => iff_of_pred_eq M.approxLeSS (evalB_rename_ext2 M r ρ q)
  | _, _, r, ρ, .surjGeS q _ _ => iff_of_pred_eq M.surjGeS (evalB_rename_ext1 M r ρ q)
  | _, _, r, ρ, .surjLeS q _ _ => iff_of_pred_eq M.surjLeS (evalB_rename_ext1 M r ρ q)
  | _, _, r, ρ, .surjGeL q _ _ => iff_of_pred_eq M.surjGeL (evalB_rename_ext1 M r ρ q)
  | _, _, r, ρ, .surjLeL q _ _ => iff_of_pred_eq M.surjLeL (evalB_rename_ext1 M r ρ q)
  | _, _, r, ρ, .surjGeSS q _ _ => iff_of_pred_eq M.surjGeSS (evalB_rename_ext2 M r ρ q)
  | _, _, r, ρ, .surjLeSS q _ _ => iff_of_pred_eq M.surjLeSS (evalB_rename_ext2 M r ρ q)

private theorem evalT_weakenS (M : RelStructure) {ctx : List SortTy} (ρ : Env M ctx)
    (x : M.Small) {s : SortTy} (t : RelTerm ctx s) :
    evalT M (Env.extend (s := .small) ρ x) (weakenT t) = evalT M ρ t :=
  evalT_rename M (fun {s} m => @Member.there s .small ctx m) (Env.extend (s := .small) ρ x) t

private theorem evalT_weakenL (M : RelStructure) {ctx : List SortTy} (ρ : Env M ctx)
    (y : M.Large) {s : SortTy} (t : RelTerm ctx s) :
    evalT M (Env.extend (s := .large) ρ y) (weakenT t) = evalT M ρ t :=
  evalT_rename M (fun {s} m => @Member.there s .large ctx m) (Env.extend (s := .large) ρ y) t

private theorem eval_weakenS (M : RelStructure) {ctx : List SortTy} (ρ : Env M ctx)
    (x : M.Small) (φ : RelFormula ctx) :
    RelFormula.eval M (Env.extend (s := .small) ρ x) (weakenF φ) ↔ RelFormula.eval M ρ φ :=
  eval_rename M (fun {s} m => @Member.there s .small ctx m) (Env.extend (s := .small) ρ x) φ

private theorem eval_weakenL (M : RelStructure) {ctx : List SortTy} (ρ : Env M ctx)
    (y : M.Large) (φ : RelFormula ctx) :
    RelFormula.eval M (Env.extend (s := .large) ρ y) (weakenF φ) ↔ RelFormula.eval M ρ φ :=
  eval_rename M (fun {s} m => @Member.there s .large ctx m) (Env.extend (s := .large) ρ y) φ

private theorem evalT_subst (M : RelStructure) {ctx₁ ctx₂ : List SortTy} (σ : Subst ctx₁ ctx₂)
    (ρ : Env M ctx₂) : ∀ {s} (t : RelTerm ctx₁ s),
      evalT M ρ (substT σ t) = evalT M (Env.compSubst ρ σ) t
  | _, .var _ => rfl
  | _, .fApp t => congrArg M.f (evalT_subst M σ ρ t)
  | _, .gApp t => congrArg M.g (evalT_subst M σ ρ t)
  | _, .in0 t => congrArg M.in0 (evalT_subst M σ ρ t)
  | _, .in1 t => congrArg M.in1 (evalT_subst M σ ρ t)
  | _, .fst t => congrArg M.fst (evalT_subst M σ ρ t)

private theorem evalB_subst (M : RelStructure) {ctx₁ ctx₂ : List SortTy} (σ : Subst ctx₁ ctx₂)
    (ρ : Env M ctx₂) : ∀ q : QFRelFormula ctx₁,
      evalB M ρ (substQF σ q) = evalB M (Env.compSubst ρ σ) q
  | .bot => rfl
  | .top => rfl
  | .eqS a b => by dsimp only [substQF, evalB]; rw [evalT_subst, evalT_subst]
  | .eqL a b => by dsimp only [substQF, evalB]; rw [evalT_subst, evalT_subst]
  | .isRight t => by dsimp only [substQF, evalB]; rw [evalT_subst]
  | .predS id t => by dsimp only [substQF, evalB]; rw [evalT_subst]
  | .predL id t => by dsimp only [substQF, evalB]; rw [evalT_subst]
  | .neg φ => congrArg Bool.not (evalB_subst M σ ρ φ)
  | .conj φ ψ => congrArg₂ Bool.and (evalB_subst M σ ρ φ) (evalB_subst M σ ρ ψ)
  | .disj φ ψ => congrArg₂ Bool.or (evalB_subst M σ ρ φ) (evalB_subst M σ ρ ψ)
  | .impl φ ψ => congrArg₂ (fun a b => !a || b) (evalB_subst M σ ρ φ) (evalB_subst M σ ρ ψ)

private theorem envExtend_compSubstS (M : RelStructure) {ctx₁ ctx₂ : List SortTy}
    (σ : Subst ctx₁ ctx₂) (ρ : Env M ctx₂) (x : M.Small) :
    ∀ {s} (m : Member s (.small :: ctx₁)),
      (Env.compSubst (Env.extend ρ x) (Subst.lift σ)).get m =
        (Env.extend (Env.compSubst ρ σ) x).get m
  | _, .here => rfl
  | _, .there m => evalT_weakenS M ρ x (σ m)

private theorem envExtend_compSubstL (M : RelStructure) {ctx₁ ctx₂ : List SortTy}
    (σ : Subst ctx₁ ctx₂) (ρ : Env M ctx₂) (y : M.Large) :
    ∀ {s} (m : Member s (.large :: ctx₁)),
      (Env.compSubst (Env.extend ρ y) (Subst.lift σ)).get m =
        (Env.extend (Env.compSubst ρ σ) y).get m
  | _, .here => rfl
  | _, .there m => evalT_weakenL M ρ y (σ m)

private theorem evalB_subst_ext1S (M : RelStructure) {ctx₁ ctx₂ : List SortTy}
    (σ : Subst ctx₁ ctx₂) (ρ : Env M ctx₂) (q : QFRelFormula (.small :: ctx₁)) :
    (fun x => evalB M (Env.extend (s := .small) ρ x) (substQF (Subst.lift σ) q)) =
      (fun x => evalB M (Env.extend (s := .small) (Env.compSubst ρ σ) x) q) :=
  funext fun x => (evalB_subst M (Subst.lift σ) (Env.extend ρ x) q).trans
    (evalB_congr M (envExtend_compSubstS M σ ρ x) q)

private theorem evalB_subst_ext1L (M : RelStructure) {ctx₁ ctx₂ : List SortTy}
    (σ : Subst ctx₁ ctx₂) (ρ : Env M ctx₂) (q : QFRelFormula (.large :: ctx₁)) :
    (fun y => evalB M (Env.extend (s := .large) ρ y) (substQF (Subst.lift σ) q)) =
      (fun y => evalB M (Env.extend (s := .large) (Env.compSubst ρ σ) y) q) :=
  funext fun y => (evalB_subst M (Subst.lift σ) (Env.extend ρ y) q).trans
    (evalB_congr M (envExtend_compSubstL M σ ρ y) q)

private theorem evalB_subst_ext2SS (M : RelStructure) {ctx₁ ctx₂ : List SortTy}
    (σ : Subst ctx₁ ctx₂) (ρ : Env M ctx₂) (q : QFRelFormula (.small :: .small :: ctx₁)) :
    (fun x₁ x₂ => evalB M (Env.extend (s := .small) (Env.extend (s := .small) ρ x₂) x₁)
        (substQF (Subst.lift (Subst.lift σ)) q)) =
      (fun x₁ x₂ => evalB M (Env.extend (s := .small) (Env.extend (s := .small) (Env.compSubst ρ σ) x₂) x₁) q) :=
  funext fun x₁ => funext fun x₂ =>
    (evalB_subst M (Subst.lift (Subst.lift σ)) (Env.extend (Env.extend ρ x₂) x₁) q).trans
      (evalB_congr M (fun {s} m => by
        cases m with
        | here => rfl
        | there m' =>
          cases m' with
          | here => rfl
          | there m'' =>
            exact (evalT_weakenS M (Env.extend (s := .small) ρ x₂) x₁ (weakenT (σ m''))).trans
              (evalT_weakenS M ρ x₂ (σ m''))) q)

private theorem eval_subst (M : RelStructure) :
    ∀ {ctx₁ ctx₂ : List SortTy} (σ : Subst ctx₁ ctx₂) (ρ : Env M ctx₂) (φ : RelFormula ctx₁),
      RelFormula.eval M ρ (substF σ φ) ↔ RelFormula.eval M (Env.compSubst ρ σ) φ
  | _, _, σ, ρ, .qf q => iff_of_eq (congrArg (· = true) (evalB_subst M σ ρ q))
  | _, _, σ, ρ, .neg φ => not_congr (eval_subst M σ ρ φ)
  | _, _, σ, ρ, .conj φ ψ => and_congr (eval_subst M σ ρ φ) (eval_subst M σ ρ ψ)
  | _, _, σ, ρ, .disj φ ψ => or_congr (eval_subst M σ ρ φ) (eval_subst M σ ρ ψ)
  | _, _, σ, ρ, .impl φ ψ => imp_congr (eval_subst M σ ρ φ) (eval_subst M σ ρ ψ)
  | _, _, σ, ρ, .allS φ => forall_congr' fun x =>
      (eval_subst M (Subst.lift σ) (Env.extend ρ x) φ).trans (eval_congr M (envExtend_compSubstS M σ ρ x) φ)
  | _, _, σ, ρ, .exS φ => exists_congr fun x =>
      (eval_subst M (Subst.lift σ) (Env.extend ρ x) φ).trans (eval_congr M (envExtend_compSubstS M σ ρ x) φ)
  | _, _, σ, ρ, .allL φ => forall_congr' fun y =>
      (eval_subst M (Subst.lift σ) (Env.extend ρ y) φ).trans (eval_congr M (envExtend_compSubstL M σ ρ y) φ)
  | _, _, σ, ρ, .exL φ => exists_congr fun y =>
      (eval_subst M (Subst.lift σ) (Env.extend ρ y) φ).trans (eval_congr M (envExtend_compSubstL M σ ρ y) φ)
  | _, _, σ, ρ, .approxGeS q _ _ => iff_of_pred_eq M.approxGeS (evalB_subst_ext1S M σ ρ q)
  | _, _, σ, ρ, .approxLeS q _ _ => iff_of_pred_eq M.approxLeS (evalB_subst_ext1S M σ ρ q)
  | _, _, σ, ρ, .approxGeL q _ _ => iff_of_pred_eq M.approxGeL (evalB_subst_ext1L M σ ρ q)
  | _, _, σ, ρ, .approxLeL q _ _ => iff_of_pred_eq M.approxLeL (evalB_subst_ext1L M σ ρ q)
  | _, _, σ, ρ, .approxGeSS q _ _ => iff_of_pred_eq M.approxGeSS (evalB_subst_ext2SS M σ ρ q)
  | _, _, σ, ρ, .approxLeSS q _ _ => iff_of_pred_eq M.approxLeSS (evalB_subst_ext2SS M σ ρ q)
  | _, _, σ, ρ, .surjGeS q _ _ => iff_of_pred_eq M.surjGeS (evalB_subst_ext1S M σ ρ q)
  | _, _, σ, ρ, .surjLeS q _ _ => iff_of_pred_eq M.surjLeS (evalB_subst_ext1S M σ ρ q)
  | _, _, σ, ρ, .surjGeL q _ _ => iff_of_pred_eq M.surjGeL (evalB_subst_ext1L M σ ρ q)
  | _, _, σ, ρ, .surjLeL q _ _ => iff_of_pred_eq M.surjLeL (evalB_subst_ext1L M σ ρ q)
  | _, _, σ, ρ, .surjGeSS q _ _ => iff_of_pred_eq M.surjGeSS (evalB_subst_ext2SS M σ ρ q)
  | _, _, σ, ρ, .surjLeSS q _ _ => iff_of_pred_eq M.surjLeSS (evalB_subst_ext2SS M σ ρ q)

private theorem eval_bigDisj (M : RelStructure) {ctx : List SortTy} (ρ : Env M ctx)
    (n : Nat) (F : Nat → RelFormula ctx) :
    RelFormula.eval M ρ (bigDisj ctx n F) ↔ ∃ k < n, RelFormula.eval M ρ (F k) := by
  induction n with
  | zero =>
      change (false = true) ↔ ∃ k < 0, RelFormula.eval M ρ (F k)
      exact ⟨(fun h => False.elim (Bool.false_ne_true h)), fun ⟨_, hk, _⟩ => False.elim (Nat.not_lt_zero _ hk)⟩
  | succ n ih =>
      change RelFormula.eval M ρ (F n) ∨ RelFormula.eval M ρ (bigDisj ctx n F) ↔ _
      rw [ih]
      constructor
      · rintro (h | ⟨k, hk, hfk⟩)
        · exact ⟨n, Nat.lt_succ_self n, h⟩
        · exact ⟨k, Nat.lt_succ_of_lt hk, hfk⟩
      · rintro ⟨k, hk, hfk⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
        · exact Or.inr ⟨k, hlt, hfk⟩
        · exact Or.inl hfk

/-- Shared **`PV_1(α)` + Two-Copy** bounded-arithmetic deductive calculus parameterized by extra
theory axioms `Extra`. -/
inductive BoundedLogicProof (Extra : ∀ {ctx : List SortTy}, RelFormula ctx → Prop) :
    ∀ {ctx : List SortTy}, List (RelFormula ctx) → RelFormula ctx → Prop
  | extra {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula ctx} :
      Extra φ → BoundedLogicProof Extra Γ φ
  | ax {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula ctx} :
      φ ∈ Γ → BoundedLogicProof Extra Γ φ
  | botE {ctx} {Γ : List (RelFormula ctx)} {ψ : RelFormula ctx} :
      BoundedLogicProof Extra Γ (.qf .bot) → BoundedLogicProof Extra Γ ψ
  | topI {ctx} {Γ : List (RelFormula ctx)} :
      BoundedLogicProof Extra Γ (.qf .top)
  | negI {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula ctx} :
      BoundedLogicProof Extra (φ :: Γ) (.qf .bot) → BoundedLogicProof Extra Γ (.neg φ)
  | negE {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula ctx} :
      BoundedLogicProof Extra Γ (.neg φ) → BoundedLogicProof Extra Γ φ →
      BoundedLogicProof Extra Γ (.qf .bot)
  | andI {ctx} {Γ : List (RelFormula ctx)} {φ ψ : RelFormula ctx} :
      BoundedLogicProof Extra Γ φ → BoundedLogicProof Extra Γ ψ →
      BoundedLogicProof Extra Γ (.conj φ ψ)
  | andEL {ctx} {Γ : List (RelFormula ctx)} {φ ψ : RelFormula ctx} :
      BoundedLogicProof Extra Γ (.conj φ ψ) → BoundedLogicProof Extra Γ φ
  | andER {ctx} {Γ : List (RelFormula ctx)} {φ ψ : RelFormula ctx} :
      BoundedLogicProof Extra Γ (.conj φ ψ) → BoundedLogicProof Extra Γ ψ
  | orIL {ctx} {Γ : List (RelFormula ctx)} {φ ψ : RelFormula ctx} :
      BoundedLogicProof Extra Γ φ → BoundedLogicProof Extra Γ (.disj φ ψ)
  | orIR {ctx} {Γ : List (RelFormula ctx)} {φ ψ : RelFormula ctx} :
      BoundedLogicProof Extra Γ ψ → BoundedLogicProof Extra Γ (.disj φ ψ)
  | orE {ctx} {Γ : List (RelFormula ctx)} {φ ψ χ : RelFormula ctx} :
      BoundedLogicProof Extra Γ (.disj φ ψ) →
      BoundedLogicProof Extra (φ :: Γ) χ →
      BoundedLogicProof Extra (ψ :: Γ) χ →
      BoundedLogicProof Extra Γ χ
  | impI {ctx} {Γ : List (RelFormula ctx)} {φ ψ : RelFormula ctx} :
      BoundedLogicProof Extra (φ :: Γ) ψ → BoundedLogicProof Extra Γ (.impl φ ψ)
  | impE {ctx} {Γ : List (RelFormula ctx)} {φ ψ : RelFormula ctx} :
      BoundedLogicProof Extra Γ (.impl φ ψ) → BoundedLogicProof Extra Γ φ →
      BoundedLogicProof Extra Γ ψ
  | allSI {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula (.small :: ctx)} :
      BoundedLogicProof Extra (Γ.map weakenF) φ → BoundedLogicProof Extra Γ (.allS φ)
  | allSE {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula (.small :: ctx)}
      (t : RelTerm ctx .small) :
      BoundedLogicProof Extra Γ (.allS φ) → BoundedLogicProof Extra Γ (substOneF t φ)
  | exSI {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula (.small :: ctx)}
      (t : RelTerm ctx .small) :
      BoundedLogicProof Extra Γ (substOneF t φ) → BoundedLogicProof Extra Γ (.exS φ)
  | exSE {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula (.small :: ctx)} {ψ : RelFormula ctx} :
      BoundedLogicProof Extra Γ (.exS φ) →
      BoundedLogicProof Extra (φ :: Γ.map weakenF) (weakenF ψ) →
      BoundedLogicProof Extra Γ ψ
  | allLI {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula (.large :: ctx)} :
      BoundedLogicProof Extra (Γ.map weakenF) φ → BoundedLogicProof Extra Γ (.allL φ)
  | allLE {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula (.large :: ctx)}
      (t : RelTerm ctx .large) :
      BoundedLogicProof Extra Γ (.allL φ) → BoundedLogicProof Extra Γ (substOneF t φ)
  | exLI {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula (.large :: ctx)}
      (t : RelTerm ctx .large) :
      BoundedLogicProof Extra Γ (substOneF t φ) → BoundedLogicProof Extra Γ (.exL φ)
  | exLE {ctx} {Γ : List (RelFormula ctx)} {φ : RelFormula (.large :: ctx)} {ψ : RelFormula ctx} :
      BoundedLogicProof Extra Γ (.exL φ) →
      BoundedLogicProof Extra (φ :: Γ.map weakenF) (weakenF ψ) →
      BoundedLogicProof Extra Γ ψ
  | eqReflS {ctx} {Γ : List (RelFormula ctx)} (t : RelTerm ctx .small) :
      BoundedLogicProof Extra Γ (.qf (.eqS t t))
  | eqReflL {ctx} {Γ : List (RelFormula ctx)} (t : RelTerm ctx .large) :
      BoundedLogicProof Extra Γ (.qf (.eqL t t))
  | eqSubstS {ctx} {Γ : List (RelFormula ctx)} (t₁ t₂ : RelTerm ctx .small)
      (φ : RelFormula (.small :: ctx)) :
      BoundedLogicProof Extra Γ (.qf (.eqS t₁ t₂)) →
      BoundedLogicProof Extra Γ (substOneF t₁ φ) →
      BoundedLogicProof Extra Γ (substOneF t₂ φ)
  | eqSubstL {ctx} {Γ : List (RelFormula ctx)} (t₁ t₂ : RelTerm ctx .large)
      (φ : RelFormula (.large :: ctx)) :
      BoundedLogicProof Extra Γ (.qf (.eqL t₁ t₂)) →
      BoundedLogicProof Extra Γ (substOneF t₁ φ) →
      BoundedLogicProof Extra Γ (substOneF t₂ φ)
  | qfEM {ctx} {Γ : List (RelFormula ctx)} (q : QFRelFormula ctx) :
      BoundedLogicProof Extra Γ (.disj (.qf q) (.neg (.qf q)))
  | qfNegIntro {ctx} {Γ : List (RelFormula ctx)} (q : QFRelFormula ctx) :
      BoundedLogicProof Extra Γ (.impl (.neg (.qf q)) (.qf (.neg q)))
  | qfNegElim {ctx} {Γ : List (RelFormula ctx)} (q : QFRelFormula ctx) :
      BoundedLogicProof Extra Γ (.impl (.qf (.neg q)) (.neg (.qf q)))
  | qfConjIntro {ctx} {Γ : List (RelFormula ctx)} (q₁ q₂ : QFRelFormula ctx) :
      BoundedLogicProof Extra Γ (.impl (.conj (.qf q₁) (.qf q₂)) (.qf (.conj q₁ q₂)))
  | qfConjElim {ctx} {Γ : List (RelFormula ctx)} (q₁ q₂ : QFRelFormula ctx) :
      BoundedLogicProof Extra Γ (.impl (.qf (.conj q₁ q₂)) (.conj (.qf q₁) (.qf q₂)))
  | qfDisjIntro {ctx} {Γ : List (RelFormula ctx)} (q₁ q₂ : QFRelFormula ctx) :
      BoundedLogicProof Extra Γ (.impl (.disj (.qf q₁) (.qf q₂)) (.qf (.disj q₁ q₂)))
  | qfDisjElim {ctx} {Γ : List (RelFormula ctx)} (q₁ q₂ : QFRelFormula ctx) :
      BoundedLogicProof Extra Γ (.impl (.qf (.disj q₁ q₂)) (.disj (.qf q₁) (.qf q₂)))
  | qfImplIntro {ctx} {Γ : List (RelFormula ctx)} (q₁ q₂ : QFRelFormula ctx) :
      BoundedLogicProof Extra Γ (.impl (.impl (.qf q₁) (.qf q₂)) (.qf (.impl q₁ q₂)))
  | qfImplElim {ctx} {Γ : List (RelFormula ctx)} (q₁ q₂ : QFRelFormula ctx) :
      BoundedLogicProof Extra Γ (.impl (.qf (.impl q₁ q₂)) (.impl (.qf q₁) (.qf q₂)))
  | twoCopyIn0Fst {ctx} {Γ : List (RelFormula ctx)} (t : RelTerm ctx .small) :
      BoundedLogicProof Extra Γ (.qf (.eqS (.fst (.in0 t)) t))
  | twoCopyIn1Fst {ctx} {Γ : List (RelFormula ctx)} (t : RelTerm ctx .small) :
      BoundedLogicProof Extra Γ (.qf (.eqS (.fst (.in1 t)) t))
  | twoCopyIsRightIn0 {ctx} {Γ : List (RelFormula ctx)} (t : RelTerm ctx .small) :
      BoundedLogicProof Extra Γ (.qf (.neg (.isRight (.in0 t))))
  | twoCopyIsRightIn1 {ctx} {Γ : List (RelFormula ctx)} (t : RelTerm ctx .small) :
      BoundedLogicProof Extra Γ (.qf (.isRight (.in1 t)))
  | twoCopyCases {ctx} {Γ : List (RelFormula ctx)} (t : RelTerm ctx .large) :
      BoundedLogicProof Extra Γ
        (.disj
          (.conj (.qf (.neg (.isRight t))) (.qf (.eqL t (.in0 (.fst t)))))
          (.conj (.qf (.isRight t)) (.qf (.eqL t (.in1 (.fst t))))))

/-- Master Soundness Theorem for `BoundedLogicProof` (`[propext, Quot.sound]`!). -/
private theorem envSubstOne_extend {M : RelStructure} {ctx : List SortTy} {s₀ : SortTy}
    (ρ : Env M ctx) (t : RelTerm ctx s₀) :
    ∀ {s} (m : Member s (s₀ :: ctx)),
      (Env.extend ρ (evalT M ρ t)).get m = (Env.compSubst ρ (substOne t)).get m
  | _, .here => rfl
  | _, .there _ => rfl

private theorem envSubstOne_eq {M : RelStructure} {ctx : List SortTy} {s₀ : SortTy}
    (ρ : Env M ctx) {t₁ t₂ : RelTerm ctx s₀} (heq : evalT M ρ t₁ = evalT M ρ t₂) :
    ∀ {s} (m : Member s (s₀ :: ctx)),
      (Env.compSubst ρ (substOne t₁)).get m = (Env.compSubst ρ (substOne t₂)).get m
  | _, .here => heq
  | _, .there _ => rfl

/-- Semantic soundness of `BoundedLogicProof`: any formula derivable from extra axioms valid in `M` holds in `M` under every environment `ρ`. -/
theorem boundedLogicProof_sound
    {Extra : ∀ {ctx : List SortTy}, RelFormula ctx → Prop}
    (M : RelStructure)
    (hExtra : ∀ {ctx : List SortTy} (ρ : Env M ctx) (φ : RelFormula ctx),
      Extra φ → RelFormula.eval M ρ φ)
    {ctx : List SortTy} {Γ : List (RelFormula ctx)} {φ : RelFormula ctx}
    (π : BoundedLogicProof Extra Γ φ) :
    ∀ (ρ : Env M ctx), (∀ ψ ∈ Γ, RelFormula.eval M ρ ψ) → RelFormula.eval M ρ φ := by
  induction π with
  | extra hex => intro ρ _; exact hExtra ρ _ hex
  | ax hmem => intro ρ hΓ; exact hΓ _ hmem
  | botE _ ih => intro ρ hΓ; exact False.elim (Bool.false_ne_true (ih ρ hΓ))
  | topI => intro _ _; rfl
  | negI _ ih => intro ρ hΓ hφ; exact Bool.false_ne_true (ih ρ fun ψ hψ => by
      rcases List.mem_cons.mp hψ with rfl | hrest
      · exact hφ
      · exact hΓ ψ hrest)
  | negE _ _ ih1 ih2 => intro ρ hΓ; exact False.elim ((ih1 ρ hΓ) (ih2 ρ hΓ))
  | andI _ _ ih1 ih2 => intro ρ hΓ; exact ⟨ih1 ρ hΓ, ih2 ρ hΓ⟩
  | andEL _ ih => intro ρ hΓ; exact (ih ρ hΓ).1
  | andER _ ih => intro ρ hΓ; exact (ih ρ hΓ).2
  | orIL _ ih => intro ρ hΓ; exact Or.inl (ih ρ hΓ)
  | orIR _ ih => intro ρ hΓ; exact Or.inr (ih ρ hΓ)
  | orE _ _ _ ih0 ih1 ih2 =>
      intro ρ hΓ
      rcases ih0 ρ hΓ with hφ | hψ
      · exact ih1 ρ fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hr
          · exact hφ
          · exact hΓ χ hr
      · exact ih2 ρ fun χ hχ => by
          rcases List.mem_cons.mp hχ with rfl | hr
          · exact hψ
          · exact hΓ χ hr
  | impI _ ih =>
      intro ρ hΓ hφ
      exact ih ρ fun ψ hψ => by
        rcases List.mem_cons.mp hψ with rfl | hr
        · exact hφ
        · exact hΓ ψ hr
  | impE _ _ ih1 ih2 => intro ρ hΓ; exact (ih1 ρ hΓ) (ih2 ρ hΓ)
  | allSI _ ih =>
      intro ρ hΓ x
      apply ih (Env.extend ρ x)
      intro ψ hψ
      rw [List.mem_map] at hψ
      rcases hψ with ⟨ψ₀, hmem, rfl⟩
      exact (eval_weakenS M ρ x ψ₀).mpr (hΓ ψ₀ hmem)
  | allSE t _ ih =>
      intro ρ hΓ
      exact (eval_subst M (substOne t) ρ _).mpr
        ((eval_congr M (envSubstOne_extend ρ t) _).mp (ih ρ hΓ (evalT M ρ t)))
  | exSI t _ ih =>
      intro ρ hΓ
      refine ⟨evalT M ρ t, ?_⟩
      exact (eval_congr M (envSubstOne_extend ρ t) _).mpr
        ((eval_subst M (substOne t) ρ _).mp (ih ρ hΓ))
  | exSE _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨x, hx⟩ := ih1 ρ hΓ
      have hψ := ih2 (Env.extend ρ x) fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hr
        · exact hx
        · rw [List.mem_map] at hr
          rcases hr with ⟨χ₀, hmem, rfl⟩
          exact (eval_weakenS M ρ x χ₀).mpr (hΓ χ₀ hmem)
      exact (eval_weakenS M ρ x _).mp hψ
  | allLI _ ih =>
      intro ρ hΓ y
      apply ih (Env.extend ρ y)
      intro ψ hψ
      rw [List.mem_map] at hψ
      rcases hψ with ⟨ψ₀, hmem, rfl⟩
      exact (eval_weakenL M ρ y ψ₀).mpr (hΓ ψ₀ hmem)
  | allLE t _ ih =>
      intro ρ hΓ
      exact (eval_subst M (substOne t) ρ _).mpr
        ((eval_congr M (envSubstOne_extend ρ t) _).mp (ih ρ hΓ (evalT M ρ t)))
  | exLI t _ ih =>
      intro ρ hΓ
      refine ⟨evalT M ρ t, ?_⟩
      exact (eval_congr M (envSubstOne_extend ρ t) _).mpr
        ((eval_subst M (substOne t) ρ _).mp (ih ρ hΓ))
  | exLE _ _ ih1 ih2 =>
      intro ρ hΓ
      obtain ⟨y, hy⟩ := ih1 ρ hΓ
      have hψ := ih2 (Env.extend ρ y) fun χ hχ => by
        rcases List.mem_cons.mp hχ with rfl | hr
        · exact hy
        · rw [List.mem_map] at hr
          rcases hr with ⟨χ₀, hmem, rfl⟩
          exact (eval_weakenL M ρ y χ₀).mpr (hΓ χ₀ hmem)
      exact (eval_weakenL M ρ y _).mp hψ
  | eqReflS _ => intro _ _; exact decide_eq_true rfl
  | eqReflL _ => intro _ _; exact decide_eq_true rfl
  | eqSubstS t₁ t₂ φ _ _ ihEq ihφ =>
      intro ρ hΓ
      have heq : evalT M ρ t₁ = evalT M ρ t₂ := decide_eq_true_eq.mp (ihEq ρ hΓ)
      exact (eval_subst M (substOne t₂) ρ φ).mpr
        ((eval_congr M (envSubstOne_eq ρ heq) φ).mp ((eval_subst M (substOne t₁) ρ φ).mp (ihφ ρ hΓ)))
  | eqSubstL t₁ t₂ φ _ _ ihEq ihφ =>
      intro ρ hΓ
      have heq : evalT M ρ t₁ = evalT M ρ t₂ := decide_eq_true_eq.mp (ihEq ρ hΓ)
      exact (eval_subst M (substOne t₂) ρ φ).mpr
        ((eval_congr M (envSubstOne_eq ρ heq) φ).mp ((eval_subst M (substOne t₁) ρ φ).mp (ihφ ρ hΓ)))
  | qfEM q =>
      intro ρ _
      cases hq : evalB M ρ q with
      | true => exact Or.inl hq
      | false =>
          refine Or.inr fun ht => ?_
          dsimp only [RelFormula.eval] at ht
          rw [hq] at ht; cases ht
  | qfNegIntro q =>
      intro ρ _ hneg
      dsimp only [RelFormula.eval, evalB]
      cases hq : evalB M ρ q with
      | false => rfl
      | true => exact False.elim (hneg hq)
  | qfNegElim q =>
      intro ρ _ hneg ht
      dsimp only [RelFormula.eval, evalB] at hneg ht
      rw [ht] at hneg; cases hneg
  | qfConjIntro q₁ q₂ =>
      intro ρ _ ⟨h1, h2⟩
      dsimp only [RelFormula.eval, evalB]
      dsimp only [RelFormula.eval] at h1 h2
      rw [h1, h2]; rfl
  | qfConjElim q₁ q₂ =>
      intro ρ _ hc
      dsimp only [RelFormula.eval, evalB] at hc
      exact (Bool.and_eq_true _ _).mp hc
  | qfDisjIntro q₁ q₂ =>
      intro ρ _ hd
      dsimp only [RelFormula.eval, evalB]
      rcases hd with h1 | h2
      · dsimp only [RelFormula.eval] at h1; rw [h1]; rfl
      · dsimp only [RelFormula.eval] at h2; rw [h2, Bool.or_true]
  | qfDisjElim q₁ q₂ =>
      intro ρ _ hd
      dsimp only [RelFormula.eval, evalB] at hd
      exact Bool.or_eq_true_iff.mp hd
  | qfImplIntro q₁ q₂ =>
      intro ρ _ himp
      dsimp only [RelFormula.eval, evalB]
      cases h1 : evalB M ρ q₁ with
      | false => rfl
      | true => exact Bool.or_eq_true_iff.mpr (Or.inr (himp h1))
  | qfImplElim q₁ q₂ =>
      intro ρ _ himp h1
      dsimp only [RelFormula.eval, evalB] at himp h1
      rw [h1] at himp
      exact himp
  | twoCopyIn0Fst _ => intro ρ _; exact decide_eq_true (M.in0_fst _)
  | twoCopyIn1Fst _ => intro ρ _; exact decide_eq_true (M.in1_fst _)
  | twoCopyIsRightIn0 t =>
      intro ρ _; change (!(M.isRightB (M.in0 (evalT M ρ t)))) = true; rw [M.isRight_in0]; rfl
  | twoCopyIsRightIn1 _ => intro ρ _; exact M.isRight_in1 _
  | twoCopyCases t =>
      intro ρ _
      rcases M.large_cases (evalT M ρ t) with ⟨hr, heq⟩ | ⟨hr, heq⟩
      · left; exact ⟨by change (!(M.isRightB _)) = true; rw [hr]; rfl, decide_eq_true heq⟩
      · right; exact ⟨hr, decide_eq_true heq⟩

/-- Base `PV_1(α)` axioms (no extra counting or `dWPHP` axioms). -/
inductive PV1Extra : ∀ {ctx : List SortTy}, RelFormula ctx → Prop

/-- **`APX_1(α)` Approximate Counting Axiom Schema** (CLOW `arXiv:2602.09302` / `arXiv:2611.33356`). -/
inductive APX1Extra : ∀ {ctx : List SortTy}, RelFormula ctx → Prop
  | normBotS (ctx : List SortTy) (m : Nat) : APX1Extra (.approxLeS (.bot : QFRelFormula (.small :: ctx)) 0 m)
  | normTopS (ctx : List SortTy) (m : Nat) : APX1Extra (.approxGeS (.top : QFRelFormula (.small :: ctx)) m m)
  | normTopSLe (ctx : List SortTy) (m : Nat) : APX1Extra (.approxLeS (.top : QFRelFormula (.small :: ctx)) m m)
  | normBotSGe (ctx : List SortTy) (m : Nat) : APX1Extra (.approxGeS (.bot : QFRelFormula (.small :: ctx)) 0 m)
  | normBotL (ctx : List SortTy) (m : Nat) : APX1Extra (.approxLeL (.bot : QFRelFormula (.large :: ctx)) 0 m)
  | normTopL (ctx : List SortTy) (m : Nat) : APX1Extra (.approxGeL (.top : QFRelFormula (.large :: ctx)) m m)
  | consistencyS {ctx : List SortTy} {m k₁ k₂ : Nat} (hm : 0 < m) (hlt : k₂ < k₁)
      (q : QFRelFormula (.small :: ctx)) :
      APX1Extra (.impl (.approxGeS q k₁ m) (.impl (.approxLeS q k₂ m) (.qf .bot)))
  | consistencyL {ctx : List SortTy} {m k₁ k₂ : Nat} (hm : 0 < m) (hlt : k₂ < k₁)
      (q : QFRelFormula (.large :: ctx)) :
      APX1Extra (.impl (.approxGeL q k₁ m) (.impl (.approxLeL q k₂ m) (.qf .bot)))
  | consistencySS {ctx : List SortTy} {m k₁ k₂ : Nat} (hm : 0 < m) (hlt : k₂ < k₁)
      (q : QFRelFormula (.small :: .small :: ctx)) :
      APX1Extra (.impl (.approxGeSS q k₁ m) (.impl (.approxLeSS q k₂ m) (.qf .bot)))
  | monoGeS {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.small :: ctx)) (k m : Nat) :
      APX1Extra (.impl (.allS (.qf (.impl q₁ q₂))) (.impl (.approxGeS q₁ k m) (.approxGeS q₂ k m)))
  | monoLeS {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.small :: ctx)) (k m : Nat) :
      APX1Extra (.impl (.allS (.qf (.impl q₁ q₂))) (.impl (.approxLeS q₂ k m) (.approxLeS q₁ k m)))
  | monoGeL {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.large :: ctx)) (k m : Nat) :
      APX1Extra (.impl (.allL (.qf (.impl q₁ q₂))) (.impl (.approxGeL q₁ k m) (.approxGeL q₂ k m)))
  | monoLeL {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.large :: ctx)) (k m : Nat) :
      APX1Extra (.impl (.allL (.qf (.impl q₁ q₂))) (.impl (.approxLeL q₂ k m) (.approxLeL q₁ k m)))
  | unionS {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.small :: ctx)) (k₁ k₂ m : Nat) :
      APX1Extra (.impl (.approxLeS q₁ k₁ m) (.impl (.approxLeS q₂ k₂ m) (.approxLeS (.disj q₁ q₂) (k₁ + k₂) m)))
  | unionL {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.large :: ctx)) (k₁ k₂ m : Nat) :
      APX1Extra (.impl (.approxLeL q₁ k₁ m) (.impl (.approxLeL q₂ k₂ m) (.approxLeL (.disj q₁ q₂) (k₁ + k₂) m)))
  | disjointS {ctx : List SortTy} (k₁ k₂ hi m : Nat) (hm : 0 < m) (hlt : hi < k₁ + k₂)
      (q₁ q₂ : QFRelFormula (.small :: ctx)) :
      APX1Extra (.impl (.allS (.qf (.neg (.conj q₁ q₂))))
        (.impl (.approxGeS q₁ k₁ m) (.impl (.approxGeS q₂ k₂ m)
          (.impl (.approxLeS (.disj q₁ q₂) hi m) (.qf .bot)))))
  | disjointL {ctx : List SortTy} (k₁ k₂ hi m : Nat) (hm : 0 < m) (hlt : hi < k₁ + k₂)
      (q₁ q₂ : QFRelFormula (.large :: ctx)) :
      APX1Extra (.impl (.allL (.qf (.neg (.conj q₁ q₂))))
        (.impl (.approxGeL q₁ k₁ m) (.impl (.approxGeL q₂ k₂ m)
          (.impl (.approxLeL (.disj q₁ q₂) hi m) (.qf .bot)))))
  | complGeS {ctx : List SortTy} (k m : Nat) (hk : k ≤ m) (q : QFRelFormula (.small :: ctx)) :
      APX1Extra (.impl (.approxLeS q k m) (.approxGeS (.neg q) (m - k) m))
  | complLeS {ctx : List SortTy} (k m : Nat) (hk : k ≤ m) (q : QFRelFormula (.small :: ctx)) :
      APX1Extra (.impl (.approxGeS (.neg q) (m - k) m) (.approxLeS q k m))
  | complGeL {ctx : List SortTy} (k m : Nat) (hk : k ≤ m) (q : QFRelFormula (.large :: ctx)) :
      APX1Extra (.impl (.approxLeL q k m) (.approxGeL (.neg q) (m - k) m))
  | complLeL {ctx : List SortTy} (k m : Nat) (hk : k ≤ m) (q : QFRelFormula (.large :: ctx)) :
      APX1Extra (.impl (.approxGeL (.neg q) (m - k) m) (.approxLeL q k m))
  | fubiniGe {ctx : List SortTy} (r : QFRelFormula (.small :: .small :: ctx)) (k m : Nat) :
      APX1Extra (.impl (.allS (.approxGeS r k m)) (.approxGeSS r k m))
  | fubiniLe {ctx : List SortTy} (r : QFRelFormula (.small :: .small :: ctx)) (k m : Nat) :
      APX1Extra (.impl (.allS (.approxLeS r k m)) (.approxLeSS r k m))
  | fubiniMarkov {ctx : List SortTy} (k u m : Nat) (hm : 0 < m) (hlt : u < k)
      (r : QFRelFormula (.small :: .small :: ctx)) :
      APX1Extra (.impl (.approxGeSS r k m) (.impl (.allS (.approxLeS r u m)) (.qf .bot)))
  | witnessS {ctx : List SortTy} {k m : Nat} (hk : 0 < k) (hm : 0 < m)
      (q : QFRelFormula (.small :: ctx)) :
      APX1Extra (.impl (.approxGeS q k m) (.exS (.qf q)))
  | witnessL {ctx : List SortTy} {k m : Nat} (hk : 0 < k) (hm : 0 < m)
      (q : QFRelFormula (.large :: ctx)) :
      APX1Extra (.impl (.approxGeL q k m) (.exL (.qf q)))
  | approxExistsS {ctx : List SortTy} (m : Nat) (hm : 0 < m) (q : QFRelFormula (.small :: ctx)) :
      APX1Extra (bigDisj ctx (m + 1) (fun k => .conj (.approxGeS q k m) (.approxLeS q (k + 1) m)))
  | approxExistsL {ctx : List SortTy} (m : Nat) (hm : 0 < m) (q : QFRelFormula (.large :: ctx)) :
      APX1Extra (bigDisj ctx (m + 1) (fun k => .conj (.approxGeL q k m) (.approxLeL q (k + 1) m)))
  | largeHalf (ctx : List SortTy) :
      APX1Extra (.conj (.approxGeL (.isRight (.var .here)) 1 2)
        (.approxLeL (.isRight (.var .here)) 1 2))

/-- Jeřábek's **`APC_1(α)` Axiom Schema**: `dWPHP` on `Small → Large` maps, `dWPHP` elimination
on finite covering witnesses, deterministic map pasting, and finite covering existence. -/
inductive APC1Extra : ∀ {ctx : List SortTy}, RelFormula ctx → Prop
  | dwphpMap {ctx : List SortTy} (t : RelTerm (.small :: ctx) .large) :
      APC1Extra (.exL (.allS (.qf (.neg (.eqL (renameT (Ren.lift Member.there) t) (.var (.there .here)))))))
  | surjNormBotS (ctx : List SortTy) (m : Nat) : APC1Extra (.surjLeS (.bot : QFRelFormula (.small :: ctx)) 0 m)
  | surjNormTopS (ctx : List SortTy) (m : Nat) : APC1Extra (.surjGeS (.top : QFRelFormula (.small :: ctx)) m m)
  | surjNormTopSLe (ctx : List SortTy) (m : Nat) : APC1Extra (.surjLeS (.top : QFRelFormula (.small :: ctx)) m m)
  | surjNormBotSGe (ctx : List SortTy) (m : Nat) : APC1Extra (.surjGeS (.bot : QFRelFormula (.small :: ctx)) 0 m)
  | surjNormBotL (ctx : List SortTy) (m : Nat) : APC1Extra (.surjLeL (.bot : QFRelFormula (.large :: ctx)) 0 m)
  | surjNormTopL (ctx : List SortTy) (m : Nat) : APC1Extra (.surjGeL (.top : QFRelFormula (.large :: ctx)) m m)
  | dwphpConsistencyS {ctx : List SortTy} {m k₁ k₂ : Nat} (hm : 0 < m) (hlt : k₂ < k₁)
      (q : QFRelFormula (.small :: ctx)) :
      APC1Extra (.impl (.surjGeS q k₁ m) (.impl (.surjLeS q k₂ m) (.qf .bot)))
  | dwphpConsistencyL {ctx : List SortTy} {m k₁ k₂ : Nat} (hm : 0 < m) (hlt : k₂ < k₁)
      (q : QFRelFormula (.large :: ctx)) :
      APC1Extra (.impl (.surjGeL q k₁ m) (.impl (.surjLeL q k₂ m) (.qf .bot)))
  | dwphpConsistencySS {ctx : List SortTy} {m k₁ k₂ : Nat} (hm : 0 < m) (hlt : k₂ < k₁)
      (q : QFRelFormula (.small :: .small :: ctx)) :
      APC1Extra (.impl (.surjGeSS q k₁ m) (.impl (.surjLeSS q k₂ m) (.qf .bot)))
  | surjMonoGeS {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.small :: ctx)) (k m : Nat) :
      APC1Extra (.impl (.allS (.qf (.impl q₁ q₂))) (.impl (.surjGeS q₁ k m) (.surjGeS q₂ k m)))
  | surjMonoLeS {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.small :: ctx)) (k m : Nat) :
      APC1Extra (.impl (.allS (.qf (.impl q₁ q₂))) (.impl (.surjLeS q₂ k m) (.surjLeS q₁ k m)))
  | surjMonoGeL {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.large :: ctx)) (k m : Nat) :
      APC1Extra (.impl (.allL (.qf (.impl q₁ q₂))) (.impl (.surjGeL q₁ k m) (.surjGeL q₂ k m)))
  | surjMonoLeL {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.large :: ctx)) (k m : Nat) :
      APC1Extra (.impl (.allL (.qf (.impl q₁ q₂))) (.impl (.surjLeL q₂ k m) (.surjLeL q₁ k m)))
  | surjUnionS {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.small :: ctx)) (k₁ k₂ m : Nat) :
      APC1Extra (.impl (.surjLeS q₁ k₁ m) (.impl (.surjLeS q₂ k₂ m) (.surjLeS (.disj q₁ q₂) (k₁ + k₂) m)))
  | surjUnionL {ctx : List SortTy} (q₁ q₂ : QFRelFormula (.large :: ctx)) (k₁ k₂ m : Nat) :
      APC1Extra (.impl (.surjLeL q₁ k₁ m) (.impl (.surjLeL q₂ k₂ m) (.surjLeL (.disj q₁ q₂) (k₁ + k₂) m)))
  | dwphpDisjointS {ctx : List SortTy} (k₁ k₂ hi m : Nat) (hm : 0 < m) (hlt : hi < k₁ + k₂)
      (q₁ q₂ : QFRelFormula (.small :: ctx)) :
      APC1Extra (.impl (.allS (.qf (.neg (.conj q₁ q₂))))
        (.impl (.surjGeS q₁ k₁ m) (.impl (.surjGeS q₂ k₂ m)
          (.impl (.surjLeS (.disj q₁ q₂) hi m) (.qf .bot)))))
  | dwphpDisjointL {ctx : List SortTy} (k₁ k₂ hi m : Nat) (hm : 0 < m) (hlt : hi < k₁ + k₂)
      (q₁ q₂ : QFRelFormula (.large :: ctx)) :
      APC1Extra (.impl (.allL (.qf (.neg (.conj q₁ q₂))))
        (.impl (.surjGeL q₁ k₁ m) (.impl (.surjGeL q₂ k₂ m)
          (.impl (.surjLeL (.disj q₁ q₂) hi m) (.qf .bot)))))
  | surjComplGeS {ctx : List SortTy} (k m : Nat) (hk : k ≤ m) (q : QFRelFormula (.small :: ctx)) :
      APC1Extra (.impl (.surjLeS q k m) (.surjGeS (.neg q) (m - k) m))
  | surjComplLeS {ctx : List SortTy} (k m : Nat) (hk : k ≤ m) (q : QFRelFormula (.small :: ctx)) :
      APC1Extra (.impl (.surjGeS (.neg q) (m - k) m) (.surjLeS q k m))
  | surjComplGeL {ctx : List SortTy} (k m : Nat) (hk : k ≤ m) (q : QFRelFormula (.large :: ctx)) :
      APC1Extra (.impl (.surjLeL q k m) (.surjGeL (.neg q) (m - k) m))
  | surjComplLeL {ctx : List SortTy} (k m : Nat) (hk : k ≤ m) (q : QFRelFormula (.large :: ctx)) :
      APC1Extra (.impl (.surjGeL (.neg q) (m - k) m) (.surjLeL q k m))
  | surjFubiniGe {ctx : List SortTy} (r : QFRelFormula (.small :: .small :: ctx)) (k m : Nat) :
      APC1Extra (.impl (.allS (.surjGeS r k m)) (.surjGeSS r k m))
  | surjFubiniLe {ctx : List SortTy} (r : QFRelFormula (.small :: .small :: ctx)) (k m : Nat) :
      APC1Extra (.impl (.allS (.surjLeS r k m)) (.surjLeSS r k m))
  | dwphpFubiniMarkov {ctx : List SortTy} (k u m : Nat) (hm : 0 < m) (hlt : u < k)
      (r : QFRelFormula (.small :: .small :: ctx)) :
      APC1Extra (.impl (.surjGeSS r k m) (.impl (.allS (.surjLeS r u m)) (.qf .bot)))
  | dwphpWitnessS {ctx : List SortTy} {k m : Nat} (hk : 0 < k) (hm : 0 < m)
      (q : QFRelFormula (.small :: ctx)) :
      APC1Extra (.impl (.surjGeS q k m) (.exS (.qf q)))
  | dwphpWitnessL {ctx : List SortTy} {k m : Nat} (hk : 0 < k) (hm : 0 < m)
      (q : QFRelFormula (.large :: ctx)) :
      APC1Extra (.impl (.surjGeL q k m) (.exL (.qf q)))
  | surjApproxExistsS {ctx : List SortTy} (m : Nat) (hm : 0 < m) (q : QFRelFormula (.small :: ctx)) :
      APC1Extra (bigDisj ctx (m + 1) (fun k => .conj (.surjGeS q k m) (.surjLeS q (k + 1) m)))
  | surjApproxExistsL {ctx : List SortTy} (m : Nat) (hm : 0 < m) (q : QFRelFormula (.large :: ctx)) :
      APC1Extra (bigDisj ctx (m + 1) (fun k => .conj (.surjGeL q k m) (.surjLeL q (k + 1) m)))
  | surjLargeHalf (ctx : List SortTy) :
      APC1Extra (.conj (.surjGeL (.isRight (.var .here)) 1 2)
        (.surjLeL (.isRight (.var .here)) 1 2))

/-- Syntactic proof system for `PV_1` in the two-sorted oracle language. -/
abbrev PV1Proof {ctx : List SortTy} := BoundedLogicProof PV1Extra (ctx := ctx)
/-- Syntactic proof system for `APX_1` (`PV_1` extended with approximate-counting axioms). -/
abbrev APX1Proof {ctx : List SortTy} := BoundedLogicProof APX1Extra (ctx := ctx)
/-- Syntactic proof system for `APC_1` (`PV_1` extended with `dWPHP` and finite covering existence). -/
abbrev APC1Proof {ctx : List SortTy} := BoundedLogicProof APC1Extra (ctx := ctx)

/-- **`APX_1` Axiom Derivation in `APC_1` (`apx1_axioms_derivable_in_apc1`):**
Every `APX_1` approximate-counting axiom translates under `compileToAPC1` to a provable `APC_1`
(`dWPHP` + covering) theorem. -/
theorem apx1_axioms_derivable_in_apc1 {ctx : List SortTy} {φ : RelFormula ctx}
    (h : APX1Extra φ) : APC1Proof [] (compileToAPC1 φ) := by
  cases h with
  | normBotS m => exact .extra (.surjNormBotS ctx m)
  | normTopS m => exact .extra (.surjNormTopS ctx m)
  | normTopSLe m => exact .extra (.surjNormTopSLe ctx m)
  | normBotSGe m => exact .extra (.surjNormBotSGe ctx m)
  | normBotL m => exact .extra (.surjNormBotL ctx m)
  | normTopL m => exact .extra (.surjNormTopL ctx m)
  | consistencyS hm hlt q => exact .extra (.dwphpConsistencyS hm hlt q)
  | consistencyL hm hlt q => exact .extra (.dwphpConsistencyL hm hlt q)
  | consistencySS hm hlt q => exact .extra (.dwphpConsistencySS hm hlt q)
  | monoGeS q₁ q₂ k m => exact .extra (.surjMonoGeS q₁ q₂ k m)
  | monoLeS q₁ q₂ k m => exact .extra (.surjMonoLeS q₁ q₂ k m)
  | monoGeL q₁ q₂ k m => exact .extra (.surjMonoGeL q₁ q₂ k m)
  | monoLeL q₁ q₂ k m => exact .extra (.surjMonoLeL q₁ q₂ k m)
  | unionS q₁ q₂ k₁ k₂ m => exact .extra (.surjUnionS q₁ q₂ k₁ k₂ m)
  | unionL q₁ q₂ k₁ k₂ m => exact .extra (.surjUnionL q₁ q₂ k₁ k₂ m)
  | disjointS k₁ k₂ hi m hm hlt q₁ q₂ => exact .extra (.dwphpDisjointS k₁ k₂ hi m hm hlt q₁ q₂)
  | disjointL k₁ k₂ hi m hm hlt q₁ q₂ => exact .extra (.dwphpDisjointL k₁ k₂ hi m hm hlt q₁ q₂)
  | complGeS k m hk q => exact .extra (.surjComplGeS k m hk q)
  | complLeS k m hk q => exact .extra (.surjComplLeS k m hk q)
  | complGeL k m hk q => exact .extra (.surjComplGeL k m hk q)
  | complLeL k m hk q => exact .extra (.surjComplLeL k m hk q)
  | fubiniGe r k m => exact .extra (.surjFubiniGe r k m)
  | fubiniLe r k m => exact .extra (.surjFubiniLe r k m)
  | fubiniMarkov k u m hm hlt r => exact .extra (.dwphpFubiniMarkov k u m hm hlt r)
  | witnessS hk hm q => exact .extra (.dwphpWitnessS hk hm q)
  | witnessL hk hm q => exact .extra (.dwphpWitnessL hk hm q)
  | approxExistsS m hm q =>
      rw [compileToAPC1_bigDisj]
      exact .extra (.surjApproxExistsS m hm q)
  | approxExistsL m hm q =>
      rw [compileToAPC1_bigDisj]
      exact .extra (.surjApproxExistsL m hm q)
  | largeHalf => exact .extra (.surjLargeHalf ctx)

private theorem mem_cons_mono {α : Type} {x : α} {l₁ l₂ : List α}
    (h : ∀ y ∈ l₁, y ∈ l₂) : ∀ y ∈ x :: l₁, y ∈ x :: l₂ := fun y hy =>
  (List.mem_cons.mp hy).elim (fun hxy => hxy ▸ List.mem_cons_self)
    (fun hmem => List.mem_cons_of_mem _ (h y hmem))

private theorem mem_map_mono {α β : Type} (f : α → β) {l₁ l₂ : List α}
    (h : ∀ y ∈ l₁, y ∈ l₂) : ∀ z ∈ l₁.map f, z ∈ l₂.map f := fun _ hz =>
  let ⟨y, hy, heq⟩ := List.mem_map.mp hz
  heq ▸ List.mem_map.mpr ⟨y, h y hy, rfl⟩

private theorem apc1Proof_weaken {ctx : List SortTy} {Γ Δ : List (RelFormula ctx)} {φ : RelFormula ctx}
    (hsub : ∀ ψ ∈ Γ, ψ ∈ Δ) (π : APC1Proof Γ φ) : APC1Proof Δ φ := by
  induction π with
  | extra hex => exact .extra hex
  | ax hmem => exact .ax (hsub _ hmem)
  | botE _ ih => exact .botE (ih hsub)
  | topI => exact .topI
  | negI _ ih => exact .negI (ih (mem_cons_mono hsub))
  | negE _ _ ih1 ih2 => exact .negE (ih1 hsub) (ih2 hsub)
  | andI _ _ ih1 ih2 => exact .andI (ih1 hsub) (ih2 hsub)
  | andEL _ ih => exact .andEL (ih hsub)
  | andER _ ih => exact .andER (ih hsub)
  | orIL _ ih => exact .orIL (ih hsub)
  | orIR _ ih => exact .orIR (ih hsub)
  | orE _ _ _ ih0 ih1 ih2 => exact .orE (ih0 hsub) (ih1 (mem_cons_mono hsub)) (ih2 (mem_cons_mono hsub))
  | impI _ ih => exact .impI (ih (mem_cons_mono hsub))
  | impE _ _ ih1 ih2 => exact .impE (ih1 hsub) (ih2 hsub)
  | allSI _ ih => exact .allSI (ih (mem_map_mono weakenF hsub))
  | allSE t _ ih => exact .allSE t (ih hsub)
  | exSI t _ ih => exact .exSI t (ih hsub)
  | exSE _ _ ih1 ih2 => exact .exSE (ih1 hsub) (ih2 (mem_cons_mono (mem_map_mono weakenF hsub)))
  | allLI _ ih => exact .allLI (ih (mem_map_mono weakenF hsub))
  | allLE t _ ih => exact .allLE t (ih hsub)
  | exLI t _ ih => exact .exLI t (ih hsub)
  | exLE _ _ ih1 ih2 => exact .exLE (ih1 hsub) (ih2 (mem_cons_mono (mem_map_mono weakenF hsub)))
  | eqReflS t => exact .eqReflS t
  | eqReflL t => exact .eqReflL t
  | eqSubstS t₁ t₂ φ _ _ ih1 ih2 => exact .eqSubstS t₁ t₂ φ (ih1 hsub) (ih2 hsub)
  | eqSubstL t₁ t₂ φ _ _ ih1 ih2 => exact .eqSubstL t₁ t₂ φ (ih1 hsub) (ih2 hsub)
  | qfEM q => exact .qfEM q
  | qfNegIntro q => exact .qfNegIntro q
  | qfNegElim q => exact .qfNegElim q
  | qfConjIntro q₁ q₂ => exact .qfConjIntro q₁ q₂
  | qfConjElim q₁ q₂ => exact .qfConjElim q₁ q₂
  | qfDisjIntro q₁ q₂ => exact .qfDisjIntro q₁ q₂
  | qfDisjElim q₁ q₂ => exact .qfDisjElim q₁ q₂
  | qfImplIntro q₁ q₂ => exact .qfImplIntro q₁ q₂
  | qfImplElim q₁ q₂ => exact .qfImplElim q₁ q₂
  | twoCopyIn0Fst t => exact .twoCopyIn0Fst t
  | twoCopyIn1Fst t => exact .twoCopyIn1Fst t
  | twoCopyIsRightIn0 t => exact .twoCopyIsRightIn0 t
  | twoCopyIsRightIn1 t => exact .twoCopyIsRightIn1 t
  | twoCopyCases t => exact .twoCopyCases t

private theorem compileToAPC1_weakenF {ctx : List SortTy} {u : SortTy} (φ : RelFormula ctx) :
    compileToAPC1 (weakenF (u := u) φ) = weakenF (u := u) (compileToAPC1 φ) :=
  compileToAPC1_renameF (fun {s} m => @Member.there s u ctx m) φ

private theorem compileToAPC1_substOneF {ctx : List SortTy} {u : SortTy}
    (t : RelTerm ctx u) (φ : RelFormula (u :: ctx)) :
    compileToAPC1 (substOneF t φ) = substOneF t (compileToAPC1 φ) :=
  compileToAPC1_substF _ _

private theorem map_weakenF_compileToAPC1 {ctx : List SortTy} (u : SortTy) (xs : List (RelFormula ctx)) :
    List.map (weakenF (u := u)) (List.map compileToAPC1 xs) =
      List.map compileToAPC1 (List.map (weakenF (u := u)) xs) := by
  rw [List.map_map, List.map_map]
  congr 1; funext x; exact (compileToAPC1_weakenF x).symm

/-- **`I13a` Main Inclusion Theorem (`apx1_subseteq_apc1`, `[propext, Quot.sound]`):**
Every derivation in `APX_1` embeds constructively into `APC_1` (`PV_1 + dWPHP`). -/
theorem apx1_subseteq_apc1 {ctx : List SortTy} {Γ : List (RelFormula ctx)} {φ : RelFormula ctx}
    (π : APX1Proof Γ φ) : APC1Proof (Γ.map compileToAPC1) (compileToAPC1 φ) := by
  induction π with
  | extra hex =>
      exact apc1Proof_weaken (fun _ h => by cases h) (apx1_axioms_derivable_in_apc1 hex)
  | ax hmem => exact .ax (List.mem_map.mpr ⟨_, hmem, rfl⟩)
  | botE _ ih => exact .botE ih
  | topI => exact .topI
  | negI _ ih => exact .negI ih
  | negE _ _ ih1 ih2 => exact .negE ih1 ih2
  | andI _ _ ih1 ih2 => exact .andI ih1 ih2
  | andEL _ ih => exact .andEL ih
  | andER _ ih => exact .andER ih
  | orIL _ ih => exact .orIL ih
  | orIR _ ih => exact .orIR ih
  | orE _ _ _ ih0 ih1 ih2 => exact .orE ih0 ih1 ih2
  | impI _ ih => exact .impI ih
  | impE _ _ ih1 ih2 => exact .impE ih1 ih2
  | allSI _ ih => refine .allSI ?_; rw [map_weakenF_compileToAPC1]; exact ih
  | allSE t _ ih => rw [compileToAPC1_substOneF]; exact .allSE t ih
  | exSI t _ ih => refine .exSI t ?_; rw [← compileToAPC1_substOneF]; exact ih
  | exSE _ _ ih1 ih2 =>
      refine .exSE ih1 ?_; rw [map_weakenF_compileToAPC1, ← compileToAPC1_weakenF]; exact ih2
  | allLI _ ih => refine .allLI ?_; rw [map_weakenF_compileToAPC1]; exact ih
  | allLE t _ ih => rw [compileToAPC1_substOneF]; exact .allLE t ih
  | exLI t _ ih => refine .exLI t ?_; rw [← compileToAPC1_substOneF]; exact ih
  | exLE _ _ ih1 ih2 =>
      refine .exLE ih1 ?_; rw [map_weakenF_compileToAPC1, ← compileToAPC1_weakenF]; exact ih2
  | eqReflS t => exact .eqReflS t
  | eqReflL t => exact .eqReflL t
  | eqSubstS t₁ t₂ φ _ _ ih1 ih2 =>
      rw [compileToAPC1_substOneF]
      refine .eqSubstS t₁ t₂ (compileToAPC1 φ) ih1 ?_
      rwa [← compileToAPC1_substOneF]
  | eqSubstL t₁ t₂ φ _ _ ih1 ih2 =>
      rw [compileToAPC1_substOneF]
      refine .eqSubstL t₁ t₂ (compileToAPC1 φ) ih1 ?_
      rwa [← compileToAPC1_substOneF]
  | qfEM q => exact .qfEM q
  | qfNegIntro q => exact .qfNegIntro q
  | qfNegElim q => exact .qfNegElim q
  | qfConjIntro q₁ q₂ => exact .qfConjIntro q₁ q₂
  | qfConjElim q₁ q₂ => exact .qfConjElim q₁ q₂
  | qfDisjIntro q₁ q₂ => exact .qfDisjIntro q₁ q₂
  | qfDisjElim q₁ q₂ => exact .qfDisjElim q₁ q₂
  | qfImplIntro q₁ q₂ => exact .qfImplIntro q₁ q₂
  | qfImplElim q₁ q₂ => exact .qfImplElim q₁ q₂
  | twoCopyIn0Fst t => exact .twoCopyIn0Fst t
  | twoCopyIn1Fst t => exact .twoCopyIn1Fst t
  | twoCopyIsRightIn0 t => exact .twoCopyIsRightIn0 t
  | twoCopyIsRightIn1 t => exact .twoCopyIsRightIn1 t
  | twoCopyCases t => exact .twoCopyCases t

/-- Concrete finite `RelStructure` over `Fin N` and `Fin N × Bool` (`N ≥ 1`), where `Surj*` uses
Jeřábek's `dWPHP` coverings and `Approx*` uses exact `countPred`. -/
def finiteRelStructure (N : Nat) (hN : 0 < N)
    (f : Fin N → Fin N × Bool) (g : Fin N × Bool → Fin N)
    (pS : Nat → Fin N → Bool) (pL : Nat → Fin N × Bool → Bool) : RelStructure where
  Small := Fin N
  Large := Fin N × Bool
  decEqS := inferInstance
  decEqL := inferInstance
  in0 x := (x, false)
  in1 x := (x, true)
  fst p := p.1
  isRightB p := p.2
  in0_fst _ := rfl
  in1_fst _ := rfl
  isRight_in0 _ := rfl
  isRight_in1 _ := rfl
  large_cases y := by cases yb : y.2 with | false => exact Or.inl ⟨rfl, Prod.ext rfl yb⟩ | true => exact Or.inr ⟨rfl, Prod.ext rfl yb⟩
  f := f
  g := g
  predS := pS
  predL := pL
  approxGeS P num den := num * N ≤ den * countPred P
  approxLeS P num den := den * countPred P ≤ num * N
  approxGeL P num den := num * (2 * N) ≤ den * countPred (fun z : Fin (2 * N) => P (finSnd hN z, (finFst hN z).val == 1))
  approxLeL P num den := den * countPred (fun z : Fin (2 * N) => P (finSnd hN z, (finFst hN z).val == 1)) ≤ num * (2 * N)
  approxGeSS R num den := num * (N * N) ≤ den * countPred (fun z : Fin (N * N) => R (finSnd hN z) (finFst hN z))
  approxLeSS R num den := den * countPred (fun z : Fin (N * N) => R (finSnd hN z) (finFst hN z)) ≤ num * (N * N)
  surjGeS P num den := SurjLower P den num
  surjLeS P num den := SurjUpper P den num
  surjGeL P num den := SurjLower (fun z : Fin (2 * N) => P (finSnd hN z, (finFst hN z).val == 1)) den num
  surjLeL P num den := SurjUpper (fun z : Fin (2 * N) => P (finSnd hN z, (finFst hN z).val == 1)) den num
  surjGeSS R num den := SurjLower (fun z : Fin (N * N) => R (finSnd hN z) (finFst hN z)) den num
  surjLeSS R num den := SurjUpper (fun z : Fin (N * N) => R (finSnd hN z) (finFst hN z)) den num

/-- Soundness of **`APC_1`** on every finite `RelStructure` (`[propext, Quot.sound]`). -/
theorem apc1_sound_on_finite (N : Nat) (hN : 0 < N)
    (f : Fin N → Fin N × Bool) (g : Fin N × Bool → Fin N)
    (pS : Nat → Fin N → Bool) (pL : Nat → Fin N × Bool → Bool)
    {φ : RelFormula []} (π : APC1Proof [] φ) :
    RelFormula.eval (finiteRelStructure N hN f g pS pL) (Env.empty _) φ := by
  let M := finiteRelStructure N hN f g pS pL
  have h2N : 0 < 2 * N := Nat.mul_pos Nat.zero_lt_two hN
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have hD := dwphpCoveringPrinciple_holds
  let decodeL : Fin (2 * N) → M.Large := fun z => (finSnd hN z, (finFst hN z).val == 1)
  apply boundedLogicProof_sound M (fun {ctx} ρ ψ hex => by
    cases hex with
    | dwphpMap t =>
        let F : Fin N → Fin (2 * N) := fun x =>
          let y : Fin N × Bool := evalT M (Env.extend (s := .small) ρ x) t
          finPair ⟨if y.2 then 1 else 0, bool_ite_lt_two y.2⟩ y.1
        obtain ⟨z, hz⟩ := finite_no_surjection_of_lt (show N < 2 * N by omega) F
        refine ⟨decodeL z, fun x => ?_⟩
        dsimp only [RelFormula.eval, evalB]
        have heqT : evalT M (Env.extend (s := .small) (Env.extend (s := .large) ρ (decodeL z)) x)
            (renameT (Ren.lift Member.there) t) = evalT M (Env.extend (s := .small) ρ x) t := by
          rw [evalT_rename]
          exact evalT_congr M (fun {s} m => by cases m with | here => rfl | there _ => rfl) t
        have hrhs : evalT M (Env.extend (s := .small) (Env.extend (s := .large) ρ (decodeL z)) x)
            (.var (.there .here)) = decodeL z := rfl
        have hne : evalT M (Env.extend (s := .small) ρ x) t ≠ decodeL z := fun h => by
          apply hz x
          dsimp only [F, decodeL]
          rw [h]
          apply Fin.ext
          change (if (finFst hN z).val == 1 then 1 else 0) * N + (finSnd hN z).val = z.val
          have hbf := (finFst hN z).isLt
          have hite : (if (finFst hN z).val == 1 then 1 else 0) = (finFst hN z).val := by
            rcases Nat.eq_zero_or_pos (finFst hN z).val with h0 | hp
            · rw [h0]; rfl
            · have h1 : (finFst hN z).val = 1 := by omega
              rw [h1]; rfl
          rw [hite]
          exact congrArg Fin.val (finPair_finFst_finSnd hN z)
        rw [heqT, hrhs, decide_eq_false hne]; rfl
    | surjNormBotS m => exact (surj_normalization N m).1
    | surjNormTopS m => exact (surj_normalization N m).2.2.2
    | surjNormTopSLe m => exact (surj_normalization N m).2.2.1
    | surjNormBotSGe m => exact (surj_normalization N m).2.1
    | surjNormBotL m => exact (surj_normalization (2 * N) m).1
    | surjNormTopL m => exact (surj_normalization (2 * N) m).2.2.2
    | dwphpConsistencyS hm hlt q =>
        intro hlo hhi
        have hle := surjLower_le_surjUpper_of_dwphp hD hN hm hlo hhi
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle hlt))
    | dwphpConsistencyL hm hlt q =>
        intro hlo hhi
        have hle := surjLower_le_surjUpper_of_dwphp hD h2N hm hlo hhi
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle hlt))
    | dwphpConsistencySS hm hlt q =>
        intro hlo hhi
        have hle := surjLower_le_surjUpper_of_dwphp hD hNN hm hlo hhi
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle hlt))
    | surjMonoGeS q₁ q₂ k m =>
        intro hall h1
        refine surjLower_mono (fun x hx => ?_) h1
        have himp : (!(evalB M (Env.extend (s := .small) ρ x) q₁) ||
          evalB M (Env.extend (s := .small) ρ x) q₂) = true := hall x
        rw [hx] at himp; exact himp
    | surjMonoLeS q₁ q₂ k m =>
        intro hall h2
        refine surjUpper_mono (fun x hx => ?_) h2
        have himp : (!(evalB M (Env.extend (s := .small) ρ x) q₁) ||
          evalB M (Env.extend (s := .small) ρ x) q₂) = true := hall x
        rw [hx] at himp; exact himp
    | surjMonoGeL q₁ q₂ k m =>
        intro hall h1
        refine surjLower_mono (fun z hz => ?_) h1
        have himp : (!(evalB M (Env.extend (s := .large) ρ (decodeL z)) q₁) ||
          evalB M (Env.extend (s := .large) ρ (decodeL z)) q₂) = true := hall (decodeL z)
        have hz' : evalB M (Env.extend (s := .large) ρ (decodeL z)) q₁ = true := hz
        rw [hz'] at himp; exact himp
    | surjMonoLeL q₁ q₂ k m =>
        intro hall h2
        refine surjUpper_mono (fun z hz => ?_) h2
        have himp : (!(evalB M (Env.extend (s := .large) ρ (decodeL z)) q₁) ||
          evalB M (Env.extend (s := .large) ρ (decodeL z)) q₂) = true := hall (decodeL z)
        have hz' : evalB M (Env.extend (s := .large) ρ (decodeL z)) q₁ = true := hz
        rw [hz'] at himp; exact himp
    | surjUnionS q₁ q₂ k₁ k₂ m =>
        intro h1 h2
        exact surjUpper_or_add h1 h2
    | surjUnionL q₁ q₂ k₁ k₂ m =>
        intro h1 h2
        exact surjUpper_or_add h1 h2
    | dwphpDisjointS k₁ k₂ hi m hm hlt q₁ q₂ =>
        intro hall h1 h2 hhi
        have hle := surjLower_disjoint_add_le_of_dwphp hD hN hm
          (fun x => by have hx := hall x; dsimp only [RelFormula.eval, evalB] at hx; exact hx) h1 h2 hhi
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle hlt))
    | dwphpDisjointL k₁ k₂ hi m hm hlt q₁ q₂ =>
        intro hall h1 h2 hhi
        have hle := surjLower_disjoint_add_le_of_dwphp hD h2N hm
          (fun z => by have hz := hall (decodeL z); dsimp only [RelFormula.eval, evalB] at hz; exact hz) h1 h2 hhi
        exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hle hlt))
    | surjComplGeS k m hk q =>
        intro hhi
        exact (surjLower_not_iff_surjUpper hk _).mpr hhi
    | surjComplLeS k m hk q =>
        intro hlo
        exact (surjLower_not_iff_surjUpper hk _).mp hlo
    | surjComplGeL k m hk q =>
        intro hhi
        exact (surjLower_not_iff_surjUpper hk _).mpr hhi
    | surjComplLeL k m hk q =>
        intro hlo
        exact (surjLower_not_iff_surjUpper hk _).mp hlo
    | surjFubiniGe r k m =>
        intro hslices
        exact surjLower_prod hN hN hslices
    | surjFubiniLe r k m =>
        intro hslices
        exact surjUpper_prod hN hslices
    | dwphpFubiniMarkov k u m hm hlt r =>
        intro hlo hall
        let P : Fin N → Fin N → Bool := fun i j => evalB M (Env.extend (Env.extend ρ i) j) r
        have hlo' : SurjLower (fun z : Fin (N * N) => P (finFst hN z) (finSnd hN z)) m k := hlo
        have hall' : ∀ i : Fin N, SurjUpper (P i) m u := hall
        exact False.elim (surjLower_prod_markov_of_dwphp hD hN hN hm hlo' hlt hall')
    | dwphpWitnessS hk hm q =>
        intro hlo
        exact surjLower_witness_of_dwphp hD hN hm hk hlo
    | dwphpWitnessL hk hm q =>
        intro hlo
        obtain ⟨z, hz⟩ := surjLower_witness_of_dwphp hD h2N hm hk hlo
        exact ⟨decodeL z, hz⟩
    | surjApproxExistsS m hm q =>
        rw [eval_bigDisj]
        obtain ⟨k, hk, hlo, hhi⟩ := finite_surj_approx_exists hN hm (fun x => evalB M (Env.extend (s := .small) ρ x) q)
        exact ⟨k, Nat.lt_succ_of_le hk, hlo, hhi⟩
    | surjApproxExistsL m hm q =>
        rw [eval_bigDisj]
        obtain ⟨k, hk, hlo, hhi⟩ := finite_surj_approx_exists h2N hm
          (fun z => evalB M (Env.extend (s := .large) ρ (decodeL z)) q)
        exact ⟨k, Nat.lt_succ_of_le hk, hlo, hhi⟩
    | surjLargeHalf =>
        have hcount : countPred (fun z : Fin (2 * N) =>
            evalB M (Env.extend ρ (decodeL z)) (.isRight (.var .here))) = N := by
          let p := fun z : Fin (2 * N) =>
            evalB M (Env.extend ρ (decodeL z)) (.isRight (.var .here))
          change countPred p = N
          have hp_eq : ∀ z : Fin (2 * N), p z = ((finFst hN z).val == 1) := fun _ => rfl
          let b1List : List (Fin (2 * N)) := (List.finRange N).map (fun x => finPair ⟨1, Nat.one_lt_two⟩ x)
          have hb1_len : b1List.length = N := by rw [List.length_map, List.length_finRange]
          have hb1_nd : b1List.Nodup :=
            (List.nodup_finRange N).map fun _ _ heq => by
              simpa only [finSnd_finPair] using congrArg (finSnd hN) heq
          have hsub1 : ((List.finRange (2 * N)).filter p).length ≤ b1List.length := by
            apply nodup_length_le_of_subset _ _ ((List.nodup_finRange _).filter _)
            intro z hz
            rw [List.mem_filter] at hz
            have hpz : ((finFst hN z).val == 1) = true := by simpa only [hp_eq] using hz.2
            have h1 : finFst hN z = ⟨1, Nat.one_lt_two⟩ := Fin.ext (beq_iff_eq.mp hpz)
            rw [List.mem_map]
            refine ⟨finSnd hN z, List.mem_finRange _, ?_⟩
            rw [← h1, finPair_finFst_finSnd]
          have hsub2 : b1List.length ≤ ((List.finRange (2 * N)).filter p).length := by
            apply nodup_length_le_of_subset _ _ hb1_nd
            intro z hz
            rw [List.mem_map] at hz
            rcases hz with ⟨x, _, rfl⟩
            rw [List.mem_filter]
            refine ⟨List.mem_finRange _, ?_⟩
            rw [hp_eq, finFst_finPair]
            rfl
          unfold countPred
          exact Nat.le_antisymm (Nat.le_trans hsub1 (Nat.le_of_eq hb1_len))
            (Nat.le_trans (Nat.le_of_eq hb1_len.symm) hsub2)
        have hb := concrete_approx_bounds_of_countPred h2N Nat.zero_lt_two (k := 1)
          (fun z : Fin (2 * N) => evalB M (Env.extend ρ (decodeL z)) (.isRight (.var .here)))
        have heq_mul : 1 * (2 * N) = N * 2 := by rw [Nat.one_mul, Nat.mul_comm]
        refine ⟨hb.1 (by rw [hcount, heq_mul]) (Nat.le_succ 1),
          hb.2 (by rw [hcount, heq_mul])⟩)
    π (Env.empty _) (fun _ h => nomatch h)

/-! ## Section 4 (`I13b` Combinatorics & Query Complexity): Unconditional `rwPHP`, Bounded-Query Failure, & `APC_1 ⊢ rwPHP` -/

/-- An instance of the **Retraction Weak Pigeonhole Principle (`rwPHP(n, m)`)**:
`f : {0,1}^n → {0,1}^m`, `g : {0,1}^m → {0,1}^n` (`n < m`). -/
structure RWPHPInstance (n m : Nat) where
  f : BitWord n → BitWord m
  g : BitWord m → BitWord n

/-- Literal `TTWord` (`List Bool`) representation of `rwPHP(n, m)`. -/
structure RWPHPTupleInstance (n m : Nat) where
  f : TTWord → TTWord
  g : TTWord → TTWord
  f_len : ∀ w : TTWord, w.length = n → (f w).length = m
  g_len : ∀ w : TTWord, w.length = m → (g w).length = n

/-- Exact count of valid `rwPHP` witnesses `y ∈ {0,1}^m` (`f (g y) ≠ y`). -/
def rwphpCount {n m : Nat} (inst : RWPHPInstance n m) : Nat :=
  countPred (fun y : BitWord m => decide (inst.f (inst.g y) ≠ y))

private theorem list_nodup_map_on {α β : Type} (f : α → β) :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b) → (l.map f).Nodup
  | [], _, _ => List.Pairwise.nil
  | a :: l, hnd, hinj => by
      simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨fun hmem => ?_, list_nodup_map_on f hnd.2 fun x hx y hy =>
        hinj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)⟩
      rcases List.mem_map.mp hmem with ⟨b, hb, hfb⟩
      exact hnd.1 (hinj b (List.mem_cons_of_mem _ hb) a List.mem_cons_self hfb ▸ hb)

/-- **Quantitative Witness-Density Bound (`rwphp_witness_count_lower_bound`, `[propext, Quot.sound]`):**
At least `2 ^ m - 2 ^ n` points `y ∈ {0,1}^m` satisfy `f (g y) ≠ y`. -/
theorem rwphp_witness_count_lower_bound {n m : Nat} (inst : RWPHPInstance n m) :
    2 ^ m ≤ 2 ^ n + rwphpCount inst := by
  let fixedYs : List (BitWord m) :=
    (List.finRange (2 ^ m)).filter (fun y => decide (inst.f (inst.g y) = y))
  have hfixed_nd : fixedYs.Nodup := (List.nodup_finRange _).filter _
  have hg_inj : ∀ y₁ ∈ fixedYs, ∀ y₂ ∈ fixedYs, inst.g y₁ = inst.g y₂ → y₁ = y₂ := by
    intro y₁ hy₁ y₂ hy₂ hgeq
    have h1 : inst.f (inst.g y₁) = y₁ := decide_eq_true_eq.mp (List.mem_filter.mp hy₁).2
    have h2 : inst.f (inst.g y₂) = y₂ := decide_eq_true_eq.mp (List.mem_filter.mp hy₂).2
    rw [hgeq] at h1
    exact h1.symm.trans h2
  have hmap_nd : (fixedYs.map inst.g).Nodup :=
    list_nodup_map_on inst.g hfixed_nd hg_inj
  have hle_n : fixedYs.length ≤ 2 ^ n := by
    have hsub := nodup_length_le_of_subset (fixedYs.map inst.g) (List.finRange (2 ^ n)) hmap_nd
      (fun x _ => List.mem_finRange x)
    simpa only [List.length_map, List.length_finRange] using hsub
  have hadd := countPred_add_not (fun y : BitWord m => decide (inst.f (inst.g y) ≠ y))
  have hnot_eq : countPred (fun y : BitWord m => !decide (inst.f (inst.g y) ≠ y)) = fixedYs.length := by
    unfold countPred fixedYs
    congr 1
    apply List.filter_congr
    intro y _
    by_cases h : inst.f (inst.g y) = y
    · simp only [ne_eq, h, not_true_eq_false, decide_false, Bool.not_false, decide_true]
    · simp only [ne_eq, h, not_false_eq_true, decide_true, Bool.not_true, decide_false]
  rw [hnot_eq] at hadd
  change rwphpCount inst + fixedYs.length = 2 ^ m at hadd
  omega

/-- **Unconditional Choice-Free Finite Totality (`rwphp_total_choice_free`, `[propext, Quot.sound]`):**
For any `n < m` and any `f : {0,1}^n → {0,1}^m`, `g : {0,1}^m → {0,1}^n`, there exists `y ∈ {0,1}^m`
such that `f (g y) ≠ y`. -/
theorem rwphp_total_choice_free {n m : Nat} (hnm : n < m) (inst : RWPHPInstance n m) :
    ∃ y : BitWord m, inst.f (inst.g y) ≠ y := by
  have hpow : 2 ^ n < 2 ^ m := nat_two_pow_lt_pow hnm
  have hcnt := rwphp_witness_count_lower_bound inst
  obtain ⟨y, hy⟩ := exists_of_countPred_pos (by omega : 0 < rwphpCount inst)
  exact ⟨y, decide_eq_true_eq.mp hy⟩

/-- Choice-free totality of `rwPHP` in the tight `n → n + 1` bit-length regime. -/
theorem rwphp_total_succ (n : Nat) (inst : RWPHPInstance n (n + 1)) :
    ∃ y : BitWord (n + 1), inst.f (inst.g y) ≠ y :=
  rwphp_total_choice_free (Nat.lt_succ_self n) inst

/-- Choice-free totality of `rwPHP` in the doubling `n → 2 * n` bit-length regime (for `n ≥ 1`). -/
theorem rwphp_total_double {n : Nat} (hn : 1 ≤ n) (inst : RWPHPInstance n (2 * n)) :
    ∃ y : BitWord (2 * n), inst.f (inst.g y) ≠ y :=
  rwphp_total_choice_free (by omega) inst

private theorem bitWordToTTWord_ttWordToNat :
    ∀ (w : TTWord) (hw : ttWordToNat w < 2 ^ w.length),
      bitWordToTTWord w.length ⟨ttWordToNat w, hw⟩ = w
  | [], _ => rfl
  | b :: bs, hw => by
      have ih := bitWordToTTWord_ttWordToNat bs (ttWordToNat_lt_two_pow bs)
      let v := ttWordToNat (b :: bs)
      have hv_false : b = false → v = 2 * ttWordToNat bs := fun hb => by
        subst hb; exact Nat.zero_add _
      have hv_true : b = true → v = 1 + 2 * ttWordToNat bs := fun hb => by
        subst hb; rfl
      have hmod : decide (v % 2 = 1) = b := by
        cases hb : b
        · rw [hv_false hb]; exact decide_eq_false (by omega)
        · rw [hv_true hb]; exact decide_eq_true (by omega)
      have hdiv : v / 2 = ttWordToNat bs := by
        cases hb : b
        · rw [hv_false hb]; omega
        · rw [hv_true hb]; omega
      have hfin : (⟨v / 2, by
            have hx : v < 2 ^ bs.length * 2 := Nat.lt_of_lt_of_eq hw (Nat.pow_succ 2 bs.length)
            rw [Nat.mul_comm] at hx; exact nat_div_lt_of_lt_mul hx⟩ : BitWord bs.length) =
            ⟨ttWordToNat bs, ttWordToNat_lt_two_pow bs⟩ := Fin.ext hdiv
      simp only [List.length_cons, bitWordToTTWord]
      change decide (v % 2 = 1) :: bitWordToTTWord bs.length _ = b :: bs
      rw [hmod, hfin, ih]

private theorem bitWordToTTWord_cast {a b : Nat} (hab : a = b) (v : Nat)
    (ha : v < 2 ^ a) (hb : v < 2 ^ b) :
    bitWordToTTWord a ⟨v, ha⟩ = bitWordToTTWord b ⟨v, hb⟩ := by
  subst hab; rfl

/-- Choice-free totality of `rwPHP` over explicit `TTWord` (`List Bool`) bitstrings whenever `n < m`. -/
theorem rwphp_total_ttword {n m : Nat} (hnm : n < m) (inst : RWPHPTupleInstance n m) :
    ∃ y : TTWord, y.length = m ∧ inst.f (inst.g y) ≠ y := by
  let bitInst : RWPHPInstance n m :=
    { f := fun x => ⟨ttWordToNat (inst.f (bitWordToTTWord n x)),
          Nat.lt_of_lt_of_eq (ttWordToNat_lt_two_pow _)
            (congrArg (2 ^ ·) (inst.f_len _ (bitWordToTTWord_length n x)))⟩
      g := fun y => ⟨ttWordToNat (inst.g (bitWordToTTWord m y)),
          Nat.lt_of_lt_of_eq (ttWordToNat_lt_two_pow _)
            (congrArg (2 ^ ·) (inst.g_len _ (bitWordToTTWord_length m y)))⟩ }
  obtain ⟨y, hy⟩ := rwphp_total_choice_free hnm bitInst
  let yw := bitWordToTTWord m y
  refine ⟨yw, bitWordToTTWord_length m y, fun heq => hy ?_⟩
  apply Fin.ext
  have hgw_len := inst.g_len yw (bitWordToTTWord_length m y)
  have hgw_lt : ttWordToNat (inst.g yw) < 2 ^ (inst.g yw).length := ttWordToNat_lt_two_pow _
  have hbg : bitWordToTTWord n (bitInst.g y) = inst.g yw := by
    have h1 := bitWordToTTWord_ttWordToNat (inst.g yw) hgw_lt
    dsimp only [bitInst]
    have hgw_n : ttWordToNat (inst.g yw) < 2 ^ n :=
      Nat.lt_of_lt_of_eq hgw_lt (congrArg (2 ^ ·) hgw_len)
    exact (bitWordToTTWord_cast hgw_len.symm (ttWordToNat (inst.g yw)) hgw_n hgw_lt).trans h1
  change ttWordToNat (inst.f (bitWordToTTWord n (bitInst.g y))) = y.val
  rw [hbg, heq]
  exact ttWordToNat_bitWordToTTWord m y

/-- **`APC_1` Proves `rwPHP` (`apc1_proves_rwphp`, `[propext, Quot.sound]`):**
Derives `rwphpSentence` inside `APC1Proof` directly from `dwphpMap` (`dWPHP`). -/
theorem apc1_proves_rwphp : APC1Proof [] rwphpSentence :=
  .exLE (.extra (.dwphpMap (.fApp (.var .here))))
    (.exLI (.var .here) (.allSE (.gApp (.var .here)) (.ax List.mem_cons_self)))

/-! ### Finite-Approximation Partial Bijections & Bounded-Query Lower Bounds (`I13b`) -/

/-- Finite partial bijection between subsets of `{0,1}^n` (`BitWord n`) and `{0,1}^m` (`BitWord m`). -/
structure PartialBijection (n m : Nat) where
  pairs : List (BitWord n × BitWord m)
  fst_nodup : (pairs.map Prod.fst).Nodup
  snd_nodup : (pairs.map Prod.snd).Nodup

/-- The empty partial bijection with no committed `(x, y)` pairs. -/
def PartialBijection.empty (n m : Nat) : PartialBijection n m where
  pairs := []
  fst_nodup := List.nodup_nil
  snd_nodup := List.nodup_nil

/-- Looks up the forward image `f(x)` recorded in partial bijection `p`, if any. -/
def PartialBijection.lookupF {n m : Nat} (p : PartialBijection n m) (x : BitWord n) :
    Option (BitWord m) :=
  (p.pairs.find? (fun pair => decide (pair.1 = x))).map Prod.snd

/-- Looks up the backward preimage `g(y)` recorded in partial bijection `p`, if any. -/
def PartialBijection.lookupG {n m : Nat} (p : PartialBijection n m) (y : BitWord m) :
    Option (BitWord n) :=
  (p.pairs.find? (fun pair => decide (pair.2 = y))).map Prod.fst

private theorem list_find?_some {α : Type} (p : α → Bool) :
    ∀ {l : List α} {a : α}, l.find? p = some a → p a = true
  | [], _, h => by cases h
  | x :: xs, a, h => by
      dsimp only [List.find?] at h
      cases hx : p x with
      | true =>
          rw [hx] at h; cases h; exact hx
      | false =>
          rw [hx] at h; exact list_find?_some p h

private theorem list_pair_eq_of_fst_nodup {α β : Type} :
    ∀ (l : List (α × β)), (l.map Prod.fst).Nodup →
      ∀ {pair : α × β} {x : α} {y : β}, pair ∈ l → (x, y) ∈ l → pair.1 = x → pair = (x, y)
  | [], _, _, _, _, hm, _, _ => nomatch hm
  | _ :: l, hnd, pair, x, y, hm1, hm2, heq1 => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm1 with rfl | hm1' <;>
        rcases List.mem_cons.mp hm2 with rfl | hm2'
      · rfl
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(x, y), hm2', heq1.symm⟩)
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨pair, hm1', heq1⟩)
      · exact list_pair_eq_of_fst_nodup l hnd.2 hm1' hm2' heq1

private theorem list_pair_eq_of_snd_nodup {α β : Type} :
    ∀ (l : List (α × β)), (l.map Prod.snd).Nodup →
      ∀ {pair : α × β} {x : α} {y : β}, pair ∈ l → (x, y) ∈ l → pair.2 = y → pair = (x, y)
  | [], _, _, _, _, hm, _, _ => nomatch hm
  | _ :: l, hnd, pair, x, y, hm1, hm2, heq2 => by
      rw [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm1 with rfl | hm1' <;>
        rcases List.mem_cons.mp hm2 with rfl | hm2'
      · rfl
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨(x, y), hm2', heq2.symm⟩)
      · exfalso; exact hnd.1 (List.mem_map.mpr ⟨pair, hm1', heq2⟩)
      · exact list_pair_eq_of_snd_nodup l hnd.2 hm1' hm2' heq2

private theorem partialBijection_mem_iff_lookupF {n m : Nat} (p : PartialBijection n m)
    {x : BitWord n} {y : BitWord m} (hmem : (x, y) ∈ p.pairs) :
    p.lookupF x = some y := by
  unfold PartialBijection.lookupF
  cases hf : p.pairs.find? (fun pair => decide (pair.1 = x)) with
  | none =>
      have hnone := List.find?_eq_none.mp hf (x, y) hmem
      exact absurd (decide_eq_true rfl) hnone
  | some pair =>
      have hmem' := List.mem_of_find?_eq_some hf
      have heq1 : pair.1 = x := decide_eq_true_eq.mp (list_find?_some (fun pair : BitWord n × BitWord m => decide (pair.1 = x)) hf)
      have hpair_eq := list_pair_eq_of_fst_nodup p.pairs p.fst_nodup hmem' hmem heq1
      rw [hpair_eq]
      rfl

private theorem partialBijection_mem_iff_lookupG {n m : Nat} (p : PartialBijection n m)
    {x : BitWord n} {y : BitWord m} (hmem : (x, y) ∈ p.pairs) :
    p.lookupG y = some x := by
  unfold PartialBijection.lookupG
  cases hf : p.pairs.find? (fun pair => decide (pair.2 = y)) with
  | none =>
      have hnone := List.find?_eq_none.mp hf (x, y) hmem
      exact absurd (decide_eq_true rfl) hnone
  | some pair =>
      have hmem' := List.mem_of_find?_eq_some hf
      have heq2 : pair.2 = y := decide_eq_true_eq.mp (list_find?_some (fun pair : BitWord n × BitWord m => decide (pair.2 = y)) hf)
      have hpair_eq := list_pair_eq_of_snd_nodup p.pairs p.snd_nodup hmem' hmem heq2
      rw [hpair_eq]
      rfl

/-- Extends partial bijection `p` by pairing fresh domain element `x` with fresh codomain element `y`. -/
def PartialBijection.extend {n m : Nat} (p : PartialBijection n m)
    (x : BitWord n) (y : BitWord m) (hx : x ∉ p.pairs.map Prod.fst)
    (hy : y ∉ p.pairs.map Prod.snd) : PartialBijection n m where
  pairs := (x, y) :: p.pairs
  fst_nodup := List.nodup_cons.mpr ⟨hx, p.fst_nodup⟩
  snd_nodup := List.nodup_cons.mpr ⟨hy, p.snd_nodup⟩

/-- Constructive fresh element finder (`0` `Classical.choice`). -/
private def freshFin {K : Nat} (used : List (Fin K)) (hK : 0 < K) : Fin K :=
  ((List.finRange K).find? (fun x => !(used.any (fun u => decide (u = x))))).getD ⟨0, hK⟩

private theorem freshFin_not_mem {K : Nat} (used : List (Fin K)) (hlen : used.length < K) :
    freshFin used (Nat.lt_of_le_of_lt (Nat.zero_le _) hlen) ∉ used := by
  unfold freshFin
  cases hf : (List.finRange K).find? (fun x => !(used.any (fun u => decide (u = x)))) with
  | some x =>
      simp only [Option.getD_some]
      intro hx
      have hs := List.find?_some hf
      simp only [Bool.not_eq_true'] at hs
      have hany : used.any (fun u => decide (u = x)) = true :=
        List.any_eq_true.mpr ⟨x, hx, decide_eq_true rfl⟩
      rw [hany] at hs; cases hs
  | none =>
      exfalso
      have hsub : ∀ x ∈ List.finRange K, x ∈ used := fun x hx => by
        have hnone := List.find?_eq_none.mp hf x hx
        cases hany : used.any (fun u => decide (u = x)) with
        | false =>
            have hp : (!(used.any (fun u => decide (u = x)))) = true := by rw [hany]; rfl
            exact absurd hp hnone
        | true =>
            obtain ⟨u, hu, heq⟩ := List.any_eq_true.mp hany
            exact (decide_eq_true_eq.mp heq) ▸ hu
      have hle := nodup_length_le_of_subset _ used (List.nodup_finRange K) hsub
      rw [List.length_finRange] at hle
      omega

/-- Choice-free consistent extension step on `x : BitWord n` (pure data, decoupled from proof). -/
private def PartialBijection.ensureF_val {n m : Nat} (p : PartialBijection n m) (x : BitWord n) :
    PartialBijection n m × BitWord m :=
  match hf : p.pairs.find? (fun pair => decide (pair.1 = x)) with
  | some pair => (p, pair.2)
  | none =>
      if hlen : p.pairs.length < 2 ^ m then
        let y := freshFin (p.pairs.map Prod.snd) (Nat.lt_of_le_of_lt (Nat.zero_le _) hlen)
        have hx_nmem : x ∉ p.pairs.map Prod.fst := by
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨pair, hpair, hfst⟩
          have hnone := List.find?_eq_none.mp hf pair hpair
          exact absurd (by rw [hfst]; exact decide_eq_true rfl) hnone
        have hy_nmem : y ∉ p.pairs.map Prod.snd :=
          freshFin_not_mem (p.pairs.map Prod.snd) (by rw [List.length_map]; exact hlen)
        (p.extend x y hx_nmem hy_nmem, y)
      else
        (p, ⟨0, Nat.two_pow_pos m⟩)

private theorem PartialBijection.ensureF_val_spec {n m : Nat} (p : PartialBijection n m)
    (hlen : p.pairs.length < 2 ^ m) (x : BitWord n) :
    (∀ pair ∈ p.pairs, pair ∈ (p.ensureF_val x).1.pairs) ∧
    (p.ensureF_val x).1.pairs.length ≤ p.pairs.length + 1 ∧
    (x, (p.ensureF_val x).2) ∈ (p.ensureF_val x).1.pairs := by
  unfold PartialBijection.ensureF_val
  split
  · case h_1 pair hf =>
    have h1 : pair.1 = x :=
      decide_eq_true_eq.mp (list_find?_some (fun pair : BitWord n × BitWord m => decide (pair.1 = x)) hf)
    refine ⟨fun _ h => h, Nat.le_succ _, ?_⟩
    rw [← h1]; exact List.mem_of_find?_eq_some hf
  · case h_2 hf =>
    rw [dite_eq_left hlen]
    exact ⟨fun _ h => List.mem_cons_of_mem _ h, Nat.le_refl _, List.mem_cons_self⟩

/-- Choice-free consistent extension step on `y : BitWord m` (pure data, decoupled from proof). -/
private def PartialBijection.ensureG_val {n m : Nat} (p : PartialBijection n m) (y : BitWord m) :
    PartialBijection n m × BitWord n :=
  match hf : p.pairs.find? (fun pair => decide (pair.2 = y)) with
  | some pair => (p, pair.1)
  | none =>
      if hlen : p.pairs.length < 2 ^ n then
        let x := freshFin (p.pairs.map Prod.fst) (Nat.lt_of_le_of_lt (Nat.zero_le _) hlen)
        have hy_nmem : y ∉ p.pairs.map Prod.snd := by
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨pair, hpair, hsnd⟩
          have hnone := List.find?_eq_none.mp hf pair hpair
          rw [hsnd] at hnone; exact absurd (decide_eq_true rfl) hnone
        have hx_nmem : x ∉ p.pairs.map Prod.fst :=
          freshFin_not_mem (p.pairs.map Prod.fst) (by rw [List.length_map]; exact hlen)
        (p.extend x y hx_nmem hy_nmem, x)
      else
        (p, ⟨0, Nat.two_pow_pos n⟩)

private theorem PartialBijection.ensureG_val_spec {n m : Nat} (p : PartialBijection n m)
    (hlen : p.pairs.length < 2 ^ n) (y : BitWord m) :
    (∀ pair ∈ p.pairs, pair ∈ (p.ensureG_val y).1.pairs) ∧
    (p.ensureG_val y).1.pairs.length ≤ p.pairs.length + 1 ∧
    ((p.ensureG_val y).2, y) ∈ (p.ensureG_val y).1.pairs := by
  unfold PartialBijection.ensureG_val
  split
  · case h_1 pair hf =>
    have h2 : pair.2 = y :=
      decide_eq_true_eq.mp (list_find?_some (fun pair : BitWord n × BitWord m => decide (pair.2 = y)) hf)
    refine ⟨fun _ h => h, Nat.le_succ _, ?_⟩
    rw [← h2]; exact List.mem_of_find?_eq_some hf
  · case h_2 hf =>
    rw [dite_eq_left hlen]
    exact ⟨fun _ h => List.mem_cons_of_mem _ h, Nat.le_refl _, List.mem_cons_self⟩

/-- Extend a finite partial bijection arbitrarily to a total finite `RWPHPInstance n m`. -/
def completePartialBijection {n m : Nat} (p : PartialBijection n m) : RWPHPInstance n m where
  f x := (p.lookupF x).getD ⟨0, Nat.two_pow_pos m⟩
  g y := (p.lookupG y).getD ⟨0, Nat.two_pow_pos n⟩

/-- Completing partial bijection `p` into a total `RWPHPInstance` preserves every committed `(x, y)` pair in both directions (`f x = y` and `g y = x`). -/
theorem completePartialBijection_mem {n m : Nat} (p : PartialBijection n m)
    {x : BitWord n} {y : BitWord m} (hmem : (x, y) ∈ p.pairs) :
    (completePartialBijection p).f x = y ∧ (completePartialBijection p).g y = x := by
  simp only [completePartialBijection, partialBijection_mem_iff_lookupF p hmem,
    partialBijection_mem_iff_lookupG p hmem, Option.getD_some, and_self]

/-- Adaptive oracle query decision tree outputting a candidate witness `y ∈ {0,1}^m`. -/
inductive RWPHPDecisionTree (n m : Nat) : Type
  | output (y : BitWord m) : RWPHPDecisionTree n m
  | queryF (x : BitWord n) (k : BitWord m → RWPHPDecisionTree n m) : RWPHPDecisionTree n m
  | queryG (y : BitWord m) (k : BitWord n → RWPHPDecisionTree n m) : RWPHPDecisionTree n m

/-- Worst-case query depth of an `rwPHP` decision tree across all possible oracle answers. -/
def RWPHPDecisionTree.depth {n m : Nat} : RWPHPDecisionTree n m → Nat
  | .output _ => 0
  | .queryF _ k =>
      1 + ((List.finRange (2 ^ m)).foldl (fun acc y => Nat.max acc (k y).depth) 0)
  | .queryG _ k =>
      1 + ((List.finRange (2 ^ n)).foldl (fun acc x => Nat.max acc (k x).depth) 0)

private theorem foldl_max_ge_init {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat), init ≤ l.foldl (fun acc x => Nat.max acc (f x)) init
  | [], _ => Nat.le_refl _
  | _ :: l, init => Nat.le_trans (Nat.le_max_left init _) (foldl_max_ge_init f l _)

private theorem mem_le_foldl_max {α : Type} (f : α → Nat) :
    ∀ (l : List α) (init : Nat) {x : α}, x ∈ l →
      f x ≤ l.foldl (fun acc y => Nat.max acc (f y)) init
  | [], _, _, hx => nomatch hx
  | a :: l, init, x, hx => by
      rcases List.mem_cons.mp hx with rfl | hr
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init f l _)
      · exact mem_le_foldl_max f l (Nat.max init (f a)) hr

/-- Any child branch `k y` of a `queryF` node has strictly smaller depth (`(k y).depth + 1 ≤ depth`). -/
theorem RWPHPDecisionTree.queryF_depth_le {n m : Nat} {x : BitWord n}
    {k : BitWord m → RWPHPDecisionTree n m} (y : BitWord m) :
    (k y).depth + 1 ≤ (RWPHPDecisionTree.queryF x k).depth := by
  have hle := mem_le_foldl_max (fun y => (k y).depth) (List.finRange (2 ^ m)) 0 (List.mem_finRange y)
  simp only [RWPHPDecisionTree.depth]
  omega

/-- Any child branch `k x` of a `queryG` node has strictly smaller depth (`(k x).depth + 1 ≤ depth`). -/
theorem RWPHPDecisionTree.queryG_depth_le {n m : Nat} {y : BitWord m}
    {k : BitWord n → RWPHPDecisionTree n m} (x : BitWord n) :
    (k x).depth + 1 ≤ (RWPHPDecisionTree.queryG y k).depth := by
  have hle := mem_le_foldl_max (fun x => (k x).depth) (List.finRange (2 ^ n)) 0 (List.mem_finRange x)
  simp only [RWPHPDecisionTree.depth]
  omega

/-- Executes an `rwPHP` decision tree against oracle instance `inst` and returns its output `BitWord m`. -/
def RWPHPDecisionTree.run {n m : Nat} (inst : RWPHPInstance n m) :
    RWPHPDecisionTree n m → BitWord m
  | .output y => y
  | .queryF x k => (k (inst.f x)).run inst
  | .queryG y k => (k (inst.g y)).run inst

private theorem bud_child {a a' b c D : Nat} (hlen : a' ≤ a + 1) (hd : c + 1 ≤ b) (h : a + b + 1 ≤ D) :
    a' + c + 1 ≤ D := by omega

private theorem len_child {a a' a'' b c : Nat} (hlen1 : a' ≤ a + 1) (hlen2 : a'' ≤ a' + c + 1)
    (hd : c + 1 ≤ b) : a'' ≤ a + b + 1 := by omega

private theorem bud_of_head {a b c D : Nat} (h : a + (b + 1 + c) ≤ D) : a + b + 1 ≤ D := by omega

private theorem bud_of_step {a' a b c D : Nat} (hle : a' ≤ a + b + 1) (h : a + (b + 1 + c) ≤ D) :
    a' + c ≤ D := by omega

/-- Pure computational adversary walk along a decision tree `T` starting from `p`. -/
private def advTreeNext {n m : Nat} :
    RWPHPDecisionTree n m → PartialBijection n m → PartialBijection n m
  | .output y, p => (p.ensureG_val y).1
  | .queryF x k, p =>
      let res := p.ensureF_val x
      advTreeNext (k res.2) res.1
  | .queryG y k, p =>
      let res := p.ensureG_val y
      advTreeNext (k res.2) res.1

private theorem advTreeNext_spec {n m : Nat} (hnm : n ≤ m) :
    ∀ (T : RWPHPDecisionTree n m) (p : PartialBijection n m),
      p.pairs.length + T.depth + 1 ≤ 2 ^ n →
      (∀ pair ∈ p.pairs, pair ∈ (advTreeNext T p).pairs) ∧
      (advTreeNext T p).pairs.length ≤ p.pairs.length + T.depth + 1 ∧
      ∀ inst : RWPHPInstance n m,
        (∀ pair ∈ (advTreeNext T p).pairs, inst.f pair.1 = pair.2 ∧ inst.g pair.2 = pair.1) →
        inst.f (inst.g (T.run inst)) = T.run inst
  | .output y, p, hbud => by
      have hlen : p.pairs.length < 2 ^ n := by dsimp only [RWPHPDecisionTree.depth] at hbud; omega
      obtain ⟨hsub, hlen', hmem⟩ := p.ensureG_val_spec hlen y
      refine ⟨hsub, hlen', fun inst hinst => ?_⟩
      obtain ⟨hf, hg⟩ := hinst ((p.ensureG_val y).2, y) hmem
      simp only [RWPHPDecisionTree.run]; rw [hg, hf]
  | .queryF x k, p, hbud => by
      have h2n_le_2m : 2 ^ n ≤ 2 ^ m := Nat.pow_le_pow_right (Nat.le_succ 1) hnm
      have hd := RWPHPDecisionTree.queryF_depth_le (x := x) (k := k) (p.ensureF_val x).2
      have hlen_m : p.pairs.length < 2 ^ m := by omega
      obtain ⟨hsub1, hlen1, hmem1⟩ := p.ensureF_val_spec hlen_m x
      obtain ⟨hsub2, hlen2, hdef⟩ :=
        advTreeNext_spec hnm (k (p.ensureF_val x).2) (p.ensureF_val x).1 (bud_child hlen1 hd hbud)
      refine ⟨fun pair hp => hsub2 pair (hsub1 pair hp), len_child hlen1 hlen2 hd, fun inst hinst => ?_⟩
      have hf_xy : inst.f x = (p.ensureF_val x).2 := (hinst (x, (p.ensureF_val x).2) (hsub2 _ hmem1)).1
      simp only [RWPHPDecisionTree.run, hf_xy]; exact hdef inst hinst
  | .queryG y k, p, hbud => by
      have hd := RWPHPDecisionTree.queryG_depth_le (y := y) (k := k) (p.ensureG_val y).2
      have hlen_n : p.pairs.length < 2 ^ n := by omega
      obtain ⟨hsub1, hlen1, hmem1⟩ := p.ensureG_val_spec hlen_n y
      have hd := RWPHPDecisionTree.queryG_depth_le (y := y) (k := k) (p.ensureG_val y).2
      obtain ⟨hsub2, hlen2, hdef⟩ :=
        advTreeNext_spec hnm (k (p.ensureG_val y).2) (p.ensureG_val y).1 (bud_child hlen1 hd hbud)
      refine ⟨fun pair hp => hsub2 pair (hsub1 pair hp), len_child hlen1 hlen2 hd, fun inst hinst => ?_⟩
      have hg_yx : inst.g y = (p.ensureG_val y).2 := (hinst ((p.ensureG_val y).2, y) (hsub2 _ hmem1)).2
      simp only [RWPHPDecisionTree.run, hg_yx]; exact hdef inst hinst

/-- **Bounded-Query Lower Bound for Relativized `rwPHP` (`rwphp_query_lower_bound`, `[propext, Quot.sound]`):**
Any adaptive decision tree making `q` queries with `q + 1 ≤ 2 ^ n` (`n ≤ m`) fails to witness
`rwPHP` on an explicit finite oracle instance `inst : RWPHPInstance n m`. -/
theorem rwphp_query_lower_bound {n m : Nat} (hnm : n ≤ m) (T : RWPHPDecisionTree n m)
    (hbud : T.depth + 1 ≤ 2 ^ n) :
    ∃ inst : RWPHPInstance n m, inst.f (inst.g (T.run inst)) = T.run inst := by
  let p' := advTreeNext T (PartialBijection.empty n m)
  have hspec := advTreeNext_spec hnm T (PartialBijection.empty n m)
    (by change 0 + (T.depth + 1) ≤ 2 ^ n; rw [Nat.zero_add]; exact hbud)
  let inst := completePartialBijection p'
  refine ⟨inst, hspec.2.2 inst fun pair hmem => completePartialBijection_mem p' hmem⟩

/-- Sub-`2^(n/2)` query lower bound (`2 ≤ n`, `n ≤ m`). -/
theorem rwphp_half_exp_query_lower_bound {n m : Nat} (_hn : 2 ≤ n) (hnm : n ≤ m)
    (T : RWPHPDecisionTree n m) (hbud : T.depth < 2 ^ (n / 2)) :
    ∃ inst : RWPHPInstance n m, inst.f (inst.g (T.run inst)) = T.run inst := by
  have hpow : 2 ^ (n / 2) ≤ 2 ^ n := Nat.pow_le_pow_right (Nat.le_succ 1) (Nat.div_le_self n 2)
  exact rwphp_query_lower_bound hnm T (by omega)

private def advListNext {n m : Nat} :
    List (RWPHPDecisionTree n m) → PartialBijection n m → PartialBijection n m
  | [], p => p
  | T :: ts, p => advListNext ts (advTreeNext T p)

private theorem advListNext_spec {n m : Nat} (hnm : n ≤ m) :
    ∀ (ts : List (RWPHPDecisionTree n m)) (p : PartialBijection n m),
      p.pairs.length + ts.foldl (fun acc T => acc + (T.depth + 1)) 0 ≤ 2 ^ n →
      (∀ pair ∈ p.pairs, pair ∈ (advListNext ts p).pairs) ∧
      ∀ T ∈ ts, ∀ inst : RWPHPInstance n m,
        (∀ pair ∈ (advListNext ts p).pairs, inst.f pair.1 = pair.2 ∧ inst.g pair.2 = pair.1) →
        inst.f (inst.g (T.run inst)) = T.run inst
  | [], p, _ => ⟨fun _ h => h, fun _ hT => nomatch hT⟩
  | T :: ts, p, hbud => by
      have hfold : (T :: ts).foldl (fun acc x => acc + (x.depth + 1)) 0 =
          (T.depth + 1) + ts.foldl (fun acc x => acc + (x.depth + 1)) 0 := by
        simp only [List.foldl_cons, Nat.zero_add]
        exact foldl_add_init (fun x => x.depth + 1) ts (T.depth + 1)
      have hbud' : p.pairs.length + (T.depth + 1 + ts.foldl (fun acc x => acc + (x.depth + 1)) 0) ≤ 2 ^ n := by
        rw [← hfold]; exact hbud
      obtain ⟨hsub1, hlen1, hdef1⟩ := advTreeNext_spec hnm T p (bud_of_head hbud')
      obtain ⟨hsub2, hdef2⟩ := advListNext_spec hnm ts (advTreeNext T p) (bud_of_step hlen1 hbud')
      refine ⟨fun pair hp => hsub2 pair (hsub1 pair hp), fun T' hT' inst hinst => ?_⟩
      rcases List.mem_cons.mp hT' with rfl | hmem
      · exact hdef1 inst fun pair hmem1 => hinst pair (hsub2 pair hmem1)
      · exact hdef2 T' hmem inst hinst

/-- **Ensemble / Bounded-Witnessing Lower Bound (`apx1_bounded_witnessing_fails_rwphp`, `[propext, Quot.sound]`):**
Even for an arbitrary `k`-candidate family of adaptive query trees `trees : Fin k → RWPHPDecisionTree n m`
whose total query budget `sumFin (fun i => (trees i).depth + 1) ≤ 2 ^ n`, there exists a SINGLE
finite oracle instance `inst : RWPHPInstance n m` on which EVERY candidate `trees i` fails to
witness `rwPHP`! -/
theorem apx1_bounded_witnessing_fails_rwphp {n m k : Nat} (hnm : n ≤ m)
    (trees : Fin k → RWPHPDecisionTree n m)
    (hbud : sumFin (fun i => (trees i).depth + 1) ≤ 2 ^ n) :
    ∃ inst : RWPHPInstance n m, ∀ i : Fin k, inst.f (inst.g ((trees i).run inst)) = (trees i).run inst := by
  let ts := (List.finRange k).map trees
  have hfold_eq : ts.foldl (fun acc T => acc + (T.depth + 1)) 0 =
      sumFin (fun i => (trees i).depth + 1) := by
    simp only [ts, List.foldl_map, sumFin]
  let p' := advListNext ts (PartialBijection.empty n m)
  have hspec := advListNext_spec hnm ts (PartialBijection.empty n m)
    (by change 0 + ts.foldl (fun acc T => acc + (T.depth + 1)) 0 ≤ 2 ^ n
        rw [Nat.zero_add, hfold_eq]; exact hbud)
  let inst := completePartialBijection p'
  refine ⟨inst, fun i => hspec.2 (trees i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    inst (fun pair hmem => completePartialBijection_mem p' hmem)⟩

/-! ## Section 5 (`I13b` Riis Countermodel & Separation): `APX_1 ⊬ rwPHP` & Riis's Criterion (`[propext, Quot.sound]`) -/

/-- Riis's canonical infinite bijection `Nat → Nat × Bool`. -/
def riisF (k : Nat) : Nat × Bool :=
  (k / 2, decide (k % 2 = 1))

/-- Riis's canonical infinite retraction `Nat × Bool → Nat`. -/
def riisG (y : Nat × Bool) : Nat :=
  2 * y.1 + if y.2 then 1 else 0

/-- Right-inverse law for the Riis bijection between `Nat` and `Nat × Bool`: `riisF (riisG y) = y`. -/
theorem riis_fg_id (y : Nat × Bool) : riisF (riisG y) = y := by
  rcases y with ⟨k, (_ | _)⟩
  · simp only [riisG, riisF, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    ext
    · exact Nat.mul_div_right k Nat.zero_lt_two
    · rw [Nat.mul_mod_right]; rfl
  · simp only [riisG, riisF, ↓reduceIte]
    ext
    · rw [Nat.add_comm, Nat.mul_comm 2 k, Nat.add_mul_div_right _ _ Nat.zero_lt_two]
      exact Nat.zero_add k
    · dsimp only; rw [Nat.add_comm (2 * k) 1, Nat.add_mul_mod_self_left]; rfl

/-- Left-inverse law for the Riis bijection between `Nat` and `Nat × Bool`: `riisG (riisF x) = x`. -/
theorem riis_gf_id (x : Nat) : riisG (riisF x) = x := by
  have hdm := Nat.div_add_mod x 2
  rcases Nat.mod_two_eq_zero_or_one x with hm | hm
  · have h2 : (riisF x).2 = false := decide_eq_false (by omega)
    change 2 * (x / 2) + (if (riisF x).2 = true then 1 else 0) = x
    rw [h2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    omega
  · have h2 : (riisF x).2 = true := decide_eq_true hm
    change 2 * (x / 2) + (if (riisF x).2 = true then 1 else 0) = x
    rw [h2]
    simp only [↓reduceIte]
    omega

/-- Constructive count on `{0, ..., N - 1}` for predicates on `Nat`. -/
def countNat (N : Nat) (P : Nat → Bool) : Nat :=
  countPred (fun x : Fin N => P x.val)

/-- Constructive count on `Fin N × Bool` (`2 * N` elements) for predicates on `Nat × Bool`. -/
def countLarge (N : Nat) (P : Nat × Bool → Bool) : Nat :=
  countPred (fun x : Fin N => P (x.val, false)) +
  countPred (fun x : Fin N => P (x.val, true))

/-- Constructive count on `Fin N × Fin N` for binary predicates on `Nat × Nat` (outer `x₂ = finFst`, inner `x₁ = finSnd`). -/
def countProd (N : Nat) (hN : 0 < N) (R : Nat → Nat → Bool) : Nat :=
  countPred (fun z : Fin (N * N) => R (finSnd hN z).val (finFst hN z).val)

private theorem countProd_eq_sumFin_rev {N : Nat} (hN : 0 < N) (R : Nat → Nat → Bool) :
    countProd N hN R = sumFin (fun x : Fin N => countPred (fun y : Fin N => R y.val x.val)) :=
  countPred_pair_flatMap hN (fun x y => R y.val x.val)

/-- **Riis-Style Infinite Countermodel (`riisRwphpCountermodel`, `[propext, Quot.sound]`):**
Models `Small = Nat`, `Large = Nat × Bool`, `f = riisF`, `g = riisG`, with exact `N`-window
normalized measure satisfying ALL `APX_1` approximate counting axioms while refuting `rwPHP` and
`dWPHP`. -/
def riisRwphpCountermodel (N : Nat) (hN : 0 < N)
    (pS : Nat → Nat → Bool := fun _ _ => false)
    (pL : Nat → Nat × Bool → Bool := fun _ _ => false) : RelStructure where
  Small := Nat
  Large := Nat × Bool
  decEqS := inferInstance
  decEqL := inferInstance
  in0 x := (x, false)
  in1 x := (x, true)
  fst p := p.1
  isRightB p := p.2
  in0_fst _ := rfl
  in1_fst _ := rfl
  isRight_in0 _ := rfl
  isRight_in1 _ := rfl
  large_cases y := by cases yb : y.2 with | false => exact Or.inl ⟨rfl, Prod.ext rfl yb⟩ | true => exact Or.inr ⟨rfl, Prod.ext rfl yb⟩
  f := riisF
  g := riisG
  predS := pS
  predL := pL
  approxGeS P num den := num * N ≤ den * countNat N P
  approxLeS P num den := den * countNat N P ≤ num * N
  approxGeL P num den := num * (2 * N) ≤ den * countLarge N P
  approxLeL P num den := den * countLarge N P ≤ num * (2 * N)
  approxGeSS R num den := num * (N * N) ≤ den * countProd N hN R
  approxLeSS R num den := den * countProd N hN R ≤ num * (N * N)
  surjGeS _ _ _ := False
  surjLeS _ _ _ := False
  surjGeL _ _ _ := False
  surjLeL _ _ _ := False
  surjGeSS _ _ _ := False
  surjLeSS _ _ _ := False

/-- Because `riisF` and `riisG` are mutual inverses, `rwphpSentence` is false in `riisRwphpCountermodel N hN`. -/
theorem riisRwphpCountermodel_refutes_rwphp (N : Nat) (hN : 0 < N) :
    ¬ RelFormula.eval (riisRwphpCountermodel N hN) (Env.empty _) rwphpSentence := by
  rintro ⟨y, hy⟩
  dsimp only [RelFormula.eval, evalB] at hy
  have hfg : evalT (riisRwphpCountermodel N hN) (Env.extend (s := .large) (Env.empty _) y)
      (.fApp (.gApp (.var .here))) =
      evalT (riisRwphpCountermodel N hN) (Env.extend (s := .large) (Env.empty _) y) (.var .here) :=
    riis_fg_id y
  rw [hfg, decide_eq_true rfl] at hy
  cases hy

/-- Because `riisF` is surjective onto `Nat × Bool`, `dwphpSentence` is false in `riisRwphpCountermodel N hN`. -/
theorem riisRwphpCountermodel_refutes_dwphp (N : Nat) (hN : 0 < N) :
    ¬ RelFormula.eval (riisRwphpCountermodel N hN) (Env.empty _) dwphpSentence := by
  rintro ⟨y, hy⟩
  have h := hy (riisG y)
  dsimp only [RelFormula.eval, evalB] at h
  have hfg : evalT (riisRwphpCountermodel N hN)
      (Env.extend (s := .small) (Env.extend (s := .large) (Env.empty _) y) (riisG y))
      (.fApp (.var .here)) =
      evalT (riisRwphpCountermodel N hN)
      (Env.extend (s := .small) (Env.extend (s := .large) (Env.empty _) y) (riisG y))
      (.var (.there .here)) :=
    riis_fg_id y
  rw [hfg, decide_eq_true rfl] at h
  cases h

private theorem countLarge_le (N : Nat) (P : Nat × Bool → Bool) :
    countLarge N P ≤ 2 * N := by
  unfold countLarge
  have h0 := countPred_le (fun x : Fin N => P (x.val, false))
  have h1 := countPred_le (fun x : Fin N => P (x.val, true))
  omega

private theorem countLarge_add_not (N : Nat) (P : Nat × Bool → Bool) :
    countLarge N P + countLarge N (fun y => !P y) = 2 * N := by
  unfold countLarge
  have h0 := countPred_add_not (fun x : Fin N => P (x.val, false))
  have h1 := countPred_add_not (fun x : Fin N => P (x.val, true))
  dsimp only at h0 h1 ⊢
  omega

private theorem countLarge_mono (N : Nat) {P Q : Nat × Bool → Bool}
    (h : ∀ y, P y = true → Q y = true) :
    countLarge N P ≤ countLarge N Q := by
  unfold countLarge
  exact Nat.add_le_add
    (countPred_mono fun x hx => h _ hx)
    (countPred_mono fun x hx => h _ hx)

private theorem countLarge_or_le (N : Nat) (P Q : Nat × Bool → Bool) :
    countLarge N (fun y => P y || Q y) ≤ countLarge N P + countLarge N Q := by
  unfold countLarge
  have h0 := countPred_or_le (fun x : Fin N => P (x.val, false)) (fun x : Fin N => Q (x.val, false))
  have h1 := countPred_or_le (fun x : Fin N => P (x.val, true)) (fun x : Fin N => Q (x.val, true))
  dsimp only at h0 h1 ⊢
  omega

private theorem countLarge_or_disjoint (N : Nat) {P Q : Nat × Bool → Bool}
    (hdisj : ∀ y, Bool.not (P y && Q y) = true) :
    countLarge N (fun y => P y || Q y) = countLarge N P + countLarge N Q := by
  unfold countLarge
  have h0 := countPred_or_disjoint (fun x : Fin N => hdisj (x.val, false))
  have h1 := countPred_or_disjoint (fun x : Fin N => hdisj (x.val, true))
  dsimp only at h0 h1 ⊢
  omega

private theorem exists_of_countLarge_pos {N : Nat} {P : Nat × Bool → Bool}
    (hpos : 0 < countLarge N P) : ∃ y : Nat × Bool, P y = true := by
  unfold countLarge at hpos
  rcases Nat.eq_zero_or_pos (countPred (fun x : Fin N => P (x.val, false))) with h0 | hp0
  · rw [h0, Nat.zero_add] at hpos
    obtain ⟨x, hx⟩ := exists_of_countPred_pos hpos
    exact ⟨(x.val, true), hx⟩
  · obtain ⟨x, hx⟩ := exists_of_countPred_pos hp0
    exact ⟨(x.val, false), hx⟩

private theorem sumFin_mul_const {N : Nat} (f : Fin N → Nat) (c : Nat) :
    sumFin (fun x => c * f x) = c * sumFin f := by
  unfold sumFin
  have hgen : ∀ l : List (Fin N),
      l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
    intro l
    induction l with
    | nil => exact (Nat.mul_zero c).symm
    | cons a l ih =>
        simp only [List.foldl_cons, Nat.zero_add]
        rw [foldl_add_init (fun x => c * f x) l (c * f a),
          foldl_add_init f l (f a), ih, Nat.mul_add]
  exact hgen (List.finRange N)

/-- Predicate asserting that `M : RelStructure` satisfies all `APX_1` axioms (`PV_1` + approximate
counting). -/
def IsAPX1Model (M : RelStructure) : Prop :=
  ∀ {ctx : List SortTy} (ρ : Env M ctx) (φ : RelFormula ctx),
    APX1Extra φ → RelFormula.eval M ρ φ

/-- **Every `APX_1` Axiom Holds in `riisRwphpCountermodel` (`[propext, Quot.sound]`):** -/
private theorem riis_approxExists_bounds {c m D : Nat} (hc : c ≤ D) (hD : 0 < D) :
    (c * m) / D ≤ m ∧ ((c * m) / D) * D ≤ m * c ∧ m * c ≤ ((c * m) / D + 1) * D := by
  have hk : (c * m) / D ≤ m := Nat.div_le_of_le_mul (Nat.mul_le_mul_right m hc)
  have hdm := Nat.div_add_mod (c * m) D
  have hmod := Nat.mod_lt (c * m) hD
  refine ⟨hk, ?_, ?_⟩
  · change D * ((c * m) / D) + (c * m) % D = c * m at hdm
    rw [Nat.mul_comm D ((c * m) / D)] at hdm
    rw [Nat.mul_comm m c]
    omega
  · change D * ((c * m) / D) + (c * m) % D = c * m at hdm
    rw [Nat.mul_comm D ((c * m) / D)] at hdm
    rw [Nat.succ_mul, Nat.mul_comm m c]
    omega

private theorem riis_compl_bounds {c m D k c' : Nat}
    (hc : c + c' = D) (hk : k ≤ m) :
    (m * c ≤ k * D ↔ (m - k) * D ≤ m * c') := by
  have hmul : m * c + m * c' = m * D := by rw [← Nat.mul_add, hc]
  have hsub : (m - k) * D + k * D = m * D := by rw [← Nat.add_mul, Nat.sub_add_cancel hk]
  exact ⟨fun h => Nat.le_of_add_le_add_right (show (m - k) * D + k * D ≤ m * c' + k * D by
      rw [hsub, ← hmul, Nat.add_comm (m * c)]; exact Nat.add_le_add_left h (m * c')),
    fun h => Nat.le_of_add_le_add_right (show m * c + m * c' ≤ k * D + m * c' by
      rw [hmul, ← hsub, Nat.add_comm ((m - k) * D)]; exact Nat.add_le_add_left h (k * D))⟩

/-- Every `APX_1` approximate-counting axiom holds in the infinite countermodel `riisRwphpCountermodel N hN`. -/
theorem riisRwphpCountermodel_is_apx1_model (N : Nat) (hN : 0 < N)
    (pS : Nat → Nat → Bool := fun _ _ => false)
    (pL : Nat → Nat × Bool → Bool := fun _ _ => false) :
    IsAPX1Model (riisRwphpCountermodel N hN pS pL) := by
  let M := riisRwphpCountermodel N hN pS pL
  have h2N : 0 < 2 * N := Nat.mul_pos Nat.zero_lt_two hN
  have hNN : 0 < N * N := Nat.mul_pos hN hN
  have monoS {ctx' : List SortTy} {ρ' : Env M ctx'} {q₁ q₂ : QFRelFormula (.small :: ctx')}
      (hall : ∀ x : M.Small, RelFormula.eval M (Env.extend ρ' x) (.qf (.impl q₁ q₂))) :
      countNat N (fun x => evalB M (Env.extend (s := .small) ρ' x) q₁) ≤
        countNat N (fun x => evalB M (Env.extend (s := .small) ρ' x) q₂) :=
    countPred_mono fun x hx => by
      have himp : (!(evalB M (Env.extend (s := .small) ρ' x.val) q₁) ||
        evalB M (Env.extend (s := .small) ρ' x.val) q₂) = true := hall x.val
      rw [show evalB M (Env.extend (s := .small) ρ' x.val) q₁ = true from hx] at himp; exact himp
  have monoL {ctx' : List SortTy} {ρ' : Env M ctx'} {q₁ q₂ : QFRelFormula (.large :: ctx')}
      (hall : ∀ y : M.Large, RelFormula.eval M (Env.extend ρ' y) (.qf (.impl q₁ q₂))) :
      countLarge N (fun y => evalB M (Env.extend (s := .large) ρ' y) q₁) ≤
        countLarge N (fun y => evalB M (Env.extend (s := .large) ρ' y) q₂) :=
    countLarge_mono N fun y hy => by
      have himp : (!(evalB M (Env.extend (s := .large) ρ' y) q₁) ||
        evalB M (Env.extend (s := .large) ρ' y) q₂) = true := hall y
      rw [show evalB M (Env.extend (s := .large) ρ' y) q₁ = true from hy] at himp; exact himp
  intro ctx ρ ψ hex
  cases hex with
  | normBotS m =>
      change m * countNat N (fun _ => false) ≤ 0 * N
      have hz : countNat N (fun _ => false) = 0 := countPred_false N
      rw [hz, Nat.mul_zero, Nat.zero_mul]
  | normTopS m =>
      change m * N ≤ m * countNat N (fun _ => true)
      have ht : countNat N (fun _ => true) = N := countPred_true N
      rw [ht]
  | normTopSLe m =>
      change m * countNat N (fun _ => true) ≤ m * N
      have ht : countNat N (fun _ => true) = N := countPred_true N
      rw [ht]
  | normBotSGe m =>
      change 0 * N ≤ m * countNat N (fun _ => false)
      rw [Nat.zero_mul]; exact Nat.zero_le _
  | normBotL m =>
      change m * countLarge N (fun _ => false) ≤ 0 * (2 * N)
      have hz : countLarge N (fun _ => false) = 0 := by unfold countLarge; rw [countPred_false]
      rw [hz, Nat.mul_zero, Nat.zero_mul]
  | normTopL m =>
      change m * (2 * N) ≤ m * countLarge N (fun _ => true)
      have ht : countLarge N (fun _ => true) = 2 * N := by unfold countLarge; rw [countPred_true]; omega
      rw [ht]
  | consistencyS hm hlt q =>
      intro h1 h2
      have hmul : _ * N ≤ _ * N := Nat.le_trans h1 h2
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_right hmul hN) hlt))
  | consistencyL hm hlt q =>
      intro h1 h2
      have hmul : _ * (2 * N) ≤ _ * (2 * N) := Nat.le_trans h1 h2
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_right hmul h2N) hlt))
  | consistencySS hm hlt q =>
      intro h1 h2
      have hmul : _ * (N * N) ≤ _ * (N * N) := Nat.le_trans h1 h2
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_right hmul hNN) hlt))
  | monoGeS q₁ q₂ k m => exact fun hall h1 => Nat.le_trans h1 (Nat.mul_le_mul_left m (monoS hall))
  | monoLeS q₁ q₂ k m => exact fun hall h2 => Nat.le_trans (Nat.mul_le_mul_left m (monoS hall)) h2
  | monoGeL q₁ q₂ k m => exact fun hall h1 => Nat.le_trans h1 (Nat.mul_le_mul_left m (monoL hall))
  | monoLeL q₁ q₂ k m => exact fun hall h2 => Nat.le_trans (Nat.mul_le_mul_left m (monoL hall)) h2
  | unionS q₁ q₂ k₁ k₂ m =>
      intro h1 h2
      have hmul := Nat.mul_le_mul_left m (countPred_or_le
        (fun x : Fin N => evalB M (Env.extend (s := .small) ρ x.val) q₁)
        (fun x : Fin N => evalB M (Env.extend (s := .small) ρ x.val) q₂))
      rw [Nat.mul_add] at hmul; change m * _ ≤ (k₁ + k₂) * N; rw [Nat.add_mul]
      exact Nat.le_trans hmul (Nat.add_le_add h1 h2)
  | unionL q₁ q₂ k₁ k₂ m =>
      intro h1 h2
      have hmul := Nat.mul_le_mul_left m (countLarge_or_le N
        (fun y => evalB M (Env.extend (s := .large) ρ y) q₁)
        (fun y => evalB M (Env.extend (s := .large) ρ y) q₂))
      rw [Nat.mul_add] at hmul; change m * _ ≤ (k₁ + k₂) * (2 * N); rw [Nat.add_mul]
      exact Nat.le_trans hmul (Nat.add_le_add h1 h2)
  | disjointS k₁ k₂ hi m hm hlt q₁ q₂ =>
      intro hall h1 h2 hhi
      have heq := countPred_or_disjoint fun x : Fin N => by
        have hx := hall x.val; dsimp only [RelFormula.eval, evalB] at hx; exact hx
      have h1' : k₁ * N ≤ m * countPred (fun x : Fin N => evalB M (Env.extend (s := .small) ρ x.val) q₁) := h1
      have h2' : k₂ * N ≤ m * countPred (fun x : Fin N => evalB M (Env.extend (s := .small) ρ x.val) q₂) := h2
      have hhi' : m * countPred (fun x : Fin N => evalB M (Env.extend (s := .small) ρ x.val) q₁ || evalB M (Env.extend (s := .small) ρ x.val) q₂) ≤ hi * N := hhi
      rw [heq, Nat.mul_add] at hhi'
      have hadd := Nat.add_le_add h1' h2'
      rw [← Nat.add_mul] at hadd
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_right (Nat.le_trans hadd hhi') hN) hlt))
  | disjointL k₁ k₂ hi m hm hlt q₁ q₂ =>
      intro hall h1 h2 hhi
      have heq := countLarge_or_disjoint N fun y => by
        have hy := hall y; dsimp only [RelFormula.eval, evalB] at hy; exact hy
      have h1' : k₁ * (2 * N) ≤ m * countLarge N (fun y => evalB M (Env.extend (s := .large) ρ y) q₁) := h1
      have h2' : k₂ * (2 * N) ≤ m * countLarge N (fun y => evalB M (Env.extend (s := .large) ρ y) q₂) := h2
      have hhi' : m * countLarge N (fun y => evalB M (Env.extend (s := .large) ρ y) q₁ || evalB M (Env.extend (s := .large) ρ y) q₂) ≤ hi * (2 * N) := hhi
      rw [heq, Nat.mul_add] at hhi'
      have hadd := Nat.add_le_add h1' h2'
      rw [← Nat.add_mul] at hadd
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_of_mul_le_mul_right (Nat.le_trans hadd hhi') h2N) hlt))
  | complGeS k m hk q =>
      intro hle
      exact (riis_compl_bounds (countPred_add_not (fun x : Fin N => evalB M (Env.extend (s := .small) ρ x.val) q)) hk).mp hle
  | complLeS k m hk q =>
      intro hge
      exact (riis_compl_bounds (countPred_add_not (fun x : Fin N => evalB M (Env.extend (s := .small) ρ x.val) q)) hk).mpr hge
  | complGeL k m hk q =>
      intro hle
      exact (riis_compl_bounds (countLarge_add_not N (fun y => evalB M (Env.extend (s := .large) ρ y) q)) hk).mp hle
  | complLeL k m hk q =>
      intro hge
      exact (riis_compl_bounds (countLarge_add_not N (fun y => evalB M (Env.extend (s := .large) ρ y) q)) hk).mpr hge
  | fubiniGe r k m =>
      intro hslices
      let R : Nat → Nat → Bool := fun x₁ x₂ => evalB M (Env.extend (Env.extend ρ x₂) x₁) r
      change k * (N * N) ≤ m * countProd N hN R
      rw [countProd_eq_sumFin_rev hN R]
      have hsum := mul_le_sumFin fun x : Fin N => hslices x.val
      rw [sumFin_mul_const _ m, Nat.mul_left_comm] at hsum; exact hsum
  | fubiniLe r k m =>
      intro hslices
      let R : Nat → Nat → Bool := fun x₁ x₂ => evalB M (Env.extend (Env.extend ρ x₂) x₁) r
      change m * countProd N hN R ≤ k * (N * N)
      rw [countProd_eq_sumFin_rev hN R]
      have hsum := sumFin_le_mul fun x : Fin N => hslices x.val
      rw [sumFin_mul_const _ m, Nat.mul_left_comm] at hsum; exact hsum
  | fubiniMarkov k u m hm hlt r =>
      intro hge hall
      let R : Nat → Nat → Bool := fun x₁ x₂ => evalB M (Env.extend (Env.extend ρ x₂) x₁) r
      change k * (N * N) ≤ m * countProd N hN R at hge
      rw [countProd_eq_sumFin_rev hN R] at hge
      have hsum := sumFin_le_mul fun x : Fin N => hall x.val
      rw [sumFin_mul_const _ m, Nat.mul_left_comm] at hsum
      exact False.elim (Nat.lt_irrefl _ (Nat.lt_of_le_of_lt
        (Nat.le_of_mul_le_mul_right (Nat.le_trans hge hsum) (Nat.mul_pos hN hN)) hlt))
  | witnessS hk hm q =>
      intro hge
      let P : Nat → Bool := fun x => evalB M (Env.extend (s := .small) ρ x) q
      have hge' : _ * N ≤ _ * countNat N P := hge
      have hpos : 0 < countNat N P := by
        have h0 : 0 < _ * N := Nat.mul_pos hk hN
        rcases Nat.eq_zero_or_pos (countNat N P) with hz | hp
        · rw [hz, Nat.mul_zero] at hge'; omega
        · exact hp
      obtain ⟨x, hx⟩ := exists_of_countPred_pos hpos
      exact ⟨x.val, hx⟩
  | witnessL hk hm q =>
      intro hge
      let P : Nat × Bool → Bool := fun y => evalB M (Env.extend (s := .large) ρ y) q
      have hge' : _ * (2 * N) ≤ _ * countLarge N P := hge
      have hpos : 0 < countLarge N P := by
        have h0 : 0 < _ * (2 * N) := Nat.mul_pos hk h2N
        rcases Nat.eq_zero_or_pos (countLarge N P) with hz | hp
        · rw [hz, Nat.mul_zero] at hge'; omega
        · exact hp
      exact exists_of_countLarge_pos hpos
  | approxExistsS m hm q =>
      rw [eval_bigDisj]
      let P : Nat → Bool := fun x => evalB M (Env.extend (s := .small) ρ x) q
      obtain ⟨hk, hk_ge, hk_le⟩ := riis_approxExists_bounds (m := m) (countPred_le _) hN
      exact ⟨(countNat N P * m) / N, Nat.lt_succ_of_le hk, hk_ge, hk_le⟩
  | approxExistsL m hm q =>
      rw [eval_bigDisj]
      let P : Nat × Bool → Bool := fun y => evalB M (Env.extend (s := .large) ρ y) q
      obtain ⟨hk, hk_ge, hk_le⟩ := riis_approxExists_bounds (m := m) (countLarge_le N _) h2N
      exact ⟨(countLarge N P * m) / (2 * N), Nat.lt_succ_of_le hk, hk_ge, hk_le⟩
  | largeHalf =>
      have hcnt : countLarge N (fun y : Nat × Bool => y.2) = N := by
        unfold countLarge; rw [countPred_false N, countPred_true N, Nat.zero_add]
      change 1 * (2 * N) ≤ 2 * countLarge N (fun y : Nat × Bool => y.2) ∧
        2 * countLarge N (fun y : Nat × Bool => y.2) ≤ 1 * (2 * N)
      rw [hcnt, Nat.one_mul, Nat.mul_comm 2 N]; exact ⟨Nat.le_refl _, Nat.le_refl _⟩

/-- **Soundness of `APX_1(α)` on `riisRwphpCountermodel` (`apx1_sound_on_riis_model`, `[propext, Quot.sound]`):** -/
theorem apx1_sound_on_riis_model (N : Nat) (hN : 0 < N)
    (pS : Nat → Nat → Bool := fun _ _ => false)
    (pL : Nat → Nat × Bool → Bool := fun _ _ => false)
    {φ : RelFormula []} (π : APX1Proof [] φ) :
    RelFormula.eval (riisRwphpCountermodel N hN pS pL) (Env.empty _) φ :=
  boundedLogicProof_sound _ (riisRwphpCountermodel_is_apx1_model N hN pS pL) π _ (fun _ h => nomatch h)

/-- **`I13b` Main Unprovability Theorem (`apx1_cannot_prove_relativized_rwphp`, `[propext, Quot.sound]`):**
`APX_1(α)` CANNOT prove the relativized retraction weak pigeonhole principle `rwPHP`. -/
theorem apx1_cannot_prove_relativized_rwphp : ¬ APX1Proof [] rwphpSentence := fun π =>
  riisRwphpCountermodel_refutes_rwphp 1 Nat.zero_lt_one
    (apx1_sound_on_riis_model 1 Nat.zero_lt_one (π := π))

/-- **`I13b` `∀Σ_1^b` Separation (`apc1_strictly_stronger_than_apx1_relativized`, `[propext, Quot.sound]`):**
1. Every `APX_1` theorem compiles to an `APC_1` theorem (`APX_1 ⊆ APC_1`);
2. `rwphpSentence` is unconditionally true in every finite standard model (`rwphp_total_choice_free`),
   provable in `APC_1` (`apc1_proves_rwphp`), yet unprovable in `APX_1` (`APC_1 ⊈ APX_1`). -/
theorem apc1_strictly_stronger_than_apx1_relativized :
    (∀ {ctx : List SortTy} {Γ : List (RelFormula ctx)} {φ : RelFormula ctx},
      APX1Proof Γ φ → APC1Proof (Γ.map compileToAPC1) (compileToAPC1 φ)) ∧
    (∀ (n m : Nat), n < m → ∀ (inst : RWPHPInstance n m),
      ∃ y : BitWord m, inst.f (inst.g y) ≠ y) ∧
    APC1Proof [] rwphpSentence ∧
    ¬ APX1Proof [] rwphpSentence :=
  ⟨fun π => apx1_subseteq_apc1 π,
   fun _ _ hnm inst => rwphp_total_choice_free hnm inst,
   apc1_proves_rwphp,
   apx1_cannot_prove_relativized_rwphp⟩

/-! ### Riis-Style Criterion for `APX_1` Unprovability of `∀Σ_1^b` Combinatorial Principles -/

/-- A combinatorial principle in the two-sorted oracle language (`sentence` valid on all finite
oracle instances). -/
structure CombPrinciple where
  sentence : RelFormula []
  finite_valid : ∀ (N : Nat) (hN : 0 < N)
    (f : Fin N → Fin N × Bool) (g : Fin N × Bool → Fin N)
    (pS : Nat → Fin N → Bool) (pL : Nat → Fin N × Bool → Bool),
    RelFormula.eval (finiteRelStructure N hN f g pS pL) (Env.empty _) sentence

/-- A Riis-style infinite / generic countermodel refuting `Φ` while modeling `APX_1`. -/
structure RiisCountermodel (Φ : CombPrinciple) where
  model : RelStructure
  satisfies_apx1 : IsAPX1Model model
  refutes : ¬ RelFormula.eval model (Env.empty _) Φ.sentence

/-- Finite-approximation forcing game: a bounded-budget partial-bijection family defeating all
`q`-query decision trees. -/
def FiniteApproxForcing (n m q : Nat) : Prop :=
  n ≤ m ∧ q + 1 ≤ 2 ^ n

/-- Packages `rwphpSentence` together with its finite-domain validity proof as a `CombPrinciple`. -/
def rwphpCombPrinciple : CombPrinciple where
  sentence := rwphpSentence
  finite_valid N hN f g pS pL := by
    let F : Fin N → Fin (2 * N) := fun x =>
      finPair ⟨if (f x).2 then 1 else 0, bool_ite_lt_two (f x).2⟩ (f x).1
    obtain ⟨z, hz⟩ := finite_no_surjection_of_lt (show N < 2 * N by omega) F
    let yL : Fin N × Bool := (finSnd hN z, (finFst hN z).val == 1)
    refine ⟨yL, ?_⟩
    dsimp only [RelFormula.eval, evalB]
    have hne : f (g yL) ≠ yL := fun h => by
      apply hz (g yL)
      dsimp only [F, yL]
      rw [h]
      apply Fin.ext
      change (if (finFst hN z).val == 1 then 1 else 0) * N + (finSnd hN z).val = z.val
      have hbf := (finFst hN z).isLt
      have hite : (if (finFst hN z).val == 1 then 1 else 0) = (finFst hN z).val := by
        rcases Nat.eq_zero_or_pos (finFst hN z).val with h0 | hp
        · rw [h0]; rfl
        · have h1 : (finFst hN z).val = 1 := by omega
          rw [h1]; rfl
      rw [hite]
      exact congrArg Fin.val (finPair_finFst_finSnd hN z)
    have hfg : (evalT (finiteRelStructure N hN f g pS pL)
        (Env.extend (s := .large) (Env.empty _) yL) (.fApp (.gApp (.var .here))) =
        evalT (finiteRelStructure N hN f g pS pL)
        (Env.extend (s := .large) (Env.empty _) yL) (.var .here)) → False := hne
    rw [decide_eq_false hfg]; rfl

/-- **`I13b` Riis-Style `APX_1` Unprovability Criterion (`riis_style_apx1_unprovability_criterion`, `[propext, Quot.sound]`):**
1. Any combinatorial principle `Φ` admitting a `RiisCountermodel Φ` is unprovable in `APX_1`
   (`¬ APX1Proof [] Φ.sentence`) even though `Φ` holds on all finite oracle models;
2. Every `FiniteApproxForcing n m q` budget rules out `q`-query witnessing of `rwPHP`;
3. `rwphpCombPrinciple` satisfies BOTH criteria unconditionally (`RiisCountermodel` + `FiniteApproxForcing`). -/
theorem riis_style_apx1_unprovability_criterion :
    (∀ Φ : CombPrinciple, Nonempty (RiisCountermodel Φ) → ¬ APX1Proof [] Φ.sentence) ∧
    (∀ (n m q : Nat), FiniteApproxForcing n m q →
      ∀ T : RWPHPDecisionTree n m, T.depth ≤ q →
        ∃ inst : RWPHPInstance n m, inst.f (inst.g (T.run inst)) = T.run inst) ∧
    Nonempty (RiisCountermodel rwphpCombPrinciple) ∧
    (∀ n m q : Nat, n ≤ m → q + 1 ≤ 2 ^ n → FiniteApproxForcing n m q) :=
  ⟨fun _ ⟨C⟩ π => C.refutes (boundedLogicProof_sound C.model C.satisfies_apx1 π _ (fun _ h => nomatch h)),
   fun _ _ _ ⟨hnm, hq⟩ T hTd => rwphp_query_lower_bound hnm T (Nat.le_trans (Nat.succ_le_succ hTd) hq),
   ⟨⟨riisRwphpCountermodel 1 Nat.zero_lt_one, riisRwphpCountermodel_is_apx1_model 1 Nat.zero_lt_one,
      riisRwphpCountermodel_refutes_rwphp 1 Nat.zero_lt_one⟩⟩,
   fun _ _ _ hnm hq => ⟨hnm, hq⟩⟩

/-! ### Classical `LEM` Extension (`apx1_classical_cannot_prove_relativized_rwphp`) -/

/-- Extra axiom schema extending `APX1Extra` with unrestricted classical double-negation elimination (`¬¬φ → φ`). -/
inductive APX1ClassicalExtra : ∀ {ctx : List SortTy}, RelFormula ctx → Prop
  | apx {ctx : List SortTy} {φ : RelFormula ctx} : APX1Extra φ → APX1ClassicalExtra φ
  | dne {ctx : List SortTy} (φ : RelFormula ctx) :
      APX1ClassicalExtra (.impl (.neg (.neg φ)) φ)

/-- Classical `APX_1` proof system (`BoundedLogicProof` over `APX1ClassicalExtra`). -/
abbrev APX1ClassicalProof {ctx : List SortTy} :=
  BoundedLogicProof APX1ClassicalExtra (ctx := ctx)

/-- Even with unrestricted classical double-negation elimination (`LEM`) over arbitrary `RelFormula`,
`APX_1` still cannot prove relativized `rwPHP`. -/
theorem apx1_classical_cannot_prove_relativized_rwphp :
    ¬ APX1ClassicalProof [] rwphpSentence := by
  intro π
  apply riisRwphpCountermodel_refutes_rwphp 1 Nat.zero_lt_one
  refine boundedLogicProof_sound (riisRwphpCountermodel 1 Nat.zero_lt_one) ?_ π (Env.empty _) (fun _ h => nomatch h)
  intro ctx ρ φ hex
  cases hex with
  | apx h => exact riisRwphpCountermodel_is_apx1_model 1 Nat.zero_lt_one (fun _ _ => false) (fun _ _ => false) ρ _ h
  | dne ψ => exact fun hnn => Classical.byContradiction hnn

/-! ## Section 6: Proof-Complexity, Density, and `Peano` Bridges -/

/-- Encode a map `g : BitWord m → BitWord n` as a Boolean assignment to `weakPhpCNF (2 ^ m) (2 ^ n)`. -/
def assignOfRetractionMap {n m : Nat} (g : BitWord m → BitWord n) :
    PNP.FiniteSearch.Assignment (2 ^ m * 2 ^ n) := fun v =>
  let i : BitWord m := ⟨v.val / 2 ^ n, by
    have hv : v.val < 2 ^ n * 2 ^ m := Nat.lt_of_lt_of_eq v.isLt (Nat.mul_comm _ _)
    exact nat_div_lt_of_lt_mul hv⟩
  let j : BitWord n := ⟨v.val % 2 ^ n, Nat.mod_lt v.val (Nat.two_pow_pos n)⟩
  decide (g i = j)

private theorem assignOfRetractionMap_weakPhpVar {n m : Nat} (g : BitWord m → BitWord n)
    (i : BitWord m) (j : BitWord n) :
    assignOfRetractionMap g (weakPhpVar (2 ^ m) (2 ^ n) i j) = decide (g i = j) := by
  have hn : 0 < 2 ^ n := Nat.two_pow_pos n
  have hdiv : (i.val * 2 ^ n + j.val) / 2 ^ n = i.val := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add]
  have hmod : (i.val * 2 ^ n + j.val) % 2 ^ n = j.val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt]
  simp only [assignOfRetractionMap, weakPhpVar]
  have hi : (⟨(i.val * 2 ^ n + j.val) / 2 ^ n, by
      have hv : (weakPhpVar (2 ^ m) (2 ^ n) i j).val < 2 ^ n * 2 ^ m :=
        Nat.lt_of_lt_of_eq (weakPhpVar (2 ^ m) (2 ^ n) i j).isLt (Nat.mul_comm _ _)
      exact nat_div_lt_of_lt_mul hv⟩ : BitWord m) = i := Fin.ext hdiv
  have hj : (⟨(i.val * 2 ^ n + j.val) % 2 ^ n, Nat.mod_lt _ hn⟩ : BitWord n) = j := Fin.ext hmod
  change decide (g ⟨(i.val * 2 ^ n + j.val) / 2 ^ n, _⟩ = ⟨(i.val * 2 ^ n + j.val) % 2 ^ n, _⟩) =
    decide (g i = j)
  rw [hi, hj]

/-- Every totality clause of `weakPhpCNF (2 ^ m) (2 ^ n)` is satisfied by `assignOfRetractionMap g`. -/
theorem assignOfRetractionMap_totality {n m : Nat} (g : BitWord m → BitWord n) (i : BitWord m) :
    Clause.eval (weakPhpTotalityClause (2 ^ m) (2 ^ n) i) (assignOfRetractionMap g) = true := by
  rw [Clause.eval_eq_true_iff]
  refine ⟨⟨weakPhpVar (2 ^ m) (2 ^ n) i (g i), true⟩, ?_, ?_⟩
  · exact List.mem_map.mpr ⟨g i, List.mem_finRange _, rfl⟩
  · dsimp only [Lit.eval]
    rw [assignOfRetractionMap_weakPhpVar, decide_eq_true rfl]
    rfl

/-- **`I13c` Bridge (`K12b` → `rwPHP`):**
Using `weakPhpCNF_unsat` from `PNP.ParallelKtAndWeakProofBarrier`, any retraction candidate
`g : BitWord m → BitWord n` (`n < m`) explicitly produces a collision `i₁ < i₂` (`g i₁ = g i₂`),
which immediately witnesses `rwPHP` for any `f : BitWord n → BitWord m` (`[propext, Quot.sound]`). -/
theorem weakPhp_collision_from_retraction_map {n m : Nat} (hnm : n < m)
    (g : BitWord m → BitWord n) :
    ∃ i₁ i₂ : BitWord m, i₁.val < i₂.val ∧ g i₁ = g i₂ := by
  have hm : 2 ^ n + 1 ≤ 2 ^ m := nat_two_pow_lt_pow hnm
  have hunsat := weakPhpCNF_unsat (2 ^ m) (2 ^ n) hm (assignOfRetractionMap g)
  cases hf : ((List.finRange (2 ^ m)).flatMap (fun i₁ =>
      ((List.finRange (2 ^ m)).filter (fun i₂ => decide (i₁.val < i₂.val))).map
        (fun i₂ => (i₁, i₂)))).find? (fun p => decide (g p.1 = g p.2)) with
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hs := decide_eq_true_eq.mp (list_find?_some (fun p : BitWord m × BitWord m => decide (g p.1 = g p.2)) hf)
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨i₁, _, hmem2⟩
      rw [List.mem_map] at hmem2
      rcases hmem2 with ⟨i₂, hi₂, rfl⟩
      exact ⟨i₁, i₂, decide_eq_true_eq.mp (List.mem_filter.mp hi₂).2, hs⟩
  | none =>
      exfalso
      have heval : (weakPhpCNF (2 ^ m) (2 ^ n)).eval (assignOfRetractionMap g) = true := by
        rw [CNF.eval_eq_true_iff]
        intro c hc
        rw [weakPhpCNF, List.mem_append] at hc
        rcases hc with hc | hc
        · rw [List.mem_map] at hc
          rcases hc with ⟨i, _, rfl⟩
          exact assignOfRetractionMap_totality g i
        · rw [List.mem_flatMap] at hc
          rcases hc with ⟨i₁, _, hc⟩
          rw [List.mem_flatMap] at hc
          rcases hc with ⟨i₂, hi₂, hc⟩
          rw [List.mem_map] at hc
          rcases hc with ⟨j, _, rfl⟩
          have hne : g i₁ ≠ g i₂ := fun heq => by
            have hmem_pair : (i₁, i₂) ∈ (List.finRange (2 ^ m)).flatMap (fun a =>
                ((List.finRange (2 ^ m)).filter (fun b => decide (a.val < b.val))).map
                  (fun b => (a, b))) := by
              rw [List.mem_flatMap]
              exact ⟨i₁, List.mem_finRange i₁, List.mem_map.mpr ⟨i₂, hi₂, rfl⟩⟩
            have hnone := List.find?_eq_none.mp hf (i₁, i₂) hmem_pair
            exact absurd (decide_eq_true heq) hnone
          simp only [weakPhpInjectivityClause, Clause.eval, List.any_cons, List.any_nil,
            Bool.or_false, Lit.eval, assignOfRetractionMap_weakPhpVar, Bool.or_eq_true]
          cases h1 : decide (g i₁ = j) with
          | false => left; rfl
          | true =>
              right
              have hj : g i₁ = j := decide_eq_true_eq.mp h1
              have h2 : decide (g i₂ = j) = false := decide_eq_false (fun h2 => hne (hj.trans h2.symm))
              rw [h2]; rfl
      rw [heval] at hunsat
      cases hunsat

/-- Direct `rwPHP` witness extraction from `K12b` `weakPhpCNF_unsat` (`[propext, Quot.sound]`). -/
theorem rwphp_via_weakPhp_unsat {n m : Nat} (hnm : n < m) (inst : RWPHPInstance n m) :
    ∃ y : BitWord m, inst.f (inst.g y) ≠ y := by
  obtain ⟨i₁, i₂, hlt, heq⟩ := weakPhp_collision_from_retraction_map hnm inst.g
  by_cases h1 : inst.f (inst.g i₁) = i₁
  · refine ⟨i₂, fun h2 => ?_⟩
    rw [← heq, h1] at h2
    exact Nat.ne_of_lt hlt (congrArg Fin.val h2)
  · exact ⟨i₁, h1⟩

/-- Direct `rwPHP` witness extraction from `H8a` `phpFormula_unsat` when `m = n + 1` (`[propext, Quot.sound]`). -/
theorem rwphp_via_phpFormula_unsat (n : Nat) (inst : RWPHPInstance n (n + 1)) :
    ∃ y : BitWord (n + 1), inst.f (inst.g y) ≠ y := by
  have hphp := phpFormula_unsat n
  have _ : (phpCNF n).Unsatisfiable := (CNF.unsat_iff_unSatWord (phpCNF n)).mpr hphp
  exact rwphp_via_weakPhp_unsat (Nat.lt_succ_self n) inst

/-- **`K12a` × `I13a` Bridge:** Any circuit class cover `enum n` of size `≤ 2 ^ (2 ^ n - 1)` induces
a `≥ 1 / 2` Jeřábek `SurjLower` approximate-counting witness on `Fin (2 ^ (2 ^ n))` (`[propext, Quot.sound]`),
illustrating how `APX_1` approximate counting suffices for `LargeDensity` / `AC^0` lower bounds. -/
theorem k12a_cover_apx1_large_density (C : ParallelCircuitClass) (s : Nat → Nat)
    (enum : Nat → List TTWord)
    (hcov : ∀ n y, HasSmallKPAt C n (s n) y → y ∈ enum n)
    (hlen : ∀ n : Nat, (enum n).length ≤ 2 ^ (2 ^ n - 1)) :
    LargeDensity (kpHardFromCover enum) (fun _ => 2) ∧
    UsefulAgainstKPClass (kpHardFromCover enum) C s ∧
    (∀ n : Nat,
      SurjLower (fun idx : Fin (2 ^ (2 ^ n)) =>
        kpHardFromCover enum n (bitWordToTTWord (2 ^ n) idx)) 2 1) := by
  have hk12 := kp_high_complexity_large_density C s enum hcov hlen
  refine ⟨hk12.1, hk12.2.1, fun n => ?_⟩
  let N := 2 ^ (2 ^ n)
  let P : Fin N → Bool := fun idx => kpHardFromCover enum n (bitWordToTTWord (2 ^ n) idx)
  have hN : 0 < N := Nat.two_pow_pos (2 ^ n)
  have hbad_le : countPred (fun idx : Fin N => !P idx) ≤ (enum n).length := by
    let bad := (List.finRange N).filter (fun idx => !P idx)
    have hnd : bad.Nodup := (List.nodup_finRange N).filter _
    have hinj : ∀ a ∈ bad, ∀ b ∈ bad,
        bitWordToTTWord (2 ^ n) a = bitWordToTTWord (2 ^ n) b → a = b := fun a _ b _ heq => by
      apply Fin.ext
      have h1 := ttWordToNat_bitWordToTTWord (2 ^ n) a
      have h2 := ttWordToNat_bitWordToTTWord (2 ^ n) b
      rw [heq] at h1
      exact h1.symm.trans h2
    have hmap_nd : (bad.map (bitWordToTTWord (2 ^ n))).Nodup :=
      list_nodup_map_on (bitWordToTTWord (2 ^ n)) hnd hinj
    have hsub : ∀ w ∈ bad.map (bitWordToTTWord (2 ^ n)), w ∈ enum n := fun w hw => by
      rw [List.mem_map] at hw
      rcases hw with ⟨idx, hidx, rfl⟩
      have hp : (!P idx) = true := (List.mem_filter.mp hidx).2
      dsimp only [P, kpHardFromCover] at hp
      rw [Bool.not_not] at hp
      exact List.mem_of_elem_eq_true hp
    have hle := nodup_length_le_of_subset _ (enum n) hmap_nd hsub
    rw [List.length_map] at hle
    exact hle
  have hadd := countPred_add_not P
  have hpow2 : 2 * 2 ^ (2 ^ n - 1) = N := by
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow := Nat.pow_succ 2 (2 ^ n - 1)
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel hpos, Nat.mul_comm] at hpow
    exact hpow.symm
  have h2bad : countPred (fun idx : Fin N => !P idx) * 2 ≤ N := by
    have h1 := Nat.mul_le_mul_right 2 (Nat.le_trans hbad_le (hlen n))
    rw [Nat.mul_comm (2 ^ (2 ^ n - 1)) 2, hpow2] at h1
    exact h1
  have hcnt_ge : 1 * N ≤ countPred P * 2 := by
    omega
  exact (concrete_approx_bounds_of_countPred hN Nat.zero_lt_two P).1 hcnt_ge (Nat.le_succ 1)

/-- **Choice-Free `APX_1`/`APC_1`/`rwPHP` Master Synthesis (`i13_choice_free_synthesis`):**
Unites the `APX_1 ⊆ APC_1` inclusion, the relativized `rwPHP` separation, and the proof-complexity bridges without `Classical.choice`:
1. **`I13a` (`APX_1 ⊆ APC_1`):** `DWPHPCoveringPrinciple` derives all approximate-counting laws
   (`apx1_axioms_derivable_in_dwphp`) and `APX1Proof` embeds into `APC1Proof` (`apx1_subseteq_apc1`);
2. **`I13b` (`APC_1 ⊈ APX_1` via `rwPHP` & Riis):** unconditional finite totality (`rwphp_total_choice_free`),
   `APC1Proof [] rwphpSentence` (`apc1_proves_rwphp`), bounded-query & ensemble lower bounds
   (`rwphp_query_lower_bound`, `apx1_bounded_witnessing_fails_rwphp`), Riis infinite countermodel
   unprovability (`apx1_cannot_prove_relativized_rwphp`), and `riis_style_apx1_unprovability_criterion`;
3. **`I13c` (`K12b`, `H8a`, & `K12a` Wiring):** `rwphp_via_weakPhp_unsat`, `rwphp_via_phpFormula_unsat`,
   `weakPhpWidthPseudoReduction` width `> 2^n / 3`, `php_tree_resolution_exp_lower_bound` (`≥ 2^n`),
   and `k12a_cover_apx1_large_density`. -/
theorem i13_choice_free_synthesis :
    -- I13a: `APX_1 ⊆ APC_1`
    ((∀ {ctx : List SortTy} {Γ : List (RelFormula ctx)} {φ : RelFormula ctx},
        APX1Proof Γ φ → APC1Proof (Γ.map compileToAPC1) (compileToAPC1 φ)) ∧
     (∀ {N m : Nat} (_ : 0 < N) (_ : 0 < m) (P : Fin N → Bool),
        ∃ k : Nat, k ≤ m ∧ SurjLower P m k ∧ SurjUpper P m (k + 1))) ∧
    -- I13b: `rwPHP` totality, `APC_1 ⊢ rwPHP`, `APX_1 ⊬ rwPHP`, query bounds, & Riis criterion
    ((∀ (n m : Nat), n < m → ∀ (inst : RWPHPInstance n m),
        ∃ y : BitWord m, inst.f (inst.g y) ≠ y) ∧
     APC1Proof [] rwphpSentence ∧
     ¬ APX1Proof [] rwphpSentence ∧
     (∀ (n m : Nat), n ≤ m → ∀ T : RWPHPDecisionTree n m, T.depth + 1 ≤ 2 ^ n →
        ∃ inst : RWPHPInstance n m, inst.f (inst.g (T.run inst)) = T.run inst) ∧
     (∀ Φ : CombPrinciple, Nonempty (RiisCountermodel Φ) → ¬ APX1Proof [] Φ.sentence)) ∧
    -- I13c: `K12b` `weakPhpWidthPseudoReduction`, `H8a` `phpFormula_unsat`, & `K12a` `APX_1` counting
    ((∀ (n m : Nat), 2 ≤ n → n < m →
        ∀ (π : SemanticRefutation (clauseLineLang (2 ^ m * 2 ^ n)) (weakPhpCNF (2 ^ m) (2 ^ n))),
        π.maxAxiomFanIn ≤ 1 → π.maxInferArity ≤ 2 →
        2 ^ n / 3 < π.maxMeasure) ∧
     (∀ n : Nat, OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (phpFormula n)) = true) ∧
     (∀ (n : Nat) (t : TreeResTree ((n + 1) * n)),
        t.isValid (phpCNF n) = true → t.rootClause = [] → 2 ^ n ≤ t.leaves) ∧
     (∀ (C : ParallelCircuitClass) (s : Nat → Nat) (enum : Nat → List TTWord),
        (∀ n y, HasSmallKPAt C n (s n) y → y ∈ enum n) →
        (∀ n : Nat, (enum n).length ≤ 2 ^ (2 ^ n - 1)) →
        ∀ n : Nat, SurjLower (fun idx : Fin (2 ^ (2 ^ n)) =>
          kpHardFromCover enum n (bitWordToTTWord (2 ^ n) idx)) 2 1)) := by
  refine ⟨⟨fun π => apx1_subseteq_apc1 π, fun hN hm P => finite_surj_approx_exists hN hm P⟩,
    ⟨fun _ _ hnm inst => rwphp_total_choice_free hnm inst, apc1_proves_rwphp,
      apx1_cannot_prove_relativized_rwphp,
      fun _ _ hnm T hbud => rwphp_query_lower_bound hnm T hbud,
      riis_style_apx1_unprovability_criterion.1⟩,
    ⟨fun n m hn2 hnm π hfan har => by
        have hn3 : 3 ≤ 2 ^ n := by
          have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (Nat.le_succ 1) hn2
          omega
        have hm' : 2 ^ n + 1 ≤ 2 ^ m := nat_two_pow_lt_pow hnm
        exact measure_pseudo_reduction_forces_lower_bound
          (weakPhpWidthPseudoReduction (2 ^ m) (2 ^ n) hn3 hm') π hfan har,
     phpFormula_unsat,
     fun n t hval hnil => (php_tree_resolution_exp_lower_bound n t hval hnil).1,
     fun C s enum hcov hlen => (k12a_cover_apx1_large_density C s enum hcov hlen).2.2⟩⟩

/-! ### Upstream `Peano` Non-Collapse Unprovability Bridge -/

section PeanoD6Bridge

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-- **Unified `APX_1` vs. `APC_1` & `rwPHP` Synthesis (`i13_apx1_vs_apc1_rwphp_synthesis`):**
Combines all `[propext, Quot.sound]` results (`I13a` `APX_1 ⊆ APC_1`, `I13b` relativized
`APX_1 ⊬ rwPHP` / `APC_1 ⊈ APX_1` / Riis criterion / query bounds, `I13c` `K12b` `weakPhpWidthPseudoReduction`
+ `H8a` `phpFormula_unsat` + `K12a` `APX_1` large density) directly with `K12c` / `D6` concrete
`Peano` unprovability (`k12c_peano_d1d_d6_concrete_unprovability`, `switchedHardTable_genuinely_hard_in_nat`,
`pa_cannot_prove_no_contradiction_trigger`), keeping `ℕ` truth, `Peano`/`𝗜𝚺₁` provability,
`APX_1`/`APC_1` derivability, and query-bounded computation strictly distinct. -/
theorem i13_apx1_vs_apc1_rwphp_synthesis [Entailment.Consistent Peano] :
    -- `I13a` + `I13b` + `I13c` Choice-Free Core
    ((∀ {ctx : List SortTy} {Γ : List (RelFormula ctx)} {φ : RelFormula ctx},
        APX1Proof Γ φ → APC1Proof (Γ.map compileToAPC1) (compileToAPC1 φ)) ∧
     APC1Proof [] rwphpSentence ∧
     ¬ APX1Proof [] rwphpSentence ∧
     ¬ APX1ClassicalProof [] rwphpSentence ∧
     (∀ Φ : CombPrinciple, Nonempty (RiisCountermodel Φ) → ¬ APX1Proof [] Φ.sentence) ∧
     (∀ (n m : Nat), n < m → ∀ (inst : RWPHPInstance n m),
        ∃ y : BitWord m, inst.f (inst.g y) ≠ y) ∧
     (∀ (n m : Nat), n ≤ m → ∀ T : RWPHPDecisionTree n m, T.depth + 1 ≤ 2 ^ n →
        ∃ inst : RWPHPInstance n m, inst.f (inst.g (T.run inst)) = T.run inst) ∧
     (∀ (n m : Nat), 2 ≤ n → n < m →
        ∀ (π : SemanticRefutation (clauseLineLang (2 ^ m * 2 ^ n)) (weakPhpCNF (2 ^ m) (2 ^ n))),
        π.maxAxiomFanIn ≤ 1 → π.maxInferArity ≤ 2 → 2 ^ n / 3 < π.maxMeasure) ∧
     (∀ n : Nat, OptimalProofSystems.unSatWord (SATCertificate.encodeFormula (phpFormula n)) = true)) ∧
    -- `Peano` truth vs. provability barrier
    ((∀ n S : Nat, S + 1 ≤ 2 ^ n →
        ¬ ConstructiveKarpLipton.HasCircuitOfBitSize
          (ConstructiveKarpLipton.evalTable n (switchedHardTable n S)) n S) ∧
     (∀ K : ℕ, Peano ⊢ ∼PNP.FiniteObstruction.boundedProofLE K) ∧
     (Peano ⊬ switchedNonCollapsePiSentence) ∧
     (Peano ⊬ PNP.OptimalProofSystems.switchedSoundnessSentence)) :=
  ⟨⟨i13_choice_free_synthesis.1.1,
    i13_choice_free_synthesis.2.1.2.1,
    i13_choice_free_synthesis.2.1.2.2.1,
    apx1_classical_cannot_prove_relativized_rwphp,
    i13_choice_free_synthesis.2.1.2.2.2.2,
    i13_choice_free_synthesis.2.1.1,
    i13_choice_free_synthesis.2.1.2.2.2.1,
    i13_choice_free_synthesis.2.2.1,
    i13_choice_free_synthesis.2.2.2.1⟩,
   ⟨k12c_peano_d1d_d6_concrete_unprovability.2.2.2.2.1,
    pa_cannot_prove_no_contradiction_trigger.1,
    k12c_peano_d1d_d6_concrete_unprovability.2.2.2.2.2.2.2,
    k12c_peano_d1d_d6_concrete_unprovability.2.2.1⟩⟩

end PeanoD6Bridge

end PNP.ProbabilisticBoundedArithmeticAPX1
