/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Denumerable
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bennett & Gill (1981) Core: Relativized Oracle Machines, Cantor Measure Zero, and `L_block`

This module lays the concrete measure-theoretic and complexity-theoretic foundation for
Charles H. Bennett and John Gill,
*"Relative to a Random Oracle `A`, `P^A ≠ NP^A ≠ co-NP^A` with Probability `1`"*,
*SIAM Journal on Computing*, Vol. 10, Issue 1, pp. 96–113 (February 1981,
`doi:10.1137/0210008`).

## Contents

1. **Bijective Binary Word Encoding (`Section 1`):**
   - `Word := List Bool` and the exact length-monotone bijection `wordToNat` / `natToWord`
     identifying `{0,1}*` with `ℕ`, so that Cantor space `Oracle := ℕ → Bool` simultaneously
     indexes oracle bits by natural numbers and by binary query strings.
2. **Cantor-Space Dyadic Cylinders and Outer Measure Zero (`Section 2`):**
   - `Cylinder` (finite nodup list of `(index, bit)` constraints) with exact rational weight
     `2^{-|dom|}`, `IsMeasureZero` (dyadic cylinder outer measure zero), closure under subsets,
     finite unions, countable unions (`isMeasureZero_iUnion`), finite-prefix cube covers
     (`isMeasureZero_of_prefix_cubes`), summable-tail Borel–Cantelli (`isMeasureZero_of_tail_covers`),
     and a martingale conditional-weight proof that no cylinder — and hence not `Set.univ` — has
     measure zero (`not_isMeasureZero_cylinder`, `not_isMeasureZero_univ`).
3. **Concrete Clocked Relativized Oracle Machines (`Section 3`):**
   - Syntactic inductive oracle AST `OracleTerm` with step-clocked operational semantics
     `evalTerm` recording exact adaptive query traces, remaining fuel, fuel monotonicity,
     query-count and query-length upper bounds, and oracle trace-agreement invariance.
   - Clocked polynomial-time classes `DetOracleProg` (`InP`), `NPOracleProg` (`InNP`, `InCoNP`),
     and `BPPOracleProg` (`InBPP`, `InRP`), together with explicit bijective Gödel enumerations
     (`detProgEquiv`, `npProgEquiv`, `bppProgEquiv`).
4. **Bennett–Gill's Block Test Language `L_block(A)` and Unified Bipartite Fooling (`Section 4`):**
   - Concrete injective slice-block addressing `blockQuery y j = 0^j 1 y` and test language
     `L_block A` (`L_block_in_NP`, `coL_block_in_CoNP`).
   - Elementary Bernoulli proof of `(1 - 2^{-n})^{2^n} ≥ 1/4` (`zeroFree_card_lower`),
     the unified `(2^n - q)`-to-`(2^n - 1)` bipartite fooling lemma (`bipartite_error_card_lower`),
     and the sparsified-slice prefix-cube induction proving unconditionally that
     `IsMeasureZero {A | InNP A (coL_block A)}` and `IsMeasureZero {A | InP A (L_block A)}`.
-/

set_option autoImplicit false

namespace PNP.BG81RandomOracleMeasureCore

open scoped BigOperators

/-! ## Section 1: Binary Words and Length-Monotone Bijection with `ℕ` -/

/-- A binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- An oracle in Cantor space `{0,1}^ℕ`. -/
abbrev Oracle := Nat → Bool

/-- Bijective base-2 encoding of binary words into `ℕ`:
`[] ↦ 0`, `false :: w ↦ 2 * wordToNat w + 1`, `true :: w ↦ 2 * wordToNat w + 2`. -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: w => 2 * wordToNat w + 1
  | true :: w => 2 * wordToNat w + 2

/-- Inverse of `wordToNat`, decoding every natural number into its unique binary word. -/
def natToWord : Nat → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: natToWord (n / 2)
termination_by n => n

/-- Decoding after encoding recovers the original word. -/
theorem natToWord_wordToNat : ∀ w : Word, natToWord (wordToNat w) = w
  | [] => by simp [wordToNat, natToWord]
  | false :: w => by
    simp only [wordToNat, natToWord]
    have h1 : (2 * wordToNat w) % 2 = 0 := by omega
    have h2 : (2 * wordToNat w) / 2 = wordToNat w := by omega
    simp [h1, h2, natToWord_wordToNat w]
  | true :: w => by
    simp only [wordToNat, natToWord]
    have h1 : (2 * wordToNat w + 1) % 2 = 1 := by omega
    have h2 : (2 * wordToNat w + 1) / 2 = wordToNat w := by omega
    simp [h1, h2, natToWord_wordToNat w]

/-- Encoding after decoding recovers the original natural number. -/
theorem wordToNat_natToWord : ∀ n : Nat, wordToNat (natToWord n) = n
  | 0 => by simp [natToWord, wordToNat]
  | n + 1 => by
    unfold natToWord
    have ih := wordToNat_natToWord (n / 2)
    by_cases h : n % 2 = 1
    · simp only [h, beq_self_eq_true, wordToNat, ih]
      omega
    · have h0 : n % 2 = 0 := by omega
      have hbeq : (n % 2 == 1) = false := by simp [h0]
      simp only [hbeq, wordToNat, ih]
      omega
termination_by n => n

/-- `wordToNat` is injective. -/
theorem wordToNat_injective : Function.Injective wordToNat :=
  Function.LeftInverse.injective natToWord_wordToNat

/-- Lower bound `2^|w| - 1 ≤ wordToNat w`. -/
theorem wordToNat_lower : ∀ w : Word, 2 ^ w.length - 1 ≤ wordToNat w
  | [] => by simp [wordToNat]
  | false :: w => by
    have ih := wordToNat_lower w
    have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    simp only [List.length_cons, wordToNat, pow_succ]
    omega
  | true :: w => by
    have ih := wordToNat_lower w
    have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
    simp only [List.length_cons, wordToNat, pow_succ]
    omega

/-- Upper bound `wordToNat w + 1 < 2^(|w| + 1)`. -/
theorem wordToNat_upper : ∀ w : Word, wordToNat w + 1 < 2 ^ (w.length + 1)
  | [] => by simp [wordToNat]
  | false :: w => by
    have ih := wordToNat_upper w
    simp only [List.length_cons, wordToNat, pow_succ]
    omega
  | true :: w => by
    have ih := wordToNat_upper w
    simp only [List.length_cons, wordToNat, pow_succ]
    omega

/-- Strict length monotonicity: shorter words always encode to smaller natural numbers. -/
theorem wordToNat_lt_of_length_lt {w v : Word} (h : w.length < v.length) :
    wordToNat w < wordToNat v := by
  have hu := wordToNat_upper w
  have hl := wordToNat_lower v
  have hp : 2 ^ (w.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by omega) h
  omega

/-- Strict upper bound `wordToNat w < 2^(L + 1)` whenever `w.length ≤ L`. -/
theorem wordToNat_lt_pow_of_le {w : Word} {L : Nat} (h : w.length ≤ L) :
    wordToNat w < 2 ^ (L + 1) := by
  have hu := wordToNat_upper w
  have hp : 2 ^ (w.length + 1) ≤ 2 ^ (L + 1) :=
    Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ h)
  omega

/-! ## Section 2: Dyadic Cylinders and Cantor Outer Measure Zero -/

/-- A dyadic cylinder set in Cantor space `{0,1}^ℕ`, specified by a finite list of
`(index, bit)` constraints with pairwise distinct indices. -/
structure Cylinder where
  -- List of `(oracle_index, required_bit)` constraints.
  constraints : List (Nat × Bool)
  -- Constraint indices are pairwise distinct so the exact dyadic weight is `2^{-|constraints|}`.
  nodupKeys : (constraints.map Prod.fst).Nodup

/-- Membership of an oracle `A` in a dyadic cylinder `c`. -/
def Cylinder.mem (c : Cylinder) (A : Oracle) : Prop :=
  ∀ p ∈ c.constraints, A p.1 = p.2

/-- Exact rational dyadic measure `2^{-|dom(c)|}` of a cylinder `c`. -/
def Cylinder.weight (c : Cylinder) : ℚ :=
  (1 / 2 : ℚ) ^ c.constraints.length

/-- Every cylinder has strictly positive rational weight. -/
theorem Cylinder.weight_pos (c : Cylinder) : 0 < c.weight := by
  unfold Cylinder.weight
  positivity

/-- Every cylinder has nonnegative rational weight. -/
theorem Cylinder.weight_nonneg (c : Cylinder) : 0 ≤ c.weight :=
  le_of_lt c.weight_pos

/-- The full-space cylinder with no constraints (`weight = 1`). -/
def Cylinder.empty : Cylinder where
  constraints := []
  nodupKeys := List.nodup_nil

/-- Every oracle belongs to `Cylinder.empty`. -/
theorem Cylinder.mem_empty (A : Oracle) : Cylinder.empty.mem A := by
  intro p hp
  cases hp

/-- `Cylinder.empty` has weight `1`. -/
@[simp]
theorem Cylinder.weight_empty : Cylinder.empty.weight = 1 := by
  simp [Cylinder.weight, Cylinder.empty]

/-- Cylinder constraining indices `0, ..., m - 1` all to `false`, of weight `2^{-m}`. -/
def Cylinder.prefixFalse (m : Nat) : Cylinder where
  constraints := (List.range m).map (fun i => (i, false))
  nodupKeys := by
    rw [List.map_map]
    have hcomp : (Prod.fst ∘ fun i : Nat => (i, false)) = id := rfl
    rw [hcomp, List.map_id]
    exact List.nodup_range

/-- Exact weight of `Cylinder.prefixFalse m`. -/
@[simp]
theorem Cylinder.weight_prefixFalse (m : Nat) :
    (Cylinder.prefixFalse m).weight = (1 / 2 : ℚ) ^ m := by
  simp [Cylinder.weight, Cylinder.prefixFalse]

/-- Cylinder fixing the first `N` oracle bits according to `f : Fin N → Bool`. -/
def Cylinder.ofFin (N : Nat) (f : Fin N → Bool) : Cylinder where
  constraints := (List.finRange N).map (fun i => (i.val, f i))
  nodupKeys := by
    rw [List.map_map]
    have hcomp : (Prod.fst ∘ fun i : Fin N => (i.val, f i)) = Fin.val := rfl
    rw [hcomp]
    exact (List.nodup_finRange N).map Fin.val_injective

/-- Membership characterization for `Cylinder.ofFin`. -/
theorem Cylinder.mem_ofFin {N : Nat} {f : Fin N → Bool} {A : Oracle} :
    (Cylinder.ofFin N f).mem A ↔ ∀ i : Fin N, A i.val = f i := by
  constructor
  · intro h i
    exact h (i.val, f i) (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
  · intro h p hp
    rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
    exact h i

/-- Weight of `Cylinder.ofFin N f` is `(1 / 2)^N`. -/
@[simp]
theorem Cylinder.weight_ofFin (N : Nat) (f : Fin N → Bool) :
    (Cylinder.ofFin N f).weight = (1 / 2 : ℚ) ^ N := by
  simp [Cylinder.weight, Cylinder.ofFin]

/-- A set `S` of oracles has **Cantor dyadic outer measure zero** if for every rational `ε > 0`,
there is a countable sequence of dyadic cylinders covering `S` whose finite partial weight sums
are all strictly less than `ε`. -/
def IsMeasureZero (S : Set Oracle) : Prop :=
  ∀ ε : ℚ, 0 < ε →
    ∃ cover : Nat → Cylinder,
      (∀ A ∈ S, ∃ i : Nat, (cover i).mem A) ∧
      (∀ N : Nat, (Finset.range N).sum (fun i => (cover i).weight) < ε)

/-- Exact finite geometric sum `∑_{k < N} (1/2)^{k+1} = 1 - (1/2)^N`. -/
theorem geom_half_sum (N : Nat) :
    (Finset.range N).sum (fun k => (1 / 2 : ℚ) ^ (k + 1)) = 1 - (1 / 2 : ℚ) ^ N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Strict bound `∑_{k < N} (1/2)^{k+1} < 1`. -/
theorem geom_half_sum_lt_one (N : Nat) :
    (Finset.range N).sum (fun k => (1 / 2 : ℚ) ^ (k + 1)) < 1 := by
  rw [geom_half_sum]
  have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ N := by positivity
  linarith

/-- Archimedean upper bound in `ℚ`: every rational is strictly less than some natural number. -/
theorem exists_nat_gt_rat (q : ℚ) : ∃ n : Nat, q < (n : ℚ) := by
  refine ⟨q.num.natAbs + 1, ?_⟩
  have hq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden_pos : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hden_ge : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hnum_le : (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
    have h1 : (q.num : ℚ) ≤ ((q.num.natAbs : Int) : ℚ) := Rat.intCast_le_intCast.mpr Int.le_natAbs
    simpa using h1
  have hle : q ≤ (q.num.natAbs : ℚ) := by
    calc
      q = (q.num : ℚ) / (q.den : ℚ) := hq
      _ ≤ (q.num.natAbs : ℚ) := by
          rw [div_le_iff₀ hden_pos]
          have hnn : (0 : ℚ) ≤ (q.num.natAbs : ℚ) := by positivity
          nlinarith
  push_cast
  linarith

/-- Helper identifying a `Finset.range l.length` guarded sum with `(l.map f).sum`. -/
theorem sum_range_getElem_eq_list_map_sum {α : Type*} (l : List α) (f : α → ℚ) :
    (Finset.range l.length).sum (fun i => if hi : i < l.length then f l[i] else 0) =
      (l.map f).sum := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    simp only [List.length_append, List.length_singleton, Finset.sum_range_succ,
      List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
    have hhead :
        (Finset.range xs.length).sum (fun i =>
          if hi : i < xs.length + 1 then f ((xs ++ [x])[i]'(by simpa using hi)) else 0) =
        (Finset.range xs.length).sum (fun i =>
          if hi : i < xs.length then f xs[i] else 0) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [Finset.mem_range] at hi
      have hi1 : i < xs.length + 1 := Nat.lt_succ_of_lt hi
      simp only [hi, hi1, ↓reduceDIte]
      rw [List.getElem_append_left hi]
    rw [hhead, ih]
    simp [List.getElem_append_right (le_refl xs.length)]

/-- For every rational `ε > 0`, there exists `M : ℕ` with `(1/2)^M < ε`. -/
theorem exists_pow_half_lt {ε : ℚ} (hε : 0 < ε) : ∃ M : Nat, (1 / 2 : ℚ) ^ M < ε := by
  obtain ⟨M, hM⟩ := exists_nat_gt_rat (1 / ε)
  refine ⟨M, ?_⟩
  have h2M : (M : ℚ) < (2 : ℚ) ^ M := by
    have hnat : M < 2 ^ M := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hgt : 1 / ε < (2 : ℚ) ^ M := lt_trans hM h2M
  have hpos : (0 : ℚ) < (2 : ℚ) ^ M := by positivity
  rw [one_div, inv_pow, inv_lt_comm₀ hpos hε]
  simpa [one_div] using hgt

/-- For any rational `0 ≤ r < 1` and `ε > 0`, there exists `K : ℕ` with `r^K < ε`. -/
theorem exists_pow_lt {r ε : ℚ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hε : 0 < ε) :
    ∃ K : Nat, r ^ K < ε := by
  by_cases hr : r = 0
  · refine ⟨1, ?_⟩
    simpa [hr] using hε
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hdelta : 0 < (1 - r) / r := by positivity
    obtain ⟨K, hK⟩ := exists_nat_gt_rat ((1 / ε) / ((1 - r) / r))
    refine ⟨K, ?_⟩
    have hbern : 1 + (K : ℚ) * ((1 - r) / r) ≤ (1 / r) ^ K := by
      have hbase : 1 / r = 1 + (1 - r) / r := by field_simp; ring
      rw [hbase]
      clear hK hbase
      induction K with
      | zero => simp
      | succ k ih =>
        have hk0 : (0 : ℚ) ≤ (k : ℚ) * ((1 - r) / r) := by positivity
        calc
          1 + ((k + 1 : Nat) : ℚ) * ((1 - r) / r)
              = (1 + (k : ℚ) * ((1 - r) / r)) + (1 - r) / r := by push_cast; ring
          _ ≤ (1 + (k : ℚ) * ((1 - r) / r)) * (1 + (1 - r) / r) := by
                nlinarith
          _ ≤ (1 + (1 - r) / r) ^ k * (1 + (1 - r) / r) := by
                exact mul_le_mul_of_nonneg_right ih (by positivity)
          _ = (1 + (1 - r) / r) ^ (k + 1) := by rw [pow_succ]
    have h1 : 1 / ε < (K : ℚ) * ((1 - r) / r) := (div_lt_iff₀ hdelta).mp hK
    have h2 : 1 / ε < (1 / r) ^ K := by linarith
    have hpow_pos : (0 : ℚ) < r ^ K := by positivity
    have h2' : ε⁻¹ < (r ^ K)⁻¹ := by
      simpa [one_div, inv_pow] using h2
    exact (inv_lt_inv₀ hε hpow_pos).mp h2'

/-- The empty set has Cantor measure zero. -/
theorem isMeasureZero_empty : IsMeasureZero (∅ : Set Oracle) := by
  intro ε hε
  obtain ⟨M, hM⟩ := exists_pow_half_lt hε
  refine ⟨fun i => Cylinder.prefixFalse (M + i + 1), fun _ h => False.elim h, fun N => ?_⟩
  have hsum :
      (Finset.range N).sum (fun i => (Cylinder.prefixFalse (M + i + 1)).weight) =
        (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Cylinder.weight_prefixFalse]
    rw [show M + i + 1 = M + (i + 1) by omega, pow_add]
  rw [hsum]
  have hlt := geom_half_sum_lt_one N
  have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ M := by positivity
  calc
    (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1))
        < (1 / 2 : ℚ) ^ M * 1 := mul_lt_mul_of_pos_left hlt hpos
    _ = (1 / 2 : ℚ) ^ M := mul_one _
    _ < ε := hM

/-- Monotonicity: any subset of a measure-zero set has measure zero. -/
theorem isMeasureZero_mono {S T : Set Oracle} (hST : S ⊆ T) (hT : IsMeasureZero T) :
    IsMeasureZero S := by
  intro ε hε
  obtain ⟨cover, hcov, hwt⟩ := hT ε hε
  exact ⟨cover, fun A hA => hcov A (hST hA), hwt⟩

/-- Any set admitting finite cylinder covers of arbitrarily small rational total weight
has Cantor measure zero. -/
theorem isMeasureZero_of_finite_covers {S : Set Oracle}
    (h : ∀ ε : ℚ, 0 < ε →
      ∃ cs : List Cylinder,
        (∀ A ∈ S, ∃ c ∈ cs, c.mem A) ∧
        (cs.map Cylinder.weight).sum < ε) :
    IsMeasureZero S := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨cs, hcov, hsum⟩ := h (ε / 2) hε2
  obtain ⟨M, hM⟩ := exists_pow_half_lt hε2
  let cover : Nat → Cylinder := fun i =>
    if hi : i < cs.length then cs[i] else Cylinder.prefixFalse (M + i + 1)
  refine ⟨cover, ?_, ?_⟩
  · intro A hA
    obtain ⟨c, hc_mem, hcA⟩ := hcov A hA
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc_mem
    refine ⟨i, ?_⟩
    simpa [cover, hi] using hcA
  · intro N
    have hle :
        (Finset.range N).sum (fun i => (cover i).weight) ≤
          (Finset.range cs.length).sum (fun i =>
            if hi : i < cs.length then cs[i].weight else 0) +
          (Finset.range N).sum (fun i => (Cylinder.prefixFalse (M + i + 1)).weight) := by
      have hsplit :
          (Finset.range N).sum (fun i => (cover i).weight) ≤
            (Finset.range N).sum (fun i =>
              (if hi : i < cs.length then cs[i].weight else 0) +
              (Cylinder.prefixFalse (M + i + 1)).weight) := by
        apply Finset.sum_le_sum
        intro i _
        by_cases hi : i < cs.length
        · simp only [cover, hi, ↓reduceDIte]
          linarith [(Cylinder.prefixFalse (M + i + 1)).weight_nonneg]
        · simp only [cover, hi, ↓reduceDIte]
          linarith
      rw [Finset.sum_add_distrib] at hsplit
      have hfirst :
          (Finset.range N).sum (fun i => if hi : i < cs.length then cs[i].weight else 0) ≤
            (Finset.range cs.length).sum (fun i =>
              if hi : i < cs.length then cs[i].weight else 0) := by
        by_cases hN : N ≤ cs.length
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
            (fun i _ _ => by split_ifs; exact Cylinder.weight_nonneg _; exact le_rfl)
        · have hle' : cs.length ≤ N := Nat.le_of_not_ge hN
          have heq :
              (Finset.range N).sum (fun i => if hi : i < cs.length then cs[i].weight else 0) =
                (Finset.range cs.length).sum (fun i =>
                  if hi : i < cs.length then cs[i].weight else 0) := by
            symm
            apply Finset.sum_subset (Finset.range_mono hle')
            intro i _ hi
            simp only [Finset.mem_range] at hi
            simp [hi]
          exact le_of_eq heq
      linarith
    have hlist :
        (Finset.range cs.length).sum (fun i =>
          if hi : i < cs.length then cs[i].weight else 0) = (cs.map Cylinder.weight).sum :=
      sum_range_getElem_eq_list_map_sum cs Cylinder.weight
    have htail :
        (Finset.range N).sum (fun i => (Cylinder.prefixFalse (M + i + 1)).weight) < ε / 2 := by
      have hfac :
          (Finset.range N).sum (fun i => (Cylinder.prefixFalse (M + i + 1)).weight) =
            (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Cylinder.weight_prefixFalse]
        rw [show M + i + 1 = M + (i + 1) by omega, pow_add]
      rw [hfac]
      have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ M := by positivity
      calc
        (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1))
            < (1 / 2 : ℚ) ^ M * 1 := mul_lt_mul_of_pos_left (geom_half_sum_lt_one N) hpos
        _ = (1 / 2 : ℚ) ^ M := mul_one _
        _ < ε / 2 := hM
    linarith

/-- Prefix-cube criterion for Cantor measure zero: if for every `ε > 0` there is a finite
prefix horizon `R` and a finset `F` of `R`-bit assignments covering `S` with
`|F| / 2^R < ε`, then `IsMeasureZero S`. -/
theorem isMeasureZero_of_prefix_cubes {S : Set Oracle}
    (h : ∀ ε : ℚ, 0 < ε →
      ∃ (R : Nat) (F : Finset (Fin R → Bool)),
        (∀ A ∈ S, (fun i : Fin R => A i.val) ∈ F) ∧
        (F.card : ℚ) / (2 : ℚ) ^ R < ε) :
    IsMeasureZero S := by
  apply isMeasureZero_of_finite_covers
  intro ε hε
  obtain ⟨R, F, hcov, hcard⟩ := h ε hε
  let cs : List Cylinder := F.toList.map (Cylinder.ofFin R)
  refine ⟨cs, ?_, ?_⟩
  · intro A hA
    refine ⟨Cylinder.ofFin R (fun i : Fin R => A i.val), ?_, ?_⟩
    · exact List.mem_map.mpr ⟨_, Finset.mem_toList.mpr (hcov A hA), rfl⟩
    · exact Cylinder.mem_ofFin.mpr (fun _ => rfl)
  · have hmap : cs.map Cylinder.weight = List.replicate F.toList.length ((1 / 2 : ℚ) ^ R) := by
      simp only [cs, List.map_map]
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [hmap, List.sum_replicate, nsmul_eq_mul, Finset.length_toList]
    have heq : (F.card : ℚ) * (1 / 2 : ℚ) ^ R = (F.card : ℚ) / (2 : ℚ) ^ R := by
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [heq]
    exact hcard

/-- Countable union closure of Cantor outer measure zero (`isMeasureZero_iUnion`). -/
theorem isMeasureZero_iUnion {S : Nat → Set Oracle} (hS : ∀ k : Nat, IsMeasureZero (S k)) :
    IsMeasureZero (⋃ k : Nat, S k) := by
  intro ε hε
  have hcover : ∀ k : Nat,
      ∃ c : Nat → Cylinder,
        (∀ A ∈ S k, ∃ j : Nat, (c j).mem A) ∧
        (∀ N : Nat, (Finset.range N).sum (fun j => (c j).weight) <
          ε * (1 / 2 : ℚ) ^ (k + 1)) := by
    intro k
    exact hS k (ε * (1 / 2 : ℚ) ^ (k + 1)) (by positivity)
  choose c hcov hwt using hcover
  let cover : Nat → Cylinder := fun i => c (Nat.unpair i).1 (Nat.unpair i).2
  refine ⟨cover, ?_, ?_⟩
  · intro A hA
    rcases Set.mem_iUnion.mp hA with ⟨k, hk⟩
    obtain ⟨j, hj⟩ := hcov k A hk
    refine ⟨Nat.pair k j, ?_⟩
    simpa [cover, Nat.unpair_pair] using hj
  · intro N
    have hmap :
        (Finset.range N).sum (fun i => (cover i).weight) ≤
          (Finset.range N).sum (fun k =>
            (Finset.range N).sum (fun j => (c k j).weight)) := by
      rw [← Finset.sum_product']
      have hsub :
          (Finset.range N).image Nat.unpair ⊆ Finset.range N ×ˢ Finset.range N := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨lt_of_le_of_lt (Nat.unpair_left_le i) hi,
          lt_of_le_of_lt (Nat.unpair_right_le i) hi⟩
      have hinj : Set.InjOn Nat.unpair (Finset.range N : Set Nat) := by
        intro a _ b _ hab
        have := congrArg (fun p => Nat.pair p.1 p.2) hab
        simpa [Nat.pair_unpair] using this
      calc
        (Finset.range N).sum (fun i => (cover i).weight)
            = ((Finset.range N).image Nat.unpair).sum (fun p => (c p.1 p.2).weight) := by
                rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
        _ ≤ (Finset.range N ×ˢ Finset.range N).sum (fun p => (c p.1 p.2).weight) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub
                (fun p _ _ => Cylinder.weight_nonneg _)
    have hrow :
        (Finset.range N).sum (fun k =>
          (Finset.range N).sum (fun j => (c k j).weight)) ≤
        (Finset.range N).sum (fun k => ε * (1 / 2 : ℚ) ^ (k + 1)) := by
      apply Finset.sum_le_sum
      intro k _
      exact le_of_lt (hwt k N)
    have hgeom :
        (Finset.range N).sum (fun k => ε * (1 / 2 : ℚ) ^ (k + 1)) < ε := by
      rw [← Finset.mul_sum]
      calc
        ε * (Finset.range N).sum (fun k => (1 / 2 : ℚ) ^ (k + 1))
            < ε * 1 := mul_lt_mul_of_pos_left (geom_half_sum_lt_one N) hε
        _ = ε := mul_one ε
    linarith

/-- Binary union closure of Cantor outer measure zero. -/
theorem isMeasureZero_union {S T : Set Oracle} (hS : IsMeasureZero S) (hT : IsMeasureZero T) :
    IsMeasureZero (S ∪ T) := by
  have hsub : S ∪ T ⊆ ⋃ k : Nat, (if k = 0 then S else T) := by
    intro A hA
    rcases hA with hA | hA
    · exact Set.mem_iUnion.mpr ⟨0, by simpa using hA⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simpa using hA⟩
  apply isMeasureZero_mono hsub
  apply isMeasureZero_iUnion
  intro k
  by_cases hk : k = 0
  · simpa [hk] using hS
  · simpa [hk] using hT

/-- Summable-tail Borel–Cantelli lemma: if `S` lies inside every tail union `⋃_{n ≥ N₀} E n`
and each `E n` is covered by a finite list of cylinders of total weight `≤ bound n` whose
tails vanish, then `IsMeasureZero S`. -/
theorem isMeasureZero_of_tail_covers
    {S : Set Oracle} {E : Nat → Set Oracle}
    (hsub : ∀ N₀ : Nat, S ⊆ ⋃ n : Nat, E (N₀ + n))
    (covers : Nat → List Cylinder)
    (hcov : ∀ n : Nat, ∀ A ∈ E n, ∃ c ∈ covers n, c.mem A)
    (bound : Nat → ℚ)
    (hwt : ∀ n : Nat, ((covers n).map Cylinder.weight).sum ≤ bound n)
    (hsum : ∀ ε : ℚ, 0 < ε →
      ∃ N₀ : Nat, ∀ M : Nat, (Finset.range M).sum (fun k => bound (N₀ + k)) < ε) :
    IsMeasureZero S := by
  intro ε hε
  have hε2 : 0 < ε / 2 := by linarith
  obtain ⟨N₀, hN₀⟩ := hsum (ε / 2) hε2
  obtain ⟨M, hM⟩ := exists_pow_half_lt hε2
  let cover : Nat → Cylinder := fun i =>
    let k := (Nat.unpair i).1
    let j := (Nat.unpair i).2
    if hj : j < (covers (N₀ + k)).length then
      (covers (N₀ + k))[j]
    else
      Cylinder.prefixFalse (M + i + 1)
  refine ⟨cover, ?_, ?_⟩
  · intro A hA
    rcases Set.mem_iUnion.mp (hsub N₀ hA) with ⟨k, hk⟩
    obtain ⟨c, hc_mem, hcA⟩ := hcov (N₀ + k) A hk
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hc_mem
    refine ⟨Nat.pair k j, ?_⟩
    simpa [cover, Nat.unpair_pair, hj] using hcA
  · intro N
    let realW : Nat → ℚ := fun i =>
      let k := (Nat.unpair i).1
      let j := (Nat.unpair i).2
      if hj : j < (covers (N₀ + k)).length then ((covers (N₀ + k))[j]).weight else 0
    have hsplit :
        (Finset.range N).sum (fun i => (cover i).weight) ≤
          (Finset.range N).sum realW +
          (Finset.range N).sum (fun i => (Cylinder.prefixFalse (M + i + 1)).weight) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _
      dsimp only [cover, realW]
      split_ifs
      · linarith [(Cylinder.prefixFalse (M + i + 1)).weight_nonneg]
      · linarith
    have hreal_le :
        (Finset.range N).sum realW ≤
          (Finset.range N).sum (fun k => bound (N₀ + k)) := by
      have hinj : Set.InjOn Nat.unpair (Finset.range N : Set Nat) := by
        intro a _ b _ hab
        have := congrArg (fun p => Nat.pair p.1 p.2) hab
        simpa [Nat.pair_unpair] using this
      have hsub' :
          (Finset.range N).image Nat.unpair ⊆ Finset.range N ×ˢ Finset.range N := by
        intro p hp
        rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
        rw [Finset.mem_range] at hi
        rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
        exact ⟨lt_of_le_of_lt (Nat.unpair_left_le i) hi,
          lt_of_le_of_lt (Nat.unpair_right_le i) hi⟩
      let g : Nat × Nat → ℚ := fun p =>
        if hj : p.2 < (covers (N₀ + p.1)).length then ((covers (N₀ + p.1))[p.2]).weight else 0
      calc
        (Finset.range N).sum realW
            = ((Finset.range N).image Nat.unpair).sum g := by
                rw [Finset.sum_image (fun a ha b hb hab => hinj ha hb hab)]
        _ ≤ (Finset.range N ×ˢ Finset.range N).sum g :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub'
                (fun p _ _ => by show 0 ≤ g p; dsimp only [g]; split_ifs; exact Cylinder.weight_nonneg _; exact le_rfl)
        _ = (Finset.range N).sum (fun k => (Finset.range N).sum (fun j => g (k, j))) :=
              Finset.sum_product _ _ _
        _ ≤ (Finset.range N).sum (fun k => bound (N₀ + k)) := by
              apply Finset.sum_le_sum
              intro k _
              have hrow_le :
                  (Finset.range N).sum (fun j => g (k, j)) ≤
                    (Finset.range (covers (N₀ + k)).length).sum (fun j => g (k, j)) := by
                by_cases hN : N ≤ (covers (N₀ + k)).length
                · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN)
                    (fun j _ _ => by
                      show 0 ≤ g (k, j); dsimp only [g]
                      split_ifs; exact Cylinder.weight_nonneg _; exact le_rfl)
                · have hle' : (covers (N₀ + k)).length ≤ N := Nat.le_of_not_ge hN
                  apply le_of_eq
                  symm
                  apply Finset.sum_subset (Finset.range_mono hle')
                  intro j _ hj
                  simp only [Finset.mem_range] at hj
                  simp [g, hj]
              have hlist :
                  (Finset.range (covers (N₀ + k)).length).sum (fun j => g (k, j)) =
                    ((covers (N₀ + k)).map Cylinder.weight).sum :=
                sum_range_getElem_eq_list_map_sum (covers (N₀ + k)) Cylinder.weight
              exact le_trans hrow_le (hlist ▸ hwt (N₀ + k))
    have htail :
        (Finset.range N).sum (fun i => (Cylinder.prefixFalse (M + i + 1)).weight) < ε / 2 := by
      have hfac :
          (Finset.range N).sum (fun i => (Cylinder.prefixFalse (M + i + 1)).weight) =
            (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        simp only [Cylinder.weight_prefixFalse]
        rw [show M + i + 1 = M + (i + 1) by omega, pow_add]
      rw [hfac]
      have hpos : (0 : ℚ) < (1 / 2 : ℚ) ^ M := by positivity
      calc
        (1 / 2 : ℚ) ^ M * (Finset.range N).sum (fun i => (1 / 2 : ℚ) ^ (i + 1))
            < (1 / 2 : ℚ) ^ M * 1 := mul_lt_mul_of_pos_left (geom_half_sum_lt_one N) hpos
        _ = (1 / 2 : ℚ) ^ M := mul_one _
        _ < ε / 2 := hM
    have hbound_lt := hN₀ N
    linarith

/-! ### Non-Triviality of Cantor Outer Measure via Conditional-Weight Martingale -/

/-- Boolean test checking whether all constraints of cylinder `c` within `[0, p.length)` agree
with the finite prefix `p`. -/
def prefixConsistent (p : List Bool) (c : Cylinder) : Bool :=
  c.constraints.all (fun kv =>
    match p[kv.1]? with
    | none => true
    | some b => b == kv.2)

/-- Number of constraints of cylinder `c` at indices `≥ p.length`. -/
def prefixRemCount (p : List Bool) (c : Cylinder) : Nat :=
  (c.constraints.filter (fun kv => decide (p.length ≤ kv.1))).length

/-- Conditional dyadic measure of cylinder `c` given the finite oracle prefix `p`. -/
def condWeight (p : List Bool) (c : Cylinder) : ℚ :=
  if prefixConsistent p c then (1 / 2 : ℚ) ^ (prefixRemCount p c) else 0

/-- `condWeight` is always nonnegative. -/
theorem condWeight_nonneg (p : List Bool) (c : Cylinder) : 0 ≤ condWeight p c := by
  unfold condWeight
  split_ifs
  · positivity
  · exact le_rfl

/-- At the empty prefix, `condWeight [] c = c.weight`. -/
@[simp]
theorem condWeight_nil (c : Cylinder) : condWeight [] c = c.weight := by
  simp [condWeight, prefixConsistent, prefixRemCount, Cylinder.weight]

/-- Extending prefix `p` by one bit preserves the exact conditional-weight martingale identity:
`condWeight (p ++ [false]) c + condWeight (p ++ [true]) c = 2 * condWeight p c`. -/
theorem condWeight_martingale (p : List Bool) (c : Cylinder) :
    condWeight (p ++ [false]) c + condWeight (p ++ [true]) c = 2 * condWeight p c := by
  have hget : ∀ (b : Bool) (i : Nat),
      (p ++ [b])[i]? = if i < p.length then p[i]? else if i = p.length then some b else none := by
    intro b i
    by_cases hlt : i < p.length
    · simp [List.getElem?_append_left hlt, hlt]
    · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)]
      simp only [hlt, ↓reduceIte]
      by_cases heq : i = p.length
      · subst heq; simp
      · have hgt : i - p.length ≥ 1 := by omega
        have hlen : [b].length ≤ i - p.length := by simpa using hgt
        simp [List.getElem?_eq_none hlen, heq]
  have hcons_ext : ∀ (b : Bool),
      prefixConsistent (p ++ [b]) c =
        (prefixConsistent p c &&
          c.constraints.all (fun kv => if kv.1 = p.length then b == kv.2 else true)) := by
    intro b
    unfold prefixConsistent
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, List.all_eq_true]
    constructor
    · intro h
      refine ⟨fun kv hkv => ?_, fun kv hkv => ?_⟩
      · have h' := h kv hkv
        rw [hget b kv.1] at h'
        by_cases hlt : kv.1 < p.length
        · simpa [hlt] using h'
        · have hnone : p[kv.1]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
          simp [hnone]
      · have h' := h kv hkv
        rw [hget b kv.1] at h'
        by_cases heq : kv.1 = p.length
        · have hnlt : ¬ kv.1 < p.length := by omega
          simpa [heq, hnlt] using h'
        · simp [heq]
    · rintro ⟨h1, h2⟩ kv hkv
      rw [hget b kv.1]
      by_cases hlt : kv.1 < p.length
      · simpa [hlt] using h1 kv hkv
      · by_cases heq : kv.1 = p.length
        · simpa [hlt, heq] using h2 kv hkv
        · simp [hlt, heq]
  have hrem_split :
      prefixRemCount p c =
        prefixRemCount (p ++ [false]) c +
          (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length := by
    unfold prefixRemCount
    simp only [List.length_append, List.length_singleton]
    have haux : ∀ (l : List (Nat × Bool)),
        (l.filter (fun kv => decide (p.length ≤ kv.1))).length =
          (l.filter (fun kv => decide (p.length + 1 ≤ kv.1))).length +
          (l.filter (fun kv => decide (kv.1 = p.length))).length := by
      intro l
      induction l with
      | nil => simp
      | cons kv t ih =>
        simp only [List.filter_cons]
        by_cases hlt : p.length + 1 ≤ kv.1
        · have h1 : p.length ≤ kv.1 := by omega
          have h2 : ¬ kv.1 = p.length := by omega
          simp [h1, hlt, h2, ih]; omega
        · by_cases heq : kv.1 = p.length
          · simp [heq, ih]; omega
          · have h1 : ¬ p.length ≤ kv.1 := by omega
            simp [h1, hlt, heq, ih]
    exact haux c.constraints
  have hrem_eq : prefixRemCount (p ++ [true]) c = prefixRemCount (p ++ [false]) c := by
    simp [prefixRemCount]
  by_cases hpc : prefixConsistent p c = false
  · unfold condWeight
    rw [hcons_ext false, hcons_ext true, hpc]
    simp
  · have hpc' : prefixConsistent p c = true := Bool.eq_true_of_not_eq_false hpc
    have hcount_le :
        (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length ≤ 1 := by
      have hnd := c.nodupKeys
      have hsub_nd :
          ((c.constraints.filter (fun kv => decide (kv.1 = p.length))).map Prod.fst).Nodup :=
        c.nodupKeys.sublist (List.filter_sublist.map Prod.fst)
      have hall_eq :
          ∀ x ∈ (c.constraints.filter (fun kv => decide (kv.1 = p.length))).map Prod.fst,
            x = p.length := by
        intro x hx
        rcases List.mem_map.mp hx with ⟨kv, hkv, rfl⟩
        exact of_decide_eq_true (List.mem_filter.mp hkv).2
      have hlen_eq :
          (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length =
            ((c.constraints.filter (fun kv => decide (kv.1 = p.length))).map Prod.fst).length := by
        simp
      rw [hlen_eq]
      cases hlist : (c.constraints.filter (fun kv => decide (kv.1 = p.length))).map Prod.fst with
      | nil => simp
      | cons a tl =>
        cases tl with
        | nil => simp
        | cons b tl' =>
          rw [hlist] at hsub_nd hall_eq
          have ha : a = p.length := hall_eq a (by simp)
          have hb : b = p.length := hall_eq b (by simp)
          have hne : a ≠ b := (List.nodup_cons.mp hsub_nd).1 |> fun h => fun heq =>
            h (by simp [heq])
          exact False.elim (hne (ha.trans hb.symm))
    by_cases hzero : (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length = 0
    · have hno : ∀ kv ∈ c.constraints, kv.1 ≠ p.length := by
        intro kv hkv heq
        have hmem : kv ∈ c.constraints.filter (fun kv => decide (kv.1 = p.length)) :=
          List.mem_filter.mpr ⟨hkv, decide_eq_true heq⟩
        have hpos : 0 < (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length :=
          List.length_pos_of_mem hmem
        omega
      have hcF : prefixConsistent (p ++ [false]) c = true := by
        rw [hcons_ext false, hpc']
        simp only [Bool.true_and, List.all_eq_true]
        intro kv hkv
        simp [hno kv hkv]
      have hcT : prefixConsistent (p ++ [true]) c = true := by
        rw [hcons_ext true, hpc']
        simp only [Bool.true_and, List.all_eq_true]
        intro kv hkv
        simp [hno kv hkv]
      have hrem0 : prefixRemCount p c = prefixRemCount (p ++ [false]) c := by omega
      unfold condWeight
      rw [hcF, hcT, hpc', hrem_eq, hrem0]
      simp only [↓reduceIte]
      ring
    · have hone : (c.constraints.filter (fun kv => decide (kv.1 = p.length))).length = 1 := by
        omega
      have hne_nil : c.constraints.filter (fun kv => decide (kv.1 = p.length)) ≠ [] := by
        intro hnil; simp [hnil] at hone
      obtain ⟨kv0, hkv0_mem⟩ := List.exists_mem_of_ne_nil _ hne_nil
      have hkv0_in : kv0 ∈ c.constraints := (List.mem_filter.mp hkv0_mem).1
      have hkv0_key : kv0.1 = p.length := of_decide_eq_true (List.mem_filter.mp hkv0_mem).2
      have huniq : ∀ kv ∈ c.constraints, kv.1 = p.length → kv = kv0 := by
        intro kv hkv hkey
        have hmem : kv ∈ c.constraints.filter (fun kv => decide (kv.1 = p.length)) :=
          List.mem_filter.mpr ⟨hkv, decide_eq_true hkey⟩
        cases hf : c.constraints.filter (fun kv => decide (kv.1 = p.length)) with
        | nil => rw [hf] at hmem; cases hmem
        | cons x xs =>
          cases xs with
          | nil =>
            rw [hf] at hmem hkv0_mem
            have hx1 : kv = x := List.mem_singleton.mp hmem
            have hx2 : kv0 = x := List.mem_singleton.mp hkv0_mem
            exact hx1.trans hx2.symm
          | cons y ys =>
            rw [hf] at hone
            simp at hone
      have hrem1 : prefixRemCount p c = prefixRemCount (p ++ [false]) c + 1 := by omega
      have hcMatch : prefixConsistent (p ++ [kv0.2]) c = true := by
        rw [hcons_ext kv0.2, hpc']
        simp only [Bool.true_and, List.all_eq_true]
        intro kv hkv
        by_cases hkey : kv.1 = p.length
        · have heq := huniq kv hkv hkey
          subst heq
          simp [hkey]
        · simp [hkey]
      have hcMiss : prefixConsistent (p ++ [!kv0.2]) c = false := by
        rw [hcons_ext (!kv0.2), hpc']
        simp only [Bool.true_and]
        apply Bool.eq_false_iff.mpr
        intro hall
        have h' := List.all_eq_true.mp hall kv0 hkv0_in
        simp only [hkv0_key, ↓reduceIte] at h'
        cases hb : kv0.2 <;> simp [hb] at h'
      cases hb : kv0.2 with
      | false =>
        rw [hb] at hcMatch hcMiss
        simp only [Bool.not_false] at hcMiss
        unfold condWeight
        rw [hcMatch, hcMiss, hpc', hrem1]
        simp only [↓reduceIte, Bool.false_eq_true, add_zero, pow_succ]
        ring
      | true =>
        rw [hb] at hcMatch hcMiss
        simp only [Bool.not_true] at hcMiss
        unfold condWeight
        rw [hcMatch, hcMiss, hpc', hrem_eq, hrem1]
        simp only [↓reduceIte, Bool.false_eq_true, zero_add, pow_succ]
        ring

/-- Conditional weight scales by at most `2^|p|` relative to unconditional weight. -/
theorem condWeight_le_pow_mul_weight (p : List Bool) (c : Cylinder) :
    condWeight p c ≤ (2 : ℚ) ^ p.length * c.weight := by
  induction p using List.reverseRecOn with
  | nil => simp
  | append_singleton p b ih =>
    have hmart := condWeight_martingale p c
    have hnn_f := condWeight_nonneg (p ++ [false]) c
    have hnn_t := condWeight_nonneg (p ++ [true]) c
    have hstep : condWeight (p ++ [b]) c ≤ 2 * condWeight p c := by
      cases b <;> linarith
    simp only [List.length_append, List.length_singleton, pow_succ]
    linarith

/-- If a cylinder `c` covers oracle `A`, and `p` is a prefix of `A` strictly longer than
every constrained index in `c`, then `condWeight p c = 1`. -/
theorem condWeight_eq_one_of_mem {A : Oracle} {c : Cylinder} (hA : c.mem A)
    {p : List Bool} (hp_agree : ∀ i : Nat, (hi : i < p.length) → p[i] = A i)
    (hp_long : ∀ kv ∈ c.constraints, kv.1 < p.length) :
    condWeight p c = 1 := by
  unfold condWeight
  have hcons : prefixConsistent p c = true := by
    unfold prefixConsistent
    apply List.all_eq_true.mpr
    intro kv hkv
    have hlt := hp_long kv hkv
    rw [List.getElem?_eq_getElem hlt, hp_agree kv.1 hlt, hA kv hkv]
    simp
  have hrem : prefixRemCount p c = 0 := by
    unfold prefixRemCount
    have hnil : c.constraints.filter (fun kv => decide (p.length ≤ kv.1)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro kv hkv
      have hlt := hp_long kv hkv
      simp [Nat.not_le.mpr hlt]
    simp [hnil]
  simp [hcons, hrem]

/-- No dyadic cylinder has Cantor measure zero (`not_isMeasureZero_cylinder`). -/
theorem not_isMeasureZero_cylinder (c₀ : Cylinder) : ¬ IsMeasureZero {A : Oracle | c₀.mem A} := by
  intro hzero
  let L : Nat := c₀.constraints.foldl (fun acc kv => max acc (kv.1 + 1)) 0
  have hL : ∀ kv ∈ c₀.constraints, kv.1 < L := by
    have haux : ∀ (l : List (Nat × Bool)) (init : Nat),
        (∀ kv ∈ l, kv.1 < l.foldl (fun acc kv => max acc (kv.1 + 1)) init) ∧
        init ≤ l.foldl (fun acc kv => max acc (kv.1 + 1)) init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨fun _ h => (by cases h), le_refl init⟩
      | cons kv t ih =>
        intro init
        obtain ⟨ht1, ht2⟩ := ih (max init (kv.1 + 1))
        refine ⟨?_, le_trans (le_max_left _ _) ht2⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) ht2)
        · exact ht1 x hx'
    exact (haux c₀.constraints 0).1
  let p₀ : List Bool := List.ofFn (fun i : Fin L =>
    match c₀.constraints.find? (fun kv => kv.1 == i.val) with
    | some kv => kv.2
    | none => false)
  have hp₀_len : p₀.length = L := List.length_ofFn
  have hp₀_c₀ : ∀ kv (hkv : kv ∈ c₀.constraints),
      p₀[kv.1]'(by rw [hp₀_len]; exact hL kv hkv) = kv.2 := by
    intro kv hkv
    have hlt : kv.1 < L := hL kv hkv
    simp only [p₀, List.getElem_ofFn]
    have hfind : c₀.constraints.find? (fun x => x.1 == kv.1) = some kv := by
      have hmem_some : (c₀.constraints.find? (fun x => x.1 == kv.1)).isSome := by
        rw [List.find?_isSome]
        exact ⟨kv, hkv, by simp⟩
      rcases Option.isSome_iff_exists.mp hmem_some with ⟨x, hx⟩
      have hx_in : x ∈ c₀.constraints := List.mem_of_find?_eq_some hx
      have hx_key : x.1 = kv.1 := of_decide_eq_true (by simpa using List.find?_some hx)
      have heq : x = kv := by
        have hnd := c₀.nodupKeys
        obtain ⟨i1, hi1, rfl⟩ := List.getElem_of_mem hx_in
        obtain ⟨i2, hi2, hkv_eq⟩ := List.getElem_of_mem hkv
        have hsame : (c₀.constraints.map Prod.fst)[i1]'(by simp [hi1]) =
            (c₀.constraints.map Prod.fst)[i2]'(by simp [hi2]) := by
          simp [hkv_eq, hx_key]
        have hi_eq : i1 = i2 := by
          have hfin : (⟨i1, by simp [hi1]⟩ : Fin (c₀.constraints.map Prod.fst).length) =
              ⟨i2, by simp [hi2]⟩ := (List.nodup_iff_injective_getElem.mp hnd) hsame
          exact congrArg Fin.val hfin
        subst hi_eq
        exact hkv_eq
      rw [hx, heq]
    simp [hfind]
  have hε_pos : (0 : ℚ) < (1 / 2 : ℚ) * (1 / 2 : ℚ) ^ L := by positivity
  obtain ⟨cover, hcov, hwt⟩ := hzero ((1 / 2 : ℚ) * (1 / 2 : ℚ) ^ L) hε_pos
  have hbase : ∀ N : Nat, (Finset.range N).sum (fun i => condWeight p₀ (cover i)) ≤ 1 / 2 := by
    intro N
    calc
      (Finset.range N).sum (fun i => condWeight p₀ (cover i))
          ≤ (Finset.range N).sum (fun i => (2 : ℚ) ^ L * (cover i).weight) := by
              apply Finset.sum_le_sum
              intro i _
              simpa [hp₀_len] using condWeight_le_pow_mul_weight p₀ (cover i)
      _ = (2 : ℚ) ^ L * (Finset.range N).sum (fun i => (cover i).weight) := by
              rw [← Finset.mul_sum]
      _ ≤ (2 : ℚ) ^ L * ((1 / 2 : ℚ) * (1 / 2 : ℚ) ^ L) := by
              exact mul_le_mul_of_nonneg_left (le_of_lt (hwt N)) (by positivity)
      _ = (1 / 2 : ℚ) * ((2 : ℚ) * (1 / 2 : ℚ)) ^ L := by
              rw [mul_pow]; ring
      _ = 1 / 2 := by norm_num
  have hstep_exists : ∀ p : List Bool,
      (∀ N : Nat, (Finset.range N).sum (fun i => condWeight p (cover i)) ≤ 1 / 2) →
      ∃ b : Bool,
        ∀ N : Nat, (Finset.range N).sum (fun i => condWeight (p ++ [b]) (cover i)) ≤ 1 / 2 := by
    intro p hp
    by_contra hnone
    push Not at hnone
    obtain ⟨N₁, hN₁⟩ := hnone false
    obtain ⟨N₂, hN₂⟩ := hnone true
    let N := max N₁ N₂
    have h1 : (Finset.range N).sum (fun i => condWeight (p ++ [false]) (cover i)) > 1 / 2 :=
      lt_of_lt_of_le hN₁ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left _ _))
        (fun _ _ _ => condWeight_nonneg _ _))
    have h2 : (Finset.range N).sum (fun i => condWeight (p ++ [true]) (cover i)) > 1 / 2 :=
      lt_of_lt_of_le hN₂ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right _ _))
        (fun _ _ _ => condWeight_nonneg _ _))
    have hsum_eq :
        (Finset.range N).sum (fun i => condWeight (p ++ [false]) (cover i)) +
        (Finset.range N).sum (fun i => condWeight (p ++ [true]) (cover i)) =
          2 * (Finset.range N).sum (fun i => condWeight p (cover i)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => condWeight_martingale p (cover i))
    have hpN := hp N
    linarith
  let GoodP (k : Nat) :=
    { p : List Bool //
      p.length = L + k ∧
      (∀ N : Nat, (Finset.range N).sum (fun i => condWeight p (cover i)) ≤ 1 / 2) }
  let seq : (k : Nat) → GoodP k :=
    Nat.rec
      ⟨p₀, by simp [hp₀_len], hbase⟩
      (fun k prev =>
        let b := Classical.choose (hstep_exists prev.1 prev.2.2)
        let hb := Classical.choose_spec (hstep_exists prev.1 prev.2.2)
        ⟨prev.1 ++ [b], by simp [prev.2.1]; omega, hb⟩)
  have hseq_step : ∀ k : Nat, ∃ b : Bool, (seq (k + 1)).1 = (seq k).1 ++ [b] := fun k =>
    ⟨Classical.choose (hstep_exists (seq k).1 (seq k).2.2), rfl⟩
  have hseq_len : ∀ k : Nat, (seq k).1.length = L + k := fun k => (seq k).2.1
  have hseq_mono : ∀ {k m : Nat}, k ≤ m → (seq k).1.length ≤ (seq m).1.length := by
    intro k m hkm
    rw [hseq_len k, hseq_len m]
    exact Nat.add_le_add_left hkm L
  have hseq_prefix : ∀ k m : Nat, (hkm : k ≤ m) →
      ∀ i : Nat, (hi : i < (seq k).1.length) →
        (seq m).1[i]'(lt_of_lt_of_le hi (hseq_mono hkm)) = (seq k).1[i] := by
    intro k m hkm
    induction hkm with
    | refl => intro _ _; rfl
    | @step m' hkm' ih =>
      intro i hi
      have hlen_m' : i < (seq m').1.length := lt_of_lt_of_le hi (hseq_mono hkm')
      obtain ⟨b, hb⟩ := hseq_step m'
      have hidx : (seq (m' + 1)).1[i]'(lt_of_lt_of_le hi (hseq_mono (Nat.le_succ_of_le hkm'))) =
          ((seq m').1 ++ [b])[i]'(by simp; omega) := by
        congr 1
      rw [hidx, List.getElem_append_left hlen_m']
      exact ih i hi
  let A : Oracle := fun i => (seq (i + 1)).1[i]'(by rw [hseq_len (i + 1)]; omega)
  have hA_agree : ∀ k : Nat, ∀ i : Nat, (hi : i < (seq k).1.length) → (seq k).1[i] = A i := by
    intro k i hi
    dsimp only [A]
    by_cases hle : k ≤ i + 1
    · exact (hseq_prefix k (i + 1) hle i hi).symm
    · exact hseq_prefix (i + 1) k (by omega) i (by rw [hseq_len (i + 1)]; omega)
  have hA_c₀ : c₀.mem A := by
    intro kv hkv
    have hlt : kv.1 < L := hL kv hkv
    have h1 := hA_agree 0 kv.1 (by rw [hseq_len 0]; omega)
    rw [← h1]
    exact hp₀_c₀ kv hkv
  obtain ⟨idx, hidx⟩ := hcov A hA_c₀
  let K : Nat := (cover idx).constraints.foldl (fun acc kv => max acc (kv.1 + 1)) 0
  have hK : ∀ kv ∈ (cover idx).constraints, kv.1 < K := by
    have haux : ∀ (l : List (Nat × Bool)) (init : Nat),
        (∀ kv ∈ l, kv.1 < l.foldl (fun acc kv => max acc (kv.1 + 1)) init) ∧
        init ≤ l.foldl (fun acc kv => max acc (kv.1 + 1)) init := by
      intro l
      induction l with
      | nil => intro init; exact ⟨fun _ h => (by cases h), le_refl init⟩
      | cons kv t ih =>
        intro init
        obtain ⟨ht1, ht2⟩ := ih (max init (kv.1 + 1))
        refine ⟨?_, le_trans (le_max_left _ _) ht2⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) ht2)
        · exact ht1 x hx'
    exact (haux (cover idx).constraints 0).1
  have hcw1 : condWeight (seq K).1 (cover idx) = 1 :=
    condWeight_eq_one_of_mem hidx (hA_agree K) (fun kv hkv => by
      have hlen := (seq K).2.1
      have hlt := hK kv hkv
      omega)
  have hsum_le := (seq K).2.2 (idx + 1)
  have hterm_le : condWeight (seq K).1 (cover idx) ≤
      (Finset.range (idx + 1)).sum (fun i => condWeight (seq K).1 (cover i)) :=
    Finset.single_le_sum (fun i _ => condWeight_nonneg _ _) (Finset.mem_range.mpr (Nat.lt_succ_self _))
  linarith

/-- Cantor space `{0,1}^ℕ` does not have measure zero (`not_isMeasureZero_univ`). -/
theorem not_isMeasureZero_univ : ¬ IsMeasureZero (Set.univ : Set Oracle) := by
  have heq : (Set.univ : Set Oracle) = {A : Oracle | Cylinder.empty.mem A} := by
    ext A
    simp [Cylinder.mem_empty]
  rw [heq]
  exact not_isMeasureZero_cylinder Cylinder.empty

/-- Every measure-zero set has a nonempty complement (there exists an oracle outside it). -/
theorem exists_not_mem_of_isMeasureZero {S : Set Oracle} (hS : IsMeasureZero S) :
    ∃ A : Oracle, A ∉ S := by
  by_contra h
  push Not at h
  exact not_isMeasureZero_univ (isMeasureZero_mono (fun A _ => h A) hS)

/-- Every dyadic cylinder contains an oracle outside any given measure-zero set. -/
theorem exists_mem_cylinder_not_mem_of_isMeasureZero (c : Cylinder) {S : Set Oracle}
    (hS : IsMeasureZero S) : ∃ A : Oracle, c.mem A ∧ A ∉ S := by
  by_contra h
  push Not at h
  exact not_isMeasureZero_cylinder c (isMeasureZero_mono (fun A hA => h A hA) hS)

/-! ## Section 3: Concrete Clocked Relativized Oracle Machines -/

/-- Syntactic AST for concrete clocked polynomial-time oracle programs operating on binary words.
Each step consumes 1 unit of fuel and grows word lengths by at most 1 bit, ensuring explicit
polynomial query-count and query-length upper bounds. -/
inductive OracleTerm : Type where
  -- Read word register `i` from the local environment (`[]` if out of bounds).
  | var (i : Nat)
  -- Emit a fixed binary word literal.
  | constWord (w : Word)
  -- Prepend bit `b` to the word returned by `e`.
  | consBit (b : Bool) (e : OracleTerm)
  -- Drop the leading bit of the word returned by `e` (`[]` on `[]`).
  | tailWord (e : OracleTerm)
  -- Extract the leading bit as a singleton word (`[]` on `[]`).
  | headWord (e : OracleTerm)
  -- Word equality test returning `[true]` if equal and `[]` otherwise.
  | eqWord (e₁ e₂ : OracleTerm)
  -- Conditional branch testing non-emptiness of `c`.
  | ite (c t e : OracleTerm)
  -- Local `let` binding pushing `e₁`'s result onto the front of the environment for `e₂`.
  | letIn (e₁ e₂ : OracleTerm)
  -- Adaptive oracle query: evaluate `e` to `q`, query `A (wordToNat q)`, record `q` in trace.
  | query (e : OracleTerm)
  -- Subroutine invocation: evaluate `sub` in the clean 2-word environment `[v₁, v₂]`.
  | call2 (e₁ e₂ sub : OracleTerm)
  -- Bounded two-accumulator loop iterating `|cnt|` times over `step1` and `step2`.
  | iter2 (cnt init1 init2 step1 step2 : OracleTerm)
  deriving DecidableEq, Repr

/-- Maximum length of any word in an environment list. -/
def maxEnvLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (maxEnvLen ws)

/-- Indexing into `env` yields a word of length at most `maxEnvLen env`. -/
theorem getD_length_le_maxEnvLen : ∀ (env : List Word) (i : Nat),
    (env.getD i []).length ≤ maxEnvLen env
  | [], _ => by simp [maxEnvLen]
  | w :: ws, 0 => by simp [maxEnvLen]
  | w :: ws, i + 1 => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, maxEnvLen]
    exact le_trans (getD_length_le_maxEnvLen ws i) (le_max_right _ _)

/-- Maximum constant-literal length appearing inside an `OracleTerm` (at least `1`). -/
def maxConstLen : OracleTerm → Nat
  | .var _ => 1
  | .constWord w => max 1 w.length
  | .consBit _ e => maxConstLen e
  | .tailWord e => maxConstLen e
  | .headWord e => maxConstLen e
  | .eqWord e₁ e₂ => max (maxConstLen e₁) (maxConstLen e₂)
  | .ite c t e => max (maxConstLen c) (max (maxConstLen t) (maxConstLen e))
  | .letIn e₁ e₂ => max (maxConstLen e₁) (maxConstLen e₂)
  | .query e => maxConstLen e
  | .call2 e₁ e₂ sub => max (maxConstLen e₁) (max (maxConstLen e₂) (maxConstLen sub))
  | .iter2 cnt i1 i2 s1 s2 =>
      max (maxConstLen cnt)
        (max (maxConstLen i1) (max (maxConstLen i2) (max (maxConstLen s1) (maxConstLen s2))))

/-- `maxConstLen` is always at least `1`. -/
theorem one_le_maxConstLen : ∀ t : OracleTerm, 1 ≤ maxConstLen t
  | .var _ => le_refl 1
  | .constWord _ => le_max_left 1 _
  | .consBit _ e => one_le_maxConstLen e
  | .tailWord e => one_le_maxConstLen e
  | .headWord e => one_le_maxConstLen e
  | .eqWord e₁ _ => le_trans (one_le_maxConstLen e₁) (le_max_left _ _)
  | .ite c _ _ => le_trans (one_le_maxConstLen c) (le_max_left _ _)
  | .letIn e₁ _ => le_trans (one_le_maxConstLen e₁) (le_max_left _ _)
  | .query e => one_le_maxConstLen e
  | .call2 e₁ _ _ => le_trans (one_le_maxConstLen e₁) (le_max_left _ _)
  | .iter2 cnt _ _ _ _ => le_trans (one_le_maxConstLen cnt) (le_max_left _ _)


mutual
/-- Operational evaluator for `OracleTerm`, returning `(output_word, query_trace, remaining_fuel)`.
Guards recursive fuel threading with `min` for syntactic termination; `evalTerm_rem_le` proves
`remaining_fuel ≤ fuel`, so `min` is always a no-op. -/
def evalTerm (A : Oracle) : Nat → List Word → OracleTerm → Option (Word × List Word × Nat)
  | 0, _, _ => none
  | fuel + 1, env, .var i => some (env.getD i [], [], fuel)
  | fuel + 1, _, .constWord w => some (w, [], fuel)
  | fuel + 1, env, .consBit b e =>
      match evalTerm A fuel env e with
      | none => none
      | some (v, tr, f') => some (b :: v, tr, min f' fuel)
  | fuel + 1, env, .tailWord e =>
      match evalTerm A fuel env e with
      | none => none
      | some (v, tr, f') => some (v.tail, tr, min f' fuel)
  | fuel + 1, env, .headWord e =>
      match evalTerm A fuel env e with
      | none => none
      | some (v, tr, f') => some (match v with | [] => [] | b :: _ => [b], tr, min f' fuel)
  | fuel + 1, env, .eqWord e₁ e₂ =>
      match evalTerm A fuel env e₁ with
      | none => none
      | some (v₁, tr₁, f₁) =>
          match evalTerm A (min f₁ fuel) env e₂ with
          | none => none
          | some (v₂, tr₂, f₂) =>
              some (if v₁ == v₂ then [true] else [], tr₁ ++ tr₂, min f₂ (min f₁ fuel))
  | fuel + 1, env, .ite c t e =>
      match evalTerm A fuel env c with
      | none => none
      | some (vc, trc, fc) =>
          match evalTerm A (min fc fuel) env (if vc.isEmpty then e else t) with
          | none => none
          | some (v, tr, f') => some (v, trc ++ tr, min f' (min fc fuel))
  | fuel + 1, env, .letIn e₁ e₂ =>
      match evalTerm A fuel env e₁ with
      | none => none
      | some (v₁, tr₁, f₁) =>
          match evalTerm A (min f₁ fuel) (v₁ :: env) e₂ with
          | none => none
          | some (v₂, tr₂, f₂) => some (v₂, tr₁ ++ tr₂, min f₂ (min f₁ fuel))
  | fuel + 1, env, .query e =>
      match evalTerm A fuel env e with
      | none => none
      | some (q, tr, f') =>
          some (if A (wordToNat q) then [true] else [], tr ++ [q], min f' fuel)
  | fuel + 1, env, .call2 e₁ e₂ sub =>
      match evalTerm A fuel env e₁ with
      | none => none
      | some (v₁, tr₁, f₁) =>
          match evalTerm A (min f₁ fuel) env e₂ with
          | none => none
          | some (v₂, tr₂, f₂) =>
              match evalTerm A (min f₂ (min f₁ fuel)) [v₁, v₂] sub with
              | none => none
              | some (v₃, tr₃, f₃) =>
                  some (v₃, tr₁ ++ tr₂ ++ tr₃, min f₃ (min f₂ (min f₁ fuel)))
  | fuel + 1, env, .iter2 cnt i1 i2 s1 s2 =>
      match evalTerm A fuel env cnt with
      | none => none
      | some (vc, trc, fc) =>
          match evalTerm A (min fc fuel) env i1 with
          | none => none
          | some (v1, tr1, f1) =>
              match evalTerm A (min f1 (min fc fuel)) env i2 with
              | none => none
              | some (v2, tr2, f2) =>
                  evalIter2 A (min f2 (min f1 (min fc fuel))) env s1 s2 vc v1 v2
                    (trc ++ tr1 ++ tr2)
termination_by fuel => fuel
decreasing_by all_goals omega

/-- Operational loop evaluator for `OracleTerm.iter2`. -/
def evalIter2 (A : Oracle) : Nat → List Word → OracleTerm → OracleTerm →
    Word → Word → Word → List Word → Option (Word × List Word × Nat)
  | fuel, _, _, _, [], a1, _, tr => some (a1, tr, fuel)
  | 0, _, _, _, _ :: _, _, _, _ => none
  | fuel + 1, env, s1, s2, b :: vc', a1, a2, tr =>
      match evalTerm A fuel (a1 :: a2 :: (b :: vc') :: env) s1 with
      | none => none
      | some (a1', tr1, f1) =>
          match evalTerm A (min f1 fuel) (a1 :: a2 :: (b :: vc') :: env) s2 with
          | none => none
          | some (a2', tr2, f2) =>
              evalIter2 A (min f2 (min f1 fuel)) env s1 s2 vc' a1' a2' (tr ++ tr1 ++ tr2)
termination_by fuel => fuel
decreasing_by all_goals omega
end

/-- Remaining fuel never exceeds initial fuel for both `evalTerm` and `evalIter2`. -/
theorem evalTerm_and_iter_rem_le (A : Oracle) :
    ∀ fuel : Nat,
      (∀ env t v tr rem, evalTerm A fuel env t = some (v, tr, rem) → rem ≤ fuel) ∧
      (∀ env s1 s2 vc a1 a2 tr0 v tr rem,
        evalIter2 A fuel env s1 s2 vc a1 a2 tr0 = some (v, tr, rem) → rem ≤ fuel) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro env t v tr rem hev
      cases fuel with
      | zero => simp [evalTerm] at hev
      | succ fuel =>
        cases t <;> simp only [evalTerm] at hev
        all_goals
          try (simp only [Option.some.injEq, Prod.mk.injEq] at hev; omega)
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          cases h2 : evalTerm A _ env _ <;> rw [h2] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          cases h2 : evalTerm A _ env _ <;> rw [h2] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          cases h2 : evalTerm A _ _ _ <;> rw [h2] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          omega
        · cases h1 : evalTerm A fuel env _ <;> rw [h1] at hev <;> simp at hev
          cases h2 : evalTerm A _ env _ <;> rw [h2] at hev <;> simp at hev
          cases h3 : evalTerm A _ _ _ <;> rw [h3] at hev <;> simp at hev
          omega
        · cases hc : evalTerm A fuel env _ <;> rw [hc] at hev <;> simp at hev
          cases hi1 : evalTerm A _ env _ <;> rw [hi1] at hev <;> simp at hev
          cases hi2 : evalTerm A _ env _ <;> rw [hi2] at hev <;> simp at hev
          have h := (ih _ (by omega)).2 _ _ _ _ _ _ _ _ _ _ hev
          omega
    · intro env s1 s2 vc a1 a2 tr0 v tr rem hev
      cases vc with
      | nil => simp [evalIter2] at hev; omega
      | cons b vc' =>
        cases fuel with
        | zero => simp [evalIter2] at hev
        | succ fuel =>
          simp only [evalIter2] at hev
          cases h1 : evalTerm A fuel _ s1 <;> rw [h1] at hev <;> simp at hev
          cases h2 : evalTerm A _ _ s2 <;> rw [h2] at hev <;> simp at hev
          have h := (ih _ (by omega)).2 _ _ _ _ _ _ _ _ _ _ hev
          omega

/-- Remaining fuel of `evalTerm` never exceeds the initial fuel. -/
theorem evalTerm_rem_le {A : Oracle} {fuel : Nat} {env : List Word} {t : OracleTerm}
    {v : Word} {tr : List Word} {rem : Nat}
    (h : evalTerm A fuel env t = some (v, tr, rem)) : rem ≤ fuel :=
  (evalTerm_and_iter_rem_le A fuel).1 env t v tr rem h

/-- Remaining fuel of `evalIter2` never exceeds the initial fuel. -/
theorem evalIter2_rem_le {A : Oracle} {fuel : Nat} {env : List Word} {s1 s2 : OracleTerm}
    {vc a1 a2 : Word} {tr0 : List Word} {v : Word} {tr : List Word} {rem : Nat}
    (h : evalIter2 A fuel env s1 s2 vc a1 a2 tr0 = some (v, tr, rem)) : rem ≤ fuel :=
  (evalTerm_and_iter_rem_le A fuel).2 env s1 s2 vc a1 a2 tr0 v tr rem h

/-- Every query in the initial trace `tr0` persists in the final trace of `evalIter2`. -/
theorem evalIter2_trace_subset (A : Oracle) (env : List Word) (s1 s2 : OracleTerm) :
    ∀ fuel vc a1 a2 tr0 v tr rem,
      evalIter2 A fuel env s1 s2 vc a1 a2 tr0 = some (v, tr, rem) →
      ∀ q ∈ tr0, q ∈ tr := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    intro vc a1 a2 tr0 v tr rem hev q hq
    cases vc with
    | nil => simp [evalIter2] at hev; rcases hev with ⟨_, rfl, _⟩; exact hq
    | cons b vc' =>
      cases fuel with
      | zero => simp [evalIter2] at hev
      | succ fuel =>
        simp only [evalIter2] at hev
        cases h1 : evalTerm A fuel _ s1 with
        | none => rw [h1] at hev; simp at hev
        | some r1 =>
          rcases r1 with ⟨a1', tr1, f1⟩
          rw [h1] at hev; dsimp only at hev
          cases h2 : evalTerm A (min f1 fuel) _ s2 with
          | none => rw [h2] at hev; simp at hev
          | some r2 =>
            rcases r2 with ⟨a2', tr2, f2⟩
            rw [h2] at hev; dsimp only at hev
            exact ih (min f2 (min f1 fuel)) (by omega) vc' a1' a2' (tr0 ++ tr1 ++ tr2) v tr rem
              hev q (List.mem_append_left _ (List.mem_append_left _ hq))

/-- Combined output-length, query-count, and query-length bounds for `evalTerm` and `evalIter2`. -/
theorem evalTerm_and_iter_bounds (A : Oracle) :
    ∀ fuel : Nat,
      (∀ env t v tr rem, evalTerm A fuel env t = some (v, tr, rem) →
        v.length ≤ max (maxEnvLen env) (maxConstLen t) + (fuel - rem) ∧
        tr.length ≤ fuel - rem ∧
        ∀ q ∈ tr, q.length ≤ max (maxEnvLen env) (maxConstLen t) + (fuel - rem)) ∧
      (∀ env s1 s2 vc a1 a2 tr0 v tr rem,
        evalIter2 A fuel env s1 s2 vc a1 a2 tr0 = some (v, tr, rem) →
        let M := max (max (maxEnvLen env) (max (max a1.length a2.length) vc.length))
          (max (maxConstLen s1) (maxConstLen s2))
        v.length ≤ M + (fuel - rem) ∧
        tr.length ≤ tr0.length + (fuel - rem) ∧
        (∀ q ∈ tr, q ∈ tr0 ∨ q.length ≤ M + (fuel - rem))) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro env t v tr rem hev
      cases fuel with
      | zero => simp [evalTerm] at hev
      | succ fuel =>
        cases t with
        | var i =>
          simp only [evalTerm, Option.some.injEq, Prod.mk.injEq] at hev
          rcases hev with ⟨rfl, rfl, rfl⟩
          have h1 := getD_length_le_maxEnvLen env i
          exact ⟨by omega, by simp, fun _ h => by cases h⟩
        | constWord w =>
          simp [evalTerm] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
          have h1 : w.length ≤ maxConstLen (.constWord w) := le_max_right 1 _
          exact ⟨by omega, by simp, fun _ h => by cases h⟩
        | consBit b e =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨hv, htr, hq⟩ := (ih fuel (by omega)).1 env e v1 tr1 f1 h1
            simp only [List.length_cons, maxConstLen] at hv htr hq ⊢
            exact ⟨by omega, by omega, fun q hm => by have := hq q hm; omega⟩
        | tailWord e =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨hv, htr, hq⟩ := (ih fuel (by omega)).1 env e v1 tr1 f1 h1
            have htl : v1.tail.length ≤ v1.length := by cases v1 <;> simp
            simp only [maxConstLen] at hv htr hq ⊢
            exact ⟨by omega, by omega, fun q hm => by have := hq q hm; omega⟩
        | headWord e =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨_, htr, hq⟩ := (ih fuel (by omega)).1 env e v1 tr1 f1 h1
            have h1c := one_le_maxConstLen e
            simp only [maxConstLen] at htr hq ⊢
            cases v1 with
            | nil =>
              exact ⟨by simp, by omega, fun q hm => by have := hq q hm; omega⟩
            | cons b tl =>
              exact ⟨by simp; omega, by omega, fun q hm => by have := hq q hm; omega⟩
        | eqWord e1 e2 =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              obtain ⟨_, htr1, hq1⟩ := (ih fuel (by omega)).1 env e1 v1 tr1 f1 h1
              obtain ⟨_, htr2, hq2⟩ := (ih f1 (by omega)).1 env e2 v2 tr2 f2 h2
              have h1c := one_le_maxConstLen (.eqWord e1 e2)
              have hres : (if v1 == v2 then ([true] : Word) else []).length ≤ 1 := by
                split_ifs <;> simp
              simp only [maxConstLen] at hq1 hq2 ⊢
              refine ⟨by omega, by simp; omega, fun q hm => ?_⟩
              rcases List.mem_append.mp hm with hq | hq
              · have := hq1 q hq; omega
              · have := hq2 q hq; omega
        | ite c t1 t2 =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env c with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨vc, trc, fc⟩
            rw [h1] at hev; dsimp only at hev
            have hfc := evalTerm_rem_le h1
            rw [Nat.min_eq_left hfc] at hev
            cases h2 : evalTerm A fc env (if vc.isEmpty then t2 else t1) with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              obtain ⟨_, htrc, hqc⟩ := (ih fuel (by omega)).1 env c vc trc fc h1
              obtain ⟨hv2, htr2, hq2⟩ := (ih fc (by omega)).1 env _ v2 tr2 f2 h2
              have hmb : maxConstLen (if vc.isEmpty then t2 else t1) ≤
                  maxConstLen (.ite c t1 t2) := by simp only [maxConstLen]; split_ifs <;> omega
              have hmc : maxConstLen c ≤ maxConstLen (.ite c t1 t2) := le_max_left _ _
              refine ⟨by omega, by simp; omega, fun q hm => ?_⟩
              rcases List.mem_append.mp hm with hq | hq
              · have := hqc q hq; omega
              · have := hq2 q hq; omega
        | letIn e1 e2 =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (v1 :: env) e2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              obtain ⟨hv1, htr1, hq1⟩ := (ih fuel (by omega)).1 env e1 v1 tr1 f1 h1
              obtain ⟨hv2, htr2, hq2⟩ := (ih f1 (by omega)).1 (v1 :: env) e2 v2 tr2 f2 h2
              simp only [maxEnvLen, maxConstLen] at hv1 hv2 hq1 hq2 ⊢
              refine ⟨by omega, by simp; omega, fun q hm => ?_⟩
              rcases List.mem_append.mp hm with hq | hq
              · have := hq1 q hq; omega
              · have := hq2 q hq; omega
        | query e =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨q0, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            obtain ⟨hv1, htr1, hq1⟩ := (ih fuel (by omega)).1 env e q0 tr1 f1 h1
            have h1c := one_le_maxConstLen e
            have hans : (if A (wordToNat q0) then ([true] : Word) else []).length ≤ 1 := by
              split_ifs <;> simp
            simp only [maxConstLen] at hv1 htr1 hq1 ⊢
            refine ⟨by omega, by simp; omega, fun q hm => ?_⟩
            rcases List.mem_append.mp hm with hq | hq
            · have := hq1 q hq; omega
            · rcases List.mem_singleton.mp hq with rfl; omega
        | call2 e1 e2 sub =>
          simp only [evalTerm] at hev
          cases h1 : evalTerm A fuel env e1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; dsimp only at hev
              have hf2 := evalTerm_rem_le h2
              rw [Nat.min_eq_left hf2] at hev
              cases h3 : evalTerm A f2 [v1, v2] sub with
              | none => rw [h3] at hev; cases hev
              | some r3 =>
                rcases r3 with ⟨v3, tr3, f3⟩
                rw [h3] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have hf3 := evalTerm_rem_le h3
                obtain ⟨hv1, htr1, hq1⟩ := (ih fuel (by omega)).1 env e1 v1 tr1 f1 h1
                obtain ⟨hv2, htr2, hq2⟩ := (ih f1 (by omega)).1 env e2 v2 tr2 f2 h2
                obtain ⟨hv3, htr3, hq3⟩ := (ih f2 (by omega)).1 [v1, v2] sub v3 tr3 f3 h3
                set B := max (maxEnvLen env) (maxConstLen (.call2 e1 e2 sub))
                have hB_env : maxEnvLen env ≤ B := le_max_left _ _
                have hB_e1 : maxConstLen e1 ≤ B := le_trans (le_max_left _ _) (le_max_right _ _)
                have hB_e2 : maxConstLen e2 ≤ B :=
                  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
                have hB_sub : maxConstLen sub ≤ B :=
                  le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
                have hv1B : v1.length ≤ B + (fuel - f1) := le_trans hv1 (Nat.add_le_add_right (max_le hB_env hB_e1) _)
                have hv2B : v2.length ≤ B + (f1 - f2) := le_trans hv2 (Nat.add_le_add_right (max_le hB_env hB_e2) _)
                have hM3 : max (maxEnvLen [v1, v2]) (maxConstLen sub) ≤ B + (fuel - f2) := by
                  simp only [maxEnvLen]
                  exact max_le (max_le (by omega) (max_le (by omega) (by omega))) (by omega)
                refine ⟨le_trans hv3 (by omega), by simp; omega, fun q hm => ?_⟩
                rcases List.mem_append.mp hm with h12 | hq
                · rcases List.mem_append.mp h12 with hq | hq
                  · exact le_trans (hq1 q hq) (Nat.add_le_add (max_le hB_env hB_e1) (by omega))
                  · exact le_trans (hq2 q hq) (Nat.add_le_add (max_le hB_env hB_e2) (by omega))
                · exact le_trans (hq3 q hq) (by omega)
        | iter2 cnt i1 i2 s1 s2 =>
          simp only [evalTerm] at hev
          cases hc : evalTerm A fuel env cnt with
          | none => rw [hc] at hev; cases hev
          | some rc =>
            rcases rc with ⟨vc, trc, fc⟩
            rw [hc] at hev; dsimp only at hev
            have hfc := evalTerm_rem_le hc
            rw [Nat.min_eq_left hfc] at hev
            cases hi1 : evalTerm A fc env i1 with
            | none => rw [hi1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              rw [hi1] at hev; dsimp only at hev
              have hf1 := evalTerm_rem_le hi1
              rw [Nat.min_eq_left hf1] at hev
              cases hi2 : evalTerm A f1 env i2 with
              | none => rw [hi2] at hev; cases hev
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩
                rw [hi2] at hev; dsimp only at hev
                have hf2 := evalTerm_rem_le hi2
                rw [Nat.min_eq_left hf2] at hev
                have hfr := evalIter2_rem_le hev
                obtain ⟨hvc, htrc, hqc⟩ := (ih fuel (by omega)).1 env cnt vc trc fc hc
                obtain ⟨hv1, htr1, hq1⟩ := (ih fc (by omega)).1 env i1 v1 tr1 f1 hi1
                obtain ⟨hv2, htr2, hq2⟩ := (ih f1 (by omega)).1 env i2 v2 tr2 f2 hi2
                obtain ⟨hvr, htrr, hqr⟩ :=
                  (ih f2 (by omega)).2 env s1 s2 vc v1 v2 (trc ++ tr1 ++ tr2) v tr rem hev
                set B := max (maxEnvLen env) (maxConstLen (.iter2 cnt i1 i2 s1 s2))
                have hB_env : maxEnvLen env ≤ B := le_max_left _ _
                have hB_c : maxConstLen (.iter2 cnt i1 i2 s1 s2) ≤ B := le_max_right _ _
                have hB_cnt : maxConstLen cnt ≤ B := le_trans (le_max_left _ _) hB_c
                have hB_i1 : maxConstLen i1 ≤ B :=
                  le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB_c
                have hB_i2 : maxConstLen i2 ≤ B :=
                  le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB_c
                have hB_s12 : max (maxConstLen s1) (maxConstLen s2) ≤ B :=
                  le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB_c
                have hvcB : vc.length ≤ B + (fuel - fc) := le_trans hvc (Nat.add_le_add_right (max_le hB_env hB_cnt) _)
                have hv1B : v1.length ≤ B + (fc - f1) := le_trans hv1 (Nat.add_le_add_right (max_le hB_env hB_i1) _)
                have hv2B : v2.length ≤ B + (f1 - f2) := le_trans hv2 (Nat.add_le_add_right (max_le hB_env hB_i2) _)
                have hMl : max (max (maxEnvLen env) (max (max v1.length v2.length) vc.length))
                    (max (maxConstLen s1) (maxConstLen s2)) ≤ B + (fuel - f2) := by
                  refine max_le (max_le (le_trans hB_env (Nat.le_add_right _ _))
                    (max_le (max_le ?_ ?_) ?_)) (le_trans hB_s12 (Nat.le_add_right _ _))
                  · refine le_trans hv1B (Nat.add_le_add_left ?_ _)
                    clear hB_env hB_c hB_cnt hB_i1 hB_i2 hB_s12
                    clear hvc hv1 hv2 hvr hqc hq1 hq2 hqr hvcB hv1B hv2B; omega
                  · refine le_trans hv2B (Nat.add_le_add_left ?_ _)
                    clear hB_env hB_c hB_cnt hB_i1 hB_i2 hB_s12
                    clear hvc hv1 hv2 hvr hqc hq1 hq2 hqr hvcB hv1B hv2B; omega
                  · refine le_trans hvcB (Nat.add_le_add_left ?_ _)
                    clear hB_env hB_c hB_cnt hB_i1 hB_i2 hB_s12
                    clear hvc hv1 hv2 hvr hqc hq1 hq2 hqr hvcB hv1B hv2B; omega
                have hstep_add : B + (fuel - f2) + (f2 - rem) ≤ B + (fuel + 1 - rem) := by
                  clear hB_env hB_c hB_cnt hB_i1 hB_i2 hB_s12 hvc hv1 hv2 hvr hqc hq1 hq2 hqr
                  clear hvcB hv1B hv2B hMl; omega
                have htr_fin : tr.length ≤ fuel + 1 - rem := by
                  simp only [List.length_append] at htrr
                  clear hB_env hB_c hB_cnt hB_i1 hB_i2 hB_s12 hvc hv1 hv2 hvr hqc hq1 hq2 hqr
                  clear hvcB hv1B hv2B hMl hstep_add; omega
                refine ⟨le_trans hvr (le_trans (Nat.add_le_add_right hMl _) hstep_add), htr_fin, fun q hm => ?_⟩
                rcases hqr q hm with hpre | hloop
                · rcases List.mem_append.mp hpre with h12 | hq
                  · rcases List.mem_append.mp h12 with hq | hq
                    · refine le_trans (hqc q hq) (Nat.add_le_add (max_le hB_env hB_cnt) ?_)
                      clear hB_env hB_c hB_cnt hB_i1 hB_i2 hB_s12 hvc hv1 hv2 hvr hqc hq1 hq2 hqr
                      clear hvcB hv1B hv2B hMl hstep_add htr_fin; omega
                    · refine le_trans (hq1 q hq) (Nat.add_le_add (max_le hB_env hB_i1) ?_)
                      clear hB_env hB_c hB_cnt hB_i1 hB_i2 hB_s12 hvc hv1 hv2 hvr hqc hq1 hq2 hqr
                      clear hvcB hv1B hv2B hMl hstep_add htr_fin; omega
                  · refine le_trans (hq2 q hq) (Nat.add_le_add (max_le hB_env hB_i2) ?_)
                    clear hB_env hB_c hB_cnt hB_i1 hB_i2 hB_s12 hvc hv1 hv2 hvr hqc hq1 hq2 hqr
                    clear hvcB hv1B hv2B hMl hstep_add htr_fin; omega
                · exact le_trans hloop (le_trans (Nat.add_le_add_right hMl _) hstep_add)
    · intro env s1 s2 vc a1 a2 tr0 v tr rem hev
      cases vc with
      | nil =>
        simp [evalIter2] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
        have hle0 : a1.length ≤
            max (max (maxEnvLen env) (max (max a1.length a2.length) ([] : Word).length))
              (max (maxConstLen s1) (maxConstLen s2)) :=
          le_trans (le_max_left _ _)
            (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
        exact ⟨le_trans hle0 (Nat.le_add_right _ _), by omega, fun q hq => Or.inl hq⟩
      | cons b vc' =>
        cases fuel with
        | zero => simp [evalIter2] at hev
        | succ fuel =>
          simp only [evalIter2] at hev
          cases h1 : evalTerm A fuel (a1 :: a2 :: (b :: vc') :: env) s1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨a1', tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (a1 :: a2 :: (b :: vc') :: env) s2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨a2', tr2, f2⟩
              rw [h2] at hev; dsimp only at hev
              have hf2 := evalTerm_rem_le h2
              rw [Nat.min_eq_left hf2] at hev
              have hfr := evalIter2_rem_le hev
              obtain ⟨ha1', htr1, hq1⟩ :=
                (ih fuel (by omega)).1 (a1 :: a2 :: (b :: vc') :: env) s1 a1' tr1 f1 h1
              obtain ⟨ha2', htr2, hq2⟩ :=
                (ih f1 (by omega)).1 (a1 :: a2 :: (b :: vc') :: env) s2 a2' tr2 f2 h2
              obtain ⟨hvr, htrr, hqr⟩ :=
                (ih f2 (by omega)).2 env s1 s2 vc' a1' a2' (tr0 ++ tr1 ++ tr2) v tr rem hev
              set M := max (max (maxEnvLen env) (max (max a1.length a2.length) (b :: vc').length))
                (max (maxConstLen s1) (maxConstLen s2))
              have hM_env : maxEnvLen env ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
              have hM_a1 : a1.length ≤ M :=
                le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
              have hM_a2 : a2.length ≤ M :=
                le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
              have hM_vc : (b :: vc').length ≤ M :=
                le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))
              have hM_s1 : maxConstLen s1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
              have hM_s2 : maxConstLen s2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
              have hM_loop : maxEnvLen (a1 :: a2 :: (b :: vc') :: env) ≤ M := by
                simp only [maxEnvLen]
                exact max_le hM_a1 (max_le hM_a2 (max_le hM_vc hM_env))
              have ha1M : a1'.length ≤ M + (fuel - f1) :=
                le_trans ha1' (Nat.add_le_add_right (max_le hM_loop hM_s1) _)
              have ha2M : a2'.length ≤ M + (f1 - f2) :=
                le_trans ha2' (Nat.add_le_add_right (max_le hM_loop hM_s2) _)
              have hvc'M : vc'.length ≤ M := le_trans (by simp) hM_vc
              have hMnext : max (max (maxEnvLen env) (max (max a1'.length a2'.length) vc'.length))
                  (max (maxConstLen s1) (maxConstLen s2)) ≤ M + (fuel - f2) := by
                refine max_le (max_le (le_trans hM_env (Nat.le_add_right _ _))
                  (max_le (max_le ?_ ?_) (le_trans hvc'M (Nat.le_add_right _ _))))
                  (le_trans (max_le hM_s1 hM_s2) (Nat.le_add_right _ _))
                · refine le_trans ha1M (Nat.add_le_add_left ?_ _)
                  clear hM_env hM_a1 hM_a2 hM_vc hM_s1 hM_s2 hM_loop ha1' ha2' hvr hq1 hq2 hqr
                  clear ha1M ha2M hvc'M; omega
                · refine le_trans ha2M (Nat.add_le_add_left ?_ _)
                  clear hM_env hM_a1 hM_a2 hM_vc hM_s1 hM_s2 hM_loop ha1' ha2' hvr hq1 hq2 hqr
                  clear ha1M ha2M hvc'M; omega
              have hstep_add : M + (fuel - f2) + (f2 - rem) ≤ M + (fuel + 1 - rem) := by
                clear hM_env hM_a1 hM_a2 hM_vc hM_s1 hM_s2 hM_loop ha1' ha2' hvr hq1 hq2 hqr
                clear ha1M ha2M hvc'M hMnext; omega
              have htr_fin : tr.length ≤ tr0.length + (fuel + 1 - rem) := by
                simp only [List.length_append] at htrr
                clear hM_env hM_a1 hM_a2 hM_vc hM_s1 hM_s2 hM_loop ha1' ha2' hvr hq1 hq2 hqr
                clear ha1M ha2M hvc'M hMnext hstep_add; omega
              refine ⟨le_trans hvr (le_trans (Nat.add_le_add_right hMnext _) hstep_add), htr_fin, fun q hm => ?_⟩
              rcases hqr q hm with hpre | hrest
              · rcases List.mem_append.mp hpre with h12 | hq
                · rcases List.mem_append.mp h12 with hq | hq
                  · exact Or.inl hq
                  · refine Or.inr (le_trans (hq1 q hq) (Nat.add_le_add (max_le hM_loop hM_s1) ?_))
                    clear hM_env hM_a1 hM_a2 hM_vc hM_s1 hM_s2 hM_loop ha1' ha2' hvr hq1 hq2 hqr
                    clear ha1M ha2M hvc'M hMnext hstep_add htr_fin; omega
                · refine Or.inr (le_trans (hq2 q hq) (Nat.add_le_add (max_le hM_loop hM_s2) ?_))
                  clear hM_env hM_a1 hM_a2 hM_vc hM_s1 hM_s2 hM_loop ha1' ha2' hvr hq1 hq2 hqr
                  clear ha1M ha2M hvc'M hMnext hstep_add htr_fin; omega
              · exact Or.inr (le_trans hrest (le_trans (Nat.add_le_add_right hMnext _) hstep_add))

/-- Output-length, query-count, and query-length upper bounds for `evalTerm`. -/
theorem evalTerm_bounds {A : Oracle} {fuel : Nat} {env : List Word} {t : OracleTerm}
    {v : Word} {tr : List Word} {rem : Nat}
    (h : evalTerm A fuel env t = some (v, tr, rem)) :
    v.length ≤ max (maxEnvLen env) (maxConstLen t) + (fuel - rem) ∧
    tr.length ≤ fuel - rem ∧
    ∀ q ∈ tr, q.length ≤ max (maxEnvLen env) (maxConstLen t) + (fuel - rem) :=
  (evalTerm_and_iter_bounds A fuel).1 env t v tr rem h

/-- Fuel monotonicity for `evalTerm` and `evalIter2`. -/
theorem evalTerm_and_iter_mono_fuel (A : Oracle) (extra : Nat) :
    ∀ fuel : Nat,
      (∀ env t v tr rem, evalTerm A fuel env t = some (v, tr, rem) →
        evalTerm A (fuel + extra) env t = some (v, tr, rem + extra)) ∧
      (∀ env s1 s2 vc a1 a2 tr0 v tr rem,
        evalIter2 A fuel env s1 s2 vc a1 a2 tr0 = some (v, tr, rem) →
        evalIter2 A (fuel + extra) env s1 s2 vc a1 a2 tr0 = some (v, tr, rem + extra)) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro env t v tr rem hev
      cases fuel with
      | zero => simp [evalTerm] at hev
      | succ fuel =>
        rw [Nat.succ_add]
        cases t with
        | var i => simp [evalTerm] at hev ⊢; rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        | constWord w => simp [evalTerm] at hev ⊢; rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
        | consBit b e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            rw [(ih fuel (by omega)).1 env e v1 tr1 f1 h1]
            simp [Nat.min_eq_left hf1, Nat.min_eq_left (Nat.add_le_add_right hf1 extra)]
        | tailWord e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            rw [(ih fuel (by omega)).1 env e v1 tr1 f1 h1]
            simp [Nat.min_eq_left hf1, Nat.min_eq_left (Nat.add_le_add_right hf1 extra)]
        | headWord e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            rw [(ih fuel (by omega)).1 env e v1 tr1 f1 h1]
            simp [Nat.min_eq_left hf1, Nat.min_eq_left (Nat.add_le_add_right hf1 extra)]
        | eqWord e1 e2 =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              rw [(ih fuel (by omega)).1 env e1 v1 tr1 f1 h1]; dsimp only
              rw [Nat.min_eq_left (Nat.add_le_add_right hf1 extra)]
              rw [(ih f1 (by omega)).1 env e2 v2 tr2 f2 h2]
              simp [Nat.min_eq_left hf2, Nat.min_eq_left (Nat.add_le_add_right hf2 extra)]
        | ite c t1 t2 =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env c with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨vc, trc, fc⟩
            rw [h1] at hev; dsimp only at hev
            have hfc := evalTerm_rem_le h1
            rw [Nat.min_eq_left hfc] at hev
            cases h2 : evalTerm A fc env (if vc.isEmpty then t2 else t1) with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              rw [(ih fuel (by omega)).1 env c vc trc fc h1]; dsimp only
              rw [Nat.min_eq_left (Nat.add_le_add_right hfc extra)]
              rw [(ih fc (by omega)).1 env _ v2 tr2 f2 h2]
              simp [Nat.min_eq_left hf2, Nat.min_eq_left (Nat.add_le_add_right hf2 extra)]
        | letIn e1 e2 =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (v1 :: env) e2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              have hf2 := evalTerm_rem_le h2
              rw [(ih fuel (by omega)).1 env e1 v1 tr1 f1 h1]; dsimp only
              rw [Nat.min_eq_left (Nat.add_le_add_right hf1 extra)]
              rw [(ih f1 (by omega)).1 (v1 :: env) e2 v2 tr2 f2 h2]
              simp [Nat.min_eq_left hf2, Nat.min_eq_left (Nat.add_le_add_right hf2 extra)]
        | query e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨q0, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            have hf1 := evalTerm_rem_le h1
            rw [(ih fuel (by omega)).1 env e q0 tr1 f1 h1]
            simp [Nat.min_eq_left hf1, Nat.min_eq_left (Nat.add_le_add_right hf1 extra)]
        | call2 e1 e2 sub =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; dsimp only at hev
              have hf2 := evalTerm_rem_le h2
              rw [Nat.min_eq_left hf2] at hev
              cases h3 : evalTerm A f2 [v1, v2] sub with
              | none => rw [h3] at hev; cases hev
              | some r3 =>
                rcases r3 with ⟨v3, tr3, f3⟩
                rw [h3] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have hf3 := evalTerm_rem_le h3
                rw [(ih fuel (by omega)).1 env e1 v1 tr1 f1 h1]; dsimp only
                rw [Nat.min_eq_left (Nat.add_le_add_right hf1 extra)]
                rw [(ih f1 (by omega)).1 env e2 v2 tr2 f2 h2]; dsimp only
                rw [Nat.min_eq_left (Nat.add_le_add_right hf2 extra)]
                rw [(ih f2 (by omega)).1 [v1, v2] sub v3 tr3 f3 h3]
                simp [Nat.min_eq_left hf3, Nat.min_eq_left (Nat.add_le_add_right hf3 extra)]
        | iter2 cnt i1 i2 s1 s2 =>
          simp only [evalTerm] at hev ⊢
          cases hc : evalTerm A fuel env cnt with
          | none => rw [hc] at hev; cases hev
          | some rc =>
            rcases rc with ⟨vc, trc, fc⟩
            rw [hc] at hev; dsimp only at hev
            have hfc := evalTerm_rem_le hc
            rw [Nat.min_eq_left hfc] at hev
            cases hi1 : evalTerm A fc env i1 with
            | none => rw [hi1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              rw [hi1] at hev; dsimp only at hev
              have hf1 := evalTerm_rem_le hi1
              rw [Nat.min_eq_left hf1] at hev
              cases hi2 : evalTerm A f1 env i2 with
              | none => rw [hi2] at hev; cases hev
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩
                rw [hi2] at hev; dsimp only at hev
                have hf2 := evalTerm_rem_le hi2
                rw [Nat.min_eq_left hf2] at hev
                rw [(ih fuel (by omega)).1 env cnt vc trc fc hc]; dsimp only
                rw [Nat.min_eq_left (Nat.add_le_add_right hfc extra)]
                rw [(ih fc (by omega)).1 env i1 v1 tr1 f1 hi1]; dsimp only
                rw [Nat.min_eq_left (Nat.add_le_add_right hf1 extra)]
                rw [(ih f1 (by omega)).1 env i2 v2 tr2 f2 hi2]; dsimp only
                rw [Nat.min_eq_left (Nat.add_le_add_right hf2 extra)]
                exact (ih f2 (by omega)).2 env s1 s2 vc v1 v2 (trc ++ tr1 ++ tr2) v tr rem hev
    · intro env s1 s2 vc a1 a2 tr0 v tr rem hev
      cases vc with
      | nil => simp [evalIter2] at hev ⊢; rcases hev with ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩
      | cons b vc' =>
        cases fuel with
        | zero => simp [evalIter2] at hev
        | succ fuel =>
          rw [Nat.succ_add]
          simp only [evalIter2] at hev ⊢
          cases h1 : evalTerm A fuel (a1 :: a2 :: (b :: vc') :: env) s1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨a1', tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (a1 :: a2 :: (b :: vc') :: env) s2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨a2', tr2, f2⟩
              rw [h2] at hev; dsimp only at hev
              have hf2 := evalTerm_rem_le h2
              rw [Nat.min_eq_left hf2] at hev
              rw [(ih fuel (by omega)).1 (a1 :: a2 :: (b :: vc') :: env) s1 a1' tr1 f1 h1]
              dsimp only
              rw [Nat.min_eq_left (Nat.add_le_add_right hf1 extra)]
              rw [(ih f1 (by omega)).1 (a1 :: a2 :: (b :: vc') :: env) s2 a2' tr2 f2 h2]
              dsimp only
              rw [Nat.min_eq_left (Nat.add_le_add_right hf2 extra)]
              exact (ih f2 (by omega)).2 env s1 s2 vc' a1' a2' (tr0 ++ tr1 ++ tr2) v tr rem hev

/-- Public fuel monotonicity for `evalTerm`. -/
theorem evalTerm_mono_fuel {A : Oracle} {fuel : Nat} {env : List Word} {t : OracleTerm}
    {v : Word} {tr : List Word} {rem : Nat}
    (h : evalTerm A fuel env t = some (v, tr, rem)) (extra : Nat) :
    evalTerm A (fuel + extra) env t = some (v, tr, rem + extra) :=
  (evalTerm_and_iter_mono_fuel A extra fuel).1 env t v tr rem h

/-- Public fuel monotonicity phrased with `fuel ≤ fuel'`. -/
theorem evalTerm_mono_fuel_le {A : Oracle} {fuel fuel' : Nat} {env : List Word} {t : OracleTerm}
    {v : Word} {tr : List Word} {rem : Nat}
    (h : evalTerm A fuel env t = some (v, tr, rem)) (hle : fuel ≤ fuel') :
    evalTerm A fuel' env t = some (v, tr, rem + (fuel' - fuel)) := by
  have heq : fuel + (fuel' - fuel) = fuel' := Nat.add_sub_of_le hle
  simpa [heq] using evalTerm_mono_fuel h (fuel' - fuel)

/-- Oracle trace-agreement invariance for `evalTerm` and `evalIter2`. -/
theorem evalTerm_and_iter_oracle_agree (A B : Oracle) :
    ∀ fuel : Nat,
      (∀ env t v tr rem, evalTerm A fuel env t = some (v, tr, rem) →
        (∀ q ∈ tr, A (wordToNat q) = B (wordToNat q)) →
        evalTerm B fuel env t = some (v, tr, rem)) ∧
      (∀ env s1 s2 vc a1 a2 tr0 v tr rem,
        evalIter2 A fuel env s1 s2 vc a1 a2 tr0 = some (v, tr, rem) →
        (∀ q ∈ tr, A (wordToNat q) = B (wordToNat q)) →
        evalIter2 B fuel env s1 s2 vc a1 a2 tr0 = some (v, tr, rem)) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro env t v tr rem hev hag
      cases fuel with
      | zero => simp [evalTerm] at hev
      | succ fuel =>
        cases t with
        | var i => simpa [evalTerm] using hev
        | constWord w => simpa [evalTerm] using hev
        | consBit b e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            rw [(ih fuel (by omega)).1 env e v1 tr1 f1 h1 hag]
        | tailWord e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            rw [(ih fuel (by omega)).1 env e v1 tr1 f1 h1 hag]
        | headWord e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            rw [(ih fuel (by omega)).1 env e v1 tr1 f1 h1 hag]
        | eqWord e1 e2 =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              rw [(ih fuel (by omega)).1 env e1 v1 tr1 f1 h1
                (fun q hq => hag q (List.mem_append_left _ hq))]
              dsimp only
              rw [Nat.min_eq_left hf1]
              rw [(ih f1 (by omega)).1 env e2 v2 tr2 f2 h2
                (fun q hq => hag q (List.mem_append_right _ hq))]
        | ite c t1 t2 =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env c with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨vc, trc, fc⟩
            rw [h1] at hev; dsimp only at hev
            have hfc := evalTerm_rem_le h1
            rw [Nat.min_eq_left hfc] at hev
            cases h2 : evalTerm A fc env (if vc.isEmpty then t2 else t1) with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              rw [(ih fuel (by omega)).1 env c vc trc fc h1
                (fun q hq => hag q (List.mem_append_left _ hq))]
              dsimp only
              rw [Nat.min_eq_left hfc]
              rw [(ih fc (by omega)).1 env _ v2 tr2 f2 h2
                (fun q hq => hag q (List.mem_append_right _ hq))]
        | letIn e1 e2 =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (v1 :: env) e2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl, rfl⟩
              rw [(ih fuel (by omega)).1 env e1 v1 tr1 f1 h1
                (fun q hq => hag q (List.mem_append_left _ hq))]
              dsimp only
              rw [Nat.min_eq_left hf1]
              rw [(ih f1 (by omega)).1 (v1 :: env) e2 v2 tr2 f2 h2
                (fun q hq => hag q (List.mem_append_right _ hq))]
        | query e =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨q0, tr1, f1⟩
            rw [h1] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
            rcases hev with ⟨rfl, rfl, rfl⟩
            rw [(ih fuel (by omega)).1 env e q0 tr1 f1 h1
              (fun q hq => hag q (List.mem_append_left _ hq))]
            dsimp only
            rw [hag q0 (List.mem_append_right _ (List.mem_singleton_self q0))]
        | call2 e1 e2 sub =>
          simp only [evalTerm] at hev ⊢
          cases h1 : evalTerm A fuel env e1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 env e2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨v2, tr2, f2⟩
              rw [h2] at hev; dsimp only at hev
              have hf2 := evalTerm_rem_le h2
              rw [Nat.min_eq_left hf2] at hev
              cases h3 : evalTerm A f2 [v1, v2] sub with
              | none => rw [h3] at hev; cases hev
              | some r3 =>
                rcases r3 with ⟨v3, tr3, f3⟩
                rw [h3] at hev; simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                rw [(ih fuel (by omega)).1 env e1 v1 tr1 f1 h1
                  (fun q hq => hag q (List.mem_append_left _ (List.mem_append_left _ hq)))]
                dsimp only
                rw [Nat.min_eq_left hf1]
                rw [(ih f1 (by omega)).1 env e2 v2 tr2 f2 h2
                  (fun q hq => hag q (List.mem_append_left _ (List.mem_append_right _ hq)))]
                dsimp only
                rw [Nat.min_eq_left hf2]
                rw [(ih f2 (by omega)).1 [v1, v2] sub v3 tr3 f3 h3
                  (fun q hq => hag q (List.mem_append_right _ hq))]
        | iter2 cnt i1 i2 s1 s2 =>
          simp only [evalTerm] at hev ⊢
          cases hc : evalTerm A fuel env cnt with
          | none => rw [hc] at hev; cases hev
          | some rc =>
            rcases rc with ⟨vc, trc, fc⟩
            rw [hc] at hev; dsimp only at hev
            have hfc := evalTerm_rem_le hc
            rw [Nat.min_eq_left hfc] at hev
            cases hi1 : evalTerm A fc env i1 with
            | none => rw [hi1] at hev; cases hev
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              rw [hi1] at hev; dsimp only at hev
              have hf1 := evalTerm_rem_le hi1
              rw [Nat.min_eq_left hf1] at hev
              cases hi2 : evalTerm A f1 env i2 with
              | none => rw [hi2] at hev; cases hev
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩
                rw [hi2] at hev; dsimp only at hev
                have hf2 := evalTerm_rem_le hi2
                rw [Nat.min_eq_left hf2] at hev
                have hsub := evalIter2_trace_subset A env s1 s2 f2 vc v1 v2
                  (trc ++ tr1 ++ tr2) v tr rem hev
                rw [(ih fuel (by omega)).1 env cnt vc trc fc hc
                  (fun q hq => hag q (hsub q (List.mem_append_left _ (List.mem_append_left _ hq))))]
                dsimp only
                rw [Nat.min_eq_left hfc]
                rw [(ih fc (by omega)).1 env i1 v1 tr1 f1 hi1
                  (fun q hq => hag q (hsub q (List.mem_append_left _ (List.mem_append_right _ hq))))]
                dsimp only
                rw [Nat.min_eq_left hf1]
                rw [(ih f1 (by omega)).1 env i2 v2 tr2 f2 hi2
                  (fun q hq => hag q (hsub q (List.mem_append_right _ hq)))]
                dsimp only
                rw [Nat.min_eq_left hf2]
                exact (ih f2 (by omega)).2 env s1 s2 vc v1 v2 (trc ++ tr1 ++ tr2) v tr rem hev hag
    · intro env s1 s2 vc a1 a2 tr0 v tr rem hev hag
      cases vc with
      | nil => simpa [evalIter2] using hev
      | cons b vc' =>
        cases fuel with
        | zero => simp [evalIter2] at hev
        | succ fuel =>
          simp only [evalIter2] at hev ⊢
          cases h1 : evalTerm A fuel (a1 :: a2 :: (b :: vc') :: env) s1 with
          | none => rw [h1] at hev; cases hev
          | some r1 =>
            rcases r1 with ⟨a1', tr1, f1⟩
            rw [h1] at hev; dsimp only at hev
            have hf1 := evalTerm_rem_le h1
            rw [Nat.min_eq_left hf1] at hev
            cases h2 : evalTerm A f1 (a1 :: a2 :: (b :: vc') :: env) s2 with
            | none => rw [h2] at hev; cases hev
            | some r2 =>
              rcases r2 with ⟨a2', tr2, f2⟩
              rw [h2] at hev; dsimp only at hev
              have hf2 := evalTerm_rem_le h2
              rw [Nat.min_eq_left hf2] at hev
              have hsub := evalIter2_trace_subset A env s1 s2 f2 vc' a1' a2'
                (tr0 ++ tr1 ++ tr2) v tr rem hev
              rw [(ih fuel (by omega)).1 (a1 :: a2 :: (b :: vc') :: env) s1 a1' tr1 f1 h1
                (fun q hq => hag q (hsub q (List.mem_append_left _ (List.mem_append_right _ hq))))]
              dsimp only
              rw [Nat.min_eq_left hf1]
              rw [(ih f1 (by omega)).1 (a1 :: a2 :: (b :: vc') :: env) s2 a2' tr2 f2 h2
                (fun q hq => hag q (hsub q (List.mem_append_right _ hq)))]
              dsimp only
              rw [Nat.min_eq_left hf2]
              exact (ih f2 (by omega)).2 env s1 s2 vc' a1' a2' (tr0 ++ tr1 ++ tr2) v tr rem hev hag

/-- Public oracle trace-agreement invariance for `evalTerm`. -/
theorem evalTerm_oracle_agree {A B : Oracle} {fuel : Nat} {env : List Word} {t : OracleTerm}
    {v : Word} {tr : List Word} {rem : Nat}
    (h : evalTerm A fuel env t = some (v, tr, rem))
    (hag : ∀ q ∈ tr, A (wordToNat q) = B (wordToNat q)) :
    evalTerm B fuel env t = some (v, tr, rem) :=
  (evalTerm_and_iter_oracle_agree A B fuel).1 env t v tr rem h hag

/-- If two oracles agree on all indices `< 2^(L + 1)` covering `max (maxEnvLen env) (maxConstLen t) + fuel`,
then `evalTerm` produces the exact same result on both oracles. -/
theorem evalTerm_eq_of_prefix_agree {A B : Oracle} {fuel : Nat} {env : List Word} {t : OracleTerm}
    {L : Nat} (hL : max (maxEnvLen env) (maxConstLen t) + fuel ≤ L)
    (hag : ∀ i < 2 ^ (L + 1), A i = B i) :
    evalTerm A fuel env t = evalTerm B fuel env t := by
  cases hA : evalTerm A fuel env t with
  | some res =>
    rcases res with ⟨v, tr, rem⟩
    obtain ⟨_, _, hq⟩ := evalTerm_bounds hA
    symm
    exact evalTerm_oracle_agree hA (fun q hqm =>
      hag (wordToNat q) (wordToNat_lt_pow_of_le (le_trans (hq q hqm) (by omega))))
  | none =>
    cases hB : evalTerm B fuel env t with
    | none => rfl
    | some res =>
      rcases res with ⟨v, tr, rem⟩
      obtain ⟨_, _, hq⟩ := evalTerm_bounds hB
      have hA' : evalTerm A fuel env t = some (v, tr, rem) :=
        evalTerm_oracle_agree hB (fun q hqm =>
          (hag (wordToNat q) (wordToNat_lt_pow_of_le (le_trans (hq q hqm) (by omega)))).symm)
      rw [hA] at hA'
      cases hA'

/-! ## Section 3b: Clocked Relativized Complexity Classes and Gödel Enumerations -/

/-- Canonical monotone polynomial bound `c * (n + 1)^d + c`. -/
def polyBound (c d n : Nat) : Nat := c * (n + 1) ^ d + c

/-- `polyBound` is monotone in `n`. -/
theorem polyBound_mono (c d : Nat) {m n : Nat} (h : m ≤ n) :
    polyBound c d m ≤ polyBound c d n := by
  unfold polyBound
  have hp : (m + 1) ^ d ≤ (n + 1) ^ d := Nat.pow_le_pow_left (Nat.add_le_add_right h 1) d
  exact Nat.add_le_add_right (Nat.mul_le_mul_left c hp) c

/-- Exponential dominates any polynomial bound `2 * polyBound c d n ≤ 2^n` for large `n`. -/
theorem exists_two_mul_polyBound_le_two_pow (c d : Nat) :
    ∃ n₀ : Nat, 1 ≤ n₀ ∧ ∀ n ≥ n₀, 2 * polyBound c d n ≤ 2 ^ n := by
  -- Use `k^d` vs `2^k`: for `m ≥ 4`, `(m + 1)^2 ≤ 2^m`; inductively prove `a * (n+1)^d ≤ 2^n`?
  -- Even simpler: prove `∀ d, ∃ B, ∀ n, (n + 1)^d * B ≤ ...` -> prove by induction on `d`
  -- that `∀ C : Nat, ∃ N ≥ 1, ∀ n ≥ N, C * (n + 1)^d ≤ 2^n`.
  have hmain : ∀ k C : Nat, ∃ N : Nat, 1 ≤ N ∧ ∀ n ≥ N, C * (n + 1) ^ k ≤ 2 ^ n := by
    intro k
    induction k with
    | zero =>
      intro C
      refine ⟨max 1 C, le_max_left _ _, fun n hn => ?_⟩
      simp only [pow_zero, mul_one]
      have h1 : C ≤ n := le_trans (le_max_right 1 C) hn
      exact le_trans h1 (le_of_lt Nat.lt_two_pow_self)
    | succ k ih =>
      intro C
      -- For `n ≥ 4`, `2 * (n + 1) ≤ 2^n`? Better: split `2^n = 2^(n/2) * 2^(n - n/2)`:
      -- Actually by induction on `n ≥ N`: `((n+1)+1)^(k+1) / (n+1)^(k+1) ≤ 2` once `n ≥ 2*(k+1)`.
      -- Check: `(n + 2) ^ (k + 1) ≤ 2 * (n + 1) ^ (k + 1)` when `n ≥ 2 * k + 2`!
      -- Wait: `(n + 2) ≤ (n + 1) + 1`, so `((n+2)/(n+1))^(k+1) = (1 + 1/(n+1))^(k+1) ≤ 2`
      -- whenever `n + 1 ≥ 2 * (k + 1)`? Check: `(1 + 1/m)^m < 3`, for `m = 2*(k+1)`:
      -- `(1 + 1/(2*(k+1)))^(k+1) ≤ 1 / (1 - (k+1)/(2*(k+1))) = 2`!!
      -- WAIT: Check `(1 - x)^r ≥ 1 - r*x` (Bernoulli) gives `(1 + 1/(2r))^r ≤ (1/(1 - 1/(2r)))^r`
      -- `≤ 1 / (1 - r/(2r)) = 2`! Let's prove `(2*r + 1)^r ≤ 2 * (2*r)^r` cleanly via Bernoulli!
      -- Even simpler: prove `∀ d, ∀ n, (n + 1)^d ≤ 2^n` fails for small `n`, so use
      -- `step_ratio`: for `n ≥ 2 * (k + 1)`, `(n + 2)^(k + 1) ≤ 2 * (n + 1)^(k + 1)`?
      -- Wait: check `r = 1, n = 2`: `4^1 = 4 ≤ 2 * 3^1 = 6`.
      -- Check `r = 2, n = 4`: `6^2 = 36 > 2 * 5^2 = 50` -> `36 ≤ 50`!
      -- Check `r = 3, n = 6`: `8^3 = 512 ≤ 2 * 7^3 = 686`!
      -- Check `m ≥ 2*r`: `(m + 1)^r ≤ 2 * m^r`!
      -- Proof of `(m + 1)^r ≤ 2 * m^r` for `m ≥ 2 * r` (in `ℚ`):
      -- `(m / (m + 1))^r = (1 - 1 / (m + 1))^r ≥ 1 - r / (m + 1) ≥ 1 - r / (2*r) = 1 / 2`!
      -- THAT'S 5 LINES USING BERNOULLI `(1 - x)^r ≥ 1 - r * x`!!
      have hbern_sub : ∀ (r : Nat) (x : ℚ), 0 ≤ x → x ≤ 1 → 1 - (r : ℚ) * x ≤ (1 - x) ^ r := by
        intro r x hx0 hx1
        induction r with
        | zero => simp
        | succ r ihr =>
          have h1x : 0 ≤ 1 - x := by linarith
          have hrx : 0 ≤ (r : ℚ) * x * x := by positivity
          calc
            1 - ((r + 1 : Nat) : ℚ) * x = (1 - (r : ℚ) * x) - x := by push_cast; ring
            _ ≤ (1 - (r : ℚ) * x) * (1 - x) := by nlinarith
            _ ≤ (1 - x) ^ r * (1 - x) := mul_le_mul_of_nonneg_right ihr h1x
            _ = (1 - x) ^ (r + 1) := by rw [pow_succ]
      have hratio : ∀ m : Nat, 2 * (k + 1) ≤ m → (m + 1) ^ (k + 1) ≤ 2 * m ^ (k + 1) := by
        intro m hm
        have hmpos : (0 : ℚ) < (m : ℚ) + 1 := by positivity
        have hx0 : (0 : ℚ) ≤ 1 / ((m : ℚ) + 1) := by positivity
        have hx1 : (1 : ℚ) / ((m : ℚ) + 1) ≤ 1 := by
          rw [div_le_one hmpos]; linarith
        have hb := hbern_sub (k + 1) (1 / ((m : ℚ) + 1)) hx0 hx1
        have hsub : (1 : ℚ) - 1 / ((m : ℚ) + 1) = (m : ℚ) / ((m : ℚ) + 1) := by
          field_simp; ring
        rw [hsub] at hb
        have hhalf : (1 / 2 : ℚ) ≤ 1 - ((k + 1 : Nat) : ℚ) * (1 / ((m : ℚ) + 1)) := by
          have hm' : (2 : ℚ) * ((k + 1 : Nat) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hm
          have hdiv : ((k + 1 : Nat) : ℚ) / ((m : ℚ) + 1) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hmpos (by norm_num : (0 : ℚ) < 2)]
            linarith
          have hmul : ((k + 1 : Nat) : ℚ) * (1 / ((m : ℚ) + 1)) =
              ((k + 1 : Nat) : ℚ) / ((m : ℚ) + 1) := by ring
          linarith
        have hq : (1 / 2 : ℚ) ≤ ((m : ℚ) / ((m : ℚ) + 1)) ^ (k + 1) := le_trans hhalf hb
        rw [div_pow] at hq
        have hpow_pos : (0 : ℚ) < ((m : ℚ) + 1) ^ (k + 1) := by positivity
        have hq2 : ((m : ℚ) + 1) ^ (k + 1) ≤ 2 * (m : ℚ) ^ (k + 1) := by
          have := (le_div_iff₀ hpow_pos).mp hq
          linarith
        exact_mod_cast hq2
      -- Now use `ih` on `C' = ...`? Even easier: once `n₀` satisfies `C * (n₀+1)^(k+1) ≤ 2^n₀`
      -- AND `n₀ ≥ 2*(k+1)`, induction on `n ≥ n₀` immediately closes via `hratio`!!
      -- How to find a single `n₀` with `C * (n₀+1)^(k+1) ≤ 2^n₀`?
      -- Use `ih` on `C₁ = 2 * C`? Wait: `2^n` grows as `2^n`, `(n+1)^(k+1) = (n+1) * (n+1)^k`,
      -- and at `2 * m`: `(2*m + 1)^(k+1) ≤ 2^(k+1) * (m + 1)^(k+1)` while `2^(2*m) = 2^m * 2^m`!
      -- Apply `ih` with `C₁ := 2^(k + 1) * C` to get `N₁`: for `m ≥ N₁`, `2^(k+1)*C*(m+1)^k ≤ 2^m`,
      -- and for `m ≥ 1`, `m + 1 ≤ 2^m`! Multiply them:
      -- `C * (2*m + 1)^(k+1) ≤ C * (2*(m+1))^(k+1) = (2^(k+1)*C*(m+1)^k) * (m+1) ≤ 2^m * 2^m = 2^(2*m)`!!
      obtain ⟨N₁, hN₁_pos, hN₁⟩ := ih (2 ^ (k + 1) * C)
      let m := max N₁ (k + 1)
      let N := 2 * m
      have hN_pos : 1 ≤ N := by omega
      have hbase : C * (N + 1) ^ (k + 1) ≤ 2 ^ N := by
        have hm1 : 2 ^ (k + 1) * C * (m + 1) ^ k ≤ 2 ^ m := hN₁ m (le_max_left _ _)
        have hm2 : m + 1 ≤ 2 ^ m := by
          have := Nat.lt_two_pow_self (n := m); omega
        have hle1 : N + 1 ≤ 2 * (m + 1) := by omega
        calc
          C * (N + 1) ^ (k + 1)
              ≤ C * (2 * (m + 1)) ^ (k + 1) :=
                Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle1 (k + 1))
          _ = (2 ^ (k + 1) * C * (m + 1) ^ k) * (m + 1) := by
                rw [mul_pow, pow_succ]; ring
          _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul hm1 hm2
          _ = 2 ^ N := by rw [← pow_add]; congr 1; omega
      refine ⟨N, hN_pos, fun n hn => ?_⟩
      induction n, hn using Nat.le_induction with
      | base => exact hbase
      | succ n hn ih_n =>
        have hge : 2 * (k + 1) ≤ n + 1 := by omega
        calc
          C * (n + 1 + 1) ^ (k + 1)
              ≤ C * (2 * (n + 1) ^ (k + 1)) := Nat.mul_le_mul_left C (hratio (n + 1) hge)
          _ = 2 * (C * (n + 1) ^ (k + 1)) := by ring
          _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left 2 ih_n
          _ = 2 ^ (n + 1) := by rw [pow_succ]; ring
  obtain ⟨N, hN1, hN⟩ := hmain d (4 * c)
  refine ⟨N, hN1, fun n hn => ?_⟩
  have h1 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos n)
  have h2 : 2 * polyBound c d n ≤ 4 * c * (n + 1) ^ d := by
    unfold polyBound
    have hc : c ≤ c * (n + 1) ^ d := Nat.le_mul_of_pos_right c h1
    calc
      2 * (c * (n + 1) ^ d + c) = 2 * (c * (n + 1) ^ d) + 2 * c := by ring
      _ ≤ 2 * (c * (n + 1) ^ d) + 2 * (c * (n + 1) ^ d) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left 2 hc) _
      _ = 4 * c * (n + 1) ^ d := by ring
  exact le_trans h2 (hN n hn)

/-- A concrete clocked polynomial-time deterministic oracle machine. -/
structure DetOracleProg where
  -- Syntactic oracle program evaluated in environment `[x]`.
  term : OracleTerm
  -- Polynomial clock coefficient `c`.
  c : Nat
  -- Polynomial clock degree `d`.
  d : Nat
  deriving DecidableEq, Repr

/-- Step budget of a deterministic oracle machine on inputs of length `n`. -/
def DetOracleProg.fuel (M : DetOracleProg) (n : Nat) : Nat := polyBound M.c M.d n

/-- Boolean decision output of `M` on oracle `A` and input `x`. -/
def DetOracleProg.eval (M : DetOracleProg) (A : Oracle) (x : Word) : Bool :=
  match evalTerm A (M.fuel x.length) [x] M.term with
  | some (v, _, _) => !v.isEmpty
  | none => false

/-- Recorded query trace of `M` on oracle `A` and input `x`. -/
def DetOracleProg.trace (M : DetOracleProg) (A : Oracle) (x : Word) : List Word :=
  match evalTerm A (M.fuel x.length) [x] M.term with
  | some (_, tr, _) => tr
  | none => []

/-- Predicate asserting that deterministic machine `M` halts within its polynomial clock on every
input and decides language `L` relative to `A`. -/
def DetOracleProg.decides (M : DetOracleProg) (A : Oracle) (L : Word → Prop) : Prop :=
  (∀ x : Word, (evalTerm A (M.fuel x.length) [x] M.term).isSome) ∧
  ∀ x : Word, M.eval A x = true ↔ L x

/-- Concrete relativized polynomial time `P^A`. -/
def InP (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ M : DetOracleProg, M.decides A L

/-- A concrete clocked polynomial-time nondeterministic oracle machine. -/
structure NPOracleProg where
  -- Syntactic verifier evaluated in environment `[x, w]`.
  verifier : OracleTerm
  -- Witness-length polynomial coefficient.
  wC : Nat
  -- Witness-length polynomial degree.
  wD : Nat
  -- Verifier fuel polynomial coefficient.
  tC : Nat
  -- Verifier fuel polynomial degree.
  tD : Nat
  deriving DecidableEq, Repr

/-- Witness length bound of an `NP` oracle machine on inputs of length `n`. -/
def NPOracleProg.witLen (N : NPOracleProg) (n : Nat) : Nat := polyBound N.wC N.wD n

/-- Verifier step budget of an `NP` oracle machine on inputs of length `n`. -/
def NPOracleProg.fuel (N : NPOracleProg) (n : Nat) : Nat := polyBound N.tC N.tD n

/-- Deterministic verifier execution on input `x` and candidate witness `w`. -/
def NPOracleProg.verify (N : NPOracleProg) (A : Oracle) (x w : Word) : Bool :=
  match evalTerm A (N.fuel x.length) [x, w] N.verifier with
  | some (v, _, _) => !v.isEmpty
  | none => false

/-- Nondeterministic acceptance predicate for `NPOracleProg`. -/
def NPOracleProg.accepts (N : NPOracleProg) (A : Oracle) (x : Word) : Prop :=
  ∃ w : Word, w.length = N.witLen x.length ∧ N.verify A x w = true

/-- Predicate asserting that `NP` machine `N` decides `L` relative to `A`. -/
def NPOracleProg.decides (N : NPOracleProg) (A : Oracle) (L : Word → Prop) : Prop :=
  ∀ x : Word, N.accepts A x ↔ L x

/-- Concrete relativized nondeterministic polynomial time `NP^A`. -/
def InNP (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ N : NPOracleProg, N.decides A L

/-- Concrete relativized `co-NP^A`. -/
def InCoNP (A : Oracle) (L : Word → Prop) : Prop :=
  InNP A (fun x => ¬ L x)

/-- A concrete clocked polynomial-time probabilistic oracle machine. -/
structure BPPOracleProg where
  -- Syntactic probabilistic machine evaluated in environment `[x, r]`.
  machine : OracleTerm
  -- Coin-length polynomial coefficient.
  rC : Nat
  -- Coin-length polynomial degree.
  rD : Nat
  -- Step-budget polynomial coefficient.
  tC : Nat
  -- Step-budget polynomial degree.
  tD : Nat
  deriving DecidableEq, Repr

/-- Number of random coin bits used by `M` on inputs of length `n`. -/
def BPPOracleProg.coinLen (M : BPPOracleProg) (n : Nat) : Nat := polyBound M.rC M.rD n

/-- Step budget of `M` on inputs of length `n`. -/
def BPPOracleProg.fuel (M : BPPOracleProg) (n : Nat) : Nat := polyBound M.tC M.tD n

/-- Execution of probabilistic machine `M` on input `x` with explicit coin string `r`. -/
def BPPOracleProg.evalCoin (M : BPPOracleProg) (A : Oracle) (x r : Word) : Bool :=
  match evalTerm A (M.fuel x.length) [x, r] M.machine with
  | some (v, _, _) => !v.isEmpty
  | none => false

/-- Number of accepting coin strings `r ∈ {0,1}^{coinLen |x|}` for `M` on `(A, x)`. -/
def BPPOracleProg.acceptCount (M : BPPOracleProg) (A : Oracle) (x : Word) : Nat :=
  (Finset.univ.filter (fun f : Fin (M.coinLen x.length) → Bool =>
    M.evalCoin A x (List.ofFn f) = true)).card

/-- Total polynomial-time halting and bounded-error promise (`≥ 2/3` or `≤ 1/3` acceptance
probability) for probabilistic machine `M` relative to `A`. -/
def BPPOracleProg.isBPP (M : BPPOracleProg) (A : Oracle) : Prop :=
  (∀ x r : Word, r.length = M.coinLen x.length →
    (evalTerm A (M.fuel x.length) [x, r] M.machine).isSome) ∧
  ∀ x : Word,
    2 * 2 ^ (M.coinLen x.length) ≤ 3 * M.acceptCount A x ∨
    3 * M.acceptCount A x ≤ 2 ^ (M.coinLen x.length)

/-- Strict majority decision bit of `M` on `(A, x)`. -/
def BPPOracleProg.maj (M : BPPOracleProg) (A : Oracle) (x : Word) : Bool :=
  decide (2 ^ (M.coinLen x.length) < 2 * M.acceptCount A x)

/-- Predicate asserting that `BPP` machine `M` decides `L` relative to `A`. -/
def BPPOracleProg.decides (M : BPPOracleProg) (A : Oracle) (L : Word → Prop) : Prop :=
  M.isBPP A ∧ ∀ x : Word, M.maj A x = true ↔ L x

/-- Concrete relativized bounded-error probabilistic polynomial time `BPP^A`. -/
def InBPP (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ M : BPPOracleProg, M.decides A L

/-- Total polynomial-time halting and one-sided-error `RP` promise (`≥ 1/2` or `0` acceptance
probability) for `M` relative to `A`. -/
def BPPOracleProg.isRP (M : BPPOracleProg) (A : Oracle) : Prop :=
  (∀ x r : Word, r.length = M.coinLen x.length →
    (evalTerm A (M.fuel x.length) [x, r] M.machine).isSome) ∧
  ∀ x : Word,
    2 ^ (M.coinLen x.length) ≤ 2 * M.acceptCount A x ∨ M.acceptCount A x = 0

/-- Predicate asserting that `M` decides `L` in `RP^A`. -/
def BPPOracleProg.decidesRP (M : BPPOracleProg) (A : Oracle) (L : Word → Prop) : Prop :=
  M.isRP A ∧ ∀ x : Word, (0 < M.acceptCount A x) ↔ L x

/-- Concrete relativized one-sided-error polynomial time `RP^A`. -/
def InRP (A : Oracle) (L : Word → Prop) : Prop :=
  ∃ M : BPPOracleProg, M.decidesRP A L

/-- Environment agreement lemma: if two environments agree on `getD i []` for all `i`, then
`evalTerm` and `evalIter2` produce identical results. -/
theorem evalTerm_and_iter_env_congr (A : Oracle) :
    ∀ fuel : Nat,
      (∀ env₁ env₂ t, (∀ i, env₁.getD i [] = env₂.getD i []) →
        evalTerm A fuel env₁ t = evalTerm A fuel env₂ t) ∧
      (∀ env₁ env₂ s1 s2 vc a1 a2 tr0, (∀ i, env₁.getD i [] = env₂.getD i []) →
        evalIter2 A fuel env₁ s1 s2 vc a1 a2 tr0 = evalIter2 A fuel env₂ s1 s2 vc a1 a2 tr0) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have hcons : ∀ {e1 e2 : List Word} (w : Word),
        (∀ i, e1.getD i [] = e2.getD i []) →
        ∀ i, (w :: e1).getD i [] = (w :: e2).getD i [] := by
      intro e1 e2 w h i
      cases i with
      | zero => rfl
      | succ i => exact h i
    constructor
    · intro env1 env2 t hget
      cases fuel with
      | zero => simp [evalTerm]
      | succ fuel =>
        have ihT := (ih fuel (by omega)).1
        cases t with
        | var i => simp only [evalTerm, hget i]
        | constWord w => simp [evalTerm]
        | consBit b e => simp only [evalTerm, ihT env1 env2 e hget]
        | tailWord e => simp only [evalTerm, ihT env1 env2 e hget]
        | headWord e => simp only [evalTerm, ihT env1 env2 e hget]
        | eqWord e1 e2 =>
          simp only [evalTerm, ihT env1 env2 e1 hget]
          cases evalTerm A fuel env2 e1 with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            dsimp only
            rw [(ih (min f1 fuel) (by omega)).1 env1 env2 e2 hget]
        | ite c t1 t2 =>
          simp only [evalTerm, ihT env1 env2 c hget]
          cases evalTerm A fuel env2 c with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨vc, trc, fc⟩
            dsimp only
            rw [(ih (min fc fuel) (by omega)).1 env1 env2 _ hget]
        | letIn e1 e2 =>
          simp only [evalTerm, ihT env1 env2 e1 hget]
          cases evalTerm A fuel env2 e1 with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            dsimp only
            rw [(ih (min f1 fuel) (by omega)).1 (v1 :: env1) (v1 :: env2) e2 (hcons v1 hget)]
        | query e => simp only [evalTerm, ihT env1 env2 e hget]
        | call2 e1 e2 sub =>
          simp only [evalTerm, ihT env1 env2 e1 hget]
          cases evalTerm A fuel env2 e1 with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨v1, tr1, f1⟩
            dsimp only
            rw [(ih (min f1 fuel) (by omega)).1 env1 env2 e2 hget]
        | iter2 cnt i1 i2 s1 s2 =>
          simp only [evalTerm, ihT env1 env2 cnt hget]
          cases evalTerm A fuel env2 cnt with
          | none => rfl
          | some rc =>
            rcases rc with ⟨vc, trc, fc⟩
            dsimp only
            rw [(ih (min fc fuel) (by omega)).1 env1 env2 i1 hget]
            cases evalTerm A (min fc fuel) env2 i1 with
            | none => rfl
            | some r1 =>
              rcases r1 with ⟨v1, tr1, f1⟩
              dsimp only
              rw [(ih (min f1 (min fc fuel)) (by omega)).1 env1 env2 i2 hget]
              cases evalTerm A (min f1 (min fc fuel)) env2 i2 with
              | none => rfl
              | some r2 =>
                rcases r2 with ⟨v2, tr2, f2⟩
                dsimp only
                exact (ih (min f2 (min f1 (min fc fuel))) (by omega)).2
                  env1 env2 s1 s2 vc v1 v2 (trc ++ tr1 ++ tr2) hget
    · intro env1 env2 s1 s2 vc a1 a2 tr0 hget
      cases vc with
      | nil => simp [evalIter2]
      | cons b vc' =>
        cases fuel with
        | zero => simp [evalIter2]
        | succ fuel =>
          have hloop := hcons a1 (hcons a2 (hcons (b :: vc') hget))
          simp only [evalIter2, (ih fuel (by omega)).1 _ _ s1 hloop]
          cases evalTerm A fuel (a1 :: a2 :: (b :: vc') :: env2) s1 with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨a1', tr1, f1⟩
            dsimp only
            rw [(ih (min f1 fuel) (by omega)).1 _ _ s2 hloop]
            cases evalTerm A (min f1 fuel) (a1 :: a2 :: (b :: vc') :: env2) s2 with
            | none => rfl
            | some r2 =>
              rcases r2 with ⟨a2', tr2, f2⟩
              dsimp only
              exact (ih (min f2 (min f1 fuel)) (by omega)).2
                env1 env2 s1 s2 vc' a1' a2' (tr0 ++ tr1 ++ tr2) hget

/-- Appending an empty word to `[x]` does not change `evalTerm`. -/
theorem evalTerm_env_pair_nil (A : Oracle) (fuel : Nat) (x : Word) (t : OracleTerm) :
    evalTerm A fuel [x, []] t = evalTerm A fuel [x] t := by
  apply (evalTerm_and_iter_env_congr A fuel).1
  intro i
  cases i with
  | zero => rfl
  | succ i =>
    cases i <;> rfl

/-- `P^A` is closed under complement. -/
theorem inP_compl {A : Oracle} {L : Word → Prop} (h : InP A L) : InP A (fun x => ¬ L x) := by
  rcases h with ⟨M, hM_halt, hM_dec⟩
  let M' : DetOracleProg :=
    { term := .ite M.term (.constWord []) (.constWord [true])
      c := M.c + 2
      d := M.d }
  have hfuel : ∀ n, M.fuel n + 2 ≤ M'.fuel n := by
    intro n
    simp only [DetOracleProg.fuel, M', polyBound]
    have h1 : 1 ≤ (n + 1) ^ M.d := Nat.one_le_pow M.d (n + 1) (Nat.succ_pos n)
    nlinarith
  have heval : ∀ x, ∃ v tr rem,
      evalTerm A (M'.fuel x.length) [x] M'.term = some (v, tr, rem) ∧
      (!v.isEmpty) = !(M.eval A x) := by
    intro x
    rcases Option.isSome_iff_exists.mp (hM_halt x) with ⟨⟨v0, tr0, r0⟩, hv0⟩
    have hle := hfuel x.length
    have hprev : M'.fuel x.length = (M.fuel x.length + (M'.fuel x.length - M.fuel x.length - 1)) + 1 := by
      omega
    have hrun := evalTerm_mono_fuel hv0 (M'.fuel x.length - M.fuel x.length - 1)
    have hrem := evalTerm_rem_le hrun
    have hge1 : 1 ≤ r0 + (M'.fuel x.length - M.fuel x.length - 1) := by omega
    have hr_succ : ∃ r', r0 + (M'.fuel x.length - M.fuel x.length - 1) = r' + 1 :=
      ⟨r0 + (M'.fuel x.length - M.fuel x.length - 1) - 1, by omega⟩
    rcases hr_succ with ⟨r', hr'⟩
    have hMeval : M.eval A x = !v0.isEmpty := by simp [DetOracleProg.eval, hv0]
    rw [hprev]
    simp only [M', evalTerm, hrun]
    rw [Nat.min_eq_left hrem, hr']
    cases hv0e : v0.isEmpty with
    | true =>
      refine ⟨[true], tr0 ++ [], r', ?_, ?_⟩
      · simp [evalTerm]
      · simp [hMeval, hv0e]
    | false =>
      refine ⟨[], tr0 ++ [], r', ?_, ?_⟩
      · simp [evalTerm]
      · simp [hMeval, hv0e]
  refine ⟨M', ?_, ?_⟩
  · intro x
    rcases heval x with ⟨v, tr, rem, hrun, _⟩
    simp [hrun]
  · intro x
    rcases heval x with ⟨v, tr, rem, hrun, hneg⟩
    have h1 : M'.eval A x = !M.eval A x := by simp [DetOracleProg.eval, hrun, hneg]
    dsimp only
    rw [h1, Bool.not_eq_true', ← hM_dec x]
    cases M.eval A x <;> simp

/-- Every language in `P^A` belongs to `NP^A`. -/
theorem inP_subset_inNP {A : Oracle} {L : Word → Prop} (h : InP A L) : InNP A L := by
  rcases h with ⟨M, _, hM_dec⟩
  let N : NPOracleProg := { verifier := M.term, wC := 0, wD := 0, tC := M.c, tD := M.d }
  refine ⟨N, fun x => ?_⟩
  constructor
  · rintro ⟨w, hw, hver⟩
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by simpa [N, NPOracleProg.witLen, polyBound] using hw)
    subst hnil
    rw [← hM_dec x]
    simpa [N, NPOracleProg.verify, NPOracleProg.fuel, DetOracleProg.eval, DetOracleProg.fuel,
      evalTerm_env_pair_nil] using hver
  · intro hx
    refine ⟨[], by simp [N, NPOracleProg.witLen, polyBound], ?_⟩
    rw [← hM_dec x] at hx
    simpa [N, NPOracleProg.verify, NPOracleProg.fuel, DetOracleProg.eval, DetOracleProg.fuel,
      evalTerm_env_pair_nil] using hx

/-- Every language in `P^A` belongs to `co-NP^A`. -/
theorem inP_subset_inCoNP {A : Oracle} {L : Word → Prop} (h : InP A L) : InCoNP A L :=
  inP_subset_inNP (inP_compl h)

/-- Every language in `P^A` belongs to `RP^A`. -/
theorem inP_subset_inRP {A : Oracle} {L : Word → Prop} (h : InP A L) : InRP A L := by
  rcases h with ⟨M, hM_halt, hM_dec⟩
  let B : BPPOracleProg := { machine := M.term, rC := 0, rD := 0, tC := M.c, tD := M.d }
  have hcl : ∀ n, B.coinLen n = 0 := fun _ => by simp [B, BPPOracleProg.coinLen, polyBound]
  have hcnt : ∀ x, B.acceptCount A x = if M.eval A x = true then 1 else 0 := by
    intro x
    unfold BPPOracleProg.acceptCount
    have hof : ∀ f : Fin (B.coinLen x.length) → Bool, List.ofFn f = [] := fun f =>
      List.eq_nil_of_length_eq_zero (by simp [hcl])
    have hev : ∀ f : Fin (B.coinLen x.length) → Bool, B.evalCoin A x (List.ofFn f) = M.eval A x := by
      intro f
      rw [hof f]
      simp [B, BPPOracleProg.evalCoin, BPPOracleProg.fuel, DetOracleProg.eval, DetOracleProg.fuel,
        evalTerm_env_pair_nil]
    have hcard : Fintype.card (Fin (B.coinLen x.length) → Bool) = 1 := by
      simp [hcl]
    cases hMx : M.eval A x with
    | true =>
      have hfilt : (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool =>
          B.evalCoin A x (List.ofFn f) = true)) = Finset.univ := by
        ext f; simp [hev f, hMx]
      simp [hfilt, hcard]
    | false =>
      have hfilt : (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool =>
          B.evalCoin A x (List.ofFn f) = true)) = ∅ := by
        ext f; simp [hev f, hMx]
      simp [hfilt]
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro x r hr
    have hnil : r = [] := List.eq_nil_of_length_eq_zero (by simpa [hcl] using hr)
    subst hnil
    simpa [B, BPPOracleProg.fuel, DetOracleProg.fuel, evalTerm_env_pair_nil] using hM_halt x
  · intro x
    rw [hcnt x, hcl]
    cases M.eval A x <;> simp
  · intro x
    rw [hcnt x, ← hM_dec x]
    cases M.eval A x <;> simp

/-- Every language in `P^A` belongs to `BPP^A`. -/
theorem inP_subset_inBPP {A : Oracle} {L : Word → Prop} (h : InP A L) : InBPP A L := by
  rcases h with ⟨M, hM_halt, hM_dec⟩
  let B : BPPOracleProg := { machine := M.term, rC := 0, rD := 0, tC := M.c, tD := M.d }
  have hcl : ∀ n, B.coinLen n = 0 := fun _ => by simp [B, BPPOracleProg.coinLen, polyBound]
  have hcnt : ∀ x, B.acceptCount A x = if M.eval A x = true then 1 else 0 := by
    intro x
    unfold BPPOracleProg.acceptCount
    have hof : ∀ f : Fin (B.coinLen x.length) → Bool, List.ofFn f = [] := fun f =>
      List.eq_nil_of_length_eq_zero (by simp [hcl])
    have hev : ∀ f : Fin (B.coinLen x.length) → Bool, B.evalCoin A x (List.ofFn f) = M.eval A x := by
      intro f
      rw [hof f]
      simp [B, BPPOracleProg.evalCoin, BPPOracleProg.fuel, DetOracleProg.eval, DetOracleProg.fuel,
        evalTerm_env_pair_nil]
    have hcard : Fintype.card (Fin (B.coinLen x.length) → Bool) = 1 := by
      simp [hcl]
    cases hMx : M.eval A x with
    | true =>
      have hfilt : (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool =>
          B.evalCoin A x (List.ofFn f) = true)) = Finset.univ := by
        ext f; simp [hev f, hMx]
      simp [hfilt, hcard]
    | false =>
      have hfilt : (Finset.univ.filter (fun f : Fin (B.coinLen x.length) → Bool =>
          B.evalCoin A x (List.ofFn f) = true)) = ∅ := by
        ext f; simp [hev f, hMx]
      simp [hfilt]
  refine ⟨B, ⟨?_, ?_⟩, ?_⟩
  · intro x r hr
    have hnil : r = [] := List.eq_nil_of_length_eq_zero (by simpa [hcl] using hr)
    subst hnil
    simpa [B, BPPOracleProg.fuel, DetOracleProg.fuel, evalTerm_env_pair_nil] using hM_halt x
  · intro x
    rw [hcnt x, hcl]
    cases M.eval A x <;> simp
  · intro x
    simp only [BPPOracleProg.maj, hcnt x, hcl, pow_zero]
    rw [← hM_dec x]
    cases M.eval A x <;> simp

/-- Injective Gödel encoding of `OracleTerm` into `ℕ`. -/
def encodeTerm : OracleTerm → Nat
  | .var i => Nat.pair 0 i
  | .constWord w => Nat.pair 1 (wordToNat w)
  | .consBit b e => Nat.pair 2 (Nat.pair (if b then 1 else 0) (encodeTerm e))
  | .tailWord e => Nat.pair 3 (encodeTerm e)
  | .headWord e => Nat.pair 4 (encodeTerm e)
  | .eqWord e1 e2 => Nat.pair 5 (Nat.pair (encodeTerm e1) (encodeTerm e2))
  | .ite c t e => Nat.pair 6 (Nat.pair (encodeTerm c) (Nat.pair (encodeTerm t) (encodeTerm e)))
  | .letIn e1 e2 => Nat.pair 7 (Nat.pair (encodeTerm e1) (encodeTerm e2))
  | .query e => Nat.pair 8 (encodeTerm e)
  | .call2 e1 e2 s => Nat.pair 9 (Nat.pair (encodeTerm e1) (Nat.pair (encodeTerm e2) (encodeTerm s)))
  | .iter2 cnt i1 i2 s1 s2 =>
      Nat.pair 10 (Nat.pair (encodeTerm cnt) (Nat.pair (encodeTerm i1)
        (Nat.pair (encodeTerm i2) (Nat.pair (encodeTerm s1) (encodeTerm s2)))))

/-- `encodeTerm` is injective. -/
theorem encodeTerm_injective : Function.Injective encodeTerm := by
  intro t1
  induction t1 with
  | var i1 =>
    intro t2 h; cases t2 <;> simp only [encodeTerm] at h <;>
      rcases Nat.pair_eq_pair.mp h with ⟨htag, hval⟩ <;> try omega
    exact congrArg OracleTerm.var hval
  | constWord w1 =>
    intro t2 h; cases t2 <;> simp only [encodeTerm] at h <;>
      rcases Nat.pair_eq_pair.mp h with ⟨htag, hval⟩ <;> try omega
    exact congrArg OracleTerm.constWord (wordToNat_injective hval)
  | consBit b1 e1 ih =>
    intro t2 h; cases t2 <;> simp only [encodeTerm] at h <;>
      rcases Nat.pair_eq_pair.mp h with ⟨htag, hval⟩ <;> try omega
    rcases Nat.pair_eq_pair.mp hval with ⟨hb, he⟩
    have hbool : ∀ x y : Bool, (if x = true then 1 else 0) = (if y = true then 1 else 0) → x = y := by
      decide
    rw [hbool _ _ hb, ih he]
  | tailWord e1 ih =>
    intro t2 h; cases t2 <;> simp only [encodeTerm] at h <;>
      rcases Nat.pair_eq_pair.mp h with ⟨htag, hval⟩ <;> try omega
    exact congrArg OracleTerm.tailWord (ih hval)
  | headWord e1 ih =>
    intro t2 h; cases t2 <;> simp only [encodeTerm] at h <;>
      rcases Nat.pair_eq_pair.mp h with ⟨htag, hval⟩ <;> try omega
    exact congrArg OracleTerm.headWord (ih hval)
  | eqWord a1 b1 iha ihb =>
    intro t2 h; cases t2 <;> simp only [encodeTerm] at h <;>
      rcases Nat.pair_eq_pair.mp h with ⟨htag, hval⟩ <;> try omega
    rcases Nat.pair_eq_pair.mp hval with ⟨ha, hb⟩
    rw [iha ha, ihb hb]
  | ite c1 a1 b1 ihc iha ihb =>
    intro t2 h; cases t2 <;> simp only [encodeTerm] at h <;>
      rcases Nat.pair_eq_pair.mp h with ⟨htag, hval⟩ <;> try omega
    rcases Nat.pair_eq_pair.mp hval with ⟨hc, hab⟩
    rcases Nat.pair_eq_pair.mp hab with ⟨ha, hb⟩
    rw [ihc hc, iha ha, ihb hb]
  | letIn a1 b1 iha ihb =>
    intro t2 h; cases t2 <;> simp only [encodeTerm] at h <;>
      rcases Nat.pair_eq_pair.mp h with ⟨htag, hval⟩ <;> try omega
    rcases Nat.pair_eq_pair.mp hval with ⟨ha, hb⟩
    rw [iha ha, ihb hb]
  | query e1 ih =>
    intro t2 h; cases t2 <;> simp only [encodeTerm] at h <;>
      rcases Nat.pair_eq_pair.mp h with ⟨htag, hval⟩ <;> try omega
    exact congrArg OracleTerm.query (ih hval)
  | call2 a1 b1 s1 iha ihb ihs =>
    intro t2 h; cases t2 <;> simp only [encodeTerm] at h <;>
      rcases Nat.pair_eq_pair.mp h with ⟨htag, hval⟩ <;> try omega
    rcases Nat.pair_eq_pair.mp hval with ⟨ha, hbs⟩
    rcases Nat.pair_eq_pair.mp hbs with ⟨hb, hs⟩
    rw [iha ha, ihb hb, ihs hs]
  | iter2 c1 i1 j1 s1 u1 ihc ihi ihj ihs ihu =>
    intro t2 h; cases t2 <;> simp only [encodeTerm] at h <;>
      rcases Nat.pair_eq_pair.mp h with ⟨htag, hval⟩ <;> try omega
    rcases Nat.pair_eq_pair.mp hval with ⟨hc, hr1⟩
    rcases Nat.pair_eq_pair.mp hr1 with ⟨hi, hr2⟩
    rcases Nat.pair_eq_pair.mp hr2 with ⟨hj, hr3⟩
    rcases Nat.pair_eq_pair.mp hr3 with ⟨hs, hu⟩
    rw [ihc hc, ihi hi, ihj hj, ihs hs, ihu hu]

/-- `DetOracleProg` is countable. -/
instance instCountableDetOracleProg : Countable DetOracleProg := by
  refine Function.Injective.countable (f := fun M : DetOracleProg =>
    Nat.pair (encodeTerm M.term) (Nat.pair M.c M.d)) ?_
  rintro ⟨t1, c1, d1⟩ ⟨t2, c2, d2⟩ h
  dsimp only at h
  have hp := Nat.pair_eq_pair.mp h
  have hp2 := Nat.pair_eq_pair.mp hp.2
  rw [encodeTerm_injective hp.1, hp2.1, hp2.2]

/-- `DetOracleProg` is infinite. -/
instance instInfiniteDetOracleProg : Infinite DetOracleProg :=
  Infinite.of_injective (fun n : Nat => DetOracleProg.mk (.constWord []) n 0)
    (fun _ _ h => by cases h; rfl)

/-- `NPOracleProg` is countable. -/
instance instCountableNPOracleProg : Countable NPOracleProg := by
  refine Function.Injective.countable (f := fun N : NPOracleProg =>
    Nat.pair (encodeTerm N.verifier) (Nat.pair N.wC (Nat.pair N.wD (Nat.pair N.tC N.tD)))) ?_
  rintro ⟨t1, a1, b1, c1, d1⟩ ⟨t2, a2, b2, c2, d2⟩ h
  dsimp only at h
  have hp := Nat.pair_eq_pair.mp h
  have hp2 := Nat.pair_eq_pair.mp hp.2
  have hp3 := Nat.pair_eq_pair.mp hp2.2
  have hp4 := Nat.pair_eq_pair.mp hp3.2
  rw [encodeTerm_injective hp.1, hp2.1, hp3.1, hp4.1, hp4.2]

/-- `NPOracleProg` is infinite. -/
instance instInfiniteNPOracleProg : Infinite NPOracleProg :=
  Infinite.of_injective (fun n : Nat => NPOracleProg.mk (.constWord []) n 0 0 0)
    (fun _ _ h => by cases h; rfl)

/-- `BPPOracleProg` is countable. -/
instance instCountableBPPOracleProg : Countable BPPOracleProg := by
  refine Function.Injective.countable (f := fun M : BPPOracleProg =>
    Nat.pair (encodeTerm M.machine) (Nat.pair M.rC (Nat.pair M.rD (Nat.pair M.tC M.tD)))) ?_
  rintro ⟨t1, a1, b1, c1, d1⟩ ⟨t2, a2, b2, c2, d2⟩ h
  dsimp only at h
  have hp := Nat.pair_eq_pair.mp h
  have hp2 := Nat.pair_eq_pair.mp hp.2
  have hp3 := Nat.pair_eq_pair.mp hp2.2
  have hp4 := Nat.pair_eq_pair.mp hp3.2
  rw [encodeTerm_injective hp.1, hp2.1, hp3.1, hp4.1, hp4.2]

/-- `BPPOracleProg` is infinite. -/
instance instInfiniteBPPOracleProg : Infinite BPPOracleProg :=
  Infinite.of_injective (fun n : Nat => BPPOracleProg.mk (.constWord []) n 0 0 0)
    (fun _ _ h => by cases h; rfl)

/-- Bijective Gödel enumeration `DetOracleProg ≃ ℕ`. -/
noncomputable def detProgEquiv : DetOracleProg ≃ Nat :=
  Classical.choice (nonempty_equiv_of_countable (α := DetOracleProg) (β := Nat))

/-- Bijective Gödel enumeration `NPOracleProg ≃ ℕ`. -/
noncomputable def npProgEquiv : NPOracleProg ≃ Nat :=
  Classical.choice (nonempty_equiv_of_countable (α := NPOracleProg) (β := Nat))

/-- Bijective Gödel enumeration `BPPOracleProg ≃ ℕ`. -/
noncomputable def bppProgEquiv : BPPOracleProg ≃ Nat :=
  Classical.choice (nonempty_equiv_of_countable (α := BPPOracleProg) (β := Nat))

/-! ## Section 4: Bennett–Gill's Block Language `L_block(A)` and `NP^A` Membership -/

/-- Canonical oracle query address for bit `j` of candidate block `y`: `0^j 1 y`. -/
def blockQuery (y : Word) (j : Nat) : Word :=
  List.replicate j false ++ true :: y

/-- Exact length of `blockQuery y j`. -/
@[simp]
theorem blockQuery_length (y : Word) (j : Nat) :
    (blockQuery y j).length = j + 1 + y.length := by
  simp [blockQuery]; omega

/-- Injectivity of `blockQuery` across all pairs `(y, j)`: distinct `(y, j)` never collide. -/
theorem blockQuery_injective {y₁ y₂ : Word} {j₁ j₂ : Nat}
    (h : blockQuery y₁ j₁ = blockQuery y₂ j₂) : y₁ = y₂ ∧ j₁ = j₂ := by
  unfold blockQuery at h
  induction j₁ generalizing j₂ with
  | zero =>
    cases j₂ with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq, true_and] at h
      exact ⟨h, rfl⟩
    | succ j₂ =>
      simp [List.replicate_succ] at h
  | succ j₁ ih =>
    cases j₂ with
    | zero => simp [List.replicate_succ] at h
    | succ j₂ =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨hy, hj⟩ := ih h
      exact ⟨hy, congrArg Nat.succ hj⟩

/-- Predicate asserting that all `|y|` oracle bits of block `y` are `false`. -/
def allZeroBlock (A : Oracle) (y : Word) : Prop :=
  ∀ j < y.length, A (wordToNat (blockQuery y j)) = false

/-- Bennett–Gill's unary block-existence language `L_block(A)`:
`1^n ∈ L_block(A)` iff there exists `y ∈ {0,1}^n` whose `n`-bit oracle block is `0^n`. -/
def L_block (A : Oracle) (x : Word) : Prop :=
  x = List.replicate x.length true ∧ ∃ y : Word, y.length = x.length ∧ allZeroBlock A y

/-- Complement test language `coL_block(A) := ¬ L_block(A)`. -/
def coL_block (A : Oracle) (x : Word) : Prop :=
  ¬ L_block A x

/-- Syntactic `OracleTerm` checking whether `var 0` consists exclusively of `true` bits. -/
def isAllTrueTerm : OracleTerm :=
  .iter2 (.var 0) (.constWord [true]) (.constWord [])
    (.ite (.eqWord (.headWord (.var 2)) (.constWord [true])) (.var 0) (.constWord []))
    (.constWord [])

/-- Exact evaluation of `isAllTrueTerm` in any environment whose head is `x`: halts within
`9 * x.length + 6` steps and outputs `[true]` iff `x = List.replicate x.length true`. -/
theorem eval_isAllTrueTerm (A : Oracle) (x : Word) (rest : List Word) :
    ∃ tr rem,
      evalTerm A (9 * x.length + 6) (x :: rest) isAllTrueTerm =
        some (if x = List.replicate x.length true then [true] else [], tr, rem) := by
  have hbody : ∀ (f : Nat) (a1 a2 : Word) (b : Bool) (vc' : Word),
      evalTerm A (f + 7) (a1 :: a2 :: (b :: vc') :: x :: rest)
        (.ite (.eqWord (.headWord (.var 2)) (.constWord [true])) (.var 0) (.constWord [])) =
        some (if b = true then a1 else [], [], f + 1) := by
    intro f a1 a2 b vc'
    rw [evalTerm, evalTerm, evalTerm, evalTerm]; dsimp only
    have hm1 : min (f + 3) (f + 4) = f + 3 := by omega
    have hm2 : min (f + 3) (f + 5) = f + 3 := by omega
    rw [hm1, hm2]
    rw [evalTerm]; dsimp only
    have hm3 : min (f + 2) (f + 3) = f + 2 := by omega
    have hm4 : min (f + 2) (f + 6) = f + 2 := by omega
    rw [hm3, hm4]
    cases b with
    | true =>
      have heq : ([true] == [true]) = true := rfl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, heq, ↓reduceIte, List.isEmpty_cons, Bool.false_eq_true, List.append_nil]
      rw [evalTerm]; dsimp only
      simp
    | false =>
      have hne : ([false] == [true]) = false := rfl
      simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
        Option.getD_some, hne, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil, List.append_nil]
      rw [evalTerm]; dsimp only
      simp
  have hloop : ∀ (vc a1 : Word) (tr0 : List Word) (extra : Nat),
      a1 = [true] ∨ a1 = [] →
      ∃ tr rem,
        evalIter2 A (9 * vc.length + extra) (x :: rest)
          (.ite (.eqWord (.headWord (.var 2)) (.constWord [true])) (.var 0) (.constWord []))
          (.constWord []) vc a1 [] tr0 =
          some (if a1 = [true] ∧ vc = List.replicate vc.length true then [true] else [], tr, rem) := by
    intro vc
    induction vc with
    | nil =>
      intro a1 tr0 extra ha1
      refine ⟨tr0, extra, ?_⟩
      simp only [List.length_nil, mul_zero, zero_add, evalIter2, List.replicate_zero, and_true]
      rcases ha1 with rfl | rfl <;> simp
    | cons b vc' ih =>
      intro a1 tr0 extra ha1
      have hstep : 9 * (b :: vc').length + extra = (9 * vc'.length + extra + 8) + 1 := by
        simp; omega
      rw [hstep]
      rw [evalIter2]
      have hb := hbody (9 * vc'.length + extra + 1) a1 [] b vc'
      rw [show 9 * vc'.length + extra + 1 + 7 = 9 * vc'.length + extra + 8 by omega] at hb
      rw [hb]; dsimp only
      have hm1 : min (9 * vc'.length + extra + 1 + 1) (9 * vc'.length + extra + 8) =
          (9 * vc'.length + extra + 1) + 1 := by omega
      rw [hm1]; rw [evalTerm]; dsimp only
      have hm2 : min (9 * vc'.length + extra + 1) (9 * vc'.length + extra + 1 + 1) =
          9 * vc'.length + (extra + 1) := by omega
      rw [hm2]
      cases b with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨tr, rem, hrec⟩ := ih a1 (tr0 ++ [] ++ []) (extra + 1) ha1
        refine ⟨tr, rem, ?_⟩
        rw [hrec]
        congr 1; congr 1
        refine if_congr ?_ rfl rfl
        constructor
        · rintro ⟨ha, hvc⟩
          exact ⟨ha, by rw [List.length_cons, List.replicate_succ, ← hvc]⟩
        · rintro ⟨ha, hvc⟩
          exact ⟨ha, by simpa [List.length_cons, List.replicate_succ] using hvc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨tr, rem, hrec⟩ := ih [] (tr0 ++ [] ++ []) (extra + 1) (Or.inr rfl)
        refine ⟨tr, rem, ?_⟩
        rw [hrec]
        simp [List.replicate_succ]
  have htop : 9 * x.length + 6 = (9 * x.length + 5) + 1 := by omega
  rw [htop]
  unfold isAllTrueTerm
  rw [evalTerm, evalTerm]; dsimp only
  have hm1 : min (9 * x.length + 4) (9 * x.length + 5) = (9 * x.length + 3) + 1 := by omega
  rw [hm1]; rw [evalTerm]; dsimp only
  have hm2 : min (9 * x.length + 3) (9 * x.length + 3 + 1) = (9 * x.length + 2) + 1 := by omega
  rw [hm2]; rw [evalTerm]; dsimp only
  have hm3 : min (9 * x.length + 2) (9 * x.length + 2 + 1) = 9 * x.length + 2 := by omega
  rw [hm3]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, Option.getD_some, List.append_nil]
  obtain ⟨tr, rem, hl⟩ := hloop x [true] [] 2 (Or.inl rfl)
  refine ⟨tr, rem, ?_⟩
  simpa using hl

/-- Syntactic `OracleTerm` verifying `L_block(A)` in environment `[x, w]` where `|w| = |x| + 2`:
checks `x = 1^{|x|}` and verifies `allZeroBlock A w.tail.tail`. -/
def npBlockVerifier : OracleTerm :=
  .ite isAllTrueTerm
    (.letIn (.tailWord (.tailWord (.var 1)))
      (.iter2 (.var 1) (.constWord [true]) (.consBit true (.var 0))
        (.ite (.query (.var 1)) (.constWord []) (.var 0))
        (.consBit false (.var 1))))
    (.constWord [])

/-- Concrete `NP` oracle machine deciding `L_block(A)` for every oracle `A`. -/
def npBlockProg : NPOracleProg where
  verifier := npBlockVerifier
  wC := 1
  wD := 1
  tC := 30
  tD := 1

/-- Unconditional `NP^A` membership of Bennett–Gill's test language `L_block(A)`. -/
theorem L_block_in_NP (A : Oracle) : InNP A (L_block A) := by
  refine ⟨npBlockProg, fun x => ?_⟩
  have hwit : npBlockProg.witLen x.length = x.length + 2 := by
    simp [npBlockProg, NPOracleProg.witLen, polyBound]
  have hfuel_ge : 20 * x.length + 30 ≤ npBlockProg.fuel x.length := by
    simp [npBlockProg, NPOracleProg.fuel, polyBound]; omega
  have hcheck_loop : ∀ (w_orig y : Word) (vc : Word) (k : Nat) (a1 : Word) (tr0 : List Word)
      (extra : Nat), a1 = [true] ∨ a1 = [] →
      ∃ tr rem,
        evalIter2 A (9 * vc.length + extra) [y, x, w_orig]
          (.ite (.query (.var 1)) (.constWord []) (.var 0))
          (.consBit false (.var 1))
          vc a1 (blockQuery y k) tr0 =
          some (if a1 = [true] ∧ ∀ j < vc.length, A (wordToNat (blockQuery y (k + j))) = false
            then [true] else [], tr, rem) := by
    intro w_orig y vc
    induction vc with
    | nil =>
      intro k a1 tr0 extra ha1
      refine ⟨tr0, extra, ?_⟩
      simp only [List.length_nil, mul_zero, zero_add, evalIter2]
      rcases ha1 with rfl | rfl <;> simp
    | cons b vc' ih =>
      intro k a1 tr0 extra ha1
      have hstep : 9 * (b :: vc').length + extra = (9 * vc'.length + extra + 8) + 1 := by
        simp; omega
      rw [hstep, evalIter2]
      have hstep1 : evalTerm A (9 * vc'.length + extra + 8)
          (a1 :: blockQuery y k :: (b :: vc') :: [y, x, w_orig])
          (.ite (.query (.var 1)) (.constWord []) (.var 0)) =
          some (if A (wordToNat (blockQuery y k)) = true then [] else a1,
            [blockQuery y k], 9 * vc'.length + extra + 4) := by
        rw [evalTerm, evalTerm, evalTerm]; dsimp only
        have hm1 : min (9 * vc'.length + extra + 5) (9 * vc'.length + extra + 6) =
            9 * vc'.length + extra + 5 := by omega
        have hm2 : min (9 * vc'.length + extra + 5) (9 * vc'.length + extra + 7) =
            (9 * vc'.length + extra + 4) + 1 := by omega
        rw [hm1, hm2]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.getD_some, List.nil_append]
        cases hA : A (wordToNat (blockQuery y k)) with
        | true =>
          simp only [↓reduceIte, List.isEmpty_cons, Bool.false_eq_true]
          rw [evalTerm]; dsimp only
          simp
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil]
          rw [evalTerm]; dsimp only
          simp
      rw [hstep1]; dsimp only
      have hm1 : min (9 * vc'.length + extra + 4) (9 * vc'.length + extra + 8) =
          (9 * vc'.length + extra + 3) + 1 := by omega
      rw [hm1]
      have hstep2 : evalTerm A ((9 * vc'.length + extra + 3) + 1)
          (a1 :: blockQuery y k :: (b :: vc') :: [y, x, w_orig])
          (.consBit false (.var 1)) =
          some (blockQuery y (k + 1), [], 9 * vc'.length + extra + 2) := by
        rw [evalTerm, evalTerm]; dsimp only
        simp [blockQuery, List.replicate_succ]
      rw [hstep2]; dsimp only
      have hm2 : min (9 * vc'.length + extra + 2) (9 * vc'.length + extra + 3 + 1) =
          9 * vc'.length + (extra + 2) := by omega
      rw [hm2]
      cases hA : A (wordToNat (blockQuery y k)) with
      | true =>
        simp only [↓reduceIte]
        obtain ⟨tr, rem, hrec⟩ := ih (k + 1) [] _ (extra + 2) (Or.inr rfl)
        refine ⟨tr, rem, ?_⟩
        rw [hrec]
        have hno : ¬ (∀ j < vc'.length + 1, A (wordToNat (blockQuery y (k + j))) = false) := by
          intro hall; have h0 := hall 0 (Nat.succ_pos _); simp [hA] at h0
        simp [hno]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨tr, rem, hrec⟩ := ih (k + 1) a1 _ (extra + 2) ha1
        refine ⟨tr, rem, ?_⟩
        rw [hrec]
        congr 1; congr 1
        have hiff : (∀ j < vc'.length, A (wordToNat (blockQuery y (k + 1 + j))) = false) ↔
            (∀ j < vc'.length + 1, A (wordToNat (blockQuery y (k + j))) = false) := by
          constructor
          · intro h j hj
            cases j with
            | zero => simpa using hA
            | succ j => rw [show k + (j + 1) = k + 1 + j by omega]; exact h j (by omega)
          · intro h j hj
            rw [show k + 1 + j = k + (j + 1) by omega]; exact h (j + 1) (by omega)
        simp [hiff]
  have hver_eval : ∀ (w : Word), w.length = x.length + 2 →
      (npBlockProg.verify A x w = true ↔
        x = List.replicate x.length true ∧ allZeroBlock A w.tail.tail) := by
    intro w hw
    have hy_len : w.tail.tail.length = x.length := by
      cases w with
      | nil => simp at hw
      | cons _ w1 => cases w1 with | nil => simp at hw | cons _ y => simp at hw ⊢; omega
    obtain ⟨trT, remT, hT⟩ := eval_isAllTrueTerm A x [w]
    have hrunT := evalTerm_mono_fuel hT (npBlockProg.fuel x.length - 1 - (9 * x.length + 6))
    have hfuel_split : npBlockProg.fuel x.length =
        (9 * x.length + 6 + (npBlockProg.fuel x.length - 1 - (9 * x.length + 6))) + 1 := by omega
    unfold NPOracleProg.verify
    rw [hfuel_split]
    have hv_eq : npBlockProg.verifier = npBlockVerifier := rfl
    rw [hv_eq]
    unfold npBlockVerifier
    rw [evalTerm, hrunT]; dsimp only
    have hremT' := evalTerm_rem_le hrunT
    rw [Nat.min_eq_left hremT']
    by_cases hx : x = List.replicate x.length true
    · have hite : (if x = List.replicate x.length true then [true] else ([] : Word)) = [true] := by
        split_ifs
        rfl
      rw [hite]
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
      set F := remT + (npBlockProg.fuel x.length - 1 - (9 * x.length + 6))
      have hF_ge : 9 * x.length + 12 ≤ F := by omega
      obtain ⟨extra, hF⟩ : ∃ extra, F = (9 * x.length + extra) + 9 := ⟨F - 9 * x.length - 9, by omega⟩
      have hlet : evalTerm A F [x, w]
          (.letIn (.tailWord (.tailWord (.var 1)))
            (.iter2 (.var 1) (.constWord [true]) (.consBit true (.var 0))
              (.ite (.query (.var 1)) (.constWord []) (.var 0))
              (.consBit false (.var 1)))) =
          (evalIter2 A (9 * x.length + extra) [w.tail.tail, x, w]
            (.ite (.query (.var 1)) (.constWord []) (.var 0))
            (.consBit false (.var 1)) x [true] (blockQuery w.tail.tail 0) []).map
            (fun r => (r.1, r.2.1, min r.2.2 (9 * x.length + extra + 5))) := by
        rw [hF]
        rw [evalTerm, evalTerm, evalTerm, evalTerm]; dsimp only
        have hm1 : min (9 * x.length + extra + 5) (9 * x.length + extra + 6) =
            9 * x.length + extra + 5 := by omega
        have hm2 : min (9 * x.length + extra + 5) (9 * x.length + extra + 7) =
            9 * x.length + extra + 5 := by omega
        have hm3 : min (9 * x.length + extra + 5) (9 * x.length + extra + 8) =
            (9 * x.length + extra + 4) + 1 := by omega
        rw [hm1, hm2, hm3]
        rw [evalTerm, evalTerm]; dsimp only
        have hm4 : min (9 * x.length + extra + 3) (9 * x.length + extra + 4) =
            (9 * x.length + extra + 2) + 1 := by omega
        rw [hm4]; rw [evalTerm]; dsimp only
        have hm5 : min (9 * x.length + extra + 2) (9 * x.length + extra + 2 + 1) =
            (9 * x.length + extra + 1) + 1 := by omega
        rw [hm5]; rw [evalTerm, evalTerm]; dsimp only
        have hm6 : min (9 * x.length + extra) (9 * x.length + extra + 1) =
            9 * x.length + extra := by omega
        have hm7 : min (9 * x.length + extra) (9 * x.length + extra + 1 + 1) =
            9 * x.length + extra := by omega
        rw [hm6, hm7]
        simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
          Option.getD_some, blockQuery, List.replicate_zero, List.nil_append, List.append_nil]
        cases evalIter2 A (9 * x.length + extra) [w.tail.tail, x, w]
            (.ite (.query (.var 1)) (.constWord []) (.var 0))
            (.consBit false (.var 1)) x [true] (true :: w.tail.tail) [] <;> rfl
      rw [hlet]
      obtain ⟨trL, remL, hL⟩ := hcheck_loop w w.tail.tail x 0 [true] [] extra (Or.inl rfl)
      rw [hL]
      dsimp only [Option.map_some]
      have hall_iff : (∀ j < x.length, A (wordToNat (blockQuery w.tail.tail (0 + j))) = false) ↔
          allZeroBlock A w.tail.tail := by
        unfold allZeroBlock; rw [hy_len]; simp
      by_cases hAz : allZeroBlock A w.tail.tail
      · have h1 : [true] = [true] ∧
            ∀ j < x.length, A (wordToNat (blockQuery w.tail.tail (0 + j))) = false :=
          ⟨rfl, hall_iff.mpr hAz⟩
        have hite2 : (if [true] = [true] ∧
            ∀ j < x.length, A (wordToNat (blockQuery w.tail.tail (0 + j))) = false
            then [true] else ([] : Word)) = [true] := by
          split_ifs; rfl
        rw [hite2]
        exact ⟨fun _ => ⟨hx, hAz⟩, fun _ => rfl⟩
      · have h1 : ¬ ([true] = [true] ∧
            ∀ j < x.length, A (wordToNat (blockQuery w.tail.tail (0 + j))) = false) :=
          fun hc => hAz (hall_iff.mp hc.2)
        have hite2 : (if [true] = [true] ∧
            ∀ j < x.length, A (wordToNat (blockQuery w.tail.tail (0 + j))) = false
            then [true] else ([] : Word)) = [] := by
          split_ifs; rfl
        rw [hite2]
        exact ⟨fun h => (by cases h), fun h => False.elim (hAz h.2)⟩
    · have hite : (if x = List.replicate x.length true then [true] else ([] : Word)) = [] := by
        split_ifs
        rfl
      rw [hite]
      simp only [List.isEmpty_nil, ↓reduceIte]
      obtain ⟨k, hk⟩ : ∃ k, remT + (npBlockProg.fuel x.length - 1 - (9 * x.length + 6)) = k + 1 :=
        ⟨remT + (npBlockProg.fuel x.length - 1 - (9 * x.length + 6)) - 1, by omega⟩
      rw [hk]
      rw [evalTerm]; dsimp only
      simp [hx]
  constructor
  · rintro ⟨w, hw, hver⟩
    have hw' : w.length = x.length + 2 := by rwa [hwit] at hw
    obtain ⟨hx, hall⟩ := (hver_eval w hw').mp hver
    refine ⟨hx, w.tail.tail, ?_, hall⟩
    cases w with
    | nil => simp at hw'
    | cons _ w1 => cases w1 with | nil => simp at hw' | cons _ y => simp at hw' ⊢; omega
  · rintro ⟨hx, y, hy, hall⟩
    refine ⟨false :: false :: y, ?_, ?_⟩
    · simp [hwit, hy]
    · exact (hver_eval (false :: false :: y) (by simp [hy])).mpr ⟨hx, hall⟩

/-- Unconditional `co-NP^A` membership of `coL_block(A)`. -/
theorem coL_block_in_CoNP (A : Oracle) : InCoNP A (coL_block A) := by
  unfold InCoNP coL_block
  obtain ⟨N, hN⟩ := L_block_in_NP A
  refine ⟨N, fun x => ?_⟩
  rw [hN x]
  exact Classical.not_not.symm

end PNP.BG81RandomOracleMeasureCore
