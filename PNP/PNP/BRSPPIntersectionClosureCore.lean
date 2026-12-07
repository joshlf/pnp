/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BRSNewmanRationalSignCore
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Gap Functions, `PP`, and the Beigel–Reingold–Spielman Closure Theorems

This module contains the counting half of the theorem of Beigel, Reingold, and Spielman that
`PP` is closed under intersection (R. Beigel, N. Reingold, D. Spielman, *PP is closed under
intersection*, J. Comput. System Sci. 50(2):191–202, 1995, doi:10.1006/jcss.1995.1017). The
arithmetic half (Newman's rational sign approximation and the sign combiner `brsH`) is in
`PNP.BRSNewmanRationalSignCore`.

1. **Witness tables (`Section 1`).** A `CountTable` is a finite witness set `Fin N` with an
   acceptance bit per witness; its `count` is the number of accepting witnesses. A `GapTable`
   is a pair of count tables, and its `gap` is the difference of the two counts. Tables are
   closed under constants, addition, negation, and multiplication, with the witness-set size
   tracked by `BitsLE G b` (both halves have at most `2^b` witnesses). Every combinator comes
   with an exact gap identity and an explicit bit bound.
2. **Polynomial evaluation (`Section 2`).** Powers, finite products and sums, univariate
   integer polynomials (`polyEvalG`), multivariate integer polynomials (`mvEvalG`), Newman's
   product (`newmanG`), and the combiner (`brsG`, with `gap = brsH` of the input gaps). The bit
   bound of `brsG` is `brsBits k t d ω β = ω + k (d (t (β + d + 2) + 1) + 2) + k + 2`,
   polynomial in the number `k` of inputs, the exponent `t`, the scale `d`, the weight size
   `ω`, and the input bit size `β`.
3. **`PP` (`Section 3`).** A predicate `L` on inputs is `PPWith L b` when some family of gap
   tables with `BitsLE (b x)` has `L x ↔ 0 < gap x`. The strict-majority form is equivalent
   (`ppWith_majority_form`, `ppWith_of_majority`): `L x` holds exactly when more than half of
   `2^(b x + 1)` witnesses accept.
4. **Closure (`Section 4`).** Doubling and subtracting one (`2 g - 1`) removes zero gaps.
   The combiner then gives the main theorem `pp_threshold`: any nondegenerate integer-weighted
   threshold of finitely many `PP` predicates is in `PP`. The corollaries are intersection
   (`pp_inter`), union (`pp_union`), complement (`pp_compl`), `k`-fold intersection and union
   (`pp_and_k`, `pp_or_k`), majority (`pp_maj_k`), and arbitrary Boolean combinations of `k`
   queries (`pp_boolean_combination`, a fixed-arity truth-table closure).

## Scope

Tables are attached to inputs by an arbitrary function `α → GapTable`, so the model records
witness-set sizes (the analogue of witness length) but not the running time of the verifier.
Every construction is an explicit combinator applied to the given tables, so a uniform
polynomial-time verifier for the inputs yields a uniform verifier for the output, but that
uniformity statement is not formalized here. The number `k` of combined predicates is fixed by
the index type; the bit bounds are polynomial in `k`, so they also cover `k = O(log n)` or
`k = poly(n)` when stated per input length, but such families are not formalized.

All results use only Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace PNP.BRSPPIntersectionClosureCore

open Finset PNP.BRSNewmanRationalSignCore

/-! ## Section 1: Witness Tables -/

/-- A finite witness table: `N` witnesses, each accepting or rejecting. -/
structure CountTable where
  -- Number of witnesses.
  N : ℕ
  -- Acceptance bit of each witness.
  acc : Fin N → Bool

namespace CountTable

/-- Number of accepting witnesses. -/
def count (T : CountTable) : ℕ :=
  ∑ i, (T.acc i).toNat

/-- The table with `c` witnesses, all accepting. -/
def const (c : ℕ) : CountTable :=
  ⟨c, fun _ => true⟩

/-- The table with `c` witnesses, all rejecting. -/
def reject (c : ℕ) : CountTable :=
  ⟨c, fun _ => false⟩

/-- Disjoint union of witness sets. -/
def add (T U : CountTable) : CountTable :=
  ⟨T.N + U.N, Fin.append T.acc U.acc⟩

/-- Product of witness sets: a pair accepts when both halves accept. -/
def mul (T U : CountTable) : CountTable :=
  ⟨T.N * U.N, fun i => T.acc (finProdFinEquiv.symm i).1 && U.acc (finProdFinEquiv.symm i).2⟩

/-- Flip every acceptance bit. -/
def compl (T : CountTable) : CountTable :=
  ⟨T.N, fun i => !T.acc i⟩

/-- Count of a constant table. -/
@[simp] theorem count_const (c : ℕ) : (const c).count = c := by
  show ∑ _i : Fin c, (true).toNat = c
  simp

/-- Count of a rejecting table. -/
@[simp] theorem count_reject (c : ℕ) : (reject c).count = 0 := by
  simp [count, reject]

/-- Count of a disjoint union. -/
@[simp] theorem count_add (T U : CountTable) : (T.add U).count = T.count + U.count := by
  show ∑ i : Fin (T.N + U.N), (Fin.append T.acc U.acc i).toNat = _
  rw [Fin.sum_univ_add]
  simp [count]

/-- `Bool.toNat` turns conjunction into multiplication. -/
theorem toNat_and (a b : Bool) : (a && b).toNat = a.toNat * b.toNat := by
  cases a <;> cases b <;> rfl

/-- Count of a product. -/
@[simp] theorem count_mul (T U : CountTable) : (T.mul U).count = T.count * U.count := by
  show ∑ i : Fin (T.N * U.N),
    (T.acc (finProdFinEquiv.symm i).1 && U.acc (finProdFinEquiv.symm i).2).toNat = _
  rw [← finProdFinEquiv.sum_comp]
  simp only [Equiv.symm_apply_apply, toNat_and]
  rw [Fintype.sum_prod_type]
  simp only [count, sum_mul_sum]

/-- The count never exceeds the number of witnesses. -/
theorem count_le (T : CountTable) : T.count ≤ T.N := by
  unfold count
  calc ∑ i, (T.acc i).toNat ≤ ∑ _i : Fin T.N, 1 := sum_le_sum fun i _ => Bool.toNat_le _
    _ = T.N := by simp

/-- Count of the complement. -/
theorem count_compl (T : CountTable) : T.compl.count + T.count = T.N := by
  show ∑ i : Fin T.N, (!T.acc i).toNat + ∑ i, (T.acc i).toNat = T.N
  rw [← sum_add_distrib]
  have : ∀ i, (!T.acc i).toNat + (T.acc i).toNat = 1 := fun i => by cases T.acc i <;> rfl
  simp [this]

end CountTable

/-- A gap table: the gap is the difference of the counts of two witness tables. -/
structure GapTable where
  -- Witnesses counted positively.
  pos : CountTable
  -- Witnesses counted negatively.
  neg : CountTable

namespace GapTable

/-- The gap `#pos - #neg`. -/
def gap (G : GapTable) : ℤ :=
  (G.pos.count : ℤ) - G.neg.count

/-- Both witness sets have at most `2^b` elements. -/
def BitsLE (G : GapTable) (b : ℕ) : Prop :=
  G.pos.N ≤ 2 ^ b ∧ G.neg.N ≤ 2 ^ b

/-- The constant gap `c`. -/
def const (c : ℤ) : GapTable :=
  ⟨CountTable.const c.toNat, CountTable.const (-c).toNat⟩

/-- Sum of gaps. -/
def add (G H : GapTable) : GapTable :=
  ⟨G.pos.add H.pos, G.neg.add H.neg⟩

/-- Negated gap. -/
def negG (G : GapTable) : GapTable :=
  ⟨G.neg, G.pos⟩

/-- Difference of gaps. -/
def sub (G H : GapTable) : GapTable :=
  G.add H.negG

/-- Product of gaps: `(p - n)(p' - n') = (p p' + n n') - (p n' + n p')`. -/
def mul (G H : GapTable) : GapTable :=
  ⟨(G.pos.mul H.pos).add (G.neg.mul H.neg), (G.pos.mul H.neg).add (G.neg.mul H.pos)⟩

/-- Gap of a constant. -/
@[simp] theorem gap_const (c : ℤ) : (const c).gap = c := by
  simp [gap, const]

/-- Gap of a sum. -/
@[simp] theorem gap_add (G H : GapTable) : (G.add H).gap = G.gap + H.gap := by
  simp [gap, add]; ring

/-- Gap of a negation. -/
@[simp] theorem gap_negG (G : GapTable) : G.negG.gap = -G.gap := by
  simp [gap, negG]

/-- Gap of a difference. -/
@[simp] theorem gap_sub (G H : GapTable) : (G.sub H).gap = G.gap - H.gap := by
  simp [sub]; ring

/-- Gap of a product. -/
@[simp] theorem gap_mul (G H : GapTable) : (G.mul H).gap = G.gap * H.gap := by
  simp [gap, mul]; ring

/-- Bit bounds are monotone. -/
theorem BitsLE.mono {G : GapTable} {b c : ℕ} (h : G.BitsLE b) (hbc : b ≤ c) : G.BitsLE c :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by norm_num) hbc),
    h.2.trans (Nat.pow_le_pow_right (by norm_num) hbc)⟩

/-- A gap is bounded by the witness-set size: `|gap| ≤ 2^b`. -/
theorem abs_gap_le {G : GapTable} {b : ℕ} (h : G.BitsLE b) : |G.gap| ≤ 2 ^ b := by
  have h1 := G.pos.count_le
  have h2 := G.neg.count_le
  have h1' : (G.pos.count : ℤ) ≤ 2 ^ b := by exact_mod_cast h1.trans h.1
  have h2' : (G.neg.count : ℤ) ≤ 2 ^ b := by exact_mod_cast h2.trans h.2
  have h3 : (0 : ℤ) ≤ G.pos.count := by positivity
  have h4 : (0 : ℤ) ≤ G.neg.count := by positivity
  rw [gap, abs_le]
  constructor <;> linarith

/-- Bit bound of a constant. -/
theorem bits_const {c : ℤ} {b : ℕ} (h : |c| ≤ 2 ^ b) : (const c).BitsLE b := by
  have h' := abs_le.1 h
  have hp : (0 : ℤ) < 2 ^ b := by positivity
  constructor <;> simp only [const, CountTable.const] <;> zify <;>
    [rw [Int.toNat_of_nonneg_of_le]; rw [Int.toNat_of_nonneg_of_le]] <;> omega

/-- Bit bound of a sum: one extra bit. -/
theorem bits_add {G H : GapTable} {b c : ℕ} (hG : G.BitsLE b) (hH : H.BitsLE c) :
    (G.add H).BitsLE (max b c + 1) := by
  have e1 : 2 ^ b ≤ 2 ^ max b c := Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
  have e2 : 2 ^ c ≤ 2 ^ max b c := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
  have : 2 ^ (max b c + 1) = 2 * 2 ^ max b c := by ring
  obtain ⟨h1, h2⟩ := hG
  obtain ⟨h3, h4⟩ := hH
  constructor <;> simp only [add, CountTable.add] <;> omega

/-- Bit bound of a negation. -/
theorem bits_neg {G : GapTable} {b : ℕ} (hG : G.BitsLE b) : G.negG.BitsLE b :=
  ⟨hG.2, hG.1⟩

/-- Bit bound of a difference. -/
theorem bits_sub {G H : GapTable} {b c : ℕ} (hG : G.BitsLE b) (hH : H.BitsLE c) :
    (G.sub H).BitsLE (max b c + 1) :=
  bits_add hG (bits_neg hH)

/-- Bit bound of a product: the bits add, plus one. -/
theorem bits_mul {G H : GapTable} {b c : ℕ} (hG : G.BitsLE b) (hH : H.BitsLE c) :
    (G.mul H).BitsLE (b + c + 1) := by
  have hpp : G.pos.N * H.pos.N ≤ 2 ^ b * 2 ^ c := Nat.mul_le_mul hG.1 hH.1
  have hnn : G.neg.N * H.neg.N ≤ 2 ^ b * 2 ^ c := Nat.mul_le_mul hG.2 hH.2
  have hpn : G.pos.N * H.neg.N ≤ 2 ^ b * 2 ^ c := Nat.mul_le_mul hG.1 hH.2
  have hnp : G.neg.N * H.pos.N ≤ 2 ^ b * 2 ^ c := Nat.mul_le_mul hG.2 hH.1
  have : 2 ^ (b + c + 1) = 2 * (2 ^ b * 2 ^ c) := by ring
  constructor <;> simp only [mul, CountTable.add, CountTable.mul] <;> omega

/-! ## Section 2: Polynomial Evaluation on Gap Tables -/

/-- `t`-th power of a gap table. -/
def pow (G : GapTable) : ℕ → GapTable
  | 0 => const 1
  | t + 1 => (G.pow t).mul G

/-- Gap of a power. -/
@[simp] theorem gap_pow (G : GapTable) (t : ℕ) : (G.pow t).gap = G.gap ^ t := by
  induction t with
  | zero => simp [pow]
  | succ t ih => simp [pow, ih, pow_succ]

/-- Bit bound of a power: `t (b + 1)`. -/
theorem bits_pow {G : GapTable} {b : ℕ} (hG : G.BitsLE b) (t : ℕ) :
    (G.pow t).BitsLE (t * (b + 1)) := by
  induction t with
  | zero => exact bits_const (by simp)
  | succ t ih =>
    refine (bits_mul ih hG).mono (le_of_eq ?_)
    ring

/-- Product of a list of gap tables. -/
def listProd : List GapTable → GapTable
  | [] => const 1
  | G :: l => G.mul (listProd l)

/-- Sum of a list of gap tables. -/
def listSum : List GapTable → GapTable
  | [] => const 0
  | G :: l => G.add (listSum l)

/-- Gap of a list product. -/
theorem gap_listProd (l : List GapTable) : (listProd l).gap = (l.map gap).prod := by
  induction l with
  | nil => simp [listProd]
  | cons G l ih => simp [listProd, ih]

/-- Gap of a list sum. -/
theorem gap_listSum (l : List GapTable) : (listSum l).gap = (l.map gap).sum := by
  induction l with
  | nil => simp [listSum]
  | cons G l ih => simp [listSum, ih]

/-- Bit bound of a list product: `length · (γ + 1)`. -/
theorem bits_listProd (l : List GapTable) (γ : ℕ) (h : ∀ G ∈ l, G.BitsLE γ) :
    (listProd l).BitsLE (l.length * (γ + 1)) := by
  induction l with
  | nil => exact bits_const (by simp)
  | cons G l ih =>
    have hG := h G List.mem_cons_self
    have hl := ih fun H hH => h H (List.mem_cons_of_mem G hH)
    refine (bits_mul hG hl).mono (le_of_eq ?_)
    simp only [List.length_cons]
    ring

/-- Bit bound of a list sum: `γ + length`. -/
theorem bits_listSum (l : List GapTable) (γ : ℕ) (h : ∀ G ∈ l, G.BitsLE γ) :
    (listSum l).BitsLE (γ + l.length) := by
  induction l with
  | nil => exact bits_const (by simp)
  | cons G l ih =>
    have hG := h G List.mem_cons_self
    have hl := ih fun H hH => h H (List.mem_cons_of_mem G hH)
    refine (bits_add hG hl).mono ?_
    simp only [List.length_cons]
    omega

/-- Product over a finite index type. -/
noncomputable def fprod {ι : Type*} [Fintype ι] (f : ι → GapTable) : GapTable :=
  listProd ((univ : Finset ι).toList.map f)

/-- Sum over a finite index type. -/
noncomputable def fsum {ι : Type*} [Fintype ι] (f : ι → GapTable) : GapTable :=
  listSum ((univ : Finset ι).toList.map f)

/-- Gap of a finite product. -/
@[simp] theorem gap_fprod {ι : Type*} [Fintype ι] (f : ι → GapTable) :
    (fprod f).gap = ∏ i, (f i).gap := by
  rw [fprod, gap_listProd, List.map_map, prod_map_toList]
  rfl

/-- Gap of a finite sum. -/
@[simp] theorem gap_fsum {ι : Type*} [Fintype ι] (f : ι → GapTable) :
    (fsum f).gap = ∑ i, (f i).gap := by
  rw [fsum, gap_listSum, List.map_map, sum_map_toList]
  rfl

/-- Bit bound of a finite product: `card ι · (γ + 1)`. -/
theorem bits_fprod {ι : Type*} [Fintype ι] (f : ι → GapTable) (γ : ℕ)
    (h : ∀ i, (f i).BitsLE γ) : (fprod f).BitsLE (Fintype.card ι * (γ + 1)) := by
  have := bits_listProd ((univ : Finset ι).toList.map f) γ (by simp [h])
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at this
  exact this

/-- Bit bound of a finite sum: `γ + card ι`. -/
theorem bits_fsum {ι : Type*} [Fintype ι] (f : ι → GapTable) (γ : ℕ)
    (h : ∀ i, (f i).BitsLE γ) : (fsum f).BitsLE (γ + Fintype.card ι) := by
  have := bits_listSum ((univ : Finset ι).toList.map f) γ (by simp [h])
  simp only [List.length_map, Finset.length_toList, Finset.card_univ] at this
  exact this

/-- Evaluation of a univariate integer polynomial on a gap table. -/
noncomputable def polyEvalG (p : Polynomial ℤ) (G : GapTable) : GapTable :=
  fsum fun i : Fin (p.natDegree + 1) => (const (p.coeff i)).mul (G.pow i)

/-- **Closure under univariate polynomials.** The gap of `polyEvalG p G` is `p(gap G)`. -/
@[simp] theorem gap_polyEvalG (p : Polynomial ℤ) (G : GapTable) :
    (polyEvalG p G).gap = p.eval G.gap := by
  rw [polyEvalG, gap_fsum, Polynomial.eval_eq_sum_range]
  simp only [gap_mul, gap_const, gap_pow]
  exact Fin.sum_univ_eq_sum_range (fun i => p.coeff i * G.gap ^ i) _

/-- Bit bound for `polyEvalG`: with coefficients bounded by `2^ω` and input bits `b`, the
output uses at most `ω + D (b + 1) + 1 + (D + 1)` bits, where `D` is the degree. -/
theorem bits_polyEvalG (p : Polynomial ℤ) {G : GapTable} {b ω : ℕ} (hG : G.BitsLE b)
    (hc : ∀ i, |p.coeff i| ≤ 2 ^ ω) :
    (polyEvalG p G).BitsLE (ω + p.natDegree * (b + 1) + 1 + (p.natDegree + 1)) := by
  have := bits_fsum (fun i : Fin (p.natDegree + 1) => (const (p.coeff i)).mul (G.pow i))
    (ω + p.natDegree * (b + 1) + 1) fun i => by
      refine (bits_mul (bits_const (hc i)) (bits_pow hG i)).mono ?_
      have : (i : ℕ) * (b + 1) ≤ p.natDegree * (b + 1) :=
        Nat.mul_le_mul (Nat.lt_succ_iff.1 i.2) le_rfl
      omega
  simp only [Fintype.card_fin] at this
  exact this

/-- Evaluation of a multivariate integer polynomial in `k` variables on `k` gap tables: the
sum over the support of `coeff s · ∏ᵢ gᵢ^(s i)`. -/
noncomputable def mvEvalG {k : ℕ} (p : MvPolynomial (Fin k) ℤ) (G : Fin k → GapTable) :
    GapTable :=
  fsum fun s : p.support => (const (p.coeff s)).mul (fprod fun i => (G i).pow (s.1 i))

/-- **Closure under multivariate polynomials.** The gap of `mvEvalG p G` is `p` evaluated at
the input gaps. -/
@[simp] theorem gap_mvEvalG {k : ℕ} (p : MvPolynomial (Fin k) ℤ) (G : Fin k → GapTable) :
    (mvEvalG p G).gap = MvPolynomial.eval (fun i => (G i).gap) p := by
  rw [mvEvalG, gap_fsum, MvPolynomial.eval_eq']
  simp only [gap_mul, gap_const, gap_fprod, gap_pow]
  rw [Finset.sum_coe_sort p.support (fun s => p.coeff s * ∏ i, (G i).gap ^ s i)]

/-- Bit bound for `mvEvalG`: with coefficients bounded by `2^ω`, every exponent at most `D`,
and input bits `b`, the output uses at most `ω + k (D (b + 1) + 1) + 1 + #support` bits. -/
theorem bits_mvEvalG {k : ℕ} (p : MvPolynomial (Fin k) ℤ) {G : Fin k → GapTable} {b ω D : ℕ}
    (hG : ∀ i, (G i).BitsLE b) (hc : ∀ s, |p.coeff s| ≤ 2 ^ ω)
    (hD : ∀ s ∈ p.support, ∀ i, s i ≤ D) :
    (mvEvalG p G).BitsLE (ω + k * (D * (b + 1) + 1) + 1 + p.support.card) := by
  have := bits_fsum (fun s : p.support => (const (p.coeff s)).mul
    (fprod fun i => (G i).pow (s.1 i))) (ω + k * (D * (b + 1) + 1) + 1) fun s => by
      refine (bits_mul (bits_const (hc s)) (bits_fprod _ (D * (b + 1)) fun i => ?_)).mono ?_
      · exact (bits_pow (hG i) _).mono (Nat.mul_le_mul (hD s s.2 i) le_rfl)
      · simp
  simp only [Fintype.card_coe] at this
  exact this

/-- Newman's product on a gap table: `∏_{k < d} (g + 2^k)^t`. -/
noncomputable def newmanG (t d : ℕ) (G : GapTable) : GapTable :=
  fprod fun k : Fin d => (G.add (const (2 ^ (k : ℕ)))).pow t

/-- Gap of `newmanG`. -/
@[simp] theorem gap_newmanG (t d : ℕ) (G : GapTable) :
    (newmanG t d G).gap = newmanP t d G.gap := by
  rw [newmanG, gap_fprod, newmanP]
  simp only [gap_pow, gap_add, gap_const]
  exact Fin.prod_univ_eq_prod_range (fun k => (G.gap + 2 ^ k) ^ t) d

/-- Bit bound for `newmanG`: `d (t (β + d + 2) + 1)`. -/
theorem bits_newmanG (t d : ℕ) {G : GapTable} {β : ℕ} (hG : G.BitsLE β) :
    (newmanG t d G).BitsLE (d * (t * (β + d + 2) + 1)) := by
  have := bits_fprod (fun k : Fin d => (G.add (const (2 ^ (k : ℕ)))).pow t) (t * (β + d + 2))
    fun k => by
      have hc : (const (2 ^ (k : ℕ))).BitsLE d := by
        refine bits_const ?_
        rw [abs_of_pos (by positivity)]
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) k.2.le
      refine (bits_pow ((bits_add hG hc).mono ?_) t).mono le_rfl
      omega
  simp only [Fintype.card_fin] at this
  exact this

/-- The odd part `p(g) - p(-g)` on a gap table. -/
noncomputable def brsAG (t d : ℕ) (G : GapTable) : GapTable :=
  (newmanG t d G).sub (newmanG t d G.negG)

/-- The even part `p(g) + p(-g)` on a gap table. -/
noncomputable def brsBG (t d : ℕ) (G : GapTable) : GapTable :=
  (newmanG t d G).add (newmanG t d G.negG)

/-- Gap of `brsAG`. -/
@[simp] theorem gap_brsAG (t d : ℕ) (G : GapTable) : (brsAG t d G).gap = brsA t d G.gap := by
  simp [brsAG, brsA]

/-- Gap of `brsBG`. -/
@[simp] theorem gap_brsBG (t d : ℕ) (G : GapTable) : (brsBG t d G).gap = brsB t d G.gap := by
  simp [brsBG, brsB]

/-- The combiner on gap tables. -/
noncomputable def brsG {ι : Type*} [Fintype ι] [DecidableEq ι] (t d : ℕ) (w : ι → ℤ) (θ : ℤ)
    (G : ι → GapTable) : GapTable :=
  (fsum fun i => (const (w i)).mul
      (fprod fun j => if j = i then brsAG t d (G j) else brsBG t d (G j))).sub
    ((const θ).mul (fprod fun j => brsBG t d (G j)))

/-- **Gap of the combiner.** `gap (brsG t d w θ G) = brsH t d w θ (gap ∘ G)`. -/
@[simp] theorem gap_brsG {ι : Type*} [Fintype ι] [DecidableEq ι] (t d : ℕ) (w : ι → ℤ)
    (θ : ℤ) (G : ι → GapTable) : (brsG t d w θ G).gap = brsH t d w θ fun i => (G i).gap := by
  simp only [brsG, brsH, gap_sub, gap_fsum, gap_mul, gap_const, gap_fprod, apply_ite gap,
    gap_brsAG, gap_brsBG, Int.cast_id]

/-- The explicit bit bound of the combiner. -/
def brsBits (k t d ω β : ℕ) : ℕ :=
  ω + k * (d * (t * (β + d + 2) + 1) + 2) + k + 2

/-- **Bit bound of the combiner.** With `k = card ι` inputs of `β` bits and weights bounded
by `2^ω`, `brsG t d w θ G` uses at most `brsBits k t d ω β` bits. -/
theorem bits_brsG {ι : Type*} [Fintype ι] [DecidableEq ι] (t d : ℕ) (w : ι → ℤ) (θ : ℤ)
    (G : ι → GapTable) {β ω : ℕ} (hG : ∀ i, (G i).BitsLE β) (hw : ∀ i, |w i| ≤ 2 ^ ω)
    (hθ : |θ| ≤ 2 ^ ω) : (brsG t d w θ G).BitsLE (brsBits (Fintype.card ι) t d ω β) := by
  set π := d * (t * (β + d + 2) + 1)
  have hA : ∀ j, (brsAG t d (G j)).BitsLE (π + 1) := fun j =>
    (bits_sub (bits_newmanG t d (hG j)) (bits_newmanG t d (bits_neg (hG j)))).mono
      (by simp [π])
  have hB : ∀ j, (brsBG t d (G j)).BitsLE (π + 1) := fun j =>
    (bits_add (bits_newmanG t d (hG j)) (bits_newmanG t d (bits_neg (hG j)))).mono
      (by simp [π])
  have hP : ∀ i, (fprod fun j => if j = i then brsAG t d (G j) else brsBG t d (G j)).BitsLE
      (Fintype.card ι * (π + 2)) := fun i =>
    bits_fprod _ (π + 1) fun j => by split_ifs; exacts [hA j, hB j]
  have hS := bits_fsum (fun i => (const (w i)).mul
      (fprod fun j => if j = i then brsAG t d (G j) else brsBG t d (G j)))
    (ω + Fintype.card ι * (π + 2) + 1) fun i => bits_mul (bits_const (hw i)) (hP i)
  have hT := bits_mul (bits_const hθ) (bits_fprod (fun j => brsBG t d (G j)) (π + 1) hB)
  refine (bits_sub hS hT).mono ?_
  have e1 : brsBits (Fintype.card ι) t d ω β = ω + Fintype.card ι * (π + 2) + Fintype.card ι + 2 :=
    rfl
  have e2 : Fintype.card ι * (π + 1 + 1) = Fintype.card ι * (π + 2) := by ring
  rw [e1]
  omega

end GapTable

/-! ## Section 3: `PP` and Its Strict-Majority Form -/

open GapTable

/-- `L` is in `PP` with witness bits `b`: some family of gap tables with at most `2^(b x)`
witnesses on each side has `L x ↔ 0 < gap x`. -/
def PPWith {α : Type*} (L : α → Prop) (b : α → ℕ) : Prop :=
  ∃ G : α → GapTable, ∀ x, (G x).BitsLE (b x) ∧ (L x ↔ 0 < (G x).gap)

/-- `PPWith` is monotone in the bit bound. -/
theorem PPWith.mono {α : Type*} {L : α → Prop} {b c : α → ℕ} (h : PPWith L b)
    (hbc : ∀ x, b x ≤ c x) : PPWith L c := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun x => ⟨(hG x).1.mono (hbc x), (hG x).2⟩⟩

/-- `PPWith` respects pointwise equivalence of predicates. -/
theorem PPWith.congr {α : Type*} {L L' : α → Prop} {b : α → ℕ} (h : PPWith L b)
    (hL : ∀ x, L x ↔ L' x) : PPWith L' b := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, fun x => ⟨(hG x).1, (hL x).symm.trans (hG x).2⟩⟩

/-- The strict-majority table: blocks `[pos | complement of neg | 2^b - #neg accepting |
2^b - #pos rejecting]`, of total size `2^(b+1)` and acceptance count `gap + 2^b`. -/
def majTable (G : GapTable) (b : ℕ) : CountTable :=
  ((G.pos.add G.neg.compl).add (CountTable.const (2 ^ b - G.neg.N))).add
    (CountTable.reject (2 ^ b - G.pos.N))

/-- The strict-majority table has `2^(b+1)` witnesses. -/
theorem majTable_N (G : GapTable) {b : ℕ} (h : G.BitsLE b) : (majTable G b).N = 2 ^ (b + 1) := by
  simp only [majTable, CountTable.add, CountTable.compl, CountTable.const, CountTable.reject]
  have := h.1
  have := h.2
  rw [pow_succ]
  omega

/-- The strict-majority table accepts exactly `gap + 2^b` witnesses. -/
theorem majTable_count (G : GapTable) {b : ℕ} (h : G.BitsLE b) :
    ((majTable G b).count : ℤ) = G.gap + 2 ^ b := by
  have hc := G.neg.count_compl
  have hl := G.neg.count_le
  simp only [majTable, CountTable.count_add, CountTable.count_const, CountTable.count_reject]
  have := h.2
  rw [gap]
  push_cast
  have e : ((2 ^ b - G.neg.N : ℕ) : ℤ) = 2 ^ b - G.neg.N := by
    rw [Nat.cast_sub this]; push_cast; ring
  rw [e]
  have e2 : (G.neg.compl.count : ℤ) = G.neg.N - G.neg.count := by
    rw [← hc]; push_cast; ring
  rw [e2]
  ring

/-- **Strict-majority form of `PP`.** If `PPWith L b`, then there are acceptance predicates on
exactly `2^(b x + 1)` witnesses such that `L x` holds iff more than half of them accept. -/
theorem ppWith_majority_form {α : Type*} {L : α → Prop} {b : α → ℕ} (h : PPWith L b) :
    ∃ acc : (x : α) → Fin (2 ^ (b x + 1)) → Bool,
      ∀ x, (L x ↔ 2 ^ b x < ∑ i, (acc x i).toNat) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨fun x i => (majTable (G x) (b x)).acc (Fin.cast (majTable_N (G x) (hG x).1).symm i),
    fun x => ?_⟩
  have hsum : ∑ i, ((majTable (G x) (b x)).acc
      (Fin.cast (majTable_N (G x) (hG x).1).symm i)).toNat = (majTable (G x) (b x)).count :=
    Fin.sum_congr' (fun i => ((majTable (G x) (b x)).acc i).toNat) _
  rw [hsum, (hG x).2]
  have hc := majTable_count (G x) (hG x).1
  constructor
  · intro hpos
    have : ((2 ^ b x : ℕ) : ℤ) < (majTable (G x) (b x)).count := by push_cast; linarith
    exact_mod_cast this
  · intro hlt
    have : ((2 ^ b x : ℕ) : ℤ) < (majTable (G x) (b x)).count := by exact_mod_cast hlt
    push_cast at this
    linarith

/-- **Converse of the strict-majority form.** Acceptance predicates on `2^(m x + 1)` witnesses
with `L x ↔ 2^(m x) < #accepting` give `PPWith L (m + 1)`. -/
theorem ppWith_of_majority {α : Type*} {L : α → Prop} (m : α → ℕ)
    (acc : (x : α) → Fin (2 ^ (m x + 1)) → Bool)
    (h : ∀ x, L x ↔ 2 ^ m x < ∑ i, (acc x i).toNat) : PPWith L fun x => m x + 1 := by
  refine ⟨fun x => ⟨⟨2 ^ (m x + 1), acc x⟩, CountTable.const (2 ^ m x)⟩, fun x => ⟨?_, ?_⟩⟩
  · refine ⟨le_rfl, ?_⟩
    simp only [CountTable.const]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.le_succ _)
  · rw [h x, gap, CountTable.count_const]
    simp only [CountTable.count]
    constructor
    · intro hlt
      have : ((2 ^ m x : ℕ) : ℤ) < ((∑ i, (acc x i).toNat : ℕ) : ℤ) := by exact_mod_cast hlt
      push_cast at this ⊢
      linarith
    · intro hpos
      have : ((2 ^ m x : ℕ) : ℤ) < ((∑ i, (acc x i).toNat : ℕ) : ℤ) := by
        push_cast at hpos ⊢; linarith
      exact_mod_cast this

/-! ## Section 4: Closure Theorems -/

/-- The odd gap `2 g - 1`. -/
def oddG (G : GapTable) : GapTable :=
  (G.add G).add (const (-1))

/-- Gap of `oddG`. -/
@[simp] theorem gap_oddG (G : GapTable) : (oddG G).gap = 2 * G.gap - 1 := by
  simp [oddG]; ring

/-- Bit bound of `oddG`: two extra bits. -/
theorem bits_oddG {G : GapTable} {b : ℕ} (h : G.BitsLE b) : (oddG G).BitsLE (b + 2) :=
  (bits_add (bits_add h h) (bits_const (b := 0) (by simp))).mono (by simp)

/-- The odd gap is nonzero, has the sign of `g` (with `g ≤ 0` sent to negative), and
satisfies `|2 g - 1| < 2^(b+2)`. -/
theorem oddG_props {G : GapTable} {b : ℕ} (h : G.BitsLE b) :
    (oddG G).gap ≠ 0 ∧ |(oddG G).gap| < 2 ^ (b + 2) ∧
      ((oddG G).gap.sign = if 0 < G.gap then 1 else -1) := by
  have hg := abs_le.1 (abs_gap_le h)
  have hp : (1 : ℤ) ≤ 2 ^ b := one_le_pow₀ (by norm_num)
  have e : (2 : ℤ) ^ (b + 2) = 4 * 2 ^ b := by ring
  rw [gap_oddG]
  refine ⟨by omega, ?_, ?_⟩
  · rw [abs_lt, e]; constructor <;> linarith [hg.1, hg.2]
  · split_ifs with hpos
    · exact Int.sign_eq_one_of_pos (by omega)
    · exact Int.sign_eq_neg_one_of_neg (by omega)

/-- The `±1` encoding of a proposition. -/
noncomputable def pm (p : Prop) : ℤ := by
  classical exact if p then 1 else -1

/-- `pm` of a true proposition. -/
theorem pm_of {p : Prop} (h : p) : pm p = 1 := by
  classical simp [pm, h]

/-- `pm` of a false proposition. -/
theorem pm_of_not {p : Prop} (h : ¬ p) : pm p = -1 := by
  classical simp [pm, h]

/-- **Main closure theorem (Beigel–Reingold–Spielman).** Let `L i` be `PP` predicates with
witness bits `b`, let `w, θ` be integer weights bounded by `2^ω`, let `2 ∑ |w i| + 1 < 3^t`, and
suppose the threshold is never met with equality. Then the weighted threshold
`θ < ∑ w i · (±1 for L i)` is in `PP`, with witness bits
`brsBits k t (b + 2) ω (b + 2)` where `k = card ι`. -/
theorem pp_threshold {α ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → α → Prop)
    (b : α → ℕ) (hL : ∀ i, PPWith (L i) b) (w : ι → ℤ) (θ : ℤ) (t ω : ℕ)
    (ht : 2 * ∑ i, |w i| + 1 < 3 ^ t) (hw : ∀ i, |w i| ≤ 2 ^ ω) (hθ : |θ| ≤ 2 ^ ω)
    (hnd : ∀ x, ∑ i, w i * pm (L i x) ≠ θ) :
    PPWith (fun x => θ < ∑ i, w i * pm (L i x))
      (fun x => brsBits (Fintype.card ι) t (b x + 2) ω (b x + 2)) := by
  choose G hG using hL
  refine ⟨fun x => brsG t (b x + 2) w θ fun i => oddG (G i x), fun x => ⟨?_, ?_⟩⟩
  · exact bits_brsG _ _ _ _ _ (fun i => bits_oddG (hG i x).1) hw hθ
  · have hsign : ∀ i, (2 * (G i x).gap - 1).sign = pm (L i x) := by
      intro i
      have h := (oddG_props (hG i x).1).2.2
      rw [gap_oddG] at h
      rw [h]
      by_cases hLi : L i x
      · rw [pm_of hLi]; simp [(hG i x).2.1 hLi]
      · have : ¬ 0 < (G i x).gap := fun h => hLi ((hG i x).2.2 h)
        rw [pm_of_not hLi]; simp [this]
    have key := brsH_sign t (b x + 2) w θ (fun i => (oddG (G i x)).gap)
      (fun i => (oddG_props (hG i x).1).1) (fun i => (oddG_props (hG i x).1).2.1) ht
      (by simpa [hsign] using hnd x)
    rw [gap_brsG]
    simpa [hsign] using key.1.symm

/-- **`PP` is closed under complement.** -/
theorem pp_compl {α : Type*} {L : α → Prop} {b : α → ℕ} (h : PPWith L b) :
    PPWith (fun x => ¬ L x) fun x => b x + 2 := by
  obtain ⟨G, hG⟩ := h
  refine ⟨fun x => (const 1).sub ((G x).add (G x)), fun x => ⟨?_, ?_⟩⟩
  · exact (bits_sub (bits_const (b := 0) (by simp)) (bits_add (hG x).1 (hG x).1)).mono (by simp)
  · show ¬ L x ↔ 0 < ((const 1).sub ((G x).add (G x))).gap
    rw [(hG x).2]
    simp only [gap_sub, gap_const, gap_add]
    omega

/-- The constant-false predicate is in `PP` with zero witness bits. -/
theorem pp_false {α : Type*} : PPWith (fun _ : α => False) fun _ => 0 :=
  ⟨fun _ => const (-1), fun _ => ⟨bits_const (by simp), by simp⟩⟩

/-- The `±1` sum over `k` propositions is `k - ∑ (1 - pm)`, where each `1 - pm` is `0` or `2`. -/
theorem one_sub_pm_cases (p : Prop) : 1 - pm p = 0 ∨ 1 - pm p = 2 := by
  by_cases h : p
  · left; rw [pm_of h]; norm_num
  · right; rw [pm_of_not h]; norm_num

/-- If every proposition holds the `±1` sum is `k`; otherwise it is at most `k - 2`. -/
theorem sum_pm_and {ι : Type*} [Fintype ι] (P : ι → Prop) :
    ((∀ i, P i) → ∑ i, pm (P i) = Fintype.card ι) ∧
      (¬ (∀ i, P i) → ∑ i, pm (P i) ≤ Fintype.card ι - 2) := by
  have hsplit : ∑ i, pm (P i) = Fintype.card ι - ∑ i, (1 - pm (P i)) := by
    simp [sum_sub_distrib]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hsplit]
    simp [pm_of (h _)]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hnn : ∀ j ∈ (univ : Finset ι), 0 ≤ 1 - pm (P j) := fun j _ => by
      rcases one_sub_pm_cases (P j) with h | h <;> omega
    have := single_le_sum hnn (mem_univ i)
    rw [pm_of_not hi] at this
    rw [hsplit]
    linarith

/-- If some proposition holds the `±1` sum is at least `2 - k`; otherwise it is `-k`. -/
theorem sum_pm_or {ι : Type*} [Fintype ι] (P : ι → Prop) :
    ((∃ i, P i) → 2 - (Fintype.card ι : ℤ) ≤ ∑ i, pm (P i)) ∧
      (¬ (∃ i, P i) → ∑ i, pm (P i) = -Fintype.card ι) := by
  have hsplit : ∑ i, pm (P i) = ∑ i, (1 + pm (P i)) - Fintype.card ι := by
    simp [sum_add_distrib]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i, hi⟩ := h
    have hnn : ∀ j ∈ (univ : Finset ι), 0 ≤ 1 + pm (P j) := fun j _ => by
      by_cases hj : P j
      · rw [pm_of hj]; norm_num
      · rw [pm_of_not hj]; norm_num
    have := single_le_sum hnn (mem_univ i)
    rw [pm_of hi] at this
    rw [hsplit]
    linarith
  · push Not at h
    rw [hsplit]
    simp [pm_of_not (h _)]

/-- The number of exponent steps used for `k`-fold combinations: `log₃ (2k + 1) + 1`. -/
def tOf (k : ℕ) : ℕ :=
  Nat.log 3 (2 * k + 1) + 1

/-- `tOf` meets the hypothesis of the combiner for `k` unit weights. -/
theorem two_k_add_one_lt (k : ℕ) : 2 * k + 1 < 3 ^ tOf k :=
  Nat.lt_pow_succ_log_self (by norm_num) _

/-- **`PP` is closed under `k`-fold intersection.** -/
theorem pp_and_k {α ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → α → Prop) (b : α → ℕ)
    (hL : ∀ i, PPWith (L i) b) :
    PPWith (fun x => ∀ i, L i x) fun x =>
      brsBits (Fintype.card ι) (tOf (Fintype.card ι)) (b x + 2) (Fintype.card ι) (b x + 2) := by
  set k := Fintype.card ι
  have ht : 2 * ∑ _i : ι, |(1 : ℤ)| + 1 < 3 ^ tOf k := by
    have := two_k_add_one_lt k
    simp only [abs_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  have hk : |((k : ℤ) - 1)| ≤ 2 ^ k := by
    have : (k : ℤ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    rw [abs_le]; constructor <;> omega
  have h1 : |(1 : ℤ)| ≤ 2 ^ k := by
    simp only [abs_one]; exact one_le_pow₀ (by norm_num)
  have main := pp_threshold L b hL (fun _ => 1) ((k : ℤ) - 1) (tOf k) k ht (fun _ => h1) hk
    (fun x => by
      simp only [one_mul]
      by_cases hall : ∀ i, L i x
      · rw [(sum_pm_and fun i => L i x).1 hall]; omega
      · have := (sum_pm_and fun i => L i x).2 hall; omega)
  refine main.congr fun x => ?_
  simp only [one_mul]
  by_cases hall : ∀ i, L i x
  · rw [(sum_pm_and fun i => L i x).1 hall]
    exact ⟨fun _ => hall, fun _ => by simp only [k]; omega⟩
  · have := (sum_pm_and fun i => L i x).2 hall
    simp only [hall, iff_false, not_lt]
    simp only [k] at *
    omega

/-- **`PP` is closed under `k`-fold union.** -/
theorem pp_or_k {α ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → α → Prop) (b : α → ℕ)
    (hL : ∀ i, PPWith (L i) b) :
    PPWith (fun x => ∃ i, L i x) fun x =>
      brsBits (Fintype.card ι) (tOf (Fintype.card ι)) (b x + 2) (Fintype.card ι) (b x + 2) := by
  set k := Fintype.card ι
  have ht : 2 * ∑ _i : ι, |(1 : ℤ)| + 1 < 3 ^ tOf k := by
    have := two_k_add_one_lt k
    simp only [abs_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  have hk : |(1 - (k : ℤ))| ≤ 2 ^ k := by
    have : (k : ℤ) < 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self
    rw [abs_le]; constructor <;> omega
  have h1 : |(1 : ℤ)| ≤ 2 ^ k := by
    simp only [abs_one]; exact one_le_pow₀ (by norm_num)
  have main := pp_threshold L b hL (fun _ => 1) (1 - (k : ℤ)) (tOf k) k ht (fun _ => h1) hk
    (fun x => by
      simp only [one_mul]
      by_cases hex : ∃ i, L i x
      · have := (sum_pm_or fun i => L i x).1 hex
        have hle : ∑ i, pm (L i x) ≤ k := by
          calc ∑ i, pm (L i x) ≤ ∑ _i : ι, (1 : ℤ) := sum_le_sum fun i _ => by
                by_cases h : L i x
                · rw [pm_of h]
                · rw [pm_of_not h]; norm_num
            _ = k := by simp [k]
        -- The sum has the parity of `k`, so it differs from `1 - k`.
        have hpar : ∀ s : Finset ι, (∑ i ∈ s, pm (L i x) - s.card) % 2 = 0 := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            rw [sum_insert ha, card_insert_of_notMem ha]
            by_cases h : L a x
            · rw [pm_of h]; push_cast; omega
            · rw [pm_of_not h]; push_cast; omega
        have := hpar univ
        simp only [card_univ] at this
        omega
      · rw [(sum_pm_or fun i => L i x).2 hex]; omega)
  refine main.congr fun x => ?_
  simp only [one_mul]
  by_cases hex : ∃ i, L i x
  · have := (sum_pm_or fun i => L i x).1 hex
    simp only [hex, iff_true]
    omega
  · rw [(sum_pm_or fun i => L i x).2 hex]
    simp only [hex, iff_false, not_lt, k]
    omega

/-- The `±1` sum equals `2 · #true - k`. -/
theorem sum_pm_eq_count {ι : Type*} [Fintype ι] (P : ι → Prop) :
    ∑ i, pm (P i) = 2 * ∑ i, (pm (P i) + 1) / 2 - Fintype.card ι := by
  have h : ∀ i, pm (P i) = 2 * ((pm (P i) + 1) / 2) - 1 := fun i => by
    by_cases hi : P i
    · rw [pm_of hi]; norm_num
    · rw [pm_of_not hi]; norm_num
  conv_lhs => rw [sum_congr rfl fun i _ => h i]
  simp [sum_sub_distrib, mul_sum]

/-- The number of true propositions among `P i`, as an integer. -/
noncomputable def numTrue {ι : Type*} [Fintype ι] (P : ι → Prop) : ℤ :=
  ∑ i, (pm (P i) + 1) / 2

/-- **`PP` is closed under majority.** The predicate "more than half of the `L i` hold" is in
`PP`. -/
theorem pp_maj_k {α ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → α → Prop) (b : α → ℕ)
    (hL : ∀ i, PPWith (L i) b) :
    PPWith (fun x => (Fintype.card ι : ℤ) < 2 * numTrue fun i => L i x) fun x =>
      brsBits (Fintype.card ι) (tOf (Fintype.card ι)) (b x + 2) (Fintype.card ι) (b x + 2) := by
  set k := Fintype.card ι
  have ht : 2 * ∑ _i : ι, |(1 : ℤ)| + 1 < 3 ^ tOf k := by
    have := two_k_add_one_lt k
    simp only [abs_one, sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact_mod_cast this
  have hk : |(((k + 1) % 2 : ℕ) : ℤ)| ≤ 2 ^ k := by
    have : ((k + 1) % 2 : ℕ) ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by norm_num))
    rw [abs_of_nonneg (by positivity)]
    have h2 : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have : (((k + 1) % 2 : ℕ) : ℤ) ≤ 1 := by exact_mod_cast this
    linarith
  have h1 : |(1 : ℤ)| ≤ 2 ^ k := by
    simp only [abs_one]; exact one_le_pow₀ (by norm_num)
  have hsum : ∀ x, ∑ i, (fun _ => (1 : ℤ)) i * pm (L i x) =
      2 * (numTrue fun i => L i x) - k := fun x => by
    simp only [one_mul, numTrue]
    exact sum_pm_eq_count _
  have main := pp_threshold L b hL (fun _ => 1) (((k + 1) % 2 : ℕ) : ℤ) (tOf k) k ht
    (fun _ => h1) hk (fun x => by rw [hsum x]; push_cast; omega)
  refine main.congr fun x => ?_
  rw [hsum x]
  push_cast
  omega

/-- **Fixed-arity truth-table closure.** For any Boolean function `f` of `k = card ι` bits,
the predicate `f (L 1 x, …, L k x)` is in `PP`. The construction ORs, over all `2^k` answer
patterns `ρ` with `f ρ`, the `k`-fold intersection of the literals `L i` or `¬ L i`. The bit
bound is explicit: `B₂ = brsBits (2^k) (tOf (2^k)) (B₁ + 2) (2^k) (B₁ + 2)` with
`B₁ = brsBits k (tOf k) (b + 4) k (b + 4)`. -/
theorem pp_boolean_combination {α ι : Type*} [Fintype ι] [DecidableEq ι] (L : ι → α → Prop)
    (b : α → ℕ) (hL : ∀ i, PPWith (L i) b) (f : (ι → Bool) → Bool) :
    PPWith (fun x => ∃ ρ : ι → Bool, f ρ = true ∧ ∀ i, (L i x ↔ ρ i = true)) fun x =>
      let B₁ := brsBits (Fintype.card ι) (tOf (Fintype.card ι)) (b x + 4) (Fintype.card ι)
        (b x + 4)
      brsBits (Fintype.card (ι → Bool)) (tOf (Fintype.card (ι → Bool))) (B₁ + 2)
        (Fintype.card (ι → Bool)) (B₁ + 2) := by
  classical
  -- Literals `L i` or `¬ L i`, each with `b + 2` bits.
  have hLit : ∀ (ρ : ι → Bool) (i : ι), PPWith (fun x => L i x ↔ ρ i = true) fun x => b x + 2 := by
    intro ρ i
    cases hρ : ρ i
    · exact (pp_compl (hL i)).congr fun x => by simp
    · exact ((hL i).mono fun x => by omega).congr fun x => by simp
  -- Pattern predicates: the `k`-fold intersection of literals.
  have hPat : ∀ ρ : ι → Bool, PPWith (fun x => ∀ i, (L i x ↔ ρ i = true)) fun x =>
      brsBits (Fintype.card ι) (tOf (Fintype.card ι)) (b x + 4) (Fintype.card ι) (b x + 4) :=
    fun ρ => pp_and_k (fun i x => L i x ↔ ρ i = true) (fun x => b x + 2) (hLit ρ)
  -- Gated pattern predicates: `f ρ ∧ pattern`.
  have hGated : ∀ ρ : ι → Bool, PPWith (fun x => f ρ = true ∧ ∀ i, (L i x ↔ ρ i = true))
      fun x => brsBits (Fintype.card ι) (tOf (Fintype.card ι)) (b x + 4) (Fintype.card ι)
        (b x + 4) := by
    intro ρ
    cases hf : f ρ
    · exact (pp_false.mono fun x => Nat.zero_le _).congr fun x => by simp
    · exact (hPat ρ).congr fun x => by simp
  exact (pp_or_k _ _ hGated).congr fun x => Iff.rfl

/-- The pattern form of a Boolean combination agrees with evaluating `f` on the answers. -/
theorem boolean_combination_iff {α ι : Type*} [Fintype ι] (L : ι → α → Prop)
    (f : (ι → Bool) → Bool) (x : α) :
    (∃ ρ : ι → Bool, f ρ = true ∧ ∀ i, (L i x ↔ ρ i = true)) ↔
      f (fun i => @decide (L i x) (Classical.propDecidable _)) = true := by
  constructor
  · rintro ⟨ρ, hf, hρ⟩
    have : (fun i => @decide (L i x) (Classical.propDecidable _)) = ρ := by
      funext i
      by_cases h : L i x
      · simp [h, (hρ i).1 h]
      · have : ρ i = false := by
          cases hr : ρ i
          · rfl
          · exact absurd ((hρ i).2 hr) h
        simp [h, this]
    rw [this]; exact hf
  · intro hf
    exact ⟨_, hf, fun i => by simp⟩

/-- **`PP` is closed under intersection.** -/
theorem pp_inter {α : Type*} {L₁ L₂ : α → Prop} {b : α → ℕ} (h₁ : PPWith L₁ b)
    (h₂ : PPWith L₂ b) :
    PPWith (fun x => L₁ x ∧ L₂ x) fun x => brsBits 2 2 (b x + 2) 0 (b x + 2) := by
  have hL : ∀ i : Fin 2, PPWith (![L₁, L₂] i) b := by
    intro i; fin_cases i; exacts [h₁, h₂]
  have main := pp_threshold ![L₁, L₂] b hL (fun _ => 1) 1 2 0 (by simp) (fun _ => by simp)
    (by simp) (fun x => by
      simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases a : L₁ x <;> by_cases c : L₂ x <;> simp [pm_of, pm_of_not, a, c])
  refine main.congr fun x => ?_
  simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases a : L₁ x <;> by_cases c : L₂ x <;> simp [pm_of, pm_of_not, a, c]

/-- **`PP` is closed under union.** -/
theorem pp_union {α : Type*} {L₁ L₂ : α → Prop} {b : α → ℕ} (h₁ : PPWith L₁ b)
    (h₂ : PPWith L₂ b) :
    PPWith (fun x => L₁ x ∨ L₂ x) fun x => brsBits 2 2 (b x + 2) 0 (b x + 2) := by
  have hL : ∀ i : Fin 2, PPWith (![L₁, L₂] i) b := by
    intro i; fin_cases i; exacts [h₁, h₂]
  have main := pp_threshold ![L₁, L₂] b hL (fun _ => 1) (-1) 2 0 (by simp) (fun _ => by simp)
    (by simp) (fun x => by
      simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      by_cases a : L₁ x <;> by_cases c : L₂ x <;> simp [pm_of, pm_of_not, a, c])
  refine main.congr fun x => ?_
  simp only [Fin.sum_univ_two, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases a : L₁ x <;> by_cases c : L₂ x <;> simp [pm_of, pm_of_not, a, c]

/-- The bit bound of a single intersection is polynomial: with `b ≥ 0` input bits it is at
most `10 b² + 60 b + 100`. -/
theorem brsBits_inter_le (b : ℕ) : brsBits 2 2 (b + 2) 0 (b + 2) ≤ 10 * b ^ 2 + 60 * b + 100 := by
  simp only [brsBits]
  nlinarith

end PNP.BRSPPIntersectionClosureCore
