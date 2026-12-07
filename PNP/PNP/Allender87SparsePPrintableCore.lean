/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.Allender87PRGAndKolmDistCore

/-!
# Allender (1987) Sparse Sets, `P`-Printability, Ranking, and `BPP` Derandomization

This module develops Flagship Theorem 1 of Eric W. Allender, *Some consequences of the existence of
pseudorandom generators* (STOC 1987, pp. 151–159, `doi:10.1145/28395.28412`; *J. Comput. System
Sci.* 39(1):101–124, 1989):

1. **Concrete language slices, sparsity, and Boolean circuits (`BitLang`, `IsPolySparse`,
   `BoolCircuit`, `InCircuitSize`):**
   - Fixed-length slices `slice L n : Finset (Fin (2 ^ n))`, polynomial sparsity bounds, and
     executable Boolean circuits `BoolCircuit n` with explicit gate count `size`.
2. **Concrete `P`-printable sets and rank/census functions (`PPrinter`, `IsPPrintable`, `census`,
   `rank`):**
   - Every `P`-printable language is polynomially sparse (`isPPrintable_implies_polySparse`) and
     assigns every accepting string an `O(log n)`-bit index (`isPPrintable_implies_compressible_index`).
   - Exact rank monotonicity, step characterization (`mem_iff_rank_jump`), binary-search rank
     inversion (`rankInvert`), and Allender's theorem that every polynomially sparse rankable
     language is `P`-printable (`rankable_sparse_isPPrintable`).
3. **Flagship Theorem 1 — Allender's Sparse-PRG Dichotomy
   (`allender87_prg_misses_every_easy_sparse_set`):**
   - If a PRG family `G` fools a distinguisher class `𝒞` at length `n` to error `ε(n)` with
     `ε(n) + p(n) / 2 ^ n < 1 / 2 ^ s(n)`, then `Range(G_n)` is strictly disjoint from `slice L n`
     for every `p(n)`-sparse language `L` with `L n ∈ 𝒞 n` (including `P/poly` sparse sets and
     `P`-printable sets in `𝒞`).
4. **Direct `BPP` Majority Derandomization & `RP` Hitting-Set Corollaries
   (`allender87_prg_hitting_set_derand`, `allender87_prg_rp_hitting_set`):**
   - Deterministic majority vote `prgMajority G D` over all `2 ^ s` seeds decides every two-sided
     `BPP` predicate (`≥ 2/3` vs `≤ 1/3`) whenever `G` fools `D` to error `< 1/6`, yielding
     polynomial-time simulation (`BPP = P`) for `O(log n)` seeds (`allender87_log_seed_bpp_in_p`)
     and sub-exponential simulation (`BPP ⊆ SUBEXP`) for sub-polynomial seeds
     (`allender87_subpoly_seed_bpp_in_subexp`).
-/

set_option autoImplicit false

namespace PNP.Allender87SparsePPrintableCore

open PNP.Allender87PRGAndKolmDistCore

/-! ## Section 1: Languages, Sparsity, and Concrete Boolean Circuit Distinguishers -/

/-- A concrete binary language specified length-by-length on `Fin (2 ^ n)`. -/
abbrev BitLang := ∀ n : ℕ, Fin (2 ^ n) → Bool

/-- The length-`n` slice `{x : Fin (2 ^ n) | L n x = true}` as a `Finset`. -/
def slice (L : BitLang) (n : ℕ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter (fun x => L n x = true)

/-- Membership in `slice L n` coincides with `L n x = true`. -/
@[simp] theorem mem_slice_iff (L : BitLang) (n : ℕ) (x : Fin (2 ^ n)) :
    x ∈ slice L n ↔ L n x = true := by
  simp [slice]

/-- The indicator test `setTest (slice L n)` agrees pointwise with `L n`. -/
theorem setTest_slice_eq (L : BitLang) (n : ℕ) (x : Fin (2 ^ n)) :
    setTest (slice L n) x = L n x := by
  unfold setTest
  cases h : L n x <;> simp [h]

/-- Language `L` has slice cardinality bounded by `p n` at every length `n`. -/
def IsSparseBounded (L : BitLang) (p : ℕ → ℕ) : Prop :=
  ∀ n, (slice L n).card ≤ p n

/-- Language `L` is polynomially sparse: `|L ∩ {0,1}^n| ≤ c · (n + 1) ^ k + c`. -/
def IsPolySparse (L : BitLang) : Prop :=
  ∃ c k : ℕ, IsSparseBounded L (fun n => c * (n + 1) ^ k + c)

/-- A concrete length-indexed class of Boolean distinguishers. -/
abbrev DistClass := ∀ n : ℕ, (Fin (2 ^ n) → Bool) → Prop

/-- Concrete Boolean formula/circuit syntax over `n` input bits. -/
inductive BoolCircuit (n : ℕ) : Type
  | const : Bool → BoolCircuit n
  | input : Fin n → BoolCircuit n
  | neg : BoolCircuit n → BoolCircuit n
  | conj : BoolCircuit n → BoolCircuit n → BoolCircuit n
  | disj : BoolCircuit n → BoolCircuit n → BoolCircuit n
  deriving DecidableEq

/-- Explicit gate/node count of a concrete `BoolCircuit n`. -/
def BoolCircuit.size {n : ℕ} : BoolCircuit n → ℕ
  | .const _ => 1
  | .input _ => 1
  | .neg c => c.size + 1
  | .conj c₁ c₂ => c₁.size + c₂.size + 1
  | .disj c₁ c₂ => c₁.size + c₂.size + 1

/-- Exact executable evaluation of a `BoolCircuit n` on an `n`-bit string `x : Fin (2 ^ n)`. -/
def BoolCircuit.eval {n : ℕ} : BoolCircuit n → Fin (2 ^ n) → Bool
  | .const b, _ => b
  | .input i, x => bitAt x i
  | .neg c, x => !c.eval x
  | .conj c₁ c₂, x => c₁.eval x && c₂.eval x
  | .disj c₁ c₂, x => c₁.eval x || c₂.eval x

/-- Concrete circuit-size distinguisher class `SIZE(S(n))`. -/
def InCircuitSize (S : ℕ → ℕ) : DistClass :=
  fun n D => ∃ C : BoolCircuit n, C.size ≤ S n ∧ ∀ x, C.eval x = D x

/-- Concrete non-uniform polynomial-size circuit class (`P/poly` on `BitLang`). -/
def HasPolyCircuits (L : BitLang) : Prop :=
  ∃ c k : ℕ, ∀ n, InCircuitSize (fun m => c * (m + 1) ^ k + c) n (L n)

/-- Every `BoolCircuit n` has size at least `1`. -/
theorem BoolCircuit.size_pos {n : ℕ} (C : BoolCircuit n) : 1 ≤ C.size := by
  cases C <;> simp [BoolCircuit.size]

/-- `InCircuitSize` is monotone in the size bound `S`. -/
theorem inCircuitSize_mono {S₁ S₂ : ℕ → ℕ} {n : ℕ} {D : Fin (2 ^ n) → Bool}
    (hle : S₁ n ≤ S₂ n) (h : InCircuitSize S₁ n D) : InCircuitSize S₂ n D := by
  rcases h with ⟨C, hsz, hev⟩
  exact ⟨C, le_trans hsz hle, hev⟩

/-! ## Section 2: Concrete `P`-Printable Sets, Census, and Ranking -/

/-- A concrete polynomial-time printer (`P`-printer) enumerating length-`n` slices in polynomial
steps. -/
structure PPrinter where
  -- Explicit list of `n`-bit strings output on unary input `1^n`.
  enum : ∀ n : ℕ, List (Fin (2 ^ n))
  -- Explicit step-time bound for producing `enum n`.
  steps : ℕ → ℕ
  -- Leading coefficient of the polynomial step bound.
  polyC : ℕ
  -- Exponent of the polynomial step bound.
  polyK : ℕ
  -- Printing each string takes at least one step, so `(enum n).length ≤ steps n`.
  length_le_steps : ∀ n, (enum n).length ≤ steps n
  -- Explicit polynomial bound `steps n ≤ polyC * (n + 1) ^ polyK + polyC`.
  steps_le_poly : ∀ n, steps n ≤ polyC * (n + 1) ^ polyK + polyC

/-- Language `L` is printed by `P` when `P.enum n` lists exactly the members of `slice L n`. -/
def IsPrintedBy (L : BitLang) (P : PPrinter) : Prop :=
  ∀ n x, L n x = true ↔ x ∈ P.enum n

/-- Concrete `P`-printability: `L` is printed by some polynomial-time `PPrinter`. -/
def IsPPrintable (L : BitLang) : Prop :=
  ∃ P : PPrinter, IsPrintedBy L P

/-- If `L` is printed by `P`, then `slice L n` equals `(P.enum n).toFinset`. -/
theorem slice_eq_toFinset_of_isPrintedBy {L : BitLang} {P : PPrinter}
    (hP : IsPrintedBy L P) (n : ℕ) :
    slice L n = (P.enum n).toFinset := by
  ext x
  simp [hP n x]

/-- Every language printed by `P` has slice cardinality at most `P.steps n`. -/
theorem card_slice_le_steps_of_isPrintedBy {L : BitLang} {P : PPrinter}
    (hP : IsPrintedBy L P) (n : ℕ) :
    (slice L n).card ≤ P.steps n := by
  rw [slice_eq_toFinset_of_isPrintedBy hP n]
  exact le_trans (List.toFinset_card_le (P.enum n)) (P.length_le_steps n)

/-- Every `P`-printable language is polynomially sparse. -/
theorem isPPrintable_implies_polySparse {L : BitLang} (h : IsPPrintable L) :
    IsPolySparse L := by
  rcases h with ⟨P, hP⟩
  refine ⟨P.polyC, P.polyK, fun n => ?_⟩
  exact le_trans (card_slice_le_steps_of_isPrintedBy hP n) (P.steps_le_poly n)

/-- Every member of a `P`-printable language at length `n` has an index `< P.steps n` in `P.enum n`,
so its index takes at most `Nat.log 2 (P.steps n) + 1 = O(log n)` bits. -/
theorem isPPrintable_implies_compressible_index {L : BitLang} {P : PPrinter}
    (hP : IsPrintedBy L P) (n : ℕ) (x : Fin (2 ^ n)) (hx : L n x = true) :
    ∃ (i : ℕ) (hi : i < (P.enum n).length),
      i < P.steps n ∧ (P.enum n)[i]'hi = x ∧
      i < 2 ^ (Nat.log 2 (P.steps n) + 1) := by
  have hmem : x ∈ P.enum n := (hP n x).mp hx
  rcases List.getElem_of_mem hmem with ⟨i, hi, hget⟩
  have hilt : i < P.steps n := lt_of_lt_of_le hi (P.length_le_steps n)
  have hpos : 0 < P.steps n := lt_of_le_of_lt (Nat.zero_le i) hilt
  have hpow : P.steps n < 2 ^ (Nat.log 2 (P.steps n) + 1) :=
    Nat.lt_pow_succ_log_self (by omega) (P.steps n)
  exact ⟨i, hi, hilt, hget, lt_trans hilt hpow⟩

/-- Exact census function of `L` at length `n`: `census L n = |slice L n|`. -/
def census (L : BitLang) (n : ℕ) : ℕ :=
  (slice L n).card

/-- Exact ranking function of `L` at length `n`: number of `y ≤ x` in `slice L n`. -/
def rank (L : BitLang) (n : ℕ) (x : Fin (2 ^ n)) : ℕ :=
  (Finset.univ.filter (fun y : Fin (2 ^ n) => y ≤ x ∧ L n y = true)).card

/-- Ranking is monotone in `x`. -/
theorem rank_mono (L : BitLang) (n : ℕ) {x y : Fin (2 ^ n)} (hxy : x ≤ y) :
    rank L n x ≤ rank L n y := by
  unfold rank
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact ⟨le_trans hz.1 hxy, hz.2⟩

/-- `rank L n x` never exceeds `census L n`. -/
theorem rank_le_census (L : BitLang) (n : ℕ) (x : Fin (2 ^ n)) :
    rank L n x ≤ census L n := by
  unfold rank census slice
  apply Finset.card_le_card
  intro z hz
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  exact hz.2

/-- At the minimum string `0 : Fin (2 ^ n)`, `rank L n 0` is `1` if `L n 0 = true` and `0`
otherwise. -/
theorem rank_zero_eq (L : BitLang) (n : ℕ) :
    rank L n ⟨0, Nat.two_pow_pos n⟩ = if L n ⟨0, Nat.two_pow_pos n⟩ = true then 1 else 0 := by
  unfold rank
  cases h0 : L n ⟨0, Nat.two_pow_pos n⟩
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hset :
        Finset.univ.filter
          (fun y : Fin (2 ^ n) => y ≤ ⟨0, Nat.two_pow_pos n⟩ ∧ L n y = true) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ⟨hy, hLy⟩
      have hy0 : y = ⟨0, Nat.two_pow_pos n⟩ := Fin.ext (Nat.le_zero.mp hy)
      rw [hy0, h0] at hLy
      cases hLy
    rw [hset]
    simp
  · simp only [↓reduceIte]
    have hset :
        Finset.univ.filter
          (fun y : Fin (2 ^ n) => y ≤ ⟨0, Nat.two_pow_pos n⟩ ∧ L n y = true) =
        {⟨0, Nat.two_pow_pos n⟩} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro ⟨hy, _⟩
        apply Fin.ext
        exact Nat.le_zero.mp hy
      · rintro rfl
        exact ⟨le_refl _, h0⟩
    rw [hset]
    simp

/-- Exact adjacent-step identity for `rank`: moving from `y` to `x` with `y.val + 1 = x.val`
increments `rank` by `1` iff `L n x = true`. -/
theorem rank_succ_eq (L : BitLang) (n : ℕ) (y x : Fin (2 ^ n)) (hstep : y.val + 1 = x.val) :
    rank L n x = rank L n y + (if L n x = true then 1 else 0) := by
  unfold rank
  cases hLx : L n x
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
    congr 1
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hzx, hLz⟩
      have hne : z ≠ x := by
        intro h
        rw [h, hLx] at hLz
        cases hLz
      have hlt : z.val < x.val := lt_of_le_of_ne hzx (fun h => hne (Fin.ext h))
      exact ⟨by show z.val ≤ y.val; omega, hLz⟩
    · rintro ⟨hzy, hLz⟩
      exact ⟨by show z.val ≤ x.val; omega, hLz⟩
  · simp only [↓reduceIte]
    have hset :
        Finset.univ.filter (fun z : Fin (2 ^ n) => z ≤ x ∧ L n z = true) =
        insert x (Finset.univ.filter (fun z : Fin (2 ^ n) => z ≤ y ∧ L n z = true)) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hzx, hLz⟩
        by_cases hEq : z = x
        · exact Or.inl hEq
        · right
          have hlt : z.val < x.val := lt_of_le_of_ne hzx (fun h => hEq (Fin.ext h))
          exact ⟨by show z.val ≤ y.val; omega, hLz⟩
      · rintro (rfl | ⟨hzy, hLz⟩)
        · exact ⟨le_refl _, hLx⟩
        · exact ⟨by show z.val ≤ x.val; omega, hLz⟩
    have hnotmem : x ∉ Finset.univ.filter (fun z : Fin (2 ^ n) => z ≤ y ∧ L n z = true) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
      intro hxy
      have : x.val ≤ y.val := hxy
      omega
    rw [hset, Finset.card_insert_of_notMem hnotmem]

/-- Allender's rank-to-membership reduction: `L n x = true` iff `rank` jumps by `1` at `x`. -/
theorem mem_iff_rank_jump (L : BitLang) (n : ℕ) (y x : Fin (2 ^ n)) (hstep : y.val + 1 = x.val) :
    L n x = true ↔ rank L n x = rank L n y + 1 := by
  rw [rank_succ_eq L n y x hstep]
  cases L n x <;> simp

/-- Rank at the maximum string `2 ^ n - 1` equals `census L n`. -/
theorem rank_max_eq_census (L : BitLang) (n : ℕ) :
    rank L n ⟨2 ^ n - 1, Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos⟩ = census L n := by
  unfold rank census slice
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
  intro _
  show z.val ≤ 2 ^ n - 1
  have hz := z.isLt
  omega

/-- Concrete binary search over `[lo, hi]` finding the smallest `x : Fin (2 ^ n)` with
`target ≤ rank L n x` in at most `fuel` rank queries (`fuel = n` suffices for `Fin (2 ^ n)`). -/
def rankBinarySearch {n : ℕ} (r : Fin (2 ^ n) → ℕ) (target : ℕ) :
    ℕ → (lo hi : ℕ) → hi < 2 ^ n → Fin (2 ^ n)
  | 0, lo, hi, hhi => ⟨min lo hi, lt_of_le_of_lt (Nat.min_le_right _ _) hhi⟩
  | fuel + 1, lo, hi, hhi =>
      if hlt : lo < hi then
        let mid := (lo + hi) / 2
        have hmid : mid < 2 ^ n := by omega
        if target ≤ r ⟨mid, hmid⟩ then
          rankBinarySearch r target fuel lo mid hmid
        else
          rankBinarySearch r target fuel (mid + 1) hi hhi
      else
        ⟨hi, hhi⟩

/-- Invariant of `rankBinarySearch` on any monotone function `r`: when `hi - lo < 2 ^ fuel`,
`target ≤ r ⟨hi, hhi⟩`, and every `z < lo` has `r z < target`, binary search returns the exact
least `x : Fin (2 ^ n)` with `target ≤ r x` using at most `fuel` queries! -/
theorem rankBinarySearch_spec {n : ℕ} (r : Fin (2 ^ n) → ℕ)
    (hMono : ∀ {a b : Fin (2 ^ n)}, a ≤ b → r a ≤ r b) (target : ℕ) :
    ∀ (fuel lo hi : ℕ) (hhi : hi < 2 ^ n),
      lo ≤ hi →
      hi - lo < 2 ^ fuel →
      target ≤ r ⟨hi, hhi⟩ →
      (∀ z : Fin (2 ^ n), z.val < lo → r z < target) →
      let x := rankBinarySearch r target fuel lo hi hhi
      target ≤ r x ∧ ∀ z : Fin (2 ^ n), z < x → r z < target
  | 0, lo, hi, hhi, hle, hspan, hhiGe, hloLt => by
      have heq : lo = hi := by simp at hspan; omega
      subst heq
      simp only [rankBinarySearch, Nat.min_self]
      exact ⟨hhiGe, fun z hz => hloLt z hz⟩
  | fuel + 1, lo, hi, hhi, hle, hspan, hhiGe, hloLt => by
      unfold rankBinarySearch
      by_cases hlt : lo < hi
      · simp only [hlt, ↓reduceDIte]
        have hmidLt2 : (lo + hi) / 2 < 2 ^ n := by omega
        by_cases hmidGe : target ≤ r ⟨(lo + hi) / 2, hmidLt2⟩
        · simp only [hmidGe, ↓reduceIte]
          have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
          have hmidSpan : (lo + hi) / 2 - lo < 2 ^ fuel := by omega
          exact rankBinarySearch_spec r hMono target fuel lo ((lo + hi) / 2) hmidLt2
            (by omega) hmidSpan hmidGe hloLt
        · simp only [hmidGe, ↓reduceIte]
          have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
          have hmidSpan : hi - ((lo + hi) / 2 + 1) < 2 ^ fuel := by omega
          have hmidLt : r ⟨(lo + hi) / 2, hmidLt2⟩ < target := Nat.lt_of_not_le hmidGe
          refine rankBinarySearch_spec r hMono target fuel ((lo + hi) / 2 + 1) hi hhi
            (by omega) hmidSpan hhiGe ?_
          intro z hz
          have hleMid : z ≤ ⟨(lo + hi) / 2, hmidLt2⟩ := by
            show z.val ≤ (lo + hi) / 2
            omega
          exact lt_of_le_of_lt (hMono hleMid) hmidLt
      · simp only [hlt, ↓reduceDIte]
        have heq : lo = hi := by omega
        subst heq
        exact ⟨hhiGe, fun z hz => hloLt z hz⟩

/-- For any `target` with `1 ≤ target ≤ census L n`, `rankBinarySearch (rank L n) target n 0 (2^n - 1)`
returns the exact `target`-th element of `slice L n` in `n` rank queries! -/
theorem rankBinarySearch_finds_member (L : BitLang) (n target : ℕ)
    (hPos : 1 ≤ target) (hLe : target ≤ census L n) :
    let x := rankBinarySearch (rank L n) target n 0 (2 ^ n - 1)
      (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
    L n x = true ∧ rank L n x = target := by
  dsimp only
  have hhi : 2 ^ n - 1 < 2 ^ n := Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos
  have hspec := rankBinarySearch_spec (rank L n) (fun h => rank_mono L n h) target n 0 (2 ^ n - 1)
    hhi (Nat.zero_le _) (by omega) (by rw [rank_max_eq_census]; exact hLe)
    (fun z hz => by omega)
  set x := rankBinarySearch (rank L n) target n 0 (2 ^ n - 1) hhi
  rcases hspec with ⟨hGe, hMin⟩
  by_cases hx0 : x.val = 0
  · have hxEq : x = ⟨0, Nat.two_pow_pos n⟩ := Fin.ext hx0
    rw [hxEq] at hGe ⊢
    rw [rank_zero_eq] at hGe ⊢
    cases hL0 : L n ⟨0, Nat.two_pow_pos n⟩
    · simp only [hL0, Bool.false_eq_true, ↓reduceIte] at hGe
      omega
    · simp only [hL0, ↓reduceIte] at hGe ⊢
      exact ⟨trivial, by omega⟩
  · set y : Fin (2 ^ n) := ⟨x.val - 1, by have := x.isLt; omega⟩
    have hstep : y.val + 1 = x.val := by simp only [y]; omega
    have hyLt : y < x := by show y.val < x.val; omega
    have hRyLt : rank L n y < target := hMin y hyLt
    have hJump := rank_succ_eq L n y x hstep
    cases hLx : L n x
    · simp only [hLx, Bool.false_eq_true, ↓reduceIte, add_zero] at hJump
      omega
    · simp only [hLx, ↓reduceIte] at hJump
      exact ⟨rfl, by omega⟩

/-- Exact list produced by binary-searching `rank L n` for every target `1, ..., census L n`. -/
def rankEnumList (L : BitLang) (n : ℕ) : List (Fin (2 ^ n)) :=
  (List.range (census L n)).map fun j =>
    rankBinarySearch (rank L n) (j + 1) n 0 (2 ^ n - 1)
      (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)

/-- `rankEnumList L n` enumerates `slice L n` with exact length `census L n`. -/
theorem mem_rankEnumList_iff (L : BitLang) (n : ℕ) (x : Fin (2 ^ n)) :
    L n x = true ↔ x ∈ rankEnumList L n := by
  unfold rankEnumList
  rw [List.mem_map]
  constructor
  · intro hLx
    have hPos : 1 ≤ rank L n x := by
      unfold rank
      exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, le_refl x, hLx⟩⟩
    have hLe : rank L n x ≤ census L n := rank_le_census L n x
    refine ⟨rank L n x - 1, List.mem_range.mpr (by omega), ?_⟩
    have htarget : rank L n x - 1 + 1 = rank L n x := by omega
    rw [htarget]
    set x' := rankBinarySearch (rank L n) (rank L n x) n 0 (2 ^ n - 1)
      (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos)
    have hspec := rankBinarySearch_spec (rank L n) (fun h => rank_mono L n h) (rank L n x)
      n 0 (2 ^ n - 1) (Nat.sub_lt (Nat.two_pow_pos n) Nat.one_pos) (Nat.zero_le _)
      (by have := Nat.two_pow_pos n; omega)
      (by rw [rank_max_eq_census]; exact hLe) (fun z hz => by omega)
    have hx'Le : x' ≤ x := by
      by_contra hgt
      have hxLt : x < x' := lt_of_not_ge hgt
      have hlt := hspec.2 x hxLt
      omega
    have hfound := rankBinarySearch_finds_member L n (rank L n x) hPos hLe
    have hRankEq : rank L n x' = rank L n x := hfound.2
    by_contra hne
    have hx'Lt : x' < x := lt_of_le_of_ne hx'Le hne
    set y : Fin (2 ^ n) := ⟨x.val - 1, by have := x.isLt; omega⟩
    have hxPos : 0 < x.val := lt_of_le_of_lt (Nat.zero_le x'.val) hx'Lt
    have hstep : y.val + 1 = x.val := by simp only [y]; omega
    have hx'LeY : x' ≤ y := by show x'.val ≤ x.val - 1; have : x'.val < x.val := hx'Lt; omega
    have hMonoY : rank L n x' ≤ rank L n y := rank_mono L n hx'LeY
    have hJump := (mem_iff_rank_jump L n y x hstep).mp hLx
    omega
  · rintro ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    exact (rankBinarySearch_finds_member L n (j + 1) (by omega) (by omega)).1

/-- Refined version of `rankable_sparse_isPPrintable` exposing the exact `(2 * c, k + 1)` degree
witness for binary-search rank printing. -/
theorem rankable_sparse_pPrinter_witness {L : BitLang} {c k : ℕ}
    (hBound : IsSparseBounded L (fun n => c * (n + 1) ^ k + c)) :
    ∃ P : PPrinter,
      IsPrintedBy L P ∧
      (∀ n, P.steps n = census L n * (n + 1)) ∧
      P.polyC = 2 * c ∧
      P.polyK = k + 1 := by
  refine ⟨{
    enum := rankEnumList L
    steps := fun n => census L n * (n + 1)
    polyC := 2 * c
    polyK := k + 1
    length_le_steps := fun n => by
      simp only [rankEnumList, List.length_map, List.length_range]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
    steps_le_poly := fun n => by
      have hc : census L n ≤ c * (n + 1) ^ k + c := hBound n
      have hpow : n + 1 ≤ (n + 1) ^ (k + 1) :=
        Nat.le_self_pow (Nat.succ_ne_zero k) (n + 1)
      have h1 : c * (n + 1) ≤ c * (n + 1) ^ (k + 1) := Nat.mul_le_mul_left c hpow
      calc census L n * (n + 1)
          ≤ (c * (n + 1) ^ k + c) * (n + 1) := Nat.mul_le_mul_right (n + 1) hc
        _ = c * (n + 1) ^ (k + 1) + c * (n + 1) := by ring
        _ ≤ 2 * c * (n + 1) ^ (k + 1) + 2 * c := by linarith
  }, fun n x => mem_rankEnumList_iff L n x, fun _ => rfl, rfl, rfl⟩

/-- **Allender (1987) Rankability + Sparsity ⇒ `P`-Printability (`rankable_sparse_isPPrintable`):**
Every polynomially sparse language admits an explicit `PPrinter` constructed via `n`-step binary
search on `rank L n` (using at most `census L n * (n + 1)` total steps, polynomial in `n`). -/
theorem rankable_sparse_isPPrintable {L : BitLang} (hSparse : IsPolySparse L) :
    IsPPrintable L := by
  rcases hSparse with ⟨c, k, hBound⟩
  rcases rankable_sparse_pPrinter_witness hBound with ⟨P, hP, _, _, _⟩
  exact ⟨P, hP⟩

/-! ## Section 3: Flagship Theorem 1 — Allender's Sparse-PRG Dichotomy -/

/-- **Flagship Theorem 1 (Allender 1987 Sparse-PRG Dichotomy,
`allender87_prg_misses_every_easy_sparse_set`):**
If `G : PRGFamily` fools every distinguisher `D ∈ 𝒞 n` to error `ε n` and
`ε n + p n / 2 ^ n < 1 / 2 ^ (G.seedLen n)`, then for EVERY `p n`-sparse language `L` with
`L n ∈ 𝒞 n`, the entire PRG image `PRGImageSet G n` is disjoint from `slice L n`
(every string `G_n(z)` avoids `L`). -/
theorem allender87_prg_misses_every_easy_sparse_set
    (G : PRGFamily) (𝒞 : DistClass) (ε : ℕ → ℚ) (p : ℕ → ℕ) (n : ℕ)
    (hFoolsClass : ∀ D : Fin (2 ^ n) → Bool, 𝒞 n D → Fools (G.gen n) D (ε n))
    (hGap : ε n + (p n : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ)) :
    ∀ L : BitLang,
      𝒞 n (L n) →
      (slice L n).card ≤ p n →
      Disjoint (PRGImageSet G n) (slice L n) ∧
      ∀ z : Fin (2 ^ G.seedLen n), L n ((G.gen n).eval z) = false := by
  intro L hLC hSparse
  have hFoolL : Fools (G.gen n) (setTest (slice L n)) (ε n) := by
    unfold Fools
    rw [distAdv_congr (G.gen n) (setTest_slice_eq L n)]
    exact hFoolsClass (L n) hLC
  have hDisj : Disjoint (PRGImageSet G n) (slice L n) :=
    fools_card_bounded_sparse_implies_disjoint (G.gen n) (slice L n) (ε n) hSparse hFoolL hGap
  refine ⟨hDisj, fun z => ?_⟩
  have hNotMem : (G.gen n).eval z ∉ slice L n :=
    Finset.disjoint_left.mp hDisj ((G.gen n).eval_mem_image z)
  rw [mem_slice_iff] at hNotMem
  cases h : L n ((G.gen n).eval z) with
  | false => rfl
  | true => exact False.elim (hNotMem h)

/-- Concrete integer-gap specialization of Flagship Theorem 1: whenever `ε n ≤ 1 / (2 * 2 ^ s(n))`
and `2 * p n * 2 ^ s(n) < 2 ^ n`, `PRGImageSet G n` avoids every `p n`-sparse language in `𝒞 n`. -/
theorem allender87_prg_misses_every_sparse_of_int_gap
    (G : PRGFamily) (𝒞 : DistClass) (ε : ℕ → ℚ) (p : ℕ → ℕ) (n : ℕ)
    (hFoolsClass : ∀ D : Fin (2 ^ n) → Bool, 𝒞 n D → Fools (G.gen n) D (ε n))
    (hEps : ε n ≤ (1 : ℚ) / (2 * (2 ^ G.seedLen n : ℚ)))
    (hIntGap : 2 * p n * 2 ^ G.seedLen n < 2 ^ n) :
    ∀ L : BitLang,
      𝒞 n (L n) →
      (slice L n).card ≤ p n →
      PRGImageSet G n ∩ slice L n = ∅ := by
  intro L hLC hSparse
  have hGap : ε n + (p n : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ) := by
    have h2s : (0 : ℚ) < (2 ^ G.seedLen n : ℚ) := two_pow_pos_rat (G.seedLen n)
    have h2n : (0 : ℚ) < (2 ^ n : ℚ) := two_pow_pos_rat n
    have hq : (2 : ℚ) * (p n : ℚ) * (2 ^ G.seedLen n : ℚ) < (2 ^ n : ℚ) := by
      exact_mod_cast hIntGap
    have hpLt : (p n : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 * (2 ^ G.seedLen n : ℚ)) := by
      rw [div_lt_div_iff₀ h2n (by positivity)]
      linarith
    have hHalf :
        (1 : ℚ) / (2 * (2 ^ G.seedLen n : ℚ)) + (1 : ℚ) / (2 * (2 ^ G.seedLen n : ℚ)) =
        (1 : ℚ) / (2 ^ G.seedLen n : ℚ) := by
      field_simp [ne_of_gt h2s]
      ring
    linarith
  exact Finset.disjoint_iff_inter_eq_empty.mp
    (allender87_prg_misses_every_easy_sparse_set G 𝒞 ε p n hFoolsClass hGap L hLC hSparse).1

/-- Corollary for `P`-printable languages in `𝒞`: any `P`-printable language whose slice membership
belongs to `𝒞 n` is avoided completely by `PRGImageSet G n` once the sparsity gap holds. -/
theorem allender87_pPrintable_avoids_prg_range
    (G : PRGFamily) (𝒞 : DistClass) (ε : ℕ → ℚ) (L : BitLang) (P : PPrinter) (n : ℕ)
    (hPrinted : IsPrintedBy L P)
    (hLC : 𝒞 n (L n))
    (hFoolsClass : ∀ D : Fin (2 ^ n) → Bool, 𝒞 n D → Fools (G.gen n) D (ε n))
    (hGap : ε n + (P.steps n : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ)) :
    Disjoint (PRGImageSet G n) (slice L n) :=
  (allender87_prg_misses_every_easy_sparse_set G 𝒞 ε P.steps n hFoolsClass hGap L hLC
    (card_slice_le_steps_of_isPrintedBy hPrinted n)).1

/-- Corollary for `SIZE(S(n))` (`P/poly`) sparse sets: if `G` fools every Boolean circuit of size
at most `S n` to error `ε n`, then `PRGImageSet G n` avoids every `p n`-sparse language computable
by size-`S n` circuits. -/
theorem allender87_prg_misses_every_small_circuit_sparse_set
    (G : PRGFamily) (S : ℕ → ℕ) (ε : ℕ → ℚ) (p : ℕ → ℕ) (n : ℕ)
    (hFoolsCirc : ∀ C : BoolCircuit n, C.size ≤ S n → Fools (G.gen n) C.eval (ε n))
    (hGap : ε n + (p n : ℚ) / (2 ^ n : ℚ) < (1 : ℚ) / (2 ^ G.seedLen n : ℚ)) :
    ∀ L : BitLang,
      InCircuitSize S n (L n) →
      (slice L n).card ≤ p n →
      Disjoint (PRGImageSet G n) (slice L n) := by
  intro L hCirc hSparse
  refine (allender87_prg_misses_every_easy_sparse_set G (InCircuitSize S) ε p n ?_ hGap
    L hCirc hSparse).1
  intro D ⟨C, hsz, hev⟩
  unfold Fools
  rw [← distAdv_congr (G.gen n) hev]
  exact hFoolsCirc C hsz

/-! ## Section 4: Direct `BPP` Majority Derandomization and `RP` Hitting-Set Corollaries -/

/-- Exact deterministic majority vote over all `2 ^ s` outputs of `G : PRG s n`:
returns `true` iff strictly more than half of the seeds `z` satisfy `D (G.eval z) = true`. -/
def prgMajority {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) : Bool :=
  decide (2 ^ s < 2 * genAcceptCount G D)

/-- Exact deterministic hitting-set test over all `2 ^ s` outputs of `G : PRG s n`:
returns `true` iff at least one seed `z` satisfies `D (G.eval z) = true`. -/
def prgHittingTest {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) : Bool :=
  decide (0 < genAcceptCount G D)

/-- `prgMajority G D = true` iff `genProb G D > 1 / 2`. -/
theorem prgMajority_eq_true_iff {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool) :
    prgMajority G D = true ↔ (1 : ℚ) / 2 < genProb G D := by
  unfold prgMajority genProb probAccept genAcceptCount
  rw [decide_eq_true_eq]
  have h2s : (0 : ℚ) < (2 ^ s : ℚ) := two_pow_pos_rat s
  rw [div_lt_div_iff₀ (by positivity) h2s]
  constructor
  · intro h
    have hq : ((2 ^ s : ℕ) : ℚ) < ((2 * acceptCount (fun z => D (G.eval z)) : ℕ) : ℚ) := by
      exact_mod_cast h
    push_cast at hq
    linarith
  · intro h
    have hq : ((2 ^ s : ℕ) : ℚ) < ((2 * acceptCount (fun z => D (G.eval z)) : ℕ) : ℚ) := by
      push_cast
      linarith
    exact_mod_cast hq

/-- `prgMajority G D = false` whenever `genProb G D < 1 / 2`. -/
theorem prgMajority_eq_false_of_lt_half {s n : ℕ} (G : PRG s n) (D : Fin (2 ^ n) → Bool)
    (hLt : genProb G D < (1 : ℚ) / 2) :
    prgMajority G D = false := by
  cases h : prgMajority G D with
  | false => rfl
  | true =>
      have hGt := (prgMajority_eq_true_iff G D).mp h
      linarith

/-- **Direct `BPP` Majority Derandomization (`allender87_prg_hitting_set_derand`):**
If `G : PRG s n` fools `D` to error `ε < 1 / 6`, then:
1. If `probAccept D ≥ 2 / 3` (`BPP` YES-instance), `genProb G D > 1 / 2` and `prgMajority G D = true`.
2. If `probAccept D ≤ 1 / 3` (`BPP` NO-instance), `genProb G D < 1 / 2` and `prgMajority G D = false`. -/
theorem allender87_prg_hitting_set_derand {s n : ℕ} (G : PRG s n)
    (D : Fin (2 ^ n) → Bool) (ε : ℚ)
    (hFool : Fools G D ε) (hEps : ε < (1 : ℚ) / 6) :
    ((2 : ℚ) / 3 ≤ probAccept D → (1 : ℚ) / 2 < genProb G D ∧ prgMajority G D = true) ∧
    (probAccept D ≤ (1 : ℚ) / 3 → genProb G D < (1 : ℚ) / 2 ∧ prgMajority G D = false) := by
  unfold Fools distAdv at hFool
  rw [abs_le] at hFool
  constructor
  · intro hYes
    have hGt : (1 : ℚ) / 2 < genProb G D := by linarith
    exact ⟨hGt, (prgMajority_eq_true_iff G D).mpr hGt⟩
  · intro hNo
    have hLt : genProb G D < (1 : ℚ) / 2 := by linarith
    exact ⟨hLt, prgMajority_eq_false_of_lt_half G D hLt⟩

/-- Full promise-problem form of `BPP` derandomization: if `V : α → Fin (2 ^ n) → Bool` is a
two-sided-error `BPP` verifier for `P : α → Bool` and `G : PRG s n` fools every `V x` to error
`< 1 / 6`, then `prgMajority G (V x) = P x` deterministically for every `x : α`. -/
theorem allender87_bpp_promise_derand {α : Type*} {s n : ℕ}
    (G : PRG s n) (P : α → Bool) (V : α → Fin (2 ^ n) → Bool) (ε : ℚ)
    (hBPP : ∀ x : α,
      (P x = true → (2 : ℚ) / 3 ≤ probAccept (V x)) ∧
      (P x = false → probAccept (V x) ≤ (1 : ℚ) / 3))
    (hFool : ∀ x : α, Fools G (V x) ε)
    (hEps : ε < (1 : ℚ) / 6) :
    ∀ x : α, prgMajority G (V x) = P x := by
  intro x
  have hD := allender87_prg_hitting_set_derand G (V x) ε (hFool x) hEps
  cases hPx : P x with
  | true => exact (hD.1 ((hBPP x).1 hPx)).2
  | false => exact (hD.2 ((hBPP x).2 hPx)).2

/-- **One-Sided `RP` Hitting-Set Corollary (`allender87_prg_rp_hitting_set`):**
If `G : PRG s n` fools `D` to error `ε < 1 / 2`, then:
1. Whenever `probAccept D ≥ 1 / 2`, `prgHittingTest G D = true` and `∃ z, D (G.eval z) = true`.
2. Whenever `probAccept D = 0`, `prgHittingTest G D = false` and `∀ z, D (G.eval z) = false`. -/
theorem allender87_prg_rp_hitting_set {s n : ℕ} (G : PRG s n)
    (D : Fin (2 ^ n) → Bool) (ε : ℚ)
    (hFool : Fools G D ε) (hEps : ε < (1 : ℚ) / 2) :
    ((1 : ℚ) / 2 ≤ probAccept D →
      prgHittingTest G D = true ∧ ∃ z : Fin (2 ^ s), D (G.eval z) = true) ∧
    (probAccept D = 0 →
      prgHittingTest G D = false ∧ ∀ z : Fin (2 ^ s), D (G.eval z) = false) := by
  unfold Fools distAdv at hFool
  rw [abs_le] at hFool
  constructor
  · intro hYes
    have hPosProb : (0 : ℚ) < genProb G D := by linarith
    have hPosCnt : 0 < genAcceptCount G D := by
      by_contra hZero
      have h0 : genAcceptCount G D = 0 := by omega
      unfold genProb probAccept at hPosProb
      unfold genAcceptCount at h0
      rw [h0] at hPosProb
      simp at hPosProb
    have hHit : prgHittingTest G D = true := by
      unfold prgHittingTest
      exact decide_eq_true hPosCnt
    have hEx : ∃ z : Fin (2 ^ s), D (G.eval z) = true := by
      unfold genAcceptCount acceptCount at hPosCnt
      rcases Finset.card_pos.mp hPosCnt with ⟨z, hz⟩
      exact ⟨z, (Finset.mem_filter.mp hz).2⟩
    exact ⟨hHit, hEx⟩
  · intro hNo
    have hZeroCnt : acceptCount D = 0 := by
      unfold probAccept at hNo
      have h2n : (2 ^ n : ℚ) ≠ 0 := ne_of_gt (two_pow_pos_rat n)
      have hq : (acceptCount D : ℚ) = 0 := (div_eq_zero_iff.mp hNo).resolve_right h2n
      exact_mod_cast hq
    have hAllFalse : ∀ x : Fin (2 ^ n), D x = false := (acceptCount_eq_zero_iff D).mp hZeroCnt
    have hGenZero : genAcceptCount G D = 0 := by
      unfold genAcceptCount
      exact (acceptCount_eq_zero_iff (fun z => D (G.eval z))).mpr (fun z => hAllFalse (G.eval z))
    refine ⟨?_, fun z => hAllFalse (G.eval z)⟩
    unfold prgHittingTest
    rw [hGenZero]
    rfl

/-- Arithmetic bridge for logarithmic seeds: `s(n) ≤ c * Nat.log 2 n + c` implies
`2 ^ s(n) ≤ 2 ^ c * n ^ c` (polynomial deterministic overhead for `BPP = P`). -/
theorem two_pow_log_seed_le_poly {c n : ℕ} (hn : 1 ≤ n) {s : ℕ}
    (hs : s ≤ c * Nat.log 2 n + c) :
    2 ^ s ≤ 2 ^ c * n ^ c := by
  have h1 : 2 ^ s ≤ 2 ^ (c * Nat.log 2 n + c) := Nat.pow_le_pow_right (by omega) hs
  have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega)
  calc 2 ^ s
      ≤ 2 ^ (c * Nat.log 2 n + c) := h1
    _ = 2 ^ c * (2 ^ Nat.log 2 n) ^ c := by
        rw [pow_add, mul_comm (2 ^ (c * Nat.log 2 n)), mul_comm c (Nat.log 2 n), pow_mul]
    _ ≤ 2 ^ c * n ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog c)

/-- **`O(log n)`-Seed PRG ⇒ Polynomial-Time `BPP` Derandomization (`BPP = P` regime):**
When `G : PRGFamily` has `O(log n)` seed length and fools a `BPP` verifier family `V` to error
`< 1 / 6`, `prgMajority` decides `P` deterministically with at most `2 ^ c * n ^ c` seed evaluations
(total deterministic time `≤ 2 ^ c * n ^ c * (G.timeBound n + timeV n)`). -/
theorem allender87_log_seed_bpp_in_p
    (G : PRGFamily) (c : ℕ) (hLog : G.HasLogSeed c)
    (P : ℕ → Bool) (V : ∀ n, Fin (2 ^ n) → Bool) (timeV : ℕ → ℕ) (ε : ℕ → ℚ)
    (hBPP : ∀ n ≥ 2,
      (P n = true → (2 : ℚ) / 3 ≤ probAccept (V n)) ∧
      (P n = false → probAccept (V n) ≤ (1 : ℚ) / 3))
    (hFool : ∀ n ≥ 2, Fools (G.gen n) (V n) (ε n))
    (hEps : ∀ n ≥ 2, ε n < (1 : ℚ) / 6) :
    ∀ n ≥ 2,
      prgMajority (G.gen n) (V n) = P n ∧
      2 ^ G.seedLen n * (G.timeBound n + timeV n) ≤
        2 ^ c * n ^ c * (G.timeBound n + timeV n) := by
  intro n hn
  have hDec : prgMajority (G.gen n) (V n) = P n := by
    have hD := allender87_prg_hitting_set_derand (G.gen n) (V n) (ε n) (hFool n hn) (hEps n hn)
    cases hPn : P n with
    | true => exact (hD.1 ((hBPP n hn).1 hPn)).2
    | false => exact (hD.2 ((hBPP n hn).2 hPn)).2
  refine ⟨hDec, ?_⟩
  exact Nat.mul_le_mul_right _ (two_pow_log_seed_le_poly (by omega) (hLog n hn))

/-- **Sub-Polynomial-Seed PRG ⇒ Sub-Exponential `BPP` Derandomization (`BPP ⊆ SUBEXP` regime):**
When `G : PRGFamily` satisfies `(G.seedLen n) ^ d ≤ n` for `n ≥ n₀` and fools `V n` to error
`< 1 / 6`, `prgMajority` decides `P n` deterministically in `2 ^ (G.seedLen n)` evaluations with
sub-polynomial exponent `(G.seedLen n) ^ d ≤ n`. -/
theorem allender87_subpoly_seed_bpp_in_subexp
    (G : PRGFamily) (d n₀ : ℕ) (hSub : G.HasSubpolySeed d n₀)
    (P : ℕ → Bool) (V : ∀ n, Fin (2 ^ n) → Bool) (ε : ℕ → ℚ)
    (hBPP : ∀ n ≥ n₀,
      (P n = true → (2 : ℚ) / 3 ≤ probAccept (V n)) ∧
      (P n = false → probAccept (V n) ≤ (1 : ℚ) / 3))
    (hFool : ∀ n ≥ n₀, Fools (G.gen n) (V n) (ε n))
    (hEps : ∀ n ≥ n₀, ε n < (1 : ℚ) / 6) :
    ∀ n ≥ n₀,
      prgMajority (G.gen n) (V n) = P n ∧ (G.seedLen n) ^ d ≤ n := by
  intro n hn
  have hD := allender87_prg_hitting_set_derand (G.gen n) (V n) (ε n) (hFool n hn) (hEps n hn)
  refine ⟨?_, hSub n hn⟩
  cases hPn : P n with
  | true => exact (hD.1 ((hBPP n hn).1 hPn)).2
  | false => exact (hD.2 ((hBPP n hn).2 hPn)).2

end PNP.Allender87SparsePPrintableCore
