/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.SaptharishiT18UPTDegreeAndWidthCore

/-!
# Basis Isolating Weight Assignments and Quasipolynomial Hitting Sets (`Theorems 1.1` and `5.8`)

This module formalizes the quasipolynomial black-box hitting set construction for non-commutative
`UPT` and commutative `UPT-SML` circuits from Section 5 and Appendix C of Ramprasad Saptharishi and
Anamay Tengse, *"Quasipolynomial Hitting Sets for Circuits with Restricted Parse Trees"*
(*FSTTCS 2018*, LIPIcs Vol. 122, pp. 6:1–6:19, `doi:10.4230/LIPIcs.FSTTCS.2018.6`; full version
`arXiv:1709.03068v2`):

1. **Pure-`Nat` Erdős Prime-Counting Lower Bound (`Section 1`):**
   - Proves `piCount (4 * (B + 2) ^ 2) ≥ B + 1` via Kummer/central-binomial factorization bounds
     (`4^K ≤ (2K + 1) * centralBinom K`) in elementary `Nat` arithmetic with zero real analysis.
2. **Basis Isolating Weight Assignments (`Definition 5.2`, `Lemmas 5.3` & `5.5`, `Section 2`):**
   - Defines global lexicographic weight comparison `wtLt`, monomial separation modulo small primes
     (`lemma55_sparse_poly_pit`, avoiding at most `Nat.choose r 2 * (d * n)` bad primes), `IsBIWA`,
     and non-vanishing preservation under `mvSubst` (`lemma53_biwa_preserve_nonzero`).
3. **Subspace and Variable-Disjoint Product Closure (`Lemmas 5.6`–`5.7`, `Section 3`):**
   - Proves `lemma56_biwa_of_subspaces` via greedy minimum-weight basis extraction in `Fin s → F`
     and `lemma57_biwa_of_products` for variable-disjoint set-multilinear product spaces.
4. **Black-Box Hitting Sets for `UPT-SML` and `UPT` Circuits (`Theorems 5.8` & `1.1`, `Sections 4`–`5`):**
   - Constructs the explicit hitting set `biwaHittingSet` over any `[Field F]` and grid `A : Finset F`
     with `A.card ≥ d * max n M + 1`, proving `theorem58_biwa_uptSML_hitting_set` and lifting
     through `theorem14_to_uptSML` and `evalNCMat_fsScalarMat` to `theorem11_upt_hitting_set`.
-/

set_option autoImplicit false

namespace PNP.SaptharishiT18BIWAHittingSetTheorem

open scoped BigOperators
open PNP.Nisan91NonCommABPCore
open PNP.SaptharishiT18UPTFoundationsCore
open PNP.SaptharishiT18UPTDepthReductionCore
open PNP.SaptharishiT18UPTDegreeAndWidthCore

/-! ## Section 1: Pure-`Nat` Erdős Prime-Counting Lower Bound -/

/-- Number of prime numbers `p ≤ M`. -/
def piCount (M : Nat) : Nat :=
  ((Finset.range (M + 1)).filter Nat.Prime).card

/-- Explicit pure-`Nat` Erdős prime-search upper bound `4 * (B + 2) ^ 2` guaranteeing at least
`B + 1` primes `≤ erdosBound B`. -/
def erdosBound (B : Nat) : Nat :=
  4 * (B + 2) ^ 2

private theorem four_mul_sq_le_two_pow (u : Nat) (hu : 2 ≤ u) : 4 * u ^ 2 ≤ 2 ^ (2 * u) := by
  induction u with
  | zero => omega
  | succ k ih =>
      rcases eq_or_lt_of_le hu with heq | hgt
      · have hk : k = 1 := by omega
        subst hk; norm_num
      · have ihk := ih (by omega)
        have hstep : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
        calc
          4 * (k + 1) ^ 2 ≤ 4 * (4 * k ^ 2) := Nat.mul_le_mul_left 4 hstep
          _ ≤ 4 * 2 ^ (2 * k) := Nat.mul_le_mul_left 4 ihk
          _ = 2 ^ (2 * (k + 1)) := by rw [Nat.mul_add, Nat.pow_add]; ring

private theorem four_mul_sq_add_one_lt_two_pow (u : Nat) (hu : 2 ≤ u) :
    4 * u ^ 2 + 1 < 2 ^ (2 * u + 1) := by
  have h1 := four_mul_sq_le_two_pow u hu
  have h2 : 1 < 2 ^ (2 * u) := by
    have hpow : 2 ^ 4 ≤ 2 ^ (2 * u) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsum : 4 * u ^ 2 + 1 < 2 ^ (2 * u) + 2 ^ (2 * u) := by omega
  have hpow2 : 2 ^ (2 * u) + 2 ^ (2 * u) = 2 ^ (2 * u + 1) := by
    rw [Nat.pow_succ]; omega
  omega

private theorem two_mul_sq_sub_add_one_lt (u : Nat) (hu : 2 ≤ u) :
    2 * u + 1 + 2 * u * (u - 2) < 4 * u ^ 2 := by
  have h1 : 2 * u * (u - 2) + 4 * u = 2 * u * u := by
    calc
      2 * u * (u - 2) + 4 * u = 2 * u * (u - 2) + 2 * u * 2 := by ring
      _ = 2 * u * ((u - 2) + 2) := by rw [← Nat.mul_add]
      _ = 2 * u * u := by rw [Nat.sub_add_cancel hu]
  have hsq : u ^ 2 = u * u := by ring
  nlinarith

/-- **Pure-`Nat` Erdős Prime-Counting Bound (`pi_lower_bound_4B2`):**
There are at least `B + 1` primes `p ≤ 4 * (B + 2) ^ 2`. -/
theorem pi_lower_bound_4B2 (B : Nat) : B + 1 ≤ piCount (erdosBound B) := by
  by_contra hlt
  have hle : piCount (erdosBound B) ≤ B := by omega
  set u := B + 2
  have hu : 2 ≤ u := by omega
  set K := 2 * u ^ 2
  have hM : erdosBound B = 2 * K := by
    dsimp [erdosBound, u, K]; ring
  have hK_pos : 0 < K := by dsimp [K]; positivity
  have h2K_pos : 0 < 2 * K := by omega
  have hfour := Nat.four_pow_le_two_mul_add_one_mul_centralBinom K
  have hprod := Nat.prod_pow_factorization_centralBinom K
  have hprod_prime :
      Nat.centralBinom K =
        ∏ p ∈ (Finset.range (2 * K + 1)).filter Nat.Prime,
          p ^ (Nat.centralBinom K).factorization p := by
    nth_rw 1 [← hprod]
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · simp [hp]
    · simp [hp, Nat.factorization_eq_zero_of_not_prime]
  have hfactor_le : ∀ p ∈ (Finset.range (2 * K + 1)).filter Nat.Prime,
      p ^ (Nat.centralBinom K).factorization p ≤ erdosBound B := by
    intro p _
    rw [hM, Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le h2K_pos
  have hcb_le : Nat.centralBinom K ≤ (erdosBound B) ^ (piCount (erdosBound B)) := by
    rw [hprod_prime]
    have h1 : ∏ p ∈ (Finset.range (2 * K + 1)).filter Nat.Prime,
        p ^ (Nat.centralBinom K).factorization p ≤
        ∏ _p ∈ (Finset.range (2 * K + 1)).filter Nat.Prime, erdosBound B :=
      Finset.prod_le_prod hfactor_le
    simpa [hM, piCount] using h1
  have hM_pos : 1 ≤ erdosBound B := by dsimp [erdosBound]; nlinarith
  have hpow_le : (erdosBound B) ^ (piCount (erdosBound B)) ≤ (erdosBound B) ^ B :=
    Nat.pow_le_pow_right hM_pos hle
  have hmain : 4 ^ K ≤ (erdosBound B + 1) * (erdosBound B) ^ B := by
    refine le_trans hfour ?_
    rw [← hM]
    exact Nat.mul_le_mul_left (erdosBound B + 1) (le_trans hcb_le hpow_le)
  have h4_eq : 4 ^ K = 2 ^ (4 * u ^ 2) := by
    have : 4 = 2 ^ 2 := by norm_num
    rw [this, ← Nat.pow_mul]
    congr 1; dsimp [K]; ring
  have hB_eq : B = u - 2 := by dsimp [u]; omega
  have hM_sq : erdosBound B = 4 * u ^ 2 := by dsimp [erdosBound, u]
  have h_upper : (erdosBound B + 1) * (erdosBound B) ^ B < 2 ^ (4 * u ^ 2) := by
    rw [hM_sq, hB_eq]
    have hlt1 := four_mul_sq_add_one_lt_two_pow u hu
    have hle2 : (4 * u ^ 2) ^ (u - 2) ≤ (2 ^ (2 * u)) ^ (u - 2) :=
      Nat.pow_le_pow_left (four_mul_sq_le_two_pow u hu) (u - 2)
    have hpos2 : 0 < (2 ^ (2 * u)) ^ (u - 2) := Nat.pow_pos (Nat.pow_pos (by omega))
    calc
      (4 * u ^ 2 + 1) * (4 * u ^ 2) ^ (u - 2)
          ≤ (4 * u ^ 2 + 1) * (2 ^ (2 * u)) ^ (u - 2) := Nat.mul_le_mul_left _ hle2
      _ < 2 ^ (2 * u + 1) * (2 ^ (2 * u)) ^ (u - 2) := Nat.mul_lt_mul_of_pos_right hlt1 hpos2
      _ = 2 ^ (2 * u + 1 + 2 * u * (u - 2)) := by rw [← Nat.pow_mul, ← Nat.pow_add]
      _ < 2 ^ (4 * u ^ 2) := Nat.pow_lt_pow_right (by omega) (two_mul_sq_sub_add_one_lt u hu)
  omega

/-- Any set `S : Finset Nat` of size `≤ B` avoids at least one prime `p ≤ erdosBound B`. -/
theorem exists_prime_le_erdosBound_not_mem (B : Nat) (S : Finset Nat) (hS : S.card ≤ B) :
    ∃ p : Nat, p ≤ erdosBound B ∧ p.Prime ∧ p ∉ S := by
  by_contra hall
  push Not at hall
  have hsub : (Finset.range (erdosBound B + 1)).filter Nat.Prime ⊆ S := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact hall p (Nat.lt_succ_iff.mp hp.1) hp.2
  have hcard := Finset.card_le_card hsub
  have hpi := pi_lower_bound_4B2 B
  change (piCount (erdosBound B)) ≤ S.card at hcard
  omega

/-- Any nonzero natural number `< 2 ^ L` has strictly fewer than `L` prime factors
(and in particular `m.primeFactors.card ≤ L`). -/
theorem primeFactors_card_le_of_lt_pow {m L : Nat} (hm0 : m ≠ 0) (hlt : m < 2 ^ L) :
    m.primeFactors.card ≤ L := by
  have hprod_le : ∏ _p ∈ m.primeFactors, 2 ≤ ∏ p ∈ m.primeFactors, p :=
    Finset.prod_le_prod fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hdvd : ∏ p ∈ m.primeFactors, p ∣ m := Nat.prod_primeFactors_dvd m
  have hle_m : ∏ p ∈ m.primeFactors, p ≤ m := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd
  have hpow : 2 ^ m.primeFactors.card ≤ m := by
    simpa [Finset.prod_const] using le_trans hprod_le hle_m
  by_contra hgt
  have hleL : L ≤ m.primeFactors.card := by omega
  have h2L : 2 ^ L ≤ 2 ^ m.primeFactors.card := Nat.pow_le_pow_right (by omega) hleL
  omega

/-! ## Section 2: Lexicographic Weight Order, Monomial Separation (`Lemma 5.5`), and `IsBIWA` -/

/-- Global lexicographic strict order on `Fin k → Nat` comparing coordinates from `0` upward. -/
def wtLt {k : Nat} (a b : Fin k → Nat) : Prop :=
  ∃ r : Fin k, (∀ i : Fin k, i < r → a i = b i) ∧ a r < b r

private instance {k : Nat} (a b : Fin k → Nat) : Decidable (wtLt a b) :=
  inferInstanceAs (Decidable (∃ r : Fin k, (∀ i : Fin k, i < r → a i = b i) ∧ a r < b r))

private theorem wtLt_irrefl {k : Nat} (a : Fin k → Nat) : ¬ wtLt a a := by
  rintro ⟨r, _, hr⟩
  omega

private theorem wtLt_trans {k : Nat} {a b c : Fin k → Nat}
    (hab : wtLt a b) (hbc : wtLt b c) : wtLt a c := by
  rcases hab with ⟨r₁, heq₁, hlt₁⟩
  rcases hbc with ⟨r₂, heq₂, hlt₂⟩
  rcases lt_trichotomy r₁ r₂ with h12 | rfl | h21
  · refine ⟨r₁, fun i hi => ?_, ?_⟩
    · rw [heq₁ i hi, heq₂ i (lt_trans hi h12)]
    · rw [← heq₂ r₁ h12]; exact hlt₁
  · refine ⟨r₁, fun i hi => (heq₁ i hi).trans (heq₂ i hi), lt_trans hlt₁ hlt₂⟩
  · refine ⟨r₂, fun i hi => ?_, ?_⟩
    · rw [heq₁ i (lt_trans hi h21), heq₂ i hi]
    · rw [heq₁ r₂ h21]; exact hlt₂

private theorem wtLt_trichotomous {k : Nat} (a b : Fin k → Nat) :
    wtLt a b ∨ a = b ∨ wtLt b a := by
  by_cases heq : a = b
  · exact Or.inr (Or.inl heq)
  · have hdiff : ∃ r : Fin k, a r ≠ b r := by
      by_contra hall
      push Not at hall
      exact heq (funext hall)
    let S : Finset (Fin k) := Finset.univ.filter fun r => a r ≠ b r
    have hS : S.Nonempty := by
      rcases hdiff with ⟨r, hr⟩
      exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hr⟩⟩
    let r := S.min' hS
    have hr_mem : r ∈ S := Finset.min'_mem S hS
    have hr_ne : a r ≠ b r := (Finset.mem_filter.mp hr_mem).2
    have hpref : ∀ i : Fin k, i < r → a i = b i := by
      intro i hi
      by_contra hne
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
      have hle := Finset.min'_le S i hi_mem
      exact (not_le_of_gt hi) hle
    rcases lt_trichotomy (a r) (b r) with hlt | heqr | hgt
    · exact Or.inl ⟨r, hpref, hlt⟩
    · exact absurd heqr hr_ne
    · exact Or.inr (Or.inr ⟨r, fun i hi => (hpref i hi).symm, hgt⟩)

private theorem wtLt_add_of_lt_of_le {k : Nat} {a₁ a₂ b₁ b₂ : Fin k → Nat}
    (ha : wtLt a₁ a₂) (hb : wtLt b₁ b₂ ∨ b₁ = b₂) :
    wtLt (fun i => a₁ i + b₁ i) (fun i => a₂ i + b₂ i) := by
  rcases ha with ⟨r₁, haeq, halt⟩
  rcases hb with ⟨r₂, hbeq, hblt⟩ | rfl
  · rcases lt_trichotomy r₁ r₂ with h12 | rfl | h21
    · refine ⟨r₁, fun i hi => by dsimp only; rw [haeq i hi, hbeq i (lt_trans hi h12)], ?_⟩
      dsimp only; rw [hbeq r₁ h12]; omega
    · refine ⟨r₁, fun i hi => by dsimp only; rw [haeq i hi, hbeq i hi], by dsimp only; omega⟩
    · refine ⟨r₂, fun i hi => by dsimp only; rw [haeq i (lt_trans hi h21), hbeq i hi], ?_⟩
      dsimp only; rw [haeq r₂ h21]; omega
  · refine ⟨r₁, fun i hi => by dsimp only; rw [haeq i hi], by dsimp only; omega⟩

private theorem wtLt_snoc {k : Nat} {a b : Fin k → Nat} (c₁ c₂ : Nat)
    (h : wtLt a b) : wtLt (Fin.snoc a c₁) (Fin.snoc b c₂) := by
  rcases h with ⟨r, heq, hlt⟩
  refine ⟨r.castSucc, fun i hi => ?_, ?_⟩
  · have hi_lt : i.val < k := by have := r.isLt; have := Fin.lt_def.mp hi; simp at this; omega
    have hi_eq : i = (⟨i.val, hi_lt⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hi_eq, Fin.snoc_castSucc, Fin.snoc_castSucc]
    exact heq ⟨i.val, hi_lt⟩ (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hi))
  · simp only [Fin.snoc_castSucc]
    exact hlt

private theorem exists_min_wt_on {α : Type*} {k : Nat} (f : α → (Fin k → Nat))
    (S : Finset α) (hS : S.Nonempty) :
    ∃ m₀ ∈ S, ∀ m ∈ S, wtLt (f m₀) (f m) ∨ f m₀ = f m := by
  classical
  induction S using Finset.induction_on with
  | empty => simp at hS
  | insert a T ha ih =>
      by_cases hT : T.Nonempty
      · rcases ih hT with ⟨m₁, hm₁, hmin₁⟩
        rcases wtLt_trichotomous (f a) (f m₁) with hlt | heq | hgt
        · refine ⟨a, Finset.mem_insert_self a T, fun m hm => ?_⟩
          rcases Finset.mem_insert.mp hm with rfl | hmT
          · exact Or.inr rfl
          · rcases hmin₁ m hmT with h1 | h1
            · exact Or.inl (wtLt_trans hlt h1)
            · exact Or.inl (h1 ▸ hlt)
        · refine ⟨a, Finset.mem_insert_self a T, fun m hm => ?_⟩
          rcases Finset.mem_insert.mp hm with rfl | hmT
          · exact Or.inr rfl
          · rw [heq]; exact hmin₁ m hmT
        · refine ⟨m₁, Finset.mem_insert_of_mem hm₁, fun m hm => ?_⟩
          rcases Finset.mem_insert.mp hm with rfl | hmT
          · exact Or.inl hgt
          · exact hmin₁ m hmT
      · rw [Finset.not_nonempty_iff_eq_empty] at hT
        subst hT
        refine ⟨a, Finset.mem_insert_self a ∅, fun m hm => ?_⟩
        rw [Finset.mem_singleton.mp hm]
        exact Or.inr rfl

/-- Vector weight of a commutative monomial `m : Fin d × Fin n →₀ Nat` under a variable weight
assignment `wt : Fin d × Fin n → (Fin k → Nat)`. -/
def monVecWt {d n k : Nat} (wt : Fin d × Fin n → (Fin k → Nat))
    (m : Fin d × Fin n →₀ Nat) : Fin k → Nat :=
  fun r => ∑ v : Fin d × Fin n, m v * wt v r

private theorem monVecWt_add {d n k : Nat} (wt : Fin d × Fin n → (Fin k → Nat))
    (m₁ m₂ : Fin d × Fin n →₀ Nat) :
    monVecWt wt (m₁ + m₂) = fun r => monVecWt wt m₁ r + monVecWt wt m₂ r := by
  funext r
  simp only [monVecWt, Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Scalar weight of a commutative monomial `m` under `w : Fin d × Fin n → Nat`. -/
def monWeight {d n : Nat} (w : Fin d × Fin n → Nat) (m : Fin d × Fin n →₀ Nat) : Nat :=
  ∑ v : Fin d × Fin n, m v * w v

/-- Binary bit weight `2 ^ (i * n + j)` of variable `(i, j) : Fin d × Fin n`. -/
def baseWeight {d n : Nat} (v : Fin d × Fin n) : Nat :=
  2 ^ (v.1.val * n + v.2.val)

/-- Full integer binary weight of monomial `m : Fin d × Fin n →₀ Nat`. -/
def fullWeight {d n : Nat} (m : Fin d × Fin n →₀ Nat) : Nat :=
  monWeight baseWeight m

/-- Prime-reduced weight `2 ^ (i * n + j) % p` of variable `(i, j)`. -/
def modWeight {d n : Nat} (p : Nat) (v : Fin d × Fin n) : Nat :=
  baseWeight v % p

/-- Predicate expressing that monomial `m` is multilinear (`m v ≤ 1` for every variable `v`). -/
def IsMultilinearMon {d n : Nat} (m : Fin d × Fin n →₀ Nat) : Prop :=
  ∀ v : Fin d × Fin n, m v ≤ 1

private theorem isSMLMonomial_multilinear {d n : Nat} {S : Finset (Fin d)}
    {m : Fin d × Fin n →₀ Nat} (hm : IsSMLMonomial S m) : IsMultilinearMon m := by
  intro ⟨i, j⟩
  by_cases hi : i ∈ S
  · have h1 := hm.1 i hi
    have hle : m (i, j) ≤ ∑ j' : Fin n, m (i, j') :=
      Finset.single_le_sum (f := fun j' => m (i, j'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    omega
  · rw [hm.2 i hi j]; omega

private theorem baseWeight_idx_lt {d n : Nat} (v : Fin d × Fin n) :
    v.1.val * n + v.2.val < d * n := by
  have hi : v.1.val < d := v.1.isLt
  have hj : v.2.val < n := v.2.isLt
  have h1 : v.1.val * n + v.2.val < v.1.val * n + n := Nat.add_lt_add_left hj _
  have h2 : v.1.val * n + n = (v.1.val + 1) * n := by ring
  have h3 : (v.1.val + 1) * n ≤ d * n := Nat.mul_le_mul_right n hi
  omega

private theorem baseWeight_idx_inj {d n : Nat} {u v : Fin d × Fin n}
    (h : u.1.val * n + u.2.val = v.1.val * n + v.2.val) : u = v := by
  have hu := u.2.isLt
  have hv := v.2.isLt
  have hq : (u.1.val * n + u.2.val) / n = (v.1.val * n + v.2.val) / n := congrArg (· / n) h
  have hr : (u.1.val * n + u.2.val) % n = (v.1.val * n + v.2.val) % n := congrArg (· % n) h
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hu
  rw [Nat.mul_comm u.1.val n, Nat.mul_comm v.1.val n, Nat.mul_add_div hn_pos,
    Nat.mul_add_div hn_pos, Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hv] at hq
  rw [Nat.mul_comm u.1.val n, Nat.mul_comm v.1.val n, Nat.mul_add_mod, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at hr
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext hr)

private theorem sum_pow_two_lt (K : Nat) :
    ∑ i : Fin K, 2 ^ i.val < 2 ^ K := by
  induction K with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [Nat.pow_succ]
      omega

private theorem fullWeight_lt_pow {d n : Nat} {m : Fin d × Fin n →₀ Nat}
    (hm : IsMultilinearMon m) : fullWeight m < 2 ^ (d * n) := by
  classical
  let idx : Fin d × Fin n ↪ Fin (d * n) :=
    { toFun := fun v => ⟨v.1.val * n + v.2.val, baseWeight_idx_lt v⟩
      inj' := fun u v h => baseWeight_idx_inj (congrArg Fin.val h) }
  have hle : fullWeight m ≤ ∑ k : Fin (d * n), 2 ^ k.val := by
    unfold fullWeight monWeight baseWeight
    have h1 : (∑ v : Fin d × Fin n, m v * 2 ^ (v.1.val * n + v.2.val)) ≤
        ∑ v : Fin d × Fin n, 2 ^ (v.1.val * n + v.2.val) := by
      refine Finset.sum_le_sum fun v _ => ?_
      have hmv := hm v
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmv with h0 | h1
      · simp [h0]
      · simp [h1]
    have himg : (∑ v : Fin d × Fin n, 2 ^ (v.1.val * n + v.2.val)) =
        ∑ k ∈ Finset.univ.image idx, 2 ^ k.val := by
      rw [Finset.sum_image (fun a _ b _ h => idx.injective h)]
      rfl
    refine le_trans h1 (le_trans himg.le ?_)
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
    intro _ _ _; exact Nat.zero_le _
  exact lt_of_le_of_lt hle (sum_pow_two_lt (d * n))

private theorem fullWeight_inj_of_multilinear {d n : Nat} {m₁ m₂ : Fin d × Fin n →₀ Nat}
    (hm₁ : IsMultilinearMon m₁) (hm₂ : IsMultilinearMon m₂)
    (hne : m₁ ≠ m₂) : fullWeight m₁ ≠ fullWeight m₂ := by
  classical
  have hdiff : ∃ v : Fin d × Fin n, m₁ v ≠ m₂ v := by
    by_contra hall
    push Not at hall
    exact hne (Finsupp.ext hall)
  let S : Finset (Fin d × Fin n) := Finset.univ.filter fun v => m₁ v ≠ m₂ v
  have hS : S.Nonempty := by
    rcases hdiff with ⟨v, hv⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  let idxFn : Fin d × Fin n → Nat := fun v => v.1.val * n + v.2.val
  let Kset := S.image idxFn
  have hK : Kset.Nonempty := hS.image idxFn
  let kmax := Kset.max' hK
  have hkmax_mem : kmax ∈ Kset := Finset.max'_mem Kset hK
  rcases Finset.mem_image.mp hkmax_mem with ⟨v₀, hv₀S, hv₀_eq⟩
  have habove : ∀ v : Fin d × Fin n, kmax < idxFn v → m₁ v = m₂ v := by
    intro v hv_gt
    by_contra hne_v
    have hv_mem : idxFn v ∈ Kset :=
      Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne_v⟩, rfl⟩
    have hle := Finset.le_max' Kset (idxFn v) hv_mem
    omega
  have hsplit : ∀ m : Fin d × Fin n →₀ Nat,
      fullWeight m =
        (∑ v ∈ Finset.univ.filter (fun v => idxFn v < kmax), m v * 2 ^ idxFn v) +
        m v₀ * 2 ^ kmax +
        (∑ v ∈ Finset.univ.filter (fun v => kmax < idxFn v), m v * 2 ^ idxFn v) := by
    intro m
    unfold fullWeight monWeight baseWeight
    let P₁ : Fin d × Fin n → Prop := fun v => idxFn v < kmax
    let P₂ : Fin d × Fin n → Prop := fun v => idxFn v = kmax
    let P₃ : Fin d × Fin n → Prop := fun v => kmax < idxFn v
    have hpart : (Finset.univ : Finset (Fin d × Fin n)) =
        Finset.univ.filter P₁ ∪ Finset.univ.filter P₂ ∪ Finset.univ.filter P₃ := by
      ext v; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, P₁, P₂, P₃]
      constructor
      · intro _; rcases lt_trichotomy (idxFn v) kmax with h | h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · intro _; trivial
    have hd12 : Disjoint (Finset.univ.filter P₁) (Finset.univ.filter P₂) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P₁, P₂] at h1 h2
      exact absurd h2 (Nat.ne_of_lt h1)
    have hd123 : Disjoint (Finset.univ.filter P₁ ∪ Finset.univ.filter P₂)
        (Finset.univ.filter P₃) := by
      rw [Finset.disjoint_left]; intro v h1 h2
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, P₁, P₂, P₃] at h1 h2
      rcases h1 with h1 | h1
      · exact absurd (lt_trans h1 h2) (lt_irrefl _)
      · exact absurd h1 (Nat.ne_of_gt h2)
    have hv₀_sing : Finset.univ.filter P₂ = {v₀} := by
      ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, P₂]
      constructor
      · intro hv; exact baseWeight_idx_inj (hv.trans hv₀_eq.symm)
      · intro hv; subst hv; exact hv₀_eq
    have hunion :
        (∑ v : Fin d × Fin n, m v * 2 ^ idxFn v) =
          (∑ v ∈ Finset.univ.filter P₁, m v * 2 ^ idxFn v) +
          (∑ v ∈ Finset.univ.filter P₂, m v * 2 ^ idxFn v) +
          (∑ v ∈ Finset.univ.filter P₃, m v * 2 ^ idxFn v) := by
      nth_rw 1 [hpart, Finset.sum_union hd123, Finset.sum_union hd12]
    rw [hunion, hv₀_sing, Finset.sum_singleton, hv₀_eq]
  have htop_eq : (∑ v ∈ Finset.univ.filter (fun v => kmax < idxFn v), m₁ v * 2 ^ idxFn v) =
      ∑ v ∈ Finset.univ.filter (fun v => kmax < idxFn v), m₂ v * 2 ^ idxFn v := by
    refine Finset.sum_congr rfl fun v hv => ?_
    rw [habove v (Finset.mem_filter.mp hv).2]
  have hlow_lt : ∀ m : Fin d × Fin n →₀ Nat, IsMultilinearMon m →
      ∑ v ∈ Finset.univ.filter (fun v => idxFn v < kmax), m v * 2 ^ idxFn v < 2 ^ kmax := by
    intro m hm
    let idxK : {v : Fin d × Fin n // idxFn v < kmax} ↪ Fin kmax :=
      { toFun := fun v => ⟨idxFn v.1, v.2⟩
        inj' := fun a b h => Subtype.ext (baseWeight_idx_inj (congrArg Fin.val h)) }
    have h1 : (∑ v ∈ Finset.univ.filter (fun v => idxFn v < kmax), m v * 2 ^ idxFn v) ≤
        ∑ v ∈ Finset.univ.filter (fun v => idxFn v < kmax), 2 ^ idxFn v := by
      refine Finset.sum_le_sum fun v _ => ?_
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hm v) with h0 | h1
      · simp [h0]
      · simp [h1]
    have h2 : (∑ v ∈ Finset.univ.filter (fun v => idxFn v < kmax), 2 ^ idxFn v) =
        ∑ v : {v : Fin d × Fin n // idxFn v < kmax}, 2 ^ (idxK v).val :=
      Finset.sum_subtype (Finset.univ.filter (fun v => idxFn v < kmax))
        (fun v => by simp) (fun v => 2 ^ idxFn v)
    have himg : (∑ v ∈ Finset.univ.filter (fun v => idxFn v < kmax), 2 ^ idxFn v) =
        ∑ k ∈ (Finset.univ : Finset {v : Fin d × Fin n // idxFn v < kmax}).image idxK, 2 ^ k.val := by
      rw [Finset.sum_image (fun a _ b _ h => idxK.injective h)]
      exact h2
    have h3 : (∑ v ∈ Finset.univ.filter (fun v => idxFn v < kmax), 2 ^ idxFn v) ≤
        ∑ k : Fin kmax, 2 ^ k.val := by
      rw [himg]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) ?_
      intro _ _ _; exact Nat.zero_le _
    exact lt_of_le_of_lt (le_trans h1 h3) (sum_pow_two_lt kmax)
  have hlow₁ := hlow_lt m₁ hm₁
  have hlow₂ := hlow_lt m₂ hm₂
  have hv₀_ne : m₁ v₀ ≠ m₂ v₀ := (Finset.mem_filter.mp hv₀S).2
  have h1 := hm₁ v₀
  have h2 := hm₂ v₀
  rw [hsplit m₁, hsplit m₂, htop_eq]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h1 with h10 | h11 <;>
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h2 with h20 | h21
  · exact absurd (h10.trans h20.symm) hv₀_ne
  · rw [h10, h21, zero_mul, one_mul, add_zero]; omega
  · rw [h11, h20, one_mul, zero_mul, add_zero]; omega
  · exact absurd (h11.trans h21.symm) hv₀_ne

private theorem monWeight_modWeight_mod_eq {d n p : Nat} (m : Fin d × Fin n →₀ Nat) :
    monWeight (modWeight p) m % p = fullWeight m % p := by
  have haux : ∀ s : Finset (Fin d × Fin n),
      (∑ v ∈ s, m v * modWeight p v) % p = (∑ v ∈ s, m v * baseWeight v) % p := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Nat.add_mod,
          Nat.add_mod (m a * baseWeight a), ih, modWeight, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  exact haux Finset.univ

/-- Weight `modWeight p` separates a set `S` of multilinear monomials whenever `p` does not
divide `max (fullWeight m₁) (fullWeight m₂) - min (fullWeight m₁) (fullWeight m₂)` for any
distinct `m₁, m₂ ∈ S`. -/
def SeparatesMonomials {d n : Nat} (w : Fin d × Fin n → Nat)
    (S : Finset (Fin d × Fin n →₀ Nat)) : Prop :=
  ∀ m₁ ∈ S, ∀ m₂ ∈ S, m₁ ≠ m₂ → monWeight w m₁ ≠ monWeight w m₂

private theorem card_pairs_lt (r : Nat) :
    ((Finset.univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)).card = Nat.choose r 2 := by
  induction r with
  | zero => simp
  | succ k ih =>
      have hdecomp :
          ((Finset.univ : Finset (Fin (k + 1) × Fin (k + 1))).filter (fun p => p.1 < p.2)) =
          ((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).image
              (fun p => (p.1.castSucc, p.2.castSucc)) ∪
            (Finset.univ : Finset (Fin k)).image (fun i => (i.castSucc, Fin.last k)) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · intro hab
          have hbl : b.val ≤ k := Nat.le_of_lt_succ b.isLt
          rcases eq_or_lt_of_le hbl with hblast | hb_lt
          · right
            have ha_lt : a.val < k := lt_of_lt_of_eq (Fin.lt_def.mp hab) hblast
            exact ⟨⟨a.val, ha_lt⟩, Fin.ext rfl, Fin.ext hblast.symm⟩
          · left
            have ha_lt : a.val < k := lt_trans (Fin.lt_def.mp hab) hb_lt
            refine ⟨(⟨a.val, ha_lt⟩, ⟨b.val, hb_lt⟩), ?_, Fin.ext rfl, Fin.ext rfl⟩
            exact Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hab)
        · rintro (⟨⟨x, y⟩, hxy, rfl, rfl⟩ | ⟨i, rfl, rfl⟩)
          · exact Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hxy)
          · exact Fin.lt_def.mpr i.isLt
      have hdisj : Disjoint
          (((Finset.univ : Finset (Fin k × Fin k)).filter (fun p => p.1 < p.2)).image
            (fun p => (p.1.castSucc, p.2.castSucc)))
          ((Finset.univ : Finset (Fin k)).image (fun i => (i.castSucc, Fin.last k))) := by
        rw [Finset.disjoint_left]
        rintro ⟨a, b⟩ h1 h2
        simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
        rcases h1 with ⟨⟨_, y⟩, _, _, hb1⟩
        rcases h2 with ⟨_, _, _, hb2⟩
        have hb1v : y.val = b.val := congrArg Fin.val hb1
        have hb2v : k = b.val := congrArg Fin.val hb2
        have := y.isLt
        omega
      have hinj1 : Function.Injective (fun p : Fin k × Fin k => (p.1.castSucc, p.2.castSucc)) := by
        rintro ⟨x₁, x₂⟩ ⟨y₁, y₂⟩ h
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      have hinj2 : Function.Injective (fun i : Fin k => (i.castSucc, Fin.last k)) := by
        intro x y h
        simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at h
        exact Fin.ext h.1
      rw [hdecomp, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj1,
        Finset.card_image_of_injective _ hinj2, ih, Finset.card_fin, Nat.choose_succ_succ,
        Nat.choose_one_right, Nat.add_comm]

/-- Bad primes for separating multilinear monomials `S` via `modWeight p`. -/
noncomputable def badPrimesForSet {d n : Nat} (S : Finset (Fin d × Fin n →₀ Nat)) : Finset Nat :=
  let e := S.equivFin
  ((Finset.univ : Finset (Fin S.card × Fin S.card)).filter (fun p => p.1 < p.2)).biUnion
    fun p =>
      let m₁ := (e.symm p.1).1
      let m₂ := (e.symm p.2).1
      (max (fullWeight m₁) (fullWeight m₂) - min (fullWeight m₁) (fullWeight m₂)).primeFactors

/-- **`Lemma 5.5` (`lem:sparse-poly-pit`):**
For any set `S` of `r` multilinear monomials over `Fin d × Fin n`, at most `Nat.choose r 2 * (d * n)`
primes `p` fail to separate `S` under `modWeight p`, and any prime `p ∉ badPrimesForSet S`
separates `S`. -/
theorem lemma55_sparse_poly_pit {d n : Nat} (S : Finset (Fin d × Fin n →₀ Nat))
    (hS : ∀ m ∈ S, IsMultilinearMon m) :
    (badPrimesForSet S).card ≤ Nat.choose S.card 2 * (d * n) ∧
    ∀ p : Nat, p.Prime → p ∉ badPrimesForSet S → SeparatesMonomials (modWeight p) S := by
  classical
  let e := S.equivFin
  let pairs := (Finset.univ : Finset (Fin S.card × Fin S.card)).filter (fun p => p.1 < p.2)
  refine ⟨?_, ?_⟩
  · have hbound : ∀ p ∈ pairs,
        (max (fullWeight (e.symm p.1).1) (fullWeight (e.symm p.2).1) -
          min (fullWeight (e.symm p.1).1) (fullWeight (e.symm p.2).1)).primeFactors.card ≤
          d * n := by
      intro p _
      set m₁ := (e.symm p.1).1
      set m₂ := (e.symm p.2).1
      have hm₁ : m₁ ∈ S := (e.symm p.1).2
      have hm₂ : m₂ ∈ S := (e.symm p.2).2
      have hne : m₁ ≠ m₂ := by
        intro heq
        have hs : e.symm p.1 = e.symm p.2 := Subtype.ext heq
        have hp : p.1 = p.2 := e.symm.injective hs
        have hlt := (Finset.mem_filter.mp ‹p ∈ pairs›).2
        rw [hp] at hlt
        exact lt_irrefl _ hlt
      have hfw_ne := fullWeight_inj_of_multilinear (hS m₁ hm₁) (hS m₂ hm₂) hne
      have hlt₁ := fullWeight_lt_pow (hS m₁ hm₁)
      have hlt₂ := fullWeight_lt_pow (hS m₂ hm₂)
      have hdiff_ne : max (fullWeight m₁) (fullWeight m₂) -
          min (fullWeight m₁) (fullWeight m₂) ≠ 0 := by omega
      have hdiff_lt : max (fullWeight m₁) (fullWeight m₂) -
          min (fullWeight m₁) (fullWeight m₂) < 2 ^ (d * n) := by omega
      exact primeFactors_card_le_of_lt_pow hdiff_ne hdiff_lt
    calc
      (badPrimesForSet S).card
          ≤ ∑ p ∈ pairs,
              (max (fullWeight (e.symm p.1).1) (fullWeight (e.symm p.2).1) -
                min (fullWeight (e.symm p.1).1) (fullWeight (e.symm p.2).1)).primeFactors.card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ pairs, (d * n) := Finset.sum_le_sum hbound
      _ = pairs.card * (d * n) := by simp
      _ = Nat.choose S.card 2 * (d * n) := by rw [card_pairs_lt]
  · intro p hp hp_not m₁ hm₁ m₂ hm₂ hne heq
    let i₁ := e ⟨m₁, hm₁⟩
    let i₂ := e ⟨m₂, hm₂⟩
    have hi_ne : i₁ ≠ i₂ := by
      intro hi; apply hne
      have hsub := e.injective hi
      exact congrArg Subtype.val hsub
    have hnot_mem : ∀ q ∈ pairs, p ∉
        (max (fullWeight (e.symm q.1).1) (fullWeight (e.symm q.2).1) -
          min (fullWeight (e.symm q.1).1) (fullWeight (e.symm q.2).1)).primeFactors := by
      intro q hq hmem
      exact hp_not (Finset.mem_biUnion.mpr ⟨q, hq, hmem⟩)
    have hdvd : p ∣ max (fullWeight m₁) (fullWeight m₂) -
        min (fullWeight m₁) (fullWeight m₂) := by
      have hmod : fullWeight m₁ % p = fullWeight m₂ % p := by
        rw [← monWeight_modWeight_mod_eq (p := p) m₁,
          ← monWeight_modWeight_mod_eq (p := p) m₂, heq]
      rcases le_total (fullWeight m₁) (fullWeight m₂) with h12 | h21
      · rw [max_eq_right h12, min_eq_left h12]
        exact (Nat.modEq_iff_dvd' h12).mp hmod
      · rw [max_eq_left h21, min_eq_right h21]
        exact (Nat.modEq_iff_dvd' h21).mp hmod.symm
    have hdiff_ne : max (fullWeight m₁) (fullWeight m₂) -
        min (fullWeight m₁) (fullWeight m₂) ≠ 0 := by
      have := fullWeight_inj_of_multilinear (hS m₁ hm₁) (hS m₂ hm₂) hne
      omega
    rcases lt_or_gt_of_ne hi_ne with h12 | h21
    · have hq : (i₁, i₂) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12⟩
      have hpf : p ∈ (max (fullWeight (e.symm i₁).1) (fullWeight (e.symm i₂).1) -
          min (fullWeight (e.symm i₁).1) (fullWeight (e.symm i₂).1)).primeFactors := by
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact (Nat.mem_primeFactors_of_ne_zero hdiff_ne).mpr ⟨hp, hdvd⟩
      exact hnot_mem (i₁, i₂) hq hpf
    · have hq : (i₂, i₁) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21⟩
      have hpf : p ∈ (max (fullWeight (e.symm i₂).1) (fullWeight (e.symm i₁).1) -
          min (fullWeight (e.symm i₂).1) (fullWeight (e.symm i₁).1)).primeFactors := by
        rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, max_comm, min_comm]
        exact (Nat.mem_primeFactors_of_ne_zero hdiff_ne).mpr ⟨hp, hdvd⟩
      exact hnot_mem (i₂, i₁) hq hpf

/-- **Basis Isolating Weight Assignment (`Definition 5.2`):**
`wt : Fin d × Fin n → (Fin k → Nat)` is a BIWA for polynomial subspace `V` isolating finite
monomial basis `B` if `monVecWt wt` is injective on `B` and every coefficient `f.coeff m`
(`m ∉ B`) of `f ∈ V` is a fixed linear combination of coefficients `f.coeff b` with
`wtLt (monVecWt wt b) (monVecWt wt m)`. -/
structure IsBIWA {F : Type*} [CommRing F] {d n k : Nat}
    (V : Submodule F (MvPolynomial (Fin d × Fin n) F))
    (wt : Fin d × Fin n → (Fin k → Nat))
    (B : Finset (Fin d × Fin n →₀ Nat)) : Prop where
  -- Monomials in the isolated basis `B` receive pairwise distinct vector weights.
  inj_on : ∀ m₁ ∈ B, ∀ m₂ ∈ B, m₁ ≠ m₂ → monVecWt wt m₁ ≠ monVecWt wt m₂
  -- Every column `m ∉ B` is a fixed linear combination of strictly smaller-weight basis columns.
  lower_span : ∀ m : Fin d × Fin n →₀ Nat, m ∉ B →
    ∃ c : (Fin d × Fin n →₀ Nat) → F,
      (∀ b, c b ≠ 0 → b ∈ B ∧ wtLt (monVecWt wt b) (monVecWt wt m)) ∧
      ∀ f ∈ V, f.coeff m = ∑ b ∈ B, c b * f.coeff b

/-- Weight substitution homomorphism sending `y_{i,j}` to `∏ r, t_r ^ (wt (i, j) r)`. -/
noncomputable def mvSubst {F : Type*} [CommSemiring F] {d n k : Nat}
    (wt : Fin d × Fin n → (Fin k → Nat)) :
    MvPolynomial (Fin d × Fin n) F →ₐ[F] MvPolynomial (Fin k) F :=
  MvPolynomial.aeval fun v => ∏ r : Fin k, (MvPolynomial.X r) ^ (wt v r)

private noncomputable def vecToFinsupp {k : Nat} (a : Fin k → Nat) : Fin k →₀ Nat :=
  Finsupp.equivFunOnFinite.symm a

private theorem vecToFinsupp_apply {k : Nat} (a : Fin k → Nat) (r : Fin k) :
    vecToFinsupp a r = a r :=
  rfl

private theorem vecToFinsupp_inj {k : Nat} {a b : Fin k → Nat}
    (h : vecToFinsupp a = vecToFinsupp b) : a = b :=
  Finsupp.equivFunOnFinite.symm.injective h

private theorem prod_X_pow_eq_monomial {F : Type*} [CommSemiring F] {k : Nat}
    (a : Fin k → Nat) :
    (∏ r : Fin k, (MvPolynomial.X r : MvPolynomial (Fin k) F) ^ a r) =
      MvPolynomial.monomial (vecToFinsupp a) 1 := by
  classical
  have h1 : (∏ r : Fin k, (MvPolynomial.X r : MvPolynomial (Fin k) F) ^ a r) =
      ∏ r : Fin k, MvPolynomial.monomial (Finsupp.single r (a r)) 1 := by
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [MvPolynomial.X_pow_eq_monomial]
  have hsum : (∑ r : Fin k, Finsupp.single r (a r)) = vecToFinsupp a := by
    ext r; rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single r]
    · simp [vecToFinsupp_apply]
    · intro r' _ hr'; simp [hr']
    · intro hmem; exact absurd (Finset.mem_univ r) hmem
  have h2 : ∀ s : Finset (Fin k),
      (∏ r ∈ s, MvPolynomial.monomial (Finsupp.single r (a r)) (1 : F)) =
      MvPolynomial.monomial (∑ r ∈ s, Finsupp.single r (a r)) (1 : F) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert x s hx ih =>
        rw [Finset.prod_insert hx, Finset.sum_insert hx, ih, MvPolynomial.monomial_mul_monomial,
          mul_one]
  rw [h1, h2 Finset.univ, hsum]

private theorem mvSubst_monomial {F : Type*} [CommSemiring F] {d n k : Nat}
    (wt : Fin d × Fin n → (Fin k → Nat)) (m : Fin d × Fin n →₀ Nat) (c : F) :
    mvSubst wt (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (vecToFinsupp (monVecWt wt m)) c := by
  classical
  unfold mvSubst
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod :
      (m.prod fun v e => (∏ r : Fin k, (MvPolynomial.X r : MvPolynomial (Fin k) F) ^ wt v r) ^ e) =
      ∏ v : Fin d × Fin n,
        ∏ r : Fin k, (MvPolynomial.X r : MvPolynomial (Fin k) F) ^ (m v * wt v r) := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ m.support)]
    · refine Finset.prod_congr rfl fun v _ => ?_
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun r _ => ?_
      rw [← pow_mul, mul_comm (wt v r) (m v)]
    · intro _ _; simp
  have hcomm :
      (∏ v : Fin d × Fin n,
        ∏ r : Fin k, (MvPolynomial.X r : MvPolynomial (Fin k) F) ^ (m v * wt v r)) =
      ∏ r : Fin k, (MvPolynomial.X r : MvPolynomial (Fin k) F) ^ monVecWt wt m r := by
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun r _ => ?_
    simp only [monVecWt, Finset.prod_pow_eq_pow_sum]
  rw [hprod, hcomm, prod_X_pow_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]

private theorem coeff_mvSubst {F : Type*} [CommSemiring F] {d n k : Nat}
    (wt : Fin d × Fin n → (Fin k → Nat)) (f : MvPolynomial (Fin d × Fin n) F)
    (a : Fin k → Nat) :
    (mvSubst wt f).coeff (vecToFinsupp a) =
      ∑ m ∈ f.support, if monVecWt wt m = a then f.coeff m else 0 := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum (p := f), map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [mvSubst_monomial, MvPolynomial.coeff_monomial]
  by_cases h : monVecWt wt m = a
  · simp [h]
  · have hne : vecToFinsupp (monVecWt wt m) ≠ vecToFinsupp a := fun heq => h (vecToFinsupp_inj heq)
    simp [h, hne]

/-- **`Lemma 5.3` (`lem:biwa-preserve-nonzero`, `[AGKS15]`):**
If `wt` is a BIWA for polynomial space `V`, then `mvSubst wt f ≠ 0` for every nonzero `f ∈ V`. -/
theorem lemma53_biwa_preserve_nonzero {F : Type*} [CommRing F] {d n k : Nat}
    {V : Submodule F (MvPolynomial (Fin d × Fin n) F)}
    {wt : Fin d × Fin n → (Fin k → Nat)} {B : Finset (Fin d × Fin n →₀ Nat)}
    (hbiwa : IsBIWA V wt B) {f : MvPolynomial (Fin d × Fin n) F}
    (hfV : f ∈ V) (hf0 : f ≠ 0) : mvSubst wt f ≠ 0 := by
  classical
  have hsup : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf0
  rcases exists_min_wt_on (monVecWt wt) f.support hsup with ⟨m₀, hm₀_sup, hmin⟩
  have hm₀_nz : f.coeff m₀ ≠ 0 := MvPolynomial.mem_support_iff.mp hm₀_sup
  have hm₀_B : m₀ ∈ B := by
    by_contra hnot
    rcases hbiwa.lower_span m₀ hnot with ⟨c, hc_supp, hcoeff⟩
    have heq := hcoeff f hfV
    have hsum0 : ∑ b ∈ B, c b * f.coeff b = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hcb : c b = 0
      · simp [hcb]
      · have hlt := (hc_supp b hcb).2
        have hfb : f.coeff b = 0 := by
          by_contra hb_nz
          have hb_sup : b ∈ f.support := MvPolynomial.mem_support_iff.mpr hb_nz
          rcases hmin b hb_sup with hle | heqw
          · exact wtLt_irrefl _ (wtLt_trans hlt hle)
          · rw [heqw] at hlt; exact wtLt_irrefl _ hlt
        simp [hfb]
    rw [hsum0] at heq
    exact hm₀_nz heq
  have huniq : ∀ m ∈ f.support, monVecWt wt m = monVecWt wt m₀ → m = m₀ := by
    intro m hm_sup heqw
    by_contra hm_ne
    by_cases hm_B : m ∈ B
    · exact hbiwa.inj_on m hm_B m₀ hm₀_B hm_ne heqw
    · rcases hbiwa.lower_span m hm_B with ⟨c, hc_supp, hcoeff⟩
      have heq := hcoeff f hfV
      have hsum0 : ∑ b ∈ B, c b * f.coeff b = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        by_cases hcb : c b = 0
        · simp [hcb]
        · have hlt := (hc_supp b hcb).2
          rw [heqw] at hlt
          have hfb : f.coeff b = 0 := by
            by_contra hb_nz
            have hb_sup : b ∈ f.support := MvPolynomial.mem_support_iff.mpr hb_nz
            rcases hmin b hb_sup with hle | heqw'
            · exact wtLt_irrefl _ (wtLt_trans hlt hle)
            · rw [heqw'] at hlt; exact wtLt_irrefl _ hlt
          simp [hfb]
      rw [hsum0] at heq
      exact (MvPolynomial.mem_support_iff.mp hm_sup) heq
  have hcoeff_nz : (mvSubst wt f).coeff (vecToFinsupp (monVecWt wt m₀)) ≠ 0 := by
    rw [coeff_mvSubst]
    rw [Finset.sum_eq_single m₀]
    · simp [hm₀_nz]
    · intro m hm_sup hne
      by_cases heqw : monVecWt wt m = monVecWt wt m₀
      · exact absurd (huniq m hm_sup heqw) hne
      · simp [heqw]
    · intro hm; exact absurd hm₀_sup hm
  intro hz
  rw [hz, AddMonoidAlgebra.coeff_zero] at hcoeff_nz
  exact hcoeff_nz rfl

/-- Evaluation of `mvSubst wt f` at `a : Fin k → F` equals evaluating `f` at the monomial point
`fun v => ∏ r, (a r) ^ wt v r`. -/
theorem mvSubst_eval {F : Type*} [CommSemiring F] {d n k : Nat}
    (wt : Fin d × Fin n → (Fin k → Nat)) (a : Fin k → F) (f : MvPolynomial (Fin d × Fin n) F) :
    MvPolynomial.eval a (mvSubst wt f) =
      MvPolynomial.eval (fun v => ∏ r : Fin k, (a r) ^ wt v r) f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [mvSubst]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p v hp =>
      rw [map_mul, MvPolynomial.eval_mul, hp]
      simp [mvSubst]

/-- Individual-degree bound for `mvSubst wt f` whenever every monomial in `f` has total degree `≤ d`
and every variable weight coordinate satisfies `wt v r ≤ W`. -/
theorem degreeOf_mvSubst_le {F : Type*} [CommSemiring F] {d n k : Nat}
    (wt : Fin d × Fin n → (Fin k → Nat)) {D W : Nat} (r : Fin k)
    (hwt : ∀ v : Fin d × Fin n, wt v r ≤ W)
    {f : MvPolynomial (Fin d × Fin n) F}
    (hdeg : ∀ m ∈ f.support, (∑ v : Fin d × Fin n, m v) ≤ D) :
    (mvSubst wt f).degreeOf r ≤ D * W := by
  classical
  rw [MvPolynomial.degreeOf_le_iff]
  intro s hs
  have hs_nz : (mvSubst wt f).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  let a : Fin k → Nat := fun idx => s idx
  have hs_eq : s = vecToFinsupp a := by ext idx; rfl
  rw [hs_eq, coeff_mvSubst] at hs_nz
  have hex : ∃ m ∈ f.support, monVecWt wt m = a := by
    by_contra hall
    push Not at hall
    apply hs_nz
    refine Finset.sum_eq_zero fun m hm => ?_
    simp [hall m hm]
  rcases hex with ⟨m, hm_sup, hm_eq⟩
  have hsr : s r = monVecWt wt m r := by
    change a r = _; rw [← hm_eq]
  rw [hsr]
  unfold monVecWt
  calc
    ∑ v : Fin d × Fin n, m v * wt v r
        ≤ ∑ v : Fin d × Fin n, m v * W :=
          Finset.sum_le_sum fun v _ => Nat.mul_le_mul_left _ (hwt v)
    _ = (∑ v : Fin d × Fin n, m v) * W := by rw [← Finset.sum_mul]
    _ ≤ D * W := Nat.mul_le_mul_right W (hdeg m hm_sup)

/-! ## Section 3: BIWA Subspace Closure (`Lemma 5.6`) and Disjoint Products (`Lemma 5.7`) -/

private theorem isBIWA_restrict_sml {F : Type*} [CommRing F] {d n k : Nat}
    {V : Submodule F (MvPolynomial (Fin d × Fin n) F)}
    {wt : Fin d × Fin n → (Fin k → Nat)} {B : Finset (Fin d × Fin n →₀ Nat)}
    {S : Finset (Fin d)} (hsml : ∀ f ∈ V, SetMultilinear S f)
    (hbiwa : IsBIWA V wt B) :
    ∃ B' ⊆ B, (∀ m ∈ B', IsSMLMonomial S m) ∧ IsBIWA V wt B' := by
  classical
  let B' := B.filter fun m => @decide (IsSMLMonomial S m) (Classical.propDecidable _)
  refine ⟨B', Finset.filter_subset _ _, ?_, ?_⟩
  · intro m hm
    exact (decide_eq_true_iff.mp (Finset.mem_filter.mp hm).2)
  · refine ⟨fun m₁ hm₁ m₂ hm₂ hne =>
      hbiwa.inj_on m₁ (Finset.mem_filter.mp hm₁).1 m₂ (Finset.mem_filter.mp hm₂).1 hne, ?_⟩
    intro m hm_not
    by_cases hmB : m ∈ B
    · have hnot_sml : ¬ IsSMLMonomial S m := by
        intro hs
        apply hm_not
        exact Finset.mem_filter.mpr ⟨hmB, decide_eq_true_iff.mpr hs⟩
      refine ⟨fun _ => 0, fun b hb => absurd rfl hb, fun f hf => ?_⟩
      have hm_not_sup : m ∉ f.support := fun hmem => hnot_sml (hsml f hf m hmem)
      simp [MvPolynomial.notMem_support_iff.mp hm_not_sup]
    · rcases hbiwa.lower_span m hmB with ⟨c, hc_supp, hcoeff⟩
      refine ⟨fun b => if @decide (IsSMLMonomial S b) (Classical.propDecidable _) then c b else 0,
        fun b hb => ?_, fun f hf => ?_⟩
      · by_cases hdec : @decide (IsSMLMonomial S b) (Classical.propDecidable _) = true
        · have hb' : c b ≠ 0 := by simpa [hdec] using hb
          have hc := hc_supp b hb'
          exact ⟨Finset.mem_filter.mpr ⟨hc.1, hdec⟩, hc.2⟩
        · simp [hdec] at hb
      · rw [hcoeff f hf]
        rw [← Finset.sum_filter_add_sum_filter_not B
          (fun b => @decide (IsSMLMonomial S b) (Classical.propDecidable _))]
        have hzero : (∑ b ∈ B.filter
            (fun b => ¬ @decide (IsSMLMonomial S b) (Classical.propDecidable _)),
            c b * f.coeff b) = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hnot_sml : ¬ IsSMLMonomial S b := by
            intro hs
            exact (Finset.mem_filter.mp hb).2 (decide_eq_true_iff.mpr hs)
          have hb_not_sup : b ∉ f.support := fun hmem => hnot_sml (hsml f hf b hmem)
          simp [MvPolynomial.notMem_support_iff.mp hb_not_sup]
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hdec := (Finset.mem_filter.mp hb).2
        simp [hdec]

private theorem isBIWA_empty_bot {F : Type*} [CommRing F] {d n k : Nat}
    (wt : Fin d × Fin n → (Fin k → Nat)) :
    IsBIWA (⊥ : Submodule F (MvPolynomial (Fin d × Fin n) F)) wt ∅ := by
  refine ⟨fun _ h => by simp at h, fun m _ => ⟨fun _ => 0, fun _ h => absurd rfl h, fun f hf => ?_⟩⟩
  rw [(Submodule.mem_bot F).mp hf, AddMonoidAlgebra.coeff_zero, Finset.sum_empty]
  rfl

private noncomputable def extractMinWt {α : Type*} {k : Nat} (f : α → (Fin k → Nat))
    (S : Finset α) (hS : S.Nonempty) : α :=
  Classical.choose (exists_min_wt_on f S hS)

private theorem extractMinWt_spec {α : Type*} {k : Nat} (f : α → (Fin k → Nat))
    (S : Finset α) (hS : S.Nonempty) :
    extractMinWt f S hS ∈ S ∧
      ∀ m ∈ S, wtLt (f (extractMinWt f S hS)) (f m) ∨ f (extractMinWt f S hS) = f m :=
  Classical.choose_spec (exists_min_wt_on f S hS)

private noncomputable def sortByWtInc {α : Type*} [DecidableEq α] {k : Nat}
    (f : α → (Fin k → Nat)) : Nat → Finset α → List α
  | 0, _ => []
  | r + 1, S =>
      if hS : S.Nonempty then
        let m := extractMinWt f S hS
        m :: sortByWtInc f r (S.erase m)
      else []

private theorem sortByWtInc_spec {α : Type*} [DecidableEq α] {k : Nat} (f : α → (Fin k → Nat)) :
    ∀ (r : Nat) (S : Finset α), S.card ≤ r →
      (∀ a ∈ S, ∀ b ∈ S, a ≠ b → f a ≠ f b) →
      (sortByWtInc f r S).Nodup ∧
      (∀ x, x ∈ sortByWtInc f r S ↔ x ∈ S) ∧
      (sortByWtInc f r S).Pairwise (fun a b => wtLt (f a) (f b))
  | 0, S, hcard, _ => by
      have h0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst h0; simp [sortByWtInc]
  | r + 1, S, hcard, hinj => by
      unfold sortByWtInc
      by_cases hS : S.Nonempty
      · let m := extractMinWt f S hS
        have hm := extractMinWt_spec f S hS
        have hm_mem : m ∈ S := hm.1
        have herase_card : (S.erase m).card ≤ r := by
          have hlt := Finset.card_erase_lt_of_mem hm_mem
          omega
        have herase_inj : ∀ a ∈ S.erase m, ∀ b ∈ S.erase m, a ≠ b → f a ≠ f b :=
          fun a ha b hb => hinj a (Finset.erase_subset _ _ ha) b (Finset.erase_subset _ _ hb)
        rcases sortByWtInc_spec f r (S.erase m) herase_card herase_inj with
          ⟨hnodup, hmem, hpair⟩
        dsimp only
        rw [dite_eq_left hS]
        change (m :: sortByWtInc f r (S.erase m)).Nodup ∧
          (∀ x, x ∈ m :: sortByWtInc f r (S.erase m) ↔ x ∈ S) ∧
          (m :: sortByWtInc f r (S.erase m)).Pairwise (fun a b => wtLt (f a) (f b))
        refine ⟨?_, ?_, ?_⟩
        · rw [List.nodup_cons]
          refine ⟨fun h => ?_, hnodup⟩
          have he := (hmem m).mp h
          exact (Finset.notMem_erase m S) he
        · intro x
          rw [List.mem_cons, hmem, Finset.mem_erase]
          constructor
          · rintro (rfl | ⟨_, hxS⟩)
            · exact hm.1
            · exact hxS
          · intro hxS
            by_cases hxm : x = m
            · exact Or.inl hxm
            · exact Or.inr ⟨hxm, hxS⟩
        · rw [List.pairwise_cons]
          refine ⟨fun b hb => ?_, hpair⟩
          have hb_er := (hmem b).mp hb
          have hbS := Finset.erase_subset _ _ hb_er
          have hne : m ≠ b := fun heq => (Finset.notMem_erase m S) (heq ▸ hb_er)
          rcases hm.2 b hbS with hlt | heqf
          · exact hlt
          · exact absurd heqf (hinj m hm.1 b hbS hne)
      · dsimp only
        rw [dite_eq_right hS]
        have h0 : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
        subst h0; simp

private noncomputable def greedyBasis {F : Type*} [Field F] {d n s : Nat}
    (col : (Fin d × Fin n →₀ Nat) → (Fin s → F)) :
    List (Fin d × Fin n →₀ Nat) → List (Fin d × Fin n →₀ Nat)
  | [] => []
  | m :: rest =>
      let acc := greedyBasis col rest
      if @decide (col m ∈ Submodule.span F (col '' (acc.toFinset : Set (Fin d × Fin n →₀ Nat))))
          (Classical.propDecidable _) then
        acc
      else m :: acc

private theorem greedyBasis_spec {F : Type*} [Field F] {d n k s : Nat}
    (wt : Fin d × Fin n → (Fin k → Nat))
    (col : (Fin d × Fin n →₀ Nat) → (Fin s → F)) :
    ∀ L : List (Fin d × Fin n →₀ Nat),
      L.Nodup → L.Pairwise (fun a b => wtLt (monVecWt wt b) (monVecWt wt a)) →
      (greedyBasis col L).Nodup ∧
      (∀ x ∈ greedyBasis col L, x ∈ L) ∧
      Module.finrank F
        (Submodule.span F (col '' ((greedyBasis col L).toFinset : Set (Fin d × Fin n →₀ Nat)))) =
        (greedyBasis col L).length ∧
      ∀ m ∈ L, ∃ c : (Fin d × Fin n →₀ Nat) → F,
        (∀ b, c b ≠ 0 →
          b ∈ greedyBasis col L ∧ (wtLt (monVecWt wt b) (monVecWt wt m) ∨ b = m)) ∧
        col m = ∑ b ∈ (greedyBasis col L).toFinset, c b • col b
  | [], _, _ => by
      refine ⟨List.nodup_nil, fun _ h => by simp [greedyBasis] at h, ?_,
        fun _ h => by simp at h⟩
      have hbot_sp : Submodule.span F (col '' ((greedyBasis col []).toFinset : Set (Fin d × Fin n →₀ Nat))) = ⊥ := by
        simp [greedyBasis]
      rw [hbot_sp]
      exact finrank_bot F (Fin s → F)
  | m :: rest, hnodup, hpair => by
      classical
      rw [List.nodup_cons] at hnodup
      rw [List.pairwise_cons] at hpair
      rcases greedyBasis_spec wt col rest hnodup.2 hpair.2 with
        ⟨hnodup_acc, hsub_acc, hrank_acc, hspan_acc⟩
      let acc := greedyBasis col rest
      change _ at hnodup_acc hsub_acc hrank_acc hspan_acc
      by_cases hmem :
          col m ∈ Submodule.span F (col '' (acc.toFinset : Set (Fin d × Fin n →₀ Nat)))
      · have hgb : greedyBasis col (m :: rest) = acc := by
          rw [greedyBasis]
          exact ite_eq_left (decide_eq_true_iff.mpr hmem)
        rw [hgb]
        refine ⟨hnodup_acc, fun x hx => List.mem_cons_of_mem m (hsub_acc x hx), hrank_acc, ?_⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hxrest
        · rw [Finsupp.mem_span_image_iff_linearCombination] at hmem
          rcases hmem with ⟨l, hl_supp, hl_eq⟩
          have hl_sum : l.sum (fun b r => r • col b) = col x := by
            simpa [Finsupp.linearCombination_apply] using hl_eq
          have hfin_sum : ∑ b ∈ acc.toFinset, l b • col b = col x := by
            rw [← hl_sum]
            exact (Finsupp.sum_of_support_subset l hl_supp
              (fun b r => r • col b) (fun _ _ => zero_smul F _)).symm
          refine ⟨fun b => l b, fun b hlb => ?_, hfin_sum.symm⟩
          have hb_mem : b ∈ acc := by
            have := hl_supp (Finsupp.mem_support_iff.mpr hlb)
            simpa using this
          exact ⟨hb_mem, Or.inl (hpair.1 b (hsub_acc b hb_mem))⟩
        · exact hspan_acc x hxrest
      · have hgb : greedyBasis col (m :: rest) = m :: acc := by
          rw [greedyBasis]
          exact ite_eq_right (fun hd => hmem (decide_eq_true_iff.mp hd))
        rw [hgb]
        have hm_not_acc : m ∉ acc := fun h => hnodup.1 (hsub_acc m h)
        have hspan_eq :
            Submodule.span F (col '' ((m :: acc).toFinset : Set (Fin d × Fin n →₀ Nat))) =
              Submodule.span F (col '' (acc.toFinset : Set (Fin d × Fin n →₀ Nat))) ⊔
                Submodule.span F {col m} := by
          have himg : col '' (((m :: acc).toFinset : Finset _) : Set _) =
              insert (col m) (col '' (acc.toFinset : Set _)) := by
            ext y; simp only [List.toFinset_cons, Finset.coe_insert, Set.image_insert_eq]
          rw [himg, Set.insert_eq, Submodule.span_union, sup_comm]
        refine ⟨List.nodup_cons.mpr ⟨hm_not_acc, hnodup_acc⟩, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxacc
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem m (hsub_acc x hxacc)
        · rw [hspan_eq, Submodule.finrank_sup_span_singleton hmem, hrank_acc, List.length_cons]
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hxrest
          · refine ⟨fun b => if b = x then 1 else 0, fun b hcb => ?_, ?_⟩
            · dsimp only at hcb
              split_ifs at hcb with hbx
              · subst hbx; exact ⟨List.mem_cons_self, Or.inr rfl⟩
              · exact absurd rfl hcb
            · rw [List.toFinset_cons, Finset.sum_insert (by simpa using hm_not_acc)]
              simp only [↓reduceIte, one_smul]
              have hrest0 : ∑ b ∈ acc.toFinset, (if b = x then (1 : F) else 0) • col b = 0 := by
                refine Finset.sum_eq_zero fun b hb => ?_
                have hne : b ≠ x := fun hbx => hm_not_acc (hbx ▸ List.mem_toFinset.mp hb)
                simp [hne]
              rw [hrest0, add_zero]
          · rcases hspan_acc x hxrest with ⟨c, hc_supp, hc_eq⟩
            refine ⟨c, fun b hcb => ?_, ?_⟩
            · have hb := hc_supp b hcb
              exact ⟨List.mem_cons_of_mem m hb.1, hb.2⟩
            · rw [List.toFinset_cons, Finset.sum_insert (by simpa using hm_not_acc), hc_eq]
              have hcm0 : c m = 0 := by
                by_contra hnz
                exact hm_not_acc (hc_supp m hnz).1
              rw [hcm0, zero_smul, zero_add]

/-- **`Lemma 5.6` (`lem:biwa-of-subspaces`, `[AGKS15]`):**
If `(wt, B)` is a BIWA for `V`, and `V' ≤ V` is spanned by `s` generators `gens : Fin s → ...`,
then `wt` is a BIWA for `V'` isolating a subset `B' ⊆ B` of cardinality `B'.card ≤ s`. -/
theorem lemma56_biwa_of_subspaces {F : Type*} [Field F] {d n k s : Nat}
    {V V' : Submodule F (MvPolynomial (Fin d × Fin n) F)}
    {wt : Fin d × Fin n → (Fin k → Nat)} {B : Finset (Fin d × Fin n →₀ Nat)}
    (hbiwa : IsBIWA V wt B) (hsub : V' ≤ V)
    (gens : Fin s → MvPolynomial (Fin d × Fin n) F)
    (hspan : V' = Submodule.span F (Set.range gens)) :
    ∃ B' ⊆ B, B'.card ≤ s ∧ IsBIWA V' wt B' := by
  classical
  let L_inc := sortByWtInc (monVecWt wt) B.card B
  have hinc := sortByWtInc_spec (monVecWt wt) B.card B le_rfl hbiwa.inj_on
  let L := L_inc.reverse
  have hL_nodup : L.Nodup := List.nodup_reverse.mpr hinc.1
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ B := fun x => List.mem_reverse.trans (hinc.2.1 x)
  have hL_pair : L.Pairwise (fun a b => wtLt (monVecWt wt b) (monVecWt wt a)) :=
    List.pairwise_reverse.mpr hinc.2.2
  let col : (Fin d × Fin n →₀ Nat) → (Fin s → F) := fun m i => (gens i).coeff m
  let acc := greedyBasis col L
  have hgr := greedyBasis_spec wt col L hL_nodup hL_pair
  let B' := acc.toFinset
  have hB'_sub : B' ⊆ B := by
    intro x hx
    exact (hL_mem x).mp (hgr.2.1 x (List.mem_toFinset.mp hx))
  have hB'_card : B'.card ≤ s := by
    rw [List.toFinset_card_of_nodup hgr.1, ← hgr.2.2.1]
    have hle := Submodule.finrank_le
      (Submodule.span F (col '' (B' : Set (Fin d × Fin n →₀ Nat))))
    simpa [Module.finrank_fin_fun] using hle
  have hcoeff_B : ∀ m ∈ B, ∃ c : (Fin d × Fin n →₀ Nat) → F,
      (∀ b, c b ≠ 0 → b ∈ B' ∧ (wtLt (monVecWt wt b) (monVecWt wt m) ∨ b = m)) ∧
      ∀ f ∈ V', f.coeff m = ∑ b ∈ B', c b * f.coeff b := by
    intro m hmB
    rcases hgr.2.2.2 m ((hL_mem m).mpr hmB) with ⟨c, hc_supp, hcol_eq⟩
    refine ⟨c, fun b hcb => ⟨List.mem_toFinset.mpr (hc_supp b hcb).1, (hc_supp b hcb).2⟩, ?_⟩
    intro f hfV'
    rw [hspan] at hfV'
    induction hfV' using Submodule.span_induction with
    | mem g hg =>
        rcases hg with ⟨i, rfl⟩
        have hi := congrFun hcol_eq i
        simpa [col, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
    | zero => simp
    | add f₁ f₂ _ _ ih₁ ih₂ =>
        simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂, mul_add,
          Finset.sum_add_distrib]
    | smul a f₁ _ ih₁ =>
        simp only [MvPolynomial.coeff_smul, smul_eq_mul, ih₁, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring
  refine ⟨B', hB'_sub, hB'_card, fun m₁ hm₁ m₂ hm₂ hne =>
    hbiwa.inj_on m₁ (hB'_sub hm₁) m₂ (hB'_sub hm₂) hne, ?_⟩
  intro m hm_not
  by_cases hmB : m ∈ B
  · rcases hcoeff_B m hmB with ⟨c, hc_supp, hcoeff⟩
    refine ⟨c, fun b hcb => ?_, hcoeff⟩
    rcases (hc_supp b hcb).2 with hlt | rfl
    · exact ⟨(hc_supp b hcb).1, hlt⟩
    · exact absurd (hc_supp b hcb).1 hm_not
  · rcases hbiwa.lower_span m hmB with ⟨d_m, hd_supp, hcoeff_m⟩
    have hchoose : ∀ b ∈ B, ∃ c_b : (Fin d × Fin n →₀ Nat) → F,
        (∀ b', c_b b' ≠ 0 → b' ∈ B' ∧ (wtLt (monVecWt wt b') (monVecWt wt b) ∨ b' = b)) ∧
        ∀ f ∈ V', f.coeff b = ∑ b' ∈ B', c_b b' * f.coeff b' :=
      fun b hb => hcoeff_B b hb
    choose c_b hc_b_supp hc_b_eq using hchoose
    let c' : (Fin d × Fin n →₀ Nat) → F := fun b' =>
      ∑ b : B, d_m b.1 * c_b b.1 b.2 b'
    refine ⟨c', fun b' hcb' => ?_, fun f hfV' => ?_⟩
    · have hex : ∃ b : B, d_m b.1 * c_b b.1 b.2 b' ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hcb' (Finset.sum_eq_zero fun b _ => hall b)
      rcases hex with ⟨⟨b, hbB⟩, hnz⟩
      have hdb_nz : d_m b ≠ 0 := left_ne_zero_of_mul hnz
      have hcb_nz : c_b b hbB b' ≠ 0 := right_ne_zero_of_mul hnz
      have h1 := hd_supp b hdb_nz
      have h2 := hc_b_supp b hbB b' hcb_nz
      refine ⟨h2.1, ?_⟩
      rcases h2.2 with hlt | rfl
      · exact wtLt_trans hlt h1.2
      · exact h1.2
    · rw [hcoeff_m f (hsub hfV')]
      have h1 : (∑ b ∈ B, d_m b * f.coeff b) =
          ∑ b : B, d_m b.1 * (∑ b' ∈ B', c_b b.1 b.2 b' * f.coeff b') := by
        rw [← Finset.sum_coe_sort B]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [hc_b_eq b.1 b.2 f hfV']
      rw [h1]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b' _ => ?_
      simp only [c', Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => by ring

/-- Combined `(k + 1)`-coordinate weight extending `wt₁` on `S₁` and `wt₂` outside `S₁` by
appending coordinate `w`. -/
def combineWt {d n k : Nat} (S₁ : Finset (Fin d))
    (wt₁ wt₂ : Fin d × Fin n → (Fin k → Nat)) (w : Fin d × Fin n → Nat) :
    Fin d × Fin n → (Fin (k + 1) → Nat) :=
  fun v => Fin.snoc (if v.1 ∈ S₁ then wt₁ v else wt₂ v) (w v)

/-- Variable-disjoint product submodule `F`-spanned by `{ f * g | f ∈ V₁, g ∈ V₂ }`. -/
noncomputable def prodSubmodule {F : Type*} [CommSemiring F] {d n : Nat}
    (V₁ V₂ : Submodule F (MvPolynomial (Fin d × Fin n) F)) :
    Submodule F (MvPolynomial (Fin d × Fin n) F) :=
  Submodule.span F {h | ∃ f ∈ V₁, ∃ g ∈ V₂, h = f * g}

private theorem monVecWt_combineWt_left {d n k : Nat} (S₁ : Finset (Fin d))
    (wt₁ wt₂ : Fin d × Fin n → (Fin k → Nat)) (w : Fin d × Fin n → Nat)
    {m₁ : Fin d × Fin n →₀ Nat} (hm₁ : IsSMLMonomial S₁ m₁) :
    monVecWt (combineWt S₁ wt₁ wt₂ w) m₁ =
      Fin.snoc (monVecWt wt₁ m₁) (monWeight w m₁) := by
  funext r
  induction r using Fin.lastCases with
  | last =>
      simp only [monVecWt, combineWt, Fin.snoc_last, monWeight]
  | cast j =>
      simp only [monVecWt, combineWt, Fin.snoc_castSucc]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v.1 ∈ S₁
      · simp [hv]
      · simp [hv, hm₁.2 v.1 hv v.2]

private theorem monVecWt_combineWt_right {d n k : Nat} {S₁ S₂ : Finset (Fin d)}
    (hdisj : Disjoint S₁ S₂)
    (wt₁ wt₂ : Fin d × Fin n → (Fin k → Nat)) (w : Fin d × Fin n → Nat)
    {m₂ : Fin d × Fin n →₀ Nat} (hm₂ : IsSMLMonomial S₂ m₂) :
    monVecWt (combineWt S₁ wt₁ wt₂ w) m₂ =
      Fin.snoc (monVecWt wt₂ m₂) (monWeight w m₂) := by
  funext r
  induction r using Fin.lastCases with
  | last =>
      simp only [monVecWt, combineWt, Fin.snoc_last, monWeight]
  | cast j =>
      simp only [monVecWt, combineWt, Fin.snoc_castSucc]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v.1 ∈ S₁
      · have hv2 : v.1 ∉ S₂ := Finset.disjoint_left.mp hdisj hv
        simp [hv, hm₂.2 v.1 hv2 v.2]
      · simp [hv]

private theorem monVecWt_combineWt_add {d n k : Nat} {S₁ S₂ : Finset (Fin d)}
    (hdisj : Disjoint S₁ S₂)
    (wt₁ wt₂ : Fin d × Fin n → (Fin k → Nat)) (w : Fin d × Fin n → Nat)
    {m₁ m₂ : Fin d × Fin n →₀ Nat} (hm₁ : IsSMLMonomial S₁ m₁) (hm₂ : IsSMLMonomial S₂ m₂) :
    monVecWt (combineWt S₁ wt₁ wt₂ w) (m₁ + m₂) =
      Fin.snoc (fun r => monVecWt wt₁ m₁ r + monVecWt wt₂ m₂ r)
        (monWeight w m₁ + monWeight w m₂) := by
  rw [monVecWt_add, monVecWt_combineWt_left S₁ wt₁ wt₂ w hm₁,
    monVecWt_combineWt_right hdisj wt₁ wt₂ w hm₂]
  funext r
  induction r using Fin.lastCases with
  | last => simp
  | cast j => simp

private theorem sml_add_split {d n : Nat} {S₁ S₂ : Finset (Fin d)} (hdisj : Disjoint S₁ S₂)
    {a b c e : Fin d × Fin n →₀ Nat}
    (ha : IsSMLMonomial S₁ a) (hb : IsSMLMonomial S₂ b)
    (hc : IsSMLMonomial S₁ c) (he : IsSMLMonomial S₂ e)
    (hadd : a + b = c + e) : a = c ∧ b = e := by
  constructor
  · ext ⟨i, j⟩
    have hij := congrFun (congrArg DFunLike.coe hadd) (i, j)
    simp only [Finsupp.coe_add, Pi.add_apply] at hij
    by_cases hi : i ∈ S₁
    · have hi2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi
      rw [hb.2 i hi2 j, he.2 i hi2 j, add_zero, add_zero] at hij
      exact hij
    · rw [ha.2 i hi j, hc.2 i hi j]
  · ext ⟨i, j⟩
    have hij := congrFun (congrArg DFunLike.coe hadd) (i, j)
    simp only [Finsupp.coe_add, Pi.add_apply] at hij
    by_cases hi : i ∈ S₂
    · have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi
      rw [ha.2 i hi1 j, hc.2 i hi1 j, zero_add, zero_add] at hij
      exact hij
    · rw [hb.2 i hi j, he.2 i hi j]

private theorem coeff_mul_sml_add {F : Type*} [CommSemiring F] {d n : Nat}
    {S₁ S₂ : Finset (Fin d)} (hdisj : Disjoint S₁ S₂)
    {f g : MvPolynomial (Fin d × Fin n) F} (hf : SetMultilinear S₁ f) (hg : SetMultilinear S₂ g)
    {m₁ m₂ : Fin d × Fin n →₀ Nat} (hm₁ : IsSMLMonomial S₁ m₁) (hm₂ : IsSMLMonomial S₂ m₂) :
    (f * g).coeff (m₁ + m₂) = f.coeff m₁ * g.coeff m₂ := by
  classical
  rw [MvPolynomial.coeff_mul]
  by_cases h1 : m₁ ∈ f.support
  · by_cases h2 : m₂ ∈ g.support
    · rw [Finset.sum_eq_single (m₁, m₂)]
      · intro p hp hne
        have hp_add := (Finset.mem_antidiagonal.mp hp)
        by_cases hpf : p.1 ∈ f.support
        · by_cases hpg : p.2 ∈ g.support
          · have hsp := sml_add_split hdisj (hf p.1 hpf) (hg p.2 hpg) hm₁ hm₂ hp_add
            exact absurd (Prod.ext hsp.1 hsp.2) hne
          · simp [MvPolynomial.notMem_support_iff.mp hpg]
        · simp [MvPolynomial.notMem_support_iff.mp hpf]
      · intro hmem
        exfalso
        exact hmem (Finset.mem_antidiagonal.mpr rfl)
    · rw [MvPolynomial.notMem_support_iff.mp h2, mul_zero]
      refine Finset.sum_eq_zero fun p hp => ?_
      have hp_add := (Finset.mem_antidiagonal.mp hp)
      by_cases hpf : p.1 ∈ f.support
      · by_cases hpg : p.2 ∈ g.support
        · have hsp := sml_add_split hdisj (hf p.1 hpf) (hg p.2 hpg) hm₁ hm₂ hp_add
          exact absurd (hsp.2 ▸ hpg) h2
        · simp [MvPolynomial.notMem_support_iff.mp hpg]
      · simp [MvPolynomial.notMem_support_iff.mp hpf]
  · rw [MvPolynomial.notMem_support_iff.mp h1, zero_mul]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_add := (Finset.mem_antidiagonal.mp hp)
    by_cases hpf : p.1 ∈ f.support
    · by_cases hpg : p.2 ∈ g.support
      · have hsp := sml_add_split hdisj (hf p.1 hpf) (hg p.2 hpg) hm₁ hm₂ hp_add
        exact absurd (hsp.1 ▸ hpf) h1
      · simp [MvPolynomial.notMem_support_iff.mp hpg]
    · simp [MvPolynomial.notMem_support_iff.mp hpf]

private theorem sml_union_split {d n : Nat} {S₁ S₂ : Finset (Fin d)} (hdisj : Disjoint S₁ S₂)
    {m : Fin d × Fin n →₀ Nat} (hm : IsSMLMonomial (S₁ ∪ S₂) m) :
    ∃ m₁ m₂, IsSMLMonomial S₁ m₁ ∧ IsSMLMonomial S₂ m₂ ∧ m = m₁ + m₂ := by
  classical
  let m₁ : Fin d × Fin n →₀ Nat := m.filter fun v => v.1 ∈ S₁
  let m₂ : Fin d × Fin n →₀ Nat := m.filter fun v => v.1 ∈ S₂
  refine ⟨m₁, m₂, ?_, ?_, ?_⟩
  · constructor
    · intro i hi
      have h1 := hm.1 i (Finset.mem_union_left S₂ hi)
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [m₁, hi]
    · intro i hi j
      simp [m₁, hi]
  · constructor
    · intro i hi
      have h1 := hm.1 i (Finset.mem_union_right S₁ hi)
      rw [← h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [m₂, hi]
    · intro i hi j
      simp [m₂, hi]
  · ext ⟨i, j⟩
    simp only [Finsupp.coe_add, Pi.add_apply, m₁, m₂, Finsupp.filter_apply]
    by_cases hi1 : i ∈ S₁
    · have hi2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi1
      simp [hi1, hi2]
    · by_cases hi2 : i ∈ S₂
      · simp [hi1, hi2]
      · have hm0 : m (i, j) = 0 := hm.2 i (fun h => by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hi1 h1
          · exact hi2 h2) j
        simp [hi1, hi2, hm0]

/-- **`Lemma 5.7` (`lem:biwa-of-products`, `[AGKS15]`):**
If `wt₁` and `wt₂` are BIWAs for set-multilinear subspaces `V₁` (`S₁`) and `V₂` (`S₂`) on disjoint
block sets (`Disjoint S₁ S₂`), isolating `B₁` and `B₂`, and `w` separates `B₁ · B₂`, then
`combineWt S₁ wt₁ wt₂ w` is a BIWA for `prodSubmodule V₁ V₂` isolating `B₁ · B₂`
(with `(B₁ · B₂).card ≤ B₁.card * B₂.card`). -/
theorem lemma57_biwa_of_products {F : Type*} [CommRing F] {d n k : Nat}
    {S₁ S₂ : Finset (Fin d)} (hdisj : Disjoint S₁ S₂)
    {V₁ V₂ : Submodule F (MvPolynomial (Fin d × Fin n) F)}
    (hsml₁ : ∀ f ∈ V₁, SetMultilinear S₁ f) (hsml₂ : ∀ g ∈ V₂, SetMultilinear S₂ g)
    {wt₁ wt₂ : Fin d × Fin n → (Fin k → Nat)}
    {B₁ B₂ : Finset (Fin d × Fin n →₀ Nat)}
    (hB₁_sml : ∀ m ∈ B₁, IsSMLMonomial S₁ m) (hB₂_sml : ∀ m ∈ B₂, IsSMLMonomial S₂ m)
    (hbiwa₁ : IsBIWA V₁ wt₁ B₁) (hbiwa₂ : IsBIWA V₂ wt₂ B₂)
    {w : Fin d × Fin n → Nat}
    (hsep : SeparatesMonomials w ((B₁ ×ˢ B₂).image fun p => p.1 + p.2)) :
    let B := (B₁ ×ˢ B₂).image fun p => p.1 + p.2
    B.card ≤ B₁.card * B₂.card ∧
    (∀ m ∈ B, IsSMLMonomial (S₁ ∪ S₂) m) ∧
    IsBIWA (prodSubmodule V₁ V₂) (combineWt S₁ wt₁ wt₂ w) B := by
  classical
  let B := (B₁ ×ˢ B₂).image fun p => p.1 + p.2
  have hB_card : B.card ≤ B₁.card * B₂.card := by
    calc
      B.card ≤ (B₁ ×ˢ B₂).card := Finset.card_image_le
      _ = B₁.card * B₂.card := Finset.card_product B₁ B₂
  have hB_sml : ∀ m ∈ B, IsSMLMonomial (S₁ ∪ S₂) m := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨m₁, m₂⟩, hm12, rfl⟩
    have hm1 := hB₁_sml m₁ (Finset.mem_product.mp hm12).1
    have hm2 := hB₂_sml m₂ (Finset.mem_product.mp hm12).2
    constructor
    · intro i hi
      simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
      rcases Finset.mem_union.mp hi with hi1 | hi2
      · have hi2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi1
        rw [hm1.1 i hi1, Finset.sum_eq_zero (fun j _ => hm2.2 i hi2 j), add_zero]
      · have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi2
        rw [Finset.sum_eq_zero (fun j _ => hm1.2 i hi1 j), zero_add, hm2.1 i hi2]
    · intro i hi j
      simp only [Finsupp.coe_add, Pi.add_apply]
      rw [hm1.2 i (fun h => hi (Finset.mem_union_left S₂ h)) j,
        hm2.2 i (fun h => hi (Finset.mem_union_right S₁ h)) j, add_zero]
  have hprod_sml : ∀ h ∈ prodSubmodule V₁ V₂, SetMultilinear (S₁ ∪ S₂) h := by
    intro h hh
    unfold prodSubmodule at hh
    induction hh using Submodule.span_induction with
    | mem x hx =>
        rcases hx with ⟨f, hf, g, hg, rfl⟩
        exact setMultilinear_mul hdisj (hsml₁ f hf) (hsml₂ g hg)
    | zero => intro m hm; simp at hm
    | add x y _ _ ihx ihy => exact setMultilinear_add ihx ihy
    | smul a x _ ihx => exact setMultilinear_smul a ihx
  refine ⟨hB_card, hB_sml, ?_, ?_⟩
  · intro m₁ hm₁ m₂ hm₂ hne heqw
    have hsep12 := hsep m₁ hm₁ m₂ hm₂ hne
    have hlast := congrFun heqw (Fin.last k)
    rcases Finset.mem_image.mp hm₁ with ⟨⟨a₁, b₁⟩, hab₁, rfl⟩
    rcases Finset.mem_image.mp hm₂ with ⟨⟨a₂, b₂⟩, hab₂, rfl⟩
    have ha₁ := hB₁_sml a₁ (Finset.mem_product.mp hab₁).1
    have hb₁ := hB₂_sml b₁ (Finset.mem_product.mp hab₁).2
    have ha₂ := hB₁_sml a₂ (Finset.mem_product.mp hab₂).1
    have hb₂ := hB₂_sml b₂ (Finset.mem_product.mp hab₂).2
    rw [monVecWt_combineWt_add hdisj wt₁ wt₂ w ha₁ hb₁,
      monVecWt_combineWt_add hdisj wt₁ wt₂ w ha₂ hb₂, Fin.snoc_last, Fin.snoc_last] at hlast
    have hw1 : monWeight w (a₁ + b₁) = monWeight w a₁ + monWeight w b₁ := by
      simp [monWeight, add_mul, Finset.sum_add_distrib]
    have hw2 : monWeight w (a₂ + b₂) = monWeight w a₂ + monWeight w b₂ := by
      simp [monWeight, add_mul, Finset.sum_add_distrib]
    change monWeight w (a₁ + b₁) ≠ monWeight w (a₂ + b₂) at hsep12
    rw [hw1, hw2] at hsep12
    exact hsep12 hlast
  · intro m hm_not
    by_cases hm_sml : IsSMLMonomial (S₁ ∪ S₂) m
    · rcases sml_union_split hdisj hm_sml with ⟨m₁, m₂, hm₁, hm₂, rfl⟩
      have hpair_not : ¬ (m₁ ∈ B₁ ∧ m₂ ∈ B₂) := by
        rintro ⟨h1, h2⟩
        apply hm_not
        exact Finset.mem_image.mpr ⟨(m₁, m₂), Finset.mem_product.mpr ⟨h1, h2⟩, rfl⟩
      have hc₁ : ∃ c₁ : (Fin d × Fin n →₀ Nat) → F,
          (∀ b₁, c₁ b₁ ≠ 0 →
            b₁ ∈ B₁ ∧ (wtLt (monVecWt wt₁ b₁) (monVecWt wt₁ m₁) ∨ b₁ = m₁)) ∧
          ∀ f ∈ V₁, f.coeff m₁ = ∑ b₁ ∈ B₁, c₁ b₁ * f.coeff b₁ := by
        by_cases hm₁B : m₁ ∈ B₁
        · refine ⟨fun b => if b = m₁ then 1 else 0, fun b hb => ?_, fun f _ => ?_⟩
          · dsimp only at hb
            split_ifs at hb with hbm
            · subst hbm; exact ⟨hm₁B, Or.inr rfl⟩
            · exact absurd rfl hb
          · rw [Finset.sum_eq_single m₁]
            · simp
            · intro b _ hne; simp [hne]
            · intro hmem; exact absurd hm₁B hmem
        · rcases hbiwa₁.lower_span m₁ hm₁B with ⟨c₁, hc₁_supp, hc₁_eq⟩
          exact ⟨c₁, fun b hb => ⟨(hc₁_supp b hb).1, Or.inl (hc₁_supp b hb).2⟩, hc₁_eq⟩
      have hc₂ : ∃ c₂ : (Fin d × Fin n →₀ Nat) → F,
          (∀ b₂, c₂ b₂ ≠ 0 →
            b₂ ∈ B₂ ∧ (wtLt (monVecWt wt₂ b₂) (monVecWt wt₂ m₂) ∨ b₂ = m₂)) ∧
          ∀ g ∈ V₂, g.coeff m₂ = ∑ b₂ ∈ B₂, c₂ b₂ * g.coeff b₂ := by
        by_cases hm₂B : m₂ ∈ B₂
        · refine ⟨fun b => if b = m₂ then 1 else 0, fun b hb => ?_, fun g _ => ?_⟩
          · dsimp only at hb
            split_ifs at hb with hbm
            · subst hbm; exact ⟨hm₂B, Or.inr rfl⟩
            · exact absurd rfl hb
          · rw [Finset.sum_eq_single m₂]
            · simp
            · intro b _ hne; simp [hne]
            · intro hmem; exact absurd hm₂B hmem
        · rcases hbiwa₂.lower_span m₂ hm₂B with ⟨c₂, hc₂_supp, hc₂_eq⟩
          exact ⟨c₂, fun b hb => ⟨(hc₂_supp b hb).1, Or.inl (hc₂_supp b hb).2⟩, hc₂_eq⟩
      rcases hc₁ with ⟨c₁, hc₁_supp, hc₁_eq⟩
      rcases hc₂ with ⟨c₂, hc₂_supp, hc₂_eq⟩
      let decomp : (Fin d × Fin n →₀ Nat) → (Fin d × Fin n →₀ Nat) × (Fin d × Fin n →₀ Nat) :=
        fun b => (b.filter fun v => v.1 ∈ S₁, b.filter fun v => v.1 ∈ S₂)
      have hdecomp_eq : ∀ b₁ ∈ B₁, ∀ b₂ ∈ B₂, decomp (b₁ + b₂) = (b₁, b₂) := by
        intro b₁ hb₁ b₂ hb₂
        have hb₁s := hB₁_sml b₁ hb₁
        have hb₂s := hB₂_sml b₂ hb₂
        ext ⟨i, j⟩
        · simp only [decomp, Finsupp.filter_apply, Finsupp.coe_add, Pi.add_apply]
          by_cases hi1 : i ∈ S₁
          · have hi2 : i ∉ S₂ := Finset.disjoint_left.mp hdisj hi1
            simp [hi1, hb₂s.2 i hi2 j]
          · simp [hi1, hb₁s.2 i hi1 j]
        · simp only [decomp, Finsupp.filter_apply, Finsupp.coe_add, Pi.add_apply]
          by_cases hi2 : i ∈ S₂
          · have hi1 : i ∉ S₁ := Finset.disjoint_right.mp hdisj hi2
            simp [hi2, hb₁s.2 i hi1 j]
          · simp [hi2, hb₂s.2 i hi2 j]
      let c : (Fin d × Fin n →₀ Nat) → F :=
        fun b => if b ∈ B then c₁ (decomp b).1 * c₂ (decomp b).2 else 0
      refine ⟨c, fun b hcb => ?_, fun h hh => ?_⟩
      · by_cases hbB : b ∈ B
        · have hcb' : c₁ (decomp b).1 * c₂ (decomp b).2 ≠ 0 := by simpa [c, hbB] using hcb
          have hc1_nz : c₁ (decomp b).1 ≠ 0 := left_ne_zero_of_mul hcb'
          have hc2_nz : c₂ (decomp b).2 ≠ 0 := right_ne_zero_of_mul hcb'
          rcases Finset.mem_image.mp hbB with ⟨⟨b₁, b₂⟩, hb12, rfl⟩
          have hb₁B := (Finset.mem_product.mp hb12).1
          have hb₂B := (Finset.mem_product.mp hb12).2
          rw [hdecomp_eq b₁ hb₁B b₂ hb₂B] at hc1_nz hc2_nz
          have h1 := hc₁_supp b₁ hc1_nz
          have h2 := hc₂_supp b₂ hc2_nz
          refine ⟨hbB, ?_⟩
          have hb₁s := hB₁_sml b₁ hb₁B
          have hb₂s := hB₂_sml b₂ hb₂B
          rw [monVecWt_combineWt_add hdisj wt₁ wt₂ w hb₁s hb₂s,
            monVecWt_combineWt_add hdisj wt₁ wt₂ w hm₁ hm₂]
          rcases h1.2 with h1lt | rfl
          · exact wtLt_snoc _ _ (wtLt_add_of_lt_of_le h1lt (h2.2.imp id fun h : b₂ = m₂ => by rw [h]))
          · rcases h2.2 with h2lt | rfl
            · rw [show (fun r => monVecWt wt₁ b₁ r + monVecWt wt₂ b₂ r) =
                  (fun r => monVecWt wt₂ b₂ r + monVecWt wt₁ b₁ r) from
                funext fun _ => Nat.add_comm _ _]
              rw [show (fun r => monVecWt wt₁ b₁ r + monVecWt wt₂ m₂ r) =
                  (fun r => monVecWt wt₂ m₂ r + monVecWt wt₁ b₁ r) from
                funext fun _ => Nat.add_comm _ _]
              exact wtLt_snoc _ _ (wtLt_add_of_lt_of_le h2lt (Or.inr rfl))
            · exact absurd hbB hm_not
        · simp [c, hbB] at hcb
      · unfold prodSubmodule at hh
        induction hh using Submodule.span_induction with
        | mem x hx =>
            rcases hx with ⟨f, hf, g, hg, rfl⟩
            rw [coeff_mul_sml_add hdisj (hsml₁ f hf) (hsml₂ g hg) hm₁ hm₂,
              hc₁_eq f hf, hc₂_eq g hg, Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_product']
            have hinj : ∀ x ∈ B₁ ×ˢ B₂, ∀ y ∈ B₁ ×ˢ B₂, x.1 + x.2 = y.1 + y.2 → x = y := by
              rintro ⟨a₁, a₂⟩ ha ⟨b₁, b₂⟩ hb heq
              simp only [Finset.mem_product] at ha hb
              have hsp := sml_add_split hdisj (hB₁_sml a₁ ha.1) (hB₂_sml a₂ ha.2)
                (hB₁_sml b₁ hb.1) (hB₂_sml b₂ hb.2) heq
              exact Prod.ext hsp.1 hsp.2
            have himg : (∑ b ∈ B, c b * (f * g).coeff b) =
                ∑ p ∈ B₁ ×ˢ B₂, c (p.1 + p.2) * (f * g).coeff (p.1 + p.2) := by
              dsimp only [B]
              exact Finset.sum_image hinj
            rw [himg]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hp1 := (Finset.mem_product.mp hp).1
            have hp2 := (Finset.mem_product.mp hp).2
            have hpB : p.1 + p.2 ∈ B := Finset.mem_image.mpr ⟨p, hp, rfl⟩
            simp only [c, hpB, ↓reduceIte, hdecomp_eq p.1 hp1 p.2 hp2]
            rw [coeff_mul_sml_add hdisj (hsml₁ f hf) (hsml₂ g hg) (hB₁_sml p.1 hp1)
              (hB₂_sml p.2 hp2)]
            ring
        | zero => simp
        | add x y _ _ ihx ihy =>
            simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihx, ihy, mul_add,
              Finset.sum_add_distrib]
        | smul a x _ ihx =>
            simp only [MvPolynomial.coeff_smul, smul_eq_mul, ihx, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
    · refine ⟨fun _ => 0, fun _ h => absurd rfl h, fun h hh => ?_⟩
      have hm_not_sup : m ∉ h.support := fun hmem => hm_sml (hprod_sml h hh m hmem)
      simp [MvPolynomial.notMem_support_iff.mp hm_not_sup]

/-! ## Section 4: Black-Box Hitting Set for `UPT-SML` Circuits (`Theorem 5.8`) -/

/-- Prime-based weight map `Ω_p^{(k)}` sending variable `(i, j)` to
`(j, 2^(i*n+j) % p_0, ..., 2^(i*n+j) % p_{k-1})`. -/
def omegaWeight {d n k : Nat} (p : Fin k → Nat) (v : Fin d × Fin n) : Fin (k + 1) → Nat :=
  Fin.cons v.2.val (fun r => modWeight (p r) v)

private theorem omegaWeight_snoc {d n k : Nat} (p : Fin k → Nat) (q : Nat)
    (v : Fin d × Fin n) :
    omegaWeight (Fin.snoc p q) v = Fin.snoc (omegaWeight p v) (modWeight q v) := by
  funext idx
  cases idx using Fin.cases with
  | zero =>
      have h0 : (0 : Fin (k + 2)) = Fin.castSucc (0 : Fin (k + 1)) := rfl
      simp only [omegaWeight]
      rw [Fin.cons_zero, h0, Fin.snoc_castSucc, Fin.cons_zero]
  | succ j =>
      simp only [omegaWeight, Fin.cons_succ]
      induction j using Fin.lastCases with
      | last =>
          have hlast : (Fin.last k).succ = Fin.last (k + 1) := rfl
          rw [Fin.snoc_last, hlast, Fin.snoc_last]
      | cast j' =>
          have hsucc : j'.castSucc.succ = j'.succ.castSucc := rfl
          rw [Fin.snoc_castSucc, hsucc, Fin.snoc_castSucc, Fin.cons_succ]

private theorem omegaWeight_le_max {d n k M : Nat} {p : Fin k → Nat}
    (hp_pos : ∀ idx : Fin k, 1 ≤ p idx) (hp_le : ∀ idx : Fin k, p idx ≤ M)
    (v : Fin d × Fin n) (idx : Fin (k + 1)) :
    omegaWeight p v idx ≤ max n M := by
  cases idx using Fin.cases with
  | zero =>
      simp only [omegaWeight, Fin.cons_zero]
      exact le_trans (Nat.le_of_lt v.2.isLt) (le_max_left n M)
  | succ r =>
      simp only [omegaWeight, Fin.cons_succ, modWeight]
      have hlt : baseWeight v % p r < p r := Nat.mod_lt _ (hp_pos r)
      exact le_trans (le_of_lt hlt) (le_trans (hp_le r) (le_max_right n M))

private theorem isBIWA_snoc {F : Type*} [CommRing F] {d n k : Nat}
    {V : Submodule F (MvPolynomial (Fin d × Fin n) F)}
    {wt : Fin d × Fin n → (Fin k → Nat)} {B : Finset (Fin d × Fin n →₀ Nat)}
    (hbiwa : IsBIWA V wt B) (w : Fin d × Fin n → Nat) :
    IsBIWA V (fun v => Fin.snoc (wt v) (w v)) B := by
  have hwt : ∀ m : Fin d × Fin n →₀ Nat,
      monVecWt (fun v => Fin.snoc (wt v) (w v)) m =
        Fin.snoc (monVecWt wt m) (monWeight w m) := by
    intro m; funext r
    induction r using Fin.lastCases with
    | last => simp [monVecWt, monWeight]
    | cast j => simp [monVecWt]
  refine ⟨fun m₁ hm₁ m₂ hm₂ hne heqw => ?_, fun m hm_not => ?_⟩
  · apply hbiwa.inj_on m₁ hm₁ m₂ hm₂ hne
    rw [hwt m₁, hwt m₂] at heqw
    funext j
    have hj := congrFun heqw j.castSucc
    simpa [Fin.snoc_castSucc] using hj
  · rcases hbiwa.lower_span m hm_not with ⟨c, hc_supp, hcoeff⟩
    refine ⟨c, fun b hcb => ?_, hcoeff⟩
    have hb := hc_supp b hcb
    refine ⟨hb.1, ?_⟩
    rw [hwt b, hwt m]
    exact wtLt_snoc _ _ hb.2

/-- Reachability of gate indices from `C.out` inside `UPTSMLCircuit C`. -/
inductive IsSMLReachable {F : Type*} {d n : Nat} (C : UPTSMLCircuit F d n) : Nat → Prop where
  | out : IsSMLReachable C C.out
  | sum {g terms c ch} : IsSMLReachable C g → C.gates[g]? = some (.sum terms) →
      (c, ch) ∈ terms → IsSMLReachable C ch
  | mul_left {g l r} : IsSMLReachable C g → C.gates[g]? = some (.mul l r) → IsSMLReachable C l
  | mul_right {g l r} : IsSMLReachable C g → C.gates[g]? = some (.mul l r) → IsSMLReachable C r

private theorem isSMLReachable_lt {F : Type*} {d n : Nat} {C : UPTSMLCircuit F d n}
    {g : Nat} (h : IsSMLReachable C g) : g < C.gates.length := by
  induction h with
  | out => exact C.out_lt
  | sum _ hg hm ih =>
      have := C.wf hg _ hm
      omega
  | mul_left _ hg ih =>
      have := (C.wf hg).1
      omega
  | mul_right _ hg ih =>
      have := (C.wf hg).2
      omega

private def gateMulDepth {F : Type*} {d n : Nat} (C : UPTSMLCircuit F d n) (g : Nat) : Nat :=
  uptSmlMulDepthFuel C.gates (g + 1) g

private theorem gateMulDepth_eq {F : Type*} {d n : Nat} (C : UPTSMLCircuit F d n)
    {g : Nat} (hg : g < C.gates.length) :
    gateMulDepth C g =
      match C.gates[g]? with
      | some (.var _ _) | none => 0
      | some (.sum terms) => (terms.map fun (_, ch) => gateMulDepth C ch).foldr max 0
      | some (.mul l r) => max (gateMulDepth C l) (gateMulDepth C r) + 1 := by
  have hst : ∀ (i f₁ f₂ : Nat), i < C.gates.length → i < f₁ → i < f₂ →
      uptSmlMulDepthFuel C.gates f₁ i = uptSmlMulDepthFuel C.gates f₂ i := by
    intro i f₁ f₂ hi hf₁ hf₂
    induction i using Nat.strong_induction_on generalizing f₁ f₂ with
    | h k ih =>
        cases f₁ with
        | zero => omega
        | succ m₁ =>
            cases f₂ with
            | zero => omega
            | succ m₂ =>
                simp only [uptSmlMulDepthFuel]
                cases hcg : C.gates[k]? with
                | none => rfl
                | some gate =>
                    cases gate with
                    | var _ _ => rfl
                    | sum terms =>
                        dsimp only; congr 1
                        refine List.map_congr_left fun t ht => ?_
                        have hlt := C.wf hcg t ht
                        exact ih t.2 hlt m₁ m₂ (by omega) (by omega) (by omega)
                    | mul l r =>
                        rcases C.wf hcg with ⟨hl, hr⟩
                        dsimp only
                        rw [ih l hl m₁ m₂ (by omega) (by omega) (by omega),
                          ih r hr m₁ m₂ (by omega) (by omega) (by omega)]
  unfold gateMulDepth
  conv_lhs => unfold uptSmlMulDepthFuel
  cases hcg : C.gates[g]? with
  | none => rfl
  | some gate =>
      cases gate with
      | var _ _ => rfl
      | sum terms =>
          dsimp only; congr 1
          refine List.map_congr_left fun t ht => ?_
          have hlt := C.wf hcg t ht
          exact hst t.2 g (t.2 + 1) (by omega) hlt (by omega)
      | mul l r =>
          rcases C.wf hcg with ⟨hl, hr⟩
          dsimp only
          rw [hst l g (l + 1) (by omega) hl (by omega),
            hst r g (r + 1) (by omega) hr (by omega)]

private theorem list_le_foldr_max {α : Type*} (l : List α) (f : α → Nat) {a : α}
    (ha : a ∈ l) : f a ≤ (l.map f).foldr max 0 := by
  induction l with
  | nil => simp at ha
  | cons x xs ih =>
      simp only [List.map_cons, List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl | hxs
      · exact le_max_left _ _
      · exact le_trans (ih hxs) (le_max_right _ _)

private theorem isSMLReachable_mulDepth_le {F : Type*} {d n : Nat}
    {C : UPTSMLCircuit F d n} {g : Nat} (h : IsSMLReachable C g) :
    gateMulDepth C g ≤ C.mulDepth := by
  induction h with
  | out => rfl
  | sum hr hg hm ih =>
      rename_i g' terms c ch
      have hg' : g' < C.gates.length := isSMLReachable_lt hr
      have heq := gateMulDepth_eq C hg'
      rw [hg] at heq
      dsimp only at heq
      have hle : gateMulDepth C ch ≤
          (terms.map fun x => gateMulDepth C x.2).foldr max 0 :=
        list_le_foldr_max terms (fun x => gateMulDepth C x.2) hm
      rw [← heq] at hle
      exact le_trans hle ih
  | mul_left hr hg ih =>
      rename_i g' l r
      have hg' : g' < C.gates.length := isSMLReachable_lt hr
      have heq := gateMulDepth_eq C hg'
      rw [hg] at heq
      dsimp only at heq
      rw [heq] at ih
      exact le_trans (Nat.le_succ_of_le (le_max_left _ _)) ih
  | mul_right hr hg ih =>
      rename_i g' l r
      have hg' : g' < C.gates.length := isSMLReachable_lt hr
      have heq := gateMulDepth_eq C hg'
      rw [hg] at heq
      dsimp only at heq
      rw [heq] at ih
      exact le_trans (Nat.le_succ_of_le (le_max_right _ _)) ih

private noncomputable def reachAtPos {F : Type*} {d n : Nat}
    (C : UPTSMLCircuit F d n) (typeOf : Nat → TreePos) (pos : TreePos) : Finset Nat :=
  letI := Classical.propDecidable
  (Finset.range C.gates.length).filter fun g => IsSMLReachable C g ∧ typeOf g = pos

private theorem mem_reachAtPos {F : Type*} {d n : Nat}
    {C : UPTSMLCircuit F d n} {typeOf : Nat → TreePos} {pos : TreePos} {g : Nat} :
    g ∈ reachAtPos C typeOf pos ↔ IsSMLReachable C g ∧ typeOf g = pos := by
  classical
  simp only [reachAtPos, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨isSMLReachable_lt h.1, h⟩

private noncomputable def posMulDepth {F : Type*} {d n : Nat}
    (C : UPTSMLCircuit F d n) (typeOf : Nat → TreePos) (pos : TreePos) : Nat :=
  (reachAtPos C typeOf pos).sup (gateMulDepth C)

private noncomputable def smlPosSpace {F : Type*} [Field F] {d n : Nat}
    (C : UPTSMLCircuit F d n) (typeOf : Nat → TreePos) (pos : TreePos) :
    Submodule F (MvPolynomial (Fin d × Fin n) F) :=
  Submodule.span F ((fun g => C.evalGate g) '' (reachAtPos C typeOf pos : Set Nat))

private theorem smlPosSpace_setMultilinear {F : Type*} [Field F] {d n : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w) (pos : TreePos) :
    ∀ f ∈ smlPosSpace C typeOf pos, SetMultilinear (partAt pos) f := by
  intro f hf
  unfold smlPosSpace at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨g, hg, rfl⟩
      have hrg := mem_reachAtPos.mp hg
      have hlt := isSMLReachable_lt hrg.1
      have hsml := hT.evalGate_setMultilinear g hlt
      rwa [hrg.2] at hsml
  | zero => intro m hm; simp at hm
  | add x y _ _ ihx ihy => exact setMultilinear_add ihx ihy
  | smul a x _ ihx => exact setMultilinear_smul a ihx

private theorem posMulDepth_root_le {F : Type*} {d n : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (_hT : TypedUPTSML C T typeOf partAt w) :
    posMulDepth C typeOf [] ≤ C.mulDepth := by
  unfold posMulDepth
  rw [Finset.sup_le_iff]
  intro g hg
  exact isSMLReachable_mulDepth_le (mem_reachAtPos.mp hg).1

private theorem smlPosSpace_sum_le {F : Type*} [Field F] {d n : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w)
    (pos : TreePos) {S : ParseShape} (hS : T.subtree? pos = some (.sum S)) :
    smlPosSpace C typeOf pos ≤ smlPosSpace C typeOf (pos ++ [.sumChild]) := by
  intro f hf
  unfold smlPosSpace at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨g, hg, rfl⟩
      have hrg := mem_reachAtPos.mp hg
      have hlt := isSMLReachable_lt hrg.1
      dsimp only
      rw [C.evalGate_eq hlt]
      cases hcg : C.gates[g]? with
      | none => exact absurd hcg (by simp [hlt])
      | some gate =>
          cases gate with
          | var p j =>
              have hleaf := (hT.var_leaf g p j hcg).1
              rw [hrg.2, hS] at hleaf; cases hleaf
          | mul l r =>
              rcases (hT.mul_step g l r hcg).1 with ⟨L, R, hLR⟩
              rw [hrg.2, hS] at hLR; cases hLR
          | sum terms =>
              rcases hT.sum_step g terms hcg with ⟨_, hch, _⟩
              dsimp only
              have hlist : ∀ ts : List (F × Nat), (∀ t ∈ ts, t ∈ terms) →
                  (ts.map fun (c, ch) => c • C.evalGate ch).sum ∈
                    smlPosSpace C typeOf (pos ++ [.sumChild]) := by
                intro ts hsub
                induction ts with
                | nil => simp
                | cons a as ihas =>
                    rcases a with ⟨ca, cha⟩
                    have ha_mem := hsub (ca, cha) List.mem_cons_self
                    have hreach_ch : IsSMLReachable C cha :=
                      IsSMLReachable.sum hrg.1 hcg ha_mem
                    have hpos_ch : typeOf cha = pos ++ [.sumChild] := by
                      rw [hch (ca, cha) ha_mem, hrg.2]
                    have hmem_ch : C.evalGate cha ∈ smlPosSpace C typeOf (pos ++ [.sumChild]) :=
                      Submodule.subset_span ⟨cha, mem_reachAtPos.mpr ⟨hreach_ch, hpos_ch⟩, rfl⟩
                    simp only [List.map_cons, List.sum_cons]
                    exact Submodule.add_mem _ (Submodule.smul_mem _ ca hmem_ch)
                      (ihas fun t ht => hsub t (List.mem_cons_of_mem _ ht))
              exact hlist terms fun _ ht => ht
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | smul a _ _ ih1 => exact Submodule.smul_mem _ a ih1

private theorem posMulDepth_sumChild_le {F : Type*} {d n : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w) (pos : TreePos) :
    posMulDepth C typeOf (pos ++ [.sumChild]) ≤ posMulDepth C typeOf pos := by
  unfold posMulDepth
  rw [Finset.sup_le_iff]
  intro u hu
  rcases mem_reachAtPos.mp hu with ⟨hreach_u, hpos_u⟩
  have hparent : ∀ {u' : Nat}, IsSMLReachable C u' → typeOf u' = pos ++ [.sumChild] →
      ∃ g, IsSMLReachable C g ∧ typeOf g = pos ∧ gateMulDepth C u' ≤ gateMulDepth C g := by
    intro u' hr
    cases hr with
    | out =>
        intro hp
        rw [hT.out_pos] at hp
        have := congrArg List.length hp
        simp at this
    | sum hg hcg hm =>
        intro hp
        rename_i g terms _c
        rcases hT.sum_step g terms hcg with ⟨_, hch, _⟩
        have h2 : typeOf g ++ [.sumChild] = pos ++ [.sumChild] := (hch _ hm).symm.trans hp
        have hg_pos : typeOf g = pos := List.append_cancel_right h2
        have hg_lt := isSMLReachable_lt hg
        have hmd := gateMulDepth_eq C hg_lt
        rw [hcg] at hmd; dsimp only at hmd
        have hle := list_le_foldr_max terms (fun x => gateMulDepth C x.2) hm
        rw [← hmd] at hle
        exact ⟨g, hg, hg_pos, hle⟩
    | mul_left hg hcg =>
        intro hp
        rename_i g r
        rcases hT.mul_step g u' r hcg with ⟨_, htl, _, _, _⟩
        have h2 : typeOf g ++ [.mulLeft] = pos ++ [.sumChild] := htl.symm.trans hp
        exfalso
        have := congrArg List.getLast? h2
        simp at this
    | mul_right hg hcg =>
        intro hp
        rename_i g l
        rcases hT.mul_step g l u' hcg with ⟨_, _, htr, _, _⟩
        have h2 : typeOf g ++ [.mulRight] = pos ++ [.sumChild] := htr.symm.trans hp
        exfalso
        have := congrArg List.getLast? h2
        simp at this
  rcases hparent hreach_u hpos_u with ⟨g, hg_r, hg_pos, hle⟩
  exact le_trans hle (Finset.le_sup (f := gateMulDepth C) (mem_reachAtPos.mpr ⟨hg_r, hg_pos⟩))

private theorem smlPosSpace_mul_le {F : Type*} [Field F] {d n : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w)
    (pos : TreePos) {L R : ParseShape} (hLR : T.subtree? pos = some (.mul L R)) :
    smlPosSpace C typeOf pos ≤
      prodSubmodule (smlPosSpace C typeOf (pos ++ [.mulLeft]))
        (smlPosSpace C typeOf (pos ++ [.mulRight])) := by
  intro f hf
  unfold smlPosSpace at hf
  induction hf using Submodule.span_induction with
  | mem x hx =>
      rcases hx with ⟨g, hg, rfl⟩
      have hrg := mem_reachAtPos.mp hg
      have hlt := isSMLReachable_lt hrg.1
      dsimp only
      rw [C.evalGate_eq hlt]
      cases hcg : C.gates[g]? with
      | none => exact absurd hcg (by simp [hlt])
      | some gate =>
          cases gate with
          | var p j =>
              have hleaf := (hT.var_leaf g p j hcg).1
              rw [hrg.2, hLR] at hleaf; cases hleaf
          | sum terms =>
              rcases (hT.sum_step g terms hcg).1 with ⟨S, hS⟩
              rw [hrg.2, hLR] at hS; cases hS
          | mul l r =>
              rcases hT.mul_step g l r hcg with ⟨_, htl, htr, _, _⟩
              dsimp only
              have hl_mem : C.evalGate l ∈ smlPosSpace C typeOf (pos ++ [.mulLeft]) :=
                Submodule.subset_span ⟨l, mem_reachAtPos.mpr
                  ⟨IsSMLReachable.mul_left hrg.1 hcg, htl.trans (by rw [hrg.2])⟩, rfl⟩
              have hr_mem : C.evalGate r ∈ smlPosSpace C typeOf (pos ++ [.mulRight]) :=
                Submodule.subset_span ⟨r, mem_reachAtPos.mpr
                  ⟨IsSMLReachable.mul_right hrg.1 hcg, htr.trans (by rw [hrg.2])⟩, rfl⟩
              exact Submodule.subset_span ⟨C.evalGate l, hl_mem, C.evalGate r, hr_mem, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
  | smul a _ _ ih1 => exact Submodule.smul_mem _ a ih1

private theorem mul_pos_children_depth {F : Type*} {d n : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w)
    (pos : TreePos) {L R : ParseShape} (_hLR : T.subtree? pos = some (.mul L R))
    (k : Nat) (hdep : posMulDepth C typeOf pos ≤ k + 1) :
    posMulDepth C typeOf (pos ++ [.mulLeft]) ≤ k ∧
    posMulDepth C typeOf (pos ++ [.mulRight]) ≤ k := by
  have hparent : ∀ {dir : TreeDir}, (dir = .mulLeft ∨ dir = .mulRight) →
      ∀ {u' : Nat}, IsSMLReachable C u' → typeOf u' = pos ++ [dir] →
      ∃ g, IsSMLReachable C g ∧ typeOf g = pos ∧ gateMulDepth C u' + 1 ≤ gateMulDepth C g := by
    intro dir hdir u' hr
    cases hr with
    | out =>
        intro hp
        rw [hT.out_pos] at hp
        have := congrArg List.length hp
        simp at this
    | sum hg hcg hm =>
        intro hp
        rename_i g terms _c
        rcases hT.sum_step g terms hcg with ⟨_, hch, _⟩
        have h2 : typeOf g ++ [.sumChild] = pos ++ [dir] := (hch _ hm).symm.trans hp
        exfalso
        have hlast := congrArg List.getLast? h2
        rcases hdir with rfl | rfl <;> simp at hlast
    | mul_left hg hcg =>
        intro hp
        rename_i g r
        rcases hT.mul_step g u' r hcg with ⟨_, htl, _, _, _⟩
        have h2 : typeOf g ++ [.mulLeft] = pos ++ [dir] := htl.symm.trans hp
        have hlast := congrArg List.getLast? h2
        rcases hdir with rfl | rfl
        · have hg_pos : typeOf g = pos := List.append_cancel_right h2
          have hg_lt := isSMLReachable_lt hg
          have hmd := gateMulDepth_eq C hg_lt
          rw [hcg] at hmd; dsimp only at hmd
          exact ⟨g, hg, hg_pos, by rw [hmd]; exact Nat.add_le_add_right (le_max_left _ _) 1⟩
        · simp at hlast
    | mul_right hg hcg =>
        intro hp
        rename_i g l
        rcases hT.mul_step g l u' hcg with ⟨_, _, htr, _, _⟩
        have h2 : typeOf g ++ [.mulRight] = pos ++ [dir] := htr.symm.trans hp
        have hlast := congrArg List.getLast? h2
        rcases hdir with rfl | rfl
        · simp at hlast
        · have hg_pos : typeOf g = pos := List.append_cancel_right h2
          have hg_lt := isSMLReachable_lt hg
          have hmd := gateMulDepth_eq C hg_lt
          rw [hcg] at hmd; dsimp only at hmd
          exact ⟨g, hg, hg_pos, by rw [hmd]; exact Nat.add_le_add_right (le_max_right _ _) 1⟩
  constructor
  · unfold posMulDepth
    rw [Finset.sup_le_iff]
    intro u hu
    rcases mem_reachAtPos.mp hu with ⟨hr_u, hp_u⟩
    rcases hparent (Or.inl rfl) hr_u hp_u with ⟨g, hg_r, hg_pos, hle⟩
    have hg_le : gateMulDepth C g ≤ posMulDepth C typeOf pos :=
      Finset.le_sup (f := gateMulDepth C) (mem_reachAtPos.mpr ⟨hg_r, hg_pos⟩)
    omega
  · unfold posMulDepth
    rw [Finset.sup_le_iff]
    intro u hu
    rcases mem_reachAtPos.mp hu with ⟨hr_u, hp_u⟩
    rcases hparent (Or.inr rfl) hr_u hp_u with ⟨g, hg_r, hg_pos, hle⟩
    have hg_le : gateMulDepth C g ≤ posMulDepth C typeOf pos :=
      Finset.le_sup (f := gateMulDepth C) (mem_reachAtPos.mpr ⟨hg_r, hg_pos⟩)
    omega

private theorem mul_pos_empty_of_depth_zero {F : Type*} {d n : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w)
    (pos : TreePos) {L R : ParseShape} (hLR : T.subtree? pos = some (.mul L R))
    (h0 : posMulDepth C typeOf pos = 0) :
    reachAtPos C typeOf pos = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro g hg
  rcases mem_reachAtPos.mp hg with ⟨hr_g, hp_g⟩
  have hlt := isSMLReachable_lt hr_g
  cases hcg : C.gates[g]? with
  | none => exact absurd hcg (by simp [hlt])
  | some gate =>
      cases gate with
      | var p j =>
          have hleaf := (hT.var_leaf g p j hcg).1
          rw [hp_g, hLR] at hleaf; cases hleaf
      | sum terms =>
          rcases (hT.sum_step g terms hcg).1 with ⟨S, hS⟩
          rw [hp_g, hLR] at hS; cases hS
      | mul l r =>
          have hmd := gateMulDepth_eq C hlt
          rw [hcg] at hmd; dsimp only at hmd
          have hle : gateMulDepth C g ≤ posMulDepth C typeOf pos :=
            Finset.le_sup (f := gateMulDepth C) hg
          rw [hmd, h0] at hle
          exact absurd hle (Nat.not_succ_le_zero _)

private noncomputable def posGens {F : Type*} [Field F] {d n : Nat}
    (C : UPTSMLCircuit F d n) (typeOf : Nat → TreePos) (pos : TreePos) :
    Fin (reachAtPos C typeOf pos).card → MvPolynomial (Fin d × Fin n) F :=
  fun i => C.evalGate ((reachAtPos C typeOf pos).equivFin.symm i).1

private theorem smlPosSpace_eq_span_posGens {F : Type*} [Field F] {d n : Nat}
    (C : UPTSMLCircuit F d n) (typeOf : Nat → TreePos) (pos : TreePos) :
    smlPosSpace C typeOf pos = Submodule.span F (Set.range (posGens C typeOf pos)) := by
  classical
  unfold smlPosSpace
  congr 1
  ext f
  simp only [Set.mem_image, Finset.mem_coe, Set.mem_range, posGens]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨(reachAtPos C typeOf pos).equivFin ⟨g, hg⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨((reachAtPos C typeOf pos).equivFin.symm i).1,
      ((reachAtPos C typeOf pos).equivFin.symm i).2, rfl⟩

private theorem reachAtPos_card_le {F : Type*} {d n : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w) (pos : TreePos) :
    (reachAtPos C typeOf pos).card ≤ w := by
  classical
  refine le_trans (Finset.card_le_card ?_) (hT.width_bound pos)
  intro g hg
  simp only [reachAtPos, Finset.mem_filter, Finset.mem_range] at hg ⊢
  exact ⟨hg.1, hg.2.2⟩

private noncomputable def parseShapeMulPositions : ParseShape → Finset TreePos
  | .leaf => ∅
  | .sum c => (parseShapeMulPositions c).image (.sumChild :: ·)
  | .mul l r =>
      insert [] ((parseShapeMulPositions l).image (.mulLeft :: ·) ∪
        (parseShapeMulPositions r).image (.mulRight :: ·))

private theorem mem_parseShapeMulPositions :
    ∀ (T : ParseShape) (pos : TreePos),
      pos ∈ parseShapeMulPositions T ↔
        T.ValidPos pos ∧ ∃ L R, T.subtree? pos = some (.mul L R)
  | .leaf, pos => by
      simp only [parseShapeMulPositions, Finset.notMem_empty, false_iff, not_and, not_exists]
      intro hvp L R hsub
      cases pos <;> simp [ParseShape.subtree?] at hsub
  | .sum c, pos => by
      simp only [parseShapeMulPositions, Finset.mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rcases (mem_parseShapeMulPositions c p).mp hp with ⟨hvp, L, R, hsub⟩
        exact ⟨hvp, L, R, hsub⟩
      · rintro ⟨hvp, L, R, hsub⟩
        cases pos with
        | nil => simp [ParseShape.subtree?] at hsub
        | cons dir rest =>
            cases dir with
            | sumChild =>
                exact ⟨rest, (mem_parseShapeMulPositions c rest).mpr ⟨hvp, L, R, hsub⟩, rfl⟩
            | mulLeft | mulRight => simp [ParseShape.subtree?] at hsub
  | .mul l r, pos => by
      simp only [parseShapeMulPositions, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (rfl | ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
        · exact ⟨by simp [ParseShape.ValidPos, ParseShape.subtree?], l, r, rfl⟩
        · rcases (mem_parseShapeMulPositions l p).mp hp with ⟨hvp, L, R, hsub⟩
          exact ⟨hvp, L, R, hsub⟩
        · rcases (mem_parseShapeMulPositions r p).mp hp with ⟨hvp, L, R, hsub⟩
          exact ⟨hvp, L, R, hsub⟩
      · rintro ⟨hvp, L, R, hsub⟩
        cases pos with
        | nil => left; rfl
        | cons dir rest =>
            cases dir with
            | sumChild => simp [ParseShape.subtree?] at hsub
            | mulLeft =>
                right; left
                exact ⟨rest, (mem_parseShapeMulPositions l rest).mpr ⟨hvp, L, R, hsub⟩, rfl⟩
            | mulRight =>
                right; right
                exact ⟨rest, (mem_parseShapeMulPositions r rest).mpr ⟨hvp, L, R, hsub⟩, rfl⟩

private theorem parseShapeMulPositions_card_le :
    ∀ T : ParseShape, (parseShapeMulPositions T).card ≤ T.leafCount - 1
  | .leaf => by simp [parseShapeMulPositions, ParseShape.leafCount]
  | .sum c => by
      simp only [parseShapeMulPositions, ParseShape.leafCount]
      exact le_trans Finset.card_image_le (parseShapeMulPositions_card_le c)
  | .mul l r => by
      simp only [parseShapeMulPositions, ParseShape.leafCount]
      have hl := parseShapeMulPositions_card_le l
      have hr := parseShapeMulPositions_card_le r
      have hl_pos := l.leafCount_pos
      have hr_pos := r.leafCount_pos
      calc
        (insert [] ((parseShapeMulPositions l).image (.mulLeft :: ·) ∪
            (parseShapeMulPositions r).image (.mulRight :: ·))).card
            ≤ ((parseShapeMulPositions l).image (.mulLeft :: ·) ∪
                (parseShapeMulPositions r).image (.mulRight :: ·)).card + 1 :=
              Finset.card_insert_le _ _
        _ ≤ ((parseShapeMulPositions l).image (.mulLeft :: ·)).card +
              ((parseShapeMulPositions r).image (.mulRight :: ·)).card + 1 := by
              gcongr; exact Finset.card_union_le _ _
        _ ≤ (parseShapeMulPositions l).card + (parseShapeMulPositions r).card + 1 :=
              Nat.add_le_add_right (Nat.add_le_add Finset.card_image_le Finset.card_image_le) 1
        _ ≤ (l.leafCount - 1) + (r.leafCount - 1) + 1 := by omega
        _ = l.leafCount + r.leafCount - 1 := by omega

private theorem leaf_biwa_base {F : Type*} [Field F] {d n : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w)
    (pos : TreePos) (hleaf : T.subtree? pos = some .leaf) :
    ∃ B : Finset (Fin d × Fin n →₀ Nat),
      B.card ≤ w ∧
      (∀ m ∈ B, IsSMLMonomial (partAt pos) m) ∧
      IsBIWA (smlPosSpace C typeOf pos) (omegaWeight (Fin.elim0 : Fin 0 → Nat)) B := by
  classical
  by_cases hne : (reachAtPos C typeOf pos).Nonempty
  · rcases hne with ⟨g₀, hg₀⟩
    have hrg₀ := mem_reachAtPos.mp hg₀
    have hlt₀ := isSMLReachable_lt hrg₀.1
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, partAt pos = {i₀} := by
      cases hcg : C.gates[g₀]? with
      | none => exact absurd hcg (by simp [hlt₀])
      | some gate =>
          cases gate with
          | var p j =>
              have hp := (hT.var_leaf g₀ p j hcg).2
              rw [hrg₀.2] at hp
              exact ⟨p, hp⟩
          | sum terms =>
              rcases (hT.sum_step g₀ terms hcg).1 with ⟨S, hS⟩
              rw [hrg₀.2, hleaf] at hS; cases hS
          | mul l r =>
              rcases (hT.mul_step g₀ l r hcg).1 with ⟨L, R, hLR⟩
              rw [hrg₀.2, hleaf] at hLR; cases hLR
    let Vfull : Submodule F (MvPolynomial (Fin d × Fin n) F) :=
      Submodule.span F (Set.range fun j : Fin n =>
        (MvPolynomial.X (i₀, j) : MvPolynomial (Fin d × Fin n) F))
    let Bfull : Finset (Fin d × Fin n →₀ Nat) :=
      Finset.univ.image fun j : Fin n => Finsupp.single (i₀, j) 1
    have hsub : smlPosSpace C typeOf pos ≤ Vfull := by
      intro f hf
      unfold smlPosSpace at hf
      induction hf using Submodule.span_induction with
      | mem x hx =>
          rcases hx with ⟨g, hg, rfl⟩
          have hrg := mem_reachAtPos.mp hg
          have hlt := isSMLReachable_lt hrg.1
          dsimp only
          rw [C.evalGate_eq hlt]
          cases hcg : C.gates[g]? with
          | none => exact absurd hcg (by simp [hlt])
          | some gate =>
              cases gate with
              | var p j =>
                  have hp := (hT.var_leaf g p j hcg).2
                  rw [hrg.2, hi₀] at hp
                  have hpi : p = i₀ := Finset.singleton_injective hp.symm
                  subst hpi
                  exact Submodule.subset_span ⟨j, rfl⟩
              | sum terms =>
                  rcases (hT.sum_step g terms hcg).1 with ⟨S, hS⟩
                  rw [hrg.2, hleaf] at hS; cases hS
              | mul l r =>
                  rcases (hT.mul_step g l r hcg).1 with ⟨L, R, hLR⟩
                  rw [hrg.2, hleaf] at hLR; cases hLR
      | zero => exact Submodule.zero_mem _
      | add _ _ _ _ ih1 ih2 => exact Submodule.add_mem _ ih1 ih2
      | smul a _ _ ih1 => exact Submodule.smul_mem _ a ih1
    have hBfull : IsBIWA Vfull (omegaWeight (Fin.elim0 : Fin 0 → Nat)) Bfull := by
      refine ⟨fun m₁ hm₁ m₂ hm₂ hne heq => ?_, fun m hm_not => ?_⟩
      · rcases Finset.mem_image.mp hm₁ with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hm₂ with ⟨j₂, _, rfl⟩
        have h0 := congrFun heq ⟨0, Nat.zero_lt_one⟩
        have hwt : ∀ j : Fin n,
            monVecWt (omegaWeight (Fin.elim0 : Fin 0 → Nat))
              (Finsupp.single (i₀, j) 1) ⟨0, Nat.zero_lt_one⟩ = j.val := by
          intro j
          simp only [monVecWt]
          rw [Finset.sum_eq_single (i₀, j)]
          · simp [omegaWeight]
          · intro v _ hv; simp [hv]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hwt j₁, hwt j₂] at h0
        have hj : j₁ = j₂ := Fin.ext h0
        subst hj; exact absurd rfl hne
      · refine ⟨fun _ => 0, fun _ h => absurd rfl h, fun f hf => ?_⟩
        simp only [zero_mul, Finset.sum_const_zero]
        induction hf using Submodule.span_induction with
        | mem x hx =>
            rcases hx with ⟨j, rfl⟩
            have hne : Finsupp.single (i₀, j) 1 ≠ m := fun h =>
              hm_not (h ▸ Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩)
            simp [MvPolynomial.coeff_X, hne]
        | zero => simp
        | add _ _ _ _ ih1 ih2 => simp [AddMonoidAlgebra.coeff_add, ih1, ih2]
        | smul a _ _ ih1 => simp [ih1]
    rcases lemma56_biwa_of_subspaces hBfull hsub (posGens C typeOf pos)
      (smlPosSpace_eq_span_posGens C typeOf pos) with ⟨B, hB_sub, hB_card, hB_biwa⟩
    refine ⟨B, le_trans hB_card (reachAtPos_card_le hT pos), fun m hm => ?_, hB_biwa⟩
    rcases Finset.mem_image.mp (hB_sub hm) with ⟨j, _, rfl⟩
    rw [hi₀]
    constructor
    · intro i hi
      rw [Finset.mem_singleton.mp hi]
      rw [Finset.sum_eq_single j]
      · simp
      · intro j' _ hj'; simp [hj']
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro i hi j'
      have hne : i ≠ i₀ := fun heq => hi (Finset.mem_singleton.mpr heq)
      simp [hne]
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    have hbot : smlPosSpace C typeOf pos = ⊥ := by
      simp [smlPosSpace, hne]
    rw [hbot]
    exact ⟨∅, Nat.zero_le w, fun _ h => by simp at h, isBIWA_empty_bot _⟩

private theorem extend_sum_biwa {F : Type*} [Field F] {d n m k : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w)
    (wt : Fin d × Fin n → (Fin m → Nat))
    (hleaf_mul : ∀ pos, T.ValidPos pos →
      (T.subtree? pos = some .leaf ∨ ∃ L R, T.subtree? pos = some (.mul L R)) →
      posMulDepth C typeOf pos ≤ k →
      ∃ B : Finset (Fin d × Fin n →₀ Nat),
        B.card ≤ w ∧ (∀ m ∈ B, IsSMLMonomial (partAt pos) m) ∧
        IsBIWA (smlPosSpace C typeOf pos) wt B) :
    ∀ (S : ParseShape) (pos : TreePos), T.subtree? pos = some S →
      posMulDepth C typeOf pos ≤ k →
      ∃ B : Finset (Fin d × Fin n →₀ Nat),
        B.card ≤ w ∧ (∀ m ∈ B, IsSMLMonomial (partAt pos) m) ∧
        IsBIWA (smlPosSpace C typeOf pos) wt B
  | .leaf, pos, hsub, hdep =>
      hleaf_mul pos (by simp [ParseShape.ValidPos, hsub]) (Or.inl hsub) hdep
  | .mul L R, pos, hsub, hdep =>
      hleaf_mul pos (by simp [ParseShape.ValidPos, hsub]) (Or.inr ⟨L, R, hsub⟩) hdep
  | .sum c, pos, hsub, hdep => by
      classical
      by_cases hne : (reachAtPos C typeOf pos).Nonempty
      · have hpart_eq : partAt (pos ++ [.sumChild]) = partAt pos := by
          rcases hne with ⟨g, hg⟩
          have hrg := mem_reachAtPos.mp hg
          have hlt := isSMLReachable_lt hrg.1
          cases hcg : C.gates[g]? with
          | none => exact absurd hcg (by simp [hlt])
          | some gate =>
              cases gate with
              | var p j =>
                  have hleaf := (hT.var_leaf g p j hcg).1
                  rw [hrg.2, hsub] at hleaf; cases hleaf
              | mul l r =>
                  rcases (hT.mul_step g l r hcg).1 with ⟨L, R, hLR⟩
                  rw [hrg.2, hsub] at hLR; cases hLR
              | sum terms =>
                  have hp := (hT.sum_step g terms hcg).2.2
                  rwa [hrg.2] at hp
        have hsub_ch : T.subtree? (pos ++ [.sumChild]) = some c := by
          rw [ParseShape.subtree?_append, hsub]; simp [ParseShape.subtree?]
        have hdep_ch : posMulDepth C typeOf (pos ++ [.sumChild]) ≤ k :=
          le_trans (posMulDepth_sumChild_le hT pos) hdep
        rcases extend_sum_biwa hT wt hleaf_mul c (pos ++ [.sumChild]) hsub_ch hdep_ch with
          ⟨B_ch, hB_card, hB_sml, hB_biwa⟩
        rcases lemma56_biwa_of_subspaces hB_biwa (smlPosSpace_sum_le hT pos hsub)
          (posGens C typeOf pos) (smlPosSpace_eq_span_posGens C typeOf pos) with
          ⟨B, hB_sub, hBc, hBi⟩
        refine ⟨B, le_trans hBc (reachAtPos_card_le hT pos), fun m hm => ?_, hBi⟩
        rw [← hpart_eq]
        exact hB_sml m (hB_sub hm)
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hbot : smlPosSpace C typeOf pos = ⊥ := by simp [smlPosSpace, hne]
        rw [hbot]
        exact ⟨∅, Nat.zero_le w, fun _ h => by simp at h, isBIWA_empty_bot _⟩

private theorem biwa_mul_step_abstract {F : Type*} [Field F] {d n k s : Nat}
    {S₁ S₂ : Finset (Fin d)} (hdisj : Disjoint S₁ S₂)
    {V₁ V₂ V : Submodule F (MvPolynomial (Fin d × Fin n) F)}
    (hsml₁ : ∀ f ∈ V₁, SetMultilinear S₁ f) (hsml₂ : ∀ f ∈ V₂, SetMultilinear S₂ f)
    (hsub_mul : V ≤ prodSubmodule V₁ V₂)
    (gens : Fin s → MvPolynomial (Fin d × Fin n) F)
    (hV_span : V = Submodule.span F (Set.range gens))
    {p : Fin k → Nat} {BL BR : Finset (Fin d × Fin n →₀ Nat)}
    (hBL_sml : ∀ m ∈ BL, IsSMLMonomial S₁ m) (hBR_sml : ∀ m ∈ BR, IsSMLMonomial S₂ m)
    (hBL_biwa : IsBIWA V₁ (omegaWeight p) BL) (hBR_biwa : IsBIWA V₂ (omegaWeight p) BR)
    (q : Nat) (hq : q.Prime)
    (hq_not : q ∉ badPrimesForSet ((BL ×ˢ BR).image fun pr => pr.1 + pr.2))
    (hBprod_ml : ∀ m ∈ (BL ×ˢ BR).image fun pr => pr.1 + pr.2, IsMultilinearMon m) :
    ∃ B_pos : Finset (Fin d × Fin n →₀ Nat),
      B_pos.card ≤ s ∧
      (∀ m ∈ B_pos, IsSMLMonomial (S₁ ∪ S₂) m) ∧
      IsBIWA V (omegaWeight (Fin.snoc p q)) B_pos := by
  let Bprod := (BL ×ˢ BR).image fun pr => pr.1 + pr.2
  have hsep := (lemma55_sparse_poly_pit Bprod hBprod_ml).2 q hq hq_not
  have h57 := lemma57_biwa_of_products hdisj hsml₁ hsml₂
    hBL_sml hBR_sml hBL_biwa hBR_biwa hsep
  have hcomb_eq :
      combineWt S₁ (omegaWeight p) (omegaWeight p) (modWeight q) =
        omegaWeight (d := d) (n := n) (Fin.snoc p q) := by
    funext v
    simp only [combineWt, ite_self, omegaWeight_snoc]
  have h57_biwa : IsBIWA (prodSubmodule V₁ V₂) (omegaWeight (Fin.snoc p q)) Bprod := by
    simpa [hcomb_eq] using h57.2.2
  rcases lemma56_biwa_of_subspaces h57_biwa hsub_mul gens hV_span with
    ⟨B_pos, hB_sub, hB_card, hB_biwa⟩
  exact ⟨B_pos, hB_card, fun m hm => h57.2.1 m (hB_sub hm), hB_biwa⟩

private theorem biwa_mul_step_at_pos {F : Type*} [Field F] {d n k : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w) (p : Fin k → Nat)
    (pos : TreePos) {L R : ParseShape} (hLR : T.subtree? pos = some (.mul L R))
    (hdep : posMulDepth C typeOf pos ≤ k + 1)
    (hbiwa_k : ∀ pos' : TreePos, T.ValidPos pos' → posMulDepth C typeOf pos' ≤ k →
      ∃ B : Finset (Fin d × Fin n →₀ Nat),
        B.card ≤ w ∧ (∀ m ∈ B, IsSMLMonomial (partAt pos') m) ∧
        IsBIWA (smlPosSpace C typeOf pos') (omegaWeight p) B) :
    ∃ B_prod : Finset (Fin d × Fin n →₀ Nat),
      B_prod.card ≤ w ^ 2 ∧
      (∀ m ∈ B_prod, IsMultilinearMon m) ∧
      ∀ q : Nat, q.Prime → q ∉ badPrimesForSet B_prod →
        ∃ B_pos : Finset (Fin d × Fin n →₀ Nat),
          B_pos.card ≤ w ∧
          (∀ m ∈ B_pos, IsSMLMonomial (partAt pos) m) ∧
          IsBIWA (smlPosSpace C typeOf pos) (omegaWeight (Fin.snoc p q)) B_pos := by
  rcases (reachAtPos C typeOf pos).eq_empty_or_nonempty with hemp | hne
  · refine ⟨∅, Nat.zero_le _, fun _ h => by simp at h, fun q _ _ => ?_⟩
    have hbot : smlPosSpace C typeOf pos = ⊥ := by simp [smlPosSpace, hemp]
    rw [hbot]
    exact ⟨∅, Nat.zero_le w, fun _ h => by simp at h, isBIWA_empty_bot _⟩
  · have hkids := mul_pos_children_depth hT pos hLR k hdep
    have hvpL : T.ValidPos (pos ++ [.mulLeft]) := by
      simp [ParseShape.ValidPos, ParseShape.subtree?_append, hLR, ParseShape.subtree?]
    have hvpR : T.ValidPos (pos ++ [.mulRight]) := by
      simp [ParseShape.ValidPos, ParseShape.subtree?_append, hLR, ParseShape.subtree?]
    rcases hbiwa_k (pos ++ [.mulLeft]) hvpL hkids.1 with ⟨BL, hBL_card, hBL_sml, hBL_biwa⟩
    rcases hbiwa_k (pos ++ [.mulRight]) hvpR hkids.2 with ⟨BR, hBR_card, hBR_sml, hBR_biwa⟩
    rcases hne with ⟨g₀, hg₀⟩
    have hrg₀ := mem_reachAtPos.mp hg₀
    have hlt₀ := isSMLReachable_lt hrg₀.1
    obtain ⟨hdisj, hpart_union⟩ :
        Disjoint (partAt (pos ++ [.mulLeft])) (partAt (pos ++ [.mulRight])) ∧
        partAt pos = partAt (pos ++ [.mulLeft]) ∪ partAt (pos ++ [.mulRight]) := by
      cases hcg : C.gates[g₀]? with
      | none => exact absurd hcg (by simp [hlt₀])
      | some gate =>
          cases gate with
          | var p j =>
              have hleaf := (hT.var_leaf g₀ p j hcg).1
              rw [hrg₀.2, hLR] at hleaf; cases hleaf
          | sum terms =>
              rcases (hT.sum_step g₀ terms hcg).1 with ⟨S, hS⟩
              rw [hrg₀.2, hLR] at hS; cases hS
          | mul l r =>
              have hm := hT.mul_step g₀ l r hcg
              rw [hrg₀.2] at hm
              exact ⟨hm.2.2.2.1, hm.2.2.2.2⟩
    let Bprod := (BL ×ˢ BR).image fun pr => pr.1 + pr.2
    have hBprod_sml_union : ∀ m ∈ Bprod,
        IsSMLMonomial (partAt (pos ++ [.mulLeft]) ∪ partAt (pos ++ [.mulRight])) m := by
      intro m hm
      rcases Finset.mem_image.mp hm with ⟨⟨m₁, m₂⟩, hm12, rfl⟩
      have hm1 := hBL_sml m₁ (Finset.mem_product.mp hm12).1
      have hm2 := hBR_sml m₂ (Finset.mem_product.mp hm12).2
      constructor
      · intro i hi
        simp only [Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib]
        rcases Finset.mem_union.mp hi with hi1 | hi2
        · have hi2 : i ∉ partAt (pos ++ [.mulRight]) := Finset.disjoint_left.mp hdisj hi1
          rw [hm1.1 i hi1, Finset.sum_eq_zero (fun j _ => hm2.2 i hi2 j), add_zero]
        · have hi1 : i ∉ partAt (pos ++ [.mulLeft]) := Finset.disjoint_right.mp hdisj hi2
          rw [Finset.sum_eq_zero (fun j _ => hm1.2 i hi1 j), zero_add, hm2.1 i hi2]
      · intro i hi j
        simp only [Finsupp.coe_add, Pi.add_apply]
        rw [hm1.2 i (fun h => hi (Finset.mem_union_left _ h)) j,
          hm2.2 i (fun h => hi (Finset.mem_union_right _ h)) j, add_zero]
    have hBprod_ml : ∀ m ∈ Bprod, IsMultilinearMon m := fun m hm =>
      isSMLMonomial_multilinear (hBprod_sml_union m hm)
    refine ⟨Bprod, ?_, hBprod_ml, fun q hq hq_not => ?_⟩
    · calc
        Bprod.card ≤ (BL ×ˢ BR).card := Finset.card_image_le
        _ = BL.card * BR.card := Finset.card_product BL BR
        _ ≤ w * w := Nat.mul_le_mul hBL_card hBR_card
        _ = w ^ 2 := by ring
    · have hsmlL := smlPosSpace_setMultilinear hT (pos ++ [.mulLeft])
      have hsmlR := smlPosSpace_setMultilinear hT (pos ++ [.mulRight])
      have hmul := smlPosSpace_mul_le hT pos hLR
      have hsp := smlPosSpace_eq_span_posGens C typeOf pos
      obtain ⟨B_pos, hB_card, hB_sml, hB_biwa⟩ :
          ∃ B_pos : Finset (Fin d × Fin n →₀ Nat),
            B_pos.card ≤ (reachAtPos C typeOf pos).card ∧
            (∀ m ∈ B_pos, IsSMLMonomial
              (partAt (pos ++ [.mulLeft]) ∪ partAt (pos ++ [.mulRight])) m) ∧
            IsBIWA (smlPosSpace C typeOf pos) (omegaWeight (Fin.snoc p q)) B_pos := by
        refine biwa_mul_step_abstract (F := F) (d := d) (n := n) (k := k)
          (s := (reachAtPos C typeOf pos).card)
          (S₁ := partAt (pos ++ [.mulLeft])) (S₂ := partAt (pos ++ [.mulRight]))
          hdisj
          (V₁ := smlPosSpace C typeOf (pos ++ [.mulLeft]))
          (V₂ := smlPosSpace C typeOf (pos ++ [.mulRight]))
          (V := smlPosSpace C typeOf pos)
          ?_ ?_ ?_ (posGens C typeOf pos) ?_ (p := p) (BL := BL) (BR := BR)
          ?_ ?_ ?_ ?_ q hq ?_ ?_
        · exact hsmlL
        · exact hsmlR
        · exact hmul
        · exact hsp
        · exact hBL_sml
        · exact hBR_sml
        · exact hBL_biwa
        · exact hBR_biwa
        · exact hq_not
        · exact hBprod_ml
      refine ⟨B_pos, le_trans hB_card (reachAtPos_card_le hT pos), fun m hm => ?_, hB_biwa⟩
      rw [hpart_union]
      exact hB_sml m hm

private theorem biwa_prime_succ_step {F : Type*} [Field F] {d n w : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)}
    (hT : TypedUPTSML C T typeOf partAt w) (hd : T.leafCount = d)
    {k : Nat} (p : Fin k → Nat)
    (hp_bound : ∀ idx : Fin k, (p idx).Prime ∧
      p idx ≤ erdosBound (d ^ 2 * n * Nat.choose (w ^ 2) 2))
    (hbiwa_k : ∀ pos : TreePos, T.ValidPos pos → posMulDepth C typeOf pos ≤ k →
      ∃ B : Finset (Fin d × Fin n →₀ Nat),
        B.card ≤ w ∧ (∀ m ∈ B, IsSMLMonomial (partAt pos) m) ∧
        IsBIWA (smlPosSpace C typeOf pos) (omegaWeight p) B) :
    ∃ p' : Fin (k + 1) → Nat,
      (∀ idx : Fin (k + 1), (p' idx).Prime ∧
        p' idx ≤ erdosBound (d ^ 2 * n * Nat.choose (w ^ 2) 2)) ∧
      ∀ pos : TreePos, T.ValidPos pos → posMulDepth C typeOf pos ≤ k + 1 →
        ∃ B : Finset (Fin d × Fin n →₀ Nat),
          B.card ≤ w ∧ (∀ m ∈ B, IsSMLMonomial (partAt pos) m) ∧
          IsBIWA (smlPosSpace C typeOf pos) (omegaWeight p') B := by
  classical
  let mulPoss := (parseShapeMulPositions T).filter fun pos =>
    posMulDepth C typeOf pos ≤ k + 1
  have hprod_exists : ∀ pos : TreePos, pos ∈ mulPoss →
      ∃ B_prod : Finset (Fin d × Fin n →₀ Nat),
        B_prod.card ≤ w ^ 2 ∧
        (∀ m ∈ B_prod, IsMultilinearMon m) ∧
        ∀ q : Nat, q.Prime → q ∉ badPrimesForSet B_prod →
          ∃ B_pos : Finset (Fin d × Fin n →₀ Nat),
            B_pos.card ≤ w ∧
            (∀ m ∈ B_pos, IsSMLMonomial (partAt pos) m) ∧
            IsBIWA (smlPosSpace C typeOf pos) (omegaWeight (Fin.snoc p q)) B_pos := by
    intro pos hpos
    have hpos_mul := (Finset.mem_filter.mp hpos).1
    have hpos_dep := (Finset.mem_filter.mp hpos).2
    rcases (mem_parseShapeMulPositions T pos).mp hpos_mul with ⟨_, L, R, hLR⟩
    exact biwa_mul_step_at_pos hT p pos hLR hpos_dep hbiwa_k
  choose Bprod hBp_card hBp_ml hBp_biwa using hprod_exists
  let Bad : Finset Nat :=
    mulPoss.attach.biUnion fun pos => badPrimesForSet (Bprod pos.1 pos.2)
  have hBad_card : Bad.card ≤ d ^ 2 * n * Nat.choose (w ^ 2) 2 := by
    have hm_card : mulPoss.card ≤ d := by
      calc
        mulPoss.card ≤ (parseShapeMulPositions T).card := Finset.card_filter_le _ _
        _ ≤ T.leafCount - 1 := parseShapeMulPositions_card_le T
        _ ≤ d := by omega
    have hstep : ∀ pos ∈ mulPoss.attach,
        (badPrimesForSet (Bprod pos.1 pos.2)).card ≤ Nat.choose (w ^ 2) 2 * (d * n) := by
      intro pos _
      have h55 := (lemma55_sparse_poly_pit (Bprod pos.1 pos.2) (hBp_ml pos.1 pos.2)).1
      have hch : Nat.choose (Bprod pos.1 pos.2).card 2 ≤ Nat.choose (w ^ 2) 2 :=
        Nat.choose_le_choose 2 (hBp_card pos.1 pos.2)
      exact le_trans h55 (Nat.mul_le_mul_right (d * n) hch)
    calc
      Bad.card ≤ ∑ pos ∈ mulPoss.attach, (badPrimesForSet (Bprod pos.1 pos.2)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _pos ∈ mulPoss.attach, Nat.choose (w ^ 2) 2 * (d * n) :=
        Finset.sum_le_sum hstep
      _ = mulPoss.attach.card * (Nat.choose (w ^ 2) 2 * (d * n)) := by simp
      _ = mulPoss.card * (Nat.choose (w ^ 2) 2 * (d * n)) := by rw [Finset.card_attach]
      _ ≤ d * (Nat.choose (w ^ 2) 2 * (d * n)) := Nat.mul_le_mul_right _ hm_card
      _ = d ^ 2 * n * Nat.choose (w ^ 2) 2 := by ring
  rcases exists_prime_le_erdosBound_not_mem (d ^ 2 * n * Nat.choose (w ^ 2) 2) Bad hBad_card with
    ⟨q, hq_le, hq_prime, hq_not_bad⟩
  refine ⟨Fin.snoc p q, fun idx => ?_, fun pos hvp hdep => ?_⟩
  · induction idx using Fin.lastCases with
    | last => rw [Fin.snoc_last]; exact ⟨hq_prime, hq_le⟩
    | cast j => rw [Fin.snoc_castSucc]; exact hp_bound j
  · cases hsub : T.subtree? pos with
    | none => exact absurd hsub (Option.isSome_iff_exists.mp hvp |> fun ⟨s, hs⟩ => by simp [hs])
    | some S_sub =>
        refine extend_sum_biwa hT (omegaWeight (Fin.snoc p q))
          (fun pos' hvp' hkind' hdep' => ?_) S_sub pos hsub hdep
        rcases hkind' with hleaf | ⟨L, R, hLR⟩
        · have hle0 : posMulDepth C typeOf pos' ≤ 0 := by
            unfold posMulDepth; rw [Finset.sup_le_iff]
            intro g hg
            have hrg := mem_reachAtPos.mp hg
            have hlt := isSMLReachable_lt hrg.1
            cases hcg : C.gates[g]? with
            | none => exact absurd hcg (by simp [hlt])
            | some gate =>
                cases gate with
                | var _ _ =>
                    have hmd := gateMulDepth_eq C hlt
                    rw [hcg] at hmd; dsimp only at hmd; omega
                | sum terms =>
                    rcases (hT.sum_step g terms hcg).1 with ⟨S, hS⟩
                    rw [hrg.2, hleaf] at hS; cases hS
                | mul l r =>
                    rcases (hT.mul_step g l r hcg).1 with ⟨L, R, hLR⟩
                    rw [hrg.2, hleaf] at hLR; cases hLR
          rcases hbiwa_k pos' hvp' (le_trans hle0 (Nat.zero_le k)) with ⟨B', hBc, hBs, hBb⟩
          have hsn := isBIWA_snoc hBb (modWeight q)
          have heq_om : (fun v : Fin d × Fin n => Fin.snoc (omegaWeight p v) (modWeight q v)) =
              omegaWeight (d := d) (n := n) (Fin.snoc p q) := by
            funext v; rw [omegaWeight_snoc]
          rw [heq_om] at hsn
          exact ⟨B', hBc, hBs, hsn⟩
        · have hmem_mul : pos' ∈ mulPoss :=
            Finset.mem_filter.mpr
              ⟨(mem_parseShapeMulPositions T pos').mpr ⟨hvp', L, R, hLR⟩, hdep'⟩
          have hq_not_pos : q ∉ badPrimesForSet (Bprod pos' hmem_mul) := by
            intro hmem
            apply hq_not_bad
            exact Finset.mem_biUnion.mpr ⟨⟨pos', hmem_mul⟩, Finset.mem_attach _ _, hmem⟩
          exact hBp_biwa pos' hmem_mul q hq_prime hq_not_pos

private theorem biwa_prime_induction {F : Type*} [Field F] {d n : Nat}
    {C : UPTSMLCircuit F d n} {T : ParseShape} {typeOf : Nat → TreePos}
    {partAt : TreePos → Finset (Fin d)} {w : Nat}
    (hT : TypedUPTSML C T typeOf partAt w) (hd : T.leafCount = d) :
    let M := erdosBound (d ^ 2 * n * Nat.choose (w ^ 2) 2)
    ∀ k : Nat, ∃ p : Fin k → Nat,
      (∀ idx : Fin k, (p idx).Prime ∧ p idx ≤ M) ∧
      ∀ pos : TreePos, T.ValidPos pos → posMulDepth C typeOf pos ≤ k →
        ∃ B : Finset (Fin d × Fin n →₀ Nat),
          B.card ≤ w ∧
          (∀ m ∈ B, IsSMLMonomial (partAt pos) m) ∧
          IsBIWA (smlPosSpace C typeOf pos) (omegaWeight p) B := by
  intro M k
  induction k with
  | zero =>
      refine ⟨Fin.elim0, fun idx => Fin.elim0 idx, fun pos hvp hdep => ?_⟩
      cases hsub : T.subtree? pos with
      | none => exact absurd hsub (Option.isSome_iff_exists.mp hvp |> fun ⟨s, hs⟩ => by simp [hs])
      | some S_sub =>
          refine extend_sum_biwa hT (omegaWeight (Fin.elim0 : Fin 0 → Nat))
            (fun pos' hvp' hkind' hdep' => ?_) S_sub pos hsub hdep
          rcases hkind' with hleaf | ⟨L, R, hLR⟩
          · exact leaf_biwa_base hT pos' hleaf
          · have hemp := mul_pos_empty_of_depth_zero hT pos' hLR (Nat.eq_zero_of_le_zero hdep')
            have hbot : smlPosSpace C typeOf pos' = ⊥ := by simp [smlPosSpace, hemp]
            rw [hbot]
            exact ⟨∅, Nat.zero_le w, fun _ h => by simp at h, isBIWA_empty_bot _⟩
  | succ k ih =>
      rcases ih with ⟨p, hp_bound, hbiwa_k⟩
      exact biwa_prime_succ_step hT hd p hp_bound hbiwa_k

/-- **Individual-Degree Grid Lemma (`Combinatorial Nullstellensatz` / `Schwartz–Zippel`):**
Over ANY `[Field F]`, if `Q : MvPolynomial (Fin m) F` is nonzero and `Q.degreeOf idx < A.card`
for every coordinate `idx : Fin m`, then `Q` does not vanish identically on `Fin m → A`. -/
theorem mvPoly_ne_zero_of_ne_zero_on_pi {F : Type*} [Field F] :
    ∀ {m : Nat} (A : Finset F) (Q : MvPolynomial (Fin m) F),
      Q ≠ 0 → (∀ idx : Fin m, Q.degreeOf idx < A.card) →
      ∃ a : Fin m → F, (∀ idx : Fin m, a idx ∈ A) ∧ MvPolynomial.eval a Q ≠ 0
  | 0, A, Q, hQ0, _ => by
      have hC : Q = MvPolynomial.C (Q.coeff 0) := by
        ext d
        have hd : d = 0 := Subsingleton.elim d 0
        subst hd
        simp [MvPolynomial.coeff_C]
      have hc0 : Q.coeff 0 ≠ 0 := by
        intro hz
        apply hQ0
        rw [hC, hz, map_zero]
      refine ⟨Fin.elim0, fun idx => Fin.elim0 idx, ?_⟩
      rw [hC, MvPolynomial.eval_C]
      exact hc0
  | m + 1, A, Q, hQ0, hdeg => by
      classical
      let P := MvPolynomial.finSuccEquiv F m Q
      have hP0 : P ≠ 0 := by
        intro h
        apply hQ0
        exact (MvPolynomial.finSuccEquiv F m).injective (by simpa [P] using h)
      let c₀ := P.coeff P.natDegree
      have hc₀_nz : c₀ ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      have hc₀_deg : ∀ j : Fin m, c₀.degreeOf j < A.card := fun j =>
        lt_of_le_of_lt (MvPolynomial.degreeOf_coeff_finSuccEquiv Q j P.natDegree) (hdeg j.succ)
      rcases mvPoly_ne_zero_of_ne_zero_on_pi A c₀ hc₀_nz hc₀_deg with ⟨s, hsA, hs_nz⟩
      let U := Polynomial.map (MvPolynomial.eval s) P
      have hU_nz : U ≠ 0 := by
        intro hU0
        apply hs_nz
        have hc := congrArg (fun p : Polynomial F => p.coeff P.natDegree) hU0
        simpa [U, c₀] using hc
      have hU_deg : U.natDegree ≤ P.natDegree := Polynomial.natDegree_map_le
      have hP_deg : P.natDegree = Q.degreeOf 0 := MvPolynomial.natDegree_finSuccEquiv Q
      have hroots_lt : U.roots.toFinset.card < A.card := by
        have h1 := Multiset.toFinset_card_le U.roots
        have h2 := Polynomial.card_roots' U
        have h3 := hdeg 0
        omega
      have hex_y : ∃ y ∈ A, y ∉ U.roots := by
        by_contra hall
        push Not at hall
        have hsub : A ⊆ U.roots.toFinset := fun y hy => Multiset.mem_toFinset.mpr (hall y hy)
        have hle := Finset.card_le_card hsub
        omega
      rcases hex_y with ⟨y, hyA, hy_not_root⟩
      have hy_nz : Polynomial.eval y U ≠ 0 := fun h =>
        hy_not_root ((Polynomial.mem_roots hU_nz).mpr h)
      refine ⟨Fin.cons y s, Fin.cases hyA hsA, ?_⟩
      rw [MvPolynomial.eval_eq_eval_mv_eval']
      exact hy_nz

/-- Finite set of all prime numbers `≤ M`. -/
def primeFinset (M : Nat) : Finset Nat :=
  (Finset.range (M + 1)).filter Nat.Prime

/-- Explicit BIWA evaluation point `(a₀ ^ j * ∏ k, a_{k+1} ^ (2^(i*n+j) % p_k))` over `F`. -/
noncomputable def biwaPoint {F : Type*} [CommSemiring F] {d n r : Nat}
    (p : Fin r → Nat) (a : Fin (r + 1) → F) (v : Fin d × Fin n) : F :=
  ∏ idx : Fin (r + 1), (a idx) ^ (omegaWeight p v idx)

section BIWAHittingSet

open Classical

/-- Explicit quasipolynomial black-box hitting set for `UPT-SML` circuits of depth `r`,
block count `d`, block size `n`, and prime bound `M` over grid `A ⊆ F`. -/
noncomputable def biwaHittingSet (F : Type*) [CommSemiring F]
    (n d M r : Nat) (A : Finset F) : Finset (Fin d × Fin n → F) :=
  let P := primeFinset M
  ((Fintype.piFinset fun _ : Fin r => P) ×ˢ
    (Fintype.piFinset fun _ : Fin (r + 1) => A)).image
    fun pa => biwaPoint (d := d) (n := n) pa.1 pa.2

/-- Cardinality bound `(biwaHittingSet F n d M r A).card ≤ M ^ r * A.card ^ (r + 1)`. -/
theorem biwaHittingSet_card_le (F : Type*) [CommSemiring F]
    (n d M r : Nat) (A : Finset F) :
    (biwaHittingSet F n d M r A).card ≤ M ^ r * A.card ^ (r + 1) := by
  have hP_card : (primeFinset M).card ≤ M := by
    have hsub : primeFinset M ⊆ (Finset.range (M + 1)).erase 0 := by
      intro p hp
      simp only [primeFinset, Finset.mem_filter, Finset.mem_range] at hp
      exact Finset.mem_erase.mpr ⟨hp.2.ne_zero, Finset.mem_range.mpr hp.1⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.zero_lt_succ M)),
      Finset.card_range] at hle
    exact hle
  unfold biwaHittingSet
  have h1 : (((Fintype.piFinset fun _ : Fin r => primeFinset M) ×ˢ
      (Fintype.piFinset fun _ : Fin (r + 1) => A)).image
      fun pa => biwaPoint (d := d) (n := n) pa.1 pa.2).card ≤
      (Fintype.piFinset fun _ : Fin r => primeFinset M).card *
        (Fintype.piFinset fun _ : Fin (r + 1) => A).card := by
    refine le_trans Finset.card_image_le ?_
    exact (Finset.card_product _ _).le
  rw [Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const, Finset.prod_const,
    Finset.card_fin, Finset.card_fin] at h1
  exact le_trans h1 (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hP_card r))

/-- **`Theorem 5.8` (`thm:BIWAforUPT`):**
Over ANY `[Field F]`, for any `TypedUPTSML C T typeOf partAt w` with `T.leafCount = d`,
`C.mulDepth ≤ r`, and `C.evalPoly ≠ 0`, and any grid `A : Finset F` with `A.card ≥ d * max n M + 1`
where `M = erdosBound (d ^ 2 * n * Nat.choose (w ^ 2) 2)`, there exists `pt ∈ biwaHittingSet F n d M r A`
such that `MvPolynomial.eval pt C.evalPoly ≠ 0`. -/
theorem theorem58_biwa_uptSML_hitting_set {F : Type*} [Field F] {d n r : Nat}
    (C : UPTSMLCircuit F d n) (T : ParseShape) (typeOf : Nat → TreePos)
    (partAt : TreePos → Finset (Fin d)) (w : Nat)
    (hT : TypedUPTSML C T typeOf partAt w) (hd : T.leafCount = d) (hr : C.mulDepth ≤ r)
    (hnz : C.evalPoly ≠ 0) (A : Finset F)
    (hA : d * max n (erdosBound (d ^ 2 * n * Nat.choose (w ^ 2) 2)) + 1 ≤ A.card) :
    ∃ pt ∈ biwaHittingSet F n d (erdosBound (d ^ 2 * n * Nat.choose (w ^ 2) 2)) r A,
      MvPolynomial.eval pt C.evalPoly ≠ 0 := by
  set M := erdosBound (d ^ 2 * n * Nat.choose (w ^ 2) 2)
  rcases biwa_prime_induction hT hd r with ⟨p, hp_bound, hbiwa⟩
  have hvp_root : T.ValidPos [] := by simp [ParseShape.ValidPos, ParseShape.subtree?]
  have hdep_root : posMulDepth C typeOf [] ≤ r := le_trans (posMulDepth_root_le hT) hr
  rcases hbiwa [] hvp_root hdep_root with ⟨B, _, _, hB_biwa⟩
  have hout_mem : C.evalPoly ∈ smlPosSpace C typeOf [] := by
    change C.evalGate C.out ∈ smlPosSpace C typeOf []
    exact Submodule.subset_span
      ⟨C.out, mem_reachAtPos.mpr ⟨IsSMLReachable.out, hT.out_pos⟩, rfl⟩
  have hQ_nz : mvSubst (omegaWeight p) C.evalPoly ≠ 0 :=
    lemma53_biwa_preserve_nonzero hB_biwa hout_mem hnz
  have hdeg_C : ∀ m ∈ C.evalPoly.support, (∑ v : Fin d × Fin n, m v) ≤ d := by
    intro m hm
    have hsml : IsSMLMonomial Finset.univ m := by
      have hev := hT.evalGate_setMultilinear C.out C.out_lt m (by simpa [UPTSMLCircuit.evalPoly] using hm)
      rwa [hT.out_pos, hT.part_root] at hev
    have hsum : ∑ v : Fin d × Fin n, m v = ∑ i : Fin d, ∑ j : Fin n, m (i, j) := by
      simpa using Fintype.sum_prod_type (fun v : Fin d × Fin n => m v)
    rw [hsum]
    have h1 : ∀ i : Fin d, ∑ j : Fin n, m (i, j) = 1 := fun i => hsml.1 i (Finset.mem_univ i)
    simp [h1]
  have hp_pos : ∀ idx : Fin r, 1 ≤ p idx := fun idx => (hp_bound idx).1.one_lt.le
  have hp_le : ∀ idx : Fin r, p idx ≤ M := fun idx => (hp_bound idx).2
  have hdeg_Q : ∀ idx : Fin (r + 1), (mvSubst (omegaWeight p) C.evalPoly).degreeOf idx < A.card := by
    intro idx
    have hle := degreeOf_mvSubst_le (omegaWeight p) (D := d) (W := max n M) idx
      (fun v => omegaWeight_le_max hp_pos hp_le v idx) hdeg_C
    omega
  rcases mvPoly_ne_zero_of_ne_zero_on_pi A (mvSubst (omegaWeight p) C.evalPoly) hQ_nz hdeg_Q with
    ⟨a, ha_A, ha_nz⟩
  refine ⟨biwaPoint p a, ?_, ?_⟩
  · unfold biwaHittingSet
    refine Finset.mem_image.mpr ⟨(p, a), Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
    · rw [Fintype.mem_piFinset]
      intro idx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hp_bound idx).2), (hp_bound idx).1⟩
    · rw [Fintype.mem_piFinset]
      exact ha_A
  · unfold biwaPoint
    rw [← mvSubst_eval]
    exact ha_nz

end BIWAHittingSet

/-! ## Section 5: Black-Box Matrix Hitting Set for `UPT` Circuits (`Theorem 1.1`) -/

/-- Any `UPT` circuit computing a nonzero polynomial admits at least one valid parse tree. -/
theorem upt_evalPoly_ne_zero_exists_pt {F : Type*} [Semiring F] {n : Nat}
    (C : UPTCircuit F n) (hnz : C.evalPoly ≠ 0) : ∃ pt, ValidPT C C.out pt := by
  by_contra hno
  exact hnz (C.evalGate_eq_zero_of_no_pt C.out C.out_lt hno)

/-- **`Theorem 1.1` (`thm:hitting-set-unamb`):**
Over ANY `[Field F]`, for any `UPT` circuit `C : UPTCircuit F n` of shape `T` (`d = T.leafCount`)
and preimage-width `w` computing `C.evalPoly ≠ 0`, and any grid `A : Finset F` with
`A.card ≥ d * max n M + 1` where `M = erdosBound (d ^ 2 * n * Nat.choose ((w ^ 3) ^ 2) 2)`,
there exists `pt ∈ biwaHittingSet F n d M (4 * Nat.log 2 d) A` such that the matrix tuple
`fsScalarMat pt` detects non-zeroness of `C.evalPoly`:
`evalNCMat (fsScalarMat pt) C.evalPoly ⟨0, Nat.zero_lt_succ d⟩ ⟨d, Nat.lt_succ_self d⟩ ≠ 0`
(and hence `evalNCMat (fsScalarMat pt) C.evalPoly ≠ 0`). -/
theorem theorem11_upt_hitting_set {F : Type*} [Field F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape) (w : Nat)
    (hUPT : IsUPT C T w) (hnz : C.evalPoly ≠ 0) (A : Finset F)
    (hA : T.leafCount *
        max n (erdosBound (T.leafCount ^ 2 * n * Nat.choose ((w ^ 3) ^ 2) 2)) + 1 ≤ A.card) :
    ∃ pt ∈ biwaHittingSet F n T.leafCount
        (erdosBound (T.leafCount ^ 2 * n * Nat.choose ((w ^ 3) ^ 2) 2))
        (4 * Nat.log 2 T.leafCount) A,
      evalNCMat (fsScalarMat pt) C.evalPoly
        ⟨0, Nat.zero_lt_succ T.leafCount⟩ ⟨T.leafCount, Nat.lt_succ_self T.leafCount⟩ ≠ 0 ∧
      evalNCMat (fsScalarMat pt) C.evalPoly ≠ 0 := by
  have hout := upt_evalPoly_ne_zero_exists_pt C hnz
  rcases lemma27_canonical_wlog C T w hUPT hout with ⟨C_can, typeOf_can, hT_can, hev_can⟩
  have hhom : IsHomogNCPoly T.leafCount C.evalPoly := by
    rw [← hev_can]
    have h := hT_can.evalGate_isHomog C_can.out C_can.out_lt
    change IsHomogNCPoly T.leafCount (C_can.evalGate C_can.out)
    simpa [hT_can.out_pos, ParseShape.degAt, ParseShape.subtree?] using h
  rcases theorem14_to_uptSML C T w hUPT hout with
    ⟨C_sml, S, typeOf, partAt, hSlc, hTsml, hev_sml, hmd_sml, _, _, _⟩
  have hpsi_nz : C_sml.evalPoly ≠ 0 := by
    rw [hev_sml]
    intro hz
    exact hnz (fsPsi_injective_of_isHomog hhom hz)
  rcases theorem58_biwa_uptSML_hitting_set C_sml S typeOf partAt (w ^ 3)
    hTsml hSlc hmd_sml hpsi_nz A hA with ⟨pt, hpt_mem, hpt_nz⟩
  refine ⟨pt, hpt_mem, ?_, ?_⟩
  · rw [evalNCMat_fsScalarMat pt hhom, ← hev_sml]
    exact hpt_nz
  · intro hmat0
    have h0 := congrFun (congrFun hmat0 ⟨0, Nat.zero_lt_succ T.leafCount⟩)
      ⟨T.leafCount, Nat.lt_succ_self T.leafCount⟩
    rw [evalNCMat_fsScalarMat pt hhom, ← hev_sml] at h0
    exact hpt_nz h0

/-- Circuit-size form of `Theorem 1.1`: for any `UPT` circuit `C` of size `s = C.size` and
homogeneous degree `d` (`∀ pt, ValidPT C C.out pt → pt.shape = T` with `T.leafCount = d`),
the matrix hitting set `(biwaHittingSet F n d M_s (4 * Nat.log 2 d) A).image fsScalarMat`
depends only on `(F, n, d, C.size, A)` and has cardinality at most
`M_s ^ (4 * Nat.log 2 d) * A.card ^ (4 * Nat.log 2 d + 1)`. -/
theorem theorem11_upt_hitting_set_of_size {F : Type*} [Field F] {n : Nat}
    (C : UPTCircuit F n) (T : ParseShape)
    (hshape : ∀ pt, ValidPT C C.out pt → pt.shape = T)
    (hnz : C.evalPoly ≠ 0) (A : Finset F)
    (hA : T.leafCount *
        max n (erdosBound (T.leafCount ^ 2 * n * Nat.choose ((C.size ^ 3) ^ 2) 2)) + 1 ≤
        A.card) :
    ∃ pt ∈ biwaHittingSet F n T.leafCount
        (erdosBound (T.leafCount ^ 2 * n * Nat.choose ((C.size ^ 3) ^ 2) 2))
        (4 * Nat.log 2 T.leafCount) A,
      evalNCMat (fsScalarMat pt) C.evalPoly
        ⟨0, Nat.zero_lt_succ T.leafCount⟩ ⟨T.leafCount, Nat.lt_succ_self T.leafCount⟩ ≠ 0 ∧
      evalNCMat (fsScalarMat pt) C.evalPoly ≠ 0 := by
  have hUPT : IsUPT C T C.size := by
    refine ⟨hshape, fun pos => ?_⟩
    classical
    exact le_trans (Finset.card_filter_le _ _) (by simp [UPTCircuit.size])
  exact theorem11_upt_hitting_set C T C.size hUPT hnz A hA

end PNP.SaptharishiT18BIWAHittingSetTheorem

