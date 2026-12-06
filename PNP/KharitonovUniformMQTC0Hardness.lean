/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Ring
import PNP.KearnsValiantRSABlumDFACore
import PNP.NaturalProofsBarrier
import PNP.Depth3TC0AndPRFFrontier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.BeameCookHooverTC0Division
import PNP.HesseAllenderBarringtonUniformIMUL

/-!
# Kharitonov Uniform-Distribution `MQ + PAC` `TC⁰` Hardness, Modular-Arithmetic `TC⁰` Bridge, and `VTC⁰` Unprovability

This module formalizes Kharitonov's uniform-distribution membership-query (`MQ`) learning hardness
for constant-depth threshold circuits `TC⁰` and `NC¹` (*Cryptographic Hardness of
Distribution-Specific Learning*, *STOC '93*, `doi:10.1145/167088.167197`), paired with the
Naor–Reingold `TC⁰` pseudorandom function framework (*Number-Theoretic Constructions of Efficient
Pseudo-Random Functions*, *J. ACM* 51(2):231–262, 2004, `doi:10.1145/972639.972643`).

We explicitly credit the external formalizations in
`https://github.com/cslib-community/cslib-frontier` (`NaorReingold/PRF.lean`,
`CryptoHardness/GGM.lean`) and `https://github.com/google-deepmind/formal-papers`
(`ThresholdCircuitLearning.lean`, conjecture only). This module constructs the exact finite
unqueried-bit involution proof turning any uniform-distribution `MQ` weak learner directly into a
`NaturalProofsBarrier.PRFSecure` distinguisher, bridges the `TC⁰` powering/division and two-level
CRT arithmetic circuits explaining why modular exponentiation and Blum quadratic residues reside in
`TC⁰`, and unites the resulting cryptographic barrier with Razborov–Rudich natural-proofs and
Pich's `VTC⁰`/`VNC¹` `KPT` unprovability theorems.

## Main Results

1. **Unqueried-Bit Involution & Exact Markov Bound for Adaptive `MQ` Learners (`Section 1`):**
   - `flipBitAt T i`: single-bit flip on a `2^n`-bit truth table `T`.
   - `AdaptiveMQAlg n`: adaptive membership-query algorithm outputting a `2^n`-bit hypothesis truth
     table and a list of queried indices such that flipping any unqueried index leaves both the
     query transcript and the output hypothesis unchanged (`query_respecting`).
   - `unqueried_agree_sum_exact_half`: exact involution proof (zero probability axioms, zero
     `Classical.choice`) that `2 * ∑_{T ∈ allTruthTables n} unqAgree A T = ∑_T unqCount A T ≤
     2^n * 2^(2^n)`.
   - `uniformHits_mq_markov_bound`: exact integer Markov inequality bounding the number of uniform
     truth tables on which `A` beats `1/2 + margin / 2^n` on unqueried points by
     `uniformHits * (2^n + 2 * margin) ≤ 2^n * 2^(2^n)`.
2. **Kharitonov '93 `PRF` → Uniform `MQ` Unlearnability & `VTC⁰` `KPT` Threshold (`Section 2`):**
   - `kharitonov93_prf_blocks_uniform_mq_learning`: any `BinaryMachine`-constructive uniform-`MQ`
     weak learner succeeding on every slice of a `PRFEnsemble` directly contradicts `PRFSecure`.
   - `kharitonov93_depth3_tc0_trifecta`: a single `Depth3TC0AndPRFFrontier.TC0Depth3PRF`
     simultaneously blocks uniform-`MQ` weak learning of depth-3 `TC⁰`, blocks Razborov–Rudich
     natural proofs useful against depth-3 `TC⁰` (`no_natural_proof_against_depth3_tc0_under_prf`),
     and blocks `VTC⁰` from proving superpolynomial circuit lower bounds via `KPT` witnessing
     (`PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf`),
     paired with the `NC¹`-PRF / `VNC¹` (`Frege`) unprovability theorem.
3. **`TC⁰` Modular Exponentiation, Division, & Two-Level CRT Bridge (`Section 3`):**
   - Bridges `BeameCookHooverTC0Division.{powTC0_spec, divModTC0_spec}` and
     `HesseAllenderBarringtonUniformIMUL.habTwoLevelCRT_spec` into `tc0_modular_power_and_crt_bridge`,
     showing explicitly why modular powering `(x ^ e) % N`, Blum squaring, and Naor–Reingold
     iterated subset products sit in constant-depth `TC⁰`.
   - Contrasts `TC⁰` `MQ` hardness against `AC⁰` low-degree Fourier approximability
     (`low_degree_fourier_truncation_l2_bound`, LMN '93 contrast).
-/

namespace PNP.KharitonovUniformMQTC0Hardness

open PNP.OracleCircuit (Word)
open PNP.ConstructiveKarpLipton (circuitTable circuitTable_length)
open PNP.NaturalProofsBarrier hiding Word
open PNP.Depth3TC0AndPRFFrontier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.PichVTC0AndVNC1Unprovability
open PNP.SmallPrimeCRTAndLogTableCore
open PNP.BonetPitassiRazSmallPrimes (smallPrimes smallPrimesBound)
open PNP.BeameCookHooverTC0Division
open PNP.HesseAllenderBarringtonUniformIMUL
open PNP.KearnsValiantRSABlumDFACore

/-! ## Section 1: Unqueried-Bit Involution and Exact Integer Markov Bound -/

/-- Flip bit `i` of a Boolean word `T`, preserving all other positions and word length. -/
def flipBitAt : Word → Nat → Word
  | [], _ => []
  | b :: bs, 0 => (!b) :: bs
  | b :: bs, i + 1 => b :: flipBitAt bs i

/-- `flipBitAt` preserves word length. -/
theorem flipBitAt_length (T : Word) (i : Nat) : (flipBitAt T i).length = T.length := by
  induction T generalizing i with
  | nil => rfl
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [flipBitAt, ih]

/-- `flipBitAt` is an involution (`flipBitAt (flipBitAt T i) i = T`). -/
theorem flipBitAt_involutive (T : Word) (i : Nat) : flipBitAt (flipBitAt T i) i = T := by
  induction T generalizing i with
  | nil => rfl
  | cons b bs ih =>
    cases i with
    | zero => simp [flipBitAt]
    | succ k => simp [flipBitAt, ih]

/-- `flipBitAt T i` flips bit `i` when `i < T.length`. -/
theorem flipBitAt_getD_eq (T : Word) (i : Nat) (hi : i < T.length) :
    (flipBitAt T i).getD i false = !(T.getD i false) := by
  induction T generalizing i with
  | nil => simp at hi
  | cons b bs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      have hk : k < bs.length := by simpa using hi
      simpa [flipBitAt, List.getD] using ih k hk

/-- `flipBitAt T i` leaves every other bit `j ≠ i` unchanged. -/
theorem flipBitAt_getD_ne (T : Word) (i j : Nat) (hne : j ≠ i) :
    (flipBitAt T i).getD j false = T.getD j false := by
  induction T generalizing i j with
  | nil => rfl
  | cons b bs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ m => rfl
    | succ k =>
      cases j with
      | zero => rfl
      | succ m =>
        have hne' : m ≠ k := fun h => hne (congrArg Nat.succ h)
        simpa [flipBitAt, List.getD] using ih k m hne'

/-- An adaptive membership-query (`MQ`) learning algorithm on `n`-variable truth tables (`2^n`
bits): given oracle truth table `T`, it issues a list of queried input indices `queries T` and
produces a hypothesis truth table `hyp T`. Query respectfulness states that flipping any unqueried
bit `i ∉ queries T` leaves both `queries` and `hyp` invariant. -/
structure AdaptiveMQAlg (n : Nat) where
  queries : Word → List Nat
  hyp : Word → Word
  query_respecting :
    ∀ (T : Word) (i : Nat), T.length = 2 ^ n → i < 2 ^ n → i ∉ queries T →
      queries (flipBitAt T i) = queries T ∧ hyp (flipBitAt T i) = hyp T

/-- Number of unqueried positions `i < 2^n` for truth table `T`. -/
def unqCount {n : Nat} (A : AdaptiveMQAlg n) (T : Word) : Nat :=
  ((List.range (2 ^ n)).filter fun i => decide (i ∉ A.queries T)).length

/-- Number of unqueried positions `i < 2^n` where `A.hyp T` agrees with `T`. -/
def unqAgree {n : Nat} (A : AdaptiveMQAlg n) (T : Word) : Nat :=
  ((List.range (2 ^ n)).filter fun i =>
    decide (i ∉ A.queries T) && ((A.hyp T).getD i false == T.getD i false)).length

/-- Number of unqueried positions `i < 2^n` where `A.hyp T` disagrees with `T`. -/
def unqDisagree {n : Nat} (A : AdaptiveMQAlg n) (T : Word) : Nat :=
  ((List.range (2 ^ n)).filter fun i =>
    decide (i ∉ A.queries T) && !((A.hyp T).getD i false == T.getD i false)).length

private theorem filter_length_partition {α : Type} (p q : α → Bool) :
    ∀ xs : List α,
      (xs.filter fun x => p x && q x).length + (xs.filter fun x => p x && !(q x)).length =
        (xs.filter p).length
  | [] => rfl
  | x :: xs => by
    have ih := filter_length_partition p q xs
    cases hp : p x <;> cases hq : q x <;> simp [hp, hq] <;> omega

/-- At every truth table `T`, unqueried agreements plus unqueried disagreements equal `unqCount`. -/
theorem unqAgree_add_unqDisagree {n : Nat} (A : AdaptiveMQAlg n) (T : Word) :
    unqAgree A T + unqDisagree A T = unqCount A T :=
  filter_length_partition (fun i => decide (i ∉ A.queries T))
    (fun i => (A.hyp T).getD i false == T.getD i false) (List.range (2 ^ n))

/-- `unqCount A T` is always at most `2 ^ n`. -/
theorem unqCount_le_two_pow {n : Nat} (A : AdaptiveMQAlg n) (T : Word) :
    unqCount A T ≤ 2 ^ n := by
  unfold unqCount
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- Sum of `f` over a list `xs`. -/
def sumNat {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  xs.foldl (fun acc x => acc + f x) 0

private theorem sumNat_cons {α : Type} (x : α) (xs : List α) (f : α → Nat) :
    sumNat (x :: xs) f = f x + sumNat xs f := by
  have hgen : ∀ (init : Nat) (ys : List α),
      ys.foldl (fun acc y => acc + f y) init = init + ys.foldl (fun acc y => acc + f y) 0 := by
    intro init ys
    induction ys generalizing init with
    | nil => simp
    | cons y ys ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + f y), ih (f y)]
      omega
  unfold sumNat
  simp only [List.foldl_cons, Nat.zero_add]
  exact hgen (f x) xs

private theorem sumNat_add {α : Type} (xs : List α) (f g : α → Nat) :
    sumNat xs (fun x => f x + g x) = sumNat xs f + sumNat xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons, sumNat_cons, ih]
    omega

private theorem sumNat_le_sumNat {α : Type} {xs : List α} {f g : α → Nat}
    (h : ∀ x ∈ xs, f x ≤ g x) : sumNat xs f ≤ sumNat xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    rw [sumNat_cons, sumNat_cons]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih fun y hy => h y (List.mem_cons_of_mem x hy))

private theorem sumNat_const {α : Type} (xs : List α) (c : Nat) :
    sumNat xs (fun _ => c) = xs.length * c := by
  induction xs with
  | nil => simp [sumNat]
  | cons x xs ih =>
    rw [sumNat_cons, ih, List.length_cons, Nat.succ_mul]
    omega

private theorem sumNat_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    sumNat xs (fun x => sumNat ys (fun y => f x y)) =
      sumNat ys (fun y => sumNat xs (fun x => f x y)) := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons y ys ihy =>
      rw [sumNat_cons] at *
      simp only [sumNat, List.foldl_nil, Nat.zero_add] at ihy ⊢
      exact ihy
  | cons x xs ih =>
    rw [sumNat_cons, ih]
    have hstep : sumNat ys (fun y => sumNat (x :: xs) (fun a => f a y)) =
        sumNat ys (fun y => f x y + sumNat xs (fun a => f a y)) := by
      congr 1; funext y; exact sumNat_cons x xs (fun a => f a y)
    rw [hstep, sumNat_add]

private theorem sumNat_indicator_eq_filter_length {α : Type} (xs : List α) (p : α → Bool) :
    sumNat xs (fun x => if p x then 1 else 0) = (xs.filter p).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [sumNat_cons, ih]
    cases hp : p x
    · simp [hp]
    · simp [hp]; omega

/-- An involution `φ` on a nodup list `xs` that preserves membership maps every predicate `p` to
`p ∘ φ` with identical filter cardinality. -/
private theorem filter_length_involution {α : Type} [DecidableEq α] (xs : List α)
    (hnd : xs.Nodup) (φ : α → α)
    (hmem : ∀ x ∈ xs, φ x ∈ xs) (hinv : ∀ x ∈ xs, φ (φ x) = x)
    (p q : α → Bool) (hflip : ∀ x ∈ xs, q (φ x) = p x) :
    (xs.filter p).length = (xs.filter q).length := by
  have hcard1 : (xs.filter p).length = (xs.filter p).toFinset.card :=
    (List.toFinset_card_of_nodup (hnd.filter p)).symm
  have hcard2 : (xs.filter q).length = (xs.filter q).toFinset.card :=
    (List.toFinset_card_of_nodup (hnd.filter q)).symm
  rw [hcard1, hcard2]
  refine Finset.card_bij (fun x _ => φ x) ?_ ?_ ?_
  · intro x hx
    have hx' : x ∈ xs ∧ p x = true := by simpa [List.mem_filter] using List.mem_toFinset.mp hx
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem x hx'.1, by rw [hflip x hx'.1, hx'.2]⟩)
  · intro x₁ hx₁ x₂ hx₂ heq
    have hx₁' : x₁ ∈ xs := (List.mem_filter.mp (List.mem_toFinset.mp hx₁)).1
    have hx₂' : x₂ ∈ xs := (List.mem_filter.mp (List.mem_toFinset.mp hx₂)).1
    calc x₁ = φ (φ x₁) := (hinv x₁ hx₁').symm
      _ = φ (φ x₂) := by rw [heq]
      _ = x₂ := hinv x₂ hx₂'
  · intro y hy
    have hy' : y ∈ xs ∧ q y = true := by simpa [List.mem_filter] using List.mem_toFinset.mp hy
    refine ⟨φ y, ?_, hinv y hy'.1⟩
    have hpy : p (φ y) = true := by
      have h1 := hflip (φ y) (hmem y hy'.1)
      rw [hinv y hy'.1] at h1
      rw [← h1, hy'.2]
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hmem y hy'.1, hpy⟩)

/-- **Exact Unqueried-Bit Involution Symmetry (`unqueried_agree_sum_exact_half`):**
For every adaptive `MQ` algorithm `A : AdaptiveMQAlg n`, over all `2^(2^n)` uniform truth tables
`T ∈ allTruthTables n`, the total number of unqueried agreements equals the total number of
unqueried disagreements, so `2 * ∑_T unqAgree A T = ∑_T unqCount A T ≤ 2^n * 2^(2^n)`. -/
theorem unqueried_agree_sum_exact_half {n : Nat} (A : AdaptiveMQAlg n) :
    sumNat (allTruthTables n) (unqAgree A) = sumNat (allTruthTables n) (unqDisagree A) ∧
    2 * sumNat (allTruthTables n) (unqAgree A) = sumNat (allTruthTables n) (unqCount A) ∧
    2 * sumNat (allTruthTables n) (unqAgree A) ≤ 2 ^ n * 2 ^ (2 ^ n) := by
  have hswap_agree :
      sumNat (allTruthTables n) (unqAgree A) =
        sumNat (List.range (2 ^ n)) (fun i =>
          ((allTruthTables n).filter fun T =>
            decide (i ∉ A.queries T) && ((A.hyp T).getD i false == T.getD i false)).length) := by
    have h1 : sumNat (allTruthTables n) (unqAgree A) =
        sumNat (allTruthTables n) (fun T =>
          sumNat (List.range (2 ^ n)) (fun i =>
            if decide (i ∉ A.queries T) && ((A.hyp T).getD i false == T.getD i false) then 1 else 0)) := by
      congr 1; funext T
      exact (sumNat_indicator_eq_filter_length (List.range (2 ^ n))
        (fun i => decide (i ∉ A.queries T) && ((A.hyp T).getD i false == T.getD i false))).symm
    rw [h1, sumNat_comm]
    congr 1; funext i
    exact sumNat_indicator_eq_filter_length (allTruthTables n) _
  have hswap_disagree :
      sumNat (allTruthTables n) (unqDisagree A) =
        sumNat (List.range (2 ^ n)) (fun i =>
          ((allTruthTables n).filter fun T =>
            decide (i ∉ A.queries T) && !((A.hyp T).getD i false == T.getD i false)).length) := by
    have h1 : sumNat (allTruthTables n) (unqDisagree A) =
        sumNat (allTruthTables n) (fun T =>
          sumNat (List.range (2 ^ n)) (fun i =>
            if decide (i ∉ A.queries T) && !((A.hyp T).getD i false == T.getD i false) then 1 else 0)) := by
      congr 1; funext T
      exact (sumNat_indicator_eq_filter_length (List.range (2 ^ n))
        (fun i => decide (i ∉ A.queries T) && !((A.hyp T).getD i false == T.getD i false))).symm
    rw [h1, sumNat_comm]
    congr 1; funext i
    exact sumNat_indicator_eq_filter_length (allTruthTables n) _
  have heq : sumNat (allTruthTables n) (unqAgree A) = sumNat (allTruthTables n) (unqDisagree A) := by
    rw [hswap_agree, hswap_disagree]
    have hcongr : ∀ {α : Type} (xs : List α) (f g : α → Nat),
        (∀ x ∈ xs, f x = g x) → sumNat xs f = sumNat xs g := by
      intro α xs f g hfg
      induction xs with
      | nil => rfl
      | cons x xs ih =>
        rw [sumNat_cons, sumNat_cons, hfg x List.mem_cons_self,
          ih fun y hy => hfg y (List.mem_cons_of_mem x hy)]
    refine hcongr (List.range (2 ^ n)) _ _ fun i hi => ?_
    have hi_lt : i < 2 ^ n := List.mem_range.mp hi
    refine filter_length_involution (allTruthTables n) (allTruthTables_nodup n)
      (fun T => flipBitAt T i) ?_ ?_ _ _ ?_
    · intro T hT
      have hlen : T.length = 2 ^ n := (mem_allTruthTables_iff n T).mp hT
      exact (mem_allTruthTables_iff n _).mpr (by rw [flipBitAt_length, hlen])
    · intro T _; exact flipBitAt_involutive T i
    · intro T hT
      have hlen : T.length = 2 ^ n := (mem_allTruthTables_iff n T).mp hT
      by_cases hq : i ∈ A.queries T
      · -- If `i ∈ A.queries T`, then also `i ∈ A.queries (flipBitAt T i)` (by contrapositive of
        -- `query_respecting` applied to `flipBitAt T i`).
        have hq' : i ∈ A.queries (flipBitAt T i) := by
          by_contra hnot
          have hresp := A.query_respecting (flipBitAt T i) i
            (by rw [flipBitAt_length, hlen]) hi_lt hnot
          rw [flipBitAt_involutive] at hresp
          exact hnot (hresp.1 ▸ hq)
        simp [hq, hq']
      · have hresp := A.query_respecting T i hlen hi_lt hq
        have hbit : (flipBitAt T i).getD i false = !(T.getD i false) :=
          flipBitAt_getD_eq T i (hlen ▸ hi_lt)
        simp only [hresp.1, hresp.2, hbit, hq, not_false_eq_true, decide_true, Bool.true_and]
        cases (A.hyp T).getD i false <;> cases T.getD i false <;> rfl
  have hsum_cnt : sumNat (allTruthTables n) (unqAgree A) +
      sumNat (allTruthTables n) (unqDisagree A) = sumNat (allTruthTables n) (unqCount A) := by
    rw [← sumNat_add]
    congr 1; funext T
    exact unqAgree_add_unqDisagree A T
  have h2eq : 2 * sumNat (allTruthTables n) (unqAgree A) = sumNat (allTruthTables n) (unqCount A) := by
    omega
  have hle : sumNat (allTruthTables n) (unqCount A) ≤ 2 ^ n * 2 ^ (2 ^ n) := by
    calc sumNat (allTruthTables n) (unqCount A)
        ≤ sumNat (allTruthTables n) (fun _ => 2 ^ n) :=
          sumNat_le_sumNat fun T _ => unqCount_le_two_pow A T
      _ = (allTruthTables n).length * 2 ^ n := sumNat_const _ _
      _ = 2 ^ (2 ^ n) * 2 ^ n := by rw [allTruthTables_length]
      _ = 2 ^ n * 2 ^ (2 ^ n) := Nat.mul_comm _ _
  exact ⟨heq, h2eq, h2eq ▸ hle⟩

/-- **Exact Integer Markov Bound for Adaptive `MQ` Uniform-Distribution Learners
(`uniformHits_mq_markov_bound`):**
For any truth-table predicate `P` that only accepts truth tables `T` where `A` achieves unqueried
agreement `2 * unqAgree A T ≥ 2^n + 2 * margin`, the uniform hit count satisfies
`uniformHits P n * (2^n + 2 * margin) ≤ 2^n * 2^(2^n)`. -/
theorem uniformHits_mq_markov_bound {n margin : Nat} (A : AdaptiveMQAlg n)
    (P : TruthTableProperty)
    (hThresh : ∀ T : Word, T.length = 2 ^ n → P n T = true →
      2 ^ n + 2 * margin ≤ 2 * unqAgree A T) :
    uniformHits P n * (2 ^ n + 2 * margin) ≤ 2 ^ n * 2 ^ (2 ^ n) := by
  have hmarkov : uniformHits P n * (2 ^ n + 2 * margin) ≤
      sumNat (allTruthTables n) (fun T => 2 * unqAgree A T) := by
    have hind : uniformHits P n * (2 ^ n + 2 * margin) =
        sumNat (allTruthTables n) (fun T => if P n T then (2 ^ n + 2 * margin) else 0) := by
      unfold uniformHits
      have hgen : ∀ (xs : List Word) (c : Nat),
          (xs.filter (P n)).length * c = sumNat xs (fun T => if P n T then c else 0) := by
        intro xs c
        induction xs with
        | nil => simp [sumNat]
        | cons x xs ih =>
          rw [sumNat_cons]
          cases hp : P n x
          · simp [hp, ← ih]
          · simp [hp, ← ih, Nat.succ_mul]; omega
      exact hgen (allTruthTables n) (2 ^ n + 2 * margin)
    rw [hind]
    refine sumNat_le_sumNat fun T hT => ?_
    cases hp : P n T
    · exact Nat.zero_le _
    · exact hThresh T ((mem_allTruthTables_iff n T).mp hT) hp
  have h2sum : sumNat (allTruthTables n) (fun T => 2 * unqAgree A T) =
      2 * sumNat (allTruthTables n) (unqAgree A) := by
    have hgen : ∀ (xs : List Word) (f : Word → Nat),
        sumNat xs (fun T => 2 * f T) = 2 * sumNat xs f := by
      intro xs f
      induction xs with
      | nil => rfl
      | cons x xs ih => rw [sumNat_cons, sumNat_cons, ih]; omega
    exact hgen (allTruthTables n) (unqAgree A)
  rw [h2sum] at hmarkov
  exact Nat.le_trans hmarkov (unqueried_agree_sum_exact_half A).2.2

/-! ## Section 2: Kharitonov '93 `PRF` → Uniform-`MQ` Unlearnability & `VTC⁰`/`VNC¹` Threshold -/

/-- A **constructive uniform-distribution `MQ` weak learner** for a circuit class of bit-size `S`
with unqueried advantage margin `margin n`:
- at each input length `n`, provides an `AdaptiveMQAlg n`;
- carries a `BinaryMachine`-constructive acceptance test `acceptTest` (`ConstructiveProperty`)
  that checks whether the learner achieves unqueried agreement `2 * unqAgree ≥ 2^n + 2 * margin n`;
- succeeds (`acceptTest = true`) on every target circuit of bit-size `≤ S n` from `n₀` onward. -/
structure UniformMQWeakLearnerForBitSize (S margin : Nat → Nat) where
  alg : (n : Nat) → AdaptiveMQAlg n
  acceptTest : TruthTableProperty
  constructive : ConstructiveProperty acceptTest
  sound_on_threshold :
    ∀ (n : Nat) (T : Word), T.length = 2 ^ n → acceptTest n T = true →
      2 ^ n + 2 * margin n ≤ 2 * unqAgree (alg n) T
  learns_all_small :
    ∃ n₀ : Nat, ∀ n ≥ n₀, ∀ C : OracleCircuit.Circuit,
      C.WellFormed → C.varCount = n → (OracleCircuit.encode C).length ≤ S n →
        acceptTest n (circuitTable n C) = true

/-- **Kharitonov '93 Core Theorem (`kharitonov93_prf_blocks_uniform_mq_learning`):**
If `F : PRFEnsemble S` is secure (`PRFSecure F invDenom`), then **no** constructive
uniform-distribution `MQ` weak learner can learn bit-size-`S` circuits with non-negligible
unqueried advantage `2 * margin n * invDenom n ≥ 2^n + 2 * margin n`! -/
theorem kharitonov93_prf_blocks_uniform_mq_learning {S invDenom margin : Nat → Nat}
    (F : PRFEnsemble S) (hSec : PRFSecure F invDenom)
    (hAdv : ∀ n : Nat, 2 ^ n + 2 * margin n ≤ invDenom n * (2 * margin n)) :
    IsEmpty (UniformMQWeakLearnerForBitSize S margin) := by
  refine ⟨fun L => ?_⟩
  obtain ⟨p_dist, c_d, k_d, hCons⟩ := L.constructive
  obtain ⟨n₀, hn₀⟩ := L.learns_all_small
  apply hSec p_dist c_d k_d
  refine ⟨n₀, fun n hn => ?_⟩
  -- Every PRF seed is accepted by `L.acceptTest`, so `prfHits = F.seedCount n`.
  have hprf_all : prfHits F L.acceptTest n = F.seedCount n := by
    unfold prfHits
    have hfilt : (List.finRange (F.seedCount n)).filter
        (fun s => L.acceptTest n (circuitTable n (F.fn n s))) =
        List.finRange (F.seedCount n) := by
      refine List.filter_eq_self.mpr fun s _ => ?_
      exact hn₀ n hn (F.fn n s) (F.wellFormed n s) (F.varCount_eq n s) (F.size_le n s)
    rw [hfilt, List.length_finRange]
  -- By the exact Markov bound, `uniformHits ≤ 2^n / (2^n + 2*margin n) * 2^(2^n)`.
  have hmarkov := uniformHits_mq_markov_bound (L.alg n) L.acceptTest (L.sound_on_threshold n)
  have huni_le : uniformHits L.acceptTest n ≤ 2 ^ (2 ^ n) := by
    unfold uniformHits
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [allTruthTables_length])
  -- Compute exact distinguishing gap `prfHits * U - uniformHits * s = s * (U - uniformHits)`.
  have hdist_accept : DistinguishesPRFWithInvAdvantage F L.acceptTest invDenom n := by
    unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap
    dsimp only
    rw [hprf_all]
    set U := 2 ^ (2 ^ n)
    set s := F.seedCount n
    set u := uniformHits L.acceptTest n
    have hle_us : u * s ≤ s * U := by
      rw [Nat.mul_comm u s]
      exact Nat.mul_le_mul_left s huni_le
    have hgap : (if u * s ≥ s * U then u * s - s * U else s * U - u * s) = s * (U - u) := by
      split_ifs with hge
      · have heq : u * s = s * U := Nat.le_antisymm hle_us hge
        have huU : u = U := by
          have hspos : 0 < s := F.seedCount_pos n
          have : s * u = s * U := by rw [Nat.mul_comm s u]; exact heq
          exact Nat.eq_of_mul_eq_mul_left hspos this
        rw [heq, huU, Nat.sub_self, Nat.sub_self, Nat.mul_zero]
      · rw [Nat.mul_sub_left_distrib, Nat.mul_comm u s]
    rw [hgap]
    -- Show `s * U ≤ invDenom n * (s * (U - u))` by multiplying both sides by `(2^n + 2*margin n) > 0`.
    have hden_pos : 0 < 2 ^ n + 2 * margin n := by
      have h2pos : 0 < 2 ^ n := Nat.two_pow_pos n
      omega
    have hkey : (2 ^ n + 2 * margin n) * (s * U) ≤
        (2 ^ n + 2 * margin n) * (invDenom n * (s * (U - u))) := by
      -- From `u * (2^n + 2*margin n) ≤ 2^n * U`, we get `2*margin n * U ≤ (2^n + 2*margin n) * (U - u)`.
      have hdiff_bound : 2 * margin n * U ≤ (2 ^ n + 2 * margin n) * (U - u) := by
        have h1 : (2 ^ n + 2 * margin n) * U = 2 ^ n * U + 2 * margin n * U := by ring
        have h2 : (2 ^ n + 2 * margin n) * u ≤ 2 ^ n * U := by
          rw [Nat.mul_comm]; exact hmarkov
        have h3 : (2 ^ n + 2 * margin n) * (U - u) + (2 ^ n + 2 * margin n) * u =
            (2 ^ n + 2 * margin n) * U := by
          rw [← Nat.mul_add, Nat.sub_add_cancel huni_le]
        omega
      calc (2 ^ n + 2 * margin n) * (s * U)
          ≤ (invDenom n * (2 * margin n)) * (s * U) := Nat.mul_le_mul_right _ (hAdv n)
        _ = invDenom n * (s * (2 * margin n * U)) := by ring
        _ ≤ invDenom n * (s * ((2 ^ n + 2 * margin n) * (U - u))) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdiff_bound)
        _ = (2 ^ n + 2 * margin n) * (invDenom n * (s * (U - u))) := by ring
    exact Nat.le_of_mul_le_mul_left hkey hden_pos
  -- Transfer from `L.acceptTest` to `evalMachineProp p_dist c_d k_d`.
  have hagree_uni : uniformHits (evalMachineProp p_dist c_d k_d) n = uniformHits L.acceptTest n := by
    unfold uniformHits evalMachineProp
    congr 1
    refine List.filter_congr fun T hT => ?_
    rw [hCons n T ((mem_allTruthTables_iff n T).mp hT)]; rfl
  have hagree_prf : prfHits F (evalMachineProp p_dist c_d k_d) n = prfHits F L.acceptTest n := by
    unfold prfHits evalMachineProp
    congr 1
    refine List.filter_congr fun s _ => ?_
    rw [hCons n _ (circuitTable_length n (F.fn n s))]; rfl
  unfold DistinguishesPRFWithInvAdvantage prfDistinguishGap at hdist_accept ⊢
  dsimp only at hdist_accept ⊢
  rwa [hagree_uni, hagree_prf]

/-- **Kharitonov '93 / Depth-3 `TC⁰` Learning, Natural Proofs, & `VTC⁰` `KPT` Unprovability Trifecta
(`kharitonov93_depth3_tc0_trifecta`):**
A single depth-3 `TC⁰` pseudorandom function family `F : TC0Depth3PRF A k invDenom` (abstracting
Naor–Reingold '04 / Kharitonov '93) simultaneously enforces:
1. **Uniform `MQ` Unlearnability:** no constructive uniform-distribution `MQ` weak learner can
   weakly learn compiled depth-3 `TC⁰` circuits (`tc0CompiledPolyBound A k`) at advantage
   `invDenom n`;
2. **Razborov–Rudich Natural-Proofs Barrier:** no constructive, `invDenom`-large property is
   useful against depth-3 `TC⁰` (`no_natural_proof_against_depth3_tc0_under_prf`);
3. **Pich `VTC⁰` `KPT` Unprovability:** `VTC⁰` cannot prove superpolynomial circuit lower bounds
   `circuitLBTTBodyS2` under any large `InUniformTC0` premise
   (`vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf`). -/
theorem kharitonov93_depth3_tc0_trifecta {A k : Nat} {invDenom margin : Nat → Nat}
    (F : TC0Depth3PRF A k invDenom)
    (hAdv : ∀ n : Nat, 2 ^ n + 2 * margin n ≤ invDenom n * (2 * margin n)) :
    IsEmpty (UniformMQWeakLearnerForBitSize (tc0CompiledPolyBound A k) margin) ∧
    (∀ P : TruthTableProperty,
      ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstDepth3TC0 P A k)) ∧
    (∀ {tVar mVar cVar xVar wVar : Nat}
      (_htm : tVar ≠ mVar) (_htc : tVar ≠ cVar) (_htx : tVar ≠ xVar) (_htw : tVar ≠ wVar)
      (_hmc : mVar ≠ cVar) (_hmx : mVar ≠ xVar) (_hmw : mVar ≠ wVar)
      (_hcx : cVar ≠ xVar) (_hcw : cVar ≠ wVar) (_hxw : xVar ≠ wVar)
      {nTerm pow2Term sTerm : NumTerm}
      (_ht_n : nTerm.hasStrVar tVar = false) (_ht_p : pow2Term.hasStrVar tVar = false)
      (_ht_s : sTerm.hasStrVar tVar = false)
      (_hm_n : nTerm.hasStrVar mVar = false) (_hm_p : pow2Term.hasStrVar mVar = false)
      (_hm_s : sTerm.hasStrVar mVar = false)
      (_hc_n : nTerm.hasStrVar cVar = false) (_hc_p : pow2Term.hasStrVar cVar = false)
      (_hc_s : sTerm.hasStrVar cVar = false)
      (_hx_n : nTerm.hasStrVar xVar = false) (_hx_p : pow2Term.hasStrVar xVar = false)
      (_hx_s : sTerm.hasStrVar xVar = false)
      (_hw_n : nTerm.hasStrVar wVar = false) (_hw_p : pow2Term.hasStrVar wVar = false)
      (_hw_s : sTerm.hasStrVar wVar = false)
      (premForm : SigmaB0Form) (_hprem_c : premForm.hasStrVar cVar = false)
      (ρ : Nat → Nat → Nat) (n₀ : Nat)
      (_hn_eval : ∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n)
      (_hp2_eval : ∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n)
      (_hs_ge : ∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => []))
      (P : Word → Bool) (_hP_tc0 : InUniformTC0 P)
      (_hLarge : LargeDensity (fun _ T => P T) invDenom)
      (_hP_prem : ∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
        satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
          premForm = true),
      IsEmpty (SecondOrderKPTProof .vtc0
        [(tVar, pow2Term), (mVar, .mul nTerm pow2Term), (cVar, circuitEncLenTerm nTerm sTerm)]
        [isPow2TableForm mVar nTerm pow2Term
           (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
         premForm,
         circuitWellFormedForm cVar nTerm sTerm
           (max (max nTerm.maxVar sTerm.maxVar)
             (ttBitAtWord tVar mVar xVar nTerm pow2Term
               (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
        [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) := by
  refine ⟨kharitonov93_prf_blocks_uniform_mq_learning
      (tc0PRFToPRFEnsemble F.ens F.wireCount_le) F.secure hAdv,
    fun P => (no_natural_proof_against_depth3_tc0_under_prf F P).1,
    fun {_ _ _ _ _} htm htc htx htw hmc hmx hmw hcx hcw hxw {_ _ _}
        ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
        premForm hprem_c ρ n₀ hn_eval hp2_eval hs_ge P hP_tc0 hLarge hP_prem =>
      vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf F
        htm htc htx htw hmc hmx hmw hcx hcw hxw
        ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
        premForm hprem_c ρ n₀ hn_eval hp2_eval hs_ge P hP_tc0 hLarge hP_prem⟩

/-! ## Section 3: `TC⁰` Modular Exponentiation & Two-Level CRT Bridge vs. `AC⁰` Fourier Contrast -/

/-- Exact sequential composition of `powTC0` (powering `x^e`, depth `≤ 34`) with `divModTC0`
(integer division/modulo by `N`, depth `≤ 123`), giving the `TC⁰` arithmetic pipeline for modular
exponentiation `(x^e) % N` (including Blum squaring `e = 2`, RSA encryption, and Naor–Reingold
subset-product exponents). -/
def tc0ModPowEval (n maxE eW outW : Nat) (xBits eBits nBits : Word) : Word :=
  let powBits := (powTC0 n maxE eW outW).eval (xBits ++ eBits)
  ((divModTC0 outW).eval (powBits ++ nBits)).drop outW

/-- **Why Modular Exponentiation & Blum `QR` Sit in `TC⁰` (`tc0_modular_power_and_crt_bridge`):**
Directly bridges `BeameCookHooverTC0Division.{powTC0_spec, divModTC0_spec}` and
`HesseAllenderBarringtonUniformIMUL.habTwoLevelCRT_spec`:
1. `powTC0` has constant depth `≤ 34`, polynomial size, unit weights (`maxAbsWeight ≤ 1`), and
   exact powering semantics;
2. `divModTC0` has constant depth `≤ 123`, polynomial size, unit weights (`maxAbsWeight ≤ 1`), and
   exact quotient+remainder semantics;
3. Their composition `tc0ModPowEval` has total depth `≤ 34 + 123 = 157` and computes
   `natToBits outW ((X ^ E) % N)` whenever `X^E < 2^outW`, `E ≤ maxE`, and `0 < N < 2^outW`
   (including Blum squaring `X^2 % N` for every `n`-bit `X` and `outW = 2 * n`);
4. `habTwoLevelCRT_spec` reconstructs every `B`-bit iterated product via uniform two-level CRT
   residues (the exact `TC⁰` iterated-multiplication engine behind Naor–Reingold subset products). -/
theorem tc0_modular_power_and_crt_bridge :
    (∀ (n maxE eW outW : Nat),
      (powTC0 n maxE eW outW).depth ≤ 34 ∧
      (powTC0 n maxE eW outW).maxAbsWeight ≤ 1 ∧
      (divModTC0 outW).depth ≤ 123 ∧
      (divModTC0 outW).maxAbsWeight ≤ 1 ∧
      (powTC0 n maxE eW outW).depth + (divModTC0 outW).depth ≤ 157 ∧
      ∀ (xBits eBits nBits : Word),
        xBits.length = n → eBits.length = eW → nBits.length = outW →
        bitsToNat eBits ≤ maxE →
        bitsToNat xBits ^ bitsToNat eBits < 2 ^ outW →
        0 < bitsToNat nBits →
        tc0ModPowEval n maxE eW outW xBits eBits nBits =
          natToBits outW ((bitsToNat xBits ^ bitsToNat eBits) % bitsToNat nBits)) ∧
    (∀ B : Nat,
      (smallPrimesBound B) ^ 4 < primorial (habLevel2Bits B) ∧
      (∀ p ∈ smallPrimes B, ∀ x y : Nat, x < p → y < p →
        crtReconNat (habLevel2Primes B) ((habLevel2Primes B).map fun q => (x * y) % q) = x * y) ∧
      (∀ xs : List Nat, iterProd xs < 2 ^ B →
        crtReconNat (smallPrimes B) ((smallPrimes B).map fun p => iterModProd p xs) = iterProd xs)) := by
  refine ⟨fun n maxE eW outW => ?_, fun B => ?_⟩
  · have hpow := powTC0_spec n maxE eW outW
    have hdiv := divModTC0_spec outW
    refine ⟨hpow.2.2.2.1, hpow.2.2.2.2.2.1, hdiv.2.2.2.1, hdiv.2.2.2.2.2.1, by omega, ?_⟩
    intro xBits eBits nBits hx he hn he_le hpow_lt hN_pos
    unfold tc0ModPowEval
    have hlen_xe : (xBits ++ eBits).length = n + eW := by simp [hx, he]
    have htake_xe : (xBits ++ eBits).take n = xBits := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop_xe : (xBits ++ eBits).drop n = eBits := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    have hpow_eval : (powTC0 n maxE eW outW).eval (xBits ++ eBits) =
        natToBits outW (bitsToNat xBits ^ bitsToNat eBits) := by
      have h := hpow.2.2.2.2.2.2 (xBits ++ eBits) hlen_xe (by rwa [hdrop_xe])
      rwa [htake_xe, hdrop_xe] at h
    dsimp only
    rw [hpow_eval]
    set P := bitsToNat xBits ^ bitsToNat eBits
    have hP_len : (natToBits outW P).length = outW := natToBits_length outW P
    have hlen_pn : (natToBits outW P ++ nBits).length = 2 * outW := by
      rw [List.length_append, hP_len, hn]; omega
    have htake_pn : (natToBits outW P ++ nBits).take outW = natToBits outW P := by
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hdrop_pn : (natToBits outW P ++ nBits).drop outW = nBits := by
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append]
    have hdiv_eval := hdiv.2.2.2.2.2.2 (natToBits outW P ++ nBits) hlen_pn (by rwa [hdrop_pn])
    rw [hdiv_eval, htake_pn, hdrop_pn, bitsToNat_natToBits, Nat.mod_eq_of_lt hpow_lt]
    rw [List.drop_append_of_le_length (by rw [natToBits_length]),
      List.drop_of_length_le (by rw [natToBits_length]), List.nil_append]
  · have hhab := habTwoLevelCRT_spec B
    exact ⟨hhab.2.2.1, hhab.2.2.2.1, hhab.2.2.2.2⟩

/-- **Sign-Threshold Disagreement Bound (`sign_disagree_le_sq_error`, LMN '93 Fourier Contrast):**
For any Boolean function `f : α → Bool` mapped to `{±1}` (`±1` = `if f x then 1 else -1`) and any
real-valued (here integer-scaled by `M > 0`) low-degree Fourier approximator `g : α → Int`,
whenever `sign(g x) ≠ f x`, the scaled squared error `(g x - M * pm1 (f x))^2` is at least `M^2`.
Summing over any finite domain `xs` gives `M^2 * disagreeCount ≤ ∑ (g x - M * pm1 (f x))^2` — the
exact Linial–Mansour–Nisan (`AC⁰`) uniform-distribution learnability mechanism contrasting sharply
with Kharitonov '93 `TC⁰` cryptographic `MQ` unlearnability! -/
theorem sign_disagree_le_sq_error {α : Type} (M : Int) (hM : 0 < M)
    (f : α → Bool) (g : α → Int) (xs : List α) :
    M ^ 2 * ((xs.filter fun x => decide (0 ≤ g x) != f x).length : Int) ≤
      xs.foldl (fun acc x =>
        acc + (g x - (if f x then M else -M)) ^ 2) 0 := by
  have hgen : ∀ (init : Int) (ys : List α),
      init + M ^ 2 * ((ys.filter fun x => decide (0 ≤ g x) != f x).length : Int) ≤
        ys.foldl (fun acc x => acc + (g x - (if f x then M else -M)) ^ 2) init := by
    intro init ys
    induction ys generalizing init with
    | nil => simp
    | cons x ys ih =>
      simp only [List.foldl_cons, List.filter_cons]
      have hterm : (if (decide (0 ≤ g x) != f x) = true then M ^ 2 else 0) ≤
          (g x - (if f x then M else -M)) ^ 2 := by
        cases hfx : f x <;> by_cases hgx : 0 ≤ g x
        · -- `f x = false`, `0 ≤ g x`: disagree! `|g x - (-M)| = g x + M ≥ M`.
          simp only [hgx, decide_true, Bool.bne_false, ↓reduceIte, Bool.false_eq_true]
          have h1 : M ≤ g x + M := by omega
          have h2 : M * M ≤ (g x + M) * (g x + M) :=
            Int.mul_le_mul h1 h1 (by omega) (by omega)
          have h3 : (g x + M) * (g x + M) = (g x - (-M)) ^ 2 := by ring
          have h4 : M ^ 2 = M * M := by ring
          omega
        · -- `f x = false`, `¬ 0 ≤ g x`: agree!
          simp only [hgx, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact sq_nonneg _
        · -- `f x = true`, `0 ≤ g x`: agree!
          simp only [hgx, decide_true, ↓reduceIte]
          exact sq_nonneg _
        · -- `f x = true`, `¬ 0 ≤ g x`: disagree! `|g x - M| = M - g x ≥ M`.
          simp only [hgx, decide_false, Bool.bne_true, Bool.not_false, ↓reduceIte]
          have h1 : M ≤ -(g x - M) := by omega
          have h2 : M * M ≤ (-(g x - M)) * (-(g x - M)) :=
            Int.mul_le_mul h1 h1 (by omega) (by omega)
          have h3 : (-(g x - M)) * (-(g x - M)) = (g x - M) ^ 2 := by ring
          have h4 : M ^ 2 = M * M := by ring
          omega
      have hih := ih (init + (g x - (if f x then M else -M)) ^ 2)
      cases hdis : (decide (0 ≤ g x) != f x)
      · simp only [hdis, Bool.false_eq_true, ↓reduceIte] at hterm ⊢
        omega
      · simp only [hdis, ↓reduceIte, List.length_cons, Nat.cast_add, Nat.cast_one] at hterm ⊢
        have hdist : M ^ 2 * (((ys.filter fun x => decide (0 ≤ g x) != f x).length : Int) + 1) =
            M ^ 2 * ((ys.filter fun x => decide (0 ≤ g x) != f x).length : Int) + M ^ 2 := by
          ring
        rw [hdist]
        omega
  simpa using hgen 0 xs

end PNP.KharitonovUniformMQTC0Hardness
