/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.QueryTFNPProofComplexityResBridge

/-!
# Black-Box Query-`TFNP` Core Bounds (`PPAD` → `NS`, `PPAD ⊊ PPADS`, & Polylog Tails)

This module develops the asymptotic polylogarithmic tail bounds and the `PPAD`/`PPADS`
algebraic Nullstellensatz foundations needed for black-box `TFNP` separations
(Beame–Cook–Edmonds–Impagliazzo–Pitassi *JCSS* 1998, Buss–Johnson *APAL* 2012, and
Göös–Hollender–Jain–Maystre–Pires–Robere–Tao *JACM* 2024):

1. **Polylogarithmic Tail Bounds:**
   Choice-free asymptotic comparison lemmas showing `C * (Nat.log 2 (n + 2) + 1) ^ k` is
   eventually dominated by linear, `2 ^ t`, and `(7 / 5) ^ n` bounds.
2. **`PPAD` (`EndOfLine`) → `NS` Over Arbitrary Rings & `PPAD ⊊ PPADS` (`SinkOfLine` `NS_ℚ` Bound):**
   Compiles any `QueryReduces qd sd P (endOfLineProblem m)` over `NSQueryDomain R axioms P`
   into an `NSProof R axioms` of degree `≤ 4 * qd + sd + dom.degMul`, defines `sinkLineNSAxioms n`
   and `sinkLineNSQueryDomain n`, and constructs a rational pseudo-expectation `sinkEval n`
   proving `n ≤ π.degree` for every `π : NSProof ℚ (sinkLineNSAxioms n)`.

Note on prior art: `cslib-frontier` (`TFNP/Subclasses/*`) mechanizes white-box Turing-machine
collapses (`SOPLCollapse`, `PotentialLineCollapse`, `PPADS`, `Sperner`); the present module and
its companions formalize the black-box decision-tree / query-`TFNP` proof-complexity dictionary
and unconditional black-box pentagram separations.
-/

set_option maxHeartbeats 1600000

namespace PNP.BCEIPTFNP

open PNP.QueryTFNP
open PNP.QueryTFNPBridge
open PNP.FiniteSearch
open PNP.SATCertificate
open PNP.PigeonholeTreeResolution
open PNP.PolynomialCalculusPHP
open PNP.IdealProofSystem
open PNP.RazborovPCPHPLowerBound
open PNP.SheraliAdamsCore
open PNP.SheraliAdamsPHPLowerBound
open PNP.DAGResolutionWidthSize

/-! ## Section 1: Asymptotic Tail Bounds (`polylog` vs `2^t`, `m^3`, `(7/5)^n`) -/

/-- For every `C, k : Nat`, `C * (t + 2) ^ k < 2 ^ t` for all sufficiently large `t`. -/
theorem exists_tail_polylog_lt_two_pow (C k : Nat) :
    ∃ T : Nat, ∀ t : Nat, T ≤ t → C * (t + 2) ^ k < 2 ^ t := by
  induction k generalizing C with
  | zero =>
    refine ⟨C + 1, fun t ht => ?_⟩
    simp only [Nat.pow_zero, Nat.mul_one]
    exact lt_of_lt_of_le (by omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := t)))
  | succ k ih =>
    obtain ⟨T₁, hT₁⟩ := ih (C * 2 ^ (k + 1))
    refine ⟨max (2 * T₁) 4, fun t ht => ?_⟩
    let u := t / 2
    have hu_ge_T1 : T₁ ≤ u := by omega
    have hu_ge_2 : 2 ≤ u := by omega
    have ht_le : t + 2 ≤ 2 * (u + 2) := by omega
    have hpow_le : (t + 2) ^ (k + 1) ≤ (2 * (u + 2)) ^ (k + 1) := Nat.pow_le_pow_left ht_le _
    have hmul_lt : C * (t + 2) ^ (k + 1) < 2 ^ u * (u + 2) := by
      have hsub := hT₁ u hu_ge_T1
      calc C * (t + 2) ^ (k + 1)
          ≤ C * (2 * (u + 2)) ^ (k + 1) := Nat.mul_le_mul_left C hpow_le
        _ = (C * 2 ^ (k + 1) * (u + 2) ^ k) * (u + 2) := by rw [Nat.mul_pow, Nat.pow_succ]; ring
        _ < 2 ^ u * (u + 2) := Nat.mul_lt_mul_of_pos_right hsub (by omega)
    have hlin_pow : u + 2 ≤ 2 ^ u := by
      have hu2 : ∀ n, 2 ≤ n → n + 2 ≤ 2 ^ n := fun n hn => by
        induction n with
        | zero => omega
        | succ m ihm =>
          rcases eq_or_lt_of_le (show 2 ≤ m + 1 from hn) with h2 | hlt
          · cases h2; decide
          · have hm2 : 2 ≤ m := by omega
            have := ihm hm2
            have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            rw [Nat.pow_succ]
            omega
      exact hu2 u hu_ge_2
    have h2u_le_t : 2 * u ≤ t := by omega
    calc C * (t + 2) ^ (k + 1)
        < 2 ^ u * (u + 2) := hmul_lt
      _ ≤ 2 ^ u * 2 ^ u := Nat.mul_le_mul_left _ hlin_pow
      _ = 2 ^ (2 * u) := by rw [← Nat.pow_add, two_mul]
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) h2u_le_t

/-- Convenience specialization at `t = Nat.log 2 (n + 2) + 1`: any `b` bounded by
`c * (Nat.log 2 (n + 2) + 1) ^ k` yields polynomial/polylog terms strictly below `n` or `2^t`. -/
theorem exists_tail_polylog_lt_self_div (D C k : Nat) (hD : 1 ≤ D) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      C * (Nat.log 2 (n + 2) + 1) ^ k < n / D := by
  obtain ⟨T, hT⟩ := exists_tail_polylog_lt_two_pow (4 * D * (C + 1)) k
  refine ⟨max (2 ^ (T + 2)) 16, fun n hn => ?_⟩
  let L := Nat.log 2 (n + 2) + 1
  have hn_pow : 2 ^ (T + 2) ≤ n := le_trans (le_max_left _ _) hn
  have hn_ge : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hLT : T ≤ L := by
    have hlog : T + 2 ≤ Nat.log 2 (n + 2) := by
      refine Nat.le_log_of_pow_le (by decide) ?_
      omega
    dsimp only [L]; omega
  have hpow_lt := hT L hLT
  have hL_pow_lt : 2 ^ L ≤ 2 * (n + 2) := by
    dsimp only [L]
    rw [Nat.pow_succ]
    have h1 := Nat.pow_log_le_self 2 (show n + 2 ≠ 0 by omega)
    omega
  have hmul : 4 * D * (C + 1) * (L + 2) ^ k < 2 * (n + 2) := lt_of_lt_of_le hpow_lt hL_pow_lt
  have h1_le_pow : 1 ≤ (L + 2) ^ k := Nat.one_le_pow k (L + 2) (by omega)
  have hL_pow_le : L ^ k ≤ (L + 2) ^ k := Nat.pow_le_pow_left (Nat.le_add_right L 2) k
  have hC1 : C * L ^ k + 1 ≤ (C + 1) * (L + 2) ^ k := by
    calc C * L ^ k + 1
        ≤ C * (L + 2) ^ k + (L + 2) ^ k := Nat.add_le_add (Nat.mul_le_mul_left C hL_pow_le) h1_le_pow
      _ = (C + 1) * (L + 2) ^ k := by ring
  have hD_lt : (C * L ^ k + 1) * D < n := by
    have hCK_mul : (C * L ^ k + 1) * D ≤ (C + 1) * (L + 2) ^ k * D := Nat.mul_le_mul_right D hC1
    have h4mul : 4 * ((C + 1) * (L + 2) ^ k * D) < 2 * (n + 2) := by
      calc 4 * ((C + 1) * (L + 2) ^ k * D) = 4 * D * (C + 1) * (L + 2) ^ k := by ring
        _ < 2 * (n + 2) := hmul
    have hmul4 : 4 * ((C * L ^ k + 1) * D) ≤ 4 * ((C + 1) * (L + 2) ^ k * D) :=
      Nat.mul_le_mul_left 4 hCK_mul
    omega
  by_contra hnot
  have hle : n / D ≤ C * L ^ k := Nat.le_of_not_lt hnot
  have h1 : n / D * D ≤ C * L ^ k * D := Nat.mul_le_mul_right D hle
  have h2 := Nat.div_add_mod n D
  have h3 := Nat.mod_lt n hD
  have hD0 : n % D < D := h3
  have hdiv_eq : D * (n / D) = n / D * D := Nat.mul_comm D (n / D)
  have hlin : (C * L ^ k + 1) * D = C * L ^ k * D + D := by ring
  omega

/-- Polylogarithmic bound strictly dominated by `(7 / 5 : ℚ) ^ n`. -/
theorem exists_tail_polylog_lt_pow_seven_fifths (C k : Nat) :
    ∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
      (C : ℚ) * ((Nat.log 2 (n + 2) + 1 : ℚ) ^ k) < (7 / 5 : ℚ) ^ n := by
  obtain ⟨N₀, hN₀⟩ := exists_tail_polylog_lt_self_div 4 C k (by omega)
  refine ⟨max N₀ 16, fun n hn => ?_⟩
  have hnat := hN₀ n (le_trans (le_max_left _ _) hn)
  have h16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hq : (C : ℚ) * ((Nat.log 2 (n + 2) + 1 : ℚ) ^ k) < ((n / 4 : Nat) : ℚ) := by
    exact_mod_cast hnat
  have h75_4 : (2 : ℚ) ≤ (7 / 5 : ℚ) ^ 4 := by norm_num
  have h4q : (n / 4 : Nat) ≤ (2 ^ (n / 4) : Nat) := Nat.le_of_lt (Nat.lt_two_pow_self)
  have hpow2 : ((n / 4 : Nat) : ℚ) ≤ (7 / 5 : ℚ) ^ (4 * (n / 4)) := by
    have h1 : ((n / 4 : Nat) : ℚ) ≤ (2 : ℚ) ^ (n / 4) := by exact_mod_cast h4q
    have h2 : (2 : ℚ) ^ (n / 4) ≤ ((7 / 5 : ℚ) ^ 4) ^ (n / 4) :=
      pow_le_pow_left₀ (by norm_num) h75_4 (n / 4)
    rw [← pow_mul] at h2
    exact le_trans h1 h2
  have hpow_mono : (7 / 5 : ℚ) ^ (4 * (n / 4)) ≤ (7 / 5 : ℚ) ^ n :=
    pow_le_pow_right₀ (by norm_num) (Nat.mul_div_le n 4)
  exact lt_of_lt_of_le hq (le_trans hpow2 hpow_mono)

/-! ## Section 2: `EndOfLine` → `NS` Over Arbitrary Rings & `PPAD ⊊ PPADS` (`SinkOfLine` `NS_ℚ`) -/

private theorem evalHom_list_map_sub {α S : Type*} [Ring S]
    (l : List α) (f g : α → S) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; abel

private theorem evalHom_list_map_add {α S : Type*} [AddCommMonoid S]
    (l : List α) (f g : α → S) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a rest ih => simp only [List.map_cons, List.sum_cons, ih]; abel

private theorem evalHom_list_sum_swap {α β S : Type*} [AddCommMonoid S]
    (xs : List α) (ys : List β) (f : α → β → S) :
    (xs.map fun a => (ys.map fun b => f a b).sum).sum =
      (ys.map fun b => (xs.map fun a => f a b).sum).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    clear ih
    induction ys with
    | nil => simp
    | cons b bs ihb =>
      simp only [List.map_cons, List.sum_cons] at ihb ⊢
      rw [← ihb]
      abel_nf

private theorem evalHom_list_sum_flatMap {α β S : Type*} [AddCommMonoid S]
    (xs : List α) (f : α → List β) (g : β → S) :
    ((xs.flatMap f).map g).sum = (xs.map fun x => ((f x).map g).sum).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons]

private theorem list_sum_erase_zero_fin_ring {m : Nat} {S : Type*} [Ring S]
    (xs : List (Fin (m + 1))) (hnd : xs.Nodup) (h0 : (0 : Fin (m + 1)) ∈ xs)
    (f : Fin (m + 1) → S) :
    (xs.map fun v => if v = 0 then 0 else f v).sum + f 0 = (xs.map f).sum := by
  induction xs with
  | nil => cases h0
  | cons v vs ih =>
    rcases List.nodup_cons.mp hnd with ⟨hvnin, hvsnd⟩
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h0 with rfl | h0m
    · have hcongr : (vs.map fun w => if w = 0 then 0 else f w).sum = (vs.map f).sum := by
        congr 1; apply List.map_congr_left; intro w hw
        have hw0 : w ≠ 0 := fun h => hvnin (h ▸ hw)
        exact ite_eq_right_iff.mpr fun h => absurd h hw0
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hcongr]
      abel
    · have hv0 : v ≠ 0 := fun h => hvnin (h ▸ h0m)
      rw [ite_eq_right_iff.mpr (fun h => absurd h hv0)]
      rw [← ih hvsnd h0m]
      abel

private def sumListPathPoly {R : Type} [CommRing R] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem}
    (dom : NSQueryDomain R axioms P) (ls : List (List (P.Q × P.Ans)))
    {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S) : S :=
  (ls.map fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x).sum

private theorem sumListPathPoly_append {R S : Type} [CommRing R] [CommRing S] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem}
    (dom : NSQueryDomain R axioms P) (ls₁ ls₂ : List (List (P.Q × P.Ans)))
    (ι : R →+* S) (x : Fin V → S) :
    sumListPathPoly dom (ls₁ ++ ls₂) ι x =
      sumListPathPoly dom ls₁ ι x + sumListPathPoly dom ls₂ ι x := by
  simp [sumListPathPoly, List.map_append, List.sum_append]

private def nsMergeOne {R : Type} [CommRing R] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain R axioms P)
    (ρ : List (P.Q × P.Ans)) (hndρ : NodupKeys ρ) :
    ∀ (ls : List (List (P.Q × P.Ans))) (_hndLs : ∀ τ ∈ ls, NodupKeys τ),
      Σ' res : List (List (P.Q × P.Ans)) × NSAlgComb R axioms,
        (∀ σ ∈ res.1, NodupKeys σ ∧ ∃ τ ∈ ls,
          σ.length ≤ ρ.length + τ.length ∧
          (∀ p ∈ ρ, p ∈ σ) ∧ (∀ p ∈ τ, p ∈ σ)) ∧
        (∀ B : Nat, (∀ τ ∈ ls, ρ.length + τ.length + dom.degMul ≤ B) →
          res.2.degBound B) ∧
        (∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          SparsePoly.evalHom ι (pathPoly dom ρ) x * sumListPathPoly dom ls ι x -
            sumListPathPoly dom res.1 ι x = res.2.evalHom ι x)
  | [], _ =>
    ⟨([], NSAlgComb.zero R axioms),
      (fun _ h => by cases h),
      fun B _ => NSAlgComb.degBound_zero axioms B,
      (fun _ _ => by simp [sumListPathPoly])⟩
  | τ :: rest, hndLs =>
    let mr := pathMulReduce dom ρ τ hndρ
    let tl := nsMergeOne dom ρ hndρ rest fun z hz => hndLs z (List.mem_cons_of_mem _ hz)
    match hopt : mr.1.1 with
    | none =>
      ⟨(tl.1.1, NSAlgComb.add mr.1.2 tl.1.2),
        fun σ hσ =>
          let ⟨hnd, τ', hτ', hlen, h1, h2⟩ := tl.2.1 σ hσ
          ⟨hnd, τ', List.mem_cons_of_mem _ hτ', hlen, h1, h2⟩,
        fun B hB => NSAlgComb.degBound_add
          (NSAlgComb.degBound_mono (hB τ List.mem_cons_self) mr.2.1)
          (tl.2.2.1 B fun z hz => hB z (List.mem_cons_of_mem _ hz)),
        fun ι x => by
          have hm := mr.2.2
          rw [hopt] at hm
          have htl := tl.2.2.2 ι x
          dsimp only at hm
          simp only [sumListPathPoly, List.map_cons, List.sum_cons, mul_add, NSAlgComb.evalHom_add] at htl ⊢
          rw [← hm ι x, ← htl]
          ring⟩
    | some σ =>
      ⟨(σ :: tl.1.1, NSAlgComb.add mr.1.2 tl.1.2),
        fun z hz => by
          rcases List.mem_cons.mp hz with rfl | htl
          · have hm := mr.2.2
            rw [hopt] at hm
            rcases hm with ⟨hndσ, hlenσ, h1, h2, _⟩
            exact ⟨hndσ, τ, List.mem_cons_self, hlenσ, h1, h2⟩
          · let ⟨hnd, τ', hτ', hlen, h1, h2⟩ := tl.2.1 z htl
            exact ⟨hnd, τ', List.mem_cons_of_mem _ hτ', hlen, h1, h2⟩,
        fun B hB => NSAlgComb.degBound_add
          (NSAlgComb.degBound_mono (hB τ List.mem_cons_self) mr.2.1)
          (tl.2.2.1 B fun z hz => hB z (List.mem_cons_of_mem _ hz)),
        fun ι x => by
          have hm := mr.2.2
          rw [hopt] at hm
          rcases hm with ⟨_, _, _, _, hev⟩
          have htl := tl.2.2.2 ι x
          simp only [sumListPathPoly, List.map_cons, List.sum_cons, mul_add, NSAlgComb.evalHom_add] at htl ⊢
          rw [← hev ι x, ← htl]
          ring⟩

private def nsMergeLists {R : Type} [CommRing R] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem} [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain R axioms P) :
    ∀ (ls₁ ls₂ : List (List (P.Q × P.Ans)))
      (_h₁ : ∀ ρ ∈ ls₁, NodupKeys ρ) (_h₂ : ∀ τ ∈ ls₂, NodupKeys τ),
      Σ' res : List (List (P.Q × P.Ans)) × NSAlgComb R axioms,
        (∀ σ ∈ res.1, NodupKeys σ ∧ ∃ ρ ∈ ls₁, ∃ τ ∈ ls₂,
          σ.length ≤ ρ.length + τ.length ∧
          (∀ p ∈ ρ, p ∈ σ) ∧ (∀ p ∈ τ, p ∈ σ)) ∧
        (∀ B : Nat, (∀ ρ ∈ ls₁, ∀ τ ∈ ls₂, ρ.length + τ.length + dom.degMul ≤ B) →
          res.2.degBound B) ∧
        (∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          sumListPathPoly dom ls₁ ι x * sumListPathPoly dom ls₂ ι x -
            sumListPathPoly dom res.1 ι x = res.2.evalHom ι x)
  | [], _, _, _ =>
    ⟨([], NSAlgComb.zero R axioms),
      (fun _ h => by cases h),
      fun B _ => NSAlgComb.degBound_zero axioms B,
      (fun _ _ => by simp [sumListPathPoly])⟩
  | ρ :: rest, ls₂, h₁, h₂ =>
    let cur := nsMergeOne dom ρ (h₁ ρ List.mem_cons_self) ls₂ h₂
    let tl := nsMergeLists dom rest ls₂ (fun z hz => h₁ z (List.mem_cons_of_mem _ hz)) h₂
    ⟨(cur.1.1 ++ tl.1.1, NSAlgComb.add cur.1.2 tl.1.2),
      fun σ hσ => by
        rcases List.mem_append.mp hσ with hc | ht
        · obtain ⟨hnd, τ, hτ, hlen, hpa, hpb⟩ := cur.2.1 σ hc
          exact ⟨hnd, ρ, List.mem_cons_self, τ, hτ, hlen, hpa, hpb⟩
        · obtain ⟨hnd, r', hr', τ, hτ, hlen, hpa, hpb⟩ := tl.2.1 σ ht
          exact ⟨hnd, r', List.mem_cons_of_mem _ hr', τ, hτ, hlen, hpa, hpb⟩,
      fun B hB => NSAlgComb.degBound_add
        (cur.2.2.1 B fun τ hτ => hB ρ List.mem_cons_self τ hτ)
        (tl.2.2.1 B fun r' hr' τ hτ => hB r' (List.mem_cons_of_mem _ hr') τ hτ),
      fun ι x => by
        rw [sumListPathPoly_append, sumListPathPoly, NSAlgComb.evalHom_add]
        simp only [List.map_cons, List.sum_cons, add_mul]
        have hc := cur.2.2.2 ι x
        have ht := tl.2.2.2 ι x
        dsimp only [sumListPathPoly] at hc ht ⊢
        rw [← hc, ← ht]
        ring⟩

private def nsMulPathListWithComb {R : Type} [CommRing R] {V : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem}
    (dom : NSQueryDomain R axioms P) :
    ∀ (ls : List (List (P.Q × P.Ans))) (c : NSAlgComb R axioms),
      Σ' res : NSAlgComb R axioms,
        (∀ d₁ d₂ : Nat, (∀ ρ ∈ ls, ρ.length ≤ d₁) → c.degBound d₂ → res.degBound (d₁ + d₂)) ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          sumListPathPoly dom ls ι x * c.evalHom ι x = res.evalHom ι x
  | [], _ => ⟨NSAlgComb.zero R axioms, fun _ _ _ _ => NSAlgComb.degBound_zero axioms _,
      fun _ _ => by simp [sumListPathPoly]⟩
  | ρ :: rest, c =>
    let cur := NSAlgComb.mulPoly (pathPoly dom ρ) c
    let tl := nsMulPathListWithComb dom rest c
    ⟨NSAlgComb.add cur tl.1,
      fun d₁ d₂ hlen hc => NSAlgComb.degBound_add
        (NSAlgComb.degBound_mulPoly (le_trans (spMaxDeg_pathPoly_le dom ρ) (hlen ρ List.mem_cons_self)) hc)
        (tl.2.1 d₁ d₂ (fun z hz => hlen z (List.mem_cons_of_mem _ hz)) hc),
      fun ι x => by
        have htl := tl.2.2 ι x
        dsimp only [sumListPathPoly, cur] at htl ⊢
        rw [List.map_cons, List.sum_cons, add_mul, htl, NSAlgComb.evalHom_add, NSAlgComb.evalHom_mulPoly]⟩

private theorem sum_finRange_filter_eq_sum_ring {m : Nat} {α : Type*} {S : Type*} [Ring S]
    (xs : List (α × Option (Fin (m + 1)))) (f : α → S) (u : Fin (m + 1)) :
    (xs.map fun lf => f lf.1).sum =
      ((List.finRange (m + 1)).map fun v =>
        if v = u then 0 else ((xs.filter fun lf => decide (lf.2 = some v)).map fun lf => f lf.1).sum).sum +
        ((xs.filter fun lf => decide (lf.2 = none ∨ lf.2 = some u)).map fun lf => f lf.1).sum := by
  induction xs with
  | nil => simp
  | cons lf rest ih =>
    rcases lf with ⟨ρlf, opt⟩
    cases opt with
    | none =>
      have hfil : (((ρlf, (none : Option (Fin (m + 1)))) :: rest).filter
            fun lf => decide (lf.2 = none ∨ lf.2 = some u)) =
          (ρlf, none) :: (rest.filter fun lf => decide (lf.2 = none ∨ lf.2 = some u)) := by
        rw [List.filter_cons]; simp
      have hmap : ((List.finRange (m + 1)).map fun v =>
          if v = u then 0 else
            ((((ρlf, (none : Option (Fin (m + 1)))) :: rest).filter
              fun lf => decide (lf.2 = some v)).map fun lf => f lf.1).sum) =
          ((List.finRange (m + 1)).map fun v =>
            if v = u then 0 else
              ((rest.filter fun lf => decide (lf.2 = some v)).map fun lf => f lf.1).sum) := rfl
      rw [List.map_cons, List.sum_cons, hmap, hfil, List.map_cons, List.sum_cons, ih]
      abel_nf
    | some w =>
      by_cases hwu : w = u
      · subst hwu
        have hfil : (((ρlf, some w) :: rest).filter
              fun lf => decide (lf.2 = none ∨ lf.2 = some w)) =
            (ρlf, some w) :: (rest.filter fun lf => decide (lf.2 = none ∨ lf.2 = some w)) := by
          rw [List.filter_cons]; simp
        have hmap : ((List.finRange (m + 1)).map fun v =>
            if v = w then 0 else
              ((((ρlf, some w) :: rest).filter
                fun lf => decide (lf.2 = some v)).map fun lf => f lf.1).sum) =
            ((List.finRange (m + 1)).map fun v =>
              if v = w then 0 else
                ((rest.filter fun lf => decide (lf.2 = some v)).map fun lf => f lf.1).sum) := by
          congr 1; funext v
          by_cases hvw : v = w
          · rw [ite_eq_left_iff.mpr fun h => absurd hvw h, ite_eq_left_iff.mpr fun h => absurd hvw h]
          · have hne : ¬ (some w = some v) := fun h => hvw (Option.some.inj h).symm
            rw [ite_eq_right_iff.mpr fun h => absurd h hvw, ite_eq_right_iff.mpr fun h => absurd h hvw,
              List.filter_cons, decide_eq_false hne]; rfl
        rw [List.map_cons, List.sum_cons, hmap, hfil, List.map_cons, List.sum_cons, ih]
        abel_nf
      · have hnot : ¬ (some w = none ∨ some w = some u) := by
          rintro (h | h); cases h; exact hwu (Option.some.inj h)
        have hfil : (((ρlf, some w) :: rest).filter
              fun lf => decide (lf.2 = none ∨ lf.2 = some u)) =
            rest.filter fun lf => decide (lf.2 = none ∨ lf.2 = some u) := by
          rw [List.filter_cons, decide_eq_false hnot]; rfl
        have hsplit : ((List.finRange (m + 1)).map fun v =>
            if v = u then 0 else
              ((((ρlf, some w) :: rest).filter fun lf => decide (lf.2 = some v)).map fun lf => f lf.1).sum).sum =
            ((List.finRange (m + 1)).map fun v =>
              if v = u then 0 else
                ((rest.filter fun lf => decide (lf.2 = some v)).map fun lf => f lf.1).sum).sum +
              f ρlf := by
          have hitem : ((List.finRange (m + 1)).map fun v =>
              if v = u then 0 else
                ((((ρlf, some w) :: rest).filter fun lf => decide (lf.2 = some v)).map fun lf => f lf.1).sum) =
              ((List.finRange (m + 1)).map fun v =>
                (if v = u then 0 else
                  ((rest.filter fun lf => decide (lf.2 = some v)).map fun lf => f lf.1).sum) +
                (if v = w then f ρlf else 0)) := by
            congr 1; funext v
            by_cases hvw : v = w
            · subst hvw
              have hvu : ¬ (v = u) := fun h => hwu h
              simp [hvu]; abel
            · have hne : ¬ (some w = some v) := fun h => hvw (Option.some.inj h).symm
              rw [ite_eq_right_iff.mpr (fun h => absurd h hvw), List.filter_cons, decide_eq_false hne]
              simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
          rw [hitem, evalHom_list_map_add]
          congr 1
          rw [← Fin.sum_univ_def, Finset.sum_eq_single w]
          · simp
          · intro v _ hne; simp [hne]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ w))
        rw [List.map_cons, List.sum_cons, hfil, hsplit, ih]
        abel_nf

private theorem evalHom_filter_partition {α S : Type*} [Ring S]
    (xs : List α) (p : α → Bool) (f : α → S) :
    ((xs.filter p).map f).sum + ((xs.filter fun a => !p a).map f).sum = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    rw [List.filter_cons, List.filter_cons]
    cases hp : p a <;> simp [List.map_cons, List.sum_cons] <;> rw [← ih] <;> abel

/-- **BCEIP Generic Nullstellensatz Compiler for `EndOfLine` (`PPAD` → `NS_R`):**
Any `QueryReduces qd sd P (endOfLineProblem m)` over `dom : NSQueryDomain R axioms P`
yields an explicit `NSProof R axioms` refutation of degree at most `4 * qd + sd + dom.degMul`. -/
def queryRed_to_endOfLine_yields_ns_domain {R : Type} [CommRing R] {V qd sd m : Nat}
    {axioms : List (AlgCircuit R V)} {P : QueryTFNPProblem}
    [DecidableEq P.Q] [DecidableEq P.Ans]
    (dom : NSQueryDomain R axioms P)
    (r : QueryReduces qd sd P (endOfLineProblem m)) :
    { π : NSProof R axioms // π.degree ≤ 4 * qd + sd + dom.degMul } := by
  let outTree (u : Fin (m + 1)) := r.queryMap (false, u)
  let inTree (v : Fin (m + 1)) := r.queryMap (true, v)
  let outAll (u : Fin (m + 1)) : List (List (P.Q × P.Ans) × Option (Fin (m + 1))) :=
    partialLeaves dom.ansList (outTree u) []
  let inAll (v : Fin (m + 1)) : List (List (P.Q × P.Ans) × Option (Fin (m + 1))) :=
    partialLeaves dom.ansList (inTree v) []
  have hndNil : NodupKeys ([] : List (P.Q × P.Ans)) := by simp [NodupKeys]
  have houtAll_nd : ∀ u lf, lf ∈ outAll u → NodupKeys lf.1 :=
    fun u lf hlf => partialLeaves_nodupKeys dom.ansList (outTree u) hndNil hlf
  have hinAll_nd : ∀ v lf, lf ∈ inAll v → NodupKeys lf.1 :=
    fun v lf hlf => partialLeaves_nodupKeys dom.ansList (inTree v) hndNil hlf
  have houtAll_len : ∀ u lf, lf ∈ outAll u → lf.1.length ≤ qd := fun u lf hlf => by
    simpa using partialLeaves_length_le dom.ansList (r.queryDepth (false, u)) hlf
  have hinAll_len : ∀ v lf, lf ∈ inAll v → lf.1.length ≤ qd := fun v lf hlf => by
    simpa using partialLeaves_length_le dom.ansList (r.queryDepth (true, v)) hlf
  let outMatch (u v : Fin (m + 1)) := ((outAll u).filter fun lf => decide (lf.2 = some v)).map Prod.fst
  let outMiss (u v : Fin (m + 1)) := ((outAll u).filter fun lf => !decide (lf.2 = some v)).map Prod.fst
  let notOutBase (u : Fin (m + 1)) := ((outAll u).filter fun lf => decide (lf.2 = none ∨ lf.2 = some u)).map Prod.fst
  let inMatch (v u : Fin (m + 1)) := ((inAll v).filter fun lf => decide (lf.2 = some u)).map Prod.fst
  let inMiss (v u : Fin (m + 1)) := ((inAll v).filter fun lf => !decide (lf.2 = some u)).map Prod.fst
  let notInBase (v : Fin (m + 1)) := ((inAll v).filter fun lf => decide (lf.2 = none ∨ lf.2 = some v)).map Prod.fst
  have houtMatch_nd : ∀ u v ρ, ρ ∈ outMatch u v → NodupKeys ρ := fun u v ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ; exact houtAll_nd u lf (List.mem_filter.mp hlf).1
  have hinMatch_nd : ∀ v u ρ, ρ ∈ inMatch v u → NodupKeys ρ := fun v u ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ; exact hinAll_nd v lf (List.mem_filter.mp hlf).1
  have hinMiss_nd : ∀ v u ρ, ρ ∈ inMiss v u → NodupKeys ρ := fun v u ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ; exact hinAll_nd v lf (List.mem_filter.mp hlf).1
  have houtMiss_nd : ∀ u v ρ, ρ ∈ outMiss u v → NodupKeys ρ := fun u v ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ; exact houtAll_nd u lf (List.mem_filter.mp hlf).1
  have houtMatch_len : ∀ u v ρ, ρ ∈ outMatch u v → ρ.length ≤ qd := fun u v ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ; exact houtAll_len u lf (List.mem_filter.mp hlf).1
  have hinMatch_len : ∀ v u ρ, ρ ∈ inMatch v u → ρ.length ≤ qd := fun v u ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ; exact hinAll_len v lf (List.mem_filter.mp hlf).1
  have hinMiss_len : ∀ v u ρ, ρ ∈ inMiss v u → ρ.length ≤ qd := fun v u ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ; exact hinAll_len v lf (List.mem_filter.mp hlf).1
  have houtMiss_len : ∀ u v ρ, ρ ∈ outMiss u v → ρ.length ≤ qd := fun u v ρ hρ => by
    obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp hρ; exact houtAll_len u lf (List.mem_filter.mp hlf).1
  let edgePair (u v : Fin (m + 1)) :=
    if u = v then (([] : List (List (P.Q × P.Ans))), NSAlgComb.zero R axioms)
    else (nsMergeLists dom (outMatch u v) (inMatch v u) (houtMatch_nd u v) (hinMatch_nd v u)).1
  let outMissPair (u v : Fin (m + 1)) :=
    if u = v then (([] : List (List (P.Q × P.Ans))), NSAlgComb.zero R axioms)
    else (nsMergeLists dom (outMatch u v) (inMiss v u) (houtMatch_nd u v) (hinMiss_nd v u)).1
  let inMissPair (u v : Fin (m + 1)) :=
    if u = v then (([] : List (List (P.Q × P.Ans))), NSAlgComb.zero R axioms)
    else (nsMergeLists dom (inMatch v u) (outMiss u v) (hinMatch_nd v u) (houtMiss_nd u v)).1
  let outLeaves (u : Fin (m + 1)) := (List.finRange (m + 1)).flatMap fun v => (edgePair u v).1
  let notOutLeaves (u : Fin (m + 1)) := notOutBase u ++ (List.finRange (m + 1)).flatMap fun v => (outMissPair u v).1
  let inLeaves (v : Fin (m + 1)) := (List.finRange (m + 1)).flatMap fun u => (edgePair u v).1
  let notInLeaves (v : Fin (m + 1)) := notInBase v ++ (List.finRange (m + 1)).flatMap fun u => (inMissPair u v).1
  have hedge_nd : ∀ u v ρ, ρ ∈ (edgePair u v).1 → NodupKeys ρ := fun u v ρ hρ => by
    dsimp only [edgePair] at hρ; split_ifs at hρ
    · cases hρ
    · exact ((nsMergeLists dom (outMatch u v) (inMatch v u) (houtMatch_nd u v) (hinMatch_nd v u)).2.1 ρ hρ).1
  have hedge_len : ∀ u v ρ, ρ ∈ (edgePair u v).1 → ρ.length ≤ 2 * qd := fun u v ρ hρ => by
    dsimp only [edgePair] at hρ; split_ifs at hρ
    · cases hρ
    · obtain ⟨_, a, ha, b, hb, hlen, _, _⟩ :=
        (nsMergeLists dom (outMatch u v) (inMatch v u) (houtMatch_nd u v) (hinMatch_nd v u)).2.1 ρ hρ
      have h1 := houtMatch_len u v a ha; have h2 := hinMatch_len v u b hb; omega
  have houtLeaves_nd : ∀ u ρ, ρ ∈ outLeaves u → NodupKeys ρ := fun u ρ hρ => by
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hρ; exact hedge_nd u v ρ hv
  have hinLeaves_nd : ∀ v ρ, ρ ∈ inLeaves v → NodupKeys ρ := fun v ρ hρ => by
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hρ; exact hedge_nd u v ρ hu
  have houtLeaves_len : ∀ u ρ, ρ ∈ outLeaves u → ρ.length ≤ 2 * qd := fun u ρ hρ => by
    obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp hρ; exact hedge_len u v ρ hv
  have hinLeaves_len : ∀ v ρ, ρ ∈ inLeaves v → ρ.length ≤ 2 * qd := fun v ρ hρ => by
    obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hρ; exact hedge_len u v ρ hu
  have hnotOutLeaves_nd : ∀ u ρ, ρ ∈ notOutLeaves u → NodupKeys ρ := fun u ρ hρ => by
    rcases List.mem_append.mp hρ with h1 | h2
    · obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp h1; exact houtAll_nd u lf (List.mem_filter.mp hlf).1
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2; dsimp only [outMissPair] at hv; split_ifs at hv
      · cases hv
      · exact ((nsMergeLists dom (outMatch u v) (inMiss v u) (houtMatch_nd u v) (hinMiss_nd v u)).2.1 ρ hv).1
  have hnotOutLeaves_len : ∀ u ρ, ρ ∈ notOutLeaves u → ρ.length ≤ 2 * qd := fun u ρ hρ => by
    rcases List.mem_append.mp hρ with h1 | h2
    · obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp h1; have := houtAll_len u lf (List.mem_filter.mp hlf).1; omega
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2; dsimp only [outMissPair] at hv; split_ifs at hv
      · cases hv
      · obtain ⟨_, a, ha, b, hb, hlen, _, _⟩ :=
          (nsMergeLists dom (outMatch u v) (inMiss v u) (houtMatch_nd u v) (hinMiss_nd v u)).2.1 ρ hv
        have := houtMatch_len u v a ha; have := hinMiss_len v u b hb; omega
  have hnotInLeaves_nd : ∀ v ρ, ρ ∈ notInLeaves v → NodupKeys ρ := fun v ρ hρ => by
    rcases List.mem_append.mp hρ with h1 | h2
    · obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp h1; exact hinAll_nd v lf (List.mem_filter.mp hlf).1
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h2; dsimp only [inMissPair] at hu; split_ifs at hu
      · cases hu
      · exact ((nsMergeLists dom (inMatch v u) (outMiss u v) (hinMatch_nd v u) (houtMiss_nd u v)).2.1 ρ hu).1
  have hnotInLeaves_len : ∀ v ρ, ρ ∈ notInLeaves v → ρ.length ≤ 2 * qd := fun v ρ hρ => by
    rcases List.mem_append.mp hρ with h1 | h2
    · obtain ⟨lf, hlf, rfl⟩ := List.mem_map.mp h1; have := hinAll_len v lf (List.mem_filter.mp hlf).1; omega
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h2; dsimp only [inMissPair] at hu; split_ifs at hu
      · cases hu
      · obtain ⟨_, a, ha, b, hb, hlen, _, _⟩ :=
          (nsMergeLists dom (inMatch v u) (outMiss u v) (hinMatch_nd v u) (houtMiss_nd u v)).2.1 ρ hu
        have := hinMatch_len v u a ha; have := houtMiss_len u v b hb; omega
  let outNotInPair (v : Fin (m + 1)) :=
    nsMergeLists dom (outLeaves v) (notInLeaves v) (houtLeaves_nd v) (hnotInLeaves_nd v)
  let inNotOutPair (v : Fin (m + 1)) :=
    nsMergeLists dom (inLeaves v) (notOutLeaves v) (hinLeaves_nd v) (hnotOutLeaves_nd v)
  have houtSound : ∀ {u v ρ}, u ≠ v → ρ ∈ (edgePair u v).1 →
      ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
        lineEdge (fun q₂ => (r.queryMap q₂).eval f) u v = true := by
    intro u v ρ huv hρ f hf
    dsimp only [edgePair] at hρ; rw [ite_eq_right_iff.mpr fun h => absurd h huv] at hρ
    obtain ⟨_, a, ha, b, hb, _, hpa, hpb⟩ :=
      (nsMergeLists dom (outMatch u v) (inMatch v u) (houtMatch_nd u v) (hinMatch_nd v u)).2.1 ρ hρ
    obtain ⟨⟨lf1, ans1⟩, hlf1, rfl⟩ := List.mem_map.mp ha
    obtain ⟨⟨lf2, ans2⟩, hlf2, rfl⟩ := List.mem_map.mp hb
    have h1 := List.mem_filter.mp hlf1; have h2 := List.mem_filter.mp hlf2
    obtain rfl : ans1 = some v := of_decide_eq_true h1.2
    obtain rfl : ans2 = some u := of_decide_eq_true h2.2
    have hev1 := partialLeaves_eval dom.ansList (outTree u) f h1.1 fun p hp => hf p (hpa p hp)
    have hev2 := partialLeaves_eval dom.ansList (inTree v) f h2.1 fun p hp => hf p (hpb p hp)
    simp only [lineEdge, decide_eq_true_eq]
    exact ⟨huv, hev1, hev2⟩
  have hnotOutSound : ∀ {u ρ}, ρ ∈ notOutLeaves u →
      ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
        lineHasOut (fun q₂ => (r.queryMap q₂).eval f) u = false := by
    intro u ρ hρ f hf
    rcases List.mem_append.mp hρ with h1 | h2
    · obtain ⟨⟨lf, ans⟩, hlf, rfl⟩ := List.mem_map.mp h1
      have hm := List.mem_filter.mp hlf
      have hev := partialLeaves_eval dom.ansList (outTree u) f hm.1 hf
      dsimp only [outTree] at hev
      have hor : ans = none ∨ ans = some u := of_decide_eq_true hm.2
      dsimp only [lineHasOut, lineNext]; rw [hev]
      rcases hor with rfl | rfl <;> simp
    · obtain ⟨v, _, hv⟩ := List.mem_flatMap.mp h2; dsimp only [outMissPair] at hv; split_ifs at hv with huv
      · cases hv
      · obtain ⟨_, a, ha, b, hb, _, hpa, hpb⟩ :=
          (nsMergeLists dom (outMatch u v) (inMiss v u) (houtMatch_nd u v) (hinMiss_nd v u)).2.1 ρ hv
        obtain ⟨⟨lf1, ans1⟩, hlf1, rfl⟩ := List.mem_map.mp ha
        obtain ⟨⟨lf2, ans2⟩, hlf2, rfl⟩ := List.mem_map.mp hb
        have h1f := List.mem_filter.mp hlf1; have h2f := List.mem_filter.mp hlf2
        obtain rfl : ans1 = some v := of_decide_eq_true h1f.2
        have hne : ans2 ≠ some u := fun h => by simp [h] at h2f
        let x₀ : Bool × Fin (m + 1) → Option (Fin (m + 1)) := fun q₂ => (r.queryMap q₂).eval f
        have hx1 : x₀ (false, u) = some v :=
          partialLeaves_eval dom.ansList (outTree u) f h1f.1 fun p hp => hf p (hpa p hp)
        have hx2 : x₀ (true, v) = ans2 :=
          partialLeaves_eval dom.ansList (inTree v) f h2f.1 fun p hp => hf p (hpb p hp)
        change lineHasOut x₀ u = false
        have hnot : ¬ (u ≠ v ∧ x₀ (true, v) = some u) := fun h => hne (hx2.symm.trans h.2)
        dsimp only [lineHasOut, lineNext]; rw [hx1]; dsimp only
        simp only [hnot, ↓reduceIte]; rfl
  have hnotInSound : ∀ {v ρ}, ρ ∈ notInLeaves v →
      ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
        lineHasIn (fun q₂ => (r.queryMap q₂).eval f) v = false := by
    intro v ρ hρ f hf
    rcases List.mem_append.mp hρ with h1 | h2
    · obtain ⟨⟨lf, ans⟩, hlf, rfl⟩ := List.mem_map.mp h1
      have hm := List.mem_filter.mp hlf
      have hev := partialLeaves_eval dom.ansList (inTree v) f hm.1 hf
      dsimp only [inTree] at hev
      have hor : ans = none ∨ ans = some v := of_decide_eq_true hm.2
      dsimp only [lineHasIn, linePrev]; rw [hev]
      rcases hor with rfl | rfl <;> simp
    · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp h2; dsimp only [inMissPair] at hu; split_ifs at hu with huv
      · cases hu
      · obtain ⟨_, a, ha, b, hb, _, hpa, hpb⟩ :=
          (nsMergeLists dom (inMatch v u) (outMiss u v) (hinMatch_nd v u) (houtMiss_nd u v)).2.1 ρ hu
        obtain ⟨⟨lf1, ans1⟩, hlf1, rfl⟩ := List.mem_map.mp ha
        obtain ⟨⟨lf2, ans2⟩, hlf2, rfl⟩ := List.mem_map.mp hb
        have h1f := List.mem_filter.mp hlf1; have h2f := List.mem_filter.mp hlf2
        obtain rfl : ans1 = some u := of_decide_eq_true h1f.2
        have hne : ans2 ≠ some v := fun h => by simp [h] at h2f
        let x₀ : Bool × Fin (m + 1) → Option (Fin (m + 1)) := fun q₂ => (r.queryMap q₂).eval f
        have hx1 : x₀ (true, v) = some u :=
          partialLeaves_eval dom.ansList (inTree v) f h1f.1 fun p hp => hf p (hpa p hp)
        have hx2 : x₀ (false, u) = ans2 :=
          partialLeaves_eval dom.ansList (outTree u) f h2f.1 fun p hp => hf p (hpb p hp)
        change lineHasIn x₀ v = false
        have hnot : ¬ (u ≠ v ∧ x₀ (false, u) = some v) := fun h => hne (hx2.symm.trans h.2)
        dsimp only [lineHasIn, linePrev]; rw [hx1]; dsimp only
        simp only [hnot, ↓reduceIte]; rfl
  -- Partition `1 - (Out + NotOut) = c` and `1 - (In + NotIn) = c`:
  have houtPart : ∀ u : Fin (m + 1),
      Σ' c : NSAlgComb R axioms, c.degBound (2 * qd + dom.degMul) ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          1 - (sumListPathPoly dom (outLeaves u) ι x + sumListPathPoly dom (notOutLeaves u) ι x) =
            c.evalHom ι x := fun u =>
    let pOut := dtPartitionComb dom (outTree u) (r.queryDepth ((false, u) : (endOfLineProblem m).Q)) []
    let perV (v : Fin (m + 1)) : NSAlgComb R axioms :=
      if _huv : u = v then NSAlgComb.zero R axioms
      else
        let pIn := dtPartitionComb dom (inTree v) (r.queryDepth ((true, v) : (endOfLineProblem m).Q)) []
        let m1 := nsMulPathListWithComb dom (outMatch u v) pIn.1
        NSAlgComb.add m1.1 (NSAlgComb.add (edgePair u v).2 (outMissPair u v).2)
    let sumV := NSAlgComb.sumList axioms ((List.finRange (m + 1)).map perV)
    ⟨NSAlgComb.add pOut.1 sumV,
      by
        refine NSAlgComb.degBound_add (NSAlgComb.degBound_mono (by simp; omega) pOut.2.1) ?_
        refine NSAlgComb.degBound_sumList axioms fun c hc => ?_
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [perV]; split_ifs with huv
        · exact NSAlgComb.degBound_zero _ _
        · refine NSAlgComb.degBound_add
            (NSAlgComb.degBound_mono (by omega) ((nsMulPathListWithComb dom _ _).2.1 qd (qd + dom.degMul)
              (houtMatch_len u v) (NSAlgComb.degBound_mono (by simp)
                (dtPartitionComb dom (inTree v) (r.queryDepth ((true, v) : (endOfLineProblem m).Q)) []).2.1)))
            (NSAlgComb.degBound_add ?_ ?_)
          · have hml := (nsMergeLists dom (outMatch u v) (inMatch v u)
              (houtMatch_nd u v) (hinMatch_nd v u)).2.2.1 (2 * qd + dom.degMul)
              fun a ha b hb => by have := houtMatch_len u v a ha; have := hinMatch_len v u b hb; omega
            dsimp only [edgePair]; rw [ite_eq_right_iff.mpr fun h => absurd h huv]; exact hml
          · have hml := (nsMergeLists dom (outMatch u v) (inMiss v u)
              (houtMatch_nd u v) (hinMiss_nd v u)).2.2.1 (2 * qd + dom.degMul)
              fun a ha b hb => by have := houtMatch_len u v a ha; have := hinMiss_len v u b hb; omega
            dsimp only [outMissPair]; rw [ite_eq_right_iff.mpr fun h => absurd h huv]; exact hml,
      fun ι x => by
        have hpOut := pOut.2.2 ι x
        simp only [pathPoly, spOne_evalHom] at hpOut
        have hpartIn : ∀ v : Fin (m + 1),
            ((partialLeaves dom.ansList (inTree v) []).map fun lf =>
              SparsePoly.evalHom ι (pathPoly dom lf.1) x).sum =
              sumListPathPoly dom (inMatch v u) ι x + sumListPathPoly dom (inMiss v u) ι x := by
          intro v; exact (evalHom_filter_partition (inAll v) (fun lf => decide (lf.2 = some u))
            (fun lf => SparsePoly.evalHom ι (pathPoly dom lf.1) x)).symm.trans (by
              simp only [inMatch, inMiss, sumListPathPoly, inAll, List.map_map]; rfl)
        have hperV : ∀ v ∈ List.finRange (m + 1), (perV v).evalHom ι x =
            (if v = u then 0 else sumListPathPoly dom (outMatch u v) ι x) -
              (sumListPathPoly dom (edgePair u v).1 ι x +
                sumListPathPoly dom (outMissPair u v).1 ι x) := by
          intro v _; dsimp only [perV]; by_cases huv : u = v
          · subst huv; simp [edgePair, outMissPair, sumListPathPoly]
          · have hvu : ¬ (v = u) := fun h => huv h.symm
            rw [dite_eq_right_iff.mpr fun h => absurd h huv, NSAlgComb.evalHom_add, NSAlgComb.evalHom_add,
              ← (nsMulPathListWithComb dom _ _).2.2 ι x,
              ← (dtPartitionComb dom (inTree v) (r.queryDepth ((true, v) : (endOfLineProblem m).Q)) []).2.2 ι x]
            have hep_ite : edgePair u v = (nsMergeLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).1 := by
              dsimp only [edgePair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            have hmp_ite : outMissPair u v = (nsMergeLists dom (outMatch u v) (inMiss v u)
                (houtMatch_nd u v) (hinMiss_nd v u)).1 := by
              dsimp only [outMissPair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [congrArg Prod.snd hep_ite, congrArg Prod.snd hmp_ite,
              ← (nsMergeLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).2.2.2 ι x,
              ← (nsMergeLists dom (outMatch u v) (inMiss v u)
                (houtMatch_nd u v) (hinMiss_nd v u)).2.2.2 ι x,
              ← congrArg Prod.fst hep_ite, ← congrArg Prod.fst hmp_ite]
            simp only [pathPoly, spOne_evalHom, hpartIn v,
              ite_eq_right_iff.mpr (fun h => absurd h hvu)]
            ring
        have hsumV : sumV.evalHom ι x =
            ((List.finRange (m + 1)).map fun v =>
              if v = u then 0 else sumListPathPoly dom (outMatch u v) ι x).sum -
              (sumListPathPoly dom (outLeaves u) ι x +
                sumListPathPoly dom ((List.finRange (m + 1)).flatMap fun v => (outMissPair u v).1) ι x) := by
          dsimp only [sumV]
          rw [NSAlgComb.evalHom_sumList, List.map_map]
          have hcg : ((List.finRange (m + 1)).map fun v => (perV v).evalHom ι x).sum =
              ((List.finRange (m + 1)).map fun v =>
                (if v = u then 0 else sumListPathPoly dom (outMatch u v) ι x) -
                  (sumListPathPoly dom (edgePair u v).1 ι x +
                    sumListPathPoly dom (outMissPair u v).1 ι x)).sum := by
            congr 1; apply List.map_congr_left; intro v hv; exact hperV v hv
          change ((List.finRange (m + 1)).map fun v => (perV v).evalHom ι x).sum = _
          rw [hcg, evalHom_list_map_sub, evalHom_list_map_add]
          simp only [sumListPathPoly, outLeaves, evalHom_list_sum_flatMap]
        have htot := sum_finRange_filter_eq_sum_ring (outAll u)
          (fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x) u
        have hout_eq : ((partialLeaves dom.ansList (outTree u) []).map fun lf =>
              SparsePoly.evalHom ι (pathPoly dom lf.1) x).sum =
            ((List.finRange (m + 1)).map fun v =>
              if v = u then 0 else sumListPathPoly dom (outMatch u v) ι x).sum +
              sumListPathPoly dom (notOutBase u) ι x := by
          dsimp only [outMatch, notOutBase, sumListPathPoly, outAll] at htot ⊢
          simp only [List.map_map] at htot ⊢; exact htot
        rw [NSAlgComb.evalHom_add, ← hpOut, hsumV, sumListPathPoly_append, hout_eq]
        abel⟩
  have hinPart : ∀ v : Fin (m + 1),
      Σ' c : NSAlgComb R axioms, c.degBound (2 * qd + dom.degMul) ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          1 - (sumListPathPoly dom (inLeaves v) ι x + sumListPathPoly dom (notInLeaves v) ι x) =
            c.evalHom ι x := fun v =>
    let pIn := dtPartitionComb dom (inTree v) (r.queryDepth ((true, v) : (endOfLineProblem m).Q)) []
    let perU (u : Fin (m + 1)) : NSAlgComb R axioms :=
      if _huv : u = v then NSAlgComb.zero R axioms
      else
        let pOut := dtPartitionComb dom (outTree u) (r.queryDepth ((false, u) : (endOfLineProblem m).Q)) []
        let m1 := nsMulPathListWithComb dom (inMatch v u) pOut.1
        NSAlgComb.add m1.1 (NSAlgComb.add (edgePair u v).2 (inMissPair u v).2)
    let sumU := NSAlgComb.sumList axioms ((List.finRange (m + 1)).map perU)
    ⟨NSAlgComb.add pIn.1 sumU,
      by
        refine NSAlgComb.degBound_add (NSAlgComb.degBound_mono (by simp; omega) pIn.2.1) ?_
        refine NSAlgComb.degBound_sumList axioms fun c hc => ?_
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hc
        dsimp only [perU]; split_ifs with huv
        · exact NSAlgComb.degBound_zero _ _
        · refine NSAlgComb.degBound_add
            (NSAlgComb.degBound_mono (by omega) ((nsMulPathListWithComb dom _ _).2.1 qd (qd + dom.degMul)
              (hinMatch_len v u) (NSAlgComb.degBound_mono (by simp)
                (dtPartitionComb dom (outTree u) (r.queryDepth ((false, u) : (endOfLineProblem m).Q)) []).2.1)))
            (NSAlgComb.degBound_add ?_ ?_)
          · have hml := (nsMergeLists dom (outMatch u v) (inMatch v u)
              (houtMatch_nd u v) (hinMatch_nd v u)).2.2.1 (2 * qd + dom.degMul)
              fun a ha b hb => by have := houtMatch_len u v a ha; have := hinMatch_len v u b hb; omega
            dsimp only [edgePair]; rw [ite_eq_right_iff.mpr fun h => absurd h huv]; exact hml
          · have hml := (nsMergeLists dom (inMatch v u) (outMiss u v)
              (hinMatch_nd v u) (houtMiss_nd u v)).2.2.1 (2 * qd + dom.degMul)
              fun a ha b hb => by have := hinMatch_len v u a ha; have := houtMiss_len u v b hb; omega
            dsimp only [inMissPair]; rw [ite_eq_right_iff.mpr fun h => absurd h huv]; exact hml,
      fun ι x => by
        have hpIn := pIn.2.2 ι x
        simp only [pathPoly, spOne_evalHom] at hpIn
        have hpartOut : ∀ u : Fin (m + 1),
            ((partialLeaves dom.ansList (outTree u) []).map fun lf =>
              SparsePoly.evalHom ι (pathPoly dom lf.1) x).sum =
              sumListPathPoly dom (outMatch u v) ι x + sumListPathPoly dom (outMiss u v) ι x := by
          intro u; exact (evalHom_filter_partition (outAll u) (fun lf => decide (lf.2 = some v))
            (fun lf => SparsePoly.evalHom ι (pathPoly dom lf.1) x)).symm.trans (by
              simp only [outMatch, outMiss, sumListPathPoly, outAll, List.map_map]; rfl)
        have hperU : ∀ u ∈ List.finRange (m + 1), (perU u).evalHom ι x =
            (if u = v then 0 else sumListPathPoly dom (inMatch v u) ι x) -
              (sumListPathPoly dom (edgePair u v).1 ι x +
                sumListPathPoly dom (inMissPair u v).1 ι x) := by
          intro u _; dsimp only [perU]; by_cases huv : u = v
          · subst huv; simp [edgePair, inMissPair, sumListPathPoly]
          · rw [dite_eq_right_iff.mpr fun h => absurd h huv, NSAlgComb.evalHom_add, NSAlgComb.evalHom_add,
              ← (nsMulPathListWithComb dom _ _).2.2 ι x,
              ← (dtPartitionComb dom (outTree u) (r.queryDepth ((false, u) : (endOfLineProblem m).Q)) []).2.2 ι x]
            have hep_ite : edgePair u v = (nsMergeLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).1 := by
              dsimp only [edgePair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            have hmp_ite : inMissPair u v = (nsMergeLists dom (inMatch v u) (outMiss u v)
                (hinMatch_nd v u) (houtMiss_nd u v)).1 := by
              dsimp only [inMissPair]; exact ite_eq_right_iff.mpr fun h => absurd h huv
            rw [congrArg Prod.snd hep_ite, congrArg Prod.snd hmp_ite,
              ← (nsMergeLists dom (outMatch u v) (inMatch v u)
                (houtMatch_nd u v) (hinMatch_nd v u)).2.2.2 ι x,
              ← (nsMergeLists dom (inMatch v u) (outMiss u v)
                (hinMatch_nd v u) (houtMiss_nd u v)).2.2.2 ι x,
              ← congrArg Prod.fst hep_ite, ← congrArg Prod.fst hmp_ite]
            simp only [pathPoly, spOne_evalHom, hpartOut u,
              ite_eq_right_iff.mpr (fun h => absurd h huv)]
            ring
        have hsumU : sumU.evalHom ι x =
            ((List.finRange (m + 1)).map fun u =>
              if u = v then 0 else sumListPathPoly dom (inMatch v u) ι x).sum -
              (sumListPathPoly dom (inLeaves v) ι x +
                sumListPathPoly dom ((List.finRange (m + 1)).flatMap fun u => (inMissPair u v).1) ι x) := by
          dsimp only [sumU]
          rw [NSAlgComb.evalHom_sumList, List.map_map]
          have hcg : ((List.finRange (m + 1)).map fun u => (perU u).evalHom ι x).sum =
              ((List.finRange (m + 1)).map fun u =>
                (if u = v then 0 else sumListPathPoly dom (inMatch v u) ι x) -
                  (sumListPathPoly dom (edgePair u v).1 ι x +
                    sumListPathPoly dom (inMissPair u v).1 ι x)).sum := by
            congr 1; apply List.map_congr_left; intro u hu; exact hperU u hu
          change ((List.finRange (m + 1)).map fun u => (perU u).evalHom ι x).sum = _
          rw [hcg, evalHom_list_map_sub, evalHom_list_map_add]
          simp only [sumListPathPoly, inLeaves, evalHom_list_sum_flatMap]
        have htot := sum_finRange_filter_eq_sum_ring (inAll v)
          (fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x) v
        have hin_eq : ((partialLeaves dom.ansList (inTree v) []).map fun lf =>
              SparsePoly.evalHom ι (pathPoly dom lf.1) x).sum =
            ((List.finRange (m + 1)).map fun u =>
              if u = v then 0 else sumListPathPoly dom (inMatch v u) ι x).sum +
              sumListPathPoly dom (notInBase v) ι x := by
          dsimp only [inMatch, notInBase, sumListPathPoly, inAll] at htot ⊢
          simp only [List.map_map] at htot ⊢; exact htot
        rw [NSAlgComb.evalHom_add, ← hpIn, hsumU, sumListPathPoly_append, hin_eq]
        abel⟩
  let degTotal := 4 * qd + sd + dom.degMul
  let killAll (s : Fin (m + 1)) (ls : List (List (P.Q × P.Ans)))
      (hspec : ∀ ρ ∈ ls, NodupKeys ρ ∧ ρ.length ≤ 4 * qd ∧
        ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
          (endOfLineProblem m).Verify (fun q₂ => (r.queryMap q₂).eval f) s) :=
    foldCombMap (B := degTotal)
      (fun ρ => NodupKeys ρ ∧ ρ.length ≤ 4 * qd ∧
        ∀ f : P.Q → P.Ans, (∀ p ∈ ρ, f p.1 = p.2) →
          (endOfLineProblem m).Verify (fun q₂ => (r.queryMap q₂).eval f) s)
      (fun ρ {_} _ ι x => SparsePoly.evalHom ι (pathPoly dom ρ) x)
      (fun ρ hρ =>
        let sk := simPathKillsComb dom r ρ hρ.1 s hρ.2.2
        ⟨sk.1, NSAlgComb.degBound_mono (by have := hρ.2.1; dsimp only [degTotal]; omega) sk.2.1, sk.2.2⟩)
      ls hspec
  let killNotOut0 := killAll 0 (notOutLeaves 0) fun ρ hρ =>
    ⟨hnotOutLeaves_nd 0 ρ hρ, by have := hnotOutLeaves_len 0 ρ hρ; omega, fun f hf => by
      let x₀ : Bool × Fin (m + 1) → Option (Fin (m + 1)) := fun q₂ => (r.queryMap q₂).eval f
      have hno : lineHasOut x₀ 0 = false := hnotOutSound hρ f hf
      change endOfLineVerify x₀ 0 = true
      rw [endOfLineVerify, ite_eq_left_iff.mpr fun h => absurd rfl h, hno]
      simp⟩
  let killIn0 := killAll 0 (inLeaves 0) fun ρ hρ =>
    ⟨hinLeaves_nd 0 ρ hρ, by have := hinLeaves_len 0 ρ hρ; omega, fun f hf => by
      obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp hρ
      have hu0 : u ≠ 0 := fun h => by subst h; simp [edgePair] at hu
      let x₀ : Bool × Fin (m + 1) → Option (Fin (m + 1)) := fun q₂ => (r.queryMap q₂).eval f
      have hin0 : lineHasIn x₀ 0 = true :=
        (lineHasIn_iff x₀ 0).mpr ⟨u, houtSound hu0 hu f hf⟩
      change endOfLineVerify x₀ 0 = true
      rw [endOfLineVerify, ite_eq_left_iff.mpr fun h => absurd rfl h, hin0]; rfl⟩
  let perVComb (v : Fin (m + 1)) :
      Σ' c : NSAlgComb R axioms, c.degBound degTotal ∧
        ∀ {S : Type} [CommRing S] (ι : R →+* S) (x : Fin V → S),
          (if v = 0 then (0 : S)
           else sumListPathPoly dom (inLeaves v) ι x - sumListPathPoly dom (outLeaves v) ι x) =
            c.evalHom ι x :=
    if hv0 : v = 0 then
      ⟨NSAlgComb.zero R axioms, NSAlgComb.degBound_zero axioms degTotal,
        fun ι x => by simp [hv0]⟩
    else
      let kni := killAll v (outNotInPair v).1.1 fun σ hσ => by
        obtain ⟨hndσ, a, ha, b, hb, _, hpa, hpb⟩ := (outNotInPair v).2.1 σ hσ
        refine ⟨hndσ, ?_, fun f hf => ?_⟩
        · have := houtLeaves_len v a ha; have := hnotInLeaves_len v b hb
          have := (outNotInPair v).2.1 σ hσ
          omega
        · obtain ⟨w, _, hw⟩ := List.mem_flatMap.mp ha
          have hvw : v ≠ w := fun h => by subst h; simp [edgePair] at hw
          let x₀ : Bool × Fin (m + 1) → Option (Fin (m + 1)) := fun q₂ => (r.queryMap q₂).eval f
          have h1 : lineHasOut x₀ v = true :=
            (lineHasOut_iff x₀ v).mpr ⟨w, houtSound hvw hw f fun p hp => hf p (hpa p hp)⟩
          have h2 : lineHasIn x₀ v = false := hnotInSound hb f fun p hp => hf p (hpb p hp)
          change endOfLineVerify x₀ v = true
          rw [endOfLineVerify, ite_eq_right_iff.mpr fun h => absurd h hv0, h1, h2]; rfl
      let kno := killAll v (inNotOutPair v).1.1 fun σ hσ => by
        obtain ⟨hndσ, a, ha, b, hb, _, hpa, hpb⟩ := (inNotOutPair v).2.1 σ hσ
        refine ⟨hndσ, ?_, fun f hf => ?_⟩
        · have := hinLeaves_len v a ha; have := hnotOutLeaves_len v b hb
          have := (inNotOutPair v).2.1 σ hσ
          omega
        · obtain ⟨u, _, hu⟩ := List.mem_flatMap.mp ha
          have huv : u ≠ v := fun h => by subst h; simp [edgePair] at hu
          let x₀ : Bool × Fin (m + 1) → Option (Fin (m + 1)) := fun q₂ => (r.queryMap q₂).eval f
          have h1 : lineHasIn x₀ v = true :=
            (lineHasIn_iff x₀ v).mpr ⟨u, houtSound huv hu f fun p hp => hf p (hpa p hp)⟩
          have h2 : lineHasOut x₀ v = false := hnotOutSound hb f fun p hp => hf p (hpb p hp)
          change endOfLineVerify x₀ v = true
          rw [endOfLineVerify, ite_eq_right_iff.mpr fun h => absurd h hv0, h1, h2]; rfl
      let mIn := nsMulPathListWithComb dom (inLeaves v) (houtPart v).1
      let mOut := nsMulPathListWithComb dom (outLeaves v) (hinPart v).1
      let comb := NSAlgComb.add
        (NSAlgComb.sub mIn.1 mOut.1)
        (NSAlgComb.sub (NSAlgComb.add kno.1 (inNotOutPair v).1.2)
          (NSAlgComb.add kni.1 (outNotInPair v).1.2))
      have hdegComb : comb.degBound degTotal :=
        NSAlgComb.degBound_add
          (NSAlgComb.degBound_sub
            (NSAlgComb.degBound_mono (by dsimp only [degTotal]; omega)
              (mIn.2.1 (2 * qd) (2 * qd + dom.degMul) (hinLeaves_len v) (houtPart v).2.1))
            (NSAlgComb.degBound_mono (by dsimp only [degTotal]; omega)
              (mOut.2.1 (2 * qd) (2 * qd + dom.degMul) (houtLeaves_len v) (hinPart v).2.1)))
          (NSAlgComb.degBound_sub
            (NSAlgComb.degBound_add kno.2.1
              ((inNotOutPair v).2.2.1 degTotal fun a ha b hb => by
                have := hinLeaves_len v a ha; have := hnotOutLeaves_len v b hb; dsimp only [degTotal]; omega))
            (NSAlgComb.degBound_add kni.2.1
              ((outNotInPair v).2.2.1 degTotal fun a ha b hb => by
                have := houtLeaves_len v a ha; have := hnotInLeaves_len v b hb; dsimp only [degTotal]; omega)))
      ⟨comb, hdegComb, fun ι x => by
        simp only [hv0, ↓reduceIte, comb, NSAlgComb.evalHom_add, NSAlgComb.evalHom_sub]
        rw [← mIn.2.2 ι x, ← mOut.2.2 ι x, ← (houtPart v).2.2 ι x, ← (hinPart v).2.2 ι x]
        have hki := kni.2.2 ι x; have hko := kno.2.2 ι x
        dsimp only [sumListPathPoly] at hki hko
        rw [← hki, ← hko, ← (outNotInPair v).2.2.2 ι x, ← (inNotOutPair v).2.2.2 ι x]
        dsimp only [sumListPathPoly]
        ring⟩
  let sumAllV := foldCombMap (B := degTotal)
    (fun (_ : Fin (m + 1)) => True)
    (fun v {_} _ ι x =>
      if v = 0 then 0
      else sumListPathPoly dom (inLeaves v) ι x - sumListPathPoly dom (outLeaves v) ι x)
    (fun v _ => perVComb v)
    (List.finRange (m + 1)) (fun _ _ => trivial)
  let base0 := NSAlgComb.add (NSAlgComb.add (houtPart 0).1 killNotOut0.1) killIn0.1
  -- Wait: note `1 = (1 - (out0 + notOut0)) + notOut0 + (out0 - in0) + in0`:
  -- Wait! At 0 we have `1 = (1 - out0 - notOut0) + notOut0 + in0 + (out0 - in0)`!
  -- Summing `(in_v - out_v)` over `v ≠ 0` gives `-(out0 - in0)` because `∑ out = ∑ in`!
  -- So `total := (1 - out0 - notOut0) + notOut0 + in0 + sum_{v ≠ 0} (in_v - out_v) = 1`!
  let total : NSAlgComb R axioms := NSAlgComb.add base0 sumAllV.1
  have hdegTotal : total.degBound degTotal :=
    NSAlgComb.degBound_add
      (NSAlgComb.degBound_add
        (NSAlgComb.degBound_add (NSAlgComb.degBound_mono (by dsimp only [degTotal]; omega) (houtPart 0).2.1)
          killNotOut0.2.1)
        killIn0.2.1)
      sumAllV.2.1
  refine NSAlgComb.toNSProof total hdegTotal fun {S} _ ι x => ?_
  have hswap : ((List.finRange (m + 1)).map fun u => sumListPathPoly dom (outLeaves u) ι x).sum =
      ((List.finRange (m + 1)).map fun v => sumListPathPoly dom (inLeaves v) ι x).sum := by
    have h1 : ((List.finRange (m + 1)).map fun u => sumListPathPoly dom (outLeaves u) ι x).sum =
        ((List.finRange (m + 1)).map fun u =>
          ((List.finRange (m + 1)).map fun v => sumListPathPoly dom (edgePair u v).1 ι x).sum).sum := by
      congr 1; apply List.map_congr_left; intro u _
      simp only [sumListPathPoly, outLeaves, evalHom_list_sum_flatMap]
    have h2 : ((List.finRange (m + 1)).map fun v => sumListPathPoly dom (inLeaves v) ι x).sum =
        ((List.finRange (m + 1)).map fun v =>
          ((List.finRange (m + 1)).map fun u => sumListPathPoly dom (edgePair u v).1 ι x).sum).sum := by
      congr 1; apply List.map_congr_left; intro v _
      simp only [sumListPathPoly, inLeaves, evalHom_list_sum_flatMap]
    rw [h1, h2, evalHom_list_sum_swap]
  have hsplit := list_sum_erase_zero_fin_ring (List.finRange (m + 1)) (List.nodup_finRange _)
    (List.mem_finRange 0)
    (fun v => sumListPathPoly dom (inLeaves v) ι x - sumListPathPoly dom (outLeaves v) ι x)
  rw [evalHom_list_map_sub, hswap, sub_self] at hsplit
  have hp0 := (houtPart 0).2.2 ι x
  have hno0 := killNotOut0.2.2 ι x
  have hi0 := killIn0.2.2 ι x
  have hsV := sumAllV.2.2 ι x
  dsimp only [total, base0]
  rw [NSAlgComb.evalHom_add, NSAlgComb.evalHom_add, NSAlgComb.evalHom_add]
  dsimp only [sumListPathPoly] at hp0 hsV ⊢
  rw [← hp0, ← hno0, ← hi0, ← hsV]
  have hsum0 : ((List.finRange (m + 1)).map fun v => if v = 0 then (0 : S)
      else sumListPathPoly dom (inLeaves v) ι x - sumListPathPoly dom (outLeaves v) ι x).sum +
      (sumListPathPoly dom (inLeaves 0) ι x - sumListPathPoly dom (outLeaves 0) ι x) = 0 := hsplit
  dsimp only [sumListPathPoly] at hsum0
  calc (1 - (((outLeaves 0).map fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x).sum +
          ((notOutLeaves 0).map fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x).sum) +
        ((notOutLeaves 0).map fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x).sum +
        ((inLeaves 0).map fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x).sum) +
      ((List.finRange (m + 1)).map fun v => if v = 0 then (0 : S)
        else ((inLeaves v).map fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x).sum -
          ((outLeaves v).map fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x).sum).sum
      = 1 + (((List.finRange (m + 1)).map fun v => if v = 0 then (0 : S)
          else ((inLeaves v).map fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x).sum -
            ((outLeaves v).map fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x).sum).sum +
        (((inLeaves 0).map fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x).sum -
          ((outLeaves 0).map fun ρ => SparsePoly.evalHom ι (pathPoly dom ρ) x).sum)) := by ring
    _ = 1 + 0 := by rw [hsum0]
    _ = 1 := add_zero 1

/-! ### `SinkOfLine` (`PPADS`) Nullstellensatz Domain & `Ω(n)` `NS_ℚ` Lower Bound -/

/-- Total number of `SparsePoly ℚ` variables encoding `(q, a)` answers for `sinkOfLineProblem n`.
Query `(b, u)` with answer `none` or `some v` maps to `Fin (2 * (n + 1) * (n + 2))`. -/
def sinkLineVarCount (n : Nat) : Nat := 2 * (n + 1) * (n + 2)

/-- Variable index for `q : Bool × Fin (n + 1)` and `a : Option (Fin (n + 1))`. -/
def sinkLineVar (n : Nat) (q : Bool × Fin (n + 1)) (a : Option (Fin (n + 1))) :
    Fin (sinkLineVarCount n) :=
  let qb : Nat := if q.1 then n + 1 else 0
  let qIdx : Nat := qb + q.2.val
  let aIdx : Nat := match a with | none => 0 | some v => v.val + 1
  ⟨qIdx * (n + 2) + aIdx, by
    have hq2 := q.2.isLt
    have hqIdx : qIdx < 2 * (n + 1) := by dsimp only [qIdx, qb]; split_ifs <;> omega
    have haIdx : aIdx < n + 2 := by
      dsimp only [aIdx]
      cases a with
      | none => exact Nat.zero_lt_succ _
      | some v => exact Nat.add_lt_add_right v.isLt 1
    dsimp only [sinkLineVarCount]
    nlinarith⟩

/-- Injectivity of `sinkLineVar n`. -/
theorem sinkLineVar_inj (n : Nat) :
    Function.Injective (fun p : (Bool × Fin (n + 1)) × Option (Fin (n + 1)) =>
      sinkLineVar n p.1 p.2) := by
  rintro ⟨⟨b₁, u₁⟩, a₁⟩ ⟨⟨b₂, u₂⟩, a₂⟩ h
  have hv := congrArg Fin.val h
  clear h
  dsimp only [sinkLineVar] at hv
  let q1 := (if b₁ then n + 1 else 0) + u₁.val
  let q2 := (if b₂ then n + 1 else 0) + u₂.val
  let r1 := match a₁ with | none => 0 | some v => v.val + 1
  let r2 := match a₂ with | none => 0 | some v => v.val + 1
  have hr1 : r1 < n + 2 := by
    dsimp only [r1]; cases a₁ with | none => exact Nat.zero_lt_succ _ | some v => exact Nat.add_lt_add_right v.isLt 1
  have hr2 : r2 < n + 2 := by
    dsimp only [r2]; cases a₂ with | none => exact Nat.zero_lt_succ _ | some v => exact Nat.add_lt_add_right v.isLt 1
  have hdiv : q1 = q2 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm : (q1 + 1) * (n + 2) ≤ q2 * (n + 2) := Nat.mul_le_mul_right (n + 2) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      have h1 : q1 * (n + 2) + r1 < q1 * (n + 2) + (n + 2) := Nat.add_lt_add_left hr1 _
      have h2 : q2 * (n + 2) ≤ q2 * (n + 2) + r2 := Nat.le_add_right _ _
      change q1 * (n + 2) + r1 = q2 * (n + 2) + r2 at hv
      omega
    · have hm : (q2 + 1) * (n + 2) ≤ q1 * (n + 2) := Nat.mul_le_mul_right (n + 2) (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hm
      have h1 : q2 * (n + 2) + r2 < q2 * (n + 2) + (n + 2) := Nat.add_lt_add_left hr2 _
      have h2 : q1 * (n + 2) ≤ q1 * (n + 2) + r1 := Nat.le_add_right _ _
      change q1 * (n + 2) + r1 = q2 * (n + 2) + r2 at hv
      omega
  have hmod : r1 = r2 := by
    change q1 * (n + 2) + r1 = q2 * (n + 2) + r2 at hv
    rw [hdiv] at hv
    exact Nat.add_left_cancel hv
  have hb : b₁ = b₂ := by
    have hu1 := u₁.isLt; have hu2 := u₂.isLt
    dsimp only [q1, q2] at hdiv
    cases b₁ <;> cases b₂ <;> simp at hdiv ⊢ <;> omega
  have hu : u₁ = u₂ := Fin.ext (by
    dsimp only [q1, q2] at hdiv; subst hb; cases b₁ <;> simp at hdiv <;> omega)
  have ha : a₁ = a₂ := by
    dsimp only [r1, r2] at hmod
    cases a₁ <;> cases a₂ <;> simp at hmod ⊢
    exact Fin.ext (by omega)
  cases hb; cases hu; cases ha; rfl

private def sinkLinePartitionCircuit (n : Nat) (q : Bool × Fin (n + 1)) :
    AlgCircuit ℚ (sinkLineVarCount n) :=
  let ansList : List (Option (Fin (n + 1))) := none :: (List.finRange (n + 1)).map some
  sparsePolyToCircuit (spAdd (spOne ℚ)
    (spNeg (ansList.foldr (fun a acc => spAdd (spVar ℚ (sinkLineVar n q a)) acc) [])))

private def sinkLineConflictCircuit (n : Nat) (p₁ p₂ : (Bool × Fin (n + 1)) × Option (Fin (n + 1))) :
    AlgCircuit ℚ (sinkLineVarCount n) :=
  AlgCircuit.boolAndVars ℚ (sinkLineVar n p₁.1 p₁.2) (sinkLineVar n p₂.1 p₂.2)

private theorem sinkLineConflictCircuit_evalHom {n : Nat} {S : Type} [CommRing S]
    (ι : ℚ →+* S) (p₁ p₂ : (Bool × Fin (n + 1)) × Option (Fin (n + 1)))
    (x : Fin (sinkLineVarCount n) → S) :
    (sinkLineConflictCircuit n p₁ p₂).evalHom ι x =
      x (sinkLineVar n p₁.1 p₁.2) * x (sinkLineVar n p₂.1 p₂.2) := by
  dsimp only [sinkLineConflictCircuit, AlgCircuit.boolAndVars, AlgCircuit.evalHom,
    evalAlgGates, evalAlgGate]
  simp

private theorem totalDegree_sinkLineConflictCircuit_le_two (n : Nat)
    (p₁ p₂ : (Bool × Fin (n + 1)) × Option (Fin (n + 1))) :
    (sinkLineConflictCircuit n p₁ p₂).toMvPoly.totalDegree ≤ 2 := by
  unfold AlgCircuit.toMvPoly
  rw [sinkLineConflictCircuit_evalHom]
  exact le_trans (MvPolynomial.totalDegree_mul _ _)
    (by have := totalDegree_X_le_one (R := ℚ) (sinkLineVar n p₁.1 p₁.2)
        have := totalDegree_X_le_one (R := ℚ) (sinkLineVar n p₂.1 p₂.2); omega)

/-- Exhaustive finite list of all `Ans = Option (Fin (n + 1))` values for `sinkOfLineProblem n`. -/
def sinkLineAnsList (n : Nat) : List (Option (Fin (n + 1))) :=
  none :: (List.finRange (n + 1)).map some

/-- Completeness of `sinkLineAnsList n`. -/
theorem sinkLineAnsList_complete (n : Nat) (a : Option (Fin (n + 1))) :
    a ∈ sinkLineAnsList n := by
  cases a with
  | none => exact List.mem_cons_self
  | some v => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩)

/-- Canonical `ℚ`-polynomial axiom system encoding `SinkOfLine` (`PPADS`) with self-loops allowed
as isolated vertices for `v ≠ 0` and `(false, u) ∈ {some w | w ≠ 0}`, `(true, 0) = none`. -/
def sinkLineNSAxioms (n : Nat) : List (AlgCircuit ℚ (sinkLineVarCount n)) :=
  let vList := List.finRange (n + 1)
  let qList := vList.map (fun u => (false, u)) ++ vList.map (fun v => (true, v))
  let ansL := sinkLineAnsList n
  -- 1. Unit zeroes: `(false, u) ≠ none`, `(false, u) ≠ some 0`, `(true, 0) ≠ some u`:
  let unitZeros : List (AlgCircuit ℚ (sinkLineVarCount n)) :=
    (vList.map fun u => AlgCircuit.var ℚ (sinkLineVar n (false, u) none)) ++
    (vList.map fun u => AlgCircuit.var ℚ (sinkLineVar n (false, u) (some 0))) ++
    (vList.map fun u => AlgCircuit.var ℚ (sinkLineVar n (true, 0) (some u)))
  -- 2. Partition equations `1 - ∑_a X_{q, a} = 0`:
  let parts : List (AlgCircuit ℚ (sinkLineVarCount n)) :=
    qList.map (sinkLinePartitionCircuit n)
  -- 3. Same-query conflicts `X_{q, a₁} * X_{q, a₂} = 0` (`a₁ ≠ a₂`):
  let sameQ : List (AlgCircuit ℚ (sinkLineVarCount n)) :=
    qList.flatMap fun q => ansL.flatMap fun a₁ =>
      (ansL.filter fun a₂ => decide (a₁ ≠ a₂)).map fun a₂ =>
        sinkLineConflictCircuit n (q, a₁) (q, a₂)
  -- 4. Edge/degree conflicts (`outdeg ≤ 1, indeg ≤ 1`, and `(false, u) = some v` vs `(true, v) ≠ some u`):
  let edgeAgree : List (AlgCircuit ℚ (sinkLineVarCount n)) :=
    vList.flatMap fun u => vList.flatMap fun v =>
      (ansL.filter fun b => decide (b ≠ some u)).map fun b =>
        sinkLineConflictCircuit n ((false, u), some v) ((true, v), b)
  let outInj : List (AlgCircuit ℚ (sinkLineVarCount n)) :=
    vList.flatMap fun u₁ => (vList.filter fun u₂ => decide (u₁ ≠ u₂)).flatMap fun u₂ =>
      vList.map fun v =>
        sinkLineConflictCircuit n ((false, u₁), some v) ((false, u₂), some v)
  let inInj : List (AlgCircuit ℚ (sinkLineVarCount n)) :=
    vList.flatMap fun v₁ => (vList.filter fun v₂ => decide (v₁ ≠ v₂)).flatMap fun v₂ =>
      vList.map fun u =>
        sinkLineConflictCircuit n ((true, v₁), some u) ((true, v₂), some u)
  unitZeros ++ parts ++ sameQ ++ edgeAgree ++ outInj ++ inInj

private noncomputable def findAxiomIdx {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    {C : AlgCircuit R n} (hC : C ∈ axioms) : Fin axioms.length :=
  ⟨Classical.choose (List.mem_iff_getElem.mp hC),
    (Classical.choose_spec (List.mem_iff_getElem.mp hC)).1⟩

private theorem findAxiomIdx_spec {R : Type} {n : Nat} {axioms : List (AlgCircuit R n)}
    {C : AlgCircuit R n} (hC : C ∈ axioms) :
    (axioms[(findAxiomIdx hC).val]'(findAxiomIdx hC).isLt) = C :=
  (Classical.choose_spec (List.mem_iff_getElem.mp hC)).2

private theorem sinkLineUnitZero_mem_none (n : Nat) (u : Fin (n + 1)) :
    AlgCircuit.var ℚ (sinkLineVar n (false, u) none) ∈ sinkLineNSAxioms n := by
  simp [sinkLineNSAxioms, List.mem_finRange]

private theorem sinkLineUnitZero_mem_zero (n : Nat) (u : Fin (n + 1)) :
    AlgCircuit.var ℚ (sinkLineVar n (false, u) (some 0)) ∈ sinkLineNSAxioms n := by
  simp [sinkLineNSAxioms, List.mem_finRange]

private theorem sinkLineUnitZero_mem_true0 (n : Nat) (u : Fin (n + 1)) :
    AlgCircuit.var ℚ (sinkLineVar n (true, 0) (some u)) ∈ sinkLineNSAxioms n := by
  simp [sinkLineNSAxioms, List.mem_finRange]

private theorem sinkLinePart_mem (n : Nat) (q : Bool × Fin (n + 1)) :
    sinkLinePartitionCircuit n q ∈ sinkLineNSAxioms n := by
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inr ?_)
  refine List.mem_map.mpr ⟨q, ?_, rfl⟩
  cases q with
  | mk b u =>
    cases b <;> [exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩));
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))]

private theorem sinkLineSameQ_mem (n : Nat) (q : Bool × Fin (n + 1))
    {a₁ a₂ : Option (Fin (n + 1))} (hne : a₁ ≠ a₂) :
    sinkLineConflictCircuit n (q, a₁) (q, a₂) ∈ sinkLineNSAxioms n := by
  have hq : q ∈ (List.finRange (n + 1)).map (fun u => (false, u)) ++
      (List.finRange (n + 1)).map (fun v => (true, v)) := by
    cases q with
    | mk b u =>
      cases b <;> [exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩));
        exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩))]
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inr ?_)
  refine List.mem_flatMap.mpr ⟨q, hq, List.mem_flatMap.mpr ⟨a₁, sinkLineAnsList_complete n a₁,
    List.mem_map.mpr ⟨a₂, List.mem_filter.mpr ⟨sinkLineAnsList_complete n a₂, decide_eq_true hne⟩, rfl⟩⟩⟩

private theorem sinkLineEdgeAgree_mem (n : Nat) (u v : Fin (n + 1))
    {b : Option (Fin (n + 1))} (hne : b ≠ some u) :
    sinkLineConflictCircuit n ((false, u), some v) ((true, v), b) ∈ sinkLineNSAxioms n := by
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inr ?_)
  refine List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_flatMap.mpr ⟨v, List.mem_finRange v,
    List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨sinkLineAnsList_complete n b, decide_eq_true hne⟩, rfl⟩⟩⟩

private theorem sinkLineOutInj_mem (n : Nat) {u₁ u₂ : Fin (n + 1)} (hne : u₁ ≠ u₂)
    (v : Fin (n + 1)) :
    sinkLineConflictCircuit n ((false, u₁), some v) ((false, u₂), some v) ∈ sinkLineNSAxioms n := by
  refine List.mem_append.mpr (Or.inl ?_)
  refine List.mem_append.mpr (Or.inr ?_)
  refine List.mem_flatMap.mpr ⟨u₁, List.mem_finRange u₁,
    List.mem_flatMap.mpr ⟨u₂, List.mem_filter.mpr ⟨List.mem_finRange u₂, decide_eq_true hne⟩,
      List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩⟩

private theorem sinkLineInInj_mem (n : Nat) {v₁ v₂ : Fin (n + 1)} (hne : v₁ ≠ v₂)
    (u : Fin (n + 1)) :
    sinkLineConflictCircuit n ((true, v₁), some u) ((true, v₂), some u) ∈ sinkLineNSAxioms n := by
  refine List.mem_append.mpr (Or.inr ?_)
  refine List.mem_flatMap.mpr ⟨v₁, List.mem_finRange v₁,
    List.mem_flatMap.mpr ⟨v₂, List.mem_filter.mpr ⟨List.mem_finRange v₂, decide_eq_true hne⟩,
      List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩⟩⟩

private theorem evalHom_sinkLinePartitionCircuit {n : Nat} {S : Type} [CommRing S]
    (ι : ℚ →+* S) (q : Bool × Fin (n + 1)) (x : Fin (sinkLineVarCount n) → S) :
    (sinkLinePartitionCircuit n q).evalHom ι x =
      1 - ((sinkLineAnsList n).map fun a => x (sinkLineVar n q a)).sum := by
  dsimp only [sinkLinePartitionCircuit, sinkLineAnsList]
  rw [(sparsePolyToCircuit_spec _ _ _).1]
  simp only [spAdd_evalHom, spOne_evalHom, spNeg_evalHom]
  have hfold : ∀ (l : List (Option (Fin (n + 1)))),
      SparsePoly.evalHom ι (l.foldr (fun a acc => spAdd (spVar ℚ (sinkLineVar n q a)) acc) []) x =
        (l.map fun a => x (sinkLineVar n q a)).sum := by
    intro l
    induction l with
    | nil => simp [SparsePoly.evalHom]
    | cons a rest ih => simp [List.foldr_cons, spAdd_evalHom, spVar_evalHom, ih]
  rw [hfold]; ring

private theorem totalDegree_sinkLinePartitionCircuit_le_one (n : Nat) (q : Bool × Fin (n + 1)) :
    (sinkLinePartitionCircuit n q).toMvPoly.totalDegree ≤ 1 := by
  unfold AlgCircuit.toMvPoly
  dsimp only [sinkLinePartitionCircuit]
  rw [(sparsePolyToCircuit_spec _ _ _).1]
  refine le_trans (totalDegree_sparsePolyToMvPoly_le_spMaxDeg _) ?_
  refine le_trans (spMaxDeg_add_le _ _) (max_le (by simp) (le_trans (spMaxDeg_neg_le _) ?_))
  have hfold : ∀ (l : List (Option (Fin (n + 1)))),
      spMaxDeg (l.foldr (fun a acc => spAdd (spVar ℚ (sinkLineVar n q a)) acc) []) ≤ 1 := by
    intro l
    induction l with
    | nil => simp
    | cons a rest ih => exact le_trans (spMaxDeg_add_le _ _) (max_le (by simp) ih)
  exact hfold _

private theorem sinkLine_listFoldr_sum_evalHom {R S : Type} [CommRing R] [CommRing S]
    {V : Nat} (ι : R →+* S) (x : Fin V → S) (sp : List (SparsePoly R V)) :
    SparsePoly.evalHom ι (sp.foldr spAdd []) x = (sp.map fun p => SparsePoly.evalHom ι p x).sum := by
  induction sp with
  | nil => simp [SparsePoly.evalHom]
  | cons p rest ih => simp [List.foldr_cons, spAdd_evalHom, ih]

private def listSinkProdPoly {n : Nat}
    (ρ : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))) : SparsePoly ℚ (sinkLineVarCount n) :=
  ρ.foldr (fun p acc => spMul (spVar ℚ (sinkLineVar n p.1 p.2)) acc) (spOne ℚ)

private theorem spMaxDeg_listSinkProdPoly {n : Nat}
    (ρ : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))) :
    spMaxDeg (listSinkProdPoly ρ) ≤ ρ.length := by
  induction ρ with
  | nil => simp [listSinkProdPoly]
  | cons p rest ih =>
    let tail := listSinkProdPoly rest
    have hmul := spMaxDeg_mul_le (spVar ℚ (sinkLineVar n p.1 p.2)) tail
    have hv := spMaxDeg_var ℚ (sinkLineVar n p.1 p.2)
    have hrest : spMaxDeg tail ≤ rest.length := ih
    change spMaxDeg (spMul (spVar ℚ (sinkLineVar n p.1 p.2)) tail) ≤ rest.length + 1
    omega

private theorem evalHom_listSinkProdPoly {n : Nat} {S : Type} [CommRing S]
    (ι : ℚ →+* S) (ρ : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1))))
    (x : Fin (sinkLineVarCount n) → S) :
    SparsePoly.evalHom ι (listSinkProdPoly ρ) x =
      (ρ.map fun p => SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n p.1 p.2)) x).prod := by
  induction ρ with
  | nil => simp [listSinkProdPoly]
  | cons p rest ih =>
    dsimp only [listSinkProdPoly]
    rw [List.foldr_cons, spMul_evalHom, List.map_cons, List.prod_cons]
    exact congrArg (SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n p.1 p.2)) x * ·) ih

private def listEraseOneSink {n : Nat} (q : Bool × Fin (n + 1)) (a : Option (Fin (n + 1))) :
    ∀ (l : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))), (q, a) ∈ l →
      Σ' rem : SparsePoly ℚ (sinkLineVarCount n),
        spMaxDeg rem + 1 ≤ l.length ∧
        ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin (sinkLineVarCount n) → S),
          (l.map fun p => SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n p.1 p.2)) x).prod =
            SparsePoly.evalHom ι rem x * x (sinkLineVar n q a)
  | [], h => nomatch h
  | p :: rest, h =>
    if hEq : p = (q, a) then
      ⟨listSinkProdPoly rest,
        by have := spMaxDeg_listSinkProdPoly rest; simp only [List.length_cons]; omega,
        fun ι x => by
          rw [hEq, List.map_cons, List.prod_cons, evalHom_listSinkProdPoly, spVar_evalHom, mul_comm]⟩
    else
      let hrest : (q, a) ∈ rest := (List.mem_cons.mp h).resolve_left (Ne.symm hEq)
      let sub := listEraseOneSink q a rest hrest
      ⟨spMul (spVar ℚ (sinkLineVar n p.1 p.2)) sub.1,
        by
          have hm := spMaxDeg_mul_le (spVar ℚ (sinkLineVar n p.1 p.2)) sub.1
          simp only [spMaxDeg_var, List.length_cons] at hm ⊢
          have hs := sub.2.1; omega,
        fun ι x => by
          rw [List.map_cons, List.prod_cons, spMul_evalHom, sub.2.2 ι x, spVar_evalHom]; ring⟩

private def listEraseTwoSink {n : Nat}
    (p₁ p₂ : (Bool × Fin (n + 1)) × Option (Fin (n + 1))) (hne : p₁ ≠ p₂) :
    ∀ (l : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))), p₁ ∈ l → p₂ ∈ l →
      Σ' rem : SparsePoly ℚ (sinkLineVarCount n),
        spMaxDeg rem + 2 ≤ l.length ∧
        ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin (sinkLineVarCount n) → S),
          (l.map fun p => SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n p.1 p.2)) x).prod =
            SparsePoly.evalHom ι rem x *
              (x (sinkLineVar n p₁.1 p₁.2) * x (sinkLineVar n p₂.1 p₂.2))
  | [], h1, _ => nomatch h1
  | p₀ :: rest, h1, h2 =>
    if hEq1 : p₀ = p₁ then
      let h2_rest : p₂ ∈ rest := (List.mem_cons.mp h2).resolve_left (fun h => hne (hEq1.symm.trans h.symm))
      let sub := listEraseOneSink p₂.1 p₂.2 rest h2_rest
      ⟨sub.1,
        by have hs := sub.2.1; simp only [List.length_cons]; omega,
        fun ι x => by
          rw [hEq1, List.map_cons, List.prod_cons, sub.2.2 ι x, spVar_evalHom]; ring⟩
    else if hEq2 : p₀ = p₂ then
      let h1_rest : p₁ ∈ rest := (List.mem_cons.mp h1).resolve_left (Ne.symm hEq1)
      let sub := listEraseOneSink p₁.1 p₁.2 rest h1_rest
      ⟨sub.1,
        by have hs := sub.2.1; simp only [List.length_cons]; omega,
        fun ι x => by
          rw [hEq2, List.map_cons, List.prod_cons, sub.2.2 ι x, spVar_evalHom]; ring⟩
    else
      let h1_rest : p₁ ∈ rest := (List.mem_cons.mp h1).resolve_left (Ne.symm hEq1)
      let h2_rest : p₂ ∈ rest := (List.mem_cons.mp h2).resolve_left (Ne.symm hEq2)
      let sub := listEraseTwoSink p₁ p₂ hne rest h1_rest h2_rest
      ⟨spMul (spVar ℚ (sinkLineVar n p₀.1 p₀.2)) sub.1,
        by
          have hm := spMaxDeg_mul_le (spVar ℚ (sinkLineVar n p₀.1 p₀.2)) sub.1
          simp only [spMaxDeg_var, List.length_cons] at hm ⊢
          have hs := sub.2.1; omega,
        fun ι x => by
          rw [List.map_cons, List.prod_cons, spMul_evalHom, sub.2.2 ι x, spVar_evalHom]; ring⟩

private theorem sinkLine_find_mem_of_lookup_some {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} {v : β} (h : l.lookup k = some v) : (k, v) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    simp only [List.lookup_cons] at h
    by_cases hk : k = k'
    · subst hk; simp at h; rw [h]; exact List.mem_cons_self
    · have hbeq : (k == k') = false := beq_false_of_ne hk
      rw [hbeq] at h
      exact List.mem_cons_of_mem _ (ih h)

private theorem sinkLine_lookup_eq_some_of_mem {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} (hnd : NodupKeys l) {k : α} {v : β} (hmem : (k, v) ∈ l) :
    l.lookup k = some v := by
  induction l with
  | nil => cases hmem
  | cons p rest ih =>
    rcases p with ⟨k', v'⟩
    have hnd_rest : NodupKeys rest := (List.nodup_cons.mp hnd).2
    have hnk' : k' ∉ rest.map Prod.fst := (List.nodup_cons.mp hnd).1
    rcases List.mem_cons.mp hmem with hpair | hrest
    · cases hpair; simp
    · have hne : k ≠ k' := by
        intro heq; subst heq; exact hnk' (List.mem_map.mpr ⟨(k, v), hrest, rfl⟩)
      have hbf : (k == k') = false := beq_false_of_ne hne
      simp only [List.lookup_cons, hbf]
      exact ih hnd_rest hrest

private theorem sinkLine_not_mem_fst_of_lookup_none {α β : Type*} [BEq α] [LawfulBEq α]
    {l : List (α × β)} {k : α} (h : l.lookup k = none) :
    ∀ p ∈ l, p.1 ≠ k := by
  intro p hp
  induction l with
  | nil => cases hp
  | cons q rest ih =>
    rcases q with ⟨k', v'⟩
    simp only [List.lookup_cons] at h
    by_cases hk : k = k'
    · subst hk; simp at h
    · have hbeq : (k == k') = false := beq_false_of_ne hk
      rw [hbeq] at h
      rcases List.mem_cons.mp hp with rfl | hr
      · exact Ne.symm hk
      · exact ih h hr

private noncomputable def killUnitZero {n : Nat}
    (ρ : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1))))
    (p : (Bool × Fin (n + 1)) × Option (Fin (n + 1))) (hp : p ∈ ρ)
    (ax : AlgCircuit ℚ (sinkLineVarCount n)) (haxMem : ax ∈ sinkLineNSAxioms n)
    (haxSpec : ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin (sinkLineVarCount n) → S),
      ax.evalHom ι x = x (sinkLineVar n p.1 p.2))
    (hdegAx : ax.toMvPoly.totalDegree ≤ 1) :
    Σ' comb : NSAlgComb ℚ (sinkLineNSAxioms n),
      comb.degBound (ρ.length + 2) ∧
      ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin (sinkLineVarCount n) → S),
        (ρ.map fun r => SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n r.1 r.2)) x).prod =
          comb.evalHom ι x := by
  let er := listEraseOneSink p.1 p.2 ρ hp
  let comb := NSAlgComb.singleAx (sinkLineNSAxioms n) (findAxiomIdx haxMem) er.1
  refine ⟨comb, ?_, fun ι x => ?_⟩
  · have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n) (findAxiomIdx haxMem) er.1
    rw [findAxiomIdx_spec] at hd
    have her := er.2.1
    exact NSAlgComb.degBound_mono (by omega) hd
  · rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, haxSpec, er.2.2 ι x]

private noncomputable def killPair {n : Nat}
    (ρ : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1))))
    (p₁ p₂ : (Bool × Fin (n + 1)) × Option (Fin (n + 1))) (hne : p₁ ≠ p₂)
    (hp₁ : p₁ ∈ ρ) (hp₂ : p₂ ∈ ρ)
    (haxMem : sinkLineConflictCircuit n p₁ p₂ ∈ sinkLineNSAxioms n) :
    Σ' comb : NSAlgComb ℚ (sinkLineNSAxioms n),
      comb.degBound (ρ.length + 2) ∧
      ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin (sinkLineVarCount n) → S),
        (ρ.map fun r => SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n r.1 r.2)) x).prod =
          comb.evalHom ι x := by
  let er := listEraseTwoSink p₁ p₂ hne ρ hp₁ hp₂
  let comb := NSAlgComb.singleAx (sinkLineNSAxioms n) (findAxiomIdx haxMem) er.1
  refine ⟨comb, ?_, fun ι x => ?_⟩
  · have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n) (findAxiomIdx haxMem) er.1
    rw [findAxiomIdx_spec] at hd
    have hca := totalDegree_sinkLineConflictCircuit_le_two n p₁ p₂
    have her := er.2.1
    exact NSAlgComb.degBound_mono (by omega) hd
  · rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, sinkLineConflictCircuit_evalHom, er.2.2 ι x]

private theorem list_mul_map_sum {α S : Type*} [NonUnitalNonAssocSemiring S]
    (c : S) (xs : List α) (f : α → S) :
    c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
  induction xs with
  | nil => simp
  | cons a rest ih => simp [List.map_cons, List.sum_cons, mul_add, ih]

private noncomputable def killViaPartition {n : Nat}
    (ρ : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1))))
    (q : Bool × Fin (n + 1))
    (branch : ∀ a ∈ sinkLineAnsList n,
      Σ' comb : NSAlgComb ℚ (sinkLineNSAxioms n),
        comb.degBound (ρ.length + 2) ∧
        ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin (sinkLineVarCount n) → S),
          (ρ.map fun r => SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n r.1 r.2)) x).prod *
              x (sinkLineVar n q a) =
            comb.evalHom ι x) :
    Σ' comb : NSAlgComb ℚ (sinkLineNSAxioms n),
      comb.degBound (ρ.length + 2) ∧
      ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin (sinkLineVarCount n) → S),
        (ρ.map fun r => SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n r.1 r.2)) x).prod =
          comb.evalHom ι x := by
  let base := NSAlgComb.singleAx (sinkLineNSAxioms n) (findAxiomIdx (sinkLinePart_mem n q))
    (listSinkProdPoly ρ)
  have hbaseDeg : base.degBound (ρ.length + 2) := by
    have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n) (findAxiomIdx (sinkLinePart_mem n q))
      (listSinkProdPoly ρ)
    rw [findAxiomIdx_spec] at hd
    have hp := totalDegree_sinkLinePartitionCircuit_le_one n q
    have hr := spMaxDeg_listSinkProdPoly ρ
    exact NSAlgComb.degBound_mono (by omega) hd
  let sumBr := foldCombMap (B := ρ.length + 2)
    (fun a => a ∈ sinkLineAnsList n)
    (fun a {_} _ ι x =>
      (ρ.map fun r => SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n r.1 r.2)) x).prod *
        x (sinkLineVar n q a))
    branch (sinkLineAnsList n) (fun a ha => ha)
  refine ⟨NSAlgComb.add base sumBr.1, NSAlgComb.degBound_add hbaseDeg sumBr.2.1, fun ι x => ?_⟩
  rw [NSAlgComb.evalHom_add, NSAlgComb.evalHom_singleAx, findAxiomIdx_spec,
    evalHom_sinkLinePartitionCircuit, evalHom_listSinkProdPoly, ← sumBr.2.2 ι x]
  rw [← list_mul_map_sum _ (sinkLineAnsList n)]
  ring

private theorem totalDegree_algCircuitVar_le_one {n : Nat} (v : Fin (sinkLineVarCount n)) :
    (AlgCircuit.var ℚ v).toMvPoly.totalDegree ≤ 1 := by
  have hev : (AlgCircuit.var ℚ v).toMvPoly = MvPolynomial.X v := by
    unfold AlgCircuit.toMvPoly; simp
  rw [hev]
  exact totalDegree_X_le_one _

private def isSinkUnitZero {n : Nat}
    (p : (Bool × Fin (n + 1)) × Option (Fin (n + 1))) : Bool :=
  (!p.1.1 && (decide (p.2 = none) || decide (p.2 = some 0))) ||
  (p.1.1 && decide (p.1.2 = 0) && !decide (p.2 = none))

private noncomputable def killSinkUnitZeroBool {n : Nat}
    (ρ : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1))))
    (p : (Bool × Fin (n + 1)) × Option (Fin (n + 1)))
    (hp : p ∈ ρ) (huz : isSinkUnitZero p = true) :
    Σ' comb : NSAlgComb ℚ (sinkLineNSAxioms n),
      comb.degBound (ρ.length + 2) ∧
      ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin (sinkLineVarCount n) → S),
        (ρ.map fun r => SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n r.1 r.2)) x).prod =
          comb.evalHom ι x := by
  rcases p with ⟨⟨b, u⟩, a⟩
  cases b
  · cases a with
    | none =>
      exact killUnitZero ρ ((false, u), none) hp (AlgCircuit.var ℚ (sinkLineVar n (false, u) none))
        (sinkLineUnitZero_mem_none n u) (fun ι x => by simp)
        (totalDegree_algCircuitVar_le_one _)
    | some v =>
      have hv0 : v = 0 := by simpa [isSinkUnitZero] using huz
      subst hv0
      exact killUnitZero ρ ((false, u), some 0) hp
        (AlgCircuit.var ℚ (sinkLineVar n (false, u) (some 0)))
        (sinkLineUnitZero_mem_zero n u) (fun ι x => by simp)
        (totalDegree_algCircuitVar_le_one _)
  · have h0 := huz; simp [isSinkUnitZero] at h0
    have hu0 : u = 0 := h0.1
    subst hu0
    cases a with
    | none => exfalso; exact h0.2 rfl
    | some v =>
      exact killUnitZero ρ ((true, 0), some v) hp
        (AlgCircuit.var ℚ (sinkLineVar n (true, 0) (some v)))
        (sinkLineUnitZero_mem_true0 n v) (fun ι x => by simp)
        (totalDegree_algCircuitVar_le_one _)

private theorem eval_lookup_getD_of_nodupKeys {α β : Type*} [BEq α] [LawfulBEq α]
    (l : List (α × β)) (hnd : NodupKeys l) (d : β) {k : α} {v : β} (hm : (k, v) ∈ l) :
    (l.lookup k).getD d = v := by
  rw [sinkLine_lookup_eq_some_of_mem hnd hm]; rfl

private theorem ext_agree_override {α β : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (ρ : List (α × β)) (hnd : NodupKeys ρ) (k₁ k₂ : α) (v₁ v₂ d : β)
    (hk1 : ρ.lookup k₁ = none ∨ ρ.lookup k₁ = some v₁)
    (hk2 : ρ.lookup k₂ = none ∨ ρ.lookup k₂ = some v₂) :
    ∀ p ∈ ρ, (fun k => if k = k₁ then v₁ else if k = k₂ then v₂ else (ρ.lookup k).getD d) p.1 = p.2 := by
  intro ⟨k, v⟩ hm
  dsimp only
  have hl : ρ.lookup k = some v := sinkLine_lookup_eq_some_of_mem hnd hm
  split_ifs with h1 h2
  · subst h1; rcases hk1 with h | h <;> rw [h] at hl <;> cases hl; rfl
  · subst h2; rcases hk2 with h | h <;> rw [h] at hl <;> cases hl; rfl
  · rw [hl]; rfl

private theorem ext_agree_override3 {α β : Type*} [BEq α] [LawfulBEq α] [DecidableEq α]
    (ρ : List (α × β)) (hnd : NodupKeys ρ) (k₁ k₂ k₃ : α) (v₁ v₂ v₃ d : β)
    (hk1 : ρ.lookup k₁ = none ∨ ρ.lookup k₁ = some v₁)
    (hk2 : ρ.lookup k₂ = none ∨ ρ.lookup k₂ = some v₂)
    (hk3 : ρ.lookup k₃ = none ∨ ρ.lookup k₃ = some v₃) :
    ∀ p ∈ ρ, (fun k => if k = k₁ then v₁ else if k = k₂ then v₂
        else if k = k₃ then v₃ else (ρ.lookup k).getD d) p.1 = p.2 := by
  intro ⟨k, v⟩ hm
  dsimp only
  have hl : ρ.lookup k = some v := sinkLine_lookup_eq_some_of_mem hnd hm
  split_ifs with h1 h2 h3
  · subst h1; rcases hk1 with h | h <;> rw [h] at hl <;> cases hl; rfl
  · subst h2; rcases hk2 with h | h <;> rw [h] at hl <;> cases hl; rfl
  · subst h3; rcases hk3 with h | h <;> rw [h] at hl <;> cases hl; rfl
  · rw [hl]; rfl

private noncomputable def sinkPathKillsAux (n : Nat)
    (ρ : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1))))
    (s : Fin (n + 1)) (hnd : NodupKeys ρ)
    (hver : ∀ f : Bool × Fin (n + 1) → Option (Fin (n + 1)),
      (∀ p ∈ ρ, f p.1 = p.2) → sinkOfLineVerify f s = true) :
    Σ' comb : NSAlgComb ℚ (sinkLineNSAxioms n),
      comb.degBound (ρ.length + 2) ∧
      ∀ {S : Type} [CommRing S] (ι : ℚ →+* S) (x : Fin (sinkLineVarCount n) → S),
        (ρ.map fun r => SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n r.1 r.2)) x).prod =
          comb.evalHom ι x := by
  match huz : ρ.find? isSinkUnitZero with
  | some p =>
    exact killSinkUnitZeroBool ρ p (List.mem_of_find?_eq_some huz) (List.find?_some huz)
  | none =>
    have hnoUZ : ∀ p ∈ ρ, isSinkUnitZero p = false := fun p hp => by
      by_contra h
      have ht : isSinkUnitZero p = true := Bool.eq_true_of_not_eq_false h
      exact absurd ht (by simpa using List.find?_eq_none.mp huz p hp)
    have htrue0 : ρ.lookup (true, 0) = none ∨ ρ.lookup (true, 0) = some none := by
      cases hl : ρ.lookup (true, 0) with
      | none => exact Or.inl rfl
      | some a =>
        cases a with
        | none => exact Or.inr rfl
        | some v =>
          exfalso
          have hm := sinkLine_find_mem_of_lookup_some hl
          have hf := hnoUZ ((true, 0), some v) hm
          simp [isSinkUnitZero] at hf
    if hs0 : s = 0 then
      subst hs0
      match hluF0 : ρ.lookup (false, 0) with
      | some none =>
        exfalso
        have hf := hnoUZ _ (sinkLine_find_mem_of_lookup_some hluF0)
        simp [isSinkUnitZero] at hf
      | some (some v) =>
        have hv0 : v ≠ 0 := fun hv => by
          subst hv
          have hf := hnoUZ _ (sinkLine_find_mem_of_lookup_some hluF0)
          simp [isSinkUnitZero] at hf
        match hluTv : ρ.lookup (true, v) with
        | none =>
          exfalso
          let f : Bool × Fin (n + 1) → Option (Fin (n + 1)) := fun q =>
            if q = (true, v) then some 0
            else if q = (true, 0) then none
            else (ρ.lookup q).getD none
          have hfag : ∀ p ∈ ρ, f p.1 = p.2 :=
            ext_agree_override ρ hnd (true, v) (true, 0) (some 0) none none
              (Or.inl hluTv) htrue0
          have hv0s := hver f hfag
          have hf0 : f (false, 0) = some v := by
            have hne1 : (false, (0 : Fin (n + 1))) ≠ (true, v) := by intro h; cases h
            have hne2 : (false, (0 : Fin (n + 1))) ≠ (true, 0) := by intro h; cases h
            simp [f, hne1, hne2, hluF0]
          have htv : f (true, v) = some 0 := by simp [f]
          have ht0 : f (true, 0) = none := by
            have hne : (true, (0 : Fin (n + 1))) ≠ (true, v) := fun h =>
              hv0 (congrArg Prod.snd h).symm
            simp [f, hne]
          have hlo : lineHasOut f 0 = true :=
            (lineHasOut_iff f 0).mpr ⟨v, by simp [lineEdge, hv0.symm, hf0, htv]⟩
          have hli : lineHasIn f 0 = false := by simp [lineHasIn, linePrev, ht0]
          simp [sinkOfLineVerify, hli, hlo] at hv0s
        | some b =>
          if hb0 : b = some 0 then
            exfalso
            let f : Bool × Fin (n + 1) → Option (Fin (n + 1)) := fun q =>
              if q = (true, 0) then none else (ρ.lookup q).getD none
            have hfag : ∀ p ∈ ρ, f p.1 = p.2 := fun ⟨k, a⟩ hm => by
              dsimp only [f]
              have hl := sinkLine_lookup_eq_some_of_mem hnd hm
              split_ifs with hk
              · subst hk; rcases htrue0 with h | h <;> rw [h] at hl <;> cases hl; rfl
              · rw [hl]; rfl
            have hv0s := hver f hfag
            have hf0 : f (false, 0) = some v := by
              have hne : (false, (0 : Fin (n + 1))) ≠ (true, 0) := by intro h; cases h
              simp [f, hne, hluF0]
            have htv : f (true, v) = some 0 := by
              have hne : (true, v) ≠ (true, 0) := fun h => hv0 (congrArg Prod.snd h)
              simp [f, hne, hluTv, hb0]
            have ht0 : f (true, 0) = none := by simp [f]
            have hlo : lineHasOut f 0 = true :=
              (lineHasOut_iff f 0).mpr ⟨v, by simp [lineEdge, hv0.symm, hf0, htv]⟩
            have hli : lineHasIn f 0 = false := by simp [lineHasIn, linePrev, ht0]
            simp [sinkOfLineVerify, hli, hlo] at hv0s
          else
            have hneP : ((false, 0), some v) ≠ ((true, v), b) := by intro h; cases h
            exact killPair ρ ((false, 0), some v) ((true, v), b) hneP
              (sinkLine_find_mem_of_lookup_some hluF0)
              (sinkLine_find_mem_of_lookup_some hluTv)
              (sinkLineEdgeAgree_mem n 0 v hb0)
      | none =>
        let isOpenV (v : Fin (n + 1)) : Bool :=
          decide (v ≠ 0) && (decide (ρ.lookup (true, v) = none) || decide (ρ.lookup (true, v) = some (some 0)))
        match hopen : (List.finRange (n + 1)).find? isOpenV with
        | some v =>
          exfalso
          have hov := List.find?_some hopen
          have hv0 : v ≠ 0 := of_decide_eq_true (Bool.and_elim_left hov)
          have hluTv : ρ.lookup (true, v) = none ∨ ρ.lookup (true, v) = some (some 0) := by
            rcases Bool.or_eq_true _ _ |>.mp (Bool.and_elim_right hov) with h | h
            · exact Or.inl (of_decide_eq_true h)
            · exact Or.inr (of_decide_eq_true h)
          let f : Bool × Fin (n + 1) → Option (Fin (n + 1)) := fun q =>
            if q = (false, 0) then some v
            else if q = (true, v) then some 0
            else if q = (true, 0) then none
            else (ρ.lookup q).getD none
          have hfag : ∀ p ∈ ρ, f p.1 = p.2 :=
            ext_agree_override3 ρ hnd (false, 0) (true, v) (true, 0) (some v) (some 0) none none
              (Or.inl hluF0) hluTv htrue0
          have hv0s := hver f hfag
          have hf0 : f (false, 0) = some v := by simp [f]
          have htv : f (true, v) = some 0 := by
            have hne : (true, v) ≠ (false, (0 : Fin (n + 1))) := by intro h; cases h
            simp [f, hne]
          have ht0 : f (true, 0) = none := by
            have hne1 : (true, (0 : Fin (n + 1))) ≠ (false, 0) := by intro h; cases h
            have hne2 : (true, (0 : Fin (n + 1))) ≠ (true, v) := fun h =>
              hv0 (congrArg Prod.snd h).symm
            simp [f, hne1, hne2]
          have hlo : lineHasOut f 0 = true :=
            (lineHasOut_iff f 0).mpr ⟨v, by simp [lineEdge, hv0.symm, hf0, htv]⟩
          have hli : lineHasIn f 0 = false := by simp [lineHasIn, linePrev, ht0]
          simp [sinkOfLineVerify, hli, hlo] at hv0s
        | none =>
          exact killViaPartition ρ (false, 0) fun a _ =>
            match a with
            | none =>
              ⟨NSAlgComb.singleAx (sinkLineNSAxioms n) (findAxiomIdx (sinkLineUnitZero_mem_none n 0))
                (listSinkProdPoly ρ),
                by
                  have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n)
                    (findAxiomIdx (sinkLineUnitZero_mem_none n 0)) (listSinkProdPoly ρ)
                  rw [findAxiomIdx_spec] at hd
                  have hle : (AlgCircuit.var ℚ (sinkLineVar n (false, 0) none)).toMvPoly.totalDegree ≤ 1 :=
                    totalDegree_algCircuitVar_le_one _
                  have hr := spMaxDeg_listSinkProdPoly ρ
                  exact NSAlgComb.degBound_mono (by omega) hd,
                fun ι x => by
                  rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, evalHom_listSinkProdPoly]
                  simp⟩
            | some v =>
              if hv0 : v = 0 then by
                subst hv0
                exact ⟨NSAlgComb.singleAx (sinkLineNSAxioms n)
                  (findAxiomIdx (sinkLineUnitZero_mem_zero n 0)) (listSinkProdPoly ρ),
                  by
                    have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n)
                      (findAxiomIdx (sinkLineUnitZero_mem_zero n 0)) (listSinkProdPoly ρ)
                    rw [findAxiomIdx_spec] at hd
                    have hle : (AlgCircuit.var ℚ (sinkLineVar n (false, 0) (some 0))).toMvPoly.totalDegree ≤ 1 :=
                      totalDegree_algCircuitVar_le_one _
                    have hr := spMaxDeg_listSinkProdPoly ρ
                    exact NSAlgComb.degBound_mono (by omega) hd,
                  fun ι x => by
                    rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, evalHom_listSinkProdPoly]
                    simp⟩
              else by
                have hnot : isOpenV v ≠ true := List.find?_eq_none.mp hopen v (List.mem_finRange v)
                have hbot : ¬ (ρ.lookup (true, v) = none ∨ ρ.lookup (true, v) = some (some 0)) := by
                  intro hor
                  apply hnot
                  dsimp only [isOpenV]
                  rw [decide_eq_true hv0, Bool.true_and]
                  rcases hor with h | h
                  · rw [h]; simp
                  · rw [h]; simp
                cases hlu : ρ.lookup (true, v) with
                | none => exact False.elim (hbot (Or.inl hlu))
                | some b =>
                  have hb0 : b ≠ some 0 := fun h => hbot (Or.inr (h ▸ hlu))
                  have hmem := sinkLine_find_mem_of_lookup_some hlu
                  let er := listEraseOneSink (true, v) b ρ hmem
                  refine ⟨NSAlgComb.singleAx (sinkLineNSAxioms n)
                    (findAxiomIdx (sinkLineEdgeAgree_mem n 0 v hb0)) er.1, ?_, fun ι x => ?_⟩
                  · have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n)
                      (findAxiomIdx (sinkLineEdgeAgree_mem n 0 v hb0)) er.1
                    rw [findAxiomIdx_spec] at hd
                    have hca := totalDegree_sinkLineConflictCircuit_le_two n ((false, 0), some v) ((true, v), b)
                    have her := er.2.1
                    exact NSAlgComb.degBound_mono (by omega) hd
                  · rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, sinkLineConflictCircuit_evalHom,
                      er.2.2 ι x]
                    ring
    else
      -- `s ≠ 0`: check `(true, s)` -> `(false, u)` -> `(false, s)`
      match hluTs : ρ.lookup (true, s) with
      | none =>
        exfalso
        let f : Bool × Fin (n + 1) → Option (Fin (n + 1)) := fun q =>
          if q = (true, s) then none else (ρ.lookup q).getD none
        have hfag : ∀ p ∈ ρ, f p.1 = p.2 := fun ⟨k, a⟩ hm => by
          dsimp only [f]; have hl := sinkLine_lookup_eq_some_of_mem hnd hm
          split_ifs with hk; · subst hk; rw [hluTs] at hl; cases hl
          · rw [hl]; rfl
        have hvs := hver f hfag
        have hli : lineHasIn f s = false := by simp [lineHasIn, linePrev, f]
        simp [sinkOfLineVerify, hs0, hli] at hvs
      | some none =>
        exfalso
        let f : Bool × Fin (n + 1) → Option (Fin (n + 1)) := fun q => (ρ.lookup q).getD none
        have hvs := hver f fun ⟨k, a⟩ hm => by
          dsimp only [f]; rw [sinkLine_lookup_eq_some_of_mem hnd hm]; rfl
        have hli : lineHasIn f s = false := by simp [lineHasIn, linePrev, f, hluTs]
        simp [sinkOfLineVerify, hs0, hli] at hvs
      | some (some u) =>
        if hus : u = s then
          exfalso
          let f : Bool × Fin (n + 1) → Option (Fin (n + 1)) := fun q => (ρ.lookup q).getD none
          have hvs := hver f fun ⟨k, a⟩ hm => by
            dsimp only [f]; rw [sinkLine_lookup_eq_some_of_mem hnd hm]; rfl
          have hli : lineHasIn f s = false := by simp [lineHasIn, linePrev, f, hluTs, hus]
          simp [sinkOfLineVerify, hs0, hli] at hvs
        else
          match hluFu : ρ.lookup (false, u) with
          | none =>
            exfalso
            let f : Bool × Fin (n + 1) → Option (Fin (n + 1)) := fun q =>
              if q = (false, u) then some u else (ρ.lookup q).getD none
            have hfag : ∀ p ∈ ρ, f p.1 = p.2 := fun ⟨k, a⟩ hm => by
              dsimp only [f]; have hl := sinkLine_lookup_eq_some_of_mem hnd hm
              split_ifs with hk; · subst hk; rw [hluFu] at hl; cases hl
              · rw [hl]; rfl
            have hvs := hver f hfag
            have hts : f (true, s) = some u := by
              have hne : (true, s) ≠ (false, u) := by intro h; cases h
              simp [f, hne, hluTs]
            have hfu : f (false, u) = some u := by simp [f]
            have hli : lineHasIn f s = false := by
              simp [lineHasIn, linePrev, hts, hfu, hus]
            simp [sinkOfLineVerify, hs0, hli] at hvs
          | some none =>
            exfalso
            have hf := hnoUZ _ (sinkLine_find_mem_of_lookup_some hluFu)
            simp [isSinkUnitZero] at hf
          | some (some s') =>
            if hs' : s' ≠ s then
              exact killViaPartition ρ (true, s') fun a _ =>
                if ha : a = some u then by
                  subst ha
                  have hmem := sinkLine_find_mem_of_lookup_some hluTs
                  let er := listEraseOneSink (true, s) (some u) ρ hmem
                  exact ⟨NSAlgComb.singleAx (sinkLineNSAxioms n)
                    (findAxiomIdx (sinkLineInInj_mem n hs' u)) er.1,
                    by
                      have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n)
                        (findAxiomIdx (sinkLineInInj_mem n hs' u)) er.1
                      rw [findAxiomIdx_spec] at hd
                      have hca := totalDegree_sinkLineConflictCircuit_le_two n ((true, s'), some u)
                        ((true, s), some u)
                      have her := er.2.1
                      exact NSAlgComb.degBound_mono (by omega) hd,
                    fun ι x => by
                      rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, sinkLineConflictCircuit_evalHom,
                        er.2.2 ι x]
                      ring⟩
                else by
                  have hmem := sinkLine_find_mem_of_lookup_some hluFu
                  let er := listEraseOneSink (false, u) (some s') ρ hmem
                  exact ⟨NSAlgComb.singleAx (sinkLineNSAxioms n)
                    (findAxiomIdx (sinkLineEdgeAgree_mem n u s' ha)) er.1,
                    by
                      have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n)
                        (findAxiomIdx (sinkLineEdgeAgree_mem n u s' ha)) er.1
                      rw [findAxiomIdx_spec] at hd
                      have hca := totalDegree_sinkLineConflictCircuit_le_two n ((false, u), some s')
                        ((true, s'), a)
                      have her := er.2.1
                      exact NSAlgComb.degBound_mono (by omega) hd,
                    fun ι x => by
                      rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, sinkLineConflictCircuit_evalHom,
                        er.2.2 ι x]
                      ring⟩
            else
              match hluFs : ρ.lookup (false, s) with
              | some none =>
                exfalso
                have hf := hnoUZ _ (sinkLine_find_mem_of_lookup_some hluFs)
                simp [isSinkUnitZero] at hf
              | some (some w) =>
                if hws : w = s then
                  subst hws
                  have hneA : (some u : Option (Fin (n + 1))) ≠ some w := fun h => hus (Option.some.inj h)
                  have hneP : ((false, w), some w) ≠ ((true, w), some u) := by intro h; cases h
                  exact killPair ρ ((false, w), some w) ((true, w), some u) hneP
                    (sinkLine_find_mem_of_lookup_some hluFs)
                    (sinkLine_find_mem_of_lookup_some hluTs)
                    (sinkLineEdgeAgree_mem n w w hneA)
                else
                  have hw0 : w ≠ 0 := fun h => by
                    subst h
                    have hf := hnoUZ _ (sinkLine_find_mem_of_lookup_some hluFs)
                    simp [isSinkUnitZero] at hf
                  match hluTw : ρ.lookup (true, w) with
                  | none =>
                    exfalso
                    let f : Bool × Fin (n + 1) → Option (Fin (n + 1)) := fun q =>
                      if q = (true, w) then some s else (ρ.lookup q).getD none
                    have hfag : ∀ p ∈ ρ, f p.1 = p.2 := fun ⟨k, a⟩ hm => by
                      dsimp only [f]; have hl := sinkLine_lookup_eq_some_of_mem hnd hm
                      split_ifs with hk; · subst hk; rw [hluTw] at hl; cases hl
                      · rw [hl]; rfl
                    have hvs := hver f hfag
                    have hfs : f (false, s) = some w := by
                      have hne : (false, s) ≠ (true, w) := by intro h; cases h
                      simp [f, hne, hluFs]
                    have htw : f (true, w) = some s := by simp [f]
                    have hlo : lineHasOut f s = true :=
                      (lineHasOut_iff f s).mpr ⟨w, by simp [lineEdge, Ne.symm hws, hfs, htw]⟩
                    simp [sinkOfLineVerify, hs0, hlo] at hvs
                  | some b =>
                    if hbs : b = some s then
                      exfalso
                      let f : Bool × Fin (n + 1) → Option (Fin (n + 1)) := fun q => (ρ.lookup q).getD none
                      have hvs := hver f fun ⟨k, a⟩ hm => by
                        dsimp only [f]; rw [sinkLine_lookup_eq_some_of_mem hnd hm]; rfl
                      have hfs : f (false, s) = some w := by simp [f, hluFs]
                      have htw : f (true, w) = some s := by simp [f, hluTw, hbs]
                      have hlo : lineHasOut f s = true :=
                        (lineHasOut_iff f s).mpr ⟨w, by simp [lineEdge, Ne.symm hws, hfs, htw]⟩
                      simp [sinkOfLineVerify, hs0, hlo] at hvs
                    else
                      have hneP : ((false, s), some w) ≠ ((true, w), b) := by intro h; cases h
                      exact killPair ρ ((false, s), some w) ((true, w), b) hneP
                        (sinkLine_find_mem_of_lookup_some hluFs)
                        (sinkLine_find_mem_of_lookup_some hluTw)
                        (sinkLineEdgeAgree_mem n s w hbs)
              | none =>
                let isOpenW (w : Fin (n + 1)) : Bool :=
                  decide (w ≠ 0) && decide (w ≠ s) &&
                    (decide (ρ.lookup (true, w) = none) || decide (ρ.lookup (true, w) = some (some s)))
                match hopen : (List.finRange (n + 1)).find? isOpenW with
                | some w =>
                  exfalso
                  have how := List.find?_some hopen
                  have hw0 : w ≠ 0 := of_decide_eq_true (Bool.and_elim_left (Bool.and_elim_left how))
                  have hws : w ≠ s := of_decide_eq_true (Bool.and_elim_right (Bool.and_elim_left how))
                  have hluTw : ρ.lookup (true, w) = none ∨ ρ.lookup (true, w) = some (some s) := by
                    rcases Bool.or_eq_true _ _ |>.mp (Bool.and_elim_right how) with h | h
                    · exact Or.inl (of_decide_eq_true h)
                    · exact Or.inr (of_decide_eq_true h)
                  let f : Bool × Fin (n + 1) → Option (Fin (n + 1)) := fun q =>
                    if q = (false, s) then some w
                    else if q = (true, w) then some s
                    else (ρ.lookup q).getD none
                  have hfag : ∀ p ∈ ρ, f p.1 = p.2 :=
                    ext_agree_override ρ hnd (false, s) (true, w) (some w) (some s) none
                      (Or.inl hluFs) hluTw
                  have hvs := hver f hfag
                  have hfs : f (false, s) = some w := by simp [f]
                  have htw : f (true, w) = some s := by
                    have hne : (true, w) ≠ (false, s) := by intro h; cases h
                    simp [f, hne]
                  have hlo : lineHasOut f s = true :=
                    (lineHasOut_iff f s).mpr ⟨w, by simp [lineEdge, Ne.symm hws, hfs, htw]⟩
                  simp [sinkOfLineVerify, hs0, hlo] at hvs
                | none =>
                  exact killViaPartition ρ (false, s) fun a _ =>
                    match a with
                    | none =>
                      ⟨NSAlgComb.singleAx (sinkLineNSAxioms n)
                        (findAxiomIdx (sinkLineUnitZero_mem_none n s)) (listSinkProdPoly ρ),
                        by
                          have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n)
                            (findAxiomIdx (sinkLineUnitZero_mem_none n s)) (listSinkProdPoly ρ)
                          rw [findAxiomIdx_spec] at hd
                          have hle : (AlgCircuit.var ℚ (sinkLineVar n (false, s) none)).toMvPoly.totalDegree ≤ 1 :=
                            totalDegree_algCircuitVar_le_one _
                          have hr := spMaxDeg_listSinkProdPoly ρ
                          exact NSAlgComb.degBound_mono (by omega) hd,
                        fun ι x => by
                          rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, evalHom_listSinkProdPoly]
                          simp⟩
                    | some w =>
                      if hw0 : w = 0 then by
                        subst hw0
                        exact ⟨NSAlgComb.singleAx (sinkLineNSAxioms n)
                          (findAxiomIdx (sinkLineUnitZero_mem_zero n s)) (listSinkProdPoly ρ),
                          by
                            have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n)
                              (findAxiomIdx (sinkLineUnitZero_mem_zero n s)) (listSinkProdPoly ρ)
                            rw [findAxiomIdx_spec] at hd
                            have hle : (AlgCircuit.var ℚ (sinkLineVar n (false, s)
                                (some 0))).toMvPoly.totalDegree ≤ 1 :=
                              totalDegree_algCircuitVar_le_one _
                            have hr := spMaxDeg_listSinkProdPoly ρ
                            exact NSAlgComb.degBound_mono (by omega) hd,
                          fun ι x => by
                            rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, evalHom_listSinkProdPoly]
                            simp⟩
                      else if hws : w = s then by
                        subst hws
                        have hneA : (some u : Option (Fin (n + 1))) ≠ some w := fun h => hus (Option.some.inj h)
                        have hmem := sinkLine_find_mem_of_lookup_some hluTs
                        let er := listEraseOneSink (true, w) (some u) ρ hmem
                        exact ⟨NSAlgComb.singleAx (sinkLineNSAxioms n)
                          (findAxiomIdx (sinkLineEdgeAgree_mem n w w hneA)) er.1,
                          by
                            have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n)
                              (findAxiomIdx (sinkLineEdgeAgree_mem n w w hneA)) er.1
                            rw [findAxiomIdx_spec] at hd
                            have hca := totalDegree_sinkLineConflictCircuit_le_two n ((false, w), some w)
                              ((true, w), some u)
                            have her := er.2.1
                            exact NSAlgComb.degBound_mono (by omega) hd,
                          fun ι x => by
                            rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, sinkLineConflictCircuit_evalHom,
                              er.2.2 ι x]
                            ring⟩
                      else by
                        have hnot : isOpenW w ≠ true := List.find?_eq_none.mp hopen w (List.mem_finRange w)
                        have hbot : ¬ (ρ.lookup (true, w) = none ∨ ρ.lookup (true, w) = some (some s)) := by
                          intro hor
                          apply hnot
                          dsimp only [isOpenW]
                          rw [decide_eq_true hw0, decide_eq_true hws, Bool.true_and, Bool.true_and]
                          rcases hor with h | h
                          · rw [h]; simp
                          · rw [h]; simp
                        cases hlu : ρ.lookup (true, w) with
                        | none => exact False.elim (hbot (Or.inl hlu))
                        | some b =>
                          have hbs : b ≠ some s := fun h => hbot (Or.inr (h ▸ hlu))
                          have hmem := sinkLine_find_mem_of_lookup_some hlu
                          let er := listEraseOneSink (true, w) b ρ hmem
                          refine ⟨NSAlgComb.singleAx (sinkLineNSAxioms n)
                            (findAxiomIdx (sinkLineEdgeAgree_mem n s w hbs)) er.1, ?_, fun ι x => ?_⟩
                          · have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n)
                              (findAxiomIdx (sinkLineEdgeAgree_mem n s w hbs)) er.1
                            rw [findAxiomIdx_spec] at hd
                            have hca := totalDegree_sinkLineConflictCircuit_le_two n ((false, s), some w)
                              ((true, w), b)
                            have her := er.2.1
                            exact NSAlgComb.degBound_mono (by omega) hd
                          · rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, sinkLineConflictCircuit_evalHom,
                              er.2.2 ι x]
                            ring

/-- Canonical `ℚ`-Nullstellensatz query domain for `sinkOfLineProblem n` (`PPADS`). -/
noncomputable def sinkLineNSQueryDomain (n : Nat) :
    NSQueryDomain ℚ (sinkLineNSAxioms n) (sinkOfLineProblem n) where
  ansList := sinkLineAnsList n
  ansComplete := sinkLineAnsList_complete n
  degMul := 2
  degMul_ge := le_refl 2
  litPoly q a := spVar ℚ (sinkLineVar n q a)
  litDeg _ _ := by simp
  partComb q :=
    NSAlgComb.singleAx (sinkLineNSAxioms n) (findAxiomIdx (sinkLinePart_mem n q)) (spOne ℚ)
  partDeg q := by
    have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n)
      (findAxiomIdx (sinkLinePart_mem n q)) (spOne ℚ)
    rw [findAxiomIdx_spec] at hd
    have hp := totalDegree_sinkLinePartitionCircuit_le_one n q
    exact NSAlgComb.degBound_mono (by simp; omega) hd
  part_eq ι x q := by
    let q' : Bool × Fin (n + 1) := q
    change 1 - ((sinkLineAnsList n).map fun a =>
        SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n q' a)) x).sum =
      (NSAlgComb.singleAx (sinkLineNSAxioms n) (findAxiomIdx (sinkLinePart_mem n q')) (spOne ℚ)).evalHom ι x
    rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, evalHom_sinkLinePartitionCircuit, spOne_evalHom,
      one_mul]
    simp only [spVar_evalHom]
  conflictComb q a₁ a₂ hne :=
    NSAlgComb.singleAx (sinkLineNSAxioms n) (findAxiomIdx (sinkLineSameQ_mem n q hne)) (spOne ℚ)
  conflictDeg q a₁ a₂ hne := by
    have hd := NSAlgComb.degBound_singleAx (sinkLineNSAxioms n)
      (findAxiomIdx (sinkLineSameQ_mem n q hne)) (spOne ℚ)
    rw [findAxiomIdx_spec] at hd
    have hc := totalDegree_sinkLineConflictCircuit_le_two n (q, a₁) (q, a₂)
    exact NSAlgComb.degBound_mono (by simp; omega) hd
  conflict_eq ι x q a₁ a₂ hne := by
    let q' : Bool × Fin (n + 1) := q
    let a1 : Option (Fin (n + 1)) := a₁
    let a2 : Option (Fin (n + 1)) := a₂
    change SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n q' a1)) x *
        SparsePoly.evalHom ι (spVar ℚ (sinkLineVar n q' a2)) x =
      (NSAlgComb.singleAx (sinkLineNSAxioms n)
        (findAxiomIdx (sinkLineSameQ_mem n q' hne)) (spOne ℚ)).evalHom ι x
    rw [NSAlgComb.evalHom_singleAx, findAxiomIdx_spec, sinkLineConflictCircuit_evalHom, spOne_evalHom,
      one_mul]
    simp only [spVar_evalHom]
    rfl
  idemComb q a :=
    NSAlgComb.singleBool (sinkLineNSAxioms n) (sinkLineVar n q a) (spOne ℚ)
  idemDeg q a := by
    simpa using NSAlgComb.degBound_singleBool (sinkLineNSAxioms n) (sinkLineVar n q a) (spOne ℚ)
  idem_eq ι x q a := by
    rw [NSAlgComb.evalHom_singleBool, spOne_evalHom, one_mul, spVar_evalHom, pow_two]
  extendTotal ρ hnd := by
    let ρ' : List ((Bool × Fin (n + 1)) × Option (Fin (n + 1))) := ρ
    exact ⟨fun q => let q' : Bool × Fin (n + 1) := q; (ρ'.lookup q').getD none,
      fun ⟨k, v⟩ hm => by
        let k' : Bool × Fin (n + 1) := k
        let v' : Option (Fin (n + 1)) := v
        dsimp only
        change (ρ'.lookup k').getD none = v'
        have hm' : (k', v') ∈ ρ' := hm
        have hnd' : NodupKeys ρ' := hnd
        rw [sinkLine_lookup_eq_some_of_mem hnd' hm']
        rfl⟩
  pathKills ρ s hnd hver := by
    have hres := sinkPathKillsAux n ρ s hnd hver
    refine ⟨hres.1, hres.2.1, fun ι x => ?_⟩
    exact hres.2.2 ι x

/-! ### `Ω(n)` Rational Nullstellensatz Lower Bound on `sinkLineNSAxioms n` -/

private def decodeSinkVar (n : Nat) (idx : Fin (sinkLineVarCount n)) :
    (Bool × Fin (n + 1)) × Option (Fin (n + 1)) :=
  let qIdx := idx.val / (n + 2)
  let aIdx := idx.val % (n + 2)
  have hlt : idx.val < (2 * (n + 1)) * (n + 2) := idx.isLt
  have hq : qIdx < 2 * (n + 1) := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
  have haLt : aIdx < n + 2 := Nat.mod_lt idx.val (Nat.zero_lt_succ (n + 1))
  let b : Bool := decide (n + 1 ≤ qIdx)
  let u : Fin (n + 1) := ⟨if n + 1 ≤ qIdx then qIdx - (n + 1) else qIdx, by
    split_ifs with h <;> omega⟩
  let a : Option (Fin (n + 1)) :=
    if h0 : aIdx = 0 then none
    else some ⟨aIdx - 1, by omega⟩
  ((b, u), a)

private theorem sinkLineVar_decode (n : Nat) (idx : Fin (sinkLineVarCount n)) :
    sinkLineVar n (decodeSinkVar n idx).1 (decodeSinkVar n idx).2 = idx := by
  apply Fin.ext
  let qIdx := idx.val / (n + 2)
  let aIdx := idx.val % (n + 2)
  have haLt : aIdx < n + 2 := Nat.mod_lt idx.val (Nat.zero_lt_succ (n + 1))
  have hb : (decodeSinkVar n idx).1.1 = decide (n + 1 ≤ qIdx) := rfl
  have hu : (decodeSinkVar n idx).1.2.val = if n + 1 ≤ qIdx then qIdx - (n + 1) else qIdx := rfl
  have ha : (match (decodeSinkVar n idx).2 with | none => 0 | some v => v.val + 1) = aIdx := by
    dsimp only [decodeSinkVar]
    by_cases h0 : idx.val % (n + 2) = 0
    · simp [aIdx, h0]
    · simp only [h0, ↓reduceDIte]
      change idx.val % (n + 2) - 1 + 1 = aIdx
      dsimp only [aIdx]; omega
  change ((if (decodeSinkVar n idx).1.1 then n + 1 else 0) + (decodeSinkVar n idx).1.2.val) * (n + 2) +
      (match (decodeSinkVar n idx).2 with | none => 0 | some v => v.val + 1) = idx.val
  rw [hb, hu, ha]
  have hq : (if decide (n + 1 ≤ qIdx) = true then n + 1 else 0) +
      (if n + 1 ≤ qIdx then qIdx - (n + 1) else qIdx) = qIdx := by
    by_cases h : n + 1 ≤ qIdx
    · simp [h]
    · simp [h]
  rw [hq, Nat.mul_comm qIdx (n + 2)]
  exact Nat.div_add_mod idx.val (n + 2)

private theorem decodeSinkVar_sinkLineVar (n : Nat) (q : Bool × Fin (n + 1))
    (a : Option (Fin (n + 1))) :
    decodeSinkVar n (sinkLineVar n q a) = (q, a) :=
  @sinkLineVar_inj n _ _ (sinkLineVar_decode n (sinkLineVar n q a))

private def sinkEdgeSet (n : Nat)
    (P : Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))) :
    Finset (Fin (n + 1) × Fin (n + 1)) :=
  (Finset.univ ×ˢ Finset.univ).filter fun e =>
    ((false, e.1), some e.2) ∈ P ∨ ((true, e.2), some e.1) ∈ P

private def sinkIsoSet (n : Nat)
    (P : Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))) :
    Finset (Fin (n + 1)) :=
  Finset.univ.filter fun v => v ≠ 0 ∧ ((true, v), (none : Option (Fin (n + 1)))) ∈ P

private theorem mem_sinkEdgeSet {n : Nat}
    {P : Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))} {u v : Fin (n + 1)} :
    (u, v) ∈ sinkEdgeSet n P ↔ ((false, u), some v) ∈ P ∨ ((true, v), some u) ∈ P := by
  simp [sinkEdgeSet]

private theorem mem_sinkIsoSet {n : Nat}
    {P : Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))} {v : Fin (n + 1)} :
    v ∈ sinkIsoSet n P ↔ v ≠ 0 ∧ ((true, v), (none : Option (Fin (n + 1)))) ∈ P := by
  simp [sinkIsoSet]

private structure SinkValid (n : Nat)
    (P : Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))) : Prop where
  unitOk : ∀ p ∈ P, isSinkUnitZero p = false
  sameQ : ∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁.1 = p₂.1 → p₁.2 = p₂.2
  outFun : ∀ u v₁ v₂, (u, v₁) ∈ sinkEdgeSet n P → (u, v₂) ∈ sinkEdgeSet n P → v₁ = v₂
  inFun : ∀ v u₁ u₂, (u₁, v) ∈ sinkEdgeSet n P → (u₂, v) ∈ sinkEdgeSet n P → u₁ = u₂
  disjZ : ∀ u v, (u, v) ∈ sinkEdgeSet n P → v ∉ sinkIsoSet n P
  posV : ∀ u v, (u, v) ∈ sinkEdgeSet n P → v ≠ 0
  sizeOk : (sinkEdgeSet n P).card + (sinkIsoSet n P).card ≤ n

private theorem sinkValid_antimono {n : Nat}
    {P₁ P₂ : Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))}
    (hsub : P₁ ⊆ P₂) (hv : SinkValid n P₂) : SinkValid n P₁ := by
  have hE : sinkEdgeSet n P₁ ⊆ sinkEdgeSet n P₂ := fun ⟨u, v⟩ h => by
    rw [mem_sinkEdgeSet] at h ⊢
    rcases h with h | h <;> [exact Or.inl (hsub h); exact Or.inr (hsub h)]
  have hZ : sinkIsoSet n P₁ ⊆ sinkIsoSet n P₂ := fun v h => by
    rw [mem_sinkIsoSet] at h ⊢; exact ⟨h.1, hsub h.2⟩
  exact
    { unitOk := fun p hp => hv.unitOk p (hsub hp)
      sameQ := fun p₁ h₁ p₂ h₂ heq => hv.sameQ p₁ (hsub h₁) p₂ (hsub h₂) heq
      outFun := fun u v₁ v₂ h₁ h₂ => hv.outFun u v₁ v₂ (hE h₁) (hE h₂)
      inFun := fun v u₁ u₂ h₁ h₂ => hv.inFun v u₁ u₂ (hE h₁) (hE h₂)
      disjZ := fun u v hE₁ hZ₁ => hv.disjZ u v (hE hE₁) (hZ hZ₁)
      posV := fun u v hE₁ => hv.posV u v (hE hE₁)
      sizeOk := le_trans (Nat.add_le_add (Finset.card_le_card hE) (Finset.card_le_card hZ))
        hv.sizeOk }

private noncomputable def sinkWeight (n : Nat)
    (P : Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))) : ℚ :=
  let _ : Decidable (SinkValid n P) := Classical.propDecidable _
  if SinkValid n P then
    let k := (sinkEdgeSet n P).card
    let l := (sinkIsoSet n P).card
    ((-1 : ℚ) ^ l * (Nat.factorial l : ℚ)) /
      (∏ j ∈ Finset.range (k + l), ((n - j : Nat) : ℚ))
  else 0

private def sinkMonP (n : Nat) (m : Fin (sinkLineVarCount n) →₀ ℕ) :
    Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1))) :=
  m.support.image (decodeSinkVar n)

private theorem sinkMonP_add_single (n : Nat) (m : Fin (sinkLineVarCount n) →₀ ℕ)
    (v : Fin (sinkLineVarCount n)) :
    sinkMonP n (m + Finsupp.single v 1) = insert (decodeSinkVar n v) (sinkMonP n m) := by
  have hsup : (m + Finsupp.single v 1).support = insert v m.support := by
    ext w
    rw [Finsupp.mem_support_iff, Finset.mem_insert, Finsupp.mem_support_iff,
      Finsupp.add_apply, Finsupp.single_apply]
    by_cases hw : v = w
    · subst hw; simp
    · simp [hw, Ne.symm hw]
  simp only [sinkMonP, hsup, Finset.image_insert]

private theorem sinkMonP_add_two_single (n : Nat) (m : Fin (sinkLineVarCount n) →₀ ℕ)
    (v : Fin (sinkLineVarCount n)) :
    sinkMonP n (m + Finsupp.single v 1 + Finsupp.single v 1) =
      sinkMonP n (m + Finsupp.single v 1) := by
  rw [sinkMonP_add_single, sinkMonP_add_single, Finset.insert_idem]

private noncomputable def sinkEval (n : Nat) :
    MvPolynomial (Fin (sinkLineVarCount n)) ℚ →ₗ[ℚ] ℚ where
  toFun p := ∑ m ∈ p.support, p.coeff m * sinkWeight n (sinkMonP n m)
  map_add' p q := by
    have hp : p.support ⊆ p.support ∪ q.support := Finset.subset_union_left
    have hq : q.support ⊆ p.support ∪ q.support := Finset.subset_union_right
    have hpq : (p + q).support ⊆ p.support ∪ q.support := MvPolynomial.support_add
    rw [Finset.sum_subset hpq (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_subset hp (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      Finset.sum_subset hq (fun m _ hm => by rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by
      have hca : (p + q).coeff m = p.coeff m + q.coeff m :=
        DFunLike.congr_fun (AddMonoidAlgebra.coeff_add p q) m
      rw [hca, add_mul]
  map_smul' r p := by
    dsimp only [RingHom.id_apply]
    have hsub : (r • p).support ⊆ p.support := by
      intro m hm
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul] at hm
      rw [MvPolynomial.mem_support_iff]
      exact right_ne_zero_of_mul hm
    rw [Finset.sum_subset hsub (fun m _ hm => by
        rw [MvPolynomial.notMem_support_iff.mp hm, zero_mul]),
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun m _ => by
      rw [MvPolynomial.coeff_smul, smul_eq_mul, mul_assoc]

private theorem sinkEval_one (n : Nat) : sinkEval n 1 = 1 := by
  have hzero : sinkMonP n (0 : Fin (sinkLineVarCount n) →₀ ℕ) = ∅ := by simp [sinkMonP]
  have hv : SinkValid n ∅ :=
    { unitOk := fun _ h => nomatch h
      sameQ := fun _ h => nomatch h
      outFun := fun _ _ _ h => by simp [sinkEdgeSet] at h
      inFun := fun _ _ _ h => by simp [sinkEdgeSet] at h
      disjZ := fun _ _ h => by simp [sinkEdgeSet] at h
      posV := fun _ _ h => by simp [sinkEdgeSet] at h
      sizeOk := by simp [sinkEdgeSet, sinkIsoSet] }
  change ∑ m ∈ (1 : MvPolynomial (Fin (sinkLineVarCount n)) ℚ).support,
      (1 : MvPolynomial (Fin (sinkLineVarCount n)) ℚ).coeff m * sinkWeight n (sinkMonP n m) = 1
  rw [MvPolynomial.support_one, Finset.sum_singleton, MvPolynomial.coeff_one]
  simp [hzero, sinkWeight, hv, sinkEdgeSet, sinkIsoSet]

private theorem sinkEval_monomial (n : Nat) (m : Fin (sinkLineVarCount n) →₀ ℕ) (c : ℚ) :
    sinkEval n (MvPolynomial.monomial m c) = c * sinkWeight n (sinkMonP n m) := by
  by_cases hc : c = 0
  · rw [hc, MvPolynomial.monomial_zero, map_zero, zero_mul]
  · dsimp only [sinkEval]
    simp [MvPolynomial.support_monomial, hc]

private theorem sinkEval_mul_eq_sum {n : Nat}
    (g p : MvPolynomial (Fin (sinkLineVarCount n)) ℚ) :
    sinkEval n (g * p) =
      ∑ m ∈ g.support, g.coeff m * sinkEval n (MvPolynomial.monomial m 1 * p) := by
  conv_lhs => rw [g.as_sum, Finset.sum_mul]
  rw [map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hsmul : MvPolynomial.monomial m (g.coeff m) * p =
      (g.coeff m) • (MvPolynomial.monomial m 1 * p) := by
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, MvPolynomial.C_mul_monomial, mul_one]
  rw [hsmul, map_smul, smul_eq_mul]

private theorem sinkEval_mul_bool_zero (n : Nat)
    (g : MvPolynomial (Fin (sinkLineVarCount n)) ℚ) (v : Fin (sinkLineVarCount n)) :
    sinkEval n (g * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) = 0 := by
  rw [sinkEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [mul_sub, map_sub]
  have h1 : MvPolynomial.monomial m (1 : ℚ) * MvPolynomial.X v =
      MvPolynomial.monomial (m + Finsupp.single v 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  have h2 : MvPolynomial.monomial m (1 : ℚ) * (MvPolynomial.X v) ^ 2 =
      MvPolynomial.monomial (m + Finsupp.single v 1 + Finsupp.single v 1) 1 := by
    rw [pow_two, ← mul_assoc, h1, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  rw [h1, h2, sinkEval_monomial, sinkEval_monomial, sinkMonP_add_two_single, sub_self, mul_zero]

private theorem mem_sinkMonP_add_single_self (n : Nat)
    (m : Fin (sinkLineVarCount n) →₀ ℕ) (q : Bool × Fin (n + 1)) (a : Option (Fin (n + 1))) :
    (q, a) ∈ sinkMonP n (m + Finsupp.single (sinkLineVar n q a) 1) := by
  rw [sinkMonP_add_single, decodeSinkVar_sinkLineVar]
  exact Finset.mem_insert_self _ _

private theorem mem_sinkMonP_add_two_self (n : Nat)
    (m : Fin (sinkLineVarCount n) →₀ ℕ) (p₁ p₂ : (Bool × Fin (n + 1)) × Option (Fin (n + 1))) :
    p₁ ∈ sinkMonP n (m + Finsupp.single (sinkLineVar n p₁.1 p₁.2) 1 +
      Finsupp.single (sinkLineVar n p₂.1 p₂.2) 1) ∧
    p₂ ∈ sinkMonP n (m + Finsupp.single (sinkLineVar n p₁.1 p₁.2) 1 +
      Finsupp.single (sinkLineVar n p₂.1 p₂.2) 1) := by
  rw [sinkMonP_add_single, sinkMonP_add_single, decodeSinkVar_sinkLineVar, decodeSinkVar_sinkLineVar]
  exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Finset.mem_insert_self _ _⟩

private theorem sinkValid_false_weight {n : Nat}
    {P : Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))} (h : ¬ SinkValid n P) :
    sinkWeight n P = 0 :=
  (@ite_eq_right_iff _ _ (Classical.propDecidable (SinkValid n P)) _ _).mpr fun h' => absurd h' h

private theorem sinkValid_true_weight {n : Nat}
    {P : Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))} (hv : SinkValid n P) :
    sinkWeight n P =
      ((-1 : ℚ) ^ (sinkIsoSet n P).card * (Nat.factorial (sinkIsoSet n P).card : ℚ)) /
        (∏ j ∈ Finset.range ((sinkEdgeSet n P).card + (sinkIsoSet n P).card),
          ((n - j : Nat) : ℚ)) :=
  (@ite_eq_left_iff _ _ (Classical.propDecidable (SinkValid n P)) _ _).mpr fun h' => absurd hv h'

private theorem sinkEdgeSet_add_sinkIsoSet_le_card {n : Nat}
    {P : Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1)))} (_hv : SinkValid n P) :
    (sinkEdgeSet n P).card + (sinkIsoSet n P).card ≤ P.card := by
  classical
  let S := (sinkEdgeSet n P).image Sum.inl ∪ (sinkIsoSet n P).image Sum.inr
  let ψ : Sum (Fin (n + 1) × Fin (n + 1)) (Fin (n + 1)) →
      (Bool × Fin (n + 1)) × Option (Fin (n + 1)) := fun x =>
    match x with
    | Sum.inl (u, v) => if ((false, u), some v) ∈ P then ((false, u), some v) else ((true, v), some u)
    | Sum.inr v => ((true, v), none)
  have hmaps : Set.MapsTo ψ S P := by
    intro x hx
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hE | hZ
    · obtain ⟨⟨u, v⟩, hmem, rfl⟩ := Finset.mem_image.mp hE
      dsimp only [ψ]
      split_ifs with h
      · exact h
      · exact (mem_sinkEdgeSet.mp hmem).resolve_left h
    · obtain ⟨v, hmem, rfl⟩ := Finset.mem_image.mp hZ
      exact (mem_sinkIsoSet.mp hmem).2
  have hinj : Set.InjOn ψ S := by
    intro x₁ _ x₂ _ hEq
    rcases x₁ with ⟨u₁, v₁⟩ | v₁ <;> rcases x₂ with ⟨u₂, v₂⟩ | v₂
    · dsimp only [ψ] at hEq
      split_ifs at hEq
      · injection hEq with hq ha; cases hq; cases ha; rfl
      · exfalso; simp at hEq
      · exfalso; simp at hEq
      · injection hEq with hq ha; cases hq; cases ha; rfl
    · dsimp only [ψ] at hEq; split_ifs at hEq <;> simp at hEq
    · dsimp only [ψ] at hEq; split_ifs at hEq <;> simp at hEq
    · dsimp only [ψ] at hEq; injection hEq with hq _; cases hq; rfl
  have hle : S.card ≤ P.card := Finset.card_le_card_of_injOn ψ hmaps hinj
  have hdisj : Disjoint ((sinkEdgeSet n P).image Sum.inl) ((sinkIsoSet n P).image Sum.inr) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2
    cases h
  calc (sinkEdgeSet n P).card + (sinkIsoSet n P).card
      = ((sinkEdgeSet n P).image Sum.inl).card + ((sinkIsoSet n P).image Sum.inr).card := by
        rw [Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective]
    _ = S.card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ P.card := hle

private theorem support_card_le_totalDegree {n : Nat}
    (m : Fin (sinkLineVarCount n) →₀ ℕ) (g : MvPolynomial (Fin (sinkLineVarCount n)) ℚ)
    (hm : m ∈ g.support) : m.support.card ≤ g.totalDegree := by
  have h1 : m.support.card ≤ m.sum fun _ k => k := by
    rw [Finset.card_eq_sum_ones, Finsupp.sum]
    exact Finset.sum_le_sum fun v hv => Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
  have h2 : (m.sum fun _ k => k) ≤ g.totalDegree := MvPolynomial.le_totalDegree hm
  exact le_trans h1 h2

private theorem prod_sub_pos {n m : Nat} (hm : m ≤ n) :
    (∏ j ∈ Finset.range m, ((n - j : Nat) : ℚ)) ≠ 0 := by
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  rw [Finset.mem_range] at hj
  exact Nat.cast_ne_zero.mpr (by omega)

private theorem prod_range_succ_nat_cast (n r : Nat) :
    (∏ j ∈ Finset.range (r + 1), ((n - j : Nat) : ℚ)) =
      (∏ j ∈ Finset.range r, ((n - j : Nat) : ℚ)) * ((n - r : Nat) : ℚ) :=
  Finset.prod_range_succ _ r

private theorem sinkEval_mul_part_zero {n : Nat}
    (g : MvPolynomial (Fin (sinkLineVarCount n)) ℚ) (q : Bool × Fin (n + 1))
    (hdeg : g.totalDegree + 1 ≤ n) :
    sinkEval n (g * (sinkLinePartitionCircuit n q).toMvPoly) = 0 := by
  have htoMv : (sinkLinePartitionCircuit n q).toMvPoly =
      1 - ∑ a ∈ (sinkLineAnsList n).toFinset, MvPolynomial.X (sinkLineVar n q a) := by
    unfold AlgCircuit.toMvPoly
    rw [evalHom_sinkLinePartitionCircuit]
    have hnd : (sinkLineAnsList n).Nodup := by
      dsimp only [sinkLineAnsList]
      rw [List.nodup_cons]
      refine ⟨?_, (List.nodup_finRange _).map (fun _ _ h => Option.some.inj h)⟩
      intro h; obtain ⟨v, _, hv⟩ := List.mem_map.mp h; cases hv
    rw [← List.sum_toFinset _ hnd]
  rw [htoMv, sinkEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun m hm => ?_
  have hmCard : (sinkMonP n m).card + 1 ≤ n := by
    have h1 : (sinkMonP n m).card ≤ m.support.card := Finset.card_image_le
    have h2 : m.support.card ≤ g.totalDegree := support_card_le_totalDegree m g hm
    omega
  rw [mul_sub, mul_one, map_sub, mul_eq_zero]
  right
  rw [Finset.mul_sum, map_sum]
  let P := sinkMonP n m
  have hstep : ∀ a : Option (Fin (n + 1)),
      sinkEval n (MvPolynomial.monomial m (1 : ℚ) * MvPolynomial.X (sinkLineVar n q a)) =
        sinkWeight n (insert (q, a) P) := by
    intro a
    rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, sinkEval_monomial, one_mul,
      sinkMonP_add_single, decodeSinkVar_sinkLineVar]
  have hsum : (∑ a ∈ (sinkLineAnsList n).toFinset,
      sinkEval n (MvPolynomial.monomial m (1 : ℚ) * MvPolynomial.X (sinkLineVar n q a))) =
      ∑ a : Option (Fin (n + 1)), sinkWeight n (insert (q, a) P) := by
    have hto : (sinkLineAnsList n).toFinset = Finset.univ := by
      ext a; simp [sinkLineAnsList_complete]
    rw [hto]
    exact Finset.sum_congr rfl fun a _ => hstep a
  rw [sinkEval_monomial, one_mul, hsum, sub_eq_zero]
  by_cases hv : SinkValid n P
  · -- `SinkValid n P` holds, and `P.card + 1 ≤ n`
    let _ : Decidable (∃ a₀, (q, a₀) ∈ P) := Classical.propDecidable _
    by_cases hex : ∃ a₀, (q, a₀) ∈ P
    · obtain ⟨a₀, ha₀⟩ := hex
      rw [Finset.sum_eq_single a₀]
      · rw [Finset.insert_eq_of_mem ha₀]
      · intro a _ hne
        apply sinkValid_false_weight
        intro hv2
        exact hne (hv2.sameQ (q, a) (Finset.mem_insert_self _ _) (q, a₀)
          (Finset.mem_insert_of_mem ha₀) rfl)
      · intro hmem; exact False.elim (hmem (Finset.mem_univ a₀))
    · push Not at hex
      have hkl : (sinkEdgeSet n P).card + (sinkIsoSet n P).card < n := by
        have hleP : (sinkEdgeSet n P).card + (sinkIsoSet n P).card ≤ (sinkMonP n m).card :=
          sinkEdgeSet_add_sinkIsoSet_le_card hv
        omega
      have hkl1 : (sinkEdgeSet n P).card + (sinkIsoSet n P).card + 1 ≤ n := hkl
      rcases q with ⟨b, u⟩
      cases b with
      | true =>
        if hu0 : u = 0 then
          subst hu0
          rw [Finset.sum_eq_single (none : Option (Fin (n + 1)))]
          · have hE : sinkEdgeSet n (insert ((true, 0), none) P) = sinkEdgeSet n P := by
              ext ⟨x, y⟩; simp [sinkEdgeSet]
            have hZ : sinkIsoSet n (insert ((true, 0), none) P) = sinkIsoSet n P := by
              ext y; rw [mem_sinkIsoSet, mem_sinkIsoSet]; constructor
              · rintro ⟨hy0, h⟩
                rcases Finset.mem_insert.mp h with h0 | hP
                · cases h0; exact False.elim (hy0 rfl)
                · exact ⟨hy0, hP⟩
              · rintro ⟨hy0, hP⟩; exact ⟨hy0, Finset.mem_insert_of_mem hP⟩
            have hv2 : SinkValid n (insert ((true, 0), none) P) :=
              { unitOk := fun p hp => by
                  rcases Finset.mem_insert.mp hp with rfl | hpP
                  · simp [isSinkUnitZero]
                  · exact hv.unitOk p hpP
                sameQ := fun p₁ h1 p₂ h2 heq => by
                  rcases Finset.mem_insert.mp h1 with rfl | h1P <;>
                    rcases Finset.mem_insert.mp h2 with rfl | h2P
                  · rfl
                  · exact False.elim (hex p₂.2 (by
                      have hp2 : (p₂.1, p₂.2) ∈ P := h2P; rw [← heq] at hp2; exact hp2))
                  · exact False.elim (hex p₁.2 (by
                      have hp1 : (p₁.1, p₁.2) ∈ P := h1P; rw [heq] at hp1; exact hp1))
                  · exact hv.sameQ p₁ h1P p₂ h2P heq
                outFun := fun x y₁ y₂ h1 h2 => by rw [hE] at h1 h2; exact hv.outFun x y₁ y₂ h1 h2
                inFun := fun y x₁ x₂ h1 h2 => by rw [hE] at h1 h2; exact hv.inFun y x₁ x₂ h1 h2
                disjZ := fun x y h1 h2 => by rw [hE] at h1; rw [hZ] at h2; exact hv.disjZ x y h1 h2
                posV := fun x y h1 => by rw [hE] at h1; exact hv.posV x y h1
                sizeOk := by rw [hE, hZ]; exact hv.sizeOk }
            rw [sinkValid_true_weight hv, sinkValid_true_weight hv2, hE, hZ]
          · intro a _ hne
            apply sinkValid_false_weight
            intro hv2
            have hbad := hv2.unitOk ((true, 0), a) (Finset.mem_insert_self _ _)
            simp [isSinkUnitZero, hne] at hbad
          · intro hmem; exact False.elim (hmem (Finset.mem_univ none))
        else
          -- `(true, u)` with `u ≠ 0`: check if `∃ x₀, (x₀, u) ∈ sinkEdgeSet n P`
          let _ : Decidable (∃ x₀, (x₀, u) ∈ sinkEdgeSet n P) := Classical.propDecidable _
          by_cases hin : ∃ x₀, (x₀, u) ∈ sinkEdgeSet n P
          · obtain ⟨x₀, hx₀⟩ := hin
            rw [Finset.sum_eq_single (some x₀)]
            · have hE : sinkEdgeSet n (insert ((true, u), some x₀) P) = sinkEdgeSet n P := by
                ext ⟨x, y⟩; rw [mem_sinkEdgeSet, mem_sinkEdgeSet]
                constructor
                · rintro (h | h)
                  · rcases Finset.mem_insert.mp h with h1 | hP
                    · cases h1
                    · exact Or.inl hP
                  · rcases Finset.mem_insert.mp h with h1 | hP
                    · injection h1 with h11 h12; cases h11; cases h12
                      exact mem_sinkEdgeSet.mp hx₀
                    · exact Or.inr hP
                · intro h; rcases h with h | h <;>
                    [exact Or.inl (Finset.mem_insert_of_mem h); exact Or.inr (Finset.mem_insert_of_mem h)]
              have hZ : sinkIsoSet n (insert ((true, u), some x₀) P) = sinkIsoSet n P := by
                ext y; simp [sinkIsoSet]
              have hv2 : SinkValid n (insert ((true, u), some x₀) P) :=
                { unitOk := fun p hp => by
                    rcases Finset.mem_insert.mp hp with rfl | hpP
                    · simp [isSinkUnitZero, hu0]
                    · exact hv.unitOk p hpP
                  sameQ := fun p₁ h1 p₂ h2 heq => by
                    rcases Finset.mem_insert.mp h1 with rfl | h1P <;>
                      rcases Finset.mem_insert.mp h2 with rfl | h2P
                    · rfl
                    · exact False.elim (hex p₂.2 (by
                        have hp2 : (p₂.1, p₂.2) ∈ P := h2P; rw [← heq] at hp2; exact hp2))
                    · exact False.elim (hex p₁.2 (by
                        have hp1 : (p₁.1, p₁.2) ∈ P := h1P; rw [heq] at hp1; exact hp1))
                    · exact hv.sameQ p₁ h1P p₂ h2P heq
                  outFun := fun x y₁ y₂ h1 h2 => by rw [hE] at h1 h2; exact hv.outFun x y₁ y₂ h1 h2
                  inFun := fun y x₁ x₂ h1 h2 => by rw [hE] at h1 h2; exact hv.inFun y x₁ x₂ h1 h2
                  disjZ := fun x y h1 h2 => by rw [hE] at h1; rw [hZ] at h2; exact hv.disjZ x y h1 h2
                  posV := fun x y h1 => by rw [hE] at h1; exact hv.posV x y h1
                  sizeOk := by rw [hE, hZ]; exact hv.sizeOk }
              rw [sinkValid_true_weight hv, sinkValid_true_weight hv2, hE, hZ]
            · intro a _ hne
              apply sinkValid_false_weight
              intro hv2
              cases a with
              | none =>
                have hE : (x₀, u) ∈ sinkEdgeSet n (insert ((true, u), none) P) :=
                  mem_sinkEdgeSet.mpr (by
                    rcases mem_sinkEdgeSet.mp hx₀ with h | h
                    · exact Or.inl (Finset.mem_insert_of_mem h)
                    · exact Or.inr (Finset.mem_insert_of_mem h))
                have hZ : u ∈ sinkIsoSet n (insert ((true, u), none) P) :=
                  mem_sinkIsoSet.mpr ⟨hu0, Finset.mem_insert_self _ _⟩
                exact hv2.disjZ x₀ u hE hZ
              | some x₁ =>
                have hx1 : x₁ ≠ x₀ := fun h => hne (congrArg some h)
                have hE0 : (x₀, u) ∈ sinkEdgeSet n (insert ((true, u), some x₁) P) :=
                  mem_sinkEdgeSet.mpr (by
                    rcases mem_sinkEdgeSet.mp hx₀ with h | h
                    · exact Or.inl (Finset.mem_insert_of_mem h)
                    · exact Or.inr (Finset.mem_insert_of_mem h))
                have hE1 : (x₁, u) ∈ sinkEdgeSet n (insert ((true, u), some x₁) P) :=
                  mem_sinkEdgeSet.mpr (Or.inr (Finset.mem_insert_self _ _))
                exact hx1 (hv2.inFun u x₁ x₀ hE1 hE0)
            · intro hmem; exact False.elim (hmem (Finset.mem_univ (some x₀)))
          · -- `u` has NO incoming edge in `sinkEdgeSet n P`, and `u ∉ sinkIsoSet n P` (since `((true, u), none) ∉ P`)
            have huZ : u ∉ sinkIsoSet n P := fun h => hex none (mem_sinkIsoSet.mp h).2
            let k := (sinkEdgeSet n P).card
            let l := (sinkIsoSet n P).card
            let den₀ : ℚ := ∏ j ∈ Finset.range (k + l), ((n - j : Nat) : ℚ)
            let den₁ : ℚ := den₀ * ((n - (k + l) : Nat) : ℚ)
            have hden0 : den₀ ≠ 0 := prod_sub_pos (le_of_lt hkl)
            have hnk : ((n - (k + l) : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            have hden1 : den₁ ≠ 0 := mul_ne_zero hden0 hnk
            -- Value for `a = none`:
            have hnone : sinkWeight n (insert ((true, u), none) P) =
                ((-1 : ℚ) ^ (l + 1) * (Nat.factorial (l + 1) : ℚ)) / den₁ := by
              have hE : sinkEdgeSet n (insert ((true, u), none) P) = sinkEdgeSet n P := by
                ext ⟨x, y⟩; simp [sinkEdgeSet]
              have hZ : sinkIsoSet n (insert ((true, u), none) P) = insert u (sinkIsoSet n P) := by
                ext y; rw [Finset.mem_insert, mem_sinkIsoSet, mem_sinkIsoSet]
                constructor
                · rintro ⟨hy0, h⟩
                  rcases Finset.mem_insert.mp h with h1 | hP
                  · injection h1 with h11 _; cases h11; exact Or.inl rfl
                  · exact Or.inr ⟨hy0, hP⟩
                · rintro (rfl | ⟨hy0, hP⟩)
                  · exact ⟨hu0, Finset.mem_insert_self _ _⟩
                  · exact ⟨hy0, Finset.mem_insert_of_mem hP⟩
              have hv2 : SinkValid n (insert ((true, u), none) P) :=
                { unitOk := fun p hp => by
                    rcases Finset.mem_insert.mp hp with rfl | hpP
                    · simp [isSinkUnitZero]
                    · exact hv.unitOk p hpP
                  sameQ := fun p₁ h1 p₂ h2 heq => by
                    rcases Finset.mem_insert.mp h1 with rfl | h1P <;>
                      rcases Finset.mem_insert.mp h2 with rfl | h2P
                    · rfl
                    · exact False.elim (hex p₂.2 (by
                        have hp2 : (p₂.1, p₂.2) ∈ P := h2P; rw [← heq] at hp2; exact hp2))
                    · exact False.elim (hex p₁.2 (by
                        have hp1 : (p₁.1, p₁.2) ∈ P := h1P; rw [heq] at hp1; exact hp1))
                    · exact hv.sameQ p₁ h1P p₂ h2P heq
                  outFun := fun x y₁ y₂ h1 h2 => by rw [hE] at h1 h2; exact hv.outFun x y₁ y₂ h1 h2
                  inFun := fun y x₁ x₂ h1 h2 => by rw [hE] at h1 h2; exact hv.inFun y x₁ x₂ h1 h2
                  disjZ := fun x y h1 h2 => by
                    rw [hE] at h1; rw [hZ] at h2
                    rcases Finset.mem_insert.mp h2 with rfl | h2P
                    · exact hin ⟨x, h1⟩
                    · exact hv.disjZ x y h1 h2P
                  posV := fun x y h1 => by rw [hE] at h1; exact hv.posV x y h1
                  sizeOk := by
                    rw [hE, hZ, Finset.card_insert_of_notMem huZ]
                    omega }
              rw [sinkValid_true_weight hv2, hE, hZ, Finset.card_insert_of_notMem huZ, ← add_assoc,
                prod_range_succ_nat_cast]
            -- Value for `a = some x`: `x ∉ dom(E)` gives `((-1)^l * l!) / den₁`, else `0`!
            let domE := (sinkEdgeSet n P).image Prod.fst
            have hdomCard : domE.card = k := by
              rw [Finset.card_image_iff]
              rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
              dsimp only at heq; subst heq
              exact congrArg (x₁, ·) (hv.outFun x₁ y₁ y₂ h1 h2)
            have hsome : ∀ x : Fin (n + 1),
                sinkWeight n (insert ((true, u), some x) P) =
                  if x ∈ domE then 0
                  else ((-1 : ℚ) ^ l * (Nat.factorial l : ℚ)) / den₁ := by
              intro x
              by_cases hxdom : x ∈ domE
              · rw [ite_eq_left_iff.mpr fun h => absurd hxdom h]
                apply sinkValid_false_weight; intro hv2
                obtain ⟨⟨x', y'⟩, hmem, heq⟩ := Finset.mem_image.mp hxdom
                dsimp only at heq; subst heq
                have hyu : y' ≠ u := fun h => by subst h; exact hin ⟨x', hmem⟩
                have h1 : (x', y') ∈ sinkEdgeSet n (insert ((true, u), some x') P) :=
                  mem_sinkEdgeSet.mpr (by
                    rcases mem_sinkEdgeSet.mp hmem with h | h
                    · exact Or.inl (Finset.mem_insert_of_mem h)
                    · exact Or.inr (Finset.mem_insert_of_mem h))
                have h2 : (x', u) ∈ sinkEdgeSet n (insert ((true, u), some x') P) :=
                  mem_sinkEdgeSet.mpr (Or.inr (Finset.mem_insert_self _ _))
                exact hyu (hv2.outFun x' y' u h1 h2)
              · rw [ite_eq_right_iff.mpr fun h => absurd h hxdom]
                have hE : sinkEdgeSet n (insert ((true, u), some x) P) =
                    insert (x, u) (sinkEdgeSet n P) := by
                  ext ⟨x', y'⟩; rw [Finset.mem_insert, mem_sinkEdgeSet, mem_sinkEdgeSet]
                  constructor
                  · rintro (h | h)
                    · rcases Finset.mem_insert.mp h with h1 | hP
                      · cases h1
                      · exact Or.inr (Or.inl hP)
                    · rcases Finset.mem_insert.mp h with h1 | hP
                      · injection h1 with h11 h12; cases h11; cases h12; exact Or.inl rfl
                      · exact Or.inr (Or.inr hP)
                  · rintro (h | h)
                    · cases h; exact Or.inr (Finset.mem_insert_self _ _)
                    · rcases h with h | h <;>
                        [exact Or.inl (Finset.mem_insert_of_mem h); exact Or.inr (Finset.mem_insert_of_mem h)]
                have hZ : sinkIsoSet n (insert ((true, u), some x) P) = sinkIsoSet n P := by
                  ext y; simp [sinkIsoSet]
                have hnotE : (x, u) ∉ sinkEdgeSet n P := fun h => hin ⟨x, h⟩
                have hv2 : SinkValid n (insert ((true, u), some x) P) :=
                  { unitOk := fun p hp => by
                      rcases Finset.mem_insert.mp hp with rfl | hpP
                      · simp [isSinkUnitZero, hu0]
                      · exact hv.unitOk p hpP
                    sameQ := fun p₁ h1 p₂ h2 heq => by
                      rcases Finset.mem_insert.mp h1 with rfl | h1P <;>
                        rcases Finset.mem_insert.mp h2 with rfl | h2P
                      · rfl
                      · exact False.elim (hex p₂.2 (by
                          have hp2 : (p₂.1, p₂.2) ∈ P := h2P; rw [← heq] at hp2; exact hp2))
                      · exact False.elim (hex p₁.2 (by
                          have hp1 : (p₁.1, p₁.2) ∈ P := h1P; rw [heq] at hp1; exact hp1))
                      · exact hv.sameQ p₁ h1P p₂ h2P heq
                    outFun := fun x' y₁ y₂ h1 h2 => by
                      rw [hE] at h1 h2
                      rcases Finset.mem_insert.mp h1 with h1' | h1P <;>
                        rcases Finset.mem_insert.mp h2 with h2' | h2P
                      · cases h1'; cases h2'; rfl
                      · cases h1'; exact False.elim (hxdom (Finset.mem_image.mpr ⟨(x, y₂), h2P, rfl⟩))
                      · cases h2'; exact False.elim (hxdom (Finset.mem_image.mpr ⟨(x, y₁), h1P, rfl⟩))
                      · exact hv.outFun x' y₁ y₂ h1P h2P
                    inFun := fun y' x₁ x₂ h1 h2 => by
                      rw [hE] at h1 h2
                      rcases Finset.mem_insert.mp h1 with h1' | h1P <;>
                        rcases Finset.mem_insert.mp h2 with h2' | h2P
                      · cases h1'; cases h2'; rfl
                      · cases h1'; exact False.elim (hin ⟨x₂, h2P⟩)
                      · cases h2'; exact False.elim (hin ⟨x₁, h1P⟩)
                      · exact hv.inFun y' x₁ x₂ h1P h2P
                    disjZ := fun x' y' h1 h2 => by
                      rw [hE] at h1; rw [hZ] at h2
                      rcases Finset.mem_insert.mp h1 with h1' | h1P
                      · cases h1'; exact huZ h2
                      · exact hv.disjZ x' y' h1P h2
                    posV := fun x' y' h1 => by
                      rw [hE] at h1
                      rcases Finset.mem_insert.mp h1 with h1' | h1P
                      · cases h1'; exact hu0
                      · exact hv.posV x' y' h1P
                    sizeOk := by
                      rw [hE, hZ, Finset.card_insert_of_notMem hnotE]
                      omega }
                rw [sinkValid_true_weight hv2, hE, hZ, Finset.card_insert_of_notMem hnotE,
                  Nat.add_right_comm k 1 l, prod_range_succ_nat_cast]
            rw [Fintype.sum_option, hnone]
            have hsumSome : (∑ x : Fin (n + 1), sinkWeight n (insert ((true, u), some x) P)) =
                ((n + 1 - k : Nat) : ℚ) * (((-1 : ℚ) ^ l * (Nat.factorial l : ℚ)) / den₁) := by
              have hfilt : (Finset.univ.filter (fun x : Fin (n + 1) => x ∉ domE)).card = n + 1 - k := by
                have hfeq : Finset.univ.filter (fun x : Fin (n + 1) => x ∉ domE) = domEᶜ := by
                  ext y; simp
                rw [hfeq, Finset.card_compl, Fintype.card_fin, hdomCard]
              rw [Finset.sum_congr rfl fun x _ => hsome x, Finset.sum_ite, Finset.sum_const_zero,
                zero_add, Finset.sum_const, nsmul_eq_mul, hfilt]
            rw [hsumSome]
            have hk_le : k ≤ n + 1 := by omega
            have hfact : ((-1 : ℚ) ^ (l + 1) * (Nat.factorial (l + 1) : ℚ)) =
                -(((l + 1 : Nat) : ℚ) * ((-1 : ℚ) ^ l * (Nat.factorial l : ℚ))) := by
              rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]; ring
            have hdenP : sinkWeight n P = ((-1 : ℚ) ^ l * (Nat.factorial l : ℚ)) / den₀ :=
              sinkValid_true_weight hv
            rw [hfact, hdenP]
            have hsubNat : ((n + 1 - k : Nat) : ℚ) - ((l + 1 : Nat) : ℚ) =
                ((n - (k + l) : Nat) : ℚ) := by
              have : (n + 1 - k : Nat) ≥ l + 1 := by omega
              exact_mod_cast (by omega : (n + 1 - k) - (l + 1) = n - (k + l))
            dsimp only [den₁]
            field_simp [hden0, hnk]
            linarith [hsubNat]
      | false =>
        let _ : Decidable (∃ y₀, (u, y₀) ∈ sinkEdgeSet n P) := Classical.propDecidable _
        by_cases hout : ∃ y₀, (u, y₀) ∈ sinkEdgeSet n P
        · obtain ⟨y₀, hy₀⟩ := hout
          rw [Finset.sum_eq_single (some y₀)]
          · have hE : sinkEdgeSet n (insert ((false, u), some y₀) P) = sinkEdgeSet n P := by
              ext ⟨x, y⟩; rw [mem_sinkEdgeSet, mem_sinkEdgeSet]
              constructor
              · rintro (h | h)
                · rcases Finset.mem_insert.mp h with h1 | hP
                  · injection h1 with h11 h12; cases h11; cases h12
                    exact mem_sinkEdgeSet.mp hy₀
                  · exact Or.inl hP
                · rcases Finset.mem_insert.mp h with h1 | hP
                  · cases h1
                  · exact Or.inr hP
              · intro h; rcases h with h | h <;>
                  [exact Or.inl (Finset.mem_insert_of_mem h); exact Or.inr (Finset.mem_insert_of_mem h)]
            have hZ : sinkIsoSet n (insert ((false, u), some y₀) P) = sinkIsoSet n P := by
              ext y; simp [sinkIsoSet]
            have hv2 : SinkValid n (insert ((false, u), some y₀) P) :=
              { unitOk := fun p hp => by
                  rcases Finset.mem_insert.mp hp with rfl | hpP
                  · have hy0 : y₀ ≠ 0 := hv.posV u y₀ hy₀
                    simp [isSinkUnitZero, hy0]
                  · exact hv.unitOk p hpP
                sameQ := fun p₁ h1 p₂ h2 heq => by
                  rcases Finset.mem_insert.mp h1 with rfl | h1P <;>
                    rcases Finset.mem_insert.mp h2 with rfl | h2P
                  · rfl
                  · exact False.elim (hex p₂.2 (by
                      have hp2 : (p₂.1, p₂.2) ∈ P := h2P; rw [← heq] at hp2; exact hp2))
                  · exact False.elim (hex p₁.2 (by
                      have hp1 : (p₁.1, p₁.2) ∈ P := h1P; rw [heq] at hp1; exact hp1))
                  · exact hv.sameQ p₁ h1P p₂ h2P heq
                outFun := fun x y₁ y₂ h1 h2 => by rw [hE] at h1 h2; exact hv.outFun x y₁ y₂ h1 h2
                inFun := fun y x₁ x₂ h1 h2 => by rw [hE] at h1 h2; exact hv.inFun y x₁ x₂ h1 h2
                disjZ := fun x y h1 h2 => by rw [hE] at h1; rw [hZ] at h2; exact hv.disjZ x y h1 h2
                posV := fun x y h1 => by rw [hE] at h1; exact hv.posV x y h1
                sizeOk := by rw [hE, hZ]; exact hv.sizeOk }
            rw [sinkValid_true_weight hv, sinkValid_true_weight hv2, hE, hZ]
          · intro a _ hne
            apply sinkValid_false_weight
            intro hv2
            cases a with
            | none =>
              have hbad := hv2.unitOk ((false, u), none) (Finset.mem_insert_self _ _)
              simp [isSinkUnitZero] at hbad
            | some y₁ =>
              have hy1 : y₁ ≠ y₀ := fun h => hne (congrArg some h)
              have hE0 : (u, y₀) ∈ sinkEdgeSet n (insert ((false, u), some y₁) P) :=
                mem_sinkEdgeSet.mpr (by
                  rcases mem_sinkEdgeSet.mp hy₀ with h | h
                  · exact Or.inl (Finset.mem_insert_of_mem h)
                  · exact Or.inr (Finset.mem_insert_of_mem h))
              have hE1 : (u, y₁) ∈ sinkEdgeSet n (insert ((false, u), some y₁) P) :=
                mem_sinkEdgeSet.mpr (Or.inl (Finset.mem_insert_self _ _))
              exact hy1 (hv2.outFun u y₁ y₀ hE1 hE0)
          · intro hmem; exact False.elim (hmem (Finset.mem_univ (some y₀)))
        · -- `u` has no outgoing edge in `sinkEdgeSet n P`
          let k := (sinkEdgeSet n P).card
          let l := (sinkIsoSet n P).card
          let den₀ : ℚ := ∏ j ∈ Finset.range (k + l), ((n - j : Nat) : ℚ)
          let den₁ : ℚ := den₀ * ((n - (k + l) : Nat) : ℚ)
          have hden0 : den₀ ≠ 0 := prod_sub_pos (le_of_lt hkl)
          have hnk : ((n - (k + l) : Nat) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hden1 : den₁ ≠ 0 := mul_ne_zero hden0 hnk
          let ranE := (sinkEdgeSet n P).image Prod.snd
          have hranCard : ranE.card = k := by
            rw [Finset.card_image_iff]
            rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
            dsimp only at heq; subst heq
            exact congrArg (·, y₁) (hv.inFun y₁ x₁ x₂ h1 h2)
          let badY := insert (0 : Fin (n + 1)) (ranE ∪ sinkIsoSet n P)
          have h0ran : (0 : Fin (n + 1)) ∉ ranE := fun h => by
            obtain ⟨⟨x, _⟩, hmem, heq⟩ := Finset.mem_image.mp h
            dsimp only at heq; exact hv.posV x 0 (heq ▸ hmem) rfl
          have h0Z : (0 : Fin (n + 1)) ∉ sinkIsoSet n P := fun h => (mem_sinkIsoSet.mp h).1 rfl
          have hdisjRZ : Disjoint ranE (sinkIsoSet n P) := by
            rw [Finset.disjoint_left]
            intro y hyR hyZ
            obtain ⟨⟨x, y₀⟩, hmem, heq⟩ := Finset.mem_image.mp hyR
            dsimp only at heq; subst heq
            exact hv.disjZ x y₀ hmem hyZ
          have hbadCard : badY.card = 1 + k + l := by
            dsimp only [badY]
            have h0u : (0 : Fin (n + 1)) ∉ ranE ∪ sinkIsoSet n P := by
              rw [Finset.mem_union]; rintro (h | h) <;> [exact h0ran h; exact h0Z h]
            rw [Finset.card_insert_of_notMem h0u, Finset.card_union_of_disjoint hdisjRZ, hranCard]
            omega
          have hnone : sinkWeight n (insert ((false, u), none) P) = 0 := by
            apply sinkValid_false_weight; intro hv2
            have hbad := hv2.unitOk ((false, u), none) (Finset.mem_insert_self _ _)
            simp [isSinkUnitZero] at hbad
          have hsome : ∀ y : Fin (n + 1),
              sinkWeight n (insert ((false, u), some y) P) =
                if y ∈ badY then 0
                else ((-1 : ℚ) ^ l * (Nat.factorial l : ℚ)) / den₁ := by
            intro y
            by_cases hyb : y ∈ badY
            · rw [ite_eq_left_iff.mpr fun h => absurd hyb h]
              apply sinkValid_false_weight; intro hv2
              rcases Finset.mem_insert.mp hyb with rfl | hyu
              · have hbad := hv2.unitOk ((false, u), some 0) (Finset.mem_insert_self _ _)
                simp [isSinkUnitZero] at hbad
              · rcases Finset.mem_union.mp hyu with hyR | hyZ
                · obtain ⟨⟨x', y₀⟩, hmem, heq⟩ := Finset.mem_image.mp hyR
                  dsimp only at heq; subst heq
                  have hxu : x' ≠ u := fun h => by subst h; exact hout ⟨y₀, hmem⟩
                  have h1 : (x', y₀) ∈ sinkEdgeSet n (insert ((false, u), some y₀) P) :=
                    mem_sinkEdgeSet.mpr (by
                      rcases mem_sinkEdgeSet.mp hmem with h | h
                      · exact Or.inl (Finset.mem_insert_of_mem h)
                      · exact Or.inr (Finset.mem_insert_of_mem h))
                  have h2 : (u, y₀) ∈ sinkEdgeSet n (insert ((false, u), some y₀) P) :=
                    mem_sinkEdgeSet.mpr (Or.inl (Finset.mem_insert_self _ _))
                  exact hxu (hv2.inFun y₀ x' u h1 h2)
                · have hE : (u, y) ∈ sinkEdgeSet n (insert ((false, u), some y) P) :=
                    mem_sinkEdgeSet.mpr (Or.inl (Finset.mem_insert_self _ _))
                  have hZ : y ∈ sinkIsoSet n (insert ((false, u), some y) P) :=
                    mem_sinkIsoSet.mpr ⟨(mem_sinkIsoSet.mp hyZ).1,
                      Finset.mem_insert_of_mem (mem_sinkIsoSet.mp hyZ).2⟩
                  exact hv2.disjZ u y hE hZ
            · rw [ite_eq_right_iff.mpr fun h => absurd h hyb]
              have hy0 : y ≠ 0 := fun h => hyb (h ▸ Finset.mem_insert_self _ _)
              have hyR : y ∉ ranE := fun h => hyb (Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
              have hyZ : y ∉ sinkIsoSet n P :=
                fun h => hyb (Finset.mem_insert_of_mem (Finset.mem_union_right _ h))
              have hE : sinkEdgeSet n (insert ((false, u), some y) P) =
                  insert (u, y) (sinkEdgeSet n P) := by
                ext ⟨x', y'⟩; rw [Finset.mem_insert, mem_sinkEdgeSet, mem_sinkEdgeSet]
                constructor
                · rintro (h | h)
                  · rcases Finset.mem_insert.mp h with h1 | hP
                    · injection h1 with h11 h12; cases h11; cases h12; exact Or.inl rfl
                    · exact Or.inr (Or.inl hP)
                  · rcases Finset.mem_insert.mp h with h1 | hP
                    · cases h1
                    · exact Or.inr (Or.inr hP)
                · rintro (h | h)
                  · cases h; exact Or.inl (Finset.mem_insert_self _ _)
                  · rcases h with h | h <;>
                      [exact Or.inl (Finset.mem_insert_of_mem h); exact Or.inr (Finset.mem_insert_of_mem h)]
              have hZ : sinkIsoSet n (insert ((false, u), some y) P) = sinkIsoSet n P := by
                ext z; simp [sinkIsoSet]
              have hnotE : (u, y) ∉ sinkEdgeSet n P := fun h => hout ⟨y, h⟩
              have hv2 : SinkValid n (insert ((false, u), some y) P) :=
                { unitOk := fun p hp => by
                    rcases Finset.mem_insert.mp hp with rfl | hpP
                    · simp [isSinkUnitZero, hy0]
                    · exact hv.unitOk p hpP
                  sameQ := fun p₁ h1 p₂ h2 heq => by
                    rcases Finset.mem_insert.mp h1 with rfl | h1P <;>
                      rcases Finset.mem_insert.mp h2 with rfl | h2P
                    · rfl
                    · exact False.elim (hex p₂.2 (by
                        have hp2 : (p₂.1, p₂.2) ∈ P := h2P; rw [← heq] at hp2; exact hp2))
                    · exact False.elim (hex p₁.2 (by
                        have hp1 : (p₁.1, p₁.2) ∈ P := h1P; rw [heq] at hp1; exact hp1))
                    · exact hv.sameQ p₁ h1P p₂ h2P heq
                  outFun := fun x' y₁ y₂ h1 h2 => by
                    rw [hE] at h1 h2
                    rcases Finset.mem_insert.mp h1 with h1' | h1P <;>
                      rcases Finset.mem_insert.mp h2 with h2' | h2P
                    · cases h1'; cases h2'; rfl
                    · cases h1'; exact False.elim (hout ⟨y₂, h2P⟩)
                    · cases h2'; exact False.elim (hout ⟨y₁, h1P⟩)
                    · exact hv.outFun x' y₁ y₂ h1P h2P
                  inFun := fun y' x₁ x₂ h1 h2 => by
                    rw [hE] at h1 h2
                    rcases Finset.mem_insert.mp h1 with h1' | h1P <;>
                      rcases Finset.mem_insert.mp h2 with h2' | h2P
                    · cases h1'; cases h2'; rfl
                    · cases h1'; exact False.elim (hyR (Finset.mem_image.mpr ⟨(x₂, y), h2P, rfl⟩))
                    · cases h2'; exact False.elim (hyR (Finset.mem_image.mpr ⟨(x₁, y), h1P, rfl⟩))
                    · exact hv.inFun y' x₁ x₂ h1P h2P
                  disjZ := fun x' y' h1 h2 => by
                    rw [hE] at h1; rw [hZ] at h2
                    rcases Finset.mem_insert.mp h1 with h1' | h1P
                    · cases h1'; exact hyZ h2
                    · exact hv.disjZ x' y' h1P h2
                  posV := fun x' y' h1 => by
                    rw [hE] at h1
                    rcases Finset.mem_insert.mp h1 with h1' | h1P
                    · cases h1'; exact hy0
                    · exact hv.posV x' y' h1P
                  sizeOk := by
                    rw [hE, hZ, Finset.card_insert_of_notMem hnotE]
                    omega }
              rw [sinkValid_true_weight hv2, hE, hZ, Finset.card_insert_of_notMem hnotE,
                Nat.add_right_comm k 1 l, prod_range_succ_nat_cast]
          rw [Fintype.sum_option, hnone, zero_add]
          have hfilt : (Finset.univ.filter (fun y : Fin (n + 1) => y ∉ badY)).card =
              n + 1 - badY.card := by
            have hfeq : Finset.univ.filter (fun y : Fin (n + 1) => y ∉ badY) = badYᶜ := by
              ext y; simp
            rw [hfeq, Finset.card_compl, Fintype.card_fin]
          rw [Finset.sum_congr rfl fun y _ => hsome y, Finset.sum_ite, Finset.sum_const_zero,
            zero_add, Finset.sum_const, nsmul_eq_mul, hfilt, hbadCard]
          have hsubN : n + 1 - (1 + k + l) = n - (k + l) := by omega
          have hdenP : sinkWeight n P = ((-1 : ℚ) ^ l * (Nat.factorial l : ℚ)) / den₀ := by
            rw [sinkValid_true_weight hv]
          rw [hsubN, hdenP]
          dsimp only [den₁]
          field_simp [hden0, hnk]
  · -- `¬ SinkValid n P`: every `insert (q, a) P` is also invalid!
    rw [sinkValid_false_weight hv]
    symm
    exact Finset.sum_eq_zero fun a _ =>
      sinkValid_false_weight fun hv2 => hv (sinkValid_antimono (Finset.subset_insert _ _) hv2)

private theorem sinkEval_mul_var_unitZero_zero {n : Nat}
    (g : MvPolynomial (Fin (sinkLineVarCount n)) ℚ) (q : Bool × Fin (n + 1))
    (a : Option (Fin (n + 1))) (huz : isSinkUnitZero (q, a) = true) :
    sinkEval n (g * (AlgCircuit.var ℚ (sinkLineVar n q a)).toMvPoly) = 0 := by
  have heq : (AlgCircuit.var ℚ (sinkLineVar n q a)).toMvPoly = MvPolynomial.X (sinkLineVar n q a) := by
    unfold AlgCircuit.toMvPoly; simp
  rw [heq, sinkEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul, sinkEval_monomial, one_mul, mul_eq_zero]
  right
  apply sinkValid_false_weight
  intro hv
  have hbad := hv.unitOk (q, a) (mem_sinkMonP_add_single_self n m q a)
  rw [huz] at hbad; cases hbad

private theorem sinkEval_mul_conflict_zero {n : Nat}
    (g : MvPolynomial (Fin (sinkLineVarCount n)) ℚ)
    (p₁ p₂ : (Bool × Fin (n + 1)) × Option (Fin (n + 1)))
    (hbad : ∀ P : Finset ((Bool × Fin (n + 1)) × Option (Fin (n + 1))),
      p₁ ∈ P → p₂ ∈ P → ¬ SinkValid n P) :
    sinkEval n (g * (sinkLineConflictCircuit n p₁ p₂).toMvPoly) = 0 := by
  have heq : (sinkLineConflictCircuit n p₁ p₂).toMvPoly =
      MvPolynomial.X (sinkLineVar n p₁.1 p₁.2) * MvPolynomial.X (sinkLineVar n p₂.1 p₂.2) := by
    unfold AlgCircuit.toMvPoly; exact sinkLineConflictCircuit_evalHom _ p₁ p₂ _
  rw [heq, sinkEval_mul_eq_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [MvPolynomial.X, MvPolynomial.X, ← mul_assoc, MvPolynomial.monomial_mul_monomial,
    MvPolynomial.monomial_mul_monomial, one_mul, one_mul, sinkEval_monomial, one_mul, mul_eq_zero]
  right
  apply sinkValid_false_weight
  have hm := mem_sinkMonP_add_two_self n m p₁ p₂
  exact hbad _ hm.1 hm.2

private theorem totalDegree_sinkLinePartitionCircuit_eq_one (n : Nat) (q : Bool × Fin (n + 1)) :
    (sinkLinePartitionCircuit n q).toMvPoly.totalDegree = 1 ∧
      (sinkLinePartitionCircuit n q).toMvPoly ≠ 0 := by
  have hle := totalDegree_sinkLinePartitionCircuit_le_one n q
  have heval : ∀ f : Fin (sinkLineVarCount n) → ℚ,
      MvPolynomial.eval f (sinkLinePartitionCircuit n q).toMvPoly =
        1 - ((sinkLineAnsList n).map fun a => f (sinkLineVar n q a)).sum := by
    intro f
    unfold AlgCircuit.toMvPoly
    rw [evalHom_sinkLinePartitionCircuit]
    simp only [map_sub, map_one, map_list_sum, List.map_map, Function.comp_def, MvPolynomial.eval_X]
  have hne0 : (sinkLinePartitionCircuit n q).toMvPoly ≠ 0 := by
    intro h0
    have he0 := congrArg (MvPolynomial.eval (fun _ => (0 : ℚ))) h0
    rw [heval, map_zero] at he0
    simp only [List.map_const', List.sum_replicate, smul_zero, sub_zero] at he0
    exact one_ne_zero he0
  have hge1 : 1 ≤ (sinkLinePartitionCircuit n q).toMvPoly.totalDegree := by
    by_contra hlt
    have htd0 : (sinkLinePartitionCircuit n q).toMvPoly.totalDegree = 0 := by omega
    have hconst : (sinkLinePartitionCircuit n q).toMvPoly =
        MvPolynomial.C ((sinkLinePartitionCircuit n q).toMvPoly.coeff 0) :=
      MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp htd0
    have hv0 : MvPolynomial.eval (fun _ => (0 : ℚ)) (sinkLinePartitionCircuit n q).toMvPoly =
        MvPolynomial.eval (fun _ => (1 : ℚ)) (sinkLinePartitionCircuit n q).toMvPoly := by
      rw [hconst, MvPolynomial.eval_C, MvPolynomial.eval_C]
    rw [heval, heval] at hv0
    simp only [List.map_const', List.sum_replicate, smul_zero, sub_zero,
      nsmul_eq_mul, mul_one, sinkLineAnsList, List.length_cons, List.length_map,
      List.length_finRange] at hv0
    have h1 : (1 : ℚ) ≠ 1 - ((n + 1 + 1 : Nat) : ℚ) := by
      intro he; have hnn : ((n + 2 : Nat) : ℚ) = 0 := by linarith
      exact Nat.cast_ne_zero.mpr (by omega) hnn
    exact h1 hv0
  exact ⟨by omega, hne0⟩

/-- **BCEIP `Ω(n)` Rational Nullstellensatz Lower Bound on `SinkOfLine` (`PPADS`):**
Every `NSProof ℚ (sinkLineNSAxioms n)` has degree at least `n`. -/
theorem sinkLine_ns_degree_lower_bound {n : Nat}
    (π : NSProof ℚ (sinkLineNSAxioms n)) : n ≤ π.degree := by
  by_contra hlt
  have hdeg : π.degree + 1 ≤ n := by omega
  let axs := sinkLineNSAxioms n
  have hsum := π.sum_eq_one MvPolynomial.C MvPolynomial.X
  have hsp : ∀ p' : SparsePoly ℚ (sinkLineVarCount n),
      SparsePoly.evalHom MvPolynomial.C p' MvPolynomial.X = sparsePolyToMvPoly p' :=
    fun _ => rfl
  have hax : ∀ j : Fin axs.length,
      (axs[j.val]'j.isLt).evalHom MvPolynomial.C MvPolynomial.X = (axs[j.val]'j.isLt).toMvPoly :=
    fun _ => rfl
  have hsum' : ((List.finRange axs.length).map fun j =>
      sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        (axs[j.val]'j.isLt).toMvPoly).sum +
      ((List.finRange (sinkLineVarCount n)).map fun i =>
        sparsePolyToMvPoly (π.boolPolys i) *
          (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum = 1 := hsum
  have heval := congrArg (sinkEval n) hsum'
  rw [sinkEval_one, map_add] at heval
  have haxZero : ∀ j : Fin axs.length,
      sinkEval n (sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        (axs[j.val]'j.isLt).toMvPoly) = 0 := by
    intro j
    let p := sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))
    change sinkEval n (p * (axs[j.val]'j.isLt).toMvPoly) = 0
    have hmem : axs[j.val]'j.isLt ∈ sinkLineNSAxioms n := List.getElem_mem j.isLt
    dsimp only [sinkLineNSAxioms] at hmem
    rcases List.mem_append.mp hmem with h1 | hin
    · rcases List.mem_append.mp h1 with h2 | hout
      · rcases List.mem_append.mp h2 with h3 | hedge
        · rcases List.mem_append.mp h3 with h4 | hsame
          · rcases List.mem_append.mp h4 with huz | hpart
            · rcases List.mem_append.mp huz with h12 | ht0
              · rcases List.mem_append.mp h12 with hnone | hzero
                · obtain ⟨u, _, hu⟩ := List.mem_map.mp hnone
                  rw [← hu]
                  exact sinkEval_mul_var_unitZero_zero p (false, u) none (by simp [isSinkUnitZero])
                · obtain ⟨u, _, hu⟩ := List.mem_map.mp hzero
                  rw [← hu]
                  exact sinkEval_mul_var_unitZero_zero p (false, u) (some 0) (by simp [isSinkUnitZero])
              · obtain ⟨u, _, hu⟩ := List.mem_map.mp ht0
                rw [← hu]
                exact sinkEval_mul_var_unitZero_zero p (true, 0) (some u) (by simp [isSinkUnitZero])
            · obtain ⟨q, _, hq⟩ := List.mem_map.mp hpart
              have hq' : sinkLinePartitionCircuit n q = axs[j.val] := hq
              rw [← hq']
              by_cases hp0 : p = 0
              · rw [hp0, zero_mul, map_zero]
              · obtain ⟨htd, hane⟩ := totalDegree_sinkLinePartitionCircuit_eq_one n q
                have haxDeg := π.axDeg_le_degree j hp0 (by change axs[j.val].toMvPoly ≠ 0; rw [← hq']; exact hane)
                change (sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt))).totalDegree +
                    axs[j.val].toMvPoly.totalDegree ≤ π.degree at haxDeg
                rw [← hq', htd] at haxDeg
                dsimp only [p] at haxDeg ⊢
                exact sinkEval_mul_part_zero _ q (by omega)
          · obtain ⟨q, _, hq1⟩ := List.mem_flatMap.mp hsame
            obtain ⟨a₁, _, hq2⟩ := List.mem_flatMap.mp hq1
            obtain ⟨a₂, ha₂, hq3⟩ := List.mem_map.mp hq2
            have hne : a₁ ≠ a₂ := of_decide_eq_true (List.mem_filter.mp ha₂).2
            rw [← hq3]
            exact sinkEval_mul_conflict_zero p (q, a₁) (q, a₂) fun P h1 h2 hv =>
              hne (Option.some.inj (congrArg some (hv.sameQ _ h1 _ h2 rfl)))
        · obtain ⟨u, _, h1⟩ := List.mem_flatMap.mp hedge
          obtain ⟨v, _, h2⟩ := List.mem_flatMap.mp h1
          obtain ⟨b, hb, h3⟩ := List.mem_map.mp h2
          have hne : b ≠ some u := of_decide_eq_true (List.mem_filter.mp hb).2
          rw [← h3]
          exact sinkEval_mul_conflict_zero p ((false, u), some v) ((true, v), b) fun P h1 h2 hv => by
            cases b with
            | none =>
              by_cases hv0 : v = 0
              · subst hv0
                have hu0 := hv.unitOk ((false, u), some 0) h1
                simp [isSinkUnitZero] at hu0
              · exact hv.disjZ u v (mem_sinkEdgeSet.mpr (Or.inl h1)) (mem_sinkIsoSet.mpr ⟨hv0, h2⟩)
            | some u' =>
              have huu : u' ≠ u := fun h => hne (congrArg some h)
              exact huu (hv.inFun v u' u (mem_sinkEdgeSet.mpr (Or.inr h2))
                (mem_sinkEdgeSet.mpr (Or.inl h1)))
      · obtain ⟨u₁, _, h1⟩ := List.mem_flatMap.mp hout
        obtain ⟨u₂, hu₂, h2⟩ := List.mem_flatMap.mp h1
        obtain ⟨v, _, h3⟩ := List.mem_map.mp h2
        have hne : u₁ ≠ u₂ := of_decide_eq_true (List.mem_filter.mp hu₂).2
        rw [← h3]
        exact sinkEval_mul_conflict_zero p ((false, u₁), some v) ((false, u₂), some v) fun P h1 h2 hv =>
          hne (hv.inFun v u₁ u₂ (mem_sinkEdgeSet.mpr (Or.inl h1)) (mem_sinkEdgeSet.mpr (Or.inl h2)))
    · obtain ⟨v₁, _, h1⟩ := List.mem_flatMap.mp hin
      obtain ⟨v₂, hv₂, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨u, _, h3⟩ := List.mem_map.mp h2
      have hne : v₁ ≠ v₂ := of_decide_eq_true (List.mem_filter.mp hv₂).2
      rw [← h3]
      exact sinkEval_mul_conflict_zero p ((true, v₁), some u) ((true, v₂), some u) fun P h1 h2 hv =>
        hne (hv.outFun u v₁ v₂ (mem_sinkEdgeSet.mpr (Or.inr h1)) (mem_sinkEdgeSet.mpr (Or.inr h2)))
  have hsumAx0 : sinkEval n ((List.finRange axs.length).map fun j =>
      sparsePolyToMvPoly (π.axPolys[j.val]'(by rw [π.axLen]; exact j.isLt)) *
        (axs[j.val]'j.isLt).toMvPoly).sum = 0 := by
    rw [map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
    exact haxZero j
  have hsumBool0 : sinkEval n ((List.finRange (sinkLineVarCount n)).map fun i =>
      sparsePolyToMvPoly (π.boolPolys i) * (MvPolynomial.X i ^ 2 - MvPolynomial.X i)).sum = 0 := by
    rw [map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact sinkEval_mul_bool_zero n _ i
  rw [hsumAx0, hsumBool0, add_zero] at heval
  exact zero_ne_one heval
