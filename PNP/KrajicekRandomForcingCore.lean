/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PV1BoundedArithmetic
import PNP.BussS12WitnessingCore
import PNP.BussS12Witnessing

/-!
# Krajíček's Forcing with Random Variables: Core Boolean-Valued Algebra & Witnessing

This module mechanizes the core foundations of Jan Krajíček's *Forcing with Random Variables and
Proof Complexity* (Cambridge University Press, 2011, Chapters 1–4) in pure finite `Nat` arithmetic
without real numbers or measure theory:

## Architecture

1. **Section 1 — Finite Sample Spaces, Exact Counting & Asymptotically Negligible Ideal (`ℬ_F`):**
   - Defines sequences of nonempty finite sample spaces `SampleSpaceSeq`, random variables `RV Ω`,
     and Boolean events `Event Ω` with exact recursive counting `countFin` / `sumFin` / `errorCount`.
   - Defines both the finite-stage quantitative error bound `ErrorFractionLe` and the asymptotic
     super-polynomial negligibility ideal `Negligible E` (`Pr[E_n] = o(n^{-k})` for all `k : Nat`,
     expressed purely as `errorCount E n * (n + 2)^k ≤ size n`).
   - Proves that `Negligible` is a proper Boolean ideal (`negligible_false`, `not_negligible_true`,
     `negligible_subset`, `negligible_union`, `negligible_bigUnion`, `negligible_of_poly_over_exp`),
     that event equivalence modulo negligible sets `EventEqModNeg` is a Boolean congruence, and
     constructs the complete quotient Boolean algebra `QuotEvent Ω` (`ℬ_F`) together with the
     co-negligible filter `CoNegligible` and its finite-intersection property (`coNegligible_fip`).
2. **Section 2 — `PV₁`-Closed Random-Variable Families `K(F)` & Join/Meet Witnessing:**
   - Defines `RVFamily Ω` as a family of random variables closed under pointwise application of
     every pure Cobham `PV₁` function `PV1Func false k` (hence all constants, `PV1Term`s, and
     `if-then-else` case-splits over `PV₁` and `Σ₀ᵇ` predicates).
   - Proves exact finite join/meet witnessing (`witness_join_exact`, `witness_join_preserves_truth`,
     `witness_join_sigma0b_exact`, `witness_join_sigma0b_preserves_truth`,
     `witness_meet_preserves_falsity`) and asymptotic diagonal join witnessing
     (`countable_witness_join` under `DiagClosed`).
3. **Section 3 — Boolean-Valued Semantics `⟦φ⟧_{K(F)}`, Forcing Soundness & Witnessing:**
   - Defines pointwise Boolean-valued evaluation `bvEval` (`PV1QFFormula false`) and
     `bvEvalSigma0b` (`BussForm`), together with exact forcing `ForcesQF`, existential witnessing
     `ForcesExists`, quantitative `ε`-forcing `ForcesQFEps`, and bounded-formula forcing
     `ForcesSigma0b` / `ForcesBoundedExists` / `ForcesSat`.
   - Proves **Theorem 1 (`krajicek_pv1_forcing_soundness`)**: every `PV₁` + `PIND` sequent theorem
     (`PV1SeqProof false`) holds pointwise with zero error (`Pr = 1`) in every `K(F)`, together
     with quantitative `ε`-forcing soundness (`krajicek_pv1_eps_forcing_soundness`) and existential
     witnessing (`krajicek_pv1_seq_witnessing_in_KF`).
   - Proves **Theorem 2 (`krajicek_kpt_witnessing_in_KF`, `krajicek_s12_forcing_witnessing`)**:
     every `PV₁`-, `S¹₂`-, or `IS¹₂`-provable `∀Σ₁ᵇ` statement is constructively witnessed by an
     element of `F` with zero error, yielding the pure `K(F)` countermodel independence criterion
     (`kf_pure_countermodel_implies_unprovable`).
-/

namespace PNP.KrajicekRandomForcing

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ## Section 1: Finite Sample Spaces, Counting, Negligible Ideal & Quotient Algebra `ℬ_F` -/

/-- A sequence of nonempty finite sample spaces `Ω_n = Fin (size n)`. -/
structure SampleSpaceSeq where
  -- Cardinality `|Ω_n|` of the `n`-th finite sample space.
  size : Nat → Nat
  -- Each finite sample space `Ω_n` is nonempty.
  size_pos : ∀ n : Nat, 0 < size n

/-- A natural-number random variable over a sample-space sequence `Ω`. -/
abbrev RV (Ω : SampleSpaceSeq) : Type := ∀ n : Nat, Fin (Ω.size n) → Nat

/-- A Boolean event (measurable subset) over a sample-space sequence `Ω`. -/
abbrev Event (Ω : SampleSpaceSeq) : Type := ∀ n : Nat, Fin (Ω.size n) → Bool

/-- The empty event (`false` everywhere). -/
def Event.bot (Ω : SampleSpaceSeq) : Event Ω := fun _ _ => false

/-- The full event (`true` everywhere). -/
def Event.top (Ω : SampleSpaceSeq) : Event Ω := fun _ _ => true

/-- Pointwise Boolean complement `Eᶜ`. -/
def Event.compl {Ω : SampleSpaceSeq} (E : Event Ω) : Event Ω := fun n ω => !(E n ω)

/-- Pointwise Boolean intersection `E₁ ∩ E₂`. -/
def Event.inter {Ω : SampleSpaceSeq} (E₁ E₂ : Event Ω) : Event Ω :=
  fun n ω => E₁ n ω && E₂ n ω

/-- Pointwise Boolean union `E₁ ∪ E₂`. -/
def Event.union {Ω : SampleSpaceSeq} (E₁ E₂ : Event Ω) : Event Ω :=
  fun n ω => E₁ n ω || E₂ n ω

/-- Pointwise Boolean implication `E₁ → E₂`. -/
def Event.imp {Ω : SampleSpaceSeq} (E₁ E₂ : Event Ω) : Event Ω :=
  fun n ω => !(E₁ n ω) || E₂ n ω

/-- Pointwise Boolean symmetric difference `E₁ △ E₂`. -/
def Event.symDiff {Ω : SampleSpaceSeq} (E₁ E₂ : Event Ω) : Event Ω :=
  fun n ω => xor (E₁ n ω) (E₂ n ω)

/-- Pointwise set difference `E₁ \ E₂`. -/
def Event.diff {Ω : SampleSpaceSeq} (E₁ E₂ : Event Ω) : Event Ω :=
  fun n ω => E₁ n ω && !(E₂ n ω)

/-- Pointwise subset inclusion `E₁ ⊆ E₂`. -/
def Event.sub {Ω : SampleSpaceSeq} (E₁ E₂ : Event Ω) : Prop :=
  ∀ (n : Nat) (ω : Fin (Ω.size n)), E₁ n ω = true → E₂ n ω = true

/-- Finite union over a list of events. -/
def Event.bigUnion {Ω : SampleSpaceSeq} (Es : List (Event Ω)) : Event Ω :=
  fun n ω => Es.any (fun E => E n ω)

/-- Finite intersection over a list of events. -/
def Event.bigInter {Ω : SampleSpaceSeq} (Es : List (Event Ω)) : Event Ω :=
  fun n ω => Es.all (fun E => E n ω)

/-- Exact count of elements `i : Fin m` satisfying a Boolean predicate `p`. -/
def countFin : ∀ {m : Nat}, (Fin m → Bool) → Nat
  | 0, _ => 0
  | _ + 1, p => (if p 0 then 1 else 0) + countFin (fun i => p i.succ)

/-- Exact sum of `f : Fin m → Nat` over all indices in `Fin m`. -/
def sumFin : ∀ {m : Nat}, (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + sumFin (fun i => f i.succ)

/-- Exact count of `false`-constant predicate is `0`. -/
@[simp] theorem countFin_false : ∀ (m : Nat), countFin (fun _ : Fin m => false) = 0
  | 0 => rfl
  | m + 1 => by simp only [countFin, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, countFin_false m]

/-- Exact count of `true`-constant predicate is `m`. -/
@[simp] theorem countFin_true : ∀ (m : Nat), countFin (fun _ : Fin m => true) = m
  | 0 => rfl
  | m + 1 => by
      simp only [countFin, ↓reduceIte, countFin_true m]
      omega

/-- Exact count is bounded above by the domain size `m`. -/
theorem countFin_le : ∀ {m : Nat} (p : Fin m → Bool), countFin p ≤ m
  | 0, _ => Nat.le_refl 0
  | m + 1, p => by
      have ih := countFin_le (fun i : Fin m => p i.succ)
      simp only [countFin]
      cases p 0 <;> simp <;> omega

/-- Extensionality of `countFin`. -/
theorem countFin_eq_of_ext :
    ∀ {m : Nat} {p q : Fin m → Bool}, (∀ i, p i = q i) → countFin p = countFin q
  | 0, _, _, _ => rfl
  | _ + 1, p, q, h => by
      simp only [countFin, h 0, countFin_eq_of_ext (fun i => h i.succ)]

/-- Monotonicity of `countFin`. -/
theorem countFin_mono :
    ∀ {m : Nat} {p q : Fin m → Bool},
      (∀ i, p i = true → q i = true) → countFin p ≤ countFin q
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, p, q, h => by
      have ih := countFin_mono (fun i hi => h i.succ hi)
      simp only [countFin]
      cases hp : p 0 with
      | false =>
          cases q 0 <;> simp <;> omega
      | true =>
          have hq := h 0 hp
          simp only [hq, ↓reduceIte]
          omega

/-- Finite union bound for `countFin`. -/
theorem countFin_union_le :
    ∀ {m : Nat} (p q : Fin m → Bool),
      countFin (fun i => p i || q i) ≤ countFin p + countFin q
  | 0, _, _ => Nat.le_refl 0
  | _ + 1, p, q => by
      have ih := countFin_union_le (fun i => p i.succ) (fun i => q i.succ)
      simp only [countFin]
      by_cases hp : p 0 = true <;> by_cases hq : q 0 = true <;> simp [hp, hq] <;> omega

/-- Exact complement identity `countFin (!p) + countFin p = m`. -/
theorem countFin_compl :
    ∀ {m : Nat} (p : Fin m → Bool), countFin (fun i => !(p i)) + countFin p = m
  | 0, _ => rfl
  | m + 1, p => by
      have ih := countFin_compl (fun i : Fin m => p i.succ)
      simp only [countFin]
      by_cases hp : p 0 = true <;> simp [hp] <;> omega

/-- `countFin p = 0` iff `p` is identically `false`. -/
theorem countFin_eq_zero_iff :
    ∀ {m : Nat} (p : Fin m → Bool), countFin p = 0 ↔ ∀ i, p i = false
  | 0, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | _ + 1, p => by
      constructor
      · intro h i
        simp only [countFin] at h
        have h0 : p 0 = false := by
          cases hp : p 0
          · rfl
          · simp only [hp, ↓reduceIte] at h; omega
        have hrest : countFin (fun j => p j.succ) = 0 := by
          simp only [h0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h; exact h
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact (countFin_eq_zero_iff (fun r => p r.succ)).mp hrest j
      · intro h
        simp only [countFin, h 0, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact (countFin_eq_zero_iff (fun r => p r.succ)).mpr (fun j => h j.succ)

/-- If some index satisfies `p`, then `0 < countFin p`. -/
theorem countFin_pos_of_exists {m : Nat} {p : Fin m → Bool} (h : ∃ i, p i = true) :
    0 < countFin p := by
  rcases h with ⟨i, hi⟩
  by_cases hz : countFin p = 0
  · have hf := (countFin_eq_zero_iff p).mp hz i
    rw [hi] at hf; cases hf
  · omega

/-- If `0 < countFin p`, then some index satisfies `p`. -/
theorem countFin_exists_of_pos :
    ∀ {m : Nat} {p : Fin m → Bool}, 0 < countFin p → ∃ i, p i = true
  | 0, _, h => by simp only [countFin] at h; omega
  | _ + 1, p, h => by
      cases hp : p 0 with
      | true => exact ⟨0, hp⟩
      | false =>
          simp only [countFin, hp, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h
          obtain ⟨j, hj⟩ := countFin_exists_of_pos h
          exact ⟨j.succ, hj⟩

/-- If `countFin p < m`, then some index falsifies `p`. -/
theorem countFin_exists_false_of_lt {m : Nat} {p : Fin m → Bool} (h : countFin p < m) :
    ∃ i, p i = false := by
  have hc := countFin_compl p
  have hpos : 0 < countFin (fun i => !(p i)) := by omega
  obtain ⟨i, hi⟩ := countFin_exists_of_pos hpos
  exact ⟨i, by cases hp : p i <;> simp_all⟩

/-- Extensionality of `sumFin`. -/
theorem sumFin_eq_of_ext :
    ∀ {m : Nat} {f g : Fin m → Nat}, (∀ i, f i = g i) → sumFin f = sumFin g
  | 0, _, _, _ => rfl
  | _ + 1, f, g, h => by
      simp only [sumFin, h 0, sumFin_eq_of_ext (fun i => h i.succ)]

/-- Monotonicity of `sumFin`. -/
theorem sumFin_mono :
    ∀ {m : Nat} {f g : Fin m → Nat}, (∀ i, f i ≤ g i) → sumFin f ≤ sumFin g
  | 0, _, _, _ => Nat.le_refl 0
  | _ + 1, f, g, h => by
      have ih := sumFin_mono (fun i => h i.succ)
      simp only [sumFin]
      exact Nat.add_le_add (h 0) ih

/-- Sum of a constant function `fun _ => c` over `Fin m` is `m * c`. -/
theorem sumFin_const : ∀ (m c : Nat), sumFin (fun _ : Fin m => c) = m * c
  | 0, _ => by simp only [sumFin, Nat.zero_mul]
  | m + 1, c => by
      simp only [sumFin, sumFin_const m c, Nat.succ_mul]
      omega

/-- Pointwise bound `sumFin f ≤ m * c` when `∀ i, f i ≤ c`. -/
theorem sumFin_le_mul_const {m c : Nat} {f : Fin m → Nat} (h : ∀ i, f i ≤ c) :
    sumFin f ≤ m * c := by
  calc sumFin f ≤ sumFin (fun _ : Fin m => c) := sumFin_mono h
    _ = m * c := sumFin_const m c

/-- Left multiplication distributes over `sumFin`. -/
theorem mul_sumFin : ∀ {m : Nat} (c : Nat) (f : Fin m → Nat),
    c * sumFin f = sumFin (fun i => c * f i)
  | 0, _, _ => by simp only [sumFin, Nat.mul_zero]
  | _ + 1, c, f => by
      simp only [sumFin, Nat.mul_add, mul_sumFin c (fun i => f i.succ)]

/-- Right multiplication distributes over `sumFin`. -/
theorem sumFin_mul : ∀ {m : Nat} (f : Fin m → Nat) (c : Nat),
    sumFin f * c = sumFin (fun i => f i * c)
  | 0, _, _ => by simp only [sumFin, Nat.zero_mul]
  | _ + 1, f, c => by
      simp only [sumFin, Nat.add_mul, sumFin_mul (fun i => f i.succ) c]

/-- Additivity of `sumFin`. -/
theorem sumFin_add : ∀ {m : Nat} (f g : Fin m → Nat),
    sumFin (fun i => f i + g i) = sumFin f + sumFin g
  | 0, _, _ => rfl
  | _ + 1, f, g => by
      simp only [sumFin, sumFin_add (fun i => f i.succ) (fun i => g i.succ)]
      omega

/-- Indicator sum equals `countFin`. -/
theorem sumFin_indicator_eq_countFin :
    ∀ {m : Nat} (p : Fin m → Bool),
      sumFin (fun i => if p i then 1 else 0) = countFin p
  | 0, _ => rfl
  | _ + 1, p => by
      simp only [sumFin, countFin, sumFin_indicator_eq_countFin (fun i => p i.succ)]

/-- Sum of an indicator `if i = j then v else 0` picks out `v`. -/
theorem sumFin_ite_eq :
    ∀ {m : Nat} (j : Fin m) (v : Nat),
      sumFin (fun i : Fin m => if i = j then v else 0) = v
  | 0, j, _ => Fin.elim0 j
  | m + 1, j, v => by
      cases j using Fin.cases with
      | zero =>
          simp only [sumFin, ↓reduceIte]
          have hrest : sumFin (fun i : Fin m => if i.succ = (0 : Fin (m + 1)) then v else 0) = 0 := by
            rw [sumFin_eq_of_ext (g := fun _ => 0) (fun i => by
              simp only [Fin.succ_ne_zero, ↓reduceIte]), sumFin_const, Nat.mul_zero]
          rw [hrest, Nat.add_zero]
      | succ j' =>
          simp only [sumFin]
          have h0 : (0 : Fin (m + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
          simp only [h0, ↓reduceIte, Nat.zero_add]
          rw [sumFin_eq_of_ext (g := fun i : Fin m => if i = j' then v else 0) (fun i => by
            by_cases hij : i = j'
            · subst hij; simp
            · have hne : i.succ ≠ j'.succ := fun h => hij (Fin.succ_injective _ h)
              simp [hij, hne])]
          exact sumFin_ite_eq j' v

/-- Splitting `sumFin` by a Boolean predicate `p`. -/
theorem sumFin_split_bool :
    ∀ {m : Nat} (p : Fin m → Bool) (f : Fin m → Nat),
      sumFin f = sumFin (fun i => if p i then f i else 0) +
        sumFin (fun i => if !(p i) then f i else 0)
  | 0, _, _ => rfl
  | _ + 1, p, f => by
      have ih := sumFin_split_bool (fun i => p i.succ) (fun i => f i.succ)
      simp only [sumFin]
      cases hp : p 0 with
      | true =>
          simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, Nat.zero_add]
          omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Nat.zero_add]
          omega

/-- Number of sample points `ω ∈ Ω_n` where event `E` holds (`true`). -/
def errorCount {Ω : SampleSpaceSeq} (E : Event Ω) (n : Nat) : Nat :=
  countFin (E n)

/-- Stage-wise rational probability bound `Pr_{ω ∈ Ω_n}[E_n(ω)] ≤ num / den`. -/
def ErrorFractionLeAt {Ω : SampleSpaceSeq} (E : Event Ω) (n num den : Nat) : Prop :=
  errorCount E n * den ≤ Ω.size n * num

/-- Uniform rational probability bound `∀ n, Pr_{ω ∈ Ω_n}[E_n(ω)] ≤ num(n) / den(n)`. -/
def ErrorFractionLe {Ω : SampleSpaceSeq} (E : Event Ω) (num den : Nat → Nat) : Prop :=
  ∀ n : Nat, ErrorFractionLeAt E n (num n) (den n)

/-- Asymptotically negligible event: `Pr_{ω ∈ Ω_n}[E_n(ω)] = o(n^{-k})` for every `k : Nat`,
expressed in pure `Nat` arithmetic as `errorCount E n * (n + 2)^k ≤ size n` for all large `n`. -/
def Negligible {Ω : SampleSpaceSeq} (E : Event Ω) : Prop :=
  ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n → errorCount E n * (n + 2) ^ k ≤ Ω.size n

/-- Co-negligible event (`⟦E⟧ = 1` in `ℬ_F`): its complement is negligible. -/
def CoNegligible {Ω : SampleSpaceSeq} (E : Event Ω) : Prop :=
  Negligible (Event.compl E)

/-- The empty event is negligible. -/
theorem negligible_false (Ω : SampleSpaceSeq) : Negligible (Event.bot Ω) := by
  intro k
  refine ⟨0, fun n _ => ?_⟩
  change countFin (fun _ : Fin (Ω.size n) => false) * (n + 2) ^ k ≤ Ω.size n
  rw [countFin_false, Nat.zero_mul]
  exact Nat.zero_le _

/-- The full event is NOT negligible (`Negligible` is a proper ideal). -/
theorem not_negligible_true (Ω : SampleSpaceSeq) : ¬ Negligible (Event.top Ω) := by
  intro h
  obtain ⟨N, hN⟩ := h 1
  have hle := hN N (Nat.le_refl N)
  change countFin (fun _ : Fin (Ω.size N) => true) * (N + 2) ^ 1 ≤ Ω.size N at hle
  rw [countFin_true, Nat.pow_one] at hle
  have hpos := Ω.size_pos N
  have hmul : Ω.size N * 2 ≤ Ω.size N * (N + 2) := Nat.mul_le_mul_left _ (by omega)
  omega

/-- Subsets of negligible events are negligible. -/
theorem negligible_subset {Ω : SampleSpaceSeq} {E₁ E₂ : Event Ω}
    (hsub : Event.sub E₁ E₂) (h₂ : Negligible E₂) : Negligible E₁ := by
  intro k
  obtain ⟨N, hN⟩ := h₂ k
  refine ⟨N, fun n hn => ?_⟩
  have hc : errorCount E₁ n ≤ errorCount E₂ n := countFin_mono (fun ω hω => hsub n ω hω)
  exact Nat.le_trans (Nat.mul_le_mul_right _ hc) (hN n hn)

/-- Binary unions of negligible events are negligible. -/
theorem negligible_union {Ω : SampleSpaceSeq} {E₁ E₂ : Event Ω}
    (h₁ : Negligible E₁) (h₂ : Negligible E₂) : Negligible (Event.union E₁ E₂) := by
  intro k
  obtain ⟨N₁, hN₁⟩ := h₁ (k + 1)
  obtain ⟨N₂, hN₂⟩ := h₂ (k + 1)
  refine ⟨Nat.max N₁ N₂, fun n hn => ?_⟩
  have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_left N₁ N₂) hn
  have hn2 : N₂ ≤ n := Nat.le_trans (Nat.le_max_right N₁ N₂) hn
  have hu : errorCount (Event.union E₁ E₂) n ≤ errorCount E₁ n + errorCount E₂ n :=
    countFin_union_le (E₁ n) (E₂ n)
  have h1 := hN₁ n hn1
  have h2 := hN₂ n hn2
  have hsum :
      errorCount (Event.union E₁ E₂) n * (n + 2) ^ (k + 1) ≤ Ω.size n + Ω.size n := by
    calc errorCount (Event.union E₁ E₂) n * (n + 2) ^ (k + 1)
        ≤ (errorCount E₁ n + errorCount E₂ n) * (n + 2) ^ (k + 1) :=
          Nat.mul_le_mul_right _ hu
      _ = errorCount E₁ n * (n + 2) ^ (k + 1) + errorCount E₂ n * (n + 2) ^ (k + 1) :=
          Nat.add_mul _ _ _
      _ ≤ Ω.size n + Ω.size n := Nat.add_le_add h1 h2
  have hpow : (n + 2) ^ (k + 1) = (n + 2) ^ k * (n + 2) := Nat.pow_succ (n + 2) k
  rw [hpow, ← Nat.mul_assoc] at hsum
  have h2le : errorCount (Event.union E₁ E₂) n * (n + 2) ^ k * 2 ≤ Ω.size n * 2 := by
    calc errorCount (Event.union E₁ E₂) n * (n + 2) ^ k * 2
        ≤ errorCount (Event.union E₁ E₂) n * (n + 2) ^ k * (n + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ ≤ Ω.size n + Ω.size n := hsum
      _ = Ω.size n * 2 := by omega
  omega

/-- Finite list unions of negligible events are negligible. -/
theorem negligible_bigUnion {Ω : SampleSpaceSeq} :
    ∀ (Es : List (Event Ω)), (∀ E ∈ Es, Negligible E) → Negligible (Event.bigUnion Es)
  | [], _ => by
      have h : Event.bigUnion ([] : List (Event Ω)) = Event.bot Ω := rfl
      rw [h]; exact negligible_false Ω
  | E :: Es, hAll => by
      have hE : Negligible E := hAll E List.mem_cons_self
      have hEs : Negligible (Event.bigUnion Es) :=
        negligible_bigUnion Es (fun E' h' => hAll E' (List.mem_cons_of_mem _ h'))
      have heq : Event.bigUnion (E :: Es) = Event.union E (Event.bigUnion Es) := by
        funext n ω; simp [Event.bigUnion, Event.union]
      rw [heq]; exact negligible_union hE hEs

/-- Intersection with any event preserves negligibility (left). -/
theorem negligible_inter_left {Ω : SampleSpaceSeq} {E₁ E₂ : Event Ω} (h₁ : Negligible E₁) :
    Negligible (Event.inter E₁ E₂) :=
  negligible_subset (fun _ _ h => (Bool.and_eq_true _ _).mp h |>.1) h₁

/-- Intersection with any event preserves negligibility (right). -/
theorem negligible_inter_right {Ω : SampleSpaceSeq} {E₁ E₂ : Event Ω} (h₂ : Negligible E₂) :
    Negligible (Event.inter E₁ E₂) :=
  negligible_subset (fun _ _ h => (Bool.and_eq_true _ _).mp h |>.2) h₂

/-- Any event that vanishes for all sufficiently large stages `n ≥ N` is negligible. -/
theorem negligible_of_eventually_zero {Ω : SampleSpaceSeq} {E : Event Ω}
    (h : ∃ N : Nat, ∀ n : Nat, N ≤ n → errorCount E n = 0) : Negligible E := by
  rcases h with ⟨N, hN⟩
  intro k
  refine ⟨N, fun n hn => ?_⟩
  rw [hN n hn, Nat.zero_mul]
  exact Nat.zero_le _

/-- Any polynomial `p.eval n` is eventually dominated by `2 ^ n`. -/
theorem poly_le_two_pow_eventually (p : PolyBound) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → p.eval n ≤ 2 ^ n := by
  have hlin_pow : ∀ (B m : Nat), 2 * B + 6 ≤ m → B * (m + 2) ≤ 2 ^ m := by
    intro B m hm
    induction m with
    | zero => omega
    | succ m ih =>
        by_cases hbase' : 2 * B + 6 ≤ m
        · have hprev := ih hbase'
          rw [Nat.pow_succ]
          have hstep' : B * (m + 1 + 2) ≤ B * (m + 2) * 2 := by
            rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left B (by omega)
          exact Nat.le_trans hstep' (Nat.mul_le_mul_right 2 hprev)
        · have heq : m + 1 = 2 * B + 6 := by omega
          rw [heq]
          have hB : B ≤ 2 ^ B := Nat.le_of_lt Nat.lt_two_pow_self
          have hB1 : B + 1 ≤ 2 ^ B := Nat.lt_two_pow_self
          have h2 : 2 * B + 6 + 2 ≤ 2 ^ (B + 6) := by
            have h64 : 2 ^ (B + 6) = 2 ^ B * 64 := by rw [Nat.pow_add]
            rw [h64]; omega
          calc B * (2 * B + 6 + 2)
              ≤ 2 ^ B * 2 ^ (B + 6) := Nat.mul_le_mul hB h2
            _ = 2 ^ (B + (B + 6)) := (Nat.pow_add 2 B (B + 6)).symm
            _ = 2 ^ (2 * B + 6) := by congr 1; omega
  let B := p.deg + 1
  let M₀ := Nat.max (2 * B + 6) p.coeff
  refine ⟨B * M₀, fun n hn => ?_⟩
  let m := n / B
  have hm_ge : M₀ ≤ m := by
    have hBpos : 0 < B := Nat.succ_pos p.deg
    exact (Nat.le_div_iff_mul_le hBpos).mpr (by rw [Nat.mul_comm]; exact hn)
  have hm1 : 2 * B + 6 ≤ m := Nat.le_trans (Nat.le_max_left _ _) hm_ge
  have hm2 : p.coeff ≤ m := Nat.le_trans (Nat.le_max_right _ _) hm_ge
  have hmod : n < B * (m + 1) := by
    have hBpos : 0 < B := Nat.succ_pos p.deg
    have hdm : B * m + n % B = n := Nat.div_add_mod n B
    have hmlt : n % B < B := Nat.mod_lt n hBpos
    have hmul1 : B * (m + 1) = B * m + B := by rw [Nat.mul_add, Nat.mul_one]
    omega
  have hn1 : n + 1 ≤ 2 ^ m := by
    have h1 : n + 1 ≤ B * (m + 2) := by
      have : B * (m + 1) ≤ B * (m + 2) := Nat.mul_le_mul_left B (by omega)
      omega
    exact Nat.le_trans h1 (hlin_pow B m hm1)
  have hcoeff : p.coeff ≤ 2 ^ m := Nat.le_trans hm2 (Nat.le_of_lt Nat.lt_two_pow_self)
  have hpow : (n + 1) ^ p.deg ≤ (2 ^ m) ^ p.deg := Nat.pow_le_pow_left hn1 p.deg
  have hexp : m + m * p.deg ≤ n := by
    have hmul : B * m ≤ n := Nat.mul_div_le n B
    have hBeq : B * m = m + m * p.deg := by
      dsimp only [B]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm p.deg m]; omega
    omega
  unfold PolyBound.eval
  calc p.coeff * (n + 1) ^ p.deg
      ≤ 2 ^ m * (2 ^ m) ^ p.deg := Nat.mul_le_mul hcoeff hpow
    _ = 2 ^ m * 2 ^ (m * p.deg) := by rw [← Nat.pow_mul]
    _ = 2 ^ (m + m * p.deg) := (Nat.pow_add 2 m (m * p.deg)).symm
    _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hexp

/-- Any event whose probability is eventually bounded by `poly(n) / 2^n` is negligible. -/
theorem negligible_of_poly_over_exp {Ω : SampleSpaceSeq} {E : Event Ω}
    (p : PolyBound) (N₀ : Nat)
    (hbound : ∀ n : Nat, N₀ ≤ n → errorCount E n * 2 ^ n ≤ Ω.size n * p.eval n) :
    Negligible E := by
  intro k
  let pk : PolyBound := ⟨2 ^ k, k, Nat.one_le_two_pow⟩
  let q : PolyBound := p.mul pk
  obtain ⟨N₁, hN₁⟩ := poly_le_two_pow_eventually q
  refine ⟨Nat.max N₀ N₁, fun n hn => ?_⟩
  have hn0 : N₀ ≤ n := Nat.le_trans (Nat.le_max_left _ _) hn
  have hn1 : N₁ ≤ n := Nat.le_trans (Nat.le_max_right _ _) hn
  have hnk : (n + 2) ^ k ≤ 2 ^ k * (n + 1) ^ k := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left (by omega) k
  have hqle : p.eval n * (n + 2) ^ k ≤ 2 ^ n := by
    calc p.eval n * (n + 2) ^ k
        ≤ p.eval n * (2 ^ k * (n + 1) ^ k) := Nat.mul_le_mul_left _ hnk
      _ = q.eval n := (PolyBound.eval_mul p pk n).symm
      _ ≤ 2 ^ n := hN₁ n hn1
  have hmul : errorCount E n * (n + 2) ^ k * 2 ^ n ≤ Ω.size n * 2 ^ n := by
    calc errorCount E n * (n + 2) ^ k * 2 ^ n
        = errorCount E n * 2 ^ n * (n + 2) ^ k := by
          rw [Nat.mul_right_comm]
      _ ≤ Ω.size n * p.eval n * (n + 2) ^ k :=
          Nat.mul_le_mul_right _ (hbound n hn0)
      _ = Ω.size n * (p.eval n * (n + 2) ^ k) := Nat.mul_assoc _ _ _
      _ ≤ Ω.size n * 2 ^ n := Nat.mul_le_mul_left _ hqle
  exact Nat.le_of_mul_le_mul_right hmul (Nat.two_pow_pos n)

/-- Event equivalence modulo negligible symmetric difference (`E₁ = E₂` in `ℬ_F`). -/
def EventEqModNeg {Ω : SampleSpaceSeq} (E₁ E₂ : Event Ω) : Prop :=
  Negligible (Event.symDiff E₁ E₂)

/-- Reflexivity of `EventEqModNeg`. -/
theorem eventEqModNeg_refl {Ω : SampleSpaceSeq} (E : Event Ω) : EventEqModNeg E E := by
  have h : Event.symDiff E E = Event.bot Ω := by
    funext n ω; simp [Event.symDiff, Event.bot]
  unfold EventEqModNeg; rw [h]; exact negligible_false Ω

/-- Symmetry of `EventEqModNeg`. -/
theorem eventEqModNeg_symm {Ω : SampleSpaceSeq} {E₁ E₂ : Event Ω}
    (h : EventEqModNeg E₁ E₂) : EventEqModNeg E₂ E₁ := by
  have heq : Event.symDiff E₂ E₁ = Event.symDiff E₁ E₂ := by
    funext n ω; simp [Event.symDiff, Bool.xor_comm]
  unfold EventEqModNeg; rw [heq]; exact h

/-- Transitivity of `EventEqModNeg`. -/
theorem eventEqModNeg_trans {Ω : SampleSpaceSeq} {E₁ E₂ E₃ : Event Ω}
    (h₁₂ : EventEqModNeg E₁ E₂) (h₂₃ : EventEqModNeg E₂ E₃) : EventEqModNeg E₁ E₃ := by
  refine negligible_subset ?_ (negligible_union h₁₂ h₂₃)
  intro n ω h
  simp only [Event.symDiff, Event.union] at h ⊢
  cases h1 : E₁ n ω <;> cases h2 : E₂ n ω <;> cases h3 : E₃ n ω <;> simp_all

/-- `EventEqModNeg` respects complement. -/
theorem eventEqModNeg_compl {Ω : SampleSpaceSeq} {E₁ E₂ : Event Ω}
    (h : EventEqModNeg E₁ E₂) : EventEqModNeg (Event.compl E₁) (Event.compl E₂) := by
  have heq : Event.symDiff (Event.compl E₁) (Event.compl E₂) = Event.symDiff E₁ E₂ := by
    funext n ω; simp only [Event.symDiff, Event.compl]
    cases E₁ n ω <;> cases E₂ n ω <;> rfl
  unfold EventEqModNeg; rw [heq]; exact h

/-- `EventEqModNeg` respects intersection. -/
theorem eventEqModNeg_inter {Ω : SampleSpaceSeq} {E₁ E₂ F₁ F₂ : Event Ω}
    (h₁ : EventEqModNeg E₁ E₂) (h₂ : EventEqModNeg F₁ F₂) :
    EventEqModNeg (Event.inter E₁ F₁) (Event.inter E₂ F₂) := by
  refine negligible_subset ?_ (negligible_union h₁ h₂)
  intro n ω h
  simp only [Event.symDiff, Event.inter, Event.union] at h ⊢
  cases h1 : E₁ n ω <;> cases h2 : E₂ n ω <;> cases h3 : F₁ n ω <;> cases h4 : F₂ n ω <;> simp_all

/-- `EventEqModNeg` respects union. -/
theorem eventEqModNeg_union {Ω : SampleSpaceSeq} {E₁ E₂ F₁ F₂ : Event Ω}
    (h₁ : EventEqModNeg E₁ E₂) (h₂ : EventEqModNeg F₁ F₂) :
    EventEqModNeg (Event.union E₁ F₁) (Event.union E₂ F₂) := by
  refine negligible_subset ?_ (negligible_union h₁ h₂)
  intro n ω h
  simp only [Event.symDiff, Event.union] at h ⊢
  cases h1 : E₁ n ω <;> cases h2 : E₂ n ω <;> cases h3 : F₁ n ω <;> cases h4 : F₂ n ω <;> simp_all

/-- `EventEqModNeg` respects implication. -/
theorem eventEqModNeg_imp {Ω : SampleSpaceSeq} {E₁ E₂ F₁ F₂ : Event Ω}
    (h₁ : EventEqModNeg E₁ E₂) (h₂ : EventEqModNeg F₁ F₂) :
    EventEqModNeg (Event.imp E₁ F₁) (Event.imp E₂ F₂) := by
  have heq1 : Event.imp E₁ F₁ = Event.union (Event.compl E₁) F₁ := rfl
  have heq2 : Event.imp E₂ F₂ = Event.union (Event.compl E₂) F₂ := rfl
  rw [heq1, heq2]
  exact eventEqModNeg_union (eventEqModNeg_compl h₁) h₂

/-- Exact characterization of `Quot.mk EventEqModNeg E₁ = Quot.mk EventEqModNeg E₂`. -/
theorem quot_event_eq_iff {Ω : SampleSpaceSeq} {E₁ E₂ : Event Ω} :
    Quot.mk (@EventEqModNeg Ω) E₁ = Quot.mk (@EventEqModNeg Ω) E₂ ↔ EventEqModNeg E₁ E₂ := by
  let S : Setoid (Event Ω) :=
    ⟨@EventEqModNeg Ω, ⟨eventEqModNeg_refl, eventEqModNeg_symm, eventEqModNeg_trans⟩⟩
  constructor
  · intro h
    exact @Quotient.exact _ S E₁ E₂ h
  · exact Quot.sound

/-- The Quotient Boolean Algebra `ℬ_F` of events on `Ω` modulo asymptotically negligible error. -/
abbrev QuotEvent (Ω : SampleSpaceSeq) : Type := Quot (@EventEqModNeg Ω)

/-- Projection `⟦E⟧ ∈ ℬ_F` of an event `E` into the quotient Boolean algebra. -/
def QuotEvent.mk {Ω : SampleSpaceSeq} (E : Event Ω) : QuotEvent Ω :=
  Quot.mk (@EventEqModNeg Ω) E

/-- Bottom element `0 = ⟦⊥⟧` of `ℬ_F`. -/
def QuotEvent.bot (Ω : SampleSpaceSeq) : QuotEvent Ω := QuotEvent.mk (Event.bot Ω)

/-- Top element `1 = ⟦⊤⟧` of `ℬ_F`. -/
def QuotEvent.top (Ω : SampleSpaceSeq) : QuotEvent Ω := QuotEvent.mk (Event.top Ω)

/-- Complement `¬a` in `ℬ_F`. -/
def QuotEvent.compl {Ω : SampleSpaceSeq} : QuotEvent Ω → QuotEvent Ω :=
  Quot.lift (fun E => QuotEvent.mk (Event.compl E))
    (fun _ _ h => Quot.sound (eventEqModNeg_compl h))

/-- Meet `a ⊓ b` in `ℬ_F`. -/
def QuotEvent.inter {Ω : SampleSpaceSeq} : QuotEvent Ω → QuotEvent Ω → QuotEvent Ω :=
  Quot.lift₂ (fun E₁ E₂ => QuotEvent.mk (Event.inter E₁ E₂))
    (fun _ _ _ h => Quot.sound (eventEqModNeg_inter (eventEqModNeg_refl _) h))
    (fun _ _ _ h => Quot.sound (eventEqModNeg_inter h (eventEqModNeg_refl _)))

/-- Join `a ⊔ b` in `ℬ_F`. -/
def QuotEvent.union {Ω : SampleSpaceSeq} : QuotEvent Ω → QuotEvent Ω → QuotEvent Ω :=
  Quot.lift₂ (fun E₁ E₂ => QuotEvent.mk (Event.union E₁ E₂))
    (fun _ _ _ h => Quot.sound (eventEqModNeg_union (eventEqModNeg_refl _) h))
    (fun _ _ _ h => Quot.sound (eventEqModNeg_union h (eventEqModNeg_refl _)))

/-- Implication `a ⇨ b` in `ℬ_F`. -/
def QuotEvent.imp {Ω : SampleSpaceSeq} : QuotEvent Ω → QuotEvent Ω → QuotEvent Ω :=
  Quot.lift₂ (fun E₁ E₂ => QuotEvent.mk (Event.imp E₁ E₂))
    (fun _ _ _ h => Quot.sound (eventEqModNeg_imp (eventEqModNeg_refl _) h))
    (fun _ _ _ h => Quot.sound (eventEqModNeg_imp h (eventEqModNeg_refl _)))

/-- Partial order `a ≤ b` in `ℬ_F` (`⟦E₁⟧ ≤ ⟦E₂⟧ ↔ Negligible (E₁ \ E₂)`). -/
def QuotEvent.le {Ω : SampleSpaceSeq} (a b : QuotEvent Ω) : Prop :=
  QuotEvent.inter a b = a

/-- `ℬ_F` is nontrivial: `0 ≠ 1`. -/
theorem QuotEvent.bot_ne_top (Ω : SampleSpaceSeq) :
    QuotEvent.bot Ω ≠ QuotEvent.top Ω := by
  intro h
  have hneg : EventEqModNeg (Event.bot Ω) (Event.top Ω) := quot_event_eq_iff.mp h
  have htop : Event.symDiff (Event.bot Ω) (Event.top Ω) = Event.top Ω := by
    funext n ω; rfl
  unfold EventEqModNeg at hneg; rw [htop] at hneg
  exact not_negligible_true Ω hneg

/-- Meet commutativity in `ℬ_F`. -/
theorem QuotEvent.inter_comm {Ω : SampleSpaceSeq} (a b : QuotEvent Ω) :
    QuotEvent.inter a b = QuotEvent.inter b a := by
  induction a using Quot.ind with
  | _ E₁ =>
    induction b using Quot.ind with
    | _ E₂ =>
      apply Quot.sound
      have heq : Event.inter E₁ E₂ = Event.inter E₂ E₁ := by
        funext n ω; simp [Event.inter, Bool.and_comm]
      rw [heq]; exact eventEqModNeg_refl _

/-- Join commutativity in `ℬ_F`. -/
theorem QuotEvent.union_comm {Ω : SampleSpaceSeq} (a b : QuotEvent Ω) :
    QuotEvent.union a b = QuotEvent.union b a := by
  induction a using Quot.ind with
  | _ E₁ =>
    induction b using Quot.ind with
    | _ E₂ =>
      apply Quot.sound
      have heq : Event.union E₁ E₂ = Event.union E₂ E₁ := by
        funext n ω; simp [Event.union, Bool.or_comm]
      rw [heq]; exact eventEqModNeg_refl _

/-- Meet associativity in `ℬ_F`. -/
theorem QuotEvent.inter_assoc {Ω : SampleSpaceSeq} (a b c : QuotEvent Ω) :
    QuotEvent.inter (QuotEvent.inter a b) c = QuotEvent.inter a (QuotEvent.inter b c) := by
  induction a using Quot.ind with
  | _ E₁ =>
    induction b using Quot.ind with
    | _ E₂ =>
      induction c using Quot.ind with
      | _ E₃ =>
        apply Quot.sound
        have heq : Event.inter (Event.inter E₁ E₂) E₃ = Event.inter E₁ (Event.inter E₂ E₃) := by
          funext n ω; simp [Event.inter, Bool.and_assoc]
        rw [heq]; exact eventEqModNeg_refl _

/-- Join associativity in `ℬ_F`. -/
theorem QuotEvent.union_assoc {Ω : SampleSpaceSeq} (a b c : QuotEvent Ω) :
    QuotEvent.union (QuotEvent.union a b) c = QuotEvent.union a (QuotEvent.union b c) := by
  induction a using Quot.ind with
  | _ E₁ =>
    induction b using Quot.ind with
    | _ E₂ =>
      induction c using Quot.ind with
      | _ E₃ =>
        apply Quot.sound
        have heq : Event.union (Event.union E₁ E₂) E₃ = Event.union E₁ (Event.union E₂ E₃) := by
          funext n ω; simp [Event.union, Bool.or_assoc]
        rw [heq]; exact eventEqModNeg_refl _

/-- Distributivity of meet over join in `ℬ_F`. -/
theorem QuotEvent.inter_union_distrib {Ω : SampleSpaceSeq} (a b c : QuotEvent Ω) :
    QuotEvent.inter a (QuotEvent.union b c) =
      QuotEvent.union (QuotEvent.inter a b) (QuotEvent.inter a c) := by
  induction a using Quot.ind with
  | _ E₁ =>
    induction b using Quot.ind with
    | _ E₂ =>
      induction c using Quot.ind with
      | _ E₃ =>
        apply Quot.sound
        have heq : Event.inter E₁ (Event.union E₂ E₃) =
            Event.union (Event.inter E₁ E₂) (Event.inter E₁ E₃) := by
          funext n ω; simp [Event.inter, Event.union, Bool.and_or_distrib_left]
        rw [heq]; exact eventEqModNeg_refl _

/-- Excluded middle `a ⊔ ¬a = 1` in `ℬ_F`. -/
theorem QuotEvent.union_compl {Ω : SampleSpaceSeq} (a : QuotEvent Ω) :
    QuotEvent.union a (QuotEvent.compl a) = QuotEvent.top Ω := by
  induction a using Quot.ind with
  | _ E =>
    apply Quot.sound
    have heq : Event.union E (Event.compl E) = Event.top Ω := by
      funext n ω; simp [Event.union, Event.compl, Event.top]
    rw [heq]; exact eventEqModNeg_refl _

/-- Non-contradiction `a ⊓ ¬a = 0` in `ℬ_F`. -/
theorem QuotEvent.inter_compl {Ω : SampleSpaceSeq} (a : QuotEvent Ω) :
    QuotEvent.inter a (QuotEvent.compl a) = QuotEvent.bot Ω := by
  induction a using Quot.ind with
  | _ E =>
    apply Quot.sound
    have heq : Event.inter E (Event.compl E) = Event.bot Ω := by
      funext n ω; simp [Event.inter, Event.compl, Event.bot]
    rw [heq]; exact eventEqModNeg_refl _

/-- Double negation `¬¬a = a` in `ℬ_F`. -/
theorem QuotEvent.compl_compl {Ω : SampleSpaceSeq} (a : QuotEvent Ω) :
    QuotEvent.compl (QuotEvent.compl a) = a := by
  induction a using Quot.ind with
  | _ E =>
    apply Quot.sound
    have heq : Event.compl (Event.compl E) = E := by
      funext n ω; simp [Event.compl]
    rw [heq]; exact eventEqModNeg_refl _

/-- De Morgan law `¬(a ⊓ b) = ¬a ⊔ ¬b` in `ℬ_F`. -/
theorem QuotEvent.compl_inter {Ω : SampleSpaceSeq} (a b : QuotEvent Ω) :
    QuotEvent.compl (QuotEvent.inter a b) =
      QuotEvent.union (QuotEvent.compl a) (QuotEvent.compl b) := by
  induction a using Quot.ind with
  | _ E₁ =>
    induction b using Quot.ind with
    | _ E₂ =>
      apply Quot.sound
      have heq : Event.compl (Event.inter E₁ E₂) =
          Event.union (Event.compl E₁) (Event.compl E₂) := by
        funext n ω; simp [Event.compl, Event.inter, Event.union]
      rw [heq]; exact eventEqModNeg_refl _

/-- `⟦E⟧ = 1` in `ℬ_F` iff `E` is co-negligible. -/
theorem coNegligible_iff_eq_top {Ω : SampleSpaceSeq} (E : Event Ω) :
    CoNegligible E ↔ QuotEvent.mk E = QuotEvent.top Ω := by
  rw [QuotEvent.mk, QuotEvent.top, QuotEvent.mk, quot_event_eq_iff]
  have heq : Event.symDiff E (Event.top Ω) = Event.compl E := by
    funext n ω; simp only [Event.symDiff, Event.top, Event.compl]
    cases E n ω <;> rfl
  unfold CoNegligible EventEqModNeg
  rw [heq]

/-- `⟦E⟧ = 0` in `ℬ_F` iff `E` is negligible. -/
theorem negligible_iff_eq_bot {Ω : SampleSpaceSeq} (E : Event Ω) :
    Negligible E ↔ QuotEvent.mk E = QuotEvent.bot Ω := by
  rw [QuotEvent.mk, QuotEvent.bot, QuotEvent.mk, quot_event_eq_iff]
  have heq : Event.symDiff E (Event.bot Ω) = E := by
    funext n ω; simp only [Event.symDiff, Event.bot]
    cases E n ω <;> rfl
  unfold EventEqModNeg
  rw [heq]

/-- The full event is co-negligible. -/
theorem coNegligible_top (Ω : SampleSpaceSeq) : CoNegligible (Event.top Ω) := by
  have heq : Event.compl (Event.top Ω) = Event.bot Ω := rfl
  unfold CoNegligible; rw [heq]; exact negligible_false Ω

/-- The empty event is NOT co-negligible. -/
theorem not_coNegligible_bot (Ω : SampleSpaceSeq) : ¬ CoNegligible (Event.bot Ω) := by
  have heq : Event.compl (Event.bot Ω) = Event.top Ω := rfl
  unfold CoNegligible; rw [heq]; exact not_negligible_true Ω

/-- Supersets of co-negligible events are co-negligible. -/
theorem coNegligible_superset {Ω : SampleSpaceSeq} {E₁ E₂ : Event Ω}
    (hsub : Event.sub E₁ E₂) (h₁ : CoNegligible E₁) : CoNegligible E₂ := by
  refine negligible_subset (fun n ω h => ?_) h₁
  simp only [Event.compl, Bool.not_eq_true'] at h ⊢
  cases hE1 : E₁ n ω with
  | false => rfl
  | true =>
      have hE2 := hsub n ω hE1
      rw [hE2] at h; cases h

/-- Binary intersection of co-negligible events is co-negligible. -/
theorem coNegligible_inter {Ω : SampleSpaceSeq} {E₁ E₂ : Event Ω}
    (h₁ : CoNegligible E₁) (h₂ : CoNegligible E₂) : CoNegligible (Event.inter E₁ E₂) := by
  have heq : Event.compl (Event.inter E₁ E₂) = Event.union (Event.compl E₁) (Event.compl E₂) := by
    funext n ω; simp [Event.compl, Event.inter, Event.union]
  unfold CoNegligible; rw [heq]; exact negligible_union h₁ h₂

/-- Modus ponens in the co-negligible filter. -/
theorem coNegligible_mp {Ω : SampleSpaceSeq} {E₁ E₂ : Event Ω}
    (h₁ : CoNegligible E₁) (himp : CoNegligible (Event.imp E₁ E₂)) : CoNegligible E₂ := by
  refine coNegligible_superset (fun n ω h => ?_) (coNegligible_inter h₁ himp)
  simp only [Event.inter, Event.imp, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨hE1, hE1f | hE2⟩
  · rw [hE1] at hE1f; cases hE1f
  · exact hE2

/-- Finite intersection of co-negligible events is co-negligible. -/
theorem coNegligible_bigInter {Ω : SampleSpaceSeq} :
    ∀ (Es : List (Event Ω)), (∀ E ∈ Es, CoNegligible E) → CoNegligible (Event.bigInter Es)
  | [], _ => coNegligible_top Ω
  | E :: Es, hAll => by
      have hE := hAll E List.mem_cons_self
      have hEs := coNegligible_bigInter Es (fun E' h' => hAll E' (List.mem_cons_of_mem _ h'))
      have heq : Event.bigInter (E :: Es) = Event.inter E (Event.bigInter Es) := by
        funext n ω; simp [Event.bigInter, Event.inter]
      rw [heq]; exact coNegligible_inter hE hEs

/-- Every co-negligible event is nonempty at all sufficiently large stages `n`. -/
theorem coNegligible_eventually_exists {Ω : SampleSpaceSeq} {E : Event Ω}
    (h : CoNegligible E) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ∃ ω : Fin (Ω.size n), E n ω = true := by
  obtain ⟨N, hN⟩ := h 1
  refine ⟨N, fun n hn => ?_⟩
  have hle := hN n hn
  simp only [Nat.pow_one] at hle
  have hpos := Ω.size_pos n
  have hlt : errorCount (Event.compl E) n < Ω.size n := by
    have h2 : errorCount (Event.compl E) n * 2 ≤ errorCount (Event.compl E) n * (n + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    omega
  obtain ⟨ω, hω⟩ := countFin_exists_false_of_lt hlt
  refine ⟨ω, ?_⟩
  simp only [Event.compl, Bool.not_eq_false'] at hω
  exact hω

/-- **Finite-Intersection Property of `CoNegligible` (`coNegligible_fip`):**
Any finite list of co-negligible events has a co-negligible intersection, hence is jointly
realized on every sufficiently large finite sample space `Ω_n`. -/
theorem coNegligible_fip {Ω : SampleSpaceSeq} (Es : List (Event Ω))
    (hAll : ∀ E ∈ Es, CoNegligible E) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → ∃ ω : Fin (Ω.size n), ∀ E ∈ Es, E n ω = true := by
  obtain ⟨N, hN⟩ := coNegligible_eventually_exists (coNegligible_bigInter Es hAll)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨ω, hω⟩ := hN n hn
  refine ⟨ω, fun E hE => ?_⟩
  exact List.all_eq_true.mp hω E hE

/-! ## Section 2: `PV₁`-Closed Random-Variable Families `K(F)` & Join/Meet Witnessing -/

/-- A Krajíček random-variable family `F` over `Ω`, closed under pointwise application of every
pure Cobham `PV₁` function `f : PV1Func false k`. -/
structure RVFamily (Ω : SampleSpaceSeq) where
  -- Membership predicate `α ∈ F`.
  mem : RV Ω → Prop
  -- Closure under pointwise evaluation of every pure `PV₁` function.
  pv1_closed : ∀ {k : Nat} (f : PV1Func false k) (αs : Fin k → RV Ω),
    (∀ i : Fin k, mem (αs i)) →
    mem (fun n ω => evalPV1Pure f (fun i => αs i n ω))

/-- Constant random variable `fun _ _ => c`. -/
def constRV (Ω : SampleSpaceSeq) (c : Nat) : RV Ω := fun _ _ => c

/-- Prepend a random variable `α` to a context environment `ρ : Fin ctx → RV Ω`. -/
def consRV {Ω : SampleSpaceSeq} {ctx : Nat} (α : RV Ω) (ρ : Fin ctx → RV Ω) :
    Fin (ctx + 1) → RV Ω :=
  Fin.cases α ρ

/-- Pointwise evaluation of `consRV` agrees with `consEnv`. -/
theorem consRV_eval_eq {Ω : SampleSpaceSeq} {ctx : Nat} (α : RV Ω) (ρ : Fin ctx → RV Ω)
    (n : Nat) (ω : Fin (Ω.size n)) :
    (fun i => consRV α ρ i n ω) = consEnv (α n ω) (fun j => ρ j n ω) := by
  funext i
  cases i using Fin.cases <;> rfl

/-- Membership of an entire context environment `ρ : Fin ctx → RV Ω` in `F`. -/
def EnvIn {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat} (ρ : Fin ctx → RV Ω) : Prop :=
  ∀ i : Fin ctx, F.mem (ρ i)

/-- Prepending a member of `F` preserves `EnvIn F`. -/
theorem envIn_consRV {Ω : SampleSpaceSeq} {F : RVFamily Ω} {ctx : Nat}
    {α : RV Ω} {ρ : Fin ctx → RV Ω} (hα : F.mem α) (hρ : EnvIn F ρ) :
    EnvIn F (consRV α ρ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hα
  | succ j => exact hρ j

/-- Pure `PV₁` constant function returning `c : Nat` for any input arity `k`. -/
def pureNatConstFunc (k c : Nat) : PV1Func false k :=
  if h0 : c = 0 then .zero k
  else if c % 2 = 0 then .comp .s0 (fun _ => pureNatConstFunc k (c / 2))
  else .comp .s1 (fun _ => pureNatConstFunc k (c / 2))
termination_by c
decreasing_by all_goals omega

/-- Evaluation of `pureNatConstFunc k c` is constantly `c`. -/
theorem evalPV1Pure_pureNatConstFunc (k c : Nat) (xs : Fin k → Nat) :
    evalPV1Pure (pureNatConstFunc k c) xs = c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
      unfold pureNatConstFunc
      split_ifs with h0 hmod
      · subst h0; rfl
      · simp only [evalPV1Pure_comp, evalPV1Pure_s0]
        rw [ih (c / 2) (by omega)]; omega
      · simp only [evalPV1Pure_comp, evalPV1Pure_s1]
        rw [ih (c / 2) (by omega)]; omega

/-- Every `PV₁`-closed family `F` contains every constant random variable `constRV Ω c`. -/
theorem RVFamily.const_mem {Ω : SampleSpaceSeq} (F : RVFamily Ω) (c : Nat) :
    F.mem (constRV Ω c) := by
  let emptyRVs : Fin 0 → RV Ω := Fin.elim0
  have h := F.pv1_closed (pureNatConstFunc 0 c) emptyRVs (fun i => Fin.elim0 i)
  have heq : (fun n ω => evalPV1Pure (pureNatConstFunc 0 c) (fun i => emptyRVs i n ω)) =
      constRV Ω c := by
    funext n ω; exact evalPV1Pure_pureNatConstFunc 0 c _
  rwa [heq] at h

/-- Pointwise evaluation of a pure `PV₁` term `t : PV1Term false ctx` on a random-variable
environment `ρ : Fin ctx → RV Ω`. -/
def evalTermRV {Ω : SampleSpaceSeq} {ctx : Nat} (ρ : Fin ctx → RV Ω)
    (t : PV1Term false ctx) : RV Ω :=
  fun n ω => evalTermPure (fun i => ρ i n ω) t

/-- Every `PV₁`-closed family `F` is closed under evaluating arbitrary `PV1Term false ctx` terms. -/
theorem RVFamily.term_closed {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    {ρ : Fin ctx → RV Ω} (hρ : EnvIn F ρ) (t : PV1Term false ctx) :
    F.mem (evalTermRV ρ t) := by
  have h := F.pv1_closed t.toFunc ρ hρ
  have heq : (fun n ω => evalPV1Pure t.toFunc (fun i => ρ i n ω)) = evalTermRV ρ t := by
    funext n ω; exact evalPV1Pure_termToFunc (fun i => ρ i n ω) t
  rwa [heq] at h

/-- Pointwise Boolean-valued truth value `⟦φ(ρ)⟧ : Event Ω` of a pure quantifier-free `PV₁`
formula `φ : PV1QFFormula false ctx`. -/
def bvEval {Ω : SampleSpaceSeq} {ctx : Nat} (φ : PV1QFFormula false ctx)
    (ρ : Fin ctx → RV Ω) : Event Ω :=
  fun n ω => evalQF defaultOracleFamily (fun i => ρ i n ω) φ

/-- Pointwise Boolean-valued truth value `⟦φ(ρ)⟧ : Event Ω` of a `Σ₀ᵇ` `BussForm ctx`. -/
def bvEvalSigma0b {Ω : SampleSpaceSeq} {ctx : Nat} (φ : BussForm ctx)
    (ρ : Fin ctx → RV Ω) : Event Ω :=
  fun n ω => evalSigma0b (fun i => ρ i n ω) φ

/-- Embedding `PV1QFFormula false` into `BussForm` preserves `bvEval` pointwise. -/
theorem bvEvalSigma0b_ofPV1QF {Ω : SampleSpaceSeq} {ctx : Nat}
    (φ : PV1QFFormula false ctx) (ρ : Fin ctx → RV Ω) :
    bvEvalSigma0b (ofPV1QF φ) ρ = bvEval φ ρ := by
  funext n ω
  exact evalSigma0b_ofPV1QF (fun i => ρ i n ω) φ

/-- Pointwise case-split of two random variables `α, β` on a Boolean event `E`. -/
def iteRV {Ω : SampleSpaceSeq} (E : Event Ω) (α β : RV Ω) : RV Ω :=
  fun n ω => if E n ω then α n ω else β n ω

/-- `F` is closed under case-splits over any quantifier-free `PV₁` predicate `φ`. -/
theorem RVFamily.iteQF_closed {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    (φ : PV1QFFormula false ctx) {ρ : Fin ctx → RV Ω} (hρ : EnvIn F ρ)
    {α β : RV Ω} (hα : F.mem α) (hβ : F.mem β) :
    F.mem (iteRV (bvEval φ ρ) α β) := by
  let condRV : RV Ω := fun n ω => evalPV1Pure φ.toFunc (fun i => ρ i n ω)
  have hcond : F.mem condRV := F.pv1_closed φ.toFunc ρ hρ
  have hvec : ∀ i : Fin 3, F.mem (vec3 condRV α β i) := by
    intro i; fin_cases i
    · exact hcond
    · exact hα
    · exact hβ
  have hres := F.pv1_closed .cond (vec3 condRV α β) hvec
  have heq : (fun n ω => evalPV1Pure .cond (fun i => vec3 condRV α β i n ω)) =
      iteRV (bvEval φ ρ) α β := by
    funext n ω
    have hv0 : vec3 condRV α β 0 = condRV := rfl
    have hv1 : vec3 condRV α β 1 = α := rfl
    have hv2 : vec3 condRV α β 2 = β := rfl
    simp only [evalPV1Pure_cond, hv0, hv1, hv2, condRV, iteRV, bvEval]
    have hqf : evalPV1Pure φ.toFunc (fun i => ρ i n ω) =
        if evalQF defaultOracleFamily (fun i => ρ i n ω) φ then 1 else 0 :=
      evalPV1_qfToFunc defaultOracleFamily (fun i => ρ i n ω) φ
    rw [hqf]
    by_cases h : evalQF defaultOracleFamily (fun i => ρ i n ω) φ = true <;> simp [h]
  rwa [heq] at hres

/-- `F` is closed under case-splits over any `Σ₀ᵇ` `BussForm` predicate `φ`. -/
theorem RVFamily.iteSigma0b_closed {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    (φ : BussForm ctx) (hφ : IsSigma0b φ = true) {ρ : Fin ctx → RV Ω} (hρ : EnvIn F ρ)
    {α β : RV Ω} (hα : F.mem α) (hβ : F.mem β) :
    F.mem (iteRV (bvEvalSigma0b φ ρ) α β) := by
  let condRV : RV Ω := fun n ω => evalPV1Pure (sigma0bFunc φ) (fun i => ρ i n ω)
  have hcond : F.mem condRV := F.pv1_closed (sigma0bFunc φ) ρ hρ
  have hvec : ∀ i : Fin 3, F.mem (vec3 condRV α β i) := by
    intro i; fin_cases i
    · exact hcond
    · exact hα
    · exact hβ
  have hres := F.pv1_closed .cond (vec3 condRV α β) hvec
  have heq : (fun n ω => evalPV1Pure .cond (fun i => vec3 condRV α β i n ω)) =
      iteRV (bvEvalSigma0b φ ρ) α β := by
    funext n ω
    have hv0 : vec3 condRV α β 0 = condRV := rfl
    have hv1 : vec3 condRV α β 1 = α := rfl
    have hv2 : vec3 condRV α β 2 = β := rfl
    simp only [evalPV1Pure_cond, hv0, hv1, hv2, condRV, iteRV, bvEvalSigma0b]
    have hsb := evalPV1Pure_sigma0bFunc φ hφ (fun i => ρ i n ω)
    rw [hsb]
    by_cases h : evalSigma0b (fun i => ρ i n ω) φ = true <;> simp [h]
  rwa [heq] at hres

/-- Combine a nonempty list of candidate witness random variables `[w₀, …, wₖ]` via nested
`PV₁` decision-tree `iteRV` splits for a quantifier-free predicate `φ`. -/
def combineWitnessRVQF {Ω : SampleSpaceSeq} {ctx : Nat} (φ : PV1QFFormula false (ctx + 1))
    (ρ : Fin ctx → RV Ω) : RV Ω → List (RV Ω) → RV Ω
  | w₀, [] => w₀
  | w₀, w₁ :: ws => iteRV (bvEval φ (consRV w₀ ρ)) w₀ (combineWitnessRVQF φ ρ w₁ ws)

/-- **Exact Finite-Join Witnessing (`witness_join_exact`):**
For any nonempty list `w₀ :: ws` of random variables in a `PV₁`-closed family `F`, there exists a
single combined random variable `β ∈ F` whose truth event `⟦φ(β, ρ)⟧` equals the exact finite union
`⋁_{w ∈ w₀ :: ws} ⟦φ(w, ρ)⟧` pointwise everywhere on `Ω_n` (hence in `ℬ_F`). -/
theorem witness_join_exact {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    (φ : PV1QFFormula false (ctx + 1)) {ρ : Fin ctx → RV Ω} (hρ : EnvIn F ρ) :
    ∀ (w₀ : RV Ω) (ws : List (RV Ω)),
      F.mem w₀ → (∀ w ∈ ws, F.mem w) →
      ∃ β : RV Ω, F.mem β ∧
        bvEval φ (consRV β ρ) = Event.bigUnion ((w₀ :: ws).map (fun w => bvEval φ (consRV w ρ)))
  | w₀, [], hw₀, _ => by
      refine ⟨w₀, hw₀, ?_⟩
      funext n ω
      simp [Event.bigUnion]
  | w₀, w₁ :: ws, hw₀, hws => by
      have hw₁ : F.mem w₁ := hws w₁ List.mem_cons_self
      have htail : ∀ w ∈ ws, F.mem w := fun w hw => hws w (List.mem_cons_of_mem _ hw)
      obtain ⟨β', hβ', hEq'⟩ := witness_join_exact F φ hρ w₁ ws hw₁ htail
      let β := iteRV (bvEval φ (consRV w₀ ρ)) w₀ β'
      have hβ : F.mem β := F.iteQF_closed φ (envIn_consRV hw₀ hρ) hw₀ hβ'
      refine ⟨β, hβ, ?_⟩
      funext n ω
      have hpt : bvEval φ (consRV β ρ) n ω =
          (bvEval φ (consRV w₀ ρ) n ω || bvEval φ (consRV β' ρ) n ω) := by
        cases h0 : bvEval φ (consRV w₀ ρ) n ω with
        | true =>
            have hβeq : β n ω = w₀ n ω := by simp [β, iteRV, h0]
            have h1 : bvEval φ (consRV β ρ) n ω = bvEval φ (consRV w₀ ρ) n ω := by
              dsimp only [bvEval]; rw [consRV_eval_eq, consRV_eval_eq, hβeq]
            rw [h1, h0]; rfl
        | false =>
            have hβeq : β n ω = β' n ω := by simp [β, iteRV, h0]
            have h1 : bvEval φ (consRV β ρ) n ω = bvEval φ (consRV β' ρ) n ω := by
              dsimp only [bvEval]; rw [consRV_eval_eq, consRV_eval_eq, hβeq]
            rw [h1]; rfl
      rw [hpt, hEq']
      simp [Event.bigUnion]

/-- **Finite-Join Witnessing Preserves Truth (`witness_join_preserves_truth`):**
For any finite list `ws ⊆ F`, there is a single combined random variable `β ∈ F` covering the
union `⋁_{w ∈ ws} ⟦φ(w, ρ)⟧`. -/
theorem witness_join_preserves_truth {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    (φ : PV1QFFormula false (ctx + 1)) {ρ : Fin ctx → RV Ω} (hρ : EnvIn F ρ)
    (ws : List (RV Ω)) (hws : ∀ w ∈ ws, F.mem w) :
    ∃ β : RV Ω, F.mem β ∧
      Event.sub (Event.bigUnion (ws.map (fun w => bvEval φ (consRV w ρ))))
        (bvEval φ (consRV β ρ)) := by
  cases ws with
  | nil =>
      refine ⟨constRV Ω 0, F.const_mem 0, fun _ _ h => ?_⟩
      simp [Event.bigUnion] at h
  | cons w₀ ws' =>
      obtain ⟨β, hβ, hEq⟩ := witness_join_exact F φ hρ w₀ ws'
        (hws w₀ List.mem_cons_self) (fun w hw => hws w (List.mem_cons_of_mem _ hw))
      refine ⟨β, hβ, fun n ω h => ?_⟩
      rw [hEq]; exact h

/-- **Exact Finite-Join Witnessing for `Σ₀ᵇ` Formulas (`witness_join_sigma0b_exact`):**
Extends exact finite-join witnessing from quantifier-free formulas to all `Σ₀ᵇ` `BussForm`s. -/
theorem witness_join_sigma0b_exact {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    (φ : BussForm (ctx + 1)) (hφ : IsSigma0b φ = true) {ρ : Fin ctx → RV Ω} (hρ : EnvIn F ρ) :
    ∀ (w₀ : RV Ω) (ws : List (RV Ω)),
      F.mem w₀ → (∀ w ∈ ws, F.mem w) →
      ∃ β : RV Ω, F.mem β ∧
        bvEvalSigma0b φ (consRV β ρ) =
          Event.bigUnion ((w₀ :: ws).map (fun w => bvEvalSigma0b φ (consRV w ρ)))
  | w₀, [], hw₀, _ => by
      refine ⟨w₀, hw₀, ?_⟩
      funext n ω; simp [Event.bigUnion]
  | w₀, w₁ :: ws, hw₀, hws => by
      have hw₁ : F.mem w₁ := hws w₁ List.mem_cons_self
      have htail : ∀ w ∈ ws, F.mem w := fun w hw => hws w (List.mem_cons_of_mem _ hw)
      obtain ⟨β', hβ', hEq'⟩ := witness_join_sigma0b_exact F φ hφ hρ w₁ ws hw₁ htail
      let β := iteRV (bvEvalSigma0b φ (consRV w₀ ρ)) w₀ β'
      have hβ : F.mem β := F.iteSigma0b_closed φ hφ (envIn_consRV hw₀ hρ) hw₀ hβ'
      refine ⟨β, hβ, ?_⟩
      funext n ω
      have hpt : bvEvalSigma0b φ (consRV β ρ) n ω =
          (bvEvalSigma0b φ (consRV w₀ ρ) n ω || bvEvalSigma0b φ (consRV β' ρ) n ω) := by
        cases h0 : bvEvalSigma0b φ (consRV w₀ ρ) n ω with
        | true =>
            have hβeq : β n ω = w₀ n ω := by simp [β, iteRV, h0]
            have h1 : bvEvalSigma0b φ (consRV β ρ) n ω = bvEvalSigma0b φ (consRV w₀ ρ) n ω := by
              dsimp only [bvEvalSigma0b]; rw [consRV_eval_eq, consRV_eval_eq, hβeq]
            rw [h1, h0]; rfl
        | false =>
            have hβeq : β n ω = β' n ω := by simp [β, iteRV, h0]
            have h1 : bvEvalSigma0b φ (consRV β ρ) n ω = bvEvalSigma0b φ (consRV β' ρ) n ω := by
              dsimp only [bvEvalSigma0b]; rw [consRV_eval_eq, consRV_eval_eq, hβeq]
            rw [h1]; rfl
      rw [hpt, hEq']
      simp [Event.bigUnion]

/-- **Dual Finite-Meet Witnessing (`witness_meet_preserves_falsity`):**
Dually, for any nonempty list `w₀ :: ws ⊆ F`, there is a single counterexample random variable
`β ∈ F` achieving the exact finite intersection `⋀_{w ∈ w₀ :: ws} ⟦φ(w, ρ)⟧`. -/
theorem witness_meet_preserves_falsity {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    (φ : PV1QFFormula false (ctx + 1)) {ρ : Fin ctx → RV Ω} (hρ : EnvIn F ρ)
    (w₀ : RV Ω) (ws : List (RV Ω)) (hw₀ : F.mem w₀) (hws : ∀ w ∈ ws, F.mem w) :
    ∃ β : RV Ω, F.mem β ∧
      bvEval φ (consRV β ρ) = Event.bigInter ((w₀ :: ws).map (fun w => bvEval φ (consRV w ρ))) := by
  obtain ⟨β, hβ, hEq⟩ := witness_join_exact F (.neg φ) hρ w₀ ws hw₀ hws
  refine ⟨β, hβ, ?_⟩
  funext n ω
  have hpt := congrArg (fun E => E n ω) hEq
  dsimp only [bvEval, evalQF] at hpt
  have hne : ∀ (ls : List (RV Ω)),
      (Event.bigUnion (ls.map (fun w => bvEval (.neg φ) (consRV w ρ)))) n ω =
        !((Event.bigInter (ls.map (fun w => bvEval φ (consRV w ρ)))) n ω) := by
    intro ls
    induction ls with
    | nil => rfl
    | cons a as iha =>
        simp only [List.map_cons, Event.bigUnion, Event.bigInter, List.any_cons, List.all_cons] at iha ⊢
        rw [iha]
        change (!bvEval φ (consRV a ρ) n ω || !_) = !(bvEval φ (consRV a ρ) n ω && _)
        cases bvEval φ (consRV a ρ) n ω <;> cases Event.bigInter (as.map (fun w => bvEval φ (consRV w ρ))) n ω <;> rfl
  rw [hne] at hpt
  have hnot : (!(bvEval φ (consRV β ρ) n ω)) =
      !((Event.bigInter ((w₀ :: ws).map (fun w => bvEval φ (consRV w ρ)))) n ω) := hpt
  exact Bool.not_inj hnot

/-- Diagonal stage-gluing closure on a random-variable family `F`: given a sequence of members
`α_k ∈ F` and a stage schedule `sched : Nat → Nat`, the diagonally glued random variable
`fun n ω => α (sched n) n ω` belongs to `F`. -/
def DiagClosed {Ω : SampleSpaceSeq} (F : RVFamily Ω) : Prop :=
  ∀ (α : Nat → RV Ω) (sched : Nat → Nat), (∀ k, F.mem (α k)) → F.mem (fun n ω => α (sched n) n ω)

private def diagThresh (Nraw : Nat → Nat) : Nat → Nat
  | 0 => Nraw 0
  | k + 1 => Nat.max (diagThresh Nraw k + 1) (Nraw (k + 1))

private def diagBestIdx (T : Nat → Nat) (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => if T (k + 1) ≤ n then k + 1 else diagBestIdx T n k

/-- **Countable / Asymptotic Diagonal Join Witnessing (`countable_witness_join`):**
If a `PV₁`-closed family `F` is diagonally closed (`DiagClosed F`) and a countable sequence
`α : Nat → RV Ω` of members approaches truth of `φ` with vanishing error (`∀ k, ∃ N, ∀ n ≥ N,
errorCount (compl (bvEval φ (consRV (α k) ρ))) n * (n + 2)^k ≤ Ω.size n`), then there exists a
single diagonal witness `β ∈ F` forcing `φ(β, ρ)` with negligible error (`CoNegligible`). -/
theorem countable_witness_join {Ω : SampleSpaceSeq} (F : RVFamily Ω) (hdiag : DiagClosed F)
    {ctx : Nat} (φ : PV1QFFormula false (ctx + 1)) (ρ : Fin ctx → RV Ω)
    (α : Nat → RV Ω) (hα : ∀ k, F.mem (α k))
    (hlim : ∀ k : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
      errorCount (Event.compl (bvEval φ (consRV (α k) ρ))) n * (n + 2) ^ k ≤ Ω.size n) :
    ∃ β : RV Ω, F.mem β ∧ CoNegligible (bvEval φ (consRV β ρ)) := by
  let Nraw : Nat → Nat := fun k => Classical.choose (hlim k)
  have hNraw : ∀ k n, Nraw k ≤ n →
      errorCount (Event.compl (bvEval φ (consRV (α k) ρ))) n * (n + 2) ^ k ≤ Ω.size n :=
    fun k => Classical.choose_spec (hlim k)
  let T : Nat → Nat := diagThresh Nraw
  have hthresh_ge : ∀ k, Nraw k ≤ T k := by
    intro k; cases k with
    | zero => exact Nat.le_refl _
    | succ k => exact Nat.le_max_right _ _
  have hthresh_strict : ∀ k, T k < T (k + 1) := by
    intro k; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (T k)) (Nat.le_max_left _ _)
  have hthresh_mono : ∀ {a b}, a ≤ b → T a ≤ T b := by
    intro a b hab
    induction hab with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (hthresh_strict _))
  have hthresh_ge_id : ∀ k, k ≤ T k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.lt_of_le_of_lt ih (hthresh_strict k)
  have hbest_le : ∀ n m, T 0 ≤ n → T (diagBestIdx T n m) ≤ n := by
    intro n m h0
    induction m with
    | zero => exact h0
    | succ m ih =>
        dsimp only [diagBestIdx]
        split_ifs with h
        · exact h
        · exact ih
  have hbest_ge : ∀ n m k, k ≤ m → T k ≤ n → k ≤ diagBestIdx T n m := by
    intro n m
    induction m with
    | zero => intro k hk _; omega
    | succ m ih =>
        intro k hk htk
        dsimp only [diagBestIdx]
        split_ifs with h
        · exact hk
        · by_cases hkm : k = m + 1
          · subst hkm; exact False.elim (h htk)
          · exact ih k (by omega) htk
  let sched : Nat → Nat := fun n => diagBestIdx T n n
  let β : RV Ω := fun n ω => α (sched n) n ω
  refine ⟨β, hdiag α sched hα, ?_⟩
  intro k
  refine ⟨T k, fun n hn => ?_⟩
  have h0 : T 0 ≤ n := Nat.le_trans (hthresh_mono (Nat.zero_le k)) hn
  have hkn : k ≤ n := Nat.le_trans (hthresh_ge_id k) hn
  have hk_le_sched : k ≤ sched n := hbest_ge n n k hkn hn
  have hN_le : Nraw (sched n) ≤ n := Nat.le_trans (hthresh_ge (sched n)) (hbest_le n n h0)
  have hbound := hNraw (sched n) n hN_le
  have hcnt : errorCount (Event.compl (bvEval φ (consRV β ρ))) n =
      errorCount (Event.compl (bvEval φ (consRV (α (sched n)) ρ))) n := by
    apply countFin_eq_of_ext; intro ω
    simp only [Event.compl, bvEval]
    rw [consRV_eval_eq, consRV_eval_eq]
  rw [hcnt]
  have hpow : (n + 2) ^ k ≤ (n + 2) ^ (sched n) := Nat.pow_le_pow_right (by omega) hk_le_sched
  exact Nat.le_trans (Nat.mul_le_mul_left _ hpow) hbound

/-! ## Section 3: Boolean-Valued Semantics, `K(F)` Forcing Soundness & Witnessing -/

/-- `K(F)`-forcing of a quantifier-free `PV₁` formula: `⟦φ(ρ)⟧ = 1` in `ℬ_F`. -/
def ForcesQF {Ω : SampleSpaceSeq} (_F : RVFamily Ω) {ctx : Nat}
    (φ : PV1QFFormula false ctx) (ρ : Fin ctx → RV Ω) : Prop :=
  Negligible (Event.compl (bvEval φ ρ))

/-- Existential witnessing in `K(F)`: there exists `α ∈ F` such that `K(F) ⊩ φ(α, ρ)`. -/
def ForcesExists {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    (φ : PV1QFFormula false (ctx + 1)) (ρ : Fin ctx → RV Ω) : Prop :=
  ∃ α : RV Ω, F.mem α ∧ ForcesQF F φ (consRV α ρ)

/-- Quantitative `ε`-forcing: `Pr_{ω ∈ Ω_n}[φ(ρ(ω)) = false] ≤ num(n) / den(n)`. -/
def ForcesQFEps {Ω : SampleSpaceSeq} (_F : RVFamily Ω) {ctx : Nat}
    (φ : PV1QFFormula false ctx) (ρ : Fin ctx → RV Ω) (num den : Nat → Nat) : Prop :=
  ErrorFractionLe (Event.compl (bvEval φ ρ)) num den

/-- `K(F)`-forcing of a `Σ₀ᵇ` `BussForm`: `⟦φ(ρ)⟧ = 1` in `ℬ_F`. -/
def ForcesSigma0b {Ω : SampleSpaceSeq} (_F : RVFamily Ω) {ctx : Nat}
    (φ : BussForm ctx) (ρ : Fin ctx → RV Ω) : Prop :=
  Negligible (Event.compl (bvEvalSigma0b φ ρ))

/-- Bounded existential witnessing in `K(F)` for a `Σ₀ᵇ` matrix `φ`: there exists `α ∈ F` such
that `α ≤ t(ρ) ∧ φ(α, ρ)` fails only on a negligible set. -/
def ForcesBoundedExists {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) (ρ : Fin ctx → RV Ω) : Prop :=
  ∃ α : RV Ω, F.mem α ∧
    Negligible (fun n ω =>
      !(decide (α n ω ≤ evalTermRV ρ t n ω) && bvEvalSigma0b φ (consRV α ρ) n ω))

/-- Bounded existential witnessing in `K(F)` for an arbitrary `BussForm` matrix `φ` (including
full `Σ₁ᵇ` bodies): there exists `α ∈ F` and a negligible error event `E` outside which
`α(ω) ≤ t(ρ(ω))` and `Sat (α(ω), ρ(ω)) φ` hold. -/
def ForcesSat {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) (ρ : Fin ctx → RV Ω) : Prop :=
  ∃ α : RV Ω, F.mem α ∧
    ∃ E : Event Ω, Negligible E ∧
      ∀ (n : Nat) (ω : Fin (Ω.size n)), E n ω = false →
        α n ω ≤ evalTermRV ρ t n ω ∧ Sat (consEnv (α n ω) (fun i => ρ i n ω)) φ

/-- Disjunction of a finite list of quantifier-free `PV₁` formulas. -/
def bigDisjQF {ctx : Nat} : List (PV1QFFormula false ctx) → PV1QFFormula false ctx
  | [] => .bot
  | φ :: Δ => .disj φ (bigDisjQF Δ)

/-- `evalQF` of `bigDisjQF Δ` is `true` iff some `δ ∈ Δ` evaluates to `true`. -/
theorem evalQF_bigDisjQF_iff {ctx : Nat} (α : OracleFamily) (ρ : Fin ctx → Nat) :
    ∀ (Δ : List (PV1QFFormula false ctx)),
      evalQF α ρ (bigDisjQF Δ) = true ↔ ∃ δ ∈ Δ, evalQF α ρ δ = true
  | [] => by simp [bigDisjQF, evalQF]
  | φ :: Δ => by
      simp only [bigDisjQF, evalQF, Bool.or_eq_true, evalQF_bigDisjQF_iff α ρ Δ]
      constructor
      · rintro (h | ⟨δ, hδ, h⟩)
        · exact ⟨φ, List.mem_cons_self, h⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hδ, h⟩
      · rintro ⟨δ, hδ, h⟩
        rcases List.mem_cons.mp hδ with rfl | htail
        · exact Or.inl h
        · exact Or.inr ⟨δ, htail, h⟩

/-- Structural Boolean-valued evaluation laws for `bvEval`. -/
theorem bvEval_bot {Ω : SampleSpaceSeq} {ctx : Nat} (ρ : Fin ctx → RV Ω) :
    bvEval (.bot : PV1QFFormula false ctx) ρ = Event.bot Ω := rfl

/-- Boolean-valued evaluation of `.top`. -/
theorem bvEval_top {Ω : SampleSpaceSeq} {ctx : Nat} (ρ : Fin ctx → RV Ω) :
    bvEval (.top : PV1QFFormula false ctx) ρ = Event.top Ω := rfl

/-- Boolean-valued evaluation of `.neg`. -/
theorem bvEval_neg {Ω : SampleSpaceSeq} {ctx : Nat} (φ : PV1QFFormula false ctx)
    (ρ : Fin ctx → RV Ω) :
    bvEval (.neg φ) ρ = Event.compl (bvEval φ ρ) := rfl

/-- Boolean-valued evaluation of `.conj`. -/
theorem bvEval_conj {Ω : SampleSpaceSeq} {ctx : Nat} (φ ψ : PV1QFFormula false ctx)
    (ρ : Fin ctx → RV Ω) :
    bvEval (.conj φ ψ) ρ = Event.inter (bvEval φ ρ) (bvEval ψ ρ) := rfl

/-- Boolean-valued evaluation of `.disj`. -/
theorem bvEval_disj {Ω : SampleSpaceSeq} {ctx : Nat} (φ ψ : PV1QFFormula false ctx)
    (ρ : Fin ctx → RV Ω) :
    bvEval (.disj φ ψ) ρ = Event.union (bvEval φ ρ) (bvEval ψ ρ) := rfl

/-- Boolean-valued evaluation of `.impl`. -/
theorem bvEval_impl {Ω : SampleSpaceSeq} {ctx : Nat} (φ ψ : PV1QFFormula false ctx)
    (ρ : Fin ctx → RV Ω) :
    bvEval (.impl φ ψ) ρ = Event.imp (bvEval φ ρ) (bvEval ψ ρ) := rfl

/-- **Zero-Error Pointwise Soundness of `PV₁` + `PIND` in `K(F)` (`krajicek_pv1_pointwise_soundness`):**
Every quantifier-free sequent derivation `PV1SeqProof false Γ Δ .bot` holds pointwise at EVERY
sample point `(n, ω)` (`Pr = 1`, zero error!). -/
theorem krajicek_pv1_pointwise_soundness {Ω : SampleSpaceSeq} {ctx : Nat}
    {Γ Δ : List (PV1QFFormula false ctx)}
    (π : PV1SeqProof false Γ Δ .bot) (ρ : Fin ctx → RV Ω) (n : Nat) (ω : Fin (Ω.size n))
    (hΓ : ∀ γ ∈ Γ, bvEval γ ρ n ω = true) :
    bvEval (bigDisjQF Δ) ρ n ω = true := by
  cases hΔ : bvEval (bigDisjQF Δ) ρ n ω with
  | true => rfl
  | false =>
      have hallFalse : ∀ δ ∈ Δ, evalQF defaultOracleFamily (fun i => ρ i n ω) δ = false := by
        intro δ hδ
        cases hval : evalQF defaultOracleFamily (fun i => ρ i n ω) δ with
        | false => rfl
        | true =>
            have htrue := (evalQF_bigDisjQF_iff defaultOracleFamily (fun i => ρ i n ω) Δ).mpr
              ⟨δ, hδ, hval⟩
            change evalQF defaultOracleFamily (fun i => ρ i n ω) (bigDisjQF Δ) = false at hΔ
            rw [htrue] at hΔ; cases hΔ
      obtain ⟨_, hbot⟩ := pv1_eq_pind_sound π defaultOracleFamily (fun i => ρ i n ω) hΓ hallFalse
      cases hbot

private theorem list_not_all_true {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (¬ ∀ x ∈ xs, p x = true) → ∃ x ∈ xs, p x = false
  | [], h => False.elim (h (fun _ hx => nomatch hx))
  | a :: as, h => by
      cases ha : p a with
      | false => exact ⟨a, List.mem_cons_self, ha⟩
      | true =>
          have hnot : ¬ ∀ x ∈ as, p x = true := fun has =>
            h fun x hx => by
              rcases List.mem_cons.mp hx with rfl | ht
              · exact ha
              · exact has x ht
          obtain ⟨x, hx, hf⟩ := list_not_all_true p as hnot
          exact ⟨x, List.mem_cons_of_mem _ hx, hf⟩

private theorem list_not_all_false {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (¬ ∀ x ∈ xs, p x = false) → ∃ x ∈ xs, p x = true
  | [], h => False.elim (h (fun _ hx => nomatch hx))
  | a :: as, h => by
      cases ha : p a with
      | true => exact ⟨a, List.mem_cons_self, ha⟩
      | false =>
          have hnot : ¬ ∀ x ∈ as, p x = false := fun has =>
            h fun x hx => by
              rcases List.mem_cons.mp hx with rfl | ht
              · exact ha
              · exact has x ht
          obtain ⟨x, hx, ht⟩ := list_not_all_false p as hnot
          exact ⟨x, List.mem_cons_of_mem _ hx, ht⟩

/-- **Theorem 1: Fundamental Soundness of `K(F)` for `PV₁` (`krajicek_pv1_forcing_soundness`):**
Every `PV₁` + `PIND` sequent theorem `PV1SeqProof false Γ Δ .bot` is forced in `K(F)`: if every
hypothesis `γ ∈ Γ` is forced (`⟦γ(ρ)⟧ = 1` in `ℬ_F`), then `bigDisjQF Δ` is forced
(`⟦⋁ Δ(ρ)⟧ = 1` in `ℬ_F`). -/
theorem krajicek_pv1_forcing_soundness {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    {Γ Δ : List (PV1QFFormula false ctx)}
    (π : PV1SeqProof false Γ Δ .bot) (ρ : Fin ctx → RV Ω)
    (hΓ : ∀ γ ∈ Γ, ForcesQF F γ ρ) :
    ForcesQF F (bigDisjQF Δ) ρ := by
  refine negligible_subset ?_ (negligible_bigUnion (Γ.map (fun γ => Event.compl (bvEval γ ρ))) ?_)
  · intro n ω hfail
    simp only [Event.compl, Bool.not_eq_true'] at hfail
    simp only [Event.bigUnion, List.any_eq_true, List.mem_map]
    by_cases hall : ∀ γ ∈ Γ, bvEval γ ρ n ω = true
    · have hok := krajicek_pv1_pointwise_soundness π ρ n ω hall
      rw [hok] at hfail; cases hfail
    · obtain ⟨γ, hγ, hf⟩ := list_not_all_true (fun γ => bvEval γ ρ n ω) Γ hall
      refine ⟨Event.compl (bvEval γ ρ), ⟨γ, hγ, rfl⟩, ?_⟩
      simp [Event.compl, hf]
  · intro E hE
    rcases List.mem_map.mp hE with ⟨γ, hγ, rfl⟩
    exact hΓ γ hγ

/-- **Quantitative `ε`-Forcing Soundness of `PV₁` (`krajicek_pv1_eps_forcing_soundness`):**
For a single-hypothesis `PV₁` deduction `PV1SeqProof false [γ] Δ .bot`, any quantitative error
bound `Pr[γ = false] ≤ num / den` transfers with zero overhead to `bigDisjQF Δ`. -/
theorem krajicek_pv1_eps_forcing_soundness {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    {γ : PV1QFFormula false ctx} {Δ : List (PV1QFFormula false ctx)}
    (π : PV1SeqProof false [γ] Δ .bot) (ρ : Fin ctx → RV Ω) (num den : Nat → Nat)
    (hγ : ForcesQFEps F γ ρ num den) :
    ForcesQFEps F (bigDisjQF Δ) ρ num den := by
  intro n
  have hsub : errorCount (Event.compl (bvEval (bigDisjQF Δ) ρ)) n ≤
      errorCount (Event.compl (bvEval γ ρ)) n := by
    apply countFin_mono; intro ω hω
    simp only [Event.compl, Bool.not_eq_true'] at hω ⊢
    cases hval : bvEval γ ρ n ω with
    | false => rfl
    | true =>
        have hok := krajicek_pv1_pointwise_soundness π ρ n ω (fun γ' hγ' => by
          obtain rfl := List.mem_singleton.mp hγ'; exact hval)
        rw [hok] at hω; cases hω
  exact Nat.le_trans (Nat.mul_le_mul_right _ hsub) (hγ n)

/-- **Existential Witnessing for `PV₁` Sequents in `K(F)` (`krajicek_pv1_seq_witnessing_in_KF`):**
Every `PV1SeqProof false Γ Δ target` yields a random variable `α ∈ F` witnessing `target`
pointwise wherever `Γ` holds and `Δ` fails, hence forcing `ForcesExists F target ρ`. -/
theorem krajicek_pv1_seq_witnessing_in_KF {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    {Γ Δ : List (PV1QFFormula false ctx)} {target : PV1QFFormula false (ctx + 1)}
    (π : PV1SeqProof false Γ Δ target) {ρ : Fin ctx → RV Ω} (hρ : EnvIn F ρ) :
    ∃ α : RV Ω, F.mem α ∧
      (∀ (n : Nat) (ω : Fin (Ω.size n)),
        (∀ γ ∈ Γ, bvEval γ ρ n ω = true) →
        (∀ δ ∈ Δ, bvEval δ ρ n ω = false) →
        bvEval target (consRV α ρ) n ω = true) ∧
      ((∀ γ ∈ Γ, ForcesQF F γ ρ) →
       (∀ δ ∈ Δ, ForcesQF F (.neg δ) ρ) →
       ForcesQF F target (consRV α ρ)) := by
  obtain ⟨w, hw⟩ := pv1_herbrand_witnessing π
  let α : RV Ω := evalTermRV ρ w
  have hα : F.mem α := F.term_closed hρ w
  have hpt : ∀ (n : Nat) (ω : Fin (Ω.size n)),
      (∀ γ ∈ Γ, bvEval γ ρ n ω = true) →
      (∀ δ ∈ Δ, bvEval δ ρ n ω = false) →
      bvEval target (consRV α ρ) n ω = true := by
    intro n ω hΓ hΔ
    dsimp only [bvEval]
    rw [consRV_eval_eq]
    exact hw defaultOracleFamily (fun i => ρ i n ω) hΓ hΔ
  refine ⟨α, hα, hpt, fun hΓ hΔ => ?_⟩
  have hBad : Negligible (Event.union
      (Event.bigUnion (Γ.map (fun γ => Event.compl (bvEval γ ρ))))
      (Event.bigUnion (Δ.map (fun δ => bvEval δ ρ)))) := by
    refine negligible_union (negligible_bigUnion _ ?_) (negligible_bigUnion _ ?_)
    · intro E hE; rcases List.mem_map.mp hE with ⟨γ, hγ, rfl⟩; exact hΓ γ hγ
    · intro E hE; rcases List.mem_map.mp hE with ⟨δ, hδ, rfl⟩
      have hd := hΔ δ hδ
      have heq : Event.compl (bvEval (.neg δ) ρ) = bvEval δ ρ := by
        funext n ω; simp [Event.compl, bvEval, evalQF]
      unfold ForcesQF at hd; rwa [heq] at hd
  refine negligible_subset (fun n ω hfail => ?_) hBad
  simp only [Event.compl, Bool.not_eq_true'] at hfail
  simp only [Event.union, Event.bigUnion, Bool.or_eq_true, List.any_eq_true, List.mem_map]
  by_cases hG : ∀ γ ∈ Γ, bvEval γ ρ n ω = true
  · by_cases hD : ∀ δ ∈ Δ, bvEval δ ρ n ω = false
    · have hok := hpt n ω hG hD
      rw [hok] at hfail; cases hfail
    · right
      obtain ⟨δ, hδ, ht⟩ := list_not_all_false (fun δ => bvEval δ ρ n ω) Δ hD
      exact ⟨bvEval δ ρ, ⟨δ, hδ, rfl⟩, ht⟩
  · left
    obtain ⟨γ, hγ, hf⟩ := list_not_all_true (fun γ => bvEval γ ρ n ω) Γ hG
    exact ⟨Event.compl (bvEval γ ρ), ⟨γ, hγ, rfl⟩, by simp [Event.compl, hf]⟩

/-- **Theorem 2A (`krajicek_s12_forcing_witnessing`):**
Every `S¹₂`-provable `∀Σ₁ᵇ` sentence `∃y ≤ t(x), φ(y, x)` (`φ ∈ Σ₁ᵇ`) is constructively witnessed
in every `PV₁`-closed random-variable family `K(F)` by an element `α ∈ F` with zero error
(`Pr = 1`). When `φ` is `Σ₀ᵇ`, `ForcesBoundedExists F t φ ρ` holds with zero error. -/
theorem krajicek_s12_forcing_witnessing {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (hφ : IsSigma1b φ = true) (π : S12Proof [] [.exB t φ])
    {ρ : Fin ctx → RV Ω} (hρ : EnvIn F ρ) :
    ∃ α : RV Ω, F.mem α ∧
      (∀ (n : Nat) (ω : Fin (Ω.size n)),
        α n ω ≤ evalTermRV ρ t n ω ∧ Sat (consEnv (α n ω) (fun i => ρ i n ω)) φ) ∧
      ForcesSat F t φ ρ ∧
      (IsSigma0b φ = true → ForcesBoundedExists F t φ ρ) := by
  obtain ⟨f, hf⟩ := s12_witnessing_extracts_pv1 hφ π
  let α : RV Ω := evalTermRV ρ f
  have hα : F.mem α := F.term_closed hρ f
  have hpt : ∀ (n : Nat) (ω : Fin (Ω.size n)),
      α n ω ≤ evalTermRV ρ t n ω ∧ Sat (consEnv (α n ω) (fun i => ρ i n ω)) φ :=
    fun n ω => hf (fun i => ρ i n ω)
  refine ⟨α, hα, hpt, ⟨α, hα, Event.bot Ω, negligible_false Ω, fun n ω _ => hpt n ω⟩, fun h0 => ?_⟩
  refine ⟨α, hα, ?_⟩
  have hbot : (fun n ω =>
      !(decide (α n ω ≤ evalTermRV ρ t n ω) && bvEvalSigma0b φ (consRV α ρ) n ω)) =
      Event.bot Ω := by
    funext n ω
    have ⟨hle, hsat⟩ := hpt n ω
    have hsb : bvEvalSigma0b φ (consRV α ρ) n ω = true := by
      dsimp only [bvEvalSigma0b]
      rw [consRV_eval_eq]
      exact (evalSigma0b_iff_sat (consEnv (α n ω) (fun i => ρ i n ω)) h0).mpr hsat
    simp [Event.bot, hle, hsb]
  rw [hbot]; exact negligible_false Ω

/-- **Intuitionistic `IS¹₂` Witnessing in `K(F)` (`krajicek_is12_forcing_witnessing`):**
Every `IS¹₂`-provable `∀Σ₁ᵇ` sentence is witnessed in `K(F)` with zero error. -/
theorem krajicek_is12_forcing_witnessing {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (hφ : IsSigma1b φ = true) (π : IS12Proof [] (.exB t φ))
    {ρ : Fin ctx → RV Ω} (hρ : EnvIn F ρ) :
    ForcesSat F t φ ρ := by
  obtain ⟨_, _, _, hsat, _⟩ := krajicek_s12_forcing_witnessing F hφ (is12_to_s12 π) hρ
  exact hsat

/-- **General `S¹₂` Sequent Witnessing in `K(F)` (`krajicek_s12_sequent_forcing_witnessing`):**
Every `S¹₂` sequent derivation `S12Proof Γ Δ` lifts to a `K(F)` witness transformer mapping any
random-variable witness `wΓ ∈ F` for `Γ` to a random-variable witness `wΔ ∈ F` for `Δ` with
zero error. -/
theorem krajicek_s12_sequent_forcing_witnessing {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (π : S12Proof Γ Δ)
    {ρ : Fin ctx → RV Ω} (hρ : EnvIn F ρ) {wΓ : RV Ω} (hwΓ : F.mem wΓ) :
    ∃ wΔ : RV Ω, F.mem wΔ ∧
      ∀ (n : Nat) (ω : Fin (Ω.size n)),
        witnessAll (fun i => ρ i n ω) (wΓ n ω) Γ = true →
        witnessAny (fun i => ρ i n ω) (wΔ n ω) Δ = true := by
  obtain ⟨f, hf⟩ := s12_sigma1b_witnessing_pv1 π
  let wΔ : RV Ω := fun n ω => evalPV1Pure f (fun i => consRV wΓ ρ i n ω)
  have hwΔ : F.mem wΔ := F.pv1_closed f (consRV wΓ ρ) (envIn_consRV hwΓ hρ)
  refine ⟨wΔ, hwΔ, fun n ω h => ?_⟩
  dsimp only [wΔ]
  rw [consRV_eval_eq]
  exact hf (fun i => ρ i n ω) (wΓ n ω) h

/-- **Theorem 2B (`krajicek_kpt_witnessing_in_KF` — Witnessing Theorem for `K(F)`):**
Combines `PV₁` Herbrand witnessing (`PV1SeqProof false [] [] target`) and Buss `S¹₂` witnessing
(`S12Proof [] [.exB t φ]`): any provable existential statement is constructively forced in `K(F)`
by a random variable `α ∈ F`, and conversely any `k`-tuple of `PV₁` student strategies witnessing a
`∀∃∀` formula cannot be simultaneously refuted on a non-negligible set by `k` counterexample
random variables in `F`. -/
theorem krajicek_kpt_witnessing_in_KF {Ω : SampleSpaceSeq} (F : RVFamily Ω) :
    (∀ {ctx : Nat} {target : PV1QFFormula false (ctx + 1)}
      (_ : PV1SeqProof false [] [] target) {ρ : Fin ctx → RV Ω},
      EnvIn F ρ → ForcesExists F target ρ) ∧
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      IsSigma1b φ = true → S12Proof [] [.exB t φ] →
      ∀ {ρ : Fin ctx → RV Ω}, EnvIn F ρ → ForcesSat F t φ ρ) ∧
    (∀ {ctx : Nat} {φ : PV1QFFormula false (ctx + 2)} {ρ : Fin ctx → RV Ω}
      (students : List (PV1Term false ctx)),
      (∀ (x : Fin ctx → Nat) (z : Nat),
        ∃ s ∈ students, evalQF defaultOracleFamily (consEnv z (consEnv (evalTermPure x s) x)) φ = true) →
      EnvIn F ρ →
      ∀ (γ : RV Ω), F.mem γ →
        ∃ β : RV Ω, F.mem β ∧ ForcesQF F φ (consRV γ (consRV β ρ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ctx target π ρ hρ
    obtain ⟨α, hα, _, hforce⟩ := krajicek_pv1_seq_witnessing_in_KF F π hρ
    exact ⟨α, hα, hforce (fun _ h => nomatch h) (fun _ h => nomatch h)⟩
  · intro ctx t φ hφ π ρ hρ
    obtain ⟨_, _, _, hsat, _⟩ := krajicek_s12_forcing_witnessing F hφ π hρ
    exact hsat
  · intro ctx φ ρ students hwin hρ γ hγ
    -- Combine the student random variables `[evalTermRV ρ s | s ∈ students]` via `witness_join`.
    let swapped : PV1QFFormula false (ctx + 2) :=
      φ.rename (Fin.cases (Fin.succ 0) (Fin.cases 0 (fun i => i.succ.succ)))
    let candRVs : List (RV Ω) := students.map (evalTermRV ρ)
    have hcands : ∀ w ∈ candRVs, F.mem w := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨s, _, rfl⟩
      exact F.term_closed hρ s
    obtain ⟨β, hβ, hsub⟩ := witness_join_preserves_truth F swapped (envIn_consRV hγ hρ) candRVs hcands
    refine ⟨β, hβ, ?_⟩
    have htop : bvEval φ (consRV γ (consRV β ρ)) = Event.top Ω := by
      funext n ω
      have hren : ∀ w : RV Ω,
          bvEval swapped (consRV w (consRV γ ρ)) n ω = bvEval φ (consRV γ (consRV w ρ)) n ω := by
        intro w
        dsimp only [bvEval, swapped]
        rw [evalQF_rename]
        congr 1; funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => cases j using Fin.cases <;> rfl
      rw [← hren β]
      apply hsub n ω
      obtain ⟨s, hs, hsat⟩ := hwin (fun i => ρ i n ω) (γ n ω)
      simp only [Event.bigUnion, List.any_eq_true, List.mem_map]
      refine ⟨bvEval swapped (consRV (evalTermRV ρ s) (consRV γ ρ)),
        ⟨evalTermRV ρ s, List.mem_map.mpr ⟨s, hs, rfl⟩, rfl⟩, ?_⟩
      rw [hren (evalTermRV ρ s)]
      dsimp only [bvEval]
      rw [consRV_eval_eq, consRV_eval_eq]
      exact hsat
    unfold ForcesQF
    rw [htop]
    exact coNegligible_top Ω

/-- **Pure `K(F)` Countermodel Unprovability Criterion (`kf_pure_countermodel_implies_unprovable`):**
If a `PV₁`-closed random-variable family `F` over `Ω` and environment `ρ ∈ F` admit NO witness
`β ∈ F` forcing `∃y ≤ t(ρ), φ(y, ρ)` with negligible error (i.e., every `β ∈ F` fails on a
non-negligible fraction of `Ω_n`), then neither `S¹₂` nor `IS¹₂` proves `∃y ≤ t(x), φ(y, x)`. -/
theorem kf_pure_countermodel_implies_unprovable {ctx : Nat}
    {t : PV1Term false ctx} {φ : BussForm (ctx + 1)} (hφ : IsSigma0b φ = true)
    (hcounter : ∃ (Ω : SampleSpaceSeq) (F : RVFamily Ω) (ρ : Fin ctx → RV Ω),
      EnvIn F ρ ∧ ¬ ForcesBoundedExists F t φ ρ) :
    ¬ S12Proof [] [.exB t φ] ∧ ¬ IS12Proof [] (.exB t φ) := by
  rcases hcounter with ⟨Ω, F, ρ, hρ, hfail⟩
  have h1 : ¬ S12Proof [] [.exB t φ] := fun π => by
    obtain ⟨_, _, _, _, hbe⟩ := krajicek_s12_forcing_witnessing F (isSigma1b_of_isSigma0b hφ) π hρ
    exact hfail (hbe hφ)
  exact ⟨h1, fun π => h1 (is12_to_s12 π)⟩

end PNP.KrajicekRandomForcing
