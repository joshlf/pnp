/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PNP.FS04ProbabilisticAdviceMachineCore

/-!
# Fortnow–Santhanam Interval-Partition, Binary-Tree Delayed Diagonalization, and Padding Core

This module builds the combinatorial and diagonalization machinery underlying the
Fortnow–Santhanam (*FOCS 2004*, pp. 319–324, `doi:10.1109/focs.2004.33`) hierarchy theorems
for probabilistic polynomial time with one bit of non-uniform advice:

1. **Cantor Pairing & Disjoint Linear Intervals (`Section 1`):**
   - Explicit bijection `pairNat / unpairLeft / unpairRight` enumerating all pairs
     `(machineCode i, timeConstant C)` across infinitely many stages `e`.
   - Rapidly growing disjoint linear intervals `[linStart c e, linEnd c e]` supporting
     backwards-induction delayed diagonalization for advice-free `PromiseBPTIME`
     (`promiseDiag_not_in_lower`) and for the `(a → a + 1)`-bit advice-step hierarchy
     (`adviceStepDiag_valid`, `adviceStepDiag_not_in_lower`).
2. **One-Bit Advice Binary-Tree Delayed Diagonalization (`Section 2`):**
   - For each exponent `c ≥ 1`, sets `treeAlpha c := 2 ^ (c + 1)` and
     `treeExp c := c * treeAlpha c + 2`, partitioning `Nat` into pairwise disjoint
     depth-`K_e` complete binary trees of input lengths `treeNodeLen c e j s` where each
     level `j` jumps by exponent `treeAlpha c` to level `j + 1`.
   - At every non-root node `n = treeNodeLen c e j (b :: s')`, the **single bit of advice**
     `fs04TreeDiagAdvice` indicates whether machine `M_i` with fixed advice `[b]` satisfies
     the semantic promise at parent length `m = treeNodeLen c e (j + 1) s'`.
   - At the root `N_e = treeNodeLen c e K_e []`, `N_e` dominates `2 ^ (C * (v^c + v + 1))`
     for every leaf `v`, enabling deterministic brute-force complementation of `M_i(x_v, [b_0])`.
   - Following `M_i`'s arbitrary `1`-bit advice sequence `β` down from the root to leaf `s_0`
     forces a direct contradiction (`fs04TreeDiag_not_in_lower`), with parallel proofs for
     one-sided error `RTIME/1` (`fs04TreeDiagRP_not_in_lower`) and zero-error `ZPTIME/1`
     (`fs04TreeDiagZPP_not_in_lower`).
3. **Injective One-Bit-Preserving Polynomial Padding (`Section 3`):**
   - Strictly increasing padding length `padLen c q n` satisfying `n ^ (q + 1) ≤ (padLen c q n) ^ (c + 1)`
     and `(padLen c q n) ^ c ≤ 4 ^ c * (n ^ q + 1)` for all `1 ≤ c ≤ q`, together with
     exact `padWord / unpadWord` round-trip proofs enabling translational collapse from
     `n^{c+1} ⊆ n^c` to `n^d ⊆ n^c` for arbitrary `d` while preserving `1` bit of advice.
-/

namespace PNP.FS04DelayedDiagonalizationCore

open PNP.FS04ProbabilisticAdviceMachineCore

/-- Congruence of `accProb` across machines with equal coin budgets and matching kernels. -/
theorem accProb_congr {M₁ M₂ : ProbAdviceMachine} {x₁ x₂ α₁ α₂ : BitWord}
    (ht : M₁.timeBound x₁.length = M₂.timeBound x₂.length)
    (hrun : ∀ r : BitWord, r.length = M₁.timeBound x₁.length →
      M₁.run x₁ α₁ r = M₂.run x₂ α₂ r) :
    accProb M₁ x₁ α₁ = accProb M₂ x₂ α₂ := by
  have hcnt : accCount M₁ x₁ α₁ = accCount M₂ x₂ α₂ := by
    unfold accCount
    refine Finset.card_bij
      (fun r _ => ⟨r.val, by rw [← ht]; exact r.isLt⟩) ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      have hbits :
          bitsOfFin (M₂.timeBound x₂.length) ⟨r.val, by rw [← ht]; exact r.isLt⟩ =
          bitsOfFin (M₁.timeBound x₁.length) r := by
        apply List.ext_getElem
        · simp [bitsOfFin_length, ht]
        · intro j hj₁ hj₂
          simp [bitsOfFin]
      rw [hbits, ← hrun _ (bitsOfFin_length _ r)]
      exact hr
    · intro r₁ _ r₂ _ heq
      ext
      exact congrArg (Fin.val : Fin (2 ^ M₂.timeBound x₂.length) → Nat) heq
    · intro r₂ hr₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₂
      refine ⟨⟨r₂.val, by rw [ht]; exact r₂.isLt⟩, ?_, by ext; rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hbits :
          bitsOfFin (M₁.timeBound x₁.length) ⟨r₂.val, by rw [ht]; exact r₂.isLt⟩ =
          bitsOfFin (M₂.timeBound x₂.length) r₂ := by
        apply List.ext_getElem
        · simp [bitsOfFin_length, ht]
        · intro j hj₁ hj₂
          simp [bitsOfFin]
      rw [hrun _ (bitsOfFin_length _ _), hbits]
      exact hr₂
  unfold accProb
  rw [hcnt, ht]

/-- Congruence of `roundAccProb` across machines with equal coin budgets and matching kernels. -/
theorem roundAccProb_congr {M₁ M₂ : ProbAdviceMachine} {x₁ x₂ α₁ α₂ : BitWord}
    (ht : M₁.timeBound x₁.length = M₂.timeBound x₂.length)
    (hrun : ∀ r : BitWord, r.length = M₁.timeBound x₁.length →
      M₁.run x₁ α₁ r = M₂.run x₂ α₂ r) :
    roundAccProb M₁ x₁ α₁ = roundAccProb M₂ x₂ α₂ := by
  rw [Bool.eq_iff_iff, roundAccProb_eq_true_iff, roundAccProb_eq_true_iff, accProb_congr ht hrun]

/-! ## Section 1: Pairing, Disjoint Linear Intervals, `PromiseBPTIME`, and `(a → a + 1)` Engine -/

/-- Tripling-friendly Cantor-style pairing of `(i, C)` via `Nat.pair`. -/
def pairStage (i C : Nat) : Nat := Nat.pair i C

/-- Recover the machine code index `i` from stage index `e`. -/
def stageCode (e : Nat) : Nat := (Nat.unpair e).1

/-- Recover the time constant `C` (`≥ 1`) from stage index `e`. -/
def stageConst (e : Nat) : Nat := (Nat.unpair e).2 + 1

/-- Exact stage recovery for `stageCode`. -/
@[simp] theorem stageCode_pairStage (i C : Nat) :
    stageCode (pairStage i C) = i := by
  simp [stageCode, pairStage]

/-- Exact stage recovery for `stageConst`. -/
@[simp] theorem stageConst_pairStage (i C : Nat) :
    stageConst (pairStage i C) = C + 1 := by
  simp [stageConst, pairStage]

/-- Left endpoint of the `e`-th linear delayed-diagonalization interval for exponent `c`. -/
def linStart (c : Nat) : Nat → Nat
  | 0 => 2 ^ (c + 4) + 16
  | e + 1 => 2 ^ ((linStart c e) ^ c + linStart c e + stageConst e + e + 8) + 1

/-- Right endpoint of the `e`-th linear delayed-diagonalization interval for exponent `c`. -/
def linEnd (c e : Nat) : Nat :=
  2 ^ ((linStart c e) ^ c + linStart c e + stageConst e + e + 8)

/-- Every linear interval has left endpoint strictly smaller than right endpoint. -/
theorem linStart_lt_linEnd (c e : Nat) : linStart c e < linEnd c e := by
  unfold linEnd
  have hlt : linStart c e < 2 ^ (linStart c e) := Nat.lt_two_pow_self
  have hpow : 2 ^ (linStart c e) ≤ 2 ^ ((linStart c e) ^ c + linStart c e + stageConst e + e + 8) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  omega

/-- Consecutive linear intervals are strictly separated: `linEnd c e < linStart c (e + 1)`. -/
theorem linEnd_lt_linStart_succ (c e : Nat) : linEnd c e < linStart c (e + 1) := by
  simp [linStart, linEnd]

/-- `linStart c` is strictly monotone in the stage index `e`. -/
theorem linStart_strictMono (c : Nat) : StrictMono (linStart c) := by
  refine strictMono_nat_of_lt_succ fun e => ?_
  exact lt_trans (linStart_lt_linEnd c e) (linEnd_lt_linStart_succ c e)

/-- Disjointness of linear intervals `[linStart c e, linEnd c e]` for distinct stages `e₁ ≠ e₂`. -/
theorem linInterval_disjoint (c e₁ e₂ n : Nat)
    (h₁ : linStart c e₁ ≤ n ∧ n ≤ linEnd c e₁)
    (h₂ : linStart c e₂ ≤ n ∧ n ≤ linEnd c e₂) :
    e₁ = e₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hstep : linEnd c e₁ < linStart c e₂ := by
      have h1 : linEnd c e₁ < linStart c (e₁ + 1) := linEnd_lt_linStart_succ c e₁
      have h2 : linStart c (e₁ + 1) ≤ linStart c e₂ :=
        (linStart_strictMono c).monotone (Nat.succ_le_of_lt hlt)
      omega
    omega
  · have hstep : linEnd c e₂ < linStart c e₁ := by
      have h1 : linEnd c e₂ < linStart c (e₂ + 1) := linEnd_lt_linStart_succ c e₂
      have h2 : linStart c (e₂ + 1) ≤ linStart c e₁ :=
        (linStart_strictMono c).monotone (Nat.succ_le_of_lt hgt)
      omega
    omega

/-- Locate the unique stage `e ≤ n` whose linear interval contains `n`, if any. -/
def findLinStage (c n : Nat) : Option Nat :=
  (List.range (n + 1)).find? fun e => decide (linStart c e ≤ n ∧ n ≤ linEnd c e)

/-- Every stage `e` satisfies `e ≤ linStart c e`. -/
theorem stage_le_linStart (c e : Nat) : e ≤ linStart c e := by
  induction e with
  | zero => omega
  | succ e ih =>
      have hlt : linStart c e < linStart c (e + 1) := linStart_strictMono c (Nat.lt_succ_self e)
      omega

/-- `findLinStage c n = some e` whenever `n ∈ [linStart c e, linEnd c e]`. -/
theorem findLinStage_eq_some (c e n : Nat) (h : linStart c e ≤ n ∧ n ≤ linEnd c e) :
    findLinStage c n = some e := by
  have he_le : e ≤ n := le_trans (stage_le_linStart c e) h.1
  have hmem : e ∈ List.range (n + 1) := List.mem_range.mpr (Nat.lt_succ_of_le he_le)
  cases hfind : findLinStage c n with
  | none =>
      have hnone := List.find?_eq_none.mp hfind e hmem
      simp [h.1, h.2] at hnone
  | some e' =>
      have hsat := List.find?_some hfind
      simp only [decide_eq_true_eq] at hsat
      have heq := linInterval_disjoint c e' e n hsat h
      rw [heq]

/-- Unary test word `1^n` of length `n`. -/
def unaryWord (n : Nat) : BitWord := List.replicate n true

/-- Length of `unaryWord n` is `n`. -/
@[simp] theorem unaryWord_length (n : Nat) : (unaryWord n).length = n := by
  simp [unaryWord]

/-- Check whether `x` equals `unaryWord x.length`. -/
def isUnaryWord (x : BitWord) : Bool := decide (x = unaryWord x.length)

/-- Delayed-diagonalization semantic machine for `PromiseBPTIME(n^c)` on linear intervals.
On `1^n` with `n ∈ [linStart c e, linEnd c e)`, it simulates machine `stageCode e` at length
`n + 1` with time budget `stageConst e * ((n + 1)^c + (n + 1) + 1)`. At `n = linEnd c e`, it
deterministically flips the exact rounded acceptance probability of `stageCode e` on `1^{linStart c e}`. -/
def promiseDiagMachine (S : ClockedProbModel) (c : Nat) (T_hi : Nat → Nat) : ProbAdviceMachine where
  run := fun x _ r =>
    if isUnaryWord x then
      match findLinStage c x.length with
      | none => false
      | some e =>
          let i := stageCode e
          let C := stageConst e
          if x.length < linEnd c e then
            let tNext := C * ((x.length + 1) ^ c + (x.length + 1) + 1)
            S.univProbSim i (unaryWord (x.length + 1)) [] r tNext
          else
            let n₀ := linStart c e
            let t₀ := C * (n₀ ^ c + n₀ + 1)
            !(roundAccProb (S.toMachine (S.decode i) (fun _ => t₀)) (unaryWord n₀) [])
    else false
  timeBound := T_hi

/-- Promise problem induced by `promiseDiagMachine`: YES iff `accProb ≥ 2 / 3`,
NO iff `accProb ≤ 1 / 3`. -/
def promiseDiagProblem (S : ClockedProbModel) (c : Nat) (T_hi : Nat → Nat) : PromiseProblem where
  yes := fun x => accProb (promiseDiagMachine S c T_hi) x [] ≥ 2 / 3
  no := fun x => accProb (promiseDiagMachine S c T_hi) x [] ≤ 1 / 3
  disjoint := fun _ ⟨h1, h2⟩ => by linarith

/-- By construction, `promiseDiagMachine` solves `promiseDiagProblem` with `0` bits of advice. -/
theorem promiseDiagMachine_solves (S : ClockedProbModel) (c : Nat) (T_hi : Nat → Nat) :
    DecidesPromiseBPP (promiseDiagMachine S c T_hi) (promiseDiagProblem S c T_hi) (fun _ => []) :=
  fun _ => ⟨id, id⟩

/-- **Backwards-Induction Refutation for `PromiseBPTIME`:** whenever `T_hi n` dominates the
shifted step budget `C * ((n + 1)^c + (n + 1) + 1)` on every stage `e`, no machine in
`InPromiseBPTIME S (fun n => n ^ c)` solves `promiseDiagProblem S c T_hi`. -/
theorem promiseDiag_not_in_lower (S : ClockedProbModel) (c : Nat) (T_hi : Nat → Nat)
    (hdom : ∀ e n, linStart c e ≤ n → n < linEnd c e →
      stageConst e * ((n + 1) ^ c + (n + 1) + 1) ≤ T_hi n) :
    ¬ InPromiseBPTIME S (fun n => n ^ c) (promiseDiagProblem S c T_hi) := by
  rintro ⟨m, C, hC, hdec⟩
  let e := pairStage (S.encode m) (C - 1)
  have hcode : stageCode e = S.encode m := stageCode_pairStage _ _
  have hconst : stageConst e = C := by
    dsimp only [e]
    rw [stageConst_pairStage]
    omega
  let T_lo : Nat → Nat := fun n => C * (n ^ c + n + 1)
  let M_lo : ProbAdviceMachine := S.toMachine m T_lo
  let D : ProbAdviceMachine := promiseDiagMachine S c T_hi
  have hAtEnd :
      accProb D (unaryWord (linEnd c e)) [] =
      if !(roundAccProb M_lo (unaryWord (linStart c e)) []) then 1 else 0 := by
    apply accProb_of_deterministic D (unaryWord (linEnd c e)) []
      (!(roundAccProb M_lo (unaryWord (linStart c e)) []))
    intro r
    have hfind := findLinStage_eq_some c e (linEnd c e) ⟨le_of_lt (linStart_lt_linEnd c e), le_rfl⟩
    simp only [D, promiseDiagMachine, isUnaryWord, unaryWord_length, decide_true, ↓reduceIte,
      hfind, lt_irrefl, hcode, hconst, S.decode_encode]
    congr 1
    exact roundAccProb_congr (by simp [ClockedProbModel.toMachine, M_lo, T_lo])
      (fun _ _ => by simp [ClockedProbModel.toMachine, M_lo, T_lo])
  have hStep : ∀ n, linStart c e ≤ n → n < linEnd c e →
      accProb D (unaryWord n) [] = accProb M_lo (unaryWord (n + 1)) [] := by
    intro n hlo hlt
    have hfind := findLinStage_eq_some c e n ⟨hlo, le_of_lt hlt⟩
    have hTle : T_lo (n + 1) ≤ T_hi n := by
      have := hdom e n hlo hlt
      simpa [T_lo, hconst] using this
    have hrun :
        accProb D (unaryWord n) [] =
        accProb ⟨fun x α r => S.univProbSim (S.encode m) x α r (T_lo (n + 1)),
          fun _ => T_hi n⟩ (unaryWord (n + 1)) [] := by
      apply accProb_congr (by simp [D, promiseDiagMachine])
      intro r _
      simp only [D, promiseDiagMachine, isUnaryWord, unaryWord_length, decide_true, ↓reduceIte,
        hfind, hlt, hcode, hconst, T_lo]
    rw [hrun]
    have huniv := univProbSim_accProb S (S.encode m) (fun _ => T_lo (n + 1)) (fun _ => T_hi n)
      (fun _ => hTle) (unaryWord (n + 1)) []
    rw [huniv]
    exact accProb_congr (by simp [ClockedProbModel.toMachine, M_lo])
      (fun _ _ => by simp [ClockedProbModel.toMachine, M_lo, S.decode_encode])
  -- Backwards induction from `linEnd c e` down to `linStart c e`:
  -- `accProb D (unaryWord (linEnd c e - k)) []` stays in the promise and matches the endpoint bit.
  let bEnd : Bool := !(roundAccProb M_lo (unaryWord (linStart c e)) [])
  have hBack : ∀ k, k ≤ linEnd c e - linStart c e →
      (bEnd = true → accProb D (unaryWord (linEnd c e - k)) [] ≥ 2 / 3) ∧
      (bEnd = false → accProb D (unaryWord (linEnd c e - k)) [] ≤ 1 / 3) := by
    intro k
    induction k with
    | zero =>
        intro _
        simp only [Nat.sub_zero]
        rw [hAtEnd]
        constructor
        · intro hT; change (if bEnd then (1 : ℚ) else 0) ≥ 2 / 3; rw [hT]; norm_num
        · intro hF; change (if bEnd then (1 : ℚ) else 0) ≤ 1 / 3; rw [hF]; norm_num
    | succ k ih =>
        intro hk
        have hk_prev : k ≤ linEnd c e - linStart c e := by omega
        have hprev := ih hk_prev
        set n := linEnd c e - (k + 1)
        have hn_lo : linStart c e ≤ n := by omega
        have hn_lt : n < linEnd c e := by
          have := linStart_lt_linEnd c e
          omega
        have hn_succ : n + 1 = linEnd c e - k := by omega
        have heq : accProb D (unaryWord n) [] = accProb M_lo (unaryWord (linEnd c e - k)) [] := by
          rw [← hn_succ]
          exact hStep n hn_lo hn_lt
        rw [heq]
        constructor
        · intro hT
          have hY : (promiseDiagProblem S c T_hi).yes (unaryWord (linEnd c e - k)) := hprev.1 hT
          exact (hdec (unaryWord (linEnd c e - k))).1 hY
        · intro hF
          have hN : (promiseDiagProblem S c T_hi).no (unaryWord (linEnd c e - k)) := hprev.2 hF
          exact (hdec (unaryWord (linEnd c e - k))).2 hN
  have hStart := hBack (linEnd c e - linStart c e) le_rfl
  have hsub : linEnd c e - (linEnd c e - linStart c e) = linStart c e := by
    have := linStart_lt_linEnd c e
    omega
  rw [hsub] at hStart
  cases hb : bEnd
  · have hN : (promiseDiagProblem S c T_hi).no (unaryWord (linStart c e)) := hStart.2 hb
    have hMlo : accProb M_lo (unaryWord (linStart c e)) [] ≤ 1 / 3 :=
      (hdec (unaryWord (linStart c e))).2 hN
    have hroundF : roundAccProb M_lo (unaryWord (linStart c e)) [] = false :=
      (roundAccProb_eq_false_of_bpp M_lo (unaryWord (linStart c e)) [] (Or.inr hMlo)).mpr hMlo
    simp only [bEnd, hroundF] at hb
    cases hb
  · have hY : (promiseDiagProblem S c T_hi).yes (unaryWord (linStart c e)) := hStart.1 hb
    have hMhi : accProb M_lo (unaryWord (linStart c e)) [] ≥ 2 / 3 :=
      (hdec (unaryWord (linStart c e))).1 hY
    have hroundT : roundAccProb M_lo (unaryWord (linStart c e)) [] = true :=
      (roundAccProb_eq_true_of_bpp M_lo (unaryWord (linStart c e)) [] (Or.inl hMhi)).mpr hMhi
    simp only [bEnd, hroundT] at hb
    cases hb

/-! ### Backwards-Induction `(a → a + 1)`-Bit Advice-Step Delayed Diagonalization -/

/-- Tagged test word of length `n` (`n ≥ a`) carrying an `a`-bit prefix `s` followed by `1`s. -/
def taggedWord (a : Nat) (s : BitWord) (n : Nat) : BitWord :=
  s ++ List.replicate (n - a) true

/-- Length of `taggedWord a s n` equals `n` whenever `s.length = a` and `a ≤ n`. -/
theorem taggedWord_length {a n : Nat} {s : BitWord} (hs : s.length = a) (hn : a ≤ n) :
    (taggedWord a s n).length = n := by
  simp [taggedWord, hs]
  omega

/-- Check whether `x` is a well-formed `a`-tagged word (`a ≤ x.length` and tail all `true`). -/
def isTaggedWord (a : Nat) (x : BitWord) : Bool :=
  decide (a ≤ x.length ∧ x.drop a = List.replicate (x.length - a) true)

/-- `taggedWord a s n` is recognized by `isTaggedWord a` and recovers `s` via `List.take a`. -/
theorem isTaggedWord_taggedWord {a n : Nat} {s : BitWord} (hs : s.length = a) (hn : a ≤ n) :
    isTaggedWord a (taggedWord a s n) = true ∧ (taggedWord a s n).take a = s := by
  constructor
  · simp [isTaggedWord, taggedWord, hs, hn]
  · simp [taggedWord, hs]

/-- Advice-step `(a → a + 1)` semantic delayed-diagonalization machine: its `(a + 1)`-bit advice
`α = flag :: b` uses `flag = false` as a safe deterministic fallback and `flag = true` to
simulate `M_i` on `(taggedWord a s (n + 1), b)` for `n ∈ [linStart c e, linEnd c e)`. -/
def adviceStepDiagMachine (S : ClockedProbModel) (c a : Nat) (T_hi : Nat → Nat) :
    ProbAdviceMachine where
  run := fun x α r =>
    if isTaggedWord a x then
      match findLinStage c x.length with
      | none => false
      | some e =>
          let i := stageCode e
          let C := stageConst e
          let s := x.take a
          if x.length < linEnd c e then
            match α with
            | true :: b =>
                let tNext := C * ((x.length + 1) ^ c + (x.length + 1) + 1)
                S.univProbSim i (taggedWord a s (x.length + 1)) b r tNext
            | _ => false
          else
            let n₀ := linStart c e
            let t₀ := C * (n₀ ^ c + n₀ + 1)
            !(roundAccProb (S.toMachine (S.decode i) (fun _ => t₀)) (taggedWord a s n₀) s)
    else false
  timeBound := T_hi

/-- Choose the `(a + 1)`-bit advice `flag :: b` at length `n` on stage `e` by backwards
induction from `linEnd c e` down to `linStart c e`:
- at `n = linEnd c e`, returns `false :: replicate a false` (unused; endpoint is deterministic);
- at `n < linEnd c e`, if there exists `b` of length `a` such that `M_i(·, b)` satisfies
  `HasBPPPromiseAt` on every `taggedWord a s (n + 1)` AND agrees with the already-defined
  language at length `n + 1`, returns `true :: b`; otherwise returns `false :: replicate a false`. -/
noncomputable def adviceStepSlice (S : ClockedProbModel) (c a : Nat) (T_hi : Nat → Nat) (e : Nat) :
    Nat → (BitWord × (BitWord → Bool))
  | 0 =>
      let i := stageCode e
      let C := stageConst e
      let n₀ := linStart c e
      let t₀ := C * (n₀ ^ c + n₀ + 1)
      let adv := false :: List.replicate a false
      let L_end : BitWord → Bool := fun x =>
        if isTaggedWord a x then
          !(roundAccProb (S.toMachine (S.decode i) (fun _ => t₀))
            (taggedWord a (x.take a) n₀) (x.take a))
        else false
      (adv, L_end)
  | k + 1 =>
      let prev := adviceStepSlice S c a T_hi e k
      let nNext := linEnd c e - k
      let i := stageCode e
      let C := stageConst e
      let tNext := C * (nNext ^ c + nNext + 1)
      let M_next := S.toMachine (S.decode i) (fun _ => tNext)
      let good (b : BitWord) : Prop :=
        b.length = a ∧
        ∀ s : BitWord, s.length = a →
          HasBPPPromiseAt M_next (taggedWord a s nNext) b ∧
          roundAccProb M_next (taggedWord a s nNext) b = prev.2 (taggedWord a s nNext)
      open scoped Classical in
      if h : ∃ b, good b then
        let b := Classical.choose h
        (true :: b, fun x => if isTaggedWord a x then prev.2 (taggedWord a (x.take a) nNext) else false)
      else
        (false :: List.replicate a false, fun _ => false)

/-- Global `(a + 1)`-bit advice function assembled from `adviceStepSlice` across all stages `e`. -/
noncomputable def adviceStepAdvice (S : ClockedProbModel) (c a : Nat) (T_hi : Nat → Nat)
    (n : Nat) : BitWord :=
  match findLinStage c n with
  | none => false :: List.replicate a false
  | some e => (adviceStepSlice S c a T_hi e (linEnd c e - n)).1

/-- Target language decided by `adviceStepDiagMachine` with `adviceStepAdvice`. -/
noncomputable def adviceStepLang (S : ClockedProbModel) (c a : Nat) (T_hi : Nat → Nat)
    (x : BitWord) : Bool :=
  match findLinStage c x.length with
  | none => false
  | some e => (adviceStepSlice S c a T_hi e (linEnd c e - x.length)).2 x

/-- `adviceStepAdvice` has exact length `a + 1` at every input length `n`. -/
theorem adviceStepAdvice_length (S : ClockedProbModel) (c a : Nat) (T_hi : Nat → Nat) (n : Nat) :
    (adviceStepAdvice S c a T_hi n).length = a + 1 := by
  unfold adviceStepAdvice
  cases findLinStage c n with
  | none => simp
  | some e =>
      dsimp only
      cases h : linEnd c e - n with
      | zero => simp [adviceStepSlice]
      | succ k =>
          simp only [adviceStepSlice]
          split_ifs with hex
          · simp [(Classical.choose_spec hex).1]
          · simp

/-- `adviceStepDiagMachine` with `(a + 1)`-bit advice `adviceStepAdvice` decides `adviceStepLang`
with standard `2/3`-vs-`1/3` two-sided error on every input `x`. -/
theorem adviceStepDiag_decidesBPP (S : ClockedProbModel) (c a : Nat) (T_hi : Nat → Nat)
    (hdom : ∀ e n, linStart c e ≤ n → n < linEnd c e →
      stageConst e * ((n + 1) ^ c + (n + 1) + 1) ≤ T_hi n) :
    DecidesBPP (adviceStepDiagMachine S c a T_hi) (adviceStepLang S c a T_hi)
      (adviceStepAdvice S c a T_hi) := by
  intro x
  unfold adviceStepLang adviceStepAdvice
  cases hfind : findLinStage c x.length with
  | none =>
      dsimp only
      have hdet : accProb (adviceStepDiagMachine S c a T_hi) x (false :: List.replicate a false) = 0 := by
        simpa using accProb_of_deterministic (adviceStepDiagMachine S c a T_hi) x
          (false :: List.replicate a false) false (fun r => by
            simp [adviceStepDiagMachine, hfind])
      simp [hdet]
  | some e =>
      dsimp only
      have hbounds : linStart c e ≤ x.length ∧ x.length ≤ linEnd c e := by
        have := List.find?_some hfind
        simpa [findLinStage, decide_eq_true_eq] using this
      by_cases htag : isTaggedWord a x = true
      · by_cases hlt : x.length < linEnd c e
        · set k := linEnd c e - x.length - 1
          have hsub_eq : linEnd c e - x.length = k + 1 := by omega
          have hnext_eq : linEnd c e - k = x.length + 1 := by omega
          rw [hsub_eq]
          simp only [adviceStepSlice]
          split_ifs with hex
          · set b := Classical.choose hex
            have hspec := Classical.choose_spec hex
            have hs_len : (x.take a).length = a := by
              have hle : a ≤ x.length := by
                simp only [isTaggedWord, decide_eq_true_eq] at htag
                exact htag.1
              simp [List.length_take, Nat.min_eq_left hle]
            have hgood := hspec.2 (x.take a) hs_len
            have hTle : stageConst e * ((x.length + 1) ^ c + (x.length + 1) + 1) ≤ T_hi x.length :=
              hdom e x.length hbounds.1 hlt
            have hprob_eq :
                accProb (adviceStepDiagMachine S c a T_hi) x (true :: b) =
                accProb (S.toMachine (S.decode (stageCode e))
                  (fun _ => stageConst e * ((linEnd c e - k) ^ c + (linEnd c e - k) + 1)))
                  (taggedWord a (x.take a) (linEnd c e - k)) b := by
              have h1 :
                  accProb (adviceStepDiagMachine S c a T_hi) x (true :: b) =
                  accProb ⟨fun y β r =>
                    S.univProbSim (stageCode e) y β r
                      (stageConst e * ((x.length + 1) ^ c + (x.length + 1) + 1)),
                    fun _ => T_hi x.length⟩ (taggedWord a (x.take a) (x.length + 1)) b := by
                apply accProb_congr (by simp [adviceStepDiagMachine])
                intro r _
                simp [adviceStepDiagMachine, htag, hfind, hlt]
              rw [h1]
              have huniv := univProbSim_accProb S (stageCode e)
                (fun _ => stageConst e * ((x.length + 1) ^ c + (x.length + 1) + 1))
                (fun _ => T_hi x.length) (fun _ => hTle) (taggedWord a (x.take a) (x.length + 1)) b
              rw [huniv, hnext_eq]
            rw [hprob_eq]
            simp only [htag, ↓reduceIte]
            constructor
            · intro hT
              have hrt : roundAccProb (S.toMachine (S.decode (stageCode e))
                  (fun _ => stageConst e * ((linEnd c e - k) ^ c + (linEnd c e - k) + 1)))
                  (taggedWord a (x.take a) (linEnd c e - k)) b = true := by
                rw [hgood.2, hT]
              have hhi := (roundAccProb_eq_true_of_bpp _ _ _ hgood.1).mp hrt
              linarith
            · intro hF
              have hrf : roundAccProb (S.toMachine (S.decode (stageCode e))
                  (fun _ => stageConst e * ((linEnd c e - k) ^ c + (linEnd c e - k) + 1)))
                  (taggedWord a (x.take a) (linEnd c e - k)) b = false := by
                rw [hgood.2, hF]
              exact (roundAccProb_eq_false_of_bpp _ _ _ hgood.1).mp hrf
          · have hdet :
                accProb (adviceStepDiagMachine S c a T_hi) x (false :: List.replicate a false) = 0 := by
              simpa using accProb_of_deterministic (adviceStepDiagMachine S c a T_hi) x
                (false :: List.replicate a false) false (fun r => by
                  simp [adviceStepDiagMachine, htag, hfind, hlt])
            simp [hdet]
        · have heq : linEnd c e - x.length = 0 := by omega
          rw [heq]
          simp only [adviceStepSlice, htag, ↓reduceIte]
          set bOut := !(roundAccProb (S.toMachine (S.decode (stageCode e))
            (fun _ => stageConst e * ((linStart c e) ^ c + linStart c e + 1)))
            (taggedWord a (x.take a) (linStart c e)) (x.take a))
          have hdet :
              accProb (adviceStepDiagMachine S c a T_hi) x (false :: List.replicate a false) =
              if bOut then 1 else 0 := by
            apply accProb_of_deterministic
            intro r
            simp [adviceStepDiagMachine, htag, hfind, hlt, bOut]
          rw [hdet]
          cases bOut
          · constructor
            · intro h; cases h
            · intro _; norm_num
          · constructor
            · intro _; norm_num
            · intro h; cases h
      · have htagF : isTaggedWord a x = false := by
          cases h : isTaggedWord a x
          · rfl
          · exact False.elim (htag h)
        have hdet :
            accProb (adviceStepDiagMachine S c a T_hi) x
              (adviceStepSlice S c a T_hi e (linEnd c e - x.length)).1 = 0 := by
          simpa using accProb_of_deterministic (adviceStepDiagMachine S c a T_hi) x
            (adviceStepSlice S c a T_hi e (linEnd c e - x.length)).1 false (fun r => by
              simp [adviceStepDiagMachine, htagF])
        have hlangF : (adviceStepSlice S c a T_hi e (linEnd c e - x.length)).2 x = false := by
          cases h : linEnd c e - x.length with
          | zero => simp [adviceStepSlice, htagF]
          | succ k =>
              simp only [adviceStepSlice]
              split_ifs <;> simp [htagF]
        rw [hdet, hlangF]
        constructor
        · intro h; cases h
        · intro _; norm_num

/-- **Backwards-Induction `(a → a + 1)` Separation:** no machine in
`InBPTIMEAdvice S (fun n => n ^ c) (fun _ => a)` decides `adviceStepLang S c a T_hi`. -/
theorem adviceStepDiag_not_in_lower (S : ClockedProbModel) (c a : Nat) (T_hi : Nat → Nat)
    (ha : ∀ e, a ≤ linStart c e) :
    ¬ InBPTIMEAdvice S (fun n => n ^ c) (fun _ => a) (adviceStepLang S c a T_hi) := by
  rintro ⟨m, C, β, hC, hβlen, hdec⟩
  let e := pairStage (S.encode m) (C - 1)
  have hcode : stageCode e = S.encode m := stageCode_pairStage _ _
  have hconst : stageConst e = C := by
    dsimp only [e]
    rw [stageConst_pairStage]
    omega
  have ha_le : a ≤ linStart c e := ha e
  have hslice_eq : ∀ k, k ≤ linEnd c e - linStart c e →
      ∀ s : BitWord, s.length = a →
        (adviceStepSlice S c a T_hi e k).2 (taggedWord a s (linEnd c e - k)) =
        (adviceStepSlice S c a T_hi e 0).2 (taggedWord a s (linEnd c e)) := by
    intro k
    induction k with
    | zero =>
        intro _ s _
        simp
    | succ k ih =>
        intro hk s hs
        set nNext := linEnd c e - k
        have hnNext_bounds : linStart c e ≤ nNext ∧ nNext ≤ linEnd c e := by omega
        have hnNext_a : a ≤ nNext := le_trans ha_le hnNext_bounds.1
        have hfind_next := findLinStage_eq_some c e nNext hnNext_bounds
        have hβ_witness :
            (β nNext).length = a ∧
            ∀ s' : BitWord, s'.length = a →
              HasBPPPromiseAt (S.toMachine (S.decode (stageCode e))
                (fun _ => stageConst e * (nNext ^ c + nNext + 1)))
                (taggedWord a s' nNext) (β nNext) ∧
              roundAccProb (S.toMachine (S.decode (stageCode e))
                (fun _ => stageConst e * (nNext ^ c + nNext + 1)))
                (taggedWord a s' nNext) (β nNext) =
              (adviceStepSlice S c a T_hi e k).2 (taggedWord a s' nNext) := by
          refine ⟨hβlen nNext, fun s' hs' => ?_⟩
          have hlen_w : (taggedWord a s' nNext).length = nNext := taggedWord_length hs' hnNext_a
          have hprob_same :
              accProb (S.toMachine (S.decode (stageCode e))
                (fun _ => stageConst e * (nNext ^ c + nNext + 1)))
                (taggedWord a s' nNext) (β nNext) =
              accProb (S.toMachine m (fun n => C * (n ^ c + n + 1)))
                (taggedWord a s' nNext) (β (taggedWord a s' nNext).length) := by
            rw [hlen_w]
            exact accProb_congr (by simp [ClockedProbModel.toMachine, hconst, hlen_w])
              (fun _ _ => by simp [ClockedProbModel.toMachine, hcode, hconst, S.decode_encode, hlen_w])
          have hprom := decidesBPP_hasBPPPromiseAt hdec (taggedWord a s' nNext)
          have hround := decidesBPP_roundAccProb hdec (taggedWord a s' nNext)
          have hlang_at :
              adviceStepLang S c a T_hi (taggedWord a s' nNext) =
              (adviceStepSlice S c a T_hi e k).2 (taggedWord a s' nNext) := by
            unfold adviceStepLang
            rw [hlen_w, hfind_next]
            dsimp only
            have hsub_k : linEnd c e - nNext = k := by omega
            rw [hsub_k]
          constructor
          · unfold HasBPPPromiseAt at hprom ⊢
            rwa [hprob_same]
          · rw [← hlang_at, ← hround]
            rw [Bool.eq_iff_iff, roundAccProb_eq_true_iff, roundAccProb_eq_true_iff, hprob_same]
        have hex : ∃ b, b.length = a ∧
            ∀ s' : BitWord, s'.length = a →
              HasBPPPromiseAt (S.toMachine (S.decode (stageCode e))
                (fun _ => stageConst e * (nNext ^ c + nNext + 1)))
                (taggedWord a s' nNext) b ∧
              roundAccProb (S.toMachine (S.decode (stageCode e))
                (fun _ => stageConst e * (nNext ^ c + nNext + 1)))
                (taggedWord a s' nNext) b =
              (adviceStepSlice S c a T_hi e k).2 (taggedWord a s' nNext) :=
          ⟨β nNext, hβ_witness⟩
        have htag_cur := isTaggedWord_taggedWord hs (by omega : a ≤ linEnd c e - (k + 1))
        dsimp only [adviceStepSlice]
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        dsimp only
        rw [htag_cur.1, htag_cur.2]
        simp only [↓reduceIte]
        exact ih (by omega) s hs
  -- Instantiate at `k = linEnd c e - linStart c e` and `s = β (linStart c e)`:
  set n₀ := linStart c e
  set s₀ := β n₀
  have hs₀ : s₀.length = a := hβlen n₀
  have hEq0 := hslice_eq (linEnd c e - n₀) le_rfl s₀ hs₀
  have hsub : linEnd c e - (linEnd c e - n₀) = n₀ := by
    have := linStart_lt_linEnd c e
    omega
  rw [hsub] at hEq0
  have hfind₀ := findLinStage_eq_some c e n₀ ⟨le_rfl, le_of_lt (linStart_lt_linEnd c e)⟩
  have hlen₀ : (taggedWord a s₀ n₀).length = n₀ := taggedWord_length hs₀ ha_le
  have hLHS : adviceStepLang S c a T_hi (taggedWord a s₀ n₀) =
      (adviceStepSlice S c a T_hi e (linEnd c e - n₀)).2 (taggedWord a s₀ n₀) := by
    unfold adviceStepLang
    rw [hlen₀, hfind₀]
  have htagEnd := isTaggedWord_taggedWord hs₀ (le_trans ha_le (le_of_lt (linStart_lt_linEnd c e)))
  have hRHS :
      (adviceStepSlice S c a T_hi e 0).2 (taggedWord a s₀ (linEnd c e)) =
      !(roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1))) (taggedWord a s₀ n₀) s₀) := by
    simp only [adviceStepSlice, htagEnd.1, htagEnd.2, ↓reduceIte]
    congr 1
    exact roundAccProb_congr (by simp [ClockedProbModel.toMachine, hconst, hlen₀, n₀])
      (fun _ _ => by simp [ClockedProbModel.toMachine, hcode, hconst, S.decode_encode, hlen₀, n₀])
  have hMdec :
      roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1))) (taggedWord a s₀ n₀) s₀ =
      adviceStepLang S c a T_hi (taggedWord a s₀ n₀) := by
    have := decidesBPP_roundAccProb hdec (taggedWord a s₀ n₀)
    rwa [hlen₀] at this
  rw [hLHS, hEq0, hRHS] at hMdec
  cases h : roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1))) (taggedWord a s₀ n₀) s₀ <;>
    simp [h] at hMdec

/-! ## Section 2: One-Bit Advice Binary-Tree Delayed Diagonalization (`BPTIME/1`, `RTIME/1`, `ZPTIME/1`) -/

/-- Exponent jump factor `α(c) = 2 ^ (c + 1)` between adjacent tree levels. -/
def treeAlpha (c : Nat) : Nat := 2 ^ (c + 1)

/-- Polynomial exponent `d(c) = c * treeAlpha c + 2` achieved by the `1`-bit binary-tree machine. -/
def treeExp (c : Nat) : Nat := c * treeAlpha c + 2

/-- Base input length `B_j` at level `j` of a depth-`K` binary tree:
`B_0 = 2 ^ K` and `B_{j+1} = (2 * B_j) ^ treeAlpha c`. -/
def treeLevelBase (c K : Nat) : Nat → Nat
  | 0 => 2 ^ K
  | j + 1 => (2 * treeLevelBase c K j) ^ treeAlpha c

/-- Top (root) length of a depth-`K` binary tree. -/
def treeTopLen (c K : Nat) : Nat := treeLevelBase c K K

/-- Stage depth `K_e` growing so each stage's entire binary tree `[2^{K_e}, treeTopLen c K_e]`
lies strictly above all previous stages and satisfies `K_e ≥ c * (treeAlpha c + 1) + stageConst e + 12`. -/
def treeDepth (c : Nat) : Nat → Nat
  | 0 => c * (treeAlpha c + 1) + stageConst 0 + 12
  | e + 1 =>
      max (treeDepth c e + 1)
        (Nat.log2 (treeTopLen c (treeDepth c e) + 1) + c * (treeAlpha c + 1) + stageConst (e + 1) + 12)

/-- `treeAlpha c ≥ 4` for every `c ≥ 1`. -/
theorem four_le_treeAlpha {c : Nat} (hc : 1 ≤ c) : 4 ≤ treeAlpha c := by
  unfold treeAlpha
  have : 2 ^ 2 ≤ 2 ^ (c + 1) := Nat.pow_le_pow_right (by decide) (by omega)
  simpa using this

/-- Every `treeLevelBase c K j` is at least `2 ^ K`. -/
theorem two_pow_le_treeLevelBase {c : Nat} (hc : 1 ≤ c) (K j : Nat) :
    2 ^ K ≤ treeLevelBase c K j := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
      unfold treeLevelBase
      have hα := four_le_treeAlpha hc
      have h1 : 2 ^ K ≤ 2 * treeLevelBase c K j := by omega
      have h2 : (2 * treeLevelBase c K j) ^ 1 ≤ (2 * treeLevelBase c K j) ^ treeAlpha c :=
        Nat.pow_le_pow_right (by have := Nat.two_pow_pos K; omega) (by omega)
      simp only [Nat.pow_one] at h2
      exact le_trans h1 h2

/-- Strict geometric separation between consecutive tree levels: `2 * B_j < B_{j+1}`. -/
theorem two_mul_treeLevelBase_lt_succ {c : Nat} (hc : 1 ≤ c) (K j : Nat) :
    2 * treeLevelBase c K j < treeLevelBase c K (j + 1) := by
  change 2 * treeLevelBase c K j < (2 * treeLevelBase c K j) ^ treeAlpha c
  have hα := four_le_treeAlpha hc
  have hpos : 2 ≤ 2 * treeLevelBase c K j := by
    have h1 := two_pow_le_treeLevelBase hc K j
    have h2 := Nat.two_pow_pos K
    omega
  have hlt : 2 * treeLevelBase c K j < (2 * treeLevelBase c K j) ^ 2 := by
    rw [Nat.pow_two]
    nlinarith
  have hle : (2 * treeLevelBase c K j) ^ 2 ≤ (2 * treeLevelBase c K j) ^ treeAlpha c :=
    Nat.pow_le_pow_right (by omega) (by omega)
  exact lt_of_lt_of_le hlt hle

/-- Strict monotonicity of `treeLevelBase c K` in level `j`. -/
theorem treeLevelBase_strictMono {c : Nat} (hc : 1 ≤ c) (K : Nat) :
    StrictMono (treeLevelBase c K) := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have := two_mul_treeLevelBase_lt_succ hc K j
  omega

/-- Lower bound `2 ^ (K * (treeAlpha c) ^ j) ≤ treeLevelBase c K j`. -/
theorem two_pow_mul_alpha_pow_le_treeLevelBase (c K j : Nat) :
    2 ^ (K * (treeAlpha c) ^ j) ≤ treeLevelBase c K j := by
  induction j with
  | zero => simp [treeLevelBase]
  | succ j ih =>
      unfold treeLevelBase
      have h1 : 2 ^ (K * (treeAlpha c) ^ j) ≤ 2 * treeLevelBase c K j := by omega
      calc
        2 ^ (K * (treeAlpha c) ^ (j + 1))
            = (2 ^ (K * (treeAlpha c) ^ j)) ^ treeAlpha c := by
              rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.pow_mul]
        _ ≤ (2 * treeLevelBase c K j) ^ treeAlpha c :=
              Nat.pow_le_pow_left h1 (treeAlpha c)

/-- Every stage `e` satisfies `c * (treeAlpha c + 1) + stageConst e + 12 ≤ treeDepth c e`. -/
theorem treeDepth_ge_params (c e : Nat) :
    c * (treeAlpha c + 1) + stageConst e + 12 ≤ treeDepth c e := by
  cases e with
  | zero => simp [treeDepth]
  | succ e =>
      simp only [treeDepth]
      exact le_trans (by omega) (Nat.le_max_right _ _)

/-- `treeDepth c` is strictly increasing in `e`, so `e ≤ treeDepth c e`. -/
theorem treeDepth_strictMono (c : Nat) : StrictMono (treeDepth c) := by
  refine strictMono_nat_of_lt_succ fun e => ?_
  simp only [treeDepth]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)

/-- Stage separation: the top length of stage `e` is strictly smaller than the bottom length
`2 ^ treeDepth c (e + 1)` of stage `e + 1`. -/
theorem treeTopLen_lt_next_base (c e : Nat) :
    treeTopLen c (treeDepth c e) < 2 ^ treeDepth c (e + 1) := by
  have hlog : treeTopLen c (treeDepth c e) + 1 < 2 ^ (Nat.log2 (treeTopLen c (treeDepth c e) + 1) + 1) :=
    Nat.lt_log2_self
  have hle : Nat.log2 (treeTopLen c (treeDepth c e) + 1) + 1 ≤ treeDepth c (e + 1) := by
    simp only [treeDepth]
    exact le_trans (by omega) (Nat.le_max_right _ _)
  have hpow := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle
  omega

/-- Input length assigned to binary-tree node `(e, j, s)` where `j ≤ treeDepth c e` and
`s.length = treeDepth c e - j`. -/
def treeNodeLen (c e j : Nat) (s : BitWord) : Nat :=
  treeLevelBase c (treeDepth c e) j + natOfBits s

/-- Every valid tree node length lies strictly inside `[B_j, 2 * B_j)`. -/
theorem treeNodeLen_in_band {c : Nat} (hc : 1 ≤ c) {e j : Nat} {s : BitWord}
    (_hj : j ≤ treeDepth c e) (hs : s.length = treeDepth c e - j) :
    treeLevelBase c (treeDepth c e) j ≤ treeNodeLen c e j s ∧
    treeNodeLen c e j s < 2 * treeLevelBase c (treeDepth c e) j := by
  unfold treeNodeLen
  have hnat : natOfBits s < 2 ^ (treeDepth c e - j) := by
    simpa [hs] using natOfBits_lt_two_pow s
  have hpow : 2 ^ (treeDepth c e - j) ≤ 2 ^ treeDepth c e :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
  have hbase := two_pow_le_treeLevelBase hc (treeDepth c e) j
  omega

/-- Every valid tree node length at stage `e` lies in `[2 ^ K_e, treeTopLen c K_e]`. -/
theorem treeNodeLen_in_stage_range {c : Nat} (hc : 1 ≤ c) {e j : Nat} {s : BitWord}
    (hj : j ≤ treeDepth c e) (hs : s.length = treeDepth c e - j) :
    2 ^ treeDepth c e ≤ treeNodeLen c e j s ∧
    treeNodeLen c e j s ≤ treeTopLen c (treeDepth c e) := by
  have hband := treeNodeLen_in_band hc hj hs
  constructor
  · exact le_trans (two_pow_le_treeLevelBase hc (treeDepth c e) j) hband.1
  · by_cases htop : j = treeDepth c e
    · subst htop
      have hnil : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      simp [treeNodeLen, treeTopLen, natOfBits]
    · have hlt : j + 1 ≤ treeDepth c e := by omega
      have h1 : treeNodeLen c e j s < treeLevelBase c (treeDepth c e) (j + 1) :=
        lt_trans hband.2 (two_mul_treeLevelBase_lt_succ hc (treeDepth c e) j)
      have h2 : treeLevelBase c (treeDepth c e) (j + 1) ≤ treeTopLen c (treeDepth c e) :=
        (treeLevelBase_strictMono hc (treeDepth c e)).monotone hlt
      omega

/-- **Complete Disjointness & Injectivity of Tree Node Lengths:**
distinct valid triples `(e₁, j₁, s₁)` and `(e₂, j₂, s₂)` map to distinct input lengths. -/
theorem treeNodeLen_injective {c : Nat} (hc : 1 ≤ c)
    {e₁ j₁ e₂ j₂ : Nat} {s₁ s₂ : BitWord}
    (hj₁ : j₁ ≤ treeDepth c e₁) (hs₁ : s₁.length = treeDepth c e₁ - j₁)
    (hj₂ : j₂ ≤ treeDepth c e₂) (hs₂ : s₂.length = treeDepth c e₂ - j₂)
    (heq : treeNodeLen c e₁ j₁ s₁ = treeNodeLen c e₂ j₂ s₂) :
    e₁ = e₂ ∧ j₁ = j₂ ∧ s₁ = s₂ := by
  have he : e₁ = e₂ := by
    by_contra hne
    have hr₁ := treeNodeLen_in_stage_range hc hj₁ hs₁
    have hr₂ := treeNodeLen_in_stage_range hc hj₂ hs₂
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := treeTopLen_lt_next_base c e₁
      have h2 : 2 ^ treeDepth c (e₁ + 1) ≤ 2 ^ treeDepth c e₂ :=
        Nat.pow_le_pow_right (by decide) ((treeDepth_strictMono c).monotone (Nat.succ_le_of_lt hlt))
      omega
    · have h1 := treeTopLen_lt_next_base c e₂
      have h2 : 2 ^ treeDepth c (e₂ + 1) ≤ 2 ^ treeDepth c e₁ :=
        Nat.pow_le_pow_right (by decide) ((treeDepth_strictMono c).monotone (Nat.succ_le_of_lt hgt))
      omega
  subst he
  have hj : j₁ = j₂ := by
    by_contra hne
    have hb₁ := treeNodeLen_in_band hc hj₁ hs₁
    have hb₂ := treeNodeLen_in_band hc hj₂ hs₂
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : treeNodeLen c e₁ j₁ s₁ < treeLevelBase c (treeDepth c e₁) (j₁ + 1) :=
        lt_trans hb₁.2 (two_mul_treeLevelBase_lt_succ hc (treeDepth c e₁) j₁)
      have h2 : treeLevelBase c (treeDepth c e₁) (j₁ + 1) ≤ treeLevelBase c (treeDepth c e₁) j₂ :=
        (treeLevelBase_strictMono hc (treeDepth c e₁)).monotone (Nat.succ_le_of_lt hlt)
      omega
    · have h1 : treeNodeLen c e₁ j₂ s₂ < treeLevelBase c (treeDepth c e₁) (j₂ + 1) :=
        lt_trans hb₂.2 (two_mul_treeLevelBase_lt_succ hc (treeDepth c e₁) j₂)
      have h2 : treeLevelBase c (treeDepth c e₁) (j₂ + 1) ≤ treeLevelBase c (treeDepth c e₁) j₁ :=
        (treeLevelBase_strictMono hc (treeDepth c e₁)).monotone (Nat.succ_le_of_lt hgt)
      omega
  subst hj
  have hnat : natOfBits s₁ = natOfBits s₂ := by
    unfold treeNodeLen at heq
    omega
  have hs_eq : s₁ = s₂ := by
    have hlen : s₁.length = s₂.length := by omega
    have hbits : ∀ (k : Nat) (u v : BitWord), u.length = k → v.length = k →
        natOfBits u = natOfBits v → u = v := by
      intro k
      induction k with
      | zero =>
          intro u v hu hv _
          rw [List.eq_nil_of_length_eq_zero hu, List.eq_nil_of_length_eq_zero hv]
      | succ k ih =>
          intro u v hu hv hnv
          cases u with
          | nil => simp at hu
          | cons b₁ u' =>
              cases v with
              | nil => simp at hv
              | cons b₂ v' =>
                  simp only [natOfBits] at hnv
                  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all <;> omega
                  subst hb
                  have htail : natOfBits u' = natOfBits v' := by cases b₁ <;> simp_all
                  congr 1
                  exact ih u' v' (by simpa using hu) (by simpa using hv) htail
    exact hbits s₁.length s₁ s₂ rfl hlen.symm hnat
  exact ⟨rfl, rfl, hs_eq⟩

/-- Decoded tree coordinates for an arbitrary input length `n`. -/
structure TreeCoord where
  -- Stage index `e`.
  stage : Nat
  -- Tree level `j ≤ treeDepth c e`.
  level : Nat
  -- Suffix path `s` of length `treeDepth c e - j`.
  suffix : BitWord

/-- Computable decoder locating `(e, j, s)` when `n = treeNodeLen c e j s`. -/
def decodeTreeCoord (c n : Nat) : Option TreeCoord :=
  match (List.range (n + 1)).find? fun e =>
      decide (2 ^ treeDepth c e ≤ n ∧ n ≤ treeTopLen c (treeDepth c e)) with
  | none => none
  | some e =>
      let K := treeDepth c e
      match (List.range (K + 1)).find? fun j =>
          decide (treeLevelBase c K j ≤ n ∧ n < treeLevelBase c K j + 2 ^ (K - j)) with
      | none => none
      | some j =>
          let offset := n - treeLevelBase c K j
          if hlt : offset < 2 ^ (K - j) then
            some ⟨e, j, bitsOfFin (K - j) ⟨offset, hlt⟩⟩
          else none

/-- Exact round-trip decoding of every valid tree node `(e, j, s)`. -/
theorem decodeTreeCoord_treeNodeLen {c : Nat} (hc : 1 ≤ c) {e j : Nat} {s : BitWord}
    (hj : j ≤ treeDepth c e) (hs : s.length = treeDepth c e - j) :
    decodeTreeCoord c (treeNodeLen c e j s) = some ⟨e, j, s⟩ := by
  set n := treeNodeLen c e j s
  have hrange := treeNodeLen_in_stage_range hc hj hs
  have he_le : e ≤ n := by
    have h1 : ∀ k, k ≤ treeDepth c k := fun k => by
      induction k with
      | zero => omega
      | succ k ih =>
          have hlt : treeDepth c k < treeDepth c (k + 1) := treeDepth_strictMono c (Nat.lt_succ_self k)
          omega
    have h1e := h1 e
    have h2 : treeDepth c e < 2 ^ treeDepth c e := Nat.lt_two_pow_self
    omega
  have hfind_e :
      (List.range (n + 1)).find? (fun e' =>
        decide (2 ^ treeDepth c e' ≤ n ∧ n ≤ treeTopLen c (treeDepth c e'))) = some e := by
    cases hf : (List.range (n + 1)).find? fun e' =>
        decide (2 ^ treeDepth c e' ≤ n ∧ n ≤ treeTopLen c (treeDepth c e')) with
    | none =>
        have hnone := List.find?_eq_none.mp hf e (List.mem_range.mpr (Nat.lt_succ_of_le he_le))
        simp [n, hrange.1, hrange.2] at hnone
    | some e' =>
        have hsat := List.find?_some hf
        simp only [decide_eq_true_eq] at hsat
        have he_eq : e' = e := by
          by_contra hne
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have h1 := treeTopLen_lt_next_base c e'
            have h2 : 2 ^ treeDepth c (e' + 1) ≤ 2 ^ treeDepth c e :=
              Nat.pow_le_pow_right (by decide)
                ((treeDepth_strictMono c).monotone (Nat.succ_le_of_lt hlt))
            omega
          · have h1 := treeTopLen_lt_next_base c e
            have h2 : 2 ^ treeDepth c (e + 1) ≤ 2 ^ treeDepth c e' :=
              Nat.pow_le_pow_right (by decide)
                ((treeDepth_strictMono c).monotone (Nat.succ_le_of_lt hgt))
            omega
        rw [he_eq]
  have hnat_lt : natOfBits s < 2 ^ (treeDepth c e - j) := by
    simpa [hs] using natOfBits_lt_two_pow s
  have hfind_j :
      (List.range (treeDepth c e + 1)).find? (fun j' =>
        decide (treeLevelBase c (treeDepth c e) j' ≤ n ∧
          n < treeLevelBase c (treeDepth c e) j' + 2 ^ (treeDepth c e - j'))) = some j := by
    cases hf : (List.range (treeDepth c e + 1)).find? fun j' =>
        decide (treeLevelBase c (treeDepth c e) j' ≤ n ∧
          n < treeLevelBase c (treeDepth c e) j' + 2 ^ (treeDepth c e - j')) with
    | none =>
        have := List.find?_eq_none.mp hf j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
        simp [n, treeNodeLen, hnat_lt] at this
    | some j' =>
        have hsat := List.find?_some hf
        simp only [decide_eq_true_eq] at hsat
        have hj'_mem : j' ≤ treeDepth c e :=
          Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hf))
        have hj'_band : n < 2 * treeLevelBase c (treeDepth c e) j' := by
          have hpow : 2 ^ (treeDepth c e - j') ≤ 2 ^ treeDepth c e :=
            Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
          have hbase := two_pow_le_treeLevelBase hc (treeDepth c e) j'
          omega
        have hj_eq : j' = j := by
          by_contra hne
          have hband_j := treeNodeLen_in_band hc hj hs
          rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : n < treeLevelBase c (treeDepth c e) (j' + 1) :=
              lt_trans hj'_band (two_mul_treeLevelBase_lt_succ hc (treeDepth c e) j')
            have h2 : treeLevelBase c (treeDepth c e) (j' + 1) ≤ treeLevelBase c (treeDepth c e) j :=
              (treeLevelBase_strictMono hc (treeDepth c e)).monotone (Nat.succ_le_of_lt hlt)
            omega
          · have h1 : n < treeLevelBase c (treeDepth c e) (j + 1) :=
              lt_trans hband_j.2 (two_mul_treeLevelBase_lt_succ hc (treeDepth c e) j)
            have h2 : treeLevelBase c (treeDepth c e) (j + 1) ≤ treeLevelBase c (treeDepth c e) j' :=
              (treeLevelBase_strictMono hc (treeDepth c e)).monotone (Nat.succ_le_of_lt hgt)
            omega
        rw [hj_eq]
  unfold decodeTreeCoord
  rw [hfind_e]
  dsimp only
  rw [hfind_j]
  dsimp only
  have hoff : n - treeLevelBase c (treeDepth c e) j = natOfBits s := by
    simp [n, treeNodeLen]
  have hlt_off : n - treeLevelBase c (treeDepth c e) j < 2 ^ (treeDepth c e - j) := by
    rw [hoff]; exact hnat_lt
  rw [dite_eq_left_of_eq_true (eq_true hlt_off)]
  congr 2
  have hbits_eq :
      bitsOfFin (treeDepth c e - j) ⟨n - treeLevelBase c (treeDepth c e) j, hlt_off⟩ = s := by
    have hnat_eq :
        natOfBits (bitsOfFin (treeDepth c e - j) ⟨n - treeLevelBase c (treeDepth c e) j, hlt_off⟩) =
        natOfBits s := by
      rw [natOfBits_bitsOfFin]
      exact hoff
    have hlen_eq :
        (bitsOfFin (treeDepth c e - j) ⟨n - treeLevelBase c (treeDepth c e) j, hlt_off⟩).length =
        s.length := by
      rw [bitsOfFin_length, hs]
    have huniq : ∀ (k : Nat) (u v : BitWord), u.length = k → v.length = k →
        natOfBits u = natOfBits v → u = v := by
      intro k
      induction k with
      | zero =>
          intro u v hu hv _
          rw [List.eq_nil_of_length_eq_zero hu, List.eq_nil_of_length_eq_zero hv]
      | succ k ih =>
          intro u v hu hv hnv
          cases u with
          | nil => simp at hu
          | cons b₁ u' =>
              cases v with
              | nil => simp at hv
              | cons b₂ v' =>
                  simp only [natOfBits] at hnv
                  have hb : b₁ = b₂ := by cases b₁ <;> cases b₂ <;> simp_all <;> omega
                  subst hb
                  have htail : natOfBits u' = natOfBits v' := by cases b₁ <;> simp_all
                  congr 1
                  exact ih u' v' (by simpa using hu) (by simpa using hv) htail
    exact huniq s.length _ s hlen_eq rfl hnat_eq
  exact hbits_eq

/-- Every decoded `TreeCoord` satisfies `level ≤ treeDepth c stage`,
`suffix.length = treeDepth c stage - level`, and `treeNodeLen c stage level suffix = n`. -/
theorem decodeTreeCoord_sound {c n : Nat} {coord : TreeCoord}
    (h : decodeTreeCoord c n = some coord) :
    coord.level ≤ treeDepth c coord.stage ∧
    coord.suffix.length = treeDepth c coord.stage - coord.level ∧
    treeNodeLen c coord.stage coord.level coord.suffix = n := by
  unfold decodeTreeCoord at h
  cases hfe : (List.range (n + 1)).find? fun e =>
      decide (2 ^ treeDepth c e ≤ n ∧ n ≤ treeTopLen c (treeDepth c e)) with
  | none =>
      rw [hfe] at h
      cases h
  | some e =>
      rw [hfe] at h
      dsimp only at h
      cases hfj : (List.range (treeDepth c e + 1)).find? fun j =>
          decide (treeLevelBase c (treeDepth c e) j ≤ n ∧
            n < treeLevelBase c (treeDepth c e) j + 2 ^ (treeDepth c e - j)) with
      | none =>
          rw [hfj] at h
          cases h
      | some j =>
          rw [hfj] at h
          dsimp only at h
          split_ifs at h with hlt
          cases h
          have hj_le : j ≤ treeDepth c e :=
            Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hfj))
          have hsat := List.find?_some hfj
          simp only [decide_eq_true_eq] at hsat
          refine ⟨hj_le, bitsOfFin_length _ _, ?_⟩
          unfold treeNodeLen
          dsimp only
          rw [natOfBits_bitsOfFin]
          change treeLevelBase c (treeDepth c e) j + (n - treeLevelBase c (treeDepth c e) j) = n
          have hle : treeLevelBase c (treeDepth c e) j ≤ n := hsat.1
          omega

/-- **Quantitative Parent-Time Bound:** for any non-root node `n = treeNodeLen c e j (b :: s')`
and its parent `m = treeNodeLen c e (j + 1) s'`, `m` is polynomially bounded in `n`:
`m ≤ 2 ^ (treeAlpha c + 1) * n ^ treeAlpha c`, so `stageConst e * (m^c + m + 1) ≤ n ^ (treeExp c)`
at every stage `e`. -/
theorem treeParent_time_bound {c : Nat} (hc : 1 ≤ c) {e j : Nat} {b : Bool} {s' : BitWord}
    (hj : j < treeDepth c e) (hs : (b :: s').length = treeDepth c e - j) :
    stageConst e *
      ((treeNodeLen c e (j + 1) s') ^ c + treeNodeLen c e (j + 1) s' + 1) ≤
    (treeNodeLen c e j (b :: s')) ^ treeExp c := by
  set K := treeDepth c e
  set n := treeNodeLen c e j (b :: s')
  set m := treeNodeLen c e (j + 1) s'
  have hbn := treeNodeLen_in_band hc (le_of_lt hj) hs
  have hs' : s'.length = K - (j + 1) := by
    simp only [List.length_cons] at hs
    omega
  have hbm := treeNodeLen_in_band hc hj hs'
  have hm_le : m ≤ 2 * (2 * n) ^ treeAlpha c := by
    have h1 : treeLevelBase c K (j + 1) = (2 * treeLevelBase c K j) ^ treeAlpha c := rfl
    have h2 : 2 * treeLevelBase c K j ≤ 2 * n := Nat.mul_le_mul_left 2 hbn.1
    have h3 : (2 * treeLevelBase c K j) ^ treeAlpha c ≤ (2 * n) ^ treeAlpha c :=
      Nat.pow_le_pow_left h2 _
    have hm_lt : m < 2 * (2 * treeLevelBase c K j) ^ treeAlpha c := by
      simpa [K, h1] using hbm.2
    have h4 : 2 * (2 * treeLevelBase c K j) ^ treeAlpha c ≤ 2 * (2 * n) ^ treeAlpha c :=
      Nat.mul_le_mul_left 2 h3
    omega
  have h2pow : 2 * (2 * n) ^ treeAlpha c = 2 ^ (treeAlpha c + 1) * n ^ treeAlpha c := by
    rw [Nat.mul_pow, Nat.pow_succ]
    ring
  have hm_le' : m ≤ 2 ^ (treeAlpha c + 1) * n ^ treeAlpha c := by omega
  have hn_ge : 2 ^ K ≤ n := le_trans (two_pow_le_treeLevelBase hc K j) hbn.1
  have hK_ge : c * (treeAlpha c + 1) + stageConst e + 12 ≤ K := treeDepth_ge_params c e
  have hmc_le : m ^ c ≤ 2 ^ (c * (treeAlpha c + 1)) * n ^ (c * treeAlpha c) := by
    calc
      m ^ c ≤ (2 ^ (treeAlpha c + 1) * n ^ treeAlpha c) ^ c := Nat.pow_le_pow_left hm_le' c
      _ = (2 ^ (treeAlpha c + 1)) ^ c * (n ^ treeAlpha c) ^ c := Nat.mul_pow _ _ _
      _ = 2 ^ (c * (treeAlpha c + 1)) * n ^ (c * treeAlpha c) := by
            rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (treeAlpha c + 1) c,
              Nat.mul_comm (treeAlpha c) c]
  have hm1_le : m ≤ m ^ c := Nat.le_self_pow (by omega : c ≠ 0) m
  have hn_pos : 1 ≤ n := le_trans (Nat.two_pow_pos K) hn_ge
  have hm_pos : 1 ≤ m := by
    have h1 : 2 ^ K ≤ treeLevelBase c K (j + 1) := two_pow_le_treeLevelBase hc K (j + 1)
    have h2 : treeLevelBase c K (j + 1) ≤ m := hbm.1
    have h3 : 1 ≤ 2 ^ K := Nat.two_pow_pos K
    omega
  have hsum_le : m ^ c + m + 1 ≤ 3 * m ^ c := by
    have : 1 ≤ m ^ c := Nat.one_le_pow c m hm_pos
    omega
  have hconst_le : 3 * stageConst e * 2 ^ (c * (treeAlpha c + 1)) ≤ n ^ 2 := by
    have h3C : 3 * stageConst e ≤ 2 ^ (stageConst e + 4) := by
      have hlin : ∀ k, 3 * k ≤ 2 ^ (k + 4) := fun k => by
        induction k with
        | zero => decide
        | succ k ih =>
            have hstep : k + 1 + 4 = (k + 4) + 1 := by omega
            rw [hstep, Nat.pow_succ]
            have hge : 16 ≤ 2 ^ (k + 4) := by
              have : 2 ^ 4 ≤ 2 ^ (k + 4) := Nat.pow_le_pow_right (by decide) (by omega)
              simpa using this
            omega
      exact hlin (stageConst e)
    have hexp : stageConst e + 4 + c * (treeAlpha c + 1) ≤ 2 * K := by omega
    calc
      3 * stageConst e * 2 ^ (c * (treeAlpha c + 1))
          ≤ 2 ^ (stageConst e + 4) * 2 ^ (c * (treeAlpha c + 1)) := Nat.mul_le_mul_right _ h3C
      _ = 2 ^ (stageConst e + 4 + c * (treeAlpha c + 1)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 * K) := Nat.pow_le_pow_right (by decide) hexp
      _ = (2 ^ K) ^ 2 := by rw [Nat.mul_comm, Nat.pow_mul]
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hn_ge 2
  calc
    stageConst e * (m ^ c + m + 1)
        ≤ stageConst e * (3 * m ^ c) := Nat.mul_le_mul_left _ hsum_le
    _ = 3 * stageConst e * m ^ c := by ring
    _ ≤ 3 * stageConst e * (2 ^ (c * (treeAlpha c + 1)) * n ^ (c * treeAlpha c)) :=
          Nat.mul_le_mul_left _ hmc_le
    _ = (3 * stageConst e * 2 ^ (c * (treeAlpha c + 1))) * n ^ (c * treeAlpha c) := by ring
    _ ≤ n ^ 2 * n ^ (c * treeAlpha c) := Nat.mul_le_mul_right _ hconst_le
    _ = n ^ treeExp c := by
          unfold treeExp
          rw [← Nat.pow_add, Nat.add_comm]

/-- **Quantitative Root-Endpoint Brute-Force Bound:** at the root `N_e = treeTopLen c (treeDepth c e)`,
for every leaf `v = treeNodeLen c e 0 s_leaf`, `2 ^ (stageConst e * (v^c + v + 1)) ≤ N_e`. -/
theorem treeRoot_dominates_bruteforce {c : Nat} (hc : 1 ≤ c) {e : Nat} {s_leaf : BitWord}
    (hs : s_leaf.length = treeDepth c e) :
    2 ^ (stageConst e * ((treeNodeLen c e 0 s_leaf) ^ c + treeNodeLen c e 0 s_leaf + 1)) ≤
    treeTopLen c (treeDepth c e) := by
  set K := treeDepth c e
  set v := treeNodeLen c e 0 s_leaf
  have hbv := treeNodeLen_in_band hc (Nat.zero_le K) (by simpa using hs)
  have hv_le : v ≤ 2 ^ (K + 1) := by
    have hv_lt : v < 2 * 2 ^ K := by simpa [treeLevelBase] using hbv.2
    have h2 : 2 * 2 ^ K = 2 ^ (K + 1) := by rw [Nat.pow_succ]; ring
    omega
  have hK_ge : c + stageConst e + 12 ≤ K := by
    have h1 := treeDepth_ge_params c e
    have h2 : c ≤ c * (treeAlpha c + 1) := Nat.le_mul_of_pos_right c (Nat.succ_pos _)
    omega
  have hvc_le : v ^ c ≤ 2 ^ (c * K + c) := by
    calc
      v ^ c ≤ (2 ^ (K + 1)) ^ c := Nat.pow_le_pow_left hv_le c
      _ = 2 ^ ((K + 1) * c) := (Nat.pow_mul 2 (K + 1) c).symm
      _ = 2 ^ (c * K + c) := by ring_nf
  have hv_pos : 1 ≤ v := by
    have : 2 ^ K ≤ v := by simpa [treeLevelBase] using hbv.1
    have := Nat.two_pow_pos K
    omega
  have hv_le_vc : v ≤ v ^ c := Nat.le_self_pow (by omega : c ≠ 0) v
  have h1_le_vc : 1 ≤ v ^ c := Nat.one_le_pow c v hv_pos
  have hexp_le : stageConst e * (v ^ c + v + 1) ≤ K * (treeAlpha c) ^ K := by
    have hsum : v ^ c + v + 1 ≤ 3 * 2 ^ (c * K + c) := by omega
    have hC_le : 3 * stageConst e ≤ 2 ^ (K - c) := by
      have hsub : stageConst e + 12 ≤ K - c := by omega
      have h1 : 3 * stageConst e ≤ 2 ^ (stageConst e + 4) := by
        have hlin : ∀ n, 3 * n ≤ 2 ^ (n + 4) := fun n => by
          induction n with
          | zero => decide
          | succ n ih =>
              have hstep : n + 1 + 4 = (n + 4) + 1 := by omega
              rw [hstep, Nat.pow_succ]
              have hge : 16 ≤ 2 ^ (n + 4) := by
                have : 2 ^ 4 ≤ 2 ^ (n + 4) := Nat.pow_le_pow_right (by decide) (by omega)
                simpa using this
              omega
        exact hlin (stageConst e)
      have h2 : 2 ^ (stageConst e + 4) ≤ 2 ^ (K - c) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have halpha : (treeAlpha c) ^ K = 2 ^ (c * K + K) := by
      unfold treeAlpha
      rw [← Nat.pow_mul]
      congr 1
      ring
    have hprod : stageConst e * (v ^ c + v + 1) ≤ 2 ^ (c * K + K) := by
      calc
        stageConst e * (v ^ c + v + 1)
            ≤ stageConst e * (3 * 2 ^ (c * K + c)) := Nat.mul_le_mul_left _ hsum
        _ = (3 * stageConst e) * 2 ^ (c * K + c) := by ring
        _ ≤ 2 ^ (K - c) * 2 ^ (c * K + c) := Nat.mul_le_mul_right _ hC_le
        _ = 2 ^ ((K - c) + (c * K + c)) := (Nat.pow_add 2 _ _).symm
        _ = 2 ^ (c * K + K) := by
              congr 1
              omega
    rw [halpha]
    have hK1 : 1 ≤ K := by omega
    calc
      stageConst e * (v ^ c + v + 1) ≤ 2 ^ (c * K + K) := hprod
      _ = 1 * 2 ^ (c * K + K) := (Nat.one_mul _).symm
      _ ≤ K * 2 ^ (c * K + K) := Nat.mul_le_mul_right _ hK1
  exact le_trans (Nat.pow_le_pow_right (by decide) hexp_le)
    (two_pow_mul_alpha_pow_le_treeLevelBase c K K)

/-! ### Fortnow–Santhanam `1`-Bit Advice Binary-Tree Machine and Advice -/

/-- Canonical input string at length `n` (`K + 1 ≤ n`) encoding leaf-advice bit `b₀` and
leaf path `s_leaf` of length `K`. -/
def treeTestWord (b₀ : Bool) (s_leaf : BitWord) (n : Nat) : BitWord :=
  b₀ :: (s_leaf ++ List.replicate (n - (s_leaf.length + 1)) true)

/-- Length of `treeTestWord b₀ s_leaf n` equals `n` whenever `s_leaf.length + 1 ≤ n`. -/
theorem treeTestWord_length {b₀ : Bool} {s_leaf : BitWord} {n : Nat}
    (hn : s_leaf.length + 1 ≤ n) :
    (treeTestWord b₀ s_leaf n).length = n := by
  simp [treeTestWord]
  omega

/-- Padding `treeTestWord b₀ s_leaf n` with `m - n` trailing `true`s yields `treeTestWord b₀ s_leaf m`. -/
theorem treeTestWord_pad {b₀ : Bool} {s_leaf : BitWord} {n m : Nat}
    (hn : s_leaf.length + 1 ≤ n) (hnm : n ≤ m) :
    treeTestWord b₀ s_leaf n ++ List.replicate (m - n) true = treeTestWord b₀ s_leaf m := by
  unfold treeTestWord
  rw [List.cons_append, List.append_assoc, ← List.replicate_add]
  congr 2
  congr 1
  omega

/-- Taking the length-`v` prefix of `treeTestWord b₀ s_leaf N` recovers `treeTestWord b₀ s_leaf v`. -/
theorem treeTestWord_take {b₀ : Bool} {s_leaf : BitWord} {v N : Nat}
    (hv : s_leaf.length + 1 ≤ v) (hvN : v ≤ N) :
    (treeTestWord b₀ s_leaf N).take v = treeTestWord b₀ s_leaf v := by
  have hpad := treeTestWord_pad (b₀ := b₀) (s_leaf := s_leaf) hv hvN
  rw [← hpad, List.take_left' (treeTestWord_length hv)]

/-- **Fortnow–Santhanam `1`-Bit Advice Binary-Tree Diagonalizing Machine (`BPTIME/1`):**
at every non-root node `(e, j, b :: s')` with parent `m = treeNodeLen c e (j + 1) s'`,
if the single advice bit `α` is `[true]`, it pads `x` to length `m` and runs `M_i` with fixed
advice `[b]`; if `α ≠ [true]`, it outputs `false` deterministically. At the root `(e, K_e, [])`,
it deterministically complements `roundAccProb M_i (x.take v) [b₀]` where `b₀ = x.headD false`
and `v = treeNodeLen c e 0 ((x.drop 1).take K_e)`. -/
def fs04TreeDiagMachine (S : ClockedProbModel) (c : Nat) (T_hi : Nat → Nat) :
    ProbAdviceMachine where
  run := fun x α r =>
    match decodeTreeCoord c x.length with
    | none => false
    | some coord =>
        let e := coord.stage
        let j := coord.level
        let s := coord.suffix
        let K := treeDepth c e
        let i := stageCode e
        let C := stageConst e
        match s with
        | [] =>
            if j = K then
              let b₀ := x.headD false
              let s_leaf := (x.drop 1).take K
              let v := treeNodeLen c e 0 s_leaf
              let t₀ := C * (v ^ c + v + 1)
              !(roundAccProb (S.toMachine (S.decode i) (fun _ => t₀)) (x.take v) [b₀])
            else false
        | b :: s' =>
            match α with
            | [true] =>
                let m := treeNodeLen c e (j + 1) s'
                let x' := x ++ List.replicate (m - x.length) true
                let tNext := C * (m ^ c + m + 1)
                S.univProbSim i x' [b] r tNext
            | _ => false
  timeBound := T_hi

/-- **One-Bit Advice `fs04TreeDiagAdvice` (`BPTIME/1`):** at every non-root node
`(e, j, b :: s')` with parent length `m = treeNodeLen c e (j + 1) s'`, outputs `[true]` iff
machine `M_i` with fixed advice `[b]` satisfies `HasBPPPromiseAt` on every length-`m` word. -/
noncomputable def fs04TreeDiagAdvice (S : ClockedProbModel) (c : Nat) (n : Nat) : BitWord :=
  match decodeTreeCoord c n with
  | none => [false]
  | some coord =>
      match coord.suffix with
      | [] => [false]
      | b :: s' =>
          let e := coord.stage
          let m := treeNodeLen c e (coord.level + 1) s'
          let M_par := S.toMachine (S.decode (stageCode e))
            (fun _ => stageConst e * (m ^ c + m + 1))
          open scoped Classical in
          if ∀ x' : BitWord, x'.length = m → HasBPPPromiseAt M_par x' [b]
          then [true] else [false]

/-- Exact length `1` for `fs04TreeDiagAdvice` at every input length `n`. -/
theorem fs04TreeDiagAdvice_length (S : ClockedProbModel) (c n : Nat) :
    (fs04TreeDiagAdvice S c n).length = 1 := by
  unfold fs04TreeDiagAdvice
  cases decodeTreeCoord c n with
  | none => rfl
  | some coord =>
      dsimp only
      cases coord.suffix with
      | nil => rfl
      | cons b s' =>
          dsimp only
          split_ifs <;> rfl

/-- Target language decided by `fs04TreeDiagMachine` with `1`-bit advice `fs04TreeDiagAdvice`. -/
noncomputable def fs04TreeDiagLang (S : ClockedProbModel) (c : Nat) (T_hi : Nat → Nat)
    (x : BitWord) : Bool :=
  roundAccProb (fs04TreeDiagMachine S c T_hi) x (fs04TreeDiagAdvice S c x.length)

/-- **Unconditional Validity of `fs04TreeDiagMachine` (`BPTIME/1`):** whenever `T_hi n` dominates
the parent simulation step budget `stageConst e * (m^c + m + 1)` at every non-root tree node,
`fs04TreeDiagMachine` satisfies `DecidesBPP` with `1`-bit advice `fs04TreeDiagAdvice`. -/
theorem fs04TreeDiag_decidesBPP (S : ClockedProbModel) {c : Nat} (hc : 1 ≤ c) (T_hi : Nat → Nat)
    (hdom : ∀ e j (b : Bool) (s' : BitWord),
      j < treeDepth c e → (b :: s').length = treeDepth c e - j →
      stageConst e * ((treeNodeLen c e (j + 1) s') ^ c + treeNodeLen c e (j + 1) s' + 1) ≤
        T_hi (treeNodeLen c e j (b :: s'))) :
    DecidesBPP (fs04TreeDiagMachine S c T_hi) (fs04TreeDiagLang S c T_hi)
      (fs04TreeDiagAdvice S c) := by
  intro x
  have hprom : HasBPPPromiseAt (fs04TreeDiagMachine S c T_hi) x (fs04TreeDiagAdvice S c x.length) := by
    unfold fs04TreeDiagAdvice
    cases hdec : decodeTreeCoord c x.length with
    | none =>
        dsimp only
        have h0 : accProb (fs04TreeDiagMachine S c T_hi) x [false] = 0 := by
          simpa using accProb_of_deterministic (fs04TreeDiagMachine S c T_hi) x [false] false
            (fun r => by simp [fs04TreeDiagMachine, hdec])
        right; linarith
    | some coord =>
        dsimp only
        have hsound := decodeTreeCoord_sound hdec
        cases hs : coord.suffix with
        | nil =>
            dsimp only
            by_cases htop : coord.level = treeDepth c coord.stage
            · set bOut :=
                !(roundAccProb (S.toMachine (S.decode (stageCode coord.stage))
                  (fun _ =>
                    let v := treeNodeLen c coord.stage 0 ((x.drop 1).take (treeDepth c coord.stage))
                    stageConst coord.stage * (v ^ c + v + 1)))
                  (x.take (treeNodeLen c coord.stage 0 ((x.drop 1).take (treeDepth c coord.stage))))
                  [x.headD false])
              have hdet : accProb (fs04TreeDiagMachine S c T_hi) x [false] =
                  if bOut then 1 else 0 := by
                apply accProb_of_deterministic
                intro r
                simp [fs04TreeDiagMachine, hdec, hs, htop, bOut]
              cases hb : bOut
              · right
                rw [hb] at hdet
                simp only [Bool.false_eq_true, ↓reduceIte] at hdet
                rw [hdet]; norm_num
              · left
                rw [hb] at hdet
                simp only [↓reduceIte] at hdet
                rw [hdet]; norm_num
            · have h0 : accProb (fs04TreeDiagMachine S c T_hi) x [false] = 0 := by
                simpa using accProb_of_deterministic (fs04TreeDiagMachine S c T_hi) x [false] false
                  (fun r => by simp [fs04TreeDiagMachine, hdec, hs, htop])
              right; linarith
        | cons b s' =>
            dsimp only
            set e := coord.stage
            set j := coord.level
            set m := treeNodeLen c e (j + 1) s'
            set tNext := stageConst e * (m ^ c + m + 1)
            set M_par := S.toMachine (S.decode (stageCode e)) (fun _ => tNext)
            split_ifs with hvalid
            · have hj_lt : j < treeDepth c e := by
                have hlen := hsound.2.1
                rw [hs] at hlen
                simp only [List.length_cons] at hlen
                omega
              have hlen_bs : (b :: s').length = treeDepth c e - j := by
                simpa [hs] using hsound.2.1
              have hx_eq : x.length = treeNodeLen c e j (b :: s') := by
                simpa [hs] using hsound.2.2.symm
              have hTle : tNext ≤ T_hi x.length := by
                rw [hx_eq]
                exact hdom e j b s' hj_lt hlen_bs
              have hx_le_m : x.length ≤ m := by
                have hbn := (treeNodeLen_in_band hc (le_of_lt hj_lt) hlen_bs).2
                have hlt_b := two_mul_treeLevelBase_lt_succ hc (treeDepth c e) j
                have hbm := (treeNodeLen_in_band hc hj_lt
                  (by simp only [List.length_cons] at hlen_bs; omega : s'.length = treeDepth c e - (j + 1))).1
                change treeLevelBase c (treeDepth c e) (j + 1) ≤ m at hbm
                omega
              set x' := x ++ List.replicate (m - x.length) true
              have hx'_len : x'.length = m := by
                simp only [x', List.length_append, List.length_replicate]
                omega
              have hprob_eq :
                  accProb (fs04TreeDiagMachine S c T_hi) x [true] =
                  accProb M_par x' [b] := by
                have h1 :
                    accProb (fs04TreeDiagMachine S c T_hi) x [true] =
                    accProb ⟨fun y β r => S.univProbSim (stageCode e) y β r tNext,
                      fun _ => T_hi x.length⟩ x' [b] := by
                  apply accProb_congr (by simp [fs04TreeDiagMachine])
                  intro r _
                  simp [fs04TreeDiagMachine, hdec, hs, e, j, m, tNext, x']
                rw [h1]
                exact univProbSim_accProb S (stageCode e) (fun _ => tNext) (fun _ => T_hi x.length)
                  (fun _ => hTle) x' [b]
              unfold HasBPPPromiseAt
              rw [hprob_eq]
              exact hvalid x' hx'_len
            · have h0 : accProb (fs04TreeDiagMachine S c T_hi) x [false] = 0 := by
                simpa using accProb_of_deterministic (fs04TreeDiagMachine S c T_hi) x [false] false
                  (fun r => by simp [fs04TreeDiagMachine, hdec, hs])
              right; linarith
  constructor
  · intro hT
    have hhi := (roundAccProb_eq_true_of_bpp _ _ _ hprom).mp hT
    linarith
  · intro hF
    exact (roundAccProb_eq_false_of_bpp _ _ _ hprom).mp hF

/-- **Fortnow–Santhanam `1`-Bit Advice Binary-Tree Refutation (`BPTIME(n^c)/1`):**
no machine in `InBPTIME1 S (fun n => n ^ c)` decides `fs04TreeDiagLang S c T_hi`. -/
theorem fs04TreeDiag_not_in_lower (S : ClockedProbModel) {c : Nat} (hc : 1 ≤ c) (T_hi : Nat → Nat)
    (hdom : ∀ e j (b : Bool) (s' : BitWord),
      j < treeDepth c e → (b :: s').length = treeDepth c e - j →
      stageConst e * ((treeNodeLen c e (j + 1) s') ^ c + treeNodeLen c e (j + 1) s' + 1) ≤
        T_hi (treeNodeLen c e j (b :: s'))) :
    ¬ InBPTIME1 S (fun n => n ^ c) (fs04TreeDiagLang S c T_hi) := by
  rintro ⟨m, C, β, hC, hβlen, hdec⟩
  let e := pairStage (S.encode m) (C - 1)
  have hcode : stageCode e = S.encode m := stageCode_pairStage _ _
  have hconst : stageConst e = C := by
    dsimp only [e]
    rw [stageConst_pairStage]
    omega
  set K := treeDepth c e
  -- Follow `M`'s 1-bit advice `β` down from the root (`d = 0`, level `K`) to a leaf (`d = K`, level `0`).
  let path : Nat → BitWord := fun d =>
    Nat.rec (motive := fun _ => BitWord) []
      (fun r sPrev =>
        let mPrev := treeNodeLen c e (K - r) sPrev
        (β mPrev).headD false :: sPrev) d
  have hpath_len : ∀ d, (path d).length = d := by
    intro d
    induction d with
    | zero => rfl
    | succ r ih =>
        change ((β (treeNodeLen c e (K - r) (path r))).headD false :: path r).length = r + 1
        simp [ih]
  have hβ_eq : ∀ n, β n = [(β n).headD false] := by
    intro n
    have hlen := hβlen n
    cases h : β n with
    | nil => simp [h] at hlen
    | cons b tl =>
        have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa [h] using hlen)
        simp [htl]
  set s_leaf := path K
  have hs_leaf_len : s_leaf.length = K := hpath_len K
  set v := treeNodeLen c e 0 s_leaf
  set b₀ := (β v).headD false
  have hK1_le_base : K + 1 ≤ 2 ^ K := by
    have hlin : ∀ k, k + 1 ≤ 2 ^ k := fun k => by
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    exact hlin K
  -- Along the `β`-guided path, `fs04TreeDiagLang` is constant from depth `d` up to the root `d = 0`.
  have hChain : ∀ d, d ≤ K →
      fs04TreeDiagLang S c T_hi (treeTestWord b₀ s_leaf (treeNodeLen c e (K - d) (path d))) =
      fs04TreeDiagLang S c T_hi (treeTestWord b₀ s_leaf (treeNodeLen c e K [])) := by
    intro d
    induction d with
    | zero =>
        intro _
        simp [path]
    | succ r ih =>
        intro hr
        set sPrev := path r
        set mPrev := treeNodeLen c e (K - r) sPrev
        set bCur := (β mPrev).headD false
        set sCur := bCur :: sPrev
        set nCur := treeNodeLen c e (K - (r + 1)) sCur
        have hj_lt : K - (r + 1) < K := by omega
        have hj_succ : K - (r + 1) + 1 = K - r := by omega
        have hsCur_len : sCur.length = K - (K - (r + 1)) := by
          have h1 : sCur.length = r + 1 := by simp [sCur, sPrev, hpath_len]
          omega
        have hdec_cur := decodeTreeCoord_treeNodeLen hc (le_of_lt hj_lt) hsCur_len
        have hbase_le : K + 1 ≤ nCur := by
          have h1 := (treeNodeLen_in_stage_range hc (le_of_lt hj_lt) hsCur_len).1
          change 2 ^ K ≤ nCur at h1
          omega
        have hxCur_len : (treeTestWord b₀ s_leaf nCur).length = nCur :=
          treeTestWord_length (by simpa [hs_leaf_len] using hbase_le)
        -- Show `fs04TreeDiagAdvice S c nCur = [true]` because `M` with `[bCur] = β mPrev` is valid at `mPrev`.
        have hvalid_par : ∀ x' : BitWord, x'.length = mPrev →
            HasBPPPromiseAt (S.toMachine (S.decode (stageCode e))
              (fun _ => stageConst e * (mPrev ^ c + mPrev + 1))) x' [bCur] := by
          intro x' hx'
          have hprom := decidesBPP_hasBPPPromiseAt hdec x'
          have hprob_eq :
              accProb (S.toMachine (S.decode (stageCode e))
                (fun _ => stageConst e * (mPrev ^ c + mPrev + 1))) x' [bCur] =
              accProb (S.toMachine m (fun n => C * (n ^ c + n + 1))) x' (β x'.length) := by
            rw [hx', hβ_eq mPrev]
            exact accProb_congr (by simp [ClockedProbModel.toMachine, hconst, hx'])
              (fun _ _ => by
                simp only [ClockedProbModel.toMachine]
                rw [hcode, hconst, S.decode_encode, hx'])
          unfold HasBPPPromiseAt at hprom ⊢
          rwa [hprob_eq]
        have hdec_cur' : decodeTreeCoord c nCur = some ⟨e, K - (r + 1), sCur⟩ := hdec_cur
        have hadv_true : fs04TreeDiagAdvice S c nCur = [true] := by
          unfold fs04TreeDiagAdvice
          rw [hdec_cur']
          dsimp only [sCur]
          split_ifs with hv
          · rfl
          · exfalso
            apply hv
            intro x' hx'
            have h1 := hvalid_par x' (by simpa [hj_succ, mPrev] using hx')
            simpa [hj_succ, mPrev] using h1
        have hnCur_le_mPrev : nCur ≤ mPrev := by
          have hbn := (treeNodeLen_in_band hc (le_of_lt hj_lt) hsCur_len).2
          have hlt_b := two_mul_treeLevelBase_lt_succ hc K (K - (r + 1))
          have hbm := (treeNodeLen_in_band hc (by omega : K - r ≤ K)
            (by rw [hpath_len]; omega : sPrev.length = K - (K - r))).1
          rw [hj_succ] at hlt_b
          change nCur < 2 * treeLevelBase c K (K - (r + 1)) at hbn
          change treeLevelBase c K (K - r) ≤ mPrev at hbm
          omega
        have hpad_eq :
            treeTestWord b₀ s_leaf nCur ++ List.replicate (mPrev - nCur) true =
            treeTestWord b₀ s_leaf mPrev :=
          treeTestWord_pad (by simpa [hs_leaf_len] using hbase_le) hnCur_le_mPrev
        have hTle : stageConst e * (mPrev ^ c + mPrev + 1) ≤ T_hi nCur := by
          have := hdom e (K - (r + 1)) bCur sPrev hj_lt hsCur_len
          simpa [hj_succ, mPrev, nCur] using this
        have hprob_step :
            accProb (fs04TreeDiagMachine S c T_hi) (treeTestWord b₀ s_leaf nCur) [true] =
            accProb (S.toMachine m (fun n => C * (n ^ c + n + 1)))
              (treeTestWord b₀ s_leaf mPrev) (β mPrev) := by
          have h1 :
              accProb (fs04TreeDiagMachine S c T_hi) (treeTestWord b₀ s_leaf nCur) [true] =
              accProb ⟨fun y α r => S.univProbSim (stageCode e) y α r
                (stageConst e * (mPrev ^ c + mPrev + 1)), fun _ => T_hi nCur⟩
                (treeTestWord b₀ s_leaf mPrev) [bCur] := by
            apply accProb_congr (by simp [fs04TreeDiagMachine, hxCur_len])
            intro r _
            simp only [fs04TreeDiagMachine, hxCur_len, hdec_cur', hj_succ]
            change S.univProbSim (stageCode e)
              (treeTestWord b₀ s_leaf nCur ++ List.replicate (mPrev - nCur) true) [bCur] r
              (stageConst e * (mPrev ^ c + mPrev + 1)) = _
            rw [hpad_eq]
          rw [h1]
          have huniv := univProbSim_accProb S (stageCode e)
            (fun _ => stageConst e * (mPrev ^ c + mPrev + 1)) (fun _ => T_hi nCur)
            (fun _ => hTle) (treeTestWord b₀ s_leaf mPrev) [bCur]
          rw [huniv, hβ_eq mPrev]
          have hmPrev_len : (treeTestWord b₀ s_leaf mPrev).length = mPrev :=
            treeTestWord_length (by simpa [hs_leaf_len] using le_trans hbase_le hnCur_le_mPrev)
          exact accProb_congr (by simp [ClockedProbModel.toMachine, hconst, hmPrev_len])
            (fun _ _ => by
              simp only [ClockedProbModel.toMachine]
              rw [hcode, hconst, S.decode_encode, hmPrev_len])
        have hstep_lang :
            fs04TreeDiagLang S c T_hi (treeTestWord b₀ s_leaf nCur) =
            fs04TreeDiagLang S c T_hi (treeTestWord b₀ s_leaf mPrev) := by
          change roundAccProb (fs04TreeDiagMachine S c T_hi) (treeTestWord b₀ s_leaf nCur)
            (fs04TreeDiagAdvice S c (treeTestWord b₀ s_leaf nCur).length) =
            fs04TreeDiagLang S c T_hi (treeTestWord b₀ s_leaf mPrev)
          rw [hxCur_len, hadv_true]
          have hmPrev_len : (treeTestWord b₀ s_leaf mPrev).length = mPrev :=
            treeTestWord_length (by simpa [hs_leaf_len] using le_trans hbase_le hnCur_le_mPrev)
          have hM_round := decidesBPP_roundAccProb hdec (treeTestWord b₀ s_leaf mPrev)
          rw [hmPrev_len] at hM_round
          rw [← hM_round, Bool.eq_iff_iff, roundAccProb_eq_true_iff, roundAccProb_eq_true_iff]
          exact Iff.of_eq (congrArg (· ≥ 1 / 2) hprob_step)
        change fs04TreeDiagLang S c T_hi (treeTestWord b₀ s_leaf nCur) = _
        rw [hstep_lang]
        exact ih (by omega)
  -- Compare leaf (`d = K`) and root (`d = 0`)!
  have hLeafRoot := hChain K le_rfl
  simp only [Nat.sub_self] at hLeafRoot
  have hv_ge : K + 1 ≤ v := by
    have h1 := (treeNodeLen_in_stage_range hc (Nat.zero_le K) (by simpa using hs_leaf_len)).1
    change 2 ^ K ≤ v at h1
    omega
  have hN_ge : v ≤ treeNodeLen c e K [] := by
    have h1 := (treeNodeLen_in_stage_range hc (Nat.zero_le K) (by simpa using hs_leaf_len)).2
    have htop : treeTopLen c K = treeNodeLen c e K [] := by
      simp [treeTopLen, treeNodeLen, natOfBits, K]
    change v ≤ treeTopLen c K at h1
    omega
  have hv_len : (treeTestWord b₀ s_leaf v).length = v :=
    treeTestWord_length (by simpa [hs_leaf_len] using hv_ge)
  have hN_len : (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).length = treeNodeLen c e K [] :=
    treeTestWord_length (by simpa [hs_leaf_len] using le_trans hv_ge hN_ge)
  have hdec_root := decodeTreeCoord_treeNodeLen hc (le_refl K) (by simp : ([] : BitWord).length = K - K)
  have hRootVal :
      fs04TreeDiagLang S c T_hi (treeTestWord b₀ s_leaf (treeNodeLen c e K [])) =
      !(roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1))) (treeTestWord b₀ s_leaf v) [b₀]) := by
    unfold fs04TreeDiagLang
    have hhead : (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).headD false = b₀ := rfl
    have hdrop_take : ((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K = s_leaf := by
      simp [treeTestWord, List.take_left' hs_leaf_len]
    have htake_v : (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).take v = treeTestWord b₀ s_leaf v :=
      treeTestWord_take (by simpa [hs_leaf_len] using hv_ge) hN_ge
    have hdet :
        accProb (fs04TreeDiagMachine S c T_hi) (treeTestWord b₀ s_leaf (treeNodeLen c e K []))
          (fs04TreeDiagAdvice S c (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).length) =
        if !(roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1)))
            (treeTestWord b₀ s_leaf v) [b₀]) then 1 else 0 := by
      apply accProb_of_deterministic
      intro r
      simp only [fs04TreeDiagMachine, hN_len, hdec_root]
      change (if K = K then
          !(roundAccProb (S.toMachine (S.decode (stageCode e))
            (fun _ => stageConst e * ((treeNodeLen c e 0
              (((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K)) ^ c +
              treeNodeLen c e 0 (((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K) + 1)))
            ((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).take
              (treeNodeLen c e 0 (((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K)))
            [(treeTestWord b₀ s_leaf (treeNodeLen c e K [])).headD false])
        else false) = _
      simp only [↓reduceIte, hhead, hdrop_take]
      rw [show treeNodeLen c e 0 s_leaf = v from rfl, htake_v]
      congr 1
      exact roundAccProb_congr (by simp [ClockedProbModel.toMachine, hconst, hv_len])
        (fun _ _ => by
          simp only [ClockedProbModel.toMachine]
          rw [hcode, hconst, S.decode_encode, hv_len])
    cases h : roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1)))
        (treeTestWord b₀ s_leaf v) [b₀]
    · simp only [h, Bool.not_false, ↓reduceIte] at hdet
      exact (roundAccProb_eq_true_iff _ _ _).mpr (by rw [hdet]; norm_num)
    · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdet
      exact (roundAccProb_eq_false_of_bpp _ _ _ (Or.inr (by rw [hdet]; norm_num))).mpr
        (by rw [hdet]; norm_num)
  have hLeafVal :
      roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1))) (treeTestWord b₀ s_leaf v) [b₀] =
      fs04TreeDiagLang S c T_hi (treeTestWord b₀ s_leaf v) := by
    have h1 := decidesBPP_roundAccProb hdec (treeTestWord b₀ s_leaf v)
    rw [hv_len, hβ_eq v] at h1
    exact h1
  rw [hLeafRoot, hRootVal] at hLeafVal
  cases h : roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1)))
      (treeTestWord b₀ s_leaf v) [b₀] <;>
    simp [h] at hLeafVal

/-! ### Parallel One-Bit Advice Binary-Tree Engines for `RTIME/1` -/

/-- One-bit advice for `RTIME/1` using the exact same `fs04TreeDiagMachine` binary-tree engine:
selects `[true]` iff `M_i(·, [b])` satisfies `HasRPPromiseAt` on all parent-length words. -/
noncomputable def fs04TreeDiagAdviceRP (S : ClockedProbModel) (c : Nat) (n : Nat) : BitWord :=
  match decodeTreeCoord c n with
  | none => [false]
  | some coord =>
      match coord.suffix with
      | [] => [false]
      | b :: s' =>
          let e := coord.stage
          let m := treeNodeLen c e (coord.level + 1) s'
          let M_par := S.toMachine (S.decode (stageCode e))
            (fun _ => stageConst e * (m ^ c + m + 1))
          open scoped Classical in
          if ∀ x' : BitWord, x'.length = m → HasRPPromiseAt M_par x' [b]
          then [true] else [false]

/-- Exact length `1` for `fs04TreeDiagAdviceRP`. -/
theorem fs04TreeDiagAdviceRP_length (S : ClockedProbModel) (c n : Nat) :
    (fs04TreeDiagAdviceRP S c n).length = 1 := by
  unfold fs04TreeDiagAdviceRP
  cases decodeTreeCoord c n with
  | none => rfl
  | some coord =>
      dsimp only
      cases coord.suffix with
      | nil => rfl
      | cons b s' =>
          dsimp only
          split_ifs <;> rfl

/-- Target language decided by `fs04TreeDiagMachine` with `1`-bit `RP` advice. -/
noncomputable def fs04TreeDiagLangRP (S : ClockedProbModel) (c : Nat) (T_hi : Nat → Nat)
    (x : BitWord) : Bool :=
  roundAccProb (fs04TreeDiagMachine S c T_hi) x (fs04TreeDiagAdviceRP S c x.length)

/-- **Unconditional Validity for `RTIME/1`:** `fs04TreeDiagMachine` with `fs04TreeDiagAdviceRP`
decides `fs04TreeDiagLangRP` under the one-sided `RP` promise. -/
theorem fs04TreeDiagRP_decidesRP (S : ClockedProbModel) {c : Nat} (hc : 1 ≤ c) (T_hi : Nat → Nat)
    (hdom : ∀ e j (b : Bool) (s' : BitWord),
      j < treeDepth c e → (b :: s').length = treeDepth c e - j →
      stageConst e * ((treeNodeLen c e (j + 1) s') ^ c + treeNodeLen c e (j + 1) s' + 1) ≤
        T_hi (treeNodeLen c e j (b :: s'))) :
    DecidesRP (fs04TreeDiagMachine S c T_hi) (fs04TreeDiagLangRP S c T_hi)
      (fs04TreeDiagAdviceRP S c) := by
  intro x
  have hprom : HasRPPromiseAt (fs04TreeDiagMachine S c T_hi) x (fs04TreeDiagAdviceRP S c x.length) := by
    unfold fs04TreeDiagAdviceRP
    cases hdec : decodeTreeCoord c x.length with
    | none =>
        dsimp only
        right
        simpa using accProb_of_deterministic (fs04TreeDiagMachine S c T_hi) x [false] false
          (fun r => by simp [fs04TreeDiagMachine, hdec])
    | some coord =>
        dsimp only
        have hsound := decodeTreeCoord_sound hdec
        cases hs : coord.suffix with
        | nil =>
            dsimp only
            by_cases htop : coord.level = treeDepth c coord.stage
            · set bOut :=
                !(roundAccProb (S.toMachine (S.decode (stageCode coord.stage))
                  (fun _ =>
                    let v := treeNodeLen c coord.stage 0 ((x.drop 1).take (treeDepth c coord.stage))
                    stageConst coord.stage * (v ^ c + v + 1)))
                  (x.take (treeNodeLen c coord.stage 0 ((x.drop 1).take (treeDepth c coord.stage))))
                  [x.headD false])
              have hdet : accProb (fs04TreeDiagMachine S c T_hi) x [false] =
                  if bOut then 1 else 0 := by
                apply accProb_of_deterministic
                intro r
                simp [fs04TreeDiagMachine, hdec, hs, htop, bOut]
              cases hb : bOut
              · right
                rw [hb] at hdet
                simp only [Bool.false_eq_true, ↓reduceIte] at hdet
                exact hdet
              · left
                rw [hb] at hdet
                simp only [↓reduceIte] at hdet
                rw [hdet]; norm_num
            · right
              simpa using accProb_of_deterministic (fs04TreeDiagMachine S c T_hi) x [false] false
                (fun r => by simp [fs04TreeDiagMachine, hdec, hs, htop])
        | cons b s' =>
            dsimp only
            set e := coord.stage
            set j := coord.level
            set m := treeNodeLen c e (j + 1) s'
            set tNext := stageConst e * (m ^ c + m + 1)
            set M_par := S.toMachine (S.decode (stageCode e)) (fun _ => tNext)
            split_ifs with hvalid
            · have hj_lt : j < treeDepth c e := by
                have hlen := hsound.2.1; rw [hs] at hlen; simp at hlen; omega
              have hlen_bs : (b :: s').length = treeDepth c e - j := by simpa [hs] using hsound.2.1
              have hx_eq : x.length = treeNodeLen c e j (b :: s') := by simpa [hs] using hsound.2.2.symm
              have hTle : tNext ≤ T_hi x.length := by rw [hx_eq]; exact hdom e j b s' hj_lt hlen_bs
              have hx_le_m : x.length ≤ m := by
                have hbn := (treeNodeLen_in_band hc (le_of_lt hj_lt) hlen_bs).2
                have hlt_b := two_mul_treeLevelBase_lt_succ hc (treeDepth c e) j
                have hbm := (treeNodeLen_in_band hc hj_lt
                  (by simp only [List.length_cons] at hlen_bs; omega : s'.length = treeDepth c e - (j + 1))).1
                change treeLevelBase c (treeDepth c e) (j + 1) ≤ m at hbm
                omega
              set x' := x ++ List.replicate (m - x.length) true
              have hx'_len : x'.length = m := by simp [x']; omega
              have hprob_eq : accProb (fs04TreeDiagMachine S c T_hi) x [true] = accProb M_par x' [b] := by
                have h1 :
                    accProb (fs04TreeDiagMachine S c T_hi) x [true] =
                    accProb ⟨fun y β r => S.univProbSim (stageCode e) y β r tNext,
                      fun _ => T_hi x.length⟩ x' [b] := by
                  apply accProb_congr (by simp [fs04TreeDiagMachine])
                  intro r _
                  simp [fs04TreeDiagMachine, hdec, hs, e, j, m, tNext, x']
                rw [h1]
                exact univProbSim_accProb S (stageCode e) (fun _ => tNext) (fun _ => T_hi x.length)
                  (fun _ => hTle) x' [b]
              unfold HasRPPromiseAt
              rw [hprob_eq]
              exact hvalid x' hx'_len
            · right
              simpa using accProb_of_deterministic (fs04TreeDiagMachine S c T_hi) x [false] false
                (fun r => by simp [fs04TreeDiagMachine, hdec, hs])
  constructor
  · intro hT
    exact (roundAccProb_eq_true_iff _ _ _).mp hT
  · intro hF
    exact (roundAccProb_eq_false_of_rp _ _ _ hprom).mp hF

/-- **One-Bit Advice Binary-Tree Refutation for `RTIME(n^c)/1`.** -/
theorem fs04TreeDiagRP_not_in_lower (S : ClockedProbModel) {c : Nat} (hc : 1 ≤ c) (T_hi : Nat → Nat)
    (hdom : ∀ e j (b : Bool) (s' : BitWord),
      j < treeDepth c e → (b :: s').length = treeDepth c e - j →
      stageConst e * ((treeNodeLen c e (j + 1) s') ^ c + treeNodeLen c e (j + 1) s' + 1) ≤
        T_hi (treeNodeLen c e j (b :: s'))) :
    ¬ InRTIME1 S (fun n => n ^ c) (fs04TreeDiagLangRP S c T_hi) := by
  rintro ⟨m, C, β, hC, hβlen, hdec⟩
  let e := pairStage (S.encode m) (C - 1)
  have hcode : stageCode e = S.encode m := stageCode_pairStage _ _
  have hconst : stageConst e = C := by
    dsimp only [e]
    rw [stageConst_pairStage]
    omega
  set K := treeDepth c e
  let path : Nat → BitWord := fun d =>
    Nat.rec (motive := fun _ => BitWord) []
      (fun r sPrev => (β (treeNodeLen c e (K - r) sPrev)).headD false :: sPrev) d
  have hpath_len : ∀ d, (path d).length = d := fun d => by
    induction d with
    | zero => rfl
    | succ r ih =>
        change ((β (treeNodeLen c e (K - r) (path r))).headD false :: path r).length = r + 1
        simp [ih]
  have hβ_eq : ∀ n, β n = [(β n).headD false] := fun n => by
    have hlen := hβlen n
    cases h : β n with
    | nil => simp [h] at hlen
    | cons b tl =>
        have htl : tl = [] := List.eq_nil_of_length_eq_zero (by simpa [h] using hlen)
        simp [htl]
  set s_leaf := path K
  have hs_leaf_len : s_leaf.length = K := hpath_len K
  set v := treeNodeLen c e 0 s_leaf
  set b₀ := (β v).headD false
  have hK1_le_base : K + 1 ≤ 2 ^ K := by
    have hlin : ∀ k, k + 1 ≤ 2 ^ k := fun k => by
      induction k with | zero => decide | succ k ih => rw [Nat.pow_succ]; omega
    exact hlin K
  have hChain : ∀ d, d ≤ K →
      fs04TreeDiagLangRP S c T_hi (treeTestWord b₀ s_leaf (treeNodeLen c e (K - d) (path d))) =
      fs04TreeDiagLangRP S c T_hi (treeTestWord b₀ s_leaf (treeNodeLen c e K [])) := by
    intro d
    induction d with
    | zero => intro _; simp [path]
    | succ r ih =>
        intro hr
        set sPrev := path r
        set mPrev := treeNodeLen c e (K - r) sPrev
        set bCur := (β mPrev).headD false
        set sCur := bCur :: sPrev
        set nCur := treeNodeLen c e (K - (r + 1)) sCur
        have hj_lt : K - (r + 1) < K := by omega
        have hj_succ : K - (r + 1) + 1 = K - r := by omega
        have hsCur_len : sCur.length = K - (K - (r + 1)) := by
          have h1 : sCur.length = r + 1 := by simp [sCur, sPrev, hpath_len]
          omega
        have hdec_cur := decodeTreeCoord_treeNodeLen hc (le_of_lt hj_lt) hsCur_len
        have hbase_le : K + 1 ≤ nCur := by
          have h1 := (treeNodeLen_in_stage_range hc (le_of_lt hj_lt) hsCur_len).1
          change 2 ^ K ≤ nCur at h1
          omega
        have hxCur_len : (treeTestWord b₀ s_leaf nCur).length = nCur :=
          treeTestWord_length (by simpa [hs_leaf_len] using hbase_le)
        have hvalid_par : ∀ x' : BitWord, x'.length = mPrev →
            HasRPPromiseAt (S.toMachine (S.decode (stageCode e))
              (fun _ => stageConst e * (mPrev ^ c + mPrev + 1))) x' [bCur] := by
          intro x' hx'
          have hprom := decidesRP_hasRPPromiseAt hdec x'
          have hprob_eq :
              accProb (S.toMachine (S.decode (stageCode e))
                (fun _ => stageConst e * (mPrev ^ c + mPrev + 1))) x' [bCur] =
              accProb (S.toMachine m (fun n => C * (n ^ c + n + 1))) x' (β x'.length) := by
            rw [hx', hβ_eq mPrev]
            exact accProb_congr (by simp [ClockedProbModel.toMachine, hconst, hx'])
              (fun _ _ => by
                simp only [ClockedProbModel.toMachine]
                rw [hcode, hconst, S.decode_encode, hx'])
          unfold HasRPPromiseAt at hprom ⊢
          rwa [hprob_eq]
        have hdec_cur' : decodeTreeCoord c nCur = some ⟨e, K - (r + 1), sCur⟩ := hdec_cur
        have hadv_true : fs04TreeDiagAdviceRP S c nCur = [true] := by
          unfold fs04TreeDiagAdviceRP
          rw [hdec_cur']
          dsimp only [sCur]
          split_ifs with hv
          · rfl
          · exfalso
            apply hv
            intro x' hx'
            have h1 := hvalid_par x' (by simpa [hj_succ, mPrev] using hx')
            simpa [hj_succ, mPrev] using h1
        have hnCur_le_mPrev : nCur ≤ mPrev := by
          have hbn := (treeNodeLen_in_band hc (le_of_lt hj_lt) hsCur_len).2
          have hlt_b := two_mul_treeLevelBase_lt_succ hc K (K - (r + 1))
          have hbm := (treeNodeLen_in_band hc (by omega : K - r ≤ K)
            (by rw [hpath_len]; omega : sPrev.length = K - (K - r))).1
          rw [hj_succ] at hlt_b
          change nCur < 2 * treeLevelBase c K (K - (r + 1)) at hbn
          change treeLevelBase c K (K - r) ≤ mPrev at hbm
          omega
        have hpad_eq := treeTestWord_pad (b₀ := b₀) (s_leaf := s_leaf)
          (by simpa [hs_leaf_len] using hbase_le) hnCur_le_mPrev
        have hTle : stageConst e * (mPrev ^ c + mPrev + 1) ≤ T_hi nCur := by
          have := hdom e (K - (r + 1)) bCur sPrev hj_lt hsCur_len
          simpa [hj_succ, mPrev, nCur] using this
        have hprob_step :
            accProb (fs04TreeDiagMachine S c T_hi) (treeTestWord b₀ s_leaf nCur) [true] =
            accProb (S.toMachine m (fun n => C * (n ^ c + n + 1)))
              (treeTestWord b₀ s_leaf mPrev) (β mPrev) := by
          have h1 :
              accProb (fs04TreeDiagMachine S c T_hi) (treeTestWord b₀ s_leaf nCur) [true] =
              accProb ⟨fun y α r => S.univProbSim (stageCode e) y α r
                (stageConst e * (mPrev ^ c + mPrev + 1)), fun _ => T_hi nCur⟩
                (treeTestWord b₀ s_leaf mPrev) [bCur] := by
            apply accProb_congr (by simp [fs04TreeDiagMachine, hxCur_len])
            intro r _
            simp only [fs04TreeDiagMachine, hxCur_len, hdec_cur', hj_succ]
            change S.univProbSim (stageCode e)
              (treeTestWord b₀ s_leaf nCur ++ List.replicate (mPrev - nCur) true) [bCur] r
              (stageConst e * (mPrev ^ c + mPrev + 1)) = _
            rw [hpad_eq]
          rw [h1]
          have huniv := univProbSim_accProb S (stageCode e)
            (fun _ => stageConst e * (mPrev ^ c + mPrev + 1)) (fun _ => T_hi nCur)
            (fun _ => hTle) (treeTestWord b₀ s_leaf mPrev) [bCur]
          rw [huniv, hβ_eq mPrev]
          have hmPrev_len : (treeTestWord b₀ s_leaf mPrev).length = mPrev :=
            treeTestWord_length (by simpa [hs_leaf_len] using le_trans hbase_le hnCur_le_mPrev)
          exact accProb_congr (by simp [ClockedProbModel.toMachine, hconst, hmPrev_len])
            (fun _ _ => by
              simp only [ClockedProbModel.toMachine]
              rw [hcode, hconst, S.decode_encode, hmPrev_len])
        have hstep_lang :
            fs04TreeDiagLangRP S c T_hi (treeTestWord b₀ s_leaf nCur) =
            fs04TreeDiagLangRP S c T_hi (treeTestWord b₀ s_leaf mPrev) := by
          change roundAccProb (fs04TreeDiagMachine S c T_hi) (treeTestWord b₀ s_leaf nCur)
            (fs04TreeDiagAdviceRP S c (treeTestWord b₀ s_leaf nCur).length) =
            fs04TreeDiagLangRP S c T_hi (treeTestWord b₀ s_leaf mPrev)
          rw [hxCur_len, hadv_true]
          have hmPrev_len : (treeTestWord b₀ s_leaf mPrev).length = mPrev :=
            treeTestWord_length (by simpa [hs_leaf_len] using le_trans hbase_le hnCur_le_mPrev)
          have hM_round := decidesRP_roundAccProb hdec (treeTestWord b₀ s_leaf mPrev)
          rw [hmPrev_len] at hM_round
          rw [← hM_round, Bool.eq_iff_iff, roundAccProb_eq_true_iff, roundAccProb_eq_true_iff]
          exact Iff.of_eq (congrArg (· ≥ 1 / 2) hprob_step)
        change fs04TreeDiagLangRP S c T_hi (treeTestWord b₀ s_leaf nCur) = _
        rw [hstep_lang]
        exact ih (by omega)
  have hLeafRoot := hChain K le_rfl
  simp only [Nat.sub_self] at hLeafRoot
  have hv_ge : K + 1 ≤ v := by
    have h1 := (treeNodeLen_in_stage_range hc (Nat.zero_le K) (by simpa using hs_leaf_len)).1
    change 2 ^ K ≤ v at h1
    omega
  have hN_ge : v ≤ treeNodeLen c e K [] := by
    have h1 := (treeNodeLen_in_stage_range hc (Nat.zero_le K) (by simpa using hs_leaf_len)).2
    have htop : treeTopLen c K = treeNodeLen c e K [] := by
      simp [treeTopLen, treeNodeLen, natOfBits, K]
    change v ≤ treeTopLen c K at h1
    omega
  have hv_len : (treeTestWord b₀ s_leaf v).length = v :=
    treeTestWord_length (by simpa [hs_leaf_len] using hv_ge)
  have hN_len : (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).length = treeNodeLen c e K [] :=
    treeTestWord_length (by simpa [hs_leaf_len] using le_trans hv_ge hN_ge)
  have hdec_root := decodeTreeCoord_treeNodeLen hc (le_refl K) (by simp : ([] : BitWord).length = K - K)
  have hRootVal :
      fs04TreeDiagLangRP S c T_hi (treeTestWord b₀ s_leaf (treeNodeLen c e K [])) =
      !(roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1))) (treeTestWord b₀ s_leaf v) [b₀]) := by
    unfold fs04TreeDiagLangRP
    have hhead : (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).headD false = b₀ := rfl
    have hdrop_take : ((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K = s_leaf := by
      simp [treeTestWord, List.take_left' hs_leaf_len]
    have htake_v : (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).take v = treeTestWord b₀ s_leaf v :=
      treeTestWord_take (by simpa [hs_leaf_len] using hv_ge) hN_ge
    have hdet :
        accProb (fs04TreeDiagMachine S c T_hi) (treeTestWord b₀ s_leaf (treeNodeLen c e K []))
          (fs04TreeDiagAdviceRP S c (treeTestWord b₀ s_leaf (treeNodeLen c e K [])).length) =
        if !(roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1)))
            (treeTestWord b₀ s_leaf v) [b₀]) then 1 else 0 := by
      apply accProb_of_deterministic
      intro r
      simp only [fs04TreeDiagMachine, hN_len, hdec_root]
      change (if K = K then
          !(roundAccProb (S.toMachine (S.decode (stageCode e))
            (fun _ => stageConst e * ((treeNodeLen c e 0
              (((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K)) ^ c +
              treeNodeLen c e 0 (((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K) + 1)))
            ((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).take
              (treeNodeLen c e 0 (((treeTestWord b₀ s_leaf (treeNodeLen c e K [])).drop 1).take K)))
            [(treeTestWord b₀ s_leaf (treeNodeLen c e K [])).headD false])
        else false) = _
      simp only [↓reduceIte, hhead, hdrop_take]
      rw [show treeNodeLen c e 0 s_leaf = v from rfl, htake_v]
      congr 1
      exact roundAccProb_congr (by simp [ClockedProbModel.toMachine, hconst, hv_len])
        (fun _ _ => by
          simp only [ClockedProbModel.toMachine]
          rw [hcode, hconst, S.decode_encode, hv_len])
    cases h : roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1)))
        (treeTestWord b₀ s_leaf v) [b₀]
    · simp only [h, Bool.not_false, ↓reduceIte] at hdet
      exact (roundAccProb_eq_true_iff _ _ _).mpr (by rw [hdet]; norm_num)
    · simp only [h, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdet
      exact (roundAccProb_eq_false_of_bpp _ _ _ (Or.inr (by rw [hdet]; norm_num))).mpr
        (by rw [hdet]; norm_num)
  have hLeafVal :
      roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1))) (treeTestWord b₀ s_leaf v) [b₀] =
      fs04TreeDiagLangRP S c T_hi (treeTestWord b₀ s_leaf v) := by
    have h1 := decidesRP_roundAccProb hdec (treeTestWord b₀ s_leaf v)
    rw [hv_len, hβ_eq v] at h1
    exact h1
  rw [hLeafRoot, hRootVal] at hLeafVal
  cases h : roundAccProb (S.toMachine m (fun n => C * (n ^ c + n + 1)))
      (treeTestWord b₀ s_leaf v) [b₀] <;>
    simp [h] at hLeafVal

/-! ## Section 3: Injective `1`-Bit-Preserving Polynomial Padding Engine (`padLen`) -/

/-- Smallest `m ≤ x` with `x ≤ m ^ k` (returning `x` if `k = 0`). -/
def ceilNthRoot (k x : Nat) : Nat :=
  match (List.range (x + 1)).find? fun m => decide (x ≤ m ^ k) with
  | some m => m
  | none => x

/-- For `k ≥ 1`, `x ≤ (ceilNthRoot k x) ^ k`. -/
theorem le_ceilNthRoot_pow {k : Nat} (hk : 1 ≤ k) (x : Nat) :
    x ≤ (ceilNthRoot k x) ^ k := by
  unfold ceilNthRoot
  cases hf : (List.range (x + 1)).find? fun m => decide (x ≤ m ^ k) with
  | some m =>
      have := List.find?_some hf
      simpa [decide_eq_true_eq] using this
  | none =>
      exact Nat.le_self_pow (by omega : k ≠ 0) x

/-- Minimality: for `k ≥ 1`, any `m` with `x ≤ m ^ k` satisfies `ceilNthRoot k x ≤ m`. -/
theorem ceilNthRoot_le_of_le_pow {k : Nat} (_hk : 1 ≤ k) {x m : Nat} (h : x ≤ m ^ k) :
    ceilNthRoot k x ≤ m := by
  unfold ceilNthRoot
  by_cases hmx : m ≤ x
  · cases hf : (List.range (x + 1)).find? fun u => decide (x ≤ u ^ k) with
    | none =>
        have := List.find?_eq_none.mp hf m (List.mem_range.mpr (Nat.lt_succ_of_le hmx))
        simp [h] at this
    | some u =>
        dsimp only
        by_contra hgt
        have hlt : m < u := by omega
        have hidx := List.find?_eq_some_iff_append.mp hf
        rcases hidx with ⟨_, pre, suf, hrange, hnot⟩
        have hm_mem : m ∈ pre := by
          have hm_in : m ∈ pre ++ u :: suf := by
            rw [← hrange]
            exact List.mem_range.mpr (Nat.lt_succ_of_le hmx)
          rcases List.mem_append.mp hm_in with hpre | hsuf
          · exact hpre
          · exfalso
            have hnodup : (List.range (x + 1)).Pairwise (· < ·) := List.pairwise_lt_range
            rw [hrange] at hnodup
            have hp := (List.pairwise_append.mp hnodup).2.1
            rcases List.mem_cons.mp hsuf with rfl | htail
            · omega
            · have := (List.pairwise_cons.mp hp).1 m htail
              omega
        have := hnot m hm_mem
        simp [h] at this
  · cases hf : (List.range (x + 1)).find? fun u => decide (x ≤ u ^ k) with
    | none =>
        dsimp only
        omega
    | some u =>
        dsimp only
        have hu := Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_of_find?_eq_some hf))
        omega

/-- Upper bound: for `k ≥ 1` and `x ≥ 1`, `(ceilNthRoot k x - 1) ^ k < x`, hence
`ceilNthRoot k x ^ k ≤ 2 ^ k * x`. -/
theorem ceilNthRoot_pow_le {k : Nat} (hk : 1 ≤ k) {x : Nat} (hx : 1 ≤ x) :
    (ceilNthRoot k x) ^ k ≤ 2 ^ k * x := by
  set m := ceilNthRoot k x
  by_cases hm1 : m ≤ 1
  · have h1 : m ^ k ≤ 1 := by
      calc m ^ k ≤ 1 ^ k := Nat.pow_le_pow_left hm1 k
      _ = 1 := Nat.one_pow k
    have h2 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    nlinarith
  · have hm_gt : 1 < m := by omega
    have hprev : (m - 1) ^ k < x := by
      by_contra hge
      have hle : x ≤ (m - 1) ^ k := by omega
      have := ceilNthRoot_le_of_le_pow hk hle
      omega
    have hm_le : m ≤ 2 * (m - 1) := by omega
    calc
      m ^ k ≤ (2 * (m - 1)) ^ k := Nat.pow_le_pow_left hm_le k
      _ = 2 ^ k * (m - 1) ^ k := Nat.mul_pow 2 (m - 1) k
      _ ≤ 2 ^ k * x := Nat.mul_le_mul_left _ (le_of_lt hprev)

/-- Monotonicity of `ceilNthRoot k`. -/
theorem ceilNthRoot_mono {k : Nat} (hk : 1 ≤ k) {x y : Nat} (hxy : x ≤ y) :
    ceilNthRoot k x ≤ ceilNthRoot k y :=
  ceilNthRoot_le_of_le_pow hk (le_trans hxy (le_ceilNthRoot_pow hk y))

/-- Strictly increasing padding length `padLen c q n` mapping length `n` to length `m > n`
with `n ^ (q + 1) ≤ m ^ (c + 1)` and `m ^ c ≤ 4 ^ c * (n ^ q + 1)` for `1 ≤ c ≤ q`. -/
def padLen (c q : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => max (padLen c q n + 1) (ceilNthRoot (c + 1) ((n + 1) ^ (q + 1)))

/-- `padLen c q` is strictly increasing (hence injective!). -/
theorem padLen_strictMono (c q : Nat) : StrictMono (padLen c q) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  simp only [padLen]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)

/-- `n < padLen c q n` for every `n`. -/
theorem lt_padLen (c q n : Nat) : n < padLen c q n := by
  induction n with
  | zero => simp [padLen]
  | succ n ih =>
      simp only [padLen]
      exact lt_of_lt_of_le (Nat.succ_lt_succ ih) (Nat.le_max_left _ _)

/-- Lower power bound: `n ^ (q + 1) ≤ (padLen c q n) ^ (c + 1)` for every `n`. -/
theorem pow_le_padLen_pow (c q n : Nat) :
    n ^ (q + 1) ≤ (padLen c q n) ^ (c + 1) := by
  cases n with
  | zero => simp [padLen]
  | succ n =>
      have h1 : ceilNthRoot (c + 1) ((n + 1) ^ (q + 1)) ≤ padLen c q (n + 1) :=
        Nat.le_max_right _ _
      exact le_trans (le_ceilNthRoot_pow (Nat.succ_pos c) _) (Nat.pow_le_pow_left h1 (c + 1))

/-- Linear upper bound on `padLen c q n` in terms of `ceilNthRoot`. -/
theorem padLen_le_ceilNthRoot_add (c q n : Nat) :
    padLen c q n ≤ ceilNthRoot (c + 1) (n ^ (q + 1)) + n + 1 := by
  induction n with
  | zero => simp [padLen]
  | succ n ih =>
      simp only [padLen]
      apply Nat.max_le.mpr
      constructor
      · have hmono : ceilNthRoot (c + 1) (n ^ (q + 1)) ≤ ceilNthRoot (c + 1) ((n + 1) ^ (q + 1)) :=
          ceilNthRoot_mono (Nat.succ_pos c) (Nat.pow_le_pow_left (Nat.le_succ n) (q + 1))
        omega
      · omega

/-- **Key Polynomial Padding Bound:** for `c ≤ q` and `1 ≤ n`,
`(padLen c q n) ^ c ≤ 8 ^ c * n ^ q`. -/
theorem padLen_pow_le {c q : Nat} (_hc : 1 ≤ c) (hcq : c ≤ q) {n : Nat} (hn : 1 ≤ n) :
    (padLen c q n) ^ c ≤ 8 ^ c * n ^ q := by
  set r := ceilNthRoot (c + 1) (n ^ (q + 1))
  have hn_le_r : n ≤ r := by
    have hpow : n ^ (c + 1) ≤ n ^ (q + 1) := Nat.pow_le_pow_right hn (by omega)
    have hle := le_ceilNthRoot_pow (Nat.succ_pos c) (n ^ (q + 1))
    exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero c)).mp (le_trans hpow hle)
  have hpad_le : padLen c q n ≤ 4 * r := by
    have := padLen_le_ceilNthRoot_add c q n
    omega
  have hr_pow : r ^ (c + 1) ≤ 2 ^ (c + 1) * n ^ (q + 1) :=
    ceilNthRoot_pow_le (Nat.succ_pos c) (Nat.one_le_pow (q + 1) n hn)
  have hrc : r ^ c ≤ 2 ^ c * n ^ q := by
    have hexp : c * (q + 1) ≤ q * (c + 1) := by nlinarith
    have h1 : (r ^ c) ^ (c + 1) ≤ (2 ^ c * n ^ q) ^ (c + 1) := by
      calc
        (r ^ c) ^ (c + 1) = (r ^ (c + 1)) ^ c := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
        _ ≤ (2 ^ (c + 1) * n ^ (q + 1)) ^ c := Nat.pow_le_pow_left hr_pow c
        _ = (2 ^ (c + 1)) ^ c * (n ^ (q + 1)) ^ c := Nat.mul_pow _ _ _
        _ = 2 ^ (c * (c + 1)) * n ^ (c * (q + 1)) := by
              rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm (c + 1) c, Nat.mul_comm (q + 1) c]
        _ ≤ 2 ^ (c * (c + 1)) * n ^ (q * (c + 1)) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hexp)
        _ = (2 ^ c * n ^ q) ^ (c + 1) := by
              rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    exact (Nat.pow_le_pow_iff_left (Nat.succ_ne_zero c)).mp h1
  calc
    (padLen c q n) ^ c ≤ (4 * r) ^ c := Nat.pow_le_pow_left hpad_le c
    _ = 4 ^ c * r ^ c := Nat.mul_pow 4 r c
    _ ≤ 4 ^ c * (2 ^ c * n ^ q) := Nat.mul_le_mul_left _ hrc
    _ = (4 * 2) ^ c * n ^ q := by rw [Nat.mul_pow]; ring
    _ = 8 ^ c * n ^ q := by norm_num

/-- Pad a word `y` of length `n` to length `padLen c q n` by appending `false :: 1^{m - n - 1}`. -/
def padWord (c q : Nat) (y : BitWord) : BitWord :=
  y ++ false :: List.replicate (padLen c q y.length - y.length - 1) true

/-- Length of `padWord c q y` equals `padLen c q y.length`. -/
@[simp] theorem padWord_length (c q : Nat) (y : BitWord) :
    (padWord c q y).length = padLen c q y.length := by
  have hlt := lt_padLen c q y.length
  simp [padWord]
  omega

/-- Invert `padLen c q` on length `m`: returns `some n` iff `m = padLen c q n`. -/
def unpadLen (c q m : Nat) : Option Nat :=
  (List.range m).find? fun n => decide (padLen c q n = m)

/-- Exact round-trip for `unpadLen`. -/
theorem unpadLen_padLen (c q n : Nat) :
    unpadLen c q (padLen c q n) = some n := by
  unfold unpadLen
  have hmem : n ∈ List.range (padLen c q n) := List.mem_range.mpr (lt_padLen c q n)
  cases hf : (List.range (padLen c q n)).find? fun k => decide (padLen c q k = padLen c q n) with
  | none =>
      have := List.find?_eq_none.mp hf n hmem
      simp at this
  | some k =>
      have hsat := List.find?_some hf
      simp only [decide_eq_true_eq] at hsat
      rw [(padLen_strictMono c q).injective hsat]

/-- Unpad a word `x` back into `some y` iff `x = padWord c q y`. -/
def unpadWord (c q : Nat) (x : BitWord) : Option BitWord :=
  match unpadLen c q x.length with
  | none => none
  | some n =>
      let y := x.take n
      if decide (x = padWord c q y) then some y else none

/-- Exact round-trip for `unpadWord (padWord c q y) = some y`. -/
theorem unpadWord_padWord (c q : Nat) (y : BitWord) :
    unpadWord c q (padWord c q y) = some y := by
  unfold unpadWord
  rw [padWord_length, unpadLen_padLen]
  dsimp only
  have htake : (padWord c q y).take y.length = y := by
    simp [padWord]
  rw [htake]
  simp

/-- Soundness of `unpadWord`: if `unpadWord c q x = some y`, then `x = padWord c q y`. -/
theorem unpadWord_eq_some_iff (c q : Nat) (x y : BitWord) :
    unpadWord c q x = some y ↔ x = padWord c q y := by
  constructor
  · intro h
    unfold unpadWord at h
    cases hu : unpadLen c q x.length with
    | none => simp [hu] at h
    | some n =>
        rw [hu] at h
        dsimp only at h
        split_ifs at h with heq
        · cases h
          exact of_decide_eq_true heq
  · rintro rfl
    exact unpadWord_padWord c q y

end PNP.FS04DelayedDiagonalizationCore
