/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResXorStiflingBoundedDepthLB
import PNP.RangeAvoidanceAndResXorAtlas
import PNP.BinaryMachine
import PNP.PigeonholeTreeResolution

/-!
# Clean-Room Clocked `k`-SAT, `ClockedSETH`, & Bounded-Depth `Res(⊕)` Soundness Repair

This module delivers a clean-room additive soundness repair for the unclocked `k`-SAT and
`SETH` formulation in `PNP.ResXorStiflingBoundedDepthLB` and `PNP.RangeAvoidanceAndResXorAtlas`,
without modifying any existing repository module:

1. **Constructive Refutation of the Unclocked `Res(⊕)` `SETH` Hypothesis (`Section 1`):**
   - `ResXorStiflingBoundedDepthLB.KSATAlgo k` decouples `decideSat : ∀ {n}, CNF n → Bool` from
     `timeBound : Nat → Nat` with no concrete computational model.
   - `bruteForceKSAT k` exhaustively evaluates `allF2Vecs n` while declaring `timeBound := fun _ => 0`,
     yielding constructive proofs of `resxor_unclocked_seth_is_false : ¬ ResXorStiflingBoundedDepthLB.SETH`
     and trivial inhabitation `resxor_unclocked_compiler_trivial` (`coeff := 0, deg := 0`).
   - Consequently, the unclocked `SETH → 2^{(1-ε)n}` lower-bound implications in
     `PNP.ResXorStiflingBoundedDepthLB` and `PNP.RangeAvoidanceAndResXorAtlas` carry a `False`
     antecedent.

2. **Genuine `BinaryMachine`-Clocked `k`-SAT, Prefix-Horizon Indistinguishability, & `2`-SAT Criterion (`Section 2`):**
   - Reuses the repository's canonical prefix-free CNF word encoding
     `encodeCNFWord cnf := SATCertificate.encodeFormula (CNF.toFormula cnf)` from
     `PNP.PigeonholeTreeResolution`, whose `SATCertificate.unary n` prefix has length `n + 1`.
   - Defines `ClockedKSATAlgo k` on concrete `BinaryMachine.Program` with a **strictly multiplicative**
     budget `t ≤ A.timeBound n * (cnf.length + n + 1) ^ A.overheadDeg` (eliminating additive
     overhead terms that would still permit `A.timeBound := fun _ => 0`).
   - Proves the `BinaryMachine` prefix-horizon theorem `binaryMachine_prefix_indistinguishable`
     and derives `clockedKSAT_cannot_run_in_zero_steps` plus `clockedKSAT_timeBound_pos`
     (`1 ≤ A.timeBound n` for all `1 ≤ k, 1 ≤ n`, in particular `A.timeBound 1 ≠ 0`).
   - Defines `ClockedSETH` explicitly with `∃ k ≥ 3` (because `2`-SAT is polynomial-time decidable,
     substantiated constructively via `solve2SAT` and `krom_2sat_implication_criterion`),
     defines `ClockedBoundedDepthResXorSearchCompiler k d`, proves `1 ≤ comp.coeff` for `1 ≤ k, 1 ≤ d`,
     and witnesses non-vacuity on `0`-CNFs via the concrete 3-state machine `zeroSATProg`.

3. **Repaired `ClockedSETH → 2^{(1-ε)n}` Bounded-Depth `Res(⊕)` Transfer Bridge (`Section 3`):**
   - Re-establishes `clocked_ei25_seth_implies_bounded_depth_resxor_exp_lb` (`3 ≤ k`) on
     `ClockedSETH` and `ClockedBoundedDepthResXorSearchCompiler k d` with no `False` hypothesis.
   - Integrates `BinaryDepthResXorProof` → `LayeredResXorProof` embedding, verified unconditional
     `Maj₅` `2`-stifling (`maj5_two_stifle`), `Maj₃` contrast (`maj3_not_two_stifle`),
     `f2_two_pivot_stifling_solution`, `ai25_regularResXor_stifling_exp_lb`,
     `binary_depth_resxor_pebMaj3_lb`, and `dagResXor_p_simulates_dagRes` /
     `f2_inconsistent_linear_dagResXor_linear`.

## References & Honest Scope

- R. Impagliazzo and R. Paturi, *On the Complexity of k-SAT*, *J. Comput. Syst. Sci.*
  **62**(2):367–375 (2001), `https://doi.org/10.1006/jcss.2000.1727`.
- D. Alekseev and D. Itsykson, *Lifting to Bounded-Width / Regular Res(⊕) via Maj₅ 2-Stifling*,
  *STOC 2025*, `https://doi.org/10.1145/3717823.3718150` (`ECCC TR24-128`).
- K. Efremenko and D. Itsykson, *Exponential Lower Bounds for Bounded-Depth Res(⊕) Under SETH*,
  *CCC 2025*, `https://doi.org/10.4230/LIPIcs.CCC.2025.8` (`ECCC TR25-188`).
- `ClockedSETH` and `ClockedBoundedDepthResXorSearchCompiler` are explicit conditional complexity
  hypotheses; no unconditional super-polynomial proof-complexity separation for `Res(⊕)` or
  unrelativized `P ≠ NP` is claimed. Moreover, because `LayeredResXorProof.layer_step` uses
  semantic entailment over `𝔽₂`, `ClockedBoundedDepthResXorSearchCompiler` is noted as a semantic
  compiler abstraction (for which `comp.coeff = 0` is already constructively impossible at `1 ≤ d`).
-/

set_option autoImplicit false

namespace PNP.ClockedResXorSETHRepairCore

open PNP.PigeonholeTreeResolution
open PNP.SATCertificate
open PNP.ClockedSearch
open PNP.DAGResolutionWidthSize
open PNP.BussFregePHP
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ResXorLinearAlgebraCore
open PNP.TreeResXorAndAtlas
open PNP.ResXorStiflingBoundedDepthLB
open PNP.RangeAvoidanceAndResXorAtlas

/-! ## Section 1: Constructive Refutation of the Unclocked `Res(⊕)` `SETH` Formulation -/

-- Internal membership proof for `allF2Vecs n` avoiding private-visibility duplicates upstream.
private theorem mem_allF2Vecs_core {n : Nat} (a : F2Vec n) : a ∈ allF2Vecs n := by
  dsimp only [allF2Vecs]
  have haux : ∀ (k : Nat) (f : Fin k → Bool),
      f ∈ PNP.TreeCPDensityCore.allFinFuns k [false, true] := by
    intro k
    induction k with
    | zero =>
        intro f
        have hfun : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
        rw [hfun]
        exact List.mem_cons_self
    | succ k ih =>
        intro f
        dsimp only [PNP.TreeCPDensityCore.allFinFuns]
        refine List.mem_flatMap.mpr ⟨f 0, by cases f 0 <;> decide,
          List.mem_map.mpr ⟨fun i => f i.succ, ih _, ?_⟩⟩
        funext i
        cases i using Fin.cases <;> rfl
  exact haux n a

/-- Constructive brute-force counterexample inhabiting `ResXorStiflingBoundedDepthLB.KSATAlgo k`
with `decideSat := fun cnf => (allF2Vecs n).any (fun a => cnf.eval a)` and declared
`timeBound := fun _ => 0`, exploiting the lack of any machine-clock constraint. -/
def bruteForceKSAT (k : Nat) : ResXorStiflingBoundedDepthLB.KSATAlgo k where
  decideSat := fun {n} (cnf : CNF n) => (allF2Vecs n).any (fun a => cnf.eval a)
  timeBound := fun _ => 0
  correct := by
    intro n cnf _
    simp only [List.any_eq_true]
    exact ⟨fun ⟨a, _, ha⟩ => ⟨a, ha⟩, fun ⟨a, ha⟩ => ⟨a, mem_allF2Vecs_core a, ha⟩⟩

/-- `bruteForceKSAT k` declares identically zero `timeBound n = 0` for all `n`. -/
@[simp] theorem bruteForceKSAT_timeBound_zero (k n : Nat) :
    (bruteForceKSAT k).timeBound n = 0 := rfl

/-- For every saving `(num, den)` with `0 < num < den`, every clause width `k`, and every constant
`C`, `bruteForceKSAT k` violates the inequality required by `ResXorStiflingBoundedDepthLB.SETH`. -/
theorem bruteForceKSAT_refutes_seth_bound (num den : Nat) (hnum : 0 < num) (hnd : num < den)
    (k C n : Nat) :
    ¬ (C * 2 ^ ((den - num) * n) < ((bruteForceKSAT k).timeBound n) ^ den) := by
  have hden_pos : 0 < den := Nat.lt_trans hnum hnd
  rw [bruteForceKSAT_timeBound_zero, Nat.zero_pow hden_pos]
  exact Nat.not_lt_zero _

/-- **Constructive Refutation (`resxor_unclocked_seth_is_false`):**
The unclocked `ResXorStiflingBoundedDepthLB.SETH` predicate is unconditionally `False`, witnessed by
instantiating `(num = 1, den = 2)`, `A := bruteForceKSAT k`, and `C := 1`. -/
theorem resxor_unclocked_seth_is_false : ¬ ResXorStiflingBoundedDepthLB.SETH := by
  intro hSETH
  obtain ⟨k, hk⟩ := hSETH 1 2 (by decide) (by decide)
  obtain ⟨n, hn⟩ := hk (bruteForceKSAT k) 1
  exact bruteForceKSAT_refutes_seth_bound 1 2 (by decide) (by decide) k 1 n hn

/-- **Trivial Unclocked Compiler Inhabitation (`resxor_unclocked_compiler_trivial`):**
The unclocked `ResXorStiflingBoundedDepthLB.BoundedDepthResXorSearchCompiler k d` structure is
unconditionally inhabited with `coeff := 0` and `deg := 0` by ignoring `S` and returning
`bruteForceKSAT k`. -/
def resxor_unclocked_compiler_trivial (k d : Nat) :
    ResXorStiflingBoundedDepthLB.BoundedDepthResXorSearchCompiler k d where
  coeff := 0
  deg := 0
  compile := fun _ _ => ⟨bruteForceKSAT k, fun _ => Nat.zero_le _⟩

/-- Every instance of `resxor_unclocked_compiler_trivial k d` compiles any size bound `S` to an
algorithm with identically zero `timeBound`. -/
theorem resxor_unclocked_compiler_zero_time (k d : Nat) (S : Nat → Nat)
    (hS : ∀ {n : Nat} (cnf : CNF n), IsKCNF k n cnf → cnf.Unsatisfiable →
      ∃ π : LayeredResXorProof cnf d, π.size ≤ S n) :
    ∃ A : ResXorStiflingBoundedDepthLB.KSATAlgo k, ∀ n : Nat, A.timeBound n = 0 := by
  obtain ⟨A, hA⟩ := (resxor_unclocked_compiler_trivial k d).compile S hS
  refine ⟨A, fun n => ?_⟩
  have hle := hA n
  simp only [resxor_unclocked_compiler_trivial, Nat.zero_mul] at hle
  omega

/-- Summary confirming that the unclocked `SETH` antecedent of all exported lower-bound theorems
in `PNP.ResXorStiflingBoundedDepthLB` and `PNP.RangeAvoidanceAndResXorAtlas` is `False`, while
`BoundedDepthResXorSearchCompiler k d` is unconditionally inhabited. -/
theorem resxor_unclocked_seth_collapse_summary :
    (¬ ResXorStiflingBoundedDepthLB.SETH) ∧
    (∀ k d : Nat, Nonempty (ResXorStiflingBoundedDepthLB.BoundedDepthResXorSearchCompiler k d)) ∧
    (∀ k : Nat, ∀ {n : Nat} (cnf : CNF n), IsKCNF k n cnf →
      ((bruteForceKSAT k).decideSat cnf = true ↔ ∃ a : F2Vec n, cnf.eval a = true) ∧
      (bruteForceKSAT k).timeBound n = 0) :=
  ⟨resxor_unclocked_seth_is_false,
   fun k d => ⟨resxor_unclocked_compiler_trivial k d⟩,
   fun k {_} cnf hcnf => ⟨(bruteForceKSAT k).correct cnf hcnf, rfl⟩⟩

/-! ## Section 2: Genuine `BinaryMachine`-Clocked `k`-SAT, Anti-Collapse, & `2`-SAT Criterion -/

/-- Canonical self-delimiting binary word encoding of `cnf : CNF n`, reusing
`SATCertificate.encodeFormula (CNF.toFormula cnf)` whose leading `unary n` prefix has length
`n + 1`. -/
def encodeCNFWord {n : Nat} (cnf : CNF n) : BinaryMachine.Word :=
  SATCertificate.encodeFormula (CNF.toFormula cnf)

/-- Definitional unfolding of `encodeCNFWord cnf` into `unary n ++ encodeBody (CNF.toFormula cnf)`. -/
theorem encodeCNFWord_eq_unary_append {n : Nat} (cnf : CNF n) :
    encodeCNFWord cnf = SATCertificate.unary n ++ SATCertificate.encodeBody (CNF.toFormula cnf) :=
  rfl

/-- Every encoded CNF word `encodeCNFWord cnf` has bit-length at least `n + 3`. -/
theorem encodeCNFWord_length_ge {n : Nat} (cnf : CNF n) :
    n + 3 ≤ (encodeCNFWord cnf).length := by
  rw [encodeCNFWord_eq_unary_append, List.length_append, SATCertificate.unary_length]
  have hb := SATCertificate.encodeBody_length_ge_two (CNF.toFormula cnf)
  omega

/-- The canonical formula decoder `SATCertificate.decodeFormula` recovers `⟨n, CNF.toFormula cnf⟩`
from `encodeCNFWord cnf` constructively. -/
theorem encodeCNFWord_decode {n : Nat} (cnf : CNF n) :
    SATCertificate.decodeFormula (encodeCNFWord cnf) = some ⟨n, CNF.toFormula cnf⟩ :=
  decodeFormula_encodeFormula_cf (CNF.toFormula cnf)

/-- `SATCertificate.satWord` accepts `encodeCNFWord cnf` iff `cnf` has a satisfying assignment. -/
theorem encodeCNFWord_satWord_iff {n : Nat} (cnf : CNF n) :
    SATCertificate.satWord (encodeCNFWord cnf) = true ↔ ∃ a : F2Vec n, cnf.eval a = true := by
  rw [encodeCNFWord, satWord_encodeFormula_cf, FiniteSearch.sat_iff_satisfiable]
  constructor
  · rintro ⟨a, ha⟩
    rw [CNF.eval_toFormula] at ha
    exact ⟨a, ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a, by rw [CNF.eval_toFormula]; exact ha⟩

/-- The first `n + 1` bits of `encodeCNFWord cnf` depend solely on `n`, matching
`SATCertificate.unary n` verbatim. -/
theorem encodeCNFWord_prefix_take {n : Nat} (cnf : CNF n) :
    (encodeCNFWord cnf).take (n + 1) = SATCertificate.unary n := by
  rw [encodeCNFWord_eq_unary_append]
  have hlen : (SATCertificate.unary n).length = n + 1 := SATCertificate.unary_length n
  rw [List.take_append_of_le_length (by omega), ← hlen, List.take_length]

-- Tape prefix agreement: identical state, left tape, head cell, and first `m` right-tape cells.
private def ConfigPrefixEq (m : Nat) (c₁ c₂ : BinaryMachine.Config) : Prop :=
  c₁.1 = c₂.1 ∧ c₁.2.1 = c₂.2.1 ∧ c₁.2.2.1 = c₂.2.2.1 ∧ c₁.2.2.2.take m = c₂.2.2.2.take m

private theorem configPrefixEq_mono {m₁ m₂ : Nat} (hle : m₁ ≤ m₂)
    {c₁ c₂ : BinaryMachine.Config} (h : ConfigPrefixEq m₂ c₁ c₂) :
    ConfigPrefixEq m₁ c₁ c₂ := by
  rcases h with ⟨hq, hl, hh, hr⟩
  refine ⟨hq, hl, hh, ?_⟩
  have htk := congrArg (List.take m₁) hr
  rw [List.take_take, List.take_take, Nat.min_eq_left hle] at htk
  exact htk

private theorem list_head?_eq_of_take_eq {α : Type} {xs ys : List α} {m : Nat} (hm : 1 ≤ m)
    (htk : xs.take m = ys.take m) : xs.head? = ys.head? := by
  cases xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys' =>
          cases m with
          | zero => omega
          | succ m' => simp only [List.take_nil, List.take_succ_cons] at htk; cases htk
  | cons x xs' =>
      cases ys with
      | nil =>
          cases m with
          | zero => omega
          | succ m' => simp only [List.take_succ_cons, List.take_nil] at htk; cases htk
      | cons y ys' =>
          cases m with
          | zero => omega
          | succ m' =>
              simp only [List.take_succ_cons, List.cons.injEq] at htk
              simp only [List.head?_cons, htk.1]

private theorem list_tail_take_eq_of_take_eq {α : Type} {xs ys : List α} {m : Nat} (hm : 1 ≤ m)
    (htk : xs.take m = ys.take m) : xs.tail.take (m - 1) = ys.tail.take (m - 1) := by
  cases xs with
  | nil =>
      cases ys with
      | nil => rfl
      | cons y ys' =>
          cases m with
          | zero => omega
          | succ m' => simp only [List.take_nil, List.take_succ_cons] at htk; cases htk
  | cons x xs' =>
      cases ys with
      | nil =>
          cases m with
          | zero => omega
          | succ m' => simp only [List.take_succ_cons, List.take_nil] at htk; cases htk
      | cons y ys' =>
          cases m with
          | zero => omega
          | succ m' =>
              simp only [List.take_succ_cons, List.cons.injEq] at htk
              simpa only [List.tail_cons, Nat.add_sub_cancel] using htk.2

private theorem action_prefixEq (op : Nat) {m : Nat} (hm : 1 ≤ m)
    {t₁ t₂ : BinaryMachine.TapeData}
    (hl : t₁.1 = t₂.1) (hh : t₁.2.1 = t₂.2.1) (hr : t₁.2.2.take m = t₂.2.2.take m) :
    match BinaryMachine.action op t₁, BinaryMachine.action op t₂ with
    | none, none => True
    | some u₁, some u₂ =>
        u₁.1 = u₂.1 ∧ u₁.2.1 = u₂.2.1 ∧ u₁.2.2.take (m - 1) = u₂.2.2.take (m - 1)
    | _, _ => False := by
  dsimp only [BinaryMachine.action]
  by_cases h1 : op = 1
  · simp only [h1, ↓reduceIte, BinaryMachine.left, hl, hh, true_and]
    cases k : m - 1 with
    | zero => rfl
    | succ k' =>
        simp only [List.take_succ_cons, List.cons.injEq, true_and]
        have hle : k' ≤ m := by omega
        have ht := congrArg (List.take k') hr
        rwa [List.take_take, List.take_take, Nat.min_eq_left hle] at ht
  · by_cases h2 : op = 2
    · simp only [h2, ↓reduceIte, BinaryMachine.right, hl, hh]
      exact ⟨rfl, congrArg (fun o => o.getD none) (list_head?_eq_of_take_eq hm hr),
        list_tail_take_eq_of_take_eq hm hr⟩
    · by_cases h3 : op = 3
      · simp only [h3, ↓reduceIte, BinaryMachine.write, hl]
        refine ⟨rfl, rfl, ?_⟩
        have hle : m - 1 ≤ m := by omega
        have ht := congrArg (List.take (m - 1)) hr
        rwa [List.take_take, List.take_take, Nat.min_eq_left hle] at ht
      · by_cases h4 : op = 4
        · simp only [h4, ↓reduceIte, BinaryMachine.write, hl]
          refine ⟨rfl, rfl, ?_⟩
          have hle : m - 1 ≤ m := by omega
          have ht := congrArg (List.take (m - 1)) hr
          rwa [List.take_take, List.take_take, Nat.min_eq_left hle] at ht
        · by_cases h5 : op = 5
          · simp only [h5, ↓reduceIte, BinaryMachine.write, hl]
            refine ⟨rfl, rfl, ?_⟩
            have hle : m - 1 ≤ m := by omega
            have ht := congrArg (List.take (m - 1)) hr
            rwa [List.take_take, List.take_take, Nat.min_eq_left hle] at ht
          · simp only [h1, h2, h3, h4, h5, ↓reduceIte]

private theorem tick_prefixEq (p : BinaryMachine.Program) {m : Nat} (hm : 1 ≤ m)
    {s₁ s₂ : BinaryMachine.Config × Nat} (hc : ConfigPrefixEq m s₁.1 s₂.1) :
    ConfigPrefixEq (m - 1) (BinaryMachine.tick p s₁).1 (BinaryMachine.tick p s₂).1 := by
  rcases s₁ with ⟨c₁, k₁⟩
  rcases s₂ with ⟨c₂, k₂⟩
  rcases hc with ⟨hq, hl, hh, hr⟩
  dsimp only [BinaryMachine.tick, BinaryMachine.step]
  have hlook : BinaryMachine.lookup p c₁.1 c₁.2.2.1 = BinaryMachine.lookup p c₂.1 c₂.2.2.1 := by
    rw [hq, hh]
  rw [hlook]
  cases hlu : BinaryMachine.lookup p c₂.1 c₂.2.2.1 with
  | none =>
      exact configPrefixEq_mono (Nat.sub_le m 1) ⟨hq, hl, hh, hr⟩
  | some ins =>
      dsimp only [Option.bind]
      by_cases hlen : ins.1 < p.length
      · simp only [hlen, ↓reduceIte]
        have hact := action_prefixEq ins.2 hm hl hh hr
        cases ha1 : BinaryMachine.action ins.2 c₁.2 <;>
          cases ha2 : BinaryMachine.action ins.2 c₂.2
        · exact configPrefixEq_mono (Nat.sub_le m 1) ⟨hq, hl, hh, hr⟩
        · rw [ha1, ha2] at hact; exact False.elim hact
        · rw [ha1, ha2] at hact; exact False.elim hact
        · rw [ha1, ha2] at hact
          exact ⟨rfl, hact.1, hact.2.1, hact.2.2⟩
      · simp only [hlen, ↓reduceIte]
        exact configPrefixEq_mono (Nat.sub_le m 1) ⟨hq, hl, hh, hr⟩

private theorem boundedRun_prefixEq (p : BinaryMachine.Program) :
    ∀ (t m : Nat), t ≤ m → ∀ {c₁ c₂ : BinaryMachine.Config},
      ConfigPrefixEq m c₁ c₂ →
      ConfigPrefixEq (m - t) (BinaryMachine.boundedRun p t c₁).1 (BinaryMachine.boundedRun p t c₂).1
  | 0, m, _, c₁, c₂, hc => by
      change ConfigPrefixEq (m - 0) c₁ c₂
      rwa [Nat.sub_zero]
  | t + 1, m, ht, c₁, c₂, hc => by
      have ih := boundedRun_prefixEq p t m (by omega) hc
      rw [BinaryMachine.boundedRun_succ, BinaryMachine.boundedRun_succ]
      have hm1 : 1 ≤ m - t := by omega
      have htick := tick_prefixEq p hm1 ih
      have hsub : m - t - 1 = m - (t + 1) := by omega
      rwa [hsub] at htick

/-- **`BinaryMachine` Prefix-Horizon Indistinguishability (`binaryMachine_prefix_indistinguishable`):**
No `BinaryMachine.Program p` running for `t` steps with `t + 1 ≤ u.length` can distinguish
`u ++ b₁` from `u ++ b₂`, regardless of the suffixes `b₁, b₂`. -/
theorem binaryMachine_prefix_indistinguishable (p : BinaryMachine.Program)
    (u b₁ b₂ : BinaryMachine.Word) (hu : 0 < u.length) (t : Nat) (ht : t + 1 ≤ u.length) :
    BinaryMachine.evaluate p (u ++ b₁) t = BinaryMachine.evaluate p (u ++ b₂) t := by
  cases u with
  | nil => simp at hu
  | cons x u' =>
      have hinit : ConfigPrefixEq u'.length
          (BinaryMachine.initial ((x :: u') ++ b₁))
          (BinaryMachine.initial ((x :: u') ++ b₂)) := by
        simp only [ConfigPrefixEq, BinaryMachine.initial, List.cons_append, List.map_cons,
          List.head?_cons, Option.getD_some, List.tail_cons, List.map_append, true_and]
        have hlen : (u'.map some).length = u'.length := List.length_map _
        rw [List.take_append_of_le_length (by omega), List.take_append_of_le_length (by omega)]
      have hrun := boundedRun_prefixEq p t u'.length (by simp only [List.length_cons] at ht; omega)
        hinit
      rcases hrun with ⟨hq, _, hh, _⟩
      dsimp only [BinaryMachine.evaluate, BinaryMachine.haltOutput]
      rw [hq, hh]

/-- **CNF Prefix-Horizon Indistinguishability (`evaluate_encodeCNFWord_prefix_blind`):**
Because `encodeCNFWord cnf` begins with `unary n` of length `n + 1`, no `BinaryMachine.Program p`
can distinguish any two `n`-variable CNFs `cnf₁, cnf₂ : CNF n` within `t ≤ n` transitions. -/
theorem evaluate_encodeCNFWord_prefix_blind (p : BinaryMachine.Program) (n t : Nat) (ht : t ≤ n)
    (cnf₁ cnf₂ : CNF n) :
    BinaryMachine.evaluate p (encodeCNFWord cnf₁) t =
      BinaryMachine.evaluate p (encodeCNFWord cnf₂) t := by
  rw [encodeCNFWord_eq_unary_append, encodeCNFWord_eq_unary_append]
  refine binaryMachine_prefix_indistinguishable p (SATCertificate.unary n) _ _ ?_ t ?_
  · rw [SATCertificate.unary_length]; omega
  · rw [SATCertificate.unary_length]; omega

/-- **Genuinely Clocked `BinaryMachine` `k`-SAT Algorithm (`ClockedKSATAlgo k`):**
Pairs a concrete transition table `prog : BinaryMachine.Program` with a variable-indexed worst-case
time bound `timeBound : Nat → Nat` and polynomial-overhead exponent `overheadDeg : Nat`, enforcing
the **strictly multiplicative** step budget `t ≤ timeBound n * (cnf.length + n + 1) ^ overheadDeg`
on `encodeCNFWord cnf`. Setting `timeBound n = 0` immediately collapses the allowed transition
budget to `t = 0`. -/
structure ClockedKSATAlgo (k : Nat) where
  -- Concrete `BinaryMachine` transition table implementing the `k`-SAT decider.
  prog : BinaryMachine.Program
  -- Worst-case algorithm time bound parameterized by variable count `n`.
  timeBound : Nat → Nat
  -- Polynomial-overhead exponent absorbing CNF-word parsing and tape-traversal overhead.
  overheadDeg : Nat
  -- Clocked soundness and completeness on every `k`-CNF `cnf : CNF n`.
  spec : ∀ {n : Nat} (cnf : CNF n), IsKCNF k n cnf →
    ∃ t ≤ timeBound n * (cnf.length + n + 1) ^ overheadDeg,
      ∃ b : Bool, BinaryMachine.evaluate prog (encodeCNFWord cnf) t = some b ∧
        (b = true ↔ ∃ a : F2Vec n, cnf.eval a = true)

/-- Evaluating `A.prog` at the full step budget `A.timeBound n * (cnf.length + n + 1) ^ A.overheadDeg`
directly returns the Boolean SAT answer on every `k`-CNF. -/
theorem clockedKSAT_evaluate_budget {k : Nat} (A : ClockedKSATAlgo k) {n : Nat}
    (cnf : CNF n) (hk : IsKCNF k n cnf) :
    ∃ b : Bool,
      BinaryMachine.evaluate A.prog (encodeCNFWord cnf)
        (A.timeBound n * (cnf.length + n + 1) ^ A.overheadDeg) = some b ∧
      (b = true ↔ ∃ a : F2Vec n, cnf.eval a = true) := by
  obtain ⟨t, hle, b, hev, hsat⟩ := A.spec cnf hk
  obtain ⟨t', ht', final, hex, hhalt⟩ := (BinaryMachine.evaluate_spec _ _ _ _).mp hev
  exact ⟨b, (BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨t', Nat.le_trans ht' hle, final, hex, hhalt⟩,
    hsat⟩

/-- Monotonicity of `ClockedKSATAlgo` in clause width: any decider for `k₂`-CNFs also decides
`k₁`-CNFs when `k₁ ≤ k₂`. -/
def clockedKSAT_isKCNF_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (A : ClockedKSATAlgo k₂) :
    ClockedKSATAlgo k₁ where
  prog := A.prog
  timeBound := A.timeBound
  overheadDeg := A.overheadDeg
  spec := fun cnf hcnf => A.spec cnf fun C hC => Nat.le_trans (hcnf C hC) hle

/-- Canonical satisfiable 1-CNF on `n` variables (`[[x₀]]` when `1 ≤ n`, or `[]` when `n = 0`). -/
def canonicalSatUnitCNF (n : Nat) : CNF n :=
  match n with
  | 0 => []
  | _ + 1 => [[⟨⟨0, Nat.zero_lt_succ _⟩, true⟩]]

/-- Canonical unsatisfiable 1-CNF on `n` variables (`[[x₀], [¬x₀]]` when `1 ≤ n`, or `[[]]` when
`n = 0`). -/
def canonicalUnsatUnitCNF (n : Nat) : CNF n :=
  match n with
  | 0 => [[]]
  | _ + 1 => [[⟨⟨0, Nat.zero_lt_succ _⟩, true⟩], [⟨⟨0, Nat.zero_lt_succ _⟩, false⟩]]

/-- `canonicalSatUnitCNF n` is a `k`-CNF for every `1 ≤ k` and is satisfiable. -/
theorem canonicalSatUnitCNF_props {k n : Nat} (hk : 1 ≤ k) :
    IsKCNF k n (canonicalSatUnitCNF n) ∧ ∃ a : F2Vec n, (canonicalSatUnitCNF n).eval a = true := by
  cases n with
  | zero =>
      refine ⟨fun _ h => (by cases h), ⟨fun i => Fin.elim0 i, rfl⟩⟩
  | succ m =>
      refine ⟨?_, ⟨fun _ => true, by simp [canonicalSatUnitCNF, CNF.eval, Clause.eval, Lit.eval]⟩⟩
      intro C hC
      simp only [canonicalSatUnitCNF, List.mem_cons, List.not_mem_nil, or_false] at hC
      subst hC
      simpa using hk

/-- `canonicalUnsatUnitCNF n` is a `k`-CNF for every `1 ≤ k` and is unsatisfiable. -/
theorem canonicalUnsatUnitCNF_props {k n : Nat} (hk : 1 ≤ k) :
    IsKCNF k n (canonicalUnsatUnitCNF n) ∧ (canonicalUnsatUnitCNF n).Unsatisfiable := by
  cases n with
  | zero =>
      refine ⟨?_, fun _ => rfl⟩
      intro C hC
      simp only [canonicalUnsatUnitCNF, List.mem_cons, List.not_mem_nil, or_false] at hC
      subst hC
      exact Nat.zero_le _
  | succ m =>
      refine ⟨?_, fun a => ?_⟩
      · intro C hC
        simp only [canonicalUnsatUnitCNF, List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl <;> simpa using hk
      · dsimp only [canonicalUnsatUnitCNF, CNF.eval, Clause.eval, Lit.eval]
        cases a ⟨0, Nat.zero_lt_succ m⟩ <;> simp

/-- **Zero-Step & Prefix-Horizon Anti-Collapse (`clockedKSAT_cannot_run_in_le_n_steps`):**
No `BinaryMachine.Program p` can correctly decide both `canonicalSatUnitCNF n` and
`canonicalUnsatUnitCNF n` within `t ≤ n` transitions. -/
theorem clockedKSAT_cannot_run_in_le_n_steps (p : BinaryMachine.Program) (n t₁ t₂ : Nat)
    (ht₁ : t₁ ≤ n) (ht₂ : t₂ ≤ n) :
    ¬ ((BinaryMachine.evaluate p (encodeCNFWord (canonicalSatUnitCNF n)) t₁ = some true) ∧
       (BinaryMachine.evaluate p (encodeCNFWord (canonicalUnsatUnitCNF n)) t₂ = some false)) := by
  rintro ⟨h1, h2⟩
  have hn1 : BinaryMachine.evaluate p (encodeCNFWord (canonicalSatUnitCNF n)) n = some true := by
    obtain ⟨u, hu, fin, hex, hhalt⟩ := (BinaryMachine.evaluate_spec _ _ _ _).mp h1
    exact (BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨u, Nat.le_trans hu ht₁, fin, hex, hhalt⟩
  have hn2 : BinaryMachine.evaluate p (encodeCNFWord (canonicalUnsatUnitCNF n)) n = some false := by
    obtain ⟨u, hu, fin, hex, hhalt⟩ := (BinaryMachine.evaluate_spec _ _ _ _).mp h2
    exact (BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨u, Nat.le_trans hu ht₂, fin, hex, hhalt⟩
  have hblind := evaluate_encodeCNFWord_prefix_blind p n n (Nat.le_refl n)
    (canonicalSatUnitCNF n) (canonicalUnsatUnitCNF n)
  rw [hn1, hn2] at hblind
  cases hblind

/-- **Anti-Collapse Sanity Theorem (`clockedKSAT_cannot_run_in_zero_steps`):**
No `BinaryMachine.Program` (and in particular no `ClockedKSATAlgo k` for `1 ≤ k`) can decide
the `n = 1` CNFs `[[x₀]]` vs `[[x₀], [¬x₀]]` within `t = 0` steps. -/
theorem clockedKSAT_cannot_run_in_zero_steps {k : Nat} (hk : 1 ≤ k) (A : ClockedKSATAlgo k) :
    ¬ (∃ (b₁ b₂ : Bool),
        BinaryMachine.evaluate A.prog (encodeCNFWord (canonicalSatUnitCNF 1)) 0 = some b₁ ∧
        (b₁ = true ↔ ∃ a : F2Vec 1, (canonicalSatUnitCNF 1).eval a = true) ∧
        BinaryMachine.evaluate A.prog (encodeCNFWord (canonicalUnsatUnitCNF 1)) 0 = some b₂ ∧
        (b₂ = true ↔ ∃ a : F2Vec 1, (canonicalUnsatUnitCNF 1).eval a = true)) := by
  rintro ⟨b₁, b₂, h1, hs1, h2, hs2⟩
  have hb1 : b₁ = true := hs1.mpr (canonicalSatUnitCNF_props hk).2
  have hb2 : b₂ = false := by
    cases hb : b₂ with
    | false => rfl
    | true =>
        obtain ⟨a, ha⟩ := hs2.mp hb
        have hf := (canonicalUnsatUnitCNF_props hk).2 a
        rw [ha] at hf
        cases hf
  subst hb1
  subst hb2
  exact clockedKSAT_cannot_run_in_le_n_steps A.prog 1 0 0 (Nat.zero_le 1) (Nat.zero_le 1) ⟨h1, h2⟩

/-- **Multiplicative Anti-Collapse Theorem (`clockedKSAT_timeBound_pos`):**
Because `ClockedKSATAlgo.spec` enforces strictly multiplicative overhead
`t ≤ A.timeBound n * (cnf.length + n + 1) ^ A.overheadDeg`, every `A : ClockedKSATAlgo k`
(`1 ≤ k`) must satisfy `1 ≤ A.timeBound n` for all `n : Nat` (and in particular `A.timeBound 1 ≠ 0`),
and in fact `n < A.timeBound n * (2 + n + 1) ^ A.overheadDeg`. -/
theorem clockedKSAT_timeBound_pos {k : Nat} (hk : 1 ≤ k) (A : ClockedKSATAlgo k) (n : Nat) :
    1 ≤ A.timeBound n ∧ n < A.timeBound n * (2 + n + 1) ^ A.overheadDeg := by
  obtain ⟨hsat_k, ⟨a, ha⟩⟩ := canonicalSatUnitCNF_props (n := n) hk
  obtain ⟨hunsat_k, hunsat⟩ := canonicalUnsatUnitCNF_props (n := n) hk
  obtain ⟨t₁, ht₁, b₁, hev₁, hb₁⟩ := A.spec (canonicalSatUnitCNF n) hsat_k
  obtain ⟨t₂, ht₂, b₂, hev₂, hb₂⟩ := A.spec (canonicalUnsatUnitCNF n) hunsat_k
  have hb1T : b₁ = true := hb₁.mpr ⟨a, ha⟩
  have hb2F : b₂ = false := by
    cases hb : b₂ with
    | false => rfl
    | true =>
        obtain ⟨a', ha'⟩ := hb₂.mp hb
        have hf := hunsat a'
        rw [ha'] at hf
        cases hf
  subst hb1T
  subst hb2F
  have hlen1 : (canonicalSatUnitCNF n).length ≤ 2 := by
    cases n <;> simp [canonicalSatUnitCNF]
  have hlen2 : (canonicalUnsatUnitCNF n).length ≤ 2 := by
    cases n <;> simp [canonicalUnsatUnitCNF]
  have hpow1 : ((canonicalSatUnitCNF n).length + n + 1) ^ A.overheadDeg ≤
      (2 + n + 1) ^ A.overheadDeg := Nat.pow_le_pow_left (by omega) _
  have hpow2 : ((canonicalUnsatUnitCNF n).length + n + 1) ^ A.overheadDeg ≤
      (2 + n + 1) ^ A.overheadDeg := Nat.pow_le_pow_left (by omega) _
  have hlt_or : ¬ (t₁ ≤ n ∧ t₂ ≤ n) := by
    rintro ⟨ht1n, ht2n⟩
    exact clockedKSAT_cannot_run_in_le_n_steps A.prog n t₁ t₂ ht1n ht2n ⟨hev₁, hev₂⟩
  have hgt : n < t₁ ∨ n < t₂ := by omega
  have hbud1 : t₁ ≤ A.timeBound n * (2 + n + 1) ^ A.overheadDeg :=
    Nat.le_trans ht₁ (Nat.mul_le_mul_left _ hpow1)
  have hbud2 : t₂ ≤ A.timeBound n * (2 + n + 1) ^ A.overheadDeg :=
    Nat.le_trans ht₂ (Nat.mul_le_mul_left _ hpow2)
  have hmul_gt : n < A.timeBound n * (2 + n + 1) ^ A.overheadDeg := by
    rcases hgt with h | h <;> omega
  have hpos : 1 ≤ A.timeBound n := by
    by_contra h0
    have htz : A.timeBound n = 0 := by omega
    rw [htz, Nat.zero_mul] at hmul_gt
    omega
  exact ⟨hpos, hmul_gt⟩

/-- **Repaired Clocked Strong Exponential Time Hypothesis (`ClockedSETH`):**
For every rational saving `ε = num / den ∈ (0, 1)`, there exists a clause width **`k ≥ 3`**
(Impagliazzo–Paturi *JCSS* 2001, `doi:10.1006/jcss.2000.1727`; excluding `2`-SAT which is in `P`)
such that no `BinaryMachine`-clocked `k`-SAT algorithm `A : ClockedKSATAlgo k` achieves worst-case
variable bound `O(2^{(1 - ε) n})`: for every constant `C`, some `n` satisfies
`C * 2 ^ ((den - num) * n) < (A.timeBound n) ^ den`. -/
def ClockedSETH : Prop :=
  ∀ (num den : Nat), 0 < num → num < den →
    ∃ k : Nat, 3 ≤ k ∧ ∀ (A : ClockedKSATAlgo k) (C : Nat),
      ∃ n : Nat, C * 2 ^ ((den - num) * n) < (A.timeBound n) ^ den

/-- **Repaired Polynomial-Overhead Bounded-Depth DAG `Res(⊕)` Search Compiler
(`ClockedBoundedDepthResXorSearchCompiler k d`):**
Whenever every unsatisfiable `k`-CNF on `n` variables has a depth-`d` `LayeredResXorProof` of size
`≤ S n`, compiles `S` into a genuinely `BinaryMachine`-clocked `ClockedKSATAlgo k` with
`A.timeBound n ≤ coeff * (n + 1) ^ deg * S n`. -/
structure ClockedBoundedDepthResXorSearchCompiler (k d : Nat) where
  -- Multiplicative polynomial overhead constant `B`.
  coeff : Nat
  -- Polynomial overhead degree `c`.
  deg : Nat
  -- Compilation from uniform depth-`d` `LayeredResXorProof` size bound `S` to `ClockedKSATAlgo k`.
  compile : ∀ (S : Nat → Nat),
    (∀ {n : Nat} (cnf : CNF n), IsKCNF k n cnf → cnf.Unsatisfiable →
      ∃ π : LayeredResXorProof cnf d, π.size ≤ S n) →
    ∃ A : ClockedKSATAlgo k, ∀ n : Nat, A.timeBound n ≤ coeff * (n + 1) ^ deg * S n

-- Complete duplicate-free list of literals on `n` variables.
private def allLitsCore (n : Nat) : List (Lit n) :=
  (List.finRange n).map (fun v => ⟨v, false⟩) ++ (List.finRange n).map (fun v => ⟨v, true⟩)

private theorem mem_allLitsCore {n : Nat} (l : Lit n) : l ∈ allLitsCore n := by
  dsimp only [allLitsCore]
  rw [List.mem_append]
  rcases l with ⟨v, (_ | _)⟩
  · left; exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩
  · right; exact List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩

private theorem nodup_allLitsCore (n : Nat) : (allLitsCore n).Nodup := by
  dsimp only [allLitsCore]
  refine List.nodup_append.mpr ⟨?_, ?_, ?_⟩
  · refine (List.nodup_finRange n).map fun u v h => ?_
    exact congrArg Lit.var h
  · refine (List.nodup_finRange n).map fun u v h => ?_
    exact congrArg Lit.var h
  · intro a ha b hb hab
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    have hs := congrArg Lit.sign hab
    cases hs

private theorem allLitsCore_length (n : Nat) : (allLitsCore n).length = 2 * n := by
  dsimp only [allLitsCore]
  simp only [List.length_append, List.length_map, List.length_finRange]
  omega

-- Complete list of all clauses of exact length `m`, and of length `≤ k`, over `n` variables.
private def allClausesLen (n : Nat) : Nat → List (Clause n)
  | 0 => [[]]
  | m + 1 => (allLitsCore n).flatMap fun l => (allClausesLen n m).map (l :: ·)

private theorem mem_allClausesLen {n m : Nat} (C : Clause n) (hlen : C.length = m) :
    C ∈ allClausesLen n m := by
  induction C generalizing m with
  | nil =>
      simp only [List.length_nil] at hlen
      subst hlen
      exact List.mem_cons_self
  | cons l rest ih =>
      simp only [List.length_cons] at hlen
      subst hlen
      dsimp only [allClausesLen]
      exact List.mem_flatMap.mpr ⟨l, mem_allLitsCore l,
        List.mem_map.mpr ⟨rest, ih rfl, rfl⟩⟩

private def allClausesLe (k n : Nat) : List (Clause n) :=
  (List.range (k + 1)).flatMap (allClausesLen n)

private theorem mem_allClausesLe {k n : Nat} (C : Clause n) (hle : C.length ≤ k) :
    C ∈ allClausesLe k n :=
  List.mem_flatMap.mpr ⟨C.length, List.mem_range.mpr (by omega), mem_allClausesLen C rfl⟩

private theorem nodup_length_le_of_subset_core {α : Type} [DecidableEq α]
    (A B : List α) (hA : A.Nodup) (hsub : ∀ x ∈ A, x ∈ B) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => exact Nat.zero_le _
  | cons a as ih =>
      obtain ⟨ha_not, has_nd⟩ := List.nodup_cons.mp hA
      have haB : a ∈ B := hsub a List.mem_cons_self
      have hperm : (a :: B.erase a).Perm B := (List.perm_cons_erase haB).symm
      have hsub' : ∀ x ∈ as, x ∈ B.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun h : x = a => ha_not (h ▸ hx))).mpr
          (hsub x (List.mem_cons_of_mem a hx))
      have hle := ih (B.erase a) has_nd hsub'
      have hlenB := hperm.length_eq
      simp only [List.length_cons] at hlenB ⊢
      omega

private theorem fin_filter_sum_le {m : Nat} (f : Fin (m + 1) → Nat) (a b : Nat)
    (hf0 : f ⟨0, Nat.zero_lt_succ m⟩ ≤ a)
    (hfnz : ∀ t : Fin (m + 1), t.val ≠ 0 → f t ≤ b) :
    ∀ (l : List (Fin (m + 1))),
      (l.map f).sum ≤
        (l.filter fun t => decide (t.val = 0)).length * a +
        (l.filter fun t => !decide (t.val = 0)).length * b := by
  intro l
  induction l with
  | nil => simp
  | cons x xs ih =>
      rw [List.map_cons, List.sum_cons, List.filter_cons, List.filter_cons]
      by_cases hx : x.val = 0
      · have hx0 : x = ⟨0, Nat.zero_lt_succ m⟩ := Fin.ext hx
        have hfx : f x ≤ a := hx0 ▸ hf0
        have hd : decide (x.val = 0) = true := decide_eq_true hx
        rw [hd]
        simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons, Nat.add_mul,
          Nat.one_mul]
        omega
      · have hfx : f x ≤ b := hfnz x hx
        have hd : decide (x.val = 0) = false := decide_eq_false hx
        rw [hd]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons, Nat.add_mul,
          Nat.one_mul]
        omega

private theorem fin_zero_filter_counts (m : Nat) :
    ((List.finRange (m + 1)).filter fun t => decide (t.val = 0)).length = 1 ∧
    ((List.finRange (m + 1)).filter fun t => !decide (t.val = 0)).length = m := by
  have hzero : ((List.finRange (m + 1)).filter fun t => decide (t.val = 0)).length = 1 := by
    have hnod : ((List.finRange (m + 1)).filter fun t => decide (t.val = 0)).Nodup :=
      (List.nodup_finRange (m + 1)).filter _
    have hmem : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ∈
        (List.finRange (m + 1)).filter fun t => decide (t.val = 0) :=
      List.mem_filter.mpr ⟨List.mem_finRange _, rfl⟩
    have hsub : ∀ x ∈ (List.finRange (m + 1)).filter fun t => decide (t.val = 0),
        x ∈ ([⟨0, Nat.zero_lt_succ m⟩] : List (Fin (m + 1))) := by
      intro x hx
      exact List.mem_singleton.mpr (Fin.ext (of_decide_eq_true (List.mem_filter.mp hx).2))
    have hle := nodup_length_le_of_subset_core _ _ hnod hsub
    have hge : 1 ≤ ((List.finRange (m + 1)).filter fun t => decide (t.val = 0)).length :=
      List.length_pos_of_ne_nil (List.ne_nil_of_mem hmem)
    simp only [List.length_singleton] at hle
    omega
  have hcomp : ∀ (l : List (Fin (m + 1))),
      (l.filter fun t => decide (t.val = 0)).length +
      (l.filter fun t => !decide (t.val = 0)).length = l.length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
        rw [List.filter_cons, List.filter_cons, List.length_cons]
        cases h : decide (x.val = 0)
        · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons]
          omega
        · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true, List.length_cons]
          omega
  have htot := hcomp (List.finRange (m + 1))
  rw [List.length_finRange, hzero] at htot
  exact ⟨hzero, by omega⟩

/-- Every unsatisfiable `k`-CNF on `n` variables admits a semantic `LayeredResXorProof cnf d`
(`1 ≤ d`) of size bounded solely by `(allClausesLe k n).length + d`, independent of duplicate
clauses in `cnf`. -/
theorem semantic_layeredResXor_bounded_of_isKCNF {k d n : Nat} (hd : 1 ≤ d)
    (cnf : CNF n) (hk : IsKCNF k n cnf) (hunsat : cnf.Unsatisfiable) :
    ∃ π : LayeredResXorProof cnf d, π.size ≤ (allClausesLe k n).length + d := by
  let ded : CNF n := cnf.dedup
  let layersFn : Fin (d + 1) → List (LinClause n) := fun t =>
    if t.val = 0 then ded.map clauseToLinClause else [[]]
  have hlen_ded : ded.length ≤ (allClausesLe k n).length := by
    refine nodup_length_le_of_subset_core ded (allClausesLe k n) (List.nodup_dedup cnf) ?_
    intro C hC
    exact mem_allClausesLe C (hk C (List.mem_dedup.mp hC))
  refine ⟨{
    layers := layersFn
    layer0_axioms := by
      intro C hC
      simp only [layersFn, ↓reduceIte] at hC
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
      exact ⟨A, List.mem_dedup.mp hA, rfl⟩
    layer_step := by
      intro t ht C hC a ha
      have hsucc_ne : t + 1 ≠ 0 := Nat.succ_ne_zero t
      simp only [layersFn, hsucc_ne, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hC
      subst hC
      cases t with
      | zero =>
          simp only [layersFn, ↓reduceIte] at ha
          have hfalse := hunsat a
          have hnot : ¬ (∀ A ∈ cnf, A.eval a = true) := by
            intro hall
            have ht' : cnf.eval a = true := (CNF.eval_eq_true_iff cnf a).mpr hall
            rw [ht'] at hfalse
            cases hfalse
          have hex : ∃ A ∈ cnf, A.eval a = false := by
            by_contra hnone
            apply hnot
            intro A hA
            cases hev : A.eval a with
            | true => rfl
            | false => exact False.elim (hnone ⟨A, hA, hev⟩)
          obtain ⟨A, hA, hAf⟩ := hex
          have hmem : clauseToLinClause A ∈ ded.map clauseToLinClause :=
            List.mem_map.mpr ⟨A, List.mem_dedup.mpr hA, rfl⟩
          have htrue := ha (clauseToLinClause A) hmem
          rw [eval_clauseToLinClause, hAf] at htrue
          cases htrue
      | succ t' =>
          have htne : t' + 1 ≠ 0 := Nat.succ_ne_zero t'
          simp only [layersFn, htne, ↓reduceIte] at ha
          have hnil := ha [] List.mem_cons_self
          cases hnil
    final_nil := by
      have hdne : d ≠ 0 := by omega
      simp only [layersFn, hdne, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
  }, ?_⟩
  dsimp only [LayeredResXorProof.size]
  have htot := fin_filter_sum_le (fun t => (layersFn t).length) ded.length 1
    (by simp [layersFn])
    (fun t hnz => by
      dsimp only [layersFn]
      split_ifs with h
      · exact False.elim (hnz h)
      · simp)
    (List.finRange (d + 1))
  obtain ⟨hz, hnz⟩ := fin_zero_filter_counts d
  rw [hz, hnz, Nat.one_mul, Nat.mul_one] at htot
  omega

/-- **Clocked Compiler Non-Triviality (`clocked_compiler_coeff_pos`):**
Unlike the unclocked `BoundedDepthResXorSearchCompiler`, no `ClockedBoundedDepthResXorSearchCompiler k d`
(`1 ≤ k`, `1 ≤ d`) can exist with `coeff = 0`. -/
theorem clocked_compiler_coeff_pos {k d : Nat} (hk : 1 ≤ k) (hd : 1 ≤ d)
    (comp : ClockedBoundedDepthResXorSearchCompiler k d) :
    1 ≤ comp.coeff := by
  let S : Nat → Nat := fun n => (allClausesLe k n).length + d
  have hS : ∀ {n : Nat} (cnf : CNF n), IsKCNF k n cnf → cnf.Unsatisfiable →
      ∃ π : LayeredResXorProof cnf d, π.size ≤ S n :=
    fun cnf hkcnf hunsat => semantic_layeredResXor_bounded_of_isKCNF hd cnf hkcnf hunsat
  obtain ⟨A, hA⟩ := comp.compile S hS
  have hpos := (clockedKSAT_timeBound_pos hk A 1).1
  have hle := hA 1
  by_contra h0
  have hc0 : comp.coeff = 0 := by omega
  rw [hc0, Nat.zero_mul, Nat.zero_mul] at hle
  omega

/-- Concrete 3-state `BinaryMachine.Program` deciding `0`-CNFs (`IsKCNF 0 n cnf`) in exact
`n + 2` transitions by scanning past `unary n` (`state 0`) and inspecting bit `0` of
`encodeBody (CNF.toFormula cnf)` (`state 1`: `false` iff `cnf = []`). -/
def zeroSATProg : BinaryMachine.Program :=
  [ [(2, 4), (1, 2), (0, 2)],
    [(2, 4), (2, 5), (2, 4)],
    [(0, 0), (0, 0), (0, 0)] ]

private theorem executes_trans_core {C : Type} {step : PNP.ClockedSearch.Step C}
    {a b c : C} {t₁ t₂ : Nat}
    (h1 : Executes step a t₁ b) (h2 : Executes step b t₂ c) :
    Executes step a (t₁ + t₂) c := by
  induction h1 with
  | refl _ => simpa only [Nat.zero_add] using h2
  | next hs _ ih =>
      rw [Nat.add_right_comm]
      exact Executes.next hs (ih h2)

private theorem zeroSATProg_scan_unary :
    ∀ (k : Nat) (left : List BinaryMachine.Symbol) (rest : BinaryMachine.Word),
      Executes (BinaryMachine.step zeroSATProg)
        (0, left, ((SATCertificate.unary k ++ rest).map some).head?.getD none,
          ((SATCertificate.unary k ++ rest).map some).tail)
        (k + 1)
        (1, some false :: (List.replicate k (some true) ++ left),
          (rest.map some).head?.getD none, (rest.map some).tail) := by
  intro k
  induction k with
  | zero =>
      intro left rest
      have h0 : BinaryMachine.step zeroSATProg
          (0, left, ((SATCertificate.unary 0 ++ rest).map some).head?.getD none,
            ((SATCertificate.unary 0 ++ rest).map some).tail) =
          some (1, some false :: left, (rest.map some).head?.getD none, (rest.map some).tail) := by
        simp only [SATCertificate.unary, List.replicate_zero, List.nil_append, List.cons_append,
          List.map_cons, List.head?_cons, Option.getD_some, List.tail_cons,
          BinaryMachine.step, BinaryMachine.lookup, zeroSATProg]
        rfl
      exact Executes.next h0 (Executes.refl _)
  | succ k ih =>
      intro left rest
      have hstep : BinaryMachine.step zeroSATProg
          (0, left, ((SATCertificate.unary (k + 1) ++ rest).map some).head?.getD none,
            ((SATCertificate.unary (k + 1) ++ rest).map some).tail) =
          some (0, some true :: left, ((SATCertificate.unary k ++ rest).map some).head?.getD none,
            ((SATCertificate.unary k ++ rest).map some).tail) := by
        simp only [SATCertificate.unary, List.replicate_succ, List.cons_append, List.map_cons,
          List.head?_cons, Option.getD_some, List.tail_cons,
          BinaryMachine.step, BinaryMachine.lookup, zeroSATProg]
        rfl
      have hnext := Executes.next hstep (ih (some true :: left) rest)
      have hrw : List.replicate (k + 1) (some true) ++ left =
          List.replicate k (some true) ++ (some true :: left) := by
        rw [List.replicate_succ', List.append_assoc]
        rfl
      simpa only [Nat.add_assoc, hrw] using hnext

private theorem zeroSATProg_scan_unary_clean (k : Nat) (rest : BinaryMachine.Word) :
    Executes (BinaryMachine.step zeroSATProg)
      (BinaryMachine.initial (SATCertificate.unary k ++ rest))
      (k + 1)
      (1, some false :: List.replicate k (some true),
        (rest.map some).head?.getD none, (rest.map some).tail) := by
  have h := zeroSATProg_scan_unary k [] rest
  simpa only [BinaryMachine.initial, List.append_nil] using h

/-- Concrete `ClockedKSATAlgo 0` witnessing that `ClockedKSATAlgo` is inhabited by an explicit
executable `BinaryMachine` transition table running in `n + 2` steps. -/
def zeroSATClockedAlgo : ClockedKSATAlgo 0 where
  prog := zeroSATProg
  timeBound := fun n => n + 2
  overheadDeg := 0
  spec := by
    intro n cnf hcnf
    simp only [Nat.pow_zero, Nat.mul_one]
    cases cnf with
    | nil =>
        have hscan := zeroSATProg_scan_unary_clean n [false, true, false, false]
        have hstep1 : BinaryMachine.step zeroSATProg
            (1, some false :: List.replicate n (some true), some false,
              [some true, some false, some false]) =
            some (2, some false :: List.replicate n (some true), some true,
              [some true, some false, some false]) := by
          simp [BinaryMachine.step, BinaryMachine.lookup, zeroSATProg, BinaryMachine.action,
            BinaryMachine.write]
        have hhalt : BinaryMachine.haltOutput zeroSATProg
            (2, some false :: List.replicate n (some true), some true,
              [some true, some false, some false]) = some true := by
          simp [BinaryMachine.haltOutput, BinaryMachine.lookup, zeroSATProg]
        have hex : Executes (BinaryMachine.step zeroSATProg)
            (BinaryMachine.initial (encodeCNFWord ([] : CNF n))) (n + 2)
            (2, some false :: List.replicate n (some true), some true,
              [some true, some false, some false]) := by
          have henc : encodeCNFWord ([] : CNF n) =
              SATCertificate.unary n ++ [false, true, false, false] := rfl
          rw [henc]
          exact (executes_trans_core hscan (Executes.next hstep1 (Executes.refl _)) :
            Executes (BinaryMachine.step zeroSATProg) _ ((n + 1) + 1) _)
        have hev : BinaryMachine.evaluate zeroSATProg (encodeCNFWord ([] : CNF n)) (n + 2) =
            some true :=
          (BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨n + 2, Nat.le_refl _, _, hex, hhalt⟩
        refine ⟨n + 2, Nat.le_refl _, true, hev, ?_⟩
        simp only [true_iff]
        exact ⟨fun _ => false, rfl⟩
    | cons c cs =>
        have hcl : c = [] := by
          have hlen := hcnf c List.mem_cons_self
          exact List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hcl
        let rest := false :: false :: false :: SATCertificate.encodeBody (CNF.toFormula cs)
        have henc : encodeCNFWord (([] : Clause n) :: cs) =
            SATCertificate.unary n ++ (true :: rest) := by
          simp only [encodeCNFWord, SATCertificate.encodeFormula, CNF.toFormula,
            Clause.toFormula, SATCertificate.encodeBody, List.cons_append, List.nil_append, rest]
        have hscan := zeroSATProg_scan_unary_clean n (true :: rest)
        have hstep1 : BinaryMachine.step zeroSATProg
            (1, some false :: List.replicate n (some true), some true, rest.map some) =
            some (2, some false :: List.replicate n (some true), some false, rest.map some) := by
          simp [BinaryMachine.step, BinaryMachine.lookup, zeroSATProg, BinaryMachine.action,
            BinaryMachine.write]
        have hhalt : BinaryMachine.haltOutput zeroSATProg
            (2, some false :: List.replicate n (some true), some false, rest.map some) =
            some false := by
          simp [BinaryMachine.haltOutput, BinaryMachine.lookup, zeroSATProg]
        have hex : Executes (BinaryMachine.step zeroSATProg)
            (BinaryMachine.initial (encodeCNFWord (([] : Clause n) :: cs))) (n + 2)
            (2, some false :: List.replicate n (some true), some false, rest.map some) := by
          rw [henc]
          exact (executes_trans_core hscan (Executes.next hstep1 (Executes.refl _)) :
            Executes (BinaryMachine.step zeroSATProg) _ ((n + 1) + 1) _)
        have hev : BinaryMachine.evaluate zeroSATProg
            (encodeCNFWord (([] : Clause n) :: cs)) (n + 2) = some false :=
          (BinaryMachine.evaluate_spec _ _ _ _).mpr ⟨n + 2, Nat.le_refl _, _, hex, hhalt⟩
        refine ⟨n + 2, Nat.le_refl _, false, hev, ?_⟩
        simp only [Bool.false_eq_true, false_iff, not_exists]
        intro a ha
        simp only [CNF.eval, List.all_cons, Clause.eval, List.any_nil, Bool.false_and] at ha
        cases ha

/-- Witness verifying `zeroSATProg` evaluates `encodeCNFWord []` to `true` and `encodeCNFWord [[]]`
to `false` at `t = 2` (`n = 0`). -/
theorem witness_zeroSATProg_exec :
    BinaryMachine.evaluate zeroSATProg (encodeCNFWord ([] : CNF 0)) 2 = some true ∧
    BinaryMachine.evaluate zeroSATProg (encodeCNFWord ([[]] : CNF 0)) 2 = some false := by
  decide

/-! ### Constructive Polynomial-Time `2`-SAT Implication-Graph Criterion (Justifying `k ≥ 3`) -/

/-- Boolean negation of a literal `l : Lit n`. -/
def litNeg {n : Nat} (l : Lit n) : Lit n :=
  ⟨l.var, !l.sign⟩

/-- Double negation on `litNeg` is the identity. -/
@[simp] theorem litNeg_litNeg {n : Nat} (l : Lit n) : litNeg (litNeg l) = l := by
  rcases l with ⟨v, (_ | _)⟩ <;> rfl

/-- Evaluating `litNeg l` negates `l.eval a`. -/
@[simp] theorem litNeg_eval {n : Nat} (l : Lit n) (a : F2Vec n) :
    (litNeg l).eval a = !(l.eval a) := by
  rcases l with ⟨v, (_ | _)⟩ <;> cases h : a v <;> simp [litNeg, Lit.eval, h]

/-- Directed implication edges induced by a clause of length `≤ 2`. -/
def clauseImpEdges {n : Nat} : Clause n → List (Lit n × Lit n)
  | [l] => [(litNeg l, l)]
  | [l₁, l₂] => [(litNeg l₁, l₂), (litNeg l₂, l₁)]
  | _ => []

/-- Directed implication-graph edge list of a CNF `cnf : CNF n`. -/
def impEdges {n : Nat} (cnf : CNF n) : List (Lit n × Lit n) :=
  cnf.flatMap clauseImpEdges

private theorem impEdges_skew {n : Nat} (cnf : CNF n) {u v : Lit n}
    (h : (u, v) ∈ impEdges cnf) : (litNeg v, litNeg u) ∈ impEdges cnf := by
  dsimp only [impEdges] at h ⊢
  obtain ⟨C, hC, he⟩ := List.mem_flatMap.mp h
  refine List.mem_flatMap.mpr ⟨C, hC, ?_⟩
  rcases C with _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩
  · simp [clauseImpEdges] at he
  · simp only [clauseImpEdges, List.mem_singleton, Prod.mk.injEq] at he ⊢
    rcases he with ⟨rfl, rfl⟩
    simp
  · simp only [clauseImpEdges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he ⊢
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · right; simp
    · left; simp
  · simp [clauseImpEdges] at he

-- One BFS expansion step restricted to `allLitsCore n` (so size stays `≤ 2 * n`).
private def stepOnce {n : Nat} (edges : List (Lit n × Lit n)) (visited : List (Lit n)) :
    List (Lit n) :=
  (allLitsCore n).filter fun w =>
    w ∈ visited || edges.any fun e => decide (e.1 ∈ visited ∧ e.2 = w)

private def reachSteps {n : Nat} (edges : List (Lit n × Lit n)) : Nat → Lit n → List (Lit n)
  | 0, u => [u]
  | k + 1, u => stepOnce edges (reachSteps edges k u)

private theorem reachSteps_nodup {n : Nat} (edges : List (Lit n × Lit n)) (k : Nat) (u : Lit n) :
    (reachSteps edges k u).Nodup := by
  cases k with
  | zero => exact List.nodup_singleton u
  | succ k' => exact (nodup_allLitsCore n).filter _

private theorem reachSteps_mono_mem {n : Nat} (edges : List (Lit n × Lit n)) (k : Nat) (u w : Lit n)
    (hw : w ∈ reachSteps edges k u) : w ∈ reachSteps edges (k + 1) u := by
  dsimp only [reachSteps, stepOnce]
  exact List.mem_filter.mpr ⟨mem_allLitsCore w, by simp [hw]⟩

private theorem reachSteps_le_mono {n : Nat} (edges : List (Lit n × Lit n)) {j k : Nat} (hjk : j ≤ k)
    (u w : Lit n) (hw : w ∈ reachSteps edges j u) : w ∈ reachSteps edges k u := by
  induction k with
  | zero =>
      have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
      subst hj; exact hw
  | succ k ih =>
      rcases Nat.eq_or_lt_of_le hjk with rfl | hlt
      · exact hw
      · exact reachSteps_mono_mem edges k u w (ih (Nat.lt_succ_iff.mp hlt))

private theorem reachSteps_length_le_two_mul {n : Nat} (edges : List (Lit n × Lit n))
    (k : Nat) (u : Lit n) : (reachSteps edges k u).length ≤ 2 * n := by
  rw [← allLitsCore_length n]
  exact nodup_length_le_of_subset_core _ (allLitsCore n) (reachSteps_nodup edges k u)
    fun w _ => mem_allLitsCore w

private theorem reachSteps_length_mono {n : Nat} (edges : List (Lit n × Lit n))
    (k : Nat) (u : Lit n) :
    (reachSteps edges k u).length ≤ (reachSteps edges (k + 1) u).length :=
  nodup_length_le_of_subset_core _ _ (reachSteps_nodup edges k u)
    fun w hw => reachSteps_mono_mem edges k u w hw

private theorem reachSteps_succ_iff {n : Nat} (edges : List (Lit n × Lit n))
    (k : Nat) (u w : Lit n) :
    w ∈ reachSteps edges (k + 1) u ↔
      w ∈ reachSteps edges k u ∨ ∃ e ∈ edges, e.1 ∈ reachSteps edges k u ∧ e.2 = w := by
  dsimp only [reachSteps, stepOnce]
  rw [List.mem_filter]
  simp only [mem_allLitsCore, true_and, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]

private theorem reachSteps_eq_of_length_eq {n : Nat} (edges : List (Lit n × Lit n))
    (k : Nat) (u : Lit n)
    (hlen : (reachSteps edges (k + 1) u).length = (reachSteps edges k u).length) :
    ∀ w : Lit n, w ∈ reachSteps edges (k + 1) u ↔ w ∈ reachSteps edges k u := by
  have hmem_sub : ∀ w ∈ reachSteps edges (k + 1) u, w ∈ reachSteps edges k u := by
    by_contra hnot
    have hex : ∃ w ∈ reachSteps edges (k + 1) u, w ∉ reachSteps edges k u := by
      by_contra hnone
      apply hnot
      intro w hw
      by_contra hnw
      exact hnone ⟨w, hw, hnw⟩
    obtain ⟨w₀, hw₀_in, hw₀_not⟩ := hex
    have hcons_nd : (w₀ :: reachSteps edges k u).Nodup :=
      List.nodup_cons.mpr ⟨hw₀_not, reachSteps_nodup edges k u⟩
    have hsub2 : ∀ x ∈ w₀ :: reachSteps edges k u, x ∈ reachSteps edges (k + 1) u := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hw₀_in
      · exact reachSteps_mono_mem edges k u x hx'
    have hle2 := nodup_length_le_of_subset_core _ _ hcons_nd hsub2
    simp only [List.length_cons] at hle2
    omega
  intro w
  exact ⟨hmem_sub w, reachSteps_mono_mem edges k u w⟩

private theorem reachSteps_stabilizes_from {n : Nat} (edges : List (Lit n × Lit n))
    (k : Nat) (u : Lit n)
    (hstab : ∀ w : Lit n, w ∈ reachSteps edges (k + 1) u ↔ w ∈ reachSteps edges k u) :
    ∀ m : Nat, ∀ w : Lit n, w ∈ reachSteps edges (k + m) u ↔ w ∈ reachSteps edges k u := by
  intro m
  induction m with
  | zero => intro w; rfl
  | succ m ih =>
      intro w
      constructor
      · intro hw
        rw [Nat.add_succ] at hw
        rcases (reachSteps_succ_iff edges (k + m) u w).mp hw with hw' | ⟨e, he, h1, rfl⟩
        · exact (ih w).mp hw'
        · have he1 : e.1 ∈ reachSteps edges k u := (ih e.1).mp h1
          exact (hstab e.2).mp ((reachSteps_succ_iff edges k u e.2).mpr (Or.inr ⟨e, he, he1, rfl⟩))
      · intro hw
        exact reachSteps_le_mono edges (by omega) u w hw

private theorem reachSteps_fixed_at_two_n {n : Nat} (edges : List (Lit n × Lit n)) (u : Lit n) :
    ∀ w : Lit n, w ∈ reachSteps edges (2 * n + 1) u ↔ w ∈ reachSteps edges (2 * n) u := by
  have hex : ∃ k ≤ 2 * n,
      (reachSteps edges (k + 1) u).length = (reachSteps edges k u).length := by
    by_contra hnone
    have hstrict : ∀ k ≤ 2 * n,
        (reachSteps edges k u).length + 1 ≤ (reachSteps edges (k + 1) u).length := by
      intro k hk
      have hne : (reachSteps edges (k + 1) u).length ≠ (reachSteps edges k u).length :=
        fun h => hnone ⟨k, hk, h⟩
      have hle := reachSteps_length_mono edges k u
      omega
    have hgrow : ∀ k ≤ 2 * n + 1, k + 1 ≤ (reachSteps edges k u).length := by
      intro k
      induction k with
      | zero => intro _; simp [reachSteps]
      | succ k ih =>
          intro hk
          have hk0 : k ≤ 2 * n := by omega
          have h1 := ih (by omega)
          have h2 := hstrict k hk0
          omega
    have hbig := hgrow (2 * n + 1) (Nat.le_refl _)
    have hcap := reachSteps_length_le_two_mul edges (2 * n + 1) u
    omega
  obtain ⟨k, hk, heq⟩ := hex
  have hstab := reachSteps_stabilizes_from edges k u (reachSteps_eq_of_length_eq edges k u heq)
  intro w
  have hm1 : 2 * n = k + (2 * n - k) := by omega
  have hm2 : 2 * n + 1 = k + (2 * n + 1 - k) := by omega
  rw [hm2, hstab (2 * n + 1 - k) w, ← hstab (2 * n - k) w, ← hm1]

/-- Decidable `2`-SAT implication-graph reachability from literal `u` to literal `v` in `cnf`. -/
def litReach {n : Nat} (cnf : CNF n) (u v : Lit n) : Bool :=
  decide (v ∈ reachSteps (impEdges cnf) (2 * n) u)

/-- Reflexivity of `litReach`. -/
theorem litReach_refl {n : Nat} (cnf : CNF n) (u : Lit n) : litReach cnf u u = true := by
  dsimp only [litReach]
  exact decide_eq_true (reachSteps_le_mono (impEdges cnf) (Nat.zero_le _) u u List.mem_cons_self)

/-- Single-edge closure of `litReach`. -/
theorem litReach_step {n : Nat} (cnf : CNF n) {u v w : Lit n}
    (huv : litReach cnf u v = true) (hvw : (v, w) ∈ impEdges cnf) :
    litReach cnf u w = true := by
  dsimp only [litReach] at huv ⊢
  have hv := of_decide_eq_true huv
  have hw2 : w ∈ reachSteps (impEdges cnf) (2 * n + 1) u :=
    (reachSteps_succ_iff (impEdges cnf) (2 * n) u w).mpr (Or.inr ⟨(v, w), hvw, hv, rfl⟩)
  exact decide_eq_true ((reachSteps_fixed_at_two_n (impEdges cnf) u w).mp hw2)

private theorem litReach_of_edge {n : Nat} (cnf : CNF n) {u v : Lit n}
    (h : (u, v) ∈ impEdges cnf) : litReach cnf u v = true :=
  litReach_step cnf (litReach_refl cnf u) h

/-- Transitivity of `litReach`. -/
theorem litReach_trans {n : Nat} (cnf : CNF n) {u v w : Lit n}
    (huv : litReach cnf u v = true) (hvw : litReach cnf v w = true) :
    litReach cnf u w = true := by
  dsimp only [litReach] at hvw
  have hw := of_decide_eq_true hvw
  have haux : ∀ k : Nat, ∀ x : Lit n, x ∈ reachSteps (impEdges cnf) k v →
      litReach cnf u x = true := by
    intro k
    induction k with
    | zero =>
        intro x hx
        simp only [reachSteps, List.mem_singleton] at hx
        subst hx; exact huv
    | succ k ih =>
        intro x hx
        rcases (reachSteps_succ_iff (impEdges cnf) k v x).mp hx with hx' | ⟨e, he, h1, rfl⟩
        · exact ih x hx'
        · exact litReach_step cnf (ih e.1 h1) he
  exact haux (2 * n) w hw

/-- Skew-symmetry of `litReach` in `2`-SAT implication graphs: `u →* v` iff `¬v →* ¬u`. -/
theorem litReach_skew {n : Nat} (cnf : CNF n) {u v : Lit n}
    (huv : litReach cnf u v = true) : litReach cnf (litNeg v) (litNeg u) = true := by
  dsimp only [litReach] at huv
  have hv := of_decide_eq_true huv
  have haux : ∀ k : Nat, ∀ x : Lit n, x ∈ reachSteps (impEdges cnf) k u →
      litReach cnf (litNeg x) (litNeg u) = true := by
    intro k
    induction k with
    | zero =>
        intro x hx
        simp only [reachSteps, List.mem_singleton] at hx
        subst hx; exact litReach_refl cnf _
    | succ k ih =>
        intro x hx
        rcases (reachSteps_succ_iff (impEdges cnf) k u x).mp hx with hx' | ⟨e, he, h1, rfl⟩
        · exact ih x hx'
        · have he' : (litNeg e.2, litNeg e.1) ∈ impEdges cnf := impEdges_skew cnf he
          exact litReach_trans cnf (litReach_of_edge cnf he') (ih e.1 h1)
  exact haux (2 * n) v hv

/-- Soundness of `litReach` under any satisfying assignment `a` of a `2`-CNF `cnf`. -/
theorem litReach_eval_preserve {n : Nat} (cnf : CNF n) (hk : IsKCNF 2 n cnf) (a : F2Vec n)
    (ha : cnf.eval a = true) {u v : Lit n} (huv : litReach cnf u v = true)
    (hu : u.eval a = true) : v.eval a = true := by
  have hedge : ∀ e ∈ impEdges cnf, e.1.eval a = true → e.2.eval a = true := by
    intro e he h1
    dsimp only [impEdges] at he
    obtain ⟨C, hC, heC⟩ := List.mem_flatMap.mp he
    have hCa := (CNF.eval_eq_true_iff cnf a).mp ha C hC
    have hlen := hk C hC
    rcases C with _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩
    · simp [clauseImpEdges] at heC
    · simp only [clauseImpEdges, List.mem_singleton] at heC
      rcases heC with ⟨rfl, rfl⟩
      simpa [Clause.eval] using hCa
    · simp only [clauseImpEdges, List.mem_cons, List.not_mem_nil, or_false] at heC
      simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true] at hCa
      rcases heC with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [litNeg_eval] at h1
        rcases hCa with h | h
        · rw [h] at h1; cases h1
        · exact h
      · rw [litNeg_eval] at h1
        rcases hCa with h | h
        · exact h
        · rw [h] at h1; cases h1
    · simp at hlen
  dsimp only [litReach] at huv
  have hv := of_decide_eq_true huv
  have haux : ∀ k : Nat, ∀ x : Lit n, x ∈ reachSteps (impEdges cnf) k u → x.eval a = true := by
    intro k
    induction k with
    | zero =>
        intro x hx
        simp only [reachSteps, List.mem_singleton] at hx
        subst hx; exact hu
    | succ k ih =>
        intro x hx
        rcases (reachSteps_succ_iff (impEdges cnf) k u x).mp hx with hx' | ⟨e, he, h1, rfl⟩
        · exact ih x hx'
        · exact hedge e he (ih e.1 h1)
  exact haux (2 * n) v hv

/-- Decidable `2`-SAT implication-graph contradiction detector: returns `true` iff `[] ∈ cnf` or
some variable `v` satisfies both `v →* ¬v` and `¬v →* v`. -/
def hasTwoSATContradiction {n : Nat} (cnf : CNF n) : Bool :=
  cnf.any (fun C => C.isEmpty) ||
    (List.finRange n).any fun v =>
      litReach cnf ⟨v, true⟩ ⟨v, false⟩ && litReach cnf ⟨v, false⟩ ⟨v, true⟩

/-- Polynomial-time executable `2`-SAT decision procedure (`solve2SAT cnf = !hasTwoSATContradiction cnf`). -/
def solve2SAT {n : Nat} (cnf : CNF n) : Bool :=
  !hasTwoSATContradiction cnf

private def Consistent2SAT {n : Nat} (cnf : CNF n) : Prop :=
  [] ∉ cnf ∧ ∀ v : Fin n,
    ¬ (litReach cnf ⟨v, true⟩ ⟨v, false⟩ = true ∧ litReach cnf ⟨v, false⟩ ⟨v, true⟩ = true)

private theorem solve2SAT_eq_true_iff_consistent {n : Nat} (cnf : CNF n) :
    solve2SAT cnf = true ↔ Consistent2SAT cnf := by
  dsimp only [solve2SAT, hasTwoSATContradiction, Consistent2SAT]
  rw [Bool.not_eq_true', Bool.or_eq_false_iff]
  constructor
  · rintro ⟨hempty, hreach⟩
    refine ⟨fun hmem => ?_, fun v ⟨h1, h2⟩ => ?_⟩
    · have ht : cnf.any (fun C => C.isEmpty) = true :=
        List.any_eq_true.mpr ⟨[], hmem, rfl⟩
      rw [ht] at hempty; cases hempty
    · have ht : ((List.finRange n).any fun v =>
          litReach cnf ⟨v, true⟩ ⟨v, false⟩ && litReach cnf ⟨v, false⟩ ⟨v, true⟩) = true :=
        List.any_eq_true.mpr ⟨v, List.mem_finRange v, by simp [h1, h2]⟩
      rw [ht] at hreach; cases hreach
  · rintro ⟨hnotnil, hcon⟩
    refine ⟨?_, ?_⟩
    · cases h1 : cnf.any (fun C => C.isEmpty) with
      | false => rfl
      | true =>
          obtain ⟨C, hC, hCe⟩ := List.any_eq_true.mp h1
          have hnil : C = [] := List.isEmpty_iff.mp hCe
          exact False.elim (hnotnil (hnil ▸ hC))
    · cases h2 : (List.finRange n).any (fun v =>
          litReach cnf ⟨v, true⟩ ⟨v, false⟩ && litReach cnf ⟨v, false⟩ ⟨v, true⟩) with
      | false => rfl
      | true =>
          obtain ⟨v, _, hv⟩ := List.any_eq_true.mp h2
          simp only [Bool.and_eq_true] at hv
          exact False.elim (hcon v hv)

private theorem litReach_cons_unit {n : Nat} (u₀ : Lit n) (cnf : CNF n) {x y : Lit n}
    (h : litReach ([u₀] :: cnf) x y = true) :
    litReach cnf x y = true ∨
      (litReach cnf x (litNeg u₀) = true ∧ litReach cnf u₀ y = true) := by
  dsimp only [litReach] at h
  have hy := of_decide_eq_true h
  have haux : ∀ k : Nat, ∀ z : Lit n, z ∈ reachSteps (impEdges ([u₀] :: cnf)) k x →
      litReach cnf x z = true ∨
        (litReach cnf x (litNeg u₀) = true ∧ litReach cnf u₀ z = true) := by
    intro k
    induction k with
    | zero =>
        intro z hz
        simp only [reachSteps, List.mem_singleton] at hz
        rw [hz]; exact Or.inl (litReach_refl cnf x)
    | succ k ih =>
        intro z hz
        rcases (reachSteps_succ_iff (impEdges ([u₀] :: cnf)) k x z).mp hz with
          hz' | ⟨e, he, h1, rfl⟩
        · exact ih z hz'
        · have he_cases : e = (litNeg u₀, u₀) ∨ e ∈ impEdges cnf := by
            dsimp only [impEdges] at he ⊢
            rw [List.flatMap_cons, List.mem_append] at he
            rcases he with he0 | he1
            · simp only [clauseImpEdges, List.mem_singleton] at he0
              exact Or.inl he0
            · exact Or.inr he1
          rcases he_cases with he_new | he_old
          · have he1 : e.1 = litNeg u₀ := congrArg Prod.fst he_new
            have he2 : e.2 = u₀ := congrArg Prod.snd he_new
            rw [he1] at h1
            rw [he2]
            rcases ih (litNeg u₀) h1 with hold | ⟨hxa, _⟩
            · exact Or.inr ⟨hold, litReach_refl cnf u₀⟩
            · exact Or.inr ⟨hxa, litReach_refl cnf u₀⟩
          · rcases ih e.1 h1 with hold | ⟨hxa, hbu⟩
            · exact Or.inl (litReach_step cnf hold he_old)
            · exact Or.inr ⟨hxa, litReach_step cnf hbu he_old⟩
  exact haux (2 * n) y hy

private def isVarForced {n : Nat} (cnf : CNF n) (v : Fin n) : Bool :=
  litReach cnf ⟨v, true⟩ ⟨v, false⟩ || litReach cnf ⟨v, false⟩ ⟨v, true⟩

private def unforcedCount {n : Nat} (cnf : CNF n) : Nat :=
  ((List.finRange n).filter fun v => !isVarForced cnf v).length

private theorem consistent2SAT_add_unit {n : Nat} {cnf : CNF n} (hcon : Consistent2SAT cnf)
    (v : Fin n) (hunf : isVarForced cnf v = false) :
    Consistent2SAT ([⟨v, true⟩] :: cnf) ∧
      unforcedCount ([⟨v, true⟩] :: cnf) < unforcedCount cnf := by
  have hv_tf : litReach cnf ⟨v, true⟩ ⟨v, false⟩ = false := by
    cases h : litReach cnf ⟨v, true⟩ ⟨v, false⟩ with
    | false => rfl
    | true => simp [isVarForced, h] at hunf
  have hv_ft : litReach cnf ⟨v, false⟩ ⟨v, true⟩ = false := by
    cases h : litReach cnf ⟨v, false⟩ ⟨v, true⟩ with
    | false => rfl
    | true => simp [isVarForced, h] at hunf
  have hcon' : Consistent2SAT ([⟨v, true⟩] :: cnf) := by
    refine ⟨?_, ?_⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨by simp, hcon.1⟩
    · intro w ⟨h1, h2⟩
      rcases litReach_cons_unit ⟨v, true⟩ cnf h1 with h1_old | ⟨hw_vf, hvt_wf⟩
      · rcases litReach_cons_unit ⟨v, true⟩ cnf h2 with h2_old | ⟨hwf_vf, hvt_wt⟩
        · exact hcon.2 w ⟨h1_old, h2_old⟩
        · have hcontra : litReach cnf ⟨v, true⟩ ⟨v, false⟩ = true :=
            litReach_trans cnf hvt_wt (litReach_trans cnf h1_old hwf_vf)
          rw [hcontra] at hv_tf; cases hv_tf
      · rcases litReach_cons_unit ⟨v, true⟩ cnf h2 with h2_old | ⟨hwf_vf, _⟩
        · have hcontra : litReach cnf ⟨v, true⟩ ⟨v, false⟩ = true :=
            litReach_trans cnf hvt_wf (litReach_trans cnf h2_old hw_vf)
          rw [hcontra] at hv_tf; cases hv_tf
        · have hcontra : litReach cnf ⟨v, true⟩ ⟨v, false⟩ = true :=
            litReach_trans cnf hvt_wf hwf_vf
          rw [hcontra] at hv_tf; cases hv_tf
  refine ⟨hcon', ?_⟩
  have hmono : ∀ w : Fin n, isVarForced cnf w = true →
      isVarForced ([⟨v, true⟩] :: cnf) w = true := by
    intro w hw
    have hedge : ∀ a b : Lit n, litReach cnf a b = true → litReach ([⟨v, true⟩] :: cnf) a b = true := by
      intro a b hab
      dsimp only [litReach] at hab ⊢
      have hb := of_decide_eq_true hab
      have hsub : ∀ k : Nat, ∀ z : Lit n, z ∈ reachSteps (impEdges cnf) k a →
          z ∈ reachSteps (impEdges ([⟨v, true⟩] :: cnf)) k a := by
        intro k
        induction k with
        | zero => intro z hz; exact hz
        | succ k ih =>
            intro z hz
            rcases (reachSteps_succ_iff (impEdges cnf) k a z).mp hz with
              hz' | ⟨e, he, h1, rfl⟩
            · exact reachSteps_mono_mem _ k a z (ih z hz')
            · apply (reachSteps_succ_iff _ k a e.2).mpr
              refine Or.inr ⟨e, ?_, ih e.1 h1, rfl⟩
              dsimp only [impEdges] at he ⊢
              rw [List.flatMap_cons, List.mem_append]
              exact Or.inr he
      exact decide_eq_true (hsub (2 * n) b hb)
    simp only [isVarForced, Bool.or_eq_true] at hw ⊢
    rcases hw with h | h
    · exact Or.inl (hedge _ _ h)
    · exact Or.inr (hedge _ _ h)
  have hv_forced : isVarForced ([⟨v, true⟩] :: cnf) v = true := by
    dsimp only [isVarForced]
    have he : (litNeg (⟨v, true⟩ : Lit n), (⟨v, true⟩ : Lit n)) ∈ impEdges ([⟨v, true⟩] :: cnf) := by
      dsimp only [impEdges]
      rw [List.flatMap_cons, List.mem_append]
      exact Or.inl List.mem_cons_self
    have hr := litReach_of_edge ([⟨v, true⟩] :: cnf) he
    have hr' : litReach ([⟨v, true⟩] :: cnf) ⟨v, false⟩ ⟨v, true⟩ = true := by
      simpa [litNeg] using hr
    simp [hr']
  let L1 := (List.finRange n).filter fun w => !isVarForced ([⟨v, true⟩] :: cnf) w
  let L2 := (List.finRange n).filter fun w => !isVarForced cnf w
  have hsub : ∀ w ∈ v :: L1, w ∈ L2 := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw1
    · exact List.mem_filter.mpr ⟨List.mem_finRange w, by simp [hunf]⟩
    · obtain ⟨hm, hnf⟩ := List.mem_filter.mp hw1
      refine List.mem_filter.mpr ⟨hm, ?_⟩
      cases hcw : isVarForced cnf w with
      | false => rfl
      | true =>
          have hcw' := hmono w hcw
          rw [hcw'] at hnf; cases hnf
  have hnd : (v :: L1).Nodup := by
    refine List.nodup_cons.mpr ⟨?_, (List.nodup_finRange n).filter _⟩
    intro hv1
    have hnf := (List.mem_filter.mp hv1).2
    rw [hv_forced] at hnf; cases hnf
  have hle := nodup_length_le_of_subset_core (v :: L1) L2 hnd hsub
  simp only [List.length_cons] at hle
  exact hle

private theorem consistent2SAT_satisfiable_aux {n : Nat} :
    ∀ (m : Nat) (cnf : CNF n), IsKCNF 2 n cnf → Consistent2SAT cnf → unforcedCount cnf ≤ m →
      ∃ a : F2Vec n, cnf.eval a = true := by
  intro m
  induction m with
  | zero =>
      intro cnf hk hcon hm0
      have hall_forced : ∀ v : Fin n, isVarForced cnf v = true := by
        intro v
        by_contra hnv
        have hfalse : isVarForced cnf v = false := Bool.eq_false_iff.mpr hnv
        have hmem : v ∈ (List.finRange n).filter (fun w => !isVarForced cnf w) :=
          List.mem_filter.mpr ⟨List.mem_finRange v, by simp [hfalse]⟩
        have hpos : 1 ≤ unforcedCount cnf := List.length_pos_of_ne_nil (List.ne_nil_of_mem hmem)
        omega
      let a : F2Vec n := fun v => litReach cnf ⟨v, false⟩ ⟨v, true⟩
      have heval_false : ∀ l : Lit n, l.eval a = false →
          litReach cnf l (litNeg l) = true := by
        intro l hl
        have hf := hall_forced l.var
        simp only [isVarForced, Bool.or_eq_true] at hf
        rcases l with ⟨v, (_ | _)⟩
        · dsimp only [Lit.eval, a] at hl
          have hft : litReach cnf ⟨v, false⟩ ⟨v, true⟩ = true := by
            cases hr : litReach cnf ⟨v, false⟩ ⟨v, true⟩
            · rw [hr] at hl; cases hl
            · rfl
          simpa [litNeg] using hft
        · dsimp only [Lit.eval, a] at hl
          rcases hf with htf | hft
          · simpa [litNeg] using htf
          · rw [hft] at hl; cases hl
      refine ⟨a, (CNF.eval_eq_true_iff cnf a).mpr fun C hC => ?_⟩
      have hlen := hk C hC
      rcases C with _ | ⟨l₁, _ | ⟨l₂, _ | _⟩⟩
      · exact False.elim (hcon.1 hC)
      · have he : (litNeg l₁, l₁) ∈ impEdges cnf := by
          dsimp only [impEdges]
          exact List.mem_flatMap.mpr ⟨[l₁], hC, List.mem_cons_self⟩
        have hr := litReach_of_edge cnf he
        by_contra hne
        have hf : l₁.eval a = false := Bool.eq_false_iff.mpr (by
          intro ht; apply hne; simp [Clause.eval, ht])
        have hr2 := heval_false l₁ hf
        rcases l₁ with ⟨v, (_ | _)⟩
        · exact hcon.2 v ⟨hr, hr2⟩
        · exact hcon.2 v ⟨hr2, hr⟩
      · by_contra hne
        have hf1 : l₁.eval a = false := Bool.eq_false_iff.mpr (by
          intro ht; apply hne; simp [Clause.eval, ht])
        have hf2 : l₂.eval a = false := Bool.eq_false_iff.mpr (by
          intro ht; apply hne; simp [Clause.eval, ht])
        have hr1 := heval_false l₁ hf1
        have hr2 := heval_false l₂ hf2
        have he1 : (litNeg l₁, l₂) ∈ impEdges cnf := by
          dsimp only [impEdges]
          exact List.mem_flatMap.mpr ⟨[l₁, l₂], hC, List.mem_cons_self⟩
        have he2 : (litNeg l₂, l₁) ∈ impEdges cnf := by
          dsimp only [impEdges]
          exact List.mem_flatMap.mpr ⟨[l₁, l₂], hC, List.mem_cons_of_mem _ List.mem_cons_self⟩
        have hback : litReach cnf (litNeg l₁) l₁ = true :=
          litReach_trans cnf (litReach_of_edge cnf he1)
            (litReach_trans cnf hr2 (litReach_of_edge cnf he2))
        rcases l₁ with ⟨v, (_ | _)⟩
        · exact hcon.2 v ⟨hback, hr1⟩
        · exact hcon.2 v ⟨hr1, hback⟩
      · simp at hlen
  | succ m ih =>
      intro cnf hk hcon hm
      by_cases hz : unforcedCount cnf ≤ m
      · exact ih cnf hk hcon hz
      · have hpos : 0 < unforcedCount cnf := by omega
        have hne : ((List.finRange n).filter fun v => !isVarForced cnf v) ≠ [] :=
          List.ne_nil_of_length_pos hpos
        obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ hne
        have hv_f : isVarForced cnf v = false := by
          have hb := (List.mem_filter.mp hv).2
          simpa using hb
        obtain ⟨hcon', hlt⟩ := consistent2SAT_add_unit hcon v hv_f
        have hk' : IsKCNF 2 n ([⟨v, true⟩] :: cnf) := by
          intro C hC
          rcases List.mem_cons.mp hC with rfl | hC'
          · simp
          · exact hk C hC'
        obtain ⟨a, ha⟩ := ih ([⟨v, true⟩] :: cnf) hk' hcon' (by omega)
        simp only [CNF.eval, List.all_cons, Bool.and_eq_true] at ha
        exact ⟨a, ha.2⟩

/-- **Constructive Krom `2`-SAT Criterion (`krom_2sat_implication_criterion`):**
A `2`-CNF `cnf : CNF n` is satisfiable iff `[] ∉ cnf` and no variable `v` simultaneously satisfies
`x_v →* ¬x_v` and `¬x_v →* x_v` in the `2 * n`-vertex directed implication graph. -/
theorem krom_2sat_implication_criterion {n : Nat} (cnf : CNF n) (hk : IsKCNF 2 n cnf) :
    (∃ a : F2Vec n, cnf.eval a = true) ↔
      ([] ∉ cnf ∧ ∀ v : Fin n,
        ¬ (litReach cnf ⟨v, true⟩ ⟨v, false⟩ = true ∧ litReach cnf ⟨v, false⟩ ⟨v, true⟩ = true)) := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨fun hnil => ?_, fun v ⟨h1, h2⟩ => ?_⟩
    · have hf := (CNF.eval_eq_true_iff cnf a).mp ha [] hnil
      cases hf
    · cases hav : a v with
      | true =>
          have hfa := litReach_eval_preserve cnf hk a ha h1 (by simp [Lit.eval, hav])
          simp [Lit.eval, hav] at hfa
      | false =>
          have htr := litReach_eval_preserve cnf hk a ha h2 (by simp [Lit.eval, hav])
          simp [Lit.eval, hav] at htr
  · intro hcon
    exact consistent2SAT_satisfiable_aux (unforcedCount cnf) cnf hk hcon (Nat.le_refl _)

/-- **Soundness and Completeness of `solve2SAT` (`solve2SAT_correct`):**
`solve2SAT cnf = true` iff `cnf` is satisfiable, constructively certifying why `2`-SAT lies in
`P` and why `ClockedSETH` must quantify over `∃ k ≥ 3`. -/
theorem solve2SAT_correct {n : Nat} (cnf : CNF n) (hk : IsKCNF 2 n cnf) :
    solve2SAT cnf = true ↔ ∃ a : F2Vec n, cnf.eval a = true := by
  rw [solve2SAT_eq_true_iff_consistent]
  exact (krom_2sat_implication_criterion cnf hk).symm

/-- Concrete executable witnesses verifying `solve2SAT` on a satisfiable `2`-CNF (`x₀ ∨ x₁`,
`¬x₀ ∨ x₁`) and an unsatisfiable `2`-CNF (`x₀ ∨ x₁`, `¬x₀ ∨ x₁`, `x₀ ∨ ¬x₁`, `¬x₀ ∨ ¬x₁`). -/
theorem witness_solve2SAT_exec :
    let l0T : Lit 2 := ⟨⟨0, by decide⟩, true⟩
    let l0F : Lit 2 := ⟨⟨0, by decide⟩, false⟩
    let l1T : Lit 2 := ⟨⟨1, by decide⟩, true⟩
    let l1F : Lit 2 := ⟨⟨1, by decide⟩, false⟩
    solve2SAT [[l0T, l1T], [l0F, l1T]] = true ∧
    solve2SAT [[l0T, l1T], [l0F, l1T], [l0T, l1F], [l0F, l1F]] = false := by
  decide

/-- Summary of Section 2 clocked anti-collapse, prefix-horizon blindness, `0`-CNF machine
inhabitedness, compiler positivity, and the polynomial-time `2`-SAT criterion. -/
theorem clocked_ksat_repair_and_anticollapse_summary :
    (∀ (p : BinaryMachine.Program) (n t : Nat), t ≤ n →
      ∀ (cnf₁ cnf₂ : CNF n),
        BinaryMachine.evaluate p (encodeCNFWord cnf₁) t =
          BinaryMachine.evaluate p (encodeCNFWord cnf₂) t) ∧
    (∀ {k : Nat}, 1 ≤ k → ∀ (A : ClockedKSATAlgo k) (n : Nat),
      1 ≤ A.timeBound n ∧ n < A.timeBound n * (2 + n + 1) ^ A.overheadDeg) ∧
    (∀ {k d : Nat}, 1 ≤ k → 1 ≤ d →
      ∀ (comp : ClockedBoundedDepthResXorSearchCompiler k d), 1 ≤ comp.coeff) ∧
    Nonempty (ClockedKSATAlgo 0) ∧
    (∀ {n : Nat} (cnf : CNF n), IsKCNF 2 n cnf →
      (solve2SAT cnf = true ↔ ∃ a : F2Vec n, cnf.eval a = true)) :=
  ⟨fun p n t ht cnf₁ cnf₂ => evaluate_encodeCNFWord_prefix_blind p n t ht cnf₁ cnf₂,
   fun hk A n => clockedKSAT_timeBound_pos hk A n,
   fun hk hd comp => clocked_compiler_coeff_pos hk hd comp,
   ⟨zeroSATClockedAlgo⟩,
   fun cnf hk => solve2SAT_correct cnf hk⟩

/-! ## Section 3: Repaired `ClockedSETH → 2^{(1-ε)n}` Transfer & `Res(⊕)` Synthesis -/

/-- **Repaired Efremenko–Itsykson (*CCC* 2025, `doi:10.4230/LIPIcs.CCC.2025.8`, `ECCC TR25-188`)
`ClockedSETH → 2^{(1-ε)n}` Bounded-Depth DAG `Res(⊕)` Lower Bound
(`clocked_ei25_seth_implies_bounded_depth_resxor_exp_lb`):**
Under `ClockedSETH`, for every depth `d : Nat` and every rational saving `ε = num / den ∈ (0, 1)`,
there exists **`k ≥ 3`** such that for every `ClockedBoundedDepthResXorSearchCompiler k d` and
every constant `C : Nat`, there exists an unsatisfiable `k`-CNF `cnf` on `n` variables whose EVERY
`LayeredResXorProof cnf d` satisfies `C * 2 ^ ((den - num) * n) < π.size ^ den`. -/
theorem clocked_ei25_seth_implies_bounded_depth_resxor_exp_lb
    (hSETH : ClockedSETH) (d num den : Nat) (hnum : 0 < num) (hnd : num < den) :
    ∃ k : Nat, 3 ≤ k ∧ (ClockedBoundedDepthResXorSearchCompiler k d → ∀ C : Nat,
      ∃ (n : Nat) (cnf : CNF n), IsKCNF k n cnf ∧ cnf.Unsatisfiable ∧
        ∀ π : LayeredResXorProof cnf d, C * 2 ^ ((den - num) * n) < π.size ^ den) := by
  obtain ⟨k, hk3, hk⟩ := hSETH num (2 * den) hnum (by omega)
  refine ⟨k, hk3, fun comp C => ?_⟩
  by_contra hno
  let S : Nat → Nat := fun n =>
    ((List.range (C * 2 ^ ((den - num) * n) + 1)).filter
      (fun s => decide (s ^ den ≤ C * 2 ^ ((den - num) * n)))).foldr max 0
  have hS_bound : ∀ n : Nat, (S n) ^ den ≤ C * 2 ^ ((den - num) * n) := by
    intro n
    dsimp only [S]
    have haux : ∀ (xs : List Nat),
        (∀ s ∈ xs, s ^ den ≤ C * 2 ^ ((den - num) * n)) →
        (xs.foldr max 0) ^ den ≤ C * 2 ^ ((den - num) * n) := by
      intro xs
      induction xs with
      | nil =>
          intro _
          have hden : 0 < den := by omega
          simp [Nat.zero_pow hden]
      | cons x xs ih =>
          intro hxs
          simp only [List.foldr_cons]
          by_cases hle : x ≤ xs.foldr max 0
          · rw [Nat.max_eq_right hle]
            exact ih fun y hy => hxs y (List.mem_cons_of_mem x hy)
          · rw [Nat.max_eq_left (Nat.le_of_not_le hle)]
            exact hxs x List.mem_cons_self
    exact haux _ fun s hs => of_decide_eq_true (List.mem_filter.mp hs).2
  have hS_ge : ∀ (n s : Nat), s ^ den ≤ C * 2 ^ ((den - num) * n) → s ≤ S n := by
    intro n s hs
    have hs_le : s ≤ C * 2 ^ ((den - num) * n) := by
      have h1 : s ≤ s ^ den := by
        cases den with
        | zero => omega
        | succ d' => exact Nat.le_self_pow (Nat.succ_ne_zero d') s
      exact Nat.le_trans h1 hs
    dsimp only [S]
    have hmem : s ∈ (List.range (C * 2 ^ ((den - num) * n) + 1)).filter
        (fun t => decide (t ^ den ≤ C * 2 ^ ((den - num) * n))) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hs⟩
    have hle_fold : ∀ (xs : List Nat), s ∈ xs → s ≤ xs.foldr max 0 := by
      intro xs
      induction xs with
      | nil => intro hm; cases hm
      | cons x xs ih =>
          intro hm
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact Nat.le_max_left _ _
          · exact Nat.le_trans (ih hm') (Nat.le_max_right _ _)
    exact hle_fold _ hmem
  have hex : ∀ {n : Nat} (cnf : CNF n), IsKCNF k n cnf → cnf.Unsatisfiable →
      ∃ π : LayeredResXorProof cnf d, π.size ≤ S n := by
    intro n cnf hkcnf hunsat
    by_contra hnone
    apply hno
    refine ⟨n, cnf, hkcnf, hunsat, fun π => ?_⟩
    by_contra hle
    apply hnone
    exact ⟨π, hS_ge n π.size (Nat.le_of_not_lt hle)⟩
  obtain ⟨A, hA⟩ := comp.compile S hex
  obtain ⟨M, hM⟩ := poly_le_const_mul_two_pow (comp.deg * (2 * den))
  let Cbig := comp.coeff ^ (2 * den) * M * (C ^ 2)
  obtain ⟨n, hn⟩ := hk A Cbig
  have hpoly : (comp.coeff * (n + 1) ^ comp.deg) ^ (2 * den) ≤
      comp.coeff ^ (2 * den) * M * 2 ^ (num * n) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
    have h1 := hM n
    have h2 : 2 ^ n ≤ 2 ^ (num * n) :=
      Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left n hnum)
    have h3 : (n + 1) ^ (comp.deg * (2 * den)) ≤ M * 2 ^ (num * n) :=
      Nat.le_trans h1 (Nat.mul_le_mul_left M h2)
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ h3
  have hS2 : (S n) ^ (2 * den) ≤ C ^ 2 * 2 ^ ((2 * den - 2 * num) * n) := by
    have h1 := Nat.pow_le_pow_left (hS_bound n) 2
    rw [← Nat.pow_mul, Nat.mul_comm den 2, Nat.mul_pow, ← Nat.pow_mul] at h1
    have hexp : (den - num) * n * 2 = (2 * den - 2 * num) * n := by
      have : (den - num) * 2 = 2 * den - 2 * num := by omega
      rw [Nat.mul_right_comm, this]
    rwa [hexp] at h1
  have hA2 : (A.timeBound n) ^ (2 * den) ≤ Cbig * 2 ^ ((2 * den - num) * n) := by
    calc (A.timeBound n) ^ (2 * den)
        ≤ (comp.coeff * (n + 1) ^ comp.deg * S n) ^ (2 * den) :=
          Nat.pow_le_pow_left (hA n) (2 * den)
      _ = (comp.coeff * (n + 1) ^ comp.deg) ^ (2 * den) * (S n) ^ (2 * den) :=
          Nat.mul_pow _ _ _
      _ ≤ (comp.coeff ^ (2 * den) * M * 2 ^ (num * n)) *
            (C ^ 2 * 2 ^ ((2 * den - 2 * num) * n)) :=
          Nat.mul_le_mul hpoly hS2
      _ = Cbig * (2 ^ (num * n) * 2 ^ ((2 * den - 2 * num) * n)) := by
          dsimp only [Cbig]
          rw [Nat.mul_assoc (comp.coeff ^ (2 * den) * M) (2 ^ (num * n)),
            Nat.mul_left_comm (2 ^ (num * n)) (C ^ 2), ← Nat.mul_assoc]
      _ = Cbig * 2 ^ ((2 * den - num) * n) := by
          rw [← Nat.pow_add]
          congr 2
          have : num + (2 * den - 2 * num) = 2 * den - num := by omega
          rw [← Nat.add_mul, this]
  omega

-- Helper: every clause of a valid `DAGResXorProof` evaluates to `true` under any satisfying `a`.
private theorem dagResXorStepsValid_eval_true {n : Nat} (cnf : CNF n) (a : F2Vec n)
    (ha : cnf.eval a = true) (prev : List (LinClause n))
    (hprev : ∀ C ∈ prev, C.eval a = true) :
    ∀ steps : List (DAGResXorStep n),
      dagResXorStepsValid cnf prev steps = true →
      ∀ s ∈ steps, s.clause.eval a = true := by
  intro steps
  induction steps generalizing prev with
  | nil => intro _ _ hs; cases hs
  | cons s rest ih =>
      intro hv s' hs'
      simp only [dagResXorStepsValid, Bool.and_eq_true] at hv
      have hs_eval : s.clause.eval a = true := by
        cases hst : s with
        | axiomClause C =>
            rw [hst] at hv
            have hC : C ∈ cnf := of_decide_eq_true hv.1
            have hCa := (CNF.eval_eq_true_iff cnf a).mp ha C hC
            dsimp only [DAGResXorStep.clause]
            rwa [eval_clauseToLinClause]
        | taut C S =>
            rw [hst] at hv
            exact isLinTautCert_sound hv.1 a
        | weaken j C W =>
            rw [hst] at hv
            dsimp only [DAGResXorStep.isValid] at hv
            cases hj : prev[j]? with
            | none => rw [hj] at hv; cases hv.1
            | some P =>
                rw [hj] at hv
                have hPm : P ∈ prev := List.mem_of_getElem? hj
                exact isLinWeakenCert_sound hv.1 (hprev P hPm)
        | resolve l iL iR C =>
            rw [hst] at hv
            dsimp only [DAGResXorStep.isValid] at hv
            cases hL : prev[iL]? with
            | none => rw [hL] at hv; cases hv.1
            | some CL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hv; cases hv.1
                | some CR =>
                    rw [hL, hR] at hv
                    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
                      Bool.or_eq_true] at hv
                    obtain ⟨⟨⟨hlL, hlR⟩, hsubL⟩, hsubR⟩ := hv.1
                    have hCLe := hprev CL (List.mem_of_getElem? hL)
                    have hCRe := hprev CR (List.mem_of_getElem? hR)
                    cases hla : l.eval a with
                    | true =>
                        obtain ⟨x, hxR, hxt⟩ := List.any_eq_true.mp hCRe
                        rcases hsubR x hxR with hneq | hmem
                        · rw [hneq, LinLit.eval_neg, hla] at hxt; cases hxt
                        · exact List.any_eq_true.mpr ⟨x, hmem, hxt⟩
                    | false =>
                        obtain ⟨x, hxL, hxt⟩ := List.any_eq_true.mp hCLe
                        rcases hsubL x hxL with heq | hmem
                        · rw [heq, hla] at hxt; cases hxt
                        · exact List.any_eq_true.mpr ⟨x, hmem, hxt⟩
      rcases List.mem_cons.mp hs' with rfl | hrest
      · exact hs_eval
      · refine ih (prev ++ [s.clause]) ?_ hv.2 s' hrest
        intro C hC
        rcases List.mem_append.mp hC with hC1 | hC2
        · exact hprev C hC1
        · simp only [List.mem_singleton] at hC2
          subst hC2; exact hs_eval

/-- **Stratified Embedding (`binaryDepthResXor_to_layeredResXor`):**
Every `BinaryDepthResXorProof cnf d` embeds into a `(d + 1)`-layer `LayeredResXorProof cnf (d + 1)`
by placing `cnf.map clauseToLinClause` in layer `0` and `(cnf.map clauseToLinClause)` plus all
steps of depth `≤ t` in layer `t + 1`, with total size bounded by
`(d + 2) * cnf.length + (d + 1) * π.proof.steps.length`. -/
theorem binaryDepthResXor_to_layeredResXor {n d : Nat} {cnf : CNF n}
    (π : BinaryDepthResXorProof cnf d) :
    ∃ π' : LayeredResXorProof cnf (d + 1),
      π'.size ≤ (d + 2) * cnf.length + (d + 1) * π.proof.steps.length := by
  let layersFn : Fin (d + 2) → List (LinClause n) := fun t =>
    match t.val with
    | 0 => cnf.map clauseToLinClause
    | k + 1 =>
        cnf.map clauseToLinClause ++
          ((List.finRange π.proof.steps.length).filter
            (fun i => decide (π.stepDepth i ≤ k))).map
            (fun i => (π.proof.steps[i.val]).clause)
  refine ⟨{
    layers := layersFn
    layer0_axioms := by
      intro C hC
      simp only [layersFn] at hC
      obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hC
      exact ⟨A, hA, rfl⟩
    layer_step := by
      intro t _ C hC a ha
      have ha_cnf : cnf.eval a = true := by
        refine (CNF.eval_eq_true_iff cnf a).mpr fun A hA => ?_
        have hmem_ax : clauseToLinClause A ∈ layersFn ⟨t, Nat.lt_succ_of_lt ‹_›⟩ := by
          cases t with
          | zero =>
              dsimp only [layersFn]
              exact List.mem_map.mpr ⟨A, hA, rfl⟩
          | succ _ =>
              dsimp only [layersFn]
              exact List.mem_append_left _ (List.mem_map.mpr ⟨A, hA, rfl⟩)
        have htrue := ha (clauseToLinClause A) hmem_ax
        rwa [eval_clauseToLinClause] at htrue
      have ha_all := dagResXorStepsValid_eval_true cnf a ha_cnf [] (fun _ h => by cases h)
        π.proof.steps π.proof.valid
      simp only [layersFn] at hC
      rcases List.mem_append.mp hC with hax | hst
      · obtain ⟨A, hA, rfl⟩ := List.mem_map.mp hax
        rw [eval_clauseToLinClause]
        exact (CNF.eval_eq_true_iff cnf a).mp ha_cnf A hA
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hst
        exact ha_all (π.proof.steps[i.val]) (List.getElem_mem i.isLt)
    final_nil := by
      have hlast_lt : π.proof.steps.length - 1 < π.proof.steps.length :=
        Nat.sub_lt (List.length_pos_of_ne_nil π.proof.nonempty) Nat.zero_lt_one
      let ilast : Fin π.proof.steps.length := ⟨π.proof.steps.length - 1, hlast_lt⟩
      have hcl : (π.proof.steps[ilast.val]).clause = [] := by
        rw [← List.getLast_eq_getElem π.proof.nonempty]
        exact π.proof.last_nil
      simp only [layersFn]
      refine List.mem_append_right _ ?_
      refine List.mem_map.mpr ⟨ilast, List.mem_filter.mpr ⟨List.mem_finRange ilast, ?_⟩, hcl⟩
      exact decide_eq_true (π.depth_le ilast)
  }, ?_⟩
  dsimp only [LayeredResXorProof.size]
  have htot := fin_filter_sum_le (fun t => (layersFn t).length) cnf.length
    (cnf.length + π.proof.steps.length)
    (by simp [layersFn])
    (fun t hnz => by
      cases ht0 : t.val with
      | zero => exact False.elim (hnz ht0)
      | succ k =>
          simp only [layersFn, ht0, List.length_append, List.length_map]
          have hlen_f := List.length_filter_le
            (fun i : Fin π.proof.steps.length => decide (π.stepDepth i ≤ k))
            (List.finRange π.proof.steps.length)
          rw [List.length_finRange] at hlen_f
          omega)
    (List.finRange (d + 1 + 1))
  obtain ⟨hz, hnz⟩ := fin_zero_filter_counts (d + 1)
  rw [hz, hnz, Nat.one_mul, Nat.mul_add] at htot
  have hmul : (d + 2) * cnf.length = cnf.length + (d + 1) * cnf.length := by
    rw [show d + 2 = 1 + (d + 1) by omega, Nat.add_mul, Nat.one_mul]
  rw [hmul]
  omega

/-- **Repaired Transfer & Witness Synthesis (`clocked_ei25_seth_and_unconditional_resxor_synthesis`):**
Unites:
1. `clocked_ei25_seth_implies_bounded_depth_resxor_exp_lb` (`ClockedSETH` with `k ≥ 3` →
   `2^{(1-ε)n}` `LayeredResXorProof` exponential lower bound on `ClockedBoundedDepthResXorSearchCompiler`);
2. Verified unconditional `Maj₅` `2`-stifling vs. `Maj₃` non-`2`-stifling sharpness
   (`maj5_two_stifle`, `maj3_not_two_stifle`) and `2`-pivot `𝔽₂` RREF lifting
   (`f2_two_pivot_stifling_solution`);
3. Alekseev–Itsykson (*STOC* 2025, `doi:10.1145/3717823.3718150`) Regular `Res(⊕)` `2^{3k}`
   bottleneck lower bound (`ai25_regularResXor_stifling_exp_lb`);
4. Unconditional binary-depth `pebMaj3CNF h` lower bound `h - 2 ≤ d`
   (`binary_depth_resxor_pebMaj3_lb`) paired with `binaryDepthResXor_to_layeredResXor`;
5. `DAG-Res(⊕)` `p`-simulation of `DAGRes` (`dagResXor_p_simulates_dagRes`), linear-size `GF(2)`
   refutation (`f2_inconsistent_linear_dagResXor_linear`), and executable finite witnesses. -/
theorem clocked_ei25_seth_and_unconditional_resxor_synthesis :
    (ClockedSETH → ∀ (d num den : Nat), 0 < num → num < den →
      ∃ k : Nat, 3 ≤ k ∧ (ClockedBoundedDepthResXorSearchCompiler k d → ∀ C : Nat,
        ∃ (n : Nat) (cnf : CNF n), IsKCNF k n cnf ∧ cnf.Unsatisfiable ∧
          ∀ π : LayeredResXorProof cnf d, C * 2 ^ ((den - num) * n) < π.size ^ den)) ∧
    ((∀ (b : Fin 5 → Bool) (s : Bool) (p₁ p₂ : Fin 5),
        (∀ j : Fin 5, j ≠ p₁ → j ≠ p₂ → b j = s) → maj5 b = s) ∧
      (∃ (b : Fin 3 → Bool) (s : Bool) (p₁ p₂ : Fin 3),
        (∀ j : Fin 3, j ≠ p₁ → j ≠ p₂ → b j = s) ∧ maj3 b ≠ s)) ∧
    (∀ {N : Nat} {B : List (Fin (5 * N) × LinLit (5 * N))}, IsRREF B →
      (∀ v : Fin N, blockPivotCount B v ≤ 2) → ∀ σ : Fin N → Bool,
      ∃ a : F2Vec (5 * N), (∀ pr ∈ B, pr.2.eval a = true) ∧
        ∀ v : Fin N, maj5 (fun j => a (maj5Var N v j)) = σ v) ∧
    (∀ {N k : Nat}, 3 * k ≤ 5 * N → ∀ {F : CNF N} (π : RegularResXorDAG (maj5LiftCNF F))
      (botNodes : List (Fin π.size)), botNodes.Nodup →
      (∀ a : F2Vec (5 * N), ∃ v ∈ botNodes, (π.clause v).eval a = false) →
      (∀ v ∈ botNodes, match rrefBuild (List.finRange (5 * N)) ((π.clause v).map LinLit.neg) with
        | none => True
        | some B => ∃ S_blk : List (Fin N), S_blk.Nodup ∧ k ≤ S_blk.length ∧
            ∀ b ∈ S_blk, 3 ≤ blockPivotCount B b) →
      2 ^ (3 * k) ≤ π.size) ∧
    (∀ (h d : Nat) (hh : 2 ≤ h), BinaryDepthResXorProof (pebMaj3CNF h (by omega)) d →
      h - 2 ≤ d) ∧
    (PSimulates dagResXorSystem dagResSystem ∧
      (∀ {n : Nat} (cnf : CNF n) (ls : List (Lit n)), (∀ l ∈ ls, [l] ∈ cnf) →
        isLinTautCert (ls.map fun l => (litToLinLit l).neg)
          (ls.map fun l => (litToLinLit l).neg) = true →
        ∃ π : DAGResXorProof cnf, π.size ≤ 2 * ls.length + 1)) ∧
    (BinaryMachine.evaluate zeroSATProg (encodeCNFWord ([] : CNF 0)) 2 = some true ∧
      BinaryMachine.evaluate zeroSATProg (encodeCNFWord ([[]] : CNF 0)) 2 = some false ∧
      maj5 (fun j => if j.val = 0 ∨ j.val = 1 then false else true) = true ∧
      maj3 (fun j => decide (j.val = 2)) = false) :=
  ⟨clocked_ei25_seth_implies_bounded_depth_resxor_exp_lb,
   ⟨maj5_two_stifle, maj3_not_two_stifle⟩,
   fun hB hp σ => f2_two_pivot_stifling_solution hB hp σ,
   fun {_ _} hk {_} π botNodes hnd hreach hbreak =>
     ai25_regularResXor_stifling_exp_lb hk π botNodes hnd hreach hbreak,
   binary_depth_resxor_pebMaj3_lb,
   ⟨dagResXor_p_simulates_dagRes,
    fun cnf ls hm ht => f2_inconsistent_linear_dagResXor_linear cnf ls hm ht⟩,
   ⟨witness_zeroSATProg_exec.1, witness_zeroSATProg_exec.2,
    witness_maj5_two_stifle_exec.1, witness_maj5_two_stifle_exec.2⟩⟩

end PNP.ClockedResXorSETHRepairCore
