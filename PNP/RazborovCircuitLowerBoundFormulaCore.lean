/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazborovUnprovabilityCore
import PNP.ProofComplexityGeneratorsCore
import PNP.KPTStudentTeacherCore
import PNP.NaturalProofsBarrier

/-!
# Razborov (1995) Core: Circuit Lower-Bound Formulas, Truth-Table Generators, and Split BA

This module formalizes the foundational syntactic, semantic, and proof-theoretic structures of
Alexander A. Razborov, *"Unprovability of Lower Bounds on Circuit Size in Certain Fragments of
Bounded Arithmetic"* (*Izvestiya: Mathematics* **59**(1):205–227, 1995,
`doi:10.1070/IM1995v059n01ABEH000009`), connecting them directly to the published bounded-arithmetic,
KPT witnessing, natural-proofs, and proof-complexity generator libraries.

## Main Contents

1. **Section 1 — Circuit Lower-Bound Statement `CircuitLB(f, s)` and Truth-Table Generator `TT_{n, s}`:**
   - Defines `CircuitLB n s f` ("every pure well-formed `n`-input circuit of at most `s` gates
     disagrees with the `2 ^ n`-bit truth table `f` on some `n`-bit input") and `InTTGenRange n s f`
     ("`f` lies in the range of the universal truth-table generator `TT_{n, s}`").
   - Proves exact equivalences (`circuitLB_iff_hardTruthTable`, `circuitLB_iff_not_in_ttGenRange`,
     `circuitLB_iff_tau_tautology`, `circuitLB_iff_ef_refutation`): for `1 ≤ s`,
     `CircuitLB n s f` is equivalent to `f.length = 2 ^ n ∧ ¬ InTTGenRange n s f`, to
     `HardTruthTable n s f`, and to tautologyhood / Extended Frege refutability of the
     `τ`-formula `τ(TT_{n, s})_f`.
   - Proves the quantitative Shannon / dual weak pigeonhole (`sWPHP`) counting bound
     (`swphp_ttGen_hard_table_count`, `swphp_ttGen_exists_circuitLB`): whenever `genInLen n s < 2 ^ n`,
     at least `2 ^ (2 ^ n) - 2 ^ (genInLen n s)` truth tables satisfy `CircuitLB n s f`.

2. **Section 2 — `KPT` Student–Teacher Witnessing and Bounded-Arithmetic Bridges:**
   - Formalizes `HerbrandCircuitLBWitness` (`k`-query Herbrand candidate tuples for `CircuitLB`) and
     `KPTCircuitLBStudent` (`k`-round adaptive Student–Teacher refuter games for `CircuitLB`),
     proving soundness (`kptCircuitLBStudent_implies_circuitLB`), embedding of Herbrand witnesses
     (`herbrandWitness_to_kptStudent`), and constant-Teacher collapse
     (`kptStudent_constTeacher_herbrand`).
   - Connects `ProofComplexityGenerators.KPTWins` on `universalTTGen n s` to `CircuitLB n s`
     (`ttGen_kptWins_extracts_circuitLB`), and bridges directly to published `PV₁`, `S¹₂`,
     and relativized `S¹₂(α)` witnessing theorems (`pv1_kpt_witnessing_bridge`,
     `s12_circuit_lb_refuter_bridge`, `rel_ba_circuit_lb_bridge`).

3. **Section 3 — Split Bounded Arithmetic (`SplitBAProof`) and Unconditional Feasible Interpolation:**
   - Formalizes Razborov's split bounded-arithmetic sequent calculus `SplitBAProof N Γ_L Γ_R Δ_L Δ_R`
     separating left-side target assertions (with bounded witness quantifiers) from right-side
     circuit/generator assertions, communicating exclusively through shared truth-table bit axioms.
   - Proves soundness (`splitBAProof_sound`) and **unconditional linear-size feasible Craig
     interpolation** (`extractInterpolant`, `extractInterpolant_sound`,
     `extractInterpolant_size_le`): every `SplitBAProof` of size `S` extracts a Boolean formula
     `I : TTFormula N` over the shared truth-table bits of size `≤ S` separating the left and right
     sides. Applied to `A(f) ; InTTGenRange(f) ⊢ ∅ ; ∅`, this extracts a useful truth-table
     formula rejecting every small circuit (`splitBA_circuitLB_extracts_useful_interpolant`).

## Scope Note

All results in this module are proved unconditionally about the explicitly defined circuit,
truth-table generator, bounded-arithmetic, and split-proof calculi. No cryptographic assumption
is made here (cryptographic PRG hypotheses are introduced explicitly in the companion engine
module), and no separation of `P` from `NP` is claimed.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.Razborov95Unprovability

open PNP.ConstructiveKarpLipton (Word wordsOfLen wordsOfLen_length wordsOfLen_nodup
  mem_wordsOfLen_iff evalPure evalTable circuitTable circuitTable_length map_evalTable_eq_of_length)
open PNP.RangeAvoidanceAndNktAsymmetry (IsPureCircuit MultiOutputCircuit evalMulti
  evalMulti_length IsStretchingGenerator genInLen universalTTGen universalTTGen_inLen
  universalTTGen_outputs_length IsAvoidSolution)
open PNP.AvoidAndIntuitionisticBounds (universalTTGen_avoid_iff_hard_truth_table)
open PNP.ProofComplexityGenerators (HardTruthTable FregeTautology tauFormula tauCNF
  tau_ttGen_iff_circuit_lower_bound ef_refutes_ttGen_iff_circuit_lower_bound
  Student KPTWins)
open PNP.ExtendedFregeTFNPWitnessing (EFProof)
open PNP.NaturalProofsBarrier (allTruthTables allTruthTables_length allTruthTables_nodup
  mem_allTruthTables_iff TruthTableProperty UsefulAgainstBitSize LargeDensity uniformHits)
open PNP.PV1BoundedArithmetic (PV1Func evalPV1Pure)
open PNP.BussS12Witnessing (S12Proof pairNat)
open PNP.RazborovUnprovability (circuitLBForm IsCircuitRefuter s12_circuit_lb_extracts_refuter
  relCircuitLBForm relSizeEscape rel_circuit_lb_window_barrier rel_circuit_lb_unprovable_in_s12Alpha)
open PNP.KPTStudentTeacherAndT12PLS (PV1KPTProof PV1StudentStrategy kpt_pv1_student_teacher_witnessing)

/-! ## Section 1: Circuit Lower-Bound Statement `CircuitLB(f, s)` and Truth-Table Generator `TT_{n, s}` -/

/-- **Circuit lower-bound statement `CircuitLB(f, s)`:** the `2 ^ n`-bit truth table `f` cannot be
computed by any pure well-formed `n`-input Boolean circuit with at most `s` gates, i.e., every such
circuit disagrees with `f` on at least one `n`-bit input `x`. -/
def CircuitLB (n s : Nat) (f : Word) : Prop :=
  f.length = 2 ^ n ∧
    ∀ C : PNP.OracleCircuit.Circuit,
      IsPureCircuit C → C.WellFormed → C.varCount = n → C.gates.length ≤ s →
        ∃ x : Word, x.length = n ∧ evalPure C x ≠ evalTable n f x

/-- **Range of the truth-table generator `TT_{n, s}`:** `f` is the output of the universal
truth-table generator `universalTTGen n s` on some circuit description of length
`(universalTTGen n s).inLen`. -/
def InTTGenRange (n s : Nat) (f : Word) : Prop :=
  ∃ desc : Word, desc.length = (universalTTGen n s).inLen ∧
    evalMulti (universalTTGen n s) desc = f

/-- Helper: two maps over a list disagree iff they disagree at some element of the list. -/
private theorem list_map_ne_iff_exists {α β : Type} (f g : α → β) :
    ∀ xs : List α, xs.map f ≠ xs.map g ↔ ∃ x ∈ xs, f x ≠ g x
  | [] => by simp
  | a :: tl => by
      constructor
      · intro hne
        by_cases ha : f a = g a
        · have htl : tl.map f ≠ tl.map g := fun h => hne (by simp [ha, h])
          obtain ⟨x, hx, hfx⟩ := (list_map_ne_iff_exists f g tl).mp htl
          exact ⟨x, List.mem_cons_of_mem a hx, hfx⟩
        · exact ⟨a, List.mem_cons_self, ha⟩
      · rintro ⟨x, hx, hne⟩ heq
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hne (List.cons.inj heq).1
        · exact ((list_map_ne_iff_exists f g tl).mpr ⟨x, hmem, hne⟩) (List.cons.inj heq).2

/-- A circuit's `2 ^ n`-bit truth table differs from a `2 ^ n`-bit word `f` iff they disagree on some
`n`-bit input `x`. -/
theorem circuitTable_ne_iff_exists_disagreement {n : Nat} {C : PNP.OracleCircuit.Circuit}
    {f : Word} (hf : f.length = 2 ^ n) :
    circuitTable n C ≠ f ↔ ∃ x : Word, x.length = n ∧ evalPure C x ≠ evalTable n f x := by
  conv_lhs => rw [← map_evalTable_eq_of_length hf]
  unfold circuitTable
  rw [list_map_ne_iff_exists (evalPure C) (evalTable n f) (wordsOfLen n)]
  constructor
  · rintro ⟨x, hx, hne⟩
    exact ⟨x, (mem_wordsOfLen_iff n x).mp hx, hne⟩
  · rintro ⟨x, hx, hne⟩
    exact ⟨x, (mem_wordsOfLen_iff n x).mpr hx, hne⟩

/-- `CircuitLB n s f` holds iff `f` has length `2 ^ n` and satisfies `HardTruthTable n s f`. -/
theorem circuitLB_iff_hardTruthTable (n s : Nat) (f : Word) :
    CircuitLB n s f ↔ f.length = 2 ^ n ∧ HardTruthTable n s f := by
  constructor
  · rintro ⟨hf, hlb⟩
    refine ⟨hf, ?_⟩
    rintro ⟨C, hpure, hwf, hvar, hsize, htab⟩
    obtain ⟨x, hx, hne⟩ := hlb C hpure hwf hvar hsize
    exact ((circuitTable_ne_iff_exists_disagreement hf).mpr ⟨x, hx, hne⟩) htab
  · rintro ⟨hf, hhard⟩
    refine ⟨hf, fun C hpure hwf hvar hsize => ?_⟩
    have hne : circuitTable n C ≠ f := fun htab => hhard ⟨C, hpure, hwf, hvar, hsize, htab⟩
    exact (circuitTable_ne_iff_exists_disagreement hf).mp hne

/-- `CircuitLB n s f` is equivalent to `f` solving the range-avoidance instance for `TT_{n, s}`. -/
theorem circuitLB_iff_avoid_ttGen (n s : Nat) (hs : 1 ≤ s) (f : Word) :
    CircuitLB n s f ↔ IsAvoidSolution (universalTTGen n s) f := by
  rw [circuitLB_iff_hardTruthTable, universalTTGen_avoid_iff_hard_truth_table n s hs f]
  rfl

/-- **`CircuitLB(f, s)` equals non-membership in the range of `TT_{n, s}`:** for `1 ≤ s`,
`CircuitLB n s f` holds iff `f` has length `2 ^ n` and lies outside `InTTGenRange n s`. -/
theorem circuitLB_iff_not_in_ttGenRange (n s : Nat) (hs : 1 ≤ s) (f : Word) :
    CircuitLB n s f ↔ f.length = 2 ^ n ∧ ¬ InTTGenRange n s f := by
  rw [circuitLB_iff_avoid_ttGen n s hs f]
  unfold IsAvoidSolution InTTGenRange
  rw [universalTTGen_outputs_length n s]
  constructor
  · rintro ⟨hf, hno⟩
    exact ⟨hf, fun ⟨desc, hlen, hev⟩ => hno desc hlen hev⟩
  · rintro ⟨hf, hno⟩
    exact ⟨hf, fun desc hlen hev => hno ⟨desc, hlen, hev⟩⟩

/-- **`CircuitLB(f, s)` equals tautologyhood of `τ(TT_{n, s})_f`:** for `1 ≤ s`,
`CircuitLB n s f` holds iff `f.length = 2 ^ n` and the propositional formula `tauFormula`
for `universalTTGen n s` at `f` is a Frege tautology. -/
theorem circuitLB_iff_tau_tautology (n s : Nat) (hs : 1 ≤ s) (f : Word) :
    CircuitLB n s f ↔
      f.length = 2 ^ n ∧ FregeTautology (tauFormula (universalTTGen n s) f) := by
  rw [circuitLB_iff_hardTruthTable]
  constructor
  · rintro ⟨hf, hhard⟩
    exact ⟨hf, (tau_ttGen_iff_circuit_lower_bound n s hs hf).mpr hhard⟩
  · rintro ⟨hf, htau⟩
    exact ⟨hf, (tau_ttGen_iff_circuit_lower_bound n s hs hf).mp htau⟩

/-- **`CircuitLB(f, s)` equals Extended Frege refutability of `τ(TT_{n, s})_f`:** for `1 ≤ s`,
`CircuitLB n s f` holds iff `f.length = 2 ^ n` and `tauCNF (universalTTGen n s) f` has an
Extended Frege refutation. -/
theorem circuitLB_iff_ef_refutation (n s : Nat) (hs : 1 ≤ s) (f : Word) :
    CircuitLB n s f ↔
      f.length = 2 ^ n ∧ Nonempty (EFProof (tauCNF (universalTTGen n s) f)) := by
  rw [circuitLB_iff_hardTruthTable]
  constructor
  · rintro ⟨hf, hhard⟩
    exact ⟨hf, (ef_refutes_ttGen_iff_circuit_lower_bound n s hs hf).mpr hhard⟩
  · rintro ⟨hf, hef⟩
    exact ⟨hf, (ef_refutes_ttGen_iff_circuit_lower_bound n s hs hf).mp hef⟩

/-- Monotonicity of `CircuitLB`: a circuit lower bound against size `s₂` implies every lower bound
against any smaller size `s₁ ≤ s₂`. -/
theorem circuitLB_mono_size {n s₁ s₂ : Nat} {f : Word} (hle : s₁ ≤ s₂)
    (h : CircuitLB n s₂ f) : CircuitLB n s₁ f :=
  ⟨h.1, fun C hpure hwf hvar hsize => h.2 C hpure hwf hvar (Nat.le_trans hsize hle)⟩

/-- Finite list of all outputs of `universalTTGen n s` over all circuit descriptions of length
`(universalTTGen n s).inLen`. -/
def ttGenImageList (n s : Nat) : List Word :=
  (wordsOfLen (universalTTGen n s).inLen).map (evalMulti (universalTTGen n s))

/-- The image list of `universalTTGen n s` has length `2 ^ (genInLen n s)`. -/
theorem ttGenImageList_length (n s : Nat) :
    (ttGenImageList n s).length = 2 ^ genInLen n s := by
  simp only [ttGenImageList, List.length_map, wordsOfLen_length, universalTTGen_inLen]

/-- Membership in `ttGenImageList n s` is equivalent to `InTTGenRange n s`. -/
theorem mem_ttGenImageList_iff (n s : Nat) (f : Word) :
    f ∈ ttGenImageList n s ↔ InTTGenRange n s f := by
  simp only [ttGenImageList, List.mem_map, mem_wordsOfLen_iff, InTTGenRange]

/-- Helper: removing one element from a nodup list reduces its length by at most `1`. -/
private theorem filter_ne_length_succ {α : Type} [DecidableEq α] (a : α) :
    ∀ xs : List α, xs.Nodup → xs.length ≤ (xs.filter (fun x => decide (x ≠ a))).length + 1
  | [], _ => by simp
  | y :: ys, hnd => by
      obtain ⟨hy_not, hys_nd⟩ := List.nodup_cons.mp hnd
      by_cases h : y = a
      · subst h
        have hkeep : ys.filter (fun x => decide (x ≠ y)) = ys :=
          List.filter_eq_self.mpr fun z hz => decide_eq_true (fun hzy => hy_not (hzy ▸ hz))
        have hcons : (y :: ys).filter (fun x => decide (x ≠ y)) =
            ys.filter (fun x => decide (x ≠ y)) := by
          simp [List.filter_cons]
        rw [hcons, hkeep, List.length_cons]
      · have hih := filter_ne_length_succ a ys hys_nd
        simp only [List.filter_cons, decide_eq_true h, ↓reduceIte, List.length_cons]
        omega

/-- Helper: filtering out elements of a list `ys` from a nodup list `xs` removes at most
`ys.length` elements. -/
private theorem nodup_length_le_filter_not_mem_add {α : Type} [DecidableEq α] :
    ∀ (ys xs : List α), xs.Nodup →
      xs.length ≤ (xs.filter (fun x => decide (x ∉ ys))).length + ys.length
  | [], xs, _ => by
      have : xs.filter (fun x => decide (x ∉ ([] : List α))) = xs :=
        List.filter_eq_self.mpr fun _ _ => decide_eq_true List.not_mem_nil
      simp [this]
  | a :: ys, xs, hnd => by
      have h1 : (xs.filter (fun x => decide (x ≠ a))).Nodup := hnd.filter _
      have h2 := nodup_length_le_filter_not_mem_add ys (xs.filter (fun x => decide (x ≠ a))) h1
      have h3 := filter_ne_length_succ a xs hnd
      have hfilt :
          (xs.filter (fun x => decide (x ≠ a))).filter (fun x => decide (x ∉ ys)) =
            xs.filter (fun x => decide (x ∉ a :: ys)) := by
        rw [List.filter_filter]
        refine List.filter_congr fun x _ => ?_
        by_cases hxa : x = a
        · subst hxa; simp
        · by_cases hxys : x ∈ ys <;> simp [hxa, hxys]
      rw [hfilt] at h2
      simp only [List.length_cons]
      omega

/-- **Quantitative Shannon / `sWPHP(TT_{n, s})` counting lower bound:** out of all `2 ^ (2 ^ n)`
Boolean truth tables on `n` variables, at most `2 ^ (genInLen n s)` lie in `InTTGenRange n s`,
so at least `2 ^ (2 ^ n) - 2 ^ (genInLen n s)` truth tables lie outside `InTTGenRange n s`. -/
theorem swphp_ttGen_hard_table_count (n s : Nat) :
    2 ^ (2 ^ n) ≤
      ((allTruthTables n).filter (fun f => decide (f ∉ ttGenImageList n s))).length +
        2 ^ genInLen n s := by
  have h := nodup_length_le_filter_not_mem_add (ttGenImageList n s) (allTruthTables n)
    (allTruthTables_nodup n)
  rw [allTruthTables_length, ttGenImageList_length] at h
  have heq :
      (allTruthTables n).filter (fun x =>
          @decide (x ∉ ttGenImageList n s)
            (@instDecidableNot _ (@List.instDecidableMemOfLawfulBEq _ instBEqOfDecidableEq _ _ _))) =
      (allTruthTables n).filter (fun f => decide (f ∉ ttGenImageList n s)) := by
    refine List.filter_congr fun x _ => ?_
    by_cases hx : x ∈ ttGenImageList n s <;> simp [hx]
  rwa [heq] at h

/-- **Shannon / `sWPHP(TT_{n, s})` existence of hard truth tables:** whenever `1 ≤ s` and
`genInLen n s < 2 ^ n` (so `universalTTGen n s` stretches), there exists a `2 ^ n`-bit truth
table `f` satisfying `CircuitLB n s f`. -/
theorem swphp_ttGen_exists_circuitLB (n s : Nat) (hs : 1 ≤ s)
    (hstretch : genInLen n s < 2 ^ n) :
    ∃ f : Word, CircuitLB n s f := by
  have hcnt := swphp_ttGen_hard_table_count n s
  have hpow : 2 ^ genInLen n s < 2 ^ (2 ^ n) :=
    Nat.pow_lt_pow_right (by omega : 1 < 2) hstretch
  have hpos : 0 < ((allTruthTables n).filter (fun f => decide (f ∉ ttGenImageList n s))).length :=
    by omega
  cases hlist : (allTruthTables n).filter (fun f => decide (f ∉ ttGenImageList n s)) with
  | nil => rw [hlist] at hpos; exact absurd hpos (Nat.not_lt_zero _)
  | cons f rest =>
      have hmem : f ∈ (allTruthTables n).filter (fun g => decide (g ∉ ttGenImageList n s)) := by
        rw [hlist]; exact List.mem_cons_self
      obtain ⟨hf_all, hf_not⟩ := List.mem_filter.mp hmem
      have hf_len : f.length = 2 ^ n := (mem_allTruthTables_iff n f).mp hf_all
      have hf_nmem : f ∉ ttGenImageList n s := of_decide_eq_true hf_not
      have hf_nrange : ¬ InTTGenRange n s f := fun hin =>
        hf_nmem ((mem_ttGenImageList_iff n s f).mpr hin)
      exact ⟨f, (circuitLB_iff_not_in_ttGenRange n s hs f).mpr ⟨hf_len, hf_nrange⟩⟩

/-! ## Section 2: `KPT` Student–Teacher Witnessing and Bounded-Arithmetic Bridges -/

/-- **Herbrand `k`-tuple witness for `CircuitLB(f, s)`:** maps each circuit `C` to a list of at
most `k` candidate `n`-bit inputs such that every pure well-formed size-`≤ s` circuit `C` errs
against `f` on at least one candidate input. -/
structure HerbrandCircuitLBWitness (n s k : Nat) (f : Word) where
  -- Candidate counterexample inputs proposed for circuit `C`.
  candidates : PNP.OracleCircuit.Circuit → List Word
  -- At most `k` candidates are proposed per circuit.
  card_le : ∀ C, (candidates C).length ≤ k
  -- Every candidate is an `n`-bit input.
  cand_len : ∀ C x, x ∈ candidates C → x.length = n
  -- For every small circuit `C`, at least one candidate catches an error against `f`.
  catches : ∀ C : PNP.OracleCircuit.Circuit,
    IsPureCircuit C → C.WellFormed → C.varCount = n → C.gates.length ≤ s →
      ∃ x ∈ candidates C, evalPure C x ≠ evalTable n f x

/-- A `HerbrandCircuitLBWitness` immediately certifies `CircuitLB n s f`. -/
theorem HerbrandCircuitLBWitness.to_circuitLB {n s k : Nat} {f : Word} (hf : f.length = 2 ^ n)
    (H : HerbrandCircuitLBWitness n s k f) : CircuitLB n s f := by
  refine ⟨hf, fun C hpure hwf hvar hsize => ?_⟩
  obtain ⟨x, hx, hne⟩ := H.catches C hpure hwf hvar hsize
  exact ⟨x, H.cand_len C x hx, hne⟩

/-- Run a `k`-round adaptive Student against a Teacher `T` on circuit `C`, collecting the list of
candidate inputs proposed across rounds `0, ..., r - 1`. -/
def kptCircuitTrace (move : PNP.OracleCircuit.Circuit → List Word → Word)
    (T : List Word → Word → Word) (C : PNP.OracleCircuit.Circuit) :
    Nat → List Word × List Word
  | 0 => ([], [])
  | r + 1 =>
      let (xs, hist) := kptCircuitTrace move T C r
      let x := move C hist
      let reply := T hist x
      (xs ++ [x], hist ++ [reply])

/-- `kptCircuitTrace` produces exactly `r` candidate inputs in `r` rounds. -/
theorem kptCircuitTrace_fst_length (move : PNP.OracleCircuit.Circuit → List Word → Word)
    (T : List Word → Word → Word) (C : PNP.OracleCircuit.Circuit) :
    ∀ r : Nat, (kptCircuitTrace move T C r).1.length = r
  | 0 => rfl
  | r + 1 => by
      simp only [kptCircuitTrace, List.length_append, List.length_singleton,
        kptCircuitTrace_fst_length move T C r]

/-- **`k`-round KPT Student–Teacher witnessing protocol for `CircuitLB(f, s)`:** in each round,
the Student inspects the circuit `C` and prior Teacher replies `hist` to propose a candidate
input `x ∈ {0,1}^n`; the Student wins against every Teacher `T` if at least one of its `k`
proposed inputs witnesses `evalPure C x ≠ evalTable n f x`. -/
structure KPTCircuitLBStudent (n s : Nat) (f : Word) where
  -- Round bound `k`.
  rounds : Nat
  -- Adaptive Student move function.
  move : PNP.OracleCircuit.Circuit → List Word → Word
  -- Every proposed candidate has length `n`.
  move_len : ∀ C hist, (move C hist).length = n
  -- Winning condition against every Teacher `T` and every small circuit `C`.
  wins : ∀ C : PNP.OracleCircuit.Circuit,
    IsPureCircuit C → C.WellFormed → C.varCount = n → C.gates.length ≤ s →
      ∀ T : List Word → Word → Word,
        ∃ x ∈ (kptCircuitTrace move T C rounds).1, evalPure C x ≠ evalTable n f x

/-- Every candidate produced during `kptCircuitTrace` has length `n` when `move` does. -/
theorem mem_kptCircuitTrace_len {n : Nat}
    (move : PNP.OracleCircuit.Circuit → List Word → Word)
    (hlen : ∀ C hist, (move C hist).length = n)
    (T : List Word → Word → Word) (C : PNP.OracleCircuit.Circuit) :
    ∀ r x, x ∈ (kptCircuitTrace move T C r).1 → x.length = n
  | 0, _, hx => by simp [kptCircuitTrace] at hx
  | r + 1, x, hx => by
      simp only [kptCircuitTrace, List.mem_append, List.mem_singleton] at hx
      rcases hx with hprev | rfl
      · exact mem_kptCircuitTrace_len move hlen T C r x hprev
      · exact hlen C _

/-- Any winning `KPTCircuitLBStudent` certifies `CircuitLB n s f`. -/
theorem KPTCircuitLBStudent.to_circuitLB {n s : Nat} {f : Word} (hf : f.length = 2 ^ n)
    (St : KPTCircuitLBStudent n s f) : CircuitLB n s f := by
  refine ⟨hf, fun C hpure hwf hvar hsize => ?_⟩
  obtain ⟨x, hx, hne⟩ := St.wins C hpure hwf hvar hsize (fun _ _ => [])
  exact ⟨x, mem_kptCircuitTrace_len St.move St.move_len (fun _ _ => []) C St.rounds x hx, hne⟩

/-- Fixing the trivial constant Teacher turns any `k`-round `KPTCircuitLBStudent` into a
`HerbrandCircuitLBWitness` with `k` candidates. -/
def KPTCircuitLBStudent.toHerbrand {n s : Nat} {f : Word}
    (St : KPTCircuitLBStudent n s f) : HerbrandCircuitLBWitness n s St.rounds f where
  candidates := fun C => (kptCircuitTrace St.move (fun _ _ => []) C St.rounds).1
  card_le := fun C => by rw [kptCircuitTrace_fst_length]
  cand_len := fun C x hx => mem_kptCircuitTrace_len St.move St.move_len _ C St.rounds x hx
  catches := fun C hpure hwf hvar hsize => St.wins C hpure hwf hvar hsize (fun _ _ => [])

/-- Helper: indexing a list of length `≤ k` at round `r = hist.length` yields a non-adaptive
`k`-round KPT Student whose trace contains all elements of the list. -/
private theorem mem_kptCircuitTrace_of_list (n : Nat)
    (cands : PNP.OracleCircuit.Circuit → List Word)
    (T : List Word → Word → Word) (C : PNP.OracleCircuit.Circuit) :
    let move : PNP.OracleCircuit.Circuit → List Word → Word :=
      fun C' hist => (cands C').getD hist.length (List.replicate n false)
    ∀ r : Nat, (kptCircuitTrace move T C r).2.length = r ∧
      ∀ j : Nat, j < r →
        (cands C).getD j (List.replicate n false) ∈ (kptCircuitTrace move T C r).1 := by
  intro move r
  induction r with
  | zero => exact ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | succ r ih =>
      obtain ⟨h2len, hmem⟩ := ih
      constructor
      · simp only [kptCircuitTrace, List.length_append, List.length_singleton, h2len]
      · intro j hjr
        simp only [kptCircuitTrace, List.mem_append, List.mem_singleton]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjr with hlt | rfl
        · exact Or.inl (hmem j hlt)
        · right
          dsimp only [move]
          rw [h2len]

/-- Every `HerbrandCircuitLBWitness` embeds into a `KPTCircuitLBStudent` with the same round bound. -/
def HerbrandCircuitLBWitness.toKPTStudent {n s k : Nat} {f : Word}
    (H : HerbrandCircuitLBWitness n s k f) : KPTCircuitLBStudent n s f where
  rounds := k
  move := fun C hist => (H.candidates C).getD hist.length (List.replicate n false)
  move_len := fun C hist => by
    by_cases h : hist.length < (H.candidates C).length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]
      exact H.cand_len C _ (List.getElem_mem h)
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt h), Option.getD_none,
        List.length_replicate]
  wins := fun C hpure hwf hvar hsize T => by
    obtain ⟨x, hx, hne⟩ := H.catches C hpure hwf hvar hsize
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hx
    have hjk : j < k := Nat.lt_of_lt_of_le hj (H.card_le C)
    have htr := (mem_kptCircuitTrace_of_list n H.candidates T C k).2 j hjk
    have hget : (H.candidates C).getD j (List.replicate n false) = (H.candidates C).get ⟨j, hj⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]; rfl
    rw [hget] at htr
    exact ⟨_, htr, hne⟩

/-- Helper trace builder for playing a generator Student strategy against an inverter Teacher. -/
private def buildTTTrace (n s : Nat) (S : List Word → Word) (inv : Word → Word) : Nat → List Word
  | 0 => []
  | r + 1 =>
      let pre := buildTTTrace n s S inv r
      let cand := S pre
      let ans := if (inv cand).length = (universalTTGen n s).inLen then inv cand
        else List.replicate (universalTTGen n s).inLen false
      pre ++ [ans]

private theorem buildTTTrace_length (n s : Nat) (S : List Word → Word) (inv : Word → Word) :
    ∀ r : Nat, (buildTTTrace n s S inv r).length = r
  | 0 => rfl
  | r + 1 => by simp [buildTTTrace, buildTTTrace_length n s S inv r]

private theorem buildTTTrace_elem_len (n s : Nat) (S : List Word → Word) (inv : Word → Word) :
    ∀ (r : Nat) (x : Word), x ∈ buildTTTrace n s S inv r →
      x.length = (universalTTGen n s).inLen
  | 0, _, hx => by cases hx
  | r + 1, x, hx => by
      simp only [buildTTTrace, List.mem_append, List.mem_singleton] at hx
      rcases hx with hprev | rfl
      · exact buildTTTrace_elem_len n s S inv r x hprev
      · split_ifs with h
        · exact h
        · simp

private theorem buildTTTrace_take (n s : Nat) (S : List Word → Word) (inv : Word → Word) :
    ∀ (r i : Nat), i ≤ r → (buildTTTrace n s S inv r).take i = buildTTTrace n s S inv i
  | 0, i, hi => by cases Nat.eq_zero_of_le_zero hi; rfl
  | r + 1, i, hi => by
      rcases Nat.le_or_eq_of_le_succ hi with hle | rfl
      · simp only [buildTTTrace]
        rw [List.take_append_of_le_length (by rw [buildTTTrace_length]; exact hle)]
        exact buildTTTrace_take n s S inv r i hle
      · rw [List.take_of_length_le (by rw [buildTTTrace_length])]

private theorem buildTTTrace_getD (n s : Nat) (S : List Word → Word) (inv : Word → Word) :
    ∀ (r i : Nat), i < r →
      (buildTTTrace n s S inv r).getD i [] =
        (if (inv (S (buildTTTrace n s S inv i))).length = (universalTTGen n s).inLen
          then inv (S (buildTTTrace n s S inv i))
          else List.replicate (universalTTGen n s).inLen false)
  | 0, i, hi => absurd hi (Nat.not_lt_zero _)
  | r + 1, i, hi => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · simp only [buildTTTrace, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_left (by rw [buildTTTrace_length]; exact hlt)]
        simpa only [List.getD_eq_getElem?_getD] using buildTTTrace_getD n s S inv r i hlt
      · simp only [buildTTTrace, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (by rw [buildTTTrace_length]), buildTTTrace_length,
          Nat.sub_self]
        rfl

/-- **Truth-table generator KPT Student extracts `CircuitLB`:** if a `k`-round generator Student
strategy `S : List Word → Word` wins `ProofComplexityGenerators.KPTWins (universalTTGen n s) k S`
(`1 ≤ s`) and always proposes `2 ^ n`-bit truth tables, then against any Teacher replying with
valid circuit descriptions (a `TT_{n, s}` inverter), at least one round produces a truth table
satisfying `CircuitLB n s f`. -/
theorem ttGen_kptWins_extracts_circuitLB (n s k : Nat) (hs : 1 ≤ s) (S : List Word → Word)
    (hwin : KPTWins (universalTTGen n s) k S)
    (hlen : ∀ pre : List Word, (S pre).length = 2 ^ n)
    (inv : Word → Word)
    (hinv : ∀ y : Word, InTTGenRange n s y →
      (inv y).length = (universalTTGen n s).inLen ∧ evalMulti (universalTTGen n s) (inv y) = y) :
    ∃ (xs : List Word), xs.length = k ∧
      ∃ i : Nat, i < k ∧ CircuitLB n s (S (xs.take i)) := by
  obtain ⟨i, hik, hne⟩ :=
    hwin (buildTTTrace n s S inv k) (buildTTTrace_length n s S inv k)
      (buildTTTrace_elem_len n s S inv k)
  refine ⟨buildTTTrace n s S inv k, buildTTTrace_length n s S inv k, i, hik, ?_⟩
  rw [circuitLB_iff_not_in_ttGenRange n s hs]
  refine ⟨hlen _, ?_⟩
  intro hin
  obtain ⟨hilen, hiev⟩ := hinv (S ((buildTTTrace n s S inv k).take i)) hin
  rw [buildTTTrace_take n s S inv k i (Nat.le_of_lt hik)] at hilen hiev
  have hget := buildTTTrace_getD n s S inv k i hik
  simp only [hilen, ↓reduceIte] at hget
  rw [hget, buildTTTrace_take n s S inv k i (Nat.le_of_lt hik)] at hne
  exact hne hiev

/-- **Bridge to published `PV₁` KPT Student–Teacher witnessing:** every `PV1KPTProof` of a
`∀x ∃y ∀z, target(x, y, z)` goal extracts a finite-round `PV₁` Student strategy winning against
every Teacher tuple. -/
theorem pv1_kpt_witnessing_bridge {b : Bool} {ctx : Nat}
    {Γ Δ : List (PNP.PV1BoundedArithmetic.PV1QFFormula b ctx)}
    {Θ : List (PNP.PV1BoundedArithmetic.PV1Term b ctx)}
    {target : PNP.PV1BoundedArithmetic.PV1QFFormula b (ctx + 2)}
    (π : PV1KPTProof b Γ Δ Θ target) :
    ∃ (k : Nat) (S : PV1StudentStrategy b ctx k),
      ∀ (α : PNP.PV1BoundedArithmetic.OracleFamily) (ρ : Fin ctx → Nat),
        (∀ γ ∈ Γ, PNP.PV1BoundedArithmetic.evalQF α ρ γ = true) →
        (∀ δ ∈ Δ, PNP.PV1BoundedArithmetic.evalQF α ρ δ = false) →
        ∀ zs : Fin k → Nat, S.WinsOnTuple α ρ target zs :=
  kpt_pv1_student_teacher_witnessing π

/-- **Bridge to published `S¹₂` explicit-function circuit-LB witnessing:** every `S¹₂` proof of
`circuitLBForm f sizeBd` extracts a `PV₁` refuter and clocked polynomial-time `BinaryMachine`
transducer refuting every circuit within `sizeBd`. -/
theorem s12_circuit_lb_refuter_bridge {f sizeBd : PV1Func false 1}
    (π : S12Proof [] [circuitLBForm f sizeBd]) :
    ∃ r : PV1Func false 1,
      IsCircuitRefuter (fun x => evalPV1Pure f (fun _ => x))
        (fun N => evalPV1Pure sizeBd (fun _ => N))
        (fun N C => evalPV1Pure r (fun _ => pairNat N C)) := by
  obtain ⟨r, hr, _⟩ := s12_circuit_lb_extracts_refuter π
  exact ⟨r, hr⟩

/-- **Bridge to published relativized `S¹₂(α)` circuit-LB unprovability:** if `zeroCircuitCode`
falls within `sizeBd N` for some `N`, then `S¹₂(α)` cannot prove `relCircuitLBForm (relSizeEscape sizeBd)`. -/
theorem rel_ba_circuit_lb_bridge (sizeBd : PV1Func false 1)
    (hsz : ∃ N : Nat, PNP.RazborovUnprovability.zeroCircuitCode ≤ evalPV1Pure sizeBd (fun _ => N)) :
    ¬ Nonempty (PNP.RelativizedBoundedArithmetic.S12AlphaProof 2 []
      [relCircuitLBForm (relSizeEscape sizeBd)]) :=
  rel_circuit_lb_unprovable_in_s12Alpha sizeBd hsz

/-! ## Section 3: Split Bounded Arithmetic (`SplitBAProof`) and Unconditional Feasible Interpolation -/

/-- Propositional Boolean formula over the `N` shared truth-table bits `f[0], ..., f[N - 1]`. -/
inductive TTFormula (N : Nat) : Type where
  -- Constant `false`.
  | ttFalse : TTFormula N
  -- Constant `true`.
  | ttTrue : TTFormula N
  -- Query bit `i` of the shared truth table `f`.
  | ttBit : Fin N → TTFormula N
  -- Boolean negation.
  | ttNeg : TTFormula N → TTFormula N
  -- Boolean conjunction.
  | ttAnd : TTFormula N → TTFormula N → TTFormula N
  -- Boolean disjunction.
  | ttOr : TTFormula N → TTFormula N → TTFormula N

/-- Evaluate a `TTFormula N` on a truth table `f : Word`. -/
def TTFormula.eval {N : Nat} : TTFormula N → Word → Bool
  | .ttFalse, _ => false
  | .ttTrue, _ => true
  | .ttBit i, f => PNP.OracleCircuit.lookup f i.val
  | .ttNeg φ, f => !(φ.eval f)
  | .ttAnd φ ψ, f => φ.eval f && ψ.eval f
  | .ttOr φ ψ, f => φ.eval f || ψ.eval f

/-- Formula size (number of constructors) of a `TTFormula N`. -/
def TTFormula.size {N : Nat} : TTFormula N → Nat
  | .ttFalse => 1
  | .ttTrue => 1
  | .ttBit _ => 1
  | .ttNeg φ => φ.size + 1
  | .ttAnd φ ψ => φ.size + ψ.size + 1
  | .ttOr φ ψ => φ.size + ψ.size + 1

/-- Finite disjunction of a list of `TTFormula N`s. -/
def ttBigOr {N : Nat} : List (TTFormula N) → TTFormula N
  | [] => .ttFalse
  | φ :: rest => .ttOr φ (ttBigOr rest)

/-- Finite conjunction of a list of `TTFormula N`s. -/
def ttBigAnd {N : Nat} : List (TTFormula N) → TTFormula N
  | [] => .ttTrue
  | φ :: rest => .ttAnd φ (ttBigAnd rest)

/-- `ttBigOr` evaluates to `true` iff some member formula evaluates to `true`. -/
theorem ttBigOr_eval_eq_true {N : Nat} (f : Word) :
    ∀ φs : List (TTFormula N), (ttBigOr φs).eval f = true ↔ ∃ φ ∈ φs, φ.eval f = true
  | [] => by simp [ttBigOr, TTFormula.eval]
  | φ :: rest => by
      simp only [ttBigOr, TTFormula.eval, Bool.or_eq_true, ttBigOr_eval_eq_true f rest]
      constructor
      · rintro (h | ⟨ψ, hψ, hev⟩)
        · exact ⟨φ, List.mem_cons_self, h⟩
        · exact ⟨ψ, List.mem_cons_of_mem φ hψ, hev⟩
      · rintro ⟨ψ, hψ, hev⟩
        rcases List.mem_cons.mp hψ with rfl | hmem
        · exact Or.inl hev
        · exact Or.inr ⟨ψ, hmem, hev⟩

/-- `ttBigOr` evaluates to `false` iff every member formula evaluates to `false`. -/
theorem ttBigOr_eval_eq_false {N : Nat} (f : Word) (φs : List (TTFormula N)) :
    (ttBigOr φs).eval f = false ↔ ∀ φ ∈ φs, φ.eval f = false := by
  constructor
  · intro h φ hφ
    cases hev : φ.eval f with
    | false => rfl
    | true =>
        have ht : (ttBigOr φs).eval f = true := (ttBigOr_eval_eq_true f φs).mpr ⟨φ, hφ, hev⟩
        rw [h] at ht; cases ht
  · intro hall
    cases hev : (ttBigOr φs).eval f with
    | false => rfl
    | true =>
        obtain ⟨φ, hφ, htrue⟩ := (ttBigOr_eval_eq_true f φs).mp hev
        rw [hall φ hφ] at htrue; cases htrue

/-- `ttBigAnd` evaluates to `true` iff every member formula evaluates to `true`. -/
theorem ttBigAnd_eval_eq_true {N : Nat} (f : Word) :
    ∀ φs : List (TTFormula N), (ttBigAnd φs).eval f = true ↔ ∀ φ ∈ φs, φ.eval f = true
  | [] => by simp [ttBigAnd, TTFormula.eval]
  | φ :: rest => by
      simp only [ttBigAnd, TTFormula.eval, Bool.and_eq_true, ttBigAnd_eval_eq_true f rest]
      constructor
      · rintro ⟨h1, h2⟩ ψ hψ
        rcases List.mem_cons.mp hψ with rfl | hmem
        · exact h1
        · exact h2 ψ hmem
      · intro hall
        exact ⟨hall φ List.mem_cons_self, fun ψ hψ => hall ψ (List.mem_cons_of_mem φ hψ)⟩

/-- `ttBigAnd` evaluates to `false` iff some member formula evaluates to `false`. -/
theorem ttBigAnd_eval_eq_false {N : Nat} (f : Word) (φs : List (TTFormula N)) :
    (ttBigAnd φs).eval f = false ↔ ∃ φ ∈ φs, φ.eval f = false := by
  constructor
  · intro h
    induction φs with
    | nil => simp [ttBigAnd, TTFormula.eval] at h
    | cons φ rest ih =>
        simp only [ttBigAnd, TTFormula.eval, Bool.and_eq_false_iff] at h
        rcases h with h1 | h2
        · exact ⟨φ, List.mem_cons_self, h1⟩
        · obtain ⟨ψ, hψ, hfalse⟩ := ih h2
          exact ⟨ψ, List.mem_cons_of_mem φ hψ, hfalse⟩
  · rintro ⟨φ, hφ, hfalse⟩
    cases hev : (ttBigAnd φs).eval f with
    | false => rfl
    | true =>
        have ht := (ttBigAnd_eval_eq_true f φs).mp hev φ hφ
        rw [hfalse] at ht; cases ht

/-- Size of `ttBigOr` equals `1` plus the sum of `φ.size + 1`. -/
theorem ttBigOr_size {N : Nat} :
    ∀ φs : List (TTFormula N),
      (ttBigOr φs).size = 1 + (φs.map (fun φ => φ.size + 1)).sum
  | [] => rfl
  | φ :: rest => by
      simp only [ttBigOr, TTFormula.size, List.map_cons, List.sum_cons, ttBigOr_size rest]
      omega

/-- Size of `ttBigAnd` equals `1` plus the sum of `φ.size + 1`. -/
theorem ttBigAnd_size {N : Nat} :
    ∀ φs : List (TTFormula N),
      (ttBigAnd φs).size = 1 + (φs.map (fun φ => φ.size + 1)).sum
  | [] => rfl
  | φ :: rest => by
      simp only [ttBigAnd, TTFormula.size, List.map_cons, List.sum_cons, ttBigAnd_size rest]
      omega

/-- Helper: list sum monotonicity for pointwise bounded functions. -/
private theorem list_sum_map_le {α : Type} (f g : α → Nat) (hle : ∀ a, f a ≤ g a) :
    ∀ xs : List α, (xs.map f).sum ≤ (xs.map g).sum
  | [] => Nat.le_refl 0
  | a :: rest => Nat.add_le_add (hle a) (list_sum_map_le f g hle rest)

/-- Family of `TTFormula (2 ^ n)` viewed as a `TruthTableProperty`. -/
def ttFormulaFamilyProp (φ : (n : Nat) → TTFormula (2 ^ n)) : TruthTableProperty :=
  fun n f => (φ n).eval f

/-- **One-sided formula in Razborov's split bounded arithmetic:** supports arbitrary side-local
semantic predicates (`atom`), shared truth-table bit queries (`bit`), Boolean connectives, and
bounded witness quantifiers (`existsB`, `forallB`). -/
inductive SideForm (N : Nat) : Type 1 where
  -- Side-local predicate on the truth table `f` (e.g., target specification or `InTTGenRange`).
  | atom : (Word → Prop) → SideForm N
  -- Shared truth-table bit assertion `f[i] = b`.
  | bit : Fin N → Bool → SideForm N
  -- Logical falsehood.
  | bot : SideForm N
  -- Logical truth.
  | top : SideForm N
  -- Negation.
  | neg : SideForm N → SideForm N
  -- Conjunction.
  | conj : SideForm N → SideForm N → SideForm N
  -- Disjunction.
  | disj : SideForm N → SideForm N → SideForm N
  -- Bounded existential quantifier `∃ m < B, body m`.
  | existsB : (B : Nat) → (Fin B → SideForm N) → SideForm N
  -- Bounded universal quantifier `∀ m < B, body m`.
  | forallB : (B : Nat) → (Fin B → SideForm N) → SideForm N

/-- Standard-model satisfaction of a `SideForm N` at truth table `f : Word`. -/
def SideForm.sat {N : Nat} (f : Word) : SideForm N → Prop
  | .atom P => P f
  | .bit i b => PNP.OracleCircuit.lookup f i.val = b
  | .bot => False
  | .top => True
  | .neg φ => ¬ φ.sat f
  | .conj φ ψ => φ.sat f ∧ ψ.sat f
  | .disj φ ψ => φ.sat f ∨ ψ.sat f
  | .existsB _ body => ∃ m, (body m).sat f
  | .forallB _ body => ∀ m, (body m).sat f

/-- **Split Bounded Arithmetic Sequent Calculus (`SplitBAProof`):** formalizes Razborov's (1995)
split sequent derivations `Γ_L ; Γ_R ⊢ Δ_L ; Δ_R` over a shared `N`-bit truth table `f`.
Left-only and right-only bounded-arithmetic reasoning (arbitrary valid side sequents, propositional
rules, bounded quantifiers, and side-pure cuts) are unrestricted, while cross-side interaction
occurs strictly through shared truth-table bit queries `bit i b`. -/
inductive SplitBAProof (N : Nat) :
    List (SideForm N) → List (SideForm N) →
    List (SideForm N) → List (SideForm N) → Type 1 where
  -- Left-only valid bounded-arithmetic axiom sequent.
  | leftAx {ΓL ΓR ΔL ΔR : List (SideForm N)}
      (hvalid : ∀ f : Word, (∀ φ ∈ ΓL, φ.sat f) → ∃ φ ∈ ΔL, φ.sat f) :
      SplitBAProof N ΓL ΓR ΔL ΔR
  -- Right-only valid bounded-arithmetic axiom sequent.
  | rightAx {ΓL ΓR ΔL ΔR : List (SideForm N)}
      (hvalid : ∀ f : Word, (∀ ψ ∈ ΓR, ψ.sat f) → ∃ ψ ∈ ΔR, ψ.sat f) :
      SplitBAProof N ΓL ΓR ΔL ΔR
  -- Left-to-right shared truth-table bit transfer: `[bit i b] ; [] ⊢ [] ; [bit i b]`.
  | bitBridgeLR (i : Fin N) (b : Bool) :
      SplitBAProof N [.bit i b] [] [] [.bit i b]
  -- Right-to-left shared truth-table bit transfer: `[] ; [bit i b] ⊢ [bit i b] ; []`.
  | bitBridgeRL (i : Fin N) (b : Bool) :
      SplitBAProof N [] [.bit i b] [.bit i b] []
  -- Structural weakening / subset monotonicity on both sides.
  | weak {ΓL ΓL' ΓR ΓR' ΔL ΔL' ΔR ΔR' : List (SideForm N)}
      (hΓL : ∀ φ ∈ ΓL, φ ∈ ΓL') (hΓR : ∀ ψ ∈ ΓR, ψ ∈ ΓR')
      (hΔL : ∀ φ ∈ ΔL, φ ∈ ΔL') (hΔR : ∀ ψ ∈ ΔR, ψ ∈ ΔR')
      (π : SplitBAProof N ΓL ΓR ΔL ΔR) :
      SplitBAProof N ΓL' ΓR' ΔL' ΔR'
  -- Left-side cut on formula `φ`.
  | cutLeft {ΓL ΓR ΔL ΔR : List (SideForm N)} (φ : SideForm N)
      (p₁ : SplitBAProof N ΓL ΓR (φ :: ΔL) ΔR)
      (p₂ : SplitBAProof N (φ :: ΓL) ΓR ΔL ΔR) :
      SplitBAProof N ΓL ΓR ΔL ΔR
  -- Right-side cut on formula `ψ`.
  | cutRight {ΓL ΓR ΔL ΔR : List (SideForm N)} (ψ : SideForm N)
      (p₁ : SplitBAProof N ΓL ΓR ΔL (ψ :: ΔR))
      (p₂ : SplitBAProof N ΓL (ψ :: ΓR) ΔL ΔR) :
      SplitBAProof N ΓL ΓR ΔL ΔR
  -- Left-side disjunction-left branching rule.
  | leftOrL {ΓL ΓR ΔL ΔR : List (SideForm N)} (φ ψ : SideForm N)
      (p₁ : SplitBAProof N (φ :: ΓL) ΓR ΔL ΔR)
      (p₂ : SplitBAProof N (ψ :: ΓL) ΓR ΔL ΔR) :
      SplitBAProof N (.disj φ ψ :: ΓL) ΓR ΔL ΔR
  -- Left-side conjunction-right branching rule.
  | leftAndR {ΓL ΓR ΔL ΔR : List (SideForm N)} (φ ψ : SideForm N)
      (p₁ : SplitBAProof N ΓL ΓR (φ :: ΔL) ΔR)
      (p₂ : SplitBAProof N ΓL ΓR (ψ :: ΔL) ΔR) :
      SplitBAProof N ΓL ΓR (.conj φ ψ :: ΔL) ΔR
  -- Left-side conjunction-left rule.
  | leftAndL {ΓL ΓR ΔL ΔR : List (SideForm N)} (φ ψ : SideForm N)
      (p : SplitBAProof N (φ :: ψ :: ΓL) ΓR ΔL ΔR) :
      SplitBAProof N (.conj φ ψ :: ΓL) ΓR ΔL ΔR
  -- Left-side disjunction-right rule.
  | leftOrR {ΓL ΓR ΔL ΔR : List (SideForm N)} (φ ψ : SideForm N)
      (p : SplitBAProof N ΓL ΓR (φ :: ψ :: ΔL) ΔR) :
      SplitBAProof N ΓL ΓR (.disj φ ψ :: ΔL) ΔR
  -- Left-side negation-left rule.
  | leftNegL {ΓL ΓR ΔL ΔR : List (SideForm N)} (φ : SideForm N)
      (p : SplitBAProof N ΓL ΓR (φ :: ΔL) ΔR) :
      SplitBAProof N (.neg φ :: ΓL) ΓR ΔL ΔR
  -- Left-side negation-right rule.
  | leftNegR {ΓL ΓR ΔL ΔR : List (SideForm N)} (φ : SideForm N)
      (p : SplitBAProof N (φ :: ΓL) ΓR ΔL ΔR) :
      SplitBAProof N ΓL ΓR (.neg φ :: ΔL) ΔR
  -- Left-side bounded existential-left rule (finite fan-in over `Fin B`).
  | leftExistsL {ΓL ΓR ΔL ΔR : List (SideForm N)} (B : Nat) (body : Fin B → SideForm N)
      (p : ∀ m : Fin B, SplitBAProof N (body m :: ΓL) ΓR ΔL ΔR) :
      SplitBAProof N (.existsB B body :: ΓL) ΓR ΔL ΔR
  -- Left-side bounded existential-right witness rule.
  | leftExistsR {ΓL ΓR ΔL ΔR : List (SideForm N)} (B : Nat) (body : Fin B → SideForm N)
      (m : Fin B) (p : SplitBAProof N ΓL ΓR (body m :: ΔL) ΔR) :
      SplitBAProof N ΓL ΓR (.existsB B body :: ΔL) ΔR
  -- Right-side disjunction-left branching rule.
  | rightOrL {ΓL ΓR ΔL ΔR : List (SideForm N)} (φ ψ : SideForm N)
      (p₁ : SplitBAProof N ΓL (φ :: ΓR) ΔL ΔR)
      (p₂ : SplitBAProof N ΓL (ψ :: ΓR) ΔL ΔR) :
      SplitBAProof N ΓL (.disj φ ψ :: ΓR) ΔL ΔR
  -- Right-side conjunction-right branching rule.
  | rightAndR {ΓL ΓR ΔL ΔR : List (SideForm N)} (φ ψ : SideForm N)
      (p₁ : SplitBAProof N ΓL ΓR ΔL (φ :: ΔR))
      (p₂ : SplitBAProof N ΓL ΓR ΔL (ψ :: ΔR)) :
      SplitBAProof N ΓL ΓR ΔL (.conj φ ψ :: ΔR)
  -- Right-side conjunction-left rule.
  | rightAndL {ΓL ΓR ΔL ΔR : List (SideForm N)} (φ ψ : SideForm N)
      (p : SplitBAProof N ΓL (φ :: ψ :: ΓR) ΔL ΔR) :
      SplitBAProof N ΓL (.conj φ ψ :: ΓR) ΔL ΔR
  -- Right-side disjunction-right rule.
  | rightOrR {ΓL ΓR ΔL ΔR : List (SideForm N)} (φ ψ : SideForm N)
      (p : SplitBAProof N ΓL ΓR ΔL (φ :: ψ :: ΔR)) :
      SplitBAProof N ΓL ΓR ΔL (.disj φ ψ :: ΔR)
  -- Right-side negation-left rule.
  | rightNegL {ΓL ΓR ΔL ΔR : List (SideForm N)} (ψ : SideForm N)
      (p : SplitBAProof N ΓL ΓR ΔL (ψ :: ΔR)) :
      SplitBAProof N ΓL (.neg ψ :: ΓR) ΔL ΔR
  -- Right-side negation-right rule.
  | rightNegR {ΓL ΓR ΔL ΔR : List (SideForm N)} (ψ : SideForm N)
      (p : SplitBAProof N ΓL (ψ :: ΓR) ΔL ΔR) :
      SplitBAProof N ΓL ΓR ΔL (.neg ψ :: ΔR)
  -- Right-side bounded existential-left rule (finite fan-in over `Fin B`).
  | rightExistsL {ΓL ΓR ΔL ΔR : List (SideForm N)} (B : Nat) (body : Fin B → SideForm N)
      (p : ∀ m : Fin B, SplitBAProof N ΓL (body m :: ΓR) ΔL ΔR) :
      SplitBAProof N ΓL (.existsB B body :: ΓR) ΔL ΔR
  -- Right-side bounded existential-right witness rule.
  | rightExistsR {ΓL ΓR ΔL ΔR : List (SideForm N)} (B : Nat) (body : Fin B → SideForm N)
      (m : Fin B) (p : SplitBAProof N ΓL ΓR ΔL (body m :: ΔR)) :
      SplitBAProof N ΓL ΓR ΔL (.existsB B body :: ΔR)

/-- Size of a `SplitBAProof` derivation tree. -/
def SplitBAProof.size {N : Nat} {ΓL ΓR ΔL ΔR : List (SideForm N)} :
    SplitBAProof N ΓL ΓR ΔL ΔR → Nat
  | .leftAx _ => 1
  | .rightAx _ => 1
  | .bitBridgeLR _ _ => 2
  | .bitBridgeRL _ _ => 2
  | .weak _ _ _ _ p => p.size + 1
  | .cutLeft _ p₁ p₂ => p₁.size + p₂.size + 1
  | .cutRight _ p₁ p₂ => p₁.size + p₂.size + 1
  | .leftOrL _ _ p₁ p₂ => p₁.size + p₂.size + 1
  | .leftAndR _ _ p₁ p₂ => p₁.size + p₂.size + 1
  | .leftAndL _ _ p => p.size + 1
  | .leftOrR _ _ p => p.size + 1
  | .leftNegL _ p => p.size + 1
  | .leftNegR _ p => p.size + 1
  | .leftExistsL B _ p => 1 + ((List.finRange B).map fun m => (p m).size + 1).sum
  | .leftExistsR _ _ _ p => p.size + 1
  | .rightOrL _ _ p₁ p₂ => p₁.size + p₂.size + 1
  | .rightAndR _ _ p₁ p₂ => p₁.size + p₂.size + 1
  | .rightAndL _ _ p => p.size + 1
  | .rightOrR _ _ p => p.size + 1
  | .rightNegL _ p => p.size + 1
  | .rightNegR _ p => p.size + 1
  | .rightExistsL B _ p => 1 + ((List.finRange B).map fun m => (p m).size + 1).sum
  | .rightExistsR _ _ _ p => p.size + 1

/-- **Constructive Craig / Feasible Interpolant Extraction for `SplitBAProof`:** extracts a
Boolean formula `I : TTFormula N` over the shared truth-table bits directly by structural
recursion on the split derivation (without `Classical.choice`). -/
def extractInterpolant {N : Nat} {ΓL ΓR ΔL ΔR : List (SideForm N)} :
    SplitBAProof N ΓL ΓR ΔL ΔR → TTFormula N
  | .leftAx _ => .ttFalse
  | .rightAx _ => .ttTrue
  | .bitBridgeLR i b => if b then .ttBit i else .ttNeg (.ttBit i)
  | .bitBridgeRL i b => if b then .ttNeg (.ttBit i) else .ttBit i
  | .weak _ _ _ _ p => extractInterpolant p
  | .cutLeft _ p₁ p₂ => .ttOr (extractInterpolant p₁) (extractInterpolant p₂)
  | .cutRight _ p₁ p₂ => .ttAnd (extractInterpolant p₁) (extractInterpolant p₂)
  | .leftOrL _ _ p₁ p₂ => .ttOr (extractInterpolant p₁) (extractInterpolant p₂)
  | .leftAndR _ _ p₁ p₂ => .ttOr (extractInterpolant p₁) (extractInterpolant p₂)
  | .leftAndL _ _ p => extractInterpolant p
  | .leftOrR _ _ p => extractInterpolant p
  | .leftNegL _ p => extractInterpolant p
  | .leftNegR _ p => extractInterpolant p
  | .leftExistsL B _ p => ttBigOr ((List.finRange B).map fun m => extractInterpolant (p m))
  | .leftExistsR _ _ _ p => extractInterpolant p
  | .rightOrL _ _ p₁ p₂ => .ttAnd (extractInterpolant p₁) (extractInterpolant p₂)
  | .rightAndR _ _ p₁ p₂ => .ttAnd (extractInterpolant p₁) (extractInterpolant p₂)
  | .rightAndL _ _ p => extractInterpolant p
  | .rightOrR _ _ p => extractInterpolant p
  | .rightNegL _ p => extractInterpolant p
  | .rightNegR _ p => extractInterpolant p
  | .rightExistsL B _ p => ttBigAnd ((List.finRange B).map fun m => extractInterpolant (p m))
  | .rightExistsR _ _ _ p => extractInterpolant p

/-- **Linear-size bound for split feasible interpolation:** the extracted truth-table interpolant
never exceeds the size of the `SplitBAProof` derivation. -/
theorem extractInterpolant_size_le {N : Nat} {ΓL ΓR ΔL ΔR : List (SideForm N)}
    (π : SplitBAProof N ΓL ΓR ΔL ΔR) :
    (extractInterpolant π).size ≤ π.size := by
  induction π with
  | leftAx _ => exact Nat.le_refl 1
  | rightAx _ => exact Nat.le_refl 1
  | bitBridgeLR i b =>
      cases b <;> simp [extractInterpolant, TTFormula.size, SplitBAProof.size]
  | bitBridgeRL i b =>
      cases b <;> simp [extractInterpolant, TTFormula.size, SplitBAProof.size]
  | weak _ _ _ _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | cutLeft _ _ _ ih₁ ih₂ =>
      simp only [extractInterpolant, TTFormula.size, SplitBAProof.size]; omega
  | cutRight _ _ _ ih₁ ih₂ =>
      simp only [extractInterpolant, TTFormula.size, SplitBAProof.size]; omega
  | leftOrL _ _ _ _ ih₁ ih₂ =>
      simp only [extractInterpolant, TTFormula.size, SplitBAProof.size]; omega
  | leftAndR _ _ _ _ ih₁ ih₂ =>
      simp only [extractInterpolant, TTFormula.size, SplitBAProof.size]; omega
  | leftAndL _ _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | leftOrR _ _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | leftNegL _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | leftNegR _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | leftExistsL B _ π ih =>
      simp only [extractInterpolant, SplitBAProof.size, ttBigOr_size, List.map_map]
      exact Nat.add_le_add_left
        (list_sum_map_le (fun m => (extractInterpolant (π m)).size + 1)
          (fun m => (π m).size + 1) (fun m => Nat.add_le_add_right (ih m) 1) (List.finRange B)) 1
  | leftExistsR _ _ _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | rightOrL _ _ _ _ ih₁ ih₂ =>
      simp only [extractInterpolant, TTFormula.size, SplitBAProof.size]; omega
  | rightAndR _ _ _ _ ih₁ ih₂ =>
      simp only [extractInterpolant, TTFormula.size, SplitBAProof.size]; omega
  | rightAndL _ _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | rightOrR _ _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | rightNegL _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | rightNegR _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)
  | rightExistsL B _ π ih =>
      simp only [extractInterpolant, SplitBAProof.size, ttBigAnd_size, List.map_map]
      exact Nat.add_le_add_left
        (list_sum_map_le (fun m => (extractInterpolant (π m)).size + 1)
          (fun m => (π m).size + 1) (fun m => Nat.add_le_add_right (ih m) 1) (List.finRange B)) 1
  | rightExistsR _ _ _ _ ih => exact Nat.le_trans ih (Nat.le_succ _)

/-- **Unconditional Feasible Craig Interpolation Theorem for Split Bounded Arithmetic
(`extractInterpolant_sound`):** for any `SplitBAProof N ΓL ΓR ΔL ΔR` and any truth table `f`:
1. if all left antecedents hold and all left succedents fail at `f`, then
   `(extractInterpolant π).eval f = true`;
2. if all right antecedents hold and all right succedents fail at `f`, then
   `(extractInterpolant π).eval f = false`. -/
theorem extractInterpolant_sound {N : Nat} {ΓL ΓR ΔL ΔR : List (SideForm N)}
    (π : SplitBAProof N ΓL ΓR ΔL ΔR) (f : Word) :
    ((∀ φ ∈ ΓL, φ.sat f) → (∀ φ ∈ ΔL, ¬ φ.sat f) → (extractInterpolant π).eval f = true) ∧
    ((∀ ψ ∈ ΓR, ψ.sat f) → (∀ ψ ∈ ΔR, ¬ ψ.sat f) → (extractInterpolant π).eval f = false) := by
  induction π with
  | leftAx hvalid =>
      refine ⟨fun hΓ hΔ => ?_, fun _ _ => rfl⟩
      obtain ⟨φ, hφ, hsat⟩ := hvalid f hΓ
      exact absurd hsat (hΔ φ hφ)
  | rightAx hvalid =>
      refine ⟨fun _ _ => rfl, fun hΓ hΔ => ?_⟩
      obtain ⟨ψ, hψ, hsat⟩ := hvalid f hΓ
      exact absurd hsat (hΔ ψ hψ)
  | bitBridgeLR i b =>
      refine ⟨fun hΓ _ => ?_, fun _ hΔ => ?_⟩
      · have hb : PNP.OracleCircuit.lookup f i.val = b := hΓ _ List.mem_cons_self
        cases b <;> simp [extractInterpolant, TTFormula.eval, hb]
      · have hnb : PNP.OracleCircuit.lookup f i.val ≠ b := hΔ _ List.mem_cons_self
        cases b <;> cases hval : PNP.OracleCircuit.lookup f i.val <;>
          simp_all [extractInterpolant, TTFormula.eval]
  | bitBridgeRL i b =>
      refine ⟨fun _ hΔ => ?_, fun hΓ _ => ?_⟩
      · have hnb : PNP.OracleCircuit.lookup f i.val ≠ b := hΔ _ List.mem_cons_self
        cases b <;> cases hval : PNP.OracleCircuit.lookup f i.val <;>
          simp_all [extractInterpolant, TTFormula.eval]
      · have hb : PNP.OracleCircuit.lookup f i.val = b := hΓ _ List.mem_cons_self
        cases b <;> simp [extractInterpolant, TTFormula.eval, hb]
  | weak hΓL hΓR hΔL hΔR _ ih =>
      exact ⟨fun hΓ hΔ => ih.1 (fun φ h => hΓ φ (hΓL φ h)) (fun φ h => hΔ φ (hΔL φ h)),
        fun hΓ hΔ => ih.2 (fun ψ h => hΓ ψ (hΓR ψ h)) (fun ψ h => hΔ ψ (hΔR ψ h))⟩
  | cutLeft φ _ _ ih₁ ih₂ =>
      refine ⟨fun hΓ hΔ => ?_, fun hΓ hΔ => ?_⟩
      · simp only [extractInterpolant, TTFormula.eval, Bool.or_eq_true]
        by_cases hφ : φ.sat f
        · exact Or.inr (ih₂.1 (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem; exact hφ; exact hΓ χ hmem) hΔ)
        · exact Or.inl (ih₁.1 hΓ (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem; exact hφ; exact hΔ χ hmem))
      · simp only [extractInterpolant, TTFormula.eval, ih₁.2 hΓ hΔ, ih₂.2 hΓ hΔ, Bool.or_self]
  | cutRight ψ _ _ ih₁ ih₂ =>
      refine ⟨fun hΓ hΔ => ?_, fun hΓ hΔ => ?_⟩
      · simp only [extractInterpolant, TTFormula.eval, ih₁.1 hΓ hΔ, ih₂.1 hΓ hΔ, Bool.and_self]
      · simp only [extractInterpolant, TTFormula.eval, Bool.and_eq_false_iff]
        by_cases hψ : ψ.sat f
        · exact Or.inr (ih₂.2 (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem; exact hψ; exact hΓ χ hmem) hΔ)
        · exact Or.inl (ih₁.2 hΓ (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem; exact hψ; exact hΔ χ hmem))
  | leftOrL φ ψ _ _ ih₁ ih₂ =>
      refine ⟨fun hΓ hΔ => ?_, fun hΓ hΔ => ?_⟩
      · simp only [extractInterpolant, TTFormula.eval, Bool.or_eq_true]
        rcases hΓ _ List.mem_cons_self with hφ | hψ
        · exact Or.inl (ih₁.1 (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hφ
            · exact hΓ χ (List.mem_cons_of_mem _ hmem)) hΔ)
        · exact Or.inr (ih₂.1 (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hψ
            · exact hΓ χ (List.mem_cons_of_mem _ hmem)) hΔ)
      · simp only [extractInterpolant, TTFormula.eval, ih₁.2 hΓ hΔ, ih₂.2 hΓ hΔ, Bool.or_self]
  | leftAndR φ ψ _ _ ih₁ ih₂ =>
      refine ⟨fun hΓ hΔ => ?_, fun hΓ hΔ => ?_⟩
      · simp only [extractInterpolant, TTFormula.eval, Bool.or_eq_true]
        have hnot : ¬ (φ.sat f ∧ ψ.sat f) := hΔ _ List.mem_cons_self
        by_cases hφ : φ.sat f
        · have hψ : ¬ ψ.sat f := fun h => hnot ⟨hφ, h⟩
          exact Or.inr (ih₂.1 hΓ (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hψ
            · exact hΔ χ (List.mem_cons_of_mem _ hmem)))
        · exact Or.inl (ih₁.1 hΓ (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hφ
            · exact hΔ χ (List.mem_cons_of_mem _ hmem)))
      · simp only [extractInterpolant, TTFormula.eval, ih₁.2 hΓ hΔ, ih₂.2 hΓ hΔ, Bool.or_self]
  | leftAndL φ ψ _ ih =>
      refine ⟨fun hΓ hΔ => ?_, ih.2⟩
      obtain ⟨hφ, hψ⟩ := hΓ _ List.mem_cons_self
      exact ih.1 (fun χ h => by
        rcases List.mem_cons.mp h with rfl | h1
        · exact hφ
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hψ
          · exact hΓ χ (List.mem_cons_of_mem _ h2)) hΔ
  | leftOrR φ ψ _ ih =>
      refine ⟨fun hΓ hΔ => ?_, ih.2⟩
      have hnot : ¬ (φ.sat f ∨ ψ.sat f) := hΔ _ List.mem_cons_self
      exact ih.1 hΓ (fun χ h => by
        rcases List.mem_cons.mp h with rfl | h1
        · exact fun hφ => hnot (Or.inl hφ)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact fun hψ => hnot (Or.inr hψ)
          · exact hΔ χ (List.mem_cons_of_mem _ h2))
  | leftNegL φ _ ih =>
      refine ⟨fun hΓ hΔ => ?_, ih.2⟩
      have hnot : ¬ φ.sat f := hΓ _ List.mem_cons_self
      exact ih.1 (fun χ h => hΓ χ (List.mem_cons_of_mem _ h)) (fun χ h => by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact hnot
        · exact hΔ χ hmem)
  | leftNegR φ _ ih =>
      refine ⟨fun hΓ hΔ => ?_, ih.2⟩
      have hnn : ¬ ¬ φ.sat f := hΔ _ List.mem_cons_self
      have hφ : φ.sat f := Classical.byContradiction hnn
      exact ih.1 (fun χ h => by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact hφ
        · exact hΓ χ hmem) (fun χ h => hΔ χ (List.mem_cons_of_mem _ h))
  | leftExistsL B body π ih =>
      refine ⟨fun hΓ hΔ => ?_, fun hΓ hΔ => ?_⟩
      · obtain ⟨m, hm⟩ := hΓ _ List.mem_cons_self
        refine (ttBigOr_eval_eq_true f _).mpr ⟨extractInterpolant (π m), ?_, ?_⟩
        · exact List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩
        · exact (ih m).1 (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hm
            · exact hΓ χ (List.mem_cons_of_mem _ hmem)) hΔ
      · refine (ttBigOr_eval_eq_false f _).mpr ?_
        intro χ hχ
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hχ
        exact (ih m).2 hΓ hΔ
  | leftExistsR B body m _ ih =>
      refine ⟨fun hΓ hΔ => ?_, ih.2⟩
      have hnot : ¬ ∃ k, (body k).sat f := hΔ _ List.mem_cons_self
      exact ih.1 hΓ (fun χ h => by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact fun hm => hnot ⟨m, hm⟩
        · exact hΔ χ (List.mem_cons_of_mem _ hmem))
  | rightOrL φ ψ _ _ ih₁ ih₂ =>
      refine ⟨fun hΓ hΔ => ?_, fun hΓ hΔ => ?_⟩
      · simp only [extractInterpolant, TTFormula.eval, ih₁.1 hΓ hΔ, ih₂.1 hΓ hΔ, Bool.and_self]
      · simp only [extractInterpolant, TTFormula.eval, Bool.and_eq_false_iff]
        rcases hΓ _ List.mem_cons_self with hφ | hψ
        · exact Or.inl (ih₁.2 (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hφ
            · exact hΓ χ (List.mem_cons_of_mem _ hmem)) hΔ)
        · exact Or.inr (ih₂.2 (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hψ
            · exact hΓ χ (List.mem_cons_of_mem _ hmem)) hΔ)
  | rightAndR φ ψ _ _ ih₁ ih₂ =>
      refine ⟨fun hΓ hΔ => ?_, fun hΓ hΔ => ?_⟩
      · simp only [extractInterpolant, TTFormula.eval, ih₁.1 hΓ hΔ, ih₂.1 hΓ hΔ, Bool.and_self]
      · simp only [extractInterpolant, TTFormula.eval, Bool.and_eq_false_iff]
        have hnot : ¬ (φ.sat f ∧ ψ.sat f) := hΔ _ List.mem_cons_self
        by_cases hφ : φ.sat f
        · have hψ : ¬ ψ.sat f := fun h => hnot ⟨hφ, h⟩
          exact Or.inr (ih₂.2 hΓ (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hψ
            · exact hΔ χ (List.mem_cons_of_mem _ hmem)))
        · exact Or.inl (ih₁.2 hΓ (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hφ
            · exact hΔ χ (List.mem_cons_of_mem _ hmem)))
  | rightAndL φ ψ _ ih =>
      refine ⟨ih.1, fun hΓ hΔ => ?_⟩
      obtain ⟨hφ, hψ⟩ := hΓ _ List.mem_cons_self
      exact ih.2 (fun χ h => by
        rcases List.mem_cons.mp h with rfl | h1
        · exact hφ
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact hψ
          · exact hΓ χ (List.mem_cons_of_mem _ h2)) hΔ
  | rightOrR φ ψ _ ih =>
      refine ⟨ih.1, fun hΓ hΔ => ?_⟩
      have hnot : ¬ (φ.sat f ∨ ψ.sat f) := hΔ _ List.mem_cons_self
      exact ih.2 hΓ (fun χ h => by
        rcases List.mem_cons.mp h with rfl | h1
        · exact fun hφ => hnot (Or.inl hφ)
        · rcases List.mem_cons.mp h1 with rfl | h2
          · exact fun hψ => hnot (Or.inr hψ)
          · exact hΔ χ (List.mem_cons_of_mem _ h2))
  | rightNegL ψ _ ih =>
      refine ⟨ih.1, fun hΓ hΔ => ?_⟩
      have hnot : ¬ ψ.sat f := hΓ _ List.mem_cons_self
      exact ih.2 (fun χ h => hΓ χ (List.mem_cons_of_mem _ h)) (fun χ h => by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact hnot
        · exact hΔ χ hmem)
  | rightNegR ψ _ ih =>
      refine ⟨ih.1, fun hΓ hΔ => ?_⟩
      have hnn : ¬ ¬ ψ.sat f := hΔ _ List.mem_cons_self
      have hψ : ψ.sat f := Classical.byContradiction hnn
      exact ih.2 (fun χ h => by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact hψ
        · exact hΓ χ hmem) (fun χ h => hΔ χ (List.mem_cons_of_mem _ h))
  | rightExistsL B body π ih =>
      refine ⟨fun hΓ hΔ => ?_, fun hΓ hΔ => ?_⟩
      · refine (ttBigAnd_eval_eq_true f _).mpr ?_
        intro χ hχ
        obtain ⟨m, _, rfl⟩ := List.mem_map.mp hχ
        exact (ih m).1 hΓ hΔ
      · obtain ⟨m, hm⟩ := hΓ _ List.mem_cons_self
        refine (ttBigAnd_eval_eq_false f _).mpr ⟨extractInterpolant (π m), ?_, ?_⟩
        · exact List.mem_map.mpr ⟨m, List.mem_finRange m, rfl⟩
        · exact (ih m).2 (fun χ h => by
            rcases List.mem_cons.mp h with rfl | hmem
            · exact hm
            · exact hΓ χ (List.mem_cons_of_mem _ hmem)) hΔ
  | rightExistsR B body m _ ih =>
      refine ⟨ih.1, fun hΓ hΔ => ?_⟩
      have hnot : ¬ ∃ k, (body k).sat f := hΔ _ List.mem_cons_self
      exact ih.2 hΓ (fun χ h => by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact fun hm => hnot ⟨m, hm⟩
        · exact hΔ χ (List.mem_cons_of_mem _ hmem))

/-- **Soundness of `SplitBAProof`:** every provable split sequent is valid on all truth tables `f`. -/
theorem splitBAProof_sound {N : Nat} {ΓL ΓR ΔL ΔR : List (SideForm N)}
    (π : SplitBAProof N ΓL ΓR ΔL ΔR) (f : Word)
    (hΓL : ∀ φ ∈ ΓL, φ.sat f) (hΓR : ∀ ψ ∈ ΓR, ψ.sat f) :
    (∃ φ ∈ ΔL, φ.sat f) ∨ (∃ ψ ∈ ΔR, ψ.sat f) := by
  by_contra hnone
  have hΔL : ∀ φ ∈ ΔL, ¬ φ.sat f := fun φ hφ hsat => hnone (Or.inl ⟨φ, hφ, hsat⟩)
  have hΔR : ∀ ψ ∈ ΔR, ¬ ψ.sat f := fun ψ hψ hsat => hnone (Or.inr ⟨ψ, hψ, hsat⟩)
  have h1 := (extractInterpolant_sound π f).1 hΓL hΔL
  have h2 := (extractInterpolant_sound π f).2 hΓR hΔR
  rw [h1] at h2
  cases h2

/-- Right-side split formula asserting that the shared `2 ^ n`-bit truth table lies in the range
of `TT_{n, s}` (equivalently, `¬ CircuitLB n s f` when `1 ≤ s` and `f.length = 2 ^ n`). -/
def rInTTGenRange (n s : Nat) : SideForm (2 ^ n) :=
  .atom (InTTGenRange n s)

/-- Right-side split formula asserting that the shared `2 ^ n`-bit truth table is computed by a
well-formed `n`-input `OracleCircuit.Circuit` of encoded bit-size `≤ S`. -/
def rHasBitSizeCircuit (n S : Nat) : SideForm (2 ^ n) :=
  .atom (fun f => ∃ C : PNP.OracleCircuit.Circuit,
    C.WellFormed ∧ C.varCount = n ∧ (PNP.OracleCircuit.encode C).length ≤ S ∧
    circuitTable n C = f)

/-- **Split Bounded-Arithmetic Proof of `CircuitLB(f, s)` from target premise `A`:** a split
refutation of `A` together with `rInTTGenRange n s`. -/
abbrev SplitCircuitLBProof (n s : Nat) (A : SideForm (2 ^ n)) : Type 1 :=
  SplitBAProof (2 ^ n) [A] [rInTTGenRange n s] [] []

/-- **Split Bounded-Arithmetic Proof of bit-size circuit lower bound from target premise `A`:**
a split refutation of `A` together with `rHasBitSizeCircuit n S`. -/
abbrev SplitBitSizeLBProof (n S : Nat) (A : SideForm (2 ^ n)) : Type 1 :=
  SplitBAProof (2 ^ n) [A] [rHasBitSizeCircuit n S] [] []

/-- **Split-proof soundness for `CircuitLB(f, s)`:** any `SplitCircuitLBProof n s A` certifies
that every `2 ^ n`-bit truth table satisfying `A` satisfies `CircuitLB n s f` (for `1 ≤ s`). -/
theorem splitCircuitLBProof_sound {n s : Nat} (hs : 1 ≤ s) {A : SideForm (2 ^ n)}
    (π : SplitCircuitLBProof n s A) {f : Word} (hf : f.length = 2 ^ n) (hA : A.sat f) :
    CircuitLB n s f := by
  rw [circuitLB_iff_not_in_ttGenRange n s hs f]
  refine ⟨hf, fun hin => ?_⟩
  have h := splitBAProof_sound π f
    (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hA)
    (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hin)
  rcases h with ⟨_, hmem, _⟩ | ⟨_, hmem, _⟩ <;> cases hmem

/-- **Split-proof interpolant extraction for `CircuitLB(f, s)`:** every `SplitCircuitLBProof n s A`
yields a Boolean formula `I : TTFormula (2 ^ n)` of size `≤ π.size` accepting every truth table
that satisfies `A` and rejecting every truth table in `InTTGenRange n s`. -/
theorem splitBA_circuitLB_extracts_useful_interpolant {n s : Nat} {A : SideForm (2 ^ n)}
    (π : SplitCircuitLBProof n s A) :
    let I := extractInterpolant π
    I.size ≤ π.size ∧
      (∀ f : Word, A.sat f → I.eval f = true) ∧
      (∀ f : Word, InTTGenRange n s f → I.eval f = false) := by
  refine ⟨extractInterpolant_size_le π, fun f hA => ?_, fun f hin => ?_⟩
  · exact (extractInterpolant_sound π f).1
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hA)
      (fun _ h => absurd h List.not_mem_nil)
  · exact (extractInterpolant_sound π f).2
      (fun ψ hψ => by rw [List.mem_singleton.mp hψ]; exact hin)
      (fun _ h => absurd h List.not_mem_nil)

/-- **Split-proof interpolant extraction for bit-size lower bounds:** any family of
`SplitBitSizeLBProof n (S n) (A n)` extracts a truth-table property `ttFormulaFamilyProp`
that is `UsefulAgainstBitSize` against `S` and accepts every truth table satisfying `A n`. -/
theorem splitBA_bitSizeLB_extracts_useful_property (S : Nat → Nat)
    (A : (n : Nat) → SideForm (2 ^ n))
    (π : (n : Nat) → SplitBitSizeLBProof n (S n) (A n)) :
    let I := fun n => extractInterpolant (π n)
    (∀ n, (I n).size ≤ (π n).size) ∧
      (∀ n f, (A n).sat f → (I n).eval f = true) ∧
      UsefulAgainstBitSize (ttFormulaFamilyProp I) S := by
  refine ⟨fun n => extractInterpolant_size_le (π n), fun n f hA => ?_, ⟨0, fun n _ C hwf hvar hsz => ?_⟩⟩
  · exact (extractInterpolant_sound (π n) f).1
      (fun φ hφ => by rw [List.mem_singleton.mp hφ]; exact hA)
      (fun _ h => absurd h List.not_mem_nil)
  · exact (extractInterpolant_sound (π n) (circuitTable n C)).2
      (fun ψ hψ => by
        rw [List.mem_singleton.mp hψ]
        exact ⟨C, hwf, hvar, hsz, rfl⟩)
      (fun _ h => absurd h List.not_mem_nil)

end PNP.Razborov95Unprovability
