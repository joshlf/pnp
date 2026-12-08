/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BeigelTaruiACCToSymPlusTheorem
import PNP.GHRWeightBoundMurogaCore
import PNP.MW18NQPNotInACC0AndCircuitSATCore
import PNP.WilliamsACC0Bridge

/-!
# Williams (`2014`) Depth Reduction: `SYM ∘ ACC⁰[m] ∘ THR → SYM ∘ SYM`

This module formalizes the circuit-translation foundation of Ryan Williams,
*New Algorithms and Lower Bounds for Circuits with Linear Threshold Gates*,
in *STOC '14*, pp. 654–663 (`doi:10.1145/2591796.2591858`):

1. **Concrete `SYM ∘ SYM` Model & Shattering the `SYM⁺` Monomial Barrier (`Section 1`):**
   - Defines `SymSubGate n` (symmetric predicate over positive variable wires, negated variable
     wires, and constant-one bias wires with explicit wire count `wireCount`) and `SymSymCircuit n`
     (a top symmetric predicate applied to the number of firing `SymSubGate n` bottom gates).
   - Embeds every depth-2 unweighted majority circuit `WilliamsACC0Bridge.MajMajCircuit n` into
     `SymSymCircuit n` (`majMajToSymSym`, `majMajToSymSym_eval`), showing `majMajParity n` lies in
     quadratic-wire `SYM ∘ SYM` (`majMajParity_in_symSym`) while any integer `PTF`/`SYM⁺` threshold
     gate computing `majMajParity n` requires degree `≥ n` (`majMajParity_breaks_symPlus_wall`).

2. **Beigel (`1994`) Base-`B` Symmetric Gate Packing (`Section 2`):**
   - Proves exact base-`B` digit recovery (`baseB_digit_recover`) in pure `Nat` and constructs
     `beigelPackedSymGate` collapsing an arbitrary Boolean combination `comb : (Fin t → Bool) → Bool`
     (in particular `AND_t`) of `t` symmetric gates of wire count `< B` into ONE `SymSubGate n` with
     `≤ B ^ t` wires (`beigelPackedSymGate_eval`, `beigelPackedSymGate_wireCount_le`).
   - Specializes this to `andOfSym_to_singleSym` and `symOfAndOfSym_to_symSym`.

3. **Muroga (`1971`) Weight Bound & Constructive `THR → AC⁰ ∘ SYM` Translation (`Section 3`):**
   - Constructs constant-depth (`≤ 7`) `AC⁰` carry-lookahead addition + constant-threshold
     comparison circuits `claAddCompareCircuit K T` and proves exact semantic correctness
     (`claAddCompareCircuit_eval`), validity (`claAddCompareCircuit_wf`), and depth bound
     (`claAddCompareCircuit_depth_le`) using only `{AND, OR, NOT}` gates.
   - Uses block-sliced symmetric gates (`V_r(x)` over `b = Nat.log 2 (n + 1) + 1` bit slices) to
     reduce any bounded-weight linear threshold gate (`ltfMaxWeight g' < 2 ^ W`) to two `K`-bit
     sums `E(x) + O(x)` evaluated in `AC⁰ ∘ SYM` (`ltfBoundedToAC0Sym`), and applies
     `PNP.GHRWeightBoundMurogaCore.muroga_theorem` to compile any `LinearThresholdGate` into a
     polynomial-size constant-depth `AC⁰ ∘ SYM` circuit (`thrGate_to_ac0Sym`).

4. **Williams (`2014`) Lemma 2.1 (`SYM ∘ ACC⁰[m] ∘ THR → SYM ∘ SYM`, `Section 4`):**
   - Composes `thrGate_to_ac0Sym`, `ACC⁰[m]` layer substitution (`acc0ThrToACC0Sym`),
     Beigel–Tarui `SYM ∘ ACC⁰[m] ⊆ SYM⁺` (`BeigelTarui.beigelTarui_sym_acc0_subset_symPlus`), and
     Beigel base-`B` packing (`beigelPackedSymGate`) to prove `williams14_sym_acc0_thr_to_sym_sym`
     and `williams14_acc0_thr_to_sym_sym`: every `SYM ∘ ACC⁰[m] ∘ THR` circuit compiles to an
     equivalent `SymSymCircuit n` of quasipolynomial size `2 ^ (polylog(s, n))` (without invoking
     `SymPlusCircuit` at the `THR`-bottom level).
-/

set_option autoImplicit false

namespace PNP.Williams14ACC0ThrToSymSymCore

open scoped BigOperators
open PNP.OracleCircuit (lookup)
open PNP.AC0ParityLowerBound (parityWord)
open PNP.WilliamsPolynomialMethod (monomialMask popcount wordToMask maskToWord)
open PNP.WilliamsACC0Bridge
open PNP.ThresholdAndNaturalProofsFrontier (LTFGate)
open PNP.MW18NQPNotInACC0AndCircuitSATCore (LinearThresholdGate weightedBitSum ACC0ThrCircuit)
open PNP.BeigelTarui (wordToFinVec finsetToMask maskToFinset monomialMask_finsetToMask
  popcount_eq_card_maskToFinset finsetToMask_maskToFinset beigelTarui_sym_acc0_subset_symPlus
  primePowerFactors)
open PNP.GHRWeightBoundMurogaCore (BoolVec bitInt bitReal RealLTF ltfMaxWeight
  ltf_weight_natAbs_le_maxWeight ltf_threshold_natAbs_le_maxWeight muroga_theorem
  ltfGate_weightedSum_eq_sum)

/-! ## Section 1: Concrete `SYM ∘ SYM` Circuits and Breaking the `SYM⁺` Wall -/

section SymSymModel

/-- Bottom-layer symmetric gate on `n` Boolean inputs, specified by multiplicities of positive
literals `posMult i`, negated literals `negMult i`, constant-one bias wires `constOnes`, and a
symmetric Boolean acceptance predicate `symFn : Nat → Bool` of the total true-wire count. -/
structure SymSubGate (n : Nat) where
  -- Number of parallel wires carrying positive literal `x_i`.
  posMult : Fin n → Nat
  -- Number of parallel wires carrying negated literal `¬x_i`.
  negMult : Fin n → Nat
  -- Number of constant-one bias wires entering the gate.
  constOnes : Nat
  -- Symmetric Boolean predicate evaluated on the total number of true wires.
  symFn : Nat → Bool

/-- Total number of non-false wires entering a `SymSubGate n`. -/
def SymSubGate.wireCount {n : Nat} (g : SymSubGate n) : Nat :=
  g.constOnes + ∑ i : Fin n, (g.posMult i + g.negMult i)

/-- Evaluates the integer sum of true input wires feeding `g : SymSubGate n` on `x : BoolVec n`. -/
def SymSubGate.evalSum {n : Nat} (g : SymSubGate n) (x : BoolVec n) : Nat :=
  g.constOnes + ∑ i : Fin n, ((if x i then g.posMult i else 0) + (if !(x i) then g.negMult i else 0))

/-- Evaluates `g : SymSubGate n` on `x : BoolVec n`. -/
def SymSubGate.eval {n : Nat} (g : SymSubGate n) (x : BoolVec n) : Bool :=
  g.symFn (g.evalSum x)

/-- Evaluates `g : SymSubGate n` on binary word `w : Word`. -/
def SymSubGate.evalWord {n : Nat} (g : SymSubGate n) (w : Word) : Bool :=
  g.eval (wordToFinVec (n := n) w)

/-- Always-bounded true-wire count: `g.evalSum x ≤ g.wireCount` on every input `x`. -/
theorem SymSubGate.evalSum_le_wireCount {n : Nat} (g : SymSubGate n) (x : BoolVec n) :
    g.evalSum x ≤ g.wireCount := by
  unfold SymSubGate.evalSum SymSubGate.wireCount
  refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ => ?_) _
  cases x i <;> simp

/-- Constant Boolean gate in `SymSubGate n` using zero variable or bias wires. -/
def SymSubGate.constGate (n : Nat) (b : Bool) : SymSubGate n where
  posMult _ := 0
  negMult _ := 0
  constOnes := 0
  symFn _ := b

/-- Evaluation of `SymSubGate.constGate`. -/
@[simp] theorem SymSubGate.constGate_eval (n : Nat) (b : Bool) (x : BoolVec n) :
    (SymSubGate.constGate n b).eval x = b := rfl

/-- Wire count of `SymSubGate.constGate` is `0`. -/
@[simp] theorem SymSubGate.constGate_wireCount (n : Nat) (b : Bool) :
    (SymSubGate.constGate n b).wireCount = 0 := by simp [SymSubGate.constGate, SymSubGate.wireCount]

/-- Depth-2 symmetric-of-symmetric (`SYM ∘ SYM`) circuit on `n` Boolean inputs: a top symmetric
predicate `topSym : Nat → Bool` evaluated on the count of firing `SymSubGate n` bottom gates. -/
structure SymSymCircuit (n : Nat) where
  -- Bottom layer of symmetric gates (each contributing one wire into the top gate).
  bottom : List (SymSubGate n)
  -- Top symmetric predicate applied to the number of bottom gates evaluating to `true`.
  topSym : Nat → Bool

/-- Total structural wire count of `C : SymSymCircuit n`: one wire per bottom gate plus the sum of
all bottom-layer wire counts. -/
def SymSymCircuit.wireCount {n : Nat} (C : SymSymCircuit n) : Nat :=
  C.bottom.length + (C.bottom.map SymSubGate.wireCount).sum

/-- Evaluates `C : SymSymCircuit n` on `x : BoolVec n`. -/
def SymSymCircuit.eval {n : Nat} (C : SymSymCircuit n) (x : BoolVec n) : Bool :=
  C.topSym (C.bottom.countP fun g => g.eval x)

/-- Evaluates `C : SymSymCircuit n` on binary word `w : Word`. -/
def SymSymCircuit.evalWord {n : Nat} (C : SymSymCircuit n) (w : Word) : Bool :=
  C.eval (wordToFinVec (n := n) w)

/-- Every bottom gate's wire count and the number of bottom gates are bounded by `C.wireCount`. -/
theorem SymSymCircuit.bottom_wireCount_le {n : Nat} (C : SymSymCircuit n) :
    C.bottom.length ≤ C.wireCount ∧ ∀ g ∈ C.bottom, g.wireCount ≤ C.wireCount := by
  refine ⟨Nat.le_add_right _ _, fun g hg => ?_⟩
  have hmem : g.wireCount ∈ C.bottom.map SymSubGate.wireCount := List.mem_map_of_mem hg
  have hle : g.wireCount ≤ (C.bottom.map SymSubGate.wireCount).sum := List.le_sum_of_mem hmem
  exact hle.trans (Nat.le_add_left _ _)

private def countPosLit (n : Nat) (lits : List MajLit) (i : Fin n) : Nat :=
  lits.countP fun l => decide (l = .posVar i.val)

private def countNegLit (n : Nat) (lits : List MajLit) (i : Fin n) : Nat :=
  lits.countP fun l => decide (l = .negVar i.val)

private def countOutRangeNeg (n : Nat) (lits : List MajLit) : Nat :=
  lits.countP fun l => match l with | .negVar k => decide (n ≤ k) | .const true => true | _ => false

/-- Compiles a weighted/literal majority subgate `(flipOut, lits)` over `n` inputs into an
equivalent `SymSubGate n`. -/
def majSubgateToSym (n : Nat) (flipOut : Bool) (lits : List MajLit) : SymSubGate n where
  posMult := countPosLit n lits
  negMult := countNegLit n lits
  constOnes := countOutRangeNeg n lits
  symFn s :=
    let res := decide (lits.length < 2 * s)
    if flipOut then !res else res

private theorem majLit_true_count_eq_sym_sum (n : Nat) (lits : List MajLit) (w : Word)
    (hw : w.length = n) :
    ((lits.map (MajLit.eval w)).filter (· == true)).length =
      countOutRangeNeg n lits +
        ∑ i : Fin n,
          ((if wordToFinVec (n := n) w i then countPosLit n lits i else 0) +
           (if !(wordToFinVec (n := n) w i) then countNegLit n lits i else 0)) := by
  induction lits with
  | nil => simp [countOutRangeNeg, countPosLit, countNegLit]
  | cons a ls ih =>
      have hhead : ((a :: ls).map (MajLit.eval w)).filter (· == true) =
          (if MajLit.eval w a then [true] else []) ++ (ls.map (MajLit.eval w)).filter (· == true) := by
        cases h : MajLit.eval w a <;> simp [h]
      have hlen_cons : (((a :: ls).map (MajLit.eval w)).filter (· == true)).length =
          (if MajLit.eval w a then 1 else 0) + ((ls.map (MajLit.eval w)).filter (· == true)).length := by
        rw [hhead, List.length_append]; cases MajLit.eval w a <;> simp
      rw [hlen_cons, ih]
      cases a with
      | const b =>
          cases b with
          | false => simp [MajLit.eval, countOutRangeNeg, countPosLit, countNegLit]
          | true => simp [MajLit.eval, countOutRangeNeg, countPosLit, countNegLit]; ring
      | posVar k =>
          have hpos_cons : ∀ i : Fin n, countPosLit n (.posVar k :: ls) i =
              countPosLit n ls i + (if i.val = k then 1 else 0) := fun i => by
            by_cases hik : i.val = k
            · simp [countPosLit, hik]
            · symm; simp [countPosLit, hik, Ne.symm hik]
          have hneg_cons : ∀ i : Fin n, countNegLit n (.posVar k :: ls) i = countNegLit n ls i :=
            fun i => by simp [countNegLit]
          have hsum_eq :
              (∑ i : Fin n, ((if wordToFinVec (n := n) w i then countPosLit n (.posVar k :: ls) i else 0) +
                (if !(wordToFinVec (n := n) w i) then countNegLit n (.posVar k :: ls) i else 0))) =
              (if k < n then (if lookup w k then 1 else 0) else 0) +
              ∑ i : Fin n, ((if wordToFinVec (n := n) w i then countPosLit n ls i else 0) +
                (if !(wordToFinVec (n := n) w i) then countNegLit n ls i else 0)) := by
            have hterm : ∀ i : Fin n,
                ((if wordToFinVec (n := n) w i then countPosLit n (.posVar k :: ls) i else 0) +
                  (if !(wordToFinVec (n := n) w i) then countNegLit n (.posVar k :: ls) i else 0)) =
                (if i.val = k then (if wordToFinVec (n := n) w i then 1 else 0) else 0) +
                ((if wordToFinVec (n := n) w i then countPosLit n ls i else 0) +
                  (if !(wordToFinVec (n := n) w i) then countNegLit n ls i else 0)) := fun i => by
              rw [hpos_cons i, hneg_cons i]; split_ifs <;> omega
            rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]; congr 1
            by_cases hk : k < n
            · simp only [hk, ↓reduceIte]
              have hpt : ∀ i : Fin n,
                  (if i.val = k then (if wordToFinVec (n := n) w i then 1 else 0) else 0) =
                  if i = ⟨k, hk⟩ then (if lookup w k then 1 else 0) else 0 := fun i => by
                by_cases hik : i = ⟨k, hk⟩
                · simp only [hik, Fin.val_mk, ↓reduceIte, wordToFinVec]
                · have hne : i.val ≠ k := fun h => hik (Fin.ext h); simp [hne, hik]
              rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_ite_eq']; simp
            · simp only [hk, ↓reduceIte]
              refine Finset.sum_eq_zero fun i _ => by simp [show i.val ≠ k from fun h => hk (h ▸ i.isLt)]
          have hlk : MajLit.eval w (.posVar k) = if k < n then lookup w k else false := by
            simp only [MajLit.eval]; split_ifs with hk
            · rfl
            · have : w[k]? = none := List.getElem?_eq_none (by omega); simp [lookup, this]
          simp only [countOutRangeNeg, List.countP_cons, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [hsum_eq, hlk]
          by_cases hkn : k < n
          · simp only [hkn, ↓reduceIte]
            cases lookup w k with | false => simp | true => simp; ring
          · simp only [hkn, ↓reduceIte, Bool.false_eq_true]; ring
      | negVar k =>
          have hpos_cons : ∀ i : Fin n, countPosLit n (.negVar k :: ls) i = countPosLit n ls i :=
            fun i => by simp [countPosLit]
          have hneg_cons : ∀ i : Fin n, countNegLit n (.negVar k :: ls) i =
              countNegLit n ls i + (if i.val = k then 1 else 0) := fun i => by
            by_cases hik : i.val = k
            · simp [countNegLit, hik]
            · symm; simp [countNegLit, hik, Ne.symm hik]
          have hsum_eq :
              (∑ i : Fin n, ((if wordToFinVec (n := n) w i then countPosLit n (.negVar k :: ls) i else 0) +
                (if !(wordToFinVec (n := n) w i) then countNegLit n (.negVar k :: ls) i else 0))) =
              (if k < n then (if !(lookup w k) then 1 else 0) else 0) +
              ∑ i : Fin n, ((if wordToFinVec (n := n) w i then countPosLit n ls i else 0) +
                (if !(wordToFinVec (n := n) w i) then countNegLit n ls i else 0)) := by
            have hterm : ∀ i : Fin n,
                ((if wordToFinVec (n := n) w i then countPosLit n (.negVar k :: ls) i else 0) +
                  (if !(wordToFinVec (n := n) w i) then countNegLit n (.negVar k :: ls) i else 0)) =
                (if i.val = k then (if !(wordToFinVec (n := n) w i) then 1 else 0) else 0) +
                ((if wordToFinVec (n := n) w i then countPosLit n ls i else 0) +
                  (if !(wordToFinVec (n := n) w i) then countNegLit n ls i else 0)) := fun i => by
              rw [hpos_cons i, hneg_cons i]; split_ifs <;> omega
            rw [Finset.sum_congr rfl (fun i _ => hterm i), Finset.sum_add_distrib]; congr 1
            by_cases hk : k < n
            · simp only [hk, ↓reduceIte]
              have hpt : ∀ i : Fin n,
                  (if i.val = k then (if !(wordToFinVec (n := n) w i) then 1 else 0) else 0) =
                  if i = ⟨k, hk⟩ then (if !(lookup w k) then 1 else 0) else 0 := fun i => by
                by_cases hik : i = ⟨k, hk⟩
                · simp only [hik, Fin.val_mk, ↓reduceIte, wordToFinVec]
                · have hne : i.val ≠ k := fun h => hik (Fin.ext h); simp [hne, hik]
              rw [Finset.sum_congr rfl (fun i _ => hpt i), Finset.sum_ite_eq']; simp
            · simp only [hk, ↓reduceIte]
              refine Finset.sum_eq_zero fun i _ => by simp [show i.val ≠ k from fun h => hk (h ▸ i.isLt)]
          have hlk : MajLit.eval w (.negVar k) = if k < n then !(lookup w k) else true := by
            simp only [MajLit.eval]; split_ifs with hk
            · rfl
            · have : w[k]? = none := List.getElem?_eq_none (by omega); simp [lookup, this]
          have hc_cons : countOutRangeNeg n (.negVar k :: ls) =
              countOutRangeNeg n ls + (if n ≤ k then 1 else 0) := by
            simp only [countOutRangeNeg, List.countP_cons, decide_eq_true_eq]
          rw [hc_cons, hsum_eq, hlk]
          by_cases hkn : k < n
          · have hnot : ¬ (n ≤ k) := by omega
            simp only [hkn, hnot, ↓reduceIte, Nat.add_zero]
            cases lookup w k with | false => simp; ring | true => simp
          · have hge : n ≤ k := by omega
            simp only [hkn, hge, ↓reduceIte, Nat.zero_add]; ring

/-- Exact wire-count bound on `majSubgateToSym`: at most `lits.length`. -/
theorem majSubgateToSym_wireCount_le (n : Nat) (flipOut : Bool) (lits : List MajLit) :
    (majSubgateToSym n flipOut lits).wireCount ≤ lits.length := by
  unfold majSubgateToSym SymSubGate.wireCount; dsimp only
  induction lits with
  | nil => simp [countOutRangeNeg, countPosLit, countNegLit]
  | cons a ls ih =>
      have hpos : ∀ i : Fin n, countPosLit n (a :: ls) i =
          countPosLit n ls i + (if a = .posVar i.val then 1 else 0) := fun i => by simp [countPosLit, List.countP_cons]
      have hneg : ∀ i : Fin n, countNegLit n (a :: ls) i =
          countNegLit n ls i + (if a = .negVar i.val then 1 else 0) := fun i => by simp [countNegLit, List.countP_cons]
      have hsum :
          (∑ i : Fin n, (countPosLit n (a :: ls) i + countNegLit n (a :: ls) i)) =
          (∑ i : Fin n, ((if a = .posVar i.val then 1 else 0) +
            (if a = .negVar i.val then 1 else 0))) +
          (∑ i : Fin n, (countPosLit n ls i + countNegLit n ls i)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_; rw [hpos i, hneg i]; omega
      rw [hsum]
      have hstep : (countOutRangeNeg n (a :: ls) - countOutRangeNeg n ls) +
          (∑ i : Fin n, ((if a = .posVar i.val then 1 else 0) +
            (if a = .negVar i.val then 1 else 0))) ≤ 1 := by
        cases a with
        | const b => cases b <;> simp [countOutRangeNeg]
        | posVar k =>
            have hc0 : countOutRangeNeg n (.posVar k :: ls) = countOutRangeNeg n ls := by simp [countOutRangeNeg]
            rw [hc0, Nat.sub_self, Nat.zero_add]
            have hpt : ∀ i : Fin n,
                ((if MajLit.posVar k = MajLit.posVar i.val then 1 else 0) +
                  (if MajLit.posVar k = MajLit.negVar i.val then 1 else 0)) =
                if i.val = k then 1 else 0 := fun i => by simp [eq_comm]
            rw [Finset.sum_congr rfl (fun i _ => hpt i)]
            by_cases hk : k < n
            · have hpt2 : ∀ i : Fin n, (if i.val = k then 1 else 0) = if i = ⟨k, hk⟩ then 1 else 0 := fun i => by
                by_cases hik : i = ⟨k, hk⟩
                · simp [hik]
                · have hne : i.val ≠ k := fun h => hik (Fin.ext h); simp [hne, hik]
              rw [Finset.sum_congr rfl (fun i _ => hpt2 i), Finset.sum_ite_eq']; simp
            · rw [Finset.sum_eq_zero fun i _ => by simp [show i.val ≠ k from fun h => hk (h ▸ i.isLt)]]; decide
        | negVar k =>
            have hpt : ∀ i : Fin n,
                ((if MajLit.negVar k = MajLit.posVar i.val then 1 else 0) +
                  (if MajLit.negVar k = MajLit.negVar i.val then 1 else 0)) =
                if i.val = k then 1 else 0 := fun i => by simp [eq_comm]
            rw [Finset.sum_congr rfl (fun i _ => hpt i)]
            have hc : countOutRangeNeg n (.negVar k :: ls) - countOutRangeNeg n ls =
                if n ≤ k then 1 else 0 := by simp [countOutRangeNeg, List.countP_cons]
            rw [hc]
            by_cases hk : k < n
            · have hnot : ¬ (n ≤ k) := by omega
              simp only [hnot, ↓reduceIte, Nat.zero_add]
              have hpt2 : ∀ i : Fin n, (if i.val = k then 1 else 0) = if i = ⟨k, hk⟩ then 1 else 0 := fun i => by
                by_cases hik : i = ⟨k, hk⟩
                · simp [hik]
                · have hne : i.val ≠ k := fun h => hik (Fin.ext h); simp [hne, hik]
              rw [Finset.sum_congr rfl (fun i _ => hpt2 i), Finset.sum_ite_eq']; simp
            · have hge : n ≤ k := by omega
              simp only [hge, ↓reduceIte]
              rw [Finset.sum_eq_zero fun i _ => by simp [show i.val ≠ k from fun h => hk (h ▸ i.isLt)]]
              simp
      have hc_le : countOutRangeNeg n ls ≤ countOutRangeNeg n (a :: ls) := by
        cases a with
        | const b => cases b <;> simp [countOutRangeNeg]
        | posVar _ => simp [countOutRangeNeg]
        | negVar _ => simp [countOutRangeNeg, List.countP_cons]
      simp only [List.length_cons]; omega

/-- Exact evaluation agreement for `majSubgateToSym`. -/
theorem majSubgateToSym_eval (n : Nat) (flipOut : Bool) (lits : List MajLit) (w : Word)
    (hw : w.length = n) :
    (majSubgateToSym n flipOut lits).evalWord w =
      if flipOut then !(evalMajWires (lits.map (MajLit.eval w)))
      else evalMajWires (lits.map (MajLit.eval w)) := by
  unfold SymSubGate.evalWord SymSubGate.eval SymSubGate.evalSum majSubgateToSym evalMajWires
  dsimp only
  rw [← majLit_true_count_eq_sym_sum n lits w hw, List.length_map]

/-- Compiles any depth-2 `MajMajCircuit n` into an equivalent `SymSymCircuit n`. -/
def majMajToSymSym {n : Nat} (C : MajMajCircuit n) : SymSymCircuit n where
  bottom := C.level1.map fun g => majSubgateToSym n g.1 g.2
  topSym c :=
    let padTrue := (C.topPad.filter (· == true)).length
    decide (C.level1.length + C.topPad.length < 2 * (c + padTrue))

private theorem list_filter_append_true_len (a b : List Bool) :
    ((a ++ b).filter (· == true)).length =
      (a.filter (· == true)).length + (b.filter (· == true)).length := by
  rw [List.filter_append, List.length_append]

private theorem list_filter_eq_true_countP {α : Type*} (l : List α) (f : α → Bool) :
    ((l.map f).filter (· == true)).length = l.countP f := by
  have hfn : (fun x : Bool => x == true) = id := by funext x; cases x <;> rfl
  rw [hfn]
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.filter_cons, List.countP_cons]
      cases h : f a
      · simp [ih]
      · simp [ih]

/-- **Exact `MAJ ∘ MAJ → SYM ∘ SYM` Translation (`majMajToSymSym_eval`):**
for every `w : Word` of length `n`, `(majMajToSymSym C).evalWord w = C.eval w`. -/
theorem majMajToSymSym_eval {n : Nat} (C : MajMajCircuit n) (w : Word) (hw : w.length = n) :
    (majMajToSymSym C).evalWord w = C.eval w := by
  unfold SymSymCircuit.evalWord SymSymCircuit.eval majMajToSymSym MajMajCircuit.eval evalMajWires
  dsimp only
  rw [List.length_append, List.length_map, list_filter_append_true_len,
    list_filter_eq_true_countP, List.countP_map, Function.comp_def]
  have hcongr : (C.level1.countP (fun g => (majSubgateToSym n g.1 g.2).eval (wordToFinVec (n := n) w))) =
      C.level1.countP (fun g =>
        if g.1 then !(decide ((g.2.map (MajLit.eval w)).length <
          2 * ((g.2.map (MajLit.eval w)).filter (· == true)).length))
        else decide ((g.2.map (MajLit.eval w)).length <
          2 * ((g.2.map (MajLit.eval w)).filter (· == true)).length)) := by
    refine List.countP_congr fun g _ => ?_
    exact Bool.eq_iff_iff.mp (majSubgateToSym_eval n g.1 g.2 w hw)
  congr 2
  rw [hcongr]

/-- General structural wire-count bound for `majMajToSymSym C`: bounded by
`C.level1.length + ∑ g ∈ C.level1, g.2.length`. -/
theorem majMajToSymSym_wireCount_le {n : Nat} (C : MajMajCircuit n) :
    (majMajToSymSym C).wireCount ≤ C.level1.length + (C.level1.map fun g => g.2.length).sum := by
  unfold SymSymCircuit.wireCount majMajToSymSym
  simp only [List.length_map]
  refine Nat.add_le_add_left ?_ _
  rw [List.map_map]
  induction C.level1 with
  | nil => simp
  | cons g gs ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      exact Nat.add_le_add (majSubgateToSym_wireCount_le n g.1 g.2) ih

/-- Direct linear-wire `SYM ∘ SYM` parity circuit (`n + 1` wires total) computing `parityWord`
via a single symmetric modulo-`2` gate. -/
def symSymParity (n : Nat) : SymSymCircuit n where
  bottom := [⟨fun _ => 1, fun _ => 0, 0, fun s => decide (s % 2 = 1)⟩]
  topSym c := decide (c = 1)

private theorem sum_if_wordToFinVec_eq_count :
    ∀ (w : Word) (n : Nat), w.length = n →
      (∑ i : Fin n, if wordToFinVec (n := n) w i then 1 else 0) = w.count true
  | [], 0, _ => by simp
  | _ :: _, 0, h => by simp at h
  | [], _ + 1, h => by simp at h
  | b :: bs, m + 1, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [Fin.sum_univ_succ]
      have hhead : wordToFinVec (n := m + 1) (b :: bs) 0 = b := rfl
      have htail_eq :
          (∑ i : Fin m, if wordToFinVec (n := m + 1) (b :: bs) i.succ then 1 else 0) =
          ∑ i : Fin m, if wordToFinVec (n := m) bs i then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ => rfl
      rw [hhead, htail_eq, sum_if_wordToFinVec_eq_count bs m h, List.count_cons]
      cases b
      · simp
      · simp; omega

private theorem foldl_xor_init_eq (init : Bool) (w : Word) :
    w.foldl xor init = xor init (parityWord w) := by
  induction w generalizing init with
  | nil => simp [parityWord]
  | cons b bs ih =>
      unfold parityWord
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor init b), ih b]
      cases init <;> cases b <;> cases parityWord bs <;> rfl

private theorem parityWord_eq_decide_count (w : Word) :
    parityWord w = decide (w.count true % 2 = 1) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      have hstep : parityWord (b :: bs) = xor b (parityWord bs) := by
        simpa [parityWord] using foldl_xor_init_eq b bs
      rw [hstep, ih, List.count_cons]
      cases b
      · simp
      · simp only [Bool.true_xor, beq_self_eq_true, ↓reduceIte]
        rcases Nat.mod_two_eq_zero_or_one (bs.count true) with h0 | h1
        · have : (bs.count true + 1) % 2 = 1 := by omega
          simp [h0, this]
        · have : (bs.count true + 1) % 2 = 0 := by omega
          simp [h1, this]

/-- **Linear-Wire `SYM ∘ SYM` Realization of `majMajParity n` (`majMajParity_in_symSym`):**
every `n`-bit parity function has an explicit `SymSymCircuit n` (`symSymParity n`) of wire count
`n + 1` agreeing pointwise with both `parityWord` and `(majMajParity n).eval`. -/
theorem majMajParity_in_symSym (n : Nat) :
    (symSymParity n).wireCount = n + 1 ∧
    ∀ w : Word, w.length = n →
      (symSymParity n).evalWord w = parityWord w ∧
      (symSymParity n).evalWord w = (majMajParity n).eval w := by
  refine ⟨?_, fun w hw => ?_⟩
  · unfold SymSymCircuit.wireCount symSymParity SymSubGate.wireCount
    simp; omega
  · have hm := (majMajParity_eval n).2 w hw
    have hsum :
        (∑ i : Fin n, ((if wordToFinVec (n := n) w i then 1 else 0) +
          if !(wordToFinVec (n := n) w i) then 0 else 0)) = w.count true := by
      simp only [ite_self, Nat.add_zero]
      exact sum_if_wordToFinVec_eq_count w n hw
    have hev : (symSymParity n).evalWord w = decide (w.count true % 2 = 1) := by
      unfold SymSymCircuit.evalWord SymSymCircuit.eval symSymParity SymSubGate.eval SymSubGate.evalSum
      simp only [Nat.zero_add, List.countP_cons, List.countP_nil, hsum]
      cases decide (w.count true % 2 = 1) <;> rfl
    rw [hev, ← parityWord_eq_decide_count w]
    exact ⟨rfl, hm.symm⟩

/-- **Breaking the `SYM⁺` Monomial Barrier (`majMajParity_breaks_symPlus_wall`):**
while `majMajParity n` is computed by a linear-wire `SymSymCircuit n` (`n + 1` wires),
any `IntPTF` (`SYM⁺` threshold) computing `majMajParity n` must have degree at least `n`
(`parity_ptf_requires_degree_n`), triggering `symPlus_degree_monomial_barrier` at `2^n` monomials.
Consequently, `SYM ∘ ACC⁰[m] ∘ THR → SYM ∘ SYM` escapes the `SYM⁺` monomial wall. -/
theorem majMajParity_breaks_symPlus_wall (n : Nat) :
    (∃ C : SymSymCircuit n,
      C.wireCount = n + 1 ∧
      ∀ w : Word, w.length = n → C.evalWord w = (majMajParity n).eval w) ∧
    (∀ P : IntPTF n,
      (∀ w : Word, w.length = n → P.evalMask (wordToMask w) = (majMajParity n).eval w) → n ≤ P.deg) ∧
    (∀ splitK M_bound : Nat → Nat, 2 ^ n ≤ 2 ^ splitK n * M_bound n →
      2 ^ n ≤ symPlusSatTime splitK M_bound (fun _ => 0) n) := by
  refine ⟨⟨symSymParity n, (majMajParity_in_symSym n).1,
      fun w hw => ((majMajParity_in_symSym n).2 w hw).2⟩,
    fun P hP => parity_ptf_requires_degree_n n P hP, fun splitK M_bound hcross => ?_⟩
  exact ((symPlus_degree_monomial_barrier n).2.2.2.2.2 (fun _ => 0) (fun _ => 0) splitK M_bound
    (fun _ => 0) hcross).1

end SymSymModel

/-! ## Section 2: Beigel (`1994`) Base-`B` Symmetric Gate Packing (`AND_t ∘ SYM → SYM`) -/

section BeigelBaseBPacking

/-- Base-`B` polynomial packing of `t` unsigned integer digits `d : Fin t → Nat`:
`∑_{k < t} B^k * d k`. -/
def packDigits (B : Nat) {t : Nat} (d : Fin t → Nat) : Nat :=
  ∑ k : Fin t, B ^ k.val * d k

private theorem packRange_lt (B : Nat) (hB : 1 ≤ B) (d : Nat → Nat) :
    ∀ k : Nat, (∀ i < k, d i < B) → (∑ i ∈ Finset.range k, B ^ i * d i) < B ^ k
  | 0, _ => by simp
  | k + 1, hd => by
      have hprev := packRange_lt B hB d k fun i hi => hd i (Nat.lt_succ_of_lt hi)
      have hdk : d k ≤ B - 1 := Nat.le_pred_of_lt (hd k (Nat.lt_succ_self k))
      rw [Finset.sum_range_succ]
      have hmul : B ^ k * d k ≤ B ^ k * (B - 1) := Nat.mul_le_mul_left _ hdk
      have hpow : B ^ k * 1 + B ^ k * (B - 1) = B ^ (k + 1) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hB, pow_succ]
      omega

/-- **Base-`B` Digit Recovery (`baseB_digit_recover`):**
if `1 ≤ B` and `d k < B` for every `k : Fin t`, then `((packDigits B d) / B ^ j.val) % B = d j`
for every `j : Fin t`. -/
theorem baseB_digit_recover (B : Nat) (hB : 1 ≤ B) {t : Nat} (d : Fin t → Nat)
    (hd : ∀ k : Fin t, d k < B) (j : Fin t) :
    (packDigits B d / B ^ j.val) % B = d j := by
  let df : Nat → Nat := fun i => if hi : i < t then d ⟨i, hi⟩ else 0
  have hpack : packDigits B d = ∑ i ∈ Finset.range t, B ^ i * df i := by
    unfold packDigits
    have heq : (∑ k : Fin t, B ^ k.val * d k) = ∑ k : Fin t, B ^ k.val * df k.val :=
      Finset.sum_congr rfl fun k _ => by simp [df, k.isLt]
    rw [heq, Fin.sum_univ_eq_sum_range (fun i => B ^ i * df i) t]
  have hj_lt : j.val < t := j.isLt
  have hsplit : Finset.range t = Finset.range j.val ∪ ({j.val} ∪ Finset.Ico (j.val + 1) t) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    omega
  have hdisj1 : Disjoint (Finset.range j.val) ({j.val} ∪ Finset.Ico (j.val + 1) t) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_range] at hi1; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hi2
    omega
  have hdisj2 : Disjoint ({j.val} : Finset Nat) (Finset.Ico (j.val + 1) t) := by
    rw [Finset.disjoint_left]; intro i hi1 hi2
    simp only [Finset.mem_singleton] at hi1; simp only [Finset.mem_Ico] at hi2; omega
  rw [hpack, hsplit, Finset.sum_union hdisj1, Finset.sum_union hdisj2, Finset.sum_singleton]
  have hdf_j : df j.val = d j := by simp only [df, hj_lt, ↓reduceDIte]
  rw [hdf_j]
  have hlow_lt : (∑ i ∈ Finset.range j.val, B ^ i * df i) < B ^ j.val := by
    refine packRange_lt B hB df j.val fun i hij => ?_
    have hit : i < t := lt_trans hij hj_lt
    simp only [df, hit, ↓reduceDIte]
    exact hd ⟨i, hit⟩
  have hhigh_fac :
      ∃ Q : Nat, (∑ i ∈ Finset.Ico (j.val + 1) t, B ^ i * df i) = B ^ j.val * (B * Q) := by
    refine ⟨∑ i ∈ Finset.Ico (j.val + 1) t, B ^ (i - (j.val + 1)) * df i, ?_⟩
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hji : j.val + 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hpow : B ^ j.val * (B * B ^ (i - (j.val + 1))) = B ^ i := by
      have hexp : j.val + 1 + (i - (j.val + 1)) = i := by omega
      calc B ^ j.val * (B * B ^ (i - (j.val + 1)))
          = B ^ j.val * B ^ (i - (j.val + 1) + 1) := by rw [pow_succ']
        _ = B ^ (j.val + (i - (j.val + 1) + 1)) := (Nat.pow_add B _ _).symm
        _ = B ^ i := by congr 1; omega
    calc B ^ i * df i = (B ^ j.val * (B * B ^ (i - (j.val + 1)))) * df i := by rw [hpow]
      _ = B ^ j.val * (B * (B ^ (i - (j.val + 1)) * df i)) := by ring
  obtain ⟨Q, hQ⟩ := hhigh_fac
  rw [hQ, ← Nat.mul_add, Nat.add_comm (∑ i ∈ Finset.range j.val, B ^ i * df i)]
  have hBp : 0 < B ^ j.val := Nat.pow_pos hB
  rw [Nat.mul_add_div hBp, Nat.div_eq_of_lt hlow_lt, Nat.add_zero, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (hd j)]

/-- Constructs a single `SymSubGate n` computing `comb (fun k => (gs k).eval x)` for any
Boolean combiner `comb : (Fin t → Bool) → Bool` and base `B : Nat` exceeding every `(gs k).wireCount`
via Beigel base-`B` packing. -/
def beigelPackedSymGate {n t : Nat} (B : Nat) (gs : Fin t → SymSubGate n)
    (comb : (Fin t → Bool) → Bool) : SymSubGate n where
  posMult i := ∑ k : Fin t, B ^ k.val * (gs k).posMult i
  negMult i := ∑ k : Fin t, B ^ k.val * (gs k).negMult i
  constOnes := ∑ k : Fin t, B ^ k.val * (gs k).constOnes
  symFn L := comb fun k => (gs k).symFn ((L / B ^ k.val) % B)

/-- Exact true-wire sum identity for `beigelPackedSymGate`. -/
theorem beigelPackedSymGate_evalSum {n t : Nat} (B : Nat) (gs : Fin t → SymSubGate n)
    (comb : (Fin t → Bool) → Bool) (x : BoolVec n) :
    (beigelPackedSymGate B gs comb).evalSum x =
      packDigits B (fun k => (gs k).evalSum x) := by
  conv_lhs => unfold SymSubGate.evalSum beigelPackedSymGate
  unfold packDigits
  dsimp only
  have hpt : ∀ k : Fin t, B ^ k.val * (gs k).evalSum x =
      B ^ k.val * (gs k).constOnes +
      ∑ i : Fin n, ((if x i then B ^ k.val * (gs k).posMult i else 0) +
        (if !(x i) then B ^ k.val * (gs k).negMult i else 0)) := by
    intro k
    unfold SymSubGate.evalSum
    rw [Nat.mul_add, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    cases x i
    · simp
    · simp
  conv_rhs => rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases x i
  · simp
  · simp

/-- **Beigel (`1994`) Packing Semantic Correctness (`beigelPackedSymGate_eval`):**
whenever `1 ≤ B` and `(gs k).wireCount < B` for all `k : Fin t`, the single packed gate
`beigelPackedSymGate B gs comb` agrees pointwise with `comb (fun k => (gs k).eval x)`. -/
theorem beigelPackedSymGate_eval {n t : Nat} (B : Nat) (gs : Fin t → SymSubGate n)
    (hB : ∀ k : Fin t, (gs k).wireCount < B) (comb : (Fin t → Bool) → Bool) (x : BoolVec n) :
    (beigelPackedSymGate B gs comb).eval x = comb (fun k => (gs k).eval x) := by
  cases t with
  | zero =>
      unfold SymSubGate.eval beigelPackedSymGate
      dsimp only
      congr 1
      funext k
      exact k.elim0
  | succ t' =>
      have hk0 := hB ⟨0, Nat.succ_pos t'⟩
      have hB1 : 1 ≤ B := by omega
      unfold SymSubGate.eval
      rw [beigelPackedSymGate_evalSum]
      have hd : ∀ k : Fin (t' + 1), (gs k).evalSum x < B :=
        fun k => lt_of_le_of_lt ((gs k).evalSum_le_wireCount x) (hB k)
      change comb (fun k => (gs k).symFn
        ((packDigits B (fun j => (gs j).evalSum x) / B ^ k.val) % B)) =
        comb (fun k => (gs k).symFn ((gs k).evalSum x))
      congr 1
      funext k
      rw [baseB_digit_recover B hB1 (fun j => (gs j).evalSum x) hd k]

/-- Exact wire-count formula and `B ^ t` upper bound for `beigelPackedSymGate`. -/
theorem beigelPackedSymGate_wireCount_le {n t : Nat} (B : Nat) (hB1 : 1 ≤ B)
    (gs : Fin t → SymSubGate n) (hB : ∀ k : Fin t, (gs k).wireCount < B)
    (comb : (Fin t → Bool) → Bool) :
    (beigelPackedSymGate B gs comb).wireCount = (∑ k : Fin t, B ^ k.val * (gs k).wireCount) ∧
    (beigelPackedSymGate B gs comb).wireCount ≤ B ^ t := by
  have heq : (beigelPackedSymGate B gs comb).wireCount = ∑ k : Fin t, B ^ k.val * (gs k).wireCount := by
    conv_lhs => unfold SymSubGate.wireCount beigelPackedSymGate
    dsimp only
    have hpt : ∀ k : Fin t, B ^ k.val * (gs k).wireCount =
        B ^ k.val * (gs k).constOnes +
          ∑ i : Fin n, (B ^ k.val * (gs k).posMult i + B ^ k.val * (gs k).negMult i) := by
      intro k
      unfold SymSubGate.wireCount
      rw [Nat.mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    conv_rhs => rw [Finset.sum_congr rfl (fun k _ => hpt k), Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => by
      rw [Finset.sum_add_distrib]
  refine ⟨heq, ?_⟩
  rw [heq]
  have hlt : (∑ k : Fin t, B ^ k.val * (gs k).wireCount) < B ^ t := by
    have heq' : (∑ k : Fin t, B ^ k.val * (gs k).wireCount) =
        ∑ k ∈ Finset.range t, B ^ k * (if hk : k < t then (gs ⟨k, hk⟩).wireCount else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k =>
        B ^ k * (if hk : k < t then (gs ⟨k, hk⟩).wireCount else 0)) t]
      refine Finset.sum_congr rfl fun k _ => by simp
    rw [heq']
    refine packRange_lt B hB1 (fun k => if hk : k < t then (gs ⟨k, hk⟩).wireCount else 0) t ?_
    intro k hk
    simp only [hk, ↓reduceDIte]
    exact hB ⟨k, hk⟩
  exact Nat.le_of_lt hlt

/-- Specializes `beigelPackedSymGate` to `AND_t ∘ SYM → SYM`: packs a conjunction of `t`
symmetric gates into ONE symmetric gate with at most `B ^ t` wires. -/
def andOfSymToSingleSym {n t : Nat} (B : Nat) (gs : Fin t → SymSubGate n) : SymSubGate n :=
  beigelPackedSymGate B gs fun v => decide (∀ k : Fin t, v k = true)

/-- Exact correctness and `B ^ t` wire bound for `andOfSymToSingleSym`. -/
theorem andOfSymToSingleSym_spec {n t : Nat} (B : Nat) (hB1 : 1 ≤ B) (gs : Fin t → SymSubGate n)
    (hB : ∀ k : Fin t, (gs k).wireCount < B) :
    (andOfSymToSingleSym B gs).wireCount ≤ B ^ t ∧
    ∀ x : BoolVec n, (andOfSymToSingleSym B gs).eval x = decide (∀ k : Fin t, (gs k).eval x = true) :=
  ⟨(beigelPackedSymGate_wireCount_le B hB1 gs hB _).2,
   fun x => beigelPackedSymGate_eval B gs hB _ x⟩

private def packedTermGate {n : Nat} (B : Nat) (syms : List (SymSubGate n))
    (pr : Nat × List Nat) : SymSubGate n :=
  if h : ∀ j ∈ pr.2, j < syms.length then
    andOfSymToSingleSym B (fun k : Fin pr.2.length => syms[pr.2[k.val]]'(h _ (List.getElem_mem _)))
  else
    SymSubGate.constGate n false

/-- Packs a symmetric predicate `topSym` over `M` weighted conjunctions (`AND_{≤ d}`) of `SYM`
gates into a single `SymSymCircuit n` (`SYM ∘ SYM`), preserving semantics and bounding total wires
by `M_tot * (B ^ d + 1)`. -/
def symOfWeightedAndSymToSymSym {n : Nat} (B : Nat) (syms : List (SymSubGate n))
    (terms : List (Nat × List Nat)) (topSym : Nat → Bool) : SymSymCircuit n where
  bottom := terms.flatMap fun pr => List.replicate pr.1 (packedTermGate B syms pr)
  topSym := topSym

private theorem symOfWeightedAndSym_len {n : Nat} (B : Nat) (syms : List (SymSubGate n))
    (terms : List (Nat × List Nat)) :
    (terms.flatMap fun pr => List.replicate pr.1 (packedTermGate B syms pr)).length =
      (terms.map Prod.fst).sum := by
  induction terms with
  | nil => simp
  | cons pr ts ih => simp [List.flatMap_cons, List.length_append, ih]

private theorem symOfWeightedAndSym_wireSum_le {n : Nat} (B : Nat) (hB1 : 1 ≤ B)
    (syms : List (SymSubGate n)) (hB : ∀ g ∈ syms, g.wireCount < B) (d : Nat)
    (terms : List (Nat × List Nat)) (ht : ∀ pr ∈ terms, pr.2.length ≤ d) :
    ((terms.flatMap fun pr => List.replicate pr.1 (packedTermGate B syms pr)).map
        SymSubGate.wireCount).sum ≤ (terms.map Prod.fst).sum * B ^ d := by
  induction terms with
  | nil => simp
  | cons pr ts ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, Nat.add_mul]
      have hterm : (packedTermGate B syms pr).wireCount ≤ B ^ d := by
        unfold packedTermGate
        split_ifs with h
        · have h1 := (andOfSymToSingleSym_spec B hB1
              (fun k : Fin pr.2.length => syms[pr.2[k.val]]'(h _ (List.getElem_mem _)))
              (fun k => hB _ (List.getElem_mem _))).1
          exact le_trans h1 (Nat.pow_le_pow_right hB1 (ht pr List.mem_cons_self))
        · simp
      have hrep : ((List.replicate pr.1 (packedTermGate B syms pr)).map SymSubGate.wireCount).sum =
          pr.1 * (packedTermGate B syms pr).wireCount := by
        rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
      rw [hrep]
      exact Nat.add_le_add (Nat.mul_le_mul_left pr.1 hterm)
        (ih fun p hp => ht p (List.mem_cons_of_mem _ hp))

private theorem packedTermGate_eval {n : Nat} (B : Nat) (hB1 : 1 ≤ B)
    (syms : List (SymSubGate n)) (hB : ∀ g ∈ syms, g.wireCount < B)
    (pr : Nat × List Nat) (x : BoolVec n) :
    (packedTermGate B syms pr).eval x =
      pr.2.all (fun j => decide (j < syms.length) &&
        (syms.getD j (SymSubGate.constGate n false)).eval x) := by
  unfold packedTermGate
  split_ifs with h
  · rw [(andOfSymToSingleSym_spec B hB1 _ (fun k => hB _ (List.getElem_mem _))).2 x]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.all_eq_true, Bool.and_eq_true]
    constructor
    · intro hall j hj
      have hlt : j < syms.length := h j hj
      obtain ⟨k, hk, hkj⟩ := List.mem_iff_getElem.mp hj
      have hk_eq := hall ⟨k, hk⟩
      have hgetD : syms.getD j (SymSubGate.constGate n false) = syms[j]'hlt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      refine ⟨hlt, ?_⟩
      rw [hgetD]
      simpa [hkj] using hk_eq
    · intro hall ⟨k, hk⟩
      have hmem : pr.2[k] ∈ pr.2 := List.getElem_mem hk
      have ⟨hlt, hev⟩ := hall _ hmem
      have hgetD : syms.getD pr.2[k] (SymSubGate.constGate n false) = syms[pr.2[k]]'hlt := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
      rwa [hgetD] at hev
  · change false = _
    symm
    rw [Bool.eq_false_iff]
    intro hall
    apply h
    intro j hj
    have hmem := (List.all_eq_true.mp hall) j hj
    simp only [Bool.and_eq_true] at hmem
    exact of_decide_eq_true hmem.1

private theorem symOfWeightedAndSym_countP {n : Nat} (B : Nat) (hB1 : 1 ≤ B)
    (syms : List (SymSubGate n)) (hB : ∀ g ∈ syms, g.wireCount < B)
    (terms : List (Nat × List Nat)) (x : BoolVec n) :
    (terms.flatMap fun pr => List.replicate pr.1 (packedTermGate B syms pr)).countP
        (fun g => g.eval x) =
      (terms.map fun pr =>
        if pr.2.all (fun j => decide (j < syms.length) &&
            (syms.getD j (SymSubGate.constGate n false)).eval x) then pr.1 else 0).sum := by
  induction terms with
  | nil => simp
  | cons pr ts ih =>
      simp only [List.flatMap_cons, List.countP_append, List.map_cons, List.sum_cons, ih]
      congr 1
      rw [List.countP_replicate, packedTermGate_eval B hB1 syms hB pr x]

/-- Exact evaluation and wire-count bound for `symOfWeightedAndSymToSymSym`. -/
theorem symOfWeightedAndSymToSymSym_spec {n : Nat} (B : Nat) (hB1 : 1 ≤ B)
    (syms : List (SymSubGate n)) (hB : ∀ g ∈ syms, g.wireCount < B)
    (d : Nat) (terms : List (Nat × List Nat)) (ht : ∀ pr ∈ terms, pr.2.length ≤ d)
    (topSym : Nat → Bool) :
    let C := symOfWeightedAndSymToSymSym B syms terms topSym
    let weightSum := (terms.map Prod.fst).sum
    C.bottom.length = weightSum ∧
    C.wireCount ≤ weightSum * (B ^ d + 1) ∧
    ∀ x : BoolVec n,
      C.eval x = topSym (terms.map fun pr =>
        if pr.2.all (fun j => decide (j < syms.length) &&
            (syms.getD j (SymSubGate.constGate n false)).eval x) then pr.1 else 0).sum := by
  dsimp only
  have hlen : (symOfWeightedAndSymToSymSym B syms terms topSym).bottom.length =
      (terms.map Prod.fst).sum :=
    symOfWeightedAndSym_len B syms terms
  refine ⟨hlen, ?_, fun x => ?_⟩
  · unfold SymSymCircuit.wireCount symOfWeightedAndSymToSymSym
    dsimp only
    rw [symOfWeightedAndSym_len B syms terms]
    have hsum := symOfWeightedAndSym_wireSum_le B hB1 syms hB d terms ht
    have hmul : (terms.map Prod.fst).sum * (B ^ d + 1) =
        (terms.map Prod.fst).sum + (terms.map Prod.fst).sum * B ^ d := by ring
    rw [hmul]
    exact Nat.add_le_add_left hsum _
  · unfold SymSymCircuit.eval symOfWeightedAndSymToSymSym
    dsimp only
    rw [symOfWeightedAndSym_countP B hB1 syms hB terms x]

end BeigelBaseBPacking

/-! ## Section 3: Constant-Depth `AC⁰` Carry-Lookahead Comparison & `THR → AC⁰ ∘ SYM` -/

section MurogaAndThrToAC0Sym

/-- Evaluates to `true` iff an `ACC0GateOp` uses no modular gate (`const`, `input`, `neg`,
`andGate`, `orGate`). -/
def isPureAC0Gate : ACC0GateOp → Bool
  | .modGate _ => false
  | _ => true

/-- Pure `AC⁰` predicate for an `ACC0Circuit m`: every gate in `C.gates` avoids `MOD_m`. -/
def ACC0IsPureAC0 {m : Nat} (C : ACC0Circuit m) : Prop :=
  ∀ g ∈ C.gates, isPureAC0Gate g = true

/-- An `AC⁰ ∘ SYM` circuit over `n` Boolean inputs: a bottom layer `syms` of symmetric gates feeding
into a top pure-`AC⁰` (`ACC0Circuit m`) circuit of constant depth. -/
structure AC0SymCircuit (m n : Nat) where
  -- Bottom-layer symmetric gates reading the `n` original Boolean variables.
  syms : List (SymSubGate n)
  -- Top pure-`AC⁰` circuit reading the `syms.length` Boolean gate outputs.
  top : ACC0Circuit m

/-- Evaluates an `AC0SymCircuit m n` on `x : BoolVec n`. -/
def AC0SymCircuit.eval {m n : Nat} (C : AC0SymCircuit m n) (x : BoolVec n) : Bool :=
  C.top.eval (C.syms.map fun g => g.eval x)

/-- Well-formedness of an `AC0SymCircuit m n`: `C.top` is well-formed, pure-`AC⁰`, and has arity
`C.syms.length`. -/
def AC0SymCircuit.WellFormed {m n : Nat} (C : AC0SymCircuit m n) : Prop :=
  C.top.WellFormed ∧ ACC0IsPureAC0 C.top ∧ C.top.varCount = C.syms.length

-- General prefix-invariance helpers for `acc0EvalGates` and `acc0Depths`.

private theorem acc0EvalGates_length (m : Nat) (x : Word) (gs : List ACC0GateOp)
    (prev : List Bool) :
    (acc0EvalGates m x gs prev).length = prev.length + gs.length := by
  induction gs generalizing prev with
  | nil => simp [acc0EvalGates]
  | cons g gs ih =>
      simp only [acc0EvalGates, List.foldl_cons] at ih ⊢
      rw [ih (prev ++ [g.eval m x prev]), List.length_append, List.length_singleton,
        List.length_cons]
      omega

private theorem acc0EvalGates_append (m : Nat) (x : Word) (gs₁ gs₂ : List ACC0GateOp)
    (prev : List Bool) :
    acc0EvalGates m x (gs₁ ++ gs₂) prev = acc0EvalGates m x gs₂ (acc0EvalGates m x gs₁ prev) := by
  unfold acc0EvalGates
  exact List.foldl_append

private theorem acc0EvalGates_lookup_lt (m : Nat) (x : Word) (gs : List ACC0GateOp)
    (prev : List Bool) (i : Nat) (hi : i < prev.length) :
    lookup (acc0EvalGates m x gs prev) i = lookup prev i := by
  induction gs generalizing prev with
  | nil => rfl
  | cons g gs ih =>
      simp only [acc0EvalGates, List.foldl_cons] at ih ⊢
      have hi' : i < (prev ++ [g.eval m x prev]).length := by
        simp only [List.length_append, List.length_singleton]
        omega
      rw [ih _ hi']
      simp [lookup, List.getElem?_append_left hi]

private theorem acc0GateOp_valid_eval_eq (m vc : Nat) (x : Word) (g : ACC0GateOp)
    (p₁ p₂ : List Bool) (hv : g.valid vc p₁.length = true)
    (hagree : ∀ s < p₁.length, lookup p₁ s = lookup p₂ s) :
    g.eval m x p₁ = g.eval m x p₂ := by
  cases g with
  | const _ | input _ => rfl
  | neg s =>
      simp only [ACC0GateOp.valid, decide_eq_true_eq] at hv
      simp only [ACC0GateOp.eval, hagree s hv]
  | andGate srcs =>
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [ACC0GateOp.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true]
      exact ⟨fun h s hs => hagree s (hv s hs) ▸ h s hs,
        fun h s hs => hagree s (hv s hs) ▸ h s hs⟩
  | orGate srcs =>
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [ACC0GateOp.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact ⟨fun ⟨s, hs, h⟩ => ⟨s, hs, hagree s (hv s hs) ▸ h⟩,
        fun ⟨s, hs, h⟩ => ⟨s, hs, (hagree s (hv s hs)).symm ▸ h⟩⟩
  | modGate srcs =>
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [ACC0GateOp.eval]
      have hf : srcs.filter (lookup p₁) = srcs.filter (lookup p₂) :=
        List.filter_congr fun s hs => hagree s (hv s hs)
      rw [hf]

private theorem acc0EvalGates_get_eq (m vc : Nat) (x : Word) (gs : List ACC0GateOp)
    (i : Nat) (hi : i < gs.length) (hv : (gs[i]'hi).valid vc i = true) :
    lookup (acc0EvalGates m x gs []) i = (gs[i]'hi).eval m x (acc0EvalGates m x gs []) := by
  have hdrop : gs.drop i = (gs[i]'hi) :: gs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hsplit : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    calc gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
      _ = gs.take i ++ ((gs[i]'hi) :: gs.drop (i + 1)) := by rw [hdrop]
      _ = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by simp
  let pref := acc0EvalGates m x (gs.take i) []
  have hplen : pref.length = i := by
    dsimp only [pref]
    rw [acc0EvalGates_length, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left (by omega)]
  have hfull : acc0EvalGates m x gs [] =
      acc0EvalGates m x (gs.drop (i + 1)) (pref ++ [(gs[i]'hi).eval m x pref]) := by
    conv_lhs => rw [hsplit, acc0EvalGates_append, acc0EvalGates_append]
    rfl
  have hlt_pref : i < (pref ++ [(gs[i]'hi).eval m x pref]).length := by
    simp only [List.length_append, List.length_singleton, hplen]; omega
  have hval : lookup (acc0EvalGates m x gs []) i = (gs[i]'hi).eval m x pref := by
    conv_lhs =>
      rw [hfull, acc0EvalGates_lookup_lt m x (gs.drop (i + 1)) (pref ++ [(gs[i]'hi).eval m x pref]) i hlt_pref]
    simp only [lookup, List.getElem?_append_right (by omega : pref.length ≤ i), hplen,
      Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [hval]
  refine acc0GateOp_valid_eval_eq m vc x (gs[i]'hi) pref (acc0EvalGates m x gs [])
    (by rwa [hplen]) (fun s hs => ?_)
  conv_rhs =>
    rw [hfull, acc0EvalGates_lookup_lt m x (gs.drop (i + 1)) (pref ++ [(gs[i]'hi).eval m x pref]) s
      (by simp only [List.length_append, List.length_singleton]; omega)]
  simp only [lookup, List.getElem?_append_left hs]

private def acc0DepthsFrom (ds : List Nat) (gs : List ACC0GateOp) : List Nat :=
  gs.foldl (fun d g => d ++ [acc0GateDepth d g]) ds

private theorem acc0DepthsFrom_length (ds : List Nat) (gs : List ACC0GateOp) :
    (acc0DepthsFrom ds gs).length = ds.length + gs.length := by
  induction gs generalizing ds with
  | nil => simp [acc0DepthsFrom]
  | cons g gs ih =>
      simp only [acc0DepthsFrom, List.foldl_cons] at ih ⊢
      rw [ih (ds ++ [acc0GateDepth ds g]), List.length_append, List.length_singleton,
        List.length_cons]
      omega

private theorem acc0DepthsFrom_append (ds : List Nat) (gs₁ gs₂ : List ACC0GateOp) :
    acc0DepthsFrom ds (gs₁ ++ gs₂) = acc0DepthsFrom (acc0DepthsFrom ds gs₁) gs₂ := by
  unfold acc0DepthsFrom
  exact List.foldl_append

private theorem acc0DepthsFrom_getD_lt (ds : List Nat) (gs : List ACC0GateOp)
    (i : Nat) (hi : i < ds.length) :
    (acc0DepthsFrom ds gs).getD i 0 = ds.getD i 0 := by
  induction gs generalizing ds with
  | nil => rfl
  | cons g gs ih =>
      simp only [acc0DepthsFrom, List.foldl_cons] at ih ⊢
      have hi' : i < (ds ++ [acc0GateDepth ds g]).length := by
        simp only [List.length_append, List.length_singleton]; omega
      rw [ih _ hi']
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem acc0GateDepth_valid_eq (vc : Nat) (g : ACC0GateOp) (d₁ d₂ : List Nat)
    (hv : g.valid vc d₁.length = true) (hagree : ∀ s < d₁.length, d₁.getD s 0 = d₂.getD s 0) :
    acc0GateDepth d₁ g = acc0GateDepth d₂ g := by
  cases g with
  | const _ | input _ => rfl
  | neg s =>
      simp only [ACC0GateOp.valid, decide_eq_true_eq] at hv
      exact hagree s hv
  | andGate srcs | orGate srcs | modGate srcs =>
      simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hv
      simp only [acc0GateDepth]
      congr 1
      have hfold : ∀ (l : List Nat) (init : Nat),
          (∀ s ∈ l, s < d₁.length) →
          l.foldl (fun acc s => max acc (d₁.getD s 0)) init =
            l.foldl (fun acc s => max acc (d₂.getD s 0)) init := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons a ls ih =>
            intro init hl
            simp only [List.foldl_cons]
            rw [hagree a (hl a List.mem_cons_self)]
            exact ih _ fun s hs => hl s (List.mem_cons_of_mem _ hs)
      exact hfold srcs 0 hv

private theorem acc0Depths_getD_eq (vc : Nat) (gs : List ACC0GateOp) (i : Nat)
    (hi : i < gs.length) (hv : (gs[i]'hi).valid vc i = true) :
    (acc0Depths gs).getD i 0 = acc0GateDepth (acc0Depths gs) (gs[i]'hi) := by
  have hdrop : gs.drop i = (gs[i]'hi) :: gs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hsplit : gs = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by
    calc gs = gs.take i ++ gs.drop i := (List.take_append_drop i gs).symm
      _ = gs.take i ++ ((gs[i]'hi) :: gs.drop (i + 1)) := by rw [hdrop]
      _ = gs.take i ++ [gs[i]'hi] ++ gs.drop (i + 1) := by simp
  let pref := acc0DepthsFrom [] (gs.take i)
  have hplen : pref.length = i := by
    dsimp only [pref]
    rw [acc0DepthsFrom_length, List.length_nil, Nat.zero_add, List.length_take, Nat.min_eq_left (by omega)]
  have hfull : acc0Depths gs =
      acc0DepthsFrom (pref ++ [acc0GateDepth pref (gs[i]'hi)]) (gs.drop (i + 1)) := by
    change acc0DepthsFrom [] gs = _
    conv_lhs => rw [hsplit, acc0DepthsFrom_append, acc0DepthsFrom_append]
    rfl
  have hlt_pref : i < (pref ++ [acc0GateDepth pref (gs[i]'hi)]).length := by
    simp only [List.length_append, List.length_singleton, hplen]; omega
  have hval : (acc0Depths gs).getD i 0 = acc0GateDepth pref (gs[i]'hi) := by
    conv_lhs =>
      rw [hfull, acc0DepthsFrom_getD_lt (pref ++ [acc0GateDepth pref (gs[i]'hi)]) (gs.drop (i + 1)) i hlt_pref]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega : pref.length ≤ i),
      hplen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  rw [hval]
  refine acc0GateDepth_valid_eq vc (gs[i]'hi) pref (acc0Depths gs) (by rwa [hplen]) (fun s hs => ?_)
  conv_rhs =>
    rw [hfull, acc0DepthsFrom_getD_lt (pref ++ [acc0GateDepth pref (gs[i]'hi)]) (gs.drop (i + 1)) s
      (by simp only [List.length_append, List.length_singleton]; omega)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hs]

private theorem foldl_max_nat_le (l : List Nat) (init d : Nat)
    (hi : init ≤ d) (hl : ∀ a ∈ l, a ≤ d) : l.foldl max init ≤ d := by
  induction l generalizing init with
  | nil => exact hi
  | cons a ls ih =>
      simp only [List.foldl_cons]
      exact ih _ (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
        fun b hb => hl b (List.mem_cons_of_mem _ hb)

private theorem acc0Circuit_depth_le_of_gates {m : Nat} (C : ACC0Circuit m) (d : Nat)
    (h : ∀ i : Nat, i < C.gates.length → (acc0Depths C.gates).getD i 0 ≤ d) :
    C.depth ≤ d := by
  unfold ACC0Circuit.depth
  refine foldl_max_nat_le (acc0Depths C.gates) 0 d (Nat.zero_le d) fun a ha => ?_
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ha
  have hlen : (acc0Depths C.gates).length = C.gates.length := by
    change (acc0DepthsFrom [] C.gates).length = C.gates.length
    rw [acc0DepthsFrom_length, List.length_nil, Nat.zero_add]
  have hget := h k (hlen ▸ hk)
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hget

private theorem foldl_max_getD_le {α : Type*} (l : List α) (f : α → Nat) (ds : List Nat) (d : Nat)
    (hl : ∀ a ∈ l, ds.getD (f a) 0 ≤ d) :
    l.foldl (fun acc a => max acc (ds.getD (f a) 0)) 0 ≤ d := by
  have hstep : ∀ (init : Nat), init ≤ d →
      l.foldl (fun acc a => max acc (ds.getD (f a) 0)) init ≤ d := by
    induction l with
    | nil => intro init hi; exact hi
    | cons a ls ih =>
        intro init hi
        simp only [List.foldl_cons]
        exact ih (fun b hb => hl b (List.mem_cons_of_mem _ hb)) _
          (Nat.max_le.mpr ⟨hi, hl a List.mem_cons_self⟩)
  exact hstep 0 (Nat.zero_le d)

/-! ### Carry-Lookahead Adder + Constant-Threshold Comparator in Pure `AC⁰` -/

private def listIco (a b : Nat) : List Nat :=
  (List.range (b - a)).map (a + ·)

private theorem mem_listIco {a b x : Nat} : x ∈ listIco a b ↔ a ≤ x ∧ x < b := by
  simp only [listIco, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro ⟨h1, h2⟩; exact ⟨x - a, by omega, by omega⟩

private abbrev claOffNotE (K : Nat) : Nat := 2 * K
private abbrev claOffNotO (K : Nat) : Nat := 3 * K
private abbrev claOffGen (K : Nat) : Nat := 4 * K
private abbrev claOffProp (K : Nat) : Nat := 5 * K
private abbrev claOffCTerm (K : Nat) : Nat := 6 * K
private abbrev claOffCarry (K : Nat) : Nat := 6 * K + (K + 1) * K
private abbrev claOffNotCarry (K : Nat) : Nat := claOffCarry K + (K + 1)
private abbrev claOffM0 (K : Nat) : Nat := claOffNotCarry K + K
private abbrev claOffM1 (K : Nat) : Nat := claOffM0 K + K
private abbrev claOffM2 (K : Nat) : Nat := claOffM1 K + K
private abbrev claOffM3 (K : Nat) : Nat := claOffM2 K + K
private abbrev claOffSum (K : Nat) : Nat := claOffM3 K + K
private abbrev claOffNotSum (K : Nat) : Nat := claOffSum K + (K + 1)
private abbrev claOffGtTerm (K : Nat) : Nat := claOffNotSum K + (K + 1)
private abbrev claOffEqTerm (K : Nat) : Nat := claOffGtTerm K + (K + 1)
private abbrev claOffOut (K : Nat) : Nat := claOffEqTerm K + 1

/-- Total gate count of `claAddCompareCircuit m K T`, equal to `(K + 1) * K + 14 * K + 6`. -/
abbrev claTotalGates (K : Nat) : Nat := claOffOut K + 1

private def claGateAt (K T idx : Nat) : ACC0GateOp :=
  if idx < claOffNotE K then
    .input idx
  else if idx < claOffNotO K then
    .neg (idx - claOffNotE K)
  else if idx < claOffGen K then
    .neg (K + (idx - claOffNotO K))
  else if idx < claOffProp K then
    let p := idx - claOffGen K
    .andGate [p, K + p]
  else if idx < claOffCTerm K then
    let p := idx - claOffProp K
    .orGate [p, K + p]
  else if idx < claOffCarry K then
    let q := idx - claOffCTerm K
    let p := q / K
    let j := q % K
    if j < p then
      .andGate ((claOffGen K + j) :: ((listIco (j + 1) p).map (claOffProp K + ·)))
    else
      .const false
  else if idx < claOffNotCarry K then
    let p := idx - claOffCarry K
    .orGate ((List.range p).map fun j => claOffCTerm K + p * K + j)
  else if idx < claOffM0 K then
    let p := idx - claOffNotCarry K
    .neg (claOffCarry K + p)
  else if idx < claOffM1 K then
    let p := idx - claOffM0 K
    .andGate [p, K + p, claOffCarry K + p]
  else if idx < claOffM2 K then
    let p := idx - claOffM1 K
    .andGate [p, claOffNotO K + p, claOffNotCarry K + p]
  else if idx < claOffM3 K then
    let p := idx - claOffM2 K
    .andGate [claOffNotE K + p, K + p, claOffNotCarry K + p]
  else if idx < claOffSum K then
    let p := idx - claOffM3 K
    .andGate [claOffNotE K + p, claOffNotO K + p, claOffCarry K + p]
  else if idx < claOffNotSum K then
    let p := idx - claOffSum K
    if p < K then
      .orGate [claOffM0 K + p, claOffM1 K + p, claOffM2 K + p, claOffM3 K + p]
    else
      .andGate [claOffCarry K + K]
  else if idx < claOffGtTerm K then
    let p := idx - claOffNotSum K
    .neg (claOffSum K + p)
  else if idx < claOffEqTerm K then
    let p := idx - claOffGtTerm K
    if T.testBit p then .const false
    else
      .andGate ((claOffSum K + p) :: ((listIco (p + 1) (K + 1)).map fun r =>
        if T.testBit r then claOffSum K + r else claOffNotSum K + r))
  else if idx = claOffEqTerm K then
    .andGate ((List.range (K + 1)).map fun r =>
      if T.testBit r then claOffSum K + r else claOffNotSum K + r)
  else
    .orGate (claOffEqTerm K :: (List.range (K + 1)).map (claOffGtTerm K + ·))

local macro "comega" : tactic =>
  `(tactic| (dsimp only [claOffNotE, claOffNotO, claOffGen, claOffProp, claOffCTerm,
    claOffCarry, claOffNotCarry, claOffM0, claOffM1, claOffM2, claOffM3, claOffSum,
    claOffNotSum, claOffGtTerm, claOffEqTerm, claOffOut, claTotalGates] at *; omega))

private theorem claGateAt_in {K T idx : Nat} (h : idx < claOffNotE K) :
    claGateAt K T idx = .input idx := by
  rw [claGateAt]; simp only [h, ↓reduceIte]

private theorem claGateAt_notE {K T idx : Nat}
    (h0 : claOffNotE K ≤ idx) (h1 : idx < claOffNotO K) :
    claGateAt K T idx = .neg (idx - claOffNotE K) := by
  rw [claGateAt]; simp only [show ¬ idx < claOffNotE K by comega, h1, ↓reduceIte]

private theorem claGateAt_notO {K T idx : Nat}
    (h0 : claOffNotO K ≤ idx) (h1 : idx < claOffGen K) :
    claGateAt K T idx = .neg (K + (idx - claOffNotO K)) := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega, h1, ↓reduceIte]

private theorem claGateAt_gen {K T idx : Nat}
    (h0 : claOffGen K ≤ idx) (h1 : idx < claOffProp K) :
    claGateAt K T idx = .andGate [idx - claOffGen K, K + (idx - claOffGen K)] := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, h1, ↓reduceIte]

private theorem claGateAt_prop {K T idx : Nat}
    (h0 : claOffProp K ≤ idx) (h1 : idx < claOffCTerm K) :
    claGateAt K T idx = .orGate [idx - claOffProp K, K + (idx - claOffProp K)] := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega, h1, ↓reduceIte]

private theorem claGateAt_cTerm {K T idx : Nat}
    (h0 : claOffCTerm K ≤ idx) (h1 : idx < claOffCarry K) :
    let q := idx - claOffCTerm K
    let p := q / K
    let j := q % K
    claGateAt K T idx =
      if j < p then .andGate ((claOffGen K + j) :: ((listIco (j + 1) p).map (claOffProp K + ·)))
      else .const false := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega,
    show ¬ idx < claOffCTerm K by comega, h1, ↓reduceIte]

private theorem claGateAt_carry {K T idx : Nat}
    (h0 : claOffCarry K ≤ idx) (h1 : idx < claOffNotCarry K) :
    let p := idx - claOffCarry K
    claGateAt K T idx = .orGate ((List.range p).map fun j => claOffCTerm K + p * K + j) := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega,
    show ¬ idx < claOffCTerm K by comega, show ¬ idx < claOffCarry K by comega, h1, ↓reduceIte]

private theorem claGateAt_notCarry {K T idx : Nat}
    (h0 : claOffNotCarry K ≤ idx) (h1 : idx < claOffM0 K) :
    claGateAt K T idx = .neg (claOffCarry K + (idx - claOffNotCarry K)) := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega,
    show ¬ idx < claOffCTerm K by comega, show ¬ idx < claOffCarry K by comega,
    show ¬ idx < claOffNotCarry K by comega, h1, ↓reduceIte]

private theorem claGateAt_m0 {K T idx : Nat}
    (h0 : claOffM0 K ≤ idx) (h1 : idx < claOffM1 K) :
    let p := idx - claOffM0 K
    claGateAt K T idx = .andGate [p, K + p, claOffCarry K + p] := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega,
    show ¬ idx < claOffCTerm K by comega, show ¬ idx < claOffCarry K by comega,
    show ¬ idx < claOffNotCarry K by comega, show ¬ idx < claOffM0 K by comega, h1, ↓reduceIte]

private theorem claGateAt_m1 {K T idx : Nat}
    (h0 : claOffM1 K ≤ idx) (h1 : idx < claOffM2 K) :
    let p := idx - claOffM1 K
    claGateAt K T idx = .andGate [p, claOffNotO K + p, claOffNotCarry K + p] := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega,
    show ¬ idx < claOffCTerm K by comega, show ¬ idx < claOffCarry K by comega,
    show ¬ idx < claOffNotCarry K by comega, show ¬ idx < claOffM0 K by comega,
    show ¬ idx < claOffM1 K by comega, h1, ↓reduceIte]

private theorem claGateAt_m2 {K T idx : Nat}
    (h0 : claOffM2 K ≤ idx) (h1 : idx < claOffM3 K) :
    let p := idx - claOffM2 K
    claGateAt K T idx = .andGate [claOffNotE K + p, K + p, claOffNotCarry K + p] := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega,
    show ¬ idx < claOffCTerm K by comega, show ¬ idx < claOffCarry K by comega,
    show ¬ idx < claOffNotCarry K by comega, show ¬ idx < claOffM0 K by comega,
    show ¬ idx < claOffM1 K by comega, show ¬ idx < claOffM2 K by comega, h1, ↓reduceIte]

private theorem claGateAt_m3 {K T idx : Nat}
    (h0 : claOffM3 K ≤ idx) (h1 : idx < claOffSum K) :
    let p := idx - claOffM3 K
    claGateAt K T idx = .andGate [claOffNotE K + p, claOffNotO K + p, claOffCarry K + p] := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega,
    show ¬ idx < claOffCTerm K by comega, show ¬ idx < claOffCarry K by comega,
    show ¬ idx < claOffNotCarry K by comega, show ¬ idx < claOffM0 K by comega,
    show ¬ idx < claOffM1 K by comega, show ¬ idx < claOffM2 K by comega,
    show ¬ idx < claOffM3 K by comega, h1, ↓reduceIte]

private theorem claGateAt_sum {K T idx : Nat}
    (h0 : claOffSum K ≤ idx) (h1 : idx < claOffNotSum K) :
    let p := idx - claOffSum K
    claGateAt K T idx =
      if p < K then .orGate [claOffM0 K + p, claOffM1 K + p, claOffM2 K + p, claOffM3 K + p]
      else .andGate [claOffCarry K + K] := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega,
    show ¬ idx < claOffCTerm K by comega, show ¬ idx < claOffCarry K by comega,
    show ¬ idx < claOffNotCarry K by comega, show ¬ idx < claOffM0 K by comega,
    show ¬ idx < claOffM1 K by comega, show ¬ idx < claOffM2 K by comega,
    show ¬ idx < claOffM3 K by comega, show ¬ idx < claOffSum K by comega, h1, ↓reduceIte]

private theorem claGateAt_notSum {K T idx : Nat}
    (h0 : claOffNotSum K ≤ idx) (h1 : idx < claOffGtTerm K) :
    claGateAt K T idx = .neg (claOffSum K + (idx - claOffNotSum K)) := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega,
    show ¬ idx < claOffCTerm K by comega, show ¬ idx < claOffCarry K by comega,
    show ¬ idx < claOffNotCarry K by comega, show ¬ idx < claOffM0 K by comega,
    show ¬ idx < claOffM1 K by comega, show ¬ idx < claOffM2 K by comega,
    show ¬ idx < claOffM3 K by comega, show ¬ idx < claOffSum K by comega,
    show ¬ idx < claOffNotSum K by comega, h1, ↓reduceIte]

private theorem claGateAt_gtTerm {K T idx : Nat}
    (h0 : claOffGtTerm K ≤ idx) (h1 : idx < claOffEqTerm K) :
    let p := idx - claOffGtTerm K
    claGateAt K T idx =
      if T.testBit p then .const false
      else .andGate ((claOffSum K + p) :: ((listIco (p + 1) (K + 1)).map fun r =>
        if T.testBit r then claOffSum K + r else claOffNotSum K + r)) := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega,
    show ¬ idx < claOffCTerm K by comega, show ¬ idx < claOffCarry K by comega,
    show ¬ idx < claOffNotCarry K by comega, show ¬ idx < claOffM0 K by comega,
    show ¬ idx < claOffM1 K by comega, show ¬ idx < claOffM2 K by comega,
    show ¬ idx < claOffM3 K by comega, show ¬ idx < claOffSum K by comega,
    show ¬ idx < claOffNotSum K by comega, show ¬ idx < claOffGtTerm K by comega, h1, ↓reduceIte]

private theorem claGateAt_eqTerm {K T : Nat} :
    claGateAt K T (claOffEqTerm K) =
      .andGate ((List.range (K + 1)).map fun r =>
        if T.testBit r then claOffSum K + r else claOffNotSum K + r) := by
  rw [claGateAt]
  simp only [show ¬ claOffEqTerm K < claOffNotE K by comega,
    show ¬ claOffEqTerm K < claOffNotO K by comega, show ¬ claOffEqTerm K < claOffGen K by comega,
    show ¬ claOffEqTerm K < claOffProp K by comega, show ¬ claOffEqTerm K < claOffCTerm K by comega,
    show ¬ claOffEqTerm K < claOffCarry K by comega, show ¬ claOffEqTerm K < claOffNotCarry K by comega,
    show ¬ claOffEqTerm K < claOffM0 K by comega, show ¬ claOffEqTerm K < claOffM1 K by comega,
    show ¬ claOffEqTerm K < claOffM2 K by comega, show ¬ claOffEqTerm K < claOffM3 K by comega,
    show ¬ claOffEqTerm K < claOffSum K by comega, show ¬ claOffEqTerm K < claOffNotSum K by comega,
    show ¬ claOffEqTerm K < claOffGtTerm K by comega,
    show ¬ claOffEqTerm K < claOffEqTerm K by omega, ↓reduceIte]

private theorem claGateAt_out {K T idx : Nat} (h0 : claOffEqTerm K < idx) :
    claGateAt K T idx =
      .orGate (claOffEqTerm K :: (List.range (K + 1)).map (claOffGtTerm K + ·)) := by
  rw [claGateAt]
  simp only [show ¬ idx < claOffNotE K by comega, show ¬ idx < claOffNotO K by comega,
    show ¬ idx < claOffGen K by comega, show ¬ idx < claOffProp K by comega,
    show ¬ idx < claOffCTerm K by comega, show ¬ idx < claOffCarry K by comega,
    show ¬ idx < claOffNotCarry K by comega, show ¬ idx < claOffM0 K by comega,
    show ¬ idx < claOffM1 K by comega, show ¬ idx < claOffM2 K by comega,
    show ¬ idx < claOffM3 K by comega, show ¬ idx < claOffSum K by comega,
    show ¬ idx < claOffNotSum K by comega, show ¬ idx < claOffGtTerm K by comega,
    show ¬ idx < claOffEqTerm K by omega, show ¬ idx = claOffEqTerm K by omega, ↓reduceIte]

/-- Constant-depth pure-`AC⁰` (`depth ≤ 7`) circuit over `2 * K` input bits `(E_0..E_{K-1},
O_0..O_{K-1})` computing `decide (T ≤ E + O)` via prefix carry-lookahead and bit-prefix
constant comparison. -/
def claAddCompareCircuit (m K T : Nat) : ACC0Circuit m where
  varCount := 2 * K
  gates := (List.range (claTotalGates K)).map (claGateAt K T)
  output := claOffOut K

private theorem claGateAt_isPureAC0 (K T idx : Nat) : isPureAC0Gate (claGateAt K T idx) = true := by
  by_cases h0 : idx < claOffNotE K
  · rw [claGateAt_in h0]; rfl
  · by_cases h1 : idx < claOffNotO K
    · rw [claGateAt_notE (Nat.le_of_not_lt h0) h1]; rfl
    · by_cases h2 : idx < claOffGen K
      · rw [claGateAt_notO (Nat.le_of_not_lt h1) h2]; rfl
      · by_cases h3 : idx < claOffProp K
        · rw [claGateAt_gen (Nat.le_of_not_lt h2) h3]; rfl
        · by_cases h4 : idx < claOffCTerm K
          · rw [claGateAt_prop (Nat.le_of_not_lt h3) h4]; rfl
          · by_cases h5 : idx < claOffCarry K
            · rw [claGateAt_cTerm (Nat.le_of_not_lt h4) h5]; split_ifs <;> rfl
            · by_cases h6 : idx < claOffNotCarry K
              · rw [claGateAt_carry (Nat.le_of_not_lt h5) h6]; rfl
              · by_cases h7 : idx < claOffM0 K
                · rw [claGateAt_notCarry (Nat.le_of_not_lt h6) h7]; rfl
                · by_cases h8 : idx < claOffM1 K
                  · rw [claGateAt_m0 (Nat.le_of_not_lt h7) h8]; rfl
                  · by_cases h9 : idx < claOffM2 K
                    · rw [claGateAt_m1 (Nat.le_of_not_lt h8) h9]; rfl
                    · by_cases h10 : idx < claOffM3 K
                      · rw [claGateAt_m2 (Nat.le_of_not_lt h9) h10]; rfl
                      · by_cases h11 : idx < claOffSum K
                        · rw [claGateAt_m3 (Nat.le_of_not_lt h10) h11]; rfl
                        · by_cases h12 : idx < claOffNotSum K
                          · rw [claGateAt_sum (Nat.le_of_not_lt h11) h12]; split_ifs <;> rfl
                          · by_cases h13 : idx < claOffGtTerm K
                            · rw [claGateAt_notSum (Nat.le_of_not_lt h12) h13]; rfl
                            · by_cases h14 : idx < claOffEqTerm K
                              · rw [claGateAt_gtTerm (Nat.le_of_not_lt h13) h14]; split_ifs <;> rfl
                              · by_cases h15 : idx = claOffEqTerm K
                                · subst h15; rw [claGateAt_eqTerm]; rfl
                                · rw [claGateAt_out (by omega)]; rfl

private theorem claGateAt_valid (K T idx : Nat) (hidx : idx < claTotalGates K) :
    (claGateAt K T idx).valid (2 * K) idx = true := by
  by_cases h0 : idx < claOffNotE K
  · rw [claGateAt_in h0]; simp [ACC0GateOp.valid]; comega
  · by_cases h1 : idx < claOffNotO K
    · rw [claGateAt_notE (Nat.le_of_not_lt h0) h1]; simp [ACC0GateOp.valid]; comega
    · by_cases h2 : idx < claOffGen K
      · rw [claGateAt_notO (Nat.le_of_not_lt h1) h2]; simp [ACC0GateOp.valid]; comega
      · by_cases h3 : idx < claOffProp K
        · rw [claGateAt_gen (Nat.le_of_not_lt h2) h3]; simp [ACC0GateOp.valid]; comega
        · by_cases h4 : idx < claOffCTerm K
          · rw [claGateAt_prop (Nat.le_of_not_lt h3) h4]; simp [ACC0GateOp.valid]; comega
          · by_cases h5 : idx < claOffCarry K
            · rw [claGateAt_cTerm (Nat.le_of_not_lt h4) h5]
              split_ifs with hjp
              · simp only [ACC0GateOp.valid, List.all_eq_true, List.mem_cons, List.mem_map,
                  mem_listIco, decide_eq_true_eq]
                have hKpos : 0 < K := by
                  by_cases hKz : K = 0
                  · subst hKz; dsimp only [claOffCTerm, claOffCarry] at h4 h5; omega
                  · omega
                have hj_lt : (idx - claOffCTerm K) % K < K := Nat.mod_lt _ hKpos
                have hp_lt : (idx - claOffCTerm K) / K < K + 1 := by
                  refine Nat.div_lt_of_lt_mul ?_
                  have hlt : idx - claOffCTerm K < (K + 1) * K := by comega
                  rwa [Nat.mul_comm]
                rintro s (rfl | ⟨u, hu, rfl⟩) <;> comega
              · rfl
            · by_cases h6 : idx < claOffNotCarry K
              · rw [claGateAt_carry (Nat.le_of_not_lt h5) h6]
                simp only [ACC0GateOp.valid, List.all_eq_true, List.mem_map, List.mem_range,
                  decide_eq_true_eq]
                intro s ⟨j, hj, hseq⟩
                subst hseq
                have hpK : idx - claOffCarry K < K + 1 := by comega
                have hKpos : 0 < K := by
                  by_cases hKz : K = 0
                  · subst hKz; dsimp only [claOffCarry, claOffNotCarry] at h5 h6 hj; omega
                  · omega
                have hmul : (idx - claOffCarry K) * K + j < (K + 1) * K := by nlinarith
                comega
              · by_cases h7 : idx < claOffM0 K
                · rw [claGateAt_notCarry (Nat.le_of_not_lt h6) h7]; simp [ACC0GateOp.valid]; comega
                · by_cases h8 : idx < claOffM1 K
                  · rw [claGateAt_m0 (Nat.le_of_not_lt h7) h8]; simp [ACC0GateOp.valid]; comega
                  · by_cases h9 : idx < claOffM2 K
                    · rw [claGateAt_m1 (Nat.le_of_not_lt h8) h9]; simp [ACC0GateOp.valid]; comega
                    · by_cases h10 : idx < claOffM3 K
                      · rw [claGateAt_m2 (Nat.le_of_not_lt h9) h10]; simp [ACC0GateOp.valid]; comega
                      · by_cases h11 : idx < claOffSum K
                        · rw [claGateAt_m3 (Nat.le_of_not_lt h10) h11]; simp [ACC0GateOp.valid]; comega
                        · by_cases h12 : idx < claOffNotSum K
                          · rw [claGateAt_sum (Nat.le_of_not_lt h11) h12]
                            split_ifs <;> simp [ACC0GateOp.valid] <;> comega
                          · by_cases h13 : idx < claOffGtTerm K
                            · rw [claGateAt_notSum (Nat.le_of_not_lt h12) h13]
                              simp [ACC0GateOp.valid]; comega
                            · by_cases h14 : idx < claOffEqTerm K
                              · rw [claGateAt_gtTerm (Nat.le_of_not_lt h13) h14]
                                split_ifs
                                · rfl
                                · simp only [ACC0GateOp.valid, List.all_eq_true, List.mem_cons,
                                    List.mem_map, mem_listIco, decide_eq_true_eq]
                                  rintro s (rfl | ⟨r, hr, rfl⟩)
                                  · comega
                                  · split_ifs <;> comega
                              · by_cases h15 : idx = claOffEqTerm K
                                · subst h15; rw [claGateAt_eqTerm]
                                  simp only [ACC0GateOp.valid, List.all_eq_true, List.mem_map,
                                    List.mem_range, decide_eq_true_eq]
                                  intro s ⟨r, hr, hseq⟩
                                  subst hseq
                                  split_ifs <;> comega
                                · rw [claGateAt_out (by omega)]
                                  simp only [ACC0GateOp.valid, List.all_eq_true, List.mem_cons,
                                    List.mem_map, List.mem_range, decide_eq_true_eq]
                                  rintro s (rfl | ⟨p, hp, rfl⟩) <;> comega

/-- Well-formedness and pure-`AC⁰` certificate for `claAddCompareCircuit`. -/
theorem claAddCompareCircuit_wf (m K T : Nat) :
    (claAddCompareCircuit m K T).WellFormed ∧ ACC0IsPureAC0 (claAddCompareCircuit m K T) := by
  refine ⟨⟨?_, fun i => ?_⟩, fun g hg => ?_⟩
  · simp [claAddCompareCircuit]
  · simp only [claAddCompareCircuit, List.getElem_map, List.getElem_range]
    exact claGateAt_valid K T i.val (by simpa [claAddCompareCircuit] using i.isLt)
  · simp only [claAddCompareCircuit, List.mem_map, List.mem_range] at hg
    obtain ⟨idx, _, rfl⟩ := hg; exact claGateAt_isPureAC0 K T idx

/-- Total gate count of `claAddCompareCircuit m K T`: equals `(K + 1) * K + 14 * K + 6`. -/
theorem claAddCompareCircuit_size (m K T : Nat) :
    (claAddCompareCircuit m K T).gates.length = claTotalGates K := by simp [claAddCompareCircuit]

private theorem claDepth_bound (m K T : Nat) : (claAddCompareCircuit m K T).depth ≤ 7 := by
  let gs := (claAddCompareCircuit m K T).gates
  have hlen : gs.length = claTotalGates K := claAddCompareCircuit_size m K T
  have hget : ∀ idx (h : idx < claTotalGates K), gs[idx]'(hlen ▸ h) = claGateAt K T idx :=
    fun idx h => by simp [gs, claAddCompareCircuit]
  have hd_step : ∀ idx (h : idx < claTotalGates K),
      (acc0Depths gs).getD idx 0 = acc0GateDepth (acc0Depths gs) (claGateAt K T idx) := by
    intro idx h
    have hv : (gs[idx]'(hlen ▸ h)).valid (2 * K) idx = true := by
      rw [hget idx h]; exact claGateAt_valid K T idx h
    rw [acc0Depths_getD_eq (2 * K) gs idx (hlen ▸ h) hv, hget idx h]
  have hd_layer0 : ∀ idx, idx < claOffGen K → (acc0Depths gs).getD idx 0 = 0 := by
    intro idx h; rw [hd_step idx (by comega)]
    by_cases h0 : idx < claOffNotE K
    · rw [claGateAt_in h0]; rfl
    · by_cases h1 : idx < claOffNotO K
      · rw [claGateAt_notE (Nat.le_of_not_lt h0) h1, acc0GateDepth, hd_step _ (by comega),
          claGateAt_in (by comega)]; rfl
      · rw [claGateAt_notO (Nat.le_of_not_lt h1) h, acc0GateDepth, hd_step _ (by comega),
          claGateAt_in (by comega)]; rfl
  have hd_layer1 : ∀ idx, idx < claOffCTerm K → (acc0Depths gs).getD idx 0 ≤ 1 := by
    intro idx h
    by_cases h2 : idx < claOffGen K
    · rw [hd_layer0 idx h2]; exact Nat.zero_le 1
    · rw [hd_step idx (by comega)]
      by_cases h3 : idx < claOffProp K
      · rw [claGateAt_gen (Nat.le_of_not_lt h2) h3, acc0GateDepth]
        refine Nat.add_le_add_left (foldl_max_getD_le _ (fun s => s) (acc0Depths gs) 0 fun s hs => ?_) 1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact le_of_eq (hd_layer0 _ (by comega))
      · rw [claGateAt_prop (Nat.le_of_not_lt h3) h, acc0GateDepth]
        refine Nat.add_le_add_left (foldl_max_getD_le _ (fun s => s) (acc0Depths gs) 0 fun s hs => ?_) 1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl <;> exact le_of_eq (hd_layer0 _ (by comega))
  have hd_layer2 : ∀ idx, idx < claOffCarry K → (acc0Depths gs).getD idx 0 ≤ 2 := by
    intro idx h
    by_cases h4 : idx < claOffCTerm K
    · exact (hd_layer1 idx h4).trans (by decide)
    · rw [hd_step idx (by comega), claGateAt_cTerm (Nat.le_of_not_lt h4) h]
      split_ifs
      · simp only [acc0GateDepth]
        refine Nat.add_le_add_left (foldl_max_getD_le _ (fun s => s) (acc0Depths gs) 1 fun s hs => ?_) 1
        simp only [List.mem_cons, List.mem_map, mem_listIco] at hs
        have hKpos : 0 < K := by
          by_cases hKz : K = 0
          · subst hKz; dsimp only [claOffCTerm, claOffCarry] at h4 h; omega
          · omega
        rcases hs with rfl | ⟨u, hu, rfl⟩
        · have hj_lt : (idx - claOffCTerm K) % K < K := Nat.mod_lt _ hKpos
          exact hd_layer1 _ (by comega)
        · have hp_le : (idx - claOffCTerm K) / K ≤ K := by
            refine Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul ?_)
            have hlt : idx - claOffCTerm K < (K + 1) * K := by comega
            rwa [Nat.mul_comm]
          exact hd_layer1 _ (by comega)
      · simp [acc0GateDepth]
  have hd_carry : ∀ idx, idx < claOffNotCarry K → (acc0Depths gs).getD idx 0 ≤ 3 := by
    intro idx h
    by_cases h5 : idx < claOffCarry K
    · exact (hd_layer2 idx h5).trans (by decide)
    · rw [hd_step idx (by comega), claGateAt_carry (Nat.le_of_not_lt h5) h, acc0GateDepth]
      refine Nat.add_le_add_left (foldl_max_getD_le _ (fun s => s) (acc0Depths gs) 2 fun s hs => ?_) 1
      simp only [List.mem_map, List.mem_range] at hs; obtain ⟨j, hj, hseq⟩ := hs; subst hseq
      have hKpos : 0 < K := by
        by_cases hKz : K = 0
        · subst hKz; dsimp only [claOffCarry, claOffNotCarry] at h5 h hj; omega
        · omega
      have hpK : idx - claOffCarry K < K + 1 := by comega
      have hmul : (idx - claOffCarry K) * K + j < (K + 1) * K := by nlinarith
      exact hd_layer2 _ (by comega)
  have hd_layer3 : ∀ idx, idx < claOffM0 K → (acc0Depths gs).getD idx 0 ≤ 3 := by
    intro idx h
    by_cases h6 : idx < claOffNotCarry K
    · exact hd_carry idx h6
    · rw [hd_step idx (by comega), claGateAt_notCarry (Nat.le_of_not_lt h6) h, acc0GateDepth]
      exact hd_carry _ (by comega)
  have hd_layer4 : ∀ idx, idx < claOffSum K → (acc0Depths gs).getD idx 0 ≤ 4 := by
    intro idx h
    by_cases h7 : idx < claOffM0 K
    · exact (hd_layer3 idx h7).trans (by decide)
    · rw [hd_step idx (by comega)]
      have harg : ∀ (l : List Nat), (∀ s ∈ l, s < claOffM0 K) →
          acc0GateDepth (acc0Depths gs) (.andGate l) ≤ 4 := fun l hl => by
        simp only [acc0GateDepth]
        exact Nat.add_le_add_left (foldl_max_getD_le l (fun s => s) (acc0Depths gs) 3
          fun s hs => hd_layer3 s (hl s hs)) 1
      by_cases h8 : idx < claOffM1 K
      · rw [claGateAt_m0 (Nat.le_of_not_lt h7) h8]; refine harg _ fun s hs => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> comega
      · by_cases h9 : idx < claOffM2 K
        · rw [claGateAt_m1 (Nat.le_of_not_lt h8) h9]; refine harg _ fun s hs => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> comega
        · by_cases h10 : idx < claOffM3 K
          · rw [claGateAt_m2 (Nat.le_of_not_lt h9) h10]; refine harg _ fun s hs => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> comega
          · rw [claGateAt_m3 (Nat.le_of_not_lt h10) h]; refine harg _ fun s hs => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl <;> comega
  have hd_sum : ∀ idx, idx < claOffNotSum K → (acc0Depths gs).getD idx 0 ≤ 5 := by
    intro idx h
    by_cases h11 : idx < claOffSum K
    · exact (hd_layer4 idx h11).trans (by decide)
    · rw [hd_step idx (by comega), claGateAt_sum (Nat.le_of_not_lt h11) h]; split_ifs
      · simp only [acc0GateDepth]
        refine Nat.add_le_add_left (foldl_max_getD_le _ (fun s => s) (acc0Depths gs) 4 fun s hs => ?_) 1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl | rfl | rfl <;> exact hd_layer4 _ (by comega)
      · simp only [acc0GateDepth]
        refine Nat.add_le_add_left
          (foldl_max_getD_le [claOffCarry K + K] (fun s => s) (acc0Depths gs) 4 fun s hs => ?_) 1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; subst hs
        exact (hd_layer3 _ (by comega)).trans (by decide)
  have hd_layer5 : ∀ idx, idx < claOffGtTerm K → (acc0Depths gs).getD idx 0 ≤ 5 := by
    intro idx h
    by_cases h12 : idx < claOffNotSum K
    · exact hd_sum idx h12
    · rw [hd_step idx (by comega), claGateAt_notSum (Nat.le_of_not_lt h12) h, acc0GateDepth]
      exact hd_sum _ (by comega)
  have hd_layer6 : ∀ idx, idx < claOffOut K → (acc0Depths gs).getD idx 0 ≤ 6 := by
    intro idx h
    by_cases h13 : idx < claOffGtTerm K
    · exact (hd_layer5 idx h13).trans (by decide)
    · rw [hd_step idx (by comega)]
      by_cases h14 : idx < claOffEqTerm K
      · rw [claGateAt_gtTerm (Nat.le_of_not_lt h13) h14]; split_ifs
        · simp [acc0GateDepth]
        · simp only [acc0GateDepth]
          refine Nat.add_le_add_left (foldl_max_getD_le _ (fun s => s) (acc0Depths gs) 5 fun s hs => ?_) 1
          simp only [List.mem_cons, List.mem_map, mem_listIco] at hs
          rcases hs with rfl | ⟨r, hr, hseq⟩
          · exact hd_layer5 _ (by comega)
          · subst hseq; split_ifs <;> exact hd_layer5 _ (by comega)
      · have hisEq : idx = claOffEqTerm K := by comega
        subst hisEq; rw [claGateAt_eqTerm, acc0GateDepth]
        refine Nat.add_le_add_left (foldl_max_getD_le _ (fun s => s) (acc0Depths gs) 5 fun s hs => ?_) 1
        simp only [List.mem_map, List.mem_range] at hs; obtain ⟨r, hr, hseq⟩ := hs; subst hseq
        split_ifs <;> exact hd_layer5 _ (by comega)
  refine acc0Circuit_depth_le_of_gates _ 7 fun idx hidx => ?_; rw [hlen] at hidx
  by_cases h15 : idx < claOffOut K
  · exact (hd_layer6 idx h15).trans (by decide)
  · have hisOut : idx = claOffOut K := by comega
    subst hisOut; rw [hd_step (claOffOut K) hidx, claGateAt_out (by comega), acc0GateDepth]
    refine Nat.add_le_add_left (foldl_max_getD_le _ (fun s => s) (acc0Depths gs) 6 fun s hs => ?_) 1
    simp only [List.mem_cons, List.mem_map, List.mem_range] at hs
    rcases hs with rfl | ⟨p, hp, hseq⟩ <;> [exact hd_layer6 _ (by comega); (subst hseq; exact hd_layer6 _ (by comega))]

/-- Constant-depth `AC⁰` depth bound for `claAddCompareCircuit m K T`: depth is at most `7`. -/
theorem claAddCompareCircuit_depth_le (m K T : Nat) : (claAddCompareCircuit m K T).depth ≤ 7 :=
  claDepth_bound m K T

-- Pure-`Nat` binary carry and addition-bit correctness helpers.

private def addCarry (E O : Nat) : Nat → Bool
  | 0 => false
  | p + 1 => (E.testBit p && O.testBit p) || ((E.testBit p || O.testBit p) && addCarry E O p)

private theorem testBit_eq_decide_div_mod :
    ∀ (a p : Nat), a.testBit p = decide ((a / 2 ^ p) % 2 = 1)
  | a, 0 => by simp only [Nat.testBit_zero, Nat.pow_zero, Nat.div_one]
  | a, p + 1 => by
      rw [Nat.testBit_succ, testBit_eq_decide_div_mod (a / 2) p, Nat.div_div_eq_div_mul, ← Nat.pow_succ']

private theorem mod_two_pow_succ (a p : Nat) :
    a % 2 ^ (p + 1) = a % 2 ^ p + 2 ^ p * (if a.testBit p then 1 else 0) := by
  rw [testBit_eq_decide_div_mod]
  have hdiv : a / 2 ^ p = 2 * (a / 2 ^ (p + 1)) + (a / 2 ^ p) % 2 := by
    rw [Nat.pow_succ 2 p, ← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod (a / 2 ^ p) 2; omega
  have ha1 : a = 2 ^ (p + 1) * (a / 2 ^ (p + 1)) + a % 2 ^ (p + 1) := (Nat.div_add_mod a (2 ^ (p + 1))).symm
  have ha2 : a = 2 ^ p * (a / 2 ^ p) + a % 2 ^ p := (Nat.div_add_mod a (2 ^ p)).symm
  have hmod : (a / 2 ^ p) % 2 = if decide ((a / 2 ^ p) % 2 = 1) then 1 else 0 := by
    rcases Nat.mod_two_eq_zero_or_one (a / 2 ^ p) with h0 | h0 <;> simp [h0]
  have hlt1 : a % 2 ^ (p + 1) < 2 ^ (p + 1) := Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hlt2 : a % 2 ^ p + 2 ^ p * ((a / 2 ^ p) % 2) < 2 ^ (p + 1) := by
    have hrem : a % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.pow_pos (by decide))
    have hle1 : (a / 2 ^ p) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
    have hmul : 2 ^ p * ((a / 2 ^ p) % 2) ≤ 2 ^ p := by simpa using Nat.mul_le_mul_left (2 ^ p) hle1
    rw [Nat.pow_succ]; omega
  have heq : 2 ^ (p + 1) * (a / 2 ^ (p + 1)) + a % 2 ^ (p + 1) =
      2 ^ (p + 1) * (a / 2 ^ (p + 1)) + (a % 2 ^ p + 2 ^ p * ((a / 2 ^ p) % 2)) := by
    calc 2 ^ (p + 1) * (a / 2 ^ (p + 1)) + a % 2 ^ (p + 1) = a := ha1.symm
      _ = 2 ^ p * (2 * (a / 2 ^ (p + 1)) + (a / 2 ^ p) % 2) + a % 2 ^ p := by rw [← hdiv]; exact ha2
      _ = 2 ^ (p + 1) * (a / 2 ^ (p + 1)) + (a % 2 ^ p + 2 ^ p * ((a / 2 ^ p) % 2)) := by
          rw [Nat.pow_succ]; ring
  rw [← hmod]; omega

private theorem addCarry_eq_div (E O : Nat) :
    ∀ p : Nat, (if addCarry E O p then 1 else 0) = (E % 2 ^ p + O % 2 ^ p) / 2 ^ p
  | 0 => by simp [addCarry, Nat.mod_one]
  | p + 1 => by
      have ih := addCarry_eq_div E O p
      rw [mod_two_pow_succ E p, mod_two_pow_succ O p]
      have hrem_lt : (E % 2 ^ p + O % 2 ^ p) % 2 ^ p < 2 ^ p := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hsum_eo : E % 2 ^ p + O % 2 ^ p =
          2 ^ p * (if addCarry E O p then 1 else 0) + (E % 2 ^ p + O % 2 ^ p) % 2 ^ p := by
        rw [ih]; exact (Nat.div_add_mod _ _).symm
      have hrearr :
          E % 2 ^ p + 2 ^ p * (if E.testBit p then 1 else 0) +
            (O % 2 ^ p + 2 ^ p * (if O.testBit p then 1 else 0)) =
          (E % 2 ^ p + O % 2 ^ p) % 2 ^ p +
            2 ^ p * ((if E.testBit p then 1 else 0) + (if O.testBit p then 1 else 0) +
              (if addCarry E O p then 1 else 0)) := by linarith [hsum_eo]
      rw [hrearr, Nat.pow_succ 2 p, ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
      conv_lhs => unfold addCarry
      cases E.testBit p <;> cases O.testBit p <;> cases addCarry E O p <;> rfl

private theorem add_testBit_eq_xor (E O p : Nat) :
    (E + O).testBit p = xor (E.testBit p) (xor (O.testBit p) (addCarry E O p)) := by
  have hcarry := addCarry_eq_div E O p
  have hE : E = 2 ^ p * (E / 2 ^ p) + E % 2 ^ p := (Nat.div_add_mod _ _).symm
  have hO : O = 2 ^ p * (O / 2 ^ p) + O % 2 ^ p := (Nat.div_add_mod _ _).symm
  have hrem_lt : (E % 2 ^ p + O % 2 ^ p) % 2 ^ p < 2 ^ p :=
    Nat.mod_lt _ (Nat.pow_pos (by decide))
  have hsum : E % 2 ^ p + O % 2 ^ p =
      2 ^ p * (if addCarry E O p then 1 else 0) + (E % 2 ^ p + O % 2 ^ p) % 2 ^ p := by
    rw [hcarry]; exact (Nat.div_add_mod _ _).symm
  have hEO : E + O = (E % 2 ^ p + O % 2 ^ p) % 2 ^ p +
      2 ^ p * (E / 2 ^ p + O / 2 ^ p + (if addCarry E O p then 1 else 0)) := by
    linarith [hE, hO, hsum]
  have hdiv : (E + O) / 2 ^ p =
      E / 2 ^ p + O / 2 ^ p + (if addCarry E O p then 1 else 0) := by
    rw [hEO, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hrem_lt,
      Nat.zero_add]
  rw [testBit_eq_decide_div_mod, testBit_eq_decide_div_mod, testBit_eq_decide_div_mod, hdiv]
  have hE2 := Nat.div_add_mod (E / 2 ^ p) 2
  have hO2 := Nat.div_add_mod (O / 2 ^ p) 2
  have hmod_sum :
      (E / 2 ^ p + O / 2 ^ p + (if addCarry E O p then 1 else 0)) % 2 =
      ((E / 2 ^ p) % 2 + (O / 2 ^ p) % 2 + (if addCarry E O p then 1 else 0)) % 2 := by
    conv_lhs => rw [← hE2, ← hO2]
    omega
  rw [hmod_sum]
  rcases Nat.mod_two_eq_zero_or_one (E / 2 ^ p) with hE0 | hE0 <;>
    rcases Nat.mod_two_eq_zero_or_one (O / 2 ^ p) with hO0 | hO0 <;>
    cases hc : addCarry E O p <;>
    simp [hE0, hO0]

private theorem addCarry_iff_exists_lookahead (E O : Nat) :
    ∀ p : Nat, addCarry E O p = true ↔
      ∃ j < p, (E.testBit j = true ∧ O.testBit j = true) ∧
        ∀ u, j + 1 ≤ u → u < p → (E.testBit u = true ∨ O.testBit u = true)
  | 0 => by simp [addCarry]
  | p + 1 => by
      have ih := addCarry_iff_exists_lookahead E O p
      simp only [addCarry, Bool.or_eq_true, Bool.and_eq_true, ih]
      constructor
      · rintro (⟨hEp, hOp⟩ | ⟨hprop, j, hj, hgen, hall⟩)
        · exact ⟨p, Nat.lt_succ_self p, ⟨hEp, hOp⟩, fun u hu1 hu2 => by omega⟩
        · refine ⟨j, Nat.lt_succ_of_lt hj, hgen, fun u hu1 hu2 => ?_⟩
          by_cases hup : u < p
          · exact hall u hu1 hup
          · have : u = p := by omega
            subst this; exact hprop
      · rintro ⟨j, hj, hgen, hall⟩
        by_cases hjp : j = p
        · subst hjp; exact Or.inl hgen
        · have hj' : j < p := by omega
          refine Or.inr ⟨hall p (by omega) (Nat.lt_succ_self p), j, hj', hgen, fun u hu1 hu2 => ?_⟩
          exact hall u hu1 (Nat.lt_succ_of_lt hu2)

private theorem nat_le_iff_bits_eq_or_gt (S T : Nat) :
    ∀ K : Nat, S < 2 ^ K → T < 2 ^ K →
      (T ≤ S ↔
        (∀ r < K, S.testBit r = T.testBit r) ∨
        ∃ p < K, T.testBit p = false ∧ S.testBit p = true ∧
          ∀ r, p + 1 ≤ r → r < K → S.testBit r = T.testBit r)
  | 0, hS, hT => by
      have : S = 0 := by omega
      have : T = 0 := by omega
      subst_vars; simp
  | K + 1, hS, hT => by
      have hS_mod : S % 2 ^ K < 2 ^ K := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hT_mod : T % 2 ^ K < 2 ^ K := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have hS_div : S / 2 ^ K = if S.testBit K then 1 else 0 := by
        rw [testBit_eq_decide_div_mod]
        have hlt2 : S / 2 ^ K < 2 := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_succ])
        have hmod : (S / 2 ^ K) % 2 = S / 2 ^ K := Nat.mod_eq_of_lt hlt2
        rw [hmod]
        by_cases h0 : S / 2 ^ K = 0
        · simp [h0]
        · have h1 : S / 2 ^ K = 1 := by omega
          simp [h1]
      have hT_div : T / 2 ^ K = if T.testBit K then 1 else 0 := by
        rw [testBit_eq_decide_div_mod]
        have hlt2 : T / 2 ^ K < 2 := Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_succ])
        have hmod : (T / 2 ^ K) % 2 = T / 2 ^ K := Nat.mod_eq_of_lt hlt2
        rw [hmod]
        by_cases h0 : T / 2 ^ K = 0
        · simp [h0]
        · have h1 : T / 2 ^ K = 1 := by omega
          simp [h1]
      have hS_rep : S = 2 ^ K * (if S.testBit K then 1 else 0) + S % 2 ^ K := by
        rw [← hS_div]; exact (Nat.div_add_mod _ _).symm
      have hT_rep : T = 2 ^ K * (if T.testBit K then 1 else 0) + T % 2 ^ K := by
        rw [← hT_div]; exact (Nat.div_add_mod _ _).symm
      have hmod_bit : ∀ (a r : Nat), r < K → (a % 2 ^ K).testBit r = a.testBit r := by
        intro a r hr
        rw [testBit_eq_decide_div_mod, testBit_eq_decide_div_mod]
        have hK : 2 ^ K = 2 ^ r * 2 ^ (K - r) := by rw [← Nat.pow_add]; congr 1; omega
        have h1 : a = (2 ^ r * 2 ^ (K - r)) * (a / 2 ^ K) + a % 2 ^ K := by
          rw [← hK]; exact (Nat.div_add_mod _ _).symm
        have h2 : a / 2 ^ r = 2 ^ (K - r) * (a / 2 ^ K) + (a % 2 ^ K) / 2 ^ r := by
          conv_lhs => rw [h1, Nat.mul_assoc]
          rw [Nat.mul_add_div (Nat.pow_pos (by decide))]
        have hdvd : 2 ∣ 2 ^ (K - r) := dvd_pow_self 2 (by omega)
        obtain ⟨q, hq⟩ := hdvd
        rw [h2, hq, Nat.mul_assoc, Nat.mul_add_mod]
      have ih := nat_le_iff_bits_eq_or_gt (S % 2 ^ K) (T % 2 ^ K) K hS_mod hT_mod
      cases hSK : S.testBit K <;> cases hTK : T.testBit K
      · simp only [hSK, hTK, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add] at hS_rep hT_rep
        have hle_iff : T ≤ S ↔ T % 2 ^ K ≤ S % 2 ^ K := by omega
        rw [hle_iff, ih]
        constructor
        · rintro (heq | ⟨p, hp, htp, hsp, hrest⟩)
          · left; intro r hr
            by_cases hrK : r = K
            · subst hrK; simp [hSK, hTK]
            · rw [← hmod_bit S r (by omega), ← hmod_bit T r (by omega)]
              exact heq r (by omega)
          · right; refine ⟨p, by omega, ?_, ?_, fun r hr1 hr2 => ?_⟩
            · rw [← hmod_bit T p hp]; exact htp
            · rw [← hmod_bit S p hp]; exact hsp
            · by_cases hrK : r = K
              · subst hrK; simp [hSK, hTK]
              · rw [← hmod_bit S r (by omega), ← hmod_bit T r (by omega)]
                exact hrest r hr1 (by omega)
        · rintro (heq | ⟨p, hp, htp, hsp, hrest⟩)
          · left; intro r hr; exact (hmod_bit S r hr).symm ▸ (hmod_bit T r hr).symm ▸ heq r (by omega)
          · by_cases hpK : p = K
            · subst hpK; simp [hSK] at hsp
            · right; refine ⟨p, by omega, ?_, ?_, fun r hr1 hr2 => ?_⟩
              · rw [hmod_bit T p (by omega)]; exact htp
              · rw [hmod_bit S p (by omega)]; exact hsp
              · rw [hmod_bit S r hr2, hmod_bit T r hr2]; exact hrest r hr1 (by omega)
      · have hlt : S < T := by
          simp only [hSK, hTK, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add,
            Nat.mul_one] at hS_rep hT_rep
          omega
        constructor
        · intro h; omega
        · rintro (heq | ⟨p, hp, htp, hsp, hrest⟩)
          · have := heq K (Nat.lt_succ_self K); simp [hSK, hTK] at this
          · by_cases hpK : p = K
            · subst hpK; simp [hSK] at hsp
            · have := hrest K (by omega) (Nat.lt_succ_self K); simp [hSK, hTK] at this
      · have hle : T ≤ S := by
          simp only [hSK, hTK, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.zero_add,
            Nat.mul_one] at hS_rep hT_rep
          omega
        constructor
        · intro _
          right; exact ⟨K, Nat.lt_succ_self K, hTK, hSK, fun r hr1 hr2 => by omega⟩
        · intro _; exact hle
      · simp only [hSK, hTK, ↓reduceIte, Nat.mul_one] at hS_rep hT_rep
        have hle_iff : T ≤ S ↔ T % 2 ^ K ≤ S % 2 ^ K := by omega
        rw [hle_iff, ih]
        constructor
        · rintro (heq | ⟨p, hp, htp, hsp, hrest⟩)
          · left; intro r hr
            by_cases hrK : r = K
            · subst hrK; simp [hSK, hTK]
            · rw [← hmod_bit S r (by omega), ← hmod_bit T r (by omega)]
              exact heq r (by omega)
          · right; refine ⟨p, by omega, ?_, ?_, fun r hr1 hr2 => ?_⟩
            · rw [← hmod_bit T p hp]; exact htp
            · rw [← hmod_bit S p hp]; exact hsp
            · by_cases hrK : r = K
              · subst hrK; simp [hSK, hTK]
              · rw [← hmod_bit S r (by omega), ← hmod_bit T r (by omega)]
                exact hrest r hr1 (by omega)
        · rintro (heq | ⟨p, hp, htp, hsp, hrest⟩)
          · left; intro r hr; exact (hmod_bit S r hr).symm ▸ (hmod_bit T r hr).symm ▸ heq r (by omega)
          · by_cases hpK : p = K
            · subst hpK; simp [hTK] at htp
            · right; refine ⟨p, by omega, ?_, ?_, fun r hr1 hr2 => ?_⟩
              · rw [hmod_bit T p (by omega)]; exact htp
              · rw [hmod_bit S p (by omega)]; exact hsp
              · rw [hmod_bit S r hr2, hmod_bit T r hr2]; exact hrest r hr1 (by omega)

/-- **Exact Semantic Correctness of `claAddCompareCircuit`:**
when the `2 * K` Boolean input bits encode `E, O < 2 ^ K` (LSB-first in `0..K-1` and `K..2K-1`)
and `T < 2 ^ (K + 1)`, `(claAddCompareCircuit m K T).eval x = decide (T ≤ E + O)`. -/
theorem claAddCompareCircuit_eval (m K T E O : Nat) (hE : E < 2 ^ K) (hO : O < 2 ^ K)
    (hT : T < 2 ^ (K + 1)) (x : Word) (hx : x.length = 2 * K)
    (hEx : ∀ p < K, lookup x p = E.testBit p)
    (hOx : ∀ p < K, lookup x (K + p) = O.testBit p) :
    (claAddCompareCircuit m K T).eval x = decide (T ≤ E + O) := by
  let gs := (claAddCompareCircuit m K T).gates
  let tr := acc0EvalGates m x gs []
  have hlen : gs.length = claTotalGates K := claAddCompareCircuit_size m K T
  have hget : ∀ idx (h : idx < claTotalGates K), gs[idx]'(hlen ▸ h) = claGateAt K T idx := by
    intro idx h; simp [gs, claAddCompareCircuit]
  have hev_step : ∀ idx (h : idx < claTotalGates K),
      lookup tr idx = (claGateAt K T idx).eval m x tr := by
    intro idx h
    dsimp only [tr]
    rw [acc0EvalGates_get_eq m (2 * K) x gs idx (hlen ▸ h)
      (by rw [hget idx h]; exact claGateAt_valid K T idx h), hget idx h]
  have hIn : ∀ i < 2 * K, lookup tr i = lookup x i := by
    intro i hi
    rw [hev_step i (by comega), claGateAt_in (by comega), ACC0GateOp.eval]
  have hNotE : ∀ p < K, lookup tr (claOffNotE K + p) = !(E.testBit p) := by
    intro p hp
    rw [hev_step _ (by comega), claGateAt_notE (by comega) (by comega), ACC0GateOp.eval,
      Nat.add_sub_cancel_left, hIn p (by omega), hEx p hp]
  have hNotO : ∀ p < K, lookup tr (claOffNotO K + p) = !(O.testBit p) := by
    intro p hp
    rw [hev_step _ (by comega), claGateAt_notO (by comega) (by comega), ACC0GateOp.eval,
      Nat.add_sub_cancel_left, hIn (K + p) (by omega), hOx p hp]
  have hGen : ∀ p < K, lookup tr (claOffGen K + p) = (E.testBit p && O.testBit p) := by
    intro p hp
    rw [hev_step _ (by comega), claGateAt_gen (by comega) (by comega)]
    simp only [ACC0GateOp.eval, Nat.add_sub_cancel_left, List.all_cons, List.all_nil, Bool.and_true]
    rw [hIn p (by omega), hIn (K + p) (by omega), hEx p hp, hOx p hp]
  have hProp : ∀ p < K, lookup tr (claOffProp K + p) = (E.testBit p || O.testBit p) := by
    intro p hp
    rw [hev_step _ (by comega), claGateAt_prop (by comega) (by comega)]
    simp only [ACC0GateOp.eval, Nat.add_sub_cancel_left, List.any_cons, List.any_nil, Bool.or_false]
    rw [hIn p (by omega), hIn (K + p) (by omega), hEx p hp, hOx p hp]
  have hCTerm : ∀ p j, p < K + 1 → j < K →
      lookup tr (claOffCTerm K + p * K + j) =
        decide (j < p ∧ (E.testBit j = true ∧ O.testBit j = true) ∧
          ∀ u, j + 1 ≤ u → u < p → (E.testBit u = true ∨ O.testBit u = true)) := by
    intro p j hp hj
    have hmul : p * K + j < (K + 1) * K := by nlinarith
    rw [hev_step _ (by comega), claGateAt_cTerm (by comega) (by comega)]
    have hdiv : (claOffCTerm K + p * K + j - claOffCTerm K) / K = p := by
      have : claOffCTerm K + p * K + j - claOffCTerm K = j + p * K := by omega
      rw [this, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add]
    have hmod : (claOffCTerm K + p * K + j - claOffCTerm K) % K = j := by
      have : claOffCTerm K + p * K + j - claOffCTerm K = j + p * K := by omega
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    rw [hdiv, hmod]
    by_cases hjp : j < p
    · simp only [hjp, true_and, ↓reduceIte, ACC0GateOp.eval, List.all_cons, List.all_map,
        Function.comp_def]
      rw [hGen j hj, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, List.all_eq_true, mem_listIco, decide_eq_true_eq]
      refine ⟨fun ⟨hg, hall⟩ => ⟨hg, fun u hu1 hu2 => ?_⟩,
        fun ⟨hg, hall⟩ => ⟨hg, fun u hu => ?_⟩⟩
      · have huK : u < K := by omega
        have hpr := hall u ⟨hu1, hu2⟩
        rw [hProp u huK, Bool.or_eq_true] at hpr
        exact hpr
      · have huK : u < K := by omega
        rw [hProp u huK, Bool.or_eq_true]
        exact hall u hu.1 hu.2
    · simp only [hjp, false_and, decide_false, ↓reduceIte, ACC0GateOp.eval]
  have hCarry : ∀ p, p < K + 1 → lookup tr (claOffCarry K + p) = addCarry E O p := by
    intro p hp
    rw [hev_step _ (by comega), claGateAt_carry (by comega) (by comega)]
    simp only [ACC0GateOp.eval, Nat.add_sub_cancel_left]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_map, List.any_eq_true, addCarry_iff_exists_lookahead]
    constructor
    · rintro ⟨j, hj, hct⟩
      simp only [List.mem_range] at hj
      have hjK : j < K := by omega
      have hct' := hCTerm p j hp hjK
      simp only [Function.comp_def] at hct
      rw [hct'] at hct
      exact ⟨j, (of_decide_eq_true hct).1, (of_decide_eq_true hct).2.1,
        (of_decide_eq_true hct).2.2⟩
    · rintro ⟨j, hj, hgen, hall⟩
      have hjK : j < K := by omega
      refine ⟨j, List.mem_range.mpr hj, ?_⟩
      simp only [Function.comp_def]
      rw [hCTerm p j hp hjK]
      exact decide_eq_true ⟨hj, hgen, hall⟩
  have hNotCarry : ∀ p < K, lookup tr (claOffNotCarry K + p) = !(addCarry E O p) := by
    intro p hp
    rw [hev_step _ (by comega), claGateAt_notCarry (by comega) (by comega), ACC0GateOp.eval,
      Nat.add_sub_cancel_left, hCarry p (by omega)]
  have hSum : ∀ p, p < K + 1 → lookup tr (claOffSum K + p) = (E + O).testBit p := by
    intro p hp
    rw [hev_step _ (by comega), claGateAt_sum (by comega) (by comega)]
    rw [Nat.add_sub_cancel_left]
    by_cases hpK : p < K
    · have hm0 : lookup tr (claOffM0 K + p) = (E.testBit p && O.testBit p && addCarry E O p) := by
        rw [hev_step _ (by comega), claGateAt_m0 (by comega) (by comega)]
        simp only [ACC0GateOp.eval, Nat.add_sub_cancel_left, List.all_cons, List.all_nil,
          Bool.and_true]
        rw [hIn p (by omega), hIn (K + p) (by omega), hCarry p (by omega), hEx p hpK, hOx p hpK]
        cases E.testBit p <;> cases O.testBit p <;> cases addCarry E O p <;> rfl
      have hm1 : lookup tr (claOffM1 K + p) =
          (E.testBit p && !(O.testBit p) && !(addCarry E O p)) := by
        rw [hev_step _ (by comega), claGateAt_m1 (by comega) (by comega)]
        simp only [ACC0GateOp.eval, Nat.add_sub_cancel_left, List.all_cons, List.all_nil,
          Bool.and_true]
        rw [hIn p (by omega), hNotO p hpK, hNotCarry p hpK, hEx p hpK]
        cases E.testBit p <;> cases O.testBit p <;> cases addCarry E O p <;> rfl
      have hm2 : lookup tr (claOffM2 K + p) =
          (!(E.testBit p) && O.testBit p && !(addCarry E O p)) := by
        rw [hev_step _ (by comega), claGateAt_m2 (by comega) (by comega)]
        simp only [ACC0GateOp.eval, Nat.add_sub_cancel_left, List.all_cons, List.all_nil,
          Bool.and_true]
        rw [hNotE p hpK, hIn (K + p) (by omega), hNotCarry p hpK, hOx p hpK]
        cases E.testBit p <;> cases O.testBit p <;> cases addCarry E O p <;> rfl
      have hm3 : lookup tr (claOffM3 K + p) =
          (!(E.testBit p) && !(O.testBit p) && addCarry E O p) := by
        rw [hev_step _ (by comega), claGateAt_m3 (by comega) (by comega)]
        simp only [ACC0GateOp.eval, Nat.add_sub_cancel_left, List.all_cons, List.all_nil,
          Bool.and_true]
        rw [hNotE p hpK, hNotO p hpK, hCarry p (by omega)]
        cases E.testBit p <;> cases O.testBit p <;> cases addCarry E O p <;> rfl
      simp only [hpK, ↓reduceIte, ACC0GateOp.eval, List.any_cons, List.any_nil, Bool.or_false]
      rw [hm0, hm1, hm2, hm3, add_testBit_eq_xor]
      cases E.testBit p <;> cases O.testBit p <;> cases addCarry E O p <;> rfl
    · have hpEq : p = K := by omega
      rw [hpEq]
      simp only [lt_irrefl, ↓reduceIte, ACC0GateOp.eval, List.all_cons, List.all_nil, Bool.and_true]
      rw [hCarry K (Nat.lt_succ_self K), add_testBit_eq_xor]
      have hEK : E.testBit K = false := by
        rw [testBit_eq_decide_div_mod, Nat.div_eq_of_lt hE]; rfl
      have hOK : O.testBit K = false := by
        rw [testBit_eq_decide_div_mod, Nat.div_eq_of_lt hO]; rfl
      rw [hEK, hOK]
      cases addCarry E O K <;> rfl
  have hNotSum : ∀ p, p < K + 1 → lookup tr (claOffNotSum K + p) = !((E + O).testBit p) := by
    intro p hp
    rw [hev_step _ (by comega), claGateAt_notSum (by comega) (by comega), ACC0GateOp.eval,
      Nat.add_sub_cancel_left, hSum p hp]
  have hGtTerm : ∀ p, p < K + 1 → lookup tr (claOffGtTerm K + p) =
      decide (T.testBit p = false ∧ (E + O).testBit p = true ∧
        ∀ r, p + 1 ≤ r → r < K + 1 → (E + O).testBit r = T.testBit r) := by
    intro p hp
    rw [hev_step _ (by comega), claGateAt_gtTerm (by comega) (by comega)]
    rw [Nat.add_sub_cancel_left]
    cases hTp : T.testBit p
    · simp only [Bool.false_eq_true, ↓reduceIte, ACC0GateOp.eval, List.all_cons, List.all_map,
        Function.comp_def]
      rw [hSum p hp, Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, List.all_eq_true, mem_listIco, decide_eq_true_eq]
      refine ⟨fun ⟨hs, hall⟩ => ⟨trivial, hs, fun r hr1 hr2 => ?_⟩,
        fun ⟨_, hs, hall⟩ => ⟨hs, fun r hr => ?_⟩⟩
      · have hrv := hall r ⟨hr1, hr2⟩
        cases hTr : T.testBit r
        · simp only [hTr, Bool.false_eq_true, ↓reduceIte] at hrv
          rw [hNotSum r hr2] at hrv
          cases hEO : (E + O).testBit r <;> simp_all
        · simp only [hTr, ↓reduceIte] at hrv; rwa [hSum r hr2] at hrv
      · have hreq := hall r hr.1 hr.2
        cases hTr : T.testBit r
        · simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hNotSum r hr.2, hreq, hTr]; rfl
        · simp only [↓reduceIte]
          rw [hSum r hr.2, hreq, hTr]
    · simp [ACC0GateOp.eval]
  have hEqTerm : lookup tr (claOffEqTerm K) =
      decide (∀ r < K + 1, (E + O).testBit r = T.testBit r) := by
    rw [hev_step _ (by comega), claGateAt_eqTerm, Bool.eq_iff_iff]
    simp only [ACC0GateOp.eval, List.all_map, List.all_eq_true, Function.comp_def, List.mem_range,
      decide_eq_true_eq]
    refine ⟨fun hall r hr => ?_, fun hall r hr => ?_⟩
    · have hrv := hall r hr
      cases hTr : T.testBit r
      · simp only [hTr, Bool.false_eq_true, ↓reduceIte] at hrv
        rw [hNotSum r hr] at hrv
        cases hEO : (E + O).testBit r <;> simp_all
      · simp only [hTr, ↓reduceIte] at hrv; rwa [hSum r hr] at hrv
    · have hreq := hall r hr
      cases hTr : T.testBit r
      · simp only [Bool.false_eq_true, ↓reduceIte]; rw [hNotSum r hr, hreq, hTr]; rfl
      · simp only [↓reduceIte]; rw [hSum r hr, hreq, hTr]
  unfold ACC0Circuit.eval claAddCompareCircuit
  change lookup tr (claOffOut K) = decide (T ≤ E + O)
  rw [hev_step _ (by comega), claGateAt_out (by comega), Bool.eq_iff_iff]
  simp only [ACC0GateOp.eval, List.any_cons, List.any_map, Bool.or_eq_true, List.any_eq_true,
    Function.comp_def, List.mem_range]
  have hEO_lt : E + O < 2 ^ (K + 1) := by rw [Nat.pow_succ]; omega
  rw [decide_eq_true_eq, nat_le_iff_bits_eq_or_gt (E + O) T (K + 1) hEO_lt hT,
    hEqTerm, decide_eq_true_eq]
  constructor
  · rintro (heq | ⟨p, hp, hgt⟩)
    · exact Or.inl heq
    · rw [hGtTerm p hp] at hgt
      exact Or.inr ⟨p, hp, of_decide_eq_true hgt⟩
  · rintro (heq | ⟨p, hp, hgt⟩)
    · exact Or.inl heq
    · exact Or.inr ⟨p, hp, by rw [hGtTerm p hp]; exact decide_eq_true hgt⟩

/-! ### Block-Sliced `SYM` Encoding & Muroga Compilation (`THR → AC⁰ ∘ SYM`) -/

private theorem radixSum_testBit (M h : Nat) (f : Nat → Nat) (hf : ∀ k < h, f k < 2 ^ M)
    (k j : Nat) (hk : k < h) (hj : j < M) :
    (∑ r : Fin h, 2 ^ (M * r.val) * f r.val).testBit (M * k + j) = (f k).testBit j := by
  have hB1 : 1 ≤ 2 ^ M := Nat.one_le_two_pow
  have hpack : (∑ r : Fin h, 2 ^ (M * r.val) * f r.val) =
      packDigits (2 ^ M) (fun r : Fin h => f r.val) := by
    unfold packDigits
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Nat.pow_mul]
  have hrec := baseB_digit_recover (2 ^ M) hB1 (fun r : Fin h => f r.val)
    (fun r => hf r.val r.isLt) ⟨k, hk⟩
  rw [hpack]
  have hdiv : ((packDigits (2 ^ M) (fun r : Fin h => f r.val)) / (2 ^ M) ^ k) % 2 ^ M = f k := hrec
  have hpow1 : (2 ^ M) ^ k = 2 ^ (M * k) := (Nat.pow_mul 2 M k).symm
  rw [hpow1] at hdiv
  have hbit_mod : ∀ (Z : Nat), ((Z / 2 ^ (M * k)) % 2 ^ M).testBit j = Z.testBit (M * k + j) := by
    intro Z
    rw [testBit_eq_decide_div_mod, testBit_eq_decide_div_mod]
    have hM : 2 ^ M = 2 ^ j * 2 ^ (M - j) := by rw [← Nat.pow_add]; congr 1; omega
    have hsplit' : Z / 2 ^ (M * k) =
        (2 ^ j * 2 ^ (M - j)) * ((Z / 2 ^ (M * k)) / 2 ^ M) + (Z / 2 ^ (M * k)) % 2 ^ M := by
      rw [← hM]; exact (Nat.div_add_mod _ _).symm
    have hZ : Z / 2 ^ (M * k + j) =
        2 ^ (M - j) * ((Z / 2 ^ (M * k)) / 2 ^ M) + ((Z / 2 ^ (M * k)) % 2 ^ M) / 2 ^ j := by
      rw [Nat.pow_add, ← Nat.div_div_eq_div_mul]
      conv_lhs => rw [hsplit', Nat.mul_assoc]
      rw [Nat.mul_add_div (Nat.pow_pos (by decide))]
    have hdvd : 2 ∣ 2 ^ (M - j) := dvd_pow_self 2 (by omega)
    obtain ⟨q, hq⟩ := hdvd
    rw [hZ, hq, Nat.mul_assoc, Nat.mul_add_mod]
  rw [← hdiv, hbit_mod]

/-- Builds the `SYM` slice gate for block `r` (`0 ≤ r`), bit `j` (`j < 2 * b`), reading bits of
`g : LTFGate n` shifted to nonnegative weights over `x_i` (`w_i ≥ 0`) and `¬x_i` (`w_i < 0`). -/
private def ltfSliceSymGate {n : Nat} (g : LTFGate n) (b r j : Nat) : SymSubGate n where
  posMult i := if 0 ≤ g.weights i then ((g.weights i).natAbs / 2 ^ (r * b)) % 2 ^ b else 0
  negMult i := if g.weights i < 0 then ((g.weights i).natAbs / 2 ^ (r * b)) % 2 ^ b else 0
  constOnes := 0
  symFn s := s.testBit j

private theorem ltfSliceSymGate_wireCount_le {n : Nat} (g : LTFGate n) (b r j : Nat) :
    (ltfSliceSymGate g b r j).wireCount ≤ n * (2 ^ b - 1) := by
  unfold SymSubGate.wireCount ltfSliceSymGate
  dsimp only
  rw [Nat.zero_add]
  have hle : ∀ i : Fin n,
      ((if 0 ≤ g.weights i then ((g.weights i).natAbs / 2 ^ (r * b)) % 2 ^ b else 0) +
        (if g.weights i < 0 then ((g.weights i).natAbs / 2 ^ (r * b)) % 2 ^ b else 0)) ≤
      2 ^ b - 1 := by
    intro i
    have hmod : ((g.weights i).natAbs / 2 ^ (r * b)) % 2 ^ b < 2 ^ b :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    split_ifs <;> omega
  calc (∑ i : Fin n, _) ≤ ∑ _i : Fin n, (2 ^ b - 1) := Finset.sum_le_sum fun i _ => hle i
    _ = n * (2 ^ b - 1) := by simp

private def ltfBlockVal {n : Nat} (g : LTFGate n) (b r : Nat) (x : BoolVec n) : Nat :=
  ∑ i : Fin n,
    (if (if 0 ≤ g.weights i then x i else !(x i)) then
      ((g.weights i).natAbs / 2 ^ (r * b)) % 2 ^ b
    else 0)

private theorem ltfSliceSymGate_eval {n : Nat} (g : LTFGate n) (b r j : Nat) (x : BoolVec n) :
    (ltfSliceSymGate g b r j).eval x = (ltfBlockVal g b r x).testBit j := by
  unfold SymSubGate.eval SymSubGate.evalSum ltfSliceSymGate ltfBlockVal
  dsimp only
  rw [Nat.zero_add]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hw : 0 ≤ g.weights i
  · have hn : ¬ g.weights i < 0 := by omega
    simp only [hw, hn, ↓reduceIte]
    cases x i <;> simp
  · have hn : g.weights i < 0 := by omega
    simp only [hw, hn, ↓reduceIte]
    cases x i <;> simp

private theorem ltfBlockVal_lt {n : Nat} (g : LTFGate n) (b r : Nat) (hb : n ≤ 2 ^ b)
    (x : BoolVec n) : ltfBlockVal g b r x < 2 ^ (2 * b) := by
  unfold ltfBlockVal
  have hle : ∀ i : Fin n,
      (if (if 0 ≤ g.weights i then x i else !(x i)) then
        ((g.weights i).natAbs / 2 ^ (r * b)) % 2 ^ b
      else 0) ≤ 2 ^ b - 1 := by
    intro i
    have hm : ((g.weights i).natAbs / 2 ^ (r * b)) % 2 ^ b < 2 ^ b :=
      Nat.mod_lt _ (Nat.pow_pos (by decide))
    split_ifs <;> omega
  have hsum : (∑ i : Fin n,
      (if (if 0 ≤ g.weights i then x i else !(x i)) then
        ((g.weights i).natAbs / 2 ^ (r * b)) % 2 ^ b
      else 0)) ≤ n * (2 ^ b - 1) := by
    calc (∑ i : Fin n,
          (if (if 0 ≤ g.weights i then x i else !(x i)) then
            ((g.weights i).natAbs / 2 ^ (r * b)) % 2 ^ b
          else 0)) ≤ ∑ _i : Fin n, (2 ^ b - 1) := Finset.sum_le_sum fun i _ => hle i
      _ = n * (2 ^ b - 1) := by simp
  have hpos : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hmul : n * (2 ^ b - 1) < 2 ^ b * 2 ^ b := by
    by_cases hn0 : n = 0
    · subst hn0
      rw [Nat.zero_mul]
      exact Nat.mul_pos hpos hpos
    · calc n * (2 ^ b - 1) < n * 2 ^ b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ ≤ 2 ^ b * 2 ^ b := Nat.mul_le_mul_right _ hb
  rw [Nat.two_mul, Nat.pow_add]
  exact lt_of_le_of_lt hsum hmul

private theorem nat_sum_blocks {b q : Nat} (a : Nat) (ha : a < 2 ^ (q * b)) :
    a = ∑ r : Fin q, 2 ^ (r.val * b) * ((a / 2 ^ (r.val * b)) % 2 ^ b) := by
  induction q generalizing a with
  | zero =>
      simp only [Nat.zero_mul, Nat.pow_zero] at ha
      have : a = 0 := by omega
      subst this; simp
  | succ q ih =>
      have hdiv_lt : a / 2 ^ (q * b) < 2 ^ b := by
        rw [Nat.add_mul, Nat.one_mul, Nat.pow_add] at ha
        exact Nat.div_lt_of_lt_mul ha
      have hrem_lt : a % 2 ^ (q * b) < 2 ^ (q * b) := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have ih_rem := ih (a % 2 ^ (q * b)) hrem_lt
      have hsplit : a = 2 ^ (q * b) * (a / 2 ^ (q * b)) + a % 2 ^ (q * b) :=
        (Nat.div_add_mod _ _).symm
      rw [Fin.sum_univ_castSucc]
      have htail : (∑ r : Fin q, 2 ^ (r.val * b) * ((a / 2 ^ (r.val * b)) % 2 ^ b)) =
          a % 2 ^ (q * b) := by
        have hcongr : ∀ r : Fin q,
            ((a % 2 ^ (q * b)) / 2 ^ (r.val * b)) % 2 ^ b = (a / 2 ^ (r.val * b)) % 2 ^ b := by
          intro r
          have hexp : q * b = r.val * b + (q - r.val) * b := by
            have := Nat.sub_add_cancel (le_of_lt r.isLt)
            calc q * b = (q - r.val + r.val) * b := by rw [this]
              _ = r.val * b + (q - r.val) * b := by ring
          have hdvd : 2 ^ b ∣ 2 ^ ((q - r.val) * b) := by
            have h1 : 1 ≤ q - r.val := Nat.sub_pos_of_lt r.isLt
            have : (q - r.val) * b = b + (q - r.val - 1) * b := by
              calc (q - r.val) * b = (1 + (q - r.val - 1)) * b := by congr 1; omega
                _ = b + (q - r.val - 1) * b := by ring
            rw [this, Nat.pow_add]
            exact Nat.dvd_mul_right _ _
          obtain ⟨Q, hQ⟩ := hdvd
          have hsplit' : a = (2 ^ (r.val * b) * 2 ^ ((q - r.val) * b)) * (a / 2 ^ (q * b)) +
              a % 2 ^ (q * b) := by
            rw [← Nat.pow_add, ← hexp]; exact hsplit
          have ha_div : a / 2 ^ (r.val * b) =
              2 ^ ((q - r.val) * b) * (a / 2 ^ (q * b)) + (a % 2 ^ (q * b)) / 2 ^ (r.val * b) := by
            conv_lhs => rw [hsplit', Nat.mul_assoc]
            rw [Nat.mul_add_div (Nat.pow_pos (by decide))]
          rw [ha_div, hQ, Nat.mul_assoc, Nat.mul_add_mod]
        have hsum_eq :
            (∑ r : Fin q, 2 ^ (r.val * b) * ((a / 2 ^ (r.val * b)) % 2 ^ b)) =
            ∑ r : Fin q, 2 ^ (r.val * b) * ((a % 2 ^ (q * b) / 2 ^ (r.val * b)) % 2 ^ b) :=
          Finset.sum_congr rfl fun r _ => by rw [hcongr r]
        rw [hsum_eq, ← ih_rem]
      simp only [Fin.val_castSucc, Fin.val_last] at htail ⊢
      rw [htail, Nat.mod_eq_of_lt hdiv_lt]
      linarith [hsplit]

private theorem sum_ltfBlockVal_lt {n : Nat} (g : LTFGate n) (b h par : Nat) (hb : n ≤ 2 ^ b) (x : BoolVec n) :
    (∑ k : Fin h, 2 ^ (2 * b * k.val) * ltfBlockVal g b (2 * k.val + par) x) < 2 ^ (2 * b * h) := by
  have hle : (∑ k : Fin h, 2 ^ (2 * b * k.val) * ltfBlockVal g b (2 * k.val + par) x) ≤
      ∑ k : Fin h, 2 ^ (2 * b * k.val) * (2 ^ (2 * b) - 1) :=
    Finset.sum_le_sum fun k _ =>
      Nat.mul_le_mul_left _ (Nat.le_pred_of_lt (ltfBlockVal_lt g b (2 * k.val + par) hb x))
  have h1 := packRange_lt (2 ^ (2 * b)) Nat.one_le_two_pow (fun _ => 2 ^ (2 * b) - 1) h
    (fun _ _ => Nat.sub_lt Nat.one_le_two_pow (by decide))
  have hpow_2bh : 2 ^ (2 * b * h) = (2 ^ (2 * b)) ^ h := Nat.pow_mul 2 (2 * b) h
  have hsum_2bh : (∑ k : Fin h, 2 ^ (2 * b * k.val) * (2 ^ (2 * b) - 1)) =
      ∑ i ∈ Finset.range h, (2 ^ (2 * b)) ^ i * (2 ^ (2 * b) - 1) := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => (2 ^ (2 * b)) ^ r * (2 ^ (2 * b) - 1)) h]
    exact Finset.sum_congr rfl fun k _ => by rw [Nat.pow_mul 2 (2 * b) k.val]
  exact lt_of_le_of_lt hle (hsum_2bh ▸ hpow_2bh.symm ▸ h1)

private def ltfPosCore (m n W T : Nat) (g : LTFGate n) : AC0SymCircuit m n :=
  let b : Nat := Nat.log 2 (n + 1) + 1
  let h : Nat := (W + b) / (2 * b) + 1
  let K : Nat := 2 * b * h + b
  let evenSyms : List (SymSubGate n) :=
    (List.range K).map fun p => ltfSliceSymGate g b (2 * (p / (2 * b))) (p % (2 * b))
  let oddSyms : List (SymSubGate n) :=
    (List.range K).map fun p =>
      if p < b then SymSubGate.constGate n false
      else ltfSliceSymGate g b (2 * ((p - b) / (2 * b)) + 1) ((p - b) % (2 * b))
  { syms := evenSyms ++ oddSyms, top := claAddCompareCircuit m K T }

private theorem ltfPosCore_spec (m n W T : Nat) (g : LTFGate n) (hW : ltfMaxWeight g < 2 ^ W)
    (hT_lt : T < 2 ^ (2 * (Nat.log 2 (n + 1) + 1) *
      ((W + (Nat.log 2 (n + 1) + 1)) / (2 * (Nat.log 2 (n + 1) + 1)) + 1) +
      (Nat.log 2 (n + 1) + 1) + 1)) :
    let C := ltfPosCore m n W T g
    let b := Nat.log 2 (n + 1) + 1
    let h := (W + b) / (2 * b) + 1
    let K := 2 * b * h + b
    C.WellFormed ∧ C.top.depth ≤ 7 ∧ C.syms.length ≤ 2 * K ∧
    C.top.gates.length ≤ claTotalGates K ∧ (∀ s ∈ C.syms, s.wireCount ≤ 2 * n * (n + 1)) ∧
    ∀ x : BoolVec n, C.eval x = decide (T ≤ ∑ i : Fin n,
      if (if 0 ≤ g.weights i then x i else !(x i)) then (g.weights i).natAbs else 0) := by
  dsimp only [ltfPosCore]
  let b : Nat := Nat.log 2 (n + 1) + 1
  let h : Nat := (W + b) / (2 * b) + 1
  let K : Nat := 2 * b * h + b
  have hnb : n + 1 < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) (n + 1)
  have h2b_le : 2 ^ b ≤ 2 * (n + 1) := by
    rw [show b = Nat.log 2 (n + 1) + 1 from rfl, Nat.pow_succ, Nat.mul_comm 2 (n + 1)]
    exact Nat.mul_le_mul_right 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
  have hdiv_mod := Nat.div_add_mod (W + b) (2 * b)
  have hmod_lt := Nat.mod_lt (W + b) (by omega : 0 < 2 * b)
  have hmul_eq : 2 * b * h = 2 * b * ((W + b) / (2 * b)) + 2 * b := by dsimp only [h]; ring
  have h2bh_gt : W + b < 2 * b * h + 2 * b := by omega
  have hW_lt_2bh : W ≤ 2 * b * h := by omega
  have hT_lt' : T < 2 ^ (K + 1) := hT_lt
  have hwf_top := claAddCompareCircuit_wf m K T
  refine ⟨⟨hwf_top.1, hwf_top.2, ?_⟩, claAddCompareCircuit_depth_le m K T, ?_,
    by rw [claAddCompareCircuit_size], fun s hs => ?_, fun x => ?_⟩
  · simp [claAddCompareCircuit, List.length_append]; ring
  · simp [List.length_append]; omega
  · have hs_le : s.wireCount ≤ n * (2 ^ b - 1) := by
      simp only [List.mem_append, List.mem_map, List.mem_range] at hs
      rcases hs with ⟨p, _, rfl⟩ | ⟨p, _, hs'⟩
      · exact ltfSliceSymGate_wireCount_le g b _ _
      · split_ifs at hs' <;> subst hs'
        · simp
        · exact ltfSliceSymGate_wireCount_le g b _ _
    have hpow_le : n * (2 ^ b - 1) ≤ 2 * n * (n + 1) := by
      calc n * (2 ^ b - 1) ≤ n * (2 * (n + 1)) := Nat.mul_le_mul_left n (by omega)
        _ = 2 * n * (n + 1) := by ring
    exact le_trans hs_le hpow_le
  · let E : Nat := ∑ k : Fin h, 2 ^ (2 * b * k.val) * ltfBlockVal g b (2 * k.val) x
    let O : Nat := ∑ k : Fin h, 2 ^ (2 * b * k.val + b) * ltfBlockVal g b (2 * k.val + 1) x
    have hE_lt : E < 2 ^ K := lt_of_lt_of_le (sum_ltfBlockVal_lt g b h 0 (by omega) x)
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hO_lt : O < 2 ^ K := by
      have hO_fac : O = 2 ^ b * ∑ k : Fin h, 2 ^ (2 * b * k.val) * ltfBlockVal g b (2 * k.val + 1) x := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Nat.pow_add]; ring
      rw [hO_fac, show K = b + 2 * b * h by omega, Nat.pow_add 2 b (2 * b * h)]
      exact Nat.mul_lt_mul_of_pos_left (sum_ltfBlockVal_lt g b h 1 (by omega) x) (Nat.one_le_two_pow (n := b))
    have hEO_eq : E + O = ∑ i : Fin n,
        if (if 0 ≤ g.weights i then x i else !(x i)) then (g.weights i).natAbs else 0 := by
      have hEO_blocks : E + O = ∑ r : Fin (2 * h), 2 ^ (r.val * b) * ltfBlockVal g b r.val x := by
        have hpair : (∑ r : Fin (2 * h), 2 ^ (r.val * b) * ltfBlockVal g b r.val x) =
            ∑ k : Fin h, (2 ^ ((2 * k.val) * b) * ltfBlockVal g b (2 * k.val) x +
              2 ^ ((2 * k.val + 1) * b) * ltfBlockVal g b (2 * k.val + 1) x) := by
          let e : Fin h × Fin 2 ≃ Fin (2 * h) :=
            { toFun := fun ⟨k, c⟩ => ⟨2 * k.val + c.val, by omega⟩
              invFun := fun r => (⟨r.val / 2, by omega⟩, ⟨r.val % 2, Nat.mod_lt _ (by decide)⟩)
              left_inv := fun ⟨k, c⟩ => by
                ext <;> simp [Nat.mul_add_div, Nat.div_eq_of_lt c.isLt, Nat.mod_eq_of_lt c.isLt]
              right_inv := fun r => by ext; simp [Nat.div_add_mod] }
          rw [← Fintype.sum_equiv e (fun p => 2 ^ ((2 * p.1.val + p.2.val) * b) *
              ltfBlockVal g b (2 * p.1.val + p.2.val) x) _ (fun _ => rfl),
            Fintype.sum_prod_type]
          simp_rw [Fin.sum_univ_two]; simp
        rw [hpair, Finset.sum_add_distrib]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ => by ring_nf
      rw [hEO_blocks]
      have hswap : (∑ r : Fin (2 * h), 2 ^ (r.val * b) * ltfBlockVal g b r.val x) =
          ∑ i : Fin n, if (if 0 ≤ g.weights i then x i else !(x i)) then
            ∑ r : Fin (2 * h), 2 ^ (r.val * b) * (((g.weights i).natAbs / 2 ^ (r.val * b)) % 2 ^ b)
          else 0 := by
        have hpt : ∀ r : Fin (2 * h), 2 ^ (r.val * b) * ltfBlockVal g b r.val x =
            ∑ i : Fin n, if (if 0 ≤ g.weights i then x i else !(x i)) then
              2 ^ (r.val * b) * (((g.weights i).natAbs / 2 ^ (r.val * b)) % 2 ^ b)
            else 0 := by
          intro r; unfold ltfBlockVal; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          by_cases hcond : (if 0 ≤ g.weights i then x i else !(x i)) = true <;> simp [hcond]
        rw [Finset.sum_congr rfl (fun r _ => hpt r), Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hcond : (if 0 ≤ g.weights i then x i else !(x i)) = true <;> simp [hcond]
      rw [hswap]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hb_i : (if 0 ≤ g.weights i then x i else !(x i)) = true
      · simp only [hb_i, ↓reduceIte]; symm
        refine nat_sum_blocks (b := b) (q := 2 * h) (g.weights i).natAbs ?_
        have hwi : (g.weights i).natAbs < 2 ^ W :=
          lt_of_le_of_lt (ltf_weight_natAbs_le_maxWeight g i) hW
        have hpow : 2 ^ W ≤ 2 ^ (2 * h * b) := Nat.pow_le_pow_right (by decide) (by nlinarith)
        exact lt_of_lt_of_le hwi hpow
      · simp [hb_i]
    let symGates : List (SymSubGate n) :=
      (List.range K).map (fun p => ltfSliceSymGate g b (2 * (p / (2 * b))) (p % (2 * b))) ++
      (List.range K).map (fun p => if p < b then SymSubGate.constGate n false
        else ltfSliceSymGate g b (2 * ((p - b) / (2 * b)) + 1) ((p - b) % (2 * b)))
    let symWords : Word := symGates.map fun sg => sg.eval x
    have hlenL : (((List.range K).map fun q =>
        ltfSliceSymGate g b (2 * (q / (2 * b))) (q % (2 * b))).map fun sg => sg.eval x).length = K := by simp
    have hsw : symWords = ((List.range K).map fun q =>
          ltfSliceSymGate g b (2 * (q / (2 * b))) (q % (2 * b))).map (fun sg => sg.eval x) ++
        ((List.range K).map fun q => if q < b then SymSubGate.constGate n false
          else ltfSliceSymGate g b (2 * ((q - b) / (2 * b)) + 1) ((q - b) % (2 * b))).map
            (fun sg => sg.eval x) := List.map_append
    have hEx : ∀ p < K, lookup symWords p = E.testBit p := by
      intro p hp
      rw [hsw, lookup, List.getElem?_append_left (by omega), List.getElem?_eq_getElem (by omega)]
      simp only [List.getElem_map, List.getElem_range, Option.getD_some, ltfSliceSymGate_eval]
      by_cases hp_in : p < 2 * b * h
      · have hk : p / (2 * b) < h := Nat.div_lt_of_lt_mul (by nlinarith)
        have hj : p % (2 * b) < 2 * b := Nat.mod_lt _ (by omega)
        have hdecomp : 2 * b * (p / (2 * b)) + p % (2 * b) = p := Nat.div_add_mod p (2 * b)
        dsimp only [E]; conv_rhs => rw [← hdecomp]
        rw [radixSum_testBit (2 * b) h (fun r => ltfBlockVal g b (2 * r) x)
          (fun r _ => ltfBlockVal_lt g b (2 * r) (by omega) x) (p / (2 * b)) (p % (2 * b)) hk hj]
      · have hE_small : E < 2 ^ (2 * b * h) := sum_ltfBlockVal_lt g b h 0 (by omega) x
        have hE_bit0 : E.testBit p = false := by
          rw [testBit_eq_decide_div_mod, Nat.div_eq_of_lt (lt_of_lt_of_le hE_small
            (Nat.pow_le_pow_right (by decide) (by omega)))]; rfl
        have hk_ge : h ≤ p / (2 * b) := by
          have hdm := Nat.div_add_mod p (2 * b)
          have hmlt := Nat.mod_lt p (by omega : 0 < 2 * b)
          by_contra hlt
          have hmul : 2 * b * (p / (2 * b)) + 2 * b ≤ 2 * b * h := by
            have hle : p / (2 * b) + 1 ≤ h := by omega
            calc 2 * b * (p / (2 * b)) + 2 * b = 2 * b * (p / (2 * b) + 1) := by ring
              _ ≤ 2 * b * h := Nat.mul_le_mul_left _ hle
          omega
        have hzero : ltfBlockVal g b (2 * (p / (2 * b))) x = 0 := by
          unfold ltfBlockVal; refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hcond : (if 0 ≤ g.weights i then x i else !(x i)) = true
          · simp only [hcond, ↓reduceIte]
            have hwi : (g.weights i).natAbs < 2 ^ W :=
              lt_of_le_of_lt (ltf_weight_natAbs_le_maxWeight g i) hW
            have hdiv0 : (g.weights i).natAbs / 2 ^ (2 * (p / (2 * b)) * b) = 0 := by
              refine Nat.div_eq_of_lt (lt_of_lt_of_le hwi (Nat.pow_le_pow_right (by decide) ?_))
              calc W ≤ 2 * b * h := hW_lt_2bh
                _ ≤ 2 * (p / (2 * b)) * b := by nlinarith
            simp [hdiv0]
          · simp [hcond]
        rw [hE_bit0, hzero, Nat.zero_testBit]
    have hOx : ∀ p < K, lookup symWords (K + p) = O.testBit p := by
      intro p hp
      rw [hsw, lookup, List.getElem?_append_right (by omega), List.getElem?_eq_getElem (by simp; omega)]
      simp only [hlenL, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_range, Option.getD_some]
      by_cases hpb : p < b
      · simp only [hpb, ↓reduceIte, SymSubGate.constGate_eval]
        have hOdvd : 2 ^ b ∣ O := by
          refine Finset.dvd_sum fun k _ => ?_
          have hpow_dvd : 2 ^ b ∣ 2 ^ (2 * b * k.val + b) := by
            rw [Nat.pow_add (a := 2) (m := 2 * b * k.val) (n := b)]; exact Nat.dvd_mul_left _ _
          exact dvd_mul_of_dvd_left hpow_dvd _
        obtain ⟨qO, hqO⟩ := hOdvd
        have hObit0 : O.testBit p = false := by
          rw [testBit_eq_decide_div_mod, hqO]
          have hbm : 2 ^ b = 2 ^ p * 2 ^ (b - p) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hbm, Nat.mul_assoc, Nat.mul_div_right _ (Nat.pow_pos (by decide))]
          rw [Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _)]; rfl
        exact hObit0.symm
      · have hnot : ¬ p < b := hpb
        simp only [hnot, ↓reduceIte, ltfSliceSymGate_eval]
        have hk : (p - b) / (2 * b) < h := Nat.div_lt_of_lt_mul (by omega)
        have hj : (p - b) % (2 * b) < 2 * b := Nat.mod_lt _ (by omega)
        have hdecomp : 2 * b * ((p - b) / (2 * b)) + (p - b) % (2 * b) = p - b :=
          Nat.div_add_mod (p - b) (2 * b)
        have hO_fac : O = 2 ^ b * ∑ k : Fin h, 2 ^ (2 * b * k.val) * ltfBlockVal g b (2 * k.val + 1) x := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_; rw [Nat.pow_add]; ring
        have hO_shift : O.testBit p =
            (∑ k : Fin h, 2 ^ (2 * b * k.val) * ltfBlockVal g b (2 * k.val + 1) x).testBit (p - b) := by
          rw [testBit_eq_decide_div_mod, testBit_eq_decide_div_mod, hO_fac]
          have hpow : 2 ^ p = 2 ^ b * 2 ^ (p - b) := by rw [← Nat.pow_add]; congr 1; omega
          rw [hpow, Nat.mul_div_mul_left _ _ (Nat.pow_pos (by decide))]
        conv_rhs => rw [hO_shift, ← hdecomp]
        rw [radixSum_testBit (2 * b) h (fun r => ltfBlockVal g b (2 * r + 1) x)
          (fun r _ => ltfBlockVal_lt g b (2 * r + 1) (by omega) x)
          ((p - b) / (2 * b)) ((p - b) % (2 * b)) hk hj]
    have hcla := claAddCompareCircuit_eval m K T E O hE_lt hO_lt hT_lt' symWords
      (by simp [symWords, symGates, List.length_append]; omega) hEx hOx
    change (claAddCompareCircuit m K T).eval symWords = _
    rw [hcla, hEO_eq]

/-- Compiles any bounded-weight integer threshold gate `g : LTFGate n` (`ltfMaxWeight g < 2 ^ W`)
into an equivalent constant-depth (`≤ 7`) `AC0SymCircuit m n` with `O(n · W / log n)` bottom
`SYM` gates of wire count `≤ n * (2 * n + 2)` each. -/
def ltfBoundedToAC0Sym (m n W : Nat) (g : LTFGate n) (_hW : ltfMaxWeight g < 2 ^ W) :
    AC0SymCircuit m n :=
  let negSum : Int := ∑ i : Fin n, if 0 ≤ g.weights i then 0 else -g.weights i
  let T' : Int := g.threshold + negSum
  let posSum : Nat := ∑ i : Fin n, (g.weights i).natAbs
  if T' ≤ 0 then
    { syms := [], top := { varCount := 0, gates := [.const true], output := 0 } }
  else if (posSum : Int) < T' then
    { syms := [], top := { varCount := 0, gates := [.const false], output := 0 } }
  else
    ltfPosCore m n W T'.toNat g

/-- Complete structural and semantic specification for `ltfBoundedToAC0Sym`. -/
theorem ltfBoundedToAC0Sym_spec (m n W : Nat) (g : LTFGate n) (hW : ltfMaxWeight g < 2 ^ W) :
    let C := ltfBoundedToAC0Sym m n W g hW
    let b := Nat.log 2 (n + 1) + 1
    let h := (W + b) / (2 * b) + 1
    let K := 2 * b * h + b
    C.WellFormed ∧ C.top.depth ≤ 7 ∧ C.syms.length ≤ 2 * K ∧
    C.top.gates.length ≤ claTotalGates K ∧ (∀ s ∈ C.syms, s.wireCount ≤ 2 * n * (n + 1)) ∧
    ∀ x : BoolVec n, C.eval x = g.eval x := by
  dsimp only
  let negSum : Int := ∑ i : Fin n, if 0 ≤ g.weights i then 0 else -g.weights i
  let T' : Int := g.threshold + negSum
  let posSum : Nat := ∑ i : Fin n, (g.weights i).natAbs
  have hsum_ident : ∀ x : BoolVec n,
      (∑ i : Fin n, if (if 0 ≤ g.weights i then x i else !(x i)) then (g.weights i).natAbs else 0 : Int) =
      g.weightedSum x + negSum := by
    intro x; rw [ltfGate_weightedSum_eq_sum]; dsimp only [negSum]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hw : 0 ≤ g.weights i
    · have hnat : ((g.weights i).natAbs : Int) = g.weights i := Int.natAbs_of_nonneg hw
      simp only [hw, ↓reduceIte, Int.add_zero]; cases x i <;> simp [bitInt, hnat]
    · have hnat : ((g.weights i).natAbs : Int) = -g.weights i := by omega
      simp only [hw, ↓reduceIte]; cases x i <;> simp [bitInt, hnat]
  unfold ltfBoundedToAC0Sym; dsimp only; split_ifs with hT0 hTbig
  · refine ⟨⟨⟨by simp, fun i => by fin_cases i; simp [ACC0GateOp.valid]⟩,
        fun g' hg' => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'; subst hg'; rfl,
        by simp⟩, by simp [ACC0Circuit.depth, acc0Depths, acc0GateDepth], by simp, by simp,
      fun s hs => by simp at hs, fun x => ?_⟩
    have hge : T' ≤ (∑ i : Fin n,
        if (if 0 ≤ g.weights i then x i else !(x i)) then ((g.weights i).natAbs : Int) else 0) :=
      le_trans hT0 (Finset.sum_nonneg fun i _ => by split_ifs <;> omega)
    rw [hsum_ident x] at hge
    have hfire : g.threshold ≤ g.weightedSum x := by dsimp only [T'] at hge; omega
    unfold AC0SymCircuit.eval ACC0Circuit.eval LTFGate.eval
    simp only [List.map_nil, acc0EvalGates, List.foldl_cons, List.foldl_nil, List.nil_append,
      ACC0GateOp.eval, lookup, List.getElem?_cons_zero, Option.getD_some]
    exact (decide_eq_true hfire).symm
  · refine ⟨⟨⟨by simp, fun i => by fin_cases i; simp [ACC0GateOp.valid]⟩,
        fun g' hg' => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg'; subst hg'; rfl,
        by simp⟩, by simp [ACC0Circuit.depth, acc0Depths, acc0GateDepth], by simp, by simp,
      fun s hs => by simp at hs, fun x => ?_⟩
    have hle_pos : (∑ i : Fin n,
        if (if 0 ≤ g.weights i then x i else !(x i)) then ((g.weights i).natAbs : Int) else 0) ≤ posSum := by
      exact_mod_cast Finset.sum_le_sum fun i _ => by split_ifs <;> omega
    rw [hsum_ident x] at hle_pos
    have hlt : g.weightedSum x < g.threshold := by dsimp only [posSum, negSum, T'] at hle_pos hTbig; omega
    unfold AC0SymCircuit.eval ACC0Circuit.eval LTFGate.eval
    simp only [List.map_nil, acc0EvalGates, List.foldl_cons, List.foldl_nil, List.nil_append,
      ACC0GateOp.eval, lookup, List.getElem?_cons_zero, Option.getD_some]
    exact (decide_eq_false (not_le_of_gt hlt)).symm
  · have hT_lt : T'.toNat < 2 ^ (2 * (Nat.log 2 (n + 1) + 1) *
        ((W + (Nat.log 2 (n + 1) + 1)) / (2 * (Nat.log 2 (n + 1) + 1)) + 1) +
        (Nat.log 2 (n + 1) + 1) + 1) := by
      let b := Nat.log 2 (n + 1) + 1
      have hnb : n + 1 < 2 ^ b := Nat.lt_pow_succ_log_self (by decide) (n + 1)
      have hdiv_mod := Nat.div_add_mod (W + b) (2 * b)
      have hmod_lt := Nat.mod_lt (W + b) (by omega : 0 < 2 * b)
      have hW_lt : W + b ≤ 2 * b * ((W + b) / (2 * b) + 1) + b := by
        have : 2 * b * ((W + b) / (2 * b) + 1) = 2 * b * ((W + b) / (2 * b)) + 2 * b := by ring
        omega
      have hpos_lt : posSum < n * 2 ^ W := by
        by_cases hn0 : n = 0
        · subst hn0; simp only [Finset.univ_eq_empty, Finset.sum_empty] at hT0 hTbig; omega
        · have hwt : ∀ i : Fin n, (g.weights i).natAbs < 2 ^ W :=
            fun i => lt_of_le_of_lt (ltf_weight_natAbs_le_maxWeight g i) hW
          calc posSum = ∑ i : Fin n, (g.weights i).natAbs := rfl
            _ < ∑ _i : Fin n, 2 ^ W := Finset.sum_lt_sum (fun i _ => le_of_lt (hwt i))
                ⟨⟨0, Nat.pos_of_ne_zero hn0⟩, Finset.mem_univ _, hwt _⟩
            _ = n * 2 ^ W := by simp
      have hT_le : T'.toNat ≤ posSum := by dsimp only [T', posSum, negSum] at hTbig ⊢; omega
      have hmul_lt : n * 2 ^ W < 2 ^ (W + b) := by
        rw [Nat.pow_add, Nat.mul_comm (2 ^ W)]
        exact Nat.mul_lt_mul_of_pos_right (by omega) Nat.one_le_two_pow
      change T'.toNat < 2 ^ (2 * b * ((W + b) / (2 * b) + 1) + b + 1)
      exact lt_of_le_of_lt hT_le (lt_of_lt_of_le (lt_trans hpos_lt hmul_lt)
        (Nat.pow_le_pow_right (by decide) (by omega)))
    obtain ⟨hwf, hdep, hsym, hgat, hwc, hev⟩ := ltfPosCore_spec m n W T'.toNat g hW hT_lt
    refine ⟨hwf, hdep, hsym, hgat, hwc, fun x => ?_⟩
    rw [hev x]; apply Bool.eq_iff_iff.mpr; unfold LTFGate.eval; simp only [decide_eq_true_eq]
    rw [← Int.ofNat_le]; simp only [Nat.cast_sum]; simp_rw [Nat.cast_ite, Nat.cast_zero]
    rw [hsum_ident x]
    have hTcast : (T'.toNat : Int) = T' := Int.toNat_of_nonneg (le_of_lt (not_le.mp hT0))
    have hTdef : T' = g.threshold + negSum := rfl
    clear * - hTcast hTdef; omega

private noncomputable def linearThrToLTFGate (n : Nat) (g : LinearThresholdGate) : LTFGate n where
  weights i := g.weights.getD i.val 0
  threshold := g.threshold

private theorem weightedBitSum_eq_sum_fin :
    ∀ (ws : List Int) (x : Word) (n : Nat), ws.length = n → x.length = n →
      weightedBitSum ws x = ∑ i : Fin n, (ws.getD i.val 0) * bitInt (lookup x i.val)
  | [], [], 0, _, _ => by simp [weightedBitSum]
  | _ :: _, _, 0, h, _ => by simp at h
  | _, _ :: _, 0, _, h => by simp at h
  | _ :: _, [], _ + 1, _, h => by simp at h
  | [], _ :: _, _ + 1, h, _ => by simp at h
  | [], [], _ + 1, h, _ => by simp at h
  | w :: ws, b :: bs, m + 1, hw, hx => by
      simp only [List.length_cons, Nat.succ.injEq] at hw hx
      rw [weightedBitSum, Fin.sum_univ_succ, weightedBitSum_eq_sum_fin ws bs m hw hx]
      have hhead : (w :: ws).getD 0 0 * bitInt (lookup (b :: bs) 0) = if b then w else 0 := by
        cases b <;> simp [bitInt, lookup]
      have htail :
          (∑ i : Fin m, (w :: ws).getD i.succ.val 0 * bitInt (lookup (b :: bs) i.succ.val)) =
          ∑ i : Fin m, ws.getD i.val 0 * bitInt (lookup bs i.val) :=
        Finset.sum_congr rfl fun _ _ => rfl
      simp only [Fin.val_zero]
      rw [hhead, htail]

private theorem linearThrToLTFGate_eval (n : Nat) (g : LinearThresholdGate) (hg : g.weights.length = n)
    (w : Word) (hw : w.length = n) :
    (linearThrToLTFGate n g).eval (wordToFinVec (n := n) w) = g.eval w := by
  unfold LTFGate.eval LinearThresholdGate.eval linearThrToLTFGate
  rw [ltfGate_weightedSum_eq_sum, weightedBitSum_eq_sum_fin g.weights w n hg hw]
  rfl

/-- **Muroga (`1971`) + `THR → AC⁰ ∘ SYM` Compilation (`thrGate_to_ac0Sym`):**
every `LinearThresholdGate` with `g.weights.length = n` compiles to a well-formed, constant-depth
(`depth ≤ 7`) pure-`AC⁰` circuit over `≤ 2 * K` symmetric gates with `≤ 2 * n * (n + 1)` wires
each (`W = (n + 1) * (Nat.log 2 (n + 1) + 1) + 1 = O(n log n)`). -/
theorem thrGate_to_ac0Sym (m n : Nat) (g : LinearThresholdGate) (hg : g.weights.length = n) :
    let W := (n + 1) * (Nat.log 2 (n + 1) + 1) + 1
    let b := Nat.log 2 (n + 1) + 1
    let h := (W + b) / (2 * b) + 1
    let K := 2 * b * h + b
    ∃ C : AC0SymCircuit m n,
      C.WellFormed ∧
      C.top.depth ≤ 7 ∧
      C.syms.length ≤ 2 * K ∧
      C.top.gates.length ≤ claTotalGates K ∧
      (∀ s ∈ C.syms, s.wireCount ≤ 2 * n * (n + 1)) ∧
      ∀ w : Word, w.length = n → C.eval (wordToFinVec (n := n) w) = g.eval w := by
  dsimp only
  let gReal : RealLTF n :=
    { weights := fun i => ((linearThrToLTFGate n g).weights i : ℝ)
      threshold := ((linearThrToLTFGate n g).threshold : ℝ) }
  obtain ⟨g', hgmw, hgev⟩ := muroga_theorem gReal
  let W := (n + 1) * (Nat.log 2 (n + 1) + 1) + 1
  have hltW : ltfMaxWeight g' < 2 ^ W := by
    have hlog : n + 1 < 2 ^ (Nat.log 2 (n + 1) + 1) := Nat.lt_pow_succ_log_self (by decide) (n + 1)
    have hpow : (n + 1) ^ (n + 1) < (2 ^ (Nat.log 2 (n + 1) + 1)) ^ (n + 1) :=
      Nat.pow_lt_pow_left hlog (Nat.succ_ne_zero n)
    have hle_sq : ltfMaxWeight g' ≤ ltfMaxWeight g' ^ 2 := by
      rcases Nat.eq_zero_or_pos (ltfMaxWeight g') with h0 | hpos
      · simp [h0]
      · exact Nat.le_self_pow (by decide) _
    have hpow_le : (2 ^ (Nat.log 2 (n + 1) + 1)) ^ (n + 1) ≤ 2 ^ W := by
      rw [← Nat.pow_mul, Nat.mul_comm]
      exact Nat.pow_le_pow_right (by decide) (by dsimp only [W]; omega)
    exact lt_of_le_of_lt hle_sq (lt_of_le_of_lt hgmw (lt_of_lt_of_le hpow hpow_le))
  obtain ⟨hwf, hdep, hslen, hglen, hwc, hev⟩ := ltfBoundedToAC0Sym_spec m n W g' hltW
  refine ⟨ltfBoundedToAC0Sym m n W g' hltW, hwf, hdep, hslen, hglen, hwc, fun w hw => ?_⟩
  rw [hev, hgev]
  have hreal_eq : gReal.eval (wordToFinVec (n := n) w) = (linearThrToLTFGate n g).eval (wordToFinVec (n := n) w) :=
    PNP.GHRWeightBoundMurogaCore.ltfGate_toRealLTF_eval (linearThrToLTFGate n g) (wordToFinVec (n := n) w)
  rw [hreal_eq, linearThrToLTFGate_eval n g hg w hw]

end MurogaAndThrToAC0Sym

/-! ## Section 4: Williams (`2014`) Lemma 2.1 (`SYM ∘ ACC⁰[m] ∘ THR → SYM ∘ SYM`) -/

section Williams14Lemma21

/-- Block-bit parameter `K(n)` used in Muroga–CLA `THR → AC⁰ ∘ SYM` compilation. -/
def williamsSubK (n : Nat) : Nat :=
  let b := Nat.log 2 (n + 1) + 1
  let W := (n + 1) * b + 1
  2 * b * ((W + b) / (2 * b) + 1) + b

/-- Beigel–Tarui base parameter `U(m, S_sym, S_tot, S₀)` for `SYM ∘ ACC⁰[m] ∘ THR → SYM ∘ SYM`. -/
def williamsBTU (m S_sym S_tot S₀ : Nat) : Nat :=
  let M₀ := (S₀ + 1) * (S_sym + 1)
  let T := 3 * M₀
  let ℓ := Nat.log 2 (4 * T * (S_tot + 1)) + 1
  let r := (primePowerFactors m).length
  let W_max := max S_sym (T * ((r + 1) * S_tot))
  let δ_max := max (max ℓ m) 1
  let B₀ := max (T * S₀) 1
  max (max 1 (Nat.log 2 B₀ + 1)) (8 * m * δ_max * (Nat.log 2 (W_max + 1) + 2))

/-- Beigel–Tarui degree exponent `D_bt` after `THR → AC⁰ ∘ SYM` (`depth_add = 7`). -/
def williamsBTDeg (m d S_sym S_tot S₀ : Nat) : Nat :=
  (williamsBTU m S_sym S_tot S₀) ^
    (2 ^ (1 + ((primePowerFactors m).length + 1) * (d + 7) + 1) - 1)

private theorem williamsBTU_mono {m S_sym₁ S_sym₂ S_tot₁ S_tot₂ S₀₁ S₀₂ : Nat}
    (h1 : S_sym₁ ≤ S_sym₂) (h2 : S_tot₁ ≤ S_tot₂) (h3 : S₀₁ ≤ S₀₂) :
    williamsBTU m S_sym₁ S_tot₁ S₀₁ ≤ williamsBTU m S_sym₂ S_tot₂ S₀₂ := by
  unfold williamsBTU; dsimp only
  have hM : (S₀₁ + 1) * (S_sym₁ + 1) ≤ (S₀₂ + 1) * (S_sym₂ + 1) :=
    Nat.mul_le_mul (Nat.succ_le_succ h3) (Nat.succ_le_succ h1)
  have hT : 3 * ((S₀₁ + 1) * (S_sym₁ + 1)) ≤ 3 * ((S₀₂ + 1) * (S_sym₂ + 1)) := Nat.mul_le_mul_left 3 hM
  have hB₀ : max (3 * ((S₀₁ + 1) * (S_sym₁ + 1)) * S₀₁) 1 ≤
      max (3 * ((S₀₂ + 1) * (S_sym₂ + 1)) * S₀₂) 1 :=
    max_le_max (Nat.mul_le_mul hT h3) (le_refl 1)
  have hℓ : Nat.log 2 (4 * (3 * ((S₀₁ + 1) * (S_sym₁ + 1))) * (S_tot₁ + 1)) + 1 ≤
      Nat.log 2 (4 * (3 * ((S₀₂ + 1) * (S_sym₂ + 1))) * (S_tot₂ + 1)) + 1 :=
    Nat.succ_le_succ (Nat.log_mono_right (Nat.mul_le_mul (Nat.mul_le_mul_left 4 hT)
      (Nat.succ_le_succ h2)))
  have hδ : max (max (Nat.log 2 (4 * (3 * ((S₀₁ + 1) * (S_sym₁ + 1))) * (S_tot₁ + 1)) + 1) m) 1 ≤
      max (max (Nat.log 2 (4 * (3 * ((S₀₂ + 1) * (S_sym₂ + 1))) * (S_tot₂ + 1)) + 1) m) 1 :=
    max_le_max (max_le_max hℓ (le_refl m)) (le_refl 1)
  have hW : max S_sym₁ (3 * ((S₀₁ + 1) * (S_sym₁ + 1)) *
        (((primePowerFactors m).length + 1) * S_tot₁)) ≤
      max S_sym₂ (3 * ((S₀₂ + 1) * (S_sym₂ + 1)) *
        (((primePowerFactors m).length + 1) * S_tot₂)) :=
    max_le_max h1 (Nat.mul_le_mul hT (Nat.mul_le_mul_left _ h2))
  exact max_le_max (max_le_max (le_refl 1) (Nat.succ_le_succ (Nat.log_mono_right hB₀)))
    (Nat.mul_le_mul (Nat.mul_le_mul_left (8 * m) hδ)
      (Nat.add_le_add_right (Nat.log_mono_right (Nat.succ_le_succ hW)) 2))

/-- Composite-top `ACC⁰[m] ∘ SYM` circuit on `n` Boolean inputs: a bottom layer `syms` of
`SymSubGate n` gates feeding into an arbitrary `ACC0Circuit m` top circuit (which may use `MOD_m`
gates). -/
structure ACC0OverSymCircuit (m n : Nat) where
  -- Bottom layer of symmetric gates reading the `n` Boolean input variables.
  syms : List (SymSubGate n)
  -- Top `ACC⁰[m]` circuit reading the `syms.length` Boolean gate outputs.
  top : ACC0Circuit m

/-- Evaluates `C : ACC0OverSymCircuit m n` on Boolean vector `x : BoolVec n`. -/
def ACC0OverSymCircuit.eval {m n : Nat} (C : ACC0OverSymCircuit m n) (x : BoolVec n) : Bool :=
  C.top.eval (C.syms.map fun g => g.eval x)

/-- Well-formedness of an `ACC0OverSymCircuit m n`: `C.top` is well-formed and reads `C.syms.length`
wires. -/
def ACC0OverSymCircuit.WellFormed {m n : Nat} (C : ACC0OverSymCircuit m n) : Prop :=
  C.top.WellFormed ∧ C.top.varCount = C.syms.length

/-- Forgets pure-`AC⁰` purity to view any `AC0SymCircuit m n` as an `ACC0OverSymCircuit m n`. -/
def AC0SymCircuit.toACC0OverSym {m n : Nat} (C : AC0SymCircuit m n) : ACC0OverSymCircuit m n :=
  ⟨C.syms, C.top⟩

/-- Extracts the sorted list of input variable indices active in an `N`-bit monomial bitmask
`mask` (`i < N` where bit `i` of `maskToWord N mask` is `true`). -/
def maskToIndexList (N mask : Nat) : List Nat :=
  (List.range N).filter fun i => OracleCircuit.lookup (maskToWord N mask) i

/-- Every index in `maskToIndexList N mask` is strictly less than `N`. -/
theorem maskToIndexList_mem_lt (N mask j : Nat) (hj : j ∈ maskToIndexList N mask) : j < N := by
  simp only [maskToIndexList, List.mem_filter, List.mem_range] at hj; exact hj.1

/-- Whenever `mask < 2 ^ N`, `(maskToIndexList N mask).length ≤ popcount N mask`. -/
theorem maskToIndexList_length_le (N mask : Nat) (hm : mask < 2 ^ N) :
    (maskToIndexList N mask).length ≤ popcount N mask := by
  have hnodup : (maskToIndexList N mask).Nodup := List.nodup_range.filter _
  rw [(List.toFinset_card_of_nodup hnodup).symm, popcount_eq_card_maskToFinset hm]
  have himg : (maskToIndexList N mask).toFinset = (maskToFinset N mask).image Fin.val := by
    ext i
    simp only [maskToIndexList, maskToFinset, List.mem_toFinset, List.mem_filter, List.mem_range,
      Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨hi, hlk⟩ => ⟨⟨i, hi⟩, hlk, rfl⟩, fun ⟨⟨_, hj⟩, hlk, he⟩ => ⟨he ▸ hj, he ▸ hlk⟩⟩
  rw [himg, Finset.card_image_of_injective _ Fin.val_injective]

/-- Exact monomial-evaluation agreement for `maskToIndexList`: checking all indices in
`maskToIndexList N mask` on `y : Word` (`y.length = N`) matches `monomialMask N mask (wordToMask y)`. -/
theorem maskToIndexList_all_iff (N mask : Nat) (hm : mask < 2 ^ N) (y : Word) (hy : y.length = N) :
    (maskToIndexList N mask).all (fun j => decide (j < N) && lookup y j) =
      monomialMask N mask (wordToMask y) := by
  apply Bool.eq_iff_iff.mpr
  have hmono := monomialMask_finsetToMask (maskToFinset N mask) y hy
  rw [finsetToMask_maskToFinset hm] at hmono
  rw [hmono, List.all_eq_true]
  simp only [maskToIndexList, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
    maskToFinset, Finset.mem_filter, Finset.mem_univ, true_and, wordToFinVec]
  exact ⟨fun hall i hi => (hall i.val ⟨i.isLt, hi⟩).2, fun hall j ⟨hj, hlk⟩ => ⟨hj, hall ⟨j, hj⟩ hlk⟩⟩

private theorem list_getD_eval_eq_lookup {n : Nat} (syms : List (SymSubGate n))
    (x : BoolVec n) (j : Nat) (hj : j < syms.length) :
    (syms.getD j (SymSubGate.constGate n false)).eval x =
      lookup (syms.map fun g => g.eval x) j := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some,
    lookup, List.getElem?_map]; rfl

private theorem foldl_max_le_mem {l : List Nat} {z d : Nat} (h : l.foldl max z ≤ d) :
    ∀ a ∈ l, a ≤ d := by
  induction l generalizing z with
  | nil => intro _ ha; cases ha
  | cons b bs ih =>
      intro a ha; simp only [List.foldl_cons] at h
      rcases List.mem_cons.mp ha with rfl | hb
      · have hmono : ∀ (us : List Nat) (w : Nat), w ≤ us.foldl max w := fun us => by
          induction us with
          | nil => intro w; exact Nat.le_refl w
          | cons u vs ihv => intro w; simp only [List.foldl_cons]; exact le_trans (le_max_left _ _) (ihv _)
        exact le_trans (le_max_right _ _) (le_trans (hmono bs _) h)
      · exact ih h a hb

private theorem acc0Depths_mem_le {m : Nat} (C : ACC0Circuit m) (k : Nat) :
    (acc0Depths C.gates).getD k 0 ≤ C.depth := by
  rw [List.getD_eq_getElem?_getD]
  let ds := acc0Depths C.gates
  cases h : ds[k]? with
  | none => simp | some v => exact foldl_max_le_mem (le_refl C.depth) v (List.mem_of_getElem? h)

/-- Shifts input-variable indices of an `ACC0Circuit m` by `inOff` inside a `vcFull`-wire circuit. -/
def remapInputGateOp (inOff : Nat) : ACC0GateOp → ACC0GateOp
  | .input idx => .input (inOff + idx) | g => g

/-- Remaps inputs of `C : ACC0Circuit m` into a unified `vcFull`-wire input starting at `inOff`. -/
def remapInputACC0 {m : Nat} (inOff vcFull : Nat) (C : ACC0Circuit m) : ACC0Circuit m where
  varCount := vcFull; gates := C.gates.map (remapInputGateOp inOff); output := C.output

/-- Semantic, depth, and well-formedness specification of `remapInputACC0`. -/
theorem remapInputACC0_spec {m : Nat} (inOff vcFull : Nat) (C : ACC0Circuit m)
    (hwf : C.WellFormed) (hvc : inOff + C.varCount ≤ vcFull) :
    (remapInputACC0 inOff vcFull C).WellFormed ∧ (remapInputACC0 inOff vcFull C).depth = C.depth ∧
    (remapInputACC0 inOff vcFull C).gates.length = C.gates.length ∧
    ∀ (xFull xSub : Word), (∀ i < C.varCount, lookup xFull (inOff + i) = lookup xSub i) →
      (remapInputACC0 inOff vcFull C).eval xFull = C.eval xSub := by
  refine ⟨⟨by simp [remapInputACC0, hwf.1], fun i => ?_⟩, ?_, by simp [remapInputACC0], fun xFull xSub hx => ?_⟩
  · have hi : i.val < C.gates.length := by simpa [remapInputACC0] using i.isLt
    have hv := hwf.2 ⟨i.val, hi⟩; simp only [remapInputACC0, List.getElem_map]
    cases hg : C.gates[i.val] with
    | input idx =>
        simp only [hg, ACC0GateOp.valid, decide_eq_true_eq] at hv
        simp only [remapInputGateOp, ACC0GateOp.valid, decide_eq_true_eq]; omega
    | const _ => rfl
    | neg _ | andGate _ | orGate _ | modGate _ =>
        simp only [hg, remapInputGateOp, ACC0GateOp.valid] at hv ⊢; exact hv
  · have hgen : ∀ (gs : List ACC0GateOp) (ds : List Nat),
        acc0DepthsFrom ds (gs.map (remapInputGateOp inOff)) = acc0DepthsFrom ds gs := fun gs => by
      induction gs with
      | nil => intro _; rfl
      | cons g gs ih =>
          intro ds
          have hg : acc0GateDepth ds (remapInputGateOp inOff g) = acc0GateDepth ds g := by cases g <;> rfl
          simp only [acc0DepthsFrom, List.map_cons, List.foldl_cons, hg]; exact ih _
    unfold ACC0Circuit.depth acc0Depths remapInputACC0; dsimp only
    change (acc0DepthsFrom [] (C.gates.map (remapInputGateOp inOff))).foldl max 0 =
      (acc0DepthsFrom [] C.gates).foldl max 0; rw [hgen]
  · have hgen : ∀ (gs : List ACC0GateOp) (acc : List Bool),
        (∀ (j : Nat) (hj : j < gs.length), (gs[j]'hj).valid C.varCount (acc.length + j) = true) →
        acc0EvalGates m xFull (gs.map (remapInputGateOp inOff)) acc = acc0EvalGates m xSub gs acc := by
      intro gs; induction gs with
      | nil => intro _ _; rfl
      | cons g gs ih =>
          intro acc hv
          have hg_v : g.valid C.varCount acc.length = true := by simpa using hv 0 (Nat.zero_lt_succ _)
          have hg : (remapInputGateOp inOff g).eval m xFull acc = g.eval m xSub acc := by
            cases g with
            | input idx => simp only [ACC0GateOp.valid, decide_eq_true_eq] at hg_v; exact hx idx hg_v
            | const _ | neg _ | andGate _ | orGate _ | modGate _ => rfl
          have hgs_v : ∀ (j : Nat) (hj : j < gs.length),
              (gs[j]'hj).valid C.varCount ((acc ++ [g.eval m xSub acc]).length + j) = true := by
            intro j hj; have hv' := hv (j + 1) (Nat.succ_lt_succ hj)
            simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at hv' ⊢
            rwa [Nat.add_right_comm]
          simp only [acc0EvalGates, List.map_cons, List.foldl_cons, hg]; exact ih _ hgs_v
    unfold ACC0Circuit.eval remapInputACC0; dsimp only
    rw [hgen C.gates [] (fun j hj => by simpa using hwf.2 ⟨j, hj⟩)]

private def buildRemappedSubTops {m n : Nat} (vcFull : Nat) :
    List (ACC0OverSymCircuit m n) → Nat → List (ACC0Circuit m)
  | [], _ => []
  | R :: Rs, inOff =>
      remapInputACC0 inOff vcFull R.top :: buildRemappedSubTops vcFull Rs (inOff + R.syms.length)

private theorem buildRemappedSubTops_length {m n : Nat} (vcFull : Nat)
    (Rs : List (ACC0OverSymCircuit m n)) (inOff : Nat) :
    (buildRemappedSubTops vcFull Rs inOff).length = Rs.length := by
  induction Rs generalizing inOff with | nil => rfl | cons R Rs ih => simp [buildRemappedSubTops, ih]

private theorem buildRemappedSubTops_spec {m n : Nat} (vcFull : Nat) :
    ∀ (Rs : List (ACC0OverSymCircuit m n)) (inOff dTop : Nat),
      (∀ R ∈ Rs, R.WellFormed ∧ R.top.depth ≤ dTop) →
      inOff + natSumList Rs (fun R => R.syms.length) ≤ vcFull →
      natSumList (buildRemappedSubTops vcFull Rs inOff) (fun C => C.gates.length) =
        natSumList Rs (fun R => R.top.gates.length) ∧
      (∀ C ∈ buildRemappedSubTops vcFull Rs inOff, C.WellFormed ∧ C.varCount = vcFull ∧ C.depth ≤ dTop) ∧
      ∀ (x : BoolVec n) (symPref : List Bool),
        symPref.length = inOff →
        ∀ (j : Nat) (hj : j < Rs.length),
          let rem := buildRemappedSubTops vcFull Rs inOff
          (rem[j]'(by rw [buildRemappedSubTops_length]; exact hj)).eval
            (symPref ++ (Rs.map fun R => R.syms.map fun g => g.eval x).flatten) =
          (Rs[j]'hj).eval x
  | [], _, _, _, _ => ⟨rfl, fun _ h => by simp [buildRemappedSubTops] at h,
      fun _ _ _ _ hj => by simp at hj⟩
  | R :: Rs, inOff, dTop, hRs, hvc => by
      have hR := hRs R List.mem_cons_self
      have hrest : ∀ Q ∈ Rs, Q.WellFormed ∧ Q.top.depth ≤ dTop :=
        fun Q hQ => hRs Q (List.mem_cons_of_mem _ hQ)
      simp only [natSumList_cons] at hvc
      have hrm := remapInputACC0_spec inOff vcFull R.top hR.1.1 (by rw [hR.1.2]; omega)
      have ih := buildRemappedSubTops_spec vcFull Rs (inOff + R.syms.length) dTop hrest (by omega)
      refine ⟨by simp [buildRemappedSubTops, natSumList_cons, hrm.2.2.1, ih.1], ?_, ?_⟩
      · intro C hC; simp only [buildRemappedSubTops, List.mem_cons] at hC
        rcases hC with rfl | hC'
        · exact ⟨hrm.1, rfl, hrm.2.1 ▸ hR.2⟩
        · exact ih.2.1 C hC'
      · intro x symPref hsp_len j hj; dsimp only
        let xR := R.syms.map fun g => g.eval x
        let xFull := symPref ++ ((R :: Rs).map fun Q => Q.syms.map fun g => g.eval x).flatten
        cases j with
        | zero =>
            have hxR : ∀ i < R.top.varCount, lookup xFull (inOff + i) = lookup xR i := by
              intro i hi; rw [hR.1.2] at hi
              have hge : symPref.length ≤ inOff + i := by omega
              dsimp only [xFull]
              rw [lookup, List.getElem?_append_right hge, hsp_len, Nat.add_sub_cancel_left]
              simp only [List.map_cons, List.flatten_cons]
              rw [List.getElem?_append_left (by simp only [List.length_map]; exact hi)]; rfl
            simp only [buildRemappedSubTops, List.getElem_cons_zero]
            exact hrm.2.2.2 xFull xR hxR
        | succ j' =>
            have hj' : j' < Rs.length := Nat.lt_of_succ_lt_succ hj
            have htail_word : xFull = (symPref ++ xR) ++
                (Rs.map fun Q => Q.syms.map fun g => g.eval x).flatten := by
              simp [xFull, xR, List.append_assoc]
            have htail := ih.2.2 x (symPref ++ xR) (by simp [List.length_append, hsp_len, xR]) j' hj'
            simpa [buildRemappedSubTops, htail_word] using htail

private def substTopGateOp (outWires : List Nat) (topOff : Nat) : ACC0GateOp → ACC0GateOp
  | .const b => .const b
  | .input idx => match outWires[idx]? with | some w => .andGate [w] | none => .const false
  | .neg s => .neg (topOff + s)
  | .andGate srcs => .andGate (srcs.map (topOff + ·))
  | .orGate srcs => .orGate (srcs.map (topOff + ·))
  | .modGate srcs => .modGate (srcs.map (topOff + ·))

private theorem substTopGateOp_valid (outWires : List Nat) (topOff vcAny pos : Nat) (g : ACC0GateOp)
    (hout : ∀ w ∈ outWires, w < topOff) (hv : g.valid outWires.length pos = true) :
    (substTopGateOp outWires topOff g).valid vcAny (topOff + pos) = true := by
  cases g with
  | const _ => rfl
  | input idx =>
      simp only [ACC0GateOp.valid, decide_eq_true_eq] at hv
      simp only [substTopGateOp, List.getElem?_eq_getElem hv, ACC0GateOp.valid, List.all_cons,
        List.all_nil, Bool.and_true, decide_eq_true_eq]
      exact Nat.lt_of_lt_of_le (hout _ (List.getElem_mem hv)) (Nat.le_add_right _ _)
  | neg s => simp only [substTopGateOp, ACC0GateOp.valid, decide_eq_true_eq] at hv ⊢; omega
  | andGate srcs | orGate srcs | modGate srcs =>
      simp only [substTopGateOp, ACC0GateOp.valid, List.all_eq_true, List.mem_map,
        decide_eq_true_eq] at hv ⊢
      rintro _ ⟨s, hs, rfl⟩; have := hv s hs; omega

private theorem acc0EvalGates_substTop (m : Nat) (outWires : List Nat) (wAny wTop : Word)
    (pref : List Bool)
    (hagree : ∀ (idx : Nat) (hi : idx < outWires.length),
      lookup pref (outWires[idx]'hi) = lookup wTop idx)
    (hout : ∀ w ∈ outWires, w < pref.length) :
    ∀ (gs : List ACC0GateOp) (acc : List Bool),
      (∀ (j : Nat) (hj : j < gs.length), (gs[j]'hj).valid outWires.length (acc.length + j) = true) →
      acc0EvalGates m wAny (gs.map (substTopGateOp outWires pref.length)) (pref ++ acc) =
        pref ++ acc0EvalGates m wTop gs acc
  | [], _, _ => rfl
  | g :: gs, acc, hv => by
      have hg_v : g.valid outWires.length acc.length = true := by simpa using hv 0 (Nat.zero_lt_succ _)
      have hg : (substTopGateOp outWires pref.length g).eval m wAny (pref ++ acc) =
          g.eval m wTop acc := by
        have hlk : ∀ s, lookup (pref ++ acc) (pref.length + s) = lookup acc s := fun s => by
          simp only [lookup, List.getElem?_append_right (Nat.le_add_right pref.length s),
            Nat.add_sub_cancel_left]
        cases g with
        | const _ => rfl
        | input idx =>
            simp only [ACC0GateOp.valid, decide_eq_true_eq] at hg_v
            simp only [substTopGateOp, List.getElem?_eq_getElem hg_v, ACC0GateOp.eval, List.all_cons,
              List.all_nil, Bool.and_true]
            rw [lookup, List.getElem?_append_left (hout _ (List.getElem_mem hg_v))]; exact hagree idx hg_v
        | neg s => simp only [substTopGateOp, ACC0GateOp.eval, hlk]
        | andGate srcs =>
            simp only [substTopGateOp, ACC0GateOp.eval, List.all_map]; congr 1; funext s; exact hlk s
        | orGate srcs =>
            simp only [substTopGateOp, ACC0GateOp.eval, List.any_map]; congr 1; funext s; exact hlk s
        | modGate srcs =>
            simp only [substTopGateOp, ACC0GateOp.eval, List.filter_map, List.length_map]
            have hfn : (lookup (pref ++ acc) ∘ (pref.length + ·)) = lookup acc := funext hlk; rw [hfn]
      have hgs_v : ∀ (j : Nat) (hj : j < gs.length),
          (gs[j]'hj).valid outWires.length ((acc ++ [g.eval m wTop acc]).length + j) = true := by
        intro j hj; have hv' := hv (j + 1) (Nat.succ_lt_succ hj)
        simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at hv' ⊢
        rwa [Nat.add_right_comm]
      simp only [acc0EvalGates, List.map_cons, List.foldl_cons, hg, List.append_assoc]
      exact acc0EvalGates_substTop m outWires wAny wTop pref hagree hout gs
        (acc ++ [g.eval m wTop acc]) hgs_v

private theorem acc0DepthsFrom_substTop_le (outWires : List Nat) (dSub dTop topOff : Nat)
    (hout : ∀ w ∈ outWires, w < topOff) :
    ∀ (gs : List ACC0GateOp) (dsOut dsTop : List Nat),
      dsOut.length = topOff + dsTop.length →
      (∀ w ∈ outWires, dsOut.getD w 0 ≤ dSub) →
      (∀ i < dsTop.length, dsOut.getD (topOff + i) 0 ≤ dsTop.getD i 0 + (dSub + 1)) →
      (∀ i < dsTop.length, dsTop.getD i 0 ≤ dTop) →
      (∀ (j : Nat) (hj : j < gs.length),
        (gs[j]'hj).valid outWires.length (dsTop.length + j) = true) →
      (∀ i < gs.length, (acc0DepthsFrom dsTop gs).getD (dsTop.length + i) 0 ≤ dTop) →
      ∀ k < (acc0DepthsFrom dsOut (gs.map (substTopGateOp outWires topOff))).length,
        k ≥ topOff →
        (acc0DepthsFrom dsOut (gs.map (substTopGateOp outWires topOff))).getD k 0 ≤
          dTop + (dSub + 1)
  | [], dsOut, dsTop, hlen, _, hmatch, htop, _, _, k, hk, hkge => by
      have hnil : acc0DepthsFrom dsOut [] = dsOut := rfl
      rw [List.map_nil, hnil] at hk ⊢
      have hk' : k - topOff < dsTop.length := by omega
      rw [show k = topOff + (k - topOff) by omega]
      exact le_trans (hmatch _ hk') (Nat.add_le_add_right (htop _ hk') _)
  | g :: gs, dsOut, dsTop, hlen, hw_le, hmatch, htop, hv, hgs_top, k, hk, hkge => by
      have hg_v : g.valid outWires.length dsTop.length = true := by simpa using hv 0 (Nat.zero_lt_succ _)
      have hgs_v : ∀ (j : Nat) (hj : j < gs.length),
          (gs[j]'hj).valid outWires.length ((dsTop ++ [acc0GateDepth dsTop g]).length + j) = true := by
        intro j hj; have hv' := hv (j + 1) (Nat.succ_lt_succ hj)
        simp only [List.getElem_cons_succ, List.length_append, List.length_singleton] at hv' ⊢
        rwa [Nat.add_right_comm]
      have hnew_top : acc0GateDepth dsTop g ≤ dTop := by
        have h1 := hgs_top 0 (Nat.zero_lt_succ _)
        have hlt : dsTop.length < (dsTop ++ [acc0GateDepth dsTop g]).length := by
          simp only [List.length_append, List.length_singleton]; omega
        have hfold_eq : acc0DepthsFrom dsTop (g :: gs) =
            acc0DepthsFrom (dsTop ++ [acc0GateDepth dsTop g]) gs := rfl
        rw [hfold_eq, Nat.add_zero, acc0DepthsFrom_getD_lt _ _ _ hlt] at h1
        simpa [List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl dsTop.length)] using h1
      have hnew_out : acc0GateDepth dsOut (substTopGateOp outWires topOff g) ≤
          acc0GateDepth dsTop g + (dSub + 1) := by
        cases g with
        | const _ => simp [substTopGateOp, acc0GateDepth]
        | input idx =>
            simp only [ACC0GateOp.valid, decide_eq_true_eq] at hg_v
            simp only [substTopGateOp, List.getElem?_eq_getElem hg_v, acc0GateDepth,
              List.foldl_cons, List.foldl_nil, Nat.zero_max]
            have := hw_le _ (List.getElem_mem hg_v); omega
        | neg s => simp only [ACC0GateOp.valid, decide_eq_true_eq] at hg_v; exact hmatch s hg_v
        | andGate srcs | orGate srcs | modGate srcs =>
            simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hg_v
            simp only [substTopGateOp, acc0GateDepth, List.foldl_map]
            have hfl := foldl_max_getD_le srcs (topOff + ·) dsOut
              (srcs.foldl (fun acc s => max acc (dsTop.getD s 0)) 0 + (dSub + 1)) fun s hs => by
                have hmem : dsTop.getD s 0 ≤ srcs.foldl (fun acc t => max acc (dsTop.getD t 0)) 0 := by
                  clear * - hs
                  have hgen : ∀ (l : List Nat) (z : Nat), s ∈ l →
                      dsTop.getD s 0 ≤ l.foldl (fun acc t => max acc (dsTop.getD t 0)) z := by
                    intro l; induction l with
                    | nil => intro _ h; cases h
                    | cons a ls ih =>
                        intro z ha; simp only [List.foldl_cons]
                        rcases List.mem_cons.mp ha with rfl | ha'
                        · have hm : ∀ (us : List Nat) (w : Nat),
                              w ≤ us.foldl (fun acc t => max acc (dsTop.getD t 0)) w := fun us => by
                            induction us with
                            | nil => intro w; exact le_refl w
                            | cons _ vs ihv =>
                                intro w; simp only [List.foldl_cons]
                                exact le_trans (le_max_left _ _) (ihv _)
                          exact le_trans (le_max_right _ _) (hm ls _)
                        · exact ih _ ha'
                  exact hgen srcs 0 hs
                exact le_trans (hmatch s (hg_v s hs)) (Nat.add_le_add_right hmem _)
            omega
      have hlen' : (dsOut ++ [acc0GateDepth dsOut (substTopGateOp outWires topOff g)]).length =
          topOff + (dsTop ++ [acc0GateDepth dsTop g]).length := by simp [hlen]; ring
      have hw_le' : ∀ w ∈ outWires,
          (dsOut ++ [acc0GateDepth dsOut (substTopGateOp outWires topOff g)]).getD w 0 ≤ dSub := by
        intro w hw; have hwlt : w < dsOut.length := by have := hout w hw; omega
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hwlt]; exact hw_le w hw
      have hmatch' : ∀ i < (dsTop ++ [acc0GateDepth dsTop g]).length,
          (dsOut ++ [acc0GateDepth dsOut (substTopGateOp outWires topOff g)]).getD (topOff + i) 0 ≤
            (dsTop ++ [acc0GateDepth dsTop g]).getD i 0 + (dSub + 1) := by
        intro i hi; simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < dsTop.length
        · simp only [List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by omega : topOff + i < dsOut.length),
            List.getElem?_append_left hilt]
          exact hmatch i hilt
        · have hieq : i = dsTop.length := by omega
          rw [hieq, ← hlen]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl dsOut.length),
            Nat.sub_self, List.getElem?_append_right (Nat.le_refl dsTop.length),
            List.getElem?_cons_zero, Option.getD_some]
          exact hnew_out
      have htop' : ∀ i < (dsTop ++ [acc0GateDepth dsTop g]).length,
          (dsTop ++ [acc0GateDepth dsTop g]).getD i 0 ≤ dTop := by
        intro i hi; simp only [List.length_append, List.length_singleton] at hi
        by_cases hilt : i < dsTop.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hilt]; exact htop i hilt
        · have hieq : i = dsTop.length := by omega
          rw [hieq]
          simpa [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (Nat.le_refl dsTop.length)] using hnew_top
      have hgs_top' : ∀ i < gs.length,
          (acc0DepthsFrom (dsTop ++ [acc0GateDepth dsTop g]) gs).getD
            ((dsTop ++ [acc0GateDepth dsTop g]).length + i) 0 ≤ dTop := by
        intro i hi; have h1 := hgs_top (i + 1) (Nat.succ_lt_succ hi)
        simp only [acc0DepthsFrom, List.foldl_cons, List.length_append, List.length_singleton] at h1 ⊢
        rwa [Nat.add_right_comm]
      simp only [acc0DepthsFrom, List.map_cons, List.foldl_cons] at hk ⊢
      exact acc0DepthsFrom_substTop_le outWires dSub dTop topOff hout gs
        (dsOut ++ [acc0GateDepth dsOut (substTopGateOp outWires topOff g)])
        (dsTop ++ [acc0GateDepth dsTop g]) hlen' hw_le' hmatch' htop' hgs_v hgs_top' k hk hkge

/-- Substitutes a list `subs` of `AC0SymCircuit m n` subcircuits into the inputs of a top
`ACC0Circuit m` `top`, flattening via `BeigelTarui.concatACC0Circuits` into ONE
`ACC0OverSymCircuit m n`. -/
def substACC0OverAC0Syms {m n : Nat} (top : ACC0Circuit m) (subs : List (AC0SymCircuit m n)) :
    ACC0OverSymCircuit m n :=
  let allSyms := (subs.map (·.syms)).flatten
  let remapped := buildRemappedSubTops allSyms.length (subs.map AC0SymCircuit.toACC0OverSym) 0
  let mc := BeigelTarui.concatACC0Circuits allSyms.length remapped
  let outWires := List.ofFn mc.outputs
  let topGates := top.gates.map (substTopGateOp outWires mc.gates.length)
  { syms := allSyms
    top := { varCount := allSyms.length, gates := mc.gates ++ topGates,
             output := mc.gates.length + top.output } }

private theorem substACC0OverAC0Syms_spec {m n dSub : Nat} (top : ACC0Circuit m)
    (subs : List (AC0SymCircuit m n))
    (htop_wf : top.WellFormed) (htop_vc : top.varCount = subs.length)
    (hsubs : ∀ C ∈ subs, C.WellFormed ∧ C.top.depth ≤ dSub) :
    let R := substACC0OverAC0Syms top subs
    R.WellFormed ∧
    R.top.depth ≤ top.depth + dSub + 1 ∧
    R.top.gates.length = natSumList subs (fun C => C.top.gates.length) + top.gates.length ∧
    ∀ x : BoolVec n, R.eval x = top.eval (subs.map fun C => C.eval x) := by
  dsimp only [substACC0OverAC0Syms]
  let rs := subs.map AC0SymCircuit.toACC0OverSym
  have hrs : ∀ R ∈ rs, R.WellFormed ∧ R.top.depth ≤ dSub := by
    intro R hR; simp only [rs, List.mem_map] at hR; obtain ⟨C, hC, rfl⟩ := hR
    have hsp := hsubs C hC; exact ⟨⟨hsp.1.1, hsp.1.2.2⟩, hsp.2⟩
  let allSyms := (subs.map (·.syms)).flatten
  have hall_len : allSyms.length = natSumList rs (fun R => R.syms.length) := by
    dsimp only [allSyms, rs]; clear * -
    induction subs with | nil => rfl | cons C Cs ih =>
      simp [List.map_cons, List.flatten_cons, natSumList_cons, AC0SymCircuit.toACC0OverSym, ih]
  let remapped := buildRemappedSubTops allSyms.length rs 0
  have hrm_len : remapped.length = rs.length := buildRemappedSubTops_length allSyms.length rs 0
  have hrm := buildRemappedSubTops_spec allSyms.length rs 0 dSub hrs (by omega)
  let mc := BeigelTarui.concatACC0Circuits allSyms.length remapped
  have hmc_wf : mc.WellFormed :=
    BeigelTarui.concatACC0Circuits_wf allSyms.length remapped fun C hC =>
      ⟨(hrm.2.1 C hC).1, (hrm.2.1 C hC).2.1⟩
  have hmc_dep : mc.depth ≤ dSub :=
    BeigelTarui.concatACC0Circuits_depth_le allSyms.length remapped dSub fun C hC => (hrm.2.1 C hC).2.2
  have hmc_len : mc.gates.length = natSumList subs (fun C => C.top.gates.length) := by
    change (BeigelTarui.concatGates remapped 0).length = _
    rw [BeigelTarui.concatGates_length, hrm.1]; dsimp only [rs]; rw [natSumList_map]; rfl
  let outWires := List.ofFn mc.outputs
  have hout_len : outWires.length = subs.length := by
    dsimp only [outWires, mc, BeigelTarui.concatACC0Circuits]; simp [hrm_len, rs]
  have hout_lt : ∀ w ∈ outWires, w < mc.gates.length := by
    intro w hw; simp only [outWires, List.mem_ofFn] at hw; obtain ⟨j, rfl⟩ := hw; exact hmc_wf.1 j
  let topGates := top.gates.map (substTopGateOp outWires mc.gates.length)
  let topCirc : ACC0Circuit m :=
    { varCount := allSyms.length, gates := mc.gates ++ topGates, output := mc.gates.length + top.output }
  have hwf : topCirc.WellFormed := by
    refine ⟨by simp [topCirc, topGates]; exact htop_wf.1, fun i => ?_⟩
    let allG := mc.gates ++ topGates
    by_cases hlt : i.val < mc.gates.length
    · change allG[i.val].valid allSyms.length i.val = true
      dsimp only [allG]; rw [List.getElem_append_left hlt]; exact hmc_wf.2 ⟨i.val, hlt⟩
    · have hi := i.isLt; simp only [topCirc, List.length_append, topGates, List.length_map] at hi
      have hi2 : i.val - mc.gates.length < top.gates.length := by omega
      change allG[i.val].valid allSyms.length i.val = true
      dsimp only [allG]; rw [List.getElem_append_right (by omega)]; simp only [topGates, List.getElem_map]
      have hgt := htop_wf.2 ⟨i.val - mc.gates.length, hi2⟩
      rw [htop_vc, ← hout_len] at hgt
      have hv := substTopGateOp_valid outWires mc.gates.length allSyms.length
        (i.val - mc.gates.length) _ hout_lt hgt
      rwa [show mc.gates.length + (i.val - mc.gates.length) = i.val by omega] at hv
  have hdep : topCirc.depth ≤ top.depth + dSub + 1 := by
    refine acc0Circuit_depth_le_of_gates _ (top.depth + dSub + 1) fun i hi => ?_
    change (acc0DepthsFrom [] (mc.gates ++ topGates)).getD i 0 ≤ _; rw [acc0DepthsFrom_append]
    have hmc_all : ∀ k, (acc0Depths mc.gates).getD k 0 ≤ dSub := fun k =>
      le_trans (@acc0Depths_mem_le m { varCount := allSyms.length, gates := mc.gates, output := 0 } k) hmc_dep
    have hlen_d : (acc0DepthsFrom [] mc.gates).length = mc.gates.length := by
      rw [acc0DepthsFrom_length, List.length_nil, Nat.zero_add]
    by_cases hlt : i < mc.gates.length
    · rw [acc0DepthsFrom_getD_lt _ _ i (by omega)]
      have h1 : (acc0DepthsFrom [] mc.gates).getD i 0 ≤ dSub := hmc_all i
      omega
    · have hi_len : i < (acc0DepthsFrom (acc0DepthsFrom [] mc.gates) topGates).length := by
        rw [acc0DepthsFrom_length, hlen_d]; simpa [topCirc, List.length_append] using hi
      have hbd := acc0DepthsFrom_substTop_le outWires dSub top.depth mc.gates.length hout_lt top.gates
        (acc0DepthsFrom [] mc.gates) [] (by simp [hlen_d]) (fun w _ => hmc_all w)
        (fun _ h => by simp at h) (fun _ h => by simp at h)
        (fun j hj => by simpa [htop_vc, ← hout_len] using htop_wf.2 ⟨j, hj⟩)
        (fun j _ => by rw [List.length_nil, Nat.zero_add]; exact acc0Depths_mem_le top j) i hi_len (by omega)
      omega
  refine ⟨⟨hwf, rfl⟩, hdep, ?_, fun x => ?_⟩
  · change (mc.gates ++ topGates).length = _; rw [List.length_append, List.length_map, hmc_len]
  unfold ACC0OverSymCircuit.eval ACC0Circuit.eval; dsimp only
  let xAll := allSyms.map fun g => g.eval x
  have hxAll_len : xAll.length = allSyms.length := by simp [xAll]
  have hxAll_flat : xAll = [] ++ (rs.map fun R => R.syms.map fun g => g.eval x).flatten := by
    dsimp only [xAll, allSyms, rs]; clear * -
    induction subs with | nil => rfl | cons C Cs ih =>
      simp [List.map_cons, List.flatten_cons, AC0SymCircuit.toACC0OverSym, ih]
  let subPref := acc0EvalGates m xAll mc.gates []
  have hsp_len : subPref.length = mc.gates.length := by
    simpa [subPref] using acc0EvalGates_length m xAll mc.gates []
  have hagree : ∀ (idx : Nat) (hi : idx < outWires.length),
      lookup subPref (outWires[idx]'hi) = lookup (subs.map fun C => C.eval x) idx := by
    intro idx hi
    have hidx_s : idx < subs.length := by rw [← hout_len]; exact hi
    have hidx_r : idx < remapped.length := by
      dsimp only [outWires] at hi; rw [List.length_ofFn] at hi
      dsimp only [mc, BeigelTarui.concatACC0Circuits] at hi; exact hi
    have hev_out := BeigelTarui.concatACC0Circuits_evalOut allSyms.length remapped
      (fun C hC => (hrm.2.1 C hC).1) xAll hxAll_len ⟨idx, hidx_r⟩
    have hrm_pt := hrm.2.2 x [] rfl idx (by simpa [rs] using hidx_s)
    rw [← hxAll_flat] at hrm_pt
    have hmc_eval : (BeigelTarui.concatACC0Circuits allSyms.length remapped).evalOut
        (BeigelTarui.wordToFinVec (n := allSyms.length) xAll) ⟨idx, hidx_r⟩ =
        lookup subPref (outWires[idx]'hi) := by
      unfold BeigelTarui.MultiACC0Circuit.evalOut BeigelTarui.MultiACC0Circuit.evalWire
        BeigelTarui.concatACC0Circuits
      dsimp only; rw [BeigelTarui.listOfFn_wordToFinVec xAll hxAll_len]
      simp [outWires, subPref, mc, BeigelTarui.concatACC0Circuits]
    rw [hmc_eval.symm.trans (hev_out.trans hrm_pt)]
    simp [rs, lookup, List.getElem?_eq_getElem hidx_s]; rfl
  have htop_ev := acc0EvalGates_substTop m outWires xAll (subs.map fun C => C.eval x) subPref
    hagree (fun w hw => hsp_len ▸ hout_lt w hw) top.gates []
    (fun j hj => by simpa [htop_vc, ← hout_len] using htop_wf.2 ⟨j, hj⟩)
  rw [List.append_nil] at htop_ev
  change lookup (acc0EvalGates m xAll (mc.gates ++ topGates) []) (mc.gates.length + top.output) = _
  dsimp only [topGates]; rw [acc0EvalGates_append, show acc0EvalGates m xAll mc.gates [] = subPref from rfl,
    ← hsp_len, htop_ev]
  simp only [lookup, List.getElem?_append_right (by omega : subPref.length ≤ mc.gates.length + top.output),
    hsp_len, Nat.add_sub_cancel_left]

/-- Compiles a well-formed `ACC0ThrCircuit m` into an equivalent `ACC0OverSymCircuit m C.varCount`
using `thrGate_to_ac0Sym` on each bottom threshold gate and `substACC0OverAC0Syms` for `C.top`. -/
noncomputable def acc0ThrToACC0Sym {m : Nat} (C : ACC0ThrCircuit m) (hwf : C.WellFormed) :
    ACC0OverSymCircuit m C.varCount :=
  let subs : List (AC0SymCircuit m C.varCount) :=
    C.thrLayer.pmap (fun g hg => Classical.choose (thrGate_to_ac0Sym m C.varCount g (hwf.2.2 g hg)))
      (fun _ h => h)
  substACC0OverAC0Syms C.top subs

/-- Complete structural and semantic specification of `acc0ThrToACC0Sym`. -/
theorem acc0ThrToACC0Sym_spec {m : Nat} (C : ACC0ThrCircuit m) (hwf : C.WellFormed) :
    let n := C.varCount
    let K := williamsSubK n
    let R := acc0ThrToACC0Sym C hwf
    R.WellFormed ∧
    R.top.depth ≤ C.top.depth + 8 ∧
    R.syms.length ≤ C.thrLayer.length * (2 * K) ∧
    R.top.gates.length ≤ C.thrLayer.length * claTotalGates K + C.top.gates.length ∧
    (∀ s ∈ R.syms, s.wireCount ≤ 2 * n * (n + 1)) ∧
    ∀ w : Word, w.length = n → R.eval (wordToFinVec (n := n) w) = C.eval w := by
  dsimp only
  let subs : List (AC0SymCircuit m C.varCount) :=
    C.thrLayer.pmap (fun g hg => Classical.choose (thrGate_to_ac0Sym m C.varCount g (hwf.2.2 g hg)))
      (fun _ h => h)
  have hsubs : ∀ D ∈ subs, D.WellFormed ∧ D.top.depth ≤ 7 ∧
      D.syms.length ≤ 2 * williamsSubK C.varCount ∧
      D.top.gates.length ≤ claTotalGates (williamsSubK C.varCount) ∧
      (∀ s ∈ D.syms, s.wireCount ≤ 2 * C.varCount * (C.varCount + 1)) := by
    intro D hD; simp only [subs, List.mem_pmap] at hD; obtain ⟨g, hg, rfl⟩ := hD
    have hsp := Classical.choose_spec (thrGate_to_ac0Sym m C.varCount g (hwf.2.2 g hg))
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1⟩
  have hsub_len : subs.length = C.thrLayer.length := List.length_pmap
  have hsp := substACC0OverAC0Syms_spec C.top subs hwf.1 (by rw [hwf.2.1, hsub_len])
    (fun D hD => ⟨(hsubs D hD).1, (hsubs D hD).2.1⟩)
  refine ⟨hsp.1, ?_, ?_, ?_, ?_, ?_⟩
  · change (substACC0OverAC0Syms C.top subs).top.depth ≤ C.top.depth + 8; omega
  · have hsum_s : (subs.map (·.syms)).flatten.length = natSumList subs (fun D => D.syms.length) := by
      clear * -; induction subs with | nil => rfl | cons D Ds ih =>
        simp [List.map_cons, List.flatten_cons, natSumList_cons, ih]
    change (subs.map (·.syms)).flatten.length ≤ _; rw [hsum_s]
    have hle := natSumList_le (fun D hD => (hsubs D hD).2.2.1)
    rwa [natSumList_const, hsub_len] at hle
  · change (substACC0OverAC0Syms C.top subs).top.gates.length ≤ _
    rw [hsp.2.2.1]; have hle := natSumList_le (fun D hD => (hsubs D hD).2.2.2.1)
    rw [natSumList_const, hsub_len] at hle; omega
  · intro s hs; simp only [acc0ThrToACC0Sym, substACC0OverAC0Syms, List.mem_flatten, List.mem_map] at hs
    obtain ⟨ss, ⟨D, hD, rfl⟩, hs_mem⟩ := hs; exact (hsubs D hD).2.2.2.2 s hs_mem
  · intro w hw
    change (substACC0OverAC0Syms C.top subs).eval (wordToFinVec (n := C.varCount) w) = C.eval w
    rw [hsp.2.2.2 (wordToFinVec (n := C.varCount) w)]
    unfold MW18NQPNotInACC0AndCircuitSATCore.ACC0ThrCircuit.eval; congr 1
    apply List.ext_getElem
    · simp [subs]
    · intro j hj1 hj2; simp only [List.length_map] at hj1 hj2
      let subsEv := subs.map fun D => D.eval (wordToFinVec (n := C.varCount) w)
      have hget : subsEv[j] =
          (Classical.choose (thrGate_to_ac0Sym m C.varCount (C.thrLayer[j])
            (hwf.2.2 _ (List.getElem_mem hj2)))).eval (wordToFinVec (n := C.varCount) w) := by
        simp [subsEv, subs]
      change subsEv[j] = _; rw [hget, List.getElem_map]
      exact (Classical.choose_spec (thrGate_to_ac0Sym m C.varCount (C.thrLayer[j])
        (hwf.2.2 _ (List.getElem_mem hj2)))).2.2.2.2.2 w hw

private def castACC0OverSym {m n₁ n₂ : Nat} (h : n₁ = n₂) (R : ACC0OverSymCircuit m n₁) :
    ACC0OverSymCircuit m n₂ := h ▸ R

private theorem castACC0OverSym_spec {m n₁ n₂ : Nat} (h : n₁ = n₂) (R : ACC0OverSymCircuit m n₁) :
    (castACC0OverSym h R).top = R.top ∧ (castACC0OverSym h R).syms.length = R.syms.length ∧
    ((castACC0OverSym h R).WellFormed ↔ R.WellFormed) ∧
    (∀ B, (∀ g ∈ (castACC0OverSym h R).syms, g.wireCount ≤ B) ↔ ∀ g ∈ R.syms, g.wireCount ≤ B) ∧
    ∀ w : Word, (castACC0OverSym h R).eval (wordToFinVec (n := n₂) w) =
      R.eval (wordToFinVec (n := n₁) w) := by
  subst h; exact ⟨rfl, rfl, Iff.rfl, fun _ => Iff.rfl, fun _ => rfl⟩

/-- **Williams (`2014`) Lemma 2.1 (`williams14_sym_acc0_thr_to_sym_sym`):**
compiles any `SYM ∘ ACC⁰[m] ∘ THR` circuit — given by a symmetric top predicate `G : Nat → Bool`
applied to a list `Cs` of `n`-input `ACC0ThrCircuit m` subcircuits (`2 ≤ m`, depth `≤ d`) — into
a single equivalent `SymSymCircuit n` of quasipolynomial size (`2 ^ polylog`). -/
theorem williams14_sym_acc0_thr_to_sym_sym {m : Nat} (hm : 2 ≤ m) (n d : Nat)
    (G : Nat → Bool) (Cs : List (ACC0ThrCircuit m))
    (hCs : ∀ C ∈ Cs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d) :
    let K := williamsSubK n
    let S_thr := natSumList Cs (fun C => C.thrLayer.length)
    let S_acc := natSumList Cs (fun C => C.top.gates.length)
    let S_sym := S_thr * (2 * K)
    let S_tot := S_thr * claTotalGates K + S_acc
    let B := 2 * n * (n + 1) + 1
    let D_bt := williamsBTDeg m d S_sym S_tot Cs.length
    ∃ (SS : SymSymCircuit n) (W_sp : Nat),
      Nat.log 2 W_sp + 1 ≤ D_bt ∧
      SS.bottom.length ≤ W_sp ∧
      SS.wireCount ≤ W_sp * (B ^ D_bt + 1) ∧
      (∀ g ∈ SS.bottom, g.wireCount ≤ B ^ D_bt) ∧
      ∀ w : Word, w.length = n → SS.evalWord w = G (Cs.countP (fun C => C.eval w)) := by
  dsimp only
  let subRs : List (ACC0OverSymCircuit m n) :=
    Cs.pmap (fun C hC => castACC0OverSym hC.2.1 (acc0ThrToACC0Sym C hC.1)) hCs
  have hsubRs : ∀ R ∈ subRs, R.WellFormed ∧ R.top.depth ≤ d + 7 ∧
      (∀ s ∈ R.syms, s.wireCount ≤ 2 * n * (n + 1)) := by
    intro R hR; simp only [subRs, List.mem_pmap] at hR; obtain ⟨C, hC, rfl⟩ := hR
    have hC' := hCs C hC; have hsp := acc0ThrToACC0Sym_spec C hC'.1
    have hcs := castACC0OverSym_spec hC'.2.1 (acc0ThrToACC0Sym C hC'.1)
    refine ⟨hcs.2.2.1.mpr hsp.1, ?_,
      (hcs.2.2.2.1 (2 * n * (n + 1))).mpr (by simpa only [hC'.2.1] using hsp.2.2.2.2.1)⟩
    rw [hcs.1]; have hdepC := hC'.2.2
    unfold MW18NQPNotInACC0AndCircuitSATCore.ACC0ThrCircuit.depth at hdepC; omega
  let allSyms := (subRs.map (·.syms)).flatten
  have hall_len : allSyms.length = natSumList subRs (fun R => R.syms.length) := by
    dsimp only [allSyms]; clear * -
    induction subRs with
    | nil => rfl | cons R Rs ih => simp [List.map_cons, List.flatten_cons, natSumList_cons, ih]
  let tops := buildRemappedSubTops allSyms.length subRs 0
  have htops_len : tops.length = subRs.length := buildRemappedSubTops_length allSyms.length subRs 0
  have htops := buildRemappedSubTops_spec allSyms.length subRs 0 (d + 7)
    (fun R hR => ⟨(hsubRs R hR).1, (hsubRs R hR).2.1⟩) (by omega)
  obtain ⟨SP, hdeg, _, _, hwb_log, hw_sum, hword, _⟩ :=
    beigelTarui_sym_acc0_subset_symPlus hm allSyms.length (d + 7) G tops htops.2.1
  let B := 2 * n * (n + 1) + 1
  let terms := SP.terms.map fun t => (t.weight, maskToIndexList allSyms.length t.mask)
  let SS := symOfWeightedAndSymToSymSym B allSyms terms SP.symGate
  have hB_gates : ∀ g ∈ allSyms, g.wireCount < B := by
    intro g hg; simp only [allSyms, List.mem_flatten, List.mem_map] at hg
    obtain ⟨ss, ⟨R, hR, rfl⟩, hgm⟩ := hg; have := (hsubRs R hR).2.2 g hgm; omega
  have hterms_deg : ∀ pr ∈ terms, pr.2.length ≤ SP.deg := by
    intro pr hpr; simp only [terms, List.mem_map] at hpr; obtain ⟨t, ht, rfl⟩ := hpr
    have htwf := SP.terms_wf t ht
    exact le_trans (maskToIndexList_length_le allSyms.length t.mask htwf.1) htwf.2.1
  have hSS := symOfWeightedAndSymToSymSym_spec B (by omega) allSyms hB_gates SP.deg terms
    hterms_deg SP.symGate
  have hsum_eq : (terms.map Prod.fst).sum = natSumList SP.terms (fun t => t.weight) := by
    dsimp only [terms]; rw [List.map_map]; clear * -
    induction SP.terms with | nil => rfl | cons t ts ih => simp [natSumList_cons, ih]
  have hsym_gen : ∀ (Ds : List (ACC0ThrCircuit m))
      (hDs : ∀ C ∈ Ds, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d),
      ((Ds.pmap (fun C hC => castACC0OverSym hC.2.1 (acc0ThrToACC0Sym C hC.1)) hDs).map
          (·.syms)).flatten.length ≤ natSumList Ds (fun C => C.thrLayer.length) * (2 * williamsSubK n) := by
    intro Ds hDs; induction Ds with
    | nil => simp [natSumList]
    | cons C Cs' ih =>
        have hC' := hDs C List.mem_cons_self
        have hsp := acc0ThrToACC0Sym_spec C hC'.1
        have hcs := castACC0OverSym_spec hC'.2.1 (acc0ThrToACC0Sym C hC'.1)
        have hhead : (castACC0OverSym hC'.2.1 (acc0ThrToACC0Sym C hC'.1)).syms.length ≤
            C.thrLayer.length * (2 * williamsSubK n) := by
          rw [hcs.2.1]; simpa [hC'.2.1] using hsp.2.2.1
        have htail := ih fun D hD => hDs D (List.mem_cons_of_mem _ hD)
        simp only [List.pmap, List.map_cons, List.flatten_cons, List.length_append,
          natSumList_cons, Nat.add_mul]
        exact Nat.add_le_add hhead htail
  have hlen_sym_le : allSyms.length ≤ natSumList Cs (fun C => C.thrLayer.length) * (2 * williamsSubK n) :=
    hsym_gen Cs hCs
  have htot_gen : ∀ (Ds : List (ACC0ThrCircuit m))
      (hDs : ∀ C ∈ Ds, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d),
      natSumList (Ds.pmap (fun C hC => castACC0OverSym hC.2.1 (acc0ThrToACC0Sym C hC.1)) hDs)
          (fun R => R.top.gates.length) ≤
        natSumList Ds (fun C => C.thrLayer.length) * claTotalGates (williamsSubK n) +
        natSumList Ds (fun C => C.top.gates.length) := by
    intro Ds hDs; induction Ds with
    | nil => simp [natSumList]
    | cons C Cs' ih =>
        have hC' := hDs C List.mem_cons_self
        have hsp := acc0ThrToACC0Sym_spec C hC'.1
        have hcs := castACC0OverSym_spec hC'.2.1 (acc0ThrToACC0Sym C hC'.1)
        have hhead : (castACC0OverSym hC'.2.1 (acc0ThrToACC0Sym C hC'.1)).top.gates.length ≤
            C.thrLayer.length * claTotalGates (williamsSubK n) + C.top.gates.length := by
          rw [hcs.1]; simpa [hC'.2.1] using hsp.2.2.2.1
        have htail := ih fun D hD => hDs D (List.mem_cons_of_mem _ hD)
        simp only [List.pmap, natSumList_cons, Nat.add_mul]; omega
  have hlen_tot_le : natSumList tops (fun C => C.gates.length) ≤
      natSumList Cs (fun C => C.thrLayer.length) * claTotalGates (williamsSubK n) +
      natSumList Cs (fun C => C.top.gates.length) := by rw [htops.1]; exact htot_gen Cs hCs
  have hS0_eq : tops.length = Cs.length := by simp [htops_len, subRs]
  have hU_le := williamsBTU_mono (m := m) hlen_sym_le hlen_tot_le (le_of_eq hS0_eq)
  have hdeg_le : SP.deg ≤ williamsBTDeg m d (natSumList Cs (fun C => C.thrLayer.length) *
      (2 * williamsSubK n)) (natSumList Cs (fun C => C.thrLayer.length) * claTotalGates (williamsSubK n) +
      natSumList Cs (fun C => C.top.gates.length)) Cs.length := by
    dsimp only [williamsBTDeg]
    change SP.deg ≤ (williamsBTU m allSyms.length (natSumList tops fun C => C.gates.length)
      tops.length) ^ (2 ^ (1 + ((primePowerFactors m).length + 1) * (d + 7) + 1) - 1) at hdeg
    exact le_trans hdeg (Nat.pow_le_pow_left hU_le _)
  have hwb_le' : Nat.log 2 SP.weightBound + 1 ≤
      williamsBTDeg m d (natSumList Cs (fun C => C.thrLayer.length) * (2 * williamsSubK n))
        (natSumList Cs (fun C => C.thrLayer.length) * claTotalGates (williamsSubK n) +
          natSumList Cs (fun C => C.top.gates.length)) Cs.length := by
    dsimp only [williamsBTDeg]
    change Nat.log 2 SP.weightBound + 1 ≤
      (williamsBTU m allSyms.length (natSumList tops fun C => C.gates.length) tops.length) ^
        (2 ^ (1 + ((primePowerFactors m).length + 1) * (d + 7) + 1) - 1) at hwb_log
    exact le_trans hwb_log (Nat.pow_le_pow_left hU_le _)
  refine ⟨SS, SP.weightBound, hwb_le', by rw [hSS.1, hsum_eq]; exact hw_sum, ?_, ?_, fun w hw => ?_⟩
  · have hmul1 : (terms.map Prod.fst).sum * (B ^ SP.deg + 1) ≤ SP.weightBound * (B ^ _ + 1) :=
      Nat.mul_le_mul (by rw [hsum_eq]; exact hw_sum)
        (Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hdeg_le) 1)
    exact le_trans hSS.2.1 hmul1
  · intro g hg; dsimp only [SS, symOfWeightedAndSymToSymSym] at hg
    simp only [List.mem_flatMap, List.mem_replicate] at hg
    obtain ⟨pr, hpr, _, rfl⟩ := hg; unfold packedTermGate
    split_ifs with hall
    · have h1 := (andOfSymToSingleSym_spec B (by omega)
          (fun k : Fin pr.2.length => allSyms[pr.2[k.val]]'(hall _ (List.getElem_mem _)))
          (fun k => hB_gates _ (List.getElem_mem _))).1
      exact le_trans h1 (Nat.pow_le_pow_right (by omega) (le_trans (hterms_deg pr hpr) hdeg_le))
    · simp
  · unfold SymSymCircuit.evalWord; rw [hSS.2.2 (wordToFinVec (n := n) w)]
    let x := wordToFinVec (n := n) w; let y : Word := allSyms.map fun g => g.eval x
    have hy_len : y.length = allSyms.length := by simp [y]
    have hsp_ev : SP.evalWord y = G (tops.countP fun C => C.eval y) := hword y hy_len
    have hsum_terms : (terms.map fun pr => if pr.2.all (fun j => decide (j < allSyms.length) &&
          (allSyms.getD j (SymSubGate.constGate n false)).eval x) then pr.1 else 0).sum =
        SP.evalPolyMask (wordToMask y) := by
      unfold SymPlusCircuit.evalPolyMask WilliamsACC0Bridge.evalTermSumMask
      have hts_eq : ∀ ts : List SymTerm, (∀ t ∈ ts, t.mask < 2 ^ allSyms.length) →
          ((ts.map fun t => (t.weight, maskToIndexList allSyms.length t.mask)).map fun pr =>
            if pr.2.all (fun j => decide (j < allSyms.length) &&
              (allSyms.getD j (SymSubGate.constGate n false)).eval x) then pr.1 else 0).sum =
          ts.foldl (fun acc t =>
            acc + if monomialMask allSyms.length t.mask (wordToMask y) then t.weight else 0) 0 := by
        intro ts hts; induction ts with
        | nil => rfl
        | cons t rest ih =>
            have ht := hts t List.mem_cons_self
            have hrest := ih fun u hu => hts u (List.mem_cons_of_mem _ hu)
            have hall_eq : (maskToIndexList allSyms.length t.mask).all (fun j =>
                decide (j < allSyms.length) &&
                  (allSyms.getD j (SymSubGate.constGate n false)).eval x) =
                monomialMask allSyms.length t.mask (wordToMask y) := by
              rw [← maskToIndexList_all_iff allSyms.length t.mask ht y hy_len]
              have hall : ∀ j ∈ maskToIndexList allSyms.length t.mask,
                  (decide (j < allSyms.length) && (allSyms.getD j (SymSubGate.constGate n false)).eval x) =
                    (decide (j < allSyms.length) && lookup y j) := fun j hj => by
                have hj_lt := maskToIndexList_mem_lt allSyms.length t.mask j hj
                simp only [hj_lt, decide_true, Bool.true_and, list_getD_eval_eq_lookup allSyms x j hj_lt, y]
              exact Bool.eq_iff_iff.mpr ⟨fun h => List.all_eq_true.mpr fun j hj =>
                  (hall j hj) ▸ List.all_eq_true.mp h j hj,
                fun h => List.all_eq_true.mpr fun j hj => (hall j hj).symm ▸ List.all_eq_true.mp h j hj⟩
            have hfold_add : ∀ (l : List SymTerm) (init : Nat),
                l.foldl (fun acc u =>
                  acc + if monomialMask allSyms.length u.mask (wordToMask y) then u.weight else 0) init =
                init + l.foldl (fun acc u =>
                  acc + if monomialMask allSyms.length u.mask (wordToMask y) then u.weight else 0) 0 := by
              intro l; induction l with
              | nil => intro init; simp
              | cons u us ihu =>
                  intro init
                  have h1 := ihu (init + if monomialMask allSyms.length u.mask (wordToMask y) then u.weight else 0)
                  have h2 := ihu (if monomialMask allSyms.length u.mask (wordToMask y) then u.weight else 0)
                  simp only [List.foldl_cons, Nat.zero_add]; omega
            simp only [List.map_cons, List.sum_cons, List.foldl_cons, Nat.zero_add, hall_eq]
            rw [hfold_add rest _, hrest]
      exact hts_eq SP.terms (fun t ht => (SP.terms_wf t ht).1)
    rw [hsum_terms]; change SP.evalWord y = G (Cs.countP fun C => C.eval w); rw [hsp_ev]; congr 1
    have hy_flat : y = [] ++ (subRs.map fun R => R.syms.map fun g => g.eval x).flatten := by
      simp only [y, allSyms, List.nil_append]; clear * -
      induction subRs with | nil => rfl | cons R Rs ih => simp [List.map_cons, List.flatten_cons, ih]
    rw [hy_flat]
    have hcount_sub : ∀ (Ds : List (ACC0ThrCircuit m))
        (hDs : ∀ C ∈ Ds, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d),
        (Ds.pmap (fun C hC => castACC0OverSym hC.2.1 (acc0ThrToACC0Sym C hC.1)) hDs).countP
          (fun R => R.eval x) = Ds.countP (fun C => C.eval w) := by
      intro Ds hDs; induction Ds with
      | nil => rfl
      | cons C Cs' ih =>
          have hC' := hDs C List.mem_cons_self
          have hsp := acc0ThrToACC0Sym_spec C hC'.1
          have hcs := castACC0OverSym_spec hC'.2.1 (acc0ThrToACC0Sym C hC'.1)
          have hev_R : (castACC0OverSym hC'.2.1 (acc0ThrToACC0Sym C hC'.1)).eval x = C.eval w := by
            dsimp only [x]; rw [hcs.2.2.2.2 w]
            exact hsp.2.2.2.2.2 w (hw.trans hC'.2.1.symm)
          simp only [List.pmap, List.countP_cons, hev_R,
            ih fun D hD => hDs D (List.mem_cons_of_mem _ hD)]
    rw [← hcount_sub Cs hCs]
    have htops_eq_sub : tops.countP (fun C =>
          C.eval ([] ++ (subRs.map fun R => R.syms.map fun g => g.eval x).flatten)) =
        subRs.countP (fun R => R.eval x) := by
      have hcongr_idx : ∀ (k : Nat) (hk : k < tops.length),
          (tops[k]'hk).eval ([] ++ (subRs.map fun R => R.syms.map fun g => g.eval x).flatten) =
          (subRs[k]'(htops_len ▸ hk)).eval x := fun k hk => htops.2.2 x [] rfl k (htops_len ▸ hk)
      clear * - htops_len hcongr_idx
      have hgen : ∀ (as : List (ACC0Circuit m)) (bs : List (ACC0OverSymCircuit m n))
          (pa : ACC0Circuit m → Bool) (pb : ACC0OverSymCircuit m n → Bool) (hlen : as.length = bs.length),
          (∀ (k : Nat) (hk : k < as.length), pa (as[k]'hk) = pb (bs[k]'(hlen ▸ hk))) →
          as.countP pa = bs.countP pb := by
        intro as bs pa pb hlen hpt; induction as generalizing bs with
        | nil => cases bs with | nil => rfl | cons _ _ => simp at hlen
        | cons a as' iha => cases bs with
          | nil => simp at hlen
          | cons b bs' =>
              have h0 := hpt 0 (Nat.zero_lt_succ _); simp only [List.getElem_cons_zero] at h0
              have htl := iha bs' (Nat.succ.inj hlen) fun k hk => hpt (k + 1) (Nat.succ_lt_succ hk)
              simp only [List.countP_cons, h0, htl]
      exact hgen tops subRs _ _ htops_len hcongr_idx
    exact htops_eq_sub

/-- Single-circuit specialization of `williams14_sym_acc0_thr_to_sym_sym`: every well-formed
`n`-input `ACC0ThrCircuit m` (`2 ≤ m`, depth `≤ d`) compiles to an equivalent `SymSymCircuit n`. -/
theorem williams14_acc0_thr_to_sym_sym {m : Nat} (hm : 2 ≤ m) (n d : Nat)
    (C : ACC0ThrCircuit m) (hwf : C.WellFormed) (hvc : C.varCount = n) (hd : C.depth ≤ d) :
    let K := williamsSubK n
    let D_bt := williamsBTDeg m d (C.thrLayer.length * (2 * K))
      (C.thrLayer.length * claTotalGates K + C.top.gates.length) 1
    ∃ (SS : SymSymCircuit n) (W_sp : Nat),
      Nat.log 2 W_sp + 1 ≤ D_bt ∧
      SS.bottom.length ≤ W_sp ∧
      SS.wireCount ≤ W_sp * ((2 * n * (n + 1) + 1) ^ D_bt + 1) ∧
      ∀ w : Word, w.length = n → SS.evalWord w = C.eval w := by
  obtain ⟨SS, W_sp, hlog, hbl, hwc, _, hev⟩ :=
    williams14_sym_acc0_thr_to_sym_sym hm n d (fun c => decide (c = 1)) [C]
      (fun D hD => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hD; subst hD; exact ⟨hwf, hvc, hd⟩)
  refine ⟨SS, W_sp, ?_, hbl, ?_, fun w hw => ?_⟩
  · simpa [natSumList] using hlog
  · simpa [natSumList] using hwc
  · rw [hev w hw, List.countP_cons, List.countP_nil, Nat.zero_add]; cases C.eval w <;> rfl

end Williams14Lemma21

end PNP.Williams14ACC0ThrToSymSymCore
