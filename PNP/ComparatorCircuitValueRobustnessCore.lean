/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AKS83ComparatorAndHalverCore
import PNP.VLAndVNLSavitchNC2
import PNP.VLAndVNLWitnessingCore

/-!
# Comparator Circuit Value (`CCV`), Universal Comparator Circuits, & `CC` Robustness

This module formalizes Boolean fanout-1 comparator circuits `(x ∧ y, x ∨ y)` (`CCV`), the
uniform decision class `CC` (`InCC`), the search/function class `FCC` (`InFCC`), universal
comparator circuits (`Cook–Filmus–Lê '14`, *ACM TOCT* '14, `doi:10.1145/2635822`), `FCC`
composition closure, `AC⁰(CCV) = CC` and logspace robustness, `NL ⊆ CC ⊆ P`, and explicit
open frontier guards (`NL = CC`, `CC ⊆ NC`, `CC = P`).

## Attribution & Cross-Repository Notes

Prior-art designs in
[cslib-frontier](https://github.com/cslib-community/cslib-frontier) (`MonotoneCircuitValue/Completeness.lean`,
`StableMatching/*`), [formal-papers](https://github.com/google-deepmind/formal-papers)
(`SuperStableMatching.lean`, `MatchingMarket/*`), and
[EconCSLib](https://github.com/nikhgarg/EconCSLib) (`GS62CollegeAdmissions`) are gratefully
acknowledged without code duplication; this module suite directly addresses open complexity
targets in [atlas-lean](https://github.com/facebookresearch/atlas-lean)
(`WantedExt/Complexity/NPComplete/KidneyExchangeWanted.lean` and
`StableRoommatesWithTiesWanted.lean`).

## Main Sections

1. **Concrete Fanout-1 Comparator Circuits (`Section 1`):**
   Lifts `AKS83ComparatorAndHalverCore.CompLayer` and `CompNet` to `CompCircuit` and
   `MultiCompCircuit` over input literals `WireInit`, proving Hamming-weight conservation,
   `1`-Lipschitz Hamming distance, and the fanout-1 no-cloning theorem.
2. **Universal Comparator Circuits & Canonical `CCV` (`Section 2`):**
   Formalizes the 5-gate conditional comparator `condCompNet`, fixed-grid `GridCCV` encoding
   (`ccvWord`), and `univCompCircuit` (`Cook–Filmus–Lê '14`), proved exact on every
   `CompCircuit` within `(W, D)`.
3. **Dual-Rail Negation & `FCC` Composition (`Section 3`):**
   Proves `0`-gate wire-reversal negation `negCompCircuit` and parallel-replicated sequential
   composition `fccCompose`.
4. **Uniform `CC`, `FCC`, & `AC⁰(CCV) = CC` (`Section 4`):**
   Defines `V⁰`-uniform comparator specifications (`PureV0CCSpec`, `V0CCSpec`, `InCC`, `InFCC`),
   compiles `SigmaB0Form` formulas to comparator families, proves `fccCompose` uniform closure,
   and establishes `AC⁰(CCV) = CC`.
5. **Logspace Robustness & Subramanian's `NL ⊆ CC` (`Section 5`):**
   Compiles `GraphReachIn` and `NLMachine` into comparator circuits via memoized-DFS stable
   marriage and `condCompNet` edge gating (`inNL_subset_inCC`, `inL_subset_inCC`, logspace closure).
6. **`CC ⊆ P` & Open Frontier Guards (`Sections 6–7`):**
   Compiles every uniform comparator specification to `MCVSpec`, derives `InBM_P` via
   `v1_mcv_from_ind` and `v1_provablyDefinesLang_to_inBM_P`, and states `OpenNL_eq_CC`,
   `OpenCC_subset_NC`, and `OpenCC_eq_P`.
-/

set_option autoImplicit false

namespace PNP.ComparatorCircuitValueRobustnessCore

open PNP.AKS83ComparatorAndHalverCore
open PNP.VLVNLSecondOrder
open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open Finset

/-! ## Section 1: Fanout-1 Comparator Circuits Lifting `AKS83` (`CompLayer`, `CompNet`) -/

/-- Initial wire source for a Boolean fanout-1 comparator circuit: Boolean constant or input
literal `x[idx]` / `!x[idx]`. -/
inductive WireInit : Type where
  -- Constant Boolean wire (`false` or `true`).
  | const (b : Bool) : WireInit
  -- Positive input literal reading bit `idx` of the input word.
  | pos (idx : Nat) : WireInit
  -- Negated input literal reading `!x[idx]` of the input word.
  | neg (idx : Nat) : WireInit
  deriving DecidableEq, Repr

namespace WireInit

/-- Evaluates a `WireInit` source against binary input word `x : Word`. -/
def eval (x : Word) : WireInit → Bool
  | .const b => b
  | .pos idx => OracleCircuit.lookup x idx
  | .neg idx => !OracleCircuit.lookup x idx

/-- Negates a `WireInit` source (`const b ↦ const (!b)`, `pos k ↔ neg k`). -/
def negate : WireInit → WireInit
  | .const b => .const (!b)
  | .pos idx => .neg idx
  | .neg idx => .pos idx

/-- Checking whether a `WireInit` only references input bit indices `< varCount`. -/
def valid (varCount : Nat) : WireInit → Bool
  | .const _ => true
  | .pos idx => decide (idx < varCount)
  | .neg idx => decide (idx < varCount)

/-- Negating a `WireInit` complements its semantic evaluation on every word `x`. -/
@[simp] theorem eval_negate (x : Word) : ∀ w : WireInit, w.negate.eval x = !(w.eval x)
  | .const _ => rfl
  | .pos _ => rfl
  | .neg _ => (Bool.not_not _).symm

/-- Negating a `WireInit` preserves `valid varCount`. -/
@[simp] theorem valid_negate (vc : Nat) : ∀ w : WireInit, w.negate.valid vc = w.valid vc
  | .const _ => rfl
  | .pos _ => rfl
  | .neg _ => rfl

end WireInit

/-- Single-output Boolean fanout-1 comparator circuit built directly over `AKS83ComparatorAndHalverCore.CompNet`. -/
structure CompCircuit where
  -- Number of input bits (`x : Word` with `x.length = varCount`).
  varCount : Nat
  -- Total wire count `numWires > 0`.
  numWires : Nat
  -- Initializer for each wire `w : Fin numWires`.
  inits : Fin numWires → WireInit
  -- Sequence of parallel disjoint comparator layers (`CompLayer numWires`).
  net : CompNet numWires
  -- Designated output wire index.
  outWire : Fin numWires

/-- Multi-output Boolean fanout-1 comparator circuit (`FCC` concrete model). -/
structure MultiCompCircuit where
  -- Number of input bits.
  varCount : Nat
  -- Total wire count `numWires > 0`.
  numWires : Nat
  -- Initializer for each wire `w : Fin numWires`.
  inits : Fin numWires → WireInit
  -- Sequence of parallel disjoint comparator layers (`CompLayer numWires`).
  net : CompNet numWires
  -- Number of output bits.
  outLen : Nat
  -- Output wire index for each output bit `k : Fin outLen`.
  outWires : Fin outLen → Fin numWires

/-- Well-formedness of a `CompCircuit`: positive wire count and bounded literal indices. -/
def CompCircuit.WellFormed (C : CompCircuit) : Prop :=
  0 < C.numWires ∧ ∀ w : Fin C.numWires, (C.inits w).valid C.varCount = true

/-- Well-formedness of a `MultiCompCircuit`: positive wire count and bounded literal indices. -/
def MultiCompCircuit.WellFormed (C : MultiCompCircuit) : Prop :=
  0 < C.numWires ∧ ∀ w : Fin C.numWires, (C.inits w).valid C.varCount = true

/-- Initial Boolean wire vector of a `CompCircuit` on input word `x`. -/
def CompCircuit.initVec (C : CompCircuit) (x : Word) : Fin C.numWires → Bool := fun w => (C.inits w).eval x

/-- Final wire vector of a `CompCircuit` after applying `CompNet.eval`. -/
def CompCircuit.evalVec (C : CompCircuit) (x : Word) : Fin C.numWires → Bool := CompNet.eval C.net (C.initVec x)

/-- Boolean output of a `CompCircuit` on input word `x`. -/
def CompCircuit.eval (C : CompCircuit) (x : Word) : Bool := C.evalVec x C.outWire

/-- Total gate count of a `CompCircuit` (`CompNet.size`). -/
def CompCircuit.gateCount (C : CompCircuit) : Nat := CompNet.size C.net

/-- Initial Boolean wire vector of a `MultiCompCircuit` on input word `x`. -/
def MultiCompCircuit.initVec (C : MultiCompCircuit) (x : Word) : Fin C.numWires → Bool := fun w => (C.inits w).eval x

/-- Final wire vector of a `MultiCompCircuit` after applying `CompNet.eval`. -/
def MultiCompCircuit.evalVec (C : MultiCompCircuit) (x : Word) : Fin C.numWires → Bool :=
  CompNet.eval C.net (C.initVec x)

/-- Output word of length `C.outLen` produced by a `MultiCompCircuit` on `x`. -/
def MultiCompCircuit.eval (C : MultiCompCircuit) (x : Word) : Word :=
  (List.finRange C.outLen).map fun k => C.evalVec x (C.outWires k)

/-- Exact length of `(C : MultiCompCircuit).eval x` is `C.outLen`. -/
@[simp] theorem MultiCompCircuit.eval_length (C : MultiCompCircuit) (x : Word) :
    (C.eval x).length = C.outLen := by
  simp [MultiCompCircuit.eval]

/-- Looking up bit `k < C.outLen` in `(C : MultiCompCircuit).eval x` reads wire `C.outWires k`. -/
theorem MultiCompCircuit.eval_lookup (C : MultiCompCircuit) (x : Word) {k : Nat} (hk : k < C.outLen) :
    OracleCircuit.lookup (C.eval x) k = C.evalVec x (C.outWires ⟨k, hk⟩) := by
  dsimp only [MultiCompCircuit.eval, OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by simp [hk]), List.getElem_map, List.getElem_finRange]; rfl

/-- Forgetful conversion from `CompCircuit` to single-bit `MultiCompCircuit`. -/
def CompCircuit.toMulti (C : CompCircuit) : MultiCompCircuit where
  varCount := C.varCount
  numWires := C.numWires
  inits := C.inits
  net := C.net
  outLen := 1
  outWires := fun _ => C.outWire

/-- On `Bool`, `min a b` coincides with Boolean conjunction `a && b`. -/
@[simp] theorem bool_min_eq_and (a b : Bool) : min a b = (a && b) := by cases a <;> cases b <;> decide

/-- On `Bool`, `max a b` coincides with Boolean disjunction `a || b`. -/
@[simp] theorem bool_max_eq_or (a b : Bool) : max a b = (a || b) := by cases a <;> cases b <;> decide

/-- Boolean semantics of an `AKS83` `CompLayer` on `v : Fin n → Bool`: every active pair
`(i, j)` with `i < j` outputs `(v i && v j, v i || v j)`. -/
theorem compLayer_eval_bool {n : Nat} (L : CompLayer n) (v : Fin n → Bool) (i : Fin n) : L.eval v i =
      let j := L.partner i
      if i < j then (v i && v j)
      else if j < i then (v j || v i)
      else v i := by
  dsimp only [CompLayer.eval]; split_ifs <;> simp

/-- Network concatenation distributes over `CompNet.eval`. -/
@[simp] theorem compNet_eval_append {n : Nat} (N₁ N₂ : CompNet n) (v : Fin n → Bool) :
    CompNet.eval (N₁ ++ N₂) v = CompNet.eval N₂ (CompNet.eval N₁ v) := by
  dsimp only [CompNet.eval]; exact List.foldl_append

/-- Lifting `CompNet.eval_eq_comp_perm` to Boolean wire vectors: every `CompNet` computes a
data-dependent permutation of its input wires. -/
theorem compNet_eval_eq_comp_perm {n : Nat} (N : CompNet n) (v : Fin n → Bool) :
    ∃ π : Equiv.Perm (Fin n), CompNet.eval N v = v ∘ π :=
  CompNet.eval_eq_comp_perm N v

/-- Every `CompNet` is monotone in its input Boolean wire vector. -/
theorem compNet_eval_monotone {n : Nat} (N : CompNet n) {u v : Fin n → Bool}
    (huv : ∀ i : Fin n, u i ≤ v i) : ∀ i : Fin n, CompNet.eval N u i ≤ CompNet.eval N v i := by
  induction N generalizing u v with
  | nil => simpa [CompNet.eval] using huv
  | cons L rest ih =>
      intro i; rw [CompNet.eval_cons, CompNet.eval_cons]; refine ih (fun k => ?_) i
      rw [compLayer_eval_bool, compLayer_eval_bool]; dsimp only; split_ifs
      · have h1 := huv k; have h2 := huv (L.partner k); cases hvk : v k <;> cases hvp : v (L.partner k) <;>
          cases huk : u k <;> cases hup : u (L.partner k) <;> simp_all
      · have h1 := huv (L.partner k); have h2 := huv k; cases hvk : v k <;> cases hvp : v (L.partner k) <;>
          cases huk : u k <;> cases hup : u (L.partner k) <;> simp_all
      · exact huv k

/-- Hamming weight (number of `true` wires) of a Boolean wire vector `v : Fin n → Bool`. -/
def wireWeight {n : Nat} (v : Fin n → Bool) : Nat := (Finset.univ.filter fun i : Fin n => v i = true).card

/-- Every `CompLayer` preserves total Hamming weight via `inducedPerm`. -/
theorem compLayer_wireWeight_eq {n : Nat} (L : CompLayer n) (v : Fin n → Bool) :
    wireWeight (L.eval v) = wireWeight v := by
  let π := L.inducedPerm v; have hperm := L.eval_eq_comp_inducedPerm v; dsimp only [wireWeight]
  refine Finset.card_bij (fun i _ => π i) ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rw [hperm] at hi; exact hi
  · intro i₁ _ i₂ _ heq; exact π.injective heq
  · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨π.symm j, ?_, π.apply_symm_apply j⟩
    rw [hperm, Function.comp_apply, π.apply_symm_apply]; exact hj

/-- Every `CompNet` (and hence every fanout-1 comparator circuit) preserves total Hamming
weight of its wire vector. -/
theorem compNet_wireWeight_eq {n : Nat} (N : CompNet n) (v : Fin n → Bool) :
    wireWeight (CompNet.eval N v) = wireWeight v := by
  induction N generalizing v with
  | nil => rfl
  | cons L rest ih => rw [CompNet.eval_cons, ih (L.eval v), compLayer_wireWeight_eq L v]

/-- Hamming distance (number of differing wire positions) between two Boolean wire vectors. -/
def hammingDist {n : Nat} (u v : Fin n → Bool) : Nat := (Finset.univ.filter fun i : Fin n => u i ≠ v i).card
private def bitDiff {n : Nat} (u v : Fin n → Bool) (i : Fin n) : Nat :=
  if u i = v i then 0 else 1
private theorem hammingDist_eq_sum {n : Nat} (u v : Fin n → Bool) : hammingDist u v = ∑ i : Fin n, bitDiff u v i := by
  dsimp only [hammingDist, bitDiff]; rw [Finset.card_filter]; refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : u i = v i <;> simp [h]
private theorem two_mul_bitDiff_le_of_pair (ua ub va vb : Bool) : (if (ua && ub) = (va && vb) then (0 : Nat) else 1) +
      (if (ua || ub) = (va || vb) then (0 : Nat) else 1) ≤
      (if ua = va then 0 else 1) + (if ub = vb then 0 else 1) := by
  cases ua <;> cases ub <;> cases va <;> cases vb <;> decide

/-- Every `CompLayer` is `1`-Lipschitz under Hamming distance: changing `k` input wires
changes at most `k` output wires. -/
theorem compLayer_hammingDist_le {n : Nat} (L : CompLayer n) (u v : Fin n → Bool) :
    hammingDist (L.eval u) (L.eval v) ≤ hammingDist u v := by
  rw [hammingDist_eq_sum, hammingDist_eq_sum]; let π : Equiv.Perm (Fin n) := L.involutive.toPerm L.partner
  have hsum_out :
      ∑ i : Fin n, bitDiff (L.eval u) (L.eval v) (L.partner i) = ∑ i : Fin n, bitDiff (L.eval u) (L.eval v) i := by
    simpa [π] using Equiv.sum_comp π (fun i => bitDiff (L.eval u) (L.eval v) i)
  have hsum_in :
      ∑ i : Fin n, bitDiff u v (L.partner i) = ∑ i : Fin n, bitDiff u v i := by
    simpa [π] using Equiv.sum_comp π (fun i => bitDiff u v i)
  suffices h2 :
      2 * (∑ i : Fin n, bitDiff (L.eval u) (L.eval v) i) ≤ 2 * (∑ i : Fin n, bitDiff u v i) by
    omega
  rw [Nat.two_mul, Nat.two_mul]
  conv_lhs => rhs; rw [← hsum_out]
  conv_rhs => rhs; rw [← hsum_in]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_
  dsimp only [bitDiff]
  rw [compLayer_eval_bool L u i, compLayer_eval_bool L v i,
      compLayer_eval_bool L u (L.partner i), compLayer_eval_bool L v (L.partner i)]
  have hinv : L.partner (L.partner i) = i := L.involutive i; by_cases h1 : i < L.partner i
  · have h2 : ¬ L.partner i < i := Nat.not_lt.mpr (le_of_lt h1); simp only [h1, h2, hinv, ↓reduceIte]
    exact two_mul_bitDiff_le_of_pair (u i) (u (L.partner i)) (v i) (v (L.partner i))
  · by_cases h2 : L.partner i < i
    · have h1' : ¬ i < L.partner i := h1; simp only [h1', h2, hinv, ↓reduceIte]
      have hp := two_mul_bitDiff_le_of_pair (u (L.partner i)) (u i) (v (L.partner i)) (v i); omega
    · have heq : L.partner i = i := Fin.ext (by
        have ha : ¬ i.1 < (L.partner i).1 := by simpa only [Fin.lt_def] using h1
        have hb : ¬ (L.partner i).1 < i.1 := by simpa only [Fin.lt_def] using h2
        omega)
      simp only [heq, lt_irrefl, ↓reduceIte]; exact le_rfl

/-- Every `CompNet` is `1`-Lipschitz under Hamming distance. -/
theorem compNet_hammingDist_le {n : Nat} (N : CompNet n) (u v : Fin n → Bool) :
    hammingDist (CompNet.eval N u) (CompNet.eval N v) ≤ hammingDist u v := by
  induction N generalizing u v with
  | nil => exact le_rfl
  | cons L rest ih =>
      rw [CompNet.eval_cons, CompNet.eval_cons]
      exact Nat.le_trans (ih (L.eval u) (L.eval v)) (compLayer_hammingDist_le L u v)

/-- Helper identity relating Hamming weight and positive/negative flip counts between two wire vectors. -/
private theorem wireWeight_balance {n : Nat} (u v : Fin n → Bool) :
    let posSet := Finset.univ.filter fun i : Fin n => u i = false ∧ v i = true
    let negSet := Finset.univ.filter fun i : Fin n => u i = true ∧ v i = false
    wireWeight v + negSet.card = wireWeight u + posSet.card ∧
    posSet.card + negSet.card = hammingDist u v := by
  intro posSet negSet
  let eqSet := Finset.univ.filter fun i : Fin n => u i = true ∧ v i = true
  have hu_card : wireWeight u = eqSet.card + negSet.card := by
    dsimp only [wireWeight]; rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [eqSet, negSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases h1 : u i <;> cases h2 : v i <;> decide
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.2] at h2; exact Bool.noConfusion h2.2
  have hv_card : wireWeight v = eqSet.card + posSet.card := by
    dsimp only [wireWeight]; rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [eqSet, posSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases h1 : u i <;> cases h2 : v i <;> decide
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.1] at h2; exact Bool.noConfusion h2.1
  have hhd : hammingDist u v = posSet.card + negSet.card := by
    dsimp only [hammingDist]; rw [← Finset.card_union_of_disjoint]
    · congr 1; ext i; simp only [posSet, negSet, Finset.mem_union, Finset.mem_filter,
        Finset.mem_univ, true_and]
      cases h1 : u i <;> cases h2 : v i <;> decide
    · rw [Finset.disjoint_filter]; intro i _ h1 h2; rw [h1.1] at h2; exact Bool.noConfusion h2.1
  refine ⟨by omega, hhd.symm⟩

/-- **Fanout-1 Comparator No-Cloning Theorem:**
Starting from constants plus at most one `(z, ¬z)` dual-rail pair (so flipping `z` flips at most
`2` input wires and preserves total Hamming weight), no `CompNet` can produce two distinct
output wires `a ≠ b` that both output `z`. -/
theorem compNet_no_cloning {n : Nat} (N : CompNet n) (u v : Fin n → Bool)
    (hwt : wireWeight u = wireWeight v) (hdist : hammingDist u v ≤ 2) :
    ∀ a b : Fin n, a ≠ b →
      ¬ ((CompNet.eval N u a = false ∧ CompNet.eval N v a = true) ∧
         (CompNet.eval N u b = false ∧ CompNet.eval N v b = true)) := by
  intro a b hab ⟨ha, hb⟩
  have hwt' : wireWeight (CompNet.eval N u) = wireWeight (CompNet.eval N v) := by
    rw [compNet_wireWeight_eq, compNet_wireWeight_eq, hwt]
  have hdist' : hammingDist (CompNet.eval N u) (CompNet.eval N v) ≤ 2 :=
    Nat.le_trans (compNet_hammingDist_le N u v) hdist
  have hbal := wireWeight_balance (CompNet.eval N u) (CompNet.eval N v)
  let posSet := Finset.univ.filter fun i : Fin n => CompNet.eval N u i = false ∧ CompNet.eval N v i = true
  have hpos_ge : 2 ≤ posSet.card := by
    have hsub : ({a, b} : Finset (Fin n)) ⊆ posSet := by
      intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · simpa [posSet] using ha
      · simpa [posSet] using hb
    have hcard2 : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab; have hle := Finset.card_le_card hsub
    omega
  change wireWeight (CompNet.eval N v) + _ = wireWeight (CompNet.eval N u) + posSet.card ∧
      posSet.card + _ = hammingDist (CompNet.eval N u) (CompNet.eval N v) at hbal
  omega

/-- Wraps `AKS83ComparatorAndHalverCore.canonicalEpsHalver` directly as a concrete `CompNet`
inside a `CompCircuit` family, certifying wire count preservation. -/
theorem canonicalEpsHalver_as_compCircuit (r s : Nat) (hr : 1 ≤ r) (outW : Fin (2 * s)) :
    let net := canonicalEpsHalver r s hr
    let C : CompCircuit := {
      varCount := 2 * s
      numWires := 2 * s
      inits := fun w => .pos w.1
      net := net
      outWire := outW
    }
    ∀ x : Word, wireWeight (C.evalVec x) = wireWeight (C.initVec x) := by
  intro net C x; exact compNet_wireWeight_eq C.net (C.initVec x)

/-! ## Section 2: 5-Gate `condCompNet`, `GridCCV`, & Universal Comparator Circuits (`Cook–Filmus–Lê '14`) -/

/-- Builds a single-pair `CompLayer n` from raw `Nat` endpoints `(i, j)` (`Equiv.swap`). -/
def pairLayer (n i j : Nat) : CompLayer n :=
  if hi : i < n then
    if hj : j < n then CompLayer.single ⟨i, hi⟩ ⟨j, hj⟩
    else CompLayer.id n
  else CompLayer.id n

/-- 5-gate conditional comparator gadget (`Cook–Filmus–Lê '14`) on ordered wires
`wS < wA < wB < wNS`:
- Computes `(if s then a && b else a)` in place on wire `wA` and
  `(if s then a || b else b)` in place on wire `wB` when `v[wS] = s` and `v[wNS] = !s`.
- Returns `false` on `wS` and `true` on `wNS`. -/
def condCompNet (n wS wA wB wNS : Nat) : CompNet n :=
  [ pairLayer n wA wNS,
    pairLayer n wB wNS,
    pairLayer n wS wB,
    pairLayer n wS wA,
    pairLayer n wB wNS ]
private theorem eval_pairLayer_of_lt {n a b : Nat} (ha : a < n) (hb : b < n) (hab : a < b) (v : Fin n → Bool) :
    (pairLayer n a b).eval v = fun k =>
      if k.1 = a then (v ⟨a, ha⟩ && v ⟨b, hb⟩)
      else if k.1 = b then (v ⟨a, ha⟩ || v ⟨b, hb⟩)
      else v k := by
  funext k; dsimp only [pairLayer]
  simp only [ha, hb, ↓reduceDIte, compLayer_eval_bool, CompLayer.single, Equiv.swap_apply_def]
  by_cases hka : k = ⟨a, ha⟩
  · subst hka; have hlt : (⟨a, ha⟩ : Fin n) < ⟨b, hb⟩ := (by rw [Fin.lt_def]; exact hab); simp [hlt]
  · by_cases hkb : k = ⟨b, hb⟩
    · subst hkb
      have hne : (⟨b, hb⟩ : Fin n) ≠ ⟨a, ha⟩ := by intro h; have := congrArg Fin.val h; dsimp at this; omega
      have hlt : (⟨a, ha⟩ : Fin n) < ⟨b, hb⟩ := by rw [Fin.lt_def]; exact hab
      have hnot : ¬ (⟨b, hb⟩ : Fin n) < ⟨a, ha⟩ := fun h => Nat.lt_asymm hab (Fin.lt_def.mp h)
      have hba : (b = a) ↔ False := iff_false_intro (Nat.ne_of_gt hab); simp [hne, hlt, hnot, hba]
    · have h1 : k.1 ≠ a := fun h => hka (Fin.ext h)
      have h2 : k.1 ≠ b := fun h => hkb (Fin.ext h)
      simp [hka, hkb, h1, h2]

/-- Correctness of the 5-gate `condCompNet` on arbitrary wire counts `n` and ordered distinct
wires `wS < wA < wB < wNS < n`: preserves every other wire `k ∉ {wS, wA, wB, wNS}` and
updates `(wA, wB)` conditionally on `v wS` (with `v wNS = !(v wS)`). -/
theorem condCompNet_eval {n wS wA wB wNS : Nat} (hSA : wS < wA) (hAB : wA < wB) (hBNS : wB < wNS) (hNS : wNS < n)
    (v : Fin n → Bool) {s : Bool}
    (hs : v ⟨wS, by omega⟩ = s) (hns : v ⟨wNS, hNS⟩ = !s) :
    let out := CompNet.eval (condCompNet n wS wA wB wNS) v
    out ⟨wA, by omega⟩ = (if s then (v ⟨wA, by omega⟩ && v ⟨wB, by omega⟩) else v ⟨wA, by omega⟩) ∧
    out ⟨wB, by omega⟩ = (if s then (v ⟨wA, by omega⟩ || v ⟨wB, by omega⟩) else v ⟨wB, by omega⟩) ∧
    out ⟨wS, by omega⟩ = false ∧
    out ⟨wNS, hNS⟩ = true ∧
    ∀ k : Fin n, k.1 ≠ wS → k.1 ≠ wA → k.1 ≠ wB → k.1 ≠ wNS → out k = v k := by
  have hS : wS < n := (by omega); have hA : wA < n := (by omega); have hB : wB < n := by omega
  dsimp only [condCompNet, CompNet.eval, List.foldl_cons, List.foldl_nil]
  rw [eval_pairLayer_of_lt hA hNS (by omega), eval_pairLayer_of_lt hB hNS hBNS,
      eval_pairLayer_of_lt hS hB (by omega), eval_pairLayer_of_lt hS hA hSA,
      eval_pairLayer_of_lt hB hNS hBNS]
  have hne : wA ≠ wS ∧ wA ≠ wB ∧ wA ≠ wNS ∧ wB ≠ wA ∧ wB ≠ wNS ∧ wB ≠ wS ∧
      wS ≠ wA ∧ wS ≠ wB ∧ wS ≠ wNS ∧ wNS ≠ wA ∧ wNS ≠ wB ∧ wNS ≠ wS := by omega
  refine ⟨?_, ?_, ?_, ?_, fun k hkS hkA hkB hkNS => ?_⟩
  · simp only [hne, ↓reduceIte, hs, hns]; cases s <;> cases v ⟨wA, hA⟩ <;> cases v ⟨wB, hB⟩ <;> decide
  · simp only [hne, ↓reduceIte, hs, hns]; cases s <;> cases v ⟨wA, hA⟩ <;> cases v ⟨wB, hB⟩ <;> decide
  · simp only [hne, ↓reduceIte, hs, hns]; cases s <;> cases v ⟨wA, hA⟩ <;> cases v ⟨wB, hB⟩ <;> decide
  · simp only [hne, ↓reduceIte, hs, hns]; cases s <;> cases v ⟨wA, hA⟩ <;> cases v ⟨wB, hB⟩ <;> decide
  · simp only [hkS, hkA, hkB, hkNS, ↓reduceIte]

/-- Number of strictly ordered wire pairs `(i, j)` with `i < j < W`. -/
def pairCount (W : Nat) : Nat := W * (W - 1) / 2

/-- Ordered enumeration of all wire pairs `(i, j)` with `i < j < W`. -/
def orderedPairs (W : Nat) : List (Nat × Nat) :=
  (List.range W).flatMap fun i => (List.range (W - i - 1)).map fun d => (i, i + 1 + d)
private theorem range_succ_eq_cons_map : ∀ n : Nat, List.range (n + 1) = 0 :: (List.range n).map Nat.succ
  | 0 => rfl
  | k + 1 => by
      have ih := range_succ_eq_cons_map k
      conv_lhs => rw [List.range_succ, ih]
      conv_rhs => rw [List.range_succ, List.map_append, List.map_singleton]
      rfl

/-- Length of `orderedPairs W` is `W * (W - 1) / 2`. -/
theorem orderedPairs_length : ∀ W : Nat, (orderedPairs W).length = W * (W - 1) / 2 := by
  intro W; dsimp only [orderedPairs]; rw [List.length_flatMap]
  have hsum : ∀ n : Nat,
      ((List.range n).map fun i => (List.range (n - i - 1)).length).sum = n * (n - 1) / 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        have hstep : (List.range (n + 1)).map (fun i => n + 1 - i - 1) =
            n :: (List.range n).map (fun i => n - i - 1) := by
          rw [range_succ_eq_cons_map n, List.map_cons, List.map_map]; congr 1
          refine List.map_congr_left fun x _ => by dsimp; omega
        simp only [List.length_range] at ih ⊢; rw [hstep, List.sum_cons, ih]; have hsub : n + 1 - 1 = n := by omega
        rw [hsub]
        have hmul : (n + 1) * n = n * (n - 1) + 2 * n := by
          cases n with
          | zero => rfl
          | succ k => simp only [Nat.succ_sub_one]; ring
        calc n + n * (n - 1) / 2
            = n * (n - 1) / 2 + n := Nat.add_comm _ _
          _ = (n * (n - 1) + 2 * n) / 2 := (Nat.add_mul_div_left _ n (by decide)).symm
          _ = (n + 1) * n / 2 := by rw [← hmul]
  simpa [Function.comp] using hsum W

/-- Every `(i, j) ∈ orderedPairs W` satisfies `i < j ∧ j < W`. -/
theorem mem_orderedPairs_iff (W : Nat) (p : Nat × Nat) : p ∈ orderedPairs W ↔ p.1 < p.2 ∧ p.2 < W := by
  dsimp only [orderedPairs]; simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, d, hd, hEq⟩
    subst hEq; exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩
    refine ⟨p.1, by omega, p.2 - p.1 - 1, by omega, ?_⟩
    exact Prod.ext rfl (by omega)

/-- Fixed-parameter universal comparator circuit `univCompCircuit W D outW`:
Takes `D * pairCount W` selector bits `s` followed by `W` initial wire values `init`,
and evaluates ANY `CompCircuit` of width `W` and `D` layers. -/
def univCompCircuit (W D outW : Nat) : CompCircuit :=
  let P := pairCount W; let selCount := D * P; let totalWires := selCount + max W 1 + selCount; let wBase := selCount
  let nsBase := selCount + max W 1
  let inits : Fin totalWires → WireInit := fun idx =>
    if idx.1 < wBase then .pos idx.1
    else if idx.1 < nsBase then .pos (selCount + (idx.1 - wBase))
    else .neg (idx.1 - nsBase)
  let pairs := orderedPairs W
  let layerGateNets (t : Nat) : CompNet totalWires :=
    (pairs.zipIdx).flatMap fun ((i, j), pIdx) =>
      let gIdx := t * P + pIdx
      if gIdx < selCount then condCompNet totalWires gIdx (wBase + i) (wBase + j) (nsBase + gIdx)
      else []
  let fullNet : CompNet totalWires := (List.range D).flatMap layerGateNets
  { varCount := selCount + W
    numWires := totalWires
    inits := inits
    net := fullNet
    outWire := ⟨wBase + min outW (max W 1 - 1), by omega⟩ }

/-- Total wire count of `univCompCircuit W D outW` is `2 * D * pairCount W + max W 1`. -/
theorem univCompCircuit_numWires (W D outW : Nat) :
    (univCompCircuit W D outW).numWires = 2 * (D * pairCount W) + max W 1 := by
  dsimp only [univCompCircuit]; omega

/-- Encodes `(net : CompNet W, init : Fin W → Bool)` into the selector+input word
consumed by `univCompCircuit W D outW`. -/
def encodeUnivInput (W D : Nat) (net : CompNet W) (init : Fin W → Bool) : Word :=
  let selWord := (List.range D).flatMap fun t =>
    (orderedPairs W).map fun (i, j) =>
      match net[t]? with
      | none => false
      | some L =>
          if hi : i < W then
            if hj : j < W then decide (L.partner ⟨i, hi⟩ = ⟨j, hj⟩)
            else false
          else false
  selWord ++ (List.finRange W).map init

/-- Length of `encodeUnivInput W D net init` is `D * pairCount W + W`. -/
theorem encodeUnivInput_length (W D : Nat) (net : CompNet W) (init : Fin W → Bool) :
    (encodeUnivInput W D net init).length = D * pairCount W + W := by
  dsimp only [encodeUnivInput, Word, pairCount]; rw [List.length_append, List.length_flatMap]
  simp [orderedPairs_length]
private theorem orderedPairs_nodup (W : Nat) : (orderedPairs W).Nodup := by
  dsimp only [orderedPairs]; rw [List.nodup_flatMap]; refine ⟨fun i _ => ?_, ?_⟩
  · exact (List.nodup_range).map fun d₁ d₂ h => by injection h; omega
  · have hpw : (List.range W).Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp List.nodup_range; refine hpw.imp ?_
    intro i j hij p hp1 hp2; simp only [List.mem_map, List.mem_range] at hp1 hp2
    rcases hp1 with ⟨d₁, _, rfl⟩
    rcases hp2 with ⟨d₂, _, h2⟩
    injection h2 with h1 _
    exact hij h1.symm
private def applyPairIf {W : Nat} (L : CompLayer W) (v : Fin W → Bool) (p : Nat × Nat) : Fin W → Bool :=
  if hi : p.1 < W then
    if hj : p.2 < W then
      if p.1 < p.2 ∧ L.partner ⟨p.1, hi⟩ = ⟨p.2, hj⟩ then
        fun k =>
          if k.1 = p.1 then (v ⟨p.1, hi⟩ && v ⟨p.2, hj⟩)
          else if k.1 = p.2 then (v ⟨p.1, hi⟩ || v ⟨p.2, hj⟩)
          else v k
      else v
    else v
  else v
private theorem foldl_applyPairIf_spec {W : Nat} (L : CompLayer W) : ∀ (ps : List (Nat × Nat)), ps.Nodup →
      (∀ p ∈ ps, p.1 < p.2 ∧ p.2 < W) →
      ∀ (v : Fin W → Bool) (i : Fin W),
        (ps.foldl (applyPairIf L) v) i =
          let j := L.partner i
          if i < j then
            if (i.1, j.1) ∈ ps then (v i && v j) else v i
          else if j < i then
            if (j.1, i.1) ∈ ps then (v j || v i) else v i
          else v i
  | [], _, _, v, i => by simp
  | (a, b) :: tl, hnd, hps, v, i => by
      have ⟨hnotmem, hnd_tl⟩ := List.nodup_cons.mp hnd; have hab_b : a < b ∧ b < W := hps (a, b) (by simp)
      have haW : a < W := (by omega); have hbW : b < W := hab_b.2; simp only [List.foldl_cons]
      rw [foldl_applyPairIf_spec L tl hnd_tl (fun p hp => hps p (by simp [hp]))]; dsimp only [applyPairIf]
      have hinv : ∀ {x y : Fin W}, L.partner x = y → L.partner y = x := fun h => by rw [← h, L.involutive]
      by_cases hmatch : L.partner ⟨a, haW⟩ = ⟨b, hbW⟩
      · have hpart_b : L.partner ⟨b, hbW⟩ = ⟨a, haW⟩ := hinv hmatch
        simp only [haW, hbW, hab_b.1, hmatch, and_self, ↓reduceDIte, ↓reduceIte]; by_cases h1 : i < L.partner i
        · by_cases hia : i.1 = a
          · have hi_eq : i = ⟨a, haW⟩ := Fin.ext hia; have hj_eq : (L.partner i).1 = b := by rw [hi_eq, hmatch]
            have hnot_tl : (i.1, (L.partner i).1) ∉ tl := fun hm => hnotmem (by rwa [← hia, ← hj_eq])
            simp only [h1, ↓reduceIte, show ((i.1, (L.partner i).1) ∈ (a, b) :: tl) = True by simp [hia, hj_eq],
              eq_false hnot_tl]; rw [hi_eq, hmatch]; simp
          · have hne : (i.1, (L.partner i).1) ≠ (a, b) := fun h => hia (congrArg Prod.fst h)
            have hi_ne_b : i.1 ≠ b := fun h => by
              have := h1; rw [show i = ⟨b, hbW⟩ from Fin.ext h, hpart_b, Fin.lt_def] at this; dsimp at this; omega
            have hj_ne_b : (L.partner i).1 ≠ b := fun h => hia (congrArg Fin.val
              (show i = ⟨a, haW⟩ by rw [← L.involutive i, show L.partner i = ⟨b, hbW⟩ from Fin.ext h, hpart_b]))
            have hj_ne_a : (L.partner i).1 ≠ a := fun h => hi_ne_b (congrArg Fin.val
              (show i = ⟨b, hbW⟩ by rw [← L.involutive i, show L.partner i = ⟨a, haW⟩ from Fin.ext h, hmatch]))
            simp only [h1, ↓reduceIte, List.mem_cons, hne, false_or, hia, hi_ne_b, hj_ne_a, hj_ne_b]
        · by_cases h2 : L.partner i < i
          · by_cases hib : i.1 = b
            · have hi_eq : i = ⟨b, hbW⟩ := Fin.ext hib; have hj_eq : (L.partner i).1 = a := by rw [hi_eq, hpart_b]
              have hnot_tl : ((L.partner i).1, i.1) ∉ tl := fun hm => hnotmem (by rwa [← hj_eq, ← hib])
              simp only [h1, h2, ↓reduceIte, show (((L.partner i).1, i.1) ∈ (a, b) :: tl) = True by simp [hj_eq, hib],
                eq_false hnot_tl]; rw [hi_eq, hpart_b]; simp [show b ≠ a by omega]
            · have hne : ((L.partner i).1, i.1) ≠ (a, b) := fun h => hib (congrArg Prod.snd h)
              have hi_ne_a : i.1 ≠ a := fun h => by
                have := h2; rw [show i = ⟨a, haW⟩ from Fin.ext h, hmatch, Fin.lt_def] at this; dsimp at this; omega
              have hj_ne_a : (L.partner i).1 ≠ a := fun h => hib (congrArg Fin.val
                (show i = ⟨b, hbW⟩ by rw [← L.involutive i, show L.partner i = ⟨a, haW⟩ from Fin.ext h, hmatch]))
              have hj_ne_b : (L.partner i).1 ≠ b := fun h => hi_ne_a (congrArg Fin.val
                (show i = ⟨a, haW⟩ by rw [← L.involutive i, show L.partner i = ⟨b, hbW⟩ from Fin.ext h, hpart_b]))
              simp only [h1, h2, ↓reduceIte, List.mem_cons, hne, false_or, hi_ne_a, hib, hj_ne_a, hj_ne_b]
          · have hfix : L.partner i = i := Fin.ext (by
              have ha' : ¬ i.1 < (L.partner i).1 := by simpa only [Fin.lt_def] using h1
              have hb' : ¬ (L.partner i).1 < i.1 := by simpa only [Fin.lt_def] using h2
              omega)
            have hi_ne_a : i.1 ≠ a := fun h => by
              have h0 := congrArg Fin.val
                (hfix.symm.trans (show L.partner i = ⟨b, hbW⟩ by rw [show i = ⟨a, haW⟩ from Fin.ext h, hmatch]))
              dsimp at h0; omega
            have hi_ne_b : i.1 ≠ b := fun h => by
              have h0 := congrArg Fin.val
                (hfix.symm.trans (show L.partner i = ⟨a, haW⟩ by rw [show i = ⟨b, hbW⟩ from Fin.ext h, hpart_b]))
              dsimp at h0; omega
            simp [h1, h2, hi_ne_a, hi_ne_b]
      · simp only [haW, hbW, hmatch, and_false, ↓reduceDIte, ↓reduceIte]; by_cases h1 : i < L.partner i
        · have hne : (i.1, (L.partner i).1) ≠ (a, b) := fun heq => hmatch (by
            rw [← show i = ⟨a, haW⟩ from Fin.ext (congrArg Prod.fst heq)]; exact Fin.ext (congrArg Prod.snd heq))
          simp [h1, hne]
        · by_cases h2 : L.partner i < i
          · have hne : ((L.partner i).1, i.1) ≠ (a, b) := fun heq => hmatch (by
              rw [← show L.partner i = ⟨a, haW⟩ from Fin.ext (congrArg Prod.fst heq), L.involutive]
              exact Fin.ext (congrArg Prod.snd heq))
            simp [h1, h2, hne]
          · simp [h1, h2]
private theorem foldl_applyPairIf_orderedPairs {W : Nat} (L : CompLayer W) (v : Fin W → Bool) :
    (orderedPairs W).foldl (applyPairIf L) v = L.eval v := by
  funext i
  rw [foldl_applyPairIf_spec L (orderedPairs W) (orderedPairs_nodup W)
    (fun p hp => (mem_orderedPairs_iff W p).mp hp) v i, compLayer_eval_bool]
  by_cases h1 : i < L.partner i
  · have hmem : (i.1, (L.partner i).1) ∈ orderedPairs W :=
      (mem_orderedPairs_iff W _).mpr ⟨h1, (L.partner i).2⟩
    simp [h1, hmem]
  · by_cases h2 : L.partner i < i
    · have hmem : ((L.partner i).1, i.1) ∈ orderedPairs W :=
        (mem_orderedPairs_iff W _).mpr ⟨h2, i.2⟩
      simp [h1, h2, hmem]
    · simp [h1, h2]
private theorem getElem?_flatMap_constLen {β : Type*} (f : Nat → List β) (P : Nat) (hf : ∀ k, (f k).length = P) :
    ∀ (n k : Nat), k < n * P → GetElem?.getElem? ((List.range n).flatMap f) k = GetElem?.getElem? (f (k / P)) (k % P)
  | 0, _, hk => by simp at hk
  | n + 1, k, hk => by
      have hP : 0 < P := by
        cases P with
        | zero => simp at hk
        | succ _ => exact Nat.zero_lt_succ _
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen : ((List.range n).flatMap f).length = n * P := by
        rw [List.length_flatMap]; simp [hf, List.length_range]
      by_cases hlt : k < n * P
      · rw [List.getElem?_append_left (by omega), getElem?_flatMap_constLen f P hf n k hlt]
      · have hge : n * P ≤ k := (by omega); have hkP : k < n * P + P := by simpa [Nat.succ_mul] using hk
        rw [List.getElem?_append_right (by omega), hlen]
        have hdiv : k / P = n := by
          have h1 : k / P < n + 1 := Nat.div_lt_of_lt_mul (by linarith); have h2 : n ≤ k / P := calc
            n = n * P / P := (Nat.mul_div_cancel n hP).symm
            _ ≤ k / P := Nat.div_le_div_right (by linarith)
          omega
        have hmod : k % P = k - n * P := by have := Nat.div_add_mod k P; rw [hdiv, Nat.mul_comm P n] at this; omega
        rw [hdiv, hmod]
private theorem mul_add_lt_mul {a b c d : Nat} (ha : a < b) (hc : c < d) : a * d + c < b * d := by
  have h1 : (a + 1) * d ≤ b * d := Nat.mul_le_mul_right d ha; rw [Nat.add_mul, Nat.one_mul] at h1; omega
private theorem gIdx_lt_selCount {t t' pIdx idx0 D P : Nat} (ht : t < D) (hp : pIdx < P)
    (hc : (t' = t ∧ idx0 ≤ pIdx) ∨ (t < t' ∧ t' < D)) :
    t' * P + pIdx < D * P := by
  rcases hc with ⟨rfl, _⟩ | ⟨_, ht'⟩
  · exact mul_add_lt_mul ht hp
  · exact mul_add_lt_mul ht' hp
private theorem condCompNet_zipIdx_step {W D outW : Nat} (net : CompNet W) (init : Fin W → Bool)
    (t : Nat) (ht : t < D) :
    let U := univCompCircuit W D outW; let x := encodeUnivInput W D net init; let P := pairCount W
    let selCount := D * P; let wBase := selCount; let nsBase := selCount + max W 1
    ∀ (ps : List (Nat × Nat)) (idx0 : Nat),
      idx0 + ps.length ≤ pairCount W →
      (∀ (q : Nat) (p : Nat × Nat),
        GetElem?.getElem? ps q = some p →
        GetElem?.getElem? (orderedPairs W) (idx0 + q) = some p) →
      (∀ p ∈ ps, p.1 < p.2 ∧ p.2 < W) →
      let pairNets := (ps.zipIdx idx0).flatMap fun ((i, j), pIdx) =>
        let gIdx := t * P + pIdx
        if gIdx < selCount then condCompNet U.numWires gIdx (wBase + i) (wBase + j) (nsBase + gIdx)
        else []
      ∀ (v : Fin U.numWires → Bool) (u : Fin W → Bool),
        (∀ i : Fin W, v ⟨wBase + i.1, by dsimp [U, univCompCircuit, wBase, selCount, P]; omega⟩ = u i) →
        (∀ (t' pIdx : Nat) (hc : (t' = t ∧ idx0 ≤ pIdx) ∨ (t < t' ∧ t' < D)) (hp : pIdx < P),
          let gIdx := t' * P + pIdx
          v ⟨gIdx, by
              have hg : gIdx < selCount := gIdx_lt_selCount ht hp hc
              dsimp only [U, univCompCircuit, selCount, P] at hg ⊢; omega⟩ =
            OracleCircuit.lookup x gIdx ∧
          v ⟨nsBase + gIdx, by
              have hg : gIdx < selCount := gIdx_lt_selCount ht hp hc
              dsimp only [U, univCompCircuit, nsBase, selCount, P] at hg ⊢; omega⟩ =
            !OracleCircuit.lookup x gIdx) →
        let u' : Fin W → Bool :=
          match net[t]? with
          | none => u
          | some L => ps.foldl (applyPairIf L) u
        (∀ i : Fin W,
          CompNet.eval pairNets v ⟨wBase + i.1, by
            have hnw : U.numWires = D * pairCount W + max W 1 + D * pairCount W := rfl
            dsimp only [wBase, selCount, P] at hnw ⊢; omega⟩ = u' i) ∧
        (∀ (t' pIdx : Nat) (_htt' : t < t') (ht' : t' < D) (hp : pIdx < P),
          let gIdx := t' * P + pIdx
          CompNet.eval pairNets v ⟨gIdx, by
              have hg : gIdx < selCount := mul_add_lt_mul ht' hp
              have hnw : U.numWires = D * pairCount W + max W 1 + D * pairCount W := rfl
              dsimp only [selCount, P] at hg hnw ⊢; omega⟩ =
            OracleCircuit.lookup x gIdx ∧
          CompNet.eval pairNets v ⟨nsBase + gIdx, by
              have hg : gIdx < selCount := mul_add_lt_mul ht' hp
              have hnw : U.numWires = D * pairCount W + max W 1 + D * pairCount W := rfl
              dsimp only [nsBase, selCount, P] at hg hnw ⊢; omega⟩ =
            !OracleCircuit.lookup x gIdx) := by
  intro U x P selCount wBase nsBase ps
  induction ps with
  | nil =>
      intro idx0 _ _ _ _ v u hu hrem
      exact ⟨fun i => by cases net[t]? <;> exact hu i, fun t' pIdx htt' ht' hp => hrem t' pIdx (Or.inr ⟨htt', ht'⟩) hp⟩
  | cons hd tl ih =>
      rcases hd with ⟨a, b⟩
      intro idx0 hlen hmatch_idx hps pairNets v u hu hrem; have hab_b : a < b ∧ b < W := hps (a, b) (by simp)
      have haW : a < W := (by omega); have hbW : b < W := hab_b.2
      have hwBase_lt : ∀ u : Nat, u < W → wBase + u < U.numWires := fun u hu => by
        dsimp only [U, univCompCircuit, wBase, selCount, P]; omega
      have hidx0_lt : idx0 < P := (by dsimp [P]; simp only [List.length_cons] at hlen; omega); let g0 := t * P + idx0
      have hg0_lt : g0 < selCount := mul_add_lt_mul ht hidx0_lt; have hSA : g0 < wBase + a := by dsimp [wBase]; omega
      have hAB : wBase + a < wBase + b := by omega
      have hBNS : wBase + b < nsBase + g0 := by dsimp [nsBase, wBase]; omega
      have hNS : nsBase + g0 < U.numWires := by dsimp [U, univCompCircuit, nsBase, selCount, P] at hg0_lt ⊢; omega
      have h_sel0 := hrem t idx0 (Or.inl ⟨rfl, le_rfl⟩) hidx0_lt
      have hcond := condCompNet_eval hSA hAB hBNS hNS v h_sel0.1 h_sel0.2
      let v1 := CompNet.eval (condCompNet U.numWires g0 (wBase + a) (wBase + b) (nsBase + g0)) v
      have hx_eq : OracleCircuit.lookup x g0 =
          match net[t]? with
          | none => false
          | some L => decide (L.partner ⟨a, haW⟩ = ⟨b, hbW⟩) := by
        dsimp only [x, encodeUnivInput, OracleCircuit.lookup]
        rw [List.getElem?_append_left (by
          simp only [List.length_flatMap, List.length_map, orderedPairs_length, List.map_const',
            List.sum_replicate, List.length_range]; exact hg0_lt)]
        rw [getElem?_flatMap_constLen _ P (fun _ => by simp [P, orderedPairs_length, pairCount]) D g0 hg0_lt]
        have hPpos : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) hidx0_lt
        have hdiv : g0 / P = t := by
          dsimp only [g0]; rw [Nat.mul_comm t P, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hidx0_lt, Nat.add_zero]
        have hmod : g0 % P = idx0 := by
          dsimp only [g0]; rw [Nat.mul_comm t P, Nat.mul_add_mod, Nat.mod_eq_of_lt hidx0_lt]
        rw [hdiv, hmod, List.getElem?_map]; let op := orderedPairs W
        have hp_at : op[idx0]? = some (a, b) := by simpa [op] using hmatch_idx 0 (a, b) rfl
        rw [show GetElem?.getElem? (orderedPairs W) idx0 = op[idx0]? from rfl, hp_at, Option.map_some, Option.getD_some]
        cases net[t]? <;> simp [haW, hbW]
      let u1 : Fin W → Bool := match net[t]? with | none => u | some L => applyPairIf L u (a, b)
      have hu1 : ∀ i : Fin W, v1 ⟨wBase + i.1, hwBase_lt i.1 i.2⟩ = u1 i := by
        intro i; dsimp only [v1, u1]
        have hpreserve : i.1 ≠ a → i.1 ≠ b →
            (condCompNet U.numWires g0 (wBase + a) (wBase + b) (nsBase + g0)).eval v
              ⟨wBase + i.1, hwBase_lt i.1 i.2⟩ = u i := fun hia hib =>
          (hcond.2.2.2.2 _ (by dsimp [wBase]; omega) (by dsimp; omega) (by dsimp; omega)
            (by dsimp [wBase, nsBase]; omega)).trans (hu i)
        have hnoop : OracleCircuit.lookup x g0 = false →
            (condCompNet U.numWires g0 (wBase + a) (wBase + b) (nsBase + g0)).eval v
              ⟨wBase + i.1, hwBase_lt i.1 i.2⟩ = u i := fun hxf => by
          by_cases hia : i.1 = a
          · rw [show (⟨wBase + i.1, hwBase_lt i.1 i.2⟩ : Fin U.numWires) = ⟨wBase + a, hwBase_lt a haW⟩ from
              Fin.ext (by dsimp; omega), hcond.1, hxf]; simpa [hia] using hu i
          · by_cases hib : i.1 = b
            · rw [show (⟨wBase + i.1, hwBase_lt i.1 i.2⟩ : Fin U.numWires) = ⟨wBase + b, hwBase_lt b hbW⟩ from
                Fin.ext (by dsimp; omega), hcond.2.1, hxf]; simpa [hib] using hu i
            · exact hpreserve hia hib
        cases hnt : net[t]? with
        | none => exact hnoop (by rw [hx_eq, hnt])
        | some L =>
            dsimp only [applyPairIf]; by_cases hmatch : L.partner ⟨a, haW⟩ = ⟨b, hbW⟩
            · have hxt : OracleCircuit.lookup x g0 = true := by rw [hx_eq, hnt]; simp [hmatch]
              simp only [haW, hbW, hab_b.1, hmatch, and_self, ↓reduceDIte, ↓reduceIte]; by_cases hia : i.1 = a
              · rw [show (⟨wBase + i.1, hwBase_lt i.1 i.2⟩ : Fin U.numWires) = ⟨wBase + a, hwBase_lt a haW⟩ from
                  Fin.ext (by dsimp; omega), hcond.1, hxt]; simp only [hia, ↓reduceIte, hu ⟨a, haW⟩, hu ⟨b, hbW⟩]
              · by_cases hib : i.1 = b
                · rw [show (⟨wBase + i.1, hwBase_lt i.1 i.2⟩ : Fin U.numWires) = ⟨wBase + b, hwBase_lt b hbW⟩ from
                    Fin.ext (by dsimp; omega), hcond.2.1, hxt]
                  simp only [hia, ↓reduceIte]; simp only [hib, ↓reduceIte, hu ⟨a, haW⟩, hu ⟨b, hbW⟩]
                · simp only [hia, hib, ↓reduceIte]; exact hpreserve hia hib
            · simp only [haW, hbW, hmatch, and_false, ↓reduceDIte, ↓reduceIte]
              exact hnoop (by rw [hx_eq, hnt]; simp [hmatch])
      have hrem1 : ∀ (t' pIdx : Nat) (hc : (t' = t ∧ idx0 + 1 ≤ pIdx) ∨ (t < t' ∧ t' < D)) (hp : pIdx < P),
          let gIdx := t' * P + pIdx
          v1 ⟨gIdx, by
              have hg : gIdx < selCount := gIdx_lt_selCount ht hp hc
              dsimp only [U, univCompCircuit, selCount, P] at hg ⊢; omega⟩ =
            OracleCircuit.lookup x gIdx ∧
          v1 ⟨nsBase + gIdx, by
              have hg : gIdx < selCount := gIdx_lt_selCount ht hp hc
              dsimp only [U, univCompCircuit, nsBase, selCount, P] at hg ⊢; omega⟩ =
            !OracleCircuit.lookup x gIdx := fun t' pIdx hcond_tp hpIdx => by
        dsimp only [v1]
        have hne_g0 : t' * P + pIdx ≠ g0 := by
          dsimp only [g0]; rcases hcond_tp with ⟨rfl, hle⟩ | ⟨hlt, _⟩
          · omega
          · have hmul_le : (t + 1) * P ≤ t' * P := Nat.mul_le_mul_right P hlt
            rw [Nat.add_mul, Nat.one_mul] at hmul_le; omega
        have hlt_wBase : t' * P + pIdx < wBase := gIdx_lt_selCount ht hpIdx hcond_tp
        have h_old := hrem t' pIdx
          (by rcases hcond_tp with ⟨rfl, hle⟩ | h; exact Or.inl ⟨rfl, by omega⟩; exact Or.inr h) hpIdx
        exact ⟨by rw [hcond.2.2.2.2 _ hne_g0 (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]; exact h_old.1,
               by rw [hcond.2.2.2.2 _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                  exact h_old.2⟩
      have hih := ih (idx0 + 1) (by simp only [List.length_cons] at hlen; omega)
        (fun q p hqp => by
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hmatch_idx (q + 1) p (by simpa using hqp))
        (fun p hp => hps p (by simp [hp])) v1 u1 hu1 hrem1
      dsimp only [pairNets]
      simp only [List.zipIdx_cons, List.flatMap_cons, g0, hg0_lt, ↓reduceIte]
      rw [compNet_eval_append]
      exact ⟨fun i => by cases hnt : net[t]? <;> simpa [hnt, u1, List.foldl_cons] using hih.1 i, hih.2⟩

/-- **Universal Comparator Circuit Correctness (`Cook–Filmus–Lê '14`, Theorem 3.1):**
For every `W > 0`, `D ≥ net.length`, `outW < W`, and initial wire vector `init : Fin W → Bool`,
`univCompCircuit W D outW` evaluates `encodeUnivInput W D net init` to the exact output bit
`CompNet.eval net init ⟨outW, houtW⟩`. -/
theorem univCompCircuit_eval {W D outW : Nat} (hW : 0 < W) (houtW : outW < W)
    (net : CompNet W) (hD : net.length ≤ D) (init : Fin W → Bool) :
    (univCompCircuit W D outW).eval (encodeUnivInput W D net init) = CompNet.eval net init ⟨outW, houtW⟩ := by
  let U := univCompCircuit W D outW; let x := encodeUnivInput W D net init; let P := pairCount W
  let selCount := D * P; let wBase := selCount; let nsBase := selCount + max W 1
  have hmaxW : max W 1 = W := max_eq_left hW
  have hlayer_step : ∀ (k : Nat), k ≤ D →
      let prefixNet : CompNet U.numWires := (List.range k).flatMap fun t =>
        (orderedPairs W).zipIdx.flatMap fun ((i, j), pIdx) =>
          let gIdx := t * P + pIdx
          if gIdx < selCount then condCompNet U.numWires gIdx (wBase + i) (wBase + j) (nsBase + gIdx)
          else []
      let v0 := U.initVec x; let vK := CompNet.eval prefixNet v0
      (∀ i : Fin W, vK ⟨wBase + i.1, by
        have hnw : U.numWires = D * pairCount W + max W 1 + D * pairCount W := rfl
        dsimp only [wBase, selCount, P] at hnw ⊢; omega⟩ =
        CompNet.eval (net.take k) init i) ∧
      (∀ (t' pIdx : Nat), k ≤ t' → (ht' : t' < D) → (hp : pIdx < P) →
        let gIdx := t' * P + pIdx
        vK ⟨gIdx, by
            have hg : gIdx < selCount := mul_add_lt_mul ht' hp
            have hnw : U.numWires = D * pairCount W + max W 1 + D * pairCount W := rfl
            dsimp only [selCount, P] at hg hnw ⊢; omega⟩ = OracleCircuit.lookup x gIdx ∧
        vK ⟨nsBase + gIdx, by
            have hg : gIdx < selCount := mul_add_lt_mul ht' hp
            have hnw : U.numWires = D * pairCount W + max W 1 + D * pairCount W := rfl
            dsimp only [nsBase, selCount, P] at hg hnw ⊢; omega⟩ = !OracleCircuit.lookup x gIdx) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨fun i => ?_, fun t' pIdx _ ht' hp => ?_⟩
        · rw [List.range_zero, List.flatMap_nil, CompNet.eval_nil, List.take_zero, CompNet.eval_nil]
          unfold CompCircuit.initVec; dsimp only [U, univCompCircuit, wBase, nsBase, selCount, P]
          have hnlt : ¬ D * pairCount W + i.1 < D * pairCount W := by omega
          have hlt2 : D * pairCount W + i.1 < D * pairCount W + max W 1 := by omega
          simp only [hnlt, hlt2, ↓reduceIte, WireInit.eval, Nat.add_sub_cancel_left]
          dsimp only [x, encodeUnivInput, OracleCircuit.lookup]
          have hlen_sel : ((List.range D).flatMap fun t => (orderedPairs W).map fun y : Nat × Nat =>
              match net[t]? with
              | none => false
              | some L =>
                  if hi : y.1 < W then
                    if hj : y.2 < W then decide (L.partner ⟨y.1, hi⟩ = (⟨y.2, hj⟩ : Fin W)) else false
                  else false).length = D * pairCount W := by
            simp only [List.length_flatMap, List.length_map, orderedPairs_length, List.map_const',
              List.sum_replicate, List.length_range]; rfl
          rw [List.getElem?_append_right (by rw [hlen_sel]; omega), hlen_sel,
            List.getElem?_eq_getElem (by simp), List.getElem_map, List.getElem_finRange]
          simp only [Nat.add_sub_cancel_left, Fin.cast_mk, Option.getD_some, Fin.eta]
        · have hg_lt : t' * pairCount W + pIdx < D * pairCount W := mul_add_lt_mul ht' hp
          rw [List.range_zero, List.flatMap_nil, CompNet.eval_nil]
          unfold CompCircuit.initVec; dsimp only [U, univCompCircuit, wBase, nsBase, selCount, P]
          refine ⟨by simp only [hg_lt, ↓reduceIte, WireInit.eval], ?_⟩
          have hn1 : ¬ D * pairCount W + max W 1 + (t' * pairCount W + pIdx) < D * pairCount W := by omega
          have hn2 : ¬ D * pairCount W + max W 1 + (t' * pairCount W + pIdx) < D * pairCount W + max W 1 := by omega
          simp only [hn1, hn2, ↓reduceIte, WireInit.eval, Nat.add_sub_cancel_left]
    | succ k ih =>
        have hkD : k < D := (by omega); obtain ⟨ih_u, ih_rem⟩ := ih (by omega)
        have hstep := condCompNet_zipIdx_step (outW := outW) net init k hkD (orderedPairs W) 0
          (by simp [orderedPairs_length, pairCount]) (fun q p hqp => by simpa using hqp)
          (fun p hp => (mem_orderedPairs_iff W p).mp hp)
          (CompNet.eval ((List.range k).flatMap _) (U.initVec x)) (CompNet.eval (net.take k) init) ih_u
          (fun t' pIdx hcond_tp hp => ih_rem t' pIdx
            (by rcases hcond_tp with ⟨rfl, _⟩ | ⟨hlt, _⟩ <;> omega)
            (by rcases hcond_tp with ⟨rfl, _⟩ | ⟨_, ht'D⟩ <;> [exact hkD; exact ht'D]) hp)
        have hnet_eq :
            (match net[k]? with
             | none => CompNet.eval (net.take k) init
             | some L => (orderedPairs W).foldl (applyPairIf L) (CompNet.eval (net.take k) init)) =
            CompNet.eval (net.take (k + 1)) init := by
          cases hnk : net[k]? with
          | none =>
              have hlen_le : net.length ≤ k := by
                by_contra hlt
                have h1 := List.getElem?_eq_getElem (l := net) (i := k) (by omega); rw [hnk] at h1; cases h1
              rw [List.take_of_length_le hlen_le, List.take_of_length_le (by omega)]
          | some L =>
              have hk_lt : k < net.length := by
                by_contra hge
                have h1 := List.getElem?_eq_none (l := net) (i := k) (by omega); rw [hnk] at h1; cases h1
              dsimp only; rw [foldl_applyPairIf_orderedPairs]
              have hget : net[k] = L := Option.some.inj ((List.getElem?_eq_getElem hk_lt).symm.trans hnk)
              rw [List.take_succ_eq_append_getElem hk_lt, hget, compNet_eval_append, CompNet.eval_cons]; rfl
        refine ⟨fun i => ?_, fun t' pIdx hkt' ht' hp => ?_⟩
        · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, compNet_eval_append]
          simpa [hnet_eq] using hstep.1 i
        · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, compNet_eval_append]
          exact hstep.2 t' pIdx (by omega) ht' hp
  have hfull := (hlayer_step D le_rfl).1 ⟨outW, houtW⟩; dsimp only [CompCircuit.eval, CompCircuit.evalVec]
  have hout_eq : U.outWire = ⟨wBase + outW, by
      have hnw : U.numWires = D * pairCount W + max W 1 + D * pairCount W := rfl
      dsimp only [wBase, selCount, P] at hnw ⊢; omega⟩ := by
    apply Fin.ext; dsimp [U, univCompCircuit]; rw [hmaxW, Nat.min_eq_left (by omega)]
  rw [hout_eq]; have hU_out := hfull; rw [List.take_of_length_le hD] at hU_out; exact hU_out

/-- Checks whether a bit vector of length `pairCount W` represents a valid disjoint
comparator involution layer on `W` wires. -/
def validGridLayer (W : Nat) (row : Fin (pairCount W) → Bool) : Bool :=
  (List.finRange W).all fun w =>
    ((orderedPairs W).zipIdx.filter fun ((i, j), pIdx) =>
      if h : pIdx < pairCount W then row ⟨pIdx, h⟩ && (i == w.1 || j == w.1)
      else false).length ≤ 1

/-- Canonical `GridCCV` encoding of a comparator network `(net : CompNet W)` of depth `D` and
initial Boolean wire vector `init : Fin W → Bool`: unary headers `1^W 0 1^D 0 1^{outW} 0`
followed by `encodeUnivInput W D net init`. -/
def encodeGridCCV (W D outW : Nat) (net : CompNet W) (init : Fin W → Bool) : Word :=
  List.replicate W true ++ [false] ++
  List.replicate D true ++ [false] ++
  List.replicate outW true ++ [false] ++
  encodeUnivInput W D net init
private def countLeadingOnesAux : Word → Nat → Nat × Word
  | [], acc => (acc, [])
  | true :: rest, acc => countLeadingOnesAux rest (acc + 1)
  | false :: rest, acc => (acc, rest)
private theorem countLeadingOnesAux_replicate (k : Nat) (tail : Word) :
    countLeadingOnesAux (List.replicate k true ++ false :: tail) 0 = (k, tail) := by
  suffices h : ∀ a : Nat, countLeadingOnesAux (List.replicate k true ++ false :: tail) a = (a + k, tail) by
    simpa using h 0
  intro a
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, countLeadingOnesAux]; rw [ih (a + 1)]; congr 1; omega

/-- Evaluates a canonical `GridCCV` problem word (`ccvWord : Word → Bool`):
decodes the three unary headers `(W, D, outW)`, runs `univCompCircuit W D outW` on the
payload when lengths and layer-disjointness constraints match, and returns `false` otherwise. -/
def ccvWord (w : Word) : Bool :=
  let (W, r1) := countLeadingOnesAux w 0; let (D, r2) := countLeadingOnesAux r1 0
  let (outW, payload) := countLeadingOnesAux r2 0
  if 0 < W then
    if outW < W then
      if payload.length = D * pairCount W + W then
        let validLayers := (List.range D).all fun t =>
          validGridLayer W fun pIdx => OracleCircuit.lookup payload (t * pairCount W + pIdx.1)
        if validLayers then (univCompCircuit W D outW).eval payload
        else false
      else false
    else false
  else false

/-- Soundness of `ccvWord` on every valid encoded `CompNet`: when every layer is well-formed
and `0 < W`, `outW < W`, `net.length ≤ D`, `(encodeGridCCV W D outW net init)` evaluates under
`ccvWord` (provided `validGridLayer` accepts) to `CompNet.eval net init ⟨outW, houtW⟩`. -/
theorem ccvWord_encodeGridCCV_of_valid {W D outW : Nat} (hW : 0 < W) (houtW : outW < W)
    (net : CompNet W) (hD : net.length ≤ D) (init : Fin W → Bool)
    (hvalid : ((List.range D).all fun t => validGridLayer W fun pIdx =>
      OracleCircuit.lookup (encodeUnivInput W D net init) (t * pairCount W + pIdx.1)) = true) :
    ccvWord (encodeGridCCV W D outW net init) = CompNet.eval net init ⟨outW, houtW⟩ := by
  have hcl1 : countLeadingOnesAux (encodeGridCCV W D outW net init) 0 =
      (W, List.replicate D true ++ false :: (List.replicate outW true ++ false :: encodeUnivInput W D net init)) := by
    dsimp only [encodeGridCCV]; simp only [List.append_assoc, List.cons_append, List.nil_append]
    exact countLeadingOnesAux_replicate W _
  have hcl2 : countLeadingOnesAux
      (List.replicate D true ++ false :: (List.replicate outW true ++ false :: encodeUnivInput W D net init)) 0 =
      (D, List.replicate outW true ++ false :: encodeUnivInput W D net init) :=
    countLeadingOnesAux_replicate D _
  have hcl3 : countLeadingOnesAux
      (List.replicate outW true ++ false :: encodeUnivInput W D net init) 0 =
      (outW, encodeUnivInput W D net init) :=
    countLeadingOnesAux_replicate outW _
  dsimp only [ccvWord]; rw [hcl1, hcl2, hcl3]; dsimp only
  simp only [hW, houtW, ↓reduceIte, encodeUnivInput_length, hvalid]; exact univCompCircuit_eval hW houtW net hD init

/-! ## Section 3: Zero-Gate Wire-Reversal Negation & `FCC` Sequential Composition -/
private def revLayer {n : Nat} (L : CompLayer n) : CompLayer n where
  partner w := ⟨n - 1 - (L.partner ⟨n - 1 - w.1, by omega⟩).1, by omega⟩
  involutive w := by
    apply Fin.ext; dsimp only; have h1 : (L.partner ⟨n - 1 - w.1, by omega⟩).1 < n := Fin.isLt _
    have hfin : (⟨n - 1 - (n - 1 - (L.partner ⟨n - 1 - w.1, by omega⟩).1), by omega⟩ : Fin n) =
        L.partner ⟨n - 1 - w.1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin, L.involutive]
    dsimp; omega
private theorem revNet_eval {n : Nat} : ∀ (N : CompNet n) (v : Fin n → Bool),
    CompNet.eval (N.map revLayer) (fun w => !(v ⟨n - 1 - w.1, by omega⟩)) =
      fun w => !(CompNet.eval N v ⟨n - 1 - w.1, by omega⟩)
  | [], _ => rfl
  | L :: rest, v => by
      simp only [List.map_cons, CompNet.eval_cons]
      have hL : (revLayer L).eval (fun w => !(v ⟨n - 1 - w.1, by omega⟩)) =
          fun w => !(L.eval v ⟨n - 1 - w.1, by omega⟩) := by
        funext w; simp only [compLayer_eval_bool, revLayer]; let w' : Fin n := ⟨n - 1 - w.1, by omega⟩
        let j' := L.partner w'
        have hfin_j : (⟨n - 1 - (n - 1 - j'.1), by omega⟩ : Fin n) = j' := Fin.ext (by dsimp; omega)
        change (if w < ⟨n - 1 - j'.1, by omega⟩ then
            !(v w') && !(v ⟨n - 1 - (n - 1 - j'.1), by omega⟩)
          else if ⟨n - 1 - j'.1, by omega⟩ < w then !(v ⟨n - 1 - (n - 1 - j'.1), by omega⟩) || !(v w')
          else !(v w')) =
          !(if w' < j' then v w' && v j' else if j' < w' then v j' || v w' else v w')
        rw [hfin_j]; have hlt1 : (w < ⟨n - 1 - j'.1, by omega⟩) ↔ j' < w' := by simp only [Fin.lt_def, w']; omega
        have hlt2 : (⟨n - 1 - j'.1, by omega⟩ < w) ↔ w' < j' := by simp only [Fin.lt_def, w']; omega
        by_cases hwj : w' < j'
        · have ha : ¬ w < ⟨n - 1 - j'.1, by omega⟩ := by rw [hlt1]; omega
          have hb : ⟨n - 1 - j'.1, by omega⟩ < w := hlt2.mpr hwj
          simp only [ha, hb, hwj, ↓reduceIte, Bool.not_and, Bool.or_comm]
        · by_cases hjw : j' < w'
          · have ha : w < ⟨n - 1 - j'.1, by omega⟩ := hlt1.mpr hjw
            simp only [ha, hwj, hjw, ↓reduceIte, Bool.not_or, Bool.and_comm]
          · have ha : ¬ w < ⟨n - 1 - j'.1, by omega⟩ := by rw [hlt1]; exact hjw
            have hb : ¬ ⟨n - 1 - j'.1, by omega⟩ < w := (by rw [hlt2]; exact hwj); simp [ha, hb, hwj, hjw]
      rw [hL]; exact revNet_eval rest (L.eval v)

/-- Negates every output bit of a single-output `CompCircuit` using `0` additional gates:
negates every `WireInit` source and reverses wire indices `w ↦ numWires - 1 - w`. -/
def negCompCircuit (C : CompCircuit) : CompCircuit where
  varCount := C.varCount
  numWires := C.numWires
  inits := fun w => (C.inits ⟨C.numWires - 1 - w.1, by omega⟩).negate
  net := C.net.map revLayer
  outWire := ⟨C.numWires - 1 - C.outWire.1, by omega⟩

/-- Exact wire-by-wire negation theorem for `negCompCircuit`. -/
theorem negCompCircuit_eval (C : CompCircuit) (x : Word) : (negCompCircuit C).eval x = !(C.eval x) := by
  dsimp only [CompCircuit.eval, CompCircuit.evalVec]
  have hinit : (negCompCircuit C).initVec x =
      fun w => !(C.initVec x ⟨C.numWires - 1 - w.1, by have hw : w.1 < C.numWires := w.2; omega⟩) := by
    funext w; dsimp [negCompCircuit, CompCircuit.initVec]; exact WireInit.eval_negate x _
  dsimp only [negCompCircuit] at hinit ⊢; rw [hinit, revNet_eval C.net (C.initVec x)]
  have hfin : (⟨C.numWires - 1 - (C.numWires - 1 - C.outWire.1), by omega⟩ : Fin C.numWires) =
      C.outWire := Fin.ext (by dsimp; omega)
  simp [hfin]

/-- Negates every output bit of a `MultiCompCircuit` using `0` additional gates. -/
def negMultiCompCircuit (C : MultiCompCircuit) : MultiCompCircuit where
  varCount := C.varCount
  numWires := C.numWires
  inits := fun w => (C.inits ⟨C.numWires - 1 - w.1, by omega⟩).negate
  net := C.net.map revLayer
  outLen := C.outLen
  outWires := fun k => ⟨C.numWires - 1 - (C.outWires k).1, by omega⟩

/-- Exact output-bit negation theorem for `negMultiCompCircuit`. -/
theorem negMultiCompCircuit_eval_lookup (C : MultiCompCircuit) (x : Word) {k : Nat} (hk : k < C.outLen) :
    OracleCircuit.lookup ((negMultiCompCircuit C).eval x) k = !(OracleCircuit.lookup (C.eval x) k) := by
  have hk_neg : k < (negMultiCompCircuit C).outLen := hk
  rw [MultiCompCircuit.eval_lookup (negMultiCompCircuit C) x hk_neg, MultiCompCircuit.eval_lookup C x hk]
  let C1 : CompCircuit := {
    varCount := C.varCount
    numWires := C.numWires
    inits := C.inits
    net := C.net
    outWire := C.outWires ⟨k, hk⟩
  }
  exact negCompCircuit_eval C1 x

/-- Relabels a `CompLayer W` into wire slice `[off .. off + W)` of an `M`-wire network (`off + W ≤ M`).
Strictly order-preserving (`off + a < off + b ↔ a < b`). -/
def embedCompLayer (M off W : Nat) (hbound : off + W ≤ M) (L : CompLayer W) : CompLayer M where
  partner i :=
    if h1 : off ≤ i.1 then
      if h2 : i.1 - off < W then
        ⟨off + (L.partner ⟨i.1 - off, h2⟩).1, by have := Fin.isLt (L.partner ⟨i.1 - off, h2⟩); omega⟩
      else i
    else i
  involutive i := by
    dsimp only; by_cases h1 : off ≤ i.1
    · by_cases h2 : i.1 - off < W
      · simp only [h1, h2, ↓reduceDIte]; have hp_lt : (L.partner ⟨i.1 - off, h2⟩).1 < W := Fin.isLt _
        have h1' : off ≤ off + (L.partner ⟨i.1 - off, h2⟩).1 := by omega
        have hsub : off + (L.partner ⟨i.1 - off, h2⟩).1 - off = (L.partner ⟨i.1 - off, h2⟩).1 := by omega
        have h2' : off + (L.partner ⟨i.1 - off, h2⟩).1 - off < W := by rw [hsub]; exact hp_lt
        simp only [h1', h2', ↓reduceDIte]
        have hfin : (⟨off + (L.partner ⟨i.1 - off, h2⟩).1 - off, h2'⟩ : Fin W) =
            L.partner ⟨i.1 - off, h2⟩ := Fin.ext hsub
        have hl : (L.partner ⟨off + (L.partner ⟨i.1 - off, h2⟩).1 - off, h2'⟩).1 = i.1 - off := by
          have := congrArg Fin.val (congrArg L.partner hfin); rw [L.involutive] at this; exact this
        apply Fin.ext; dsimp only; rw [hl]; omega
      · simp [h1, h2]
    · simp [h1]

/-- Evaluating an embedded layer `embedCompLayer` commutes with restriction to `[off .. off + W)`
and leaves every wire outside `[off .. off + W)` untouched. -/
theorem embedCompLayer_eval {M off W : Nat} (hbound : off + W ≤ M) (L : CompLayer W) (v : Fin M → Bool) :
    (embedCompLayer M off W hbound L).eval v = fun i =>
      if off ≤ i.1 then
        if h2 : i.1 - off < W then L.eval (fun j : Fin W => v ⟨off + j.1, by omega⟩) ⟨i.1 - off, h2⟩
        else v i
      else v i := by
  funext i; by_cases h1 : off ≤ i.1
  · by_cases h2 : i.1 - off < W
    · simp only [h1, h2, ↓reduceDIte]; rw [compLayer_eval_bool, compLayer_eval_bool]; dsimp only [embedCompLayer]
      simp only [h1, h2, ↓reduceDIte]
      have hlt1 : (i < ⟨off + (L.partner ⟨i.1 - off, h2⟩).1,
          by have := Fin.isLt (L.partner ⟨i.1 - off, h2⟩); omega⟩) ↔
          (⟨i.1 - off, h2⟩ : Fin W) < L.partner ⟨i.1 - off, h2⟩ := by
        simp only [Fin.lt_def]; omega
      have hlt2 : (⟨off + (L.partner ⟨i.1 - off, h2⟩).1,
          by have := Fin.isLt (L.partner ⟨i.1 - off, h2⟩); omega⟩ < i) ↔
          L.partner ⟨i.1 - off, h2⟩ < (⟨i.1 - off, h2⟩ : Fin W) := by
        simp only [Fin.lt_def]; omega
      have hfin_i : (⟨off + (i.1 - off), by omega⟩ : Fin M) = i := Fin.ext (by dsimp; omega)
      by_cases hjp : (⟨i.1 - off, h2⟩ : Fin W) < L.partner ⟨i.1 - off, h2⟩
      · simp only [hlt1, hjp, ↓reduceIte, hfin_i]
      · by_cases hpj : L.partner ⟨i.1 - off, h2⟩ < (⟨i.1 - off, h2⟩ : Fin W)
        · simp only [hlt1, hlt2, hjp, hpj, ↓reduceIte, hfin_i]
        · simp only [hlt1, hlt2, hjp, hpj, ↓reduceIte, hfin_i]
    · simp only [h1, h2, ↓reduceIte, ↓reduceDIte]; rw [compLayer_eval_bool]; dsimp only [embedCompLayer]
      simp only [h1, h2, ↓reduceDIte]
      simp
  · simp only [h1, ↓reduceIte]; rw [compLayer_eval_bool]; dsimp only [embedCompLayer]; simp only [h1, ↓reduceDIte]
    simp

/-- Evaluating an embedded network `N.map (embedCompLayer ...)` on `[off .. off + W)` matches
`CompNet.eval N` and leaves wires outside `[off .. off + W)` fixed. -/
theorem embedCompNet_eval {M off W : Nat} (hbound : off + W ≤ M) (N : CompNet W) (v : Fin M → Bool) :
    CompNet.eval (N.map (embedCompLayer M off W hbound)) v = fun i =>
      if off ≤ i.1 then
        if h2 : i.1 - off < W then CompNet.eval N (fun j : Fin W => v ⟨off + j.1, by omega⟩) ⟨i.1 - off, h2⟩
        else v i
      else v i := by
  induction N generalizing v with
  | nil =>
      funext i; rw [List.map_nil, CompNet.eval_nil]; split_ifs with _ _
      · rw [CompNet.eval_nil]; have hfin : (⟨off + (i.1 - off), by omega⟩ : Fin M) = i := Fin.ext (by dsimp; omega)
        rw [hfin]
      · rfl
      · rfl
  | cons L rest ih =>
      simp only [List.map_cons, CompNet.eval_cons]; rw [ih ((embedCompLayer M off W hbound L).eval v)]; funext i
      split_ifs with h1 h2
      · congr 1; funext j; rw [embedCompLayer_eval]; have hj1 : off ≤ off + j.1 := by omega
        have hj2 : off + j.1 - off < W := by rw [Nat.add_sub_cancel_left]; exact j.2
        simp only [hj1, hj2, ↓reduceIte, ↓reduceDIte]
        have hfj : (⟨off + j.1 - off, hj2⟩ : Fin W) = j := Fin.ext (by dsimp; omega); rw [hfj]
      · rw [embedCompLayer_eval]; simp [h1, h2]
      · rw [embedCompLayer_eval]; simp [h1]
private def blockCompNet (F G : MultiCompCircuit) (w : Nat) : CompNet (max F.numWires 1) :=
  let W1 := max F.numWires 1
  if hw : w < G.numWires then
    match G.inits ⟨w, hw⟩ with
    | .const _ => []
    | .pos k =>
        if _ : k < F.outLen then F.net.map (embedCompLayer W1 0 F.numWires (by omega))
        else []
    | .neg k =>
        if _ : k < F.outLen then
          (negMultiCompCircuit F).net.map
            (embedCompLayer W1 0 (negMultiCompCircuit F).numWires (by dsimp [negMultiCompCircuit]; omega))
        else []
  else []
private def blockOutOffset (F G : MultiCompCircuit) (w : Nat) : Nat :=
  if hw : w < G.numWires then
    match G.inits ⟨w, hw⟩ with
    | .const _ => 0
    | .pos k =>
        if hk : k < F.outLen then (F.outWires ⟨k, hk⟩).1
        else 0
    | .neg k =>
        if hk : k < F.outLen then ((negMultiCompCircuit F).outWires ⟨k, hk⟩).1
        else 0
  else 0
private def blockInitFn (F G : MultiCompCircuit) (w : Nat) (j : Nat) : WireInit :=
  if hw : w < G.numWires then
    match G.inits ⟨w, hw⟩ with
    | .const b => .const b
    | .pos k =>
        if _ : k < F.outLen then
          if hj : j < F.numWires then F.inits ⟨j, hj⟩ else .const false
        else .const false
    | .neg k =>
        if _ : k < F.outLen then
          if hj : j < (negMultiCompCircuit F).numWires then (negMultiCompCircuit F).inits ⟨j, hj⟩
          else .const false
        else .const true
  else .const false
private def composeSlot (F G : MultiCompCircuit) (w : Nat) : Nat :=
  let W1 := max F.numWires 1
  w * W1 + min (blockOutOffset F G w) (W1 - 1)
private def composePhase1Net (F G : MultiCompCircuit) : CompNet (max G.numWires 1 * max F.numWires 1) :=
  let W1 := max F.numWires 1; let W2 := max G.numWires 1; let totalW := W2 * W1
  (List.range W2).flatMap fun w =>
    if hbound : w * W1 + W1 ≤ totalW then (blockCompNet F G w).map (embedCompLayer totalW (w * W1) W1 hbound)
    else []
private theorem composeSlot_lt (F G : MultiCompCircuit) {w : Nat} (hw : w < G.numWires) :
    composeSlot F G w < max G.numWires 1 * max F.numWires 1 := by
  dsimp only [composeSlot]; have hw2 : w < max G.numWires 1 := Nat.lt_of_lt_of_le hw (le_max_left _ _)
  have hmul : (w + 1) * max F.numWires 1 ≤ max G.numWires 1 * max F.numWires 1 := Nat.mul_le_mul_right _ hw2
  rw [Nat.add_mul, Nat.one_mul] at hmul; have hW1 : 0 < max F.numWires 1 := by omega
  have hmin : min (blockOutOffset F G w) (max F.numWires 1 - 1) < max F.numWires 1 := (by omega); omega
private theorem composeSlot_mono (F G : MultiCompCircuit) (w₁ w₂ : Fin G.numWires) :
    w₁ < w₂ ↔ composeSlot F G w₁.1 < composeSlot F G w₂.1 := by
  dsimp only [composeSlot]; have hW1 : 0 < max F.numWires 1 := by omega
  have h1 : min (blockOutOffset F G w₁.1) (max F.numWires 1 - 1) < max F.numWires 1 := by omega
  have h2 : min (blockOutOffset F G w₂.1) (max F.numWires 1 - 1) < max F.numWires 1 := (by omega); rw [Fin.lt_def]
  constructor
  · intro h; have hmul : (w₁.1 + 1) * max F.numWires 1 ≤ w₂.1 * max F.numWires 1 := Nat.mul_le_mul_right _ h
    rw [Nat.add_mul, Nat.one_mul] at hmul; omega
  · intro h; by_contra hle; have hge : w₂.1 ≤ w₁.1 := by omega
    rcases Nat.eq_or_lt_of_le hge with heq | hgt
    · rw [heq] at h; exact Nat.lt_irrefl _ h
    · have hmul : (w₂.1 + 1) * max F.numWires 1 ≤ w₁.1 * max F.numWires 1 :=
        Nat.mul_le_mul_right _ hgt
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
private def composePhase2Layer (F G : MultiCompCircuit) (L : CompLayer G.numWires) :
    CompLayer (max G.numWires 1 * max F.numWires 1) :=
  let W1 := max F.numWires 1
  { partner := fun i =>
      if hw : i.1 / W1 < G.numWires then
        if _ : i.1 = composeSlot F G (i.1 / W1) then
          let p := L.partner ⟨i.1 / W1, hw⟩
          ⟨composeSlot F G p.1, composeSlot_lt F G p.2⟩
        else i
      else i
    involutive := fun i => by
      dsimp only; by_cases hw : i.1 / W1 < G.numWires
      · by_cases heq : i.1 = composeSlot F G (i.1 / W1)
        · set p := L.partner ⟨i.1 / W1, hw⟩
          have h1 : (if hw' : i.1 / W1 < G.numWires then
              if _ : i.1 = composeSlot F G (i.1 / W1) then
                ⟨composeSlot F G (L.partner ⟨i.1 / W1, hw'⟩).1, composeSlot_lt F G (L.partner ⟨i.1 / W1, hw'⟩).2⟩
              else i
            else i) = ⟨composeSlot F G p.1, composeSlot_lt F G p.2⟩ := by
            split_ifs; rfl
          have hdiv_p : composeSlot F G p.1 / W1 = p.1 := by
            dsimp only [composeSlot]; have hW1 : 0 < W1 := by omega
            have hmin : min (blockOutOffset F G p.1) (W1 - 1) < W1 := by omega
            rw [Nat.mul_comm p.1 W1, Nat.mul_add_div hW1, Nat.div_eq_of_lt hmin, Nat.add_zero]
          have hpw : composeSlot F G p.1 / W1 < G.numWires := by rw [hdiv_p]; exact p.2
          have heq' : composeSlot F G p.1 = composeSlot F G (composeSlot F G p.1 / W1) := by rw [hdiv_p]
          have hfin : (⟨composeSlot F G p.1 / W1, hpw⟩ : Fin G.numWires) = p := Fin.ext hdiv_p; rw [h1]
          simp only [hpw, ↓reduceDIte]
          have h2 : (if _ : composeSlot F G p.1 = composeSlot F G (composeSlot F G p.1 / W1) then
              (⟨composeSlot F G (L.partner ⟨composeSlot F G p.1 / W1, hpw⟩).1,
                composeSlot_lt F G (L.partner ⟨composeSlot F G p.1 / W1, hpw⟩).2⟩ :
                Fin (max G.numWires 1 * max F.numWires 1))
            else ⟨composeSlot F G p.1, composeSlot_lt F G p.2⟩) =
              (⟨composeSlot F G (L.partner p).1, composeSlot_lt F G (L.partner p).2⟩ :
                Fin (max G.numWires 1 * max F.numWires 1)) := by
            rw [dite_eq_left_of_eq_true (eq_true heq')]; rw [hfin]
          rw [h2, L.involutive]; exact Fin.ext heq.symm
        · have h1 : (if hw' : i.1 / W1 < G.numWires then
              if _ : i.1 = composeSlot F G (i.1 / W1) then
                ⟨composeSlot F G (L.partner ⟨i.1 / W1, hw'⟩).1, composeSlot_lt F G (L.partner ⟨i.1 / W1, hw'⟩).2⟩
              else i
            else i) = i := by
            split_ifs; rfl
          rw [h1, h1]
      · have h1 : (if hw' : i.1 / W1 < G.numWires then
            if _ : i.1 = composeSlot F G (i.1 / W1) then
              ⟨composeSlot F G (L.partner ⟨i.1 / W1, hw'⟩).1, composeSlot_lt F G (L.partner ⟨i.1 / W1, hw'⟩).2⟩
            else i
          else i) = i := by
          split_ifs; rfl
        rw [h1, h1] }

/-- Sequential composition of two `MultiCompCircuit`s (`fccCompose`), computing
`G.eval (F.eval x)` when `0 < F.numWires` and `0 < G.numWires`:
runs `G.numWires` parallel disjoint blocks of `F` / `negMultiCompCircuit F` in `[w * W1 .. (w+1) * W1)`,
then embeds each layer of `G.net` onto the strictly order-preserving slot vector
`composeSlot F G w = w * W1 + blockOutOffset F G w`. -/
def fccCompose (F G : MultiCompCircuit) : MultiCompCircuit :=
  let W1 := max F.numWires 1; let W2 := max G.numWires 1
  { varCount := F.varCount
    numWires := W2 * W1
    inits := fun idx => blockInitFn F G (idx.1 / W1) (idx.1 % W1)
    net := composePhase1Net F G ++ G.net.map (composePhase2Layer F G)
    outLen := G.outLen
    outWires := fun k => ⟨composeSlot F G (G.outWires k).1, composeSlot_lt F G (G.outWires k).2⟩ }

/-- Correctness of `fccCompose` (`FCC` composition closure): for all `F, G` with
`0 < F.numWires` and `0 < G.numWires`, `(fccCompose F G).eval x = G.eval (F.eval x)`. -/
theorem fccCompose_eval (F G : MultiCompCircuit) (hF : 0 < F.numWires) (hG : 0 < G.numWires) (x : Word) :
    (fccCompose F G).eval x = G.eval (F.eval x) := by
  let W1 := max F.numWires 1; let W2 := max G.numWires 1; let C := fccCompose F G; let totalW := W2 * W1
  let slot := composeSlot F G; let v0 : Fin totalW → Bool := C.initVec x; have hW1_pos : 0 < W1 := by omega
  have hslot_lt : ∀ w : Fin G.numWires, slot w.1 < totalW := fun w => composeSlot_lt F G w.2
  have hslot_mono : ∀ w₁ w₂ : Fin G.numWires, w₁ < w₂ ↔ slot w₁.1 < slot w₂.1 := composeSlot_mono F G
  have hphase1 : ∀ (k : Nat) (hk : k ≤ W2),
      let pNet : CompNet totalW := (List.range k).flatMap fun w =>
        if hbound : w * W1 + W1 ≤ totalW then (blockCompNet F G w).map (embedCompLayer totalW (w * W1) W1 hbound)
        else []
      let vK := CompNet.eval pNet v0
      (∀ (w j : Nat) (hw : w < k) (hj : j < W1),
        w * W1 + j = slot w →
        vK ⟨w * W1 + j, by
          have hmul : (w + 1) * W1 ≤ W2 * W1 := Nat.mul_le_mul_right W1 (Nat.lt_of_lt_of_le hw hk)
          rw [Nat.add_mul, Nat.one_mul] at hmul; dsimp only [totalW]; omega⟩ =
          if hwG : w < G.numWires then (G.inits ⟨w, hwG⟩).eval (F.eval x) else false) ∧
      (∀ (w j : Nat) (hkw : k ≤ w) (hw : w < W2) (hj : j < W1),
        vK ⟨w * W1 + j, by
          have hmul : (w + 1) * W1 ≤ W2 * W1 := Nat.mul_le_mul_right W1 hw
          rw [Nat.add_mul, Nat.one_mul] at hmul; dsimp only [totalW]; omega⟩ =
          v0 ⟨w * W1 + j, by
          have hmul : (w + 1) * W1 ≤ W2 * W1 := Nat.mul_le_mul_right W1 hw
          rw [Nat.add_mul, Nat.one_mul] at hmul; dsimp only [totalW]; omega⟩) := by
    intro k hk
    induction k with
    | zero => refine ⟨fun _ _ hw => by omega, fun _ _ _ _ _ => rfl⟩
    | succ k ih =>
        obtain ⟨ih_done, ih_rem⟩ := ih (by omega)
        have hconcat : ((List.range (k + 1)).flatMap fun w =>
            if hbound : w * W1 + W1 ≤ totalW then (blockCompNet F G w).map (embedCompLayer totalW (w * W1) W1 hbound)
            else []) =
            ((List.range k).flatMap fun w =>
              if hbound : w * W1 + W1 ≤ totalW then
                (blockCompNet F G w).map (embedCompLayer totalW (w * W1) W1 hbound)
              else []) ++
            (if hbound : k * W1 + W1 ≤ totalW then
              (blockCompNet F G k).map (embedCompLayer totalW (k * W1) W1 hbound)
             else []) := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
        have hbound_k : k * W1 + W1 ≤ totalW := by
          have hmul : (k + 1) * W1 ≤ W2 * W1 := Nat.mul_le_mul_right W1 (by omega)
          dsimp [totalW]; rwa [Nat.add_mul, Nat.one_mul] at hmul
        let vPrev := CompNet.eval ((List.range k).flatMap fun w =>
          if hbound : w * W1 + W1 ≤ totalW then (blockCompNet F G w).map (embedCompLayer totalW (w * W1) W1 hbound)
          else []) v0
        have hstep := embedCompNet_eval hbound_k (blockCompNet F G k) vPrev
        refine ⟨fun w j hw hj hslot => ?_, fun w j hkw hw hj => ?_⟩
        · rw [hconcat, compNet_eval_append]; simp only [hbound_k, ↓reduceDIte]
          change CompNet.eval ((blockCompNet F G k).map (embedCompLayer totalW (k * W1) W1 hbound_k))
            vPrev ⟨w * W1 + j, _⟩ = _
          rw [hstep]; by_cases hwk : w = k
          · subst w; have h1 : k * W1 ≤ k * W1 + j := (by omega); have h2 : k * W1 + j - k * W1 < W1 := by omega
            simp only [h1, h2, ↓reduceIte, ↓reduceDIte]; have hG_k : k < G.numWires := by omega
            simp only [hG_k, ↓reduceDIte]
            have hvec : (fun m : Fin W1 => vPrev ⟨k * W1 + m.1, by
                have hm : (k + 1) * W1 ≤ W2 * W1 := Nat.mul_le_mul_right W1 (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hm; dsimp only [totalW]; omega⟩) =
                fun m : Fin W1 => v0 ⟨k * W1 + m.1, by
                  have hm : (k + 1) * W1 ≤ W2 * W1 := Nat.mul_le_mul_right W1 (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hm; dsimp only [totalW]; omega⟩ := by
              funext m; exact ih_rem k m.1 le_rfl (by omega) m.2
            have hj_fin : (⟨k * W1 + j - k * W1, h2⟩ : Fin W1) = ⟨j, hj⟩ :=
              Fin.ext (Nat.add_sub_cancel_left (k * W1) j)
            rw [hj_fin]
            have hdiv_m : ∀ m : Nat, m < W1 → (k * W1 + m) / max F.numWires 1 = k := fun m hm => by
              change (k * max F.numWires 1 + m) / max F.numWires 1 = k
              rw [Nat.mul_comm k (max F.numWires 1), Nat.mul_add_div hW1_pos, Nat.div_eq_of_lt hm, Nat.add_zero]
            have hmod_m : ∀ m : Nat, m < W1 → (k * W1 + m) % max F.numWires 1 = m := fun m hm => by
              change (k * max F.numWires 1 + m) % max F.numWires 1 = m
              rw [Nat.mul_comm k (max F.numWires 1), Nat.mul_add_mod, Nat.mod_eq_of_lt hm]
            have hj_off : j = min (blockOutOffset F G k) (W1 - 1) := by
              dsimp only [slot, composeSlot, W1] at hslot; omega
            dsimp only [blockCompNet, blockOutOffset] at hj_off ⊢; simp only [hG_k, ↓reduceDIte] at hj_off ⊢
            have hkm : ∀ m : Fin W1, k * W1 + m.1 < totalW := fun m => by
              have hm : (k + 1) * W1 ≤ W2 * W1 := Nat.mul_le_mul_right W1 (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hm; dsimp only [totalW]; omega
            have hrunH : ∀ (H : MultiCompCircuit) (hHW : 0 + H.numWires ≤ W1) (q : Nat) (hq : q < H.outLen),
                j = min (H.outWires ⟨q, hq⟩).1 (W1 - 1) →
                (∀ m : Fin W1, v0 ⟨k * W1 + m.1, hkm m⟩ =
                  if hm : m.1 < H.numWires then H.initVec x ⟨m.1, hm⟩ else false) →
                CompNet.eval (H.net.map (embedCompLayer W1 0 H.numWires hHW))
                  (fun m : Fin W1 => v0 ⟨k * W1 + m.1, hkm m⟩) ⟨j, hj⟩ =
                  OracleCircuit.lookup (H.eval x) q := fun H hHW q hq hj_m hinit_m => by
              have hj_eq : j = (H.outWires ⟨q, hq⟩).1 :=
                hj_m.trans (min_eq_left (by have := (H.outWires ⟨q, hq⟩).2; omega))
              rw [funext hinit_m, embedCompNet_eval, MultiCompCircuit.eval_lookup H x hq]
              have hjH : j - 0 < H.numWires := by have := (H.outWires ⟨q, hq⟩).2; omega
              simp only [Nat.zero_le, hjH, ↓reduceIte, ↓reduceDIte]
              have hvecH : (fun m : Fin H.numWires =>
                  if hm : (⟨0 + m.1, by omega⟩ : Fin W1).1 < H.numWires then
                    H.initVec x ⟨(⟨0 + m.1, by omega⟩ : Fin W1).1, hm⟩
                  else false) = H.initVec x := funext fun m => by simp
              rw [hvecH, show (⟨j - 0, hjH⟩ : Fin H.numWires) = H.outWires ⟨q, hq⟩ from Fin.ext (by dsimp; omega)]; rfl
            cases hinit : G.inits ⟨k, hG_k⟩ with
            | const b =>
                simp only [hinit] at hj_off ⊢; rw [hvec]
                dsimp only [CompNet.eval, List.map_nil, List.foldl_nil, v0, C, fccCompose,
                  MultiCompCircuit.initVec, blockInitFn]
                rw [hdiv_m j hj, hmod_m j hj]; simp only [hG_k, hinit, ↓reduceDIte, WireInit.eval]
            | pos q =>
                simp only [hinit] at hj_off ⊢; by_cases hq : q < F.outLen
                · simp only [hq, ↓reduceDIte] at hj_off ⊢; rw [hvec, WireInit.eval]
                  exact hrunH F (by omega) q hq hj_off fun m => by
                    dsimp only [v0, C, fccCompose, MultiCompCircuit.initVec, blockInitFn]
                    rw [hdiv_m m.1 m.2, hmod_m m.1 m.2]; simp [hG_k, hinit, hq, show m.1 < F.numWires by omega]
                · simp only [hq, ↓reduceDIte, WireInit.eval]; rw [hvec]
                  dsimp only [CompNet.eval, List.map_nil, List.foldl_nil, v0, C, fccCompose,
                    MultiCompCircuit.initVec, blockInitFn, OracleCircuit.lookup, MultiCompCircuit.eval]
                  rw [hdiv_m j hj, hmod_m j hj, List.getElem?_eq_none (by simp; omega)]
                  simp only [hG_k, hinit, hq, ↓reduceDIte, WireInit.eval]; rfl
            | neg q =>
                simp only [hinit] at hj_off ⊢; by_cases hq : q < F.outLen
                · simp only [hq, ↓reduceDIte] at hj_off ⊢
                  rw [hvec, WireInit.eval, ← negMultiCompCircuit_eval_lookup F x hq]
                  exact hrunH (negMultiCompCircuit F) (by dsimp [negMultiCompCircuit]; omega) q hq hj_off fun m => by
                    dsimp only [v0, C, fccCompose, MultiCompCircuit.initVec, blockInitFn]
                    rw [hdiv_m m.1 m.2, hmod_m m.1 m.2]
                    have hm' : m.1 < (negMultiCompCircuit F).numWires := by dsimp [negMultiCompCircuit]; omega
                    simp [hG_k, hinit, hq, hm']
                · simp only [hq, ↓reduceDIte, WireInit.eval]; rw [hvec]
                  dsimp only [CompNet.eval, List.map_nil, List.foldl_nil, v0, C, fccCompose,
                    MultiCompCircuit.initVec, blockInitFn, OracleCircuit.lookup, MultiCompCircuit.eval]
                  rw [hdiv_m j hj, hmod_m j hj, List.getElem?_eq_none (by simp; omega)]
                  simp only [hG_k, hinit, hq, ↓reduceDIte, WireInit.eval]; rfl
          · have hwlt : w < k := by omega
            have hnot1 : ¬ k * W1 ≤ w * W1 + j := by
              have hmul : (w + 1) * W1 ≤ k * W1 := Nat.mul_le_mul_right W1 hwlt
              rw [Nat.add_mul, Nat.one_mul] at hmul; omega
            simp only [hnot1, ↓reduceIte]; exact ih_done w j hwlt hj hslot
        · rw [hconcat, compNet_eval_append]; simp only [hbound_k, ↓reduceDIte]
          change CompNet.eval ((blockCompNet F G k).map (embedCompLayer totalW (k * W1) W1 hbound_k))
            vPrev ⟨w * W1 + j, _⟩ = _
          rw [hstep]; by_cases hwk : w = k
          · omega
          · have hklt : k < w := by omega
            have h1 : k * W1 ≤ w * W1 + j := by have : k * W1 ≤ w * W1 := Nat.mul_le_mul_right W1 (by omega); omega
            have h2 : ¬ w * W1 + j - k * W1 < W1 := by
              have hmul : (k + 1) * W1 ≤ w * W1 := Nat.mul_le_mul_right W1 hklt
              rw [Nat.add_mul, Nat.one_mul] at hmul; omega
            simp only [h1, h2, ↓reduceIte, ↓reduceDIte]; exact ih_rem w j (by omega) hw hj
  let phase1Net : CompNet totalW := composePhase1Net F G; let vMid := CompNet.eval phase1Net v0
  have hmid_slot : ∀ w : Fin G.numWires,
      vMid ⟨slot w.1, hslot_lt w⟩ = (G.inits w).eval (F.eval x) := by
    intro w; have hw2 : w.1 < W2 := Nat.lt_of_lt_of_le w.2 (le_max_left _ _)
    have hmin_lt : min (blockOutOffset F G w.1) (W1 - 1) < W1 := by omega
    have h1 := (hphase1 W2 le_rfl).1 w.1 (min (blockOutOffset F G w.1) (W1 - 1)) hw2 hmin_lt rfl
    simpa [vMid, phase1Net, composePhase1Net, slot, composeSlot, w.2] using h1
  have hphase2 : ∀ (N : CompNet G.numWires) (v : Fin totalW → Bool) (u : Fin G.numWires → Bool),
      (∀ w : Fin G.numWires, v ⟨slot w.1, hslot_lt w⟩ = u w) →
      ∀ w : Fin G.numWires,
        CompNet.eval (N.map (composePhase2Layer F G)) v ⟨slot w.1, hslot_lt w⟩ = CompNet.eval N u w := by
    intro N
    induction N with
    | nil => intro v u huv w; exact huv w
    | cons L rest ih =>
        intro v u huv w; simp only [List.map_cons, CompNet.eval_cons]
        refine ih ((composePhase2Layer F G L).eval v) (L.eval u) (fun w' => ?_) w
        rw [compLayer_eval_bool, compLayer_eval_bool]
        have hdiv_w : slot w'.1 / max F.numWires 1 = w'.1 := by
          dsimp only [slot, composeSlot]; have hmin : min (blockOutOffset F G w'.1) (W1 - 1) < W1 := by omega
          dsimp only [W1] at hW1_pos hmin
          rw [Nat.mul_comm w'.1 (max F.numWires 1), Nat.mul_add_div hW1_pos, Nat.div_eq_of_lt hmin, Nat.add_zero]
        have heq_slot : slot w'.1 = composeSlot F G (slot w'.1 / max F.numWires 1) := by rw [hdiv_w]
        have hw'_div : slot w'.1 / max F.numWires 1 < G.numWires := by rw [hdiv_w]; exact w'.2
        set p := L.partner w'
        have hj_partner : (composePhase2Layer F G L).partner ⟨slot w'.1, hslot_lt w'⟩ = ⟨slot p.1, hslot_lt p⟩ := by
          dsimp only [composePhase2Layer]
          simp only [hw'_div, ↓reduceDIte]; rw [dite_eq_left_of_eq_true (eq_true heq_slot)]
          have hfin' : (⟨slot w'.1 / max F.numWires 1, hw'_div⟩ : Fin G.numWires) = w' := Fin.ext hdiv_w
          exact Fin.ext (by dsimp only [slot]; rw [hfin'])
        rw [hj_partner]
        have hm := hslot_mono
        have hlt1 : (⟨slot w'.1, hslot_lt w'⟩ < (⟨slot p.1, hslot_lt p⟩ : Fin totalW)) ↔ w' < p := (hm w' p).symm
        have hlt2 : ((⟨slot p.1, hslot_lt p⟩ : Fin totalW) < ⟨slot w'.1, hslot_lt w'⟩) ↔ p < w' := (hm p w').symm
        by_cases hwp : w' < p
        · simp only [hlt1.mpr hwp, hwp, ↓reduceIte, huv w', huv p]
        · by_cases hpw : p < w'
          · simp only [show ¬ (⟨slot w'.1, hslot_lt w'⟩ < (⟨slot p.1, hslot_lt p⟩ : Fin totalW)) from mt hlt1.mp hwp,
              hlt2.mpr hpw, hwp, hpw, ↓reduceIte, huv p, huv w']
          · simp only [show ¬ (⟨slot w'.1, hslot_lt w'⟩ < (⟨slot p.1, hslot_lt p⟩ : Fin totalW)) from mt hlt1.mp hwp,
              show ¬ ((⟨slot p.1, hslot_lt p⟩ : Fin totalW) < ⟨slot w'.1, hslot_lt w'⟩) from mt hlt2.mp hpw,
              hwp, hpw, ↓reduceIte, huv w']
  dsimp only [MultiCompCircuit.eval, MultiCompCircuit.evalVec, C, fccCompose]; congr 1; funext k
  change CompNet.eval (composePhase1Net F G ++ G.net.map (composePhase2Layer F G))
    v0 ⟨slot (G.outWires k).1, hslot_lt (G.outWires k)⟩ =
    G.evalVec (F.eval x) (G.outWires k)
  rw [compNet_eval_append]; exact hphase2 G.net vMid (G.initVec (F.eval x)) hmid_slot (G.outWires k)

/-! ## Section 4: `CC` / `FCC`, Composition Closure, `ccvWord ∈ CC`, & `AC⁰(CCV) = CC` -/

/-- Polynomial-size Boolean fanout-1 comparator circuit decision class (`InCCCircuit`):
languages decided by well-formed `CompCircuit` families of polynomial wire count and depth. -/
def InCCCircuit (L : Word → Bool) : Prop :=
  ∃ (A k : Nat) (C : Nat → CompCircuit),
    (∀ n, (C n).WellFormed ∧ (C n).varCount = n ∧ (C n).numWires ≤ A * (n + 2) ^ k ∧
      (C n).net.length ≤ A * (n + 2) ^ k) ∧
    ∀ x : Word, (C x.length).eval x = L x

/-- Polynomial-size Boolean fanout-1 comparator circuit function/search class (`InFCCCircuit`):
word functions computed by well-formed `MultiCompCircuit` families of polynomial wire count, depth,
and output length. -/
def InFCCCircuit (f : Word → Word) : Prop :=
  ∃ (A k : Nat) (C : Nat → MultiCompCircuit),
    (∀ n, (C n).WellFormed ∧ (C n).varCount = n ∧ (C n).numWires ≤ A * (n + 2) ^ k ∧
      (C n).net.length ≤ A * (n + 2) ^ k ∧ (C n).outLen ≤ A * (n + 2) ^ k) ∧
    ∀ x : Word, (C x.length).eval x = f x

/-- Uniform `CC` decision class: polynomial-size fanout-1 comparator circuit families
(`InCCCircuit`) with uniform polynomial-time deciders (`InBM_P`). -/
def InCC (L : Word → Bool) : Prop := InCCCircuit L ∧ InBM_P L

/-- Uniform `FCC` search/function class: polynomial-size fanout-1 comparator circuit families
(`InFCCCircuit`) with uniform polynomial-time transducers (`InBM_FP`). -/
def InFCC (f : Word → Word) : Prop := InFCCCircuit f ∧ InBM_FP f

/-- Helper polynomial composition bound: `A * (B * (n + 2) ^ k₁ + 2) ^ k₂` fits in a single
monomial `A * (B + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂)`. -/
theorem poly_comp_bound (A B k₁ k₂ n : Nat) :
    A * (B * (n + 2) ^ k₁ + 2) ^ k₂ ≤ A * (B + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by
  have hpow : 1 ≤ (n + 2) ^ k₁ := Nat.pow_pos (by omega)
  have hbase : B * (n + 2) ^ k₁ + 2 ≤ (B + 2) * (n + 2) ^ k₁ := by rw [Nat.add_mul]; omega
  calc A * (B * (n + 2) ^ k₁ + 2) ^ k₂
      ≤ A * ((B + 2) * (n + 2) ^ k₁) ^ k₂ := Nat.mul_le_mul_left A (Nat.pow_le_pow_left hbase k₂)
    _ = A * ((B + 2) ^ k₂ * ((n + 2) ^ k₁) ^ k₂) := by rw [Nat.mul_pow]
    _ = A * (B + 2) ^ k₂ * (n + 2) ^ (k₁ * k₂) := by rw [← Nat.pow_mul, Nat.mul_assoc]
private theorem cc_sum_map_le {α : Type*} (l : List α) (f : α → Nat) (M : Nat)
    (h : ∀ a ∈ l, f a ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]; have h1 := h a List.mem_cons_self
      have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
      rw [Nat.add_mul, Nat.one_mul]; omega
private theorem cc_length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (M : Nat)
    (h : ∀ a ∈ l, (f a).length ≤ M) : (l.flatMap f).length ≤ l.length * M := by
  rw [List.length_flatMap]; exact cc_sum_map_le l (fun a => (f a).length) M h

/-- `fccCompose` preserves well-formedness and inherits `F.varCount`. -/
theorem fccCompose_wellFormed (F G : MultiCompCircuit) (hF : F.WellFormed) :
    (fccCompose F G).WellFormed ∧ (fccCompose F G).varCount = F.varCount := by
  refine ⟨⟨Nat.mul_pos (by omega) (by omega), fun w => ?_⟩, rfl⟩
  dsimp only [fccCompose, blockInitFn]; set b := w.1 / max F.numWires 1; set j := w.1 % max F.numWires 1
  have hj_lt : j < max F.numWires 1 := Nat.mod_lt _ (by omega); by_cases hb : b < G.numWires
  · simp only [hb, ↓reduceDIte]
    cases G.inits ⟨b, hb⟩ with
    | const _ => rfl
    | pos q =>
        by_cases hq : q < F.outLen
        · by_cases hj : j < F.numWires
          · simp only [hq, hj, ↓reduceDIte]; exact hF.2 ⟨j, hj⟩
          · simp only [hq, hj, ↓reduceDIte]; rfl
        · simp only [hq, ↓reduceDIte]; rfl
    | neg q =>
        by_cases hq : q < F.outLen
        · simp only [hq, ↓reduceDIte]; dsimp only [negMultiCompCircuit]; by_cases hj : j < F.numWires
          · simp only [hj, ↓reduceDIte, WireInit.valid_negate]; exact hF.2 ⟨F.numWires - 1 - j, by omega⟩
          · simp only [hj, ↓reduceDIte]; rfl
        · simp only [hq, ↓reduceDIte]; rfl
  · simp only [hb, ↓reduceDIte]; rfl

/-- Depth upper bound for `fccCompose F G`. -/
theorem fccCompose_depth (F G : MultiCompCircuit) :
    (fccCompose F G).net.length ≤ F.net.length * max G.numWires 1 + G.net.length := by
  dsimp only [fccCompose, composePhase1Net]; rw [List.length_append, List.length_map]
  have h1 := cc_length_flatMap_le (List.range (max G.numWires 1)) (fun w =>
    if h : w * max F.numWires 1 + max F.numWires 1 ≤ max G.numWires 1 * max F.numWires 1 then
      (blockCompNet F G w).map (embedCompLayer _ (w * max F.numWires 1) (max F.numWires 1) h)
    else []) F.net.length (fun w _ => by
      by_cases h : w * max F.numWires 1 + max F.numWires 1 ≤ max G.numWires 1 * max F.numWires 1
      · simp only [h, ↓reduceDIte, List.length_map]; dsimp only [blockCompNet]; by_cases hw : w < G.numWires
        · simp only [hw, ↓reduceDIte]
          cases G.inits ⟨w, hw⟩ with
          | const _ => simp
          | pos q => by_cases hq : q < F.outLen <;> simp [hq]
          | neg q => by_cases hq : q < F.outLen <;> simp [hq, negMultiCompCircuit]
        · simp only [hw, ↓reduceDIte]; simp
      · simp only [h, ↓reduceDIte]; exact Nat.zero_le _)
  rw [List.length_range] at h1
  have h1' : (List.flatMap (fun w =>
      if h : w * max F.numWires 1 + max F.numWires 1 ≤ max G.numWires 1 * max F.numWires 1 then
        (blockCompNet F G w).map (embedCompLayer _ (w * max F.numWires 1) (max F.numWires 1) h)
      else []) (List.range (max G.numWires 1))).length ≤ F.net.length * max G.numWires 1 := by
    rw [Nat.mul_comm F.net.length (max G.numWires 1)]; exact h1
  exact Nat.add_le_add_right h1' _

/-- **`FCC` Circuit Composition Closure (`InFCCCircuit`):** composing any two polynomial-size
multi-output comparator circuit families stays in `InFCCCircuit`. -/
theorem inFCCCircuit_comp {f g : Word → Word} (hf : InFCCCircuit f) (hg : InFCCCircuit g) :
    InFCCCircuit (fun x => g (f x)) := by
  obtain ⟨A₁, k₁, CF, hCF, hFeval⟩ := hf; obtain ⟨A₂, k₂, CG, hCG, hGeval⟩ := hg
  let mLen (n : Nat) : Nat := (CF n).outLen; let C (n : Nat) : MultiCompCircuit := fccCompose (CF n) (CG (mLen n))
  let M₂ := max A₂ 1 * (A₁ + 2) ^ k₂ + 1; let A := max (max A₁ 1 * M₂) (M₂ * max A₁ 1 + M₂) + 1
  refine ⟨A, k₁ + k₁ * k₂, C, fun n => ?_, fun x => ?_⟩
  · have hF := hCF n; have hG := hCG (mLen n); have hpow1 : 1 ≤ (n + 2) ^ k₁ := Nat.pow_pos (by omega)
    have hpow2 : 1 ≤ (n + 2) ^ (k₁ * k₂) := Nat.pow_pos (by omega)
    have hpow12 : (n + 2) ^ (k₁ + k₁ * k₂) = (n + 2) ^ k₁ * (n + 2) ^ (k₁ * k₂) := Nat.pow_add _ _ _
    have hG_poly : ∀ v, v ≤ A₂ * (mLen n + 2) ^ k₂ → v ≤ M₂ * (n + 2) ^ (k₁ * k₂) := fun v hv =>
      Nat.le_trans (Nat.le_trans hv (Nat.mul_le_mul (le_max_left _ _)
        (Nat.pow_le_pow_left (Nat.add_le_add_right hF.2.2.2.2 2) k₂)))
        (Nat.le_trans (poly_comp_bound (max A₂ 1) A₁ k₁ k₂ n) (Nat.mul_le_mul_right _ (by dsimp only [M₂]; omega)))
    have hGW : max (CG (mLen n)).numWires 1 ≤ M₂ * (n + 2) ^ (k₁ * k₂) :=
      max_le (hG_poly _ hG.2.2.1) (Nat.le_trans (by dsimp only [M₂]; omega) (Nat.le_mul_of_pos_right M₂ hpow2))
    have hFW : max (CF n).numWires 1 ≤ max A₁ 1 * (n + 2) ^ k₁ :=
      max_le (Nat.le_trans hF.2.2.1 (Nat.mul_le_mul_right _ (le_max_left _ _)))
        (Nat.le_trans (le_max_right A₁ 1) (Nat.le_mul_of_pos_right _ hpow1))
    have hFD : (CF n).net.length ≤ max A₁ 1 * (n + 2) ^ k₁ :=
      Nat.le_trans hF.2.2.2.1 (Nat.mul_le_mul_right _ (le_max_left _ _))
    have hGD : (CG (mLen n)).net.length ≤ M₂ * (n + 2) ^ (k₁ * k₂) := hG_poly _ hG.2.2.2.1
    have hGO : (CG (mLen n)).outLen ≤ M₂ * (n + 2) ^ (k₁ * k₂) := hG_poly _ hG.2.2.2.2
    have hwf := fccCompose_wellFormed (CF n) (CG (mLen n)) hF.1
    have hM2_le : M₂ * (n + 2) ^ (k₁ * k₂) ≤ M₂ * ((n + 2) ^ k₁ * (n + 2) ^ (k₁ * k₂)) := by
      rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right M₂ hpow1)
    refine ⟨hwf.1, hwf.2.trans hF.2.1, ?_, ?_, ?_⟩
    · dsimp only [C, fccCompose]
      calc max (CG (mLen n)).numWires 1 * max (CF n).numWires 1
          ≤ (M₂ * (n + 2) ^ (k₁ * k₂)) * (max A₁ 1 * (n + 2) ^ k₁) := Nat.mul_le_mul hGW hFW
        _ = (max A₁ 1 * M₂) * ((n + 2) ^ k₁ * (n + 2) ^ (k₁ * k₂)) := by ring
        _ ≤ A * (n + 2) ^ (k₁ + k₁ * k₂) := by rw [hpow12]; exact Nat.mul_le_mul_right _ (by dsimp only [A]; omega)
    · calc (C n).net.length
          ≤ (CF n).net.length * max (CG (mLen n)).numWires 1 + (CG (mLen n)).net.length := fccCompose_depth _ _
        _ ≤ (max A₁ 1 * (n + 2) ^ k₁) * (M₂ * (n + 2) ^ (k₁ * k₂)) + M₂ * (n + 2) ^ (k₁ * k₂) :=
            Nat.add_le_add (Nat.mul_le_mul hFD hGW) hGD
        _ ≤ (M₂ * max A₁ 1) * ((n + 2) ^ k₁ * (n + 2) ^ (k₁ * k₂)) +
              M₂ * ((n + 2) ^ k₁ * (n + 2) ^ (k₁ * k₂)) := by
            have hrearr : (max A₁ 1 * (n + 2) ^ k₁) * (M₂ * (n + 2) ^ (k₁ * k₂)) =
                (M₂ * max A₁ 1) * ((n + 2) ^ k₁ * (n + 2) ^ (k₁ * k₂)) := by
              calc (max A₁ 1 * (n + 2) ^ k₁) * (M₂ * (n + 2) ^ (k₁ * k₂))
                  = max A₁ 1 * ((n + 2) ^ k₁ * (M₂ * (n + 2) ^ (k₁ * k₂))) := Nat.mul_assoc _ _ _
                _ = max A₁ 1 * (M₂ * ((n + 2) ^ k₁ * (n + 2) ^ (k₁ * k₂))) := by
                    rw [Nat.mul_left_comm ((n + 2) ^ k₁) M₂]
                _ = (M₂ * max A₁ 1) * ((n + 2) ^ k₁ * (n + 2) ^ (k₁ * k₂)) := by
                    rw [← Nat.mul_assoc, Nat.mul_comm (max A₁ 1) M₂]
            rw [hrearr]; exact Nat.add_le_add_left hM2_le _
        _ = (M₂ * max A₁ 1 + M₂) * ((n + 2) ^ k₁ * (n + 2) ^ (k₁ * k₂)) := (Nat.add_mul _ _ _).symm
        _ ≤ A * (n + 2) ^ (k₁ + k₁ * k₂) := by rw [hpow12]; exact Nat.mul_le_mul_right _ (by dsimp only [A]; omega)
    · dsimp only [C, fccCompose]
      calc (CG (mLen n)).outLen ≤ M₂ * ((n + 2) ^ k₁ * (n + 2) ^ (k₁ * k₂)) := Nat.le_trans hGO hM2_le
        _ ≤ A * (n + 2) ^ (k₁ + k₁ * k₂) := by rw [hpow12]; exact Nat.mul_le_mul_right _ (by dsimp only [A]; omega)
  · dsimp only [C]; rw [fccCompose_eval _ _ (hCF x.length).1.1 (hCG (mLen x.length)).1.1 x, hFeval x]
    have hm : mLen x.length = (f x).length := by dsimp only [mLen]; rw [← hFeval x, MultiCompCircuit.eval_length]
    rw [hm, hGeval (f x)]

/-- **Uniform `FCC` Composition Closure (`InFCC`):** composing two uniform `FCC` word functions stays in `InFCC`. -/
theorem inFCC_comp {f g : Word → Word} (hf : InFCC f) (hg : InFCC g) : InFCC (fun x => g (f x)) :=
  ⟨inFCCCircuit_comp hf.1 hg.1,
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (PNP.HeytingFPBinaryBridge.core_comp
        ((PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn g).mpr hg.2)
        ((PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf.2))⟩

/-- Composing a language `L ∈ InCCCircuit` with an `InFCCCircuit` reduction stays in `InCCCircuit`. -/
theorem inCCCircuit_comp_fcc {L : Word → Bool} {f : Word → Word} (hL : InCCCircuit L) (hf : InFCCCircuit f) :
    InCCCircuit (fun x => L (f x)) := by
  have hLf : InFCCCircuit (fun x => [L x]) := by
    obtain ⟨A, k, C, hC, hEval⟩ := hL; refine ⟨max A 1, k, fun n => (C n).toMulti, fun n => ?_, fun x => ?_⟩
    · refine ⟨(hC n).1, (hC n).2.1,
        Nat.le_trans (hC n).2.2.1 (Nat.mul_le_mul_right _ (le_max_left _ _)),
        Nat.le_trans (hC n).2.2.2 (Nat.mul_le_mul_right _ (le_max_left _ _)),
        Nat.le_trans (le_max_right A 1) (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))⟩
    · dsimp only [MultiCompCircuit.eval, MultiCompCircuit.evalVec, CompCircuit.toMulti,
        List.ofFn_succ, List.ofFn_zero]
      exact congrArg (fun b => [b]) (hEval x)
  obtain ⟨A, k, C, hC, hEval⟩ := inFCCCircuit_comp hf hLf
  have hOpos : ∀ n, 0 < (C n).outLen := fun n => by
    have h1 := MultiCompCircuit.eval_length (C n) (List.replicate n false); have h2 := hEval (List.replicate n false)
    rw [List.length_replicate] at h2; rw [h2] at h1; simp only [List.length_singleton] at h1; omega
  refine ⟨A, k, fun n =>
    { numWires := (C n).numWires
      varCount := (C n).varCount
      inits := (C n).inits
      net := (C n).net
      outWire := (C n).outWires ⟨0, hOpos n⟩ },
    fun n => ⟨(hC n).1, (hC n).2.1, (hC n).2.2.1, (hC n).2.2.2.1⟩, fun x => ?_⟩
  have hbit := MultiCompCircuit.eval_lookup (C x.length) x (k := 0) (hOpos x.length); rw [hEval x] at hbit
  exact hbit.symm

/-- **Uniform `CC` Closure Under `FCC` Many-One Reductions:** if `L ∈ InCC` and `f ∈ InFCC`, then `L ∘ f ∈ InCC`. -/
theorem inCC_comp_fcc {L : Word → Bool} {f : Word → Word} (hL : InCC L) (hf : InFCC f) : InCC (fun x => L (f x)) := by
  refine ⟨inCCCircuit_comp_fcc hL.1 hf.1, ?_⟩
  have hLf : InBM_FP (fun x => [L x]) := (bmPolyTimeFn_singleton_iff_inBM_P L).mpr hL.2
  have hcomp : InBM_FP (fun x => [L (f x)]) :=
    (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp
      (PNP.HeytingFPBinaryBridge.core_comp
        ((PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mpr hLf)
        ((PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf.2))
  exact (bmPolyTimeFn_singleton_iff_inBM_P _).mp hcomp

/-- Constant-output 1-wire, 0-depth comparator circuit. -/
def constCompCircuit (n : Nat) (b : Bool) : CompCircuit where
  numWires := 1; varCount := n; inits _ := .const b; net := []; outWire := ⟨0, by omega⟩

/-- `constCompCircuit n b` evaluates to `b`. -/
@[simp] theorem constCompCircuit_eval (n : Nat) (b : Bool) (x : Word) :
    (constCompCircuit n b).eval x = b := rfl

/-- Single-literal 1-wire, 0-depth comparator circuit reading `x[idx]` (or `!x[idx]`). -/
def litCompCircuit (n idx : Nat) (isNeg : Bool) : CompCircuit where
  numWires := 1; varCount := n; inits _ := if isNeg then .neg idx else .pos idx
  net := []; outWire := ⟨0, by omega⟩

/-- `litCompCircuit n idx isNeg` evaluates to `if isNeg then !x[idx] else x[idx]`. -/
@[simp] theorem litCompCircuit_eval (n idx : Nat) (isNeg : Bool) (x : Word) :
    (litCompCircuit n idx isNeg).eval x =
      if isNeg then !OracleCircuit.lookup x idx else OracleCircuit.lookup x idx := by
  dsimp only [litCompCircuit, CompCircuit.eval, CompCircuit.evalVec, CompCircuit.initVec,
    CompNet.eval, List.foldl_nil]
  cases isNeg <;> rfl

/-- Shifts every input-literal wire index in a `CompCircuit` by `off`. -/
def shiftCompCircuit (n off : Nat) (C : CompCircuit) : CompCircuit where
  numWires := C.numWires; varCount := n; net := C.net; outWire := C.outWire
  inits w := match C.inits w with
    | .const b => .const b | .pos idx => .pos (off + idx) | .neg idx => .neg (off + idx)

/-- Exact evaluation of `shiftCompCircuit` on `w` equals `C.eval (w.drop off)`. -/
theorem shiftCompCircuit_eval (n off : Nat) (C : CompCircuit) (w : Word) :
    (shiftCompCircuit n off C).eval w = C.eval (w.drop off) := by
  dsimp only [shiftCompCircuit, CompCircuit.eval, CompCircuit.evalVec]
  have hinit : (shiftCompCircuit n off C).initVec w = C.initVec (w.drop off) := by
    funext i; dsimp only [CompCircuit.initVec, shiftCompCircuit]
    cases C.inits i <;> simp [WireInit.eval, OracleCircuit.lookup, List.getElem?_drop]
  exact congrFun (congrArg (CompNet.eval C.net) hinit) C.outWire

/-- Combines two comparator circuits `C₁, C₂` via a single `AND` (`isOr = false`) or `OR`
(`isOr = true`) comparator gate on disjoint wire ranges. -/
def binCompCircuit (isOr : Bool) (C₁ C₂ : CompCircuit) : CompCircuit where
  numWires := C₁.numWires + C₂.numWires
  varCount := C₁.varCount
  inits w :=
    if h : w.1 < C₁.numWires then C₁.inits ⟨w.1, h⟩
    else C₂.inits ⟨w.1 - C₁.numWires, by omega⟩
  net :=
    C₁.net.map (embedCompLayer (C₁.numWires + C₂.numWires) 0 C₁.numWires (by omega)) ++
    C₂.net.map (embedCompLayer (C₁.numWires + C₂.numWires) C₁.numWires C₂.numWires (by omega)) ++
    [pairLayer (C₁.numWires + C₂.numWires) C₁.outWire.1 (C₁.numWires + C₂.outWire.1)]
  outWire :=
    if isOr then ⟨C₁.numWires + C₂.outWire.1, by omega⟩ else ⟨C₁.outWire.1, by omega⟩

/-- Exact evaluation of `binCompCircuit isOr C₁ C₂`. -/
theorem binCompCircuit_eval (isOr : Bool) (C₁ C₂ : CompCircuit) (x : Word) : (binCompCircuit isOr C₁ C₂).eval x =
      if isOr then (C₁.eval x || C₂.eval x) else (C₁.eval x && C₂.eval x) := by
  let W := C₁.numWires + C₂.numWires; let v0 : Fin W → Bool := (binCompCircuit isOr C₁ C₂).initVec x
  let N₁ := C₁.net.map (embedCompLayer W 0 C₁.numWires (by omega))
  let N₂ := C₂.net.map (embedCompLayer W C₁.numWires C₂.numWires (by omega)); let v1 := CompNet.eval N₁ v0
  let v2 := CompNet.eval N₂ v1
  have hv1_lo : ∀ j : Fin C₁.numWires, v1 ⟨j.1, by omega⟩ = C₁.evalVec x j := fun j => by
    have he := congrFun (embedCompNet_eval (M := W) (off := 0) (W := C₁.numWires) (by omega) C₁.net v0) ⟨j.1, by omega⟩
    simp only [Nat.zero_le, Nat.sub_zero, j.2, ↓reduceIte, ↓reduceDIte] at he
    rw [show v1 ⟨j.1, by omega⟩ = _ from he]; congr 1; funext k; simp [v0, binCompCircuit, CompCircuit.initVec, k.2]
  have hv1_hi : ∀ j : Fin C₂.numWires, v1 ⟨C₁.numWires + j.1, by omega⟩ = C₂.initVec x j := fun j => by
    have hj := j.2
    have he := congrFun (embedCompNet_eval (M := W) (off := 0) (W := C₁.numWires) (by omega) C₁.net v0)
      ⟨C₁.numWires + j.1, by omega⟩
    simp only [Nat.zero_le, show ¬ (C₁.numWires + j.1 - 0 < C₁.numWires) by omega, ↓reduceIte, ↓reduceDIte] at he
    rw [show v1 ⟨C₁.numWires + j.1, by omega⟩ = _ from he]; dsimp only [v0, binCompCircuit, CompCircuit.initVec]
    simp only [show ¬ (C₁.numWires + j.1 < C₁.numWires) by omega, ↓reduceDIte]
    have hsub : (⟨C₁.numWires + j.1 - C₁.numWires, by omega⟩ : Fin C₂.numWires) = j :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hsub]
  have hv2_lo : v2 ⟨C₁.outWire.1, by omega⟩ = C₁.eval x := by
    have h1o := C₁.outWire.2
    have he := congrFun (embedCompNet_eval (M := W) (off := C₁.numWires) (W := C₂.numWires) (by omega)
      C₂.net v1) ⟨C₁.outWire.1, by omega⟩
    simp only [show ¬ (C₁.numWires ≤ C₁.outWire.1) by omega, ↓reduceIte] at he
    rw [show v2 ⟨C₁.outWire.1, by omega⟩ = _ from he, hv1_lo C₁.outWire]; rfl
  have hv2_hi : v2 ⟨C₁.numWires + C₂.outWire.1, by omega⟩ = C₂.eval x := by
    have h2o := C₂.outWire.2
    have he := congrFun (embedCompNet_eval (M := W) (off := C₁.numWires) (W := C₂.numWires) (by omega)
      C₂.net v1) ⟨C₁.numWires + C₂.outWire.1, by omega⟩
    simp only [show C₁.numWires ≤ C₁.numWires + C₂.outWire.1 by omega,
      show C₁.numWires + C₂.outWire.1 - C₁.numWires < C₂.numWires by omega, ↓reduceIte, ↓reduceDIte] at he
    rw [show v2 ⟨C₁.numWires + C₂.outWire.1, by omega⟩ = _ from he]
    have hsub : (⟨C₁.numWires + C₂.outWire.1 - C₁.numWires, by omega⟩ : Fin C₂.numWires) = C₂.outWire :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hsub]; dsimp only [CompCircuit.eval, CompCircuit.evalVec]; congr 1; funext k; exact hv1_hi k
  have hfin : (CompNet.eval (binCompCircuit isOr C₁ C₂).net v0) =
      (pairLayer W C₁.outWire.1 (C₁.numWires + C₂.outWire.1)).eval v2 := by
    dsimp only [binCompCircuit]; rw [compNet_eval_append, compNet_eval_append]; rfl
  dsimp only [CompCircuit.eval, CompCircuit.evalVec]
  change (CompNet.eval (binCompCircuit isOr C₁ C₂).net v0) (binCompCircuit isOr C₁ C₂).outWire = _
  rw [hfin, eval_pairLayer_of_lt (by omega) (by omega) (by have := C₁.outWire.2; omega) v2, hv2_lo, hv2_hi]
  have hne : C₁.numWires + C₂.outWire.1 ≠ C₁.outWire.1 := by have := C₁.outWire.2; omega
  cases isOr with
  | true => dsimp only [binCompCircuit]; simp only [↓reduceIte, hne]; rfl
  | false => dsimp only [binCompCircuit]; simp only [Bool.false_eq_true, ↓reduceIte]; rfl

/-- `binCompCircuit` preserves well-formedness when `C₁.varCount = C₂.varCount`. -/
theorem binCompCircuit_wellFormed (isOr : Bool) {C₁ C₂ : CompCircuit}
    (h1 : C₁.WellFormed) (h2 : C₂.WellFormed) (hvc : C₁.varCount = C₂.varCount) :
    (binCompCircuit isOr C₁ C₂).WellFormed ∧ (binCompCircuit isOr C₁ C₂).varCount = C₁.varCount := by
  have h1p := h1.1; have h2p := h2.1; refine ⟨⟨by dsimp [binCompCircuit]; omega, fun w => ?_⟩, rfl⟩
  have hwlt : w.1 < C₁.numWires + C₂.numWires := w.2; dsimp only [binCompCircuit]; by_cases h : w.1 < C₁.numWires
  · simp only [h, ↓reduceDIte]; exact h1.2 ⟨w.1, h⟩
  · simp only [h, ↓reduceDIte]; rw [hvc]; exact h2.2 ⟨w.1 - C₁.numWires, by omega⟩

/-- Folds a list of comparator circuits with `AND` (`isOr = false`) or `OR` (`isOr = true`). -/
def foldCompCircuit (isOr : Bool) (n : Nat) : List CompCircuit → CompCircuit
  | [] => constCompCircuit n (!isOr)
  | [c] => c
  | c :: rest => binCompCircuit isOr c (foldCompCircuit isOr n rest)

/-- Exact evaluation of `foldCompCircuit`. -/
theorem foldCompCircuit_eval (isOr : Bool) (n : Nat) (x : Word) : ∀ cs : List CompCircuit,
      (foldCompCircuit isOr n cs).eval x =
        if isOr then cs.any (fun c => c.eval x) else cs.all (fun c => c.eval x)
  | [] => by cases isOr <;> rfl
  | [c] => by cases isOr <;> simp [foldCompCircuit]
  | c :: c' :: rest => by
      dsimp only [foldCompCircuit]; rw [binCompCircuit_eval, foldCompCircuit_eval isOr n x (c' :: rest)]
      cases isOr <;> simp

/-- Well-formedness and linear wire/depth bounds for `foldCompCircuit`. -/
theorem foldCompCircuit_bounds (isOr : Bool) (n : Nat) :
    ∀ cs : List CompCircuit, (∀ c ∈ cs, c.WellFormed ∧ c.varCount = n) →
      (foldCompCircuit isOr n cs).WellFormed ∧ (foldCompCircuit isOr n cs).varCount = n ∧
      (foldCompCircuit isOr n cs).numWires ≤ 1 + (cs.map (·.numWires)).sum ∧
      (foldCompCircuit isOr n cs).net.length ≤ cs.length + (cs.map (·.net.length)).sum
  | [], _ => ⟨⟨Nat.zero_lt_one, fun _ => rfl⟩, rfl, by simp [foldCompCircuit, constCompCircuit],
      by simp [foldCompCircuit, constCompCircuit]⟩
  | [c], hc =>
      let h := hc c List.mem_cons_self
      ⟨h.1, h.2, by simp [foldCompCircuit], by simp [foldCompCircuit]⟩
  | c :: c' :: rest, hc => by
      have h1 := hc c List.mem_cons_self; have h2 := foldCompCircuit_bounds isOr n (c' :: rest)
        (fun d hd => hc d (List.mem_cons_of_mem c hd))
      have hbin := binCompCircuit_wellFormed isOr h1.1 h2.1 (h1.2.trans h2.2.1.symm)
      refine ⟨hbin.1, hbin.2.trans h1.2, ?_, ?_⟩
      · dsimp only [foldCompCircuit, binCompCircuit]; simp only [List.map_cons, List.sum_cons] at h2 ⊢; omega
      · dsimp only [foldCompCircuit, binCompCircuit]
        simp only [List.length_append, List.length_map, List.length_cons, List.length_nil,
          List.map_cons, List.sum_cons] at h2 ⊢
        omega

/-- Uniform wire/depth bounds for `foldCompCircuit`. -/
theorem foldCompCircuit_uniform_bounds (isOr : Bool) (n W D : Nat) (cs : List CompCircuit)
    (hwf : ∀ c ∈ cs, c.WellFormed ∧ c.varCount = n)
    (hW : ∀ c ∈ cs, c.numWires ≤ W) (hD : ∀ c ∈ cs, c.net.length ≤ D) :
    (foldCompCircuit isOr n cs).WellFormed ∧ (foldCompCircuit isOr n cs).varCount = n ∧
    (foldCompCircuit isOr n cs).numWires ≤ 1 + cs.length * W ∧
    (foldCompCircuit isOr n cs).net.length ≤ cs.length * (D + 1) := by
  have hb := foldCompCircuit_bounds isOr n cs hwf
  refine ⟨hb.1, hb.2.1, Nat.le_trans hb.2.2.1 (Nat.add_le_add_left (cc_sum_map_le cs (·.numWires) W hW) 1), ?_⟩
  have h1 := cc_sum_map_le cs (·.net.length) D hD; have h2 := hb.2.2.2; rw [Nat.mul_add, Nat.mul_one]; omega

/-- Comparator circuit checking a fixed unary header `1^W 0 1^D 0 1^outW 0`. -/
def ccvHeaderMatchCircuit (n W D outW : Nat) : CompCircuit :=
  let bits : List Bool :=
    List.replicate W true ++ [false] ++ List.replicate D true ++ [false] ++ List.replicate outW true ++ [false]
  foldCompCircuit false n
    ((List.range bits.length).map fun i => litCompCircuit n i (!(bits.getD i false)))

/-- Exact evaluation of `ccvHeaderMatchCircuit`. -/
theorem ccvHeaderMatchCircuit_eval (n W D outW : Nat) (w : Word) (hlen : W + 1 + D + 1 + outW + 1 ≤ w.length) :
    (ccvHeaderMatchCircuit n W D outW).eval w =
      decide (w.take (W + 1 + D + 1 + outW + 1) =
        List.replicate W true ++ [false] ++ List.replicate D true ++ [false] ++
          List.replicate outW true ++ [false]) := by
  let bits : List Bool :=
    List.replicate W true ++ [false] ++ List.replicate D true ++ [false] ++ List.replicate outW true ++ [false]
  have hblen : bits.length = W + 1 + D + 1 + outW + 1 := by simp [bits]; omega
  dsimp only [ccvHeaderMatchCircuit]; rw [foldCompCircuit_eval]
  simp only [Bool.false_eq_true, ↓reduceIte, List.all_map, Function.comp_def]
  apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · intro hall; apply List.ext_getElem
    · rw [List.length_take, Nat.min_eq_left hlen, hblen]
    · intro i _ hi2; have hib : i < bits.length := hi2; have hiw : i < w.length := by omega
      have hci := hall i hib; rw [litCompCircuit_eval] at hci
      have hbi : bits.getD i false = bits[i]'hib := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hib]; rfl
      have hwi : OracleCircuit.lookup w i = w[i]'hiw := by
        dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hiw]; rfl
      rw [hbi, hwi] at hci; rw [List.getElem_take]
      cases hb : bits[i]'hib <;> cases hw : w[i]'hiw <;> simp [hb, hw] at hci ⊢
  · intro heq i hi2; have hih : i < W + 1 + D + 1 + outW + 1 := by rw [← hblen]; exact hi2
    have hiw : i < w.length := (by omega); rw [litCompCircuit_eval]
    have hbi : bits.getD i false = bits[i]'hi2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]; rfl
    have hwi : OracleCircuit.lookup w i = w[i]'hiw := by
      dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hiw]; rfl
    have hget : w[i]'hiw = bits[i]'hi2 := by
      have h1 := congrArg (fun l => l[i]?) heq; rw [List.getElem?_take] at h1
      simp only [hih, ↓reduceIte, List.getElem?_eq_getElem hiw, List.getElem?_eq_getElem hi2] at h1
      exact Option.some.inj h1
    rw [hbi, hwi, hget]; cases bits[i]'hi2 <;> rfl

/-- `validGridLayer W row = true` iff no wire `i < W` appears in two distinct active pairs. -/
theorem validGridLayer_iff_no_pair_conflict (W : Nat) (row : Fin (pairCount W) → Bool) : validGridLayer W row = true ↔
      ∀ i < W, ∀ (p₁ p₂ : Fin (pairCount W)), p₁.1 < p₂.1 →
        (((orderedPairs W).getD p₁.1 (0, 0)).1 = i ∨ ((orderedPairs W).getD p₁.1 (0, 0)).2 = i) →
        (((orderedPairs W).getD p₂.1 (0, 0)).1 = i ∨ ((orderedPairs W).getD p₂.1 (0, 0)).2 = i) →
        (!(row p₁) || !(row p₂)) = true := by
  dsimp only [validGridLayer]; simp only [List.all_eq_true]
  have hplen : (orderedPairs W).length = pairCount W := orderedPairs_length W
  have hzip_mem : ∀ p : Fin (pairCount W),
      ((orderedPairs W).getD p.1 (0, 0), p.1) ∈ (orderedPairs W).zipIdx := fun p => by
    let ops := orderedPairs W; have hp : p.1 < ops.length := by dsimp [ops]; omega
    have hgd : ops.getD p.1 (0, 0) = ops[p.1]'hp := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]; rfl
    change (ops.getD p.1 (0, 0), p.1) ∈ ops.zipIdx; rw [hgd]; have hzp : p.1 < ops.zipIdx.length := by simp [hp]
    have hget : ops.zipIdx[p.1]'hzp = (ops[p.1]'hp, p.1) := (by simp); rw [← hget]; exact List.getElem_mem hzp
  constructor
  · intro hdeg i hi p₁ p₂ hlt hinc1 hinc2; by_contra hboth
    have hr1 : row p₁ = true := by cases h1 : row p₁ <;> simp [h1] at hboth ⊢
    have hr2 : row p₂ = true := by cases h2 : row p₂ <;> simp [hr1, h2] at hboth ⊢
    let pred : (Nat × Nat) × Nat → Bool := fun ((a, b), pIdx) =>
      if h : pIdx < pairCount W then row ⟨pIdx, h⟩ && (a == i || b == i) else false
    have hm1 : ((orderedPairs W).getD p₁.1 (0, 0), p₁.1) ∈ (orderedPairs W).zipIdx.filter pred := by
      rw [List.mem_filter]; refine ⟨hzip_mem p₁, ?_⟩
      dsimp only [pred]; simp only [p₁.2, ↓reduceDIte, hr1, Bool.true_and, Bool.or_eq_true, beq_iff_eq]; exact hinc1
    have hm2 : ((orderedPairs W).getD p₂.1 (0, 0), p₂.1) ∈ (orderedPairs W).zipIdx.filter pred := by
      rw [List.mem_filter]; refine ⟨hzip_mem p₂, ?_⟩
      dsimp only [pred]; simp only [p₂.2, ↓reduceDIte, hr2, Bool.true_and, Bool.or_eq_true, beq_iff_eq]; exact hinc2
    have hle1 : ((orderedPairs W).zipIdx.filter pred).length ≤ 1 :=
      of_decide_eq_true (hdeg ⟨i, hi⟩ (List.mem_finRange _))
    cases hfl : (orderedPairs W).zipIdx.filter pred with
    | nil => rw [hfl] at hm1; cases hm1
    | cons a tl =>
        cases tl with
        | nil =>
            rw [hfl, List.mem_singleton] at hm1 hm2; have heq := hm1.trans hm2.symm
            have hpEq : p₁.1 = p₂.1 := congrArg Prod.snd heq; omega
        | cons b tl2 => rw [hfl] at hle1; simp at hle1
  · intro hno i _; rw [decide_eq_true_eq]
    let pred : (Nat × Nat) × Nat → Bool := fun ((a, b), pIdx) =>
      if h : pIdx < pairCount W then row ⟨pIdx, h⟩ && (a == i.1 || b == i.1) else false
    have hnd : ((orderedPairs W).zipIdx.filter pred).Nodup := by
      refine List.Nodup.filter pred ?_
      rw [List.nodup_iff_injective_getElem]; intro a b hab; have h1 := congrArg Prod.snd hab
      simp at h1; exact Fin.ext h1
    change ((orderedPairs W).zipIdx.filter pred).length ≤ 1
    cases hfl : (orderedPairs W).zipIdx.filter pred with
    | nil => exact Nat.zero_le 1
    | cons x tl =>
        cases tl with
        | nil => exact le_refl 1
        | cons y tl2 =>
            exfalso; have hx := List.mem_filter.mp (by rw [hfl]; simp : x ∈ _)
            have hy := List.mem_filter.mp (by rw [hfl]; simp : y ∈ _)
            have hzip : ∀ z ∈ (orderedPairs W).zipIdx,
                z.2 < (orderedPairs W).length ∧ z.1 = (orderedPairs W).getD z.2 (0, 0) := fun z hz => by
              let ops := orderedPairs W; rcases List.mem_iff_getElem.mp hz with ⟨k, hk, hzk⟩
              have hk' : k < ops.length := by simpa [ops] using hk
              have hget : ops.zipIdx[k]'hk = (ops[k]'hk', k) := (by simp); rw [hget] at hzk
              have h2 : z.2 = k := (by rw [← hzk]); have h1 : z.1 = ops[k]'hk' := by rw [← hzk]
              refine ⟨by dsimp [ops] at hk'; omega, ?_⟩
              change z.1 = ops.getD z.2 (0, 0)
              rw [h1, h2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']; rfl
            have hxz := hzip x hx.1; have hyz := hzip y hy.1
            have hxp : x.2 < pairCount W := (by omega); have hyp : y.2 < pairCount W := by omega
            have hxs := hx.2; dsimp only [pred] at hxs
            simp only [hxp, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hxs
            have hys := hy.2; dsimp only [pred] at hys
            simp only [hyp, ↓reduceDIte, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hys
            rw [hfl, List.nodup_cons] at hnd
            have hne : x.2 ≠ y.2 := fun h2eq => hnd.1 (by simp [Prod.ext (by rw [hxz.2, hyz.2, h2eq]) h2eq])
            have hxinc : ((orderedPairs W).getD x.2 (0, 0)).1 = i.1 ∨ ((orderedPairs W).getD x.2 (0, 0)).2 = i.1 := by
              rw [← hxz.2]; exact hxs.2
            have hyinc : ((orderedPairs W).getD y.2 (0, 0)).1 = i.1 ∨ ((orderedPairs W).getD y.2 (0, 0)).2 = i.1 := by
              rw [← hyz.2]; exact hys.2
            rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
            · have hc := hno i.1 i.2 ⟨x.2, hxp⟩ ⟨y.2, hyp⟩ hlt hxinc hyinc; simp [hxs.1, hys.1] at hc
            · have hc := hno i.1 i.2 ⟨y.2, hyp⟩ ⟨x.2, hxp⟩ hgt hyinc hxinc; simp [hxs.1, hys.1] at hc

/-- Comparator circuit verifying `validGridLayer` on all `D` layers starting at offset `hdrLen`. -/
def ccvValidLayersCircuit (n W D hdrLen : Nat) : CompCircuit :=
  let P := pairCount W
  foldCompCircuit false n <|
    (List.range D).flatMap fun t => (List.range W).flatMap fun i =>
      (List.range P).flatMap fun p₁ => (List.range P).flatMap fun p₂ =>
        let e₁ := (orderedPairs W).getD p₁ (0, 0); let e₂ := (orderedPairs W).getD p₂ (0, 0)
        if p₁ < p₂ ∧ (e₁.1 = i ∨ e₁.2 = i) ∧ (e₂.1 = i ∨ e₂.2 = i) then
          [binCompCircuit true (litCompCircuit n (hdrLen + t * P + p₁) true)
            (litCompCircuit n (hdrLen + t * P + p₂) true)]
        else []

/-- Exact evaluation of `ccvValidLayersCircuit`. -/
theorem ccvValidLayersCircuit_eval (n W D hdrLen : Nat) (w : Word) : (ccvValidLayersCircuit n W D hdrLen).eval w =
      (List.range D).all (fun t =>
        validGridLayer W (fun p => OracleCircuit.lookup (w.drop hdrLen) (t * pairCount W + p.1))) := by
  dsimp only [ccvValidLayersCircuit]; rw [foldCompCircuit_eval]
  simp only [Bool.false_eq_true, ↓reduceIte]; apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_flatMap, List.mem_range]
  have hdrop : ∀ k, OracleCircuit.lookup (w.drop hdrLen) k = OracleCircuit.lookup w (hdrLen + k) :=
    fun k => by dsimp only [OracleCircuit.lookup]; rw [List.getElem?_drop]
  constructor
  · intro hall t ht; rw [validGridLayer_iff_no_pair_conflict]; intro i hi p₁ p₂ hlt hinc1 hinc2
    have hcond : p₁.1 < p₂.1 ∧ (((orderedPairs W).getD p₁.1 (0, 0)).1 = i ∨
        ((orderedPairs W).getD p₁.1 (0, 0)).2 = i) ∧
        (((orderedPairs W).getD p₂.1 (0, 0)).1 = i ∨
        ((orderedPairs W).getD p₂.1 (0, 0)).2 = i) := ⟨hlt, hinc1, hinc2⟩
    have hev := hall (binCompCircuit true (litCompCircuit n (hdrLen + t * pairCount W + p₁.1) true)
        (litCompCircuit n (hdrLen + t * pairCount W + p₂.1) true))
      ⟨t, ht, i, hi, p₁.1, p₁.2, p₂.1, p₂.2, by
        split_ifs
        exact List.mem_singleton.mpr rfl⟩
    rw [binCompCircuit_eval] at hev; simp only [↓reduceIte, litCompCircuit_eval] at hev
    rw [hdrop, hdrop, ← Nat.add_assoc, ← Nat.add_assoc]; exact hev
  · intro hall c ⟨t, ht, i, hi, p₁, hp₁, p₂, hp₂, hmem⟩; split_ifs at hmem with hcond
    · rw [List.mem_singleton] at hmem; subst hmem
      have hv := (validGridLayer_iff_no_pair_conflict W _).mp (hall t ht) i hi ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩
        hcond.1 hcond.2.1 hcond.2.2
      rw [binCompCircuit_eval]; simp only [↓reduceIte, litCompCircuit_eval]
      rw [hdrop, hdrop, ← Nat.add_assoc, ← Nat.add_assoc] at hv; exact hv
    · cases hmem
private theorem countLeadingOnesAux_eq_of_ne_nil (w : Word) (k : Nat) (rest : Word) (hne : rest ≠ []) :
    countLeadingOnesAux w 0 = (k, rest) ↔ w = List.replicate k true ++ false :: rest := by
  constructor
  · intro h
    have hgen : ∀ (u : Word) (acc : Nat),
        countLeadingOnesAux u acc = (k, rest) →
        acc ≤ k ∧ u = List.replicate (k - acc) true ++ false :: rest := by
      intro u; induction u with
      | nil =>
          intro acc h0; dsimp only [countLeadingOnesAux] at h0; have hnil : [] = rest := congrArg Prod.snd h0
          exact absurd hnil.symm hne
      | cons b tl ih =>
          intro acc h0; cases b with
          | false =>
              dsimp only [countLeadingOnesAux] at h0; have h1 : acc = k := congrArg Prod.fst h0
              have h2 : tl = rest := congrArg Prod.snd h0; subst h1; subst h2; exact ⟨le_refl _, by simp⟩
          | true =>
              obtain ⟨hle, htl⟩ := ih (acc + 1) h0; have hsub : k - acc = (k - (acc + 1)) + 1 := by omega
              exact ⟨by omega, by rw [hsub, List.replicate_succ, List.cons_append, htl]⟩
    simpa using (hgen w 0 h).2
  · intro hw; rw [hw]; exact countLeadingOnesAux_replicate k rest
private theorem ccvWord_eq_true_iff (w : Word) : ccvWord w = true ↔
      ∃ W D outW : Nat,
        0 < W ∧ outW < W ∧
        let hdrLen := W + 1 + D + 1 + outW + 1
        hdrLen + D * pairCount W + W = w.length ∧
        w.take hdrLen =
          List.replicate W true ++ [false] ++ List.replicate D true ++ [false] ++
            List.replicate outW true ++ [false] ∧
        (List.range D).all (fun t =>
          validGridLayer W (fun p => OracleCircuit.lookup (w.drop hdrLen) (t * pairCount W + p.1))) = true ∧
        (univCompCircuit W D outW).eval (w.drop hdrLen) = true := by
  constructor
  · intro hccv; dsimp only [ccvWord] at hccv
    set p1 := countLeadingOnesAux w 0 with hp1
    set p2 := countLeadingOnesAux p1.2 0 with hp2
    set p3 := countLeadingOnesAux p2.2 0 with hp3
    set W := p1.1; set D := p2.1; set outW := p3.1; set body := p3.2; split_ifs at hccv with hW hout hlen hval
    · have hbody_ne : body ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      have hw3 := (countLeadingOnesAux_eq_of_ne_nil p2.2 outW body hbody_ne).mp (Prod.ext rfl rfl)
      have hr2_ne : p2.2 ≠ [] := by rw [hw3]; simp
      have hw2 := (countLeadingOnesAux_eq_of_ne_nil p1.2 D p2.2 hr2_ne).mp (Prod.ext rfl rfl)
      have hr1_ne : p1.2 ≠ [] := by rw [hw2]; simp
      have hw1 := (countLeadingOnesAux_eq_of_ne_nil w W p1.2 hr1_ne).mp (Prod.ext rfl rfl)
      have hw_full : w = (List.replicate W true ++ [false] ++ List.replicate D true ++
          [false] ++ List.replicate outW true ++ [false]) ++ body := by
        rw [hw1, hw2, hw3]; simp [List.append_assoc]
      set hdrLen := W + 1 + D + 1 + outW + 1
      have hlen_hdr : (List.replicate W true ++ [false] ++ List.replicate D true ++ [false] ++
          List.replicate outW true ++ [false]).length = hdrLen := by simp [hdrLen]; omega
      have hdrop : w.drop hdrLen = body := by rw [hw_full, List.drop_left' hlen_hdr]
      have htake : w.take hdrLen = List.replicate W true ++ [false] ++ List.replicate D true ++
          [false] ++ List.replicate outW true ++ [false] := by rw [hw_full, List.take_left' hlen_hdr]
      refine ⟨W, D, outW, hW, hout, ?_, htake, ?_, ?_⟩
      · rw [hw_full, List.length_append, hlen_hdr, hlen]; omega
      · rw [hdrop]; exact hval
      · rw [hdrop]; exact hccv
  · rintro ⟨W, D, outW, hWpos, houtW, hlen, htake, hval, huniv⟩
    set hdrLen := W + 1 + D + 1 + outW + 1
    have hw_split : w = List.replicate W true ++ false :: (List.replicate D true ++
        false :: (List.replicate outW true ++ false :: w.drop hdrLen)) := by
      have := List.take_append_drop hdrLen w; rw [htake] at this; simpa [List.append_assoc] using this.symm
    have hbody : (w.drop hdrLen).length = D * pairCount W + W := by rw [List.length_drop]; omega
    dsimp only [ccvWord]
    rw [hw_split, countLeadingOnesAux_replicate W, countLeadingOnesAux_replicate D,
        countLeadingOnesAux_replicate outW]
    simp only [hWpos, houtW, hbody, hval, ↓reduceIte]; exact huniv

/-- Concrete polynomial-size comparator circuit deciding `ccvWord` on length-`n` inputs. -/
def ccvDeciderCircuit (n : Nat) : CompCircuit :=
  foldCompCircuit true n <|
    (List.range (n + 1)).flatMap fun W => (List.range (n + 1)).flatMap fun D =>
      (List.range W).flatMap fun outW =>
        let hdrLen := W + 1 + D + 1 + outW + 1
        if 0 < W ∧ hdrLen + D * pairCount W + W = n then
          [binCompCircuit false
            (binCompCircuit false (ccvHeaderMatchCircuit n W D outW) (ccvValidLayersCircuit n W D hdrLen))
            (shiftCompCircuit n hdrLen (univCompCircuit W D outW))]
        else []

/-- Exact well-formedness, polynomial size, and semantic correctness of `ccvDeciderCircuit`. -/
theorem ccvDeciderCircuit_spec (n : Nat) : (ccvDeciderCircuit n).WellFormed ∧ (ccvDeciderCircuit n).varCount = n ∧
    (ccvDeciderCircuit n).numWires ≤ 100 * (n + 2) ^ 12 ∧
    (ccvDeciderCircuit n).net.length ≤ 100 * (n + 2) ^ 12 ∧
    ∀ w : Word, w.length = n → (ccvDeciderCircuit n).eval w = ccvWord w := by
  let n2 := n + 2
  let triList := (List.range (n + 1)).flatMap fun W => (List.range (n + 1)).flatMap fun D =>
    (List.range W).flatMap fun outW =>
      let hdrLen := W + 1 + D + 1 + outW + 1
      if 0 < W ∧ hdrLen + D * pairCount W + W = n then
        [binCompCircuit false
          (binCompCircuit false (ccvHeaderMatchCircuit n W D outW) (ccvValidLayersCircuit n W D hdrLen))
          (shiftCompCircuit n hdrLen (univCompCircuit W D outW))]
      else []
  have htr_len : triList.length ≤ n2 ^ 3 := by
    refine Nat.le_trans (cc_length_flatMap_le _ _ ((n + 1) * (n + 1)) fun W hW => ?_) ?_
    · have hWle : W ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hW)
      refine Nat.le_trans (cc_length_flatMap_le _ _ (n + 1) fun D _ => ?_) (by simp)
      refine Nat.le_trans (cc_length_flatMap_le _ _ 1 fun outW _ => ?_) (by simp; omega)
      dsimp only; split_ifs <;> simp
    · have hle : n + 1 ≤ n2 := (by omega); have hp3 : n2 ^ 3 = n2 * (n2 * n2) := by ring
      rw [List.length_range, hp3]; exact Nat.mul_le_mul hle (Nat.mul_le_mul hle hle)
  have hitem : ∀ c ∈ triList,
      (c.WellFormed ∧ c.varCount = n) ∧ c.numWires ≤ 20 * n2 ^ 8 ∧ c.net.length ≤ 20 * n2 ^ 8 := by
    intro c hc; simp only [triList, List.mem_flatMap, List.mem_range] at hc
    rcases hc with ⟨W, hW, D, hD, outW, houtW, hm⟩
    split_ifs at hm with hcond; swap; · cases hm
    rw [List.mem_singleton] at hm; subst hm
    have hPle : pairCount W ≤ n2 ^ 2 := by
      dsimp only [pairCount]; have : W * (W - 1) ≤ n2 * n2 := Nat.mul_le_mul (by omega) (by omega)
      have hdiv : W * (W - 1) / 2 ≤ W * (W - 1) := Nat.div_le_self _ _; have : n2 ^ 2 = n2 * n2 := (by ring); omega
    set hdrLen := W + 1 + D + 1 + outW + 1
    let hdr := List.replicate W true ++ [false] ++ List.replicate D true ++ [false] ++
      List.replicate outW true ++ [false]
    have hHdr_len : hdr.length = hdrLen := by simp [hdr, hdrLen]; omega
    have hHdr := foldCompCircuit_uniform_bounds false n 1 0
      ((List.range hdr.length).map fun i => litCompCircuit n i (!(hdr.getD i false)))
      (fun d hd => by
        simp only [List.mem_map, List.mem_range] at hd; rcases hd with ⟨i, hi, rfl⟩
        refine ⟨⟨Nat.zero_lt_one, fun _ => ?_⟩, rfl⟩
        dsimp only [litCompCircuit]; split_ifs <;> simp [WireInit.valid] <;> omega)
      (fun d hd => by simp only [List.mem_map] at hd; rcases hd with ⟨_, _, rfl⟩; exact le_refl _)
      (fun d hd => by simp only [List.mem_map] at hd; rcases hd with ⟨_, _, rfl⟩; exact le_refl _)
    have hHdr_W : (ccvHeaderMatchCircuit n W D outW).numWires ≤ 1 + hdrLen :=
      Nat.le_trans hHdr.2.2.1 (by rw [List.length_map, List.length_range, hHdr_len, Nat.mul_one])
    have hHdr_D : (ccvHeaderMatchCircuit n W D outW).net.length ≤ hdrLen :=
      Nat.le_trans hHdr.2.2.2 (by rw [List.length_map, List.length_range, hHdr_len, Nat.zero_add, Nat.mul_one])
    let chkList := (List.range D).flatMap fun t => (List.range W).flatMap fun i =>
      (List.range (pairCount W)).flatMap fun p₁ => (List.range (pairCount W)).flatMap fun p₂ =>
        let e₁ := (orderedPairs W).getD p₁ (0, 0); let e₂ := (orderedPairs W).getD p₂ (0, 0)
        if p₁ < p₂ ∧ (e₁.1 = i ∨ e₁.2 = i) ∧ (e₂.1 = i ∨ e₂.2 = i) then
          [binCompCircuit true (litCompCircuit n (hdrLen + t * pairCount W + p₁) true)
            (litCompCircuit n (hdrLen + t * pairCount W + p₂) true)]
        else []
    have hChk_len : chkList.length ≤ n2 ^ 6 := by
      have hstep : chkList.length ≤ D * (W * (pairCount W * pairCount W)) := by
        dsimp only [chkList]
        refine Nat.le_trans (cc_length_flatMap_le _ _ (W * (pairCount W * pairCount W)) fun t _ => ?_) (by simp)
        refine Nat.le_trans (cc_length_flatMap_le _ _ (pairCount W * pairCount W) fun i _ => ?_) (by simp)
        refine Nat.le_trans (cc_length_flatMap_le _ _ (pairCount W) fun p₁ _ => ?_) (by simp)
        refine Nat.le_trans (cc_length_flatMap_le _ _ 1 fun p₂ _ => ?_) (by simp); split_ifs <;> simp
      have hbd : D * (W * (pairCount W * pairCount W)) ≤ n2 * (n2 * (n2 ^ 2 * n2 ^ 2)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hPle hPle))
      have hp6 : n2 * (n2 * (n2 ^ 2 * n2 ^ 2)) = n2 ^ 6 := (by ring); omega
    have hVal := foldCompCircuit_uniform_bounds false n 2 1 chkList
      (fun d hd => by
        simp only [chkList, List.mem_flatMap, List.mem_range] at hd; rcases hd with ⟨t, ht, _, _, p₁, hp₁, p₂, hp₂, hm'⟩
        split_ifs at hm' with hco; swap; · cases hm'
        rw [List.mem_singleton] at hm'; subst hm'
        have hmul : (t + 1) * pairCount W ≤ D * pairCount W := Nat.mul_le_mul_right _ ht
        rw [Nat.add_mul, Nat.one_mul] at hmul; exact binCompCircuit_wellFormed true
          ⟨Nat.zero_lt_one, fun _ => by simp [litCompCircuit, WireInit.valid]; omega⟩
          ⟨Nat.zero_lt_one, fun _ => by simp [litCompCircuit, WireInit.valid]; omega⟩ rfl)
      (fun d hd => by
        simp only [chkList, List.mem_flatMap] at hd; rcases hd with ⟨_, _, _, _, _, _, _, _, hm'⟩
        split_ifs at hm' <;> [(rw [List.mem_singleton] at hm'; subst hm'; rfl); cases hm'])
      (fun d hd => by
        simp only [chkList, List.mem_flatMap] at hd; rcases hd with ⟨_, _, _, _, _, _, _, _, hm'⟩
        split_ifs at hm' <;> [(rw [List.mem_singleton] at hm'; subst hm'; rfl); cases hm'])
    change (ccvValidLayersCircuit n W D hdrLen).WellFormed ∧ (ccvValidLayersCircuit n W D hdrLen).varCount = n ∧
      (ccvValidLayersCircuit n W D hdrLen).numWires ≤ 1 + chkList.length * 2 ∧
      (ccvValidLayersCircuit n W D hdrLen).net.length ≤ chkList.length * 2 at hVal
    have hUniv_wf : (shiftCompCircuit n hdrLen (univCompCircuit W D outW)).WellFormed ∧
        (shiftCompCircuit n hdrLen (univCompCircuit W D outW)).varCount = n := by
      refine ⟨⟨by dsimp [shiftCompCircuit]; rw [univCompCircuit_numWires]; omega, fun wi => ?_⟩, rfl⟩
      dsimp only [shiftCompCircuit, univCompCircuit]; split_ifs with h1 h2 <;> simp [WireInit.valid] <;> omega
    have hDP : D * pairCount W ≤ n2 ^ 3 :=
      Nat.le_trans (Nat.mul_le_mul (show D ≤ n2 by omega) hPle) (le_of_eq (by ring))
    have hUniv_W : (shiftCompCircuit n hdrLen (univCompCircuit W D outW)).numWires ≤ 4 * n2 ^ 3 := by
      dsimp only [shiftCompCircuit]; rw [univCompCircuit_numWires]
      have : W ≤ n2 ^ 3 := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) n2); omega
    have hUniv_D : (shiftCompCircuit n hdrLen (univCompCircuit W D outW)).net.length ≤ 5 * n2 ^ 3 := by
      dsimp only [shiftCompCircuit, univCompCircuit]
      refine Nat.le_trans (cc_length_flatMap_le (List.range D) _ (5 * pairCount W) fun t _ => ?_) ?_
      · refine Nat.le_trans (cc_length_flatMap_le ((orderedPairs W).zipIdx) _ 5 fun x _ => ?_) ?_
        · split_ifs <;> simp [condCompNet]
        · rw [List.length_zipIdx, orderedPairs_length, Nat.mul_comm]; exact le_refl _
      · rw [List.length_range]; have hre : D * (5 * pairCount W) = 5 * (D * pairCount W) := (by ring); omega
    have hbin1 := binCompCircuit_wellFormed false hHdr.1 hVal.1 (hHdr.2.1.trans hVal.2.1.symm)
    have hbin2 := binCompCircuit_wellFormed false hbin1.1 hUniv_wf.1 ((hbin1.2.trans hHdr.2.1).trans hUniv_wf.2.symm)
    have h1_le : 1 ≤ n2 ^ 8 := Nat.pow_pos (by omega)
    have hn_le : hdrLen ≤ n2 ^ 8 := Nat.le_trans (by omega) (Nat.le_self_pow (by omega) n2)
    have h6_le : n2 ^ 6 ≤ n2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    have h3_le : n2 ^ 3 ≤ n2 ^ 8 := Nat.pow_le_pow_right (by omega) (by omega)
    refine ⟨⟨hbin2.1, hbin2.2.trans (hbin1.2.trans hHdr.2.1)⟩,
      by dsimp only [binCompCircuit]; have := hVal.2.2.1; omega,
      by dsimp only [binCompCircuit]; simp only [List.length_append, List.length_map, List.length_singleton];
         have := hVal.2.2.2; omega⟩
  have hfb := foldCompCircuit_uniform_bounds true n (20 * n2 ^ 8) (20 * n2 ^ 8) triList
    (fun c hc => (hitem c hc).1) (fun c hc => (hitem c hc).2.1) (fun c hc => (hitem c hc).2.2)
  have h12 : n2 ^ 11 ≤ n2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : n2 ^ 3 ≤ n2 ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
  have hpos : 1 ≤ n2 ^ 12 := Nat.pow_pos (by omega); refine ⟨hfb.1, hfb.2.1, ?_, ?_, fun w hw => ?_⟩
  · have h1 := Nat.le_trans hfb.2.2.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ htr_len) 1)
    have hmul : n2 ^ 3 * (20 * n2 ^ 8) = 20 * n2 ^ 11 := by ring
    change (foldCompCircuit true n triList).numWires ≤ 100 * n2 ^ 12; omega
  · have h1 := Nat.le_trans hfb.2.2.2 (Nat.mul_le_mul_right _ htr_len)
    have hmul : n2 ^ 3 * (20 * n2 ^ 8 + 1) = 20 * n2 ^ 11 + n2 ^ 3 := by ring
    change (foldCompCircuit true n triList).net.length ≤ 100 * n2 ^ 12; omega
  · subst hw; dsimp only [ccvDeciderCircuit]; rw [foldCompCircuit_eval]
    simp only [↓reduceIte]; apply Bool.eq_iff_iff.mpr
    rw [ccvWord_eq_true_iff]; simp only [List.any_eq_true, List.mem_flatMap, List.mem_range]
    constructor
    · rintro ⟨c, ⟨W, _, D, _, outW, houtW, hm⟩, hc⟩
      split_ifs at hm with hcond; swap; · cases hm
      rw [List.mem_singleton] at hm; subst hm; rw [binCompCircuit_eval, binCompCircuit_eval] at hc
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
      rw [ccvHeaderMatchCircuit_eval w.length W D outW w (by omega), decide_eq_true_eq,
          ccvValidLayersCircuit_eval, shiftCompCircuit_eval] at hc
      exact ⟨W, D, outW, hcond.1, houtW, hcond.2, hc.1.1, hc.1.2, hc.2⟩
    · rintro ⟨W, D, outW, hWpos, houtW, hlen, htake, hval, huniv⟩
      refine ⟨binCompCircuit false
          (binCompCircuit false (ccvHeaderMatchCircuit w.length W D outW)
            (ccvValidLayersCircuit w.length W D (W + 1 + D + 1 + outW + 1)))
          (shiftCompCircuit w.length (W + 1 + D + 1 + outW + 1) (univCompCircuit W D outW)),
        ⟨W, by omega, D, by omega, outW, houtW, by simp [hWpos, hlen]⟩, ?_⟩
      rw [binCompCircuit_eval, binCompCircuit_eval]; simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
      rw [ccvHeaderMatchCircuit_eval w.length W D outW w (by omega), decide_eq_true_eq,
          ccvValidLayersCircuit_eval, shiftCompCircuit_eval]; exact ⟨⟨htake, hval⟩, huniv⟩

/-- **Canonical `CCV ∈ InCCCircuit`:** the universal grid language `ccvWord` is decided by an
explicit polynomial-size fanout-1 comparator circuit family. -/
theorem ccvWord_inCCCircuit : InCCCircuit ccvWord :=
  ⟨100, 12, ccvDeciderCircuit, fun n =>
    let h := ccvDeciderCircuit_spec n; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩,
    fun w => (ccvDeciderCircuit_spec w.length).2.2.2.2 w rfl⟩

/-- Bounded-depth `AC⁰(CCV)` oracle formula over `n` input variables: arbitrary unbounded-fan-in
`AND`/`OR`, negation, and `ccvWord` oracle gates fed by lists of subformulas. -/
inductive AC0CCVFormula (n : Nat) : Type where
  -- Boolean constant.
  | const (b : Bool) : AC0CCVFormula n
  -- Input bit `x[idx]` (`idx < n`).
  | input (idx : Nat) : AC0CCVFormula n
  -- Boolean negation.
  | neg (f : AC0CCVFormula n) : AC0CCVFormula n
  -- Unbounded-fan-in conjunction.
  | andList (fs : List (AC0CCVFormula n)) : AC0CCVFormula n
  -- Unbounded-fan-in disjunction.
  | orList (fs : List (AC0CCVFormula n)) : AC0CCVFormula n
  -- `CCV` oracle gate evaluating `ccvWord` on the bit vector computed by `fs`.
  | ccvOracle (fs : List (AC0CCVFormula n)) : AC0CCVFormula n

namespace AC0CCVFormula

/-- Semantic evaluation of an `AC0CCVFormula n` on input word `x`. -/
def eval {n : Nat} (x : Word) : AC0CCVFormula n → Bool
  | .const b => b
  | .input idx => OracleCircuit.lookup x idx
  | .neg f => !f.eval x
  | .andList fs => evalAll x fs
  | .orList fs => evalAny x fs
  | .ccvOracle fs => ccvWord (evalMap x fs)
where
  evalAll {n : Nat} (x : Word) : List (AC0CCVFormula n) → Bool
    | [] => true
    | f :: rest => f.eval x && evalAll x rest
  evalAny {n : Nat} (x : Word) : List (AC0CCVFormula n) → Bool
    | [] => false
    | f :: rest => f.eval x || evalAny x rest
  evalMap {n : Nat} (x : Word) : List (AC0CCVFormula n) → Word
    | [] => []
    | f :: rest => f.eval x :: evalMap x rest

/-- Well-formedness: every `.input idx` has `idx < n`. -/
def WellFormed {n : Nat} : AC0CCVFormula n → Prop
  | .const _ => True
  | .input idx => idx < n
  | .neg f => f.WellFormed
  | .andList fs => wfList fs
  | .orList fs => wfList fs
  | .ccvOracle fs => wfList fs
where
  wfList {n : Nat} : List (AC0CCVFormula n) → Prop
    | [] => True
    | f :: rest => f.WellFormed ∧ wfList rest

/-- Total node size of an `AC0CCVFormula n`. -/
def size {n : Nat} : AC0CCVFormula n → Nat
  | .const _ => 1
  | .input _ => 1
  | .neg f => 1 + f.size
  | .andList fs => 1 + sizeList fs
  | .orList fs => 1 + sizeList fs
  | .ccvOracle fs => 1 + sizeList fs
where
  sizeList {n : Nat} : List (AC0CCVFormula n) → Nat
    | [] => 0
    | f :: rest => f.size + sizeList rest

/-- Nesting depth of an `AC0CCVFormula n`. -/
def depth {n : Nat} : AC0CCVFormula n → Nat
  | .const _ => 0
  | .input _ => 0
  | .neg f => 1 + f.depth
  | .andList fs => 1 + depthList fs
  | .orList fs => 1 + depthList fs
  | .ccvOracle fs => 1 + depthList fs
where
  depthList {n : Nat} : List (AC0CCVFormula n) → Nat
    | [] => 0
    | f :: rest => max f.depth (depthList rest)

end AC0CCVFormula

/-- Decision class `AC⁰(CCV)` (circuit level): constant-depth, polynomial-size `AC0CCVFormula` families. -/
def InAC0CCVCircuit (L : Word → Bool) : Prop :=
  ∃ (d A k : Nat) (F : (n : Nat) → AC0CCVFormula n),
    (∀ n, (F n).WellFormed ∧ (F n).depth ≤ d ∧ (F n).size ≤ A * (n + 2) ^ k) ∧
    ∀ x : Word, (F x.length).eval x = L x

/-- Uniform `AC⁰(CCV)` decision class. -/
def InAC0CCV (L : Word → Bool) : Prop := InAC0CCVCircuit L ∧ InBM_P L

/-- Empty 0-output comparator circuit (`1` dummy wire, `0` layers). -/
def emptyMultiCompCircuit (n : Nat) : MultiCompCircuit where
  numWires := 1; varCount := n; outLen := 0
  inits _ := .const false; net := []; outWires k := Fin.elim0 k

/-- Prepends a single-output `CompCircuit` `c` to a `MultiCompCircuit` `M` on disjoint wires. -/
def consMultiCompCircuit (c : CompCircuit) (M : MultiCompCircuit) : MultiCompCircuit where
  numWires := c.numWires + M.numWires
  varCount := c.varCount
  outLen := M.outLen + 1
  inits w :=
    if h : w.1 < c.numWires then c.inits ⟨w.1, h⟩ else M.inits ⟨w.1 - c.numWires, by omega⟩
  net :=
    c.net.map (embedCompLayer (c.numWires + M.numWires) 0 c.numWires (by omega)) ++
    M.net.map (embedCompLayer (c.numWires + M.numWires) c.numWires M.numWires (by omega))
  outWires k :=
    match k with
    | ⟨0, _⟩ => ⟨c.outWire.1, by omega⟩
    | ⟨j + 1, hj⟩ => ⟨c.numWires + (M.outWires ⟨j, by omega⟩).1, by omega⟩

/-- Bundles a list of single-output `CompCircuit`s into a single `MultiCompCircuit`. -/
def bundleCompCircuits (n : Nat) : List CompCircuit → MultiCompCircuit
  | [] => emptyMultiCompCircuit n
  | c :: rest => consMultiCompCircuit c (bundleCompCircuits n rest)

/-- Exact evaluation of `consMultiCompCircuit c M`. -/
theorem consMultiCompCircuit_eval (c : CompCircuit) (M : MultiCompCircuit) (x : Word) :
    (consMultiCompCircuit c M).eval x = c.eval x :: M.eval x := by
  let W := c.numWires + M.numWires; let v0 : Fin W → Bool := (consMultiCompCircuit c M).initVec x
  let N₁ := c.net.map (embedCompLayer W 0 c.numWires (by omega))
  let N₂ := M.net.map (embedCompLayer W c.numWires M.numWires (by omega)); let v1 := CompNet.eval N₁ v0
  let v2 := CompNet.eval N₂ v1
  have hv1_lo : ∀ j : Fin c.numWires, v1 ⟨j.1, by omega⟩ = c.evalVec x j := fun j => by
    have he := congrFun (embedCompNet_eval (M := W) (off := 0) (W := c.numWires) (by omega) c.net v0) ⟨j.1, by omega⟩
    simp only [Nat.zero_le, Nat.sub_zero, j.2, ↓reduceIte, ↓reduceDIte] at he
    rw [show v1 ⟨j.1, by omega⟩ = _ from he]; congr 1; funext k
    simp [v0, consMultiCompCircuit, MultiCompCircuit.initVec, CompCircuit.initVec, k.2]
  have hv1_hi : ∀ j : Fin M.numWires, v1 ⟨c.numWires + j.1, by omega⟩ = M.initVec x j := fun j => by
    have hj := j.2; have he := congrFun (embedCompNet_eval (M := W) (off := 0) (W := c.numWires) (by omega) c.net v0)
      ⟨c.numWires + j.1, by omega⟩
    simp only [Nat.zero_le, show ¬ (c.numWires + j.1 - 0 < c.numWires) by omega, ↓reduceIte, ↓reduceDIte] at he
    rw [show v1 ⟨c.numWires + j.1, by omega⟩ = _ from he]
    dsimp only [v0, consMultiCompCircuit, MultiCompCircuit.initVec]
    simp only [show ¬ (c.numWires + j.1 < c.numWires) by omega, ↓reduceDIte]
    have hsub : (⟨c.numWires + j.1 - c.numWires, by omega⟩ : Fin M.numWires) = j :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hsub]
  have hfin : (consMultiCompCircuit c M).evalVec x = v2 := by
    dsimp only [MultiCompCircuit.evalVec, consMultiCompCircuit]; exact compNet_eval_append N₁ N₂ v0
  dsimp only [MultiCompCircuit.eval]; rw [hfin]
  have hmap : ((List.finRange (M.outLen + 1)).map fun k : Fin (M.outLen + 1) =>
      v2 ((consMultiCompCircuit c M).outWires k)) =
      v2 ((consMultiCompCircuit c M).outWires ⟨0, Nat.zero_lt_succ M.outLen⟩) ::
      ((List.finRange M.outLen).map fun j : Fin M.outLen => v2 ((consMultiCompCircuit c M).outWires j.succ)) := by
    rw [List.finRange_succ, List.map_cons, List.map_map]; rfl
  change ((List.finRange (M.outLen + 1)).map fun k : Fin (M.outLen + 1) =>
      v2 ((consMultiCompCircuit c M).outWires k)) = _
  rw [hmap]; congr 1
  · have hco := c.outWire.2
    have he := congrFun (embedCompNet_eval (M := W) (off := c.numWires) (W := M.numWires) (by omega)
      M.net v1) ⟨c.outWire.1, by omega⟩
    simp only [show ¬ (c.numWires ≤ c.outWire.1) by omega, ↓reduceIte] at he
    exact (show v2 ⟨c.outWire.1, by omega⟩ = _ from he).trans (hv1_lo c.outWire)
  · refine List.map_congr_left fun j _ => ?_
    have hjo := (M.outWires j).2
    have he := congrFun (embedCompNet_eval (M := W) (off := c.numWires) (W := M.numWires) (by omega)
      M.net v1) ⟨c.numWires + (M.outWires j).1, by omega⟩
    simp only [show c.numWires ≤ c.numWires + (M.outWires j).1 by omega,
      show c.numWires + (M.outWires j).1 - c.numWires < M.numWires by omega, ↓reduceIte, ↓reduceDIte] at he
    change v2 ⟨c.numWires + (M.outWires j).1, _⟩ = M.evalVec x (M.outWires j)
    rw [show v2 ⟨c.numWires + (M.outWires j).1, by omega⟩ = _ from he]
    have hsub : (⟨c.numWires + (M.outWires j).1 - c.numWires, by omega⟩ : Fin M.numWires) = M.outWires j :=
      Fin.ext (Nat.add_sub_cancel_left _ _)
    rw [hsub]; dsimp only [MultiCompCircuit.evalVec]; congr 1; funext k; exact hv1_hi k

/-- Exact evaluation and linear bounds for `bundleCompCircuits`. -/
theorem bundleCompCircuits_spec (n : Nat) (x : Word) :
    ∀ cs : List CompCircuit, (∀ c ∈ cs, c.WellFormed ∧ c.varCount = n) →
      (bundleCompCircuits n cs).WellFormed ∧ (bundleCompCircuits n cs).varCount = n ∧
      (bundleCompCircuits n cs).outLen = cs.length ∧
      (bundleCompCircuits n cs).numWires = 1 + (cs.map (·.numWires)).sum ∧
      (bundleCompCircuits n cs).net.length = (cs.map (·.net.length)).sum ∧
      (bundleCompCircuits n cs).eval x = cs.map (fun c => c.eval x)
  | [], _ => ⟨⟨Nat.zero_lt_one, fun _ => rfl⟩, rfl, rfl, rfl, rfl, rfl⟩
  | c :: rest, hc => by
      have h1 := hc c List.mem_cons_self
      have h2 := bundleCompCircuits_spec n x rest (fun d hd => hc d (List.mem_cons_of_mem c hd))
      have h1p := h1.1.1; have h2p := h2.1.1
      refine ⟨⟨by dsimp [bundleCompCircuits, consMultiCompCircuit]; omega, fun w => ?_⟩,
        h1.2, by dsimp [bundleCompCircuits, consMultiCompCircuit]; omega,
        by dsimp [bundleCompCircuits, consMultiCompCircuit]; simp only [List.map_cons, List.sum_cons]; omega,
        by dsimp [bundleCompCircuits, consMultiCompCircuit]; simp only [List.length_append, List.length_map,
            List.map_cons, List.sum_cons]; omega,
        by dsimp [bundleCompCircuits]; rw [consMultiCompCircuit_eval, h2.2.2.2.2.2]; rfl⟩
      have hwlt : w.1 < c.numWires + (bundleCompCircuits n rest).numWires := w.2
      dsimp only [bundleCompCircuits, consMultiCompCircuit]; by_cases hw : w.1 < c.numWires
      · simp only [hw, ↓reduceDIte]; exact h1.1.2 ⟨w.1, hw⟩
      · simp only [hw, ↓reduceDIte]; have h2w := h2.1.2 ⟨w.1 - c.numWires, by omega⟩
        rw [h2.2.1] at h2w; rw [h1.2]; exact h2w

/-- Compiles any `AC0CCVFormula n` into an equivalent single-output `CompCircuit` using
`negCompCircuit`, `foldCompCircuit`, and `fccCompose` with `ccvDeciderCircuit`. -/
def ac0CCVToCompCircuit {n : Nat} : AC0CCVFormula n → CompCircuit
  | .const b => constCompCircuit n b
  | .input idx => litCompCircuit n idx false
  | .neg f => negCompCircuit (ac0CCVToCompCircuit f)
  | .andList fs => foldCompCircuit false n (compileList fs)
  | .orList fs => foldCompCircuit true n (compileList fs)
  | .ccvOracle fs =>
      let M := bundleCompCircuits n (compileList fs); let dec := (ccvDeciderCircuit M.outLen).toMulti
      let C := fccCompose M dec
      { numWires := C.numWires, varCount := C.varCount, inits := C.inits, net := C.net,
        outWire := C.outWires ⟨0, Nat.zero_lt_one⟩ }
where
  compileList {n : Nat} : List (AC0CCVFormula n) → List CompCircuit
    | [] => []
    | f :: rest => ac0CCVToCompCircuit f :: compileList rest

/-- Exact semantic preservation of `ac0CCVToCompCircuit`. -/
theorem ac0CCVToCompCircuit_eval {n : Nat} (x : Word) :
    ∀ f : AC0CCVFormula n, (ac0CCVToCompCircuit f).eval x = f.eval x
  | .const _ => rfl
  | .input _ => by simp [ac0CCVToCompCircuit, AC0CCVFormula.eval]
  | .neg f => by
      dsimp only [ac0CCVToCompCircuit, AC0CCVFormula.eval]; rw [negCompCircuit_eval, ac0CCVToCompCircuit_eval x f]
  | .andList fs => by
      dsimp only [ac0CCVToCompCircuit, AC0CCVFormula.eval]
      rw [foldCompCircuit_eval]; simp only [Bool.false_eq_true, ↓reduceIte]; exact evalAllAux x fs
  | .orList fs => by
      dsimp only [ac0CCVToCompCircuit, AC0CCVFormula.eval]; rw [foldCompCircuit_eval]; simp only [↓reduceIte]
      exact evalAnyAux x fs
  | .ccvOracle fs => by
      dsimp only [ac0CCVToCompCircuit, AC0CCVFormula.eval]; set cs := ac0CCVToCompCircuit.compileList fs
      set M := bundleCompCircuits n cs
      have hM_wf : 0 < M.numWires := by
        cases hcs : cs with
        | nil => simp [M, hcs, bundleCompCircuits, emptyMultiCompCircuit]
        | cons c rest =>
            simp only [M, hcs, bundleCompCircuits, consMultiCompCircuit]
            have hrest : 0 < (bundleCompCircuits n rest).numWires := by
              clear hcs M cs
              induction rest with
              | nil => exact Nat.zero_lt_one
              | cons _ _ ih => dsimp [bundleCompCircuits, consMultiCompCircuit]; omega
            omega
      have hDec_wf : 0 < (ccvDeciderCircuit M.outLen).toMulti.numWires := (ccvDeciderCircuit_spec M.outLen).1.1
      have hbit := MultiCompCircuit.eval_lookup (fccCompose M (ccvDeciderCircuit M.outLen).toMulti) x
        (k := 0) Nat.zero_lt_one
      have hMeval : M.eval x = AC0CCVFormula.eval.evalMap x fs := evalMapAux x fs
      have hMlen : M.outLen = (M.eval x).length := (MultiCompCircuit.eval_length M x).symm
      calc ({ numWires := (fccCompose M (ccvDeciderCircuit M.outLen).toMulti).numWires
              varCount := (fccCompose M (ccvDeciderCircuit M.outLen).toMulti).varCount
              inits := (fccCompose M (ccvDeciderCircuit M.outLen).toMulti).inits
              net := (fccCompose M (ccvDeciderCircuit M.outLen).toMulti).net
              outWire := (fccCompose M (ccvDeciderCircuit M.outLen).toMulti).outWires ⟨0, Nat.zero_lt_one⟩ }
              : CompCircuit).eval x
          = OracleCircuit.lookup ((fccCompose M (ccvDeciderCircuit M.outLen).toMulti).eval x) 0 := hbit.symm
        _ = OracleCircuit.lookup ((ccvDeciderCircuit M.outLen).toMulti.eval (M.eval x)) 0 := by
            rw [fccCompose_eval M (ccvDeciderCircuit M.outLen).toMulti hM_wf hDec_wf x]
        _ = (ccvDeciderCircuit (AC0CCVFormula.eval.evalMap x fs).length).eval
              (AC0CCVFormula.eval.evalMap x fs) := by
            rw [hMlen, hMeval]; rfl
        _ = ccvWord (AC0CCVFormula.eval.evalMap x fs) :=
            (ccvDeciderCircuit_spec _).2.2.2.2 (AC0CCVFormula.eval.evalMap x fs) rfl
where
  evalAllAux {n : Nat} (x : Word) : ∀ fs : List (AC0CCVFormula n),
      (ac0CCVToCompCircuit.compileList fs).all (fun c => c.eval x) = AC0CCVFormula.eval.evalAll x fs
    | [] => rfl
    | g :: rest => by
        dsimp only [ac0CCVToCompCircuit.compileList, AC0CCVFormula.eval.evalAll, List.all_cons]
        rw [ac0CCVToCompCircuit_eval x g, evalAllAux x rest]
  evalAnyAux {n : Nat} (x : Word) : ∀ fs : List (AC0CCVFormula n),
      (ac0CCVToCompCircuit.compileList fs).any (fun c => c.eval x) = AC0CCVFormula.eval.evalAny x fs
    | [] => rfl
    | g :: rest => by
        dsimp only [ac0CCVToCompCircuit.compileList, AC0CCVFormula.eval.evalAny, List.any_cons]
        rw [ac0CCVToCompCircuit_eval x g, evalAnyAux x rest]
  evalMapAux {n : Nat} (x : Word) : ∀ fs : List (AC0CCVFormula n),
      (bundleCompCircuits n (ac0CCVToCompCircuit.compileList fs)).eval x = AC0CCVFormula.eval.evalMap x fs
    | [] => rfl
    | g :: rest => by
        dsimp only [ac0CCVToCompCircuit.compileList, bundleCompCircuits, AC0CCVFormula.eval.evalMap]
        rw [consMultiCompCircuit_eval, ac0CCVToCompCircuit_eval x g, evalMapAux x rest]
private theorem cc_one_le_bound (s d : Nat) : 1 ≤ (200 * (s + 2) ^ 13) ^ (d + 1) :=
  Nat.pow_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
private theorem cc_bound_mono {s₁ s₂ d₁ d₂ : Nat} (hs : s₁ ≤ s₂) (hd : d₁ ≤ d₂) :
    (200 * (s₁ + 2) ^ 13) ^ (d₁ + 1) ≤ (200 * (s₂ + 2) ^ 13) ^ (d₂ + 1) :=
  Nat.le_trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 13)) _)
    (Nat.pow_le_pow_right (Nat.mul_pos (by decide) (Nat.pow_pos (by omega))) (by omega))
private theorem cc_fold_poly_step (S D : Nat) :
    let B₀ := (200 * (S + 2) ^ 13) ^ (D + 1); let B₁ := (200 * ((1 + S) + 2) ^ 13) ^ ((1 + D) + 1)
    1 + S * B₀ ≤ B₁ ∧ S + S * B₀ ≤ B₁ := by
  intro B₀ B₁; have h1B : 1 ≤ B₀ := cc_one_le_bound S D
  have hS_le : S ≤ B₀ := Nat.le_trans (by
    have : S + 2 ≤ (S + 2) ^ 13 := Nat.le_self_pow (by decide) _; omega)
    (Nat.le_self_pow (by omega) _)
  have h2 : S + 1 ≤ 200 * ((1 + S) + 2) ^ 13 := by
    have : (1 + S) + 2 ≤ ((1 + S) + 2) ^ 13 := Nat.le_self_pow (by decide) _; omega
  have h3 : B₀ ≤ (200 * ((1 + S) + 2) ^ 13) ^ (D + 1) := cc_bound_mono (by omega) (le_refl D)
  have hSB : (S + 1) * B₀ ≤ B₁ := by
    calc (S + 1) * B₀ ≤ (200 * ((1 + S) + 2) ^ 13) * (200 * ((1 + S) + 2) ^ 13) ^ (D + 1) :=
          Nat.mul_le_mul h2 h3
      _ = B₁ := by dsimp only [B₁]; rw [show (1 + D) + 1 = (D + 1) + 1 by omega, Nat.pow_succ _ (D + 1), Nat.mul_comm]
  have hW : 1 + S * B₀ ≤ (S + 1) * B₀ := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hD : S + S * B₀ ≤ (S + 1) * B₀ := by rw [Nat.add_mul, Nat.one_mul]; omega
  exact ⟨Nat.le_trans hW hSB, Nat.le_trans hD hSB⟩

/-- Uniform exponential-in-depth, polynomial-in-size wire and depth upper bound for `ac0CCVToCompCircuit`. -/
theorem ac0CCVToCompCircuit_bounds {n : Nat} : ∀ f : AC0CCVFormula n, f.WellFormed →
      let C := ac0CCVToCompCircuit f; let B := (200 * (f.size + 2) ^ 13) ^ (f.depth + 1)
      C.WellFormed ∧ C.varCount = n ∧ C.numWires ≤ B ∧ C.net.length ≤ B
  | .const _, _ => ⟨⟨Nat.zero_lt_one, fun _ => rfl⟩, rfl, cc_one_le_bound _ _, Nat.zero_le _⟩
  | .input idx, hwf => ⟨⟨Nat.zero_lt_one, fun _ => by
      simp only [ac0CCVToCompCircuit, litCompCircuit, Bool.false_eq_true, ↓reduceIte,
        WireInit.valid, decide_eq_true_eq]
      exact hwf⟩, rfl, cc_one_le_bound _ _, Nat.zero_le _⟩
  | .neg f, hwf => by
      have ih := ac0CCVToCompCircuit_bounds f hwf
      have hB := cc_bound_mono (s₁ := f.size) (s₂ := f.neg.size) (d₁ := f.depth) (d₂ := f.neg.depth)
        (by simp [AC0CCVFormula.size]) (by simp [AC0CCVFormula.depth])
      refine ⟨⟨ih.1.1, fun w => by
        have hw := w.2; dsimp only [ac0CCVToCompCircuit, negCompCircuit] at hw ⊢
        rw [WireInit.valid_negate]; exact ih.1.2 ⟨_, by omega⟩⟩,
        ih.2.1, Nat.le_trans ih.2.2.1 hB,
        Nat.le_trans (by simpa [ac0CCVToCompCircuit, negCompCircuit] using ih.2.2.2) hB⟩
  | .andList fs, hwf => by
      have hlist := listBoundsAux fs hwf; have hfb := foldCompCircuit_bounds false n _ hlist.1
      have hstep := cc_fold_poly_step (AC0CCVFormula.size.sizeList fs) (AC0CCVFormula.depth.depthList fs)
      exact ⟨hfb.1, hfb.2.1,
        Nat.le_trans (Nat.le_trans hfb.2.2.1 (Nat.add_le_add_left hlist.2.2.1 1)) hstep.1,
        Nat.le_trans (Nat.le_trans hfb.2.2.2 (Nat.add_le_add hlist.2.1 hlist.2.2.2)) hstep.2⟩
  | .orList fs, hwf => by
      have hlist := listBoundsAux fs hwf; have hfb := foldCompCircuit_bounds true n _ hlist.1
      have hstep := cc_fold_poly_step (AC0CCVFormula.size.sizeList fs) (AC0CCVFormula.depth.depthList fs)
      exact ⟨hfb.1, hfb.2.1,
        Nat.le_trans (Nat.le_trans hfb.2.2.1 (Nat.add_le_add_left hlist.2.2.1 1)) hstep.1,
        Nat.le_trans (Nat.le_trans hfb.2.2.2 (Nat.add_le_add hlist.2.1 hlist.2.2.2)) hstep.2⟩
  | .ccvOracle fs, hwf => by
      have hlist := listBoundsAux fs hwf; have hb := bundleCompCircuits_spec n [] _ hlist.1
      set M := bundleCompCircuits n (ac0CCVToCompCircuit.compileList fs); set S := AC0CCVFormula.size.sizeList fs
      set D := AC0CCVFormula.depth.depthList fs; set B₀ := (200 * (S + 2) ^ 13) ^ (D + 1)
      have hdec := ccvDeciderCircuit_spec M.outLen
      have hcomp := fccCompose_wellFormed M (ccvDeciderCircuit M.outLen).toMulti hb.1
      have hMout : M.outLen ≤ S := by rw [hb.2.2.1]; exact hlist.2.1
      have hdecW : max (ccvDeciderCircuit M.outLen).toMulti.numWires 1 ≤ 100 * (S + 2) ^ 12 :=
        max_le (Nat.le_trans hdec.2.2.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 12)))
          (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
      have hdecD : (ccvDeciderCircuit M.outLen).toMulti.net.length ≤ 100 * (S + 2) ^ 12 :=
        Nat.le_trans hdec.2.2.2.1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 12))
      have h1B : 1 ≤ B₀ := cc_one_le_bound S D
      have hMW : max M.numWires 1 ≤ (S + 1) * B₀ := by
        have h2 : M.numWires ≤ 1 + S * B₀ := by rw [hb.2.2.2.1]; exact Nat.add_le_add_left hlist.2.2.1 1
        have h3 : 1 + S * B₀ ≤ (S + 1) * B₀ := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h4 : 1 ≤ (S + 1) * B₀ := Nat.mul_pos (by omega) h1B; exact max_le (Nat.le_trans h2 h3) h4
      have hMD : M.net.length ≤ S * B₀ := by rw [hb.2.2.2.2.1]; exact hlist.2.2.2
      have h3 : B₀ ≤ (200 * ((1 + S) + 2) ^ 13) ^ (D + 1) := cc_bound_mono (by omega) (le_refl D)
      have hmul13 : 100 * (S + 2) ^ 12 * (S + 1) ≤ 200 * ((1 + S) + 2) ^ 13 := by
        have hpow : (S + 2) ^ 12 * (S + 1) ≤ ((1 + S) + 2) ^ 13 := by
          rw [Nat.pow_succ _ 12]; exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) 12) (by omega)
        calc 100 * (S + 2) ^ 12 * (S + 1) = 100 * ((S + 2) ^ 12 * (S + 1)) := Nat.mul_assoc _ _ _
          _ ≤ 100 * ((1 + S) + 2) ^ 13 := Nat.mul_le_mul_left _ hpow
          _ ≤ 200 * ((1 + S) + 2) ^ 13 := Nat.mul_le_mul_right _ (by decide)
      have hpow_step : (200 * ((1 + S) + 2) ^ 13) * (200 * ((1 + S) + 2) ^ 13) ^ (D + 1) =
          (200 * ((1 + S) + 2) ^ 13) ^ ((1 + D) + 1) := by
        rw [show (1 + D) + 1 = (D + 1) + 1 by omega, Nat.pow_succ _ (D + 1), Nat.mul_comm]
      refine ⟨hcomp.1, hcomp.2.trans hb.2.1, ?_, ?_⟩
      · dsimp only [ac0CCVToCompCircuit, fccCompose, AC0CCVFormula.size, AC0CCVFormula.depth]
        calc max (ccvDeciderCircuit M.outLen).toMulti.numWires 1 * max M.numWires 1
            ≤ (100 * (S + 2) ^ 12) * ((S + 1) * B₀) := Nat.mul_le_mul hdecW hMW
          _ = (100 * (S + 2) ^ 12 * (S + 1)) * B₀ := (Nat.mul_assoc _ _ _).symm
          _ ≤ (200 * ((1 + S) + 2) ^ 13) * (200 * ((1 + S) + 2) ^ 13) ^ (D + 1) := Nat.mul_le_mul hmul13 h3
          _ = (200 * ((1 + S) + 2) ^ 13) ^ ((1 + D) + 1) := hpow_step
      · dsimp only [ac0CCVToCompCircuit, AC0CCVFormula.size, AC0CCVFormula.depth]
        calc (fccCompose M (ccvDeciderCircuit M.outLen).toMulti).net.length
            ≤ M.net.length * max (ccvDeciderCircuit M.outLen).toMulti.numWires 1 +
                (ccvDeciderCircuit M.outLen).toMulti.net.length := fccCompose_depth _ _
          _ ≤ (S * B₀) * (100 * (S + 2) ^ 12) + 100 * (S + 2) ^ 12 := Nat.add_le_add (Nat.mul_le_mul hMD hdecW) hdecD
          _ ≤ (S * B₀) * (100 * (S + 2) ^ 12) + 100 * (S + 2) ^ 12 * B₀ :=
              Nat.add_le_add_left (Nat.le_mul_of_pos_right _ h1B) _
          _ = (100 * (S + 2) ^ 12 * (S + 1)) * B₀ := by set c := 100 * (S + 2) ^ 12; ring
          _ ≤ (200 * ((1 + S) + 2) ^ 13) * (200 * ((1 + S) + 2) ^ 13) ^ (D + 1) := Nat.mul_le_mul hmul13 h3
          _ = (200 * ((1 + S) + 2) ^ 13) ^ ((1 + D) + 1) := hpow_step
where
  listBoundsAux {n : Nat} : ∀ fs : List (AC0CCVFormula n), AC0CCVFormula.WellFormed.wfList fs →
      let cs := ac0CCVToCompCircuit.compileList fs; let S := AC0CCVFormula.size.sizeList fs
      let D := AC0CCVFormula.depth.depthList fs; let B := (200 * (S + 2) ^ 13) ^ (D + 1)
      (∀ c ∈ cs, c.WellFormed ∧ c.varCount = n) ∧ cs.length ≤ S ∧
      (cs.map (·.numWires)).sum ≤ S * B ∧ (cs.map (·.net.length)).sum ≤ S * B
    | [], _ => ⟨(fun _ h => by cases h), Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
    | f :: rest, hwf => by
        have h1 := ac0CCVToCompCircuit_bounds f hwf.1; have h2 := listBoundsAux rest hwf.2
        set S := f.size + AC0CCVFormula.size.sizeList rest; set D := max f.depth (AC0CCVFormula.depth.depthList rest)
        set B := (200 * (S + 2) ^ 13) ^ (D + 1)
        have hB1 : (200 * (f.size + 2) ^ 13) ^ (f.depth + 1) ≤ B :=
          cc_bound_mono (Nat.le_add_right _ _) (le_max_left _ _)
        have hB2 : (200 * (AC0CCVFormula.size.sizeList rest + 2) ^ 13) ^
            (AC0CCVFormula.depth.depthList rest + 1) ≤ B :=
          cc_bound_mono (Nat.le_add_left _ _) (le_max_right _ _)
        have hfpos : 1 ≤ f.size := by cases f <;> simp [AC0CCVFormula.size]
        have h1B : B ≤ f.size * B := Nat.le_mul_of_pos_left B hfpos; refine ⟨fun c hc => ?_, ?_, ?_, ?_⟩
        · rcases List.mem_cons.mp hc with rfl | hc'
          · exact ⟨h1.1, h1.2.1⟩
          · exact h2.1 c hc'
        · dsimp only [ac0CCVToCompCircuit.compileList, List.length_cons, AC0CCVFormula.size.sizeList]
          have := h2.2.1; omega
        · dsimp only [ac0CCVToCompCircuit.compileList, List.map_cons, List.sum_cons,
            AC0CCVFormula.size.sizeList]
          have hA := Nat.le_trans h1.2.2.1 hB1; have hC := Nat.le_trans h2.2.2.1 (Nat.mul_le_mul_left _ hB2)
          rw [Nat.add_mul]; exact Nat.add_le_add (Nat.le_trans hA h1B) hC
        · dsimp only [ac0CCVToCompCircuit.compileList, List.map_cons, List.sum_cons,
            AC0CCVFormula.size.sizeList]
          have hA := Nat.le_trans h1.2.2.2 hB1; have hC := Nat.le_trans h2.2.2.2 (Nat.mul_le_mul_left _ hB2)
          rw [Nat.add_mul]; exact Nat.add_le_add (Nat.le_trans hA h1B) hC

/-- **Forward `AC⁰(CCV) ⊆ CC` (`Cook–Filmus–Lê '14`):** every constant-depth polynomial-size
`AC⁰(CCV)` formula family compiles into a polynomial-size fanout-1 comparator circuit family. -/
theorem inAC0CCVCircuit_subset_inCCCircuit {L : Word → Bool} (hL : InAC0CCVCircuit L) : InCCCircuit L := by
  obtain ⟨d, A, k, F, hF, hEval⟩ := hL; refine ⟨(200 * (A + 2) ^ 13) ^ (d + 1), 13 * k * (d + 1),
    fun n => ac0CCVToCompCircuit (F n), fun n => ?_, fun x => ?_⟩
  · have hb := ac0CCVToCompCircuit_bounds (F n) (hF n).1
    have hpoly : (200 * ((F n).size + 2) ^ 13) ^ ((F n).depth + 1) ≤
        (200 * (A + 2) ^ 13) ^ (d + 1) * (n + 2) ^ (13 * k * (d + 1)) := by
      have h1 : 200 * ((F n).size + 2) ^ 13 ≤ 200 * (A + 2) ^ 13 * (n + 2) ^ (13 * k) := by
        have hsz : (F n).size + 2 ≤ (A + 2) * (n + 2) ^ k := by
          have : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega); have := (hF n).2.2; rw [Nat.add_mul]; omega
        calc 200 * ((F n).size + 2) ^ 13
            ≤ 200 * ((A + 2) * (n + 2) ^ k) ^ 13 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsz 13)
          _ = 200 * (A + 2) ^ 13 * (n + 2) ^ (13 * k) := by
              rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc, Nat.mul_comm k 13]
      calc (200 * ((F n).size + 2) ^ 13) ^ ((F n).depth + 1)
          ≤ (200 * (A + 2) ^ 13 * (n + 2) ^ (13 * k)) ^ ((F n).depth + 1) := Nat.pow_le_pow_left h1 _
        _ ≤ (200 * (A + 2) ^ 13 * (n + 2) ^ (13 * k)) ^ (d + 1) :=
            Nat.pow_le_pow_right (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by omega)))
              (Nat.pow_pos (by omega))) (Nat.add_le_add_right (hF n).2.1 1)
        _ = (200 * (A + 2) ^ 13) ^ (d + 1) * (n + 2) ^ (13 * k * (d + 1)) := by rw [Nat.mul_pow, ← Nat.pow_mul]
    exact ⟨hb.1, hb.2.1, Nat.le_trans hb.2.2.1 hpoly, Nat.le_trans hb.2.2.2 hpoly⟩
  · rw [ac0CCVToCompCircuit_eval, hEval]

/-- Encodes a concrete `CompCircuit` as a depth-`2` `AC0CCVFormula` making one `ccvWord` call. -/
def compCircuitToAC0CCV (n : Nat) (C : CompCircuit) : AC0CCVFormula n :=
  let W := C.numWires; let D := C.net.length; let outW := C.outWire.1
  let hdr := (List.replicate W true ++ [false] ++ List.replicate D true ++ [false] ++
    List.replicate outW true ++ [false]).map (AC0CCVFormula.const (n := n))
  let body := ((encodeUnivInput W D C.net (fun _ => false)).take (D * pairCount W)).map
    (AC0CCVFormula.const (n := n))
  let inits := (List.finRange W).map fun w =>
    match C.inits w with
    | .const b => AC0CCVFormula.const (n := n) b
    | .pos idx => AC0CCVFormula.input (n := n) idx
    | .neg idx => AC0CCVFormula.neg (AC0CCVFormula.input (n := n) idx)
  .ccvOracle (hdr ++ body ++ inits)

/-- **Reverse `CC ⊆ AC⁰(CCV)`:** every polynomial-size comparator circuit family is a depth-`2`
`AC⁰(CCV)` formula via `encodeGridCCV` and `ccvWord_encodeGridCCV_of_valid`. -/
theorem inCCCircuit_subset_inAC0CCVCircuit {L : Word → Bool} (hL : InCCCircuit L) : InAC0CCVCircuit L := by
  obtain ⟨A, k, C, hC, hEval⟩ := hL
  refine ⟨2, 12 * (A + 1) ^ 3 + 10, 3 * k, fun n => compCircuitToAC0CCV n (C n), fun n => ?_, fun x => ?_⟩
  · have hwf_list : ∀ fs : List (AC0CCVFormula n),
        (∀ f ∈ fs, f.WellFormed ∧ f.depth ≤ 1 ∧ f.size ≤ 2) →
        AC0CCVFormula.WellFormed.wfList fs ∧
        AC0CCVFormula.depth.depthList fs ≤ 1 ∧
        AC0CCVFormula.size.sizeList fs ≤ 2 * fs.length := fun fs h => by
      induction fs with
      | nil => exact ⟨trivial, Nat.zero_le _, le_refl 0⟩
      | cons a tl ih =>
          have h1 := h a List.mem_cons_self
          have h2 := ih fun b hb => h b (List.mem_cons_of_mem a hb)
          exact ⟨⟨h1.1, h2.1⟩, max_le h1.2.1 h2.2.1, by simp [AC0CCVFormula.size.sizeList]; omega⟩
    let Cn := C n
    let fs : List (AC0CCVFormula n) :=
      (List.replicate Cn.numWires true ++ [false] ++ List.replicate Cn.net.length true ++
        [false] ++ List.replicate Cn.outWire.1 true ++ [false]).map (AC0CCVFormula.const (n := n)) ++
      ((encodeUnivInput Cn.numWires Cn.net.length Cn.net (fun _ => false)).take
        (Cn.net.length * pairCount Cn.numWires)).map (AC0CCVFormula.const (n := n)) ++
      (List.finRange Cn.numWires).map (fun w => match Cn.inits w with
        | .const b => AC0CCVFormula.const (n := n) b
        | .pos idx => AC0CCVFormula.input (n := n) idx
        | .neg idx => AC0CCVFormula.neg (AC0CCVFormula.input (n := n) idx))
    have hl := hwf_list fs fun f hf => by
      simp only [fs, List.mem_append, List.mem_map] at hf
      rcases hf with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨w, _, rfl⟩
      · exact ⟨trivial, Nat.zero_le 1, Nat.le_succ 1⟩
      · exact ⟨trivial, Nat.zero_le 1, Nat.le_succ 1⟩
      · have hv := (hC n).1.2 w; rw [(hC n).2.1] at hv
        cases hi : Cn.inits w with
        | const _ => exact ⟨trivial, Nat.zero_le 1, Nat.le_succ 1⟩
        | pos idx =>
            rw [hi] at hv
            exact ⟨by simpa [WireInit.valid, AC0CCVFormula.WellFormed] using hv, Nat.zero_le 1, Nat.le_succ 1⟩
        | neg idx =>
            rw [hi] at hv; exact ⟨by simpa [WireInit.valid, AC0CCVFormula.WellFormed] using hv, le_refl 1, le_refl 2⟩
    refine ⟨hl.1, by dsimp [compCircuitToAC0CCV, AC0CCVFormula.depth]; exact Nat.add_le_add_left hl.2.1 1, ?_⟩
    have hW := (hC n).2.2.1; have hD := (hC n).2.2.2; have ho := Cn.outWire.2
    have hW' : Cn.numWires ≤ (A + 1) * (n + 2) ^ k := Nat.le_trans hW (Nat.mul_le_mul_right _ (by omega))
    have hD' : Cn.net.length ≤ (A + 1) * (n + 2) ^ k := Nat.le_trans hD (Nat.mul_le_mul_right _ (by omega))
    have hcub : Cn.net.length * (Cn.numWires * Cn.numWires) ≤ (A + 1) ^ 3 * (n + 2) ^ (3 * k) := by
      calc Cn.net.length * (Cn.numWires * Cn.numWires)
          ≤ ((A + 1) * (n + 2) ^ k) * (((A + 1) * (n + 2) ^ k) * ((A + 1) * (n + 2) ^ k)) :=
            Nat.mul_le_mul hD' (Nat.mul_le_mul hW' hW')
        _ = (A + 1) ^ 3 * (n + 2) ^ (3 * k) := by rw [show 3 * k = k + k + k by omega, Nat.pow_add, Nat.pow_add]; ring
    have htk : min (Cn.net.length * pairCount Cn.numWires)
        (encodeUnivInput Cn.numWires Cn.net.length Cn.net (fun _ => false)).length ≤
        (A + 1) ^ 3 * (n + 2) ^ (3 * k) :=
      Nat.le_trans (Nat.min_le_left _ _) (Nat.le_trans (Nat.mul_le_mul_left _
        (Nat.le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) hcub)
    have hA3 : A ≤ (A + 1) ^ 3 := Nat.le_trans (by omega) (Nat.le_self_pow (by decide) (A + 1))
    have hpk : (n + 2) ^ k ≤ (n + 2) ^ (3 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    have hlin : Cn.numWires ≤ (A + 1) ^ 3 * (n + 2) ^ (3 * k) := Nat.le_trans hW (Nat.mul_le_mul hA3 hpk)
    have hDlin : Cn.net.length ≤ (A + 1) ^ 3 * (n + 2) ^ (3 * k) := Nat.le_trans hD (Nat.mul_le_mul hA3 hpk)
    have hlen : fs.length ≤ 5 * ((A + 1) ^ 3 * (n + 2) ^ (3 * k)) + 3 := by
      simp only [fs, List.length_append, List.length_map, List.length_replicate,
        List.length_singleton, List.length_take, List.length_finRange]; omega
    have hp3 : 1 ≤ (n + 2) ^ (3 * k) := Nat.pow_pos (by omega)
    have hre : (12 * (A + 1) ^ 3 + 10) * (n + 2) ^ (3 * k) =
        12 * ((A + 1) ^ 3 * (n + 2) ^ (3 * k)) + 10 * (n + 2) ^ (3 * k) := by ring
    change 1 + AC0CCVFormula.size.sizeList fs ≤ _; have hsz := hl.2.2; omega
  · have hevMap : ∀ fs : List (AC0CCVFormula x.length),
        AC0CCVFormula.eval.evalMap x fs = fs.map (fun f => f.eval x) := fun fs => by
      induction fs with | nil => rfl | cons a tl ih => simp [AC0CCVFormula.eval.evalMap, ih]
    dsimp only [compCircuitToAC0CCV, AC0CCVFormula.eval]; rw [hevMap]; set Cn := C x.length; have hmapEq :
        ((List.replicate Cn.numWires true ++ [false] ++ List.replicate Cn.net.length true ++
          [false] ++ List.replicate Cn.outWire.1 true ++ [false]).map (AC0CCVFormula.const (n := x.length)) ++
        ((encodeUnivInput Cn.numWires Cn.net.length Cn.net (fun _ => false)).take
          (Cn.net.length * pairCount Cn.numWires)).map (AC0CCVFormula.const (n := x.length)) ++
        (List.finRange Cn.numWires).map (fun w => match Cn.inits w with
          | .const b => AC0CCVFormula.const (n := x.length) b
          | .pos idx => AC0CCVFormula.input (n := x.length) idx
          | .neg idx => AC0CCVFormula.neg (AC0CCVFormula.input (n := x.length) idx))).map
          (fun f : AC0CCVFormula x.length => f.eval x) =
        encodeGridCCV Cn.numWires Cn.net.length Cn.outWire.1 Cn.net (Cn.initVec x) := by
      have hconstId : ∀ l : List Bool,
          (l.map (AC0CCVFormula.const (n := x.length))).map (fun f => f.eval x) = l := fun l => by
        rw [List.map_map]; exact List.map_id' l
      rw [List.map_append, List.map_append, hconstId, hconstId, List.map_map]
      dsimp only [encodeGridCCV, encodeUnivInput]
      rw [List.take_left' (by
        simp only [List.length_flatMap, List.length_map, orderedPairs_length,
          List.map_const', List.sum_replicate, List.length_range]; rfl)]
      simp only [List.append_assoc]; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1; congr 1
      refine List.map_congr_left fun w _ => ?_
      dsimp only [Function.comp_def, CompCircuit.initVec]; cases Cn.inits w <;> rfl
    rw [hmapEq]
    have hval : ((List.range Cn.net.length).all fun t =>
        validGridLayer Cn.numWires (fun pIdx =>
          OracleCircuit.lookup (encodeUnivInput Cn.numWires Cn.net.length Cn.net (Cn.initVec x))
            (t * pairCount Cn.numWires + pIdx.1))) = true := by
      rw [List.all_eq_true]; intro t ht; rw [List.mem_range] at ht; rw [validGridLayer_iff_no_pair_conflict]
      intro i hi p₁ p₂ hlt hinc1 hinc2; by_contra hboth
      have hr1 : OracleCircuit.lookup (encodeUnivInput Cn.numWires Cn.net.length Cn.net (Cn.initVec x))
          (t * pairCount Cn.numWires + p₁.1) = true := by
        cases h1 : OracleCircuit.lookup _ _ <;> simp [h1] at hboth ⊢
      have hr2 : OracleCircuit.lookup (encodeUnivInput Cn.numWires Cn.net.length Cn.net (Cn.initVec x))
          (t * pairCount Cn.numWires + p₂.1) = true := by
        cases h2 : OracleCircuit.lookup _ _ <;> simp [hr1, h2] at hboth ⊢
      let L := Cn.net[t]'ht; let ops := orderedPairs Cn.numWires
      have hread : ∀ p : Fin (pairCount Cn.numWires),
          OracleCircuit.lookup (encodeUnivInput Cn.numWires Cn.net.length Cn.net (Cn.initVec x))
            (t * pairCount Cn.numWires + p.1) = true →
          let e := ops.getD p.1 (0, 0)
          ∃ he1 : e.1 < Cn.numWires, e.1 < e.2 ∧ e.2 < Cn.numWires ∧ (L.partner ⟨e.1, he1⟩).1 = e.2 := by
        intro p hp; have hplen : p.1 < ops.length := by dsimp [ops]; rw [orderedPairs_length]; exact p.2
        have hmem := (mem_orderedPairs_iff Cn.numWires (ops.getD p.1 (0, 0))).mp (by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hplen]; exact List.getElem_mem hplen)
        refine ⟨by omega, hmem.1, hmem.2, ?_⟩
        dsimp only [OracleCircuit.lookup, encodeUnivInput] at hp
        have hidx_lt : t * pairCount Cn.numWires + p.1 < Cn.net.length * pairCount Cn.numWires := by
          have : (t + 1) * pairCount Cn.numWires ≤ Cn.net.length * pairCount Cn.numWires := Nat.mul_le_mul_right _ ht
          rw [Nat.add_mul, Nat.one_mul] at this; omega
        rw [List.getElem?_append_left (by
          simp only [List.length_flatMap, List.length_map, orderedPairs_length,
            List.map_const', List.sum_replicate, List.length_range]; exact hidx_lt)] at hp
        rw [getElem?_flatMap_constLen _ (pairCount Cn.numWires)
          (fun _ => by rw [List.length_map, orderedPairs_length]; rfl) Cn.net.length _ hidx_lt] at hp
        have hPpos : 0 < pairCount Cn.numWires := Nat.lt_of_le_of_lt (Nat.zero_le _) p.2
        have hdiv : (t * pairCount Cn.numWires + p.1) / pairCount Cn.numWires = t := by
          rw [Nat.mul_comm t, Nat.mul_add_div hPpos, Nat.div_eq_of_lt p.2, Nat.add_zero]
        have hmod : (t * pairCount Cn.numWires + p.1) % pairCount Cn.numWires = p.1 := by
          rw [Nat.mul_comm t, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2]
        have hgd : ops.getD p.1 (0, 0) = ops[p.1]'hplen := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hplen]; rfl
        rw [hdiv, hmod, List.getElem?_map, List.getElem?_eq_getElem hplen, Option.map_some, Option.getD_some,
            List.getElem?_eq_getElem ht, ← hgd] at hp
        have hlt1 : (ops.getD p.1 (0, 0)).1 < Cn.numWires := by omega
        have hlt2 : (ops.getD p.1 (0, 0)).2 < Cn.numWires := hmem.2
        simp only [hlt1, hlt2, ↓reduceDIte, decide_eq_true_eq] at hp; exact congrArg Fin.val hp
      set e₁ := ops.getD p₁.1 (0, 0); set e₂ := ops.getD p₂.1 (0, 0)
      obtain ⟨h1a_lt, h1lt, h1b_lt, h1p⟩ := hread p₁ hr1; obtain ⟨h2a_lt, h2lt, h2b_lt, h2p⟩ := hread p₂ hr2
      change e₁.1 < e₁.2 at h1lt; change e₂.1 < e₂.2 at h2lt
      have hsym : ∀ a b (ha : a < Cn.numWires) (hb : b < Cn.numWires),
          (L.partner ⟨a, ha⟩).1 = b → (L.partner ⟨b, hb⟩).1 = a := fun a b ha hb h => by
        have hi2 := L.involutive ⟨a, ha⟩; rw [show L.partner ⟨a, ha⟩ = ⟨b, hb⟩ from Fin.ext h] at hi2
        exact congrArg Fin.val hi2
      have hpart : ∀ {a b : Nat} (ha : a < Cn.numWires), a = i → (L.partner ⟨a, ha⟩).1 = b →
          (L.partner ⟨i, hi⟩).1 = b := fun {a b} ha heq hp => by
        rwa [show (⟨a, ha⟩ : Fin Cn.numWires) = ⟨i, hi⟩ from Fin.ext heq] at hp
      have heq_e : e₁ = e₂ := by
        rcases hinc1 with h1a | h1b <;> rcases hinc2 with h2a | h2b
        · exact Prod.ext (h1a.trans h2a.symm)
            ((hpart h1a_lt h1a h1p).symm.trans (hpart h2a_lt h2a h2p))
        · have hp1 : (L.partner ⟨i, hi⟩).1 = e₁.2 := hpart h1a_lt h1a h1p
          have hp2 : (L.partner ⟨i, hi⟩).1 = e₂.1 := hpart h2b_lt h2b (hsym e₂.1 e₂.2 h2a_lt h2b_lt h2p); omega
        · have hp1 : (L.partner ⟨i, hi⟩).1 = e₁.1 := hpart h1b_lt h1b (hsym e₁.1 e₁.2 h1a_lt h1b_lt h1p)
          have hp2 : (L.partner ⟨i, hi⟩).1 = e₂.2 := hpart h2a_lt h2a h2p; omega
        · exact Prod.ext
            ((hpart h1b_lt h1b (hsym e₁.1 e₁.2 h1a_lt h1b_lt h1p)).symm.trans
             (hpart h2b_lt h2b (hsym e₂.1 e₂.2 h2a_lt h2b_lt h2p)))
            (h1b.trans h2b.symm)
      have hp1_lt : p₁.1 < ops.length := by dsimp [ops]; rw [orderedPairs_length]; exact p₁.2
      have hp2_lt : p₂.1 < ops.length := by dsimp [ops]; rw [orderedPairs_length]; exact p₂.2
      have hgetEq : ops[p₁.1]? = ops[p₂.1]? := by
        rw [List.getElem?_eq_getElem hp1_lt, List.getElem?_eq_getElem hp2_lt]; congr 1
        simpa [e₁, e₂, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp1_lt,
          List.getElem?_eq_getElem hp2_lt] using heq_e
      exact List.nodup_iff_getElem?_ne_getElem?.mp (orderedPairs_nodup Cn.numWires) p₁.1 p₂.1 hlt hp2_lt hgetEq
    rw [ccvWord_encodeGridCCV_of_valid (hC x.length).1.1 Cn.outWire.2 Cn.net (le_refl _) (Cn.initVec x) hval]
    exact hEval x

/-- **`AC⁰(CCV) = CC` (Circuit Level, `Cook–Filmus–Lê '14` Theorem 3.1):**
constant-depth `AC⁰` circuits with `CCV` oracle gates have the exact same computational power as
polynomial-size fanout-1 comparator circuits. -/
theorem inAC0CCV_iff_inCCCircuit (L : Word → Bool) : InAC0CCVCircuit L ↔ InCCCircuit L :=
  ⟨inAC0CCVCircuit_subset_inCCCircuit, inCCCircuit_subset_inAC0CCVCircuit⟩

/-- **Uniform `AC⁰(CCV) = CC` Robustness (`Cook–Filmus–Lê '14`):** uniform `AC⁰(CCV)` coincides with uniform `CC`. -/
theorem inAC0CCV_iff_inCC (L : Word → Bool) : InAC0CCV L ↔ InCC L :=
  ⟨fun h => ⟨inAC0CCVCircuit_subset_inCCCircuit h.1, h.2⟩, fun h => ⟨inCCCircuit_subset_inAC0CCVCircuit h.1, h.2⟩⟩

/-! ## Section 5: Pebble-Flow DAG Reachability, `NL ⊆ CC`, `L ⊆ CC`, & Logspace Robustness -/

/-- Compiles a single `NLMachine` transition `nlStep prog r B x c₁ c₂` on words of length `n` into
a single `WireInit` literal using `VLAndVNLSavitchNC2.nlStep_eq_nlStepAtLen`. -/
def nlStepWireInit (prog : List NLInstr) (r B n c₁ c₂ : Nat) : WireInit :=
  match nlStepInputIdx prog r B c₁ with
  | none => .const (nlStepAtLen prog r B n false c₁ c₂)
  | some j =>
      if j < n then
        match nlStepAtLen prog r B n true c₁ c₂, nlStepAtLen prog r B n false c₁ c₂ with
        | true, true => .const true
        | false, false => .const false
        | true, false => .pos j
        | false, true => .neg j
      else .const (nlStepAtLen prog r B n false c₁ c₂)

/-- `nlStepWireInit` is valid for input length `n` and evaluates to `nlStep` on every length-`n` word. -/
theorem nlStepWireInit_spec (prog : List NLInstr) (r B n c₁ c₂ : Nat) :
    (nlStepWireInit prog r B n c₁ c₂).valid n = true ∧
    ∀ x : Word, x.length = n → (nlStepWireInit prog r B n c₁ c₂).eval x = nlStep prog r B x c₁ c₂ := by
  refine ⟨?_, fun x hx => ?_⟩
  · dsimp only [nlStepWireInit]
    cases nlStepInputIdx prog r B c₁ with
    | none => rfl
    | some j =>
        by_cases hj : j < n
        · simp only [hj, ↓reduceIte]
          cases nlStepAtLen prog r B n true c₁ c₂ <;> cases nlStepAtLen prog r B n false c₁ c₂ <;>
            simp [WireInit.valid, hj]
        · simp only [hj, ↓reduceIte]; rfl
  · rw [nlStep_eq_nlStepAtLen prog r B n hx c₁ c₂]; dsimp only [nlStepWireInit]
    cases hidx : nlStepInputIdx prog r B c₁ with
    | none => rfl
    | some j =>
        by_cases hj : j < n
        · simp only [hj, ↓reduceIte]; cases hT : nlStepAtLen prog r B n true c₁ c₂ <;>
            cases hF : nlStepAtLen prog r B n false c₁ c₂ <;>
            cases hxbit : OracleCircuit.lookup x j <;> simp [WireInit.eval, hxbit, hT, hF]
        · simp only [hj, ↓reduceIte]
          have hnone : OracleCircuit.lookup x j = false := by
            dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_none (by omega)]; rfl
          rw [hnone]; rfl

/-- Pebble-flow comparator circuit computing `GraphReachIn` on `V` vertices for `V` steps from
source `src < V`, parameterized by an arbitrary `WireInit` edge oracle `edgeInit`. -/
def dagReachCircuit (n V src : Nat) (edgeInit : Nat → Nat → WireInit) : MultiCompCircuit :=
  let N := (V + 1) * V; let P := N * N + 1; let E := V * V * V
  let M := P * E; let base := P + M; let totalW := base + N + M
  let edgeWire (idx : Nat) : WireInit :=
    if (idx / V) % V = idx % V then .const true else edgeInit ((idx / V) % V) (idx % V)
  { numWires := totalW
    varCount := n
    outLen := N
    inits := fun w =>
      if w.1 < P then .const true
      else if w.1 < base then edgeWire ((w.1 - P) % E)
      else if w.1 < base + N then .const false
      else (edgeWire ((w.1 - (base + N)) % E)).negate
    net :=
      (List.range P).flatMap fun r =>
        pairLayer totalW r (base + src) ::
          (List.range E).flatMap fun idx =>
            let d := idx / (V * V); let u := (idx / V) % V; let w := idx % V; let g := r * E + idx
            condCompNet totalW (P + g) (base + d * V + u) (base + (d + 1) * V + w) (base + N + g)
    outWires := fun p => ⟨base + p.1, by dsimp only [totalW, base, N]; omega⟩ }
private def dagPsi (totalW base N : Nat) (hbd : base + N ≤ totalW) (v : Fin totalW → Bool) : Nat :=
  (Finset.univ : Finset (Fin N)).sum fun p => if v ⟨base + p.1, by omega⟩ then p.1 + 1 else 0
private theorem dagPsi_le (totalW base N : Nat) (hbd : base + N ≤ totalW) (v : Fin totalW → Bool) :
    dagPsi totalW base N hbd v ≤ N * N := by
  calc dagPsi totalW base N hbd v
      ≤ (Finset.univ : Finset (Fin N)).sum (fun _ => N) :=
        Finset.sum_le_sum fun p _ => by have := p.2; split_ifs <;> omega
    _ = N * N := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]

/-- Exact layered-DAG reachability correctness of `dagReachCircuit` via potential-function
convergence in `N * N + 1` passes. -/
theorem dagReachCircuit_eval (n V src : Nat) (hV : 0 < V) (hsrc : src < V)
    (edgeInit : Nat → Nat → WireInit) (x : Word) :
    let edge : Nat → Nat → Bool := fun u v => (edgeInit u v).eval x
    ∀ d ≤ V, ∀ c < V,
      OracleCircuit.lookup ((dagReachCircuit n V src edgeInit).eval x) (d * V + c) = true ↔
        GraphReachIn edge V d src c := by
  intro edge
  set N := (V + 1) * V with hN_def; set P := N * N + 1 with hP_def; set E := V * V * V with hE_def
  set M := P * E with hM_def; set base := P + M with hbase_def; set totalW := base + N + M with htot_def
  have hN_eq : N = V * V + V := (by rw [hN_def, Nat.add_mul, Nat.one_mul])
  have hbd : base + N ≤ totalW := (by omega); have hsrcN : src < N := by omega
  have hpairM : ∀ {r' idx}, r' < P → idx < E → r' * E + idx < M := fun {r' idx} hr' hidx => by
    have h1 : (r' + 1) * E ≤ P * E := Nat.mul_le_mul_right E hr'; rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hpairN : ∀ {d u}, d ≤ V → u < V → d * V + u < N := fun {d u} hd hu => by
    have h1 : d * V ≤ V * V := Nat.mul_le_mul_right V hd; omega
  have hidxD : ∀ {idx}, idx < E → idx / (V * V) < V := fun {idx} hidx => Nat.div_lt_of_lt_mul hidx
  let eBit (idx : Nat) : Bool := if (idx / V) % V = idx % V then true else edge ((idx / V) % V) (idx % V)
  let Sound (v : Fin totalW → Bool) : Prop :=
    ∀ p : Fin N, v ⟨base + p.1, by have := p.2; omega⟩ = true → GraphReachIn edge V (p.1 / V) src (p.1 % V)
  let AncOK (r₀ k₀ : Nat) (v : Fin totalW → Bool) : Prop :=
    (∀ (r' : Nat), r' ≥ r₀ + 1 → ∀ (hr' : r' < P), v ⟨r', by omega⟩ = true) ∧
    (∀ (r' : Nat), r' ≥ r₀ → ∀ (hr' : r' < P) (idx : Nat) (hidx : idx < E), (r' = r₀ → k₀ ≤ idx) →
      v ⟨P + (r' * E + idx), by have := hpairM hr' hidx; omega⟩ = eBit idx ∧
      v ⟨base + N + (r' * E + idx), by have := hpairM hr' hidx; omega⟩ = !(eBit idx))
  let passNet (r : Nat) : CompNet totalW :=
    pairLayer totalW r (base + src) :: (List.range E).flatMap fun idx =>
      let d := idx / (V * V); let u := (idx / V) % V; let w := idx % V; let g := r * E + idx
      condCompNet totalW (P + g) (base + d * V + u) (base + (d + 1) * V + w) (base + N + g)
  let vInit : Fin totalW → Bool := (dagReachCircuit n V src edgeInit).initVec x
  have hvInit_r : ∀ (r' : Nat) (hr' : r' < P), vInit ⟨r', by omega⟩ = true := fun r' hr' => by
    change ((dagReachCircuit n V src edgeInit).inits ⟨r', _⟩).eval x = true; dsimp only [dagReachCircuit]
    have h1 : r' < (V + 1) * V * ((V + 1) * V) + 1 := hr'; simp only [h1, ↓reduceIte]; rfl
  have hvInit_base : ∀ p : Fin N, vInit ⟨base + p.1, by have := p.2; omega⟩ = false := fun p => by
    have hp2 := p.2; change (if base + p.1 < P then WireInit.const true else if base + p.1 < base then _
      else if base + p.1 < base + N then WireInit.const false else _).eval x = false
    simp only [show ¬ (base + p.1 < P) by omega, show ¬ (base + p.1 < base) by omega,
      show base + p.1 < base + N by omega, ↓reduceIte]; rfl
  have hvInit_e : ∀ (r' : Nat) (hr' : r' < P) (idx : Nat) (hidx : idx < E),
      vInit ⟨P + (r' * E + idx), by have := hpairM hr' hidx; omega⟩ = eBit idx ∧
      vInit ⟨base + N + (r' * E + idx), by have := hpairM hr' hidx; omega⟩ = !(eBit idx) :=
    fun r' hr' idx hidx => by
      have hm := hpairM hr' hidx
      have hmod : (r' * E + idx) % E = idx := by rw [Nat.mul_comm r' E, Nat.mul_add_mod, Nat.mod_eq_of_lt hidx]
      constructor
      · change (if P + (r' * E + idx) < P then WireInit.const true else if P + (r' * E + idx) < base then
          (if ((P + (r' * E + idx) - P) % E / V) % V = (P + (r' * E + idx) - P) % E % V then .const true
           else edgeInit (((P + (r' * E + idx) - P) % E / V) % V) ((P + (r' * E + idx) - P) % E % V))
          else _).eval x = eBit idx
        simp only [show ¬ (P + (r' * E + idx) < P) by omega, show P + (r' * E + idx) < base by omega,
          ↓reduceIte, Nat.add_sub_cancel_left, hmod, eBit]; split_ifs <;> rfl
      · change (if base + N + (r' * E + idx) < P then WireInit.const true
          else if base + N + (r' * E + idx) < base then _
          else if base + N + (r' * E + idx) < base + N then WireInit.const false
          else (if ((base + N + (r' * E + idx) - (base + N)) % E / V) % V =
                (base + N + (r' * E + idx) - (base + N)) % E % V then .const true
            else edgeInit (((base + N + (r' * E + idx) - (base + N)) % E / V) % V)
              ((base + N + (r' * E + idx) - (base + N)) % E % V)).negate).eval x = !(eBit idx)
        simp only [show ¬ (base + N + (r' * E + idx) < P) by omega, show ¬ (base + N + (r' * E + idx) < base) by omega,
          show ¬ (base + N + (r' * E + idx) < base + N) by omega, ↓reduceIte, Nat.add_sub_cancel_left, hmod,
          WireInit.eval_negate, eBit]; split_ifs <;> rfl
  have hpassStep : ∀ (r : Nat) (hr : r < P) (v : Fin totalW → Bool),
      Sound v → v ⟨r, by omega⟩ = true → AncOK r 0 v →
      let v' := CompNet.eval (passNet r) v
      Sound v' ∧ dagPsi totalW base N hbd v ≤ dagPsi totalW base N hbd v' ∧
      (∀ (r' : Nat), r' ≥ r + 1 → ∀ (hr' : r' < P), v' ⟨r', by omega⟩ = true) ∧
      AncOK (r + 1) 0 v' ∧
      (dagPsi totalW base N hbd v' = dagPsi totalW base N hbd v →
        ∀ (d : Nat) (hd : d ≤ V) (c : Nat) (hc : c < V), GraphReachIn edge V d src c →
          v' ⟨base + (d * V + c), by have := hpairN hd hc; omega⟩ = true) := by
    intro r hr v hS hR hAnc; let v0 := (pairLayer totalW r (base + src)).eval v
    have hv0_eq : v0 = fun k : Fin totalW =>
        if k.1 = r then (v ⟨r, by omega⟩ && v ⟨base + src, by omega⟩)
        else if k.1 = base + src then (v ⟨r, by omega⟩ || v ⟨base + src, by omega⟩)
        else v k := eval_pairLayer_of_lt (by omega) (by omega) (by omega) v
    have hS0 : Sound v0 := fun p hp => by
      have hp2 := p.2; rw [hv0_eq] at hp; dsimp only at hp; by_cases hps : p.1 = src
      · rw [hps, Nat.div_eq_of_lt hsrc, Nat.mod_eq_of_lt hsrc]; exact ⟨hsrc, rfl⟩
      · simp only [show base + p.1 ≠ r by omega, show base + p.1 ≠ base + src by omega, ↓reduceIte] at hp
        exact hS p hp
    have hPsi0 : dagPsi totalW base N hbd v ≤ dagPsi totalW base N hbd v0 :=
      Finset.sum_le_sum fun p _ => by
        have hp2 := p.2; rw [hv0_eq]; dsimp only; by_cases hps : p.1 = src
        · have h1 : base + p.1 ≠ r := by omega
          have h2 : (base + p.1 = base + src) ↔ True := iff_true_intro (by omega)
          simp only [h1, h2, ↓reduceIte, hR, Bool.true_or]; split_ifs <;> omega
        · simp only [show base + p.1 ≠ r by omega, show base + p.1 ≠ base + src by omega, ↓reduceIte]; exact le_refl _
    have hSrc0 : v0 ⟨base + src, by omega⟩ = true := by rw [hv0_eq]; simp [show base + src ≠ r by omega, hR]
    have hAnc0 : AncOK r 0 v0 :=
      ⟨fun r' hr1 hr2 => by rw [hv0_eq]; simp [show r' ≠ r by omega, show r' ≠ base + src by omega, hAnc.1 r' hr1 hr2],
       fun r' hr1 hr2 idx hidx _ => by
          have := hpairM hr2 hidx; have hE := hAnc.2 r' hr1 hr2 idx hidx (fun _ => Nat.zero_le _)
          exact ⟨by rw [hv0_eq]; dsimp only
                    simp only [show P + (r' * E + idx) ≠ r by omega, show P + (r' * E + idx) ≠ base + src by omega,
                      ↓reduceIte]; exact hE.1,
                 by rw [hv0_eq]; dsimp only
                    simp only [show base + N + (r' * E + idx) ≠ r by omega,
                      show base + N + (r' * E + idx) ≠ base + src by omega, ↓reduceIte]; exact hE.2⟩⟩
    have hedgeLoop : ∀ (k : Nat) (hk : k ≤ E),
        let vk := CompNet.eval ((List.range k).flatMap fun idx =>
          let d := idx / (V * V); let u := (idx / V) % V; let w := idx % V; let g := r * E + idx
          condCompNet totalW (P + g) (base + d * V + u) (base + (d + 1) * V + w) (base + N + g)) v0
        Sound vk ∧ dagPsi totalW base N hbd v0 ≤ dagPsi totalW base N hbd vk ∧ AncOK r k vk ∧
        (dagPsi totalW base N hbd vk = dagPsi totalW base N hbd v0 →
          vk ⟨base + src, by omega⟩ = true ∧
          ∀ (idx : Nat) (hidx : idx < k),
            let d := idx / (V * V); let u := (idx / V) % V; let w := idx % V
            (u = w ∨ edge u w = true) →
            vk ⟨base + (d * V + u), Nat.lt_of_lt_of_le (Nat.add_lt_add_left
              (hpairN (Nat.le_of_lt (hidxD (Nat.lt_of_lt_of_le hidx hk))) (Nat.mod_lt (idx / V) hV)) base) hbd⟩ = true →
            vk ⟨base + ((d + 1) * V + w), Nat.lt_of_lt_of_le (Nat.add_lt_add_left
              (hpairN (hidxD (Nat.lt_of_lt_of_le hidx hk)) (Nat.mod_lt idx hV)) base) hbd⟩ = true) := by
      intro k hk; induction k with
      | zero => exact ⟨hS0, le_refl _, hAnc0, fun _ => ⟨hSrc0, fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩⟩
      | succ k ih =>
          have hprev := ih (Nat.le_of_succ_le hk)
          set vk := CompNet.eval ((List.range k).flatMap fun idx =>
            let d := idx / (V * V); let u := (idx / V) % V; let w := idx % V; let g := r * E + idx
            condCompNet totalW (P + g) (base + d * V + u) (base + (d + 1) * V + w) (base + N + g)) v0
          set d := k / (V * V); set u := (k / V) % V; set w := k % V; set g := r * E + k
          have hd : d < V := hidxD (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
          have hu : u < V := Nat.mod_lt _ hV; have hw : w < V := Nat.mod_lt _ hV
          have hA_lt : d * V + u < N := hpairN (Nat.le_of_lt hd) hu; have hB_lt : (d + 1) * V + w < N := hpairN hd hw
          have hAB : base + d * V + u < base + (d + 1) * V + w := by rw [Nat.add_mul, Nat.one_mul]; omega
          have hgM : g < M := hpairM hr (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk)
          have hAk := hprev.2.2.1.2 r (le_refl r) hr k (Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk) (fun _ => le_refl k)
          have hstep := condCompNet_eval (n := totalW) (wS := P + g) (wA := base + d * V + u)
            (wB := base + (d + 1) * V + w) (wNS := base + N + g) (by omega) hAB (by omega) (by omega)
            vk hAk.1 hAk.2
          have hcat : CompNet.eval ((List.range (k + 1)).flatMap fun idx =>
              let d := idx / (V * V); let u := (idx / V) % V; let w := idx % V; let g := r * E + idx
              condCompNet totalW (P + g) (base + d * V + u) (base + (d + 1) * V + w) (base + N + g)) v0 =
              CompNet.eval (condCompNet totalW (P + g) (base + d * V + u) (base + (d + 1) * V + w)
                (base + N + g)) vk := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, compNet_eval_append]
          set vnext := CompNet.eval (condCompNet totalW (P + g) (base + d * V + u)
            (base + (d + 1) * V + w) (base + N + g)) vk
          have hAeq := hstep.1; have hBeq := hstep.2.1; have hOth := hstep.2.2.2.2
          let pA : Fin N := ⟨d * V + u, hA_lt⟩; let pB : Fin N := ⟨(d + 1) * V + w, hB_lt⟩
          have hpAB : pA ≠ pB := fun he => by
            have := congrArg Fin.val he; dsimp only [pA, pB] at this; rw [Nat.add_mul, Nat.one_mul] at this; omega
          have hsumEq : ∀ f : Fin N → Nat, (Finset.univ : Finset (Fin N)).sum f =
              f pA + f pB + ((Finset.univ.erase pB).erase pA).sum f := fun f => by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ pB),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpAB, Finset.mem_univ _⟩)]
            ac_rfl
          have hrestEq : ((Finset.univ.erase pB).erase pA).sum
              (fun p => if vnext ⟨base + p.1, by have := p.2; omega⟩ then p.1 + 1 else 0) =
              ((Finset.univ.erase pB).erase pA).sum
              (fun p => if vk ⟨base + p.1, by have := p.2; omega⟩ then p.1 + 1 else 0) :=
            Finset.sum_congr rfl fun p hp => by
              have hp2 := p.2
              have hpA : p.1 ≠ d * V + u := fun h => (Finset.mem_erase.mp hp).1 (Fin.ext h)
              have hpB : p.1 ≠ (d + 1) * V + w := fun h =>
                (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1 (Fin.ext h)
              rw [hOth ⟨base + p.1, by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
          have hfinA : (⟨base + pA.1, by omega⟩ : Fin totalW) = ⟨base + d * V + u, by omega⟩ :=
            Fin.ext (by dsimp [pA]; omega)
          have hfinB : (⟨base + pB.1, by omega⟩ : Fin totalW) = ⟨base + (d + 1) * V + w, by omega⟩ :=
            Fin.ext (by dsimp [pB]; omega)
          have hpA_lt_pB : pA.1 < pB.1 := by dsimp [pA, pB]; rw [Nat.add_mul, Nat.one_mul]; omega
          have hAB_ge : (if vnext ⟨base + pA.1, by omega⟩ then pA.1 + 1 else 0) +
              (if vnext ⟨base + pB.1, by omega⟩ then pB.1 + 1 else 0) ≥
              (if vk ⟨base + pA.1, by omega⟩ then pA.1 + 1 else 0) +
              (if vk ⟨base + pB.1, by omega⟩ then pB.1 + 1 else 0) := by
            rw [hfinA, hfinB, hAeq, hBeq]; cases eBit k <;> cases vk ⟨base + d * V + u, by omega⟩ <;>
              cases vk ⟨base + (d + 1) * V + w, by omega⟩ <;> (simp; try omega)
          have hPsiGe : dagPsi totalW base N hbd vk ≤ dagPsi totalW base N hbd vnext := by
            dsimp only [dagPsi]; rw [hsumEq, hsumEq, hrestEq]; omega
          rw [hcat]; refine ⟨fun p hp => ?_, Nat.le_trans hprev.2.1 hPsiGe,
            ⟨fun r' hr1 hr2 => by
                rw [hOth ⟨r', by omega⟩ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                exact hprev.2.2.1.1 r' hr1 hr2,
             fun r' hr1 hr2 idx hidx hguard => by
                have := hpairM hr2 hidx
                have hneG : r' * E + idx ≠ g := by
                  intro heq; by_cases hrr : r' = r
                  · have := hguard hrr; subst hrr; omega
                  · have h1 : (r + 1) * E ≤ r' * E := Nat.mul_le_mul_right E (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at h1; omega
                have hprevE := hprev.2.2.1.2 r' hr1 hr2 idx hidx (fun hrr => Nat.le_of_succ_le (hguard hrr))
                exact ⟨by rw [hOth _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                          exact hprevE.1,
                       by rw [hOth _ (by dsimp; omega) (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)]
                          exact hprevE.2⟩⟩,
            fun hEq => ?_⟩
          · have hp2 := p.2; by_cases hpA : p.1 = d * V + u
            · have hf : (⟨base + p.1, by omega⟩ : Fin totalW) = ⟨base + d * V + u, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hf, hAeq] at hp
              have hvkA : vk ⟨base + d * V + u, by omega⟩ = true := by
                cases hs' : eBit k <;> cases ha' : vk ⟨base + d * V + u, by omega⟩ <;> simp [hs', ha'] at hp ⊢
              exact hprev.1 p (by rwa [hf])
            · by_cases hpB : p.1 = (d + 1) * V + w
              · have hf : (⟨base + p.1, by omega⟩ : Fin totalW) = ⟨base + (d + 1) * V + w, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [hf, hBeq] at hp; by_cases hvkB : vk ⟨base + (d + 1) * V + w, by omega⟩ = true
                · exact hprev.1 p (by rwa [hf])
                · have hboth : eBit k = true ∧ vk ⟨base + d * V + u, by omega⟩ = true := by
                    cases hs' : eBit k <;> cases ha' : vk ⟨base + d * V + u, by omega⟩ <;>
                      cases hb' : vk ⟨base + (d + 1) * V + w, by omega⟩ <;> simp [hs', ha', hb'] at hp hvkB ⊢
                  have hreachA := hprev.1 pA (by rw [hfinA]; exact hboth.2); dsimp only [pA] at hreachA
                  rw [Nat.mul_comm d V, Nat.mul_add_div hV, Nat.div_eq_of_lt hu, Nat.add_zero,
                      Nat.mul_add_mod, Nat.mod_eq_of_lt hu] at hreachA
                  rw [hpB, Nat.mul_comm (d + 1) V, Nat.mul_add_div hV, Nat.div_eq_of_lt hw, Nat.add_zero,
                      Nat.mul_add_mod, Nat.mod_eq_of_lt hw]
                  change (if u = w then true else edge u w) = true ∧ _ at hboth; by_cases huw : u = w
                  · rw [huw] at hreachA; exact Or.inl hreachA
                  · simp only [huw, ↓reduceIte] at hboth; exact Or.inr ⟨u, hu, hreachA, hboth.1⟩
              · rw [hOth ⟨base + p.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                    (by dsimp; omega) (by dsimp; omega)] at hp
                exact hprev.1 p hp
          · have hEq1 : dagPsi totalW base N hbd vnext = dagPsi totalW base N hbd vk := by have := hprev.2.1; omega
            have hEq2 : dagPsi totalW base N hbd vk = dagPsi totalW base N hbd v0 := by have := hprev.2.1; omega
            have hAB_eq : (if vnext ⟨base + pA.1, by omega⟩ then pA.1 + 1 else 0) +
                (if vnext ⟨base + pB.1, by omega⟩ then pB.1 + 1 else 0) =
                (if vk ⟨base + pA.1, by omega⟩ then pA.1 + 1 else 0) +
                (if vk ⟨base + pB.1, by omega⟩ then pB.1 + 1 else 0) := by
              dsimp only [dagPsi] at hEq1; rw [hsumEq, hsumEq, hrestEq] at hEq1; omega
            have hsame : ∀ q : Fin N, vnext ⟨base + q.1, by have := q.2; omega⟩ =
                vk ⟨base + q.1, by have := q.2; omega⟩ := fun q => by
              have hq2 := q.2; rw [hfinA, hfinB, hAeq, hBeq] at hAB_eq; by_cases hqA : q = pA
              · subst hqA; rw [hfinA, hAeq]; cases hs' : eBit k <;> cases ha' : vk ⟨base + d * V + u, by omega⟩ <;>
                  cases hb' : vk ⟨base + (d + 1) * V + w, by omega⟩ <;> (simp [hs', ha', hb'] at hAB_eq ⊢; try omega)
              · by_cases hqB : q = pB
                · subst hqB; rw [hfinB, hBeq]; cases hs' : eBit k <;> cases ha' : vk ⟨base + d * V + u, by omega⟩ <;>
                    cases hb' : vk ⟨base + (d + 1) * V + w, by omega⟩ <;> (simp [hs', ha', hb'] at hAB_eq ⊢; try omega)
                · have hqA' : q.1 ≠ d * V + u := fun h => hqA (Fin.ext h)
                  have hqB' : q.1 ≠ (d + 1) * V + w := fun h => hqB (Fin.ext h)
                  exact hOth ⟨base + q.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                    (by dsimp; omega) (by dsimp; omega)
            have hprevFix := hprev.2.2.2 hEq2
            refine ⟨by rw [hsame ⟨src, hsrcN⟩]; exact hprevFix.1, fun idx hidx hedge hvA => ?_⟩
            by_cases hlt : idx < k
            · have hd' : idx / (V * V) < V := hidxD (Nat.lt_of_lt_of_le (Nat.lt_trans hlt (Nat.lt_succ_self k)) hk)
              have hA' := hpairN (Nat.le_of_lt hd') (Nat.mod_lt (idx / V) hV)
              have hB' := hpairN hd' (Nat.mod_lt idx hV); rw [hsame ⟨idx / (V * V) * V + (idx / V) % V, hA'⟩] at hvA
              rw [hsame ⟨(idx / (V * V) + 1) * V + idx % V, hB'⟩]; exact hprevFix.2 idx hlt hedge hvA
            · have hik : idx = k := by omega
              have hfa : (⟨base + (idx / (V * V) * V + (idx / V) % V), Nat.lt_of_lt_of_le (Nat.add_lt_add_left
                  (hpairN (Nat.le_of_lt (hidxD (Nat.lt_of_lt_of_le hidx hk)))
                    (Nat.mod_lt (idx / V) hV)) base) hbd⟩ : Fin totalW) =
                  ⟨base + pA.1, by omega⟩ := Fin.ext (by dsimp [pA]; rw [hik])
              have hfb : (⟨base + ((idx / (V * V) + 1) * V + idx % V), Nat.lt_of_lt_of_le (Nat.add_lt_add_left
                  (hpairN (hidxD (Nat.lt_of_lt_of_le hidx hk)) (Nat.mod_lt idx hV)) base) hbd⟩ : Fin totalW) =
                  ⟨base + pB.1, by omega⟩ := Fin.ext (by dsimp [pB]; rw [hik])
              rw [hfa, hsame pA, hfinA] at hvA; rw [hfb, hsame pB, hfinB]
              have hs1 : eBit k = true := by
                dsimp only [eBit]; rw [hik] at hedge
                rcases hedge with h | h <;> simp [h]
              rw [hfinA, hfinB, hAeq, hBeq, hs1, hvA] at hAB_eq; cases hb' : vk ⟨base + (d + 1) * V + w, by omega⟩
              · simp [hb'] at hAB_eq; omega
              · rfl
    have hE := hedgeLoop E (le_refl E); refine ⟨hE.1, Nat.le_trans hPsi0 hE.2.1, hE.2.2.1.1,
      ⟨fun r' hr1 hr2 => hE.2.2.1.1 r' (by omega) hr2,
       fun r' hr1 hr2 idx hidx _ => hE.2.2.1.2 r' (by omega) hr2 idx hidx (fun h => by omega)⟩,
      fun hEq => ?_⟩
    have hpassEq : CompNet.eval (passNet r) v =
        CompNet.eval ((List.range E).flatMap fun idx =>
          let d := idx / (V * V); let u := (idx / V) % V; let w := idx % V; let g := r * E + idx
          condCompNet totalW (P + g) (base + d * V + u) (base + (d + 1) * V + w) (base + N + g)) v0 := rfl
    have hfix := hE.2.2.2 (Nat.le_antisymm (by rw [← hpassEq, hEq]; exact hPsi0) hE.2.1)
    intro d hd; induction d with
    | zero => intro c hc hgr; rcases hgr with ⟨_, rfl⟩; simpa [hpassEq] using hfix.1
    | succ d ih =>
        intro c hc hgr; have hdlt : d < V := by omega
        have hstepIdx : ∀ u < V, (u = c ∨ edge u c = true) → GraphReachIn edge V d src u →
            CompNet.eval (passNet r) v ⟨base + ((d + 1) * V + c),
              Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hpairN hdlt hc) base) hbd⟩ = true := fun u hu hrel hru => by
          let idx := (d * V + u) * V + c
          have hidx_lt : idx < E := by
            have hm : (d + 1) * V ≤ V * V := Nat.mul_le_mul_right V hdlt; rw [Nat.add_mul, Nat.one_mul] at hm
            have h2 : (d * V + u + 1) * V ≤ V * V * V := Nat.mul_le_mul_right V (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h2; dsimp [idx]; omega
          have hdiv1 : idx / (V * V) = d := by
            have hm : (u + 1) * V ≤ V * V := Nat.mul_le_mul_right V hu; rw [Nat.add_mul, Nat.one_mul] at hm
            rw [show idx = d * (V * V) + (u * V + c) by dsimp [idx]; ring, Nat.mul_comm d,
                Nat.mul_add_div (Nat.mul_pos hV hV), Nat.div_eq_of_lt (by omega), Nat.add_zero]
          have hdiv2 : (idx / V) % V = u := by
            rw [show idx = (d * V + u) * V + c from rfl, Nat.mul_comm (d * V + u), Nat.mul_add_div hV,
                Nat.div_eq_of_lt hc, Nat.add_zero, Nat.mul_comm d, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]
          have hmod3 : idx % V = c := by
            rw [show idx = (d * V + u) * V + c from rfl, Nat.mul_comm (d * V + u),
                Nat.mul_add_mod, Nat.mod_eq_of_lt hc]
          have hf := hfix.2 idx hidx_lt; simp only [hdiv1, hdiv2, hmod3] at hf
          exact hf hrel (ih (Nat.le_of_lt hdlt) u hu hru)
        rcases hgr with hstay | ⟨u, hu, hru, hedge⟩ <;> [exact hstepIdx c hc (Or.inl rfl) hstay;
          exact hstepIdx u hu (Or.inr hedge) hru]
  have hpasses : ∀ k ≤ P,
      let vk := CompNet.eval ((List.range k).flatMap passNet) vInit
      Sound vk ∧ (∀ (r' : Nat), r' ≥ k → ∀ (hr' : r' < P), vk ⟨r', by omega⟩ = true) ∧ AncOK k 0 vk ∧
      (k ≤ dagPsi totalW base N hbd vk ∨
        ∀ (d : Nat) (hd : d ≤ V) (c : Nat) (hc : c < V), GraphReachIn edge V d src c →
          vk ⟨base + (d * V + c), by have := hpairN hd hc; omega⟩ = true) := by
    intro k hk; induction k with
    | zero =>
        refine ⟨(fun p hp => by
            rw [List.range_zero, List.flatMap_nil] at hp; dsimp only [CompNet.eval, List.foldl_nil] at hp
            rw [hvInit_base p] at hp; cases hp),
          (fun r' _ hr2 => hvInit_r r' hr2),
          ⟨(fun r' _ hr2 => hvInit_r r' hr2), (fun r' _ hr2 idx hidx _ => hvInit_e r' hr2 idx hidx)⟩,
          Or.inl (Nat.zero_le _)⟩
    | succ k ih =>
        have hp := ih (Nat.le_of_succ_le hk)
        have hstep := hpassStep k (by omega) _ hp.1 (hp.2.1 k (le_refl k) (by omega)) hp.2.2.1
        have hcat : CompNet.eval ((List.range (k + 1)).flatMap passNet) vInit =
            CompNet.eval (passNet k) (CompNet.eval ((List.range k).flatMap passNet) vInit) := by
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, compNet_eval_append]
        rw [hcat]; refine ⟨hstep.1, hstep.2.2.1, hstep.2.2.2.1, ?_⟩
        set vk := CompNet.eval ((List.range k).flatMap passNet) vInit
        by_cases hEq : dagPsi totalW base N hbd (CompNet.eval (passNet k) vk) = dagPsi totalW base N hbd vk
        · exact Or.inr (hstep.2.2.2.2 hEq)
        · rcases hp.2.2.2 with hge | hdone
          · exact Or.inl (by have := hstep.2.1; omega)
          · have hle_back : dagPsi totalW base N hbd (CompNet.eval (passNet k) vk) ≤
                dagPsi totalW base N hbd vk :=
              Finset.sum_le_sum fun p _ => by
                have hp2 := p.2; by_cases hv : CompNet.eval (passNet k) vk ⟨base + p.1, by omega⟩ = true
                · have hrp := hstep.1 p hv
                  have hd_le : p.1 / V ≤ V :=
                    Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact p.2))
                  have hkc := hdone (p.1 / V) hd_le (p.1 % V) (Nat.mod_lt _ hV) hrp
                  have hdm : p.1 / V * V + p.1 % V = p.1 := by rw [Nat.mul_comm]; exact Nat.div_add_mod p.1 V
                  have hf : (⟨base + (p.1 / V * V + p.1 % V), by
                      have := hpairN hd_le (Nat.mod_lt p.1 hV); omega⟩ : Fin totalW) =
                      ⟨base + p.1, by omega⟩ := Fin.ext (by dsimp only; rw [hdm])
                  rw [hf] at hkc; simp only [hv, hkc, ↓reduceIte]; exact le_refl _
                · simp only [hv]; exact Nat.zero_le _
            exact absurd (Nat.le_antisymm hle_back hstep.2.1) hEq
  have hfin := hpasses P (le_refl P)
  have hcomp : ∀ (d : Nat) (hd : d ≤ V) (c : Nat) (hc : c < V), GraphReachIn edge V d src c →
      CompNet.eval ((List.range P).flatMap passNet) vInit
        ⟨base + (d * V + c), by have := hpairN hd hc; omega⟩ = true := by
    rcases hfin.2.2.2 with hge | hdone
    · exfalso; have hle := dagPsi_le totalW base N hbd (CompNet.eval ((List.range P).flatMap passNet) vInit); omega
    · exact hdone
  intro d hd c hc; have hidx_lt : d * V + c < (dagReachCircuit n V src edgeInit).outLen := hpairN hd hc
  rw [MultiCompCircuit.eval_lookup (dagReachCircuit n V src edgeInit) x hidx_lt]
  change CompNet.eval ((List.range P).flatMap passNet) vInit
    ⟨base + (d * V + c), by have := hpairN hd hc; omega⟩ = true ↔ _
  constructor
  · intro hv; have hs := hfin.1 ⟨d * V + c, hidx_lt⟩ hv; dsimp only at hs
    rwa [Nat.mul_comm d V, Nat.mul_add_div hV, Nat.div_eq_of_lt hc, Nat.add_zero,
         Nat.mul_add_mod, Nat.mod_eq_of_lt hc] at hs
  · exact hcomp d hd c hc

/-- Single-output comparator circuit deciding `nlAcceptsFrom M x src` on words of length `n`. -/
def nlAcceptCircuit (M : NLMachine) (n src : Nat) : CompCircuit :=
  let V := M.configCount n; let B := lsRegBound M.spaceExp n
  let R := dagReachCircuit n V src (nlStepWireInit M.prog M.numRegs B n)
  let pick (c : Nat) : CompCircuit :=
    if h : V * V + c < R.outLen then
      { numWires := R.numWires, varCount := n, inits := R.inits, net := R.net, outWire := R.outWires ⟨V * V + c, h⟩ }
    else constCompCircuit n false
  foldCompCircuit true n (((List.range V).filter (fun c => M.isAcceptCfg n c)).map pick)

/-- Exact well-formedness, polynomial size, and semantic correctness of `nlAcceptCircuit`. -/
theorem nlAcceptCircuit_spec (M : NLMachine) (hM : M.WellFormed) (n src : Nat) :
    let P0 := M.prog.length + 2; let k := M.spaceExp * M.numRegs
    (nlAcceptCircuit M n src).WellFormed ∧ (nlAcceptCircuit M n src).varCount = n ∧
    (nlAcceptCircuit M n src).numWires ≤ 100 * P0 ^ 8 * (n + 2) ^ (8 * k + 1) ∧
    (nlAcceptCircuit M n src).net.length ≤ 100 * P0 ^ 8 * (n + 2) ^ (8 * k + 1) ∧
    (src < M.configCount n → ∀ x : Word, x.length = n →
      ((nlAcceptCircuit M n src).eval x = true ↔ nlAcceptsFrom M x src)) := by
  intro P0 k; set V := M.configCount n; set B := lsRegBound M.spaceExp n
  have hVpos : 0 < V := Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _))
  set R := dagReachCircuit n V src (nlStepWireInit M.prog M.numRegs B n)
  have hRwf : R.WellFormed ∧ R.varCount = n := by
    refine ⟨⟨by dsimp only [R, dagReachCircuit]
                exact Nat.add_pos_left (Nat.add_pos_left (Nat.add_pos_left (Nat.succ_pos _) _) _) _,
            fun w => ?_⟩, rfl⟩
    dsimp only [R, dagReachCircuit]; split_ifs <;> first
      | rfl
      | exact (nlStepWireInit_spec _ _ _ _ _ _).1
      | (rw [WireInit.valid_negate]; exact (nlStepWireInit_spec _ _ _ _ _ _).1)
  have hVN : (V + 1) * V ≤ 2 * V ^ 2 := by rw [Nat.add_mul, Nat.one_mul, Nat.pow_two]; nlinarith
  have hRW : R.numWires ≤ 20 * V ^ 7 := by
    dsimp only [R, dagReachCircuit]
    have hN2 : ((V + 1) * V) * ((V + 1) * V) ≤ 4 * V ^ 4 := by have := Nat.mul_le_mul hVN hVN; nlinarith
    have hM' : (((V + 1) * V) * ((V + 1) * V) + 1) * (V * V * V) ≤ 5 * V ^ 7 := by
      have : 1 ≤ V ^ 4 := Nat.pow_pos hVpos
      calc _ ≤ (5 * V ^ 4) * (V * V * V) := Nat.mul_le_mul_right _ (by omega)
        _ = 5 * V ^ 7 := by ring
    have : V ^ 4 ≤ V ^ 7 := Nat.pow_le_pow_right hVpos (by decide)
    have : V ^ 2 ≤ V ^ 7 := Nat.pow_le_pow_right hVpos (by decide); have : 1 ≤ V ^ 7 := Nat.pow_pos hVpos; omega
  have hRD : R.net.length ≤ 30 * V ^ 7 := by
    dsimp only [R, dagReachCircuit]; set N := (V + 1) * V; set P := N * N + 1; set E := V * V * V
    refine Nat.le_trans (cc_length_flatMap_le (List.range P) _ (1 + 5 * E) fun r _ => ?_) ?_
    · dsimp only [List.length_cons]
      have h1 := cc_length_flatMap_le (List.range E) (fun idx =>
        condCompNet (P + P * E + N + P * E) (P + (r * E + idx))
          (P + P * E + idx / (V * V) * V + idx / V % V)
          (P + P * E + (idx / (V * V) + 1) * V + idx % V)
          (P + P * E + N + (r * E + idx))) 5 (fun _ _ => le_refl 5)
      rw [List.length_range] at h1; omega
    · rw [List.length_range]
      have hP : P ≤ 5 * V ^ 4 := by
        have := Nat.mul_le_mul hVN hVN; have : 1 ≤ V ^ 4 := Nat.pow_pos hVpos; dsimp [P, N]; nlinarith
      have hE : 1 + 5 * E ≤ 6 * V ^ 3 := by have : 1 ≤ V ^ 3 := Nat.pow_pos hVpos; dsimp [E]; nlinarith
      calc P * (1 + 5 * E) ≤ (5 * V ^ 4) * (6 * V ^ 3) := Nat.mul_le_mul hP hE
        _ = 30 * V ^ 7 := by ring
  let pick (c : Nat) : CompCircuit :=
    if h : V * V + c < R.outLen then
      { numWires := R.numWires, varCount := n, inits := R.inits, net := R.net, outWire := R.outWires ⟨V * V + c, h⟩ }
    else constCompCircuit n false
  have hfb := foldCompCircuit_uniform_bounds true n (20 * V ^ 7) (30 * V ^ 7)
    (((List.range V).filter (fun c => M.isAcceptCfg n c)).map pick)
    (fun d hd => by
      simp only [List.mem_map] at hd; rcases hd with ⟨c, _, rfl⟩
      dsimp only [pick]; split_ifs
      · exact ⟨⟨hRwf.1.1, hRwf.1.2⟩, rfl⟩
      · exact ⟨⟨Nat.zero_lt_one, fun _ => rfl⟩, rfl⟩)
    (fun d hd => by
      simp only [List.mem_map] at hd; rcases hd with ⟨c, _, rfl⟩
      dsimp only [pick]; split_ifs
      · exact hRW
      · exact Nat.le_trans (Nat.one_le_pow 7 V hVpos) (by omega))
    (fun d hd => by
      simp only [List.mem_map] at hd; rcases hd with ⟨c, _, rfl⟩
      by_cases h : V * V + c < R.outLen
      · have hpeq : pick c = {
            varCount := n, numWires := R.numWires, inits := R.inits, net := R.net,
            outWire := R.outWires ⟨V * V + c, h⟩ } := by simp only [pick, h, ↓reduceDIte]
        rw [hpeq]; exact hRD
      · have hpeq : pick c = constCompCircuit n false := by simp only [pick, h, ↓reduceDIte]
        rw [hpeq]; exact Nat.zero_le _)
  have hflen : ((List.range V).filter (fun c => M.isAcceptCfg n c)).length ≤ V :=
    Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hV_poly : V ≤ P0 * (n + 2) ^ k := by
    dsimp only [V, NLMachine.configCount, lsConfigCount, lsRegBound, P0, k]
    rw [Nat.pow_mul]; exact Nat.mul_le_mul (by omega) (le_refl _)
  have hV8 : V ^ 8 ≤ P0 ^ 8 * (n + 2) ^ (8 * k + 1) := by
    have h1 : V ^ 8 ≤ P0 ^ 8 * (n + 2) ^ (8 * k) := by
      calc V ^ 8 ≤ (P0 * (n + 2) ^ k) ^ 8 := Nat.pow_le_pow_left hV_poly 8
        _ = P0 ^ 8 * (n + 2) ^ (8 * k) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm k 8]
    exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have h1_8 : 1 ≤ P0 ^ 8 * (n + 2) ^ (8 * k + 1) := Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  refine ⟨hfb.1, hfb.2.1, ?_, ?_, fun hsrc x hx => ?_⟩
  · have h1 : (nlAcceptCircuit M n src).numWires ≤ 1 + V * (20 * V ^ 7) :=
      Nat.le_trans hfb.2.2.1 (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by rw [List.length_map]; exact hflen)) 1)
    have h2 : V * (20 * V ^ 7) = 20 * V ^ 8 := by ring
    have h3 : 20 * V ^ 8 ≤ 20 * (P0 ^ 8 * (n + 2) ^ (8 * k + 1)) := Nat.mul_le_mul_left 20 hV8
    have h4 : 100 * P0 ^ 8 * (n + 2) ^ (8 * k + 1) = 100 * (P0 ^ 8 * (n + 2) ^ (8 * k + 1)) := (by ring); omega
  · have h1 : (nlAcceptCircuit M n src).net.length ≤ V * (30 * V ^ 7 + 1) :=
      Nat.le_trans hfb.2.2.2 (Nat.mul_le_mul_right _ (by rw [List.length_map]; exact hflen))
    have h2 : V * (30 * V ^ 7 + 1) ≤ 31 * V ^ 8 := by
      have : V ≤ V ^ 8 := Nat.le_self_pow (by decide) V; have hre : V * (30 * V ^ 7 + 1) = 30 * V ^ 8 + V := by ring
      omega
    have h3 : 31 * V ^ 8 ≤ 31 * (P0 ^ 8 * (n + 2) ^ (8 * k + 1)) := Nat.mul_le_mul_left 31 hV8
    have h4 : 100 * P0 ^ 8 * (n + 2) ^ (8 * k + 1) = 100 * (P0 ^ 8 * (n + 2) ^ (8 * k + 1)) := (by ring); omega
  · subst hx; dsimp only [nlAcceptCircuit]; rw [foldCompCircuit_eval]
    simp only [↓reduceIte, List.any_map, Function.comp_def, List.any_eq_true, List.mem_filter,
      List.mem_range, nlAcceptsFrom]
    have hedgeEq : (fun u v => (nlStepWireInit M.prog M.numRegs B x.length u v).eval x) =
        nlStep M.prog M.numRegs B x := by
      funext u v; exact (nlStepWireInit_spec _ _ _ _ _ _).2 x rfl
    constructor
    · rintro ⟨c, ⟨hc, hacc⟩, hpick⟩
      have hlt : V * V + c < R.outLen := by dsimp [R, dagReachCircuit]; rw [Nat.add_mul, Nat.one_mul]; omega
      rw [dite_eq_left_of_eq_true (eq_true hlt)] at hpick
      have hlu : OracleCircuit.lookup (R.eval x) (V * V + c) = true := by
        rw [MultiCompCircuit.eval_lookup _ x hlt]; exact hpick
      have hgr := (dagReachCircuit_eval x.length V src hVpos hsrc _ x V (le_refl V) c hc).mp hlu
      rw [hedgeEq] at hgr; exact ⟨c, hc, hgr, hacc⟩
    · rintro ⟨c, hc, hgr, hacc⟩
      have hlt : V * V + c < R.outLen := by dsimp [R, dagReachCircuit]; rw [Nat.add_mul, Nat.one_mul]; omega
      refine ⟨c, ⟨hc, hacc⟩, ?_⟩; rw [dite_eq_left_of_eq_true (eq_true hlt)]
      dsimp only [NLReachIn] at hgr; rw [← hedgeEq] at hgr
      have hlu := (dagReachCircuit_eval x.length V src hVpos hsrc _ x V (le_refl V) c hc).mpr hgr
      rwa [MultiCompCircuit.eval_lookup _ x hlt] at hlu

/-- **`NL ⊆ InCCCircuit` (`Subramanian '94`):** every `O(log n)`-space nondeterministic machine
compiles into a polynomial-size fanout-1 comparator circuit family. -/
theorem inNL_subset_inCCCircuit {L : Word → Bool} (hL : InNL L) : InCCCircuit L := by
  obtain ⟨M, hM, hAcc⟩ := hL; refine ⟨100 * (M.prog.length + 2) ^ 8, 8 * (M.spaceExp * M.numRegs) + 1,
    fun n => nlAcceptCircuit M n 0, fun n => ?_, fun x => ?_⟩
  · have hs := nlAcceptCircuit_spec M hM n 0; exact ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.1⟩
  · have hVpos : 0 < M.configCount x.length := Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _))
    exact Bool.eq_iff_iff.mpr (((nlAcceptCircuit_spec M hM x.length 0).2.2.2.2 hVpos x rfl).trans (hAcc x).symm)

/-- **Subramanian's Inclusion (`NL ⊆ CC`):** every nondeterministic logspace language belongs to uniform `CC`. -/
theorem inNL_subset_inCC {L : Word → Bool} (hL : InNL L) : InCC L :=
  ⟨inNL_subset_inCCCircuit hL, inNC2_subset_inBM_P L (inNL_subset_inNC2 L hL)⟩

/-- **Deterministic Logspace Inclusion (`L ⊆ CC`):** every deterministic logspace language belongs to uniform `CC`. -/
theorem inL_subset_inCC {L : Word → Bool} (hL : InL L) : InCC L := inNL_subset_inCC (inL_subset_inNL_via_vl L hL)

/-- **Logspace Witnessable Functions in `FCC` (`FL ⊆ InFCCCircuit`):** every logspace-witnessable
string function belongs to `InFCCCircuit`. -/
theorem logspace_witnessable_inFCCCircuit {f : Word → Word} {lenFn : Nat → Nat}
    (hf : LogSpaceWitnessable f lenFn) : InFCCCircuit f := by
  obtain ⟨hlen, M, hM, hregs, hlenB, hbit⟩ := hf; have hMnl : M.toNLMachine.WellFormed := LSMachine.toNLMachine_wf hM
  let P0 := M.toNLMachine.prog.length + 2; let k := M.toNLMachine.spaceExp * M.toNLMachine.numRegs
  refine ⟨100 * P0 ^ 8 + 2, 8 * k + M.spaceExp + 1,
    fun n => bundleCompCircuits n ((List.range (lenFn n)).map fun i => nlAcceptCircuit M.toNLMachine n i),
    fun n => ?_, fun x => ?_⟩
  · let cs := (List.range (lenFn n)).map fun i => nlAcceptCircuit M.toNLMachine n i
    have hb := bundleCompCircuits_spec n [] cs (fun c hc => by
        simp only [cs, List.mem_map] at hc; rcases hc with ⟨i, _, rfl⟩
        have hs := nlAcceptCircuit_spec M.toNLMachine hMnl n i; exact ⟨hs.1, hs.2.1⟩)
    have hsumW := cc_sum_map_le cs (fun c : CompCircuit => c.numWires)
      (100 * P0 ^ 8 * (n + 2) ^ (8 * k + 1)) (fun c hc => by
        simp only [cs, List.mem_map] at hc; rcases hc with ⟨i, _, rfl⟩
        exact (nlAcceptCircuit_spec M.toNLMachine hMnl n i).2.2.1)
    have hsumD := cc_sum_map_le cs (fun c : CompCircuit => c.net.length)
      (100 * P0 ^ 8 * (n + 2) ^ (8 * k + 1)) (fun c hc => by
        simp only [cs, List.mem_map] at hc; rcases hc with ⟨i, _, rfl⟩
        exact (nlAcceptCircuit_spec M.toNLMachine hMnl n i).2.2.2.1)
    have hpowExp : (n + 2) ^ M.spaceExp * (n + 2) ^ (8 * k + 1) =
        (n + 2) ^ (8 * k + M.spaceExp + 1) := by rw [← Nat.pow_add]; congr 1; omega
    have h1p : 1 ≤ (n + 2) ^ (8 * k + M.spaceExp + 1) := Nat.pow_pos (by omega)
    have hlenp : lenFn n ≤ (n + 2) ^ (8 * k + M.spaceExp + 1) :=
      Nat.le_trans (hlenB n) (Nat.pow_le_pow_right (by omega) (by omega))
    have hprod : lenFn n * (100 * P0 ^ 8 * (n + 2) ^ (8 * k + 1)) ≤
        100 * P0 ^ 8 * (n + 2) ^ (8 * k + M.spaceExp + 1) := by
      calc lenFn n * (100 * P0 ^ 8 * (n + 2) ^ (8 * k + 1))
          ≤ (n + 2) ^ M.spaceExp * (100 * P0 ^ 8 * (n + 2) ^ (8 * k + 1)) := Nat.mul_le_mul_right _ (hlenB n)
        _ = 100 * P0 ^ 8 * ((n + 2) ^ M.spaceExp * (n + 2) ^ (8 * k + 1)) := by ring
        _ = 100 * P0 ^ 8 * (n + 2) ^ (8 * k + M.spaceExp + 1) := by rw [hpowExp]
    have hre : (100 * P0 ^ 8 + 2) * (n + 2) ^ (8 * k + M.spaceExp + 1) =
        100 * P0 ^ 8 * (n + 2) ^ (8 * k + M.spaceExp + 1) + 2 * (n + 2) ^ (8 * k + M.spaceExp + 1) := by ring
    refine ⟨hb.1, hb.2.1, ?_, ?_, ?_⟩
    · rw [hb.2.2.2.1]; rw [List.length_map, List.length_range] at hsumW; omega
    · rw [hb.2.2.2.2.1]; rw [List.length_map, List.length_range] at hsumD; omega
    · rw [hb.2.2.1, List.length_map, List.length_range]
      exact Nat.le_trans hlenp (Nat.le_mul_of_pos_left _ (by omega))
  · have hb := bundleCompCircuits_spec x.length x
      ((List.range (lenFn x.length)).map fun i => nlAcceptCircuit M.toNLMachine x.length i) (fun c hc => by
        simp only [List.mem_map] at hc; rcases hc with ⟨i, _, rfl⟩
        have hs := nlAcceptCircuit_spec M.toNLMachine hMnl x.length i; exact ⟨hs.1, hs.2.1⟩)
    rw [hb.2.2.2.2.2, List.map_map]; apply List.ext_getElem
    · rw [List.length_map, List.length_range, hlen x]
    · intro i hi1 hi2; rw [List.length_map, List.length_range] at hi1
      rw [List.getElem_map, List.getElem_range]; dsimp only [Function.comp_def]
      have hVeq : M.toNLMachine.configCount x.length = M.configCount x.length := by
        simp [LSMachine.toNLMachine, NLMachine.configCount, LSMachine.configCount, lsConfigCount]
      have hiM : i < M.configCount x.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hi1 (hlenB x.length))
        (by simpa [LSMachine.configCount, lsConfigCount] using
              Nat.mul_le_mul hM.1 (Nat.le_self_pow (by omega) (lsRegBound M.spaceExp x.length)))
      have hiV : i < M.toNLMachine.configCount x.length := by rwa [hVeq]
      have heval_i := (nlAcceptCircuit_spec M.toNLMachine hMnl x.length i).2.2.2.2 hiV x rfl
      have hrun := hbit x i hi1
      have hnl_eq : nlAcceptsFrom M.toNLMachine x i ↔ OracleCircuit.lookup (f x) i = true := by
        rw [← lsHaltsWithFrom_iff_nlAcceptsFrom M hM x hiM]
        refine ⟨fun ht => ?_, fun ht => by rwa [ht] at hrun⟩
        cases hb' : OracleCircuit.lookup (f x) i; swap; · rfl
        rw [hb'] at hrun; dsimp only [lsHaltsWithFrom, lsIsHaltWith] at ht hrun
        cases hget : M.prog[pcOf (lsRegBound M.spaceExp x.length) M.numRegs
            (lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp x.length) x i (M.configCount x.length))]? with
        | none => rw [hget] at ht; cases ht
        | some ins => rw [hget] at ht hrun; cases ins with | halt b => cases b; (cases ht); (cases hrun) | _ => cases ht
      let fx := f x
      have hfx : OracleCircuit.lookup fx i = fx[i]'hi2 := by
        dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_getElem hi2]; rfl
      rw [← hfx]; exact Bool.eq_iff_iff.mpr (heval_i.trans hnl_eq)

/-- **Logspace Many-One Closure of `CC` (Circuit Level):** composing any `InCCCircuit` language
with a `LogSpaceWitnessable` reduction stays in `InCCCircuit`. -/
theorem logspace_many_one_closed_inCCCircuit {L : Word → Bool} {f : Word → Word} {lenFn : Nat → Nat}
    (hL : InCCCircuit L) (hf : LogSpaceWitnessable f lenFn) :
    InCCCircuit (fun x => L (f x)) :=
  inCCCircuit_comp_fcc hL (logspace_witnessable_inFCCCircuit hf)

/-! ## Section 6 & 7: `CC ⊆ P`, Open Frontier Guards, & Module Synthesis -/

/-- **Upper Containment (`CC ⊆ P`):** every uniform `CC` language belongs to `InBM_P` (`P`). -/
theorem inCC_subset_inBM_P {L : Word → Bool} (hL : InCC L) : InBM_P L := hL.2

/-- **Open Frontier Guard 1 (`NL = CC`):** whether every uniform `CC` language belongs to `NL` remains open. -/
def OpenNL_eq_CC : Prop := ∀ L : Word → Bool, InCC L → InNL L
/-- **Open Frontier Guard 2 (`CC ⊆ NC`):** whether `CC` is contained in uniform `NC²` (`InNC2`) remains open. -/
def OpenCC_subset_NC : Prop := ∀ L : Word → Bool, InCC L → InNC2 L
/-- **Open Frontier Guard 3 (`CC = P`):** whether `CC` equals all of `P` (`InBM_P`) remains open. -/
def OpenCC_eq_P : Prop := ∀ L : Word → Bool, InBM_P L → InCC L

/-- **Module Synthesis (`ComparatorCircuitValueRobustnessCore`):**
bundles the core comparator circuit conservation/no-cloning laws, universal comparator circuit
exactness, `ccvWord ∈ InCCCircuit`, `FCC` composition closure, `AC⁰(CCV) = CC` robustness,
logspace many-one closure, and the unconditional containment chain `L ⊆ NL ⊆ CC ⊆ P`. -/
theorem cc_robustness_and_containment_synthesis :
    (∀ (n : Nat) (N : CompNet n) (v : Fin n → Bool), wireWeight (CompNet.eval N v) = wireWeight v) ∧
    InCCCircuit ccvWord ∧
    (∀ f g : Word → Word, InFCC f → InFCC g → InFCC (fun x => g (f x))) ∧
    (∀ L : Word → Bool, InAC0CCV L ↔ InCC L) ∧
    (∀ L : Word → Bool, InL L → InCC L) ∧
    (∀ L : Word → Bool, InNL L → InCC L) ∧
    (∀ L : Word → Bool, InCC L → InBM_P L) :=
  ⟨fun _ N v => compNet_wireWeight_eq N v, ccvWord_inCCCircuit, fun _ _ => inFCC_comp,
   inAC0CCV_iff_inCC, fun _ => inL_subset_inCC, fun _ => inNL_subset_inCC, fun _ => inCC_subset_inBM_P⟩

end PNP.ComparatorCircuitValueRobustnessCore
