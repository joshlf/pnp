/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import PNP.Williams14ACC0ThrToSymSymCore

/-!
# Williams (`2014`) Symmetric Rank `O(t³)`, Coppersmith Batch Evaluation, and `NEXP ⊄ ACC⁰ ◦ THR`

This module formalizes the symmetric-rank matrix decomposition, rectangular matrix-multiplication
evaluation, weak `AND`-closure `#SAT` verification, and lower-bound transfer theorems of Ryan
Williams, *New Algorithms and Lower Bounds for Circuits with Linear Threshold Gates*,
in *STOC '14*, pp. 654–663 (`doi:10.1145/2591796.2591858`):

1. **`O(t³)` Symmetric Rank Decomposition (`Section 1`):**
   - Formalizes `BoolMatrix`, `SymRankDecomp`, and inner-product evaluation (`boolMatMulSum`) over
     an input split `(n / 2, n - n / 2)`.
   - Proves **Williams Lemma 2.2 (`symSym_symRank_O_t_cubed`)**: any `SymSymCircuit n` with total
     wire count `t` (bottom fan-in `≤ B ≤ t` and `S ≤ t` bottom gates) decomposes into two
     `0/1` matrices of inner dimension `r = (B + 1)² · S ≤ (t + 1)³` whose integer inner product
     equals the exact firing count of the bottom symmetric layer, matching `C.evalWord`.

2. **Repaired Williams Eq. (3) Trilinear Identity & Coppersmith Batch Evaluation (`Section 2`):**
   - Proves the repaired Williams Appendix A trilinear form **`williams14_eq3_repaired_trilinear`**
     over any `[CommRing R]`, replacing the printed `(b_{21} - x b_{21}) c_{22}` error with
     `(a_{11} + x² a_{22})(b_{21} - x b_{12}) c_{12}`, plus an explicit counterexample
     `williams14_eq3_printed_typo_counterexample` refuting the printed typo.
   - Proves finite-matrix trace cycling invariance **`matTrace_mul_cycle`** (`tr(ABC) = tr(BCA)`),
     defines `CoppersmithRectMMModel` (`α = 43 / 250 = 0.172`), and builds exact `#SAT` and
     truth-table batch evaluation (`symSym_coppersmith_batch_eval`, `symSym_coppersmith_sharpSAT`).

3. **`Bit^ℓ_i` `#SAT` Speedup & `SymmetricRankCoppersmithCAPP` (`Section 3`):**
   - Formalizes prefix-variable restriction `restrictACC0Thr` and binary `#SAT` reconstruction across
     `Bit^ℓ_i` symmetric subcircuits (`acc0Thr_bitSlice_batch_exact`, Theorem 1.2).
   - Defines `SymmetricRankCoppersmithCAPP`, proves `acc0Thr_admits_symSymCAPP` without touching
     `SymPlusCircuit` at the `THR` level, connects to `NonTrivialSharpSAT`/`NonTrivialCAPP`/
     `FasterThanBruteForceSAT`, and contrasts `MAJ ∘ MAJ` (`symPlus_vs_symSym_wall_contrast`).

4. **Weak Closure Under `AND` & `NEXP ⊄ ACC⁰ ∘ THR` / `NQP ⊄ ACC⁰ ∘ THR` (`Section 4`):**
   - Formalizes `andOfSymSymFin` and `andOfACC0Thr`, proving `ACC⁰[m] ∘ THR` is weakly closed under
     `AND` (`acc0Thr_weaklyClosedUnderAND`).
   - Proves `#SAT` equivalence (`#SAT(G) = #SAT(H) = #SAT(G ∧ H)`), negation (`#SAT(G) + #SAT(H) = 2ⁿ`
     and `#SAT(G ∧ H) = 0`), and gate-by-gate witness soundness (`gateByGate_sharpSAT_sound`,
     Theorem 2.5), discharging `williams14_nexp_not_in_acc0_thr` (`WilliamsComplexitySystem`) and
     `mw18_nqp_not_in_acc0_thr_via_symSym` (`MW18AlgorithmicLBSystem`).
-/

set_option autoImplicit false

namespace PNP.Williams14SymmetricRankCoppersmithEval

open scoped BigOperators
open PNP.OracleCircuit
open PNP.WilliamsPolynomialMethod
open PNP.WilliamsACC0Bridge
open PNP.BeigelTarui
open PNP.EasyWitnessWilliamsBridge
open PNP.MW18EasyWitnessForNPAndNQPCore
open PNP.MW18NQPNotInACC0AndCircuitSATCore
open PNP.Williams14ACC0ThrToSymSymCore

/-- Binary input word (`List Bool`), aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-- Boolean bit vector of length `n` (`Fin n → Bool`). -/
abbrev BoolVec (n : Nat) := Fin n → Bool

/-! ## Section 1: Symmetric Rank Decomposition & Williams Lemma 2.2 (`O(t³)`) -/

section SymmetricRankLemma22

/-- Left half length `⌊n / 2⌋` for Williams Lemma 2.2 input partitioning. -/
def splitLeft (n : Nat) : Nat := n / 2

/-- Right half length `n - ⌊n / 2⌋` satisfying `splitLeft n + splitRight n = n`. -/
def splitRight (n : Nat) : Nat := n - n / 2

/-- Partition invariant `splitLeft n + splitRight n = n`. -/
theorem splitLeft_add_splitRight (n : Nat) : splitLeft n + splitRight n = n := by
  unfold splitLeft splitRight; omega

/-- Combines a left bit-vector `xL : BoolVec (splitLeft n)` and a right bit-vector
`xR : BoolVec (splitRight n)` into `BoolVec n`. -/
def combineHalves (n : Nat) (xL : BoolVec (splitLeft n)) (xR : BoolVec (splitRight n)) :
    BoolVec n := fun i =>
  if hi : i.val < splitLeft n then xL ⟨i.val, hi⟩
  else xR ⟨i.val - splitLeft n, by unfold splitLeft splitRight at *; omega⟩

private theorem maskToWord_append_wordToFinVec (n : Nat) (i k : Nat)
    (_hi : i < 2 ^ splitLeft n) (_hk : k < 2 ^ splitRight n) :
    wordToFinVec (n := n) (maskToWord (splitLeft n) i ++ maskToWord (splitRight n) k) =
      combineHalves n (wordToFinVec (n := splitLeft n) (maskToWord (splitLeft n) i))
        (wordToFinVec (n := splitRight n) (maskToWord (splitRight n) k)) := by
  funext j
  have hlenL : (maskToWord (splitLeft n) i).length = splitLeft n := maskToWord_length _ _
  unfold combineHalves wordToFinVec lookup
  by_cases hj : j.val < splitLeft n
  · simp only [hj, ↓reduceDIte]
    rw [List.getElem?_append_left (by rw [hlenL]; exact hj)]
  · simp only [hj, ↓reduceDIte]
    rw [List.getElem?_append_right (by rw [hlenL]; omega), hlenL]

/-- Left-half weighted sum of a `SymSubGate n` evaluated on `xL : BoolVec (splitLeft n)`. -/
def symGateLeftSum {n : Nat} (g : SymSubGate n) (xL : BoolVec (splitLeft n)) : Nat :=
  g.constOnes + ∑ p : Fin (splitLeft n),
    let i : Fin n := ⟨p.val, by unfold splitLeft; omega⟩
    (if xL p then g.posMult i else 0) + (if !(xL p) then g.negMult i else 0)

/-- Right-half weighted sum of a `SymSubGate n` evaluated on `xR : BoolVec (splitRight n)`. -/
def symGateRightSum {n : Nat} (g : SymSubGate n) (xR : BoolVec (splitRight n)) : Nat :=
  ∑ q : Fin (splitRight n),
    let i : Fin n := ⟨splitLeft n + q.val, by unfold splitLeft splitRight; omega⟩
    (if xR q then g.posMult i else 0) + (if !(xR q) then g.negMult i else 0)

/-- Split-sum identity: evaluating `g.evalSum` on `combineHalves n xL xR` equals
`symGateLeftSum g xL + symGateRightSum g xR`. -/
theorem symGate_evalSum_combineHalves {n : Nat} (g : SymSubGate n)
    (xL : BoolVec (splitLeft n)) (xR : BoolVec (splitRight n)) :
    g.evalSum (combineHalves n xL xR) = symGateLeftSum g xL + symGateRightSum g xR := by
  let e : Fin (splitLeft n) ⊕ Fin (splitRight n) ≃ Fin n :=
    { toFun := fun s => match s with
        | .inl p => ⟨p.val, by unfold splitLeft; omega⟩
        | .inr q => ⟨splitLeft n + q.val, by unfold splitLeft splitRight; omega⟩
      invFun := fun i =>
        if h : i.val < splitLeft n then .inl ⟨i.val, h⟩
        else .inr ⟨i.val - splitLeft n, by unfold splitLeft splitRight at *; omega⟩
      left_inv := fun s => by
        cases s with
        | inl p => simp [p.isLt]
        | inr q =>
            have hnot : ¬ (splitLeft n + q.val < splitLeft n) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      right_inv := fun i => by
        by_cases hi : i.val < splitLeft n
        · simp [hi]
        · simp only [hi, ↓reduceDIte]; ext; dsimp only; unfold splitLeft at *; omega }
  let term : Fin n → Nat := fun i =>
    (if combineHalves n xL xR i then g.posMult i else 0) +
    (if !(combineHalves n xL xR i) then g.negMult i else 0)
  have hsum : (∑ i : Fin n, term i) =
      (∑ p : Fin (splitLeft n), term (e (.inl p))) +
      (∑ q : Fin (splitRight n), term (e (.inr q))) := by
    rw [← Fintype.sum_equiv e (fun s => term (e s)) term (fun _ => rfl), Fintype.sum_sum_type]
  have hL : (∑ p : Fin (splitLeft n), term (e (.inl p))) =
      ∑ p : Fin (splitLeft n),
        let i : Fin n := ⟨p.val, by unfold splitLeft; omega⟩
        (if xL p then g.posMult i else 0) + (if !(xL p) then g.negMult i else 0) := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have he_val : e (.inl p) = ⟨p.val, by unfold splitLeft; omega⟩ := rfl
    rw [he_val]
    dsimp only [term, combineHalves]
    have hp : p.val < splitLeft n := p.isLt
    simp only [hp, ↓reduceDIte]
  have hR : (∑ q : Fin (splitRight n), term (e (.inr q))) = symGateRightSum g xR := by
    refine Finset.sum_congr rfl fun q _ => ?_
    have he_val : e (.inr q) = ⟨splitLeft n + q.val, by unfold splitLeft splitRight; omega⟩ := rfl
    rw [he_val]
    dsimp only [term, combineHalves, symGateRightSum]
    have hnot : ¬ (splitLeft n + q.val < splitLeft n) := by omega
    simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
  unfold SymSubGate.evalSum symGateLeftSum
  change g.constOnes + ∑ i : Fin n, term i = _
  rw [hsum, hL, hR, Nat.add_assoc]

/-- Bound `symGateLeftSum g xL ≤ g.wireCount` for every `g : SymSubGate n`. -/
theorem symGateLeftSum_le_wireCount {n : Nat} (g : SymSubGate n) (xL : BoolVec (splitLeft n)) :
    symGateLeftSum g xL ≤ g.wireCount := by
  have h := symGate_evalSum_combineHalves g xL (fun _ => false)
  have hle := g.evalSum_le_wireCount (combineHalves n xL (fun _ => false))
  omega

/-- Bound `symGateRightSum g xR ≤ g.wireCount` for every `g : SymSubGate n`. -/
theorem symGateRightSum_le_wireCount {n : Nat} (g : SymSubGate n)
    (xR : BoolVec (splitRight n)) : symGateRightSum g xR ≤ g.wireCount := by
  have h := symGate_evalSum_combineHalves g (fun _ => false) xR
  have hle := g.evalSum_le_wireCount (combineHalves n (fun _ => false) xR)
  omega

/-- Maximum bottom-layer gate wire count of a `SymSymCircuit n`. -/
def symMaxBottomWireCount {n : Nat} (C : SymSymCircuit n) : Nat :=
  C.bottom.foldl (fun acc g => max acc g.wireCount) 0

private theorem foldl_max_wireCount_le {n : Nat} (gs : List (SymSubGate n)) :
    ∀ init : Nat,
      (∀ g ∈ gs, g.wireCount ≤ init + (gs.map (·.wireCount)).sum) ∧
      init ≤ gs.foldl (fun acc g => max acc g.wireCount) init ∧
      gs.foldl (fun acc g => max acc g.wireCount) init ≤
        init + (gs.map (·.wireCount)).sum ∧
      ∀ g ∈ gs, g.wireCount ≤ gs.foldl (fun acc g => max acc g.wireCount) init := by
  induction gs with
  | nil => intro init; simp
  | cons g gs ih =>
      intro init
      have ih1 := ih (max init g.wireCount)
      refine ⟨fun u hu => ?_, ?_, ?_, fun u hu => ?_⟩
      · rcases List.mem_cons.mp hu with rfl | hu'
        · simp; omega
        · have hsub := ih1.1 u hu'
          simp only [List.map_cons, List.sum_cons] at hsub ⊢
          omega
      · exact le_trans (le_max_left _ _) ih1.2.1
      · have h2 := ih1.2.2.1
        simp only [List.map_cons, List.sum_cons, List.foldl_cons] at h2 ⊢
        omega
      · rcases List.mem_cons.mp hu with rfl | hu'
        · exact le_trans (le_max_right _ _) ih1.2.1
        · exact ih1.2.2.2 u hu'

/-- Every bottom gate `g ∈ C.bottom` has `g.wireCount ≤ symMaxBottomWireCount C`, and
`symMaxBottomWireCount C ≤ C.wireCount` and `C.bottom.length ≤ C.wireCount`. -/
theorem symMaxBottomWireCount_le {n : Nat} (C : SymSymCircuit n) :
    (∀ g ∈ C.bottom, g.wireCount ≤ symMaxBottomWireCount C) ∧
    symMaxBottomWireCount C ≤ C.wireCount ∧
    C.bottom.length ≤ C.wireCount := by
  have h := foldl_max_wireCount_le C.bottom 0
  have hsum : (C.bottom.map (fun x => x.wireCount)).sum = (C.bottom.map SymSubGate.wireCount).sum := rfl
  unfold symMaxBottomWireCount SymSymCircuit.wireCount
  have hle := h.2.2.1
  rw [Nat.zero_add, hsum] at hle
  exact ⟨h.2.2.2, le_trans hle (Nat.le_add_left _ _), Nat.le_add_right _ _⟩

/-- Boolean `0/1` matrix of dimensions `rows × cols`. -/
abbrev BoolMatrix (rows cols : Nat) : Type := Fin rows → Fin cols → Bool

/-- Integer matrix of dimensions `rows × cols`. -/
abbrev IntMatrix (rows cols : Nat) : Type := Fin rows → Fin cols → Int

/-- Exact `0/1` matrix inner product `(A · B)[i, k] = ∑_{p < r} (A[i, p] ∧ B[p, k])` over `Nat`. -/
def boolMatMulSum {R M C : Nat} (A : BoolMatrix R M) (B : BoolMatrix M C)
    (i : Fin R) (k : Fin C) : Nat :=
  ∑ p : Fin M, if A i p && B p k then 1 else 0

/-- Symmetric-rank `r` matrix decomposition for an `n`-bit Boolean function partitioned along
`(splitLeft n, splitRight n)`: left `2^{⌊n/2⌋} × r` and right `r × 2^{⌈n/2⌉}` `0/1` matrices
plus a top symmetric predicate `topSym : Nat → Bool` applied to the inner product `(A · B)[i, k]`. -/
structure SymRankDecomp (n r : Nat) where
  -- Left indicator matrix (`2^{⌊n/2⌋} × r`) depending only on the left half of inputs.
  leftMat : BoolMatrix (2 ^ splitLeft n) r
  -- Right indicator matrix (`r × 2^{⌈n/2⌉}`) depending only on the right half of inputs.
  rightMat : BoolMatrix r (2 ^ splitRight n)
  -- Top symmetric filter applied to the rank-`r` inner product `(leftMat · rightMat)[i, k]`.
  topSym : Nat → Bool

/-- Evaluates a `SymRankDecomp n r` at row `i < 2^{⌊n/2⌋}` and column `k < 2^{⌈n/2⌉}`. -/
def SymRankDecomp.eval {n r : Nat} (D : SymRankDecomp n r)
    (i : Fin (2 ^ splitLeft n)) (k : Fin (2 ^ splitRight n)) : Bool :=
  D.topSym (boolMatMulSum D.leftMat D.rightMat i k)

private def tripleEquiv (A B S : Nat) :
    Fin A × Fin B × Fin S ≃ Fin (A * (B * S)) where
  toFun p := ⟨(p.1.val * B + p.2.1.val) * S + p.2.2.val, by
    have ha := p.1.isLt; have hb := p.2.1.isLt; have hc := p.2.2.isLt
    have h1 : (p.1.val * B + p.2.1.val) + 1 ≤ A * B := by nlinarith
    have h2 : (p.1.val * B + p.2.1.val) * S + p.2.2.val < (p.1.val * B + p.2.1.val + 1) * S := by
      nlinarith
    have h3 : (p.1.val * B + p.2.1.val + 1) * S ≤ (A * B) * S := Nat.mul_le_mul_right S h1
    nlinarith⟩
  invFun idx :=
    have hSpos : 0 < S := by
      by_contra h0
      have hSz : S = 0 := by omega
      have hlt0 : idx.val < 0 := by simpa [hSz] using idx.isLt
      omega
    have hBpos : 0 < B := by
      by_contra h0
      have hBz : B = 0 := by omega
      have hlt0 : idx.val < 0 := by simpa [hBz] using idx.isLt
      omega
    (⟨idx.val / (B * S), Nat.div_lt_of_lt_mul (by nlinarith [idx.isLt])⟩,
     ⟨(idx.val / S) % B, Nat.mod_lt _ hBpos⟩,
     ⟨idx.val % S, Nat.mod_lt _ hSpos⟩)
  left_inv p := by
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := p
    have hSpos : 0 < S := lt_of_le_of_lt (Nat.zero_le c) hc
    have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le b) hb
    have hdivS : ((a * B + b) * S + c) / S = a * B + b := by
      rw [Nat.add_comm _ c, Nat.mul_comm _ S, Nat.add_mul_div_left _ _ hSpos,
        Nat.div_eq_of_lt hc, Nat.zero_add]
    have hmodS : ((a * B + b) * S + c) % S = c := by
      rw [Nat.add_comm ((a * B + b) * S) c, Nat.mul_comm _ S, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hc]
    have hdivBS : ((a * B + b) * S + c) / (B * S) = a := by
      rw [Nat.mul_comm B S, ← Nat.div_div_eq_div_mul, hdivS, Nat.add_comm (a * B) b,
        Nat.mul_comm a B, Nat.add_mul_div_left _ _ hBpos, Nat.div_eq_of_lt hb, Nat.zero_add]
    have hmodB : (((a * B + b) * S + c) / S) % B = b := by
      rw [hdivS, Nat.add_comm (a * B) b, Nat.mul_comm a B, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt hb]
    ext <;> simp [hdivBS, hmodB, hmodS]
  right_inv idx := by
    have hSpos : 0 < S := by
      by_contra h0
      have hSz : S = 0 := by omega
      have hlt0 : idx.val < 0 := by simpa [hSz] using idx.isLt
      omega
    have hBpos : 0 < B := by
      by_contra h0
      have hBz : B = 0 := by omega
      have hlt0 : idx.val < 0 := by simpa [hBz] using idx.isLt
      omega
    ext
    simp only
    have hdiv : (idx.val / S) / B = idx.val / (B * S) := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm S B]
    have h1 : idx.val / S = B * (idx.val / (B * S)) + (idx.val / S) % B := by
      rw [← hdiv]; exact (Nat.div_add_mod (idx.val / S) B).symm
    have h2 : idx.val = S * (idx.val / S) + idx.val % S := (Nat.div_add_mod idx.val S).symm
    nlinarith

/-- Helper: counting predicate matches over `Fin gs.length` equals `gs.countP p`. -/
private theorem sum_fin_ite_eq_countP {α : Type*} (gs : List α) (p : α → Bool) :
    (∑ j : Fin gs.length, if p (gs[j.val]'j.isLt) then (1 : Nat) else 0) = gs.countP p := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
      let xs := g :: gs
      let f : Fin (gs.length + 1) → Nat := fun k =>
        if p (xs[k.val]'k.isLt) then 1 else 0
      change (∑ k : Fin (gs.length + 1), f k) = xs.countP p
      rw [Fin.sum_univ_succ]
      have h0 : f 0 = if p g then 1 else 0 := rfl
      have htail : (∑ i : Fin gs.length, f i.succ) = gs.countP p := by
        simpa [f, xs] using ih
      rw [h0, htail, List.countP_cons, Nat.add_comm]

/-- **Williams (`2014`) Lemma 2.2 (`symSym_symRank_O_t_cubed`):**
Every `SymSymCircuit n` `C` with total wire count `t := C.wireCount` and maximum bottom wire count
`B := symMaxBottomWireCount C ≤ t` admits an explicit `0/1` symmetric-rank decomposition
`D : SymRankDecomp n r` with `r = (B + 1)² · C.bottom.length ≤ (t + 1)³` matching `C.evalWord`
on all `2ⁿ` partitioned inputs `maskToWord (n/2) i ++ maskToWord (n - n/2) k`. -/
theorem symSym_symRank_O_t_cubed (n : Nat) (C : SymSymCircuit n) :
    let B := symMaxBottomWireCount C
    let r := (B + 1) * ((B + 1) * C.bottom.length)
    r ≤ (C.wireCount + 1) ^ 3 ∧
    ∃ D : SymRankDecomp n r,
      ∀ (i : Fin (2 ^ splitLeft n)) (k : Fin (2 ^ splitRight n)),
        D.eval i k =
          C.evalWord (maskToWord (splitLeft n) i.val ++ maskToWord (splitRight n) k.val) := by
  dsimp only
  set B := symMaxBottomWireCount C
  set S := C.bottom.length
  set r := (B + 1) * ((B + 1) * S)
  have hmax := symMaxBottomWireCount_le C
  have hr_le : r ≤ (C.wireCount + 1) ^ 3 := by
    have h1 : B + 1 ≤ C.wireCount + 1 := Nat.add_le_add_right hmax.2.1 1
    have h2 : S ≤ C.wireCount + 1 := Nat.le_trans hmax.2.2 (Nat.le_succ _)
    calc r = (B + 1) * ((B + 1) * S) := rfl
      _ ≤ (C.wireCount + 1) * ((C.wireCount + 1) * (C.wireCount + 1)) :=
          Nat.mul_le_mul h1 (Nat.mul_le_mul h1 h2)
      _ = (C.wireCount + 1) ^ 3 := by ring
  let e := tripleEquiv (B + 1) (B + 1) S
  let leftMat : BoolMatrix (2 ^ splitLeft n) r := fun i p =>
    let q := e.symm p
    let xL := wordToFinVec (n := splitLeft n) (maskToWord (splitLeft n) i.val)
    let g := C.bottom[q.2.2.val]'q.2.2.isLt
    decide (symGateLeftSum g xL = q.1.val)
  let rightMat : BoolMatrix r (2 ^ splitRight n) := fun p k =>
    let q := e.symm p
    let xR := wordToFinVec (n := splitRight n) (maskToWord (splitRight n) k.val)
    let g := C.bottom[q.2.2.val]'q.2.2.isLt
    decide (symGateRightSum g xR = q.2.1.val) && g.symFn (q.1.val + q.2.1.val)
  let D : SymRankDecomp n r := ⟨leftMat, rightMat, C.topSym⟩
  refine ⟨hr_le, D, fun i k => ?_⟩
  unfold SymRankDecomp.eval SymSymCircuit.evalWord SymSymCircuit.eval boolMatMulSum
  dsimp only [D]
  congr 1
  let xL := wordToFinVec (n := splitLeft n) (maskToWord (splitLeft n) i.val)
  let xR := wordToFinVec (n := splitRight n) (maskToWord (splitRight n) k.val)
  have hx_comb := maskToWord_append_wordToFinVec n i.val k.val i.isLt k.isLt
  rw [hx_comb]
  have hrew : (∑ p : Fin r, if leftMat i p && rightMat p k then (1 : Nat) else 0) =
      ∑ a : Fin (B + 1), ∑ b : Fin (B + 1), ∑ j : Fin S,
        if decide (symGateLeftSum (C.bottom[j.val]'j.isLt) xL = a.val) &&
          (decide (symGateRightSum (C.bottom[j.val]'j.isLt) xR = b.val) &&
            (C.bottom[j.val]'j.isLt).symFn (a.val + b.val))
        then 1 else 0 := by
    rw [← Fintype.sum_equiv e
      (fun q => if leftMat i (e q) && rightMat (e q) k then 1 else 0)
      (fun p => if leftMat i p && rightMat p k then 1 else 0) (fun _ => rfl)]
    rw [Fintype.sum_prod_type, Fintype.sum_congr _ _ (fun a => Fintype.sum_prod_type _)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun j _ => ?_
    simp only [leftMat, rightMat, Equiv.symm_apply_apply]; rfl
  rw [hrew, Finset.sum_comm]
  have hswap2 : (∑ b : Fin (B + 1), ∑ a : Fin (B + 1), ∑ j : Fin S,
      if decide (symGateLeftSum (C.bottom[j.val]'j.isLt) xL = a.val) &&
        (decide (symGateRightSum (C.bottom[j.val]'j.isLt) xR = b.val) &&
          (C.bottom[j.val]'j.isLt).symFn (a.val + b.val))
      then 1 else 0) =
      ∑ j : Fin S, ∑ a : Fin (B + 1), ∑ b : Fin (B + 1),
        if decide (symGateLeftSum (C.bottom[j.val]'j.isLt) xL = a.val) &&
          (decide (symGateRightSum (C.bottom[j.val]'j.isLt) xR = b.val) &&
            (C.bottom[j.val]'j.isLt).symFn (a.val + b.val))
        then 1 else 0 := by
    have hstep1 : (∑ b : Fin (B + 1), ∑ a : Fin (B + 1), ∑ j : Fin S,
        if decide (symGateLeftSum (C.bottom[j.val]'j.isLt) xL = a.val) &&
          (decide (symGateRightSum (C.bottom[j.val]'j.isLt) xR = b.val) &&
            (C.bottom[j.val]'j.isLt).symFn (a.val + b.val))
        then (1 : Nat) else 0) =
        ∑ b : Fin (B + 1), ∑ j : Fin S, ∑ a : Fin (B + 1),
          if decide (symGateLeftSum (C.bottom[j.val]'j.isLt) xL = a.val) &&
            (decide (symGateRightSum (C.bottom[j.val]'j.isLt) xR = b.val) &&
              (C.bottom[j.val]'j.isLt).symFn (a.val + b.val))
          then (1 : Nat) else 0 :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap2]
  have hj_eval : ∀ j : Fin S,
      (∑ a : Fin (B + 1), ∑ b : Fin (B + 1),
        if decide (symGateLeftSum (C.bottom[j.val]'j.isLt) xL = a.val) &&
          (decide (symGateRightSum (C.bottom[j.val]'j.isLt) xR = b.val) &&
            (C.bottom[j.val]'j.isLt).symFn (a.val + b.val))
        then (1 : Nat) else 0) =
      if (C.bottom[j.val]'j.isLt).eval (combineHalves n xL xR) then 1 else 0 := by
    intro j
    let g := C.bottom[j.val]'j.isLt
    have hgB : g.wireCount ≤ B := hmax.1 g (List.getElem_mem j.isLt)
    have hL_lt : symGateLeftSum g xL < B + 1 :=
      Nat.lt_succ_of_le (le_trans (symGateLeftSum_le_wireCount g xL) hgB)
    have hR_lt : symGateRightSum g xR < B + 1 :=
      Nat.lt_succ_of_le (le_trans (symGateRightSum_le_wireCount g xR) hgB)
    let a₀ : Fin (B + 1) := ⟨symGateLeftSum g xL, hL_lt⟩
    let b₀ : Fin (B + 1) := ⟨symGateRightSum g xR, hR_lt⟩
    have ha_uniq : (∑ a : Fin (B + 1), ∑ b : Fin (B + 1),
        if decide (symGateLeftSum g xL = a.val) &&
          (decide (symGateRightSum g xR = b.val) && g.symFn (a.val + b.val))
        then 1 else 0) =
        ∑ b : Fin (B + 1),
          if decide (symGateRightSum g xR = b.val) && g.symFn (a₀.val + b.val) then 1 else 0 := by
      rw [Finset.sum_eq_single a₀]
      · simp [a₀]
      · intro a _ hne
        refine Finset.sum_eq_zero fun b _ => ?_
        have hne_val : symGateLeftSum g xL ≠ a.val := fun heq => hne (Fin.ext heq.symm)
        simp [hne_val]
      · intro hmem; exact absurd (Finset.mem_univ a₀) hmem
    rw [ha_uniq, Finset.sum_eq_single b₀]
    · unfold SymSubGate.eval; rw [symGate_evalSum_combineHalves g xL xR]
      simp [g, a₀, b₀]
    · intro b _ hne
      have hne_val : symGateRightSum g xR ≠ b.val := fun heq => hne (Fin.ext heq.symm)
      simp [hne_val]
    · intro hmem; exact absurd (Finset.mem_univ b₀) hmem
  rw [Finset.sum_congr rfl fun j _ => hj_eval j]
  exact sum_fin_ite_eq_countP C.bottom (fun g => g.eval (combineHalves n xL xR))

end SymmetricRankLemma22

/-! ## Section 2: Repaired Williams Eq. (3) & Coppersmith (`1982`) Rectangular MatMul -/

section CoppersmithAndEq3

/-- **Repaired Williams (`2014`) Equation (3) Trilinear Identity (`williams14_eq3_repaired_trilinear`):**
Over any commutative ring `R`, the five rank-1 trilinear products using the corrected third factor
`(a₁₁ + x² a₂₂)(b₂₁ - x b₁₂) c₁₂` (replacing the printed `(b₂₁ - x b₂₁) c₂₂` typo) satisfy
`LHS = x² · tr(ABC) + x³ · P(a, b, c, x)`, where `P` collects the exact higher-degree remainder
for sparse `(2 × 3) × (3 × 2)` rectangular matrix multiplication (`2⁴/⁵ × 2⁴/⁵ × 2¹/⁵`). -/
theorem williams14_eq3_repaired_trilinear {R : Type*} [CommRing R]
    (a11 a12 a13 a22 a23 b11 b12 b21 b31 c11 c12 c21 x : R) :
    (a11 + x ^ 2 * a12) * (b21 + x ^ 2 * b11) * c11 +
      (a11 + x ^ 2 * a13) * b31 * (c11 - x * c21) +
      (a11 + x ^ 2 * a22) * (b21 - x * b12) * c12 +
      (a11 + x ^ 2 * a23) * (b31 + x * b12) * (c12 + x * c21) -
      a11 * (b21 + b31) * (c11 + c12) =
    x ^ 2 * (a11 * b11 * c11 + a11 * b12 * c21 + a12 * b21 * c11 +
        a13 * b31 * c11 + a22 * b21 * c12 + a23 * b31 * c12) +
      x ^ 3 * (a12 * b11 * c11 * x - a13 * b31 * c21 - a22 * b12 * c12 +
        a23 * b31 * c21 + a23 * b12 * c12 + a23 * b12 * c21 * x) := by
  ring

/-- Counterexample refuting the printed Eq. (3) typo (`(a₁₁ + x² a₂₂)(b₂₁ - x b₂₁) c₂₂`):
setting `a₂₂ = 1, b₂₁ = 1, c₁₂ = 1, x = 1` (and all other entries `0`), the true trace coefficient
`a₂₂ b₂₁ c₁₂` is `1`, whereas the printed typo evaluates to `0 ≠ 1`. -/
theorem williams14_eq3_printed_typo_counterexample :
    let a11 : Int := 0; let a12 : Int := 0; let a13 : Int := 0
    let a22 : Int := 1; let a23 : Int := 0
    let b11 : Int := 0; let b12 : Int := 0; let b21 : Int := 1; let b31 : Int := 0
    let c11 : Int := 0; let c12 : Int := 1; let c21 : Int := 0; let c22 : Int := 0
    let x : Int := 1
    let printedLHS : Int :=
      (a11 + x ^ 2 * a12) * (b21 + x ^ 2 * b11) * c11 +
      (a11 + x ^ 2 * a13) * b31 * (c11 - x * c21) +
      (a11 + x ^ 2 * a22) * (b21 - x * b21) * c22 +
      (a11 + x ^ 2 * a23) * (b31 + x * b12) * (c12 + x * c21) -
      a11 * (b21 + b31) * (c11 + c12)
    let repairedLHS : Int :=
      (a11 + x ^ 2 * a12) * (b21 + x ^ 2 * b11) * c11 +
      (a11 + x ^ 2 * a13) * b31 * (c11 - x * c21) +
      (a11 + x ^ 2 * a22) * (b21 - x * b12) * c12 +
      (a11 + x ^ 2 * a23) * (b31 + x * b12) * (c12 + x * c21) -
      a11 * (b21 + b31) * (c11 + c12)
    printedLHS = 0 ∧ repairedLHS = 1 ∧ printedLHS ≠ repairedLHS := by
  decide

/-- General finite matrix over a ring `R` of dimensions `p × q`. -/
abbrev RMatrix (R : Type _) (p q : Nat) := Fin p → Fin q → R

/-- Matrix multiplication `A · B` for `(p × q)` and `(q × s)` matrices over `[CommRing R]`. -/
def matMul {R : Type _} [CommRing R] {p q s : Nat}
    (A : RMatrix R p q) (B : RMatrix R q s) : RMatrix R p s :=
  fun i k => ∑ j : Fin q, A i j * B j k

/-- Trace `∑ i, M i i` of a square `(p × p)` matrix over `[CommRing R]`. -/
def matTrace {R : Type _} [CommRing R] {p : Nat} (M : RMatrix R p p) : R :=
  ∑ i : Fin p, M i i

/-- **Cyclic Trace Invariance (`matTrace_mul_cycle`):**
`tr((A · B) · C) = tr((B · C) · A)` over any `[CommRing R]`, formalizing the trace symmetry
enabling Coppersmith's Algorithms 1, 2, and 3 (`N × N^α × N` tensorization). -/
theorem matTrace_mul_cycle {R : Type _} [CommRing R] {p q s : Nat}
    (A : RMatrix R p q) (B : RMatrix R q s) (C : RMatrix R s p) :
    matTrace (matMul (matMul A B) C) = matTrace (matMul (matMul B C) A) := by
  have hl : matTrace (matMul (matMul A B) C) =
      ∑ i : Fin p, ∑ k : Fin s, ∑ j : Fin q, A i j * B j k * C k i := by
    unfold matTrace matMul
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    exact Finset.sum_mul _ _ _
  have hr : matTrace (matMul (matMul B C) A) =
      ∑ j : Fin q, ∑ i : Fin p, ∑ k : Fin s, B j k * C k i * A i j := by
    unfold matTrace matMul
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    exact Finset.sum_mul _ _ _
  rw [hl, hr]
  have hswap1 : (∑ i : Fin p, ∑ k : Fin s, ∑ j : Fin q, A i j * B j k * C k i) =
      ∑ i : Fin p, ∑ j : Fin q, ∑ k : Fin s, A i j * B j k * C k i :=
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Coppersmith (`1982`) rectangular matrix multiplication exponent `α = 43 / 250 = 0.172`
satisfying `2^{4M/5} · 2^{4M/5} ≥ 5^{M/M}` vs inner dimension `2^{2M/5}` (`N × N^{0.172} × N`
in `N² · polylog(N)` operations). -/
def coppersmithAlpha : Rat := 43 / 250

/-- Positivity and upper bound `0 < coppersmithAlpha ∧ coppersmithAlpha = 0.172 < 1 / 5`. -/
theorem coppersmithAlpha_bounds :
    (0 : Rat) < coppersmithAlpha ∧ coppersmithAlpha = 43 / 250 ∧ coppersmithAlpha < 1 / 5 := by
  unfold coppersmithAlpha; norm_num

/-- **Coppersmith (`1982`) Rectangular Matrix-Multiplication Batch Evaluator Model
(`CoppersmithRectMMModel`):**
Packages a uniform rectangular matrix-multiplication oracle multiplying `N × r` and `r × N`
`0/1` matrices modulo `modP > r` (preventing integer wraparound on `[0, r]`) whenever `r` respects
Coppersmith's dimension regime (`r ≤ rMax N`), within time `rectMMTime N r`. -/
structure CoppersmithRectMMModel where
  -- Admissible rectangular inner-dimension ceiling `rMax N` (e.g., `⌊N^0.172⌋`).
  rMax : Nat → Nat
  -- Prime or sufficiently large scalar modulus strictly exceeding `r`.
  modulus : Nat → Nat
  -- Exact modular wraparound safety: `r < modulus r` so `[0, r]` inner products recover verbatim.
  modulus_gt : ∀ r : Nat, r < modulus r
  -- Declared arithmetic/runtime bound for `N × r × N` rectangular matrix multiplication.
  rectMMTime : Nat → Nat → Nat
  -- Evaluator computing the `N × N` matrix product modulo `modulus r`.
  mulBoolMod : ∀ (N r : Nat), BoolMatrix N r → BoolMatrix r N → Fin N → Fin N → Nat
  -- Exactness modulo `modulus r` (giving the exact `Nat` inner product when `r ≤ rMax N`).
  mulBoolMod_eq : ∀ (N r : Nat), r ≤ rMax N →
    ∀ (A : BoolMatrix N r) (B : BoolMatrix r N) (i k : Fin N),
      mulBoolMod N r A B i k = boolMatMulSum A B i k

/-- Evaluates a `SymRankDecomp n r` across all `(i, k) ∈ Fin (2^{⌊n/2⌋}) × Fin (2^{⌈n/2⌉})`
using `CoppersmithRectMMModel.mulBoolMod` over dimension `N = 2^{⌈n/2⌉}`. -/
def symRankCoppersmithEntry (M : CoppersmithRectMMModel) (n r : Nat) (D : SymRankDecomp n r)
    (i : Fin (2 ^ splitLeft n)) (k : Fin (2 ^ splitRight n)) : Bool :=
  let N := 2 ^ splitRight n
  let hLR : splitLeft n ≤ splitRight n := by unfold splitLeft splitRight; omega
  let A_pad : BoolMatrix N r := fun i' p =>
    if h : i'.val < 2 ^ splitLeft n then D.leftMat ⟨i'.val, h⟩ p else false
  let B_pad : BoolMatrix r N := fun p k' => D.rightMat p k'
  let prod := M.mulBoolMod N r A_pad B_pad ⟨i.val, lt_of_lt_of_le i.isLt
    (Nat.pow_le_pow_right (by decide) hLR)⟩ k
  D.topSym prod

/-- Exactness of `symRankCoppersmithEntry`: agrees identically with `D.eval i k` on all `2ⁿ`
assignments whenever `r ≤ M.rMax (2 ^ splitRight n)`. -/
theorem symRankCoppersmithEntry_eq (M : CoppersmithRectMMModel) (n r : Nat)
    (hr : r ≤ M.rMax (2 ^ splitRight n)) (D : SymRankDecomp n r)
    (i : Fin (2 ^ splitLeft n)) (k : Fin (2 ^ splitRight n)) :
    symRankCoppersmithEntry M n r D i k = D.eval i k := by
  unfold symRankCoppersmithEntry SymRankDecomp.eval
  dsimp only
  rw [M.mulBoolMod_eq (2 ^ splitRight n) r hr _ _ _ k]
  congr 1
  unfold boolMatMulSum
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [i.isLt]

/-- Evaluates a `SymSymCircuit n` on all `2ⁿ` inputs via Lemma 2.2 symmetric-rank decomposition
and Coppersmith rectangular matrix multiplication (`2ⁿ · poly(n)` time when `r ≤ rMax`). -/
noncomputable def symSymCoppersmithTruthTable (M : CoppersmithRectMMModel) (n : Nat)
    (C : SymSymCircuit n) : Fin (2 ^ splitLeft n) → Fin (2 ^ splitRight n) → Bool :=
  let D := Classical.choose (symSym_symRank_O_t_cubed n C).2
  let r := (symMaxBottomWireCount C + 1) * ((symMaxBottomWireCount C + 1) * C.bottom.length)
  fun i k => symRankCoppersmithEntry M n r D i k

/-- **Williams (`2014`) Lemma 2.2 + 2.3 Batch Evaluation (`symSym_coppersmith_batch_eval`):**
Given `r = (B + 1)² · C.bottom.length ≤ M.rMax (2^{⌈n/2⌉})` (with `r ≤ (C.wireCount + 1)³`),
`symSymCoppersmithTruthTable` computes `C.evalWord` identically across all `2ⁿ` inputs. -/
theorem symSym_coppersmith_batch_eval (M : CoppersmithRectMMModel) (n : Nat) (C : SymSymCircuit n)
    (hr : (symMaxBottomWireCount C + 1) * ((symMaxBottomWireCount C + 1) * C.bottom.length) ≤
      M.rMax (2 ^ splitRight n)) :
    ∀ (i : Fin (2 ^ splitLeft n)) (k : Fin (2 ^ splitRight n)),
      symSymCoppersmithTruthTable M n C i k =
        C.evalWord (maskToWord (splitLeft n) i.val ++ maskToWord (splitRight n) k.val) := by
  intro i k
  unfold symSymCoppersmithTruthTable
  have hD := Classical.choose_spec (symSym_symRank_O_t_cubed n C).2
  rw [symRankCoppersmithEntry_eq M n _ hr _ i k, hD i k]

/-- Exact `#SAT` count of `C : SymSymCircuit n` computed from the Coppersmith batch table. -/
noncomputable def symSymCoppersmithCount (M : CoppersmithRectMMModel) (n : Nat)
    (C : SymSymCircuit n) : Nat :=
  ∑ i : Fin (2 ^ splitLeft n), ∑ k : Fin (2 ^ splitRight n),
    if symSymCoppersmithTruthTable M n C i k then 1 else 0

/-- Exact `#SAT` word count of `C : SymSymCircuit n` across `List.range (2 ^ n)`. -/
def symSymExactAcceptCount (n : Nat) (C : SymSymCircuit n) : Nat :=
  ((List.range (2 ^ n)).filter fun mask => C.evalWord (maskToWord n mask)).length

private theorem maskToWord_split_append :
    ∀ (nL nR mask : Nat), mask < 2 ^ (nL + nR) →
      maskToWord (nL + nR) mask =
        maskToWord nL (mask / 2 ^ nR) ++ maskToWord nR (mask % 2 ^ nR) := by
  intro nL nR mask hm
  induction nL generalizing mask with
  | zero =>
      have hmod : mask % 2 ^ nR = mask := Nat.mod_eq_of_lt (by simpa using hm)
      have hdiv : mask / 2 ^ nR = 0 := Nat.div_eq_of_lt (by simpa using hm)
      rw [Nat.zero_add, hdiv, hmod]; rfl
  | succ nL ih =>
      have h2nR_pos : 0 < 2 ^ nR := Nat.pow_pos (by decide)
      have hcmp : 2 ^ (nL + nR) ≤ mask ↔ 2 ^ nL ≤ mask / 2 ^ nR := by
        rw [Nat.pow_add 2 nL nR]
        exact (Nat.le_div_iff_mul_le h2nR_pos).symm
      have hmod_step : (mask % 2 ^ (nL + nR)) / 2 ^ nR = (mask / 2 ^ nR) % 2 ^ nL := by
        have h1 : 2 ^ (nL + nR) = 2 ^ nR * 2 ^ nL := by rw [← Nat.pow_add, Nat.add_comm]
        rw [h1, Nat.mod_mul_right_div_self]
      have hmod_rem : (mask % 2 ^ (nL + nR)) % 2 ^ nR = mask % 2 ^ nR := by
        have h1 : 2 ^ (nL + nR) = 2 ^ nR * 2 ^ nL := by rw [← Nat.pow_add, Nat.add_comm]
        rw [h1, Nat.mod_mul_right_mod]
      have hrem_lt : mask % 2 ^ (nL + nR) < 2 ^ (nL + nR) := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have ih' := ih (mask % 2 ^ (nL + nR)) hrem_lt
      rw [hmod_step, hmod_rem] at ih'
      rw [Nat.succ_add]
      have hlhs : maskToWord ((nL + nR) + 1) mask =
          decide (2 ^ (nL + nR) ≤ mask) :: maskToWord (nL + nR) (mask % 2 ^ (nL + nR)) := rfl
      have hrhs : maskToWord (nL + 1) (mask / 2 ^ nR) =
          decide (2 ^ nL ≤ mask / 2 ^ nR) :: maskToWord nL ((mask / 2 ^ nR) % 2 ^ nL) := rfl
      rw [hlhs, hrhs, List.cons_append, ih']
      congr 1; apply Bool.eq_iff_iff.mpr; simpa [decide_eq_true_eq] using hcmp

/-- **Exact `#SAT` via Coppersmith Batch Evaluation (`symSym_coppersmith_sharpSAT`):**
`symSymCoppersmithCount M n C = symSymExactAcceptCount n C` whenever `r ≤ M.rMax (2^{⌈n/2⌉})`. -/
theorem symSym_coppersmith_sharpSAT (M : CoppersmithRectMMModel) (n : Nat) (C : SymSymCircuit n)
    (hr : (symMaxBottomWireCount C + 1) * ((symMaxBottomWireCount C + 1) * C.bottom.length) ≤
      M.rMax (2 ^ splitRight n)) :
    symSymCoppersmithCount M n C = symSymExactAcceptCount n C := by
  unfold symSymCoppersmithCount symSymExactAcceptCount
  let e : Fin (2 ^ splitLeft n) × Fin (2 ^ splitRight n) ≃ Fin (2 ^ n) :=
    { toFun := fun ⟨i, k⟩ => ⟨i.val * 2 ^ splitRight n + k.val, by
        have h1 : i.val + 1 ≤ 2 ^ splitLeft n := i.isLt
        have h2 : (i.val + 1) * 2 ^ splitRight n ≤ 2 ^ splitLeft n * 2 ^ splitRight n :=
          Nat.mul_le_mul_right _ h1
        have h3 : 2 ^ splitLeft n * 2 ^ splitRight n = 2 ^ n := by
          rw [← Nat.pow_add, splitLeft_add_splitRight]
        nlinarith [k.isLt]⟩
      invFun := fun m =>
        (⟨m.val / 2 ^ splitRight n, by
            refine Nat.div_lt_of_lt_mul ?_
            rw [← Nat.pow_add, Nat.add_comm (splitRight n), splitLeft_add_splitRight]
            exact m.isLt⟩,
         ⟨m.val % 2 ^ splitRight n, Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
      left_inv := fun ⟨i, k⟩ => by
        have hk := k.isLt; have hpos : 0 < 2 ^ splitRight n := Nat.pow_pos (by decide)
        ext
        · dsimp only
          rw [Nat.add_comm _ k.val, Nat.mul_comm i.val _, Nat.add_mul_div_left _ _ hpos,
            Nat.div_eq_of_lt hk, Nat.zero_add]
        · dsimp only
          rw [Nat.add_comm (i.val * _) k.val, Nat.mul_comm i.val _, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hk]
      right_inv := fun m => by
        ext; simp [Nat.mul_comm _ (2 ^ splitRight n), Nat.div_add_mod] }
  have hsum_fin : (∑ m : Fin (2 ^ n), if C.evalWord (maskToWord n m.val) then (1 : Nat) else 0) =
      ((List.range (2 ^ n)).filter fun mask => C.evalWord (maskToWord n mask)).length := by
    rw [Fin.sum_univ_eq_sum_range (fun mask => if C.evalWord (maskToWord n mask) then 1 else 0)]
    clear * -
    induction (2 ^ n) with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append, ih]
        simp [List.filter_cons]; cases C.evalWord (maskToWord n N) <;> simp
  rw [← hsum_fin, ← Fintype.sum_equiv e
    (fun p => if symSymCoppersmithTruthTable M n C p.1 p.2 then 1 else 0)
    (fun m => if C.evalWord (maskToWord n m.val) then 1 else 0) (fun p => ?_),
    Fintype.sum_prod_type]
  rcases p with ⟨i, k⟩
  rw [symSym_coppersmith_batch_eval M n C hr i k]
  have hm : i.val * 2 ^ splitRight n + k.val < 2 ^ (splitLeft n + splitRight n) := by
    rw [splitLeft_add_splitRight]; exact (e ⟨i, k⟩).isLt
  have hsplit := maskToWord_split_append (splitLeft n) (splitRight n) _ hm
  rw [splitLeft_add_splitRight] at hsplit
  have hk_lt := k.isLt; have hpos : 0 < 2 ^ splitRight n := Nat.pow_pos (by decide)
  have hdiv : (i.val * 2 ^ splitRight n + k.val) / 2 ^ splitRight n = i.val := by
    rw [Nat.add_comm _ k.val, Nat.mul_comm i.val _, Nat.add_mul_div_left _ _ hpos,
      Nat.div_eq_of_lt hk_lt, Nat.zero_add]
  have hmod : (i.val * 2 ^ splitRight n + k.val) % 2 ^ splitRight n = k.val := by
    rw [Nat.add_comm (i.val * _), Nat.mul_comm i.val _, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hk_lt]
  have hev : (e ⟨i, k⟩).val = i.val * 2 ^ splitRight n + k.val := rfl
  rw [hev, hsplit, hdiv, hmod]

end CoppersmithAndEq3

/-! ## Section 3: `Bit^ℓ_i` `#SAT` Speedup & `SymmetricRankCoppersmithCAPP` -/

section Theorem12AndSymSymCAPP

/-- Computes the weighted bit-sum contribution of prefix bits `x_pre : Word` (`length = k`)
against threshold weights `ws : List Int`, leaving the suffix weight vector `ws.drop k`. -/
def restrictThrGate (k : Nat) (xPre : Word) (g : LinearThresholdGate) : LinearThresholdGate where
  weights := g.weights.drop k
  threshold := g.threshold - weightedBitSum (g.weights.take k) xPre

/-- Exactness of `restrictThrGate`: whenever `xPre.length = k` and `k ≤ g.weights.length`,
`(restrictThrGate k xPre g).eval xSuf = g.eval (xPre ++ xSuf)`. -/
theorem restrictThrGate_eval (k : Nat) (xPre xSuf : Word) (g : LinearThresholdGate)
    (hx : xPre.length = k) (hg : k ≤ g.weights.length) :
    (restrictThrGate k xPre g).eval xSuf = g.eval (xPre ++ xSuf) := by
  unfold LinearThresholdGate.eval restrictThrGate
  have hlen : (g.weights.take k).length = xPre.length := by
    rw [List.length_take, hx, Nat.min_eq_left hg]
  have hsplit := weightedBitSum_append (g.weights.take k) (g.weights.drop k) xPre xSuf hlen
  rw [List.take_append_drop] at hsplit
  rw [hsplit]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  omega

/-- Prefix-restricts an `ACC0ThrCircuit m` on its first `k` variables by fixing `xPre : Word`
of length `k` inside every bottom `THR` gate, preserving `top`, depth, and size bounds. -/
def restrictACC0Thr {m : Nat} (k : Nat) (xPre : Word) (C : ACC0ThrCircuit m) : ACC0ThrCircuit m where
  varCount := C.varCount - k
  thrLayer := C.thrLayer.map (restrictThrGate k xPre)
  top := C.top

/-- Structural and semantic specification of `restrictACC0Thr`. -/
theorem restrictACC0Thr_spec {m : Nat} (k : Nat) (xPre : Word) (C : ACC0ThrCircuit m)
    (hwf : C.WellFormed) (hk : k ≤ C.varCount) (hx : xPre.length = k) :
    let C' := restrictACC0Thr k xPre C
    C'.WellFormed ∧ C'.varCount = C.varCount - k ∧ C'.depth ≤ C.depth ∧ C'.size = C.size ∧
    ∀ xSuf : Word, C'.eval xSuf = C.eval (xPre ++ xSuf) := by
  dsimp only [restrictACC0Thr]
  refine ⟨⟨hwf.1, by simp [hwf.2.1], fun g hg => ?_⟩, rfl, le_refl _,
    by simp [ACC0ThrCircuit.size], fun xSuf => ?_⟩
  · simp only [List.mem_map] at hg
    obtain ⟨u, hu, rfl⟩ := hg
    simp only [restrictThrGate, List.length_drop, hwf.2.2 u hu]
  · unfold ACC0ThrCircuit.eval
    congr 1
    rw [List.map_map]
    refine List.map_congr_left fun u hu => ?_
    exact restrictThrGate_eval k xPre xSuf u hx (by rw [hwf.2.2 u hu]; exact hk)

private theorem maskToWord_split_varCount {m n k mask : Nat} (hk : k ≤ n) (hm : mask < 2 ^ n)
    (C : ACC0ThrCircuit m) (hwf : C.WellFormed) (hvc : C.varCount = n) :
    let xPre := maskToWord k (mask / 2 ^ (n - k))
    let xSuf := maskToWord (n - k) (mask % 2 ^ (n - k))
    (restrictACC0Thr k xPre C).eval xSuf = C.eval (maskToWord n mask) := by
  have hxPre_len : (maskToWord k (mask / 2 ^ (n - k))).length = k := maskToWord_length _ _
  have hev := (restrictACC0Thr_spec k (maskToWord k (mask / 2 ^ (n - k))) C hwf
    (hvc ▸ hk) hxPre_len).2.2.2.2 (maskToWord (n - k) (mask % 2 ^ (n - k)))
  dsimp only; rw [hev]
  have hn_split : n = k + (n - k) := by omega
  have hm' : mask < 2 ^ (k + (n - k)) := by rwa [← hn_split]
  have hmw := maskToWord_split_append k (n - k) mask hm'
  rw [← hn_split] at hmw
  rw [hmw]

/-- Binary indicator `Bit^ℓ_i(c)` testing bit `i` of `c : Nat`, used as the top symmetric gate
when extracting batch evaluation bits in Williams Theorem 1.2. -/
def bitSlicePred (i c : Nat) : Bool :=
  c.testBit i

private theorem sum_testBit_range :
    ∀ (t c : Nat), c < 2 ^ t →
      (∑ i : Fin t, 2 ^ i.val * (if c.testBit i.val then 1 else 0)) = c
  | 0, c, hc => by
      have : c = 0 := by omega
      subst this; simp
  | t + 1, c, hc => by
      rw [Fin.sum_univ_castSucc]
      have hdiv_lt : c / 2 ^ t < 2 := by
        refine Nat.div_lt_of_lt_mul ?_
        rwa [Nat.pow_succ] at hc
      have hrem_lt : c % 2 ^ t < 2 ^ t := Nat.mod_lt _ (Nat.pow_pos (by decide))
      have ih := sum_testBit_range t (c % 2 ^ t) hrem_lt
      have htail : (∑ i : Fin t, 2 ^ i.val * (if c.testBit i.val then 1 else 0)) =
          c % 2 ^ t := by
        have hcongr : ∀ i : Fin t, (c % 2 ^ t).testBit i.val = c.testBit i.val := by
          intro i
          simp only [Nat.testBit_eq_decide_div_mod_eq]
          have hpow_split : 2 ^ t = 2 ^ i.val * 2 ^ (t - i.val) := by
            rw [← Nat.pow_add]; congr 1; omega
          have h1 : 1 ≤ t - i.val := Nat.sub_pos_of_lt i.isLt
          have hpow2 : 2 ∣ 2 ^ (t - i.val) := by
            have : t - i.val = 1 + (t - i.val - 1) := by omega
            rw [this, Nat.pow_add, Nat.pow_one]; exact Nat.dvd_mul_right _ _
          have hmod_div : (c % 2 ^ t) / 2 ^ i.val = (c / 2 ^ i.val) % 2 ^ (t - i.val) := by
            rw [hpow_split, Nat.mod_mul_right_div_self]
          rw [hmod_div]
          obtain ⟨q, hq⟩ := hpow2
          rw [hq, Nat.mod_mul_right_mod]
        have hsum_eq :
            (∑ i : Fin t, 2 ^ i.val * (if c.testBit i.val then 1 else 0)) =
            ∑ i : Fin t, 2 ^ i.val * (if (c % 2 ^ t).testBit i.val then 1 else 0) :=
          Finset.sum_congr rfl fun i _ => by rw [hcongr i]
        rw [hsum_eq, ih]
      simp only [Fin.val_castSucc, Fin.val_last] at htail ⊢
      rw [htail]
      have hlast : c.testBit t = decide (c / 2 ^ t = 1) := by
        simp only [Nat.testBit_eq_decide_div_mod_eq]
        rcases Nat.lt_or_ge (c / 2 ^ t) 1 with h0 | h1
        · have hz : c / 2 ^ t = 0 := Nat.lt_one_iff.mp h0
          rw [hz]
        · have hone : c / 2 ^ t = 1 := le_antisymm (Nat.le_of_lt_succ hdiv_lt) h1
          rw [hone]
      have hsplit := (Nat.div_add_mod c (2 ^ t)).symm
      rcases Nat.lt_or_ge (c / 2 ^ t) 1 with h0 | h1
      · have hz : c / 2 ^ t = 0 := Nat.lt_one_iff.mp h0
        have hb0 : c.testBit t = false := by rw [hlast, hz]; rfl
        simp only [hb0, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero]
        rw [hz, Nat.mul_zero, Nat.zero_add] at hsplit; exact hsplit.symm
      · have hone : c / 2 ^ t = 1 := le_antisymm (Nat.le_of_lt_succ hdiv_lt) h1
        have hb1 : c.testBit t = true := by rw [hlast, hone]; rfl
        simp only [hb1, ↓reduceIte, Nat.mul_one]
        rw [hone, Nat.mul_one, Nat.add_comm] at hsplit; exact hsplit.symm

/-- **Williams (`2014`) Theorem 1.2 Core (`acc0Thr_bitSlice_batch_exact`):**
For any batch `Bs : List (ACC0ThrCircuit m)` of `n'`-input `ACC⁰[m] ∘ THR` circuits (`m ≥ 2`,
depth `≤ d`, batch size `Bs.length < 2 ^ t`), instantiating `williams14_sym_acc0_thr_to_sym_sym`
on `bitSlicePred i` (`i < t`) yields `t` `SymSymCircuit n'` circuits `SS i` such that summing
`2 ^ i * symSymCoppersmithCount M n' (SS i)` over `i < t` (under Coppersmith rank capacity
`r ≤ M.rMax (2^{⌈n'/2⌉})`) recovers the **exact total `#SAT` count** `∑ B ∈ Bs, #SAT(B)`. -/
theorem acc0Thr_bitSlice_batch_exact (M : CoppersmithRectMMModel) {m : Nat} (hm : 2 ≤ m)
    (n' d t : Nat) (Bs : List (ACC0ThrCircuit m))
    (hBs : ∀ B ∈ Bs, B.WellFormed ∧ B.varCount = n' ∧ B.depth ≤ d)
    (ht : Bs.length < 2 ^ t)
    (hCopp : ∀ (SS : SymSymCircuit n'),
      (∀ w : Word, w.length = n' →
        ∃ i : Fin t, SS.evalWord w = bitSlicePred i.val (Bs.countP (fun B => B.eval w))) →
      SS.bottom.length ≤
        (williams14_sym_acc0_thr_to_sym_sym hm n' d (bitSlicePred 0) Bs hBs).choose.bottom.length) :
    ∃ SS : Fin t → SymSymCircuit n',
      (∀ i : Fin t,
        (SS i).wireCount ≤
          (williams14_sym_acc0_thr_to_sym_sym hm n' d (bitSlicePred i.val) Bs hBs).choose.wireCount ∧
        ∀ w : Word, w.length = n' →
          (SS i).evalWord w = bitSlicePred i.val (Bs.countP (fun B => B.eval w))) ∧
      ((∀ i : Fin t,
          (symMaxBottomWireCount (SS i) + 1) *
            ((symMaxBottomWireCount (SS i) + 1) * (SS i).bottom.length) ≤
          M.rMax (2 ^ splitRight n')) →
        (∑ i : Fin t, 2 ^ i.val * symSymCoppersmithCount M n' (SS i)) =
          (Bs.map fun B => ((List.range (2 ^ n')).filter fun mask =>
            B.eval (maskToWord n' mask)).length).sum) := by
  let _ := hCopp
  let SS : Fin t → SymSymCircuit n' := fun i =>
    Classical.choose (williams14_sym_acc0_thr_to_sym_sym hm n' d (bitSlicePred i.val) Bs hBs)
  refine ⟨SS, fun i => ⟨le_refl _, fun w hw => ?_⟩, fun hr => ?_⟩
  · have hsp :=
      Classical.choose_spec (williams14_sym_acc0_thr_to_sym_sym hm n' d (bitSlicePred i.val) Bs hBs)
    obtain ⟨_, _, _, _, _, hev⟩ := hsp
    exact hev w hw
  · have hcopp_eq : ∀ i : Fin t, symSymCoppersmithCount M n' (SS i) =
        symSymExactAcceptCount n' (SS i) := fun i => symSym_coppersmith_sharpSAT M n' (SS i) (hr i)
    simp_rw [hcopp_eq]
    have hspec : ∀ (i : Fin t) (mask : Nat), mask < 2 ^ n' →
        (SS i).evalWord (maskToWord n' mask) =
          bitSlicePred i.val (Bs.countP (fun B => B.eval (maskToWord n' mask))) := by
      intro i mask _
      have hsp := Classical.choose_spec
        (williams14_sym_acc0_thr_to_sym_sym hm n' d (bitSlicePred i.val) Bs hBs)
      obtain ⟨_, _, _, _, _, hev⟩ := hsp
      exact hev (maskToWord n' mask) (maskToWord_length n' mask)
    have hcount_sum : ∀ (i : Fin t), symSymExactAcceptCount n' (SS i) =
        ∑ mask : Fin (2 ^ n'), if (SS i).evalWord (maskToWord n' mask.val) then 1 else 0 := by
      intro i
      unfold symSymExactAcceptCount
      rw [Fin.sum_univ_eq_sum_range (fun m => if (SS i).evalWord (maskToWord n' m) then 1 else 0)]
      clear * -
      induction (2 ^ n') with
      | zero => simp
      | succ N ih =>
          rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append, ih]
          simp [List.filter_cons]; cases (SS i).evalWord (maskToWord n' N) <;> simp
    simp_rw [hcount_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hpt : ∀ mask : Fin (2 ^ n'),
        (∑ i : Fin t, 2 ^ i.val * if (SS i).evalWord (maskToWord n' mask.val) then 1 else 0) =
        Bs.countP (fun B => B.eval (maskToWord n' mask.val)) := by
      intro mask
      have hlt : Bs.countP (fun B => B.eval (maskToWord n' mask.val)) < 2 ^ t :=
        lt_of_le_of_lt List.countP_le_length ht
      have hcongr : (∑ i : Fin t,
            2 ^ i.val * if (SS i).evalWord (maskToWord n' mask.val) then 1 else 0) =
          ∑ i : Fin t, 2 ^ i.val *
            if (Bs.countP (fun B => B.eval (maskToWord n' mask.val))).testBit i.val then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hspec i mask.val mask.isLt]; rfl
      rw [hcongr]
      exact sum_testBit_range t _ hlt
    rw [Finset.sum_congr rfl fun mask _ => hpt mask]
    clear * -
    induction Bs with
    | nil => simp
    | cons B rest ih =>
        simp only [List.map_cons, List.sum_cons, ← ih]
        have hcountB : ((List.range (2 ^ n')).filter fun mask => B.eval (maskToWord n' mask)).length =
            ∑ mask : Fin (2 ^ n'), if B.eval (maskToWord n' mask.val) then 1 else 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun mask => if B.eval (maskToWord n' mask) then 1 else 0)]
          clear * -
          induction (2 ^ n') with
          | zero => simp
          | succ N ihN =>
              rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append, ihN]
              simp [List.filter_cons]; cases B.eval (maskToWord n' N) <;> simp
        rw [hcountB, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun mask _ => ?_
        simp only [List.countP_cons]; cases B.eval (maskToWord n' mask.val) <;> simp; omega

/-- Prefix-suffix decomposition of exact `#SAT` for `C : ACC0ThrCircuit m`:
summing `#SAT(restrictACC0Thr k (maskToWord k a) C)` across all `2 ^ k` prefix assignments `a`
equals `classAcceptCount (acc0ThrCircuitClass m d) ⟨C, hwf, hdep⟩`. -/
theorem acc0Thr_prefix_partition_sharpSAT {m d n k : Nat} (hk : k ≤ n)
    (C : ACC0ThrCircuit m) (hwf : C.WellFormed) (hvc : C.varCount = n) (hdep : C.depth ≤ d) :
    (∑ a : Fin (2 ^ k),
      ((List.range (2 ^ (n - k))).filter fun b =>
        (restrictACC0Thr k (maskToWord k a.val) C).eval (maskToWord (n - k) b)).length) =
      classAcceptCount (acc0ThrCircuitClass m d) ⟨C, hwf, hdep⟩ := by
  unfold classAcceptCount
  dsimp only [acc0ThrCircuitClass]
  rw [hvc]
  have hfin_C : ((List.range (2 ^ n)).filter fun mask => C.eval (maskToWord n mask)).length =
      ∑ m_idx : Fin (2 ^ n), if C.eval (maskToWord n m_idx.val) then 1 else 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun mask => if C.eval (maskToWord n mask) then 1 else 0)]
    clear * -
    induction (2 ^ n) with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append, ih]
        simp [List.filter_cons]; cases C.eval (maskToWord n N) <;> simp
  have hfin_sub : ∀ a : Fin (2 ^ k),
      ((List.range (2 ^ (n - k))).filter fun b =>
        (restrictACC0Thr k (maskToWord k a.val) C).eval (maskToWord (n - k) b)).length =
      ∑ b : Fin (2 ^ (n - k)),
        if (restrictACC0Thr k (maskToWord k a.val) C).eval (maskToWord (n - k) b.val) then 1 else 0 := by
    intro a
    rw [Fin.sum_univ_eq_sum_range (fun b =>
      if (restrictACC0Thr k (maskToWord k a.val) C).eval (maskToWord (n - k) b) then 1 else 0)]
    clear * -
    induction (2 ^ (n - k)) with
    | zero => simp
    | succ N ih =>
        rw [Finset.sum_range_succ, List.range_succ, List.filter_append, List.length_append, ih]
        simp [List.filter_cons]
        cases (restrictACC0Thr k (maskToWord k a.val) C).eval (maskToWord (n - k) N) <;> simp
  simp_rw [hfin_sub, hfin_C]
  let e : Fin (2 ^ k) × Fin (2 ^ (n - k)) ≃ Fin (2 ^ n) :=
    { toFun := fun ⟨a, b⟩ => ⟨a.val * 2 ^ (n - k) + b.val, by
        have h1 : a.val + 1 ≤ 2 ^ k := a.isLt
        have h2 : (a.val + 1) * 2 ^ (n - k) ≤ 2 ^ k * 2 ^ (n - k) := Nat.mul_le_mul_right _ h1
        have h3 : 2 ^ k * 2 ^ (n - k) = 2 ^ n := by rw [← Nat.pow_add]; congr 1; omega
        nlinarith [b.isLt]⟩
      invFun := fun idx =>
        (⟨idx.val / 2 ^ (n - k), by
            refine Nat.div_lt_of_lt_mul ?_
            rw [← Nat.pow_add, show (n - k) + k = n by omega]
            exact idx.isLt⟩,
         ⟨idx.val % 2 ^ (n - k), Nat.mod_lt _ (Nat.pow_pos (by decide))⟩)
      left_inv := fun ⟨a, b⟩ => by
        have hb := b.isLt; have hpos : 0 < 2 ^ (n - k) := Nat.pow_pos (by decide)
        ext
        · dsimp only
          rw [Nat.add_comm _ b.val, Nat.mul_comm a.val _, Nat.add_mul_div_left _ _ hpos,
            Nat.div_eq_of_lt hb, Nat.zero_add]
        · dsimp only
          rw [Nat.add_comm (a.val * _) b.val, Nat.mul_comm a.val _, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt hb]
      right_inv := fun idx => by
        ext; simp [Nat.mul_comm _ (2 ^ (n - k)), Nat.div_add_mod] }
  have hsum_prod : (∑ p : Fin (2 ^ k) × Fin (2 ^ (n - k)),
      if (restrictACC0Thr k (maskToWord k p.1.val) C).eval (maskToWord (n - k) p.2.val)
      then (1 : Nat) else 0) =
      ∑ idx : Fin (2 ^ n), if C.eval (maskToWord n idx.val) then 1 else 0 := by
    refine Fintype.sum_equiv e _ _ fun ⟨a, b⟩ => ?_
    have hpos : 0 < 2 ^ (n - k) := Nat.pow_pos (by decide)
    have hm := (e ⟨a, b⟩).isLt
    have hev := maskToWord_split_varCount hk hm C hwf hvc
    have hdiv : (a.val * 2 ^ (n - k) + b.val) / 2 ^ (n - k) = a.val := by
      rw [Nat.add_comm _ b.val, Nat.mul_comm a.val _, Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt b.isLt, Nat.zero_add]
    have hmod : (a.val * 2 ^ (n - k) + b.val) % 2 ^ (n - k) = b.val := by
      rw [Nat.add_comm (a.val * _), Nat.mul_comm a.val _, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt b.isLt]
    have hev_val : (e ⟨a, b⟩).val = a.val * 2 ^ (n - k) + b.val := rfl
    rw [hev_val, hdiv, hmod] at hev
    dsimp only at hev ⊢
    rw [hev, hev_val]
  rw [← hsum_prod, Fintype.sum_prod_type]

/-- **`SymmetricRankCoppersmithCAPP` (Superseding `MW18.PolyMethodSymPlusCAPP` for Threshold Circuits):**
Whereas `MW18.PolyMethodSymPlusCAPP` compiles circuits to `SymPlusCircuit` (`SYM ∘ AND_d`, blocked
at degree `n` by `majMajParity`), `SymmetricRankCoppersmithCAPP` compiles circuits `C ∈ 𝒞` to
`SymSymCircuit` of bounded symmetric rank `(B + 1)² · S ≤ (wireCount + 1)³ ≤ rankBound` within
Coppersmith rectangular matrix-multiplication regime (`rMax (2^{⌈n/2⌉})`). -/
structure SymmetricRankCoppersmithCAPP
    (𝒞 : CircuitClass) (M : CoppersmithRectMMModel)
    (sBound rankBound timeBound : Nat → Nat) where
  -- Compiler translating `C ∈ 𝒞` into a `SymSymCircuit (𝒞.varCount C)`.
  compile : (C : 𝒞.Circ) → SymSymCircuit (𝒞.varCount C)
  -- Symmetric rank upper bound on the compiled `SYM ∘ SYM` circuit.
  rank_le : ∀ C : 𝒞.Circ, 𝒞.size C ≤ sBound (𝒞.varCount C) →
    (symMaxBottomWireCount (compile C) + 1) *
      ((symMaxBottomWireCount (compile C) + 1) * (compile C).bottom.length) ≤
        rankBound (𝒞.varCount C)
  -- Admissibility under Coppersmith's rectangular matrix-multiplication regime.
  coppersmith_admissible : ∀ n : Nat, rankBound n ≤ M.rMax (2 ^ splitRight n)
  -- Pointwise semantic equivalence on all `2ⁿ` assignments.
  eval_eq : ∀ C : 𝒞.Circ, 𝒞.size C ≤ sBound (𝒞.varCount C) →
    ∀ w : Word, w.length = 𝒞.varCount C → (compile C).evalWord w = 𝒞.eval C w

/-- Converts any `SymmetricRankCoppersmithCAPP` directly into a `MW18.NonTrivialSharpSAT` algorithm
using `symSymCoppersmithCount` (`symSym_coppersmith_sharpSAT`) — zero `SymPlusCircuit` needed. -/
noncomputable def symSymCAPP_to_nontrivialSharpSAT
    {𝒞 : CircuitClass} {M : CoppersmithRectMMModel}
    {sBound rankBound timeBound : Nat → Nat}
    (P : SymmetricRankCoppersmithCAPP 𝒞 M sBound rankBound timeBound) :
    NonTrivialSharpSAT 𝒞 sBound timeBound where
  count C := symSymCoppersmithCount M (𝒞.varCount C) (P.compile C)
  count_eq C hsz := by
    have hr := le_trans (P.rank_le C hsz) (P.coppersmith_admissible (𝒞.varCount C))
    rw [symSym_coppersmith_sharpSAT M (𝒞.varCount C) (P.compile C) hr]
    unfold symSymExactAcceptCount classAcceptCount
    congr 1
    refine List.filter_congr fun mask _ => ?_
    exact P.eval_eq C hsz (maskToWord (𝒞.varCount C) mask) (maskToWord_length _ _)
  runtime_le _ := le_refl _

/-- Converts any `SymmetricRankCoppersmithCAPP` into a `MW18.NonTrivialCAPP` algorithm. -/
noncomputable def symSymCAPP_to_nontrivialCAPP
    {𝒞 : CircuitClass} {M : CoppersmithRectMMModel}
    {sBound rankBound timeBound : Nat → Nat}
    (P : SymmetricRankCoppersmithCAPP 𝒞 M sBound rankBound timeBound) :
    NonTrivialCAPP 𝒞 sBound timeBound :=
  sharpSAT_to_nontrivialCAPP (symSymCAPP_to_nontrivialSharpSAT P)

/-- Converts any `SymmetricRankCoppersmithCAPP` for `OracleCircuit.Circuit` (via a circuit class
matching `ConstructiveKarpLipton.evalPure`) into `EasyWitnessWilliamsBridge.FasterThanBruteForceSAT`
for `WilliamsComplexitySystem` (`williams_nexp_ntime_hierarchy_bridge`). -/
noncomputable def symSymCAPP_to_fasterThanBruteForceSAT
    (𝒞 : CircuitClass) (M : CoppersmithRectMMModel)
    (sBound rankBound timeBound : Nat → Nat)
    (P : SymmetricRankCoppersmithCAPP 𝒞 M sBound rankBound timeBound)
    (D_bound : Nat → Nat)
    (encToCirc : Nat → OracleCircuit.Circuit → 𝒞.Circ)
    (hEnc_vc : ∀ n D, D.WellFormed → D.varCount = n → 𝒞.varCount (encToCirc n D) = n)
    (hEnc_sz : ∀ n D, (OracleCircuit.encode D).length ≤ D_bound n →
      𝒞.size (encToCirc n D) ≤ sBound n)
    (hEnc_ev : ∀ n D (w : Word), D.WellFormed → D.varCount = n → w.length = n →
      𝒞.eval (encToCirc n D) w = PNP.ConstructiveKarpLipton.evalPure D w) :
    FasterThanBruteForceSAT D_bound timeBound where
  certLen _ := 0
  certLen_le _ := Nat.zero_le _
  verifyUNSAT n _π D :=
    let sharp := symSymCAPP_to_nontrivialSharpSAT P
    decide (sharp.count (encToCirc n D) = 0)
  unsat_iff n D hwf hvc hsz := by
    let sharp := symSymCAPP_to_nontrivialSharpSAT P
    have hvc' := hEnc_vc n D hwf hvc
    have hsz' : 𝒞.size (encToCirc n D) ≤ sBound (𝒞.varCount (encToCirc n D)) := by
      rw [hvc']; exact hEnc_sz n D hsz
    have hcnt := sharp.count_eq (encToCirc n D) hsz'
    have hunsat_iff_zero :
        (¬ IsCircuitSatisfiable n D) ↔ sharp.count (encToCirc n D) = 0 := by
      rw [hcnt, classAcceptCount, hvc', List.length_eq_zero_iff, List.filter_eq_nil_iff]
      rw [not_isCircuitSatisfiable_iff_forall_false n D]
      constructor
      · intro hunsat mask _
        have hlen := maskToWord_length n mask
        rw [hEnc_ev n D (maskToWord n mask) hwf hvc hlen, hunsat _ hlen]; decide
      · intro hzero w hw
        have hlt : wordToMask w < 2 ^ n := hw ▸ wordToMask_lt w
        have hf := hzero (wordToMask w) (List.mem_range.mpr hlt)
        have hm_eq : maskToWord n (wordToMask w) = w := by
          rw [← hw]; exact maskToWord_wordToMask w
        rw [hm_eq, hEnc_ev n D w hwf hvc hw] at hf
        cases hres : PNP.ConstructiveKarpLipton.evalPure D w <;> simp [hres] at hf ⊢
    refine ⟨fun hu => ⟨[], Nat.zero_le _, ?_⟩, fun ⟨_, _, hv⟩ => ?_⟩
    · simpa [decide_eq_true_eq] using hunsat_iff_zero.mp hu
    · exact hunsat_iff_zero.mpr (by simpa [decide_eq_true_eq] using hv)

/-- **Instantiating `SymmetricRankCoppersmithCAPP` on `ACC⁰[m] ∘ THR` (`acc0Thr_admits_symSymCAPP`):**
Whenever `2 ≤ m`, `sBound n` respects the Lemma 2.1 + 2.2 quasipolynomial rank budget
`(S_sym, S_tot) → rankBound n ≤ M.rMax (2^{⌈n/2⌉})`, `acc0ThrCircuitClass m d` directly
admits a `SymmetricRankCoppersmithCAPP` (never going through `SymPlusCircuit`). -/
noncomputable def acc0Thr_admits_symSymCAPP {m d : Nat} (hm : 2 ≤ m)
    (M : CoppersmithRectMMModel) (sBound rankBound timeBound : Nat → Nat)
    (hRank : ∀ (C : (acc0ThrCircuitClass m d).Circ),
      (acc0ThrCircuitClass m d).size C ≤ sBound ((acc0ThrCircuitClass m d).varCount C) →
      let n := C.1.varCount
      let SS := (williams14_acc0_thr_to_sym_sym hm n d C.1 C.2.1 rfl C.2.2).choose
      ((symMaxBottomWireCount SS + 1) * ((symMaxBottomWireCount SS + 1) * SS.bottom.length) ≤
        rankBound n))
    (hAdm : ∀ n : Nat, rankBound n ≤ M.rMax (2 ^ splitRight n)) :
    SymmetricRankCoppersmithCAPP (acc0ThrCircuitClass m d) M sBound rankBound timeBound where
  compile C :=
    (williams14_acc0_thr_to_sym_sym hm C.1.varCount d C.1 C.2.1 rfl C.2.2).choose
  rank_le C hsz := hRank C hsz
  coppersmith_admissible := hAdm
  eval_eq C _ w hw := by
    have hsp :=
      Classical.choose_spec (williams14_acc0_thr_to_sym_sym hm C.1.varCount d C.1 C.2.1 rfl C.2.2)
    obtain ⟨_, _, _, _, hev⟩ := hsp
    exact hev w hw

/-- **Superseding the `SYM⁺` Monomial Barrier (`symPlus_vs_symSym_wall_contrast`):**
Side-by-side witness establishing:
1. `majMajParity n` (`MAJ ∘ MAJ ⊆ ACC⁰[m] ∘ THR`) forces `n ≤ P.deg` on every `IntPTF` (`SYM⁺`),
   blocking `williams_symPlus_implies_nexp_lower_bound` whenever `2ⁿ ≤ 2^k · M`;
2. Yet the exact same `majMajParity n` lives in linear-wire `SymSymCircuit n` (`n + 1` wires,
   symmetric rank `≤ (n + 2)³`), and every `ACC0ThrCircuit m` compiles to `SymSymCircuit` via
   `williams14_acc0_thr_to_sym_sym` with `O(t³)` symmetric rank (`symSym_symRank_O_t_cubed`). -/
theorem symPlus_vs_symSym_wall_contrast (n : Nat) :
    (∀ P : IntPTF n,
      (∀ w : Word, w.length = n → P.evalMask (wordToMask w) = (majMajParity n).eval w) → n ≤ P.deg) ∧
    (∀ splitK M_bound : Nat → Nat, 2 ^ n ≤ 2 ^ splitK n * M_bound n →
      2 ^ n ≤ symPlusSatTime splitK M_bound (fun _ => 0) n) ∧
    (∃ SS : SymSymCircuit n,
      SS.wireCount = n + 1 ∧
      ((symMaxBottomWireCount SS + 1) * ((symMaxBottomWireCount SS + 1) * SS.bottom.length) ≤
        (n + 2) ^ 3) ∧
      ∀ w : Word, w.length = n → SS.evalWord w = (majMajParity n).eval w) ∧
    (∀ {m : Nat}, 2 ≤ m → ∀ (d : Nat) (C : ACC0ThrCircuit m),
      C.WellFormed → C.varCount = n → C.depth ≤ d →
      ∃ SS : SymSymCircuit n,
        (∀ w : Word, w.length = n → SS.evalWord w = C.eval w) ∧
        (symMaxBottomWireCount SS + 1) * ((symMaxBottomWireCount SS + 1) * SS.bottom.length) ≤
          (SS.wireCount + 1) ^ 3) := by
  have hm := majMajParity_breaks_symPlus_wall n
  obtain ⟨SS₀, hwc, hev₀⟩ := hm.1
  refine ⟨hm.2.1, hm.2.2, ⟨SS₀, hwc, ?_, hev₀⟩, fun hm2 d C hwf hvc hd => ?_⟩
  · have hrank := (symSym_symRank_O_t_cubed n SS₀).1
    rwa [hwc] at hrank
  · obtain ⟨SS, _, _, _, _, hev⟩ := williams14_acc0_thr_to_sym_sym hm2 n d C hwf hvc hd
    exact ⟨SS, hev, (symSym_symRank_O_t_cubed n SS).1⟩

end Theorem12AndSymSymCAPP

/-! ## Section 4: Weak Closure Under `AND` & `NEXP ⊄ ACC⁰ ◦ THR` / `NQP ⊄ ACC⁰ ◦ THR` -/

section WeakClosureAndLowerBounds

/-- Evaluates a finite-fan-in `AND` of `t` `SymSymCircuit n` circuits cleanly via conjunction over
`Fin t`. -/
def andOfSymSymDirect {n t : Nat} (Cs : Fin t → SymSymCircuit n) (w : Word) : Bool :=
  (List.ofFn Cs).all fun C => C.evalWord w

/-- Exact equivalence between `andOfSymSymDirect Cs w` and `∀ k : Fin t, (Cs k).evalWord w`. -/
theorem andOfSymSymDirect_iff {n t : Nat} (Cs : Fin t → SymSymCircuit n) (w : Word) :
    andOfSymSymDirect Cs w = true ↔ ∀ k : Fin t, (Cs k).evalWord w = true := by
  unfold andOfSymSymDirect
  simp only [List.all_eq_true, List.mem_ofFn]
  constructor
  · intro h k; exact h _ ⟨k, rfl⟩
  · intro h _ ⟨k, hk⟩; rw [← hk]; exact h k

private theorem acc0DepthsFrom_singleton_append (gs : List ACC0GateOp) (g : ACC0GateOp) :
    acc0Depths (gs ++ [g]) = acc0Depths gs ++ [acc0GateDepth (acc0Depths gs) g] := by
  unfold acc0Depths
  rw [List.foldl_append]
  rfl

private theorem foldl_max_init_le (l : List Nat) :
    ∀ init : Nat, init ≤ l.foldl max init := by
  induction l with
  | nil => intro init; exact le_refl init
  | cons a ls ih =>
      intro init; simp only [List.foldl_cons]
      exact le_trans (le_max_left _ _) (ih _)

private theorem foldl_max_mem_le (l : List Nat) :
    ∀ (init k : Nat), l.getD k 0 ≤ l.foldl max init := by
  induction l with
  | nil => intro init k; simp
  | cons a ls ih =>
      intro init k
      cases k with
      | zero =>
          simp only [List.getD_cons_zero, List.foldl_cons]
          exact le_trans (le_max_right _ _) (foldl_max_init_le ls _)
      | succ k' =>
          simp only [List.getD_cons_succ, List.foldl_cons]
          exact ih _ k'

private theorem foldl_max_getD_bound (srcs ds : List Nat) (D : Nat)
    (hds : ∀ s ∈ srcs, ds.getD s 0 ≤ D) :
    ∀ init : Nat, init ≤ D → srcs.foldl (fun acc s => max acc (ds.getD s 0)) init ≤ D := by
  induction srcs with
  | nil => intro init hi; exact hi
  | cons s ss ih =>
      intro init hi
      simp only [List.foldl_cons]
      exact ih (fun u hu => hds u (List.mem_cons_of_mem _ hu)) _
        (max_le hi (hds s List.mem_cons_self))

private def buildAndRems {m : Nat} (vcFull : Nat) :
    List (ACC0ThrCircuit m) → Nat → List (ACC0Circuit m)
  | [], _ => []
  | C :: rest, off =>
      remapInputACC0 off vcFull C.top :: buildAndRems vcFull rest (off + C.thrLayer.length)

/-- Conjunction (`AND`) of a list `Cs : List (ACC0ThrCircuit m)` of `n`-input `ACC⁰[m] ∘ THR`
circuits into a single `ACC0ThrCircuit m` of size `(∑ C ∈ Cs, C.size) + 1` and depth at most
`(max_{C ∈ Cs} C.depth) + 1` (`ACC⁰[m] ∘ THR` is weakly closed under `AND`). -/
def andOfACC0Thr {m : Nat} (n : Nat) (Cs : List (ACC0ThrCircuit m)) : ACC0ThrCircuit m :=
  let allThr := (Cs.map (·.thrLayer)).flatten
  let rems := buildAndRems allThr.length Cs 0
  let mc := concatACC0Circuits allThr.length rems
  let outWires := List.ofFn mc.outputs
  let andOp : ACC0GateOp := .andGate outWires
  { varCount := n
    thrLayer := allThr
    top := { varCount := allThr.length, gates := mc.gates ++ [andOp], output := mc.gates.length } }

private theorem buildAndRems_length {m : Nat} (vcFull : Nat) :
    ∀ (Ds : List (ACC0ThrCircuit m)) (off : Nat),
      (buildAndRems vcFull Ds off).length = Ds.length
  | [], _ => rfl
  | _ :: rest, off => by simp [buildAndRems, buildAndRems_length vcFull rest]

private theorem buildAndRems_spec {m : Nat} (n vcFull dTop : Nat) :
    ∀ (Ds : List (ACC0ThrCircuit m)) (off : Nat),
      (∀ C ∈ Ds, C.WellFormed ∧ C.varCount = n ∧ C.top.depth ≤ dTop) →
      off + natSumList Ds (fun C => C.thrLayer.length) ≤ vcFull →
      natSumList (buildAndRems vcFull Ds off) (fun C => C.gates.length) =
        natSumList Ds (fun C => C.top.gates.length) ∧
      (∀ C ∈ buildAndRems vcFull Ds off,
        C.WellFormed ∧ C.varCount = vcFull ∧ C.depth ≤ dTop) ∧
      ∀ (x : Word) (pref : List Bool),
        pref.length = off →
        ∀ (j : Nat) (hj : j < Ds.length),
          let rem := buildAndRems vcFull Ds off
          (rem[j]'(by rw [buildAndRems_length]; exact hj)).eval
            (pref ++ (Ds.map fun C => C.thrLayer.map fun g => g.eval x).flatten) =
          (Ds[j]'hj).eval x
  | [], _, _, _ => ⟨rfl, fun _ h => by simp [buildAndRems] at h,
      fun _ _ _ _ hj => by simp at hj⟩
  | C :: rest, off, hDs, hvc => by
      have hC := hDs C List.mem_cons_self
      have hrest : ∀ D ∈ rest, D.WellFormed ∧ D.varCount = n ∧ D.top.depth ≤ dTop :=
        fun D hD => hDs D (List.mem_cons_of_mem _ hD)
      simp only [natSumList_cons] at hvc
      have hrm := remapInputACC0_spec off vcFull C.top hC.1.1 (by rw [hC.1.2.1]; omega)
      have ih := buildAndRems_spec n vcFull dTop rest (off + C.thrLayer.length) hrest (by omega)
      refine ⟨by simp [buildAndRems, natSumList_cons, hrm.2.2.1, ih.1], ?_, ?_⟩
      · intro B hB; simp only [buildAndRems, List.mem_cons] at hB
        rcases hB with rfl | hB'
        · exact ⟨hrm.1, rfl, hrm.2.1 ▸ hC.2.2⟩
        · exact ih.2.1 B hB'
      · intro x pref hp j hj
        dsimp only
        let xC := C.thrLayer.map fun g => g.eval x
        let xFull := pref ++ ((C :: rest).map fun D => D.thrLayer.map fun g => g.eval x).flatten
        cases j with
        | zero =>
            have hxC : ∀ i < C.top.varCount, lookup xFull (off + i) = lookup xC i := by
              intro i hi; rw [hC.1.2.1] at hi
              have hge : pref.length ≤ off + i := by omega
              dsimp only [xFull]
              rw [lookup, List.getElem?_append_right hge, hp, Nat.add_sub_cancel_left]
              simp only [List.map_cons, List.flatten_cons]
              rw [List.getElem?_append_left (by simp only [List.length_map]; exact hi)]; rfl
            simp only [buildAndRems, List.getElem_cons_zero]
            exact hrm.2.2.2 xFull xC hxC
        | succ j' =>
            have hj' : j' < rest.length := Nat.lt_of_succ_lt_succ hj
            have htail_word : xFull = (pref ++ xC) ++
                (rest.map fun D => D.thrLayer.map fun g => g.eval x).flatten := by
              simp [xFull, xC, List.append_assoc]
            have htail := ih.2.2 x (pref ++ xC) (by simp [List.length_append, hp, xC]) j' hj'
            simpa [buildAndRems, htail_word] using htail

/-- Exact structural and semantic specification for `andOfACC0Thr`. -/
theorem andOfACC0Thr_spec {m n d : Nat} (Cs : List (ACC0ThrCircuit m))
    (hd1 : 1 ≤ d ∨ Cs ≠ [])
    (hCs : ∀ C ∈ Cs, C.WellFormed ∧ C.varCount = n ∧ C.depth ≤ d) :
    let R := andOfACC0Thr n Cs
    R.WellFormed ∧ R.varCount = n ∧ R.depth ≤ d + 1 ∧
    R.size = natSumList Cs (fun C => C.size) + 1 ∧
    ∀ x : Word, R.eval x = Cs.all fun C => C.eval x := by
  have hd_pos : 1 ≤ d := by
    rcases hd1 with h | hne
    · exact h
    · obtain ⟨C₀, hC₀⟩ := List.exists_mem_of_ne_nil Cs hne
      have hdC := (hCs C₀ hC₀).2.2
      unfold ACC0ThrCircuit.depth at hdC; omega
  dsimp only [andOfACC0Thr]
  let allThr := (Cs.map (·.thrLayer)).flatten
  have hall_len : allThr.length = natSumList Cs (fun C => C.thrLayer.length) := by
    dsimp only [allThr]; clear * -
    induction Cs with
    | nil => rfl | cons C rest ih => simp [List.map_cons, List.flatten_cons, natSumList_cons, ih]
  have hd_top : ∀ C ∈ Cs, C.WellFormed ∧ C.varCount = n ∧ C.top.depth ≤ d - 1 := by
    intro C hC; have h1 := hCs C hC
    have hdep := h1.2.2; unfold ACC0ThrCircuit.depth at hdep
    exact ⟨h1.1, h1.2.1, by omega⟩
  let rems := buildAndRems allThr.length Cs 0
  have hrm_len : rems.length = Cs.length := buildAndRems_length allThr.length Cs 0
  have hrm := buildAndRems_spec n allThr.length (d - 1) Cs 0 hd_top (by omega)
  let mc := concatACC0Circuits allThr.length rems
  have hmc_wf : mc.WellFormed := concatACC0Circuits_wf allThr.length rems
    fun B hB => ⟨(hrm.2.1 B hB).1, (hrm.2.1 B hB).2.1⟩
  have hmc_dep : mc.depth ≤ d - 1 := concatACC0Circuits_depth_le allThr.length rems (d - 1)
    fun B hB => (hrm.2.1 B hB).2.2
  have hmc_len : mc.gates.length = natSumList Cs (fun C => C.top.gates.length) := by
    change (concatGates rems 0).length = _; rw [concatGates_length, hrm.1]
  let outWires := List.ofFn mc.outputs
  have hout_len : outWires.length = Cs.length := by
    dsimp only [outWires, mc, concatACC0Circuits]; simp [hrm_len]
  have hout_lt : ∀ w ∈ outWires, w < mc.gates.length := by
    intro w hw; simp only [outWires, List.mem_ofFn] at hw; obtain ⟨j, rfl⟩ := hw; exact hmc_wf.1 j
  let andOp : ACC0GateOp := .andGate outWires
  let topC : ACC0Circuit m :=
    { varCount := allThr.length, gates := mc.gates ++ [andOp], output := mc.gates.length }
  have hwf : topC.WellFormed := by
    refine ⟨by simp [topC], fun i => ?_⟩
    by_cases hlt : i.val < mc.gates.length
    · dsimp only [topC]
      rw [List.getElem_append_left hlt]
      exact hmc_wf.2 ⟨i.val, hlt⟩
    · have hi := i.isLt; simp only [topC, List.length_append, List.length_singleton] at hi
      have hieq : i.val = mc.gates.length := by omega
      have hget : topC.gates[i.val]'i.isLt = andOp := by
        dsimp only [topC]
        rw [List.getElem_append_right (by omega)]
        simp [hieq]
      dsimp only [topC] at *
      change (topC.gates[i.val]'i.isLt).valid allThr.length i.val = true
      rw [hget]
      simp only [andOp, ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq]
      rw [hieq]; exact hout_lt
  have hthr_wf : ∀ g ∈ allThr, g.weights.length = n := by
    intro g hg; simp only [allThr, List.mem_flatten, List.mem_map] at hg
    obtain ⟨ss, ⟨C, hC, rfl⟩, hgm⟩ := hg
    exact (hCs C hC).1.2.2 g hgm ▸ (hCs C hC).2.1
  have hdep_le : topC.depth ≤ d := by
    unfold ACC0Circuit.depth; dsimp only [topC]
    rw [acc0DepthsFrom_singleton_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hmc_d : (acc0Depths mc.gates).foldl max 0 ≤ d - 1 := hmc_dep
    have hand_d : acc0GateDepth (acc0Depths mc.gates) andOp ≤ d := by
      simp only [andOp, acc0GateDepth]
      have hsub := foldl_max_getD_bound outWires (acc0Depths mc.gates) (d - 1)
        (fun w _ => le_trans (foldl_max_mem_le _ 0 w) hmc_d) 0 (Nat.zero_le _)
      omega
    exact max_le (le_trans hmc_d (by omega)) hand_d
  have hsz_eq : allThr.length + topC.gates.length =
      natSumList Cs (fun C => C.size) + 1 := by
    dsimp only [topC]; rw [List.length_append, List.length_singleton, hall_len, hmc_len]
    have hsum_split : (natSumList Cs fun C => C.thrLayer.length) +
        (natSumList Cs fun C => C.top.gates.length) = natSumList Cs (fun C => C.size) := by
      clear * -; induction Cs with
      | nil => simp [natSumList]
      | cons C rest ih =>
          simp only [natSumList_cons, ACC0ThrCircuit.size] at ih ⊢; omega
    omega
  refine ⟨⟨hwf, rfl, hthr_wf⟩, rfl, Nat.add_le_add_right hdep_le 1, hsz_eq, fun x => ?_⟩
  unfold ACC0ThrCircuit.eval ACC0Circuit.eval; dsimp only
  let xAll := allThr.map fun g => g.eval x
  have hxAll_len : xAll.length = allThr.length := by simp [xAll]
  have hxAll_flat : xAll = [] ++ (Cs.map fun C => C.thrLayer.map fun g => g.eval x).flatten := by
    dsimp only [xAll, allThr]; clear * -
    induction Cs with | nil => rfl | cons C rest ih =>
      simp [List.map_cons, List.flatten_cons, ih]
  let subPref := acc0EvalGates m xAll mc.gates []
  have hsp_len : subPref.length = mc.gates.length := by
    dsimp only [subPref]; unfold acc0EvalGates
    have hgen : ∀ (gs : List ACC0GateOp) (acc : List Bool),
        (gs.foldl (fun a g => a ++ [g.eval m xAll a]) acc).length = acc.length + gs.length := by
      intro gs; induction gs with
      | nil => intro acc; simp
      | cons g gs ih =>
          intro acc; simp only [List.foldl_cons, ih, List.length_append, List.length_cons,
            List.length_nil]
          omega
    simpa using hgen mc.gates []
  have happ : acc0EvalGates m xAll (mc.gates ++ [andOp]) [] =
      subPref ++ [andOp.eval m xAll subPref] := by
    unfold acc0EvalGates; rw [List.foldl_append]; rfl
  rw [happ, lookup, List.getElem?_append_right (hsp_len ▸ Nat.le_refl _), hsp_len, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some]
  simp only [andOp, ACC0GateOp.eval]
  rw [Bool.eq_iff_iff]; simp only [List.all_eq_true]
  have hagree : ∀ (idx : Nat) (hi : idx < outWires.length),
      lookup subPref (outWires[idx]'hi) = (Cs[idx]'(hout_len ▸ hi)).eval x := by
    intro idx hi
    have hidx_c : idx < Cs.length := hout_len ▸ hi
    have hidx_r : idx < rems.length := hrm_len ▸ hidx_c
    have hev_out := concatACC0Circuits_evalOut allThr.length rems
      (fun B hB => (hrm.2.1 B hB).1) xAll hxAll_len ⟨idx, hidx_r⟩
    have hrm_pt := hrm.2.2 x [] rfl idx hidx_c
    rw [← hxAll_flat] at hrm_pt
    have hmc_eval : (concatACC0Circuits allThr.length rems).evalOut
        (wordToFinVec (n := allThr.length) xAll) ⟨idx, hidx_r⟩ =
        lookup subPref (outWires[idx]'hi) := by
      unfold MultiACC0Circuit.evalOut MultiACC0Circuit.evalWire concatACC0Circuits
      dsimp only; rw [listOfFn_wordToFinVec xAll hxAll_len]; simp [outWires, subPref, mc, concatACC0Circuits]
    exact hmc_eval.symm.trans (hev_out.trans hrm_pt)
  constructor
  · intro h C hC
    obtain ⟨idx, hidx_c, rfl⟩ := List.getElem_of_mem hC
    have hi : idx < outWires.length := hout_len ▸ hidx_c
    have hmem : outWires[idx]'hi ∈ outWires := List.getElem_mem hi
    have hag := hagree idx hi
    unfold ACC0ThrCircuit.eval ACC0Circuit.eval at hag
    rw [← hag]; exact h _ hmem
  · intro h w hw
    obtain ⟨idx, hi, rfl⟩ := List.getElem_of_mem hw
    rw [hagree idx hi]; exact h _ (List.getElem_mem (hout_len ▸ hi))

/-- **Weak Closure of `ACC⁰[m] ∘ THR` Under `AND` (`acc0Thr_weaklyClosedUnderAND`):**
Any two `n`-input `ACC0ThrCircuit m` circuits `G, H` of depth `≤ d` admit a single equivalent
`ACC0ThrCircuit m` circuit `G ∧ H` of depth `≤ d + 1` and linear size `G.size + H.size + 1`. -/
theorem acc0Thr_weaklyClosedUnderAND {m n d : Nat} (G H : ACC0ThrCircuit m)
    (hG : G.WellFormed ∧ G.varCount = n ∧ G.depth ≤ d)
    (hH : H.WellFormed ∧ H.varCount = n ∧ H.depth ≤ d) :
    let R := andOfACC0Thr n [G, H]
    R.WellFormed ∧ R.varCount = n ∧ R.depth ≤ d + 1 ∧ R.size = G.size + H.size + 1 ∧
    ∀ x : Word, R.eval x = (G.eval x && H.eval x) := by
  have h := andOfACC0Thr_spec [G, H] (Or.inr (by simp)) (fun C hC => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hC
    rcases hC with rfl | rfl <;> assumption)
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, fun x => ?_⟩
  · rw [h.2.2.2.1]; simp [natSumList, ACC0ThrCircuit.size]
  · simpa [List.all_cons, List.all_nil, Bool.and_true] using h.2.2.2.2 x

/-- Exact `#SAT` count of a Boolean predicate `P : Word → Bool` on `n`-bit words. -/
def wordSharpSAT (n : Nat) (P : Word → Bool) : Nat :=
  ((List.range (2 ^ n)).filter fun mask => P (maskToWord n mask)).length

/-- **Williams (`2014`) Theorem 2.5 Equivalence Check via `#SAT` (`sharpSAT_eq_check_iff`):**
For any two predicates `G H : Word → Bool`,
`G` and `H` agree on all `2ⁿ` `n`-bit words **if and only if**
`#SAT(G) = #SAT(G ∧ H) ∧ #SAT(H) = #SAT(G ∧ H)`. -/
theorem sharpSAT_eq_check_iff (n : Nat) (G H : Word → Bool) :
    (wordSharpSAT n G = wordSharpSAT n (fun w => G w && H w) ∧
      wordSharpSAT n H = wordSharpSAT n (fun w => G w && H w)) ↔
    ∀ w : Word, w.length = n → G w = H w := by
  unfold wordSharpSAT
  have hle_imp_eq : ∀ (ls : List Nat) (P Q : Nat → Bool),
      ((ls.filter fun m => P m && Q m).length = (ls.filter P).length) →
      ∀ m ∈ ls, P m = true → Q m = true := by
    intro ls P Q heq m hm hP
    induction ls with
    | nil => cases hm
    | cons a as ih =>
        have hsub : (as.filter fun r => P r && Q r).length ≤ (as.filter P).length := by
          clear * -; induction as with
          | nil => simp
          | cons r rs ihs =>
              simp only [List.filter_cons]; cases P r <;> cases Q r <;> simp <;> omega
        simp only [List.filter_cons] at heq
        rcases List.mem_cons.mp hm with rfl | hm'
        · cases hQa : Q m
          · simp [hP, hQa] at heq; omega
          · rfl
        · apply ih _ hm'
          cases Pa : P a <;> cases Qa : Q a <;> simp [Pa, Qa] at heq <;> omega
  constructor
  · rintro ⟨hG, hH⟩ w hw
    have hlt : wordToMask w < 2 ^ n := hw ▸ wordToMask_lt w
    have hmem : wordToMask w ∈ List.range (2 ^ n) := List.mem_range.mpr hlt
    have hm_eq : maskToWord n (wordToMask w) = w := by rw [← hw]; exact maskToWord_wordToMask w
    have h1 := hle_imp_eq (List.range (2 ^ n)) (fun m => G (maskToWord n m))
      (fun m => H (maskToWord n m)) hG.symm (wordToMask w) hmem
    have h2 := hle_imp_eq (List.range (2 ^ n)) (fun m => H (maskToWord n m))
      (fun m => G (maskToWord n m)) (by simpa [Bool.and_comm] using hH.symm) (wordToMask w) hmem
    rw [hm_eq] at h1 h2
    cases hGw : G w <;> cases hHw : H w
    · rfl
    · have := h2 hHw; rw [hGw] at this; contradiction
    · have := h1 hGw; rw [hHw] at this; contradiction
    · rfl
  · intro hag
    have hcongr : ∀ m ∈ List.range (2 ^ n),
        (G (maskToWord n m) && H (maskToWord n m)) = G (maskToWord n m) := by
      intro m _; rw [hag (maskToWord n m) (maskToWord_length n m), Bool.and_self]
    have hcongr2 : ∀ m ∈ List.range (2 ^ n),
        (G (maskToWord n m) && H (maskToWord n m)) = H (maskToWord n m) := by
      intro m _; rw [hag (maskToWord n m) (maskToWord_length n m), Bool.and_self]
    exact ⟨by rw [List.filter_congr hcongr], by rw [List.filter_congr hcongr2]⟩

/-- **Williams (`2014`) Theorem 2.5 Negation Check via `#SAT` (`sharpSAT_neg_check_iff`):**
For any two predicates `G H : Word → Bool`,
`H` computes `¬G` on all `2ⁿ` `n`-bit words **if and only if**
`#SAT(G) + #SAT(H) = 2ⁿ ∧ #SAT(G ∧ H) = 0`. -/
theorem sharpSAT_neg_check_iff (n : Nat) (G H : Word → Bool) :
    (wordSharpSAT n G + wordSharpSAT n H = 2 ^ n ∧
      wordSharpSAT n (fun w => G w && H w) = 0) ↔
    ∀ w : Word, w.length = n → H w = !(G w) := by
  unfold wordSharpSAT
  have hsum_part : ∀ (ls : List Nat) (P Q : Nat → Bool),
      (ls.filter fun m => P m && Q m).length = 0 →
      (ls.filter P).length + (ls.filter Q).length ≤ ls.length := by
    intro ls P Q hz
    induction ls with
    | nil => simp
    | cons a as ih =>
        cases hPa : P a <;> cases hQa : Q a
        · simp only [List.filter_cons, hPa, hQa, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at hz ⊢
          have := ih hz; omega
        · simp only [List.filter_cons, hPa, hQa, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at hz ⊢
          have := ih hz; omega
        · simp only [List.filter_cons, hPa, hQa, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
            List.length_cons] at hz ⊢
          have := ih hz; omega
        · simp only [List.filter_cons, hPa, hQa, Bool.and_self, ↓reduceIte,
            List.length_cons] at hz
          omega
  constructor
  · rintro ⟨hsum, hzero⟩ w hw
    have hlt : wordToMask w < 2 ^ n := hw ▸ wordToMask_lt w
    have hmem : wordToMask w ∈ List.range (2 ^ n) := List.mem_range.mpr hlt
    have hm_eq : maskToWord n (wordToMask w) = w := by rw [← hw]; exact maskToWord_wordToMask w
    have hboth : ∀ (ls : List Nat) (P Q : Nat → Bool),
        (ls.filter P).length + (ls.filter Q).length = ls.length →
        (ls.filter fun m => P m && Q m).length = 0 →
        ∀ m ∈ ls, Q m = !(P m) := by
      intro ls P Q hs hz m hm
      induction ls with
      | nil => cases hm
      | cons a as ih =>
          have hsub := hsum_part as P Q
          rcases List.mem_cons.mp hm with rfl | hm'
          · cases hPa : P m <;> cases hQa : Q m
            · simp only [List.filter_cons, hPa, hQa, Bool.false_eq_true, ↓reduceIte,
                List.length_cons] at hs hz
              have := hsub hz; omega
            · rfl
            · rfl
            · simp only [List.filter_cons, hPa, hQa, Bool.and_self, ↓reduceIte,
                List.length_cons] at hz
              omega
          · cases hPa : P a <;> cases hQa : Q a
            · simp only [List.filter_cons, hPa, hQa, Bool.false_eq_true, ↓reduceIte,
                List.length_cons] at hs hz
              have := hsub hz; omega
            · refine ih ?_ ?_ hm'
              · simp [hPa, hQa] at hs ⊢; omega
              · simp [hPa, hQa] at hz ⊢; exact hz
            · refine ih ?_ ?_ hm'
              · simp [hPa, hQa] at hs ⊢; omega
              · simp [hPa, hQa] at hz ⊢; exact hz
            · simp only [List.filter_cons, hPa, hQa, Bool.and_self, ↓reduceIte,
                List.length_cons] at hz
              omega
    have hres := hboth (List.range (2 ^ n)) (fun m => G (maskToWord n m))
      (fun m => H (maskToWord n m)) (by simpa using hsum) hzero (wordToMask w) hmem
    rwa [hm_eq] at hres
  · intro hneg
    have hpart : ∀ m ∈ List.range (2 ^ n),
        (G (maskToWord n m) && H (maskToWord n m)) = false := by
      intro m _; rw [hneg (maskToWord n m) (maskToWord_length n m)]; cases G (maskToWord n m) <;> rfl
    have h0 : ((List.range (2 ^ n)).filter fun m => G (maskToWord n m) && H (maskToWord n m)).length =
        0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro m hm; simp [hpart m hm]
    have hsum : ((List.range (2 ^ n)).filter fun m => G (maskToWord n m)).length +
        ((List.range (2 ^ n)).filter fun m => H (maskToWord n m)).length = 2 ^ n := by
      have hcongr : ((List.range (2 ^ n)).filter fun m => H (maskToWord n m)) =
          (List.range (2 ^ n)).filter fun m => !(G (maskToWord n m)) :=
        List.filter_congr fun m _ => hneg (maskToWord n m) (maskToWord_length n m)
      rw [hcongr]
      suffices hlen : ∀ ls : List Nat,
          (ls.filter fun m => G (maskToWord n m)).length +
          (ls.filter fun m => !(G (maskToWord n m))).length = ls.length by
        simpa using hlen (List.range (2 ^ n))
      intro ls; induction ls with
      | nil => simp
      | cons a as ih =>
          simp only [List.filter_cons, List.length_cons]
          cases G (maskToWord n a) <;> simp <;> omega
    exact ⟨hsum, h0⟩

/-- Abstract full-basis DAG circuit gate operations for Theorem 2.5 gate-by-gate witness
verification (`E''(x, g)` guessed circuit per gate). -/
inductive DAGGateOp where
  | input (idx : Nat)
  | const (b : Bool)
  | neg (s : Nat)
  | andGate (s₁ s₂ : Nat)
  deriving DecidableEq, Repr

/-- Evaluates a sequence of `DAGGateOp` gates on input word `x`. -/
def evalDAGOps (x : Word) (gs : List DAGGateOp) : List Bool :=
  gs.foldl (fun acc g => acc ++ [match g with
    | .input idx => lookup x idx
    | .const b => b
    | .neg s => !(lookup acc s)
    | .andGate s₁ s₂ => lookup acc s₁ && lookup acc s₂]) []

private theorem evalDAGOps_length (x : Word) (gs : List DAGGateOp) :
    (evalDAGOps x gs).length = gs.length := by
  unfold evalDAGOps
  have hgen : ∀ (l : List DAGGateOp) (acc : List Bool),
      (l.foldl (fun a g => a ++ [match g with
        | .input idx => lookup x idx | .const b => b
        | .neg s => !(lookup a s) | .andGate s₁ s₂ => lookup a s₁ && lookup a s₂]) acc).length =
      acc.length + l.length := by
    intro l; induction l with
    | nil => intro acc; simp
    | cons g rest ih =>
        intro acc
        simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
        omega
  simpa using hgen gs []

/-- **Williams (`2014`) Theorem 2.5 Gate-by-Gate Witness Soundness (`gateByGate_sharpSAT_sound`):**
If guessed Boolean predicates `G_0, …, G_{k-1}` pass the input-gate check and local `#SAT`
consistency checks (`sharpSAT_eq_check_iff` / `sharpSAT_neg_check_iff` over `andOf` intersections)
for every gate `j < gs.length`, then `G_j` agrees with wire `j` of `gs` on all `2ⁿ` inputs. -/
theorem gateByGate_sharpSAT_sound (n : Nat) (gs : List DAGGateOp)
    (G : Nat → Word → Bool)
    (hDAG : ∀ (j : Nat) (hj : j < gs.length), match gs[j]'hj with
      | .input idx => ∀ w : Word, w.length = n → G j w = lookup w idx
      | .const b => ∀ w : Word, w.length = n → G j w = b
      | .neg s => s < j ∧
          wordSharpSAT n (G s) + wordSharpSAT n (G j) = 2 ^ n ∧
          wordSharpSAT n (fun w => G s w && G j w) = 0
      | .andGate s₁ s₂ => s₁ < j ∧ s₂ < j ∧
          wordSharpSAT n (fun w => G s₁ w && G s₂ w) =
            wordSharpSAT n (fun w => (G s₁ w && G s₂ w) && G j w) ∧
          wordSharpSAT n (G j) =
            wordSharpSAT n (fun w => (G s₁ w && G s₂ w) && G j w)) :
    ∀ (j : Nat), j < gs.length → ∀ (w : Word), w.length = n →
      G j w = lookup (evalDAGOps w gs) j := by
  have hpref : ∀ (prefixLen : Nat) (_hlen : prefixLen ≤ gs.length),
      ∀ (j : Nat) (_hj : j < prefixLen) (w : Word), w.length = n →
        G j w = lookup (evalDAGOps w (gs.take prefixLen)) j := by
    intro prefixLen hlen
    induction prefixLen with
    | zero => intro j hj; omega
    | succ k ih =>
        have hk : k < gs.length := Nat.lt_of_succ_le hlen
        have ih_prev := ih (Nat.le_of_lt hk)
        intro j hj w hw
        have hstep : evalDAGOps w (gs.take (k + 1)) =
            evalDAGOps w (gs.take k) ++ [match gs[k]'hk with
              | .input idx => lookup w idx | .const b => b
              | .neg s => !(lookup (evalDAGOps w (gs.take k)) s)
              | .andGate s₁ s₂ =>
                  lookup (evalDAGOps w (gs.take k)) s₁ &&
                    lookup (evalDAGOps w (gs.take k)) s₂] := by
          unfold evalDAGOps; rw [List.take_succ_eq_append_getElem hk, List.foldl_append]; rfl
        have hlen_k : (evalDAGOps w (gs.take k)).length = k := by
          rw [evalDAGOps_length, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk)]
        rw [hstep]
        by_cases hjk : j < k
        · rw [lookup, List.getElem?_append_left (by omega)]
          exact ih_prev j hjk w hw
        · have hjeq : j = k := by omega
          subst j
          rw [lookup, List.getElem?_append_right (by omega), hlen_k, Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          have hd := hDAG k hk
          cases hgk : gs[k]'hk with
          | input idx => simp [hgk] at hd; exact hd w hw
          | const b => simp [hgk] at hd; exact hd w hw
          | neg s =>
              simp only [hgk] at hd
              have hneg := (sharpSAT_neg_check_iff n (G s) (G k)).mp ⟨hd.2.1, hd.2.2⟩ w hw
              rw [hneg, ih_prev s hd.1 w hw]
          | andGate s₁ s₂ =>
              simp only [hgk] at hd
              have heq := (sharpSAT_eq_check_iff n (fun u => G s₁ u && G s₂ u) (G k)).mp
                ⟨hd.2.2.1, hd.2.2.2⟩ w hw
              rw [← heq, ih_prev s₁ hd.1 w hw, ih_prev s₂ hd.2.1 w hw]
  intro j hj w hw
  have h1 := hpref gs.length (le_refl _) j hj w hw
  rwa [List.take_length] at h1

/-- **Williams (`2014`) Theorem 1.3 (`williams14_nexp_not_in_acc0_thr`):**
Any `WilliamsComplexitySystem` equipped with uniform easy witnesses and defect-circuit
compression into `acc0ThrCircuitClass m d` plus a `SymmetricRankCoppersmithCAPP` algorithm
beating `2^n` separates `NEXP` from `ACC⁰[m] ∘ THR` (`False` follows against `ntime_hierarchy`). -/
theorem williams14_nexp_not_in_acc0_thr (sys : WilliamsComplexitySystem)
    {m d : Nat} (M : CoppersmithRectMMModel)
    {S D_bound sBound rankBound timeBound : Nat → Nat}
    (P : SymmetricRankCoppersmithCAPP (acc0ThrCircuitClass m d) M sBound rankBound timeBound)
    (hEasyAll : ∀ V : SuccinctTableVerifier, HasEasyWitnesses V S)
    (hDefectAll : ∀ V : SuccinctTableVerifier, DefectCircuitSpec V D_bound)
    (encToCirc : Nat → OracleCircuit.Circuit → (acc0ThrCircuitClass m d).Circ)
    (hEnc_vc : ∀ n D, D.WellFormed → D.varCount = n →
      (acc0ThrCircuitClass m d).varCount (encToCirc n D) = n)
    (hEnc_sz : ∀ n D, (OracleCircuit.encode D).length ≤ D_bound n →
      (acc0ThrCircuitClass m d).size (encToCirc n D) ≤ sBound n)
    (hEnc_ev : ∀ n D (w : Word), D.WellFormed → D.varCount = n → w.length = n →
      (acc0ThrCircuitClass m d).eval (encToCirc n D) w =
        PNP.ConstructiveKarpLipton.evalPure D w)
    (hFaster : ∃ n₀ : Nat, ∀ n ≥ n₀,
      (S n + timeBound n + D_bound n + n + 1) * (n + 1) * (n + 1) < 2 ^ n) :
    False := by
  have hSat := symSymCAPP_to_fasterThanBruteForceSAT (acc0ThrCircuitClass m d) M
    sBound rankBound timeBound P D_bound encToCirc hEnc_vc hEnc_sz hEnc_ev
  exact williams_nexp_ntime_hierarchy_bridge sys hEasyAll hDefectAll hSat hFaster

/-- **Murray–Williams (`2018`/`2020`) + Williams (`2014`) `SYM ∘ SYM` Coppersmith Bridge
(`mw18_nqp_not_in_acc0_thr_via_symSym`):**
Instantiates `MW18AlgorithmicLBSystem` directly with `SymmetricRankCoppersmithCAPP` on
`acc0ThrCircuitClass m d` (avoiding `SymPlusCircuit` on `THR`), proving **`NQP ⊄ ACC⁰[m] ∘ THR`**
at quasi-polynomial size `quasipolyBound k` (together with `¬ InACC0Quasipoly`). -/
theorem mw18_nqp_not_in_acc0_thr_via_symSym
    {m d k w : Nat} (M : CoppersmithRectMMModel)
    {sCAPP rankBound timeBound wSize tSmall tBig : Nat → Nat}
    (sys : MW18AlgorithmicLBSystem (acc0ThrCircuitClass m d) (quasipolyBound k)
      sCAPP timeBound wSize tSmall tBig w)
    (P : SymmetricRankCoppersmithCAPP (acc0ThrCircuitClass m d) M sCAPP rankBound timeBound)
    (hFast : BeatsBruteForceQuasipoly timeBound w) :
    (∃ L : Word → Bool, InNQP L ∧ ¬ InACC0ThrQuasipoly m d k L) ∧
    ((∃ k' : Nat, ∀ n : Nat, n + quasipolyBound k' n ≤ quasipolyBound k n) →
      1 ≤ d → ∃ L : Word → Bool, InNQP L ∧ ¬ InACC0Quasipoly m (d - 1) 0 L) := by
  have hcapp := symSymCAPP_to_nontrivialCAPP P
  obtain ⟨L, hL_nqp, hL_not⟩ := mw18_nqp_not_in_quasipoly_class sys hcapp hFast
  rw [acc0ThrCircuitClass_inClass_iff] at hL_not
  refine ⟨⟨L, hL_nqp, hL_not⟩, fun ⟨k', hk'⟩ hd => ?_⟩
  refine ⟨L, hL_nqp, fun hAcc0 => ?_⟩
  have hThr : InACC0ThrSize m ((d - 1) + 1) (fun n => n + quasipolyBound 0 n) L :=
    inACC0Size_subset_inACC0ThrSize hAcc0
  have hMono : InACC0ThrQuasipoly m d k L := by
    have hq0 : ∀ n, quasipolyBound 0 n ≤ quasipolyBound k' n := by
      intro n; unfold quasipolyBound
      have hlog := one_le_log2Shift n
      exact Nat.pow_le_pow_right (by decide) (by
        simp only [Nat.pow_zero]; exact Nat.one_le_pow _ _ hlog)
    have hdep : (d - 1) + 1 = d := by omega
    rw [hdep] at hThr
    exact inACC0ThrSize_mono (fun n => le_trans (Nat.add_le_add_left (hq0 n) n) (hk' n)) hThr
  exact hL_not hMono

end WeakClosureAndLowerBounds

end PNP.Williams14SymmetricRankCoppersmithEval
