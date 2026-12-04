/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FMP82SymmetricFormulaLBTheorem
import PNP.BasisFormulaBalancing
import PNP.AC0ParityLowerBound
import PNP.ThresholdAndNaturalProofsFrontier
import PNP.NearMaxCircuitAndLinearBounds
import PNP.GrandBarrierSynthesis

/-!
# Full-Basis Formula Lower Bound Atlas (Fischer–Meyer–Paterson 1982)

This atlas bridges the unconditional `Ω(n log n)` full-basis `B_2` formula lower bounds of
Fischer–Meyer–Paterson (1982) (`PNP.FMP82FullBasisFormulaCore`,
`PNP.FMP82RestrictionAndEliminationCore`, `PNP.FMP82SymmetricFormulaLBTheorem`) into five
live complexity-theoretic pillars of the repository:

1. **`PNP.BasisFormulaBalancing` (`Section 1`):**
   - Encodes the full 16-gate dyadic basis plus nullary constants as a concrete
     `ConnectiveSig` (`fullB2ConnectiveSig`, `maxArity = 2`).
   - Compiles every `B2Form n` into `BasisForm fullB2ConnectiveSig` (`b2FormToBasisForm`),
     proving exact semantic preservation (`b2FormToBasisForm_eval`) and linear AST size
     (`b2FormToBasisForm_formSize_le`).
   - Composes with `BasisFormulaBalancing.dyadicToBForm` to produce an equivalent standard
     binary `BForm` of `O(log |φ|)` depth (`≤ 18 * Nat.log2 φ'.formSize`) and polynomial
     size (`≤ 360 * φ'.formSize ^ 12`).
2. **`PNP.AC0ParityLowerBound` (`Section 2`):**
   - Proves extensional agreement between `AC0ParityLowerBound.parityWord` on `List.ofFn x`
     and `FMP82FullBasisFormulaCore.parityFn n x`.
   - Contrasts `PARITY ∉ AC⁰[3]` (`AC0ParityLowerBound.parity_not_in_AC0`) against
     `L_{B2}^*(PARITY_n) = n` and `12 * L_{B2}(MAJ_n) ≥ n * Nat.log2 n`, showing that
     allowing unbounded depth with `⊕`/`↔` makes `PARITY` strictly linear while `MAJ_n`
     and `MOD_3^n` remain superlinear (`Ω(n log n)`).
3. **`PNP.ThresholdAndNaturalProofsFrontier` (`Section 3`):**
   - Contrasts the `TC⁰` threshold hierarchy (`PARITY ∈ TC⁰ \ AC⁰[3]` in depth 2,
     `IP_2` exponential depth-2 `MAJ ∘ LTF` lower bound) with `MAJ_n` itself: a single
     depth-1 threshold gate that requires `Ω(n log n)` leaves in every full-basis `B_2`
     formula yet admits an explicit `≤ 25n + 10`-gate `B_2` DAG circuit.
4. **`PNP.NearMaxCircuitAndLinearBounds` (`Section 4`):**
   - Compiles every `B2DAGCircuit n` directly into `NearMaxCircuitAndLinearBounds.B2Circuit`
     (`b2DAGToB2Circuit`), preserving size, topological well-formedness, and exact evaluation
     on all `n`-bit words (`b2DAGToB2Circuit_eval`).
   - Certifies `HasB2Size majWord n (25 * n + 10)` in `NearMaxCircuitAndLinearBounds`'s
     circuit model alongside `12 * L_{B2}(MAJ_n) ≥ n * Nat.log2 n`, and pairs this with
     the linear gate-elimination bounds (`2n - 3` on `MOD_3`, `3n - 3` `U_2` on `PARITY`),
     the local potential barrier (`gate_elimination_potential_barrier`), and the constructive
     Shannon `2^n / (8n)` ceiling (`b2_shannon_near_max_slice`).
5. **`PNP.GrandBarrierSynthesis` & Unified Atlas (`Section 5`):**
   - Packages all theorems above with `unconditional_constructive_separations_choice_free`
     and the concrete small-`n` witnesses (`L_{B2}^*(MAJ_3) = 5`, `L_{B2}^*(MOD_3^3) = 4`,
     `L_{B2}^*(PARITY_4) = 4`) into `fullBasisFormulaLBFMP82Atlas`.

## Honest Scope, Prior-Art Credit, and Open Gaps

- **Prior-Art Credit (Nechiporuk's Non-Symmetric `B_2` Formula Lower Bound):**
  We explicitly credit `cslib-frontier`'s `Computability/Circuit/Boolean/Nechiporuk.lean`
  for formalizing Nechiporuk's (1966) `Ω(n² / log n)` `B_2` formula lower bound for
  non-symmetric functions (such as Element Distinctness / indirect storage access).
  Nechiporuk's subfunction-counting method cannot establish superlinear bounds for
  symmetric Boolean functions, because every symmetric function on `n` bits has at most
  `n + 1` distinct subfunctions on any variable block. Fischer–Meyer–Paterson (1982)
  operates in the complementary symmetric regime, establishing unconditional `Ω(n log n)`
  full-basis `B_2` lower bounds for `MAJ_n`, `MOD_m^n` (`m ≥ 3`), and every central
  non-affine symmetric function.
- **Comparison with De Morgan (`U_2`) Formula Lower Bounds:**
  Over the restricted De Morgan basis `U_2 = {∧, ∨, ¬}`, `PARITY_n` already requires
  `n²` leaves (Khrapchenko 1971), and non-symmetric functions reach `n^{3 - o(1)}`
  (Håstad 1998, Tal 2014). Over the full dyadic basis `B_2` (including `⊕` and `↔`),
  `PARITY_n` drops to exact length `n`, and `Ω(n log n)` remains the strongest known
  asymptotic formula lower bound for explicit symmetric functions.
- **Upper-Bound Gap for `MAJ_n`:**
  Paterson and Zwick (1993) constructed `O(n^{3.13})` `B_2` formulas for `MAJ_n`
  (and `O(n^{4.57})` over `U_2`); closing the gap between `Ω(n log n)` and `O(n^{3.13})`
  for symmetric `B_2` formulas remains an open problem in circuit complexity.
- **Explicit Constant:**
  Our threshold-free bound `n * Nat.log2 n ≤ 12 * φ.leafSize` holds for all `n : Nat`
  with constant `1 / 12` and zero threshold `N_0`; finer weight choices in Fischer–Meyer–
  Paterson (1982) tighten the multiplicative constant while preserving the `Ω(n log n)` order.
- **Non-Claims:**
  This atlas establishes unconditional `Ω(n log n)` lower bounds for full-basis `B_2`
  formulas (trees) and explicit `O(n)` upper bounds for `B_2` DAG circuits on `MAJ_n`.
  It makes no claim of superlinear `B_2` DAG circuit lower bounds in `P` or of `NP ⊄ P/poly`.

## References

- M. J. Fischer, A. R. Meyer, and M. S. Paterson, *$\Omega(n \log n)$ Lower Bounds on
  Length of Boolean Formulas*, SIAM J. Comput. 11(3):416–427 (1982),
  `doi:10.1137/0211033` (preliminary version: 7th ACM STOC '75, pp. 37–44,
  `doi:10.1145/800116.803751`).
- E. I. Nechiporuk, *On a Boolean Function*, Dokl. Akad. Nauk SSSR 169(4):765–766 (1966);
  formalized in `cslib-frontier`'s `Computability/Circuit/Boolean/Nechiporuk.lean`.
- M. S. Paterson and U. Zwick, *Shrinkage of de Morgan Formulae under Restriction*,
  Random Structures & Algorithms 4(2):135–150 (1993).
-/

namespace PNP.FullBasisFormulaLBFMP82Atlas

open PNP.FMP82FullBasisFormulaCore
open PNP.FMP82RestrictionAndEliminationCore
open PNP.FMP82SymmetricFormulaLBTheorem
open PNP.GeneralFregeRobustness
open PNP.BasisFormulaBalancing
open PNP.AC0ParityLowerBound
open PNP.ThresholdAndNaturalProofsFrontier
open PNP.NearMaxCircuitAndLinearBounds

/-! ## Section 1: Bridge to `PNP.BasisFormulaBalancing` (`B2Form` ↔ `BasisForm` & `O(log L)` Balancing) -/

/-- Encode a binary Boolean operation `op : Bool → Bool → Bool` as an index in `0 .. 15`
via its 4-bit truth table `(op 0 0, op 0 1, op 1 0, op 1 1)`. -/
def encodeB2Op (op : Bool → Bool → Bool) : Nat :=
  (if op false false then 1 else 0) +
  2 * (if op false true then 1 else 0) +
  4 * (if op true false then 1 else 0) +
  8 * (if op true true then 1 else 0)

/-- `encodeB2Op op` always lies strictly below `16`. -/
theorem encodeB2Op_lt_16 (op : Bool → Bool → Bool) : encodeB2Op op < 16 := by
  unfold encodeB2Op
  cases op false false <;> cases op false true <;>
  cases op true false <;> cases op true true <;> decide

/-- Decode an index `code : Nat` back into a binary Boolean truth table. -/
def decodeB2Op (code : Nat) (a b : Bool) : Bool :=
  match a, b with
  | false, false => decide (code % 2 = 1)
  | false, true  => decide ((code / 2) % 2 = 1)
  | true, false  => decide ((code / 4) % 2 = 1)
  | true, true   => decide ((code / 8) % 2 = 1)

/-- Round-trip correctness of `decodeB2Op ∘ encodeB2Op`. -/
theorem decodeB2Op_encodeB2Op (op : Bool → Bool → Bool) (a b : Bool) :
    decodeB2Op (encodeB2Op op) a b = op a b := by
  unfold decodeB2Op encodeB2Op
  cases h00 : op false false <;> cases h01 : op false true <;>
  cases h10 : op true false <;> cases h11 : op true true <;>
  cases a <;> cases b <;> simp [h00, h01, h10, h11]

/-- Full dyadic basis `B_2` plus nullary Boolean constants as a `ConnectiveSig`:
connectives `0, 1` are nullary `false`/`true`, and connectives `2 .. 17` are all `16`
binary Boolean gates in `B_2`. -/
def fullB2ConnectiveSig : ConnectiveSig where
  numConns := 18
  arity := fun c => if c.val < 2 then 0 else 2
  sem := fun c args =>
    if h0 : c.val = 0 then false
    else if h1 : c.val = 1 then true
    else
      have hge : 2 ≤ c.val := by omega
      have ha : (if c.val < 2 then 0 else 2) = 2 := by
        have hnot : ¬ (c.val < 2) := by omega
        simp [hnot]
      decodeB2Op (c.val - 2) (args ⟨0, by omega⟩) (args ⟨1, by omega⟩)

/-- The maximum arity of `fullB2ConnectiveSig` is exactly `2`. -/
theorem fullB2ConnectiveSig_maxArity : fullB2ConnectiveSig.maxArity = 2 := by
  decide

/-- Compile any `B2Form n` into a well-formed `BasisForm fullB2ConnectiveSig`. -/
def b2FormToBasisForm {n : Nat} : B2Form n → BasisForm fullB2ConnectiveSig
  | .const false => BasisForm.app ⟨0, by decide⟩ (fun i => Fin.elim0 i)
  | .const true => BasisForm.app ⟨1, by decide⟩ (fun i => Fin.elim0 i)
  | .var i => BasisForm.var i.val
  | .gate op L R =>
      let c : Fin fullB2ConnectiveSig.numConns :=
        ⟨2 + encodeB2Op op, by have := encodeB2Op_lt_16 op; change 2 + encodeB2Op op < 18; omega⟩
      BasisForm.app c (fun j =>
        if j.val = 0 then b2FormToBasisForm L else b2FormToBasisForm R)

/-- Exact semantic preservation of `b2FormToBasisForm` under every assignment `ρ : Nat → Bool`. -/
theorem b2FormToBasisForm_eval {n : Nat} (φ : B2Form n) (ρ : Nat → Bool) :
    (b2FormToBasisForm φ).eval ρ = φ.eval (fun i => ρ i.val) := by
  induction φ with
  | const c =>
    cases c
    · simp [b2FormToBasisForm, BasisForm.eval_app, fullB2ConnectiveSig, B2Form.eval]
    · simp [b2FormToBasisForm, BasisForm.eval_app, fullB2ConnectiveSig, B2Form.eval]
  | var i =>
    simp [b2FormToBasisForm, B2Form.eval]
  | gate op L R ihL ihR =>
    let c : Fin fullB2ConnectiveSig.numConns :=
      ⟨2 + encodeB2Op op, by have := encodeB2Op_lt_16 op; change 2 + encodeB2Op op < 18; omega⟩
    have hAr : fullB2ConnectiveSig.arity c = 2 := by
      have hnot : ¬ (2 + encodeB2Op op < 2) := by omega
      simp [fullB2ConnectiveSig, c, hnot]
    have hsem : ∀ f : Fin (fullB2ConnectiveSig.arity c) → Bool,
        fullB2ConnectiveSig.sem c f =
          decodeB2Op (encodeB2Op op) (f ⟨0, by omega⟩) (f ⟨1, by omega⟩) := by
      intro f
      have hne1 : ¬ (2 + encodeB2Op op = 1) := by omega
      simp [fullB2ConnectiveSig, c, hne1]
    simp only [b2FormToBasisForm, BasisForm.eval_app, B2Form.eval]
    change fullB2ConnectiveSig.sem c _ = _
    rw [hsem]
    simp only [Nat.one_ne_zero, ↓reduceIte]
    rw [ihL, ihR]
    exact decodeB2Op_encodeB2Op op (L.eval fun i => ρ i.val) (R.eval fun i => ρ i.val)

private theorem ofFn_binary_args {α : Type} {k : Nat} (hk : k = 2) (a b : α) :
    List.ofFn (fun j : Fin k => if j.val = 0 then a else b) = [a, b] := by
  subst hk
  simp [List.ofFn_succ]

private theorem b2FormToBasisForm_formSize_exact {n : Nat} (φ : B2Form n) :
    (b2FormToBasisForm φ).formSize + 1 = 2 * φ.totalLeaves := by
  induction φ with
  | const c =>
    cases c <;> simp [b2FormToBasisForm, BasisForm.formSize, BasisForm.app,
      RawBasisForm.formSize, RawBasisForm.formSizeList, B2Form.totalLeaves, fullB2ConnectiveSig]
  | var _ =>
    simp [b2FormToBasisForm, BasisForm.formSize, BasisForm.var, RawBasisForm.formSize,
      B2Form.totalLeaves]
  | gate op L R ihL ihR =>
    have hAr : fullB2ConnectiveSig.arity ⟨2 + encodeB2Op op, by
        have := encodeB2Op_lt_16 op; change 2 + encodeB2Op op < 18; omega⟩ = 2 := by
      have hnot : ¬ (2 + encodeB2Op op < 2) := by omega
      simp [fullB2ConnectiveSig, hnot]
    have hList : List.ofFn (fun j : Fin (fullB2ConnectiveSig.arity ⟨2 + encodeB2Op op, by
        have := encodeB2Op_lt_16 op; change 2 + encodeB2Op op < 18; omega⟩) =>
        (if j.val = 0 then b2FormToBasisForm L else b2FormToBasisForm R).val) =
        [(b2FormToBasisForm L).val, (b2FormToBasisForm R).val] := by
      have hFun : (fun j : Fin (fullB2ConnectiveSig.arity ⟨2 + encodeB2Op op, by
          have := encodeB2Op_lt_16 op; change 2 + encodeB2Op op < 18; omega⟩) =>
          (if j.val = 0 then b2FormToBasisForm L else b2FormToBasisForm R).val) =
          (fun j => if j.val = 0 then (b2FormToBasisForm L).val else (b2FormToBasisForm R).val) := by
        funext j; split <;> rfl
      rw [hFun]
      exact ofFn_binary_args hAr (b2FormToBasisForm L).val (b2FormToBasisForm R).val
    have hSz : (b2FormToBasisForm (.gate op L R)).formSize =
        1 + (b2FormToBasisForm L).formSize + (b2FormToBasisForm R).formSize := by
      simp only [b2FormToBasisForm, BasisForm.formSize, BasisForm.app, RawBasisForm.formSize]
      rw [hList]
      simp only [RawBasisForm.formSizeList]
      omega
    simp only [B2Form.totalLeaves]
    omega

/-- Exact AST size of `b2FormToBasisForm φ` is bounded by `2 * φ.totalLeaves`. -/
theorem b2FormToBasisForm_formSize_le {n : Nat} (φ : B2Form n) :
    (b2FormToBasisForm φ).formSize ≤ 2 * φ.totalLeaves := by
  have h := b2FormToBasisForm_formSize_exact φ
  omega

/-- **Bridge 1 (`PNP.BasisFormulaBalancing` — Dyadic `B_2` Formula Balancing):**
Every full-basis `B_2` formula `φ : B2Form n` compiles via `b2FormToBasisForm` and
`BasisFormulaBalancing.dyadicToBForm` into a standard binary `BForm` preserving truth values
on all inputs, with depth `≤ 18 * Nat.log2 s` and polynomial size `≤ 360 * s ^ 12` where
`s = (b2FormToBasisForm φ).formSize ≤ 2 * φ.totalLeaves`. -/
theorem b2Form_balanced_bForm {n : Nat} (φ : B2Form n) :
    let ψ := dyadicToBForm (b2FormToBasisForm φ)
    let s := (b2FormToBasisForm φ).formSize
    s ≤ 2 * φ.totalLeaves ∧
    ψ.bDepth ≤ 18 * Nat.log2 s ∧
    ψ.bSize ≤ 360 * s ^ 12 ∧
    ∀ ρ : Nat → Bool, ψ.bEval ρ = φ.eval (fun i => ρ i.val) := by
  have hb := dyadicToBForm_bounds (b2FormToBasisForm φ)
  rw [fullB2ConnectiveSig_maxArity] at hb
  refine ⟨b2FormToBasisForm_formSize_le φ, hb.1, hb.2, fun ρ => ?_⟩
  rw [bEval_dyadicToBForm ρ (b2FormToBasisForm φ), b2FormToBasisForm_eval φ ρ]

/-! ## Section 2: Bridge to `PNP.AC0ParityLowerBound` (`PARITY ∉ AC⁰[3]` vs. `B_2` Formulas) -/

private theorem hammingWeight_succ {m : Nat} (x : Fin (m + 1) → Bool) :
    hammingWeight x = (if x 0 then 1 else 0) + hammingWeight (fun i : Fin m => x i.succ) := by
  have hfold : ∀ (l : List (Fin m)) (init : Nat),
      l.foldl (fun acc i => acc + if x i.succ then 1 else 0) init =
      init + l.foldl (fun acc i => acc + if x i.succ then 1 else 0) 0 := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a rest ih =>
      intro init
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + if x a.succ then 1 else 0), ih (if x a.succ then 1 else 0), Nat.add_assoc]
  unfold hammingWeight finCount FMP82FullBasisFormulaCore.finSum
  rw [List.finRange_succ, List.foldl_cons, Nat.zero_add, List.foldl_map, hfold]

/-- Helper: `AC0ParityLowerBound.parityWord` computes the XOR of all bits in a `Word`,
matching `parityFn n x` on `List.ofFn x`. -/
theorem parityWord_ofFn_eq_parityFn :
    ∀ (n : Nat) (x : Fin n → Bool), parityWord (List.ofFn x) = parityFn n x := by
  intro n
  induction n with
  | zero =>
    intro x
    simp [parityWord, parityFn, evalSym, paritySpectrum, hammingWeight, finCount,
      FMP82FullBasisFormulaCore.finSum]
  | succ m ih =>
    intro x
    let x' : Fin m → Bool := fun i => x i.succ
    have hof : List.ofFn x = x 0 :: List.ofFn x' := List.ofFn_succ
    rw [hof, parityWord_cons, ih x']
    have hw : hammingWeight x = (if x 0 then 1 else 0) + hammingWeight x' := hammingWeight_succ x
    simp only [parityFn, evalSym, paritySpectrum, hw]
    cases hx0 : x 0
    · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Bool.false_xor]
    · simp only [↓reduceIte, Bool.true_xor]
      have hrem : hammingWeight x' % 2 = 0 ∨ hammingWeight x' % 2 = 1 := by omega
      rcases hrem with h0 | h1
      · have h1' : (1 + hammingWeight x') % 2 = 1 := by omega
        simp [h0, h1']
      · have h0' : (1 + hammingWeight x') % 2 = 0 := by omega
        simp [h1, h0']

/-- **Bridge 2 (`PNP.AC0ParityLowerBound` — `AC⁰` vs. Full-Basis `B_2` Formula Contrast):**
Unites the exact identification `parityWord (List.ofFn x) = parityFn n x` with:
1. `PARITY ∉ AC⁰[3]` (`AC0ParityLowerBound.parity_not_in_AC0`),
2. `L_{B2}^*(PARITY_n) = n` (exact linear full-basis formula length),
3. `12 * L_{B2}(MAJ_n) ≥ n * Nat.log2 n` and `12 * L_{B2}(MOD_3^n) ≥ n * Nat.log2 (n / 2)`
   (superlinear full-basis formula lower bounds). -/
theorem fmp82_ac0_vs_b2_parity_contrast :
    (∀ n (x : Fin n → Bool), parityWord (List.ofFn x) = parityFn n x) ∧
    (∀ (d A k : Nat) (C : Nat → AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, (C n).eval x = parityWord x)) ∧
    (∀ n, IsMinB2FormulaSize (parityFn n) n) ∧
    (∀ n (φ : B2Form n), φ.eval = majFn n → n * Nat.log2 n ≤ 12 * φ.leafSize) ∧
    (∀ n (φ : B2Form n), φ.eval = modFn n 3 → n * Nat.log2 (n / 2) ≤ 12 * φ.leafSize) :=
  ⟨parityWord_ofFn_eq_parityFn,
   fun d A k C hwf hvc hd hsz => AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hd hsz,
   parity_exact_b2_size,
   fmp82_majority_b2_formula_lb,
   fun _ φ hφ => fmp82_mod3_b2_formula_nlogn_lb φ hφ⟩

/-! ## Section 3: Bridge to `PNP.ThresholdAndNaturalProofsFrontier` (`TC⁰` vs. `B_2` Formulas) -/

/-- **Bridge 3 (`PNP.ThresholdAndNaturalProofsFrontier` — Threshold Circuit vs. `B_2` Formula Landscape):**
Contrasts:
1. `PARITY ∈ TC⁰ \ AC⁰[3]` (depth-2 linear-size unit-weight `TC⁰` circuits),
2. `IP_2` exponential depth-2 `MAJ ∘ LTF` lower bound (`2^(n / 2) ≤ (s + 1) * (2W + 1)`),
3. `MAJ_n` itself — a single depth-1 threshold gate — requires `Ω(n log n)` leaves in every
   full-basis `B_2` formula (`12 * L ≥ n * Nat.log2 n`), while admitting an explicit
   `≤ 25 * n + 10`-gate `B_2` DAG circuit (`majB2Circuit n`). -/
theorem fmp82_tc0_and_threshold_landscape :
    (InTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
    (∀ (n W : Nat) (C : Depth2MAJLTFCircuit (2 * n)),
      (∀ g ∈ C.gates, g.weightSum ≤ W) →
      (∀ x ∈ ConstructiveKarpLipton.wordsOfLen n, ∀ y ∈ ConstructiveKarpLipton.wordsOfLen n,
        C.eval (x ++ y) = ip2 x y) →
      2 ^ (n / 2) ≤ (C.gates.length + 1) * (2 * W + 1)) ∧
    (∀ n (φ : B2Form n), φ.eval = majFn n → n * Nat.log2 n ≤ 12 * φ.leafSize) ∧
    (∀ n, (majB2Circuit n).WellFormed ∧ (majB2Circuit n).size ≤ 25 * n + 10 ∧
      ∀ x, (majB2Circuit n).eval x = majFn n x) :=
  ⟨⟨parity_separates_TC0_from_AC0_3.1, parity_separates_TC0_from_AC0_3.2.1⟩,
   fun n W C hW hcomp => (ip2_depth2_tc0_exp_lower_bound n W C hW hcomp).2,
   fmp82_majority_b2_formula_lb,
   fun n => ⟨majB2Circuit_wellFormed n, majB2Circuit_size_le n, majB2Circuit_eval n⟩⟩

/-! ## Section 4: Bridge to `PNP.NearMaxCircuitAndLinearBounds` (`B2Circuit` Compilation & Barriers) -/

/-- Compile a `B2DAGGate` into `NearMaxCircuitAndLinearBounds.B2Gate`. -/
def b2DAGGateToB2Gate (g : B2DAGGate) : B2Gate :=
  ⟨⟨g.op false false, g.op false true, g.op true false, g.op true true⟩, g.lhs, g.rhs⟩

/-- Compile a `B2DAGCircuit n` directly into `NearMaxCircuitAndLinearBounds.B2Circuit`. -/
def b2DAGToB2Circuit {n : Nat} (C : B2DAGCircuit n) : B2Circuit where
  varCount := n
  gates := C.gates.map b2DAGGateToB2Gate
  out := match C.outWire with
    | none => .const C.defaultOut
    | some w => .wire w false

/-- `b2DAGToB2Circuit` preserves gate count exactly. -/
theorem b2DAGToB2Circuit_size {n : Nat} (C : B2DAGCircuit n) :
    (b2DAGToB2Circuit C).size = C.size := by
  simp [b2DAGToB2Circuit, B2Circuit.size, B2DAGCircuit.size]

/-- `b2DAGToB2Circuit` preserves topological well-formedness. -/
theorem b2DAGToB2Circuit_wellFormed {n : Nat} {C : B2DAGCircuit n} (hwf : C.WellFormed) :
    (b2DAGToB2Circuit C).WellFormed := by
  apply B2Circuit.wellFormed_of_forall
  · simp only [b2DAGToB2Circuit, List.length_map]
    cases hout : C.outWire with
    | none => rfl
    | some w =>
      simp only [B2Out.valid, decide_eq_true_eq]
      exact hwf.2 w hout
  · intro i hi
    simp only [b2DAGToB2Circuit, List.length_map] at hi
    simp only [b2DAGToB2Circuit, List.getElem_map, b2DAGGateToB2Gate]
    exact hwf.1 i hi

private theorem b2DAGGateToB2Gate_eval (g : B2DAGGate) (a b : Bool) :
    (b2DAGGateToB2Gate g).op.eval a b = g.op a b := by
  cases a <;> cases b <;> rfl

private theorem evalB2Gates_eq_foldl (gs : List B2DAGGate) (vals : OracleCircuit.Word) :
    evalB2Gates (gs.map b2DAGGateToB2Gate) vals =
      gs.foldl (fun t g => t ++ [g.op (t.getD g.lhs false) (t.getD g.rhs false)]) vals := by
  induction gs generalizing vals with
  | nil => rfl
  | cons g rest ih =>
    simp only [List.map_cons, evalB2Gates, List.foldl_cons]
    have hOp : (b2DAGGateToB2Gate g).op.eval
        (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs) =
        g.op (vals.getD g.lhs false) (vals.getD g.rhs false) := by
      rw [b2DAGGateToB2Gate_eval]
      rfl
    change evalB2Gates (rest.map b2DAGGateToB2Gate)
        (vals ++ [(b2DAGGateToB2Gate g).op.eval
          (OracleCircuit.lookup vals g.lhs) (OracleCircuit.lookup vals g.rhs)]) = _
    rw [hOp]
    exact ih _

/-- Exact semantic equivalence between `b2DAGToB2Circuit C` on `Word` and `C.eval` on `Fin n → Bool`. -/
theorem b2DAGToB2Circuit_eval {n : Nat} (C : B2DAGCircuit n) (z : OracleCircuit.Word)
    (hz : z.length = n) :
    (b2DAGToB2Circuit C).eval z = C.eval (fun i : Fin n => z[i.val]'(by omega)) := by
  have hInit : padInput n z = (List.finRange n).map (fun i : Fin n => z[i.val]'(by omega)) := by
    rw [padInput_eq_self hz]
    refine List.ext_getElem (by simp [hz]) fun i hi1 hi2 => ?_
    simp only [List.getElem_map, List.getElem_finRange]
    rfl
  simp only [B2Circuit.eval, b2DAGToB2Circuit, B2DAGCircuit.eval, hInit]
  rw [evalB2Gates_eq_foldl]
  cases hout : C.outWire with
  | none => rfl
  | some w =>
    simp only [B2Out.eval, Bool.xor_false, OracleCircuit.lookup, List.getD, evalWireTable]

/-- Majority Boolean function on `Word` (`List Bool`): `true` iff `z.length ≤ 2 * (count true)`. -/
def majWord (z : OracleCircuit.Word) : Bool :=
  decide (z.length ≤ 2 * z.count true)

private theorem count_true_eq_hammingWeight {n : Nat} (z : OracleCircuit.Word)
    (hz : z.length = n) :
    z.count true = hammingWeight (fun i : Fin n => z[i.val]'(by omega)) := by
  subst hz
  induction z with
  | nil =>
    simp [hammingWeight, finCount, FMP82FullBasisFormulaCore.finSum]
  | cons b bs ih =>
    let l : OracleCircuit.Word := b :: bs
    let x : Fin (bs.length + 1) → Bool := fun i => l.get ⟨i.val, i.isLt⟩
    have hxEq : (fun i : Fin (bs.length + 1) => l[i.val]'i.isLt) = x := by
      funext i; rfl
    have hhw : hammingWeight x =
        (if b then 1 else 0) + hammingWeight (fun i : Fin bs.length => bs[i.val]'i.isLt) :=
      hammingWeight_succ x
    change (b :: bs).count true = hammingWeight (fun i : Fin (bs.length + 1) => l[i.val]'i.isLt)
    rw [hxEq, hhw, ← ih]
    cases b
    · simp
    · simp; omega

/-- **Direct Linear-Size `B_2` Circuit Upper Bound for `MAJ_n` in `NearMaxCircuitAndLinearBounds.B2Circuit`:**
`b2DAGToB2Circuit (majB2Circuit n)` is a well-formed `NearMaxCircuitAndLinearBounds.B2Circuit`
of at most `25 * n + 10` gates computing `majWord` on `{0, 1}^n`. -/
theorem majWord_hasB2Size_linear (n : Nat) : HasB2Size majWord n (25 * n + 10) := by
  refine ⟨b2DAGToB2Circuit (majB2Circuit n), ?_, ?_, rfl, ?_⟩
  · rw [b2DAGToB2Circuit_size]; exact majB2Circuit_size_le n
  · exact b2DAGToB2Circuit_wellFormed (majB2Circuit_wellFormed n)
  · intro z hz
    rw [b2DAGToB2Circuit_eval (majB2Circuit n) z hz, majB2Circuit_eval n]
    simp only [majFn, evalSym, majSpectrum, majWord, hz, count_true_eq_hammingWeight z hz]

/-- **Bridge 4 (`PNP.NearMaxCircuitAndLinearBounds` — `B_2` Circuits vs. Formulas & Gate-Elimination Barriers):**
Unites:
1. Linear `B_2` circuit size `≤ 25 * n + 10` for `majWord` (`majWord_hasB2Size_linear`),
2. Superlinear `Ω(n log n)` `B_2` formula lower bound for `MAJ_n` (`fmp82_majority_b2_formula_lb`),
3. Unconditional `2n - 3` `B_2` gate-elimination lower bound on `MOD_3` (`b2_gate_elim_two_n_bound`),
4. Local gate-elimination linear potential ceiling (`gate_elimination_potential_barrier`),
5. Constructive choice-free Shannon `2^n / (8n)` hard slice (`b2_shannon_near_max_slice`). -/
theorem fmp82_circuit_vs_formula_and_barrier_contrast :
    (∀ n, HasB2Size majWord n (25 * n + 10)) ∧
    (∀ n (φ : B2Form n), φ.eval = majFn n → n * Nat.log2 n ≤ 12 * φ.leafSize) ∧
    (∀ (n : Nat) (C : B2Circuit), C.WellFormed → ComputesB2Slice C mod3Eq n →
      C.size ≥ 2 * n - 3) ∧
    (∀ {S : Type} (P : LocalElimPotential S) (s₀ : S) (L : Nat),
      L ≤ P.circuitSize s₀ → L ≤ P.kStep * P.vars s₀ + P.b₀) ∧
    (∀ {n G : Nat}, 2 ≤ n → G ≤ 2 ^ n / (8 * n) →
      ¬ HasB2Size (ConstructiveKarpLipton.evalTable n (firstHardB2Table n G)) n G) :=
  ⟨majWord_hasB2Size_linear,
   fmp82_majority_b2_formula_lb,
   b2_gate_elim_two_n_bound,
   fun P s₀ _ hL => (gate_elimination_potential_barrier P s₀ hL).2.2,
   fun hn hG => b2_shannon_near_max_slice hn hG⟩

/-! ## Section 5: Bridge to `PNP.GrandBarrierSynthesis` & Unified `FullBasisFormulaLBFMP82Atlas` -/

/-- **Unified `FullBasisFormulaLBFMP82Atlas`:**
Master theorem uniting:
1. Fischer–Meyer–Paterson (1982) unconditional `Ω(n log n)` full-basis `B_2` formula lower
   bounds for `MAJ_n`, `MOD_m^n` (`m ≥ 3`), and every non-affine symmetric function,
2. Exact linear vs. `Ω(n log n)` symmetric `B_2` dichotomy and `PARITY` vs. `MAJ` / `MOD_3`
   separations,
3. Superlinear `B_2`-circuit (`≤ 25n + 10` in `NearMaxCircuitAndLinearBounds.B2Circuit`) vs.
   `B_2`-formula (`Ω(n log n)`) separation on `MAJ_n`,
4. Concrete small-`n` exact formula-size witnesses (`L_{B2}^*(MAJ_3) = 5`,
   `L_{B2}^*(MOD_3^3) = 4`, `L_{B2}^*(PARITY_4) = 4`),
5. `O(log L)` dyadic formula balancing (`PNP.BasisFormulaBalancing`),
6. `PARITY ∉ AC⁰[3]` (`PNP.AC0ParityLowerBound`) and `TC⁰` threshold landscape
   (`PNP.ThresholdAndNaturalProofsFrontier`),
7. Choice-free constructive complexity separations (`PNP.GrandBarrierSynthesis`).

See module header for honest-scope boundaries and explicit prior-art credit to
`cslib-frontier`'s `Computability/Circuit/Boolean/Nechiporuk.lean` for Nechiporuk's
complementary non-symmetric `Ω(n² / log n)` `B_2` formula lower bound. -/
theorem fullBasisFormulaLBFMP82Atlas :
    -- (1) FMP (1982) flagship symmetric `B_2` formula lower bounds & dichotomy:
    (∀ n (φ : B2Form n), φ.eval = majFn n → n * Nat.log2 n ≤ 12 * φ.leafSize) ∧
    (∀ {m : Nat}, 3 ≤ m → ∀ n (φ : B2Form n), φ.eval = modFn n m →
      n * Nat.log2 (n / (m - 1)) ≤ 12 * φ.leafSize) ∧
    (∀ {n : Nat} (σ : Fin (n + 1) → Bool),
      (IsPeriod2 σ → HasB2FormulaSizeLe (evalSym σ) n) ∧
      (IsInteriorPeriod2 σ → HasB2FormulaSizeLe (evalSym σ) (3 * n)) ∧
      (∀ (w : Nat) (hw : w + 2 ≤ n), σ ⟨w, by omega⟩ ≠ σ ⟨w + 2, by omega⟩ →
        ∀ φ : B2Form n, φ.eval = evalSym σ →
          let r := min (w + 1) (n - w - 1)
          (2 * r) * Nat.log2 (2 * r) ≤ 12 * φ.leafSize)) ∧
    -- (2) Concrete exact small-`n` witnesses:
    (IsMinB2FormulaSize (majFn 3) 5 ∧
      IsMinB2FormulaSize (modFn 3 3) 4 ∧
      IsMinB2FormulaSize (parityFn 4) 4) ∧
    -- (3) `PNP.BasisFormulaBalancing`: `O(log L)` depth balancing of every `B2Form n`:
    (∀ {n : Nat} (φ : B2Form n),
      let ψ := dyadicToBForm (b2FormToBasisForm φ)
      let s := (b2FormToBasisForm φ).formSize
      s ≤ 2 * φ.totalLeaves ∧ ψ.bDepth ≤ 18 * Nat.log2 s ∧
      ψ.bSize ≤ 360 * s ^ 12 ∧ ∀ ρ : Nat → Bool, ψ.bEval ρ = φ.eval (fun i => ρ i.val)) ∧
    -- (4) `PNP.AC0ParityLowerBound` & `PNP.ThresholdAndNaturalProofsFrontier`:
    ((InTC0 parityWord ∧ ¬ InAC0_3 parityWord) ∧
      (∀ n, IsMinB2FormulaSize (parityFn n) n)) ∧
    -- (5) `PNP.NearMaxCircuitAndLinearBounds`: `O(n)` `B_2` DAG circuit for `MAJ_n` & barriers:
    ((∀ n, HasB2Size majWord n (25 * n + 10)) ∧
      (∀ c : Nat, ∃ N : Nat, ∀ n ≥ N,
        (majB2Circuit n).WellFormed ∧ (∀ x, (majB2Circuit n).eval x = majFn n x) ∧
        (majB2Circuit n).size ≤ 25 * n + 10 ∧
        ∀ φ : B2Form n, (∀ x, φ.eval x = majFn n x) → c * (majB2Circuit n).size < φ.leafSize) ∧
      (∀ (n : Nat) (C : B2Circuit), C.WellFormed → ComputesB2Slice C mod3Eq n →
        C.size ≥ 2 * n - 3)) ∧
    -- (6) `PNP.GrandBarrierSynthesis` constructive choice-free separation anchor:
    ¬ ConstructiveKarpLipton.InPPoly ConstructiveKarpLipton.diagonalHardLang :=
  ⟨fmp82_majority_b2_formula_lb,
   fun hm n φ hφ => fmp82_mod_m_b2_formula_lb hm n φ hφ,
   fun σ => fmp82_symmetric_dichotomy σ,
   ⟨maj3_exact_b2_formula_size, mod3_3_exact_b2_formula_size, parity4_exact_b2_formula_size⟩,
   fun φ => b2Form_balanced_bForm φ,
   ⟨⟨parity_separates_TC0_from_AC0_3.1, parity_separates_TC0_from_AC0_3.2.1⟩, parity_exact_b2_size⟩,
   ⟨majWord_hasB2Size_linear, fmp82_b2_circuit_vs_formula_maj_separation, b2_gate_elim_two_n_bound⟩,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩

end PNP.FullBasisFormulaLBFMP82Atlas
