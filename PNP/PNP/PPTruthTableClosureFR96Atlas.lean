/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.FR96PPTruthTableClosureTheorem
import PNP.BKZTodaCollapseBoundedArith
import PNP.ThresholdGateRestrictionCore
import PNP.Depth3ThresholdCircuitCore

/-!
# Atlas: Fortnow–Reingold (1996) Truth-Table Closure of `PP`

This capstone module unites the four-module formalization of Fortnow and Reingold
(*`PP` Is Closed under Truth-Table Reductions*, *Information and Computation* 124(1):1–6, 1996,
`doi:10.1006/inco.1996.0001`) into a single packaged theorem (`pp_truth_table_closure_fr96_atlas`)
and builds live bridges to already-published modules in this repository:

1. **Core `GapP` & Newman Indicator Layer (`PNP.FR96GapPCertificateCore`):**
   - Complete witness-table `GapFunc` closure algebra (`add`, `sub`, `mul`, `scale`, `finSum`,
     `boolVecSum`, `finProd`, `pow`, `evalPoly`, `padOdd`, `exactZeroPred`) and exact equivalence
     with strictly binary `BinaryPP` witness tables (`inBinaryPPFamily_iff_inPPFamily`).
   - Even-power Newman rational sign approximant `R_{d, t}(y) = A(y) / B(y)` with unconditional
     `|A(y)| ≤ B(y)`, `B(y) > 0` on nonzero `|y| < 2 ^ d`, error
     `|R_{d, t}(y) - sign(y)| ≤ 2 / (9 ^ t + 1) ≤ 2 / (3 ^ t - 1)`, and `{0, 1}` rational
     indicators `I_1(y) = Q(y) / B(y)` and `I_0(y) = Q(-y) / B(y)` sharing the identical positive
     denominator `B(y)`.
2. **Probability-Distribution & Denominator-Clearing Core (`PNP.FR96RationalSymPolyClosureCore`):**
   - Independent indicator product distribution `w_v = ∏_i I_{v_i}(g_i(x))` satisfying `0 ≤ w_v`,
     `∑_v w_v = 1`, `w_{v*} ≥ (1 - ε)^m ≥ 1 - m * ε`, and `∑_{v ≠ v*} w_v ≤ m * ε`.
   - Simultaneous denominator clearing by `D(x) = ∏_i B(g_i(x)) > 0` (and `D_2(x) = 2 ^ m * D(x)`
     for the `(B ± A)` form), compiling deterministic (`fr96CompileDet`), bounded-margin
     (`fr96CompileMarginGap`), and arbitrary `GapFunc` (`fr96CompileGap`) truth-table reductions
     via `GapFunc.boolVecSum`.
3. **Crown-Jewel Complexity & Circuit Consequences (`PNP.FR96PPTruthTableClosureTheorem`):**
   - **Theorem 1 (`P^{PP}_{tt} = PP`):** `fr96_p_pp_tt_eq_pp_family` and finite-domain
     `fr96_p_pp_tt_finite`.
   - **Theorem 2 (`PP^{PP}_{tt} = PP`, `BPP^{PP}_{tt} = PP`, Boolean/Symmetric/Counting Closures):**
     `fr96_pp_pp_tt_eq_pp_family`, `fr96_bpp_pp_tt_eq_pp_family`, complement, binary `AND`/`OR`,
     polynomial-arity `SYM_m(PP)`, `MAJ_m(PP)`, `PARITY_m(PP)`, `MOD_q(PP)`, plus `NP ⊆ PP`,
     `BPP ⊆ PP`, `C_=P ⊆ PP`, `coC_=P ⊆ PP`, `P^{NP}_{tt} ⊆ PP` (`Θ_2^P ⊆ PP`), and
     `P^{C_=P}_{tt} ⊆ PP`.
   - **Theorem 3 (`P^{PP[O(log n)]} ⊆ P^{PP}_{tt} = PP`):** concrete adaptive query tree `QTree`
     compiled to `2 ^ D - 1` parallel queries (`fr96_p_pp_log_adaptive_subset_pp`).
   - **Theorem 4 (Circuits over `LTF` Gates & Adaptive Boundary):** `fr96_circuit_over_ltf_compile`
     plus the polynomial-vs-exponential adaptive tree size contrast (`qtreeSize_log_poly_bound` vs.
     `qtreeSize_linear_superpoly`).
4. **Live Bridges to Published Modules:**
   - **Toda Bounded Arithmetic (`PNP.BKZTodaCollapseBoundedArith`):** connects Toda's
     modulus-amplifying polynomials `todaPoly k` (acting directly on `GapFunc` via `GapFunc.evalPoly`)
     and `bkz_toda_bounded_arith_synthesis` alongside Fortnow–Reingold's `P^{PP}_{tt} = PP`.
   - **Arbitrary-Weight Threshold Gates (`PNP.ThresholdGateRestrictionCore`):** compiles any
     `ThresholdGateRestrictionCore.Gate n` into a `GapFunc (Fin n → Bool)` (`thresholdGateToGapFunc`)
     and proves that any `m`-ary Boolean combination of such gates compiles into a single `GapFunc`
     (`fr96_threshold_gates_tt_compile`).
   - **Depth-3 Threshold Circuits (`PNP.Depth3ThresholdCircuitCore`):** compiles any
     `Depth3ThresholdCircuitCore.Depth3Circuit V` into a `GapFunc (V → Bool)`
     (`depth3CircuitToGapFunc`) and proves that any `m`-ary Boolean combination of depth-3
     threshold circuits compiles into a single `GapFunc` (`fr96_depth3_circuits_tt_compile`).

## Honest Scope Caveats

- **Witness-table uniformity:** `GapFunc` and `BinaryPP` formalize finite witness-table counting
  functions (`α → (Fin b → Bool) → WitnessSign`) with explicit constructive closure combinators
  and polynomial bit-length bounds `(n + 2) ^ c`, rather than clocked Turing-machine encodings.
  All closure combinators (`add`, `sub`, `mul`, `finSum`, `boolVecSum`, `finProd`, `pow`,
  `newmanSq`, `fr96CompileDet`, `fr96CompileGap`) are computable Lean definitions, so uniformity
  transfers immediately once a clocked machine model is instantiated for the base witness tables.
- **Exact bit-length vs. polynomial degree:** for `m` queries of bit-length at most `b` (padded to
  `d = b + 2`) and `t = Nat.log 2 (m + 1) + 2`, the Newman numerator polynomial `Q_{d, t}` has
  degree `2 * t * d = O(b * log m)` (total degree `2 * m * t * d = O(m * b * log m)` across all
  `m` queries). Because multiplying `2 * t * d` copies of a `b`-bit `GapFunc` adds `O(b)` witness
  bits per factor, the exact compiled witness bit-length of `fr96CompileDet` is
  `m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3) = O(m * b^2 * log m)` — strictly
  polynomial in `(m, b)` and strictly `O(m * log m)` in the query arity `m`.
- **Non-adaptive vs. adaptive and path-dependent queries:** `PP^{PP}_{tt} = PP` holds for
  non-adaptive truth-table queries `g_1(x), …, g_m(x)` that depend only on the input `x` (not on
  the base `PP` machine's random tape `r_E`). Whether `PP` is closed under adaptive polynomial-depth
  queries (`P^{PP} = PP`, where Toda's `PH ⊆ P^{PP}` resides), path-dependent parallel queries
  (`PP^{||PP}`), or equals `PSPACE` remains open.

## References

- Lance Fortnow and Nick Reingold, *`PP` Is Closed under Truth-Table Reductions*,
  *Information and Computation* 124(1):1–6, 1996, `doi:10.1006/inco.1996.0001`.
- Richard Beigel, Nick Reingold, and Daniel Spielman, *`PP` Is Closed under Intersection*,
  *Journal of Computer and System Sciences* 50(2):191–202, 1995.
- Seinosuke Toda, *`PP` Is as Hard as the Polynomial-Time Hierarchy*,
  *SIAM Journal on Computing* 20(5):865–877, 1991.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PPTruthTableClosureFR96Atlas

open scoped BigOperators
open PNP.FR96GapPCertificateCore
open PNP.FR96RationalSymPolyClosureCore
open PNP.FR96PPTruthTableClosureTheorem

/-! ## Section 1: Live Bridge to `PNP.BKZTodaCollapseBoundedArith` -/

/-- Applying Toda's `k`-fold modulus-amplifying polynomial `todaPoly k` (from
`PNP.BKZTodaCollapseBoundedArith`) to any `GapFunc α` produces a `GapFunc α` whose evaluation is
`(todaPoly k).eval (g.eval x)` with polynomial degree at most `3 ^ k`. -/
theorem fr96_todaPoly_on_gapFunc {α : Type} (k : Nat) (g : GapFunc α) :
    let h := g.evalPoly (PNP.BKZTodaCollapseBoundedArith.todaPoly k)
    (PNP.BKZTodaCollapseBoundedArith.todaPoly k).natDegree ≤ 3 ^ k ∧
    ∀ x : α, h.eval x = (PNP.BKZTodaCollapseBoundedArith.todaPoly k).eval (g.eval x) :=
  ⟨PNP.BKZTodaCollapseBoundedArith.todaPoly_natDegree_le k,
   fun x => GapFunc.eval_evalPoly (PNP.BKZTodaCollapseBoundedArith.todaPoly k) g x⟩

/-! ## Section 2: Live Bridge to `PNP.ThresholdGateRestrictionCore` -/

/-- Rewriting `ThresholdGateRestrictionCore.wsum` over a wire list as an indexed `Fin` sum. -/
theorem wsum_eq_sum_fin {n : Nat} (v : PNP.ThresholdGateRestrictionCore.Src n → Bool)
    (ws : List (PNP.ThresholdGateRestrictionCore.Src n × Int)) :
    PNP.ThresholdGateRestrictionCore.wsum v ws =
      ∑ j : Fin ws.length, if v (ws[j.val]).1 then (ws[j.val]).2 else 0 := by
  induction ws with
  | nil => simp [PNP.ThresholdGateRestrictionCore.wsum]
  | cons p ps ih =>
      rw [PNP.ThresholdGateRestrictionCore.wsum_cons, ih]
      let ws' := p :: ps
      exact (Fin.sum_univ_succ (fun j : Fin (ps.length + 1) =>
        if v (ws'[j.val]).1 then (ws'[j.val]).2 else 0)).symm

/-- Compile any arbitrary-weight `ThresholdGateRestrictionCore.Gate n` (evaluated directly on input
wires via `srcVal x []`) into a `GapFunc (Fin n → Bool)`. -/
def thresholdGateToGapFunc {n : Nat} (g : PNP.ThresholdGateRestrictionCore.Gate n) :
    GapFunc (Fin n → Bool) :=
  (GapFunc.finSumAuto fun j : Fin g.wires.length =>
    GapFunc.scale (g.wires[j.val]).2
      (GapFunc.ofBool fun x : Fin n → Bool =>
        PNP.ThresholdGateRestrictionCore.srcVal x [] (g.wires[j.val]).1)).sub
    (GapFunc.const (g.thr - 1))

/-- Exact evaluation of `thresholdGateToGapFunc`. -/
theorem eval_thresholdGateToGapFunc {n : Nat} (g : PNP.ThresholdGateRestrictionCore.Gate n)
    (x : Fin n → Bool) :
    (thresholdGateToGapFunc g).eval x =
      PNP.ThresholdGateRestrictionCore.wsum
        (PNP.ThresholdGateRestrictionCore.srcVal x []) g.wires - (g.thr - 1) := by
  unfold thresholdGateToGapFunc
  rw [GapFunc.eval_sub, GapFunc.eval_finSumAuto, GapFunc.eval_const, wsum_eq_sum_fin]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GapFunc.eval_scale, GapFunc.eval_ofBool]
  cases PNP.ThresholdGateRestrictionCore.srcVal x [] (g.wires[j.val]).1 <;> simp

/-- `thresholdGateToGapFunc g` is strictly positive iff the threshold gate fires on `x`. -/
theorem thresholdGateToGapFunc_pos_iff {n : Nat} (g : PNP.ThresholdGateRestrictionCore.Gate n)
    (x : Fin n → Bool) :
    0 < (thresholdGateToGapFunc g).eval x ↔
      g.fire (PNP.ThresholdGateRestrictionCore.srcVal x []) = true := by
  rw [eval_thresholdGateToGapFunc]
  unfold PNP.ThresholdGateRestrictionCore.Gate.fire
  simp only [decide_eq_true_eq]
  omega

/-- Witness bit-length bound for `thresholdGateToGapFunc` in terms of wire count and weight
bit-length `W`. -/
theorem bits_thresholdGateToGapFunc_le {n : Nat} (W : Nat)
    (g : PNP.ThresholdGateRestrictionCore.Gate n)
    (hw : ∀ j : Fin g.wires.length,
      (GapFunc.const (g.wires[j.val]).2 : GapFunc (Fin n → Bool)).bits ≤ W)
    (ht : (GapFunc.const (g.thr - 1) : GapFunc (Fin n → Bool)).bits ≤ W) :
    (thresholdGateToGapFunc g).bits ≤ (Nat.log 2 g.wires.length + 1) + W + 1 := by
  unfold thresholdGateToGapFunc
  rw [GapFunc.bits_sub]
  have hsum : (GapFunc.finSumAuto fun j : Fin g.wires.length =>
      GapFunc.scale (g.wires[j.val]).2
        (GapFunc.ofBool fun x : Fin n → Bool =>
          PNP.ThresholdGateRestrictionCore.srcVal x [] (g.wires[j.val]).1)).bits ≤
      (Nat.log 2 g.wires.length + 1) + W := by
    refine GapFunc.bits_finSumAuto_le W _ fun j => ?_
    rw [GapFunc.bits_scale, GapFunc.bits_ofBool, add_zero]
    exact hw j
  omega

/-- **Live Threshold-Gate Truth-Table Bridge (`fr96_threshold_gates_tt_compile`):**
any `m`-input Boolean combiner `E : (Fin m → Bool) → Bool` applied to `m` gates from
`PNP.ThresholdGateRestrictionCore.Gate n` (each with at most `L` wires and weight bit-length at
most `W`) compiles to a single `GapFunc (Fin n → Bool)` via Fortnow–Reingold truth-table closure. -/
theorem fr96_threshold_gates_tt_compile {n m : Nat} (L W : Nat)
    (gates : Fin m → PNP.ThresholdGateRestrictionCore.Gate n)
    (hL : ∀ i, (gates i).wires.length ≤ L)
    (hw : ∀ i (j : Fin (gates i).wires.length),
      (GapFunc.const ((gates i).wires[j.val]).2 : GapFunc (Fin n → Bool)).bits ≤ W)
    (ht : ∀ i, (GapFunc.const ((gates i).thr - 1) : GapFunc (Fin n → Bool)).bits ≤ W)
    (E : (Fin m → Bool) → Bool) :
    let b := (Nat.log 2 L + 1) + W + 1
    ∃ G : GapFunc (Fin n → Bool),
      G.bits = m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3) ∧
      (∀ x, G.eval x ≠ 0) ∧
      (∀ x, decide (0 < G.eval x) =
        E (fun i => (gates i).fire (PNP.ThresholdGateRestrictionCore.srcVal x []))) := by
  intro b
  let gs : Fin m → GapFunc (Fin n → Bool) := fun i => thresholdGateToGapFunc (gates i)
  have hgs : ∀ i, (gs i).bits ≤ b := fun i => by
    have h1 := bits_thresholdGateToGapFunc_le W (gates i) (hw i) (ht i)
    have hlog : Nat.log 2 (gates i).wires.length ≤ Nat.log 2 L := Nat.log_mono_right (hL i)
    dsimp only [gs, b]
    omega
  obtain ⟨G, hbits, hne, heval⟩ := fr96_p_pp_tt_finite b gs hgs (fun _ v => E v)
  refine ⟨G, hbits, hne, fun x => ?_⟩
  rw [heval x]
  congr 1
  funext i
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact thresholdGateToGapFunc_pos_iff (gates i) x)

/-! ## Section 3: Live Bridge to `PNP.Depth3ThresholdCircuitCore` -/

/-- Compile any `Depth3ThresholdCircuitCore.Depth3Circuit V` into a `GapFunc (V → Bool)` whose
strict positivity agrees with `C.eval`. -/
def depth3CircuitToGapFunc {V : Type}
    (C : PNP.Depth3ThresholdCircuitCore.Depth3Circuit V) : GapFunc (V → Bool) :=
  (GapFunc.finSumAuto fun j : Fin C.s =>
    GapFunc.scale (C.wt j) (GapFunc.ofBool fun a : V → Bool => (C.mid j).eval a)).sub
    (GapFunc.const (C.θ - 1))

/-- Exact evaluation of `depth3CircuitToGapFunc C`: equals `C.linForm a - (C.θ - 1)`. -/
theorem eval_depth3CircuitToGapFunc {V : Type}
    (C : PNP.Depth3ThresholdCircuitCore.Depth3Circuit V) (a : V → Bool) :
    (depth3CircuitToGapFunc C).eval a = C.linForm a - (C.θ - 1) := by
  unfold depth3CircuitToGapFunc PNP.Depth3ThresholdCircuitCore.Depth3Circuit.linForm
  rw [GapFunc.eval_sub, GapFunc.eval_finSumAuto, GapFunc.eval_const]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [GapFunc.eval_scale, GapFunc.eval_ofBool]
  unfold PNP.Depth3ThresholdCircuitCore.boolInt
  rfl

/-- `depth3CircuitToGapFunc C` is strictly positive iff `C.eval a = true`. -/
theorem depth3CircuitToGapFunc_pos_iff {V : Type}
    (C : PNP.Depth3ThresholdCircuitCore.Depth3Circuit V) (a : V → Bool) :
    0 < (depth3CircuitToGapFunc C).eval a ↔ C.eval a = true := by
  rw [eval_depth3CircuitToGapFunc]
  unfold PNP.Depth3ThresholdCircuitCore.Depth3Circuit.eval
  simp only [decide_eq_true_eq]
  omega

/-- Witness bit-length bound for `depth3CircuitToGapFunc C` in terms of middle fan-in `C.s` and
top-weight bit-length `W`. -/
theorem bits_depth3CircuitToGapFunc_le {V : Type} (W : Nat)
    (C : PNP.Depth3ThresholdCircuitCore.Depth3Circuit V)
    (hw : ∀ j : Fin C.s, (GapFunc.const (C.wt j) : GapFunc (V → Bool)).bits ≤ W)
    (ht : (GapFunc.const (C.θ - 1) : GapFunc (V → Bool)).bits ≤ W) :
    (depth3CircuitToGapFunc C).bits ≤ (Nat.log 2 C.s + 1) + W + 1 := by
  unfold depth3CircuitToGapFunc
  rw [GapFunc.bits_sub]
  have hsum : (GapFunc.finSumAuto fun j : Fin C.s =>
      GapFunc.scale (C.wt j) (GapFunc.ofBool fun a : V → Bool => (C.mid j).eval a)).bits ≤
      (Nat.log 2 C.s + 1) + W := by
    refine GapFunc.bits_finSumAuto_le W _ fun j => ?_
    rw [GapFunc.bits_scale, GapFunc.bits_ofBool, add_zero]
    exact hw j
  omega

/-- **Live Depth-3 Threshold Circuit Bridge (`fr96_depth3_circuits_tt_compile`):**
any `m`-input Boolean combiner `E : (Fin m → Bool) → Bool` over `m` circuits from
`PNP.Depth3ThresholdCircuitCore.Depth3Circuit V` (each with at most `S` middle gates and
top-weight bit-length at most `W`) compiles to a single `GapFunc (V → Bool)` via Fortnow–Reingold
truth-table closure. -/
theorem fr96_depth3_circuits_tt_compile {V : Type} {m : Nat} (S W : Nat)
    (Cs : Fin m → PNP.Depth3ThresholdCircuitCore.Depth3Circuit V)
    (hS : ∀ i, (Cs i).s ≤ S)
    (hw : ∀ i (j : Fin (Cs i).s), (GapFunc.const ((Cs i).wt j) : GapFunc (V → Bool)).bits ≤ W)
    (ht : ∀ i, (GapFunc.const ((Cs i).θ - 1) : GapFunc (V → Bool)).bits ≤ W)
    (E : (Fin m → Bool) → Bool) :
    let b := (Nat.log 2 S + 1) + W + 1
    ∃ G : GapFunc (V → Bool),
      G.bits = m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3) ∧
      (∀ a, G.eval a ≠ 0) ∧
      (∀ a, decide (0 < G.eval a) = E (fun i => (Cs i).eval a)) := by
  intro b
  let gs : Fin m → GapFunc (V → Bool) := fun i => depth3CircuitToGapFunc (Cs i)
  have hgs : ∀ i, (gs i).bits ≤ b := fun i => by
    have h1 := bits_depth3CircuitToGapFunc_le W (Cs i) (hw i) (ht i)
    have hlog : Nat.log 2 (Cs i).s ≤ Nat.log 2 S := Nat.log_mono_right (hS i)
    dsimp only [gs, b]
    omega
  obtain ⟨G, hbits, hne, heval⟩ := fr96_p_pp_tt_finite b gs hgs (fun _ v => E v)
  refine ⟨G, hbits, hne, fun a => ?_⟩
  rw [heval a]
  congr 1
  funext i
  exact Bool.eq_iff_iff.mpr (by
    simp only [decide_eq_true_eq]
    exact depth3CircuitToGapFunc_pos_iff (Cs i) a)

/-! ## Section 4: Unified Fortnow–Reingold (1996) Grand Atlas -/

/-- Packaged statements of all Fortnow–Reingold (1996) pillars and live repository bridges.
Every field is a closed kernel-checked theorem. -/
structure PPTruthTableClosureFR96AtlasPackage : Prop where
  -- Strictly binary `PP` witness tables coincide with `GapFunc` `PP` witness tables.
  binaryPP_equiv : ∀ L : LangFamily, InBinaryPPFamily L ↔ InPPFamily L
  -- Newman `{0, 1}` rational indicator probability bounds and sign approximation.
  newman_indicator_pillar : ∀ (d t : Nat) (y : ℤ), y ≠ 0 → |y| < (2 : ℤ) ^ d →
    newmanInd0 d t y + newmanInd1 d t y = 1 ∧
    (∀ b : Bool, 0 ≤ newmanInd d t b y ∧ newmanInd d t b y ≤ 1) ∧
    1 - 1 / ((9 : ℚ) ^ t + 1) ≤ newmanInd d t (posBit y) y ∧
    |newmanSignRat d t y - signRat y| ≤ 2 / ((9 : ℚ) ^ t + 1) ∧
    (1 ≤ t → |newmanSignRat d t y - signRat y| ≤ 2 / ((3 : ℚ) ^ t - 1))
  -- Product probability distribution identity `∑_v w_v = 1`, `w_{v*} ≥ 1 - m * ε`, and
  -- simultaneous common-denominator clearing `G = D * F` (`G_2 = D_2 * F`).
  prod_dist_and_clearing_pillar : ∀ (m d t : Nat) (y : Fin m → ℤ) (E : (Fin m → Bool) → ℤ),
    (∀ i : Fin m, y i ≠ 0 ∧ |y i| < (2 : ℤ) ^ d) →
      let p : Fin m → Bool → ℚ := fun i b => newmanInd d t b (y i)
      let vStar : Fin m → Bool := fun i => posBit (y i)
      (∑ v : Fin m → Bool, prodWeight p v) = 1 ∧
      1 - (m : ℚ) * (1 / ((9 : ℚ) ^ t + 1)) ≤ prodWeight p vStar ∧
      0 < fr96CommonDen d t y ∧
      ((fr96ClearedGapVal d t y E : ℤ) : ℚ) =
        ((fr96CommonDen d t y : ℤ) : ℚ) * fr96RationalEval d t y E ∧
      ((fr96ClearedGapValTwo d t y E : ℤ) : ℚ) =
        ((fr96CommonDenTwo d t y : ℤ) : ℚ) * fr96RationalEval d t y E
  -- Finite-domain Fortnow–Reingold truth-table compilation with explicit bit-length.
  p_pp_tt_finite_pillar : ∀ (α : Type) (m b : Nat) (gs : Fin m → GapFunc α),
    (∀ i, (gs i).bits ≤ b) → ∀ (E : α → (Fin m → Bool) → Bool),
      ∃ G : GapFunc α,
        G.bits = m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3) ∧
        (∀ x, G.eval x ≠ 0) ∧
        (∀ x, decide (0 < G.eval x) = E x (fun i => decide (0 < (gs i).eval x)))
  -- Theorem 1 (FR96 Theorem 3.1): `P^{PP}_{tt} = PP`.
  p_pp_tt_eq_pp : ∀ L : LangFamily, InPTT_PPFamily L ↔ InPPFamily L
  -- Theorem 2a: full non-adaptive `PP^{PP}_{tt} = PP`.
  pp_pp_tt_eq_pp : ∀ L : LangFamily, InPPTT_PPFamily L ↔ InPPFamily L
  -- Theorem 2b: bounded-error `BPP^{PP}_{tt} = PP`.
  bpp_pp_tt_eq_pp : ∀ L : LangFamily, InBPPTT_PPFamily L ↔ InPPFamily L
  -- Boolean, symmetric, and counting-class closures (`¬`, `∧`, `∨`, `SYM_m`, `NP`, `BPP`, `C_=P`,
  -- `coC_=P`, `P^{NP}_{tt}`, `P^{C_=P}_{tt}`).
  boolean_and_counting_closures :
    (∀ L, InPPFamily L → InPPFamily (fun n x => !L n x)) ∧
    (∀ L₁ L₂, InPPFamily L₁ → InPPFamily L₂ → InPPFamily (fun n x => L₁ n x && L₂ n x)) ∧
    (∀ L₁ L₂, InPPFamily L₁ → InPPFamily L₂ → InPPFamily (fun n x => L₁ n x || L₂ n x)) ∧
    (∀ L, InNPFamily L → InPPFamily L) ∧
    (∀ L, InBPPFamily L → InPPFamily L) ∧
    (∀ L, InCeqPFamily L → InPPFamily L) ∧
    (∀ L, InCoCeqPFamily L → InPPFamily L) ∧
    (∀ L, InPTT_NPFamily L → InPPFamily L) ∧
    (∀ L, InPTT_CeqPFamily L → InPPFamily L)
  -- Theorem 3: adaptive logarithmic-query closure `P^{PP[O(log n)]} ⊆ P^{PP}_{tt} = PP`.
  adaptive_log_subset_pp : ∀ L : LangFamily,
    InPAdaptiveLogPPFamily L → InPTT_PPFamily L ∧ InPPFamily L
  -- Theorem 4: arbitrary Boolean combiners over `LTF` gates + adaptive `P^{PP}` boundary contrast.
  circuit_over_ltf_and_boundary :
    (∀ (n m W : Nat) (gates : Fin m → LTFGate n),
      (∀ i j, (GapFunc.const ((gates i).weights j) : GapFunc (Fin n → Bool)).bits ≤ W) →
      (∀ i, (GapFunc.const ((gates i).threshold - 1) : GapFunc (Fin n → Bool)).bits ≤ W) →
      ∀ (E : (Fin m → Bool) → Bool),
        let b := (Nat.log 2 n + 1) + W + 1
        ∃ G : GapFunc (Fin n → Bool),
          G.bits = m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3) ∧
          (∀ x, G.eval x ≠ 0) ∧
          (∀ x, decide (0 < G.eval x) = E (fun i => (gates i).eval x))) ∧
    (∀ n c_d c_0 D : Nat, D ≤ c_d * Nat.log 2 (n + 2) + c_0 →
      qtreeSize D ≤ (n + 2) ^ (c_d + c_0)) ∧
    (∀ k : Nat, ∃ n : Nat, (n + 2) ^ k < qtreeSize n)
  -- Bridge 1: Toda's modulus-amplifying polynomials acting on `GapFunc` + BKZ Toda collapse.
  toda_bridge :
    (∀ (α : Type) (k : Nat) (g : GapFunc α),
      (PNP.BKZTodaCollapseBoundedArith.todaPoly k).natDegree ≤ 3 ^ k ∧
      ∀ x : α, (g.evalPoly (PNP.BKZTodaCollapseBoundedArith.todaPoly k)).eval x =
        (PNP.BKZTodaCollapseBoundedArith.todaPoly k).eval (g.eval x)) ∧
    (∀ (p : Nat) [Fact p.Prime] (N t : Nat) (s : Fin N → ℤ),
      (PNP.BKZTodaCollapseBoundedArith.todaPoly t).natDegree ≤ 3 ^ t ∧
      (∑ i : Fin N,
        (((PNP.BKZTodaCollapseBoundedArith.todaPoly t).eval (1 - (s i) ^ (p - 1)) : ℤ) :
          ZMod (p ^ (2 ^ t)))) =
        ((Finset.univ.filter fun i : Fin N => (p : ℤ) ∣ s i).card : ZMod (p ^ (2 ^ t))))
  -- Bridge 2: truth-table compilation over `PNP.ThresholdGateRestrictionCore.Gate`.
  threshold_gate_bridge :
    ∀ (n m L W : Nat) (gates : Fin m → PNP.ThresholdGateRestrictionCore.Gate n),
      (∀ i, (gates i).wires.length ≤ L) →
      (∀ i (j : Fin (gates i).wires.length),
        (GapFunc.const ((gates i).wires[j.val]).2 : GapFunc (Fin n → Bool)).bits ≤ W) →
      (∀ i, (GapFunc.const ((gates i).thr - 1) : GapFunc (Fin n → Bool)).bits ≤ W) →
      ∀ (E : (Fin m → Bool) → Bool),
        let b := (Nat.log 2 L + 1) + W + 1
        ∃ G : GapFunc (Fin n → Bool),
          G.bits = m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3) ∧
          (∀ x, G.eval x ≠ 0) ∧
          (∀ x, decide (0 < G.eval x) =
            E (fun i => (gates i).fire (PNP.ThresholdGateRestrictionCore.srcVal x [])))
  -- Bridge 3: truth-table compilation over `PNP.Depth3ThresholdCircuitCore.Depth3Circuit`.
  depth3_threshold_bridge :
    ∀ (V : Type) (m S W : Nat) (Cs : Fin m → PNP.Depth3ThresholdCircuitCore.Depth3Circuit V),
      (∀ i, (Cs i).s ≤ S) →
      (∀ i (j : Fin (Cs i).s), (GapFunc.const ((Cs i).wt j) : GapFunc (V → Bool)).bits ≤ W) →
      (∀ i, (GapFunc.const ((Cs i).θ - 1) : GapFunc (V → Bool)).bits ≤ W) →
      ∀ (E : (Fin m → Bool) → Bool),
        let b := (Nat.log 2 S + 1) + W + 1
        ∃ G : GapFunc (V → Bool),
          G.bits = m + 2 * m * (Nat.log 2 (m + 1) + 2) * (b + 2) * (b + 3) ∧
          (∀ a, G.eval a ≠ 0) ∧
          (∀ a, decide (0 < G.eval a) = E (fun i => (Cs i).eval a))

/-- **Grand Capstone Atlas (`pp_truth_table_closure_fr96_atlas`):**
all fields of `PPTruthTableClosureFR96AtlasPackage` hold from Lean's standard axioms alone. -/
theorem pp_truth_table_closure_fr96_atlas : PPTruthTableClosureFR96AtlasPackage where
  binaryPP_equiv := inBinaryPPFamily_iff_inPPFamily
  newman_indicator_pillar d t y hne hyd :=
    ⟨newmanInd0_add_newmanInd1 d t y,
     fun b => ⟨newmanInd_nonneg d t b hne hyd, newmanInd_le_one d t b hne hyd⟩,
     newmanInd_posBit_ge d t hne hyd,
     newmanSignRat_approx_nine d t hne hyd,
     fun ht => newmanSignRat_approx_three d t ht hne hyd⟩
  prod_dist_and_clearing_pillar m d t y E hy := by
    have hBne : ∀ i : Fin m, (newmanDenPoly d t).eval (y i) ≠ 0 :=
      fun i => ne_of_gt (newmanDenPoly_pos d t (hy i).1 (hy i).2)
    have hε0 : (0 : ℚ) ≤ 1 / ((9 : ℚ) ^ t + 1) := by positivity
    have hε1 : (1 : ℚ) / ((9 : ℚ) ^ t + 1) ≤ 1 := by
      have h9 : (1 : ℚ) ≤ (9 : ℚ) ^ t + 1 := by
        have : (0 : ℚ) ≤ (9 : ℚ) ^ t := by positivity
        linarith
      exact div_le_one_of_le₀ h9 (by linarith)
    have hconc := prodWeight_true_vec_ge
      (fun i b => newmanInd d t b (y i)) (fun i => posBit (y i)) hε0 hε1
      (fun i => newmanInd_posBit_ge d t (hy i).1 (hy i).2)
    exact ⟨sum_prodWeight_eq_one _ (fun i => newmanInd0_add_newmanInd1 d t (y i)),
      le_trans hconc.1 hconc.2,
      fr96CommonDen_pos d t y hy,
      fr96_denominator_clearing_identity d t y E hBne,
      fr96_denominator_clearing_identity_two d t y E hBne⟩
  p_pp_tt_finite_pillar _ _ b gs hb E := fr96_p_pp_tt_finite b gs hb E
  p_pp_tt_eq_pp := fr96_p_pp_tt_eq_pp_family
  pp_pp_tt_eq_pp := fr96_pp_pp_tt_eq_pp_family
  bpp_pp_tt_eq_pp := fr96_bpp_pp_tt_eq_pp_family
  boolean_and_counting_closures :=
    ⟨fun _ h => pp_closed_under_complement h,
     fun _ _ h₁ h₂ => pp_closed_under_and h₁ h₂,
     fun _ _ h₁ h₂ => pp_closed_under_or h₁ h₂,
     fun _ h => np_subset_pp h,
     fun _ h => bpp_subset_pp h,
     fun _ h => ceqp_subset_pp h,
     fun _ h => coceqp_subset_pp h,
     fun _ h => ptt_np_subset_pp h,
     fun _ h => ptt_ceqp_subset_pp h⟩
  adaptive_log_subset_pp _ h := fr96_p_pp_log_adaptive_subset_pp h
  circuit_over_ltf_and_boundary :=
    ⟨fun _ _ W gates hw ht E => fr96_circuit_over_ltf_compile W gates hw ht E,
     qtreeSize_log_poly_bound,
     qtreeSize_linear_superpoly⟩
  toda_bridge :=
    ⟨fun _ k g => fr96_todaPoly_on_gapFunc k g,
     fun p _ N t s => (PNP.BKZTodaCollapseBoundedArith.bkz_toda_bounded_arith_synthesis p).2.1 N t s⟩
  threshold_gate_bridge _ _ L W gates hL hw ht E :=
    fr96_threshold_gates_tt_compile L W gates hL hw ht E
  depth3_threshold_bridge _ _ S W Cs hS hw ht E :=
    fr96_depth3_circuits_tt_compile S W Cs hS hw ht E

end PNP.PPTruthTableClosureFR96Atlas
