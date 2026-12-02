/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TardosLovaszThetaMonotoneFunction
import PNP.GKRSTFNPBlackBoxAndMonotoneSeps
import PNP.MonotoneNCHierarchyCore

/-!
# Polynomial-Size Non-Monotone Circuits & Exponential Monotone-vs.-Non-Monotone Circuit Separation

This module establishes two complementary, fully transparent exponential separations between
monotone circuit complexity (`mP`) and non-monotone polynomial-size circuit complexity (`P/poly`),
following Éva Tardos (1988) and the Göös–Kamath–Robere–Sokolov (2019) lifted-Tseitin `mSP_{𝔽₂}`
framework:

1. **General Boolean Circuits (`InGeneralPPoly`) & Verifiable Circuit Builder:**
   - Defines `ComputesGeneralFn C f` and `InGeneralPPoly F` (polynomial-size `InterpCircuit n`
     families, directly paralleling `PNP.MonotoneNCHierarchyCore.InMonotoneP`), and proves
     `monotoneP_subset_generalPPoly : ∀ F, InMonotoneP F → InGeneralPPoly F`.
   - Provides a composable, acyclic gate-list builder (`pushNot`, `pushAnd`, `pushOr`, `pushXor`,
     `pushMux`, `pushOrList`) with exact wire-evaluation and size-accounting invariants.

2. **Constructive `𝔽₂` Row-Echelon Gaussian Elimination & `mSP_{𝔽₂} ⊆ P/poly` Compiler
   (`mspToGeneralCircuit`):**
   - Formalizes incremental upper-triangular `𝔽₂` row-echelon basis maintenance (`reduceVec`,
     `insertVec`) and proves exact equivalence `InBasisSpan hasP piv v ↔ ∀ j, reduceVec hasP piv v j = false`.
   - Compiles ANY `P : MonotoneSpanProgram (ZMod 2) n` into an explicit well-formed general
     Boolean circuit `mspToGeneralCircuit P : InterpCircuit n` of size
     `≤ (P.rows + 1) * (9 * P.cols ^ 2 + 6 * P.cols) + P.cols + 1` satisfying
     `∀ u, (mspToGeneralCircuit P).eval u = mspEvalBool P u` (`mspToGeneralCircuit_spec`).

3. **Unconditional Self-Contained Exponential `mP ⊊ P/poly` Separation (Zero Unproved Oracles):**
   - Instantiates `mspToGeneralCircuit` on the lifted 4D-grid Tseitin `MonotoneSpanProgram (ZMod 2)`
     from `PNP.GKRSTFNPBlackBoxAndMonotoneSeps` (`tardosLinearFn g hg`), proving:
     - `tardosLinearFn g hg` is strictly monotone;
     - `tardosLinearFn g hg` is computed by an explicit well-formed general Boolean circuit
       `tardosLinearCircuit g hg` of polynomial size `≤ 2 ^ 21 * (n + 2) ^ 27`;
     - Every well-formed `MonotoneCircuit n` computing `tardosLinearFn g hg` requires exponential
       size `2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)` with `d = (g^3 / 9 - 1) / 3`
       (`tardos_unconditional_mP_vs_PPoly_exp_gap`).
   - Packages `tardosLinearFamily : BoolFamily` to prove the unconditional strict inclusion
     `mP_strict_subset_generalPPoly`:
     `(∀ F, InMonotoneP F → InGeneralPPoly F) ∧ ∃ F, IsMonotoneFamily F ∧ InGeneralPPoly F ∧ ¬ InMonotoneP F`.

4. **Tardos's Original (1988) Lovász-Theta Separation (`tardos_msdp_vs_monotoneCircuit_exp_gap` &
   `tardos_theta_gap_of_sdp_poly`):**
   - **Unconditional `MonotoneSDPCircuit` vs. `MonotoneCircuit` gap on `tardosFn`:**
     `lovaszThetaMSDPQ n (k - 1/2)` decides `tardosFn n k` in explicit quadratic SDP size
     `≤ 3 n² + 4 n + 4`, whereas every `MonotoneCircuit (n * n)` computing `tardosFn n (t² + 1)`
     at `n ≥ abVertexThreshold t` requires size `≥ 2 ^ t`.
   - **Explicit Ellipsoid/SDP Polynomial-Size Circuit Interface (`PolyTimeLovaszThetaApprox`):**
     Given any explicit polynomial-size non-monotone circuit computing Tardos's perturbed
     `1 / (8 (n² + 1))`-approximate Lovász-theta threshold `tardosApproxFn`, proves that the
     resulting family is monotone, lies in `InGeneralPPoly`, lies outside `InMonotoneP`, and
     exhibits an explicit `poly(n)` vs. `2^{Ω((n / log² n)^{1/6})}` gap
     (`tardos_theta_gap_of_sdp_poly`, bundled with the unconditional separation in
     `tardos_exponential_monotone_vs_nonmonotone_gap`).

## Literature References

- **Éva Tardos (1988):** *The Gap Between Monotone and Non-Monotone Circuit Complexity Is
  Exponential*, *Combinatorica* 8(1):141–142, 1988, `doi:10.1007/BF02122563`.
- **Noga Alon & Ravi B. Boppana (1987):** *The Monotone Circuit Complexity of Boolean Functions*,
  *Combinatorica* 7(1):1–22, 1987, `doi:10.1007/BF02579196`.
- **Mika Göös, Pritish Kamath, Robert Robere, & Dmitry Sokolov (2019):** *Adventures in Monotone
  Complexity and TFNP*, *Proc. 10th ITCS*, LIPIcs vol. 124, Art. 38, pp. 38:1–38:19, 2019.
- **Mauricio Karchmer & Avi Wigderson (1993):** *On span programs*, *Proc. 8th Structure in
  Complexity Theory*, pp. 102–111, 1993.
-/

namespace PNP.TardosNonMonotonePolyCircuitAndGap

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.MonotoneKWAndRazborovBarrier
open PNP.LovaszThetaSDPInterpolation
open PNP.MonotoneCircuitFromResolutionLB
open PNP.MonotoneNCHierarchyCore
open PNP.GKRSQueryTFNPDuality
open PNP.GKRSMonotoneCircuitFromTFNP
open PNP.GKRSTFNPBlackBoxAndMonotoneSeps
open PNP.AlonBoppanaSunflowerApproxCore
open PNP.TardosLovaszThetaMonotoneFunction

section GeneralPPolyAndCircuitBuilder

/-! ## Section 1: General Non-Monotone `P/poly` (`InGeneralPPoly`) & Verifiable Circuit Builder -/

/-- Predicate asserting that general Boolean circuit `C : InterpCircuit n` is well-formed and
computes `f : Assignment n → Bool`. -/
def ComputesGeneralFn {n : Nat} (C : InterpCircuit n) (f : Assignment n → Bool) : Prop :=
  C.WellFormed ∧ ∀ z : Assignment n, C.eval z = f z

/-- Non-uniform polynomial-size general (non-monotone) Boolean circuit class `P/poly` on
length-indexed `BoolFamily`, directly paralleling `PNP.MonotoneNCHierarchyCore.InMonotoneP`. -/
def InGeneralPPoly (F : BoolFamily) : Prop :=
  ∃ (cS kS : Nat) (C : (n : Nat) → InterpCircuit n),
    ∀ n : Nat,
      ComputesGeneralFn (C n) (F n) ∧
      (C n).size ≤ cS * (n + 2) ^ kS + cS

private theorem monoWire_toInterp_valid {n bound : Nat} :
    ∀ {w : MonoWire n}, w.valid bound = true → w.toInterp.valid bound = true
  | .const _, h => h
  | .var _, _ => rfl
  | .gate _, h => h

private theorem monoGate_toInterp_valid {n bound : Nat} :
    ∀ {g : MonoGate n}, g.valid bound = true → g.toInterp.valid bound = true
  | .and l r, h => by
      have ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨monoWire_toInterp_valid hl, monoWire_toInterp_valid hr⟩
  | .or l r, h => by
      have ⟨hl, hr⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨monoWire_toInterp_valid hl, monoWire_toInterp_valid hr⟩

private theorem monoWire_toInterp_eval {n : Nat} (z : Assignment n) (vals : List Bool) :
    ∀ w : MonoWire n, w.toInterp.eval z vals = w.eval z vals
  | .const _ => rfl
  | .var v => by
      dsimp only [MonoWire.toInterp, InterpWire.eval, MonoWire.eval]
      cases z v <;> rfl
  | .gate _ => rfl

private theorem evalInterpGates_map_toInterp {n : Nat} (z : Assignment n) :
    ∀ (gs : List (MonoGate n)) (acc : List Bool),
      evalInterpGates z (gs.map MonoGate.toInterp) acc = evalMonoGates z gs acc
  | [], acc => rfl
  | g :: gs, acc => by
      simp only [List.map_cons, evalInterpGates, evalMonoGates, List.foldl_cons]
      have hg : g.toInterp.eval z acc = g.eval z acc := by
        cases g with
        | and l r => simp only [MonoGate.toInterp, InterpGate.eval, MonoGate.eval, monoWire_toInterp_eval]
        | or l r => simp only [MonoGate.toInterp, InterpGate.eval, MonoGate.eval, monoWire_toInterp_eval]
      rw [hg]
      exact evalInterpGates_map_toInterp z gs _

/-- Exact embedding of a well-formed `MonotoneCircuit n` into a well-formed `InterpCircuit n`
preserving gate count and Boolean evaluation. -/
theorem monotoneCircuit_toInterpCircuit_spec {n : Nat} (C : MonotoneCircuit n)
    (hWF : C.WellFormed) :
    C.toInterpCircuit.WellFormed ∧
    C.toInterpCircuit.size = C.size ∧
    ∀ z : Assignment n, C.toInterpCircuit.eval z = C.eval z := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · dsimp only [MonotoneCircuit.toInterpCircuit]
    rw [List.length_map]
    exact monoWire_toInterp_valid hWF.1
  · intro i hi
    dsimp only [MonotoneCircuit.toInterpCircuit] at hi ⊢
    rw [List.length_map] at hi
    rw [List.getElem_map]
    exact monoGate_toInterp_valid (hWF.2 i hi)
  · simp [MonotoneCircuit.toInterpCircuit, InterpCircuit.size, MonotoneCircuit.size]
  · intro z
    dsimp only [MonotoneCircuit.toInterpCircuit, InterpCircuit.eval, MonotoneCircuit.eval]
    rw [evalInterpGates_map_toInterp, monoWire_toInterp_eval]

/-- Inclusion `mP ⊆ P/poly`: every monotone polynomial-size circuit family lies in `InGeneralPPoly`. -/
theorem monotoneP_subset_generalPPoly {F : BoolFamily} (hF : InMonotoneP F) :
    InGeneralPPoly F := by
  obtain ⟨cS, kS, C, hC⟩ := hF
  refine ⟨cS, kS, fun n => (C n).toInterpCircuit, fun n => ?_⟩
  obtain ⟨⟨hWF, hev⟩, hsz⟩ := hC n
  have ⟨hWF', hsz', hev'⟩ := monotoneCircuit_toInterpCircuit_spec (C n) hWF
  exact ⟨⟨hWF', fun z => (hev' z).trans (hev z)⟩, by rw [hsz']; exact hsz⟩

/-- Acyclicity invariant for a prefix list of general Boolean gates `gs : List (InterpGate n)`. -/
def WellFormedGates {n : Nat} (gs : List (InterpGate n)) : Prop :=
  ∀ (i : Nat) (hi : i < gs.length), gs[i].valid i = true

/-- Semantic invariant asserting wire `w` is valid for gate list `gs` and evaluates to `f z` for
every input assignment `z`. -/
def WireMatches {n : Nat} (gs : List (InterpGate n)) (w : InterpWire n)
    (f : Assignment n → Bool) : Prop :=
  w.valid gs.length = true ∧ ∀ z : Assignment n, w.eval z (evalInterpGates z gs []) = f z

/-- Prefix extension relation `gs₂ = gs₁ ++ ext` between gate lists. -/
def GateExtends {n : Nat} (gs₁ gs₂ : List (InterpGate n)) : Prop :=
  ∃ ext : List (InterpGate n), gs₂ = gs₁ ++ ext

/-- Reflexivity of `GateExtends`. -/
theorem GateExtends.refl {n : Nat} (gs : List (InterpGate n)) : GateExtends gs gs :=
  ⟨[], (List.append_nil gs).symm⟩

/-- Transitivity of `GateExtends`. -/
theorem GateExtends.trans {n : Nat} {gs₁ gs₂ gs₃ : List (InterpGate n)}
    (h1 : GateExtends gs₁ gs₂) (h2 : GateExtends gs₂ gs₃) : GateExtends gs₁ gs₃ := by
  obtain ⟨e1, rfl⟩ := h1
  obtain ⟨e2, rfl⟩ := h2
  exact ⟨e1 ++ e2, List.append_assoc _ _ _⟩

/-- Prefix stability: extending a gate list preserves `WireMatches` for every earlier wire. -/
theorem WireMatches.of_extends {n : Nat} {gs₁ gs₂ : List (InterpGate n)}
    {w : InterpWire n} {f : Assignment n → Bool}
    (hext : GateExtends gs₁ gs₂) (hm : WireMatches gs₁ w f) :
    WireMatches gs₂ w f := by
  obtain ⟨ext, rfl⟩ := hext
  refine ⟨InterpWire.valid_mono (by simp) hm.1, fun z => ?_⟩
  rw [InterpWire.eval_append z gs₁ ext hm.1]
  exact hm.2 z

/-- Constant wire `.const b` matches the constant function `fun _ => b` on any gate list. -/
theorem wireMatches_const {n : Nat} (gs : List (InterpGate n)) (b : Bool) :
    WireMatches gs (.const b) (fun _ => b) :=
  ⟨rfl, fun _ => rfl⟩

/-- Input literal wire `.lit v true` matches coordinate projection `fun z => z v`. -/
theorem wireMatches_var {n : Nat} (gs : List (InterpGate n)) (v : Fin n) :
    WireMatches gs (.lit v true) (fun z => z v) :=
  ⟨rfl, fun z => by dsimp only [InterpWire.eval]; cases z v <;> rfl⟩

/-- Append one valid gate `g` to `gs`, returning the extended list and new gate wire `.gate gs.length`. -/
def pushGate {n : Nat} (gs : List (InterpGate n)) (g : InterpGate n) :
    List (InterpGate n) × InterpWire n :=
  (gs ++ [g], .gate gs.length)

/-- Exact invariants of `pushGate`: extends `gs` by 1 gate, preserves `WellFormedGates`, and the
returned wire computes `g.eval`. -/
theorem pushGate_spec {n : Nat} {gs : List (InterpGate n)} {g : InterpGate n}
    (hWF : WellFormedGates gs) (hg : g.valid gs.length = true) :
    let res := pushGate gs g
    GateExtends gs res.1 ∧
    res.1.length = gs.length + 1 ∧
    WellFormedGates res.1 ∧
    WireMatches res.1 res.2 (fun z => g.eval z (evalInterpGates z gs [])) := by
  refine ⟨⟨[g], rfl⟩, by simp [pushGate], ?_, ?_⟩
  · intro i hi
    simp only [pushGate, List.length_append, List.length_singleton] at hi ⊢
    by_cases hlt : i < gs.length
    · rw [List.getElem_append_left hlt]
      exact hWF i hlt
    · have heq : i = gs.length := by omega
      subst heq
      simpa [List.getElem_append_right (Nat.le_refl _)] using hg
  · refine ⟨by simp [pushGate, InterpWire.valid], fun z => ?_⟩
    exact evalInterpGates_snoc_getD z gs g

/-- Append a `NOT` gate (`1` gate). -/
def pushNot {n : Nat} (gs : List (InterpGate n)) (w : InterpWire n) :
    List (InterpGate n) × InterpWire n :=
  pushGate gs (.not w)

/-- Specification of `pushNot`. -/
theorem pushNot_spec {n : Nat} {gs : List (InterpGate n)} {w : InterpWire n}
    {f : Assignment n → Bool} (hWF : WellFormedGates gs) (hw : WireMatches gs w f) :
    let res := pushNot gs w
    GateExtends gs res.1 ∧
    res.1.length = gs.length + 1 ∧
    WellFormedGates res.1 ∧
    WireMatches res.1 res.2 (fun z => !(f z)) := by
  have ⟨hext, hlen, hWF', hm⟩ := pushGate_spec hWF (g := .not w) hw.1
  exact ⟨hext, hlen, hWF', ⟨hm.1, fun z => by
    dsimp only [pushNot]
    rw [hm.2 z]; simp [InterpGate.eval, hw.2 z]⟩⟩

/-- Append an `AND` gate (`1` gate). -/
def pushAnd {n : Nat} (gs : List (InterpGate n)) (l r : InterpWire n) :
    List (InterpGate n) × InterpWire n :=
  pushGate gs (.and l r)

/-- Specification of `pushAnd`. -/
theorem pushAnd_spec {n : Nat} {gs : List (InterpGate n)} {l r : InterpWire n}
    {fl fr : Assignment n → Bool}
    (hWF : WellFormedGates gs) (hl : WireMatches gs l fl) (hr : WireMatches gs r fr) :
    let res := pushAnd gs l r
    GateExtends gs res.1 ∧
    res.1.length = gs.length + 1 ∧
    WellFormedGates res.1 ∧
    WireMatches res.1 res.2 (fun z => fl z && fr z) := by
  have hgv : (InterpGate.and l r).valid gs.length = true :=
    Bool.and_eq_true_iff.mpr ⟨hl.1, hr.1⟩
  have ⟨hext, hlen, hWF', hm⟩ := pushGate_spec hWF hgv
  exact ⟨hext, hlen, hWF', ⟨hm.1, fun z => by
    dsimp only [pushAnd]
    rw [hm.2 z]; simp [InterpGate.eval, hl.2 z, hr.2 z]⟩⟩

/-- Append an `OR` gate (`1` gate). -/
def pushOr {n : Nat} (gs : List (InterpGate n)) (l r : InterpWire n) :
    List (InterpGate n) × InterpWire n :=
  pushGate gs (.or l r)

/-- Specification of `pushOr`. -/
theorem pushOr_spec {n : Nat} {gs : List (InterpGate n)} {l r : InterpWire n}
    {fl fr : Assignment n → Bool}
    (hWF : WellFormedGates gs) (hl : WireMatches gs l fl) (hr : WireMatches gs r fr) :
    let res := pushOr gs l r
    GateExtends gs res.1 ∧
    res.1.length = gs.length + 1 ∧
    WellFormedGates res.1 ∧
    WireMatches res.1 res.2 (fun z => fl z || fr z) := by
  have hgv : (InterpGate.or l r).valid gs.length = true :=
    Bool.and_eq_true_iff.mpr ⟨hl.1, hr.1⟩
  have ⟨hext, hlen, hWF', hm⟩ := pushGate_spec hWF hgv
  exact ⟨hext, hlen, hWF', ⟨hm.1, fun z => by
    dsimp only [pushOr]
    rw [hm.2 z]; simp [InterpGate.eval, hl.2 z, hr.2 z]⟩⟩

/-- Append a `XOR` gadget `(a || b) && !(a && b)` (`4` gates). -/
def pushXor {n : Nat} (gs : List (InterpGate n)) (a b : InterpWire n) :
    List (InterpGate n) × InterpWire n :=
  let (gs1, wOr) := pushOr gs a b
  let (gs2, wAnd) := pushAnd gs1 a b
  let (gs3, wNand) := pushNot gs2 wAnd
  pushAnd gs3 wOr wNand

/-- Specification of `pushXor` (`4` gates, exact Boolean `xor`). -/
theorem pushXor_spec {n : Nat} {gs : List (InterpGate n)} {a b : InterpWire n}
    {fa fb : Assignment n → Bool}
    (hWF : WellFormedGates gs) (ha : WireMatches gs a fa) (hb : WireMatches gs b fb) :
    let res := pushXor gs a b
    GateExtends gs res.1 ∧
    res.1.length = gs.length + 4 ∧
    WellFormedGates res.1 ∧
    WireMatches res.1 res.2 (fun z => xor (fa z) (fb z)) := by
  dsimp only [pushXor]
  have ⟨e1, l1, wf1, mOr⟩ := pushOr_spec hWF ha hb
  have ⟨e2, l2, wf2, mAnd⟩ := pushAnd_spec wf1 (ha.of_extends e1) (hb.of_extends e1)
  have ⟨e3, l3, wf3, mNand⟩ := pushNot_spec wf2 mAnd
  have ⟨e4, l4, wf4, mXor⟩ := pushAnd_spec wf3 ((mOr.of_extends e2).of_extends e3) mNand
  refine ⟨e1.trans (e2.trans (e3.trans e4)), by omega, wf4, mXor.1, fun z => ?_⟩
  rw [mXor.2 z]
  dsimp only
  cases fa z <;> cases fb z <;> rfl

/-- Append a 2-to-1 multiplexer gadget `(sel && t) || (!sel && f)` (`4` gates). -/
def pushMux {n : Nat} (gs : List (InterpGate n)) (sel t f : InterpWire n) :
    List (InterpGate n) × InterpWire n :=
  let (gs1, wNsel) := pushNot gs sel
  let (gs2, wThen) := pushAnd gs1 sel t
  let (gs3, wElse) := pushAnd gs2 wNsel f
  pushOr gs3 wThen wElse

/-- Specification of `pushMux` (`4` gates, exact `if fsel z then ft z else ff z`). -/
theorem pushMux_spec {n : Nat} {gs : List (InterpGate n)} {sel t f : InterpWire n}
    {fsel ft ff : Assignment n → Bool}
    (hWF : WellFormedGates gs) (hsel : WireMatches gs sel fsel)
    (ht : WireMatches gs t ft) (hf : WireMatches gs f ff) :
    let res := pushMux gs sel t f
    GateExtends gs res.1 ∧
    res.1.length = gs.length + 4 ∧
    WellFormedGates res.1 ∧
    WireMatches res.1 res.2 (fun z => if fsel z then ft z else ff z) := by
  dsimp only [pushMux]
  have ⟨e1, l1, wf1, mNsel⟩ := pushNot_spec hWF hsel
  have ⟨e2, l2, wf2, mThen⟩ := pushAnd_spec wf1 (hsel.of_extends e1) (ht.of_extends e1)
  have ⟨e3, l3, wf3, mElse⟩ := pushAnd_spec wf2 (mNsel.of_extends e2) ((hf.of_extends e1).of_extends e2)
  have ⟨e4, l4, wf4, mOut⟩ := pushOr_spec wf3 (mThen.of_extends e3) mElse
  refine ⟨e1.trans (e2.trans (e3.trans e4)), by omega, wf4, mOut.1, fun z => ?_⟩
  rw [mOut.2 z]
  dsimp only
  cases fsel z <;> cases ft z <;> cases ff z <;> rfl

/-- Append a linear `OR`-chain over a list of wires (`ws.length` gates). -/
def pushOrList {n : Nat} (gs : List (InterpGate n)) :
    List (InterpWire n) → List (InterpGate n) × InterpWire n
  | [] => (gs, .const false)
  | w :: ws =>
      let (gs1, wRest) := pushOrList gs ws
      pushOr gs1 w wRest

/-- Specification of `pushOrList` (`ws.length` gates, exact `List.any`). -/
theorem pushOrList_spec {n : Nat} :
    ∀ (ws : List (InterpWire n)) (fs : List (Assignment n → Bool))
      (gs : List (InterpGate n)),
      ws.length = fs.length →
      WellFormedGates gs →
      (∀ (i : Nat) (h1 : i < ws.length) (h2 : i < fs.length), WireMatches gs ws[i] fs[i]) →
      let res := pushOrList gs ws
      GateExtends gs res.1 ∧
      res.1.length = gs.length + ws.length ∧
      WellFormedGates res.1 ∧
      WireMatches res.1 res.2 (fun z => fs.any (fun f => f z))
  | [], [], gs, _, hWF, _ =>
      ⟨GateExtends.refl gs, by simp [pushOrList], hWF, wireMatches_const gs false⟩
  | w :: ws, f :: fs, gs, hlen, hWF, hmatch => by
      simp only [List.length_cons] at hlen
      have hsub : ∀ (i : Nat) (h1 : i < ws.length) (h2 : i < fs.length),
          WireMatches gs ws[i] fs[i] := fun i h1 h2 =>
        hmatch (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      have ⟨e1, l1, wf1, mRest⟩ := pushOrList_spec ws fs gs (by omega) hWF hsub
      have mw : WireMatches (pushOrList gs ws).1 w f :=
        (hmatch 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)).of_extends e1
      dsimp only [pushOrList]
      have ⟨e2, l2, wf2, mOut⟩ := pushOr_spec wf1 mw mRest
      refine ⟨e1.trans e2, by rw [l2, l1, List.length_cons]; omega, wf2, mOut.1, fun z => ?_⟩
      rw [mOut.2 z]
      simp [List.any_cons]
  | [], _ :: _, _, hlen, _, _ => by simp at hlen
  | _ :: _, [], _, hlen, _, _ => by simp at hlen

end GeneralPPolyAndCircuitBuilder

section F2GaussianEliminationCompiler

/-! ## Section 2: Incremental `𝔽₂` Row-Echelon Elimination & `mSP_{𝔽₂} ⊆ P/poly` Compiler -/

/-- Embed `Bool` into `ZMod 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToF2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- Project `ZMod 2` to `Bool` (`1 ↦ true`, `0 ↦ false`). -/
def f2ToBool (x : ZMod 2) : Bool :=
  decide (x = 1)

private theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem boolToF2_f2ToBool (x : ZMod 2) : boolToF2 (f2ToBool x) = x := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl <;> decide

private theorem f2ToBool_boolToF2 (b : Bool) : f2ToBool (boolToF2 b) = b := by
  cases b <;> decide

private theorem boolToF2_xor (a b : Bool) : boolToF2 (xor a b) = boolToF2 a + boolToF2 b := by
  cases a <;> cases b <;> decide

private theorem boolToF2_and (a b : Bool) : boolToF2 (a && b) = boolToF2 a * boolToF2 b := by
  cases a <;> cases b <;> decide

private theorem boolToF2_eq_zero_iff (b : Bool) : boolToF2 b = 0 ↔ b = false := by
  cases b <;> decide

/-- Pointwise XOR of two `𝔽₂` Boolean vectors of length `c`. -/
def vecXor {c : Nat} (v w : Fin c → Bool) : Fin c → Bool :=
  fun j => xor (v j) (w j)

/-- Zero vector of length `c`. -/
def vecZero (c : Nat) : Fin c → Bool :=
  fun _ => false

/-- Predicate asserting `v` lies in the `𝔽₂`-linear span of the active pivot rows `(hasP, piv)`. -/
def InBasisSpan {c : Nat} (hasP : Fin c → Bool) (piv : Fin c → Fin c → Bool)
    (v : Fin c → Bool) : Prop :=
  ∃ coeff : Fin c → ZMod 2,
    (∀ k : Fin c, hasP k = false → coeff k = 0) ∧
    ∀ j : Fin c, (∑ k : Fin c, coeff k * boolToF2 (piv k j)) = boolToF2 (v j)

/-- Predicate asserting `v` lies in the `𝔽₂`-linear span of a list of row vectors `src`. -/
def InRowListSpan {c : Nat} (src : List (Fin c → Bool)) (v : Fin c → Bool) : Prop :=
  ∃ coeff : Fin src.length → ZMod 2,
    ∀ j : Fin c, (∑ i : Fin src.length, coeff i * boolToF2 ((src[i.val]'i.isLt) j)) = boolToF2 (v j)

private theorem inBasisSpan_zero {c : Nat} (hasP : Fin c → Bool) (piv : Fin c → Fin c → Bool) :
    InBasisSpan hasP piv (vecZero c) :=
  ⟨fun _ => 0, fun _ _ => rfl, fun _ => by simp [vecZero, boolToF2]⟩

private theorem inBasisSpan_xor {c : Nat} {hasP : Fin c → Bool} {piv : Fin c → Fin c → Bool}
    {v w : Fin c → Bool} (hv : InBasisSpan hasP piv v) (hw : InBasisSpan hasP piv w) :
    InBasisSpan hasP piv (vecXor v w) := by
  obtain ⟨c1, h1s, h1e⟩ := hv
  obtain ⟨c2, h2s, h2e⟩ := hw
  refine ⟨fun k => c1 k + c2 k, fun k hk => by dsimp only; rw [h1s k hk, h2s k hk, add_zero], fun j => ?_⟩
  simp only [vecXor, boolToF2_xor, add_mul, Finset.sum_add_distrib, h1e j, h2e j]

private theorem inBasisSpan_single {c : Nat} {hasP : Fin c → Bool} {piv : Fin c → Fin c → Bool}
    (k : Fin c) (hk : hasP k = true) : InBasisSpan hasP piv (piv k) := by
  refine ⟨fun i => if i = k then 1 else 0, fun i hi => ?_, fun j => ?_⟩
  · have hne : i ≠ k := fun h => by rw [h, hk] at hi; cases hi
    simp [hne]
  · simp [Finset.sum_ite_eq']

private theorem inRowListSpan_zero {c : Nat} (src : List (Fin c → Bool)) :
    InRowListSpan src (vecZero c) :=
  ⟨fun _ => 0, fun _ => by simp [vecZero, boolToF2]⟩

private theorem inRowListSpan_xor {c : Nat} {src : List (Fin c → Bool)}
    {v w : Fin c → Bool} (hv : InRowListSpan src v) (hw : InRowListSpan src w) :
    InRowListSpan src (vecXor v w) := by
  obtain ⟨c1, h1⟩ := hv
  obtain ⟨c2, h2⟩ := hw
  refine ⟨fun i => c1 i + c2 i, fun j => ?_⟩
  simp only [vecXor, boolToF2_xor, add_mul, Finset.sum_add_distrib, h1 j, h2 j]

private theorem inRowListSpan_cons_head {c : Nat} (v : Fin c → Bool) (src : List (Fin c → Bool)) :
    InRowListSpan (v :: src) v := by
  refine ⟨fun i => if i.val = 0 then 1 else 0, fun j => ?_⟩
  dsimp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, ↓reduceIte, one_mul, List.getElem_cons_succ]
  have hrest : (∑ i : Fin src.length,
      (if i.val + 1 = 0 then (1 : ZMod 2) else 0) * boolToF2 ((src[i.val]'i.isLt) j)) = 0 :=
    Finset.sum_eq_zero fun i _ => by simp
  rw [hrest, add_zero]
  rfl

private theorem inRowListSpan_cons_tail {c : Nat} (v : Fin c → Bool) {src : List (Fin c → Bool)}
    {w : Fin c → Bool} (hw : InRowListSpan src w) : InRowListSpan (v :: src) w := by
  obtain ⟨coeff, hcoeff⟩ := hw
  refine ⟨fun i => Fin.cases 0 coeff i, fun j => ?_⟩
  dsimp only [List.length_cons]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cases_zero, zero_mul, zero_add, Fin.cases_succ, Fin.val_succ, List.getElem_cons_succ]
  exact hcoeff j

private theorem inRowListSpan_of_inBasisSpan {c : Nat} {hasP : Fin c → Bool}
    {piv : Fin c → Fin c → Bool} {src : List (Fin c → Bool)}
    (hsound : ∀ k : Fin c, hasP k = true → InRowListSpan src (piv k))
    {v : Fin c → Bool} (hv : InBasisSpan hasP piv v) : InRowListSpan src v := by
  obtain ⟨coeff, hsupp, hsum⟩ := hv
  have hrow : ∀ k : Fin c, ∃ ck : Fin src.length → ZMod 2,
      ∀ j : Fin c, (∑ i : Fin src.length, ck i * boolToF2 ((src[i.val]'i.isLt) j)) =
        coeff k * boolToF2 (piv k j) := by
    intro k
    cases hpk : hasP k with
    | false =>
        refine ⟨fun _ => 0, fun j => by simp [hsupp k hpk]⟩
    | true =>
        obtain ⟨ck, hck⟩ := hsound k hpk
        refine ⟨fun i => coeff k * ck i, fun j => ?_⟩
        simp_rw [mul_assoc, ← Finset.mul_sum, hck j]
  choose ck hck using hrow
  refine ⟨fun i => ∑ k : Fin c, ck k i, fun j => ?_⟩
  calc (∑ i : Fin src.length, (∑ k : Fin c, ck k i) * boolToF2 ((src[i.val]'i.isLt) j))
      = ∑ i : Fin src.length, ∑ k : Fin c, ck k i * boolToF2 ((src[i.val]'i.isLt) j) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    _ = ∑ k : Fin c, ∑ i : Fin src.length, ck k i * boolToF2 ((src[i.val]'i.isLt) j) :=
          Finset.sum_comm
    _ = ∑ k : Fin c, coeff k * boolToF2 (piv k j) :=
          Finset.sum_congr rfl fun k _ => hck k j
    _ = boolToF2 (v j) := hsum j

/-- Upper-triangular echelon invariant on `(hasP, piv)`: every active pivot `k` has `piv k k = true`
and `piv k j = false` for all `j < k`. -/
def IsUpperTriangular {c : Nat} (hasP : Fin c → Bool) (piv : Fin c → Fin c → Bool) : Prop :=
  ∀ k : Fin c, hasP k = true → piv k k = true ∧ ∀ j : Fin c, j.val < k.val → piv k j = false

/-- Complete incremental echelon-basis invariant matching `src : List (Fin c → Bool)`. -/
def EchelonInv {c : Nat} (hasP : Fin c → Bool) (piv : Fin c → Fin c → Bool)
    (src : List (Fin c → Bool)) : Prop :=
  IsUpperTriangular hasP piv ∧
  (∀ k : Fin c, hasP k = true → InRowListSpan src (piv k)) ∧
  (∀ v : Fin c → Bool, InRowListSpan src v → InBasisSpan hasP piv v)

/-- Single column-`k` elimination step on vector `v`: if `hasP k && v k`, XOR `piv k` into `v`. -/
def reduceStep {c : Nat} (hasP : Fin c → Bool) (piv : Fin c → Fin c → Bool)
    (k : Fin c) (v : Fin c → Bool) : Fin c → Bool :=
  fun j => xor (v j) ((hasP k && v k) && piv k j)

/-- Full column-by-column elimination of `v` against `(hasP, piv)` for `k = 0, ..., c - 1`. -/
def reduceVec {c : Nat} (hasP : Fin c → Bool) (piv : Fin c → Fin c → Bool)
    (v : Fin c → Bool) : Fin c → Bool :=
  (List.finRange c).foldl (fun cur k => reduceStep hasP piv k cur) v

private theorem reduceVec_fold_inv {c : Nat} (hasP : Fin c → Bool) (piv : Fin c → Fin c → Bool)
    (hut : IsUpperTriangular hasP piv) (v₀ : Fin c → Bool) :
    ∀ (m : Nat) (_hm : m ≤ c),
      let w := ((List.finRange c).take m).foldl (fun cur k => reduceStep hasP piv k cur) v₀
      InBasisSpan hasP piv (vecXor v₀ w) ∧
      ∀ k : Fin c, k.val < m → hasP k = true → w k = false := by
  intro m
  induction m with
  | zero =>
      intro _
      simp only [List.take_zero, List.foldl_nil]
      refine ⟨?_, fun k hk => False.elim (Nat.not_lt_zero _ hk)⟩
      have h0 : vecXor v₀ v₀ = vecZero c := funext fun j => by
        dsimp only [vecXor, vecZero]; cases v₀ j <;> rfl
      rw [h0]
      exact inBasisSpan_zero hasP piv
  | succ m ih =>
      intro hm
      have hlen : (List.finRange c).length = c := List.length_finRange
      have htake : (List.finRange c).take (m + 1) =
          (List.finRange c).take m ++ [⟨m, hm⟩] := by
        rw [List.take_succ_eq_append_getElem (by omega)]
        simp [List.getElem_finRange]
      have ⟨hspan, hzero⟩ := ih (Nat.le_of_succ_le hm)
      set w := ((List.finRange c).take m).foldl (fun cur k => reduceStep hasP piv k cur) v₀
      let km : Fin c := ⟨m, hm⟩
      have hfold : ((List.finRange c).take (m + 1)).foldl (fun cur k => reduceStep hasP piv k cur) v₀ =
          reduceStep hasP piv km w := by
        rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [hfold]
      refine ⟨?_, ?_⟩
      · cases hfire : (hasP km && w km) with
        | false =>
            have hstep : reduceStep hasP piv km w = w := funext fun j => by
              simp [reduceStep, hfire]
            rw [hstep]; exact hspan
        | true =>
            have ⟨hpk, _⟩ := Bool.and_eq_true_iff.mp hfire
            have hstep : vecXor v₀ (reduceStep hasP piv km w) = vecXor (vecXor v₀ w) (piv km) := by
              funext j
              simp only [vecXor, reduceStep, hfire, Bool.true_and]
              cases v₀ j <;> cases w j <;> cases piv km j <;> rfl
            rw [hstep]
            exact inBasisSpan_xor hspan (inBasisSpan_single km hpk)
      · intro k hk hpk
        by_cases hlt : k.val < m
        · have hwk : w k = false := hzero k hlt hpk
          dsimp only [reduceStep]
          cases hpm : hasP km with
          | false => simp [hwk]
          | true =>
              have h0 : piv km k = false := (hut km hpm).2 k hlt
              simp [hwk, h0]
        · have heq : k = km := Fin.ext (by dsimp only [km]; omega)
          subst heq
          dsimp only [reduceStep]
          have hdiag : piv km km = true := (hut km hpk).1
          cases hwm : w km <;> simp [hpk, hdiag]

/-- **Fundamental `𝔽₂` Echelon Equivalence (`inBasisSpan_iff_reduceVec_zero`):**
Under `IsUpperTriangular hasP piv`, a vector `v` lies in the `𝔽₂`-span of the active pivots if and
only if `reduceVec hasP piv v` is the zero vector. -/
theorem inBasisSpan_iff_reduceVec_zero {c : Nat} {hasP : Fin c → Bool}
    {piv : Fin c → Fin c → Bool} (hut : IsUpperTriangular hasP piv) (v : Fin c → Bool) :
    InBasisSpan hasP piv v ↔ ∀ j : Fin c, reduceVec hasP piv v j = false := by
  have htake : (List.finRange c).take c = List.finRange c := by
    rw [List.take_of_length_le (by simp)]
  have ⟨hspan_diff, hzero_piv⟩ := reduceVec_fold_inv hasP piv hut v c (Nat.le_refl c)
  rw [htake] at hspan_diff hzero_piv
  change InBasisSpan hasP piv (vecXor v (reduceVec hasP piv v)) at hspan_diff
  change ∀ k : Fin c, k.val < c → hasP k = true → reduceVec hasP piv v k = false at hzero_piv
  constructor
  · intro hv
    have hw_span : InBasisSpan hasP piv (reduceVec hasP piv v) := by
      have heq : reduceVec hasP piv v = vecXor v (vecXor v (reduceVec hasP piv v)) := by
        funext j; simp only [vecXor]; cases v j <;> cases reduceVec hasP piv v j <;> rfl
      rw [heq]
      exact inBasisSpan_xor hv hspan_diff
    obtain ⟨coeff, hsupp, hsum⟩ := hw_span
    let S : Finset (Fin c) := Finset.univ.filter (fun k => coeff k ≠ 0)
    by_cases hSne : S.Nonempty
    · exfalso
      let k₀ : Fin c := S.min' hSne
      have hk₀S : k₀ ∈ S := Finset.min'_mem S hSne
      have hck₀_ne : coeff k₀ ≠ 0 := (Finset.mem_filter.mp hk₀S).2
      have hck₀_one : coeff k₀ = 1 :=
        (zmod2_eq_zero_or_one (coeff k₀)).resolve_left hck₀_ne
      have hpk₀ : hasP k₀ = true := by
        cases h : hasP k₀ with
        | true => rfl
        | false => exact False.elim (hck₀_ne (hsupp k₀ h))
      have hsum_k₀ := hsum k₀
      have hterms : ∀ k ∈ (Finset.univ : Finset (Fin c)), k ≠ k₀ →
          coeff k * boolToF2 (piv k k₀) = 0 := by
        intro k _ hne
        by_cases hck : coeff k = 0
        · rw [hck, zero_mul]
        · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hck⟩
          have hle : k₀ ≤ k := Finset.min'_le S k hkS
          have hlt : k₀.val < k.val := Nat.lt_of_le_of_ne hle (fun h => hne (Fin.ext h.symm))
          have hpk : hasP k = true := by
            cases h : hasP k with
            | true => rfl
            | false => exact False.elim (hck (hsupp k h))
          have hpiv0 : piv k k₀ = false := (hut k hpk).2 k₀ hlt
          simp [hpiv0, boolToF2]
      rw [Finset.sum_eq_single k₀ hterms (fun h => False.elim (h (Finset.mem_univ _)))] at hsum_k₀
      have hdiag : piv k₀ k₀ = true := (hut k₀ hpk₀).1
      have hwk₀ : reduceVec hasP piv v k₀ = false := hzero_piv k₀ k₀.isLt hpk₀
      rw [hck₀_one, hdiag, hwk₀] at hsum_k₀
      exact absurd hsum_k₀ (by decide)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      intro j
      have hzero_all : ∀ k : Fin c, coeff k = 0 := by
        intro k
        by_contra hne
        have hmem : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
        rw [hSne] at hmem
        exact Finset.notMem_empty k hmem
      have hj := hsum j
      simp only [hzero_all, zero_mul, Finset.sum_const_zero] at hj
      exact (boolToF2_eq_zero_iff _).mp hj.symm
  · intro hall
    have heq : v = vecXor v (reduceVec hasP piv v) := by
      funext j; simp only [vecXor, hall j]; cases v j <;> rfl
    rw [heq]
    exact hspan_diff

/-- Prefix-OR predicate `seenBefore w k`: whether `w j = true` for some `j < k`. -/
def seenBefore {c : Nat} (w : Fin c → Bool) (k : Fin c) : Bool :=
  ((List.finRange c).take k.val).any (fun j => w j)

/-- First-true-coordinate indicator `isFirstTrue w k = w k && !(seenBefore w k)`. -/
def isFirstTrue {c : Nat} (w : Fin c → Bool) (k : Fin c) : Bool :=
  w k && !(seenBefore w k)

private theorem seenBefore_eq_true_iff {c : Nat} (w : Fin c → Bool) (k : Fin c) :
    seenBefore w k = true ↔ ∃ j : Fin c, j.val < k.val ∧ w j = true := by
  dsimp only [seenBefore]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨j, hj, hwj⟩
    refine ⟨j, ?_, hwj⟩
    let tk := (List.finRange c).take k.val
    obtain ⟨idx, hidx_lt, rfl⟩ := List.mem_iff_getElem.mp (hj : j ∈ tk)
    have hidx_k : idx < k.val := by
      have : idx < min k.val c := by simpa [tk, List.length_take, List.length_finRange] using hidx_lt
      omega
    have hget : tk[idx]'hidx_lt = ⟨idx, by omega⟩ := by
      simp [tk, List.getElem_take, List.getElem_finRange]
    rw [hget]
    exact hidx_k
  · rintro ⟨j, hlt, hwj⟩
    refine ⟨j, ?_, hwj⟩
    rw [List.mem_iff_getElem]
    refine ⟨j.val, ?_, ?_⟩
    · rw [List.length_take, List.length_finRange]; omega
    · rw [List.getElem_take, List.getElem_finRange]
      exact Fin.eta j j.isLt

/-- Incremental basis insertion: reduce `v` against `(hasP, piv)`, and if nonzero, insert the
reduced vector at its leading (minimum-index) true coordinate `k₀`. -/
def insertVec {c : Nat} (hasP : Fin c → Bool) (piv : Fin c → Fin c → Bool)
    (v : Fin c → Bool) : (Fin c → Bool) × (Fin c → Fin c → Bool) :=
  let w := reduceVec hasP piv v
  (fun k => hasP k || isFirstTrue w k,
   fun k j => if isFirstTrue w k then w j else piv k j)

/-- Exact invariant preservation of `insertVec`: preserves `EchelonInv` while adding `v` to `src`. -/
theorem insertVec_echelonInv {c : Nat} {hasP : Fin c → Bool} {piv : Fin c → Fin c → Bool}
    {src : List (Fin c → Bool)} (hinv : EchelonInv hasP piv src) (v : Fin c → Bool) :
    let res := insertVec hasP piv v
    EchelonInv res.1 res.2 (v :: src) := by
  obtain ⟨hut, hsound, hcomp⟩ := hinv
  have htake : (List.finRange c).take c = List.finRange c := by
    rw [List.take_of_length_le (by simp)]
  have ⟨hspan_diff, hzero_piv⟩ := reduceVec_fold_inv hasP piv hut v c (Nat.le_refl c)
  rw [htake] at hspan_diff hzero_piv
  set w := reduceVec hasP piv v
  have hspan_diff' : InBasisSpan hasP piv (vecXor v w) := hspan_diff
  have hw_zero_piv : ∀ k : Fin c, hasP k = true → w k = false :=
    fun k hpk => hzero_piv k k.isLt hpk
  have hfirst_new : ∀ k : Fin c, isFirstTrue w k = true → hasP k = false := by
    intro k hf
    have hwk : w k = true := (Bool.and_eq_true_iff.mp hf).1
    cases h : hasP k with
    | false => rfl
    | true => rw [hw_zero_piv k h] at hwk; cases hwk
  have hw_in_src : InRowListSpan (v :: src) w := by
    have heq : w = vecXor v (vecXor v w) := by
      funext j; simp only [vecXor]; cases v j <;> cases w j <;> rfl
    rw [heq]
    exact inRowListSpan_xor (inRowListSpan_cons_head v src)
      (inRowListSpan_cons_tail v (inRowListSpan_of_inBasisSpan hsound hspan_diff'))
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    dsimp only [insertVec] at hk ⊢
    change (hasP k || isFirstTrue w k) = true at hk
    change (if isFirstTrue w k = true then w k else piv k k) = true ∧
      ∀ j : Fin c, j.val < k.val → (if isFirstTrue w k = true then w j else piv k j) = false
    by_cases hf : isFirstTrue w k = true
    · simp only [hf, ↓reduceIte]
      have ⟨hwk, hnot_seen⟩ := Bool.and_eq_true_iff.mp hf
      refine ⟨hwk, fun j hlt => ?_⟩
      cases hwj : w j with
      | false => rfl
      | true =>
          have hseen : seenBefore w k = true := (seenBefore_eq_true_iff w k).mpr ⟨j, hlt, hwj⟩
          rw [hseen] at hnot_seen; cases hnot_seen
    · have hfF : isFirstTrue w k = false := Bool.eq_false_iff.mpr hf
      simp only [hfF, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      exact hut k hk
  · intro k hk
    dsimp only [insertVec] at hk ⊢
    change (hasP k || isFirstTrue w k) = true at hk
    change InRowListSpan (v :: src) (fun j => if isFirstTrue w k = true then w j else piv k j)
    by_cases hf : isFirstTrue w k = true
    · simp only [hf, ↓reduceIte]
      exact hw_in_src
    · have hfF : isFirstTrue w k = false := Bool.eq_false_iff.mpr hf
      simp only [hfF, Bool.or_false, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      exact inRowListSpan_cons_tail v (hsound k hk)
  · intro u hu
    have hold_sub : ∀ x : Fin c → Bool, InBasisSpan hasP piv x →
        InBasisSpan (insertVec hasP piv v).1 (insertVec hasP piv v).2 x := by
      intro x ⟨coeff, hsupp, hsum⟩
      refine ⟨coeff, fun k hk => ?_, fun j => ?_⟩
      · dsimp only [insertVec] at hk
        have hpkF : hasP k = false := (Bool.or_eq_false_iff.mp hk).1
        exact hsupp k hpkF
      · rw [← hsum j]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hf : isFirstTrue w k = true
        · have hpkF : hasP k = false := hfirst_new k hf
          rw [hsupp k hpkF, zero_mul, zero_mul]
        · have hfF : isFirstTrue w k = false := Bool.eq_false_iff.mpr hf
          dsimp only [insertVec]
          change coeff k * boolToF2 (if isFirstTrue w k = true then w j else piv k j) =
            coeff k * boolToF2 (piv k j)
          simp only [hfF, Bool.false_eq_true, ↓reduceIte]
    have hv_in : InBasisSpan (insertVec hasP piv v).1 (insertVec hasP piv v).2 v := by
      have hw_in_new : InBasisSpan (insertVec hasP piv v).1 (insertVec hasP piv v).2 w := by
        let S : Finset (Fin c) := Finset.univ.filter (fun k => w k = true)
        by_cases hSne : S.Nonempty
        · let k₀ := S.min' hSne
          have hk₀S : k₀ ∈ S := Finset.min'_mem S hSne
          have hwk₀ : w k₀ = true := (Finset.mem_filter.mp hk₀S).2
          have hnot_seen : seenBefore w k₀ = false := by
            cases h : seenBefore w k₀ with
            | false => rfl
            | true =>
                obtain ⟨j, hlt, hwj⟩ := (seenBefore_eq_true_iff w k₀).mp h
                have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩
                have hle : k₀ ≤ j := Finset.min'_le S j hjS
                omega
          have hf0 : isFirstTrue w k₀ = true := by simp [isFirstTrue, hwk₀, hnot_seen]
          have hhasP0 : (insertVec hasP piv v).1 k₀ = true := by
            dsimp only [insertVec]
            change (hasP k₀ || isFirstTrue w k₀) = true
            simp [hf0]
          have hsing := inBasisSpan_single (hasP := (insertVec hasP piv v).1)
            (piv := (insertVec hasP piv v).2) k₀ hhasP0
          have hpiveq : (insertVec hasP piv v).2 k₀ = w := funext fun j => by
            dsimp only [insertVec]
            change (if isFirstTrue w k₀ = true then w j else piv k₀ j) = w j
            simp [hf0]
          rwa [hpiveq] at hsing
        · rw [Finset.not_nonempty_iff_eq_empty] at hSne
          have hw0 : w = vecZero c := funext fun j => by
            cases hwj : w j with
            | false => rfl
            | true =>
                have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwj⟩
                rw [hSne] at hmem; exact False.elim (Finset.notMem_empty j hmem)
          rw [hw0]
          exact inBasisSpan_zero _ _
      have heq : v = vecXor w (vecXor v w) := by
        funext j; simp only [vecXor]; cases v j <;> cases w j <;> rfl
      have hcomb := inBasisSpan_xor hw_in_new (hold_sub _ hspan_diff')
      rwa [← heq] at hcomb
    obtain ⟨coeff, hcoeff⟩ := hu
    let uTail : Fin c → Bool := fun j =>
      f2ToBool (∑ i : Fin src.length, coeff i.succ * boolToF2 ((src[i.val]'i.isLt) j))
    have huTail_span : InRowListSpan src uTail :=
      ⟨fun i => coeff i.succ, fun j => by simp [uTail, boolToF2_f2ToBool]⟩
    have huTail_new : InBasisSpan (insertVec hasP piv v).1 (insertVec hasP piv v).2 uTail :=
      hold_sub uTail (hcomp uTail huTail_span)
    have hcases : coeff 0 = 0 ∨ coeff 0 = 1 := zmod2_eq_zero_or_one (coeff 0)
    rcases hcases with hc0 | hc0
    · have hueq : u = uTail := funext fun j => by
        have hj := hcoeff j
        dsimp only [List.length_cons] at hj
        rw [Fin.sum_univ_succ, hc0, zero_mul, zero_add] at hj
        have h1 : boolToF2 (u j) = boolToF2 (uTail j) := by
          rw [← hj]
          simp [uTail, boolToF2_f2ToBool, Fin.val_succ, List.getElem_cons_succ]
        have h2 := congrArg f2ToBool h1
        simpa [f2ToBool_boolToF2] using h2
      rw [hueq]; exact huTail_new
    · have hueq : u = vecXor v uTail := funext fun j => by
        have hj := hcoeff j
        dsimp only [List.length_cons] at hj
        rw [Fin.sum_univ_succ, hc0, one_mul] at hj
        have h1 : boolToF2 (u j) = boolToF2 (vecXor v uTail j) := by
          rw [← hj]
          simp only [vecXor, boolToF2_xor, uTail, boolToF2_f2ToBool, Fin.val_succ,
            List.getElem_cons_succ]
          rfl
        have h2 := congrArg f2ToBool h1
        simpa [f2ToBool_boolToF2] using h2
      rw [hueq]
      exact inBasisSpan_xor hv_in huTail_new

/-- Pure functional `𝔽₂` Gaussian elimination deciding `mspAccepts P u`. -/
def mspGaussEval {n : Nat} (P : MonotoneSpanProgram (ZMod 2) n) (u : Assignment n) : Bool :=
  let init : (Fin P.cols → Bool) × (Fin P.cols → Fin P.cols → Bool) :=
    (fun _ => false, fun _ _ => false)
  let basis := (List.finRange P.rows).foldl (fun st i =>
    insertVec st.1 st.2 (fun j => u (P.label i) && f2ToBool (P.mat i j))) init
  let rem := reduceVec basis.1 basis.2 (fun j => f2ToBool (P.target j))
  !((List.finRange P.cols).any (fun j => rem j))

/-- Exact equivalence between `mspGaussEval P u` and `mspEvalBool P u` for every
`MonotoneSpanProgram (ZMod 2) n`. -/
theorem mspGaussEval_eq_mspEvalBool {n : Nat} (P : MonotoneSpanProgram (ZMod 2) n)
    (u : Assignment n) :
    mspGaussEval P u = mspEvalBool P u := by
  let rowVec : Fin P.rows → (Fin P.cols → Bool) :=
    fun i j => u (P.label i) && f2ToBool (P.mat i j)
  have hfold : ∀ (is : List (Fin P.rows)) (hasP : Fin P.cols → Bool)
      (piv : Fin P.cols → Fin P.cols → Bool) (src : List (Fin P.cols → Bool)),
      EchelonInv hasP piv src →
      let res := is.foldl (fun st i => insertVec st.1 st.2 (rowVec i)) (hasP, piv)
      EchelonInv res.1 res.2 (is.reverse.map rowVec ++ src) := by
    intro is
    induction is with
    | nil =>
        intro hasP piv src hinv
        simpa using hinv
    | cons i is ih =>
        intro hasP piv src hinv
        simp only [List.foldl_cons, List.reverse_cons, List.map_append, List.map_cons,
          List.map_nil, List.append_assoc, List.cons_append, List.nil_append]
        exact ih _ _ (rowVec i :: src) (insertVec_echelonInv hinv (rowVec i))
  have hinit : EchelonInv (c := P.cols) (fun _ => false) (fun _ _ => false) [] := by
    refine ⟨fun k hk => (by cases hk), fun k hk => (by cases hk), fun v hv => ?_⟩
    obtain ⟨coeff, hcoeff⟩ := hv
    have hv0 : v = vecZero P.cols := funext fun j => by
      have hj := hcoeff j
      simp at hj
      exact (boolToF2_eq_zero_iff _).mp hj.symm
    rw [hv0]
    exact inBasisSpan_zero _ _
  have hbasis := hfold (List.finRange P.rows) _ _ [] hinit
  rw [List.append_nil] at hbasis
  set basis := (List.finRange P.rows).foldl (fun st i => insertVec st.1 st.2 (rowVec i))
    (fun _ => false, fun _ _ => false)
  let tgt : Fin P.cols → Bool := fun j => f2ToBool (P.target j)
  have hspan_iff : InBasisSpan basis.1 basis.2 tgt ↔ mspAccepts P u := by
    constructor
    · intro hB
      obtain ⟨coeff, hcoeff⟩ := inRowListSpan_of_inBasisSpan hbasis.2.1 hB
      let L := (List.finRange P.rows).reverse
      let LM := L.map rowVec
      have hLMlen : LM.length = P.rows := by simp [LM, L]
      let cRow : Fin P.rows → ZMod 2 := fun i =>
        if u (P.label i) = false then 0
        else coeff ⟨P.rows - 1 - i.val, by simp; omega⟩
      refine ⟨cRow, fun i hui => by simp [cRow, hui], fun k => ?_⟩
      have hk := hcoeff k
      have htk : boolToF2 (tgt k) = P.target k := boolToF2_f2ToBool (P.target k)
      rw [htk] at hk
      rw [← hk]
      let e : Fin LM.length ≃ Fin P.rows :=
        { toFun := fun idx => ⟨P.rows - 1 - idx.val, by
            have hlt : idx.val < P.rows := hLMlen ▸ idx.isLt; omega⟩
          invFun := fun i => ⟨P.rows - 1 - i.val, by
            have hlt := i.isLt; rw [hLMlen]; omega⟩
          left_inv := fun idx => Fin.ext (by
            dsimp only; have hlt : idx.val < P.rows := hLMlen ▸ idx.isLt; omega)
          right_inv := fun i => Fin.ext (by
            dsimp only; have hlt := i.isLt; omega) }
      symm
      refine Fintype.sum_equiv e _ _ fun idx => ?_
      have hidx_lt : idx.val < P.rows := hLMlen ▸ idx.isLt
      have hget : LM[idx.val]'idx.isLt = rowVec (e idx) := by
        dsimp only [LM]
        rw [List.getElem_map]
        congr 1
        dsimp only [L, e]
        rw [List.getElem_reverse]
        simp [List.length_finRange, List.getElem_finRange]
      change coeff idx * boolToF2 ((LM[idx.val]'idx.isLt) k) = cRow (e idx) * P.mat (e idx) k
      rw [hget]
      dsimp only [cRow, rowVec, e]
      have hrev : P.rows - 1 - (P.rows - 1 - idx.val) = idx.val := by omega
      cases hu : u (P.label ⟨P.rows - 1 - idx.val, by omega⟩) with
      | false => simp [boolToF2]
      | true =>
          simp only [Bool.true_eq_false, ↓reduceIte, Bool.true_and, boolToF2_f2ToBool]
          congr 2
          exact Fin.ext hrev.symm
    · intro hacc
      obtain ⟨coeff, hsupp, hspan⟩ := hacc
      apply hbasis.2.2 tgt
      let L := (List.finRange P.rows).reverse
      let LM := L.map rowVec
      have hLMlen : LM.length = P.rows := by simp [LM, L]
      refine ⟨fun idx => coeff ⟨P.rows - 1 - idx.val, by
        have hlt := idx.isLt; simp at hlt; omega⟩, fun k => ?_⟩
      rw [boolToF2_f2ToBool, ← hspan k]
      let e : Fin LM.length ≃ Fin P.rows :=
        { toFun := fun idx => ⟨P.rows - 1 - idx.val, by
            have hlt : idx.val < P.rows := hLMlen ▸ idx.isLt; omega⟩
          invFun := fun i => ⟨P.rows - 1 - i.val, by
            have hlt := i.isLt; rw [hLMlen]; omega⟩
          left_inv := fun idx => Fin.ext (by
            dsimp only; have hlt : idx.val < P.rows := hLMlen ▸ idx.isLt; omega)
          right_inv := fun i => Fin.ext (by
            dsimp only; have hlt := i.isLt; omega) }
      refine Fintype.sum_equiv e _ _ fun idx => ?_
      have hidx_lt : idx.val < P.rows := hLMlen ▸ idx.isLt
      have hget : LM[idx.val]'idx.isLt = rowVec (e idx) := by
        dsimp only [LM]
        rw [List.getElem_map]
        congr 1
        dsimp only [L, e]
        rw [List.getElem_reverse]
        simp [List.length_finRange, List.getElem_finRange]
      change coeff (e idx) * boolToF2 ((LM[idx.val]'idx.isLt) k) = coeff (e idx) * P.mat (e idx) k
      rw [hget]
      simp only [rowVec, e, Equiv.coe_fn_mk]
      cases hu : u (P.label ⟨P.rows - 1 - idx.val, by omega⟩) with
      | false => rw [hsupp _ hu, zero_mul, zero_mul]
      | true => simp [boolToF2_f2ToBool]
  apply Bool.eq_iff_iff.mpr
  rw [mspEvalBool_eq_true_iff, ← hspan_iff, inBasisSpan_iff_reduceVec_zero hbasis.1 tgt]
  dsimp only [mspGaussEval]
  simp only [Bool.not_eq_true', List.any_eq_false, List.mem_finRange, true_implies, Bool.not_eq_true]
  rfl

/-! ### Compiling `mspGaussEval` to an Explicit `InterpCircuit n` of Size `O(r · c²)` -/

/-- Circuit-wire vector of length `c` over `InterpWire n`. -/
abbrev WireVec (n c : Nat) := Fin c → InterpWire n

/-- Circuit-wire state for the `𝔽₂` echelon basis `(hasP, piv)`. -/
abbrev BasisWires (n c : Nat) := (Fin c → InterpWire n) × (Fin c → Fin c → InterpWire n)

/-- Wire-matching predicate for a vector of `c` wires. -/
def VecMatches {n c : Nat} (gs : List (InterpGate n)) (ws : WireVec n c)
    (fv : Assignment n → Fin c → Bool) : Prop :=
  ∀ j : Fin c, WireMatches gs (ws j) (fun z => fv z j)

/-- Wire-matching predicate for an echelon basis of wires `(hasPW, pivW)`. -/
def BasisMatches {n c : Nat} (gs : List (InterpGate n)) (bw : BasisWires n c)
    (fP : Assignment n → Fin c → Bool) (fPiv : Assignment n → Fin c → Fin c → Bool) : Prop :=
  (∀ k : Fin c, WireMatches gs (bw.1 k) (fun z => fP z k)) ∧
  (∀ k j : Fin c, WireMatches gs (bw.2 k j) (fun z => fPiv z k j))

private theorem VecMatches.of_extends {n c : Nat} {gs₁ gs₂ : List (InterpGate n)}
    {ws : WireVec n c} {fv : Assignment n → Fin c → Bool}
    (hext : GateExtends gs₁ gs₂) (hm : VecMatches gs₁ ws fv) : VecMatches gs₂ ws fv :=
  fun j => (hm j).of_extends hext

private theorem BasisMatches.of_extends {n c : Nat} {gs₁ gs₂ : List (InterpGate n)}
    {bw : BasisWires n c} {fP : Assignment n → Fin c → Bool}
    {fPiv : Assignment n → Fin c → Fin c → Bool}
    (hext : GateExtends gs₁ gs₂) (hm : BasisMatches gs₁ bw fP fPiv) :
    BasisMatches gs₂ bw fP fPiv :=
  ⟨fun k => (hm.1 k).of_extends hext, fun k j => (hm.2 k j).of_extends hext⟩

/-- Fold over `Fin m` building a wire vector `Fin m → InterpWire n` while threading `gs`. -/
def buildFinVec {n m : Nat}
    (step : List (InterpGate n) → Fin m → List (InterpGate n) × InterpWire n)
    (gs : List (InterpGate n)) : List (InterpGate n) × WireVec n m :=
  let rec go : (r : Nat) → r ≤ m → List (InterpGate n) →
      (Fin m → InterpWire n) → List (InterpGate n) × WireVec n m
    | 0, _, gs, acc => (gs, acc)
    | r + 1, hr, gs, acc =>
        let (gs1, acc1) := go r (Nat.le_of_succ_le hr) gs acc
        let idx : Fin m := ⟨r, hr⟩
        let (gs2, w) := step gs1 idx
        (gs2, fun j => if j = idx then w else acc1 j)
  go m (Nat.le_refl m) gs (fun _ => .const false)

private theorem buildFinVec_spec {n m d : Nat}
    (step : List (InterpGate n) → Fin m → List (InterpGate n) × InterpWire n)
    (f : Assignment n → Fin m → Bool)
    (hstep : ∀ (gs : List (InterpGate n)) (j : Fin m),
      WellFormedGates gs →
      let res := step gs j
      GateExtends gs res.1 ∧ res.1.length = gs.length + d ∧
      WellFormedGates res.1 ∧ WireMatches res.1 res.2 (fun z => f z j))
    (gs : List (InterpGate n)) (hWF : WellFormedGates gs) :
    let res := buildFinVec step gs
    GateExtends gs res.1 ∧ res.1.length = gs.length + m * d ∧
    WellFormedGates res.1 ∧ VecMatches res.1 res.2 f := by
  have hgo : ∀ (r : Nat) (hr : r ≤ m) (gs₀ : List (InterpGate n)) (acc₀ : Fin m → InterpWire n),
      WellFormedGates gs₀ →
      let res := buildFinVec.go step r hr gs₀ acc₀
      GateExtends gs₀ res.1 ∧ res.1.length = gs₀.length + r * d ∧
      WellFormedGates res.1 ∧
      ∀ j : Fin m, j.val < r → WireMatches res.1 (res.2 j) (fun z => f z j) := by
    intro r
    induction r with
    | zero =>
        intro hr gs₀ acc₀ hwf
        exact ⟨GateExtends.refl gs₀, by simp [buildFinVec.go], hwf,
          fun _ hlt => False.elim (Nat.not_lt_zero _ hlt)⟩
    | succ r ih =>
        intro hr gs₀ acc₀ hwf
        dsimp only [buildFinVec.go]
        have ⟨e1, l1, wf1, m1⟩ := ih (Nat.le_of_succ_le hr) gs₀ acc₀ hwf
        set p1 := buildFinVec.go step r (Nat.le_of_succ_le hr) gs₀ acc₀
        let idx : Fin m := ⟨r, hr⟩
        have ⟨e2, l2, wf2, m2⟩ := hstep p1.1 idx wf1
        refine ⟨e1.trans e2, ?_, wf2, ?_⟩
        · rw [l2, l1, Nat.succ_mul]; omega
        · intro j hj
          by_cases hjeq : j = idx
          · subst hjeq; simp only [idx, ↓reduceIte]; exact m2
          · have hne : j ≠ ⟨r, hr⟩ := hjeq
            simp only [hne, ↓reduceIte]
            have hlt : j.val < r := by
              have : j.val ≠ r := fun h => hjeq (Fin.ext h)
              omega
            exact (m1 j hlt).of_extends e2
  have ⟨he, hl, hwf, hm⟩ := hgo m (Nat.le_refl m) gs (fun _ => .const false) hWF
  exact ⟨he, hl, hwf, fun j => hm j j.isLt⟩

/-- Compile one `reduceStep` at column `k` (`1 + 5 * c` gates). -/
def compileReduceStep {n c : Nat} (bw : BasisWires n c) (k : Fin c)
    (gs : List (InterpGate n)) (vw : WireVec n c) :
    List (InterpGate n) × WireVec n c :=
  let (gs1, wFire) := pushAnd gs (bw.1 k) (vw k)
  buildFinVec (fun gsCur j =>
    let (gsA, wTerm) := pushAnd gsCur wFire (bw.2 k j)
    pushXor gsA (vw j) wTerm) gs1

private theorem compileReduceStep_spec {n c : Nat} {bw : BasisWires n c} {k : Fin c}
    {gs : List (InterpGate n)} {vw : WireVec n c}
    {fP : Assignment n → Fin c → Bool} {fPiv : Assignment n → Fin c → Fin c → Bool}
    {fv : Assignment n → Fin c → Bool}
    (hWF : WellFormedGates gs) (hB : BasisMatches gs bw fP fPiv) (hV : VecMatches gs vw fv) :
    let res := compileReduceStep bw k gs vw
    GateExtends gs res.1 ∧
    res.1.length = gs.length + (1 + c * 5) ∧
    WellFormedGates res.1 ∧
    VecMatches res.1 res.2 (fun z => reduceStep (fP z) (fPiv z) k (fv z)) := by
  dsimp only [compileReduceStep]
  have ⟨e1, l1, wf1, mFire⟩ := pushAnd_spec hWF (hB.1 k) (hV k)
  set p1 := pushAnd gs (bw.1 k) (vw k)
  have hB1 := hB.of_extends e1
  have hV1 := hV.of_extends e1
  -- Build with a generalized `buildFinVec` lemma? Note `step` uses `p1.2`, `bw`, `vw` which only
  -- match on extensions of `p1.1`! Let's prove via `buildFinVec.go` directly with `GateExtends p1.1`.
  have hgo : ∀ (r : Nat) (hr : r ≤ c) (gs₀ : List (InterpGate n)) (acc₀ : Fin c → InterpWire n),
      GateExtends p1.1 gs₀ → WellFormedGates gs₀ →
      let res := buildFinVec.go (fun gsCur j =>
        let (gsA, wTerm) := pushAnd gsCur p1.2 (bw.2 k j)
        pushXor gsA (vw j) wTerm) r hr gs₀ acc₀
      GateExtends gs₀ res.1 ∧ res.1.length = gs₀.length + r * 5 ∧
      WellFormedGates res.1 ∧
      ∀ j : Fin c, j.val < r → WireMatches res.1 (res.2 j)
        (fun z => reduceStep (fP z) (fPiv z) k (fv z) j) := by
    intro r
    induction r with
    | zero =>
        intro hr gs₀ acc₀ _ hwf
        exact ⟨GateExtends.refl gs₀, by simp [buildFinVec.go], hwf,
          fun _ hlt => False.elim (Nat.not_lt_zero _ hlt)⟩
    | succ r ih =>
        intro hr gs₀ acc₀ hext₀ hwf
        dsimp only [buildFinVec.go]
        have ⟨ea, la, wfa, ma⟩ := ih (Nat.le_of_succ_le hr) gs₀ acc₀ hext₀ hwf
        set pa := buildFinVec.go (fun gsCur j =>
          let (gsA, wTerm) := pushAnd gsCur p1.2 (bw.2 k j)
          pushXor gsA (vw j) wTerm) r (Nat.le_of_succ_le hr) gs₀ acc₀
        let idx : Fin c := ⟨r, hr⟩
        have hextA : GateExtends p1.1 pa.1 := hext₀.trans ea
        have ⟨eb, lb, wfb, mb⟩ := pushAnd_spec wfa (mFire.of_extends hextA) ((hB1.2 k idx).of_extends hextA)
        have ⟨ec, lc, wfc, mc⟩ := pushXor_spec wfb (((hV1 idx).of_extends hextA).of_extends eb) mb
        refine ⟨ea.trans (eb.trans ec), ?_, wfc, ?_⟩
        · rw [lc, lb, la, Nat.succ_mul]; omega
        · intro j hj
          by_cases hjeq : j = idx
          · subst hjeq; simp only [idx, ↓reduceIte]; exact mc
          · have hne : j ≠ ⟨r, hr⟩ := hjeq
            simp only [hne, ↓reduceIte]
            have hlt : j.val < r := by
              have : j.val ≠ r := fun h => hjeq (Fin.ext h)
              omega
            exact (ma j hlt).of_extends (eb.trans ec)
  have ⟨e2, l2, wf2, m2⟩ := hgo c (Nat.le_refl c) p1.1 (fun _ => .const false) (GateExtends.refl p1.1) wf1
  refine ⟨e1.trans e2, ?_, wf2, fun j => m2 j j.isLt⟩
  change (buildFinVec.go (fun gsCur j =>
    let (gsA, wTerm) := pushAnd gsCur p1.2 (bw.2 k j)
    pushXor gsA (vw j) wTerm) c (Nat.le_refl c) p1.1 (fun _ => .const false)).1.length = _
  rw [l2, l1]; omega

/-- Compile full `reduceVec` (`c * (1 + 5 * c)` gates). -/
def compileReduceVec {n c : Nat} (bw : BasisWires n c)
    (gs : List (InterpGate n)) (vw : WireVec n c) :
    List (InterpGate n) × WireVec n c :=
  (List.finRange c).foldl (fun st k => compileReduceStep bw k st.1 st.2) (gs, vw)

private theorem compileReduceVec_spec {n c : Nat} {bw : BasisWires n c}
    {gs : List (InterpGate n)} {vw : WireVec n c}
    {fP : Assignment n → Fin c → Bool} {fPiv : Assignment n → Fin c → Fin c → Bool}
    {fv : Assignment n → Fin c → Bool}
    (hWF : WellFormedGates gs) (hB : BasisMatches gs bw fP fPiv) (hV : VecMatches gs vw fv) :
    let res := compileReduceVec bw gs vw
    GateExtends gs res.1 ∧
    res.1.length = gs.length + c * (1 + c * 5) ∧
    WellFormedGates res.1 ∧
    VecMatches res.1 res.2 (fun z => reduceVec (fP z) (fPiv z) (fv z)) := by
  have hfold : ∀ (ks : List (Fin c)) (gs₀ : List (InterpGate n)) (vw₀ : WireVec n c)
      (fv₀ : Assignment n → Fin c → Bool),
      WellFormedGates gs₀ → BasisMatches gs₀ bw fP fPiv → VecMatches gs₀ vw₀ fv₀ →
      let res := ks.foldl (fun st k => compileReduceStep bw k st.1 st.2) (gs₀, vw₀)
      GateExtends gs₀ res.1 ∧
      res.1.length = gs₀.length + ks.length * (1 + c * 5) ∧
      WellFormedGates res.1 ∧
      VecMatches res.1 res.2
        (fun z => ks.foldl (fun cur k => reduceStep (fP z) (fPiv z) k cur) (fv₀ z)) := by
    intro ks
    induction ks with
    | nil =>
        intro gs₀ vw₀ fv₀ hwf _ hvm
        exact ⟨GateExtends.refl gs₀, by simp, hwf, hvm⟩
    | cons k ks ih =>
        intro gs₀ vw₀ fv₀ hwf hbm hvm
        simp only [List.foldl_cons, List.length_cons]
        have ⟨e1, l1, wf1, vm1⟩ := compileReduceStep_spec (k := k) hwf hbm hvm
        have ⟨e2, l2, wf2, vm2⟩ := ih _ _ _ wf1 (hbm.of_extends e1) vm1
        refine ⟨e1.trans e2, ?_, wf2, vm2⟩
        rw [l2, l1, Nat.succ_mul]; omega
  simpa [compileReduceVec, reduceVec, List.length_finRange] using
    hfold (List.finRange c) gs vw fv hWF hB hV

/-- Compile prefix-OR `isFirstTrue` vector (`3 * c` gates). -/
def compileIsFirst {n c : Nat} (gs : List (InterpGate n)) (ww : WireVec n c) :
    List (InterpGate n) × WireVec n c :=
  let rec goLR : (r : Nat) → r ≤ c → List (InterpGate n) →
      List (InterpGate n) × InterpWire n × WireVec n c
    | 0, _, gs => (gs, .const false, fun _ => .const false)
    | r + 1, hr, gs =>
        let (gs1, wSeen, acc1) := goLR r (Nat.le_of_succ_le hr) gs
        let k : Fin c := ⟨r, hr⟩
        let (gs2, wNotSeen) := pushNot gs1 wSeen
        let (gs3, wFirst) := pushAnd gs2 (ww k) wNotSeen
        let (gs4, wSeen') := pushOr gs3 wSeen (ww k)
        (gs4, wSeen', fun j => if j = k then wFirst else acc1 j)
  let (gsOut, _, accOut) := goLR c (Nat.le_refl c) gs
  (gsOut, accOut)

private theorem compileIsFirst_spec {n c : Nat} {gs : List (InterpGate n)} {ww : WireVec n c}
    {fw : Assignment n → Fin c → Bool}
    (hWF : WellFormedGates gs) (hW : VecMatches gs ww fw) :
    let res := compileIsFirst gs ww
    GateExtends gs res.1 ∧
    res.1.length = gs.length + c * 3 ∧
    WellFormedGates res.1 ∧
    VecMatches res.1 res.2 (fun z => isFirstTrue (fw z)) := by
  have hgo : ∀ (r : Nat) (hr : r ≤ c),
      let res := compileIsFirst.goLR ww r hr gs
      GateExtends gs res.1 ∧
      res.1.length = gs.length + r * 3 ∧
      WellFormedGates res.1 ∧
      WireMatches res.1 res.2.1 (fun z => ((List.finRange c).take r).any (fun j => fw z j)) ∧
      ∀ k : Fin c, k.val < r → WireMatches res.1 (res.2.2 k) (fun z => isFirstTrue (fw z) k) := by
    intro r
    induction r with
    | zero =>
        intro hr
        refine ⟨GateExtends.refl gs, by simp [compileIsFirst.goLR], hWF,
          wireMatches_const gs false, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ r ih =>
        intro hr
        dsimp only [compileIsFirst.goLR]
        have ⟨e1, l1, wf1, mSeen, mAcc⟩ := ih (Nat.le_of_succ_le hr)
        set p1 := compileIsFirst.goLR ww r (Nat.le_of_succ_le hr) gs
        let k : Fin c := ⟨r, hr⟩
        have ⟨e2, l2, wf2, mNot⟩ := pushNot_spec wf1 mSeen
        have ⟨e3, l3, wf3, mFirst⟩ := pushAnd_spec wf2 ((hW k).of_extends (e1.trans e2)) mNot
        have ⟨e4, l4, wf4, mSeen'⟩ := pushOr_spec wf3
          ((mSeen.of_extends e2).of_extends e3) ((hW k).of_extends (e1.trans (e2.trans e3)))
        refine ⟨e1.trans (e2.trans (e3.trans e4)), ?_, wf4, ?_, ?_⟩
        · rw [l4, l3, l2, l1, Nat.succ_mul]; omega
        · refine ⟨mSeen'.1, fun z => ?_⟩
          rw [mSeen'.2 z]
          dsimp only
          have htake : (List.finRange c).take (r + 1) = (List.finRange c).take r ++ [k] := by
            rw [List.take_succ_eq_append_getElem (by simp; omega)]
            simp [k, List.getElem_finRange]
          rw [htake, List.any_append, List.any_cons, List.any_nil, Bool.or_false]
        · intro j hj
          by_cases hjeq : j = k
          · subst hjeq
            have mF := mFirst.of_extends e4
            simp only [k, ↓reduceIte]
            exact mF
          · have hne : j ≠ ⟨r, hr⟩ := hjeq
            simp only [hne, ↓reduceIte]
            have hlt : j.val < r := by
              have : j.val ≠ r := fun h => hjeq (Fin.ext h)
              omega
            exact (mAcc j hlt).of_extends (e2.trans (e3.trans e4))
  have ⟨he, hl, hwf, _, hm⟩ := hgo c (Nat.le_refl c)
  exact ⟨he, hl, hwf, fun k => hm k k.isLt⟩

/-- Compile one `insertVec` step (`9 * c^2 + 5 * c` gates). -/
def compileInsertVec {n c : Nat} (gs : List (InterpGate n)) (bw : BasisWires n c)
    (vw : WireVec n c) : List (InterpGate n) × BasisWires n c :=
  let (gs1, ww) := compileReduceVec bw gs vw
  let (gs2, fw) := compileIsFirst gs1 ww
  let (gs3, hasP') := buildFinVec (fun gsCur k => pushOr gsCur (bw.1 k) (fw k)) gs2
  let rec goRows : (r : Nat) → r ≤ c → List (InterpGate n) →
      (Fin c → Fin c → InterpWire n) → List (InterpGate n) × (Fin c → Fin c → InterpWire n)
    | 0, _, gsCur, acc => (gsCur, acc)
    | r + 1, hr, gsCur, acc =>
        let (gsA, accA) := goRows r (Nat.le_of_succ_le hr) gsCur acc
        let k : Fin c := ⟨r, hr⟩
        let (gsB, rowW) := buildFinVec (fun gsIn j =>
          pushMux gsIn (fw k) (ww j) (bw.2 k j)) gsA
        (gsB, fun k' => if k' = k then rowW else accA k')
  let (gs4, piv') := goRows c (Nat.le_refl c) gs3 (fun _ _ => .const false)
  (gs4, (hasP', piv'))

private theorem compileInsertVec_spec {n c : Nat} {gs : List (InterpGate n)} {bw : BasisWires n c}
    {vw : WireVec n c} {fP : Assignment n → Fin c → Bool}
    {fPiv : Assignment n → Fin c → Fin c → Bool} {fv : Assignment n → Fin c → Bool}
    (hWF : WellFormedGates gs) (hB : BasisMatches gs bw fP fPiv) (hV : VecMatches gs vw fv) :
    let res := compileInsertVec gs bw vw
    GateExtends gs res.1 ∧
    res.1.length = gs.length + (9 * c ^ 2 + 5 * c) ∧
    WellFormedGates res.1 ∧
    BasisMatches res.1 res.2
      (fun z => (insertVec (fP z) (fPiv z) (fv z)).1)
      (fun z => (insertVec (fP z) (fPiv z) (fv z)).2) := by
  dsimp only [compileInsertVec]
  have ⟨e1, l1, wf1, mW⟩ := compileReduceVec_spec hWF hB hV
  set p1 := compileReduceVec bw gs vw
  have ⟨e2, l2, wf2, mF⟩ := compileIsFirst_spec wf1 mW
  set p2 := compileIsFirst p1.1 p1.2
  have hB2 := hB.of_extends (e1.trans e2)
  have mW2 := mW.of_extends e2
  -- Step 3: `hasP'` via `buildFinVec.go`
  have hgoP : ∀ (r : Nat) (hr : r ≤ c) (gs₀ : List (InterpGate n)) (acc₀ : Fin c → InterpWire n),
      GateExtends p2.1 gs₀ → WellFormedGates gs₀ →
      let res := buildFinVec.go (fun gsCur k => pushOr gsCur (bw.1 k) (p2.2 k)) r hr gs₀ acc₀
      GateExtends gs₀ res.1 ∧ res.1.length = gs₀.length + r * 1 ∧
      WellFormedGates res.1 ∧
      ∀ k : Fin c, k.val < r → WireMatches res.1 (res.2 k)
        (fun z => (insertVec (fP z) (fPiv z) (fv z)).1 k) := by
    intro r
    induction r with
    | zero =>
        intro hr gs₀ acc₀ _ hwf
        exact ⟨GateExtends.refl gs₀, by simp [buildFinVec.go], hwf,
          fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ r ih =>
        intro hr gs₀ acc₀ hext₀ hwf
        dsimp only [buildFinVec.go]
        have ⟨ea, la, wfa, ma⟩ := ih (Nat.le_of_succ_le hr) gs₀ acc₀ hext₀ hwf
        set pa := buildFinVec.go (fun gsCur k => pushOr gsCur (bw.1 k) (p2.2 k))
          r (Nat.le_of_succ_le hr) gs₀ acc₀
        let k : Fin c := ⟨r, hr⟩
        have hextA : GateExtends p2.1 pa.1 := hext₀.trans ea
        have ⟨eb, lb, wfb, mb⟩ := pushOr_spec wfa ((hB2.1 k).of_extends hextA) ((mF k).of_extends hextA)
        refine ⟨ea.trans eb, ?_, wfb, ?_⟩
        · rw [lb, la]; omega
        · intro j hj
          by_cases hjeq : j = k
          · subst hjeq; simp only [k, ↓reduceIte]; exact mb
          · have hne : j ≠ ⟨r, hr⟩ := hjeq
            simp only [hne, ↓reduceIte]
            have hlt : j.val < r := by
              have : j.val ≠ r := fun h => hjeq (Fin.ext h)
              omega
            exact (ma j hlt).of_extends eb
  have ⟨e3, l3, wf3, mP'⟩ := hgoP c (Nat.le_refl c) p2.1 (fun _ => .const false) (GateExtends.refl p2.1) wf2
  set p3 := buildFinVec (fun gsCur k => pushOr gsCur (bw.1 k) (p2.2 k)) p2.1
  -- Step 4: `piv'` via `goRows`
  have hgoRow1 : ∀ (k : Fin c) (r : Nat) (hr : r ≤ c) (gs₀ : List (InterpGate n))
      (acc₀ : Fin c → InterpWire n),
      GateExtends p2.1 gs₀ → WellFormedGates gs₀ →
      let res := buildFinVec.go (fun gsIn j => pushMux gsIn (p2.2 k) (p1.2 j) (bw.2 k j))
        r hr gs₀ acc₀
      GateExtends gs₀ res.1 ∧ res.1.length = gs₀.length + r * 4 ∧
      WellFormedGates res.1 ∧
      ∀ j : Fin c, j.val < r → WireMatches res.1 (res.2 j)
        (fun z => (insertVec (fP z) (fPiv z) (fv z)).2 k j) := by
    intro k r
    induction r with
    | zero =>
        intro hr gs₀ acc₀ _ hwf
        exact ⟨GateExtends.refl gs₀, by simp [buildFinVec.go], hwf,
          fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ r ih =>
        intro hr gs₀ acc₀ hext₀ hwf
        dsimp only [buildFinVec.go]
        have ⟨ea, la, wfa, ma⟩ := ih (Nat.le_of_succ_le hr) gs₀ acc₀ hext₀ hwf
        set pa := buildFinVec.go (fun gsIn j => pushMux gsIn (p2.2 k) (p1.2 j) (bw.2 k j))
          r (Nat.le_of_succ_le hr) gs₀ acc₀
        let idx : Fin c := ⟨r, hr⟩
        have hextA : GateExtends p2.1 pa.1 := hext₀.trans ea
        have ⟨eb, lb, wfb, mb⟩ := pushMux_spec wfa ((mF k).of_extends hextA)
          ((mW2 idx).of_extends hextA) ((hB2.2 k idx).of_extends hextA)
        refine ⟨ea.trans eb, ?_, wfb, ?_⟩
        · rw [lb, la, Nat.succ_mul]; omega
        · intro j hj
          by_cases hjeq : j = idx
          · subst hjeq; simp only [idx, ↓reduceIte]; exact mb
          · have hne : j ≠ ⟨r, hr⟩ := hjeq
            simp only [hne, ↓reduceIte]
            have hlt : j.val < r := by
              have : j.val ≠ r := fun h => hjeq (Fin.ext h)
              omega
            exact (ma j hlt).of_extends eb
  have hgoRows : ∀ (r : Nat) (hr : r ≤ c) (gs₀ : List (InterpGate n))
      (acc₀ : Fin c → Fin c → InterpWire n),
      GateExtends p2.1 gs₀ → WellFormedGates gs₀ →
      let res := compileInsertVec.goRows bw p1.2 p2.2 r hr gs₀ acc₀
      GateExtends gs₀ res.1 ∧ res.1.length = gs₀.length + r * (c * 4) ∧
      WellFormedGates res.1 ∧
      ∀ k : Fin c, k.val < r → ∀ j : Fin c, WireMatches res.1 (res.2 k j)
        (fun z => (insertVec (fP z) (fPiv z) (fv z)).2 k j) := by
    intro r
    induction r with
    | zero =>
        intro hr gs₀ acc₀ _ hwf
        exact ⟨GateExtends.refl gs₀, by simp [compileInsertVec.goRows], hwf,
          fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
    | succ r ih =>
        intro hr gs₀ acc₀ hext₀ hwf
        dsimp only [compileInsertVec.goRows]
        have ⟨ea, la, wfa, ma⟩ := ih (Nat.le_of_succ_le hr) gs₀ acc₀ hext₀ hwf
        set pa := compileInsertVec.goRows bw p1.2 p2.2 r (Nat.le_of_succ_le hr) gs₀ acc₀
        let k : Fin c := ⟨r, hr⟩
        have ⟨eb, lb, wfb, mb⟩ := hgoRow1 k c (Nat.le_refl c) pa.1 (fun _ => .const false)
          (hext₀.trans ea) wfa
        refine ⟨ea.trans eb, ?_, wfb, ?_⟩
        · change (buildFinVec.go (fun gsIn j => pushMux gsIn (p2.2 k) (p1.2 j) (bw.2 k j))
            c (Nat.le_refl c) pa.1 (fun _ => .const false)).1.length = _
          rw [lb, la, Nat.succ_mul]; omega
        · intro k' hk' j
          by_cases hkeq : k' = k
          · subst hkeq; simp only [k, ↓reduceIte]; exact mb j j.isLt
          · have hne : k' ≠ ⟨r, hr⟩ := hkeq
            simp only [hne, ↓reduceIte]
            have hlt : k'.val < r := by
              have : k'.val ≠ r := fun h => hkeq (Fin.ext h)
              omega
            exact (ma k' hlt j).of_extends eb
  have ⟨e4, l4, wf4, mPiv'⟩ := hgoRows c (Nat.le_refl c) p3.1 (fun _ _ => .const false) e3 wf3
  refine ⟨e1.trans (e2.trans (e3.trans e4)), ?_, wf4,
    fun k => (mP' k k.isLt).of_extends e4, fun k j => mPiv' k k.isLt j⟩
  change (compileInsertVec.goRows bw p1.2 p2.2 c (Nat.le_refl c) p3.1 (fun _ _ => .const false)).1.length = _
  rw [l4]
  dsimp only [p3, buildFinVec]
  rw [l3, l2, l1]
  have hsq : c ^ 2 = c * c := Nat.pow_two c
  rw [hsq]; ring

/-- **Constructive `mSP_{𝔽₂} → InterpCircuit` Compiler (`mspToGeneralCircuit`):**
Compiles any `MonotoneSpanProgram (ZMod 2) n` into an explicit general Boolean circuit computing
`mspEvalBool P` via `𝔽₂` incremental row-echelon Gaussian elimination. -/
def mspToGeneralCircuit {n : Nat} (P : MonotoneSpanProgram (ZMod 2) n) : InterpCircuit n :=
  let initBW : BasisWires n P.cols := (fun _ => .const false, fun _ _ => .const false)
  let (gsRows, bwFinal) := (List.finRange P.rows).foldl
    (fun (st : List (InterpGate n) × BasisWires n P.cols) (i : Fin P.rows) =>
      let (gsCur, bwCur) := st
      let (gsRow, rowW) := buildFinVec (fun gsIn j =>
        pushAnd gsIn (.lit (P.label i) true) (.const (f2ToBool (P.mat i j)))) gsCur
      compileInsertVec gsRow bwCur rowW)
    ([], initBW)
  let tgtW : WireVec n P.cols := fun j => .const (f2ToBool (P.target j))
  let (gsRem, remW) := compileReduceVec bwFinal gsRows tgtW
  let (gsAny, anyW) := pushOrList gsRem ((List.finRange P.cols).map remW)
  let (gsOut, outW) := pushNot gsAny anyW
  ⟨gsOut, outW⟩

/-- **Exact Specification of `mspToGeneralCircuit` (`mSP_{𝔽₂} ⊆ P/poly`):**
For every `P : MonotoneSpanProgram (ZMod 2) n`, `mspToGeneralCircuit P` is well-formed, has
explicit polynomial gate count `≤ (P.rows + 1) * (9 * P.cols ^ 2 + 6 * P.cols) + P.cols + 1`,
and agrees with `mspEvalBool P` on every input `u : Assignment n`. -/
theorem mspToGeneralCircuit_spec {n : Nat} (P : MonotoneSpanProgram (ZMod 2) n) :
    (mspToGeneralCircuit P).WellFormed ∧
    (mspToGeneralCircuit P).size ≤ (P.rows + 1) * (9 * P.cols ^ 2 + 6 * P.cols) + P.cols + 1 ∧
    ∀ u : Assignment n, (mspToGeneralCircuit P).eval u = mspEvalBool P u := by
  let rowStep (st : List (InterpGate n) × BasisWires n P.cols) (i : Fin P.rows) :=
    let (gsCur, bwCur) := st
    let (gsRow, rowW) := buildFinVec (fun gsIn j =>
      pushAnd gsIn (.lit (P.label i) true) (.const (f2ToBool (P.mat i j)))) gsCur
    compileInsertVec gsRow bwCur rowW
  have hfold : ∀ (is : List (Fin P.rows)) (gs₀ : List (InterpGate n)) (bw₀ : BasisWires n P.cols)
      (fP₀ : Assignment n → Fin P.cols → Bool)
      (fPiv₀ : Assignment n → Fin P.cols → Fin P.cols → Bool),
      WellFormedGates gs₀ → BasisMatches gs₀ bw₀ fP₀ fPiv₀ →
      let res := is.foldl rowStep (gs₀, bw₀)
      res.1.length = gs₀.length + is.length * (9 * P.cols ^ 2 + 6 * P.cols) ∧
      WellFormedGates res.1 ∧
      BasisMatches res.1 res.2
        (fun z => (is.foldl (fun st i =>
          insertVec st.1 st.2 (fun j => z (P.label i) && f2ToBool (P.mat i j))) (fP₀ z, fPiv₀ z)).1)
        (fun z => (is.foldl (fun st i =>
          insertVec st.1 st.2 (fun j => z (P.label i) && f2ToBool (P.mat i j))) (fP₀ z, fPiv₀ z)).2) := by
    intro is
    induction is with
    | nil =>
        intro gs₀ bw₀ fP₀ fPiv₀ hwf hbm
        exact ⟨by simp, hwf, hbm⟩
    | cons i is ih =>
        intro gs₀ bw₀ fP₀ fPiv₀ hwf hbm
        simp only [List.foldl_cons, List.length_cons]
        have hstepRow : ∀ (gsIn : List (InterpGate n)) (j : Fin P.cols),
            WellFormedGates gsIn →
            let r := pushAnd gsIn (.lit (P.label i) true) (.const (f2ToBool (P.mat i j)))
            GateExtends gsIn r.1 ∧ r.1.length = gsIn.length + 1 ∧
            WellFormedGates r.1 ∧
            WireMatches r.1 r.2 (fun z => z (P.label i) && f2ToBool (P.mat i j)) :=
          fun gsIn j hwfIn => pushAnd_spec hwfIn (wireMatches_var gsIn (P.label i))
            (wireMatches_const gsIn (f2ToBool (P.mat i j)))
        have ⟨eR, lR, wfR, mR⟩ := buildFinVec_spec
          (fun gsIn j => pushAnd gsIn (.lit (P.label i) true) (.const (f2ToBool (P.mat i j))))
          (fun z j => z (P.label i) && f2ToBool (P.mat i j)) hstepRow gs₀ hwf
        have ⟨eI, lI, wfI, mI⟩ := compileInsertVec_spec wfR (hbm.of_extends eR) mR
        have ⟨lRest, wfRest, mRest⟩ := ih _ _ _ _ wfI mI
        refine ⟨?_, wfRest, mRest⟩
        rw [lRest, lI, lR]
        ring
  have hwf0 : WellFormedGates ([] : List (InterpGate n)) := fun _ hi => by cases hi
  have hbm0 : BasisMatches (c := P.cols) ([] : List (InterpGate n))
      ((fun _ => .const false), (fun _ _ => .const false))
      (fun _ _ => false) (fun _ _ _ => false) :=
    ⟨fun _ => wireMatches_const [] false, fun _ _ => wireMatches_const [] false⟩
  have ⟨lRows, wfRows, bmRows⟩ := hfold (List.finRange P.rows) [] _ _ _ hwf0 hbm0
  dsimp only [mspToGeneralCircuit]
  set pRows := (List.finRange P.rows).foldl rowStep
    ([], (fun _ => .const false, fun _ _ => .const false))
  have mTgt : VecMatches pRows.1 (fun j : Fin P.cols => .const (f2ToBool (P.target j)))
      (fun _ j => f2ToBool (P.target j)) :=
    fun j => wireMatches_const pRows.1 (f2ToBool (P.target j))
  have ⟨_, lRem, wfRem, mRem⟩ := compileReduceVec_spec wfRows bmRows mTgt
  set pRem := compileReduceVec pRows.2 pRows.1 (fun j => .const (f2ToBool (P.target j)))
  let wsList := (List.finRange P.cols).map pRem.2
  let fsList : List (Assignment n → Bool) := (List.finRange P.cols).map fun j z =>
    reduceVec
      ((List.finRange P.rows).foldl (fun st i =>
        insertVec st.1 st.2 (fun j => z (P.label i) && f2ToBool (P.mat i j)))
        (fun _ => false, fun _ _ => false)).1
      ((List.finRange P.rows).foldl (fun st i =>
        insertVec st.1 st.2 (fun j => z (P.label i) && f2ToBool (P.mat i j)))
        (fun _ => false, fun _ _ => false)).2
      (fun j => f2ToBool (P.target j)) j
  have hwsLen : wsList.length = fsList.length := by simp [wsList, fsList]
  have hwsMatch : ∀ (idx : Nat) (h1 : idx < wsList.length) (h2 : idx < fsList.length),
      WireMatches pRem.1 wsList[idx] fsList[idx] := by
    intro idx h1 h2
    simp only [wsList, fsList, List.getElem_map]
    let fr := List.finRange P.cols
    have hidx : idx < fr.length := by simpa [fr, wsList] using h1
    exact mRem (fr[idx]'hidx)
  have ⟨_, lAny, wfAny, mAny⟩ := pushOrList_spec wsList fsList pRem.1 hwsLen wfRem hwsMatch
  have ⟨_, lOut, wfOut, mOut⟩ := pushNot_spec wfAny mAny
  refine ⟨⟨mOut.1, wfOut⟩, ?_, fun u => ?_⟩
  · dsimp only [InterpCircuit.size]
    rw [lOut, lAny, lRem, lRows]
    simp only [List.length_nil, Nat.zero_add, List.length_finRange, wsList, List.length_map]
    have hsq : P.cols ^ 2 = P.cols * P.cols := Nat.pow_two P.cols
    nlinarith [hsq]
  · dsimp only [InterpCircuit.eval]
    rw [mOut.2 u, ← mspGaussEval_eq_mspEvalBool P u]
    dsimp only [mspGaussEval, fsList]
    simp only [List.any_map, Function.comp_def]

end F2GaussianEliminationCompiler

section UnconditionalExponentialGap

/-! ## Section 3: Unconditional Exponential `mP ⊊ P/poly` Separation (Zero Unproved Oracles) -/

/-- Input dimension `tardosLinearLen g hg := liftedInputLen (gridTseitinCNF g hg2) ((512 * N)^5)`
for the unconditional lifted-Tseitin `mSP_{𝔽₂}` monotone function at 4D grid parameter `g ≥ 4`. -/
def tardosLinearLen (g : Nat) (hg : 4 ≤ g) : Nat :=
  let hg2 : 2 ≤ g := by omega
  let N := (grid4Graph g hg2).numE
  let m := (512 * N) ^ 5
  liftedInputLen (gridTseitinCNF g hg2) m

/-- Explicit lifted-Tseitin `MonotoneSpanProgram (ZMod 2)` for `g ≥ 4`. -/
noncomputable def tardosLinearMSP (g : Nat) (hg : 4 ≤ g) :
    MonotoneSpanProgram (ZMod 2) (tardosLinearLen g hg) :=
  let hg2 : 2 ≤ g := by omega
  let N := (grid4Graph g hg2).numE
  let m := (512 * N) ^ 5
  have hm1 : 1 ≤ m := Nat.pow_pos (by
    dsimp only [N, grid4Graph, grid4NumE]
    have h1 : 1 ≤ g - 1 := by omega
    have h2 : 1 ≤ g := by omega
    exact Nat.mul_pos (by decide)
      (Nat.mul_pos (by decide) (Nat.mul_pos h2 (Nat.mul_pos h2 (Nat.mul_pos h2 h1)))))
  ns_to_monotoneSpanProgram hm1 (gridTseitin_unsat g hg2).1 (gridTseitin_ns_f2_proof g hg2)

/-- Explicit total monotone Boolean function `tardosLinearFn g hg := mspEvalBool (tardosLinearMSP g hg)`. -/
noncomputable def tardosLinearFn (g : Nat) (hg : 4 ≤ g) :
    Assignment (tardosLinearLen g hg) → Bool :=
  mspEvalBool (tardosLinearMSP g hg)

/-- Explicit polynomial-size general (non-monotone) Boolean circuit `tardosLinearCircuit g hg`
computing `tardosLinearFn g hg` via `𝔽₂` Gaussian elimination. -/
noncomputable def tardosLinearCircuit (g : Nat) (hg : 4 ≤ g) :
    InterpCircuit (tardosLinearLen g hg) :=
  mspToGeneralCircuit (tardosLinearMSP g hg)

private theorem dedupList_length_le {α : Type} [DecidableEq α] (xs : List α) :
    (GGKSResolutionLifting.dedupList xs).length ≤ xs.length :=
  nodup_length_le_of_subset (GGKSResolutionLifting.dedupList xs) xs
    (GGKSResolutionLifting.dedupList_nodup xs)
    (fun x hx => (GGKSResolutionLifting.mem_dedupList xs x).mp hx)

private theorem parityClausesAux_length_le {n : Nat} :
    ∀ (vs : List (Fin n)) (target : Bool), (parityClausesAux vs target).length ≤ 2 ^ vs.length
  | [], false => by simp [parityClausesAux]
  | [], true => by simp [parityClausesAux]
  | v :: vs, target => by
      simp only [parityClausesAux, List.length_append, List.length_map, List.length_cons,
        Nat.pow_succ]
      have h1 := parityClausesAux_length_le vs (!target)
      have h2 := parityClausesAux_length_le vs target
      omega

private theorem parityClausesAux_nonempty_of_cons {n : Nat} (e : Fin n) (es : List (Fin n))
    (target : Bool) : ∃ c ∈ parityClausesAux (e :: es) target, e ∈ clauseVarList c := by
  have hne : ∀ (vs : List (Fin n)) (t : Bool),
      vs ≠ [] → ∃ c ∈ parityClausesAux vs t, c ≠ [] := by
    intro vs
    induction vs with
    | nil => intro _ h; exact False.elim (h rfl)
    | cons v vs ih =>
        intro t _
        cases vs with
        | nil =>
            cases t with
            | false =>
                refine ⟨[⟨v, false⟩], ?_, by simp⟩
                simp [parityClausesAux]
            | true =>
                refine ⟨[⟨v, true⟩], ?_, by simp⟩
                simp [parityClausesAux]
        | cons v2 vs2 =>
            obtain ⟨c₀, hc₀, _⟩ := ih (!t) (by simp)
            refine ⟨⟨v, false⟩ :: c₀, ?_, by simp⟩
            rw [parityClausesAux, List.mem_append]
            exact Or.inl (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩)
  cases es with
  | nil =>
      cases target with
      | false =>
          refine ⟨[⟨e, false⟩], by simp [parityClausesAux], ?_⟩
          exact mem_clauseVarList_of_mem (lt := ⟨e, false⟩) List.mem_cons_self
      | true =>
          refine ⟨[⟨e, true⟩], by simp [parityClausesAux], ?_⟩
          exact mem_clauseVarList_of_mem (lt := ⟨e, true⟩) List.mem_cons_self
  | cons e2 es2 =>
      obtain ⟨c₀, hc₀, _⟩ := hne (e2 :: es2) (!target) (by simp)
      refine ⟨⟨e, false⟩ :: c₀, ?_, ?_⟩
      · rw [parityClausesAux, List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨c₀, hc₀, rfl⟩)
      · exact mem_clauseVarList_of_mem (lt := ⟨e, false⟩) List.mem_cons_self

private theorem grid4_origin_incEdges_nonempty (g : Nat) (hg : 4 ≤ g) :
    let hg2 : 2 ≤ g := by omega
    (incEdges (grid4Graph g hg2) ⟨0, by dsimp [grid4Graph]; positivity⟩) ≠ [] := by
  intro hg2
  have hlt1 : 1 < (grid4Graph g hg2).numV := by
    dsimp [grid4Graph]
    have h16 : 2 ^ 4 ≤ g ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  let v0 : Fin (grid4Graph g hg2).numV := ⟨0, by omega⟩
  let v1 : Fin (grid4Graph g hg2).numV := ⟨1, hlt1⟩
  have hne : ∀ u v : Fin (grid4Graph g hg2).numV, Walk (grid4Graph g hg2) u v →
      u ≠ v → incEdges (grid4Graph g hg2) u ≠ [] := by
    intro u v hw huv hnil
    cases hw with
    | nil _ => exact huv rfl
    | step e he _ =>
        have hinc : e ∈ incEdges (grid4Graph g hg2) u := by
          dsimp only [incEdges]
          rw [List.mem_filter]
          refine ⟨List.mem_finRange e, ?_⟩
          rcases he with h1 | h1 <;> simp [h1]
        rw [hnil] at hinc
        cases hinc
  exact hne v0 v1 (grid4Graph_connected g hg2 v0 v1)
    (fun h => by have : (0 : Nat) = 1 := congrArg Fin.val h; omega)

private theorem m_le_tardosLinearLen (g : Nat) (hg : 4 ≤ g) :
    let hg2 : 2 ≤ g := by omega
    let m := (512 * (grid4Graph g hg2).numE) ^ 5
    m ≤ tardosLinearLen g hg := by
  intro hg2 m
  have hinc_ne := grid4_origin_incEdges_nonempty g hg
  cases hinc : incEdges (grid4Graph g hg2) ⟨0, by dsimp [grid4Graph]; positivity⟩ with
  | nil => exact False.elim (hinc_ne hinc)
  | cons e es =>
      obtain ⟨c₀, hc₀, hec₀⟩ := parityClausesAux_nonempty_of_cons e es
        (grid4OddCharge g hg2 ⟨0, by dsimp [grid4Graph]; positivity⟩)
      let F := gridTseitinCNF g hg2
      have hc₀_mem : c₀ ∈ F := by
        dsimp only [F, gridTseitinCNF, tseitinCNF]
        refine List.mem_flatMap.mpr ⟨⟨0, by dsimp [grid4Graph]; positivity⟩, List.mem_finRange _, ?_⟩
        rwa [hinc]
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hc₀_mem
      have hvar_pos : 1 ≤ (clauseVarList (F[idx]'hidx_lt)).length := by
        rw [hidx_eq]
        exact List.length_pos_of_mem hec₀
      have hm1 : 1 ≤ m := Nat.pow_pos (by
        dsimp only [grid4Graph, grid4NumE]
        have h1 : 1 ≤ g - 1 := by omega
        have h2 : 1 ≤ g := by omega
        exact Nat.mul_pos (by decide)
          (Nat.mul_pos (by decide) (Nat.mul_pos h2 (Nat.mul_pos h2 (Nat.mul_pos h2 h1)))))
      have hterm : m ≤ ((TreeCPDensityCore.allFinFuns (clauseVarList (F[idx]'hidx_lt)).length
          (List.finRange m)).map (fun β => (⟨⟨idx, hidx_lt⟩, β⟩ :
            LiftedCoord F m))).length := by
        rw [List.length_map, allFinFuns_length_local, List.length_finRange]
        calc m = m ^ 1 := (Nat.pow_one m).symm
          _ ≤ m ^ (clauseVarList (F[idx]'hidx_lt)).length :=
            Nat.pow_le_pow_right hm1 hvar_pos
      have hflat_ge : ∀ {α β : Type} (xs : List α) (f : α → List β) (x : α),
          x ∈ xs → (f x).length ≤ (xs.flatMap f).length := by
        intro α β xs f x hx
        induction xs with
        | nil => cases hx
        | cons a as ih =>
            rw [List.flatMap_cons, List.length_append]
            rcases List.mem_cons.mp hx with rfl | hmem
            · exact Nat.le_add_right _ _
            · exact Nat.le_trans (ih hmem) (Nat.le_add_left _ _)
      dsimp only [tardosLinearLen, liftedInputLen, liftedCoordList]
      exact Nat.le_trans hterm
        (hflat_ge (List.finRange F.length)
          (fun ci => (TreeCPDensityCore.allFinFuns (clauseVarList (F[ci.val]'ci.isLt)).length
            (List.finRange m)).map (fun β => (⟨ci, β⟩ : LiftedCoord F m)))
          ⟨idx, hidx_lt⟩ (List.mem_finRange _))

private theorem gridTseitinCNF_length_le_m (g : Nat) (hg : 4 ≤ g) :
    let hg2 : 2 ≤ g := by omega
    let m := (512 * (grid4Graph g hg2).numE) ^ 5
    (gridTseitinCNF g hg2).length ≤ m := by
  intro hg2 m
  have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B := by
    intro α β xs f B hB
    induction xs with
    | nil => simp
    | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1 := hB a List.mem_cons_self
        have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
        omega
  have hcnf_le : (gridTseitinCNF g hg2).length ≤ g ^ 4 * 256 := by
    dsimp only [gridTseitinCNF, tseitinCNF]
    have h1 := hflat (List.finRange (grid4Graph g hg2).numV)
      (fun v => parityClausesAux (incEdges (grid4Graph g hg2) v) (grid4OddCharge g hg2 v)) 256
      (fun v _ => Nat.le_trans (parityClausesAux_length_le _ _)
        (Nat.pow_le_pow_right (by decide) (grid4_maxDeg_le_8 g hg2 v)))
    simpa [grid4Graph, List.length_finRange] using h1
  have hN_ge : g ^ 4 ≤ (grid4Graph g hg2).numE := by
    dsimp only [grid4Graph, grid4NumE]
    have hg4 : g ^ 4 = g * (g * (g * g)) := by simp [Nat.pow_succ]; ring
    rw [hg4]
    have h4g : g ≤ 4 * (g - 1) := by omega
    have hmul : g * (g * (g * g)) ≤ g * (g * (g * (4 * (g - 1)))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h4g))
    have hcomm : g * (g * (g * (4 * (g - 1)))) = 4 * (g * (g * (g * (g - 1)))) := by ring
    omega
  have hM_ge : g ^ 4 * 256 ≤ 512 * (grid4Graph g hg2).numE := by omega
  have hM1 : 1 ≤ 512 * (grid4Graph g hg2).numE := by
    have : 1 ≤ g ^ 4 := Nat.pow_pos (by omega)
    omega
  have hM_le_m : 512 * (grid4Graph g hg2).numE ≤ m := by
    dsimp only [m]
    calc 512 * (grid4Graph g hg2).numE = (512 * (grid4Graph g hg2).numE) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (512 * (grid4Graph g hg2).numE) ^ 5 := Nat.pow_le_pow_right hM1 (by decide)
  exact Nat.le_trans hcnf_le (Nat.le_trans hM_ge hM_le_m)

private theorem nsMSPColList_length_le {p N m : Nat} (hp : 2 ≤ p) (hm : 1 ≤ m) {F : CNF N}
    (hU : F.Unsatisfiable)
    (π : IdealProofSystem.NSProof (ZMod p) (IdealProofSystem.cnfToPolySystem (ZMod p) F)) :
    (ns_to_monotoneSpanProgram hm hU π).cols ≤
      1 + (ns_to_monotoneSpanProgram hm hU π).rows * 2 ^ π.degree := by
  change (nsMSPColList π m).length ≤ 1 + (nsMSPRowList π m).length * 2 ^ π.degree
  dsimp only [nsMSPColList]
  have h1 := dedupList_length_le (emptyPartialPtr N m ::
    (nsMSPRowList π m).flatMap fun row =>
      (nsTermVarSet F (nsTermAt π row.1)).powerset.toList.map fun S =>
        subPartialPtr (nsTermVarSet F (nsTermAt π row.1)).toList row.2 S)
  rw [List.length_cons] at h1
  have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (B : Nat),
      (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B := by
    intro α β xs f B hB
    induction xs with
    | nil => simp
    | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
        have h1' := hB a List.mem_cons_self
        have h2' := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
        omega
  have h2 := hflat (nsMSPRowList π m) (fun row =>
    (nsTermVarSet F (nsTermAt π row.1)).powerset.toList.map fun S =>
      subPartialPtr (nsTermVarSet F (nsTermAt π row.1)).toList row.2 S) (2 ^ π.degree) (fun row _ => by
    rw [List.length_map, Finset.length_toList, Finset.card_powerset]
    exact Nat.pow_le_pow_right (by decide) (nsTermVarSet_card_le_degree hp π (List.get_mem _ row.1)))
  omega

/-- Polynomial gate-count bound for `tardosLinearCircuit g hg`:
`(tardosLinearCircuit g hg).size ≤ 2 ^ 21 * (tardosLinearLen g hg + 2) ^ 27`. -/
theorem tardosLinearCircuit_size_poly (g : Nat) (hg : 4 ≤ g) :
    (tardosLinearCircuit g hg).size ≤ 2 ^ 21 * (tardosLinearLen g hg + 2) ^ 27 := by
  let hg2 : 2 ≤ g := by omega
  let N := (grid4Graph g hg2).numE
  let m := (512 * N) ^ 5
  have hm1 : 1 ≤ m := Nat.pow_pos (by
    dsimp only [N, grid4Graph, grid4NumE]
    have h1 : 1 ≤ g - 1 := by omega
    have h2 : 1 ≤ g := by omega
    exact Nat.mul_pos (by decide)
      (Nat.mul_pos (by decide) (Nat.mul_pos h2 (Nat.mul_pos h2 (Nat.mul_pos h2 h1)))))
  let P := tardosLinearMSP g hg
  have hspec := mspToGeneralCircuit_spec P
  have hdeg8 : (gridTseitin_ns_f2_proof g hg2).degree ≤ 8 := gridTseitin_ns_f2_degree_le_8 g hg2
  have hterms : (nsExpandedTerms (gridTseitin_ns_f2_proof g hg2)).length =
      (gridTseitinCNF g hg2).length := tseitin_ns_f2_proof_expandedTerms_length _ _ _
  have hrows_m9 : P.rows ≤ m ^ 9 := by
    have h1 : P.rows ≤ (nsExpandedTerms (gridTseitin_ns_f2_proof g hg2)).length *
        m ^ (gridTseitin_ns_f2_proof g hg2).degree :=
      nsMSPRowList_length_le (by decide) hm1 (gridTseitin_ns_f2_proof g hg2)
    have h2 : P.rows ≤ (gridTseitinCNF g hg2).length * m ^ 8 := by
      rw [hterms] at h1
      exact Nat.le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hm1 hdeg8))
    have h3 : (gridTseitinCNF g hg2).length ≤ m := gridTseitinCNF_length_le_m g hg
    calc P.rows ≤ m * m ^ 8 := Nat.le_trans h2 (Nat.mul_le_mul_right _ h3)
      _ = m ^ 9 := by ring
  have hm_le_n : m ≤ tardosLinearLen g hg := m_le_tardosLinearLen g hg
  let n := tardosLinearLen g hg
  have hrows_n : P.rows ≤ (n + 2) ^ 9 := by
    calc P.rows ≤ m ^ 9 := hrows_m9
      _ ≤ (n + 2) ^ 9 := Nat.pow_le_pow_left (by omega) 9
  have hcols_le : P.cols ≤ 257 * (n + 2) ^ 9 := by
    have hc1 : P.cols ≤ 1 + P.rows * 2 ^ (gridTseitin_ns_f2_proof g hg2).degree :=
      nsMSPColList_length_le (by decide : 2 ≤ 2) hm1 (gridTseitin_unsat g hg2).1
        (gridTseitin_ns_f2_proof g hg2)
    have h2d : 2 ^ (gridTseitin_ns_f2_proof g hg2).degree ≤ 256 :=
      Nat.pow_le_pow_right (by decide) hdeg8
    have hpow9 : 1 ≤ (n + 2) ^ 9 := Nat.pow_pos (by omega)
    have hc2 : P.cols ≤ 1 + P.rows * 256 :=
      Nat.le_trans hc1 (Nat.add_le_add_left (Nat.mul_le_mul_left _ h2d) 1)
    have hc3 : P.rows * 256 ≤ (n + 2) ^ 9 * 256 := Nat.mul_le_mul_right 256 hrows_n
    omega
  have hX : 1 ≤ (n + 2) ^ 9 := Nat.pow_pos (by omega)
  let X := (n + 2) ^ 9
  have hX3 : X ^ 3 = (n + 2) ^ 27 := by
    dsimp only [X]; rw [← Nat.pow_mul]
  have hsz : (tardosLinearCircuit g hg).size ≤
      (P.rows + 1) * (9 * P.cols ^ 2 + 6 * P.cols) + P.cols + 1 := hspec.2.1
  have h1 : P.rows + 1 ≤ 2 * X := by omega
  have h2 : P.cols ^ 2 ≤ 257 ^ 2 * X ^ 2 := by
    calc P.cols ^ 2 ≤ (257 * X) ^ 2 := Nat.pow_le_pow_left hcols_le 2
      _ = 257 ^ 2 * X ^ 2 := by rw [Nat.mul_pow]
  have h3 : 9 * P.cols ^ 2 + 6 * P.cols ≤ (9 * 257 ^ 2 + 6 * 257) * X ^ 2 := by
    have hX_le_X2 : X ≤ X ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right X hX
    have h6 : 6 * P.cols ≤ 6 * 257 * X ^ 2 := by
      calc 6 * P.cols ≤ 6 * (257 * X) := Nat.mul_le_mul_left 6 hcols_le
        _ = 6 * 257 * X := by ring
        _ ≤ 6 * 257 * X ^ 2 := Nat.mul_le_mul_left _ hX_le_X2
    have h9 : 9 * P.cols ^ 2 ≤ 9 * 257 ^ 2 * X ^ 2 := by
      calc 9 * P.cols ^ 2 ≤ 9 * (257 ^ 2 * X ^ 2) := Nat.mul_le_mul_left 9 h2
        _ = 9 * 257 ^ 2 * X ^ 2 := by ring
    calc 9 * P.cols ^ 2 + 6 * P.cols
        ≤ 9 * 257 ^ 2 * X ^ 2 + 6 * 257 * X ^ 2 := Nat.add_le_add h9 h6
      _ = (9 * 257 ^ 2 + 6 * 257) * X ^ 2 := by ring
  have hprod : (P.rows + 1) * (9 * P.cols ^ 2 + 6 * P.cols) ≤
      2 * (9 * 257 ^ 2 + 6 * 257) * X ^ 3 := by
    calc (P.rows + 1) * (9 * P.cols ^ 2 + 6 * P.cols)
        ≤ (2 * X) * ((9 * 257 ^ 2 + 6 * 257) * X ^ 2) := Nat.mul_le_mul h1 h3
      _ = 2 * (9 * 257 ^ 2 + 6 * 257) * (X * X ^ 2) := by ring
      _ = 2 * (9 * 257 ^ 2 + 6 * 257) * X ^ 3 := by rw [← Nat.pow_succ']
  have hX_le_X3 : X ≤ X ^ 3 := Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hX (by decide))
  have hX3_pos : 1 ≤ X ^ 3 := Nat.pow_pos hX
  have htail : P.cols + 1 ≤ 258 * X ^ 3 := by omega
  have hsum : (P.rows + 1) * (9 * P.cols ^ 2 + 6 * P.cols) + P.cols + 1 ≤
      (2 * (9 * 257 ^ 2 + 6 * 257) + 258) * X ^ 3 := by
    have hcomb : 2 * (9 * 257 ^ 2 + 6 * 257) * X ^ 3 + 258 * X ^ 3 =
        (2 * (9 * 257 ^ 2 + 6 * 257) + 258) * X ^ 3 := by ring
    omega
  have htot : (tardosLinearCircuit g hg).size ≤ (2 * (9 * 257 ^ 2 + 6 * 257) + 258) * X ^ 3 :=
    Nat.le_trans hsz hsum
  have hconst : 2 * (9 * 257 ^ 2 + 6 * 257) + 258 ≤ 2 ^ 21 := by decide
  rw [← hX3]
  exact Nat.le_trans htot (Nat.mul_le_mul_right (X ^ 3) hconst)

/-- **Unconditional Self-Contained Exponential `mP` vs. `P/poly` Gap
(`tardos_unconditional_mP_vs_PPoly_exp_gap`):**
For every 4D grid parameter `g ≥ 4` (with `N = (grid4Graph g hg2).numE`, `M = 512 * N`,
`m = M ^ 5`, `d = (g ^ 3 / 9 - 1) / 3`, and `n = tardosLinearLen g hg ≤ O(g ^ 164)`):
1. `tardosLinearFn g hg` is strictly monotone;
2. `tardosLinearCircuit g hg` is a well-formed general (non-monotone) Boolean circuit computing
   `tardosLinearFn g hg` in explicit polynomial size `≤ 2 ^ 21 * (n + 2) ^ 27`;
3. Every well-formed `MonotoneCircuit n` computing `tardosLinearFn g hg` requires exponential size
   `M ^ d < 4 * (3 * C.size + 1)` and `2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)`. -/
theorem tardos_unconditional_mP_vs_PPoly_exp_gap (g : Nat) (hg : 4 ≤ g) :
    let hg2 : 2 ≤ g := by omega
    let N := (grid4Graph g hg2).numE
    let M := 512 * N
    let m := M ^ 5
    let d := (g ^ 3 / 9 - 1) / 3
    let n := tardosLinearLen g hg
    n ≤ (gridTseitinCNF g hg2).length * m ^ 8 ∧
    (∀ u v : Assignment n, (∀ q, u q = true → v q = true) →
      tardosLinearFn g hg u = true → tardosLinearFn g hg v = true) ∧
    (ComputesGeneralFn (tardosLinearCircuit g hg) (tardosLinearFn g hg) ∧
     (tardosLinearCircuit g hg).size ≤ 2 ^ 21 * (n + 2) ^ 27) ∧
    (∀ C : MonotoneCircuit n, C.WellFormed → (∀ u, C.eval u = tardosLinearFn g hg u) →
      M ^ d < 4 * (3 * C.size + 1) ∧ 2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1)) := by
  intro hg2 N M m d n
  have hm1 : 1 ≤ m := Nat.pow_pos (by
    dsimp only [M, N, grid4Graph, grid4NumE]
    have h1 : 1 ≤ g - 1 := by omega
    have h2 : 1 ≤ g := by omega
    exact Nat.mul_pos (by decide)
      (Nat.mul_pos (by decide) (Nat.mul_pos h2 (Nat.mul_pos h2 (Nat.mul_pos h2 h1)))))
  have hspecC := mspToGeneralCircuit_spec (tardosLinearMSP g hg)
  have hspecMSP := ns_to_monotoneSpanProgram_spec (by decide : 2 ≤ 2) hm1
    (gridTseitin_unsat g hg2).1 (gridTseitin_ns_f2_proof g hg2)
  have hN1 : 1 ≤ N := by
    dsimp only [N, grid4Graph, grid4NumE]
    have h1 : 1 ≤ g - 1 := by omega
    have h2 : 1 ≤ g := by omega
    exact Nat.mul_pos (by decide) (Nat.mul_pos h2 (Nat.mul_pos h2 (Nat.mul_pos h2 h1)))
  have hg3 : 64 ≤ g ^ 3 := Nat.le_trans (by decide) (Nat.pow_le_pow_left hg 3)
  have hd1 : 1 ≤ d := by dsimp only [d]; omega
  have hdN : d ≤ N := by
    have hg3_le : g ^ 3 ≤ N := by
      dsimp only [N, grid4Graph, grid4NumE]
      have h1 : 1 ≤ g - 1 := by omega
      have h2 : g ^ 3 = g * (g * g) := by simp only [Nat.pow_succ, Nat.pow_zero]; ring
      have h3 : g * (g * g) ≤ g * (g * (g * (g - 1))) :=
        Nat.mul_le_mul_left g (Nat.mul_le_mul_left g (Nat.le_mul_of_pos_right g h1))
      have h4 : g * (g * (g * (g - 1))) ≤ 4 * (g * (g * (g * (g - 1)))) :=
        Nat.le_mul_of_pos_left _ (by decide)
      omega
    dsimp only [d]; omega
  refine ⟨liftedInputLen_gridTseitin_le g m hg2 hm1,
    fun u v hle hu => mspEvalBool_monotone (tardosLinearMSP g hg) hle hu,
    ⟨⟨hspecC.1, hspecC.2.2⟩, tardosLinearCircuit_size_poly g hg⟩,
    fun C hWF hcomp => ?_⟩
  have hsepC : SeparatesGKRS (gridTseitinCNF g hg2) m C.eval :=
    ⟨fun x => by
       have h1 := hcomp (aliceEnc (gridTseitinCNF g hg2) m x)
       rw [h1]; exact hspecMSP.2.1.1 x,
     fun y => by
       have h1 := hcomp (bobEnc (gridTseitinCNF g hg2) m y)
       rw [h1]; exact hspecMSP.2.1.2 y⟩
  have hwidth : ∀ ρ : DAGResProof (gridTseitinCNF g hg2), 3 * d < ρ.width := fun ρ => by
    have hw := gridTseitin_dag_width_lower_bound g hg2 ρ
    dsimp only [d]; omega
  exact monotoneCircuit_exp_lb_separatesGKRS hN1 hd1 hdN (Nat.le_refl M)
    (gridTseitin_unsat g hg2).1 hwidth C hWF hsepC

private theorem g_le_tardosLinearLen (g : Nat) (hg : 4 ≤ g) : g ≤ tardosLinearLen g hg := by
  let hg2 : 2 ≤ g := by omega
  have hm := m_le_tardosLinearLen g hg
  have hN : g ≤ (grid4Graph g hg2).numE := by
    dsimp only [grid4Graph, grid4NumE]
    have h1 : 1 ≤ g - 1 := by omega
    have h2 : 1 ≤ g := by omega
    have h3 : g ≤ g * (g * (g * (g - 1))) :=
      Nat.le_mul_of_pos_right g (Nat.mul_pos h2 (Nat.mul_pos h2 h1))
    omega
  have hM1 : 1 ≤ 512 * (grid4Graph g hg2).numE := by omega
  have hM_le : 512 * (grid4Graph g hg2).numE ≤ (512 * (grid4Graph g hg2).numE) ^ 5 :=
    Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right hM1 (by decide))
  omega

/-- Witness structure packaging a 4D grid parameter `g ≥ 4` whose lifted-Tseitin dimension equals
`n`. -/
structure GridParamWitness (n : Nat) where
  -- Grid side length `g`.
  g : Nat
  -- Lower bound `4 ≤ g`.
  hg : 4 ≤ g
  -- Exact dimension match `tardosLinearLen g hg = n`.
  heq : tardosLinearLen g hg = n

/-- Decidable search for the least 4D grid parameter `g ∈ [4, n]` whose lifted-Tseitin dimension
equals `n`. -/
def findGridParam (n : Nat) : Option (GridParamWitness n) :=
  let rec go : (k : Nat) → Option (GridParamWitness n)
    | 0 => none
    | k + 1 =>
        match go k with
        | some p => some p
        | none =>
            if h4 : 4 ≤ k then
              if heq : tardosLinearLen k h4 = n then some ⟨k, h4, heq⟩ else none
            else none
  go (n + 1)

private theorem findGridParam_isSome_of_eq (g : Nat) (hg : 4 ≤ g) :
    (findGridParam (tardosLinearLen g hg)).isSome = true := by
  have hgo : ∀ m : Nat, g < m →
      (findGridParam.go (tardosLinearLen g hg) m).isSome = true := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
        intro hlt
        dsimp only [findGridParam.go]
        cases hprev : findGridParam.go (tardosLinearLen g hg) m with
        | some p => rfl
        | none =>
            by_cases hgm : g < m
            · have hsome := ih hgm
              rw [hprev] at hsome; cases hsome
            · have heq : g = m := by omega
              subst heq
              simp [hg]
  have hle := g_le_tardosLinearLen g hg
  exact hgo (tardosLinearLen g hg + 1) (by omega)

/-- Cast an assignment across an input-length equality `h : n₁ = n₂`. -/
def castAssign {n₁ n₂ : Nat} (h : n₁ = n₂) (z : Assignment n₁) : Assignment n₂ :=
  fun i => z ⟨i.val, h ▸ i.isLt⟩

/-- Uniformly length-indexed `BoolFamily` packaging `tardosLinearFn` at every active length
`n = tardosLinearLen g hg` and `false` elsewhere. -/
noncomputable def tardosLinearFamily : BoolFamily :=
  fun n z =>
    match findGridParam n with
    | some p => tardosLinearFn p.g p.hg (castAssign p.heq.symm z)
    | none => false

/-- `tardosLinearFamily` is a monotone `BoolFamily`. -/
theorem isMonotone_tardosLinearFamily : IsMonotoneFamily tardosLinearFamily := by
  intro n x y hle hx
  dsimp only [tardosLinearFamily] at hx ⊢
  cases h : findGridParam n with
  | none => rw [h] at hx; cases hx
  | some p =>
      rcases p with ⟨g, hg, heq⟩
      rw [h] at hx
      exact mspEvalBool_monotone (tardosLinearMSP g hg)
        (fun q hq => hle ⟨q.val, heq ▸ q.isLt⟩ hq) hx

private def castInterpCircuit {n₁ n₂ : Nat} (h : n₁ = n₂) (C : InterpCircuit n₁) :
    InterpCircuit n₂ :=
  h ▸ C

/-- `tardosLinearFamily` belongs unconditionally to `InGeneralPPoly`. -/
theorem tardosLinearFamily_in_generalPPoly : InGeneralPPoly tardosLinearFamily := by
  refine ⟨2 ^ 21, 27, fun n =>
    match findGridParam n with
    | some p => castInterpCircuit p.heq (tardosLinearCircuit p.g p.hg)
    | none => ⟨[], .const false⟩, fun n => ?_⟩
  dsimp only
  cases h : findGridParam n with
  | none =>
      refine ⟨⟨⟨rfl, fun _ hi => by cases hi⟩, fun z => by
        dsimp only [tardosLinearFamily, InterpCircuit.eval]; rw [h]; rfl⟩, Nat.zero_le _⟩
  | some p =>
      rcases p with ⟨g, hg, heq⟩
      subst heq
      have hspec := mspToGeneralCircuit_spec (tardosLinearMSP g hg)
      have hsz := tardosLinearCircuit_size_poly g hg
      have hwf : (castInterpCircuit rfl (tardosLinearCircuit g hg)).WellFormed := hspec.1
      have hsz' : (castInterpCircuit rfl (tardosLinearCircuit g hg)).size ≤
          2 ^ 21 * (tardosLinearLen g hg + 2) ^ 27 + 2 ^ 21 :=
        Nat.le_trans hsz (Nat.le_add_right _ _)
      refine ⟨⟨hwf, fun z => ?_⟩, hsz'⟩
      dsimp only [tardosLinearFamily, castInterpCircuit]
      rw [h]
      exact hspec.2.2 z

private theorem tardosLinearLen_poly_bound (g : Nat) (hg : 4 ≤ g) :
    tardosLinearLen g hg + 2 ≤ 16 ^ 113 * g ^ 164 := by
  let hg2 : 2 ≤ g := by omega
  let N := (grid4Graph g hg2).numE
  let M := 512 * N
  let m := M ^ 5
  have hN_le : N ≤ 4 * g ^ 4 := by
    dsimp only [N, grid4Graph, grid4NumE]
    have h2 := Nat.mul_le_mul_left (4 * (g * (g * g))) (Nat.sub_le g 1)
    simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc] at h2 ⊢
    exact h2
  have hM_le : M ≤ 2048 * g ^ 4 := by dsimp only [M]; omega
  have hm_le : m ≤ 2048 ^ 5 * g ^ 20 := by
    dsimp only [m]
    calc M ^ 5 ≤ (2048 * g ^ 4) ^ 5 := Nat.pow_le_pow_left hM_le 5
      _ = 2048 ^ 5 * (g ^ 4) ^ 5 := by rw [Nat.mul_pow]
      _ = 2048 ^ 5 * g ^ 20 := by rw [← Nat.pow_mul]
  have hm8_le : m ^ 8 ≤ 2048 ^ 40 * g ^ 160 := by
    calc m ^ 8 ≤ (2048 ^ 5 * g ^ 20) ^ 8 := Nat.pow_le_pow_left hm_le 8
      _ = (2048 ^ 5) ^ 8 * (g ^ 20) ^ 8 := by rw [Nat.mul_pow]
      _ = 2048 ^ 40 * g ^ 160 := by rw [← Nat.pow_mul, ← Nat.pow_mul]
  have hcnf_le : (gridTseitinCNF g hg2).length ≤ 256 * g ^ 4 := by
    have hflat : ∀ {α β : Type} (xs : List α) (f : α → List β) (B : Nat),
        (∀ x ∈ xs, (f x).length ≤ B) → (xs.flatMap f).length ≤ xs.length * B := by
      intro α β xs f B hB
      induction xs with
      | nil => simp
      | cons a as ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
          have h1 := hB a List.mem_cons_self
          have h2 := ih (fun y hy => hB y (List.mem_cons_of_mem _ hy))
          omega
    dsimp only [gridTseitinCNF, tseitinCNF]
    have h1 := hflat (List.finRange (grid4Graph g hg2).numV)
      (fun v => parityClausesAux (incEdges (grid4Graph g hg2) v) (grid4OddCharge g hg2 v)) 256
      (fun v _ => Nat.le_trans (parityClausesAux_length_le _ _)
        (Nat.pow_le_pow_right (by decide) (grid4_maxDeg_le_8 g hg2 v)))
    simpa [grid4Graph, List.length_finRange, Nat.mul_comm] using h1
  have hm1 : 1 ≤ m := Nat.pow_pos (by
    dsimp only [M, N, grid4Graph, grid4NumE]
    have h1 : 1 ≤ g - 1 := by omega
    have h2 : 1 ≤ g := by omega
    exact Nat.mul_pos (by decide)
      (Nat.mul_pos (by decide) (Nat.mul_pos h2 (Nat.mul_pos h2 (Nat.mul_pos h2 h1)))))
  have hlen := liftedInputLen_gridTseitin_le g m hg2 hm1
  have hprod : tardosLinearLen g hg ≤ (256 * 2048 ^ 40) * g ^ 164 := by
    calc tardosLinearLen g hg ≤ (gridTseitinCNF g hg2).length * m ^ 8 := hlen
      _ ≤ (256 * g ^ 4) * (2048 ^ 40 * g ^ 160) := Nat.mul_le_mul hcnf_le hm8_le
      _ = (256 * 2048 ^ 40) * (g ^ 4 * g ^ 160) := by ac_rfl
      _ = (256 * 2048 ^ 40) * g ^ 164 := by rw [← Nat.pow_add]
  have h256_le : 256 * 2048 ^ 40 ≤ 16 ^ 112 := by
    have h1 : 256 = 16 ^ 2 := by decide
    have h2 : 2048 ^ 4 = 16 ^ 11 := by decide
    have h3 : 2048 ^ 40 = (2048 ^ 4) ^ 10 := by rw [← Nat.pow_mul]
    rw [h1, h3, h2, ← Nat.pow_mul, ← Nat.pow_add]
  have hg164 : 1 ≤ g ^ 164 := Nat.pow_pos (by omega)
  have h113 : 16 ^ 112 * g ^ 164 + 2 ≤ 16 ^ 113 * g ^ 164 := by
    have hstep : 16 ^ 112 + 2 ≤ 16 ^ 113 := by
      have h1 : 16 ^ 113 = 16 * 16 ^ 112 := by
        rw [show (113 : Nat) = 112 + 1 by decide, Nat.pow_succ]; ring
      have h2 : 1 ≤ 16 ^ 112 := Nat.pow_pos (by decide : 0 < 16)
      omega
    calc 16 ^ 112 * g ^ 164 + 2 ≤ 16 ^ 112 * g ^ 164 + 2 * g ^ 164 := by omega
      _ = (16 ^ 112 + 2) * g ^ 164 := by ring
      _ ≤ 16 ^ 113 * g ^ 164 := Nat.mul_le_mul_right _ hstep
  have hprod2 : tardosLinearLen g hg ≤ 16 ^ 112 * g ^ 164 :=
    Nat.le_trans hprod (Nat.mul_le_mul_right _ h256_le)
  omega

private theorem poly_lt_two_pow_g :
    ∀ (e c : Nat), ∃ G : Nat, ∀ g : Nat, G ≤ g → c * g ^ e < 2 ^ g := by
  intro e
  induction e with
  | zero =>
      intro c
      refine ⟨c + 1, fun g hg => ?_⟩
      simp only [Nat.pow_zero, Nat.mul_one]
      exact Nat.lt_trans (by omega) Nat.lt_two_pow_self
  | succ e ih =>
      intro c
      obtain ⟨G₁, hG₁⟩ := ih (c * 3 ^ (e + 1))
      refine ⟨2 * max G₁ 1, fun g hg => ?_⟩
      let u := g / 2
      have huG : G₁ ≤ u := by dsimp only [u]; omega
      have hgu : g ≤ 3 * u := by dsimp only [u]; omega
      have h2u : 2 * u ≤ g := by dsimp only [u]; omega
      have h1 : c * g ^ (e + 1) ≤ (c * 3 ^ (e + 1)) * u ^ (e + 1) := by
        calc c * g ^ (e + 1) ≤ c * (3 * u) ^ (e + 1) :=
              Nat.mul_le_mul_left c (Nat.pow_le_pow_left hgu _)
          _ = c * (3 ^ (e + 1) * u ^ (e + 1)) := by rw [Nat.mul_pow]
          _ = (c * 3 ^ (e + 1)) * u ^ (e + 1) := (Nat.mul_assoc _ _ _).symm
      have h2 : (c * 3 ^ (e + 1)) * u ^ e < 2 ^ u := hG₁ u huG
      have h3 : u < 2 ^ u := Nat.lt_two_pow_self
      have h4 : (c * 3 ^ (e + 1)) * u ^ (e + 1) < 2 ^ u * 2 ^ u := by
        rw [Nat.pow_succ u e, ← Nat.mul_assoc]
        exact Nat.mul_lt_mul'' h2 h3
      have h5 : 2 ^ u * 2 ^ u ≤ 2 ^ g := by
        rw [← Nat.pow_add, show u + u = 2 * u by omega]
        exact Nat.pow_le_pow_right (by omega) h2u
      exact Nat.lt_of_le_of_lt h1 (Nat.lt_of_lt_of_le h4 h5)

/-- `tardosLinearFamily` does NOT belong to `InMonotoneP`. -/
theorem tardosLinearFamily_not_in_monotoneP : ¬ InMonotoneP tardosLinearFamily := by
  rintro ⟨cS, kS, C, hC⟩
  let A := 12 * (cS * (16 ^ 113) ^ kS + cS) + 4
  obtain ⟨G₀, hG₀⟩ := poly_lt_two_pow_g (164 * kS) A
  let G := max G₀ 6
  let gBig := 16 ^ 113 * G ^ 164 + 1
  have hgBig4 : 4 ≤ gBig := by
    have h1 : 1 ≤ G ^ 164 := Nat.pow_pos (by dsimp only [G]; omega)
    have h3 : 4 ≤ 16 ^ 113 :=
      Nat.le_trans (by decide : 4 ≤ 16 ^ 1) (Nat.pow_le_pow_right (by decide : 1 ≤ 16) (by decide : 1 ≤ 113))
    have h4 : 4 ≤ 16 ^ 113 * G ^ 164 := Nat.le_trans h3 (Nat.le_mul_of_pos_right _ h1)
    dsimp only [gBig]; omega
  have hsome := findGridParam_isSome_of_eq gBig hgBig4
  have hgBig_le_n : gBig ≤ tardosLinearLen gBig hgBig4 := g_le_tardosLinearLen gBig hgBig4
  generalize tardosLinearLen gBig hgBig4 = n at hsome hgBig_le_n
  cases hfp : findGridParam n with
  | none => rw [hfp] at hsome; cases hsome
  | some p =>
      rcases p with ⟨g, hg, heq⟩
      subst heq
      have hg_ge_G : G ≤ g := by
        by_contra hlt
        have hlt' : g < G := Nat.lt_of_not_ge hlt
        have h2 : tardosLinearLen g hg + 2 ≤ 16 ^ 113 * g ^ 164 := tardosLinearLen_poly_bound g hg
        have h3 : g ^ 164 ≤ G ^ 164 := Nat.pow_le_pow_left (Nat.le_of_lt hlt') 164
        have h4 : 16 ^ 113 * g ^ 164 ≤ 16 ^ 113 * G ^ 164 := Nat.mul_le_mul_left _ h3
        dsimp only [gBig] at hgBig_le_n
        omega
      have hg_ge_G0 : G₀ ≤ g := le_trans (le_max_left G₀ 6) hg_ge_G
      have hg_ge_6 : 6 ≤ g := le_trans (le_max_right G₀ 6) hg_ge_G
      obtain ⟨⟨hWF, hev⟩, hsz⟩ := hC (tardosLinearLen g hg)
      have hcomp : ∀ u : Assignment (tardosLinearLen g hg),
          (C (tardosLinearLen g hg)).eval u = tardosLinearFn g hg u := fun u => by
        rw [hev u]
        dsimp only [tardosLinearFamily]
        rw [hfp]
        rfl
      have hlb := (tardos_unconditional_mP_vs_PPoly_exp_gap g hg).2.2.2
        (C (tardosLinearLen g hg)) hWF hcomp
      have hd_ge_g : g ≤ (g ^ 3 / 9 - 1) / 3 := by
        have hg2 : 36 ≤ g * g := Nat.mul_le_mul hg_ge_6 hg_ge_6
        have hg3 : 36 * g ≤ g ^ 3 := by
          rw [show g ^ 3 = g * g * g by ring]
          exact Nat.mul_le_mul_right g hg2
        omega
      have hlogM : 1 ≤ Nat.log 2 (512 * (grid4Graph g (by omega)).numE) := by
        have hN1 : 1 ≤ (grid4Graph g (by omega)).numE := by
          dsimp only [grid4Graph, grid4NumE]
          have h1 : 1 ≤ g - 1 := by omega
          have h2 : 1 ≤ g := by omega
          exact Nat.mul_pos (by decide) (Nat.mul_pos h2 (Nat.mul_pos h2 (Nat.mul_pos h2 h1)))
        exact (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr (by omega)
      have h2g_le : 2 ^ g ≤ 2 ^ ((g ^ 3 / 9 - 1) / 3 * Nat.log 2 (512 * (grid4Graph g (by omega)).numE)) := by
        apply Nat.pow_le_pow_right (by decide)
        exact Nat.le_trans hd_ge_g (Nat.le_mul_of_pos_right _ hlogM)
      have h2g_lt : 2 ^ g < 4 * (3 * (C (tardosLinearLen g hg)).size + 1) :=
        Nat.lt_of_le_of_lt h2g_le hlb.2
      have hn_poly : (tardosLinearLen g hg + 2) ^ kS ≤ (16 ^ 113) ^ kS * g ^ (164 * kS) := by
        calc (tardosLinearLen g hg + 2) ^ kS
            ≤ (16 ^ 113 * g ^ 164) ^ kS := Nat.pow_le_pow_left (tardosLinearLen_poly_bound g hg) kS
          _ = (16 ^ 113) ^ kS * (g ^ 164) ^ kS := by rw [Nat.mul_pow]
          _ = (16 ^ 113) ^ kS * g ^ (164 * kS) := by rw [← Nat.pow_mul g 164 kS]
      have hsz_poly : 4 * (3 * (C (tardosLinearLen g hg)).size + 1) ≤ A * g ^ (164 * kS) := by
        have hgpow : 1 ≤ g ^ (164 * kS) := Nat.pow_pos (by omega)
        have h1 : (C (tardosLinearLen g hg)).size ≤ cS * ((16 ^ 113) ^ kS * g ^ (164 * kS)) + cS :=
          Nat.le_trans hsz (Nat.add_le_add_right (Nat.mul_le_mul_left cS hn_poly) cS)
        have h2 : cS * ((16 ^ 113) ^ kS * g ^ (164 * kS)) + cS ≤
            (cS * (16 ^ 113) ^ kS + cS) * g ^ (164 * kS) := by
          have : cS ≤ cS * g ^ (164 * kS) := Nat.le_mul_of_pos_right cS hgpow
          have hmul : cS * ((16 ^ 113) ^ kS * g ^ (164 * kS)) =
              cS * (16 ^ 113) ^ kS * g ^ (164 * kS) := (Nat.mul_assoc _ _ _).symm
          rw [hmul, Nat.add_mul]
          omega
        have h3 : 4 * (3 * (C (tardosLinearLen g hg)).size + 1) ≤
            12 * ((cS * (16 ^ 113) ^ kS + cS) * g ^ (164 * kS)) + 4 * g ^ (164 * kS) := by
          have : 4 ≤ 4 * g ^ (164 * kS) := Nat.le_mul_of_pos_right 4 hgpow
          omega
        have h4 : 12 * ((cS * (16 ^ 113) ^ kS + cS) * g ^ (164 * kS)) + 4 * g ^ (164 * kS) =
            A * g ^ (164 * kS) := by dsimp only [A]; ring
        exact h4 ▸ h3
      have hcontra := hG₀ g hg_ge_G0
      omega

/-- **Unconditional Strict Inclusion `mP ⊊ P/poly` (`mP_strict_subset_generalPPoly`):**
Every `InMonotoneP` family lies in `InGeneralPPoly`, yet the explicit monotone family
`tardosLinearFamily` belongs to `InGeneralPPoly \ InMonotoneP`. -/
theorem mP_strict_subset_generalPPoly :
    (∀ F : BoolFamily, InMonotoneP F → InGeneralPPoly F) ∧
    ∃ F : BoolFamily, IsMonotoneFamily F ∧ InGeneralPPoly F ∧ ¬ InMonotoneP F :=
  ⟨fun _ h => monotoneP_subset_generalPPoly h,
   ⟨tardosLinearFamily, isMonotone_tardosLinearFamily,
    tardosLinearFamily_in_generalPPoly, tardosLinearFamily_not_in_monotoneP⟩⟩

end UnconditionalExponentialGap

section TardosLovaszThetaBridge

/-! ## Section 4: Tardos's Original (1988) Lovász-Theta Separation & Explicit Ellipsoid-SDP Interface -/

/-- **Unconditional `MonotoneSDPCircuit` (`O(n²)`) vs. `MonotoneCircuit` (`2^{Ω((n/log² n)^{1/6})}`)
Gap on `tardosFn` (`tardos_msdp_vs_monotoneCircuit_exp_gap`):**
For every `t ≥ 2` and `n ≥ abVertexThreshold t = 512 * t^6 * (Nat.log 2 t + 2)^2`,
`tardosFn n (t^2 + 1)` is monotone, decided identically on all graphs by the quadratic-size
monotone SDP circuit `lovaszThetaMSDPQ n ((t^2 + 1 : ℚ) - 1/2)` of size `≤ 3 n² + 4 n + 4`, yet
requires exponential monotone circuit size `≥ 2 ^ t`. -/
theorem tardos_msdp_vs_monotoneCircuit_exp_gap {t n : Nat}
    (ht : 2 ≤ t) (hn : abVertexThreshold t ≤ n) :
    (∀ z₁ z₂ : Assignment (n * n), (∀ e, z₁ e = true → z₂ e = true) →
      tardosFn n (t ^ 2 + 1) z₁ = true → tardosFn n (t ^ 2 + 1) z₂ = true) ∧
    (lovaszThetaMSDPQ n (((t ^ 2 + 1 : Nat) : ℚ) - 1 / 2)).size ≤ 3 * n * n + 4 * n + 4 ∧
    (∀ z : Assignment (n * n),
      tardosFn n (t ^ 2 + 1) z = true ↔
        (lovaszThetaMSDPQ n (((t ^ 2 + 1 : Nat) : ℚ) - 1 / 2)).Accepts z) ∧
    (∀ C : MonotoneCircuit (n * n),
      (∀ z, C.eval z = tardosFn n (t ^ 2 + 1) z) → 2 ^ t ≤ C.size) :=
  ⟨fun _ _ hle h => tardosFn_monotone n (t ^ 2 + 1) hle h,
   lovaszThetaMSDPQ_size_le n (((t ^ 2 + 1 : Nat) : ℚ) - 1 / 2),
   fun z => tardosFn_eq_true_iff_msdp n (t ^ 2 + 1) z,
   fun _ hC => tardosFn_monotone_circuit_exp_lb ht hn hC⟩

/-- **Explicit Ellipsoid / SDP Polynomial-Size Circuit Interface (`PolyTimeLovaszThetaApprox`):**
Captures the Grötschel–Lovász–Schrijver (1981) polynomial-time ellipsoid-method approximation
component of Tardos (1988) as a transparent, inspectable interface:
- `approx n : Assignment (n * n) → ℚ` approximates `lovaszThetaVal n` within `± 1 / (8 (n² + 1))`
  (`IsLovaszThetaApprox n (approx n)`);
- `thresholdCircuit n k : InterpCircuit (n * n)` is a well-formed polynomial-size general Boolean
  circuit (`size ≤ cPoly * (n² + 2) ^ degPoly + cPoly` for `k ≤ n`) deciding Tardos's perturbed
  threshold `tardosApproxFn n k (approx n)`. -/
structure PolyTimeLovaszThetaApprox where
  -- Leading polynomial coefficient for the general Boolean circuit size bound.
  cPoly : Nat
  -- Polynomial degree exponent for the general Boolean circuit size bound.
  degPoly : Nat
  -- Rational-valued Lovász `ϑ(Ḡ)` approximation oracle (not required to be monotone).
  approx : (n : Nat) → Assignment (n * n) → ℚ
  -- Additive accuracy certificate `± 1 / (8 (n² + 1))` against `lovaszThetaVal`.
  approx_spec : ∀ n : Nat, IsLovaszThetaApprox n (approx n)
  -- Non-monotone Boolean circuit deciding the perturbed threshold `tardosApproxFn n k (approx n)`.
  thresholdCircuit : (n k : Nat) → InterpCircuit (n * n)
  -- Acyclicity well-formedness of `thresholdCircuit n k`.
  thresholdCircuit_wf : ∀ n k : Nat, (thresholdCircuit n k).WellFormed
  -- Polynomial size bound for all `k ≤ n`.
  thresholdCircuit_size : ∀ n k : Nat, k ≤ n →
    (thresholdCircuit n k).size ≤ cPoly * (n * n + 2) ^ degPoly + cPoly
  -- Exact semantic agreement with `tardosApproxFn n k (approx n)`.
  thresholdCircuit_eval : ∀ n k : Nat, ∀ z : Assignment (n * n),
    (thresholdCircuit n k).eval z = tardosApproxFn n k (approx n) z

/-- Decidable search for the unique `t ≥ 2` with `abVertexThreshold t * abVertexThreshold t = m`,
if any exists. -/
def findABParam (m : Nat) : Option { t : Nat // 2 ≤ t ∧ abVertexThreshold t * abVertexThreshold t = m } :=
  let rec go : (r : Nat) → Option { t : Nat // 2 ≤ t ∧ abVertexThreshold t * abVertexThreshold t = m }
    | 0 => none
    | r + 1 =>
        match go r with
        | some p => some p
        | none =>
            if h2 : 2 ≤ r then
              if heq : abVertexThreshold r * abVertexThreshold r = m then some ⟨r, h2, heq⟩ else none
            else none
  go (m + 1)

private theorem t_le_abVertexThreshold_sq {t : Nat} (ht : 2 ≤ t) :
    t ≤ abVertexThreshold t * abVertexThreshold t := by
  have h1 : t ≤ abVertexThreshold t := by
    dsimp only [abVertexThreshold]
    have h6 : t ≤ t ^ 6 := Nat.le_trans (by rw [Nat.pow_one]) (Nat.pow_le_pow_right (by omega) (by decide))
    have h2 : 1 ≤ (Nat.log 2 t + 2) ^ 2 := Nat.pow_pos (by omega)
    have h3 : t ≤ 512 * t ^ 6 := by omega
    exact Nat.le_trans h3 (Nat.le_mul_of_pos_right _ h2)
  have hpos : 1 ≤ abVertexThreshold t := by omega
  exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hpos)

private theorem findABParam_isSome_of_eq {t : Nat} (ht : 2 ≤ t) :
    (findABParam (abVertexThreshold t * abVertexThreshold t)).isSome = true := by
  have hgo : ∀ r : Nat, t < r →
      (findABParam.go (abVertexThreshold t * abVertexThreshold t) r).isSome = true := by
    intro r
    induction r with
    | zero => intro h; omega
    | succ r ih =>
        intro hlt
        dsimp only [findABParam.go]
        cases hprev : findABParam.go (abVertexThreshold t * abVertexThreshold t) r with
        | some p => rfl
        | none =>
            by_cases htr : t < r
            · have hsome := ih htr; rw [hprev] at hsome; cases hsome
            · have heq : t = r := by omega
              subst heq; simp [ht]
  exact hgo (abVertexThreshold t * abVertexThreshold t + 1) (by have := t_le_abVertexThreshold_sq ht; omega)

/-- Length-indexed `BoolFamily` induced by a `PolyTimeLovaszThetaApprox` oracle `E`. -/
def tardosApproxFamily (E : PolyTimeLovaszThetaApprox) : BoolFamily :=
  fun m z =>
    match findABParam m with
    | some ⟨t, _, heq⟩ =>
        tardosApproxFn (abVertexThreshold t) (t ^ 2 + 1) (E.approx (abVertexThreshold t))
          (castAssign heq.symm z)
    | none => false

/-- **Tardos's Original (1988) Lovász-Theta Separation (`tardos_theta_gap_of_sdp_poly`):**
1. **Unconditional core:** `tardosFn n (t^2 + 1)` is monotone, separates `(t^2 + 1)`-cliques from
   `t^2`-colorable graphs, and requires exponential monotone circuit size `≥ 2 ^ t` at every
   `n ≥ abVertexThreshold t = 512 * t^6 * (Nat.log 2 t + 2)^2`.
2. **Conditional on explicit ellipsoid-SDP circuit interface `E : PolyTimeLovaszThetaApprox`:**
   for every `t ≥ 2` and `n ≥ abVertexThreshold t`, `tardosApproxFn n (t^2 + 1) (E.approx n)` is
   strictly monotone, computed by a well-formed polynomial-size general Boolean circuit of size
   `≤ E.cPoly * (n² + 2) ^ E.degPoly + E.cPoly`, and requires monotone circuit size `≥ 2 ^ t`;
   furthermore, `tardosApproxFamily E` witnesses `IsMonotoneFamily ∧ InGeneralPPoly ∧ ¬ InMonotoneP`. -/
theorem tardos_theta_gap_of_sdp_poly (E : PolyTimeLovaszThetaApprox) :
    (∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      let f := tardosApproxFn n (t ^ 2 + 1) (E.approx n)
      (∀ z₁ z₂, (∀ e, z₁ e = true → z₂ e = true) → f z₁ = true → f z₂ = true) ∧
      SeparatesCliqueSColoringFn n (t ^ 2 + 1) (t ^ 2) f ∧
      (ComputesGeneralFn (E.thresholdCircuit n (t ^ 2 + 1)) f ∧
        (E.thresholdCircuit n (t ^ 2 + 1)).size ≤ E.cPoly * (n * n + 2) ^ E.degPoly + E.cPoly) ∧
      (∀ C : MonotoneCircuit (n * n), (∀ z, C.eval z = f z) → 2 ^ t ≤ C.size)) ∧
    (IsMonotoneFamily (tardosApproxFamily E) ∧
     InGeneralPPoly (tardosApproxFamily E) ∧
     ¬ InMonotoneP (tardosApproxFamily E)) := by
  have hk_le_n : ∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n → t ^ 2 + 1 ≤ n := by
    intro t n ht hn
    have h1 : 1 ≤ t ^ 2 := Nat.pow_pos (by omega)
    have h2 : t ^ 2 ≤ t ^ 6 := Nat.pow_le_pow_right (by omega) (by decide)
    have h3 : 1 ≤ (Nat.log 2 t + 2) ^ 2 := Nat.pow_pos (by omega)
    have h4 : t ^ 2 + 1 ≤ 512 * t ^ 6 := by omega
    have h5 : 512 * t ^ 6 ≤ abVertexThreshold t := Nat.le_mul_of_pos_right _ h3
    omega
  refine ⟨fun {t n} ht hn => ?_, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ hle h => tardosApproxFn_monotone (E.approx_spec n) hle h, ?_,
      ⟨⟨E.thresholdCircuit_wf n (t ^ 2 + 1), E.thresholdCircuit_eval n (t ^ 2 + 1)⟩,
        E.thresholdCircuit_size n (t ^ 2 + 1) (hk_le_n ht hn)⟩,
      fun _ hC => tardosApproxFn_monotone_circuit_exp_lb ht hn (E.approx_spec n) hC⟩
    have h := tardosApproxFn_separates_clique_coloring (n := n) (k := t ^ 2 + 1) (by omega)
      (E.approx_spec n)
    rwa [Nat.add_sub_cancel] at h
  · intro m x y hle hx
    dsimp only [tardosApproxFamily] at hx ⊢
    cases h : findABParam m with
    | none => rw [h] at hx; cases hx
    | some p =>
        rcases p with ⟨t, _, heq⟩
        rw [h] at hx
        exact tardosApproxFn_monotone (E.approx_spec (abVertexThreshold t))
          (fun e he => hle ⟨e.val, heq ▸ e.isLt⟩ he) hx
  · refine ⟨E.cPoly, E.degPoly, fun m =>
      match findABParam m with
      | some ⟨t, _, heq⟩ =>
          castInterpCircuit heq (E.thresholdCircuit (abVertexThreshold t) (t ^ 2 + 1))
      | none => ⟨[], .const false⟩, fun m => ?_⟩
    dsimp only
    cases h : findABParam m with
    | none =>
        refine ⟨⟨⟨rfl, fun _ hi => by cases hi⟩, fun z => by
          dsimp only [tardosApproxFamily, InterpCircuit.eval]; rw [h]; rfl⟩, Nat.zero_le _⟩
    | some p =>
        rcases p with ⟨t, ht, heq⟩
        subst heq
        refine ⟨⟨E.thresholdCircuit_wf _ _, fun z => ?_⟩,
          E.thresholdCircuit_size _ _ (hk_le_n ht (Nat.le_refl _))⟩
        dsimp only [tardosApproxFamily, castInterpCircuit]
        rw [h]
        exact E.thresholdCircuit_eval _ _ z
  · rintro ⟨cS, kS, C, hC⟩
    obtain ⟨tBig, htBig, hsup⟩ := alon_boppana_superpoly_clique_coloring_lb (2 * cS + 1) kS
    have hstrict_ab : ∀ {a b : Nat}, a < b → abVertexThreshold a < abVertexThreshold b := by
      intro a b hab
      dsimp only [abVertexThreshold]
      have hpow : a ^ 6 < b ^ 6 := Nat.pow_lt_pow_left hab (by decide)
      have hlog : Nat.log 2 a + 2 ≤ Nat.log 2 b + 2 :=
        Nat.add_le_add_right (Nat.log_mono_right (Nat.le_of_lt hab)) 2
      have hsq : (Nat.log 2 a + 2) ^ 2 ≤ (Nat.log 2 b + 2) ^ 2 := Nat.pow_le_pow_left hlog 2
      have hsq_pos : 0 < (Nat.log 2 b + 2) ^ 2 := Nat.pow_pos (by omega)
      calc 512 * a ^ 6 * (Nat.log 2 a + 2) ^ 2
          ≤ 512 * a ^ 6 * (Nat.log 2 b + 2) ^ 2 := Nat.mul_le_mul_left _ hsq
        _ < 512 * b ^ 6 * (Nat.log 2 b + 2) ^ 2 :=
          Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hpow (by decide)) hsq_pos
    let m := abVertexThreshold tBig * abVertexThreshold tBig
    have hsome := findABParam_isSome_of_eq htBig
    cases hfp : findABParam m with
    | none => rw [hfp] at hsome; cases hsome
    | some p =>
        rcases p with ⟨t', ht', heq⟩
        have hteq : t' = tBig := by
          rcases lt_trichotomy t' tBig with hlt | rfl | hgt
          · have h1 := hstrict_ab hlt
            have h2 := Nat.mul_lt_mul'' h1 h1
            dsimp only [m] at heq; omega
          · rfl
          · have h1 := hstrict_ab hgt
            have h2 := Nat.mul_lt_mul'' h1 h1
            dsimp only [m] at heq; omega
        subst hteq
        obtain ⟨⟨_, hev⟩, hsz⟩ := hC m
        have hsep : SeparatesCliqueSColoring (abVertexThreshold t') (t' ^ 2 + 1) (t' ^ 2) (C m) := by
          have hfn := tardosApproxFn_separates_clique_coloring (n := abVertexThreshold t')
            (k := t' ^ 2 + 1) (by omega) (E.approx_spec (abVertexThreshold t'))
          rw [Nat.add_sub_cancel] at hfn
          refine ⟨fun S hS => ?_, fun col => ?_⟩
          · rw [hev]; dsimp only [tardosApproxFamily]; rw [hfp]
            exact hfn.1 _ (hasClique_cliqueAssign hS)
          · rw [hev]; dsimp only [tardosApproxFamily]; rw [hfp]
            exact hfn.2 _ (isColorable_coloringAssign col)
        have hbig := hsup (C m) hsep
        have hpow_pos : 1 ≤ (m + 2) ^ kS := Nat.pow_pos (by omega)
        have hbound : cS * (m + 2) ^ kS + cS ≤ (2 * cS + 1) * (m + 2) ^ kS := by
          have : cS ≤ cS * (m + 2) ^ kS := Nat.le_mul_of_pos_right cS hpow_pos
          have : (2 * cS + 1) * (m + 2) ^ kS = cS * (m + 2) ^ kS + cS * (m + 2) ^ kS + (m + 2) ^ kS := by
            ring
          omega
        dsimp only [m] at hsz hbound hbig
        omega

/-- **Headline Monotone-vs.-Non-Monotone Exponential Gap Theorem
(`tardos_exponential_monotone_vs_nonmonotone_gap`):**
Combines all three complementary separations in one statement:
1. **Unconditional `mP ⊊ P/poly` with explicit exponential separation** via `tardosLinearFn`
   (`mSP_{𝔽₂}` compiled to `InterpCircuit` via Gaussian elimination): `O(n^27)` general circuits
   vs. `2^{Ω(g^3 log g)}` (`2^{Ω(n^{3/164})}`) monotone circuits;
2. **Unconditional `MonotoneSDPCircuit` (`O(n²)`) vs. `MonotoneCircuit` (`2^{Ω((n/log² n)^{1/6})}`)
   gap** on Tardos's explicit Lovász-theta function `tardosFn`;
3. **Tardos's original (1988) ellipsoid-SDP separation** (`PolyTimeLovaszThetaApprox` ⇒
   `tardosApproxFamily E ∈ P/poly \ mP` with explicit `2^t` monotone circuit lower bound). -/
theorem tardos_exponential_monotone_vs_nonmonotone_gap :
    -- (1) Unconditional `mP ⊊ P/poly` with explicit exponential separation (`tardosLinearFn`)
    ((∀ F : BoolFamily, InMonotoneP F → InGeneralPPoly F) ∧
     (IsMonotoneFamily tardosLinearFamily ∧
      InGeneralPPoly tardosLinearFamily ∧
      ¬ InMonotoneP tardosLinearFamily) ∧
     (∀ (g : Nat) (hg : 4 ≤ g),
        let hg2 : 2 ≤ g := by omega
        let M := 512 * (grid4Graph g hg2).numE
        let d := (g ^ 3 / 9 - 1) / 3
        let n := tardosLinearLen g hg
        ComputesGeneralFn (tardosLinearCircuit g hg) (tardosLinearFn g hg) ∧
        (tardosLinearCircuit g hg).size ≤ 2 ^ 21 * (n + 2) ^ 27 ∧
        ∀ C : MonotoneCircuit n, C.WellFormed → (∀ u, C.eval u = tardosLinearFn g hg u) →
          2 ^ (d * Nat.log 2 M) < 4 * (3 * C.size + 1))) ∧
    -- (2) Unconditional `O(n²)` `MonotoneSDPCircuit` vs. `2^{Ω((n/log² n)^{1/6})}` `MonotoneCircuit`
    --     on Tardos's Lovász-theta function `tardosFn`
    (∀ {t n : Nat}, 2 ≤ t → abVertexThreshold t ≤ n →
      (lovaszThetaMSDPQ n (((t ^ 2 + 1 : Nat) : ℚ) - 1 / 2)).size ≤ 3 * n * n + 4 * n + 4 ∧
      (∀ z, tardosFn n (t ^ 2 + 1) z = true ↔
        (lovaszThetaMSDPQ n (((t ^ 2 + 1 : Nat) : ℚ) - 1 / 2)).Accepts z) ∧
      (∀ C : MonotoneCircuit (n * n),
        (∀ z, C.eval z = tardosFn n (t ^ 2 + 1) z) → 2 ^ t ≤ C.size)) ∧
    -- (3) Conditional Tardos (1988) ellipsoid-SDP bridge (`PolyTimeLovaszThetaApprox`)
    (∀ E : PolyTimeLovaszThetaApprox,
      IsMonotoneFamily (tardosApproxFamily E) ∧
      InGeneralPPoly (tardosApproxFamily E) ∧
      ¬ InMonotoneP (tardosApproxFamily E)) :=
  ⟨⟨fun _ h => monotoneP_subset_generalPPoly h,
    ⟨isMonotone_tardosLinearFamily, tardosLinearFamily_in_generalPPoly,
      tardosLinearFamily_not_in_monotoneP⟩,
    fun g hg => by
      have h := tardos_unconditional_mP_vs_PPoly_exp_gap g hg
      exact ⟨h.2.2.1.1, h.2.2.1.2, fun C hWF hcomp => (h.2.2.2 C hWF hcomp).2⟩⟩,
   fun ht hn => by
     have h := tardos_msdp_vs_monotoneCircuit_exp_gap ht hn
     exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩,
   fun E => (tardos_theta_gap_of_sdp_poly E).2⟩

end TardosLovaszThetaBridge

end PNP.TardosNonMonotonePolyCircuitAndGap


