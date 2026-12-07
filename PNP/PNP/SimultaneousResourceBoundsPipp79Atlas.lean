/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Pipp79NCSCSimultaneousTheorem
import PNP.ObliviousTMCircuitPF79Atlas
import PNP.PippengerFischerTLogTCircuitTheorem
import PNP.BasisFormulaBalancing
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Simultaneous Resource Bounds Atlas (Pippenger 1979, Part IV)

This module bridges the formalization of Nicholas Pippenger, *On simultaneous resource bounds*,
20th Annual Symposium on Foundations of Computer Science (FOCS 1979), pp. 307–311,
`doi:10.1109/sfcs.1979.29`, to six live modules of the `PNP` complexity-theory repository:

1. **Section 1 (`PNP.ObliviousTMCircuitPF79Atlas` & `PNP.PippengerFischerTLogTCircuitTheorem`):**
   Compiles every well-formed `LayeredCircuit` into an oblivious cell program (`layersProg`) and
   thence via `compileOCP` and `purifyC` into an oracle-free `PNP.OracleCircuit.Circuit`, proving
   `inPCircuit_subset_inPPoly`, `pipp79_NC_subset_inPPoly`, `pipp79_sizeWidth_subset_inPPoly`, and
   `pipp79_and_pf79_oblivious_circuit_bridge`.
2. **Section 2 (`PNP.BasisFormulaBalancing`):**
   Compiles any binary propositional formula `BForm` directly into a `LayeredCircuit` of exact
   depth `φ.bDepth + 1` and width `≤ φ.bSize` (`bFormToLayered`). Composing with
   `dyadicToBForm` (`dyadicToBForm_bounds`, `bEval_dyadicToBForm`) proves
   `basisFormula_family_in_NC1`: every polynomial-size family of formulas over an arbitrary finite
   Boolean connective basis `B` lies in `NC¹` (and hence in `L_oblivious/poly` and
   `REV_TIME_oblivious_adv(polylog, poly)`).
3. **Section 3 (`PNP.SATTimeSpaceTradeoff`):**
   Contrasts Pippenger's positive simultaneous characterization
   `SIZE_WIDTH(poly, polylog) ↔ SC_oblivious/poly` against Fortnow–Lipton–Williams time–space
   indirect diagonalization for `SAT` (`one_round_c_squared_lt_two`, `two_round_c_cubed_lt_two`,
   `indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`).
4. **Section 4 (`PNP.SelfReduciblePSPACE` & `PNP.GrandBarrierSynthesis`):**
   Places Pippenger's simultaneous `NC` / `SC` / `L` / `REV_TIME` / `SIZE_WIDTH` hierarchy and the
   `PARITY` simultaneous depth–width sharpness witness alongside `no_uniform_qbf_collapsing_solver`,
   `seven_way_not_inP_satWord_equivalence`, and `four_barrier_and_escape_route_synthesis` in
   `pipp79_simultaneous_resource_grand_atlas`.
5. **Section 5 (Honest Scope & Open Questions):**
   Records the distinction between uniform (`InL`, `InSC`, `InRevTimePolyLogPoly_uniform`) and
   advice-indexed (`InL_oblivious_adv`, `InSC_oblivious_adv`, `InRevTimePolyLogPoly_adv`,
   `InNC`, `InSizeWidthPolyPolyLog`) classes, and notes that `NC ⊊ P`, `SC ⊊ P`, and the
   incomparability of `NC` and `SC` remain major open problems.
-/

namespace PNP.Pipp79.Atlas

open PNP.OracleCircuit
open PNP.PippengerFischerObliviousTMCore
open PNP.PippengerFischerBlockShiftSimulation (PInstr pfInit PAddr)
open PNP.PippengerFischerTLogTCircuitTheorem
open PNP.ObliviousTMCircuitPF79Atlas
open PNP.ConstructiveKarpLipton (InPPoly evalPure emptyOracle)
open PNP.FregeTreeAndDepth
open PNP.GeneralFregeRobustness
open PNP.BasisFormulaBalancing
open PNP.SATTimeSpaceTradeoff (TimeSpaceSystem SATInDTIMESpace barrierModel
  one_round_c_squared_lt_two two_round_c_cubed_lt_two indirect_diag_ceiling_barrier
  indirect_diag_barrier_model)
open PNP.OracleTapeMachine (evalCode)
open PNP.SelfReduciblePSPACE (QBFCollapsingOracle OracleQBF
  no_uniform_qbf_collapsing_solver)
open PNP.GrandBarrierSynthesis (seven_way_not_inP_satWord_equivalence
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.Pipp79
open PNP.Pipp79.LayeredCircuit

/-! ## Section 1: Bridge to Pippenger–Fischer (1979) Oblivious Programs and `P/poly` -/

/-- Memory addresses for executing a `LayeredCircuit` as an oblivious cell program: input bits
`inp i` and layer-indexed wires `wire d w`. -/
inductive LAddr where
  -- Input bit `i`.
  | inp (i : ℕ)
  -- Wire `w` at layer `d` (`d = 0` holds the initial all-`false` vector).
  | wire (d w : ℕ)
  deriving DecidableEq

/-- Initial memory specification for `LAddr` at input length `n`. -/
def lInit (n : ℕ) : LAddr → InitVal Bool
  | .inp i => if i < n then .bit i id else .const false
  | .wire _ _ => .const false

private theorem lInit_valid (n : ℕ) (a : LAddr) : (lInit n a).Valid n := by
  cases a with
  | inp i => dsimp only [lInit]; split_ifs with h <;> simp [InitVal.Valid, h]
  | wire _ _ => trivial

/-- Compile a single `LayerGate` at layer `d` (writing into layer `d + 1`, wire `w`) into a
fan-in-2 oblivious cell instruction. -/
def layerGateInstr (d w : ℕ) : LayerGate → Instr LAddr Bool 2
  | .const b => ⟨.wire (d + 1) w, fun _ => .wire 0 0, fun _ => b⟩
  | .input idx => ⟨.wire (d + 1) w, fun _ => .inp idx, fun v => v 0⟩
  | .gate op a b =>
      ⟨.wire (d + 1) w, fun i => if i.val = 0 then .wire d a else .wire d b,
        fun v => op.eval (v 0) (v 1)⟩

/-- Compile one layer `l` at depth index `d` into `l.length` oblivious cell instructions. -/
def layerProg (d : ℕ) (l : List LayerGate) : List (Instr LAddr Bool 2) :=
  (List.range l.length).map (fun w => layerGateInstr d w (l.getD w (.const false)))

/-- Compile a list of layers starting at depth index `d` into an oblivious cell program. -/
def layersProg : ℕ → List (List LayerGate) → List (Instr LAddr Bool 2)
  | _, [] => []
  | d, l :: rest => layerProg d l ++ layersProg (d + 1) rest

/-- Compile a `LayeredCircuit` into an oracle-free `PNP.OracleCircuit.Circuit` via the
Pippenger–Fischer oblivious cell compiler `compileOCP` and purification `purifyC`. -/
noncomputable def layeredToOracleCircuit (C : LayeredCircuit) : OracleCircuit.Circuit :=
  purifyC (compileOCP C.varCount (lInit C.varCount) (layersProg 0 C.layers)
    (.wire C.depth C.outputWire) id)

private theorem runProg_layerProg (z : Word) (n d : ℕ) (_hz : z.length = n) (l : List LayerGate)
    (hvl : ∀ g ∈ l, g.Valid n l.length) (prev : List Bool) (m : LAddr → Bool)
    (hin : ∀ i, m (.inp i) = if i < n then lookup z i else false)
    (hprev : ∀ u < l.length, m (.wire d u) = lookup prev u) :
    let m' := runProg (layerProg d l) m
    (∀ i, m' (.inp i) = if i < n then lookup z i else false) ∧
    (∀ u < l.length, m' (.wire (d + 1) u) = lookup (evalLayer z prev l) u) := by
  have haux : ∀ k ≤ l.length,
      let mk := runProg ((List.range k).map (fun w => layerGateInstr d w (l.getD w (.const false)))) m
      (∀ i, mk (.inp i) = if i < n then lookup z i else false) ∧
      (∀ u < l.length, mk (.wire d u) = lookup prev u) ∧
      (∀ u < k, mk (.wire (d + 1) u) = lookup (evalLayer z prev l) u) := by
    intro k; induction k with
    | zero => intro _; exact ⟨hin, hprev, fun _ hu => by omega⟩
    | succ k ih =>
        intro hk
        obtain ⟨hi1, hp1, hcur1⟩ := ih (by omega)
        set mk := runProg
          ((List.range k).map (fun w => layerGateInstr d w (l.getD w (.const false)))) m
        rw [List.range_succ, List.map_append, List.map_singleton, runProg_append, runProg_cons,
          runProg_nil]
        set g := l.getD k (.const false)
        have hkl : k < l.length := by omega
        have hg_eq : g = l[k] := List.getD_eq_getElem l _ hkl
        have hgv : g.Valid n l.length := hg_eq ▸ hvl l[k] (List.getElem_mem hkl)
        have hdst : (layerGateInstr d k g).dst = .wire (d + 1) k := by cases g <;> rfl
        have hval : (layerGateInstr d k g).val mk = g.eval z prev := by
          cases hg : g with
          | const b => rfl
          | input idx =>
              rw [hg] at hgv
              simp only [LayerGate.Valid] at hgv
              simp [layerGateInstr, Instr.val, hi1, hgv, LayerGate.eval]
          | gate op a b =>
              rw [hg] at hgv
              simp only [LayerGate.Valid] at hgv
              simp [layerGateInstr, Instr.val, hp1 a hgv.1, hp1 b hgv.2, LayerGate.eval]
        refine ⟨fun i => ?_, fun u hu => ?_, fun u hu => ?_⟩
        · simp only [Instr.exec, hdst]
          rw [Function.update_of_ne (by simp)]
          exact hi1 i
        · simp only [Instr.exec, hdst]
          rw [Function.update_of_ne (by simp)]
          exact hp1 u hu
        · simp only [Instr.exec, hdst]
          by_cases huk : u = k
          · subst huk
            rw [Function.update_self, hval, lookup_evalLayer z prev l u hkl, hg_eq]
          · rw [Function.update_of_ne (by simp [huk])]
            exact hcur1 u (by omega)
  obtain ⟨h1, _, h3⟩ := haux l.length le_rfl
  exact ⟨h1, h3⟩

private theorem runProg_layersProg (z : Word) (n W : ℕ) (hz : z.length = n) :
    ∀ (d : ℕ) (ls : List (List LayerGate)) (prev : List Bool) (m : LAddr → Bool),
      LayerValid n W ls →
      (∀ i, m (.inp i) = if i < n then lookup z i else false) →
      (∀ u < W, m (.wire d u) = lookup prev u) →
      ∀ u < W, runProg (layersProg d ls) m (.wire (d + ls.length) u) =
        lookup (evalLayers z ls prev) u
  | d, [], prev, m, _, _, hprev, u, hu => by simpa [layersProg, evalLayers] using hprev u hu
  | d, l :: rest, prev, m, hvl, hin, hprev, u, hu => by
      obtain ⟨hlen, hvg⟩ := hvl l (List.mem_cons_self ..)
      simp only [layersProg, runProg_append, evalLayers, List.length_cons]
      obtain ⟨hi1, hcur1⟩ := runProg_layerProg z n d hz l (by simpa [hlen] using hvg) prev m hin
        (by simpa [hlen] using hprev)
      have hidx : d + (rest.length + 1) = (d + 1) + rest.length := by omega
      rw [hidx]
      exact runProg_layersProg z n W hz (d + 1) rest (evalLayer z prev l) _
        (fun l' hl' => hvl l' (List.mem_cons_of_mem _ hl')) hi1 (by simpa [hlen] using hcur1) u hu

private theorem layersProg_length (W : ℕ) :
    ∀ (d : ℕ) (ls : List (List LayerGate)),
      (∀ l ∈ ls, l.length = W) → (layersProg d ls).length = ls.length * W
  | _, [], _ => by simp [layersProg]
  | d, l :: rest, hlen => by
      have hl : l.length = W := hlen l (List.mem_cons_self ..)
      have hr := layersProg_length W (d + 1) rest (fun l' hl' => hlen l' (List.mem_cons_of_mem _ hl'))
      simp only [layersProg, List.length_append, layerProg, List.length_map, List.length_range, hl,
        hr, List.length_cons]
      ring

/-- **Exact specification of `layeredToOracleCircuit`:** Every well-formed `LayeredCircuit`
compiles into a well-formed, oracle-free `PNP.OracleCircuit.Circuit` of gate count
`≤ ocpConst 2 2 * (C.size + 1)` computing the same Boolean function. -/
theorem layeredToOracleCircuit_spec (C : LayeredCircuit) (hC : C.WellFormed) :
    let C' := layeredToOracleCircuit C
    C'.WellFormed ∧ C'.varCount = C.varCount ∧
    (∀ g ∈ C'.gates, ∀ l, g ≠ .oracle l) ∧
    C'.gates.length ≤ ocpConst 2 2 * (C.size + 1) ∧
    ∀ z : Word, z.length = C.varCount → evalPure C' z = C.eval z := by
  have hspec := compileOCP_spec C.varCount (lInit C.varCount) (lInit_valid C.varCount)
    (layersProg 0 C.layers) (.wire C.depth C.outputWire) id
  have hlen : (layersProg 0 C.layers).length = C.size := by
    simpa [LayeredCircuit.size, LayeredCircuit.depth] using
      layersProg_length C.width 0 C.layers (fun l hl => (hC.2.2 l hl).1)
  refine ⟨purifyC_wellFormed _ hspec.1, by simpa [layeredToOracleCircuit, purifyC] using hspec.2.1,
    purifyC_pure _, ?_, fun z hz => ?_⟩
  · have hsz := hspec.2.2.1
    rw [hlen] at hsz
    simpa [layeredToOracleCircuit, purifyC, Fintype.card_bool] using hsz
  · rw [layeredToOracleCircuit, evalPure_purifyC]
    unfold evalPure
    rw [hspec.2.2.2 emptyOracle z]
    have hrun := runProg_layersProg z C.varCount C.width hz 0 C.layers
      (List.replicate C.width false) (initMem (lInit C.varCount) z) hC.2.2
      (fun i => by dsimp only [initMem, lInit]; split_ifs <;> rfl)
      (fun u hu => by simp [initMem, lInit, InitVal.eval, lookup, hu])
      C.outputWire hC.2.1
    simpa [LayeredCircuit.depth, LayeredCircuit.eval] using hrun

/-- **`P_circuit ⊆ P/poly`:** Every language decided by polynomial-size layered Boolean circuits
lies in `PNP.ConstructiveKarpLipton.InPPoly` (measured in exact encoded circuit bit-length). -/
theorem inPCircuit_subset_inPPoly {L : Word → Bool} (h : InPCircuit L) : InPPoly L := by
  obtain ⟨S, _, ⟨c, e, hS⟩, hSD⟩ := h
  set K := ocpConst 2 2
  refine ⟨4 * (K + 1) ^ 2 * (c + 3) ^ 2, 2 * e + 2, fun n => ?_⟩
  obtain ⟨C, hwf, hvc, hsz, _, hev⟩ := hSD n
  obtain ⟨hwf', hvc', hpure', hlen', hev'⟩ := layeredToOracleCircuit_spec C hwf
  refine ⟨layeredToOracleCircuit C, ?_, hwf', hvc'.trans hvc, fun z hz => ?_⟩
  · have henc := encode_length_le (layeredToOracleCircuit C) hwf' hpure'
    rw [hvc', hvc] at henc
    have hNe : 1 ≤ (n + 1) ^ e := Nat.one_le_pow e (n + 1) (by omega)
    have hSn : C.size ≤ c * (n + 1) ^ e := hsz.trans (hS n)
    have hG : (layeredToOracleCircuit C).gates.length ≤ K * ((c + 1) * (n + 1) ^ e) := by
      calc (layeredToOracleCircuit C).gates.length ≤ K * (C.size + 1) := hlen'
        _ ≤ K * (c * (n + 1) ^ e + (n + 1) ^ e) := Nat.mul_le_mul_left K (by omega)
        _ = K * ((c + 1) * (n + 1) ^ e) := by ring
    have hsum : n + (layeredToOracleCircuit C).gates.length + 1 ≤
        (K + 1) * (c + 3) * (n + 1) ^ (e + 1) := by
      have h1 : n + 1 ≤ (n + 1) ^ (e + 1) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_left (n + 1) hNe
      have h2 : (n + 1) ^ e ≤ (n + 1) ^ (e + 1) := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      have h3 : K * ((c + 1) * (n + 1) ^ e) ≤ K * ((c + 1) * (n + 1) ^ (e + 1)) :=
        Nat.mul_le_mul_left K (Nat.mul_le_mul_left (c + 1) h2)
      have h4 : (K + 1) * (c + 3) * (n + 1) ^ (e + 1) =
          K * ((c + 1) * (n + 1) ^ (e + 1)) + (2 * K + c + 3) * (n + 1) ^ (e + 1) := by ring
      have h5 : (n + 1) ^ (e + 1) ≤ (2 * K + c + 3) * (n + 1) ^ (e + 1) :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hsq : ((K + 1) * (c + 3) * (n + 1) ^ (e + 1)) ^ 2 =
        (K + 1) ^ 2 * (c + 3) ^ 2 * (n + 1) ^ (2 * e + 2) := by
      rw [mul_pow, mul_pow, ← pow_mul]; ring
    calc (encode (layeredToOracleCircuit C)).length
        ≤ 4 * (n + (layeredToOracleCircuit C).gates.length + 1) ^ 2 := henc
      _ ≤ 4 * ((K + 1) * (c + 3) * (n + 1) ^ (e + 1)) ^ 2 :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hsum 2)
      _ = 4 * (K + 1) ^ 2 * (c + 3) ^ 2 * (n + 1) ^ (2 * e + 2) := by rw [hsq]; ring
  · rw [hev' z (hz.trans hvc.symm), hev z hz]

/-- **`NC ⊆ P/poly`:** Every language in Pippenger's `NC` lies in `InPPoly`. -/
theorem pipp79_NC_subset_inPPoly {L : Word → Bool} (h : InNC L) : InPPoly L :=
  inPCircuit_subset_inPPoly (inNC_subset_inPCircuit h)

/-- **`SIZE_WIDTH(poly, polylog) ⊆ P/poly`:** Every language in `SIZE_WIDTH(poly, polylog)` lies
in `InPPoly`. -/
theorem pipp79_sizeWidth_subset_inPPoly {L : Word → Bool} (h : InSizeWidthPolyPolyLog L) :
    InPPoly L :=
  inPCircuit_subset_inPPoly (inSizeWidthPolyPolyLog_subset_inPCircuit h)

/-- **Combined Pippenger (1979) & Pippenger–Fischer (1979) Bridge:** Unites Pippenger's
simultaneous `NC`/`SC`/`REV_TIME`/`SIZE_WIDTH` → `InPPoly` embeddings with the five-pillar
Pippenger–Fischer `O(T log T)` oblivious simulation atlas. -/
theorem pipp79_and_pf79_oblivious_circuit_bridge {k : ℕ} {Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : MultiTapeTM k Q Γ) (L : Word → Bool) :
    (InNC L → InPPoly L) ∧
    (InRevTimePolyLogPoly_adv L → InPPoly L) ∧
    (InSizeWidthPolyPolyLog L → InPPoly L) ∧
    (InSC_oblivious_adv L → InPPoly L) ∧
    (∀ T, ∃ P : List (PInstr k Q Γ), P.length ≤ (103 * k + 2) * T * (Nat.log 2 T + 1) ∧
      ∀ x : Word, (runProg P (initMem (pfInit M x.length) x) .st).1 = (M.run x T).state) ∧
    (∀ n T, ∃ C : OracleCircuit.Circuit, C.WellFormed ∧ C.varCount = n ∧
      C.gates.length ≤ pfCircuitConst k Q Γ * (T * (Nat.log 2 T + 1) + 1) ∧
      ∀ (Or : Word → Bool) (x : Word), x.length = n → evaluate Or C x = M.accepts x T) :=
  let hpf := pippenger_fischer_atlas M
  ⟨pipp79_NC_subset_inPPoly,
   fun h => pipp79_NC_subset_inPPoly (pipp79_revTime_subset_NC h),
   pipp79_sizeWidth_subset_inPPoly,
   fun h => pipp79_sizeWidth_subset_inPPoly (pipp79_tispOblivious_subset_sizeWidth h),
   hpf.2.1,
   hpf.2.2.1⟩

/-! ## Section 2: Bridge to Arbitrary-Basis Formula Balancing (`BasisForm → NC¹`) -/

/-- Implication connective `(a, b) ↦ (!a) || b` in `BinOp`. -/
def binOpImp : BinOp := ⟨true, true, false, true⟩

/-- Shift wire references of a `LayerGate` upward by `off`. -/
def shiftGate (off : ℕ) : LayerGate → LayerGate
  | .const b => .const b
  | .input idx => .input idx
  | .gate op a b => .gate op (off + a) (off + b)

/-- Shift wire references of an entire layer upward by `off`. -/
def shiftLayer (off : ℕ) (l : List LayerGate) : List LayerGate :=
  l.map (shiftGate off)

/-- Pad a layer list of width `W` to target depth `D` by appending pass-through `idLayer W` copies. -/
def padDepth (W D : ℕ) (ls : List (List LayerGate)) : List (List LayerGate) :=
  ls ++ List.replicate (D - ls.length) (idLayer W)

/-- Place two same-depth layer lists side by side, shifting the right circuit's wires by `W₁`. -/
def zipSideBySide (W₁ : ℕ) :
    List (List LayerGate) → List (List LayerGate) → List (List LayerGate)
  | [], _ => []
  | _, [] => []
  | l₁ :: r₁, l₂ :: r₂ => (l₁ ++ shiftLayer W₁ l₂) :: zipSideBySide W₁ r₁ r₂

/-- Recursive compiler from a binary propositional formula `φ : BForm` to a well-formed
`LayeredCircuit` of exact depth `φ.bDepth + 1` and width `≤ φ.bSize`. -/
def bFormToLayered (n : ℕ) : BForm → LayeredCircuit
  | .var v => ⟨n, 1, [[.input v]], 0⟩
  | .bot => ⟨n, 1, [[.const false]], 0⟩
  | .top => ⟨n, 1, [[.const true]], 0⟩
  | .neg φ =>
      let C := bFormToLayered n φ
      let top := mkLayer C.width (fun i =>
        if i = 0 then .gate BinOp.notFst C.outputWire C.outputWire else .const false)
      ⟨n, C.width, C.layers ++ [top], 0⟩
  | .and φ ψ =>
      let C₁ := bFormToLayered n φ
      let C₂ := bFormToLayered n ψ
      let D := max C₁.depth C₂.depth
      let W := C₁.width + C₂.width
      let body := zipSideBySide C₁.width (padDepth C₁.width D C₁.layers)
        (padDepth C₂.width D C₂.layers)
      let top := mkLayer W (fun i =>
        if i = 0 then .gate BinOp.and C₁.outputWire (C₁.width + C₂.outputWire) else .const false)
      ⟨n, W, body ++ [top], 0⟩
  | .or φ ψ =>
      let C₁ := bFormToLayered n φ
      let C₂ := bFormToLayered n ψ
      let D := max C₁.depth C₂.depth
      let W := C₁.width + C₂.width
      let body := zipSideBySide C₁.width (padDepth C₁.width D C₁.layers)
        (padDepth C₂.width D C₂.layers)
      let top := mkLayer W (fun i =>
        if i = 0 then .gate BinOp.or C₁.outputWire (C₁.width + C₂.outputWire) else .const false)
      ⟨n, W, body ++ [top], 0⟩
  | .imp φ ψ =>
      let C₁ := bFormToLayered n φ
      let C₂ := bFormToLayered n ψ
      let D := max C₁.depth C₂.depth
      let W := C₁.width + C₂.width
      let body := zipSideBySide C₁.width (padDepth C₁.width D C₁.layers)
        (padDepth C₂.width D C₂.layers)
      let top := mkLayer W (fun i =>
        if i = 0 then .gate binOpImp C₁.outputWire (C₁.width + C₂.outputWire) else .const false)
      ⟨n, W, body ++ [top], 0⟩

/-- Predicate stating that every variable index occurring in `φ : BForm` is strictly below `n`. -/
def BFormVarsLt (n : ℕ) : BForm → Prop
  | .var v => v < n
  | .bot | .top => True
  | .neg φ => BFormVarsLt n φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => BFormVarsLt n φ ∧ BFormVarsLt n ψ

private theorem evalLayers_padDepth (x : Word) (W D : ℕ) (ls : List (List LayerGate))
    (hvl : LayerValid x.length W ls) (prev : List Bool) (hp : prev.length = W) :
    evalLayers x (padDepth W D ls) prev = evalLayers x ls prev := by
  unfold padDepth
  rw [evalLayers_append]
  have hlen : (evalLayers x ls prev).length = W := evalLayers_length_of_valid hvl x prev hp
  generalize evalLayers x ls prev = v at hlen ⊢
  induction (D - ls.length) generalizing v with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, evalLayers, evalLayer_idLayer x v W hlen]
      exact ih v hlen

private theorem layerValid_padDepth (n W D : ℕ) (ls : List (List LayerGate))
    (hvl : LayerValid n W ls) : LayerValid n W (padDepth W D ls) := by
  refine layerValid_append hvl fun l hl => ?_
  obtain ⟨_, rfl⟩ := List.mem_replicate.mp hl
  refine ⟨by simp [idLayer], fun g hg => ?_⟩
  simp only [idLayer, List.mem_map, List.mem_range] at hg
  obtain ⟨i, hi, rfl⟩ := hg
  simp [LayerGate.copy, LayerGate.Valid, hi]

private theorem zipSideBySide_spec (x : Word) (n W₁ W₂ : ℕ) :
    ∀ (ls₁ ls₂ : List (List LayerGate)),
      ls₁.length = ls₂.length →
      LayerValid n W₁ ls₁ → LayerValid n W₂ ls₂ →
      (zipSideBySide W₁ ls₁ ls₂).length = ls₁.length ∧
      LayerValid n (W₁ + W₂) (zipSideBySide W₁ ls₁ ls₂) ∧
      ∀ (p₁ p₂ : List Bool), p₁.length = W₁ → p₂.length = W₂ →
        evalLayers x (zipSideBySide W₁ ls₁ ls₂) (p₁ ++ p₂) =
          evalLayers x ls₁ p₁ ++ evalLayers x ls₂ p₂
  | [], [], _, _, _ => ⟨rfl, layerValid_nil n (W₁ + W₂), fun _ _ _ _ => rfl⟩
  | _ :: _, [], h, _, _ => by simp at h
  | [], _ :: _, h, _, _ => by simp at h
  | l₁ :: r₁, l₂ :: r₂, hlen, hv₁, hv₂ => by
      obtain ⟨hl₁, hg₁⟩ := hv₁ l₁ (List.mem_cons_self ..)
      obtain ⟨hl₂, hg₂⟩ := hv₂ l₂ (List.mem_cons_self ..)
      obtain ⟨hzlen, hzval, hzev⟩ := zipSideBySide_spec x n W₁ W₂ r₁ r₂
        (by simpa using hlen)
        (fun l hl => hv₁ l (List.mem_cons_of_mem _ hl))
        (fun l hl => hv₂ l (List.mem_cons_of_mem _ hl))
      have hhead_val : LayerValid n (W₁ + W₂) [l₁ ++ shiftLayer W₁ l₂] := by
        intro l hl
        rcases List.mem_singleton.mp hl with rfl
        refine ⟨by simp [shiftLayer, hl₁, hl₂], fun g hg => ?_⟩
        rcases List.mem_append.mp hg with hg | hg
        · have hv := hg₁ g hg
          cases g with
          | const _ => trivial
          | input _ => exact hv
          | gate _ _ _ => simp only [LayerGate.Valid] at hv ⊢; omega
        · simp only [shiftLayer, List.mem_map] at hg
          obtain ⟨g', hg', rfl⟩ := hg
          have hv := hg₂ g' hg'
          cases g' with
          | const _ => trivial
          | input _ => exact hv
          | gate _ _ _ => simp only [shiftGate, LayerGate.Valid] at hv ⊢; omega
      refine ⟨by simp [zipSideBySide, hzlen], layerValid_append hhead_val hzval, fun p₁ p₂ hp₁ hp₂ => ?_⟩
      have hstep : evalLayer x (p₁ ++ p₂) (l₁ ++ shiftLayer W₁ l₂) =
          evalLayer x p₁ l₁ ++ evalLayer x p₂ l₂ := by
        unfold evalLayer
        rw [List.map_append]
        congr 1
        · apply List.map_congr_left; intro g hg
          have hv := hg₁ g hg
          cases g with
          | const _ => rfl
          | input _ => rfl
          | gate op a b =>
              simp only [LayerGate.Valid] at hv
              simp [LayerGate.eval, lookup_append_left p₁ p₂ a (by omega),
                lookup_append_left p₁ p₂ b (by omega)]
        · unfold shiftLayer; rw [List.map_map]
          apply List.map_congr_left; intro g hg
          have hv := hg₂ g hg
          cases g with
          | const _ => rfl
          | input _ => rfl
          | gate op a b =>
              simp only [LayerGate.Valid] at hv
              have hlookupR : ∀ u, lookup (p₁ ++ p₂) (W₁ + u) = lookup p₂ u := by
                intro u
                simp only [lookup, ← hp₁]
                by_cases hu : u < p₂.length
                · simp [hu, List.getElem_append_right (Nat.le_add_right p₁.length u)]
                · simp [hu]
              simp [shiftGate, LayerGate.eval, hlookupR]
      simp only [zipSideBySide, evalLayers, hstep]
      exact hzev (evalLayer x p₁ l₁) (evalLayer x p₂ l₂)
        (by rw [evalLayer_length, hl₁]) (by rw [evalLayer_length, hl₂])

private theorem bFormToLayered_bin_spec (n : ℕ) (op : BinOp) (φ ψ : BForm)
    (h1 : (bFormToLayered n φ).WellFormed ∧ (bFormToLayered n φ).varCount = n ∧
      (bFormToLayered n φ).depth = φ.bDepth + 1 ∧ (bFormToLayered n φ).width ≤ φ.bSize ∧
      ∀ x : Word, x.length = n → (bFormToLayered n φ).eval x = φ.bEval (lookup x))
    (h2 : (bFormToLayered n ψ).WellFormed ∧ (bFormToLayered n ψ).varCount = n ∧
      (bFormToLayered n ψ).depth = ψ.bDepth + 1 ∧ (bFormToLayered n ψ).width ≤ ψ.bSize ∧
      ∀ x : Word, x.length = n → (bFormToLayered n ψ).eval x = ψ.bEval (lookup x)) :
    let C₁ := bFormToLayered n φ
    let C₂ := bFormToLayered n ψ
    let D := max C₁.depth C₂.depth
    let W := C₁.width + C₂.width
    let body := zipSideBySide C₁.width (padDepth C₁.width D C₁.layers)
      (padDepth C₂.width D C₂.layers)
    let top := mkLayer W (fun i =>
      if i = 0 then .gate op C₁.outputWire (C₁.width + C₂.outputWire) else .const false)
    let C : LayeredCircuit := ⟨n, W, body ++ [top], 0⟩
    C.WellFormed ∧ C.varCount = n ∧ C.depth = max φ.bDepth ψ.bDepth + 2 ∧
    C.width ≤ φ.bSize + ψ.bSize + 1 ∧
    ∀ x : Word, x.length = n → C.eval x = op.eval (φ.bEval (lookup x)) (ψ.bEval (lookup x)) := by
  dsimp only
  set C₁ := bFormToLayered n φ
  set C₂ := bFormToLayered n ψ
  set D := max C₁.depth C₂.depth
  set W := C₁.width + C₂.width
  set body := zipSideBySide C₁.width (padDepth C₁.width D C₁.layers)
    (padDepth C₂.width D C₂.layers)
  set top := mkLayer W (fun i =>
    if i = 0 then .gate op C₁.outputWire (C₁.width + C₂.outputWire) else .const false)
  set C : LayeredCircuit := ⟨n, W, body ++ [top], 0⟩
  obtain ⟨hwf₁, hvc₁, hdp₁, hwd₁, hev₁⟩ := h1
  obtain ⟨hwf₂, hvc₂, hdp₂, hwd₂, hev₂⟩ := h2
  have hpad1_len : (padDepth C₁.width D C₁.layers).length = D := by
    simp [padDepth, D, LayeredCircuit.depth]
  have hpad2_len : (padDepth C₂.width D C₂.layers).length = D := by
    simp [padDepth, D, LayeredCircuit.depth]
  have hvp1 : LayerValid n C₁.width (padDepth C₁.width D C₁.layers) :=
    layerValid_padDepth n C₁.width D C₁.layers (fun l hl => by simpa [hvc₁] using hwf₁.2.2 l hl)
  have hvp2 : LayerValid n C₂.width (padDepth C₂.width D C₂.layers) :=
    layerValid_padDepth n C₂.width D C₂.layers (fun l hl => by simpa [hvc₂] using hwf₂.2.2 l hl)
  have hWpos : 0 < W := by have := hwf₁.1; omega
  have htop_val : LayerValid n W [top] := layerValid_mkLayer n W _ fun i _ => by
    split_ifs
    · have := hwf₁.2.1; have := hwf₂.2.1; simp only [LayerGate.Valid]; omega
    · trivial
  obtain ⟨hblen, hbval, _⟩ := zipSideBySide_spec [] n C₁.width C₂.width
    (padDepth C₁.width D C₁.layers) (padDepth C₂.width D C₂.layers) (by omega) hvp1 hvp2
  refine ⟨⟨hWpos, hWpos, layerValid_append hbval htop_val⟩, rfl, ?_, by omega, fun x hx => ?_⟩
  · have hCd : C.depth = D + 1 := by
      change (body ++ [top]).length = D + 1
      rw [List.length_append, List.length_singleton, hblen, hpad1_len]
    rw [hCd]; dsimp only [D]; rw [hdp₁, hdp₂]; omega
  · obtain ⟨_, _, hbev⟩ := zipSideBySide_spec x n C₁.width C₂.width
      (padDepth C₁.width D C₁.layers) (padDepth C₂.width D C₂.layers) (by omega) hvp1 hvp2
    have hrep : List.replicate W false =
        List.replicate C₁.width false ++ List.replicate C₂.width false := by
      rw [← List.replicate_add]
    have hlv1 : LayerValid x.length C₁.width C₁.layers :=
      fun l hl => by simpa [hx, hvc₁] using hwf₁.2.2 l hl
    have hlv2 : LayerValid x.length C₂.width C₂.layers :=
      fun l hl => by simpa [hx, hvc₂] using hwf₂.2.2 l hl
    unfold LayeredCircuit.eval
    simp only [C, evalLayers_append, evalLayers, hrep]
    rw [hbev _ _ (by simp) (by simp),
      evalLayers_padDepth x C₁.width D C₁.layers hlv1 _ (by simp),
      evalLayers_padDepth x C₂.width D C₂.layers hlv2 _ (by simp),
      lookup_evalLayer_mkLayer x _ W _ 0 hWpos]
    simp only [↓reduceIte, LayerGate.eval]
    have hl₁_len : (evalLayers x C₁.layers (List.replicate C₁.width false)).length = C₁.width :=
      evalLayers_length_of_valid hlv1 x _ (by simp)
    have hlookupL : lookup (evalLayers x C₁.layers (List.replicate C₁.width false) ++
        evalLayers x C₂.layers (List.replicate C₂.width false)) C₁.outputWire =
        C₁.eval x := by
      unfold LayeredCircuit.eval
      exact lookup_append_left _ _ _ (by rw [hl₁_len]; exact hwf₁.2.1)
    have hlookupR : lookup (evalLayers x C₁.layers (List.replicate C₁.width false) ++
        evalLayers x C₂.layers (List.replicate C₂.width false)) (C₁.width + C₂.outputWire) =
        C₂.eval x := by
      unfold LayeredCircuit.eval
      set v₁ := evalLayers x C₁.layers (List.replicate C₁.width false)
      set v₂ := evalLayers x C₂.layers (List.replicate C₂.width false)
      have hl₂_len : v₂.length = C₂.width := evalLayers_length_of_valid hlv2 x _ (by simp)
      have hlt2 : C₂.outputWire < v₂.length := by rw [hl₂_len]; exact hwf₂.2.1
      rw [show C₁.width + C₂.outputWire = v₁.length + C₂.outputWire by rw [hl₁_len]]
      simp [lookup, hlt2]
    rw [hlookupL, hlookupR, hev₁ x hx, hev₂ x hx]

/-- **Exact specification of `bFormToLayered`:** Every `BForm` with variables `< n` compiles to a
well-formed `LayeredCircuit` of depth `φ.bDepth + 1` and width `≤ φ.bSize`. -/
theorem bFormToLayered_spec (n : ℕ) (φ : BForm) (hv : BFormVarsLt n φ) :
    let C := bFormToLayered n φ
    C.WellFormed ∧ C.varCount = n ∧ C.depth = φ.bDepth + 1 ∧ C.width ≤ φ.bSize ∧
    ∀ x : Word, x.length = n → C.eval x = φ.bEval (lookup x) := by
  dsimp only
  induction φ with
  | var v =>
      refine ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one, fun l hl => ?_⟩, rfl, rfl, le_rfl, fun x _ => ?_⟩
      · rcases List.mem_singleton.mp hl with rfl
        refine ⟨rfl, fun g hg => ?_⟩
        rcases List.mem_singleton.mp hg with rfl; exact hv
      · simp [bFormToLayered, LayeredCircuit.eval, evalLayers, evalLayer, lookup, LayerGate.eval,
          BForm.bEval]
  | bot =>
      refine ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one, fun l hl => ?_⟩, rfl, rfl, le_rfl, fun x _ => ?_⟩
      · rcases List.mem_singleton.mp hl with rfl
        refine ⟨rfl, fun g hg => ?_⟩; rcases List.mem_singleton.mp hg with rfl; trivial
      · simp [bFormToLayered, LayeredCircuit.eval, evalLayers, evalLayer, lookup, LayerGate.eval,
          BForm.bEval]
  | top =>
      refine ⟨⟨Nat.zero_lt_one, Nat.zero_lt_one, fun l hl => ?_⟩, rfl, rfl, le_rfl, fun x _ => ?_⟩
      · rcases List.mem_singleton.mp hl with rfl
        refine ⟨rfl, fun g hg => ?_⟩; rcases List.mem_singleton.mp hg with rfl; trivial
      · simp [bFormToLayered, LayeredCircuit.eval, evalLayers, evalLayer, lookup, LayerGate.eval,
          BForm.bEval]
  | neg φ ih =>
      set C0 := bFormToLayered n φ
      obtain ⟨hwf, hvc, hdp, hwd, hev⟩ := ih hv
      have htop : LayerValid n C0.width [mkLayer C0.width (fun i =>
          if i = 0 then .gate BinOp.notFst C0.outputWire C0.outputWire else .const false)] :=
        layerValid_mkLayer n C0.width _ fun i _ => by
          split_ifs <;> simp [LayerGate.Valid, hwf.2.1]
      have hlv0 : LayerValid n C0.width C0.layers :=
        fun l hl => by simpa [hvc] using hwf.2.2 l hl
      refine ⟨⟨hwf.1, hwf.1, layerValid_append hlv0 htop⟩, rfl,
        by
          change (C0.layers ++ [mkLayer C0.width _]).length = φ.bDepth + 1 + 1
          rw [List.length_append, List.length_singleton]; exact congrArg (· + 1) hdp,
        by change C0.width ≤ φ.bSize + 1; omega, fun x hx => ?_⟩
      unfold LayeredCircuit.eval
      simp only [bFormToLayered, evalLayers_append, evalLayers]
      rw [lookup_evalLayer_mkLayer x _ C0.width _ 0 hwf.1]
      simp only [↓reduceIte, LayerGate.eval, BinOp.eval_notFst, BForm.bEval]
      rw [← hev x hx]; rfl
  | and φ ψ ih₁ ih₂ =>
      have h := bFormToLayered_bin_spec n BinOp.and φ ψ (ih₁ hv.1) (ih₂ hv.2)
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx => ?_⟩
      exact (h.2.2.2.2 x hx).trans (BinOp.eval_and _ _)
  | or φ ψ ih₁ ih₂ =>
      have h := bFormToLayered_bin_spec n BinOp.or φ ψ (ih₁ hv.1) (ih₂ hv.2)
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx => ?_⟩
      exact (h.2.2.2.2 x hx).trans (BinOp.eval_or _ _)
  | imp φ ψ ih₁ ih₂ =>
      have h := bFormToLayered_bin_spec n binOpImp φ ψ (ih₁ hv.1) (ih₂ hv.2)
      refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun x hx => ?_⟩
      have he := h.2.2.2.2 x hx
      rw [show (bFormToLayered n (.imp φ ψ)).eval x =
        binOpImp.eval (φ.bEval (lookup x)) (ψ.bEval (lookup x)) from he]
      simp only [BForm.bEval]
      cases φ.bEval (lookup x) <;> cases ψ.bEval (lookup x) <;> rfl

/-- **Arbitrary-Basis Formula Balancing into `NC¹` (Spira / Brent / Dyadic Balancing Bridge):**
Every language decided by a polynomial-size family of formulas `φ n : BasisForm B` over an
arbitrary finite Boolean basis `B` (whose balanced binary translation `dyadicToBForm (φ n)` reads
only variables `< n`) lies in `NC¹` — and consequently in `L_oblivious/poly`,
`REV_TIME_oblivious_adv(polylog, poly)`, and `InPPoly`. -/
theorem basisFormula_family_in_NC1 {B : ConnectiveSig} {L : Word → Bool}
    (φ : ℕ → BasisForm B) (hsz : IsPoly (fun n => (φ n).formSize))
    (hvars : ∀ n, BFormVarsLt n (dyadicToBForm (φ n)))
    (hcomp : ∀ (n : ℕ) (x : Word), x.length = n → (φ n).eval (lookup x) = L x) :
    InNCk 1 L ∧ InL_oblivious_adv L ∧ InRevTimePolyLogPoly_adv L ∧ InPPoly L := by
  have hnc1 : InNCk 1 L := by
    let a := B.maxArity
    have hlog_sz : IsLogBound (fun n => Nat.log 2 ((φ n).formSize + 2)) := hsz.log_isLogBound
    obtain ⟨cL, hL⟩ := hlog_sz
    let D : ℕ → ℕ := fun n => ((12 + 3 * a) * cL + 1) * log2Plus2 n
    let S : ℕ → ℕ := fun n =>
      D n * (40 * 3 ^ a * ((φ n).formSize) ^ (8 + 2 * a))
    have hD_deg : IsPolyLogDeg 1 D := ⟨(12 + 3 * a) * cL + 1, fun n => by simp [D]⟩
    have hS_poly : IsPoly S :=
      (IsPolyLog.to_isPoly ⟨1, hD_deg⟩).mul
        ((IsPoly.const (40 * 3 ^ a)).mul (hsz.pow (8 + 2 * a)))
    refine ⟨S, D, hS_poly, hD_deg, fun n => ?_⟩
    obtain ⟨hwf, hvc, hdp, hwd, hev⟩ := bFormToLayered_spec n (dyadicToBForm (φ n)) (hvars n)
    obtain ⟨hbd_d, hbd_s⟩ := dyadicToBForm_bounds (φ n)
    have hlog_le : Nat.log2 (φ n).formSize ≤ Nat.log 2 ((φ n).formSize + 2) := by
      have h1 : Nat.log2 (φ n).formSize = Nat.log 2 (φ n).formSize := Nat.log2_eq_log_two
      rw [h1]
      exact Nat.log_mono_right (by omega)
    have hdp_le : (bFormToLayered n (dyadicToBForm (φ n))).depth ≤ D n := by
      have hl1 : 1 ≤ log2Plus2 n := one_le_log2Plus2 n
      have hLn : Nat.log 2 ((φ n).formSize + 2) ≤ cL * log2Plus2 n := hL n
      have hmul : (12 + 3 * a) * Nat.log2 (φ n).formSize ≤ (12 + 3 * a) * (cL * log2Plus2 n) :=
        Nat.mul_le_mul_left _ (hlog_le.trans hLn)
      dsimp only [D, a] at hmul ⊢
      calc (bFormToLayered n (dyadicToBForm (φ n))).depth
          = (dyadicToBForm (φ n)).bDepth + 1 := hdp
        _ ≤ (12 + 3 * B.maxArity) * Nat.log2 (φ n).formSize + 1 := Nat.add_le_add_right hbd_d 1
        _ ≤ (12 + 3 * B.maxArity) * (cL * log2Plus2 n) + log2Plus2 n := Nat.add_le_add hmul hl1
        _ = ((12 + 3 * B.maxArity) * cL + 1) * log2Plus2 n := by ring
    have hsz_le : (bFormToLayered n (dyadicToBForm (φ n))).size ≤ S n :=
      Nat.mul_le_mul hdp_le (hwd.trans hbd_s)
    refine ⟨bFormToLayered n (dyadicToBForm (φ n)), hwf, hvc, hsz_le, hdp_le, fun x hx => ?_⟩
    rw [hev x hx, bEval_dyadicToBForm, hcomp n x hx]
  exact ⟨hnc1, pipp79_NC1_subset_L_oblivious_adv hnc1,
    pipp79_NC_subset_revTime_adv ⟨1, hnc1⟩, pipp79_NC_subset_inPPoly ⟨1, hnc1⟩⟩

/-! ## Section 3: Contrast with Fortnow–Lipton–Williams `SAT` Time–Space Lower Bounds -/

/-- **Simultaneous `SC` Characterization vs. `SAT` Time–Space Indirect Diagonalization:**
Contrasts Pippenger's positive characterization `SIZE_WIDTH(poly, polylog) ↔ SC_oblivious/poly`
and uniform `L ⊆ SC¹ ⊆ SC ⊆ P` with Fortnow–Lipton–Williams indirect-diagonalization refutations
of `SAT ∈ DTIME_SPACE(n^c, n^o(1))` (`c² < 2`, `c³ < 2`) and the `c = 2` ceiling barrier. -/
theorem pipp79_sc_vs_sat_timespace_tradeoff (L : Word → Bool) :
    (InSizeWidthPolyPolyLog L ↔ InSC_oblivious_adv L) ∧
    (InL L → InSCk 1 L) ∧
    (InSC L → InP_TM L) ∧
    (∀ {Lang : Type} (sys : TimeSpaceSystem Lang), sys.D = 1 →
      ∀ {c : ℚ}, 0 ≤ c → SATInDTIMESpace sys c 0 → c ^ 2 < 2 → False) ∧
    (∀ {Lang : Type} (sys : TimeSpaceSystem Lang), sys.D = 1 →
      ∀ {c : ℚ}, 0 ≤ c → SATInDTIMESpace sys c 0 → c ^ 3 < 2 → False) ∧
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
    SATInDTIMESpace barrierModel 2 0 :=
  ⟨pipp79_sizeWidth_eq_tispOblivious L,
   inL_subset_inSC1,
   inSC_subset_inP_TM,
   fun sys hD1 _ hc hsat hc2 => one_round_c_squared_lt_two sys hD1 hc hsat hc2,
   fun sys hD1 _ hc hsat hc3 => two_round_c_cubed_lt_two sys hD1 hc hsat hc3,
   fun D c ε a₀ hD hc hε ha =>
     let h := indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
     ⟨h.2.2.1, h.2.2.2.1⟩,
   indirect_diag_barrier_model⟩

/-! ## Section 4: Grand Synthesis with `SelfReduciblePSPACE` and `GrandBarrierSynthesis` -/

/-- **Pippenger (1979) Simultaneous Resource Bounds Grand Atlas:**
Unites:
1. Pippenger's simultaneous class equivalences (`NC ↔ REV_TIME_oblivious_adv(polylog, poly)` and
   `SIZE_WIDTH(poly, polylog) ↔ SC_oblivious_adv`) and hierarchy (`L ⊆ SC¹ ⊆ SC ⊆ P`,
   `NC¹ ⊆ L_oblivious/poly ⊆ SC_oblivious/poly`, `NC ⊆ P/poly`, `SIZE_WIDTH(poly, polylog) ⊆ P/poly`);
2. The `PARITY` simultaneous sharpness package (`PARITY ∈ NC¹ ∩ SIZE_WIDTH(4n, 2) ∩ L ∩ SC¹ ∩ REV_TIME(0, n)`
   together with the strict simultaneous depth–width lower bound `D · W ≥ n` and the `R = 0`
   single-phase parallel-prefix compilation witness);
3. The `SelfReduciblePSPACE` non-uniformity theorem (`no_uniform_qbf_collapsing_solver`);
4. The `GrandBarrierSynthesis` seven-way `¬ InP satWord` equivalence and four-barrier synthesis. -/
theorem pipp79_simultaneous_resource_grand_atlas [Entailment.Consistent Peano]
    (L : Word → Bool) :
    -- (1) Pippenger (1979) simultaneous equivalences & hierarchy
    ((InNC L ↔ InRevTimePolyLogPoly_adv L) ∧
      (InSizeWidthPolyPolyLog L ↔ InSC_oblivious_adv L) ∧
      (InNCk 1 L → InL_oblivious_adv L) ∧
      (InL L → InSC L) ∧
      (InSC L → InP_TM L) ∧
      (InNC L → InPPoly L) ∧
      (InSizeWidthPolyPolyLog L → InPPoly L)) ∧
    -- (2) Sharpness & strict simultaneous separation witness (`PARITY`)
    (InNCk 1 parityFn ∧
      SIZE_WIDTH (fun n => 4 * n) (fun _ => 2) parityFn ∧
      InL parityFn ∧
      REV_TIME_oblivious (fun _ => 0) id parityFn ∧
      (∀ (n : ℕ) (C : LayeredCircuit), C.WellFormed → C.varCount = n →
        (∀ x : Word, x.length = n → C.eval x = parityFn x) → n ≤ C.depth * C.width)) ∧
    -- (3) `SelfReduciblePSPACE`: no uniform polynomial-time QBF-collapsing oracle solver
    (¬ ∃ e : Nat, ∀ A : Word → Bool, QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : Word, ∃ b : Bool,
        evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleQBF.Sat A x)) ∧
    -- (4) `GrandBarrierSynthesis`: seven-way `¬ InP satWord` equivalence & barrier panorama
    (((¬SATCertificate.InP SATCertificate.satWord) ↔
        (¬SATCertificate.satExists.Evalb (M := Nat) ![])) ∧
      SATInDTIMESpace barrierModel 2 0) :=
  let hpar := parity_simultaneous_tradeoff_witness
  let h7 := seven_way_not_inP_satWord_equivalence
  let h4 := four_barrier_and_escape_route_synthesis
  ⟨⟨pipp79_NC_eq_revTime L,
    pipp79_sizeWidth_eq_tispOblivious L,
    pipp79_NC1_subset_L_oblivious_adv,
    fun h => inSCk_subset_inSC (inL_subset_inSC1 h),
    inSC_subset_inP_TM,
    pipp79_NC_subset_inPPoly,
    pipp79_sizeWidth_subset_inPPoly⟩,
   ⟨hpar.1, hpar.2.1, hpar.2.2.1, hpar.2.2.2.2.1, hpar.2.2.2.2.2.1⟩,
   no_uniform_qbf_collapsing_solver,
   ⟨h7.1, h4.2.2.1.2.2⟩⟩

/-! ## Section 5: Honest Scope and Open Problems

This formalization establishes Pippenger's (1979) simultaneous resource equivalences and
inclusions unconditionally within the defined layered-circuit and oblivious multi-tape Turing
machine models. Two scope boundaries are maintained explicitly:

1. **Uniform vs. advice-indexed circuit families:** The circuit classes `InNC`, `InNCk`, and
   `InSizeWidthPolyPolyLog` quantify over per-length circuit families without a separate
   log-space uniformity generator; correspondingly, the bidirectional equivalences
   `pipp79_NC_eq_revTime` and `pipp79_sizeWidth_eq_tispOblivious` pair them with advice-assisted
   oblivious machines (`InRevTimePolyLogPoly_adv`, `InSC_oblivious_adv`), while zero-advice
   uniform machines (`InL`, `InSC`, `InRevTimePolyLogPoly_uniform`) embed forward into `NC` and
   `SIZE_WIDTH(poly, polylog)` (`pipp79_revTime_uniform_subset_NC`).
2. **Unresolved complexity separations:** Whether `NC ⊊ P`, `SC ⊊ P`, `NC ⊆ SC`, `SC ⊆ NC`, or
   `NC ≠ SC` remain major open questions in computational complexity theory and are deliberately
   left neutral throughout this atlas.
-/

end PNP.Pipp79.Atlas
