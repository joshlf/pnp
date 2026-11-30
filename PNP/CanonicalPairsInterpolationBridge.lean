import PNP.CanonicalPairsAndOptimalSystems
import PNP.BoundedDepthFregeAndInterpolation
import PNP.BonetPitassiRazFregeBarrier

/-!
# Feasible Interpolation, Canonical Disjoint NP Pairs, and the Bonet–Pitassi–Raz Barrier

This module bridges the uniform binary-word disjoint `NP` pair framework of
`PNP.DisjointNPPairsCore` and `PNP.CanonicalPairsAndOptimalSystems` with the CNF feasible
interpolation and cryptographic barrier theory of `PNP.BoundedDepthFregeAndInterpolation` and
`PNP.BonetPitassiRazFregeBarrier`:

1. **Circuit Equivalence (`inPPoly_iff_exists_interpCircuit_family`):** linear-size compilation
   between oracle-free `OracleCircuit.Circuit` (`ConstructiveKarpLipton.InPPoly`) and
   `BoundedDepthFregeAndInterpolation.InterpCircuit`, inducing an exact equivalence between
   `IsSeparableInPPoly P` and `PolySeparableDisjointPair Q` whenever `Q` slice-represents `P`.
2. **Feasible Interpolation ↔ Canonical-Pair Separability
   (`feasible_interpolation_iff_canonicalPair_separable`):** for any abstract `CNFProofSystem` `S`
   and any canonical `DisjointNPVerifierPair` `P` of `S`, `AdmitsPolyFeasibleInterpolation S` holds
   if and only if `P` is `P/poly`-separable. Instantiated positively on `dagResSystem` (with
   monotone real interpolation for `cuttingPlanesSystem`) and on the concrete Extended Frege / TFNP
   canonical pair of `PNP.EFTFNPCanonicalPair`.
3. **Uniform `canonicalPair V` → Feasible Interpolation & Diffie–Hellman Barrier
   (`hasPPolyCanonicalSeparator_implies_admitsPolyFeasibleInterpolation`,
   `bonet_pitassi_raz_canonicalPair_barrier`):** fixed-length `z`-substitution compiles any
   `SplitCNF` `A`-half into a zero-gate `InterpWire` encoder targeting `canonicalPair V`. Thus any
   `P/poly` canonical separator for a `CookReckhowVerifier` `V` that simulates split restrictions of
   `S` yields polynomial feasible interpolation for `S` — and, for `DAGFrege`, `TreeFrege`,
   `O(log n)`-depth `NC¹`-Frege, or any system polynomially refuting restricted Diffie–Hellman
   splits (as well as any optimal proof system), breaks `DiffieHellmanBitHardness`.
-/

set_option autoImplicit false

namespace PNP.CanonicalPairsInterpolationBridge

open PNP.FiniteSearch (Assignment Formula)
open PNP.SATCertificate (satWord unary encodeBody encodeFormula satWord_encodeFormula_iff)
open PNP.OptimalProofSystems (CookReckhowVerifier IsOptimalProofSystem)
open PNP.ConstructiveKarpLipton (emptyOracle evalPure ComputesSlice InPPoly)
open PNP.HeytingRefutationLattice (pairWord isPairWord_pairWord fstWord_pairWord sndWord_pairWord)
open PNP.DisjointNPPairsCore (DisjNPPair Separates IsSeparableInPPoly)
open PNP.CanonicalPairsAndOptimalSystems (canonSAT canonREF canonicalPair canonREF_eq_true_iff
  IsWeaklyAutomatizable HasPPolyCanonicalSeparator hasPPolyCanonicalSeparator_of_weaklyAutomatizable
  optimal_ppolySeparator_implies_all)
open PNP.PigeonholeTreeResolution (Lit Clause CNF orFormula eval_orFormula)
open PNP.BoundedDepthFregeAndInterpolation (SplitCNF splitAssign InterpWire InterpGate InterpCircuit
  evalInterpGates evalInterpGates_append evalInterpGates_length evalInterpGates_getElem?_prefix
  evalInterpGates_snoc_getD CNFProofSystem dagResSystem cuttingPlanesSystem
  AdmitsFeasibleInterpolation AdmitsPolyFeasibleInterpolation dagRes_admits_feasible_interpolation
  concatAssign circuitPairToSplitCNF_evalA_iff circuitPairToSplitCNF_evalB_iff
  DisjointNPVerifierPair SeparatesDisjointPair)
open PNP.ExtendedFregeTFNPWitnessing (MultiCircuit interpToMulti interpToMulti_wf
  interpToMulti_evalAssign substMultiCircuit substMultiCircuit_wf substMultiCircuit_evalAssign
  PolySeparableDisjointPair IsCanonicalPairForEFTFNP efTFNPSystem wrpCircuitTFNP)
open PNP.FregeTreeAndLogDepth (dagFregeCNFSystem treeFregeCNFSystem logDepthFregeCNFSystem)
open PNP.BonetPitassiRazFregeBarrier (dhSplitCNF dhPubAssign dhPubXVal dhPubYVal testBit_finNatVal
  dh_split_characterization ComputesDHBit DiffieHellmanBitComputableInPPoly DiffieHellmanBitHardness
  bonet_pitassi_raz_frege_non_interpolation_barrier
  bonet_pitassi_raz_treeFrege_non_interpolation_barrier
  bonet_pitassi_raz_nc1_frege_non_interpolation_barrier)

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: `OracleCircuit ↔ InterpCircuit` Equivalence & `InPPoly` Bridge -/

/-- Translate a single `OracleCircuit.Gate` (evaluated under `emptyOracle`) to an `InterpGate n`. -/
def oracleGateToInterp {n : Nat} : OracleCircuit.Gate → InterpGate n
  | .falsum => .and (.const false) (.const false)
  | .verum => .not (.const false)
  | .input i =>
      if h : i < n then .and (.lit ⟨i, h⟩ true) (.const true)
      else .and (.const false) (.const false)
  | .neg i => .not (.gate i)
  | .conj i j => .and (.gate i) (.gate j)
  | .oracle _ => .and (.const false) (.const false)

/-- Compile an `OracleCircuit.Circuit` (under `emptyOracle`) into an `InterpCircuit C.varCount`
with the exact same gate count. -/
def oracleToInterp (C : OracleCircuit.Circuit) : InterpCircuit C.varCount where
  gates := C.gates.map oracleGateToInterp
  output := .gate C.output

/-- `oracleToInterp` preserves gate count exactly. -/
theorem oracleToInterp_size (C : OracleCircuit.Circuit) :
    (oracleToInterp C).size = C.gates.length := by
  simp [oracleToInterp, InterpCircuit.size]

private theorem oracleGateToInterp_valid {n bound : Nat} {g : OracleCircuit.Gate}
    (hg : g.valid n bound = true) : (oracleGateToInterp (n := n) g).valid bound = true := by
  cases g with
  | falsum => rfl
  | verum => rfl
  | input i =>
      dsimp only [oracleGateToInterp]
      split <;> rfl
  | neg i => simpa [oracleGateToInterp, OracleCircuit.Gate.valid, InterpGate.valid,
      InterpWire.valid] using hg
  | conj i j =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      simp [oracleGateToInterp, InterpGate.valid, InterpWire.valid, hg.1, hg.2]
  | oracle _ => rfl

/-- `oracleToInterp` preserves circuit well-formedness. -/
theorem oracleToInterp_wf {C : OracleCircuit.Circuit} (hWF : C.WellFormed) :
    (oracleToInterp C).WellFormed := by
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [oracleToInterp, InterpWire.valid, List.length_map, decide_eq_true_eq]
    exact hWF.1
  · simp only [oracleToInterp, List.length_map] at hi
    simp only [oracleToInterp, List.getElem_map]
    exact oracleGateToInterp_valid (hWF.2 ⟨i, hi⟩)

private theorem oracleGateToInterp_eval {n : Nat} (z : Assignment n) (vals : List Bool)
    (g : OracleCircuit.Gate) :
    (oracleGateToInterp (n := n) g).eval z vals =
      g.eval emptyOracle (List.ofFn z) vals := by
  cases g with
  | falsum => rfl
  | verum => rfl
  | input i =>
      dsimp only [oracleGateToInterp, OracleCircuit.Gate.eval, OracleCircuit.lookup]
      by_cases hi : i < n
      · simp only [hi, ↓reduceDIte, InterpGate.eval, InterpWire.eval, Bool.and_true,
          List.getElem?_ofFn, Option.getD_some]
        cases z ⟨i, hi⟩ <;> rfl
      · simp only [hi, ↓reduceDIte, InterpGate.eval, InterpWire.eval, Bool.and_self,
          List.getElem?_ofFn, Option.getD_none]
  | neg i =>
      simp [oracleGateToInterp, InterpGate.eval, InterpWire.eval, OracleCircuit.Gate.eval,
        OracleCircuit.lookup, List.getD_eq_getElem?_getD]
  | conj i j =>
      simp [oracleGateToInterp, InterpGate.eval, InterpWire.eval, OracleCircuit.Gate.eval,
        OracleCircuit.lookup, List.getD_eq_getElem?_getD]
  | oracle _ => rfl

private theorem evalInterpGates_oracleToInterp {n : Nat} (z : Assignment n)
    (gs : List OracleCircuit.Gate) (acc : List Bool) :
    evalInterpGates z (gs.map (oracleGateToInterp (n := n))) acc =
      OracleCircuit.evalGates emptyOracle (List.ofFn z) gs acc := by
  induction gs generalizing acc with
  | nil => rfl
  | cons g gs ih =>
      simp only [List.map_cons, evalInterpGates, List.foldl_cons, OracleCircuit.evalGates] at ih ⊢
      rw [oracleGateToInterp_eval]
      exact ih _

/-- `oracleToInterp C` evaluates identically to `evalPure C (List.ofFn z)` on every assignment. -/
theorem oracleToInterp_eval (C : OracleCircuit.Circuit) (z : Assignment C.varCount) :
    (oracleToInterp C).eval z = evalPure C (List.ofFn z) := by
  simp only [oracleToInterp, InterpCircuit.eval, InterpWire.eval, evalPure,
    OracleCircuit.evaluate, OracleCircuit.lookup, evalInterpGates_oracleToInterp,
    List.getD_eq_getElem?_getD]

/-- The gate count of any `OracleCircuit.Circuit` is bounded by its encoded bit-length. -/
theorem oracleCircuit_gates_length_le_encode (C : OracleCircuit.Circuit) :
    C.gates.length ≤ (OracleCircuit.encode C).length := by
  have hge : ∀ gs : List OracleCircuit.Gate, gs.length ≤ (OracleCircuit.encodeGates gs).length := by
    intro gs
    induction gs with
    | nil => simp [OracleCircuit.encodeGates]
    | cons g gs ih =>
        have hg : 1 ≤ (OracleCircuit.encodeGate g).length := by
          cases g <;> simp [OracleCircuit.encodeGate]
        simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append,
          List.length_cons] at ih ⊢
        omega
  have h := hge C.gates
  simp only [OracleCircuit.encode, List.length_append]
  omega

/-- Prefix gates exposing constants `0, 1` and all literals `x_k, ¬x_k` for `k < n`. -/
def interpPrefixGates (n : Nat) : List OracleCircuit.Gate :=
  [.falsum, .verum] ++
    (List.range n).flatMap (fun k => [.input k, .neg (2 + 2 * k)])

/-- Wire index in `interpToOracle` corresponding to an `InterpWire n`. -/
def interpWireToIdx (n : Nat) : InterpWire n → Nat
  | .const false => 0
  | .const true => 1
  | .lit v true => 2 + 2 * v.val
  | .lit v false => 2 + 2 * v.val + 1
  | .gate idx => 2 + 2 * n + 4 * idx + 3

/-- Four-gate `OracleCircuit.Gate` block implementing one `InterpGate n` at position `base`. -/
def interpGateToOracleBlock (n base : Nat) : InterpGate n → List OracleCircuit.Gate
  | .not w => [.falsum, .falsum, .falsum, .neg (interpWireToIdx n w)]
  | .and l r => [.falsum, .falsum, .falsum, .conj (interpWireToIdx n l) (interpWireToIdx n r)]
  | .or l r =>
      [.neg (interpWireToIdx n l), .neg (interpWireToIdx n r),
       .conj base (base + 1), .neg (base + 2)]

private def interpGatesToOracleAux (n : Nat) : Nat → List (InterpGate n) → List OracleCircuit.Gate
  | _, [] => []
  | idx, g :: gs =>
      interpGateToOracleBlock n (2 + 2 * n + 4 * idx) g ++ interpGatesToOracleAux n (idx + 1) gs

/-- Compile an `InterpCircuit n` into an oracle-free `OracleCircuit.Circuit`. -/
def interpToOracle {n : Nat} (C : InterpCircuit n) : OracleCircuit.Circuit where
  varCount := n
  gates := interpPrefixGates n ++ interpGatesToOracleAux n 0 C.gates
  output := interpWireToIdx n C.output

private theorem interpPrefixGates_length (n : Nat) : (interpPrefixGates n).length = 2 + 2 * n := by
  have hfm : ∀ m, ((List.range m).flatMap (fun k =>
      ([.input k, .neg (2 + 2 * k)] : List OracleCircuit.Gate))).length = 2 * m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih]
        simp; omega
  simp [interpPrefixGates, hfm]; omega

private theorem interpGatesToOracleAux_length {n : Nat} (idx : Nat) (gs : List (InterpGate n)) :
    (interpGatesToOracleAux n idx gs).length = 4 * gs.length := by
  induction gs generalizing idx with
  | nil => simp [interpGatesToOracleAux]
  | cons g gs ih =>
      have hblk : (interpGateToOracleBlock n (2 + 2 * n + 4 * idx) g).length = 4 := by
        cases g <;> rfl
      simp only [interpGatesToOracleAux, List.length_append, hblk, ih, List.length_cons]
      omega

private theorem interpToOracle_gates_length {n : Nat} (C : InterpCircuit n) :
    (interpToOracle C).gates.length = 2 + 2 * n + 4 * C.gates.length := by
  simp [interpToOracle, interpPrefixGates_length, interpGatesToOracleAux_length]

private theorem interpWireToIdx_lt {n bound : Nat} {w : InterpWire n}
    (hw : w.valid bound = true) : interpWireToIdx n w < 2 + 2 * n + 4 * bound := by
  cases w with
  | const b => cases b <;> dsimp [interpWireToIdx] <;> omega
  | «lit» v s =>
      have hv := v.isLt
      cases s <;> dsimp [interpWireToIdx] <;> omega
  | gate idx =>
      have hi : idx < bound := of_decide_eq_true hw
      dsimp [interpWireToIdx]; omega

private theorem interpPrefixGates_valid (n : Nat) :
    ∀ i (hi : i < (interpPrefixGates n).length),
      (getElem (interpPrefixGates n) i hi).valid n i = true := by
  have haux : ∀ m i (hi : i < (interpPrefixGates m).length),
      (getElem (interpPrefixGates m) i hi).valid m i = true := by
    intro m
    induction m with
    | zero =>
        intro i hi
        rcases i with _ | _ | _
        · rfl
        · rfl
        · simp [interpPrefixGates] at hi
    | succ m ih =>
        intro i hi
        have hlen_m : (interpPrefixGates m).length = 2 + 2 * m := interpPrefixGates_length m
        have hsplit : interpPrefixGates (m + 1) =
            interpPrefixGates m ++ [.input m, .neg (2 + 2 * m)] := by
          dsimp only [interpPrefixGates]
          rw [List.range_succ, List.flatMap_append, List.append_assoc]; rfl
        have hlen_s : (interpPrefixGates (m + 1)).length = 2 + 2 * m + 2 := by
          rw [interpPrefixGates_length]; omega
        by_cases hlt : i < 2 + 2 * m
        · have hlt' : i < (interpPrefixGates m).length := by omega
          have hpre := ih i hlt'
          have hget : getElem (interpPrefixGates (m + 1)) i hi =
              getElem (interpPrefixGates m) i hlt' := by
            simp only [hsplit, List.getElem_append_left hlt']
          rw [hget]
          cases hg : getElem (interpPrefixGates m) i hlt' with
          | falsum => rfl
          | verum => rfl
          | input k =>
              rw [hg] at hpre
              simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hpre ⊢
              omega
          | neg k => rw [hg] at hpre; exact hpre
          | conj k1 k2 => rw [hg] at hpre; exact hpre
          | oracle ks => rw [hg] at hpre; exact hpre
        · have hcase : i = 2 + 2 * m ∨ i = 2 + 2 * m + 1 := by omega
          rcases hcase with rfl | rfl
          · have hget : getElem (interpPrefixGates (m + 1)) (2 + 2 * m) hi = .input m := by
              simp only [hsplit, List.getElem_append_right (by omega : (interpPrefixGates m).length ≤ 2 + 2 * m),
                hlen_m, Nat.sub_self, List.getElem_cons_zero]
            rw [hget]; simp [OracleCircuit.Gate.valid]
          · have hget : getElem (interpPrefixGates (m + 1)) (2 + 2 * m + 1) hi =
                .neg (2 + 2 * m) := by
              simp only [hsplit,
                List.getElem_append_right (by omega : (interpPrefixGates m).length ≤ 2 + 2 * m + 1),
                hlen_m, show 2 + 2 * m + 1 - (2 + 2 * m) = 1 by omega, List.getElem_cons_succ,
                List.getElem_cons_zero]
            rw [hget]; simp [OracleCircuit.Gate.valid]
  exact haux n

private theorem interpGatesToOracleAux_valid {n : Nat} :
    ∀ (idx : Nat) (gs : List (InterpGate n)),
      (∀ (j : Nat) (hj : j < gs.length), gs[j].valid (idx + j) = true) →
      ∀ (off : Nat) (hoff : off < (interpGatesToOracleAux n idx gs).length),
        (getElem (interpGatesToOracleAux n idx gs) off hoff).valid n
          (2 + 2 * n + 4 * idx + off) = true
  | _, [], _, _, hoff => by simp [interpGatesToOracleAux] at hoff
  | idx, g :: gs, hwf, off, hoff => by
      have hg0 : g.valid idx = true := by simpa using hwf 0 (Nat.zero_lt_succ _)
      let blk := interpGateToOracleBlock n (2 + 2 * n + 4 * idx) g
      let rest := interpGatesToOracleAux n (idx + 1) gs
      have hblk : blk.length = 4 := by dsimp only [blk]; cases g <;> rfl
      have hdef : interpGatesToOracleAux n idx (g :: gs) = blk ++ rest := rfl
      by_cases h4 : off < 4
      · have hget : getElem (interpGatesToOracleAux n idx (g :: gs)) off hoff =
            blk[off]'(by omega) := by
          simp only [hdef, List.getElem_append_left (by omega : off < blk.length)]
        rw [hget]
        cases g with
        | not w =>
            have hw := interpWireToIdx_lt hg0
            rcases off with _ | _ | _ | _ | _
            · rfl
            · rfl
            · rfl
            · simp only [blk, interpGateToOracleBlock, List.getElem_cons_succ,
                List.getElem_cons_zero, OracleCircuit.Gate.valid, decide_eq_true_eq]; omega
            · omega
        | and l r =>
            simp only [InterpGate.valid, Bool.and_eq_true] at hg0
            have hl := interpWireToIdx_lt hg0.1
            have hr := interpWireToIdx_lt hg0.2
            rcases off with _ | _ | _ | _ | _
            · rfl
            · rfl
            · rfl
            · simp only [blk, interpGateToOracleBlock, List.getElem_cons_succ,
                List.getElem_cons_zero, OracleCircuit.Gate.valid, decide_eq_true_eq]; omega
            · omega
        | or l r =>
            simp only [InterpGate.valid, Bool.and_eq_true] at hg0
            have hl := interpWireToIdx_lt hg0.1
            have hr := interpWireToIdx_lt hg0.2
            rcases off with _ | _ | _ | _ | _
            · simp only [blk, interpGateToOracleBlock, List.getElem_cons_zero,
                OracleCircuit.Gate.valid, decide_eq_true_eq]; omega
            · simp only [blk, interpGateToOracleBlock, List.getElem_cons_succ,
                List.getElem_cons_zero, OracleCircuit.Gate.valid, decide_eq_true_eq]; omega
            · simp only [blk, interpGateToOracleBlock, List.getElem_cons_succ,
                List.getElem_cons_zero, OracleCircuit.Gate.valid, decide_eq_true_eq]; omega
            · simp only [blk, interpGateToOracleBlock, List.getElem_cons_succ,
                List.getElem_cons_zero, OracleCircuit.Gate.valid, decide_eq_true_eq]; omega
            · omega
      · have hrest_lt : off - 4 < rest.length := by
          simp only [hdef, List.length_append, hblk] at hoff; omega
        have hget : getElem (interpGatesToOracleAux n idx (g :: gs)) off hoff =
            rest[off - 4]'hrest_lt := by
          simp only [hdef, List.getElem_append_right (by omega : blk.length ≤ off), hblk]
        rw [hget]
        have hpos : 2 + 2 * n + 4 * idx + off = 2 + 2 * n + 4 * (idx + 1) + (off - 4) := by omega
        rw [hpos]
        exact interpGatesToOracleAux_valid (idx + 1) gs
          (fun j hj => by
            have := hwf (j + 1) (Nat.succ_lt_succ hj)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
          (off - 4) hrest_lt

/-- `interpToOracle` preserves well-formedness. -/
theorem interpToOracle_wf {n : Nat} {C : InterpCircuit n} (hWF : C.WellFormed) :
    (interpToOracle C).WellFormed := by
  refine ⟨?_, fun ⟨i, hi⟩ => ?_⟩
  · rw [interpToOracle_gates_length]
    exact interpWireToIdx_lt hWF.1
  · have hi' : i < (interpPrefixGates n ++ interpGatesToOracleAux n 0 C.gates).length := hi
    change (getElem (interpPrefixGates n ++ interpGatesToOracleAux n 0 C.gates) i hi').valid n i =
      true
    by_cases hlt : i < (interpPrefixGates n).length
    · rw [List.getElem_append_left hlt]
      exact interpPrefixGates_valid n i hlt
    · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
      have hval := interpGatesToOracleAux_valid 0 C.gates
        (fun j hj => by simpa using hWF.2 j hj)
        (i - (interpPrefixGates n).length)
        (by rw [List.length_append] at hi'; omega)
      have hpos : 2 + 2 * n + 4 * 0 + (i - (interpPrefixGates n).length) = i := by
        have hplen := interpPrefixGates_length n; omega
      rwa [hpos] at hval

private theorem evalGates_length_eq (A : Word → Bool) (z : Word) (gs : List OracleCircuit.Gate)
    (vs : Word) : (OracleCircuit.evalGates A z gs vs).length = vs.length + gs.length := by
  induction gs generalizing vs with
  | nil => simp [OracleCircuit.evalGates]
  | cons g gs ih =>
      simp only [OracleCircuit.evalGates, ih, List.length_append, List.length_cons,
        List.length_nil]
      omega

private theorem evalGates_prefix_lookup (A : Word → Bool) (z : Word) (gs : List OracleCircuit.Gate)
    (vs : Word) (i : Nat) (hi : i < vs.length) :
    OracleCircuit.lookup (OracleCircuit.evalGates A z gs vs) i = OracleCircuit.lookup vs i := by
  induction gs generalizing vs with
  | nil => rfl
  | cons g gs ih =>
      simp only [OracleCircuit.evalGates]
      rw [ih (vs ++ [g.eval A z vs]) (by rw [List.length_append]; omega)]
      simp [OracleCircuit.lookup, List.getElem?_append_left hi]

private theorem lookup_append_left {xs ys : Word} {i : Nat} (hi : i < xs.length) :
    OracleCircuit.lookup (xs ++ ys) i = OracleCircuit.lookup xs i := by
  simp [OracleCircuit.lookup, List.getElem?_append_left hi]

private theorem lookup_snoc_self (xs : Word) (b : Bool) :
    OracleCircuit.lookup (xs ++ [b]) xs.length = b := by
  simp [OracleCircuit.lookup]

private theorem evalGates_interpPrefix (n : Nat) (z : Word) :
    let vs := OracleCircuit.evalGates emptyOracle z (interpPrefixGates n) []
    vs.length = 2 + 2 * n ∧
    OracleCircuit.lookup vs 0 = false ∧
    OracleCircuit.lookup vs 1 = true ∧
    (∀ k : Fin n,
      OracleCircuit.lookup vs (2 + 2 * k.val) = OracleCircuit.lookup z k.val ∧
      OracleCircuit.lookup vs (2 + 2 * k.val + 1) = !(OracleCircuit.lookup z k.val)) := by
  have haux : ∀ m,
      let gs := ([.falsum, .verum] : List OracleCircuit.Gate) ++
        (List.range m).flatMap (fun k => [.input k, .neg (2 + 2 * k)])
      let vs := OracleCircuit.evalGates emptyOracle z gs []
      vs.length = 2 + 2 * m ∧
      OracleCircuit.lookup vs 0 = false ∧
      OracleCircuit.lookup vs 1 = true ∧
      (∀ k : Nat, k < m →
        OracleCircuit.lookup vs (2 + 2 * k) = OracleCircuit.lookup z k ∧
        OracleCircuit.lookup vs (2 + 2 * k + 1) = !(OracleCircuit.lookup z k)) := by
    intro m
    induction m with
    | zero =>
        refine ⟨rfl, rfl, rfl, fun _ hk => False.elim (Nat.not_lt_zero _ hk)⟩
    | succ m ih =>
        obtain ⟨hlen, h0, h1, hk⟩ := ih
        have hsplit : ([.falsum, .verum] : List OracleCircuit.Gate) ++
            (List.range (m + 1)).flatMap (fun k => [.input k, .neg (2 + 2 * k)]) =
            (([.falsum, .verum] : List OracleCircuit.Gate) ++
              (List.range m).flatMap (fun k => [.input k, .neg (2 + 2 * k)])) ++
              [.input m, .neg (2 + 2 * m)] := by
          rw [List.range_succ, List.flatMap_append, List.append_assoc]; rfl
        dsimp only
        rw [hsplit, OracleCircuit.evalGates_append]
        set prev := OracleCircuit.evalGates emptyOracle z
          (([.falsum, .verum] : List OracleCircuit.Gate) ++
            (List.range m).flatMap (fun k => [.input k, .neg (2 + 2 * k)])) []
        have hev : OracleCircuit.evalGates emptyOracle z [.input m, .neg (2 + 2 * m)] prev =
            (prev ++ [OracleCircuit.lookup z m]) ++ [!(OracleCircuit.lookup z m)] := by
          simp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval]
          have hlk : OracleCircuit.lookup (prev ++ [OracleCircuit.lookup z m]) (2 + 2 * m) =
              OracleCircuit.lookup z m := by
            rw [← hlen, lookup_snoc_self]
          rw [hlk]
        rw [hev]
        have hlen1 : (prev ++ [OracleCircuit.lookup z m]).length = 2 + 2 * m + 1 := by
          simp [hlen]
        refine ⟨by simp [hlen]; omega, ?_, ?_, fun k hkm => ?_⟩
        · rw [lookup_append_left (by omega), lookup_append_left (by omega)]; exact h0
        · rw [lookup_append_left (by omega), lookup_append_left (by omega)]; exact h1
        · by_cases hlt : k < m
          · obtain ⟨ha, hb⟩ := hk k hlt
            exact ⟨by rw [lookup_append_left (by omega), lookup_append_left (by omega)]; exact ha,
              by rw [lookup_append_left (by omega), lookup_append_left (by omega)]; exact hb⟩
          · have rfl_k : k = m := by omega
            subst rfl_k
            exact ⟨by rw [lookup_append_left (by omega), ← hlen, lookup_snoc_self],
              by rw [← hlen1, lookup_snoc_self]⟩
  obtain ⟨hlen, h0, h1, hk⟩ := haux n
  exact ⟨hlen, h0, h1, fun k => hk k.val k.isLt⟩

private theorem evalGates_interpAux {n : Nat} (z : Assignment n) :
    ∀ (gs : List (InterpGate n)) (acc : List Bool) (vs : Word),
      (∀ (j : Nat) (hj : j < gs.length), gs[j].valid (acc.length + j) = true) →
      vs.length = 2 + 2 * n + 4 * acc.length →
      OracleCircuit.lookup vs 0 = false →
      OracleCircuit.lookup vs 1 = true →
      (∀ k : Fin n,
        OracleCircuit.lookup vs (2 + 2 * k.val) = z k ∧
        OracleCircuit.lookup vs (2 + 2 * k.val + 1) = !(z k)) →
      (∀ i < acc.length, OracleCircuit.lookup vs (2 + 2 * n + 4 * i + 3) = acc.getD i false) →
      let vs' := OracleCircuit.evalGates emptyOracle (List.ofFn z)
        (interpGatesToOracleAux n acc.length gs) vs
      let acc' := evalInterpGates z gs acc
      vs'.length = 2 + 2 * n + 4 * acc'.length ∧
      OracleCircuit.lookup vs' 0 = false ∧
      OracleCircuit.lookup vs' 1 = true ∧
      (∀ k : Fin n,
        OracleCircuit.lookup vs' (2 + 2 * k.val) = z k ∧
        OracleCircuit.lookup vs' (2 + 2 * k.val + 1) = !(z k)) ∧
      (∀ i < acc'.length, OracleCircuit.lookup vs' (2 + 2 * n + 4 * i + 3) = acc'.getD i false)
  | [], acc, vs, _, hlen, h0, h1, hk, hi => ⟨hlen, h0, h1, hk, hi⟩
  | g :: gs, acc, vs, hwf, hlen, h0, h1, hk, hi => by
      have hg0 : g.valid acc.length = true := by simpa using hwf 0 (Nat.zero_lt_succ _)
      have hwire : ∀ w : InterpWire n, w.valid acc.length = true →
          OracleCircuit.lookup vs (interpWireToIdx n w) = w.eval z acc := by
        intro w hw
        cases w with
        | const b =>
            cases b
            · exact h0
            · exact h1
        | «lit» v s =>
            obtain ⟨ht, hf⟩ := hk v
            cases s with
            | false => simp only [interpWireToIdx, InterpWire.eval, hf]; cases z v <;> rfl
            | true => simp only [interpWireToIdx, InterpWire.eval, ht]; cases z v <;> rfl
        | gate j =>
            have hj : j < acc.length := of_decide_eq_true hw
            exact hi j hj
      set b := 2 + 2 * n + 4 * acc.length
      have hb : vs.length = b := hlen
      set vs1 := OracleCircuit.evalGates emptyOracle (List.ofFn z)
        (interpGateToOracleBlock n b g) vs
      have hvs1_len : vs1.length = b + 4 := by
        have hblk : (interpGateToOracleBlock n b g).length = 4 := by cases g <;> rfl
        dsimp only [vs1]; rw [evalGates_length_eq, hb, hblk]
      have hvs1_pre : ∀ i < b, OracleCircuit.lookup vs1 i = OracleCircuit.lookup vs i := fun i hib =>
        evalGates_prefix_lookup emptyOracle (List.ofFn z) _ vs i (by omega)
      have hvs1_out : OracleCircuit.lookup vs1 (b + 3) = g.eval z acc := by
        cases g with
        | not w =>
            have hwlt : interpWireToIdx n w < b := interpWireToIdx_lt hg0
            have hwev := hwire w hg0
            dsimp only [vs1, interpGateToOracleBlock, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
            have h1' : OracleCircuit.lookup (((vs ++ [false]) ++ [false]) ++ [false])
                (interpWireToIdx n w) = w.eval z acc := by
              rw [lookup_append_left (by simp; omega), lookup_append_left (by simp; omega),
                lookup_append_left (by omega), hwev]
            rw [h1']
            have hlen3 : (((vs ++ [false]) ++ [false]) ++ [false]).length = b + 3 := by
              simp [hb]
            rw [← hlen3, lookup_snoc_self]; rfl
        | and l r =>
            simp only [InterpGate.valid, Bool.and_eq_true] at hg0
            have hllt : interpWireToIdx n l < b := interpWireToIdx_lt hg0.1
            have hrlt : interpWireToIdx n r < b := interpWireToIdx_lt hg0.2
            have hlev := hwire l hg0.1
            have hrev := hwire r hg0.2
            dsimp only [vs1, interpGateToOracleBlock, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
            have hl' : OracleCircuit.lookup (((vs ++ [false]) ++ [false]) ++ [false])
                (interpWireToIdx n l) = l.eval z acc := by
              rw [lookup_append_left (by simp; omega), lookup_append_left (by simp; omega),
                lookup_append_left (by omega), hlev]
            have hr' : OracleCircuit.lookup (((vs ++ [false]) ++ [false]) ++ [false])
                (interpWireToIdx n r) = r.eval z acc := by
              rw [lookup_append_left (by simp; omega), lookup_append_left (by simp; omega),
                lookup_append_left (by omega), hrev]
            rw [hl', hr']
            have hlen3 : (((vs ++ [false]) ++ [false]) ++ [false]).length = b + 3 := by
              simp [hb]
            rw [← hlen3, lookup_snoc_self]; rfl
        | or l r =>
            simp only [InterpGate.valid, Bool.and_eq_true] at hg0
            have hllt : interpWireToIdx n l < b := interpWireToIdx_lt hg0.1
            have hrlt : interpWireToIdx n r < b := interpWireToIdx_lt hg0.2
            have hlev := hwire l hg0.1
            have hrev := hwire r hg0.2
            dsimp only [vs1, interpGateToOracleBlock, OracleCircuit.evalGates, OracleCircuit.Gate.eval]
            rw [hlev]
            have hr1 : OracleCircuit.lookup (vs ++ [!(l.eval z acc)]) (interpWireToIdx n r) =
                r.eval z acc := by
              rw [lookup_append_left (by omega), hrev]
            rw [hr1]
            have hb0 : OracleCircuit.lookup ((vs ++ [!(l.eval z acc)]) ++ [!(r.eval z acc)]) b =
                !(l.eval z acc) := by
              rw [lookup_append_left (by simp [hb]), ← hb, lookup_snoc_self]
            have hb1 : OracleCircuit.lookup ((vs ++ [!(l.eval z acc)]) ++ [!(r.eval z acc)])
                (b + 1) = !(r.eval z acc) := by
              have hl1 : (vs ++ [!(l.eval z acc)]).length = b + 1 := by simp [hb]
              rw [← hl1, lookup_snoc_self]
            rw [hb0, hb1]
            have hb2 : OracleCircuit.lookup
                (((vs ++ [!(l.eval z acc)]) ++ [!(r.eval z acc)]) ++
                  [!(l.eval z acc) && !(r.eval z acc)]) (b + 2) =
                (!(l.eval z acc) && !(r.eval z acc)) := by
              have hl2 : ((vs ++ [!(l.eval z acc)]) ++ [!(r.eval z acc)]).length = b + 2 := by
                simp [hb]
              rw [← hl2, lookup_snoc_self]
            rw [hb2]
            have hl3 : (((vs ++ [!(l.eval z acc)]) ++ [!(r.eval z acc)]) ++
                [!(l.eval z acc) && !(r.eval z acc)]).length = b + 3 := by simp [hb]
            rw [← hl3, lookup_snoc_self]
            dsimp only [InterpGate.eval]
            cases l.eval z acc <;> cases r.eval z acc <;> rfl
      have hrec := evalGates_interpAux z gs (acc ++ [g.eval z acc]) vs1
        (fun j hj => by
          have := hwf (j + 1) (Nat.succ_lt_succ hj)
          simp only [List.length_append, List.length_singleton]
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this)
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by rw [hvs1_pre 0 (by omega)]; exact h0)
        (by rw [hvs1_pre 1 (by omega)]; exact h1)
        (fun k => ⟨by rw [hvs1_pre _ (by have := k.isLt; omega)]; exact (hk k).1,
          by rw [hvs1_pre _ (by have := k.isLt; omega)]; exact (hk k).2⟩)
        (fun i hi' => by
          simp only [List.length_append, List.length_singleton] at hi'
          by_cases hlt : i < acc.length
          · rw [hvs1_pre _ (by omega), hi i hlt]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          · have rfl_i : i = acc.length := by omega
            subst rfl_i
            rw [hvs1_out]
            simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
              Nat.sub_self, List.getElem?_cons_zero, Option.getD_some])
      have hlen_acc : (acc ++ [g.eval z acc]).length = acc.length + 1 := by simp
      dsimp only [interpGatesToOracleAux, evalInterpGates, List.foldl_cons]
      rw [OracleCircuit.evalGates_append]
      rw [hlen_acc] at hrec
      exact hrec

/-- `interpToOracle C` evaluates identically to `C.eval` on every `z : Assignment n`. -/
theorem interpToOracle_eval {n : Nat} {C : InterpCircuit n} (hWF : C.WellFormed)
    (z : Assignment n) :
    evalPure (interpToOracle C) (List.ofFn z) = C.eval z := by
  have hpre := evalGates_interpPrefix n (List.ofFn z)
  obtain ⟨hplen, hp0, hp1, hpk⟩ := hpre
  have hpk' : ∀ k : Fin n,
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (List.ofFn z)
        (interpPrefixGates n) []) (2 + 2 * k.val) = z k ∧
      OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle (List.ofFn z)
        (interpPrefixGates n) []) (2 + 2 * k.val + 1) = !(z k) := fun k => by
    obtain ⟨ha, hb⟩ := hpk k
    have hlk : OracleCircuit.lookup (List.ofFn z) k.val = z k := by
      simp [OracleCircuit.lookup, k.isLt]
    exact ⟨by rw [ha, hlk], by rw [hb, hlk]⟩
  have haux := evalGates_interpAux z C.gates []
    (OracleCircuit.evalGates emptyOracle (List.ofFn z) (interpPrefixGates n) [])
    (fun j hj => by simpa using hWF.2 j hj)
    (by simp [hplen]) hp0 hp1 hpk' (fun _ hi => False.elim (Nat.not_lt_zero _ hi))
  obtain ⟨_, h0, h1, hk, hi⟩ := haux
  dsimp only [evalPure, OracleCircuit.evaluate, interpToOracle, InterpCircuit.eval]
  rw [OracleCircuit.evalGates_append]
  cases h : C.output with
  | const b =>
      cases b
      · exact h0
      · exact h1
  | «lit» v s =>
      obtain ⟨ht, hf⟩ := hk v
      simp only [List.length_nil] at ht hf
      cases s with
      | false =>
          dsimp only [interpWireToIdx, InterpWire.eval]
          rw [hf]; cases z v <;> rfl
      | true =>
          dsimp only [interpWireToIdx, InterpWire.eval]
          rw [ht]; cases z v <;> rfl
  | gate idx =>
      have hvalid := hWF.1
      rw [h] at hvalid
      have hidx : idx < (evalInterpGates z C.gates []).length := by
        rw [evalInterpGates_length, List.length_nil, Nat.zero_add]
        exact of_decide_eq_true hvalid
      exact hi idx hidx

private theorem encodeGate_length_le (B : Nat) {n : Nat} {g : OracleCircuit.Gate}
    (hg : g.valid n B = true) (hnB : n ≤ B) (hno : ∀ is, g ≠ .oracle is) :
    (OracleCircuit.encodeGate g).length ≤ 2 * B + 5 := by
  cases g with
  | falsum => simp [OracleCircuit.encodeGate]
  | verum => simp [OracleCircuit.encodeGate]
  | input i =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]; omega
  | neg i =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]; omega
  | conj i j =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
        OracleCircuit.unary_length]; omega
  | oracle is => exact absurd rfl (hno is)

/-- Polynomial bit-size bound on `OracleCircuit.encode (interpToOracle C)`. -/
theorem interpToOracle_encode_length_le {n : Nat} {C : InterpCircuit n} (hWF : C.WellFormed) :
    (OracleCircuit.encode (interpToOracle C)).length ≤ 60 * (n + C.size + 1) ^ 2 := by
  have hwfO := interpToOracle_wf hWF
  set G := (interpToOracle C).gates.length
  have hG : G = 2 + 2 * n + 4 * C.size := interpToOracle_gates_length C
  have hno : ∀ g ∈ (interpToOracle C).gates, ∀ is, g ≠ .oracle is := by
    intro g hg is
    dsimp only [interpToOracle] at hg
    rcases List.mem_append.mp hg with hpre | haux
    · dsimp only [interpPrefixGates] at hpre
      rcases List.mem_append.mp hpre with h2 | hfm
      · simp at h2; rcases h2 with rfl | rfl <;> simp
      · obtain ⟨k, _, hmem⟩ := List.mem_flatMap.mp hfm
        simp at hmem; rcases hmem with rfl | rfl <;> simp
    · have haux_no : ∀ idx (gs : List (InterpGate n)),
          g ∈ interpGatesToOracleAux n idx gs → g ≠ .oracle is := by
        intro idx gs
        induction gs generalizing idx with
        | nil => simp [interpGatesToOracleAux]
        | cons gt rest ih =>
            intro hmem
            rcases List.mem_append.mp hmem with hb | hr
            · cases gt <;> simp [interpGateToOracleBlock] at hb <;>
                rcases hb with rfl | rfl | rfl | rfl <;> simp
            · exact ih (idx + 1) hr
      exact haux_no 0 C.gates haux
  have hflat : ∀ (gs : List OracleCircuit.Gate),
      (∀ g ∈ gs, (OracleCircuit.encodeGate g).length ≤ 2 * G + 5) →
      (OracleCircuit.encodeGates gs).length ≤ gs.length * (2 * G + 5) := by
    intro gs hbd
    induction gs with
    | nil => simp [OracleCircuit.encodeGates]
    | cons g rest ih =>
        have h1 := hbd g List.mem_cons_self
        have h2 := ih (fun g' hg' => hbd g' (List.mem_cons_of_mem _ hg'))
        dsimp only [OracleCircuit.encodeGates] at h2 ⊢
        rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul,
          Nat.add_comm (OracleCircuit.encodeGate g).length]
        exact Nat.add_le_add h2 h1
  have hall : ∀ g ∈ (interpToOracle C).gates, (OracleCircuit.encodeGate g).length ≤ 2 * G + 5 := by
    intro g hg
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
    have hv := hwfO.2 ⟨i, hi⟩
    have hv' : (interpToOracle C).gates[i].valid n G = true := by
      cases hg' : (interpToOracle C).gates[i] with
      | falsum => rfl
      | verum => rfl
      | input k => rw [hg'] at hv; exact hv
      | neg k =>
          rw [hg'] at hv
          simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv ⊢; omega
      | conj k1 k2 =>
          rw [hg'] at hv
          simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv ⊢; omega
      | oracle ks => exact absurd hg' (hno _ hg ks)
    exact encodeGate_length_le G hv' (by omega) (hno _ hg)
  have hgates : (OracleCircuit.encodeGates (interpToOracle C).gates).length ≤ G * (2 * G + 5) :=
    hflat (interpToOracle C).gates hall
  have hout : (interpToOracle C).output < G := hwfO.1
  have hvar : (interpToOracle C).varCount = n := rfl
  have hN : G ≤ 4 * (n + C.size + 1) := by dsimp only [InterpCircuit.size] at *; omega
  have hEnc : (OracleCircuit.encode (interpToOracle C)).length ≤
      (n + 1) + (G + 1) + (G + 1) + G * (2 * G + 5) := by
    simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length, hvar]
    exact Nat.add_le_add
      (Nat.add_le_add_left (Nat.succ_le_succ (Nat.le_of_lt hout)) ((n + 1) + (G + 1))) hgates
  have hsq : G * (2 * G + 5) ≤ 52 * (n + C.size + 1) ^ 2 := by
    have h1 : 2 * G + 5 ≤ 13 * (n + C.size + 1) := by omega
    have hmul := Nat.mul_le_mul hN h1
    calc G * (2 * G + 5) ≤ 4 * (n + C.size + 1) * (13 * (n + C.size + 1)) := hmul
      _ = 52 * (n + C.size + 1) ^ 2 := by ring
  have hlin : (n + 1) + (G + 1) + (G + 1) ≤ 8 * (n + C.size + 1) ^ 2 := by
    have hpos : 1 ≤ n + C.size + 1 := by omega
    have hle : n + C.size + 1 ≤ (n + C.size + 1) ^ 2 := by
      calc n + C.size + 1 = (n + C.size + 1) * 1 := (Nat.mul_one _).symm
        _ ≤ (n + C.size + 1) * (n + C.size + 1) := Nat.mul_le_mul_left _ hpos
        _ = (n + C.size + 1) ^ 2 := (Nat.pow_two _).symm
    have hsum' : (n + 1) + (G + 1) + (G + 1) ≤ 8 * (n + C.size + 1) := by
      dsimp only [InterpCircuit.size] at *; omega
    exact Nat.le_trans hsum' (Nat.mul_le_mul_left 8 hle)
  omega

/-- Exact equivalence between `ConstructiveKarpLipton.InPPoly` and polynomial-size `InterpCircuit`
families. -/
theorem inPPoly_iff_exists_interpCircuit_family (L : Word → Bool) :
    InPPoly L ↔
      ∃ c k : Nat, ∀ n : Nat, ∃ C : InterpCircuit n,
        C.WellFormed ∧ C.size ≤ c * (n + 1) ^ k ∧
        ∀ z : Assignment n, C.eval z = L (List.ofFn z) := by
  constructor
  · rintro ⟨c, k, hC⟩
    refine ⟨c, k, fun n => ?_⟩
    obtain ⟨C, hlen, hWF, hvar, hev⟩ := hC n
    subst hvar
    refine ⟨oracleToInterp C, oracleToInterp_wf hWF, ?_, fun z => ?_⟩
    · rw [oracleToInterp_size]
      exact Nat.le_trans (oracleCircuit_gates_length_le_encode C) hlen
    · rw [oracleToInterp_eval, hev (List.ofFn z) (List.length_ofFn)]
  · rintro ⟨c, k, hC⟩
    refine ⟨60 * (c + 2) ^ 2, 2 * (k + 1), fun n => ?_⟩
    obtain ⟨C, hWF, hsz, hev⟩ := hC n
    refine ⟨interpToOracle C, ?_, interpToOracle_wf hWF, rfl, fun w hw => ?_⟩
    · have hn1 : n + 1 ≤ (n + 1) ^ (k + 1) := Nat.le_self_pow (by omega) (n + 1)
      have hk1 : (n + 1) ^ k ≤ (n + 1) ^ (k + 1) :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ k)
      have hbase : n + C.size + 1 ≤ (c + 2) * (n + 1) ^ (k + 1) := by
        have hcsz : C.size ≤ c * (n + 1) ^ (k + 1) :=
          Nat.le_trans hsz (Nat.mul_le_mul_left c hk1)
        calc n + C.size + 1 = (n + 1) + C.size := by omega
          _ ≤ (n + 1) ^ (k + 1) + c * (n + 1) ^ (k + 1) := Nat.add_le_add hn1 hcsz
          _ = (c + 1) * (n + 1) ^ (k + 1) := by ring
          _ ≤ (c + 2) * (n + 1) ^ (k + 1) := Nat.mul_le_mul_right _ (by omega)
      have hsq : (n + C.size + 1) ^ 2 ≤ (c + 2) ^ 2 * (n + 1) ^ (2 * (k + 1)) := by
        calc (n + C.size + 1) ^ 2 ≤ ((c + 2) * (n + 1) ^ (k + 1)) ^ 2 :=
              Nat.pow_le_pow_left hbase 2
          _ = (c + 2) ^ 2 * ((n + 1) ^ (k + 1)) ^ 2 := Nat.mul_pow _ _ 2
          _ = (c + 2) ^ 2 * (n + 1) ^ (2 * (k + 1)) := by
              rw [← Nat.pow_mul, Nat.mul_comm (k + 1) 2]
      calc (OracleCircuit.encode (interpToOracle C)).length
          ≤ 60 * (n + C.size + 1) ^ 2 := interpToOracle_encode_length_le hWF
        _ ≤ 60 * ((c + 2) ^ 2 * (n + 1) ^ (2 * (k + 1))) := Nat.mul_le_mul_left 60 hsq
        _ = 60 * (c + 2) ^ 2 * (n + 1) ^ (2 * (k + 1)) := by ring
    · let z : Assignment n := fun i => w[i.val]'(by omega)
      have hof : List.ofFn z = w := by
        apply List.ext_getElem (by simp [hw])
        intro i hi1 hi2
        simp [z]
      rw [← hof, interpToOracle_eval hWF z, hev z]

/-- A circuit-verified `DisjointNPVerifierPair` `Q` slice-represents a binary-word `DisjNPPair` `P`
when `Q`'s `n`-bit verified sets agree identically with `P.L₀` and `P.L₁` on length-`n` words. -/
def RepresentsDisjNPPair (P : DisjNPPair) (Q : DisjointNPVerifierPair) : Prop :=
  ∀ (n : Nat) (z : Assignment n),
    (P.L₀ (List.ofFn z) = true ↔
      ∃ x : Assignment (Q.witnessLenA n), (Q.verifierA n).eval (concatAssign x z) = true) ∧
    (P.L₁ (List.ofFn z) = true ↔
      ∃ y : Assignment (Q.witnessLenB n), (Q.verifierB n).eval (concatAssign y z) = true)

private def negateInterp {n : Nat} (I : InterpCircuit n) : InterpCircuit n :=
  ⟨I.gates ++ [.not I.output], .gate I.gates.length⟩

private theorem negateInterp_spec {n : Nat} (I : InterpCircuit n) (hWF : I.WellFormed) :
    (negateInterp I).WellFormed ∧ (negateInterp I).size = I.size + 1 ∧
    ∀ z : Assignment n, (negateInterp I).eval z = !(I.eval z) := by
  refine ⟨⟨by
      simp only [negateInterp, InterpWire.valid, List.length_append, List.length_singleton,
        decide_eq_true_eq]
      exact Nat.lt_succ_self _,
    fun i hi => by
      dsimp only [negateInterp] at hi ⊢
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hlt : i < I.gates.length
      · rw [List.getElem_append_left hlt]; exact hWF.2 i hlt
      · have rfl_i : i = I.gates.length := by omega
        subst rfl_i
        simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        exact hWF.1⟩,
    by simp [negateInterp, InterpCircuit.size],
    fun z => by
      dsimp only [negateInterp, InterpCircuit.eval, InterpWire.eval]
      rw [evalInterpGates_snoc_getD z I.gates (.not I.output)]; rfl⟩

/-- When `Q` slice-represents `P`, `P/poly`-separability of the uniform `DisjNPPair` `P` is
equivalent to `PolySeparableDisjointPair Q`. -/
theorem isSeparableInPPoly_iff_polySeparable_of_represents {P : DisjNPPair}
    {Q : DisjointNPVerifierPair} (hRep : RepresentsDisjNPPair P Q) :
    IsSeparableInPPoly P ↔ PolySeparableDisjointPair Q := by
  constructor
  · rintro ⟨S, hPPoly, hSep0, hSep1⟩
    obtain ⟨c, k, hC⟩ := (inPPoly_iff_exists_interpCircuit_family S).mp hPPoly
    refine ⟨c + 1, k, fun n => ?_⟩
    obtain ⟨C, hWF, hsz, hev⟩ := hC n
    obtain ⟨hNWF, hNsz, hNev⟩ := negateInterp_spec C hWF
    refine ⟨negateInterp C, ⟨hNWF, fun z x hx => ?_, fun z y hy => ?_⟩, ?_⟩
    · rw [hNev z, hev z, hSep0 _ ((hRep n z).1.mpr ⟨x, hx⟩)]; rfl
    · rw [hNev z, hev z, hSep1 _ ((hRep n z).2.mpr ⟨y, hy⟩)]; rfl
    · have hpow : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
      rw [hNsz, Nat.add_mul, Nat.one_mul]; omega
  · rintro ⟨c, k, hI⟩
    let fam : (n : Nat) → InterpCircuit n := fun n => Classical.choose (hI n)
    have hfam : ∀ n, SeparatesDisjointPair Q n (fam n) ∧ (fam n).size ≤ c * (n + 1) ^ k :=
      fun n => Classical.choose_spec (hI n)
    let S' : Word → Bool := fun w => !((fam w.length).eval (fun i => w[i.val]'i.isLt))
    refine ⟨S', (inPPoly_iff_exists_interpCircuit_family S').mpr ?_, fun w hw => ?_, fun w hw => ?_⟩
    · refine ⟨c + 1, k, fun n => ?_⟩
      obtain ⟨hSep, hsz⟩ := hfam n
      obtain ⟨hNWF, hNsz, hNev⟩ := negateInterp_spec (fam n) hSep.1
      refine ⟨negateInterp (fam n), hNWF, ?_, fun z => ?_⟩
      · have hpow : 1 ≤ (n + 1) ^ k := Nat.one_le_pow k (n + 1) (Nat.succ_pos n)
        rw [hNsz, Nat.add_mul, Nat.one_mul]; omega
      · rw [hNev z]
        dsimp only [S']
        congr 1
        have hlen_eq : ∀ (w : Word) (hw : w.length = n),
            (fam w.length).eval (fun i => w[i.val]'i.isLt) =
              (fam n).eval (fun i => w[i.val]'(hw ▸ i.isLt)) := by
          intro w hw; subst hw; rfl
        rw [hlen_eq (List.ofFn z) List.length_ofFn]
        congr 1; funext i; simp
    · let z : Assignment w.length := fun i => w[i.val]'i.isLt
      have hof : List.ofFn z = w := by
        apply List.ext_getElem (by simp)
        intro i _ _; simp [z]
      rw [← hof] at hw
      obtain ⟨x, hx⟩ := (hRep w.length z).1.mp hw
      have h0 := (hfam w.length).1.2.1 z x hx
      dsimp only [S']
      change (!(fam w.length).eval z) = true
      rw [h0]; rfl
    · let z : Assignment w.length := fun i => w[i.val]'i.isLt
      have hof : List.ofFn z = w := by
        apply List.ext_getElem (by simp)
        intro i _ _; simp [z]
      rw [← hof] at hw
      obtain ⟨y, hy⟩ := (hRep w.length z).2.mp hw
      have h1 := (hfam w.length).1.2.2 z y hy
      dsimp only [S']
      change (!(fam w.length).eval z) = false
      rw [h1]; rfl

/-! ## Section 2: General `CNFProofSystem` Feasible Interpolation ↔ Canonical-Pair Separability -/

/-- Razborov–Pudlák canonical-pair coupling for an arbitrary `CNFProofSystem` `S`:
a `DisjointNPVerifierPair` `P` is canonical for `S` if (1) `S` refutes `(P.splitCNF n).toCNF` in
polynomial size `cRef * (n + 1) ^ kRef`, and (2) every `S`-refuted `SplitCNF` reduces via a
polynomial-size `MultiCircuit` to a slice of `P` of length `≤ cEnc * (S.size π + 1) ^ kEnc`. -/
structure IsCanonicalPairForCNF (S : CNFProofSystem) (P : DisjointNPVerifierPair) where
  cRef : Nat
  kRef : Nat
  poly_reflection : ∀ n : Nat,
    ∃ π : S.Proof (P.splitCNF n).toCNF, S.size π ≤ cRef * (n + 1) ^ kRef
  cEnc : Nat
  kEnc : Nat
  poly_split_reduce : ∀ {nA nB nZ : Nat} (F : SplitCNF nA nB nZ) (π : S.Proof F.toCNF),
    ∃ (m : Nat) (enc : MultiCircuit nZ m),
      enc.WellFormed ∧ m ≤ cEnc * (S.size π + 1) ^ kEnc ∧ enc.size ≤ cEnc * (S.size π + 1) ^ kEnc ∧
      (∀ z : Assignment nZ, (∃ x : Assignment nA, F.evalA x z = true) →
        ∃ wA : Assignment (P.witnessLenA m),
          (P.verifierA m).eval (concatAssign wA (enc.evalAssign z)) = true) ∧
      (∀ z : Assignment nZ, (∃ y : Assignment nB, F.evalB y z = true) →
        ∃ wB : Assignment (P.witnessLenB m),
          (P.verifierB m).eval (concatAssign wB (enc.evalAssign z)) = true)

private def composeMultiInterpC {n m : Nat} (enc : MultiCircuit n m) (I : InterpCircuit m) :
    InterpCircuit n :=
  let inWires : Fin m → InterpWire n := fun v =>
    enc.outputs.get ⟨v.val, by rw [enc.outputs_len]; exact v.isLt⟩
  let res := substMultiCircuit enc.gates inWires (interpToMulti I)
  { gates := res.gates, output := res.outputs.get ⟨0, by rw [res.outputs_len]; decide⟩ }

private theorem composeMultiInterpC_wf {n m : Nat} {enc : MultiCircuit n m} {I : InterpCircuit m}
    (hEnc : enc.WellFormed) (hI : I.WellFormed) : (composeMultiInterpC enc I).WellFormed := by
  let inWires : Fin m → InterpWire n := fun v =>
    enc.outputs.get ⟨v.val, by rw [enc.outputs_len]; exact v.isLt⟩
  have hRes := substMultiCircuit_wf (baseGates := enc.gates) (inWires := inWires)
    (C := interpToMulti I) hEnc.2 (fun v => hEnc.1 _ (List.getElem_mem _)) (interpToMulti_wf hI)
  exact ⟨hRes.1 _ (List.getElem_mem _), hRes.2⟩

private theorem composeMultiInterpC_eval {n m : Nat} {enc : MultiCircuit n m} {I : InterpCircuit m}
    (hEnc : enc.WellFormed) (hI : I.WellFormed) (z : Assignment n) :
    (composeMultiInterpC enc I).eval z = I.eval (enc.evalAssign z) := by
  let inWires : Fin m → InterpWire n := fun v =>
    enc.outputs.get ⟨v.val, by rw [enc.outputs_len]; exact v.isLt⟩
  have hEv := substMultiCircuit_evalAssign (baseGates := enc.gates) (inWires := inWires)
    (C := interpToMulti I) (fun v => hEnc.1 _ (List.getElem_mem _)) (interpToMulti_wf hI) z
  have hL : (composeMultiInterpC enc I).eval z =
      (substMultiCircuit enc.gates inWires (interpToMulti I)).evalAssign z ⟨0, Nat.zero_lt_one⟩ := rfl
  rw [hL, hEv, interpToMulti_evalAssign]
  rfl

private theorem composeMultiInterpC_size {n m : Nat} (enc : MultiCircuit n m) (I : InterpCircuit m) :
    (composeMultiInterpC enc I).size ≤ enc.size + m + I.size := by
  dsimp only [composeMultiInterpC, substMultiCircuit, InterpCircuit.size, MultiCircuit.size,
    interpToMulti]
  simp only [List.length_append, List.length_map, List.length_finRange]; omega

private theorem poly_comp_le (c k d e n m : Nat) (hm : m ≤ d * (n + 1) ^ e) :
    c * (m + 1) ^ k ≤ (c * (d + 1) ^ k + 1) * (n + 1) ^ (e * k) := by
  have hpos : 1 ≤ (n + 1) ^ e := Nat.pow_pos (Nat.succ_pos n)
  have hm1 : m + 1 ≤ (d + 1) * (n + 1) ^ e := by rw [Nat.add_mul, Nat.one_mul]; omega
  have hp1 : (m + 1) ^ k ≤ ((d + 1) * (n + 1) ^ e) ^ k := Nat.pow_le_pow_left hm1 k
  have hp2 : ((d + 1) * (n + 1) ^ e) ^ k = (d + 1) ^ k * (n + 1) ^ (e * k) := by
    rw [Nat.mul_pow, ← Nat.pow_mul]
  have hmul : c * (m + 1) ^ k ≤ c * ((d + 1) ^ k * (n + 1) ^ (e * k)) :=
    Nat.mul_le_mul_left c (hp2 ▸ hp1)
  rw [← Nat.mul_assoc] at hmul
  have hadd : c * (d + 1) ^ k * (n + 1) ^ (e * k) ≤ (c * (d + 1) ^ k + 1) * (n + 1) ^ (e * k) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  exact Nat.le_trans hmul hadd

/-- Polynomial feasible interpolation for `S` separates every `DisjointNPVerifierPair` whose
disjointness tautologies `(P.splitCNF n).toCNF` admit polynomial-size `S`-refutations. -/
theorem admitsPolyFeasibleInterpolation_implies_polySeparable {S : CNFProofSystem}
    (hFI : AdmitsPolyFeasibleInterpolation S) (P : DisjointNPVerifierPair) {cRef kRef : Nat}
    (hRef : ∀ n : Nat, ∃ π : S.Proof (P.splitCNF n).toCNF, S.size π ≤ cRef * (n + 1) ^ kRef) :
    PolySeparableDisjointPair P := by
  obtain ⟨cI, kI, hInt⟩ := hFI
  refine ⟨cI * (cRef + 1) ^ kI + 1, kRef * kI, fun n => ?_⟩
  obtain ⟨π, hπS⟩ := hRef n
  obtain ⟨I, hWF, hSz, hA, hB⟩ := hInt (P.splitCNF n) π
  refine ⟨I, ⟨hWF, fun z x hx => ?_, fun z y hy => ?_⟩,
    Nat.le_trans hSz (poly_comp_le cI kI cRef kRef n (S.size π) hπS)⟩
  · exact hA z ((circuitPairToSplitCNF_evalA_iff (P.verifierA n) (P.verifierB n) (P.wfA n) z).mpr
      ⟨x, hx⟩)
  · exact hB z ((circuitPairToSplitCNF_evalB_iff (P.verifierA n) (P.verifierB n) (P.wfB n) z).mpr
      ⟨y, hy⟩)

/-- **Feasible Interpolation ↔ Canonical-Pair Separability:**
For any `CNFProofSystem` `S` and any canonical `DisjointNPVerifierPair` `P` of `S`, `S` admits
polynomial feasible interpolation if and only if `P` is separable by polynomial-size Boolean
circuits (`PolySeparableDisjointPair P`). -/
theorem feasible_interpolation_iff_canonicalPair_separable (S : CNFProofSystem)
    (P : DisjointNPVerifierPair) (hCan : IsCanonicalPairForCNF S P) :
    AdmitsPolyFeasibleInterpolation S ↔ PolySeparableDisjointPair P := by
  constructor
  · intro hFI
    exact admitsPolyFeasibleInterpolation_implies_polySeparable hFI P hCan.poly_reflection
  · rintro ⟨cS, kS, hSep⟩
    let C := 2 * hCan.cEnc + (cS * (hCan.cEnc + 1) ^ kS + 1)
    let K := hCan.kEnc * (kS + 1)
    refine ⟨C, K, fun {nA nB nZ} F π => ?_⟩
    obtain ⟨m, enc, hEncWf, hmLe, hEncS, hMapA, hMapB⟩ := hCan.poly_split_reduce F π
    obtain ⟨I, ⟨hIWf, hIA, hIB⟩, hISz⟩ := hSep m
    refine ⟨composeMultiInterpC enc I, composeMultiInterpC_wf hEncWf hIWf, ?_, ?_, ?_⟩
    · have hPow1 : (S.size π + 1) ^ hCan.kEnc ≤ (S.size π + 1) ^ K :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [K]; rw [Nat.mul_succ]; omega)
      have hPow2 : (S.size π + 1) ^ (hCan.kEnc * kS) ≤ (S.size π + 1) ^ K :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp only [K]; rw [Nat.mul_succ]; omega)
      have hISz' : I.size ≤ (cS * (hCan.cEnc + 1) ^ kS + 1) * (S.size π + 1) ^ (hCan.kEnc * kS) :=
        Nat.le_trans hISz (poly_comp_le cS kS hCan.cEnc hCan.kEnc (S.size π) m hmLe)
      calc (composeMultiInterpC enc I).size
          ≤ enc.size + m + I.size := composeMultiInterpC_size enc I
        _ ≤ hCan.cEnc * (S.size π + 1) ^ K + hCan.cEnc * (S.size π + 1) ^ K +
            (cS * (hCan.cEnc + 1) ^ kS + 1) * (S.size π + 1) ^ K :=
            Nat.add_le_add
              (Nat.add_le_add (Nat.le_trans hEncS (Nat.mul_le_mul_left _ hPow1))
                (Nat.le_trans hmLe (Nat.mul_le_mul_left _ hPow1)))
              (Nat.le_trans hISz' (Nat.mul_le_mul_left _ hPow2))
        _ = C * (S.size π + 1) ^ K := by dsimp only [C]; ring
    · intro z hz
      rw [composeMultiInterpC_eval hEncWf hIWf z]
      obtain ⟨wA, hwA⟩ := hMapA z hz
      exact hIA (enc.evalAssign z) wA hwA
    · intro z hz
      rw [composeMultiInterpC_eval hEncWf hIWf z]
      obtain ⟨wB, hwB⟩ := hMapB z hz
      exact hIB (enc.evalAssign z) wB hwB

/-- Every `IsCanonicalPairForEFTFNP R P` is a special case of `IsCanonicalPairForCNF`. -/
def isCanonicalPairForCNF_of_efTFNP {R : PNP.ExtendedFregeTFNPWitnessing.CircuitTFNP}
    {P : DisjointNPVerifierPair} (h : IsCanonicalPairForEFTFNP R P) :
    IsCanonicalPairForCNF (efTFNPSystem R) P where
  cRef := h.cRef
  kRef := h.kRef
  poly_reflection := h.poly_reflection
  cEnc := h.cEnc
  kEnc := h.kEnc
  poly_split_reduce := h.poly_split_reduce

/-- General DAG Resolution admits polynomial feasible interpolation. -/
theorem dagRes_admitsPolyFeasibleInterpolation : AdmitsPolyFeasibleInterpolation dagResSystem :=
  ⟨3, 1, dagRes_admits_feasible_interpolation⟩

/-- Positive feasible-interpolation regime (`DAGRes`): every `DisjointNPVerifierPair` with
polynomial-size `DAGRes` refutations — in particular every canonical pair of `dagResSystem` — is
`P/poly`-separable. -/
theorem dagRes_canonicalPair_polySeparable (P : DisjointNPVerifierPair)
    (hCan : IsCanonicalPairForCNF dagResSystem P) : PolySeparableDisjointPair P :=
  (feasible_interpolation_iff_canonicalPair_separable dagResSystem P hCan).mp
    dagRes_admitsPolyFeasibleInterpolation

/-- Positive monotone real feasible-interpolation regime (`Cutting Planes`): every monotone
`SplitCNF` with a `cuttingPlanesSystem` refutation admits a polynomial-size monotone real
separating circuit. -/
theorem cuttingPlanes_monotone_separable {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (hPos : S.zPosOnlyInA) (π : cuttingPlanesSystem.Proof S.toCNF) :
    let I := PNP.PudlakRealMonotoneCore.extractCPRealInterpolant S π
    I.WellFormed ∧
    I.size ≤ max 1 (PNP.PudlakRealMonotoneCore.maxZLiterals S.clausesA) *
      cuttingPlanesSystem.size π + 1 ∧
    PNP.PudlakRealMonotoneCore.SeparatesMRC I
      (fun z => ∃ x : Assignment nA, S.evalA x z = true)
      (fun z => ∃ y : Assignment nB, S.evalB y z = true) :=
  PNP.PudlakRealMonotoneCore.cp_extracts_monotone_real_interpolant S hPos π

/-- Concrete Extended Frege / TFNP canonical pair equivalence instantiated via
`IsCanonicalPairForCNF`. -/
theorem wrp_ef_tfnp_canonicalPair_interpolation_equiv :
    Nonempty (IsCanonicalPairForCNF (efTFNPSystem wrpCircuitTFNP)
      (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair wrpCircuitTFNP)) ∧
    (AdmitsPolyFeasibleInterpolation (efTFNPSystem wrpCircuitTFNP) ↔
      PolySeparableDisjointPair
        (PNP.EFTFNPCanonicalPair.concreteEFTFNPCanonPair wrpCircuitTFNP)) := by
  have h := PNP.EFTFNPCanonicalPair.wrp_ef_tfnp_concrete_canon_pair_theorem
  exact ⟨⟨isCanonicalPairForCNF_of_efTFNP (Classical.choice h.1)⟩, h.2.1⟩

/-! ## Section 3: Uniform `canonicalPair V` → Feasible Interpolation & Diffie–Hellman Barrier -/

/-- Fixed-length (`8`-bit `encodeBody`) constant `Formula n` evaluating to `b` on every assignment. -/
def bitConstFormula (n : Nat) (b : Bool) : Formula n :=
  if b then .neg (.conj .falsum .falsum) else .conj .falsum (.neg .falsum)

private theorem bitConstFormula_eval (n : Nat) (b : Bool) (x : Assignment n) :
    (bitConstFormula n b).eval x = b := by
  cases b <;> rfl

/-- Zero-gate `InterpWire nZ` encoding of the `8`-bit `encodeBody (bitConstFormula nA (z k == s))`. -/
def bitConstWires {nZ : Nat} (k : Fin nZ) (s : Bool) : List (InterpWire nZ) :=
  [.lit k (!s), .lit k s, .lit k s, .const false, .const false, .lit k (!s), .const false,
   .const false]

private theorem bitConstWires_eval {nA nZ : Nat} (k : Fin nZ) (s : Bool) (z : Assignment nZ) :
    (bitConstWires k s).map (fun w => w.eval z []) =
      encodeBody (bitConstFormula nA (z k == s)) := by
  cases hzk : z k <;> cases s <;> simp [bitConstWires, InterpWire.eval, hzk, bitConstFormula,
    encodeBody]

/-- Substitute shared assignment `z` into a literal of a `SplitCNF nA nB nZ`, producing a fixed-size
`Formula nA`. -/
def substSplitLit {nA nB nZ : Nat} (l : Lit (nA + nB + nZ)) (z : Assignment nZ) : Formula nA :=
  if hA : l.var.val < nA then
    if l.sign then .var ⟨l.var.val, hA⟩ else .neg (.var ⟨l.var.val, hA⟩)
  else if hB : l.var.val < nA + nB then
    bitConstFormula nA (!l.sign)
  else
    bitConstFormula nA (z ⟨l.var.val - (nA + nB), by have := l.var.isLt; omega⟩ == l.sign)

private theorem substSplitLit_eval {nA nB nZ : Nat} (l : Lit (nA + nB + nZ))
    (x : Assignment nA) (z : Assignment nZ) :
    (substSplitLit l z).eval x = l.eval (splitAssign x (fun _ => false) z) := by
  dsimp only [substSplitLit, Lit.eval, splitAssign]
  by_cases hA : l.var.val < nA
  · simp only [hA, ↓reduceDIte]
    cases l.sign <;> cases hx : x ⟨l.var.val, hA⟩ <;> simp [Formula.eval, hx]
  · simp only [hA, ↓reduceDIte]
    by_cases hB : l.var.val < nA + nB
    · simp only [hB, ↓reduceDIte, bitConstFormula_eval]
      cases l.sign <;> rfl
    · simp only [hB, ↓reduceDIte, bitConstFormula_eval]

/-- Substitute `z` into a clause of a `SplitCNF nA nB nZ`. -/
def substSplitClause {nA nB nZ : Nat} (c : Clause (nA + nB + nZ)) (z : Assignment nZ) :
    Formula nA :=
  match c with
  | [] => .falsum
  | l :: ls => orFormula (substSplitLit l z) (substSplitClause ls z)

private theorem substSplitClause_eval {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (x : Assignment nA) (z : Assignment nZ) :
    (substSplitClause c z).eval x = c.eval (splitAssign x (fun _ => false) z) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [substSplitClause, eval_orFormula, substSplitLit_eval, ih, Clause.eval_cons]

/-- Substitute `z` into a CNF list of a `SplitCNF nA nB nZ`. -/
def substSplitCNF {nA nB nZ : Nat} (cs : CNF (nA + nB + nZ)) (z : Assignment nZ) : Formula nA :=
  match cs with
  | [] => .neg .falsum
  | c :: rest => .conj (substSplitClause c z) (substSplitCNF rest z)

private theorem substSplitCNF_eval {nA nB nZ : Nat} (cs : CNF (nA + nB + nZ))
    (x : Assignment nA) (z : Assignment nZ) :
    (substSplitCNF cs z).eval x = cs.eval (splitAssign x (fun _ => false) z) := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      simp only [substSplitCNF, Formula.eval, substSplitClause_eval, ih, CNF.eval, List.all_cons]

/-- Fixed-length `z`-substitution of the `A`-part of `S : SplitCNF nA nB nZ` into `Formula nA`. -/
def substSplitA {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ) : Formula nA :=
  substSplitCNF S.clausesA z

/-- `substSplitA S z` evaluates identically to `S.evalA x z` on every `x, z`. -/
theorem substSplitA_eval {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (x : Assignment nA) (z : Assignment nZ) :
    (substSplitA S z).eval x = S.evalA x z :=
  substSplitCNF_eval S.clausesA x z

/-- `encodeFormula (substSplitA S z)` is satisfiable iff `∃ x, S.evalA x z = true`. -/
theorem satWord_substSplitA_iff {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (z : Assignment nZ) :
    satWord (encodeFormula (substSplitA S z)) = true ↔
      ∃ x : Assignment nA, S.evalA x z = true := by
  rw [satWord_encodeFormula_iff]
  constructor <;> rintro ⟨x, hx⟩ <;> exact ⟨x, by simpa [substSplitA_eval] using hx⟩

private def substSplitLitWires {nA nB nZ : Nat} (l : Lit (nA + nB + nZ)) : List (InterpWire nZ) :=
  if hA : l.var.val < nA then
    (encodeBody (if l.sign then (.var ⟨l.var.val, hA⟩ : Formula nA)
      else .neg (.var ⟨l.var.val, hA⟩))).map .const
  else if hB : l.var.val < nA + nB then
    (encodeBody (bitConstFormula nA (!l.sign))).map .const
  else
    bitConstWires ⟨l.var.val - (nA + nB), by have := l.var.isLt; omega⟩ l.sign

private theorem map_eval_const {nZ : Nat} (z : Assignment nZ) :
    ∀ u : Word, (u.map (InterpWire.const (n := nZ))).map (fun w => w.eval z []) = u
  | [] => rfl
  | b :: t => by simp only [List.map_cons]; exact congrArg (List.cons b) (map_eval_const z t)

private theorem substSplitLitWires_eval {nA nB nZ : Nat} (l : Lit (nA + nB + nZ))
    (z : Assignment nZ) :
    (substSplitLitWires l).map (fun w => w.eval z []) = encodeBody (substSplitLit l z) := by
  dsimp only [substSplitLitWires, substSplitLit]
  by_cases hA : l.var.val < nA
  · simp only [hA, ↓reduceDIte]
    exact map_eval_const z _
  · simp only [hA, ↓reduceDIte]
    by_cases hB : l.var.val < nA + nB
    · simp only [hB, ↓reduceDIte]
      exact map_eval_const z _
    · simp only [hB, ↓reduceDIte]
      exact bitConstWires_eval _ _ z

private def substSplitClauseWires {nA nB nZ : Nat} :
    Clause (nA + nB + nZ) → List (InterpWire nZ)
  | [] => (encodeBody (.falsum : Formula nA)).map .const
  | l :: ls =>
      ([false, true, true, false, false, true].map .const) ++
        substSplitLitWires l ++ ([false, true].map .const) ++ substSplitClauseWires ls

private theorem substSplitClauseWires_eval {nA nB nZ : Nat} (c : Clause (nA + nB + nZ))
    (z : Assignment nZ) :
    (substSplitClauseWires c).map (fun w => w.eval z []) = encodeBody (substSplitClause c z) := by
  induction c with
  | nil => simp [substSplitClauseWires, substSplitClause, encodeBody, InterpWire.eval]
  | cons l ls ih =>
      simp only [substSplitClauseWires, substSplitClause, orFormula, encodeBody, List.map_append,
        List.map_map, substSplitLitWires_eval, ih, List.append_assoc]
      rfl

private def substSplitCNFWires {nA nB nZ : Nat} :
    CNF (nA + nB + nZ) → List (InterpWire nZ)
  | [] => (encodeBody (.neg .falsum : Formula nA)).map .const
  | c :: rest =>
      ([true, false].map .const) ++ substSplitClauseWires c ++ substSplitCNFWires rest

private theorem substSplitCNFWires_eval {nA nB nZ : Nat} (cs : CNF (nA + nB + nZ))
    (z : Assignment nZ) :
    (substSplitCNFWires cs).map (fun w => w.eval z []) = encodeBody (substSplitCNF cs z) := by
  induction cs with
  | nil => simp [substSplitCNFWires, substSplitCNF, encodeBody, InterpWire.eval]
  | cons c rest ih =>
      simp only [substSplitCNFWires, substSplitCNF, encodeBody, List.map_append,
        substSplitClauseWires_eval, ih, List.append_assoc]
      rfl

/-- Zero-gate `InterpWire nZ` sequence computing `encodeFormula (substSplitA S z)`. -/
def splitAFormulaWires {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) : List (InterpWire nZ) :=
  (unary nA).map .const ++ substSplitCNFWires S.clausesA

private theorem splitAFormulaWires_eval {nA nB nZ : Nat} (S : SplitCNF nA nB nZ)
    (z : Assignment nZ) :
    (splitAFormulaWires S).map (fun w => w.eval z []) = encodeFormula (substSplitA S z) := by
  simp only [splitAFormulaWires, encodeFormula, substSplitA, List.map_append,
    map_eval_const, substSplitCNFWires_eval]

/-- Zero-gate `InterpWire nZ` sequence computing the canonical-pair input
`pairWord (encodeFormula (substSplitA S z)) (List.replicate M true)`. -/
def splitAWordWires {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (M : Nat) : List (InterpWire nZ) :=
  (unary (splitAFormulaWires S).length).map .const ++
    splitAFormulaWires S ++ (List.replicate M true).map .const

/-- `splitAWordWires S M` evaluates on `z` to `pairWord (encodeFormula (substSplitA S z)) (1^M)`. -/
theorem splitAWordWires_eval {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (M : Nat)
    (z : Assignment nZ) :
    (splitAWordWires S M).map (fun w => w.eval z []) =
      pairWord (encodeFormula (substSplitA S z)) (List.replicate M true) := by
  have hlen : (encodeFormula (substSplitA S z)).length = (splitAFormulaWires S).length := by
    rw [← splitAFormulaWires_eval S z, List.length_map]
  simp only [splitAWordWires, pairWord, hlen, List.map_append, map_eval_const,
    splitAFormulaWires_eval]

private theorem splitAWordWires_no_gate {nA nB nZ : Nat} (S : SplitCNF nA nB nZ) (M : Nat) :
    ∀ w ∈ splitAWordWires S M, w.valid 0 = true := by
  have hlit : ∀ l : Lit (nA + nB + nZ), ∀ w ∈ substSplitLitWires l, w.valid 0 = true := by
    intro l w hw
    dsimp only [substSplitLitWires] at hw
    split at hw
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; rfl
    · split at hw
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; rfl
      · simp only [bitConstWires, List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hcl : ∀ c : Clause (nA + nB + nZ), ∀ w ∈ substSplitClauseWires c, w.valid 0 = true := by
    intro c
    induction c with
    | nil =>
        intro w hw; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; rfl
    | cons l ls ih =>
        intro w hw
        simp only [substSplitClauseWires, List.mem_append] at hw
        rcases hw with ((h1 | h2) | h3) | h4
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
        · exact hlit l w h2
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3; rfl
        · exact ih w h4
  have hcnf : ∀ cs : CNF (nA + nB + nZ), ∀ w ∈ substSplitCNFWires cs, w.valid 0 = true := by
    intro cs
    induction cs with
    | nil =>
        intro w hw; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hw; rfl
    | cons c rest ih =>
        intro w hw
        simp only [substSplitCNFWires, List.mem_append] at hw
        rcases hw with (h1 | h2) | h3
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
        · exact hcl c w h2
        · exact ih w h3
  intro w hw
  simp only [splitAWordWires, splitAFormulaWires, List.mem_append] at hw
  rcases hw with (h1 | (h2 | h3)) | h4
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; rfl
  · exact hcnf S.clausesA w h3
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h4; rfl

private def flipZeroWire {n : Nat} : InterpWire n → InterpWire n
  | .const b => .const (!b)
  | .lit v s => .lit v (!s)
  | .gate idx => .gate idx

private theorem flipZeroWire_valid {n bound : Nat} {w : InterpWire n} (hw : w.valid 0 = true) :
    (flipZeroWire w).valid bound = true := by
  cases w with
  | const _ => rfl
  | «lit» _ _ => rfl
  | gate idx => simp [InterpWire.valid] at hw

private theorem flipZeroWire_eval {n : Nat} {w : InterpWire n} (hw : w.valid 0 = true)
    (z : Assignment n) (vals : List Bool) :
    (flipZeroWire w).eval z vals = !(w.eval z vals) := by
  cases w with
  | const b => rfl
  | «lit» v s => cases hzv : z v <;> cases s <;> simp [flipZeroWire, InterpWire.eval, hzv]
  | gate idx => simp [InterpWire.valid] at hw

private def substInputWire {n N : Nat} (inWires : Fin N → InterpWire n) :
    InterpWire N → InterpWire n
  | .const b => .const b
  | .lit i true => inWires i
  | .lit i false => flipZeroWire (inWires i)
  | .gate idx => .gate idx

private def substInputGate {n N : Nat} (inWires : Fin N → InterpWire n) :
    InterpGate N → InterpGate n
  | .not w => .not (substInputWire inWires w)
  | .and l r => .and (substInputWire inWires l) (substInputWire inWires r)
  | .or l r => .or (substInputWire inWires l) (substInputWire inWires r)

private def substInputCircuit {n N : Nat} (inWires : Fin N → InterpWire n)
    (C : InterpCircuit N) : InterpCircuit n where
  gates := C.gates.map (substInputGate inWires)
  output := substInputWire inWires C.output

private theorem substInputWire_valid {n N bound : Nat} {inWires : Fin N → InterpWire n}
    (hIn : ∀ i, (inWires i).valid 0 = true) {w : InterpWire N} (hw : w.valid bound = true) :
    (substInputWire inWires w).valid bound = true := by
  cases w with
  | const _ => rfl
  | «lit» i s =>
      cases s
      · exact flipZeroWire_valid (hIn i)
      · exact InterpWire.valid_mono (Nat.zero_le bound) (hIn i)
  | gate _ => exact hw

private theorem substInputCircuit_wf {n N : Nat} {inWires : Fin N → InterpWire n}
    (hIn : ∀ i, (inWires i).valid 0 = true) {C : InterpCircuit N} (hWF : C.WellFormed) :
    (substInputCircuit inWires C).WellFormed := by
  refine ⟨?_, fun i hi => ?_⟩
  · simp only [substInputCircuit, List.length_map]
    exact substInputWire_valid hIn hWF.1
  · simp only [substInputCircuit, List.length_map] at hi
    simp only [substInputCircuit, List.getElem_map]
    have hg := hWF.2 i hi
    cases h : C.gates[i] with
    | not w => rw [h] at hg; exact substInputWire_valid hIn hg
    | and l r =>
        rw [h] at hg
        simp only [InterpGate.valid, Bool.and_eq_true] at hg
        simp only [substInputGate, InterpGate.valid, Bool.and_eq_true]
        exact ⟨substInputWire_valid hIn hg.1, substInputWire_valid hIn hg.2⟩
    | or l r =>
        rw [h] at hg
        simp only [InterpGate.valid, Bool.and_eq_true] at hg
        simp only [substInputGate, InterpGate.valid, Bool.and_eq_true]
        exact ⟨substInputWire_valid hIn hg.1, substInputWire_valid hIn hg.2⟩

private theorem substInputWire_eval {n N : Nat} {inWires : Fin N → InterpWire n}
    (hIn : ∀ i, (inWires i).valid 0 = true) (z : Assignment n) (vals : List Bool)
    (w : InterpWire N) :
    (substInputWire inWires w).eval z vals =
      w.eval (fun i => (inWires i).eval z []) vals := by
  have hval_indep : ∀ u : InterpWire n, u.valid 0 = true → u.eval z vals = u.eval z [] := by
    intro u hu
    cases u with
    | const _ => rfl
    | «lit» _ _ => rfl
    | gate _ => simp [InterpWire.valid] at hu
  cases w with
  | const _ => rfl
  | «lit» i s =>
      cases s
      · dsimp only [substInputWire]
        rw [flipZeroWire_eval (hIn i), hval_indep _ (hIn i)]
        show (!(inWires i).eval z []) = ((inWires i).eval z [] == false)
        cases (inWires i).eval z [] <;> rfl
      · dsimp only [substInputWire]
        rw [hval_indep _ (hIn i)]
        show (inWires i).eval z [] = ((inWires i).eval z [] == true)
        cases (inWires i).eval z [] <;> rfl
  | gate _ => rfl

private theorem substInputCircuit_eval {n N : Nat} {inWires : Fin N → InterpWire n}
    (hIn : ∀ i, (inWires i).valid 0 = true) (C : InterpCircuit N) (z : Assignment n) :
    (substInputCircuit inWires C).eval z = C.eval (fun i => (inWires i).eval z []) := by
  have hgates : ∀ (gs : List (InterpGate N)) (acc : List Bool),
      evalInterpGates z (gs.map (substInputGate inWires)) acc =
        evalInterpGates (fun i => (inWires i).eval z []) gs acc := by
    intro gs
    induction gs with
    | nil => intro acc; rfl
    | cons g gs ih =>
        intro acc
        simp only [List.map_cons, evalInterpGates, List.foldl_cons] at ih ⊢
        have hg : (substInputGate inWires g).eval z acc =
            g.eval (fun i => (inWires i).eval z []) acc := by
          cases g <;> simp [substInputGate, InterpGate.eval, substInputWire_eval hIn]
        rw [hg]; exact ih _
  simp only [substInputCircuit, InterpCircuit.eval, hgates, substInputWire_eval hIn]

/-- **Core Extraction Lemma:** any `OracleCircuit.Circuit` separating `canonicalPair V` at input
length `N = (splitAWordWires F M).length` yields a well-formed `InterpCircuit nZ` of size
`≤ C.gates.length + 1` interpolating `F` whenever every `B`-satisfiable `z` admits a `V`-proof of
`encodeFormula (substSplitA F z)` of length `≤ M`. -/
theorem canonicalPair_ppolySeparator_extracts_interpolant
    {V : CookReckhowVerifier} {nA nB nZ : Nat} (F : SplitCNF nA nB nZ) (M : Nat)
    (hRefB : ∀ z : Assignment nZ, (∃ y : Assignment nB, F.evalB y z = true) →
      ∃ pf : Word, pf.length ≤ M ∧ V.accepts (encodeFormula (substSplitA F z)) pf = true)
    {S : Word → Bool} (hSep : Separates (canonicalPair V) S)
    {C : OracleCircuit.Circuit} (hComp : ComputesSlice C S (splitAWordWires F M).length) :
    ∃ I : InterpCircuit nZ,
      I.WellFormed ∧ I.size ≤ C.gates.length + 1 ∧
      (∀ z : Assignment nZ, (∃ x : Assignment nA, F.evalA x z = true) → I.eval z = false) ∧
      (∀ z : Assignment nZ, (∃ y : Assignment nB, F.evalB y z = true) → I.eval z = true) := by
  obtain ⟨hCWF, hCvar, hCev⟩ := hComp
  let ws := splitAWordWires F M
  let inWires : Fin C.varCount → InterpWire nZ := fun i => ws[i.val]'(hCvar ▸ i.isLt)
  have hIn : ∀ i : Fin C.varCount, (inWires i).valid 0 = true := fun i =>
    splitAWordWires_no_gate F M _ (List.getElem_mem _)
  let IC : InterpCircuit C.varCount := oracleToInterp C
  have hIC_wf : IC.WellFormed := oracleToInterp_wf hCWF
  have hIC_sz : IC.size = C.gates.length := oracleToInterp_size C
  have hIC_ev : ∀ a : Assignment C.varCount, IC.eval a = S (List.ofFn a) := fun a => by
    rw [oracleToInterp_eval, hCev (List.ofFn a) (by simp [hCvar])]
  let baseI : InterpCircuit nZ := substInputCircuit inWires IC
  have hbase_wf : baseI.WellFormed := substInputCircuit_wf hIn hIC_wf
  obtain ⟨hNWF, hNsz, hNev⟩ := negateInterp_spec baseI hbase_wf
  refine ⟨negateInterp baseI, hNWF, ?_, fun z hzA => ?_, fun z hzB => ?_⟩
  · have hsz : baseI.size = IC.size := by simp [baseI, substInputCircuit, InterpCircuit.size]
    omega
  · set q := pairWord (encodeFormula (substSplitA F z)) (List.replicate M true)
    have hof : List.ofFn (fun i : Fin C.varCount => (inWires i).eval z []) = q := by
      dsimp only [q]
      rw [← splitAWordWires_eval F M z]
      apply List.ext_getElem (by simp [hCvar])
      intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_map, inWires]; rfl
    rw [hNev z, substInputCircuit_eval hIn IC z, hIC_ev, hof]
    have hsat : (canonicalPair V).L₀ q = true := by
      dsimp only [canonicalPair, canonSAT, q]
      rw [isPairWord_pairWord, fstWord_pairWord, Bool.true_and]
      exact (satWord_substSplitA_iff F z).mpr hzA
    rw [hSep.1 q hsat]; rfl
  · set q := pairWord (encodeFormula (substSplitA F z)) (List.replicate M true)
    have hof : List.ofFn (fun i : Fin C.varCount => (inWires i).eval z []) = q := by
      dsimp only [q]
      rw [← splitAWordWires_eval F M z]
      apply List.ext_getElem (by simp [hCvar])
      intro i hi1 hi2
      simp only [List.getElem_ofFn, List.getElem_map, inWires]; rfl
    rw [hNev z, substInputCircuit_eval hIn IC z, hIC_ev, hof]
    obtain ⟨pf, hpflen, hpfacc⟩ := hRefB z hzB
    have href : (canonicalPair V).L₁ q = true := by
      dsimp only [canonicalPair]
      rw [canonREF_eq_true_iff]
      dsimp only [q]
      refine ⟨isPairWord_pairWord _ _, pf, ?_, ?_⟩
      · simp [sndWord_pairWord, hpflen]
      · rw [fstWord_pairWord]; exact hpfacc
    rw [hSep.2 q href]; rfl

/-- A `CookReckhowVerifier` `V` simulates split restrictions of a `CNFProofSystem` `S` if every
`S`-refutation `π` of a `SplitCNF` `F` induces a polynomial length bound `M` (with total encoded
query length `(splitAWordWires F M).length ≤ c * (S.size π + 1) ^ k`) such that every `B`-valid
shared assignment `z` admits a `V`-proof of `encodeFormula (substSplitA F z)` of length `≤ M`. -/
def SimulatesSplitRestriction (V : CookReckhowVerifier) (S : CNFProofSystem) : Prop :=
  ∃ c k : Nat, ∀ {nA nB nZ : Nat} (F : SplitCNF nA nB nZ) (π : S.Proof F.toCNF),
    ∃ M : Nat,
      (splitAWordWires F M).length ≤ c * (S.size π + 1) ^ k ∧
      ∀ z : Assignment nZ, (∃ y : Assignment nB, F.evalB y z = true) →
        ∃ pf : Word, pf.length ≤ M ∧ V.accepts (encodeFormula (substSplitA F z)) pf = true

/-- **Uniform Canonical-Pair Separability Implies Feasible Interpolation:**
If a `CookReckhowVerifier` `V` simulates split restrictions of `S` and `canonicalPair V` is
`P/poly`-separable (`HasPPolyCanonicalSeparator V`), then `S` admits polynomial feasible
interpolation (`AdmitsPolyFeasibleInterpolation S`). -/
theorem hasPPolyCanonicalSeparator_implies_admitsPolyFeasibleInterpolation
    {V : CookReckhowVerifier} {S : CNFProofSystem}
    (hSim : SimulatesSplitRestriction V S) (hSep : HasPPolyCanonicalSeparator V) :
    AdmitsPolyFeasibleInterpolation S := by
  obtain ⟨cR, kR, hR⟩ := hSim
  obtain ⟨L, ⟨cS, kS, hCirc⟩, hLSep⟩ := hSep
  refine ⟨cS * (cR + 1) ^ kS + 2, kR * kS, fun {nA nB nZ} F π => ?_⟩
  obtain ⟨M, hNle, hRefB⟩ := hR F π
  obtain ⟨C, hClen, hComp⟩ := hCirc (splitAWordWires F M).length
  obtain ⟨I, hIWF, hIsz, hIA, hIB⟩ :=
    canonicalPair_ppolySeparator_extracts_interpolant F M hRefB hLSep hComp
  refine ⟨I, hIWF, ?_, hIA, hIB⟩
  have h1 : C.gates.length ≤ cS * ((splitAWordWires F M).length + 1) ^ kS :=
    Nat.le_trans (oracleCircuit_gates_length_le_encode C) hClen
  have h2 := poly_comp_le cS kS cR kR (S.size π) (splitAWordWires F M).length hNle
  have hpow : 1 ≤ (S.size π + 1) ^ (kR * kS) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h3 : (cS * (cR + 1) ^ kS + 1) * (S.size π + 1) ^ (kR * kS) + 1 ≤
      (cS * (cR + 1) ^ kS + 2) * (S.size π + 1) ^ (kR * kS) := by
    have hmul : (cS * (cR + 1) ^ kS + 2) * (S.size π + 1) ^ (kR * kS) =
        (cS * (cR + 1) ^ kS + 1) * (S.size π + 1) ^ (kR * kS) +
          (S.size π + 1) ^ (kR * kS) := by ring
    rw [hmul]; exact Nat.add_le_add_left hpow _
  omega

/-- Direct Diffie–Hellman split-restriction refutability property for a `CookReckhowVerifier` `V`. -/
def PolyRefutesDHSplit (V : CookReckhowVerifier) : Prop :=
  ∃ C_r d_r : Nat, ∀ {k m g idx : Nat},
    1 ≤ k → 2 ≤ m → m ≤ 2 ^ k → g < m → idx < k →
    ∃ M : Nat,
      (splitAWordWires (dhSplitCNF k m g idx) M).length ≤ C_r * (k + 2) ^ d_r ∧
      ∀ z : Assignment (2 * k), (∃ y, (dhSplitCNF k m g idx).evalB y z = true) →
        ∃ pf : Word, pf.length ≤ M ∧
          V.accepts (encodeFormula (substSplitA (dhSplitCNF k m g idx) z)) pf = true

private theorem dhPubXVal_dhPubAssign {k X Y : Nat} (hX : X < 2 ^ k) :
    dhPubXVal k (dhPubAssign k X Y) = X := by
  dsimp only [dhPubXVal, dhPubAssign]
  apply Nat.eq_of_testBit_eq; intro i; rw [testBit_finNatVal]
  by_cases hi : i < k
  · simp only [hi, ↓reduceDIte, ↓reduceIte]
  · simp only [hi, ↓reduceDIte]
    exact (Nat.testBit_eq_false_of_lt
      (Nat.lt_of_lt_of_le hX (Nat.pow_le_pow_right (by decide) (by omega)))).symm

private theorem dhPubYVal_dhPubAssign {k X Y : Nat} (hY : Y < 2 ^ k) :
    dhPubYVal k (dhPubAssign k X Y) = Y := by
  dsimp only [dhPubYVal, dhPubAssign]
  apply Nat.eq_of_testBit_eq; intro i; rw [testBit_finNatVal]
  by_cases hi : i < k
  · simp only [hi, ↓reduceDIte, show ¬(k + i < k) by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  · simp only [hi, ↓reduceDIte]
    exact (Nat.testBit_eq_false_of_lt
      (Nat.lt_of_lt_of_le hY (Nat.pow_le_pow_right (by decide) (by omega)))).symm

/-- Any `CookReckhowVerifier` `V` satisfying `PolyRefutesDHSplit V` cannot have a `P/poly`
canonical separator (nor be weakly automatizable) unless Diffie–Hellman bits are computable in
`P/poly`. -/
theorem polyRefutesDHSplit_ppolySeparator_breaks_dh {V : CookReckhowVerifier}
    (hDH : PolyRefutesDHSplit V) (hSep : HasPPolyCanonicalSeparator V) :
    DiffieHellmanBitComputableInPPoly := by
  obtain ⟨C_r, d_r, hRef⟩ := hDH
  obtain ⟨L, ⟨cS, kS, hCirc⟩, hLSep⟩ := hSep
  refine ⟨cS * (C_r + 1) ^ kS + 3, d_r * kS, fun {k m g idx} hk hm2 hmk hgm hidx => ?_⟩
  obtain ⟨M, hNle, hRefB⟩ := hRef hk hm2 hmk hgm hidx
  obtain ⟨C, hClen, hComp⟩ := hCirc (splitAWordWires (dhSplitCNF k m g idx) M).length
  obtain ⟨I, hIWF, hIsz, hIA, hIB⟩ :=
    canonicalPair_ppolySeparator_extracts_interpolant (dhSplitCNF k m g idx) M hRefB hLSep hComp
  obtain ⟨hNWF, hNsz, hNev⟩ := negateInterp_spec I hIWF
  refine ⟨negateInterp I, ⟨hNWF, fun a b ha hb => ?_⟩, ?_⟩
  · let X := (g ^ a) % m
    let Y := (g ^ b) % m
    have hX_lt := Nat.mod_lt (g ^ a) (by omega : 0 < m)
    have hY_lt := Nat.mod_lt (g ^ b) (by omega : 0 < m)
    let z := dhPubAssign k X Y
    have hzX : dhPubXVal k z = X := dhPubXVal_dhPubAssign (Nat.lt_of_lt_of_le hX_lt hmk)
    have hzY : dhPubYVal k z = Y := dhPubYVal_dhPubAssign (Nat.lt_of_lt_of_le hY_lt hmk)
    have hchar := dh_split_characterization hk hm2 hmk hgm hidx z
    have heqA : (dhPubYVal k z ^ a) % m = (g ^ (a * b)) % m := by
      rw [hzY, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm b a]
    have heqB : (dhPubXVal k z ^ b) % m = (g ^ (a * b)) % m := by
      rw [hzX, ← Nat.pow_mod, ← Nat.pow_mul]
    rw [hNev z]
    cases hbit : ((g ^ (a * b)) % m).testBit idx
    · rw [hIB z (hchar.2.mpr ⟨hzY ▸ hY_lt, hzX ▸ hX_lt, b, hb, hzY ▸ rfl, heqB.symm ▸ hbit⟩)]
      rfl
    · rw [hIA z (hchar.1.mpr ⟨hzX ▸ hX_lt, hzY ▸ hY_lt, a, ha, hzX ▸ rfl, heqA.symm ▸ hbit⟩)]
      rfl
  · have h1 : C.gates.length ≤ cS * ((splitAWordWires (dhSplitCNF k m g idx) M).length + 1) ^ kS :=
      Nat.le_trans (oracleCircuit_gates_length_le_encode C) hClen
    have h2 : cS * ((splitAWordWires (dhSplitCNF k m g idx) M).length + 1) ^ kS ≤
        (cS * (C_r + 1) ^ kS + 1) * (k + 2) ^ (d_r * kS) := by
      have := poly_comp_le cS kS C_r d_r (k + 1)
        (splitAWordWires (dhSplitCNF k m g idx) M).length (by simpa [Nat.add_assoc] using hNle)
      simpa [Nat.add_assoc] using this
    have hpow : 1 ≤ (k + 2) ^ (d_r * kS) := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have h3 : (cS * (C_r + 1) ^ kS + 1) * (k + 2) ^ (d_r * kS) + 2 ≤
        (cS * (C_r + 1) ^ kS + 3) * (k + 2) ^ (d_r * kS) := by
      have hmul : (cS * (C_r + 1) ^ kS + 3) * (k + 2) ^ (d_r * kS) =
          (cS * (C_r + 1) ^ kS + 1) * (k + 2) ^ (d_r * kS) + 2 * (k + 2) ^ (d_r * kS) := by ring
      rw [hmul]; omega
    omega

/-- **Bonet–Pitassi–Raz Canonical-Pair Non-Separability Barrier:**
Under `DiffieHellmanBitHardness`:
1. None of `dagFregeCNFSystem`, `treeFregeCNFSystem`, or `O(log n)`-depth `NC¹`-Frege admit
   polynomial feasible interpolation, and therefore none of their canonical
   `DisjointNPVerifierPair`s are `P/poly`-separable.
2. Any `CookReckhowVerifier` `V` that simulates split restrictions of `dagFregeCNFSystem`,
   `treeFregeCNFSystem`, or `logDepthFregeCNFSystem C₁ C₂` (or directly satisfies
   `PolyRefutesDHSplit V`) has neither a `P/poly` canonical separator nor weak automatizability.
3. Consequently, if any such verifier `V` exists, no optimal `CookReckhowVerifier` `U` has a
   `P/poly` canonical separator or is weakly automatizable. -/
theorem bonet_pitassi_raz_canonicalPair_barrier :
    ∃ C₁ C₂ : Nat,
      (DiffieHellmanBitHardness →
        (∀ P, IsCanonicalPairForCNF dagFregeCNFSystem P → ¬ PolySeparableDisjointPair P) ∧
        (∀ P, IsCanonicalPairForCNF treeFregeCNFSystem P → ¬ PolySeparableDisjointPair P) ∧
        (∀ P, IsCanonicalPairForCNF (logDepthFregeCNFSystem C₁ C₂) P →
          ¬ PolySeparableDisjointPair P)) ∧
      (DiffieHellmanBitHardness →
        ∀ V : CookReckhowVerifier,
          (SimulatesSplitRestriction V dagFregeCNFSystem ∨
           SimulatesSplitRestriction V treeFregeCNFSystem ∨
           SimulatesSplitRestriction V (logDepthFregeCNFSystem C₁ C₂) ∨
           PolyRefutesDHSplit V) →
          ¬ HasPPolyCanonicalSeparator V ∧ ¬ IsWeaklyAutomatizable V) ∧
      (DiffieHellmanBitHardness →
        (∃ V : CookReckhowVerifier,
          SimulatesSplitRestriction V dagFregeCNFSystem ∨
          SimulatesSplitRestriction V treeFregeCNFSystem ∨
          SimulatesSplitRestriction V (logDepthFregeCNFSystem C₁ C₂) ∨
          PolyRefutesDHSplit V) →
        ∀ U : CookReckhowVerifier, IsOptimalProofSystem U →
          ¬ HasPPolyCanonicalSeparator U ∧ ¬ IsWeaklyAutomatizable U) := by
  obtain ⟨C₁, C₂, _, _, _, _, hnc1_hard⟩ :=
    bonet_pitassi_raz_nc1_frege_non_interpolation_barrier
  have hV_no : DiffieHellmanBitHardness →
      ∀ V : CookReckhowVerifier,
        (SimulatesSplitRestriction V dagFregeCNFSystem ∨
         SimulatesSplitRestriction V treeFregeCNFSystem ∨
         SimulatesSplitRestriction V (logDepthFregeCNFSystem C₁ C₂) ∨
         PolyRefutesDHSplit V) →
        ¬ HasPPolyCanonicalSeparator V := by
    intro hHard V hSim hSep
    rcases hSim with hD | hT | hN | hDH
    · exact bonet_pitassi_raz_frege_non_interpolation_barrier.2 hHard
        (hasPPolyCanonicalSeparator_implies_admitsPolyFeasibleInterpolation hD hSep)
    · exact bonet_pitassi_raz_treeFrege_non_interpolation_barrier.2 hHard
        (hasPPolyCanonicalSeparator_implies_admitsPolyFeasibleInterpolation hT hSep)
    · exact hnc1_hard hHard
        (hasPPolyCanonicalSeparator_implies_admitsPolyFeasibleInterpolation hN hSep)
    · exact hHard (polyRefutesDHSplit_ppolySeparator_breaks_dh hDH hSep)
  refine ⟨C₁, C₂, ?_, ?_, ?_⟩
  · intro hHard
    refine ⟨fun P hCan hSep =>
        bonet_pitassi_raz_frege_non_interpolation_barrier.2 hHard
          ((feasible_interpolation_iff_canonicalPair_separable dagFregeCNFSystem P hCan).mpr hSep),
      fun P hCan hSep =>
        bonet_pitassi_raz_treeFrege_non_interpolation_barrier.2 hHard
          ((feasible_interpolation_iff_canonicalPair_separable treeFregeCNFSystem P hCan).mpr hSep),
      fun P hCan hSep =>
        hnc1_hard hHard
          ((feasible_interpolation_iff_canonicalPair_separable
            (logDepthFregeCNFSystem C₁ C₂) P hCan).mpr hSep)⟩
  · intro hHard V hSim
    have hno := hV_no hHard V hSim
    exact ⟨hno, fun hW => hno (hasPPolyCanonicalSeparator_of_weaklyAutomatizable hW)⟩
  · intro hHard ⟨V, hSim⟩ U hU
    have hnoU : ¬ HasPPolyCanonicalSeparator U := fun hSepU =>
      hV_no hHard V hSim (optimal_ppolySeparator_implies_all hU hSepU V)
    exact ⟨hnoU, fun hW => hnoU (hasPPolyCanonicalSeparator_of_weaklyAutomatizable hW)⟩

end PNP.CanonicalPairsInterpolationBridge
