import PNP.UniformOUHSynth

/-!
# Uniform `P/poly` Ceiling, Karp–Lipton Bridges, and Constructive Window Dichotomy for `OUP` and `OUH`

This module completes the `ECCC TR26-352` (Edward A. Hirsch, November 22, 2026) formalization
on uniform clocked `BinaryMachine.Program`s and `ClockedOracleMachine`s by bridging the
input-oblivious unambiguous hierarchy directly to `PNP.UniformOMCollapse` and
`PNP.BinarySATCodecBridge`:

1. **Section 1 — Uniform `P/poly` Ceiling for `OUP`, `OUH`, `OUH_•`, `OUM`, and `OGTD`:**
   - Compiles any tally-oracle language `InBM_P_Lang T L` (`InBM_Tally T`) into polynomial-size
     pure circuits (`inBM_P_Tally_implies_inPPoly`) via `sb_evalTallyTable`,
     `sbCompilePairDecider`, and `UniformOMCollapse.hardwireDagCircuit`.
   - Proves the unconditional `InPPoly` ceiling (`uniform_bm_ouh_ppoly_ceiling`) across all
     eleven classes in the uniform `OUP`/`OUH` lattice (`InBM_P_Clocked`, `InBM_SOUP`, `InBM_OUP`,
     `InBM_OUH`, `InBM_OUH_Bullet`, `InBM_OUM`, `InBM_OGTD_NP`, `InBM_P_OptP`,
     `InBM_OUGTD_ONP_coONP`, `InBM_OGTD_ONP`, `InBM_Tally_NP`) and blocks super-polynomial
     languages (`uniform_bm_ouh_ppoly_ceiling_blocks_superpoly`,
     `diagonalHardLang_outside_ouh_lattice`).
2. **Section 2 — Uniform Clocked Karp–Lipton and `satWordBin` Collapse Bridges:**
   - Establishes `SATCertificate.InNP BinarySATCodecBridge.satWordBin` (`inNP_satWordBin`) and
     transfers `UniformOMCollapse.uniform_bm_ultimate_karp_lipton_collapse_to_OM` across
     `BinarySATCodecBridge.inPPoly_satWordBin_iff_inPPoly_satWord`
     (`uniform_bm_satWordBin_karp_lipton_collapse`).
   - Proves that placement of either `SATCertificate.satWord` or `BinarySATCodecBridge.satWordBin`
     in any class of the `OUP`/`OUH`/`OUM`/`OGTD` lattice collapses `InBM_PH` into `InBM_OM`
     (`uniform_bm_ouh_karp_lipton_bridge`, `uniform_bm_np_in_ouh_collapses_ph`).
3. **Section 3 — Choice-Free Finite-Window Constructive `OUP`/`OUH` Dichotomy and Synthesis:**
   - Proves `choice_free_oup_window_circuit_dichotomy` strictly in `[propext, Quot.sound]` (zero
     `Classical.choice` in the kernel): for every `(c, k, N₀)`, `uniformOUPWindowCounterexample?`
     computably returns either an explicit `satWord` slice failure `l ∈ [N₀, M₀)` or an explicit
     circuit-family list `Cs` covering `[0, M₀)` together with `fixedTableDuelLang S₀` evading
     all `S₀`-bit circuits at `n₀ ≥ N₀`.
   - Proves `fixedTableDuelLang_inBM_P_Clocked` and lifts the window dichotomy to the full
     uniform clocked `BinaryMachine` hierarchy (`constructive_uniform_bm_oup_window_dichotomy`:
     `InBM_P_Clocked`, `InBM_SOUP`, `InBM_OUP`, `InBM_UP`, `InBM_ONP`, `InBM_OUH`,
     `InBM_OUH_Bullet`, `InBM_OM` + `satSelfReduceProg` certification).
   - Consolidates all results in `uniform_bm_hirsch_tr26_352_unified_synthesis`.

## Scope

Ordinary `P = NP`, `NP ⊆ P/poly`, and unconditional super-polynomial circuit lower bounds
remain open problems and are not asserted unconditionally.
-/

namespace PNP.UniformOUHKarpLipton

open PNP.OracleCircuit hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.KannanTheorem hiding Word
open PNP.SymmetricAlternationKannan hiding Word
open PNP.UniformOMCollapse hiding Word
open PNP.ClockedAlternationCore hiding Word
open PNP.ClockedAlternationHierarchy
open PNP.UniformOUP
open PNP.UniformOUHHierarchy
open PNP.UniformOUHCollapse
open PNP.UniformOUHMainTheorems
open PNP.UniformOUHTallyCollapse
open PNP.UniformOUHTallyClosure
open PNP.UniformOUHCanonicalCollapse
open PNP.UniformOUHCanonicalOptP
open PNP.UniformOUHCanonicalEquiv
open PNP.UniformOUHLooseOptP
open PNP.UniformOUHLooseOptPSound
open PNP.UniformOUHLooseCollapse
open PNP.UniformOUHLooseEvaluators
open PNP.UniformOUHLooseTreeExtract
open PNP.UniformOUHLooseEvalTrees
open PNP.UniformOUHLooseCertStep
open PNP.UniformOUHLooseCertCompile
open PNP.UniformOUHLooseMain
open PNP.UniformOUHLooseDecide
open PNP.UniformOUHSynth

/-! ## Section 1: Pure-DAG Circuit Extraction and Uniform `P/poly` Ceiling -/

section PPolyCeiling

private theorem evalGates_const_bits (z acc : Word) :
    ∀ bs : Word,
      OracleCircuit.evalGates emptyOracle z
        (bs.map fun b => if b then OracleCircuit.Gate.verum else OracleCircuit.Gate.falsum) acc =
        acc ++ bs
  | [] => by simp [OracleCircuit.evalGates]
  | b :: bs => by
      cases b <;>
        simp [OracleCircuit.evalGates, OracleCircuit.Gate.eval, evalGates_const_bits,
          List.append_assoc]

private theorem evalGates_dagRev_any (z init : Word) :
    ∀ gs : List BGate,
      OracleCircuit.evalGates emptyOracle z (gs.reverse.map bGateToGate) init =
        SATCertificate.evalDAG init gs
  | [] => rfl
  | g :: gs => by
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
        OracleCircuit.evalGates_append, evalGates_dagRev_any z init gs,
        OracleCircuit.evalGates, SATCertificate.evalDAG]
      rcases g with ⟨op, _, _⟩
      rcases op with _ | _ | _ | _ <;> rfl

private theorem hardwireDagCircuit_evalPure (n : Nat) (tail : Word) (gs : List BGate) (out : Nat)
    (z : Word) (hz : z.length = n) :
    evalPure (hardwireDagCircuit n tail gs out) z =
      SATCertificate.wireVal (SATCertificate.evalDAG (z ++ tail) gs) out := by
  have hinp :
      OracleCircuit.evalGates emptyOracle z ((List.range n).map OracleCircuit.Gate.input) [] = z := by
    rw [OracleCircuit.evalGates_inputs, ← hz]
    exact OracleCircuit.lookup_range z
  simp only [evalPure, OracleCircuit.evaluate, hardwireDagCircuit, OracleCircuit.evalGates_append,
    hinp, evalGates_const_bits, evalGates_dagRev_any]
  rfl

private theorem hardwireDagCircuit_wellFormed {n : Nat} {tail : Word} {gs : List BGate} {out : Nat}
    (hwf : SATCertificate.wfDAG (n + tail.length) gs) (hout : out < n + tail.length + gs.length) :
    (hardwireDagCircuit n tail gs out).WellFormed := by
  have hwf_rev : ∀ (gs' : List BGate), SATCertificate.wfDAG (n + tail.length) gs' →
      ∀ (j : Nat) (hj : j < gs'.length),
        (bGateToGate (gs'.reverse[j]'(by simp; exact hj))).valid n (n + tail.length + j) = true := by
    intro gs'
    induction gs' with
    | nil => intro _ _ hj; exact absurd hj (Nat.not_lt_zero _)
    | cons g tl ih =>
        rintro ⟨hwf_tl, hwf_g⟩ j hj
        simp only [List.reverse_cons]
        by_cases hlt : j < tl.length
        · rw [List.getElem_append_left (by simp; exact hlt)]
          exact ih hwf_tl j hlt
        · obtain rfl : j = tl.length := by simp at hj; omega
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_reverse, Nat.sub_self, List.getElem_singleton]
          rcases g with ⟨op, u, v⟩
          rcases op with _ | _ | _ | _
          · rfl
          · rfl
          · exact decide_eq_true hwf_g
          · exact decide_eq_true hwf_g
  refine ⟨by simp [hardwireDagCircuit]; omega, fun ⟨i, hi⟩ => ?_⟩
  simp only [hardwireDagCircuit, List.length_append, List.length_map, List.length_range,
    List.length_reverse] at hi ⊢
  by_cases h1 : i < n
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; exact h1)]
    simp [OracleCircuit.Gate.valid, h1]
  · by_cases h2 : i < n + tail.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range, List.getElem_map]
      cases tail[i - n]'(by omega) <;> rfl
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_map, List.length_range, List.getElem_map]
      have hsub : i - (n + tail.length) < gs.length := by omega
      have hvalid := hwf_rev gs hwf (i - (n + tail.length)) hsub
      simpa only [Nat.add_sub_of_le (Nat.not_lt.mp h2)] using hvalid

private theorem hardwireDagCircuit_pure (n : Nat) (tail : Word) (gs : List BGate) (out : Nat) :
    ∀ g ∈ (hardwireDagCircuit n tail gs out).gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us := by
  intro g hg us heq
  simp only [hardwireDagCircuit, List.mem_append, List.mem_map] at hg
  rcases hg with (⟨_, _, h⟩ | ⟨b, _, h⟩) | ⟨⟨op, _, _⟩, _, h⟩
  · rw [heq] at h; cases h
  · cases b <;> (rw [heq] at h; cases h)
  · rcases op with _ | _ | _ | _ <;> (rw [heq] at h; cases h)

private theorem pure_circuit_encode_le (C : OracleCircuit.Circuit) (hwfC : C.WellFormed)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) :
    (OracleCircuit.encode C).length ≤ 8 * (C.varCount + C.gates.length + 1) ^ 2 := by
  set n := C.varCount
  set N := n + C.gates.length
  have hgb : ∀ g ∈ C.gates, (OracleCircuit.encodeGate g).length ≤ 5 * (N + 1) := fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hg
    have hval := hwfC.2 ⟨i, hi⟩
    have hno := hpure C.gates[i] (List.getElem_mem hi)
    cases hgi : C.gates[i] with
    | falsum | verum => simp [OracleCircuit.encodeGate]; omega
    | input u | neg u | conj u v =>
        rw [hgi] at hval
        simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hval
        simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
          OracleCircuit.unary_length]
        omega
    | oracle us => exact absurd hgi (hno us)
  have hfm : ∀ xs : List OracleCircuit.Gate,
      (∀ g ∈ xs, (OracleCircuit.encodeGate g).length ≤ 5 * (N + 1)) →
      (OracleCircuit.encodeGates xs).length ≤ xs.length * (5 * (N + 1)) := fun xs => by
    induction xs with
    | nil => intro _; exact Nat.zero_le _
    | cons a tl ih =>
        intro h
        rw [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append, List.length_cons,
          Nat.succ_mul]
        have h1 := ih (fun g hg => h g (List.mem_cons_of_mem _ hg))
        rw [OracleCircuit.encodeGates] at h1
        have h2 := h a (List.mem_cons_self ..)
        omega
  have henc := hfm C.gates hgb
  have hsq : C.gates.length * (5 * (N + 1)) ≤ 5 * (N + 1) ^ 2 := by
    simpa only [Nat.pow_two, Nat.mul_left_comm] using
      Nat.mul_le_mul_right (5 * (N + 1)) (Nat.le_succ_of_le (Nat.le_add_left C.gates.length n))
  have h1sq : N + 1 ≤ (N + 1) ^ 2 := self_le_pow (by omega) (by decide)
  have hout' := hwfC.1
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary_length]
  omega

private theorem pure_circuit_poly_encode_le (C : OracleCircuit.Circuit) (C_g K_g n : Nat)
    (hwf : C.WellFormed) (hvc : C.varCount = n)
    (hpure : ∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us)
    (hgl : C.gates.length ≤ C_g * (n + 1) ^ K_g) :
    (OracleCircuit.encode C).length ≤ 8 * (C_g + 2) ^ 2 * (n + 1) ^ (2 * (K_g + 1)) := by
  have henc := pure_circuit_encode_le C hwf hpure
  have hN : C.varCount + C.gates.length + 1 ≤ (C_g + 2) * (n + 1) ^ (K_g + 1) := by
    have h1 : (n + 1) ^ K_g ≤ (n + 1) ^ (K_g + 1) := pow_le_pow_mono (by omega) (by omega)
    have h2 : n + 1 ≤ (n + 1) ^ (K_g + 1) := self_le_pow (by omega) (by omega)
    have h3 : (C_g + 2) * (n + 1) ^ (K_g + 1) =
        C_g * (n + 1) ^ (K_g + 1) + 2 * (n + 1) ^ (K_g + 1) := Nat.add_mul ..
    have h4 := Nat.mul_le_mul_left C_g h1
    rw [hvc]
    omega
  have hp := Nat.pow_le_pow_left hN 2
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (K_g + 1) 2] at hp
  exact Nat.le_trans henc (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 8 hp)

private theorem bm_pairPacket_slice_circuit (p : BinaryMachine.Program) (c_w k_w c_t k_t : Nat) :
    ∃ C_g K_g : Nat, ∀ (n : Nat) (tail : Word), tail.length ≤ c_w * (n + 1) ^ k_w →
      ∃ C : OracleCircuit.Circuit, C.gates.length ≤ C_g * (n + 1) ^ K_g ∧
        C.WellFormed ∧ C.varCount = n ∧
        (∀ g ∈ C.gates, ∀ us, g ≠ OracleCircuit.Gate.oracle us) ∧
        ∀ x : Word, x.length = n →
          evalPure C x =
            decide (BinaryMachine.evaluate p (pairPacket x tail)
              (bmClock c_t k_t (pairPacket x tail)) = some true) := by
  let A_q := 2 + c_w + 3
  let K_q := k_w + 1
  let B_T := c_t * A_q ^ k_t
  let K_T := k_t * K_q
  let B_S := p.length + 2 + c_w + B_T + 4
  let K_S := max (max 1 k_w) K_T
  refine ⟨1323 * B_S ^ 3 + c_w + 2, 3 * K_S, fun n tail htail => ?_⟩
  set T := c_t * (2 * n + tail.length + 3) ^ k_t
  set dag := SATCertificate.tableauDAG p (SATCertificate.unary n) (n + tail.length) T
  obtain ⟨hwf, hout, hdag_len, hdag_ev⟩ :=
    SATCertificate.tableauDAG_spec p (SATCertificate.unary n) (n + tail.length) T
  let C := hardwireDagCircuit n tail dag.1 dag.2
  have hwfC : C.WellFormed := hardwireDagCircuit_wellFormed hwf hout
  have hT_le : T ≤ B_T * (n + 1) ^ K_T := by
    have h1 : 2 * n + tail.length + 3 ≤ A_q * (n + 1) ^ K_q := by
      have hnq : n + 1 ≤ (n + 1) ^ K_q := self_le_pow (by omega) (by dsimp only [K_q]; omega)
      have hkq : (n + 1) ^ k_w ≤ (n + 1) ^ K_q :=
        pow_le_pow_mono (by omega) (by dsimp only [K_q]; omega)
      have h1q : 1 ≤ (n + 1) ^ K_q := Nat.one_le_pow _ _ (by omega)
      have hA : A_q * (n + 1) ^ K_q =
          2 * (n + 1) ^ K_q + c_w * (n + 1) ^ K_q + 3 * (n + 1) ^ K_q := by
        dsimp only [A_q]; ring
      have hcw := Nat.mul_le_mul_left c_w hkq
      omega
    have hp := Nat.pow_le_pow_left h1 k_t
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K_q k_t] at hp
    have := Nat.mul_le_mul_left c_t hp
    rwa [← Nat.mul_assoc] at this
  have hS_le : p.length + (SATCertificate.unary n).length + (n + tail.length) + T + 1 ≤
      B_S * (n + 1) ^ K_S := by
    have h1S : 1 ≤ (n + 1) ^ K_S := Nat.one_le_pow _ _ (by omega)
    have hnS : n + 1 ≤ (n + 1) ^ K_S := self_le_pow (by omega) (by dsimp only [K_S]; omega)
    have hkwS : (n + 1) ^ k_w ≤ (n + 1) ^ K_S :=
      pow_le_pow_mono (by omega) (by dsimp only [K_S]; omega)
    have hKTS : (n + 1) ^ K_T ≤ (n + 1) ^ K_S :=
      pow_le_pow_mono (by omega) (by dsimp only [K_S]; omega)
    have hpS := Nat.le_mul_of_pos_right p.length h1S
    have hcwS := Nat.mul_le_mul_left c_w hkwS
    have hBTS := Nat.mul_le_mul_left B_T hKTS
    have hB : B_S * (n + 1) ^ K_S =
        p.length * (n + 1) ^ K_S + 2 * (n + 1) ^ K_S + c_w * (n + 1) ^ K_S +
        B_T * (n + 1) ^ K_S + 4 * (n + 1) ^ K_S := by
      dsimp only [B_S]; ring
    simp only [SATCertificate.unary_length]
    omega
  have hdag_b : dag.1.length ≤ 1320 * (B_S * (n + 1) ^ K_S) ^ 3 :=
    Nat.le_trans hdag_len (Nat.mul_le_mul_left 1320 (Nat.pow_le_pow_left hS_le 3))
  have hgl : C.gates.length ≤ (1323 * B_S ^ 3 + c_w + 2) * (n + 1) ^ (3 * K_S) := by
    have h1S : 1 ≤ (n + 1) ^ (3 * K_S) := Nat.one_le_pow _ _ (by omega)
    have hnS : n + 1 ≤ (n + 1) ^ (3 * K_S) :=
      self_le_pow (by omega) (by dsimp only [K_S]; omega)
    have hkwS : (n + 1) ^ k_w ≤ (n + 1) ^ (3 * K_S) :=
      pow_le_pow_mono (by omega) (by dsimp only [K_S]; omega)
    have hcwS := Nat.mul_le_mul_left c_w hkwS
    have hBS3 : (B_S * (n + 1) ^ K_S) ^ 3 = B_S ^ 3 * (n + 1) ^ (3 * K_S) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm K_S 3]
    rw [hBS3] at hdag_b
    have hR : (1323 * B_S ^ 3 + c_w + 2) * (n + 1) ^ (3 * K_S) =
        1323 * (B_S ^ 3 * (n + 1) ^ (3 * K_S)) + c_w * (n + 1) ^ (3 * K_S) +
        2 * (n + 1) ^ (3 * K_S) := by
      ring
    simp only [C, hardwireDagCircuit, List.length_append, List.length_map, List.length_range,
      List.length_reverse]
    omega
  refine ⟨C, hgl, hwfC, rfl, hardwireDagCircuit_pure n tail dag.1 dag.2, fun x hx => ?_⟩
  rw [Bool.eq_iff_iff, hardwireDagCircuit_evalPure n tail dag.1 dag.2 x hx,
    hdag_ev (x ++ tail) (by simp [hx])]
  have hpp : SATCertificate.unary n ++ (x ++ tail) = pairPacket x tail := by
    simp [pairPacket, OptimalProofSystems.pairProof, hx, List.append_assoc]
  have hT_eq : T = bmClock c_t k_t (pairPacket x tail) := by
    have harg : 2 * n + tail.length + 3 = (2 * n + 1 + tail.length) + 2 := by omega
    simp only [T, bmClock, pairPacket, pairProof_length, hx, harg]
  rw [hpp, hT_eq, decide_eq_true_eq]

/-- Explicit zero-`LEM` compilation of any deterministic polynomial-time tally-oracle language (`P^T`
with `InBM_Tally T`) into non-uniform polynomial-size pure circuits (`InPPoly L`), obtained by
hardwiring the slice-wide tally truth table `tbl_n` into the compiled `sb_evalTallyTable`
evaluator. -/
theorem inBM_P_Tally_implies_inPPoly {T L : Word → Bool}
    (hT : InBM_Tally T) (hL : InBM_P_Lang T L) : InPPoly L := by
  rcases hL with ⟨M, hM⟩
  have hPV : PromiseValid T (fun q => !T q) T := fun q => ⟨id, fun h => by simpa using h⟩
  let rTbl : Fin 26 := ⟨13, by omega⟩
  let rScr : Fin 26 := ⟨15, by omega⟩
  let rTbl24 : Fin 26 := ⟨24, by omega⟩
  let decB : StackBlock 26 2 :=
    sbSeq1 (sbMoveWord 26 rTbl rTbl24 rScr)
      (sbSeq2 (sbEvalOracle M 1 (sbTallyLookup 1)) (sbRet 1) (sbRet 0))
  obtain ⟨CE, DE, hEv⟩ := sb_evalTallyTable M 1 (by omega)
  let fn : Word → Word → Bool := fun x tbl =>
    decide (M.eval
      (fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false) x =
      some true)
  obtain ⟨p_dec, cd, kd, hp_dec⟩ := sbCompilePairDecider 11 decB fn (CE + 12) (max DE 1)
    (fun x tbl => by
      let st0 : SBState 26 := fun i => if i.val = 12 then x else if i.val = 13 then tbl else []
      have emv := sb_moveWord (mkFin_ne' (by decide) : rTbl ≠ rTbl24)
        (mkFin_ne' (by decide) : rTbl ≠ rScr) (mkFin_ne' (by decide) : rTbl24 ≠ rScr) st0 rfl rfl
      let s1 := sbUpd (sbUpd st0 rTbl []) rTbl24 tbl
      have hs1_eq : sbUpd (sbUpd st0 rTbl []) rTbl24 (st0 rTbl) = s1 := rfl
      rw [hs1_eq] at emv
      have ev := hEv s1
        (fun r hr => by
          dsimp [s1, st0]
          rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl24]; omega)),
            sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl]; omega))]
          simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega])
        (fun r hr1 hr2 => by
          dsimp [s1, st0]
          rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl24]; omega))]
          by_cases h13 : r.val = 13
          · rw [show r = rTbl from Fin.ext h13, sbUpd_self]
          · rw [sbUpd_ne _ (fin_ne_of_val' (by dsimp [rTbl]; omega))]
            simp [show r.val ≠ 12 by omega, h13])
      have hs1_12 : s1 ⟨12, by omega⟩ = x := rfl
      have hs1_24 : s1 ⟨24, by omega⟩ = tbl := rfl
      rw [hs1_12, hs1_24] at ev
      set m := x.length + tbl.length + 2
      have hm1 : 1 ≤ m := by dsimp [m]; omega
      have hmD : m ≤ m ^ max DE 1 := by
        simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ max DE 1 by omega)
      have hce : CE * m ^ DE ≤ CE * m ^ max DE 1 :=
        Nat.mul_le_mul_left CE (Nat.pow_le_pow_right hm1 (le_max_left _ _))
      have h12 : 6 * (st0 rTbl).length + 4 + 1 ≤ 12 * m ^ max DE 1 := by
        have ht : (st0 rTbl).length = tbl.length := rfl
        rw [ht]
        exact le_trans (by dsimp [m]; omega) (Nat.mul_le_mul_left 12 hmD)
      have hfin : 6 * (st0 rTbl).length + 4 + (CE * m ^ DE + 1) ≤ (CE + 12) * m ^ max DE 1 := by
        have : (CE + 12) * m ^ max DE 1 = CE * m ^ max DE 1 + 12 * m ^ max DE 1 := by ring
        linarith only [hce, h12, this]
      change SB (sbEvalOracle M 1 (sbTallyLookup 1)) s1
        (if fn x tbl = true then 0 else 1) s1 (CE * m ^ DE) at ev
      cases hfn : fn x tbl with
      | false =>
          rw [hfn] at ev
          exact ⟨s1, sb_weaken (sb_seq1 emv (sb_seq2_1 ev (sb_ret (0 : Fin 2) s1))) hfin⟩
      | true =>
          rw [hfn] at ev
          exact ⟨s1, sb_weaken (sb_seq1 emv (sb_seq2_0 ev (sb_ret (1 : Fin 2) s1))) hfin⟩)
  obtain ⟨C_g, K_g, hC⟩ := bm_pairPacket_slice_circuit p_dec (M.cL + 1) M.kL cd kd
  refine ⟨8 * (C_g + 2) ^ 2, 2 * (K_g + 1), fun n => ?_⟩
  let Q := (M.cL + 1) * (n + 1) ^ M.kL
  let tbl : Word := (List.range Q).map (fun r => T (List.replicate r true))
  have htbl_len : tbl.length ≤ (M.cL + 1) * (n + 1) ^ M.kL := by
    simp [tbl, Q]
  obtain ⟨C, hgl, hwf, hvc, hpure, hev⟩ := hC n tbl htbl_len
  refine ⟨C, pure_circuit_poly_encode_le C C_g K_g n hwf hvc hpure hgl, hwf, hvc, fun x hx => ?_⟩
  rw [hev x hx, hp_dec x tbl]
  have hagree : ∀ q : Word, q.length ≤ M.maxQueryLen x →
      (decide (q = List.replicate q.length true) && tbl.getD q.length false) = T q := by
    intro q hq
    have hltQ : q.length < Q := by
      simp only [ClockedOracleMachine.maxQueryLen, hx] at hq
      have h1 : 1 ≤ (n + 1) ^ M.kL := Nat.one_le_pow _ _ (by omega)
      have h2 : (M.cL + 1) * (n + 1) ^ M.kL = M.cL * (n + 1) ^ M.kL + (n + 1) ^ M.kL := by ring
      omega
    by_cases hrep : q = List.replicate q.length true
    · rw [decide_eq_true hrep, Bool.true_and]
      have hget : tbl.getD q.length false = T (List.replicate q.length true) := by
        simp only [tbl, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hltQ,
          Option.map_some, Option.getD_some]
      rw [hget, ← hrep]
    · rw [decide_eq_false hrep, Bool.false_and]
      cases hTq : T q with
      | false => rfl
      | true => obtain ⟨m, rfl⟩ := hT q hTq; simp at hrep
  have heq := (ClockedOracleMachine.eval_eq_of_agree M x hagree).1
  simp only [fn, heq, hM T hPV x]
  cases L x <;> rfl

/-- Uniform inclusion `InBM_OUH ⊆ InPPoly` (zero-`LEM`): combines `TR26-352` Theorem 4.1
(`OUH ⊆ P^{TALLY ∩ NP}`) with `inBM_P_Tally_implies_inPPoly`. -/
theorem inBM_OUH_implies_inPPoly {L : Word → Bool} (hL : InBM_OUH L) : InPPoly L := by
  obtain ⟨T, hT, hPT⟩ := thm_4_1_ouh_subset_p_tally_np hL
  exact inBM_P_Tally_implies_inPPoly hT.1 hPT

/-- Uniform inclusion `InBM_OUM ⊆ InPPoly` (zero-`LEM`) via `OUM ⊆ OM ⊆ P/poly`. -/
theorem inBM_OUM_implies_inPPoly {L : Word → Bool} (hL : InBM_OUM L) : InPPoly L :=
  inBM_OM_implies_inPPoly (inBM_OUM_subset_inBM_OM hL)

/-- Uniform inclusion `InBM_OUH_Bullet ⊆ InPPoly` (zero-`LEM`) via `OUH_• ⊆ OUM ⊆ OM ⊆ P/poly`. -/
theorem inBM_OUH_Bullet_implies_inPPoly {L : Word → Bool} (hL : InBM_OUH_Bullet L) : InPPoly L :=
  inBM_OUM_implies_inPPoly (cor_5_3_ouh_bullet_subset_oum_and_p_onp hL).1

/-- Uniform inclusion `InBM_OGTD_NP ⊆ InBM_OM` (zero-`LEM`) via Corollary 3.2 and `OUM ⊆ OM`. -/
theorem inBM_OGTD_NP_implies_inBM_OM {L : Word → Bool} (hL : InBM_OGTD_NP L) : InBM_OM L := by
  have h1 := (cor_3_2_ogtd_np_eq_p_optp L).1.mp hL
  have h2 := (cor_3_2_ogtd_np_eq_p_optp L).2.1.mp h1
  exact inBM_OUM_subset_inBM_OM (inBM_OUGTD_ONP_coONP_implies_inBM_OUM h2)

/-- Uniform inclusion `InBM_OGTD_NP ⊆ InPPoly` (zero-`LEM`). -/
theorem inBM_OGTD_NP_implies_inPPoly {L : Word → Bool} (hL : InBM_OGTD_NP L) : InPPoly L :=
  inBM_OM_implies_inPPoly (inBM_OGTD_NP_implies_inBM_OM hL)

/-- Uniform inclusion `InBM_P_OptP ⊆ InPPoly` (zero-`LEM`). -/
theorem inBM_P_OptP_implies_inPPoly {L : Word → Bool} (hL : InBM_P_OptP L) : InPPoly L :=
  inBM_OGTD_NP_implies_inPPoly ((cor_3_2_ogtd_np_eq_p_optp L).1.mpr hL)

/-- Uniform inclusion `InBM_OUGTD_ONP_coONP ⊆ InPPoly` (zero-`LEM`). -/
theorem inBM_OUGTD_ONP_coONP_implies_inPPoly {L : Word → Bool} (hL : InBM_OUGTD_ONP_coONP L) :
    InPPoly L :=
  inBM_OUM_implies_inPPoly (inBM_OUGTD_ONP_coONP_implies_inBM_OUM hL)

/-- Uniform inclusion `InBM_OGTD_ONP ⊆ InPPoly` (zero-`LEM`). -/
theorem inBM_OGTD_ONP_implies_inPPoly {L : Word → Bool} (hL : InBM_OGTD_ONP L) : InPPoly L :=
  inBM_OGTD_NP_implies_inPPoly (inBM_OGTD_ONP_implies_inBM_OGTD_NP hL)

/-- Every uniform clocked `P` language lies at level `0` of `InBM_OUH`. -/
theorem inBM_P_Clocked_implies_inBM_OUH {L : Word → Bool} (hL : InBM_P_Clocked L) : InBM_OUH L :=
  ⟨0, hL⟩

/-- Every uniform clocked `P` language lies at level `0` of `InBM_OUH_Bullet`. -/
theorem inBM_P_Clocked_implies_inBM_OUH_Bullet {L : Word → Bool} (hL : InBM_P_Clocked L) :
    InBM_OUH_Bullet L := by
  rcases hL with ⟨p, ct, kt, hp⟩
  refine ⟨0, fun q => by cases hq : L q <;> simp [hq], p, ct, kt, fun q => ?_⟩
  exact ⟨fun h => by rw [hp q, h], fun h => by
    rw [hp q]; cases hq : L q <;> simp_all⟩

private theorem falseLang_inBM_P_Clocked : InBM_P_Clocked (fun _ : Word => false) := by
  obtain ⟨p, ct, kt, hp⟩ := sbCompileDecider 0 (sbRet 0) (fun _ => false) 1 0 (fun x => by
    let st0 : SBState 15 := fun i => if i.val = 12 then x else []
    refine ⟨st0, ?_⟩
    simpa using sb_ret (0 : Fin 2) st0)
  exact ⟨p, ct, kt, hp⟩

/-- Every `InBM_OUP` language lies at level `1` of the language-oracle hierarchy `InBM_OUH`. -/
theorem inBM_OUP_implies_inBM_OUH {L : Word → Bool} (hL : InBM_OUP L) : InBM_OUH L := by
  rcases hL with ⟨p, cw, kw, ct, kt, hOUP⟩
  obtain ⟨M, hM⟩ := clockedProgramToIgnoreOracle p ct kt
  refine ⟨1, fun _ => false, falseLang_inBM_P_Clocked,
    fun q => by cases hq : L q <;> simp [hq], M, cw, kw, fun n => ?_⟩
  obtain ⟨w, hw, hx⟩ := hOUP n
  refine ⟨w, hw, fun x hxn O _ => ⟨fun hLx => ⟨?_, fun w' hw' hne => ?_⟩, fun hLx w' hw' => ?_⟩⟩
  · rw [hM O (pairPacket x w), (hx x hxn).1 hLx |>.1]; rfl
  · rw [hM O (pairPacket x w'), (hx x hxn).1 hLx |>.2 w' hw' hne]; rfl
  · have hLf : L x = false := by cases h : L x <;> simp_all
    rw [hM O (pairPacket x w'), (hx x hxn).2 hLf w' hw']; rfl

/-- Every `InBM_OUP` language lies at level `1` of the loose promise hierarchy `InBM_OUH_Bullet`. -/
theorem inBM_OUP_implies_inBM_OUH_Bullet {L : Word → Bool} (hL : InBM_OUP L) :
    InBM_OUH_Bullet L := by
  rcases hL with ⟨p, cw, kw, ct, kt, hOUP⟩
  obtain ⟨M, hM⟩ := clockedProgramToIgnoreOracle p ct kt
  obtain ⟨pF, ctF, ktF, hpF⟩ := falseLang_inBM_P_Clocked
  have hprP : InBM_prP (fun _ : Word => false) (fun _ : Word => true) :=
    ⟨fun _ h => Bool.noConfusion h.1, pF, ctF, ktF,
      fun q => ⟨fun h => Bool.noConfusion h, fun _ => hpF q⟩⟩
  refine ⟨1, fun _ => false, fun _ => true, hprP,
    fun q => by cases hq : L q <;> simp [hq], M, cw, kw, fun n => ?_⟩
  obtain ⟨w, hw, hx⟩ := hOUP n
  refine ⟨w, hw, fun x hxn O _ => ⟨fun hLx => ⟨?_, fun w' hw' hne => ?_⟩, fun hLx w' hw' => ?_⟩⟩
  · rw [hM O (pairPacket x w), (hx x hxn).1 hLx |>.1]; rfl
  · rw [hM O (pairPacket x w'), (hx x hxn).1 hLx |>.2 w' hw' hne]; rfl
  · have hLf : L x = false := by cases h : L x <;> simp_all
    rw [hM O (pairPacket x w'), (hx x hxn).2 hLf w' hw']; rfl

/-- **Unconditional Uniform `P/poly` Ceiling for `ECCC TR26-352` (zero-`LEM`)**:
every class in the uniform clocked `BinaryMachine` `OUP`/`OUH`/`OUH_•`/`OUM`/`OGTD` lattice
is unconditionally contained in `ConstructiveKarpLipton.InPPoly`. -/
theorem uniform_bm_ouh_ppoly_ceiling (L : Word → Bool) :
    (InBM_P_Clocked L → InPPoly L) ∧
    (InBM_SOUP L → InPPoly L) ∧
    (InBM_OUP L → InPPoly L) ∧
    (InBM_OUH L → InPPoly L) ∧
    (InBM_OUH_Bullet L → InPPoly L) ∧
    (InBM_OUM L → InPPoly L) ∧
    (InBM_OGTD_NP L → InPPoly L) ∧
    (InBM_P_OptP L → InPPoly L) ∧
    (InBM_OUGTD_ONP_coONP L → InPPoly L) ∧
    (InBM_OGTD_ONP L → InPPoly L) ∧
    (InBM_Tally_NP L → InPPoly L) :=
  ⟨fun h => inP_implies_inPPoly ((inBM_P_Clocked_iff_inP L).mp h),
   fun h => (inBM_OUP_implies_om_lattice ((inBM_SOUP_iff_inBM_OUP_and_coOUP L).mp h).1).2.2.2.2.2,
   fun h => (inBM_OUP_implies_om_lattice h).2.2.2.2.2,
   inBM_OUH_implies_inPPoly,
   inBM_OUH_Bullet_implies_inPPoly,
   inBM_OUM_implies_inPPoly,
   inBM_OGTD_NP_implies_inPPoly,
   inBM_P_OptP_implies_inPPoly,
   inBM_OUGTD_ONP_coONP_implies_inPPoly,
   inBM_OGTD_ONP_implies_inPPoly,
   fun h => inBM_ONP_implies_inPPoly (inBM_Tally_NP_implies_inBM_ONP h)⟩

/-- **Ceiling Barrier Corollary**: no language outside `InPPoly` can belong to any class in the
uniform clocked `BinaryMachine` `OUP`/`OUH`/`OUH_•`/`OUM`/`OGTD` lattice. -/
theorem uniform_bm_ouh_ppoly_ceiling_blocks_superpoly {L : Word → Bool} (hnot : ¬InPPoly L) :
    ¬InBM_P_Clocked L ∧ ¬InBM_SOUP L ∧ ¬InBM_OUP L ∧ ¬InBM_OUH L ∧ ¬InBM_OUH_Bullet L ∧
    ¬InBM_OUM L ∧ ¬InBM_OGTD_NP L ∧ ¬InBM_P_OptP L ∧ ¬InBM_OUGTD_ONP_coONP L ∧
    ¬InBM_OGTD_ONP L ∧ ¬InBM_Tally_NP L :=
  let c := uniform_bm_ouh_ppoly_ceiling L
  ⟨fun h => hnot (c.1 h), fun h => hnot (c.2.1 h), fun h => hnot (c.2.2.1 h),
   fun h => hnot (c.2.2.2.1 h), fun h => hnot (c.2.2.2.2.1 h), fun h => hnot (c.2.2.2.2.2.1 h),
   fun h => hnot (c.2.2.2.2.2.2.1 h), fun h => hnot (c.2.2.2.2.2.2.2.1 h),
   fun h => hnot (c.2.2.2.2.2.2.2.2.1 h), fun h => hnot (c.2.2.2.2.2.2.2.2.2.1 h),
   fun h => hnot (c.2.2.2.2.2.2.2.2.2.2 h)⟩

/-- Concrete unconditional barrier witness: `ConstructiveKarpLipton.diagonalHardLang` lies outside
every class of the uniform clocked `OUP`/`OUH`/`OUH_•`/`OUM`/`OGTD` lattice (zero-`LEM`). -/
theorem diagonalHardLang_outside_ouh_lattice :
    ¬InBM_P_Clocked diagonalHardLang ∧ ¬InBM_SOUP diagonalHardLang ∧
    ¬InBM_OUP diagonalHardLang ∧ ¬InBM_OUH diagonalHardLang ∧
    ¬InBM_OUH_Bullet diagonalHardLang ∧ ¬InBM_OUM diagonalHardLang ∧
    ¬InBM_OGTD_NP diagonalHardLang ∧ ¬InBM_P_OptP diagonalHardLang ∧
    ¬InBM_OUGTD_ONP_coONP diagonalHardLang ∧ ¬InBM_OGTD_ONP diagonalHardLang ∧
    ¬InBM_Tally_NP diagonalHardLang :=
  uniform_bm_ouh_ppoly_ceiling_blocks_superpoly diagonalHardLang_not_inPPoly

end PPolyCeiling

/-! ## Section 2: Uniform Clocked Karp–Lipton and `satWordBin` Collapse Bridges -/

section KarpLiptonBridge

/-- Binary-indexed CNF satisfiability `BinarySATCodecBridge.satWordBin` belongs unconditionally to
`SATCertificate.InNP` via `BinarySATCodecBridge.polyTimeReduces_satWordBin_satWord`. -/
theorem inNP_satWordBin : SATCertificate.InNP BinarySATCodecBridge.satWordBin :=
  inNP_of_polyTimeReduces BinarySATCodecBridge.polyTimeReduces_satWordBin_satWord inNP_satWord

/-- Uniform clocked `BinaryMachine` `P` equivalence between `satWordBin` and `satWord`, together
with inclusion into `InBM_SOUP`, `InBM_OUP`, `InBM_OUH`, and `InBM_OUH_Bullet`. -/
theorem inBM_P_Clocked_satWordBin_iff :
    (InBM_P_Clocked BinarySATCodecBridge.satWordBin ↔
      InBM_P_Clocked SATCertificate.satWord) ∧
    (InBM_P_Clocked BinarySATCodecBridge.satWordBin →
      InBM_SOUP BinarySATCodecBridge.satWordBin ∧
      InBM_OUP BinarySATCodecBridge.satWordBin ∧
      InBM_OUH BinarySATCodecBridge.satWordBin ∧
      InBM_OUH_Bullet BinarySATCodecBridge.satWordBin) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [inBM_P_Clocked_iff_inP, inBM_P_Clocked_iff_inP]
    exact BinarySATCodecBridge.inP_satWordBin_iff_inP_satWord
  · have hOUP := inBM_P_Clocked_implies_inBM_OUP h
    have hSOUP := (oup_containment_lattice BinarySATCodecBridge.satWordBin).1 h
    exact ⟨hSOUP, hOUP, inBM_P_Clocked_implies_inBM_OUH h,
      inBM_P_Clocked_implies_inBM_OUH_Bullet h⟩

/-- **Uniform `BinaryMachine` Karp–Lipton Collapse from Binary-Indexed SAT (`satWordBin`)**:
if `BinarySATCodecBridge.satWordBin ∈ InPPoly`, then `SATCertificate.satWord ∈ InPPoly`, both
`satWord` and `satWordBin` belong to `InBM_ONP` and `InBM_OM`, `SATCertificate.InNP ⊆ InBM_ONP`,
and the entire uniform polynomial hierarchy `InBM_PH` collapses into `InBM_OM` (zero-`LEM`). -/
theorem uniform_bm_satWordBin_karp_lipton_collapse
    (h_sat : InPPoly BinarySATCodecBridge.satWordBin) :
    InPPoly SATCertificate.satWord ∧
    InBM_ONP SATCertificate.satWord ∧
    InBM_ONP BinarySATCodecBridge.satWordBin ∧
    InBM_OM SATCertificate.satWord ∧
    InBM_OM BinarySATCodecBridge.satWordBin ∧
    (∀ L : Word → Bool, SATCertificate.InNP L → InBM_ONP L) ∧
    (∀ L : Word → Bool, KannanTheorem.InBM_Sigma2P L → InBM_OM L) ∧
    (∀ L : Word → Bool, KannanTheorem.InBM_Pi2P L → InBM_OM L) ∧
    (∀ L : Word → Bool, InBM_PH L → InBM_OM L) := by
  have hU : InPPoly SATCertificate.satWord :=
    BinarySATCodecBridge.inPPoly_satWordBin_iff_inPPoly_satWord.mp h_sat
  have hKL := uniform_bm_ultimate_karp_lipton_collapse_to_OM hU
  have hBinONP : InBM_ONP BinarySATCodecBridge.satWordBin := hKL.2.2.1 _ inNP_satWordBin
  exact ⟨hU, hKL.1, hBinONP, hKL.2.1, inBM_ONP_implies_inBM_OM hBinONP,
    hKL.2.2.1, hKL.2.2.2.1, hKL.2.2.2.2.1, hKL.2.2.2.2.2⟩

/-- **Uniform Clocked Unambiguous-Oblivious Karp–Lipton Collapse Bridge**:
if either `SATCertificate.satWord` or `BinarySATCodecBridge.satWordBin` belongs to ANY class of
the `ECCC TR26-352` input-oblivious unambiguous hierarchy (`OUP`, `SOUP`, `OUH`, `OUH_•`, `OUM`,
`OGTD[NP]`, or `P/OptP`), then both `satWord` and `satWordBin` admit polynomial-size pure
circuits (`InPPoly`) and the entire uniform polynomial hierarchy `InBM_PH` collapses into
`InBM_OM` (with `SATCertificate.InNP ⊆ InBM_ONP`). -/
theorem uniform_bm_ouh_karp_lipton_bridge
    (h :
      (InBM_OUP SATCertificate.satWord ∨ InBM_SOUP SATCertificate.satWord ∨
        InBM_OUH SATCertificate.satWord ∨ InBM_OUH_Bullet SATCertificate.satWord ∨
        InBM_OUM SATCertificate.satWord ∨ InBM_OGTD_NP SATCertificate.satWord ∨
        InBM_P_OptP SATCertificate.satWord) ∨
      (InBM_OUP BinarySATCodecBridge.satWordBin ∨ InBM_SOUP BinarySATCodecBridge.satWordBin ∨
        InBM_OUH BinarySATCodecBridge.satWordBin ∨ InBM_OUH_Bullet BinarySATCodecBridge.satWordBin ∨
        InBM_OUM BinarySATCodecBridge.satWordBin ∨ InBM_OGTD_NP BinarySATCodecBridge.satWordBin ∨
        InBM_P_OptP BinarySATCodecBridge.satWordBin)) :
    InPPoly SATCertificate.satWord ∧
    InPPoly BinarySATCodecBridge.satWordBin ∧
    (∀ L : Word → Bool, SATCertificate.InNP L → InBM_ONP L) ∧
    (∀ L : Word → Bool, KannanTheorem.InBM_Sigma2P L → InBM_OM L) ∧
    (∀ L : Word → Bool, KannanTheorem.InBM_Pi2P L → InBM_OM L) ∧
    (∀ L : Word → Bool, InBM_PH L → InBM_OM L) := by
  have hPPolyBin : InPPoly BinarySATCodecBridge.satWordBin := by
    rcases h with hU | hB
    · have hPU : InPPoly SATCertificate.satWord := by
        have c := uniform_bm_ouh_ppoly_ceiling SATCertificate.satWord
        rcases hU with h1 | h1 | h1 | h1 | h1 | h1 | h1
        · exact c.2.2.1 h1
        · exact c.2.1 h1
        · exact c.2.2.2.1 h1
        · exact c.2.2.2.2.1 h1
        · exact c.2.2.2.2.2.1 h1
        · exact c.2.2.2.2.2.2.1 h1
        · exact c.2.2.2.2.2.2.2.1 h1
      exact BinarySATCodecBridge.inPPoly_satWordBin_iff_inPPoly_satWord.mpr hPU
    · have c := uniform_bm_ouh_ppoly_ceiling BinarySATCodecBridge.satWordBin
      rcases hB with h1 | h1 | h1 | h1 | h1 | h1 | h1
      · exact c.2.2.1 h1
      · exact c.2.1 h1
      · exact c.2.2.2.1 h1
      · exact c.2.2.2.2.1 h1
      · exact c.2.2.2.2.2.1 h1
      · exact c.2.2.2.2.2.2.1 h1
      · exact c.2.2.2.2.2.2.2.1 h1
  have hKL := uniform_bm_satWordBin_karp_lipton_collapse hPPolyBin
  exact ⟨hKL.1, hPPolyBin, hKL.2.2.2.2.2.1, hKL.2.2.2.2.2.2.1,
    hKL.2.2.2.2.2.2.2.1, hKL.2.2.2.2.2.2.2.2⟩

/-- Class-level collapse corollary: if `SATCertificate.InNP` is contained in any of `InBM_OUP`,
`InBM_OUH`, `InBM_OUH_Bullet`, or `InBM_OUM`, then `satWord` and `satWordBin` lie in `InPPoly`
and the entire uniform clocked polynomial hierarchy `InBM_PH` collapses into `InBM_OM`. -/
theorem uniform_bm_np_in_ouh_collapses_ph
    (h : (∀ L : Word → Bool, SATCertificate.InNP L → InBM_OUP L) ∨
      (∀ L : Word → Bool, SATCertificate.InNP L → InBM_OUH L) ∨
      (∀ L : Word → Bool, SATCertificate.InNP L → InBM_OUH_Bullet L) ∨
      (∀ L : Word → Bool, SATCertificate.InNP L → InBM_OUM L)) :
    InPPoly SATCertificate.satWord ∧
    InPPoly BinarySATCodecBridge.satWordBin ∧
    (∀ L : Word → Bool, InBM_PH L → InBM_OM L) := by
  have hB := uniform_bm_ouh_karp_lipton_bridge (by
    rcases h with h1 | h1 | h1 | h1
    · exact Or.inl (Or.inl (h1 _ inNP_satWord))
    · exact Or.inl (Or.inr (Or.inr (Or.inl (h1 _ inNP_satWord))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (h1 _ inNP_satWord)))))
    · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (h1 _ inNP_satWord)))))))
  exact ⟨hB.1, hB.2.1, hB.2.2.2.2.2⟩

end KarpLiptonBridge

/-! ## Section 3: Choice-Free Finite-Window Constructive `OUP`/`OUH` Dichotomy and Synthesis -/

section ConstructiveWindowDichotomy

private theorem slBlock {m : Nat} {B₁ : Block 1} {B₂ : Block (m + 1)} {p : Program}
    {base : Nat} {exits : Fin (m + 1) → Nat} (h : Installed (B₁.seq B₂) p base exits) :
    Installed B₁ p base (exits1 (entry B₂ (base + B₁.len) exits)) :=
  h.seq_left (Or.inl (Nat.succ_pos m))

private def prefixTreeBlock (m : Nat) (T : Word) : Nat → Word → Block 2
  | 0, acc => passJump (if evalTable m T acc.reverse then 1 else 0)
  | d + 1, acc =>
      let b0 := prefixTreeBlock m T d (false :: acc)
      let b1 := prefixTreeBlock m T d (true :: acc)
      let bNil := passJump (if evalTable m T acc.reverse then 1 else 0)
      seq3 (Block.branch3 (0, 2) (1, 2) (2, 2)) bNil b0 b1

private theorem prefixTreeBlock_len_pos (m : Nat) (T : Word) (d : Nat) (acc : Word) :
    0 < (prefixTreeBlock m T d acc).len := by
  cases d with
  | zero => exact passJump_len_pos _
  | succ _ => simp [prefixTreeBlock, seq3_len, Block.branch3]

private theorem prefixTreeBlock_exec {p : Program} (m : Nat) (T : Word) :
    ∀ (d : Nat) (acc xs : Word) (L : List Symbol) (M : Nat) {base : Nat} {exits : Fin 2 → Nat},
      Installed (prefixTreeBlock m T d acc) p base exits →
      ∃ t td, t ≤ 2 * d + 2 ∧
        Executes (step p)
          (base, L, (xs.map some ++ blanks M).head?.getD none, (xs.map some ++ blanks M).tail) t
          (exits (if evalTable m T (acc.reverse ++ xs.take d) then 1 else 0), td)
  | 0, acc, xs, L, M, _, _, h => by
      simp only [List.take_zero, List.append_nil]
      exact ⟨1, _, by omega, passJump_exec h _⟩
  | d + 1, acc, xs, L, M, base, exits, h => by
      unfold prefixTreeBlock at h
      obtain ⟨iBr, iNil, i0, i1⟩ :=
        SATUniversalSearch.seq3_parts h (Or.inl (by decide)) (Or.inl (by decide))
          (Or.inl (by decide))
      cases xs with
      | nil =>
          have hhd : (([] : Word).map some ++ blanks M).head?.getD none = none := by
            cases M <;> rfl
          rw [hhd]
          have eb := Block.branch3_exec iBr
            (t := (L, none, (([] : Word).map some ++ blanks M).tail))
            (t' := BinaryMachine.right (L, none, (([] : Word).map some ++ blanks M).tail)) rfl
          simp only [exits3_zero, entry_of_pos (passJump_len_pos _)] at eb
          simp only [List.take_nil, List.append_nil]
          exact ⟨2, _, by omega, execComp eb (passJump_exec iNil _)⟩
      | cons b tl =>
          have hhd : ((b :: tl).map some ++ blanks M).head?.getD none = some b := rfl
          have htl : ((b :: tl).map some ++ blanks M).tail = tl.map some ++ blanks M := rfl
          rw [hhd, htl]
          cases b
          · have eb := Block.branch3_exec iBr
              (t := (L, some false, tl.map some ++ blanks M))
              (t' := BinaryMachine.right (L, some false, tl.map some ++ blanks M)) rfl
            simp only [exits3_one, entry_of_pos (prefixTreeBlock_len_pos m T d _)] at eb
            have hstep_r : BinaryMachine.right (L, some false, tl.map some ++ blanks M) =
                (some false :: L, (tl.map some ++ blanks M).head?.getD none,
                  (tl.map some ++ blanks M).tail) := by
              cases tl with | nil => cases M <;> rfl | cons _ _ => rfl
            rw [hstep_r] at eb
            obtain ⟨t1, td1, ht1, e1⟩ :=
              prefixTreeBlock_exec m T d (false :: acc) tl (some false :: L) M i0
            have hrev :
                (false :: acc).reverse ++ tl.take d = acc.reverse ++ (false :: tl).take (d + 1) := by
              simp [List.reverse_cons, List.take_succ_cons, List.append_assoc]
            rw [hrev] at e1
            exact ⟨1 + t1, td1, by omega, execComp eb e1⟩
          · have eb := Block.branch3_exec iBr
              (t := (L, some true, tl.map some ++ blanks M))
              (t' := BinaryMachine.right (L, some true, tl.map some ++ blanks M)) rfl
            simp only [exits3_two, entry_of_pos (prefixTreeBlock_len_pos m T d _)] at eb
            have hstep_r : BinaryMachine.right (L, some true, tl.map some ++ blanks M) =
                (some true :: L, (tl.map some ++ blanks M).head?.getD none,
                  (tl.map some ++ blanks M).tail) := by
              cases tl with | nil => cases M <;> rfl | cons _ _ => rfl
            rw [hstep_r] at eb
            obtain ⟨t1, td1, ht1, e1⟩ :=
              prefixTreeBlock_exec m T d (true :: acc) tl (some true :: L) M i1
            have hrev :
                (true :: acc).reverse ++ tl.take d = acc.reverse ++ (true :: tl).take (d + 1) := by
              simp [List.reverse_cons, List.take_succ_cons, List.append_assoc]
            rw [hrev] at e1
            exact ⟨1 + t1, td1, by omega, execComp eb e1⟩

/-- Explicit uniform clocked `BinaryMachine` `P` membership for `fixedTableDuelLang S`,
obtained by compiling its fixed-depth prefix decision tree directly into a `BinaryMachine.Block`. -/
theorem fixedTableDuelLang_inBM_P_Clocked (S : Nat) :
    InBM_P_Clocked (SymmetricAlternationKannan.fixedTableDuelLang S) := by
  apply (inBM_P_Clocked_iff_inP _).mpr
  let m := prefixVarCount S
  let T := firstHardTable m S
  let B : Block 2 := (Block.branch3 (0, 2) (0, 2) (0, 2)).seq (prefixTreeBlock m T m [])
  let p := runBoolBlock B
  refine ⟨p, 2 * m + 5, 0, fun x => ?_⟩
  have h1 : 1 + ((2 * m + 3) + 1) = (2 * m + 5) * (x.length + 1) ^ 0 := by simp; omega
  rw [← h1]
  refine OptimalProofSystems.runBoolBlock_eval (B := B)
    (by simp [B, Block.seq_len, Block.branch3]) (x := x) (fuel := 2 * m + 3)
    (ans := SymmetricAlternationKannan.fixedTableDuelLang S x) ?_
  intro exB hInst
  have iStep := slBlock hInst
  have iTree := hInst.seq_right
  have henc : encodeFields [x] ++ blanks 0 = x.map some ++ blanks 1 := by
    simp [encodeFields, blanks]
  rw [henc]
  have e0 := Block.branch3_exec iStep (t := ([], none, x.map some ++ blanks 1))
    (t' := BinaryMachine.right ([], none, x.map some ++ blanks 1)) rfl
  simp only [exits1_app, entry_of_pos (prefixTreeBlock_len_pos m T m [])] at e0
  have hstep0 : BinaryMachine.right ([], none, x.map some ++ blanks 1) =
      ([none], (x.map some ++ blanks 1).head?.getD none, (x.map some ++ blanks 1).tail) := by
    cases x <;> rfl
  rw [hstep0] at e0
  obtain ⟨t, td, ht, ex0⟩ := prefixTreeBlock_exec m T m [] x [none] 1 iTree
  simp only [List.reverse_nil, List.nil_append] at ex0
  exact ⟨1 + t, td, by omega, execComp e0 ex0⟩

/-- Computable finite-window counterexample search for `SATCertificate.satWord` over
`[N₀, synthMaxLen (prefixVarCount S₀) S₀)`, matching `uniformOMWindowCounterexample?`. -/
def uniformOUPWindowCounterexample? (c k N₀ : Nat) : Option Nat :=
  uniformOMWindowCounterexample? c k N₀

/-- **Strict `[propext, Quot.sound]` Choice-Free Finite-Window Constructive Dichotomy**:
for every `(c, k, N₀)`, using strictly `[propext, Quot.sound]` (zero `Classical.choice` in the
Lean kernel), `uniformOUPWindowCounterexample? c k N₀` computably produces either:
1. an explicit slice `l ∈ [N₀, M₀)` witnessing
   `¬HasCircuitOfBitSize SATCertificate.satWord l (c * (l + 1)^k)`, or
2. BOTH an explicit circuit-family list `Cs` of length `M₀` computing every slice `l < M₀` of
   `SATCertificate.satWord` (with encoded bit-size `≤ c * (l + 1)^k` for `l ≥ N₀`) AND the
   concrete computable language `fixedTableDuelLang S₀` satisfying `N₀ ≤ n₀` and
   `¬HasCircuitOfBitSize (fixedTableDuelLang S₀) n₀ S₀`. -/
theorem choice_free_oup_window_circuit_dichotomy (c k N₀ : Nat) :
    let n₀ := SymmetricAlternationKannan.windowTargetLen c k N₀
    let S₀ := c * (n₀ + 1) ^ k
    let M₀ := KannanTheorem.synthMaxLen (prefixVarCount S₀) S₀
    (∃ l : Nat, N₀ ≤ l ∧ l < M₀ ∧
      ¬HasCircuitOfBitSize SATCertificate.satWord l (c * (l + 1) ^ k)) ∨
    ((∃ Cs : List OracleCircuit.Circuit, ∃ hlen : Cs.length = M₀,
        ∀ l (hl : l < M₀),
          ComputesSlice (Cs[l]'(hlen ▸ hl)) SATCertificate.satWord l ∧
          (N₀ ≤ l → (OracleCircuit.encode (Cs[l]'(hlen ▸ hl))).length ≤ c * (l + 1) ^ k)) ∧
      N₀ ≤ n₀ ∧
      ¬HasCircuitOfBitSize (SymmetricAlternationKannan.fixedTableDuelLang S₀) n₀ S₀) := by
  let n₀ := SymmetricAlternationKannan.windowTargetLen c k N₀
  let S₀ := c * (n₀ + 1) ^ k
  let M₀ := KannanTheorem.synthMaxLen (prefixVarCount S₀) S₀
  cases hce : uniformOUPWindowCounterexample? c k N₀ with
  | some l =>
      have hl_mem := List.mem_of_find?_eq_some hce
      have hcond := List.find?_some hce
      simp only [List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hl_mem hcond
      refine Or.inl ⟨l, hcond.1, hl_mem, fun hhas => ?_⟩
      rw [(KannanTheorem.hasCircuitBool_eq_true_iff SATCertificate.satWord l
        (c * (l + 1) ^ k)).mpr hhas] at hcond
      exact Bool.noConfusion hcond.2
  | none =>
      have hnone := List.find?_eq_none.mp hce
      have h_all : ∀ l < M₀, ∃ C : OracleCircuit.Circuit,
          ComputesSlice C SATCertificate.satWord l ∧
          (N₀ ≤ l → (OracleCircuit.encode C).length ≤ c * (l + 1) ^ k) := fun l hl => by
        by_cases hN : N₀ ≤ l
        · have hf := hnone l (List.mem_range.mpr hl)
          have htr :
              KannanTheorem.hasCircuitBool SATCertificate.satWord l (c * (l + 1) ^ k) = true := by
            cases h : KannanTheorem.hasCircuitBool SATCertificate.satWord l (c * (l + 1) ^ k)
            · exfalso; simp [hN, h] at hf
            · rfl
          obtain ⟨C, hlen, hcs⟩ :=
            (KannanTheorem.hasCircuitBool_eq_true_iff SATCertificate.satWord l
              (c * (l + 1) ^ k)).mp htr
          exact ⟨C, hcs, fun _ => hlen⟩
        · exact ⟨KannanTheorem.truthTableCircuit SATCertificate.satWord l,
            KannanTheorem.truthTableCircuit_computesSlice SATCertificate.satWord l,
            fun hle => absurd hle hN⟩
      obtain ⟨Cs, hCs_len, hCs⟩ := list_exists_of_forall
        (P := fun l C => ComputesSlice C SATCertificate.satWord l ∧
          (N₀ ≤ l → (OracleCircuit.encode C).length ≤ c * (l + 1) ^ k))
        M₀ h_all
      exact Or.inr ⟨⟨Cs, hCs_len, hCs⟩, Nat.le_max_left N₀ _,
        SymmetricAlternationKannan.fixedTableDuelLang_not_size c k N₀⟩

/-- **Constructive Zero-`LEM` Uniform `BinaryMachine` `OUP`/`OUH` Finite-Window Dichotomy**:
lifts `choice_free_oup_window_circuit_dichotomy` (inheriting `Classical.choice` solely from
upstream `BinaryMachine.step`) so that for every `(c, k, N₀)`, either:
1. an explicit slice `l ∈ [N₀, M₀)` witnesses
   `¬HasCircuitOfBitSize SATCertificate.satWord l (c * (l + 1)^k)`, or
2. BOTH an explicit pure circuit-list witness `clist₀` certifies `satSelfReduceProg` on every
   formula of length `< M₀` AND the concrete language `D₀ := fixedTableDuelLang S₀` belongs
   simultaneously to `InBM_P_Clocked`, `InBM_SOUP`, `InBM_OUP`, `InBM_UP`, `InBM_ONP`,
   `InBM_OUH`, `InBM_OUH_Bullet`, and `InBM_OM` while satisfying `N₀ ≤ n₀` and
   `¬HasCircuitOfBitSize D₀ n₀ S₀`. -/
theorem constructive_uniform_bm_oup_window_dichotomy (c k N₀ : Nat) :
    let n₀ := SymmetricAlternationKannan.windowTargetLen c k N₀
    let S₀ := c * (n₀ + 1) ^ k
    let M₀ := KannanTheorem.synthMaxLen (prefixVarCount S₀) S₀
    (∃ l : Nat, N₀ ≤ l ∧ l < M₀ ∧
      ¬HasCircuitOfBitSize SATCertificate.satWord l (c * (l + 1) ^ k)) ∨
    ((∃ clist₀ : Word, ∀ x : Word, x.length < M₀ →
        (SATCertificate.satWord x = true →
          BinaryMachine.evaluate satSelfReduceProg (pairPacket x clist₀)
            (bmClock (60000000000000 * 5 ^ 5 + 3) 5 (pairPacket x clist₀)) = some true) ∧
        (SATCertificate.satWord x = false → ∀ cl' : Word,
          BinaryMachine.evaluate satSelfReduceProg (pairPacket x cl')
            (bmClock (60000000000000 * 5 ^ 5 + 3) 5 (pairPacket x cl')) = some false)) ∧
      (InBM_P_Clocked (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
        InBM_SOUP (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
        InBM_OUP (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
        InBM_UP (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
        InBM_ONP (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
        InBM_OUH (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
        InBM_OUH_Bullet (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
        InBM_OM (SymmetricAlternationKannan.fixedTableDuelLang S₀)) ∧
      N₀ ≤ n₀ ∧
      ¬HasCircuitOfBitSize (SymmetricAlternationKannan.fixedTableDuelLang S₀) n₀ S₀) := by
  let n₀ := SymmetricAlternationKannan.windowTargetLen c k N₀
  let S₀ := c * (n₀ + 1) ^ k
  rcases constructive_uniform_bm_om_window_dichotomy c k N₀ with hL | ⟨hClist, hOM, hN, hHard⟩
  · exact Or.inl hL
  · have hP : InBM_P_Clocked (SymmetricAlternationKannan.fixedTableDuelLang S₀) :=
      fixedTableDuelLang_inBM_P_Clocked S₀
    have hOUP : InBM_OUP (SymmetricAlternationKannan.fixedTableDuelLang S₀) :=
      inBM_P_Clocked_implies_inBM_OUP hP
    have hSOUP : InBM_SOUP (SymmetricAlternationKannan.fixedTableDuelLang S₀) :=
      (oup_containment_lattice _).1 hP
    have hUP : InBM_UP (SymmetricAlternationKannan.fixedTableDuelLang S₀) :=
      inBM_OUP_implies_inBM_UP hOUP
    have hONP : InBM_ONP (SymmetricAlternationKannan.fixedTableDuelLang S₀) :=
      inBM_OUP_implies_inBM_ONP hOUP
    have hOUH : InBM_OUH (SymmetricAlternationKannan.fixedTableDuelLang S₀) :=
      inBM_P_Clocked_implies_inBM_OUH hP
    have hOUHB : InBM_OUH_Bullet (SymmetricAlternationKannan.fixedTableDuelLang S₀) :=
      inBM_P_Clocked_implies_inBM_OUH_Bullet hP
    exact Or.inr ⟨hClist, ⟨hP, hSOUP, hOUP, hUP, hONP, hOUH, hOUHB, hOM⟩, hN, hHard⟩

/-- **Unified `ECCC TR26-352` Synthesis Theorem**: bundles all main hierarchy collapses of
Hirsch (`TR26-352`), the complete uniform `InPPoly` ceiling and `diagonalHardLang` barrier,
the `satWord` / `satWordBin` Karp–Lipton collapse bridge into `InBM_OM`, and the computable
zero-`LEM` finite-window `OUP`/`OUH` dichotomy. -/
theorem uniform_bm_hirsch_tr26_352_unified_synthesis :
    (∀ L : Word → Bool,
      (InBM_OUP L → InBM_OUH L ∧ InBM_OUH_Bullet L) ∧
      (InBM_OUH L → ∃ T : Word → Bool, InBM_Tally_NP T ∧ InBM_P_Lang T L) ∧
      (InBM_OUH L → ∃ T : Word → Bool, InBM_ONP T ∧ InBM_P_Parallel_Lang T L) ∧
      (InBM_OUH_Bullet L → InBM_OUM L ∧ (∃ A : Word → Bool, InBM_ONP A ∧ InBM_P_Lang A L)) ∧
      (InBM_OUH L → InPPoly L) ∧
      (InBM_OUH_Bullet L → InPPoly L) ∧
      (InBM_OUM L → InBM_OM L ∧ InPPoly L)) ∧
    (¬InBM_OUH diagonalHardLang ∧ ¬InBM_OUH_Bullet diagonalHardLang ∧
      ¬InBM_OUM diagonalHardLang ∧ ¬InBM_OUP diagonalHardLang) ∧
    (InPPoly BinarySATCodecBridge.satWordBin →
      InPPoly SATCertificate.satWord ∧
      (∀ L : Word → Bool, SATCertificate.InNP L → InBM_ONP L) ∧
      (∀ L : Word → Bool, InBM_PH L → InBM_OM L)) ∧
    (∀ c k N₀ : Nat,
      let n₀ := SymmetricAlternationKannan.windowTargetLen c k N₀
      let S₀ := c * (n₀ + 1) ^ k
      let M₀ := KannanTheorem.synthMaxLen (prefixVarCount S₀) S₀
      (∃ l : Nat, N₀ ≤ l ∧ l < M₀ ∧
        ¬HasCircuitOfBitSize SATCertificate.satWord l (c * (l + 1) ^ k)) ∨
      ((∃ clist₀ : Word, ∀ x : Word, x.length < M₀ →
          (SATCertificate.satWord x = true →
            BinaryMachine.evaluate satSelfReduceProg (pairPacket x clist₀)
              (bmClock (60000000000000 * 5 ^ 5 + 3) 5 (pairPacket x clist₀)) = some true) ∧
          (SATCertificate.satWord x = false → ∀ cl' : Word,
            BinaryMachine.evaluate satSelfReduceProg (pairPacket x cl')
              (bmClock (60000000000000 * 5 ^ 5 + 3) 5 (pairPacket x cl')) = some false)) ∧
        (InBM_P_Clocked (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
          InBM_SOUP (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
          InBM_OUP (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
          InBM_UP (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
          InBM_ONP (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
          InBM_OUH (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
          InBM_OUH_Bullet (SymmetricAlternationKannan.fixedTableDuelLang S₀) ∧
          InBM_OM (SymmetricAlternationKannan.fixedTableDuelLang S₀)) ∧
        N₀ ≤ n₀ ∧
        ¬HasCircuitOfBitSize (SymmetricAlternationKannan.fixedTableDuelLang S₀) n₀ S₀)) := by
  refine ⟨fun L => ?_, ?_, fun h => ?_, constructive_uniform_bm_oup_window_dichotomy⟩
  · exact ⟨fun h => ⟨inBM_OUP_implies_inBM_OUH h, inBM_OUP_implies_inBM_OUH_Bullet h⟩,
      thm_4_1_ouh_subset_p_tally_np,
      cor_4_2_ouh_subset_p_parallel_onp,
      cor_5_3_ouh_bullet_subset_oum_and_p_onp,
      inBM_OUH_implies_inPPoly,
      inBM_OUH_Bullet_implies_inPPoly,
      fun h => ⟨inBM_OUM_subset_inBM_OM h, inBM_OUM_implies_inPPoly h⟩⟩
  · have hD := diagonalHardLang_outside_ouh_lattice
    exact ⟨hD.2.2.2.1, hD.2.2.2.2.1, hD.2.2.2.2.2.1, hD.2.2.1⟩
  · have hK := uniform_bm_satWordBin_karp_lipton_collapse h
    exact ⟨hK.1, hK.2.2.2.2.2.1, hK.2.2.2.2.2.2.2.2⟩

end ConstructiveWindowDichotomy

end PNP.UniformOUHKarpLipton
