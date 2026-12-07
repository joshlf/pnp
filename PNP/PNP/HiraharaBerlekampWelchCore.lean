import PNP.ImpagliazzoFiveWorldsCore
import PNP.BogdanovTrevisanAMDerandCore
import PNP.YaoXORAndImpagliazzoHardcore
import PNP.HardnessVsRandomnessNW
import PNP.UniversalMachineNKt
import Mathlib.NumberTheory.Bertrand

/-!
# Binary Circuit Evaluator and Berlekamp–Welch Unique Decoding Core

Constructive `BinaryMachine` / `CorePolyTimeFn` kernel supporting Hirahara's (*FOCS* 2018)
non-black-box worst-case-to-average-case `GapBMKt` reconstruction (companion word-level
Reed–Solomon and Hadamard decoding resides in `PNP/HiraharaRSHadamardCodec.lean`):

1. **White-Box `tableauToB2` & `B2Circuit` Evaluation (`Section 1`):**
   * Compiles `SATCertificate.tableauDAG p pref m T` into a full-basis `B2Circuit`
     (`tableauToB2`), faithfully evaluating `BinaryMachine.evaluate p (pref ++ w) T == some true`
     in cubic gate count `O((|p| + |pref| + m + T + 1)^3)`.
   * Encodes `B2Circuit`s as binary `Word`s (`encB2CircuitW`) of quadratic bit-length and proves
     that circuit evaluation `evalB2CircuitW` lies in `CorePolyTimeFn` (`core_evalB2CircuitW`).
2. **Prime-Field `ZMod q` Gauss–Jordan RREF & Algebraic Berlekamp–Welch (`Section 2`):**
   * Implements `WordList` primitives (`wlRevW`, `wlGetW`, `wlBuildRange`) and unary prime-field
     modular arithmetic (`uDivMod`, `uMod`, `uAddMod`, `uSubMod`, `uMulMod`, `uInvMod`) inside
     `CorePolyTimeFn`.
   * Implements choice-free `ZMod q` vector/matrix Gauss–Jordan elimination (`rrefMatZ`,
     `rrefKernelVecZ`) and top-down exact polynomial division (`polyExactDivZ`), proving that
     every nonempty kernel yields a nonzero kernel vector (`rrefMatZ_kernel_spec`) and
     uniquely recovers any degree-`< n` message polynomial `P` from `q` evaluations with `≤ e`
     errors whenever `n + 2 * e < q` (`bwDecodeZ_eq_of_errors_le`).

Literature context:
* Berlekamp (1968) & Welch (1986), unique Reed–Solomon decoding via error-locator equations.
* Hirahara (2018), *Non-black-box worst-case to average-case reductions within NP*, FOCS 2018.
* Sudan, Trevisan & Vadhan (2001), *Pseudorandom generators without the XOR lemma*, JCSS 62(2).
* Constructive Lean 4 average-case MCSP/Kolmogorov foundations in `cslib-frontier`
  (`Computability/Kolmogorov/AverageCase.lean`, `Computability/MCSP/ZeroErrorAverageCase.lean`).
-/

namespace PNP.HiraharaBerlekampWelchCore

open PNP.HeytingRefutationLattice (pairWord unpairWord unpairWord_pairWord fstWord sndWord
  isPairWord pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le encodeWordList encodeWordList_length_le
  length_le_encodeWordList)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn CorePolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
  bmPolyTimeFn_id bmPolyTimeFn_const bmPolyTimeFn_comp bmPolyTimeFn_pair bmPolyTimeFn_append
  bmPolyTimeFn_eq bmPolyTimeFn_ite bmPolyTimeFn_fst bmPolyTimeFn_snd bmPolyTimeFn_tailW
  bmPolyTimeFn_consBit bmPolyTimeFn_headBit bmPolyTimeFn_isNil bmPolyTimeFn_polyBudget
  core_id core_const core_consBit core_headBit core_tailW core_isNil
  core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
  core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded)
open PNP.ImpagliazzoFiveWorldsCore (core_boundedIndexFold unaryLe unaryLe_eq core_unaryLe)
open PNP.BogdanovTrevisanAMDerandCore (core_andBit core_orBit core_notBit core_eqBit
  core_btUnaryMul btUnaryMul btUnaryMul_len btUnaryMul_allTrue bt_eq_replicate_of_allTrue
  core_polyUnary core_lenEqPoly)
open PNP.NearMaxCircuitAndLinearBounds (B2Op B2Out B2Gate B2Circuit evalB2Gates padInput
  padInput_length lookup_eq_getElem lookup_append_left_lt lookup_append_singleton_eq
  lookup_padInput padInput_eq_self)
open PNP.HardnessVsRandomnessNW (evalB2Fin finVecToWord wordToFinVec finVecToWord_length
  lookup_finVecToWord finVecToWord_wordToFinVec evalZModPoly zmod_mul_eq_zero_of_prime
  zmodPoly_card_roots_le PolyNonzero polySub)
open PNP.UniversalMachineNKt (bitWidth encodeNatBits decodeNatBits decodeNatBits_encodeNatBits
  encodeNatBits_length lt_two_pow_bitWidth bitWidth_mono)

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: `tableauToB2` and `CorePolyTimeFn` `B2Circuit` Evaluation -/

/-- Translate a `SATCertificate.BGate` (`0=false, 1=true, 2=neg, _=conj`) into `B2Gate`. -/
def bGateToB2Gate (g : SATCertificate.BGate) : B2Gate :=
  match g.1 with
  | 0 => ⟨B2Op.constOp false, 0, 0⟩
  | 1 => ⟨B2Op.constOp true, 0, 0⟩
  | 2 => ⟨⟨true, true, false, false⟩, g.2.1, g.2.1⟩
  | _ => ⟨B2Op.andOp, g.2.1, g.2.2⟩

/-- Convert an `n`-input reverse-topological `SATCertificate.BGate` DAG `(gs, out)` into
a full-basis `B2Circuit`. -/
def dagToB2Circuit (n : Nat) (gs : List SATCertificate.BGate) (out : Nat) : B2Circuit :=
  ⟨n, gs.reverse.map bGateToB2Gate, .wire out false⟩

private theorem bGateToB2Gate_eval (vals : Word) (g : SATCertificate.BGate) :
    let bg := bGateToB2Gate g
    bg.op.eval (OracleCircuit.lookup vals bg.lhs) (OracleCircuit.lookup vals bg.rhs) =
      SATCertificate.evalGate vals g := by
  rcases g with ⟨op, u, v⟩
  rcases op with _ | _ | _ | _
  · dsimp only [bGateToB2Gate, B2Op.constOp, B2Op.eval, SATCertificate.evalGate]
    cases OracleCircuit.lookup vals 0 <;> rfl
  · dsimp only [bGateToB2Gate, B2Op.constOp, B2Op.eval, SATCertificate.evalGate]
    cases OracleCircuit.lookup vals 0 <;> rfl
  · simp only [bGateToB2Gate, SATCertificate.evalGate, SATCertificate.wireVal,
      OracleCircuit.lookup, B2Op.eval]
    cases vals[u]?.getD false <;> rfl
  · simp only [bGateToB2Gate, SATCertificate.evalGate, SATCertificate.wireVal,
      OracleCircuit.lookup, B2Op.andOp, B2Op.eval]
    cases vals[u]?.getD false <;> cases vals[v]?.getD false <;> rfl

private theorem evalB2Gates_dagReverse (z : Word) :
    ∀ gs : List SATCertificate.BGate,
      evalB2Gates (gs.reverse.map bGateToB2Gate) z = SATCertificate.evalDAG z gs
  | [] => rfl
  | g :: gs => by
      have happ : ∀ (l₁ l₂ : List B2Gate) (vs : Word),
          evalB2Gates (l₁ ++ l₂) vs = evalB2Gates l₂ (evalB2Gates l₁ vs) := by
        intro l₁; induction l₁ with
        | nil => intro _ _; rfl
        | cons x xs ih => intro l₂ vs; exact ih l₂ _
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, happ,
        evalB2Gates_dagReverse z gs, evalB2Gates, bGateToB2Gate_eval, SATCertificate.evalDAG]

private theorem wfGate_bGateToB2Gate {bound : Nat} (hpos : 0 < bound)
    {g : SATCertificate.BGate} (hg : SATCertificate.wfGate bound g) :
    (bGateToB2Gate g).lhs < bound ∧ (bGateToB2Gate g).rhs < bound := by
  rcases g with ⟨op, u, v⟩
  rcases op with _ | _ | _ | _
  · exact ⟨hpos, hpos⟩
  · exact ⟨hpos, hpos⟩
  · exact ⟨hg, hg⟩
  · exact hg

private theorem wfDAG_reverse_b2 (n : Nat) (hn : 0 < n) :
    ∀ (gs : List SATCertificate.BGate), SATCertificate.wfDAG n gs →
      ∀ (i : Nat) (hi : i < gs.length),
        let bg := gs.reverse.map bGateToB2Gate
        have hlt : i < bg.length := by simp [bg, hi]
        bg[i].lhs < n + i ∧ bg[i].rhs < n + i
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | g :: gs, ⟨hwf_gs, hwf_g⟩, i, hi => by
      simp only [List.length_cons] at hi
      simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
      by_cases hilt : i < gs.length
      · have hlen : (gs.reverse.map bGateToB2Gate).length = gs.length := by simp
        rw [List.getElem_append_left (by omega)]
        exact wfDAG_reverse_b2 n hn gs hwf_gs i hilt
      · have hieq : i = gs.length := by omega
        subst hieq
        simp only [List.getElem_append_right
            (by simp : (List.map bGateToB2Gate gs.reverse).length ≤ gs.length),
          List.length_map, List.length_reverse, Nat.sub_self, List.getElem_singleton]
        exact wfGate_bGateToB2Gate (by omega) hwf_g

/-- `dagToB2Circuit n gs out` is `WellFormed`, has `varCount = n`, `size = gs.length`,
and matches `SATCertificate.wireVal (SATCertificate.evalDAG z gs) out` on all `|z| = n`. -/
theorem dagToB2Circuit_spec {n : Nat} (hn : 0 < n) {gs : List SATCertificate.BGate} {out : Nat}
    (hwf : SATCertificate.wfDAG n gs) (hout : out < n + gs.length) :
    let C := dagToB2Circuit n gs out
    C.WellFormed ∧ C.varCount = n ∧ C.size = gs.length ∧
      ∀ z : Word, z.length = n → C.eval z = SATCertificate.wireVal (SATCertificate.evalDAG z gs) out := by
  refine ⟨B2Circuit.wellFormed_of_forall ?_ ?_, rfl, by simp [dagToB2Circuit, B2Circuit.size], ?_⟩
  · simp only [dagToB2Circuit, B2Out.valid, List.length_map, List.length_reverse]
    exact decide_eq_true hout
  · intro i hi
    simp only [dagToB2Circuit, List.length_map, List.length_reverse] at hi
    exact wfDAG_reverse_b2 n hn gs hwf i hi
  · intro z hz
    simp only [dagToB2Circuit, B2Circuit.eval, padInput_eq_self hz, evalB2Gates_dagReverse,
      B2Out.eval, Bool.xor_false]
    rfl

/-- Compile `T` transitions of `BinaryMachine.Program` `p` on `pref ++ w` (`|w| = m`) into
a well-formed `m`-input `B2Circuit`. -/
def tableauToB2 (p : BinaryMachine.Program) (pref : Word) (m T : Nat) : B2Circuit :=
  let dag := SATCertificate.tableauDAG p pref m T
  dagToB2Circuit m dag.1 dag.2

/-- Soundness and cubic gate-count bound for `tableauToB2`: when `0 < m`,
`C = tableauToB2 p pref m T` has `size ≤ 1320 * (|p| + |pref| + m + T + 1)^3` and accepts
`y : Fin m → Bool` iff `BinaryMachine.evaluate p (pref ++ finVecToWord y) T = some true`. -/
theorem tableauToB2_spec (p : BinaryMachine.Program) (pref : Word) {m : Nat} (hm : 0 < m)
    (T : Nat) :
    let C := tableauToB2 p pref m T
    C.WellFormed ∧ C.varCount = m ∧
      C.size ≤ 1320 * (p.length + pref.length + m + T + 1) ^ 3 ∧
      ∀ y : Fin m → Bool,
        evalB2Fin C y = true ↔ BinaryMachine.evaluate p (pref ++ finVecToWord y) T = some true := by
  have hspec := SATCertificate.tableauDAG_spec p pref m T
  rcases hspec with ⟨hwf, hout, hlen, hev⟩
  obtain ⟨hCwf, hCvc, hCsz, hCev⟩ := dagToB2Circuit_spec hm hwf hout
  refine ⟨hCwf, hCvc, hCsz ▸ hlen, fun y => ?_⟩
  dsimp only [tableauToB2, evalB2Fin]
  rw [hCev (finVecToWord y) (finVecToWord_length y)]
  exact hev (finVecToWord y) (finVecToWord_length y)

/-- Encode a `B2Out` into a `Word` using unary indices. -/
def encB2OutW : B2Out → Word
  | .const b => pairWord [] [b]
  | .wire idx neg => pairWord (List.replicate (idx + 1) true) [neg]

/-- Encode a `B2Gate` into a `Word` using its 4 truth-table bits and unary input indices. -/
def encB2GateW (g : B2Gate) : Word :=
  pairWord [g.op.f00, g.op.f01, g.op.f10, g.op.f11]
    (pairWord (List.replicate g.lhs true) (List.replicate g.rhs true))

/-- Encode a `B2Circuit` into a `Word` as `(1^{varCount}, (gatesList, encB2OutW out))`. -/
def encB2CircuitW (C : B2Circuit) : Word :=
  pairWord (List.replicate C.varCount true)
    (pairWord (encodeWordList (C.gates.map encB2GateW)) (encB2OutW C.out))

private theorem encB2OutW_length_le {bound : Nat} {o : B2Out} (ho : o.valid bound = true) :
    (encB2OutW o).length ≤ 2 * bound + 6 := by
  cases o with
  | const b => simp [encB2OutW, pairWord_length]
  | wire idx neg =>
      have hlt : idx < bound := decide_eq_true_eq.mp ho
      simp only [encB2OutW, pairWord_length, List.length_replicate, List.length_singleton]
      omega

private theorem encB2GateW_length_le {bound : Nat} {g : B2Gate}
    (hl : g.lhs < bound) (hr : g.rhs < bound) :
    (encB2GateW g).length ≤ 3 * bound + 12 := by
  simp only [encB2GateW, pairWord_length, List.length_cons, List.length_nil, List.length_replicate]
  omega

/-- Polynomial bit-length upper bound on `encB2CircuitW C` for any well-formed `B2Circuit`. -/
theorem encB2CircuitW_length_le {C : B2Circuit} (hwf : C.WellFormed) :
    (encB2CircuitW C).length ≤ 50 * (C.varCount + C.gates.length + 2) ^ 2 := by
  set B := C.varCount + C.gates.length + 2
  have hgates_le : ∀ w ∈ C.gates.map encB2GateW, w.length ≤ 3 * B + 12 := by
    intro w hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hw
    obtain ⟨i, hi, hg_eq⟩ := List.mem_iff_getElem.mp hg
    have hgi := hwf.2 ⟨i, hi⟩
    rw [← hg_eq]
    exact encB2GateW_length_le (Nat.lt_of_lt_of_le hgi.1 (by dsimp [B]; omega))
      (Nat.lt_of_lt_of_le hgi.2 (by dsimp [B]; omega))
  have hewl := encodeWordList_length_le (3 * B + 12) (C.gates.map encB2GateW) hgates_le
  simp only [List.length_map] at hewl
  have hout := encB2OutW_length_le (bound := C.varCount + C.gates.length) hwf.1
  have hC_B : C.gates.length ≤ B := by dsimp [B]; omega
  have hCB : C.gates.length * (2 * (3 * B + 12) + 1) ≤ 6 * B ^ 2 + 25 * B := by
    have hmul : C.gates.length * (6 * B + 25) ≤ B * (6 * B + 25) := Nat.mul_le_mul_right _ hC_B
    have hexp : B * (6 * B + 25) = 6 * B ^ 2 + 25 * B := by ring
    calc C.gates.length * (2 * (3 * B + 12) + 1)
        = C.gates.length * (6 * B + 25) := by ring
      _ ≤ B * (6 * B + 25) := hmul
      _ = 6 * B ^ 2 + 25 * B := hexp
  have houtB : (encB2OutW C.out).length ≤ 2 * B + 6 := by
    have : C.varCount + C.gates.length ≤ B := by dsimp [B]; omega
    omega
  simp only [encB2CircuitW, pairWord_length, List.length_replicate]
  have hvarB : C.varCount ≤ B := by dsimp [B]; omega
  have h4 : 2 * C.varCount + 1 + (2 * (encodeWordList (List.map encB2GateW C.gates)).length +
      (encB2OutW C.out).length + 1) + 1 ≤ 12 * B ^ 2 + 54 * B + 9 := by omega
  have h54 : 54 * B + 9 ≤ 38 * B ^ 2 := by
    nlinarith [show 2 ≤ B by dsimp [B]; omega]
  omega

/-- Append `[b]` onto a reversed `(lenU, revValsW)` wire-value accumulator in `O(1)`. -/
private def revValsPush (st bW : Word) : Word :=
  pairWord (true :: fstWord st) (pairWord bW (sndWord st))

private theorem core_revValsPush {stFn bFn : Word → Word}
    (hst : CorePolyTimeFn stFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => revValsPush (stFn u) (bFn u)) :=
  core_pair (core_consBit_of (core_fst_of hst) true) (core_pair hb (core_snd_of hst))

/-- Look up wire `idxU = 1^idx` inside reversed wire-value accumulator `st = (1^L, revValsW)`. -/
private def revValsGet (st idxU : Word) : Bool :=
  let lenU := fstWord st
  if unaryLe (true :: idxU) lenU then
    let shift := idxU.foldl (fun s _ => s.tail) lenU.tail
    let node := shift.foldl (fun rem _ => sndWord rem) (sndWord st)
    (fstWord node).headD false
  else false

private theorem drop_tail_eq (k : Nat) (w : Word) : w.tail.drop k = w.drop (k + 1) := by
  cases w with
  | nil => simp
  | cons _ _ => rfl

private theorem drop_succ_eq_tail_drop (k : Nat) (w : Word) :
    w.drop (k + 1) = (w.drop k).tail := by
  induction k generalizing w with
  | zero => cases w <;> rfl
  | succ k ih =>
      cases w with
      | nil => simp
      | cons _ tl => exact ih tl

private theorem drop_map_eq {α β : Type} (f : α → β) (k : Nat) (xs : List α) :
    (xs.map f).drop k = (xs.drop k).map f := by
  induction xs generalizing k with
  | nil => simp
  | cons _ _ ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih k

private theorem revValsGet_spec (vals : Word) (idx : Nat) :
    revValsGet (pairWord (List.replicate vals.length true)
      (encodeWordList (vals.reverse.map fun b => [b]))) (List.replicate idx true) =
      OracleCircuit.lookup vals idx := by
  have hdrop : ∀ (k : Nat) (w : Word),
      (List.replicate k true).foldl (fun s _ => s.tail) w = w.drop k := by
    intro k; induction k with
    | zero => intro w; simp
    | succ k ih =>
        intro w
        rw [List.replicate_succ, List.foldl_cons, ih, drop_tail_eq]
  have hsnd : ∀ (k : Nat) (xs : List Word),
      (List.replicate k true).foldl (fun rem _ => sndWord rem) (encodeWordList xs) =
        encodeWordList (xs.drop k) := by
    intro k; induction k with
    | zero => intro xs; simp
    | succ k ih =>
        intro xs
        cases xs with
        | nil =>
            rw [List.replicate_succ, List.foldl_cons]
            have hsn : sndWord (encodeWordList []) = encodeWordList [] := rfl
            simp only [hsn, ih [], List.drop_nil]
        | cons x xs' =>
            rw [List.replicate_succ, List.foldl_cons, encodeWordList, sndWord_pairWord, ih]
            rfl
  dsimp only [revValsGet]
  rw [fstWord_pairWord, sndWord_pairWord, unaryLe_eq, List.length_cons,
    List.length_replicate, List.length_replicate]
  by_cases hlt : idx < vals.length
  · have hle : idx + 1 ≤ vals.length := hlt
    simp only [hle, decide_true, ↓reduceIte]
    have htail : (List.replicate vals.length true).tail = List.replicate (vals.length - 1) true := by
      cases hn : vals.length with
      | zero => omega
      | succ k => rfl
    rw [htail, hdrop, List.drop_replicate, show vals.length - 1 - idx = vals.length - (idx + 1) by omega]
    rw [hsnd, drop_map_eq, List.drop_reverse]
    have htake : (vals.take (vals.length - (vals.length - (idx + 1)))).reverse =
        vals[idx] :: (vals.take idx).reverse := by
      rw [show vals.length - (vals.length - (idx + 1)) = idx + 1 by omega,
        List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
        List.reverse_append, List.reverse_singleton, List.singleton_append]
    rw [htake, List.map_cons, encodeWordList, fstWord_pairWord, List.headD_cons]
    exact (lookup_eq_getElem hlt).symm
  · have hnle : ¬ idx + 1 ≤ vals.length := by omega
    simp only [hnle, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [OracleCircuit.lookup, List.getElem?_eq_none (by omega), Option.getD_none]

private theorem core_revValsGet {stFn idxFn : Word → Word}
    (hst : CorePolyTimeFn stFn) (hidx : CorePolyTimeFn idxFn) :
    CorePolyTimeFn (fun u => [revValsGet (stFn u) (idxFn u)]) := by
  have hlen := core_fst_of hst
  rcases hlen with ⟨wlen⟩
  have hlen' : CorePolyTimeFn (fun u => fstWord (stFn u)) := ⟨wlen⟩
  have hcond := core_unaryLe (core_consBit_of hidx true) hlen'
  have hshift : CorePolyTimeFn
      (fun u => (idxFn u).foldl (fun s _ => s.tail) (fstWord (stFn u)).tail) := by
    refine core_loopBits_bounded hidx (core_tailW_of hlen')
      (core_tailW_of (core_fst_of core_snd))
      (fun u acc => acc.length ≤ (fstWord (stFn u)).length) wlen.coeff wlen.deg ?_ ?_
    · intro u
      simp only [List.length_tail]
      exact Nat.sub_le _ _
    · intro u _ acc hacc
      refine ⟨Nat.le_trans hacc (wlen.toPolyWitness.len_le u), ?_⟩
      simp only [List.length_tail]
      omega
  have hsnd := core_snd_of hst
  rcases hsnd with ⟨wsnd⟩
  have hsnd' : CorePolyTimeFn (fun u => sndWord (stFn u)) := ⟨wsnd⟩
  have hnode : CorePolyTimeFn
      (fun u => ((idxFn u).foldl (fun s _ => s.tail) (fstWord (stFn u)).tail).foldl
        (fun rem _ => sndWord rem) (sndWord (stFn u))) := by
    refine core_loopBits_bounded hshift hsnd' (core_snd_of (core_fst_of core_snd))
      (fun u acc => acc.length ≤ (sndWord (stFn u)).length) wsnd.coeff wsnd.deg ?_ ?_
    · intro u; exact Nat.le_refl _
    · intro u _ acc hacc
      exact ⟨Nat.le_trans hacc (wsnd.toPolyWitness.len_le u),
        Nat.le_trans (sndWord_length_le acc) hacc⟩
  have hbit := core_ite (core_comp core_headBit (core_fst_of hnode))
    (core_const [true]) (core_const [false])
  have hbit_eq : CorePolyTimeFn
      (fun u => [((fstWord (((idxFn u).foldl (fun s _ => s.tail)
        (fstWord (stFn u)).tail).foldl (fun rem _ => sndWord rem)
        (sndWord (stFn u)))).headD false)]) :=
    hbit.of_eq fun u => by
      cases (fstWord (((idxFn u).foldl (fun s _ => s.tail)
        (fstWord (stFn u)).tail).foldl (fun rem _ => sndWord rem)
        (sndWord (stFn u)))) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  exact (core_iteBool hcond hbit_eq (core_const [false])).of_eq fun u => by
    unfold revValsGet; dsimp only; split_ifs <;> rfl

/-- Extract `(headD false)` of a 1-bit word in `CorePolyTimeFn`. -/
def headBitBool (w : Word) : Bool := w.headD false

/-- `headBitBool (f u)` as a 1-bit word in `CorePolyTimeFn`. -/
theorem core_headBitBool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [headBitBool (f u)]) :=
  (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq
    fun u => by
      unfold headBitBool
      cases f u with
      | nil => rfl
      | cons b _ => cases b <;> rfl

/-- Evaluate a `B2Op` represented as `[f00, f01, f10, f11]` on Booleans `(a, b)`. -/
private def evalB2OpBits (opW : Word) (a b : Bool) : Bool :=
  let b00 := headBitBool opW
  let t1 := opW.tail
  let b01 := headBitBool t1
  let t2 := t1.tail
  let b10 := headBitBool t2
  let b11 := headBitBool t2.tail
  if a then (if b then b11 else b10) else (if b then b01 else b00)

private theorem evalB2OpBits_spec (op : B2Op) (a b : Bool) :
    evalB2OpBits [op.f00, op.f01, op.f10, op.f11] a b = op.eval a b := by
  cases a <;> cases b <;> rfl

private theorem core_evalB2OpBits {opFn : Word → Word} {a b : Word → Bool}
    (hop : CorePolyTimeFn opFn)
    (ha : CorePolyTimeFn (fun u => [a u]))
    (hb : CorePolyTimeFn (fun u => [b u])) :
    CorePolyTimeFn (fun u => [evalB2OpBits (opFn u) (a u) (b u)]) := by
  have hb00 := core_headBitBool hop
  have ht1 := core_tailW_of hop
  have hb01 := core_headBitBool ht1
  have ht2 := core_tailW_of ht1
  have hb10 := core_headBitBool ht2
  have hb11 := core_headBitBool (core_tailW_of ht2)
  exact (core_iteBool ha (core_iteBool hb hb11 hb10) (core_iteBool hb hb01 hb00)).of_eq
    fun u => by
      dsimp only [evalB2OpBits]
      cases a u <;> cases b u <;> rfl

/-- Step one gate list element inside `(remGates, revValsState)`. -/
private def evalGateStepW (_ : Bool) (acc _ : Word) : Word :=
  let rem := fstWord acc
  let st := sndWord acc
  if rem.isEmpty then acc
  else
    let gW := fstWord rem
    let opW := fstWord gW
    let lr := sndWord gW
    let a := revValsGet st (fstWord lr)
    let b := revValsGet st (sndWord lr)
    let v := evalB2OpBits opW a b
    pairWord (sndWord rem) (revValsPush st [v])

private theorem core_evalGateStepW :
    CorePolyTimeFn (fun p =>
      evalGateStepW ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hst := core_snd_of hacc
  have hgW := core_fst_of hrem
  have hopW := core_fst_of hgW
  have hlr := core_snd_of hgW
  have ha := core_revValsGet hst (core_fst_of hlr)
  have hb := core_revValsGet hst (core_snd_of hlr)
  have hv := core_evalB2OpBits hopW ha hb
  have hpush := core_revValsPush hst hv
  exact (core_iteBool (core_isNil_of hrem) hacc (core_pair (core_snd_of hrem) hpush)).of_eq
    fun _ => rfl

private def initWireValsStepW (ps : Word) : Word :=
  let st := fstWord ps
  let remZ := sndWord ps
  pairWord (revValsPush st [headBitBool remZ]) remZ.tail

private def initWireValsLoopW (nU z : Word) : Word :=
  fstWord (nU.foldl (fun ps _ => initWireValsStepW ps) (pairWord (pairWord [] []) z))

private def evalGateLoopW (gsW valsInit : Word) : Word :=
  sndWord (gsW.foldl (fun acc b => evalGateStepW b acc []) (pairWord gsW valsInit))

/-- Evaluate encoded `B2Circuit` (`encB2CircuitW C`) on input word `z` (`Word`). -/
def evalB2CircuitW (circW z : Word) : Bool :=
  let nU := fstWord circW
  let rest := sndWord circW
  let gsW := fstWord rest
  let outW := sndWord rest
  let finSt := evalGateLoopW gsW (initWireValsLoopW nU z)
  if (fstWord outW).isEmpty then headBitBool (sndWord outW)
  else xor (revValsGet finSt (fstWord outW).tail) (headBitBool (sndWord outW))

private theorem foldl_initWireValsStep_len :
    ∀ (w₁ w₂ : Word) (acc : Word), w₁.length = w₂.length →
      w₁.foldl (fun ps _ => initWireValsStepW ps) acc =
      w₂.foldl (fun ps _ => initWireValsStepW ps) acc := by
  intro w₁
  induction w₁ with
  | nil =>
      intro w₂ acc heq
      cases w₂ with | nil => rfl | cons _ _ => simp at heq
  | cons _ ws₁ ih =>
      intro w₂ acc heq
      cases w₂ with
      | nil => simp at heq
      | cons _ ws₂ =>
          simp only [List.foldl_cons]
          exact ih ws₂ _ (by simpa using heq)

private theorem revVals_foldl_padInput (z : Word) :
    ∀ k : Nat,
      (List.replicate k true).foldl (fun ps _ => initWireValsStepW ps) (pairWord (pairWord [] []) z) =
      pairWord
        (pairWord (List.replicate k true)
          (encodeWordList ((padInput k z).reverse.map fun b => [b])))
        (z.drop k)
  | 0 => by simp [padInput, encodeWordList]
  | k + 1 => by
      have ih := revVals_foldl_padInput z k
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      dsimp only [initWireValsStepW]
      rw [fstWord_pairWord, sndWord_pairWord]
      have hpad : padInput (k + 1) z = padInput k z ++ [OracleCircuit.lookup z k] := by
        simp only [padInput, List.range_succ, List.map_append, List.map_singleton]
      have hhd : headBitBool (z.drop k) = OracleCircuit.lookup z k := by
        dsimp only [headBitBool, OracleCircuit.lookup]
        cases h : z[k]? with
        | none =>
            have hnil : z.drop k = [] := List.drop_eq_nil_iff.mpr (by
              by_contra hlt
              have hlt' : k < z.length := Nat.lt_of_not_ge hlt
              rw [List.getElem?_eq_getElem hlt'] at h; cases h)
            rw [hnil]; rfl
        | some b =>
            have hlt : k < z.length := by
              by_contra hge
              rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h; cases h
            rw [List.drop_eq_getElem_cons hlt]
            have hzk : z[k] = b := Option.some.inj (by rw [← h, List.getElem?_eq_getElem hlt])
            rw [hzk]; rfl
      rw [hpad, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.map_cons, encodeWordList, hhd, ← drop_succ_eq_tail_drop]
      simp only [revValsPush, fstWord_pairWord, sndWord_pairWord, ← List.replicate_succ,
        ← List.replicate_succ']

private theorem revVals_foldl_padInput_word (nU z : Word) :
    nU.foldl (fun ps _ => initWireValsStepW ps) (pairWord (pairWord [] []) z) =
      pairWord
        (pairWord (List.replicate nU.length true)
          (encodeWordList ((padInput nU.length z).reverse.map fun b => [b])))
        (z.drop nU.length) := by
  rw [foldl_initWireValsStep_len nU (List.replicate nU.length true) _
    (List.length_replicate ..).symm]
  exact revVals_foldl_padInput z nU.length

private theorem evalGateStepW_foldl (gs : List B2Gate) (vals : Word) :
    ∀ k : Nat, gs.length ≤ k →
      (List.replicate k true).foldl (fun acc b => evalGateStepW b acc [])
        (pairWord (encodeWordList (gs.map encB2GateW))
          (pairWord (List.replicate vals.length true)
            (encodeWordList (vals.reverse.map fun b => [b])))) =
      pairWord []
        (pairWord (List.replicate (evalB2Gates gs vals).length true)
          (encodeWordList ((evalB2Gates gs vals).reverse.map fun b => [b]))) := by
  induction gs generalizing vals with
  | nil =>
      intro k _
      induction k with
      | zero => rfl
      | succ k ih =>
          rw [List.replicate_succ, List.foldl_cons]
          have hnil : encodeWordList (([] : List B2Gate).map encB2GateW) = [] := rfl
          simp only [evalGateStepW, hnil, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
          exact ih (Nat.zero_le _)
  | cons g gs ih =>
      intro k hk
      cases k with
      | zero => simp at hk
      | succ k =>
          rw [List.replicate_succ, List.foldl_cons]
          have hstep :
              evalGateStepW true
                (pairWord (encodeWordList ((g :: gs).map encB2GateW))
                  (pairWord (List.replicate vals.length true)
                    (encodeWordList (vals.reverse.map fun b => [b]))))
                [] =
              pairWord (encodeWordList (gs.map encB2GateW))
                (pairWord
                  (List.replicate (vals ++ [g.op.eval (OracleCircuit.lookup vals g.lhs)
                    (OracleCircuit.lookup vals g.rhs)]).length true)
                  (encodeWordList ((vals ++ [g.op.eval (OracleCircuit.lookup vals g.lhs)
                    (OracleCircuit.lookup vals g.rhs)]).reverse.map fun b => [b]))) := by
            simp only [evalGateStepW, List.map_cons, encodeWordList, fstWord_pairWord,
              sndWord_pairWord, encB2GateW]
            have hne : (pairWord (pairWord [g.op.f00, g.op.f01, g.op.f10, g.op.f11]
                (pairWord (List.replicate g.lhs true) (List.replicate g.rhs true)))
                (encodeWordList (List.map encB2GateW gs))).isEmpty = false := by
              cases hp : pairWord (pairWord [g.op.f00, g.op.f01, g.op.f10, g.op.f11]
                  (pairWord (List.replicate g.lhs true) (List.replicate g.rhs true)))
                  (encodeWordList (List.map encB2GateW gs)) with
              | nil =>
                  have hlen := congrArg List.length hp
                  simp only [pairWord_length, List.length_nil] at hlen
                  omega
              | cons _ _ => rfl
            simp only [hne, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
              revValsGet_spec, evalB2OpBits_spec, revValsPush, encodeWordList, List.length_append,
              List.length_singleton, ← List.replicate_succ, List.reverse_append,
              List.reverse_singleton, List.singleton_append, List.map_cons]
          rw [hstep]
          exact ih _ k (by simp only [List.length_cons] at hk; omega)

private theorem evalGateStepW_foldl_word (bs : Word) (gs : List B2Gate) (vals : Word)
    (hlen : gs.length ≤ bs.length) :
    bs.foldl (fun acc b => evalGateStepW b acc [])
      (pairWord (encodeWordList (gs.map encB2GateW))
        (pairWord (List.replicate vals.length true)
          (encodeWordList (vals.reverse.map fun b => [b])))) =
    pairWord []
      (pairWord (List.replicate (evalB2Gates gs vals).length true)
        (encodeWordList ((evalB2Gates gs vals).reverse.map fun b => [b]))) := by
  have hindep : ∀ (w₁ w₂ : Word) (acc : Word), w₁.length = w₂.length →
      w₁.foldl (fun a b => evalGateStepW b a []) acc =
      w₂.foldl (fun a b => evalGateStepW b a []) acc := by
    intro w₁
    induction w₁ with
    | nil =>
        intro w₂ acc heq
        cases w₂ with | nil => rfl | cons _ _ => simp at heq
    | cons b₁ ws₁ ih =>
        intro w₂ acc heq
        cases w₂ with
        | nil => simp at heq
        | cons b₂ ws₂ =>
            simp only [List.foldl_cons]
            have hstep : evalGateStepW b₁ acc [] = evalGateStepW b₂ acc [] := rfl
            rw [hstep]
            exact ih ws₂ _ (by simpa using heq)
  rw [hindep bs (List.replicate bs.length true) _ (List.length_replicate ..).symm]
  exact evalGateStepW_foldl gs vals bs.length hlen

/-- Exact evaluation equivalence: `evalB2CircuitW (encB2CircuitW C) z = C.eval z` for every
`B2Circuit` `C` and input `Word` `z`. -/
theorem evalB2CircuitW_spec (C : B2Circuit) (z : Word) :
    evalB2CircuitW (encB2CircuitW C) z = C.eval z := by
  have hlen_gs : C.gates.length ≤ (encodeWordList (C.gates.map encB2GateW)).length := by
    clear * -
    induction C.gates with
    | nil => exact Nat.zero_le _
    | cons g gs ih =>
        simp only [List.map_cons, encodeWordList, pairWord_length, List.length_cons]
        omega
  dsimp only [evalB2CircuitW, encB2CircuitW, initWireValsLoopW, evalGateLoopW]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hstep' := evalGateStepW_foldl_word (encodeWordList (C.gates.map encB2GateW))
    C.gates (padInput C.varCount z) hlen_gs
  rw [padInput_length] at hstep'
  rw [revVals_foldl_padInput_word, fstWord_pairWord, List.length_replicate, hstep',
    sndWord_pairWord]
  cases ho : C.out with
  | const b =>
      simp only [encB2OutW, fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, ↓reduceIte,
        headBitBool, List.headD_cons, B2Circuit.eval, ho, B2Out.eval]
  | wire idx neg =>
      simp only [encB2OutW, fstWord_pairWord, sndWord_pairWord, List.replicate_succ,
        List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, revValsGet_spec,
        headBitBool, List.headD_cons, B2Circuit.eval, ho, B2Out.eval]

private theorem sndWord_length_lt_of_ne_nil {w : Word} (hne : w.isEmpty = false) :
    (sndWord w).length + 1 ≤ w.length := by
  unfold sndWord
  cases hu : unpairWord w with
  | none =>
      simp only [Option.getD_none, List.length_nil]
      cases w with
      | nil => cases hne
      | cons _ _ => simp
  | some p =>
      rcases p with ⟨a, b⟩
      simp only [Option.getD_some]
      have hw : w = SATCertificate.unary a.length ++ a ++ b := by
        simp only [unpairWord] at hu
        cases hp : SATCertificate.parseUnary w with
        | none => rw [hp] at hu; cases hu
        | some nw =>
            rcases nw with ⟨n, rest⟩
            rw [hp] at hu
            dsimp only at hu
            split at hu
            · next hle =>
                rcases Option.some.inj hu with ⟨rfl, rfl⟩
                have hlen : (rest.take n).length = n := by rw [List.length_take]; omega
                rw [SATCertificate.parseUnary_sound hp, hlen, List.append_assoc,
                  List.take_append_drop]
            · cases hu
      rw [hw]
      simp only [List.length_append, SATCertificate.unary_length]
      omega

private theorem fst_snd_length_lt_of_ne_nil {w : Word} (hne : w.isEmpty = false) :
    (fstWord w).length + (sndWord w).length + 1 ≤ w.length := by
  have h1 := fstWord_length_le w
  have h2 := sndWord_length_lt_of_ne_nil hne
  cases hu : unpairWord w with
  | none =>
      cases w with
      | nil => cases hne
      | cons _ _ =>
          simp only [fstWord, sndWord, hu, Option.getD_none, List.length_nil, List.length_cons]
          omega
  | some ab =>
      have hw : pairWord ab.1 ab.2 = w := by
        unfold unpairWord at hu
        cases hp : SATCertificate.parseUnary w with
        | none => rw [hp] at hu; cases hu
        | some nw =>
            rcases nw with ⟨n, rest⟩
            rw [hp] at hu; dsimp only at hu
            split at hu
            · have hEq := Option.some.inj hu
              have hlen : (rest.take n).length = n := by rw [List.length_take]; omega
              rw [← hEq]
              dsimp only [pairWord]
              rw [hlen, List.append_assoc, List.take_append_drop]
              exact (SATCertificate.parseUnary_sound hp).symm
            · cases hu
      simp only [fstWord, sndWord, hu, Option.getD_some]
      rw [← hw, pairWord_length]; omega

private theorem core_initWireValsLoopW {nFn zFn : Word → Word}
    (hn : CorePolyTimeFn nFn) (hz : CorePolyTimeFn zFn) :
    CorePolyTimeFn (fun u => initWireValsLoopW (nFn u) (zFn u)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let remN := fstWord acc
    if remN.isEmpty then acc else pairWord remN.tail (initWireValsStepW (sndWord acc))
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hremN := core_fst_of hacc
  have hstZ := core_snd_of hacc
  have hstepZ : CorePolyTimeFn (fun p => initWireValsStepW (sndWord (fstWord (sndWord p)))) :=
    core_pair (core_revValsPush (core_fst_of hstZ) (core_headBitBool (core_snd_of hstZ)))
      (core_tailW_of (core_snd_of hstZ))
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hremN) hacc
      (core_pair (core_tailW_of hremN) hstepZ)).of_eq fun p => by
      dsimp only [step]
      cases (fstWord (fstWord (sndWord p))).isEmpty <;> rfl
  rcases hn with ⟨wn⟩
  rcases hz with ⟨wz⟩
  have hn' : CorePolyTimeFn nFn := ⟨wn⟩
  have hz' : CorePolyTimeFn zFn := ⟨wz⟩
  let cB := 20 * wn.coeff + wz.coeff + 6
  let kB := max wn.deg wz.deg
  have hloop := core_loopBits_bounded hn'
    (core_pair hn' (core_pair (core_const (pairWord [] [])) hz')) hstep
    (fun u acc => ∃ remN revL remZ : Word, ∃ k : Nat,
      remN.length + k = (nFn u).length ∧
      acc = pairWord remN (pairWord (pairWord (List.replicate k true) revL) remZ) ∧
      revL.length ≤ 3 * k ∧
      remZ.length ≤ (zFn u).length)
    cB kB
    (fun u => ⟨nFn u, [], zFn u, 0, Nat.add_zero _, rfl, Nat.zero_le _, Nat.le_refl _⟩)
    (fun u _ acc ⟨remN, revL, remZ, k, hsum, hacc, hrev, hrz⟩ => by
      subst hacc
      have h1_pow : 1 ≤ (u.length + 1) ^ kB := Nat.one_le_pow kB _ (Nat.succ_pos _)
      have hn_le : (nFn u).length ≤ wn.coeff * (u.length + 1) ^ kB :=
        (wn.toPolyWitness.len_le u).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hz_le : (zFn u).length ≤ wz.coeff * (u.length + 1) ^ kB :=
        (wz.toPolyWitness.len_le u).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      have hlen_acc :
          (pairWord remN (pairWord (pairWord (List.replicate k true) revL) remZ)).length ≤
            2 * remN.length + 12 * k + 2 * revL.length + remZ.length + 5 := by
        simp only [pairWord_length, List.length_replicate]; omega
      have hrem_bd : remN.length ≤ wn.coeff * (u.length + 1) ^ kB := by omega
      have hkl : k ≤ wn.coeff * (u.length + 1) ^ kB := by omega
      have hrev_bd : revL.length ≤ 3 * (wn.coeff * (u.length + 1) ^ kB) :=
        hrev.trans (Nat.mul_le_mul_left 3 hkl)
      have hrz_bd : remZ.length ≤ wz.coeff * (u.length + 1) ^ kB := hrz.trans hz_le
      have hbd :
          (pairWord remN (pairWord (pairWord (List.replicate k true) revL) remZ)).length ≤
            cB * (u.length + 1) ^ kB := by
        calc (pairWord remN (pairWord (pairWord (List.replicate k true) revL) remZ)).length
            ≤ 2 * remN.length + 12 * k + 2 * revL.length + remZ.length + 5 := hlen_acc
          _ ≤ 2 * (wn.coeff * (u.length + 1) ^ kB) +
                12 * (wn.coeff * (u.length + 1) ^ kB) +
                2 * (3 * (wn.coeff * (u.length + 1) ^ kB)) +
                wz.coeff * (u.length + 1) ^ kB + 6 * (u.length + 1) ^ kB := by
              clear * - hrem_bd hkl hrev_bd hrz_bd h1_pow; omega
          _ = cB * (u.length + 1) ^ kB := by dsimp [cB]; ring
      refine ⟨hbd, ?_⟩
      cases remN with
      | nil =>
          refine ⟨[], revL, remZ, k, hsum, ?_, hrev, hrz⟩
          simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
      | cons _ rs =>
          refine ⟨rs, pairWord [headBitBool remZ] revL, remZ.tail, k + 1, ?_, ?_, ?_, ?_⟩
          · simp only [List.length_cons] at hsum; omega
          · simp only [step, initWireValsStepW, revValsPush, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons,
              ← List.replicate_succ]
          · simp only [pairWord_length, List.length_singleton]; omega
          · simp only [List.length_tail]; omega)
  have hfold_eq : ∀ (u xs remN stZ : Word), remN.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord remN stZ) =
        pairWord [] (xs.foldl (fun ps _ => initWireValsStepW ps) stZ) := by
    intro u xs
    induction xs with
    | nil =>
        intro remN stZ hlen
        cases remN with
        | nil => rfl
        | cons _ _ => simp at hlen
    | cons _ xs ih =>
        intro remN stZ hlen
        cases remN with
        | nil => simp at hlen
        | cons _ rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            exact ih rs (initWireValsStepW stZ) (Nat.succ.inj hlen)
  exact (core_fst_of (core_snd_of hloop)).of_eq fun u => by
    dsimp only [initWireValsLoopW]
    rw [hfold_eq u (nFn u) (nFn u) _ rfl, sndWord_pairWord]

/-- `evalB2CircuitW (fstWord u) (sndWord u)` is computable in `CorePolyTimeFn`. -/
theorem core_evalB2CircuitW :
    CorePolyTimeFn (fun u => [evalB2CircuitW (fstWord u) (sndWord u)]) := by
  have hnU : CorePolyTimeFn (fun u => fstWord (fstWord u)) := core_fst_of core_fst
  have hgsW : CorePolyTimeFn (fun u => fstWord (sndWord (fstWord u))) :=
    core_fst_of (core_snd_of core_fst)
  have houtW : CorePolyTimeFn (fun u => sndWord (sndWord (fstWord u))) :=
    core_snd_of (core_snd_of core_fst)
  have hvalsInit := core_initWireValsLoopW hnU core_snd
  have hgateLoop : CorePolyTimeFn (fun u =>
      evalGateLoopW (fstWord (sndWord (fstWord u)))
        (initWireValsLoopW (fstWord (fstWord u)) (sndWord u))) := by
    have hfold := core_loopBits_bounded hgsW (core_pair hgsW hvalsInit) core_evalGateStepW
      (fun u acc => ∃ rem revL : Word, ∃ L : Nat,
        acc = pairWord rem (pairWord (List.replicate L true) revL) ∧
        rem.length + L ≤ (fstWord (fstWord u)).length + (fstWord (sndWord (fstWord u))).length ∧
        revL.length ≤ 3 * L)
      20 1
      (fun u => by
        dsimp only [initWireValsLoopW]
        rw [revVals_foldl_padInput_word (fstWord (fstWord u)) (sndWord u), fstWord_pairWord]
        have hrev : ((padInput (fstWord (fstWord u)).length (sndWord u)).reverse.map
            fun b => [b]).length = (fstWord (fstWord u)).length := by
          simp [padInput_length]
        have hlen := encodeWordList_length_le 1
          ((padInput (fstWord (fstWord u)).length (sndWord u)).reverse.map fun b => [b])
          (fun w hw => by
            obtain ⟨b, _, rfl⟩ := List.mem_map.mp hw; exact Nat.le_refl _)
        rw [hrev] at hlen
        exact ⟨fstWord (sndWord (fstWord u)), _, (fstWord (fstWord u)).length, rfl,
          by omega, by omega⟩)
      (fun u _ acc ⟨rem, revL, L, hacc, hsum, hrev⟩ => by
        subst hacc
        have hbd : (pairWord rem (pairWord (List.replicate L true) revL)).length ≤
            20 * (u.length + 1) ^ 1 := by
          have h1 := fstWord_length_le (fstWord u)
          have h2 := fstWord_length_le u
          have h3 := fstWord_length_le (sndWord (fstWord u))
          have h4 := sndWord_length_le (fstWord u)
          simp only [pairWord_length, List.length_replicate, Nat.pow_one]
          omega
        refine ⟨hbd, ?_⟩
        dsimp only [evalGateStepW]
        rw [fstWord_pairWord, sndWord_pairWord]
        cases hrem : rem.isEmpty with
        | true => exact ⟨rem, revL, L, rfl, hsum, hrev⟩
        | false =>
            have hlt := sndWord_length_lt_of_ne_nil hrem
            simp only [revValsPush, fstWord_pairWord, sndWord_pairWord]
            refine ⟨sndWord rem, pairWord [evalB2OpBits (fstWord (fstWord rem))
              (revValsGet (pairWord (List.replicate L true) revL)
                (fstWord (sndWord (fstWord rem))))
              (revValsGet (pairWord (List.replicate L true) revL)
                (sndWord (sndWord (fstWord rem))))] revL,
              L + 1, rfl, by omega, ?_⟩
            simp only [pairWord_length, List.length_singleton]; omega)
    exact (core_snd_of hfold).of_eq fun _ => rfl
  have hcond := core_isNil_of (core_fst_of houtW)
  have hnegBit := core_headBitBool (core_snd_of houtW)
  have hwireBit := core_revValsGet hgateLoop (core_tailW_of (core_fst_of houtW))
  have hxor : CorePolyTimeFn (fun u =>
      [xor (revValsGet (evalGateLoopW (fstWord (sndWord (fstWord u)))
          (initWireValsLoopW (fstWord (fstWord u)) (sndWord u)))
          (fstWord (sndWord (sndWord (fstWord u)))).tail)
        (headBitBool (sndWord (sndWord (sndWord (fstWord u)))))]) :=
    (core_iteBool (hwireBit.of_eq fun _ => rfl) (core_notBit hnegBit) hnegBit).of_eq fun u => by
      cases revValsGet _ _ <;> cases headBitBool _ <;> rfl
  exact (core_iteBool hcond hnegBit hxor).of_eq fun u => by
    unfold evalB2CircuitW
    dsimp only
    cases (fstWord (sndWord (sndWord (fstWord u)))).isEmpty <;> rfl

/-! ## Section 2: Unary Modular Arithmetic, Matrix RREF, and Berlekamp–Welch Decoding -/

open PNP.ImpagliazzoFiveWorldsCore (dropUnary dropUnary_eq core_dropUnary takeUnary takeUnary_eq
  core_takeUnary revWord revWord_eq)
open PNP.HardnessVsRandomnessNW (polyScale evalZModPoly_add evalZModPoly_sub evalZModPoly_scale)

/-- `pairWord a b` is always nonempty (`isEmpty = false`). -/
theorem pairWord_ne_nil (a b : Word) : (pairWord a b).isEmpty = false := by
  cases hp : pairWord a b with
  | nil =>
      have hlen := congrArg List.length hp
      simp only [pairWord_length, List.length_nil] at hlen
      omega
  | cons _ _ => rfl

/-- Reverse an `encodeWordList`-encoded list `xsW`. -/
def wlRevW (xsW : Word) : Word :=
  sndWord (xsW.foldl (fun acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (pairWord (fstWord rem) (sndWord acc)))
    (pairWord xsW []))

private theorem wlRevW_step_eq (xs : List Word) :
    ∀ (k : Nat) (acc : Word), xs.length ≤ k →
      (List.replicate k true).foldl (fun a _ =>
        let rem := fstWord a
        if rem.isEmpty then a else pairWord (sndWord rem) (pairWord (fstWord rem) (sndWord a)))
        (pairWord (encodeWordList xs) acc) =
      pairWord [] (List.foldl (fun a w => pairWord w a) acc xs) := by
  induction xs with
  | nil =>
      intro k acc _
      induction k generalizing acc with
      | zero => rfl
      | succ k ih =>
          rw [List.replicate_succ, List.foldl_cons]
          have hnil : encodeWordList [] = [] := rfl
          simp only [hnil, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
          exact ih acc (Nat.zero_le _)
  | cons x xs ih =>
      intro k acc hk
      cases k with
      | zero => simp at hk
      | succ k =>
          rw [List.replicate_succ, List.foldl_cons]
          simp only [encodeWordList, fstWord_pairWord, sndWord_pairWord, pairWord_ne_nil,
            Bool.false_eq_true, ↓reduceIte]
          exact ih k (pairWord x acc) (by simp at hk; omega)

/-- `wlRevW` reverses `encodeWordList xs` verbatim. -/
theorem wlRevW_spec (xs : List Word) :
    wlRevW (encodeWordList xs) = encodeWordList xs.reverse := by
  have hfold_rev : ∀ (ys acc : List Word),
      ys.foldl (fun a w => pairWord w a) (encodeWordList acc) =
        encodeWordList (ys.reverse ++ acc) := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons y ys ih =>
        intro acc
        rw [List.foldl_cons]
        change ys.foldl (fun a w => pairWord w a) (encodeWordList (y :: acc)) = _
        rw [ih, List.reverse_cons, List.append_assoc, List.singleton_append]
  have hindep : ∀ (w₁ w₂ acc : Word), w₁.length = w₂.length →
      w₁.foldl (fun a _ =>
        let rem := fstWord a
        if rem.isEmpty then a else pairWord (sndWord rem) (pairWord (fstWord rem) (sndWord a)))
        acc =
      w₂.foldl (fun a _ =>
        let rem := fstWord a
        if rem.isEmpty then a else pairWord (sndWord rem) (pairWord (fstWord rem) (sndWord a)))
        acc := by
    intro w₁
    induction w₁ with
    | nil => intro w₂ acc h; cases w₂ with | nil => rfl | cons _ _ => simp at h
    | cons _ ws₁ ih =>
        intro w₂ acc h
        cases w₂ with
        | nil => simp at h
        | cons _ ws₂ =>
            simp only [List.foldl_cons]
            exact ih ws₂ _ (by simpa using h)
  dsimp only [wlRevW]
  rw [hindep (encodeWordList xs) (List.replicate (encodeWordList xs).length true) _
    (List.length_replicate ..).symm]
  have hlen : xs.length ≤ (encodeWordList xs).length := by
    clear * -
    induction xs with
    | nil => exact Nat.zero_le _
    | cons y ys ih => simp only [encodeWordList, pairWord_length, List.length_cons]; omega
  rw [wlRevW_step_eq xs (encodeWordList xs).length [] hlen, sndWord_pairWord]
  simpa only [encodeWordList, List.append_nil] using hfold_rev xs []

/-- `wlRevW` lies in `CorePolyTimeFn`. -/
theorem core_wlRevW {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => wlRevW (f u)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord (sndWord rem) (pairWord (fstWord rem) (sndWord acc))
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_snd_of hrem) (core_pair (core_fst_of hrem) hout))).of_eq fun _ => rfl
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hloop := core_loopBits_bounded hf' (core_pair hf' (core_const [])) hstep
    (fun u acc => ∃ rem out : Word, acc = pairWord rem out ∧
      2 * rem.length + out.length ≤ 2 * (f u).length)
    (4 * wf.coeff + 2) wf.deg
    (fun u => ⟨f u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc, hsum⟩ => by
      subst hacc
      have hf_le := wf.toPolyWitness.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hbd : (pairWord rem out).length ≤ (4 * wf.coeff + 2) * (u.length + 1) ^ wf.deg := by
        rw [pairWord_length]
        calc 2 * rem.length + out.length + 1 ≤ 2 * (f u).length + 1 := by omega
          _ ≤ 2 * (wf.coeff * (u.length + 1) ^ wf.deg) + 1 * (u.length + 1) ^ wf.deg := by
              clear * - hf_le h1; omega
          _ ≤ (4 * wf.coeff + 2) * (u.length + 1) ^ wf.deg := by
              nlinarith [wf.coeff]
      refine ⟨hbd, ?_⟩
      cases hrem : rem.isEmpty with
      | true =>
          exact ⟨rem, out, by simp only [step, fstWord_pairWord, hrem, ↓reduceIte], hsum⟩
      | false =>
          have hpair := fst_snd_length_lt_of_ne_nil hrem
          refine ⟨sndWord rem, pairWord (fstWord rem) out,
            by simp only [step, fstWord_pairWord, sndWord_pairWord, hrem, Bool.false_eq_true,
              ↓reduceIte], ?_⟩
          rw [pairWord_length]
          omega)
  exact (core_snd_of hloop).of_eq fun _ => rfl

/-- Get element `idxU.length` (default `[]`) from an `encodeWordList`-encoded list `xsW`. -/
def wlGetW (xsW idxU : Word) : Word :=
  fstWord (idxU.foldl (fun rem _ => sndWord rem) xsW)

/-- `wlGetW` extracts `xs.getD k []` from `encodeWordList xs`. -/
theorem wlGetW_spec (xs : List Word) (k : Nat) :
    wlGetW (encodeWordList xs) (List.replicate k true) = xs.getD k [] := by
  have hsnd : ∀ (m : Nat) (ys : List Word),
      (List.replicate m true).foldl (fun rem _ => sndWord rem) (encodeWordList ys) =
        encodeWordList (ys.drop m) := by
    intro m; induction m with
    | zero => intro ys; simp
    | succ m ih =>
        intro ys
        cases ys with
        | nil =>
            rw [List.replicate_succ, List.foldl_cons]
            have hsn : sndWord (encodeWordList []) = encodeWordList [] := rfl
            simp only [hsn, ih [], List.drop_nil]
        | cons y ys' =>
            rw [List.replicate_succ, List.foldl_cons, encodeWordList, sndWord_pairWord, ih]
            rfl
  dsimp only [wlGetW]
  rw [hsnd]
  cases hk : xs[k]? with
  | none =>
      have hle : xs.length ≤ k := by
        by_contra hlt
        rw [List.getElem?_eq_getElem (Nat.lt_of_not_ge hlt)] at hk
        cases hk
      rw [List.drop_eq_nil_iff.mpr hle, List.getD_eq_getElem?_getD, hk, Option.getD_none]
      rfl
  | some y =>
      have hlt : k < xs.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hk
        cases hk
      rw [List.drop_eq_getElem_cons hlt, encodeWordList, fstWord_pairWord,
        List.getD_eq_getElem?_getD, hk, Option.getD_some]
      exact Option.some.inj (by rw [← hk, List.getElem?_eq_getElem hlt])

/-- `wlGetW` lies in `CorePolyTimeFn`. -/
theorem core_wlGetW {xsFn idxFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hidx : CorePolyTimeFn idxFn) :
    CorePolyTimeFn (fun u => wlGetW (xsFn u) (idxFn u)) := by
  rcases hxs with ⟨wxs⟩
  have hxs' : CorePolyTimeFn xsFn := ⟨wxs⟩
  have hfold := core_loopBits_bounded hidx hxs' (core_snd_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (xsFn u).length) wxs.coeff wxs.deg
    (fun _ => Nat.le_refl _)
    (fun u _ acc hacc =>
      ⟨Nat.le_trans hacc (wxs.toPolyWitness.len_le u), Nat.le_trans (sndWord_length_le acc) hacc⟩)
  exact (core_fst_of hfold).of_eq fun _ => rfl

/-- Build `encodeWordList ((List.range n).map (fun k => f (1^k)))` by bounded index fold. -/
def wlBuildRange (nU : Word) (f : Word → Word) : Word :=
  wlRevW ((List.range nU.length).foldl (fun acc k => pairWord (f (List.replicate k true)) acc) [])

/-- `wlBuildRange` builds `encodeWordList ((List.range n).map (fun k => f (1^k)))`. -/
theorem wlBuildRange_eq (n : Nat) (f : Word → Word) :
    wlBuildRange (List.replicate n true) f =
      encodeWordList ((List.range n).map (fun k => f (List.replicate k true))) := by
  have hgen : ∀ m : Nat,
      (List.range m).foldl (fun acc k => pairWord (f (List.replicate k true)) acc) [] =
        encodeWordList (((List.range m).map (fun k => f (List.replicate k true))).reverse) := by
    intro m; induction m with
    | zero => rfl
    | succ m ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
          List.map_append, List.map_singleton, List.reverse_append, List.reverse_singleton,
          List.singleton_append]
        rfl
  dsimp only [wlBuildRange]
  rw [List.length_replicate, hgen n, wlRevW_spec, List.reverse_reverse]

/-- `wlBuildRange` lies in `CorePolyTimeFn` under a polynomial per-item length bound. -/
theorem core_wlBuildRange {lenFn : Word → Word} {f : Word → Word → Word}
    (hlen : CorePolyTimeFn lenFn)
    (hf : CorePolyTimeFn (fun p => f (fstWord p) (sndWord p)))
    (cF kF : Nat)
    (hfBd : ∀ u k, k < (lenFn u).length → (f u (List.replicate k true)).length ≤
      cF * (u.length + 1) ^ kF) :
    CorePolyTimeFn (fun u => wlBuildRange (lenFn u) (f u)) := by
  rcases hlen with ⟨wlen⟩
  have hlen' : CorePolyTimeFn lenFn := ⟨wlen⟩
  let cB := wlen.coeff * (2 * cF + 2) + 1
  let kB := wlen.deg + kF
  let stepFn (u kW acc : Word) : Word := pairWord (f u kW) acc
  have hstep : CorePolyTimeFn (fun p =>
      stepFn (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_pair
      ((core_comp hf (core_pair core_fst (core_fst_of core_snd))).of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord])
      (core_snd_of core_snd)
  have hfold := core_boundedIndexFold hlen' (core_const []) hstep
    (fun u k acc => k ≤ (lenFn u).length ∧
      acc.length ≤ k * (2 * (cF * (u.length + 1) ^ kF) + 1))
    cB kB
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun u k acc hk ⟨_, hacc⟩ => by
      have hfk := hfBd u k hk
      refine ⟨hk, ?_⟩
      dsimp only [stepFn]
      rw [pairWord_length, Nat.add_mul, Nat.one_mul]
      have hstep_len : 2 * (f u (List.replicate k true)).length + 1 ≤
          2 * (cF * (u.length + 1) ^ kF) + 1 := by omega
      exact Nat.le_trans (by omega) (Nat.add_le_add hacc hstep_len))
    (fun u k acc ⟨hk, hacc⟩ => by
      have hlen_bd := hk.trans (wlen.toPolyWitness.len_le u)
      have h1f : 1 ≤ (u.length + 1) ^ kF := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have h2f : 2 * (cF * (u.length + 1) ^ kF) + 1 ≤
          2 * cF * (u.length + 1) ^ kF + (u.length + 1) ^ kF := by
        rw [Nat.mul_assoc]; exact Nat.add_le_add_left h1f _
      have hmul : k * (2 * (cF * (u.length + 1) ^ kF) + 1) ≤
          (wlen.coeff * (u.length + 1) ^ wlen.deg) *
            (2 * cF * (u.length + 1) ^ kF + (u.length + 1) ^ kF) :=
        Nat.mul_le_mul hlen_bd h2f
      have hexp : (wlen.coeff * (u.length + 1) ^ wlen.deg) *
            (2 * cF * (u.length + 1) ^ kF + (u.length + 1) ^ kF) =
          wlen.coeff * (2 * cF + 1) * (u.length + 1) ^ kB := by
        dsimp only [kB]; rw [Nat.pow_add]; ring
      refine hacc.trans (hmul.trans (hexp ▸ Nat.mul_le_mul_right _ ?_))
      dsimp only [cB]
      exact le_trans (Nat.mul_le_mul_left _ (by omega)) (Nat.le_succ _))
  exact (core_wlRevW hfold).of_eq fun u => rfl

/-! ### Subsection 2A: Self-Contained Unary DivMod and Choice-Free `ZMod q` Ops -/

private def uDivModStep (qU _idxW st : Word) : Word :=
  let blk := fstWord st
  let rem := sndWord st
  if unaryLe qU (true :: rem) then pairWord (true :: blk) []
  else pairWord blk (true :: rem)

/-- Unary quotient-and-remainder `(1^(x / q), 1^(x % q))` for `qU = 1^q`, `idxU = 1^x`. -/
def uDivMod (qU idxU : Word) : Word :=
  (List.range idxU.length).foldl
    (fun st k => uDivModStep qU (List.replicate k true) st) (pairWord [] [])

private theorem uDivMod_inv (q : Nat) (hq : 0 < q) :
    ∀ k : Nat,
      let st := (List.range k).foldl
        (fun st i => uDivModStep (List.replicate q true) (List.replicate i true) st)
        (pairWord [] [])
      (fstWord st).length = k / q ∧
      (sndWord st).length = k % q ∧
      (∀ b ∈ fstWord st, b = true) ∧
      (∀ b ∈ sndWord st, b = true) := by
  intro k
  induction k with
  | zero => simp [fstWord_pairWord, sndWord_pairWord]
  | succ k ih =>
      rcases ih with ⟨hblk, hrem, hbt, hrt⟩
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      generalize hprev : (List.range k).foldl
        (fun st i => uDivModStep (List.replicate q true) (List.replicate i true) st)
        (pairWord [] []) = prev at hblk hrem hbt hrt ⊢
      dsimp only [uDivModStep]
      rw [unaryLe_eq, List.length_replicate, List.length_cons, hrem]
      have hmod_lt : k % q < q := Nat.mod_lt k hq
      have hdiv_eq : k / q * q + k % q = k := Nat.div_add_mod' k q
      by_cases hc' : q ≤ k % q + 1
      · have hk1 : k + 1 = (k / q + 1) * q := by
          calc k + 1 = k / q * q + k % q + 1 := by omega
            _ = k / q * q + q := by omega
            _ = (k / q + 1) * q := by ring
        simp only [hc', decide_true, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
          List.length_cons, hblk]
        refine ⟨?_, ?_, fun b hb => ?_, fun _ hb => by cases hb⟩
        · rw [hk1, Nat.mul_div_cancel _ hq]
        · rw [hk1, Nat.mul_mod_left]; rfl
        · rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact hbt b hb'
      · simp only [hc', decide_false, Bool.false_eq_true, ↓reduceIte, fstWord_pairWord,
          sndWord_pairWord, List.length_cons, hblk]
        have hlt : k % q + 1 < q := by omega
        have hk1_div : (k + 1) / q = k / q := by
          have hk' : k + 1 = q * (k / q) + (k % q + 1) := by
            calc k + 1 = k / q * q + k % q + 1 := by omega
              _ = q * (k / q) + (k % q + 1) := by ring
          rw [hk', Nat.mul_add_div hq, Nat.div_eq_of_lt hlt, Nat.add_zero]
        have hk1_mod : (k + 1) % q = k % q + 1 := by
          have hk' : k + 1 = q * (k / q) + (k % q + 1) := by
            calc k + 1 = k / q * q + k % q + 1 := by omega
              _ = q * (k / q) + (k % q + 1) := by ring
          rw [hk', Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
        refine ⟨hk1_div.symm, by rw [hrem]; exact hk1_mod.symm, hbt, fun b hb => ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'; rfl; exact hrt b hb'

/-- Unary division quotient and remainder `(1^(idx / q), 1^(idx % q))` for `0 < q`. -/
theorem uDivMod_eq {q idx : Nat} (hq : 0 < q) :
    fstWord (uDivMod (List.replicate q true) (List.replicate idx true)) =
      List.replicate (idx / q) true ∧
    sndWord (uDivMod (List.replicate q true) (List.replicate idx true)) =
      List.replicate (idx % q) true := by
  have hinv := uDivMod_inv q hq idx
  simp only [uDivMod, List.length_replicate] at hinv ⊢
  exact ⟨bt_eq_replicate_of_allTrue hinv.2.2.1 |>.trans (by rw [hinv.1]),
    bt_eq_replicate_of_allTrue hinv.2.2.2 |>.trans (by rw [hinv.2.1])⟩

/-- `uDivMod` lies in `CorePolyTimeFn`. -/
theorem core_uDivMod {qFn idxFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (hidx : CorePolyTimeFn idxFn) :
    CorePolyTimeFn (fun u => uDivMod (qFn u) (idxFn u)) := by
  rcases hidx with ⟨widx⟩
  let Inv (u : Word) (k : Nat) (st : Word) : Prop :=
    ∃ blk rem, st = pairWord blk rem ∧ blk.length + rem.length ≤ k ∧ k ≤ (idxFn u).length
  have hfold := core_boundedIndexFold (budgetFn := idxFn) (initFn := fun _ => pairWord [] [])
    (stepFn := fun u _ st => uDivModStep (qFn u) [] st)
    ⟨widx⟩ (core_const (pairWord [] []))
    (by
      have hst := core_snd_of core_snd
      have hq' := core_comp hq core_fst
      have hblk := core_fst_of hst
      have hrem := core_snd_of hst
      exact (core_iteBool (core_unaryLe hq' (core_consBit_of hrem true))
        (core_pair (core_consBit_of hblk true) (core_const []))
        (core_pair hblk (core_consBit_of hrem true))).of_eq fun _ => rfl)
    Inv (4 * widx.coeff + 9) widx.deg
    (fun _ => ⟨[], [], rfl, by simp, Nat.zero_le _⟩)
    (fun u k st hk ⟨blk, rem, hst, hsum, _⟩ => by
      subst hst
      dsimp only [uDivModStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · exact ⟨true :: blk, [], rfl, by simp; omega, hk⟩
      · exact ⟨blk, true :: rem, rfl, by simp; omega, hk⟩)
    (fun u k st ⟨blk, rem, hst, hsum, _⟩ => by
      subst hst
      have hw : (idxFn u).length ≤ widx.coeff * (u.length + 1) ^ widx.deg :=
        widx.toPolyWitness.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ widx.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      rw [pairWord_length]
      have hk : k ≤ widx.coeff * (u.length + 1) ^ widx.deg := (by assumption : k ≤ (idxFn u).length).trans hw
      calc 2 * blk.length + rem.length + 1 ≤ 2 * k + 1 := by omega
        _ ≤ 2 * (widx.coeff * (u.length + 1) ^ widx.deg) + 1 := by omega
        _ ≤ (4 * widx.coeff + 9) * (u.length + 1) ^ widx.deg := by nlinarith)
  exact hfold.of_eq fun _ => rfl

/-- Unary modulo `1^(x % q)`. -/
def uMod (qU xU : Word) : Word := sndWord (uDivMod qU xU)

/-- `uMod (1^q) (1^x) = 1^(x % q)` when `0 < q`. -/
theorem uMod_eq {q x : Nat} (hq : 0 < q) :
    uMod (List.replicate q true) (List.replicate x true) = List.replicate (x % q) true :=
  (uDivMod_eq hq).2

/-- `uMod` lies in `CorePolyTimeFn`. -/
theorem core_uMod {qFn xFn : Word → Word} (hq : CorePolyTimeFn qFn)
    (hx : CorePolyTimeFn xFn) : CorePolyTimeFn (fun u => uMod (qFn u) (xFn u)) :=
  core_snd_of (core_uDivMod hq hx)

/-- Unary addition modulo `q`. -/
def uAddMod (qU aU bU : Word) : Word := uMod qU (aU ++ bU)

/-- Unary subtraction modulo `q` (exact on `a, b < q`). -/
def uSubMod (qU aU bU : Word) : Word :=
  if unaryLe bU aU then uMod qU (dropUnary bU aU) else uMod qU (dropUnary bU (aU ++ qU))

/-- Unary multiplication modulo `q` (exact when `aU, bU` are all-`true` unary words). -/
def uMulMod (qU aU bU : Word) : Word := uMod qU (btUnaryMul aU bU)

/-- `uAddMod` lies in `CorePolyTimeFn`. -/
theorem core_uAddMod {qFn aFn bFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => uAddMod (qFn u) (aFn u) (bFn u)) :=
  core_uMod hq (core_append ha hb)

/-- `uSubMod` lies in `CorePolyTimeFn`. -/
theorem core_uSubMod {qFn aFn bFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => uSubMod (qFn u) (aFn u) (bFn u)) :=
  (core_iteBool (core_unaryLe hb ha)
    (core_uMod hq (core_dropUnary hb ha))
    (core_uMod hq (core_dropUnary hb (core_append ha hq)))).of_eq fun _ => rfl

/-- `uMulMod` lies in `CorePolyTimeFn`. -/
theorem core_uMulMod {qFn aFn bFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun u => uMulMod (qFn u) (aFn u) (bFn u)) :=
  core_uMod hq (core_btUnaryMul ha hb)

/-- Choice-free modular inverse over `ZMod q`: smallest `k < q` with `(a.val * k) % q = 1`
(`0` if none). -/
def zmodInv (q : Nat) (a : ZMod q) : ZMod q :=
  (((List.range q).find? fun k => decide ((a.val * k) % q = 1)).getD 0 : Nat)

private theorem zmod_exists_inv {q : Nat} (hq : Nat.Prime q) {a : ZMod q} (ha : a ≠ 0) :
    ∃ k < q, (a.val * k) % q = 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let f : Fin q → Fin q := fun k => ⟨(a.val * k.1) % q, Nat.mod_lt _ hq.pos⟩
  have hinj : ∀ x ∈ List.finRange q, ∀ y ∈ List.finRange q, f x = f y → x = y := by
    intro x _ y _ hxy
    have hval : (a.val * x.1) % q = (a.val * y.1) % q := Fin.ext_iff.mp hxy
    have hzd : a * ((x.1 : ZMod q) - (y.1 : ZMod q)) = 0 := by
      have hm : (a * (x.1 : ZMod q) : ZMod q) = a * (y.1 : ZMod q) := by
        apply ZMod.val_injective q
        rw [ZMod.val_mul, ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast,
          Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2]
        exact hval
      rw [mul_sub, sub_eq_zero]
      exact hm
    rcases zmod_mul_eq_zero_of_prime hq hzd with rfl | hsub
    · exact absurd rfl ha
    · have hxy' : (x.1 : ZMod q) = (y.1 : ZMod q) := sub_eq_zero.mp hsub
      have hxv := congrArg ZMod.val hxy'
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt x.2, Nat.mod_eq_of_lt y.2] at hxv
      exact Fin.ext hxv
  let y1 : Fin q := ⟨1, hq.one_lt⟩
  have hy1 : y1 ∈ (List.finRange q).map f := by
    by_contra hnot
    let ys := (List.finRange q).filter (fun z => decide (z ≠ y1))
    have hle : (List.finRange q).length ≤ ys.length :=
      HardnessVsRandomnessNW.nodup_length_le_of_inj_maps f (List.nodup_finRange q)
        (fun x _ => List.mem_filter.mpr
          ⟨List.mem_finRange (f x), decide_eq_true (fun heq => hnot (heq ▸ List.mem_map_of_mem (List.mem_finRange x)))⟩)
        hinj
    have hlt_len : ys.length < (List.finRange q).length := by
      have hy_mem : y1 ∈ List.finRange q := List.mem_finRange y1
      clear hle hnot hinj
      dsimp only [ys]
      generalize List.finRange q = l at hy_mem ⊢
      induction l with
      | nil => cases hy_mem
      | cons z zs ih =>
          simp only [List.filter_cons, List.length_cons]
          by_cases hzy : z = y1
          · subst hzy
            simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
            exact Nat.lt_succ_of_le (List.length_filter_le _ _)
          · simp only [ne_eq, hzy, not_false_eq_true, decide_true, ↓reduceIte, List.length_cons]
            rcases List.mem_cons.mp hy_mem with rfl | hy_zs
            · exact absurd rfl hzy
            · exact Nat.succ_lt_succ (ih hy_zs)
    omega
  obtain ⟨k, _, hfk⟩ := List.mem_map.mp hy1
  exact ⟨k.1, k.2, Fin.ext_iff.mp hfk⟩

private theorem zmod_inv_unique {q : Nat} (hq : Nat.Prime q) {a : ZMod q}
    {k₁ k₂ : Nat} (hk1 : k₁ < q) (hk2 : k₂ < q)
    (h1 : (a.val * k₁) % q = 1) (h2 : (a.val * k₂) % q = 1) : k₁ = k₂ := by
  have : NeZero q := ⟨hq.ne_zero⟩
  have hm : a * ((k₁ : ZMod q) - (k₂ : ZMod q)) = 0 := by
    have heq : (a * (k₁ : ZMod q) : ZMod q) = a * (k₂ : ZMod q) := by
      apply ZMod.val_injective q
      rw [ZMod.val_mul, ZMod.val_mul, ZMod.val_natCast, ZMod.val_natCast,
        Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2, h1, h2]
    rw [mul_sub, sub_eq_zero]; exact heq
  rcases zmod_mul_eq_zero_of_prime hq hm with rfl | hsub
  · simp at h1
  · have hcast : (k₁ : ZMod q) = (k₂ : ZMod q) := sub_eq_zero.mp hsub
    have hv := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hk1, Nat.mod_eq_of_lt hk2] at hv

/-- `zmodInv q a` is the multiplicative inverse of nonzero `a : ZMod q` for prime `q`. -/
theorem zmodInv_mul_cancel {q : Nat} (hq : Nat.Prime q) {a : ZMod q} (ha : a ≠ 0) :
    a * zmodInv q a = 1 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨k0, hk0_lt, hk0_eq⟩ := zmod_exists_inv hq ha
  have hfind : ∃ k, (List.range q).find? (fun k => decide ((a.val * k) % q = 1)) = some k ∧
      k < q ∧ (a.val * k) % q = 1 := by
    cases hf : (List.range q).find? (fun k => decide ((a.val * k) % q = 1)) with
    | none =>
        have hfalse := List.find?_eq_none.mp hf k0 (List.mem_range.mpr hk0_lt)
        simp [hk0_eq] at hfalse
    | some k =>
        exact ⟨k, rfl, List.mem_range.mp (List.mem_of_find?_eq_some hf),
          of_decide_eq_true (List.find?_some (p := fun k => decide ((a.val * k) % q = 1)) hf)⟩
  rcases hfind with ⟨k, hfk, hk_lt, hk_eq⟩
  have hinv_eq : zmodInv q a = (k : ZMod q) := by
    dsimp only [zmodInv]; rw [hfk, Option.getD_some]
  rw [hinv_eq]
  apply ZMod.val_injective q
  rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, hk_eq, ZMod.val_one'' hq.ne_one]

/-- Unary modular addition `uAddMod` matches `(a + b).val`. -/
theorem zmod_uAddMod_eq {q : Nat} (hq : 0 < q) (a b : ZMod q) :
    uAddMod (List.replicate q true) (List.replicate a.val true) (List.replicate b.val true) =
      List.replicate (a + b).val true := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  dsimp only [uAddMod]
  rw [← List.replicate_add, uMod_eq hq, ZMod.val_add]

/-- Unary modular subtraction `uSubMod` matches `(a - b).val`. -/
theorem zmod_uSubMod_eq {q : Nat} (hq : 0 < q) (a b : ZMod q) :
    uSubMod (List.replicate q true) (List.replicate a.val true) (List.replicate b.val true) =
      List.replicate (a - b).val true := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  dsimp only [uSubMod]
  rw [unaryLe_eq, List.length_replicate, List.length_replicate]
  by_cases hba : b.val ≤ a.val
  · simp only [hba, decide_true, ↓reduceIte, dropUnary_eq, List.length_replicate,
      List.drop_replicate, uMod_eq hq]
    have hval : (a - b).val = (a.val - b.val) % q := by
      have hsub : (a - b : ZMod q) = ((a.val - b.val : Nat) : ZMod q) := by
        rw [Nat.cast_sub hba, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      rw [hsub, ZMod.val_natCast]
    rw [hval]
  · simp only [hba, decide_false, Bool.false_eq_true, ↓reduceIte, dropUnary_eq,
      List.length_replicate, ← List.replicate_add, List.drop_replicate, uMod_eq hq]
    have hval : (a - b).val = (a.val + q - b.val) % q := by
      have hsub : (a - b : ZMod q) = ((a.val + q - b.val : Nat) : ZMod q) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self,
          add_zero, ZMod.natCast_zmod_val]
      rw [hsub, ZMod.val_natCast]
    rw [hval]

/-- Unary modular multiplication `uMulMod` matches `(a * b).val`. -/
theorem zmod_uMulMod_eq {q : Nat} (hq : 0 < q) (a b : ZMod q) :
    uMulMod (List.replicate q true) (List.replicate a.val true) (List.replicate b.val true) =
      List.replicate (a * b).val true := by
  have : NeZero q := ⟨Nat.ne_of_gt hq⟩
  dsimp only [uMulMod]
  rw [bt_eq_replicate_of_allTrue (btUnaryMul_allTrue _ fun _ hb => List.eq_of_mem_replicate hb),
    btUnaryMul_len, List.length_replicate, List.length_replicate, uMod_eq hq, ZMod.val_mul]

private def uInvModStep (qU aU kU acc : Word) : Word :=
  let p := uMulMod qU aU kU
  if unaryLe [true] p && !(unaryLe [true, true] p) then kU else acc

/-- Unary inverse `uInvMod qU aU` via bounded search over `0 ≤ k < q`. -/
def uInvMod (qU aU : Word) : Word :=
  (List.range qU.length).foldl (fun acc k => uInvModStep qU aU (List.replicate k true) acc) []

/-- Unary modular inverse `uInvMod` matches `(zmodInv q a).val` for prime `q` and `a ≠ 0`. -/
theorem zmod_uInvMod_eq {q : Nat} (hq : Nat.Prime q) {a : ZMod q} (ha : a ≠ 0) :
    uInvMod (List.replicate q true) (List.replicate a.val true) =
      List.replicate (zmodInv q a).val true := by
  have : NeZero q := ⟨hq.ne_zero⟩
  obtain ⟨k0, hk0_lt, hk0_eq⟩ := zmod_exists_inv hq ha
  have hstep_prop : ∀ k : Nat,
      (unaryLe [true] (uMulMod (List.replicate q true) (List.replicate a.val true)
          (List.replicate k true)) &&
        !(unaryLe [true, true] (uMulMod (List.replicate q true) (List.replicate a.val true)
          (List.replicate k true)))) = true ↔
        (a.val * k) % q = 1 := by
    intro k
    dsimp only [uMulMod]
    rw [bt_eq_replicate_of_allTrue (btUnaryMul_allTrue _ fun _ hb => List.eq_of_mem_replicate hb),
      btUnaryMul_len, List.length_replicate, List.length_replicate, uMod_eq hq.pos,
      Bool.and_eq_true, Bool.not_eq_true', unaryLe_eq, unaryLe_eq, List.length_replicate,
      List.length_cons, List.length_nil]
    simp only [List.length_cons, List.length_nil, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  have hfold : ∀ m : Nat, m ≤ q →
      (List.range m).foldl (fun acc k =>
        uInvModStep (List.replicate q true) (List.replicate a.val true) (List.replicate k true) acc)
        [] =
      if k0 < m then List.replicate k0 true else [] := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
        intro hm
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
        dsimp only [uInvModStep]
        by_cases hkm : k0 < m
        · have hne : m ≠ k0 := by omega
          have hnot1 : (a.val * m) % q ≠ 1 := fun hm1 =>
            hne (zmod_inv_unique hq (by omega) hk0_lt hm1 hk0_eq)
          have hc : (unaryLe [true] (uMulMod (List.replicate q true) (List.replicate a.val true)
              (List.replicate m true)) &&
            !(unaryLe [true, true] (uMulMod (List.replicate q true) (List.replicate a.val true)
              (List.replicate m true)))) = false := by
            cases hb : (unaryLe [true] _ && !(unaryLe [true, true] _)) with
            | false => rfl
            | true => exact absurd ((hstep_prop m).mp hb) hnot1
          simp only [hkm, ↓reduceIte, hc, Bool.false_eq_true, show k0 < m + 1 by omega]
        · by_cases heq : m = k0
          · subst heq
            have hc := (hstep_prop m).mpr hk0_eq
            simp only [↓reduceIte, hc, Nat.lt_succ_self]
          · have hnot1 : (a.val * m) % q ≠ 1 := fun hm1 =>
              heq (zmod_inv_unique hq (by omega) hk0_lt hm1 hk0_eq)
            have hc : (unaryLe [true] (uMulMod (List.replicate q true) (List.replicate a.val true)
                (List.replicate m true)) &&
              !(unaryLe [true, true] (uMulMod (List.replicate q true) (List.replicate a.val true)
                (List.replicate m true)))) = false := by
              cases hb : (unaryLe [true] _ && !(unaryLe [true, true] _)) with
              | false => rfl
              | true => exact absurd ((hstep_prop m).mp hb) hnot1
            simp only [show ¬ k0 < m by omega, ↓reduceIte, hc, Bool.false_eq_true,
              show ¬ k0 < m + 1 by omega]
  dsimp only [uInvMod]
  rw [List.length_replicate, hfold q (Nat.le_refl _)]
  simp only [hk0_lt, ↓reduceIte]
  have hz : a * zmodInv q a = 1 := zmodInv_mul_cancel hq ha
  have hz_eq : (a.val * (zmodInv q a).val) % q = 1 := by
    have hzv := congrArg ZMod.val hz
    rw [ZMod.val_mul, ZMod.val_one'' hq.ne_one] at hzv
    exact hzv
  exact congrArg (fun n => List.replicate n true)
    (zmod_inv_unique hq hk0_lt (ZMod.val_lt _) hk0_eq hz_eq)

/-- `uInvMod` lies in `CorePolyTimeFn`. -/
theorem core_uInvMod {qFn aFn : Word → Word}
    (hq : CorePolyTimeFn qFn) (ha : CorePolyTimeFn aFn) :
    CorePolyTimeFn (fun u => uInvMod (qFn u) (aFn u)) := by
  have hmul := core_uMulMod (core_comp hq core_fst) (core_comp ha core_fst)
    (core_fst_of core_snd)
  have hcond1 := core_unaryLe (core_const [true]) hmul
  have hcond2 := core_notBit (core_unaryLe (core_const [true, true]) hmul)
  have hcond := core_andBit hcond1 hcond2
  have hstep : CorePolyTimeFn (fun p =>
      uInvModStep (qFn (fstWord p)) (aFn (fstWord p)) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hcond (core_fst_of core_snd) (core_snd_of core_snd)).of_eq fun _ => rfl
  rcases hq with ⟨wq⟩
  have hq' : CorePolyTimeFn qFn := ⟨wq⟩
  exact (core_boundedIndexFold hq' (core_const []) hstep
    (fun u k acc => k ≤ (qFn u).length ∧ acc.length ≤ (qFn u).length)
    wq.coeff wq.deg
    (fun _ => ⟨Nat.zero_le _, Nat.zero_le _⟩)
    (fun u k acc hk ⟨_, hacc⟩ => by
      refine ⟨hk, ?_⟩
      dsimp only [uInvModStep]
      split_ifs
      · simp only [List.length_replicate]; exact Nat.le_of_lt hk
      · exact hacc)
    (fun u _ _ ⟨_, hacc⟩ => hacc.trans (wq.toPolyWitness.len_le u))).of_eq fun _ => rfl

/-! ### Subsection 2B: Matrix RREF, Top-Down Exact Division, and Berlekamp–Welch Theorem -/

/-- Dot product of two `ZMod q` lists truncated/padded to length `ncols`. -/
def dotLenZMod {q : Nat} (ncols : Nat) (a b : List (ZMod q)) : ZMod q :=
  ((List.range ncols).map fun c => a.getD c 0 * b.getD c 0).sum

/-- Scale a `ZMod q` vector to length `ncols` by scalar `s`. -/
def vecScaleZ {q : Nat} (ncols : Nat) (s : ZMod q) (a : List (ZMod q)) : List (ZMod q) :=
  (List.range ncols).map fun c => s * a.getD c 0

/-- Row elimination step `a - s * b` over `ncols` entries. -/
def vecSubMulZ {q : Nat} (ncols : Nat) (a : List (ZMod q)) (s : ZMod q)
    (b : List (ZMod q)) : List (ZMod q) :=
  (List.range ncols).map fun c => a.getD c 0 - s * b.getD c 0

private theorem list_sum_zmod_map_add {α : Type} {q : Nat} (l : List α) (f g : α → ZMod q) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_zmod_map_sub {α : Type} {q : Nat} (l : List α) (f g : α → ZMod q) :
    (l.map fun x => f x - g x).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem list_sum_zmod_map_mul_left {α : Type} {q : Nat} (s : ZMod q) (l : List α)
    (f : α → ZMod q) :
    (l.map fun x => s * f x).sum = s * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih]; ring

/-- Pointwise congruence for `List.sum (l.map _)` over `ZMod q`. -/
theorem list_sum_zmod_congr {α : Type} {q : Nat} (l : List α) (f g : α → ZMod q)
    (h : ∀ x ∈ l, f x = g x) : (l.map f).sum = (l.map g).sum := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
        ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem dotLenZMod_vecScale {q : Nat} (ncols : Nat) (s : ZMod q) (a x : List (ZMod q)) :
    dotLenZMod ncols (vecScaleZ ncols s a) x = s * dotLenZMod ncols a x := by
  dsimp only [dotLenZMod, vecScaleZ]
  rw [← list_sum_zmod_map_mul_left]
  refine list_sum_zmod_congr (List.range ncols) _ _ fun c hc => ?_
  have hc' : c < ncols := List.mem_range.mp hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc']
  dsimp only [Option.map_some, Option.getD_some]
  ring

private theorem dotLenZMod_vecSubMul {q : Nat} (ncols : Nat) (a : List (ZMod q)) (s : ZMod q)
    (b x : List (ZMod q)) :
    dotLenZMod ncols (vecSubMulZ ncols a s b) x =
      dotLenZMod ncols a x - s * dotLenZMod ncols b x := by
  dsimp only [dotLenZMod, vecSubMulZ]
  rw [← list_sum_zmod_map_mul_left, ← list_sum_zmod_map_sub]
  refine list_sum_zmod_congr (List.range ncols) _ _ fun c hc => ?_
  have hc' : c < ncols := List.mem_range.mp hc
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hc']
  dsimp only [Option.map_some, Option.getD_some]
  ring

private theorem dotLenZMod_zero_of_forall {q : Nat} (ncols : Nat) (a x : List (ZMod q))
    (ha : ∀ c < ncols, a.getD c 0 = 0) : dotLenZMod ncols a x = 0 := by
  dsimp only [dotLenZMod]
  have hz : (List.range ncols).map (fun c => a.getD c 0 * x.getD c 0) =
      (List.range ncols).map (fun _ => (0 : ZMod q)) := by
    refine List.map_congr_left fun c hc => ?_
    rw [ha c (List.mem_range.mp hc), zero_mul]
  rw [hz]
  clear hz ha
  induction List.range ncols with
  | nil => rfl
  | cons _ _ _ => simp

private theorem dotLenZMod_two_nonzero {q : Nat} (ncols : Nat) (a x : List (ZMod q))
    (j0 cf : Nat) (hj0 : j0 < ncols) (hcf : cf < ncols) (hne : j0 ≠ cf)
    (ha_other : ∀ c < ncols, c ≠ j0 → c ≠ cf → a.getD c 0 * x.getD c 0 = 0) :
    dotLenZMod ncols a x = a.getD j0 0 * x.getD j0 0 + a.getD cf 0 * x.getD cf 0 := by
  have hsplit : ∀ (xs : List Nat), xs.Nodup →
      (xs.map fun c => if c = j0 then a.getD j0 0 * x.getD j0 0
        else if c = cf then a.getD cf 0 * x.getD cf 0 else 0).sum =
      (if j0 ∈ xs then a.getD j0 0 * x.getD j0 0 else 0) +
      (if cf ∈ xs then a.getD cf 0 * x.getD cf 0 else 0) := by
    intro xs hnd'
    induction xs with
    | nil => simp
    | cons z zs ih =>
        obtain ⟨hz_not, hzs_nd⟩ := List.nodup_cons.mp hnd'
        simp only [List.map_cons, List.sum_cons, ih hzs_nd]
        by_cases hzj : z = j0
        · subst hzj
          have hmem_z : z ∈ z :: zs := List.mem_cons_self
          have hcf_iff : (cf ∈ z :: zs) ↔ cf ∈ zs := by
            simp only [List.mem_cons, Ne.symm hne, false_or]
          by_cases hcf_mem : cf ∈ zs
          · have hcf' : cf ∈ z :: zs := hcf_iff.mpr hcf_mem
            simp only [↓reduceIte, hz_not, hmem_z, hcf', hcf_mem]
            ring
          · have hcf' : cf ∉ z :: zs := fun h => hcf_mem (hcf_iff.mp h)
            simp only [↓reduceIte, hz_not, hmem_z, hcf', hcf_mem, add_zero]
        · by_cases hzc : z = cf
          · subst hzc
            have hmem_z : z ∈ z :: zs := List.mem_cons_self
            have hj0_iff : (j0 ∈ z :: zs) ↔ j0 ∈ zs := by
              simp only [List.mem_cons, Ne.symm hzj, false_or]
            by_cases hj0_mem : j0 ∈ zs
            · have hj0' : j0 ∈ z :: zs := hj0_iff.mpr hj0_mem
              simp only [hzj, ↓reduceIte, hz_not, hj0', hj0_mem, hmem_z]
              ring
            · have hj0' : j0 ∉ z :: zs := fun h => hj0_mem (hj0_iff.mp h)
              simp only [hzj, ↓reduceIte, hz_not, hj0', hj0_mem, hmem_z, zero_add, add_zero]
          · have hj0_iff : (j0 ∈ z :: zs) ↔ j0 ∈ zs := by
              simp only [List.mem_cons, Ne.symm hzj, false_or]
            have hcf_iff : (cf ∈ z :: zs) ↔ cf ∈ zs := by
              simp only [List.mem_cons, Ne.symm hzc, false_or]
            simp only [hzj, ↓reduceIte, hzc, zero_add, hj0_iff, hcf_iff]
  have hj0_mem : j0 ∈ List.range ncols := List.mem_range.mpr hj0
  have hcf_mem : cf ∈ List.range ncols := List.mem_range.mpr hcf
  have hcongr : dotLenZMod ncols a x =
      ((List.range ncols).map fun c => if c = j0 then a.getD j0 0 * x.getD j0 0
        else if c = cf then a.getD cf 0 * x.getD cf 0 else 0).sum := by
    refine list_sum_zmod_congr (List.range ncols) _ _ fun c hc_mem => ?_
    have hc_lt := List.mem_range.mp hc_mem
    by_cases hcj : c = j0
    · subst hcj; simp
    · by_cases hcc : c = cf
      · subst hcc; simp [hcj]
      · rw [show (if c = j0 then a.getD j0 0 * x.getD j0 0
              else if c = cf then a.getD cf 0 * x.getD cf 0 else 0) = 0 by simp [hcj, hcc],
          ha_other c hc_lt hcj hcc]
  rw [hcongr, hsplit (List.range ncols) List.nodup_range]
  simp only [hj0_mem, hcf_mem, ↓reduceIte]

/-- Pad or truncate a `ZMod q` polynomial coefficient list to length `L`. -/
def padTruncPoly {q : Nat} (L : Nat) (p : List (ZMod q)) : List (ZMod q) :=
  (List.range L).map fun k => p.getD k 0

/-- Length of `padTruncPoly L p` equals `L`. -/
theorem padTruncPoly_length {q : Nat} (L : Nat) (p : List (ZMod q)) :
    (padTruncPoly L p).length = L := by
  simp [padTruncPoly]

/-- `k`-th coefficient of `padTruncPoly L p`. -/
theorem padTruncPoly_getD {q : Nat} (L : Nat) (p : List (ZMod q)) (k : Nat) :
    (padTruncPoly L p).getD k 0 = if k < L then p.getD k 0 else 0 := by
  dsimp only [padTruncPoly]
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hk : k < L
  · rw [List.getElem?_range hk]; simp [hk]
  · rw [List.getElem?_eq_none (by simp [List.length_range]; omega)]; simp [hk]

/-- Explicit index-sum form of `evalZModPoly p x`. -/
theorem evalZModPoly_eq_range {q : Nat} (p : List (ZMod q)) (x : ZMod q) :
    evalZModPoly p x = ((List.range p.length).map fun k => p.getD k 0 * x ^ k).sum := by
  induction p with
  | nil => rfl
  | cons a as ih =>
      simp only [HardnessVsRandomnessNW.evalZModPoly, ih, List.length_cons,
        List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map, pow_zero, mul_one]
      congr 1
      rw [← list_sum_zmod_map_mul_left]
      refine list_sum_zmod_congr (List.range as.length) _ _ fun k _ => ?_
      dsimp only [Function.comp_apply]
      simp only [List.getD_cons_succ, pow_succ]
      ring

/-- Padding `p` to length `L ≥ p.length` preserves `evalZModPoly`. -/
theorem evalZModPoly_padTruncPoly {q : Nat} (L : Nat) (p : List (ZMod q)) (x : ZMod q)
    (hp : p.length ≤ L) :
    evalZModPoly (padTruncPoly L p) x = evalZModPoly p x := by
  rw [evalZModPoly_eq_range, evalZModPoly_eq_range, padTruncPoly_length]
  have hsplitL : List.range L = List.range p.length ++ (List.range (L - p.length)).map (p.length + ·) := by
    conv_lhs => rw [show L = p.length + (L - p.length) by omega, List.range_add]
  rw [hsplitL, List.map_append, List.sum_append]
  have h1 : ((List.range p.length).map fun k => (padTruncPoly L p).getD k 0 * x ^ k).sum =
      ((List.range p.length).map fun k => p.getD k 0 * x ^ k).sum := by
    refine list_sum_zmod_congr (List.range p.length) _ _ fun k hk => ?_
    have hk' := List.mem_range.mp hk
    rw [padTruncPoly_getD]; simp only [show k < L by omega, ↓reduceIte]
  have h2 : (((List.range (L - p.length)).map (p.length + ·)).map
      fun k => (padTruncPoly L p).getD k 0 * x ^ k).sum = 0 := by
    rw [List.map_map]
    have hz : ((List.range (L - p.length)).map
        ((fun k => (padTruncPoly L p).getD k 0 * x ^ k) ∘ (p.length + ·))) =
        (List.range (L - p.length)).map (fun _ => (0 : ZMod q)) := by
      refine List.map_congr_left fun k _ => ?_
      dsimp only [Function.comp_apply]
      have hp_none : p.getD (p.length + k) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
      rw [padTruncPoly_getD]
      split_ifs <;> simp only [hp_none, zero_mul]
    rw [hz]
    clear * -
    induction List.range (L - p.length) with
    | nil => rfl
    | cons _ _ _ => simp
  rw [h1, h2, add_zero]

/-- Multiply polynomial `p` by linear factor `(X + c)` in coefficient-list representation. -/
def polyMulLin {q : Nat} (c : ZMod q) (p : List (ZMod q)) : List (ZMod q) :=
  HardnessVsRandomnessNW.polyAdd (polyScale c p) (0 :: p)

private theorem polyMulLin_length {q : Nat} (c : ZMod q) (p : List (ZMod q)) :
    (polyMulLin c p).length = p.length + 1 := by
  dsimp only [polyMulLin]
  have hadd : ∀ a b : List (ZMod q), (HardnessVsRandomnessNW.polyAdd a b).length =
      max a.length b.length := by
    intro a; induction a with
    | nil => intro b; simp [HardnessVsRandomnessNW.polyAdd]
    | cons _ _ ih =>
        intro b; cases b <;> simp [HardnessVsRandomnessNW.polyAdd, ih]
  rw [hadd]
  simp only [polyScale, List.length_map, List.length_cons]
  omega

private theorem evalZModPoly_polyMulLin {q : Nat} (c : ZMod q) (p : List (ZMod q)) (x : ZMod q) :
    evalZModPoly (polyMulLin c p) x = (x + c) * evalZModPoly p x := by
  dsimp only [polyMulLin]
  rw [evalZModPoly_add, evalZModPoly_scale]
  simp only [HardnessVsRandomnessNW.evalZModPoly, zero_add]
  ring

private theorem polyMulLin_top_coeff {q : Nat} (c : ZMod q) (p : List (ZMod q)) (hp : p ≠ []) :
    (polyMulLin c p).getD p.length 0 = p.getD (p.length - 1) 0 := by
  have hget : ∀ (a b : List (ZMod q)) (k : Nat),
      (HardnessVsRandomnessNW.polyAdd a b).getD k 0 = a.getD k 0 + b.getD k 0 := by
    intro a; induction a with
    | nil => intro b k; simp [HardnessVsRandomnessNW.polyAdd]
    | cons _ _ ih =>
        intro b k
        cases b with
        | nil => simp [HardnessVsRandomnessNW.polyAdd]
        | cons _ _ =>
            cases k with
            | zero => rfl
            | succ k' => simp only [HardnessVsRandomnessNW.polyAdd, List.getD_cons_succ, ih]
  dsimp only [polyMulLin]
  rw [hget]
  cases p with
  | nil => exact absurd rfl hp
  | cons hd tl =>
      have hsc0 : (polyScale c (hd :: tl)).getD (tl.length + 1) 0 = 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [polyScale]),
          Option.getD_none]
      simp only [List.length_cons, hsc0, zero_add, List.getD_cons_succ, Nat.add_sub_cancel]

/-- Coefficient-list polynomial multiplication over `ZMod q`. -/
def polyMulList {q : Nat} : List (ZMod q) → List (ZMod q) → List (ZMod q)
  | [], _ => []
  | a :: as, p2 => HardnessVsRandomnessNW.polyAdd (polyScale a p2) (0 :: polyMulList as p2)

private theorem polyMulList_length_le {q : Nat} :
    ∀ (p1 p2 : List (ZMod q)), p2 ≠ [] → (polyMulList p1 p2).length ≤ p1.length + p2.length - 1
  | [], _, _ => Nat.zero_le _
  | a :: as, p2, hp2 => by
      have hadd : ∀ u v : List (ZMod q), (HardnessVsRandomnessNW.polyAdd u v).length =
          max u.length v.length := by
        intro u; induction u with
        | nil => intro v; simp [HardnessVsRandomnessNW.polyAdd]
        | cons _ _ ih =>
            intro v; cases v <;> simp [HardnessVsRandomnessNW.polyAdd, ih]
      dsimp only [polyMulList]
      rw [hadd]
      have hs : (polyScale a p2).length = p2.length := by simp [polyScale]
      have hr := polyMulList_length_le as p2 hp2
      have hp2pos : 0 < p2.length := List.length_pos_of_ne_nil hp2
      rw [hs]
      simp only [List.length_cons] at hr ⊢
      omega

private theorem evalZModPoly_polyMulList {q : Nat} (p1 p2 : List (ZMod q)) (x : ZMod q) :
    evalZModPoly (polyMulList p1 p2) x = evalZModPoly p1 x * evalZModPoly p2 x := by
  induction p1 with
  | nil => simp [polyMulList, HardnessVsRandomnessNW.evalZModPoly]
  | cons a as ih =>
      simp only [polyMulList, evalZModPoly_add, evalZModPoly_scale,
        HardnessVsRandomnessNW.evalZModPoly, zero_add, ih]
      ring

/-- Algebraic Berlekamp–Welch linear-system matrix row `i` for `(q, n, e, ys)`. -/
def bwMatRowZ {q : Nat} (n e : Nat) (ys : List (ZMod q)) (i : Nat) : List (ZMod q) :=
  (List.range (n + 2 * e + 1)).map fun c =>
    if c < n + e then (i : ZMod q) ^ c
    else - (ys.getD i 0 * (i : ZMod q) ^ (c - (n + e)))

/-- Algebraic Berlekamp–Welch `q × (n + 2 * e + 1)` matrix over `ZMod q`. -/
def bwMatZ {q : Nat} (n e : Nat) (ys : List (ZMod q)) : List (List (ZMod q)) :=
  (List.range q).map (bwMatRowZ n e ys)

private theorem bwMatRowZ_dot_eq {q : Nat} (n e : Nat) (ys Q E : List (ZMod q))
    (hQ : Q.length = n + e) (hE : E.length = e + 1) (i : Nat) :
    dotLenZMod (n + 2 * e + 1) (bwMatRowZ n e ys i) (Q ++ E) =
      evalZModPoly Q (i : ZMod q) - ys.getD i 0 * evalZModPoly E (i : ZMod q) := by
  dsimp only [dotLenZMod, bwMatRowZ]
  have hL : ((List.range (n + e)).map fun c =>
      ((List.range (n + e + (e + 1))).map fun c =>
        if c < n + e then (i : ZMod q) ^ c
        else -(ys.getD i 0 * (i : ZMod q) ^ (c - (n + e)))).getD c 0 *
        (Q ++ E).getD c 0).sum = evalZModPoly Q (i : ZMod q) := by
    rw [evalZModPoly_eq_range, hQ]
    refine list_sum_zmod_congr (List.range (n + e)) _ _ fun c hc => ?_
    have hc' := List.mem_range.mp hc
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : c < n + e + (e + 1)), Option.map_some, Option.getD_some,
      hc', ↓reduceIte, List.getElem?_append_left (by omega : c < Q.length)]
    ring
  have hR : ((List.range (e + 1)).map fun k =>
      ((List.range (n + e + (e + 1))).map fun c =>
        if c < n + e then (i : ZMod q) ^ c
        else -(ys.getD i 0 * (i : ZMod q) ^ (c - (n + e)))).getD (n + e + k) 0 *
        (Q ++ E).getD (n + e + k) 0).sum = -(ys.getD i 0 * evalZModPoly E (i : ZMod q)) := by
    rw [evalZModPoly_eq_range, hE]
    have hneg : ∀ xs : List Nat, ∀ f : Nat → ZMod q,
        (xs.map fun k => - f k).sum = - (xs.map f).sum := by
      intro xs f; induction xs with
      | nil => simp
      | cons _ _ ih => simp [ih]; ring
    rw [← list_sum_zmod_map_mul_left, ← hneg]
    refine list_sum_zmod_congr (List.range (e + 1)) _ _ fun k hk => ?_
    have hk' := List.mem_range.mp hk
    have hnot : ¬ n + e + k < n + e := by omega
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range (by omega : n + e + k < n + e + (e + 1)), Option.map_some,
      Option.getD_some, hnot, ↓reduceIte, Nat.add_sub_cancel_left,
      List.getElem?_append_right (by omega : Q.length ≤ n + e + k), hQ]
    rw [← List.getD_eq_getElem?_getD (l := E) (i := k) (a := 0),
      ← List.getD_eq_getElem?_getD (l := ys) (i := i) (a := 0)]
    ring
  have hsplit : List.range (n + 2 * e + 1) =
      List.range (n + e) ++ (List.range (e + 1)).map (n + e + ·) := by
    have hadd_eq : n + 2 * e + 1 = (n + e) + (e + 1) := by omega
    conv_lhs => rw [hadd_eq, List.range_add]
  conv_lhs => arg 1; arg 2; rw [hsplit]
  rw [List.map_append, List.sum_append, List.map_map]
  simp only [Function.comp_def]
  rw [show n + e + (e + 1) = n + 2 * e + 1 by omega] at hL hR
  rw [hL, hR, sub_eq_add_neg]

/-- Algebraic state for Gauss–Jordan RREF: `(pivRow, pivCols, matrix)`. -/
abbrev RREFStateZ (q : Nat) := Nat × List (Option Nat) × List (List (ZMod q))

/-- Find the first row `r ≥ p` in `M` with nonzero entry in column `c`. -/
def findPivotRowZ {q : Nat} (nrows p c : Nat) (M : List (List (ZMod q))) : Option Nat :=
  (List.range nrows).foldl (fun acc r =>
    match acc with
    | some k => some k
    | none => if p ≤ r ∧ (M.getD r []).getD c 0 ≠ 0 then some r else none) none

/-- Specification of `findPivotRowZ`: returns the least row `r0 ≥ p` in `[0, nrows)` with nonzero column `c`. -/
theorem findPivotRowZ_spec {q : Nat} (nrows p c : Nat) (M : List (List (ZMod q))) :
    (∀ r0, findPivotRowZ nrows p c M = some r0 →
      p ≤ r0 ∧ r0 < nrows ∧ (M.getD r0 []).getD c 0 ≠ 0) ∧
    (findPivotRowZ nrows p c M = none →
      ∀ r, p ≤ r → r < nrows → (M.getD r []).getD c 0 = 0) := by
  have hgen : ∀ m : Nat,
      let f := (List.range m).foldl (fun acc r =>
        match acc with
        | some k => some k
        | none => if p ≤ r ∧ (M.getD r []).getD c 0 ≠ 0 then some r else none) none
      (∀ r0, f = some r0 → p ≤ r0 ∧ r0 < m ∧ (M.getD r0 []).getD c 0 ≠ 0) ∧
      (f = none → ∀ r, p ≤ r → r < m → (M.getD r []).getD c 0 = 0) := by
    intro m
    induction m with
    | zero => exact ⟨fun _ h => by simp at h, fun _ _ _ h => by omega⟩
    | succ m ih =>
        dsimp only
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        cases hprev : (List.range m).foldl _ none with
        | some k =>
            have hk := ih.1 k hprev
            exact ⟨fun r0 hr0 => ⟨Option.some.inj hr0 ▸ hk.1, by
              have := Option.some.inj hr0; omega, Option.some.inj hr0 ▸ hk.2.2⟩,
              fun hnone => by simp at hnone⟩
        | none =>
            have hnone_prev := ih.2 hprev
            split_ifs with hcur
            · refine ⟨fun r0 hr0 => ?_, fun h => by simp at h⟩
              have heq := Option.some.inj hr0
              subst heq
              exact ⟨hcur.1, Nat.lt_succ_self _, hcur.2⟩
            · refine ⟨fun _ h => by simp at h, fun _ r hpr hrm => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hrm) with hlt | rfl
              · exact hnone_prev r hpr hlt
              · by_contra hne; exact hcur ⟨hpr, hne⟩
  exact hgen nrows

/-- One column elimination step of algebraic Gauss–Jordan RREF over `ZMod q`. -/
def rrefColStepZ {q : Nat} (nrows ncols c : Nat) (st : RREFStateZ q) : RREFStateZ q :=
  let p := st.1
  let pivs := st.2.1
  let M := st.2.2
  match findPivotRowZ nrows p c M with
  | none => (p, pivs, M)
  | some r0 =>
      let M1 := (List.range nrows).map fun r =>
        if r = p then M.getD r0 [] else if r = r0 then M.getD p [] else M.getD r []
      let inv := zmodInv q ((M1.getD p []).getD c 0)
      let pivVec := vecScaleZ ncols inv (M1.getD p [])
      let M2 := (List.range nrows).map fun r =>
        if r = p then pivVec else vecSubMulZ ncols (M1.getD r []) ((M1.getD r []).getD c 0) pivVec
      let pivs' := (List.range ncols).map fun j => if j = c then some p else pivs.getD j none
      (p + 1, pivs', M2)

/-- Full algebraic Gauss–Jordan RREF over columns `0 .. ncols - 1`. -/
def rrefMatZ {q : Nat} (nrows ncols : Nat) (M : List (List (ZMod q))) : RREFStateZ q :=
  (List.range ncols).foldl (fun st c => rrefColStepZ nrows ncols c st)
    (0, List.replicate ncols none, M)

/-- Algebraic kernel vector extracted from an RREF state `(p, pivs, R)`. -/
def rrefKernelVecZ {q : Nat} (ncols : Nat) (st : RREFStateZ q) : List (ZMod q) :=
  let cFree := ((List.range ncols).find? fun j =>
    match st.2.1.getD j none with | none => true | some _ => false).getD 0
  (List.range ncols).map fun j =>
    if j = cFree then 1
    else match st.2.1.getD j none with
      | none => 0
      | some r => - ((st.2.2.getD r []).getD cFree 0)

/-- Top-down exact polynomial division step for `k = n - 1` down to `0` (`rem` length `n + e`). -/
def polyExactDivStepZ {q : Nat} (n e dE : Nat) (invL : ZMod q) (E : List (ZMod q))
    (k : Nat) (rem quotAcc : List (ZMod q)) : List (ZMod q) × List (ZMod q) :=
  let ck := rem.getD (k + dE) 0 * invL
  let rem' := (List.range (n + e)).map fun j =>
    if k ≤ j ∧ j - k ≤ dE then rem.getD j 0 - ck * E.getD (j - k) 0 else rem.getD j 0
  (rem', ck :: quotAcc)

/-- Algebraic top-down Berlekamp–Welch exact polynomial division `Q / E` recovering `n` coeffs. -/
def polyExactDivZ {q : Nat} (n e : Nat) (Q E : List (ZMod q)) : List (ZMod q) :=
  let dE := ((List.range (e + 1)).foldl
    (fun acc j => if E.getD j 0 ≠ 0 then some j else acc) none).getD 0
  let invL := zmodInv q (E.getD dE 0)
  ((List.range n).foldl (fun (st : List (ZMod q) × List (ZMod q)) step =>
      let k := n - 1 - step
      polyExactDivStepZ n e dE invL E k st.1 st.2)
    (padTruncPoly (n + e) Q, [])).2

/-- Pure algebraic Berlekamp–Welch decoder mapping `(q, n, e, ys)` to `n` coeffs in `ZMod q`. -/
def bwDecodeZ {q : Nat} (n e : Nat) (ys : List (ZMod q)) : List (ZMod q) :=
  let st := rrefMatZ q (n + 2 * e + 1) (bwMatZ n e ys)
  let kv := rrefKernelVecZ (n + 2 * e + 1) st
  let Q := kv.take (n + e)
  let E := kv.drop (n + e)
  polyExactDivZ n e Q E

/-- For any prime `q`, `(1 : ZMod q) ≠ 0`. -/
theorem zmod_one_ne_zero {q : Nat} (hq : Nat.Prime q) : (1 : ZMod q) ≠ 0 := by
  have : NeZero q := ⟨hq.ne_zero⟩
  intro h1
  have hv := congrArg ZMod.val h1
  rw [ZMod.val_one'' hq.ne_one, ZMod.val_zero] at hv
  exact Nat.one_ne_zero hv

private theorem rrefColStepZ_inv {q : Nat} (hq : Nat.Prime q) (nrows ncols : Nat)
    (M0 : List (List (ZMod q))) (_hM0_len : M0.length = nrows)
    (_hM0_row : ∀ r < nrows, (M0.getD r []).length = ncols) :
    ∀ (k : Nat) (st : RREFStateZ q), k < ncols →
      (st.1 ≤ k ∧ st.1 ≤ nrows ∧
       st.2.1.length = ncols ∧ st.2.2.length = nrows ∧
       (∀ r < nrows, (st.2.2.getD r []).length = ncols) ∧
       (∀ x : List (ZMod q),
         (∀ r < nrows, dotLenZMod ncols (M0.getD r []) x = 0) ↔
           (∀ r < nrows, dotLenZMod ncols (st.2.2.getD r []) x = 0)) ∧
       (∀ j < ncols, match st.2.1.getD j none with
         | none => True
         | some r0 => r0 < st.1 ∧ j < k ∧ (st.2.2.getD r0 []).getD j 0 = 1 ∧
             (∀ r < nrows, r ≠ r0 → (st.2.2.getD r []).getD j 0 = 0) ∧
             (∀ j2 < ncols, st.2.1.getD j2 none = some r0 → j2 = j)) ∧
       (∀ r < st.1, ∃ j < k, st.2.1.getD j none = some r) ∧
       (∀ r, st.1 ≤ r → r < nrows → ∀ c < k, (st.2.2.getD r []).getD c 0 = 0)) →
      let st' := rrefColStepZ nrows ncols k st
      st'.1 ≤ k + 1 ∧ st'.1 ≤ nrows ∧
      st'.2.1.length = ncols ∧ st'.2.2.length = nrows ∧
      (∀ r < nrows, (st'.2.2.getD r []).length = ncols) ∧
      (∀ x : List (ZMod q),
        (∀ r < nrows, dotLenZMod ncols (M0.getD r []) x = 0) ↔
          (∀ r < nrows, dotLenZMod ncols (st'.2.2.getD r []) x = 0)) ∧
      (∀ j < ncols, match st'.2.1.getD j none with
        | none => True
        | some r0 => r0 < st'.1 ∧ j < k + 1 ∧ (st'.2.2.getD r0 []).getD j 0 = 1 ∧
            (∀ r < nrows, r ≠ r0 → (st'.2.2.getD r []).getD j 0 = 0) ∧
            (∀ j2 < ncols, st'.2.1.getD j2 none = some r0 → j2 = j)) ∧
      (∀ r < st'.1, ∃ j < k + 1, st'.2.1.getD j none = some r) ∧
      (∀ r, st'.1 ≤ r → r < nrows → ∀ c < k + 1, (st'.2.2.getD r []).getD c 0 = 0) := by
  intro c st hc ⟨hp_k, hp_n, hpivs_len, hM_len, hM_row, hnull, hpiv, hcov, hzero⟩
  rcases st with ⟨p, pivs, M⟩
  dsimp only at hp_k hp_n hpivs_len hM_len hM_row hnull hpiv hcov hzero ⊢
  dsimp only [rrefColStepZ]
  have hfp := findPivotRowZ_spec nrows p c M
  cases hfind : findPivotRowZ nrows p c M with
  | none =>
      dsimp only
      refine ⟨by omega, hp_n, hpivs_len, hM_len, hM_row, hnull, ?_, ?_, ?_⟩
      · intro j hj
        cases hpj : pivs.getD j none with
        | none => trivial
        | some r0 =>
            have h := hpiv j hj
            rw [hpj] at h
            exact ⟨h.1, by omega, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
      · intro r hr
        obtain ⟨j, hj, hpj⟩ := hcov r hr
        exact ⟨j, by omega, hpj⟩
      · intro r hpr hr c' hc'
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc') with hlt | rfl
        · exact hzero r hpr hr c' hlt
        · exact hfp.2 hfind r hpr hr
  | some r0 =>
      dsimp only
      obtain ⟨hpr0, hr0n, hpiv_ne⟩ := hfp.1 r0 hfind
      have hpn : p < nrows := Nat.lt_of_le_of_lt hpr0 hr0n
      let M1 := (List.range nrows).map fun r =>
        if r = p then M.getD r0 [] else if r = r0 then M.getD p [] else M.getD r []
      have hM1_len : M1.length = nrows := by simp [M1]
      have hM1_row : ∀ r < nrows, (M1.getD r []).length = ncols := by
        intro r hr
        simp only [M1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
          Option.map_some, Option.getD_some]
        split_ifs
        · exact hM_row r0 hr0n
        · exact hM_row p hpn
        · exact hM_row r hr
      have hM1_get : ∀ r < nrows, M1.getD r [] =
          if r = p then M.getD r0 [] else if r = r0 then M.getD p [] else M.getD r [] := by
        intro r hr
        simp only [M1, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
          Option.map_some, Option.getD_some]
      have hM1_p_ne : (M1.getD p []).getD c 0 ≠ 0 := by
        rw [hM1_get p hpn]; simp only [↓reduceIte]; exact hpiv_ne
      let inv := zmodInv q ((M1.getD p []).getD c 0)
      have hinv : inv * (M1.getD p []).getD c 0 = 1 := by
        rw [mul_comm]; exact zmodInv_mul_cancel hq hM1_p_ne
      have hinv_ne : inv ≠ 0 := fun h0 => by
        rw [h0, zero_mul] at hinv; exact (zmod_one_ne_zero hq) hinv.symm
      let pivVec := vecScaleZ ncols inv (M1.getD p [])
      have hpivVec_len : pivVec.length = ncols := by simp [pivVec, vecScaleZ]
      have hpivVec_get : ∀ j < ncols, pivVec.getD j 0 = inv * (M1.getD p []).getD j 0 := by
        intro j hj
        simp only [pivVec, vecScaleZ, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range hj, Option.map_some, Option.getD_some]
      have hpivVec_c : pivVec.getD c 0 = 1 := by rw [hpivVec_get c hc]; exact hinv
      let M2 := (List.range nrows).map fun r =>
        if r = p then pivVec else vecSubMulZ ncols (M1.getD r []) ((M1.getD r []).getD c 0) pivVec
      let pivs' := (List.range ncols).map fun j => if j = c then some p else pivs.getD j none
      have hM2_len : M2.length = nrows := by simp [M2]
      have hM2_get : ∀ r < nrows, M2.getD r [] =
          if r = p then pivVec else vecSubMulZ ncols (M1.getD r []) ((M1.getD r []).getD c 0) pivVec := by
        intro r hr
        simp only [M2, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
          Option.map_some, Option.getD_some]
      have hM2_row : ∀ r < nrows, (M2.getD r []).length = ncols := by
        intro r hr
        rw [hM2_get r hr]
        split_ifs
        · exact hpivVec_len
        · simp [vecSubMulZ]
      have hpivs'_len : pivs'.length = ncols := by simp [pivs']
      have hpivs'_get : ∀ j < ncols, pivs'.getD j none = if j = c then some p else pivs.getD j none := by
        intro j hj
        simp only [pivs', List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
          Option.map_some, Option.getD_some]
      have hM2_dot : ∀ x : List (ZMod q),
          (∀ r < nrows, dotLenZMod ncols (M.getD r []) x = 0) ↔
            (∀ r < nrows, dotLenZMod ncols (M2.getD r []) x = 0) := by
        intro x
        have hM1_iff : (∀ r < nrows, dotLenZMod ncols (M.getD r []) x = 0) ↔
            (∀ r < nrows, dotLenZMod ncols (M1.getD r []) x = 0) := by
          constructor
          · intro h r hr
            rw [hM1_get r hr]
            split_ifs
            · exact h r0 hr0n
            · exact h p hpn
            · exact h r hr
          · intro h r hr
            by_cases hrp : r = p
            · subst hrp
              have hp1 := h r0 hr0n
              rw [hM1_get r0 hr0n] at hp1
              by_cases hr0r : r0 = r
              · simp only [hr0r, ↓reduceIte] at hp1; subst hr0r; exact hp1
              · simp only [hr0r, ↓reduceIte] at hp1; exact hp1
            · by_cases hrr0 : r = r0
              · subst hrr0
                have hp1 := h p hpn
                rw [hM1_get p hpn] at hp1; simp only [↓reduceIte] at hp1
                exact hp1
              · have hp1 := h r hr
                rw [hM1_get r hr] at hp1; simp only [hrp, hrr0, ↓reduceIte] at hp1
                exact hp1
        rw [hM1_iff]
        constructor
        · intro h r hr
          rw [hM2_get r hr]
          split_ifs
          · dsimp only [pivVec]
            rw [dotLenZMod_vecScale, h p hpn, mul_zero]
          · dsimp only [pivVec]
            rw [dotLenZMod_vecSubMul, dotLenZMod_vecScale, h r hr, h p hpn, mul_zero, mul_zero,
              sub_zero]
        · intro h r hr
          by_cases hrp : r = p
          · subst hrp
            have h2 := h r hpn
            rw [hM2_get r hpn] at h2; simp only [↓reduceIte] at h2
            dsimp only [pivVec] at h2
            rw [dotLenZMod_vecScale] at h2
            rcases zmod_mul_eq_zero_of_prime hq h2 with h0 | hz
            · exact absurd h0 hinv_ne
            · exact hz
          · have h2 := h r hr
            have h2p := h p hpn
            rw [hM2_get r hr] at h2; simp only [hrp, ↓reduceIte] at h2
            rw [hM2_get p hpn] at h2p; simp only [↓reduceIte] at h2p
            rw [dotLenZMod_vecSubMul, h2p, mul_zero, sub_zero] at h2
            exact h2
      have hM2_entry : ∀ r < nrows, ∀ j < ncols, (M2.getD r []).getD j 0 =
          if r = p then inv * (M1.getD p []).getD j 0
          else (M1.getD r []).getD j 0 - (M1.getD r []).getD c 0 * (inv * (M1.getD p []).getD j 0) := by
        intro r hr j hj
        rw [hM2_get r hr]
        split_ifs with hrp
        · exact hpivVec_get j hj
        · dsimp only [vecSubMulZ]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj,
            Option.map_some, Option.getD_some, hpivVec_get j hj]
      refine ⟨by omega, by omega, hpivs'_len, hM2_len, hM2_row,
        fun x => (hnull x).trans (hM2_dot x), ?_, ?_, ?_⟩
      · intro j hj
        rw [hpivs'_get j hj]
        by_cases hjc : j = c
        · subst hjc
          simp only [↓reduceIte]
          refine ⟨Nat.lt_succ_self p, Nat.lt_succ_self j, ?_, ?_, ?_⟩
          · rw [hM2_entry p hpn j hj]; simp only [↓reduceIte]; exact hinv
          · intro r hr hne
            rw [hM2_entry r hr j hj]; simp only [hne, ↓reduceIte, hinv, mul_one, sub_self]
          · intro j2 hj2 hpj2
            rw [hpivs'_get j2 hj2] at hpj2
            by_cases h2c : j2 = j
            · exact h2c
            · simp only [h2c, ↓reduceIte] at hpj2
              have hprev := hpiv j2 hj2
              rw [hpj2] at hprev
              omega
        · simp only [hjc, ↓reduceIte]
          cases hpj : pivs.getD j none with
          | none => trivial
          | some qrow =>
              have hprev := hpiv j hj
              rw [hpj] at hprev
              rcases hprev with ⟨hq_lt_p, hj_lt_c, hq1, hq_zero, hq_uniq⟩
              have hM1_r0_j : (M1.getD p []).getD j 0 = (M.getD r0 []).getD j 0 := by
                rw [hM1_get p hpn]; simp only [↓reduceIte]
              have hM_r0_j0 : (M.getD r0 []).getD j 0 = 0 := hq_zero r0 hr0n (by omega)
              have hM1_p_j0 : (M1.getD p []).getD j 0 = 0 := by rw [hM1_r0_j, hM_r0_j0]
              refine ⟨by omega, by omega, ?_, ?_, ?_⟩
              · have hqp : qrow ≠ p := by omega
                have hqr0 : qrow ≠ r0 := by omega
                rw [hM2_entry qrow (by omega) j hj, hM1_get qrow (by omega)]
                simp only [hqp, hqr0, ↓reduceIte, hM1_p_j0, mul_zero, sub_zero]
                exact hq1
              · intro r hr hneq
                by_cases hrp : r = p
                · subst hrp
                  rw [hM2_entry r hpn j hj]; simp only [↓reduceIte, hM1_p_j0, mul_zero]
                · rw [hM2_entry r hr j hj, hM1_get r hr]
                  simp only [hrp, ↓reduceIte, hM1_p_j0, mul_zero, sub_zero]
                  split_ifs with hrr0
                  · exact hq_zero p hpn (by omega)
                  · exact hq_zero r hr hneq
              · intro j2 hj2 hpj2
                rw [hpivs'_get j2 hj2] at hpj2
                by_cases h2c : j2 = c
                · simp only [h2c, ↓reduceIte] at hpj2
                  have hpeq := Option.some.inj hpj2
                  omega
                · simp only [h2c, ↓reduceIte] at hpj2
                  exact hq_uniq j2 hj2 hpj2
      · intro r hr
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hr) with hlt | rfl
        · obtain ⟨j, hj_lt, hpj⟩ := hcov r hlt
          refine ⟨j, by omega, ?_⟩
          rw [hpivs'_get j (by omega)]; simp only [show j ≠ c by omega, ↓reduceIte]; exact hpj
        · exact ⟨c, Nat.lt_succ_self c, by rw [hpivs'_get c hc]; simp only [↓reduceIte]⟩
      · intro r hpr hr c' hc'
        have hrnp : r ≠ p := by omega
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hc') with hlt | rfl
        · have hM1_p_c' : (M1.getD p []).getD c' 0 = 0 := by
            rw [hM1_get p hpn]; simp only [↓reduceIte]
            exact hzero r0 hpr0 hr0n c' hlt
          have hM1_r_c' : (M1.getD r []).getD c' 0 = 0 := by
            rw [hM1_get r hr]; simp only [hrnp, ↓reduceIte]
            split_ifs with hrr0
            · exact hzero p (Nat.le_refl p) hpn c' hlt
            · exact hzero r (by omega) hr c' hlt
          rw [hM2_entry r hr c' (by omega)]
          simp only [hrnp, ↓reduceIte, hM1_p_c', hM1_r_c', mul_zero, sub_zero]
        · rw [hM2_entry r hr c' hc]
          simp only [hrnp, ↓reduceIte, hinv, mul_one, sub_self]

/-- `rrefMatZ` kernel extraction returns a nonzero vector in the kernel whenever one exists. -/
theorem rrefMatZ_kernel_spec {q : Nat} (hq : Nat.Prime q) (nrows ncols : Nat)
    (M0 : List (List (ZMod q))) (hM0_len : M0.length = nrows)
    (hM0_row : ∀ r < nrows, (M0.getD r []).length = ncols)
    (vTrue : List (ZMod q)) (_hv_len : vTrue.length = ncols)
    (hv_nz : ∃ j < ncols, vTrue.getD j 0 ≠ 0)
    (hv_ker : ∀ r < nrows, dotLenZMod ncols (M0.getD r []) vTrue = 0) :
    let kv := rrefKernelVecZ ncols (rrefMatZ nrows ncols M0)
    kv.length = ncols ∧
    (∃ j < ncols, kv.getD j 0 ≠ 0) ∧
    (∀ r < nrows, dotLenZMod ncols (M0.getD r []) kv = 0) := by
  have hprefix : ∀ k ≤ ncols,
      let st := (List.range k).foldl (fun st c => rrefColStepZ nrows ncols c st)
        (0, List.replicate ncols none, M0)
      st.1 ≤ k ∧ st.1 ≤ nrows ∧
      st.2.1.length = ncols ∧ st.2.2.length = nrows ∧
      (∀ r < nrows, (st.2.2.getD r []).length = ncols) ∧
      (∀ x : List (ZMod q),
        (∀ r < nrows, dotLenZMod ncols (M0.getD r []) x = 0) ↔
          (∀ r < nrows, dotLenZMod ncols (st.2.2.getD r []) x = 0)) ∧
      (∀ j < ncols, match st.2.1.getD j none with
        | none => True
        | some r0 => r0 < st.1 ∧ j < k ∧ (st.2.2.getD r0 []).getD j 0 = 1 ∧
            (∀ r < nrows, r ≠ r0 → (st.2.2.getD r []).getD j 0 = 0) ∧
            (∀ j2 < ncols, st.2.1.getD j2 none = some r0 → j2 = j)) ∧
      (∀ r < st.1, ∃ j < k, st.2.1.getD j none = some r) ∧
      (∀ r, st.1 ≤ r → r < nrows → ∀ c < k, (st.2.2.getD r []).getD c 0 = 0) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨Nat.zero_le _, Nat.zero_le _, List.length_replicate, hM0_len, hM0_row,
          fun _ => Iff.rfl, ?_, fun _ h => absurd h (Nat.not_lt_zero _),
          fun _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
        intro j hj
        simp [List.getD_eq_getElem?_getD, hj]
    | succ k ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact rrefColStepZ_inv hq nrows ncols M0 hM0_len hM0_row k _ hk (ih (by omega))
  let st := rrefMatZ nrows ncols M0
  have hfin :
      st.1 ≤ ncols ∧ st.1 ≤ nrows ∧
      st.2.1.length = ncols ∧ st.2.2.length = nrows ∧
      (∀ r < nrows, (st.2.2.getD r []).length = ncols) ∧
      (∀ x : List (ZMod q),
        (∀ r < nrows, dotLenZMod ncols (M0.getD r []) x = 0) ↔
          (∀ r < nrows, dotLenZMod ncols (st.2.2.getD r []) x = 0)) ∧
      (∀ j < ncols, match st.2.1.getD j none with
        | none => True
        | some r0 => r0 < st.1 ∧ j < ncols ∧ (st.2.2.getD r0 []).getD j 0 = 1 ∧
            (∀ r < nrows, r ≠ r0 → (st.2.2.getD r []).getD j 0 = 0) ∧
            (∀ j2 < ncols, st.2.1.getD j2 none = some r0 → j2 = j)) ∧
      (∀ r < st.1, ∃ j < ncols, st.2.1.getD j none = some r) ∧
      (∀ r, st.1 ≤ r → r < nrows → ∀ c < ncols, (st.2.2.getD r []).getD c 0 = 0) :=
    hprefix ncols (Nat.le_refl _)
  rcases hfin with ⟨_, _, _, _, _, hnull, hpiv, hcov, hzero⟩
  have hfree : ∃ cf < ncols, st.2.1.getD cf none = none := by
    by_contra hno
    have hall : ∀ j < ncols, ∃ r0, st.2.1.getD j none = some r0 := by
      intro j hj
      cases hpj : st.2.1.getD j none with
      | none => exact absurd ⟨j, hj, hpj⟩ hno
      | some r0 => exact ⟨r0, rfl⟩
    have hv_fin := (hnull vTrue).mp hv_ker
    rcases hv_nz with ⟨j0, hj0, hvj0⟩
    obtain ⟨r0, hr0_eq⟩ := hall j0 hj0
    have hpj0 := hpiv j0 hj0
    rw [hr0_eq] at hpj0
    rcases hpj0 with ⟨hr0_lt, _, hr0_1, _, hr0_uniq⟩
    have hdot_v : dotLenZMod ncols (st.2.2.getD r0 []) vTrue = vTrue.getD j0 0 := by
      dsimp only [dotLenZMod]
      have hcongr : ((List.range ncols).map fun c => (st.2.2.getD r0 []).getD c 0 * vTrue.getD c 0).sum =
          ((List.range ncols).map fun c => if c = j0 then vTrue.getD j0 0 else 0).sum := by
        refine list_sum_zmod_congr (List.range ncols) _ _ fun c hc => ?_
        have hc' := List.mem_range.mp hc
        by_cases hcj : c = j0
        · subst hcj; simp only [↓reduceIte, hr0_1, one_mul]
        · obtain ⟨r_c, hrc_eq⟩ := hall c hc'
          have hpc := hpiv c hc'
          rw [hrc_eq] at hpc
          have hrc_ne : r0 ≠ r_c := fun heq => hcj (hr0_uniq c hc' (heq ▸ hrc_eq))
          simp only [hcj, ↓reduceIte, hpc.2.2.2.1 r0 (by omega) hrc_ne, zero_mul]
      rw [hcongr]
      clear * - hj0
      have hsum_single : ∀ (xs : List Nat), xs.Nodup →
          (xs.map fun c => if c = j0 then vTrue.getD j0 0 else 0).sum =
            if j0 ∈ xs then vTrue.getD j0 0 else 0 := by
        intro xs hnd
        induction xs with
        | nil => simp
        | cons z zs ih =>
            obtain ⟨hz_not, hzs_nd⟩ := List.nodup_cons.mp hnd
            simp only [List.map_cons, List.sum_cons, ih hzs_nd]
            by_cases hzj : z = j0
            · subst hzj; simp [hz_not]
            · simp [hzj, Ne.symm hzj]
      rw [hsum_single (List.range ncols) List.nodup_range]
      simp only [List.mem_range.mpr hj0, ↓reduceIte]
    have hzero_r0 := hv_fin r0 (by omega)
    rw [hdot_v] at hzero_r0
    exact hvj0 hzero_r0
  rcases hfree with ⟨cf0, hcf0_lt, hcf0_none⟩
  let predFree : Nat → Bool := fun j => match st.2.1.getD j none with | none => true | some _ => false
  have hcf_spec : ∃ cf, (List.range ncols).find? predFree = some cf ∧ cf < ncols ∧
      st.2.1.getD cf none = none := by
    cases hf : (List.range ncols).find? predFree with
    | none =>
        have hfalse := List.find?_eq_none.mp hf cf0 (List.mem_range.mpr hcf0_lt)
        dsimp only [predFree] at hfalse; rw [hcf0_none] at hfalse; exact absurd rfl hfalse
    | some cf =>
        have hmem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
        have hsat := List.find?_some (p := predFree) hf
        cases hpc : st.2.1.getD cf none with
        | none => exact ⟨cf, rfl, hmem, hpc⟩
        | some _ => dsimp only [predFree] at hsat; rw [hpc] at hsat; cases hsat
  rcases hcf_spec with ⟨cf, hcf_find, hcf_lt, hcf_none⟩
  let kv := rrefKernelVecZ ncols st
  have hkv_len : kv.length = ncols := by simp [kv, rrefKernelVecZ]
  have hkv_get : ∀ j < ncols, kv.getD j 0 =
      if j = cf then 1 else match st.2.1.getD j none with
        | none => 0
        | some r => -((st.2.2.getD r []).getD cf 0) := by
    intro j hj
    dsimp only [kv, rrefKernelVecZ]
    rw [hcf_find, Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hj, Option.map_some, Option.getD_some]
  have hkv_cf : kv.getD cf 0 = 1 := by rw [hkv_get cf hcf_lt]; simp only [↓reduceIte]
  have hkv_nz : ∃ j < ncols, kv.getD j 0 ≠ 0 := ⟨cf, hcf_lt, by rw [hkv_cf]; exact zmod_one_ne_zero hq⟩
  have hkv_st : ∀ r < nrows, dotLenZMod ncols (st.2.2.getD r []) kv = 0 := by
    intro r hr
    by_cases hrp : r < st.1
    · obtain ⟨j0, hj0, hpj0⟩ := hcov r hrp
      have hj0_ne_cf : j0 ≠ cf := fun heq => by
        rw [heq, hcf_none] at hpj0; cases hpj0
      have hdot_j0 : dotLenZMod ncols (st.2.2.getD r []) kv =
          (st.2.2.getD r []).getD j0 0 * kv.getD j0 0 +
          (st.2.2.getD r []).getD cf 0 * kv.getD cf 0 := by
        refine dotLenZMod_two_nonzero ncols (st.2.2.getD r []) kv j0 cf hj0 hcf_lt hj0_ne_cf ?_
        intro c hc hcj hcc
        cases hpc : st.2.1.getD c none with
        | none =>
            have hkv_c : kv.getD c 0 = 0 := by
              rw [hkv_get c hc]; simp only [hcc, ↓reduceIte, hpc]
            rw [hkv_c, mul_zero]
        | some r_c =>
            have hp_c := hpiv c hc
            rw [hpc] at hp_c
            have hne_rc : r ≠ r_c := fun heq => hcj (hp_c.2.2.2.2 j0 hj0 (heq ▸ hpj0)).symm
            rw [hp_c.2.2.2.1 r hr hne_rc, zero_mul]
      have hp_j0 := hpiv j0 hj0
      rw [hpj0] at hp_j0
      have hkv_j0 : kv.getD j0 0 = -((st.2.2.getD r []).getD cf 0) := by
        rw [hkv_get j0 hj0]; simp only [hj0_ne_cf, ↓reduceIte, hpj0]
      rw [hdot_j0, hp_j0.2.2.1, hkv_j0, hkv_cf]
      ring
    · refine dotLenZMod_zero_of_forall ncols (st.2.2.getD r []) kv ?_
      intro c hc; exact hzero r (by omega) hr c hc
  exact ⟨hkv_len, hkv_nz, (hnull kv).mpr hkv_st⟩

private theorem polyMulList_getD_eq {q : Nat} (A E : List (ZMod q)) (j : Nat) :
    (polyMulList A E).getD j 0 =
      ((List.range (j + 1)).map fun t => A.getD t 0 * E.getD (j - t) 0).sum := by
  induction A generalizing j with
  | nil => simp [polyMulList]
  | cons a as ih =>
      have hget : ∀ (u v : List (ZMod q)) (k : Nat),
          (HardnessVsRandomnessNW.polyAdd u v).getD k 0 = u.getD k 0 + v.getD k 0 := by
        intro u; induction u with
        | nil => intro v k; simp [HardnessVsRandomnessNW.polyAdd]
        | cons _ _ ih' =>
            intro v k; cases v with
            | nil => simp [HardnessVsRandomnessNW.polyAdd]
            | cons _ _ =>
                cases k with
                | zero => rfl
                | succ k' => simp only [HardnessVsRandomnessNW.polyAdd, List.getD_cons_succ, ih']
      dsimp only [polyMulList]
      rw [hget]
      have hsc : (polyScale a E).getD j 0 = a * E.getD j 0 := by
        simp only [polyScale, List.getD_eq_getElem?_getD, List.getElem?_map]
        cases E[j]? <;> simp
      rw [hsc]
      cases j with
      | zero => simp [List.range_one]
      | succ j' =>
          rw [List.getD_cons_succ, ih j']
          conv_rhs => rw [List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
          rw [show (a :: as).getD 0 0 = a from rfl, Nat.sub_zero]
          congr 1
          refine list_sum_zmod_congr (List.range (j' + 1)) _ _ fun t _ => ?_
          dsimp only [Function.comp_apply]
          simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]

private theorem list_filter_partition_length {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter fun x => !p x).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.filter_cons, List.length_cons]
      by_cases hp : p x = true
      · simp only [hp, Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      · have hp' : p x = false := Bool.eq_false_iff.mpr hp
        simp only [hp', Bool.false_eq_true, Bool.not_false, ↓reduceIte, List.length_cons]; omega

private theorem polyExactDivZ_spec {q : Nat} (hq : Nat.Prime q) (n e : Nat)
    (P Q E : List (ZMod q)) (hP : P.length = n) (hQ : Q.length = n + e)
    (hE : E.length = e + 1) (hEnz : PolyNonzero E)
    (hmatch : ∀ j < n + e, Q.getD j 0 = (polyMulList P E).getD j 0) :
    polyExactDivZ n e Q E = P := by
  have hd_spec : ∃ dE ≤ e, E.getD dE 0 ≠ 0 ∧ (∀ j, dE < j → j < e + 1 → E.getD j 0 = 0) ∧
      ((List.range (e + 1)).foldl
        (fun acc j => if E.getD j 0 ≠ 0 then some j else acc) none).getD 0 = dE := by
    have hfold : ∀ m : Nat,
        let r := (List.range m).foldl
          (fun acc j => if E.getD j 0 ≠ 0 then some j else acc) none
        (∀ d, r = some d → d < m ∧ E.getD d 0 ≠ 0 ∧ ∀ j, d < j → j < m → E.getD j 0 = 0) ∧
        (r = none → ∀ j < m, E.getD j 0 = 0) := by
      intro m
      induction m with
      | zero =>
          exact ⟨fun _ h => absurd h (by simp), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
      | succ m ih =>
          dsimp only
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          split_ifs with hm
          · refine ⟨fun d hd => ?_, fun h => absurd h (by simp)⟩
            have heq := Option.some.inj hd; subst heq
            exact ⟨Nat.lt_succ_self _, hm, fun j hj1 hj2 => by omega⟩
          · refine ⟨fun d hd => ?_, fun hnone j hj => ?_⟩
            · obtain ⟨h1, h2, h3⟩ := ih.1 d hd
              refine ⟨by omega, h2, fun j hj1 hj2 => ?_⟩
              rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj2) with hlt | rfl
              · exact h3 j hj1 hlt
              · exact not_ne_iff.mp hm
            · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
              · exact ih.2 hnone j hlt
              · exact not_ne_iff.mp hm
    have hm := hfold (e + 1)
    cases hr : (List.range (e + 1)).foldl
        (fun acc j => if E.getD j 0 ≠ 0 then some j else acc) none with
    | none =>
        exfalso
        obtain ⟨c, hc_mem, hc_ne⟩ := hEnz
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp hc_mem
        have hj0 := hm.2 hr j (by omega)
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, hj_eq] at hj0
        exact hc_ne hj0
    | some dE =>
        obtain ⟨hd1, hd2, hd3⟩ := hm.1 dE hr
        exact ⟨dE, by omega, hd2, hd3, rfl⟩
  rcases hd_spec with ⟨dE, hdE_le, hdE_ne, hdE_zero, hd_val⟩
  have hE_ge : ∀ j, dE < j → E.getD j 0 = 0 := by
    intro j hj
    by_cases hj_lt : j < e + 1
    · exact hdE_zero j hj hj_lt
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  let invL := zmodInv q (E.getD dE 0)
  have hinv : E.getD dE 0 * invL = 1 := zmodInv_mul_cancel hq hdE_ne
  have hQ_init : padTruncPoly (n + e) Q = padTruncPoly (n + e) (polyMulList (P.take n) E) := by
    rw [List.take_of_length_le (by omega : P.length ≤ n)]
    apply List.ext_getElem
    · simp [padTruncPoly_length]
    · intro j hj1 hj2
      simp only [padTruncPoly, List.length_map, List.length_range] at hj1
      simp only [padTruncPoly, List.getElem_map, List.getElem_range]
      exact hmatch j hj1
  have hsteps : ∀ step ≤ n,
      let st := (List.range step).foldl (fun (st : List (ZMod q) × List (ZMod q)) s =>
        polyExactDivStepZ n e dE invL E (n - 1 - s) st.1 st.2)
        (padTruncPoly (n + e) Q, [])
      st.1 = padTruncPoly (n + e) (polyMulList (P.take (n - step)) E) ∧
      st.2 = P.drop (n - step) := by
    intro step hstep
    induction step with
    | zero => simpa [Nat.sub_zero, hP] using hQ_init
    | succ s ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        obtain ⟨ih1, ih2⟩ := ih (by omega)
        rw [ih1, ih2]
        set k := n - 1 - s
        have hns : n - s = k + 1 := by omega
        have hns1 : n - (s + 1) = k := by omega
        rw [hns, hns1]
        have hck : (padTruncPoly (n + e) (polyMulList (P.take (k + 1)) E)).getD (k + dE) 0 * invL =
            P.getD k 0 := by
          have hk_lt : k + dE < n + e := by omega
          rw [padTruncPoly_getD, ite_eq_left_iff.mpr (fun hn => absurd hk_lt hn),
            polyMulList_getD_eq]
          have hsum_k : ((List.range (k + dE + 1)).map fun t =>
              (P.take (k + 1)).getD t 0 * E.getD (k + dE - t) 0).sum =
              P.getD k 0 * E.getD dE 0 := by
            have hcongr : ((List.range (k + dE + 1)).map fun t =>
                (P.take (k + 1)).getD t 0 * E.getD (k + dE - t) 0).sum =
                ((List.range (k + dE + 1)).map fun t =>
                  if t = k then P.getD k 0 * E.getD dE 0 else 0).sum := by
              refine list_sum_zmod_congr (List.range (k + dE + 1)) _ _ fun t _ => ?_
              by_cases htk : t = k
              · subst htk
                have hpk : (P.take (k + 1)).getD k 0 = P.getD k 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self _),
                    ← List.getD_eq_getElem?_getD]
                rw [hpk, Nat.add_sub_cancel_left]; simp
              · by_cases hlt : t < k
                · have he0 : E.getD (k + dE - t) 0 = 0 := hE_ge _ (by omega)
                  rw [he0, mul_zero]; simp [htk]
                · have hp0 : (P.take (k + 1)).getD t 0 = 0 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_take]; omega),
                      Option.getD_none]
                  rw [hp0, zero_mul]; simp [htk]
            rw [hcongr]
            have hk_mem : k ∈ List.range (k + dE + 1) := List.mem_range.mpr (by omega)
            clear * - hk_mem
            have hsingle : ∀ xs : List Nat, xs.Nodup →
                (xs.map fun t => if t = k then P.getD k 0 * E.getD dE 0 else 0).sum =
                if k ∈ xs then P.getD k 0 * E.getD dE 0 else 0 := by
              intro xs hnd
              induction xs with
              | nil => simp
              | cons z zs ih' =>
                  obtain ⟨hz_not, hzs_nd⟩ := List.nodup_cons.mp hnd
                  simp only [List.map_cons, List.sum_cons, ih' hzs_nd]
                  by_cases hzk : z = k
                  · subst hzk; simp [hz_not]
                  · simp [hzk, Ne.symm hzk]
            rw [hsingle _ List.nodup_range, ite_eq_left_iff.mpr (fun hn => absurd hk_mem hn)]
          rw [hsum_k, mul_assoc, hinv, mul_one]
        dsimp only [polyExactDivStepZ]
        constructor
        · apply List.ext_getElem
          · simp [padTruncPoly_length]
          · intro j hj1 hj2
            simp only [List.length_map, List.length_range] at hj1
            simp only [List.getElem_map, List.getElem_range]
            rw [hck, padTruncPoly_getD, ite_eq_left_iff.mpr (fun hn => absurd hj1 hn)]
            conv_rhs => simp only [padTruncPoly, List.getElem_map, List.getElem_range]
            rw [polyMulList_getD_eq, polyMulList_getD_eq]
            have hdiff : ((List.range (j + 1)).map fun t =>
                (P.take (k + 1)).getD t 0 * E.getD (j - t) 0).sum =
                ((List.range (j + 1)).map fun t =>
                  (P.take k).getD t 0 * E.getD (j - t) 0).sum +
                (if k ≤ j ∧ j - k ≤ dE then P.getD k 0 * E.getD (j - k) 0 else 0) := by
              have hk_term : (if k ≤ j ∧ j - k ≤ dE then P.getD k 0 * E.getD (j - k) 0 else 0) =
                  if k ≤ j then P.getD k 0 * E.getD (j - k) 0 else 0 := by
                by_cases hkj : k ≤ j
                · by_cases hjk : j - k ≤ dE
                  · simp only [hkj, hjk, and_self, ↓reduceIte]
                  · simp only [hkj, hjk, and_false, ↓reduceIte]
                    rw [hE_ge (j - k) (by omega), mul_zero]
                · simp only [hkj, false_and, ↓reduceIte]
              rw [hk_term]
              have hterm : (if k ≤ j then P.getD k 0 * E.getD (j - k) 0 else 0) =
                  ((List.range (j + 1)).map fun t =>
                    if t = k then P.getD k 0 * E.getD (j - k) 0 else 0).sum := by
                have hsingle : ∀ xs : List Nat, xs.Nodup →
                    (xs.map fun t => if t = k then P.getD k 0 * E.getD (j - k) 0 else 0).sum =
                    if k ∈ xs then P.getD k 0 * E.getD (j - k) 0 else 0 := by
                  intro xs hnd
                  induction xs with
                  | nil => simp
                  | cons z zs ih' =>
                      obtain ⟨hz_not, hzs_nd⟩ := List.nodup_cons.mp hnd
                      simp only [List.map_cons, List.sum_cons, ih' hzs_nd]
                      by_cases hzk : z = k
                      · subst hzk; simp [hz_not]
                      · simp [hzk, Ne.symm hzk]
                rw [hsingle _ List.nodup_range]
                by_cases hkj : k ≤ j
                · have hmem : k ∈ List.range (j + 1) := List.mem_range.mpr (by omega)
                  simp [hkj, hmem]
                · have hnmem : k ∉ List.range (j + 1) := by simp [List.mem_range]; omega
                  simp [hkj, hnmem]
              rw [hterm, ← list_sum_zmod_map_add]
              refine list_sum_zmod_congr (List.range (j + 1)) _ _ fun t _ => ?_
              by_cases htk : t = k
              · subst htk
                have hp0 : (P.take k).getD k 0 = 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [List.length_take]; omega),
                    Option.getD_none]
                have hp1 : (P.take (k + 1)).getD k 0 = P.getD k 0 := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self _),
                    ← List.getD_eq_getElem?_getD]
                rw [hp0, hp1, zero_mul, zero_add]
                simp only [↓reduceIte]
              · have htake : (P.take (k + 1)).getD t 0 = (P.take k).getD t 0 := by
                  simp only [List.getD_eq_getElem?_getD]
                  by_cases htk_lt : t < k
                  · rw [List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt htk_lt]
                  · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
                      List.getElem?_eq_none (by rw [List.length_take]; omega)]
                rw [htake]
                simp only [htk, ↓reduceIte, add_zero]
            by_cases hc : k ≤ j ∧ j - k ≤ dE
            · simp only [hc, and_self, ↓reduceIte]
              rw [hdiff]
              simp only [hc, and_self, ↓reduceIte]
              ring
            · simp only [hc, ↓reduceIte]
              rw [hdiff]
              simp only [hc, ↓reduceIte, add_zero]
        · rw [hck]
          have hpk : P.getD k 0 = P[k] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          rw [hpk]
          exact (List.drop_eq_getElem_cons (by omega)).symm
  dsimp only [polyExactDivZ]
  rw [hd_val]
  have hfin := (hsteps n (Nat.le_refl _)).2
  simpa only [Nat.sub_self, List.drop_zero] using hfin

/-- **Berlekamp–Welch Unique Decoding Theorem (`bwDecodeZ_eq_of_errors_le`):**
For any prime `q`, message length `n`, error budget `e` with `n + 2 * e < q`, degree-`< n`
polynomial `P` (`P.length = n`), and evaluation table `ys` (`ys.length = q`) disagreeing with `P`
on at most `e` coordinates of `{0, ..., q - 1}`, `bwDecodeZ n e ys = P`. -/
theorem bwDecodeZ_eq_of_errors_le {q : Nat} (hq : Nat.Prime q) (n e : Nat)
    (hle : n + 2 * e < q) (P ys : List (ZMod q))
    (hP : P.length = n) (hys : ys.length = q)
    (hbad : ((List.range q).filter fun i =>
      decide (ys.getD i 0 ≠ evalZModPoly P (i : ZMod q))).length ≤ e) :
    bwDecodeZ n e ys = P := by
  have : NeZero q := ⟨hq.ne_zero⟩
  let bad := (List.range q).filter fun i => decide (ys.getD i 0 ≠ evalZModPoly P (i : ZMod q))
  have hbad_mem : ∀ ls : List Nat,
      let E := ls.foldl (fun (acc : List (ZMod q)) (i : Nat) => polyMulLin (-(i : ZMod q)) acc) [1]
      E ≠ [] ∧ E.length = ls.length + 1 ∧ E.getD ls.length 0 = 1 ∧
      (∀ i ∈ ls, evalZModPoly E (i : ZMod q) = 0) := by
    intro ls
    induction ls using List.reverseRecOn with
    | nil => exact ⟨by simp, rfl, rfl, fun _ h => by cases h⟩
    | append_singleton ls x ih =>
        dsimp only
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        dsimp only at ih
        rcases ih with ⟨hne, hlen, htop, hroots⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro h0
          have hln := congrArg List.length h0
          rw [polyMulLin_length, List.length_nil] at hln
          omega
        · rw [polyMulLin_length, hlen, List.length_append, List.length_singleton]
        · rw [List.length_append, List.length_singleton, ← hlen, polyMulLin_top_coeff _ _ hne,
            hlen, Nat.add_sub_cancel]
          exact htop
        · intro i hi
          rw [evalZModPoly_polyMulLin]
          rcases List.mem_append.mp hi with hi_ls | hi_x
          · rw [hroots i hi_ls, mul_zero]
          · rw [List.mem_singleton.mp hi_x, add_neg_cancel, zero_mul]
  have hbad_le : bad.length ≤ e := hbad
  rcases hbad_mem bad with ⟨hE_ne, hE_len, hE_top, hE_roots⟩
  let E_raw := bad.foldl (fun (acc : List (ZMod q)) (i : Nat) => polyMulLin (-(i : ZMod q)) acc) [1]
  have hE_raw_len : E_raw.length = bad.length + 1 := hE_len
  let E_true := padTruncPoly (e + 1) E_raw
  let Q_true := padTruncPoly (n + e) (polyMulList P E_true)
  have hQ_len : Q_true.length = n + e := padTruncPoly_length _ _
  have hE_true_len : E_true.length = e + 1 := padTruncPoly_length _ _
  have hE_true_ne : E_true ≠ [] := fun h0 => by
    have := congrArg List.length h0; rw [hE_true_len, List.length_nil] at this; omega
  have hPQ_len : (polyMulList P E_true).length ≤ n + e := by
    have := polyMulList_length_le P E_true hE_true_ne
    omega
  let vTrue := Q_true ++ E_true
  have hv_len : vTrue.length = n + 2 * e + 1 := by
    simp only [vTrue, List.length_append, hQ_len, hE_true_len]; omega
  have hv_nz : ∃ j < n + 2 * e + 1, vTrue.getD j 0 ≠ 0 := by
    refine ⟨n + e + bad.length, by omega, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hQ_len,
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD (l := E_true) (i := bad.length) (a := 0),
      padTruncPoly_getD, ite_eq_left_iff.mpr (fun hn => absurd (by omega : bad.length < e + 1) hn),
      hE_top]
    exact zmod_one_ne_zero hq
  have hM0_len : (bwMatZ n e ys).length = q := by simp [bwMatZ]
  have hM0_row : ∀ r < q, ((bwMatZ n e ys).getD r []).length = n + 2 * e + 1 := by
    intro r hr
    simp only [bwMatZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
      Option.map_some, Option.getD_some, bwMatRowZ, List.length_map, List.length_range]
  have hv_ker : ∀ r < q, dotLenZMod (n + 2 * e + 1) ((bwMatZ n e ys).getD r []) vTrue = 0 := by
    intro r hr
    simp only [bwMatZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr,
      Option.map_some, Option.getD_some]
    rw [bwMatRowZ_dot_eq n e ys Q_true E_true hQ_len hE_true_len r]
    rw [evalZModPoly_padTruncPoly (n + e) _ _ hPQ_len, evalZModPoly_polyMulList]
    by_cases hbad_r : ys.getD r 0 ≠ evalZModPoly P (r : ZMod q)
    · have hr_mem : r ∈ bad := List.mem_filter.mpr ⟨List.mem_range.mpr hr, decide_eq_true hbad_r⟩
      have he0 : evalZModPoly E_true (r : ZMod q) = 0 := by
        rw [evalZModPoly_padTruncPoly (e + 1) _ _ (by omega)]
        exact hE_roots r hr_mem
      rw [he0, mul_zero, mul_zero, sub_self]
    · have hyeq : ys.getD r 0 = evalZModPoly P (r : ZMod q) := by
        by_contra hne; exact hbad_r hne
      rw [hyeq, sub_self]
  obtain ⟨hkv_len, hkv_nz, hkv_ker⟩ := rrefMatZ_kernel_spec hq q (n + 2 * e + 1)
    (bwMatZ n e ys) hM0_len hM0_row vTrue hv_len hv_nz hv_ker
  set st := rrefMatZ q (n + 2 * e + 1) (bwMatZ n e ys)
  set kv := rrefKernelVecZ (n + 2 * e + 1) st
  set Q := kv.take (n + e)
  set E := kv.drop (n + e)
  have hQ_len' : Q.length = n + e := by simp [Q, hkv_len]; omega
  have hE_len' : E.length = e + 1 := by simp [E, hkv_len]; omega
  have hkv_eq : Q ++ E = kv := List.take_append_drop _ _
  have hbw_eq : ∀ i < q, evalZModPoly Q (i : ZMod q) = ys.getD i 0 * evalZModPoly E (i : ZMod q) := by
    intro i hi
    have hdot := hkv_ker i hi
    simp only [bwMatZ, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some] at hdot
    rw [← hkv_eq, bwMatRowZ_dot_eq n e ys Q E hQ_len' hE_len' i] at hdot
    exact sub_eq_zero.mp hdot
  have hEnz : HardnessVsRandomnessNW.PolyNonzero E := by
    by_contra hEz
    have hE_all0 : ∀ c ∈ E, c = 0 := fun c hc => by
      by_contra hne; exact hEz ⟨c, hc, hne⟩
    have hQ_all0 : ∀ i < q, evalZModPoly Q (i : ZMod q) = 0 := by
      have heval0 : ∀ (p : List (ZMod q)) (x : ZMod q), (∀ c ∈ p, c = 0) → evalZModPoly p x = 0 := by
        intro p x h0
        induction p with
        | nil => rfl
        | cons c cs ih =>
            simp only [HardnessVsRandomnessNW.evalZModPoly, h0 c List.mem_cons_self,
              ih (fun d hd => h0 d (List.mem_cons_of_mem _ hd)), mul_zero, add_zero]
      intro i hi
      rw [hbw_eq i hi, heval0 E (i : ZMod q) hE_all0, mul_zero]
    have hQnz : ¬ HardnessVsRandomnessNW.PolyNonzero Q := by
      intro hQ_pos
      cases hne_sz : n + e with
      | zero =>
          have hQnil : Q = [] := List.eq_nil_of_length_eq_zero (by omega)
          obtain ⟨_, hc, _⟩ := hQ_pos; rw [hQnil] at hc; cases hc
      | succ a =>
          have hroots := HardnessVsRandomnessNW.zmodPoly_card_roots_le hq a Q (by omega) hQ_pos
          have hfull : HardnessVsRandomnessNW.zmodPolyRootsList q Q = List.finRange q := by
            rw [HardnessVsRandomnessNW.zmodPolyRootsList, List.filter_eq_self]
            intro x _; exact decide_eq_true (hQ_all0 x.1 x.2)
          rw [hfull, List.length_finRange] at hroots
          omega
    rcases hkv_nz with ⟨j, hj, hj_ne⟩
    have hmem : kv[j] ∈ Q ++ E := by
      rw [hkv_eq]; exact List.getElem_mem (by rw [hkv_len]; exact hj)
    rcases List.mem_append.mp hmem with hq_mem | he_mem
    · have hc0 : kv[j] = 0 := by
        by_contra hc_ne; exact hQnz ⟨kv[j], hq_mem, hc_ne⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hj_ne
      exact hj_ne hc0
    · exact absurd (hE_all0 kv[j] he_mem) (by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hj_ne
        exact hj_ne)
  have hmatch : ∀ j < n + e, Q.getD j 0 = (polyMulList P E).getD j 0 := by
    cases hne_sz : n + e with
    | zero => intro j hj; omega
    | succ a =>
        let PE := padTruncPoly (n + e) (polyMulList P E)
        let D := HardnessVsRandomnessNW.polySub Q PE
        have hD_len : D.length = a + 1 := by
          dsimp only [D]
          rw [HardnessVsRandomnessNW.polySub_length (by rw [hQ_len', padTruncPoly_length]),
            hQ_len', hne_sz]
        have hPE_len : (polyMulList P E).length ≤ n + e := by
          have hmul_le := polyMulList_length_le P E (fun h0 => by
            have h0len := congrArg List.length h0
            rw [hE_len', List.length_nil] at h0len
            exact Nat.succ_ne_zero _ h0len)
          omega
        have hgood_sub : ∀ x ∈ (List.finRange q).filter (fun x : Fin q =>
            !decide (ys.getD x.1 0 ≠ evalZModPoly P (x.1 : ZMod q))),
            x ∈ HardnessVsRandomnessNW.zmodPolyRootsList q D := by
          intro x hx
          have hx_ok : ys.getD x.1 0 = evalZModPoly P (x.1 : ZMod q) := by
            have h2 := (List.mem_filter.mp hx).2
            simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_not] at h2
            exact h2
          simp only [HardnessVsRandomnessNW.zmodPolyRootsList, List.mem_filter, List.mem_finRange,
            true_and, decide_eq_true_eq]
          dsimp only [D]
          rw [evalZModPoly_sub, evalZModPoly_padTruncPoly (n + e) _ _ hPE_len,
            evalZModPoly_polyMulList, hbw_eq x.1 x.2, hx_ok, sub_self]
        have hgood_len : q - e ≤
            ((List.finRange q).filter (fun x : Fin q =>
              !decide (ys.getD x.1 0 ≠ evalZModPoly P (x.1 : ZMod q)))).length := by
          have hpart := list_filter_partition_length (List.finRange q)
            (fun x : Fin q => decide (ys.getD x.1 0 ≠ evalZModPoly P (x.1 : ZMod q)))
          rw [List.length_finRange] at hpart
          have hbad_fin : ((List.finRange q).filter (fun x : Fin q =>
              decide (ys.getD x.1 0 ≠ evalZModPoly P (x.1 : ZMod q)))).length ≤ bad.length :=
            HardnessVsRandomnessNW.nodup_length_le_of_inj_maps (fun x : Fin q => x.1)
              ((List.nodup_finRange q).filter _)
              (fun x hx => by
                have hx' := List.mem_filter.mp hx
                exact List.mem_filter.mpr ⟨List.mem_range.mpr x.2, hx'.2⟩)
              (fun _ _ _ _ h => Fin.ext h)
          have hbad_le : bad.length ≤ e := hbad
          omega
        have hD_roots_ge : q - e ≤ (HardnessVsRandomnessNW.zmodPolyRootsList q D).length :=
          le_trans hgood_len (HardnessVsRandomnessNW.nodup_length_le_of_subset
            ((List.nodup_finRange q).filter _) hgood_sub)
        have hD_not_nz : ¬ HardnessVsRandomnessNW.PolyNonzero D := fun hDnz => by
          have hroots := HardnessVsRandomnessNW.zmodPoly_card_roots_le hq a D hD_len hDnz
          omega
        intro j hj
        have hDj0 : D.getD j 0 = 0 := by
          have hjD : j < D.length := by omega
          by_contra hne
          exact hD_not_nz ⟨D[j], List.getElem_mem hjD, by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjD, Option.getD_some] at hne
            exact hne⟩
        have hget_sub : ∀ (u v : List (ZMod q)) (k : Nat), u.length = v.length → k < u.length →
            (HardnessVsRandomnessNW.polySub u v).getD k 0 = u.getD k 0 - v.getD k 0 := by
          intro u; induction u with
          | nil => intro v k _ hk; simp at hk
          | cons _ _ ih =>
              intro v k hlen hk
              cases v with
              | nil => cases hlen
              | cons _ _ =>
                  cases k with
                  | zero => rfl
                  | succ k' =>
                      simp only [HardnessVsRandomnessNW.polySub, List.getD_cons_succ]
                      exact ih _ k' (Nat.succ.inj hlen) (by simp at hk; omega)
        rw [hget_sub Q PE j (by rw [hQ_len', padTruncPoly_length]) (by omega),
          padTruncPoly_getD, ite_eq_left_iff.mpr (fun hn => absurd (by omega : j < n + e) hn)] at hDj0
        exact sub_eq_zero.mp hDj0
  dsimp only [bwDecodeZ]
  exact polyExactDivZ_spec hq n e P Q E hP hQ_len' hE_len' hEnz hmatch
