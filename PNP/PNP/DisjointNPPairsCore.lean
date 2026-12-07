import PNP.PolyTimeTransducerBridge

/-!
# Core Theory of Disjoint NP Pairs and Polynomial-Time Pair Reductions

This module builds the theory of disjoint `NP` pairs (`DisjNP`) on top of the clocked
`BinaryMachine` and `CorePolyTimeFn` complexity bridges from `PNP.PolyTimeTransducerBridge`:

1. **`P/poly` Composition Under Polynomial-Time Reductions (Section 1):**
   - Unary-length and drop-by-ones `CorePolyTimeFn` helpers (`unaryLenWord`, `leadTruesWord`).
   - Oracle-free circuit specialization (`substPureCircuit`) and wire-preserving circuit
     composition (`composeCircuits`), proving `inPPoly_comp_corePolyTimeFn`.
2. **Disjoint NP Pairs, Reductions, and Separators (Section 2):**
   - `DisjNPPair`, polynomial-time many-one pair reductions `DisjNPReduces`, equivalence
     `DisjNPEquiv`, and bridges between `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeBlockMap`.
   - `Separates`, `IsSeparableInP`, `IsSeparableInPPoly`, and `IsSeparableInNPcoNP`, with
     downward closure under `DisjNPReduces` and invariance under `DisjNPEquiv`.
   - Collapse theorems (`p_eq_np_implies_all_disjNP_separable`,
     `inP_satWord_implies_all_disjNP_separable`, `np_eq_conp_implies_all_disjNP_np_conp_separable`).
   - Algebraic structure `(DisjNP, ≤_m^pp)`: symmetry (`DisjNPPair.symm`), bottom pair
     (`emptyDisjNPPair`), and disjoint-union join (`DisjNPPair.join`, `disjNP_join_lub`).
-/

set_option autoImplicit false

namespace PNP.DisjointNPPairsCore

open PNP.BinaryMachine
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.SATCertificate
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le unpairWord_pairWord pairWord_inj)
open PNP.HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton
open PNP.ClockedAlternationCore
open PNP.ClockedAlternationHierarchy
open PNP.ClockedAlternationCookLevin
open PNP.ClockedAlternationSelfReduce
open PNP.UniversalMachineNKt (InBM_NP inBM_NP_iff_satCertificate_inNP inBM_NP_satWord)
open PNP.SecondOrderBoundedArith
open PNP.PolyTimeTransducerBridge

export PNP.PolyTimeTransducerBridge (
  pairWord_eq_pairProof unpairWord_eq_unpackPairProof
  inBM_P_iff_satInP inBM_P_iff_clockedInBM_P inBM_P_iff_corePolyTimeFn_singleton
  inBM_P_implies_inBM_NP inBM_P_complement inBM_P_comp_corePolyTimeFn
  polyTimeBlockMap_implies_bmPolyTimeFn stackBlock_to_polyTimeBlockMap
  bmPolyTimeFn_implies_polyTimeBlockMap bmPolyTimeFn_iff_polyTimeBlockMap
  corePolyTimeFn_iff_polyTimeBlockMap inBM_NP_of_corePolyTimeReduces
  inBM_NP_cookLevin_reduction
)

/-- Binary word alias (`List Bool`). -/
abbrev Word := List Bool

/-! ### `InPPoly` Composition Under `CorePolyTimeFn` Reductions -/

private def unaryLenStep (_b : Bool) (acc : Word) : Word :=
  if (fstWord acc).isEmpty then acc
  else pairWord (fstWord acc).tail (true :: sndWord acc)

private def unaryLenWord (w : Word) : Word :=
  sndWord (w.foldl (fun a b => unaryLenStep b a) (pairWord w []))

private theorem foldl_unaryLenStep (xs rem : Word) (off : Nat) (hlen : rem.length = xs.length) :
    xs.foldl (fun a b => unaryLenStep b a) (pairWord rem (List.replicate off true)) =
      pairWord [] (List.replicate (off + xs.length) true) := by
  induction xs generalizing rem off with
  | nil =>
      have hnil : rem = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hnil; rfl
  | cons _ tl ih =>
      cases rem with
      | nil => simp at hlen
      | cons _ rtl =>
          dsimp only [List.foldl, unaryLenStep]
          rw [fstWord_pairWord, sndWord_pairWord]
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          have hrep : true :: List.replicate off true = List.replicate (off + 1) true := by
            rw [Nat.add_comm, List.replicate_add]; rfl
          rw [hrep]
          have hih := ih rtl (off + 1) (by simpa using hlen)
          rw [show off + 1 + tl.length = off + (tl.length + 1) by omega] at hih
          exact hih

private theorem unaryLenWord_eq (w : Word) : unaryLenWord w = List.replicate w.length true := by
  dsimp only [unaryLenWord]
  have h := foldl_unaryLenStep w w 0 rfl
  rw [show (List.replicate 0 true : Word) = [] from rfl] at h
  rw [h, sndWord_pairWord, Nat.zero_add]

private theorem core_unaryLenWord : CorePolyTimeFn unaryLenWord := by
  have hstep : CorePolyTimeFn (fun p =>
      unaryLenStep ((fstWord p).headD false) (fstWord (sndWord p))) := by
    have hacc := core_fst_of core_snd
    have hf := core_fst_of hacc
    have hs := core_snd_of hacc
    exact (core_iteBool (core_isNil_of hf) hacc
      (core_pair (core_tailW_of hf) (core_consBit_of hs true))).of_eq fun p => by
      dsimp only [unaryLenStep]
  have hfold : CorePolyTimeFn (fun w =>
      w.foldl (fun a b => unaryLenStep b a) (pairWord w [])) := by
    refine core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
      (fun u acc => ∃ rem out : Word, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length)
      2 1 (fun u => ⟨u, [], rfl, by simp⟩) (fun u b acc ⟨rem, out, hacc, hlen⟩ => ?_)
    subst hacc
    have hlen' : (pairWord rem out).length ≤ 2 * (u.length + 1) ^ 1 := by
      rw [pairWord_length]; simp only [Nat.pow_one]; omega
    refine ⟨hlen', ?_⟩
    dsimp only [unaryLenStep]
    rw [fstWord_pairWord, sndWord_pairWord]
    cases rem with
    | nil => exact ⟨[], out, rfl, hlen⟩
    | cons _ rtl => exact ⟨rtl, true :: out, rfl, by simp only [List.length_cons] at hlen ⊢; omega⟩
  exact core_snd_of hfold

private def leadFlagStep (b : Bool) (st : Word) : Word :=
  if (sndWord st).isEmpty then st
  else if b then pairWord (true :: fstWord st) [true]
  else pairWord (fstWord st) []

private def leadTruesStep (b : Bool) (acc : Word) : Word :=
  if (fstWord acc).isEmpty then acc
  else pairWord (fstWord acc).tail (leadFlagStep b (sndWord acc))

private def leadTruesWord (v : Word) : Word :=
  fstWord (sndWord (v.foldl (fun a b => leadTruesStep b a) (pairWord v (pairWord [] [true]))))

private theorem foldl_leadTruesStep_done (xs rem out : Word) (hlen : rem.length = xs.length) :
    xs.foldl (fun a b => leadTruesStep b a) (pairWord rem (pairWord out [])) =
      pairWord [] (pairWord out []) := by
  induction xs generalizing rem with
  | nil =>
      have hr : rem = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
      subst hr; rfl
  | cons _ tl ih =>
      cases rem with
      | nil => simp at hlen
      | cons _ rtl =>
          dsimp only [List.foldl, leadTruesStep, leadFlagStep]
          rw [fstWord_pairWord, sndWord_pairWord, sndWord_pairWord]
          simp only [List.isEmpty_cons, List.isEmpty_nil, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons]
          exact ih rtl (by simpa using hlen)

private theorem foldl_leadTruesStep_pref (j : Nat) (rest rem out : Word)
    (hlen : rem.length = j + 1 + rest.length) :
    (List.replicate j true ++ false :: rest).foldl (fun a b => leadTruesStep b a)
        (pairWord rem (pairWord out [true])) =
      pairWord [] (pairWord (List.replicate j true ++ out) []) := by
  induction j generalizing rem out with
  | zero =>
      cases rem with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons _ rtl =>
          dsimp only [List.replicate, List.nil_append, List.foldl, leadTruesStep, leadFlagStep]
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          exact foldl_leadTruesStep_done rest rtl out (by simp only [List.length_cons] at hlen; omega)
  | succ j' ih =>
      cases rem with
      | nil => simp only [List.length_nil] at hlen; omega
      | cons _ rtl =>
          dsimp only [List.replicate_succ, List.cons_append, List.foldl, leadTruesStep, leadFlagStep]
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
          have hih := ih rtl (true :: out) (by simp only [List.length_cons] at hlen; omega)
          have hcomm : ∀ k : Nat,
              List.replicate k true ++ true :: out = true :: (List.replicate k true ++ out) := by
            intro k
            induction k with
            | zero => rfl
            | succ k ihk => rw [List.replicate_succ, List.cons_append, List.cons_append, ihk]
          rw [← hcomm]
          exact hih

private theorem leadTruesWord_eq (j : Nat) (rest : Word) :
    leadTruesWord (List.replicate j true ++ false :: rest) = List.replicate j true := by
  dsimp only [leadTruesWord]
  have h := foldl_leadTruesStep_pref j rest (List.replicate j true ++ false :: rest) []
    (by simp only [List.length_append, List.length_cons, List.length_replicate]; omega)
  rw [h, sndWord_pairWord, fstWord_pairWord, List.append_nil]

private theorem core_leadTruesWord : CorePolyTimeFn leadTruesWord := by
  have hstep : CorePolyTimeFn (fun p =>
      leadTruesStep ((fstWord p).headD false) (fstWord (sndWord p))) := by
    have hb' : CorePolyTimeFn (fun p => [(fstWord p).headD false]) :=
      (core_eq (core_comp core_headBit core_fst) (core_const [true])).of_eq fun p => by
        cases fstWord p <;> simp
    have hacc := core_fst_of core_snd
    have hrem := core_fst_of hacc
    have hst := core_snd_of hacc
    have hout := core_fst_of hst
    have hfl := core_snd_of hst
    have hflag : CorePolyTimeFn (fun p =>
        leadFlagStep ((fstWord p).headD false) (sndWord (fstWord (sndWord p)))) :=
      (core_iteBool (core_isNil_of hfl) hst
        (core_iteBool hb' (core_pair (core_consBit_of hout true) (core_const [true]))
          (core_pair hout (core_const [])))).of_eq fun p => by
        dsimp only [leadFlagStep]
    exact (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) hflag)).of_eq fun p => by
      dsimp only [leadTruesStep]
  have hfold : CorePolyTimeFn (fun v =>
      v.foldl (fun a b => leadTruesStep b a) (pairWord v (pairWord [] [true]))) := by
    refine core_loopBits_bounded core_id (core_pair core_id (core_const (pairWord [] [true]))) hstep
      (fun u acc => ∃ rem out fl : Word, acc = pairWord rem (pairWord out fl) ∧
        rem.length + out.length ≤ u.length ∧ fl.length ≤ 1)
      3 1 (fun u => ⟨u, [], [true], rfl, by simp, le_rfl⟩)
      (fun u b acc ⟨rem, out, fl, hacc, hlen, hfl⟩ => ?_)
    subst hacc
    have hacc_len : (pairWord rem (pairWord out fl)).length ≤ 3 * (u.length + 1) ^ 1 := by
      rw [pairWord_length, pairWord_length]
      simp only [Nat.pow_one]
      omega
    refine ⟨hacc_len, ?_⟩
    dsimp only [leadTruesStep]
    rw [fstWord_pairWord, sndWord_pairWord]
    cases rem with
    | nil => exact ⟨[], out, fl, rfl, hlen, hfl⟩
    | cons _ rtl =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        dsimp only [leadFlagStep]
        rw [fstWord_pairWord, sndWord_pairWord]
        cases fl with
        | nil => exact ⟨rtl, out, [], rfl, by simp only [List.length_cons] at hlen; omega, by decide⟩
        | cons _ _ =>
            cases b with
            | false =>
                exact ⟨rtl, out, [], rfl, by simp only [List.length_cons] at hlen; omega, by decide⟩
            | true =>
                exact ⟨rtl, true :: out, [true], rfl,
                  by simp only [List.length_cons] at hlen ⊢; omega, by decide⟩
  exact core_fst_of (core_snd_of hfold)

private theorem foldl_tail_replicate (j : Nat) (w : Word) :
    (List.replicate j true).foldl (fun a _ => a.tail) w = w.drop j := by
  induction j generalizing w with
  | zero => simp
  | succ j' ih =>
      rw [List.replicate_succ, List.foldl_cons]
      cases w with
      | nil => simpa using ih []
      | cons _ tl => simpa [List.drop_succ_cons] using ih tl

private theorem core_dropByOnes {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => (leadTruesWord (sndWord u)).foldl (fun a _ => a.tail) (f (fstWord u))) := by
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hstep : CorePolyTimeFn (fun p => (fstWord (sndWord p)).tail) :=
    core_tailW_of (core_fst_of core_snd)
  refine core_loopBits_bounded (core_comp core_leadTruesWord core_snd) (core_comp hf' core_fst)
    hstep (fun u acc => acc.length ≤ wf.coeff * (u.length + 1) ^ wf.deg)
    wf.coeff wf.deg (fun u => ?_) (fun u _ acc hacc => ?_)
  · have h1 := wf.len_le (fstWord u)
    have h2 : (fstWord u).length + 1 ≤ u.length + 1 := Nat.succ_le_succ (fstWord_length_le u)
    exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 _))
  · refine ⟨hacc, ?_⟩
    cases acc with
    | nil => exact hacc
    | cons _ tl => exact le_trans (Nat.le_succ _) (by simpa using hacc)

/-! #### Circuit Specialization & Composition Helpers -/

private def gateIsPure : OracleCircuit.Gate → Bool
  | .oracle _ => false
  | _ => true

private def CircuitIsPure (C : OracleCircuit.Circuit) : Prop :=
  ∀ g ∈ C.gates, gateIsPure g = true

private def mapShiftGate (base : Nat) (inMap : Nat → OracleCircuit.Gate) :
    OracleCircuit.Gate → OracleCircuit.Gate
  | .falsum => .falsum
  | .verum => .verum
  | .input i => inMap i
  | .neg i => .neg (base + i)
  | .conj i j => .conj (base + i) (base + j)
  | .oracle _ => .falsum

private theorem mapShiftGate_isPure (base : Nat) (inMap : Nat → OracleCircuit.Gate)
    (hin : ∀ i, gateIsPure (inMap i) = true) (g : OracleCircuit.Gate) :
    gateIsPure (mapShiftGate base inMap g) = true := by
  cases g with
  | falsum | verum | neg _ | conj _ _ | oracle _ => rfl
  | input i => exact hin i

private theorem gateValid_mono {g : OracleCircuit.Gate} {vc p₁ p₂ : Nat}
    (hv : g.valid vc p₁ = true) (hp : p₁ ≤ p₂) : g.valid vc p₂ = true := by
  cases g with
  | falsum | verum | input _ => exact hv
  | neg i =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv ⊢
      omega
  | conj i j =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv ⊢
      omega
  | oracle is =>
      simp only [OracleCircuit.Gate.valid, List.all_eq_true, decide_eq_true_eq] at hv ⊢
      intro x hx; exact lt_of_lt_of_le (hv x hx) hp

private theorem mapShiftGate_valid {base vc newVC prec : Nat}
    {inMap : Nat → OracleCircuit.Gate}
    (hin : ∀ i, i < vc → (inMap i).valid newVC base = true)
    {g : OracleCircuit.Gate} (hg : g.valid vc prec = true) :
    (mapShiftGate base inMap g).valid newVC (base + prec) = true := by
  cases g with
  | falsum | verum | oracle _ => rfl
  | input i =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      exact gateValid_mono (hin i hg) (Nat.le_add_right base prec)
  | neg i =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      simp only [mapShiftGate, OracleCircuit.Gate.valid, decide_eq_true_eq]
      omega
  | conj i j =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg
      simp only [mapShiftGate, OracleCircuit.Gate.valid, decide_eq_true_eq]
      omega

private theorem evalGates_length (A : Word → Bool) (z : Word) :
    ∀ (gs : List OracleCircuit.Gate) (init : List Bool),
      (OracleCircuit.evalGates A z gs init).length = init.length + gs.length
  | [], init => rfl
  | g :: gs, init => by
      simp only [OracleCircuit.evalGates, List.length_cons]
      rw [evalGates_length A z gs _]
      simp only [List.length_append, List.length_singleton]
      omega

private theorem evalGates_mapShiftGate (base vc : Nat) (x z : Word)
    (inMap : Nat → OracleCircuit.Gate) (prefixVals : List Bool)
    (hpref : prefixVals.length = base)
    (hmap : ∀ idx, idx < vc → ∀ curVals : List Bool,
      (inMap idx).eval emptyOracle x (prefixVals ++ curVals) = OracleCircuit.lookup z idx) :
    ∀ (gs : List OracleCircuit.Gate) (curVals : List Bool),
      (∀ j (hj : j < gs.length), gs[j].valid vc (curVals.length + j) = true) →
      OracleCircuit.evalGates emptyOracle x (gs.map (mapShiftGate base inMap)) (prefixVals ++ curVals) =
        prefixVals ++ OracleCircuit.evalGates emptyOracle z gs curVals
  | [], curVals, _ => rfl
  | g :: gs, curVals, hvalid => by
      have hg0 : g.valid vc curVals.length = true := by
        simpa using hvalid 0 (Nat.zero_lt_succ _)
      have hgeval : (mapShiftGate base inMap g).eval emptyOracle x (prefixVals ++ curVals) =
          g.eval emptyOracle z curVals := by
        cases g with
        | falsum => rfl
        | verum => rfl
        | input i =>
            simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg0
            exact hmap i hg0 curVals
        | neg i =>
            simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg0
            dsimp only [mapShiftGate, OracleCircuit.Gate.eval, OracleCircuit.lookup]
            have hget : getElem? (prefixVals ++ curVals) (base + i) = curVals[i]? := by
              rw [List.getElem?_append_right (by omega), hpref, show base + i - base = i by omega]
            rw [hget]
        | conj i j =>
            simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hg0
            dsimp only [mapShiftGate, OracleCircuit.Gate.eval, OracleCircuit.lookup]
            have hgi : getElem? (prefixVals ++ curVals) (base + i) = curVals[i]? := by
              rw [List.getElem?_append_right (by omega), hpref, show base + i - base = i by omega]
            have hgj : getElem? (prefixVals ++ curVals) (base + j) = curVals[j]? := by
              rw [List.getElem?_append_right (by omega), hpref, show base + j - base = j by omega]
            rw [hgi, hgj]
        | oracle _ =>
            dsimp only [mapShiftGate, OracleCircuit.Gate.eval, emptyOracle]
      rw [List.map_cons, OracleCircuit.evalGates, OracleCircuit.evalGates, hgeval, List.append_assoc]
      refine evalGates_mapShiftGate base vc x z inMap prefixVals hpref hmap gs
        (curVals ++ [g.eval emptyOracle z curVals]) (fun j hj => ?_)
      have hv := hvalid (j + 1) (Nat.succ_lt_succ hj)
      simp only [List.getElem_cons_succ] at hv
      have hlen_eq : (curVals ++ [OracleCircuit.Gate.eval emptyOracle z curVals g]).length + j =
          curVals.length + (j + 1) := by
        simp only [List.length_append, List.length_singleton]; omega
      rwa [hlen_eq]

private theorem evalGates_append_prefix (A : Word → Bool) (x : Word)
    (gs₁ gs₂ : List OracleCircuit.Gate) (init : List Bool) :
    OracleCircuit.evalGates A x (gs₁ ++ gs₂) init =
      OracleCircuit.evalGates A x gs₂ (OracleCircuit.evalGates A x gs₁ init) := by
  induction gs₁ generalizing init with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, OracleCircuit.evalGates]; exact ih _

private theorem encodeGate_length_le_pure {g : OracleCircuit.Gate} {vc prec : Nat}
    (hp : gateIsPure g = true) (hv : g.valid vc prec = true) :
    (OracleCircuit.encodeGate g).length ≤ 5 + 2 * (vc + prec) := by
  cases g with
  | falsum | verum =>
      simp only [OracleCircuit.encodeGate, List.length_cons, List.length_nil]; omega
  | input i =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
        List.length_nil, OracleCircuit.unary, List.length_replicate]
      omega
  | neg i =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
        List.length_nil, OracleCircuit.unary, List.length_replicate]
      omega
  | conj i j =>
      simp only [OracleCircuit.Gate.valid, decide_eq_true_eq] at hv
      simp only [OracleCircuit.encodeGate, List.length_append, List.length_cons,
        List.length_nil, OracleCircuit.unary, List.length_replicate]
      omega
  | oracle _ => simp [gateIsPure] at hp

private theorem three_mul_gates_length_le_encode (C : OracleCircuit.Circuit) :
    3 * C.gates.length ≤ (OracleCircuit.encode C).length := by
  have hge3 : ∀ gs : List OracleCircuit.Gate, 3 * gs.length ≤ (OracleCircuit.encodeGates gs).length := by
    intro gs
    induction gs with
    | nil => simp [OracleCircuit.encodeGates]
    | cons g tl ih =>
        simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.length_append,
          List.length_cons] at ih ⊢
        have hg3 : 3 ≤ (OracleCircuit.encodeGate g).length := by
          cases g <;> simp [OracleCircuit.encodeGate]
        omega
  have hg := hge3 C.gates
  simp only [OracleCircuit.encode, List.length_append]
  omega

private theorem encode_pure_length_le {C : OracleCircuit.Circuit}
    (hwf : C.WellFormed) (hpure : CircuitIsPure C) :
    (OracleCircuit.encode C).length ≤
      (C.varCount + 1) + (C.gates.length + 1) + C.gates.length +
        C.gates.length * (5 + 2 * (C.varCount + C.gates.length)) := by
  have hgs : ∀ i, i ≤ C.gates.length →
      (OracleCircuit.encodeGates (C.gates.take i)).length ≤
        i * (5 + 2 * (C.varCount + C.gates.length)) := by
    intro i hi
    induction i with
    | zero => simp [OracleCircuit.encodeGates]
    | succ i' ih =>
        have hlt : i' < C.gates.length := hi
        rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some,
          OracleCircuit.encodeGates, List.flatMap_append, List.length_append]
        have hg_pure : gateIsPure C.gates[i'] = true := hpure _ (List.getElem_mem hlt)
        have hg_val : C.gates[i'].valid C.varCount i' = true := hwf.2 ⟨i', hlt⟩
        have hg_bd := encodeGate_length_le_pure hg_pure (gateValid_mono hg_val (Nat.le_of_lt hlt))
        have hih := ih (Nat.le_of_lt hi)
        simp only [OracleCircuit.encodeGates, List.flatMap_cons, List.flatMap_nil,
          List.append_nil] at hih ⊢
        calc (List.flatMap OracleCircuit.encodeGate (C.gates.take i')).length +
              (OracleCircuit.encodeGate C.gates[i']).length
            ≤ i' * (5 + 2 * (C.varCount + C.gates.length)) +
                (5 + 2 * (C.varCount + C.gates.length)) := Nat.add_le_add hih hg_bd
          _ = (i' + 1) * (5 + 2 * (C.varCount + C.gates.length)) := by ring
  have htake := hgs C.gates.length le_rfl
  rw [List.take_length] at htake
  have hout := hwf.1
  simp only [OracleCircuit.encode, List.length_append, OracleCircuit.unary, List.length_replicate,
    List.length_singleton]
  omega

private def substPureCircuit (C : OracleCircuit.Circuit) (newVC : Nat)
    (inMap : Nat → OracleCircuit.Gate) : OracleCircuit.Circuit :=
  { varCount := newVC
    gates := C.gates.map (mapShiftGate 0 inMap)
    output := C.output }

private theorem substPureCircuit_wellFormed (C : OracleCircuit.Circuit) (newVC : Nat)
    (inMap : Nat → OracleCircuit.Gate) (hwf : C.WellFormed)
    (hin : ∀ i, i < C.varCount → (inMap i).valid newVC 0 = true)
    (hpure : ∀ i, gateIsPure (inMap i) = true) :
    (substPureCircuit C newVC inMap).WellFormed ∧
      CircuitIsPure (substPureCircuit C newVC inMap) := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simpa [substPureCircuit] using hwf.1
  · intro ⟨idx, hidx⟩
    simp only [substPureCircuit, List.length_map] at hidx
    simp only [substPureCircuit, List.getElem_map]
    simpa only [Nat.zero_add] using mapShiftGate_valid hin (hwf.2 ⟨idx, hidx⟩)
  · intro g hg
    simp only [substPureCircuit, List.mem_map] at hg
    rcases hg with ⟨g0, _, rfl⟩
    exact mapShiftGate_isPure 0 inMap hpure g0

private theorem substPureCircuit_eval (C : OracleCircuit.Circuit) (newVC : Nat)
    (inMap : Nat → OracleCircuit.Gate) (hwf : C.WellFormed) (x z : Word)
    (hmap : ∀ idx, idx < C.varCount →
      (inMap idx).eval emptyOracle x [] = OracleCircuit.lookup z idx)
    (hindep : ∀ idx, idx < C.varCount → ∀ vals : List Bool,
      (inMap idx).eval emptyOracle x vals = (inMap idx).eval emptyOracle x []) :
    evalPure (substPureCircuit C newVC inMap) x = evalPure C z := by
  dsimp only [evalPure, OracleCircuit.evaluate, substPureCircuit]
  have heq := evalGates_mapShiftGate 0 C.varCount x z inMap [] rfl
    (fun idx hidx curVals => by
      simp only [List.nil_append]
      exact (hindep idx hidx curVals).trans (hmap idx hidx))
    C.gates [] (fun j hj => by simpa only [List.length_nil, Nat.zero_add] using hwf.2 ⟨j, hj⟩)
  simpa only [List.nil_append] using congrArg (fun vs => OracleCircuit.lookup vs C.output) heq

private def packCircuits : Nat → List OracleCircuit.Circuit → List OracleCircuit.Gate × List Nat
  | _, [] => ([], [])
  | off, c :: cs =>
      let g0 := c.gates.map (mapShiftGate off .input)
      let res := packCircuits (off + c.gates.length) cs
      (g0 ++ res.1, (off + c.output) :: res.2)

private theorem packCircuits_gates_len :
    ∀ (off : Nat) (cs : List OracleCircuit.Circuit),
      (packCircuits off cs).1.length = (cs.map fun c => c.gates.length).sum
  | _, [] => rfl
  | off, c :: cs => by
      simp only [packCircuits, List.length_append, List.length_map, List.map_cons, List.sum_cons]
      rw [packCircuits_gates_len (off + c.gates.length) cs]

private theorem packCircuits_outs_len :
    ∀ (off : Nat) (cs : List OracleCircuit.Circuit), (packCircuits off cs).2.length = cs.length
  | _, [] => rfl
  | off, _ :: cs => by
      simp only [packCircuits, List.length_cons]
      rw [packCircuits_outs_len _ cs]

private theorem packCircuits_outs_lt :
    ∀ (off : Nat) (cs : List OracleCircuit.Circuit),
      (∀ c ∈ cs, c.WellFormed) →
      ∀ idx (hi : idx < (packCircuits off cs).2.length),
        off ≤ (packCircuits off cs).2[idx] ∧
          (packCircuits off cs).2[idx] < off + (packCircuits off cs).1.length
  | _, [], _, idx, hi => by simp [packCircuits] at hi
  | off, c :: cs, hwf, idx, hi => by
      have hcw := hwf c List.mem_cons_self
      have hcs := fun c' hc' => hwf c' (List.mem_cons_of_mem c hc')
      cases idx with
      | zero =>
          simp only [packCircuits, List.getElem_cons_zero, List.length_append, List.length_map]
          have hout := hcw.1
          omega
      | succ j =>
          simp only [packCircuits, List.length_cons] at hi
          have hj : j < (packCircuits (off + c.gates.length) cs).2.length := Nat.lt_of_succ_lt_succ hi
          have hih := packCircuits_outs_lt (off + c.gates.length) cs hcs j hj
          simp only [packCircuits, List.getElem_cons_succ, List.length_append, List.length_map]
          omega

private theorem packCircuits_valid :
    ∀ (off newVC : Nat) (cs : List OracleCircuit.Circuit),
      (∀ c ∈ cs, c.WellFormed ∧ c.varCount = newVC) →
      ∀ k (hk : k < (packCircuits off cs).1.length),
        (packCircuits off cs).1[k].valid newVC (off + k) = true
  | _, _, [], _, k, hk => by simp [packCircuits] at hk
  | off, newVC, c :: cs, hcs, k, hk => by
      have hc := hcs c List.mem_cons_self
      have hrest := fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
      by_cases hlt : k < c.gates.length
      · have hmap : k < (c.gates.map (mapShiftGate off .input)).length := by simpa using hlt
        simp only [packCircuits, List.getElem_append_left hmap, List.getElem_map]
        exact mapShiftGate_valid (fun i hi => by
          simp only [OracleCircuit.Gate.valid, decide_eq_true_eq]; rw [← hc.2]; exact hi)
          (hc.1.2 ⟨k, hlt⟩)
      · have hk' : k - c.gates.length < (packCircuits (off + c.gates.length) cs).1.length := by
          simp only [packCircuits, List.length_append, List.length_map] at hk; omega
        have hmap : ¬ (k < (c.gates.map (mapShiftGate off .input)).length) := by simpa using hlt
        simp only [packCircuits, List.getElem_append_right (Nat.not_lt.mp hmap), List.length_map]
        have hih := packCircuits_valid (off + c.gates.length) newVC cs hrest (k - c.gates.length) hk'
        have heq : off + c.gates.length + (k - c.gates.length) = off + k := by omega
        rwa [heq] at hih

private theorem packCircuits_pure :
    ∀ (off : Nat) (cs : List OracleCircuit.Circuit)
      (g : OracleCircuit.Gate), g ∈ (packCircuits off cs).1 → gateIsPure g = true
  | _, [], g, hg => by simp [packCircuits] at hg
  | off, c :: cs, g, hg => by
      simp only [packCircuits, List.mem_append, List.mem_map] at hg
      rcases hg with ⟨g0, _, rfl⟩ | hg'
      · exact mapShiftGate_isPure off .input (fun _ => rfl) g0
      · exact packCircuits_pure (off + c.gates.length) cs g hg'

private theorem lookup_append_left {vals tail : List Bool} {i : Nat} (hi : i < vals.length) :
    OracleCircuit.lookup (vals ++ tail) i = OracleCircuit.lookup vals i := by
  simp only [OracleCircuit.lookup, List.getElem?_append_left hi]

private theorem packCircuits_eval :
    ∀ (off : Nat) (cs : List OracleCircuit.Circuit) (x : Word) (prefixVals : List Bool),
      prefixVals.length = off →
      (∀ c ∈ cs, c.WellFormed) →
      let res := packCircuits off cs
      let vals := OracleCircuit.evalGates emptyOracle x res.1 prefixVals
      vals.length = off + res.1.length ∧
      (∀ idx (hi : idx < cs.length),
        OracleCircuit.lookup vals (res.2[idx]'(by rw [packCircuits_outs_len]; exact hi)) =
          evalPure cs[idx] x)
  | off, [], x, prefixVals, hpref, _ => by
      simp only [packCircuits, OracleCircuit.evalGates, List.length_nil, Nat.add_zero]
      refine ⟨hpref, fun idx hi => by simp at hi⟩
  | off, c :: cs, x, prefixVals, hpref, hcs => by
      have hcw := hcs c List.mem_cons_self
      have hrest := fun c' hc' => hcs c' (List.mem_cons_of_mem c hc')
      let g0 := c.gates.map (mapShiftGate off .input)
      let res := packCircuits (off + c.gates.length) cs
      have hev0 : OracleCircuit.evalGates emptyOracle x g0 prefixVals =
          prefixVals ++ OracleCircuit.evalGates emptyOracle x c.gates [] := by
        simpa using evalGates_mapShiftGate off c.varCount x x .input prefixVals hpref
          (fun _ _ _ => rfl) c.gates [] (fun j hj => by simpa using hcw.2 ⟨j, hj⟩)
      let midVals := prefixVals ++ OracleCircuit.evalGates emptyOracle x c.gates []
      have hmid_len : midVals.length = off + c.gates.length := by
        simp [midVals, hpref, evalGates_length]
      have hih := packCircuits_eval (off + c.gates.length) cs x midVals hmid_len hrest
      dsimp only [packCircuits] at hih ⊢
      rw [evalGates_append_prefix, hev0]
      refine ⟨?_, ?_⟩
      · simp only [List.length_append, List.length_map]
        rw [hih.1]
        omega
      · intro idx hi
        cases idx with
        | zero =>
            simp only [List.getElem_cons_zero]
            have hprefix : ∀ (gs : List OracleCircuit.Gate) (init : List Bool) (i : Nat),
                i < init.length →
                OracleCircuit.lookup (OracleCircuit.evalGates emptyOracle x gs init) i =
                  OracleCircuit.lookup init i := by
              intro gs
              induction gs with
              | nil => intro init i _; rfl
              | cons g gs' ihg =>
                  intro init i hi'
                  simp only [OracleCircuit.evalGates]
                  rw [ihg (init ++ [g.eval emptyOracle x init]) i
                    (by simp only [List.length_append, List.length_singleton]; omega)]
                  exact lookup_append_left hi'
            have hlt_mid : off + c.output < midVals.length := by
              rw [hmid_len]; exact Nat.add_lt_add_left hcw.1 off
            rw [hprefix res.1 midVals (off + c.output) hlt_mid]
            dsimp only [midVals, evalPure, OracleCircuit.evaluate, OracleCircuit.lookup]
            rw [List.getElem?_append_right (by omega), hpref,
              show off + c.output - off = c.output by omega]
        | succ j =>
            simp only [List.getElem_cons_succ]
            exact hih.2 j (Nat.lt_of_succ_lt_succ hi)

private def composeCircuits (Cs : List OracleCircuit.Circuit)
    (outer : OracleCircuit.Circuit) (newVC : Nat) : OracleCircuit.Circuit :=
  let res := packCircuits 0 Cs
  let base := res.1.length
  let outerMap : Nat → OracleCircuit.Gate := fun i =>
    match res.2[i]? with
    | some w => .conj w w
    | none => .falsum
  { varCount := newVC
    gates := res.1 ++ outer.gates.map (mapShiftGate base outerMap)
    output := base + outer.output }

private theorem composeCircuits_wellFormed (Cs : List OracleCircuit.Circuit)
    (outer : OracleCircuit.Circuit) (newVC : Nat)
    (hCs : ∀ c ∈ Cs, c.WellFormed ∧ c.varCount = newVC)
    (houter : outer.WellFormed) (hovc : outer.varCount ≤ Cs.length) :
    (composeCircuits Cs outer newVC).WellFormed ∧
      CircuitIsPure (composeCircuits Cs outer newVC) := by
  dsimp only [composeCircuits]
  set res := packCircuits 0 Cs with hres
  set base := res.1.length with hbase
  let outerMap : Nat → OracleCircuit.Gate := fun i =>
    match res.2[i]? with
    | some w => .conj w w
    | none => .falsum
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [List.length_append, List.length_map]
    exact Nat.add_lt_add_left houter.1 base
  · intro ⟨k, hk⟩
    simp only [List.length_append, List.length_map] at hk
    by_cases hlt : k < base
    · simp only [List.getElem_append_left hlt]
      simpa only [Nat.zero_add] using packCircuits_valid 0 newVC Cs hCs k hlt
    · have hk' : k - base < outer.gates.length := by omega
      simp only [List.getElem_append_right (Nat.not_lt.mp hlt), List.getElem_map]
      have hmap_valid : ∀ i, i < outer.varCount → (outerMap i).valid newVC base = true := by
        intro i hi
        have hlen : res.2.length = Cs.length := packCircuits_outs_len 0 Cs
        have hi' : i < res.2.length := lt_of_lt_of_le hi (le_trans hovc (le_of_eq hlen.symm))
        dsimp only [outerMap]
        rw [List.getElem?_eq_getElem hi']
        have hbd : res.2[i] < 0 + base := (packCircuits_outs_lt 0 Cs (fun c hc => (hCs c hc).1) i hi').2
        simp only [OracleCircuit.Gate.valid, decide_eq_true_eq]
        omega
      have hv := mapShiftGate_valid hmap_valid (houter.2 ⟨k - base, hk'⟩)
      rwa [show base + (k - base) = k by omega] at hv
  · intro g hg
    simp only [List.mem_append, List.mem_map] at hg
    rcases hg with hg1 | ⟨g0, _, rfl⟩
    · exact packCircuits_pure 0 Cs g hg1
    · refine mapShiftGate_isPure base outerMap (fun i => ?_) g0
      dsimp only [outerMap]
      cases res.2[i]? <;> rfl

private theorem composeCircuits_eval (Cs : List OracleCircuit.Circuit)
    (outer : OracleCircuit.Circuit) (newVC : Nat) (x : Word)
    (hCs : ∀ c ∈ Cs, c.WellFormed) (houter : outer.WellFormed)
    (hovc : outer.varCount ≤ Cs.length) :
    evalPure (composeCircuits Cs outer newVC) x =
      evalPure outer (Cs.map fun c => evalPure c x) := by
  dsimp only [evalPure, OracleCircuit.evaluate, composeCircuits]
  set res := packCircuits 0 Cs with hres
  set base := res.1.length with hbase
  let outerMap : Nat → OracleCircuit.Gate := fun i =>
    match res.2[i]? with
    | some w => .conj w w
    | none => .falsum
  have hp := packCircuits_eval 0 Cs x [] rfl hCs
  dsimp only at hp
  set midVals := OracleCircuit.evalGates emptyOracle x res.1 []
  have hmid_len : midVals.length = base := by simpa only [Nat.zero_add] using hp.1
  rw [evalGates_append_prefix]
  have hev := evalGates_mapShiftGate base outer.varCount x (Cs.map fun c => evalPure c x)
    outerMap midVals hmid_len (fun idx hidx curVals => ?_)
    outer.gates [] (fun j hj => by simpa using houter.2 ⟨j, hj⟩)
  · simp only [List.append_nil] at hev
    rw [hev]
    dsimp only [OracleCircuit.lookup]
    rw [List.getElem?_append_right (by omega), hmid_len,
      show base + outer.output - base = outer.output by omega]
    rfl
  · have hlen : res.2.length = Cs.length := packCircuits_outs_len 0 Cs
    have hi' : idx < res.2.length := lt_of_lt_of_le hidx (le_trans hovc (le_of_eq hlen.symm))
    have hics : idx < Cs.length := by omega
    have hbd : res.2[idx] < 0 + base := (packCircuits_outs_lt 0 Cs hCs idx hi').2
    have hget : res.2[idx]? = some res.2[idx] := List.getElem?_eq_getElem hi'
    dsimp only [outerMap]
    rw [hget]
    simp only [OracleCircuit.Gate.eval, OracleCircuit.lookup]
    rw [List.getElem?_append_left (by omega)]
    have hlook := hp.2 idx hics
    simp only [OracleCircuit.lookup] at hlook ⊢
    rw [hlook, List.getElem?_eq_getElem (by simp; exact hics), List.getElem_map]
    simp

private theorem composeCircuits_gates_len (Cs : List OracleCircuit.Circuit)
    (outer : OracleCircuit.Circuit) (newVC : Nat) :
    (composeCircuits Cs outer newVC).gates.length =
      (Cs.map fun c => c.gates.length).sum + outer.gates.length := by
  simp [composeCircuits, packCircuits_gates_len]

private def andOuterCircuit : OracleCircuit.Circuit :=
  { varCount := 2, gates := [.input 0, .input 1, .conj 0 1], output := 2 }

private theorem andOuterCircuit_wf : andOuterCircuit.WellFormed := by decide

private theorem andOuterCircuit_eval (a b : Bool) :
    evalPure andOuterCircuit [a, b] = (a && b) := by
  simp [evalPure, OracleCircuit.evaluate, OracleCircuit.evalGates, andOuterCircuit,
    OracleCircuit.Gate.eval, OracleCircuit.lookup]

private def orOuterCircuit : OracleCircuit.Circuit :=
  { varCount := 2
    gates := [.input 0, .input 1, .neg 0, .neg 1, .conj 2 3, .neg 4]
    output := 5 }

private theorem orOuterCircuit_wf : orOuterCircuit.WellFormed := by decide

private theorem orOuterCircuit_eval (a b : Bool) :
    evalPure orOuterCircuit [a, b] = (a || b) := by
  cases a <;> cases b <;>
    simp [evalPure, OracleCircuit.evaluate, OracleCircuit.evalGates, orOuterCircuit,
      OracleCircuit.Gate.eval, OracleCircuit.lookup]

private def falsumCircuit (n : Nat) : OracleCircuit.Circuit :=
  { varCount := n, gates := [.falsum], output := 0 }

private theorem falsumCircuit_wf (n : Nat) :
    (falsumCircuit n).WellFormed ∧ CircuitIsPure (falsumCircuit n) := by
  refine ⟨⟨by simp [falsumCircuit], fun ⟨i, hi⟩ => by
    simp only [falsumCircuit, List.length_singleton] at hi
    have hi0 : i = 0 := by omega
    subst hi0; rfl⟩, fun g hg => by simp [falsumCircuit] at hg; subst hg; rfl⟩

private theorem falsumCircuit_eval (n : Nat) (x : Word) :
    evalPure (falsumCircuit n) x = false := rfl

private theorem sum_circuit_gates_le (cs : List OracleCircuit.Circuit) (B : Nat)
    (hb : ∀ c ∈ cs, c.gates.length ≤ B) : (cs.map fun c => c.gates.length).sum ≤ cs.length * B := by
  induction cs with
  | nil => simp
  | cons c tl ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have ha := hb c List.mem_cons_self
      have htl := ih (fun x hx => hb x (List.mem_cons_of_mem c hx))
      calc c.gates.length + (tl.map fun c => c.gates.length).sum ≤ B + tl.length * B :=
            Nat.add_le_add ha htl
        _ = (tl.length + 1) * B := by ring

private theorem inPPoly_comp_poly_arith (n cf kf cS kS cL kL cB kB gComb : Nat)
    (hgComb : gComb ≤ 1 + (cf * (n + 1) ^ kf + 1) *
      ((cL * (2 * n + cf * (n + 1) ^ kf + 3) ^ kL +
        cf * (n + 1) ^ kf * (cB * (2 * n + cf * (n + 1) ^ kf + 3) ^ kB) +
        cS * (cf * (n + 1) ^ kf + 1) ^ kS + 3) + 6)) :
    (n + 1) + (gComb + 1) + gComb + gComb * (5 + 2 * (n + gComb)) ≤
      (10 * ((cf + 1) * (cL * (cf + 5) ^ kL + cf * cB * (cf + 5) ^ kB +
        cS * (cf + 1) ^ kS + 10 + 6) + 5) ^ 2) *
        (n + 1) ^ (2 * (max kf 1 * (max kL kB + kS + 1) + max kf 1)) := by
  let K1 := max kf 1
  let Km := max kL kB
  let D1 := K1 * (Km + kS + 1)
  let N := n + 1
  have hN1 : 1 ≤ N := Nat.succ_pos n
  have hn_N : n ≤ N := Nat.le_succ n
  have hN_K1 : N ≤ N ^ K1 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right hN1 (le_max_right kf 1)
  have hkf : N ^ kf ≤ N ^ K1 := Nat.pow_le_pow_right hN1 (le_max_left kf 1)
  have h1_K1 : 1 ≤ N ^ K1 := Nat.one_le_pow K1 N hN1
  have hM1 : cf * N ^ kf + 1 ≤ (cf + 1) * N ^ K1 := by
    have hm := Nat.mul_le_mul_left cf hkf
    rw [Nat.add_mul, Nat.one_mul]
    clear * - hm h1_K1; omega
  have hNpair : 2 * n + cf * N ^ kf + 3 ≤ (cf + 5) * N ^ K1 := by
    have hm := Nat.mul_le_mul_left cf hkf
    have h2 : 2 * n + 3 ≤ 5 * N ^ K1 := by clear * - hn_N hN_K1 h1_K1; omega
    have hsp : (cf + 5) * N ^ K1 = cf * N ^ K1 + 5 * N ^ K1 := by ring
    clear * - hm h2 hsp; omega
  have hkLD : (2 * n + cf * N ^ kf + 3) ^ kL ≤ (cf + 5) ^ kL * N ^ (K1 * Km) := by
    have hpow := Nat.pow_le_pow_left hNpair kL
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hpe : N ^ (K1 * kL) ≤ N ^ (K1 * Km) :=
      Nat.pow_le_pow_right hN1 (Nat.mul_le_mul_left K1 (le_max_left kL kB))
    exact le_trans hpow (Nat.mul_le_mul_left _ hpe)
  have hkBD : (2 * n + cf * N ^ kf + 3) ^ kB ≤ (cf + 5) ^ kB * N ^ (K1 * Km) := by
    have hpow := Nat.pow_le_pow_left hNpair kB
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    have hpe : N ^ (K1 * kB) ≤ N ^ (K1 * Km) :=
      Nat.pow_le_pow_right hN1 (Nat.mul_le_mul_left K1 (le_max_right kL kB))
    exact le_trans hpow (Nat.mul_le_mul_left _ hpe)
  have hkSD : (cf * N ^ kf + 1) ^ kS ≤ (cf + 1) ^ kS * N ^ (K1 * kS) := by
    have hpow := Nat.pow_le_pow_left hM1 kS
    rwa [Nat.mul_pow, ← Nat.pow_mul] at hpow
  have h1_D1 : 1 ≤ N ^ D1 := Nat.one_le_pow D1 N hN1
  have hKm_D1 : N ^ (K1 * Km) ≤ N ^ D1 :=
    Nat.pow_le_pow_right hN1 (by dsimp [D1]; exact Nat.mul_le_mul_left K1 (by omega))
  have hK1Km_D1 : N ^ K1 * N ^ (K1 * Km) ≤ N ^ D1 := by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right hN1 (by dsimp [D1]; nlinarith)
  have hkS_D1 : N ^ (K1 * kS) ≤ N ^ D1 :=
    Nat.pow_le_pow_right hN1 (by dsimp [D1]; nlinarith)
  let C_sub := cL * (cf + 5) ^ kL + cf * cB * (cf + 5) ^ kB + cS * (cf + 1) ^ kS + 10
  have hL_bd : cL * (2 * n + cf * N ^ kf + 3) ^ kL ≤ cL * (cf + 5) ^ kL * N ^ D1 := by
    calc cL * _ ≤ cL * ((cf + 5) ^ kL * N ^ (K1 * Km)) := Nat.mul_le_mul_left cL hkLD
      _ = cL * (cf + 5) ^ kL * N ^ (K1 * Km) := by ring
      _ ≤ cL * (cf + 5) ^ kL * N ^ D1 := Nat.mul_le_mul_left _ hKm_D1
  have hB_bd : cf * N ^ kf * (cB * (2 * n + cf * N ^ kf + 3) ^ kB) ≤
      cf * cB * (cf + 5) ^ kB * N ^ D1 := by
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left cf hkf) (Nat.mul_le_mul_left cB hkBD)
    calc cf * N ^ kf * (cB * _) ≤ cf * N ^ K1 * (cB * ((cf + 5) ^ kB * N ^ (K1 * Km))) := h1
      _ = cf * cB * (cf + 5) ^ kB * (N ^ K1 * N ^ (K1 * Km)) := by ring
      _ ≤ cf * cB * (cf + 5) ^ kB * N ^ D1 := Nat.mul_le_mul_left _ hK1Km_D1
  have hS_bd : cS * (cf * N ^ kf + 1) ^ kS ≤ cS * (cf + 1) ^ kS * N ^ D1 := by
    calc cS * _ ≤ cS * ((cf + 1) ^ kS * N ^ (K1 * kS)) := Nat.mul_le_mul_left cS hkSD
      _ = cS * (cf + 1) ^ kS * N ^ (K1 * kS) := by ring
      _ ≤ cS * (cf + 1) ^ kS * N ^ D1 := Nat.mul_le_mul_left _ hkS_D1
  have hsub_bd : (cL * (2 * n + cf * N ^ kf + 3) ^ kL +
        cf * N ^ kf * (cB * (2 * n + cf * N ^ kf + 3) ^ kB) +
        cS * (cf * N ^ kf + 1) ^ kS + 3) + 6 ≤ (C_sub + 6) * N ^ D1 := by
    have h9 : 9 ≤ 10 * N ^ D1 := by clear * - h1_D1; omega
    have hsp : (C_sub + 6) * N ^ D1 = cL * (cf + 5) ^ kL * N ^ D1 +
        cf * cB * (cf + 5) ^ kB * N ^ D1 + cS * (cf + 1) ^ kS * N ^ D1 +
        10 * N ^ D1 + 6 * N ^ D1 := by dsimp [C_sub]; ring
    clear * - hL_bd hB_bd hS_bd h9 h1_D1 hsp; omega
  have hcomb_bd : gComb ≤ ((cf + 1) * (C_sub + 6) + 1) * N ^ (D1 + K1) := by
    change gComb ≤ 1 + (cf * N ^ kf + 1) *
      ((cL * (2 * n + cf * N ^ kf + 3) ^ kL + cf * N ^ kf * (cB * (2 * n + cf * N ^ kf + 3) ^ kB) +
        cS * (cf * N ^ kf + 1) ^ kS + 3) + 6) at hgComb
    have h1_DK : 1 ≤ N ^ (D1 + K1) := Nat.one_le_pow (D1 + K1) N hN1
    have hpow : N ^ K1 * N ^ D1 = N ^ (D1 + K1) := by rw [← Nat.pow_add, Nat.add_comm]
    have hm := Nat.mul_le_mul hM1 hsub_bd
    calc gComb ≤ 1 + (cf * N ^ kf + 1) * _ := hgComb
      _ ≤ 1 * N ^ (D1 + K1) + (cf + 1) * N ^ K1 * ((C_sub + 6) * N ^ D1) := by
          clear * - hm h1_DK; omega
      _ = (cf + 1) * (C_sub + 6) * (N ^ K1 * N ^ D1) + N ^ (D1 + K1) := by ring
      _ = ((cf + 1) * (C_sub + 6) + 1) * N ^ (D1 + K1) := by rw [hpow]; ring
  have h1_DK : 1 ≤ N ^ (D1 + K1) := Nat.one_le_pow (D1 + K1) N hN1
  have hn_DK : n + 2 ≤ 2 * N ^ (D1 + K1) := by
    have hN_DK : N ≤ N ^ (D1 + K1) := Nat.le_trans hN_K1 (Nat.pow_le_pow_right hN1 (by omega))
    clear * - hn_N hN_DK h1_DK; omega
  let A := (cf + 1) * (C_sub + 6) + 5
  have hng : n + gComb + 2 ≤ A * N ^ (D1 + K1) := by
    have hsp : A * N ^ (D1 + K1) = ((cf + 1) * (C_sub + 6) + 1) * N ^ (D1 + K1) + 4 * N ^ (D1 + K1) := by
      dsimp [A]; ring
    clear * - hcomb_bd hn_DK h1_DK hsp; omega
  have hquad : (n + 1) + (gComb + 1) + gComb + gComb * (5 + 2 * (n + gComb)) ≤
      10 * (n + gComb + 2) ^ 2 := by
    have h1 : (n + 1) + (gComb + 1) + gComb + gComb * (5 + 2 * (n + gComb)) ≤
        2 * (n + gComb + 2) + 5 * (n + gComb + 2) + 2 * (n + gComb + 2) * (n + gComb + 2) := by
      have hm1 : gComb * 5 ≤ (n + gComb + 2) * 5 := Nat.mul_le_mul_right 5 (by omega)
      have hm2 : gComb * (2 * (n + gComb)) ≤ (n + gComb + 2) * (2 * (n + gComb + 2)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have he1 : gComb * (5 + 2 * (n + gComb)) = gComb * 5 + gComb * (2 * (n + gComb)) := by ring
      have he2 : 2 * (n + gComb + 2) * (n + gComb + 2) =
          (n + gComb + 2) * (2 * (n + gComb + 2)) := by ring
      clear * - hm1 hm2 he1 he2; omega
    have hsq : n + gComb + 2 ≤ (n + gComb + 2) ^ 2 := by
      calc n + gComb + 2 = (n + gComb + 2) * 1 := (Nat.mul_one _).symm
        _ ≤ (n + gComb + 2) * (n + gComb + 2) := Nat.mul_le_mul_left _ (by omega)
        _ = (n + gComb + 2) ^ 2 := by ring
    have he : 2 * (n + gComb + 2) + 5 * (n + gComb + 2) + 2 * (n + gComb + 2) * (n + gComb + 2) =
        7 * (n + gComb + 2) + 2 * (n + gComb + 2) ^ 2 := by ring
    calc _ ≤ 7 * (n + gComb + 2) + 2 * (n + gComb + 2) ^ 2 := le_trans h1 (le_of_eq he)
      _ ≤ 7 * (n + gComb + 2) ^ 2 + 2 * (n + gComb + 2) ^ 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 7 hsq) _
      _ ≤ 10 * (n + gComb + 2) ^ 2 := by omega
  have hpow2 : (n + gComb + 2) ^ 2 ≤ A ^ 2 * N ^ (2 * (D1 + K1)) := by
    have h := Nat.pow_le_pow_left hng 2
    rwa [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (D1 + K1) 2] at h
  calc (n + 1) + (gComb + 1) + gComb + gComb * (5 + 2 * (n + gComb))
      ≤ 10 * (n + gComb + 2) ^ 2 := hquad
    _ ≤ 10 * (A ^ 2 * N ^ (2 * (D1 + K1))) := Nat.mul_le_mul_left 10 hpow2
    _ = 10 * A ^ 2 * N ^ (2 * (D1 + K1)) := by ring

/-- Non-uniform `InPPoly` languages are closed under precomposition with any `CorePolyTimeFn`:
if `S ∈ P/poly` and `f ∈ CorePolyTimeFn`, then `fun x => S (f x)` belongs to `P/poly`. -/
theorem inPPoly_comp_corePolyTimeFn {S : Word → Bool} {f : Word → Word}
    (hS : InPPoly S) (hf : CorePolyTimeFn f) : InPPoly (fun x => S (f x)) := by
  rcases hS with ⟨cS, kS, hS⟩
  have hf' : CorePolyTimeFn f := hf
  rcases hf with ⟨wf⟩
  let cf := wf.coeff
  let kf := wf.deg
  let L_len : Word → Bool := fun u => isPairWord u &&
    (unaryLenWord (f (fstWord u)) == leadTruesWord (sndWord u))
  let L_bit : Word → Bool := fun u =>
    ((leadTruesWord (sndWord u)).foldl (fun a _ => a.tail) (f (fstWord u))).headD false
  have hLen_core : CorePolyTimeFn (fun u => [L_len u]) := by
    have h1 : CorePolyTimeFn (fun u => [isPairWord u]) :=
      (corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord
    have h2 : CorePolyTimeFn (fun u =>
        [unaryLenWord (f (fstWord u)) == leadTruesWord (sndWord u)]) :=
      core_eq (core_comp core_unaryLenWord (core_comp hf' core_fst))
        (core_comp core_leadTruesWord core_snd)
    exact (core_iteBool h1 h2 (core_const [false])).of_eq fun u => by
      dsimp only [L_len]
      cases isPairWord u <;> simp
  have hBit_core : CorePolyTimeFn (fun u => [L_bit u]) := by
    have hdrop := core_dropByOnes hf'
    exact (core_iteBool (core_isNil_of hdrop) (core_const [false])
      (core_comp core_headBit hdrop)).of_eq fun u => by
      dsimp only [L_bit]
      cases ((leadTruesWord (sndWord u)).foldl (fun a _ => a.tail) (f (fstWord u))) with
      | nil => simp
      | cons b tl => simp
  have hLenP : SATCertificate.InP L_len :=
    (inBM_P_iff_satInP L_len).mp ((inBM_P_iff_corePolyTimeFn_singleton L_len).mpr hLen_core)
  have hBitP : SATCertificate.InP L_bit :=
    (inBM_P_iff_satInP L_bit).mp ((inBM_P_iff_corePolyTimeFn_singleton L_bit).mpr hBit_core)
  obtain ⟨cL, kL, hCL⟩ := inP_implies_inPPoly hLenP
  obtain ⟨cB, kB, hCB⟩ := inP_implies_inPPoly hBitP
  let C_tot := 10 * ((cf + 1) * (cL * (cf + 5) ^ kL + cf * cB * (cf + 5) ^ kB +
    cS * (cf + 1) ^ kS + 10 + 6) + 5) ^ 2
  let K_tot := 2 * (max kf 1 * (max kL kB + kS + 1) + max kf 1)
  refine ⟨C_tot, K_tot, fun n => ?_⟩
  let M := cf * (n + 1) ^ kf
  let N_pair := 2 * n + M + 2
  obtain ⟨CLen, hCLen_sz, hCLen_wf, hCLen_vc, hCLen_ev⟩ := hCL N_pair
  obtain ⟨CBit, hCBit_sz, hCBit_wf, hCBit_vc, hCBit_ev⟩ := hCB N_pair
  let pairVarMap : Nat → Nat → OracleCircuit.Gate := fun j idx =>
    if idx < n then .verum
    else if idx = n then .falsum
    else if idx < 2 * n + 1 then .input (idx - (n + 1))
    else if idx < 2 * n + 1 + j then .verum
    else .falsum
  have hvarMap_spec : ∀ j, j ≤ M → ∀ x : Word, x.length = n →
      ∀ idx, idx < N_pair →
        (pairVarMap j idx).eval emptyOracle x [] =
          OracleCircuit.lookup (pairWord x (List.replicate j true ++ List.replicate (M + 1 - j) false)) idx := by
    intro j hj x hx idx hidx
    have hp_val : pairWord x (List.replicate j true ++ List.replicate (M + 1 - j) false) =
        List.replicate n true ++ [false] ++ x ++
          (List.replicate j true ++ List.replicate (M + 1 - j) false) := by
      simp only [pairWord, SATCertificate.unary, hx, List.append_assoc]
    rw [hp_val]
    dsimp only [pairVarMap, OracleCircuit.lookup]
    by_cases h1 : idx < n
    · simp only [h1, ↓reduceIte, OracleCircuit.Gate.eval]
      have ha : idx < (List.replicate n true).length := by simpa using h1
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_left ha]
      simp [h1]
    · by_cases h2 : idx = n
      · rw [h2]
        have ha : (List.replicate n true).length ≤ n := by simp
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_right ha]
        simp [OracleCircuit.Gate.eval]
      · by_cases h3 : idx < 2 * n + 1
        · simp only [h1, h2, h3, ↓reduceIte, OracleCircuit.Gate.eval]
          have hge : (List.replicate n true ++ [false]).length ≤ idx := by simp; omega
          have hlt : idx - (List.replicate n true ++ [false]).length < x.length := by
            simp [hx]; omega
          rw [List.append_assoc, List.getElem?_append_right hge, List.getElem?_append_left hlt]
          simp [OracleCircuit.lookup]
        · have hge : (List.replicate n true ++ [false] ++ x).length ≤ idx := by simp [hx]; omega
          rw [List.getElem?_append_right hge]
          simp only [List.length_append, List.length_cons, List.length_nil,
            List.length_replicate, hx]
          by_cases h4 : idx < 2 * n + 1 + j
          · simp only [h1, h2, h3, h4, ↓reduceIte, OracleCircuit.Gate.eval]
            have hlt : idx - (n + 1 + n) < (List.replicate j true).length := by simp; omega
            rw [List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt, List.getElem_replicate]
            simp
          · simp only [h1, h2, h3, h4, ↓reduceIte, OracleCircuit.Gate.eval]
            have hge4 : (List.replicate j true).length ≤ idx - (n + 1 + n) := by simp; omega
            have hlt4 : idx - (n + 1 + n) - j < (List.replicate (M + 1 - j) false).length := by
              simp [N_pair] at hidx ⊢; omega
            rw [List.getElem?_append_right hge4, List.length_replicate,
              List.getElem?_eq_getElem hlt4, List.getElem_replicate]
            simp
  have hvarMap_val : ∀ j idx, idx < N_pair → (pairVarMap j idx).valid n 0 = true := by
    intro j idx hidx
    dsimp only [pairVarMap]
    split_ifs with h1 h2 h3 h4 <;>
      first | rfl | (simp only [OracleCircuit.Gate.valid, decide_eq_true_eq]; omega)
  have hvarMap_pure : ∀ j idx, gateIsPure (pairVarMap j idx) = true := by
    intro j idx; dsimp only [pairVarMap]; split_ifs <;> rfl
  let E_circ : Nat → OracleCircuit.Circuit := fun j => substPureCircuit CLen n (pairVarMap j)
  let B_circ : Nat → OracleCircuit.Circuit := fun i => substPureCircuit CBit n (pairVarMap i)
  have hE_wf : ∀ j, (E_circ j).WellFormed ∧ CircuitIsPure (E_circ j) := fun j =>
    substPureCircuit_wellFormed CLen n (pairVarMap j) hCLen_wf
      (fun idx hi => hvarMap_val j idx (by simpa [hCLen_vc] using hi)) (hvarMap_pure j)
  have hB_wf : ∀ i, (B_circ i).WellFormed ∧ CircuitIsPure (B_circ i) := fun i =>
    substPureCircuit_wellFormed CBit n (pairVarMap i) hCBit_wf
      (fun idx hi => hvarMap_val i idx (by simpa [hCBit_vc] using hi)) (hvarMap_pure i)
  have hE_eval : ∀ j, j ≤ M → ∀ x : Word, x.length = n →
      evalPure (E_circ j) x = decide ((f x).length = j) := by
    intro j hj x hx
    let v_j := List.replicate j true ++ List.replicate (M + 1 - j) false
    have hvlen : v_j.length = M + 1 := by simp only [v_j, List.length_append, List.length_replicate]; omega
    have hplen : (pairWord x v_j).length = N_pair := by
      rw [pairWord_length, hx, hvlen]; omega
    have hev := substPureCircuit_eval CLen n (pairVarMap j) hCLen_wf x (pairWord x v_j)
      (fun idx hidx => hvarMap_spec j hj x hx idx (by simpa [hCLen_vc] using hidx))
      (fun idx _ vals => by dsimp only [pairVarMap]; split_ifs <;> rfl)
    rw [hev, hCLen_ev (pairWord x v_j) hplen]
    dsimp only [L_len]
    rw [isPairWord_pairWord, Bool.true_and, fstWord_pairWord, sndWord_pairWord]
    have hM1 : M + 1 - j = (M - j) + 1 := by omega
    have hv_eq : v_j = List.replicate j true ++ false :: List.replicate (M - j) false := by
      dsimp only [v_j]; rw [hM1, Nat.add_comm (M - j) 1, List.replicate_add]; rfl
    rw [hv_eq, leadTruesWord_eq, unaryLenWord_eq]
    cases hb : (List.replicate (f x).length true == List.replicate j true) with
    | true =>
        have hlen := congrArg List.length (beq_iff_eq.mp hb)
        simp only [List.length_replicate] at hlen
        simp [hlen]
    | false =>
        have hne : (f x).length ≠ j := fun h => by rw [h] at hb; simp at hb
        simp [hne]
  have hB_eval : ∀ i, i ≤ M → ∀ x : Word, x.length = n →
      evalPure (B_circ i) x = (f x).getD i false := by
    intro i hi x hx
    let v_i := List.replicate i true ++ List.replicate (M + 1 - i) false
    have hvlen : v_i.length = M + 1 := by simp only [v_i, List.length_append, List.length_replicate]; omega
    have hplen : (pairWord x v_i).length = N_pair := by
      rw [pairWord_length, hx, hvlen]; omega
    have hev := substPureCircuit_eval CBit n (pairVarMap i) hCBit_wf x (pairWord x v_i)
      (fun idx hidx => hvarMap_spec i hi x hx idx (by simpa [hCBit_vc] using hidx))
      (fun idx _ vals => by dsimp only [pairVarMap]; split_ifs <;> rfl)
    rw [hev, hCBit_ev (pairWord x v_i) hplen]
    dsimp only [L_bit]
    rw [fstWord_pairWord, sndWord_pairWord]
    have hM1 : M + 1 - i = (M - i) + 1 := by omega
    have hv_eq : v_i = List.replicate i true ++ false :: List.replicate (M - i) false := by
      dsimp only [v_i]; rw [hM1, Nat.add_comm (M - i) 1, List.replicate_add]; rfl
    rw [hv_eq, leadTruesWord_eq, foldl_tail_replicate]
    clear * - ; induction (f x) generalizing i with
    | nil => cases i <;> rfl
    | cons b tl ih =>
        cases i with
        | zero => rfl
        | succ i' => exact ih i'
  let Sj : Nat → OracleCircuit.Circuit := fun j => Classical.choose (hS j)
  have hSj_spec : ∀ j, (OracleCircuit.encode (Sj j)).length ≤ cS * (j + 1) ^ kS ∧
      ComputesSlice (Sj j) S j := fun j => Classical.choose_spec (hS j)
  let P_slice : Nat → OracleCircuit.Circuit := fun j =>
    let Bs := (List.range j).map B_circ
    let D := composeCircuits Bs (Sj j) n
    composeCircuits [E_circ j, D] andOuterCircuit n
  let comb := (List.range (M + 1)).foldl
    (fun acc j => composeCircuits [acc, P_slice j] orOuterCircuit n) (falsumCircuit n)
  have hP_wf : ∀ j, (P_slice j).WellFormed ∧ CircuitIsPure (P_slice j) ∧ (P_slice j).varCount = n := by
    intro j
    let Bs := (List.range j).map B_circ
    let D := composeCircuits Bs (Sj j) n
    have hBs_wf : ∀ c ∈ Bs, c.WellFormed ∧ c.varCount = n := by
      intro c hc; simp only [Bs, List.mem_map] at hc; rcases hc with ⟨i, _, rfl⟩
      exact ⟨(hB_wf i).1, rfl⟩
    have hD := composeCircuits_wellFormed Bs (Sj j) n hBs_wf (hSj_spec j).2.1
      (by simp [Bs, (hSj_spec j).2.2.1])
    have hPD := composeCircuits_wellFormed [E_circ j, D] andOuterCircuit n
      (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl
        · exact ⟨(hE_wf j).1, rfl⟩
        · exact ⟨hD.1, rfl⟩)
      andOuterCircuit_wf (by simp only [List.length_cons, List.length_nil]; decide)
    exact ⟨hPD.1, hPD.2, rfl⟩
  have hcomb_fold_wf : ∀ (js : List Nat) (acc : OracleCircuit.Circuit),
      acc.WellFormed → CircuitIsPure acc → acc.varCount = n →
      let res := js.foldl (fun a j => composeCircuits [a, P_slice j] orOuterCircuit n) acc
      res.WellFormed ∧ CircuitIsPure res ∧ res.varCount = n := by
    intro js
    induction js with
    | nil => intro acc ha hp hv; exact ⟨ha, hp, hv⟩
    | cons j tl ih =>
        intro acc ha hp hv
        have hstep := composeCircuits_wellFormed [acc, P_slice j] orOuterCircuit n
          (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨ha, hv⟩
            · exact ⟨(hP_wf j).1, (hP_wf j).2.2⟩)
          orOuterCircuit_wf (by simp only [List.length_cons, List.length_nil]; decide)
        exact ih _ hstep.1 hstep.2 rfl
  have hcomb_wf := hcomb_fold_wf (List.range (M + 1)) (falsumCircuit n)
    (falsumCircuit_wf n).1 (falsumCircuit_wf n).2 rfl
  have hP_eval : ∀ j, j ≤ M → ∀ x : Word, x.length = n →
      evalPure (P_slice j) x = (decide ((f x).length = j) && S (f x)) := by
    intro j hj x hx
    let Bs := (List.range j).map B_circ
    let D := composeCircuits Bs (Sj j) n
    have hBs_wf : ∀ c ∈ Bs, c.WellFormed := fun c hc => by
      simp only [Bs, List.mem_map] at hc; rcases hc with ⟨i, _, rfl⟩; exact (hB_wf i).1
    have hD_wf := (composeCircuits_wellFormed Bs (Sj j) n (fun c hc => by
      simp only [Bs, List.mem_map] at hc; rcases hc with ⟨i, _, rfl⟩; exact ⟨(hB_wf i).1, rfl⟩)
      (hSj_spec j).2.1 (by simp [Bs, (hSj_spec j).2.2.1])).1
    dsimp only [P_slice]
    rw [composeCircuits_eval [E_circ j, D] andOuterCircuit n x (fun c hc => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl; exact (hE_wf j).1; exact hD_wf) andOuterCircuit_wf
        (by simp only [List.length_cons, List.length_nil]; decide)]
    simp only [List.map_cons, List.map_nil, andOuterCircuit_eval, hE_eval j hj x hx]
    by_cases hlen : (f x).length = j
    · simp only [hlen, decide_true, Bool.true_and]
      dsimp only [D]
      rw [composeCircuits_eval Bs (Sj j) n x hBs_wf (hSj_spec j).2.1 (by simp [Bs, (hSj_spec j).2.2.1])]
      have hvec : Bs.map (fun c => evalPure c x) = f x := by
        apply List.ext_getElem (by simp [Bs, hlen])
        intro i hi1 hi2
        have hij : i < j := by simpa [Bs] using hi1
        simp only [Bs, List.getElem_map, List.getElem_range]
        rw [hB_eval i (le_trans (Nat.le_of_lt hij) hj) x hx]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2]
      rw [hvec, (hSj_spec j).2.2.2 (f x) hlen]
    · simp [hlen]
  have hcomb_eval : ∀ (js : List Nat) (acc : OracleCircuit.Circuit),
      acc.WellFormed → acc.varCount = n → (∀ j ∈ js, j ≤ M) → ∀ x : Word, x.length = n →
      evalPure (js.foldl (fun a j => composeCircuits [a, P_slice j] orOuterCircuit n) acc) x =
        (evalPure acc x || js.any fun j => evalPure (P_slice j) x) := by
    intro js
    induction js with
    | nil => intro acc _ _ _ _ _; simp
    | cons j tl ih =>
        intro acc ha hvc hjs x hx
        have htlM := fun k hk => hjs k (List.mem_cons_of_mem j hk)
        have hstep_wf : (composeCircuits [acc, P_slice j] orOuterCircuit n).WellFormed :=
          (composeCircuits_wellFormed [acc, P_slice j] orOuterCircuit n (fun c hc => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl; exact ⟨ha, hvc⟩; exact ⟨(hP_wf j).1, (hP_wf j).2.2⟩)
            orOuterCircuit_wf (by simp only [List.length_cons, List.length_nil]; decide)).1
        rw [List.foldl_cons, ih _ hstep_wf rfl htlM x hx]
        rw [composeCircuits_eval [acc, P_slice j] orOuterCircuit n x (fun c hc => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
          rcases hc with rfl | rfl; exact ha; exact (hP_wf j).1) orOuterCircuit_wf
          (by simp only [List.length_cons, List.length_nil]; decide)]
        simp only [List.map_cons, List.map_nil, orOuterCircuit_eval, List.any_cons, Bool.or_assoc]
  refine ⟨comb, ?_, hcomb_wf.1, hcomb_wf.2.2, fun x hx => ?_⟩
  · have hCLg : CLen.gates.length ≤ cL * (N_pair + 1) ^ kL := by
      have h3 := three_mul_gates_length_le_encode CLen
      omega
    have hCBg : CBit.gates.length ≤ cB * (N_pair + 1) ^ kB := by
      have h3 := three_mul_gates_length_le_encode CBit
      omega
    let P_max := cL * (N_pair + 1) ^ kL + M * (cB * (N_pair + 1) ^ kB) + cS * (M + 1) ^ kS + 3
    have hP_len : ∀ j, j ≤ M → (P_slice j).gates.length ≤ P_max := by
      intro j hj
      have hSj_g : (Sj j).gates.length ≤ cS * (M + 1) ^ kS := by
        have h3 := three_mul_gates_length_le_encode (Sj j)
        have hp : (j + 1) ^ kS ≤ (M + 1) ^ kS := Nat.pow_le_pow_left (by omega) kS
        have hsj := le_trans (hSj_spec j).1 (Nat.mul_le_mul_left cS hp)
        omega
      have hBs_len : (((List.range j).map B_circ).map fun c => c.gates.length).sum ≤
          M * (cB * (N_pair + 1) ^ kB) := by
        have hm := sum_circuit_gates_le ((List.range j).map B_circ)
          (cB * (N_pair + 1) ^ kB) (fun c hc => by
            simp only [List.mem_map] at hc; rcases hc with ⟨i, _, rfl⟩
            simpa [B_circ, substPureCircuit] using hCBg)
        simp only [List.length_map, List.length_range] at hm
        exact le_trans hm (Nat.mul_le_mul_right _ hj)
      dsimp only [P_slice]
      rw [composeCircuits_gates_len]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      rw [composeCircuits_gates_len]
      have hEj : (E_circ j).gates.length ≤ cL * (N_pair + 1) ^ kL := by
        simpa [E_circ, substPureCircuit] using hCLg
      have ha3 : andOuterCircuit.gates.length = 3 := rfl
      clear * - hEj hBs_len hSj_g ha3; dsimp [P_max]; omega
    have hfold_len : ∀ (js : List Nat) (acc : OracleCircuit.Circuit), (∀ j ∈ js, j ≤ M) →
        (js.foldl (fun a j => composeCircuits [a, P_slice j] orOuterCircuit n) acc).gates.length ≤
          acc.gates.length + js.length * (P_max + 6) := by
      intro js
      induction js with
      | nil => intro acc _; simp
      | cons j tl ih =>
          intro acc hjs
          rw [List.foldl_cons, List.length_cons]
          have hih := ih (composeCircuits [acc, P_slice j] orOuterCircuit n)
            (fun k hk => hjs k (List.mem_cons_of_mem j hk))
          have hjM := hjs j List.mem_cons_self
          have hstep : (composeCircuits [acc, P_slice j] orOuterCircuit n).gates.length ≤
              acc.gates.length + (P_max + 6) := by
            rw [composeCircuits_gates_len]
            simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
            have ho6 : orOuterCircuit.gates.length = 6 := rfl
            have hpj := hP_len j hjM
            omega
          calc _ ≤ _ := hih
            _ ≤ acc.gates.length + (P_max + 6) + tl.length * (P_max + 6) :=
                Nat.add_le_add_right hstep _
            _ = acc.gates.length + (tl.length + 1) * (P_max + 6) := by ring
    have hgComb := hfold_len (List.range (M + 1)) (falsumCircuit n)
      (fun j hj => by simp only [List.mem_range] at hj; omega)
    simp only [falsumCircuit, List.length_singleton, List.length_range] at hgComb
    have hEnc := encode_pure_length_le hcomb_wf.1 hcomb_wf.2.1
    rw [hcomb_wf.2.2] at hEnc
    have hgComb' : comb.gates.length ≤ 1 + (cf * (n + 1) ^ kf + 1) *
        ((cL * (2 * n + cf * (n + 1) ^ kf + 3) ^ kL +
          cf * (n + 1) ^ kf * (cB * (2 * n + cf * (n + 1) ^ kf + 3) ^ kB) +
          cS * (cf * (n + 1) ^ kf + 1) ^ kS + 3) + 6) := hgComb
    have hAr := inPPoly_comp_poly_arith n cf kf cS kS cL kL cB kB comb.gates.length hgComb'
    exact le_trans hEnc hAr
  · rw [hcomb_eval (List.range (M + 1)) (falsumCircuit n) (falsumCircuit_wf n).1 rfl
      (fun j hj => by simp only [List.mem_range] at hj; omega) x hx, falsumCircuit_eval, Bool.false_or]
    dsimp only
    have hfx_le : (f x).length ≤ M := by simpa [M, cf, kf, hx] using wf.len_le x
    have hmem : (f x).length ∈ List.range (M + 1) := List.mem_range.mpr (by omega)
    cases hSf : S (f x) with
    | true =>
        rw [List.any_eq_true]
        refine ⟨(f x).length, hmem, ?_⟩
        rw [hP_eval (f x).length hfx_le x hx, hSf]; simp
    | false =>
        cases hb : (List.range (M + 1)).any fun j => evalPure (P_slice j) x with
        | false => rfl
        | true =>
            rw [List.any_eq_true] at hb
            rcases hb with ⟨j, hj, hpj⟩
            have hjM : j ≤ M := by simp only [List.mem_range] at hj; omega
            rw [hP_eval j hjM x hx, hSf, Bool.and_false] at hpj
            cases hpj

/-! ## Section 2: Disjoint NP Pairs, Reductions, and Separators -/

/-- A disjoint `NP` pair `(L₀, L₁)`: two `UniversalMachineNKt.InBM_NP` languages (`np₀`, `np₁`)
with no common member (`disjoint`). -/
structure DisjNPPair where
  L₀ : Word → Bool
  L₁ : Word → Bool
  np₀ : UniversalMachineNKt.InBM_NP L₀
  np₁ : UniversalMachineNKt.InBM_NP L₁
  disjoint : ∀ x : Word, L₀ x = true → L₁ x = false

/-- Members of `L₁` are never members of `L₀`. -/
theorem DisjNPPair.disjoint' (P : DisjNPPair) (x : Word) (h : P.L₁ x = true) : P.L₀ x = false := by
  cases h0 : P.L₀ x with
  | false => rfl
  | true => rw [P.disjoint x h0] at h; cases h

/-- Polynomial-time many-one pair reduction `P ≤_m^pp Q`: a single `CorePolyTimeFn` map sending
`P.L₀` into `Q.L₀` and `P.L₁` into `Q.L₁`. -/
def DisjNPReduces (P Q : DisjNPPair) : Prop :=
  ∃ f : Word → Word, CorePolyTimeFn f ∧
    (∀ x : Word, P.L₀ x = true → Q.L₀ (f x) = true) ∧
    (∀ x : Word, P.L₁ x = true → Q.L₁ (f x) = true)

/-- Polynomial-time pair equivalence `P ≡_m^pp Q`. -/
def DisjNPEquiv (P Q : DisjNPPair) : Prop :=
  DisjNPReduces P Q ∧ DisjNPReduces Q P

/-- `≤_m^pp` is reflexive. -/
theorem disjNPReduces_refl (P : DisjNPPair) : DisjNPReduces P P :=
  ⟨fun x => x, core_id, fun _ h => h, fun _ h => h⟩

/-- `≤_m^pp` is transitive. -/
theorem disjNPReduces_trans {P Q R : DisjNPPair} (hPQ : DisjNPReduces P Q)
    (hQR : DisjNPReduces Q R) : DisjNPReduces P R := by
  obtain ⟨f, hf, hf0, hf1⟩ := hPQ
  obtain ⟨g, hg, hg0, hg1⟩ := hQR
  exact ⟨fun x => g (f x), core_comp hg hf, fun x h => hg0 _ (hf0 x h), fun x h => hg1 _ (hf1 x h)⟩

/-- `≡_m^pp` is reflexive. -/
theorem disjNPEquiv_refl (P : DisjNPPair) : DisjNPEquiv P P :=
  ⟨disjNPReduces_refl P, disjNPReduces_refl P⟩

/-- `≡_m^pp` is symmetric. -/
theorem disjNPEquiv_symm {P Q : DisjNPPair} (h : DisjNPEquiv P Q) : DisjNPEquiv Q P :=
  ⟨h.2, h.1⟩

/-- `≡_m^pp` is transitive. -/
theorem disjNPEquiv_trans {P Q R : DisjNPPair} (hPQ : DisjNPEquiv P Q) (hQR : DisjNPEquiv Q R) :
    DisjNPEquiv P R :=
  ⟨disjNPReduces_trans hPQ.1 hQR.1, disjNPReduces_trans hQR.2 hPQ.2⟩

/-- Pair reductions may equivalently be realized by clocked `BinaryMachine` transducers. -/
theorem disjNPReduces_iff_bmPolyTimeFn (P Q : DisjNPPair) :
    DisjNPReduces P Q ↔ ∃ f : Word → Word, BMPolyTimeFn f ∧
      (∀ x : Word, P.L₀ x = true → Q.L₀ (f x) = true) ∧
      (∀ x : Word, P.L₁ x = true → Q.L₁ (f x) = true) :=
  exists_congr fun f => and_congr_left' (corePolyTimeFn_iff_bmPolyTimeFn f)

/-- Pair reductions may equivalently be realized by relocatable `PolyTimeBlockMap` blocks. -/
theorem disjNPReduces_iff_polyTimeBlockMap (P Q : DisjNPPair) :
    DisjNPReduces P Q ↔ ∃ f : Word → Word, PolyTimeBlockMap f ∧
      (∀ x : Word, P.L₀ x = true → Q.L₀ (f x) = true) ∧
      (∀ x : Word, P.L₁ x = true → Q.L₁ (f x) = true) :=
  exists_congr fun f => and_congr_left' (corePolyTimeFn_iff_polyTimeBlockMap f)

/-- `S` separates the pair `P`: it accepts all of `P.L₀` and rejects all of `P.L₁`. -/
def Separates (P : DisjNPPair) (S : Word → Bool) : Prop :=
  (∀ x : Word, P.L₀ x = true → S x = true) ∧ (∀ x : Word, P.L₁ x = true → S x = false)

/-- `P` admits a polynomial-time separator. -/
def IsSeparableInP (P : DisjNPPair) : Prop :=
  ∃ S : Word → Bool, SecondOrderBoundedArith.InBM_P S ∧ Separates P S

/-- `P` admits a non-uniform polynomial-size circuit separator. -/
def IsSeparableInPPoly (P : DisjNPPair) : Prop :=
  ∃ S : Word → Bool, InPPoly S ∧ Separates P S

/-- `P` admits a separator in `NP ∩ coNP`. -/
def IsSeparableInNPcoNP (P : DisjNPPair) : Prop :=
  ∃ S : Word → Bool, UniversalMachineNKt.InBM_NP S ∧ UniversalMachineNKt.InBM_NP (fun x => !S x) ∧
    Separates P S

/-- Separators pull back along pair reductions. -/
theorem separates_comp {P Q : DisjNPPair} {f : Word → Word} {S : Word → Bool}
    (hf0 : ∀ x : Word, P.L₀ x = true → Q.L₀ (f x) = true)
    (hf1 : ∀ x : Word, P.L₁ x = true → Q.L₁ (f x) = true) (hS : Separates Q S) :
    Separates P (fun x => S (f x)) :=
  ⟨fun x h => hS.1 _ (hf0 x h), fun x h => hS.2 _ (hf1 x h)⟩

/-- `P`-separability is closed downward under `≤_m^pp`. -/
theorem isSeparableInP_of_reduces {P Q : DisjNPPair} (hPQ : DisjNPReduces P Q)
    (hQ : IsSeparableInP Q) : IsSeparableInP P := by
  obtain ⟨f, hf, hf0, hf1⟩ := hPQ
  obtain ⟨S, hS, hsep⟩ := hQ
  exact ⟨fun x => S (f x), inBM_P_comp_corePolyTimeFn hS hf, separates_comp hf0 hf1 hsep⟩

/-- `P/poly`-separability is closed downward under `≤_m^pp`. -/
theorem isSeparableInPPoly_of_reduces {P Q : DisjNPPair} (hPQ : DisjNPReduces P Q)
    (hQ : IsSeparableInPPoly Q) : IsSeparableInPPoly P := by
  obtain ⟨f, hf, hf0, hf1⟩ := hPQ
  obtain ⟨S, hS, hsep⟩ := hQ
  exact ⟨fun x => S (f x), inPPoly_comp_corePolyTimeFn hS hf, separates_comp hf0 hf1 hsep⟩

/-- `NP ∩ coNP`-separability is closed downward under `≤_m^pp`. -/
theorem isSeparableInNPcoNP_of_reduces {P Q : DisjNPPair} (hPQ : DisjNPReduces P Q)
    (hQ : IsSeparableInNPcoNP Q) : IsSeparableInNPcoNP P := by
  obtain ⟨f, hf, hf0, hf1⟩ := hPQ
  obtain ⟨S, hS, hSc, hsep⟩ := hQ
  exact ⟨fun x => S (f x), inBM_NP_of_corePolyTimeReduces f hf (fun _ => rfl) hS,
    inBM_NP_of_corePolyTimeReduces (L₂ := fun x => !S x) f hf (fun _ => rfl) hSc,
    separates_comp hf0 hf1 hsep⟩

/-- `P`-separability is invariant under `≡_m^pp`. -/
theorem isSeparableInP_congr {P Q : DisjNPPair} (h : DisjNPEquiv P Q) :
    IsSeparableInP P ↔ IsSeparableInP Q :=
  ⟨isSeparableInP_of_reduces h.2, isSeparableInP_of_reduces h.1⟩

/-- `P/poly`-separability is invariant under `≡_m^pp`. -/
theorem isSeparableInPPoly_congr {P Q : DisjNPPair} (h : DisjNPEquiv P Q) :
    IsSeparableInPPoly P ↔ IsSeparableInPPoly Q :=
  ⟨isSeparableInPPoly_of_reduces h.2, isSeparableInPPoly_of_reduces h.1⟩

/-- `NP ∩ coNP`-separability is invariant under `≡_m^pp`. -/
theorem isSeparableInNPcoNP_congr {P Q : DisjNPPair} (h : DisjNPEquiv P Q) :
    IsSeparableInNPcoNP P ↔ IsSeparableInNPcoNP Q :=
  ⟨isSeparableInNPcoNP_of_reduces h.2, isSeparableInNPcoNP_of_reduces h.1⟩

/-- Polynomial-time separability implies non-uniform separability. -/
theorem isSeparableInPPoly_of_isSeparableInP {P : DisjNPPair} (h : IsSeparableInP P) :
    IsSeparableInPPoly P := by
  obtain ⟨S, hS, hsep⟩ := h
  exact ⟨S, inP_implies_inPPoly ((inBM_P_iff_satInP S).mp hS), hsep⟩

/-- Polynomial-time separability implies `NP ∩ coNP` separability. -/
theorem isSeparableInNPcoNP_of_isSeparableInP {P : DisjNPPair} (h : IsSeparableInP P) :
    IsSeparableInNPcoNP P := by
  obtain ⟨S, hS, hsep⟩ := h
  exact ⟨S, inBM_P_implies_inBM_NP hS, inBM_P_implies_inBM_NP (inBM_P_complement hS), hsep⟩

/-- The first component `P.L₀` itself separates `P`. -/
theorem separates_self (P : DisjNPPair) : Separates P P.L₀ :=
  ⟨fun _ h => h, fun x h => P.disjoint' x h⟩

/-- If `P = NP` then every disjoint `NP` pair is `P`-separable. -/
theorem p_eq_np_implies_all_disjNP_separable
    (hPNP : ∀ L : Word → Bool, UniversalMachineNKt.InBM_NP L → SecondOrderBoundedArith.InBM_P L)
    (P : DisjNPPair) : IsSeparableInP P :=
  ⟨P.L₀, hPNP _ P.np₀, separates_self P⟩

/-- If `SATCertificate.satWord ∈ P` then every `NP` language is in `P`, by the constructive
Cook–Levin reduction `inBM_NP_cookLevin_reduction`. -/
theorem inBM_P_satWord_implies_all_inBM_NP_inBM_P (hsat : SecondOrderBoundedArith.InBM_P SATCertificate.satWord)
    (L : Word → Bool) (hL : UniversalMachineNKt.InBM_NP L) : SecondOrderBoundedArith.InBM_P L := by
  obtain ⟨f, hf, hc⟩ := inBM_NP_cookLevin_reduction hL
  have h := inBM_P_comp_corePolyTimeFn hsat hf
  have hfun : (fun x => SATCertificate.satWord (f x)) = L := funext fun x => (hc x).symm
  rwa [hfun] at h

/-- If `SATCertificate.satWord ∈ P` then every disjoint `NP` pair is `P`-separable. -/
theorem inP_satWord_implies_all_disjNP_separable
    (hsat : SecondOrderBoundedArith.InBM_P SATCertificate.satWord) (P : DisjNPPair) :
    IsSeparableInP P :=
  p_eq_np_implies_all_disjNP_separable (inBM_P_satWord_implies_all_inBM_NP_inBM_P hsat) P

/-- If `NP = coNP` then every disjoint `NP` pair is `NP ∩ coNP`-separable. -/
theorem np_eq_conp_implies_all_disjNP_np_conp_separable
    (hNPcoNP : ∀ L : Word → Bool, UniversalMachineNKt.InBM_NP L →
      UniversalMachineNKt.InBM_NP (fun x => !L x))
    (P : DisjNPPair) : IsSeparableInNPcoNP P :=
  ⟨P.L₀, P.np₀, hNPcoNP _ P.np₀, separates_self P⟩

/-! ### Algebraic Structure of `(DisjNP, ≤_m^pp)` -/

/-- The swapped pair `(L₁, L₀)`. -/
def DisjNPPair.symm (P : DisjNPPair) : DisjNPPair where
  L₀ := P.L₁
  L₁ := P.L₀
  np₀ := P.np₁
  np₁ := P.np₀
  disjoint := P.disjoint'

/-- Swapping twice returns the original components. -/
theorem DisjNPPair.symm_symm_L (P : DisjNPPair) : P.symm.symm.L₀ = P.L₀ ∧ P.symm.symm.L₁ = P.L₁ :=
  ⟨rfl, rfl⟩

/-- Reductions are compatible with swapping. -/
theorem disjNPReduces_symm {P Q : DisjNPPair} (h : DisjNPReduces P Q) :
    DisjNPReduces P.symm Q.symm := by
  obtain ⟨f, hf, hf0, hf1⟩ := h
  exact ⟨f, hf, hf1, hf0⟩

/-- A pair is `P`-separable iff its swap is. -/
theorem isSeparableInP_symm_iff (P : DisjNPPair) : IsSeparableInP P.symm ↔ IsSeparableInP P := by
  constructor
  · rintro ⟨S, hS, h0, h1⟩
    exact ⟨fun x => !S x, inBM_P_complement hS, fun x hx => by simp [h1 x hx],
      fun x hx => by simp [h0 x hx]⟩
  · rintro ⟨S, hS, h0, h1⟩
    exact ⟨fun x => !S x, inBM_P_complement hS, fun x hx => by simp [h1 x hx],
      fun x hx => by simp [h0 x hx]⟩

private theorem inBM_NP_const_false : UniversalMachineNKt.InBM_NP (fun _ : Word => false) :=
  inBM_P_implies_inBM_NP ((inBM_P_iff_corePolyTimeFn_singleton _).mpr (core_const [false]))

/-- The empty disjoint `NP` pair `(∅, ∅)`. -/
def emptyDisjNPPair : DisjNPPair where
  L₀ := fun _ => false
  L₁ := fun _ => false
  np₀ := inBM_NP_const_false
  np₁ := inBM_NP_const_false
  disjoint := fun _ _ => rfl

/-- The empty pair is the least element of `(DisjNP, ≤_m^pp)`. -/
theorem emptyDisjNPPair_reduces (P : DisjNPPair) : DisjNPReduces emptyDisjNPPair P :=
  ⟨fun x => x, core_id, fun _ h => (by cases h), fun _ h => (by cases h)⟩

/-- The empty pair is `P`-separable. -/
theorem emptyDisjNPPair_isSeparableInP : IsSeparableInP emptyDisjNPPair :=
  ⟨fun _ => false, (inBM_P_iff_corePolyTimeFn_singleton _).mpr (core_const [false]),
    fun _ h => (by cases h), fun _ _ => rfl⟩

/-- Tagged disjoint union of two languages: `0y ↦ A y`, `1y ↦ B y`, `[] ↦ false`. -/
def joinLang (A B : Word → Bool) : Word → Bool
  | [] => false
  | false :: y => A y
  | true :: y => B y

private theorem core_headIsTrue : CorePolyTimeFn (fun x : Word => [x.headD false]) :=
  (core_eq core_headBit (core_const [true])).of_eq fun x => by cases x with
    | nil => rfl
    | cons b _ => cases b <;> rfl

private theorem core_tagDispatch {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x : Word => if x.headD false then g x.tail else f x.tail) :=
  core_iteBool core_headIsTrue (core_comp hg core_tailW) (core_comp hf core_tailW)

private theorem satWord_nil : satWord [] = false := rfl

/-- `UniversalMachineNKt.InBM_NP` is closed under tagged disjoint union. -/
theorem inBM_NP_joinLang {A B : Word → Bool} (hA : UniversalMachineNKt.InBM_NP A)
    (hB : UniversalMachineNKt.InBM_NP B) : UniversalMachineNKt.InBM_NP (joinLang A B) := by
  obtain ⟨fA, hfA, hcA⟩ := inBM_NP_cookLevin_reduction hA
  obtain ⟨fB, hfB, hcB⟩ := inBM_NP_cookLevin_reduction hB
  let g : Word → Word := fun x => if x.isEmpty then [] else if x.headD false then fB x.tail else fA x.tail
  have hg : CorePolyTimeFn g := core_iteBool core_isNil (core_const []) (core_tagDispatch hfA hfB)
  refine inBM_NP_of_corePolyTimeReduces g hg (fun x => ?_) inBM_NP_satWord
  cases x with
  | nil => exact satWord_nil.symm
  | cons b y => cases b with
    | false => exact hcA y
    | true => exact hcB y

/-- Join `P ⊕ Q` of two disjoint `NP` pairs via tagged disjoint unions of components. -/
def DisjNPPair.join (P Q : DisjNPPair) : DisjNPPair where
  L₀ := joinLang P.L₀ Q.L₀
  L₁ := joinLang P.L₁ Q.L₁
  np₀ := inBM_NP_joinLang P.np₀ Q.np₀
  np₁ := inBM_NP_joinLang P.np₁ Q.np₁
  disjoint := fun x h => by
    cases x with
    | nil => rfl
    | cons b y => cases b with
      | false => exact P.disjoint y h
      | true => exact Q.disjoint y h

/-- `P ≤_m^pp P ⊕ Q`. -/
theorem disjNP_join_left (P Q : DisjNPPair) : DisjNPReduces P (P.join Q) :=
  ⟨fun x => false :: x, core_consBit false, fun _ h => h, fun _ h => h⟩

/-- `Q ≤_m^pp P ⊕ Q`. -/
theorem disjNP_join_right (P Q : DisjNPPair) : DisjNPReduces Q (P.join Q) :=
  ⟨fun x => true :: x, core_consBit true, fun _ h => h, fun _ h => h⟩

/-- **Least upper bound:** `P ⊕ Q` is the join of `P` and `Q` in `(DisjNP, ≤_m^pp)`. -/
theorem disjNP_join_lub {P Q R : DisjNPPair} (hP : DisjNPReduces P R) (hQ : DisjNPReduces Q R) :
    DisjNPReduces (P.join Q) R := by
  obtain ⟨f, hf, hf0, hf1⟩ := hP
  obtain ⟨g, hg, hg0, hg1⟩ := hQ
  refine ⟨fun x => if x.headD false then g x.tail else f x.tail, core_tagDispatch hf hg, ?_, ?_⟩
  · intro x hx
    cases x with
    | nil => cases hx
    | cons b y => cases b with
      | false => exact hf0 y hx
      | true => exact hg0 y hx
  · intro x hx
    cases x with
    | nil => cases hx
    | cons b y => cases b with
      | false => exact hf1 y hx
      | true => exact hg1 y hx

/-- `P ⊕ Q ≤_m^pp R` iff both `P ≤_m^pp R` and `Q ≤_m^pp R`. -/
theorem disjNP_join_le_iff (P Q R : DisjNPPair) :
    DisjNPReduces (P.join Q) R ↔ DisjNPReduces P R ∧ DisjNPReduces Q R :=
  ⟨fun h => ⟨disjNPReduces_trans (disjNP_join_left P Q) h, disjNPReduces_trans (disjNP_join_right P Q) h⟩,
    fun h => disjNP_join_lub h.1 h.2⟩

/-- `P`-separability of a join is equivalent to `P`-separability of both summands. -/
theorem isSeparableInP_join_iff (P Q : DisjNPPair) :
    IsSeparableInP (P.join Q) ↔ IsSeparableInP P ∧ IsSeparableInP Q := by
  constructor
  · intro h
    exact ⟨isSeparableInP_of_reduces (disjNP_join_left P Q) h,
      isSeparableInP_of_reduces (disjNP_join_right P Q) h⟩
  · rintro ⟨⟨SP, hSP, hP0, hP1⟩, ⟨SQ, hSQ, hQ0, hQ1⟩⟩
    refine ⟨joinLang SP SQ, ?_, ?_, ?_⟩
    · rw [inBM_P_iff_corePolyTimeFn_singleton] at hSP hSQ ⊢
      exact (core_iteBool core_isNil (core_const [false]) (core_tagDispatch hSP hSQ)).of_eq fun x => by
        cases x with
        | nil => rfl
        | cons b y => cases b <;> rfl
    · intro x hx
      cases x with
      | nil => cases hx
      | cons b y => cases b with
        | false => exact hP0 y hx
        | true => exact hQ0 y hx
    · intro x hx
      cases x with
      | nil => rfl
      | cons b y => cases b with
        | false => exact hP1 y hx
        | true => exact hQ1 y hx

end PNP.DisjointNPPairsCore
