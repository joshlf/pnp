import PNP.UniformEPrMANearMaxKannan
import PNP.AlgebrizationBarrier

/-!
# Uniform Clocked `E^{prMA}`, `MA / 1`, Exponential Hierarchy Near-Maximum Bounds, and Algebraic Extensions

This module closes the uniform machine-realizability and specification-fidelity gaps in
`PNP.NearMaxCircuitAndLinearBounds` and establishes four concrete, machine-grounded theorems
with zero unproved compilation fields and zero vacuous complexity predicates:

1. **Unconditional Discharge of `KannanShamirBMRealizable`:**
   - Compiles the full Kannan synthesizer formula (`varTableSlotFormula`, `varTableSynthFormula`),
     quantifier-free matrix (`kannanMatrix`), QBF instance (`kannanQBF`), padded Shamir root
     query (`qbfRootQuery`), and near-maximum query producer `kannanNearMaxQuery` into explicit
     `ValExpComp` expressions, yielding `kannanQuery_otm_compilable_unconditional` over
     `OracleTapeMachine.evalCode` within `c * 2 ^ (k * |x|)` steps.
   - Compiles the `OracleCircuit.parse` + `evalPure` + `shamirSelfCheck` verifier into a
     polynomial-time clocked `BinaryMachine.Program`, proving
     `tvQBF_in_prMA_of_inPPoly_unconditional` and assembling
     `kannanShamirBMRealizable_holds : NearMaxCircuitAndLinearBounds.KannanShamirBMRealizable`.
   - Concludes `easy_pspace_e_prma_near_max_lower_bound_unconditional` with **zero** auxiliary
     realizability hypotheses: `InPPoly tvQBF → InBM_ExpPrMA diagonalHardLang ∧ ∀ c n, NearMaxHardAt`.

2. **Unconditional Clocked `MA / 1` and `E^{prMA} / 1` Superpolynomial Lower Bounds:**
   - Compiles Santhanam's padded-switch verifier `santhanamSwitchVerifier k` into `ValPolyComp`
     and polynomial-time `BinaryMachine.Program` tables for every fixed `k : Nat`, using binary
     coin-offset slicing (`valDropByNat`) and power-of-two unpadding (`valSanthanamUnpadLen`).
   - Proves **unconditionally** (`0` hypotheses):
     `santhanam_inBM_ma_advice1_lower_bound : ∀ k, ∃ L, InBM_MA_Advice1 L ∧ ¬ InFixedPolySize L k`
     and its immediate lifting `santhanam_inBM_expPrMA_advice1_lower_bound` into
     `InBM_ExpPrMA_Advice1`.

3. **Unconditional Clocked Exponential Hierarchy (`Σ₃^E`, `Δ₃^E`, `Σ₂^E`) Lower Bounds:**
   - Defines clocked uniform `BinaryMachine` / `OracleTapeMachine` exponential-hierarchy classes
     `InBM_Sigma2Exp`, `InBM_Sigma3Exp`, and `InBM_Delta3Exp` with explicit `2^{O(n)}` clocks and
     witness lengths.
   - Proves **unconditionally** that `diagonalHardLang` belongs to `InBM_Sigma3Exp` and
     `InBM_Delta3Exp` while defeating all `2^n / (c * n)` `OracleCircuit`s, and that
     `b2NearMaxHardLang` (`firstHardB2Table n (2^n / (8 * n))`) belongs to `InBM_Sigma3Exp` and
     `InBM_Delta3Exp` while defeating all `2^n / (8 * n)` full-basis `B_2` circuits.
   - Proves conditional `InPPoly SATCertificate.satWord → InBM_Sigma2Exp diagonalHardLang` via
     compiled downward self-reduction (`circuitSelfReduce`), and the unconditional win-win
     `∀ k, ∃ L, InBM_Sigma2Exp L ∧ ¬ InFixedPolySize L k`.

4. **Concrete `ZMod p` Multilinear Truth-Table Extension & Non-Tautological `PolyExpPRG` Reconstruction:**
   - Instantiates the constructive `ZMod p` multilinear extension `mleBoolTable` of any `2^n`-bit
     Boolean truth table and proves Boolean-cube agreement, coordinate multilinearity, affine-line
     univariate degree `≤ n`, uniqueness, and the Schwartz–Zippel zero-density bound
     `≤ n * p ^ (n - 1)`.
   - Replaces one-field tautological bootstrapping with a non-tautological hardness-to-PRG
     reconstruction interface (`AvoidDistinguisherReconstruction`), proves by contrapositive that
     `¬ HasB2Size` discharges `PolyExpPRG.fools_avoid`, and composes with Korten's
     `AVOID → NearMax` reduction (`prg_derandomizes_avoid_to_expPrMA`).

**Scope boundary.** Every unconditional claim is proved from `[propext, Quot.sound]` or
`[propext, Quot.sound, Classical.choice]` with zero custom axioms. In Section 4, the algebraic
low-degree extension properties, Schwartz–Zippel bound, contrapositive PRG fooling, and Korten
composition are proved unconditionally; full list-decoding and Nisan–Wigderson hybrid
reconstruction from an arbitrary `AVOID` distinguisher remain explicitly isolated in
`AvoidDistinguisherReconstruction`.
-/

namespace PNP.UniformEPrMANearMaxSynth

open PNP.UniformEPrMANearMaxVM
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxCheck
open PNP.UniformEPrMANearMaxKannan

/-! ## Section 1: Compiling `kannanNearMaxQuery` and Discharging `KannanShamirBMRealizable` -/

section KannanCompile

/-! ### 1A. General Helpers & Synthesized Circuit Slot Formulas in `ValPolyComp` -/

/-- Monotonicity of `BinaryMachine.evaluate` with respect to clock budget. -/
theorem bm_evaluate_mono (p : BinaryMachine.Program) (w : Word) {f₁ f₂ : Nat} {b : Bool}
    (h : BinaryMachine.evaluate p w f₁ = some b) (hle : f₁ ≤ f₂) :
    BinaryMachine.evaluate p w f₂ = some b := by
  obtain ⟨t, ht, cfg, hex, hh⟩ := (BinaryMachine.evaluate_spec p w f₁ b).mp h
  exact (BinaryMachine.evaluate_spec p w f₂ b).mpr ⟨t, Nat.le_trans ht hle, cfg, hex, hh⟩

private theorem valRangeMap_eq_lt {α : Type} (enc : α → Val) (itemFn : Val → Val)
    (g : Nat → α) (lenU ctx : Val)
    (hitem : ∀ i : Nat, i < valSpineLen lenU → itemFn (.cons (natToVal i) ctx) = enc (g i)) :
    valRangeMap itemFn lenU ctx = listToVal enc ((List.range (valSpineLen lenU)).map g) := by
  have hgen : ∀ (u : Val) (idx : Nat) (acc : List α),
      (∀ j, idx ≤ j → j < idx + valSpineLen u → itemFn (.cons (natToVal j) ctx) = enc (g j)) →
      valSnd (valFoldAux
        (fun s =>
          .cons (.cons .nil (valFst (valFst (valSnd s))))
            (.cons (itemFn (.cons (valListLen (valFst (valFst (valSnd s)))) (valSnd (valSnd s))))
              (valSnd (valFst (valSnd s)))))
        u (.cons (unaryVal idx) (listToVal enc acc.reverse)) ctx) =
      listToVal enc (acc ++ (List.range (valSpineLen u)).map (fun k => g (idx + k))).reverse := by
    intro u; induction u with
    | nil => intro idx acc _; simp [valFoldAux, valSnd, valSpineLen]
    | cons x t _ iht =>
        intro idx acc hfn
        have hsp : valSpineLen (Val.cons x t) = 1 + valSpineLen t := rfl
        have hi0 := hfn idx (Nat.le_refl _) (by rw [hsp]; omega)
        change valSnd (valFoldAux _ t (.cons (unaryVal (idx + 1))
          (.cons (itemFn (.cons (valListLen (unaryVal idx)) ctx)) (listToVal enc acc.reverse))) ctx) = _
        rw [valListLen_eq, valSpineLen_unaryVal, hi0]
        have hcons : Val.cons (enc (g idx)) (listToVal enc acc.reverse) =
            listToVal enc (acc ++ [g idx]).reverse := by simp [List.reverse_append, listToVal]
        rw [hcons]
        have h1 := iht (idx + 1) (acc ++ [g idx]) (fun j hj1 hj2 => hfn j (by omega) (by rw [hsp]; omega))
        rw [h1]; congr 2
        rw [hsp, show 1 + valSpineLen t = valSpineLen t + 1 by omega, List.range_succ_eq_map,
          List.map_cons, List.map_map, Nat.add_zero, List.append_assoc, List.singleton_append]
        congr 2; refine List.map_congr_left fun k _ => ?_
        simp only [Function.comp_def]; congr 1; omega
  dsimp only [valRangeMap]
  have h0 := hgen lenU 0 [] (fun j _ hj => hitem j (by simpa using hj))
  have h0' := congrArg valRev h0
  rw [valRev_list, List.nil_append, List.reverse_reverse] at h0'
  simpa only [unaryVal, listToVal, List.reverse_nil, Nat.zero_add] using h0'

private theorem unaryVal_eq_listToVal (n : Nat) :
    unaryVal n = listToVal (fun _ : Unit => Val.nil) (List.replicate n ()) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unaryVal, List.replicate_succ, listToVal, ih]

private theorem valSnd_valSnd_natToVal (S : Nat) :
    valSnd (valSnd (natToVal S)) = natToVal (S / 4) := by
  have h1 : ∀ n, valSnd (natToVal n) = natToVal (n / 2) := fun n => by
    cases n with
    | zero => rw [natToVal_zero]; rfl
    | succ k => rw [natToVal, natBits_pos (Nat.succ_pos k)]; rfl
  rw [h1 S, h1 (S / 2), Nat.div_div_eq_div_mul]

private def slotBaseOf (tcnt t stride : Val) : Val :=
  valNatAdd (.cons tcnt (valNatMul (.cons t stride)))

private theorem slotBaseOf_nat (tcnt t stride : Nat) :
    slotBaseOf (natToVal tcnt) (natToVal t) (natToVal stride) = natToVal (tcnt + t * stride) := by
  dsimp only [slotBaseOf]; rw [valNatMul_nat, valNatAdd_nat]

private theorem vp_slotBaseOf :
    ValPolyComp (fun a => slotBaseOf (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) :=
  vp_map2 vp_valNatAdd vp_fst (vp_map2 vp_valNatMul vp_p2 vp_t2)

private def valSlotVar (V base off : Val) : Val :=
  valFVarSafe V (valNatAdd (.cons base off))

private theorem valSlotVar_nat (V base off : Nat) :
    valSlotVar (natToVal V) (natToVal base) (natToVal off) =
      formulaToVal (SanthanamMA1LowerBound.fVarSafe V (base + off)) := by
  dsimp only [valSlotVar]; rw [valNatAdd_nat, valFVarSafe_nat]

private theorem vp_valSlotVar :
    ValPolyComp (fun a => valSlotVar (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) :=
  vp_map2 vp_valFVarSafe vp_fst (vp_map2 vp_valNatAdd vp_p2 vp_t2)

private def slotGuardItem (p : Val) : Val :=
  let u := valFst p; let ctx := valSnd p
  match valNatLt (.cons u (valFst ctx)) with
  | .nil => valFNeg (valSlotVar (valFst (valSnd ctx)) (valSnd (valSnd ctx)) u)
  | .cons _ _ => valFTrue

private theorem vp_slotGuardItem : ValPolyComp slotGuardItem :=
  vp_ite (vp_map2 vp_valNatLt vp_fst (vp_fstOf vp_snd)) (vp_const valFTrue)
    (vp_comp vp_valFNeg (vp_map3 vp_valSlotVar (vp_fstOf (vp_sndOf vp_snd))
      (vp_sndOf (vp_sndOf vp_snd)) vp_fst))

/-- Build the first 9 structural slot constraints (`cActive` through `cArg2Dep`) for gate slot `t`
of `varTableSlotFormula m S t`. -/
def valSlotStruct (uPack nPack t : Val) : Val :=
  let gmaxU := valFst (valSnd uPack); let w1U := valSnd (valSnd uPack)
  let V := valFst nPack; let r1 := valSnd nPack
  let stride := valFst r1; let r2 := valSnd r1
  let tcnt := valFst r2; let r3 := valSnd r2
  let m := valFst r3; let r4 := valSnd r3
  let gmax := valFst r4; let w1 := valSnd r4
  let base := slotBaseOf tcnt t stride
  let t1 := valNatSucc t
  let baseNext := slotBaseOf tcnt t1 stride
  let act := valFVarSafe V base
  let isOut := valSlotVar V base (natToVal 1)
  let befOut := valSlotVar V base (natToVal 2)
  let k2 := valSlotVar V base (natToVal 5)
  let k3 := valSlotVar V base (natToVal 6)
  let k4 := valSlotVar V base (natToVal 7)
  let arg1Base := valNatAdd (.cons base (natToVal 8))
  let arg2Base := valNatAdd (.cons arg1Base w1)
  let cActive := match valNatLt (.cons t1 gmax) with
    | .nil => valFTrue
    | .cons _ _ => valFImpl (valFVarSafe V baseNext) act
  let cOut := valFImpl isOut act
  let cBeforeOut := match t with
    | .nil => valFIff befOut (valFNeg isOut)
    | .cons _ _ =>
        let prevBase := slotBaseOf tcnt (valNatPred t) stride
        valFIff befOut (valFConj (valSlotVar V prevBase (natToVal 2)) (valFNeg isOut))
  let cKind := valFImpl act (valFExactOneStride V (valNatAdd (.cons base (natToVal 3))) (natToVal 1) (unaryVal 5))
  let cArg1Need := valFImpl (valFConj act (valFDisj k2 (valFDisj k3 k4)))
    (valFExactOneStride V arg1Base (natToVal 1) w1U)
  let cArg1Inp := valFImpl (valFConj act k2)
    (valFAndList (valRangeMap slotGuardItem w1U (.cons m (.cons V arg1Base))))
  let cArg1Dep := valFImpl (valFConj act (valFDisj k3 k4))
    (valFAndList (valRangeMap slotGuardItem w1U (.cons t (.cons V arg1Base))))
  let cArg2Need := valFImpl (valFConj act k4) (valFExactOneStride V arg2Base (natToVal 1) gmaxU)
  let cArg2Dep := valFImpl (valFConj act k4)
    (valFAndList (valRangeMap slotGuardItem gmaxU (.cons t (.cons V arg2Base))))
  .cons cActive (.cons cOut (.cons cBeforeOut (.cons cKind (.cons cArg1Need
    (.cons cArg1Inp (.cons cArg1Dep (.cons cArg2Need (.cons cArg2Dep .nil))))))))

/-- `valSlotStruct` matches the first 9 conjuncts of `SanthanamMA1LowerBound.varTableSlotFormula`. -/
theorem valSlotStruct_eq (m S t : Nat) :
    let Gmax := SanthanamMA1LowerBound.synthGmax S
    let W1 := SanthanamMA1LowerBound.synthW1 m S
    let W2 := SanthanamMA1LowerBound.synthW2 S
    let Tcnt := SanthanamMA1LowerBound.synthTcnt m
    let V := SanthanamMA1LowerBound.synthVarCount m S
    let stride := SanthanamMA1LowerBound.synthStride m S
    let uPack := Val.cons (unaryVal m) (.cons (unaryVal Gmax) (unaryVal W1))
    let nPack := Val.cons (natToVal V) (.cons (natToVal stride)
      (.cons (natToVal Tcnt) (.cons (natToVal m) (.cons (natToVal Gmax) (natToVal W1)))))
    valSlotStruct uPack nPack (natToVal t) =
      listToVal formulaToVal [
        if t + 1 < Gmax then SanthanamMA1LowerBound.fImpl
          (SanthanamMA1LowerBound.svActive m S (t + 1)) (SanthanamMA1LowerBound.svActive m S t)
          else SanthanamMA1LowerBound.fTrue,
        SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svIsOut m S t)
          (SanthanamMA1LowerBound.svActive m S t),
        if t = 0 then SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svBeforeOut m S 0)
            (.neg (SanthanamMA1LowerBound.svIsOut m S 0))
          else SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svBeforeOut m S t)
            (.conj (SanthanamMA1LowerBound.svBeforeOut m S (t - 1))
              (.neg (SanthanamMA1LowerBound.svIsOut m S t))),
        SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svActive m S t)
          (SanthanamMA1LowerBound.fExactOne 5 (SanthanamMA1LowerBound.svKind m S t)),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.fDisj (SanthanamMA1LowerBound.svKind m S t 2)
              (SanthanamMA1LowerBound.fDisj (SanthanamMA1LowerBound.svKind m S t 3)
                (SanthanamMA1LowerBound.svKind m S t 4))))
          (SanthanamMA1LowerBound.fExactOne W1 (SanthanamMA1LowerBound.svArg1 m S t)),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.svKind m S t 2))
          (SanthanamMA1LowerBound.fAndList ((List.range W1).map fun u =>
            if u < m then SanthanamMA1LowerBound.fTrue else .neg (SanthanamMA1LowerBound.svArg1 m S t u))),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.fDisj (SanthanamMA1LowerBound.svKind m S t 3)
              (SanthanamMA1LowerBound.svKind m S t 4)))
          (SanthanamMA1LowerBound.fAndList ((List.range W1).map fun u =>
            if u < t then SanthanamMA1LowerBound.fTrue else .neg (SanthanamMA1LowerBound.svArg1 m S t u))),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.svKind m S t 4))
          (SanthanamMA1LowerBound.fExactOne W2 (SanthanamMA1LowerBound.svArg2 m S t)),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.svKind m S t 4))
          (SanthanamMA1LowerBound.fAndList ((List.range W2).map fun v =>
            if v < t then SanthanamMA1LowerBound.fTrue else .neg (SanthanamMA1LowerBound.svArg2 m S t v)))
      ] := by
  dsimp only [valSlotStruct, valFst, valSnd]
  simp only [slotBaseOf_nat, valNatSucc_nat, valNatAdd_nat, valFVarSafe_nat, valSlotVar_nat]
  have hact : (match valNatLt (.cons (natToVal (t + 1)) (natToVal (SanthanamMA1LowerBound.synthGmax S))) with
      | .nil => valFTrue
      | .cons _ _ => valFImpl (formulaToVal (SanthanamMA1LowerBound.fVarSafe (SanthanamMA1LowerBound.synthVarCount m S)
          (SanthanamMA1LowerBound.synthTcnt m + (t + 1) * SanthanamMA1LowerBound.synthStride m S)))
          (formulaToVal (SanthanamMA1LowerBound.fVarSafe (SanthanamMA1LowerBound.synthVarCount m S)
            (SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S)))) =
      formulaToVal (if t + 1 < SanthanamMA1LowerBound.synthGmax S then
          SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svActive m S (t + 1))
            (SanthanamMA1LowerBound.svActive m S t)
        else SanthanamMA1LowerBound.fTrue) := by
    rw [valNatLt_nat]
    by_cases hlt : t + 1 < SanthanamMA1LowerBound.synthGmax S
    · simp only [hlt, decide_true, ↓reduceIte, boolToVal]; rfl
    · simp only [hlt, decide_false, ↓reduceIte, boolToVal]; rfl
  have hbef : (match natToVal t with
      | .nil => valFIff
          (formulaToVal (SanthanamMA1LowerBound.fVarSafe (SanthanamMA1LowerBound.synthVarCount m S)
            (SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 2)))
          (valFNeg (formulaToVal (SanthanamMA1LowerBound.fVarSafe (SanthanamMA1LowerBound.synthVarCount m S)
            (SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 1))))
      | .cons _ _ => valFIff
          (formulaToVal (SanthanamMA1LowerBound.fVarSafe (SanthanamMA1LowerBound.synthVarCount m S)
            (SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 2)))
          (valFConj (valSlotVar (natToVal (SanthanamMA1LowerBound.synthVarCount m S))
              (slotBaseOf (natToVal (SanthanamMA1LowerBound.synthTcnt m))
                (valNatPred (natToVal t)) (natToVal (SanthanamMA1LowerBound.synthStride m S)))
              (natToVal 2))
            (valFNeg (formulaToVal (SanthanamMA1LowerBound.fVarSafe (SanthanamMA1LowerBound.synthVarCount m S)
              (SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 1)))))) =
      formulaToVal (if t = 0 then SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svBeforeOut m S 0)
          (.neg (SanthanamMA1LowerBound.svIsOut m S 0))
        else SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svBeforeOut m S t)
          (.conj (SanthanamMA1LowerBound.svBeforeOut m S (t - 1))
            (.neg (SanthanamMA1LowerBound.svIsOut m S t)))) := by
    cases t with
    | zero => rw [natToVal_zero]; rfl
    | succ t' =>
        have hcons : ∃ b tl, natToVal (t' + 1) = .cons b tl := by
          rw [natToVal, natBits_pos (Nat.succ_pos t')]; exact ⟨_, _, rfl⟩
        rcases hcons with ⟨b, tl, hct⟩
        rw [hct]; dsimp only; rw [← hct, valNatPred_nat, slotBaseOf_nat, valSlotVar_nat]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]; rfl
  have hex5 : valFExactOneStride (natToVal (SanthanamMA1LowerBound.synthVarCount m S))
      (natToVal (SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 3))
      (natToVal 1) (unaryVal 5) =
      formulaToVal (SanthanamMA1LowerBound.fExactOne 5 (SanthanamMA1LowerBound.svKind m S t)) := by
    rw [valFExactOneStride_eq]; congr 1
  have hexW1 : valFExactOneStride (natToVal (SanthanamMA1LowerBound.synthVarCount m S))
      (natToVal (SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 8))
      (natToVal 1) (unaryVal (SanthanamMA1LowerBound.synthW1 m S)) =
      formulaToVal (SanthanamMA1LowerBound.fExactOne (SanthanamMA1LowerBound.synthW1 m S)
        (SanthanamMA1LowerBound.svArg1 m S t)) := by
    rw [valFExactOneStride_eq]; congr 1; congr 1
    funext i; simp only [SanthanamMA1LowerBound.svArg1, SanthanamMA1LowerBound.synthSlotBase, Nat.mul_one]
  have hexW2 : valFExactOneStride (natToVal (SanthanamMA1LowerBound.synthVarCount m S))
      (natToVal (SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 8 +
        SanthanamMA1LowerBound.synthW1 m S))
      (natToVal 1) (unaryVal (SanthanamMA1LowerBound.synthGmax S)) =
      formulaToVal (SanthanamMA1LowerBound.fExactOne (SanthanamMA1LowerBound.synthW2 S)
        (SanthanamMA1LowerBound.svArg2 m S t)) := by
    rw [valFExactOneStride_eq]; congr 1; congr 1
    funext i; simp only [SanthanamMA1LowerBound.svArg2, SanthanamMA1LowerBound.synthSlotBase, Nat.mul_one]
  have hguard : ∀ (bound lim base0 : Nat),
      valFAndList (valRangeMap slotGuardItem (unaryVal bound)
        (.cons (natToVal lim) (.cons (natToVal (SanthanamMA1LowerBound.synthVarCount m S))
          (natToVal base0)))) =
      formulaToVal (SanthanamMA1LowerBound.fAndList ((List.range bound).map fun u =>
        if u < lim then SanthanamMA1LowerBound.fTrue
        else .neg (SanthanamMA1LowerBound.fVarSafe (SanthanamMA1LowerBound.synthVarCount m S) (base0 + u)))) := by
    intro bound lim base0
    have h1 := valRangeMap_eq formulaToVal slotGuardItem
      (fun u => if u < lim then SanthanamMA1LowerBound.fTrue
        else .neg (SanthanamMA1LowerBound.fVarSafe (SanthanamMA1LowerBound.synthVarCount m S) (base0 + u)))
      (unaryVal bound) (.cons (natToVal lim) (.cons (natToVal (SanthanamMA1LowerBound.synthVarCount m S))
        (natToVal base0)))
      (fun u => by
        dsimp only [slotGuardItem, valFst, valSnd]
        rw [valNatLt_nat, valSlotVar_nat]
        by_cases hlt : u < lim
        · simp only [hlt, decide_true, ↓reduceIte, boolToVal]; rfl
        · simp only [hlt, decide_false, ↓reduceIte, boolToVal]; rfl)
    rw [valSpineLen_unaryVal] at h1; rw [h1, valFAndList_list]
  rw [hact, hbef, hex5, hexW1, hexW2]
  rw [hguard (SanthanamMA1LowerBound.synthW1 m S) m _,
    hguard (SanthanamMA1LowerBound.synthW1 m S) t _,
    hguard (SanthanamMA1LowerBound.synthGmax S) t _]
  have hk2 : SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 5 =
      SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 2 := rfl
  have hk3 : SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 6 =
      SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 3 := rfl
  have hk4 : SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 7 =
      SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 4 := rfl
  rw [hk2, hk3, hk4]; rfl

/-- `valSlotStruct` is `ValPolyComp` on triples `.cons uPack (.cons nPack t)`. -/
theorem vp_valSlotStruct :
    ValPolyComp (fun a => valSlotStruct (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hGmaxU := vp_fstOf (vp_sndOf vp_fst); have hW1U := vp_sndOf (vp_sndOf vp_fst)
  have hV := vp_fstOf vp_p2; have hStr := vp_fstOf (vp_sndOf vp_p2)
  have hTc := vp_fstOf (vp_sndOf (vp_sndOf vp_p2))
  have hM := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2)))
  have hGm := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2))))
  have hW1 := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2))))
  have hT := vp_t2
  have hBase := vp_map3 vp_slotBaseOf hTc hT hStr
  have hT1 := vp_comp vp_valNatSucc hT
  have hAct := vp_map2 vp_valFVarSafe hV hBase
  have hOut := vp_map3 vp_valSlotVar hV hBase (vp_const (natToVal 1))
  have hBef := vp_map3 vp_valSlotVar hV hBase (vp_const (natToVal 2))
  have hK2 := vp_map3 vp_valSlotVar hV hBase (vp_const (natToVal 5))
  have hK3 := vp_map3 vp_valSlotVar hV hBase (vp_const (natToVal 6))
  have hK4 := vp_map3 vp_valSlotVar hV hBase (vp_const (natToVal 7))
  have hA1B := vp_map2 vp_valNatAdd hBase (vp_const (natToVal 8))
  have hA2B := vp_map2 vp_valNatAdd hA1B hW1
  have hc1 := vp_ite (vp_map2 vp_valNatLt hT1 hGm)
    (vp_map2 vp_valFImpl (vp_map2 vp_valFVarSafe hV (vp_map3 vp_slotBaseOf hTc hT1 hStr)) hAct)
    (vp_const valFTrue)
  have hc2 := vp_map2 vp_valFImpl hOut hAct
  have hc3 := vp_ite hT
    (vp_map2 vp_valFIff hBef (vp_map2 vp_valFConj
      (vp_map3 vp_valSlotVar hV (vp_map3 vp_slotBaseOf hTc (vp_comp vp_valNatPred hT) hStr) (vp_const (natToVal 2)))
      (vp_comp vp_valFNeg hOut)))
    (vp_map2 vp_valFIff hBef (vp_comp vp_valFNeg hOut))
  have hc4 := vp_map2 vp_valFImpl hAct
    (vp_map4 vp_valFExactOneStride hV (vp_map2 vp_valNatAdd hBase (vp_const (natToVal 3)))
      (vp_const (natToVal 1)) (vp_const (unaryVal 5)))
  have hc5 := vp_map2 vp_valFImpl
    (vp_map2 vp_valFConj hAct (vp_map2 vp_valFDisj hK2 (vp_map2 vp_valFDisj hK3 hK4)))
    (vp_map4 vp_valFExactOneStride hV hA1B (vp_const (natToVal 1)) hW1U)
  have hc6 := vp_map2 vp_valFImpl (vp_map2 vp_valFConj hAct hK2)
    (vp_comp vp_valFAndList (vp_valRangeMap vp_slotGuardItem hW1U (vp_pair hM (vp_pair hV hA1B))))
  have hc7 := vp_map2 vp_valFImpl (vp_map2 vp_valFConj hAct (vp_map2 vp_valFDisj hK3 hK4))
    (vp_comp vp_valFAndList (vp_valRangeMap vp_slotGuardItem hW1U (vp_pair hT (vp_pair hV hA1B))))
  have hc8 := vp_map2 vp_valFImpl (vp_map2 vp_valFConj hAct hK4)
    (vp_map4 vp_valFExactOneStride hV hA2B (vp_const (natToVal 1)) hGmaxU)
  have hc9 := vp_map2 vp_valFImpl (vp_map2 vp_valFConj hAct hK4)
    (vp_comp vp_valFAndList (vp_valRangeMap vp_slotGuardItem hGmaxU (vp_pair hT (vp_pair hV hA2B))))
  exact valPolyComp_congr (fun _ => rfl) (vp_pair hc1 (vp_pair hc2 (vp_pair hc3 (vp_pair hc4
    (vp_pair hc5 (vp_pair hc6 (vp_pair hc7 (vp_pair hc8 (vp_pair hc9 (vp_const .nil))))))))))

private def slotEvalE4Item (q : Val) : Val :=
  let u := valFst q; let c := valSnd q
  let bit := valListGetDN (valFst c) (valNatSub (.cons (valFst (valSnd c)) (valNatSucc u))) .nil
  let sv := valSnd (valSnd (valSnd (valSnd c)))
  let rhs := match bit with
    | .nil => valFNeg sv
    | .cons _ _ => sv
  valFImpl (valSlotVar (valFst (valSnd (valSnd c))) (valFst (valSnd (valSnd (valSnd c)))) u) rhs

private theorem vp_slotEvalE4Item : ValPolyComp slotEvalE4Item := by
  have hbit := vp_map3 vp_valListGetDN (vp_fstOf vp_snd)
    (vp_map2 vp_valNatSub (vp_fstOf (vp_sndOf vp_snd)) (vp_comp vp_valNatSucc vp_fst)) (vp_const .nil)
  have hsv := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))
  have harg := vp_map3 vp_valSlotVar (vp_fstOf (vp_sndOf (vp_sndOf vp_snd)))
    (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))) vp_fst
  have hres := vp_map2 vp_valFImpl harg (vp_ite hbit hsv (vp_comp vp_valFNeg hsv))
  exact valPolyComp_congr (fun _ => rfl) hres

private def slotEvalDepItem (negate : Bool) (q : Val) : Val :=
  let u := valFst q; let c := valSnd q
  let vv := valFst c; let r1 := valSnd c
  let tc0 := valFst r1; let r2 := valSnd r1
  let str0 := valFst r2; let r3 := valSnd r2
  let vo0 := valFst r3; let r4 := valSnd r3
  let ix0 := valFst r4; let r5 := valSnd r4
  let ab0 := valFst r5; let target := valSnd r5
  let svU := valSlotVar vv (valNatAdd (.cons (slotBaseOf tc0 u str0) vo0)) ix0
  valFImpl (valSlotVar vv ab0 u) (valFIff target (if negate then valFNeg svU else svU))

private theorem vp_slotEvalDepItem (negate : Bool) : ValPolyComp (slotEvalDepItem negate) := by
  have hvv := vp_fstOf vp_snd
  have htc := vp_fstOf (vp_sndOf vp_snd)
  have hstr := vp_fstOf (vp_sndOf (vp_sndOf vp_snd))
  have hvo := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))
  have hix := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))))
  have hab := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))))
  have htgt := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))))
  have hsvU := vp_map3 vp_valSlotVar hvv (vp_map2 vp_valNatAdd (vp_map3 vp_slotBaseOf htc vp_fst hstr) hvo) hix
  cases negate with
  | true =>
      have hres := vp_map2 vp_valFImpl (vp_map3 vp_valSlotVar hvv hab vp_fst)
        (vp_map2 vp_valFIff htgt (vp_comp vp_valFNeg hsvU))
      exact valPolyComp_congr (fun _ => rfl) hres
  | false =>
      have hres := vp_map2 vp_valFImpl (vp_map3 vp_valSlotVar hvv hab vp_fst)
        (vp_map2 vp_valFIff htgt hsvU)
      exact valPolyComp_congr (fun _ => rfl) hres

private def slotEvalOuterItem (p : Val) : Val :=
  let idx := valFst p; let cc := valSnd p
  let u1 := valFst cc; let u2 := valFst (valSnd cc); let u3 := valSnd (valSnd cc)
  let mmU := valFst u1; let r1 := valSnd u1
  let ttU := valFst r1; let r2 := valSnd r1
  let VV := valFst r2; let r3 := valSnd r2
  let str := valFst r3; let r4 := valSnd r3
  let tc := valFst r4; let r5 := valSnd r4
  let mm := valFst r5; let vOff := valSnd r5
  let io := valFst u2; let s1 := valSnd u2
  let f0 := valFst s1; let s2 := valSnd s1
  let f1 := valFst s2; let s3 := valSnd s2
  let f2 := valFst s3; let s4 := valSnd s3
  let f3 := valFst s4; let f4 := valSnd s4
  let a1B := valFst u3; let d1 := valSnd u3
  let a2B := valFst d1; let d2 := valSnd d1
  let vB := valFst d2; let d3 := valSnd d2
  let o1B := valFst d3; let o2B := valSnd d3
  let sv := valSlotVar VV vB idx
  let sw1 := valSlotVar VV o1B idx
  let sw2 := valSlotVar VV o2B idx
  let stbl := valFVarSafe VV idx
  let e1 := valFImpl io (valFIff sv stbl)
  let e2 := valFImpl f0 (valFNeg sv)
  let e3 := valFImpl f1 sv
  let e4 := valFImpl f2 (valFAndList (valRangeMap slotEvalE4Item mmU
    (.cons idx (.cons mm (.cons VV (.cons a1B sv))))))
  let e5 := valFImpl f3 (valFAndList (valRangeMap (slotEvalDepItem true) ttU
    (.cons VV (.cons tc (.cons str (.cons vOff (.cons idx (.cons a1B sv))))))))
  let e6 := valFAndList (valRangeMap (slotEvalDepItem false) ttU
    (.cons VV (.cons tc (.cons str (.cons vOff (.cons idx (.cons a1B sw1)))))))
  let e7 := valFAndList (valRangeMap (slotEvalDepItem false) ttU
    (.cons VV (.cons tc (.cons str (.cons vOff (.cons idx (.cons a2B sw2)))))))
  let e8 := valFImpl f4 (valFIff sv (valFConj sw1 sw2))
  valFAndList (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.cons e7 (.cons e8 .nil))))))))

private theorem vp_slotEvalOuterItem : ValPolyComp slotEvalOuterItem := by
  have hu1 := vp_fstOf vp_snd; have hu2 := vp_fstOf (vp_sndOf vp_snd); have hu3 := vp_sndOf (vp_sndOf vp_snd)
  have hmmU := vp_fstOf hu1; have httU := vp_fstOf (vp_sndOf hu1)
  have hVV := vp_fstOf (vp_sndOf (vp_sndOf hu1))
  have hstr := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf hu1)))
  have htc := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hu1))))
  have hmm := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hu1)))))
  have hvOff := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hu1)))))
  have hio := vp_fstOf hu2; have hf0 := vp_fstOf (vp_sndOf hu2)
  have hf1 := vp_fstOf (vp_sndOf (vp_sndOf hu2)); have hf2 := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf hu2)))
  have hf3 := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hu2))))
  have hf4 := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hu2))))
  have ha1B := vp_fstOf hu3; have ha2B := vp_fstOf (vp_sndOf hu3)
  have hvB := vp_fstOf (vp_sndOf (vp_sndOf hu3))
  have ho1B := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf hu3)))
  have ho2B := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hu3)))
  have hsv := vp_map3 vp_valSlotVar hVV hvB vp_fst
  have hsw1 := vp_map3 vp_valSlotVar hVV ho1B vp_fst
  have hsw2 := vp_map3 vp_valSlotVar hVV ho2B vp_fst
  have hstbl := vp_map2 vp_valFVarSafe hVV vp_fst
  have h1 := vp_map2 vp_valFImpl hio (vp_map2 vp_valFIff hsv hstbl)
  have h2 := vp_map2 vp_valFImpl hf0 (vp_comp vp_valFNeg hsv)
  have h3 := vp_map2 vp_valFImpl hf1 hsv
  have h4 := vp_map2 vp_valFImpl hf2 (vp_comp vp_valFAndList
    (vp_valRangeMap vp_slotEvalE4Item hmmU (vp_pair vp_fst (vp_pair hmm (vp_pair hVV (vp_pair ha1B hsv))))))
  have h5 := vp_map2 vp_valFImpl hf3 (vp_comp vp_valFAndList
    (vp_valRangeMap (vp_slotEvalDepItem true) httU
      (vp_pair hVV (vp_pair htc (vp_pair hstr (vp_pair hvOff (vp_pair vp_fst (vp_pair ha1B hsv))))))))
  have h6 := vp_comp vp_valFAndList
    (vp_valRangeMap (vp_slotEvalDepItem false) httU
      (vp_pair hVV (vp_pair htc (vp_pair hstr (vp_pair hvOff (vp_pair vp_fst (vp_pair ha1B hsw1)))))))
  have h7 := vp_comp vp_valFAndList
    (vp_valRangeMap (vp_slotEvalDepItem false) httU
      (vp_pair hVV (vp_pair htc (vp_pair hstr (vp_pair hvOff (vp_pair vp_fst (vp_pair ha2B hsw2)))))))
  have h8 := vp_map2 vp_valFImpl hf4 (vp_map2 vp_valFIff hsv (vp_map2 vp_valFConj hsw1 hsw2))
  have hres := vp_comp vp_valFAndList
    (vp_pair h1 (vp_pair h2 (vp_pair h3 (vp_pair h4
      (vp_pair h5 (vp_pair h6 (vp_pair h7 (vp_pair h8 (vp_const .nil)))))))))
  exact valPolyComp_congr (fun _ => rfl) hres

/-- Build the `cEval` evaluation constraint for gate slot `t` across all `Tcnt = 2 ^ m` inputs. -/
def valSlotEval (mU tcntU gmaxU V stride tcnt m w1 w2 t : Val) : Val :=
  let tU := valUnaryOfNatBounded gmaxU t
  let base := slotBaseOf tcnt t stride
  let act := valFVarSafe V base
  let isOut := valSlotVar V base (natToVal 1)
  let k0 := valSlotVar V base (natToVal 3)
  let k1 := valSlotVar V base (natToVal 4)
  let k2 := valSlotVar V base (natToVal 5)
  let k3 := valSlotVar V base (natToVal 6)
  let k4 := valSlotVar V base (natToVal 7)
  let arg1B := valNatAdd (.cons base (natToVal 8))
  let arg2B := valNatAdd (.cons arg1B w1)
  let valOff := valNatAdd (.cons (valNatAdd (.cons (natToVal 8) w1)) w2)
  let valB := valNatAdd (.cons base valOff)
  let w1B := valNatAdd (.cons valB tcnt)
  let w2B := valNatAdd (.cons w1B tcnt)
  let ctx1 := Val.cons mU (.cons tU (.cons V (.cons stride (.cons tcnt (.cons m valOff)))))
  let ctx2 := Val.cons isOut (.cons (valFConj act k0) (.cons (valFConj act k1)
    (.cons (valFConj act k2) (.cons (valFConj act k3) (valFConj act k4)))))
  let ctx3 := Val.cons arg1B (.cons arg2B (.cons valB (.cons w1B w2B)))
  valFAndList (valRangeMap slotEvalOuterItem tcntU (.cons ctx1 (.cons ctx2 ctx3)))

/-- `valSlotEval` matches the `cEval` conjunct of `SanthanamMA1LowerBound.varTableSlotFormula` for `t ≤ synthGmax S`. -/
theorem valSlotEval_eq (m S t : Nat) (ht : t ≤ SanthanamMA1LowerBound.synthGmax S) :
    let Gmax := SanthanamMA1LowerBound.synthGmax S
    let W1 := SanthanamMA1LowerBound.synthW1 m S
    let W2 := SanthanamMA1LowerBound.synthW2 S
    let Tcnt := SanthanamMA1LowerBound.synthTcnt m
    let V := SanthanamMA1LowerBound.synthVarCount m S
    let stride := SanthanamMA1LowerBound.synthStride m S
    valSlotEval (unaryVal m) (unaryVal Tcnt) (unaryVal Gmax) (natToVal V) (natToVal stride)
        (natToVal Tcnt) (natToVal m) (natToVal W1) (natToVal W2) (natToVal t) =
      formulaToVal (SanthanamMA1LowerBound.fAndList ((List.range Tcnt).map fun idx =>
        let z := (ConstructiveKarpLipton.wordsOfLen m).getD idx []
        SanthanamMA1LowerBound.fAndList [
          SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svIsOut m S t)
            (SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svVal m S t idx)
              (SanthanamMA1LowerBound.svTable m S idx)),
          SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
              (SanthanamMA1LowerBound.svKind m S t 0))
            (.neg (SanthanamMA1LowerBound.svVal m S t idx)),
          SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
              (SanthanamMA1LowerBound.svKind m S t 1))
            (SanthanamMA1LowerBound.svVal m S t idx),
          SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
              (SanthanamMA1LowerBound.svKind m S t 2))
            (SanthanamMA1LowerBound.fAndList ((List.range m).map fun u =>
              SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
                (if OracleCircuit.lookup z u then SanthanamMA1LowerBound.svVal m S t idx
                  else .neg (SanthanamMA1LowerBound.svVal m S t idx)))),
          SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
              (SanthanamMA1LowerBound.svKind m S t 3))
            (SanthanamMA1LowerBound.fAndList ((List.range t).map fun u =>
              SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
                (SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svVal m S t idx)
                  (.neg (SanthanamMA1LowerBound.svVal m S u idx))))),
          SanthanamMA1LowerBound.fAndList ((List.range t).map fun u =>
            SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
              (SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svW1 m S t idx)
                (SanthanamMA1LowerBound.svVal m S u idx))),
          SanthanamMA1LowerBound.fAndList ((List.range t).map fun v =>
            SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg2 m S t v)
              (SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svW2 m S t idx)
                (SanthanamMA1LowerBound.svVal m S v idx))),
          SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
              (SanthanamMA1LowerBound.svKind m S t 4))
            (SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svVal m S t idx)
              (.conj (SanthanamMA1LowerBound.svW1 m S t idx) (SanthanamMA1LowerBound.svW2 m S t idx)))
        ])) := by
  dsimp only [valSlotEval]
  rw [valUnaryOfNatBounded_nat, valSpineLen_unaryVal, Nat.min_eq_left ht,
    slotBaseOf_nat, valFVarSafe_nat, valSlotVar_nat, valSlotVar_nat, valSlotVar_nat,
    valSlotVar_nat, valSlotVar_nat, valSlotVar_nat,
    valNatAdd_nat, valNatAdd_nat, valNatAdd_nat, valNatAdd_nat, valNatAdd_nat, valNatAdd_nat, valNatAdd_nat]
  let V := SanthanamMA1LowerBound.synthVarCount m S
  let stride := SanthanamMA1LowerBound.synthStride m S
  let Tcnt := SanthanamMA1LowerBound.synthTcnt m
  let W1 := SanthanamMA1LowerBound.synthW1 m S
  let W2 := SanthanamMA1LowerBound.synthW2 S
  let valOff := 8 + W1 + W2
  let base := Tcnt + t * stride
  have h1 := valRangeMap_eq_lt formulaToVal slotEvalOuterItem
    (fun idx =>
      let z := (ConstructiveKarpLipton.wordsOfLen m).getD idx []
      SanthanamMA1LowerBound.fAndList [
        SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svIsOut m S t)
          (SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svVal m S t idx)
            (SanthanamMA1LowerBound.svTable m S idx)),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.svKind m S t 0))
          (.neg (SanthanamMA1LowerBound.svVal m S t idx)),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.svKind m S t 1))
          (SanthanamMA1LowerBound.svVal m S t idx),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.svKind m S t 2))
          (SanthanamMA1LowerBound.fAndList ((List.range m).map fun u =>
            SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
              (if OracleCircuit.lookup z u then SanthanamMA1LowerBound.svVal m S t idx
                else .neg (SanthanamMA1LowerBound.svVal m S t idx)))),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.svKind m S t 3))
          (SanthanamMA1LowerBound.fAndList ((List.range t).map fun u =>
            SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
              (SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svVal m S t idx)
                (.neg (SanthanamMA1LowerBound.svVal m S u idx))))),
        SanthanamMA1LowerBound.fAndList ((List.range t).map fun u =>
          SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
            (SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svW1 m S t idx)
              (SanthanamMA1LowerBound.svVal m S u idx))),
        SanthanamMA1LowerBound.fAndList ((List.range t).map fun v =>
          SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg2 m S t v)
            (SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svW2 m S t idx)
              (SanthanamMA1LowerBound.svVal m S v idx))),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.svKind m S t 4))
          (SanthanamMA1LowerBound.fIff (SanthanamMA1LowerBound.svVal m S t idx)
            (.conj (SanthanamMA1LowerBound.svW1 m S t idx) (SanthanamMA1LowerBound.svW2 m S t idx)))
      ])
    (unaryVal Tcnt)
    (.cons (.cons (unaryVal m) (.cons (unaryVal t) (.cons (natToVal V) (.cons (natToVal stride)
        (.cons (natToVal Tcnt) (.cons (natToVal m) (natToVal valOff)))))))
      (.cons (.cons (formulaToVal (SanthanamMA1LowerBound.fVarSafe V (base + 1)))
          (.cons (valFConj (formulaToVal (SanthanamMA1LowerBound.fVarSafe V base))
              (formulaToVal (SanthanamMA1LowerBound.fVarSafe V (base + 3))))
            (.cons (valFConj (formulaToVal (SanthanamMA1LowerBound.fVarSafe V base))
                (formulaToVal (SanthanamMA1LowerBound.fVarSafe V (base + 4))))
              (.cons (valFConj (formulaToVal (SanthanamMA1LowerBound.fVarSafe V base))
                  (formulaToVal (SanthanamMA1LowerBound.fVarSafe V (base + 5))))
                (.cons (valFConj (formulaToVal (SanthanamMA1LowerBound.fVarSafe V base))
                    (formulaToVal (SanthanamMA1LowerBound.fVarSafe V (base + 6))))
                  (valFConj (formulaToVal (SanthanamMA1LowerBound.fVarSafe V base))
                    (formulaToVal (SanthanamMA1LowerBound.fVarSafe V (base + 7)))))))))
        (.cons (natToVal (base + 8)) (.cons (natToVal (base + 8 + W1))
          (.cons (natToVal (base + valOff)) (.cons (natToVal (base + valOff + Tcnt))
            (natToVal (base + valOff + Tcnt + Tcnt))))))))
    (fun idx hidx => by
      rw [valSpineLen_unaryVal] at hidx
      dsimp only [slotEvalOuterItem, valFst, valSnd]
      rw [valSlotVar_nat, valSlotVar_nat, valSlotVar_nat, valFVarSafe_nat]
      have hval_eq : base + valOff + idx =
          SanthanamMA1LowerBound.synthSlotBase m S t + 8 + W1 + W2 + idx := by
        dsimp only [base, valOff, Tcnt, stride, W1, W2, SanthanamMA1LowerBound.synthSlotBase]; omega
      have hw1_eq : base + valOff + Tcnt + idx =
          SanthanamMA1LowerBound.synthSlotBase m S t + 8 + W1 + W2 + Tcnt + idx := by
        dsimp only [base, valOff, Tcnt, stride, W1, W2, SanthanamMA1LowerBound.synthSlotBase]; omega
      have hw2_eq : base + valOff + Tcnt + Tcnt + idx =
          SanthanamMA1LowerBound.synthSlotBase m S t + 8 + W1 + W2 + 2 * Tcnt + idx := by
        dsimp only [base, valOff, Tcnt, stride, W1, W2, SanthanamMA1LowerBound.synthSlotBase]; omega
      have he4 : valRangeMap slotEvalE4Item (unaryVal m)
          (.cons (natToVal idx) (.cons (natToVal m) (.cons (natToVal V) (.cons (natToVal (base + 8))
            (formulaToVal (SanthanamMA1LowerBound.fVarSafe V (base + valOff + idx))))))) =
          listToVal formulaToVal ((List.range m).map fun u =>
            SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
              (if OracleCircuit.lookup ((ConstructiveKarpLipton.wordsOfLen m).getD idx []) u
                then SanthanamMA1LowerBound.svVal m S t idx
                else .neg (SanthanamMA1LowerBound.svVal m S t idx))) := by
        have hr := valRangeMap_eq_lt formulaToVal slotEvalE4Item
          (fun u => SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
            (if OracleCircuit.lookup ((ConstructiveKarpLipton.wordsOfLen m).getD idx []) u
              then SanthanamMA1LowerBound.svVal m S t idx
              else .neg (SanthanamMA1LowerBound.svVal m S t idx)))
          (unaryVal m)
          (.cons (natToVal idx) (.cons (natToVal m) (.cons (natToVal V) (.cons (natToVal (base + 8))
            (formulaToVal (SanthanamMA1LowerBound.fVarSafe V (base + valOff + idx)))))))
          (fun u hu => by
            rw [valSpineLen_unaryVal] at hu
            dsimp only [slotEvalE4Item, valFst, valSnd]
            rw [valNatSucc_nat, valNatSub_nat, valListGetDN_natToVal_testBit, valSlotVar_nat,
              show m - (u + 1) = m - 1 - u by omega, hval_eq,
              wordsOfLen_getD_lookup m idx u hidx, decide_eq_true hu, Bool.true_and]
            cases idx.testBit (m - 1 - u) <;> rfl)
        rwa [valSpineLen_unaryVal] at hr
      have hdep : ∀ (neg : Bool) (abOff : Nat) (tgt : FiniteSearch.Formula V),
          valRangeMap (slotEvalDepItem neg) (unaryVal t)
            (.cons (natToVal V) (.cons (natToVal Tcnt) (.cons (natToVal stride) (.cons (natToVal valOff)
              (.cons (natToVal idx) (.cons (natToVal abOff) (formulaToVal tgt))))))) =
          listToVal formulaToVal ((List.range t).map fun u =>
            SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.fVarSafe V (abOff + u))
              (SanthanamMA1LowerBound.fIff tgt
                (if neg then .neg (SanthanamMA1LowerBound.svVal m S u idx)
                  else SanthanamMA1LowerBound.svVal m S u idx))) := fun neg abOff tgt => by
        have hr := valRangeMap_eq formulaToVal (slotEvalDepItem neg)
          (fun u => SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.fVarSafe V (abOff + u))
            (SanthanamMA1LowerBound.fIff tgt
              (if neg then .neg (SanthanamMA1LowerBound.svVal m S u idx)
                else SanthanamMA1LowerBound.svVal m S u idx)))
          (unaryVal t)
          (.cons (natToVal V) (.cons (natToVal Tcnt) (.cons (natToVal stride) (.cons (natToVal valOff)
            (.cons (natToVal idx) (.cons (natToVal abOff) (formulaToVal tgt)))))))
          (fun u => by
            dsimp only [slotEvalDepItem, valFst, valSnd]
            rw [slotBaseOf_nat, valNatAdd_nat, valSlotVar_nat, valSlotVar_nat]
            have hvu : Tcnt + u * stride + valOff + idx =
                SanthanamMA1LowerBound.synthSlotBase m S u + 8 + W1 + W2 + idx := by
              dsimp only [valOff, Tcnt, stride, W1, W2, SanthanamMA1LowerBound.synthSlotBase]; omega
            rw [hvu]; cases neg <;> rfl)
        rwa [valSpineLen_unaryVal] at hr
      rw [he4, hdep true (base + 8), hdep false (base + 8), hdep false (base + 8 + W1)]
      simp only [valFAndList_list, ↓reduceIte, Bool.false_eq_true]
      have hk0 : base + 3 = SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 0 := rfl
      have hk1 : base + 4 = SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 1 := rfl
      have hk2 : base + 5 = SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 2 := rfl
      have hk3 : base + 6 = SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 3 := rfl
      have hk4 : base + 7 = SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 4 := rfl
      rw [hval_eq, hw1_eq, hw2_eq, hk0, hk1, hk2, hk3, hk4]
      conv_rhs => rw [← valFAndList_list]
      rfl)
  rw [valSpineLen_unaryVal] at h1
  rw [h1, valFAndList_list]

/-- `valSlotEval` is `ValPolyComp` on packed tuples. -/
theorem vp_valSlotEval :
    ValPolyComp (fun a =>
      let uP := valFst a; let nP := valFst (valSnd a); let t := valSnd (valSnd a)
      let mU := valFst uP; let tcntU := valFst (valSnd uP); let gmaxU := valSnd (valSnd uP)
      let V := valFst nP; let r1 := valSnd nP
      let stride := valFst r1; let r2 := valSnd r1
      let tcnt := valFst r2; let r3 := valSnd r2
      let m := valFst r3; let r4 := valSnd r3
      let w1 := valFst r4; let w2 := valSnd r4
      valSlotEval mU tcntU gmaxU V stride tcnt m w1 w2 t) := by
  have hmU := vp_fstOf vp_fst; have htcntU := vp_fstOf (vp_sndOf vp_fst); have hgmaxU := vp_sndOf (vp_sndOf vp_fst)
  have hV := vp_fstOf vp_p2; have hstr := vp_fstOf (vp_sndOf vp_p2)
  have htc := vp_fstOf (vp_sndOf (vp_sndOf vp_p2)); have hm := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2)))
  have hw1 := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2))))
  have hw2 := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2))))
  have ht := vp_t2
  have htU := vp_map2 vp_valUnaryOfNatBounded hgmaxU ht
  have hbase := vp_map3 vp_slotBaseOf htc ht hstr
  have hact := vp_map2 vp_valFVarSafe hV hbase
  have hisOut := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 1))
  have hk0 := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 3))
  have hk1 := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 4))
  have hk2 := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 5))
  have hk3 := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 6))
  have hk4 := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 7))
  have ha1B := vp_map2 vp_valNatAdd hbase (vp_const (natToVal 8))
  have ha2B := vp_map2 vp_valNatAdd ha1B hw1
  have hvOff := vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd (vp_const (natToVal 8)) hw1) hw2
  have hvB := vp_map2 vp_valNatAdd hbase hvOff
  have ho1B := vp_map2 vp_valNatAdd hvB htc
  have ho2B := vp_map2 vp_valNatAdd ho1B htc
  have hctx1 := vp_pair hmU (vp_pair htU (vp_pair hV (vp_pair hstr (vp_pair htc (vp_pair hm hvOff)))))
  have hctx2 := vp_pair hisOut (vp_pair (vp_map2 vp_valFConj hact hk0) (vp_pair (vp_map2 vp_valFConj hact hk1)
    (vp_pair (vp_map2 vp_valFConj hact hk2) (vp_pair (vp_map2 vp_valFConj hact hk3)
      (vp_map2 vp_valFConj hact hk4)))))
  have hctx3 := vp_pair ha1B (vp_pair ha2B (vp_pair hvB (vp_pair ho1B ho2B)))
  exact valPolyComp_congr (fun _ => rfl)
    (vp_comp vp_valFAndList (vp_valRangeMap vp_slotEvalOuterItem htcntU (vp_pair hctx1 (vp_pair hctx2 hctx3))))

private def slotLenArg1Item (c1 c2 : Nat) (p : Val) : Val :=
  let u := valFst p; let c := valSnd p
  let vv := valFst c; let r1 := valSnd c
  let a1 := valFst r1; let r2 := valSnd r1
  let bf := valFst r2; let r3 := valSnd r2
  let d1 := valFst r3; let bu := valSnd r3
  valFImpl (valSlotVar vv a1 u)
    (valFConj (valFImpl bf (valFEqConstRange vv d1 bu (valNatAdd (.cons (natToVal c1) u))))
      (valFImpl (valFNeg bf) (valFEqConstRange vv d1 bu (valNatAdd (.cons (natToVal c2) u)))))

private theorem vp_slotLenArg1Item (c1 c2 : Nat) : ValPolyComp (slotLenArg1Item c1 c2) := by
  have hvv := vp_fstOf vp_snd; have ha1 := vp_fstOf (vp_sndOf vp_snd)
  have hbf := vp_fstOf (vp_sndOf (vp_sndOf vp_snd))
  have hd1 := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))
  have hbu := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))
  have hres := vp_map2 vp_valFImpl (vp_map3 vp_valSlotVar hvv ha1 vp_fst)
    (vp_map2 vp_valFConj
      (vp_map2 vp_valFImpl hbf
        (vp_map4 vp_valFEqConstRange hvv hd1 hbu (vp_map2 vp_valNatAdd (vp_const (natToVal c1)) vp_fst)))
      (vp_map2 vp_valFImpl (vp_comp vp_valFNeg hbf)
        (vp_map4 vp_valFEqConstRange hvv hd1 hbu (vp_map2 vp_valNatAdd (vp_const (natToVal c2)) vp_fst))))
  exact valPolyComp_congr (fun _ => rfl) hres

private def slotLenArg2Item (p : Val) : Val :=
  let v := valFst p; let c := valSnd p
  let vv := valFst c; let r1 := valSnd c
  let a2 := valFst r1; let r2 := valSnd r1
  let d2 := valFst r2; let bu := valSnd r2
  valFImpl (valSlotVar vv a2 v) (valFEqConstRange vv d2 bu v)

private theorem vp_slotLenArg2Item : ValPolyComp slotLenArg2Item := by
  have hres := vp_map2 vp_valFImpl
    (vp_map3 vp_valSlotVar (vp_fstOf vp_snd) (vp_fstOf (vp_sndOf vp_snd)) vp_fst)
    (vp_map4 vp_valFEqConstRange (vp_fstOf vp_snd) (vp_fstOf (vp_sndOf (vp_sndOf vp_snd)))
      (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))) vp_fst)
  exact valPolyComp_congr (fun _ => rfl) hres

/-- Build the `cLen` length-accounting constraint for gate slot `t` of `varTableSlotFormula m S t`. -/
def valSlotLen (w1U w2U bU V stride tcnt m w1 w2 b t : Val) : Val :=
  let base := slotBaseOf tcnt t stride
  let prevBase := slotBaseOf tcnt (valNatPred t) stride
  let act := valFVarSafe V base
  let bef := valSlotVar V base (natToVal 2)
  let k0 := valSlotVar V base (natToVal 3)
  let k1 := valSlotVar V base (natToVal 4)
  let k2 := valSlotVar V base (natToVal 5)
  let k3 := valSlotVar V base (natToVal 6)
  let k4 := valSlotVar V base (natToVal 7)
  let arg1B := valNatAdd (.cons base (natToVal 8))
  let arg2B := valNatAdd (.cons arg1B w1)
  let d1Off := valNatAdd (.cons (valNatAdd (.cons (valNatAdd (.cons (natToVal 8) w1)) w2))
    (valNatMul (.cons (natToVal 3) tcnt)))
  let d1B := valNatAdd (.cons base d1Off)
  let d2B := valNatAdd (.cons d1B b)
  let midB := valNatAdd (.cons d2B b)
  let accB := valNatAdd (.cons midB b)
  let c1B := valNatAdd (.cons accB b)
  let c2B := valNatAdd (.cons c1B b)
  let prevAccB := valNatAdd (.cons prevBase (valNatAdd (.cons d1Off (valNatMul (.cons (natToVal 3) b)))))
  let m3 := valNatAdd (.cons m (natToVal 3))
  let bm1 := valNatPred b
  let l1 := valFImpl (valFNeg act) (valFEqConstRange V d1B bU .nil)
  let l2 := valFImpl (valFConj act (valFDisj k0 k1))
    (valFConj (valFImpl bef (valFEqConstRange V d1B bU (natToVal 5)))
      (valFImpl (valFNeg bef) (valFEqConstRange V d1B bU (natToVal 4))))
  let l3 := valFImpl (valFConj act (valFDisj k2 k3))
    (valFAndList (valRangeMap (slotLenArg1Item 6 5) w1U (.cons V (.cons arg1B (.cons bef (.cons d1B bU))))))
  let l4 := valFImpl (valFConj act k4)
    (valFAndList (valRangeMap (slotLenArg1Item 7 6) w1U (.cons V (.cons arg1B (.cons bef (.cons d1B bU))))))
  let l5 := valFImpl (valFDisj (valFNeg act) (valFNeg k4)) (valFEqConstRange V d2B bU .nil)
  let l6 := valFImpl (valFConj act k4)
    (valFAndList (valRangeMap slotLenArg2Item w2U (.cons V (.cons arg2B (.cons d2B bU)))))
  let l7 := valFRippleAdd V m3 t prevAccB d1B c1B midB bU
  let l8 := valFNeg (valSlotVar V c1B bm1)
  let l9 := valFRippleAdd V .nil (natToVal 1) midB d2B c2B accB bU
  let l10 := valFNeg (valSlotVar V c2B bm1)
  valFAndList (.cons l1 (.cons l2 (.cons l3 (.cons l4 (.cons l5
    (.cons l6 (.cons l7 (.cons l8 (.cons l9 (.cons l10 .nil))))))))))

/-- `valSlotLen` matches the `cLen` conjunct of `SanthanamMA1LowerBound.varTableSlotFormula`. -/
theorem valSlotLen_eq (m S t : Nat) (bU : Val) (hbU : valSpineLen bU = SanthanamMA1LowerBound.synthB S) :
    let W1 := SanthanamMA1LowerBound.synthW1 m S
    let W2 := SanthanamMA1LowerBound.synthW2 S
    let Tcnt := SanthanamMA1LowerBound.synthTcnt m
    let B := SanthanamMA1LowerBound.synthB S
    let V := SanthanamMA1LowerBound.synthVarCount m S
    let stride := SanthanamMA1LowerBound.synthStride m S
    valSlotLen (unaryVal W1) (unaryVal W2) bU (natToVal V) (natToVal stride) (natToVal Tcnt)
        (natToVal m) (natToVal W1) (natToVal W2) (natToVal B) (natToVal t) =
      formulaToVal (SanthanamMA1LowerBound.fAndList [
        SanthanamMA1LowerBound.fImpl (.neg (SanthanamMA1LowerBound.svActive m S t))
          (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta1 m S t) 0),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.fDisj (SanthanamMA1LowerBound.svKind m S t 0)
              (SanthanamMA1LowerBound.svKind m S t 1)))
          (.conj (SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svBeforeOut m S t)
              (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta1 m S t) 5))
            (SanthanamMA1LowerBound.fImpl (.neg (SanthanamMA1LowerBound.svBeforeOut m S t))
              (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta1 m S t) 4))),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.fDisj (SanthanamMA1LowerBound.svKind m S t 2)
              (SanthanamMA1LowerBound.svKind m S t 3)))
          (SanthanamMA1LowerBound.fAndList ((List.range W1).map fun u =>
            SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
              (.conj (SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svBeforeOut m S t)
                  (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta1 m S t) (6 + u)))
                (SanthanamMA1LowerBound.fImpl (.neg (SanthanamMA1LowerBound.svBeforeOut m S t))
                  (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta1 m S t) (5 + u)))))),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.svKind m S t 4))
          (SanthanamMA1LowerBound.fAndList ((List.range W1).map fun u =>
            SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
              (.conj (SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svBeforeOut m S t)
                  (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta1 m S t) (7 + u)))
                (SanthanamMA1LowerBound.fImpl (.neg (SanthanamMA1LowerBound.svBeforeOut m S t))
                  (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta1 m S t) (6 + u)))))),
        SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.fDisj (.neg (SanthanamMA1LowerBound.svActive m S t))
            (.neg (SanthanamMA1LowerBound.svKind m S t 4)))
          (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta2 m S t) 0),
        SanthanamMA1LowerBound.fImpl (.conj (SanthanamMA1LowerBound.svActive m S t)
            (SanthanamMA1LowerBound.svKind m S t 4))
          (SanthanamMA1LowerBound.fAndList ((List.range W2).map fun v =>
            SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg2 m S t v)
              (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta2 m S t) v))),
        SanthanamMA1LowerBound.fRippleAdd B (SanthanamMA1LowerBound.svPrevAcc m S t)
          (SanthanamMA1LowerBound.svDelta1 m S t) (SanthanamMA1LowerBound.svCarry1 m S t)
          (SanthanamMA1LowerBound.svMidAcc m S t),
        .neg (SanthanamMA1LowerBound.svCarry1 m S t (B - 1)),
        SanthanamMA1LowerBound.fRippleAdd B (SanthanamMA1LowerBound.svMidAcc m S t)
          (SanthanamMA1LowerBound.svDelta2 m S t) (SanthanamMA1LowerBound.svCarry2 m S t)
          (SanthanamMA1LowerBound.svAcc m S t),
        .neg (SanthanamMA1LowerBound.svCarry2 m S t (B - 1))
      ]) := by
  dsimp only [valSlotLen]
  simp only [slotBaseOf_nat, valNatPred_nat, valFVarSafe_nat, valSlotVar_nat, valNatMul_nat, valNatAdd_nat]
  rw [show (Val.nil : Val) = natToVal 0 from natToVal_zero.symm,
    valFEqConstRange_eq _ _ _ _ bU hbU, valFEqConstRange_eq _ _ _ _ bU hbU,
    valFEqConstRange_eq _ _ _ _ bU hbU, valFEqConstRange_eq _ _ _ _ bU hbU,
    valFRippleAdd_eq _ _ _ _ _ _ _ _ bU hbU, valFRippleAdd_eq _ _ _ _ _ _ _ _ bU hbU]
  let W1 := SanthanamMA1LowerBound.synthW1 m S
  let W2 := SanthanamMA1LowerBound.synthW2 S
  let Tcnt := SanthanamMA1LowerBound.synthTcnt m
  let B := SanthanamMA1LowerBound.synthB S
  let V := SanthanamMA1LowerBound.synthVarCount m S
  let stride := SanthanamMA1LowerBound.synthStride m S
  let base := Tcnt + t * stride
  let d1Off := 8 + W1 + W2 + 3 * Tcnt
  have hd1 : base + d1Off = SanthanamMA1LowerBound.synthSlotBase m S t + 8 + W1 + W2 + 3 * Tcnt := by
    dsimp only [base, d1Off, Tcnt, stride, SanthanamMA1LowerBound.synthSlotBase]; omega
  have hd2 : base + d1Off + B = SanthanamMA1LowerBound.synthSlotBase m S t + 8 + W1 + W2 + 3 * Tcnt + B := by omega
  have hmid : base + d1Off + B + B =
      SanthanamMA1LowerBound.synthSlotBase m S t + 8 + W1 + W2 + 3 * Tcnt + 2 * B := by omega
  have hacc : base + d1Off + B + B + B =
      SanthanamMA1LowerBound.synthSlotBase m S t + 8 + W1 + W2 + 3 * Tcnt + 3 * B := by omega
  have hc1 : base + d1Off + B + B + B + B =
      SanthanamMA1LowerBound.synthSlotBase m S t + 8 + W1 + W2 + 3 * Tcnt + 4 * B := by omega
  have hc2 : base + d1Off + B + B + B + B + B =
      SanthanamMA1LowerBound.synthSlotBase m S t + 8 + W1 + W2 + 3 * Tcnt + 5 * B := by omega
  have hpacc : Tcnt + (t - 1) * stride + (d1Off + 3 * B) =
      SanthanamMA1LowerBound.synthSlotBase m S (t - 1) + 8 + W1 + W2 + 3 * Tcnt + 3 * B := by
    dsimp only [d1Off, Tcnt, stride, SanthanamMA1LowerBound.synthSlotBase]; omega
  have hr34 : ∀ c1 c2 : Nat,
      valRangeMap (slotLenArg1Item c1 c2) (unaryVal W1) (.cons (natToVal V) (.cons (natToVal (base + 8))
        (.cons (formulaToVal (SanthanamMA1LowerBound.fVarSafe V (base + 2)))
          (.cons (natToVal (base + d1Off)) bU)))) =
      listToVal formulaToVal ((List.range W1).map fun u =>
        SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
          (.conj (SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svBeforeOut m S t)
              (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta1 m S t) (c1 + u)))
            (SanthanamMA1LowerBound.fImpl (.neg (SanthanamMA1LowerBound.svBeforeOut m S t))
              (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta1 m S t) (c2 + u))))) := by
    intro c1 c2
    have h := valRangeMap_eq formulaToVal (slotLenArg1Item c1 c2)
      (fun u => SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg1 m S t u)
        (.conj (SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svBeforeOut m S t)
            (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta1 m S t) (c1 + u)))
          (SanthanamMA1LowerBound.fImpl (.neg (SanthanamMA1LowerBound.svBeforeOut m S t))
            (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta1 m S t) (c2 + u)))))
      (unaryVal W1) (.cons (natToVal V) (.cons (natToVal (base + 8))
        (.cons (formulaToVal (SanthanamMA1LowerBound.fVarSafe V (base + 2)))
          (.cons (natToVal (base + d1Off)) bU))))
      (fun u => by
        dsimp only [slotLenArg1Item, valFst, valSnd]
        rw [valSlotVar_nat, valNatAdd_nat, valNatAdd_nat,
          valFEqConstRange_eq _ _ _ _ bU hbU, valFEqConstRange_eq _ _ _ _ bU hbU, hd1]; rfl)
    rwa [valSpineLen_unaryVal] at h
  have hr6 : valRangeMap slotLenArg2Item (unaryVal W2) (.cons (natToVal V) (.cons (natToVal (base + 8 + W1))
      (.cons (natToVal (base + d1Off + B)) bU))) =
      listToVal formulaToVal ((List.range W2).map fun v =>
        SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg2 m S t v)
          (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta2 m S t) v)) := by
    have h := valRangeMap_eq formulaToVal slotLenArg2Item
      (fun v => SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.svArg2 m S t v)
        (SanthanamMA1LowerBound.fEqConst B (SanthanamMA1LowerBound.svDelta2 m S t) v))
      (unaryVal W2) (.cons (natToVal V) (.cons (natToVal (base + 8 + W1))
        (.cons (natToVal (base + d1Off + B)) bU)))
      (fun v => by
        dsimp only [slotLenArg2Item, valFst, valSnd]
        rw [valSlotVar_nat, valFEqConstRange_eq _ _ _ _ bU hbU, hd2]; rfl)
    rwa [valSpineLen_unaryVal] at h
  rw [hr34 6 5, hr34 7 6, hr6, valFAndList_list, valFAndList_list, valFAndList_list]
  dsimp only [base, d1Off, Tcnt, stride, W1, W2, B, V] at hd1 hd2 hmid hacc hc1 hc2 hpacc
  simp only [hc2]; simp only [hc1]; simp only [hacc]; simp only [hmid]; simp only [hd2]; simp only [hd1, hpacc]
  have hk0 : SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 3 =
      SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 0 := rfl
  have hk1 : SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 4 =
      SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 1 := rfl
  have hk2 : SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 5 =
      SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 2 := rfl
  have hk3 : SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 6 =
      SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 3 := rfl
  have hk4 : SanthanamMA1LowerBound.synthTcnt m + t * SanthanamMA1LowerBound.synthStride m S + 7 =
      SanthanamMA1LowerBound.synthSlotBase m S t + 3 + 4 := rfl
  simp only [hk0, hk1, hk2, hk3, hk4, natToVal_zero]
  have h1ne : (1 : Nat) ≠ 0 := Nat.one_ne_zero
  simp only [h1ne, ↓reduceIte]
  conv_rhs => rw [← valFAndList_list]
  rfl

/-- `valSlotLen` is `ValPolyComp` on packed tuples. -/
theorem vp_valSlotLen :
    ValPolyComp (fun a =>
      let uP := valFst a; let nP := valFst (valSnd a); let t := valSnd (valSnd a)
      let w1U := valFst uP; let w2U := valFst (valSnd uP); let bU := valSnd (valSnd uP)
      let V := valFst nP; let r1 := valSnd nP
      let stride := valFst r1; let r2 := valSnd r1
      let tcnt := valFst r2; let r3 := valSnd r2
      let m := valFst r3; let r4 := valSnd r3
      let w1 := valFst r4; let r5 := valSnd r4
      let w2 := valFst r5; let b := valSnd r5
      valSlotLen w1U w2U bU V stride tcnt m w1 w2 b t) := by
  have hw1U := vp_fstOf vp_fst; have hw2U := vp_fstOf (vp_sndOf vp_fst); have hbU := vp_sndOf (vp_sndOf vp_fst)
  have hV := vp_fstOf vp_p2; have hstr := vp_fstOf (vp_sndOf vp_p2)
  have htc := vp_fstOf (vp_sndOf (vp_sndOf vp_p2)); have hm := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2)))
  have hw1 := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2))))
  have hw2 := vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2)))))
  have hb := vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2)))))
  have ht := vp_t2
  have hbase := vp_map3 vp_slotBaseOf htc ht hstr
  have hpbase := vp_map3 vp_slotBaseOf htc (vp_comp vp_valNatPred ht) hstr
  have hact := vp_map2 vp_valFVarSafe hV hbase
  have hbef := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 2))
  have hk0 := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 3))
  have hk1 := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 4))
  have hk2 := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 5))
  have hk3 := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 6))
  have hk4 := vp_map3 vp_valSlotVar hV hbase (vp_const (natToVal 7))
  have ha1B := vp_map2 vp_valNatAdd hbase (vp_const (natToVal 8))
  have ha2B := vp_map2 vp_valNatAdd ha1B hw1
  have hd1Off := vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd (vp_const (natToVal 8)) hw1) hw2)
    (vp_map2 vp_valNatMul (vp_const (natToVal 3)) htc)
  have hd1B := vp_map2 vp_valNatAdd hbase hd1Off
  have hd2B := vp_map2 vp_valNatAdd hd1B hb
  have hmidB := vp_map2 vp_valNatAdd hd2B hb
  have haccB := vp_map2 vp_valNatAdd hmidB hb
  have hc1B := vp_map2 vp_valNatAdd haccB hb
  have hc2B := vp_map2 vp_valNatAdd hc1B hb
  have hpaccB := vp_map2 vp_valNatAdd hpbase
    (vp_map2 vp_valNatAdd hd1Off (vp_map2 vp_valNatMul (vp_const (natToVal 3)) hb))
  have hm3 := vp_map2 vp_valNatAdd hm (vp_const (natToVal 3))
  have hbm1 := vp_comp vp_valNatPred hb
  have hl1 := vp_map2 vp_valFImpl (vp_comp vp_valFNeg hact) (vp_map4 vp_valFEqConstRange hV hd1B hbU (vp_const .nil))
  have hl2 := vp_map2 vp_valFImpl (vp_map2 vp_valFConj hact (vp_map2 vp_valFDisj hk0 hk1))
    (vp_map2 vp_valFConj (vp_map2 vp_valFImpl hbef (vp_map4 vp_valFEqConstRange hV hd1B hbU (vp_const (natToVal 5))))
      (vp_map2 vp_valFImpl (vp_comp vp_valFNeg hbef) (vp_map4 vp_valFEqConstRange hV hd1B hbU (vp_const (natToVal 4)))))
  have hctx34 := vp_pair hV (vp_pair ha1B (vp_pair hbef (vp_pair hd1B hbU)))
  have hl3 := vp_map2 vp_valFImpl (vp_map2 vp_valFConj hact (vp_map2 vp_valFDisj hk2 hk3))
    (vp_comp vp_valFAndList (vp_valRangeMap (vp_slotLenArg1Item 6 5) hw1U hctx34))
  have hl4 := vp_map2 vp_valFImpl (vp_map2 vp_valFConj hact hk4)
    (vp_comp vp_valFAndList (vp_valRangeMap (vp_slotLenArg1Item 7 6) hw1U hctx34))
  have hl5 := vp_map2 vp_valFImpl (vp_map2 vp_valFDisj (vp_comp vp_valFNeg hact) (vp_comp vp_valFNeg hk4))
    (vp_map4 vp_valFEqConstRange hV hd2B hbU (vp_const .nil))
  have hl6 := vp_map2 vp_valFImpl (vp_map2 vp_valFConj hact hk4)
    (vp_comp vp_valFAndList (vp_valRangeMap vp_slotLenArg2Item hw2U (vp_pair hV (vp_pair ha2B (vp_pair hd2B hbU)))))
  have hl7 := vp_comp vp_valFRippleAdd (vp_pair hV (vp_pair hm3 (vp_pair ht (vp_pair hpaccB
    (vp_pair hd1B (vp_pair hc1B (vp_pair hmidB hbU)))))))
  have hl8 := vp_comp vp_valFNeg (vp_map3 vp_valSlotVar hV hc1B hbm1)
  have hl9 := vp_comp vp_valFRippleAdd (vp_pair hV (vp_pair (vp_const .nil) (vp_pair (vp_const (natToVal 1))
    (vp_pair hmidB (vp_pair hd2B (vp_pair hc2B (vp_pair haccB hbU)))))))
  have hl10 := vp_comp vp_valFNeg (vp_map3 vp_valSlotVar hV hc2B hbm1)
  have hres := vp_comp vp_valFAndList
    (vp_pair hl1 (vp_pair hl2 (vp_pair hl3 (vp_pair hl4 (vp_pair hl5
      (vp_pair hl6 (vp_pair hl7 (vp_pair hl8 (vp_pair hl9 (vp_pair hl10 (vp_const .nil)))))))))))
  exact valPolyComp_congr (fun a => by dsimp only [valSlotLen, valFst, valSnd]) hres

private def synthSlotItem (p : Val) : Val :=
  let t := valFst p; let c := valSnd p
  let uSt := valFst c; let r1 := valSnd c
  let nSt := valFst r1; let r2 := valSnd r1
  let uEv := valFst r2; let r3 := valSnd r2
  let nEv := valFst r3; let r4 := valSnd r3
  let uLn := valFst r4; let nLn := valSnd r4
  let st9 := valSlotStruct uSt nSt t
  let ev := valSlotEval (valFst uEv) (valFst (valSnd uEv)) (valSnd (valSnd uEv))
    (valFst nEv) (valFst (valSnd nEv)) (valFst (valSnd (valSnd nEv)))
    (valFst (valSnd (valSnd (valSnd nEv)))) (valFst (valSnd (valSnd (valSnd (valSnd nEv)))))
    (valSnd (valSnd (valSnd (valSnd (valSnd nEv))))) t
  let ln := valSlotLen (valFst uLn) (valFst (valSnd uLn)) (valSnd (valSnd uLn))
    (valFst nLn) (valFst (valSnd nLn)) (valFst (valSnd (valSnd nLn)))
    (valFst (valSnd (valSnd (valSnd nLn)))) (valFst (valSnd (valSnd (valSnd (valSnd nLn)))))
    (valFst (valSnd (valSnd (valSnd (valSnd (valSnd nLn))))))
    (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd nLn)))))) t
  valFAndList (valAppend st9 (.cons ev (.cons ln .nil)))

private theorem vp_synthSlotItem : ValPolyComp synthSlotItem := by
  have hc := vp_snd
  have hst := vp_comp vp_valSlotStruct (vp_pair (vp_fstOf hc) (vp_pair (vp_fstOf (vp_sndOf hc)) vp_fst))
  have hev := vp_comp vp_valSlotEval
    (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf hc))) (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf hc)))) vp_fst))
  have hln := vp_comp vp_valSlotLen
    (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hc)))))
      (vp_pair (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hc))))) vp_fst))
  have hres := vp_comp vp_valFAndList (vp_map2 vp_valAppend hst (vp_pair hev (vp_pair hln (vp_const .nil))))
  exact valPolyComp_congr (fun _ => rfl) hres

/-- Compile `SanthanamMA1LowerBound.varTableSynthFormula m S` into `Val` given unary
`mU = unaryVal m`, `tcntU = unaryVal (2 ^ m)`, and `sU = unaryVal S`. -/
def valVarTableSynthFormula (mU tcntU sU : Val) : Val :=
  let m := valListLen mU; let tcnt := valListLen tcntU; let s := valListLen sU
  let gmax := valSnd (valSnd s)
  let gmaxU := valUnaryOfNatBounded sU gmax
  let w1U := match valNatLt (.cons m gmax) with | .nil => mU | .cons _ _ => gmaxU
  let w1 := valListLen w1U; let w2 := gmax
  let bU := valNatAdd (.cons (valNatMul (.cons (natToVal 4) s)) (natToVal 32))
  let b := valListLen bU
  let stride := valNatAdd (.cons (valNatAdd (.cons (valNatAdd (.cons (valNatAdd (.cons (natToVal 8) w1)) w2))
    (valNatMul (.cons (natToVal 3) tcnt)))) (valNatMul (.cons (natToVal 6) b)))
  let ok := valAnd (.cons (valNatLe (.cons (natToVal 1) gmax))
    (valNatLe (.cons (valNatAdd (.cons m (natToVal 3))) s)))
  match ok with
  | .nil => .nil
  | .cons _ _ =>
      let V := valNatAdd (.cons tcnt (valNatMul (.cons gmax stride)))
      let uSt := Val.cons mU (.cons gmaxU w1U)
      let nSt := Val.cons V (.cons stride (.cons tcnt (.cons m (.cons gmax w1))))
      let uEv := Val.cons mU (.cons tcntU gmaxU)
      let nEv := Val.cons V (.cons stride (.cons tcnt (.cons m (.cons w1 w2))))
      let uLn := Val.cons w1U (.cons gmaxU bU)
      let nLn := Val.cons V (.cons stride (.cons tcnt (.cons m (.cons w1 (.cons w2 b)))))
      let slots := valFAndList (valRangeMap synthSlotItem gmaxU
        (.cons uSt (.cons nSt (.cons uEv (.cons nEv (.cons uLn nLn))))))
      let accLastOff := valNatAdd (.cons (slotBaseOf tcnt (valNatPred gmax) stride)
        (valNatAdd (.cons (valNatAdd (.cons (valNatAdd (.cons (natToVal 8) w1)) w2))
          (valNatAdd (.cons (valNatMul (.cons (natToVal 3) tcnt)) (valNatMul (.cons (natToVal 3) b)))))))
      valFAndList (.cons (valFVarSafe V tcnt)
        (.cons (valFExactOneStride V (valNatAdd (.cons tcnt (natToVal 1))) stride gmaxU)
          (.cons slots (.cons (valFCmpConstLe sU V accLastOff) .nil))))

/-- `valVarTableSynthFormula` agrees with `SanthanamMA1LowerBound.varTableSynthFormula m S`. -/
theorem valVarTableSynthFormula_eq (m S : Nat) :
    valVarTableSynthFormula (unaryVal m) (unaryVal (2 ^ m)) (unaryVal S) =
      formulaToVal (SanthanamMA1LowerBound.varTableSynthFormula m S) := by
  dsimp only [valVarTableSynthFormula, SanthanamMA1LowerBound.varTableSynthFormula]
  rw [valListLen_eq, valListLen_eq, valListLen_eq, valSpineLen_unaryVal, valSpineLen_unaryVal,
    valSpineLen_unaryVal, valSnd_valSnd_natToVal, valUnaryOfNatBounded_nat, valSpineLen_unaryVal,
    Nat.min_eq_left (Nat.div_le_self S 4)]
  have hw1U : (match valNatLt (.cons (natToVal m) (natToVal (S / 4))) with
      | .nil => unaryVal m | .cons _ _ => unaryVal (S / 4)) =
      unaryVal (SanthanamMA1LowerBound.synthW1 m S) := by
    rw [valNatLt_nat]; dsimp only [SanthanamMA1LowerBound.synthW1, SanthanamMA1LowerBound.synthGmax]
    by_cases hlt : m < S / 4
    · simp only [hlt, decide_true, boolToVal, Nat.max_eq_right (Nat.le_of_lt hlt)]
    · simp only [hlt, decide_false, boolToVal, Nat.max_eq_left (Nat.le_of_not_lt hlt)]
  rw [hw1U, valListLen_eq, valSpineLen_unaryVal]
  simp only [valNatMul_nat, valNatAdd_nat, valListLen_eq]
  have hbU_sp : valSpineLen (natToVal (4 * S + 32)) = SanthanamMA1LowerBound.synthB S := by
    rw [natToVal, valSpineLen_wordToVal, natBits_length]; rfl
  rw [hbU_sp]
  simp only [valNatLe_nat, valAnd_bool]
  by_cases hok : 1 ≤ SanthanamMA1LowerBound.synthGmax S ∧ m + 3 ≤ S
  · have hok' : 1 ≤ S / 4 ∧ m + 3 ≤ S := hok
    have hokb : (decide (1 ≤ S / 4) && decide (m + 3 ≤ S)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hok'
    rw [hokb]; simp only [hok, boolToVal]
    have hV_eq : 2 ^ m + S / 4 * (8 + SanthanamMA1LowerBound.synthW1 m S + S / 4 + 3 * 2 ^ m +
        6 * SanthanamMA1LowerBound.synthB S) = SanthanamMA1LowerBound.synthVarCount m S := by
      simp only [SanthanamMA1LowerBound.synthVarCount, SanthanamMA1LowerBound.synthWitnessCnt,
        SanthanamMA1LowerBound.synthTcnt, SanthanamMA1LowerBound.synthGmax,
        SanthanamMA1LowerBound.synthW2, SanthanamMA1LowerBound.synthStride, hok', and_self, ↓reduceIte]
    have hstr_eq : 8 + SanthanamMA1LowerBound.synthW1 m S + S / 4 + 3 * 2 ^ m +
        6 * SanthanamMA1LowerBound.synthB S = SanthanamMA1LowerBound.synthStride m S := rfl
    rw [hV_eq, hstr_eq, valFVarSafe_nat, valFExactOneStride_eq, valNatPred_nat, slotBaseOf_nat]
    simp only [valNatAdd_nat, valFCmpConstLe_eq, and_self, ↓reduceDIte]
    have hslot_map := valRangeMap_eq_lt formulaToVal synthSlotItem
      (SanthanamMA1LowerBound.varTableSlotFormula m S) (unaryVal (S / 4))
      (.cons (.cons (unaryVal m) (.cons (unaryVal (S / 4)) (unaryVal (SanthanamMA1LowerBound.synthW1 m S))))
        (.cons (.cons (natToVal (SanthanamMA1LowerBound.synthVarCount m S))
            (.cons (natToVal (SanthanamMA1LowerBound.synthStride m S))
              (.cons (natToVal (2 ^ m)) (.cons (natToVal m) (.cons (natToVal (S / 4))
                (natToVal (SanthanamMA1LowerBound.synthW1 m S)))))))
          (.cons (.cons (unaryVal m) (.cons (unaryVal (2 ^ m)) (unaryVal (S / 4))))
            (.cons (.cons (natToVal (SanthanamMA1LowerBound.synthVarCount m S))
                (.cons (natToVal (SanthanamMA1LowerBound.synthStride m S))
                  (.cons (natToVal (2 ^ m)) (.cons (natToVal m)
                    (.cons (natToVal (SanthanamMA1LowerBound.synthW1 m S)) (natToVal (S / 4)))))))
              (.cons (.cons (unaryVal (SanthanamMA1LowerBound.synthW1 m S))
                  (.cons (unaryVal (S / 4)) (natToVal (4 * S + 32))))
                (.cons (natToVal (SanthanamMA1LowerBound.synthVarCount m S))
                  (.cons (natToVal (SanthanamMA1LowerBound.synthStride m S))
                    (.cons (natToVal (2 ^ m)) (.cons (natToVal m)
                      (.cons (natToVal (SanthanamMA1LowerBound.synthW1 m S))
                        (.cons (natToVal (S / 4)) (natToVal (SanthanamMA1LowerBound.synthB S)))))))))))))
      (fun t ht => by
        rw [valSpineLen_unaryVal] at ht
        dsimp only [synthSlotItem, valFst, valSnd]
        have hst := valSlotStruct_eq m S t
        have hev := valSlotEval_eq m S t (Nat.le_of_lt ht)
        have hln := valSlotLen_eq m S t (natToVal (4 * S + 32)) hbU_sp
        dsimp only [SanthanamMA1LowerBound.synthGmax, SanthanamMA1LowerBound.synthW2,
          SanthanamMA1LowerBound.synthTcnt] at hst hev hln
        rw [hst, hev, hln]
        have h2 : ∀ a b : FiniteSearch.Formula (SanthanamMA1LowerBound.synthVarCount m S),
            Val.cons (formulaToVal a) (Val.cons (formulaToVal b) .nil) =
              listToVal formulaToVal [a, b] := fun _ _ => rfl
        rw [h2, valAppend_list, valFAndList_list]; rfl)
    rw [valSpineLen_unaryVal] at hslot_map
    rw [hslot_map, valFAndList_list]
    have hacc_last : 2 ^ m + (S / 4 - 1) * SanthanamMA1LowerBound.synthStride m S +
        (8 + SanthanamMA1LowerBound.synthW1 m S + S / 4 +
          (3 * 2 ^ m + 3 * SanthanamMA1LowerBound.synthB S)) =
        SanthanamMA1LowerBound.synthSlotBase m S (SanthanamMA1LowerBound.synthGmax S - 1) + 8 +
          SanthanamMA1LowerBound.synthW1 m S + SanthanamMA1LowerBound.synthW2 S +
          3 * SanthanamMA1LowerBound.synthTcnt m + 3 * SanthanamMA1LowerBound.synthB S := by
      dsimp only [SanthanamMA1LowerBound.synthSlotBase, SanthanamMA1LowerBound.synthGmax,
        SanthanamMA1LowerBound.synthW2, SanthanamMA1LowerBound.synthTcnt]; omega
    have hisout : (fun i => SanthanamMA1LowerBound.fVarSafe (SanthanamMA1LowerBound.synthVarCount m S)
        (2 ^ m + 1 + i * SanthanamMA1LowerBound.synthStride m S)) =
        SanthanamMA1LowerBound.svIsOut m S := by
      funext i
      simp only [SanthanamMA1LowerBound.svIsOut, SanthanamMA1LowerBound.synthSlotBase,
        SanthanamMA1LowerBound.synthTcnt]; congr 1; omega
    have hact0 : SanthanamMA1LowerBound.fVarSafe (SanthanamMA1LowerBound.synthVarCount m S) (2 ^ m) =
        SanthanamMA1LowerBound.svActive m S 0 := by
      simp only [SanthanamMA1LowerBound.svActive, SanthanamMA1LowerBound.synthSlotBase,
        SanthanamMA1LowerBound.synthTcnt, Nat.zero_mul, Nat.add_zero]
    rw [hacc_last, hisout, hact0]
    conv_rhs => rw [← valFAndList_list]
    rfl
  · have hokb : (decide (1 ≤ S / 4) && decide (m + 3 ≤ S)) = false := by
      cases h : (decide (1 ≤ S / 4) && decide (m + 3 ≤ S)) with
      | false => rfl
      | true => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hok
    rw [hokb]; simp only [hok, boolToVal]; rfl

/-- `valVarTableSynthFormula` is `ValPolyComp` on triples `.cons mU (.cons tcntU sU)`. -/
theorem vp_valVarTableSynthFormula :
    ValPolyComp (fun a => valVarTableSynthFormula (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hmU := vp_fst; have htcU := vp_p2; have hsU := vp_t2
  have hm := vp_comp vp_valListLen hmU; have htc := vp_comp vp_valListLen htcU; have hs := vp_comp vp_valListLen hsU
  have hgm := vp_sndOf (vp_sndOf hs)
  have hgmU := vp_map2 vp_valUnaryOfNatBounded hsU hgm
  have hw1U := vp_ite (vp_map2 vp_valNatLt hm hgm) hgmU hmU
  have hw1 := vp_comp vp_valListLen hw1U
  have hbU := vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul (vp_const (natToVal 4)) hs) (vp_const (natToVal 32))
  have hb := vp_comp vp_valListLen hbU
  have hstr := vp_map2 vp_valNatAdd
    (vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd (vp_const (natToVal 8)) hw1) hgm)
      (vp_map2 vp_valNatMul (vp_const (natToVal 3)) htc))
    (vp_map2 vp_valNatMul (vp_const (natToVal 6)) hb)
  have hok := vp_map2 vp_valAnd (vp_map2 vp_valNatLe (vp_const (natToVal 1)) hgm)
    (vp_map2 vp_valNatLe (vp_map2 vp_valNatAdd hm (vp_const (natToVal 3))) hs)
  have hV := vp_map2 vp_valNatAdd htc (vp_map2 vp_valNatMul hgm hstr)
  have huSt := vp_pair hmU (vp_pair hgmU hw1U)
  have hnSt := vp_pair hV (vp_pair hstr (vp_pair htc (vp_pair hm (vp_pair hgm hw1))))
  have huEv := vp_pair hmU (vp_pair htcU hgmU)
  have hnEv := vp_pair hV (vp_pair hstr (vp_pair htc (vp_pair hm (vp_pair hw1 hgm))))
  have huLn := vp_pair hw1U (vp_pair hgmU hbU)
  have hnLn := vp_pair hV (vp_pair hstr (vp_pair htc (vp_pair hm (vp_pair hw1 (vp_pair hgm hb)))))
  have hslots := vp_comp vp_valFAndList
    (vp_valRangeMap vp_synthSlotItem hgmU
      (vp_pair huSt (vp_pair hnSt (vp_pair huEv (vp_pair hnEv (vp_pair huLn hnLn))))))
  have haccOff := vp_map2 vp_valNatAdd (vp_map3 vp_slotBaseOf htc (vp_comp vp_valNatPred hgm) hstr)
    (vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd (vp_const (natToVal 8)) hw1) hgm)
      (vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul (vp_const (natToVal 3)) htc)
        (vp_map2 vp_valNatMul (vp_const (natToVal 3)) hb)))
  have hbranch := vp_comp vp_valFAndList
    (vp_pair (vp_map2 vp_valFVarSafe hV htc)
      (vp_pair (vp_map4 vp_valFExactOneStride hV (vp_map2 vp_valNatAdd htc (vp_const (natToVal 1))) hstr hgmU)
        (vp_pair hslots (vp_pair (vp_map3 vp_valFCmpConstLe hsU hV haccOff) (vp_const .nil)))))
  exact valPolyComp_congr (fun _ => rfl) (vp_ite hok hbranch (vp_const .nil))

/-! ### 1B. `valKannanMatrix`, `valKannanQBF`, `valQbfRootQuery`, and `kannanNearMaxQuery_valExpComp` -/

private def valNotTMapFn (a : Val) : Val :=
  let i := valFst a; let tcnt := valSnd a
  match valNatLt (.cons i tcnt) with
  | .nil => valNatAdd (.cons (valNatAdd (.cons tcnt tcnt)) (valNatSub (.cons i tcnt)))
  | .cons _ _ => i

private def valCovTMapFn (a : Val) : Val :=
  let i := valFst a; let tcnt := valFst (valSnd a); let V := valSnd (valSnd a)
  match valNatLt (.cons i tcnt) with
  | .nil => valNatAdd (.cons (valNatAdd (.cons tcnt V)) (valNatSub (.cons i tcnt)))
  | .cons _ _ => valNatAdd (.cons tcnt i)

private theorem vp_valNotTMapFn : ValPolyComp valNotTMapFn :=
  vp_ite (vp_map2 vp_valNatLt vp_fst vp_snd) vp_fst
    (vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd vp_snd vp_snd) (vp_map2 vp_valNatSub vp_fst vp_snd))

private theorem vp_valCovTMapFn : ValPolyComp valCovTMapFn :=
  vp_ite (vp_map2 vp_valNatLt vp_fst vp_p2) (vp_map2 vp_valNatAdd vp_p2 vp_fst)
    (vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd vp_p2 vp_t2) (vp_map2 vp_valNatSub vp_fst vp_p2))

private def synthParamsOf (mU tcntU sU : Val) : Val :=
  let m := valListLen mU; let s := valListLen sU
  let gmax := valSnd (valSnd s)
  let gmaxU := valUnaryOfNatBounded sU gmax
  let w1U := match valNatLt (.cons m gmax) with | .nil => mU | .cons _ _ => gmaxU
  let bU := valNatAdd (.cons (valNatMul (.cons (natToVal 4) s)) (natToVal 32))
  let bUclean := valReplicateBy bU .nil
  let tc3U := valAppend tcntU (valAppend tcntU tcntU)
  let b3U := valAppend bUclean (valAppend bUclean bUclean)
  let strideU := valAppend (unaryVal 8) (valAppend w1U (valAppend gmaxU (valAppend tc3U (valAppend b3U b3U))))
  let ok := valAnd (.cons (valNatLe (.cons (natToVal 1) gmax))
    (valNatLe (.cons (valNatAdd (.cons m (natToVal 3))) s)))
  let witU := match ok with | .nil => .nil | .cons _ _ => valUnaryProd gmaxU strideU
  let vU := valAppend tcntU witU
  .cons witU vU

private theorem synthParamsOf_unary (m S : Nat) :
    synthParamsOf (unaryVal m) (unaryVal (2 ^ m)) (unaryVal S) =
      .cons (unaryVal (SanthanamMA1LowerBound.synthWitnessCnt m S))
        (unaryVal (SanthanamMA1LowerBound.synthVarCount m S)) := by
  dsimp only [synthParamsOf]
  rw [valListLen_eq, valListLen_eq, valSpineLen_unaryVal, valSpineLen_unaryVal,
    valSnd_valSnd_natToVal, valUnaryOfNatBounded_nat, valSpineLen_unaryVal,
    Nat.min_eq_left (Nat.div_le_self S 4)]
  have hw1U : (match valNatLt (.cons (natToVal m) (natToVal (S / 4))) with
      | .nil => unaryVal m | .cons _ _ => unaryVal (S / 4)) =
      unaryVal (SanthanamMA1LowerBound.synthW1 m S) := by
    rw [valNatLt_nat]; dsimp only [SanthanamMA1LowerBound.synthW1, SanthanamMA1LowerBound.synthGmax]
    by_cases hlt : m < S / 4
    · simp only [hlt, decide_true, boolToVal, Nat.max_eq_right (Nat.le_of_lt hlt)]
    · simp only [hlt, decide_false, boolToVal, Nat.max_eq_left (Nat.le_of_not_lt hlt)]
  rw [hw1U]
  simp only [valNatMul_nat, valNatAdd_nat, valReplicateBy_nil]
  have hbU : valSpineLen (natToVal (4 * S + 32)) = SanthanamMA1LowerBound.synthB S := by
    rw [natToVal, valSpineLen_wordToVal, natBits_length]; rfl
  rw [hbU, valAppend_unary, valAppend_unary, valAppend_unary, valAppend_unary,
    valAppend_unary, valAppend_unary, valAppend_unary, valAppend_unary, valAppend_unary,
    valUnaryProd_unary, valNatLe_nat, valNatLe_nat, valAnd_bool]
  have hstr : 8 + (SanthanamMA1LowerBound.synthW1 m S + (S / 4 + (2 ^ m + (2 ^ m + 2 ^ m) +
      (SanthanamMA1LowerBound.synthB S + (SanthanamMA1LowerBound.synthB S + SanthanamMA1LowerBound.synthB S) +
        (SanthanamMA1LowerBound.synthB S + (SanthanamMA1LowerBound.synthB S + SanthanamMA1LowerBound.synthB S)))))) =
      SanthanamMA1LowerBound.synthStride m S := by
    dsimp only [SanthanamMA1LowerBound.synthStride, SanthanamMA1LowerBound.synthGmax,
      SanthanamMA1LowerBound.synthW2, SanthanamMA1LowerBound.synthTcnt]; omega
  rw [hstr]
  by_cases hok : 1 ≤ SanthanamMA1LowerBound.synthGmax S ∧ m + 3 ≤ S
  · have hok' : 1 ≤ S / 4 ∧ m + 3 ≤ S := hok
    have hokb : (decide (1 ≤ S / 4) && decide (m + 3 ≤ S)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]; exact hok'
    rw [hokb]; simp only [boolToVal, valAppend_unary]
    have hw : SanthanamMA1LowerBound.synthWitnessCnt m S = S / 4 * SanthanamMA1LowerBound.synthStride m S := by
      simp only [SanthanamMA1LowerBound.synthWitnessCnt, SanthanamMA1LowerBound.synthGmax, hok', and_self, ↓reduceIte]
    rw [← hw]; rfl
  · have hokb : (decide (1 ≤ S / 4) && decide (m + 3 ≤ S)) = false := by
      cases h : (decide (1 ≤ S / 4) && decide (m + 3 ≤ S)) with
      | false => rfl
      | true => simp only [Bool.and_eq_true, decide_eq_true_eq] at h; exact absurd h hok
    rw [hokb]; simp only [boolToVal]
    have hw : SanthanamMA1LowerBound.synthWitnessCnt m S = 0 := by
      simp only [SanthanamMA1LowerBound.synthWitnessCnt, hok, ↓reduceIte]
    change Val.cons (unaryVal 0) (valAppend (unaryVal (2 ^ m)) (unaryVal 0)) = _
    rw [valAppend_unary, ← hw]; rfl

private theorem vp_synthParamsOf :
    ValPolyComp (fun a => synthParamsOf (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hmU := vp_fst; have htcU := vp_p2; have hsU := vp_t2
  have hm := vp_comp vp_valListLen hmU; have hs := vp_comp vp_valListLen hsU
  have hgm := vp_sndOf (vp_sndOf hs)
  have hgmU := vp_map2 vp_valUnaryOfNatBounded hsU hgm
  have hw1U := vp_ite (vp_map2 vp_valNatLt hm hgm) hgmU hmU
  have hbU := vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul (vp_const (natToVal 4)) hs) (vp_const (natToVal 32))
  have hbc := vp_map2 vp_valReplicateBy hbU (vp_const .nil)
  have htc3 := vp_map2 vp_valAppend htcU (vp_map2 vp_valAppend htcU htcU)
  have hb3 := vp_map2 vp_valAppend hbc (vp_map2 vp_valAppend hbc hbc)
  have hstrU := vp_map2 vp_valAppend (vp_const (unaryVal 8))
    (vp_map2 vp_valAppend hw1U (vp_map2 vp_valAppend hgmU (vp_map2 vp_valAppend htc3 (vp_map2 vp_valAppend hb3 hb3))))
  have hok := vp_map2 vp_valAnd (vp_map2 vp_valNatLe (vp_const (natToVal 1)) hgm)
    (vp_map2 vp_valNatLe (vp_map2 vp_valNatAdd hm (vp_const (natToVal 3))) hs)
  have hwitU := vp_ite hok (vp_map2 vp_valUnaryProd hgmU hstrU) (vp_const .nil)
  exact valPolyComp_congr (fun _ => rfl) (vp_pair hwitU (vp_map2 vp_valAppend htcU hwitU))

/-- Compile `SanthanamMA1LowerBound.kannanMatrix m S idx0` into `Val`. -/
def valKannanMatrix (mU tcntU sU idx0 : Val) : Val :=
  let pv := synthParamsOf mU tcntU sU
  let wit := valListLen (valFst pv); let V := valListLen (valSnd pv)
  let tcnt := valListLen tcntU
  let N := valNatAdd (.cons (valNatAdd (.cons tcnt V)) wit)
  let synth := valVarTableSynthFormula mU tcntU sU
  let bitCheck := valFVarSafe N idx0
  let notTCov := valFNeg (valMapFormulaVars valNotTMapFn synth tcnt)
  let lexPred := valFLexLt N tcnt tcntU
  let covT' := valMapFormulaVars valCovTMapFn synth (.cons tcnt V)
  valFAndList (.cons bitCheck (.cons notTCov (.cons (valFImpl lexPred covT') .nil)))

/-- `valKannanMatrix` agrees with `SanthanamMA1LowerBound.kannanMatrix m S idx0`. -/
theorem valKannanMatrix_eq (m S idx0 : Nat) :
    valKannanMatrix (unaryVal m) (unaryVal (2 ^ m)) (unaryVal S) (natToVal idx0) =
      formulaToVal (SanthanamMA1LowerBound.kannanMatrix m S idx0) := by
  dsimp only [valKannanMatrix, SanthanamMA1LowerBound.kannanMatrix]
  rw [synthParamsOf_unary, valFst, valSnd, valListLen_eq, valListLen_eq, valListLen_eq,
    valSpineLen_unaryVal, valSpineLen_unaryVal, valSpineLen_unaryVal,
    valNatAdd_nat, valNatAdd_nat, valVarTableSynthFormula_eq, valFVarSafe_nat]
  rw [valMapFormulaVars_formula (SanthanamMA1LowerBound.kannanNotTMap m S) valNotTMapFn (natToVal (2 ^ m))
    (fun i => by
      dsimp only [valNotTMapFn, valFst, valSnd, SanthanamMA1LowerBound.kannanNotTMap]
      rw [valNatLt_nat]
      by_cases hlt : i.val < 2 ^ m
      · simp only [hlt, decide_true, ↓reduceDIte, boolToVal]
      · simp only [hlt, decide_false, ↓reduceDIte, boolToVal]
        rw [valNatAdd_nat, valNatSub_nat, valNatAdd_nat])]
  rw [valMapFormulaVars_formula (SanthanamMA1LowerBound.kannanCovT'Map m S) valCovTMapFn
    (.cons (natToVal (2 ^ m)) (natToVal (SanthanamMA1LowerBound.synthVarCount m S)))
    (fun i => by
      dsimp only [valCovTMapFn, valFst, valSnd, SanthanamMA1LowerBound.kannanCovT'Map]
      rw [valNatLt_nat]
      by_cases hlt : i.val < 2 ^ m
      · simp only [hlt, decide_true, ↓reduceDIte, boolToVal, valNatAdd_nat]
      · simp only [hlt, decide_false, ↓reduceDIte, boolToVal]
        rw [valNatAdd_nat, valNatSub_nat, valNatAdd_nat])]
  rw [valFLexLt_eq _ _ (2 ^ m) (unaryVal (2 ^ m)) (valSpineLen_unaryVal _)]
  have hl : valFAndList (.cons (formulaToVal (SanthanamMA1LowerBound.fVarSafe
        (2 ^ m + SanthanamMA1LowerBound.synthVarCount m S + SanthanamMA1LowerBound.synthWitnessCnt m S) idx0))
      (.cons (valFNeg (formulaToVal (SanthanamMA1LowerBound.mapFormulaVars (SanthanamMA1LowerBound.kannanNotTMap m S)
          (SanthanamMA1LowerBound.varTableSynthFormula m S))))
        (.cons (valFImpl (formulaToVal (SanthanamMA1LowerBound.fLexLt
              (fun i => SanthanamMA1LowerBound.fVarSafe
                (2 ^ m + SanthanamMA1LowerBound.synthVarCount m S + SanthanamMA1LowerBound.synthWitnessCnt m S)
                (2 ^ m + i))
              (fun i => SanthanamMA1LowerBound.fVarSafe
                (2 ^ m + SanthanamMA1LowerBound.synthVarCount m S + SanthanamMA1LowerBound.synthWitnessCnt m S) i)
              (2 ^ m)))
            (formulaToVal (SanthanamMA1LowerBound.mapFormulaVars (SanthanamMA1LowerBound.kannanCovT'Map m S)
              (SanthanamMA1LowerBound.varTableSynthFormula m S)))) .nil))) =
      valFAndList (listToVal formulaToVal
        [SanthanamMA1LowerBound.fVarSafe
            (2 ^ m + SanthanamMA1LowerBound.synthVarCount m S + SanthanamMA1LowerBound.synthWitnessCnt m S) idx0,
         .neg (SanthanamMA1LowerBound.mapFormulaVars (SanthanamMA1LowerBound.kannanNotTMap m S)
            (SanthanamMA1LowerBound.varTableSynthFormula m S)),
         SanthanamMA1LowerBound.fImpl (SanthanamMA1LowerBound.fLexLt
            (fun i => SanthanamMA1LowerBound.fVarSafe
              (2 ^ m + SanthanamMA1LowerBound.synthVarCount m S + SanthanamMA1LowerBound.synthWitnessCnt m S)
              (2 ^ m + i))
            (fun i => SanthanamMA1LowerBound.fVarSafe
              (2 ^ m + SanthanamMA1LowerBound.synthVarCount m S + SanthanamMA1LowerBound.synthWitnessCnt m S) i)
            (2 ^ m))
          (SanthanamMA1LowerBound.mapFormulaVars (SanthanamMA1LowerBound.kannanCovT'Map m S)
            (SanthanamMA1LowerBound.varTableSynthFormula m S))]) := rfl
  rw [hl, valFAndList_list]

/-- `valKannanMatrix` is `ValPolyComp` on 4-tuples `.cons mU (.cons tcntU (.cons sU idx0))`. -/
theorem vp_valKannanMatrix :
    ValPolyComp (fun a => valKannanMatrix (valFst a) (valFst (valSnd a))
      (valFst (valSnd (valSnd a))) (valSnd (valSnd (valSnd a)))) := by
  have hmU := vp_fst; have htcU := vp_p2; have hsU := vp_p3; have hidx := vp_t3
  have hpv := vp_map3 vp_synthParamsOf hmU htcU hsU
  have hwit := vp_comp vp_valListLen (vp_fstOf hpv)
  have hV := vp_comp vp_valListLen (vp_sndOf hpv)
  have htc := vp_comp vp_valListLen htcU
  have hN := vp_map2 vp_valNatAdd (vp_map2 vp_valNatAdd htc hV) hwit
  have hsyn := vp_map3 vp_valVarTableSynthFormula hmU htcU hsU
  have hbc := vp_map2 vp_valFVarSafe hN hidx
  have hnot := vp_comp vp_valFNeg (vp_valMapFormulaVars vp_valNotTMapFn hsyn htc)
  have hlex := vp_map3 vp_valFLexLt hN htc htcU
  have hcov := vp_valMapFormulaVars vp_valCovTMapFn hsyn (vp_pair htc hV)
  have hres := vp_comp vp_valFAndList
    (vp_pair hbc (vp_pair hnot (vp_pair (vp_map2 vp_valFImpl hlex hcov) (vp_const .nil))))
  exact valPolyComp_congr (fun _ => rfl) hres

/-- Compile `SanthanamMA1LowerBound.kannanQBF m S z` into `.cons (wordToVal qs) (formulaToVal f)`. -/
def valKannanQBF (mU tcntU sU z : Val) : Val :=
  match valNatEq (.cons (valListLen z) (valListLen mU)) with
  | .nil => .cons .nil .nil
  | .cons _ _ =>
      let pv := synthParamsOf mU tcntU sU
      let qs := valAppend (valAppend (valReplicateBy tcntU valTrue) (valReplicateBy (valSnd pv) .nil))
        (valReplicateBy (valFst pv) valTrue)
      let f := valKannanMatrix mU tcntU sU (valWordToNat (valRev z))
      .cons qs f

/-- `valKannanQBF` agrees with `SanthanamMA1LowerBound.kannanQBF m S z`. -/
theorem valKannanQBF_eq (m S : Nat) (z : Word) :
    valKannanQBF (unaryVal m) (unaryVal (2 ^ m)) (unaryVal S) (wordToVal z) =
      .cons (wordToVal (SanthanamMA1LowerBound.kannanQBF m S z).1)
        (formulaToVal (SanthanamMA1LowerBound.kannanQBF m S z).2) := by
  dsimp only [valKannanQBF, SanthanamMA1LowerBound.kannanQBF]
  rw [valListLen_eq, valListLen_eq, valSpineLen_wordToVal, valSpineLen_unaryVal, valNatEq_nat]
  by_cases hz : z.length = m
  · simp only [hz, decide_true, ↓reduceDIte, boolToVal]
    rw [synthParamsOf_unary, valFst, valSnd,
      show valTrue = boolToVal true from rfl, show (Val.nil : Val) = boolToVal false from rfl,
      valReplicateBy_bool _ true, valReplicateBy_bool _ false, valReplicateBy_bool _ true,
      valSpineLen_unaryVal, valSpineLen_unaryVal, valSpineLen_unaryVal,
      valAppend_word, valAppend_word, valRev_word, valWordToNat_word,
      ← wordIndex_eq_wordToNat_reverse hz, valKannanMatrix_eq]
    rw [dite_eq_left_of_eq_true (eq_true hz)]; dsimp only
    congr 1
    have hcast : ∀ {n₁ n₂ : Nat} (h : n₁ = n₂) (f : FiniteSearch.Formula n₁),
        formulaToVal (SanthanamMA1LowerBound.mapFormulaVars (Fin.cast h) f) = formulaToVal f := by
      intro n₁ n₂ h f; induction f with
      | falsum => rfl
      | var i => rfl
      | neg e ih => simp only [SanthanamMA1LowerBound.mapFormulaVars, formulaToVal, ih]
      | conj e₁ e₂ ih₁ ih₂ => simp only [SanthanamMA1LowerBound.mapFormulaVars, formulaToVal, ih₁, ih₂]
    exact (hcast _ _).symm
  · simp only [hz, decide_false, ↓reduceDIte, boolToVal]
    rw [dite_eq_right_of_eq_false (eq_false hz)]; rfl

/-- `valKannanQBF` is `ValPolyComp` on 4-tuples `.cons mU (.cons tcntU (.cons sU z))`. -/
theorem vp_valKannanQBF :
    ValPolyComp (fun a => valKannanQBF (valFst a) (valFst (valSnd a))
      (valFst (valSnd (valSnd a))) (valSnd (valSnd (valSnd a)))) := by
  have hmU := vp_fst; have htcU := vp_p2; have hsU := vp_p3; have hz := vp_t3
  have hpv := vp_map3 vp_synthParamsOf hmU htcU hsU
  have hqs := vp_map2 vp_valAppend
    (vp_map2 vp_valAppend (vp_map2 vp_valReplicateBy htcU (vp_const valTrue))
      (vp_map2 vp_valReplicateBy (vp_sndOf hpv) (vp_const .nil)))
    (vp_map2 vp_valReplicateBy (vp_fstOf hpv) (vp_const valTrue))
  have hf := vp_map4 vp_valKannanMatrix hmU htcU hsU (vp_comp vp_valWordToNat (vp_comp vp_valRev hz))
  have hres := vp_ite (vp_map2 vp_valNatEq (vp_comp vp_valListLen hz) (vp_comp vp_valListLen hmU))
    (vp_pair hqs hf) (vp_const (.cons .nil .nil))
  exact valPolyComp_congr (fun _ => rfl) hres

private theorem cons_nil_unaryVal (k : Nat) : Val.cons .nil (unaryVal k) = unaryVal (k + 1) := rfl

private def valUnarySq (u : Val) : Val := valUnaryProd u u

private theorem valUnarySq_unary (k : Nat) : valUnarySq (unaryVal k) = unaryVal (k * k) :=
  valUnaryProd_unary k k

private theorem vp_valUnarySq : ValPolyComp valUnarySq :=
  valPolyComp_congr (fun _ => rfl) (vp_map2 vp_valUnaryProd vp_id vp_id)

private def valUnaryMul10 (u : Val) : Val := valUnaryProd u (unaryVal 10)

private theorem valUnaryMul10_unary (k : Nat) : valUnaryMul10 (unaryVal k) = unaryVal (k * 10) :=
  valUnaryProd_unary k 10

private theorem vp_valUnaryMul10 : ValPolyComp valUnaryMul10 := by
  have h := vp_map2 vp_valUnaryProd vp_id (vp_const (unaryVal 10))
  exact valPolyComp_congr (fun _ => rfl) h

private def valUnaryMul1e4 (u : Val) : Val :=
  valUnaryMul10 (valUnaryMul10 (valUnaryMul10 (valUnaryMul10 u)))

private theorem valUnaryMul1e4_unary (k : Nat) : valUnaryMul1e4 (unaryVal k) = unaryVal (k * 10 ^ 4) := by
  dsimp only [valUnaryMul1e4]
  rw [valUnaryMul10_unary, valUnaryMul10_unary, valUnaryMul10_unary, valUnaryMul10_unary]
  exact congrArg unaryVal (by ring)

private theorem vp_valUnaryMul1e4 : ValPolyComp valUnaryMul1e4 := by
  have h := vp_comp vp_valUnaryMul10 (vp_comp vp_valUnaryMul10 (vp_comp vp_valUnaryMul10 vp_valUnaryMul10))
  exact valPolyComp_congr (fun _ => rfl) h

private def valUnaryPow5 (u : Val) : Val := valUnaryProd (valUnarySq (valUnarySq u)) u

private theorem valUnaryPow5_unary (k : Nat) : valUnaryPow5 (unaryVal k) = unaryVal (k ^ 5) := by
  dsimp only [valUnaryPow5]
  rw [valUnarySq_unary, valUnarySq_unary, valUnaryProd_unary]
  exact congrArg unaryVal (by ring)

private theorem vp_valUnaryPow5 : ValPolyComp valUnaryPow5 := by
  have h := vp_map2 vp_valUnaryProd (vp_comp vp_valUnarySq vp_valUnarySq) vp_id
  exact valPolyComp_congr (fun _ => rfl) h

/-- Compute `unaryVal (qbfPadLen S)` from `sU = unaryVal S` without closed-term unary blowup. -/
def valQbfPadLenU (sU : Val) : Val :=
  valUnaryProd
    (valUnarySq (.cons .nil (valUnaryMul1e4 (valUnaryMul1e4 (valUnaryPow5 (.cons .nil sU))))))
    (unaryVal 30)

/-- `valQbfPadLenU (unaryVal S) = unaryVal (SanthanamMA1LowerBound.qbfPadLen S)`. -/
theorem valQbfPadLenU_unary (S : Nat) :
    valQbfPadLenU (unaryVal S) = unaryVal (SanthanamMA1LowerBound.qbfPadLen S) := by
  dsimp only [valQbfPadLenU, SanthanamMA1LowerBound.qbfPadLen]
  rw [cons_nil_unaryVal, valUnaryPow5_unary, valUnaryMul1e4_unary, valUnaryMul1e4_unary,
    cons_nil_unaryVal, valUnarySq_unary, valUnaryProd_unary]
  exact congrArg unaryVal (by ring)

/-- `valQbfPadLenU` is `ValPolyComp`. -/
theorem vp_valQbfPadLenU : ValPolyComp valQbfPadLenU := by
  have h := vp_map2 vp_valUnaryProd
    (vp_comp vp_valUnarySq (vp_pair (vp_const .nil)
      (vp_comp vp_valUnaryMul1e4 (vp_comp vp_valUnaryMul1e4
        (vp_comp vp_valUnaryPow5 (vp_pair (vp_const .nil) vp_id))))))
    (vp_const (unaryVal 30))
  exact valPolyComp_congr (fun _ => rfl) h

private theorem natToWord_zero (k : Nat) :
    SanthanamMA1LowerBound.natToWord k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [SanthanamMA1LowerBound.natToWord, List.replicate_succ, ih]
      simp

private theorem encodeNatVec_replicate_zero (w m : Nat) :
    SanthanamMA1LowerBound.encodeNatVec w (List.replicate m 0) = List.replicate (m * w) false := by
  induction m with
  | zero => simp [SanthanamMA1LowerBound.encodeNatVec]
  | succ m ih =>
      dsimp only [SanthanamMA1LowerBound.encodeNatVec] at ih ⊢
      rw [List.replicate_succ, List.flatMap_cons, natToWord_zero, ih, ← List.replicate_add,
        Nat.succ_mul, Nat.add_comm]

/-- Closed-form simplification of `qbfRootQuery`: whenever `shamirHdrLen f ≤ padLen`, all bits
following `frameWord (encodeQBF qs f)` are `false`, so `qbfRootQuery` simply right-pads
`frameWord (encodeQBF qs f)` with `false` bits to length `padLen`. -/
theorem qbfRootQuery_eq_frame_append_replicate {padLen : Nat} {qs : List Bool}
    {f : FiniteSearch.Formula qs.length} (hpad : SanthanamMA1LowerBound.shamirHdrLen f ≤ padLen) :
    SanthanamMA1LowerBound.qbfRootQuery padLen qs f =
      SanthanamMA1LowerBound.frameWord (SelfReduciblePSPACE.encodeQBF qs f) ++
        List.replicate
          (padLen - (SanthanamMA1LowerBound.frameWord (SelfReduciblePSPACE.encodeQBF qs f)).length) false := by
  dsimp only [SanthanamMA1LowerBound.qbfRootQuery, SanthanamMA1LowerBound.encodeShamirQuery]
  rw [SanthanamMA1LowerBound.encodeShamirHdr_length qs f false 0 (List.replicate qs.length 0)
    List.length_replicate 0 0]
  dsimp only [SanthanamMA1LowerBound.encodeShamirHdr]
  rw [natToWord_zero, encodeNatVec_replicate_zero, natToWord_zero, natToWord_zero]
  have h1 : [false] = List.replicate 1 false := rfl
  rw [h1]
  simp only [List.append_assoc, ← List.replicate_add]
  congr 2
  have hsum : SanthanamMA1LowerBound.shamirHdrLen f =
      (SanthanamMA1LowerBound.frameWord (SelfReduciblePSPACE.encodeQBF qs f)).length +
      (1 + (SanthanamMA1LowerBound.shamirStepBits qs +
        (qs.length * SanthanamMA1LowerBound.shamirWordBits f +
          (SanthanamMA1LowerBound.shamirCoeffBits f + SanthanamMA1LowerBound.shamirBitIdxBits f)))) := by
    dsimp only [SanthanamMA1LowerBound.shamirHdrLen]; omega
  omega

/-- Compute `qbfRootQuery padLen qs f` in `Val` from `(padLenU, qs, f)`. -/
def valQbfRootQuery (padLenU qs f : Val) : Val :=
  let fw := valFrameWord (valEncodeQBF qs f)
  valAppend fw (valReplicateBy (valDropBy fw padLenU) .nil)

/-- `valQbfRootQuery` agrees with `SanthanamMA1LowerBound.qbfRootQuery` whenever `shamirHdrLen f ≤ padLen`. -/
theorem valQbfRootQuery_eq {padLen : Nat} {qs : List Bool} {f : FiniteSearch.Formula qs.length}
    (hpad : SanthanamMA1LowerBound.shamirHdrLen f ≤ padLen) :
    valQbfRootQuery (unaryVal padLen) (wordToVal qs) (formulaToVal f) =
      wordToVal (SanthanamMA1LowerBound.qbfRootQuery padLen qs f) := by
  rw [qbfRootQuery_eq_frame_append_replicate hpad]
  dsimp only [valQbfRootQuery]
  rw [valEncodeQBF_eq, valFrameWord_word, unaryVal_eq_listToVal,
    valDropBy_list (fun _ : Unit => Val.nil) _ (List.replicate padLen ()),
    valSpineLen_wordToVal, List.drop_replicate, show (Val.nil : Val) = boolToVal false from rfl,
    valReplicateBy_bool _ false, valSpineLen_listToVal, List.length_replicate, valAppend_word]

/-- `valQbfRootQuery` is `ValPolyComp` on triples `.cons padLenU (.cons qs f)`. -/
theorem vp_valQbfRootQuery :
    ValPolyComp (fun a => valQbfRootQuery (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hfw := vp_comp vp_valFrameWord (vp_map2 vp_valEncodeQBF vp_p2 vp_t2)
  have hres := vp_map2 vp_valAppend hfw (vp_map2 vp_valReplicateBy (vp_map2 vp_valDropBy hfw vp_fst) (vp_const .nil))
  exact valPolyComp_congr (fun _ => rfl) hres

/-- Compute the padded root `tvQBF` query for `kannanQBF (prefixVarCount S) S z` in `Val` given `(sU, z)`. -/
def valKannanRootQuery (p : Val) : Val :=
  let sU := valFst p; let z := valSnd p
  let pref := valPrefixVarCount sU
  let q := valKannanQBF (valFst pref) (valSnd pref) sU z
  valQbfRootQuery (valQbfPadLenU sU) (valFst q) (valSnd q)

/-- `valKannanRootQuery` agrees with `qbfRootQuery (qbfPadLen S) (kannanQBF (prefixVarCount S) S z)`. -/
theorem valKannanRootQuery_eq (S : Nat) (z : Word) :
    valKannanRootQuery (.cons (unaryVal S) (wordToVal z)) =
      wordToVal (SanthanamMA1LowerBound.qbfRootQuery (SanthanamMA1LowerBound.qbfPadLen S)
        (SanthanamMA1LowerBound.kannanQBF (KannanTheorem.prefixVarCount S) S z).1
        (SanthanamMA1LowerBound.kannanQBF (KannanTheorem.prefixVarCount S) S z).2) := by
  dsimp only [valKannanRootQuery, valFst, valSnd]
  rw [valPrefixVarCount_unary]
  dsimp only [valFst, valSnd]
  rw [valKannanQBF_eq]
  dsimp only [valFst, valSnd]
  rw [valQbfPadLenU_unary, valQbfRootQuery_eq (SanthanamMA1LowerBound.qbfPadLen_ge_hdr S z)]

/-- `valKannanRootQuery` is `ValPolyComp`. -/
theorem vp_valKannanRootQuery : ValPolyComp valKannanRootQuery := by
  have hpref := vp_comp vp_valPrefixVarCount vp_fst
  have hq := vp_map4 vp_valKannanQBF (vp_fstOf hpref) (vp_sndOf hpref) vp_fst vp_snd
  have hres := vp_map3 vp_valQbfRootQuery (vp_comp vp_valQbfPadLenU vp_fst) (vp_fstOf hq) (vp_sndOf hq)
  exact valPolyComp_congr (fun _ => by dsimp only [valKannanRootQuery, valFst, valSnd]) hres

/-- Single-exponential `Val` producer for `NearMaxCircuitAndLinearBounds.kannanNearMaxQuery`. -/
def valKannanNearMaxQuery (x : Val) : Val :=
  valKannanRootQuery (valExpUnaryPair x)

/-- `valKannanNearMaxQuery` produces `NearMaxCircuitAndLinearBounds.kannanNearMaxQuery x` on every word `x`. -/
theorem valKannanNearMaxQuery_word (x : Word) :
    valKannanNearMaxQuery (wordToVal x) =
      wordToVal (NearMaxCircuitAndLinearBounds.kannanNearMaxQuery x) := by
  dsimp only [valKannanNearMaxQuery, NearMaxCircuitAndLinearBounds.kannanNearMaxQuery]
  rw [valExpUnaryPair_word, valKannanRootQuery_eq]

/-- `valKannanNearMaxQuery` is `ValExpComp` (composition of `ValPolyComp` after `valExpUnaryPair`). -/
theorem kannanNearMaxQuery_valExpComp : ValExpComp valKannanNearMaxQuery :=
  valPolyComp_comp_valExpComp (g := valKannanRootQuery) (h := valExpUnaryPair)
    vp_valKannanRootQuery valExpUnaryPair_valExpComp

/-! ### 1C. Unconditional Discharge of `KannanShamirBMRealizable` -/

/-- **Unconditional `tvQBF ∈ prMA` under `InPPoly tvQBF` (`0` realizability hypotheses):**
Compiles `shamirCircuitVerifier` (`OracleCircuit.parse` + `evalPure` + `shamirSelfCheck`) into
a clocked polynomial-time `BinaryMachine.Program` and discharges the `prMA` verifier promise. -/
theorem tvQBF_in_prMA_of_inPPoly_unconditional
    (hp : ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF) :
    NearMaxCircuitAndLinearBounds.InBM_prMA
      SanthanamMA1LowerBound.tvQBF (fun q => !SanthanamMA1LowerBound.tvQBF q) := by
  obtain ⟨p, cp, kp, hp_eval⟩ := valPolyComp_to_bm shamirCircuitVerifier_valPolyComp valShamirCircuitVerifier_word
  rcases hp with ⟨c_t, k_t, hC⟩
  let C_w := 2 * (c_t + 1) + 25
  let K_w := max k_t 3
  let ct := cp * C_w ^ kp
  let kt := kp * K_w
  refine ⟨fun q h => by cases htv : SanthanamMA1LowerBound.tvQBF q <;> simp [htv] at h,
    p, (fun m => c_t * (m + 1) ^ k_t), (fun m => 20 * (m + 1) ^ 3), (fun m => ct * (m + 1) ^ kt),
    c_t, k_t, 20, 3, ct, kt,
    fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun q => ?_⟩
  have hbm_eval : ∀ (u r : Word),
      u.length ≤ c_t * (q.length + 1) ^ k_t → r.length = 20 * (q.length + 1) ^ 3 →
      (BinaryMachine.evaluate p (NearMaxCircuitAndLinearBounds.bmPairWord q
          (NearMaxCircuitAndLinearBounds.bmPairWord u r)) (ct * (q.length + 1) ^ kt) == some true) =
        shamirCircuitVerifier (NearMaxCircuitAndLinearBounds.bmPairWord q
          (NearMaxCircuitAndLinearBounds.bmPairWord u r)) := by
    intro u r hu hr
    let w := NearMaxCircuitAndLinearBounds.bmPairWord q (NearMaxCircuitAndLinearBounds.bmPairWord u r)
    have hq1 : 1 ≤ q.length + 1 := Nat.succ_pos _
    have hlen_w : w.length + 1 ≤ C_w * (q.length + 1) ^ K_w := by
      have hw : w.length = (q.length + 1) + q.length + ((u.length + 1) + u.length + r.length) := by
        simp [w, NearMaxCircuitAndLinearBounds.bmPairWord, OracleCircuit.unary_length, List.length_append]
        omega
      have h1 : q.length + 1 ≤ (q.length + 1) ^ K_w :=
        Nat.le_self_pow (by dsimp only [K_w]; omega) _
      have h2 : (q.length + 1) ^ k_t ≤ (q.length + 1) ^ K_w :=
        Nat.pow_le_pow_right hq1 (Nat.le_max_left _ _)
      have h3 : (q.length + 1) ^ 3 ≤ (q.length + 1) ^ K_w :=
        Nat.pow_le_pow_right hq1 (Nat.le_max_right _ _)
      have h4 : 1 ≤ (q.length + 1) ^ K_w := Nat.one_le_pow _ _ hq1
      have hu' : u.length ≤ c_t * (q.length + 1) ^ K_w := Nat.le_trans hu (Nat.mul_le_mul_left _ h2)
      have hr' : r.length ≤ 20 * (q.length + 1) ^ K_w := by rw [hr]; exact Nat.mul_le_mul_left _ h3
      dsimp only [C_w]; rw [Nat.add_mul, Nat.mul_assoc, Nat.add_mul]; omega
    have hclk : cp * (w.length + 1) ^ kp ≤ ct * (q.length + 1) ^ kt := by
      calc cp * (w.length + 1) ^ kp
          ≤ cp * (C_w * (q.length + 1) ^ K_w) ^ kp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_w _)
        _ = cp * C_w ^ kp * (q.length + 1) ^ (K_w * kp) := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
        _ = ct * (q.length + 1) ^ kt := by rw [Nat.mul_comm K_w kp]
    have hev := bm_evaluate_mono p w (hp_eval w) hclk
    rw [hev]; cases shamirCircuitVerifier w <;> rfl
  constructor
  · intro htv
    obtain ⟨C, hClen, hCwf, hCvc, hCeval⟩ := hC q.length
    refine ⟨OracleCircuit.encode C, hClen, ?_⟩
    have hcomp := (SanthanamMA1LowerBound.tvQBF_instanceCheckable q).1 htv C hCwf hCvc hCeval
    have hpe : ConstructiveKarpLipton.evalPure C q = true := by rw [hCeval q rfl, htv]
    have hfilt : ((ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3)).filter fun r =>
        BinaryMachine.evaluate p (NearMaxCircuitAndLinearBounds.bmPairWord q
          (NearMaxCircuitAndLinearBounds.bmPairWord (OracleCircuit.encode C) r))
          (ct * (q.length + 1) ^ kt) == some true).length = 2 ^ (20 * (q.length + 1) ^ 3) := by
      rw [List.filter_eq_self.mpr (fun r hr => by
        have hrl := (ConstructiveKarpLipton.mem_wordsOfLen_iff _ r).mp hr
        rw [hbm_eval (OracleCircuit.encode C) r hClen hrl, shamirCircuitVerifier_bmPair,
          OracleCircuit.parse_encode C hCwf]
        dsimp only; rw [hpe, Bool.true_and]
        exact hcomp r hr), ConstructiveKarpLipton.wordsOfLen_length]
    dsimp only; rw [hfilt]; omega
  · intro hno u hu
    have htv : SanthanamMA1LowerBound.tvQBF q = false := by
      cases h : SanthanamMA1LowerBound.tvQBF q <;> simp [h] at hno ⊢
    cases hpu : OracleCircuit.parse u with
    | none =>
        have hz : ((ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3)).filter fun r =>
            BinaryMachine.evaluate p (NearMaxCircuitAndLinearBounds.bmPairWord q
              (NearMaxCircuitAndLinearBounds.bmPairWord u r))
              (ct * (q.length + 1) ^ kt) == some true).length = 0 := by
          rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
          intro r hr
          have hrl := (ConstructiveKarpLipton.mem_wordsOfLen_iff _ r).mp hr
          rw [hbm_eval u r hu hrl, shamirCircuitVerifier_bmPair, hpu]; exact Bool.false_ne_true
        dsimp only; rw [hz]; exact Nat.zero_le _
    | some C =>
        have hsound := (SanthanamMA1LowerBound.tvQBF_instanceCheckable q).2 htv C
        have hsub : ((ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3)).filter fun r =>
            BinaryMachine.evaluate p (NearMaxCircuitAndLinearBounds.bmPairWord q
              (NearMaxCircuitAndLinearBounds.bmPairWord u r))
              (ct * (q.length + 1) ^ kt) == some true).length ≤
            ((ConstructiveKarpLipton.wordsOfLen (20 * (q.length + 1) ^ 3)).filter fun r =>
              SanthanamMA1LowerBound.shamirSelfCheck q C r).length := by
          have hgen : ∀ (xs : List Word), (∀ r ∈ xs, r.length = 20 * (q.length + 1) ^ 3) →
              (xs.filter fun r => BinaryMachine.evaluate p (NearMaxCircuitAndLinearBounds.bmPairWord q
                (NearMaxCircuitAndLinearBounds.bmPairWord u r))
                (ct * (q.length + 1) ^ kt) == some true).length ≤
              (xs.filter fun r => SanthanamMA1LowerBound.shamirSelfCheck q C r).length := by
            intro xs; induction xs with
            | nil => intro _; exact Nat.le_refl 0
            | cons r rs ih =>
                intro hxs
                have hrl := hxs r List.mem_cons_self
                have ihs := ih fun z hz => hxs z (List.mem_cons_of_mem _ hz)
                simp only [List.filter_cons]
                rw [hbm_eval u r hu hrl, shamirCircuitVerifier_bmPair, hpu]
                dsimp only
                by_cases h1 : ConstructiveKarpLipton.evalPure C q = true <;>
                  by_cases h2 : SanthanamMA1LowerBound.shamirSelfCheck q C r = true <;>
                  simp only [h1, h2, Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
                    List.length_cons] <;> omega
          exact hgen _ fun r hr => (ConstructiveKarpLipton.mem_wordsOfLen_iff _ r).mp hr
        dsimp only; exact Nat.le_trans (Nat.mul_le_mul_left 3 hsub) hsound

/-- **Unconditional `OracleTapeMachine` compilation of `kannanNearMaxQuery` (`0` hypotheses):**
Produces an explicit coded `OracleTapeMachine` running in `c * 2 ^ (k * |x|)` steps that
constructs `kannanNearMaxQuery x`, queries `O`, and halts with `some (O (kannanNearMaxQuery x))`. -/
theorem kannanQuery_otm_compilable_unconditional :
    ∃ e c k : Nat, ∀ (O : Word → Bool) (x : Word),
      OracleTapeMachine.evalCode e O x (c * 2 ^ (k * x.length)) =
        some (O (NearMaxCircuitAndLinearBounds.kannanNearMaxQuery x)) :=
  valExpComp_to_otm kannanNearMaxQuery_valExpComp valKannanNearMaxQuery_word

/-- **Unconditional Discharge of `KannanShamirBMRealizable`:**
Both fields (`tvQBF_in_prMA_of_inPPoly` and `kannanQuery_otm_compilable`) hold with zero
unproved compilation assumptions. -/
theorem kannanShamirBMRealizable_holds :
    NearMaxCircuitAndLinearBounds.KannanShamirBMRealizable :=
  ⟨tvQBF_in_prMA_of_inPPoly_unconditional, kannanQuery_otm_compilable_unconditional⟩

/-- **Unconditional Easy-PSPACE Near-Maximum `E^{prMA}` Lower Bound (`0` realizability hypotheses):**
Whenever `InPPoly tvQBF`, `diagonalHardLang` belongs to clocked uniform `InBM_ExpPrMA` and
defeats all `OracleCircuit`s of bit-size `2 ^ n / (c * n)` at every `c ≥ 1, n ≥ 2`. -/
theorem easy_pspace_e_prma_near_max_lower_bound_unconditional
    (hp : ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF) :
    NearMaxCircuitAndLinearBounds.InBM_ExpPrMA ConstructiveKarpLipton.diagonalHardLang ∧
      ∀ c n : Nat, 1 ≤ c → 2 ≤ n →
        NearMaxCircuitAndLinearBounds.NearMaxHardAt ConstructiveKarpLipton.diagonalHardLang c n :=
  NearMaxCircuitAndLinearBounds.easy_pspace_e_prma_near_max_lower_bound
    kannanShamirBMRealizable_holds hp

end KannanCompile

/-! ## Section 2: Unconditional Clocked `MA / 1` & `E^{prMA} / 1` Superpolynomial Bounds

We compile Santhanam's padded-switch verifier (`SanthanamMA1LowerBound.santhanamEasyCheck` and
`santhanamHardCheck`) into a polynomial-time clocked `BinaryMachine.Program` via `ValPolyComp`,
obtaining unconditional, zero-hypothesis circuit lower bounds for clocked `InBM_MA_Advice1` and
(via `inBM_MA_Advice1_implies_inBM_ExpPrMA_Advice1`) clocked `InBM_ExpPrMA_Advice1`. -/

section SanthanamBM_MA1

/-- Binary-nat exponentiation `x ^ e` for a fixed natural exponent `e`. -/
def valNatPowConst : Nat → Val → Val
  | 0, _ => natToVal 1
  | e + 1, x => valNatMul (.cons x (valNatPowConst e x))

/-- `valNatPowConst e (natToVal n) = natToVal (n ^ e)`. -/
theorem valNatPowConst_nat (e n : Nat) :
    valNatPowConst e (natToVal n) = natToVal (n ^ e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
      dsimp only [valNatPowConst]
      rw [ih, valNatMul_nat, Nat.pow_succ, Nat.mul_comm]

/-- `valNatPowConst e` is `ValPolyComp` for every fixed exponent `e`. -/
theorem vp_valNatPowConst (e : Nat) : ValPolyComp (valNatPowConst e) := by
  induction e with
  | zero => exact vp_const (natToVal 1)
  | succ e ih => exact vp_map2 vp_valNatMul vp_id ih

/-- Unary exponentiation `u ^ e` for a fixed natural exponent `e`. -/
def valUnaryPow : Nat → Val → Val
  | 0, _ => unaryVal 1
  | e + 1, u => valUnaryProd u (valUnaryPow e u)

/-- `valUnaryPow e (unaryVal n) = unaryVal (n ^ e)`. -/
theorem valUnaryPow_unary (e n : Nat) :
    valUnaryPow e (unaryVal n) = unaryVal (n ^ e) := by
  induction e with
  | zero => rfl
  | succ e ih =>
      dsimp only [valUnaryPow]
      rw [ih, valUnaryProd_unary, Nat.pow_succ, Nat.mul_comm]

/-- `valUnaryPow e` is `ValPolyComp` for every fixed exponent `e`. -/
theorem vp_valUnaryPow (e : Nat) : ValPolyComp (valUnaryPow e) := by
  induction e with
  | zero => exact vp_const (unaryVal 1)
  | succ e ih => exact vp_map2 vp_valUnaryProd vp_id ih

private theorem natBits_two_pow (k : Nat) :
    natBits (2 ^ k) = List.replicate k false ++ [true] := by
  induction k with
  | zero =>
      rw [Nat.pow_zero, natBits_pos Nat.zero_lt_one]
      simp [natBits_zero]
  | succ k ih =>
      have hp : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide : 0 < 2)
      rw [natBits_pos hp]
      have hm : 2 ^ (k + 1) % 2 = 0 := by rw [Nat.pow_succ]; omega
      have hd : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ]; omega
      simp [hm, hd, ih, List.replicate_succ]

/-- Compute `natToVal (2 ^ valSpineLen u)` in binary from any unary counter `u`. -/
def valTwoPowU (u : Val) : Val :=
  valAppend (valReplicateBy u .nil) (.cons valTrue .nil)

/-- `valTwoPowU u = natToVal (2 ^ valSpineLen u)`. -/
theorem valTwoPowU_eq (u : Val) :
    valTwoPowU u = natToVal (2 ^ valSpineLen u) := by
  change valAppend (valReplicateBy u (boolToVal false)) (wordToVal [true]) = _
  rw [valReplicateBy_bool u false, valAppend_word, ← natBits_two_pow, natToVal]

/-- `valTwoPowU` is `ValPolyComp`. -/
theorem vp_valTwoPowU : ValPolyComp valTwoPowU :=
  vp_map2 vp_valAppend (vp_map2 vp_valReplicateBy vp_id (vp_const .nil)) (vp_const (.cons valTrue .nil))

/-- Binary `Val` implementation of `SanthanamMA1LowerBound.santhanamUnpadLen`. -/
def valSanthanamUnpadLen (n : Val) : Val :=
  match n with
  | .nil => .nil
  | .cons _ tl => valNatSub (.cons n (valTwoPowU tl))

/-- `valSanthanamUnpadLen (natToVal n) = natToVal (SanthanamMA1LowerBound.santhanamUnpadLen n)`. -/
theorem valSanthanamUnpadLen_nat (n : Nat) :
    valSanthanamUnpadLen (natToVal n) = natToVal (SanthanamMA1LowerBound.santhanamUnpadLen n) := by
  cases n with
  | zero => rw [natToVal_zero]; simp only [valSanthanamUnpadLen,
      SanthanamMA1LowerBound.santhanamUnpadLen, ↓reduceIte, natToVal_zero]
  | succ m =>
      have hp : 0 < m + 1 := Nat.succ_pos m
      have hpos : natToVal (m + 1) =
          .cons (boolToVal (decide ((m + 1) % 2 = 1))) (wordToVal (natBits ((m + 1) / 2))) := by
        rw [natToVal, natBits_pos hp]; rfl
      have hsp : valSpineLen (wordToVal (natBits ((m + 1) / 2))) =
          SanthanamMA1LowerBound.bitLen (m + 1) - 1 := by
        rw [valSpineLen_wordToVal]
        have hlen := natBits_length (m + 1)
        rw [natBits_pos hp, List.length_cons] at hlen
        omega
      conv_lhs => rw [hpos]
      dsimp only [valSanthanamUnpadLen]
      rw [← hpos, valTwoPowU_eq, hsp, valNatSub_nat]
      simp only [SanthanamMA1LowerBound.santhanamUnpadLen, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]

/-- `valSanthanamUnpadLen` is `ValPolyComp`. -/
theorem vp_valSanthanamUnpadLen : ValPolyComp valSanthanamUnpadLen := by
  have h := vp_ite vp_id (vp_map2 vp_valNatSub vp_id (vp_comp vp_valTwoPowU vp_snd)) (vp_const .nil)
  exact valPolyComp_congr (fun x => by cases x <;> rfl) h

private def valSanthanamEasyBody (k : Nat) (p : Val) : Val :=
  let y := valFst p; let r1 := valSnd p
  let c := valFst r1; let r2 := valSnd r1
  let r := valFst r2; let mr := valSnd r2
  let yLen := valListLen y
  let sU := valUnaryPow (k + 1) (.cons .nil (valReplicateBy y .nil))
  let mU := valFst (valPrefixVarCount sU)
  let m := valListLen mU
  match valNatLe (.cons m yLen) with
  | .nil => .nil
  | .cons _ _ =>
      let xq := valKannanRootQuery (.cons sU (valTakeBy mU y))
      let mr0 := valNatMul (.cons (natToVal 20) (valNatPowConst 3 (valNatSucc (valListLen xq))))
      let rTail := valDropBy (valUnaryOfNatBounded r (valNatSub (.cons mr mr0))) r
      valAnd (.cons (valEvalPure c xq) (valShamirSelfCheck xq c rTail))

private theorem vp_valSanthanamEasyBody (k : Nat) : ValPolyComp (valSanthanamEasyBody k) := by
  have hy := vp_fst; have hc := vp_p2; have hr := vp_p3; have hmr := vp_t3
  have hyLen := vp_comp vp_valListLen hy
  have hsU := vp_comp (vp_valUnaryPow (k + 1))
    (vp_pair (vp_const .nil) (vp_map2 vp_valReplicateBy hy (vp_const .nil)))
  have hmU := vp_fstOf (vp_comp vp_valPrefixVarCount hsU)
  have hm := vp_comp vp_valListLen hmU
  have hxq := vp_comp vp_valKannanRootQuery (vp_pair hsU (vp_map2 vp_valTakeBy hmU hy))
  have hmr0 := vp_map2 vp_valNatMul (vp_const (natToVal 20))
    (vp_comp (vp_valNatPowConst 3) (vp_comp vp_valNatSucc (vp_comp vp_valListLen hxq)))
  have hrTail := vp_map2 vp_valDropBy
    (vp_map2 vp_valUnaryOfNatBounded hr (vp_map2 vp_valNatSub hmr hmr0)) hr
  have hres := vp_ite (vp_map2 vp_valNatLe hm hyLen)
    (vp_map2 vp_valAnd (vp_map2 vp_valEvalPure hc hxq) (vp_map3 vp_valShamirSelfCheck hxq hc hrTail))
    (vp_const .nil)
  exact valPolyComp_congr (fun _ => by dsimp only [valSanthanamEasyBody, valFst, valSnd]; rfl) hres

private def valSanthanamHardBody (p : Val) : Val :=
  let y := valFst p; let r1 := valSnd p
  let c := valFst r1; let r2 := valSnd r1
  let r := valFst r2; let mr := valSnd r2
  let unp := valSanthanamUnpadLen (valListLen y)
  let q := valTakeBy (valUnaryOfNatBounded y unp) y
  let mr0 := valNatMul (.cons (natToVal 20) (valNatPowConst 3 (valNatSucc (valListLen q))))
  let rTail := valDropBy (valUnaryOfNatBounded r (valNatSub (.cons mr mr0))) r
  valAnd (.cons (valEvalPure c q) (valShamirSelfCheck q c rTail))

private theorem vp_valSanthanamHardBody : ValPolyComp valSanthanamHardBody := by
  have hy := vp_fst; have hc := vp_p2; have hr := vp_p3; have hmr := vp_t3
  have hunp := vp_comp vp_valSanthanamUnpadLen (vp_comp vp_valListLen hy)
  have hq := vp_map2 vp_valTakeBy (vp_map2 vp_valUnaryOfNatBounded hy hunp) hy
  have hmr0 := vp_map2 vp_valNatMul (vp_const (natToVal 20))
    (vp_comp (vp_valNatPowConst 3) (vp_comp vp_valNatSucc (vp_comp vp_valListLen hq)))
  have hrTail := vp_map2 vp_valDropBy
    (vp_map2 vp_valUnaryOfNatBounded hr (vp_map2 vp_valNatSub hmr hmr0)) hr
  have hres := vp_map2 vp_valAnd (vp_map2 vp_valEvalPure hc hq)
    (vp_map3 vp_valShamirSelfCheck hq hc hrTail)
  exact valPolyComp_congr (fun _ => rfl) hres

/-- Unified `Val` compiler for Santhanam's Arthur verifiers (`isEasy = true` compiles
`santhanamEasyCheck k`; `isEasy = false` compiles `santhanamHardCheck k`) on paired
`BinaryMachine` inputs `bmPairWord (b :: y) (bmPairWord u r)`. -/
def valSanthanamCheck (k : Nat) (isEasy : Bool) (w : Val) : Val :=
  match valUnframeWord w with
  | .nil => .nil
  | .cons _ p1 =>
      let byW := valFst p1; let ur := valSnd p1
      match byW with
      | .nil => .nil
      | .cons bVal y =>
          match valUnframeWord ur with
          | .nil => .nil
          | .cons _ p2 =>
              let u := valFst p2; let r := valSnd p2
              let bOk := if isEasy then bVal else valNot bVal
              match bOk with
              | .nil => .nil
              | .cons _ _ =>
                  match valParseCircuit u with
                  | .nil => .nil
                  | .cons _ c =>
                      let mr := valNatMul (.cons (natToVal SanthanamMA1LowerBound.santhanamCoinConst)
                        (valNatPowConst (SanthanamMA1LowerBound.santhanamCoinExp k)
                          (valNatSucc (valListLen y))))
                      if isEasy then valSanthanamEasyBody k (.cons y (.cons c (.cons r mr)))
                      else valSanthanamHardBody (.cons y (.cons c (.cons r mr)))

/-- `valSanthanamCheck k isEasy` is `ValPolyComp`. -/
theorem vp_valSanthanamCheck (k : Nat) (isEasy : Bool) :
    ValPolyComp (valSanthanamCheck k isEasy) := by
  have hu1 := vp_valUnframeWord
  have hp1 := vp_sndOf hu1
  have hby := vp_fstOf hp1; have hur := vp_sndOf hp1
  have hbV := vp_fstOf hby; have hy := vp_sndOf hby
  have hu2 := vp_comp vp_valUnframeWord hur
  have hp2 := vp_sndOf hu2
  have hu := vp_fstOf hp2; have hr := vp_sndOf hp2
  have hpc := vp_comp vp_valParseCircuit hu
  have hc := vp_sndOf hpc
  have hmr := vp_map2 vp_valNatMul (vp_const (natToVal SanthanamMA1LowerBound.santhanamCoinConst))
    (vp_comp (vp_valNatPowConst (SanthanamMA1LowerBound.santhanamCoinExp k))
      (vp_comp vp_valNatSucc (vp_comp vp_valListLen hy)))
  have hpack := vp_pair hy (vp_pair hc (vp_pair hr hmr))
  cases isEasy with
  | true =>
      have hbody := vp_comp (vp_valSanthanamEasyBody k) hpack
      have hres := vp_ite hu1 (vp_ite hby (vp_ite hu2 (vp_ite hbV (vp_ite hpc hbody (vp_const .nil))
        (vp_const .nil)) (vp_const .nil)) (vp_const .nil)) (vp_const .nil)
      exact valPolyComp_congr (fun w => by
        dsimp only [valSanthanamCheck, valFst, valSnd, ↓reduceIte]
        cases valUnframeWord w with
        | nil => rfl
        | cons _ p1 =>
            cases p1 with
            | nil => rfl
            | cons byW ur =>
                cases byW with
                | nil => rfl
                | cons bVal y =>
                    dsimp only [valFst, valSnd]
                    cases valUnframeWord ur with
                    | nil => rfl
                    | cons _ p2 =>
                        cases p2 with
                        | nil =>
                            cases bVal with
                            | nil => rfl
                            | cons _ _ => rfl
                        | cons u r =>
                            dsimp only [valFst, valSnd]
                            cases bVal with
                            | nil => rfl
                            | cons _ _ =>
                                simp only [↓reduceIte]
                                cases valParseCircuit u <;> rfl) hres
  | false =>
      have hbody := vp_comp vp_valSanthanamHardBody hpack
      have hres := vp_ite hu1 (vp_ite hby (vp_ite hu2 (vp_ite (vp_comp vp_valNot hbV)
        (vp_ite hpc hbody (vp_const .nil)) (vp_const .nil)) (vp_const .nil)) (vp_const .nil)) (vp_const .nil)
      exact valPolyComp_congr (fun w => by
        dsimp only [valSanthanamCheck, valFst, valSnd, Bool.false_eq_true, ↓reduceIte]
        cases valUnframeWord w with
        | nil => rfl
        | cons _ p1 =>
            cases p1 with
            | nil => rfl
            | cons byW ur =>
                cases byW with
                | nil => rfl
                | cons bVal y =>
                    dsimp only [valFst, valSnd]
                    cases valUnframeWord ur with
                    | nil => rfl
                    | cons _ p2 =>
                        cases p2 with
                        | nil =>
                            cases valNot bVal with
                            | nil => rfl
                            | cons _ _ => rfl
                        | cons u r =>
                            dsimp only [valFst, valSnd]
                            cases valNot bVal with
                            | nil => rfl
                            | cons _ _ =>
                                simp only [Bool.false_eq_true, ↓reduceIte]
                                cases valParseCircuit u <;> rfl) hres

/-- `valUnframeWord` decodes `NearMaxCircuitAndLinearBounds.bmPairWord x w` into `(x, w)`. -/
theorem bmPairWord_unframe (x w : Word) :
    valUnframeWord (wordToVal (NearMaxCircuitAndLinearBounds.bmPairWord x w)) =
      .cons .nil (.cons (wordToVal x) (wordToVal w)) := by
  have heq : NearMaxCircuitAndLinearBounds.bmPairWord x w =
      SanthanamMA1LowerBound.frameWord x ++ w := by
    simp [NearMaxCircuitAndLinearBounds.bmPairWord, SanthanamMA1LowerBound.frameWord,
      OracleCircuit.unary, SATCertificate.unary, List.append_assoc]
  rw [heq, valUnframeWord_word, SanthanamMA1LowerBound.unframeWord_frameWord]; rfl

private theorem list_drop_min_length {α : Type} (xs : List α) (n : Nat) :
    xs.drop (min n xs.length) = xs.drop n := by
  by_cases h : n ≤ xs.length
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right (Nat.le_of_not_le h), List.drop_of_length_le (Nat.le_refl _),
      List.drop_of_length_le (Nat.le_of_not_le h)]

private theorem valSanthanamCheck_bmPair (k : Nat) (isEasy : Bool) (b : Bool) (y u r : Word) :
    valSanthanamCheck k isEasy
        (wordToVal (NearMaxCircuitAndLinearBounds.bmPairWord (b :: y)
          (NearMaxCircuitAndLinearBounds.bmPairWord u r))) =
      boolToVal (if isEasy then SanthanamMA1LowerBound.santhanamEasyCheck k b y u r
        else SanthanamMA1LowerBound.santhanamHardCheck k b y u r) := by
  dsimp only [valSanthanamCheck]
  rw [bmPairWord_unframe]; dsimp only [valFst, valSnd]
  rw [bmPairWord_unframe]; dsimp only [wordToVal, valFst, valSnd]
  have hmr_eq : valNatMul (.cons (natToVal SanthanamMA1LowerBound.santhanamCoinConst)
      (valNatPowConst (SanthanamMA1LowerBound.santhanamCoinExp k)
        (valNatSucc (valListLen (wordToVal y))))) =
      natToVal (SanthanamMA1LowerBound.santhanamCoinLen k y.length) := by
    rw [valListLen_eq, valSpineLen_wordToVal, valNatSucc_nat, valNatPowConst_nat, valNatMul_nat]; rfl
  cases isEasy with
  | true =>
      cases b with
      | false =>
          simp only [boolToVal, ↓reduceIte, SanthanamMA1LowerBound.santhanamEasyCheck,
            Bool.false_eq_true]
      | true =>
          simp only [boolToVal, ↓reduceIte, SanthanamMA1LowerBound.santhanamEasyCheck,
            SanthanamMA1LowerBound.santhanamSwitchVerifier]
          rw [valParseCircuit_word]
          cases hpu : OracleCircuit.parse u with
          | none => rfl
          | some C =>
              dsimp only [optToVal, valSanthanamEasyBody, valFst, valSnd]
              rw [hmr_eq, valReplicateBy_nil, valSpineLen_wordToVal, cons_nil_unaryVal,
                valUnaryPow_unary, valPrefixVarCount_unary]
              dsimp only [valFst]
              rw [valListLen_eq, valSpineLen_unaryVal, valListLen_eq, valSpineLen_wordToVal, valNatLe_nat]
              by_cases hm : KannanTheorem.prefixVarCount ((y.length + 1) ^ (k + 1)) ≤ y.length
              · simp only [hm, decide_true, ↓reduceIte, boolToVal]
                rw [valTakeBy_word, valSpineLen_unaryVal, valKannanRootQuery_eq,
                  valListLen_eq, valSpineLen_wordToVal, valNatSucc_nat, valNatPowConst_nat,
                  valNatMul_nat, valNatSub_nat, valUnaryOfNatBounded_nat, valSpineLen_wordToVal,
                  valDropBy_word, valSpineLen_unaryVal, list_drop_min_length,
                  valEvalPure_circuit, valShamirSelfCheck_eq, valAnd_bool]; rfl
              · simp only [hm, decide_false, ↓reduceIte, boolToVal]
  | false =>
      cases b with
      | true =>
          simp only [boolToVal, valNot, ↓reduceIte, SanthanamMA1LowerBound.santhanamHardCheck,
            Bool.not_true, Bool.false_eq_true]
      | false =>
          simp only [boolToVal, valNot, Bool.false_eq_true, ↓reduceIte,
            SanthanamMA1LowerBound.santhanamHardCheck, Bool.not_false,
            SanthanamMA1LowerBound.santhanamSwitchVerifier]
          rw [valParseCircuit_word]
          cases hpu : OracleCircuit.parse u with
          | none => rfl
          | some C =>
              dsimp only [boolToVal, valTrue, optToVal, valSanthanamHardBody, valFst, valSnd]
              rw [hmr_eq, valListLen_eq, valSpineLen_wordToVal, valSanthanamUnpadLen_nat,
                valUnaryOfNatBounded_nat, valSpineLen_wordToVal,
                Nat.min_eq_left (SanthanamMA1LowerBound.santhanamUnpadLen_le y.length),
                valTakeBy_word, valSpineLen_unaryVal,
                valListLen_eq, valSpineLen_wordToVal, valNatSucc_nat, valNatPowConst_nat,
                valNatMul_nat, valNatSub_nat, valUnaryOfNatBounded_nat, valSpineLen_wordToVal,
                valDropBy_word, valSpineLen_unaryVal, list_drop_min_length,
                valEvalPure_circuit, valShamirSelfCheck_eq, valAnd_bool]; rfl

/-- Boolean projection of a `Val` (`false` on `.nil`, `true` on any `.cons`). -/
def valNonNilBool : Val → Bool
  | .nil => false
  | .cons _ _ => true

/-- Double `valNot` normalizes any `Val` to `boolToVal (valNonNilBool v)`. -/
theorem valNot_valNot_eq_bool (v : Val) :
    valNot (valNot v) = boolToVal (valNonNilBool v) := by
  cases v <;> rfl

private theorem inBM_MA_Advice1_of_amSelfCheck {L : Word → Bool}
    {Check : Bool → Word → Word → Word → Bool} {a : Nat → Bool} {cw kw cr kr : Nat}
    (hspec : ObliviousSymmetricKannan.AMSelfCheckSpec L Check a cw kw cr kr)
    {vVal : Val → Val} (hvp : ValPolyComp vVal)
    (heq : ∀ b y u r, vVal (wordToVal (NearMaxCircuitAndLinearBounds.bmPairWord (b :: y)
      (NearMaxCircuitAndLinearBounds.bmPairWord u r))) = boolToVal (Check b y u r)) :
    NearMaxCircuitAndLinearBounds.InBM_MA_Advice1 L := by
  have hvp' : ValPolyComp (fun w => valNot (valNot (vVal w))) :=
    vp_comp vp_valNot (vp_comp vp_valNot hvp)
  obtain ⟨p, cp, kp, hp_eval⟩ := valPolyComp_to_bm hvp'
    (fun w => valNot_valNot_eq_bool (vVal (wordToVal w)))
  let C_w := 2 * (cw + 1) + cr + 7
  let K_w := max (max kw kr) 1
  let ct := cp * C_w ^ kp
  let kt := kp * K_w
  refine ⟨p, fun n => a (n + 1), cw, kw, cr, kr, ct, kt, fun x => ?_⟩
  have hbm : ∀ u r : Word, u.length ≤ cw * (x.length + 1) ^ kw → r.length = cr * (x.length + 1) ^ kr →
      (BinaryMachine.evaluate p (NearMaxCircuitAndLinearBounds.bmPairWord (a (x.length + 1) :: x)
        (NearMaxCircuitAndLinearBounds.bmPairWord u r)) (ct * (x.length + 1) ^ kt) == some true) =
        Check (a (x.length + 1)) x u r := by
    intro u r hu hr
    let w := NearMaxCircuitAndLinearBounds.bmPairWord (a (x.length + 1) :: x)
      (NearMaxCircuitAndLinearBounds.bmPairWord u r)
    have hx1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hlen_w : w.length + 1 ≤ C_w * (x.length + 1) ^ K_w := by
      have hw : w.length = (x.length + 2) + (x.length + 1) + ((u.length + 1) + u.length + r.length) := by
        simp [w, NearMaxCircuitAndLinearBounds.bmPairWord, OracleCircuit.unary_length,
          List.length_append, List.length_cons]
        omega
      have h1 : x.length + 1 ≤ (x.length + 1) ^ K_w :=
        Nat.le_self_pow (by dsimp only [K_w]; omega) _
      have h2 : (x.length + 1) ^ kw ≤ (x.length + 1) ^ K_w :=
        Nat.pow_le_pow_right hx1 (le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
      have h3 : (x.length + 1) ^ kr ≤ (x.length + 1) ^ K_w :=
        Nat.pow_le_pow_right hx1 (le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
      have h4 : 1 ≤ (x.length + 1) ^ K_w := Nat.one_le_pow _ _ hx1
      have hu' : u.length ≤ cw * (x.length + 1) ^ K_w := Nat.le_trans hu (Nat.mul_le_mul_left _ h2)
      have hr' : r.length ≤ cr * (x.length + 1) ^ K_w := by rw [hr]; exact Nat.mul_le_mul_left _ h3
      dsimp only [C_w]; rw [Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.add_mul]; omega
    have hclk : cp * (w.length + 1) ^ kp ≤ ct * (x.length + 1) ^ kt := by
      calc cp * (w.length + 1) ^ kp
          ≤ cp * (C_w * (x.length + 1) ^ K_w) ^ kp := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlen_w _)
        _ = cp * C_w ^ kp * (x.length + 1) ^ (K_w * kp) := by rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]
        _ = ct * (x.length + 1) ^ kt := by rw [Nat.mul_comm K_w kp]
    have hev := bm_evaluate_mono p w (hp_eval w) hclk
    rw [hev]; dsimp only [w]; rw [heq]
    cases Check (a (x.length + 1)) x u r <;> rfl
  obtain ⟨hc, hs⟩ := hspec x
  refine ⟨fun hx => ?_, fun hx u hu => ?_⟩
  · obtain ⟨u, hu, hcnt⟩ := hc hx
    refine ⟨u, hu, ?_⟩
    have hfilt : ((ConstructiveKarpLipton.wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r =>
          BinaryMachine.evaluate p (NearMaxCircuitAndLinearBounds.bmPairWord (a (x.length + 1) :: x)
            (NearMaxCircuitAndLinearBounds.bmPairWord u r)) (ct * (x.length + 1) ^ kt) == some true) =
        ((ConstructiveKarpLipton.wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r =>
          Check (a (x.length + 1)) x u r) :=
      List.filter_congr fun r hr => hbm u r hu ((ConstructiveKarpLipton.mem_wordsOfLen_iff _ r).mp hr)
    dsimp only; rw [hfilt]; exact hcnt
  · have hfilt : ((ConstructiveKarpLipton.wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r =>
          BinaryMachine.evaluate p (NearMaxCircuitAndLinearBounds.bmPairWord (a (x.length + 1) :: x)
            (NearMaxCircuitAndLinearBounds.bmPairWord u r)) (ct * (x.length + 1) ^ kt) == some true) =
        ((ConstructiveKarpLipton.wordsOfLen (cr * (x.length + 1) ^ kr)).filter fun r =>
          Check (a (x.length + 1)) x u r) :=
      List.filter_congr fun r hr => hbm u r hu ((ConstructiveKarpLipton.mem_wordsOfLen_iff _ r).mp hr)
    dsimp only; rw [hfilt]; exact hs hx u hu

private theorem kannanSlice_not_inFixedPolySize (k : Nat) :
    ¬ SanthanamMA1LowerBound.InFixedPolySize (SanthanamMA1LowerBound.kannanSlice k) k := by
  rintro ⟨c, hc⟩
  let n := max c (2 ^ (k + 7))
  obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hc n
  let S := (n + 1) ^ (k + 1)
  let m := KannanTheorem.prefixVarCount S
  have hpre : m ≤ n := by
    simpa only [m, S, Nat.one_mul, Nat.add_assoc] using
      KannanTheorem.prefixVarCount_poly_le_of_ge 1 (k + 1)
        (by simpa only [show 1 + (k + 1) + 5 = k + 7 by omega] using Nat.le_max_right c (2 ^ (k + 7)))
  let tail := List.replicate (n - m) false
  let C' := ObliviousSymmetricKannan.hardwireTail m tail C
  have hS_pos : S + 1 ≤ 2 ^ m := (KannanTheorem.prefixVarCount_spec S).1
  have hnot_cov : ConstructiveKarpLipton.firstHardTable m S ∉
      ConstructiveKarpLipton.coveredTables m S :=
    (ConstructiveKarpLipton.firstHardTable_spec hS_pos).2.1
  have hC'_len : (OracleCircuit.encode C').length ≤ S := by
    calc (OracleCircuit.encode C').length
        ≤ (OracleCircuit.encode C).length :=
          ObliviousSymmetricKannan.encode_hardwireTail_length_le tail (hCvc ▸ hpre)
      _ ≤ c * (n + 1) ^ k := hClen
      _ ≤ (n + 1) * (n + 1) ^ k :=
          Nat.mul_le_mul_right _ (le_trans (Nat.le_max_left c _) (Nat.le_succ n))
      _ = S := by rw [Nat.mul_comm, ← Nat.pow_succ]
  have hC'_ev : ∀ z : Word, z.length = m →
      ConstructiveKarpLipton.evalPure C' z =
        ConstructiveKarpLipton.evalTable m (ConstructiveKarpLipton.firstHardTable m S) z := by
    intro z hz
    rw [ObliviousSymmetricKannan.evalPure_hardwireTail tail C hz]
    have hzt : (z ++ tail).length = n := by
      rw [List.length_append, List.length_replicate, hz]; exact Nat.add_sub_of_le hpre
    rw [hCev (z ++ tail) hzt]
    dsimp only [SanthanamMA1LowerBound.kannanSlice]
    rw [hzt]; simp only [S, m, hpre, ↓reduceIte, List.take_left' hz]
  have htab : ConstructiveKarpLipton.circuitTable m C' = ConstructiveKarpLipton.firstHardTable m S := by
    calc ConstructiveKarpLipton.circuitTable m C'
        = (ConstructiveKarpLipton.wordsOfLen m).map
            (ConstructiveKarpLipton.evalTable m (ConstructiveKarpLipton.firstHardTable m S)) :=
          List.map_congr_left fun z hz => hC'_ev z ((ConstructiveKarpLipton.mem_wordsOfLen_iff m z).mp hz)
      _ = ConstructiveKarpLipton.firstHardTable m S :=
          ConstructiveKarpLipton.map_evalTable_eq_of_length (ConstructiveKarpLipton.firstHardTable_spec hS_pos).1
  exact hnot_cov ((ConstructiveKarpLipton.mem_coveredTables_iff m S _).mpr
    ⟨C', hC'_len, ObliviousSymmetricKannan.hardwireTail_wellFormed hCwf, rfl, htab⟩)

private def maxMinCircuitSize (L : Word → Bool) : Nat → Nat
  | 0 => 1
  | m + 1 => max (maxMinCircuitSize L m) (SanthanamMA1LowerBound.minCircuitSize L m)

private theorem one_le_maxMinCircuitSize (L : Word → Bool) (n : Nat) :
    1 ≤ maxMinCircuitSize L n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact le_trans ih (Nat.le_max_left _ _)

private theorem minCircuitSize_le_maxMin (L : Word → Bool) {m n : Nat} (h : m < n) :
    SanthanamMA1LowerBound.minCircuitSize L m ≤ maxMinCircuitSize L n := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero m)
  | succ n ih =>
      by_cases hm : m = n
      · subst hm; exact Nat.le_max_right _ _
      · exact le_trans (ih (by omega)) (Nat.le_max_left _ _)

/-- Strict exponential growth `m < 2 ^ m` for every natural number `m`. -/
theorem lt_two_pow_self (m : Nat) : m < 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
      have hp : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      rw [Nat.pow_succ]; omega

private theorem santhanamHardSlice_not_inFixedPolySize (k : Nat)
    (hHard : ¬ ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF) :
    ¬ SanthanamMA1LowerBound.InFixedPolySize (SanthanamMA1LowerBound.santhanamHardSlice k) k := by
  rintro ⟨c, hc⟩
  let M_lo := max (3 ^ (k + 4)) (c * 3 ^ k + 1)
  have hex_m : ∃ m : Nat, M_lo ≤ m ∧
      ¬ ConstructiveKarpLipton.HasCircuitOfBitSize SanthanamMA1LowerBound.tvQBF m ((m + 1) ^ (k + 5)) := by
    by_cases h : ∃ m : Nat, M_lo ≤ m ∧
        ¬ ConstructiveKarpLipton.HasCircuitOfBitSize SanthanamMA1LowerBound.tvQBF m ((m + 1) ^ (k + 5))
    · exact h
    · refine False.elim (hHard ?_)
      let C_fin := maxMinCircuitSize SanthanamMA1LowerBound.tvQBF M_lo
      refine ⟨C_fin, k + 5, fun m => ?_⟩
      by_cases hm : M_lo ≤ m
      · obtain ⟨C, hClen, hCs⟩ := Classical.not_not.mp (fun hn => h ⟨m, hm, hn⟩)
        exact ⟨C, le_trans hClen (by
          calc (m + 1) ^ (k + 5) = 1 * (m + 1) ^ (k + 5) := (Nat.one_mul _).symm
            _ ≤ C_fin * (m + 1) ^ (k + 5) :=
                Nat.mul_le_mul_right _ (one_le_maxMinCircuitSize _ _)), hCs⟩
      · obtain ⟨C, hClen, hCs⟩ := SanthanamMA1LowerBound.minCircuitSize_has SanthanamMA1LowerBound.tvQBF m
        have h1p : 1 ≤ (m + 1) ^ (k + 5) := Nat.one_le_pow (k + 5) (m + 1) (Nat.succ_pos m)
        exact ⟨C, le_trans hClen (le_trans (minCircuitSize_le_maxMin _ (Nat.lt_of_not_le hm))
          (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left C_fin h1p)), hCs⟩
  obtain ⟨m, hm_ge, hm_hard⟩ := hex_m
  have hm_lo : 3 ^ (k + 4) ≤ m + 1 :=
    le_trans (Nat.le_max_left _ _) (le_trans hm_ge (Nat.le_succ m))
  have hc_lo : c * 3 ^ k ≤ m := by have h1 : c * 3 ^ k + 1 ≤ M_lo := Nat.le_max_right _ _; omega
  have hms_gt : (m + 1) ^ (k + 5) < SanthanamMA1LowerBound.minCircuitSize SanthanamMA1LowerBound.tvQBF m :=
    SanthanamMA1LowerBound.lt_minCircuitSize_of_not hm_hard
  let ms := SanthanamMA1LowerBound.minCircuitSize SanthanamMA1LowerBound.tvQBF m
  let B := m + ms
  have hB_ok : SanthanamMA1LowerBound.santhanamPadPred k m ms B = true := by
    have hm_lt : m < 2 ^ B := lt_of_lt_of_le (lt_two_pow_self m)
      (Nat.pow_le_pow_right (by decide) (Nat.le_add_right m ms))
    have hms_le : ms ≤ (2 ^ B + m + 1) ^ (k + 4) := by
      have h1 : ms < 2 ^ ms := lt_two_pow_self ms
      have h2 : 2 ^ ms ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) (Nat.le_add_left ms m)
      have h3 : 2 ^ B + m + 1 ≤ (2 ^ B + m + 1) ^ (k + 4) :=
        Nat.le_self_pow (by omega : k + 4 ≠ 0) _
      omega
    simp only [SanthanamMA1LowerBound.santhanamPadPred, hm_lt, hms_le, decide_true, Bool.and_self]
  let t := SanthanamMA1LowerBound.santhanamHardTargetExp k m
  have hspec := SanthanamMA1LowerBound.findMinRec_spec (SanthanamMA1LowerBound.santhanamPadPred k m ms) B
  have ht_ok : SanthanamMA1LowerBound.santhanamPadPred k m ms t = true :=
    hspec.2.1 ⟨B, Nat.le_refl B, hB_ok⟩
  simp only [SanthanamMA1LowerBound.santhanamPadPred, Bool.and_eq_true, decide_eq_true_eq] at ht_ok
  have hm_pos : 1 ≤ m := by
    have h3 : 81 ≤ 3 ^ (k + 4) := le_trans (by decide : 81 ≤ 3 ^ 4)
      (Nat.pow_le_pow_right (by decide) (by omega))
    omega
  have ht_pos : 0 < t := by
    by_cases ht0 : t = 0
    · have := ht_ok.1; rw [ht0, Nat.pow_zero] at this; omega
    · exact Nat.pos_of_ne_zero ht0
  have hm_lt_pred : m < 2 ^ (t - 1) := by
    by_cases hle : 2 ^ (t - 1) ≤ m
    · have hpow_t : 2 ^ t = 2 * 2 ^ (t - 1) := by
        conv_lhs => rw [show t = t - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
      have hsum : 2 ^ t + m + 1 ≤ 3 * (m + 1) := by omega
      have hpow_3 : (2 ^ t + m + 1) ^ (k + 4) ≤ (m + 1) ^ (k + 5) := by
        calc (2 ^ t + m + 1) ^ (k + 4) ≤ (3 * (m + 1)) ^ (k + 4) := Nat.pow_le_pow_left hsum _
          _ = 3 ^ (k + 4) * (m + 1) ^ (k + 4) := by rw [Nat.mul_pow]
          _ ≤ (m + 1) * (m + 1) ^ (k + 4) := Nat.mul_le_mul_right _ hm_lo
          _ = (m + 1) ^ (k + 5) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      exact absurd (le_trans ht_ok.2 hpow_3) (Nat.not_le_of_lt hms_gt)
    · exact Nat.lt_of_not_le hle
  have hpred_gt : (2 ^ (t - 1) + m + 1) ^ (k + 4) < ms := by
    have hpf : SanthanamMA1LowerBound.santhanamPadPred k m ms (t - 1) = false := by
      cases hb : SanthanamMA1LowerBound.santhanamPadPred k m ms (t - 1) with
      | false => rfl
      | true =>
          have hle' := hspec.2.2 (t - 1)
            (Nat.le_of_lt (lt_of_lt_of_le (Nat.sub_lt ht_pos Nat.zero_lt_one) hspec.1)) hb
          dsimp only [t, ms, B, SanthanamMA1LowerBound.santhanamHardTargetExp] at ht_pos hle'
          omega
    simp only [SanthanamMA1LowerBound.santhanamPadPred, hm_lt_pred, decide_true, Bool.true_and,
      decide_eq_false_iff_not] at hpf
    exact Nat.lt_of_not_le hpf
  let N := SanthanamMA1LowerBound.santhanamHardTargetLen k m
  have hunpad : SanthanamMA1LowerBound.santhanamUnpadLen N = m :=
    SanthanamMA1LowerBound.santhanamUnpadLen_pad ht_ok.1
  have hgood : SanthanamMA1LowerBound.santhanamGoodPad k N = true := by
    simp only [SanthanamMA1LowerBound.santhanamGoodPad, hunpad, decide_eq_true_eq]; exact ht_ok.2
  obtain ⟨C, hClen, hCwf, hCvc, hCev⟩ := hc N
  let tail := List.replicate (N - m) false
  let C' := ObliviousSymmetricKannan.hardwireTail m tail C
  have hm_le_N : m ≤ N := Nat.le_add_left m (2 ^ t)
  have hC'_ev : ∀ z : Word, z.length = m →
      ConstructiveKarpLipton.evalPure C' z = SanthanamMA1LowerBound.tvQBF z := by
    intro z hz
    rw [ObliviousSymmetricKannan.evalPure_hardwireTail tail C hz]
    have hzt : (z ++ tail).length = N := by
      rw [List.length_append, List.length_replicate, hz]; exact Nat.add_sub_of_le hm_le_N
    rw [hCev (z ++ tail) hzt]
    simp only [SanthanamMA1LowerBound.santhanamHardSlice, hzt, hgood, ↓reduceIte, hunpad,
      List.take_left' hz]
  have hms_le_C : ms ≤ c * (N + 1) ^ k :=
    le_trans (SanthanamMA1LowerBound.minCircuitSize_le_of_has
      ⟨C', le_trans (ObliviousSymmetricKannan.encode_hardwireTail_length_le tail (hCvc ▸ hm_le_N)) hClen,
        ObliviousSymmetricKannan.hardwireTail_wellFormed hCwf, rfl, hC'_ev⟩) (Nat.le_refl _)
  have hN1 : N + 1 ≤ 3 * (2 ^ (t - 1) + m + 1) := by
    have hpow_t : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [show t = t - 1 + 1 by omega, Nat.pow_succ, Nat.mul_comm]
    change 2 ^ t + m + 1 ≤ 3 * (2 ^ (t - 1) + m + 1); omega
  have hbase_le : c * (N + 1) ^ k ≤ (2 ^ (t - 1) + m + 1) ^ (k + 4) := by
    have h1 : 1 ≤ 2 ^ (t - 1) + m + 1 := Nat.succ_pos _
    calc c * (N + 1) ^ k
        ≤ c * (3 * (2 ^ (t - 1) + m + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hN1 k)
      _ = (c * 3 ^ k) * (2 ^ (t - 1) + m + 1) ^ k := by rw [Nat.mul_pow, Nat.mul_assoc]
      _ ≤ (2 ^ (t - 1) + m + 1) * (2 ^ (t - 1) + m + 1) ^ k :=
          Nat.mul_le_mul_right _ (by omega)
      _ = (2 ^ (t - 1) + m + 1) ^ (k + 1) := by rw [Nat.mul_comm, ← Nat.pow_succ]
      _ ≤ (2 ^ (t - 1) + m + 1) ^ (k + 4) := Nat.pow_le_pow_right h1 (by omega)
  exact absurd (le_trans hms_le_C hbase_le) (Nat.not_le_of_lt hpred_gt)

/-- **Unconditional Clocked `MA / 1` Superpolynomial Circuit Lower Bound (`0` hypotheses):**
For every polynomial degree `k`, there exists a language `L` in uniform clocked
`NearMaxCircuitAndLinearBounds.InBM_MA_Advice1` (`BinaryMachine` verifier with polynomial
witness/randomness/clock bounds and `1` bit of advice) that has no `OracleCircuit` family
of bit-size `O(n ^ k)`. -/
theorem santhanam_inBM_ma_advice1_lower_bound (k : Nat) :
    ∃ L : Word → Bool,
      NearMaxCircuitAndLinearBounds.InBM_MA_Advice1 L ∧
      ¬ SanthanamMA1LowerBound.InFixedPolySize L k := by
  by_cases hEasy : ConstructiveKarpLipton.InPPoly SanthanamMA1LowerBound.tvQBF
  · obtain ⟨c₁, k₁, hspec⟩ := SanthanamMA1LowerBound.santhanam_easy_amSelfCheckSpec k hEasy
    refine ⟨SanthanamMA1LowerBound.kannanSlice k,
      inBM_MA_Advice1_of_amSelfCheck hspec (vp_valSanthanamCheck k true)
        (fun b y u r => valSanthanamCheck_bmPair k true b y u r),
      kannanSlice_not_inFixedPolySize k⟩
  · refine ⟨SanthanamMA1LowerBound.santhanamHardSlice k,
      inBM_MA_Advice1_of_amSelfCheck (SanthanamMA1LowerBound.santhanam_hard_amSelfCheckSpec k)
        (vp_valSanthanamCheck k false) (fun b y u r => valSanthanamCheck_bmPair k false b y u r),
      santhanamHardSlice_not_inFixedPolySize k hEasy⟩

/-- **Unconditional Clocked `E^{prMA} / 1` Superpolynomial Circuit Lower Bound (`0` hypotheses):**
Immediate lift of `santhanam_inBM_ma_advice1_lower_bound` into clocked uniform
`NearMaxCircuitAndLinearBounds.InBM_ExpPrMA_Advice1`. -/
theorem santhanam_inBM_expPrMA_advice1_lower_bound (k : Nat) :
    ∃ L : Word → Bool,
      NearMaxCircuitAndLinearBounds.InBM_ExpPrMA_Advice1 L ∧
      ¬ SanthanamMA1LowerBound.InFixedPolySize L k := by
  obtain ⟨L, hMA, hHard⟩ := santhanam_inBM_ma_advice1_lower_bound k
  exact ⟨L, NearMaxCircuitAndLinearBounds.inBM_MA_Advice1_implies_inBM_ExpPrMA_Advice1 hMA, hHard⟩

end SanthanamBM_MA1

end PNP.UniformEPrMANearMaxSynth
