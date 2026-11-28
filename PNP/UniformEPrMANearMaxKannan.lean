import PNP.UniformEPrMANearMaxCheck

/-!
# Uniform Shamir Self-Check Execution, Kannan QBF Reduction, and Santhanam Switch Compilation

This module completes the `Val`-level polynomial-time and single-exponential-time compilation
chain needed to ground `NearMaxCircuitAndLinearBounds.KannanShamirBMRealizable` and the
clocked `MA / 1` and exponential-hierarchy lower bounds in concrete `BinaryMachine` and
`OracleTapeMachine` programs:

1. **Circuit-backed Shamir self-check execution (`ShamirCircuitExec`)**:
   Compiles `SanthanamMA1LowerBound.readPolyFromOracle` (instantiated with
   `ConstructiveKarpLipton.evalPure C`), `shamirLoopCheck`, `shamirCheckWithOracle`, and
   `shamirSelfCheck` into `ValPolyComp`, culminating in `shamirCircuitVerifier_valPolyComp`
   on `bmPairWord q (bmPairWord u r)`.
2. **Formula serialization and exponential unary doubling (`FormulaEncodeAndExp`)**:
   Compiles `SATCertificate.encodeBody` and `SelfReduciblePSPACE.encodeQBF` via `valTreeRec`
   with bounded unary variable indices, and proves `valExpUnaryPair_valExpComp` constructing
   `(unaryVal (2 ^ |x| - 1), wordToVal x)` in single-exponential `EvalExpr` cost.
3. **Kannan QBF formula-building primitives (`KannanQBFComp`)**:
   Compiles `KannanTheorem.prefixVarCount`, proves exact binary index/lookup identities for
   `ConstructiveKarpLipton.wordsOfLen` and `wordIndex`, and compiles the propositional
   formula builders (`valFExactOneStride`, `valFEqConstRange`, `valFRippleAdd`,
   `valFCmpConstLe`, `valFLexLt`, `valMapFormulaVars`) into `ValPolyComp`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.UniformEPrMANearMaxKannan

open PNP.UniformEPrMANearMaxVM
open PNP.UniformEPrMANearMaxCore
open PNP.UniformEPrMANearMaxShamir
open PNP.UniformEPrMANearMaxCheck

/-! ## Section 1: Circuit-Backed Shamir Self-Check Execution -/

section ShamirCircuitExec

private def unaryBoundStep (a : Val) : Val :=
  let ac := valFst (valSnd a); let lim := valSnd (valSnd a)
  let cur := valFst ac; let u := valSnd ac
  match valNatLt (.cons cur lim) with
  | .nil => ac
  | .cons _ _ => .cons (valNatSucc cur) (.cons .nil u)

/-- Build `unaryVal idx` in `ValPolyComp` when `idx ≤ valSpineLen boundU`. -/
def valUnaryOfNatBounded (boundU idx : Val) : Val :=
  valSnd (valFoldAux unaryBoundStep boundU (.cons .nil .nil) idx)

/-- `valUnaryOfNatBounded boundU (natToVal idx)` equals `unaryVal (min idx (valSpineLen boundU))`. -/
theorem valUnaryOfNatBounded_nat (boundU : Val) (idx : Nat) :
    valUnaryOfNatBounded boundU (natToVal idx) = unaryVal (min idx (valSpineLen boundU)) := by
  have hgen : ∀ (u : Val) (k : Nat),
      valSnd (valFoldAux unaryBoundStep u (.cons (natToVal k) (unaryVal k)) (natToVal idx)) =
      unaryVal (if k ≤ idx then min idx (k + valSpineLen u) else k) := by
    intro u; induction u with
    | nil =>
        intro k; simp only [valFoldAux, valSnd, valSpineLen, Nat.add_zero]
        by_cases hk : k ≤ idx
        · simp [hk, Nat.min_eq_right hk]
        · simp [hk]
    | cons _ t _ iht =>
        intro k
        change valSnd (valFoldAux unaryBoundStep t
          (match valNatLt (.cons (natToVal k) (natToVal idx)) with
           | .nil => .cons (natToVal k) (unaryVal k)
           | .cons _ _ => .cons (valNatSucc (natToVal k)) (.cons .nil (unaryVal k)))
          (natToVal idx)) = _
        rw [valNatLt_nat]
        by_cases hlt : k < idx
        · simp only [hlt, decide_true, boolToVal, valNatSucc_nat]
          have h1 := iht (k + 1)
          have hu1 : Val.cons .nil (unaryVal k) = unaryVal (k + 1) := rfl
          rw [hu1, h1]; congr 1
          have hle1 : k ≤ idx := by omega
          have hle2 : k + 1 ≤ idx := by omega
          simp only [hle1, hle2, ↓reduceIte, valSpineLen]; omega
        · simp only [hlt, decide_false, boolToVal]
          have h1 := iht k
          rw [h1]; congr 1
          by_cases heq : k = idx
          · subst heq; simp [valSpineLen]
          · have hnot : ¬ k ≤ idx := by omega
            simp [hnot]
  have h0 := hgen boundU 0
  simpa only [valUnaryOfNatBounded, natToVal_zero, unaryVal, Nat.zero_le, ↓reduceIte, Nat.zero_add] using h0

/-- `valUnaryOfNatBounded` is `ValPolyComp` on pairs `.cons boundU idx`. -/
theorem vp_valUnaryOfNatBounded :
    ValPolyComp (fun p => valUnaryOfNatBounded (valFst p) (valSnd p)) := by
  have hstep : ValPolyComp unaryBoundStep :=
    vp_ite (vp_map2 vp_valNatLt (vp_fstOf vp_p2) vp_t2)
      (vp_pair (vp_comp vp_valNatSucc (vp_fstOf vp_p2)) (vp_pair (vp_const .nil) (vp_sndOf vp_p2)))
      vp_p2
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound unaryBoundStep xs acc ctx (32 * encSize (.cons xs (.cons acc ctx)) + 32) := by
    intro xs acc ctx
    set S := encSize (.cons xs (.cons acc ctx))
    have hgen : ∀ (ys ac : Val) (M : Nat), encSize ac ≤ M →
        valSpineLen (valFst ac) + 2 * valSpineLen ys ≤ 2 * S + 2 →
        encSize (valFst ac) ≤ 8 * S + 16 →
        encSize (valSnd ac) + 2 * valSpineLen ys + 8 * S + 24 ≤ M →
        valFoldBound unaryBoundStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M ha _ _ _; exact ha
      | cons _ t ihch iht =>
          clear ihch; intro ac M ha hlen hcur hM
          refine ⟨ha, ?_⟩
          have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
          have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
          change valFoldBound unaryBoundStep t
            (match valNatLt (.cons (valFst ac) ctx) with
             | .nil => ac
             | .cons _ _ => .cons (valNatSucc (valFst ac)) (.cons .nil (valSnd ac))) ctx M
          cases valNatLt (.cons (valFst ac) ctx) with
          | nil =>
              exact iht ac M ha (by simp [valSpineLen] at hlen; omega) hcur
                (by simp [valSpineLen] at hM; omega)
          | cons _ _ =>
              have hadd := valNatAdd_bits_and_len (valFst ac) (natToVal 1)
              have hlen1 : valSpineLen (natToVal 1) = 1 := by
                simp [natToVal, valSpineLen_wordToVal, natBits_pos (by decide : 0 < 1), natBits_zero]
              have hsz := encSize_of_valIsBits hadd.1
              simp only [valSpineLen] at hlen hM
              exact iht _ M (by dsimp only [valNatSucc, encSize]; omega)
                (by simp only [hF, valNatSucc]; omega)
                (by simp only [hF, valNatSucc]; omega)
                (by simp only [hS, encSize]; omega)
    have hacc : encSize acc ≤ S := by dsimp only [S, encSize]; omega
    have hsub : encSize (valFst acc) ≤ encSize acc ∧ encSize (valSnd acc) ≤ encSize acc := by
      cases acc with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
    have hsp1 := valSpineLen_le_encSize (valFst acc)
    have hsp2 := valSpineLen_le_encSize xs
    exact hgen xs acc (32 * S + 32) (by omega) (by dsimp only [S, encSize]; omega) (by omega)
      (by dsimp only [S, encSize]; omega)
  exact vp_sndOf (vp_fold hstep ⟨64, 1, by decide, fun x ac ct => by
    have hpos := encSize_pos (.cons x (.cons ac ct))
    simp only [Nat.pow_one]
    exact valFoldBound_mono (by omega) (hbd x ac ct)⟩ vp_fst (vp_const (.cons .nil .nil)) vp_snd)

private def readCoeffStep (a : Val) : Val :=
  let ac := valFst (valSnd a); let ctx := valSnd (valSnd a)
  let bIdxU := valFst ac; let bitsRev := valSnd ac
  let c := valFst ctx; let env := valFst (valSnd ctx)
  let stepIdx := valFst (valSnd (valSnd ctx)); let xs := valFst (valSnd (valSnd (valSnd ctx)))
  let cIdx := valSnd (valSnd (valSnd (valSnd ctx)))
  let q := valEncodeShamirPolyQuery env (.cons stepIdx (.cons xs (.cons cIdx (valListLen bIdxU))))
  .cons (.cons .nil bIdxU) (.cons (valEvalPure c q) bitsRev)

/-- Reconstruct one `GF(2^q)` coefficient `bitsToNat wLen (fun b => evalPure C ...)` in `Val`. -/
def valReadCoeffFromCircuit (c env stepIdx xs cIdx : Val) : Val :=
  let wLenU := valFst (valSnd (valSnd (valSnd env)))
  valStripHeadFalse (valSnd (valFoldAux readCoeffStep wLenU (.cons .nil .nil)
    (.cons c (.cons env (.cons stepIdx (.cons xs cIdx))))))

private theorem bitsToNat_eq_wordToNat_ofFn (w : Nat) (g : Nat → Bool) :
    SanthanamMA1LowerBound.bitsToNat w g =
      SanthanamMA1LowerBound.wordToNat ((List.range w).map g) := by
  induction w generalizing g with
  | zero => rfl
  | succ w ih =>
      rw [SanthanamMA1LowerBound.bitsToNat, List.range_succ_eq_map, List.map_cons, List.map_map,
        SanthanamMA1LowerBound.wordToNat, ih (fun j => g (j + 1))]
      rfl

/-- `valReadCoeffFromCircuit` agrees with `bitsToNat` over `evalPure C` queries. -/
theorem valReadCoeffFromCircuit_eq (C : OracleCircuit.Circuit) (padLen : Nat) (qs : List Bool)
    (f : FiniteSearch.Formula qs.length) (stepIdx : Nat) (xs : List Nat) (cIdx : Nat)
    (padLenU : Val) (hpadU : valSpineLen padLenU = padLen) :
    let env := .cons (wordToVal (SanthanamMA1LowerBound.frameWord (SelfReduciblePSPACE.encodeQBF qs f)))
      (.cons padLenU
        (.cons (natToVal (SanthanamMA1LowerBound.shamirOps qs).length)
          (.cons (unaryVal (SanthanamMA1LowerBound.shamirWordBits f))
            (.cons (natToVal (max 2 f.mass))
              (natToVal (SanthanamMA1LowerBound.shamirWordBits f))))))
    valReadCoeffFromCircuit (circuitToVal C) env (natToVal stepIdx) (listToVal natToVal xs) (natToVal cIdx) =
      natToVal (SanthanamMA1LowerBound.bitsToNat (SanthanamMA1LowerBound.shamirWordBits f) fun bIdx =>
        ConstructiveKarpLipton.evalPure C
          (SanthanamMA1LowerBound.encodeShamirQuery padLen qs f true stepIdx xs cIdx bIdx)) := by
  intro env
  let g : Nat → Bool := fun bIdx =>
    ConstructiveKarpLipton.evalPure C
      (SanthanamMA1LowerBound.encodeShamirQuery padLen qs f true stepIdx xs cIdx bIdx)
  let ctx := Val.cons (circuitToVal C)
    (.cons env (.cons (natToVal stepIdx) (.cons (listToVal natToVal xs) (natToVal cIdx))))
  have hgen : ∀ (u : Val) (k : Nat) (acc : Word),
      valSnd (valFoldAux readCoeffStep u (.cons (unaryVal k) (wordToVal acc)) ctx) =
      wordToVal ((((List.range (valSpineLen u)).map (fun j => g (k + j))).reverse) ++ acc) := by
    intro u; induction u with
    | nil => intro k acc; simp [valFoldAux, valSnd, valSpineLen]
    | cons _ t _ iht =>
        intro k acc
        change valSnd (valFoldAux readCoeffStep t
          (.cons (unaryVal (k + 1))
            (.cons (valEvalPure (circuitToVal C)
              (valEncodeShamirPolyQuery env
                (.cons (natToVal stepIdx) (.cons (listToVal natToVal xs)
                  (.cons (natToVal cIdx) (valListLen (unaryVal k)))))))
              (wordToVal acc))) ctx) = _
        rw [valListLen_eq, valSpineLen_unaryVal,
          valEncodeShamirPolyQuery_word padLen qs f stepIdx xs cIdx k padLenU hpadU,
          valEvalPure_circuit]
        have h1 := iht (k + 1) (g k :: acc)
        dsimp only [wordToVal, g] at h1 ⊢
        rw [h1]; congr 1
        simp only [valSpineLen, Nat.add_comm 1 (valSpineLen t), List.range_succ_eq_map,
          List.map_cons, List.map_map, List.reverse_cons, List.append_assoc, List.singleton_append,
          Nat.add_zero]
        have hfun : (fun j => g (k + 1 + j)) = (fun j => g (k + j)) ∘ Nat.succ := by
          ext j; simp only [Function.comp_def]; congr 1; omega
        rw [hfun]
  have h0 := hgen (unaryVal (SanthanamMA1LowerBound.shamirWordBits f)) 0 []
  simp only [unaryVal, wordToVal, valSpineLen_unaryVal, Nat.zero_add, List.append_nil] at h0
  dsimp only [valReadCoeffFromCircuit]
  have hwL : valFst (valSnd (valSnd (valSnd env))) = unaryVal (SanthanamMA1LowerBound.shamirWordBits f) := rfl
  rw [hwL]
  change valStripHeadFalse (valSnd (valFoldAux readCoeffStep
      (unaryVal (SanthanamMA1LowerBound.shamirWordBits f)) (.cons .nil .nil) ctx)) = _
  rw [h0, valStripHeadFalse_rev_word, ← bitsToNat_eq_wordToNat_ofFn]

private theorem bitLen_le_self (n : Nat) : SanthanamMA1LowerBound.bitLen n ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      by_cases h0 : n = 0
      · subst h0; simp [SanthanamMA1LowerBound.bitLen]
      · have hp : 0 < n := Nat.pos_of_ne_zero h0
        have hlt : n / 2 < n := Nat.div_lt_self hp (by decide)
        rw [SanthanamMA1LowerBound.bitLen_div_two hp]
        have := ih (n / 2) hlt; omega

/-- Generic fold-bound lemma for indexed map-to-list folds whose step pushes `item (valListLen idxU) ctx`
onto `rev` and increments `idxU` by `.cons .nil idxU`. -/
theorem vp_indexedPushFold {item : Val → Val} (hitem : ValPolyComp item) :
    ValPolyComp (fun a =>
      valFoldAux
        (fun s => .cons (.cons .nil (valFst (valFst (valSnd s))))
          (.cons (item (.cons (valListLen (valFst (valFst (valSnd s)))) (valSnd (valSnd s))))
            (valSnd (valFst (valSnd s)))))
        (valFst a) (.cons .nil .nil) (valSnd a)) := by
  let step : Val → Val := fun s =>
    .cons (.cons .nil (valFst (valFst (valSnd s))))
      (.cons (item (.cons (valListLen (valFst (valFst (valSnd s)))) (valSnd (valSnd s))))
        (valSnd (valFst (valSnd s))))
  have hstep : ValPolyComp step :=
    vp_pair (vp_pair (vp_const .nil) (vp_fstOf vp_p2))
      (vp_pair (vp_comp hitem (vp_pair (vp_comp vp_valListLen (vp_fstOf vp_p2)) vp_t2)) (vp_sndOf vp_p2))
  obtain ⟨cI, kI, hcI, hszI⟩ := valPolyComp_size_le hitem
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound step xs acc ctx
        ((cI + 8) * (7 * encSize (.cons xs (.cons acc ctx)) + 16) ^ (kI + 2)) := by
    intro xs acc ctx
    set S := encSize (.cons xs (.cons acc ctx))
    set B := 7 * S + 16
    have hS1 : 1 ≤ S := encSize_pos _
    have hB1 : 1 ≤ B := by dsimp only [B]; omega
    have hgen : ∀ (ys ac : Val) (M : Nat), encSize ac ≤ M →
        encSize (valFst ac) + 2 * valSpineLen ys + 2 ≤ 3 * S + 4 →
        encSize (valFst ac) + encSize (valSnd ac) +
          valSpineLen ys * (cI * B ^ kI + 4) + 4 ≤ M →
        valFoldBound step ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M ha _ _; exact ha
      | cons _ t ihch iht =>
          clear ihch; intro ac M ha hlen hM
          refine ⟨ha, ?_⟩
          have hctx_le : encSize ctx ≤ S := by dsimp only [S, encSize]; omega
          simp only [valSpineLen] at hlen hM
          rw [Nat.add_comm 1 (valSpineLen t), Nat.succ_mul (valSpineLen t)] at hM
          have hitem_le : encSize (item (.cons (valListLen (valFst ac)) ctx)) ≤ cI * B ^ kI := by
            exact Nat.le_trans (hszI _) (Nat.mul_le_mul_left cI (Nat.pow_le_pow_left
              (by
                have hsp : 2 * valSpineLen (valFst ac) ≤ encSize (valFst ac) := by
                  have hg : ∀ v : Val, 2 * valSpineLen v ≤ encSize v := fun v => by
                    induction v with
                    | nil => simp [valSpineLen, encSize]
                    | cons u w _ ihw =>
                        have hu := encSize_pos u; simp only [valSpineLen, encSize]; omega
                  exact hg _
                have h1 := encSize_natToVal (valSpineLen (valFst ac))
                have h2 := bitLen_le_self (valSpineLen (valFst ac))
                rw [valListLen_eq]; dsimp only [encSize, B]; omega) kI))
          have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
          have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
          change valFoldBound step t
            (.cons (.cons .nil (valFst ac))
              (.cons (item (.cons (valListLen (valFst ac)) ctx)) (valSnd ac))) ctx M
          exact iht _ M (by simp only [encSize]; omega) (by simp only [hF, encSize]; omega)
            (by simp only [hF, hS, encSize]; omega)
    have hsp := valSpineLen_le_encSize xs
    have hfc : encSize (valFst acc) + encSize (valSnd acc) ≤ encSize acc + 1 := by
      cases acc with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
    have hacc_le : encSize acc ≤ S := by dsimp only [S, encSize]; omega
    have hfa_le : encSize (valFst acc) ≤ S := by
      have : encSize (valFst acc) ≤ encSize acc := by
        cases acc with | nil => exact Nat.le_refl _ | cons _ _ => simp [valFst, encSize]; omega
      omega
    have hBk : 1 ≤ B ^ kI := Nat.one_le_pow kI B hB1
    have hB1k : B ≤ B ^ (kI + 1) := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left B hBk
    have hBk1 : B ^ (kI + 1) ≤ B ^ (kI + 2) := Nat.pow_le_pow_right hB1 (by omega)
    have hB_le : B ≤ B ^ (kI + 2) := Nat.le_trans hB1k hBk1
    have hmul : valSpineLen xs * (cI * B ^ kI + 4) ≤ (cI + 4) * B ^ (kI + 2) := by
      have h1 : valSpineLen xs ≤ B := by dsimp only [B, S, encSize]; omega
      have h2 := Nat.mul_le_mul_right (cI * B ^ kI + 4) h1
      have h3 : B * (cI * B ^ kI + 4) = cI * B ^ (kI + 1) + 4 * B := by rw [Nat.pow_succ]; ring
      nlinarith
    have hM : encSize (valFst acc) + encSize (valSnd acc) +
        valSpineLen xs * (cI * B ^ kI + 4) + 4 ≤ (cI + 8) * B ^ (kI + 2) := by
      have hBeq : B = 7 * S + 16 := rfl
      have h5 : (cI + 4) * B ^ (kI + 2) + 4 * B ^ (kI + 2) = (cI + 8) * B ^ (kI + 2) := by ring
      omega
    have haccM : encSize acc ≤ (cI + 8) * B ^ (kI + 2) := by
      have hBeq : B = 7 * S + 16 := rfl
      have : 1 * B ^ (kI + 2) ≤ (cI + 8) * B ^ (kI + 2) := Nat.mul_le_mul_right _ (by omega)
      omega
    exact hgen xs acc ((cI + 8) * B ^ (kI + 2)) haccM (by dsimp only [S, encSize]; omega) hM
  have hpoly : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ x ac ct : Val,
      valFoldBound step x ac ct (cM * encSize (.cons x (.cons ac ct)) ^ kM) := by
    refine ⟨(cI + 8) * 23 ^ (kI + 2), kI + 2, by
      have := Nat.one_le_pow (kI + 2) 23 (by decide); nlinarith, fun x ac ct => ?_⟩
    have hpos := encSize_pos (.cons x (.cons ac ct))
    have hle : 7 * encSize (.cons x (.cons ac ct)) + 16 ≤ 23 * encSize (.cons x (.cons ac ct)) := by omega
    have hp := Nat.pow_le_pow_left hle (kI + 2)
    rw [Nat.mul_pow] at hp
    exact valFoldBound_mono (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (cI + 8) hp) (hbd x ac ct)
  exact vp_fold hstep hpoly vp_fst (vp_const (.cons .nil .nil)) vp_snd

/-- `valReadCoeffFromCircuit` is `ValPolyComp`. -/
theorem vp_valReadCoeffFromCircuit :
    ValPolyComp (fun a =>
      valReadCoeffFromCircuit (valFst a) (valFst (valSnd a)) (valFst (valSnd (valSnd a)))
        (valFst (valSnd (valSnd (valSnd a)))) (valSnd (valSnd (valSnd (valSnd a))))) := by
  have hitem : ValPolyComp (fun p =>
      let bIdx := valFst p; let ctx := valSnd p
      let c := valFst ctx; let env := valFst (valSnd ctx)
      let stepIdx := valFst (valSnd (valSnd ctx)); let xs := valFst (valSnd (valSnd (valSnd ctx)))
      let cIdx := valSnd (valSnd (valSnd (valSnd ctx)))
      valEvalPure c (valEncodeShamirPolyQuery env (.cons stepIdx (.cons xs (.cons cIdx bIdx))))) :=
    vp_map2 vp_valEvalPure (vp_fstOf vp_snd)
      (vp_map2 vp_valEncodeShamirPolyQuery (vp_fstOf (vp_sndOf vp_snd))
        (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf vp_snd)))
          (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))))
            (vp_pair (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))) vp_fst))))
  have hcomp := vp_comp vp_valStripHeadFalse
    (vp_sndOf (vp_comp (vp_indexedPushFold hitem)
      (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2))))
        (vp_pair vp_fst (vp_pair vp_p2 (vp_pair vp_p3 (vp_pair vp_p4 vp_t4)))))))
  exact valPolyComp_congr (fun a => by
    dsimp only [valReadCoeffFromCircuit, valFst, valSnd]
    congr 2) hcomp

private def readPolyStep (a : Val) : Val :=
  let ac := valFst (valSnd a); let ctx := valSnd (valSnd a)
  let cIdxU := valFst ac; let rev := valSnd ac
  let c := valFst ctx; let env := valFst (valSnd ctx)
  let stepIdx := valFst (valSnd (valSnd ctx)); let xs := valSnd (valSnd (valSnd ctx))
  .cons (.cons .nil cIdxU)
    (.cons (valReadCoeffFromCircuit c env stepIdx xs (valListLen cIdxU)) rev)

/-- Read a degree-`≤ max 2 f.mass` polynomial from circuit `c` via `valReadCoeffFromCircuit`. -/
def valReadPolyFromCircuit (c env dU stepIdx xs : Val) : Val :=
  valRev (valSnd (valFoldAux readPolyStep (.cons .nil dU) (.cons .nil .nil)
    (.cons c (.cons env (.cons stepIdx xs)))))

/-- `valReadPolyFromCircuit` agrees with `SanthanamMA1LowerBound.readPolyFromOracle` for `evalPure C`. -/
theorem valReadPolyFromCircuit_eq (C : OracleCircuit.Circuit) (padLen : Nat) (qs : List Bool)
    (f : FiniteSearch.Formula qs.length) (stepIdx : Nat) (xs : List Nat)
    (padLenU : Val) (hpadU : valSpineLen padLenU = padLen) :
    let env := .cons (wordToVal (SanthanamMA1LowerBound.frameWord (SelfReduciblePSPACE.encodeQBF qs f)))
      (.cons padLenU
        (.cons (natToVal (SanthanamMA1LowerBound.shamirOps qs).length)
          (.cons (unaryVal (SanthanamMA1LowerBound.shamirWordBits f))
            (.cons (natToVal (max 2 f.mass))
              (natToVal (SanthanamMA1LowerBound.shamirWordBits f))))))
    valReadPolyFromCircuit (circuitToVal C) env (unaryVal (max 2 f.mass))
        (natToVal stepIdx) (listToVal natToVal xs) =
      listToVal natToVal (SanthanamMA1LowerBound.readPolyFromOracle padLen qs f stepIdx xs
        (ConstructiveKarpLipton.evalPure C)) := by
  intro env
  let coeffFn : Nat → Nat := fun cIdx =>
    SanthanamMA1LowerBound.bitsToNat (SanthanamMA1LowerBound.shamirWordBits f) fun bIdx =>
      ConstructiveKarpLipton.evalPure C
        (SanthanamMA1LowerBound.encodeShamirQuery padLen qs f true stepIdx xs cIdx bIdx)
  let ctx := Val.cons (circuitToVal C) (.cons env (.cons (natToVal stepIdx) (listToVal natToVal xs)))
  have hgen : ∀ (u : Val) (k : Nat) (acc : List Nat),
      valSnd (valFoldAux readPolyStep u (.cons (unaryVal k) (listToVal natToVal acc)) ctx) =
      listToVal natToVal ((((List.range (valSpineLen u)).map (fun j => coeffFn (k + j))).reverse) ++ acc) := by
    intro u; induction u with
    | nil => intro k acc; simp [valFoldAux, valSnd, valSpineLen]
    | cons _ t _ iht =>
        intro k acc
        change valSnd (valFoldAux readPolyStep t
          (.cons (unaryVal (k + 1))
            (.cons (valReadCoeffFromCircuit (circuitToVal C) env (natToVal stepIdx)
              (listToVal natToVal xs) (valListLen (unaryVal k)))
              (listToVal natToVal acc))) ctx) = _
        rw [valListLen_eq, valSpineLen_unaryVal,
          valReadCoeffFromCircuit_eq C padLen qs f stepIdx xs k padLenU hpadU]
        have h1 := iht (k + 1) (coeffFn k :: acc)
        dsimp only [listToVal, coeffFn] at h1 ⊢
        rw [h1]; congr 1
        simp only [valSpineLen, Nat.add_comm 1 (valSpineLen t), List.range_succ_eq_map,
          List.map_cons, List.map_map, List.reverse_cons, List.append_assoc, List.singleton_append,
          Nat.add_zero]
        have hfun : (fun j => coeffFn (k + 1 + j)) = (fun j => coeffFn (k + j)) ∘ Nat.succ := by
          ext j; simp only [Function.comp_def]; congr 1; omega
        rw [hfun]
  have h0 := hgen (.cons .nil (unaryVal (max 2 f.mass))) 0 []
  have hsp : valSpineLen (.cons .nil (unaryVal (max 2 f.mass))) = max 2 f.mass + 1 := by
    simp [valSpineLen, valSpineLen_unaryVal, Nat.add_comm]
  rw [hsp] at h0
  simp only [unaryVal, listToVal, Nat.zero_add, List.append_nil] at h0
  dsimp only [valReadPolyFromCircuit, SanthanamMA1LowerBound.readPolyFromOracle]
  rw [h0, valRev_list, List.reverse_reverse]

/-- `valReadPolyFromCircuit` is `ValPolyComp`. -/
theorem vp_valReadPolyFromCircuit :
    ValPolyComp (fun a =>
      valReadPolyFromCircuit (valFst a) (valFst (valSnd a)) (valFst (valSnd (valSnd a)))
        (valFst (valSnd (valSnd (valSnd a)))) (valSnd (valSnd (valSnd (valSnd a))))) := by
  have hitem : ValPolyComp (fun p =>
      let cIdx := valFst p; let ctx := valSnd p
      valReadCoeffFromCircuit (valFst ctx) (valFst (valSnd ctx))
        (valFst (valSnd (valSnd ctx))) (valSnd (valSnd (valSnd ctx))) cIdx) :=
    vp_comp vp_valReadCoeffFromCircuit
      (vp_pair (vp_fstOf vp_snd) (vp_pair (vp_fstOf (vp_sndOf vp_snd))
        (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf vp_snd)))
          (vp_pair (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))) vp_fst))))
  have hcomp := vp_comp vp_valRev
    (vp_sndOf (vp_comp (vp_indexedPushFold hitem)
      (vp_pair (vp_pair (vp_const .nil) vp_p3)
        (vp_pair vp_fst (vp_pair vp_p2 (vp_pair vp_p4 vp_t4))))))
  exact valPolyComp_congr (fun a => by
    dsimp only [valReadPolyFromCircuit, valFst, valSnd]
    congr 2) hcomp

/-- `valEvalGFPolyM m cs x` always produces a value of `encSize ≤ 4 * encSize m + 1`. -/
theorem encSize_valEvalGFPolyM_le (m cs x : Val) :
    encSize (valEvalGFPolyM m cs x) ≤ 4 * encSize m + 1 := by
  have hg : ∀ (ys ac : Val), encSize ac ≤ 4 * encSize m + 1 →
      encSize (valFoldAux (fun a =>
        let c := valFst a; let acc := valFst (valSnd a); let ctx := valSnd (valSnd a)
        let mm := valFst ctx; let xx := valSnd ctx
        valNatXor (.cons (valF2Mod (.cons c mm)) (valGFMulM mm xx acc))) ys ac (.cons m x)) ≤
      4 * encSize m + 1 := by
    intro ys; induction ys with
    | nil => intro ac hac; exact hac
    | cons ch t _ iht =>
        intro ac _
        have h1 := valF2Mod_bits_and_len ch m
        have h2 := valF2Mod_bits_and_len (valF2Mul (.cons x ac)) m
        have hx := valNatXor_bits_and_len (valF2Mod (.cons ch m)) (valF2Mod (.cons (valF2Mul (.cons x ac)) m))
        have hsz := encSize_of_valIsBits hx.1; have hsp := valSpineLen_le_encSize m
        exact iht _ (by dsimp only [valGFMulM, valFst, valSnd]; omega)
  exact hg (valRev cs) .nil (by simp [encSize])

/-- Extract the variable index `op.var` from `shamirOpToVal op`. -/
def valShamirOpVar (op : Val) : Val :=
  match valFst op with
  | .nil => valSnd op
  | .cons _ _ => valSnd (valSnd op)

/-- `valShamirOpVar` agrees with `SanthanamMA1LowerBound.ShamirOp.var`. -/
theorem valShamirOpVar_op (op : SanthanamMA1LowerBound.ShamirOp) :
    valShamirOpVar (shamirOpToVal op) = natToVal op.var := by
  cases op <;> rfl

/-- `valShamirOpVar` is `ValPolyComp`. -/
theorem vp_valShamirOpVar : ValPolyComp valShamirOpVar :=
  vp_ite vp_fst (vp_sndOf vp_snd) vp_snd

private def shamirLoopStep (a : Val) : Val :=
  let op := valFst a; let ac := valFst (valSnd a); let ctx := valSnd (valSnd a)
  let ok := valFst ac; let r1 := valSnd ac
  let stepIdx := valFst r1; let r2 := valSnd r1
  let xs := valFst r2; let r3 := valSnd r2
  let claim := valFst r3; let r := valSnd r3
  match ok with
  | .nil => ac
  | .cons _ _ =>
      let c := valFst ctx; let c1 := valSnd ctx
      let env := valFst c1; let c2 := valSnd c1
      let dU := valFst c2; let m := valSnd c2
      let wLenU := valFst (valSnd (valSnd (valSnd env)))
      let p := valReadPolyFromCircuit c env dU stepIdx xs
      match valShamirOpStepOk m op xs claim p with
      | .nil => .cons .nil (.cons stepIdx (.cons xs (.cons claim r)))
      | .cons _ _ =>
          let rVal := valWordToNat (valTakeBy wLenU r)
          let nextClaim := valEvalGFPolyM m p rVal
          let nextXs := valListUpdN xs (valShamirOpVar op) rVal
          .cons valTrue (.cons (valNatSucc stepIdx) (.cons nextXs (.cons nextClaim (valDropBy wLenU r))))

/-- Multi-round Shamir sumcheck loop against circuit `c` over `ops`, with final base check against `f`. -/
def valShamirLoopCheck (c env dU m f ops stepIdx xs claim r : Val) : Val :=
  let st := valFoldAux shamirLoopStep ops
    (.cons valTrue (.cons stepIdx (.cons xs (.cons claim r))))
    (.cons c (.cons env (.cons dU m)))
  let ok := valFst st; let r1 := valSnd st
  let r2 := valSnd r1; let xsEnd := valFst r2; let claimEnd := valFst (valSnd r2)
  match ok with
  | .nil => .nil
  | .cons _ _ => valNatEq (.cons claimEnd (valArithEval m xsEnd f))

/-- `valShamirLoopCheck` agrees with `SanthanamMA1LowerBound.shamirLoopCheck` for `evalPure C`. -/
theorem valShamirLoopCheck_eq (C : OracleCircuit.Circuit) (padLen : Nat) (qs : List Bool)
    (f : FiniteSearch.Formula qs.length) (padLenU : Val) (hpadU : valSpineLen padLenU = padLen) :
    let env := .cons (wordToVal (SanthanamMA1LowerBound.frameWord (SelfReduciblePSPACE.encodeQBF qs f)))
      (.cons padLenU
        (.cons (natToVal (SanthanamMA1LowerBound.shamirOps qs).length)
          (.cons (unaryVal (SanthanamMA1LowerBound.shamirWordBits f))
            (.cons (natToVal (max 2 f.mass))
              (natToVal (SanthanamMA1LowerBound.shamirWordBits f))))))
    ∀ (ops : List SanthanamMA1LowerBound.ShamirOp) (stepIdx : Nat) (xs : List Nat) (claim : Nat) (r : Word),
      valShamirLoopCheck (circuitToVal C) env (unaryVal (max 2 f.mass))
          (natToVal (SanthanamMA1LowerBound.serretPoly (SanthanamMA1LowerBound.shamirExp f)))
          (formulaToVal f) (listToVal shamirOpToVal ops)
          (natToVal stepIdx) (listToVal natToVal xs) (natToVal claim) (wordToVal r) =
        boolToVal (SanthanamMA1LowerBound.shamirLoopCheck padLen qs f (ConstructiveKarpLipton.evalPure C)
          stepIdx ops xs claim r) := by
  intro env
  let mV := natToVal (SanthanamMA1LowerBound.serretPoly (SanthanamMA1LowerBound.shamirExp f))
  let ctx := Val.cons (circuitToVal C) (.cons env (.cons (unaryVal (max 2 f.mass)) mV))
  have hnil : ∀ (ops : List SanthanamMA1LowerBound.ShamirOp) (ac : Val), valFst ac = .nil →
      valFst (valFoldAux shamirLoopStep (listToVal shamirOpToVal ops) ac ctx) = .nil := by
    have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
    have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
    intro ops; induction ops with
    | nil => intro ac h; exact h
    | cons op rest ih =>
        intro ac h
        have hstep : shamirLoopStep (.cons (shamirOpToVal op) (.cons ac ctx)) = ac := by
          dsimp only [shamirLoopStep]; simp only [hF, hS, h]
        change valFst (valFoldAux shamirLoopStep (listToVal shamirOpToVal rest)
          (shamirLoopStep (.cons (shamirOpToVal op) (.cons ac ctx))) ctx) = .nil
        rw [hstep]; exact ih ac h
  intro ops; induction ops with
  | nil =>
      intro stepIdx xs claim r
      dsimp only [valShamirLoopCheck, listToVal, valFoldAux, valFst, valSnd, valTrue,
        SanthanamMA1LowerBound.shamirLoopCheck]
      change valNatEq (.cons (natToVal claim) (valArithEval mV (listToVal natToVal xs) (formulaToVal f))) = _
      rw [valArithEval_formula, valNatEq_nat]
  | cons op rest ih =>
      intro stepIdx xs claim r
      dsimp only [valShamirLoopCheck, listToVal, valFoldAux]
      have hst : shamirLoopStep (.cons (shamirOpToVal op)
          (.cons (.cons valTrue (.cons (natToVal stepIdx)
            (.cons (listToVal natToVal xs) (.cons (natToVal claim) (wordToVal r))))) ctx)) =
          (match valShamirOpStepOk mV (shamirOpToVal op) (listToVal natToVal xs) (natToVal claim)
              (valReadPolyFromCircuit (circuitToVal C) env (unaryVal (max 2 f.mass))
                (natToVal stepIdx) (listToVal natToVal xs)) with
           | .nil => .cons .nil (.cons (natToVal stepIdx)
               (.cons (listToVal natToVal xs) (.cons (natToVal claim) (wordToVal r))))
           | .cons _ _ =>
               let p := valReadPolyFromCircuit (circuitToVal C) env (unaryVal (max 2 f.mass))
                 (natToVal stepIdx) (listToVal natToVal xs)
               let rVal := valWordToNat (valTakeBy (unaryVal (SanthanamMA1LowerBound.shamirWordBits f)) (wordToVal r))
               let nextClaim := valEvalGFPolyM mV p rVal
               let nextXs := valListUpdN (listToVal natToVal xs) (valShamirOpVar (shamirOpToVal op)) rVal
               .cons valTrue (.cons (valNatSucc (natToVal stepIdx))
                 (.cons nextXs (.cons nextClaim
                   (valDropBy (unaryVal (SanthanamMA1LowerBound.shamirWordBits f)) (wordToVal r)))))) := rfl
      rw [hst, valReadPolyFromCircuit_eq C padLen qs f stepIdx xs padLenU hpadU, valShamirOpStepOk_eq]
      dsimp only [SanthanamMA1LowerBound.shamirLoopCheck]
      cases hok : SanthanamMA1LowerBound.shamirOpStepOk (SanthanamMA1LowerBound.shamirExp f) op xs claim
          (SanthanamMA1LowerBound.readPolyFromOracle padLen qs f stepIdx xs (ConstructiveKarpLipton.evalPure C)) with
      | false =>
          simp only [Bool.not_false, ↓reduceIte]
          have h0 := hnil rest (.cons .nil (.cons (natToVal stepIdx)
            (.cons (listToVal natToVal xs) (.cons (natToVal claim) (wordToVal r))))) rfl
          change (match valFst (valFoldAux shamirLoopStep (listToVal shamirOpToVal rest)
              (.cons .nil (.cons (natToVal stepIdx)
                (.cons (listToVal natToVal xs) (.cons (natToVal claim) (wordToVal r))))) ctx) with
            | Val.nil => Val.nil | Val.cons _ _ => _) = Val.nil
          rw [h0]
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          rw [valTakeBy_word, valSpineLen_unaryVal, valWordToNat_word, valEvalGFPolyM_nat,
            valShamirOpVar_op, valListUpdN_list, valNatSucc_nat, valDropBy_word, valSpineLen_unaryVal]
          exact ih (stepIdx + 1) _ _ _

/-- `valShamirLoopCheck` is `ValPolyComp`. -/
theorem vp_valShamirLoopCheck :
    ValPolyComp (fun a =>
      let c := valFst a; let a1 := valSnd a
      let env := valFst a1; let a2 := valSnd a1
      let dU := valFst a2; let a3 := valSnd a2
      let m := valFst a3; let a4 := valSnd a3
      let f := valFst a4; let a5 := valSnd a4
      let ops := valFst a5; let a6 := valSnd a5
      let stepIdx := valFst a6; let a7 := valSnd a6
      let xs := valFst a7; let a8 := valSnd a7
      let claim := valFst a8; let r := valSnd a8
      valShamirLoopCheck c env dU m f ops stepIdx xs claim r) := by
  have hstep : ValPolyComp shamirLoopStep := by
    let gOp : Val → Val := fun a => valFst a
    let gAc : Val → Val := fun a => valFst (valSnd a)
    let gCt : Val → Val := fun a => valSnd (valSnd a)
    have hst : ValPolyComp (fun a => valFst (valSnd (gAc a))) := vp_fstOf (vp_sndOf vp_p2)
    have hxs : ValPolyComp (fun a => valFst (valSnd (valSnd (gAc a)))) := vp_fstOf (vp_sndOf (vp_sndOf vp_p2))
    have hcl : ValPolyComp (fun a => valFst (valSnd (valSnd (valSnd (gAc a))))) :=
      vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2)))
    have hr : ValPolyComp (fun a => valSnd (valSnd (valSnd (valSnd (gAc a))))) :=
      vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_p2)))
    have hc : ValPolyComp (fun a => valFst (gCt a)) := vp_fstOf vp_t2
    have henv : ValPolyComp (fun a => valFst (valSnd (gCt a))) := vp_fstOf (vp_sndOf vp_t2)
    have hdU : ValPolyComp (fun a => valFst (valSnd (valSnd (gCt a)))) := vp_fstOf (vp_sndOf (vp_sndOf vp_t2))
    have hm : ValPolyComp (fun a => valSnd (valSnd (valSnd (gCt a)))) := vp_sndOf (vp_sndOf (vp_sndOf vp_t2))
    have hwL : ValPolyComp (fun a => valFst (valSnd (valSnd (valSnd (valFst (valSnd (gCt a))))))) :=
      vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf henv)))
    have hp : ValPolyComp (fun a => valReadPolyFromCircuit (valFst (gCt a)) (valFst (valSnd (gCt a)))
        (valFst (valSnd (valSnd (gCt a)))) (valFst (valSnd (gAc a))) (valFst (valSnd (valSnd (gAc a))))) := by
      have h0 := vp_comp vp_valReadPolyFromCircuit (vp_pair hc (vp_pair henv (vp_pair hdU (vp_pair hst hxs))))
      exact valPolyComp_congr (fun _ => rfl) h0
    have hrVal : ValPolyComp (fun a =>
        valWordToNat (valTakeBy (valFst (valSnd (valSnd (valSnd (valFst (valSnd (gCt a)))))))
          (valSnd (valSnd (valSnd (valSnd (gAc a))))))) :=
      vp_comp vp_valWordToNat (vp_map2 vp_valTakeBy hwL hr)
    exact vp_ite (vp_fstOf vp_p2)
      (vp_let hp
        (vp_ite (vp_comp vp_valShamirOpStepOk
            (vp_pair (vp_comp hm vp_snd) (vp_pair (vp_fstOf vp_snd)
              (vp_pair (vp_comp hxs vp_snd) (vp_pair (vp_comp hcl vp_snd) vp_fst)))))
          (vp_let (vp_comp hrVal vp_snd)
            (vp_pair (vp_const valTrue)
              (vp_pair (vp_comp vp_valNatSucc (vp_comp hst (vp_sndOf vp_snd)))
                (vp_pair (vp_map3 vp_valListUpdN (vp_comp hxs (vp_sndOf vp_snd))
                    (vp_comp vp_valShamirOpVar (vp_fstOf (vp_sndOf vp_snd))) vp_fst)
                  (vp_pair (vp_map3 vp_valEvalGFPolyM (vp_comp hm (vp_sndOf vp_snd)) vp_p2 vp_fst)
                    (vp_map2 vp_valDropBy (vp_comp hwL (vp_sndOf vp_snd)) (vp_comp hr (vp_sndOf vp_snd))))))))
          (vp_pair (vp_const .nil) (vp_pair (vp_comp hst vp_snd)
            (vp_pair (vp_comp hxs vp_snd) (vp_pair (vp_comp hcl vp_snd) (vp_comp hr vp_snd)))))))
      vp_p2
  obtain ⟨cW, kW, hcW, hszW⟩ :=
    valPolyComp_size_le (vp_comp vp_valWordToNat (vp_map2 vp_valTakeBy vp_fst vp_snd))
  have hbd : ∀ ops acc ctx : Val,
      valFoldBound shamirLoopStep ops acc ctx
        (32 * (cW + 8) * (3 * encSize (.cons ops (.cons acc ctx)) + 8) ^ (kW + 2)) := by
    intro ops acc ctx
    set S := encSize (.cons ops (.cons acc ctx))
    set B := cW * (3 * S + 8) ^ kW + S + 1
    have hS1 : 1 ≤ S := encSize_pos _
    have hS12 : 1 ≤ (3 * S + 8) ^ kW := Nat.one_le_pow kW _ (by omega)
    have hgen : ∀ (ys ac : Val) (M : Nat), encSize ac ≤ M →
        encSize (valFst ac) ≤ S + 3 →
        valSpineLen (valFst (valSnd ac)) + 2 * valSpineLen ys ≤ 2 * S + 2 →
        encSize (valFst (valSnd ac)) ≤ 8 * S + 16 →
        valAllBound B (valFst (valSnd (valSnd ac))) →
        valSpineLen (valFst (valSnd (valSnd ac))) ≤ S →
        encSize (valFst (valSnd (valSnd (valSnd ac)))) ≤ 4 * S + 1 →
        encSize (valSnd (valSnd (valSnd (valSnd ac)))) ≤ S →
        S * (B + 1) + 16 * S + 40 ≤ M →
        valFoldBound shamirLoopStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M ha _ _ _ _ _ _ _ _; exact ha
      | cons op t ihch iht =>
          clear ihch
          intro ac M ha hok hstLen hstSz hxsB hxsL hcl hr hM
          refine ⟨ha, ?_⟩
          have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
          have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
          cases hokC : valFst ac with
          | nil =>
              have heq : shamirLoopStep (.cons op (.cons ac ctx)) = ac := by
                dsimp only [shamirLoopStep]; simp only [hF, hS, hokC]
              rw [heq]
              exact iht ac M ha hok (by simp [valSpineLen] at hstLen; omega) hstSz hxsB hxsL hcl hr hM
          | cons _ _ =>
              let c := valFst ctx; let env := valFst (valSnd ctx)
              let dU := valFst (valSnd (valSnd ctx)); let m := valSnd (valSnd (valSnd ctx))
              let wLenU := valFst (valSnd (valSnd (valSnd env)))
              let stepIdx := valFst (valSnd ac)
              let xs := valFst (valSnd (valSnd ac))
              let claim := valFst (valSnd (valSnd (valSnd ac)))
              let r := valSnd (valSnd (valSnd (valSnd ac)))
              let p := valReadPolyFromCircuit c env dU stepIdx xs
              have heq : shamirLoopStep (.cons op (.cons ac ctx)) =
                  match valShamirOpStepOk m op xs claim p with
                  | .nil => .cons .nil (.cons stepIdx (.cons xs (.cons claim r)))
                  | .cons _ _ =>
                      let rVal := valWordToNat (valTakeBy wLenU r)
                      .cons valTrue (.cons (valNatSucc stepIdx)
                        (.cons (valListUpdN xs (valShamirOpVar op) rVal)
                          (.cons (valEvalGFPolyM m p rVal) (valDropBy wLenU r)))) := by
                dsimp only [shamirLoopStep, c, env, dU, m, wLenU, stepIdx, xs, claim, r, p]
                simp only [hF, hS, hokC]
              rw [heq]
              cases valShamirOpStepOk m op xs claim p with
              | nil =>
                  have hxsSz := encSize_of_valAllBound hxsB
                  have hxsMul : (B + 1) * valSpineLen xs ≤ S * (B + 1) := by
                    rw [Nat.mul_comm (B + 1)]; exact Nat.mul_le_mul_right _ hxsL
                  dsimp only [stepIdx, xs, claim, r] at hxsSz hxsMul ⊢
                  exact iht _ M (by simp only [encSize]; omega) (by simp only [hF, encSize]; omega)
                    (by simp only [hF, hS, valSpineLen] at hstLen ⊢; omega) (by simp only [hF, hS]; exact hstSz)
                    (by simp only [hF, hS]; exact hxsB) (by simp only [hF, hS]; exact hxsL)
                    (by simp only [hF, hS]; exact hcl) (by simp only [hF, hS]; exact hr) hM
              | cons _ _ =>
                  have hsub_le : ∀ v : Val, encSize (valFst v) ≤ encSize v ∧ encSize (valSnd v) ≤ encSize v :=
                    fun v => by cases v with
                      | nil => simp [valFst, valSnd, encSize]
                      | cons _ _ => simp [valFst, valSnd, encSize]; omega
                  have hm_le : encSize m ≤ S := by
                    have hctx : encSize ctx ≤ S := by dsimp only [S, encSize]; omega
                    have := (hsub_le ctx).2; have := (hsub_le (valSnd ctx)).2
                    have := (hsub_le (valSnd (valSnd ctx))).2; dsimp only [m]; omega
                  have hw_le : encSize wLenU ≤ S := by
                    have hctx : encSize ctx ≤ S := by dsimp only [S, encSize]; omega
                    have h1 := (hsub_le ctx).2; have h2 := (hsub_le (valSnd ctx)).1
                    have h3 := (hsub_le env).2; have h4 := (hsub_le (valSnd env)).2
                    have h5 := (hsub_le (valSnd (valSnd env))).2
                    have h6 := (hsub_le (valSnd (valSnd (valSnd env)))).1
                    have he : encSize (valFst (valSnd ctx)) = encSize env := rfl
                    have hw : encSize wLenU = encSize (valFst (valSnd (valSnd (valSnd env)))) := rfl
                    omega
                  have hrVal_le : encSize (valWordToNat (valTakeBy wLenU r)) ≤ B := by
                    have h1 := hszW (.cons wLenU r)
                    simp only [hF, hS] at h1
                    have h2 : encSize (.cons wLenU r) ≤ 3 * S + 8 := by simp only [encSize, r]; omega
                    have h3 := Nat.mul_le_mul_left cW (Nat.pow_le_pow_left h2 kW)
                    dsimp only [B]; omega
                  have hupd := valListUpdN_bound hxsB hrVal_le (idx := valShamirOpVar op)
                  have hxsSz' := encSize_of_valAllBound hupd.1
                  have hxsMul' : (B + 1) * valSpineLen (valListUpdN xs (valShamirOpVar op)
                      (valWordToNat (valTakeBy wLenU r))) ≤ S * (B + 1) := by
                    rw [Nat.mul_comm (B + 1), hupd.2]; exact Nat.mul_le_mul_right _ hxsL
                  have hadd := valNatAdd_bits_and_len stepIdx (natToVal 1)
                  have hlen1 : valSpineLen (natToVal 1) = 1 := by
                    simp [natToVal, valSpineLen_wordToVal, natBits_pos (by decide : 0 < 1), natBits_zero]
                  have hstLen' : valSpineLen (valNatSucc stepIdx) + 2 * valSpineLen t ≤ 2 * S + 2 := by
                    dsimp only [valNatSucc, stepIdx] at hadd ⊢; simp only [valSpineLen] at hstLen; omega
                  have hstSz' : encSize (valNatSucc stepIdx) ≤ 8 * S + 16 := by
                    have := encSize_of_valIsBits hadd.1
                    dsimp only [valNatSucc, stepIdx] at hadd this ⊢; simp only [valSpineLen] at hstLen; omega
                  have hcl' : encSize (valEvalGFPolyM m p (valWordToNat (valTakeBy wLenU r))) ≤ 4 * S + 1 :=
                    Nat.le_trans (encSize_valEvalGFPolyM_le m p _) (by omega)
                  have hr' : encSize (valDropBy wLenU r) ≤ S :=
                    Nat.le_trans (encSize_valDropBy_le wLenU r) hr
                  have hsz_t : encSize valTrue = 3 := rfl
                  dsimp only [xs] at hxsMul' hxsSz' ⊢
                  exact iht _ M (by simp only [encSize]; omega) (by simp only [hF]; omega)
                    (by simp only [hF, hS]; exact hstLen') (by simp only [hF, hS]; exact hstSz')
                    (by simp only [hF, hS]; exact hupd.1)
                    (by simp only [hF, hS]; rw [hupd.2]; exact hxsL)
                    (by simp only [hF, hS]; exact hcl') (by simp only [hF, hS]; exact hr') hM
    have hsub_le : ∀ v : Val, encSize (valFst v) ≤ encSize v ∧ encSize (valSnd v) ≤ encSize v :=
      fun v => by cases v with
        | nil => simp [valFst, valSnd, encSize]
        | cons _ _ => simp [valFst, valSnd, encSize]; omega
    have hacc_le : encSize acc ≤ S := by dsimp only [S, encSize]; omega
    have hops_le : encSize ops ≤ S := by dsimp only [S, encSize]; omega
    have h1 := hsub_le acc; have h2 := hsub_le (valSnd acc)
    have h3 := hsub_le (valSnd (valSnd acc)); have h4 := hsub_le (valSnd (valSnd (valSnd acc)))
    have hxsB0 : valAllBound B (valFst (valSnd (valSnd acc))) := by
      have hmono : ∀ {B₁ B₂ : Nat} {u : Val}, B₁ ≤ B₂ → valAllBound B₁ u → valAllBound B₂ u := by
        intro B₁ B₂ u hle; induction u with
        | nil => intro _; trivial
        | cons _ _ _ ih => intro ⟨ha, hb⟩; exact ⟨Nat.le_trans ha hle, ih hb⟩
      have hall : ∀ v : Val, valAllBound (encSize v) v := fun v => by
        induction v with
        | nil => trivial
        | cons ch tl _ ihtl =>
            refine ⟨by simp [encSize]; omega, hmono (by simp [encSize]) ihtl⟩
      exact hmono (by dsimp only [B]; omega) (hall _)
    have hstL0 : valSpineLen (valFst (valSnd acc)) + 2 * valSpineLen ops ≤ 2 * S + 2 := by
      have := valSpineLen_le_encSize (valFst (valSnd acc))
      have := valSpineLen_le_encSize ops
      dsimp only [S, encSize]; omega
    have hxsL0 : valSpineLen (valFst (valSnd (valSnd acc))) ≤ S :=
      Nat.le_trans (valSpineLen_le_encSize _) (by omega)
    set U := 3 * S + 8
    have hU1 : 1 ≤ U := by dsimp only [U]; omega
    have hSU : S ≤ U := by dsimp only [U]; omega
    have hB_le : B + 1 ≤ (cW + 2) * U ^ (kW + 1) := by
      have hUk : 1 ≤ U ^ kW := Nat.one_le_pow kW U hU1
      have hU_le : U ≤ U ^ (kW + 1) := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left U hUk
      have hUk1 : U ^ kW ≤ U ^ (kW + 1) := Nat.pow_le_pow_right hU1 (by omega)
      have hS2 : S + 2 ≤ U := by dsimp only [U]; omega
      have hBeq : B = cW * U ^ kW + S + 1 := rfl
      nlinarith
    have hM_bound : S * (B + 1) + 16 * S + 40 ≤ 32 * (cW + 8) * U ^ (kW + 2) := by
      have hU0 : U ≤ U ^ (kW + 2) := by
        have : U ^ 1 ≤ U ^ (kW + 2) := Nat.pow_le_pow_right hU1 (by omega)
        simpa only [Nat.pow_one] using this
      have hSB : S * (B + 1) ≤ (cW + 2) * U ^ (kW + 2) := by
        calc S * (B + 1) ≤ U * ((cW + 2) * U ^ (kW + 1)) := Nat.mul_le_mul hSU hB_le
          _ = (cW + 2) * U ^ (kW + 2) := by rw [Nat.pow_succ]; ring
      have hlin : 16 * S + 40 ≤ 16 * U ^ (kW + 2) := by
        have hUeq : U = 3 * S + 8 := rfl; omega
      nlinarith
    exact hgen ops acc (32 * (cW + 8) * U ^ (kW + 2))
      (Nat.le_trans hacc_le (by
        have hU0 : U ≤ U ^ (kW + 2) := by
          have : U ^ 1 ≤ U ^ (kW + 2) := Nat.pow_le_pow_right hU1 (by omega)
          simpa only [Nat.pow_one] using this
        have hUeq : U = 3 * S + 8 := rfl; nlinarith))
      (by omega) hstL0 (by omega) hxsB0 hxsL0 (by omega) (by omega) hM_bound
  have hpoly : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ x ac ct : Val,
      valFoldBound shamirLoopStep x ac ct (cM * encSize (.cons x (.cons ac ct)) ^ kM) := by
    refine ⟨32 * (cW + 8) * 11 ^ (kW + 2), kW + 2, by
      have := Nat.one_le_pow (kW + 2) 11 (by decide); nlinarith, fun x ac ct => ?_⟩
    have hpos := encSize_pos (.cons x (.cons ac ct))
    have hle : 3 * encSize (.cons x (.cons ac ct)) + 8 ≤ 11 * encSize (.cons x (.cons ac ct)) := by omega
    have hp := Nat.pow_le_pow_left hle (kW + 2)
    rw [Nat.mul_pow] at hp
    have hmul : 32 * (cW + 8) * (3 * encSize (.cons x (.cons ac ct)) + 8) ^ (kW + 2) ≤
        32 * (cW + 8) * 11 ^ (kW + 2) * encSize (.cons x (.cons ac ct)) ^ (kW + 2) := by
      rw [Nat.mul_assoc (32 * (cW + 8))]; exact Nat.mul_le_mul_left _ hp
    exact valFoldBound_mono hmul (hbd x ac ct)
  have hfold : ValPolyComp (fun a =>
      let c := valFst a; let a1 := valSnd a
      let env := valFst a1; let a2 := valSnd a1
      let dU := valFst a2; let a3 := valSnd a2
      let m := valFst a3; let a4 := valSnd a3
      let a5 := valSnd a4; let ops := valFst a5; let a6 := valSnd a5
      let stepIdx := valFst a6; let a7 := valSnd a6
      let xs := valFst a7; let a8 := valSnd a7
      let claim := valFst a8; let r := valSnd a8
      valFoldAux shamirLoopStep ops
        (.cons valTrue (.cons stepIdx (.cons xs (.cons claim r))))
        (.cons c (.cons env (.cons dU m)))) :=
    vp_fold hstep hpoly
      (vp_fstOf (vp_sndOf vp_t4))
      (vp_pair (vp_const valTrue)
        (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf vp_t4)))
          (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_t4))))
            (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_t4)))))
              (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_t4)))))))))
      (vp_pair vp_fst (vp_pair vp_p2 (vp_pair vp_p3 vp_p4)))
  exact vp_let hfold
    (vp_ite (vp_fstOf vp_fst)
      (vp_map2 vp_valNatEq
        (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf vp_fst))))
        (vp_map3 vp_valArithEval (vp_comp vp_p4 vp_snd)
          (vp_fstOf (vp_sndOf (vp_sndOf vp_fst)))
          (vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf vp_snd)))))))
      (vp_const .nil))

/-- Circuit-backed Shamir self-checker `shamirCheckWithOracle y (evalPure C) r` in `Val`. -/
def valShamirCheckWithCircuit (y c r : Val) : Val :=
  match valDecodeShamirQuery y with
  | .nil => .nil
  | .cons _ dec =>
      let hdr := valFst dec; let flds := valSnd dec
      let qbfBytes := valFst hdr; let h1 := valSnd hdr
      let qs := valFst h1; let h2 := valSnd h1
      let f := valFst h2; let params := valSnd h2
      let ops := valFst params; let p1 := valSnd params
      let dU := valFst p1; let p2 := valSnd p1
      let wLenU := valFst p2; let m := valSnd p2
      let env := .cons (valFrameWord qbfBytes)
        (.cons y (.cons (valListLen ops) (.cons wLenU (.cons (valListLen dU) (valListLen wLenU)))))
      let isPoly := valFst flds; let f1 := valSnd flds
      let stepIdx := valFst f1; let f2 := valSnd f1
      let xs := valFst f2; let f3 := valSnd f2
      let coeffIdx := valFst f3; let bitIdx := valSnd f3
      match isPoly with
      | .nil =>
          valShamirLoopCheck c env dU m f ops .nil (valReplicateBy qs .nil) (natToVal 1) r
      | .cons _ _ =>
          let p := valReadPolyFromCircuit c env dU stepIdx xs
          match valListGetDN (valListGetDN p coeffIdx .nil) bitIdx .nil with
          | .nil => .nil
          | .cons _ _ =>
              let rVal := valWordToNat (valTakeBy wLenU r)
              let nextClaim := valEvalGFPolyM m p rVal
              let opAt := valListGetDN ops stepIdx (.cons .nil .nil)
              let nextXs := valListUpdN xs (valShamirOpVar opAt) rVal
              let nextStep := valNatSucc stepIdx
              let restOps := valDropBy (.cons .nil (valUnaryOfNatBounded ops stepIdx)) ops
              valShamirLoopCheck c env dU m f restOps nextStep nextXs nextClaim (valDropBy wLenU r)

/-- `valShamirCheckWithCircuit` agrees with `SanthanamMA1LowerBound.shamirCheckWithOracle` for `evalPure C`. -/
theorem valShamirCheckWithCircuit_eq (y : Word) (C : OracleCircuit.Circuit) (r : Word) :
    valShamirCheckWithCircuit (wordToVal y) (circuitToVal C) (wordToVal r) =
      boolToVal (SanthanamMA1LowerBound.shamirCheckWithOracle y (ConstructiveKarpLipton.evalPure C) r) := by
  have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
  have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
  dsimp only [valShamirCheckWithCircuit, SanthanamMA1LowerBound.shamirCheckWithOracle]
  rw [valDecodeShamirQuery_word]
  cases hd : SanthanamMA1LowerBound.decodeShamirQuery y with
  | none => rfl
  | some Q =>
      have hvalid := (SanthanamMA1LowerBound.decodeShamirQuery_sound hd).2.2
      simp only [optToVal, shamirDecodedToVal, valShamirParams_eq, hF, hS]
      rw [valFrameWord_word, valListLen_list, valListLen_eq, valListLen_eq,
        valSpineLen_unaryVal, valSpineLen_unaryVal]
      cases hp : Q.isPoly with
      | false =>
          simp only [Bool.not_false, ↓reduceIte]
          have hrep : valReplicateBy (wordToVal Q.qs) .nil =
              listToVal natToVal (List.replicate Q.qs.length 0) := by
            rw [valReplicateBy_eq, valSpineLen_wordToVal]
            have hg : ∀ k, listToVal (fun _ : Unit => Val.nil) (List.replicate k ()) =
                listToVal natToVal (List.replicate k 0) := fun k => by
              induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, listToVal, ih]
            exact hg Q.qs.length
          change valShamirLoopCheck _ _ _ _ _ _ .nil
            (valReplicateBy (wordToVal Q.qs) .nil) (natToVal 1) (wordToVal r) = _
          rw [hrep, ← natToVal_zero]
          exact valShamirLoopCheck_eq C y.length Q.qs Q.f (wordToVal y) (valSpineLen_wordToVal y)
            (SanthanamMA1LowerBound.shamirOps Q.qs) 0 (List.replicate Q.qs.length 0) 1 r
      | true =>
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          change (match valListGetDN
              (valListGetDN (valReadPolyFromCircuit _ _ _ _ _) (natToVal Q.coeffIdx) (.nil : Val))
              (natToVal Q.bitIdx) (.nil : Val) with | .nil => (.nil : Val) | .cons _ _ => _) = _
          rw [valReadPolyFromCircuit_eq C y.length Q.qs Q.f Q.stepIdx Q.xs (wordToVal y)
            (valSpineLen_wordToVal y)]
          have hget0 : valListGetDN (listToVal natToVal (SanthanamMA1LowerBound.readPolyFromOracle y.length Q.qs Q.f
              Q.stepIdx Q.xs (ConstructiveKarpLipton.evalPure C))) (natToVal Q.coeffIdx) .nil =
              natToVal ((SanthanamMA1LowerBound.readPolyFromOracle y.length Q.qs Q.f Q.stepIdx Q.xs
                (ConstructiveKarpLipton.evalPure C)).getD Q.coeffIdx 0) := by
            simpa only [natToVal_zero] using
              valListGetDN_list natToVal (SanthanamMA1LowerBound.readPolyFromOracle y.length Q.qs Q.f
                Q.stepIdx Q.xs (ConstructiveKarpLipton.evalPure C)) Q.coeffIdx 0
          rw [hget0, valListGetDN_natToVal_testBit]
          cases htb : ((SanthanamMA1LowerBound.readPolyFromOracle y.length Q.qs Q.f Q.stepIdx Q.xs
              (ConstructiveKarpLipton.evalPure C)).getD Q.coeffIdx 0).testBit Q.bitIdx with
          | false => rfl
          | true =>
              simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have hstep_lt : Q.stepIdx < (SanthanamMA1LowerBound.shamirOps Q.qs).length := by
                have h3 := hvalid.2.2; simp only [hp, ↓reduceIte] at h3; exact h3.1
              have hop0 : Val.cons .nil .nil = shamirOpToVal (.lin 0) := by
                simp [shamirOpToVal, natToVal_zero]
              change valShamirLoopCheck _ _ _ _ _ _ _ _ _ _ = _
              rw [valTakeBy_word, valSpineLen_unaryVal, valWordToNat_word, valEvalGFPolyM_nat,
                hop0, valListGetDN_list shamirOpToVal _ Q.stepIdx (.lin 0), valShamirOpVar_op,
                valListUpdN_list, valNatSucc_nat, valUnaryOfNatBounded_nat, valSpineLen_listToVal,
                Nat.min_eq_left (Nat.le_of_lt hstep_lt), valDropBy_list, valDropBy_word,
                valSpineLen_unaryVal]
              have hsp : valSpineLen (.cons .nil (unaryVal Q.stepIdx)) = Q.stepIdx + 1 := by
                simp [valSpineLen, valSpineLen_unaryVal, Nat.add_comm]
              rw [hsp]
              exact valShamirLoopCheck_eq C y.length Q.qs Q.f (wordToVal y) (valSpineLen_wordToVal y)
                ((SanthanamMA1LowerBound.shamirOps Q.qs).drop (Q.stepIdx + 1)) (Q.stepIdx + 1) _ _ _

/-- `valShamirCheckWithCircuit` is `ValPolyComp` on triples `.cons y (.cons c r)`. -/
theorem vp_valShamirCheckWithCircuit :
    ValPolyComp (fun a => valShamirCheckWithCircuit (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hbody : ValPolyComp (fun s =>
      let dec := valFst s; let orig := valSnd s
      let y := valFst orig; let c := valFst (valSnd orig); let r := valSnd (valSnd orig)
      let hdr := valFst dec; let flds := valSnd dec
      let qbfBytes := valFst hdr; let h1 := valSnd hdr
      let qs := valFst h1; let h2 := valSnd h1
      let f := valFst h2; let params := valSnd h2
      let ops := valFst params; let p1 := valSnd params
      let dU := valFst p1; let p2 := valSnd p1
      let wLenU := valFst p2; let m := valSnd p2
      let env := .cons (valFrameWord qbfBytes)
        (.cons y (.cons (valListLen ops) (.cons wLenU (.cons (valListLen dU) (valListLen wLenU)))))
      let isPoly := valFst flds; let f1 := valSnd flds
      let stepIdx := valFst f1; let f2 := valSnd f1
      let xs := valFst f2; let f3 := valSnd f2
      let coeffIdx := valFst f3; let bitIdx := valSnd f3
      match isPoly with
      | .nil =>
          valShamirLoopCheck c env dU m f ops .nil (valReplicateBy qs .nil) (natToVal 1) r
      | .cons _ _ =>
          let p := valReadPolyFromCircuit c env dU stepIdx xs
          match valListGetDN (valListGetDN p coeffIdx .nil) bitIdx .nil with
          | .nil => .nil
          | .cons _ _ =>
              let rVal := valWordToNat (valTakeBy wLenU r)
              let nextClaim := valEvalGFPolyM m p rVal
              let opAt := valListGetDN ops stepIdx (.cons .nil .nil)
              let nextXs := valListUpdN xs (valShamirOpVar opAt) rVal
              let nextStep := valNatSucc stepIdx
              let restOps := valDropBy (.cons .nil (valUnaryOfNatBounded ops stepIdx)) ops
              valShamirLoopCheck c env dU m f restOps nextStep nextXs nextClaim (valDropBy wLenU r)) := by
    let gY : Val → Val := fun s => valFst (valSnd s)
    let gC : Val → Val := fun s => valFst (valSnd (valSnd s))
    let gR : Val → Val := fun s => valSnd (valSnd (valSnd s))
    let gHdr : Val → Val := fun s => valFst (valFst s)
    let gFlds : Val → Val := fun s => valSnd (valFst s)
    have hY : ValPolyComp gY := vp_fstOf vp_snd
    have hC : ValPolyComp gC := vp_fstOf vp_t2
    have hR : ValPolyComp gR := vp_sndOf vp_t2
    have hHdr : ValPolyComp gHdr := vp_fstOf vp_fst
    have hFlds : ValPolyComp gFlds := vp_sndOf vp_fst
    have hQbf : ValPolyComp (fun s => valFst (gHdr s)) := vp_fstOf hHdr
    have hQs : ValPolyComp (fun s => valFst (valSnd (gHdr s))) := vp_fstOf (vp_sndOf hHdr)
    have hF : ValPolyComp (fun s => valFst (valSnd (valSnd (gHdr s)))) := vp_fstOf (vp_sndOf (vp_sndOf hHdr))
    have hPar : ValPolyComp (fun s => valSnd (valSnd (valSnd (gHdr s)))) := vp_sndOf (vp_sndOf (vp_sndOf hHdr))
    have hOps : ValPolyComp (fun s => valFst (valSnd (valSnd (valSnd (gHdr s))))) := vp_fstOf hPar
    have hDU : ValPolyComp (fun s => valFst (valSnd (valSnd (valSnd (valSnd (gHdr s)))))) := vp_fstOf (vp_sndOf hPar)
    have hWL : ValPolyComp (fun s => valFst (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s))))))) :=
      vp_fstOf (vp_sndOf (vp_sndOf hPar))
    have hM : ValPolyComp (fun s => valSnd (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s))))))) :=
      vp_sndOf (vp_sndOf (vp_sndOf hPar))
    have hEnv : ValPolyComp (fun s => .cons (valFrameWord (valFst (gHdr s)))
        (.cons (gY s) (.cons (valListLen (valFst (valSnd (valSnd (valSnd (gHdr s))))))
          (.cons (valFst (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))
            (.cons (valListLen (valFst (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))
              (valListLen (valFst (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s))))))))))))) :=
      vp_pair (vp_comp vp_valFrameWord hQbf)
        (vp_pair hY (vp_pair (vp_comp vp_valListLen hOps)
          (vp_pair hWL (vp_pair (vp_comp vp_valListLen hDU) (vp_comp vp_valListLen hWL)))))
    have hIsP : ValPolyComp (fun s => valFst (gFlds s)) := vp_fstOf hFlds
    have hSt : ValPolyComp (fun s => valFst (valSnd (gFlds s))) := vp_fstOf (vp_sndOf hFlds)
    have hXs : ValPolyComp (fun s => valFst (valSnd (valSnd (gFlds s)))) := vp_fstOf (vp_sndOf (vp_sndOf hFlds))
    have hCo : ValPolyComp (fun s => valFst (valSnd (valSnd (valSnd (gFlds s))))) :=
      vp_fstOf (vp_sndOf (vp_sndOf (vp_sndOf hFlds)))
    have hBi : ValPolyComp (fun s => valSnd (valSnd (valSnd (valSnd (gFlds s))))) :=
      vp_sndOf (vp_sndOf (vp_sndOf (vp_sndOf hFlds)))
    have hZeroBranch : ValPolyComp (fun s =>
        valShamirLoopCheck (gC s)
          (.cons (valFrameWord (valFst (gHdr s)))
            (.cons (gY s) (.cons (valListLen (valFst (valSnd (valSnd (valSnd (gHdr s))))))
              (.cons (valFst (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))
                (.cons (valListLen (valFst (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))
                  (valListLen (valFst (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))))))))
          (valFst (valSnd (valSnd (valSnd (valSnd (gHdr s))))))
          (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))
          (valFst (valSnd (valSnd (gHdr s))))
          (valFst (valSnd (valSnd (valSnd (gHdr s)))))
          .nil (valReplicateBy (valFst (valSnd (gHdr s))) .nil) (natToVal 1) (gR s)) :=
      vp_comp vp_valShamirLoopCheck
        (vp_pair hC (vp_pair hEnv (vp_pair hDU (vp_pair hM (vp_pair hF (vp_pair hOps
          (vp_pair (vp_const .nil) (vp_pair (vp_map2 vp_valReplicateBy hQs (vp_const .nil))
            (vp_pair (vp_const (natToVal 1)) hR)))))))))
    have hPolyRead : ValPolyComp (fun s =>
        valReadPolyFromCircuit (gC s)
          (.cons (valFrameWord (valFst (gHdr s)))
            (.cons (gY s) (.cons (valListLen (valFst (valSnd (valSnd (valSnd (gHdr s))))))
              (.cons (valFst (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))
                (.cons (valListLen (valFst (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))
                  (valListLen (valFst (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))))))))
          (valFst (valSnd (valSnd (valSnd (valSnd (gHdr s))))))
          (valFst (valSnd (gFlds s))) (valFst (valSnd (valSnd (gFlds s))))) := by
      have h0 := vp_comp vp_valReadPolyFromCircuit (vp_pair hC (vp_pair hEnv (vp_pair hDU (vp_pair hSt hXs))))
      exact valPolyComp_congr (fun _ => rfl) h0
    have hPolyBranch : ValPolyComp (fun s =>
        let env := .cons (valFrameWord (valFst (gHdr s)))
          (.cons (gY s) (.cons (valListLen (valFst (valSnd (valSnd (valSnd (gHdr s))))))
            (.cons (valFst (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))
              (.cons (valListLen (valFst (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))
                (valListLen (valFst (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s))))))))))))
        let p := valReadPolyFromCircuit (gC s) env (valFst (valSnd (valSnd (valSnd (valSnd (gHdr s))))))
          (valFst (valSnd (gFlds s))) (valFst (valSnd (valSnd (gFlds s))))
        match valListGetDN (valListGetDN p (valFst (valSnd (valSnd (valSnd (gFlds s))))) .nil)
            (valSnd (valSnd (valSnd (valSnd (gFlds s))))) .nil with
        | .nil => .nil
        | .cons _ _ =>
            let rVal := valWordToNat (valTakeBy (valFst (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s))))))) (gR s))
            let nextClaim := valEvalGFPolyM (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s))))))) p rVal
            let opAt := valListGetDN (valFst (valSnd (valSnd (valSnd (gHdr s)))))
              (valFst (valSnd (gFlds s))) (.cons .nil .nil)
            let nextXs := valListUpdN (valFst (valSnd (valSnd (gFlds s)))) (valShamirOpVar opAt) rVal
            let nextStep := valNatSucc (valFst (valSnd (gFlds s)))
            let restOps := valDropBy (.cons .nil
              (valUnaryOfNatBounded (valFst (valSnd (valSnd (valSnd (gHdr s))))) (valFst (valSnd (gFlds s)))))
              (valFst (valSnd (valSnd (valSnd (gHdr s)))))
            valShamirLoopCheck (gC s) env (valFst (valSnd (valSnd (valSnd (valSnd (gHdr s))))))
              (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s)))))))
              (valFst (valSnd (valSnd (gHdr s)))) restOps nextStep nextXs nextClaim
              (valDropBy (valFst (valSnd (valSnd (valSnd (valSnd (valSnd (gHdr s))))))) (gR s))) :=
      vp_let hPolyRead
        (vp_ite
          (vp_map3 vp_valListGetDN
            (vp_map3 vp_valListGetDN vp_fst (vp_comp hCo vp_snd) (vp_const .nil))
            (vp_comp hBi vp_snd) (vp_const .nil))
          (vp_let (vp_comp vp_valWordToNat (vp_map2 vp_valTakeBy (vp_comp hWL vp_snd) (vp_comp hR vp_snd)))
            (vp_comp vp_valShamirLoopCheck
              (vp_pair (vp_comp hC vp_t2)
                (vp_pair (vp_comp hEnv vp_t2)
                  (vp_pair (vp_comp hDU vp_t2)
                    (vp_pair (vp_comp hM vp_t2)
                      (vp_pair (vp_comp hF vp_t2)
                        (vp_pair
                          (vp_map2 vp_valDropBy
                            (vp_pair (vp_const .nil)
                              (vp_map2 vp_valUnaryOfNatBounded (vp_comp hOps vp_t2) (vp_comp hSt vp_t2)))
                            (vp_comp hOps vp_t2))
                          (vp_pair (vp_comp vp_valNatSucc (vp_comp hSt vp_t2))
                            (vp_pair
                              (vp_map3 vp_valListUpdN (vp_comp hXs vp_t2)
                                (vp_comp vp_valShamirOpVar
                                  (vp_map3 vp_valListGetDN (vp_comp hOps vp_t2) (vp_comp hSt vp_t2)
                                    (vp_const (.cons .nil .nil))))
                                vp_fst)
                              (vp_pair (vp_map3 vp_valEvalGFPolyM (vp_comp hM vp_t2) vp_p2 vp_fst)
                                (vp_map2 vp_valDropBy (vp_comp hWL vp_t2) (vp_comp hR vp_t2)))))))))))))
          (vp_const .nil))
    exact vp_ite hIsP hPolyBranch hZeroBranch
  have hcomp := vp_opt_bind (vp_comp vp_valDecodeShamirQuery vp_fst) hbody
  exact valPolyComp_congr (fun a => by
    have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
    have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
    dsimp only [valShamirCheckWithCircuit]
    cases valDecodeShamirQuery (valFst a) with
    | nil => rfl
    | cons _ dec => simp only [hF, hS]) hcomp

/-- Full circuit-backed Shamir self-checker `shamirSelfCheck y C r` in `Val`. -/
def valShamirSelfCheck (y c r : Val) : Val :=
  valAnd (.cons (valCircuitWF c)
    (valAnd (.cons (valNatEq (.cons (valFst c) (valListLen y)))
      (valShamirCheckWithCircuit y c r))))

/-- `valShamirSelfCheck` agrees with `SanthanamMA1LowerBound.shamirSelfCheck`. -/
theorem valShamirSelfCheck_eq (y : Word) (C : OracleCircuit.Circuit) (r : Word) :
    valShamirSelfCheck (wordToVal y) (circuitToVal C) (wordToVal r) =
      boolToVal (SanthanamMA1LowerBound.shamirSelfCheck y C r) := by
  have hF : valFst (circuitToVal C) = natToVal C.varCount := rfl
  dsimp only [valShamirSelfCheck, SanthanamMA1LowerBound.shamirSelfCheck]
  rw [hF, valCircuitWF_circuit, valListLen_word, valNatEq_nat, valShamirCheckWithCircuit_eq,
    valAnd_bool, valAnd_bool, Bool.and_assoc]

/-- `valShamirSelfCheck` is `ValPolyComp` on triples `.cons y (.cons c r)`. -/
theorem vp_valShamirSelfCheck :
    ValPolyComp (fun a => valShamirSelfCheck (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) :=
  vp_map2 vp_valAnd (vp_comp vp_valCircuitWF vp_p2)
    (vp_map2 vp_valAnd
      (vp_map2 vp_valNatEq (vp_fstOf vp_p2) (vp_comp vp_valListLen vp_fst))
      vp_valShamirCheckWithCircuit)

/-- Concrete `prMA` verifier for `tvQBF`: parses circuit `u`, evaluates `evalPure C q`, and runs
`shamirSelfCheck q C r`. -/
def shamirCircuitVerifier (w : Word) : Bool :=
  match SanthanamMA1LowerBound.unframeWord w with
  | none => false
  | some (q, ur) =>
      match SanthanamMA1LowerBound.unframeWord ur with
      | none => false
      | some (u, r) =>
          match OracleCircuit.parse u with
          | none => false
          | some C => ConstructiveKarpLipton.evalPure C q && SanthanamMA1LowerBound.shamirSelfCheck q C r

/-- `Val` implementation of `shamirCircuitVerifier` on `wordToVal w`. -/
def valShamirCircuitVerifier (w : Val) : Val :=
  match valUnframeWord w with
  | .nil => .nil
  | .cons _ p1 =>
      let q := valFst p1; let ur := valSnd p1
      match valUnframeWord ur with
      | .nil => .nil
      | .cons _ p2 =>
          let u := valFst p2; let r := valSnd p2
          match valParseCircuit u with
          | .nil => .nil
          | .cons _ c => valAnd (.cons (valEvalPure c q) (valShamirSelfCheck q c r))

/-- On paired inputs `bmPairWord q (bmPairWord u r)`, `shamirCircuitVerifier` matches the exact `V q u r`
verifier used in `NearMaxCircuitAndLinearBounds.easy_pspace_checkable_near_max_slice`. -/
theorem shamirCircuitVerifier_bmPair (q u r : Word) :
    shamirCircuitVerifier (NearMaxCircuitAndLinearBounds.bmPairWord q
      (NearMaxCircuitAndLinearBounds.bmPairWord u r)) =
      match OracleCircuit.parse u with
      | none => false
      | some C => ConstructiveKarpLipton.evalPure C q && SanthanamMA1LowerBound.shamirSelfCheck q C r := by
  have hunf : ∀ x w : Word,
      SanthanamMA1LowerBound.unframeWord (NearMaxCircuitAndLinearBounds.bmPairWord x w) = some (x, w) := by
    intro x w
    have heq : NearMaxCircuitAndLinearBounds.bmPairWord x w =
        SanthanamMA1LowerBound.frameWord x ++ w := by
      simp [NearMaxCircuitAndLinearBounds.bmPairWord, SanthanamMA1LowerBound.frameWord,
        OracleCircuit.unary, SATCertificate.unary, List.append_assoc]
    rw [heq, SanthanamMA1LowerBound.unframeWord_frameWord]
  dsimp only [shamirCircuitVerifier]
  rw [hunf]; dsimp only; rw [hunf]

/-- `valShamirCircuitVerifier` agrees with `shamirCircuitVerifier` on every word `w`. -/
theorem valShamirCircuitVerifier_word (w : Word) :
    valShamirCircuitVerifier (wordToVal w) = boolToVal (shamirCircuitVerifier w) := by
  dsimp only [valShamirCircuitVerifier, shamirCircuitVerifier]
  rw [valUnframeWord_word]
  cases SanthanamMA1LowerBound.unframeWord w with
  | none => rfl
  | some p1 =>
      rcases p1 with ⟨q, ur⟩
      dsimp only [optToVal, valFst, valSnd]
      rw [valUnframeWord_word]
      cases SanthanamMA1LowerBound.unframeWord ur with
      | none => rfl
      | some p2 =>
          rcases p2 with ⟨u, r⟩
          dsimp only [optToVal, valFst, valSnd]
          rw [valParseCircuit_word]
          cases OracleCircuit.parse u with
          | none => rfl
          | some C =>
              dsimp only [optToVal]
              rw [valEvalPure_circuit, valShamirSelfCheck_eq, valAnd_bool]

/-- `valShamirCircuitVerifier` is `ValPolyComp`, compiling the full `tvQBF` `prMA` verifier into a
polynomial-time `BinaryMachine`. -/
theorem shamirCircuitVerifier_valPolyComp : ValPolyComp valShamirCircuitVerifier := by
  have hcomp :=
    vp_opt_bind vp_valUnframeWord
      (vp_opt_bind (vp_comp vp_valUnframeWord (vp_sndOf vp_fst))
        (vp_opt_bind (vp_comp vp_valParseCircuit (vp_fstOf vp_fst))
          (vp_map2 vp_valAnd
            (vp_map2 vp_valEvalPure vp_fst (vp_fstOf vp_p3))
            (vp_map3 vp_valShamirSelfCheck (vp_fstOf vp_p3) vp_fst (vp_sndOf vp_p2)))))
  exact valPolyComp_congr (fun a => by
    have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
    have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
    dsimp only [valShamirCircuitVerifier]
    cases valUnframeWord a with
    | nil => rfl
    | cons _ p1 =>
        simp only [hF, hS]
        cases valUnframeWord (valSnd p1) with
        | nil => rfl
        | cons _ p2 =>
            simp only [hF, hS]
            cases valParseCircuit (valFst p2) with
            | nil => rfl
            | cons _ c => simp only [hF, hS]) hcomp

end ShamirCircuitExec

/-! ## Section 2: Formula Encoding & Exponential Unary Doubler -/

section FormulaEncodeAndExp

private def encBodyBranch (a : Val) : Val :=
  let tag := valFst a; let r1 := valSnd a
  let vl := valFst r1; let vr := valFst (valSnd r1)
  match tag with
  | .nil => .cons .nil (.cons valTrue vr)
  | .cons _ _ => .cons valTrue (.cons .nil (valAppend vl vr))

/-- Serialize `formulaToVal f` into `wordToVal (SATCertificate.encodeBody f)` using variable-count bound `nU`. -/
def valEncodeBody (nU f : Val) : Val :=
  valTreeRec
    (fun _ => .cons .nil (.cons .nil .nil))
    (fun a => .cons valTrue (.cons valTrue (.cons valTrue
      (valAppend (valReplicateBy (valUnaryOfNatBounded (valSnd a) (valFst a)) valTrue) (.cons .nil .nil)))))
    encBodyBranch f nU

/-- `valEncodeBody` agrees with `SATCertificate.encodeBody` when `valSpineLen nU ≥ n`. -/
theorem valEncodeBody_formula {n : Nat} (f : FiniteSearch.Formula n) (nU : Val) (hn : n ≤ valSpineLen nU) :
    valEncodeBody nU (formulaToVal f) = wordToVal (SATCertificate.encodeBody f) := by
  induction f with
  | falsum => rfl
  | var i =>
      dsimp only [valEncodeBody, formulaToVal, valTreeRec, valFst, valSnd, SATCertificate.encodeBody]
      rw [valUnaryOfNatBounded_nat, Nat.min_eq_left (by omega : i.val ≤ valSpineLen nU)]
      have hrep : valReplicateBy (unaryVal i.val) valTrue = wordToVal (List.replicate i.val true) := by
        simpa only [valTrue, valSpineLen_unaryVal] using valReplicateBy_bool (unaryVal i.val) true
      have h0 : Val.cons .nil .nil = wordToVal [false] := rfl
      rw [hrep, h0, valAppend_word]; rfl
  | neg g ih =>
      dsimp only [valEncodeBody, formulaToVal, valTreeRec, encBodyBranch, valFst, valSnd,
        SATCertificate.encodeBody] at ih ⊢
      rw [ih]; rfl
  | conj g₁ g₂ ih₁ ih₂ =>
      dsimp only [valEncodeBody, formulaToVal, valTreeRec, encBodyBranch, valFst, valSnd,
        SATCertificate.encodeBody] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂, valAppend_word]; rfl

/-- `valEncodeBody` is `ValPolyComp` on pairs `.cons nU f`. -/
theorem vp_valEncodeBody : ValPolyComp (fun p => valEncodeBody (valFst p) (valSnd p)) := by
  let onN : Val → Val := fun _ => .cons .nil (.cons .nil .nil)
  let onL : Val → Val := fun a => .cons valTrue (.cons valTrue (.cons valTrue
    (valAppend (valReplicateBy (valUnaryOfNatBounded (valSnd a) (valFst a)) valTrue) (.cons .nil .nil))))
  have hN : ValPolyComp onN := vp_const _
  have hL : ValPolyComp onL :=
    vp_pair (vp_const valTrue) (vp_pair (vp_const valTrue) (vp_pair (vp_const valTrue)
      (vp_map2 vp_valAppend (vp_map2 vp_valReplicateBy (vp_map2 vp_valUnaryOfNatBounded vp_snd vp_fst)
        (vp_const valTrue)) (vp_const (.cons .nil .nil)))))
  have hB : ValPolyComp encBodyBranch :=
    vp_ite vp_fst
      (vp_pair (vp_const valTrue) (vp_pair (vp_const .nil) (vp_map2 vp_valAppend vp_p2 vp_p3)))
      (vp_pair (vp_const .nil) (vp_pair (vp_const valTrue) vp_p3))
  obtain ⟨cL, kL, hcL, hszL⟩ := valPolyComp_size_le hL
  have hbd : ∀ t ctx : Val,
      valTreeBound onN onL encBodyBranch t ctx ((cL + 16) * (2 * encSize (.cons t ctx) + 1) ^ (kL + 1)) := by
    intro t ctx
    set S := encSize (.cons t ctx)
    set B := 2 * S + 1
    have hS1 : 1 ≤ S := encSize_pos _
    have hB1 : 1 ≤ B := by dsimp only [B]; omega
    have hM1 : 16 ≤ cL * B ^ kL + 16 := Nat.le_add_left _ _
    have hmono : ∀ {M₁ M₂ : Nat} (n : Nat) (w : Val), encSize w = n → M₁ ≤ M₂ →
        valTreeBound onN onL encBodyBranch w ctx M₁ →
        valTreeBound onN onL encBodyBranch w ctx M₂ := by
      intro M₁ M₂ n; induction n using Nat.strong_induction_on with
      | h n ihn =>
          intro w hwn hle hw
          cases w with
          | nil => exact Nat.le_trans hw hle
          | cons x1 y1 =>
              cases x1 with
              | nil => exact Nat.le_trans hw hle
              | cons tg1 lx1 =>
                  exact ⟨Nat.le_trans hw.1 hle,
                    ihn _ (by simp [encSize] at hwn; omega) lx1 rfl hle hw.2.1,
                    ihn _ (by simp [encSize] at hwn; omega) y1 rfl hle hw.2.2⟩
    have hgen : ∀ (sz : Nat) (u : Val), encSize u = sz → encSize u ≤ S →
        valTreeBound onN onL encBodyBranch u ctx (encSize u * (cL * B ^ kL + 16)) ∧
        encSize (valTreeRec onN onL encBodyBranch u ctx) ≤ encSize u * (cL * B ^ kL + 16) := by
      intro sz; induction sz using Nat.strong_induction_on with
      | h sz ih =>
          intro u hsz hu
          cases u with
          | nil =>
              have h1 : encSize (onN ctx) ≤ 1 * (cL * B ^ kL + 16) := by
                dsimp only [onN, encSize]; omega
              exact ⟨h1, h1⟩
          | cons a r =>
              cases a with
              | nil =>
                  have harg : encSize (.cons r ctx) ≤ B := by
                    have hctx : encSize ctx ≤ S := by dsimp only [S, encSize]; omega
                    have hr : encSize r ≤ S := by simp only [encSize] at hu; omega
                    dsimp only [encSize, B]; omega
                  have h1 := Nat.le_trans (hszL (.cons r ctx)) (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left harg kL))
                  have hge : 1 ≤ encSize (.cons .nil r) := encSize_pos _
                  have h2 : encSize (onL (.cons r ctx)) ≤ encSize (.cons .nil r) * (cL * B ^ kL + 16) := by
                    nlinarith
                  exact ⟨h2, h2⟩
              | cons tag l =>
                  have hl_lt : encSize l < sz := by simp only [encSize] at hsz; omega
                  have hr_lt : encSize r < sz := by simp only [encSize] at hsz; omega
                  have hl_le : encSize l ≤ S := by omega
                  have hr_le : encSize r ≤ S := by omega
                  obtain ⟨hbl, hsl⟩ := ih (encSize l) hl_lt l rfl hl_le
                  obtain ⟨hbr, hsr⟩ := ih (encSize r) hr_lt r rfl hr_le
                  have hsz_sum : encSize (.cons (.cons tag l) r) = encSize tag + encSize l + encSize r + 2 := by
                    simp only [encSize]; omega
                  have htag1 : 1 ≤ encSize tag := encSize_pos tag
                  have hrec_le : encSize (encBodyBranch (.cons tag (.cons (valTreeRec onN onL encBodyBranch l ctx)
                      (.cons (valTreeRec onN onL encBodyBranch r ctx) ctx)))) ≤
                      encSize (.cons (.cons tag l) r) * (cL * B ^ kL + 16) := by
                    have hsz_t : encSize valTrue = 3 := rfl
                    cases tag with
                    | nil =>
                        dsimp only [encBodyBranch, valFst, valSnd, encSize]
                        have hpos_l := encSize_pos l; nlinarith
                    | cons _ _ =>
                        dsimp only [encBodyBranch, valFst, valSnd]
                        have happ := encSize_valAppend_le (valTreeRec onN onL encBodyBranch l ctx)
                          (valTreeRec onN onL encBodyBranch r ctx)
                        simp only [encSize]; nlinarith
                  refine ⟨⟨hrec_le, hmono _ l rfl (Nat.mul_le_mul_right _ (by omega)) hbl,
                    hmono _ r rfl (Nat.mul_le_mul_right _ (by omega)) hbr⟩, hrec_le⟩
    have ht_le : encSize t ≤ B := by dsimp only [B, S, encSize]; omega
    obtain ⟨hb, _⟩ := hgen (encSize t) t rfl (by dsimp only [S, encSize]; omega)
    have hmul : encSize t * (cL * B ^ kL + 16) ≤ (cL + 16) * B ^ (kL + 1) := by
      have h1 := Nat.mul_le_mul_right (cL * B ^ kL + 16) ht_le
      have h2 : B * (cL * B ^ kL + 16) = cL * B ^ (kL + 1) + 16 * B := by rw [Nat.pow_succ]; ring
      have h3 : B ≤ B ^ (kL + 1) := by
        rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left B (Nat.one_le_pow kL B hB1)
      nlinarith
    exact hmono _ t rfl hmul hb
  have hpoly : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ t ctx : Val,
      valTreeBound onN onL encBodyBranch t ctx (cM * encSize (.cons t ctx) ^ kM) := by
    refine ⟨(cL + 16) * 3 ^ (kL + 1), kL + 1, by
      have := Nat.one_le_pow (kL + 1) 3 (by decide); nlinarith, fun t ctx => ?_⟩
    have hpos := encSize_pos (.cons t ctx)
    have hle : 2 * encSize (.cons t ctx) + 1 ≤ 3 * encSize (.cons t ctx) := by omega
    have hp := Nat.pow_le_pow_left hle (kL + 1)
    rw [Nat.mul_pow] at hp
    have hmon : ∀ {M₁ M₂ : Nat} (n : Nat) (w : Val), encSize w = n → M₁ ≤ M₂ →
        valTreeBound onN onL encBodyBranch w ctx M₁ →
        valTreeBound onN onL encBodyBranch w ctx M₂ := by
      intro M₁ M₂ n; induction n using Nat.strong_induction_on with
      | h n ihn =>
          intro w hwn hle hw
          cases w with
          | nil => exact Nat.le_trans hw hle
          | cons x1 y1 =>
              cases x1 with
              | nil => exact Nat.le_trans hw hle
              | cons tg1 lx1 =>
                  exact ⟨Nat.le_trans hw.1 hle,
                    ihn _ (by simp [encSize] at hwn; omega) lx1 rfl hle hw.2.1,
                    ihn _ (by simp [encSize] at hwn; omega) y1 rfl hle hw.2.2⟩
    exact hmon _ t rfl (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp) (hbd t ctx)
  exact vp_tree hN hL hB hpoly vp_snd vp_fst

/-- Serialize `(qs, f)` into `wordToVal (SelfReduciblePSPACE.encodeQBF qs f)`. -/
def valEncodeQBF (qs f : Val) : Val :=
  valAppend (valAppend (valReplicateBy qs valTrue) (.cons .nil qs)) (valEncodeBody qs f)

/-- `valEncodeQBF` agrees with `SelfReduciblePSPACE.encodeQBF`. -/
theorem valEncodeQBF_eq (qs : List Bool) (f : FiniteSearch.Formula qs.length) :
    valEncodeQBF (wordToVal qs) (formulaToVal f) = wordToVal (SelfReduciblePSPACE.encodeQBF qs f) := by
  dsimp only [valEncodeQBF, SelfReduciblePSPACE.encodeQBF]
  have hrep : valReplicateBy (wordToVal qs) valTrue = wordToVal (List.replicate qs.length true) := by
    simpa only [valTrue, valSpineLen_wordToVal] using valReplicateBy_bool (wordToVal qs) true
  rw [hrep, valEncodeBody_formula f (wordToVal qs) (by rw [valSpineLen_wordToVal])]
  have h0 : Val.cons .nil (wordToVal qs) = wordToVal (false :: qs) := rfl
  rw [h0, valAppend_word, valAppend_word]
  simp only [SATCertificate.unary, List.append_assoc, List.singleton_append]

/-- `valEncodeQBF` is `ValPolyComp` on pairs `.cons qs f`. -/
theorem vp_valEncodeQBF : ValPolyComp (fun p => valEncodeQBF (valFst p) (valSnd p)) :=
  vp_map2 vp_valAppend
    (vp_map2 vp_valAppend (vp_map2 vp_valReplicateBy vp_fst (vp_const valTrue))
      (vp_pair (vp_const .nil) vp_fst))
    vp_valEncodeBody

/-- Build `.cons (unaryVal (2 ^ valSpineLen x - 1)) x` via repeated doubling over `x`. -/
def valExpUnaryPair (x : Val) : Val :=
  let rec loop : Val → Val → Val
    | .nil, acc => acc
    | .cons _ t, acc => loop t (valAppend acc acc)
  .cons (valSnd (loop x (unaryVal 1))) x

/-- `valExpUnaryPair (wordToVal x)` produces `.cons (unaryVal (2 ^ x.length - 1)) (wordToVal x)`. -/
theorem valExpUnaryPair_word (x : Word) :
    valExpUnaryPair (wordToVal x) = .cons (unaryVal (2 ^ x.length - 1)) (wordToVal x) := by
  have hloop : ∀ (w : Word) (k : Nat),
      valExpUnaryPair.loop (wordToVal w) (unaryVal k) = unaryVal (k * 2 ^ w.length) := by
    intro w; induction w with
    | nil => intro k; simp [valExpUnaryPair.loop, wordToVal]
    | cons _ t ih =>
        intro k
        dsimp only [wordToVal, valExpUnaryPair.loop]
        rw [valAppend_unary, ih (k + k)]
        congr 1; rw [List.length_cons, Nat.pow_succ]; ring
  dsimp only [valExpUnaryPair]
  rw [hloop x 1, Nat.one_mul]
  have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_pow x.length 2 (by decide)
  cases h : 2 ^ x.length with
  | zero => omega
  | succ m => simp [unaryVal, valSnd]

/-- `valExpUnaryPair` is `ValExpComp`: constructs `unaryVal (2 ^ |x| - 1)` alongside `wordToVal x`
in single-exponential `EvalExpr` cost `O(2 ^ (2 * |x|))`. -/
theorem valExpUnaryPair_valExpComp : ValExpComp valExpUnaryPair := by
  -- fn 2 (addU p = (u, v)): match p => (u, v) => match u | nil => v | cons _ t => .cons .nil (call 2 (t, v))
  let fn2 : Expr :=
    .matchCons 0 .nil
      (.matchCons 0 (.var 1)
        (.letIn (.cons 1 3)
          (.letIn (.call 2 0)
            (.letIn .nil (.cons 0 1)))))
  -- fn 1 (expLoop p = (xs, acc)): match p => (xs, acc) =>
  --   match xs | nil => acc | cons _ t => call 1 (t, call 2 (acc, acc))
  let fn1 : Expr :=
    .matchCons 0 .nil
      (.matchCons 0 (.var 1)
        (.letIn (.cons 3 3)
          (.letIn (.call 2 0)
            (.letIn (.cons 3 0)
              (.call 1 0)))))
  -- fn 0 (entry x): let u1 = (.nil, .nil) in let p = (x, u1) in let e = call 1 p in
  --   match e | nil => (.nil, x) | cons _ s => (s, x)
  let fn0 : Expr :=
    .letIn .nil
      (.letIn (.cons 0 0)
        (.letIn (.cons 2 0)
          (.letIn (.call 1 0)
            (.matchCons 0 (.cons 3 4) (.cons 1 6)))))
  let fns : List Expr := [fn0, fn1, fn2]
  have hf0 : fns[0]? = some fn0 := rfl
  have hf1 : fns[1]? = some fn1 := rfl
  have hf2 : fns[2]? = some fn2 := rfl
  have hszU : ∀ m, encSize (unaryVal m) = 2 * m + 1 := fun m => by
    induction m with | zero => rfl | succ m ihm => simp [unaryVal, encSize, ihm]; omega
  have hadd : ∀ (a b : Nat),
      EvalExpr fns [.cons (unaryVal a) (unaryVal b)] fn2 (unaryVal (a + b))
        (1600 * (a + b + 1) ^ 2) := by
    intro a; induction a with
    | zero =>
        intro b
        have hinner := EvalExpr.matchNil (fns := fns) (env := [Val.nil, unaryVal b, .cons .nil (unaryVal b)])
          (idx := 0) (onNil := .var 1) (onCons := .letIn (.cons 1 3) (.letIn (.call 2 0) (.letIn .nil (.cons 0 1))))
          rfl (EvalExpr.var (idx := 1) rfl)
        have hfull := EvalExpr.matchCons (fns := fns)
          (env := [.cons .nil (unaryVal b)]) (idx := 0) (onNil := .nil) rfl hinner
        rw [Nat.zero_add]; refine hfull.mono ?_
        dsimp only [encEnvLen, encSize, unaryVal]; rw [hszU b]; nlinarith
    | succ a ih =>
        intro b
        have hstep := ih b
        let env0 : List Val :=
          [Val.nil, unaryVal a, unaryVal (a + 1), unaryVal b, .cons (unaryVal (a + 1)) (unaryVal b)]
        have heq : Val.cons .nil (unaryVal (a + b)) = unaryVal (a + 1 + b) := by rw [Nat.add_right_comm]; rfl
        have hbody : EvalExpr fns env0
            (.letIn (.cons 1 3) (.letIn (.call 2 0) (.letIn .nil (.cons 0 1)))) (unaryVal (a + 1 + b)) _ :=
          EvalExpr.letIn (EvalExpr.cons (i := 1) (j := 3) rfl rfl)
            (EvalExpr.letIn (EvalExpr.call hf2 (argIdx := 0) rfl hstep)
              (EvalExpr.letIn EvalExpr.nil (heq ▸ EvalExpr.cons (i := 0) (j := 1) rfl rfl)))
        have hinner := EvalExpr.matchCons (fns := fns)
          (env := [unaryVal (a + 1), unaryVal b, .cons (unaryVal (a + 1)) (unaryVal b)])
          (idx := 0) (onNil := .var 1) rfl hbody
        have hfull := EvalExpr.matchCons (fns := fns)
          (env := [.cons (unaryVal (a + 1)) (unaryVal b)]) (idx := 0) (onNil := .nil) rfl hinner
        refine hfull.mono ?_
        dsimp only [env0, encEnvLen, encSize]
        rw [hszU (a + 1), hszU a, hszU b, hszU (a + b), hszU (a + 1 + b)]
        nlinarith
  have hloop : ∀ (w : Word) (k : Nat), 1 ≤ k →
      EvalExpr fns [.cons (wordToVal w) (unaryVal k)] fn1 (unaryVal (k * 2 ^ w.length))
        (10000 * (w.length + 1) * (w.length + k * 2 ^ w.length + 1) ^ 2) := by
    intro w; induction w with
    | nil =>
        intro k hk
        have hinner := EvalExpr.matchNil (fns := fns)
          (env := [Val.nil, unaryVal k, .cons .nil (unaryVal k)]) (idx := 0)
          (onNil := .var 1) (onCons := .letIn (.cons 3 3) (.letIn (.call 2 0) (.letIn (.cons 3 0) (.call 1 0))))
          rfl (EvalExpr.var (idx := 1) rfl)
        have hfull := EvalExpr.matchCons (fns := fns)
          (env := [.cons .nil (unaryVal k)]) (idx := 0) (onNil := .nil) rfl hinner
        rw [List.length_nil, Nat.pow_zero, Nat.mul_one]
        refine hfull.mono ?_
        dsimp only [encEnvLen, encSize, wordToVal]; rw [hszU k]; nlinarith
    | cons b t ih =>
        intro k hk
        have hrec := ih (k + k) (by omega)
        have hadd_k := hadd k k
        let env0 : List Val :=
          [boolToVal b, wordToVal t, wordToVal (b :: t), unaryVal k, .cons (wordToVal (b :: t)) (unaryVal k)]
        have hbody : EvalExpr fns env0
            (.letIn (.cons 3 3) (.letIn (.call 2 0) (.letIn (.cons 3 0) (.call 1 0))))
            (unaryVal ((k + k) * 2 ^ t.length)) _ :=
          EvalExpr.letIn (EvalExpr.cons (i := 3) (j := 3) rfl rfl)
            (EvalExpr.letIn (EvalExpr.call hf2 (argIdx := 0) rfl hadd_k)
              (EvalExpr.letIn (EvalExpr.cons (i := 3) (j := 0) rfl rfl)
                (EvalExpr.call hf1 (argIdx := 0) rfl hrec)))
        have hinner := EvalExpr.matchCons (fns := fns)
          (env := [wordToVal (b :: t), unaryVal k, .cons (wordToVal (b :: t)) (unaryVal k)])
          (idx := 0) (onNil := .var 1) rfl hbody
        have hfull := EvalExpr.matchCons (fns := fns)
          (env := [.cons (wordToVal (b :: t)) (unaryVal k)]) (idx := 0) (onNil := .nil) rfl hinner
        have hmul_eq : (k + k) * 2 ^ t.length = k * 2 ^ (b :: t).length := by
          rw [List.length_cons, Nat.pow_succ]; ring
        rw [hmul_eq] at hfull
        refine hfull.mono ?_
        have hbw := encSize_boolToVal b
        have htw := encSize_wordToVal t
        have hpow : 1 ≤ 2 ^ t.length := Nat.one_le_pow t.length 2 (by decide)
        have h2k : 2 * k + 1 ≤ t.length + 1 + k * (2 ^ t.length * 2) + 1 := by nlinarith
        have hadd_sq : (k + k + 1) ^ 2 ≤ (t.length + 1 + k * (2 ^ t.length * 2) + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
        have hrec_sq : (t.length + (k + k) * 2 ^ t.length + 1) ^ 2 ≤
            (t.length + 1 + k * (2 ^ t.length * 2) + 1) ^ 2 :=
          Nat.pow_le_pow_left (by nlinarith) 2
        have hrec_mul : 10000 * (t.length + 1) * (t.length + (k + k) * 2 ^ t.length + 1) ^ 2 ≤
            10000 * (t.length + 1) * (t.length + 1 + k * (2 ^ t.length * 2) + 1) ^ 2 :=
          Nat.mul_le_mul_left _ hrec_sq
        dsimp only [env0, encEnvLen, encSize, wordToVal]
        rw [hszU k, hszU (k + k), hszU (k * 2 ^ (b :: t).length)]
        simp only [List.length_cons, Nat.pow_succ]
        have hstep_eq : (t.length + 1 + 1) * (t.length + 1 + k * (2 ^ t.length * 2) + 1) ^ 2 =
            (t.length + 1) * (t.length + 1 + k * (2 ^ t.length * 2) + 1) ^ 2 +
            (t.length + 1 + k * (2 ^ t.length * 2) + 1) ^ 2 := by ring
        nlinarith
  refine ⟨fns, fn0, 400000, 3, by decide, hf0, fun x => ?_⟩
  rw [valExpUnaryPair_word]
  have hl1 := hloop x 1 (by decide)
  rw [Nat.one_mul] at hl1
  have h1 : 1 ≤ 2 ^ x.length := Nat.one_le_pow x.length 2 (by decide)
  have hpos_eq : unaryVal (2 ^ x.length) = .cons .nil (unaryVal (2 ^ x.length - 1)) := by
    cases h : 2 ^ x.length with | zero => omega | succ m => rfl
  have hmatch : EvalExpr fns
      [unaryVal (2 ^ x.length), .cons (wordToVal x) (unaryVal 1), unaryVal 1, .nil, wordToVal x]
      (.matchCons 0 (.cons 3 4) (.cons 1 6))
      (.cons (unaryVal (2 ^ x.length - 1)) (wordToVal x)) _ :=
    EvalExpr.matchCons (idx := 0) (onNil := .cons 3 4) (by rw [hpos_eq]; rfl) (EvalExpr.cons (i := 1) (j := 6) rfl rfl)
  have hfull : EvalExpr fns [wordToVal x] fn0
      (.cons (unaryVal (2 ^ x.length - 1)) (wordToVal x)) _ :=
    EvalExpr.letIn EvalExpr.nil
      (EvalExpr.letIn (EvalExpr.cons (i := 0) (j := 0) rfl rfl)
        (EvalExpr.letIn (EvalExpr.cons (i := 2) (j := 0) rfl rfl)
          (EvalExpr.letIn (EvalExpr.call hf1 (argIdx := 0) rfl hl1) hmatch)))
  refine hfull.mono ?_
  have hxw := encSize_wordToVal x
  have hlin : x.length ≤ 2 ^ x.length := Nat.le_of_lt Nat.lt_two_pow_self
  have hsub : 2 ^ x.length - 1 ≤ 2 ^ x.length := Nat.sub_le _ _
  have hpow3 : (2 ^ x.length) ^ 3 = 2 ^ (3 * x.length) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hcube : (x.length + 1) * (x.length + 2 ^ x.length + 1) ^ 2 ≤ 18 * 2 ^ (3 * x.length) := by
    have hA : x.length + 1 ≤ 2 * 2 ^ x.length := by omega
    have hB : (x.length + 2 ^ x.length + 1) ^ 2 ≤ 9 * (2 ^ x.length) ^ 2 := by nlinarith
    have hAB := Nat.mul_le_mul hA hB
    have hC : 2 * 2 ^ x.length * (9 * (2 ^ x.length) ^ 2) = 18 * (2 ^ x.length) ^ 3 := by ring
    rw [hC, hpow3] at hAB; exact hAB
  have hpow13 : 2 ^ x.length ≤ 2 ^ (3 * x.length) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  dsimp only [encEnvLen, encSize, unaryVal]
  rw [hszU (2 ^ x.length), hszU (2 ^ x.length - 1)]
  nlinarith

end FormulaEncodeAndExp

/-! ## Section 3: Kannan QBF & `kannanNearMaxQuery_valExpComp` -/

section KannanQBFComp

private def prefStep (a : Val) : Val :=
  let ac := valFst (valSnd a); let target := valSnd (valSnd a)
  let mU := valFst ac; let pU := valSnd ac
  match valDropBy pU target with
  | .nil => ac
  | .cons _ _ =>
      let pClean := valReplicateBy pU .nil
      .cons (.cons .nil mU) (valAppend pClean pClean)

/-- Compute `.cons (unaryVal (prefixVarCount S)) (unaryVal (2 ^ prefixVarCount S))` from `sU = unaryVal S`. -/
def valPrefixVarCount (sU : Val) : Val :=
  let target := .cons .nil sU
  valFoldAux prefStep target (.cons .nil (unaryVal 1)) target

/-- `valPrefixVarCount (unaryVal S)` computes both `prefixVarCount S` and `2 ^ prefixVarCount S` in unary. -/
theorem valPrefixVarCount_unary (S : Nat) :
    valPrefixVarCount (unaryVal S) =
      .cons (unaryVal (KannanTheorem.prefixVarCount S))
        (unaryVal (2 ^ KannanTheorem.prefixVarCount S)) := by
  have hrep_u : ∀ k, valReplicateBy (unaryVal k) .nil = unaryVal k := fun k => by
    rw [valReplicateBy_eq, valSpineLen_unaryVal]
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, listToVal, unaryVal, ih]
  have hgen : ∀ (fuel acc : Nat),
      valFoldAux prefStep (unaryVal fuel) (.cons (unaryVal acc) (unaryVal (2 ^ acc))) (unaryVal (S + 1)) =
      .cons (unaryVal (KannanTheorem.findExp (S + 1) acc fuel))
        (unaryVal (2 ^ KannanTheorem.findExp (S + 1) acc fuel)) := by
    intro fuel; induction fuel with
    | zero => intro acc; simp [valFoldAux, unaryVal, KannanTheorem.findExp]
    | succ fuel ih =>
        intro acc
        change valFoldAux prefStep (unaryVal fuel)
          (match valDropBy (unaryVal (2 ^ acc)) (unaryVal (S + 1)) with
           | .nil => .cons (unaryVal acc) (unaryVal (2 ^ acc))
           | .cons _ _ =>
               let pClean := valReplicateBy (unaryVal (2 ^ acc)) .nil
               .cons (.cons .nil (unaryVal acc)) (valAppend pClean pClean))
          (unaryVal (S + 1)) = _
        have hdrop := valDropBy_eq_nil_iff (unaryVal (2 ^ acc)) (unaryVal (S + 1))
        rw [valSpineLen_unaryVal, valSpineLen_unaryVal] at hdrop
        unfold KannanTheorem.findExp
        by_cases hle : S + 1 ≤ 2 ^ acc
        · rw [hdrop.mpr hle]; simp only [hle, ↓reduceIte]
          have hstay : ∀ (f : Nat), valFoldAux prefStep (unaryVal f)
              (.cons (unaryVal acc) (unaryVal (2 ^ acc))) (unaryVal (S + 1)) =
              .cons (unaryVal acc) (unaryVal (2 ^ acc)) := fun f => by
            induction f with
            | zero => rfl
            | succ f ihf =>
                change valFoldAux prefStep (unaryVal f)
                  (match valDropBy (unaryVal (2 ^ acc)) (unaryVal (S + 1)) with
                   | .nil => .cons (unaryVal acc) (unaryVal (2 ^ acc))
                   | .cons _ _ => _) (unaryVal (S + 1)) = _
                rw [hdrop.mpr hle]; exact ihf
          exact hstay fuel
        · cases hd : valDropBy (unaryVal (2 ^ acc)) (unaryVal (S + 1)) with
          | nil => exact absurd (hdrop.mp hd) hle
          | cons _ _ =>
              simp only [hle, ↓reduceIte]
              rw [hrep_u, valAppend_unary,
                show 2 ^ acc + 2 ^ acc = 2 ^ (acc + 1) by rw [Nat.pow_succ]; omega]
              exact ih (acc + 1)
  unfold valPrefixVarCount KannanTheorem.prefixVarCount
  simpa only [unaryVal, Nat.pow_zero] using hgen (S + 1) 0

/-- `valPrefixVarCount` is `ValPolyComp`. -/
theorem vp_valPrefixVarCount : ValPolyComp valPrefixVarCount := by
  have hstep : ValPolyComp prefStep :=
    vp_ite (vp_map2 vp_valDropBy (vp_sndOf vp_p2) vp_t2)
      (vp_let (vp_map2 vp_valReplicateBy (vp_sndOf vp_p2) (vp_const .nil))
        (vp_pair (vp_pair (vp_const .nil) (vp_fstOf (vp_fstOf (vp_sndOf vp_snd))))
          (vp_map2 vp_valAppend vp_fst vp_fst)))
      vp_p2
  have hrep_sz : ∀ u : Val, encSize (valReplicateBy u .nil) = 2 * valSpineLen u + 1 := fun u => by
    rw [valReplicateBy_eq]
    have hg : ∀ k, encSize (listToVal (fun _ : Unit => Val.nil) (List.replicate k ())) = 2 * k + 1 := fun k => by
      induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, listToVal, encSize, ih]; omega
    exact hg (valSpineLen u)
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound prefStep xs acc ctx (16 * encSize (.cons xs (.cons acc ctx)) + 16) := by
    intro xs acc ctx
    set S := encSize (.cons xs (.cons acc ctx))
    have hgen : ∀ (ys ac : Val) (M : Nat), encSize ac ≤ M →
        encSize (valFst ac) + 2 * valSpineLen ys ≤ 3 * S + 4 →
        encSize (valSnd ac) ≤ 4 * S + 4 →
        encSize (valFst ac) + 2 * valSpineLen ys + 4 * S + 16 ≤ M →
        valFoldBound prefStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac M ha _ _ _; exact ha
      | cons _ t ihch iht =>
          clear ihch; intro ac M ha h1 h2 hM
          refine ⟨ha, ?_⟩
          have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
          have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
          change valFoldBound prefStep t
            (match valDropBy (valSnd ac) ctx with
             | .nil => ac
             | .cons _ _ =>
                 let pClean := valReplicateBy (valSnd ac) .nil
                 .cons (.cons .nil (valFst ac)) (valAppend pClean pClean)) ctx M
          cases hd : valDropBy (valSnd ac) ctx with
          | nil =>
              exact iht ac M ha (by simp [valSpineLen] at h1; omega) h2 (by simp [valSpineLen] at hM; omega)
          | cons _ _ =>
              have hlt : valSpineLen (valSnd ac) < valSpineLen ctx := by
                have hiff := valDropBy_eq_nil_iff (valSnd ac) ctx
                by_contra hge
                have := hiff.mpr (by omega); rw [this] at hd; cases hd
              have hctx : valSpineLen ctx ≤ S :=
                Nat.le_trans (valSpineLen_le_encSize ctx) (by dsimp only [S, encSize]; omega)
              have hrc := hrep_sz (valSnd ac)
              have happ := encSize_valAppend_le (valReplicateBy (valSnd ac) .nil) (valReplicateBy (valSnd ac) .nil)
              simp only [valSpineLen] at h1 hM
              exact iht _ M (by simp only [encSize]; omega)
                (by simp only [hF, encSize]; omega)
                (by simp only [hS]; omega)
                (by simp only [hF, encSize]; omega)
    have hacc : encSize acc ≤ S := by dsimp only [S, encSize]; omega
    have hsub : encSize (valFst acc) ≤ encSize acc ∧ encSize (valSnd acc) ≤ encSize acc := by
      cases acc with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
    have hsp := valSpineLen_le_encSize xs
    exact hgen xs acc (16 * S + 16) (by omega) (by dsimp only [S, encSize]; omega) (by omega)
      (by dsimp only [S, encSize]; omega)
  exact vp_fold hstep ⟨32, 1, by decide, fun x ac ct => by
    have hpos := encSize_pos (.cons x (.cons ac ct))
    simp only [Nat.pow_one]
    exact valFoldBound_mono (by omega) (hbd x ac ct)⟩
    (vp_pair (vp_const .nil) vp_id) (vp_const (.cons .nil (unaryVal 1))) (vp_pair (vp_const .nil) vp_id)

/-- Exact binary-position formula for `wordIndex m z` on length-`m` words: `wordToNat z.reverse`. -/
theorem wordIndex_eq_wordToNat_reverse {m : Nat} {z : Word} (hz : z.length = m) :
    ConstructiveKarpLipton.wordIndex m z = SanthanamMA1LowerBound.wordToNat z.reverse := by
  have hpos_app : ∀ (xs ys : List Word) (w : Word), w ∉ xs →
      ConstructiveKarpLipton.wordPos (xs ++ ys) w = xs.length + ConstructiveKarpLipton.wordPos ys w := by
    intro xs; induction xs with
    | nil => intro ys w _; simp [ConstructiveKarpLipton.wordPos]
    | cons a xs ih =>
        intro ys w hnot
        have hne : w ≠ a := fun h => hnot (h ▸ List.mem_cons_self)
        have hnot' : w ∉ xs := fun h => hnot (List.mem_cons_of_mem a h)
        simp only [List.cons_append, ConstructiveKarpLipton.wordPos, hne, ↓reduceIte,
          List.length_cons, ih ys w hnot']; omega
  have hpos_map : ∀ (b : Bool) (xs : List Word) (w : Word), w ∈ xs →
      ConstructiveKarpLipton.wordPos (xs.map (b :: ·)) (b :: w) = ConstructiveKarpLipton.wordPos xs w := by
    intro b xs; induction xs with
    | nil => intro _ h; cases h
    | cons a xs ih =>
        intro w hw
        simp only [List.map_cons, ConstructiveKarpLipton.wordPos]
        by_cases hwa : w = a
        · subst hwa; simp
        · have hne : (b :: w) ≠ (b :: a) := fun h => hwa (List.cons.inj h).2
          rcases List.mem_cons.mp hw with rfl | hw'
          · exact absurd rfl hwa
          · simp only [hwa, hne, ↓reduceIte, ih w hw']
  have hpos_head : ∀ (b : Bool) (xs : List Word) (w : Word),
      ((!b) :: w) ∉ xs.map (b :: ·) := by
    intro b xs w hmem
    rcases List.mem_map.mp hmem with ⟨u, _, hu⟩
    have hb := (List.cons.inj hu).1
    cases b <;> cases hb
  have hpos_in_left : ∀ (xs ys : List Word) (w : Word), w ∈ xs →
      ConstructiveKarpLipton.wordPos (xs ++ ys) w = ConstructiveKarpLipton.wordPos xs w := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons a xs ih =>
        intro ys w hw
        simp only [List.cons_append, ConstructiveKarpLipton.wordPos]
        by_cases hwa : w = a
        · simp [hwa]
        · rcases List.mem_cons.mp hw with rfl | hw'
          · exact absurd rfl hwa
          · simp [hwa, ih ys w hw']
  have hwt_app : ∀ (u : Word) (b : Bool),
      SanthanamMA1LowerBound.wordToNat (u ++ [b]) =
        SanthanamMA1LowerBound.wordToNat u + (if b then 2 ^ u.length else 0) := by
    intro u; induction u with
    | nil => intro b; cases b <;> rfl
    | cons a t ih =>
        intro b
        simp only [List.cons_append, SanthanamMA1LowerBound.wordToNat, ih b, List.length_cons, Nat.pow_succ]
        cases a <;> cases b <;> simp <;> omega
  subst hz
  induction z with
  | nil => rfl
  | cons b t ih =>
      dsimp only [ConstructiveKarpLipton.wordIndex, List.length_cons, ConstructiveKarpLipton.wordsOfLen]
      rw [List.reverse_cons, hwt_app, List.length_reverse, ← ih]
      have hmem : t ∈ ConstructiveKarpLipton.wordsOfLen t.length :=
        (ConstructiveKarpLipton.mem_wordsOfLen_iff t.length t).mpr rfl
      cases b with
      | false =>
          rw [hpos_in_left _ _ _ (List.mem_map.mpr ⟨t, hmem, rfl⟩), hpos_map false _ t hmem]
          simp [ConstructiveKarpLipton.wordIndex]
      | true =>
          have hnot : (true :: t) ∉ (ConstructiveKarpLipton.wordsOfLen t.length).map (false :: ·) :=
            hpos_head false _ t
          rw [hpos_app _ _ _ hnot, List.length_map, ConstructiveKarpLipton.wordsOfLen_length,
            hpos_map true _ t hmem]
          simp only [↓reduceIte, ConstructiveKarpLipton.wordIndex]; omega

/-- Bit lookup inside `(wordsOfLen m).getD idx []`: for `idx < 2 ^ m`, the `u`-th bit equals
`decide (u < m) && idx.testBit (m - 1 - u)`. -/
theorem wordsOfLen_getD_lookup :
    ∀ (m idx u : Nat), idx < 2 ^ m →
      OracleCircuit.lookup ((ConstructiveKarpLipton.wordsOfLen m).getD idx []) u =
        (decide (u < m) && idx.testBit (m - 1 - u)) := by
  intro m; induction m with
  | zero =>
      intro idx u hidx
      have h0 : idx = 0 := by simp at hidx; omega
      subst h0; simp [ConstructiveKarpLipton.wordsOfLen, OracleCircuit.lookup]
  | succ m ih =>
      intro idx u hidx
      have hlenL : ((ConstructiveKarpLipton.wordsOfLen m).map (false :: ·)).length = 2 ^ m := by
        rw [List.length_map, ConstructiveKarpLipton.wordsOfLen_length]
      have hget : ∀ (xs ys : List Word) (i : Nat),
          (xs ++ ys).getD i [] = if i < xs.length then xs.getD i [] else ys.getD (i - xs.length) [] := by
        intro xs ys i
        simp only [List.getD_eq_getElem?_getD]
        by_cases hi : i < xs.length
        · rw [List.getElem?_append_left hi]; simp [hi]
        · rw [List.getElem?_append_right (Nat.le_of_not_lt hi)]; simp [hi]
      have hgetMap : ∀ (b : Bool) (xs : List Word) (i : Nat), i < xs.length →
          (xs.map (b :: ·)).getD i [] = b :: xs.getD i [] := by
        intro b xs i hi
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hi,
          Option.map_some, Option.getD_some]
      dsimp only [ConstructiveKarpLipton.wordsOfLen]
      rw [hget, hlenL]
      rw [Nat.pow_succ] at hidx
      by_cases hlt : idx < 2 ^ m
      · simp only [hlt, ↓reduceIte]
        rw [hgetMap false _ idx (by rw [ConstructiveKarpLipton.wordsOfLen_length]; exact hlt)]
        cases u with
        | zero =>
            simp only [OracleCircuit.lookup, List.getElem?_cons_zero, Option.getD_some,
              Nat.succ_pos, decide_true, Bool.true_and, Nat.add_sub_cancel, Nat.sub_zero]
            have htb : idx.testBit m = false := Nat.testBit_eq_false_of_lt hlt
            rw [htb]
        | succ u =>
            simp only [OracleCircuit.lookup, List.getElem?_cons_succ]
            change OracleCircuit.lookup ((ConstructiveKarpLipton.wordsOfLen m).getD idx []) u = _
            rw [ih idx u hlt]
            have hsub : m + 1 - 1 - (u + 1) = m - 1 - u := by omega
            have hcmp : decide (u < m) = decide (u + 1 < m + 1) := by
              by_cases h : u < m <;> simp [h]
            rw [hsub, hcmp]
      · simp only [hlt, ↓reduceIte]
        have hlt2 : idx - 2 ^ m < 2 ^ m := by omega
        rw [hgetMap true _ (idx - 2 ^ m) (by rw [ConstructiveKarpLipton.wordsOfLen_length]; exact hlt2)]
        cases u with
        | zero =>
            simp only [OracleCircuit.lookup, List.getElem?_cons_zero, Option.getD_some,
              Nat.succ_pos, decide_true, Bool.true_and, Nat.add_sub_cancel, Nat.sub_zero]
            have hdiv : idx / 2 ^ m = 1 := by
              have h1 : 1 * 2 ^ m ≤ idx := by omega
              have h2 : idx < 2 * 2 ^ m := by omega
              exact Nat.div_eq_of_lt_le h1 h2
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; rfl
        | succ u =>
            simp only [OracleCircuit.lookup, List.getElem?_cons_succ]
            change OracleCircuit.lookup ((ConstructiveKarpLipton.wordsOfLen m).getD (idx - 2 ^ m) []) u = _
            rw [ih (idx - 2 ^ m) u hlt2]
            have hsub : m + 1 - 1 - (u + 1) = m - 1 - u := by omega
            have hcmp : decide (u < m) = decide (u + 1 < m + 1) := by
              by_cases h : u < m <;> simp [h]
            rw [hsub, hcmp]
            by_cases hum : u + 1 < m + 1
            · simp only [hum, decide_true, Bool.true_and]
              have hidx_eq : idx = (idx - 2 ^ m) + 2 ^ m := by omega
              have hdiv_eq : (idx - 2 ^ m + 2 ^ m) / 2 ^ (m - 1 - u) =
                  (idx - 2 ^ m) / 2 ^ (m - 1 - u) + 2 ^ (u + 1) := by
                have hexp : 2 ^ m = 2 ^ (m - 1 - u) * 2 ^ (u + 1) := by
                  rw [← Nat.pow_add]; congr 1; omega
                rw [hexp, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide))]
              rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
              conv_rhs => rw [hidx_eq, hdiv_eq]
              have hpow2 : 2 ^ (u + 1) = 2 * 2 ^ u := by rw [Nat.pow_succ, Nat.mul_comm]
              rw [hpow2, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod,
                Nat.add_mul_mod_self_left]
            · simp [hum]

/-- Formula negation in `Val`: corresponds to `FiniteSearch.Formula.neg`. -/
def valFNeg (g : Val) : Val := .cons (.cons .nil .nil) g
/-- Formula conjunction in `Val`: corresponds to `FiniteSearch.Formula.conj`. -/
def valFConj (a b : Val) : Val := .cons (.cons valTrue a) b
/-- Constant-true formula `.neg .falsum` in `Val`. -/
def valFTrue : Val := valFNeg .nil
/-- Formula disjunction `a ∨ b` in `Val`. -/
def valFDisj (a b : Val) : Val := valFNeg (valFConj (valFNeg a) (valFNeg b))
/-- Formula implication `a → b` in `Val`. -/
def valFImpl (a b : Val) : Val := valFDisj (valFNeg a) b
/-- Formula biconditional `a ↔ b` in `Val`. -/
def valFIff (a b : Val) : Val := valFConj (valFImpl a b) (valFImpl b a)
/-- Formula exclusive-OR `a ⊕ b` in `Val`. -/
def valFXor (a b : Val) : Val := valFDisj (valFConj a (valFNeg b)) (valFConj (valFNeg a) b)
/-- Safe variable formula `fVarSafe V i` in `Val`. -/
def valFVarSafe (V i : Val) : Val :=
  match valNatLt (.cons i V) with
  | .nil => .nil
  | .cons _ _ => .cons .nil i

/-- `valFVarSafe` agrees with `SanthanamMA1LowerBound.fVarSafe`. -/
theorem valFVarSafe_nat (V i : Nat) :
    valFVarSafe (natToVal V) (natToVal i) = formulaToVal (SanthanamMA1LowerBound.fVarSafe V i) := by
  dsimp only [valFVarSafe, SanthanamMA1LowerBound.fVarSafe]
  rw [valNatLt_nat]
  by_cases h : i < V <;> simp [h, boolToVal, formulaToVal]

/-- `valFNeg` is `ValPolyComp`. -/
theorem vp_valFNeg : ValPolyComp valFNeg := vp_pair (vp_const (.cons .nil .nil)) vp_id
/-- `valFConj` is `ValPolyComp` on pairs `.cons a b`. -/
theorem vp_valFConj : ValPolyComp (fun p => valFConj (valFst p) (valSnd p)) :=
  vp_pair (vp_pair (vp_const valTrue) vp_fst) vp_snd
/-- `valFDisj` is `ValPolyComp` on pairs `.cons a b`. -/
theorem vp_valFDisj : ValPolyComp (fun p => valFDisj (valFst p) (valSnd p)) := by
  have h := vp_comp vp_valFNeg (vp_map2 vp_valFConj (vp_comp vp_valFNeg vp_fst) (vp_comp vp_valFNeg vp_snd))
  exact valPolyComp_congr (fun _ => rfl) h
/-- `valFImpl` is `ValPolyComp` on pairs `.cons a b`. -/
theorem vp_valFImpl : ValPolyComp (fun p => valFImpl (valFst p) (valSnd p)) := by
  have h := vp_map2 vp_valFDisj (vp_comp vp_valFNeg vp_fst) vp_snd
  exact valPolyComp_congr (fun _ => rfl) h
/-- `valFIff` is `ValPolyComp` on pairs `.cons a b`. -/
theorem vp_valFIff : ValPolyComp (fun p => valFIff (valFst p) (valSnd p)) := by
  have h := vp_map2 vp_valFConj vp_valFImpl (vp_map2 vp_valFImpl vp_snd vp_fst)
  exact valPolyComp_congr (fun _ => rfl) h
/-- `valFXor` is `ValPolyComp` on pairs `.cons a b`. -/
theorem vp_valFXor : ValPolyComp (fun p => valFXor (valFst p) (valSnd p)) := by
  have h := vp_map2 vp_valFDisj
    (vp_map2 vp_valFConj vp_fst (vp_comp vp_valFNeg vp_snd))
    (vp_map2 vp_valFConj (vp_comp vp_valFNeg vp_fst) vp_snd)
  exact valPolyComp_congr (fun _ => rfl) h
/-- `valFVarSafe` is `ValPolyComp` on pairs `.cons V i`. -/
theorem vp_valFVarSafe : ValPolyComp (fun p => valFVarSafe (valFst p) (valSnd p)) :=
  vp_ite (vp_map2 vp_valNatLt vp_snd vp_fst) (vp_pair (vp_const .nil) vp_snd) (vp_const .nil)

/-- Right-folded conjunction of a `Val`-encoded list of formulas (`fAndList`). -/
def valFAndList (fs : Val) : Val :=
  valFoldAux (fun a => valFConj (valFst a) (valFst (valSnd a))) (valRev fs) valFTrue .nil

/-- `valFAndList` agrees with `SanthanamMA1LowerBound.fAndList`. -/
theorem valFAndList_list {V : Nat} (fs : List (FiniteSearch.Formula V)) :
    valFAndList (listToVal formulaToVal fs) = formulaToVal (SanthanamMA1LowerBound.fAndList fs) := by
  have happ : ∀ (xs ys : List (FiniteSearch.Formula V)) (acc : Val),
      valFoldAux (fun a => valFConj (valFst a) (valFst (valSnd a)))
        (listToVal formulaToVal (xs ++ ys)) acc .nil =
      valFoldAux (fun a => valFConj (valFst a) (valFst (valSnd a)))
        (listToVal formulaToVal ys)
        (valFoldAux (fun a => valFConj (valFst a) (valFst (valSnd a)))
          (listToVal formulaToVal xs) acc .nil) .nil := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons _ _ ih => intro ys acc; exact ih ys _
  dsimp only [valFAndList]; rw [valRev_list]
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [List.reverse_cons, happ, ih]; rfl

/-- `valFAndList` is `ValPolyComp`. -/
theorem vp_valFAndList : ValPolyComp valFAndList :=
  vp_fold_add (vp_map2 vp_valFConj vp_fst vp_p2) 8 1
    (fun h ac ct => by
      have h1 : encSize (valFConj h ac) = 5 + encSize h + encSize ac := by
        dsimp only [valFConj, encSize, valTrue, boolToVal]; omega
      change encSize (valFConj h ac) ≤ _; rw [h1]; have := encSize_pos ct; simp only [Nat.pow_one]; omega)
    vp_valRev (vp_const valFTrue) (vp_const .nil)

/-- Right-folded disjunction of a `Val`-encoded list of formulas (`fOrList`). -/
def valFOrList (fs : Val) : Val :=
  valFoldAux (fun a => valFDisj (valFst a) (valFst (valSnd a))) (valRev fs) .nil .nil

/-- `valFOrList` agrees with `SanthanamMA1LowerBound.fOrList`. -/
theorem valFOrList_list {V : Nat} (fs : List (FiniteSearch.Formula V)) :
    valFOrList (listToVal formulaToVal fs) = formulaToVal (SanthanamMA1LowerBound.fOrList fs) := by
  have happ : ∀ (xs ys : List (FiniteSearch.Formula V)) (acc : Val),
      valFoldAux (fun a => valFDisj (valFst a) (valFst (valSnd a)))
        (listToVal formulaToVal (xs ++ ys)) acc .nil =
      valFoldAux (fun a => valFDisj (valFst a) (valFst (valSnd a)))
        (listToVal formulaToVal ys)
        (valFoldAux (fun a => valFDisj (valFst a) (valFst (valSnd a)))
          (listToVal formulaToVal xs) acc .nil) .nil := by
    intro xs; induction xs with
    | nil => intro _ _; rfl
    | cons _ _ ih => intro ys acc; exact ih ys _
  dsimp only [valFOrList]; rw [valRev_list]
  induction fs with
  | nil => rfl
  | cons f fs ih => rw [List.reverse_cons, happ, ih]; rfl

/-- `valFOrList` is `ValPolyComp`. -/
theorem vp_valFOrList : ValPolyComp valFOrList := by
  have hstep : ValPolyComp (fun a => valFDisj (valFst a) (valFst (valSnd a))) := by
    have h0 := vp_map2 vp_valFDisj vp_fst vp_p2
    exact valPolyComp_congr (fun _ => rfl) h0
  exact vp_fold_add hstep 16 1
    (fun h ac ct => by
      have h1 : encSize (valFDisj h ac) = 17 + encSize h + encSize ac := by
        dsimp only [valFDisj, valFNeg, valFConj, encSize, valTrue, boolToVal]; omega
      change encSize (valFDisj h ac) ≤ _
      have := encSize_pos h; have := encSize_pos ct; rw [h1]; simp only [Nat.pow_one]; omega)
    vp_valRev (vp_const .nil) (vp_const .nil)

/-- Map `item (.cons (natToVal i) ctx)` over `i ∈ List.range (valSpineLen u)` in `Val`. -/
def valRangeMap (item : Val → Val) (u ctx : Val) : Val :=
  valRev (valSnd (valFoldAux
    (fun s => .cons (.cons .nil (valFst (valFst (valSnd s))))
      (.cons (item (.cons (valListLen (valFst (valFst (valSnd s)))) (valSnd (valSnd s))))
        (valSnd (valFst (valSnd s)))))
    u (.cons .nil .nil) ctx))

/-- `valRangeMap` agrees with `(List.range (valSpineLen u)).map f`. -/
theorem valRangeMap_eq {α : Type} (enc : α → Val) (item : Val → Val) (f : Nat → α) (u ctx : Val)
    (hitem : ∀ i : Nat, item (.cons (natToVal i) ctx) = enc (f i)) :
    valRangeMap item u ctx = listToVal enc ((List.range (valSpineLen u)).map f) := by
  have hgen : ∀ (v : Val) (k : Nat) (acc : List α),
      valSnd (valFoldAux
        (fun s => .cons (.cons .nil (valFst (valFst (valSnd s))))
          (.cons (item (.cons (valListLen (valFst (valFst (valSnd s)))) (valSnd (valSnd s))))
            (valSnd (valFst (valSnd s)))))
        v (.cons (unaryVal k) (listToVal enc acc)) ctx) =
      listToVal enc ((((List.range (valSpineLen v)).map (fun j => f (k + j))).reverse) ++ acc) := by
    intro v; induction v with
    | nil => intro k acc; simp [valFoldAux, valSnd, valSpineLen]
    | cons _ t _ iht =>
        intro k acc
        change valSnd (valFoldAux _ t
          (.cons (unaryVal (k + 1)) (.cons (item (.cons (valListLen (unaryVal k)) ctx)) (listToVal enc acc)))
          ctx) = _
        rw [valListLen_eq, valSpineLen_unaryVal, hitem k]
        have h1 := iht (k + 1) (f k :: acc)
        dsimp only [listToVal] at h1 ⊢
        rw [h1]; congr 1
        simp only [valSpineLen, Nat.add_comm 1 (valSpineLen t), List.range_succ_eq_map,
          List.map_cons, List.map_map, List.reverse_cons, List.append_assoc, List.singleton_append,
          Nat.add_zero]
        have hfun : (fun j => f (k + 1 + j)) = (fun j => f (k + j)) ∘ Nat.succ := by
          ext j; simp only [Function.comp_def]; congr 1; omega
        rw [hfun]
  have h0 := hgen u 0 []
  simp only [unaryVal, listToVal, Nat.zero_add, List.append_nil] at h0
  dsimp only [valRangeMap]; rw [h0, valRev_list, List.reverse_reverse]

/-- `valRangeMap item` is `ValPolyComp` whenever `item` is `ValPolyComp`. -/
theorem vp_valRangeMap {item u ctx : Val → Val}
    (hitem : ValPolyComp item) (hu : ValPolyComp u) (hctx : ValPolyComp ctx) :
    ValPolyComp (fun a => valRangeMap item (u a) (ctx a)) :=
  vp_comp vp_valRev (vp_sndOf (vp_comp (vp_indexedPushFold hitem) (vp_pair hu hctx)))

/-- Flatten a `Val`-encoded list of lists (`List.flatten`). -/
def valFlatten (xss : Val) : Val :=
  valFoldAux (fun a => valAppend (valFst a) (valFst (valSnd a))) (valRev xss) .nil .nil

/-- `valFlatten` agrees with `List.flatten` on `listToVal`. -/
theorem valFlatten_list {α : Type} (enc : α → Val) (xss : List (List α)) :
    valFlatten (listToVal (listToVal enc) xss) = listToVal enc xss.flatten := by
  have happ : ∀ (as bs : List (List α)) (acc : Val),
      valFoldAux (fun a => valAppend (valFst a) (valFst (valSnd a)))
        (listToVal (listToVal enc) (as ++ bs)) acc .nil =
      valFoldAux (fun a => valAppend (valFst a) (valFst (valSnd a)))
        (listToVal (listToVal enc) bs)
        (valFoldAux (fun a => valAppend (valFst a) (valFst (valSnd a)))
          (listToVal (listToVal enc) as) acc .nil) .nil := by
    intro as; induction as with | nil => intro _ _; rfl | cons _ _ ih => intro bs acc; exact ih bs _
  dsimp only [valFlatten]; rw [valRev_list]
  induction xss with
  | nil => rfl
  | cons xs rest ih =>
      rw [List.reverse_cons, happ, ih]
      change valAppend (listToVal enc xs) (listToVal enc rest.flatten) = _
      rw [valAppend_list]; rfl

/-- `valFlatten` is `ValPolyComp`. -/
theorem vp_valFlatten : ValPolyComp valFlatten :=
  vp_fold_add (vp_map2 vp_valAppend vp_fst vp_p2) 2 1
    (fun h ac ct => by
      have := encSize_valAppend_le h ac; have := encSize_pos ct
      simp only [Nat.pow_one]; change encSize (valAppend h ac) ≤ _; omega)
    vp_valRev (vp_const .nil) (vp_const .nil)

/-- Exact-one constraint `fExactOne w (fun i => fVarSafe V (off + i * stride))` in `Val`. -/
def valFExactOneStride (V off stride wU : Val) : Val :=
  let orPart := valFOrList (valRangeMap
    (fun p =>
      let i := valFst p; let c := valSnd p
      valFVarSafe (valFst c) (valNatAdd (.cons (valFst (valSnd c)) (valNatMul (.cons i (valSnd (valSnd c)))))))
    wU (.cons V (.cons off stride)))
  let amoPart := valFAndList (valFlatten (valRangeMap
    (fun p =>
      let i := valFst p; let c := valSnd p
      let VV := valFst c; let o := valFst (valSnd c)
      let st := valFst (valSnd (valSnd c)); let w := valSnd (valSnd (valSnd c))
      let iU := valUnaryOfNatBounded w i
      let xi := valFVarSafe VV (valNatAdd (.cons o (valNatMul (.cons i st))))
      valRangeMap
        (fun q =>
          let j := valFst q; let d := valSnd q
          valFNeg (valFConj
            (valFVarSafe (valFst d)
              (valNatAdd (.cons (valFst (valSnd d)) (valNatMul (.cons j (valFst (valSnd (valSnd d))))))))
            (valSnd (valSnd (valSnd d)))))
        iU (.cons VV (.cons o (.cons st xi))))
    wU (.cons V (.cons off (.cons stride wU)))))
  valFConj orPart amoPart

/-- `valFExactOneStride` agrees with `SanthanamMA1LowerBound.fExactOne`. -/
theorem valFExactOneStride_eq (V off stride w : Nat) :
    valFExactOneStride (natToVal V) (natToVal off) (natToVal stride) (unaryVal w) =
      formulaToVal (SanthanamMA1LowerBound.fExactOne w (fun i =>
        SanthanamMA1LowerBound.fVarSafe V (off + i * stride))) := by
  dsimp only [valFExactOneStride, SanthanamMA1LowerBound.fExactOne, SanthanamMA1LowerBound.fAtMostOne]
  have hor : valRangeMap
      (fun p => valFVarSafe (valFst (valSnd p))
        (valNatAdd (.cons (valFst (valSnd (valSnd p))) (valNatMul (.cons (valFst p) (valSnd (valSnd (valSnd p))))))))
      (unaryVal w) (.cons (natToVal V) (.cons (natToVal off) (natToVal stride))) =
      listToVal formulaToVal ((List.range w).map fun i => SanthanamMA1LowerBound.fVarSafe V (off + i * stride)) := by
    have h1 := valRangeMap_eq formulaToVal
      (fun p => valFVarSafe (valFst (valSnd p))
        (valNatAdd (.cons (valFst (valSnd (valSnd p))) (valNatMul (.cons (valFst p) (valSnd (valSnd (valSnd p))))))))
      (fun i => SanthanamMA1LowerBound.fVarSafe V (off + i * stride))
      (unaryVal w) (.cons (natToVal V) (.cons (natToVal off) (natToVal stride)))
      (fun i => by dsimp only [valFst, valSnd]; rw [valNatMul_nat, valNatAdd_nat, valFVarSafe_nat])
    rwa [valSpineLen_unaryVal] at h1
  let innerFn : Val → Val := fun q =>
    let j := valFst q; let d := valSnd q
    valFNeg (valFConj
      (valFVarSafe (valFst d)
        (valNatAdd (.cons (valFst (valSnd d)) (valNatMul (.cons j (valFst (valSnd (valSnd d))))))))
      (valSnd (valSnd (valSnd d))))
  let outerFn : Val → Val := fun p =>
    let i := valFst p; let c := valSnd p
    let VV := valFst c; let o := valFst (valSnd c)
    let st := valFst (valSnd (valSnd c)); let ww := valSnd (valSnd (valSnd c))
    let iU := valUnaryOfNatBounded ww i
    let xi := valFVarSafe VV (valNatAdd (.cons o (valNatMul (.cons i st))))
    valRangeMap innerFn iU (.cons VV (.cons o (.cons st xi)))
  have hamo : valRangeMap outerFn (unaryVal w)
      (.cons (natToVal V) (.cons (natToVal off) (.cons (natToVal stride) (unaryVal w)))) =
      listToVal (listToVal formulaToVal)
        ((List.range w).map fun i =>
          (List.range (min i w)).map fun j =>
            .neg (.conj (SanthanamMA1LowerBound.fVarSafe V (off + j * stride))
              (SanthanamMA1LowerBound.fVarSafe V (off + i * stride)))) := by
    have h1 := valRangeMap_eq (listToVal formulaToVal) outerFn
      (fun i => (List.range (min i w)).map fun j =>
        .neg (.conj (SanthanamMA1LowerBound.fVarSafe V (off + j * stride))
          (SanthanamMA1LowerBound.fVarSafe V (off + i * stride))))
      (unaryVal w) (.cons (natToVal V) (.cons (natToVal off) (.cons (natToVal stride) (unaryVal w))))
      (fun i => by
        dsimp only [outerFn, valFst, valSnd]
        rw [valNatMul_nat, valNatAdd_nat, valFVarSafe_nat, valUnaryOfNatBounded_nat, valSpineLen_unaryVal]
        have h2 := valRangeMap_eq formulaToVal innerFn
          (fun j => FiniteSearch.Formula.neg (.conj (SanthanamMA1LowerBound.fVarSafe V (off + j * stride))
            (SanthanamMA1LowerBound.fVarSafe V (off + i * stride))))
          (unaryVal (min i w))
          (.cons (natToVal V) (.cons (natToVal off) (.cons (natToVal stride)
            (formulaToVal (SanthanamMA1LowerBound.fVarSafe V (off + i * stride))))))
          (fun j => by
            dsimp only [innerFn, valFst, valSnd]
            rw [valNatMul_nat, valNatAdd_nat, valFVarSafe_nat]; rfl)
        rwa [valSpineLen_unaryVal] at h2)
    rwa [valSpineLen_unaryVal] at h1
  rw [hor, valFOrList_list, hamo, valFlatten_list]
  have hflat : ((List.range w).map fun i =>
      (List.range (min i w)).map fun j =>
        FiniteSearch.Formula.neg (.conj (SanthanamMA1LowerBound.fVarSafe V (off + j * stride))
          (SanthanamMA1LowerBound.fVarSafe V (off + i * stride)))).flatten =
      (List.range w).flatMap fun i =>
        (List.range i).map fun j =>
          FiniteSearch.Formula.neg (.conj (SanthanamMA1LowerBound.fVarSafe V (off + j * stride))
            (SanthanamMA1LowerBound.fVarSafe V (off + i * stride))) := by
    have hfl : ∀ {α β : Type} (l : List α) (g : α → List β), (l.map g).flatten = l.flatMap g := by
      intro α β l g; induction l with | nil => rfl | cons a t ih => simp [List.flatMap_cons, ih]
    rw [← hfl]; congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi; rw [Nat.min_eq_left (Nat.le_of_lt hi)]
  rw [hflat, valFAndList_list]; rfl

/-- `valFExactOneStride` is `ValPolyComp` on 4-tuples `.cons V (.cons off (.cons stride wU))`. -/
theorem vp_valFExactOneStride :
    ValPolyComp (fun a => valFExactOneStride (valFst a) (valFst (valSnd a)) (valFst (valSnd (valSnd a)))
      (valSnd (valSnd (valSnd a)))) := by
  have h1 : ValPolyComp (fun p =>
      valFVarSafe (valFst (valSnd p))
        (valNatAdd (.cons (valFst (valSnd (valSnd p))) (valNatMul (.cons (valFst p) (valSnd (valSnd (valSnd p)))))))) :=
    vp_map2 vp_valFVarSafe (vp_fstOf vp_snd)
      (vp_map2 vp_valNatAdd (vp_fstOf (vp_sndOf vp_snd)) (vp_map2 vp_valNatMul vp_fst (vp_sndOf (vp_sndOf vp_snd))))
  have h2inner : ValPolyComp (fun q =>
      valFNeg (valFConj
        (valFVarSafe (valFst (valSnd q))
          (valNatAdd (.cons (valFst (valSnd (valSnd q)))
            (valNatMul (.cons (valFst q) (valFst (valSnd (valSnd (valSnd q)))))))))
        (valSnd (valSnd (valSnd (valSnd q)))))) :=
    vp_comp vp_valFNeg (vp_map2 vp_valFConj
      (vp_map2 vp_valFVarSafe (vp_fstOf vp_snd)
        (vp_map2 vp_valNatAdd (vp_fstOf (vp_sndOf vp_snd))
          (vp_map2 vp_valNatMul vp_fst (vp_fstOf (vp_sndOf (vp_sndOf vp_snd))))))
      (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))))
  have h2 : ValPolyComp (fun p =>
      let i := valFst p; let c := valSnd p
      let VV := valFst c; let o := valFst (valSnd c)
      let st := valFst (valSnd (valSnd c)); let w := valSnd (valSnd (valSnd c))
      valRangeMap
        (fun q => valFNeg (valFConj
          (valFVarSafe (valFst (valSnd q))
            (valNatAdd (.cons (valFst (valSnd (valSnd q)))
              (valNatMul (.cons (valFst q) (valFst (valSnd (valSnd (valSnd q)))))))))
          (valSnd (valSnd (valSnd (valSnd q))))))
        (valUnaryOfNatBounded w i)
        (.cons VV (.cons o (.cons st (valFVarSafe VV (valNatAdd (.cons o (valNatMul (.cons i st))))))))) :=
    vp_valRangeMap h2inner
      (vp_map2 vp_valUnaryOfNatBounded (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))) vp_fst)
      (vp_pair (vp_fstOf vp_snd)
        (vp_pair (vp_fstOf (vp_sndOf vp_snd))
          (vp_pair (vp_fstOf (vp_sndOf (vp_sndOf vp_snd)))
            (vp_map2 vp_valFVarSafe (vp_fstOf vp_snd)
              (vp_map2 vp_valNatAdd (vp_fstOf (vp_sndOf vp_snd))
                (vp_map2 vp_valNatMul vp_fst (vp_fstOf (vp_sndOf (vp_sndOf vp_snd)))))))))
  have hres := vp_map2 vp_valFConj
    (vp_comp vp_valFOrList (vp_valRangeMap h1 vp_t3 (vp_pair vp_fst (vp_pair vp_p2 vp_p3))))
    (vp_comp vp_valFAndList (vp_comp vp_valFlatten
      (vp_valRangeMap h2 vp_t3 (vp_pair vp_fst (vp_pair vp_p2 (vp_pair vp_p3 vp_t3))))))
  exact valPolyComp_congr (fun _ => rfl) hres

/-- Constant equality constraint `fEqConst B (fun b => fVarSafe V (off + b)) c` in `Val`. -/
def valFEqConstRange (V off bU c : Val) : Val :=
  valFAndList (valRangeMap
    (fun p =>
      let b := valFst p; let ctx := valSnd p
      let x := valFVarSafe (valFst ctx) (valNatAdd (.cons (valFst (valSnd ctx)) b))
      match valListGetDN (valSnd (valSnd ctx)) b .nil with
      | .nil => valFNeg x
      | .cons _ _ => x)
    bU (.cons V (.cons off c)))

/-- `valFEqConstRange` agrees with `SanthanamMA1LowerBound.fEqConst`. -/
theorem valFEqConstRange_eq (V off B c : Nat) (bU : Val) (hbU : valSpineLen bU = B) :
    valFEqConstRange (natToVal V) (natToVal off) bU (natToVal c) =
      formulaToVal (SanthanamMA1LowerBound.fEqConst B (fun b => SanthanamMA1LowerBound.fVarSafe V (off + b)) c) := by
  dsimp only [valFEqConstRange, SanthanamMA1LowerBound.fEqConst]
  let eqItem : Val → Val := fun p =>
    let b := valFst p; let ctx := valSnd p
    let x := valFVarSafe (valFst ctx) (valNatAdd (.cons (valFst (valSnd ctx)) b))
    match valListGetDN (valSnd (valSnd ctx)) b .nil with
    | .nil => valFNeg x
    | .cons _ _ => x
  have h1 := valRangeMap_eq formulaToVal eqItem
    (fun b => if c.testBit b then SanthanamMA1LowerBound.fVarSafe V (off + b)
      else .neg (SanthanamMA1LowerBound.fVarSafe V (off + b)))
    bU (.cons (natToVal V) (.cons (natToVal off) (natToVal c)))
    (fun b => by
      dsimp only [eqItem, valFst, valSnd]
      rw [valNatAdd_nat, valFVarSafe_nat, valListGetDN_natToVal_testBit]
      cases c.testBit b <;> rfl)
  rw [hbU] at h1; rw [h1, valFAndList_list]

/-- `valFEqConstRange` is `ValPolyComp` on 4-tuples `.cons V (.cons off (.cons bU c))`. -/
theorem vp_valFEqConstRange :
    ValPolyComp (fun a => valFEqConstRange (valFst a) (valFst (valSnd a)) (valFst (valSnd (valSnd a)))
      (valSnd (valSnd (valSnd a)))) := by
  have hitem : ValPolyComp (fun p =>
      let b := valFst p; let ctx := valSnd p
      let x := valFVarSafe (valFst ctx) (valNatAdd (.cons (valFst (valSnd ctx)) b))
      match valListGetDN (valSnd (valSnd ctx)) b .nil with
      | .nil => valFNeg x
      | .cons _ _ => x) :=
    vp_let (vp_map2 vp_valFVarSafe (vp_fstOf vp_snd) (vp_map2 vp_valNatAdd (vp_fstOf (vp_sndOf vp_snd)) vp_fst))
      (vp_ite (vp_map3 vp_valListGetDN (vp_sndOf (vp_sndOf (vp_sndOf vp_snd))) (vp_fstOf vp_snd) (vp_const .nil))
        vp_fst (vp_comp vp_valFNeg vp_fst))
  exact vp_comp vp_valFAndList (vp_valRangeMap hitem vp_p3 (vp_pair vp_fst (vp_pair vp_p2 vp_t3)))

/-- Ripple-carry adder constraint `fRippleAdd B` where `a` is either constant `m3` (`t = 0`)
or consecutive variables at `aOff`, and `b, cout, sum` are consecutive variables at `bOff, cOff, sOff`. -/
def valFRippleAdd (V m3 t aOff bOff cOff sOff bU : Val) : Val :=
  valFAndList (valRangeMap
    (fun p =>
      let k := valFst p; let ctx := valSnd p
      let VV := valFst ctx; let r1 := valSnd ctx
      let mm3 := valFst r1; let r2 := valSnd r1
      let tt := valFst r2; let r3 := valSnd r2
      let aO := valFst r3; let r4 := valSnd r3
      let bO := valFst r4; let r5 := valSnd r4
      let cO := valFst r5; let sO := valSnd r5
      let ak := match tt with
        | .nil => match valListGetDN mm3 k .nil with | .nil => .nil | .cons _ _ => valFTrue
        | .cons _ _ => valFVarSafe VV (valNatAdd (.cons aO k))
      let bk := valFVarSafe VV (valNatAdd (.cons bO k))
      let ck := valFVarSafe VV (valNatAdd (.cons cO k))
      let sk := valFVarSafe VV (valNatAdd (.cons sO k))
      let cin := match k with
        | .nil => .nil
        | .cons _ _ => valFVarSafe VV (valNatAdd (.cons cO (valNatPred k)))
      let abXor := valFXor ak bk
      let sumEq := valFIff sk (valFXor abXor cin)
      let carryEq := valFIff ck (valFDisj (valFConj ak bk) (valFConj abXor cin))
      valFConj sumEq carryEq)
    bU (.cons V (.cons m3 (.cons t (.cons aOff (.cons bOff (.cons cOff sOff)))))))

/-- `valFRippleAdd` matches `fRippleAdd B` for both `svPrevAcc` (`t = 0` or `t > 0`) and ordinary ranges (`t = 1`). -/
theorem valFRippleAdd_eq (V m3 t aOff bOff cOff sOff B : Nat) (bU : Val) (hbU : valSpineLen bU = B) :
    valFRippleAdd (natToVal V) (natToVal m3) (natToVal t) (natToVal aOff)
        (natToVal bOff) (natToVal cOff) (natToVal sOff) bU =
      formulaToVal (SanthanamMA1LowerBound.fRippleAdd B
        (fun k => if t = 0 then (if m3.testBit k then SanthanamMA1LowerBound.fTrue else .falsum)
          else SanthanamMA1LowerBound.fVarSafe V (aOff + k))
        (fun k => SanthanamMA1LowerBound.fVarSafe V (bOff + k))
        (fun k => SanthanamMA1LowerBound.fVarSafe V (cOff + k))
        (fun k => SanthanamMA1LowerBound.fVarSafe V (sOff + k))) := by
  dsimp only [valFRippleAdd, SanthanamMA1LowerBound.fRippleAdd]
  let ripItem : Val → Val := fun p =>
    let k := valFst p; let ctx := valSnd p
    let VV := valFst ctx; let r1 := valSnd ctx
    let mm3 := valFst r1; let r2 := valSnd r1
    let tt := valFst r2; let r3 := valSnd r2
    let aO := valFst r3; let r4 := valSnd r3
    let bO := valFst r4; let r5 := valSnd r4
    let cO := valFst r5; let sO := valSnd r5
    let ak := match tt with
      | .nil => match valListGetDN mm3 k .nil with | .nil => .nil | .cons _ _ => valFTrue
      | .cons _ _ => valFVarSafe VV (valNatAdd (.cons aO k))
    let bk := valFVarSafe VV (valNatAdd (.cons bO k))
    let ck := valFVarSafe VV (valNatAdd (.cons cO k))
    let sk := valFVarSafe VV (valNatAdd (.cons sO k))
    let cin := match k with
      | .nil => .nil
      | .cons _ _ => valFVarSafe VV (valNatAdd (.cons cO (valNatPred k)))
    let abXor := valFXor ak bk
    let sumEq := valFIff sk (valFXor abXor cin)
    let carryEq := valFIff ck (valFDisj (valFConj ak bk) (valFConj abXor cin))
    valFConj sumEq carryEq
  have h1 := valRangeMap_eq formulaToVal ripItem
    (fun k =>
      let a := fun k => if t = 0 then (if m3.testBit k then SanthanamMA1LowerBound.fTrue else .falsum)
        else SanthanamMA1LowerBound.fVarSafe V (aOff + k)
      let b := fun k => SanthanamMA1LowerBound.fVarSafe V (bOff + k)
      let cout := fun k => SanthanamMA1LowerBound.fVarSafe V (cOff + k)
      let sum := fun k => SanthanamMA1LowerBound.fVarSafe V (sOff + k)
      let cin := if k = 0 then .falsum else cout (k - 1)
      let abXor := SanthanamMA1LowerBound.fXor (a k) (b k)
      let sumEq := SanthanamMA1LowerBound.fIff (sum k) (SanthanamMA1LowerBound.fXor abXor cin)
      let carryEq := SanthanamMA1LowerBound.fIff (cout k)
        (SanthanamMA1LowerBound.fDisj (.conj (a k) (b k)) (.conj abXor cin))
      .conj sumEq carryEq)
    bU (.cons (natToVal V) (.cons (natToVal m3) (.cons (natToVal t)
      (.cons (natToVal aOff) (.cons (natToVal bOff) (.cons (natToVal cOff) (natToVal sOff)))))))
    (fun k => by
      dsimp only [ripItem, valFst, valSnd]
      have hak : (match natToVal t with
        | .nil => match valListGetDN (natToVal m3) (natToVal k) .nil with | .nil => .nil | .cons _ _ => valFTrue
        | .cons _ _ => valFVarSafe (natToVal V) (valNatAdd (.cons (natToVal aOff) (natToVal k)))) =
        formulaToVal (if t = 0 then (if m3.testBit k then SanthanamMA1LowerBound.fTrue else .falsum)
          else SanthanamMA1LowerBound.fVarSafe V (aOff + k)) := by
        cases t with
        | zero =>
            rw [natToVal_zero, valListGetDN_natToVal_testBit]
            cases m3.testBit k <;> rfl
        | succ t' =>
            rw [natToVal, natBits_pos (Nat.succ_pos t')]
            dsimp only [wordToVal]; rw [valNatAdd_nat, valFVarSafe_nat]; simp
      have hcin : (match natToVal k with
        | .nil => .nil
        | .cons _ _ => valFVarSafe (natToVal V) (valNatAdd (.cons (natToVal cOff) (valNatPred (natToVal k))))) =
        formulaToVal (if k = 0 then .falsum else SanthanamMA1LowerBound.fVarSafe V (cOff + (k - 1))) := by
        cases k with
        | zero => rw [natToVal_zero]; rfl
        | succ k' =>
            have hpred : valNatPred (natToVal (k' + 1)) = natToVal k' := by rw [valNatPred_nat]; simp
            have hcons : ∃ b tl, natToVal (k' + 1) = .cons b tl := by
              rw [natToVal, natBits_pos (Nat.succ_pos k')]; exact ⟨_, _, rfl⟩
            rcases hcons with ⟨b, tl, hbt⟩
            rw [hbt]; dsimp only; rw [← hbt, hpred, valNatAdd_nat, valFVarSafe_nat]; simp
      rw [hak, hcin, valNatAdd_nat, valNatAdd_nat, valNatAdd_nat,
        valFVarSafe_nat, valFVarSafe_nat, valFVarSafe_nat]
      rfl)
  rw [hbU] at h1; rw [h1, valFAndList_list]

/-- `valFRippleAdd` is `ValPolyComp`. -/
theorem vp_valFRippleAdd :
    ValPolyComp (fun a =>
      let V := valFst a; let a1 := valSnd a
      let m3 := valFst a1; let a2 := valSnd a1
      let t := valFst a2; let a3 := valSnd a2
      let aO := valFst a3; let a4 := valSnd a3
      let bO := valFst a4; let a5 := valSnd a4
      let cO := valFst a5; let a6 := valSnd a5
      let sO := valFst a6; let bU := valSnd a6
      valFRippleAdd V m3 t aO bO cO sO bU) := by
  have hitem : ValPolyComp (fun p =>
      let k := valFst p; let ctx := valSnd p
      let VV := valFst ctx; let r1 := valSnd ctx
      let mm3 := valFst r1; let r2 := valSnd r1
      let tt := valFst r2; let r3 := valSnd r2
      let aO := valFst r3; let r4 := valSnd r3
      let bO := valFst r4; let r5 := valSnd r4
      let cO := valFst r5; let sO := valSnd r5
      let ak := match tt with
        | .nil => match valListGetDN mm3 k .nil with | .nil => .nil | .cons _ _ => valFTrue
        | .cons _ _ => valFVarSafe VV (valNatAdd (.cons aO k))
      let bk := valFVarSafe VV (valNatAdd (.cons bO k))
      let ck := valFVarSafe VV (valNatAdd (.cons cO k))
      let sk := valFVarSafe VV (valNatAdd (.cons sO k))
      let cin := match k with
        | .nil => .nil
        | .cons _ _ => valFVarSafe VV (valNatAdd (.cons cO (valNatPred k)))
      let abXor := valFXor ak bk
      valFConj (valFIff sk (valFXor abXor cin)) (valFIff ck (valFDisj (valFConj ak bk) (valFConj abXor cin)))) := by
    let gK : Val → Val := fun p => valFst p
    let gV : Val → Val := fun p => valFst (valSnd p)
    let gM : Val → Val := fun p => valFst (valSnd (valSnd p))
    let gT : Val → Val := fun p => valFst (valSnd (valSnd (valSnd p)))
    let gAO : Val → Val := fun p => valFst (valSnd (valSnd (valSnd (valSnd p))))
    let gBO : Val → Val := fun p => valFst (valSnd (valSnd (valSnd (valSnd (valSnd p)))))
    let gCO : Val → Val := fun p => valFst (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd p))))))
    let gSO : Val → Val := fun p => valSnd (valSnd (valSnd (valSnd (valSnd (valSnd (valSnd p))))))
    have hK : ValPolyComp gK := vp_fst
    have hV : ValPolyComp gV := vp_p2
    have hM : ValPolyComp gM := vp_p3
    have hT : ValPolyComp gT := vp_p4
    have hAO : ValPolyComp gAO := vp_fstOf vp_t4
    have hBO : ValPolyComp gBO := vp_fstOf (vp_sndOf vp_t4)
    have hCO : ValPolyComp gCO := vp_fstOf (vp_sndOf (vp_sndOf vp_t4))
    have hSO : ValPolyComp gSO := vp_sndOf (vp_sndOf (vp_sndOf vp_t4))
    have hAk : ValPolyComp (fun p => match gT p with
        | .nil => match valListGetDN (gM p) (gK p) .nil with | .nil => .nil | .cons _ _ => valFTrue
        | .cons _ _ => valFVarSafe (gV p) (valNatAdd (.cons (gAO p) (gK p)))) :=
      vp_ite hT (vp_map2 vp_valFVarSafe hV (vp_map2 vp_valNatAdd hAO hK))
        (vp_ite (vp_map3 vp_valListGetDN hM hK (vp_const .nil)) (vp_const valFTrue) (vp_const .nil))
    have hBk : ValPolyComp (fun p => valFVarSafe (gV p) (valNatAdd (.cons (gBO p) (gK p)))) :=
      vp_map2 vp_valFVarSafe hV (vp_map2 vp_valNatAdd hBO hK)
    have hCk : ValPolyComp (fun p => valFVarSafe (gV p) (valNatAdd (.cons (gCO p) (gK p)))) :=
      vp_map2 vp_valFVarSafe hV (vp_map2 vp_valNatAdd hCO hK)
    have hSk : ValPolyComp (fun p => valFVarSafe (gV p) (valNatAdd (.cons (gSO p) (gK p)))) :=
      vp_map2 vp_valFVarSafe hV (vp_map2 vp_valNatAdd hSO hK)
    have hCin : ValPolyComp (fun p => match gK p with
        | .nil => .nil | .cons _ _ => valFVarSafe (gV p) (valNatAdd (.cons (gCO p) (valNatPred (gK p))))) :=
      vp_ite hK (vp_map2 vp_valFVarSafe hV (vp_map2 vp_valNatAdd hCO (vp_comp vp_valNatPred hK))) (vp_const .nil)
    have hAb : ValPolyComp (fun p => valFXor
        (match gT p with
          | .nil => match valListGetDN (gM p) (gK p) .nil with | .nil => .nil | .cons _ _ => valFTrue
          | .cons _ _ => valFVarSafe (gV p) (valNatAdd (.cons (gAO p) (gK p))))
        (valFVarSafe (gV p) (valNatAdd (.cons (gBO p) (gK p))))) := by
      have h0 := vp_map2 vp_valFXor hAk hBk
      exact valPolyComp_congr (fun _ => rfl) h0
    have hres := vp_map2 vp_valFConj
      (vp_map2 vp_valFIff hSk (vp_map2 vp_valFXor hAb hCin))
      (vp_map2 vp_valFIff hCk (vp_map2 vp_valFDisj (vp_map2 vp_valFConj hAk hBk) (vp_map2 vp_valFConj hAb hCin)))
    exact valPolyComp_congr (fun _ => rfl) hres
  exact vp_comp vp_valFAndList
    (vp_valRangeMap hitem (vp_sndOf (vp_sndOf (vp_sndOf vp_t4)))
      (vp_pair vp_fst (vp_pair vp_p2 (vp_pair vp_p3 (vp_pair vp_p4
        (vp_pair (vp_fstOf vp_t4) (vp_pair (vp_fstOf (vp_sndOf vp_t4)) (vp_fstOf (vp_sndOf (vp_sndOf vp_t4))))))))))

private def cmpConstStep (a : Val) : Val :=
  let ac := valFst (valSnd a); let ctx := valSnd (valSnd a)
  let pPow := valFst ac; let r0 := valSnd ac
  let jU := valFst r0; let p := valSnd r0
  let p1 := valFst p; let p2 := valSnd p
  let capU := valFst ctx; let c1 := valSnd ctx
  let V := valFst c1; let off := valFst (valSnd c1); let s := valSnd (valSnd c1)
  match pPow with
  | .nil => ac
  | .cons _ _ =>
      match valDropBy pPow capU with
      | .nil => ac
      | .cons _ _ =>
          let j := valListLen jU
          let xj := valFVarSafe V (valNatAdd (.cons off j))
          let comb := valFDisj p1 (valFConj p2 (valFNeg xj))
          let p' := match valListGetDN s j .nil with
            | .nil => .cons p1 comb
            | .cons _ _ => .cons comb p2
          let pClean := valReplicateBy pPow .nil
          .cons (valAppend pClean pClean) (.cons (valSnd jU) p')

/-- Compute `(fCmpConst (synthB S) (fun j => fVarSafe V (off + j)) S).2` in `ValPolyComp` in `sU = unaryVal S`. -/
def valFCmpConstLe (sU V off : Val) : Val :=
  let s := valListLen sU
  let bU := valNatAdd (.cons (valNatMul (.cons (natToVal 4) s)) (natToVal 32))
  let s2 := valAppend sU sU
  let capU := valAppend (valAppend s2 s2) (unaryVal 33)
  valSnd (valSnd (valSnd (valFoldAux cmpConstStep bU
    (.cons (unaryVal 1) (.cons (valSnd bU) (.cons .nil valFTrue)))
    (.cons capU (.cons V (.cons off s))))))

/-- `valFCmpConstLe` agrees with `(SanthanamMA1LowerBound.fCmpConst (synthB S) ... S).2`. -/
theorem valFCmpConstLe_eq (S V off : Nat) :
    valFCmpConstLe (unaryVal S) (natToVal V) (natToVal off) =
      formulaToVal (SanthanamMA1LowerBound.fCmpConst (SanthanamMA1LowerBound.synthB S)
        (fun j => SanthanamMA1LowerBound.fVarSafe V (off + j)) S).2 := by
  set B := SanthanamMA1LowerBound.synthB S
  have hBpos : 1 ≤ B := by
    have hlt := SanthanamMA1LowerBound.lt_two_pow_bitLen (4 * S + 32)
    by_contra h0; have hBz : B = 0 := by omega
    dsimp only [B, SanthanamMA1LowerBound.synthB] at hBz; rw [hBz] at hlt; omega
  have hS_lt : S < 2 ^ B := by
    have hlt := SanthanamMA1LowerBound.lt_two_pow_bitLen (4 * S + 32)
    dsimp only [B, SanthanamMA1LowerBound.synthB]; omega
  have hpowB_le : 2 ^ (B - 1) ≤ 4 * S + 32 :=
    SanthanamMA1LowerBound.two_pow_bitLen_pred_le (by omega : 0 < 4 * S + 32)
  have hrep_u : ∀ k, valReplicateBy (unaryVal k) .nil = unaryVal k := fun k => by
    rw [valReplicateBy_eq, valSpineLen_unaryVal]
    induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, listToVal, unaryVal, ih]
  let capU := unaryVal (4 * S + 33)
  let ctx := Val.cons capU (.cons (natToVal V) (.cons (natToVal off) (natToVal S)))
  have hinv : ∀ (v : Val) (d : Nat) (jU : Val), valSpineLen v ≤ d → d ≤ B → valSpineLen jU = d - 1 →
      let initP := SanthanamMA1LowerBound.fCmpConst (B - d)
        (fun j => SanthanamMA1LowerBound.fVarSafe V (off + (d + j))) (S / 2 ^ d)
      let finD := d - valSpineLen v
      let finP := SanthanamMA1LowerBound.fCmpConst (B - finD)
        (fun j => SanthanamMA1LowerBound.fVarSafe V (off + (finD + j))) (S / 2 ^ finD)
      valSnd (valSnd (valFoldAux cmpConstStep v
        (.cons (unaryVal (2 ^ (B - d))) (.cons jU
          (.cons (formulaToVal initP.1) (formulaToVal initP.2)))) ctx)) =
      .cons (formulaToVal finP.1) (formulaToVal finP.2) := by
    intro v; induction v with
    | nil => intro d jU _ _ _; simp [valFoldAux, valSnd, valSpineLen]
    | cons ch t _ iht =>
        intro d jU hvd hdB hjU
        simp only [valSpineLen] at hvd
        have hd1 : 1 ≤ d := by omega
        set d' := d - 1
        have hd_eq : d = d' + 1 := by omega
        have hsub_eq : B - d' = (B - d) + 1 := by omega
        have hpow_pos : 1 ≤ 2 ^ (B - d) := Nat.one_le_pow _ 2 (by decide)
        have hpow_lt : 2 ^ (B - d) < 4 * S + 33 := by
          have : 2 ^ (B - d) ≤ 2 ^ (B - 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        let pPrev := SanthanamMA1LowerBound.fCmpConst (B - d)
          (fun j => SanthanamMA1LowerBound.fVarSafe V (off + (d + j))) (S / 2 ^ d)
        let pNext := SanthanamMA1LowerBound.fCmpConst (B - d')
          (fun j => SanthanamMA1LowerBound.fVarSafe V (off + (d' + j))) (S / 2 ^ d')
        have hdrop_ne : valDropBy (unaryVal (2 ^ (B - d))) capU ≠ .nil := by
          intro hnil
          have hle := (valDropBy_eq_nil_iff (unaryVal (2 ^ (B - d))) capU).mp hnil
          dsimp only [capU] at hle; rw [valSpineLen_unaryVal, valSpineLen_unaryVal] at hle; omega
        have hstep_eq : cmpConstStep (.cons ch (.cons (.cons (unaryVal (2 ^ (B - d)))
            (.cons jU (.cons (formulaToVal pPrev.1) (formulaToVal pPrev.2)))) ctx)) =
            .cons (unaryVal (2 ^ (B - d'))) (.cons (valSnd jU)
              (.cons (formulaToVal pNext.1) (formulaToVal pNext.2))) := by
          have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
          have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
          dsimp only [cmpConstStep, ctx]; simp only [hF, hS]
          have hpu : ∃ q, unaryVal (2 ^ (B - d)) = .cons .nil q := by
            cases h : 2 ^ (B - d) with | zero => omega | succ q => exact ⟨unaryVal q, rfl⟩
          rcases hpu with ⟨q, hq⟩
          rw [hq]
          cases hdC : valDropBy (.cons .nil q) capU with
          | nil => rw [← hq] at hdC; exact absurd hdC hdrop_ne
          | cons _ _ =>
              dsimp only
              rw [← hq, hrep_u, valAppend_unary,
                show 2 ^ (B - d) + 2 ^ (B - d) = 2 ^ (B - d') by rw [hsub_eq, Nat.pow_succ]; omega,
                valListLen_eq, hjU, valNatAdd_nat, valFVarSafe_nat, valListGetDN_natToVal_testBit]
              have hdiv : (S / 2 ^ d') / 2 = S / 2 ^ d := by
                rw [hd_eq, Nat.pow_succ, Nat.div_div_eq_div_mul]
              have htb : S.testBit d' = decide ((S / 2 ^ d') % 2 = 1) := by
                simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm 1, Nat.and_one_is_mod]
                have hlt : (S / 2 ^ d') % 2 < 2 := Nat.mod_lt _ (by decide)
                cases h : (S / 2 ^ d') % 2 with
                | zero => rfl
                | succ m => cases m with | zero => rfl | succ _ => omega
              have hshift : (fun j => SanthanamMA1LowerBound.fVarSafe V (off + (d' + (j + 1)))) =
                  (fun j => SanthanamMA1LowerBound.fVarSafe V (off + (d + j))) := by
                funext j; congr 1; omega
              have hpNext : pNext =
                  if (S / 2 ^ d') % 2 = 1 then
                    (SanthanamMA1LowerBound.fDisj pPrev.1
                      (.conj pPrev.2 (.neg (SanthanamMA1LowerBound.fVarSafe V (off + d')))), pPrev.2)
                  else
                    (pPrev.1, SanthanamMA1LowerBound.fDisj pPrev.1
                      (.conj pPrev.2 (.neg (SanthanamMA1LowerBound.fVarSafe V (off + d'))))) := by
                dsimp only [pNext]; rw [hsub_eq]; dsimp only [SanthanamMA1LowerBound.fCmpConst]
                rw [hdiv, hshift, Nat.add_zero]
              rw [htb, hpNext]
              by_cases hmod : (S / 2 ^ d') % 2 = 1 <;>
                simp [hmod, boolToVal, formulaToVal, SanthanamMA1LowerBound.fDisj,
                  valFDisj, valFConj, valFNeg]
        change valSnd (valSnd (valFoldAux cmpConstStep t (cmpConstStep _) ctx)) = _
        rw [hstep_eq]
        have hsnd_sp : valSpineLen (valSnd jU) = d' - 1 := by
          cases jU with
          | nil => simp [valSpineLen] at hjU; rw [← hjU]; rfl
          | cons _ jt => simp [valSnd, valSpineLen] at hjU ⊢; omega
        have h1 := iht d' (valSnd jU) (by omega) (by omega) hsnd_sp
        have hfd : d' - valSpineLen t = d - (1 + valSpineLen t) := by omega
        simpa only [valSpineLen, hfd] using h1
  have hsp : valSpineLen (natToVal (4 * S + 32)) = B := by
    rw [natToVal, valSpineLen_wordToVal, natBits_length]; rfl
  have hsnd_b : valSpineLen (valSnd (natToVal (4 * S + 32))) = B - 1 := by
    cases hb : natToVal (4 * S + 32) with
    | nil => rw [hb] at hsp; simp [valSpineLen] at hsp; omega
    | cons _ bt => rw [hb] at hsp; simp [valSnd, valSpineLen] at hsp ⊢; omega
  have hcap_eq : valAppend (valAppend (valAppend (unaryVal S) (unaryVal S))
      (valAppend (unaryVal S) (unaryVal S))) (unaryVal 33) = capU := by
    rw [valAppend_unary, valAppend_unary, valAppend_unary]; congr 1; omega
  dsimp only [valFCmpConstLe]
  rw [valListLen_eq, valSpineLen_unaryVal, valNatMul_nat, valNatAdd_nat, hcap_eq]
  have h0 := hinv (natToVal (4 * S + 32)) B (valSnd (natToVal (4 * S + 32))) (by rw [hsp]) (Nat.le_refl B) hsnd_b
  have hdiv0 : S / 2 ^ B = 0 := Nat.div_eq_of_lt hS_lt
  have hsub0 : B - B = 0 := Nat.sub_self B
  dsimp only at h0
  rw [hsub0, hsp, hsub0, Nat.sub_zero, Nat.pow_zero, Nat.div_one, hdiv0] at h0
  dsimp only [SanthanamMA1LowerBound.fCmpConst] at h0
  have h0' := congrArg valSnd h0
  simp only [Nat.lt_irrefl 0, ↓reduceIte, Nat.zero_add] at h0'
  simpa only [formulaToVal, SanthanamMA1LowerBound.fTrue, valFTrue, valFNeg, valSnd] using h0'

/-- `valFCmpConstLe` is `ValPolyComp` on triples `.cons sU (.cons V off)`. -/
theorem vp_valFCmpConstLe :
    ValPolyComp (fun a => valFCmpConstLe (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hstep : ValPolyComp cmpConstStep := by
    have hPP : ValPolyComp (fun a => valFst (valFst (valSnd a))) := vp_fstOf vp_p2
    have hJU : ValPolyComp (fun a => valFst (valSnd (valFst (valSnd a)))) := vp_fstOf (vp_sndOf vp_p2)
    have hJ : ValPolyComp (fun a => valListLen (valFst (valSnd (valFst (valSnd a))))) := vp_comp vp_valListLen hJU
    have hP1 : ValPolyComp (fun a => valFst (valSnd (valSnd (valFst (valSnd a))))) :=
      vp_fstOf (vp_sndOf (vp_sndOf vp_p2))
    have hP2 : ValPolyComp (fun a => valSnd (valSnd (valSnd (valFst (valSnd a))))) :=
      vp_sndOf (vp_sndOf (vp_sndOf vp_p2))
    have hCap : ValPolyComp (fun a => valFst (valSnd (valSnd a))) := vp_fstOf vp_t2
    have hV : ValPolyComp (fun a => valFst (valSnd (valSnd (valSnd a)))) := vp_fstOf (vp_sndOf vp_t2)
    have hO : ValPolyComp (fun a => valFst (valSnd (valSnd (valSnd (valSnd a))))) :=
      vp_fstOf (vp_sndOf (vp_sndOf vp_t2))
    have hS : ValPolyComp (fun a => valSnd (valSnd (valSnd (valSnd (valSnd a))))) :=
      vp_sndOf (vp_sndOf (vp_sndOf vp_t2))
    have hComb : ValPolyComp (fun a =>
        valFDisj (valFst (valSnd (valSnd (valFst (valSnd a)))))
          (valFConj (valSnd (valSnd (valSnd (valFst (valSnd a)))))
            (valFNeg (valFVarSafe (valFst (valSnd (valSnd (valSnd a))))
              (valNatAdd (.cons (valFst (valSnd (valSnd (valSnd (valSnd a)))))
                (valListLen (valFst (valSnd (valFst (valSnd a))))))))))) := by
      have h0 := vp_map2 vp_valFDisj hP1
        (vp_map2 vp_valFConj hP2 (vp_comp vp_valFNeg (vp_map2 vp_valFVarSafe hV (vp_map2 vp_valNatAdd hO hJ))))
      exact valPolyComp_congr (fun _ => rfl) h0
    exact vp_ite hPP
      (vp_ite (vp_map2 vp_valDropBy hPP hCap)
        (vp_let (vp_map2 vp_valReplicateBy hPP (vp_const .nil))
          (vp_pair (vp_map2 vp_valAppend vp_fst vp_fst)
            (vp_pair (vp_sndOf (vp_comp hJU vp_snd))
              (vp_ite (vp_map3 vp_valListGetDN (vp_comp hS vp_snd) (vp_comp hJ vp_snd) (vp_const .nil))
                (vp_pair (vp_comp hComb vp_snd) (vp_comp hP2 vp_snd))
                (vp_pair (vp_comp hP1 vp_snd) (vp_comp hComb vp_snd))))))
        vp_p2)
      vp_p2
  have hrep_sz : ∀ u : Val, encSize (valReplicateBy u .nil) = 2 * valSpineLen u + 1 := fun u => by
    rw [valReplicateBy_eq]
    have hg : ∀ k, encSize (listToVal (fun _ : Unit => Val.nil) (List.replicate k ())) = 2 * k + 1 := fun k => by
      induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, listToVal, encSize, ih]; omega
    exact hg (valSpineLen u)
  have hrep_sp : ∀ u : Val, valSpineLen (valReplicateBy u .nil) = valSpineLen u := fun u => by
    rw [valReplicateBy_eq]
    have hg : ∀ k, valSpineLen (listToVal (fun _ : Unit => Val.nil) (List.replicate k ())) = k := fun k => by
      induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, listToVal, valSpineLen, ih]; omega
    exact hg (valSpineLen u)
  have happ_sp : ∀ u v : Val, valSpineLen (valAppend u v) = valSpineLen u + valSpineLen v := by
    have hrev : ∀ a b : Val, valSpineLen (valRevAppend a b) = valSpineLen a + valSpineLen b := by
      intro a; induction a with
      | nil => intro b; simp [valRevAppend, valFoldAux, valSpineLen]
      | cons _ t _ iht =>
          intro b; change valSpineLen (valRevAppend t (.cons _ b)) = _
          rw [iht]; simp only [valSpineLen]; omega
    intro u v; dsimp only [valAppend, valRev]; rw [hrev, hrev]; simp [valSpineLen]
  have hbd : ∀ xs acc ctx : Val,
      valFoldBound cmpConstStep xs acc ctx (256 * encSize (.cons xs (.cons acc ctx)) ^ 2 + 256) := by
    intro xs acc ctx
    set S := encSize (.cons xs (.cons acc ctx))
    have hS1 : 1 ≤ S := encSize_pos _
    have hsub : ∀ v : Val, encSize (valFst v) ≤ encSize v ∧ encSize (valSnd v) ≤ encSize v := fun v => by
      cases v with | nil => simp [valFst, valSnd, encSize] | cons _ _ => simp [valFst, valSnd, encSize]; omega
    have hctx_le : encSize ctx ≤ S := by dsimp only [S, encSize]; omega
    have hCap_le : valSpineLen (valFst ctx) ≤ S :=
      Nat.le_trans (valSpineLen_le_encSize _) (Nat.le_trans (hsub ctx).1 hctx_le)
    have hO_le : encSize (valFst (valSnd (valSnd ctx))) ≤ S := by
      have := (hsub ctx).2; have := (hsub (valSnd ctx)).2; have := (hsub (valSnd (valSnd ctx))).1; omega
    have hgen : ∀ (ys ac : Val) (K M : Nat), encSize ac ≤ M →
        encSize (valFst ac) ≤ 4 * S + 4 →
        encSize (valFst (valSnd ac)) ≤ S →
        encSize (valSnd (valSnd ac)) + 20 * S + 100 ≤ K * max 1 (valSpineLen (valFst ac)) →
        K * (2 * S + 1) + 16 * S + 64 ≤ M →
        valFoldBound cmpConstStep ys ac ctx M := by
      intro ys; induction ys with
      | nil => intro ac K M ha _ _ _ _; exact ha
      | cons ch t ihch iht =>
          clear ihch; intro ac K M ha hPP hJU hP hM
          refine ⟨ha, ?_⟩
          have hF : ∀ x y, valFst (.cons x y) = x := fun _ _ => rfl
          have hS : ∀ x y, valSnd (.cons x y) = y := fun _ _ => rfl
          cases hppC : valFst ac with
          | nil =>
              have hst : cmpConstStep (.cons ch (.cons ac ctx)) = ac := by
                dsimp only [cmpConstStep]; simp only [hF, hS, hppC]
              rw [hst]; exact iht ac K M ha hPP hJU hP hM
          | cons _ _ =>
              cases hd : valDropBy (valFst ac) (valFst ctx) with
              | nil =>
                  have hst : cmpConstStep (.cons ch (.cons ac ctx)) = ac := by
                    dsimp only [cmpConstStep]; simp only [hF, hS]; rw [hppC]; simp only [← hppC, hd]
                  rw [hst]; exact iht ac K M ha hPP hJU hP hM
              | cons _ _ =>
                  have hlt : valSpineLen (valFst ac) < valSpineLen (valFst ctx) := by
                    have hiff := valDropBy_eq_nil_iff (valFst ac) (valFst ctx)
                    by_contra hge
                    have := hiff.mpr (by omega); rw [this] at hd; cases hd
                  have hpp1 : 1 ≤ valSpineLen (valFst ac) := by rw [hppC]; simp [valSpineLen]
                  have hst : cmpConstStep (.cons ch (.cons ac ctx)) =
                      let pPow := valFst ac; let jU := valFst (valSnd ac)
                      let p1 := valFst (valSnd (valSnd ac)); let p2 := valSnd (valSnd (valSnd ac))
                      let V := valFst (valSnd ctx); let off := valFst (valSnd (valSnd ctx))
                      let s := valSnd (valSnd (valSnd ctx))
                      let j := valListLen jU
                      let xj := valFVarSafe V (valNatAdd (.cons off j))
                      let comb := valFDisj p1 (valFConj p2 (valFNeg xj))
                      let p' := match valListGetDN s j .nil with | .nil => .cons p1 comb | .cons _ _ => .cons comb p2
                      let pClean := valReplicateBy pPow .nil
                      .cons (valAppend pClean pClean) (.cons (valSnd jU) p') := by
                    dsimp only [cmpConstStep]; simp only [hF, hS]; rw [hppC]; simp only [← hppC, hd]
                  rw [hst]
                  have hrc := hrep_sz (valFst ac)
                  have happ := encSize_valAppend_le (valReplicateBy (valFst ac) .nil) (valReplicateBy (valFst ac) .nil)
                  have hsp' : valSpineLen (valAppend (valReplicateBy (valFst ac) .nil)
                      (valReplicateBy (valFst ac) .nil)) =
                      2 * valSpineLen (valFst ac) := by rw [happ_sp, hrep_sp]; omega
                  have hadd := valNatAdd_bits_and_len (valFst (valSnd (valSnd ctx))) (valListLen (valFst (valSnd ac)))
                  have hadd_sz := encSize_of_valIsBits hadd.1
                  have hj_sp : valSpineLen (valListLen (valFst (valSnd ac))) ≤ S := by
                    rw [valListLen_eq, natToVal, valSpineLen_wordToVal, natBits_length]
                    exact Nat.le_trans (bitLen_le_self _) (Nat.le_trans (valSpineLen_le_encSize _) hJU)
                  have ho_sp : valSpineLen (valFst (valSnd (valSnd ctx))) ≤ S :=
                    Nat.le_trans (valSpineLen_le_encSize _) hO_le
                  have hxj : encSize (valFVarSafe (valFst (valSnd ctx))
                      (valNatAdd (.cons (valFst (valSnd (valSnd ctx)))
                        (valListLen (valFst (valSnd ac)))))) ≤ 4 * S + 16 := by
                    dsimp only [valFVarSafe]
                    cases valNatLt _ with
                    | nil => simp [encSize]
                    | cons _ _ => simp [encSize]; omega
                  have hcomb_sz : encSize (valFDisj (valFst (valSnd (valSnd ac)))
                      (valFConj (valSnd (valSnd (valSnd ac)))
                        (valFNeg (valFVarSafe (valFst (valSnd ctx))
                          (valNatAdd (.cons (valFst (valSnd (valSnd ctx))) (valListLen (valFst (valSnd ac))))))))) ≤
                      encSize (valFst (valSnd (valSnd ac))) + encSize (valSnd (valSnd (valSnd ac))) + 4 * S + 44 := by
                    dsimp only [valFDisj, valFConj, valFNeg, encSize, valTrue, boolToVal]; omega
                  have hps_le : encSize (valFst (valSnd (valSnd ac))) + encSize (valSnd (valSnd (valSnd ac))) ≤
                      encSize (valSnd (valSnd ac)) + 1 := by
                    cases valSnd (valSnd ac) with
                    | nil => simp [valFst, valSnd, encSize]
                    | cons _ _ => simp [valFst, valSnd, encSize]; omega
                  have hp'_le : encSize (match valListGetDN (valSnd (valSnd (valSnd ctx)))
                        (valListLen (valFst (valSnd ac))) .nil with
                      | .nil => .cons (valFst (valSnd (valSnd ac))) (valFDisj (valFst (valSnd (valSnd ac)))
                          (valFConj (valSnd (valSnd (valSnd ac)))
                            (valFNeg (valFVarSafe (valFst (valSnd ctx))
                              (valNatAdd (.cons (valFst (valSnd (valSnd ctx))) (valListLen (valFst (valSnd ac)))))))))
                      | .cons _ _ => .cons (valFDisj (valFst (valSnd (valSnd ac)))
                          (valFConj (valSnd (valSnd (valSnd ac)))
                            (valFNeg (valFVarSafe (valFst (valSnd ctx))
                              (valNatAdd (.cons (valFst (valSnd (valSnd ctx))) (valListLen (valFst (valSnd ac)))))))))
                          (valSnd (valSnd (valSnd ac)))) ≤
                      2 * encSize (valSnd (valSnd ac)) + 4 * S + 48 := by
                    have h1 := (hsub (valSnd (valSnd ac))).1; have h2 := (hsub (valSnd (valSnd ac))).2
                    cases valListGetDN _ _ _ <;> simp only [encSize] <;> omega
                  have hmax1 : max 1 (valSpineLen (valFst ac)) = valSpineLen (valFst ac) := Nat.max_eq_right hpp1
                  have hmax2 : max 1 (2 * valSpineLen (valFst ac)) = 2 * valSpineLen (valFst ac) :=
                    Nat.max_eq_right (by omega)
                  have hP' : encSize (match valListGetDN (valSnd (valSnd (valSnd ctx)))
                        (valListLen (valFst (valSnd ac))) .nil with
                      | .nil => .cons (valFst (valSnd (valSnd ac))) (valFDisj (valFst (valSnd (valSnd ac)))
                          (valFConj (valSnd (valSnd (valSnd ac)))
                            (valFNeg (valFVarSafe (valFst (valSnd ctx))
                              (valNatAdd (.cons (valFst (valSnd (valSnd ctx))) (valListLen (valFst (valSnd ac)))))))))
                      | .cons _ _ => .cons (valFDisj (valFst (valSnd (valSnd ac)))
                          (valFConj (valSnd (valSnd (valSnd ac)))
                            (valFNeg (valFVarSafe (valFst (valSnd ctx))
                              (valNatAdd (.cons (valFst (valSnd (valSnd ctx))) (valListLen (valFst (valSnd ac)))))))))
                          (valSnd (valSnd (valSnd ac)))) + 20 * S + 100 ≤
                      K * max 1 (2 * valSpineLen (valFst ac)) := by
                    rw [hmax1] at hP; rw [hmax2]
                    have : K * (2 * valSpineLen (valFst ac)) = 2 * (K * valSpineLen (valFst ac)) := by ring
                    omega
                  have hsndJ := (hsub (valFst (valSnd ac))).2
                  have hKbound : K * max 1 (2 * valSpineLen (valFst ac)) ≤ K * (2 * S + 1) := by
                    rw [hmax2]; exact Nat.mul_le_mul_left K (by omega)
                  exact iht _ K M (by simp only [encSize]; omega)
                    (by simp only [hF]; omega)
                    (by simp only [hF, hS]; omega)
                    (by simp only [hF, hS, hsp']; exact hP') hM
    have hacc : encSize acc ≤ S := by dsimp only [S, encSize]; omega
    have h1 := hsub acc; have h2 := hsub (valSnd acc)
    have hS12 : S ≤ S ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right S hS1
    exact hgen xs acc (21 * S + 100) (256 * S ^ 2 + 256) (by nlinarith) (by omega) (by omega)
      (by have : 1 ≤ max 1 (valSpineLen (valFst acc)) := Nat.le_max_left _ _; nlinarith) (by nlinarith)
  have hpoly : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ x ac ct : Val,
      valFoldBound cmpConstStep x ac ct (cM * encSize (.cons x (.cons ac ct)) ^ kM) := by
    refine ⟨512, 2, by decide, fun x ac ct => ?_⟩
    have hpos := encSize_pos (.cons x (.cons ac ct))
    have h1 : 1 ≤ encSize (.cons x (.cons ac ct)) ^ 2 := by rw [Nat.pow_two]; nlinarith
    exact valFoldBound_mono (by omega) (hbd x ac ct)
  exact vp_let (vp_comp vp_valListLen vp_fst)
    (vp_let (vp_map2 vp_valNatAdd (vp_map2 vp_valNatMul (vp_const (natToVal 4)) vp_fst) (vp_const (natToVal 32)))
      (vp_let (vp_map2 vp_valAppend (vp_fstOf vp_t2) (vp_fstOf vp_t2))
        (vp_sndOf (vp_sndOf (vp_sndOf (vp_fold hstep hpoly vp_p2
          (vp_pair (vp_const (unaryVal 1)) (vp_pair (vp_sndOf vp_p2) (vp_const (.cons .nil valFTrue))))
          (vp_pair (vp_map2 vp_valAppend (vp_map2 vp_valAppend vp_fst vp_fst) (vp_const (unaryVal 33)))
            (vp_pair (vp_fstOf (vp_sndOf vp_t3)) (vp_pair (vp_sndOf (vp_sndOf vp_t3)) vp_p3)))))))))

/-- Lexicographic strict-comparison formula `fLexLt (fun i => fVarSafe V (uOff + i)) (fun i => fVarSafe V i) len`
in `Val` (`len = valSpineLen lenU`). -/
def valFLexLt (V uOff lenU : Val) : Val :=
  let idxs := valRev (valRangeMap (fun p => valFst p) lenU .nil)
  valFoldAux
    (fun a =>
      let i := valFst a; let acc := valFst (valSnd a); let ctx := valSnd (valSnd a)
      let VV := valFst ctx; let uO := valSnd ctx
      let ui := valFVarSafe VV (valNatAdd (.cons uO i))
      let vi := valFVarSafe VV i
      valFDisj (valFConj (valFNeg ui) vi) (valFConj (valFIff ui vi) acc))
    idxs .nil (.cons V uOff)

/-- `valFLexLt` agrees with `SanthanamMA1LowerBound.fLexLt`. -/
theorem valFLexLt_eq (V uOff len : Nat) (lenU : Val) (hlenU : valSpineLen lenU = len) :
    valFLexLt (natToVal V) (natToVal uOff) lenU =
      formulaToVal (SanthanamMA1LowerBound.fLexLt
        (fun i => SanthanamMA1LowerBound.fVarSafe V (uOff + i))
        (fun i => SanthanamMA1LowerBound.fVarSafe V i) len) := by
  have hgen : ∀ (k i0 : Nat),
      valFoldAux
        (fun a =>
          let i := valFst a; let acc := valFst (valSnd a); let ctx := valSnd (valSnd a)
          let VV := valFst ctx; let uO := valSnd ctx
          let ui := valFVarSafe VV (valNatAdd (.cons uO i))
          let vi := valFVarSafe VV i
          valFDisj (valFConj (valFNeg ui) vi) (valFConj (valFIff ui vi) acc))
        (listToVal natToVal (((List.range k).map (i0 + ·)).reverse)) .nil
        (.cons (natToVal V) (natToVal uOff)) =
      formulaToVal (SanthanamMA1LowerBound.fLexLtFrom
        (fun i => SanthanamMA1LowerBound.fVarSafe V (uOff + i))
        (fun i => SanthanamMA1LowerBound.fVarSafe V i) k i0) := by
    intro k; induction k with
    | zero => intro i0; rfl
    | succ k ih =>
        intro i0
        have happ : ∀ (step : Val → Val) (xs ys : List Nat) (acc ctx : Val),
            valFoldAux step (listToVal natToVal (xs ++ ys)) acc ctx =
              valFoldAux step (listToVal natToVal ys) (valFoldAux step (listToVal natToVal xs) acc ctx) ctx := by
          intro step xs
          induction xs with
          | nil => intro _ _ _; rfl
          | cons _ _ ihs => intro ys acc ctx; exact ihs ys _ ctx
        have hrev : ((List.range (k + 1)).map (i0 + ·)).reverse =
            ((List.range k).map ((i0 + 1) + ·)).reverse ++ [i0] := by
          rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons, Nat.add_zero]
          congr 2
          refine List.map_congr_left fun j _ => ?_
          simp only [Function.comp_def]; omega
        rw [hrev, happ, ih (i0 + 1)]
        simp only [listToVal, valFoldAux, valFst, valSnd, valNatAdd_nat, valFVarSafe_nat]
        rfl
  dsimp only [valFLexLt, SanthanamMA1LowerBound.fLexLt]
  have hr : valRangeMap (fun p => valFst p) lenU .nil = listToVal natToVal (List.range len) := by
    have h1 := valRangeMap_eq natToVal (fun p => valFst p) id lenU .nil (fun _ => rfl)
    simpa only [hlenU, List.map_id] using h1
  rw [hr, valRev_list]
  have h0 := hgen len 0
  simpa only [Nat.zero_add, List.map_id'] using h0

/-- `valFLexLt` is `ValPolyComp` on triples `.cons V (.cons uOff lenU)`. -/
theorem vp_valFLexLt :
    ValPolyComp (fun a => valFLexLt (valFst a) (valFst (valSnd a)) (valSnd (valSnd a))) := by
  have hstep : ValPolyComp (fun a =>
      let i := valFst a; let acc := valFst (valSnd a); let ctx := valSnd (valSnd a)
      let VV := valFst ctx; let uO := valSnd ctx
      let ui := valFVarSafe VV (valNatAdd (.cons uO i))
      let vi := valFVarSafe VV i
      valFDisj (valFConj (valFNeg ui) vi) (valFConj (valFIff ui vi) acc)) := by
    have hUi : ValPolyComp (fun a => valFVarSafe (valFst (valSnd (valSnd a)))
        (valNatAdd (.cons (valSnd (valSnd (valSnd a))) (valFst a)))) :=
      vp_map2 vp_valFVarSafe (vp_fstOf vp_t2) (vp_map2 vp_valNatAdd (vp_sndOf vp_t2) vp_fst)
    have hVi : ValPolyComp (fun a => valFVarSafe (valFst (valSnd (valSnd a))) (valFst a)) :=
      vp_map2 vp_valFVarSafe (vp_fstOf vp_t2) vp_fst
    have h0 := vp_map2 vp_valFDisj
      (vp_map2 vp_valFConj (vp_comp vp_valFNeg hUi) hVi)
      (vp_map2 vp_valFConj (vp_map2 vp_valFIff hUi hVi) vp_p2)
    exact valPolyComp_congr (fun _ => rfl) h0
  obtain ⟨cU, kU, hcU, hszU⟩ := valPolyComp_size_le
    (vp_map2 vp_valFVarSafe (vp_fstOf vp_snd) (vp_map2 vp_valNatAdd (vp_sndOf vp_snd) vp_fst))
  obtain ⟨cV, kV, hcV, hszV⟩ := valPolyComp_size_le (vp_map2 vp_valFVarSafe (vp_fstOf vp_snd) vp_fst)
  exact vp_fold_add hstep (64 * (cU + cV + 4)) (max kU kV + 1)
    (fun h ac ct => by
      set M := encSize h + encSize ct
      have hM1 : 1 ≤ M := by have := encSize_pos h; dsimp only [M]; omega
      have harg : encSize (.cons h ct) ≤ 2 * M := by dsimp only [M, encSize]; omega
      have h1 : encSize (valFVarSafe (valFst ct) (valNatAdd (.cons (valSnd ct) h))) ≤ cU * (2 * M) ^ kU :=
        Nat.le_trans (hszU (.cons h ct)) (Nat.mul_le_mul_left cU (Nat.pow_le_pow_left harg kU))
      have h2 : encSize (valFVarSafe (valFst ct) h) ≤ cV * (2 * M) ^ kV :=
        Nat.le_trans (hszV (.cons h ct)) (Nat.mul_le_mul_left cV (Nat.pow_le_pow_left harg kV))
      have hpowU : (2 * M) ^ kU ≤ 2 ^ kU * M ^ (max kU kV + 1) := by
        rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hM1 (by omega))
      -- Simpler bound directly via encSize_of_valIsBits on valNatAdd!
      have hadd := valNatAdd_bits_and_len (valSnd ct) h
      have hadd_sz := encSize_of_valIsBits hadd.1
      have hsp1 := valSpineLen_le_encSize (valSnd ct); have hsp2 := valSpineLen_le_encSize h
      have hsub : encSize (valSnd ct) ≤ encSize ct := by
        cases ct with | nil => exact Nat.le_refl _ | cons _ _ => simp [valSnd, encSize]
      have hui : encSize (valFVarSafe (valFst ct) (valNatAdd (.cons (valSnd ct) h))) ≤ 4 * M + 16 := by
        dsimp only [valFVarSafe]; cases valNatLt _ <;> simp only [encSize] <;> omega
      have hvi : encSize (valFVarSafe (valFst ct) h) ≤ M + 4 := by
        dsimp only [valFVarSafe]; cases valNatLt _ <;> simp only [encSize] <;> omega
      have hsz_step : encSize (valFDisj (valFConj (valFNeg (valFVarSafe (valFst ct) (valNatAdd (.cons (valSnd ct) h))))
            (valFVarSafe (valFst ct) h))
          (valFConj (valFIff (valFVarSafe (valFst ct) (valNatAdd (.cons (valSnd ct) h)))
            (valFVarSafe (valFst ct) h)) ac)) ≤
          encSize ac + 20 * M + 160 := by
        dsimp only [valFDisj, valFConj, valFNeg, valFIff, valFImpl, encSize, valTrue, boolToVal]; omega
      have hMp : M ≤ M ^ (max kU kV + 1) := by
        rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left M (Nat.one_le_pow _ M hM1)
      have hM1p : 1 ≤ M ^ (max kU kV + 1) := Nat.one_le_pow _ M hM1
      change encSize (valFDisj (valFConj (valFNeg (valFVarSafe (valFst ct) (valNatAdd (.cons (valSnd ct) h))))
            (valFVarSafe (valFst ct) h))
          (valFConj (valFIff (valFVarSafe (valFst ct) (valNatAdd (.cons (valSnd ct) h)))
            (valFVarSafe (valFst ct) h)) ac)) ≤
          encSize ac + 64 * (cU + cV + 4) * M ^ (max kU kV + 1)
      nlinarith)
    (vp_comp vp_valRev (vp_valRangeMap vp_fst vp_t2 (vp_const .nil)))
    (vp_const .nil) (vp_pair vp_fst vp_p2)

/-- Remap variables of a `Val`-encoded formula via `mapFn : Val → Val` (`(.cons i ctx) ↦ newIdx`). -/
def valMapFormulaVars (mapFn : Val → Val) (f ctx : Val) : Val :=
  valTreeRec (fun _ => .nil) (fun a => .cons .nil (mapFn a))
    (fun a => .cons (.cons (valFst a) (valFst (valSnd a))) (valFst (valSnd (valSnd a)))) f ctx

/-- `valMapFormulaVars` agrees with `SanthanamMA1LowerBound.mapFormulaVars`. -/
theorem valMapFormulaVars_formula {n m : Nat} (g : Fin n → Fin m) (mapFn : Val → Val) (ctx : Val)
    (hmap : ∀ i : Fin n, mapFn (.cons (natToVal i.val) ctx) = natToVal (g i).val) (f : FiniteSearch.Formula n) :
    valMapFormulaVars mapFn (formulaToVal f) ctx = formulaToVal (SanthanamMA1LowerBound.mapFormulaVars g f) := by
  induction f with
  | falsum => rfl
  | var i =>
      dsimp only [valMapFormulaVars, formulaToVal, valTreeRec, SanthanamMA1LowerBound.mapFormulaVars]
      rw [hmap i]
  | neg e ih =>
      dsimp only [valMapFormulaVars, formulaToVal, valTreeRec, valFst, valSnd,
        SanthanamMA1LowerBound.mapFormulaVars] at ih ⊢
      rw [ih]
  | conj e₁ e₂ ih₁ ih₂ =>
      dsimp only [valMapFormulaVars, formulaToVal, valTreeRec, valFst, valSnd,
        SanthanamMA1LowerBound.mapFormulaVars] at ih₁ ih₂ ⊢
      rw [ih₁, ih₂]

/-- `valMapFormulaVars mapFn` is `ValPolyComp` whenever `mapFn` is `ValPolyComp`. -/
theorem vp_valMapFormulaVars {mapFn f ctx : Val → Val}
    (hmap : ValPolyComp mapFn) (hf : ValPolyComp f) (hctx : ValPolyComp ctx) :
    ValPolyComp (fun a => valMapFormulaVars mapFn (f a) (ctx a)) := by
  let onN : Val → Val := fun _ => .nil
  let onL : Val → Val := fun a => .cons .nil (mapFn a)
  let onB : Val → Val := fun a => .cons (.cons (valFst a) (valFst (valSnd a))) (valFst (valSnd (valSnd a)))
  have hL : ValPolyComp onL := vp_pair (vp_const .nil) hmap
  have hB : ValPolyComp onB := vp_pair (vp_pair vp_fst vp_p2) vp_p3
  obtain ⟨cL, kL, hcL, hszL⟩ := valPolyComp_size_le hL
  have hmono : ∀ {M₁ M₂ : Nat} (ctx0 : Val) (n : Nat) (w : Val), encSize w = n → M₁ ≤ M₂ →
      valTreeBound onN onL onB w ctx0 M₁ → valTreeBound onN onL onB w ctx0 M₂ := by
    intro M₁ M₂ ctx0 n; induction n using Nat.strong_induction_on with
    | h n ihn =>
        intro w hwn hle hw
        cases w with
        | nil => exact Nat.le_trans hw hle
        | cons x y =>
            cases x with
            | nil => exact Nat.le_trans hw hle
            | cons tg l =>
                exact ⟨Nat.le_trans hw.1 hle,
                  ihn _ (by simp [encSize] at hwn; omega) l rfl hle hw.2.1,
                  ihn _ (by simp [encSize] at hwn; omega) y rfl hle hw.2.2⟩
  have hpoly : ∃ cM kM : Nat, 1 ≤ cM ∧ ∀ t ctx0 : Val,
      valTreeBound onN onL onB t ctx0 (cM * encSize (.cons t ctx0) ^ kM) := by
    refine ⟨(cL + 8) * 3 ^ (kL + 1), kL + 1, by
      have := Nat.one_le_pow (kL + 1) 3 (by decide); nlinarith, fun t ctx0 => ?_⟩
    set S := encSize (.cons t ctx0)
    set B := 2 * S + 1
    have hS1 : 1 ≤ S := encSize_pos _; have hB1 : 1 ≤ B := by dsimp only [B]; omega
    set K := cL * B ^ kL + 4
    have hK4 : 4 ≤ K := by dsimp only [K]; omega
    have hgen : ∀ (sz : Nat) (u : Val), encSize u = sz → encSize u ≤ S →
        valTreeBound onN onL onB u ctx0 (encSize u * K) ∧
        encSize (valTreeRec onN onL onB u ctx0) ≤ encSize u * K := by
      intro sz; induction sz using Nat.strong_induction_on with
      | h sz ih =>
          intro u hsz hu
          cases u with
          | nil =>
              exact ⟨by dsimp only [valTreeBound, onN, encSize]; omega,
                by dsimp only [onN, valTreeRec, encSize]; omega⟩
          | cons a r =>
              cases a with
              | nil =>
                  have harg : encSize (.cons r ctx0) ≤ B := by
                    have h1 : encSize ctx0 ≤ S := by dsimp only [S, encSize]; omega
                    have h2 : encSize r ≤ S := by simp only [encSize] at hu; omega
                    dsimp only [encSize, B]; omega
                  have h1 := Nat.le_trans (hszL (.cons r ctx0)) (Nat.mul_le_mul_left cL (Nat.pow_le_pow_left harg kL))
                  have hge : 1 ≤ encSize (.cons .nil r) := encSize_pos _
                  have h2 : encSize (onL (.cons r ctx0)) ≤ encSize (.cons .nil r) * K := by
                    have : encSize (onL (.cons r ctx0)) ≤ K := by dsimp only [K]; omega
                    nlinarith
                  exact ⟨h2, h2⟩
              | cons tag l =>
                  have hl_lt : encSize l < sz := by simp only [encSize] at hsz; omega
                  have hr_lt : encSize r < sz := by simp only [encSize] at hsz; omega
                  obtain ⟨hbl, hsl⟩ := ih (encSize l) hl_lt l rfl (by omega)
                  obtain ⟨hbr, hsr⟩ := ih (encSize r) hr_lt r rfl (by omega)
                  have hsum : encSize (.cons (.cons tag l) r) = encSize tag + encSize l + encSize r + 2 := by
                    simp only [encSize]; omega
                  have htag1 : 1 ≤ encSize tag := encSize_pos tag
                  have hrec : encSize (onB (.cons tag (.cons (valTreeRec onN onL onB l ctx0)
                      (.cons (valTreeRec onN onL onB r ctx0) ctx0)))) ≤
                      encSize (.cons (.cons tag l) r) * K := by
                    change 1 + (1 + encSize tag + encSize (valTreeRec onN onL onB l ctx0)) +
                      encSize (valTreeRec onN onL onB r ctx0) ≤ _
                    rw [hsum]; nlinarith
                  refine ⟨⟨hrec, hmono ctx0 _ l rfl (Nat.mul_le_mul_right _ (by omega)) hbl,
                    hmono ctx0 _ r rfl (Nat.mul_le_mul_right _ (by omega)) hbr⟩, hrec⟩
    obtain ⟨hb, _⟩ := hgen (encSize t) t rfl (by dsimp only [S, encSize]; omega)
    have hmul : encSize t * K ≤ (cL + 8) * 3 ^ (kL + 1) * S ^ (kL + 1) := by
      have htB : encSize t ≤ B := by dsimp only [B, S, encSize]; omega
      have h1 := Nat.mul_le_mul_right K htB
      have h2 : B * K = cL * B ^ (kL + 1) + 4 * B := by dsimp only [K]; rw [Nat.pow_succ]; ring
      have h3 : B ≤ B ^ (kL + 1) := by rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_left B (Nat.one_le_pow kL B hB1)
      have h4 : B ^ (kL + 1) ≤ 3 ^ (kL + 1) * S ^ (kL + 1) := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by dsimp only [B]; omega) (kL + 1)
      nlinarith
    exact hmono ctx0 _ t rfl hmul hb
  exact vp_tree (vp_const .nil) hL hB hpoly hf hctx

end KannanQBFComp

end PNP.UniformEPrMANearMaxKannan
