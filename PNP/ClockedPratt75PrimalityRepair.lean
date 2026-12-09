/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.ClockedDerandCRTYAndLiuPassRepair
import PNP.Pratt75PrimesInNPTheorem

/-!
# Clocked Complexity Class Soundness Repair: `Pratt '75` Primality in `NP ∩ coNP`

This module provides additive, clean-room refutations and a physical clocked `BinaryMachine`
repair for Pratt's primality-in-`NP` theorem (*SIAM J. Comput. '75*, `doi:10.1137/0204018`),
together with shared `CorePolyTimeFn` / `BinaryMachine` bridge lemmas reused by
`PNP.ClockedILW23AvoidAMAndPratt75Repair`:

- Refutes legacy `InSuccinctNP` (total collapse for all `L : ℕ → Prop`) and legacy
  `PolyManyOneReduction L Nat.Prime` (vacuous hardness of `Nat.Prime` for every `L`).
- Defines `InClockedNatNP`, `InClockedNatCoNP`, and `ClockedPolyManyOneReduction` on `ℕ → Bool`
  via `ClockedAlternationCore.InBM_NP` and `BMPolyTimeFn`.
- Compiles binary `modNatB`, `modPowNatB`, and a single-pass post-order Pratt primality stream
  verifier `verifyPrattStreamW` into `CorePolyTimeFn → InBM_NP`, proving `PRIMES ∈ NP ∩ coNP`
  genuinely under physical `BinaryMachine` clocks, countable anti-collapse diagonalization,
  concrete verified prime certificates (`2, 3, 5, 7, 17, 257, 65537`), Carmichael-`561` negative
  controls, and the re-anchored `NP`-completeness collapse consequence.
-/

namespace PNP.ClockedPratt75PrimalityRepair

open PNP.ClockedAlternationCore
  (bmEvaluate bmEvaluate_eq_evaluate bmEvaluate_mono_fuel bmTuple2 bmTuple3 bmTuple4
   bmTuple2_length bmTuple3_length bmTuple4_length
   InBM_P InBM_NP InBM_Sigma2 InBM_Pi2
   StackBlock SBState SB sbUpd sb_weaken sb_poly sb_ret sb_seq1 sb_seq3_0 sb_seq3_1 sb_seq3_2
   sbPushWord sb_pushWord sbPushLenOnes sb_pushLenOnes sbUnaryScaleConst sb_unaryScaleConst
   sbUnaryPowConst sb_unaryPowConst sbSimBM sb_simBM mkFin_ne)
open PNP.HeytingRefutationLattice
  (Word fstWord sndWord pairWord unpairWord pairWord_length
   fstWord_pairWord sndWord_pairWord fstWord_length_le sndWord_length_le unpairWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (evalTransducer evalTransducer_spec BMTransducerWitness BMPolyTimeFn
   BMDeciderWitness BMDecidableInP CorePolyTimeFn
   core_id core_const core_consBit core_headBit core_tailW core_isNil core_fst core_snd
   core_comp core_pair core_append core_eq core_ite core_loopBits_bounded
   core_polyBudget core_polyBudget_of core_unaryLenMul bmDecider_to_coreWordExpr_polyTimeFn
   corePolyTimeFn_iff_bmPolyTimeFn bmPolyTimeFn_comp)
open PNP.DAGResolutionWordCore
  (encodePairList encodePairList_length_le decodePairList decodePairList_encode)
open PNP.CuttingPlanesWordArith
  (core_fst_of core_snd_of core_tailW_of core_isNil_of core_consBit_of core_headBool_of
   core_notW core_orW core_xorW core_out_bound core_revW_of
   encodeNatB decodeNatB decodeNatB_encodeNatB encodeNatB_length_le
   isCanonNatB isCanonNatB_encodeNatB eq_of_isCanonNatB_decode_eq encodeNatB_decodeNatB
   trimZerosW trimZerosW_spec core_isCanonNatB_of core_trimZerosW_of
   addNatB addNatB_spec core_addNatB_of subNatB subNatB_spec core_subNatB_of
   ltNatB ltNatB_iff core_ltNatB_of mulNatB mulNatB_spec core_mulNatB_of)
open PNP.ClockedDerandCRTYAndLiuPassRepair
  (bmTuple2_eq_pairWord bmTuple3_eq_pairWord evalTransducer_mono_fuel
   bmEvaluate_of_evalTransducer_cons)

/-! ## Section 0: Shared Clocked `BinaryMachine` / `CorePolyTimeFn` Bridges & Word Primitives -/

/-- Exact `pairWord` unfolding for `bmTuple4 x u v w`. -/
theorem bmTuple4_eq_pairWord (x u v w : Word) :
    bmTuple4 x u v w = pairWord x (pairWord u (pairWord v w)) :=
  calc bmTuple4 x u v w = bmTuple2 x (bmTuple3 u v w) := rfl
    _ = pairWord x (bmTuple3 u v w) := bmTuple2_eq_pairWord _ _
    _ = pairWord x (pairWord u (pairWord v w)) := congrArg _ (bmTuple3_eq_pairWord u v w)

/-- Boolean conjunction of two `CorePolyTimeFn` predicates. -/
theorem core_andW {a b : Word → Bool}
    (ha : CorePolyTimeFn (fun x => [a x])) (hb : CorePolyTimeFn (fun x => [b x])) :
    CorePolyTimeFn (fun x => [a x && b x]) :=
  (core_ite ha hb (core_const [false])).of_eq fun x => by cases a x <;> cases b x <;> rfl

private theorem core_iteBool {P : Word → Bool} {t e : Word → Word}
    (hP : CorePolyTimeFn (fun x => [P x])) (ht : CorePolyTimeFn t) (he : CorePolyTimeFn e) :
    CorePolyTimeFn (fun x => if P x then t x else e x) :=
  (core_ite hP ht he).of_eq fun x => by cases P x <;> rfl

/-- Composition of a `CorePolyTimeFn` Boolean predicate with a `CorePolyTimeFn` word map. -/
theorem core_pred_comp {P : Word → Bool} {f : Word → Word}
    (hP : CorePolyTimeFn (fun x => [P x])) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [P (f x)]) :=
  (core_comp hP hf).of_eq fun _ => rfl

/-- Binary pairing `bmTuple2` of two `CorePolyTimeFn` maps. -/
theorem core_bmTuple2_of {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => bmTuple2 (f x) (g x)) :=
  (core_pair hf hg).of_eq fun x => (bmTuple2_eq_pairWord (f x) (g x)).symm

/-- Ternary pairing `bmTuple3` of three `CorePolyTimeFn` maps. -/
theorem core_bmTuple3_of {f g h : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) (hh : CorePolyTimeFn h) :
    CorePolyTimeFn (fun x => bmTuple3 (f x) (g x) (h x)) :=
  (core_pair hf (core_pair hg hh)).of_eq fun x => (bmTuple3_eq_pairWord (f x) (g x) (h x)).symm

/-- Any Boolean predicate computable in `CorePolyTimeFn` lies in `InBM_P`. -/
theorem inBM_P_of_corePolyTimeFn {L : Word → Bool}
    (h : CorePolyTimeFn (fun x => [L x])) : InBM_P L := by
  obtain ⟨W⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp h
  refine ⟨W.prog, W.coeff, W.deg, fun x => ?_⟩
  exact bmEvaluate_of_evalTransducer_cons
    (evalTransducer_mono_fuel (Nat.mul_le_mul_left W.coeff
      (Nat.pow_le_pow_left (by omega) W.deg)) (W.spec x))

/-- Every `InBM_P` language lifts to `CorePolyTimeFn (fun x => [L x])`. -/
theorem inBM_P_to_corePolyTimeFn {L : Word → Bool} (h : InBM_P L) :
    CorePolyTimeFn (fun x => [L x]) := by
  obtain ⟨p, ct, kt, hp⟩ := h
  refine bmDecider_to_coreWordExpr_polyTimeFn ⟨{
    prog := p, coeff := ct * 2 ^ kt, deg := kt
    spec := fun x => by
      rw [← bmEvaluate_eq_evaluate]
      have hpow : (x.length + 2) ^ kt ≤ 2 ^ kt * (x.length + 1) ^ kt := by
        calc (x.length + 2) ^ kt ≤ (2 * (x.length + 1)) ^ kt := Nat.pow_le_pow_left (by omega) kt
          _ = 2 ^ kt * (x.length + 1) ^ kt := mul_pow 2 (x.length + 1) kt
      have hle : ct * (x.length + 2) ^ kt ≤ ct * 2 ^ kt * (x.length + 1) ^ kt := by
        calc ct * (x.length + 2) ^ kt ≤ ct * (2 ^ kt * (x.length + 1) ^ kt) :=
              Nat.mul_le_mul_left ct hpow
          _ = ct * 2 ^ kt * (x.length + 1) ^ kt := by ring
      exact bmEvaluate_mono_fuel hle (hp x)
  }⟩

/-- Any `CorePolyTimeFn` verifier on `bmTuple2 x u` compiles directly to `InBM_NP`. -/
theorem inBM_NP_of_corePolyTimeFn {L : Word → Bool} {c₁ k₁ : Nat} {V : Word → Word → Bool}
    (hV : CorePolyTimeFn (fun pkt => [V (fstWord pkt) (sndWord pkt)]))
    (hSpec : ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧ V x u = true) :
    InBM_NP L := by
  obtain ⟨p, ct, kt, hp⟩ := inBM_P_of_corePolyTimeFn hV
  refine ⟨p, c₁, k₁, ct, kt, fun x => ?_⟩
  rw [hSpec x]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  have h1 := hp (bmTuple2 x u)
  dsimp only at h1
  rw [bmTuple2_eq_pairWord, fstWord_pairWord, sndWord_pairWord, ← bmTuple2_eq_pairWord] at h1
  dsimp only; rw [h1]; simp

/-- Any `CorePolyTimeFn` verifier on `bmTuple3 x u v` compiles directly to `InBM_Sigma2`. -/
theorem inBM_Sigma2_of_corePolyTimeFn {L : Word → Bool} {c₁ k₁ c₂ k₂ : Nat}
    {V : Word → Word → Word → Bool}
    (hV : CorePolyTimeFn (fun pkt => [V (fstWord pkt) (fstWord (sndWord pkt)) (sndWord (sndWord pkt))]))
    (hSpec : ∀ x : Word, L x = true ↔
      ∃ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ ∧
        ∀ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ → V x u v = true) :
    InBM_Sigma2 L := by
  obtain ⟨p, ct, kt, hp⟩ := inBM_P_of_corePolyTimeFn hV
  refine ⟨p, c₁, k₁, c₂, k₂, ct, kt, fun x => ?_⟩
  rw [hSpec x]
  refine exists_congr fun u => and_congr_right fun _ => forall_congr' fun v =>
    imp_congr_right fun _ => ?_
  have h1 := hp (bmTuple3 x u v)
  dsimp only at h1
  rw [bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord,
    sndWord_pairWord, ← bmTuple3_eq_pairWord] at h1
  dsimp only; rw [h1]; simp

/-- Any `CorePolyTimeFn` verifier on `bmTuple3 x u v` compiles directly to `InBM_Pi2`. -/
theorem inBM_Pi2_of_corePolyTimeFn {L : Word → Bool} {c₁ k₁ c₂ k₂ : Nat}
    {V : Word → Word → Word → Bool}
    (hV : CorePolyTimeFn (fun pkt => [V (fstWord pkt) (fstWord (sndWord pkt)) (sndWord (sndWord pkt))]))
    (hSpec : ∀ x : Word, L x = true ↔
      ∀ u : Word, u.length ≤ c₁ * (x.length + 1) ^ k₁ →
        ∃ v : Word, v.length ≤ c₂ * (x.length + 1) ^ k₂ ∧ V x u v = true) :
    InBM_Pi2 L := by
  obtain ⟨p, ct, kt, hp⟩ := inBM_P_of_corePolyTimeFn hV
  refine ⟨p, c₁, k₁, c₂, k₂, ct, kt, fun x => ?_⟩
  rw [hSpec x]
  refine forall_congr' fun u => imp_congr_right fun _ => exists_congr fun v =>
    and_congr_right fun _ => ?_
  have h1 := hp (bmTuple3 x u v)
  dsimp only at h1
  rw [bmTuple3_eq_pairWord, fstWord_pairWord, sndWord_pairWord, fstWord_pairWord,
    sndWord_pairWord, ← bmTuple3_eq_pairWord] at h1
  dsimp only; rw [h1]; simp

/-- Exact simulation of ANY clocked `BinaryMachine.Program` `p` running for `ct * (|x| + 2) ^ kt`
transitions decides `bmEvaluate p x (ct * (|x| + 2) ^ kt) = some true` inside `InBM_P`, even when
`p` does not halt on rejecting inputs. -/
theorem inBM_P_bmEvaluate_eq_some_true (p : PNP.BinaryMachine.Program) (ct kt : Nat) :
    InBM_P (fun x => decide (bmEvaluate p x (ct * (x.length + 2) ^ kt) = some true)) := by
  let r0 : Fin 11 := ⟨0, by decide⟩; let r1 : Fin 11 := ⟨1, by decide⟩
  let r7 : Fin 11 := ⟨7, by decide⟩; let r8 : Fin 11 := ⟨8, by decide⟩
  let r9 : Fin 11 := ⟨9, by decide⟩; let r10 : Fin 11 := ⟨10, by decide⟩
  let prepFuel : StackBlock 11 1 :=
    ClockedAlternationCore.sbSeq1 (sbPushLenOnes 11 r0 r7 r10)
      (ClockedAlternationCore.sbSeq1 (sbPushWord 11 r7 [true, true])
        (ClockedAlternationCore.sbSeq1 (sbUnaryPowConst 11 kt r7 r8 r9 r10)
          (sbUnaryScaleConst 11 ct r8 r1 r10)))
  let fullBlock : StackBlock 11 2 :=
    ClockedAlternationCore.sbSeq1 prepFuel
      (ClockedAlternationCore.sbSeq3 (sbSimBM p 4)
        (ClockedAlternationCore.sbRet 1) (ClockedAlternationCore.sbRet 0) (ClockedAlternationCore.sbRet 0))
  let Ctot : Nat := (kt + 1) * 28 + ct * 14 + (ct + 1) * (2 * p.length + 18) + 60
  let Dtot : Nat := kt + 1
  refine sb_poly (by decide : 0 < 11) fullBlock
    (fun x => decide (bmEvaluate p x (ct * (x.length + 2) ^ kt) = some true)) Ctot Dtot fun x => ?_
  let s0 : SBState 11 := fun i => if i.val = 0 then x else []
  have e1 := sb_pushLenOnes (mkFin_ne (by decide) : r0 ≠ r7) (mkFin_ne (by decide) : r0 ≠ r10)
    (mkFin_ne (by decide) : r7 ≠ r10) s0 (by simp [s0])
  let s1 := sbUpd s0 r7 (List.replicate (s0 r0).length true ++ s0 r7)
  have hs1_7 : s1 r7 = List.replicate x.length true := by simp [s1, s0, r0, r7]
  have e2 := sb_pushWord r7 [true, true] s1
  let s2 := sbUpd s1 r7 ([true, true] ++ s1 r7)
  have hs2_7 : s2 r7 = List.replicate (x.length + 2) true := by
    simp only [s2, sbUpd, ↓reduceIte, hs1_7]
    rw [show x.length + 2 = 2 + x.length by omega, List.replicate_add]; rfl
  have hs2_7len : (s2 r7).length = x.length + 2 := by rw [hs2_7, List.length_replicate]
  have e3 := sb_unaryPowConst kt (mkFin_ne (by decide) : r7 ≠ r8) (mkFin_ne (by decide) : r7 ≠ r9)
    (mkFin_ne (by decide) : r7 ≠ r10) (mkFin_ne (by decide) : r8 ≠ r9)
    (mkFin_ne (by decide) : r8 ≠ r10) (mkFin_ne (by decide) : r9 ≠ r10) s2
    (by simp [s2, s1, s0, r7]) (by simp [s2, s1, s0, r7])
    (by simp [s2, s1, s0, r7]) (by rw [hs2_7len]; omega)
  let s3 := sbUpd s2 r8 (List.replicate ((s2 r7).length ^ kt) true)
  have hs3_8 : s3 r8 = List.replicate ((x.length + 2) ^ kt) true := by
    simp only [s3, sbUpd, ↓reduceIte, hs2_7len]
  have e4 := sb_unaryScaleConst ct (mkFin_ne (by decide) : r8 ≠ r1)
    (mkFin_ne (by decide) : r8 ≠ r10) (mkFin_ne (by decide) : r1 ≠ r10) s3
    (by simp [s3, s2, s1, s0, r8, r7])
  let s4 := sbUpd s3 r1 (List.replicate (ct * (s3 r8).length) true ++ s3 r1)
  have hs4_1 : s4 ⟨1, by omega⟩ = List.replicate (ct * (x.length + 2) ^ kt) true := by
    have hr1 : s3 r1 = [] := by simp [s3, s2, s1, s0, r1, r8, r7]
    have h8len : (s3 r8).length = (x.length + 2) ^ kt := by rw [hs3_8, List.length_replicate]
    simpa [s4, r1, hr1, h8len]
  obtain ⟨s5, eSim, _⟩ := sb_simBM p 4 (ct * (x.length + 2) ^ kt) x s4
    (by simp [s4, s3, s2, s1, s0, r1, r8, r7]) hs4_1
    (by simp [s4, s3, s2, s1, s0, r1, r8, r7]) (by simp [s4, s3, s2, s1, s0, r1, r8, r7])
    (by simp [s4, s3, s2, s1, s0, r1, r8, r7]) (by simp [s4, s3, s2, s1, s0, r1, r8, r7])
    (by simp [s4, s3, s2, s1, s0, r1, r8, r7])
  have eFull : SB fullBlock s0
      (if decide (bmEvaluate p x (ct * (x.length + 2) ^ kt) = some true) then 1 else 0) s5
      ((7 * (s0 r0).length + 7) +
        (([true, true].length + 1) + (((kt + 1) * ((s2 r7).length ^ kt * (7 * (s2 r7).length + 14) + 5)) +
          (ct * (7 * (s3 r8).length + 7) + 1))) +
        ((8 * x.length + (ct * (x.length + 2) ^ kt + 1) * (2 * p.length + 18) + 20) + 1)) := by
    refine sb_seq1 (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 e4))) ?_
    change SB _ s4 _ s5 _
    cases hev : bmEvaluate p x (ct * (x.length + 2) ^ kt) with
    | none => rw [hev] at eSim; simpa using sb_seq3_2 eSim (sb_ret (0 : Fin 2) s5)
    | some b =>
      cases b with
      | true => rw [hev] at eSim; simpa using sb_seq3_0 eSim (sb_ret (1 : Fin 2) s5)
      | false => rw [hev] at eSim; simpa using sb_seq3_1 eSim (sb_ret (0 : Fin 2) s5)
  refine ⟨s5, sb_weaken eFull ?_⟩
  set N := x.length + 2
  have hN1 : 1 ≤ N := by omega
  have hPowLe : N ^ kt ≤ N ^ Dtot := Nat.pow_le_pow_right hN1 (by omega : kt ≤ Dtot)
  have hNLe : N ≤ N ^ Dtot := by simpa using Nat.pow_le_pow_right hN1 (by omega : 1 ≤ Dtot)
  have h1Le : 1 ≤ N ^ Dtot := Nat.one_le_pow Dtot N hN1
  have hMulLe : N ^ kt * (7 * N + 14) ≤ 14 * N ^ Dtot := by
    calc N ^ kt * (7 * N + 14) ≤ N ^ kt * (14 * N) := Nat.mul_le_mul_left _ (by omega)
      _ = 14 * (N ^ kt * N) := by ring
      _ = 14 * N ^ Dtot := by rw [← Nat.pow_succ]
  have hs0len : (s0 r0).length = x.length := by simp [s0, r0]
  have hs3len : (s3 r8).length = N ^ kt := by rw [hs3_8, List.length_replicate]
  rw [hs0len, hs2_7len, hs3len]
  have hA : (kt + 1) * (N ^ kt * (7 * N + 14) + 5) ≤ (kt + 1) * 28 * N ^ Dtot := by
    calc _ ≤ (kt + 1) * (28 * N ^ Dtot) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hB : ct * (7 * N ^ kt + 7) ≤ ct * 14 * N ^ Dtot := by
    calc _ ≤ ct * (14 * N ^ Dtot) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  have hC : (ct * N ^ kt + 1) * (2 * p.length + 18) ≤ (ct + 1) * (2 * p.length + 18) * N ^ Dtot := by
    have hinner : ct * N ^ kt + 1 ≤ (ct + 1) * N ^ Dtot := by
      have := Nat.mul_le_mul_left ct hPowLe
      have : (ct + 1) * N ^ Dtot = ct * N ^ Dtot + N ^ Dtot := by ring
      omega
    calc _ ≤ (ct + 1) * N ^ Dtot * (2 * p.length + 18) := Nat.mul_le_mul_right _ hinner
      _ = _ := by ring
  have hExpand : Ctot * N ^ Dtot = (kt + 1) * 28 * N ^ Dtot + ct * 14 * N ^ Dtot +
      (ct + 1) * (2 * p.length + 18) * N ^ Dtot + 60 * N ^ Dtot := by dsimp only [Ctot]; ring
  simp only [List.length_cons, List.length_nil]
  omega

/-- Every clocked `bmEvaluate p x (ct * (|x| + 2) ^ kt) = some true` check lies in `CorePolyTimeFn`. -/
theorem core_bmEvaluate_eq_some_true (p : PNP.BinaryMachine.Program) (ct kt : Nat) :
    CorePolyTimeFn (fun x => [decide (bmEvaluate p x (ct * (x.length + 2) ^ kt) = some true)]) :=
  inBM_P_to_corePolyTimeFn (inBM_P_bmEvaluate_eq_some_true p ct kt)

/-- Drop the first `u.length` bits from `xs`, computable in `CorePolyTimeFn`. -/
def dropPrefixU (u xs : Word) : Word := u.foldl (fun acc _ => acc.tail) xs

/-- `dropPrefixU u xs` equals `xs.drop u.length`. -/
theorem dropPrefixU_eq_drop (u xs : Word) : dropPrefixU u xs = xs.drop u.length := by
  induction u generalizing xs with
  | nil => simp [dropPrefixU]
  | cons _ tl ih =>
    simp only [dropPrefixU, List.foldl_cons, List.length_cons]
    change dropPrefixU tl xs.tail = xs.drop (tl.length + 1)
    rw [ih xs.tail]; cases xs <;> simp

/-- `CorePolyTimeFn` closure for `dropPrefixU`. -/
theorem core_dropPrefixU_of {fu fxs : Word → Word}
    (hu : CorePolyTimeFn fu) (hxs : CorePolyTimeFn fxs) :
    CorePolyTimeFn (fun w => dropPrefixU (fu w) (fxs w)) := by
  obtain ⟨Cx, Dx, _, hCx⟩ := core_out_bound hxs
  exact core_loopBits_bounded hu hxs (stepFn := fun _ acc _ => acc.tail)
    (core_tailW_of (core_fst_of core_snd))
    (fun w acc => acc.length ≤ (fxs w).length) Cx Dx (fun _ => le_rfl)
    (fun w _ acc hacc => ⟨le_trans hacc (hCx w), le_trans (by simp [List.length_tail]) hacc⟩)

/-- Word-length comparison `|f x| ≤ |g x|` in `CorePolyTimeFn`. -/
theorem core_lenLe_of {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [decide ((f x).length ≤ (g x).length)]) :=
  (core_isNil_of (core_dropPrefixU_of hg hf)).of_eq fun x => by
    simp only [dropPrefixU_eq_drop]
    by_cases h : (f x).length ≤ (g x).length
    · have hd : (f x).drop (g x).length = [] := List.drop_eq_nil_iff.mpr h
      simp [hd, h]
    · have hne : (f x).drop (g x).length ≠ [] := fun hd => h (List.drop_eq_nil_iff.mp hd)
      cases hdrop : (f x).drop (g x).length with
      | nil => exact absurd hdrop hne
      | cons _ _ => simp [h]

/-- Word-length equality `|f x| = |g x|` in `CorePolyTimeFn`. -/
theorem core_lenEq_of {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [decide ((f x).length = (g x).length)]) :=
  (core_andW (core_lenLe_of hf hg) (core_lenLe_of hg hf)).of_eq fun x => by
    by_cases h : (f x).length = (g x).length
    · simp [h]
    · have hFalse : (decide ((f x).length ≤ (g x).length) && decide ((g x).length ≤ (f x).length)) = false := by
        cases h1 : decide ((f x).length ≤ (g x).length) <;> cases h2 : decide ((g x).length ≤ (f x).length) <;>
          simp_all
        omega
      simp [h, hFalse]


/-! ## Section 1: `Pratt '75` Legacy Refutations & Clocked `BinaryMachine` Primality Repair -/

/-- **Refutation 1 (`pratt75_succinct_np_total_collapse`):**
Legacy `PNP.Pratt75.InSuccinctNP` and `InSuccinctCoNP` collapse unconditionally for EVERY
predicate `L : ℕ → Prop` via `Cert := Unit`, `verify n _ := decide (L n)`, and zero bit-ops. -/
theorem pratt75_succinct_np_total_collapse (L : ℕ → Prop) :
    PNP.Pratt75.InSuccinctNP L ∧ PNP.Pratt75.InSuccinctCoNP L := by
  classical
  have mk : ∀ P : ℕ → Prop, PNP.Pratt75.InSuccinctNP P := fun P => ⟨{
    Cert := Unit, verify := fun n _ => decide (P n), certBitLen := fun _ => 0
    verifBitOps := fun _ _ => 0, sizeConst := 0, sizeDeg := 0, timeConst := 0, timeDeg := 0
    sound := fun _ _ h => decide_eq_true_eq.mp h
    complete := fun _ hP => ⟨(), decide_eq_true hP, by simp, by simp⟩
  }⟩
  exact ⟨mk L, mk (fun n => ¬ L n)⟩

/-- **Refutation 2 (`pratt75_primes_trivially_all_hard`):**
Legacy `PNP.Pratt75.PolyManyOneReduction L Nat.Prime` is inhabited for EVERY `L : ℕ → Prop` via
`map n := if L n then 2 else 4` and zero evaluation bit-ops. -/
theorem pratt75_primes_trivially_all_hard (L : ℕ → Prop) :
    Nonempty (PNP.Pratt75.PolyManyOneReduction L Nat.Prime) := by
  classical
  refine ⟨{
    map := fun n => if L n then 2 else 4
    lenConst := 3, lenDeg := 0, evalBitOps := fun _ => 0, evalConst := 0, evalDeg := 0
    lenConst_pos := by decide
    correct := fun n => by by_cases h : L n <;> simp [h] <;> decide
    len_bound := fun n => by by_cases h : L n <;> simp [h, PNP.Pratt75.natBitLen] <;> decide
    eval_bound := fun _ => Nat.zero_le _
  }⟩

/-- Canonical binary encoding of a numerical decision problem `P : ℕ → Bool` on `Word → Bool`. -/
def encodeNatLang (P : ℕ → Bool) : Word → Bool :=
  fun w => isCanonNatB w && P (decodeNatB w)

/-- Genuine clocked `BinaryMachine` `NP` class on numerical languages `P : ℕ → Bool`. -/
def InClockedNatNP (P : ℕ → Bool) : Prop := InBM_NP (encodeNatLang P)

/-- Genuine clocked `BinaryMachine` `coNP` class on numerical languages `P : ℕ → Bool`. -/
def InClockedNatCoNP (P : ℕ → Bool) : Prop := InClockedNatNP (fun n => !(P n))

/-- Genuine clocked polynomial-time many-one reduction between numerical predicates `A, B : ℕ → Bool`
carrying a `BMPolyTimeFn` transducer preserving canonical binary encoding. -/
structure ClockedPolyManyOneReduction (A B : ℕ → Bool) where
  -- Word-level polynomial-time reduction map on canonical binary encodings.
  mapW : Word → Word
  -- Physical `BinaryMachine` polynomial-time computability witness for `mapW`.
  mapW_poly : BMPolyTimeFn mapW
  -- Preservation of canonical binary integer encoding on all inputs `encodeNatB n`.
  canon : ∀ n : ℕ, isCanonNatB (mapW (encodeNatB n)) = true
  -- Exact many-one correctness: `A n = B (decodeNatB (mapW (encodeNatB n)))`.
  correct : ∀ n : ℕ, A n = B (decodeNatB (mapW (encodeNatB n)))

/-- Downward closure of `InClockedNatNP` under `ClockedPolyManyOneReduction`. -/
theorem inClockedNatNP_of_reduction {A B : ℕ → Bool}
    (R : ClockedPolyManyOneReduction A B) (hB : InClockedNatNP B) : InClockedNatNP A := by
  obtain ⟨p, c₁, k₁, ct, kt, hp⟩ := hB
  have hMapCore := (corePolyTimeFn_iff_bmPolyTimeFn _).mpr R.mapW_poly
  obtain ⟨Cm, Dm, _, hCm⟩ := core_out_bound hMapCore
  let cW := c₁ * (Cm + 1) ^ k₁; let kW := Dm * k₁
  let V (x u : Word) : Bool :=
    isCanonNatB x && decide (u.length ≤ c₁ * ((R.mapW x).length + 1) ^ k₁) &&
    decide (bmEvaluate p (bmTuple2 (R.mapW x) u)
      (ct * ((bmTuple2 (R.mapW x) u).length + 2) ^ kt) = some true)
  have hVcore : CorePolyTimeFn (fun pkt => [V (fstWord pkt) (sndWord pkt)]) := by
    have hx := core_fst; have hu := core_snd; have hmx := core_comp hMapCore hx
    have huLe : CorePolyTimeFn (fun pkt =>
        [decide ((sndWord pkt).length ≤ c₁ * ((R.mapW (fstWord pkt)).length + 1) ^ k₁)]) :=
      (core_lenLe_of hu (core_comp (core_polyBudget c₁ k₁) hmx)).of_eq fun _ => by simp
    have hEv := core_pred_comp (core_bmEvaluate_eq_some_true p ct kt) (core_bmTuple2_of hmx hu)
    exact (core_andW (core_andW (core_isCanonNatB_of hx) huLe) hEv).of_eq fun _ => rfl
  refine inBM_NP_of_corePolyTimeFn (c₁ := cW) (k₁ := kW) hVcore fun x => ?_
  constructor
  · intro hA; simp only [encodeNatLang, Bool.and_eq_true] at hA
    have hxEq : encodeNatB (decodeNatB x) = x := encodeNatB_decodeNatB hA.1
    have hCanM : isCanonNatB (R.mapW x) = true := hxEq ▸ R.canon (decodeNatB x)
    have hCorr : A (decodeNatB x) = B (decodeNatB (R.mapW x)) := by
      have h := R.correct (decodeNatB x); rwa [hxEq] at h
    obtain ⟨u, hu, hev⟩ := (hp (R.mapW x)).mp (by simp [encodeNatLang, hCanM, ← hCorr, hA.2])
    have h1 : 1 ≤ (x.length + 1) ^ Dm := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hml : (R.mapW x).length + 1 ≤ (Cm + 1) * (x.length + 1) ^ Dm := by have := hCm x; nlinarith
    have hpow : ((R.mapW x).length + 1) ^ k₁ ≤ (Cm + 1) ^ k₁ * (x.length + 1) ^ kW := by
      calc _ ≤ ((Cm + 1) * (x.length + 1) ^ Dm) ^ k₁ := Nat.pow_le_pow_left hml k₁
        _ = _ := by rw [mul_pow, ← pow_mul]
    have huW : u.length ≤ cW * (x.length + 1) ^ kW := by
      calc u.length ≤ c₁ * ((Cm + 1) ^ k₁ * (x.length + 1) ^ kW) :=
            le_trans hu (Nat.mul_le_mul_left c₁ hpow)
        _ = _ := by dsimp only [cW]; ring
    exact ⟨u, huW, by dsimp only [V]; rw [hA.1, decide_eq_true hu, decide_eq_true hev]; rfl⟩
  · rintro ⟨u, _, hV⟩; simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hV
    have hxEq : encodeNatB (decodeNatB x) = x := encodeNatB_decodeNatB hV.1.1
    have hCorr : A (decodeNatB x) = B (decodeNatB (R.mapW x)) := by
      have h := R.correct (decodeNatB x); rwa [hxEq] at h
    have hBM := (hp (R.mapW x)).mpr ⟨u, hV.1.2, hV.2⟩
    simp only [encodeNatLang, Bool.and_eq_true] at hBM
    simp [encodeNatLang, hV.1.1, hCorr, hBM.2]

private theorem decodeNatB_lt_two_pow (w : Word) : decodeNatB w < 2 ^ w.length := by
  induction w with
  | nil => simp [decodeNatB]
  | cons b bs ih =>
    simp only [PNP.CuttingPlanesWordArith.decodeNatB_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

private theorem decodeNatB_append_singleton (ws : Word) (b : Bool) :
    decodeNatB (ws ++ [b]) = decodeNatB ws + (if b then 1 else 0) * 2 ^ ws.length := by
  induction ws with
  | nil => cases b <;> simp [decodeNatB]
  | cons x xs ih =>
    simp only [List.cons_append, PNP.CuttingPlanesWordArith.decodeNatB_cons, List.length_cons,
      pow_succ, ih]
    cases x <;> cases b <;> simp <;> omega

private theorem isCanonNatB_ge_pow (w : Word) (hc : isCanonNatB w = true) (hne : w ≠ []) :
    2 ^ (w.length - 1) ≤ decodeNatB w := by
  induction w with
  | nil => exact absurd rfl hne
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b
      · simp [isCanonNatB] at hc
      · simp [decodeNatB]
    | cons c cs =>
      have hc' : isCanonNatB (c :: cs) = true := by simpa [isCanonNatB] using hc
      have hih := ih hc' (List.cons_ne_nil c cs)
      simp only [List.length_cons, Nat.add_sub_cancel] at hih ⊢
      rw [PNP.CuttingPlanesWordArith.decodeNatB_cons, pow_succ]
      cases b <;> simp only [↓reduceIte, Bool.false_eq_true, add_zero] <;> omega

private theorem isCanonNatB_length_le_of_lt {w : Word} {m : Nat}
    (hc : isCanonNatB w = true) (h : decodeNatB w < 2 ^ m) : w.length ≤ m := by
  cases hw : w with
  | nil => simp
  | cons b bs =>
    have hge := isCanonNatB_ge_pow w hc (by simp [hw])
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (lt_of_le_of_lt hge h)
    simp only [hw, List.length_cons] at this ⊢; omega

private theorem encodeNatB_length_le_of_lt {n m : Nat} (h : n < 2 ^ m) :
    (encodeNatB n).length ≤ m :=
  isCanonNatB_length_le_of_lt (isCanonNatB_encodeNatB n) (by rwa [decodeNatB_encodeNatB])

private theorem encodeNatB_one : encodeNatB 1 = [true] :=
  eq_of_isCanonNatB_decode_eq (isCanonNatB_encodeNatB 1) rfl (by rw [decodeNatB_encodeNatB]; rfl)

private theorem encodeNatB_two : encodeNatB 2 = [false, true] :=
  eq_of_isCanonNatB_decode_eq (isCanonNatB_encodeNatB 2) rfl (by rw [decodeNatB_encodeNatB]; rfl)

private theorem nat_log2_le_encodeNatB_length (n : Nat) : Nat.log 2 n ≤ (encodeNatB n).length := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlt : n < 2 ^ (encodeNatB n).length := by
      simpa [decodeNatB_encodeNatB] using decodeNatB_lt_two_pow (encodeNatB n)
    have := (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) hn).mpr hlt; omega

/-- Compiled `NP` verifier for composites (`n < 2` or `n = a * b` with `1 < a, b`) in binary. -/
def verifyCompositeW (x u : Word) : Bool :=
  let a := fstWord u; let b := sndWord u
  isCanonNatB x && (ltNatB x (encodeNatB 2) ||
    (isCanonNatB a && isCanonNatB b && ltNatB [true] a && ltNatB [true] b && (mulNatB a b == x)))

/-- **Clocked `COMPOSITES ∈ NP` (`clocked_pratt75_composites_in_np`):**
Composites lie in `InClockedNatNP` via a `CorePolyTimeFn`-compiled `BinaryMachine` multiplier. -/
theorem clocked_pratt75_composites_in_np : InClockedNatNP (fun n => !(decide (Nat.Prime n))) := by
  have hVcore : CorePolyTimeFn (fun pkt => [verifyCompositeW (fstWord pkt) (sndWord pkt)]) := by
    have hx := core_fst; have ha := core_fst_of core_snd; have hb := core_snd_of core_snd
    have hF := core_andW (core_andW (core_andW (core_andW (core_isCanonNatB_of ha)
      (core_isCanonNatB_of hb)) (core_ltNatB_of (core_const [true]) ha))
      (core_ltNatB_of (core_const [true]) hb)) (core_eq (core_mulNatB_of ha hb) hx)
    exact (core_andW (core_isCanonNatB_of hx)
      (core_orW (core_ltNatB_of hx (core_const (encodeNatB 2))) hF)).of_eq fun _ => rfl
  refine inBM_NP_of_corePolyTimeFn (c₁ := 3) (k₁ := 1) hVcore fun x => ?_
  simp only [encodeNatLang, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨hCan, hNotP⟩
    by_cases hlt2 : decodeNatB x < 2
    · exact ⟨[], by simp, by simp [verifyCompositeW, hCan, ltNatB_iff, decodeNatB_encodeNatB, hlt2]⟩
    · obtain ⟨a, hdvd, ha2, halt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hNotP
      let b := decodeNatB x / a
      have hab : a * b = decodeNatB x := Nat.mul_div_cancel' hdvd
      have hb2 : 1 < b := by
        by_contra hb; have : b ≤ 1 := by omega
        have : decodeNatB x ≤ a := by
          calc decodeNatB x = a * b := hab.symm
            _ ≤ a * 1 := Nat.mul_le_mul_left a this
            _ = a := mul_one a
        omega
      have ha1 : 1 < a := by omega
      have haLen : (encodeNatB a).length ≤ x.length :=
        encodeNatB_length_le_of_lt (lt_trans halt (decodeNatB_lt_two_pow x))
      have hbLen : (encodeNatB b).length ≤ x.length :=
        encodeNatB_length_le_of_lt
          (lt_of_le_of_lt (Nat.div_le_self (decodeNatB x) a) (decodeNatB_lt_two_pow x))
      refine ⟨pairWord (encodeNatB a) (encodeNatB b), by rw [pairWord_length, pow_one]; omega, ?_⟩
      have hmul : mulNatB (encodeNatB a) (encodeNatB b) = x :=
        eq_of_isCanonNatB_decode_eq (mulNatB_spec _ _).1 hCan
          (by rw [(mulNatB_spec _ _).2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB, hab])
      have hd1 : decodeNatB [true] = 1 := rfl
      simp [verifyCompositeW, hCan, isCanonNatB_encodeNatB, ltNatB_iff, hd1,
        decodeNatB_encodeNatB, ha1, hb2, hmul]
  · rintro ⟨u, _, hV⟩
    simp only [verifyCompositeW, Bool.and_eq_true, Bool.or_eq_true, ltNatB_iff, beq_iff_eq,
      decodeNatB_encodeNatB] at hV
    refine ⟨hV.1, fun hp => ?_⟩
    rcases hV.2 with hlt2 | ⟨⟨⟨⟨_, _⟩, ha1⟩, hb1⟩, hmul⟩
    · have := hp.two_le; omega
    · have hd1 : decodeNatB [true] = 1 := rfl; rw [hd1] at ha1 hb1
      have heq : decodeNatB (fstWord u) * decodeNatB (sndWord u) = decodeNatB x := by
        rw [← (mulNatB_spec _ _).2.1, hmul]
      rcases hp.eq_one_or_self_of_dvd (decodeNatB (fstWord u)) ⟨_, heq.symm⟩ with h1 | hs
      · omega
      · rw [hs] at heq; nlinarith

/-- One MSB-to-LSB binary remainder step `r ↦ (2 * r + bit) % b` (or `[]` when `b = 0`). -/
def modStepW (b r : Word) (bit : Bool) : Word :=
  if ltNatB [] b then
    let r2 := trimZerosW (bit :: r)
    if ltNatB r2 b then r2 else subNatB r2 b
  else []

/-- Binary integer remainder `a % b` in canonical LSB-first representation (`CorePolyTimeFn`). -/
def modNatB (a b : Word) : Word := a.reverse.foldl (modStepW b) []

private theorem modStepW_spec {b r : Word} (hb : 0 < decodeNatB b)
    (hr : decodeNatB r < decodeNatB b) (bit : Bool) :
    isCanonNatB (modStepW b r bit) = true ∧
    decodeNatB (modStepW b r bit) = (2 * decodeNatB r + if bit then 1 else 0) % decodeNatB b ∧
    decodeNatB (modStepW b r bit) < decodeNatB b ∧ (modStepW b r bit).length ≤ b.length := by
  have hlt0 : ltNatB [] b = true := (ltNatB_iff _ _).mpr (by simpa [decodeNatB] using hb)
  have htr := trimZerosW_spec (bit :: r)
  have hd2 : decodeNatB (trimZerosW (bit :: r)) = 2 * decodeNatB r + if bit then 1 else 0 := by
    rw [htr.2.1, PNP.CuttingPlanesWordArith.decodeNatB_cons]
  simp only [modStepW, hlt0, ↓reduceIte]
  by_cases hlt : ltNatB (trimZerosW (bit :: r)) b = true
  · have hlt' : decodeNatB (trimZerosW (bit :: r)) < decodeNatB b := (ltNatB_iff _ _).mp hlt
    simp only [hlt, ↓reduceIte]
    exact ⟨htr.1, by rw [hd2, Nat.mod_eq_of_lt (hd2 ▸ hlt')], hlt',
      isCanonNatB_length_le_of_lt htr.1 (lt_trans hlt' (decodeNatB_lt_two_pow b))⟩
  · have hge : decodeNatB b ≤ decodeNatB (trimZerosW (bit :: r)) := by
      have := mt (ltNatB_iff _ _).mpr (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hlt)); omega
    have hsub := subNatB_spec hge
    have hltSub : decodeNatB (subNatB (trimZerosW (bit :: r)) b) < decodeNatB b := by
      rw [hsub.2.1, hd2]; cases bit <;> simp <;> omega
    have hmod : (2 * decodeNatB r + if bit then 1 else 0) % decodeNatB b =
        decodeNatB (trimZerosW (bit :: r)) - decodeNatB b := by
      rw [← hd2, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by rw [hd2]; cases bit <;> simp <;> omega)]
    simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    exact ⟨hsub.1, by rw [hsub.2.1, hmod], hltSub,
      isCanonNatB_length_le_of_lt hsub.1 (lt_trans hltSub (decodeNatB_lt_two_pow b))⟩

private theorem modNatB_spec (a b : Word) :
    isCanonNatB (modNatB a b) = true ∧ (modNatB a b).length ≤ b.length ∧
    (0 < decodeNatB b → decodeNatB (modNatB a b) = decodeNatB a % decodeNatB b ∧
      decodeNatB (modNatB a b) < decodeNatB b) := by
  by_cases hb : 0 < decodeNatB b
  · have hgen : ∀ (xs r : Word), isCanonNatB r = true → decodeNatB r < decodeNatB b →
        isCanonNatB (xs.foldl (modStepW b) r) = true ∧
        decodeNatB (xs.foldl (modStepW b) r) =
          (decodeNatB r * 2 ^ xs.length + decodeNatB xs.reverse) % decodeNatB b ∧
        decodeNatB (xs.foldl (modStepW b) r) < decodeNatB b := by
      intro xs; induction xs with
      | nil => intro r hc hr; simp [hc, PNP.CuttingPlanesWordArith.decodeNatB_nil, Nat.mod_eq_of_lt hr, hr]
      | cons bit tl ih =>
        intro r _ hr; have hs := modStepW_spec hb hr bit
        obtain ⟨hc', hd', hlt'⟩ := ih (modStepW b r bit) hs.1 hs.2.2.1
        refine ⟨hc', ?_, hlt'⟩
        rw [List.foldl_cons, hd', hs.2.1, List.reverse_cons, decodeNatB_append_singleton,
          List.length_reverse, List.length_cons, pow_succ]
        rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]; congr 1; ring
    obtain ⟨hc, hd, hlt⟩ := hgen a.reverse [] rfl (by simpa [decodeNatB] using hb)
    simp only [PNP.CuttingPlanesWordArith.decodeNatB_nil, Nat.zero_mul, Nat.zero_add,
      List.reverse_reverse] at hc hd hlt
    exact ⟨hc, isCanonNatB_length_le_of_lt hc (lt_trans hlt (decodeNatB_lt_two_pow b)), fun _ => ⟨hd, hlt⟩⟩
  · have hlt0 : ltNatB [] b = false := Bool.eq_false_iff.mpr fun h =>
      hb (by simpa [decodeNatB] using (ltNatB_iff _ _).mp h)
    have hnil : ∀ xs : Word, xs.foldl (modStepW b) [] = [] := by
      intro xs; induction xs with
      | nil => rfl | cons bit tl ih => simp [List.foldl_cons, modStepW, hlt0, ih]
    simp [modNatB, hnil, isCanonNatB, hb]

private theorem core_modNatB_of {fa fb : Word → Word}
    (ha : CorePolyTimeFn fa) (hb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun w => modNatB (fa w) (fb w)) := by
  obtain ⟨Cb, Db, _, hCb⟩ := core_out_bound hb
  have hbit := core_headBool_of core_fst; have hacc := core_fst_of core_snd
  have hbw := core_comp hb (core_snd_of core_snd)
  have hr2 := core_trimZerosW_of (core_ite hbit (core_consBit_of hacc true) (core_consBit_of hacc false))
  have hstep : CorePolyTimeFn (fun p =>
      modStepW (fb (sndWord (sndWord p))) (fstWord (sndWord p)) ((fstWord p).headD false)) :=
    (core_ite (core_ltNatB_of (core_const []) hbw)
      (core_ite (core_ltNatB_of hr2 hbw) hr2 (core_subNatB_of hr2 hbw)) (core_const [])).of_eq fun p => by
      dsimp only [modStepW]
      cases (fstWord p).headD false <;> cases ltNatB [] (fb (sndWord (sndWord p))) <;> simp [List.head?_cons]
  exact core_loopBits_bounded (stepFn := fun bit acc w => modStepW (fb w) acc bit)
    (core_revW_of ha) (core_const []) hstep
    (fun w acc => acc.length ≤ (fb w).length ∧
      (0 < decodeNatB (fb w) → isCanonNatB acc = true ∧ decodeNatB acc < decodeNatB (fb w))) Cb Db
    (fun w => ⟨Nat.zero_le _, fun h => ⟨rfl, by simpa [decodeNatB] using h⟩⟩)
    (fun w bit acc ⟨hlen, hinv⟩ => by
      refine ⟨le_trans hlen (hCb w), ?_⟩
      by_cases hb0 : 0 < decodeNatB (fb w)
      · have hs := modStepW_spec hb0 (hinv hb0).2 bit; exact ⟨hs.2.2.2, fun _ => ⟨hs.1, hs.2.2.1⟩⟩
      · have hlt0 : ltNatB [] (fb w) = false := Bool.eq_false_iff.mpr fun h =>
          hb0 (by simpa [decodeNatB] using (ltNatB_iff _ _).mp h)
        simp [modStepW, hlt0, hb0])

/-- One MSB-to-LSB binary modular exponentiation step `acc ↦ (acc² · a^bit) % m`. -/
def modPowStepW (a m acc : Word) (bit : Bool) : Word :=
  let sq := modNatB (mulNatB acc acc) m
  if bit then modNatB (mulNatB sq a) m else sq

/-- Binary modular exponentiation `a ^ e % m` in canonical LSB-first form (`CorePolyTimeFn`). -/
def modPowNatB (a e m : Word) : Word :=
  e.reverse.foldl (modPowStepW a m) (modNatB [true] m)

private theorem modPowNatB_spec (a e m : Word) (hm : 1 < decodeNatB m) :
    isCanonNatB (modPowNatB a e m) = true ∧
    decodeNatB (modPowNatB a e m) = (decodeNatB a ^ decodeNatB e) % decodeNatB m := by
  have hm0 : 0 < decodeNatB m := by omega
  have hgen : ∀ (xs acc : Word), isCanonNatB acc = true → decodeNatB acc < decodeNatB m →
      isCanonNatB (xs.foldl (modPowStepW a m) acc) = true ∧
      decodeNatB (xs.foldl (modPowStepW a m) acc) =
        (decodeNatB acc ^ (2 ^ xs.length) * decodeNatB a ^ decodeNatB xs.reverse) % decodeNatB m := by
    intro xs; induction xs with
    | nil => intro acc hc hlt; simp [hc, PNP.CuttingPlanesWordArith.decodeNatB_nil, Nat.mod_eq_of_lt hlt]
    | cons bit tl ih =>
      intro acc _ _; have hsq := modNatB_spec (mulNatB acc acc) m
      have hsqD : decodeNatB (modNatB (mulNatB acc acc) m) =
          (decodeNatB acc * decodeNatB acc) % decodeNatB m := by
        rw [(hsq.2.2 hm0).1, (mulNatB_spec acc acc).2.1]
      have hnextC : isCanonNatB (modPowStepW a m acc bit) = true := by
        cases bit <;> simp [modPowStepW, hsq.1, (modNatB_spec _ m).1]
      have hnextLt : decodeNatB (modPowStepW a m acc bit) < decodeNatB m := by
        cases bit <;> simp [modPowStepW, (hsq.2.2 hm0).2, ((modNatB_spec _ m).2.2 hm0).2]
      have hnextD : decodeNatB (modPowStepW a m acc bit) =
          (decodeNatB acc ^ 2 * decodeNatB a ^ (if bit then 1 else 0)) % decodeNatB m := by
        cases bit
        · simp [modPowStepW, hsqD, sq]
        · dsimp only [modPowStepW]
          simp only [↓reduceIte, pow_one]
          rw [((modNatB_spec _ m).2.2 hm0).1, (mulNatB_spec _ a).2.1, hsqD,
            sq, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      obtain ⟨hc', hd'⟩ := ih (modPowStepW a m acc bit) hnextC hnextLt
      refine ⟨hc', ?_⟩
      rw [List.foldl_cons, hd', hnextD, List.reverse_cons, decodeNatB_append_singleton,
        List.length_reverse, List.length_cons]
      rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]
      congr 1; rw [mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add, pow_succ']
      cases bit <;> simp [Nat.add_comm]
  have h1 := modNatB_spec [true] m
  obtain ⟨hc, hd⟩ := hgen e.reverse (modNatB [true] m) h1.1 (h1.2.2 hm0).2
  have h1d : decodeNatB (modNatB [true] m) = 1 := by
    rw [(h1.2.2 hm0).1]; exact Nat.mod_eq_of_lt hm
  simp only [h1d, one_pow, one_mul, List.reverse_reverse] at hc hd
  exact ⟨hc, hd⟩

private theorem core_modPowNatB_of {fa fe fm : Word → Word}
    (ha : CorePolyTimeFn fa) (he : CorePolyTimeFn fe) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun w => modPowNatB (fa w) (fe w) (fm w)) := by
  obtain ⟨Cm, Dm, _, hCm⟩ := core_out_bound hm
  have hbit := core_headBool_of core_fst; have hacc := core_fst_of core_snd
  have hw := core_snd_of core_snd
  have hsq := core_modNatB_of (core_mulNatB_of hacc hacc) (core_comp hm hw)
  have hstep : CorePolyTimeFn (fun p =>
      modPowStepW (fa (sndWord (sndWord p))) (fm (sndWord (sndWord p)))
        (fstWord (sndWord p)) ((fstWord p).headD false)) :=
    (core_ite hbit (core_modNatB_of (core_mulNatB_of hsq (core_comp ha hw)) (core_comp hm hw)) hsq).of_eq
      fun p => by dsimp only [modPowStepW]; cases (fstWord p).headD false <;> rfl
  exact core_loopBits_bounded (stepFn := fun bit acc w => modPowStepW (fa w) (fm w) acc bit)
    (core_revW_of he) (core_modNatB_of (core_const [true]) hm) hstep
    (fun w acc => acc.length ≤ (fm w).length) Cm Dm
    (fun w => (modNatB_spec [true] (fm w)).2.1)
    (fun w bit acc hlen => ⟨le_trans hlen (hCm w), by
      cases bit <;> simp [modPowStepW, (modNatB_spec _ (fm w)).2.1]⟩)

/-- Membership test `target ∈ xs` on `encodePairList xs` computable in `CorePolyTimeFn`. -/
def memPairListW (target lst : Word) : Bool :=
  (sndWord (lst.foldl
    (fun acc _ =>
      let rem := fstWord acc; let found := sndWord acc
      if rem.isEmpty then acc
      else pairWord (sndWord rem) (if fstWord rem == target then [true] else found))
    (pairWord lst []))).headD false

private theorem encodePairList_length_ge (ys : List Word) :
    ys.length ≤ (encodePairList ys).length := by
  induction ys with
  | nil => simp [encodePairList]
  | cons y ys ih => simp only [encodePairList, pairWord_length, List.length_cons]; omega

private theorem encodePairList_append_length (xs ys : List Word) :
    (encodePairList (xs ++ ys)).length = (encodePairList xs).length + (encodePairList ys).length := by
  induction xs with
  | nil => simp [encodePairList]
  | cons x xs ih => simp only [List.cons_append, encodePairList, pairWord_length, ih]; omega

private theorem memPairListW_spec (target : Word) (xs : List Word) :
    memPairListW target (encodePairList xs) = true ↔ target ∈ xs := by
  have hgen : ∀ (fuel : Word) (ys : List Word) (f : Word), ys.length ≤ fuel.length →
      (sndWord (fuel.foldl
        (fun acc _ =>
          let rem := fstWord acc; let found := sndWord acc
          if rem.isEmpty then acc
          else pairWord (sndWord rem) (if fstWord rem == target then [true] else found))
        (pairWord (encodePairList ys) f))).headD false = (f.headD false || decide (target ∈ ys)) := by
    intro fuel; induction fuel with
    | nil =>
      intro ys f hle; have : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hle)
      subst this; simp [encodePairList]
    | cons _ tl ih =>
      intro ys f hle; cases ys with
      | nil =>
        rw [List.foldl_cons]
        have hst : (let rem := fstWord (pairWord (encodePairList []) f)
            let found := sndWord (pairWord (encodePairList []) f)
            if rem.isEmpty then pairWord (encodePairList []) f
            else pairWord (sndWord rem) (if fstWord rem == target then [true] else found)) =
            pairWord (encodePairList []) f := by
          simp only [fstWord_pairWord, encodePairList, List.isEmpty_nil, ↓reduceIte]
        rw [hst]; exact ih [] f (Nat.zero_le _)
      | cons y ys =>
        have hne : (pairWord y (encodePairList ys)).isEmpty = false := by
          cases h : pairWord y (encodePairList ys) with
          | nil => have := pairWord_length y (encodePairList ys); rw [h] at this; simp at this
          | cons _ _ => rfl
        rw [List.foldl_cons]
        have hst : (let rem := fstWord (pairWord (encodePairList (y :: ys)) f)
            let found := sndWord (pairWord (encodePairList (y :: ys)) f)
            if rem.isEmpty then pairWord (encodePairList (y :: ys)) f
            else pairWord (sndWord rem) (if fstWord rem == target then [true] else found)) =
            pairWord (encodePairList ys) (if y == target then [true] else f) := by
          simp only [encodePairList, fstWord_pairWord, sndWord_pairWord, hne,
            Bool.false_eq_true, ↓reduceIte]
        rw [hst, ih ys _ (by simpa using hle)]
        by_cases hty : y = target
        · subst hty; simp
        · simp [hty, Ne.symm hty]
  dsimp only [memPairListW]
  rw [hgen (encodePairList xs) xs [] (encodePairList_length_ge xs)]
  simp

private theorem core_memPairListW_of {ft fl : Word → Word}
    (ht : CorePolyTimeFn ft) (hl : CorePolyTimeFn fl) :
    CorePolyTimeFn (fun w => [memPairListW (ft w) (fl w)]) := by
  obtain ⟨Cl, Dl, _, hCl⟩ := core_out_bound hl
  let stepM : Bool → Word → Word → Word := fun _ acc w =>
    let rem := fstWord acc; let found := sndWord acc
    if rem.isEmpty then acc
    else pairWord (sndWord rem) (if fstWord rem == ft w then [true] else found)
  have hacc := core_fst_of core_snd; have hrem := core_fst_of hacc; have hfnd := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      stepM ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_snd_of hrem)
        (core_iteBool (core_eq (core_fst_of hrem) (core_comp ht (core_snd_of core_snd)))
          (core_const [true]) hfnd))).of_eq fun _ => rfl
  have hloop := core_loopBits_bounded (stepFn := stepM) hl (core_pair hl (core_const [])) hstep
    (fun w acc => ∃ rem f, acc = pairWord rem f ∧ rem.length ≤ (fl w).length ∧ f.length ≤ 1)
    (2 * Cl + 2) Dl (fun w => ⟨fl w, [], rfl, le_rfl, Nat.zero_le _⟩)
    (fun w _ acc ⟨rem, f, hEq, hrl, hfl⟩ => by
      subst hEq; have h1 : 1 ≤ (w.length + 1) ^ Dl := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hflw := hCl w; refine ⟨by rw [pairWord_length]; nlinarith, ?_⟩
      cases rem with
      | nil => exact ⟨[], f, by simp [stepM], hrl, hfl⟩
      | cons b bs =>
        refine ⟨sndWord (b :: bs), if fstWord (b :: bs) == ft w then [true] else f, by simp [stepM],
          le_trans (sndWord_length_le _) hrl, ?_⟩
        split_ifs <;> simp [hfl])
  exact core_headBool_of (core_snd_of hloop)

/-- Single-pass Pratt certificate stream transition (`0=TWO`, `1=BEGIN`, `2=FACTOR`, `3=END`). -/
def verifyPrattStreamStepW (acc : Word) : Word :=
  let rem := fstWord acc; let r1 := sndWord acc
  let seen := fstWord r1; let r2 := sndWord r1
  let curP := fstWord r2; let r3 := sndWord r2
  let curA := fstWord r3; let r4 := sndWord r3
  let prod := fstWord r4; let r5 := sndWord r4
  let lastP := fstWord r5; let okF := sndWord r5
  if rem.isEmpty then acc
  else
    let e := fstWord rem; let rest := sndWord rem
    let failAcc := pairWord rest (pairWord [] (pairWord [] (pairWord []
      (pairWord [true] (pairWord [] [])))))
    if !((okF == [true]) && (pairWord e rest == rem)) then failAcc
    else if e == pairWord [] (encodeNatB 2) then
      pairWord rest (pairWord (pairWord (encodeNatB 2) seen)
        (pairWord curP (pairWord curA (pairWord prod (pairWord (encodeNatB 2) [true])))))
    else if fstWord e == [true] then
      let body := sndWord e; let piW := fstWord body; let aiW := sndWord body
      if (pairWord [true] (pairWord piW aiW) == e) && isCanonNatB piW && isCanonNatB aiW &&
          ltNatB (encodeNatB 2) piW && ltNatB [] aiW && ltNatB aiW piW &&
          (modPowNatB aiW (subNatB piW [true]) piW == [true]) then
        pairWord rest (pairWord seen (pairWord piW (pairWord aiW
          (pairWord [true] (pairWord lastP [true])))))
      else failAcc
    else if fstWord e == [false] then
      let body := sndWord e; let qW := fstWord body; let quotW := sndWord body
      let prodNext := mulNatB prod qW
      if (pairWord [false] (pairWord qW quotW) == e) && ltNatB (encodeNatB 2) curP &&
          isCanonNatB qW && isCanonNatB quotW && ltNatB [true] qW && memPairListW qW seen &&
          (mulNatB qW quotW == subNatB curP [true]) &&
          !(modPowNatB curA quotW curP == [true]) && ltNatB prodNext curP then
        pairWord rest (pairWord seen (pairWord curP (pairWord curA
          (pairWord prodNext (pairWord lastP [true])))))
      else failAcc
    else if (e == pairWord [true, true] curP) && ltNatB (encodeNatB 2) curP &&
        (prod == subNatB curP [true]) then
      pairWord rest (pairWord (pairWord curP seen) (pairWord [] (pairWord []
        (pairWord [true] (pairWord curP [true])))))
    else failAcc

/-- Compiled single-pass binary Pratt primality stream verifier (`CorePolyTimeFn`). -/
def verifyPrattStreamW (pW certW : Word) : Bool :=
  let init := pairWord certW (pairWord [] (pairWord [] (pairWord []
    (pairWord [true] (pairWord [] [true])))))
  let res := certW.foldl (fun acc _ => verifyPrattStreamStepW acc) init
  let r5 := sndWord (sndWord (sndWord (sndWord (sndWord res))))
  isCanonNatB pW && ltNatB [true] pW && (fstWord res).isEmpty &&
    (sndWord r5 == [true]) && (fstWord r5 == pW)

private theorem core_verifyPrattStreamW :
    CorePolyTimeFn (fun pkt => [verifyPrattStreamW (fstWord pkt) (sndWord pkt)]) := by
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc; have hr1 := core_snd_of hacc
  have hseen := core_fst_of hr1; have hr2 := core_snd_of hr1
  have hcurP := core_fst_of hr2; have hr3 := core_snd_of hr2
  have hcurA := core_fst_of hr3; have hr4 := core_snd_of hr3
  have hprod := core_fst_of hr4; have hr5 := core_snd_of hr4
  have hlastP := core_fst_of hr5; have hokF := core_snd_of hr5
  have he := core_fst_of hrem; have hrest := core_snd_of hrem
  have hfail := core_pair hrest (core_pair (core_const []) (core_pair (core_const [])
    (core_pair (core_const []) (core_pair (core_const [true]) (core_pair (core_const []) (core_const []))))))
  have hokHdr := core_andW (core_eq hokF (core_const [true])) (core_eq (core_pair he hrest) hrem)
  have hIsTwo := core_eq he (core_const (pairWord [] (encodeNatB 2)))
  have hTwoOut := core_pair hrest (core_pair (core_pair (core_const (encodeNatB 2)) hseen)
    (core_pair hcurP (core_pair hcurA (core_pair hprod
      (core_pair (core_const (encodeNatB 2)) (core_const [true]))))))
  have hBody := core_snd_of he; have hB1 := core_fst_of hBody; have hB2 := core_snd_of hBody
  have hBegCond := core_andW (core_andW (core_andW (core_andW (core_andW (core_andW
    (core_eq (core_pair (core_const [true]) (core_pair hB1 hB2)) he) (core_isCanonNatB_of hB1))
    (core_isCanonNatB_of hB2)) (core_ltNatB_of (core_const (encodeNatB 2)) hB1))
    (core_ltNatB_of (core_const []) hB2)) (core_ltNatB_of hB2 hB1))
    (core_eq (core_modPowNatB_of hB2 (core_subNatB_of hB1 (core_const [true])) hB1) (core_const [true]))
  have hBegOut := core_pair hrest (core_pair hseen (core_pair hB1 (core_pair hB2
    (core_pair (core_const [true]) (core_pair hlastP (core_const [true]))))))
  have hProdN := core_mulNatB_of hprod hB1
  have hFacCond := core_andW (core_andW (core_andW (core_andW (core_andW (core_andW (core_andW (core_andW
    (core_eq (core_pair (core_const [false]) (core_pair hB1 hB2)) he)
    (core_ltNatB_of (core_const (encodeNatB 2)) hcurP)) (core_isCanonNatB_of hB1))
    (core_isCanonNatB_of hB2)) (core_ltNatB_of (core_const [true]) hB1))
    (core_memPairListW_of hB1 hseen))
    (core_eq (core_mulNatB_of hB1 hB2) (core_subNatB_of hcurP (core_const [true]))))
    (core_notW (core_eq (core_modPowNatB_of hcurA hB2 hcurP) (core_const [true]))))
    (core_ltNatB_of hProdN hcurP)
  have hFacOut := core_pair hrest (core_pair hseen (core_pair hcurP (core_pair hcurA
    (core_pair hProdN (core_pair hlastP (core_const [true]))))))
  have hEndCond := core_andW (core_andW (core_eq he (core_pair (core_const [true, true]) hcurP))
    (core_ltNatB_of (core_const (encodeNatB 2)) hcurP))
    (core_eq hprod (core_subNatB_of hcurP (core_const [true])))
  have hEndOut := core_pair hrest (core_pair (core_pair hcurP hseen) (core_pair (core_const [])
    (core_pair (core_const []) (core_pair (core_const [true]) (core_pair hcurP (core_const [true]))))))
  have hstep : CorePolyTimeFn (fun p => verifyPrattStreamStepW (fstWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_iteBool (core_notW hokHdr) hfail
        (core_iteBool hIsTwo hTwoOut
          (core_iteBool (core_eq (core_fst_of he) (core_const [true]))
            (core_iteBool hBegCond hBegOut hfail)
            (core_iteBool (core_eq (core_fst_of he) (core_const [false]))
              (core_iteBool hFacCond hFacOut hfail)
              (core_iteBool hEndCond hEndOut hfail)))))).of_eq fun _ => rfl
  have hInit := core_pair core_snd (core_pair (core_const []) (core_pair (core_const [])
    (core_pair (core_const []) (core_pair (core_const [true]) (core_pair (core_const []) (core_const [true]))))))
  have hloop := core_loopBits_bounded (stepFn := fun _ acc _ => verifyPrattStreamStepW acc)
    core_snd hInit hstep
    (fun w acc => ∃ rem s cP cA pr lP ok,
      acc = pairWord rem (pairWord s (pairWord cP (pairWord cA (pairWord pr (pairWord lP ok))))) ∧
      rem.length + s.length ≤ (sndWord w).length ∧ cP.length ≤ (sndWord w).length ∧
      cA.length ≤ (sndWord w).length ∧ pr.length ≤ (sndWord w).length + 1 ∧
      lP.length ≤ (sndWord w).length ∧ ok.length ≤ 1)
    32 1 (fun w => ⟨sndWord w, [], [], [], [true], [], [true], rfl, by simp,
      Nat.zero_le _, Nat.zero_le _, by simp, Nat.zero_le _, by simp⟩)
    (fun w _ acc ⟨rem, s, cP, cA, pr, lP, ok, hEq, hSum, hcP, hcA, hpr, hlP, hokl⟩ => by
      subst hEq; have hsw := sndWord_length_le w
      refine ⟨by simp only [pairWord_length, pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], s, cP, cA, pr, lP, ok, by simp [verifyPrattStreamStepW],
          hSum, hcP, hcA, hpr, hlP, hokl⟩
      | cons b bs =>
        dsimp only [verifyPrattStreamStepW]
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
        have hrestLe : (sndWord (b :: bs)).length ≤ (b :: bs).length := sndWord_length_le _
        split_ifs with h1 h2 h3 h4 h5 h6 h7
        · exact ⟨_, _, _, _, _, _, _, rfl, by simp; omega, by simp, by simp, by simp, by simp, by simp⟩
        · simp only [Bool.not_eq_true', Bool.and_eq_false_iff] at h1
          have hpair : pairWord (fstWord (b :: bs)) (sndWord (b :: bs)) = b :: bs := by
            have := Bool.eq_true_of_not_eq_false (fun h => h1 (Or.inr h)); exact beq_iff_eq.mp this
          have h1l := congrArg List.length hpair
          have h2l := congrArg List.length (beq_iff_eq.mp h2)
          have h2len : (encodeNatB 2).length = 2 := by rw [encodeNatB_two]; rfl
          simp only [pairWord_length, h2len, List.length_cons, List.length_nil] at h1l h2l hSum
          exact ⟨_, _, _, _, _, _, _, rfl, by simp only [pairWord_length, h2len]; omega,
            hcP, hcA, hpr, by rw [h2len]; omega, by simp⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at h4
          have hpair : pairWord (fstWord (b :: bs)) (sndWord (b :: bs)) = b :: bs := by
            simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h1
            by_contra hne; exact h1 (Or.inr hne)
          have h1l := congrArg List.length hpair; have h4l := congrArg List.length h4.1.1.1.1.1.1
          simp only [pairWord_length] at h1l h4l
          exact ⟨_, _, _, _, _, _, _, rfl, by omega, by omega, by omega, by simp, hlP, by simp⟩
        · exact ⟨_, _, _, _, _, _, _, rfl, by simp; omega, by simp, by simp, by simp, by simp, by simp⟩
        · simp only [Bool.and_eq_true, ltNatB_iff] at h6
          have hprN := isCanonNatB_length_le_of_lt (mulNatB_spec pr _).1
            (lt_trans h6.2 (decodeNatB_lt_two_pow cP))
          exact ⟨_, _, _, _, _, _, _, rfl, by omega, hcP, hcA, by omega, hlP, by simp⟩
        · exact ⟨_, _, _, _, _, _, _, rfl, by simp; omega, by simp, by simp, by simp, by simp, by simp⟩
        · simp only [Bool.and_eq_true, beq_iff_eq] at h7
          have hpair : pairWord (fstWord (b :: bs)) (sndWord (b :: bs)) = b :: bs := by
            simp only [Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne] at h1
            by_contra hne; exact h1 (Or.inr hne)
          have h1l := congrArg List.length hpair; have h7l := congrArg List.length h7.1.1
          simp only [pairWord_length, List.length_cons, List.length_nil] at h1l h7l hSum
          exact ⟨_, _, _, _, _, _, _, rfl, by simp only [pairWord_length]; omega,
            by simp, by simp, by simp, hcP, by simp⟩
        · exact ⟨_, _, _, _, _, _, _, rfl, by simp; omega, by simp, by simp, by simp, by simp, by simp⟩)
  have hr5 := core_snd_of (core_snd_of (core_snd_of (core_snd_of (core_snd_of hloop))))
  exact (core_andW (core_andW (core_andW (core_andW (core_isCanonNatB_of core_fst)
    (core_ltNatB_of (core_const [true]) core_fst)) (core_isNil_of (core_fst_of hloop)))
    (core_eq (core_snd_of hr5) (core_const [true])))
    (core_eq (core_fst_of hr5) core_fst)).of_eq fun _ => rfl

/-- Exact soundness of the compiled binary Pratt stream verifier: every accepted stream certifies
`Nat.Prime (decodeNatB pW)` via `PNP.Pratt75.pratt75_lucas_sound_of_factorList`. -/
theorem verifyPrattStreamW_sound (pW certW : Word) (hv : verifyPrattStreamW pW certW = true) :
    Nat.Prime (decodeNatB pW) := by
  have hStay : ∀ (xs r s cP cA pr lP : Word),
      sndWord (sndWord (sndWord (sndWord (sndWord (sndWord
        (xs.foldl (fun acc _ => verifyPrattStreamStepW acc)
          (pairWord r (pairWord s (pairWord cP (pairWord cA (pairWord pr (pairWord lP [])))))))))))) = [] := by
    intro xs; induction xs with
    | nil => intro _ _ _ _ _ _; simp
    | cons _ tl ih =>
      intro r s cP cA pr lP; rw [List.foldl_cons]
      cases r with
      | nil =>
        have hst : verifyPrattStreamStepW
            (pairWord [] (pairWord s (pairWord cP (pairWord cA (pairWord pr (pairWord lP [])))))) =
            pairWord [] (pairWord s (pairWord cP (pairWord cA (pairWord pr (pairWord lP []))))) := by
          simp [verifyPrattStreamStepW]
        rw [hst]; exact ih [] s cP cA pr lP
      | cons b bs =>
        have hst : verifyPrattStreamStepW
            (pairWord (b :: bs)
              (pairWord s (pairWord cP (pairWord cA (pairWord pr (pairWord lP [])))))) =
            pairWord (sndWord (b :: bs))
              (pairWord [] (pairWord [] (pairWord [] (pairWord [true] (pairWord [] []))))) := by
          simp only [verifyPrattStreamStepW, fstWord_pairWord, sndWord_pairWord,
            List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
          have hf : (([] : Word) == [true]) = false := rfl; simp [hf]
        rw [hst]; exact ih _ [] [] [] [true] []
  have hstep : ∀ (fuel rem cP cA pr lP okF : Word) (seen : List Word),
      (∀ w ∈ seen, Nat.Prime (decodeNatB w)) →
      (lP ≠ [] → Nat.Prime (decodeNatB lP)) →
      (2 < decodeNatB cP →
        1 ≤ decodeNatB cA ∧ decodeNatB cA < decodeNatB cP ∧
        (decodeNatB cA ^ (decodeNatB cP - 1) ≡ 1 [MOD decodeNatB cP]) ∧
        ∃ fs : List (ℕ × ℕ), PNP.Pratt75.factorProd fs = decodeNatB pr ∧
          (∀ qe ∈ fs, Nat.Prime qe.1) ∧
          (∀ qe ∈ fs, ¬ (decodeNatB cA ^ ((decodeNatB cP - 1) / qe.1) ≡ 1 [MOD decodeNatB cP]))) →
      let res := fuel.foldl (fun acc _ => verifyPrattStreamStepW acc)
        (pairWord rem (pairWord (encodePairList seen)
          (pairWord cP (pairWord cA (pairWord pr (pairWord lP okF))))))
      let r5 := sndWord (sndWord (sndWord (sndWord (sndWord res))))
      sndWord r5 = [true] → fstWord r5 ≠ [] → Nat.Prime (decodeNatB (fstWord r5)) := by
    intro fuel; induction fuel with
    | nil =>
      intro rem cP cA pr lP okF seen _ hlp _
      dsimp only; intro _ hne
      simp only [List.foldl_nil, fstWord_pairWord, sndWord_pairWord] at hne ⊢
      exact hlp hne
    | cons _ tl ih =>
      intro rem cP cA pr lP okF seen hSeen hlp hCur
      dsimp only; intro hOk hne
      rw [List.foldl_cons] at hOk hne ⊢
      cases rem with
      | nil =>
        have hst : verifyPrattStreamStepW
            (pairWord [] (pairWord (encodePairList seen)
              (pairWord cP (pairWord cA (pairWord pr (pairWord lP okF)))))) =
            pairWord [] (pairWord (encodePairList seen)
              (pairWord cP (pairWord cA (pairWord pr (pairWord lP okF))))) := by
          simp [verifyPrattStreamStepW]
        rw [hst] at hOk hne ⊢
        exact ih [] cP cA pr lP okF seen hSeen hlp hCur hOk hne
      | cons b bs =>
        generalize hacc1 : verifyPrattStreamStepW
            (pairWord (b :: bs) (pairWord (encodePairList seen)
              (pairWord cP (pairWord cA (pairWord pr (pairWord lP okF)))))) = acc1 at hOk hne ⊢
        dsimp only [verifyPrattStreamStepW] at hacc1
        simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte] at hacc1
        split_ifs at hacc1 with h1 h2 h3 h4 h5 h6 h7 <;> subst hacc1
        · rw [hStay] at hOk; cases hOk
        · exact ih _ cP cA pr (encodeNatB 2) [true] (encodeNatB 2 :: seen)
            (fun w hw => (List.mem_cons.mp hw).elim
              (fun h => by rw [h, decodeNatB_encodeNatB]; exact Nat.prime_two) (hSeen w))
            (fun _ => by rw [decodeNatB_encodeNatB]; exact Nat.prime_two) hCur hOk hne
        · simp only [Bool.and_eq_true, ltNatB_iff, beq_iff_eq, decodeNatB_encodeNatB] at h4
          refine ih _ _ _ [true] lP [true] seen hSeen hlp (fun hp2 => ?_) hOk hne
          have hpm1 := subNatB_spec (show decodeNatB [true] ≤ decodeNatB (fstWord (sndWord (fstWord (b :: bs)))) by
            change 1 ≤ _; omega)
          have hmp := modPowNatB_spec (sndWord (sndWord (fstWord (b :: bs))))
            (subNatB (fstWord (sndWord (fstWord (b :: bs)))) [true])
            (fstWord (sndWord (fstWord (b :: bs)))) (by omega)
          have hFerm : decodeNatB (sndWord (sndWord (fstWord (b :: bs)))) ^
              (decodeNatB (fstWord (sndWord (fstWord (b :: bs)))) - 1) ≡
              1 [MOD decodeNatB (fstWord (sndWord (fstWord (b :: bs))))] := by
            rw [Nat.ModEq, Nat.mod_eq_of_lt
              (show 1 < decodeNatB (fstWord (sndWord (fstWord (b :: bs)))) by omega)]
            have h1 := hmp.2; rw [h4.2, hpm1.2.1] at h1
            change 1 = _ ^ (_ - 1) % _ at h1; exact h1.symm
          have ha0 : 0 < decodeNatB (sndWord (sndWord (fstWord (b :: bs)))) := by
            have := h4.1.1.2; simpa [PNP.CuttingPlanesWordArith.decodeNatB_nil] using this
          exact ⟨by omega, h4.1.2, hFerm, [], by rfl, by simp, by simp⟩
        · rw [hStay] at hOk; cases hOk
        · simp only [Bool.and_eq_true, ltNatB_iff, beq_iff_eq, Bool.not_eq_true',
            memPairListW_spec] at h6
          refine ih _ cP cA (mulNatB pr (fstWord (sndWord (fstWord (b :: bs))))) lP [true] seen
            hSeen hlp (fun hp2 => ?_) hOk hne
          obtain ⟨ha1, hal, hFerm, fs, hprEq, hfsP, hfsO⟩ := hCur hp2
          set qW := fstWord (sndWord (fstWord (b :: bs)))
          set quotW := sndWord (sndWord (fstWord (b :: bs)))
          have hqP := hSeen qW h6.1.1.1.2
          have hpm1 := subNatB_spec (show decodeNatB [true] ≤ decodeNatB cP by change 1 ≤ _; omega)
          have hmulD : decodeNatB qW * decodeNatB quotW = decodeNatB cP - 1 := by
            rw [← (mulNatB_spec qW quotW).2.1, h6.1.1.2, hpm1.2.1]; rfl
          have hqEq : decodeNatB quotW = (decodeNatB cP - 1) / decodeNatB qW := by
            rw [← hmulD, Nat.mul_div_cancel_left _ hqP.pos]
          have hordQ : ¬ (decodeNatB cA ^ ((decodeNatB cP - 1) / decodeNatB qW) ≡ 1 [MOD decodeNatB cP]) := by
            intro hmod; have hmp := modPowNatB_spec cA quotW cP (by omega)
            have h1d : decodeNatB (modPowNatB cA quotW cP) = decodeNatB [true] := by
              rw [hmp.2, hqEq]; change _ % _ = 1; rw [Nat.ModEq] at hmod
              rw [hmod, Nat.mod_eq_of_lt (by omega)]
            have heq := eq_of_isCanonNatB_decode_eq hmp.1 rfl h1d
            exact Bool.eq_false_iff.mp h6.1.2 (beq_iff_eq.mpr heq)
          refine ⟨ha1, hal, hFerm, (decodeNatB qW, 1) :: fs, ?_, ?_, ?_⟩
          · simp only [PNP.Pratt75.factorProd, pow_one, (mulNatB_spec pr qW).2.1, hprEq]; ring
          · intro qe hqe; rcases List.mem_cons.mp hqe with rfl | hm; exact hqP; exact hfsP qe hm
          · intro qe hqe; rcases List.mem_cons.mp hqe with rfl | hm; exact hordQ; exact hfsO qe hm
        · rw [hStay] at hOk; cases hOk
        · simp only [Bool.and_eq_true, ltNatB_iff, beq_iff_eq, decodeNatB_encodeNatB] at h7
          obtain ⟨ha1, hal, hFerm, fs, hprEq, hfsP, hfsO⟩ := hCur h7.1.2
          have hpm1 := subNatB_spec (show decodeNatB [true] ≤ decodeNatB cP by change 1 ≤ _; omega)
          have hfsProd : PNP.Pratt75.factorProd fs = decodeNatB cP - 1 := by
            rw [hprEq, h7.2, hpm1.2.1]; rfl
          have hcPPrime : Nat.Prime (decodeNatB cP) :=
            PNP.Pratt75.pratt75_lucas_sound_of_factorList (by omega) ha1 hal hfsProd hfsP hFerm hfsO
          exact ih _ [] [] [true] cP [true] (cP :: seen)
            (fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ hcPPrime) (hSeen w))
            (fun _ => hcPPrime) (fun h => by simp [decodeNatB] at h) hOk hne
        · rw [hStay] at hOk; cases hOk
  simp only [verifyPrattStreamW, Bool.and_eq_true, ltNatB_iff, beq_iff_eq] at hv
  have hpNe : pW ≠ [] := by intro h0; subst h0; simp [decodeNatB] at hv
  have hres := hstep certW certW [] [] [true] [] [true] [] (by simp) (fun h => absurd rfl h)
    (fun h => by simp [decodeNatB] at h)
  dsimp only [encodePairList] at hres
  have hpR := hres hv.1.2 (by rw [hv.2]; exact hpNe)
  rwa [hv.2] at hpR

/-- Expand `(sub, e)` factors into `e` repeated `FACTOR` opcodes `pairWord [false] (pairWord q quot)`. -/
def expandPrattStreamFactors (p : ℕ) : List (PNP.Pratt75.PrattCert × ℕ) → List Word
  | [] => []
  | (sub, e) :: rest =>
    List.replicate e (pairWord [false] (pairWord (encodeNatB sub.target)
      (encodeNatB ((p - 1) / sub.target)))) ++ expandPrattStreamFactors p rest

mutual
  /-- Post-order stream compilation of a `PrattCert` tree into opcodes for `verifyPrattStreamW`. -/
  def flattenPrattStream : PNP.Pratt75.PrattCert → List Word
    | .certTwo => [pairWord [] (encodeNatB 2)]
    | .certNode p a facs =>
      flattenPrattStreamFactors facs ++
        [pairWord [true] (pairWord (encodeNatB p) (encodeNatB a))] ++
        expandPrattStreamFactors p facs ++
        [pairWord [true, true] (encodeNatB p)]

  /-- Post-order stream compilation over `(PrattCert, exponent)` children. -/
  def flattenPrattStreamFactors : List (PNP.Pratt75.PrattCert × ℕ) → List Word
    | [] => []
    | (sub, _) :: rest => flattenPrattStream sub ++ flattenPrattStreamFactors rest
end

/-- Serialize a `PrattCert` into the flat binary stream witness consumed by `verifyPrattStreamW`. -/
def encodeFlatPrattStream (c : PNP.Pratt75.PrattCert) : Word := encodePairList (flattenPrattStream c)

private theorem verifyPrattStream_complete_and_len :
    ∀ (N : ℕ) (c : PNP.Pratt75.PrattCert),
      PNP.Pratt75.nodeCount c ≤ N → PNP.Pratt75.verifyPrattCert c = true →
      (∀ (tail seen : List Word) (lP : Word),
        ∃ seen', (∀ w ∈ seen, w ∈ seen') ∧ encodeNatB c.target ∈ seen' ∧
          (List.replicate (flattenPrattStream c).length true).foldl
            (fun acc _ => verifyPrattStreamStepW acc)
            (pairWord (encodePairList (flattenPrattStream c ++ tail))
              (pairWord (encodePairList seen) (pairWord [] (pairWord []
                (pairWord [true] (pairWord lP [true])))))) =
            pairWord (encodePairList tail)
              (pairWord (encodePairList seen') (pairWord [] (pairWord []
                (pairWord [true] (pairWord (encodeNatB c.target) [true])))))) ∧
      (∀ B : ℕ, c.target ≤ B →
        (encodePairList (flattenPrattStream c)).length ≤
          PNP.Pratt75.nodeCount c * (8 * (encodeNatB B).length + 20) +
            PNP.Pratt75.expSum c * (6 * (encodeNatB B).length + 9)) := by
  have hFoldTake : ∀ (xs ys : List Word) (init : Word),
      (List.replicate (xs ++ ys).length true).foldl (fun acc _ => verifyPrattStreamStepW acc) init =
      (List.replicate ys.length true).foldl (fun acc _ => verifyPrattStreamStepW acc)
        ((List.replicate xs.length true).foldl (fun acc _ => verifyPrattStreamStepW acc) init) := by
    intro xs ys init; rw [List.length_append, List.replicate_add, List.foldl_append]
  have hPairNeNil : ∀ x y : Word, (pairWord x y).isEmpty = false := by
    intro x y; cases h : pairWord x y with
    | nil => have := pairWord_length x y; rw [h] at this; simp at this
    | cons _ _ => rfl
  intro N; induction N with
  | zero =>
    intro c hc; cases c <;> simp [PNP.Pratt75.nodeCount] at hc
  | succ N ih =>
    intro c hc hv
    cases c with
    | certTwo =>
      refine ⟨fun tail seen lP => ⟨encodeNatB 2 :: seen, fun _ h => List.mem_cons_of_mem _ h,
        List.mem_cons_self, ?_⟩, fun B hB => ?_⟩
      · simp only [flattenPrattStream, PNP.Pratt75.PrattCert.target, List.length_singleton,
          List.replicate_one, List.foldl_cons, List.foldl_nil, List.singleton_append,
          encodePairList, verifyPrattStreamStepW, fstWord_pairWord, sndWord_pairWord,
          hPairNeNil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true, Bool.not_true]
      · have h2len : (encodeNatB 2).length = 2 := by rw [encodeNatB_two]; rfl
        simp only [flattenPrattStream, encodePairList, pairWord_length, h2len,
          List.length_nil, PNP.Pratt75.nodeCount, PNP.Pratt75.expSum]; omega
    | certNode p a facs =>
      simp only [PNP.Pratt75.verifyPrattCert, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hv
      rcases hv with ⟨⟨⟨⟨⟨hp2, ha1⟩, hap⟩, hprod⟩, hferm⟩, hvf⟩
      have hNodeSum : PNP.Pratt75.nodeCountFactors facs ≤ N := by
        simp only [PNP.Pratt75.nodeCount] at hc; omega
      have hSubAll : ∀ (fs : List (PNP.Pratt75.PrattCert × ℕ)),
          PNP.Pratt75.nodeCountFactors fs ≤ N →
          PNP.Pratt75.verifyPrattFactors p a fs = true →
          (∀ (tail seen : List Word) (lP : Word),
            ∃ seen' lP', (∀ w ∈ seen, w ∈ seen') ∧ (∀ x ∈ fs, encodeNatB x.1.target ∈ seen') ∧
              (List.replicate (flattenPrattStreamFactors fs).length true).foldl
                (fun acc _ => verifyPrattStreamStepW acc)
                (pairWord (encodePairList (flattenPrattStreamFactors fs ++ tail))
                  (pairWord (encodePairList seen) (pairWord [] (pairWord []
                    (pairWord [true] (pairWord lP [true])))))) =
                pairWord (encodePairList tail)
                  (pairWord (encodePairList seen') (pairWord [] (pairWord []
                    (pairWord [true] (pairWord lP' [true])))))) ∧
          (∀ B : ℕ, (∀ x ∈ fs, x.1.target ≤ B) →
            (encodePairList (flattenPrattStreamFactors fs)).length +
              (fs.foldl (fun acc x => acc + x.2) 0) * (6 * (encodeNatB B).length + 9) ≤
              PNP.Pratt75.nodeCountFactors fs * (8 * (encodeNatB B).length + 20) +
                PNP.Pratt75.expSumFactors fs * (6 * (encodeNatB B).length + 9)) := by
        have hFoldAdd : ∀ (l : List (PNP.Pratt75.PrattCert × ℕ)) (k : ℕ),
            l.foldl (fun acc x => acc + x.2) k = k + l.foldl (fun acc x => acc + x.2) 0 := by
          intro l; induction l with
          | nil => intro k; simp
          | cons y ys ihy =>
            intro k; rw [List.foldl_cons, List.foldl_cons, ihy (k + y.2), ihy (0 + y.2)]; omega
        intro fs; induction fs with
        | nil =>
          intro _ _; refine ⟨fun tail seen lP => ⟨seen, lP, fun _ h => h, by simp, by simp [flattenPrattStreamFactors]⟩,
            fun _ _ => by simp [flattenPrattStreamFactors, encodePairList]⟩
        | cons hd tl ihtl =>
          intro hnf hvfs; rcases hd with ⟨sub, e⟩
          simp only [PNP.Pratt75.nodeCountFactors] at hnf
          simp only [PNP.Pratt75.verifyPrattFactors, Bool.and_eq_true, decide_eq_true_eq,
            bne_iff_ne, ne_eq] at hvfs
          obtain ⟨hSubRun, hSubLen⟩ := ih sub (by omega) hvfs.1.2
          obtain ⟨hTlRun, hTlLen⟩ := ihtl (by omega) hvfs.2
          refine ⟨fun tail seen lP => ?_, fun B hB => ?_⟩
          · obtain ⟨s1, hs1, hsubIn, hrun1⟩ := hSubRun (flattenPrattStreamFactors tl ++ tail) seen lP
            obtain ⟨s2, lP2, hs2, htlIn, hrun2⟩ := hTlRun tail s1 (encodeNatB sub.target)
            refine ⟨s2, lP2, fun w hw => hs2 w (hs1 w hw), fun x hx => ?_, ?_⟩
            · rcases List.mem_cons.mp hx with rfl | ht; exact hs2 _ hsubIn; exact htlIn x ht
            · simp only [flattenPrattStreamFactors, List.append_assoc]
              rw [hFoldTake, hrun1, hrun2]
          · simp only [flattenPrattStreamFactors, encodePairList_append_length, List.foldl_cons,
              zero_add, PNP.Pratt75.nodeCountFactors, PNP.Pratt75.expSumFactors]
            rw [hFoldAdd tl e]
            have h1 := hSubLen B (hB (sub, e) (by simp))
            have h2 := hTlLen B (fun x hx => hB x (by simp [hx]))
            nlinarith
      obtain ⟨hFacsRun, hFacsLen⟩ := hSubAll facs hNodeSum hvf
      have hpm1 : subNatB (encodeNatB p) [true] = encodeNatB (p - 1) := by
        have hs := subNatB_spec (a := encodeNatB p) (b := [true])
          (by rw [decodeNatB_encodeNatB]; change 1 ≤ p; omega)
        exact eq_of_isCanonNatB_decode_eq hs.1 (isCanonNatB_encodeNatB _)
          (by rw [hs.2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB]; rfl)
      constructor
      · intro tail seen lP
        obtain ⟨s1, lP1, hs1, hInS1, hRun1⟩ := hFacsRun
          ([pairWord [true] (pairWord (encodeNatB p) (encodeNatB a))] ++
            (expandPrattStreamFactors p facs ++ ([pairWord [true, true] (encodeNatB p)] ++ tail))) seen lP
        have hFermW : modPowNatB (encodeNatB a) (subNatB (encodeNatB p) [true]) (encodeNatB p) = [true] := by
          rw [hpm1]
          have hmp := modPowNatB_spec (encodeNatB a) (encodeNatB (p - 1)) (encodeNatB p)
            (by rw [decodeNatB_encodeNatB]; omega)
          refine eq_of_isCanonNatB_decode_eq hmp.1 rfl ?_
          rw [hmp.2, decodeNatB_encodeNatB, decodeNatB_encodeNatB, decodeNatB_encodeNatB,
            ← PNP.Pratt75.modPowMod_eq, hferm]; rfl
        have hBegRun : ∀ t2 : List Word,
            (List.replicate 1 true).foldl (fun acc _ => verifyPrattStreamStepW acc)
              (pairWord (encodePairList (pairWord [true] (pairWord (encodeNatB p) (encodeNatB a)) :: t2))
                (pairWord (encodePairList s1) (pairWord [] (pairWord []
                  (pairWord [true] (pairWord lP1 [true])))))) =
              pairWord (encodePairList t2) (pairWord (encodePairList s1)
                (pairWord (encodeNatB p) (pairWord (encodeNatB a)
                  (pairWord [true] (pairWord lP1 [true]))))) := fun t2 => by
          have hlt2 : ltNatB (encodeNatB 2) (encodeNatB p) = true :=
            (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact hp2)
          have hlt0 : ltNatB [] (encodeNatB a) = true :=
            (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB]; change 0 < a; omega)
          have hltap : ltNatB (encodeNatB a) (encodeNatB p) = true :=
            (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact hap)
          have hneTwo : (pairWord [true] (pairWord (encodeNatB p) (encodeNatB a)) ==
              pairWord [] (encodeNatB 2)) = false := by
            apply Bool.eq_false_iff.mpr; intro h
            have := congrArg fstWord (beq_iff_eq.mp h); simp at this
          simp only [List.replicate_one, List.foldl_cons, List.foldl_nil, encodePairList,
            verifyPrattStreamStepW, fstWord_pairWord, sndWord_pairWord, hPairNeNil,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true, Bool.not_true,
            hneTwo, isCanonNatB_encodeNatB, hlt2, hlt0, hltap, hFermW]
        have hFacRun : ∀ (fs : List (PNP.Pratt75.PrattCert × ℕ)) (t2 : List Word) (accN : ℕ),
            PNP.Pratt75.verifyPrattFactors p a fs = true →
            (∀ x ∈ fs, encodeNatB x.1.target ∈ s1) →
            accN * PNP.Pratt75.certFactorProd fs = p - 1 →
            (List.replicate (expandPrattStreamFactors p fs).length true).foldl
              (fun acc _ => verifyPrattStreamStepW acc)
              (pairWord (encodePairList (expandPrattStreamFactors p fs ++ t2))
                (pairWord (encodePairList s1) (pairWord (encodeNatB p) (pairWord (encodeNatB a)
                  (pairWord (encodeNatB accN) (pairWord lP1 [true])))))) =
              pairWord (encodePairList t2) (pairWord (encodePairList s1)
                (pairWord (encodeNatB p) (pairWord (encodeNatB a)
                  (pairWord (encodeNatB (p - 1)) (pairWord lP1 [true]))))) := by
          intro fs; induction fs with
          | nil =>
            intro t2 accN _ _ heq
            simp only [PNP.Pratt75.certFactorProd, mul_one] at heq
            simp [expandPrattStreamFactors, heq]
          | cons hd tl ihtl =>
            intro t2 accN hvfs hIn heq; rcases hd with ⟨sub, e⟩
            simp only [PNP.Pratt75.verifyPrattFactors, Bool.and_eq_true, decide_eq_true_eq,
              bne_iff_ne, ne_eq] at hvfs
            have hqP := PNP.Pratt75.verifyPrattCert_sound sub hvfs.1.2
            have hdvd : sub.target ∣ p - 1 := by
              rw [← heq]; simp only [PNP.Pratt75.certFactorProd]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _) _
            have hmulQ : mulNatB (encodeNatB sub.target) (encodeNatB ((p - 1) / sub.target)) =
                subNatB (encodeNatB p) [true] := by
              rw [hpm1]; exact eq_of_isCanonNatB_decode_eq (mulNatB_spec _ _).1 (isCanonNatB_encodeNatB _)
                (by rw [(mulNatB_spec _ _).2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB,
                  decodeNatB_encodeNatB, Nat.mul_div_cancel' hdvd])
            have hpowNe : (modPowNatB (encodeNatB a) (encodeNatB ((p - 1) / sub.target))
                (encodeNatB p) == [true]) = false := by
              apply Bool.eq_false_iff.mpr; intro h1
              have hmp := modPowNatB_spec (encodeNatB a) (encodeNatB ((p - 1) / sub.target))
                (encodeNatB p) (by rw [decodeNatB_encodeNatB]; omega)
              rw [beq_iff_eq.mp h1, decodeNatB_encodeNatB, decodeNatB_encodeNatB,
                decodeNatB_encodeNatB] at hmp
              exact hvfs.1.1.2 (by rw [PNP.Pratt75.modPowMod_eq]; exact hmp.2.symm)
            have hRepRun : ∀ (m k : ℕ) (t3 : List Word), k * sub.target ^ m ≤ p - 1 →
                (List.replicate m true).foldl (fun acc _ => verifyPrattStreamStepW acc)
                  (pairWord (encodePairList (List.replicate m
                    (pairWord [false] (pairWord (encodeNatB sub.target)
                      (encodeNatB ((p - 1) / sub.target)))) ++ t3))
                    (pairWord (encodePairList s1) (pairWord (encodeNatB p) (pairWord (encodeNatB a)
                      (pairWord (encodeNatB k) (pairWord lP1 [true])))))) =
                  pairWord (encodePairList t3) (pairWord (encodePairList s1)
                    (pairWord (encodeNatB p) (pairWord (encodeNatB a)
                      (pairWord (encodeNatB (k * sub.target ^ m)) (pairWord lP1 [true]))))) := by
              intro m; induction m with
              | zero => intro k t3 _; simp
              | succ m ihm =>
                intro k t3 hle
                have hneTwo : (pairWord [false] (pairWord (encodeNatB sub.target)
                    (encodeNatB ((p - 1) / sub.target))) == pairWord [] (encodeNatB 2)) = false := by
                  apply Bool.eq_false_iff.mpr; intro h
                  have := congrArg fstWord (beq_iff_eq.mp h); simp at this
                have hneBeg : ([false] == [true]) = false := rfl
                have hlt2 : ltNatB (encodeNatB 2) (encodeNatB p) = true :=
                  (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact hp2)
                have hlt1 : ltNatB [true] (encodeNatB sub.target) = true :=
                  (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB]; exact hqP.one_lt)
                have hmem : memPairListW (encodeNatB sub.target) (encodePairList s1) = true :=
                  (memPairListW_spec _ _).mpr (hIn (sub, e) (by simp))
                have hmulK : mulNatB (encodeNatB k) (encodeNatB sub.target) = encodeNatB (k * sub.target) :=
                  eq_of_isCanonNatB_decode_eq (mulNatB_spec _ _).1 (isCanonNatB_encodeNatB _)
                    (by rw [(mulNatB_spec _ _).2.1, decodeNatB_encodeNatB, decodeNatB_encodeNatB,
                      decodeNatB_encodeNatB])
                have hkqLt : k * sub.target < p := by
                  have h1 : 1 ≤ sub.target ^ m := Nat.one_le_pow _ _ hqP.pos
                  have : k * sub.target ≤ k * sub.target ^ (m + 1) := by
                    rw [pow_succ']; calc k * sub.target = (k * sub.target) * 1 := (mul_one _).symm
                      _ ≤ (k * sub.target) * sub.target ^ m := Nat.mul_le_mul_left _ h1
                      _ = k * (sub.target * sub.target ^ m) := by ring
                  omega
                have hltP : ltNatB (encodeNatB (k * sub.target)) (encodeNatB p) = true :=
                  (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact hkqLt)
                rw [List.replicate_succ, List.replicate_succ, List.cons_append, List.foldl_cons]
                have hst : verifyPrattStreamStepW
                    (pairWord (encodePairList (pairWord [false] (pairWord (encodeNatB sub.target)
                        (encodeNatB ((p - 1) / sub.target))) ::
                      (List.replicate m (pairWord [false] (pairWord (encodeNatB sub.target)
                        (encodeNatB ((p - 1) / sub.target)))) ++ t3)))
                      (pairWord (encodePairList s1) (pairWord (encodeNatB p) (pairWord (encodeNatB a)
                        (pairWord (encodeNatB k) (pairWord lP1 [true])))))) =
                    pairWord (encodePairList (List.replicate m (pairWord [false] (pairWord (encodeNatB sub.target)
                        (encodeNatB ((p - 1) / sub.target)))) ++ t3))
                      (pairWord (encodePairList s1) (pairWord (encodeNatB p) (pairWord (encodeNatB a)
                        (pairWord (encodeNatB (k * sub.target)) (pairWord lP1 [true]))))) := by
                  simp only [encodePairList, verifyPrattStreamStepW, fstWord_pairWord, sndWord_pairWord,
                    hPairNeNil, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true,
                    Bool.not_true, hneTwo, hneBeg, hlt2, isCanonNatB_encodeNatB, hlt1, hmem, hmulQ,
                    hpowNe, Bool.not_false, hmulK, hltP]
                rw [hst]
                have hle' : (k * sub.target) * sub.target ^ m ≤ p - 1 := by
                  simpa [pow_succ', mul_assoc] using hle
                have hpow : k * sub.target * sub.target ^ m = k * sub.target ^ (m + 1) := by
                  rw [pow_succ', mul_assoc]
                rw [ihm (k * sub.target) t3 hle', hpow]
            have hleE : accN * sub.target ^ e ≤ p - 1 := by
              rw [← heq]; simp only [PNP.Pratt75.certFactorProd]
              have hpos : 0 < PNP.Pratt75.certFactorProd tl := by
                by_contra h0; have : PNP.Pratt75.certFactorProd tl = 0 := by omega
                simp only [PNP.Pratt75.certFactorProd, this, mul_zero] at heq; omega
              calc accN * sub.target ^ e ≤ (accN * sub.target ^ e) * PNP.Pratt75.certFactorProd tl :=
                    Nat.le_mul_of_pos_right _ hpos
                _ = accN * (sub.target ^ e * PNP.Pratt75.certFactorProd tl) := by ring
            simp only [expandPrattStreamFactors, List.append_assoc]
            rw [hFoldTake, List.length_replicate, hRepRun e accN _ hleE]
            exact ihtl t2 (accN * sub.target ^ e) hvfs.2 (fun x hx => hIn x (by simp [hx]))
              (by simpa [PNP.Pratt75.certFactorProd, mul_assoc] using heq)
        have hEndRun :
            (List.replicate 1 true).foldl (fun acc _ => verifyPrattStreamStepW acc)
              (pairWord (encodePairList (pairWord [true, true] (encodeNatB p) :: tail))
                (pairWord (encodePairList s1) (pairWord (encodeNatB p) (pairWord (encodeNatB a)
                  (pairWord (encodeNatB (p - 1)) (pairWord lP1 [true])))))) =
              pairWord (encodePairList tail) (pairWord (encodePairList (encodeNatB p :: s1))
                (pairWord [] (pairWord [] (pairWord [true] (pairWord (encodeNatB p) [true]))))) := by
          have hneTwo : (pairWord [true, true] (encodeNatB p) == pairWord [] (encodeNatB 2)) = false := by
            apply Bool.eq_false_iff.mpr; intro h; have := congrArg fstWord (beq_iff_eq.mp h); simp at this
          have hneB : ([true, true] == [true]) = false := rfl
          have hneF : ([true, true] == [false]) = false := rfl
          have hlt2 : ltNatB (encodeNatB 2) (encodeNatB p) = true :=
            (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; exact hp2)
          simp only [List.replicate_one, List.foldl_cons, List.foldl_nil, encodePairList,
            verifyPrattStreamStepW, fstWord_pairWord, sndWord_pairWord, hPairNeNil,
            Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_true, Bool.not_true,
            hneTwo, hneB, hneF, hlt2, hpm1]
        refine ⟨encodeNatB p :: s1, fun w hw => List.mem_cons_of_mem _ (hs1 w hw),
          List.mem_cons_self, ?_⟩
        simp only [flattenPrattStream, List.append_assoc]
        rw [hFoldTake, hRun1, hFoldTake, List.length_singleton, List.singleton_append, hBegRun,
          hFoldTake,
          show pairWord [true] (pairWord lP1 [true]) = pairWord (encodeNatB 1) (pairWord lP1 [true])
            by rw [encodeNatB_one],
          hFacRun facs _ 1 hvf hInS1 (by rw [one_mul, hprod]),
          List.length_singleton, List.singleton_append, hEndRun]
        rfl
      · intro B hB
        change p ≤ B at hB
        have hBLen : ∀ n : ℕ, n ≤ B → (encodeNatB n).length ≤ (encodeNatB B).length := fun n hn =>
          encodeNatB_length_le_of_lt (lt_of_le_of_lt hn (by
            simpa [decodeNatB_encodeNatB] using decodeNatB_lt_two_pow (encodeNatB B)))
        have hSubB : ∀ x ∈ facs, x.1.target ≤ B := fun x hx => by
          have hxv := (PNP.Pratt75.verifyPrattFactors_iff p a facs).mp hvf x hx
          have hpos : 0 < PNP.Pratt75.certFactorProd facs := by omega
          have hdvd : x.1.target ∣ p - 1 := by
            rw [← hprod]
            have hgen : ∀ (ls : List (PNP.Pratt75.PrattCert × ℕ)), x ∈ ls → 1 ≤ x.2 →
                x.1.target ∣ PNP.Pratt75.certFactorProd ls := by
              intro ls; induction ls with
              | nil => intro hm; simp at hm
              | cons hd tl ihg =>
                intro hm he1; rcases List.mem_cons.mp hm with rfl | ht
                · exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
                · exact dvd_mul_of_dvd_right (ihg ht he1) _
            exact hgen facs hx hxv.1
          exact le_trans (Nat.le_of_dvd (by omega) hdvd) (by omega)
        have hExpLen : ∀ fs : List (PNP.Pratt75.PrattCert × ℕ),
            (∀ x ∈ fs, x.1.target ≤ B) →
            (encodePairList (expandPrattStreamFactors p fs)).length ≤
              (fs.foldl (fun acc x => acc + x.2) 0) * (6 * (encodeNatB B).length + 9) := by
          have hRepLen : ∀ (e : ℕ) (w : Word),
              (encodePairList (List.replicate e w)).length = e * (2 * w.length + 1) := by
            intro e w; induction e with
            | zero => simp [encodePairList]
            | succ e ihe =>
              rw [List.replicate_succ, encodePairList, pairWord_length, ihe, Nat.succ_mul]; ring
          intro fs; induction fs with
          | nil => intro _; simp [expandPrattStreamFactors, encodePairList]
          | cons hd tl ihf =>
            intro hfsB; rcases hd with ⟨sub, e⟩
            have hFoldAdd : ∀ (l : List (PNP.Pratt75.PrattCert × ℕ)) (k : ℕ),
                l.foldl (fun acc x => acc + x.2) k = k + l.foldl (fun acc x => acc + x.2) 0 := by
              intro l; induction l with
              | nil => intro k; simp
              | cons y ys ihy =>
                intro k
                rw [List.foldl_cons, List.foldl_cons, ihy (k + y.2), ihy (0 + y.2)]; omega
            simp only [expandPrattStreamFactors, encodePairList_append_length, hRepLen,
              List.foldl_cons, zero_add]
            rw [hFoldAdd tl e]
            have hqL := hBLen sub.target (hfsB (sub, e) (by simp))
            have hdivL := hBLen ((p - 1) / sub.target) (le_trans (Nat.div_le_self _ _) (by omega))
            have h1 : 2 * (pairWord [false] (pairWord (encodeNatB sub.target)
                (encodeNatB ((p - 1) / sub.target)))).length + 1 ≤ 6 * (encodeNatB B).length + 9 := by
              simp only [pairWord_length, List.length_singleton]; omega
            have h2 := ihf (fun x hx => hfsB x (by simp [hx]))
            nlinarith
        simp only [flattenPrattStream, encodePairList_append_length, PNP.Pratt75.nodeCount,
          PNP.Pratt75.expSum]
        have hF1 := hFacsLen B hSubB
        have hF2 := hExpLen facs hSubB
        have hpL := hBLen p hB; have haL := hBLen a (by omega)
        have hBegL : (encodePairList [pairWord [true] (pairWord (encodeNatB p) (encodeNatB a))]).length ≤
            6 * (encodeNatB B).length + 9 := by
          simp only [encodePairList, pairWord_length, List.length_singleton, List.length_nil]; omega
        have hEndL : (encodePairList [pairWord [true, true] (encodeNatB p)]).length ≤
            2 * (encodeNatB B).length + 11 := by
          simp only [encodePairList, pairWord_length, List.length_cons, List.length_nil]; omega
        nlinarith

/-- Completeness of `verifyPrattStreamW` for any verified `PNP.Pratt75.PrattCert`. -/
theorem verifyPrattStreamW_complete_of_prattCert (c : PNP.Pratt75.PrattCert)
    (hv : PNP.Pratt75.verifyPrattCert c = true) :
    verifyPrattStreamW (encodeNatB c.target) (encodeFlatPrattStream c) = true := by
  have hp := PNP.Pratt75.verifyPrattCert_sound c hv
  obtain ⟨hRun, _⟩ := verifyPrattStream_complete_and_len (PNP.Pratt75.nodeCount c) c le_rfl hv
  obtain ⟨seen', _, _, hFold⟩ := hRun [] [] []
  have hLen := encodePairList_length_ge (flattenPrattStream c)
  have hIdle : ∀ (m : ℕ) (s lP : Word),
      (List.replicate m true).foldl (fun acc _ => verifyPrattStreamStepW acc)
        (pairWord [] (pairWord s (pairWord [] (pairWord [] (pairWord [true] (pairWord lP [true])))))) =
        pairWord [] (pairWord s (pairWord [] (pairWord [] (pairWord [true] (pairWord lP [true]))))) := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
      intro s lP; rw [List.replicate_succ, List.foldl_cons]
      simp only [verifyPrattStreamStepW, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]; exact ihm s lP
  have hConstFold : ∀ (xs : Word) (init : Word),
      xs.foldl (fun acc _ => verifyPrattStreamStepW acc) init =
      (List.replicate xs.length true).foldl (fun acc _ => verifyPrattStreamStepW acc) init := by
    intro xs; induction xs with
    | nil => intro _; rfl
    | cons _ tl iht => intro init; simp only [List.length_cons, List.replicate_succ, List.foldl_cons, iht]
  have hTot : (encodeFlatPrattStream c).foldl (fun acc _ => verifyPrattStreamStepW acc)
      (pairWord (encodeFlatPrattStream c) (pairWord [] (pairWord [] (pairWord []
        (pairWord [true] (pairWord [] [true])))))) =
      pairWord [] (pairWord (encodePairList seen') (pairWord [] (pairWord []
        (pairWord [true] (pairWord (encodeNatB c.target) [true]))))) := by
    rw [hConstFold, show (encodeFlatPrattStream c).length =
      (flattenPrattStream c).length + ((encodeFlatPrattStream c).length - (flattenPrattStream c).length)
      by dsimp only [encodeFlatPrattStream]; omega, List.replicate_add, List.foldl_append]
    simpa [encodeFlatPrattStream, encodePairList] using congrArg
      ((List.replicate ((encodeFlatPrattStream c).length - (flattenPrattStream c).length) true).foldl
        (fun acc _ => verifyPrattStreamStepW acc)) hFold |>.trans (hIdle _ _ _)
  have hlt1 : ltNatB [true] (encodeNatB c.target) = true :=
    (ltNatB_iff _ _).mpr (by rw [decodeNatB_encodeNatB]; exact hp.one_lt)
  simp only [verifyPrattStreamW, hTot, fstWord_pairWord, sndWord_pairWord, isCanonNatB_encodeNatB,
    hlt1, List.isEmpty_nil, beq_self_eq_true, Bool.and_true]

/-- **Clocked Pratt (1975) Flagship (`clocked_pratt75_primes_in_np`):**
`PRIMES` lies in genuine clocked `BinaryMachine` `InClockedNatNP` via `verifyPrattStreamW`. -/
theorem clocked_pratt75_primes_in_np : InClockedNatNP (fun n => decide (Nat.Prime n)) := by
  refine inBM_NP_of_corePolyTimeFn (c₁ := 86) (k₁ := 2) core_verifyPrattStreamW fun x => ?_
  simp only [encodeNatLang, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hCan, hp⟩
    obtain ⟨c, ht, hv, hnodes, hexp, _⟩ := PNP.Pratt75.exists_succinct_prattCert_of_prime hp
    obtain ⟨_, hLen⟩ := verifyPrattStream_complete_and_len (PNP.Pratt75.nodeCount c) c le_rfl hv
    have hxEq : encodeNatB c.target = x := by rw [ht]; exact encodeNatB_decodeNatB hCan
    have hlog : Nat.log 2 (decodeNatB x) ≤ x.length := by
      simpa [encodeNatB_decodeNatB hCan] using nat_log2_le_encodeNatB_length (decodeNatB x)
    have hcertLen : (encodeFlatPrattStream c).length ≤ 86 * (x.length + 1) ^ 2 := by
      dsimp only [encodeFlatPrattStream]
      have h1 := hLen c.target le_rfl; rw [hxEq] at h1
      have hnd : PNP.Pratt75.nodeCount c ≤ 2 * x.length := by omega
      have hex : PNP.Pratt75.expSum c ≤ 2 * x.length := by omega
      have ha : PNP.Pratt75.nodeCount c * (8 * x.length + 20) ≤ (2 * x.length) * (8 * x.length + 20) :=
        Nat.mul_le_mul_right _ hnd
      have hb : PNP.Pratt75.expSum c * (6 * x.length + 9) ≤ (2 * x.length) * (6 * x.length + 9) :=
        Nat.mul_le_mul_right _ hex
      nlinarith
    exact ⟨encodeFlatPrattStream c, hcertLen,
      hxEq ▸ verifyPrattStreamW_complete_of_prattCert c hv⟩
  · rintro ⟨u, _, hu⟩
    have hCan : isCanonNatB x = true := by
      simp only [verifyPrattStreamW, Bool.and_eq_true] at hu; exact hu.1.1.1.1
    exact ⟨hCan, verifyPrattStreamW_sound x u hu⟩

/-- **Clocked `PRIMES ∈ NP ∩ coNP` (`clocked_pratt75_primes_in_np_inter_conp`):**
Genuine clocked `BinaryMachine` membership of `PRIMES` in `InClockedNatNP ∩ InClockedNatCoNP`. -/
theorem clocked_pratt75_primes_in_np_inter_conp :
    InClockedNatNP (fun n => decide (Nat.Prime n)) ∧
    InClockedNatCoNP (fun n => decide (Nat.Prime n)) :=
  ⟨clocked_pratt75_primes_in_np, clocked_pratt75_composites_in_np⟩

/-- **Re-Anchored Pratt Collapse Consequence (`clocked_pratt75_np_complete_primes_implies_np_eq_conp`):**
If every language in `InClockedNatNP` has a `ClockedPolyManyOneReduction` to `PRIMES`, then
`InClockedNatNP = InClockedNatCoNP`. -/
theorem clocked_pratt75_np_complete_primes_implies_np_eq_conp
    (hHard : ∀ L : ℕ → Bool, InClockedNatNP L →
      Nonempty (ClockedPolyManyOneReduction L (fun n => decide (Nat.Prime n)))) :
    ∀ L : ℕ → Bool, InClockedNatNP L ↔ InClockedNatCoNP L := by
  have hsub : ∀ L : ℕ → Bool, InClockedNatNP L → InClockedNatCoNP L := fun L hL => by
    rcases hHard L hL with ⟨R⟩
    exact inClockedNatNP_of_reduction
      { mapW := R.mapW, mapW_poly := R.mapW_poly, canon := R.canon
        correct := fun n => by rw [R.correct n] }
      clocked_pratt75_composites_in_np
  intro L; refine ⟨hsub L, fun hco => ?_⟩
  have hnn := hsub (fun n => !(L n)) hco
  have hEq : (fun n : ℕ => !(!(L n))) = L := by funext n; simp
  rwa [InClockedNatCoNP, hEq] at hnn

/-- **Anti-Collapse 1 (`clocked_pratt75_nat_np_countable_diag`):**
There exists a numerical predicate `P : ℕ → Bool` outside `InClockedNatNP`. -/
theorem clocked_pratt75_nat_np_countable_diag : ∃ P : ℕ → Bool, ¬ InClockedNatNP P := by
  classical
  have hCount : Countable { P : ℕ → Bool // InClockedNatNP P } := by
    let f : { P : ℕ → Bool // InClockedNatNP P } →
        PNP.BinaryMachine.Program × Nat × Nat × Nat × Nat := fun s =>
      (Classical.choose s.2, Classical.choose (Classical.choose_spec s.2),
       Classical.choose (Classical.choose_spec (Classical.choose_spec s.2)),
       Classical.choose (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec s.2))),
       Classical.choose (Classical.choose_spec (Classical.choose_spec
         (Classical.choose_spec (Classical.choose_spec s.2)))))
    refine Function.Injective.countable (f := f) fun s₁ s₂ h => ?_
    have h1 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec s₁.2))))
    have h2 := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec s₂.2))))
    simp only [f, Prod.mk.injEq] at h; rcases h with ⟨hp, hc₁, hk₁, hct, hkt⟩
    apply Subtype.ext; funext n; apply Bool.eq_iff_iff.mpr
    have e1 := h1 (encodeNatB n); have e2 := h2 (encodeNatB n)
    simp only [encodeNatLang, isCanonNatB_encodeNatB, decodeNatB_encodeNatB, Bool.true_and] at e1 e2
    rw [e1, e2]
    refine exists_congr fun u => and_congr
      (Iff.of_eq (by congr 1; exact congrArg₂ (· * ((encodeNatB n).length + 1) ^ ·) hc₁ hk₁))
      (Iff.of_eq (by
        congr 1
        exact congrArg₂ (fun prog fuel => bmEvaluate prog (bmTuple2 (encodeNatB n) u) fuel) hp
          (congrArg₂ (· * ((bmTuple2 (encodeNatB n) u).length + 2) ^ ·) hct hkt)))
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat { P : ℕ → Bool // InClockedNatNP P }
  let Pdiag : ℕ → Bool := fun n =>
    if h : ∃ s : { P : ℕ → Bool // InClockedNatNP P }, enc s = n
    then !((Classical.choose h).1 n) else false
  refine ⟨Pdiag, fun hNP => ?_⟩
  let s : { P : ℕ → Bool // InClockedNatNP P } := ⟨Pdiag, hNP⟩
  have hex : ∃ s', enc s' = enc s := ⟨s, rfl⟩
  have hch : Classical.choose hex = s := henc (Classical.choose_spec hex)
  have hEq : Pdiag (enc s) = !(Pdiag (enc s)) := by
    change (if h : ∃ s', enc s' = enc s then !((Classical.choose h).1 (enc s)) else false) = _
    simp only [hex, ↓reduceDIte, hch]; rfl
  cases h : Pdiag (enc s) <;> simp [h] at hEq

/-- **Anti-Collapse 2 (`clocked_pratt75_primes_not_all_hard`):**
There exists `L : ℕ → Bool` with NO `ClockedPolyManyOneReduction` to `PRIMES`. -/
theorem clocked_pratt75_primes_not_all_hard :
    ∃ L : ℕ → Bool, IsEmpty (ClockedPolyManyOneReduction L (fun n => decide (Nat.Prime n))) := by
  obtain ⟨P, hnotNP⟩ := clocked_pratt75_nat_np_countable_diag
  exact ⟨P, ⟨fun R => hnotNP (inClockedNatNP_of_reduction R clocked_pratt75_primes_in_np)⟩⟩

/-- **Concrete Pratt Certificates & Carmichael-`561` Negative Control
(`clocked_pratt75_concrete_witnesses_and_carmichael561`):**
Verifies our compiled binary stream verifier `verifyPrattStreamW` accepts concrete Pratt
certificates (`2, 3, 5, 7, 17, 257, 65537`) and rejects EVERY binary certificate for the smallest
Carmichael number `561`, anchored to `PNP.Pratt75.concrete_prattCerts_verified` and
`carmichael_561_*`. -/
theorem clocked_pratt75_concrete_witnesses_and_carmichael561 :
    (verifyPrattStreamW (encodeNatB 2) (encodeFlatPrattStream .certTwo) = true ∧
     verifyPrattStreamW (encodeNatB 3) (encodeFlatPrattStream PNP.Pratt75.cert3) = true ∧
     verifyPrattStreamW (encodeNatB 5) (encodeFlatPrattStream PNP.Pratt75.cert5) = true ∧
     verifyPrattStreamW (encodeNatB 7) (encodeFlatPrattStream PNP.Pratt75.cert7) = true ∧
     verifyPrattStreamW (encodeNatB 17) (encodeFlatPrattStream PNP.Pratt75.cert17) = true ∧
     verifyPrattStreamW (encodeNatB 257) (encodeFlatPrattStream PNP.Pratt75.cert257) = true ∧
     verifyPrattStreamW (encodeNatB 65537) (encodeFlatPrattStream PNP.Pratt75.cert65537) = true) ∧
    (∀ certW : Word, verifyPrattStreamW (encodeNatB 561) certW = false) ∧
    (Nat.Prime 65537 ∧ ¬ Nat.Prime 561 ∧
     (∀ a : ℕ, Nat.Coprime a 561 → a ^ 560 ≡ 1 [MOD 561] ∧ a ^ ((561 - 1) / 7) ≡ 1 [MOD 561]) ∧
     (∀ c : PNP.Pratt75.PrattCert, c.target = 561 → PNP.Pratt75.verifyPrattCert c = false)) := by
  have hc := PNP.Pratt75.concrete_prattCerts_verified
  refine ⟨⟨verifyPrattStreamW_complete_of_prattCert .certTwo hc.1.1,
      verifyPrattStreamW_complete_of_prattCert PNP.Pratt75.cert3 hc.2.1.1,
      verifyPrattStreamW_complete_of_prattCert PNP.Pratt75.cert5 hc.2.2.1.1,
      verifyPrattStreamW_complete_of_prattCert PNP.Pratt75.cert7 hc.2.2.2.1.1,
      verifyPrattStreamW_complete_of_prattCert PNP.Pratt75.cert17 hc.2.2.2.2.2.2.1.1,
      verifyPrattStreamW_complete_of_prattCert PNP.Pratt75.cert257 hc.2.2.2.2.2.2.2.2.2.1.1,
      verifyPrattStreamW_complete_of_prattCert PNP.Pratt75.cert65537 hc.2.2.2.2.2.2.2.2.2.2.1⟩,
    fun certW => Bool.eq_false_iff.mpr fun hv => by
      have hp := verifyPrattStreamW_sound (encodeNatB 561) certW hv
      rw [decodeNatB_encodeNatB] at hp
      exact PNP.Pratt75.carmichael_561_composite hp,
    ⟨PNP.Pratt75.prime_65537_via_prattCert, PNP.Pratt75.carmichael_561_composite,
      fun a hcop => ⟨PNP.Pratt75.carmichael_561_passes_all_fermat_tests a hcop,
        PNP.Pratt75.carmichael_561_fails_lucas_q7 a hcop⟩,
      PNP.Pratt75.carmichael_561_no_prattCert⟩⟩


end PNP.ClockedPratt75PrimalityRepair
