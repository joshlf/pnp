/-
Copyright (c) 2026 Josh Lehner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.CanonicalPairsAndOptimalSystems
import PNP.BogdanovTrevisanAMDerandCore
import PNP.SecondOrderPHDefinability
import PNP.ViCollapseAndPHSeparation
import PNP.APC2HigherApproxCounting

/-!
# Merlin–Arthur Proof Systems, Soundness Amplification, and the Boppana–Håstad–Zachos Collapse

This module formalizes interactive and probabilistic propositional proof systems (`MAProofSystem`
and `AMProofSystem`), parallel soundness amplification, Cook–Reckhow embeddings, characterization of
`coNP ⊆ MA` / `coNP ⊆ AM`, and the constructive Boppana–Håstad–Zachos (1987) Polynomial Hierarchy
collapse theorem `coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ` (together with `coNP ⊆ NP/poly`).

## Main Results

1. **Merlin–Arthur & Arthur–Merlin Proof Systems (`MAProofSystem`, `AMProofSystem`):**
   - `cookReckhow_to_maProofSystem`: every deterministic `ClockedVerifierFor L` (in particular
     every `CookReckhowVerifier` for `coSatWord` or `CookReckhowSystem` for `unSatWord`) embeds
     with `0` random bits, perfect completeness `= 1`, and soundness error `0`.
   - `maProofSystem_to_amProofSystem`: Merlin-first `MAProofSystem` protocols embed into
     Arthur-first `AMProofSystem` protocols (`MA ⊆ AM`).

2. **Parallel Soundness Amplification (`maProof_soundness_amplification`):**
   - For any `MAProofSystem L`, `2 * s` parallel repetitions with threshold `s + 1` shrink both
     completeness error and soundness error below `(16 / 18) ^ s` (via `blockCount_expMoment_ub`),
     and strictly below `2 ^ (-(t + 2))` for `s = 8 * (t + 3)` (via `am_exp_base_ineq`), with an
     explicitly compiled `MAProofSystem.amplify` machine verifier.
   - For `PerfectCompletenessMA` systems, `t`-fold conjunction preserves completeness `= 1` while
     shrinking soundness error to `(1 / 3) ^ t`.

3. **Complexity Characterizations (`exists_pBounded_maProofSystem_iff_coNP_in_AM`):**
   - Equivalence `InBM_MA L ↔ ∃ M : MAProofSystem L, PolyBoundedMAProofs M` and
     `InBM_AM L ↔ ∃ A : AMProofSystem L, PolyBoundedAMProofs A`, downward closure under
     `CorePolyTimeFn` many-one reductions, and unconditional Cook–Levin reductions for `InCoNP`
     showing `MAProofSystem coSatWord ↔ coNP ⊆ MA`, `AMProofSystem coSatWord ↔ coNP ⊆ AM`, and
     `MAProofSystem coSatWord → coNP ⊆ AM`.

4. **Boppana–Håstad–Zachos (1987) Collapse (`pBounded_maProofSystem_implies_ph_collapse_sigma2`):**
   - `coNP_in_AM_implies_sigma2_in_AM`: `coNP ⊆ AM` puts every `Σ₂ᵖ` (`InBM_SigmaP 2`) language
     into `InBM_AM` via `2 ^ (U + 3)` union-bound amplification (`MAM ⊆ AM`).
   - `inBM_AM_subset_inBM_PiP2`: Babai–Moran XOR-shift covering puts every `InBM_AM` language in
     `InBM_PiP 2`.
   - Combining both with `PHCollapse.ph_collapse_of_piP_subset` and `inCoreAMPoly_implies_inNPPoly`
     yields `PH ⊆ Σ₂ᵖ`, `Σ₂ᵖ = Π₂ᵖ`, and `coNP ⊆ NP/poly`.
-/

namespace PNP.MerlinArthurProofSystems

open PNP.BinaryMachine
open PNP.SATCertificate (satWord decodeFormula)
open PNP.OptimalProofSystems
open PNP.ImpagliazzoFiveWorldsCore (InNP)
open PNP.HeytingRefutationLattice
  (pairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord sndWord_pairWord
    isPairWord_pairWord fstWord_length_le sndWord_length_le pairWord_inj)
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge
  (pairWord_eq_pairProof inBM_P_iff_satInP inBM_P_iff_corePolyTimeFn_singleton
    inBM_NP_cookLevin_reduction)
open PNP.CanonicalPairsAndOptimalSystems
  (accWord core_accWord core_lenLe inBM_NP_of_polyCheck wordsUpTo mem_wordsUpTo)
open PNP.ConstructiveKarpLipton
  (wordsOfLen wordsOfLen_length wordsOfLen_nodup mem_wordsOfLen_iff)
open PNP.BogdanovTrevisanAMDerandCore
  (InCoNP InNPPoly InCoNPPoly InCoreAMPoly inCoreAMPoly_implies_inNPPoly
    blockCount blockCount_add_neg blockCount_expMoment_ub
    filter_neg_add_pos filter_neg_le_of_two_thirds filter_neg_le_of_pos_le
    core_polyUnary wordsOfLen_add_eq_flatMap bt_sum_flatMap_nat bt_sum_mul_const_nat)
open PNP.SecondOrderBoundedArith
  (encodeVarWord decodeVarWord encodeVarWord_length decodeVarWord_encodeVarWord
    core_decodeVarWord)
open PNP.SecondOrderPHHierarchy
  (altQuantSat altQuantSatBool altQuantSatBool_iff InBM_Alt InBM_SigmaP InBM_PiP InBM_PH
    inBM_SigmaP_compl_iff_inBM_PiP inBM_PiP_compl_iff_inBM_SigmaP slotDecode allWordsOfLen
    mem_allWordsOfLen_iff core_take core_drop core_polyPlusTwoUnary core_boundedAll
    coeff_poly_le_pow_plus_two)
open PNP.SecondOrderPHHierarchy.PHCollapse

/-! ### Section 1: Pure Functional `CorePolyTimeFn` & Counting Combinators -/

private theorem core_and_b {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x]))
    (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by cases p x <;> rfl

private theorem core_or_b {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x]))
    (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by cases p x <;> rfl

private theorem core_not_b {p : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by cases p x <;> rfl

private theorem core_unaryLenLe {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length ≤ (g u).length)]) :=
  (core_comp core_lenLe (core_pair hf hg)).of_eq fun u => by
    simp only [fstWord_pairWord, sndWord_pairWord]

private theorem core_unaryLenEq {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length = (g u).length)]) :=
  (core_and_b (core_unaryLenLe hf hg) (core_unaryLenLe hg hf)).of_eq fun u =>
    congrArg (fun b => [b]) (Bool.eq_iff_iff.mpr (by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      omega))

private theorem core_headBool_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) :=
  (core_ite (core_comp core_headBit hf) (core_const [true]) (core_const [false])).of_eq fun u => by
    cases f u with
    | nil => rfl
    | cons b _ => cases b <;> rfl

private theorem core_linearUnary {f : Word → Word} (hf : CorePolyTimeFn f) (a b : Nat) :
    CorePolyTimeFn (fun u => List.replicate (a * (f u).length + b) true) :=
  (core_append (core_unaryLenMul (core_const (List.replicate a true)) hf)
    (core_const (List.replicate b true))).of_eq fun u => by
    simp only [List.length_replicate, List.replicate_add]

private theorem core_slotDecode {WFn sFn iFn : Word → Word}
    (hW : CorePolyTimeFn WFn) (hs : CorePolyTimeFn sFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun u => slotDecode (WFn u) (sFn u).length (iFn u).length) :=
  (core_comp core_decodeVarWord
    (core_take (core_drop hW (core_unaryLenMul hi hs)) hs)).of_eq fun u => by
    simp only [slotDecode, List.length_replicate]

private theorem core_reverseWord_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => (f u).reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBool_of hrem) (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq
      fun p => by
        dsimp only [step]
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  rcases hf with ⟨wf⟩
  have hloop := core_loopBits_bounded ⟨wf⟩ (core_pair ⟨wf⟩ (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (f u).length)
    (2 * wf.coeff + 2) wf.deg
    (fun u => ⟨f u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, heq, hl⟩ => by
      subst heq
      have hfl := wf.len_le u
      have h1pow : 1 ≤ (u.length + 1) ^ wf.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]
        omega
      · cases rem with
        | nil =>
            exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
        | cons b tl =>
            exact ⟨tl, b :: out,
              by simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
              by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u h
        cases rem with
        | nil => rfl
        | cons _ _ => simp only [List.length_cons, List.length_nil] at h; cases h
    | cons _ xs ih =>
        intro rem out u h
        cases rem with
        | nil => simp only [List.length_nil, List.length_cons] at h; cases h
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact (core_snd_of hloop).of_eq fun u => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold (f u) (f u) [] u rfl)

/-- Bitwise XOR of two binary words (`List.zipWith Bool.xor`). -/
def wordXor (u v : Word) : Word :=
  List.zipWith Bool.xor u v

/-- Length of `wordXor u v` equals `min u.length v.length`. -/
theorem wordXor_length (u v : Word) :
    (wordXor u v).length = min u.length v.length := by
  dsimp only [wordXor]
  simp only [List.length_zipWith]

/-- XORing twice on the right with an equal-length word `v` recovers `u`. -/
theorem wordXor_idem_right :
    ∀ {u v : Word}, u.length = v.length → wordXor (wordXor u v) v = u
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      have htail := wordXor_idem_right (Nat.succ.inj h)
      dsimp only [wordXor] at htail ⊢
      simp only [List.zipWith_cons_cons, htail, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  | [], _ :: _, h | _ :: _, [], h => by simp at h

private theorem core_wordXor {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => wordXor (f u) (g u)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rF := fstWord (fstWord acc)
    let rG := sndWord (fstWord acc)
    let revOut := sndWord acc
    if rF.isEmpty || rG.isEmpty then acc
    else pairWord (pairWord rF.tail rG.tail) (xor (rF.headD false) (rG.headD false) :: revOut)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrF := core_fst_of (core_fst_of hacc)
  have hrG := core_snd_of (core_fst_of hacc)
  have hrev := core_snd_of hacc
  have hxorB : CorePolyTimeFn (fun p => [xor ((fstWord (fstWord (fstWord (sndWord p)))).headD false)
      ((sndWord (fstWord (fstWord (sndWord p)))).headD false)]) :=
    (core_iteBool (core_headBool_of hrF) (core_not_b (core_headBool_of hrG)) (core_headBool_of hrG)).of_eq
      fun p => by
        cases (fstWord (fstWord (fstWord (sndWord p)))).headD false <;>
          cases (sndWord (fstWord (fstWord (sndWord p)))).headD false <;> rfl
  have hpush : CorePolyTimeFn (fun p =>
      xor ((fstWord (fstWord (fstWord (sndWord p)))).headD false)
        ((sndWord (fstWord (fstWord (sndWord p)))).headD false) :: sndWord (fstWord (sndWord p))) :=
    (core_iteBool hxorB (core_consBit_of hrev true) (core_consBit_of hrev false)).of_eq fun p => by
      cases xor ((fstWord (fstWord (fstWord (sndWord p)))).headD false)
        ((sndWord (fstWord (fstWord (sndWord p)))).headD false) <;> rfl
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool
      (core_or_b (core_isNil_of hrF) (core_isNil_of hrG))
      hacc
      (core_pair (core_pair (core_tailW_of hrF) (core_tailW_of hrG)) hpush)).of_eq fun p => by
        dsimp only [step, hrF, hrG, hrev, hacc]
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  let D := max wf.deg wg.deg
  let C := 4 * wf.coeff + 2 * wg.coeff + 6
  have hloop := core_loopBits_bounded ⟨wf⟩
    (core_pair (core_pair ⟨wf⟩ ⟨wg⟩) (core_const [])) hstep
    (fun u acc => ∃ rF rG revOut, acc = pairWord (pairWord rF rG) revOut ∧
      rF.length + revOut.length ≤ (f u).length ∧ rG.length ≤ (g u).length)
    C D
    (fun u => ⟨f u, g u, [], rfl, Nat.le_refl _, Nat.le_refl _⟩)
    (fun u _ acc ⟨rF, rG, revOut, heq, hsumF, hleG⟩ => by
      subst heq
      have h1pow : 1 ≤ (u.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hfl : (f u).length ≤ wf.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wf.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)))
      have hgl : (g u).length ≤ wg.coeff * (u.length + 1) ^ D :=
        Nat.le_trans (wg.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length]
        change 2 * (2 * rF.length + rG.length + 1) + revOut.length + 1 ≤
          (4 * wf.coeff + 2 * wg.coeff + 6) * (u.length + 1) ^ D
        simp only [Nat.add_mul, Nat.mul_assoc]
        omega
      · cases rF with
        | nil =>
            exact ⟨[], rG, revOut,
              by simp only [step, fstWord_pairWord, List.isEmpty_nil, Bool.true_or, ↓reduceIte],
              hsumF, hleG⟩
        | cons a rFt =>
            cases rG with
            | nil =>
                exact ⟨a :: rFt, [], revOut,
                  by simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    List.isEmpty_nil, Bool.false_or, ↓reduceIte],
                  hsumF, hleG⟩
            | cons b rGt =>
                exact ⟨rFt, rGt, xor a b :: revOut,
                  by simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                    Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
                  by simp only [List.length_cons] at hsumF ⊢; omega,
                  by simp only [List.length_cons] at hleG ⊢; omega⟩)
  have hfold : ∀ (xs rF rG revOut u : Word), rF.length ≤ xs.length →
      xs.foldl (fun a b => step b a u) (pairWord (pairWord rF rG) revOut) =
        pairWord (pairWord (rF.drop (min rF.length rG.length)) (rG.drop (min rF.length rG.length)))
          ((wordXor rF rG).reverse ++ revOut) := by
    intro xs
    induction xs with
    | nil =>
        intro rF rG revOut u h
        have hnil : rF = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp h)
        subst hnil
        simp [wordXor]
    | cons _ xs ih =>
        intro rF rG revOut u h
        cases rF with
        | nil =>
            simp only [List.length_nil, Nat.zero_min, List.drop_zero, wordXor, List.zipWith_nil_left,
              List.reverse_nil, List.nil_append]
            clear h ih
            induction xs with
            | nil => simp [step]
            | cons hd ys ihy =>
                simp only [List.foldl_cons]
                rw [show step hd (pairWord (pairWord [] rG) revOut) u =
                    pairWord (pairWord [] rG) revOut by simp [step]]
                exact ihy
        | cons a rFt =>
            cases rG with
            | nil =>
                simp only [List.length_nil, Nat.min_zero, List.drop_zero, wordXor, List.zipWith_nil_right,
                  List.reverse_nil, List.nil_append]
                clear h ih
                induction xs with
                | nil => simp [step]
                | cons hd ys ihy =>
                    simp only [List.foldl_cons]
                    rw [show step hd (pairWord (pairWord (a :: rFt) []) revOut) u =
                        pairWord (pairWord (a :: rFt) []) revOut by simp [step]]
                    exact ihy
            | cons b rGt =>
                simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                  Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
                rw [ih rFt rGt (xor a b :: revOut) u (Nat.le_of_succ_le_succ (by simpa using h))]
                simp only [wordXor, List.zipWith_cons_cons, List.reverse_cons, List.append_assoc,
                  List.singleton_append, List.length_cons, Nat.succ_min_succ, List.drop_succ_cons]
  exact (core_reverseWord_of (core_snd_of hloop)).of_eq fun u => by
    rw [hfold (f u) (f u) (g u) [] u (Nat.le_refl _), sndWord_pairWord, List.append_nil,
      List.reverse_reverse]

private theorem core_boundedCount {bFn : Word → Word} {P : Word → Nat → Bool}
    (hb : CorePolyTimeFn bFn)
    (hP : CorePolyTimeFn (fun p => [P (fstWord p) (sndWord p).length])) :
    CorePolyTimeFn (fun u => List.replicate ((List.range (bFn u).length).countP (P u)) true) := by
  let step : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord (fstWord acc)
    let idx := sndWord (fstWord acc)
    let cnt := sndWord acc
    if rem.isEmpty then acc
    else pairWord (pairWord rem.tail (true :: idx)) (if P u idx.length then true :: cnt else cnt)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
  have hrem := core_fst_of (core_fst_of hacc)
  have hidx := core_snd_of (core_fst_of hacc)
  have hcnt := core_snd_of hacc
  have hbit : CorePolyTimeFn (fun p => [P (sndWord (sndWord p)) (sndWord (fstWord (fstWord (sndWord p)))).length]) :=
    (core_comp hP (core_pair hu hidx)).of_eq fun p => by simp
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_pair (core_tailW_of hrem) (core_consBit_of hidx true))
        (core_iteBool hbit (core_consBit_of hcnt true) hcnt))).of_eq fun p => by
        dsimp only [step]
        cases fstWord (fstWord (fstWord (sndWord p))) <;> rfl
  rcases hb with ⟨wb⟩
  have hloop := core_loopBits_bounded ⟨wb⟩
    (core_pair (core_pair ⟨wb⟩ (core_const [])) (core_const [])) hstep
    (fun u acc => ∃ rem idx cnt, acc = pairWord (pairWord rem idx) cnt ∧
      rem.length + idx.length = (bFn u).length ∧ cnt.length ≤ idx.length)
    (6 * wb.coeff + 6) wb.deg
    (fun u => ⟨bFn u, [], [], rfl, Nat.add_zero _, Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, idx, cnt, heq, hsum, hcnt_le⟩ => by
      subst heq
      have hbl := wb.len_le u
      have h1pow : 1 ≤ (u.length + 1) ^ wb.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨?_, ?_⟩
      · have hmul : (6 * wb.coeff + 6) * (u.length + 1) ^ wb.deg =
            6 * (wb.coeff * (u.length + 1) ^ wb.deg) + 6 * (u.length + 1) ^ wb.deg := by
          rw [Nat.add_mul, Nat.mul_assoc]
        rw [pairWord_length, pairWord_length, hmul]
        omega
      · cases rem with
        | nil =>
            exact ⟨[], idx, cnt, by simp [step], hsum, hcnt_le⟩
        | cons _ remt =>
            refine ⟨remt, true :: idx, if P u idx.length then true :: cnt else cnt, ?_, ?_, ?_⟩
            · simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            · simp only [List.length_cons] at hsum ⊢; omega
            · split <;> simp only [List.length_cons] <;> omega)
  have hfold : ∀ (xs rem idx cnt u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord (pairWord rem idx) cnt) =
        pairWord (pairWord [] (List.replicate xs.length true ++ idx))
          (List.replicate ((List.range xs.length).countP (fun k => P u (idx.length + k))) true ++ cnt) := by
    intro xs
    induction xs with
    | nil =>
        intro rem idx cnt u h
        have hr : rem = [] := List.eq_nil_of_length_eq_zero h
        subst hr
        simp [List.range_zero]
    | cons _ xs ih =>
        intro rem idx cnt u h
        cases rem with
        | nil => simp at h
        | cons _ remt =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih remt (true :: idx) (if P u idx.length then true :: cnt else cnt) u (Nat.succ.inj h)]
            have hrep : ∀ (k : Nat) (ws : Word),
                List.replicate k true ++ (true :: ws) = List.replicate (k + 1) true ++ ws := by
              intro k ws
              induction k with
              | zero => simp
              | succ k ihk => simp only [List.replicate_succ, List.cons_append, ihk]
            congr 1
            · congr 1
              rw [List.length_cons, hrep]
            · have hfun : (fun x => P u (idx.length + x)) ∘ Nat.succ =
                  fun k => P u (idx.length + 1 + k) := by
                funext k; simp only [Function.comp_def, Nat.add_assoc, Nat.add_comm 1 k]
              cases h0 : P u idx.length
              · simp only [Bool.false_eq_true, ↓reduceIte]
                apply congrArg (fun n => List.replicate n true ++ cnt)
                simp only [List.length_cons, List.range_succ_eq_map, List.countP_cons,
                  List.countP_map, hfun, Nat.add_zero, h0, Bool.false_eq_true, ↓reduceIte]
              · simp only [↓reduceIte]
                rw [hrep]
                apply congrArg (fun n => List.replicate n true ++ cnt)
                simp only [List.length_cons, List.range_succ_eq_map, List.countP_cons,
                  List.countP_map, hfun, Nat.add_zero, h0, ↓reduceIte]
  exact (core_snd_of hloop).of_eq fun u => by
    rw [hfold (bFn u) (bFn u) [] [] u rfl, sndWord_pairWord, List.append_nil]
    simp

/-! ### Section 2: Finite Counting & Skolemization Helpers -/

private theorem filter_len_eq_sum {α : Type} (xs : List α) (P : α → Bool) :
    (xs.filter P).length = (xs.map fun x => if P x then 1 else 0).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      cases h : P a
      · simp [h, ih]
      · simp [h, ih]; omega

private theorem list_sum_comm {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      clear ih
      induction ys with
      | nil => simp
      | cons b bs ihy => simp only [List.map_cons, List.sum_cons]; omega

private theorem sum_map_const_nat {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons _ as ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_map_mul_right_nat {α : Type} (xs : List α) (f : α → Nat) (c : Nat) :
    (xs.map fun u => f u * c).sum = (xs.map f).sum * c := by
  induction xs with
  | nil => simp
  | cons a as ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

private theorem filter_exists_mem_length_le {α β : Type} (rs : List α) (us : List β)
    (P : β → α → Bool) :
    (rs.filter fun r => decide (∃ u ∈ us, P u r = true)).length ≤
      (us.map fun u => (rs.filter fun r => P u r).length).sum := by
  induction us with
  | nil => simp
  | cons a as ih =>
      simp only [List.map_cons, List.sum_cons]
      have hstep : (rs.filter fun r => decide (∃ u ∈ a :: as, P u r = true)).length ≤
          (rs.filter fun r => P a r).length +
            (rs.filter fun r => decide (∃ u ∈ as, P u r = true)).length := by
        clear ih
        induction rs with
        | nil => simp
        | cons r rs _ =>
            simp only [List.filter_cons]
            by_cases hpa : P a r = true <;> by_cases hpas : ∃ u ∈ as, P u r = true
            · have hex : ∃ u ∈ a :: as, P u r = true := ⟨a, List.mem_cons_self, hpa⟩
              rw [decide_eq_true hex, decide_eq_true hpas, hpa]
              simp only [↓reduceIte, List.length_cons]
              omega
            · have hex : ∃ u ∈ a :: as, P u r = true := ⟨a, List.mem_cons_self, hpa⟩
              rw [decide_eq_true hex, decide_eq_false hpas, hpa]
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
              omega
            · have hex : ∃ u ∈ a :: as, P u r = true := by
                obtain ⟨u, hu, hpu⟩ := hpas; exact ⟨u, List.mem_cons_of_mem a hu, hpu⟩
              rw [decide_eq_true hex, decide_eq_true hpas, Bool.eq_false_iff.mpr hpa]
              simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
              omega
            · have hnex : ¬ ∃ u ∈ a :: as, P u r = true := by
                rintro ⟨u, hu, hpu⟩
                rcases List.mem_cons.mp hu with rfl | hu'
                · exact hpa hpu
                · exact hpas ⟨u, hu', hpu⟩
              rw [decide_eq_false hnex, decide_eq_false hpas, Bool.eq_false_iff.mpr hpa]
              simp only [Bool.false_eq_true, ↓reduceIte]
              omega
      omega

private theorem mul_sum_lt_length_mul {α : Type} (xs : List α) (hxs : xs ≠ [])
    (f : α → Nat) (C B : Nat) (h : ∀ a ∈ xs, C * f a < B) :
    C * (xs.map f).sum < xs.length * B := by
  induction xs with
  | nil => contradiction
  | cons a as ih =>
      have ha := h a List.mem_cons_self
      cases as with
      | nil => simpa using ha
      | cons b bs =>
          have ih' := ih (List.cons_ne_nil b bs) (fun u hu => h u (List.mem_cons_of_mem a hu))
          rw [List.map_cons, List.sum_cons, Nat.mul_add, List.length_cons, Nat.succ_mul, Nat.add_comm _ B]
          exact Nat.add_lt_add ha ih'

private theorem two_thirds_of_sixteen_lt {α : Type} (xs : List α) (P : α → Bool)
    (h16 : 16 * (xs.filter fun a => !(P a)).length < xs.length) :
    2 * xs.length ≤ 3 * (xs.filter P).length := by
  have hadd := filter_neg_add_pos xs P
  omega

/-- XORing by a fixed `R`-bit shift `s` preserves filter counts over `wordsOfLen R`. -/
theorem filter_wordsOfLen_wordXor (R : Nat) (s : Word) (hs : s.length = R) (P : Word → Bool) :
    ((wordsOfLen R).filter fun r => P (wordXor r s)).length =
      ((wordsOfLen R).filter P).length := by
  have hnodup := wordsOfLen_nodup R
  rw [← List.toFinset_card_of_nodup (hnodup.filter _),
    ← List.toFinset_card_of_nodup (hnodup.filter P)]
  refine Finset.card_nbij' (fun r => wordXor r s) (fun r => wordXor r s) ?_ ?_ ?_ ?_
  · intro r hr
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] at hr ⊢
    refine ⟨?_, hr.2⟩
    rw [wordXor_length, hr.1, hs, Nat.min_self]
  · intro r hr
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] at hr ⊢
    refine ⟨?_, ?_⟩
    · rw [wordXor_length, hr.1, hs, Nat.min_self]
    · rw [wordXor_idem_right (hr.1.trans hs.symm)]
      exact hr.2
  · intro r hr
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] at hr
    exact wordXor_idem_right (hr.1.trans hs.symm)
  · intro r hr
    rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] at hr
    exact wordXor_idem_right (hr.1.trans hs.symm)

/-- Padding a predicate on `L`-bit prefixes to `M ≥ L` bits scales filter counts by `2^(M - L)`. -/
theorem filter_wordsOfLen_take (L M : Nat) (hLM : L ≤ M) (P : Word → Bool) :
    ((wordsOfLen M).filter fun w => P (w.take L)).length =
      ((wordsOfLen L).filter P).length * 2 ^ (M - L) := by
  have hM : M = L + (M - L) := (Nat.add_sub_cancel' hLM).symm
  conv_lhs => rw [hM, wordsOfLen_add_eq_flatMap L (M - L)]
  rw [filter_len_eq_sum, bt_sum_flatMap_nat]
  have hmap : (wordsOfLen L).map (fun u =>
      (((wordsOfLen (M - L)).map fun v => u ++ v).map
        (fun w => if P (w.take L) then 1 else 0)).sum) =
      (wordsOfLen L).map (fun u => (if P u then 1 else 0) * 2 ^ (M - L)) := by
    refine List.map_congr_left fun u hu => ?_
    have huL : u.length = L := (mem_wordsOfLen_iff L u).mp hu
    have hinner : ((wordsOfLen (M - L)).map fun v => u ++ v).map
        (fun w => if P (w.take L) then 1 else 0) =
        (wordsOfLen (M - L)).map (fun _ => if P u then 1 else 0) := by
      rw [List.map_map]
      refine List.map_congr_left fun v _ => ?_
      simp only [Function.comp_def, List.take_left' huL]
    rw [hinner, sum_map_const_nat, wordsOfLen_length, Nat.mul_comm]
  rw [hmap, sum_map_mul_right_nat, filter_len_eq_sum]

private theorem blockCount_eq_countP_slices (P : Word → Bool) (m : Nat) :
    ∀ (t : Nat) (w : Word),
      blockCount P m t w =
        (List.range t).countP fun j => P ((w.drop (j * m)).take m)
  | 0, _ => by simp [blockCount]
  | t + 1, w => by
      have ih := blockCount_eq_countP_slices P m t (w.drop m)
      rw [blockCount, ih, List.range_succ_eq_map, List.countP_cons, List.countP_map]
      simp only [Function.comp_def, Nat.zero_mul, List.drop_zero]
      have hdrop : (fun j : Nat => P (((w.drop m).drop (j * m)).take m)) =
          (fun j : Nat => P ((w.drop ((j + 1) * m)).take m)) := by
        funext j
        rw [List.drop_drop, show m + j * m = (j + 1) * m by rw [Nat.succ_mul, Nat.add_comm]]
      rw [hdrop]
      cases P (w.take m) <;> simp [Nat.add_comm]

private theorem blockCount_mono {P Q : Word → Bool} (hPQ : ∀ r, P r = true → Q r = true)
    (m : Nat) : ∀ (t : Nat) (w : Word), blockCount P m t w ≤ blockCount Q m t w
  | 0, _ => Nat.le_refl 0
  | t + 1, w => by
      have ih := blockCount_mono hPQ m t (w.drop m)
      dsimp only [blockCount]
      cases hP : P (w.take m)
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; omega
      · simp only [↓reduceIte, hPQ (w.take m) hP, Nat.add_le_add_iff_left]; exact ih

private theorem flatMap_fixed_len_drop_take (stride : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length = stride) →
      ∀ (j : Nat) (hj : j < ws.length),
        ((ws.flatMap id).drop (j * stride)).take stride = ws[j]
  | [], _, _, hj => absurd hj (Nat.not_lt_zero _)
  | w :: rest, hlen, 0, _ => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [Nat.zero_mul, List.drop_zero, List.flatMap_cons, id, List.getElem_cons_zero]
      rw [← hw, List.take_left]
  | w :: rest, hlen, j + 1, hj => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [List.flatMap_cons, id, List.getElem_cons_succ]
      rw [show (j + 1) * stride = stride + j * stride by rw [Nat.succ_mul, Nat.add_comm],
        ← List.drop_drop, ← hw, List.drop_left, hw]
      exact flatMap_fixed_len_drop_take stride rest
        (fun u hu => hlen u (List.mem_cons_of_mem _ hu)) j (Nat.lt_of_succ_lt_succ hj)

private theorem flatMap_fixed_len_length (stride : Nat) :
    ∀ (ws : List Word), (∀ w ∈ ws, w.length = stride) →
      (ws.flatMap id).length = ws.length * stride
  | [], _ => by simp
  | w :: rest, hlen => by
      have hw : w.length = stride := hlen w List.mem_cons_self
      simp only [List.flatMap_cons, id, List.length_append, List.length_cons, hw, Nat.succ_mul,
        Nat.add_comm]
      rw [flatMap_fixed_len_length stride rest (fun u hu => hlen u (List.mem_cons_of_mem _ hu))]

private theorem skolemizeBoundedExists (b B : Nat) (P : Nat → Word → Bool)
    (h : ∀ m < b, ∃ w : Word, w.length ≤ B ∧ P m w = true) :
    ∃ W : Word, W.length = b * (B + 1) ∧
      ∀ m < b, (slotDecode W (B + 1) m).length ≤ B ∧ P m (slotDecode W (B + 1) m) = true := by
  let pick : Nat → Word := fun m =>
    let cands := (List.range (B + 1)).flatMap fun len => allWordsOfLen len
    (cands.find? fun w => P m w).getD []
  have hpick : ∀ m < b, (pick m).length ≤ B ∧ P m (pick m) = true := by
    intro m hm
    obtain ⟨w₀, hw₀, hP₀⟩ := h m hm
    let cands := (List.range (B + 1)).flatMap fun len => allWordsOfLen len
    have hmem : w₀ ∈ cands := List.mem_flatMap.mpr
      ⟨w₀.length, List.mem_range.mpr (by omega), (mem_allWordsOfLen_iff w₀.length w₀).mpr rfl⟩
    cases hf : cands.find? (fun w => P m w) with
    | none =>
        have hfalse := List.find?_eq_none.mp hf w₀ hmem
        exact absurd hP₀ hfalse
    | some w =>
        have hPw := List.find?_some hf
        have hmw := List.mem_of_find?_eq_some hf
        rcases List.mem_flatMap.mp hmw with ⟨len, hlen, hwl⟩
        have hle : w.length ≤ B := by
          have hl := (mem_allWordsOfLen_iff len w).mp hwl
          have hr := List.mem_range.mp hlen
          omega
        exact ⟨by simpa only [pick, cands, hf, Option.getD_some] using hle,
          by simpa only [pick, cands, hf, Option.getD_some] using hPw⟩
  let slots : List Word := (List.range b).map fun m => encodeVarWord (pick m) (B + 1)
  have hslots_len : ∀ s ∈ slots, s.length = B + 1 := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨m, hm, rfl⟩
    exact encodeVarWord_length (pick m) (Nat.lt_succ_of_le (hpick m (List.mem_range.mp hm)).1)
  refine ⟨slots.flatMap id, ?_, fun m hm => ?_⟩
  · rw [flatMap_fixed_len_length (B + 1) slots hslots_len, List.length_map, List.length_range]
  · have hdt := flatMap_fixed_len_drop_take (B + 1) slots hslots_len m (by simp [slots, hm])
    dsimp only [slotDecode]
    rw [hdt]
    simp only [slots, List.getElem_map, List.getElem_range]
    rw [decodeVarWord_encodeVarWord (pick m) (Nat.lt_succ_of_le (hpick m hm).1)]
    exact hpick m hm

/-! ### Section 3: `MAProofSystem`, `AMProofSystem`, and Cook–Reckhow Embeddings -/

open Classical in
/-- **Merlin–Arthur Proof System (`MAProofSystem L`):**
A clocked polynomial-time `BinaryMachine.Program` verifier taking `pairWord (pairWord x π) r`
where Merlin sends proof `π` before Arthur flips `rLen = cr * (|x| + 1)^kr` public coins,
with completeness `≥ 2/3` on `L x = true` and soundness error `≤ 1/3` against all proofs on
`L x = false`. -/
structure MAProofSystem (L : Word → Bool) where
  prog : BinaryMachine.Program
  c : Nat
  k : Nat
  cr : Nat
  kr : Nat
  total : ∀ z : Word, ∃ b : Bool,
    BinaryMachine.evaluate prog z (c * (z.length + 1) ^ k) = some b
  complete : ∀ x : Word, L x = true → ∃ π : Word,
    let rLen := cr * (x.length + 1) ^ kr
    2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
      decide (BinaryMachine.evaluate prog (pairWord (pairWord x π) r)
        (c * ((pairWord (pairWord x π) r).length + 1) ^ k) = some true)).length
  sound : ∀ x : Word, L x = false →
    let rLen := cr * (x.length + 1) ^ kr
    3 * ((wordsOfLen rLen).filter fun r =>
      decide (∃ π : Word,
        BinaryMachine.evaluate prog (pairWord (pairWord x π) r)
          (c * ((pairWord (pairWord x π) r).length + 1) ^ k) = some true)).length ≤ 2 ^ rLen

/-- Arthur's coin length for input `x` under `MAProofSystem M`. -/
def MAProofSystem.rLen {L : Word → Bool} (M : MAProofSystem L) (x : Word) : Nat :=
  M.cr * (x.length + 1) ^ M.kr

/-- Boolean acceptance of `MAProofSystem M` on input `x`, Merlin proof `π`, and coins `r`. -/
def MAProofSystem.accepts {L : Word → Bool} (M : MAProofSystem L) (x π r : Word) : Bool :=
  (BinaryMachine.evaluate M.prog (pairWord (pairWord x π) r)
    (M.c * ((pairWord (pairWord x π) r).length + 1) ^ M.k) == some true)

/-- Raw packed acceptance of `M` on `z = pairWord (pairWord x π) r`. -/
def MAProofSystem.acceptsRaw {L : Word → Bool} (M : MAProofSystem L) (z : Word) : Bool :=
  (BinaryMachine.evaluate M.prog z (M.c * (z.length + 1) ^ M.k) == some true)

/-- Equivalence between `M.accepts x π r` and raw evaluation on `pairWord (pairWord x π) r`. -/
theorem MAProofSystem.accepts_eq_raw {L : Word → Bool} (M : MAProofSystem L) (x π r : Word) :
    M.accepts x π r = M.acceptsRaw (pairWord (pairWord x π) r) := rfl

/-- Raw acceptance of `MAProofSystem M` is computable in `CorePolyTimeFn`. -/
theorem MAProofSystem.core_acceptsRaw {L : Word → Bool} (M : MAProofSystem L) :
    CorePolyTimeFn (fun z => [M.acceptsRaw z]) := by
  refine (inBM_P_iff_corePolyTimeFn_singleton _).mp
    ((inBM_P_iff_satInP _).mpr ⟨M.prog, M.c, M.k, fun z => ?_⟩)
  obtain ⟨b, hb⟩ := M.total z
  simp only [MAProofSystem.acceptsRaw, hb]
  cases b <;> rfl

/-- Polynomial proof-size bound for an `MAProofSystem L` (Merlin proof `|π| ≤ cw * (|x| + 1)^kw`). -/
def PolyBoundedMAProofs {L : Word → Bool} (M : MAProofSystem L) : Prop :=
  ∃ cw kw : Nat, ∀ x : Word, L x = true →
    ∃ π : Word, π.length ≤ cw * (x.length + 1) ^ kw ∧
      2 * 2 ^ (M.rLen x) ≤ 3 * ((wordsOfLen (M.rLen x)).filter fun r => M.accepts x π r).length

/-- Perfect completeness (`= 1`) with polynomial proof-size bound for an `MAProofSystem L`. -/
def PerfectCompletenessMA {L : Word → Bool} (M : MAProofSystem L) : Prop :=
  ∃ cw kw : Nat, ∀ x : Word, L x = true →
    ∃ π : Word, π.length ≤ cw * (x.length + 1) ^ kw ∧
      ∀ r ∈ wordsOfLen (M.rLen x), M.accepts x π r = true

/-- **Deterministic Cook–Reckhow Embedding (`cookReckhow_to_maProofSystem`):**
Every deterministic `ClockedVerifierFor L` (including `CookReckhowVerifier` for `coSatWord` and
`CookReckhowSystem` for `unSatWord`) embeds into an `MAProofSystem L` with `cr = 0, kr = 0`,
perfect completeness `= 1`, soundness error `0`, and preservation of `PolyBoundedFor`. -/
theorem cookReckhow_to_maProofSystem {L : Word → Bool} (V : ClockedVerifierFor L) :
    ∃ M : MAProofSystem L,
      M.cr = 0 ∧ M.kr = 0 ∧
      (PolyBoundedFor V → PolyBoundedMAProofs M ∧ PerfectCompletenessMA M) := by
  let R0 : Word → Bool := fun w =>
    (BinaryMachine.evaluate V.prog w (V.c * (w.length + 1) ^ V.k) == some true)
  have hR0 : CorePolyTimeFn (fun w => [R0 w]) := by
    refine (inBM_P_iff_corePolyTimeFn_singleton R0).mp
      ((inBM_P_iff_satInP R0).mpr ⟨V.prog, V.c, V.k, fun w => ?_⟩)
    obtain ⟨b, hb⟩ := V.total w
    simp only [R0, hb]
    cases b <;> rfl
  let R : Word → Bool := fun z => R0 (pairWord (fstWord (fstWord z)) (sndWord (fstWord z)))
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    core_comp hR0 (core_pair (core_fst_of core_fst) (core_snd_of core_fst))
  obtain ⟨prog, c, k, hprog⟩ := (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  have hR_pair : ∀ x π r : Word, R (pairWord (pairWord x π) r) = V.accepts x π := by
    intro x π r
    dsimp only [R, R0]
    rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, pairWord_eq_pairProof]
    rfl
  let M : MAProofSystem L :=
    { prog := prog
      c := c
      k := k
      cr := 0
      kr := 0
      total := fun z => ⟨R z, hprog z⟩
      complete := fun x hx => by
        obtain ⟨π, hπ⟩ := V.accepts_complete hx
        refine ⟨π, ?_⟩
        have hev : BinaryMachine.evaluate prog (pairWord (pairWord x π) [])
            (c * ((pairWord (pairWord x π) []).length + 1) ^ k) = some true := by
          rw [hprog, hR_pair, hπ]
        simp only [Nat.zero_mul, Nat.pow_zero, wordsOfLen, List.filter_cons, decide_eq_true_eq,
          hev, ↓reduceIte, List.filter_nil, List.length_singleton]
        decide
      sound := fun x hx => by
        have hfalse : ¬∃ π, BinaryMachine.evaluate prog (pairWord (pairWord x π) [])
            (c * ((pairWord (pairWord x π) []).length + 1) ^ k) = some true := by
          rintro ⟨π, hπ⟩
          rw [hprog, hR_pair] at hπ
          have hacc : V.accepts x π = true := Option.some.inj hπ
          have ht := V.accepts_sound hacc
          rw [hx] at ht
          cases ht
        simp only [Nat.zero_mul, Nat.pow_zero, wordsOfLen, List.filter_cons, decide_eq_true_eq,
          hfalse, ↓reduceIte, List.filter_nil, List.length_nil]
        decide }
  refine ⟨M, rfl, rfl, fun hpb => ?_⟩
  obtain ⟨cw, kw, hpb⟩ := hpb
  have hpf : ∀ x : Word, L x = true → ∃ π : Word, π.length ≤ cw * (x.length + 1) ^ kw ∧
      ∀ r ∈ wordsOfLen (M.rLen x), M.accepts x π r = true := by
    intro x hx
    obtain ⟨π, hlen, hacc⟩ := hpb x hx
    refine ⟨π, hlen, fun r hr => ?_⟩
    have hrnil : r = [] := (mem_wordsOfLen_iff 0 r).mp (by simpa [MAProofSystem.rLen, M] using hr) |>
      List.eq_nil_of_length_eq_zero
    subst hrnil
    change (BinaryMachine.evaluate prog (pairWord (pairWord x π) []) _ == some true) = true
    rw [hprog, hR_pair, hacc]
    rfl
  refine ⟨⟨cw, kw, fun x hx => ?_⟩, ⟨cw, kw, hpf⟩⟩
  obtain ⟨π, hlen, hall⟩ := hpf x hx
  have hr0 : M.rLen x = 0 := by simp [MAProofSystem.rLen, M]
  refine ⟨π, hlen, ?_⟩
  rw [hr0]
  have hr_empty := hall [] (by simp [hr0, wordsOfLen])
  simp only [wordsOfLen, List.filter_cons, hr_empty, ↓reduceIte, List.filter_nil,
    List.length_singleton]
  decide

open Classical in
/-- **Arthur–Merlin Interactive Proof System (`AMProofSystem L`):**
A clocked polynomial-time `BinaryMachine.Program` verifier taking `pairWord (pairWord x r) π`
where Arthur sends `rLen = cr * (|x| + 1)^kr` public coins BEFORE Merlin replies with `π`,
with completeness `≥ 2/3` and soundness `≤ 1/3` over `wordsOfLen rLen`. -/
structure AMProofSystem (L : Word → Bool) where
  prog : BinaryMachine.Program
  c : Nat
  k : Nat
  cr : Nat
  kr : Nat
  total : ∀ z : Word, ∃ b : Bool,
    BinaryMachine.evaluate prog z (c * (z.length + 1) ^ k) = some b
  complete : ∀ x : Word, L x = true →
    let rLen := cr * (x.length + 1) ^ kr
    2 * 2 ^ rLen ≤ 3 * ((wordsOfLen rLen).filter fun r =>
      decide (∃ π : Word,
        BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
          (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length
  sound : ∀ x : Word, L x = false →
    let rLen := cr * (x.length + 1) ^ kr
    3 * ((wordsOfLen rLen).filter fun r =>
      decide (∃ π : Word,
        BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
          (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length ≤ 2 ^ rLen

/-- Arthur's coin length for input `x` under `AMProofSystem A`. -/
def AMProofSystem.rLen {L : Word → Bool} (A : AMProofSystem L) (x : Word) : Nat :=
  A.cr * (x.length + 1) ^ A.kr

/-- Boolean acceptance of `AMProofSystem A` on input `x`, Arthur coins `r`, and Merlin proof `π`. -/
def AMProofSystem.accepts {L : Word → Bool} (A : AMProofSystem L) (x r π : Word) : Bool :=
  (BinaryMachine.evaluate A.prog (pairWord (pairWord x r) π)
    (A.c * ((pairWord (pairWord x r) π).length + 1) ^ A.k) == some true)

open Classical in
/-- Polynomial proof-size bound for an `AMProofSystem L`. -/
def PolyBoundedAMProofs {L : Word → Bool} (A : AMProofSystem L) : Prop :=
  ∃ cw kw : Nat, ∀ x : Word, L x = true →
    2 * 2 ^ (A.rLen x) ≤ 3 * ((wordsOfLen (A.rLen x)).filter fun r =>
      decide (∃ π : Word, π.length ≤ cw * (x.length + 1) ^ kw ∧ A.accepts x r π = true)).length

private theorem filter_len_le_of_imp {α : Type} (xs : List α) {p q : α → Bool}
    (h : ∀ a ∈ xs, p a = true → q a = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      have iha := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
      cases hp : p a <;> cases hq : q a <;> simp [hp, hq] <;>
        first | omega | exact absurd (h a List.mem_cons_self hp) (by rw [hq]; decide)

/-- **Merlin–Arthur embeds into Arthur–Merlin (`MA ⊆ AM`):**
Every `MAProofSystem L` converts into an `AMProofSystem L` preserving polynomial proof bounds. -/
theorem maProofSystem_to_amProofSystem {L : Word → Bool} (M : MAProofSystem L) :
    ∃ A : AMProofSystem L, PolyBoundedMAProofs M → PolyBoundedAMProofs A := by
  classical
  let R : Word → Bool := fun z =>
    M.accepts (fstWord (fstWord z)) (sndWord z) (sndWord (fstWord z))
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    core_comp M.core_acceptsRaw
      (core_pair (core_pair (core_fst_of core_fst) core_snd) (core_snd_of core_fst))
  obtain ⟨prog, c, k, hprog⟩ := (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  have hR_pair : ∀ x r π : Word, R (pairWord (pairWord x r) π) = M.accepts x π r := by
    intro x r π
    dsimp only [R]
    rw [fstWord_pairWord, fstWord_pairWord, sndWord_pairWord, sndWord_pairWord]
  let A : AMProofSystem L :=
    { prog := prog
      c := c
      k := k
      cr := M.cr
      kr := M.kr
      total := fun z => ⟨R z, hprog z⟩
      complete := fun x hx => by
        obtain ⟨π, hπ⟩ := M.complete x hx
        refine Nat.le_trans hπ (Nat.mul_le_mul_left 3 (filter_len_le_of_imp _ fun r _ hr => ?_))
        rw [decide_eq_true_eq] at hr ⊢
        refine ⟨π, ?_⟩
        rw [hprog, hR_pair]
        simpa [MAProofSystem.accepts] using hr
      sound := fun x hx => by
        dsimp only
        have hs := M.sound x hx
        have heq : (wordsOfLen (M.cr * (x.length + 1) ^ M.kr)).filter (fun r =>
            decide (∃ π, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
              (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)) =
            (wordsOfLen (M.cr * (x.length + 1) ^ M.kr)).filter (fun r =>
              decide (∃ π, BinaryMachine.evaluate M.prog (pairWord (pairWord x π) r)
                (M.c * ((pairWord (pairWord x π) r).length + 1) ^ M.k) = some true)) := by
          refine List.filter_congr fun r _ => Bool.eq_iff_iff.mpr ?_
          simp only [decide_eq_true_eq, hprog, hR_pair, Option.some.injEq,
            MAProofSystem.accepts, beq_iff_eq]
        rw [heq]
        exact hs }
  refine ⟨A, fun ⟨cw, kw, hpb⟩ => ⟨cw, kw, fun x hx => ?_⟩⟩
  obtain ⟨π, hlen, hπ⟩ := hpb x hx
  refine Nat.le_trans hπ (Nat.mul_le_mul_left 3 (filter_len_le_of_imp _ fun r _ hr => ?_))
  rw [decide_eq_true_eq]
  refine ⟨π, hlen, ?_⟩
  change (BinaryMachine.evaluate prog (pairWord (pairWord x r) π) _ == some true) = true
  rw [hprog, hR_pair, hr]
  rfl

/-! ### Section 4: Parallel Soundness Amplification for `MA` and `AM` -/

private theorem maAccepts_eq_true_iff {L : Word → Bool} (M : MAProofSystem L) (x π r : Word) :
    M.accepts x π r = true ↔
      BinaryMachine.evaluate M.prog (pairWord (pairWord x π) r)
        (M.c * ((pairWord (pairWord x π) r).length + 1) ^ M.k) = some true :=
  beq_iff_eq

private theorem amAccepts_eq_true_iff {L : Word → Bool} (A : AMProofSystem L) (x r π : Word) :
    A.accepts x r π = true ↔
      BinaryMachine.evaluate A.prog (pairWord (pairWord x r) π)
        (A.c * ((pairWord (pairWord x r) π).length + 1) ^ A.k) = some true :=
  beq_iff_eq

/-- Raw packed acceptance of `AMProofSystem A` on `z = pairWord (pairWord x r) π`. -/
def AMProofSystem.acceptsRaw {L : Word → Bool} (A : AMProofSystem L) (z : Word) : Bool :=
  (BinaryMachine.evaluate A.prog z (A.c * (z.length + 1) ^ A.k) == some true)

/-- Equivalence between `A.accepts x r π` and raw evaluation on `pairWord (pairWord x r) π`. -/
theorem AMProofSystem.accepts_eq_raw {L : Word → Bool} (A : AMProofSystem L) (x r π : Word) :
    A.accepts x r π = A.acceptsRaw (pairWord (pairWord x r) π) := rfl

/-- Raw acceptance of `AMProofSystem A` is computable in `CorePolyTimeFn`. -/
theorem AMProofSystem.core_acceptsRaw {L : Word → Bool} (A : AMProofSystem L) :
    CorePolyTimeFn (fun z => [A.acceptsRaw z]) := by
  refine (inBM_P_iff_corePolyTimeFn_singleton _).mp
    ((inBM_P_iff_satInP _).mpr ⟨A.prog, A.c, A.k, fun z => ?_⟩)
  obtain ⟨b, hb⟩ := A.total z
  simp only [AMProofSystem.acceptsRaw, hb]
  cases b <;> rfl

private theorem drop_take_add (a b : Nat) : ∀ w : Word, (w.take (a + b)).drop a = (w.drop a).take b := by
  induction a with
  | zero => intro w; simp
  | succ a ih =>
      intro w
      cases w with
      | nil => simp
      | cons _ tl =>
          rw [Nat.succ_add, List.take_succ_cons, List.drop_succ_cons, List.drop_succ_cons]
          exact ih tl

private theorem blockCount_take_mul (P : Word → Bool) (m : Nat) :
    ∀ (t : Nat) (w : Word), blockCount P m t (w.take (t * m)) = blockCount P m t w
  | 0, _ => rfl
  | t + 1, w => by
      have hm : m ≤ (t + 1) * m := by rw [Nat.succ_mul]; omega
      have hsucc : (t + 1) * m = m + t * m := by rw [Nat.succ_mul, Nat.add_comm]
      have htake : (w.take ((t + 1) * m)).take m = w.take m := by
        rw [List.take_take, Nat.min_eq_left hm]
      have hdrop : (w.take ((t + 1) * m)).drop m = (w.drop m).take (t * m) := by
        rw [hsucc, drop_take_add]
      dsimp only [blockCount]
      rw [htake, hdrop, blockCount_take_mul P m t (w.drop m)]

private theorem exp_base_ineq (n : Nat) :
    2 ^ (n + 4) * 16 ^ (8 * (n + 4)) < 18 ^ (8 * (n + 4)) := by
  have h0 : 2 * 8 ^ 8 < 9 ^ 8 := by decide
  have h1 : 2 ^ (n + 4) * (8 ^ 8) ^ (n + 4) < (9 ^ 8) ^ (n + 4) := by
    rw [← Nat.mul_pow]
    exact Nat.pow_lt_pow_left h0 (Nat.succ_ne_zero _)
  have h2pow : 0 < (2 ^ 8) ^ (n + 4) := Nat.pow_pos (Nat.pow_pos (by decide))
  calc 2 ^ (n + 4) * 16 ^ (8 * (n + 4))
      = 2 ^ (n + 4) * ((2 * 8) ^ 8) ^ (n + 4) := by rw [Nat.pow_mul]
    _ = (2 ^ (n + 4) * (8 ^ 8) ^ (n + 4)) * (2 ^ 8) ^ (n + 4) := by
          rw [Nat.mul_pow, Nat.mul_pow]; ring
    _ < (9 ^ 8) ^ (n + 4) * (2 ^ 8) ^ (n + 4) := Nat.mul_lt_mul_of_pos_right h1 h2pow
    _ = 18 ^ (8 * (n + 4)) := by rw [← Nat.mul_pow, ← Nat.mul_pow, Nat.pow_mul]

/-- Exponential decay `(16 / 18) ^ s` of majority failure over `2 * s` blocks. -/
theorem ma_soundness_error_exp_decay (P : Word → Bool) (m s : Nat)
    (hfrac : 3 * ((wordsOfLen m).filter P).length ≤ 2 ^ m) :
    18 ^ s * ((wordsOfLen (2 * s * m)).filter fun w => decide (s ≤ blockCount P m (2 * s) w)).length ≤
      16 ^ s * 2 ^ (2 * s * m) :=
  blockCount_expMoment_ub P m s hfrac

/-- Majority over `2 * 8 * (t + 4)` independent trials pushes error below `2 ^ (-(t + 4))`. -/
theorem exp_error_lt_two_pow_sub (P : Word → Bool) (m t : Nat)
    (hfrac : 3 * ((wordsOfLen m).filter P).length ≤ 2 ^ m) :
    let s := 8 * (t + 4)
    2 ^ (t + 4) * ((wordsOfLen (2 * s * m)).filter fun w => decide (s ≤ blockCount P m (2 * s) w)).length <
      2 ^ (2 * s * m) := by
  intro s
  have hmom := blockCount_expMoment_ub P m s hfrac
  have hbase := exp_base_ineq t
  have h18pos : 0 < 18 ^ s := Nat.pow_pos (by decide)
  refine Nat.lt_of_mul_lt_mul_left (a := 18 ^ s) ?_
  calc 18 ^ s * (2 ^ (t + 4) *
          ((wordsOfLen (2 * s * m)).filter fun w => decide (s ≤ blockCount P m (2 * s) w)).length)
      = 2 ^ (t + 4) * (18 ^ s *
          ((wordsOfLen (2 * s * m)).filter fun w => decide (s ≤ blockCount P m (2 * s) w)).length) := by
          ring
    _ ≤ 2 ^ (t + 4) * (16 ^ s * 2 ^ (2 * s * m)) := Nat.mul_le_mul_left _ hmom
    _ = (2 ^ (t + 4) * 16 ^ s) * 2 ^ (2 * s * m) := by ring
    _ < 18 ^ s * 2 ^ (2 * s * m) := Nat.mul_lt_mul_of_pos_right hbase (Nat.two_pow_pos _)

/-- Padded version of `exp_error_lt_two_pow_sub` when only the prefix of length `2 * s * m ≤ R` is used. -/
theorem padded_block_error_lt_two_pow_sub (P : Word → Bool) (m t R : Nat)
    (hR : 2 * (8 * (t + 4)) * m ≤ R)
    (hfrac : 3 * ((wordsOfLen m).filter P).length ≤ 2 ^ m) :
    let s := 8 * (t + 4)
    2 ^ (t + 4) * ((wordsOfLen R).filter fun w =>
      decide (s ≤ blockCount P m (2 * s) (w.take (2 * s * m)))).length < 2 ^ R := by
  intro s
  have htake := filter_wordsOfLen_take (2 * s * m) R hR
    (fun u => decide (s ≤ blockCount P m (2 * s) u))
  have hR_eq : 2 ^ R = 2 ^ (2 * s * m) * 2 ^ (R - 2 * s * m) := by
    rw [← Nat.pow_add, Nat.add_sub_cancel' hR]
  rw [htake, hR_eq, ← Nat.mul_assoc]
  exact Nat.mul_lt_mul_of_pos_right (exp_error_lt_two_pow_sub P m t hfrac) (Nat.two_pow_pos _)

/-- Conjunction across `t` consecutive `m`-bit slices. -/
def blockAll (P : Word → Bool) (m : Nat) : Nat → Word → Bool
  | 0, _ => true
  | t + 1, w => P (w.take m) && blockAll P m t (w.drop m)

private theorem blockAll_eq_true_iff (P : Word → Bool) (m : Nat) :
    ∀ (t : Nat) (w : Word),
      blockAll P m t w = true ↔ ∀ j < t, P ((w.drop (j * m)).take m) = true
  | 0, _ => by simp [blockAll]
  | t + 1, w => by
      dsimp only [blockAll]
      rw [Bool.and_eq_true, blockAll_eq_true_iff P m t (w.drop m)]
      constructor
      · rintro ⟨h0, hrest⟩ j hj
        cases j with
        | zero => simpa using h0
        | succ j =>
            have hdrop : (w.drop m).drop (j * m) = w.drop ((j + 1) * m) := by
              rw [List.drop_drop, show m + j * m = (j + 1) * m by rw [Nat.succ_mul, Nat.add_comm]]
            rw [← hdrop]
            exact hrest j (Nat.lt_of_succ_lt_succ hj)
      · intro h
        refine ⟨by simpa using h 0 (Nat.succ_pos _), fun j hj => ?_⟩
        rw [List.drop_drop, show m + j * m = (j + 1) * m by rw [Nat.succ_mul, Nat.add_comm]]
        exact h (j + 1) (Nat.succ_lt_succ hj)

/-- Exact product cardinality for `blockAll` over `wordsOfLen (t * m)`. -/
theorem filter_wordsOfLen_blockAll (P : Word → Bool) (m : Nat) :
    ∀ t : Nat, ((wordsOfLen (t * m)).filter fun w => blockAll P m t w).length =
      ((wordsOfLen m).filter P).length ^ t
  | 0 => by simp [wordsOfLen, blockAll]
  | t + 1 => by
      have hmul : (t + 1) * m = m + t * m := by rw [Nat.succ_mul, Nat.add_comm]
      rw [hmul, wordsOfLen_add_eq_flatMap m (t * m), filter_len_eq_sum, bt_sum_flatMap_nat]
      have hmap : (wordsOfLen m).map (fun u =>
          (((wordsOfLen (t * m)).map fun v => u ++ v).map
            (fun w => if blockAll P m (t + 1) w = true then 1 else 0)).sum) =
          (wordsOfLen m).map (fun u =>
            (if P u = true then 1 else 0) * ((wordsOfLen m).filter P).length ^ t) := by
        refine List.map_congr_left fun u hu => ?_
        have huM : u.length = m := (mem_wordsOfLen_iff m u).mp hu
        have hinner : ((wordsOfLen (t * m)).map fun v => u ++ v).map
            (fun w => if blockAll P m (t + 1) w = true then 1 else 0) =
            (wordsOfLen (t * m)).map (fun v =>
              if P u = true then if blockAll P m t v = true then 1 else 0 else 0) := by
          rw [List.map_map]
          refine List.map_congr_left fun v _ => ?_
          simp only [Function.comp_def, blockAll, List.take_left' huM, List.drop_left' huM]
          cases P u
          · simp
          · simp
        rw [hinner]
        cases P u
        · simp
        · simp only [↓reduceIte, one_mul, ← filter_len_eq_sum, filter_wordsOfLen_blockAll P m t]
      rw [hmap, sum_map_mul_right_nat, ← filter_len_eq_sum, Nat.pow_succ']

open Classical in
/-- **Soundness Amplification for Perfect-Completeness `MAProofSystem`:**
Repeating `t ≥ 1` times with conjunction shrinks soundness error from `≤ 1 / 3` to `≤ (1 / 3) ^ t`
while preserving completeness `= 1` and polynomial proof bounds. -/
theorem ma_perfect_completeness_and_amp {L : Word → Bool} (M : MAProofSystem L)
    (hperf : PerfectCompletenessMA M) (t : Nat) (ht : 1 ≤ t) :
    ∃ M' : MAProofSystem L,
      PerfectCompletenessMA M' ∧
      ∀ x : Word, L x = false →
        3 ^ t * ((wordsOfLen (M'.rLen x)).filter fun r =>
          decide (∃ π : Word, M'.accepts x π r = true)).length ≤ 2 ^ (M'.rLen x) := by
  let mFn : Word → Word := fun u => List.replicate (M.cr * ((fstWord (fstWord u)).length + 1) ^ M.kr) true
  have hmFn : CorePolyTimeFn mFn := core_polyUnary M.cr M.kr (core_fst_of core_fst)
  let tFn : Word → Word := fun _ => List.replicate t true
  have htFn : CorePolyTimeFn tFn := core_const (List.replicate t true)
  let sliceAcc : Word → Nat → Bool := fun u j =>
    M.accepts (fstWord (fstWord u)) (sndWord (fstWord u))
      (((sndWord u).drop (j * (mFn u).length)).take (mFn u).length)
  have hsliceAcc : CorePolyTimeFn (fun p => [sliceAcc (fstWord p) (sndWord p).length]) := by
    have hrSlice : CorePolyTimeFn (fun p =>
        (((sndWord (fstWord p)).drop ((sndWord p).length * (mFn (fstWord p)).length)).take
          (mFn (fstWord p)).length)) :=
      (core_take (core_drop (core_snd_of core_fst) (core_unaryLenMul core_snd (core_comp hmFn core_fst)))
        (core_comp hmFn core_fst)).of_eq fun p => by simp only [List.length_replicate]
    exact (core_comp M.core_acceptsRaw
      (core_pair (core_pair (core_fst_of (core_fst_of core_fst))
        (core_snd_of (core_fst_of core_fst))) hrSlice)).of_eq fun p => by
      simp [sliceAcc, MAProofSystem.accepts, MAProofSystem.acceptsRaw]
  let R : Word → Bool := fun u =>
    decide (t ≤ ((List.range (tFn u).length).countP (sliceAcc u)))
  have hR : CorePolyTimeFn (fun u => [R u]) :=
    (core_unaryLenLe htFn (core_boundedCount htFn hsliceAcc)).of_eq fun u => by
      dsimp only [R]; simp only [tFn, List.length_replicate]
  obtain ⟨prog, c, k, hprog⟩ := (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  have hR_pair : ∀ x π r : Word,
      R (pairWord (pairWord x π) r) = blockAll (fun rk => M.accepts x π rk) (M.rLen x) t r := by
    intro x π r
    apply Bool.eq_iff_iff.mpr
    have hrange : ∀ p : Nat → Bool, (t ≤ (List.range t).countP p) ↔ ∀ j < t, p j = true := by
      intro p
      constructor
      · intro hge
        have hlen : (List.range t).length ≤ (List.range t).countP p := by simpa using hge
        have hall := List.countP_eq_length.mp (Nat.le_antisymm List.countP_le_length hlen)
        intro j hj
        exact hall j (List.mem_range.mpr hj)
      · intro hall
        have heq := List.countP_eq_length.mpr fun j hj => hall j (List.mem_range.mp hj)
        simp [heq]
    simp only [R, tFn, List.length_replicate, decide_eq_true_eq, hrange]
    rw [blockAll_eq_true_iff]
    refine forall_congr' fun j => imp_congr_right fun _ => ?_
    simp only [sliceAcc, fstWord_pairWord, sndWord_pairWord, mFn, List.length_replicate,
      MAProofSystem.rLen]
  obtain ⟨cw, kw, hpf⟩ := hperf
  have hcomplete_all : ∀ x : Word, L x = true → ∃ π : Word, π.length ≤ cw * (x.length + 1) ^ kw ∧
      ∀ r ∈ wordsOfLen (t * M.cr * (x.length + 1) ^ M.kr),
        R (pairWord (pairWord x π) r) = true := by
    intro x hx
    obtain ⟨π, hlen, hall⟩ := hpf x hx
    refine ⟨π, hlen, fun r hr => ?_⟩
    rw [hR_pair, blockAll_eq_true_iff]
    intro j hj
    apply hall
    have hrl : r.length = t * M.cr * (x.length + 1) ^ M.kr := (mem_wordsOfLen_iff _ r).mp hr
    rw [mem_wordsOfLen_iff, List.length_take, List.length_drop, MAProofSystem.rLen]
    have hj1 : j + 1 ≤ t := hj
    have hmul : j * (M.cr * (x.length + 1) ^ M.kr) + M.cr * (x.length + 1) ^ M.kr ≤
        t * M.cr * (x.length + 1) ^ M.kr := by
      calc j * (M.cr * (x.length + 1) ^ M.kr) + M.cr * (x.length + 1) ^ M.kr
          = (j + 1) * (M.cr * (x.length + 1) ^ M.kr) := by rw [Nat.succ_mul]
        _ ≤ t * (M.cr * (x.length + 1) ^ M.kr) := Nat.mul_le_mul_right _ hj1
        _ = t * M.cr * (x.length + 1) ^ M.kr := by ring
    omega
  have h3_le : 3 ≤ 3 ^ t := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 1 ≤ 3) ht
  let M' : MAProofSystem L :=
    { prog := prog
      c := c
      k := k
      cr := t * M.cr
      kr := M.kr
      total := fun z => ⟨R z, hprog z⟩
      complete := fun x hx => by
        dsimp only
        obtain ⟨π, _, hall⟩ := hcomplete_all x hx
        refine ⟨π, ?_⟩
        have hfilt : (wordsOfLen (t * M.cr * (x.length + 1) ^ M.kr)).filter (fun r =>
            decide (BinaryMachine.evaluate prog (pairWord (pairWord x π) r)
              (c * ((pairWord (pairWord x π) r).length + 1) ^ k) = some true)) =
            wordsOfLen (t * M.cr * (x.length + 1) ^ M.kr) := by
          rw [List.filter_eq_self]
          intro r hr
          simp only [decide_eq_true_eq, hprog]
          exact congrArg some (hall r hr)
        rw [hfilt, wordsOfLen_length]
        omega
      sound := fun x hx => by
        dsimp only
        have hmul : (t * M.cr * (x.length + 1) ^ M.kr) = t * M.rLen x := by
          simp [MAProofSystem.rLen, Nat.mul_assoc]
        have hsnd_base := M.sound x hx
        let B : Word → Bool := fun rk =>
          decide (∃ π : Word, M.accepts x π rk = true)
        have hB_frac : 3 * ((wordsOfLen (M.rLen x)).filter B).length ≤ 2 ^ M.rLen x := by
          simpa only [B, MAProofSystem.accepts, MAProofSystem.rLen, beq_iff_eq] using hsnd_base
        have hsub : ((wordsOfLen (t * M.rLen x)).filter fun r =>
            decide (∃ π : Word, BinaryMachine.evaluate prog (pairWord (pairWord x π) r)
              (c * ((pairWord (pairWord x π) r).length + 1) ^ k) = some true)).length ≤
            ((wordsOfLen (t * M.rLen x)).filter fun r => blockAll B (M.rLen x) t r).length := by
          refine filter_len_le_of_imp _ fun r _ hr => ?_
          rw [decide_eq_true_eq] at hr
          obtain ⟨π, hπ⟩ := hr
          rw [hprog, Option.some.injEq, hR_pair, blockAll_eq_true_iff] at hπ
          rw [blockAll_eq_true_iff]
          intro j hj
          rw [decide_eq_true_eq]
          exact ⟨π, hπ j hj⟩
        have hpow : 3 ^ t * ((wordsOfLen (t * M.rLen x)).filter fun r =>
            blockAll B (M.rLen x) t r).length ≤ 2 ^ (t * M.rLen x) := by
          rw [filter_wordsOfLen_blockAll B (M.rLen x) t, ← Nat.mul_pow, Nat.pow_mul']
          exact Nat.pow_le_pow_left hB_frac t
        rw [hmul]
        calc 3 * _ ≤ 3 ^ t * _ := Nat.mul_le_mul_right _ h3_le
          _ ≤ 3 ^ t * _ := Nat.mul_le_mul_left _ hsub
          _ ≤ 2 ^ (t * M.rLen x) := hpow }
  refine ⟨M', ⟨cw, kw, fun x hx => ?_⟩, fun x hx => ?_⟩
  · obtain ⟨π, hlen, hall⟩ := hcomplete_all x hx
    refine ⟨π, hlen, fun r hr => ?_⟩
    change (BinaryMachine.evaluate prog (pairWord (pairWord x π) r) _ == some true) = true
    rw [hprog, hall r hr]; rfl
  · have hmul : (M'.rLen x) = t * M.rLen x := by
      simp [MAProofSystem.rLen, M', Nat.mul_assoc]
    have hsnd_base := M.sound x hx
    let B : Word → Bool := fun rk => decide (∃ π : Word, M.accepts x π rk = true)
    have hB_frac : 3 * ((wordsOfLen (M.rLen x)).filter B).length ≤ 2 ^ M.rLen x := by
      simpa only [B, MAProofSystem.accepts, MAProofSystem.rLen, beq_iff_eq] using hsnd_base
    have hsub : ((wordsOfLen (t * M.rLen x)).filter fun r =>
        decide (∃ π : Word, M'.accepts x π r = true)).length ≤
        ((wordsOfLen (t * M.rLen x)).filter fun r => blockAll B (M.rLen x) t r).length := by
      refine filter_len_le_of_imp _ fun r _ hr => ?_
      rw [decide_eq_true_eq] at hr
      obtain ⟨π, hπ⟩ := hr
      have hπ' : R (pairWord (pairWord x π) r) = true := by
        dsimp only [M', MAProofSystem.accepts] at hπ
        rw [beq_iff_eq, hprog, Option.some.injEq] at hπ
        exact hπ
      rw [hR_pair, blockAll_eq_true_iff] at hπ'
      rw [blockAll_eq_true_iff]
      intro j hj
      rw [decide_eq_true_eq]
      exact ⟨π, hπ' j hj⟩
    have hpow : 3 ^ t * ((wordsOfLen (t * M.rLen x)).filter fun r =>
        blockAll B (M.rLen x) t r).length ≤ 2 ^ (t * M.rLen x) := by
      rw [filter_wordsOfLen_blockAll B (M.rLen x) t, ← Nat.mul_pow, Nat.pow_mul']
      exact Nat.pow_le_pow_left hB_frac t
    rw [hmul]
    exact (Nat.mul_le_mul_left (3 ^ t) hsub).trans hpow

private theorem two_mul_eight_poly_le (cAmp kAmp cr kr n : Nat) :
    2 * (8 * (cAmp * (n + 1) ^ kAmp + 4)) * (cr * (n + 1) ^ kr) ≤
      (16 * (cAmp + 4) * cr) * (n + 1) ^ (kAmp + kr) := by
  have h1 : 1 ≤ (n + 1) ^ kAmp := Nat.one_le_pow kAmp (n + 1) (Nat.succ_pos n)
  have h4 : cAmp * (n + 1) ^ kAmp + 4 ≤ (cAmp + 4) * (n + 1) ^ kAmp := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (by simpa using Nat.mul_le_mul_left 4 h1) _
  calc 2 * (8 * (cAmp * (n + 1) ^ kAmp + 4)) * (cr * (n + 1) ^ kr)
      = 16 * cr * (cAmp * (n + 1) ^ kAmp + 4) * (n + 1) ^ kr := by ring
    _ ≤ 16 * cr * ((cAmp + 4) * (n + 1) ^ kAmp) * (n + 1) ^ kr :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h4)
    _ = (16 * (cAmp + 4) * cr) * ((n + 1) ^ kAmp * (n + 1) ^ kr) := by ring
    _ = (16 * (cAmp + 4) * cr) * (n + 1) ^ (kAmp + kr) := by rw [← Nat.pow_add]

private theorem pairWord_amp_bound (uLen B cAmp kAmp cU kU cB kB n : Nat)
    (hu : uLen ≤ cU * (n + 1) ^ kU) (hB : B ≤ cB * (n + 1) ^ kB) :
    2 * uLen + 2 * (8 * (cAmp * (n + 1) ^ kAmp + 4)) * (B + 1) + 1 ≤
      (2 * cU + 16 * (cAmp + 4) * (cB + 1) + 1) * (n + 1) ^ max kU (kAmp + kB) := by
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos _
  have h1 : 1 ≤ (n + 1) ^ max kU (kAmp + kB) := Nat.one_le_pow _ _ hn1
  have hu2 : 2 * uLen ≤ 2 * cU * (n + 1) ^ max kU (kAmp + kB) := by
    have hpow := Nat.pow_le_pow_right hn1 (le_max_left kU (kAmp + kB))
    have hle := Nat.mul_le_mul_left 2 (hu.trans (Nat.mul_le_mul_left cU hpow))
    rw [Nat.mul_assoc]
    exact hle
  have hB1 : B + 1 ≤ (cB + 1) * (n + 1) ^ kB := by
    have hp := Nat.one_le_pow kB (n + 1) hn1
    rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add hB hp
  have hW := (two_mul_eight_poly_le cAmp kAmp (cB + 1) kB n).trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (le_max_right kU (kAmp + kB))))
  have hW' : 2 * (8 * (cAmp * (n + 1) ^ kAmp + 4)) * (B + 1) ≤
      16 * (cAmp + 4) * (cB + 1) * (n + 1) ^ max kU (kAmp + kB) :=
    (Nat.mul_le_mul_left _ hB1).trans (by simpa only [Nat.mul_assoc] using hW)
  calc 2 * uLen + 2 * (8 * (cAmp * (n + 1) ^ kAmp + 4)) * (B + 1) + 1
      ≤ 2 * cU * (n + 1) ^ max kU (kAmp + kB) +
          16 * (cAmp + 4) * (cB + 1) * (n + 1) ^ max kU (kAmp + kB) +
          1 * (n + 1) ^ max kU (kAmp + kB) :=
        Nat.add_le_add (Nat.add_le_add hu2 hW') (by simpa using h1)
    _ = (2 * cU + 16 * (cAmp + 4) * (cB + 1) + 1) * (n + 1) ^ max kU (kAmp + kB) := by ring

open Classical in
/-- **Majority Soundness & Completeness Amplification for `MAProofSystem`:**
Every `MAProofSystem L` amplifies to `M' : MAProofSystem L` (via `2 * s` parallel trials with
`s = 8 * (cAmp * (|x| + 1)^kAmp + 4)`) with both completeness and soundness error strictly below
`2 ^ (-(cAmp * (|x| + 1)^kAmp + 4))`, preserving `PolyBoundedMAProofs` and `PerfectCompletenessMA`. -/
theorem maProof_soundness_amplification {L : Word → Bool} (M : MAProofSystem L)
    (cAmp kAmp : Nat) :
    ∃ M' : MAProofSystem L,
      (PolyBoundedMAProofs M → PolyBoundedMAProofs M') ∧
      (PerfectCompletenessMA M → PerfectCompletenessMA M') ∧
      (∀ x : Word, L x = true → ∃ π : Word,
        2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) *
          ((wordsOfLen (M'.rLen x)).filter fun r => !(M'.accepts x π r)).length < 2 ^ (M'.rLen x)) ∧
      (∀ x : Word, L x = false →
        2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (M'.rLen x)).filter fun r =>
          decide (∃ π : Word, M'.accepts x π r = true)).length < 2 ^ (M'.rLen x)) := by
  let mFn : Word → Word := fun u => List.replicate (M.cr * ((fstWord (fstWord u)).length + 1) ^ M.kr) true
  have hmFn : CorePolyTimeFn mFn := core_polyUnary M.cr M.kr (core_fst_of core_fst)
  let sBaseFn : Word → Word := fun u =>
    List.replicate (cAmp * ((fstWord (fstWord u)).length + 1) ^ kAmp) true
  have hsBaseFn : CorePolyTimeFn sBaseFn := core_polyUnary cAmp kAmp (core_fst_of core_fst)
  let sFn : Word → Word := fun u => List.replicate (8 * (sBaseFn u).length + 32) true
  have hsFn : CorePolyTimeFn sFn := core_linearUnary hsBaseFn 8 32
  let bFn : Word → Word := fun u => List.replicate (2 * (sFn u).length) true
  have hbFn : CorePolyTimeFn bFn := core_linearUnary hsFn 2 0
  let sliceAcc : Word → Nat → Bool := fun u j =>
    M.accepts (fstWord (fstWord u)) (sndWord (fstWord u))
      (((sndWord u).drop (j * (mFn u).length)).take (mFn u).length)
  have hsliceAcc : CorePolyTimeFn (fun p => [sliceAcc (fstWord p) (sndWord p).length]) := by
    have hrSlice : CorePolyTimeFn (fun p =>
        (((sndWord (fstWord p)).drop ((sndWord p).length * (mFn (fstWord p)).length)).take
          (mFn (fstWord p)).length)) :=
      (core_take (core_drop (core_snd_of core_fst) (core_unaryLenMul core_snd (core_comp hmFn core_fst)))
        (core_comp hmFn core_fst)).of_eq fun p => by simp only [List.length_replicate]
    exact (core_comp M.core_acceptsRaw
      (core_pair (core_pair (core_fst_of (core_fst_of core_fst))
        (core_snd_of (core_fst_of core_fst))) hrSlice)).of_eq fun p => by
      simp [sliceAcc, MAProofSystem.accepts, MAProofSystem.acceptsRaw]
  let R : Word → Bool := fun u =>
    decide ((sFn u).length + 1 ≤ ((List.range (bFn u).length).countP (sliceAcc u)))
  have hR : CorePolyTimeFn (fun u => [R u]) :=
    (core_unaryLenLe (core_consBit_of hsFn true) (core_boundedCount hbFn hsliceAcc)).of_eq fun u => by
      simp only [List.length_cons, List.length_replicate]; rfl
  obtain ⟨prog, c, k, hprog⟩ := (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  have hR_pair : ∀ x π r : Word,
      R (pairWord (pairWord x π) r) =
        decide (8 * (cAmp * (x.length + 1) ^ kAmp + 4) <
          blockCount (fun rk => M.accepts x π rk) (M.rLen x)
            (2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4))) r) := by
    intro x π r
    have hslice_eq : sliceAcc (pairWord (pairWord x π) r) =
        fun j => M.accepts x π ((r.drop (j * M.rLen x)).take (M.rLen x)) := by
      funext j
      simp only [sliceAcc, mFn, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
        MAProofSystem.rLen]
    have hbc := blockCount_eq_countP_slices (fun rk => M.accepts x π rk) (M.rLen x)
      (2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4))) r
    have hs_eq : (sFn (pairWord (pairWord x π) r)).length =
        8 * (cAmp * (x.length + 1) ^ kAmp + 4) := by
      simp only [sFn, sBaseFn, fstWord_pairWord, List.length_replicate]; ring
    have hb_eq : (bFn (pairWord (pairWord x π) r)).length =
        2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) := by
      simp only [bFn, sFn, sBaseFn, fstWord_pairWord, List.length_replicate]; ring
    apply Bool.eq_iff_iff.mpr
    dsimp only [R]
    rw [hs_eq, hb_eq, hslice_eq, ← hbc, decide_eq_true_eq, decide_eq_true_eq]
    exact Nat.lt_iff_add_one_le.symm
  let cr' := 16 * (cAmp + 4) * M.cr
  let kr' := kAmp + M.kr
  have hcomp_err : ∀ x π : Word,
      3 * ((wordsOfLen (M.rLen x)).filter fun rk => !(M.accepts x π rk)).length ≤ 2 ^ (M.rLen x) →
      2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) *
        ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          !(R (pairWord (pairWord x π) r))).length < 2 ^ (cr' * (x.length + 1) ^ kr') := by
    intro x π hbad
    let t := cAmp * (x.length + 1) ^ kAmp
    let s := 8 * (t + 4)
    have hR_ge : 2 * s * M.rLen x ≤ cr' * (x.length + 1) ^ kr' :=
      two_mul_eight_poly_le cAmp kAmp M.cr M.kr x.length
    have hpad := padded_block_error_lt_two_pow_sub (fun rk => !(M.accepts x π rk))
      (M.rLen x) t (cr' * (x.length + 1) ^ kr') hR_ge hbad
    have hsub : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        !(R (pairWord (pairWord x π) r))).length ≤
        ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          decide (s ≤ blockCount (fun rk => !(M.accepts x π rk)) (M.rLen x) (2 * s)
            (r.take (2 * s * M.rLen x)))).length := by
      refine filter_len_le_of_imp _ fun r _ hr => ?_
      rw [Bool.not_eq_true', hR_pair] at hr
      rw [decide_eq_false_iff_not, not_lt] at hr
      rw [decide_eq_true_eq, blockCount_take_mul]
      have hsum := blockCount_add_neg (fun rk => M.accepts x π rk) (M.rLen x) (2 * s) r
      dsimp only [s, t] at hsum ⊢
      omega
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hsub) hpad
  have hcomp_base : ∀ x : Word, L x = true → ∃ π : Word,
      2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) *
        ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          !(R (pairWord (pairWord x π) r))).length < 2 ^ (cr' * (x.length + 1) ^ kr') := by
    intro x hx
    obtain ⟨π, hπ⟩ := M.complete x hx
    have hπ' : 2 * (wordsOfLen (M.rLen x)).length ≤
        3 * ((wordsOfLen (M.rLen x)).filter fun rk => M.accepts x π rk).length := by
      rw [wordsOfLen_length]
      refine Nat.le_trans hπ (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length)
        (List.filter_congr fun rk _ => Bool.eq_iff_iff.mpr ?_)))
      simp only [decide_eq_true_eq, MAProofSystem.accepts, beq_iff_eq]
    have hbad : 3 * ((wordsOfLen (M.rLen x)).filter fun rk => !(M.accepts x π rk)).length ≤
        2 ^ (M.rLen x) := by
      rw [← wordsOfLen_length (M.rLen x)]
      exact filter_neg_le_of_two_thirds _ _ hπ'
    exact ⟨π, hcomp_err x π hbad⟩
  have hsnd_base : ∀ x : Word, L x = false →
      2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        decide (∃ π : Word, R (pairWord (pairWord x π) r) = true)).length <
        2 ^ (cr' * (x.length + 1) ^ kr') := by
    intro x hx
    let t := cAmp * (x.length + 1) ^ kAmp
    let s := 8 * (t + 4)
    let B : Word → Bool := fun rk => decide (∃ π : Word, M.accepts x π rk = true)
    have hB : 3 * ((wordsOfLen (M.rLen x)).filter B).length ≤ 2 ^ (M.rLen x) := by
      simpa only [B, MAProofSystem.accepts, MAProofSystem.rLen, beq_iff_eq] using M.sound x hx
    have hR_ge : 2 * s * M.rLen x ≤ cr' * (x.length + 1) ^ kr' :=
      two_mul_eight_poly_le cAmp kAmp M.cr M.kr x.length
    have hpad := padded_block_error_lt_two_pow_sub B (M.rLen x) t (cr' * (x.length + 1) ^ kr') hR_ge hB
    have hsub : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        decide (∃ π : Word, R (pairWord (pairWord x π) r) = true)).length ≤
        ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          decide (s ≤ blockCount B (M.rLen x) (2 * s) (r.take (2 * s * M.rLen x)))).length := by
      refine filter_len_le_of_imp _ fun r _ hr => ?_
      rw [decide_eq_true_eq] at hr
      obtain ⟨π, hπ⟩ := hr
      rw [hR_pair, decide_eq_true_eq] at hπ
      rw [decide_eq_true_eq, blockCount_take_mul]
      have hm := blockCount_mono (P := fun rk => M.accepts x π rk) (Q := B)
        (fun rk hk => decide_eq_true ⟨π, hk⟩) (M.rLen x) (2 * s) r
      exact (Nat.lt_of_lt_of_le hπ hm).le
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hsub) hpad
  let M' : MAProofSystem L :=
    { prog := prog
      c := c
      k := k
      cr := cr'
      kr := kr'
      total := fun z => ⟨R z, hprog z⟩
      complete := fun x hx => by
        dsimp only
        obtain ⟨π, hlt⟩ := hcomp_base x hx
        refine ⟨π, ?_⟩
        have h16 : 16 ≤ 2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ cAmp * (x.length + 1) ^ kAmp + 4)
        have h16lt : 16 * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
            !(decide (BinaryMachine.evaluate prog (pairWord (pairWord x π) r)
              (c * ((pairWord (pairWord x π) r).length + 1) ^ k) = some true))).length <
            (wordsOfLen (cr' * (x.length + 1) ^ kr')).length := by
          have heq : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
              !(decide (BinaryMachine.evaluate prog (pairWord (pairWord x π) r)
                (c * ((pairWord (pairWord x π) r).length + 1) ^ k) = some true))).length =
              ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
                !(R (pairWord (pairWord x π) r))).length :=
            congrArg List.length (List.filter_congr fun r _ => by
              simp only [hprog, Option.some.injEq, Bool.decide_eq_true])
          rw [heq, wordsOfLen_length]
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h16) hlt
        rw [← wordsOfLen_length]
        exact two_thirds_of_sixteen_lt _ _ h16lt
      sound := fun x hx => by
        dsimp only
        have hlt := hsnd_base x hx
        have h16 : 16 ≤ 2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ cAmp * (x.length + 1) ^ kAmp + 4)
        have heq : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
            decide (∃ π, BinaryMachine.evaluate prog (pairWord (pairWord x π) r)
              (c * ((pairWord (pairWord x π) r).length + 1) ^ k) = some true)).length =
            ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
              decide (∃ π, R (pairWord (pairWord x π) r) = true)).length :=
          congrArg List.length (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by
            simp only [decide_eq_true_eq, hprog, Option.some.injEq]))
        have h16lt : 16 * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
            decide (∃ π, R (pairWord (pairWord x π) r) = true)).length <
            2 ^ (cr' * (x.length + 1) ^ kr') :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h16) hlt
        rw [heq]
        omega }
  have hacc_eq : ∀ x π r, M'.accepts x π r = R (pairWord (pairWord x π) r) := by
    intro x π r
    change (BinaryMachine.evaluate prog (pairWord (pairWord x π) r) _ == some true) = _
    rw [hprog]
    cases R (pairWord (pairWord x π) r) <;> rfl
  refine ⟨M', ?_, ?_, ?_, ?_⟩
  · rintro ⟨cw, kw, hpb⟩
    refine ⟨cw, kw, fun x hx => ?_⟩
    obtain ⟨π, hlen, hgood⟩ := hpb x hx
    have hbad : 3 * ((wordsOfLen (M.rLen x)).filter fun rk => !(M.accepts x π rk)).length ≤
        2 ^ (M.rLen x) := by
      rw [← wordsOfLen_length (M.rLen x)] at hgood ⊢
      exact filter_neg_le_of_two_thirds _ _ hgood
    have hlt := hcomp_err x π hbad
    have h16 : 16 ≤ 2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ cAmp * (x.length + 1) ^ kAmp + 4)
    have h16lt : 16 * ((wordsOfLen (M'.rLen x)).filter fun r => !(M'.accepts x π r)).length <
        (wordsOfLen (M'.rLen x)).length := by
      have hrEq : M'.rLen x = cr' * (x.length + 1) ^ kr' := rfl
      have heq : ((wordsOfLen (M'.rLen x)).filter fun r => !(M'.accepts x π r)).length =
          ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
            !(R (pairWord (pairWord x π) r))).length := by
        rw [hrEq]
        exact congrArg List.length (List.filter_congr fun r _ => by rw [hacc_eq])
      rw [heq, hrEq, wordsOfLen_length]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h16) hlt
    refine ⟨π, hlen, ?_⟩
    rw [← wordsOfLen_length (M'.rLen x)]
    exact two_thirds_of_sixteen_lt _ _ h16lt
  · rintro ⟨cw, kw, hpf⟩
    refine ⟨cw, kw, fun x hx => ?_⟩
    obtain ⟨π, hlen, hall⟩ := hpf x hx
    refine ⟨π, hlen, fun r hr => ?_⟩
    rw [hacc_eq, hR_pair, decide_eq_true_eq]
    have hbc := blockCount_eq_countP_slices (fun rk => M.accepts x π rk) (M.rLen x)
      (2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4))) r
    rw [hbc]
    have hcnt : (List.range (2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)))).countP
        (fun j => M.accepts x π ((r.drop (j * M.rLen x)).take (M.rLen x))) =
        2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) := by
      have hlen_eq : (List.range (2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)))).countP
          (fun j => M.accepts x π ((r.drop (j * M.rLen x)).take (M.rLen x))) =
          (List.range (2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)))).length :=
        List.countP_eq_length.mpr fun j hj => by
          rw [List.mem_range] at hj
          apply hall
          have hrl : r.length = cr' * (x.length + 1) ^ kr' := (mem_wordsOfLen_iff _ r).mp hr
          rw [mem_wordsOfLen_iff, List.length_take, List.length_drop, MAProofSystem.rLen]
          have hR_ge : 2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) * M.rLen x ≤
              cr' * (x.length + 1) ^ kr' := two_mul_eight_poly_le cAmp kAmp M.cr M.kr x.length
          have hmul : j * (M.cr * (x.length + 1) ^ M.kr) + M.cr * (x.length + 1) ^ M.kr ≤
              2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) * M.rLen x := by
            calc j * (M.cr * (x.length + 1) ^ M.kr) + M.cr * (x.length + 1) ^ M.kr
                = (j + 1) * M.rLen x := by rw [Nat.succ_mul]; rfl
              _ ≤ 2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) * M.rLen x :=
                  Nat.mul_le_mul_right _ hj
          omega
      rw [hlen_eq, List.length_range]
    rw [hcnt]
    omega
  · intro x hx
    obtain ⟨π, hlt⟩ := hcomp_base x hx
    refine ⟨π, ?_⟩
    simpa only [MAProofSystem.rLen, M', hacc_eq] using hlt
  · intro x hx
    simpa only [MAProofSystem.rLen, M', hacc_eq] using hsnd_base x hx

open Classical in
private theorem amProof_soundness_amplification_core {L : Word → Bool} (A : AMProofSystem L)
    (cAmp kAmp : Nat) :
    ∃ A' : AMProofSystem L,
      A'.cr = 16 * (cAmp + 4) * A.cr ∧
      A'.kr = kAmp + A.kr ∧
      (PolyBoundedAMProofs A → ∃ cw' kw' : Nat, ∀ x : Word, L x = true →
        2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (A'.rLen x)).filter fun r =>
          !(decide (∃ π : Word, π.length ≤ cw' * (x.length + 1) ^ kw' ∧
            A'.accepts x r π = true))).length < 2 ^ (A'.rLen x)) ∧
      (PolyBoundedAMProofs A → PolyBoundedAMProofs A') ∧
      (∀ x : Word, L x = true →
        2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (A'.rLen x)).filter fun r =>
          decide (∀ π : Word, A'.accepts x r π = false)).length < 2 ^ (A'.rLen x)) ∧
      (∀ x : Word, L x = false →
        2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (A'.rLen x)).filter fun r =>
          decide (∃ π : Word, A'.accepts x r π = true)).length < 2 ^ (A'.rLen x)) := by
  let mFn : Word → Word := fun u => List.replicate (A.cr * ((fstWord (fstWord u)).length + 1) ^ A.kr) true
  have hmFn : CorePolyTimeFn mFn := core_polyUnary A.cr A.kr (core_fst_of core_fst)
  let sBaseFn : Word → Word := fun u =>
    List.replicate (cAmp * ((fstWord (fstWord u)).length + 1) ^ kAmp) true
  have hsBaseFn : CorePolyTimeFn sBaseFn := core_polyUnary cAmp kAmp (core_fst_of core_fst)
  let sFn : Word → Word := fun u => List.replicate (8 * (sBaseFn u).length + 32) true
  have hsFn : CorePolyTimeFn sFn := core_linearUnary hsBaseFn 8 32
  let bFn : Word → Word := fun u => List.replicate (2 * (sFn u).length) true
  have hbFn : CorePolyTimeFn bFn := core_linearUnary hsFn 2 0
  let BFn : Word → Word := fun u => fstWord (sndWord u)
  let WFn : Word → Word := fun u => sndWord (sndWord u)
  let sliceAcc : Word → Nat → Bool := fun u j =>
    let rk := ((sndWord (fstWord u)).drop (j * (mFn u).length)).take (mFn u).length
    let wj := slotDecode (WFn u) ((BFn u).length + 1) j
    decide (wj.length ≤ (BFn u).length) && A.accepts (fstWord (fstWord u)) rk wj
  have hsliceAcc : CorePolyTimeFn (fun p => [sliceAcc (fstWord p) (sndWord p).length]) := by
    have hBFn : CorePolyTimeFn (fun p => BFn (fstWord p)) := core_fst_of (core_snd_of core_fst)
    have hWFn : CorePolyTimeFn (fun p => WFn (fstWord p)) := core_snd_of (core_snd_of core_fst)
    have hrSlice : CorePolyTimeFn (fun p =>
        ((sndWord (fstWord (fstWord p))).drop ((sndWord p).length * (mFn (fstWord p)).length)).take
          (mFn (fstWord p)).length) :=
      (core_take (core_drop (core_snd_of (core_fst_of core_fst))
        (core_unaryLenMul core_snd (core_comp hmFn core_fst))) (core_comp hmFn core_fst)).of_eq
        fun p => by simp only [List.length_replicate]
    have hwj : CorePolyTimeFn (fun p =>
        slotDecode (WFn (fstWord p)) ((BFn (fstWord p)).length + 1) (sndWord p).length) :=
      (core_slotDecode hWFn (core_consBit_of hBFn true) core_snd).of_eq fun p => by
        simp only [List.length_cons]
    have hle : CorePolyTimeFn (fun p =>
        [decide ((slotDecode (WFn (fstWord p)) ((BFn (fstWord p)).length + 1)
          (sndWord p).length).length ≤ (BFn (fstWord p)).length)]) :=
      core_unaryLenLe hwj hBFn
    have hacc : CorePolyTimeFn (fun p =>
        [A.accepts (fstWord (fstWord (fstWord p)))
          (((sndWord (fstWord (fstWord p))).drop ((sndWord p).length * (mFn (fstWord p)).length)).take
            (mFn (fstWord p)).length)
          (slotDecode (WFn (fstWord p)) ((BFn (fstWord p)).length + 1) (sndWord p).length)]) :=
      (core_comp A.core_acceptsRaw
        (core_pair (core_pair (core_fst_of (core_fst_of core_fst)) hrSlice) hwj)).of_eq
        fun p => by simp [AMProofSystem.accepts, AMProofSystem.acceptsRaw]
    exact (core_and_b hle hacc).of_eq fun p => rfl
  let R : Word → Bool := fun u =>
    decide ((sFn u).length + 1 ≤ ((List.range (bFn u).length).countP (sliceAcc u)))
  have hR : CorePolyTimeFn (fun u => [R u]) :=
    (core_unaryLenLe (core_consBit_of hsFn true) (core_boundedCount hbFn hsliceAcc)).of_eq fun u => by
      simp only [List.length_cons, List.length_replicate]; rfl
  obtain ⟨prog, c, k, hprog⟩ := (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  have hR_pair : ∀ x r Bword W : Word,
      R (pairWord (pairWord x r) (pairWord Bword W)) =
        decide (8 * (cAmp * (x.length + 1) ^ kAmp + 4) <
          ((List.range (2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)))).countP fun j =>
            decide ((slotDecode W (Bword.length + 1) j).length ≤ Bword.length) &&
              A.accepts x ((r.drop (j * A.rLen x)).take (A.rLen x))
                (slotDecode W (Bword.length + 1) j))) := by
    intro x r Bword W
    have hslice_eq : sliceAcc (pairWord (pairWord x r) (pairWord Bword W)) = fun j =>
        decide ((slotDecode W (Bword.length + 1) j).length ≤ Bword.length) &&
          A.accepts x ((r.drop (j * A.rLen x)).take (A.rLen x))
            (slotDecode W (Bword.length + 1) j) := by
      funext j
      simp only [sliceAcc, BFn, WFn, mFn, fstWord_pairWord, sndWord_pairWord, List.length_replicate,
        AMProofSystem.rLen]
    have hs_eq : (sFn (pairWord (pairWord x r) (pairWord Bword W))).length =
        8 * (cAmp * (x.length + 1) ^ kAmp + 4) := by
      simp only [sFn, sBaseFn, fstWord_pairWord, List.length_replicate]; ring
    have hb_eq : (bFn (pairWord (pairWord x r) (pairWord Bword W))).length =
        2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) := by
      simp only [bFn, sFn, sBaseFn, fstWord_pairWord, List.length_replicate]; ring
    apply Bool.eq_iff_iff.mpr
    dsimp only [R]
    rw [hs_eq, hb_eq, hslice_eq, decide_eq_true_eq, decide_eq_true_eq]
    exact Nat.lt_iff_add_one_le.symm
  let cr' := 16 * (cAmp + 4) * A.cr
  let kr' := kAmp + A.kr
  have hGood_to_pack : ∀ (x r : Word) (B : Nat),
      let s := 8 * (cAmp * (x.length + 1) ^ kAmp + 4)
      let G : Word → Bool := fun rk => decide (∃ w : Word, w.length ≤ B ∧ A.accepts x rk w = true)
      s < blockCount G (A.rLen x) (2 * s) r →
      ∃ W : Word, W.length = 2 * s * (B + 1) ∧
        R (pairWord (pairWord x r) (pairWord (List.replicate B true) W)) = true := by
    intro x r B s G hgt
    let Pslot : Nat → Word → Bool := fun j w =>
      if G ((r.drop (j * A.rLen x)).take (A.rLen x)) = true then
        A.accepts x ((r.drop (j * A.rLen x)).take (A.rLen x)) w
      else true
    have hex : ∀ j < 2 * s, ∃ w : Word, w.length ≤ B ∧ Pslot j w = true := by
      intro j _
      by_cases hG : G ((r.drop (j * A.rLen x)).take (A.rLen x)) = true
      · simp only [Pslot, hG, ↓reduceIte]
        exact decide_eq_true_eq.mp hG
      · exact ⟨[], Nat.zero_le B, by simp [Pslot, hG]⟩
    obtain ⟨W, hWlen, hWslot⟩ := skolemizeBoundedExists (2 * s) B Pslot hex
    refine ⟨W, hWlen, ?_⟩
    rw [hR_pair, List.length_replicate, decide_eq_true_eq]
    have hbc := blockCount_eq_countP_slices G (A.rLen x) (2 * s) r
    rw [hbc] at hgt
    refine Nat.lt_of_lt_of_le hgt (List.countP_mono_left fun j hj => ?_)
    intro hGj
    rw [List.mem_range] at hj
    obtain ⟨hlen, hps⟩ := hWslot j hj
    simp only [Pslot, hGj, ↓reduceIte] at hps
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hlen, hps⟩
  have hcomp_err_bound : ∀ (x : Word) (B : Nat),
      3 * ((wordsOfLen (A.rLen x)).filter fun rk =>
        !(decide (∃ w : Word, w.length ≤ B ∧ A.accepts x rk w = true))).length ≤ 2 ^ (A.rLen x) →
      2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        decide (∀ W : Word, W.length = 2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) * (B + 1) →
          R (pairWord (pairWord x r) (pairWord (List.replicate B true) W)) = false)).length <
        2 ^ (cr' * (x.length + 1) ^ kr') := by
    intro x B hbad
    let t := cAmp * (x.length + 1) ^ kAmp
    let s := 8 * (t + 4)
    let G : Word → Bool := fun rk => decide (∃ w : Word, w.length ≤ B ∧ A.accepts x rk w = true)
    have hR_ge : 2 * s * A.rLen x ≤ cr' * (x.length + 1) ^ kr' :=
      two_mul_eight_poly_le cAmp kAmp A.cr A.kr x.length
    have hpad := padded_block_error_lt_two_pow_sub (fun rk => !(G rk))
      (A.rLen x) t (cr' * (x.length + 1) ^ kr') hR_ge hbad
    have hsub : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        decide (∀ W : Word, W.length = 2 * s * (B + 1) →
          R (pairWord (pairWord x r) (pairWord (List.replicate B true) W)) = false)).length ≤
        ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          decide (s ≤ blockCount (fun rk => !(G rk)) (A.rLen x) (2 * s)
            (r.take (2 * s * A.rLen x)))).length := by
      refine filter_len_le_of_imp _ fun r _ hr => ?_
      rw [decide_eq_true_eq] at hr
      rw [decide_eq_true_eq, blockCount_take_mul]
      by_contra hlt
      have hgt : s < blockCount G (A.rLen x) (2 * s) r := by
        have hsum := blockCount_add_neg G (A.rLen x) (2 * s) r
        omega
      obtain ⟨W, hWlen, hWacc⟩ := hGood_to_pack x r B hgt
      have hf := hr W hWlen
      rw [hf] at hWacc
      cases hWacc
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hsub) hpad
  have hcomp_unbounded : ∀ x : Word, L x = true →
      2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        decide (∀ π : Word, R (pairWord (pairWord x r) π) = false)).length <
        2 ^ (cr' * (x.length + 1) ^ kr') := by
    intro x hx
    have hB_ex : ∃ B : Nat, ∀ rk ∈ wordsOfLen (A.rLen x),
        (∃ π : Word, A.accepts x rk π = true) →
        ∃ π : Word, π.length ≤ B ∧ A.accepts x rk π = true := by
      let f : Word → Nat := fun rk =>
        if h : ∃ π : Word, A.accepts x rk π = true then (Classical.choose h).length else 0
      let B := (wordsOfLen (A.rLen x)).foldl (fun a rk => max a (f rk)) 0
      have hfold : ∀ (xs : List Word) (acc : Nat),
          acc ≤ xs.foldl (fun a rk => max a (f rk)) acc ∧
          ∀ rk ∈ xs, f rk ≤ xs.foldl (fun a rk => max a (f rk)) acc := by
        intro xs
        induction xs with
        | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => by cases h⟩
        | cons u us ih =>
            intro acc
            obtain ⟨hle, hall⟩ := ih (max acc (f u))
            refine ⟨(Nat.le_max_left _ _).trans hle, fun rk hrk => ?_⟩
            rcases List.mem_cons.mp hrk with rfl | hmem
            · exact (Nat.le_max_right _ _).trans hle
            · exact hall rk hmem
      refine ⟨B, fun rk hrk hex => ⟨Classical.choose hex, ?_, Classical.choose_spec hex⟩⟩
      simpa only [f, dite_eq_left hex] using (hfold (wordsOfLen (A.rLen x)) 0).2 rk hrk
    obtain ⟨B, hB⟩ := hB_ex
    have hgood_base : 2 * 2 ^ (A.rLen x) ≤ 3 * ((wordsOfLen (A.rLen x)).filter fun rk =>
        decide (∃ w : Word, w.length ≤ B ∧ A.accepts x rk w = true)).length := by
      have hcomp_x : 2 * 2 ^ (A.rLen x) ≤ 3 * ((wordsOfLen (A.rLen x)).filter fun rk =>
          decide (∃ π : Word, A.accepts x rk π = true)).length := by
        simpa only [AMProofSystem.rLen, AMProofSystem.accepts, beq_iff_eq] using A.complete x hx
      refine Nat.le_trans hcomp_x (Nat.mul_le_mul_left 3 (filter_len_le_of_imp _ fun rk hrk hr => ?_))
      rw [decide_eq_true_eq] at hr ⊢
      exact hB rk hrk hr
    have hbad : 3 * ((wordsOfLen (A.rLen x)).filter fun rk =>
        !(decide (∃ w : Word, w.length ≤ B ∧ A.accepts x rk w = true))).length ≤ 2 ^ (A.rLen x) := by
      rw [← wordsOfLen_length (A.rLen x)] at hgood_base ⊢
      exact filter_neg_le_of_two_thirds _ _ hgood_base
    have hlt := hcomp_err_bound x B hbad
    have hsub : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        decide (∀ π : Word, R (pairWord (pairWord x r) π) = false)).length ≤
        ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          decide (∀ W : Word, W.length = 2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) * (B + 1) →
            R (pairWord (pairWord x r) (pairWord (List.replicate B true) W)) = false)).length := by
      refine filter_len_le_of_imp _ fun r _ hr => ?_
      rw [decide_eq_true_eq] at hr ⊢
      intro W _
      exact hr (pairWord (List.replicate B true) W)
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hsub) hlt
  have hsnd_base : ∀ x : Word, L x = false →
      2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        decide (∃ π : Word, R (pairWord (pairWord x r) π) = true)).length <
        2 ^ (cr' * (x.length + 1) ^ kr') := by
    intro x hx
    let t := cAmp * (x.length + 1) ^ kAmp
    let s := 8 * (t + 4)
    let B : Word → Bool := fun rk => decide (∃ w : Word, A.accepts x rk w = true)
    have hB : 3 * ((wordsOfLen (A.rLen x)).filter B).length ≤ 2 ^ (A.rLen x) := by
      simpa only [B, AMProofSystem.accepts, AMProofSystem.rLen, beq_iff_eq] using A.sound x hx
    have hR_ge : 2 * s * A.rLen x ≤ cr' * (x.length + 1) ^ kr' :=
      two_mul_eight_poly_le cAmp kAmp A.cr A.kr x.length
    have hpad := padded_block_error_lt_two_pow_sub B (A.rLen x) t (cr' * (x.length + 1) ^ kr') hR_ge hB
    have hsub : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        decide (∃ π : Word, R (pairWord (pairWord x r) π) = true)).length ≤
        ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          decide (s ≤ blockCount B (A.rLen x) (2 * s) (r.take (2 * s * A.rLen x)))).length := by
      refine filter_len_le_of_imp _ fun r _ hr => ?_
      rw [decide_eq_true_eq] at hr
      obtain ⟨π, hπ⟩ := hr
      let Bword := fstWord π
      let W := sndWord π
      have hslice_eq : sliceAcc (pairWord (pairWord x r) π) = fun j =>
          decide ((slotDecode W (Bword.length + 1) j).length ≤ Bword.length) &&
            A.accepts x ((r.drop (j * A.rLen x)).take (A.rLen x))
              (slotDecode W (Bword.length + 1) j) := by
        funext j
        dsimp only [sliceAcc, BFn, WFn, mFn, Bword, W]
        simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate, AMProofSystem.rLen]
      have hs_eq : (sFn (pairWord (pairWord x r) π)).length = s := by
        simp only [sFn, sBaseFn, fstWord_pairWord, List.length_replicate, s, t]; ring
      have hb_eq : (bFn (pairWord (pairWord x r) π)).length = 2 * s := by
        simp only [bFn, sFn, sBaseFn, fstWord_pairWord, List.length_replicate, s, t]; ring
      have hW_count : s < ((List.range (2 * s)).countP fun j =>
          decide ((slotDecode W (Bword.length + 1) j).length ≤ Bword.length) &&
            A.accepts x ((r.drop (j * A.rLen x)).take (A.rLen x))
              (slotDecode W (Bword.length + 1) j)) := by
        dsimp only [R] at hπ
        rw [hs_eq, hb_eq, hslice_eq, decide_eq_true_eq] at hπ
        exact Nat.lt_of_add_one_le hπ
      rw [decide_eq_true_eq, blockCount_take_mul, blockCount_eq_countP_slices]
      have hm := List.countP_mono_left (l := List.range (2 * s))
        (p := fun j => decide ((slotDecode W (Bword.length + 1) j).length ≤ Bword.length) &&
          A.accepts x ((r.drop (j * A.rLen x)).take (A.rLen x)) (slotDecode W (Bword.length + 1) j))
        (q := fun j => B ((r.drop (j * A.rLen x)).take (A.rLen x)))
        (fun j _ h => by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          exact decide_eq_true ⟨slotDecode W (Bword.length + 1) j, h.2⟩)
      exact (Nat.lt_of_lt_of_le hW_count hm).le
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hsub) hpad
  let A' : AMProofSystem L :=
    { prog := prog
      c := c
      k := k
      cr := cr'
      kr := kr'
      total := fun z => ⟨R z, hprog z⟩
      complete := fun x hx => by
        dsimp only
        have hlt := hcomp_unbounded x hx
        have h16 : 16 ≤ 2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ cAmp * (x.length + 1) ^ kAmp + 4)
        have h16lt : 16 * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
            !(decide (∃ π : Word, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
              (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true))).length <
            (wordsOfLen (cr' * (x.length + 1) ^ kr')).length := by
          have heq : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
              !(decide (∃ π : Word, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
                (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true))).length =
              ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
                decide (∀ π : Word, R (pairWord (pairWord x r) π) = false)).length :=
            congrArg List.length (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by
              simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, decide_eq_true_eq,
                hprog, Option.some.injEq]
              exact forall_congr' fun π => Bool.eq_false_iff.symm))
          rw [heq, wordsOfLen_length]
          exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h16) hlt
        rw [← wordsOfLen_length]
        exact two_thirds_of_sixteen_lt _ _ h16lt
      sound := fun x hx => by
        dsimp only
        have hlt := hsnd_base x hx
        have h16 : 16 ≤ 2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) := by
          simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ cAmp * (x.length + 1) ^ kAmp + 4)
        have heq : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
            decide (∃ π, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
              (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length =
            ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
              decide (∃ π, R (pairWord (pairWord x r) π) = true)).length :=
          congrArg List.length (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by
            simp only [decide_eq_true_eq, hprog, Option.some.injEq]))
        have h16lt : 16 * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
            decide (∃ π, R (pairWord (pairWord x r) π) = true)).length <
            2 ^ (cr' * (x.length + 1) ^ kr') :=
          Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h16) hlt
        rw [heq]
        omega }
  have hacc_eq : ∀ x r π, A'.accepts x r π = R (pairWord (pairWord x r) π) := by
    intro x r π
    change (BinaryMachine.evaluate prog (pairWord (pairWord x r) π) _ == some true) = _
    rw [hprog]
    cases R (pairWord (pairWord x r) π) <;> rfl
  have hpb_amp : PolyBoundedAMProofs A → ∃ cw' kw' : Nat, ∀ x : Word, L x = true →
      2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (A'.rLen x)).filter fun r =>
        !(decide (∃ π : Word, π.length ≤ cw' * (x.length + 1) ^ kw' ∧
          A'.accepts x r π = true))).length < 2 ^ (A'.rLen x) := by
    rintro ⟨cw, kw, hpb⟩
    let cw' := 2 * cw + 16 * (cAmp + 4) * (cw + 1) + 1
    let kw' := max kw (kAmp + kw)
    refine ⟨cw', kw', fun x hx => ?_⟩
    let B := cw * (x.length + 1) ^ kw
    have hpb' := hpb x hx
    have hbad : 3 * ((wordsOfLen (A.rLen x)).filter fun rk =>
        !(decide (∃ w : Word, w.length ≤ B ∧ A.accepts x rk w = true))).length ≤ 2 ^ (A.rLen x) := by
      rw [← wordsOfLen_length (A.rLen x)] at hpb' ⊢
      exact filter_neg_le_of_two_thirds _ _ hpb'
    have hlt := hcomp_err_bound x B hbad
    have hplen : ∀ W : Word, W.length = 2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) * (B + 1) →
        (pairWord (List.replicate B true) W).length ≤ cw' * (x.length + 1) ^ kw' := by
      intro W hW
      rw [pairWord_length, List.length_replicate, hW]
      exact pairWord_amp_bound B B cAmp kAmp cw kw cw kw x.length (le_refl _) (le_refl _)
    have hsub : ((wordsOfLen (A'.rLen x)).filter fun r =>
        !(decide (∃ π : Word, π.length ≤ cw' * (x.length + 1) ^ kw' ∧ A'.accepts x r π = true))).length ≤
        ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          decide (∀ W : Word, W.length = 2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) * (B + 1) →
            R (pairWord (pairWord x r) (pairWord (List.replicate B true) W)) = false)).length := by
      refine filter_len_le_of_imp _ fun r _ hr => ?_
      simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_exists, not_and, decide_eq_true_eq] at hr ⊢
      intro W hW
      have hfalse := hr (pairWord (List.replicate B true) W) (hplen W hW)
      rw [hacc_eq] at hfalse
      exact Bool.eq_false_iff.mpr hfalse
    have hrEq : A'.rLen x = cr' * (x.length + 1) ^ kr' := rfl
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (by simpa only [hrEq] using hsub)) hlt
  refine ⟨A', rfl, rfl, hpb_amp, fun hpb => ?_, ?_, ?_⟩
  · obtain ⟨cw', kw', hlt⟩ := hpb_amp hpb
    refine ⟨cw', kw', fun x hx => ?_⟩
    have h16 : 16 ≤ 2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 4 ≤ cAmp * (x.length + 1) ^ kAmp + 4)
    have h16lt : 16 * ((wordsOfLen (A'.rLen x)).filter fun r =>
        !(decide (∃ π : Word, π.length ≤ cw' * (x.length + 1) ^ kw' ∧
          A'.accepts x r π = true))).length < (wordsOfLen (A'.rLen x)).length := by
      rw [wordsOfLen_length]
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h16) (hlt x hx)
    rw [← wordsOfLen_length (A'.rLen x)]
    exact two_thirds_of_sixteen_lt _ _ h16lt
  · intro x hx
    simpa only [AMProofSystem.rLen, A', hacc_eq] using hcomp_unbounded x hx
  · intro x hx
    simpa only [AMProofSystem.rLen, A', hacc_eq] using hsnd_base x hx

open Classical in
/-- **Parallel Majority Amplification for `AMProofSystem`:**
Every `AMProofSystem L` amplifies to `A' : AMProofSystem L` using `2 * s` parallel repetitions
with `s = 8 * (cAmp * (|x| + 1)^kAmp + 4)`, shrinking both completeness and soundness error
strictly below `2 ^ (-(cAmp * (|x| + 1)^kAmp + 4))` while preserving `PolyBoundedAMProofs`. -/
theorem amProof_soundness_amplification {L : Word → Bool} (A : AMProofSystem L)
    (cAmp kAmp : Nat) :
    ∃ A' : AMProofSystem L,
      (PolyBoundedAMProofs A → PolyBoundedAMProofs A') ∧
      (∀ x : Word, L x = true →
        2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (A'.rLen x)).filter fun r =>
          decide (∀ π : Word, A'.accepts x r π = false)).length < 2 ^ (A'.rLen x)) ∧
      (∀ x : Word, L x = false →
        2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (A'.rLen x)).filter fun r =>
          decide (∃ π : Word, A'.accepts x r π = true)).length < 2 ^ (A'.rLen x)) := by
  obtain ⟨A', _, _, _, h1, h2, h3⟩ := amProof_soundness_amplification_core A cAmp kAmp
  exact ⟨A', h1, h2, h3⟩

open Classical in
/-- Strengthened `AMProofSystem` amplification preserving explicit polynomial proof bounds
inside the exponentially small completeness-error estimate together with exact coin polynomial
parameters. -/
theorem amProof_soundness_amplification_bounded {L : Word → Bool} (A : AMProofSystem L)
    (cAmp kAmp : Nat) :
    ∃ A' : AMProofSystem L,
      A'.cr = 16 * (cAmp + 4) * A.cr ∧
      A'.kr = kAmp + A.kr ∧
      (PolyBoundedAMProofs A → ∃ cw' kw' : Nat, ∀ x : Word, L x = true →
        2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (A'.rLen x)).filter fun r =>
          !(decide (∃ π : Word, π.length ≤ cw' * (x.length + 1) ^ kw' ∧
            A'.accepts x r π = true))).length < 2 ^ (A'.rLen x)) ∧
      (∀ x : Word, L x = false →
        2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (A'.rLen x)).filter fun r =>
          decide (∃ π : Word, A'.accepts x r π = true)).length < 2 ^ (A'.rLen x)) := by
  obtain ⟨A', hcr, hkr, hb, _, _, hs⟩ := amProof_soundness_amplification_core A cAmp kAmp
  exact ⟨A', hcr, hkr, hb, hs⟩

open Classical in
/-- **Bridge to `APC2HigherApproxCounting.am_parallel_amplification`:**
For every polynomial proof bound `(cw, kw)` on an `AMProofSystem L` and fixed input length `n`,
packing `A.accepts` over finite coin tuples `Fin m₀ → Bool` satisfies `InAPC2_AM` and
inherits `APC2HigherApproxCounting.am_parallel_amplification`. -/
theorem amProofSystem_to_apc2_parallel_amp {L : Word → Bool} (A : AMProofSystem L)
    (cw kw n : Nat)
    (hpb : ∀ x : Word, x.length = n → L x = true →
      2 * 2 ^ (A.rLen x) ≤ 3 * ((wordsOfLen (A.rLen x)).filter fun r =>
        decide (∃ π : Word, π.length ≤ cw * (x.length + 1) ^ kw ∧ A.accepts x r π = true)).length) :
    let m₀ := A.cr * (n + 1) ^ A.kr
    let mw := cw * (n + 1) ^ kw
    let ws := wordsUpTo mw
    let Y := Fin (ws.length - 1 + 1)
    let V : Word → (Fin m₀ → Bool) → Y → Bool :=
      fun x r y => A.accepts x (List.ofFn r) (ws.getD y.1 [])
    PNP.APC2HigherApproxCounting.InAPC2_AM V (fun x => x.length = n) L ∧
    (let t := 12 * m₀ + 16
     let k := 12 * t * m₀ + 1
     let N := 12 * t
     let R' := Fin N → (Fin m₀ → Bool)
     ∀ x, x.length = n →
       (L x = true → k * (Finset.univ.filter fun rs : R' =>
         ∀ ys : Fin N → Y,
           PNP.APC2HigherApproxCounting.amAmplify N V x rs ys = false).card < Fintype.card R') ∧
       (L x = false → k * (Finset.univ.filter fun rs : R' =>
         ∃ ys : Fin N → Y,
           PNP.APC2HigherApproxCounting.amAmplify N V x rs ys = true).card < Fintype.card R')) := by
  intro m₀ mw ws Y V
  have hws_pos : 0 < ws.length := List.length_pos_iff_ne_nil.mpr fun he => by
    have hm : [] ∈ ws := (mem_wordsUpTo mw []).mpr (Nat.zero_le _)
    rw [he] at hm; cases hm
  have hws_eq : ws.length - 1 + 1 = ws.length := Nat.sub_add_cancel hws_pos
  have hgetD : ∀ y : Y, ws.getD y.1 [] = ws[y.1]'(by omega) := by
    intro y
    have hy : y.1 < ws.length := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hy, Option.getD_some]
  have hcard : Fintype.card (Fin m₀ → Bool) = 2 ^ m₀ := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hbij : ∀ (P : Word → Bool),
      (Finset.univ.filter fun r : Fin m₀ → Bool => P (List.ofFn r)).card =
        ((wordsOfLen m₀).filter P).length := by
    intro P
    have hnodup := wordsOfLen_nodup m₀
    rw [← List.toFinset_card_of_nodup (hnodup.filter P)]
    refine Finset.card_nbij' (fun r => List.ofFn r)
      (fun w => fun i => w.getD i.1 false) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff]
      exact ⟨List.length_ofFn, hr⟩
    · intro w hw
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] at hw
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      have hof : List.ofFn (fun i : Fin m₀ => w.getD i.1 false) = w := by
        apply List.ext_getElem
        · rw [List.length_ofFn, hw.1]
        · intro i h1 h2
          simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD]
          rw [List.getElem?_eq_getElem h2]; rfl
      rw [hof]
      exact hw.2
    · intro r _
      funext i
      have hi : i.1 < (List.ofFn r).length := by simp
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        List.getElem_ofFn, Option.getD_some]
    · intro w hw
      rw [Finset.mem_coe, List.mem_toFinset, List.mem_filter, mem_wordsOfLen_iff] at hw
      apply List.ext_getElem
      · rw [List.length_ofFn, hw.1]
      · intro i _ h2
        simp only [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2,
          Option.getD_some]
  have hAM : PNP.APC2HigherApproxCounting.InAPC2_AM V (fun x => x.length = n) L := by
    intro x hx
    have hm0 : A.rLen x = m₀ := by simp [AMProofSystem.rLen, m₀, hx]
    have hmw : cw * (x.length + 1) ^ kw = mw := by simp [mw, hx]
    constructor
    · intro hLx
      have hgood := hpb x hx hLx
      rw [hm0, hmw] at hgood
      have hsub_compl : ∀ (inst : DecidablePred fun r : Fin m₀ → Bool => ∀ y : Y, V x r y = false),
          (@Finset.filter (Fin m₀ → Bool)
            (fun r : Fin m₀ → Bool => ∀ y : Y, V x r y = false) inst Finset.univ).card ≤
          ((wordsOfLen m₀).filter fun rk =>
            !(decide (∃ w : Word, w.length ≤ mw ∧ A.accepts x rk w = true))).length := by
        intro inst
        rw [← hbij]
        refine Finset.card_le_card fun r hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true',
          decide_eq_false_iff_not, not_exists, not_and] at hr ⊢
        intro w hw hwacc
        have hwmem : w ∈ ws := (mem_wordsUpTo mw w).mpr hw
        obtain ⟨j, hj, hjeq⟩ := List.getElem_of_mem hwmem
        have hvf := hr ⟨j, by omega⟩
        simp only [V] at hvf
        rw [hgetD ⟨j, by omega⟩] at hvf
        change A.accepts x (List.ofFn r) ws[j] = false at hvf
        rw [hjeq, hwacc] at hvf
        cases hvf
      rw [hcard]
      rw [← wordsOfLen_length m₀] at hgood
      have hneg := filter_neg_le_of_two_thirds (wordsOfLen m₀)
        (fun rk => decide (∃ w : Word, w.length ≤ mw ∧ A.accepts x rk w = true)) hgood
      rw [wordsOfLen_length m₀] at hneg
      exact (Nat.mul_le_mul_left 3 (hsub_compl _)).trans hneg
    · intro hLx
      have hsnd := A.sound x hLx
      rw [show A.cr * (x.length + 1) ^ A.kr = m₀ from by simp [m₀, hx]] at hsnd
      have hsub : (Finset.univ.filter fun r : Fin m₀ → Bool => ∃ y : Y, V x r y = true).card ≤
          ((wordsOfLen m₀).filter fun rk =>
            decide (∃ π : Word, BinaryMachine.evaluate A.prog (pairWord (pairWord x rk) π)
              (A.c * ((pairWord (pairWord x rk) π).length + 1) ^ A.k) = some true)).length := by
        rw [← hbij]
        refine Finset.card_le_card fun r hr => ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hr ⊢
        obtain ⟨y, hy⟩ := hr
        refine ⟨ws.getD y.1 [], ?_⟩
        simpa [V, AMProofSystem.accepts, beq_iff_eq] using hy
      rw [hcard]
      convert (Nat.mul_le_mul_left 3 hsub).trans hsnd
  exact ⟨hAM, PNP.APC2HigherApproxCounting.am_parallel_amplification V (fun x => x.length = n) L hAM⟩

/-! ### Section 5: Complexity Characterizations (`InBM_MA`, `InBM_AM`, and `coNP`) -/

/-- The class `MA`: languages decidable by a polynomially bounded `MAProofSystem`. -/
def InBM_MA (L : Word → Bool) : Prop :=
  ∃ M : MAProofSystem L, PolyBoundedMAProofs M

/-- The class `AM`: languages decidable by a polynomially bounded `AMProofSystem`. -/
def InBM_AM (L : Word → Bool) : Prop :=
  ∃ A : AMProofSystem L, PolyBoundedAMProofs A

/-- Every `InBM_MA` language belongs to `InBM_AM` (`MA ⊆ AM`). -/
theorem inBM_MA_subset_inBM_AM {L : Word → Bool} (h : InBM_MA L) : InBM_AM L := by
  obtain ⟨M, hM⟩ := h
  obtain ⟨A, hA⟩ := maProofSystem_to_amProofSystem M
  exact ⟨A, hA hM⟩

/-- `coSatWord` belongs to `InCoNP`. -/
theorem coSatWord_mem_inCoNP : InCoNP coSatWord := by
  have h : (fun x => !coSatWord x) = satWord := by
    funext x; simp [coSatWord]
  change InNP (fun x => !coSatWord x)
  rw [h]
  exact PNP.UniversalMachineNKt.inBM_NP_satWord

private theorem core_isSome_decodeFormula :
    CorePolyTimeFn (fun x : Word => [(decodeFormula x).isSome]) :=
  (inBM_P_iff_corePolyTimeFn_singleton (fun x : Word => (decodeFormula x).isSome)).mp
    ((inBM_P_iff_satInP (fun x : Word => (decodeFormula x).isSome)).mpr inP_isSome_decodeFormula)

/-- `unSatWord` belongs to `InCoNP`. -/
theorem unSatWord_mem_inCoNP : InCoNP unSatWord := by
  obtain ⟨V, cw, kw, hV_bm, hV_spec⟩ :=
    PNP.BogdanovTrevisanAMDerandCore.inNP_implies_coreVerifier
      PNP.UniversalMachineNKt.inBM_NP_satWord
  have hV : CorePolyTimeFn V := (corePolyTimeFn_iff_bmPolyTimeFn V).mpr hV_bm
  let boundFn : Word → Word := fun z => List.replicate (cw * ((fstWord z).length + 1) ^ kw) true
  have hboundFn : CorePolyTimeFn boundFn := core_polyUnary cw kw core_fst
  let R : Word → Bool := fun z =>
    !(decodeFormula (fstWord z)).isSome ||
      (decide ((sndWord z).length ≤ (boundFn z).length) &&
        (!(V z).isEmpty && (V z).tail.isEmpty && (V z).headD false))
  have hR : CorePolyTimeFn (fun z => [R z]) := by
    have hwf1 : CorePolyTimeFn (fun z => [(decodeFormula (fstWord z)).isSome]) :=
      core_comp core_isSome_decodeFormula core_fst
    have h1 := core_not_b hwf1
    have hlen := core_unaryLenLe core_snd hboundFn
    have h2 := core_and_b (core_and_b (core_not_b (core_isNil_of hV))
      (core_isNil_of (core_tailW_of hV))) (core_headBool_of hV)
    exact (core_or_b h1 (core_and_b hlen h2)).of_eq fun z => by simp only [R]
  have hR_true : ∀ z : Word,
      (!(V z).isEmpty && (V z).tail.isEmpty && (V z).headD false) = true ↔ V z = [true] := by
    intro z
    cases V z with
    | nil => simp
    | cons b tl => cases tl <;> cases b <;> simp
  refine inBM_NP_of_polyCheck (L := fun x => !unSatWord x) R hR cw kw ?_ ?_
  · intro x pf hacc
    rw [← pairWord_eq_pairProof] at hacc
    dsimp only [R] at hacc
    rw [fstWord_pairWord, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true,
      decide_eq_true_eq] at hacc
    rcases hacc with hnone | ⟨hlen, hsat⟩
    · simp [unSatWord, hnone]
    · simp only [sndWord_pairWord, boundFn, fstWord_pairWord, List.length_replicate] at hlen
      have hVt := (hR_true (pairWord x pf)).mp hsat
      have hsatW := (hV_spec x).mpr ⟨pf, hlen, hVt⟩
      simp [unSatWord, hsatW]
  · intro x hx
    cases hdec : decodeFormula x with
    | none =>
        refine ⟨[], Nat.zero_le _, ?_⟩
        rw [← pairWord_eq_pairProof]
        simp [R, fstWord_pairWord, hdec]
    | some _ =>
        have hwf_x : (decodeFormula x).isSome = true := by simp [hdec]
        have hsat : satWord x = true := by
          simpa [unSatWord, hwf_x] using hx
        obtain ⟨pf, hlen, hVt⟩ := (hV_spec x).mp hsat
        refine ⟨pf, hlen, ?_⟩
        rw [← pairWord_eq_pairProof]
        have hRt := (hR_true (pairWord x pf)).mpr hVt
        dsimp only [R]
        rw [fstWord_pairWord, sndWord_pairWord, hwf_x, Bool.not_true, Bool.false_or,
          Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by simpa [boundFn, fstWord_pairWord] using hlen, hRt⟩

private theorem comp_poly_bound (c₁ k₁ c₀ k₀ n : Nat) :
    c₁ * (c₀ * (n + 1) ^ k₀ + 1) ^ k₁ ≤ c₁ * (c₀ + 1) ^ k₁ * (n + 1) ^ (k₀ * k₁) := by
  have hn : 1 ≤ (n + 1) ^ k₀ := Nat.one_le_pow k₀ (n + 1) (Nat.succ_pos n)
  have h1 : c₀ * (n + 1) ^ k₀ + 1 ≤ (c₀ + 1) * (n + 1) ^ k₀ := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (by simpa using hn) _
  have h2 := Nat.pow_le_pow_left h1 k₁
  rw [Nat.mul_pow, ← Nat.pow_mul] at h2
  calc c₁ * (c₀ * (n + 1) ^ k₀ + 1) ^ k₁
      ≤ c₁ * ((c₀ + 1) ^ k₁ * (n + 1) ^ (k₀ * k₁)) := Nat.mul_le_mul_left c₁ h2
    _ = c₁ * (c₀ + 1) ^ k₁ * (n + 1) ^ (k₀ * k₁) := by ring

private theorem padded_two_thirds_of_le (P : Word → Bool) (m M : Nat) (hmM : m ≤ M)
    (h : 2 * 2 ^ m ≤ 3 * ((wordsOfLen m).filter P).length) :
    2 * 2 ^ M ≤ 3 * ((wordsOfLen M).filter fun r => P (r.take m)).length := by
  have hpow : 2 ^ M = 2 ^ m * 2 ^ (M - m) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hmM]
  rw [filter_wordsOfLen_take m M hmM P, hpow, ← Nat.mul_assoc]
  calc 2 * 2 ^ m * 2 ^ (M - m) ≤ (3 * ((wordsOfLen m).filter P).length) * 2 ^ (M - m) :=
        Nat.mul_le_mul_right _ h
    _ = 3 * (((wordsOfLen m).filter P).length * 2 ^ (M - m)) := by ring

private theorem padded_one_third_of_le (P : Word → Bool) (m M : Nat) (hmM : m ≤ M)
    (h : 3 * ((wordsOfLen m).filter P).length ≤ 2 ^ m) :
    3 * ((wordsOfLen M).filter fun r => P (r.take m)).length ≤ 2 ^ M := by
  have hpow : 2 ^ M = 2 ^ m * 2 ^ (M - m) := by rw [← Nat.pow_add, Nat.add_sub_cancel' hmM]
  rw [filter_wordsOfLen_take m M hmM P, hpow, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h

open Classical in
/-- Downward closure of `InBM_MA` under `CorePolyTimeFn` many-one reductions. -/
theorem maProofSystem_precomp_corePolyTimeFn {L K : Word → Bool}
    {f : Word → Word} (hf : CorePolyTimeFn f) (hLK : ∀ x : Word, L x = K (f x))
    (hK : InBM_MA K) : InBM_MA L := by
  obtain ⟨M, cw, kw, hpb⟩ := hK
  rcases hf with ⟨wf⟩
  let mFn : Word → Word := fun u =>
    List.replicate (M.cr * ((f (fstWord (fstWord u))).length + 1) ^ M.kr) true
  have hmFn : CorePolyTimeFn mFn := core_polyUnary M.cr M.kr (core_comp ⟨wf⟩ (core_fst_of core_fst))
  let R : Word → Bool := fun u =>
    M.accepts (f (fstWord (fstWord u))) (sndWord (fstWord u)) ((sndWord u).take (mFn u).length)
  have hR : CorePolyTimeFn (fun u => [R u]) :=
    (core_comp M.core_acceptsRaw
      (core_pair (core_pair (core_comp ⟨wf⟩ (core_fst_of core_fst)) (core_snd_of core_fst))
        (core_take core_snd hmFn))).of_eq fun u => rfl
  obtain ⟨prog, c, k, hprog⟩ := (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  let cr' := M.cr * (wf.coeff + 1) ^ M.kr
  let kr' := wf.deg * M.kr
  have hR_pair : ∀ x π r : Word,
      R (pairWord (pairWord x π) r) = M.accepts (f x) π (r.take (M.rLen (f x))) := by
    intro x π r
    simp only [R, mFn, fstWord_pairWord, sndWord_pairWord, List.length_replicate, MAProofSystem.rLen]
  have hev : ∀ x π r, BinaryMachine.evaluate prog (pairWord (pairWord x π) r)
      (c * ((pairWord (pairWord x π) r).length + 1) ^ k) = some true ↔
      M.accepts (f x) π (r.take (M.rLen (f x))) = true := fun x π r => by
    rw [hprog, hR_pair, Option.some.injEq]
  have hr_le : ∀ x : Word, M.rLen (f x) ≤ cr' * (x.length + 1) ^ kr' := fun x =>
    (Nat.mul_le_mul_left M.cr (Nat.pow_le_pow_left (Nat.add_le_add_right (wf.len_le x) 1) M.kr)).trans
      (comp_poly_bound M.cr M.kr wf.coeff wf.deg x.length)
  let M' : MAProofSystem L :=
    { prog := prog, c := c, k := k, cr := cr', kr := kr', total := fun z => ⟨R z, hprog z⟩
      complete := fun x hx => by
        dsimp only
        obtain ⟨π, hπ⟩ := M.complete (f x) (hLK x ▸ hx)
        refine ⟨π, ?_⟩
        have hc' : 2 * 2 ^ M.rLen (f x) ≤
            3 * ((wordsOfLen (M.rLen (f x))).filter fun rk => M.accepts (f x) π rk).length :=
          hπ.trans (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length) (List.filter_congr fun _ _ =>
            Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, MAProofSystem.accepts, beq_iff_eq]))))
        refine (padded_two_thirds_of_le _ (M.rLen (f x)) _ (hr_le x) hc').trans (le_of_eq ?_)
        exact congrArg (fun xs : List Word => 3 * xs.length) (List.filter_congr fun _ _ =>
          Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hev]))
      sound := fun x hx => by
        dsimp only
        have hs' : 3 * ((wordsOfLen (M.rLen (f x))).filter fun rk =>
            decide (∃ π : Word, M.accepts (f x) π rk = true)).length ≤ 2 ^ M.rLen (f x) :=
          (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length) (List.filter_congr fun _ _ =>
            Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, MAProofSystem.accepts, beq_iff_eq])))).trans
            (M.sound (f x) (hLK x ▸ hx))
        refine (le_of_eq ?_).trans (padded_one_third_of_le _ (M.rLen (f x)) _ (hr_le x) hs')
        exact congrArg (fun xs : List Word => 3 * xs.length) (List.filter_congr fun _ _ =>
          Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hev])) }
  refine ⟨M', cw * (wf.coeff + 1) ^ kw, wf.deg * kw, fun x hx => ?_⟩
  obtain ⟨π, hlen, hgood⟩ := hpb (f x) (hLK x ▸ hx)
  refine ⟨π, hlen.trans ((Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (Nat.add_le_add_right (wf.len_le x) 1) kw)).trans
    (comp_poly_bound cw kw wf.coeff wf.deg x.length)), ?_⟩
  have hacc : ∀ a b c', M'.accepts a b c' = M.accepts (f a) b (c'.take (M.rLen (f a))) := fun a b c' => by
    rw [MAProofSystem.accepts, Bool.eq_iff_iff, beq_iff_eq, hev]
  refine (padded_two_thirds_of_le _ (M.rLen (f x)) (M'.rLen x) (hr_le x) hgood).trans (le_of_eq ?_)
  exact congrArg (fun xs : List Word => 3 * xs.length) (List.filter_congr fun _ _ => by rw [hacc])

open Classical in
/-- Downward closure of `InBM_AM` under `CorePolyTimeFn` many-one reductions. -/
theorem amProofSystem_precomp_corePolyTimeFn {L K : Word → Bool}
    {f : Word → Word} (hf : CorePolyTimeFn f) (hLK : ∀ x : Word, L x = K (f x))
    (hK : InBM_AM K) : InBM_AM L := by
  obtain ⟨A, cw, kw, hpb⟩ := hK
  rcases hf with ⟨wf⟩
  let mFn : Word → Word := fun u =>
    List.replicate (A.cr * ((f (fstWord (fstWord u))).length + 1) ^ A.kr) true
  have hmFn : CorePolyTimeFn mFn := core_polyUnary A.cr A.kr (core_comp ⟨wf⟩ (core_fst_of core_fst))
  let R : Word → Bool := fun u =>
    A.accepts (f (fstWord (fstWord u))) ((sndWord (fstWord u)).take (mFn u).length) (sndWord u)
  have hR : CorePolyTimeFn (fun u => [R u]) :=
    (core_comp A.core_acceptsRaw
      (core_pair (core_pair (core_comp ⟨wf⟩ (core_fst_of core_fst))
        (core_take (core_snd_of core_fst) hmFn)) core_snd)).of_eq fun u => rfl
  obtain ⟨prog, c, k, hprog⟩ := (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  let cr' := A.cr * (wf.coeff + 1) ^ A.kr
  let kr' := wf.deg * A.kr
  have hR_pair : ∀ x r π : Word,
      R (pairWord (pairWord x r) π) = A.accepts (f x) (r.take (A.rLen (f x))) π := by
    intro x r π
    simp only [R, mFn, fstWord_pairWord, sndWord_pairWord, List.length_replicate, AMProofSystem.rLen]
  have hev : ∀ x r π, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
      (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true ↔
      A.accepts (f x) (r.take (A.rLen (f x))) π = true := fun x r π => by
    rw [hprog, hR_pair, Option.some.injEq]
  have hr_le : ∀ x : Word, A.rLen (f x) ≤ cr' * (x.length + 1) ^ kr' := fun x =>
    (Nat.mul_le_mul_left A.cr (Nat.pow_le_pow_left (Nat.add_le_add_right (wf.len_le x) 1) A.kr)).trans
      (comp_poly_bound A.cr A.kr wf.coeff wf.deg x.length)
  let A' : AMProofSystem L :=
    { prog := prog, c := c, k := k, cr := cr', kr := kr', total := fun z => ⟨R z, hprog z⟩
      complete := fun x hx => by
        dsimp only
        have hc' : 2 * 2 ^ A.rLen (f x) ≤
            3 * ((wordsOfLen (A.rLen (f x))).filter fun rk =>
              decide (∃ π : Word, A.accepts (f x) rk π = true)).length :=
          (A.complete (f x) (hLK x ▸ hx)).trans (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length)
            (List.filter_congr fun _ _ => Bool.eq_iff_iff.mpr (by
              simp only [decide_eq_true_eq, AMProofSystem.accepts, beq_iff_eq]))))
        refine (padded_two_thirds_of_le _ (A.rLen (f x)) _ (hr_le x) hc').trans (le_of_eq ?_)
        exact congrArg (fun xs : List Word => 3 * xs.length) (List.filter_congr fun _ _ =>
          Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hev]))
      sound := fun x hx => by
        dsimp only
        have hs' : 3 * ((wordsOfLen (A.rLen (f x))).filter fun rk =>
            decide (∃ π : Word, A.accepts (f x) rk π = true)).length ≤ 2 ^ A.rLen (f x) :=
          (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length) (List.filter_congr fun _ _ =>
            Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, AMProofSystem.accepts, beq_iff_eq])))).trans
            (A.sound (f x) (hLK x ▸ hx))
        refine (le_of_eq ?_).trans (padded_one_third_of_le _ (A.rLen (f x)) _ (hr_le x) hs')
        exact congrArg (fun xs : List Word => 3 * xs.length) (List.filter_congr fun _ _ =>
          Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hev])) }
  refine ⟨A', cw * (wf.coeff + 1) ^ kw, wf.deg * kw, fun x hx => ?_⟩
  let mw := cw * (wf.coeff + 1) ^ kw * (x.length + 1) ^ (wf.deg * kw)
  have hmw_le : cw * ((f x).length + 1) ^ kw ≤ mw :=
    (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (Nat.add_le_add_right (wf.len_le x) 1) kw)).trans
      (comp_poly_bound cw kw wf.coeff wf.deg x.length)
  have hacc : ∀ a b c', A'.accepts a b c' = A.accepts (f a) (b.take (A.rLen (f a))) c' := fun a b c' => by
    rw [AMProofSystem.accepts, Bool.eq_iff_iff, beq_iff_eq, hev]
  refine (padded_two_thirds_of_le _ (A.rLen (f x)) (A'.rLen x) (hr_le x) (hpb (f x) (hLK x ▸ hx))).trans
    (Nat.mul_le_mul_left 3 (filter_len_le_of_imp _ fun _ _ hr => ?_))
  rw [decide_eq_true_eq] at hr ⊢
  obtain ⟨π, hlen, ha⟩ := hr
  exact ⟨π, hlen.trans hmw_le, by rw [hacc]; exact ha⟩

open Classical in
private theorem inBM_MA_mask_decodeFormula {L : Word → Bool} (noneVal : Bool)
    (hL : InBM_MA L) :
    InBM_MA (fun x => if (decodeFormula x).isSome then L x else noneVal) := by
  obtain ⟨M, cw, kw, hpb⟩ := hL
  let L' : Word → Bool := fun x => if (decodeFormula x).isSome then L x else noneVal
  let R : Word → Bool := fun z =>
    if (decodeFormula (fstWord (fstWord z))).isSome then M.acceptsRaw z else noneVal
  have hwf : CorePolyTimeFn (fun z => [(decodeFormula (fstWord (fstWord z))).isSome]) :=
    core_comp core_isSome_decodeFormula (core_fst_of core_fst)
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    (core_iteBool hwf M.core_acceptsRaw (core_const [noneVal])).of_eq fun z => by
      dsimp only [R]
      cases (decodeFormula (fstWord (fstWord z))).isSome <;> simp
  obtain ⟨prog, c, k, hprog⟩ :=
    (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  have hev : ∀ x π r, BinaryMachine.evaluate prog (pairWord (pairWord x π) r)
      (c * ((pairWord (pairWord x π) r).length + 1) ^ k) = some true ↔
      (if (decodeFormula x).isSome then M.accepts x π r else noneVal) = true := by
    intro x π r
    rw [hprog, Option.some.injEq]
    dsimp only [R]
    rw [fstWord_pairWord, fstWord_pairWord, M.accepts_eq_raw]
  let M' : MAProofSystem L' :=
    { prog := prog, c := c, k := k, cr := M.cr, kr := M.kr,
      total := fun z => ⟨R z, hprog z⟩
      complete := fun x hx => by
        dsimp only
        cases hdec : (decodeFormula x).isSome
        · simp only [L', hdec, Bool.false_eq_true, ↓reduceIte] at hx
          refine ⟨[], ?_⟩
          have hall : (wordsOfLen (M.cr * (x.length + 1) ^ M.kr)).filter (fun r =>
              decide (BinaryMachine.evaluate prog (pairWord (pairWord x []) r)
                (c * ((pairWord (pairWord x []) r).length + 1) ^ k) = some true)) =
              wordsOfLen (M.cr * (x.length + 1) ^ M.kr) :=
            List.filter_eq_self.mpr fun r _ => decide_eq_true ((hev x [] r).mpr (by simp [hdec, hx]))
          rw [hall, wordsOfLen_length]
          exact Nat.mul_le_mul_right _ (by decide)
        · have hxL : L x = true := by simpa [L', hdec] using hx
          obtain ⟨π, hπ⟩ := M.complete x hxL
          refine ⟨π, hπ.trans (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length)
            (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr ?_)))⟩
          simp only [decide_eq_true_eq, hev, hdec, ↓reduceIte, MAProofSystem.accepts, beq_iff_eq]
      sound := fun x hx => by
        dsimp only
        cases hdec : (decodeFormula x).isSome
        · simp only [L', hdec, Bool.false_eq_true, ↓reduceIte] at hx
          have hnil : (wordsOfLen (M.cr * (x.length + 1) ^ M.kr)).filter (fun r =>
              decide (∃ π : Word, BinaryMachine.evaluate prog (pairWord (pairWord x π) r)
                (c * ((pairWord (pairWord x π) r).length + 1) ^ k) = some true)) = [] :=
            List.filter_eq_nil_iff.mpr fun r _ => by
              rw [decide_eq_true_eq]
              rintro ⟨π, hp⟩
              have h1 := (hev x π r).mp hp
              simp [hdec, hx] at h1
          rw [hnil, List.length_nil, Nat.mul_zero]
          exact Nat.zero_le _
        · have hxL : L x = false := by simpa [L', hdec] using hx
          refine (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length)
            (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr ?_))).trans (M.sound x hxL)
          simp only [decide_eq_true_eq, hev, hdec, ↓reduceIte, MAProofSystem.accepts, beq_iff_eq] }
  refine ⟨M', cw, kw, fun x hx => ?_⟩
  cases hdec : (decodeFormula x).isSome
  · simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hx
    refine ⟨[], Nat.zero_le _, ?_⟩
    have hall : (wordsOfLen (M'.rLen x)).filter (fun r => M'.accepts x [] r) = wordsOfLen (M'.rLen x) :=
      List.filter_eq_self.mpr fun r _ => by
        rw [MAProofSystem.accepts, beq_iff_eq, hev]
        simp [hdec, hx]
    rw [hall, wordsOfLen_length]
    exact Nat.mul_le_mul_right _ (by decide)
  · have hxL : L x = true := by simpa [hdec] using hx
    obtain ⟨π, hlen, hgood⟩ := hpb x hxL
    refine ⟨π, hlen, hgood.trans (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length)
      (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr ?_)))⟩
    simp only [M', MAProofSystem.accepts, beq_iff_eq, hev, hdec, ↓reduceIte]

open Classical in
/-- Exact equivalence between `InBM_MA coSatWord` and `InBM_MA unSatWord`. -/
theorem inBM_MA_coSatWord_iff_unSatWord : InBM_MA coSatWord ↔ InBM_MA unSatWord := by
  constructor
  · intro h
    have hL := inBM_MA_mask_decodeFormula false h
    convert hL using 1
    funext x
    cases hdec : decodeFormula x <;> simp [unSatWord, coSatWord, satWord, hdec]
  · intro h
    have hL := inBM_MA_mask_decodeFormula true h
    convert hL using 1
    funext x
    cases hdec : decodeFormula x <;> simp [unSatWord, coSatWord, satWord, hdec]

open Classical in
private theorem inBM_AM_mask_decodeFormula {L : Word → Bool} (noneVal : Bool)
    (hL : InBM_AM L) :
    InBM_AM (fun x => if (decodeFormula x).isSome then L x else noneVal) := by
  obtain ⟨A, cw, kw, hpb⟩ := hL
  let L' : Word → Bool := fun x => if (decodeFormula x).isSome then L x else noneVal
  let R : Word → Bool := fun z =>
    if (decodeFormula (fstWord (fstWord z))).isSome then A.acceptsRaw z else noneVal
  have hwf : CorePolyTimeFn (fun z => [(decodeFormula (fstWord (fstWord z))).isSome]) :=
    core_comp core_isSome_decodeFormula (core_fst_of core_fst)
  have hR : CorePolyTimeFn (fun z => [R z]) :=
    (core_iteBool hwf A.core_acceptsRaw (core_const [noneVal])).of_eq fun z => by
      dsimp only [R]
      cases (decodeFormula (fstWord (fstWord z))).isSome <;> simp
  obtain ⟨prog, c, k, hprog⟩ :=
    (inBM_P_iff_satInP R).mp ((inBM_P_iff_corePolyTimeFn_singleton R).mpr hR)
  have hev : ∀ x r π, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
      (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true ↔
      (if (decodeFormula x).isSome then A.accepts x r π else noneVal) = true := by
    intro x r π
    rw [hprog, Option.some.injEq]
    dsimp only [R]
    rw [fstWord_pairWord, fstWord_pairWord, A.accepts_eq_raw]
  let A' : AMProofSystem L' :=
    { prog := prog, c := c, k := k, cr := A.cr, kr := A.kr,
      total := fun z => ⟨R z, hprog z⟩
      complete := fun x hx => by
        dsimp only
        cases hdec : (decodeFormula x).isSome
        · simp only [L', hdec, Bool.false_eq_true, ↓reduceIte] at hx
          have hall : (wordsOfLen (A.cr * (x.length + 1) ^ A.kr)).filter (fun r =>
              decide (∃ π : Word, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
                (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)) =
              wordsOfLen (A.cr * (x.length + 1) ^ A.kr) :=
            List.filter_eq_self.mpr fun r _ =>
              decide_eq_true ⟨[], (hev x r []).mpr (by simp [hdec, hx])⟩
          rw [hall, wordsOfLen_length]
          exact Nat.mul_le_mul_right _ (by decide)
        · have hxL : L x = true := by simpa [L', hdec] using hx
          refine (A.complete x hxL).trans (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length)
            (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr ?_)))
          simp only [decide_eq_true_eq, hev, hdec, ↓reduceIte, AMProofSystem.accepts, beq_iff_eq]
      sound := fun x hx => by
        dsimp only
        cases hdec : (decodeFormula x).isSome
        · simp only [L', hdec, Bool.false_eq_true, ↓reduceIte] at hx
          have hnil : (wordsOfLen (A.cr * (x.length + 1) ^ A.kr)).filter (fun r =>
              decide (∃ π : Word, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
                (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)) = [] :=
            List.filter_eq_nil_iff.mpr fun r _ => by
              rw [decide_eq_true_eq]
              rintro ⟨π, hp⟩
              have h1 := (hev x r π).mp hp
              simp [hdec, hx] at h1
          rw [hnil, List.length_nil, Nat.mul_zero]
          exact Nat.zero_le _
        · have hxL : L x = false := by simpa [L', hdec] using hx
          refine (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length)
            (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr ?_))).trans (A.sound x hxL)
          simp only [decide_eq_true_eq, hev, hdec, ↓reduceIte, AMProofSystem.accepts, beq_iff_eq] }
  refine ⟨A', cw, kw, fun x hx => ?_⟩
  cases hdec : (decodeFormula x).isSome
  · simp only [hdec, Bool.false_eq_true, ↓reduceIte] at hx
    have hall : (wordsOfLen (A'.rLen x)).filter (fun r =>
        decide (∃ π : Word, π.length ≤ cw * (x.length + 1) ^ kw ∧ A'.accepts x r π = true)) =
        wordsOfLen (A'.rLen x) :=
      List.filter_eq_self.mpr fun r _ => decide_eq_true ⟨[], Nat.zero_le _, by
        rw [AMProofSystem.accepts, beq_iff_eq, hev]
        simp [hdec, hx]⟩
    rw [hall, wordsOfLen_length]
    exact Nat.mul_le_mul_right _ (by decide)
  · have hxL : L x = true := by simpa [hdec] using hx
    refine (hpb x hxL).trans (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length)
      (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr ?_)))
    simp only [decide_eq_true_eq]
    refine exists_congr fun π => and_congr_right fun _ => ?_
    simp only [A', AMProofSystem.accepts, beq_iff_eq, hev, hdec, ↓reduceIte]

open Classical in
/-- Exact equivalence between `InBM_AM coSatWord` and `InBM_AM unSatWord`. -/
theorem inBM_AM_coSatWord_iff_unSatWord : InBM_AM coSatWord ↔ InBM_AM unSatWord := by
  constructor
  · intro h
    have hL := inBM_AM_mask_decodeFormula false h
    convert hL using 1
    funext x
    cases hdec : decodeFormula x <;> simp [unSatWord, coSatWord, satWord, hdec]
  · intro h
    have hL := inBM_AM_mask_decodeFormula true h
    convert hL using 1
    funext x
    cases hdec : decodeFormula x <;> simp [unSatWord, coSatWord, satWord, hdec]

/-- Definitional characterization of `InBM_MA L`. -/
theorem inBM_MA_iff_exists_pBounded_maProofSystem (L : Word → Bool) :
    InBM_MA L ↔ ∃ M : MAProofSystem L, PolyBoundedMAProofs M := Iff.rfl

/-- Definitional characterization of `InBM_AM L`. -/
theorem inBM_AM_iff_exists_pBounded_amProofSystem (L : Word → Bool) :
    InBM_AM L ↔ ∃ A : AMProofSystem L, PolyBoundedAMProofs A := Iff.rfl

/-- Exact equivalence for Merlin-first `MA`: a polynomially bounded `MAProofSystem` for
`unSatWord` (equivalently `coSatWord`) exists iff `coNP ⊆ MA`. -/
theorem exists_pBounded_maProofSystem_iff_coNP_in_MA :
    (∃ M : MAProofSystem unSatWord, PolyBoundedMAProofs M) ↔
      (∀ L : Word → Bool, InCoNP L → InBM_MA L) := by
  constructor
  · intro hun L hL
    have hco : InBM_MA coSatWord := inBM_MA_coSatWord_iff_unSatWord.mpr hun
    obtain ⟨f, hf, hred⟩ := inBM_NP_cookLevin_reduction hL
    have hLK : ∀ x : Word, L x = coSatWord (f x) := fun x => by
      have hx := congrArg Bool.not (hred x)
      simpa [coSatWord] using hx
    exact maProofSystem_precomp_corePolyTimeFn hf hLK hco
  · intro hall
    exact hall unSatWord unSatWord_mem_inCoNP

/-- Exact equivalence for Arthur-first `AM`: a polynomially bounded `AMProofSystem` for
`unSatWord` (equivalently `coSatWord`) exists iff `coNP ⊆ AM`. -/
theorem exists_pBounded_amProofSystem_iff_coNP_in_AM :
    (∃ A : AMProofSystem unSatWord, PolyBoundedAMProofs A) ↔
      (∀ L : Word → Bool, InCoNP L → InBM_AM L) := by
  constructor
  · intro hun L hL
    have hco : InBM_AM coSatWord := inBM_AM_coSatWord_iff_unSatWord.mpr hun
    obtain ⟨f, hf, hred⟩ := inBM_NP_cookLevin_reduction hL
    have hLK : ∀ x : Word, L x = coSatWord (f x) := fun x => by
      have hx := congrArg Bool.not (hred x)
      simpa [coSatWord] using hx
    exact amProofSystem_precomp_corePolyTimeFn hf hLK hco
  · intro hall
    exact hall unSatWord unSatWord_mem_inCoNP

/-- Any polynomially bounded `MAProofSystem` for `unSatWord` puts all of `coNP` inside `AM`. -/
theorem exists_pBounded_maProofSystem_implies_coNP_in_AM :
    (∃ M : MAProofSystem unSatWord, PolyBoundedMAProofs M) →
      (∀ L : Word → Bool, InCoNP L → InBM_AM L) := fun h L hL =>
  inBM_MA_subset_inBM_AM (exists_pBounded_maProofSystem_iff_coNP_in_MA.mp h L hL)

/-- **Combined `MA` / `AM` Characterization of `coNP` Containment:**
Distinguishes Merlin-first `MAProofSystem` (which characterizes `coNP ⊆ MA` and implies
`coNP ⊆ AM`) from Arthur-first `AMProofSystem` (which characterizes `coNP ⊆ AM`), without
assuming the open equality `AM = MA`. -/
theorem exists_pBounded_maProofSystem_iff_coNP_in_AM :
    ((∃ M : MAProofSystem unSatWord, PolyBoundedMAProofs M) ↔
      (∀ L : Word → Bool, InCoNP L → InBM_MA L)) ∧
    ((∃ A : AMProofSystem unSatWord, PolyBoundedAMProofs A) ↔
      (∀ L : Word → Bool, InCoNP L → InBM_AM L)) ∧
    ((∃ M : MAProofSystem unSatWord, PolyBoundedMAProofs M) →
      (∀ L : Word → Bool, InCoNP L → InBM_AM L)) :=
  ⟨exists_pBounded_maProofSystem_iff_coNP_in_MA,
   exists_pBounded_amProofSystem_iff_coNP_in_AM,
   exists_pBounded_maProofSystem_implies_coNP_in_AM⟩

/-! ### Section 6: Boppana–Håstad–Zachos Collapse (`coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ`) -/

/-- Enumeration of all binary words of length at most `U`, partitioned by length. -/
def allWordsUpTo (U : Nat) : List Word :=
  (List.range (U + 1)).flatMap wordsOfLen

/-- Membership in `allWordsUpTo U` characterizes `w.length ≤ U`. -/
theorem mem_allWordsUpTo (U : Nat) (w : Word) : w ∈ allWordsUpTo U ↔ w.length ≤ U := by
  simp only [allWordsUpTo, List.mem_flatMap, List.mem_range, mem_wordsOfLen_iff]
  constructor
  · rintro ⟨m, hm, rfl⟩; omega
  · intro h; exact ⟨w.length, by omega, rfl⟩

/-- `allWordsUpTo U` has strictly fewer than `2 ^ (U + 1)` elements (`∑_{m ≤ U} 2^m = 2^(U+1) - 1`). -/
theorem allWordsUpTo_length_lt : ∀ U : Nat, (allWordsUpTo U).length < 2 ^ (U + 1)
  | 0 => by simp [allWordsUpTo, wordsOfLen]
  | U + 1 => by
      have ih := allWordsUpTo_length_lt U
      have heq : allWordsUpTo (U + 1) = allWordsUpTo U ++ wordsOfLen (U + 1) := by
        simp only [allWordsUpTo, List.range_succ, List.flatMap_append, List.flatMap_singleton]
      rw [heq, List.length_append, wordsOfLen_length, Nat.pow_succ']
      omega

private theorem pow_two_add_le_mul (n d : Nat) :
    (n + 2) ^ d ≤ 2 ^ d * (n + 1) ^ d := by
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by omega) d

private theorem pairWord_bound_le (x u : Word) (d0 : Nat) (hu : u.length ≤ (x.length + 2) ^ d0) :
    (pairWord x u).length + 1 ≤ (2 ^ d0 + 2) * (x.length + 1) ^ max d0 1 := by
  rw [pairWord_length]
  have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
  have h1 : (x.length + 1) ^ 1 ≤ (x.length + 1) ^ max d0 1 :=
    Nat.pow_le_pow_right hn1 (le_max_right d0 1)
  have hd : (x.length + 1) ^ d0 ≤ (x.length + 1) ^ max d0 1 :=
    Nat.pow_le_pow_right hn1 (le_max_left d0 1)
  have hu' : u.length ≤ 2 ^ d0 * (x.length + 1) ^ max d0 1 :=
    hu.trans ((pow_two_add_le_mul x.length d0).trans (Nat.mul_le_mul_left _ hd))
  have hx' : 2 * x.length + 2 ≤ 2 * (x.length + 1) ^ max d0 1 := by
    calc 2 * x.length + 2 = 2 * (x.length + 1) ^ 1 := by ring
      _ ≤ 2 * (x.length + 1) ^ max d0 1 := Nat.mul_le_mul_left 2 h1
  calc 2 * x.length + u.length + 1 + 1
      = (2 * x.length + 2) + u.length := by ring
    _ ≤ 2 * (x.length + 1) ^ max d0 1 + 2 ^ d0 * (x.length + 1) ^ max d0 1 :=
          Nat.add_le_add hx' hu'
    _ = (2 ^ d0 + 2) * (x.length + 1) ^ max d0 1 := by ring

open Classical in
private theorem sigma2_to_inner_coNP {L : Word → Bool} (hL : InBM_SigmaP 2 L) :
    ∃ (d0 : Nat) (K : Word → Bool), InCoNP K ∧
      ∀ x : Word, L x = true ↔ ∃ u : Word, u.length ≤ (x.length + 2) ^ d0 ∧ K (pairWord x u) = true := by
  rcases hL with ⟨degs, R_dec, hR_dec_bm, hspec⟩
  let d0 := degs 0
  let d1 := degs 1
  have hR_dec : CorePolyTimeFn (fun z => [R_dec z]) :=
    (inBM_P_iff_corePolyTimeFn_singleton R_dec).mp hR_dec_bm
  let K_neg : Word → Bool := fun z =>
    altQuantSatBool true 1 (fun _ => d1) (fun w => !(R_dec w)) z
  let K : Word → Bool := fun z => !(K_neg z)
  have hK_inCoNP : InCoNP K := by
    let R_k : Word → Bool := fun p =>
      decide ((sndWord p).length ≤ ((fstWord p).length + 2) ^ d1) &&
        !(R_dec (pairWord (fstWord p) (sndWord p)))
    have hR_pair : CorePolyTimeFn (fun p => [R_dec (pairWord (fstWord p) (sndWord p))]) :=
      core_comp hR_dec (core_pair core_fst core_snd)
    have hRk : CorePolyTimeFn (fun p => [R_k p]) :=
      (core_and_b (core_unaryLenLe core_snd (core_polyPlusTwoUnary core_fst d1))
        (core_not_b hR_pair)).of_eq fun p => by simp only [R_k, List.length_replicate]
    refine inBM_NP_of_polyCheck (L := fun z => !K z) R_k hRk (2 ^ d1) d1 (fun z pf hacc => ?_)
      (fun z hz => ?_)
    · rw [← pairWord_eq_pairProof] at hacc
      dsimp only [R_k] at hacc
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq,
        Bool.not_eq_true'] at hacc
      have hsat : altQuantSat true 1 (fun _ => d1) (fun w => !(R_dec w)) z := by
        refine ⟨pf, hacc.1, ?_⟩
        dsimp only [altQuantSat]
        simp [hacc.2]
      have hneg : K_neg z = true :=
        (altQuantSatBool_iff true 1 (fun _ => d1) (fun w => !(R_dec w)) z).mpr hsat
      simp [K, hneg]
    · have hneg : K_neg z = true := by simpa [K] using hz
      obtain ⟨pf, hlen, hpf⟩ :=
        (altQuantSatBool_iff true 1 (fun _ => d1) (fun w => !(R_dec w)) z).mp hneg
      have hlen' : pf.length ≤ 2 ^ d1 * (z.length + 1) ^ d1 :=
        hlen.trans (pow_two_add_le_mul z.length d1)
      refine ⟨pf, hlen', ?_⟩
      rw [← pairWord_eq_pairProof]
      dsimp only [R_k]
      simp only [fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hlen, hpf⟩
  refine ⟨d0, K, hK_inCoNP, fun x => ?_⟩
  rw [hspec x]
  change (∃ u : Word, u.length ≤ (x.length + 2) ^ d0 ∧
      altQuantSat false 1 (fun j => degs j.succ) R_dec (pairWord x u)) ↔ _
  refine exists_congr fun u => and_congr_right fun _ => ?_
  have hsucc : (fun j : Fin 1 => degs j.succ) = fun _ => d1 := by
    funext j; rw [Fin.eq_zero j]; rfl
  rw [hsucc]
  constructor
  · intro hfa
    have hnot : ¬ altQuantSat true 1 (fun _ => d1) (fun w => !(R_dec w)) (pairWord x u) := by
      rintro ⟨v, hv, hrv⟩
      dsimp only [altQuantSat] at hrv
      have htrue : R_dec (pairWord (pairWord x u) v) = true := hfa v hv
      rw [htrue] at hrv
      cases hrv
    cases hkn : K_neg (pairWord x u) with
    | false => simp [K, hkn]
    | true => exact absurd ((altQuantSatBool_iff ..).mp hkn) hnot
  · intro hk v hv
    have hkf : K_neg (pairWord x u) = false := by simpa [K] using hk
    dsimp only [altQuantSat]
    cases hrv : R_dec (pairWord (pairWord x u) v) with
    | true => rfl
    | false =>
        have hsat : altQuantSat true 1 (fun _ => d1) (fun w => !(R_dec w)) (pairWord x u) :=
          ⟨v, hv, by dsimp only [altQuantSat]; simp [hrv]⟩
        dsimp only [K_neg] at hkf
        rw [(altQuantSatBool_iff ..).mpr hsat] at hkf
        cases hkf

open Classical in
/-- **BHZ Level-2 Simulation (`coNP ⊆ AM ⇒ Σ₂ᵖ ⊆ AM`):**
If every language in `coNP` belongs to `AM`, then every `Σ₂ᵖ` (`InBM_SigmaP 2`) language
lies in `InBM_AM`, obtained by amplifying the inner `coNP` AM protocol below `2 ^ (-(U + 4))`
and taking a union bound over all `2 ^ d0` outer existential witnesses `|u| ≤ (|x| + 2) ^ d0`. -/
theorem coNP_in_AM_implies_sigma2_in_AM
    (hCoAM : ∀ K : Word → Bool, InCoNP K → InBM_AM K)
    {L : Word → Bool} (hL : InBM_SigmaP 2 L) : InBM_AM L := by
  obtain ⟨d0, K, hK_inCoNP, hL_iff_K⟩ := sigma2_to_inner_coNP hL
  obtain ⟨A0, cw0, kw0, hpb0⟩ := hCoAM K hK_inCoNP
  let cAmp := 2 ^ d0
  let kAmp := d0
  let cZ := 2 ^ d0 + 2
  let kZ := max d0 1
  let cM := A0.cr * cZ ^ A0.kr
  let kM := kZ * A0.kr
  let cr' := 16 * (cAmp + 4) * cM
  let kr' := kAmp + kM
  let cB := cw0 * cZ ^ kw0
  let kB := kZ * kw0
  let xFn : Word → Word := fun v => fstWord (fstWord v)
  let rFn : Word → Word := fun v => sndWord (fstWord v)
  let uFn : Word → Word := fun v => fstWord (sndWord v)
  let WFn : Word → Word := fun v => sndWord (sndWord v)
  let zFn : Word → Word := fun v => pairWord (xFn v) (uFn v)
  have hxFn : CorePolyTimeFn xFn := core_fst_of core_fst
  have hrFn : CorePolyTimeFn rFn := core_snd_of core_fst
  have huFn : CorePolyTimeFn uFn := core_fst_of core_snd
  have hWFn : CorePolyTimeFn WFn := core_snd_of core_snd
  have hzFn : CorePolyTimeFn zFn := core_pair hxFn huFn
  let UFn : Word → Word := fun v => List.replicate (((xFn v).length + 2) ^ d0) true
  have hUFn : CorePolyTimeFn UFn := core_polyPlusTwoUnary hxFn d0
  let mZFn : Word → Word := fun v => List.replicate (A0.cr * ((zFn v).length + 1) ^ A0.kr) true
  have hmZFn : CorePolyTimeFn mZFn := core_polyUnary A0.cr A0.kr hzFn
  let BFn : Word → Word := fun v => List.replicate (cw0 * ((zFn v).length + 1) ^ kw0) true
  have hBFn : CorePolyTimeFn BFn := core_polyUnary cw0 kw0 hzFn
  let sBaseFn : Word → Word := fun v => List.replicate (cAmp * ((xFn v).length + 1) ^ kAmp) true
  have hsBaseFn : CorePolyTimeFn sBaseFn := core_polyUnary cAmp kAmp hxFn
  let sFn : Word → Word := fun v => List.replicate (8 * (sBaseFn v).length + 32) true
  have hsFn : CorePolyTimeFn sFn := core_linearUnary hsBaseFn 8 32
  let bFn : Word → Word := fun v => List.replicate (2 * (sFn v).length) true
  have hbFn : CorePolyTimeFn bFn := core_linearUnary hsFn 2 0
  let sliceAcc : Word → Nat → Bool := fun v j =>
    let rk := ((rFn v).drop (j * (mZFn v).length)).take (mZFn v).length
    let wj := slotDecode (WFn v) ((BFn v).length + 1) j
    decide (wj.length ≤ (BFn v).length) && A0.accepts (zFn v) rk wj
  have hsliceAcc : CorePolyTimeFn (fun p => [sliceAcc (fstWord p) (sndWord p).length]) := by
    have hrSlice : CorePolyTimeFn (fun p =>
        ((rFn (fstWord p)).drop ((sndWord p).length * (mZFn (fstWord p)).length)).take
          (mZFn (fstWord p)).length) :=
      (core_take (core_drop (core_comp hrFn core_fst)
        (core_unaryLenMul core_snd (core_comp hmZFn core_fst))) (core_comp hmZFn core_fst)).of_eq
        fun p => by simp only [List.length_replicate]
    have hwj : CorePolyTimeFn (fun p =>
        slotDecode (WFn (fstWord p)) ((BFn (fstWord p)).length + 1) (sndWord p).length) :=
      (core_slotDecode (core_comp hWFn core_fst)
        (core_consBit_of (core_comp hBFn core_fst) true) core_snd).of_eq fun p => by
        simp only [List.length_cons]
    have hle := core_unaryLenLe hwj (core_comp hBFn core_fst)
    have hacc : CorePolyTimeFn (fun p =>
        [A0.accepts (zFn (fstWord p))
          (((rFn (fstWord p)).drop ((sndWord p).length * (mZFn (fstWord p)).length)).take
            (mZFn (fstWord p)).length)
          (slotDecode (WFn (fstWord p)) ((BFn (fstWord p)).length + 1) (sndWord p).length)]) :=
      (core_comp A0.core_acceptsRaw
        (core_pair (core_pair (core_comp hzFn core_fst) hrSlice) hwj)).of_eq fun p => by
        simp [AMProofSystem.accepts, AMProofSystem.acceptsRaw]
    exact (core_and_b hle hacc).of_eq fun p => rfl
  let R_acc : Word → Bool := fun v =>
    decide ((uFn v).length ≤ (UFn v).length) &&
      decide ((sFn v).length + 1 ≤ ((List.range (bFn v).length).countP (sliceAcc v)))
  have hR_acc : CorePolyTimeFn (fun v => [R_acc v]) :=
    (core_and_b (core_unaryLenLe huFn hUFn)
      (core_unaryLenLe (core_consBit_of hsFn true) (core_boundedCount hbFn hsliceAcc))).of_eq
      fun v => by simp only [R_acc, List.length_cons, List.length_replicate]
  obtain ⟨prog, c, k, hprog⟩ :=
    (inBM_P_iff_satInP R_acc).mp ((inBM_P_iff_corePolyTimeFn_singleton R_acc).mpr hR_acc)
  have hR_pair : ∀ x r u W : Word,
      R_acc (pairWord (pairWord x r) (pairWord u W)) =
        (decide (u.length ≤ (x.length + 2) ^ d0) &&
          decide (8 * (cAmp * (x.length + 1) ^ kAmp + 4) <
            ((List.range (2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)))).countP fun j =>
              decide ((slotDecode W (cw0 * ((pairWord x u).length + 1) ^ kw0 + 1) j).length ≤
                cw0 * ((pairWord x u).length + 1) ^ kw0) &&
              A0.accepts (pairWord x u)
                ((r.drop (j * A0.rLen (pairWord x u))).take (A0.rLen (pairWord x u)))
                (slotDecode W (cw0 * ((pairWord x u).length + 1) ^ kw0 + 1) j)))) := by
    intro x r u W
    have hs_eq : (sFn (pairWord (pairWord x r) (pairWord u W))).length =
        8 * (cAmp * (x.length + 1) ^ kAmp + 4) := by
      simp only [sFn, sBaseFn, xFn, fstWord_pairWord, List.length_replicate]; ring
    have hb_eq : (bFn (pairWord (pairWord x r) (pairWord u W))).length =
        2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) := by
      simp only [bFn, sFn, sBaseFn, xFn, fstWord_pairWord, List.length_replicate]; ring
    have hu_eq : (uFn (pairWord (pairWord x r) (pairWord u W))) = u := by
      simp only [uFn, fstWord_pairWord, sndWord_pairWord]
    have hU_eq : (UFn (pairWord (pairWord x r) (pairWord u W))).length = (x.length + 2) ^ d0 := by
      simp only [UFn, xFn, fstWord_pairWord, List.length_replicate]
    have hslice_eq : sliceAcc (pairWord (pairWord x r) (pairWord u W)) = fun j =>
        decide ((slotDecode W (cw0 * ((pairWord x u).length + 1) ^ kw0 + 1) j).length ≤
          cw0 * ((pairWord x u).length + 1) ^ kw0) &&
        A0.accepts (pairWord x u)
          ((r.drop (j * A0.rLen (pairWord x u))).take (A0.rLen (pairWord x u)))
          (slotDecode W (cw0 * ((pairWord x u).length + 1) ^ kw0 + 1) j) := by
      funext j
      simp only [sliceAcc, zFn, xFn, rFn, uFn, WFn, BFn, mZFn, fstWord_pairWord, sndWord_pairWord,
        List.length_replicate, AMProofSystem.rLen]
    dsimp only [R_acc]
    rw [hu_eq, hU_eq, hs_eq, hb_eq, hslice_eq]
    rfl
  have hmZ_le : ∀ x u : Word, u.length ≤ (x.length + 2) ^ d0 →
      2 * (8 * (cAmp * (x.length + 1) ^ kAmp + 4)) * A0.rLen (pairWord x u) ≤
        cr' * (x.length + 1) ^ kr' := by
    intro x u hu
    have hmz : A0.rLen (pairWord x u) ≤ cM * (x.length + 1) ^ kM := by
      calc A0.rLen (pairWord x u)
          ≤ A0.cr * (cZ * (x.length + 1) ^ kZ) ^ A0.kr :=
              Nat.mul_le_mul_left A0.cr (Nat.pow_le_pow_left (pairWord_bound_le x u d0 hu) A0.kr)
        _ = cM * (x.length + 1) ^ kM := by
              dsimp only [cM, kM]; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ hmz)
      (two_mul_eight_poly_le cAmp kAmp cM kM x.length)
  have hBz_le : ∀ x u : Word, u.length ≤ (x.length + 2) ^ d0 →
      cw0 * ((pairWord x u).length + 1) ^ kw0 ≤ cB * (x.length + 1) ^ kB := fun x u hu => by
    calc cw0 * ((pairWord x u).length + 1) ^ kw0
        ≤ cw0 * (cZ * (x.length + 1) ^ kZ) ^ kw0 :=
            Nat.mul_le_mul_left cw0 (Nat.pow_le_pow_left (pairWord_bound_le x u d0 hu) kw0)
      _ = cB * (x.length + 1) ^ kB := by
            dsimp only [cB, kB]; rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
  have hcomp_err : ∀ x : Word, L x = true →
      2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        !(decide (∃ π : Word,
          π.length ≤ (2 * cZ + 16 * (cAmp + 4) * (cB + 1) + 1) *
            (x.length + 1) ^ (max kZ (kAmp + kB)) ∧
          R_acc (pairWord (pairWord x r) π) = true))).length < 2 ^ (cr' * (x.length + 1) ^ kr') := by
    intro x hx
    obtain ⟨u, hu_len, hKu⟩ := (hL_iff_K x).mp hx
    let z := pairWord x u
    let Bz := cw0 * (z.length + 1) ^ kw0
    let mz := A0.rLen z
    let t := cAmp * (x.length + 1) ^ kAmp
    let s := 8 * (t + 4)
    have hpb_u := hpb0 z hKu
    have hbad : 3 * ((wordsOfLen mz).filter fun rk =>
        !(decide (∃ w : Word, w.length ≤ Bz ∧ A0.accepts z rk w = true))).length ≤ 2 ^ mz := by
      rw [← wordsOfLen_length mz] at hpb_u ⊢
      exact filter_neg_le_of_two_thirds _ _ hpb_u
    have hpad := padded_block_error_lt_two_pow_sub
      (fun rk => !(decide (∃ w : Word, w.length ≤ Bz ∧ A0.accepts z rk w = true)))
      mz t (cr' * (x.length + 1) ^ kr') (hmZ_le x u hu_len) hbad
    have hsub : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        !(decide (∃ π : Word,
          π.length ≤ (2 * cZ + 16 * (cAmp + 4) * (cB + 1) + 1) *
            (x.length + 1) ^ (max kZ (kAmp + kB)) ∧
          R_acc (pairWord (pairWord x r) π) = true))).length ≤
        ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          decide (s ≤ blockCount
            (fun rk => !(decide (∃ w : Word, w.length ≤ Bz ∧ A0.accepts z rk w = true)))
            mz (2 * s) (r.take (2 * s * mz)))).length := by
      refine filter_len_le_of_imp _ fun r _ hr => ?_
      rw [Bool.not_eq_true', decide_eq_false_iff_not] at hr
      rw [decide_eq_true_eq, blockCount_take_mul]
      by_contra hlt_cnt
      rw [not_le] at hlt_cnt
      let G : Word → Bool := fun rk => decide (∃ w : Word, w.length ≤ Bz ∧ A0.accepts z rk w = true)
      have hcntNeg : blockCount (fun rk => !(G rk)) mz (2 * s) r < s := by
        simpa only [G] using hlt_cnt
      have hsum := blockCount_add_neg G mz (2 * s) r
      have hs_gt : s < blockCount G mz (2 * s) r := by omega
      let Pslot : Nat → Word → Bool := fun j w =>
        if G ((r.drop (j * mz)).take mz) = true then A0.accepts z ((r.drop (j * mz)).take mz) w
        else true
      have hex : ∀ j < 2 * s, ∃ w : Word, w.length ≤ Bz ∧ Pslot j w = true := by
        intro j _
        by_cases hG : G ((r.drop (j * mz)).take mz) = true
        · simp only [Pslot, hG, ↓reduceIte]
          exact decide_eq_true_eq.mp hG
        · exact ⟨[], Nat.zero_le _, by simp [Pslot, hG]⟩
      obtain ⟨W, hWlen, hWslot⟩ := skolemizeBoundedExists (2 * s) Bz Pslot hex
      have hacc_r : R_acc (pairWord (pairWord x r) (pairWord u W)) = true := by
        rw [hR_pair, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
        refine ⟨hu_len, ?_⟩
        have hbc := blockCount_eq_countP_slices G mz (2 * s) r
        rw [hbc] at hs_gt
        refine Nat.lt_of_lt_of_le hs_gt (List.countP_mono_left fun j hj => ?_)
        intro hGj
        rw [List.mem_range] at hj
        obtain ⟨hlen_w, hps⟩ := hWslot j hj
        simp only [Pslot, hGj, ↓reduceIte] at hps
        exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hlen_w, hps⟩
      have hplen : (pairWord u W).length ≤
          (2 * cZ + 16 * (cAmp + 4) * (cB + 1) + 1) * (x.length + 1) ^ (max kZ (kAmp + kB)) := by
        rw [pairWord_length, hWlen]
        have hu_le : u.length ≤ cZ * (x.length + 1) ^ kZ := by
          have hub : u.length ≤ (pairWord x u).length + 1 := by rw [pairWord_length]; omega
          exact hub.trans (pairWord_bound_le x u d0 hu_len)
        exact pairWord_amp_bound u.length Bz cAmp kAmp cZ kZ cB kB x.length hu_le (hBz_le x u hu_len)
      exact hr ⟨pairWord u W, hplen, hacc_r⟩
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ hsub) hpad
  have hsnd_err : ∀ x : Word, L x = false →
      3 * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        decide (∃ π : Word, R_acc (pairWord (pairWord x r) π) = true)).length ≤
        2 ^ (cr' * (x.length + 1) ^ kr') := by
    intro x hx
    let U := (x.length + 2) ^ d0
    let t := cAmp * (x.length + 1) ^ kAmp
    let s := 8 * (t + 4)
    let badPred : Word → Word → Bool := fun u r =>
      decide (s ≤ blockCount (fun rk => decide (∃ w : Word, A0.accepts (pairWord x u) rk w = true))
        (A0.rLen (pairWord x u)) (2 * s) (r.take (2 * s * A0.rLen (pairWord x u))))
    have hbadU_lt : ∀ u ∈ allWordsUpTo U,
        2 ^ (t + 4) * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          badPred u r).length < 2 ^ (cr' * (x.length + 1) ^ kr') := by
      intro u hu
      have hu_len : u.length ≤ U := (mem_allWordsUpTo U u).mp hu
      have hKf : K (pairWord x u) = false := by
        cases hku : K (pairWord x u) with
        | false => rfl
        | true =>
            have hlt := (hL_iff_K x).mpr ⟨u, hu_len, hku⟩
            rw [hlt] at hx
            cases hx
      have hsnd0 : 3 * ((wordsOfLen (A0.rLen (pairWord x u))).filter fun rk =>
          decide (∃ w : Word, A0.accepts (pairWord x u) rk w = true)).length ≤
          2 ^ (A0.rLen (pairWord x u)) := by
        simpa only [AMProofSystem.accepts, AMProofSystem.rLen, beq_iff_eq] using
          A0.sound (pairWord x u) hKf
      exact padded_block_error_lt_two_pow_sub
        (fun rk => decide (∃ w : Word, A0.accepts (pairWord x u) rk w = true))
        (A0.rLen (pairWord x u)) t (cr' * (x.length + 1) ^ kr') (hmZ_le x u hu_len) hsnd0
    have hsub : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
        decide (∃ π : Word, R_acc (pairWord (pairWord x r) π) = true)).length ≤
        ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          decide (∃ u ∈ allWordsUpTo U, badPred u r = true)).length := by
      refine filter_len_le_of_imp _ fun r _ hr => ?_
      rw [decide_eq_true_eq] at hr ⊢
      obtain ⟨π, hπ⟩ := hr
      have hπ' : R_acc (pairWord (pairWord x r) (pairWord (fstWord π) (sndWord π))) = true := by
        have heq : R_acc (pairWord (pairWord x r) π) =
            R_acc (pairWord (pairWord x r) (pairWord (fstWord π) (sndWord π))) := by
          simp only [R_acc, sliceAcc, uFn, WFn, zFn, xFn, rFn, BFn, mZFn, UFn, sFn, bFn, sBaseFn,
            fstWord_pairWord, sndWord_pairWord]
        rwa [← heq]
      rw [hR_pair, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hπ'
      have hlt_cnt : s < ((List.range (2 * s)).countP fun j =>
          decide (∃ w : Word, A0.accepts (pairWord x (fstWord π))
            ((r.drop (j * A0.rLen (pairWord x (fstWord π)))).take
              (A0.rLen (pairWord x (fstWord π)))) w = true)) :=
        hπ'.2.trans_le (List.countP_mono_left fun j _ hj => by
          rw [Bool.and_eq_true, decide_eq_true_eq] at hj
          exact decide_eq_true ⟨_, hj.2⟩)
      refine ⟨fstWord π, (mem_allWordsUpTo U (fstWord π)).mpr hπ'.1, ?_⟩
      dsimp only [badPred]
      rw [decide_eq_true_eq, blockCount_take_mul, blockCount_eq_countP_slices]
      exact hlt_cnt.le
    have hcover := hsub.trans (filter_exists_mem_length_le _ (allWordsUpTo U) badPred)
    have hne : allWordsUpTo U ≠ [] := fun he => by
      have hm : [] ∈ allWordsUpTo U := (mem_allWordsUpTo U []).mpr (Nat.zero_le _)
      rw [he] at hm; cases hm
    have hsum_lt := mul_sum_lt_length_mul (allWordsUpTo U) hne
      (fun u => ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r => badPred u r).length)
      (2 ^ (t + 4)) (2 ^ (cr' * (x.length + 1) ^ kr')) hbadU_lt
    have hU_le_t : U ≤ t := pow_two_add_le_mul x.length d0
    have h3len : 3 * (allWordsUpTo U).length < 2 ^ (t + 4) := by
      have hltU := allWordsUpTo_length_lt U
      have hp1 : 2 ^ (U + 3) ≤ 2 ^ (t + 4) := Nat.pow_le_pow_right (by decide) (by omega)
      calc 3 * (allWordsUpTo U).length < 3 * 2 ^ (U + 1) := Nat.mul_lt_mul_of_pos_left hltU (by decide)
        _ ≤ 4 * 2 ^ (U + 1) := by omega
        _ = 2 ^ (U + 3) := by rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_add]; ring_nf
        _ ≤ 2 ^ (t + 4) := hp1
    have htot_lt : 2 ^ (t + 4) * (3 * ((allWordsUpTo U).map fun u =>
        ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r => badPred u r).length).sum) <
        2 ^ (t + 4) * 2 ^ (cr' * (x.length + 1) ^ kr') := by
      calc _ = 3 * (2 ^ (t + 4) * ((allWordsUpTo U).map fun u =>
                ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r => badPred u r).length).sum) := by ring
        _ < 3 * ((allWordsUpTo U).length * 2 ^ (cr' * (x.length + 1) ^ kr')) :=
            Nat.mul_lt_mul_of_pos_left hsum_lt (by decide)
        _ = (3 * (allWordsUpTo U).length) * 2 ^ (cr' * (x.length + 1) ^ kr') := by ring
        _ < 2 ^ (t + 4) * 2 ^ (cr' * (x.length + 1) ^ kr') :=
            Nat.mul_lt_mul_of_pos_right h3len (Nat.two_pow_pos _)
    exact (Nat.mul_le_mul_left 3 hcover).trans (Nat.lt_of_mul_lt_mul_left htot_lt).le
  let cw' := 2 * cZ + 16 * (cAmp + 4) * (cB + 1) + 1
  let kw' := max kZ (kAmp + kB)
  have hcomp_23 : ∀ x : Word, L x = true →
      2 * (wordsOfLen (cr' * (x.length + 1) ^ kr')).length ≤
        3 * ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
          decide (∃ π : Word, π.length ≤ cw' * (x.length + 1) ^ kw' ∧
            R_acc (pairWord (pairWord x r) π) = true)).length := by
    intro x hx
    have h16 : 16 ≤ 2 ^ (cAmp * (x.length + 1) ^ kAmp + 4) := by
      simpa using Nat.pow_le_pow_right (by decide : 1 ≤ 2)
        (by omega : 4 ≤ cAmp * (x.length + 1) ^ kAmp + 4)
    refine two_thirds_of_sixteen_lt _ _ ?_
    rw [wordsOfLen_length]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ h16) (hcomp_err x hx)
  let A' : AMProofSystem L :=
    { prog := prog
      c := c
      k := k
      cr := cr'
      kr := kr'
      total := fun z => ⟨R_acc z, hprog z⟩
      complete := fun x hx => by
        dsimp only
        rw [← wordsOfLen_length]
        refine (hcomp_23 x hx).trans (Nat.mul_le_mul_left 3 (filter_len_le_of_imp _ fun r _ hr => ?_))
        simp only [decide_eq_true_eq, hprog, Option.some.injEq] at hr ⊢
        obtain ⟨π, _, hR⟩ := hr
        exact ⟨π, hR⟩
      sound := fun x hx => by
        dsimp only
        have hs := hsnd_err x hx
        have heq : ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
            decide (∃ π : Word, BinaryMachine.evaluate prog (pairWord (pairWord x r) π)
              (c * ((pairWord (pairWord x r) π).length + 1) ^ k) = some true)).length =
            ((wordsOfLen (cr' * (x.length + 1) ^ kr')).filter fun r =>
              decide (∃ π : Word, R_acc (pairWord (pairWord x r) π) = true)).length :=
          congrArg List.length (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by
            simp only [decide_eq_true_eq, hprog, Option.some.injEq]))
        rw [heq]
        exact hs }
  refine ⟨A', cw', kw', fun x hx => ?_⟩
  have hc := hcomp_23 x hx
  have hrEq : A'.rLen x = cr' * (x.length + 1) ^ kr' := rfl
  have hacc : ∀ π r, A'.accepts x r π = R_acc (pairWord (pairWord x r) π) := fun π r => by
    change (BinaryMachine.evaluate prog (pairWord (pairWord x r) π) _ == some true) = _
    rw [hprog]
    cases R_acc (pairWord (pairWord x r) π) <;> rfl
  rw [hrEq, ← wordsOfLen_length]
  refine hc.trans (le_of_eq (congrArg (fun xs : List Word => 3 * xs.length)
    (List.filter_congr fun r _ => Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, hacc]))))

/-- Commutativity of bitwise word XOR. -/
theorem wordXor_comm (u v : Word) : wordXor u v = wordXor v u := by
  induction u generalizing v with
  | nil => cases v <;> simp [wordXor]
  | cons a as ih => cases v with
    | nil => simp [wordXor]
    | cons b bs =>
        dsimp only [wordXor] at ih ⊢
        simp only [List.zipWith_cons_cons, Bool.xor_comm a b, ih bs]

/-- Finite list of all `k`-tuples of `M`-bit words. -/
def wordTuples : Nat → Nat → List (List Word)
  | 0, _ => [[]]
  | k + 1, M => (wordsOfLen M).flatMap fun s => (wordTuples k M).map (s :: ·)

/-- Cardinality of `wordTuples k M` is `(2 ^ M) ^ k`. -/
theorem wordTuples_length : ∀ k M : Nat, (wordTuples k M).length = (2 ^ M) ^ k
  | 0, _ => rfl
  | k + 1, M => by
      simp only [wordTuples, List.length_flatMap, List.length_map, wordTuples_length k M,
        sum_map_const_nat, wordsOfLen_length, Nat.pow_succ, Nat.mul_comm]

/-- Membership in `wordTuples k M` characterizes length-`k` lists of length-`M` words. -/
theorem mem_wordTuples_iff : ∀ (k M : Nat) (ss : List Word),
    ss ∈ wordTuples k M ↔ ss.length = k ∧ ∀ s ∈ ss, s.length = M
  | 0, _, ss => by cases ss <;> simp [wordTuples]
  | k + 1, M, ss => by
      cases ss with
      | nil => simp [wordTuples]
      | cons s rest =>
          simp only [wordTuples, List.mem_flatMap, List.mem_map, mem_wordsOfLen_iff,
            List.cons.injEq, List.length_cons, Nat.succ.injEq]
          constructor
          · rintro ⟨a, ha, t, ht, h1, h2⟩
            subst h1 h2
            have ihr := (mem_wordTuples_iff k M t).mp ht
            exact ⟨ihr.1, fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha) (ihr.2 x)⟩
          · rintro ⟨hlen, hall⟩
            exact ⟨s, hall s List.mem_cons_self, rest,
              (mem_wordTuples_iff k M rest).mpr ⟨hlen, fun x hx => hall x (List.mem_cons_of_mem s hx)⟩,
              rfl, rfl⟩

/-- Number of `k`-tuples `ss` such that `B (wordXor r s)` holds for every `s ∈ ss`. -/
theorem wordTuples_all_count (M : Nat) (B : Word → Bool) (r : Word) (hr : r.length = M) :
    ∀ k : Nat, ((wordTuples k M).filter fun ss => ss.all fun s => B (wordXor r s)).length =
      ((wordsOfLen M).filter B).length ^ k
  | 0 => by simp [wordTuples, List.filter_cons]
  | k + 1 => by
      have ih := wordTuples_all_count M B r hr k
      rw [wordTuples, filter_len_eq_sum, bt_sum_flatMap_nat]
      have hmap : ((wordsOfLen M).map fun s =>
          (((wordTuples k M).map (s :: ·)).map fun ss =>
            if ss.all (fun u => B (wordXor r u)) = true then 1 else 0).sum) =
          ((wordsOfLen M).map fun s =>
            (if B (wordXor r s) = true then 1 else 0) * ((wordsOfLen M).filter B).length ^ k) := by
        refine List.map_congr_left fun s _ => ?_
        rw [List.map_map]
        cases hs : B (wordXor r s) with
        | false => simp [Function.comp_def, hs]
        | true =>
            have hin : ((wordTuples k M).map ((fun ss =>
                if (ss.all fun u => B (wordXor r u)) = true then 1 else 0) ∘ fun x => s :: x)) =
                ((wordTuples k M).map fun x =>
                  if x.all (fun u => B (wordXor r u)) = true then 1 else 0) :=
              List.map_congr_left fun x _ => by simp [hs]
            rw [hin, ← filter_len_eq_sum, ih]
            simp
      rw [hmap, sum_map_mul_right_nat, ← filter_len_eq_sum]
      have hxor : ((wordsOfLen M).filter fun s => B (wordXor r s)).length =
          ((wordsOfLen M).filter B).length := by
        have hc : ((wordsOfLen M).filter fun s => B (wordXor r s)).length =
            ((wordsOfLen M).filter fun s => B (wordXor s r)).length :=
          congrArg List.length (List.filter_congr fun s _ => by rw [wordXor_comm])
        rw [hc, filter_wordsOfLen_wordXor M r hr B]
      rw [hxor, Nat.pow_succ, Nat.mul_comm]

/-- **Babai–Moran XOR-Shift Covering:** whenever `G` misses at most `1/3` of `{0,1}^M` and
`2^M < 3^k`, some `k`-tuple `ss ∈ wordTuples k M` covers every `r ∈ wordsOfLen M`. -/
theorem exists_wordXor_shift_cover (k M : Nat) (G : Word → Bool)
    (hbad : 3 * ((wordsOfLen M).filter fun r => !(G r)).length ≤ 2 ^ M)
    (hk : 2 ^ M < 3 ^ k) :
    ∃ ss ∈ wordTuples k M, ∀ r ∈ wordsOfLen M, ∃ s ∈ ss, G (wordXor r s) = true := by
  let badCnt := ((wordsOfLen M).filter fun r => !(G r)).length
  have hlt : 2 ^ M * badCnt ^ k < (2 ^ M) ^ k := by
    cases hb : badCnt with
    | zero =>
        have hk0 : 0 < k := by
          cases k with
          | zero => exfalso; exact absurd hk (Nat.not_lt_of_ge (Nat.one_le_pow _ _ (by decide)))
          | succ _ => exact Nat.succ_pos _
        rw [Nat.zero_pow hk0, Nat.mul_zero]
        exact Nat.pow_pos (Nat.two_pow_pos _)
    | succ b =>
        have hpos : 0 < (b + 1) ^ k := Nat.pow_pos (Nat.succ_pos _)
        have hbad' : 3 * (b + 1) ≤ 2 ^ M := by rw [← hb]; exact hbad
        calc 2 ^ M * (b + 1) ^ k < 3 ^ k * (b + 1) ^ k := Nat.mul_lt_mul_of_pos_right hk hpos
          _ = (3 * (b + 1)) ^ k := by rw [Nat.mul_pow]
          _ ≤ (2 ^ M) ^ k := Nat.pow_le_pow_left hbad' k
  have hsum : ((wordTuples k M).map fun ss =>
      ((wordsOfLen M).filter fun r => ss.all fun s => !(G (wordXor r s))).length).sum =
      2 ^ M * badCnt ^ k := by
    calc _ = ((wordTuples k M).map fun ss =>
            ((wordsOfLen M).map fun r =>
              if ss.all (fun s => !(G (wordXor r s))) = true then 1 else 0).sum).sum :=
          congrArg List.sum (List.map_congr_left fun ss _ => filter_len_eq_sum _ _)
      _ = ((wordsOfLen M).map fun r =>
            ((wordTuples k M).filter fun ss => ss.all fun s => !(G (wordXor r s))).length).sum := by
          rw [list_sum_comm]
          exact congrArg List.sum (List.map_congr_left fun r _ => (filter_len_eq_sum _ _).symm)
      _ = ((wordsOfLen M).map fun _ => badCnt ^ k).sum :=
          congrArg List.sum (List.map_congr_left fun r hr =>
            wordTuples_all_count M (fun z => !(G z)) r ((mem_wordsOfLen_iff M r).mp hr) k)
      _ = 2 ^ M * badCnt ^ k := by rw [sum_map_const_nat, wordsOfLen_length]
  rw [← wordTuples_length k M, ← Nat.mul_one (wordTuples k M).length, ← hsum] at hlt
  have hex : ∃ ss ∈ wordTuples k M,
      ((wordsOfLen M).filter fun r => ss.all fun s => !(G (wordXor r s))).length < 1 := by
    by_contra hnone
    push Not at hnone
    have hge_aux : ∀ (ts : List (List Word)) (f : List Word → Nat),
        (∀ a ∈ ts, 1 ≤ f a) → ts.length * 1 ≤ (ts.map f).sum := by
      intro ts f h1
      induction ts with
      | nil => simp
      | cons a as ih =>
          have ha := h1 a List.mem_cons_self
          have ih' := ih (fun u hu => h1 u (List.mem_cons_of_mem a hu))
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
          omega
    exact absurd hlt (Nat.not_lt_of_ge (hge_aux _ _ hnone))
  obtain ⟨ss, hss, hzero⟩ := hex
  refine ⟨ss, hss, fun r hr => ?_⟩
  have hnil := List.filter_eq_nil_iff.mp (List.length_eq_zero_iff.mp (Nat.lt_one_iff.mp hzero)) r hr
  by_contra hno
  push Not at hno
  exact hnil (List.all_eq_true.mpr fun s hs => by simp [Bool.eq_false_iff.mpr (hno s hs)])

/-- Union-bound converse for XOR shifts: if `k * |filter G| < 2^M`, every `k`-tuple of shifts
leaves at least one `r ∈ wordsOfLen M` missed on every coordinate. -/
theorem no_wordXor_shift_cover (k M : Nat) (G : Word → Bool)
    (hlt : k * ((wordsOfLen M).filter G).length < 2 ^ M) :
    ∀ ss ∈ wordTuples k M, ∃ r ∈ wordsOfLen M, ∀ s ∈ ss, G (wordXor r s) = false := by
  intro ss hss
  obtain ⟨hlen, hall⟩ := (mem_wordTuples_iff k M ss).mp hss
  have hsub : ((wordsOfLen M).filter fun r => decide (∃ s ∈ ss, G (wordXor r s) = true)).length ≤
      k * ((wordsOfLen M).filter G).length := by
    refine (filter_exists_mem_length_le _ ss fun s r => G (wordXor r s)).trans (le_of_eq ?_)
    have hmap : ss.map (fun s => ((wordsOfLen M).filter fun r => G (wordXor r s)).length) =
        ss.map (fun _ => ((wordsOfLen M).filter G).length) :=
      List.map_congr_left fun s hs => filter_wordsOfLen_wordXor M s (hall s hs) G
    rw [hmap, sum_map_const_nat, hlen]
  have hlt2 : ((wordsOfLen M).filter fun r =>
      decide (∃ s ∈ ss, G (wordXor r s) = true)).length < (wordsOfLen M).length := by
    rw [wordsOfLen_length]; exact Nat.lt_of_le_of_lt hsub hlt
  have hne : ∃ r ∈ wordsOfLen M, decide (∃ s ∈ ss, G (wordXor r s) = true) = false := by
    by_contra hnone
    push Not at hnone
    have heq := List.filter_eq_self.mpr fun r hr => Bool.eq_true_of_not_eq_false (hnone r hr)
    rw [heq] at hlt2
    exact Nat.lt_irrefl _ hlt2
  obtain ⟨r, hr, hf⟩ := hne
  simp only [decide_eq_false_iff_not, not_exists, not_and] at hf
  exact ⟨r, hr, fun s hs => Bool.eq_false_iff.mpr (hf s hs)⟩

private theorem four_sq_le_two_pow_two : ∀ z : Nat, 4 ≤ z → 4 * z ^ 2 ≤ 2 ^ (2 * z) := by
  intro z hz
  induction z, hz using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
      have hsq : (k + 1) ^ 2 ≤ 4 * k ^ 2 := by nlinarith
      calc 4 * (k + 1) ^ 2 ≤ 4 * (4 * k ^ 2) := Nat.mul_le_mul_left 4 hsq
        _ ≤ 4 * 2 ^ (2 * k) := Nat.mul_le_mul_left 4 ih
        _ = 2 ^ (2 * (k + 1)) := by rw [Nat.mul_add, Nat.mul_one, Nat.pow_add]; ring

private theorem poly_le_two_pow_linear (c d : Nat) :
    ∃ cAmp : Nat, ∀ n : Nat,
      16 * (cAmp + 4) * c * (n + 1) ^ (1 + d) + 1 ≤ 2 ^ (cAmp * (n + 1) + 4) := by
  let D := 1 + d; let X := 16 * c * (D + 4) + 1; let Y := 16 * c; let Z := X + Y + 4
  refine ⟨D + 2 * Z, fun n => ?_⟩
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos _
  have hpowD : (n + 1) ^ D ≤ 2 ^ (D * (n + 1)) := by
    rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le D
  have hXZ : X + Y * (2 * Z) ≤ 2 ^ (2 * Z) := by
    have h4 := four_sq_le_two_pow_two Z (by omega)
    have hlin : X + Y * (2 * Z) ≤ 4 * Z ^ 2 := by dsimp only [Z]; nlinarith
    exact hlin.trans h4
  have hcoef : 16 * (D + 2 * Z + 4) * c + 1 ≤ X + Y * (2 * Z) := by dsimp only [X, Y]; ring_nf; omega
  have h2z : 2 ^ (2 * Z) ≤ 2 ^ (2 * Z * (n + 1)) :=
    Nat.pow_le_pow_right (by decide) (by simpa using Nat.mul_le_mul_left (2 * Z) hn1)
  calc 16 * (D + 2 * Z + 4) * c * (n + 1) ^ D + 1
      ≤ (16 * (D + 2 * Z + 4) * c + 1) * (n + 1) ^ D := by
        rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left (Nat.one_le_pow D (n + 1) hn1) _
    _ ≤ 2 ^ (2 * Z) * 2 ^ (D * (n + 1)) := Nat.mul_le_mul (hcoef.trans hXZ) hpowD
    _ ≤ 2 ^ (2 * Z * (n + 1)) * 2 ^ (D * (n + 1)) := Nat.mul_le_mul_right _ h2z
    _ = 2 ^ ((D + 2 * Z) * (n + 1)) := by rw [← Nat.pow_add]; ring_nf
    _ ≤ 2 ^ ((D + 2 * Z) * (n + 1) + 4) := Nat.pow_le_pow_right (by decide) (by omega)

private theorem piP2_poly_bounds (cr kr cw kw : Nat) :
    let cS := (cr + 1) ^ 2
    let dS := 2 * kr
    let cW := 2 * cr + (cr + 1) * (cw + 1) + 1
    let dW := kr + kw
    (∀ n : Nat, (cr * (n + 1) ^ kr + 1) * (cr * (n + 1) ^ kr) ≤ (n + 2) ^ (cS + dS)) ∧
    (∀ x sPack : Word, 2 * (cr * (x.length + 1) ^ kr) +
        (cr * (x.length + 1) ^ kr + 1) * (cw * (x.length + 1) ^ kw + 1) + 1 ≤
      ((pairWord x sPack).length + 2) ^ (cW + dW)) := by
  intro cS dS cW dW
  refine ⟨fun n => ?_, fun x sPack => ?_⟩
  · have hn1 : 1 ≤ n + 1 := Nat.succ_pos _
    have hk1 : 1 ≤ (n + 1) ^ kr := Nat.one_le_pow _ _ hn1
    have hp1 : cr * (n + 1) ^ kr + 1 ≤ (cr + 1) * (n + 1) ^ kr := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left hk1 _
    have hmul : (cr * (n + 1) ^ kr + 1) * (cr * (n + 1) ^ kr) ≤ cS * (n + 1) ^ dS := by
      refine (Nat.mul_le_mul hp1 (Nat.mul_le_mul_right _ (Nat.le_succ _))).trans (le_of_eq ?_)
      dsimp only [cS, dS]
      rw [Nat.pow_two, show 2 * kr = kr + kr by omega, Nat.pow_add, Nat.succ_eq_add_one]
      ring
    exact hmul.trans (coeff_poly_le_pow_plus_two cS dS n)
  · have hn1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hB1 : cw * (x.length + 1) ^ kw + 1 ≤ (cw + 1) * (x.length + 1) ^ kw := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left (Nat.one_le_pow _ _ hn1) _
    have hM1 : cr * (x.length + 1) ^ kr + 1 ≤ (cr + 1) * (x.length + 1) ^ kr := by
      rw [Nat.add_mul, Nat.one_mul]; exact Nat.add_le_add_left (Nat.one_le_pow _ _ hn1) _
    have h1d : 1 ≤ (x.length + 1) ^ dW := Nat.one_le_pow _ _ hn1
    have hm_le : cr * (x.length + 1) ^ kr ≤ cr * (x.length + 1) ^ dW :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn1 (Nat.le_add_right _ _))
    have hmul : (cr * (x.length + 1) ^ kr + 1) * (cw * (x.length + 1) ^ kw + 1) ≤
        ((cr + 1) * (cw + 1)) * (x.length + 1) ^ dW :=
      (Nat.mul_le_mul hM1 hB1).trans (le_of_eq (by dsimp only [dW]; rw [Nat.pow_add]; ring))
    have htot : 2 * (cr * (x.length + 1) ^ kr) +
        (cr * (x.length + 1) ^ kr + 1) * (cw * (x.length + 1) ^ kw + 1) + 1 ≤
        cW * (x.length + 1) ^ dW :=
      (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left 2 hm_le) hmul) h1d).trans
        (le_of_eq (by dsimp only [cW]; ring))
    have hpair : x.length ≤ (pairWord x sPack).length := by rw [pairWord_length]; omega
    exact htot.trans ((coeff_poly_le_pow_plus_two cW dW x.length).trans
      (Nat.pow_le_pow_left (by omega) _))

open Classical in
/-- **Babai–Moran `AM ⊆ Π₂ᵖ` Inclusion:**
Every `InBM_AM L` language belongs to `InBM_PiP 2 L`, proved by amplifying error below
`1 / (M + 1)` via `poly_le_two_pow_linear` and applying XOR-shift covering with `k = M + 1`. -/
theorem inBM_AM_subset_inBM_PiP2 {L : Word → Bool} (hAM : InBM_AM L) : InBM_PiP 2 L := by
  obtain ⟨A, hpbA⟩ := hAM
  obtain ⟨cAmp, hcAmp⟩ := poly_le_two_pow_linear A.cr A.kr
  obtain ⟨A', hcr', hkr', hcomp_amp, hsnd_amp⟩ := amProof_soundness_amplification_bounded A cAmp 1
  obtain ⟨cw', kw', hcomp_bd⟩ := hcomp_amp hpbA
  let xFn : Word → Word := fun u => fstWord (fstWord u)
  let sPackFn : Word → Word := fun u => sndWord (fstWord u)
  let rFn : Word → Word := fun u => fstWord (sndWord u)
  let WFn : Word → Word := fun u => sndWord (sndWord u)
  have hxFn : CorePolyTimeFn xFn := core_fst_of core_fst
  have hsPackFn : CorePolyTimeFn sPackFn := core_snd_of core_fst
  have hrFn : CorePolyTimeFn rFn := core_fst_of core_snd
  have hWFn : CorePolyTimeFn WFn := core_snd_of core_snd
  let mFn : Word → Word := fun u => List.replicate (A'.cr * ((xFn u).length + 1) ^ A'.kr) true
  have hmFn : CorePolyTimeFn mFn := core_polyUnary A'.cr A'.kr hxFn
  let kFn : Word → Word := fun u => true :: mFn u
  have hkFn : CorePolyTimeFn kFn := core_consBit_of hmFn true
  let kMFn : Word → Word := fun u => List.replicate ((kFn u).length * (mFn u).length) true
  have hkMFn : CorePolyTimeFn kMFn := core_unaryLenMul hkFn hmFn
  let BFn : Word → Word := fun u => List.replicate (cw' * ((xFn u).length + 1) ^ kw') true
  have hBFn : CorePolyTimeFn BFn := core_polyUnary cw' kw' hxFn
  let sliceAcc : Word → Nat → Bool := fun u j =>
    let sj := ((sPackFn u).drop (j * (mFn u).length)).take (mFn u).length
    let wj := slotDecode (WFn u) ((BFn u).length + 1) j
    decide (wj.length ≤ (BFn u).length) && A'.accepts (xFn u) (wordXor (rFn u) sj) wj
  have hsliceAcc : CorePolyTimeFn (fun p => [sliceAcc (fstWord p) (sndWord p).length]) := by
    have hsj : CorePolyTimeFn (fun p =>
        ((sPackFn (fstWord p)).drop ((sndWord p).length * (mFn (fstWord p)).length)).take
          (mFn (fstWord p)).length) :=
      (core_take (core_drop (core_comp hsPackFn core_fst)
        (core_unaryLenMul core_snd (core_comp hmFn core_fst))) (core_comp hmFn core_fst)).of_eq
        fun p => by simp only [List.length_replicate]
    have hxor := core_wordXor (core_comp hrFn core_fst) hsj
    have hwj : CorePolyTimeFn (fun p =>
        slotDecode (WFn (fstWord p)) ((BFn (fstWord p)).length + 1) (sndWord p).length) :=
      (core_slotDecode (core_comp hWFn core_fst)
        (core_consBit_of (core_comp hBFn core_fst) true) core_snd).of_eq fun p => by
        simp only [List.length_cons]
    have hacc : CorePolyTimeFn (fun p =>
        [A'.accepts (xFn (fstWord p)) (wordXor (rFn (fstWord p))
          (((sPackFn (fstWord p)).drop ((sndWord p).length * (mFn (fstWord p)).length)).take
            (mFn (fstWord p)).length))
          (slotDecode (WFn (fstWord p)) ((BFn (fstWord p)).length + 1) (sndWord p).length)]) :=
      (core_comp A'.core_acceptsRaw
        (core_pair (core_pair (core_comp hxFn core_fst) hxor) hwj)).of_eq fun p => by
        simp [AMProofSystem.accepts, AMProofSystem.acceptsRaw]
    exact (core_and_b (core_unaryLenLe hwj (core_comp hBFn core_fst)) hacc).of_eq fun p => rfl
  let R_pi2 : Word → Bool := fun u =>
    !(decide ((sPackFn u).length = (kMFn u).length)) ||
      (decide ((rFn u).length = (mFn u).length) &&
        decide ((kFn u).length ≤ (List.range (kFn u).length).countP (sliceAcc u)))
  have hR_pi2 : CorePolyTimeFn (fun u => [R_pi2 u]) :=
    (core_or_b (core_not_b (core_unaryLenEq hsPackFn hkMFn))
      (core_and_b (core_unaryLenEq hrFn hmFn)
        (core_unaryLenLe hkFn (core_boundedCount hkFn hsliceAcc)))).of_eq fun u => by
      simp only [R_pi2, List.length_replicate]
  have hR_any : ∀ x sPack wPack : Word,
      let M := A'.rLen x
      let k := M + 1
      let B := cw' * (x.length + 1) ^ kw'
      R_pi2 (pairWord (pairWord x sPack) wPack) =
        (!(decide (sPack.length = k * M)) ||
          (decide ((fstWord wPack).length = M) &&
            decide (k ≤ (List.range k).countP fun j =>
              decide ((slotDecode (sndWord wPack) (B + 1) j).length ≤ B) &&
              A'.accepts x (wordXor (fstWord wPack) ((sPack.drop (j * M)).take M))
                (slotDecode (sndWord wPack) (B + 1) j)))) := by
    intro x sPack wPack M k B
    simp only [R_pi2, sliceAcc, xFn, sPackFn, rFn, WFn, mFn, kFn, kMFn, BFn,
      fstWord_pairWord, sndWord_pairWord, List.length_cons, List.length_replicate]
    rfl
  obtain ⟨hsLen_bd, hwLen_bd⟩ := piP2_poly_bounds A'.cr A'.kr cw' kw'
  let cS := (A'.cr + 1) ^ 2
  let dS := 2 * A'.kr
  let cW := 2 * A'.cr + (A'.cr + 1) * (cw' + 1) + 1
  let dW := A'.kr + kw'
  let degs : Fin 2 → Nat := fun i => if i.1 = 0 then cS + dS else cW + dW
  refine ⟨degs, R_pi2, (inBM_P_iff_corePolyTimeFn_singleton R_pi2).mpr hR_pi2, fun x => ?_⟩
  let M := A'.rLen x
  let k := M + 1
  let B := cw' * (x.length + 1) ^ kw'
  show L x = true ↔ ∀ sPack : Word, sPack.length ≤ (x.length + 2) ^ degs 0 →
      ∃ wPack : Word, wPack.length ≤ ((pairWord x sPack).length + 2) ^
        (fun j : Fin 1 => degs j.succ) 0 ∧ R_pi2 (pairWord (pairWord x sPack) wPack) = true
  constructor
  · intro hLx sPack _
    by_cases hsLen : sPack.length = k * M
    · let ss : List Word := (List.range k).map fun j => (sPack.drop (j * M)).take M
      have hss_mem : ss ∈ wordTuples k M := by
        rw [mem_wordTuples_iff]
        refine ⟨by simp [ss], fun s hs => ?_⟩
        rcases List.mem_map.mp hs with ⟨j, hj, rfl⟩
        rw [List.mem_range] at hj
        have hjM : j * M + M ≤ k * M := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right M hj
        rw [List.length_take, List.length_drop, hsLen]; omega
      let Bad : Word → Bool := fun rk => !(decide (∃ π : Word, π.length ≤ B ∧ A'.accepts x rk π = true))
      have hlt_cov : k * ((wordsOfLen M).filter Bad).length < 2 ^ M := by
        have hk_le : k ≤ 2 ^ (cAmp * (x.length + 1) ^ 1 + 4) := by
          dsimp only [k, M, AMProofSystem.rLen]; rw [hcr', hkr', Nat.pow_one]; exact hcAmp x.length
        exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hk_le) (hcomp_bd x hLx)
      obtain ⟨r, hr_mem, hr_good⟩ := no_wordXor_shift_cover k M Bad hlt_cov ss hss_mem
      have hr_len : r.length = M := (mem_wordsOfLen_iff M r).mp hr_mem
      let Pslot : Nat → Word → Bool := fun j w => A'.accepts x (wordXor r ((sPack.drop (j * M)).take M)) w
      obtain ⟨W, hWlen, hWslot⟩ := skolemizeBoundedExists k B Pslot fun j hj => by
        have hbf := hr_good _ (List.mem_map.mpr ⟨j, List.mem_range.mpr hj, rfl⟩)
        dsimp only [Bad] at hbf
        rw [Bool.not_eq_false', decide_eq_true_eq] at hbf
        exact hbf
      refine ⟨pairWord r W, ?_, ?_⟩
      · rw [pairWord_length, hr_len, hWlen]; exact hwLen_bd x sPack
      · have heq_len : (List.range k).countP (fun j =>
            decide ((slotDecode W (B + 1) j).length ≤ B) &&
              A'.accepts x (wordXor r ((sPack.drop (j * M)).take M)) (slotDecode W (B + 1) j)) =
            k :=
          (List.countP_eq_length.mpr fun j hj => by
            obtain ⟨hl, ha⟩ := hWslot j (List.mem_range.mp hj)
            exact Bool.and_eq_true _ _ |>.mpr ⟨decide_eq_true hl, ha⟩).trans (List.length_range ..)
        rw [hR_any, fstWord_pairWord, sndWord_pairWord]
        dsimp only [M, k, B] at hsLen hr_len heq_len ⊢
        rw [hsLen, hr_len, heq_len]
        simp
    · refine ⟨[], Nat.zero_le _, ?_⟩
      rw [hR_any]
      have hne : ¬ sPack.length = (A'.rLen x + 1) * A'.rLen x := hsLen
      simp [hne]
  · intro hall
    by_contra hLx_ne
    have hLx : L x = false := Bool.eq_false_iff.mpr hLx_ne
    let G : Word → Bool := fun rk => !(decide (∃ π : Word, A'.accepts x rk π = true))
    have hbad : 3 * ((wordsOfLen M).filter fun rk => !(G rk)).length ≤ 2 ^ M := by
      have h16 : 3 ≤ 2 ^ (cAmp * (x.length + 1) ^ 1 + 4) := by
        have h4 : 4 ≤ 2 ^ (cAmp * (x.length + 1) ^ 1 + 4) :=
          le_trans (by decide : 4 ≤ 2 ^ 4) (Nat.pow_le_pow_right (by decide) (by omega))
        omega
      have heqf : ((wordsOfLen M).filter fun rk => !(G rk)).length =
          ((wordsOfLen (A'.rLen x)).filter fun rk => decide (∃ π : Word, A'.accepts x rk π = true)).length :=
        congrArg List.length (List.filter_congr fun rk _ => by simp [G])
      rw [heqf]
      exact (Nat.mul_le_mul_right _ h16).trans (hsnd_amp x hLx).le
    have hk_pow : 2 ^ M < 3 ^ k := by
      have h23 : 2 ^ M ≤ 3 ^ M := Nat.pow_le_pow_left (by decide) M
      have hpos : 0 < 3 ^ M := Nat.pow_pos (by decide)
      dsimp only [k]; rw [Nat.pow_succ]; omega
    obtain ⟨ss, hss_mem, hcov⟩ := exists_wordXor_shift_cover k M G hbad hk_pow
    obtain ⟨hss_len, hss_each⟩ := (mem_wordTuples_iff k M ss).mp hss_mem
    let sPack := ss.flatMap id
    have hsPack_len : sPack.length = k * M := by rw [flatMap_fixed_len_length M ss hss_each, hss_len]
    obtain ⟨wPack, _, hwAcc⟩ := hall sPack (hsPack_len ▸ hsLen_bd x.length)
    rw [hR_any, hsPack_len, decide_eq_true rfl, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hwAcc
    obtain ⟨s, hs_mem, hs_good⟩ := hcov (fstWord wPack) ((mem_wordsOfLen_iff M _).mpr hwAcc.1)
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs_mem
    have hcount_len : (List.range k).countP (fun j =>
        decide ((slotDecode (sndWord wPack) (B + 1) j).length ≤ B) &&
          A'.accepts x (wordXor (fstWord wPack) ((sPack.drop (j * M)).take M))
            (slotDecode (sndWord wPack) (B + 1) j)) = (List.range k).length :=
      Nat.le_antisymm List.countP_le_length (by simpa [List.length_range, M, k, B] using hwAcc.2)
    have hhit := List.countP_eq_length.mp hcount_len j (List.mem_range.mpr (by omega))
    rw [Bool.and_eq_true, flatMap_fixed_len_drop_take M ss hss_each j hj] at hhit
    simp only [G, Bool.not_eq_true', decide_eq_false_iff_not, not_exists] at hs_good
    exact hs_good (slotDecode (sndWord wPack) (B + 1) j) hhit.2

open Classical in
/-- Embedding of `InBM_AM L` into `BogdanovTrevisanAMDerandCore.InCoreAMPoly L`. -/
theorem inBM_AM_to_inCoreAMPoly {L : Word → Bool} (hAM : InBM_AM L) : InCoreAMPoly L := by
  obtain ⟨A, cw, kw, hpb⟩ := hAM
  let V : Word → Word := fun z =>
    [A.accepts (fstWord (fstWord z)) (fstWord (sndWord z)) (sndWord (sndWord z))]
  have hV : CorePolyTimeFn V :=
    (core_comp A.core_acceptsRaw
      (core_pair (core_pair (core_fst_of core_fst) (core_fst_of core_snd))
        (core_snd_of core_snd))).of_eq fun z => by
      simp [V, AMProofSystem.accepts, AMProofSystem.acceptsRaw]
  refine ⟨V, 0, 0, A.cr, A.kr, cw, kw, fun _ => [],
    (corePolyTimeFn_iff_bmPolyTimeFn V).mp hV, fun _ => by simp, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · simpa only [AMProofSystem.rLen, V, fstWord_pairWord, sndWord_pairWord, List.cons.injEq,
      and_true] using hpb x hx
  · refine (Nat.mul_le_mul_left 3 (filter_len_le_of_imp _ fun r _ hr => ?_)).trans (A.sound x hx)
    simp only [decide_eq_true_eq, V, fstWord_pairWord, sndWord_pairWord, List.cons.injEq,
      and_true, AMProofSystem.accepts, beq_iff_eq] at hr ⊢
    obtain ⟨π, _, h⟩ := hr
    exact ⟨π, h⟩

open Classical in
/-- Under `coNP ⊆ AM`, every language in `coNP` lies in `InNPPoly`. -/
theorem coNP_in_AM_implies_coNP_in_NPPoly
    (hCoAM : ∀ K : Word → Bool, InCoNP K → InBM_AM K)
    {L : Word → Bool} (hL : InCoNP L) : InNPPoly L :=
  inCoreAMPoly_implies_inNPPoly (inBM_AM_to_inCoreAMPoly (hCoAM L hL))

open Classical in
/-- Under `coNP ⊆ AM`, `satWord` admits non-uniform `coNP/poly` circuits (`InCoNPPoly satWord`). -/
theorem coNP_in_AM_implies_satWord_inCoNPPoly
    (hCoAM : ∀ K : Word → Bool, InCoNP K → InBM_AM K) : InCoNPPoly satWord :=
  coNP_in_AM_implies_coNP_in_NPPoly hCoAM coSatWord_mem_inCoNP

open Classical in
/-- **Boppana–Håstad–Zachos Collapse (`coNP ⊆ AM ⇒ PH = Σ₂ᵖ = Π₂ᵖ`):**
Combining `coNP_in_AM_implies_sigma2_in_AM`, `inBM_AM_subset_inBM_PiP2`, and
`ph_collapse_of_piP_subset` collapses the entire Polynomial Hierarchy to `Σ₂ᵖ = Π₂ᵖ`
(alongside `coNP ⊆ NP/poly`). -/
theorem coNP_in_AM_implies_ph_collapse_sigma2
    (hCoAM : ∀ K : Word → Bool, InCoNP K → InBM_AM K) :
    (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 2 L) ∧
    (∀ (m : Nat) (L : Word → Bool), InBM_PiP m L → InBM_SigmaP 2 L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
    ((∀ L : Word → Bool, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord) := by
  have hpi2 : ∀ L : Word → Bool, InBM_PiP 2 L → InBM_SigmaP 2 L := fun L hL => by
    have hsig : InBM_SigmaP 2 (fun x => !L x) := (inBM_SigmaP_compl_iff_inBM_PiP 2 L).mpr hL
    have hpi : InBM_PiP 2 (fun x => !L x) :=
      inBM_AM_subset_inBM_PiP2 (coNP_in_AM_implies_sigma2_in_AM hCoAM hsig)
    exact (inBM_PiP_compl_iff_inBM_SigmaP 2 L).mp hpi
  obtain ⟨hph, hm, heq⟩ := ph_collapse_of_piP_subset (k := 1) hpi2
  exact ⟨hph, hm, heq, fun _ hL => coNP_in_AM_implies_coNP_in_NPPoly hCoAM hL,
    coNP_in_AM_implies_satWord_inCoNPPoly hCoAM⟩

open Classical in
/-- Triggering the BHZ collapse from `coSatWord ∈ InBM_AM`. -/
theorem coSatWord_in_AM_implies_ph_collapse_sigma2 (hco : InBM_AM coSatWord) :
    (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 2 L) ∧
    (∀ (m : Nat) (L : Word → Bool), InBM_PiP m L → InBM_SigmaP 2 L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
    ((∀ L : Word → Bool, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord) := by
  have hCoAM : ∀ K : Word → Bool, InCoNP K → InBM_AM K := fun K hK => by
    obtain ⟨f, hf, hred⟩ := inBM_NP_cookLevin_reduction hK
    have hLK : ∀ x : Word, K x = coSatWord (f x) := fun x => by
      simpa [coSatWord] using congrArg Bool.not (hred x)
    exact amProofSystem_precomp_corePolyTimeFn hf hLK hco
  exact coNP_in_AM_implies_ph_collapse_sigma2 hCoAM

open Classical in
/-- Triggering the BHZ collapse from `unSatWord ∈ InBM_AM`. -/
theorem unSatWord_in_AM_implies_ph_collapse_sigma2 (hun : InBM_AM unSatWord) :
    (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 2 L) ∧
    (∀ (m : Nat) (L : Word → Bool), InBM_PiP m L → InBM_SigmaP 2 L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
    ((∀ L : Word → Bool, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord) :=
  coSatWord_in_AM_implies_ph_collapse_sigma2 (inBM_AM_coSatWord_iff_unSatWord.mpr hun)

open Classical in
/-- **Main Bridge (`MAProofSystem unSatWord ⇒ PH = Σ₂ᵖ = Π₂ᵖ`):**
If a polynomially bounded Merlin–Arthur proof system exists for propositional unsatisfiability
(`unSatWord`), then `coNP ⊆ AM`, `coNP ⊆ NP/poly`, and the Polynomial Hierarchy collapses to
`Σ₂ᵖ = Π₂ᵖ`. -/
theorem pBounded_maProofSystem_implies_ph_collapse_sigma2
    (hMA : ∃ M : MAProofSystem unSatWord, PolyBoundedMAProofs M) :
    (∀ L : Word → Bool, InBM_PH L → InBM_SigmaP 2 L) ∧
    (∀ (m : Nat) (L : Word → Bool), InBM_PiP m L → InBM_SigmaP 2 L) ∧
    (∀ L : Word → Bool, InBM_SigmaP 2 L ↔ InBM_PiP 2 L) ∧
    ((∀ L : Word → Bool, InCoNP L → InNPPoly L) ∧ InCoNPPoly satWord) :=
  coNP_in_AM_implies_ph_collapse_sigma2 (exists_pBounded_maProofSystem_implies_coNP_in_AM hMA)

end PNP.MerlinArthurProofSystems
