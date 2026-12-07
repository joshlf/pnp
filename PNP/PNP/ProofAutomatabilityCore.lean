import PNP.EFTFNPCanonicalPair
import PNP.HeytingFPBinaryBridge
import PNP.DAGResolutionWidthSize
import PNP.OptimalProofSystems

/-!
# Proof-Complexity Automatability Core

This module formalizes foundational proof-complexity automatability theory over clocked
`BinaryMachine` verifiers and polynomial-time transducers:
- Krajíček–Pudlák (1998) weak automatability and feasible interpolation;
- Pudlák (2003) equivalence between weak automatability and polynomial-time separability
  of the canonical disjoint NP pair `(SAT*, REF_P)`;
- Non-(weak-)automatability of Extended Frege under hard disjoint NP pairs, wired directly
  to the canonical disjoint NP pair for `EF`;
- `p`-optimal proof system and automatability reduction bridge.
-/

namespace PNP.ProofAutomatabilityCore

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.HeytingFPBinaryBridge hiding blanks
open PNP.SATUniversalSearch
open PNP.FramedCallLayout (blanks)
open PNP.ClockedSearch (Executes)
open PNP.BinaryBlock (execComp)
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord pairWord_length fstWord_pairWord sndWord_pairWord
    fstWord_length_le sndWord_length_le)

/-- Canonical binary word type shared across `SATCertificate` and `BinaryMachine`. -/
abbrev BWord : Type := SATCertificate.Word

/-! ## Section 1: Polynomial-Time `BinaryMachine` Bridges and `pairProof` Helpers -/

section Bridges

private theorem tapeWord_eq_singleton_head {t : BinaryMachine.TapeData} {b : Bool}
    (h : tapeWord t = [b]) : t.2.1 = some b := by
  unfold tapeWord at h
  rcases ht : t.2.1 with _ | b'
  · rw [ht] at h
    simp [readTapePrefix] at h
  · rw [ht] at h
    simp [readTapePrefix] at h
    exact congrArg some h.1

/-- Convert a `BMTransducerWitness` computing the 1-bit word `[L x]` into a
`BMDeciderWitness L` using the exact same `BinaryMachine.Program` and clock. -/
def bmTransducerBool_to_bmDecider {L : BWord → Bool}
    (w : BMTransducerWitness (fun x => [L x])) : BMDeciderWitness L where
  prog := w.prog
  coeff := w.coeff
  deg := w.deg
  spec x := by
    have hsp := w.spec x
    unfold evalTransducer haltWordOutput isHaltConfig at hsp
    split_ifs at hsp with hhalt
    · simp only [Option.some.injEq] at hsp
      set final := (BinaryMachine.boundedRun w.prog
        (w.coeff * (x.length + 1) ^ w.deg) (BinaryMachine.initial x)).1
      have hhead : final.2.2.1 = some (L x) := tapeWord_eq_singleton_head hsp
      unfold BinaryMachine.evaluate BinaryMachine.haltOutput
      cases hlu : BinaryMachine.lookup w.prog final.1 (some (L x)) with
      | none =>
          exfalso
          simp [final, hhead, hlu] at hhalt
      | some ins =>
          have ho : ins.2 = 0 := by simpa [final, hhead, hlu] using hhalt
          simp [final, hhead, hlu, ho]

/-- Any `BMPolyTimeFn` computing `[L x]` places `L` in `SATCertificate.InP`. -/
theorem bmTransducerBool_to_inP {L : BWord → Bool}
    (h : BMPolyTimeFn (fun x => [L x])) : SATCertificate.InP L := by
  rcases h with ⟨w⟩
  let wd := bmTransducerBool_to_bmDecider w
  exact ⟨wd.prog, wd.coeff, wd.deg, wd.spec⟩

/-- Any `CorePolyTimeFn` computing `[L x]` places `L` in `SATCertificate.InP`. -/
theorem corePolyTimeFn_bool_to_inP {L : BWord → Bool}
    (h : CorePolyTimeFn (fun x => [L x])) : SATCertificate.InP L :=
  bmTransducerBool_to_inP ((corePolyTimeFn_iff_bmPolyTimeFn _).mp h)

/-- Any `BMDeciderWitness L` gives `SATCertificate.InP L`. -/
theorem bmDecider_to_inP {L : BWord → Bool} (h : BMDecidableInP L) : SATCertificate.InP L := by
  rcases h with ⟨w⟩
  exact ⟨w.prog, w.coeff, w.deg, w.spec⟩

/-- Any `SATCertificate.InP L` gives `BMDecidableInP L`. -/
theorem inP_to_bmDecider {L : BWord → Bool} (h : SATCertificate.InP L) : BMDecidableInP L := by
  rcases h with ⟨p, c, k, hp⟩
  exact ⟨⟨p, c, k, hp⟩⟩

/-- Exact equivalence between `SATCertificate.InP L` and `CorePolyTimeFn (fun x => [L x])`. -/
theorem inP_iff_corePolyTimeFn_bool {L : BWord → Bool} :
    SATCertificate.InP L ↔ CorePolyTimeFn (fun x => [L x]) :=
  ⟨fun h => bmDecider_to_coreWordExpr_polyTimeFn (inP_to_bmDecider h),
   corePolyTimeFn_bool_to_inP⟩

private theorem core_headBit_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

/-- List reversal preserves `CorePolyTimeFn`. -/
theorem core_reverse_of {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).reverse) := by
  let revStep : Bool → BWord → BWord → BWord := fun _ acc _ =>
    let rem := fstWord acc
    let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: out)
  have hacc : CorePolyTimeFn (fun p : BWord => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn
      (fun p => revStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_ite (core_headBit_of hrem)
          (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [revStep]
      cases fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons b _ => cases b <;> simp
  have hrev_id : CorePolyTimeFn (fun x : BWord => x.reverse) := by
    have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
      (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
      (fun u => ⟨u, [], rfl, by simp⟩)
      (fun u _ acc ⟨rem, out, hacc_eq, hl⟩ => by
        subst hacc_eq
        refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
        cases rem with
        | nil => exact ⟨[], out, by simp [revStep], hl⟩
        | cons b rs =>
            exact ⟨rs, b :: out, by simp [revStep], by simp at hl ⊢; omega⟩)
    have hfold : ∀ (xs rem out u : BWord), rem.length = xs.length →
        xs.foldl (fun a b => revStep b a u) (pairWord rem out) =
          pairWord [] (rem.reverse ++ out) := by
      intro xs
      induction xs with
      | nil =>
          intro rem out u h
          cases rem with
          | nil => simp
          | cons _ _ => simp at h
      | cons _ xs ih =>
          intro rem out u h
          cases rem with
          | nil => simp at h
          | cons b rs =>
              simpa [revStep, List.append_assoc] using ih rs (b :: out) u (by simpa using h)
    exact (core_snd_of hloop).of_eq fun x => by
      simpa using congrArg sndWord (hfold x x [] x rfl)
  exact core_comp hrev_id hf

/-- Pairing `(f x, g x)` via `pairProof` preserves `CorePolyTimeFn`. -/
theorem core_pairProof_of {f g : BWord → BWord} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => pairProof (f x) (g x)) := by
  have hun := core_unaryLenMul hf (core_const [true])
  refine (core_append (core_append hun (core_const [false])) (core_append hf hg)).of_eq fun x => ?_
  simp [pairProof, unary, List.append_assoc]

private def scanUnaryStep (_b : Bool) (acc _u : BWord) : BWord :=
  let rem := fstWord acc
  let st := sndWord acc
  let seen := (fstWord st).headD false
  let cnt := fstWord (sndWord st)
  let revRest := sndWord (sndWord st)
  if rem.isEmpty then acc
  else
    let hd := rem.headD false
    let st' :=
      if seen then pairWord [true] (pairWord cnt (hd :: revRest))
      else if hd then pairWord [false] (pairWord (true :: cnt) revRest)
      else pairWord [true] (pairWord cnt revRest)
    pairWord rem.tail st'

private theorem scanUnaryStep_foldl (u : BWord) :
    ∀ (xs rem : BWord) (seen : Bool) (cnt revRest : BWord),
      xs.length = rem.length →
      let r := sndWord (xs.foldl (fun a b => scanUnaryStep b a u)
        (pairWord rem (pairWord [seen] (pairWord cnt revRest))))
      if seen then
        r = pairWord [true] (pairWord cnt (rem.reverse ++ revRest))
      else
        match parseUnary rem with
        | none =>
            r = pairWord [false] (pairWord (List.replicate rem.length true ++ cnt) revRest)
        | some (n, q) =>
            r = pairWord [true] (pairWord (List.replicate n true ++ cnt) (q.reverse ++ revRest))
  | [], [], seen, cnt, revRest, _ => by
      cases seen <;> simp [parseUnary]
  | _ :: xs, b :: rem, seen, cnt, revRest, hlen => by
      simp only [List.length_cons, Nat.succ_inj] at hlen
      cases seen with
      | true =>
          have hs1 : ∀ d, scanUnaryStep d (pairWord (b :: rem) (pairWord [true] (pairWord cnt revRest))) u =
              pairWord rem (pairWord [true] (pairWord cnt (b :: revRest))) := fun _ => by
            simp [scanUnaryStep]
          rw [List.foldl_cons, hs1]
          simpa [List.append_assoc] using scanUnaryStep_foldl u xs rem true cnt (b :: revRest) hlen
      | false =>
          cases b with
          | false =>
              have hs1 : ∀ d, scanUnaryStep d (pairWord (false :: rem) (pairWord [false] (pairWord cnt revRest))) u =
                  pairWord rem (pairWord [true] (pairWord cnt revRest)) := fun _ => by
                simp [scanUnaryStep]
              rw [List.foldl_cons, hs1]
              simpa [parseUnary] using scanUnaryStep_foldl u xs rem true cnt revRest hlen
          | true =>
              have hs1 : ∀ d, scanUnaryStep d (pairWord (true :: rem) (pairWord [false] (pairWord cnt revRest))) u =
                  pairWord rem (pairWord [false] (pairWord (true :: cnt) revRest)) := fun _ => by
                simp [scanUnaryStep]
              rw [List.foldl_cons, hs1]
              have ih := scanUnaryStep_foldl u xs rem false (true :: cnt) revRest hlen
              dsimp only at ih ⊢
              rcases hp : parseUnary rem with _ | ⟨n, q⟩
              · rw [hp] at ih
                rw [ih]
                simp [parseUnary, hp, List.replicate_succ', List.append_assoc]
              · rw [hp] at ih
                rw [ih]
                simp [parseUnary, hp, List.replicate_succ', List.append_assoc]
  | [], _ :: _, _, _, _, hlen => by simp at hlen
  | _ :: _, [], _, _, _, hlen => by simp at hlen

private def takeDropStep (_b : Bool) (acc _u : BWord) : BWord :=
  let revPre := fstWord acc
  let rem := sndWord acc
  if rem.isEmpty then acc else pairWord (rem.headD false :: revPre) rem.tail

private theorem core_scanUnary_parts {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x =>
      match parseUnary (f x) with
      | none => pairWord [false] (pairWord [] [])
      | some (n, q) => pairWord [true] (pairWord (List.replicate n true) q)) := by
  have hacc : CorePolyTimeFn (fun p : BWord => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hst := core_snd_of hacc
  have hseen := core_headBit_of (core_fst_of hst)
  have hcnt := core_fst_of (core_snd_of hst)
  have hrev := core_snd_of (core_snd_of hst)
  have hhd := core_headBit_of hrem
  have hst' :=
    core_ite hseen
      (core_pair (core_const [true])
        (core_pair hcnt (core_ite hhd (core_consBit_of hrev true) (core_consBit_of hrev false))))
      (core_ite hhd
        (core_pair (core_const [false]) (core_pair (core_consBit_of hcnt true) hrev))
        (core_pair (core_const [true]) (core_pair hcnt hrev)))
  have hstep : CorePolyTimeFn
      (fun p => scanUnaryStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hst')).of_eq fun p => by
      have hsf : ((some false : Option Bool) == some true) = false := rfl
      dsimp only [scanUnaryStep]
      cases h1 : fstWord (fstWord (sndWord p)) with
      | nil => dsimp only; simp
      | cons hd _ =>
          cases h2 : fstWord (sndWord (fstWord (sndWord p))) with
          | nil => cases hd <;> (dsimp only; simp [hsf])
          | cons s _ => cases s <;> cases hd <;> (dsimp only; simp [hsf])
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hloop := core_loopBits_bounded hf'
    (core_pair hf' (core_const (pairWord [false] (pairWord [] [])))) hstep
    (fun u acc => ∃ rem seen cnt revRest,
      acc = pairWord rem (pairWord [seen] (pairWord cnt revRest)) ∧
      rem.length + cnt.length + revRest.length ≤ (f u).length)
    (2 * wf.coeff + 14) wf.deg
    (fun u => ⟨f u, false, [], [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, seen, cnt, revRest, hacc_eq, hl⟩ => by
      subst hacc_eq
      have hfl := wf.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hsz : (pairWord rem (pairWord [seen] (pairWord cnt revRest))).length ≤
          (2 * wf.coeff + 14) * (u.length + 1) ^ wf.deg := by
        rw [pairWord_length, pairWord_length, pairWord_length]
        simp only [List.length_singleton]
        rw [Nat.add_mul, Nat.mul_assoc]
        have h2c : 2 * rem.length + (2 * cnt.length + revRest.length) ≤
            2 * (wf.coeff * (u.length + 1) ^ wf.deg) := by omega
        omega
      refine ⟨hsz, ?_⟩
      cases rem with
      | nil =>
          exact ⟨[], seen, cnt, revRest, by simp [scanUnaryStep], hl⟩
      | cons hd rs =>
          cases seen with
          | true =>
              exact ⟨rs, true, cnt, hd :: revRest, by simp [scanUnaryStep],
                by simp at hl ⊢; omega⟩
          | false =>
              cases hd with
              | false =>
                  exact ⟨rs, true, cnt, revRest, by simp [scanUnaryStep],
                    by simp at hl ⊢; omega⟩
              | true =>
                  exact ⟨rs, false, true :: cnt, revRest, by simp [scanUnaryStep],
                    by simp at hl ⊢; omega⟩)
  have hstOut := core_snd_of hloop
  refine (core_ite (core_headBit_of (core_fst_of hstOut))
    (core_pair (core_const [true])
      (core_pair (core_fst_of (core_snd_of hstOut))
        (core_reverse_of (core_snd_of (core_snd_of hstOut)))))
    (core_const (pairWord [false] (pairWord [] [])))).of_eq fun x => ?_
  have hfl := scanUnaryStep_foldl x (f x) (f x) false [] [] rfl
  dsimp only at hfl
  rcases hp : parseUnary (f x) with _ | ⟨n, q⟩
  · rw [hp] at hfl
    rw [hfl]
    simp
  · rw [hp] at hfl
    rw [hfl]
    simp

private theorem takeDropStep_foldl_nil (u : BWord) :
    ∀ (xs revPre : BWord),
      xs.foldl (fun a b => takeDropStep b a u) (pairWord revPre []) = pairWord revPre []
  | [], _ => rfl
  | _ :: xs, revPre => by
      have hs : ∀ d, takeDropStep d (pairWord revPre []) u = pairWord revPre [] := fun _ => by
        simp [takeDropStep]
      rw [List.foldl_cons, hs]
      exact takeDropStep_foldl_nil u xs revPre

private theorem core_takeDrop_parts {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x =>
      match unpackPairProof (f x) with
      | none => pairWord [false] (pairWord [] [])
      | some (a, b) => pairWord [true] (pairWord a b)) := by
  have hscan := core_scanUnary_parts hf
  have hacc : CorePolyTimeFn (fun p : BWord => fstWord (sndWord p)) := core_fst_of core_snd
  have hpre := core_fst_of hacc
  have hrem := core_snd_of hacc
  have hstep : CorePolyTimeFn
      (fun p => takeDropStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair
        (core_ite (core_headBit_of hrem) (core_consBit_of hpre true) (core_consBit_of hpre false))
        (core_tailW_of hrem))).of_eq fun p => by
      dsimp only [takeDropStep]
      cases sndWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  rcases hscan with ⟨wsc⟩
  have hscan' : CorePolyTimeFn _ := ⟨wsc⟩
  have hseen' := core_headBit_of (core_fst_of hscan')
  have hcnt' := core_fst_of (core_snd_of hscan')
  have hq' := core_snd_of (core_snd_of hscan')
  have hloop := core_loopBits_bounded hcnt' (core_pair (core_const []) hq') hstep
    (fun u acc => ∃ revPre rem, acc = pairWord revPre rem ∧
      revPre.length + rem.length ≤ (sndWord (sndWord (
        match parseUnary (f u) with
        | none => pairWord [false] (pairWord [] [])
        | some (n, q) => pairWord [true] (pairWord (List.replicate n true) q)))).length)
    (2 * wsc.coeff + 4) wsc.deg
    (fun u => ⟨[], _, rfl, by simp⟩)
    (fun u _ acc ⟨revPre, rem, hacc_eq, hl⟩ => by
      subst hacc_eq
      have hsl := wsc.len_le u
      have hqlen : (sndWord (sndWord (
        match parseUnary (f u) with
        | none => pairWord [false] (pairWord [] [])
        | some (n, q) => pairWord [true] (pairWord (List.replicate n true) q)))).length ≤
          wsc.coeff * (u.length + 1) ^ wsc.deg :=
        le_trans (sndWord_length_le _) (le_trans (sndWord_length_le _) hsl)
      have h1 : 1 ≤ (u.length + 1) ^ wsc.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hsz : (pairWord revPre rem).length ≤ (2 * wsc.coeff + 4) * (u.length + 1) ^ wsc.deg := by
        rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]
        have h2p : 2 * revPre.length + rem.length + 1 ≤ 2 * (revPre.length + rem.length) + 1 := by omega
        have h2hl := Nat.mul_le_mul_left 2 (le_trans hl hqlen)
        have h4 : 1 ≤ 4 * (u.length + 1) ^ wsc.deg := by omega
        omega
      refine ⟨hsz, ?_⟩
      cases rem with
      | nil => exact ⟨revPre, [], by simp [takeDropStep], hl⟩
      | cons b rs => exact ⟨b :: revPre, rs, by simp [takeDropStep], by simp at hl ⊢; omega⟩)
  have hlenOk := core_eq (core_unaryLenMul (core_fst_of hloop) (core_const [true])) hcnt'
  have hfold_gen : ∀ (u xs revPre rem : BWord),
      xs.foldl (fun a b => takeDropStep b a u) (pairWord revPre rem) =
        if xs.length ≤ rem.length then
          pairWord ((rem.take xs.length).reverse ++ revPre) (rem.drop xs.length)
        else
          pairWord (rem.reverse ++ revPre) [] := by
    intro u xs
    induction xs with
    | nil => intro revPre rem; simp
    | cons _ xs ih =>
        intro revPre rem
        cases rem with
        | nil =>
            rw [takeDropStep_foldl_nil]
            simp
        | cons b rs =>
            have hs : ∀ d, takeDropStep d (pairWord revPre (b :: rs)) u =
                pairWord (b :: revPre) rs := fun _ => by simp [takeDropStep]
            rw [List.foldl_cons, hs, ih (b :: revPre) rs]
            simp only [List.length_cons, Nat.add_le_add_iff_right]
            split_ifs with hle <;> simp [List.append_assoc]
  have hres := core_ite hseen'
    (core_ite hlenOk
      (core_pair (core_const [true])
        (core_pair (core_reverse_of (core_fst_of hloop)) (core_snd_of hloop)))
      (core_const (pairWord [false] (pairWord [] []))))
    (core_const (pairWord [false] (pairWord [] [])))
  refine hres.of_eq fun x => ?_
  rcases hp : parseUnary (f x) with _ | ⟨n, q⟩
  · simp [unpackPairProof, hp]
  · have hfg := hfold_gen x (List.replicate n true) [] q
    simp only [List.length_replicate, List.append_nil] at hfg
    by_cases hle : n ≤ q.length
    · simp only [hle, ↓reduceIte] at hfg
      simp [unpackPairProof, hp, hle, hfg]
    · simp only [hle, ↓reduceIte] at hfg
      have hqne : q.length ≠ n := by omega
      simp [unpackPairProof, hp, hle, hfg, hqne]

/-- Unpacking-validity check `(unpackPairProof (f x)).isSome` is in `CorePolyTimeFn`. -/
theorem core_unpackPair_ok {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(unpackPairProof (f x)).isSome]) :=
  (core_fst_of (core_takeDrop_parts hf)).of_eq fun x => by
    cases unpackPairProof (f x) <;> rfl

/-- First projection `(unpackPairProof (f x)).elim [] Prod.fst` is in `CorePolyTimeFn`. -/
theorem core_unpackPair_fst {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match unpackPairProof (f x) with | none => [] | some p => p.1) :=
  (core_fst_of (core_snd_of (core_takeDrop_parts hf))).of_eq fun x => by
    cases unpackPairProof (f x) <;> simp

/-- Second projection `(unpackPairProof (f x)).elim [] Prod.snd` is in `CorePolyTimeFn`. -/
theorem core_unpackPair_snd {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match unpackPairProof (f x) with | none => [] | some p => p.2) :=
  (core_snd_of (core_snd_of (core_takeDrop_parts hf))).of_eq fun x => by
    cases unpackPairProof (f x) <;> simp

/-- Simulating a total polynomial-time `BinaryMachine.Program` decider on a `CorePolyTimeFn`
argument `f x` yields `CorePolyTimeFn`. -/
theorem core_runTotalBMProgBool {p : BinaryMachine.Program} {c k : Nat}
    (htot : ∀ z : BWord, ∃ b : Bool, BinaryMachine.evaluate p z (c * (z.length + 1) ^ k) = some b)
    {f : BWord → BWord} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x =>
      [decide (BinaryMachine.evaluate p (f x) (c * ((f x).length + 1) ^ k) = some true)]) := by
  have hhd := core_headBit_of
    (core_tailW_of (core_fst_of (core_snd_of (core_snd_of (core_comp (corePolyTimeFn_runBMConfig p c k) hf)))))
  refine hhd.of_eq fun x => ?_
  obtain ⟨b, hb⟩ := htot (f x)
  have hsp := hb
  unfold BinaryMachine.evaluate BinaryMachine.haltOutput at hsp
  obtain ⟨ins, _, hif⟩ := Option.bind_eq_some_iff.mp hsp
  split_ifs at hif with h0
  rw [hb]
  simp only [encCfg, fstWord_pairWord, sndWord_pairWord, hif]
  cases b <;> rfl

/-- Simulating a `BinaryMachine` transducer `p` on `fa x` for `(fcw x).length + 1` steps via
`evalBMCodeBounded` preserves `CorePolyTimeFn`. -/
theorem core_evalTransducerBounded {fcw fa : BWord → BWord}
    (hcw : CorePolyTimeFn fcw) (ha : CorePolyTimeFn fa) (p : BinaryMachine.Program) :
    CorePolyTimeFn (fun x => (evalTransducer p (fa x) ((fcw x).length + 1)).getD []) := by
  have hev := core_evalBMCodeBounded (core_const (encBMProg p)) ha hcw 0
  refine hev.of_eq fun x => ?_
  have hq := evalBMCodeBounded_eq p (fa x) (fcw x).length 0
  simpa using hq

private def prefixUnaryStep (s : Fin 2) (b : Bool) : Fin 2 × BWord :=
  if s.val = 0 then (if b then (0, [true]) else (1, [])) else (1, [])

private theorem prefixUnaryStep_foldl :
    ∀ (xs acc : BWord),
      (xs.foldl (streamFoldStep prefixUnaryStep) (0, acc)).2 =
        match parseUnary xs with
        | none => acc ++ List.replicate xs.length true
        | some (n, _) => acc ++ List.replicate n true
  | [], acc => by simp [parseUnary]
  | b :: xs, acc => by
      cases b with
      | false =>
          have hs : streamFoldStep prefixUnaryStep (0, acc) false = (1, acc) := by
            simp [streamFoldStep, prefixUnaryStep]
          have h1 : ∀ (ys : BWord) (a : BWord),
              ys.foldl (streamFoldStep prefixUnaryStep) (1, a) = (1, a) := by
            intro ys
            induction ys with
            | nil => intro a; rfl
            | cons y ys' ihy =>
                intro a
                simpa [streamFoldStep, prefixUnaryStep] using ihy a
          rw [List.foldl_cons, hs, h1]
          simp [parseUnary]
      | true =>
          have hs : streamFoldStep prefixUnaryStep (0, acc) true = (0, acc ++ [true]) := by
            simp [streamFoldStep, prefixUnaryStep]
          rw [List.foldl_cons, hs, prefixUnaryStep_foldl xs (acc ++ [true])]
          rcases hp : parseUnary xs with _ | ⟨n, q⟩ <;>
            simp [parseUnary, hp, List.replicate_succ, List.append_assoc]

private def unpackPairSndBlock : BinaryBlock.Block 1 :=
  (pushFieldIrred 1).seq
    (((streamTransduceWord prefixUnaryStep 0).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1))).seq
      (((tailAfterZeroBlock 1).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1))).seq
        ((acrossFields1_irred 1 dropSelfAtUnary).seq
          ((acrossFields1_irred 1 dropFirstField).seq dropFirstField))))

private theorem unpackPairSndBlock_len_pos : 0 < unpackPairSndBlock.len := by
  simp [unpackPairSndBlock, pushFieldIrred_len_pos]

private theorem unpackPairProof_snd_eq_drop (z : BWord) :
    (match unpackPairProof z with | none => ([] : BWord) | some p => p.2) =
      match parseUnary z with | none => [] | some (n, q) => q.drop n := by
  rcases hp : parseUnary z with _ | ⟨n, q⟩
  · simp [unpackPairProof, hp]
  · by_cases hle : n ≤ q.length
    · simp [unpackPairProof, hp, hle]
    · simp [unpackPairProof, hp, hle, List.drop_of_length_le (by omega : q.length ≤ n)]

/-- Extracting the proof component from `pairProof x π` is a `PolyTimeBlockMap`. -/
theorem polyTimeBlockMap_unpackPairSnd :
    PolyTimeBlockMap (fun z => match unpackPairProof z with | none => [] | some p => p.2) := by
  refine ⟨unpackPairSndBlock, 2000000, 3, unpackPairSndBlock_len_pos, fun z => ?_,
    fun {p base exits} L M h z => ?_⟩
  · dsimp only
    rw [unpackPairProof_snd_eq_drop]
    rcases hp : parseUnary z with _ | ⟨n, q⟩
    · simp
    · have hqz : q.length ≤ z.length := by
        have := parseUnary_sound hp
        have := congrArg List.length this
        simp only [unary_length, List.length_append] at this
        omega
      have hdrop : (q.drop n).length ≤ z.length := by simp; omega
      have h1 : 1 ≤ (z.length + 1) ^ 3 := Nat.one_le_pow 3 (z.length + 1) (Nat.succ_pos _)
      have hz : z.length ≤ 2000000 * (z.length + 1) ^ 3 := by
        calc z.length ≤ z.length + 1 := Nat.le_succ _
          _ = (z.length + 1) ^ 1 := (Nat.pow_one _).symm
          _ ≤ (z.length + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
          _ ≤ 2000000 * (z.length + 1) ^ 3 := Nat.le_mul_of_pos_left _ (by decide)
      exact le_trans hdrop hz
  · set S := z.length + 10
    have hS10 : 10 ≤ S := by dsimp only [S]; omega
    have hS_sq : S ≤ S ^ 2 := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ 2 := Nat.pow_le_pow_right (by omega) (by decide)
    have hS_cu : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    unfold unpackPairSndBlock at h
    have i1 := h.seq_left (Or.inl (by decide))
    have i2 := h.seq_right.seq_left (Or.inl (by decide))
    have i3 := h.seq_right.seq_right.seq_left (Or.inl (by decide))
    have i4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
    have i5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl (by decide))
    have i6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
    obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [z] rfl i1 L M
    obtain ⟨iStr, iP0a, iP0b⟩ := i2.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    have hmB : ∀ (s : Fin 2) (b : Bool), (prefixUnaryStep s b).2.length ≤ 1 := by
      intro s b; dsimp only [prefixUnaryStep]; split_ifs <;> simp
    obtain ⟨t2, M2, ht2, e2⟩ := streamTransduceWord_exec (K := 2) (by decide)
      prefixUnaryStep [] hmB iStr z [] L M1
    have hres2 := prefixUnaryStep_foldl z []
    simp only [List.nil_append] at hres2
    set res2 := z.foldl (streamFoldStep prefixUnaryStep) (⟨0, by decide⟩, [])
    set u := match parseUnary z with | none => List.replicate z.length true | some (n, _) => List.replicate n true
    have hu_eq : res2.2 = u := by simpa [res2, u] using hres2
    have hu_len : u.length ≤ z.length := by
      rcases hp : parseUnary z with _ | ⟨n, q⟩
      · simp [u, hp]
      · have := congrArg List.length (parseUnary_sound hp)
        simp only [unary_length, List.length_append] at this
        simp only [u, hp, List.length_replicate]; omega
    rw [hu_eq] at e2
    have hp2 : 0 < (((streamTransduceWord prefixUnaryStep 0).seq2
        (passJump (0 : Fin 1)) (passJump (0 : Fin 1))).len) := by
      simp [BinaryBlock.Block.seq2, streamTransduceWord]
    have hp3 : 0 < (((tailAfterZeroBlock 1).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1))).len) := by
      simp [BinaryBlock.Block.seq2]
    have hdrop_len : 0 < dropFirstField.len := by simp [dropFirstField, shiftAcrossBlank]
    set ent2 := BinaryBlock.entry
      ((streamTransduceWord prefixUnaryStep 0).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1)))
      (base + (pushFieldIrred 1).len)
      (BinaryBlock.exits1 (BinaryBlock.entry
        (((tailAfterZeroBlock 1).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1))).seq
        ((acrossFields1_irred 1 dropSelfAtUnary).seq ((acrossFields1_irred 1 dropFirstField).seq dropFirstField)))
        (base + (pushFieldIrred 1).len +
          ((streamTransduceWord prefixUnaryStep 0).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1))).len)
        exits))
    set ent3 := BinaryBlock.entry ((tailAfterZeroBlock 1).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1)))
      (base + (pushFieldIrred 1).len +
        ((streamTransduceWord prefixUnaryStep 0).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1))).len)
      (BinaryBlock.exits1 (BinaryBlock.entry ((acrossFields1_irred 1 dropSelfAtUnary).seq
          ((acrossFields1_irred 1 dropFirstField).seq dropFirstField))
        (base + (pushFieldIrred 1).len +
          ((streamTransduceWord prefixUnaryStep 0).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1))).len +
          ((tailAfterZeroBlock 1).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1))).len)
        exits))
    have e2_join :
        ∃ M2', t2 ≤ (z.length + 1) * (2 * z.length + 2 * 0 + 2 * (0 + z.length * 2) + 3 * 2 + 16) ∧
          Executes (BinaryMachine.step p)
            (ent2, L, none, encodeFields [z, []] ++ blanks M1)
            (t2 + 1)
            (ent3, L, none, encodeFields [z, u] ++ blanks M2') := by
      dsimp only [ent2]
      rw [BinaryBlock.entry_of_pos hp2]
      have hin : encodeFields (z :: ([] ++ [[]])) ++ blanks M1 = encodeFields [z, []] ++ blanks M1 := rfl
      have hout : encodeFields (z :: ([] ++ [u])) ++ blanks M2 = encodeFields [z, u] ++ blanks M2 := rfl
      rw [hin, hout] at e2
      cases hs : res2.1.val with
      | zero =>
          have hfin : res2.1 = 0 := Fin.ext hs
          rw [hfin, BinaryBlock.exits2_zero, BinaryBlock.entry_of_pos (passJump_len_pos (0 : Fin 1))] at e2
          refine ⟨M2, ht2, ?_⟩
          dsimp only [ent3]
          rw [BinaryBlock.entry_of_pos hp3]
          have ep := passJump_exec iP0a (L, none, encodeFields [z, u] ++ blanks M2)
          rw [BinaryBlock.exits1_app, BinaryBlock.entry_of_pos (Nat.add_pos_left hp3 _)] at ep
          exact execComp e2 ep
      | succ k =>
          have hfin : res2.1 = 1 := Fin.ext (by have := res2.1.isLt; omega)
          rw [hfin, BinaryBlock.exits2_one, BinaryBlock.entry_of_pos (passJump_len_pos (0 : Fin 1))] at e2
          refine ⟨M2, ht2, ?_⟩
          dsimp only [ent3]
          rw [BinaryBlock.entry_of_pos hp3]
          have ep := passJump_exec iP0b (L, none, encodeFields [z, u] ++ blanks M2)
          rw [BinaryBlock.exits1_app, BinaryBlock.entry_of_pos (Nat.add_pos_left hp3 _)] at ep
          exact execComp e2 ep
    obtain ⟨M2', ht2', e2j⟩ := e2_join
    obtain ⟨iTail, iT0, iT1⟩ := i3.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    have htail := tailAfterZeroBlock_any_exec (mid := [u]) (by simp) iTail z L M2'
    set rem := match parseUnary z with | none => ([] : BWord) | some (_, q) => q
    have hrem_len : rem.length ≤ z.length := by
      rcases hp : parseUnary z with _ | ⟨n, q⟩
      · simp [rem, hp]
      · have := congrArg List.length (parseUnary_sound hp)
        simp only [unary_length, List.length_append] at this
        simp only [rem, hp]; omega
    have e3_join :
        ∃ t3 M3, t3 ≤ 40 * (z.length + fieldsCost [u] + 10) ^ 2 ∧
          Executes (BinaryMachine.step p)
            (ent3, L, none, encodeFields [z, u] ++ blanks M2')
            (t3 + 1)
            (base + (pushFieldIrred 1).len +
              ((streamTransduceWord prefixUnaryStep 0).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1))).len +
              ((tailAfterZeroBlock 1).seq2 (passJump (0 : Fin 1)) (passJump (0 : Fin 1))).len,
              L, none, encodeFields [z, u, rem] ++ blanks M3) := by
      have hin3 : encodeFields (z :: [u]) ++ blanks M2' = encodeFields [z, u] ++ blanks M2' := rfl
      rcases hp : parseUnary z with _ | ⟨n, q⟩
      · simp only [hp] at htail
        obtain ⟨t3, M3, ht3, e3⟩ := htail
        rw [BinaryBlock.exits2_zero, BinaryBlock.entry_of_pos (passJump_len_pos (0 : Fin 1))] at e3
        have ep := passJump_exec iT0 (L, none, encodeFields (z :: ([u] ++ [[]])) ++ blanks M3)
        rw [BinaryBlock.exits1_app,
          BinaryBlock.entry_of_pos (Nat.add_pos_left (acrossFields1_irred_len_pos 1 dropSelfAtUnary) _)] at ep
        have hcomp := execComp e3 ep
        have heq_rem : encodeFields (z :: ([u] ++ [[]])) ++ blanks M3 =
            encodeFields [z, u, rem] ++ blanks M3 := by
          simp [rem, hp, encodeFields, List.append_assoc]
        rw [hin3, heq_rem] at hcomp
        refine ⟨t3, M3, ht3, ?_⟩
        dsimp only [ent3]
        rw [BinaryBlock.entry_of_pos hp3]
        exact hcomp
      · simp only [hp] at htail
        obtain ⟨_, t3, M3, ht3, e3⟩ := htail
        rw [BinaryBlock.exits2_one, BinaryBlock.entry_of_pos (passJump_len_pos (0 : Fin 1))] at e3
        have ep := passJump_exec iT1 (L, none, encodeFields (z :: ([u] ++ [q])) ++ blanks M3)
        rw [BinaryBlock.exits1_app,
          BinaryBlock.entry_of_pos (Nat.add_pos_left (acrossFields1_irred_len_pos 1 dropSelfAtUnary) _)] at ep
        have hcomp := execComp e3 ep
        have heq_rem : encodeFields (z :: ([u] ++ [q])) ++ blanks M3 =
            encodeFields [z, u, rem] ++ blanks M3 := by
          simp [rem, hp, encodeFields, List.append_assoc]
        rw [hin3, heq_rem] at hcomp
        refine ⟨t3, M3, ht3, ?_⟩
        dsimp only [ent3]
        rw [BinaryBlock.entry_of_pos hp3]
        exact hcomp
    obtain ⟨t3, M3, ht3, e3j⟩ := e3_join
    obtain ⟨t4, R4, ht4, ⟨M4, hR4⟩, e4⟩ := acrossFields1_irred_exec [z] i4
      (L := L) (R := encodeFields [u, rem] ++ blanks M3)
      (P := fun R4 => ∃ M4, R4 = encodeFields [u, rem.drop u.length] ++ blanks M4)
      (Bnd := 60 * (u.length + rem.length + 10) ^ 3)
      (fun hiD => by
        obtain ⟨td, Md, htd, hed⟩ := dropSelfAtUnary_exec hiD u.length rem _ M3
        rw [BinaryBlock.entry_of_pos dropSelfAtUnary_len_pos]
        have hrep_u : List.replicate u.length true = u := by
          rcases hp : parseUnary z with _ | ⟨n, q⟩ <;> simp [u, hp]
        rw [hrep_u] at hed
        exact ⟨td, _, htd, ⟨Md, rfl⟩, hed⟩)
    rw [hR4, BinaryBlock.exits1_app, BinaryBlock.entry_seq,
      BinaryBlock.entry_of_pos (acrossFields1_irred_len_pos 1 dropFirstField)] at e4
    set resW := rem.drop u.length
    obtain ⟨t5, R5, ht5, ⟨M5, hR5⟩, e5⟩ := acrossFields1_irred_exec [z] i5
      (L := L) (R := encodeFields [u, resW] ++ blanks M4)
      (P := fun R5 => ∃ M5, R5 = encodeFields [resW] ++ blanks M5)
      (Bnd := (u.length + 2) * (8 * u.length + 6 * resW.length + 24))
      (fun hiDf => by
        obtain ⟨td, Md, htd, hexd⟩ := dropFirstField_exec hiDf u resW _ M4
        rw [BinaryBlock.entry_of_pos hdrop_len]
        exact ⟨td, _, htd, ⟨Md, rfl⟩, hexd⟩)
    rw [hR5, BinaryBlock.exits1_app, BinaryBlock.entry_of_pos hdrop_len] at e5
    obtain ⟨t6, M6, ht6, e6⟩ := dropFirstField_exec i6 z resW L M5
    have hdrop_eq : resW = match unpackPairProof z with | none => [] | some p => p.2 := by
      rw [unpackPairProof_snd_eq_drop]
      rcases hp : parseUnary z with _ | ⟨n, q⟩ <;> simp [resW, rem, u, hp]
    have h1_S3 : 1 ≤ S ^ 3 := Nat.one_le_pow 3 S (by omega)
    have hS_S3 : S ≤ S ^ 3 := Nat.le_trans hS_sq hS_cu
    have ht1_b : t1 ≤ 4 * S ^ 3 := by
      simp only [fieldsCost] at ht1
      have : t1 ≤ 4 * S := by dsimp only [S] at ht1 ⊢; omega
      exact Nat.le_trans this (Nat.mul_le_mul_left 4 hS_S3)
    have ht2_b : t2 + 1 ≤ 20 * S ^ 3 := by
      have h1 : t2 ≤ (z.length + 1) * (8 * S) :=
        Nat.le_trans ht2' (Nat.mul_le_mul_left _ (by omega))
      have h2 : (z.length + 1) * (8 * S) ≤ S * (8 * S) := Nat.mul_le_mul_right _ (by omega)
      have h3 : S * (8 * S) = 8 * S ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      have h2s : t2 + 1 ≤ 20 * S ^ 2 := by
        have : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S (by omega)
        omega
      exact Nat.le_trans h2s (Nat.mul_le_mul_left 20 hS_cu)
    have ht3_b : t3 + 1 ≤ 180 * S ^ 3 := by
      simp only [fieldsCost] at ht3
      have hhp : (z.length + (u.length + 2 + 0) + 10) ^ 2 ≤ (2 * S) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have h2sq : 40 * (2 * S) ^ 2 = 160 * S ^ 2 := by
        have h22 : (2 : Nat) ^ 2 = 4 := rfl
        rw [Nat.mul_pow, h22, ← Nat.mul_assoc]
      have h1_S2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S (by omega)
      have h3s : t3 + 1 ≤ 180 * S ^ 2 := by
        have := Nat.le_trans ht3 (Nat.mul_le_mul_left 40 hhp)
        omega
      exact Nat.le_trans h3s (Nat.mul_le_mul_left 180 hS_cu)
    have ht4_b : t4 ≤ 500 * S ^ 3 := by
      simp only [fieldsCost] at ht4
      have h1 : (u.length + rem.length + 10) ^ 3 ≤ (2 * S) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h2sq : 60 * (2 * S) ^ 3 = 480 * S ^ 3 := by
        have h23 : (2 : Nat) ^ 3 = 8 := rfl
        rw [Nat.mul_pow, h23, ← Nat.mul_assoc]
      have h4m := Nat.mul_le_mul_left 60 h1
      have : 2 * (z.length + 2 + 0) + 1 ≤ 4 * S ^ 3 := by
        have : 2 * (z.length + 2 + 0) + 1 ≤ 4 * S := by dsimp only [S]; omega
        exact Nat.le_trans this (Nat.mul_le_mul_left 4 hS_S3)
      omega
    have hresW_le : resW.length ≤ z.length := by
      have : resW.length ≤ rem.length := by dsimp only [resW]; simp
      omega
    have ht5_b : t5 ≤ 20 * S ^ 3 := by
      simp only [fieldsCost] at ht5
      have h1 := Nat.mul_le_mul (show u.length + 2 ≤ S by dsimp only [S]; omega)
        (show 8 * u.length + 6 * resW.length + 24 ≤ 14 * S by dsimp only [S]; omega)
      have hr : S * (14 * S) = 14 * S ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      have h2f : 2 * (z.length + 2 + 0) + 1 ≤ 4 * S := by dsimp only [S]; omega
      have h5s : t5 ≤ 20 * S ^ 2 := by
        have : S ≤ S ^ 2 := hS_sq
        omega
      exact Nat.le_trans h5s (Nat.mul_le_mul_left 20 hS_cu)
    have ht6_b : t6 ≤ 20 * S ^ 3 := by
      have h1 := Nat.mul_le_mul (show z.length + 2 ≤ S by dsimp only [S]; omega)
        (show 8 * z.length + 6 * resW.length + 24 ≤ 14 * S by dsimp only [S]; omega)
      have hr : S * (14 * S) = 14 * S ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      have h6s : t6 ≤ 20 * S ^ 2 := by omega
      exact Nat.le_trans h6s (Nat.mul_le_mul_left 20 hS_cu)
    have ht_all : t1 + (t2 + 1 + (t3 + 1 + (t4 + (t5 + t6)))) ≤ 2000000 * S ^ 3 := by omega
    refine ⟨t1 + (t2 + 1 + (t3 + 1 + (t4 + (t5 + t6)))), M6, ht_all, ?_⟩
    dsimp only
    rw [← hdrop_eq]
    rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos hp2] at e1
    have he1_out : encodeFields ([z] ++ [[]]) ++ blanks M1 = encodeFields [z, []] ++ blanks M1 := rfl
    rw [he1_out] at e1
    have h_e1_t : ent2 = base + (pushFieldIrred 1).len := by
      dsimp only [ent2]; exact BinaryBlock.entry_of_pos hp2 _ _
    rw [← h_e1_t] at e1
    have he4_in : encodeFields [z] ++ (encodeFields [u, rem] ++ blanks M3) =
        encodeFields [z, u, rem] ++ blanks M3 := by
      rw [← List.append_assoc, ← encodeFields_append]; rfl
    have he4_out : encodeFields [z] ++ (encodeFields [u, resW] ++ blanks M4) =
        encodeFields [z, u, resW] ++ blanks M4 := by
      rw [← List.append_assoc, ← encodeFields_append]; rfl
    rw [he4_in, he4_out] at e4
    have he5_in : encodeFields [z] ++ (encodeFields [u, resW] ++ blanks M4) =
        encodeFields [z, u, resW] ++ blanks M4 := by
      rw [← List.append_assoc, ← encodeFields_append]; rfl
    have he5_out : encodeFields [z] ++ (encodeFields [resW] ++ blanks M5) =
        encodeFields [z, resW] ++ blanks M5 := by
      rw [← List.append_assoc, ← encodeFields_append]; rfl
    rw [he5_in, he5_out] at e5
    exact execComp e1 (execComp e2j (execComp e3j (execComp e4 (execComp e5 e6))))

end Bridges

/-! ## Section 2: Proof-System Automatability & Pudlák (2003) Characterization -/

section Automatability

/-- A `CookReckhowVerifier V` is automatable if some clocked `BinaryMachine` transducer
`prog` outputs a valid `V`-proof of `x` in time polynomial in `|x| + |π|` whenever `x` has
some `V`-proof `π`. -/
def Automatable (V : CookReckhowVerifier) : Prop :=
  ∃ (prog : BinaryMachine.Program) (c k : Nat),
    ∀ x π : BWord, V.accepts x π = true →
      ∃ pf : BWord, V.accepts x pf = true ∧
        evalTransducer prog x (c * (x.length + π.length + 1) ^ k) = some pf

/-- Size-bounded automatability: given `(x, 1^s)` encoded via `pairProof x u`, outputs a
valid `V`-proof of `x` in time polynomial in `|x| + |u|` whenever `x` has a `V`-proof of
length `≤ |u|`. -/
def BoundedAutomatable (V : CookReckhowVerifier) : Prop :=
  ∃ (prog : BinaryMachine.Program) (c k : Nat),
    ∀ x π u : BWord, π.length ≤ u.length → V.accepts x π = true →
      ∃ pf : BWord, V.accepts x pf = true ∧
        evalTransducer prog (pairProof x u) (c * (x.length + u.length + 1) ^ k) = some pf

/-- A `CookReckhowVerifier V` is weakly automatable if some `CookReckhowVerifier Q`
p-simulates `V` and is automatable. -/
def WeaklyAutomatable (V : CookReckhowVerifier) : Prop :=
  ∃ Q : CookReckhowVerifier, OptimalProofSystems.pSimulates Q V ∧ Automatable Q

/-- Polynomial-time distinguishability of the canonical disjoint `NP`-pair
`CanonPair(V) = (SAT*, REF_V)` for a `CookReckhowVerifier V`: `D ∈ P` outputs `false` on
`pairProof x u` whenever `x` is satisfiable (`satWord x = true`) and `true` whenever `x`
has a `V`-refutation `π` of length `≤ |u|`. -/
def PolyDistinguishesCanonPair (V : CookReckhowVerifier) : Prop :=
  ∃ D : BWord → Bool, SATCertificate.InP D ∧
    (∀ x u : BWord, satWord x = true → D (pairProof x u) = false) ∧
    (∀ x π u : BWord, π.length ≤ u.length → V.accepts x π = true → D (pairProof x u) = true)

private theorem evalTransducer_mono {p : BinaryMachine.Program} {x w : BWord} {t₁ t₂ : Nat}
    (hle : t₁ ≤ t₂) (h : evalTransducer p x t₁ = some w) :
    evalTransducer p x t₂ = some w := by
  rw [evalTransducer_spec] at h ⊢
  obtain ⟨t, ht, fin, hex, ho⟩ := h
  exact ⟨t, Nat.le_trans ht hle, fin, hex, ho⟩

/-- Every automatable `CookReckhowVerifier` is boundedly automatable. -/
theorem automatable_implies_boundedAutomatable {V : CookReckhowVerifier}
    (h : Automatable V) : BoundedAutomatable V := by
  obtain ⟨prog, c, k, hauto⟩ := h
  have hfn : CorePolyTimeFn
      (fun z => (evalTransducer prog (match unpackPairProof z with | none => [] | some p => p.1)
        ((List.replicate (c * (z.length + 1) ^ k) true).length + 1)).getD []) :=
    core_evalTransducerBounded (core_polyBudget c k) (core_unpackPair_fst core_id) prog
  obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hfn
  refine ⟨w.prog, w.coeff * 2 ^ w.deg + 1, w.deg, fun x π u hlen hacc => ?_⟩
  obtain ⟨pf, hpf_acc, hpf_ev⟩ := hauto x π hacc
  have hbud' : c * (x.length + π.length + 1) ^ k ≤
      (List.replicate (c * ((pairProof x u).length + 1) ^ k) true).length + 1 := by
    have hxy : x.length + π.length + 1 ≤ (pairProof x u).length + 1 := by
      simp only [pairProof_length]; omega
    have hp := Nat.pow_le_pow_left hxy k
    have hm := Nat.mul_le_mul_left c hp
    simp only [List.length_replicate]; omega
  have hrun := evalTransducer_mono hbud' hpf_ev
  have hspec := w.spec (pairProof x u)
  simp only [unpackPairProof_pairProof, hrun, Option.getD_some] at hspec
  refine ⟨pf, hpf_acc, evalTransducer_mono ?_ hspec⟩
  have h2 : (pairProof x u).length + 1 ≤ 2 * (x.length + u.length + 1) := by
    simp only [pairProof_length]; omega
  have hp := Nat.pow_le_pow_left h2 w.deg
  rw [Nat.mul_pow] at hp
  have hm := Nat.mul_le_mul_left w.coeff hp
  rw [← Nat.mul_assoc] at hm
  have h1 : 1 ≤ (x.length + u.length + 1) ^ w.deg :=
    Nat.one_le_pow w.deg _ (Nat.succ_pos _)
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Reflexivity of `OptimalProofSystems.pSimulates`: every `CookReckhowVerifier` p-simulates itself. -/
theorem pSimulates_refl (V : CookReckhowVerifier) : OptimalProofSystems.pSimulates V V := by
  refine ⟨fun z => match unpackPairProof z with | none => [] | some p => p.2,
    polyTimeBlockMap_unpackPairSnd, fun x π hacc => ?_⟩
  simpa [unpackPairProof_pairProof] using hacc

/-- Every automatable `CookReckhowVerifier` is weakly automatable. -/
theorem automatable_implies_weaklyAutomatable {V : CookReckhowVerifier}
    (h : Automatable V) : WeaklyAutomatable V :=
  ⟨V, pSimulates_refl V, h⟩

/-- Forward Pudlák (2003) direction: if `V` is weakly automatable, then its canonical
disjoint `NP`-pair `CanonPair(V) = (SAT*, REF_V)` is polynomial-time distinguishable. -/
theorem weaklyAutomatable_implies_poly_distinguisher_sat_ref {V : CookReckhowVerifier}
    (h : WeaklyAutomatable V) : PolyDistinguishesCanonPair V := by
  obtain ⟨Q, ⟨f, ⟨_, cf, kf, _, hflen, _⟩, hsim⟩, ⟨progQ, cQ, kQ, hautoQ⟩⟩ := h
  set cB := cQ * (cf * 2 ^ kf + 2) ^ kQ + 1
  set kB := (kf + 1) * kQ
  have hcand : CorePolyTimeFn (fun z =>
      (evalTransducer progQ (match unpackPairProof z with | none => [] | some p => p.1)
        ((List.replicate (cB * (z.length + 1) ^ kB) true).length + 1)).getD []) :=
    core_evalTransducerBounded (core_polyBudget cB kB) (core_unpackPair_fst core_id) progQ
  let D : BWord → Bool := fun z =>
    match unpackPairProof z with
    | none => false
    | some (x, _) =>
        let pf' := (evalTransducer progQ x
          ((List.replicate (cB * (z.length + 1) ^ kB) true).length + 1)).getD []
        decide (BinaryMachine.evaluate Q.prog (pairProof x pf')
          (Q.c * ((pairProof x pf').length + 1) ^ Q.k) = some true)
  have hD_core : CorePolyTimeFn (fun z => [D z]) := by
    have hq := core_runTotalBMProgBool Q.total (core_pairProof_of (core_unpackPair_fst core_id) hcand)
    refine (core_ite (core_unpackPair_ok core_id) hq (core_const [false])).of_eq fun z => ?_
    dsimp only [D]
    rcases unpackPairProof z with _ | ⟨x, u⟩
    · simp
    · simp
  refine ⟨D, corePolyTimeFn_bool_to_inP hD_core, fun x u hsat => ?_, fun x π u hlen hacc => ?_⟩
  · dsimp only [D]
    rw [unpackPairProof_pairProof]
    dsimp only
    rw [decide_eq_false_iff_not]
    intro hQacc
    have hunsat := Q.sound_unsat ((Q.accepts_eq_true_iff _ _).mpr hQacc)
    rw [hsat] at hunsat
    cases hunsat
  · have hQπ : Q.accepts x (f (pairProof x π)) = true := hsim x π hacc
    obtain ⟨pf', hpf'_acc, hpf'_ev⟩ := hautoQ x (f (pairProof x π)) hQπ
    have hz1 : (pairProof x π).length + 1 ≤ (pairProof x u).length + 1 := by
      simp only [pairProof_length]; omega
    have hflen_b : (f (pairProof x π)).length ≤ cf * ((pairProof x u).length + 1) ^ kf :=
      le_trans (hflen (pairProof x π)) (Nat.mul_le_mul_left cf (Nat.pow_le_pow_left hz1 kf))
    have h1_kf : 1 ≤ ((pairProof x u).length + 1) ^ kf :=
      Nat.one_le_pow kf _ (Nat.succ_pos _)
    have hpow_kf : ((pairProof x u).length + 1) ^ kf ≤ ((pairProof x u).length + 1) ^ (kf + 1) :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ kf)
    have h1_kf1 : 1 ≤ ((pairProof x u).length + 1) ^ (kf + 1) :=
      Nat.one_le_pow (kf + 1) _ (Nat.succ_pos _)
    have hx_le : x.length ≤ (pairProof x u).length := by simp only [pairProof_length]; omega
    have hx1 : x.length + 1 ≤ ((pairProof x u).length + 1) ^ (kf + 1) := by
      calc x.length + 1 ≤ (pairProof x u).length + 1 := by omega
        _ = ((pairProof x u).length + 1) ^ 1 := (Nat.pow_one _).symm
        _ ≤ ((pairProof x u).length + 1) ^ (kf + 1) :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
    have hsum : x.length + (f (pairProof x π)).length + 1 ≤
        (cf * 2 ^ kf + 2) * ((pairProof x u).length + 1) ^ (kf + 1) := by
      have hcf1 : (f (pairProof x π)).length ≤ cf * ((pairProof x u).length + 1) ^ (kf + 1) :=
        le_trans hflen_b (Nat.mul_le_mul_left cf hpow_kf)
      have h2ge : 1 ≤ 2 ^ kf := Nat.one_le_pow kf 2 (by decide)
      have hcf2 : cf ≤ cf * 2 ^ kf := Nat.le_mul_of_pos_right cf h2ge
      have hcfp : cf * ((pairProof x u).length + 1) ^ (kf + 1) ≤
          cf * 2 ^ kf * ((pairProof x u).length + 1) ^ (kf + 1) :=
        Nat.mul_le_mul_right _ hcf2
      rw [Nat.add_mul]
      omega
    have hbud : cQ * (x.length + (f (pairProof x π)).length + 1) ^ kQ ≤
        cB * ((pairProof x u).length + 1) ^ kB := by
      have hp := Nat.pow_le_pow_left hsum kQ
      rw [Nat.mul_pow, ← Nat.pow_mul] at hp
      have hm := Nat.mul_le_mul_left cQ hp
      rw [← Nat.mul_assoc] at hm
      have h1kB : 1 ≤ ((pairProof x u).length + 1) ^ kB :=
        Nat.one_le_pow kB _ (Nat.succ_pos _)
      dsimp only [cB, kB]
      rw [Nat.add_mul, Nat.one_mul]
      exact le_trans hm (Nat.le_add_right _ _)
    have hrun := evalTransducer_mono (Nat.le_trans hbud (Nat.le_succ _)) hpf'_ev
    dsimp only [D]
    rw [unpackPairProof_pairProof]
    dsimp only
    simp only [List.length_replicate]
    rw [hrun, Option.getD_some, decide_eq_true_eq]
    exact (Q.accepts_eq_true_iff x pf').mp hpf'_acc

private def pairBuildLoopBodyPrep1 (cD kD : Nat) : BinaryBlock.Block 1 :=
  (pushFieldIrred 2).seq
    ((mapScanIrred 0 1 (fun _ => [true])).seq
      ((appendConstIrred 2 [false]).seq
        ((mapScanIrred 0 1 (fun b => [b])).seq
          ((mapScanIrred 1 0 (fun b => [b])).seq
            (pushPolyUnaryBlock cD kD 2 0)))))

private theorem pairBuildLoopBodyPrep1_len_pos (cD kD : Nat) :
    0 < (pairBuildLoopBodyPrep1 cD kD).len := by
  simp [pairBuildLoopBodyPrep1, pushFieldIrred_len_pos]

private def pairBuildLoopBodyPrep2 (eD : Nat) : BinaryBlock.Block 1 :=
  (pushFieldIrred 4).seq
    ((mapScanIrred 3 0 (fun _ => [true])).seq
      ((appendConstIrred 4 (List.replicate eD true)).seq
        ((pushFieldIrred 5).seq
          ((appendConstIrred 5 (List.replicate eD true)).seq
            ((pushFieldIrred 6).seq
              ((mapScanIrred 3 2 (fun _ => [true])).seq
                ((pushFieldIrred 7).seq
                  (mapScanIrred 2 4 (fun b => [b])))))))))

private theorem pairBuildLoopBodyPrep2_len_pos (eD : Nat) :
    0 < (pairBuildLoopBodyPrep2 eD).len := by
  simp [pairBuildLoopBodyPrep2, pushFieldIrred_len_pos]

private def pairBuildLoopBody (cD kD eD : Nat) : BinaryBlock.Block 2 :=
  (pairBuildLoopBodyPrep1 cD kD).seq
    ((pairBuildLoopBodyPrep2 eD).seq
      ((acrossFields2_irred 4 (simCallBlock 0 0 0)).seq2
        ((wipeFieldsIrred 2 6).seq
          ((appendConstIrred 1 [true]).seq (passJump (1 : Fin 2))))
        ((wipeFieldsIrred 2 6).seq (passJump (0 : Fin 2)))))

private theorem pairBuildLoopBody_len_pos (cD kD eD : Nat) :
    0 < (pairBuildLoopBody cD kD eD).len := by
  simp [pairBuildLoopBody, pairBuildLoopBodyPrep1_len_pos]

private def pairSearchTransducer (cD kD eD : Nat) : BinaryMachine.Program :=
  (enterFieldBlock.seq
    ((pushFieldIrred 1).seq
      ((BinaryBlock.Block.loop (pairBuildLoopBody cD kD eD)).seq
        (dropFirstField.seq
          ((BinaryBlock.Block.atom 2).seq haltTransducerBlock))))).toProgram

private def pairLoopIterCost (cD kD eD : Nat) : Nat :=
  (pushPolyUnaryCost cD kD + 10 ^ 13) * 20 ^ (10 * kD + 14) * (cD + eD + 10) ^ 10

private theorem pairBuildLoopBodyPrep1_exec {p : BinaryMachine.Program} (cD kD eD : Nat)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : BinaryBlock.Installed (pairBuildLoopBodyPrep1 cD kD) p base exits)
    (x u : BWord) (M : Nat) :
    let z := pairProof x u
    let t_sim := cD * (z.length + 1) ^ kD
    let u_t := List.replicate t_sim true
    let S := z.length + 10
    let Z := (cD + eD + 10) ^ 10 * S ^ (10 * kD + 14)
    let Wz := 20 ^ (10 * kD + 14) * Z
    ∃ tp Mp, tp ≤ pushPolyUnaryCost cD kD * Wz + 200 * S ^ 2 ∧
      Executes (BinaryMachine.step p)
        (base, [], none, encodeFields [x, u] ++ blanks M)
        tp
        (exits 0, [], none, encodeFields [x, u, z, u_t] ++ blanks Mp) := by
  dsimp only
  set z := pairProof x u
  set t_sim := cD * (z.length + 1) ^ kD
  set u_t := List.replicate t_sim true
  set S := z.length + 10
  set K_d := 10 * kD + 14
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hS_pow (m_e : Nat) (hm : m_e ≤ K_d) : S ^ m_e ≤ S ^ K_d := Nat.pow_le_pow_right hS1 hm
  have hx_z : x.length ≤ z.length := by simp [z, pairProof_length]; omega
  have hu_z : u.length ≤ z.length := by simp [z, pairProof_length]; omega
  unfold pairBuildLoopBodyPrep1 at h
  have j1 := h.seq_left (Or.inl Nat.zero_lt_one)
  have j2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j3 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j4 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j5 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j6 := h.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [x, u] rfl j1 [] M
  obtain ⟨t2, M2, ht2, e2⟩ := mapScanIrred_exec [] [u] (fun _ => [true]) x [] rfl rfl j2 [] M1
  have hx1_fl : x.flatMap (fun _ => [true]) = List.replicate x.length true := by
    clear * -
    induction x with | nil => rfl | cons _ xs ih => simp [ih, List.replicate_succ]
  simp only [List.nil_append, hx1_fl] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := appendConstIrred_exec [x, u] (List.replicate x.length true) [false] rfl j3 [] M2
  have hun_eq : List.replicate x.length true ++ [false] = unary x.length := rfl
  rw [hun_eq] at e3
  obtain ⟨t4, M4, ht4, e4⟩ := mapScanIrred_exec [] [u] (fun b => [b]) x (unary x.length) rfl rfl j4 [] M3
  simp only [List.nil_append, flatMap_singleton_id] at e4
  obtain ⟨t5, M5, ht5, e5⟩ := mapScanIrred_exec [x] [] (fun b => [b]) u (unary x.length ++ x) rfl rfl j5 [] M4
  have hz_fl : (unary x.length ++ x) ++ u.flatMap (fun b => [b]) = z := by
    simp [z, pairProof]
  simp only [List.nil_append, List.cons_append, hz_fl] at e5
  obtain ⟨t6, M6, ht6, e6⟩ := pushPolyUnaryBlock_exec cD kD [x, u] [] z rfl rfl j6 M5
  have hp6 : [x, u] ++ z :: ([] : List BWord) = [x, u, z] := rfl
  rw [hp6] at e6 ht6
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (mapScanIrred_len_pos 0 1 _)] at e1
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (appendConstIrred_len_pos 2 _)] at e2
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (mapScanIrred_len_pos 0 1 _)] at e3
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (mapScanIrred_len_pos 1 0 _)] at e4
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_of_pos (pushPolyUnaryBlock_len_pos cD kD 2 0)] at e5
  simp only [List.cons_append, List.nil_append] at e1 e2 e3 e4 e5
  have e1_6 := execComp e1 (execComp e2 (execComp e3 (execComp e4 (execComp e5 e6))))
  set CE := cD + eD + 10
  set Z := CE ^ 10 * S ^ K_d
  set Wz := 20 ^ K_d * Z
  have hCE10 : 10 ≤ CE := by dsimp only [CE]; omega
  have ht6_Wz : t6 ≤ pushPolyUnaryCost cD kD * Wz := by
    simp only [fieldsCost] at ht6
    have hb20 : fieldsCost [x, u, z] + (z.length + 1) + 10 ≤ 20 * S := by
      simp only [fieldsCost, S]; omega
    have hp := Nat.pow_le_pow_left hb20 (2 * kD + 4)
    have hp2 : (20 * S) ^ (2 * kD + 4) ≤ 20 ^ K_d * S ^ K_d := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by dsimp only [K_d]; omega))
        (hS_pow (2 * kD + 4) (by dsimp only [K_d]; omega))
    have h1_CE10 : 1 ≤ CE ^ 10 := Nat.one_le_pow 10 CE (by omega)
    have hSKd_Z : S ^ K_d ≤ Z := by
      calc S ^ K_d = 1 * S ^ K_d := (Nat.one_mul _).symm
        _ ≤ CE ^ 10 * S ^ K_d := Nat.mul_le_mul_right _ h1_CE10
    have hfin : (fieldsCost [x, u, z] + (z.length + 1) + 10) ^ (2 * kD + 4) ≤ Wz :=
      Nat.le_trans (Nat.le_trans hp hp2) (Nat.mul_le_mul_left (20 ^ K_d) hSKd_Z)
    exact Nat.le_trans ht6 (Nat.mul_le_mul_left _ hfin)
  have ht_misc : t1 + t2 + t3 + t4 + t5 ≤ 200 * S ^ 2 := by
    simp only [fieldsCost, List.length_nil, List.length_singleton, List.length_replicate,
      max_self, List.length_append, unary_length] at ht1 ht2 ht3 ht4 ht5
    have h1_S2 : 100 ≤ S ^ 2 := by
      have := Nat.pow_le_pow_left hS10 2
      omega
    have h10_S2 : 10 * S ≤ S ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right S hS10
    have h_m2 : t2 ≤ 15 * S ^ 2 := by
      have := Nat.mul_le_mul (show x.length + 1 ≤ S by dsimp only [S]; omega)
        (show 2 * x.length + 2 * (u.length + 2 + 0) + 2 * (0 + x.length * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 14 * S by
          dsimp only [S]; omega)
      have hr : S * (14 * S) = 14 * S ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      omega
    have h_m4 : t4 ≤ 25 * S ^ 2 := by
      have := Nat.mul_le_mul (show x.length + 1 ≤ S by dsimp only [S]; omega)
        (show 2 * x.length + 2 * (u.length + 2 + 0) +
            2 * (x.length + 1 + x.length * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 20 * S by
          dsimp only [S]; omega)
      have hr : S * (20 * S) = 20 * S ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      omega
    have h_m5 : t5 ≤ 30 * S ^ 2 := by
      have := Nat.mul_le_mul (show u.length + 1 ≤ S by dsimp only [S]; omega)
        (show 2 * u.length + 2 * 0 + 2 * (x.length + 1 + x.length + u.length * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 20 * S by
          dsimp only [S]; omega)
      have hr : S * (20 * S) = 20 * S ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
      omega
    have h_t1 : t1 ≤ 10 * S := by dsimp only [S]; omega
    have h_t3 : t3 ≤ 10 * S := by dsimp only [S]; omega
    omega
  exact ⟨_, M6, by omega, e1_6⟩

private theorem pairBuildLoopBodyPrep2_exec {p : BinaryMachine.Program} (cD kD eD : Nat)
    {base : Nat} {exits : Fin 1 → Nat}
    (h : BinaryBlock.Installed (pairBuildLoopBodyPrep2 eD) p base exits)
    (x u : BWord) (M : Nat) :
    let z := pairProof x u
    let t_sim := cD * (z.length + 1) ^ kD
    let s_sim := t_sim + eD
    let u_t := List.replicate t_sim true
    let u_s := List.replicate s_sim true
    let u_e := List.replicate eD true
    let Y := (cD + eD + 10) * (z.length + 10) ^ (kD + 1)
    ∃ tp Mp, tp ≤ 300 * Y ^ 2 ∧
      Executes (BinaryMachine.step p)
        (base, [], none, encodeFields [x, u, z, u_t] ++ blanks M)
        tp
        (exits 0, [], none, encodeFields [x, u, z, u_t, u_s, u_e, u_t, z] ++ blanks Mp) := by
  dsimp only
  set z := pairProof x u
  set t_sim := cD * (z.length + 1) ^ kD
  set s_sim := t_sim + eD
  set u_t := List.replicate t_sim true
  set u_s := List.replicate s_sim true
  set u_e := List.replicate eD true
  set S := z.length + 10
  set CE := cD + eD + 10
  set Y := CE * S ^ (kD + 1)
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hx_z : x.length ≤ z.length := by simp [z, pairProof_length]; omega
  have hu_z : u.length ≤ z.length := by simp [z, pairProof_length]; omega
  unfold pairBuildLoopBodyPrep2 at h
  have j7 := h.seq_left (Or.inl Nat.zero_lt_one)
  have j8 := h.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j9 := h.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j10 := h.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j11 := h.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j12 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j13 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j14 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inl Nat.zero_lt_one)
  have j15 := h.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  obtain ⟨t7, M7, ht7, e7⟩ := pushFieldIrred_exec [x, u, z, u_t] rfl j7 [] M
  obtain ⟨t8, M8, ht8, e8⟩ := mapScanIrred_exec [x, u, z] [] (fun _ => [true]) u_t [] rfl rfl j8 [] M7
  have hut_fl : u_t.flatMap (fun _ => [true]) = u_t := by
    dsimp only [u_t]
    clear * -
    induction t_sim with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]
  simp only [List.nil_append, hut_fl] at e8
  obtain ⟨t9, M9, ht9, e9⟩ := appendConstIrred_exec [x, u, z, u_t] u_t u_e rfl j9 [] M8
  have hus_eq : u_t ++ u_e = u_s := List.replicate_append_replicate
  rw [hus_eq] at e9
  obtain ⟨t10, M10, ht10, e10⟩ := pushFieldIrred_exec [x, u, z, u_t, u_s] rfl j10 [] M9
  obtain ⟨t11, M11, ht11, e11⟩ := appendConstIrred_exec [x, u, z, u_t, u_s] [] u_e rfl j11 [] M10
  simp only [List.nil_append] at e11
  obtain ⟨t12, M12, ht12, e12⟩ := pushFieldIrred_exec [x, u, z, u_t, u_s, u_e] rfl j12 [] M11
  obtain ⟨t13, M13, ht13, e13⟩ := mapScanIrred_exec [x, u, z] [u_s, u_e] (fun _ => [true]) u_t [] rfl rfl j13 [] M12
  simp only [List.nil_append, hut_fl] at e13
  obtain ⟨t14, M14, ht14, e14⟩ := pushFieldIrred_exec [x, u, z, u_t, u_s, u_e, u_t] rfl j14 [] M13
  obtain ⟨t15, M15, ht15, e15⟩ := mapScanIrred_exec [x, u] [u_t, u_s, u_e, u_t] (fun b => [b]) z [] rfl rfl j15 [] M14
  simp only [List.nil_append, flatMap_singleton_id] at e15
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (mapScanIrred_len_pos 3 0 _)] at e7
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (appendConstIrred_len_pos 4 _)] at e8
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (pushFieldIrred_len_pos 5)] at e9
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (appendConstIrred_len_pos 5 _)] at e10
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (pushFieldIrred_len_pos 6)] at e11
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (mapScanIrred_len_pos 3 2 _)] at e12
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (pushFieldIrred_len_pos 7)] at e13
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_of_pos (mapScanIrred_len_pos 2 4 _)] at e14
  simp only [List.cons_append, List.nil_append] at e7 e8 e9 e10 e11 e12 e13 e14
  have e7_15 := execComp e7 (execComp e8 (execComp e9 (execComp e10
    (execComp e11 (execComp e12 (execComp e13 (execComp e14 e15)))))))
  have ht_Y : t_sim ≤ Y := by
    have hp := Nat.pow_le_pow_right hS1 (Nat.le_succ kD)
    have hpz := Nat.pow_le_pow_left (show z.length + 1 ≤ S by dsimp only [S]; omega) kD
    exact Nat.le_trans (Nat.mul_le_mul_left cD (Nat.le_trans hpz hp))
      (Nat.mul_le_mul_right _ (by dsimp only [CE]; omega))
  have he_Y : eD ≤ Y := by
    have h1 : 1 ≤ S ^ (kD + 1) := Nat.one_le_pow (kD + 1) S hS1
    calc eD ≤ CE * 1 := by dsimp only [CE]; omega
      _ ≤ CE * S ^ (kD + 1) := Nat.mul_le_mul_left CE h1
  have hS_Y : S ≤ Y := by
    have hk1 : S ≤ S ^ (kD + 1) := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ (kD + 1) := Nat.pow_le_pow_right hS1 (by omega)
    calc S = 1 * S := (Nat.one_mul S).symm
      _ ≤ CE * S ^ (kD + 1) := Nat.mul_le_mul (by dsimp only [CE]; omega) hk1
  have h10_Y : 10 ≤ Y := Nat.le_trans hS10 hS_Y
  have h10_Y2 : 10 * Y ≤ Y ^ 2 := by
    rw [Nat.pow_two]; exact Nat.mul_le_mul_right Y h10_Y
  simp only [fieldsCost, u_t, u_s, u_e, s_sim, List.length_replicate, List.length_nil,
    List.length_singleton, max_self] at ht7 ht8 ht9 ht10 ht11 ht12 ht13 ht14 ht15
  have h1_Y2 : 100 ≤ Y ^ 2 := by
    have := Nat.pow_le_pow_left h10_Y 2
    omega
  have hS_Y' : z.length ≤ Y := by
    have : z.length ≤ S := by dsimp only [S]; omega
    exact Nat.le_trans this hS_Y
  have h_m8 : t8 ≤ 30 * Y ^ 2 := by
    have := Nat.mul_le_mul (show t_sim + 1 ≤ 2 * Y by omega)
      (show 2 * t_sim + 2 * 0 + 2 * (0 + t_sim * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 14 * Y by omega)
    have hr : (2 * Y) * (14 * Y) = 28 * Y ^ 2 := by
      rw [Nat.mul_assoc, Nat.mul_left_comm Y 14 Y, ← Nat.mul_assoc, Nat.pow_two]
    omega
  have h_m13 : t13 ≤ 40 * Y ^ 2 := by
    have := Nat.mul_le_mul (show t_sim + 1 ≤ 2 * Y by omega)
      (show 2 * t_sim + 2 * (t_sim + eD + 2 + (eD + 2 + 0)) +
          2 * (0 + t_sim * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 18 * Y by omega)
    have hr : (2 * Y) * (18 * Y) = 36 * Y ^ 2 := by
      rw [Nat.mul_assoc, Nat.mul_left_comm Y 18 Y, ← Nat.mul_assoc, Nat.pow_two]
    omega
  have h_m15 : t15 ≤ 40 * Y ^ 2 := by
    have := Nat.mul_le_mul (show z.length + 1 ≤ Y by omega)
      (show 2 * z.length + 2 * (t_sim + 2 + (t_sim + eD + 2 + (eD + 2 + (t_sim + 2 + 0)))) +
          2 * (0 + z.length * (1 + 1)) + 3 * (1 + 1) + 16 ≤ 30 * Y by omega)
    have hr : Y * (30 * Y) = 30 * Y ^ 2 := by rw [Nat.pow_two, Nat.mul_left_comm]
    omega
  exact ⟨_, M15, by omega, e7_15⟩

private theorem pairBuildLoopBody_exec {p : BinaryMachine.Program} (cD kD eD : Nat)
    {base : Nat} {exits : Fin 2 → Nat}
    (h : BinaryBlock.Installed (pairBuildLoopBody cD kD eD) p base exits)
    (x u : BWord) (M : Nat) :
    let z := pairProof x u
    let t_sim := cD * (z.length + 1) ^ kD
    let ans := decide (BinaryMachine.evalCode eD z t_sim = some true)
    let S := z.length + 10
    ∃ tf M', tf ≤ pairLoopIterCost cD kD eD * S ^ (10 * kD + 14) ∧
      Executes (BinaryMachine.step p)
        (base, [], none, encodeFields [x, u] ++ blanks M)
        tf
        (exits (if ans then 0 else 1), [], none,
          encodeFields [x, if ans then u else u ++ [true]] ++ blanks M') := by
  dsimp only
  set z := pairProof x u
  set t_sim := cD * (z.length + 1) ^ kD
  set s_sim := t_sim + eD
  set u_t := List.replicate t_sim true
  set u_s := List.replicate s_sim true
  set u_e := List.replicate eD true
  set ans := decide (BinaryMachine.evalCode eD z t_sim = some true)
  set S := z.length + 10
  set K_d := 10 * kD + 14
  have hS10 : 10 ≤ S := by dsimp only [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hS_pow (m_e : Nat) (hm : m_e ≤ K_d) : S ^ m_e ≤ S ^ K_d := Nat.pow_le_pow_right hS1 hm
  have hx_z : x.length ≤ z.length := by simp [z, pairProof_length]; omega
  have hu_z : u.length ≤ z.length := by simp [z, pairProof_length]; omega
  unfold pairBuildLoopBody at h
  have jPrep1 := h.seq_left (Or.inl Nat.zero_lt_two)
  have jPrep2 := h.seq_right.seq_left (Or.inl Nat.zero_lt_two)
  obtain ⟨jSim, jEx0, jEx1⟩ := h.seq_right.seq_right.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  obtain ⟨tp1, Mp1, htp1, ep1⟩ := pairBuildLoopBodyPrep1_exec cD kD eD jPrep1 x u M
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq,
    BinaryBlock.entry_of_pos (pairBuildLoopBodyPrep2_len_pos eD)] at ep1
  obtain ⟨tp2, Mp2, htp2, ep2⟩ := pairBuildLoopBodyPrep2_exec cD kD eD jPrep2 x u Mp1
  rw [BinaryBlock.exits1_app,
    BinaryBlock.entry_of_pos (by simp [BinaryBlock.Block.seq2, acrossFields2_irred_len_pos])] at ep2
  obtain ⟨t16, R16, ht16, ⟨M16, hR16⟩, e16⟩ := acrossFields2_irred_exec [x, u, z, u_t] jSim
    (L := []) (R := encodeFields [u_s, u_e, u_t, z] ++ blanks Mp2)
    (P := fun R16 => ∃ M16, R16 = encodeFields [u_s, u_e, u_t, z] ++ blanks M16)
    (Bnd := 10 ^ 12 * (fieldsCost [u_s, u_e, u_t, z] + s_sim + 20) ^ 10)
    (ei := if ans then 1 else 0)
    (fun hiSim => by
      obtain ⟨ts, Ms, hts, hexs⟩ := simCallBlock_exec s_sim eD t_sim [] [] [] z
        (by dsimp only [s_sim]; omega) (by dsimp only [s_sim]; omega) hiSim _ Mp2
      exact ⟨ts, _, hts, ⟨Ms, rfl⟩, hexs⟩)
  have he16_in : encodeFields [x, u, z, u_t] ++ (encodeFields [u_s, u_e, u_t, z] ++ blanks Mp2) =
      encodeFields [x, u, z, u_t, u_s, u_e, u_t, z] ++ blanks Mp2 := by
    rw [← List.append_assoc, ← encodeFields_append]; rfl
  have he16_out : encodeFields [x, u, z, u_t] ++ R16 =
      encodeFields [x, u, z, u_t, u_s, u_e, u_t, z] ++ blanks M16 := by
    rw [hR16, ← List.append_assoc, ← encodeFields_append]; rfl
  rw [he16_in, he16_out] at e16
  have e_pre := execComp ep1 (execComp ep2 e16)
  set CE := cD + eD + 10
  set Y := CE * S ^ (kD + 1)
  set Z := CE ^ 10 * S ^ K_d
  set Wz := 20 ^ K_d * Z
  have hS_Y : S ≤ Y := by
    have hk1 : S ≤ S ^ (kD + 1) := by
      calc S = S ^ 1 := (Nat.pow_one S).symm
        _ ≤ S ^ (kD + 1) := Nat.pow_le_pow_right hS1 (by omega)
    calc S = 1 * S := (Nat.one_mul S).symm
      _ ≤ CE * S ^ (kD + 1) := Nat.mul_le_mul (by dsimp only [CE]; omega) hk1
  have h1_Y : 1 ≤ Y := Nat.le_trans hS1 hS_Y
  have hY2_Z : Y ^ 2 ≤ Z := by
    have hpow : Y ^ 2 = CE ^ 2 * S ^ (2 * kD + 2) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, show (kD + 1) * 2 = 2 * kD + 2 by omega]
    rw [hpow]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by dsimp only [CE]; omega) (by decide))
      (hS_pow (2 * kD + 2) (by dsimp only [K_d]; omega))
  have hY_Z : Y ≤ Z := by
    calc Y = Y ^ 1 := (Nat.pow_one Y).symm
      _ ≤ Y ^ 2 := Nat.pow_le_pow_right h1_Y (by decide)
      _ ≤ Z := hY2_Z
  have hS2_Z : S ^ 2 ≤ Z := Nat.le_trans (Nat.pow_le_pow_left hS_Y 2) hY2_Z
  have h1_20 : 1 ≤ 20 ^ K_d := Nat.one_le_pow K_d 20 (by decide)
  have hZ_Wz : Z ≤ Wz := by
    calc Z = 1 * Z := (Nat.one_mul Z).symm
      _ ≤ 20 ^ K_d * Z := Nat.mul_le_mul_right Z h1_20
  have hY_Wz : Y ≤ Wz := Nat.le_trans hY_Z hZ_Wz
  have ht_Y : t_sim ≤ Y := by
    have hp := Nat.pow_le_pow_right hS1 (Nat.le_succ kD)
    have hpz := Nat.pow_le_pow_left (show z.length + 1 ≤ S by dsimp only [S]; omega) kD
    exact Nat.le_trans (Nat.mul_le_mul_left cD (Nat.le_trans hpz hp))
      (Nat.mul_le_mul_right _ (by dsimp only [CE]; omega))
  have he_Y : eD ≤ Y := by
    have h1 : 1 ≤ S ^ (kD + 1) := Nat.one_le_pow (kD + 1) S hS1
    calc eD ≤ CE * 1 := by dsimp only [CE]; omega
      _ ≤ CE * S ^ (kD + 1) := Nat.mul_le_mul_left CE h1
  have hsim_10 : t16 ≤ 10 ^ 12 * Wz + 20 * Z := by
    simp only [fieldsCost, u_t, u_s, u_e, s_sim, List.length_replicate] at ht16
    have hin : ((t_sim + eD + 2 + (eD + 2 + (t_sim + 2 + (z.length + 2 + 0)))) + (t_sim + eD) + 20) ≤ 20 * Y := by
      dsimp only [S] at hS_Y; omega
    have hp := Nat.pow_le_pow_left hin 10
    have hY10 : (20 * Y) ^ 10 = 20 ^ 10 * (CE ^ 10 * S ^ (10 * kD + 10)) := by
      rw [Nat.mul_pow, show Y = CE * S ^ (kD + 1) from rfl, Nat.mul_pow, ← Nat.pow_mul,
        show (kD + 1) * 10 = 10 * kD + 10 by omega]
    rw [hY10] at hp
    have hp_Wz : 20 ^ 10 * (CE ^ 10 * S ^ (10 * kD + 10)) ≤ Wz :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by dsimp only [K_d]; omega))
        (Nat.mul_le_mul_left _ (hS_pow (10 * kD + 10) (by dsimp only [K_d]; omega)))
    have hfc_lin : 2 * (x.length + 2 + (u.length + 2 + (z.length + 2 + (t_sim + 2 + 0)))) + 1 ≤ 20 * Z := by
      have h1 : 2 * (x.length + 2 + (u.length + 2 + (z.length + 2 + (t_sim + 2 + 0)))) + 1 ≤ 20 * Y := by
        dsimp only [S] at hS_Y; omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_left 20 hY_Z)
    have hm := Nat.mul_le_mul_left (10 ^ 12) (Nat.le_trans hp hp_Wz)
    omega
  have hwipe_step : ∀ {bW : Nat} {eW : Fin 2 → Nat} (dst : Fin 2),
      BinaryBlock.Installed ((wipeFieldsIrred 2 6).seq (passJump dst)) p bW eW →
      ∃ tw Mw, tw ≤ 30 * Y ∧
        Executes (BinaryMachine.step p)
          (bW, [], none, encodeFields [x, u, z, u_t, u_s, u_e, u_t, z] ++ blanks M16)
          tw (eW dst, [], none, encodeFields [x, u] ++ blanks Mw) := by
    intro bW eW dst hiW
    have hsp : [x, u] ++ [z, u_t, u_s, u_e, u_t, z] = [x, u, z, u_t, u_s, u_e, u_t, z] := rfl
    obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec [x, u] [z, u_t, u_s, u_e, u_t, z] rfl rfl
      (hiW.seq_left (Or.inl (by decide))) [] M16
    rw [hsp] at ew
    rw [BinaryBlock.exits1_app, BinaryBlock.entry_of_pos (passJump_len_pos dst)] at ew
    have ep := passJump_exec hiW.seq_right ([], none, encodeFields [x, u] ++ blanks Mw)
    simp only [fieldsCost, u_t, u_s, u_e, s_sim, List.length_replicate] at htw
    have htw_le : tw + 1 ≤ 30 * Y := by dsimp only [S] at hS_Y; omega
    exact ⟨tw + 1, Mw, htw_le, execComp ew ep⟩
  have hcost_eq : (pushPolyUnaryCost cD kD + 10 ^ 13) * Wz =
      pairLoopIterCost cD kD eD * S ^ K_d := by
    dsimp only [pairLoopIterCost, Wz, Z, CE, K_d]
    simp only [Nat.mul_assoc]
  change tp1 ≤ pushPolyUnaryCost cD kD * Wz + 200 * S ^ 2 at htp1
  change tp2 ≤ 300 * Y ^ 2 at htp2
  by_cases hans : ans = true
  · simp only [hans, ↓reduceIte, BinaryBlock.exits2_one] at e_pre ⊢
    rw [BinaryBlock.entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 2 6) _)] at e_pre
    obtain ⟨tw, Mw, htw, ew⟩ := hwipe_step (0 : Fin 2) jEx1
    have htw_Z : tw ≤ 30 * Z := Nat.le_trans htw (Nat.mul_le_mul_left 30 hY_Z)
    refine ⟨_, Mw, ?_, execComp e_pre ew⟩
    rw [← hcost_eq, Nat.add_mul]
    omega
  · simp only [hans, Bool.false_eq_true, ↓reduceIte, BinaryBlock.exits2_zero] at e_pre ⊢
    rw [BinaryBlock.entry_of_pos (Nat.add_pos_left (wipeFieldsIrred_len_pos 2 6) _)] at e_pre
    have jw := jEx0.seq_left (Or.inl (by decide))
    have ja := jEx0.seq_right.seq_left (Or.inl (by decide))
    have jp := jEx0.seq_right.seq_right
    obtain ⟨tw, Mw, htw, ew⟩ := wipeFieldsIrred_exec [x, u] [z, u_t, u_s, u_e, u_t, z] rfl rfl jw [] M16
    have hsp : [x, u] ++ [z, u_t, u_s, u_e, u_t, z] = [x, u, z, u_t, u_s, u_e, u_t, z] := rfl
    rw [hsp] at ew
    rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq,
      BinaryBlock.entry_of_pos (appendConstIrred_len_pos 1 [true])] at ew
    obtain ⟨ta, Ma, hta, ea⟩ := appendConstIrred_exec [x] u [true] rfl ja [] Mw
    rw [BinaryBlock.exits1_app, BinaryBlock.entry_of_pos (passJump_len_pos (1 : Fin 2))] at ea
    have ep := passJump_exec jp ([], none, encodeFields [x, u ++ [true]] ++ blanks Ma)
    simp only [fieldsCost, u_t, u_s, u_e, s_sim, List.length_replicate,
      List.length_singleton] at htw hta
    refine ⟨_, Ma, ?_, execComp e_pre (execComp ew (execComp ea ep))⟩
    have htw_Z : tw + ta + 1 ≤ 50 * Z := by
      have : tw + ta + 1 ≤ 50 * Y := by dsimp only [S] at hS_Y; omega
      exact Nat.le_trans this (Nat.mul_le_mul_left 50 hY_Z)
    rw [← hcost_eq, Nat.add_mul]
    omega

private theorem pairSearchLoop_exec {D : BWord → Bool} {cD kD eD : Nat}
    (hD_eval_eq : ∀ z, BinaryMachine.evalCode eD z (cD * (z.length + 1) ^ kD) = some (D z))
    {base : Nat} {exits : Fin 1 → Nat}
    (hInst : BinaryBlock.Installed (BinaryBlock.Block.loop (pairBuildLoopBody cD kD eD))
      (pairSearchTransducer cD kD eD) base exits)
    (x : BWord) (m bound : Nat) (M : Nat)
    (hDb : D (pairProof x (List.replicate bound true)) = true) (hle : m ≤ bound) :
    let K_step := 10 * kD + 14
    let C_iter := pairLoopIterCost cD kD eD + 1
    ∃ (u_out : BWord) (t_loop M' : Nat),
      u_out.length ≤ bound ∧
      D (pairProof x (List.replicate u_out.length true)) = true ∧
      t_loop ≤ (bound - m + 1) * C_iter * (2 * (x.length + bound + 10)) ^ K_step ∧
      Executes (BinaryMachine.step (pairSearchTransducer cD kD eD))
        (base, [], none, encodeFields [x, List.replicate m true] ++ blanks M)
        t_loop (exits 0, [], none, encodeFields [x, u_out] ++ blanks M') := by
  dsimp only
  set K_step := 10 * kD + 14
  set C_iter := pairLoopIterCost cD kD eD + 1
  induction hk_ind : bound - m generalizing m M with
  | zero =>
      have hmeq : m = bound := by omega
      subst hmeq
      have hbody := pairBuildLoopBody_exec cD kD eD (hInst.loop (pairBuildLoopBody_len_pos cD kD eD))
        x (List.replicate m true) M
      have hans : decide (BinaryMachine.evalCode eD (pairProof x (List.replicate m true))
          (cD * ((pairProof x (List.replicate m true)).length + 1) ^ kD) = some true) = true := by
        rw [hD_eval_eq, hDb]; decide
      change ∃ tf M', tf ≤ pairLoopIterCost cD kD eD *
          ((pairProof x (List.replicate m true)).length + 10) ^ (10 * kD + 14) ∧
        Executes (BinaryMachine.step (pairSearchTransducer cD kD eD))
          (base, [], none, encodeFields [x, List.replicate m true] ++ blanks M)
          tf (BinaryBlock.exits2 (exits 0) base (if decide (BinaryMachine.evalCode eD
            (pairProof x (List.replicate m true))
            (cD * ((pairProof x (List.replicate m true)).length + 1) ^ kD) = some true) then 0 else 1),
            [], none, encodeFields [x, if decide (BinaryMachine.evalCode eD (pairProof x (List.replicate m true))
              (cD * ((pairProof x (List.replicate m true)).length + 1) ^ kD) = some true) then
                List.replicate m true else List.replicate m true ++ [true]] ++ blanks M') at hbody
      rw [hans] at hbody
      obtain ⟨tf, M', htf, hex⟩ := hbody
      simp only [↓reduceIte, BinaryBlock.exits2_zero] at hex
      have hS : (pairProof x (List.replicate m true)).length + 10 ≤ 2 * (x.length + m + 10) := by
        simp only [pairProof_length, List.length_replicate]; omega
      have hpow := Nat.pow_le_pow_left hS K_step
      refine ⟨List.replicate m true, tf, M', by simp, by simpa using hDb, ?_, hex⟩
      have hc : pairLoopIterCost cD kD eD ≤ C_iter := by dsimp only [C_iter]; omega
      have h1 : 1 * C_iter = C_iter := Nat.one_mul _
      rw [h1]
      exact Nat.le_trans htf (Nat.mul_le_mul hc hpow)
  | succ d ih =>
      have hbody := pairBuildLoopBody_exec cD kD eD (hInst.loop (pairBuildLoopBody_len_pos cD kD eD))
        x (List.replicate m true) M
      set ans := decide (BinaryMachine.evalCode eD (pairProof x (List.replicate m true))
        (cD * ((pairProof x (List.replicate m true)).length + 1) ^ kD) = some true)
      have hS : (pairProof x (List.replicate m true)).length + 10 ≤ 2 * (x.length + bound + 10) := by
        simp only [pairProof_length, List.length_replicate]; omega
      have hpow := Nat.pow_le_pow_left hS K_step
      obtain ⟨tf, M', htf, hex⟩ := hbody
      change Executes (BinaryMachine.step (pairSearchTransducer cD kD eD))
        (base, [], none, encodeFields [x, List.replicate m true] ++ blanks M)
        tf (BinaryBlock.exits2 (exits 0) base (if ans then 0 else 1), [], none,
          encodeFields [x, if ans then List.replicate m true else List.replicate m true ++ [true]] ++ blanks M') at hex
      have htf_b : tf ≤ C_iter * (2 * (x.length + bound + 10)) ^ K_step := by
        have hc : pairLoopIterCost cD kD eD ≤ C_iter := by dsimp only [C_iter]; omega
        exact Nat.le_trans htf (Nat.mul_le_mul hc hpow)
      by_cases hans : ans = true
      · simp only [hans, ↓reduceIte, BinaryBlock.exits2_zero] at hex
        have hDm : D (pairProof x (List.replicate m true)) = true := by
          have hans' := hans
          dsimp only [ans] at hans'
          rw [hD_eval_eq] at hans'
          simpa using hans'
        refine ⟨List.replicate m true, tf, M', by simp; omega, by simpa using hDm, ?_, hex⟩
        have h1 : 1 ≤ d + 2 := by omega
        calc tf ≤ 1 * (C_iter * (2 * (x.length + bound + 10)) ^ K_step) := by simpa using htf_b
          _ ≤ (d + 2) * (C_iter * (2 * (x.length + bound + 10)) ^ K_step) :=
              Nat.mul_le_mul_right _ h1
          _ = (d + 2) * C_iter * (2 * (x.length + bound + 10)) ^ K_step := (Nat.mul_assoc _ _ _).symm
      · simp only [hans, Bool.false_eq_true, ↓reduceIte, BinaryBlock.exits2_one] at hex
        have hrep : List.replicate m true ++ [true] = List.replicate (m + 1) true :=
          (List.replicate_succ').symm
        rw [hrep] at hex
        obtain ⟨u_out, t_rest, M'', hu_le, hDu, ht_rest, hex_rest⟩ :=
          ih (m + 1) M' (by omega) (by omega)
        refine ⟨u_out, tf + t_rest, M'', hu_le, hDu, ?_, execComp hex hex_rest⟩
        rw [show (d + 1 + 1) * C_iter * (2 * (x.length + bound + 10)) ^ K_step =
            C_iter * (2 * (x.length + bound + 10)) ^ K_step +
              (d + 1) * C_iter * (2 * (x.length + bound + 10)) ^ K_step by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega]
        omega

private theorem pairSearchTransducer_bound (C_iter K_step xlen bound t1 t2 t3 ulen : Nat)
    (ht1 : t1 ≤ 2 * (xlen + 2 + 0) + 2)
    (ht2 : t2 ≤ (bound + 1) * C_iter * (2 * (xlen + bound + 10)) ^ K_step)
    (ht3 : t3 ≤ (xlen + 2) * (8 * xlen + 6 * ulen + 24))
    (hulen : ulen ≤ bound) :
    let C_tot := (C_iter + 100) * 20 ^ (K_step + 4)
    let K_tot := K_step + 4
    1 + t1 + t2 + t3 + 1 ≤ C_tot * (xlen + bound + 1) ^ K_tot := by
  dsimp only
  set C_tot := (C_iter + 100) * 20 ^ (K_step + 4)
  set K_tot := K_step + 4
  set N := xlen + bound + 1
  have hN1 : 1 ≤ N := Nat.succ_pos _
  have hS_bd : 2 * (xlen + bound + 10) ≤ 20 * N := by dsimp only [N]; omega
  have hpow : (2 * (xlen + bound + 10)) ^ K_step ≤ 20 ^ K_step * N ^ K_step := by
    rw [← Nat.mul_pow]
    exact Nat.pow_le_pow_left hS_bd K_step
  have hN1_pow : N ≤ N ^ K_tot := by
    calc N = N ^ 1 := (Nat.pow_one N).symm
      _ ≤ N ^ K_tot := Nat.pow_le_pow_right hN1 (by dsimp only [K_tot]; omega)
  have hN2_pow : N ^ 2 ≤ N ^ K_tot := Nat.pow_le_pow_right hN1 (by dsimp only [K_tot]; omega)
  have h20_pow : 20 ^ K_step ≤ 20 ^ K_tot := Nat.pow_le_pow_right (by decide) (by dsimp only [K_tot]; omega)
  have ht1_b : 1 + t1 + 1 ≤ 10 * N := by dsimp only [N]; omega
  have ht2_b : t2 ≤ C_iter * 20 ^ K_tot * N ^ K_tot := by
    have hsub : bound + 1 ≤ N := by dsimp only [N]; omega
    have hp1 : (bound + 1) * C_iter * (2 * (xlen + bound + 10)) ^ K_step ≤
        N * (C_iter * (20 ^ K_step * N ^ K_step)) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul hsub (Nat.mul_le_mul_left C_iter hpow)
    have hre : N * (C_iter * (20 ^ K_step * N ^ K_step)) =
        C_iter * (20 ^ K_step * N ^ (K_step + 1)) := by
      rw [Nat.pow_succ, Nat.mul_left_comm N C_iter _, Nat.mul_left_comm N (20 ^ K_step) _,
        Nat.mul_comm N (N ^ K_step)]
    have hK1 : N ^ (K_step + 1) ≤ N ^ K_tot := Nat.pow_le_pow_right hN1 (by dsimp only [K_tot]; omega)
    have hmul := Nat.mul_le_mul h20_pow hK1
    exact le_trans ht2 (le_trans hp1 (by
      rw [hre]
      exact le_trans (Nat.mul_le_mul_left C_iter hmul) (le_of_eq (Nat.mul_assoc _ _ _).symm)))
  have ht3_b : t3 ≤ 50 * N ^ K_tot := by
    have hm := Nat.mul_le_mul (show xlen + 2 ≤ 2 * N by dsimp only [N]; omega)
      (show 8 * xlen + 6 * ulen + 24 ≤ 24 * N by dsimp only [N]; omega)
    have hr : 2 * N * (24 * N) = 48 * N ^ 2 := by
      rw [Nat.pow_two, Nat.mul_assoc, Nat.mul_left_comm N 24 N, ← Nat.mul_assoc]
    have h3s : t3 ≤ 48 * N ^ 2 := by omega
    exact le_trans h3s (Nat.mul_le_mul (by omega) hN2_pow)
  dsimp only [C_tot, K_tot] at *
  have h1_20t : 1 ≤ 20 ^ (K_step + 4) := Nat.one_le_pow (K_step + 4) 20 (by decide)
  rw [Nat.add_mul, Nat.add_mul]
  have h10_b : 10 * N ≤ 10 * (20 ^ (K_step + 4) * N ^ (K_step + 4)) :=
    Nat.mul_le_mul_left 10 (le_trans hN1_pow (Nat.le_mul_of_pos_left _ h1_20t))
  have h50_b : 50 * N ^ (K_step + 4) ≤ 50 * (20 ^ (K_step + 4) * N ^ (K_step + 4)) :=
    Nat.mul_le_mul_left 50 (Nat.le_mul_of_pos_left _ h1_20t)
  have hmul_assoc : C_iter * 20 ^ (K_step + 4) * N ^ (K_step + 4) =
      C_iter * (20 ^ (K_step + 4) * N ^ (K_step + 4)) := Nat.mul_assoc _ _ _
  have h10_assoc : 10 * 20 ^ (K_step + 4) * N ^ (K_step + 4) =
      10 * (20 ^ (K_step + 4) * N ^ (K_step + 4)) := Nat.mul_assoc _ _ _
  have h100_assoc : 100 * 20 ^ (K_step + 4) * N ^ (K_step + 4) =
      100 * (20 ^ (K_step + 4) * N ^ (K_step + 4)) := Nat.mul_assoc _ _ _
  omega

private theorem pairSearchTransducer_exec {D : BWord → Bool} {cD kD eD : Nat}
    (hD_eval_eq : ∀ z, BinaryMachine.evalCode eD z (cD * (z.length + 1) ^ kD) = some (D z))
    (x : BWord) (bound : Nat)
    (hDb : D (pairProof x (List.replicate bound true)) = true) :
    let K_step := 10 * kD + 14
    let C_iter := pairLoopIterCost cD kD eD + 1
    let C_tot := (C_iter + 100) * 20 ^ (K_step + 4)
    let K_tot := K_step + 4
    ∃ u_out : BWord,
      u_out.length ≤ bound ∧
      D (pairProof x (List.replicate u_out.length true)) = true ∧
      evalTransducer (pairSearchTransducer cD kD eD) x (C_tot * (x.length + bound + 1) ^ K_tot) = some u_out := by
  dsimp only
  set K_step := 10 * kD + 14
  set C_iter := pairLoopIterCost cD kD eD + 1
  set C_tot := (C_iter + 100) * 20 ^ (K_step + 4)
  set K_tot := K_step + 4
  set progAuto := pairSearchTransducer cD kD eD
  have hinst : BinaryBlock.Installed
      (enterFieldBlock.seq ((pushFieldIrred 1).seq ((BinaryBlock.Block.loop (pairBuildLoopBody cD kD eD)).seq
        (dropFirstField.seq ((BinaryBlock.Block.atom 2).seq haltTransducerBlock)))))
      progAuto 0 Fin.elim0 := BinaryBlock.Installed.toProgram _
  have iEnt := hinst.seq_left (Or.inr (by simp [pushFieldIrred_len_pos]))
  have iPsh := hinst.seq_right.seq_left (Or.inr (by
    rw [BinaryBlock.Block.seq_len]
    exact Nat.add_pos_left (pairBuildLoopBody_len_pos cD kD eD) _))
  have iLp := hinst.seq_right.seq_right.seq_left (Or.inr (by
    rw [BinaryBlock.Block.seq_len]
    exact Nat.add_pos_left (by simp [dropFirstField, shiftAcrossBlank]) _))
  have iDrop := hinst.seq_right.seq_right.seq_right.seq_left (Or.inr (by simp [BinaryBlock.Block.seq_len]))
  have iAt := hinst.seq_right.seq_right.seq_right.seq_right.seq_left (Or.inr Nat.zero_lt_one)
  have iHalt := hinst.seq_right.seq_right.seq_right.seq_right.seq_right
  have s0 := enterFieldBlock_exec iEnt x
  obtain ⟨t1, M1, ht1, e1⟩ := pushFieldIrred_exec [x] rfl iPsh [] 0
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq,
    BinaryBlock.entry_of_pos (by simp [BinaryBlock.Block.loop, pairBuildLoopBody_len_pos cD kD eD])] at e1
  have hsp1 : ([x] : List BWord) ++ [[]] = [x, List.replicate 0 true] := rfl
  rw [hsp1] at e1
  obtain ⟨u_out, t2, M2, hu_le, hDu_out, ht2, e2⟩ :=
    pairSearchLoop_exec hD_eval_eq iLp x 0 bound M1 hDb (Nat.zero_le _)
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq,
    BinaryBlock.entry_of_pos (by simp [dropFirstField, shiftAcrossBlank])] at e2
  obtain ⟨t3, M3, ht3, e3⟩ := dropFirstField_exec iDrop x u_out [] M2
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos Nat.zero_lt_one] at e3
  have sAt := BinaryBlock.Block.atom_exec iAt
    (t := ([], none, encodeFields [u_out] ++ blanks M3))
    (t' := BinaryMachine.right ([], none, encodeFields [u_out] ++ blanks M3)) rfl
  rw [BinaryBlock.exits1_app, BinaryBlock.entry_of_pos Nat.zero_lt_one] at sAt
  have htape_out : tapeWord (BinaryMachine.right ([], none, encodeFields [u_out] ++ blanks M3)) = u_out := by
    cases u_out with
    | nil => simp [BinaryMachine.right, encodeFields, blanks, tapeWord, readTapePrefix]
    | cons b bs =>
        simp only [BinaryMachine.right, encodeFields, List.map_cons, List.cons_append, List.head?_cons,
          Option.getD_some, List.tail_cons, tapeWord]
        have htp : ∀ l r, readTapePrefix (l.map some ++ none :: r) = l := by
          intro l r
          induction l with
          | nil => rfl
          | cons _ _ ih => simp [readTapePrefix, ih]
        simpa [List.map_cons, List.cons_append, List.append_assoc] using htp (b :: bs) (blanks M3)
  have hhalt : haltWordOutput progAuto
      ((0 + enterFieldBlock.len + (pushFieldIrred 1).len +
        (BinaryBlock.Block.loop (pairBuildLoopBody cD kD eD)).len + dropFirstField.len +
        (BinaryBlock.Block.atom 2).len),
        BinaryMachine.right ([], none, encodeFields [u_out] ++ blanks M3)) = some u_out := by
    have hrow := Nat.add_zero _ ▸ iHalt.2.2 0 Nat.zero_lt_one
    have hlk : BinaryMachine.lookup progAuto
        (0 + enterFieldBlock.len + (pushFieldIrred 1).len +
          (BinaryBlock.Block.loop (pairBuildLoopBody cD kD eD)).len + dropFirstField.len +
          (BinaryBlock.Block.atom 2).len)
        (BinaryMachine.right ([], none, encodeFields [u_out] ++ blanks M3)).2.1 =
        some ((0 + enterFieldBlock.len + (pushFieldIrred 1).len +
          (BinaryBlock.Block.loop (pairBuildLoopBody cD kD eD)).len + dropFirstField.len +
          (BinaryBlock.Block.atom 2).len), 0) := by
      simp only [BinaryMachine.lookup, hrow, haltTransducerBlock, List.getElem?_cons_zero,
        Option.bind_some, BinaryBlock.constRow_get]
    simp only [haltWordOutput, isHaltConfig, hlk, beq_self_eq_true, ↓reduceIte, htape_out]
  simp only [fieldsCost] at ht1
  simp only [Nat.sub_zero] at ht2
  have ht_all := pairSearchTransducer_bound C_iter K_step x.length bound t1 t2 t3 u_out.length ht1 ht2 ht3 hu_le
  have hrest := execComp e1 (execComp e2 (execComp e3 sAt))
  have hini : (0, (BinaryMachine.initial x).2) = BinaryMachine.initial x := rfl
  have hs0' : Executes (BinaryMachine.step progAuto) (BinaryMachine.initial x) 1
      (0 + enterFieldBlock.len, [], none, List.map some x) := by
    rw [← hini]
    simpa [BinaryBlock.exits1_app, BinaryBlock.entry_seq, BinaryBlock.entry_of_pos (pushFieldIrred_len_pos 1)] using s0
  have hcfg_pad : BinaryMachine.toConfig (0 + enterFieldBlock.len, [], none, encodeFields [x] ++ blanks 0) =
      BinaryMachine.toConfig (0 + enterFieldBlock.len, [], none, List.map some x) := by
    simpa [encodeFields, blanks] using
      BinaryTapeCongruence.padding (0 + enterFieldBlock.len) [] (List.map some x) none 0 1
  have hrest' : Executes (BinaryMachine.step progAuto)
      (0 + enterFieldBlock.len, [], none, encodeFields [x] ++ blanks 0) (t1 + (t2 + (t3 + 1)))
      ((0 + enterFieldBlock.len + (pushFieldIrred 1).len +
        (BinaryBlock.Block.loop (pairBuildLoopBody cD kD eD)).len + dropFirstField.len +
        (BinaryBlock.Block.atom 2).len),
        BinaryMachine.right ([], none, encodeFields [u_out] ++ blanks M3)) := by
    simpa [BinaryBlock.exits1_app, BinaryBlock.entry_seq,
      BinaryBlock.entry_of_pos (pushFieldIrred_len_pos 1)] using hrest
  obtain ⟨final, hex_rest, hcfg_f⟩ := BinaryTapeCongruence.executes progAuto hrest' hcfg_pad
  have hcomp_raw : Executes (BinaryMachine.step progAuto) (BinaryMachine.initial x)
      (1 + (t1 + (t2 + (t3 + 1)))) final :=
    execComp hs0' hex_rest
  dsimp only [C_tot, K_tot] at ht_all ⊢
  exact ⟨u_out, hu_le, hDu_out, (evalTransducer_spec ..).mpr
    ⟨_, by omega, final, hcomp_raw, (haltWordOutput_of_toConfig_eq progAuto hcfg_f.symm).trans hhalt⟩⟩

/-- Backward Pudlák (2003) direction: if `CanonPair(V)` is distinguishable in `P`, then `V` is
weakly automatable. -/
theorem poly_distinguisher_sat_ref_implies_weaklyAutomatable {V : CookReckhowVerifier}
    (h : PolyDistinguishesCanonPair V) : WeaklyAutomatable V := by
  obtain ⟨D, ⟨pD, cD, kD, hpD⟩, hD_sat, hD_ref⟩ := h
  set eD := Encodable.encode pD
  have hQ_core : CorePolyTimeFn (fun z => [
      match unpackPairProof z with
      | none => false
      | some (x, pf) =>
          (match unpackPairProof pf with
            | none => false
            | some (_, π) =>
                decide (BinaryMachine.evaluate V.prog (pairProof x π)
                  (V.c * ((pairProof x π).length + 1) ^ V.k) = some true)) ||
            D (pairProof x (List.replicate pf.length true))]) := by
    have hx := core_unpackPair_fst core_id
    have hpf := core_unpackPair_snd core_id
    have hok := core_unpackPair_ok core_id
    have hpi := core_unpackPair_snd hpf
    have hokPf := core_unpackPair_ok hpf
    have hV := core_runTotalBMProgBool V.total (core_pairProof_of hx hpi)
    have hV_chk := core_ite hokPf hV (core_const [false])
    have hu := core_unaryLenMul hpf (core_const [true])
    have hD := core_runTotalBMProgBool (fun w => ⟨D w, hpD w⟩) (core_pairProof_of hx hu)
    have hor := core_ite hV_chk (core_const [true]) hD
    refine (core_ite hok hor (core_const [false])).of_eq fun z => ?_
    rcases hup : unpackPairProof z with _ | ⟨x, pf⟩
    · simp
    · dsimp only
      have hD_eq : decide (BinaryMachine.evaluate pD (pairProof x (List.replicate pf.length true))
          (cD * (2 * x.length + pf.length + 1 + 1) ^ kD) = some true) =
          D (pairProof x (List.replicate pf.length true)) := by
        have hlen : (pairProof x (List.replicate pf.length true)).length =
            2 * x.length + pf.length + 1 := by
          simp [pairProof_length]
        rw [← hlen, hpD]
        cases D (pairProof x (List.replicate pf.length true)) <;> rfl
      rcases hup2 : unpackPairProof pf with _ | ⟨a, π⟩
      · dsimp only
        simp [hD_eq]
      · dsimp only
        rcases V.total (pairProof x π) with ⟨b, hb⟩
        rw [pairProof_length] at hb
        cases b <;> simp [hD_eq, hb]
  obtain ⟨pQ, cQ, kQ, hpQ⟩ := corePolyTimeFn_bool_to_inP hQ_core
  let Q : CookReckhowVerifier :=
    { prog := pQ
      c := cQ
      k := kQ
      total := fun z => ⟨_, hpQ z⟩
      sound := fun x pf hev => by
        rw [hpQ (pairProof x pf)] at hev
        dsimp only at hev
        rw [unpackPairProof_pairProof] at hev
        injection hev with htrue
        rcases Bool.or_eq_true _ _ |>.mp htrue with hleft | hright
        · rcases hup2 : unpackPairProof pf with _ | ⟨_, π⟩
          · simp [hup2] at hleft
          · simp only [hup2, decide_eq_true_eq] at hleft
            exact V.sound x π hleft
        · cases hco : coSatWord x with
          | true => rfl
          | false =>
              have hsat : satWord x = true := by
                unfold coSatWord at hco
                simpa using hco
              have hf := hD_sat x (List.replicate pf.length true) hsat
              rw [hf] at hright
              cases hright
      complete := fun x hx => by
        obtain ⟨π, hπ⟩ := V.complete x hx
        refine ⟨pairProof x π, ?_⟩
        rw [hpQ (pairProof x (pairProof x π))]
        dsimp only
        rw [unpackPairProof_pairProof]
        dsimp only
        rw [unpackPairProof_pairProof]
        simp only [hπ, decide_true, Bool.true_or] }
  have hSim : OptimalProofSystems.pSimulates Q V := by
    refine ⟨id, ⟨passJump (0 : Fin 1), 1, 1, passJump_len_pos 0,
      fun x => by simp,
      fun {p base exits} L M h x => ⟨1, M, by simp, passJump_exec h _⟩⟩, fun x π hacc => ?_⟩
    rw [Q.accepts_eq_true_iff]
    dsimp only [Q]
    rw [hpQ (pairProof x (id (pairProof x π)))]
    dsimp only [id]
    rw [unpackPairProof_pairProof]
    dsimp only
    rw [unpackPairProof_pairProof]
    simp only [(V.accepts_eq_true_iff x π).mp hacc, decide_true, Bool.true_or]
  -- Now construct `Automatable Q` using `pairSearchTransducer cD kD eD`.
  set progAuto := pairSearchTransducer cD kD eD
  have hQ_witness_u : ∀ x π : BWord, Q.accepts x π = true →
      D (pairProof x (List.replicate π.length true)) = true := by
    intro x π hacc
    rw [Q.accepts_eq_true_iff] at hacc
    dsimp only [Q] at hacc
    rw [hpQ (pairProof x π)] at hacc
    dsimp only at hacc
    rw [unpackPairProof_pairProof] at hacc
    injection hacc with hb
    rcases Bool.or_eq_true _ _ |>.mp hb with hleft | hright
    · rcases hup2 : unpackPairProof π with _ | ⟨a, π₀⟩
      · simp [hup2] at hleft
      · simp only [hup2, decide_eq_true_eq] at hleft
        have hlen_le : π₀.length ≤ π.length := by
          simp only [unpackPairProof] at hup2
          rcases hpu : parseUnary π with _ | ⟨n, q⟩
          · simp [hpu] at hup2
          · simp only [hpu, bind, Option.bind_some] at hup2
            split_ifs at hup2 with hle
            have h1 := congrArg List.length (parseUnary_sound hpu)
            simp only [unary_length, List.length_append] at h1
            have h2 := congrArg Prod.snd (Option.some.inj hup2)
            subst h2
            simp only [List.length_drop]
            omega
        exact hD_ref x π₀ (List.replicate π.length true) (by simp; omega)
          ((V.accepts_eq_true_iff x π₀).mpr hleft)
    · exact hright
  have hD_eval_eq : ∀ z, BinaryMachine.evalCode eD z (cD * (z.length + 1) ^ kD) = some (D z) := by
    intro z
    simp [eD, BinaryMachine.evalCode_encode, hpD z]
  let K_step := 10 * kD + 14
  let C_iter := pairLoopIterCost cD kD eD + 1
  let C_tot := (C_iter + 100) * 20 ^ (K_step + 4)
  let K_tot := K_step + 4
  refine ⟨Q, hSim, ⟨pairSearchTransducer cD kD eD, C_tot, K_tot, fun x π hacc => ?_⟩⟩
  obtain ⟨u_out, _, hDu_out, hev⟩ :=
    pairSearchTransducer_exec hD_eval_eq x π.length (hQ_witness_u x π hacc)
  refine ⟨u_out, ?_, hev⟩
  rw [Q.accepts_eq_true_iff]
  dsimp only [Q]
  rw [hpQ (pairProof x u_out)]
  dsimp only
  rw [unpackPairProof_pairProof]
  simp only [hDu_out, Bool.or_true]

/-- **Pudlák (2003) Exact Characterization:**
A `CookReckhowVerifier V` is weakly automatable if and only if its canonical disjoint `NP`-pair
`CanonPair(V) = (SAT*, REF_V)` is polynomial-time distinguishable. -/
theorem weaklyAutomatable_iff_poly_distinguisher_sat_ref (V : CookReckhowVerifier) :
    WeaklyAutomatable V ↔ PolyDistinguishesCanonPair V :=
  ⟨weaklyAutomatable_implies_poly_distinguisher_sat_ref,
   poly_distinguisher_sat_ref_implies_weaklyAutomatable⟩

end Automatability

/-! ## Section 3: Krajíček–Pudlák (1998) Feasible Interpolation from Weak Automatability

Given a split CNF `split : SplitCNF nA nB nZ`, we introduce `nZ` twin variables `w_j` and
encode `z` using constant-length symmetric twin clauses `v_j ∨ ¬w_j` / `¬v_j ∨ w_j` alongside
`v_j ∨ w_j` and `¬v_j ∨ ¬w_j`. This keeps `encodeFormula (splitTwinCNF split z).toFormula` at
a `z`-independent bit length whose bits depend only on `const`, `z j`, or `!z j`.
Compiling the `PolyDistinguishesCanonPair` decider via `SATCertificate.tableauDAG`,
`bDagToInterpCircuit`, and `substMultiCircuit` yields Krajíček–Pudlák feasible interpolation. -/

section FeasibleInterpolation

open BoundedDepthFregeAndInterpolation
open ExtendedFregeTFNPWitnessing
open PigeonholeTreeResolution (Lit Clause CNF)

/-- Lift a `Lit n` into `Fin m` whenever `n ≤ m` via `Fin.castLE`. -/
def liftLit {n m : Nat} (h : n ≤ m) (l : Lit n) : Lit m :=
  ⟨Fin.castLE h l.var, l.sign⟩

/-- Lift a `Clause n` into `Clause m` whenever `n ≤ m`. -/
def liftClause {n m : Nat} (h : n ≤ m) (c : Clause n) : Clause m :=
  c.map (liftLit h)

/-- Lift a `CNF n` into `CNF m` whenever `n ≤ m`. -/
def liftCNF {n m : Nat} (h : n ≤ m) (cnf : CNF n) : CNF m :=
  cnf.map (liftClause h)

/-- Lifting preserves single-clause evaluation when projecting the extended assignment. -/
@[simp] theorem liftClause_eval {n m : Nat} (h : n ≤ m) (c : Clause n)
    (a : FiniteSearch.Assignment m) :
    (liftClause h c).eval a = c.eval (fun v => a (Fin.castLE h v)) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [liftClause, List.map_cons, Clause.eval_cons, liftLit, Lit.eval, ← ih]

/-- Lifting preserves CNF evaluation when projecting the extended assignment. -/
@[simp] theorem liftCNF_eval {n m : Nat} (h : n ≤ m) (cnf : CNF n)
    (a : FiniteSearch.Assignment m) :
    (liftCNF h cnf).eval a = cnf.eval (fun v => a (Fin.castLE h v)) := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      simp only [liftCNF, List.map_cons, CNF.eval, List.all_cons, liftClause_eval]
      exact congrArg (_ && ·) ih

/-- Constant XOR-twin definition clauses forcing `w_j = !v_j` for every shared variable `j < nZ`. -/
def splitTwinXorClauses (nA nB nZ : Nat) : CNF (nA + nB + 2 * nZ) :=
  (List.finRange nZ).flatMap fun j =>
    let vj : Fin (nA + nB + 2 * nZ) := ⟨nA + nB + j.val, by omega⟩
    let wj : Fin (nA + nB + 2 * nZ) := ⟨nA + nB + nZ + j.val, by omega⟩
    [[⟨vj, true⟩, ⟨wj, true⟩], [⟨vj, false⟩, ⟨wj, false⟩]]

/-- Symmetric constant-bit-length pinning clause forcing `v_j = b` given `w_j = !v_j`. -/
def splitTwinPinClause (nA nB nZ : Nat) (j : Fin nZ) (b : Bool) :
    Clause (nA + nB + 2 * nZ) :=
  let vj : Fin (nA + nB + 2 * nZ) := ⟨nA + nB + j.val, by omega⟩
  let wj : Fin (nA + nB + 2 * nZ) := ⟨nA + nB + nZ + j.val, by omega⟩
  if b then [⟨vj, true⟩, ⟨wj, false⟩] else [⟨vj, false⟩, ⟨wj, true⟩]

/-- All pinning clauses fixing `v_j = z j` for `j : Fin nZ`. -/
def splitTwinPinClauses (nA nB nZ : Nat) (z : FiniteSearch.Assignment nZ) :
    CNF (nA + nB + 2 * nZ) :=
  (List.finRange nZ).map fun j => splitTwinPinClause nA nB nZ j (z j)

/-- Symmetric twin-variable `z`-restriction of `split.clausesA` into `CNF (nA + nB + 2 * nZ)`. -/
def splitTwinCNF {nA nB nZ : Nat} (split : SplitCNF nA nB nZ)
    (z : FiniteSearch.Assignment nZ) : CNF (nA + nB + 2 * nZ) :=
  liftCNF (by omega) split.clausesA ++ splitTwinXorClauses nA nB nZ ++ splitTwinPinClauses nA nB nZ z

private theorem splitTwinXorClauses_eval {nA nB nZ : Nat}
    (a : FiniteSearch.Assignment (nA + nB + 2 * nZ)) :
    (splitTwinXorClauses nA nB nZ).eval a = true ↔
      ∀ j : Fin nZ,
        a ⟨nA + nB + nZ + j.val, by omega⟩ = !a ⟨nA + nB + j.val, by omega⟩ := by
  simp only [splitTwinXorClauses, CNF.eval, List.all_eq_true, List.mem_flatMap,
    List.mem_finRange, true_and]
  constructor
  · intro h j
    have h1 := h [⟨⟨nA + nB + j.val, by omega⟩, true⟩, ⟨⟨nA + nB + nZ + j.val, by omega⟩, true⟩]
      ⟨j, by simp⟩
    have h2 := h [⟨⟨nA + nB + j.val, by omega⟩, false⟩, ⟨⟨nA + nB + nZ + j.val, by omega⟩, false⟩]
      ⟨j, by simp⟩
    simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
      Lit.eval, Bool.or_eq_true, beq_iff_eq] at h1 h2
    cases hv : a ⟨nA + nB + j.val, by omega⟩ <;> cases hw : a ⟨nA + nB + nZ + j.val, by omega⟩ <;>
      simp_all
  · intro h c ⟨j, hj⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, h j]
      cases a ⟨nA + nB + j.val, by omega⟩ <;> rfl
    · simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false, Lit.eval, h j]
      cases a ⟨nA + nB + j.val, by omega⟩ <;> rfl

/-- Constructive satisfiability equivalence for `splitTwinCNF`:
`(∃ x, split.evalA x z = true) ↔ ∃ a, (splitTwinCNF split z).eval a = true`. -/
theorem splitTwinCNF_sat_iff {nA nB nZ : Nat} (split : SplitCNF nA nB nZ)
    (z : FiniteSearch.Assignment nZ) :
    (∃ x : FiniteSearch.Assignment nA, split.evalA x z = true) ↔
      ∃ a : FiniteSearch.Assignment (nA + nB + 2 * nZ), (splitTwinCNF split z).eval a = true := by
  constructor
  · rintro ⟨x, hx⟩
    let a : FiniteSearch.Assignment (nA + nB + 2 * nZ) := fun v =>
      if h : v.val < nA + nB + nZ then
        splitAssign x (fun _ => false) z ⟨v.val, h⟩
      else
        !(z ⟨v.val - (nA + nB + nZ), by omega⟩)
    refine ⟨a, ?_⟩
    simp only [splitTwinCNF]
    dsimp only [CNF.eval]
    simp only [List.all_append, Bool.and_eq_true]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← CNF.eval, liftCNF_eval]
      have hfn : (fun v : Fin (nA + nB + nZ) => a (Fin.castLE (by omega) v)) =
          splitAssign x (fun _ => false) z := by
        funext v
        simp only [a, Fin.castLE, v.isLt, ↓reduceDIte]
      rw [hfn]
      exact (split.evalA_eq x (fun _ => false) z).trans hx
    · rw [← CNF.eval, splitTwinXorClauses_eval]
      intro j
      have hv : nA + nB + j.val < nA + nB + nZ := by omega
      have hw : ¬ (nA + nB + nZ + j.val < nA + nB + nZ) := by omega
      have hsub : nA + nB + nZ + j.val - (nA + nB + nZ) = j.val := by omega
      have hz_eq : splitAssign x (fun _ => false) z ⟨nA + nB + j.val, hv⟩ = z j := by
        simp [splitAssign, show ¬(nA + nB + j.val < nA) by omega,
          show ¬(nA + nB + j.val < nA + nB) by omega]
      simp only [a, hv, ↓reduceDIte, hw, hz_eq]
      congr 2
      exact Fin.ext hsub
    · simp only [splitTwinPinClauses, List.all_map, List.all_eq_true, List.mem_finRange]
      intro j
      have hv : nA + nB + j.val < nA + nB + nZ := by omega
      have hw : ¬ (nA + nB + nZ + j.val < nA + nB + nZ) := by omega
      have hsub : nA + nB + nZ + j.val - (nA + nB + nZ) = j.val := by omega
      have hz_eq : splitAssign x (fun _ => false) z ⟨nA + nB + j.val, hv⟩ = z j := by
        simp [splitAssign, show ¬(nA + nB + j.val < nA) by omega,
          show ¬(nA + nB + j.val < nA + nB) by omega]
      have ha_v : a ⟨nA + nB + j.val, by omega⟩ = z j := by simp [a, hv, hz_eq]
      have ha_w : a ⟨nA + nB + nZ + j.val, by omega⟩ = !(z j) := by
        simp only [a, hw, ↓reduceDIte]
        congr 2
        exact Fin.ext hsub
      dsimp only [Function.comp_def, splitTwinPinClause]
      cases hz : z j <;> simp [Clause.eval, Lit.eval, ha_v, ha_w, hz]
  · rintro ⟨a, ha⟩
    simp only [splitTwinCNF] at ha
    dsimp only [CNF.eval] at ha
    simp only [List.all_append, Bool.and_eq_true] at ha
    have hA := ha.1.1
    have hXor := (splitTwinXorClauses_eval a).mp ha.1.2
    have hPins := ha.2
    simp only [splitTwinPinClauses, List.all_map, List.all_eq_true, List.mem_finRange] at hPins
    have hz_eq : ∀ j : Fin nZ, a ⟨nA + nB + j.val, by omega⟩ = z j := by
      intro j
      have hp := hPins j
      have hx := hXor j
      dsimp only [Function.comp_def, splitTwinPinClause] at hp
      cases hz : z j <;> simp only [hz, ↓reduceIte, Bool.false_eq_true, Clause.eval,
        List.any_cons, List.any_nil, Bool.or_false, Lit.eval, hx] at hp
      · cases hv : a ⟨nA + nB + j.val, by omega⟩ <;> simp_all
      · cases hv : a ⟨nA + nB + j.val, by omega⟩ <;> simp_all
    let x : FiniteSearch.Assignment nA := fun i => a ⟨i.val, by omega⟩
    let y : FiniteSearch.Assignment nB := fun k => a ⟨nA + k.val, by omega⟩
    have hbase : (fun v : Fin (nA + nB + nZ) => a (Fin.castLE (by omega) v)) = splitAssign x y z := by
      funext v
      dsimp only [splitAssign]
      split_ifs with h1 h2
      · rfl
      · have : nA + (v.val - nA) = v.val := by omega
        congr 1; exact Fin.ext this.symm
      · have hz := hz_eq ⟨v.val - (nA + nB), by omega⟩
        have heq : nA + nB + (v.val - (nA + nB)) = v.val := by omega
        rw [← hz]; congr 1; exact Fin.ext heq.symm
    rw [← CNF.eval, liftCNF_eval, hbase, split.evalA_eq] at hA
    exact ⟨x, hA⟩

/-- `splitTwinCNF split z` is unsatisfiable whenever `∃ y, split.evalB y z = true`. -/
theorem splitTwinCNF_unsat_of_evalB {nA nB nZ : Nat} {split : SplitCNF nA nB nZ}
    (hunsat : split.toCNF.Unsatisfiable) {z : FiniteSearch.Assignment nZ}
    (hB : ∃ y : FiniteSearch.Assignment nB, split.evalB y z = true) :
    FiniteSearch.sat (splitTwinCNF split z).toFormula = false := by
  rw [← PigeonholeTreeResolution.CNF.unsat_iff_sat_false]
  intro a
  cases ha : (splitTwinCNF split z).eval a with
  | false => rfl
  | true =>
      obtain ⟨x, hx⟩ := (splitTwinCNF_sat_iff split z).mpr ⟨a, ha⟩
      obtain ⟨y, hy⟩ := hB
      exact False.elim (split.unsat_disjoint hunsat z x hx y hy)

/-- `satWord (encodeFormula (splitTwinCNF split z).toFormula) = true` whenever
`∃ x, split.evalA x z = true`. -/
theorem splitTwinCNF_satWord_of_evalA {nA nB nZ : Nat} {split : SplitCNF nA nB nZ}
    {z : FiniteSearch.Assignment nZ}
    (hA : ∃ x : FiniteSearch.Assignment nA, split.evalA x z = true) :
    satWord (encodeFormula (splitTwinCNF split z).toFormula) = true := by
  rw [SATCertificate.satWord_encodeFormula_iff]
  obtain ⟨a, ha⟩ := (splitTwinCNF_sat_iff split z).mp hA
  exact ⟨a, by simp [ha]⟩

private theorem encodeBody_splitTwinPinClause_length (nA nB nZ : Nat) (j : Fin nZ) :
    (encodeBody (PigeonholeTreeResolution.Clause.toFormula
      (splitTwinPinClause nA nB nZ j true))).length =
    (encodeBody (PigeonholeTreeResolution.Clause.toFormula
      (splitTwinPinClause nA nB nZ j false))).length := by
  simp only [splitTwinPinClause, ↓reduceIte, Bool.false_eq_true,
    PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula,
    PigeonholeTreeResolution.Lit.toFormula, encodeBody, List.length_append, List.length_cons,
    List.length_nil, unary_length]
  omega

/-- Constant-wire embedding of a fixed `BWord`. -/
def constWires (nZ : Nat) (w : BWord) : List (InterpWire nZ) :=
  w.map InterpWire.const

/-- Length of `constWires` equals the underlying word length. -/
@[simp] theorem constWires_length {nZ : Nat} (w : BWord) : (constWires nZ w).length = w.length := by
  simp [constWires]

/-- Every wire in `constWires` is valid at any gate-depth bound. -/
theorem constWires_valid {nZ bound : Nat} (w : BWord) :
    ∀ u ∈ constWires nZ w, u.valid bound = true := by
  intro u hu
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hu
  rfl

/-- Evaluating `constWires` recovers the constant bit vector `w`. -/
@[simp] theorem constWires_eval {nZ : Nat} (w : BWord) (z : FiniteSearch.Assignment nZ)
    (vals : List Bool) :
    (constWires nZ w).map (fun u => u.eval z vals) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [constWires, List.map_cons, InterpWire.eval] at *
      rw [ih]

/-- 2-to-1 Boolean bit-vector multiplexer parameterized by input bit `z j`. -/
def muxWires {nZ : Nat} (j : Fin nZ) : BWord → BWord → List (InterpWire nZ)
  | bT :: rT, bF :: rF =>
      (match bT, bF with
       | true, true => InterpWire.const true
       | false, false => InterpWire.const false
       | true, false => InterpWire.lit j true
       | false, true => InterpWire.lit j false) :: muxWires j rT rF
  | _, _ => []

/-- Length of `muxWires` matches either equal-length input branch. -/
theorem muxWires_length {nZ : Nat} (j : Fin nZ) :
    ∀ {wT wF : BWord}, wT.length = wF.length → (muxWires j wT wF).length = wT.length
  | [], [], _ => rfl
  | _ :: rT, _ :: rF, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      simp [muxWires, muxWires_length j h]

/-- Every wire in `muxWires` only reads inputs and is valid at any gate-depth bound. -/
theorem muxWires_valid {nZ bound : Nat} (j : Fin nZ) :
    ∀ (wT wF : BWord) (u : InterpWire nZ), u ∈ muxWires j wT wF → u.valid bound = true
  | [], _, _, hu => by cases hu
  | _ :: _, [], _, hu => by cases hu
  | bT :: rT, bF :: rF, u, hu => by
      simp only [muxWires, List.mem_cons] at hu
      rcases hu with rfl | hrest
      · cases bT <;> cases bF <;> rfl
      · exact muxWires_valid j rT rF u hrest

/-- Evaluating `muxWires` selects `wT` when `z j = true` and `wF` when `z j = false`. -/
theorem muxWires_eval {nZ : Nat} (j : Fin nZ) (z : FiniteSearch.Assignment nZ) (vals : List Bool) :
    ∀ {wT wF : BWord}, wT.length = wF.length →
      (muxWires j wT wF).map (fun u => u.eval z vals) = if z j then wT else wF
  | [], [], _ => by cases z j <;> rfl
  | bT :: rT, bF :: rF, h => by
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have htail := muxWires_eval j z vals h
      dsimp only [muxWires]
      rw [List.map_cons, htail]
      cases hb : z j <;> cases bT <;> cases bF <;> simp [InterpWire.eval, hb]

private def encodeCNFBodyWithTail {n : Nat} (cnf : CNF n) (tail : BWord) : BWord :=
  match cnf with
  | [] => tail
  | c :: cs => [true, false] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula c) ++
      encodeCNFBodyWithTail cs tail

private theorem encodeBody_cnf_append {n : Nat} (c₁ c₂ : CNF n) :
    encodeBody (PigeonholeTreeResolution.CNF.toFormula (c₁ ++ c₂)) =
      encodeCNFBodyWithTail c₁ (encodeBody (PigeonholeTreeResolution.CNF.toFormula c₂)) := by
  induction c₁ with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.cons_append, PigeonholeTreeResolution.CNF.toFormula, encodeBody,
        encodeCNFBodyWithTail, List.append_assoc, ih]

private def pinCNFBodyWires (nA nB nZ : Nat) : List (Fin nZ) → List (InterpWire nZ)
  | [] => constWires nZ [false, true, false, false]
  | j :: js =>
      let wT := [true, false] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula
        (splitTwinPinClause nA nB nZ j true))
      let wF := [true, false] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula
        (splitTwinPinClause nA nB nZ j false))
      muxWires j wT wF ++ pinCNFBodyWires nA nB nZ js

private theorem pinCNFBodyWires_valid (nA nB nZ bound : Nat) (js : List (Fin nZ)) :
    ∀ u ∈ pinCNFBodyWires nA nB nZ js, u.valid bound = true := by
  induction js with
  | nil => exact constWires_valid _
  | cons j js ih =>
      intro u hu
      simp only [pinCNFBodyWires, List.mem_append] at hu
      rcases hu with h1 | h2
      · exact muxWires_valid j _ _ u h1
      · exact ih u h2

private theorem pinCNFBodyWires_length (nA nB nZ : Nat) (js : List (Fin nZ))
    (z : FiniteSearch.Assignment nZ) :
    (pinCNFBodyWires nA nB nZ js).length =
      (encodeBody (PigeonholeTreeResolution.CNF.toFormula
        (js.map fun j => splitTwinPinClause nA nB nZ j (z j)))).length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
      simp only [pinCNFBodyWires, List.map_cons, PigeonholeTreeResolution.CNF.toFormula, encodeBody]
      rw [List.length_append, List.length_append, List.length_append, ih]
      have hlen := encodeBody_splitTwinPinClause_length nA nB nZ j
      have hlen' : ([true, false] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula
          (splitTwinPinClause nA nB nZ j true))).length =
          ([true, false] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula
            (splitTwinPinClause nA nB nZ j false))).length := by
        simp [hlen]
      rw [muxWires_length j hlen']
      cases z j <;> simp [hlen] <;> omega

private theorem pinCNFBodyWires_eval (nA nB nZ : Nat) (js : List (Fin nZ))
    (z : FiniteSearch.Assignment nZ) (vals : List Bool) :
    (pinCNFBodyWires nA nB nZ js).map (fun u => u.eval z vals) =
      encodeBody (PigeonholeTreeResolution.CNF.toFormula
        (js.map fun j => splitTwinPinClause nA nB nZ j (z j))) := by
  induction js with
  | nil => rfl
  | cons j js ih =>
      dsimp only [pinCNFBodyWires, List.map_cons, PigeonholeTreeResolution.CNF.toFormula, encodeBody]
      rw [List.map_append, ih]
      have hlen : ([true, false] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula
          (splitTwinPinClause nA nB nZ j true))).length =
          ([true, false] ++ encodeBody (PigeonholeTreeResolution.Clause.toFormula
            (splitTwinPinClause nA nB nZ j false))).length := by
        simp [encodeBody_splitTwinPinClause_length nA nB nZ j]
      rw [muxWires_eval j z vals hlen]
      cases hz : z j <;>
        simp [hz, PigeonholeTreeResolution.CNF.toFormula, encodeBody]

/-- Gate-free `InterpWire nZ` array computing the fixed-length binary word
`pairProof (encodeFormula (splitTwinCNF split z).toFormula) (List.replicate s true)` for any `z`. -/
def twinPairWordWires {nA nB nZ : Nat} (split : SplitCNF nA nB nZ) (s : Nat) :
    List (InterpWire nZ) :=
  let prefixFormula := encodeCNFBodyWithTail (liftCNF (by omega) split.clausesA ++ splitTwinXorClauses nA nB nZ) []
  let headerLen := (unary (nA + nB + 2 * nZ) ++ prefixFormula).length +
    (pinCNFBodyWires nA nB nZ (List.finRange nZ)).length
  constWires nZ (unary headerLen ++ unary (nA + nB + 2 * nZ) ++ prefixFormula) ++
    pinCNFBodyWires nA nB nZ (List.finRange nZ) ++
    constWires nZ (List.replicate s true)

/-- The encoded bit-length of `splitTwinCNF split z` is independent of the shared assignment `z`. -/
theorem twinPairWordWires_length_const {nA nB nZ : Nat} (split : SplitCNF nA nB nZ) (_s : Nat)
    (z : FiniteSearch.Assignment nZ) :
    (encodeFormula (splitTwinCNF split z).toFormula).length =
      (unary (nA + nB + 2 * nZ)).length +
        (encodeCNFBodyWithTail (liftCNF (by omega) split.clausesA ++ splitTwinXorClauses nA nB nZ) []).length +
        (pinCNFBodyWires nA nB nZ (List.finRange nZ)).length := by
  dsimp only [encodeFormula, splitTwinCNF]
  rw [encodeBody_cnf_append]
  have henc : ∀ (cs : CNF (nA + nB + 2 * nZ)) (t : BWord),
      (encodeCNFBodyWithTail cs t).length = (encodeCNFBodyWithTail cs []).length + t.length := by
    intro cs t
    induction cs with
    | nil => simp [encodeCNFBodyWithTail]
    | cons c cs ih =>
        simp only [encodeCNFBodyWithTail, List.length_append, ih]
        omega
  rw [List.length_append, henc, pinCNFBodyWires_length nA nB nZ (List.finRange nZ) z]
  dsimp only [splitTwinPinClauses]
  omega

/-- Exact wire count of `twinPairWordWires` in terms of the canonical encoding length and `s`. -/
theorem twinPairWordWires_length {nA nB nZ : Nat} (split : SplitCNF nA nB nZ) (s : Nat) :
    (twinPairWordWires split s).length =
      2 * (encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length + s + 1 := by
  dsimp only [twinPairWordWires]
  have h0 := twinPairWordWires_length_const split s (fun _ => false)
  simp only [List.length_append, constWires_length, unary_length, List.length_replicate] at h0 ⊢
  omega

/-- Every wire in `twinPairWordWires` is valid at any gate-depth bound. -/
theorem twinPairWordWires_valid {nA nB nZ bound : Nat} (split : SplitCNF nA nB nZ) (s : Nat) :
    ∀ u ∈ twinPairWordWires split s, u.valid bound = true := by
  intro u hu
  simp only [twinPairWordWires, List.mem_append] at hu
  rcases hu with (h1 | h2) | h3
  · exact constWires_valid _ u h1
  · exact pinCNFBodyWires_valid nA nB nZ bound (List.finRange nZ) u h2
  · exact constWires_valid _ u h3

/-- Evaluating `twinPairWordWires` produces the exact `pairProof` input word for `splitTwinCNF`. -/
theorem twinPairWordWires_eval {nA nB nZ : Nat} (split : SplitCNF nA nB nZ) (s : Nat)
    (z : FiniteSearch.Assignment nZ) (vals : List Bool) :
    (twinPairWordWires split s).map (fun u => u.eval z vals) =
      pairProof (encodeFormula (splitTwinCNF split z).toFormula) (List.replicate s true) := by
  dsimp only [twinPairWordWires]
  rw [List.map_append, List.map_append, constWires_eval, constWires_eval,
    pinCNFBodyWires_eval nA nB nZ (List.finRange nZ) z vals]
  have hlen : (unary (nA + nB + 2 * nZ) ++
      encodeCNFBodyWithTail (liftCNF (by omega) split.clausesA ++ splitTwinXorClauses nA nB nZ) []).length +
      (pinCNFBodyWires nA nB nZ (List.finRange nZ)).length =
      (encodeFormula (splitTwinCNF split z).toFormula).length := by
    rw [twinPairWordWires_length_const split s z, List.length_append]
  rw [hlen]
  have henc_split : ∀ (cs : CNF (nA + nB + 2 * nZ)) (t : BWord),
      encodeCNFBodyWithTail cs [] ++ t = encodeCNFBodyWithTail cs t := by
    intro cs t
    induction cs with
    | nil => rfl
    | cons c cs ih =>
        simp only [encodeCNFBodyWithTail, List.append_assoc, ih]
  simp only [pairProof, encodeFormula, splitTwinCNF]
  have henc2 : encodeBody (PigeonholeTreeResolution.CNF.toFormula
      (liftCNF (by omega) split.clausesA ++ splitTwinXorClauses nA nB nZ ++ splitTwinPinClauses nA nB nZ z)) =
      encodeCNFBodyWithTail (liftCNF (by omega) split.clausesA ++ splitTwinXorClauses nA nB nZ)
        (encodeBody (PigeonholeTreeResolution.CNF.toFormula (splitTwinPinClauses nA nB nZ z))) :=
    encodeBody_cnf_append _ _
  rw [henc2, ← henc_split]
  simp only [splitTwinPinClauses, List.append_assoc]

private def substWiresDAG {nZ mLen : Nat} (wires : List (InterpWire nZ))
    (hlen : wires.length = mLen) (gs : List SATCertificate.BGate) (outW : Nat) :
    InterpCircuit nZ :=
  let inWires : Fin mLen → InterpWire nZ := fun v => wires.get ⟨v.val, hlen.symm ▸ v.isLt⟩
  let baseC := bDagToInterpCircuit mLen gs outW
  let multiRes := substMultiCircuit [] inWires (interpToMulti baseC)
  { gates := multiRes.gates
    output := multiRes.outputs.get ⟨0, by rw [multiRes.outputs_len]; decide⟩ }

private theorem substMultiCircuit_bDag_spec {nZ mLen : Nat}
    (wires : List (InterpWire nZ)) (hlen : wires.length = mLen)
    (hvalid : ∀ u ∈ wires, u.valid 0 = true)
    (gs : List SATCertificate.BGate) (outW : Nat)
    (hwf : SATCertificate.wfDAG mLen gs) (hout : outW < mLen + gs.length) :
    let I := substWiresDAG wires hlen gs outW
    I.WellFormed ∧ I.size = mLen + gs.length ∧
    ∀ (z : FiniteSearch.Assignment nZ) (w : BWord),
      wires.map (fun u => u.eval z []) = w →
      I.eval z = SATCertificate.wireVal (SATCertificate.evalDAG w gs) outW := by
  dsimp only [substWiresDAG]
  let inWires : Fin mLen → InterpWire nZ := fun v => wires.get ⟨v.val, hlen.symm ▸ v.isLt⟩
  let baseC := bDagToInterpCircuit mLen gs outW
  let multiRes := substMultiCircuit [] inWires (interpToMulti baseC)
  let I : InterpCircuit nZ :=
    { gates := multiRes.gates
      output := multiRes.outputs.get ⟨0, by rw [multiRes.outputs_len]; decide⟩ }
  have hBaseWF : baseC.WellFormed := bDagToInterpCircuit_wf hwf hout
  have hInValid : ∀ v : Fin mLen, (inWires v).valid ([] : List (InterpGate nZ)).length = true :=
    fun v => hvalid _ (List.getElem_mem _)
  have hResWF := substMultiCircuit_wf (baseGates := []) (inWires := inWires)
    (fun _ hi => by cases hi) hInValid (interpToMulti_wf hBaseWF)
  refine ⟨⟨hResWF.1 _ (List.getElem_mem _), hResWF.2⟩, ?_, fun z w hm => ?_⟩
  · dsimp only [I, InterpCircuit.size, multiRes, substMultiCircuit, interpToMulti, baseC, bDagToInterpCircuit]
    simp only [List.nil_append, List.length_append, List.length_map, List.length_finRange,
      List.length_reverse]
  · have hEval := substMultiCircuit_evalAssign (baseGates := []) hInValid (interpToMulti_wf hBaseWF) z
    have hIeq : I.eval z = multiRes.evalAssign z ⟨0, by decide⟩ := rfl
    rw [hIeq, hEval, interpToMulti_evalAssign]
    have hw_len : w.length = mLen := by rw [← hm, List.length_map, hlen]
    have hw_eq : (fun v : Fin mLen => (inWires v).eval z (evalInterpGates z [] [])) =
        wordToAssign mLen w := by
      funext v
      have hv_lt : v.val < wires.length := hlen.symm ▸ v.isLt
      let mapped := wires.map (fun u => u.eval z [])
      have hget_opt : mapped[v.val]? = some ((wires.get ⟨v.val, hv_lt⟩).eval z []) := by
        simp [mapped, List.getElem?_map, List.getElem?_eq_getElem hv_lt]
      dsimp only [wordToAssign, inWires]
      have hev_nil : evalInterpGates z [] [] = [] := rfl
      rw [hev_nil]
      change (wires.get ⟨v.val, hv_lt⟩).eval z [] = w[v.val]?.getD false
      have hm' : mapped = w := hm
      rw [← hm', hget_opt]
      rfl
    rw [hw_eq, bDagToInterpCircuit_eval hwf hout w hw_len]

private theorem interpOfTableauWires {nZ mLen : Nat}
    (pD : BinaryMachine.Program) (cD kD : Nat) (D : BWord → Bool)
    (hpD : ∀ w : BWord, BinaryMachine.evaluate pD w (cD * (w.length + 1) ^ kD) = some (D w))
    (wires : List (InterpWire nZ)) (hlen : wires.length = mLen)
    (hvalid : ∀ u ∈ wires, u.valid 0 = true) :
    ∃ I : InterpCircuit nZ,
      I.WellFormed ∧
      I.size ≤ mLen + 1320 * (pD.length + mLen + cD * (mLen + 1) ^ kD + 1) ^ 3 ∧
      ∀ (z : FiniteSearch.Assignment nZ) (w : BWord),
        wires.map (fun u => u.eval z []) = w → I.eval z = D w := by
  have hSpec := SATCertificate.tableauDAG_spec pD [] mLen (cD * (mLen + 1) ^ kD)
  obtain ⟨hIWF, hI_len, hI_ev⟩ :=
    substMultiCircuit_bDag_spec wires hlen hvalid
      (SATCertificate.tableauDAG pD [] mLen (cD * (mLen + 1) ^ kD)).1
      (SATCertificate.tableauDAG pD [] mLen (cD * (mLen + 1) ^ kD)).2 hSpec.1 hSpec.2.1
  refine ⟨substWiresDAG wires hlen
      (SATCertificate.tableauDAG pD [] mLen (cD * (mLen + 1) ^ kD)).1
      (SATCertificate.tableauDAG pD [] mLen (cD * (mLen + 1) ^ kD)).2,
    hIWF, ?_, fun z w hw_map => ?_⟩
  · have hsz := hSpec.2.2.1
    simp only [List.length_nil, Nat.add_zero] at hsz
    rw [hI_len]
    omega
  · have hw_len : w.length = mLen := by rw [← hw_map, List.length_map, hlen]
    rw [hI_ev z w hw_map]
    have htab := hSpec.2.2.2 w hw_len
    have hpDw : BinaryMachine.evaluate pD w (cD * (mLen + 1) ^ kD) = some (D w) := by
      rw [← hw_len]; exact hpD w
    rw [List.nil_append, hpDw, Option.some.injEq] at htab
    exact Bool.eq_iff_iff.mpr htab

/-- **Krajíček–Pudlák (1998) Core Construction (`weaklyAutomatable_splitTwin_interpolant`):**
Whenever `V` is weakly automatable, any `SplitCNF nA nB nZ` whose `z`-restricted twin formulas
`splitTwinCNF split z` admit `V`-refutations of length `≤ s` whenever `∃ y, split.evalB y z = true`
yields an explicit well-formed `InterpCircuit nZ` of size polynomial in
`|(splitTwinCNF split 0).toFormula| + s` separating `A(x, z)` from `B(y, z)`. -/
theorem weaklyAutomatable_splitTwin_interpolant {V : CookReckhowVerifier}
    (hW : WeaklyAutomatable V) :
    ∃ cI kI : Nat, ∀ {nA nB nZ : Nat} (split : SplitCNF nA nB nZ) (s : Nat),
      (∀ z : FiniteSearch.Assignment nZ, (∃ y : FiniteSearch.Assignment nB, split.evalB y z = true) →
        ∃ pf : BWord, V.accepts (encodeFormula (splitTwinCNF split z).toFormula) pf = true ∧ pf.length ≤ s) →
      ∃ I : InterpCircuit nZ,
        I.WellFormed ∧
        I.size ≤ cI * ((encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length + s + 1) ^ kI ∧
        (∀ z : FiniteSearch.Assignment nZ,
          (∃ x : FiniteSearch.Assignment nA, split.evalA x z = true) → I.eval z = false) ∧
        (∀ z : FiniteSearch.Assignment nZ,
          (∃ y : FiniteSearch.Assignment nB, split.evalB y z = true) → I.eval z = true) := by
  obtain ⟨D, ⟨pD, cD, kD, hpD⟩, hD_sat, hD_ref⟩ :=
    weaklyAutomatable_implies_poly_distinguisher_sat_ref hW
  let K_I := 3 * (kD + 1)
  let B_D := pD.length + 2 ^ kD * cD + 4
  let C_I := 1320 * B_D ^ 3 + 20
  refine ⟨C_I, K_I, fun {nA nB nZ} split s hB_ref => ?_⟩
  let wires := twinPairWordWires split s
  let mLen := wires.length
  let T_D := cD * (mLen + 1) ^ kD
  obtain ⟨I, hIWF, hI_bd, hI_ev⟩ :=
    interpOfTableauWires pD cD kD D hpD wires rfl (fun u hu => twinPairWordWires_valid split s u hu)
  have hI_eval : ∀ z : FiniteSearch.Assignment nZ,
      I.eval z = D (pairProof (encodeFormula (splitTwinCNF split z).toFormula) (List.replicate s true)) :=
    fun z => hI_ev z _ (twinPairWordWires_eval split s z [])
  have hI_size : I.size ≤ C_I *
      ((encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length + s + 1) ^ K_I := by
    let L0 := (encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length
    let M0 := L0 + s + 1
    have hM0_pos : 1 ≤ M0 := Nat.succ_pos _
    have hmLen_eq : mLen = 2 * L0 + s + 1 := twinPairWordWires_length split s
    have hm_le : mLen + 1 ≤ 2 * M0 := by dsimp only [mLen, M0]; omega
    have hM_pow : M0 ≤ M0 ^ (kD + 1) := by
      calc M0 = M0 ^ 1 := (Nat.pow_one M0).symm
        _ ≤ M0 ^ (kD + 1) := Nat.pow_le_pow_right hM0_pos (by omega)
    have h1_pow : 1 ≤ M0 ^ (kD + 1) := Nat.one_le_pow (kD + 1) M0 hM0_pos
    have hm_pow : (mLen + 1) ^ kD ≤ 2 ^ kD * M0 ^ kD := by
      rw [← Nat.mul_pow]
      exact Nat.pow_le_pow_left hm_le kD
    have hk_le : M0 ^ kD ≤ M0 ^ (kD + 1) := Nat.pow_le_pow_right hM0_pos (by omega)
    have hTD_bd : T_D ≤ (2 ^ kD * cD) * M0 ^ (kD + 1) := by
      have hm1 := Nat.mul_le_mul_left cD hm_pow
      have hm2 : cD * (2 ^ kD * M0 ^ kD) = (2 ^ kD * cD) * M0 ^ kD := by ac_rfl
      have hm3 := Nat.mul_le_mul_left (2 ^ kD * cD) hk_le
      exact le_trans hm1 (by rw [hm2]; exact hm3)
    have hS_bd : pD.length + mLen + T_D + 1 ≤ B_D * M0 ^ (kD + 1) := by
      have hp_bd : pD.length ≤ pD.length * M0 ^ (kD + 1) := Nat.le_mul_of_pos_right _ h1_pow
      have hm_bd : mLen + 1 ≤ 2 * M0 ^ (kD + 1) := le_trans hm_le (Nat.mul_le_mul_left 2 hM_pow)
      dsimp only [B_D]
      rw [Nat.add_mul, Nat.add_mul]
      have h4_bd : 1 ≤ 4 * M0 ^ (kD + 1) := le_trans h1_pow (Nat.le_mul_of_pos_left _ (by decide))
      omega
    have hpow3 := Nat.pow_le_pow_left hS_bd 3
    rw [Nat.mul_pow, ← Nat.pow_mul, show (kD + 1) * 3 = K_I by dsimp only [K_I]; omega] at hpow3
    have hdag_bd : 1320 * (pD.length + mLen + T_D + 1) ^ 3 ≤
        1320 * B_D ^ 3 * M0 ^ K_I := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 1320 hpow3
    have hM_KI : M0 ≤ M0 ^ K_I := by
      calc M0 = M0 ^ 1 := (Nat.pow_one M0).symm
        _ ≤ M0 ^ K_I := Nat.pow_le_pow_right hM0_pos (by dsimp only [K_I]; omega)
    have hm_KI : mLen ≤ 20 * M0 ^ K_I := by
      have : mLen ≤ 2 * M0 := by dsimp only [mLen, M0]; omega
      exact le_trans this (Nat.mul_le_mul (by decide) hM_KI)
    dsimp only [C_I]
    dsimp only [M0, L0, T_D] at hdag_bd hm_KI
    rw [Nat.add_mul, Nat.add_comm (1320 * B_D ^ 3 * (L0 + s + 1) ^ K_I)]
    exact le_trans hI_bd (Nat.add_le_add hm_KI hdag_bd)
  refine ⟨I, hIWF, hI_size, fun z hx => ?_, fun z hy => ?_⟩
  · rw [hI_eval z]
    exact hD_sat _ (List.replicate s true) (splitTwinCNF_satWord_of_evalA hx)
  · obtain ⟨pf, hacc, hlen⟩ := hB_ref z hy
    rw [hI_eval z]
    exact hD_ref _ pf (List.replicate s true) (by simp [hlen]) hacc

/-- Closure of a `CNFProofSystem S` under `z`-restricted twin formulas, simulated in polynomial
size by a `CookReckhowVerifier V` (`SimulatesTwinRestricted V S`). -/
def SimulatesTwinRestricted (V : CookReckhowVerifier) (S : CNFProofSystem) : Prop :=
  ∃ cR kR : Nat, ∀ {nA nB nZ : Nat} (split : SplitCNF nA nB nZ) (π : S.Proof split.toCNF),
    (encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length ≤
      cR * (S.size π + 1) ^ kR ∧
    ∀ z : FiniteSearch.Assignment nZ,
      (∃ y : FiniteSearch.Assignment nB, split.evalB y z = true) →
      ∃ pf : BWord,
        V.accepts (encodeFormula (splitTwinCNF split z).toFormula) pf = true ∧
        pf.length ≤ cR * (S.size π + 1) ^ kR

/-- **Krajíček–Pudlák (1998) Feasible Interpolation Theorem:**
If `V` is weakly automatable and polynomially simulates a proof system `S` closed under
twin-variable `z`-restrictions, then `S` admits polynomial feasible interpolation
(`AdmitsPolyFeasibleInterpolation S`). -/
theorem weaklyAutomatable_implies_feasible_interpolation
    {V : CookReckhowVerifier} {S : CNFProofSystem}
    (hW : WeaklyAutomatable V) (hR : SimulatesTwinRestricted V S) :
    AdmitsPolyFeasibleInterpolation S := by
  obtain ⟨cI, kI, hInterp⟩ := weaklyAutomatable_splitTwin_interpolant hW
  obtain ⟨cR, kR, hSim⟩ := hR
  refine ⟨cI * (2 * cR + 1) ^ kI, kI * kR, fun {nA nB nZ} split π => ?_⟩
  obtain ⟨hLen, hRef⟩ := hSim split π
  let s := cR * (S.size π + 1) ^ kR
  obtain ⟨I, hWF, hSz, hA, hB⟩ := hInterp split s hRef
  refine ⟨I, hWF, ?_, hA, hB⟩
  have h1 : 1 ≤ (S.size π + 1) ^ kR := Nat.one_le_pow kR (S.size π + 1) (Nat.succ_pos _)
  have hIn_bd : (encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length + s + 1 ≤
      (2 * cR + 1) * (S.size π + 1) ^ kR := by
    dsimp only [s]
    rw [Nat.add_mul, Nat.one_mul]
    have h2c : 2 * cR * (S.size π + 1) ^ kR = 2 * (cR * (S.size π + 1) ^ kR) :=
      Nat.mul_assoc 2 cR _
    omega
  have hpow := Nat.pow_le_pow_left hIn_bd kI
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kR kI] at hpow
  exact le_trans hSz (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cI hpow)

end FeasibleInterpolation


/-! ## Section 4: Formula Encoding Size & Extended Frege Simulation (`SimulatesEF`) -/

section ExtendedFregeSimulation

open BoundedDepthFregeAndInterpolation
open ExtendedFregeTFNPWitnessing
open PigeonholeTreeResolution (Lit Clause CNF)

private theorem encodeBody_clause_le {n : Nat} (c : Clause n) :
    (encodeBody (PigeonholeTreeResolution.Clause.toFormula c)).length ≤ (n + 14) * c.length + 2 := by
  induction c with
  | nil => simp [PigeonholeTreeResolution.Clause.toFormula, encodeBody]
  | cons l ls ih =>
      have hv : l.var.val < n := l.var.isLt
      have hl : (encodeBody l.toFormula).length ≤ n + 6 := by
        rcases l with ⟨v, (_ | _)⟩ <;>
          (simp [PigeonholeTreeResolution.Lit.toFormula, encodeBody, unary_length]; try omega)
      have hc : (encodeBody (PigeonholeTreeResolution.Clause.toFormula (l :: ls))).length =
          8 + (encodeBody l.toFormula).length +
            (encodeBody (PigeonholeTreeResolution.Clause.toFormula ls)).length := by
        simp [PigeonholeTreeResolution.Clause.toFormula, PigeonholeTreeResolution.orFormula,
          encodeBody, List.length_append]
        omega
      rw [hc]
      have hlen : (l :: ls).length = ls.length + 1 := rfl
      rw [hlen, Nat.mul_add, Nat.mul_one]
      omega

/-- Explicit polynomial bit-length bound for `encodeFormula (CNF.toFormula cnf)` in terms of
variable count `n`, clause count `cnf.length`, and total literal count `(cnf.map List.length).sum`. -/
theorem encodeFormula_cnf_toFormula_le {n : Nat} (cnf : CNF n) :
    (encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)).length ≤
      n + (n + 14) * (cnf.map List.length).sum + 4 * cnf.length + 5 := by
  have hbody : ∀ cs : CNF n,
      (encodeBody (PigeonholeTreeResolution.CNF.toFormula cs)).length ≤
        (n + 14) * (cs.map List.length).sum + 4 * cs.length + 4 := by
    intro cs
    induction cs with
    | nil => simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody]
    | cons c cs ih =>
        have hc := encodeBody_clause_le c
        have hlen : (encodeBody (PigeonholeTreeResolution.CNF.toFormula (c :: cs))).length =
            2 + (encodeBody (PigeonholeTreeResolution.Clause.toFormula c)).length +
              (encodeBody (PigeonholeTreeResolution.CNF.toFormula cs)).length := by
          simp [PigeonholeTreeResolution.CNF.toFormula, encodeBody, List.length_append]
          omega
        rw [hlen, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
        omega
  have hb := hbody cnf
  dsimp only [encodeFormula]
  rw [List.length_append, unary_length]
  omega

/-- Polynomial simulation of pure Extended Frege (`EFProof`) by a `CookReckhowVerifier V`. -/
def SimulatesEF (V : CookReckhowVerifier) : Prop :=
  ∃ cS kS : Nat, ∀ {n : Nat} (cnf : CNF n) (π : EFProof cnf),
    ∃ pf : BWord,
      V.accepts (encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)) pf = true ∧
      pf.length ≤ cS * (n + (cnf.map List.length).sum + cnf.length + π.size + 1) ^ kS

/-- `SimulatesEF` is upward-closed under `OptimalProofSystems.pSimulates`. -/
theorem pSimulates_preserves_simulatesEF {U V : CookReckhowVerifier}
    (hUV : OptimalProofSystems.pSimulates U V) (hV : SimulatesEF V) : SimulatesEF U := by
  obtain ⟨f, ⟨_, cf, kf, _, hflen, _⟩, hcorr⟩ := hUV
  obtain ⟨cS, kS, hV⟩ := hV
  let cB := cS + 62
  let kB := max kS 2
  refine ⟨cf * cB ^ kf, kf * kB, fun {n} cnf π => ?_⟩
  obtain ⟨pf, hacc, hpf_len⟩ := hV cnf π
  refine ⟨f (pairProof (encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)) pf),
    hcorr _ pf hacc, ?_⟩
  let M := n + (cnf.map List.length).sum + cnf.length + π.size + 1
  have h1M : 1 ≤ M := by omega
  have hM2 : M ≤ M ^ 2 := Nat.le_self_pow (by decide) M
  have hMk : M ^ 2 ≤ M ^ kB := Nat.pow_le_pow_right h1M (le_max_right _ _)
  have hMks : M ^ kS ≤ M ^ kB := Nat.pow_le_pow_right h1M (le_max_left _ _)
  have henc := encodeFormula_cnf_toFormula_le cnf
  have hnl : n * (cnf.map List.length).sum ≤ M ^ 2 := by
    have := Nat.mul_le_mul (show n ≤ M by omega) (show (cnf.map List.length).sum ≤ M by omega)
    simpa [Nat.pow_two] using this
  have hM_kb : M ≤ M ^ kB := le_trans hM2 hMk
  have h1_kb : 1 ≤ M ^ kB := Nat.one_le_pow _ _ h1M
  have henc_bd : (encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)).length ≤
      30 * M ^ kB := by
    have : (n + 14) * (cnf.map List.length).sum = n * (cnf.map List.length).sum +
        14 * (cnf.map List.length).sum := Nat.add_mul _ _ _
    omega
  have hpf_bd : pf.length ≤ cS * M ^ kB := le_trans hpf_len (Nat.mul_le_mul_left cS hMks)
  have hpair_bd : (pairProof (encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)) pf).length + 1 ≤
      cB * M ^ kB := by
    have hplen : (pairProof (encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)) pf).length =
        2 * (encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)).length + pf.length + 1 := by
      simp [pairProof_length]
    dsimp only [cB]
    calc (pairProof (encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)) pf).length + 1
        = 2 * (encodeFormula (PigeonholeTreeResolution.CNF.toFormula cnf)).length + pf.length + 2 := by
          omega
      _ ≤ 2 * (30 * M ^ kB) + cS * M ^ kB + 2 * M ^ kB := by omega
      _ = (cS + 62) * M ^ kB := by ring
  calc (f (pairProof _ pf)).length
      ≤ cf * ((pairProof _ pf).length + 1) ^ kf := hflen _
    _ ≤ cf * ((cB * M ^ kB) ^ kf) :=
        Nat.mul_le_mul_left cf (Nat.pow_le_pow_left hpair_bd kf)
    _ = cf * cB ^ kf * M ^ (kf * kB) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm kB kf, Nat.mul_assoc]


end ExtendedFregeSimulation

/-! ## Section 5: `p`-Optimal Proof Systems & Automatability Bridge -/

section POptimalBridge

/-- If `U` is both `p`-optimal (`IsPOptimalProofSystem U`) and automatable (`Automatable U`),
then **every** `CookReckhowVerifier V` is weakly automatable and has a polynomial-time
distinguishable canonical pair (`PolyDistinguishesCanonPair V`). -/
theorem p_optimal_and_automatable_makes_all_systems_weaklyAutomatable
    {U : CookReckhowVerifier} (hPOpt : IsPOptimalProofSystem U) (hAuto : Automatable U) :
    ∀ V : CookReckhowVerifier, WeaklyAutomatable V ∧ PolyDistinguishesCanonPair V := by
  intro V
  have hWV : WeaklyAutomatable V := ⟨U, hPOpt V, hAuto⟩
  exact ⟨hWV, (weaklyAutomatable_iff_poly_distinguisher_sat_ref V).mp hWV⟩

private theorem pairProof_eq_of_unpack {pf x w : BWord}
    (h : unpackPairProof pf = some (x, w)) : pf = pairProof x w := by
  rcases hp : parseUnary pf with _ | ⟨n, rest⟩
  · simp [unpackPairProof, hp] at h
  · simp only [unpackPairProof, hp, bind, Option.bind] at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hxlen : (rest.take n).length = n := by simp [‹n ≤ rest.length›]
      have hpf := parseUnary_sound hp
      calc pf = unary n ++ rest := hpf
        _ = unary (rest.take n).length ++ (rest.take n ++ rest.drop n) := by
            rw [hxlen, List.take_append_drop]
        _ = pairProof (rest.take n) (rest.drop n) := by
            simp [pairProof, List.append_assoc]
    · cases h

/-- Clocked disjoint NP-pair `(A, B)` whose `A`-membership reduces to `satWord` in polynomial
time (`r`) and whose `B`-membership is witnessed by a polynomial-time verifier `(pB, cB, kB)`
certifying `coSatWord (r x) = true`. -/
structure ClockedDisjointNPPair where
  A : BWord → Bool
  B : BWord → Bool
  r : BWord → BWord
  hrPoly : CorePolyTimeFn r
  pB : BinaryMachine.Program
  cB : Nat
  kB : Nat
  cW : Nat
  kW : Nat
  htotB : ∀ z : BWord,
    ∃ b : Bool, BinaryMachine.evaluate pB z (cB * (z.length + 1) ^ kB) = some b
  hA_sat : ∀ x : BWord, A x = true → satWord (r x) = true
  hB_wit : ∀ x : BWord, B x = true →
    ∃ w : BWord, w.length ≤ cW * (x.length + 1) ^ kW ∧
      BinaryMachine.evaluate pB (pairProof x w)
        (cB * ((pairProof x w).length + 1) ^ kB) = some true
  hSoundB : ∀ x w : BWord,
    BinaryMachine.evaluate pB (pairProof x w)
      (cB * ((pairProof x w).length + 1) ^ kB) = some true →
    coSatWord (r x) = true

private theorem core_or_and3 {b1 b2 b3 b4 : BWord → Bool}
    (hb1 : CorePolyTimeFn (fun z => [b1 z]))
    (hb2 : CorePolyTimeFn (fun z => [b2 z]))
    (hb3 : CorePolyTimeFn (fun z => [b3 z]))
    (hb4 : CorePolyTimeFn (fun z => [b4 z])) :
    CorePolyTimeFn (fun z => [b1 z || (b2 z && b3 z && b4 z)]) :=
  (core_ite hb1 (core_const [true])
    (core_ite hb2 (core_ite hb3 hb4 (core_const [false])) (core_const [false]))).of_eq fun z => by
    cases b1 z <;> cases b2 z <;> cases b3 z <;> cases b4 z <;> rfl

/-- **Pudlák (2003) / Krajíček–Pudlák (1998) `p`-Optimality Disjoint-NP-Pair Separation:**
any `ClockedDisjointNPPair P` reduces in polynomial time to `CanonPair(V_P)` for an explicit
`CookReckhowVerifier V_P`, so if a `p`-optimal automatable proof system `U` exists,
then `(P.A, P.B)` is separated in `SATCertificate.InP`. -/
theorem p_optimal_and_automatable_separates_disjoint_np_pair
    {U : CookReckhowVerifier} (hPOpt : IsPOptimalProofSystem U) (hAuto : Automatable U)
    (P : ClockedDisjointNPPair) :
    ∃ (V_P : CookReckhowVerifier) (sep : BWord → Bool),
      PolyDistinguishesCanonPair V_P ∧
      SATCertificate.InP sep ∧
      (∀ x : BWord, P.A x = true → sep x = false) ∧
      (∀ x : BWord, P.B x = true → sep x = true) := by
  let fInst : BWord → BWord := fun z => match unpackPairProof z with | none => [] | some p => p.1
  let fPf : BWord → BWord := fun z => match unpackPairProof z with | none => [] | some p => p.2
  let fX : BWord → BWord := fun z => match unpackPairProof (fPf z) with | none => [] | some p => p.1
  let bTT : BWord → Bool := fun z => decide (BinaryMachine.evaluate truthTableVerifier.prog
    (pairProof (fInst z) (fPf z))
    (truthTableVerifier.c * ((pairProof (fInst z) (fPf z)).length + 1) ^ truthTableVerifier.k) = some true)
  let bOk : BWord → Bool := fun z => (unpackPairProof (fPf z)).isSome
  let bEq : BWord → Bool := fun z => decide (fInst z = P.r (fX z))
  let bPB : BWord → Bool := fun z =>
    decide (BinaryMachine.evaluate P.pB (fPf z) (P.cB * ((fPf z).length + 1) ^ P.kB) = some true)
  let accFn : BWord → Bool := fun z => bTT z || (bOk z && bEq z && bPB z)
  have hInst : CorePolyTimeFn fInst := core_unpackPair_fst core_id
  have hPf : CorePolyTimeFn fPf := core_unpackPair_snd core_id
  have hX : CorePolyTimeFn fX := core_unpackPair_fst hPf
  have hTT := core_runTotalBMProgBool truthTableVerifier.total (core_pairProof_of hInst hPf)
  have hIsSome := core_unpackPair_ok hPf
  have hEqR : CorePolyTimeFn (fun z => [bEq z]) :=
    (core_eq hInst (core_comp P.hrPoly hX)).of_eq fun z => by
      dsimp only [bEq]
      by_cases h : fInst z = P.r (fX z) <;> simp [h]
  have hPB := core_runTotalBMProgBool P.htotB hPf
  have hAccCore : CorePolyTimeFn (fun z => [accFn z]) :=
    core_or_and3 hTT hIsSome hEqR hPB
  obtain ⟨wAcc⟩ := (corePolyTimeFn_iff_bmPolyTimeFn _).mp hAccCore
  let wd := bmTransducerBool_to_bmDecider wAcc
  let V_P : CookReckhowVerifier :=
    { prog := wd.prog
      c := wd.coeff
      k := wd.deg
      total := fun z => ⟨accFn z, wd.spec z⟩
      sound := fun inst pf hacc => by
        rw [wd.spec (pairProof inst pf)] at hacc
        have htt : accFn (pairProof inst pf) = true := Option.some.inj hacc
        simp only [accFn, bTT, bOk, bEq, bPB, fInst, fPf, fX, unpackPairProof_pairProof,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at htt
        rcases htt with h1 | ⟨⟨hSome, hEq⟩, hB⟩
        · exact truthTableVerifier.sound inst pf h1
        · rcases hup : unpackPairProof pf with _ | ⟨x, w⟩
          · simp [hup] at hSome
          · have hpfEq : pf = pairProof x w := pairProof_eq_of_unpack hup
            rw [hup] at hEq
            rw [hpfEq] at hB
            rw [hEq]
            exact P.hSoundB x w hB
      complete := fun inst hco => by
        obtain ⟨pf, hpf⟩ := truthTableVerifier.complete inst hco
        refine ⟨pf, ?_⟩
        rw [wd.spec (pairProof inst pf)]
        have hpf' : BinaryMachine.evaluate truthTableVerifier.prog (pairProof inst pf)
            (truthTableVerifier.c * ((pairProof inst pf).length + 1) ^ truthTableVerifier.k) =
            some true := hpf
        simp only [accFn, bTT, fInst, fPf, unpackPairProof_pairProof, hpf', decide_true,
          Bool.true_or] }
  obtain ⟨D, hD_inP, hD_sat, hD_ref⟩ :=
    (p_optimal_and_automatable_makes_all_systems_weaklyAutomatable hPOpt hAuto V_P).2
  let padFn : BWord → BWord := fun x =>
    pairProof (P.r x) (List.replicate (2 * (x.length + 1) + P.cW * (x.length + 1) ^ P.kW) true)
  have hPadCore : CorePolyTimeFn padFn :=
    core_pairProof_of P.hrPoly
      ((core_append (core_polyBudget 2 1) (core_polyBudget P.cW P.kW)).of_eq fun x => by
        rw [Nat.pow_one, ← List.replicate_add])
  have hSepCore : CorePolyTimeFn (fun x => [D (padFn x)]) :=
    core_comp ((inP_iff_corePolyTimeFn_bool).mp hD_inP) hPadCore
  refine ⟨V_P, fun x => D (padFn x), ⟨D, hD_inP, hD_sat, hD_ref⟩, corePolyTimeFn_bool_to_inP hSepCore,
    fun x hA => ?_, fun x hB => ?_⟩
  · exact hD_sat (P.r x) _ (P.hA_sat x hA)
  · obtain ⟨w, hw_len, hw_ev⟩ := P.hB_wit x hB
    have hVacc : V_P.accepts (P.r x) (pairProof x w) = true := by
      dsimp only [ClockedVerifierFor.accepts, V_P]
      rw [wd.spec]
      simp only [accFn, bOk, bEq, bPB, fInst, fPf, fX, unpackPairProof_pairProof,
        Option.isSome_some, decide_true, Bool.true_and, hw_ev, Bool.or_true]
      rfl
    have hlen : (pairProof x w).length ≤
        (List.replicate (2 * (x.length + 1) + P.cW * (x.length + 1) ^ P.kW) true).length := by
      simp [pairProof_length]
      omega
    exact hD_ref (P.r x) (pairProof x w) _ hlen hVacc


/-- **Core `p`-Optimality & Automatability Bridge (`p_optimal_and_automatable_core_bridge`):**
if a `p`-optimal proof system `U` is automatable, then every `CookReckhowVerifier V` is weakly
automatable with `P`-separable canonical pair, and every `ClockedDisjointNPPair` is `P`-separable. -/
theorem p_optimal_and_automatable_core_bridge
    {U : CookReckhowVerifier} (hPOpt : IsPOptimalProofSystem U) (hAuto : Automatable U) :
    (∀ V : CookReckhowVerifier, WeaklyAutomatable V ∧ PolyDistinguishesCanonPair V) ∧
    (∀ P : ClockedDisjointNPPair, ∃ sep : BWord → Bool,
      SATCertificate.InP sep ∧ (∀ x, P.A x = true → sep x = false) ∧ (∀ x, P.B x = true → sep x = true)) := by
  refine ⟨p_optimal_and_automatable_makes_all_systems_weaklyAutomatable hPOpt hAuto, ?_⟩
  intro P
  obtain ⟨_, sep, _, hInP, hA, hB⟩ :=
    p_optimal_and_automatable_separates_disjoint_np_pair hPOpt hAuto P
  exact ⟨sep, hInP, hA, hB⟩

end POptimalBridge

end PNP.ProofAutomatabilityCore
