/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.Ring
import PNP.ClockedStage2eRefutationsAndCatalyticCore

/-!
# Lossy Catalytic Compression (`FMST '25`) and Unconditional `CNL ⊆ ZPP` (`BKLS '16`)

This module completes the uniform `ZPP` simulation of nondeterministic catalytic logspace on
`ClockedNDCatTM` (`BKLS '16`) and repairs the Folkertsma–Mertz–Speelman–Tupker lossy catalytic
compression hierarchy (`FMST '25`, `doi:10.4230/LIPIcs.ITCS.2025.50`) on step-local
single-bit-head `ClockedCatSliceTM` and `ClockedCatTM` machines:

1. **Bounded-DFS `ClockedInCNL_Graph ⊆ ClockedInZPP` (`Section 1`):**
   - Compiles any `P : ClockedNDCatTM` transition table and step relation directly into the pure
     functional `CorePolyTimeFn` fragment (hence physical clocked `BinaryMachine` transducers via
     `corePolyTimeFn_iff_bmPolyTimeFn`).
   - Executes deterministic stack-based bounded DFS up to node budget `2 * P.cleanBound n` on the
     `(CleanCatCfg, CatTape)` basin seeded by the random tape `τ`, establishing zero-error
     soundness and strict majority success via `BKLS16.good_tapes_strict_majority`.
2. **Step-Local `FMST '25` Lossy Catalytic Compression (`Section 2`):**
   - Establishes `t = 0` single-head blindness (`clocked_fmst25_t0_blindness`), the sharp
     `s = 1` clean-bit parity obstruction (`clocked_fmst25_s1_sharp_obstruction`), and explicit
     `s = 2` parity decidability (`clocked_fmst25_s2_parity_decidable`).
   - Proves step-local `ClockedInLCSPACE ⊆ ClockedInCSPACE` (`clocked_fmst25_lcspace_subset_cspace`)
     via single-bit `catHead` Vandermonde moment sweeps and bounded tuple recovery over `ZMod p`.
   - Proves step-local `[2^r - 1, 2^r - 1 - r, 3]` Hamming-block compression from single-bit
     workhead `ClockedCatTM` to lossy `ClockedCatSliceTM` (`clocked_fmst25_hamming_block_compression`)
     and constant-error equivalence `ClockedInLossyCLSlice e L ↔ ClockedInCLSlice L`.
-/

set_option autoImplicit false

namespace PNP.ClockedFMST25LossyCompressionRepair

open scoped BigOperators
open PNP.BKLS16CatalyticNondetAndHierarchyCore
open PNP.FMST25LossyCatalyticCompressionCore
open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.ClockedStage2eRefutationsAndCatalyticCore

private abbrev Word := List Bool

/-! ## Section 1: Constructive Clocked `CNL ⊆ ZPP` via Bounded `CorePolyTimeFn` DFS -/

section ClockedBKLS16ZPP

private theorem core_fst_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => fstWord (f x)) :=
  core_comp core_fst hf

private theorem core_snd_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => sndWord (f x)) :=
  core_comp core_snd hf

private theorem core_tailW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).tail) :=
  core_comp core_tailW hf

private theorem core_consBit_of {f : Word → Word} (hf : CorePolyTimeFn f) (b : Bool) :
    CorePolyTimeFn (fun x => b :: f x) :=
  core_comp (core_consBit b) hf

private theorem core_headBit_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

private theorem core_isNil_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).isEmpty]) :=
  core_comp core_isNil hf

private theorem core_reverseW : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let revStep : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hs : CorePolyTimeFn (fun p => revStep ((fstWord p).headD false)
      (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_iteBool (core_eq (core_headBit_of hrem) (core_const [true]))
          (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [revStep]
      cases hrem_v : fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hs
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩) (fun u _ acc ⟨rem, out, ha, hl⟩ => by
      subst ha
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [revStep], hl⟩
      | cons b rs => exact ⟨rs, b :: out, by simp [revStep], by simp at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => revStep b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs
    induction xs with
    | nil => intro rem out u h; cases rem with
        | nil => rfl | cons _ _ => simp at h
    | cons _ xs ih => intro rem out u h; cases rem with
        | nil => simp at h
        | cons b rs =>
            simp only [List.foldl_cons, revStep, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
            rw [ih rs (b :: out) u (Nat.succ.inj h)]
            simp [List.append_assoc]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa [sndWord_pairWord] using congrArg sndWord (hfold x x [] x rfl)

private theorem core_reverse_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).reverse) :=
  core_comp core_reverseW hf

private theorem core_unaryLt :
    CorePolyTimeFn (fun z => [(fstWord z).length < (sndWord z).length]) := by
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  have hfold : CorePolyTimeFn
      (fun z => (fstWord z).foldl (fun a b => step b a z) (sndWord z)) :=
    core_loopBits_bounded core_fst core_snd hstep (fun z acc => acc.length ≤ z.length) 1 1
      (fun z => sndWord_length_le z)
      (fun z _ acc h => ⟨le_trans h (Nat.le_trans (Nat.le_succ _) (by rw [Nat.one_mul, Nat.pow_one])),
        by dsimp [step]; exact le_trans (by simp) h⟩)
  have hfold_eq : ∀ (a b u : Word), a.foldl (fun acc _ => acc.tail) b = b.drop a.length := by
    intro a
    induction a with
    | nil => intro b u; simp
    | cons _ as ih =>
        intro b u
        simp only [List.foldl_cons, List.length_cons, ih b.tail u, List.drop_tail]
  refine (core_iteBool (core_isNil_of hfold) (core_const [false]) (core_const [true])).of_eq
    fun z => ?_
  have hres := hfold_eq (fstWord z) (sndWord z) z
  dsimp only [step] at hres ⊢
  rw [hres]
  by_cases hlt : (fstWord z).length < (sndWord z).length
  · have hne : ((sndWord z).drop (fstWord z).length).isEmpty = false := by
      simp [List.drop_eq_nil_iff]; omega
    simp [hlt, hne]
  · have he : ((sndWord z).drop (fstWord z).length).isEmpty = true := by
      simp [List.drop_eq_nil_iff]; omega
    simp [hlt, he]

private theorem core_unaryLt_of {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [(f x).length < (g x).length]) :=
  (core_comp core_unaryLt (core_pair hf hg)).of_eq fun x => by
    simp [fstWord_pairWord, sndWord_pairWord]

private theorem core_maxOneW_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => if (f x).isEmpty then [true] else f x) :=
  (core_iteBool (core_isNil_of hf) (core_const [true]) hf).of_eq fun x => by
    cases (f x).isEmpty <;> simp

private theorem core_takeW :
    CorePolyTimeFn (fun z => (fstWord z).take (sndWord z).length) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hs : CorePolyTimeFn (fun p => step ((fstWord p).headD false)
      (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_iteBool (core_eq (core_headBit_of hrem) (core_const [true]))
          (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases hrem_v : fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_snd (core_pair core_fst (core_const [])) hs
    (fun z acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (fstWord z).length) 3 1
    (fun z => ⟨fstWord z, [], rfl, Nat.add_zero _⟩) (fun z _ acc ⟨rem, out, ha, hl⟩ => by
      subst ha
      have hf := fstWord_length_le z
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step], hl⟩
      | cons b rs => exact ⟨rs, b :: out, by simp [step], by simp at hl ⊢; omega⟩)
  have hfold : ∀ (ks rem out u : Word),
      ks.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord (rem.drop ks.length) ((rem.take ks.length).reverse ++ out) := by
    intro ks
    induction ks with
    | nil => intro rem out u; simp
    | cons _ ks ih =>
        intro rem out u
        cases rem with
        | nil =>
            simp only [List.foldl_cons, step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte,
              ih [] out u, List.drop_nil, List.take_nil, List.reverse_nil, List.nil_append]
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, ih rs (b :: out) u]
            simp [List.drop_succ_cons, List.take_succ_cons, List.append_assoc]
  exact (core_reverse_of (core_snd_of hloop)).of_eq fun z => by
    simp only [hfold (sndWord z) (fstWord z) [] z, sndWord_pairWord, List.append_nil,
      List.reverse_reverse]

private theorem core_take_of {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => (f x).take (g x).length) :=
  (core_comp core_takeW (core_pair hf hg)).of_eq fun x => by
    simp [fstWord_pairWord, sndWord_pairWord]

private theorem le_two_pow_local : ∀ k : Nat, k ≤ 2 ^ k
  | 0 => Nat.zero_le _
  | k + 1 => by
      have ih := le_two_pow_local k
      have h1 := Nat.one_le_two_pow (n := k)
      rw [Nat.pow_succ]; omega

private theorem lt_two_pow_of_ne_zero_local : ∀ {k : Nat}, k ≠ 0 → k < 2 ^ k
  | 0, h => absurd rfl h
  | 1, _ => by decide
  | k + 2, _ => by
      have ih := lt_two_pow_of_ne_zero_local (by omega : k + 1 ≠ 0)
      rw [Nat.pow_succ]; omega

private theorem clog2_le_self_local (m : Nat) : Nat.clog 2 m ≤ m :=
  (Nat.clog_le_iff_le_pow (by omega)).mpr (le_two_pow_local m)

private theorem core_clog2_pow2 :
    CorePolyTimeFn (fun x : Word =>
      pairWord (List.replicate (Nat.clog 2 (x.length + 2)) true)
        (List.replicate (2 ^ Nat.clog 2 (x.length + 2)) true)) := by
  let step : Bool → Word → Word → Word := fun _ acc x =>
    let k := fstWord acc
    let p := sndWord acc
    if p.length < x.length + 2 then pairWord (true :: k) (p ++ p) else acc
  have hacc := core_fst_of core_snd
  have hx := core_snd_of core_snd
  have hk := core_fst_of hacc
  have hp := core_snd_of hacc
  have hcond := core_unaryLt_of hp (core_consBit_of (core_consBit_of hx true) true)
  have hstep : CorePolyTimeFn (fun p => step ((fstWord p).headD false)
      (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool hcond (core_pair (core_consBit_of hk true) (core_append hp hp)) hacc).of_eq
      fun p => by
        dsimp only [step]
        by_cases h : (sndWord (fstWord (sndWord p))).length < (sndWord (sndWord p)).length + 2 <;>
          simp [h]
  have hloop := core_loopBits_bounded (core_consBit_of (core_consBit_of core_id true) true)
    (core_const (pairWord [] [true])) hstep
    (fun x acc => ∃ k p : Nat,
      acc = pairWord (List.replicate k true) (List.replicate p true) ∧
      p = 2 ^ k ∧ p ≤ 2 * (x.length + 1) ∧ k ≤ x.length + 2)
    12 1
    (fun x => ⟨0, 1, rfl, rfl, by omega, by omega⟩)
    (fun x _ acc ⟨k, p, ha, hp2, hple, hkle⟩ => by
      subst ha
      have hkp : k ≤ 2 ^ k := le_two_pow_local k
      have hlen_le : (pairWord (List.replicate k true) (List.replicate p true)).length ≤
          12 * (x.length + 1) ^ 1 := by
        rw [pairWord_length, List.length_replicate, List.length_replicate, Nat.pow_one]
        omega
      refine ⟨hlen_le, ?_⟩
      dsimp only [step, fstWord_pairWord, sndWord_pairWord, List.length_replicate]
      by_cases hlt : p < x.length + 2
      · have hrep : List.replicate p true ++ List.replicate p true = List.replicate (2 * p) true := by
          rw [← List.replicate_add]; congr 1; omega
        refine ⟨k + 1, 2 * p, ?_, ?_, by omega, ?_⟩
        · simp [hlt, hrep]; rfl
        · rw [hp2, pow_succ']
        · have hk1 : k + 1 ≤ 2 ^ k := by
            by_cases hk0 : k = 0
            · subst hk0; simp
            · have hlt' := lt_two_pow_of_ne_zero_local hk0
              omega
          omega
      · simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate, ite_eq_right hlt]
        exact ⟨k, p, rfl, hp2, hple, hkle⟩)
  have hfold_spec : ∀ (xs x : Word) (k : Nat),
      xs.foldl (fun a b => step b a x)
        (pairWord (List.replicate k true) (List.replicate (2 ^ k) true)) =
        let add := if 2 ^ k < x.length + 2 then min xs.length (Nat.clog 2 (x.length + 2) - k) else 0
        pairWord (List.replicate (k + add) true) (List.replicate (2 ^ (k + add)) true) := by
    intro xs
    induction xs with
    | nil => intro x k; simp
    | cons _ xs ih =>
        intro x k
        simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
          List.length_replicate]
        by_cases hlt : 2 ^ k < x.length + 2
        · have hrep : List.replicate (2 ^ k) true ++ List.replicate (2 ^ k) true =
              List.replicate (2 ^ (k + 1)) true := by
            rw [← List.replicate_add, pow_succ']; congr 1; omega
          have hcons : true :: List.replicate k true = List.replicate (k + 1) true := rfl
          simp only [hlt, ↓reduceIte, hrep, hcons]
          rw [ih x (k + 1)]
          have hk_lt : k < Nat.clog 2 (x.length + 2) := by
            rw [Nat.lt_clog_iff_pow_lt (by omega)]; exact hlt
          by_cases hlt1 : 2 ^ (k + 1) < x.length + 2
          · have hk1_lt : k + 1 < Nat.clog 2 (x.length + 2) := by
              rw [Nat.lt_clog_iff_pow_lt (by omega)]; exact hlt1
            simp only [hlt1, ↓reduceIte]
            have heq : k + 1 + min xs.length (Nat.clog 2 (x.length + 2) - (k + 1)) =
                k + min (xs.length + 1) (Nat.clog 2 (x.length + 2) - k) := by omega
            rw [List.length_cons, heq]
          · have hclog_eq : Nat.clog 2 (x.length + 2) = k + 1 := by
              have hle1 : Nat.clog 2 (x.length + 2) ≤ k + 1 :=
                Nat.clog_le_iff_le_pow (by omega) |>.mpr (by omega)
              omega
            simp only [hlt1, ↓reduceIte, hclog_eq, Nat.add_sub_cancel_left]
            simp [List.length_cons]
        · rw [ite_eq_right hlt]
          have h0 : 0 = min (xs.length + 1) (if 2 ^ k < x.length + 2 then
              Nat.clog 2 (x.length + 2) - k else 0) := by simp [hlt]
          simpa [hlt] using ih x k
  refine hloop.of_eq fun x => ?_
  have h1 : (2 ^ 0 : Nat) < x.length + 2 := by omega
  have hclog_le : Nat.clog 2 (x.length + 2) ≤ x.length + 2 := clog2_le_self_local _
  have hres := hfold_spec (true :: true :: x) x 0
  simp only [h1, ↓reduceIte, List.length_cons, Nat.sub_zero, Nat.zero_add] at hres
  have hmin : min (x.length + 2) (Nat.clog 2 (x.length + 2)) = Nat.clog 2 (x.length + 2) := by omega
  rw [hmin] at hres
  exact hres

private theorem core_unaryRep {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (f x).length true) :=
  (core_unaryLenMul hf (core_const [true])).of_eq fun x => by
    simp

private theorem core_unaryRepMulConst (c : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (c * (f x).length) true) := by
  induction c with
  | zero => exact (core_const []).of_eq fun _ => by simp
  | succ c ih =>
      exact (core_append (core_unaryRep hf) ih).of_eq fun x => by
        rw [← List.replicate_add]; congr 1; ring

private theorem core_unaryLenPow (e : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate ((f x).length ^ e) true) := by
  induction e with
  | zero => exact (core_const [true]).of_eq fun _ => by simp
  | succ e ih =>
      exact (core_unaryLenMul ih (core_unaryRep hf)).of_eq fun x => by
        simp [pow_succ]

private theorem false_cons_replicate_comm (k : Nat) (out : Word) :
    List.replicate k false ++ false :: out = false :: (List.replicate k false ++ out) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem core_repeatFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (f x).length false) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let out := sndWord acc
    if rem.isEmpty then acc else pairWord rem.tail (false :: out)
  have hacc := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hs : CorePolyTimeFn (fun p => step ((fstWord p).headD false)
      (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem) (core_consBit_of hout false))).of_eq fun p => by
      dsimp only [step]
  rcases hf with ⟨wf⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hloop := core_loopBits_bounded hf' (core_pair hf' (core_const [])) hs
    (fun u acc => ∃ rem out : Word,
      acc = pairWord rem out ∧ rem.length + out.length = (f u).length)
    (2 * wf.coeff + 2) wf.deg
    (fun u => ⟨f u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, ha, hl⟩ => by
      subst ha
      have hlen := wf.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := nat_pow_pos (Nat.succ_pos _) wf.deg
      have h2 : rem.length + out.length ≤ wf.coeff * (u.length + 1) ^ wf.deg := hl ▸ hlen
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]
        omega
      · cases rem with
        | nil => exact ⟨[], out, by simp [step], hl⟩
        | cons _ rs =>
            simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            exact ⟨rs, false :: out, rfl, by simp at hl ⊢; omega⟩)
  have hf_eq : ∀ (xs rem out u : Word), xs.length = rem.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord [] (List.replicate rem.length false ++ out) := by
    intro xs
    induction xs with
    | nil =>
        intro rem out u hl
        cases rem with
        | nil => rfl
        | cons _ _ => simp at hl
    | cons _ xs ih =>
        intro rem out u hl
        cases rem with
        | nil => simp at hl
        | cons _ rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
            rw [ih rs (false :: out) u (Nat.succ.inj (by simpa using hl))]
            simp only [List.length_cons, List.replicate_succ, false_cons_replicate_comm,
              List.cons_append]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa [sndWord_pairWord] using congrArg sndWord (hf_eq (f x) (f x) [] x rfl)

private theorem core_sBoundW (P : ClockedNDCatTM) :
    CorePolyTimeFn (fun x => List.replicate (P.sBound x.length) true) := by
  have hlog : CorePolyTimeFn (fun x => List.replicate (Nat.clog 2 (x.length + 2)) true) :=
    (core_fst_of core_clog2_pow2).of_eq fun x => fstWord_pairWord _ _
  exact (core_append (core_unaryRepMulConst P.sCoeff hlog)
    (core_const (List.replicate P.sAdd true))).of_eq fun x => by
    rw [← List.replicate_add]
    simp [ClockedNDCatTM.sBound]

private theorem core_twoPowSBoundW (P : ClockedNDCatTM) :
    CorePolyTimeFn (fun x => List.replicate (2 ^ P.sBound x.length) true) := by
  have h2clog : CorePolyTimeFn (fun x => List.replicate (2 ^ Nat.clog 2 (x.length + 2)) true) :=
    (core_snd_of core_clog2_pow2).of_eq fun x => sndWord_pairWord _ _
  exact (core_unaryRepMulConst (2 ^ P.sAdd) (core_unaryLenPow P.sCoeff h2clog)).of_eq fun x => by
    congr 1
    simp only [ClockedNDCatTM.sBound, pow_add, pow_mul, List.length_replicate]
    ring

private theorem core_cBoundW (P : ClockedNDCatTM) :
    CorePolyTimeFn (fun x => List.replicate (P.cBound x.length) true) := by
  have hx2 : CorePolyTimeFn (fun x : Word => true :: true :: x) :=
    core_consBit_of (core_consBit_of core_id true) true
  exact (core_unaryRepMulConst P.cCoeff (core_unaryLenPow P.cDeg hx2)).of_eq fun x => by
    simp [ClockedNDCatTM.cBound]

private theorem core_cleanBoundW (P : ClockedNDCatTM) :
    CorePolyTimeFn (fun x => List.replicate (P.cleanBound x.length) true) := by
  have hx2 : CorePolyTimeFn (fun x : Word => true :: true :: x) :=
    core_consBit_of (core_consBit_of core_id true) true
  have hsmax : CorePolyTimeFn (fun x => List.replicate (max (P.sBound x.length) 1) true) :=
    (core_maxOneW_of (core_sBoundW P)).of_eq fun x => by
      by_cases hs : P.sBound x.length = 0 <;> simp [hs, Nat.one_le_iff_ne_zero]
  have hcmax : CorePolyTimeFn (fun x => List.replicate (max (P.cBound x.length) 1) true) :=
    (core_maxOneW_of (core_cBoundW P)).of_eq fun x => by
      by_cases hc : P.cBound x.length = 0 <;> simp [hc, Nat.one_le_iff_ne_zero]
  have hp1 := core_unaryLenMul hx2 hsmax
  have hp2 := core_unaryLenMul hp1 hcmax
  have hp3 := core_unaryLenMul hp2 (core_twoPowSBoundW P)
  exact (core_unaryRepMulConst P.numStates hp3).of_eq fun x => by
    congr 1
    simp only [ClockedNDCatTM.cleanBound, List.length_replicate, List.length_cons]
    ring

private theorem core_readBitAtW :
    CorePolyTimeFn (fun z => [(fstWord z).getD (sndWord z).length false]) := by
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  have hfold : CorePolyTimeFn
      (fun z => (sndWord z).foldl (fun a b => step b a z) (fstWord z)) :=
    core_loopBits_bounded core_snd core_fst hstep (fun z acc => acc.length ≤ z.length) 1 1
      (fun z => fstWord_length_le z)
      (fun z _ acc h => ⟨le_trans h (Nat.le_trans (Nat.le_succ _) (by rw [Nat.one_mul, Nat.pow_one])),
        by dsimp [step]; exact le_trans (by simp) h⟩)
  have hfold_eq : ∀ (pos w u : Word), pos.foldl (fun acc _ => acc.tail) w = w.drop pos.length := by
    intro pos
    induction pos with
    | nil => intro w u; simp
    | cons _ ps ih => intro w u; simp only [List.foldl_cons, List.length_cons, ih w.tail u, List.drop_tail]
  refine (core_iteBool (core_eq (core_headBit_of hfold) (core_const [true]))
    (core_const [true]) (core_const [false])).of_eq fun z => ?_
  have hres := hfold_eq (sndWord z) (fstWord z) z
  let a := fstWord z
  let n := (sndWord z).length
  let d := a.drop n
  have hd_eq : a.drop n = d := rfl
  have hidx : a[n]? = d[0]? := by
    simp [d, List.getElem?_drop]
  have hfold_val : (sndWord z).foldl (fun a _ => a.tail) a = d := by
    simpa [step] using hres.trans hd_eq
  rw [hfold_val, List.getD_eq_getElem?_getD, hidx]
  cases d with
  | nil => rfl
  | cons b _ => cases b <;> rfl

private theorem core_readBitAt_of {ft fp : Word → Word}
    (hft : CorePolyTimeFn ft) (hfp : CorePolyTimeFn fp) :
    CorePolyTimeFn (fun x => [(ft x).getD (fp x).length false]) :=
  (core_comp core_readBitAtW (core_pair hft hfp)).of_eq fun x => by
    simp [fstWord_pairWord, sndWord_pairWord]

private def writeListAt : List Bool → Nat → Bool → List Bool
  | [], _, _ => []
  | _ :: as, 0, b => b :: as
  | a :: as, k + 1, b => a :: writeListAt as k b

private theorem writeListAt_length : ∀ (xs : List Bool) (k : Nat) (b : Bool),
    (writeListAt xs k b).length = xs.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: as, k + 1, b => by simp [writeListAt, writeListAt_length as k b]

private theorem writeListAt_getElem : ∀ (xs : List Bool) (k : Nat) (b : Bool) (i : Nat)
    (hi : i < xs.length) (hwi : i < (writeListAt xs k b).length),
    let ys := writeListAt xs k b
    ys[i]'hwi = if i = k then b else xs[i]
  | [], _, _, i, hi, _ => by simp at hi
  | a :: as, 0, b, 0, _, _ => rfl
  | a :: as, 0, b, i + 1, _, _ => rfl
  | a :: as, k + 1, b, 0, _, _ => rfl
  | a :: as, k + 1, b, i + 1, hi, hwi => by
      simpa only [writeListAt, List.getElem_cons_succ, Nat.succ.injEq] using
        writeListAt_getElem as k b i (Nat.succ_lt_succ_iff.mp hi) (Nat.succ_lt_succ_iff.mp hwi)

private theorem writeListAt_map_finRange (L : Nat) (f : Fin L → Bool)
    (pos : Fin (max L 1)) (b : Bool) :
    writeListAt ((List.finRange L).map f) pos.val b =
      (List.finRange L).map (writeTapeBit f pos b) := by
  refine List.ext_getElem (by simp [writeListAt_length]) fun i h1 h2 => ?_
  have hiL : i < L := by simpa using h2
  have h1' : i < ((List.finRange L).map f).length := by simpa using h2
  rw [writeListAt_getElem ((List.finRange L).map f) pos.val b i h1' h1]
  simp only [List.getElem_map, List.getElem_finRange, writeTapeBit]
  by_cases hik : i = pos.val
  · simp [hik]
  · simp [hik]

private theorem readListAt_map_finRange (L : Nat) (f : Fin L → Bool) (pos : Fin (max L 1)) :
    ((List.finRange L).map f).getD pos.val false = readTapeBit f pos := by
  unfold readTapeBit
  rw [List.getD_eq_getElem?_getD]
  by_cases hL : pos.val < L
  · simp [hL]
  · simp [hL]

private theorem core_writeBitAtW :
    CorePolyTimeFn (fun z =>
      writeListAt (fstWord z) (fstWord (sndWord z)).length ((sndWord (sndWord z)).headD false)) := by
  let step : Bool → Word → Word → Word := fun _ acc z =>
    let remTape := fstWord acc
    let tailSt := sndWord acc
    let outRev := fstWord tailSt
    let st := sndWord tailSt
    let done := fstWord st
    let remPos := sndWord st
    let newBit := (sndWord (sndWord z)).headD false
    if remTape.isEmpty then acc
    else
      let bit := remTape.headD false
      if done.isEmpty then
        if remPos.isEmpty then pairWord remTape.tail (pairWord (newBit :: outRev) (pairWord [true] []))
        else pairWord remTape.tail (pairWord (bit :: outRev) (pairWord [] remPos.tail))
      else pairWord remTape.tail (pairWord (bit :: outRev) st)
  have hacc := core_fst_of core_snd
  have hz := core_snd_of core_snd
  have hremT := core_fst_of hacc
  have htail := core_snd_of hacc
  have hout := core_fst_of htail
  have hst := core_snd_of htail
  have hdone := core_fst_of hst
  have hremP := core_snd_of hst
  have hbit := core_headBit_of hremT
  have hnewBit := core_headBit_of (core_snd_of (core_snd_of hz))
  have hconsBit : CorePolyTimeFn
      (fun p => ((fstWord (fstWord (sndWord p))).headD false) ::
        fstWord (sndWord (fstWord (sndWord p)))) :=
    (core_iteBool (core_eq hbit (core_const [true])) (core_consBit_of hout true)
      (core_consBit_of hout false)).of_eq fun p => by
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hconsNew : CorePolyTimeFn
      (fun p => ((sndWord (sndWord (sndWord (sndWord p)))).headD false) ::
        fstWord (sndWord (fstWord (sndWord p)))) :=
    (core_iteBool (core_eq hnewBit (core_const [true])) (core_consBit_of hout true)
      (core_consBit_of hout false)).of_eq fun p => by
      cases sndWord (sndWord (sndWord (sndWord p))) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hs : CorePolyTimeFn (fun p => step ((fstWord p).headD false)
      (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hremT) hacc
      (core_pair (core_tailW_of hremT)
        (core_iteBool (core_isNil_of hdone)
          (core_iteBool (core_isNil_of hremP)
            (core_pair hconsNew (core_const (pairWord [true] [])))
            (core_pair hconsBit (core_pair (core_const []) (core_tailW_of hremP))))
          (core_pair hconsBit hst)))).of_eq fun p => by
      dsimp only [step]
      cases (fstWord (fstWord (sndWord p))).isEmpty <;>
        cases (fstWord (sndWord (sndWord (fstWord (sndWord p))))).isEmpty <;>
        cases (sndWord (sndWord (sndWord (fstWord (sndWord p))))).isEmpty <;> rfl
  have hloop := core_loopBits_bounded core_fst
    (core_pair core_fst (core_pair (core_const []) (core_pair (core_const []) (core_comp core_fst core_snd))))
    hs
    (fun z acc => ∃ remT outRev done remPos,
      acc = pairWord remT (pairWord outRev (pairWord done remPos)) ∧
      remT.length + outRev.length = (fstWord z).length ∧
      done.length ≤ 1 ∧ remPos.length ≤ (fstWord (sndWord z)).length)
    14 1
    (fun z => ⟨fstWord z, [], [], fstWord (sndWord z), rfl, Nat.add_zero _, Nat.zero_le _, le_rfl⟩)
    (fun z _ acc ⟨remT, outRev, done, remPos, ha, hsum, hd, hr⟩ => by
      subst ha
      have hf := fstWord_length_le z
      have hpos := (fstWord_length_le (sndWord z)).trans (sndWord_length_le z)
      have hlen : (pairWord remT (pairWord outRev (pairWord done remPos))).length ≤
          14 * (z.length + 1) ^ 1 := by
        simp only [pairWord_length, Nat.pow_one]
        omega
      refine ⟨hlen, ?_⟩
      simp only [step, fstWord_pairWord, sndWord_pairWord]
      cases remT with
      | nil => exact ⟨[], outRev, done, remPos, rfl, hsum, hd, hr⟩
      | cons b rs =>
          by_cases hdn : done.isEmpty = true
          · by_cases hrp : remPos.isEmpty = true
            · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hdn, hrp,
                List.tail_cons]
              exact ⟨rs, (sndWord (sndWord z)).headD false :: outRev, [true], [], rfl,
                by simp at hsum ⊢; omega, le_rfl, Nat.zero_le _⟩
            · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hdn, hrp,
                List.tail_cons, List.headD_cons]
              exact ⟨rs, b :: outRev, [], remPos.tail, rfl,
                by simp at hsum ⊢; omega, Nat.zero_le _, le_trans (by simp) hr⟩
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hdn, List.tail_cons,
              List.headD_cons]
            exact ⟨rs, b :: outRev, done, remPos, rfl, by simp at hsum ⊢; omega, hd, hr⟩)
  have hfold_done : ∀ (xs remT outRev remPos z : Word),
      xs.foldl (fun a b => step b a z)
        (pairWord remT (pairWord outRev (pairWord [true] remPos))) =
        pairWord (remT.drop xs.length)
          (pairWord ((remT.take xs.length).reverse ++ outRev) (pairWord [true] remPos)) := by
    intro xs
    induction xs with
    | nil => intro _ _ _ _; simp
    | cons _ xs ih =>
        intro remT outRev remPos z
        cases remT with
        | nil =>
            simp only [List.foldl_cons, step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte,
              ih [] outRev remPos z, List.drop_nil, List.take_nil, List.reverse_nil, List.nil_append]
        | cons b rs =>
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons,
              ih rs (b :: outRev) remPos z, List.length_cons, List.drop_succ_cons,
              List.take_succ_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
  have hfold_spec : ∀ (xs remT outRev remPos z : Word),
      xs.length = remT.length →
      fstWord (sndWord (xs.foldl (fun a b => step b a z)
        (pairWord remT (pairWord outRev (pairWord [] remPos))))) =
        (writeListAt remT remPos.length ((sndWord (sndWord z)).headD false)).reverse ++ outRev := by
    intro xs
    induction xs with
    | nil =>
        intro remT outRev remPos z hl
        cases remT with
        | nil => simp [writeListAt]
        | cons _ _ => simp at hl
    | cons _ xs ih =>
        intro remT outRev remPos z hl
        cases remT with
        | nil => simp at hl
        | cons b rs =>
            have hl' : xs.length = rs.length := Nat.succ.inj (by simpa using hl)
            simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord,
              List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
              List.tail_cons, List.headD_cons]
            cases remPos with
            | nil =>
                simp only [List.isEmpty_nil, ↓reduceIte]
                rw [hfold_done xs rs ((sndWord (sndWord z)).headD false :: outRev) [] z,
                  sndWord_pairWord, fstWord_pairWord, hl', List.take_length]
                simp [writeListAt, List.reverse_cons]
            | cons p ps =>
                simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
                rw [ih rs (b :: outRev) ps z hl']
                simp [writeListAt, List.append_assoc]
  exact (core_reverse_of (core_fst_of (core_snd_of hloop))).of_eq fun z => by
    have h := hfold_spec (fstWord z) (fstWord z) [] (fstWord (sndWord z)) z rfl
    rw [h]
    simp [List.append_nil, List.reverse_reverse]

private theorem core_writeBitAt_of {ft fp fb : Word → Word}
    (hft : CorePolyTimeFn ft) (hfp : CorePolyTimeFn fp) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => writeListAt (ft x) (fp x).length ((fb x).headD false)) :=
  (core_comp core_writeBitAtW (core_pair hft (core_pair hfp hfb))).of_eq fun x => by
    simp [fstWord_pairWord, sndWord_pairWord]

private def symCodeW : TapeSym → Word
  | .leftEnd => []
  | .bit false => [false]
  | .bit true => [true]
  | .rightEnd => [true, true]

private theorem symCodeW_injective : Function.Injective symCodeW := by
  intro a b h
  cases a with
  | leftEnd => cases b with | leftEnd => rfl | bit c => cases c <;> cases h | rightEnd => cases h
  | bit a' =>
      cases a' <;> cases b with
      | leftEnd => cases h
      | bit b' => cases b' <;> first | exact rfl | exact absurd h (by decide)
      | rightEnd => cases h
  | rightEnd => cases b with | leftEnd => cases h | bit c => cases c <;> cases h | rightEnd => rfl

private def readInputSymW (x inHW : Word) : Word :=
  if inHW.isEmpty then []
  else
    let r := inHW.tail.foldl (fun a _ => a.tail) x
    if r.isEmpty then [true, true]
    else match r with | [] => [] | b :: _ => [b]

private theorem readInputSymW_spec (x : Word) (pos : Nat) :
    readInputSymW x (List.replicate pos true) = symCodeW (readInput x pos) := by
  have hdrop : ∀ (a w : Word), a.foldl (fun rem _ => rem.tail) w = w.drop a.length := by
    intro a
    induction a with
    | nil => intro _; simp
    | cons _ as ih => intro w; simp only [List.foldl_cons, List.length_cons, ih w.tail, List.drop_tail]
  cases pos with
  | zero => simp [readInputSymW, readInput, symCodeW]
  | succ k =>
      simp only [readInputSymW, List.replicate_succ, List.isEmpty_cons, Bool.false_eq_true,
        ↓reduceIte, List.tail_cons, hdrop, List.length_replicate, readInput]
      by_cases hk : k + 1 ≤ x.length
      · have hlt : k < x.length := by omega
        have hdrop_ne : (x.drop k).isEmpty = false := by
          simp [List.drop_eq_nil_iff]; omega
        let dk := x.drop k
        cases hcons : dk with
        | nil => simp [dk, hcons] at hdrop_ne
        | cons b tail' =>
            have hget0 : dk[0]? = some b := by simp [hcons]
            have hdk : dk[0]? = x[k]? := by simp [dk, List.getElem?_drop]
            have hx : x[k]? = some b := hdk.symm.trans hget0
            have hdrop_eq : x.drop k = b :: tail' := hcons
            simp [hdrop_eq, hx, symCodeW]
            cases b <;> rfl
      · have hge : x.length ≤ k := by omega
        have hdrop_nil : x.drop k = [] := List.drop_eq_nil_iff.mpr hge
        have hnone : x[k]? = none := List.getElem?_eq_none hge
        simp [hge, hdrop_nil, symCodeW]

private theorem core_readInputSymW {fx fpos : Word → Word}
    (hx : CorePolyTimeFn fx) (hpos : CorePolyTimeFn fpos) :
    CorePolyTimeFn (fun u => readInputSymW (fx u) (fpos u)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  have hfold : CorePolyTimeFn
      (fun u => (fpos u).tail.foldl (fun a b => step b a u) (fx u)) := by
    rcases hx with ⟨wx⟩
    exact core_loopBits_bounded (core_tailW_of hpos) ⟨wx⟩ hstep
      (fun u acc => acc.length ≤ (fx u).length) wx.coeff wx.deg
      (fun u => le_rfl) (fun u _ acc h => ⟨le_trans h (wx.len_le u), by dsimp [step]; exact le_trans (by simp) h⟩)
  exact (core_iteBool (core_isNil_of hpos) (core_const [])
    (core_iteBool (core_isNil_of hfold) (core_const [true, true]) (core_headBit_of hfold))).of_eq
    fun u => by
      dsimp only [readInputSymW]

private def moveCodeW : HeadMove → Word
  | .left => [false]
  | .stay => []
  | .right => [true]

private def stepBoundedHeadW (boundW posW mvW : Word) : Word :=
  if mvW == [false] then posW.tail
  else if mvW == [true] then (if (posW.length + 1) < boundW.length then true :: posW else posW)
  else posW

private theorem stepBoundedHeadW_spec (L : Nat) (pos : Fin (max L 1)) (mv : HeadMove) :
    stepBoundedHeadW (List.replicate (max L 1) true) (List.replicate pos.val true) (moveCodeW mv) =
      List.replicate (stepBoundedHead L pos mv).val true := by
  cases mv with
  | left =>
      simp only [stepBoundedHeadW, moveCodeW, stepBoundedHead, beq_self_eq_true, ↓reduceIte]
      cases hv : pos.val with
      | zero => rfl
      | succ k => rfl
  | stay =>
      simp [stepBoundedHeadW, moveCodeW, stepBoundedHead]
  | right =>
      simp only [stepBoundedHeadW, moveCodeW, stepBoundedHead, beq_self_eq_true, ↓reduceIte,
        List.length_replicate]
      have hne : ([true] == [false]) = false := rfl
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      split_ifs with hlt <;> simp [List.replicate_succ]

private theorem core_stepBoundedHead_of {fb fp fm : Word → Word}
    (hb : CorePolyTimeFn fb) (hp : CorePolyTimeFn fp) (hm : CorePolyTimeFn fm) :
    CorePolyTimeFn (fun x => stepBoundedHeadW (fb x) (fp x) (fm x)) := by
  have hc1 := core_eq hm (core_const [false])
  have hc2 := core_eq hm (core_const [true])
  have hlt := core_unaryLt_of (core_consBit_of hp true) hb
  exact (core_iteBool hc1 (core_tailW_of hp)
    (core_iteBool hc2 (core_iteBool hlt (core_consBit_of hp true) hp) hp)).of_eq fun x => by
    dsimp only [stepBoundedHeadW]
    by_cases h1 : fm x = [false]
    · simp [h1]
    · have h1b : (fm x == [false]) = false := beq_false_of_ne h1
      by_cases h2 : fm x = [true]
      · simp [h2]
      · have h2b : (fm x == [true]) = false := beq_false_of_ne h2
        simp [h1b, h2b]

private theorem stepInputHeadW_spec (n : Nat) (pos : Fin (n + 2)) (mv : HeadMove) :
    stepBoundedHeadW (List.replicate (n + 2) true) (List.replicate pos.val true) (moveCodeW mv) =
      List.replicate (stepInputHead n pos mv).val true := by
  cases mv with
  | left =>
      simp only [stepBoundedHeadW, moveCodeW, stepInputHead, applyMove, beq_self_eq_true, ↓reduceIte]
      cases pos.val <;> rfl
  | stay =>
      simp [stepBoundedHeadW, moveCodeW, stepInputHead, applyMove]
  | right =>
      have hne : ([true] == [false]) = false := rfl
      simp only [stepBoundedHeadW, moveCodeW, stepInputHead, applyMove, beq_self_eq_true,
        ↓reduceIte, hne, Bool.false_eq_true, List.length_replicate]
      have hle : pos.val ≤ n + 1 := Nat.le_of_lt_succ pos.isLt
      by_cases hlt : pos.val < n + 1
      · have hlt2 : pos.val + 1 < n + 2 := by omega
        simp [hlt, hlt2, List.replicate_succ]
      · have heq : pos.val = n + 1 := by omega
        simp [heq]

private def encTransW {Q : Nat} (t : CatTrans Q) : Word :=
  pairWord (List.replicate t.nextState.val true)
    (pairWord (moveCodeW t.inMove)
      (pairWord [t.writeWork]
        (pairWord (moveCodeW t.workMove)
          (pairWord [t.writeCat] (moveCodeW t.catMove)))))

private def transKeyW {Q : Nat} (q : Fin Q) (sym : TapeSym) (wb cb : Bool) : Word :=
  pairWord (List.replicate q.val true) (pairWord (symCodeW sym) [wb, cb])

private def ndTransEntryW (P : ClockedNDCatTM) (e : Fin P.numStates × TapeSym × Bool × Bool) : Word :=
  let (q, sym, wb, cb) := e
  pairWord (transKeyW q sym wb cb)
    (pairWord [P.halted q, P.branchMode q, P.accept q]
      (pairWord (encTransW (P.delta0 q sym wb cb)) (encTransW (P.delta1 q sym wb cb))))

private def allNDKeys (Q : Nat) : List (Fin Q × TapeSym × Bool × Bool) :=
  (List.finRange Q).flatMap fun q =>
    ([TapeSym.leftEnd, .bit false, .bit true, .rightEnd]).flatMap fun sym =>
      [false, true].flatMap fun wb =>
        [false, true].map fun cb => (q, sym, wb, cb)

private theorem mem_allNDKeys {Q : Nat} (q : Fin Q) (sym : TapeSym) (wb cb : Bool) :
    (q, sym, wb, cb) ∈ allNDKeys Q := by
  simp only [allNDKeys, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
    List.not_mem_nil, or_false, List.mem_map]
  refine ⟨q, sym, ?_, wb, ?_, cb, ?_, rfl⟩
  · cases sym with | leftEnd => simp | bit b => cases b <;> simp | rightEnd => simp
  · cases wb <;> simp
  · cases cb <;> simp

private theorem transKeyW_injective {Q : Nat} :
    Function.Injective (fun e : Fin Q × TapeSym × Bool × Bool => transKeyW e.1 e.2.1 e.2.2.1 e.2.2.2) := by
  rintro ⟨q₁, s₁, w₁, c₁⟩ ⟨q₂, s₂, w₂, c₂⟩ h
  simp only [transKeyW] at h
  have h1 := pairWord_inj.mp h
  have h2 := pairWord_inj.mp h1.2
  have hq : q₁ = q₂ := Fin.ext (by
    have := congrArg List.length h1.1
    simpa using this)
  have hs := symCodeW_injective h2.1
  have hw : w₁ = w₂ := by have := congrArg (·[0]?) h2.2; simpa using this
  have hc : c₁ = c₂ := by have := congrArg (·[1]?) h2.2; simpa using this
  subst hq hs hw hc
  rfl

private def ndTransTableW (P : ClockedNDCatTM) : Word :=
  encodeWordList ((allNDKeys P.numStates).map (ndTransEntryW P))

private def lookupTransW (P : ClockedNDCatTM) (qW symW wbW cbW : Word) : Word :=
  let key := pairWord qW (pairWord symW (wbW ++ cbW))
  (listSearchRaw (fun t it => t == fstWord it) (fun _ it => sndWord it) (ndTransTableW P) key).tail

private theorem lookupTransW_spec (P : ClockedNDCatTM) (q : Fin P.numStates) (sym : TapeSym)
    (wb cb : Bool) :
    lookupTransW P (List.replicate q.val true) (symCodeW sym) [wb] [cb] =
      pairWord [P.halted q, P.branchMode q, P.accept q]
        (pairWord (encTransW (P.delta0 q sym wb cb)) (encTransW (P.delta1 q sym wb cb))) := by
  dsimp only [lookupTransW, ndTransTableW]
  rw [listSearchRaw_spec]
  have hkey_eq : pairWord (List.replicate q.val true) (pairWord (symCodeW sym) ([wb] ++ [cb])) =
      transKeyW q sym wb cb := rfl
  rw [hkey_eq]
  have hfind : ∀ (l : List (Fin P.numStates × TapeSym × Bool × Bool))
      (e₀ : Fin P.numStates × TapeSym × Bool × Bool),
      e₀ ∈ l →
      (l.map (ndTransEntryW P)).find? (fun it => transKeyW e₀.1 e₀.2.1 e₀.2.2.1 e₀.2.2.2 == fstWord it) =
        some (ndTransEntryW P e₀) := by
    intro l e₀ he₀
    induction l with
    | nil => cases he₀
    | cons a as ih =>
        simp only [List.map_cons, List.find?_cons]
        by_cases hhit : (transKeyW e₀.1 e₀.2.1 e₀.2.2.1 e₀.2.2.2 == fstWord (ndTransEntryW P a)) = true
        · have ha_eq : transKeyW e₀.1 e₀.2.1 e₀.2.2.1 e₀.2.2.2 =
              transKeyW a.1 a.2.1 a.2.2.1 a.2.2.2 := by
            simpa [ndTransEntryW, fstWord_pairWord] using beq_iff_eq.mp hhit
          have heq := transKeyW_injective ha_eq
          subst heq
          simp [hhit]
        · have hne : e₀ ≠ a := by
            rintro rfl
            simp [ndTransEntryW, fstWord_pairWord] at hhit
          have hmem : e₀ ∈ as := (List.mem_cons.mp he₀).resolve_left hne
          simp [hhit, ih hmem]
  have hf := hfind (allNDKeys P.numStates) (q, sym, wb, cb) (mem_allNDKeys q sym wb cb)
  rw [hf]
  simp [ndTransEntryW, sndWord_pairWord]

private theorem core_lookupTransW (P : ClockedNDCatTM) {fq fs fw fc : Word → Word}
    (hq : CorePolyTimeFn fq) (hs : CorePolyTimeFn fs) (hw : CorePolyTimeFn fw)
    (hc : CorePolyTimeFn fc) :
    CorePolyTimeFn (fun x => lookupTransW P (fq x) (fs x) (fw x) (fc x)) := by
  have hok : CorePolyTimeFn (fun z => [(fun t it : Word => t == fstWord it) (fstWord z) (sndWord z)]) :=
    core_eq core_fst (core_fst_of core_snd)
  have hans : CorePolyTimeFn (fun z => (fun (_ it : Word) => sndWord it) (fstWord z) (sndWord z)) :=
    core_snd_of core_snd
  have hsearch := core_listSearch (ok := fun t it => t == fstWord it) (ans := fun _ it => sndWord it) hok hans
  have hsearch' : CorePolyTimeFn
      (fun x => listSearchRaw (fun t it => t == fstWord it) (fun _ it => sndWord it)
        (ndTransTableW P) (pairWord (fq x) (pairWord (fs x) (fw x ++ fc x)))) :=
    (core_comp hsearch (core_pair (core_const (ndTransTableW P))
      (core_pair hq (core_pair hs (core_append hw hc))))).of_eq fun x => by
      simp [fstWord_pairWord, sndWord_pairWord]
  exact core_tailW_of hsearch'

private def encNodeW {Q n S C : Nat} (u : CleanCatCfg Q n S C × (Fin C → Bool)) : Word :=
  pairWord (List.replicate u.1.state.val true)
    (pairWord (List.replicate u.1.inHead.val true)
      (pairWord (List.replicate u.1.workHead.val true)
        (pairWord (List.replicate u.1.catHead.val true)
          (pairWord ((List.finRange S).map u.1.workTape) ((List.finRange C).map u.2)))))

private theorem encNodeW_injective {Q n S C : Nat} :
    Function.Injective (encNodeW (Q := Q) (n := n) (S := S) (C := C)) := by
  intro u v h
  simp only [encNodeW] at h
  have h1 := pairWord_inj.mp h
  have h2 := pairWord_inj.mp h1.2
  have h3 := pairWord_inj.mp h2.2
  have h4 := pairWord_inj.mp h3.2
  have h5 := pairWord_inj.mp h4.2
  have hst : u.1.state = v.1.state := Fin.ext (by
    have := congrArg List.length h1.1; simpa using this)
  have hin : u.1.inHead = v.1.inHead := Fin.ext (by
    have := congrArg List.length h2.1; simpa using this)
  have hwh : u.1.workHead = v.1.workHead := Fin.ext (by
    have := congrArg List.length h3.1; simpa using this)
  have hch : u.1.catHead = v.1.catHead := Fin.ext (by
    have := congrArg List.length h4.1; simpa using this)
  have hwt : u.1.workTape = v.1.workTape := by
    funext i
    have hi := congrArg (·[i.val]?) h5.1
    simpa [List.getElem?_map, i.isLt] using hi
  have hct : u.2 = v.2 := by
    funext i
    have hi := congrArg (·[i.val]?) h5.2
    simpa [List.getElem?_map, i.isLt] using hi
  rcases u with ⟨⟨_, _, _, _, _⟩, _⟩
  rcases v with ⟨⟨_, _, _, _, _⟩, _⟩
  simp only [CleanCatCfg.mk.injEq, Prod.mk.injEq]
  exact ⟨⟨hst, hin, hwh, hch, hwt⟩, hct⟩

private def nodeLenBound (P : ClockedNDCatTM) (n : Nat) : Nat :=
  2 * P.numStates + 2 * (n + 1) + 4 * P.sBound n + 3 * P.cBound n + 5

private theorem encNodeW_length_le (P : ClockedNDCatTM) (n : Nat)
    (u : CleanCatCfg P.numStates n (P.sBound n) (P.cBound n) × (Fin (P.cBound n) → Bool)) :
    (encNodeW u).length ≤ nodeLenBound P n := by
  have hs : u.1.state.val ≤ P.numStates := Nat.le_of_lt u.1.state.isLt
  have hi : u.1.inHead.val ≤ n + 1 := Nat.le_of_lt_succ u.1.inHead.isLt
  have hw : u.1.workHead.val ≤ P.sBound n := by
    have := u.1.workHead.isLt
    by_cases h0 : P.sBound n = 0 <;> simp [h0] at this <;> omega
  have hc : u.1.catHead.val ≤ P.cBound n := by
    have := u.1.catHead.isLt
    by_cases h0 : P.cBound n = 0 <;> simp [h0] at this <;> omega
  simp only [encNodeW, pairWord_length, List.length_replicate, List.length_map,
    List.length_finRange, nodeLenBound]
  omega

private def stepNodeByTransW (env node transW : Word) : Word :=
  let x := fstWord env
  let rEnv := sndWord env
  let sW := fstWord rEnv
  let cW := sndWord rEnv
  let r1 := sndWord node
  let inHW := fstWord r1
  let r2 := sndWord r1
  let wHW := fstWord r2
  let r3 := sndWord r2
  let cHW := fstWord r3
  let r4 := sndWord r3
  let wTW := fstWord r4
  let cTW := sndWord r4
  let nqW := fstWord transW
  let t1 := sndWord transW
  let inMv := fstWord t1
  let t2 := sndWord t1
  let wrW := fstWord t2
  let t3 := sndWord t2
  let wMv := fstWord t3
  let t4 := sndWord t3
  let wrC := fstWord t4
  let cMv := sndWord t4
  let inHW' := stepBoundedHeadW (true :: true :: x) inHW inMv
  let wHW' := stepBoundedHeadW (if sW.isEmpty then [true] else sW) wHW wMv
  let cHW' := stepBoundedHeadW (if cW.isEmpty then [true] else cW) cHW cMv
  let wTW' := writeListAt wTW wHW.length (wrW.headD false)
  let cTW' := writeListAt cTW cHW.length (wrC.headD false)
  pairWord nqW (pairWord inHW' (pairWord wHW' (pairWord cHW' (pairWord wTW' cTW'))))

private theorem core_stepNodeByTransW {fe fn ft : Word → Word}
    (he : CorePolyTimeFn fe) (hn : CorePolyTimeFn fn) (ht : CorePolyTimeFn ft) :
    CorePolyTimeFn (fun p => stepNodeByTransW (fe p) (fn p) (ft p)) := by
  have hx := core_fst_of he
  have hrEnv := core_snd_of he
  have hsW := core_fst_of hrEnv
  have hcW := core_snd_of hrEnv
  have hr1 := core_snd_of hn
  have hinHW := core_fst_of hr1
  have hr2 := core_snd_of hr1
  have hwHW := core_fst_of hr2
  have hr3 := core_snd_of hr2
  have hcHW := core_fst_of hr3
  have hr4 := core_snd_of hr3
  have hwTW := core_fst_of hr4
  have hcTW := core_snd_of hr4
  have hnqW := core_fst_of ht
  have ht1 := core_snd_of ht
  have hinMv := core_fst_of ht1
  have ht2 := core_snd_of ht1
  have hwrW := core_fst_of ht2
  have ht3 := core_snd_of ht2
  have hwMv := core_fst_of ht3
  have ht4 := core_snd_of ht3
  have hwrC := core_fst_of ht4
  have hcMv := core_snd_of ht4
  have hinHW' := core_stepBoundedHead_of (core_consBit_of (core_consBit_of hx true) true) hinHW hinMv
  have hwHW' := core_stepBoundedHead_of (core_maxOneW_of hsW) hwHW hwMv
  have hcHW' := core_stepBoundedHead_of (core_maxOneW_of hcW) hcHW hcMv
  have hwTW' := core_writeBitAt_of hwTW hwHW hwrW
  have hcTW' := core_writeBitAt_of hcTW hcHW hwrC
  exact core_pair hnqW (core_pair hinHW' (core_pair hwHW' (core_pair hcHW' (core_pair hwTW' hcTW'))))

private theorem stepBoundedHeadW_eq_of_length_eq {b₁ b₂ p m : Word} (h : b₁.length = b₂.length) :
    stepBoundedHeadW b₁ p m = stepBoundedHeadW b₂ p m := by
  simp only [stepBoundedHeadW, h]

private theorem stepNodeByTransW_spec {Q : Nat} (S C : Nat) (δ : CatDelta Q) (x : Word)
    (u : CleanCatCfg Q x.length S C × (Fin C → Bool)) :
    stepNodeByTransW (pairWord x (pairWord (List.replicate S true) (List.replicate C true)))
      (encNodeW u)
      (encTransW (δ u.1.state (readInput x u.1.inHead.val)
        (readTapeBit u.1.workTape u.1.workHead) (readTapeBit u.2 u.1.catHead))) =
      encNodeW (applyCatDeltaSplit δ x rfl u) := by
  have hsmax : (if (List.replicate S true).isEmpty then [true] else List.replicate S true) =
      List.replicate (max S 1) true := by
    cases S with | zero => rfl | succ k => simp
  have hcmax : (if (List.replicate C true).isEmpty then [true] else List.replicate C true) =
      List.replicate (max C 1) true := by
    cases C with | zero => rfl | succ k => simp
  simp only [stepNodeByTransW, encNodeW, encTransW, fstWord_pairWord, sndWord_pairWord,
    List.headD_cons, hsmax, hcmax, List.length_replicate]
  let tr := δ u.1.state (readInput x u.1.inHead.val)
    (readTapeBit u.1.workTape u.1.workHead) (readTapeBit u.2 u.1.catHead)
  have hin_eq : stepBoundedHeadW (true :: true :: x) (List.replicate u.1.inHead.val true)
      (moveCodeW tr.inMove) =
      stepBoundedHeadW (List.replicate (x.length + 2) true) (List.replicate u.1.inHead.val true)
        (moveCodeW tr.inMove) :=
    stepBoundedHeadW_eq_of_length_eq (by simp)
  have hin := hin_eq.trans (stepInputHeadW_spec x.length u.1.inHead tr.inMove)
  have hwh := stepBoundedHeadW_spec S u.1.workHead tr.workMove
  have hch := stepBoundedHeadW_spec C u.1.catHead tr.catMove
  have hwt := writeListAt_map_finRange S u.1.workTape u.1.workHead tr.writeWork
  have hct := writeListAt_map_finRange C u.2 u.1.catHead tr.writeCat
  rw [hin, hwh, hch, hwt, hct]
  rfl

private def memWordListW (w listW : Word) : Word :=
  (listSearchRaw (fun t it => t == it) (fun _ _ => [true]) listW w).tail

private theorem memWordListW_spec (w : Word) (ws : List Word) :
    memWordListW w (encodeWordList ws) = if w ∈ ws then [true] else [] := by
  dsimp only [memWordListW]
  rw [listSearchRaw_spec]
  by_cases hm : w ∈ ws
  · have hfind : ∀ xs : List Word, w ∈ xs → ∃ a, xs.find? (w == ·) = some a := by
      intro xs
      induction xs with
      | nil => intro hc; cases hc
      | cons x xs ih =>
          intro hmem
          by_cases hx : (w == x) = true
          · exact ⟨x, by simp [hx]⟩
          · have hne : w ≠ x := fun heq => by subst heq; simp at hx
            obtain ⟨b, hb⟩ := ih ((List.mem_cons.mp hmem).resolve_left hne)
            exact ⟨b, by simp [hx, hb]⟩
    obtain ⟨a, ha⟩ := hfind ws hm
    simp [hm, ha]
  · have hnone : ws.find? (w == ·) = none := by
      rw [List.find?_eq_none]
      intro a ha hba
      exact hm ((beq_iff_eq.mp hba) ▸ ha)
    simp [hm, hnone]

private theorem core_memWordListW {fw fl : Word → Word} (hw : CorePolyTimeFn fw) (hl : CorePolyTimeFn fl) :
    CorePolyTimeFn (fun x => memWordListW (fw x) (fl x)) := by
  have hok : CorePolyTimeFn (fun z => [(fun t it : Word => t == it) (fstWord z) (sndWord z)]) :=
    core_eq core_fst core_snd
  have hans : CorePolyTimeFn (fun z => (fun _ _ : Word => [true]) (fstWord z) (sndWord z)) :=
    core_const [true]
  have hsearch := core_listSearch (ok := fun t it => t == it) (ans := fun _ _ => [true]) hok hans
  exact core_tailW_of ((core_comp hsearch (core_pair hl hw)).of_eq fun x => by
    simp [fstWord_pairWord, sndWord_pairWord])

private theorem core_orBool {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [(f x == [true]) || (g x == [true])]) :=
  (core_iteBool (core_eq hf (core_const [true])) (core_const [true])
    (core_iteBool (core_eq hg (core_const [true])) (core_const [true]) (core_const [false]))).of_eq fun x => by
    cases f x == [true] <;> cases g x == [true] <;> rfl

private def dfsPushFreshW (d proc' rest : Word) : Word :=
  if (memWordListW d proc' == [true]) || (memWordListW d rest == [true]) then rest
  else pairWord d rest

private theorem core_dfsPushFreshW {fd fp fr : Word → Word}
    (hd : CorePolyTimeFn fd) (hp : CorePolyTimeFn fp) (hr : CorePolyTimeFn fr) :
    CorePolyTimeFn (fun x => dfsPushFreshW (fd x) (fp x) (fr x)) :=
  core_iteBool (core_orBool (core_memWordListW hd hp) (core_memWordListW hd hr)) hr (core_pair hd hr)

private def dfsStepW (P : ClockedNDCatTM) (_ : Bool) (acc env : Word) : Word :=
  let rem := fstWord acc
  let body := sndWord acc
  let proc := fstWord body
  let st := sndWord body
  if rem.isEmpty then acc
  else if st.isEmpty then acc
  else
    let u := fstWord st
    let rest := sndWord st
    let x := fstWord env
    let qW := fstWord u
    let r1 := sndWord u
    let inHW := fstWord r1
    let r2 := sndWord r1
    let wHW := fstWord r2
    let r3 := sndWord r2
    let cHW := fstWord r3
    let r4 := sndWord r3
    let wTW := fstWord r4
    let cTW := sndWord r4
    let symW := readInputSymW x inHW
    let wbW := [wTW.getD wHW.length false]
    let cbW := [cTW.getD cHW.length false]
    let trInfo := lookupTransW P qW symW wbW cbW
    let flags := fstWord trInfo
    let haltedW := match flags with | [] => [] | b :: _ => [b]
    let trPair := sndWord trInfo
    let t0 := fstWord trPair
    let t1 := sndWord trPair
    let brW := match flags.tail with | [] => [] | b :: _ => [b]
    let proc' := pairWord u proc
    if haltedW == [true] then
      pairWord rem.tail (pairWord proc' rest)
    else
      let d0 := stepNodeByTransW env u t0
      let rest0 := dfsPushFreshW d0 proc' rest
      let rest1 :=
        if brW == [true] then dfsPushFreshW (stepNodeByTransW env u t1) proc' rest0 else rest0
      pairWord rem.tail (pairWord proc' rest1)

private theorem core_dfsStepW (P : ClockedNDCatTM) :
    CorePolyTimeFn (fun p =>
      dfsStepW P ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hacc := core_fst_of core_snd
  have henv := core_snd_of core_snd
  have hrem := core_fst_of hacc
  have hbody := core_snd_of hacc
  have hproc := core_fst_of hbody
  have hst := core_snd_of hbody
  have hu := core_fst_of hst
  have hrest := core_snd_of hst
  have hx := core_fst_of henv
  have hqW := core_fst_of hu
  have hr1 := core_snd_of hu
  have hinHW := core_fst_of hr1
  have hr2 := core_snd_of hr1
  have hwHW := core_fst_of hr2
  have hr3 := core_snd_of hr2
  have hcHW := core_fst_of hr3
  have hr4 := core_snd_of hr3
  have hwTW := core_fst_of hr4
  have hcTW := core_snd_of hr4
  have hsymW := core_readInputSymW hx hinHW
  have hwbW := core_readBitAt_of hwTW hwHW
  have hcbW := core_readBitAt_of hcTW hcHW
  have htrInfo := core_lookupTransW P hqW hsymW hwbW hcbW
  have hflags := core_fst_of htrInfo
  have hhaltedW := core_headBit_of hflags
  have hbrW := core_headBit_of (core_tailW_of hflags)
  have htrPair := core_snd_of htrInfo
  have ht0 := core_fst_of htrPair
  have ht1 := core_snd_of htrPair
  have hproc' := core_pair hu hproc
  have hd0 := core_stepNodeByTransW henv hu ht0
  have hd1 := core_stepNodeByTransW henv hu ht1
  have hrest0 := core_dfsPushFreshW hd0 hproc' hrest
  have hrest1 := core_iteBool (core_eq hbrW (core_const [true]))
    (core_dfsPushFreshW hd1 hproc' hrest0) hrest0
  exact (core_iteBool (core_isNil_of hrem) hacc
    (core_iteBool (core_isNil_of hst) hacc
      (core_iteBool (core_eq hhaltedW (core_const [true]))
        (core_pair (core_tailW_of hrem) (core_pair hproc' hrest))
        (core_pair (core_tailW_of hrem) (core_pair hproc' hrest1))))).of_eq fun p => by
    dsimp only [dfsStepW]
    cases (fstWord (fstWord (sndWord p))).isEmpty <;>
      cases (sndWord (sndWord (fstWord (sndWord p)))).isEmpty <;> rfl

private def freshRest {α : Type} [DecidableEq α] (fresh rest : List α) : List α :=
  match fresh with
  | [] => rest
  | [d0] => d0 :: rest
  | d0 :: d1 :: _ => if d0 = d1 then d0 :: rest else d1 :: d0 :: rest

private theorem freshRest_length_le {α : Type} [DecidableEq α] (fresh rest : List α) :
    (freshRest fresh rest).length ≤ rest.length + 2 := by
  dsimp only [freshRest]
  cases fresh with
  | nil => simp
  | cons d0 ds =>
      cases ds with
      | nil => simp
      | cons d1 _ => by_cases heq : d0 = d1 <;> simp [heq]

private theorem pairWord_isEmpty_false (a b : Word) : (pairWord a b).isEmpty = false := by
  have h : (pairWord a b).length ≠ 0 := by rw [pairWord_length]; omega
  cases hw : pairWord a b with
  | nil => simp [hw] at h
  | cons _ _ => rfl

private theorem dfsStepW_spec (P : ClockedNDCatTM) (x : Word) (b : Bool)
    (rem : Word)
    (proc st : List (CleanCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) ×
      (Fin (P.cBound x.length) → Bool))) :
    let env := pairWord x (pairWord (List.replicate (P.sBound x.length) true)
      (List.replicate (P.cBound x.length) true))
    let procW := encodeWordList (proc.map encNodeW)
    let stW := encodeWordList (st.map encNodeW)
    let M := P.toBKLS16Machine x.length
    dfsStepW P b (pairWord rem (pairWord procW stW)) env =
      match rem, st with
      | [], _ => pairWord rem (pairWord procW stW)
      | _, [] => pairWord rem (pairWord procW stW)
      | _ :: rem', u :: rest =>
          let proc' := u :: proc
          let fresh := (M.step x u).filter (fun w => !proc'.contains w && !rest.contains w)
          let rest' := freshRest fresh rest
          pairWord rem' (pairWord (encodeWordList (proc'.map encNodeW)) (encodeWordList (rest'.map encNodeW))) := by
  intro env procW stW M
  dsimp only [dfsStepW, freshRest, procW, stW, env]
  simp only [fstWord_pairWord, sndWord_pairWord]
  cases rem with
  | nil => simp [List.isEmpty_nil]
  | cons _ rem' =>
      cases st with
      | nil => simp [encodeWordList, List.isEmpty_cons, List.isEmpty_nil]
      | cons u rest =>
          have hmem_proc : ∀ v : CleanCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) ×
              (Fin (P.cBound x.length) → Bool),
              (memWordListW (encNodeW v) (pairWord (encNodeW u) (encodeWordList (proc.map encNodeW))) == [true]) =
                ((u :: proc).contains v) := by
            intro v
            change (memWordListW (encNodeW v) (encodeWordList ((u :: proc).map encNodeW)) == [true]) =
              ((u :: proc).contains v)
            have h := memWordListW_spec (encNodeW v) ((u :: proc).map encNodeW)
            rw [h]
            by_cases hm : v ∈ u :: proc
            · have hm' : encNodeW v ∈ (u :: proc).map encNodeW := List.mem_map.mpr ⟨v, hm, rfl⟩
              have hc : (u :: proc).contains v = true := List.elem_eq_true_of_mem hm
              simp only [hm', ↓reduceIte, beq_self_eq_true, hc]
            · have hm' : encNodeW v ∉ (u :: proc).map encNodeW := by
                intro hw
                rcases List.mem_map.mp hw with ⟨w, hw_mem, hw_eq⟩
                exact hm ((encNodeW_injective hw_eq) ▸ hw_mem)
              have hc : (u :: proc).contains v = false := by
                by_contra hcon
                exact hm (List.mem_of_elem_eq_true (Bool.eq_true_of_not_eq_false hcon))
              simp only [hm', ↓reduceIte, hc]; rfl
          have hmem_rest : ∀ (ls : List (CleanCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) ×
              (Fin (P.cBound x.length) → Bool))) v,
              (memWordListW (encNodeW v) (encodeWordList (ls.map encNodeW)) == [true]) =
                ls.contains v := by
            intro ls v
            have h := memWordListW_spec (encNodeW v) (ls.map encNodeW)
            rw [h]
            by_cases hm : v ∈ ls
            · have hm' : encNodeW v ∈ ls.map encNodeW := List.mem_map.mpr ⟨v, hm, rfl⟩
              have hc : ls.contains v = true := List.elem_eq_true_of_mem hm
              simp only [hm', ↓reduceIte, beq_self_eq_true, hc]
            · have hm' : encNodeW v ∉ ls.map encNodeW := by
                intro hw
                rcases List.mem_map.mp hw with ⟨w, hw_mem, hw_eq⟩
                exact hm ((encNodeW_injective hw_eq) ▸ hw_mem)
              have hc : ls.contains v = false := by
                by_contra hcon
                exact hm (List.mem_of_elem_eq_true (Bool.eq_true_of_not_eq_false hcon))
              simp only [hm', ↓reduceIte, hc]; rfl
          have hstep0 := stepNodeByTransW_spec (P.sBound x.length) (P.cBound x.length) P.delta0 x u
          have hstep1 := stepNodeByTransW_spec (P.sBound x.length) (P.cBound x.length) P.delta1 x u
          have h_u_in : fstWord (sndWord (encNodeW u)) = List.replicate u.1.inHead.val true := by
            simp [encNodeW, fstWord_pairWord, sndWord_pairWord]
          have h_u_q : fstWord (encNodeW u) = List.replicate u.1.state.val true := by
            simp [encNodeW, fstWord_pairWord]
          have h_u_wh : fstWord (sndWord (sndWord (encNodeW u))) = List.replicate u.1.workHead.val true := by
            simp [encNodeW, fstWord_pairWord, sndWord_pairWord]
          have h_u_ch : fstWord (sndWord (sndWord (sndWord (encNodeW u)))) =
              List.replicate u.1.catHead.val true := by
            simp [encNodeW, fstWord_pairWord, sndWord_pairWord]
          have h_u_wt : fstWord (sndWord (sndWord (sndWord (sndWord (encNodeW u))))) =
              (List.finRange (P.sBound x.length)).map u.1.workTape := by
            simp [encNodeW, fstWord_pairWord, sndWord_pairWord]
          have h_u_ct : sndWord (sndWord (sndWord (sndWord (sndWord (encNodeW u))))) =
              (List.finRange (P.cBound x.length)).map u.2 := by
            simp [encNodeW, sndWord_pairWord]
          simp only [List.isEmpty_cons, pairWord_isEmpty_false, Bool.false_eq_true, ↓reduceIte,
            List.tail_cons, encodeWordList, List.map_cons, fstWord_pairWord, sndWord_pairWord,
            h_u_in, h_u_q, h_u_wh, h_u_ch, h_u_wt, h_u_ct, List.length_replicate,
            readInputSymW_spec, readListAt_map_finRange, lookupTransW_spec]
          by_cases hh : P.halted u.1.state = true
          · simp only [hh, beq_self_eq_true, ↓reduceIte]
            have hm_nil : M.step x u = [] := by
              dsimp only [M, ClockedNDCatTM.toBKLS16Machine]
              simp [hh]
            rw [hm_nil]; rfl
          · have hhf : P.halted u.1.state = false := Bool.eq_false_iff.mpr hh
            have hne : ([false] == [true]) = false := rfl
            simp only [hhf, hne, Bool.false_eq_true, ↓reduceIte, hstep0, hstep1]
            set d0 := applyCatDeltaSplit P.delta0 x rfl u
            set d1 := applyCatDeltaSplit P.delta1 x rfl u
            dsimp only [dfsPushFreshW]
            rw [hmem_proc d0, hmem_rest rest d0]
            have hmem_rest_d0 : ∀ v,
                (memWordListW (encNodeW v) (pairWord (encNodeW d0) (encodeWordList (rest.map encNodeW))) == [true]) =
                  ((d0 :: rest).contains v) := fun v => by
              change (memWordListW (encNodeW v) (encodeWordList ((d0 :: rest).map encNodeW)) == [true]) = _
              exact hmem_rest (d0 :: rest) v
            by_cases hbr : P.branchMode u.1.state = true
            · have hMstep : M.step x u = [d0, d1] := by
                dsimp only [M, ClockedNDCatTM.toBKLS16Machine]
                simp [hhf, hbr, d0, d1]
              rw [hMstep]
              simp only [hbr, beq_self_eq_true, ↓reduceIte]
              by_cases hc0 : ((u :: proc).contains d0 || rest.contains d0) = true
              · simp only [hc0, ↓reduceIte, hmem_proc d1, hmem_rest rest d1]
                have hnd0 : (!((u :: proc).contains d0) && !(rest.contains d0)) = false := by
                  cases hb1 : (u :: proc).contains d0 <;> cases hb2 : rest.contains d0 <;> simp_all
                simp only [List.filter_cons, hnd0, Bool.false_eq_true, ↓reduceIte]
                by_cases hc1 : ((u :: proc).contains d1 || rest.contains d1) = true
                · have hnd1 : (!((u :: proc).contains d1) && !(rest.contains d1)) = false := by
                    cases hb1 : (u :: proc).contains d1 <;> cases hb2 : rest.contains d1 <;> simp_all
                  simp only [hc1, hnd1, ↓reduceIte, Bool.false_eq_true, List.filter_nil]
                · have hc1f : ((u :: proc).contains d1 || rest.contains d1) = false :=
                    Bool.eq_false_iff.mpr hc1
                  have hnd1 : (!((u :: proc).contains d1) && !(rest.contains d1)) = true := by
                    cases hb1 : (u :: proc).contains d1 <;> cases hb2 : rest.contains d1 <;> simp_all
                  simp only [hc1f, hnd1, ↓reduceIte, Bool.false_eq_true, List.filter_nil,
                    List.map_cons, encodeWordList]
              · have hc0f : ((u :: proc).contains d0 || rest.contains d0) = false :=
                  Bool.eq_false_iff.mpr hc0
                have hnd0 : (!((u :: proc).contains d0) && !(rest.contains d0)) = true := by
                  cases hb1 : (u :: proc).contains d0 <;> cases hb2 : rest.contains d0 <;> simp_all
                simp only [hc0f, Bool.false_eq_true, ↓reduceIte, hmem_proc d1, hmem_rest_d0 d1,
                  List.filter_cons, hnd0]
                by_cases heq01 : d0 = d1
                · have hcin : (d0 :: rest).contains d1 = true := by simp [heq01]
                  have hc1t : ((u :: proc).contains d1 || (d0 :: rest).contains d1) = true := by
                    simp only [hcin, Bool.or_true]
                  have hnd1 : (!((u :: proc).contains d1) && !(rest.contains d1)) = true := by
                    simpa [heq01] using hnd0
                  simp only [hc1t, hnd1, ↓reduceIte, List.filter_nil]
                  rw [heq01]
                  simp only [↓reduceIte, List.map_cons, encodeWordList]
                · have hcin : (d0 :: rest).contains d1 = rest.contains d1 := by
                    by_cases hr : d1 ∈ rest <;> simp [hr, Ne.symm heq01]
                  rw [hcin]
                  by_cases hc1 : ((u :: proc).contains d1 || rest.contains d1) = true
                  · have hnd1 : (!((u :: proc).contains d1) && !(rest.contains d1)) = false := by
                      cases hb1 : (u :: proc).contains d1 <;> cases hb2 : rest.contains d1 <;> simp_all
                    simp only [hc1, hnd1, ↓reduceIte, Bool.false_eq_true, List.filter_nil,
                      List.map_cons, encodeWordList]
                  · have hc1f : ((u :: proc).contains d1 || rest.contains d1) = false :=
                      Bool.eq_false_iff.mpr hc1
                    have hnd1 : (!((u :: proc).contains d1) && !(rest.contains d1)) = true := by
                      cases hb1 : (u :: proc).contains d1 <;> cases hb2 : rest.contains d1 <;> simp_all
                    simp only [hc1f, hnd1, ↓reduceIte, Bool.false_eq_true, List.filter_nil, heq01,
                      List.map_cons, encodeWordList]
            · have hbrf : P.branchMode u.1.state = false := Bool.eq_false_iff.mpr hbr
              have hMstep : M.step x u = [d0] := by
                dsimp only [M, ClockedNDCatTM.toBKLS16Machine]
                simp [hhf, hbrf, d0]
              rw [hMstep]
              have hne_b : ([false] == [true]) = false := rfl
              simp only [hbrf, hne_b, Bool.false_eq_true, ↓reduceIte]
              by_cases hc0 : ((u :: proc).contains d0 || rest.contains d0) = true
              · have hnd0 : (!((u :: proc).contains d0) && !(rest.contains d0)) = false := by
                  cases hb1 : (u :: proc).contains d0 <;> cases hb2 : rest.contains d0 <;> simp_all
                simp only [hc0, hnd0, ↓reduceIte, Bool.false_eq_true, List.filter_cons,
                  List.filter_nil]
              · have hc0f : ((u :: proc).contains d0 || rest.contains d0) = false :=
                  Bool.eq_false_iff.mpr hc0
                have hnd0 : (!((u :: proc).contains d0) && !(rest.contains d0)) = true := by
                  cases hb1 : (u :: proc).contains d0 <;> cases hb2 : rest.contains d0 <;> simp_all
                simp only [hc0f, hnd0, ↓reduceIte, Bool.false_eq_true, List.filter_cons,
                  List.filter_nil, List.map_cons, encodeWordList]

private theorem two_mul_cleanBound_poly (P : ClockedNDCatTM) :
    ∃ c d : Nat, ∀ n : Nat, 2 * P.cleanBound n ≤ c * (n + 1) ^ d := by
  let c0 := 2 * P.numStates * (P.sCoeff + P.sAdd + 1) * (P.cCoeff + 1) * 2 ^ P.sAdd * 2 ^ P.sCoeff
  let d0 := 1 + 1 + P.cDeg + P.sCoeff
  refine ⟨c0 * 2 ^ d0, d0, fun n => ?_⟩
  have hn2 : n + 2 ≤ 2 * (n + 1) := by omega
  have h1 : 1 ≤ n + 2 := by omega
  have hs : max (P.sBound n) 1 ≤ (P.sCoeff + P.sAdd + 1) * (n + 2) := by
    have hlog : Nat.clog 2 (n + 2) ≤ n + 2 := clog2_le_self_local _
    dsimp only [ClockedNDCatTM.sBound]
    have hmul : P.sCoeff * Nat.clog 2 (n + 2) ≤ P.sCoeff * (n + 2) := Nat.mul_le_mul_left _ hlog
    have hadd : P.sAdd ≤ P.sAdd * (n + 2) := Nat.le_mul_of_pos_right _ h1
    have h1n : 1 ≤ 1 * (n + 2) := by omega
    rw [Nat.add_mul, Nat.add_mul]; omega
  have hc : max (P.cBound n) 1 ≤ (P.cCoeff + 1) * (n + 2) ^ P.cDeg := by
    dsimp only [ClockedNDCatTM.cBound]
    have h1p : 1 ≤ (n + 2) ^ P.cDeg := Nat.one_le_pow _ _ h1
    rw [Nat.add_mul, Nat.one_mul]; omega
  have h2s : 2 ^ P.sBound n ≤ 2 ^ P.sAdd * 2 ^ P.sCoeff * (n + 2) ^ P.sCoeff := by
    have hlog := two_pow_clog_le_two_mul h1
    calc 2 ^ (P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd)
        = 2 ^ P.sAdd * (2 ^ Nat.clog 2 (n + 2)) ^ P.sCoeff := by rw [pow_add, pow_mul]; ring
      _ ≤ 2 ^ P.sAdd * (2 * (n + 2)) ^ P.sCoeff := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlog _)
      _ = 2 ^ P.sAdd * 2 ^ P.sCoeff * (n + 2) ^ P.sCoeff := by rw [mul_pow, mul_assoc]
  have hmain : 2 * P.cleanBound n ≤ c0 * (n + 2) ^ d0 := by
    dsimp only [ClockedNDCatTM.cleanBound]
    calc 2 * (P.numStates * (n + 2) * max (P.sBound n) 1 * max (P.cBound n) 1 * 2 ^ P.sBound n)
        ≤ 2 * (P.numStates * (n + 2) * ((P.sCoeff + P.sAdd + 1) * (n + 2)) *
            ((P.cCoeff + 1) * (n + 2) ^ P.cDeg) * (2 ^ P.sAdd * 2 ^ P.sCoeff * (n + 2) ^ P.sCoeff)) := by
          gcongr
      _ = c0 * (n + 2) ^ d0 := by dsimp only [c0, d0]; ring
  have hn2_pow : (n + 2) ^ d0 ≤ 2 ^ d0 * (n + 1) ^ d0 := by
    calc (n + 2) ^ d0 ≤ (2 * (n + 1)) ^ d0 := Nat.pow_le_pow_left hn2 _
      _ = 2 ^ d0 * (n + 1) ^ d0 := mul_pow _ _ _
  calc 2 * P.cleanBound n ≤ c0 * (n + 2) ^ d0 := hmain
    _ ≤ c0 * (2 ^ d0 * (n + 1) ^ d0) := Nat.mul_le_mul_left _ hn2_pow
    _ = (c0 * 2 ^ d0) * (n + 1) ^ d0 := by ring

private theorem nodeLenBound_poly (P : ClockedNDCatTM) :
    ∃ c d : Nat, ∀ n : Nat, nodeLenBound P n ≤ c * (n + 1) ^ d := by
  let d0 := max P.cDeg 1
  let c0 := 2 * P.numStates + 4 + 8 * (P.sCoeff + P.sAdd) + 3 * P.cCoeff * 2 ^ d0 + 5
  refine ⟨c0, d0, fun n => ?_⟩
  have hn1 : 1 ≤ n + 1 := Nat.succ_pos _
  have hp1 : n + 1 ≤ (n + 1) ^ d0 := Nat.le_self_pow (by have := le_max_right P.cDeg 1; omega) _
  have hp_c : (n + 2) ^ P.cDeg ≤ 2 ^ d0 * (n + 1) ^ d0 := by
    calc (n + 2) ^ P.cDeg ≤ (2 * (n + 1)) ^ P.cDeg := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ P.cDeg * (n + 1) ^ P.cDeg := mul_pow _ _ _
      _ ≤ 2 ^ d0 * (n + 1) ^ d0 := Nat.mul_le_mul
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
          (Nat.pow_le_pow_right hn1 (le_max_left _ _))
  have hs : P.sBound n ≤ 2 * (P.sCoeff + P.sAdd) * (n + 1) ^ d0 := by
    dsimp only [ClockedNDCatTM.sBound]
    have hlog : Nat.clog 2 (n + 2) ≤ n + 2 := clog2_le_self_local _
    have hn2 : n + 2 ≤ 2 * (n + 1) ^ d0 := by omega
    have hmul : P.sCoeff * Nat.clog 2 (n + 2) ≤ P.sCoeff * (2 * (n + 1) ^ d0) :=
      Nat.mul_le_mul_left _ (le_trans hlog hn2)
    have hadd : P.sAdd ≤ 2 * P.sAdd * (n + 1) ^ d0 := by
      have := nat_pow_pos hn1 d0
      nlinarith
    nlinarith
  have h1p : 1 ≤ (n + 1) ^ d0 := Nat.one_le_pow _ _ hn1
  dsimp only [nodeLenBound, ClockedNDCatTM.cBound]
  calc 2 * P.numStates + 2 * (n + 1) + 4 * P.sBound n + 3 * (P.cCoeff * (n + 2) ^ P.cDeg) + 5
      ≤ 2 * P.numStates * (n + 1) ^ d0 + 4 * (n + 1) ^ d0 + 8 * (P.sCoeff + P.sAdd) * (n + 1) ^ d0 +
          3 * P.cCoeff * 2 ^ d0 * (n + 1) ^ d0 + 5 * (n + 1) ^ d0 := by
        nlinarith
    _ = c0 * (n + 1) ^ d0 := by dsimp only [c0]; ring

private def dfsEvalW (P : ClockedNDCatTM) (x r : Word) : Word :=
  let c := P.cBound x.length
  let s := P.sBound x.length
  let sW := List.replicate s true
  let cW := List.replicate c true
  let bW := List.replicate (P.cleanBound x.length) true
  let rem0 := bW ++ bW
  let env := pairWord x (pairWord sW cW)
  let r0 := (r ++ List.replicate c false).take c
  let initNode := pairWord (List.replicate P.startState.val true)
    (pairWord [] (pairWord [] (pairWord [] (pairWord (List.replicate s false) r0))))
  let initAcc := pairWord rem0 (pairWord [] (pairWord initNode []))
  let finAcc := rem0.foldl (fun acc b => dfsStepW P b acc env) initAcc
  let body := sndWord finAcc
  let proc := fstWord body
  let st := sndWord body
  let accKeys := encodeWordList
    (((List.finRange P.numStates).filter fun q => P.halted q && P.accept q).map
      fun q => List.replicate q.val true)
  let okAccept : Word → Word → Bool := fun _ nodeW => memWordListW (fstWord nodeW) accKeys == [true]
  let found := (listSearchRaw okAccept (fun _ _ => [true]) proc []).tail
  if st.isEmpty then (if found == [true] then [true] else [false]) else []

private theorem finRange_map_take_pad (r : Word) (c : Nat) :
    (List.finRange c).map (fun i : Fin c => ((r ++ List.replicate c false).take c).getD i.val false) =
      (r ++ List.replicate c false).take c := by
  have hlen : ((r ++ List.replicate c false).take c).length = c := by
    rw [List.length_take, List.length_append, List.length_replicate]
    omega
  refine List.ext_getElem (by simp [hlen]) fun i hi1 hi2 => ?_
  simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

private theorem core_dfsEvalW (P : ClockedNDCatTM) :
    CorePolyTimeFn (fun z => dfsEvalW P (fstWord z) (sndWord z)) := by
  let envFn : Word → Word := fun z =>
    pairWord (fstWord z) (pairWord (List.replicate (P.sBound (fstWord z).length) true)
      (List.replicate (P.cBound (fstWord z).length) true))
  let remFn : Word → Word := fun z =>
    List.replicate (P.cleanBound (fstWord z).length) true ++
      List.replicate (P.cleanBound (fstWord z).length) true
  let initFn : Word → Word := fun z =>
    let x := fstWord z
    let s := P.sBound x.length
    let c := P.cBound x.length
    let r0 := (sndWord z ++ List.replicate c false).take c
    let initNode := pairWord (List.replicate P.startState.val true)
      (pairWord [] (pairWord [] (pairWord [] (pairWord (List.replicate s false) r0))))
    pairWord (remFn z) (pairWord [] (pairWord initNode []))
  have hsW : CorePolyTimeFn (fun z => List.replicate (P.sBound (fstWord z).length) true) :=
    core_comp (core_sBoundW P) core_fst
  have hcW : CorePolyTimeFn (fun z => List.replicate (P.cBound (fstWord z).length) true) :=
    core_comp (core_cBoundW P) core_fst
  have hbW : CorePolyTimeFn (fun z => List.replicate (P.cleanBound (fstWord z).length) true) :=
    core_comp (core_cleanBoundW P) core_fst
  have hremFn : CorePolyTimeFn remFn := core_append hbW hbW
  have henvFn : CorePolyTimeFn envFn := core_pair core_fst (core_pair hsW hcW)
  have hr0 : CorePolyTimeFn (fun z =>
      (sndWord z ++ List.replicate (P.cBound (fstWord z).length) false).take (P.cBound (fstWord z).length)) :=
    (core_take_of (core_append core_snd (core_repeatFalse hcW)) hcW).of_eq fun z => by
      simp
  have hinitFn : CorePolyTimeFn initFn :=
    (core_pair hremFn (core_pair (core_const []) (core_pair
      (core_pair (core_const (List.replicate P.startState.val true))
        (core_pair (core_const []) (core_pair (core_const []) (core_pair (core_const [])
          (core_pair (core_repeatFalse hsW) hr0)))))
      (core_const [])))).of_eq fun z => by
      dsimp only [initFn, remFn]; simp
  obtain ⟨cB, kB, hcB⟩ := two_mul_cleanBound_poly P
  obtain ⟨cN, kN, hcN⟩ := nodeLenBound_poly P
  let cTot := 2 * cB + (3 * cB + 1) * (2 * cN + 1) + 2
  let kTot := kB + kN
  let Inv : Word → Word → Prop := fun z acc =>
    ∃ (rem : Word)
      (proc st : List (CleanCatCfg P.numStates (fstWord z).length (P.sBound (fstWord z).length)
        (P.cBound (fstWord z).length) × (Fin (P.cBound (fstWord z).length) → Bool))),
      acc = pairWord rem (pairWord (encodeWordList (proc.map encNodeW))
        (encodeWordList (st.map encNodeW))) ∧
      rem.length + proc.length ≤ 2 * P.cleanBound (fstWord z).length ∧
      st.length ≤ 1 + proc.length
  have hstepZ : CorePolyTimeFn (fun p =>
      dfsStepW P ((fstWord p).headD false) (fstWord (sndWord p)) (envFn (sndWord (sndWord p)))) :=
    (core_comp (core_dfsStepW P)
      (core_pair core_fst (core_pair (core_fst_of core_snd)
        (core_comp henvFn (core_snd_of core_snd))))).of_eq fun p => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have hfold : CorePolyTimeFn
      (fun z => (remFn z).foldl (fun a b => dfsStepW P b a (envFn z)) (initFn z)) := by
    refine core_loopBits_bounded hremFn hinitFn hstepZ Inv cTot kTot ?_ ?_
    · intro z
      let x := fstWord z
      let c := P.cBound x.length
      let s := P.sBound x.length
      let τ0 : Fin c → Bool := fun i => ((sndWord z ++ List.replicate c false).take c).getD i.val false
      let u0 : CleanCatCfg P.numStates x.length s c × (Fin c → Bool) :=
        (⟨P.startState, ⟨0, Nat.zero_lt_succ _⟩,
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩,
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩, fun _ => false⟩, τ0)
      refine ⟨remFn z, [], [u0], ?_, ?_, by simp⟩
      · have hwt : (List.finRange s).map (fun _ : Fin s => false) = List.replicate s false := by
          rw [List.map_const', List.length_finRange]
        have hct : (List.finRange c).map τ0 = (sndWord z ++ List.replicate c false).take c :=
          finRange_map_take_pad (sndWord z) c
        have hnode : encNodeW u0 = pairWord (List.replicate P.startState.val true)
            (pairWord [] (pairWord [] (pairWord []
              (pairWord (List.replicate s false) ((sndWord z ++ List.replicate c false).take c))))) := by
          simp only [encNodeW, u0, hwt, hct]
          rfl
        simp only [initFn, hnode, encodeWordList, List.map_nil, List.map_cons]
        rfl
      · dsimp only [remFn]
        rw [List.length_nil, Nat.add_zero, List.length_append, List.length_replicate]
        omega
    · intro z b acc ⟨rem, proc, st, ha, hB, hS⟩
      subst ha
      have hz_x : (fstWord z).length + 1 ≤ z.length + 1 := Nat.succ_le_succ (fstWord_length_le z)
      have hz1 : 1 ≤ z.length + 1 := Nat.succ_pos _
      have hB_pow : 2 * P.cleanBound (fstWord z).length ≤ cB * (z.length + 1) ^ kTot := by
        refine le_trans (hcB (fstWord z).length) ?_
        have hp1 : ((fstWord z).length + 1) ^ kB ≤ (z.length + 1) ^ kB := Nat.pow_le_pow_left hz_x _
        have hp2 : (z.length + 1) ^ kB ≤ (z.length + 1) ^ kTot :=
          Nat.pow_le_pow_right hz1 (Nat.le_add_right kB kN)
        exact Nat.mul_le_mul_left cB (le_trans hp1 hp2)
      have hN_pow : nodeLenBound P (fstWord z).length ≤ cN * (z.length + 1) ^ kN := by
        have hp1 : ((fstWord z).length + 1) ^ kN ≤ (z.length + 1) ^ kN := Nat.pow_le_pow_left hz_x _
        exact le_trans (hcN (fstWord z).length) (Nat.mul_le_mul_left cN hp1)
      have h1_pow : 1 ≤ (z.length + 1) ^ kB := nat_pow_pos hz1 kB
      have h1_tot : 1 ≤ (z.length + 1) ^ kTot := nat_pow_pos hz1 kTot
      have hprocW := encodeWordList_length_le (nodeLenBound P (fstWord z).length) (proc.map encNodeW)
        (fun w hw => by
          rcases List.mem_map.mp hw with ⟨u, _, rfl⟩
          exact encNodeW_length_le P _ u)
      have hstW := encodeWordList_length_le (nodeLenBound P (fstWord z).length) (st.map encNodeW)
        (fun w hw => by
          rcases List.mem_map.mp hw with ⟨u, _, rfl⟩
          exact encNodeW_length_le P _ u)
      rw [List.length_map] at hprocW hstW
      have hrem_le : rem.length ≤ cB * (z.length + 1) ^ kTot := le_trans (by omega) hB_pow
      have hproc_le : proc.length ≤ cB * (z.length + 1) ^ kB :=
        le_trans (by omega) (le_trans (hcB (fstWord z).length) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hz_x _)))
      have hst_le : st.length ≤ 1 + cB * (z.length + 1) ^ kB := le_trans hS (Nat.add_le_add_left hproc_le 1)
      have hpow_tot : (z.length + 1) ^ kTot = (z.length + 1) ^ kB * (z.length + 1) ^ kN := pow_add _ _ _
      constructor
      · have h2N : 2 * nodeLenBound P (fstWord z).length + 1 ≤ (2 * cN + 1) * (z.length + 1) ^ kN := by
          have := nat_pow_pos hz1 kN
          nlinarith
        have hsumW : 2 * (encodeWordList (proc.map encNodeW)).length +
            (encodeWordList (st.map encNodeW)).length ≤
            (3 * cB + 1) * (2 * cN + 1) * (z.length + 1) ^ kTot := by
          have hmul1 : proc.length * (2 * nodeLenBound P (fstWord z).length + 1) ≤
              cB * (2 * cN + 1) * (z.length + 1) ^ kTot := by
            calc proc.length * (2 * nodeLenBound P (fstWord z).length + 1)
                ≤ (cB * (z.length + 1) ^ kB) * ((2 * cN + 1) * (z.length + 1) ^ kN) :=
                  Nat.mul_le_mul hproc_le h2N
              _ = cB * (2 * cN + 1) * ((z.length + 1) ^ kB * (z.length + 1) ^ kN) := by ring
              _ = cB * (2 * cN + 1) * (z.length + 1) ^ kTot := by rw [hpow_tot]
          have hmul2 : st.length * (2 * nodeLenBound P (fstWord z).length + 1) ≤
              (cB + 1) * (2 * cN + 1) * (z.length + 1) ^ kTot := by
            have hst1 : st.length ≤ (cB + 1) * (z.length + 1) ^ kB := by
              nlinarith
            calc st.length * (2 * nodeLenBound P (fstWord z).length + 1)
                ≤ ((cB + 1) * (z.length + 1) ^ kB) * ((2 * cN + 1) * (z.length + 1) ^ kN) :=
                  Nat.mul_le_mul hst1 h2N
              _ = (cB + 1) * (2 * cN + 1) * ((z.length + 1) ^ kB * (z.length + 1) ^ kN) := by ring
              _ = (cB + 1) * (2 * cN + 1) * (z.length + 1) ^ kTot := by rw [hpow_tot]
          calc 2 * (encodeWordList (proc.map encNodeW)).length + (encodeWordList (st.map encNodeW)).length
              ≤ 2 * (proc.length * (2 * nodeLenBound P (fstWord z).length + 1)) +
                  st.length * (2 * nodeLenBound P (fstWord z).length + 1) := by omega
            _ ≤ 2 * (cB * (2 * cN + 1) * (z.length + 1) ^ kTot) +
                  (cB + 1) * (2 * cN + 1) * (z.length + 1) ^ kTot := by omega
            _ = (3 * cB + 1) * (2 * cN + 1) * (z.length + 1) ^ kTot := by ring
        simp only [pairWord_length]
        dsimp only [cTot]
        rw [Nat.add_mul, Nat.add_mul]
        nlinarith
      · dsimp only [envFn]
        rw [dfsStepW_spec P (fstWord z) b rem proc st]
        cases rem with
        | nil => exact ⟨[], proc, st, rfl, hB, hS⟩
        | cons _ rem' =>
            cases st with
            | nil => exact ⟨_ :: rem', proc, [], rfl, hB, hS⟩
            | cons u rest =>
                let fresh := ((P.toBKLS16Machine (fstWord z).length).step (fstWord z) u).filter
                  (fun w => !(u :: proc).contains w && !rest.contains w)
                refine ⟨rem', u :: proc, freshRest fresh rest, rfl,
                  by simp only [List.length_cons] at hB ⊢; omega, ?_⟩
                have hfl := freshRest_length_le fresh rest
                rw [List.length_cons] at hS
                exact le_trans hfl (by simp only [List.length_cons]; omega)
  let accKeys : Word := encodeWordList
    (((List.finRange P.numStates).filter fun q => P.halted q && P.accept q).map
      fun q => List.replicate q.val true)
  let okAccept : Word → Word → Bool := fun _ nodeW => memWordListW (fstWord nodeW) accKeys == [true]
  have hokAccept : CorePolyTimeFn (fun z => [okAccept (fstWord z) (sndWord z)]) :=
    core_eq (core_memWordListW (core_fst_of core_snd) (core_const accKeys)) (core_const [true])
  have hansAccept : CorePolyTimeFn (fun z => (fun _ _ : Word => [true]) (fstWord z) (sndWord z)) :=
    core_const [true]
  have hfound : CorePolyTimeFn (fun z =>
      (listSearchRaw okAccept (fun _ _ => [true]) (fstWord (sndWord
        ((remFn z).foldl (fun a b => dfsStepW P b a (envFn z)) (initFn z)))) []).tail) :=
    core_tailW_of ((core_comp (core_listSearch (ok := okAccept) (ans := fun _ _ => [true]) hokAccept hansAccept)
      (core_pair (core_fst_of (core_snd_of hfold)) (core_const []))).of_eq fun z => by
      simp [fstWord_pairWord, sndWord_pairWord])
  exact (core_iteBool (core_isNil_of (core_snd_of (core_snd_of hfold)))
    (core_iteBool (core_eq hfound (core_const [true])) (core_const [true]) (core_const [false]))
    (core_const [])).of_eq fun z => by
    dsimp only [dfsEvalW, envFn, remFn, initFn, accKeys, okAccept]

private def dfsAux {Clean Cat : Type} [DecidableEq Clean] [DecidableEq Cat]
    (M : CatNDMachine Clean Cat Word) (x : Word) :
    Nat → List (Clean × Cat) → List (Clean × Cat) →
      List (Clean × Cat) × List (Clean × Cat)
  | 0, proc, st => (proc, st)
  | _ + 1, proc, [] => (proc, [])
  | fuel + 1, proc, u :: rest =>
      let proc' := u :: proc
      let fresh := (M.step x u).filter (fun w => !proc'.contains w && !rest.contains w)
      dfsAux M x fuel proc' (freshRest fresh rest)

private theorem dfsAux_nil_st {Clean Cat : Type} [DecidableEq Clean] [DecidableEq Cat]
    (M : CatNDMachine Clean Cat Word) (x : Word) (n : Nat) (proc : List (Clean × Cat)) :
    dfsAux M x n proc [] = (proc, []) := by
  cases n <;> rfl

private theorem dfsStepW_foldl_eq (P : ClockedNDCatTM) (x : Word) :
    ∀ (xs rem : Word)
      (proc st : List (CleanCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) ×
        (Fin (P.cBound x.length) → Bool))),
      xs.length ≤ rem.length →
      let env := pairWord x (pairWord (List.replicate (P.sBound x.length) true)
        (List.replicate (P.cBound x.length) true))
      let res := dfsAux (P.toBKLS16Machine x.length) x xs.length proc st
      sndWord (xs.foldl (fun acc b => dfsStepW P b acc env)
        (pairWord rem (pairWord (encodeWordList (proc.map encNodeW))
          (encodeWordList (st.map encNodeW))))) =
        pairWord (encodeWordList (res.1.map encNodeW)) (encodeWordList (res.2.map encNodeW))
  | [], rem, proc, st, _ => by
      simp [dfsAux, sndWord_pairWord]
  | b :: xs, [], proc, st, hle => by
      simp at hle
  | b :: xs, hb :: rem', proc, [], hle => by
      simp only [List.foldl_cons, List.length_cons, dfsAux_nil_st]
      rw [dfsStepW_spec P x b (hb :: rem') proc []]
      have hsub : xs.length ≤ (hb :: rem').length := by
        simp only [List.length_cons] at hle ⊢; omega
      have ih := dfsStepW_foldl_eq P x xs (hb :: rem') proc [] hsub
      simpa only [dfsAux_nil_st] using ih
  | b :: xs, _ :: rem', proc, u :: rest, hle => by
      simp only [List.foldl_cons, List.length_cons]
      rw [dfsStepW_spec P x b (_ :: rem') proc (u :: rest)]
      have hsub : xs.length ≤ rem'.length := by
        simp only [List.length_cons] at hle; omega
      simpa [dfsAux] using dfsStepW_foldl_eq P x xs rem' (u :: proc)
        (freshRest (((P.toBKLS16Machine x.length).step x u).filter
          (fun w => !(u :: proc).contains w && !rest.contains w)) rest) hsub

private theorem mem_freshRest {α : Type} [DecidableEq α] {fresh rest : List α}
    (hlen : fresh.length ≤ 2) (v : α) :
    v ∈ freshRest fresh rest ↔ v ∈ fresh ∨ v ∈ rest := by
  dsimp only [freshRest]
  cases fresh with
  | nil => simp
  | cons d0 ds =>
      cases ds with
      | nil => simp
      | cons d1 ds' =>
          cases ds' with
          | nil =>
              by_cases heq : d0 = d1
              · subst heq
                simp
              · simp only [heq, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false]
                tauto
          | cons _ _ => simp at hlen

private theorem nodup_freshRest {α : Type} [DecidableEq α] {fresh rest : List α}
    (hlen : fresh.length ≤ 2) (hrest : rest.Nodup) (hdisj : ∀ w ∈ fresh, w ∉ rest) :
    (freshRest fresh rest).Nodup := by
  dsimp only [freshRest]
  cases fresh with
  | nil => exact hrest
  | cons d0 ds =>
      cases ds with
      | nil => exact List.nodup_cons.mpr ⟨hdisj d0 List.mem_cons_self, hrest⟩
      | cons d1 ds' =>
          cases ds' with
          | nil =>
              by_cases heq : d0 = d1
              · subst heq
                simp only [↓reduceIte]
                exact List.nodup_cons.mpr ⟨hdisj d0 List.mem_cons_self, hrest⟩
              · simp only [heq, ↓reduceIte]
                have hd0 : d0 ∉ rest := hdisj d0 List.mem_cons_self
                have hd1 : d1 ∉ rest := hdisj d1 (List.mem_cons_of_mem _ List.mem_cons_self)
                refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨hd0, hrest⟩⟩
                simp only [List.mem_cons, not_or]
                exact ⟨Ne.symm heq, hd1⟩
          | cons _ _ => simp at hlen

private theorem clocked_ndStep_length_le (P : ClockedNDCatTM) (n : Nat) (x : Word)
    (u : CleanCatCfg P.numStates n (P.sBound n) (P.cBound n) × (Fin (P.cBound n) → Bool)) :
    ((P.toBKLS16Machine n).step x u).length ≤ 2 := by
  dsimp only [ClockedNDCatTM.toBKLS16Machine]
  split_ifs <;> simp

private theorem reachStep_closed_mem_local {Clean Cat Inp : Type} (M : CatNDMachine Clean Cat Inp)
    (x : Inp) (S : Clean × Cat → Prop)
    (hclosed : ∀ u, S u → ∀ w ∈ M.step x u, S w) :
    ∀ {k : Nat} {u v : Clean × Cat}, ReachStep M x k u v → S u → S v
  | 0, _, _, .refl _, hu => hu
  | _ + 1, _, _, .step h1 h2, hu => hclosed _ (reachStep_closed_mem_local M x S hclosed h1 hu) _ h2

private theorem dfsAux_invariant {Clean Cat : Type} [DecidableEq Clean] [DecidableEq Cat]
    (M : CatNDMachine Clean Cat Word) (x : Word) (τ : Cat)
    (hstep_len : ∀ u, (M.step x u).length ≤ 2) :
    ∀ (fuel : Nat) (proc st : List (Clean × Cat)),
      proc.Nodup →
      st.Nodup →
      (∀ u ∈ proc, u ∉ st) →
      (∀ u ∈ proc, Reach M x (M.start, τ) u) →
      (∀ u ∈ st, Reach M x (M.start, τ) u) →
      (M.start, τ) ∈ proc ++ st →
      (∀ u ∈ proc, ∀ w ∈ M.step x u, w ∈ proc ++ st) →
      let res := dfsAux M x fuel proc st
      (res.2 = [] →
        (∀ u ∈ res.1, Reach M x (M.start, τ) u) ∧
        (∀ u, Reach M x (M.start, τ) u → u ∈ res.1)) ∧
      (res.2 ≠ [] →
        ∃ u₀ ∈ res.2,
          (u₀ :: res.1).Nodup ∧
          (∀ v ∈ u₀ :: res.1, Reach M x (M.start, τ) v) ∧
          res.1.length = proc.length + fuel) := by
  intro fuel
  induction fuel with
  | zero =>
      intro proc st hpnd hqnd hdisj hpreach hqreach hstart hclosed
      dsimp only [dfsAux]
      refine ⟨fun hst => ?_, fun hne => ?_⟩
      · subst hst
        refine ⟨hpreach, fun u ⟨k, hk⟩ => ?_⟩
        have hst : (M.start, τ) ∈ proc := by simpa using hstart
        have hcl : ∀ v, v ∈ proc → ∀ w ∈ M.step x v, w ∈ proc := fun v hv w hw => by
          simpa using hclosed v hv w hw
        exact reachStep_closed_mem_local M x (fun v => v ∈ proc) hcl hk hst
      · cases st with
        | nil => exact absurd rfl hne
        | cons u₀ _ =>
            refine ⟨u₀, List.mem_cons_self,
              List.nodup_cons.mpr ⟨fun hu => hdisj u₀ hu List.mem_cons_self, hpnd⟩,
              fun v hv => ?_, (Nat.add_zero _).symm⟩
            rcases List.mem_cons.mp hv with rfl | hv'
            · exact hqreach v List.mem_cons_self
            · exact hpreach v hv'
  | succ fuel ih =>
      intro proc st hpnd hqnd hdisj hpreach hqreach hstart hclosed
      cases st with
      | nil =>
          dsimp only [dfsAux]
          refine ⟨fun _ => ?_, fun hne => absurd rfl hne⟩
          refine ⟨hpreach, fun u ⟨k, hk⟩ => ?_⟩
          have hst : (M.start, τ) ∈ proc := by simpa using hstart
          have hcl : ∀ v, v ∈ proc → ∀ w ∈ M.step x v, w ∈ proc := fun v hv w hw => by
            simpa using hclosed v hv w hw
          exact reachStep_closed_mem_local M x (fun v => v ∈ proc) hcl hk hst
      | cons u rest =>
          let proc' := u :: proc
          let fresh := (M.step x u).filter (fun w => !proc'.contains w && !rest.contains w)
          have hfresh_len : fresh.length ≤ 2 := le_trans (List.length_filter_le _ _) (hstep_len u)
          have hfresh_spec : ∀ w, w ∈ fresh ↔ (w ∈ M.step x u ∧ w ∉ proc' ∧ w ∉ rest) := by
            intro w
            simp [fresh, List.mem_filter]
          have hu_not_proc : u ∉ proc := fun h => hdisj u h List.mem_cons_self
          have hpnd' : proc'.Nodup := List.nodup_cons.mpr ⟨hu_not_proc, hpnd⟩
          have hrest_nd : rest.Nodup := (List.nodup_cons.mp hqnd).2
          have hrf_disj : ∀ w ∈ fresh, w ∉ rest := fun w hw => ((hfresh_spec w).mp hw).2.2
          have hqnd' : (freshRest fresh rest).Nodup := nodup_freshRest hfresh_len hrest_nd hrf_disj
          have hdisj' : ∀ v ∈ proc', v ∉ freshRest fresh rest := by
            intro v hv hmem
            rw [mem_freshRest hfresh_len] at hmem
            rcases hmem with hf | hr
            · exact ((hfresh_spec v).mp hf).2.1 hv
            · rcases List.mem_cons.mp hv with rfl | hvp
              · exact (List.nodup_cons.mp hqnd).1 hr
              · exact hdisj v hvp (List.mem_cons_of_mem u hr)
          have hpreach' : ∀ v ∈ proc', Reach M x (M.start, τ) v := by
            intro v hv
            rcases List.mem_cons.mp hv with rfl | hvp
            · exact hqreach v List.mem_cons_self
            · exact hpreach v hvp
          have hqreach' : ∀ v ∈ freshRest fresh rest, Reach M x (M.start, τ) v := by
            intro v hv
            rw [mem_freshRest hfresh_len] at hv
            rcases hv with hf | hr
            · exact reach_trans (hqreach u List.mem_cons_self)
                (reach_of_mem_step ((hfresh_spec v).mp hf).1)
            · exact hqreach v (List.mem_cons_of_mem u hr)
          have hstart' : (M.start, τ) ∈ proc' ++ freshRest fresh rest := by
            simp only [List.mem_append] at hstart ⊢
            rcases hstart with hp | hst
            · exact Or.inl (List.mem_cons_of_mem u hp)
            · rcases List.mem_cons.mp hst with rfl | hr
              · exact Or.inl List.mem_cons_self
              · exact Or.inr ((mem_freshRest hfresh_len _).mpr (Or.inr hr))
          have hclosed' : ∀ v ∈ proc', ∀ w ∈ M.step x v, w ∈ proc' ++ freshRest fresh rest := by
            intro v hv w hw
            simp only [List.mem_append]
            rcases List.mem_cons.mp hv with rfl | hvp
            · by_cases hwp : w ∈ proc'
              · exact Or.inl hwp
              · by_cases hwr : w ∈ rest
                · exact Or.inr ((mem_freshRest hfresh_len _).mpr (Or.inr hwr))
                · exact Or.inr ((mem_freshRest hfresh_len _).mpr
                    (Or.inl ((hfresh_spec w).mpr ⟨hw, hwp, hwr⟩)))
            · have hm := hclosed v hvp w hw
              simp only [List.mem_append, List.mem_cons] at hm
              rcases hm with hp | (rfl | hr)
              · exact Or.inl (List.mem_cons_of_mem u hp)
              · exact Or.inl List.mem_cons_self
              · exact Or.inr ((mem_freshRest hfresh_len _).mpr (Or.inr hr))
          have hrec := ih proc' (freshRest fresh rest) hpnd' hqnd' hdisj' hpreach' hqreach' hstart' hclosed'
          dsimp only [dfsAux]
          refine ⟨hrec.1, fun hne => ?_⟩
          obtain ⟨u₀, hu₀, hnd₀, hreach₀, hlen₀⟩ := hrec.2 hne
          refine ⟨u₀, hu₀, hnd₀, hreach₀, ?_⟩
          have hlen_c : (u :: proc).length = proc.length + 1 := List.length_cons
          change (dfsAux M x fuel (u :: proc) (freshRest fresh rest)).1.length = proc.length + (fuel + 1)
          rw [hlen₀, hlen_c]; omega

private theorem mem_accKeys_iff (P : ClockedNDCatTM) (q : Fin P.numStates) :
    List.replicate q.val true ∈
      (((List.finRange P.numStates).filter fun q' => P.halted q' && P.accept q').map
        fun q' => List.replicate q'.val true) ↔
      P.halted q = true ∧ P.accept q = true := by
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, Bool.and_eq_true]
  constructor
  · rintro ⟨q', ⟨hh, ha⟩, hrep⟩
    have hq : q' = q := Fin.ext (by have := congrArg List.length hrep; simpa using this)
    subst hq; exact ⟨hh, ha⟩
  · rintro ⟨hh, ha⟩
    exact ⟨q, ⟨hh, ha⟩, rfl⟩

private theorem dfsEvalW_spec (P : ClockedNDCatTM) (x r : Word) (hr : r.length = P.cBound x.length) :
    let M := P.toBKLS16Machine x.length
    let τ : Fin (P.cBound x.length) → Bool := fun i => r.getD i.val false
    (∀ b : Bool, dfsEvalW P x r = [b] →
      (b = true ↔ ∃ u, Reach M x (M.start, τ) u ∧ M.halted u.1 = true ∧ M.accept u.1 = true)) ∧
    ((reachableFinset M x τ).card ≤ 2 * P.cleanBound x.length →
      dfsEvalW P x r = [true] ∨ dfsEvalW P x r = [false]) := by
  intro M τ
  dsimp only [dfsEvalW]
  have hpad : (r ++ List.replicate (P.cBound x.length) false).take (P.cBound x.length) = r := by
    rw [List.take_append_of_le_length (by omega), ← hr, List.take_length]
  let u0 : CleanCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) ×
      (Fin (P.cBound x.length) → Bool) := (M.start, τ)
  have hwt : (List.finRange (P.sBound x.length)).map M.start.workTape =
      List.replicate (P.sBound x.length) false := by
    dsimp only [M, ClockedNDCatTM.toBKLS16Machine, initCleanCatCfg]
    rw [List.map_const', List.length_finRange]
  have hct : (List.finRange (P.cBound x.length)).map τ = r := by
    refine List.ext_getElem ?_ fun i h1 h2 => ?_
    · rw [List.length_map, List.length_finRange, hr]
    · simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk]
      dsimp only [τ]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
      rfl
  have hnode : pairWord (List.replicate P.startState.val true)
      (pairWord [] (pairWord [] (pairWord [] (pairWord (List.replicate (P.sBound x.length) false)
        ((r ++ List.replicate (P.cBound x.length) false).take (P.cBound x.length)))))) = encNodeW u0 := by
    rw [hpad]
    simp only [encNodeW, u0, ← hwt, ← hct]
    rfl
  let bW := List.replicate (P.cleanBound x.length) true
  let rem0 := bW ++ bW
  have hrem0_len : rem0.length = 2 * P.cleanBound x.length := by
    dsimp only [rem0, bW]; simp [List.length_replicate]; omega
  let res := dfsAux M x (2 * P.cleanBound x.length) [] [u0]
  have hfold := dfsStepW_foldl_eq P x rem0 rem0 [] [u0] (le_refl _)
  rw [hrem0_len] at hfold
  let Node := CleanCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) ×
    (Fin (P.cBound x.length) → Bool)
  have hinit0 : pairWord rem0 (pairWord [] (pairWord (pairWord (List.replicate P.startState.val true)
      (pairWord [] (pairWord [] (pairWord [] (pairWord (List.replicate (P.sBound x.length) false)
        ((r ++ List.replicate (P.cBound x.length) false).take (P.cBound x.length))))))) [])) =
      pairWord rem0 (pairWord (encodeWordList (([] : List Node).map encNodeW))
        (encodeWordList ([u0].map encNodeW))) := by
    rw [hnode]
    rfl
  have hbody_eq : sndWord (rem0.foldl (fun acc b => dfsStepW P b acc
      (pairWord x (pairWord (List.replicate (P.sBound x.length) true)
        (List.replicate (P.cBound x.length) true))))
      (pairWord rem0 (pairWord [] (pairWord (pairWord (List.replicate P.startState.val true)
        (pairWord [] (pairWord [] (pairWord [] (pairWord (List.replicate (P.sBound x.length) false)
          ((r ++ List.replicate (P.cBound x.length) false).take (P.cBound x.length))))))) [])))) =
      pairWord (encodeWordList (res.1.map encNodeW)) (encodeWordList (res.2.map encNodeW)) := by
    rw [hinit0]
    exact hfold
  have hproc_eq : fstWord (sndWord (rem0.foldl (fun acc b => dfsStepW P b acc
      (pairWord x (pairWord (List.replicate (P.sBound x.length) true)
        (List.replicate (P.cBound x.length) true))))
      (pairWord rem0 (pairWord [] (pairWord (pairWord (List.replicate P.startState.val true)
        (pairWord [] (pairWord [] (pairWord [] (pairWord (List.replicate (P.sBound x.length) false)
          ((r ++ List.replicate (P.cBound x.length) false).take (P.cBound x.length))))))) []))))) =
      encodeWordList (res.1.map encNodeW) := by
    rw [hbody_eq, fstWord_pairWord]
  have hst_eq : sndWord (sndWord (rem0.foldl (fun acc b => dfsStepW P b acc
      (pairWord x (pairWord (List.replicate (P.sBound x.length) true)
        (List.replicate (P.cBound x.length) true))))
      (pairWord rem0 (pairWord [] (pairWord (pairWord (List.replicate P.startState.val true)
        (pairWord [] (pairWord [] (pairWord [] (pairWord (List.replicate (P.sBound x.length) false)
          ((r ++ List.replicate (P.cBound x.length) false).take (P.cBound x.length))))))) []))))) =
      encodeWordList (res.2.map encNodeW) := by
    rw [hbody_eq, sndWord_pairWord]
  dsimp only [rem0, bW] at hproc_eq hst_eq
  rw [hproc_eq, hst_eq]
  have hinv := dfsAux_invariant M x τ (clocked_ndStep_length_le P x.length x)
    (2 * P.cleanBound x.length) [] [u0]
    List.nodup_nil (List.nodup_singleton _) (by simp) (by simp)
    (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact reach_refl _ _ _)
    (by dsimp only [u0]; simp) (by simp)
  have henc_empty : ∀ ls : List (CleanCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) ×
      (Fin (P.cBound x.length) → Bool)), (encodeWordList (ls.map encNodeW)).isEmpty = ls.isEmpty := by
    intro ls
    cases ls with
    | nil => rfl
    | cons v vs => simp [encodeWordList, pairWord_isEmpty_false]
  let accKeys := encodeWordList
    (((List.finRange P.numStates).filter fun q => P.halted q && P.accept q).map
      fun q => List.replicate q.val true)
  let okAccept : Word → Word → Bool := fun _ nodeW => memWordListW (fstWord nodeW) accKeys == [true]
  let found := (listSearchRaw okAccept (fun _ _ => [true]) (encodeWordList (res.1.map encNodeW)) []).tail
  have hfound_iff : (found == [true]) = true ↔
      ∃ v ∈ res.1, P.halted v.1.state = true ∧ P.accept v.1.state = true := by
    dsimp only [found]
    rw [listSearchRaw_spec]
    have hok_iff : ∀ v : CleanCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) ×
        (Fin (P.cBound x.length) → Bool),
        okAccept [] (encNodeW v) = true ↔ P.halted v.1.state = true ∧ P.accept v.1.state = true := by
      intro v
      dsimp only [okAccept, accKeys, encNodeW]
      rw [fstWord_pairWord, memWordListW_spec]
      by_cases hm : List.replicate v.1.state.val true ∈
          (((List.finRange P.numStates).filter fun q => P.halted q && P.accept q).map
            fun q => List.replicate q.val true)
      · simp [hm, (mem_accKeys_iff P v.1.state).mp hm]
      · simp only [hm, ↓reduceIte]
        have hfalse : (([] == [true]) = true) ↔ False := by decide
        rw [hfalse, false_iff, not_and]
        intro hh ha
        exact hm ((mem_accKeys_iff P v.1.state).mpr ⟨hh, ha⟩)
    cases hfd : (res.1.map encNodeW).find? (okAccept []) with
    | none =>
        simp only [List.find?_eq_none, List.mem_map] at hfd
        simp only [beq_iff_eq, reduceCtorEq, false_iff, not_exists, not_and]
        intro v hv hh ha
        exact absurd ((hok_iff v).mpr ⟨hh, ha⟩) (hfd (encNodeW v) ⟨v, hv, rfl⟩)
    | some w =>
        have hmem := List.mem_of_find?_eq_some hfd
        have hok := List.find?_some hfd
        rcases List.mem_map.mp hmem with ⟨v, hv, rfl⟩
        simp only [beq_self_eq_true, true_iff]
        exact ⟨v, hv, (hok_iff v).mp hok⟩
  rw [henc_empty res.2]
  constructor
  · intro b hb
    cases hst : res.2.isEmpty
    · simp [hst] at hb
    · simp only [hst, ↓reduceIte] at hb
      have hnil : res.2 = [] := by cases hres2 : res.2 <;> simp [hres2] at hst ⊢
      obtain ⟨hreach1, hreach2⟩ := hinv.1 hnil
      by_cases hfd : found = [true]
      · have hfd_raw := hfd
        dsimp only [found, okAccept, accKeys] at hfd_raw
        simp only [hfd_raw, beq_self_eq_true, ↓reduceIte, List.cons.injEq, and_true] at hb
        subst hb
        simp only [true_iff]
        obtain ⟨v, hv, hh, ha⟩ := hfound_iff.mp (beq_iff_eq.mpr hfd)
        exact ⟨v, hreach1 v hv, hh, ha⟩
      · have hfdb : (found == [true]) = false := beq_eq_false_iff_ne.mpr hfd
        have hfdb_raw := hfdb
        dsimp only [found, okAccept, accKeys] at hfdb_raw
        simp only [hfdb_raw, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, and_true] at hb
        subst hb
        simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro v hv hh ha
        exact hfd (beq_iff_eq.mp (hfound_iff.mpr ⟨v, hreach2 v hv, hh, ha⟩))
  · intro hcard
    have hnil : res.2 = [] := by
      by_contra hne
      obtain ⟨u₀, _, hnd, hreach, hlen⟩ := hinv.2 hne
      have hsub : (u₀ :: res.1).toFinset ⊆ reachableFinset M x τ := by
        intro v hv
        rw [List.mem_toFinset] at hv
        rw [mem_reachableFinset]
        exact hreach v hv
      have hcard_le : (u₀ :: res.1).length ≤ (reachableFinset M x τ).card := by
        rw [← List.toFinset_card_of_nodup hnd]
        exact Finset.card_le_card hsub
      dsimp only [res] at hcard_le
      rw [List.length_cons, hlen, List.length_nil, Nat.zero_add] at hcard_le
      omega
    simp only [hnil, List.isEmpty_nil, ↓reduceIte]
    by_cases hfd : found = [true]
    · have hfd_raw := hfd
      dsimp only [found, okAccept, accKeys] at hfd_raw
      exact Or.inl (by simp [hfd_raw])
    · have hfdb_raw : (found == [true]) = false := beq_eq_false_iff_ne.mpr hfd
      dsimp only [found, okAccept, accKeys] at hfdb_raw
      exact Or.inr (by simp [hfdb_raw])

private theorem countP_wordsOfLen_ge_card_filter (m : Nat)
    (Q : (Fin m → Bool) → Bool) :
    (Finset.univ.filter fun τ : Fin m → Bool => Q τ = true).card ≤
      (PNP.ConstructiveKarpLipton.wordsOfLen m).countP
        (fun r => Q (fun i : Fin m => r.getD i.val false)) := by
  let S_list := (PNP.ConstructiveKarpLipton.wordsOfLen m).filter
    (fun r => Q (fun i : Fin m => r.getD i.val false))
  have hnodup : S_list.Nodup := (PNP.ConstructiveKarpLipton.wordsOfLen_nodup m).filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hnodup]
  let f : (Fin m → Bool) → Word := fun τ => (List.finRange m).map τ
  have hf_inj : Function.Injective f := by
    intro τ₁ τ₂ h
    ext i
    have hi := congrArg (·[i.val]?) h
    simpa [f, List.getElem?_map, i.isLt] using hi
  have hf_inv2 : ∀ (τ : Fin m → Bool), (fun i : Fin m => List.getD (f τ) i.val false) = τ := fun τ => by
    ext i
    rw [List.getD_eq_getElem?_getD]
    simp [f, i.isLt]
  refine Finset.card_le_card_of_injOn f (fun τ hτ => ?_) fun τ₁ _ τ₂ _ h => hf_inj h
  rw [Finset.mem_coe, Finset.mem_filter] at hτ
  rw [Finset.mem_coe, List.mem_toFinset]
  dsimp only [S_list]
  rw [List.mem_filter, PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff]
  refine ⟨by simp [f], ?_⟩
  have hfn2 : (fun i : Fin m => (f τ).getD i.val false) = τ := hf_inv2 τ
  rw [hfn2]
  exact hτ.2

/-- **Repaired Uniform Unconditional `CNL ⊆ ZPP` (`BKLS '16`, Theorem 6):**
every language in graph-reachability `ClockedInCNL_Graph` is decided in zero-error
probabilistic polynomial time (`ClockedInZPP`) by a physical `BinaryMachine` transducer. -/
theorem clocked_bkls16_cnl_subset_zpp :
    ∀ {L : Word → Bool}, ClockedInCNL_Graph L → ClockedInZPP L := by
  intro L ⟨P, hP⟩
  refine ⟨P.cCoeff, P.cDeg, dfsEvalW P, (corePolyTimeFn_iff_bmPolyTimeFn _).mp (core_dfsEvalW P),
    fun x => ?_⟩
  let m := P.cBound x.length
  let M := P.toBKLS16Machine x.length
  have hdec := hP x
  dsimp only [ClockedNDCatTM.cBound]
  refine ⟨fun r hr => ?_, ?_⟩
  · have hsp := (dfsEvalW_spec P x r hr).1
    refine ⟨fun ht => ?_, fun hf => ?_⟩
    · have hex := (hsp true ht).mp rfl
      cases hLx : L x
      · obtain ⟨u, hru, hhu, hau⟩ := hex
        have hfa := hdec.2.2.2 hLx (fun i => r.getD i.val false) u.1 u.2 hhu hru
        rw [hfa] at hau; cases hau
      · rfl
    · cases hLx : L x
      · rfl
      · exfalso
        obtain ⟨q, hq, ha, hrq⟩ := hdec.2.2.1 hLx (fun i => r.getD i.val false)
        have hfalse := (hsp false hf).mpr ⟨(q, fun i => r.getD i.val false), hrq, hq, ha⟩
        cases hfalse
  · have : Nonempty (CleanCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)) :=
      ⟨M.start⟩
    have : Nonempty (Fin (P.cBound x.length) → Bool) := ⟨fun _ => false⟩
    have hmaj := good_tapes_strict_majority M x hdec.1 hdec.2.1
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, card_cleanCatCfg] at hmaj
    have hclean_eq : P.numStates * (x.length + 2) * max (P.sBound x.length) 1 *
        max (P.cBound x.length) 1 * 2 ^ P.sBound x.length = P.cleanBound x.length := rfl
    rw [hclean_eq] at hmaj
    let Q : (Fin m → Bool) → Bool := fun τ =>
      decide ((reachableFinset M x τ).card ≤ 2 * P.cleanBound x.length)
    have hcard_le : (Finset.univ.filter fun τ : Fin m → Bool =>
        (reachableFinset M x τ).card ≤ 2 * P.cleanBound x.length).card ≤
        (Finset.univ.filter fun τ : Fin m → Bool => Q τ = true).card := by
      refine Finset.card_le_card fun τ hτ => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Q, decide_eq_true_eq] at hτ ⊢
      exact hτ
    have hcnt1 := le_trans hcard_le (countP_wordsOfLen_ge_card_filter m Q)
    have hcnt2 : (PNP.ConstructiveKarpLipton.wordsOfLen m).countP
          (fun r => Q (fun i : Fin m => r.getD i.val false)) ≤
        (PNP.ConstructiveKarpLipton.wordsOfLen m).countP
          (fun r => decide (dfsEvalW P x r = [true] ∨ dfsEvalW P x r = [false])) := by
      rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
      have hlen : ∀ r ∈ (PNP.ConstructiveKarpLipton.wordsOfLen m).filter
          (fun r => Q (fun i : Fin m => r.getD i.val false)),
          r ∈ (PNP.ConstructiveKarpLipton.wordsOfLen m).filter
            (fun r => decide (dfsEvalW P x r = [true] ∨ dfsEvalW P x r = [false])) := by
        intro r hr
        rw [List.mem_filter] at hr ⊢
        refine ⟨hr.1, decide_eq_true ?_⟩
        have hr_len : r.length = P.cBound x.length :=
          (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff _ _).mp hr.1
        have hq := of_decide_eq_true hr.2
        exact (dfsEvalW_spec P x r hr_len).2 hq
      have hn1 : ((PNP.ConstructiveKarpLipton.wordsOfLen m).filter
          (fun r => Q (fun i : Fin m => r.getD i.val false))).Nodup :=
        (PNP.ConstructiveKarpLipton.wordsOfLen_nodup m).filter _
      rw [← List.toFinset_card_of_nodup hn1]
      have hn2 : ((PNP.ConstructiveKarpLipton.wordsOfLen m).filter
          (fun r => decide (dfsEvalW P x r = [true] ∨ dfsEvalW P x r = [false]))).Nodup :=
        (PNP.ConstructiveKarpLipton.wordsOfLen_nodup m).filter _
      rw [← List.toFinset_card_of_nodup hn2]
      refine Finset.card_le_card fun r hr => ?_
      rw [List.mem_toFinset] at hr ⊢
      exact hlen r hr
    have hfin : 2 ^ m < 2 * (Finset.univ.filter fun τ : Fin m → Bool =>
        (reachableFinset M x τ).card ≤ 2 * P.cleanBound x.length).card := hmaj
    have hfin' : 2 ^ m < 2 * (PNP.ConstructiveKarpLipton.wordsOfLen m).countP
        (fun r => decide (dfsEvalW P x r = [true] ∨ dfsEvalW P x r = [false])) :=
      lt_of_lt_of_le hfin (Nat.mul_le_mul_left 2 (le_trans hcnt1 hcnt2))
    simpa only [m, ClockedNDCatTM.cBound] using hfin'

/-- **Repaired Uniform `CNL ⊆ ZPP` (`BKLS '16`):**
combines `clocked_cnl_subset_cnl_graph` with `clocked_bkls16_cnl_subset_zpp`. -/
theorem clocked_cnl_subset_zpp :
    ∀ {L : Word → Bool}, ClockedInCNL L → ClockedInZPP L :=
  fun hL => clocked_bkls16_cnl_subset_zpp (clocked_cnl_subset_cnl_graph hL)

end ClockedBKLS16ZPP

/-! ## Section 2: Step-Local `FMST '25` Lossy Catalytic Compression Hierarchy -/

section ClockedFMST25

private theorem sliceStep_halted {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word)
    (cfg : SliceCatCfg x.length s c) (hh : M.halted cfg.state = true) :
    sliceStep M x cfg = cfg := by
  simp [sliceStep, hh]

private theorem sliceExec_add {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word) (t₁ t₂ : Nat)
    (cfg : SliceCatCfg x.length s c) :
    sliceExec M x (t₁ + t₂) cfg = sliceExec M x t₂ (sliceExec M x t₁ cfg) := by
  dsimp only [sliceExec]
  rw [Nat.add_comm, Function.iterate_add_apply]

private theorem sliceExec_one {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word)
    (cfg : SliceCatCfg x.length s c) :
    sliceExec M x 1 cfg = sliceStep M x cfg := rfl

private theorem sliceExec_succ {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word) (t : Nat)
    (cfg : SliceCatCfg x.length s c) :
    sliceExec M x (t + 1) cfg = sliceStep M x (sliceExec M x t cfg) := by
  dsimp only [sliceExec]
  rw [Function.iterate_succ_apply']

private theorem sliceExec_halted {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word)
    (cfg : SliceCatCfg x.length s c) (hh : M.halted cfg.state = true) :
    ∀ t : Nat, sliceExec M x t cfg = cfg
  | 0 => rfl
  | t + 1 => by
      rw [sliceExec_succ, sliceExec_halted M x cfg hh t, sliceStep_halted M x cfg hh]

private theorem readInput_flipLastBit_lt : ∀ (x : Word) (pos : Nat),
    pos < x.length → readInput (flipLastBit x) pos = readInput x pos
  | [], _, h => by simp at h
  | [a], pos, hp => by
      have hp0 : pos = 0 := by simp at hp; omega
      subst hp0; simp [readInput]
  | a :: b :: bs, 0, _ => by simp [readInput]
  | a :: b :: bs, k + 1, hp => by
      cases k with
      | zero => simp [readInput, flipLastBit]
      | succ m =>
          have hm : m + 1 < (b :: bs).length := by simp at hp ⊢; omega
          simpa [readInput, flipLastBit] using readInput_flipLastBit_lt (b :: bs) (m + 1) hm

private theorem sliceExec_inHead_le {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word)
    (τ : Fin c → Bool) : ∀ t : Nat,
    (sliceExec M x t (initSliceCfg x.length s c M τ)).inHead.val ≤ t
  | 0 => Nat.zero_le _
  | t + 1 => by
      rw [sliceExec_succ]
      dsimp only [sliceStep]
      split_ifs with hh
      · exact le_trans (sliceExec_inHead_le M x τ t) (Nat.le_succ _)
      · have ih := sliceExec_inHead_le M x τ t
        let cfg := sliceExec M x t (initSliceCfg x.length s c M τ)
        have hmv : applyMove x.length cfg.inHead.val
            (M.delta cfg.state (readInput x cfg.inHead.val) (readTapeBit cfg.catTape cfg.catHead)).2.1 ≤
            cfg.inHead.val + 1 := by
          cases (M.delta cfg.state (readInput x cfg.inHead.val) (readTapeBit cfg.catTape cfg.catHead)).2.1
          · simp [applyMove]; omega
          · simp [applyMove]
          · simp [applyMove]; split_ifs <;> omega
        dsimp only [cfg] at hmv
        exact le_trans hmv (by omega)

private theorem sliceExec_eq_flipLastBit_cast {s c : Nat} (M : ClockedCatSliceTM s c)
    (x : Word) (τ : Fin c → Bool) :
    ∀ t : Nat, t < x.length →
      let c1 := sliceExec M x t (initSliceCfg x.length s c M τ)
      let c2 := sliceExec M (flipLastBit x) t (initSliceCfg (flipLastBit x).length s c M τ)
      c2.state = c1.state ∧ c2.inHead.val = c1.inHead.val ∧ c2.catHead = c1.catHead ∧
        c2.catTape = c1.catTape
  | 0, _ => ⟨rfl, rfl, rfl, rfl⟩
  | t + 1, ht => by
      have ih := sliceExec_eq_flipLastBit_cast M x τ t (by omega)
      rcases ih with ⟨hst, hin, hch, hct⟩
      rw [sliceExec_succ, sliceExec_succ]
      dsimp only [sliceStep]
      have hin_le : (sliceExec M x t (initSliceCfg x.length s c M τ)).inHead.val ≤ t :=
        sliceExec_inHead_le M x τ t
      have hsym : readInput (flipLastBit x)
          (sliceExec M (flipLastBit x) t (initSliceCfg (flipLastBit x).length s c M τ)).inHead.val =
          readInput x (sliceExec M x t (initSliceCfg x.length s c M τ)).inHead.val := by
        rw [hin]
        exact readInput_flipLastBit_lt x _ (by omega)
      by_cases hh : M.halted (sliceExec M x t (initSliceCfg x.length s c M τ)).state = true
      · have hh2 : M.halted (sliceExec M (flipLastBit x) t
            (initSliceCfg (flipLastBit x).length s c M τ)).state = true := hst ▸ hh
        simp only [hh, hh2, ↓reduceIte]
        exact ⟨hst, hin, hch, hct⟩
      · have hh2 : M.halted (sliceExec M (flipLastBit x) t
            (initSliceCfg (flipLastBit x).length s c M τ)).state = false := by
          rw [hst]; exact Bool.eq_false_iff.mpr hh
        have hhf : M.halted (sliceExec M x t (initSliceCfg x.length s c M τ)).state = false :=
          Bool.eq_false_iff.mpr hh
        simp only [hhf, Bool.false_eq_true, ↓reduceIte, hst, hsym, hch, hct]
        refine ⟨trivial, ?_, trivial, trivial⟩
        dsimp only [stepInputHead]
        rw [hin, flipLastBit_length x]

/-- **Sublinear-Time Slice Blindness (`FMST '25`):**
in strictly fewer than `n` steps (`t < n`), a single-input-head `ClockedCatSliceTM` cannot reach
the last input bit `x[n - 1]`, so flipping `x[n - 1]` preserves `state`, `catHead`, and `catTape`
identically while flipping `wordParity`. -/
theorem clocked_fmst25_t0_blindness {s c n t : Nat} (M : ClockedCatSliceTM s c)
    (ht : t < n) (x : Word) (hx : x.length = n) (τ : Fin c → Bool) :
    let cfg1 := sliceExec M x t (initSliceCfg x.length s c M τ)
    let cfg2 := sliceExec M (flipLastBit x) t (initSliceCfg (flipLastBit x).length s c M τ)
    cfg2.state = cfg1.state ∧ cfg2.catHead = cfg1.catHead ∧ cfg2.catTape = cfg1.catTape ∧
      wordParity (flipLastBit x) ≠ wordParity x := by
  have h := sliceExec_eq_flipLastBit_cast M x τ t (hx ▸ ht)
  exact ⟨h.1, h.2.2.1, h.2.2.2, wordParity_flipLastBit x (by omega)⟩

/-- **Sharp `s = 1` Clean-Bit Obstruction (`FMST '25`):**
at `s = 1` clean bit (`2` states) with `c = 0` catalytic bits, `ClockedCatSliceTM 1 0` cannot even
decide `wordParity` on length-`1` inputs. -/
theorem clocked_fmst25_s1_sharp_obstruction :
    ¬ (∀ L : Word → Bool, ClockedInDetSpace (fun _ => 1) L) := by
  intro hall
  obtain ⟨M, hM⟩ := hall wordParity 1
  let τ0 : Fin 0 → Bool := Fin.elim0
  obtain ⟨t0, ht0_h, _, ht0_a⟩ := hM [false] rfl τ0
  obtain ⟨t1, ht1_h, _, ht1_a⟩ := hM [true] rfl τ0
  simp only [wordParity_false, List.length_cons, List.length_nil] at ht0_a
  simp only [wordParity_true, List.length_cons, List.length_nil] at ht1_a
  let s0 := (sliceExec M [false] t0 (initSliceCfg 1 1 0 M τ0)).state
  let s1 := (sliceExec M [true] t1 (initSliceCfg 1 1 0 M τ0)).state
  have hne : s0 ≠ s1 := by
    intro heq
    have h01 := congrArg M.accept heq
    dsimp only [s0, s1] at h01
    rw [ht0_a, ht1_a] at h01
    cases h01
  have hne_val : s0.val ≠ s1.val := fun hv => hne (Fin.ext hv)
  have hms : M.start.val < 2 := M.start.isLt
  have ha0 : s0.val < 2 := s0.isLt
  have ha1 : s1.val < 2 := s1.isLt
  have hdiff : M.start = s0 ∨ M.start = s1 := by
    by_cases h0 : M.start.val = s0.val
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by omega))
  rcases hdiff with hst0 | hst1
  · have hmh : M.halted M.start = true := hst0 ▸ ht0_h
    have hcs1 : sliceExec M [true] t1 (initSliceCfg 1 1 0 M τ0) = initSliceCfg 1 1 0 M τ0 :=
      sliceExec_halted M [true] (initSliceCfg 1 1 0 M τ0) hmh t1
    have hs1_eq : s1 = M.start := congrArg SliceCatCfg.state hcs1
    exact hne (hst0.symm.trans hs1_eq.symm)
  · have hmh : M.halted M.start = true := hst1 ▸ ht1_h
    have hcs0 : sliceExec M [false] t0 (initSliceCfg 1 1 0 M τ0) = initSliceCfg 1 1 0 M τ0 :=
      sliceExec_halted M [false] (initSliceCfg 1 1 0 M τ0) hmh t0
    have hs0_eq : s0 = M.start := congrArg SliceCatCfg.state hcs0
    exact hne (hs0_eq.trans hst1)

private def paritySliceTM : ClockedCatSliceTM 2 0 where
  start := ⟨0, by decide⟩
  halted q := decide (2 ≤ q.val)
  accept q := decide (q.val = 3)
  delta q sym _ :=
    if q.val = 0 then
      match sym with
      | .leftEnd => (⟨0, by decide⟩, .right, false, .stay)
      | .bit false => (⟨0, by decide⟩, .right, false, .stay)
      | .bit true => (⟨1, by decide⟩, .right, false, .stay)
      | .rightEnd => (⟨2, by decide⟩, .stay, false, .stay)
    else if q.val = 1 then
      match sym with
      | .leftEnd => (⟨1, by decide⟩, .right, false, .stay)
      | .bit false => (⟨1, by decide⟩, .right, false, .stay)
      | .bit true => (⟨0, by decide⟩, .right, false, .stay)
      | .rightEnd => (⟨3, by decide⟩, .stay, false, .stay)
    else (q, .stay, false, .stay)

private theorem paritySliceTM_scan_prefix (x : Word) (τ : Fin 0 → Bool) :
    ∀ k : Nat, k ≤ x.length →
      let cfg := sliceExec paritySliceTM x (k + 1) (initSliceCfg x.length 2 0 paritySliceTM τ)
      cfg.state = (if (x.take k).foldl xor false then ⟨1, by decide⟩ else ⟨0, by decide⟩) ∧
        cfg.inHead.val = k + 1
  | 0, _ => by
      simp [sliceExec, sliceStep, paritySliceTM, initSliceCfg, readInput, stepInputHead, applyMove]
  | k + 1, hk => by
      have ih := paritySliceTM_scan_prefix x τ k (by omega)
      have htake : (x.take (k + 1)).foldl xor false =
          xor ((x.take k).foldl xor false) (x[k]'(by omega)) := by
        rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          List.foldl_append]
        simp
      have hk_lt : k < x.length := by omega
      have hread : readInput x (k + 1) = .bit (x[k]'hk_lt) := by
        simp [readInput, List.getElem?_eq_getElem hk_lt]
      dsimp only
      rw [sliceExec_succ]
      let cfg := sliceExec paritySliceTM x (k + 1) (initSliceCfg x.length 2 0 paritySliceTM τ)
      change (sliceStep paritySliceTM x cfg).state = _ ∧ (sliceStep paritySliceTM x cfg).inHead.val = k + 2
      rcases ih with ⟨hst, hin_val⟩
      have hne_halt : paritySliceTM.halted cfg.state = false := by
        dsimp only [cfg]; rw [hst]; cases (x.take k).foldl xor false <;> rfl
      have hread_cfg : readInput x cfg.inHead.val = .bit (x[k]'hk_lt) := by
        dsimp only [cfg]; rw [hin_val, hread]
      dsimp only [sliceStep]
      simp only [hne_halt, Bool.false_eq_true, ↓reduceIte, hread_cfg]
      refine ⟨?_, ?_⟩
      · dsimp only [cfg]; rw [hst]
        cases hpar : (x.take k).foldl xor false <;> cases hx : x[k]'hk_lt <;>
          simp [htake, hpar, hx, paritySliceTM]
      · dsimp only [stepInputHead, applyMove, cfg]
        rw [hst, hin_val]
        cases hpar : (x.take k).foldl xor false <;> cases hx : x[k]'hk_lt <;>
          simp [paritySliceTM, show k + 1 < x.length + 1 from by omega]

/-- **Constructive `s = 2` Parity Decidability (`FMST '25`):**
at `s = 2` clean bits (`4` states), `ClockedCatSliceTM 2 0` decides `wordParity` at every input
length `n`. -/
theorem clocked_fmst25_s2_parity_decidable :
    ClockedInDetSpace (fun _ => 2) wordParity := by
  intro n
  refine ⟨paritySliceTM, fun x hx τ => ?_⟩
  have hscan := paritySliceTM_scan_prefix x τ x.length (le_refl _)
  refine ⟨x.length + 2, ?_⟩
  rw [sliceExec_succ]
  let cfg := sliceExec paritySliceTM x (x.length + 1) (initSliceCfg x.length 2 0 paritySliceTM τ)
  change paritySliceTM.halted (sliceStep paritySliceTM x cfg).state = true ∧ _ ∧
    paritySliceTM.accept (sliceStep paritySliceTM x cfg).state = wordParity x
  have hne_halt : paritySliceTM.halted cfg.state = false := by
    dsimp only [cfg]; rw [hscan.1]; cases (x.take x.length).foldl xor false <;> rfl
  have hread_cfg : readInput x cfg.inHead.val = .rightEnd := by
    dsimp only [cfg]; rw [hscan.2]; simp [readInput]
  dsimp only [sliceStep]
  simp only [hne_halt, Bool.false_eq_true, ↓reduceIte, hread_cfg]
  have hst : cfg.state = if wordParity x then ⟨1, by decide⟩ else ⟨0, by decide⟩ := by
    dsimp only [cfg, wordParity]
    have h1 := hscan.1
    rw [List.take_length] at h1
    exact h1
  rw [hst]
  cases hpar : wordParity x <;> simp [paritySliceTM] <;>
    exact Finset.card_eq_zero.mpr (by ext i; exact Fin.elim0 i)

/-- **Zero-Error Equivalence (`FMST '25`):**
lossy catalytic slice computation with distortion bound `e = 0` is identically lossless `ClockedInCSPACE`. -/
theorem clocked_fmst25_zero_error_equiv (sFn cFn : Nat → Nat) (L : Word → Bool) :
    ClockedInLCSPACE sFn cFn (fun _ => 0) L ↔ ClockedInCSPACE sFn cFn L :=
  Iff.rfl

private def coordOfIdx (c idx j : Nat) : Nat :=
  (idx / (c + 1) ^ j) % (c + 1)

private def idxOfTuple (c : Nat) : (e : Nat) → (Fin e → Fin (c + 1)) → Nat
  | 0, _ => 0
  | e + 1, f => (f 0).val + (c + 1) * idxOfTuple c e (fun j => f j.succ)

private theorem idxOfTuple_lt (c : Nat) :
    ∀ (e : Nat) (f : Fin e → Fin (c + 1)), idxOfTuple c e f < (c + 1) ^ e
  | 0, _ => by simp [idxOfTuple]
  | e + 1, f => by
      have ih := idxOfTuple_lt c e (fun j => f j.succ)
      have h0 : (f 0).val < c + 1 := (f 0).isLt
      simp only [idxOfTuple, pow_succ']
      calc (f 0).val + (c + 1) * idxOfTuple c e (fun j => f j.succ)
          < (c + 1) + (c + 1) * idxOfTuple c e (fun j => f j.succ) := by omega
        _ = (c + 1) * (idxOfTuple c e (fun j => f j.succ) + 1) := by ring
        _ ≤ (c + 1) * (c + 1) ^ e := Nat.mul_le_mul_left _ (by omega)

private theorem coordOfIdx_idxOfTuple (c : Nat) :
    ∀ (e : Nat) (f : Fin e → Fin (c + 1)) (j : Fin e),
      coordOfIdx c (idxOfTuple c e f) j.val = (f j).val
  | 0, _, j => Fin.elim0 j
  | e + 1, f, j => by
      cases j using Fin.cases with
      | zero =>
          simp only [coordOfIdx, idxOfTuple, pow_zero, Nat.div_one, Fin.val_zero]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (f 0).isLt]
      | succ k =>
          have ih := coordOfIdx_idxOfTuple c e (fun i => f i.succ) k
          simp only [coordOfIdx, idxOfTuple, Fin.val_succ]
          rw [pow_succ', ← Nat.div_div_eq_div_mul]
          have hdiv : ((f 0).val + (c + 1) * idxOfTuple c e (fun i => f i.succ)) / (c + 1) =
              idxOfTuple c e (fun i => f i.succ) := by
            rw [Nat.add_comm, Nat.mul_add_div (Nat.succ_pos c), Nat.div_eq_of_lt (f 0).isLt,
              Nat.add_zero]
          rw [hdiv]
          exact ih

private def flipAt (c e idx pos : Nat) : Bool :=
  ((List.finRange e).countP fun j => decide (coordOfIdx c idx j.val = pos)) % 2 == 1

private theorem flipAt_weight_le (c e idx : Nat) :
    (Finset.univ.filter fun pos : Fin c => flipAt c e idx pos.val = true).card ≤ e := by
  by_cases he : e = 0
  · subst he
    have hempty : (Finset.univ.filter fun pos : Fin c => flipAt c 0 idx pos.val = true) = ∅ := by
      ext pos; simp [flipAt]
    simp [hempty]
  have he_pos : 0 < e := Nat.pos_of_ne_zero he
  have hmem : ∀ pos : Fin c, flipAt c e idx pos.val = true →
      ∃ j : Fin e, coordOfIdx c idx j.val = pos.val := by
    intro pos hp
    dsimp only [flipAt] at hp
    have hmod : ((List.finRange e).countP fun j => decide (coordOfIdx c idx j.val = pos.val)) % 2 = 1 :=
      beq_iff_eq.mp hp
    have hpos : 0 < ((List.finRange e).filter fun j => decide (coordOfIdx c idx j.val = pos.val)).length := by
      rw [← List.countP_eq_length_filter]; omega
    obtain ⟨j, hj_mem⟩ := List.length_pos_iff_exists_mem.mp hpos
    rw [List.mem_filter] at hj_mem
    exact ⟨j, of_decide_eq_true hj_mem.2⟩
  let S := Finset.univ.filter fun pos : Fin c => flipAt c e idx pos.val = true
  have hinj : ∀ pos ∈ S, ∃ j : Fin e, coordOfIdx c idx j.val = pos.val := fun pos h =>
    hmem pos (Finset.mem_filter.mp h).2
  have hcard : S.card ≤ (Finset.univ : Finset (Fin e)).card := by
    classical
    choose g hg using hinj
    refine Finset.card_le_card_of_injOn (fun pos => if h : pos ∈ S then g pos h else ⟨0, he_pos⟩)
      (fun _ _ => Finset.mem_univ _) fun p₁ hp₁ p₂ hp₂ heq => ?_
    simp only [Finset.mem_coe] at hp₁ hp₂
    simp only [hp₁, hp₂, ↓reduceDIte] at heq
    have h1 := hg p₁ hp₁
    have h2 := hg p₂ hp₂
    rw [heq] at h1
    exact Fin.ext (h1.symm.trans h2)
  simpa using hcard

private theorem list_eq_singleton_of_nodup {α : Type} {xs : List α} {a : α}
    (hnd : xs.Nodup) (h : ∀ x, x ∈ xs ↔ x = a) : xs = [a] := by
  cases xs with
  | nil => exact absurd ((h a).mpr rfl) (by simp)
  | cons x tl =>
      have hx : x = a := (h x).mp List.mem_cons_self
      subst hx
      cases tl with
      | nil => rfl
      | cons y _ =>
          have hy : y = x := (h y).mp (List.mem_cons_of_mem _ List.mem_cons_self)
          subst hy
          simp at hnd

private theorem countP_finRange_eq_one_of_nodup {c : Nat} (l : List (Fin c)) (hl : l.Nodup)
    (e : Nat) (hle : l.length ≤ e) :
    let f : Fin e → Fin (c + 1) := fun j =>
      if h : j.val < l.length then ⟨(l[j.val]'h).val, by omega⟩ else ⟨c, by omega⟩
    ∀ pos : Fin c,
      ((List.finRange e).countP fun j => decide ((f j).val = pos.val)) =
        if pos ∈ l then 1 else 0 := by
  intro f pos
  have hsub : ((List.finRange e).filter fun j => decide ((f j).val = pos.val)) =
      if h : pos ∈ l then
        [⟨l.idxOf pos, lt_of_lt_of_le (List.idxOf_lt_length_iff.mpr h) hle⟩]
      else [] := by
    have hnd : ((List.finRange e).filter fun j => decide ((f j).val = pos.val)).Nodup :=
      (List.nodup_finRange e).filter _
    by_cases hm : pos ∈ l
    · rw [dite_eq_left hm]
      let k0 : Nat := l.idxOf pos
      have hk0_lt : k0 < l.length := List.idxOf_lt_length_iff.mpr hm
      let j0 : Fin e := ⟨k0, lt_of_lt_of_le hk0_lt hle⟩
      have hj0_eq : (f j0).val = pos.val := by
        simp only [f, j0, hk0_lt, ↓reduceDIte]
        exact congrArg Fin.val (List.getElem_idxOf hk0_lt)
      have hall : ∀ j : Fin e,
          j ∈ (List.finRange e).filter (fun j => decide ((f j).val = pos.val)) ↔ j = j0 := by
        intro j
        simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
        constructor
        · intro hj
          by_cases hjl : j.val < l.length
          · simp only [f, hjl, ↓reduceDIte] at hj
            have heq_l : l[j.val]'hjl = pos := Fin.ext hj
            have heq_idx : l[j.val]'hjl = l[k0]'hk0_lt := heq_l.trans (List.getElem_idxOf hk0_lt).symm
            exact Fin.ext (hl.getElem_inj_iff.mp heq_idx)
          · simp only [f, hjl, ↓reduceDIte] at hj
            omega
        · rintro rfl; exact hj0_eq
      exact list_eq_singleton_of_nodup hnd hall
    · rw [dite_eq_right hm]
      rw [List.filter_eq_nil_iff]
      intro j _ hdec
      rw [decide_eq_true_eq] at hdec
      by_cases hjl : j.val < l.length
      · simp only [f, hjl, ↓reduceDIte] at hdec
        exact hm ((Fin.ext hdec) ▸ List.getElem_mem hjl)
      · simp only [f, hjl, ↓reduceDIte] at hdec
        omega
  rw [List.countP_eq_length_filter, hsub]
  split_ifs <;> simp

private theorem exists_idx_flipAt_eq {c e : Nat} (σ τ : Fin c → Bool) (hdist : hammingDist σ τ ≤ e) :
    ∃ idx : Fin ((c + 1) ^ e), ∀ i : Fin c, Bool.xor (σ i) (flipAt c e idx.val i.val) = τ i := by
  let diffList := (List.finRange c).filter fun i => decide (σ i ≠ τ i)
  have hlen : diffList.length ≤ e := by
    have heq : diffList.length = hammingDist σ τ := by
      dsimp only [diffList, hammingDist]
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange c).filter _)]
      congr 1
      ext i
      simp
    omega
  have hnd : diffList.Nodup := (List.nodup_finRange c).filter _
  let f : Fin e → Fin (c + 1) := fun j =>
    if h : j.val < diffList.length then ⟨(diffList[j.val]'h).val, by omega⟩ else ⟨c, by omega⟩
  let idxVal := idxOfTuple c e f
  refine ⟨⟨idxVal, idxOfTuple_lt c e f⟩, fun i => ?_⟩
  have hflip : flipAt c e idxVal i.val = decide (σ i ≠ τ i) := by
    dsimp only [flipAt]
    have hfn : (fun j : Fin e => decide (coordOfIdx c idxVal j.val = i.val)) =
        fun j : Fin e => decide ((f j).val = i.val) := by
      funext j
      rw [coordOfIdx_idxOfTuple c e f j]
    rw [hfn, countP_finRange_eq_one_of_nodup diffList hnd e hlen i]
    have hmem : i ∈ diffList ↔ σ i ≠ τ i := by
      simp [diffList]
    by_cases hne : σ i ≠ τ i
    · have hi : i ∈ diffList := hmem.mpr hne
      simp [hi, hne]
    · have hi : i ∉ diffList := fun hc => hne (hmem.mp hc)
      simp [hi, hne]
  rw [hflip]
  cases σ i <;> cases τ i <;> decide

private theorem stepBoundedHead_right_val {L : Nat} (pos : Fin (max L 1)) (h : pos.val + 1 < max L 1) :
    (stepBoundedHead L pos .right).val = pos.val + 1 := by
  simp [stepBoundedHead, h]

private theorem stepBoundedHead_left_val {L : Nat} (pos : Fin (max L 1)) :
    (stepBoundedHead L pos .left).val = pos.val - 1 := by
  simp [stepBoundedHead]

private theorem stepBoundedHead_stay_eq {L : Nat} (pos : Fin (max L 1)) :
    stepBoundedHead L pos .stay = pos := rfl

private theorem readTapeBit_eq {L : Nat} (t : Fin L → Bool) (pos : Fin (max L 1)) (h : pos.val < L) :
    readTapeBit t pos = t ⟨pos.val, h⟩ := by
  simp [readTapeBit, h]

private def padSliceClean {s s' c : Nat} (hs : s ≤ s') (M : ClockedCatSliceTM s c) :
    ClockedCatSliceTM s' c :=
  let hpow : 2 ^ s ≤ 2 ^ s' := Nat.pow_le_pow_right (by decide) hs
  let dec : Fin (2 ^ s') → Option (Fin (2 ^ s)) := fun q =>
    if h : q.val < 2 ^ s then some ⟨q.val, h⟩ else none
  { start := Fin.castLE hpow M.start
    halted := fun q => match dec q with | none => true | some a => M.halted a
    accept := fun q => match dec q with | none => false | some a => M.accept a
    delta := fun q sym bit =>
      match dec q with
      | none => (q, .stay, bit, .stay)
      | some a =>
          let tr := M.delta a sym bit
          (Fin.castLE hpow tr.1, tr.2.1, tr.2.2.1, tr.2.2.2) }

private theorem stepInputHead_stay_eq {len : Nat} (pos : Fin (len + 2)) :
    stepInputHead len pos .stay = pos := Fin.ext rfl

private theorem padSliceClean_exec {s s' c : Nat} (hs : s ≤ s') (M : ClockedCatSliceTM s c)
    (x : Word) (τ : Fin c → Bool) :
    ∀ t : Nat,
      (sliceExec (padSliceClean hs M) x t (initSliceCfg x.length s' c (padSliceClean hs M) τ)).state =
        Fin.castLE (Nat.pow_le_pow_right (by decide) hs)
          (sliceExec M x t (initSliceCfg x.length s c M τ)).state ∧
      (sliceExec (padSliceClean hs M) x t (initSliceCfg x.length s' c (padSliceClean hs M) τ)).inHead =
        (sliceExec M x t (initSliceCfg x.length s c M τ)).inHead ∧
      (sliceExec (padSliceClean hs M) x t (initSliceCfg x.length s' c (padSliceClean hs M) τ)).catHead =
        (sliceExec M x t (initSliceCfg x.length s c M τ)).catHead ∧
      (sliceExec (padSliceClean hs M) x t (initSliceCfg x.length s' c (padSliceClean hs M) τ)).catTape =
        (sliceExec M x t (initSliceCfg x.length s c M τ)).catTape
  | 0 => ⟨rfl, rfl, rfl, rfl⟩
  | t + 1 => by
      have ih := padSliceClean_exec hs M x τ t
      rcases ih with ⟨hst, hin, hch, hct⟩
      rw [sliceExec_succ, sliceExec_succ]
      set c1 := sliceExec M x t (initSliceCfg x.length s c M τ)
      set c2 := sliceExec (padSliceClean hs M) x t (initSliceCfg x.length s' c (padSliceClean hs M) τ)
      have hhalt_eq : (padSliceClean hs M).halted c2.state = M.halted c1.state := by
        have hlt := c1.state.isLt
        dsimp only [padSliceClean]
        rw [hst]
        simp [hlt]
      by_cases hh : M.halted c1.state = true
      · have hh2 : (padSliceClean hs M).halted c2.state = true := hhalt_eq.trans hh
        simp only [sliceStep, hh, hh2, ↓reduceIte]
        exact ⟨hst, hin, hch, hct⟩
      · have hhf : M.halted c1.state = false := Bool.eq_false_iff.mpr hh
        have hh2 : (padSliceClean hs M).halted c2.state = false := hhalt_eq.trans hhf
        have hlt : c1.state.val < 2 ^ s := c1.state.isLt
        simp only [sliceStep, hhf, hh2, Bool.false_eq_true, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_⟩
        · dsimp only [padSliceClean]; rw [hst, hin, hch, hct]; simp [hlt]
        · dsimp only [padSliceClean]; rw [hst, hin, hch, hct]; simp [hlt]
        · dsimp only [padSliceClean]; rw [hst, hin, hch, hct]; simp [hlt]
        · dsimp only [padSliceClean]; rw [hst, hin, hch, hct]; simp [hlt]

private theorem padSliceClean_halted {s s' c : Nat} (hs : s ≤ s') (M : ClockedCatSliceTM s c)
    (q : Fin (2 ^ s)) :
    (padSliceClean hs M).halted (Fin.castLE (Nat.pow_le_pow_right (by decide) hs) q) = M.halted q := by
  simp [padSliceClean, q.isLt]

private theorem padSliceClean_accept {s s' c : Nat} (hs : s ≤ s') (M : ClockedCatSliceTM s c)
    (q : Fin (2 ^ s)) :
    (padSliceClean hs M).accept (Fin.castLE (Nat.pow_le_pow_right (by decide) hs) q) = M.accept q := by
  simp [padSliceClean, q.isLt]

private noncomputable def encStateOf {α : Type} [Fintype α] {s : Nat}
    (hcard : Fintype.card α ≤ 2 ^ s) (a : α) : Fin (2 ^ s) :=
  Fin.castLE hcard (Fintype.equivFin α a)

private noncomputable def decStateOf {α : Type} [Fintype α] {s : Nat} (q : Fin (2 ^ s)) : Option α :=
  if h : q.val < Fintype.card α then some ((Fintype.equivFin α).symm ⟨q.val, h⟩) else none

private theorem decStateOf_encStateOf {α : Type} [Fintype α] {s : Nat}
    (hcard : Fintype.card α ≤ 2 ^ s) (a : α) :
    decStateOf (encStateOf hcard a) = some a := by
  have hlt : (Fintype.equivFin α a).val < Fintype.card α := (Fintype.equivFin α a).isLt
  simp [decStateOf, encStateOf, hlt]

private noncomputable def mkEncSliceTM {α : Type} [Fintype α] {s : Nat} (c : Nat)
    (hcard : Fintype.card α ≤ 2 ^ s) (initSt : α) (haltFn : α → Bool) (accFn : α → Bool)
    (transFn : α → TapeSym → Bool → α × HeadMove × Bool × HeadMove) : ClockedCatSliceTM s c where
  start := encStateOf hcard initSt
  halted q := match decStateOf q with | none => true | some st => haltFn st
  accept q := match decStateOf q with | none => false | some st => accFn st
  delta q sym bit :=
    match decStateOf q with
    | none => (q, .stay, bit, .stay)
    | some st =>
        let tr := transFn st sym bit
        (encStateOf hcard tr.1, tr.2.1, tr.2.2.1, tr.2.2.2)

private theorem mkEncSliceTM_halted {α : Type} [Fintype α] {s : Nat} (c : Nat)
    (hcard : Fintype.card α ≤ 2 ^ s) (initSt : α) (haltFn : α → Bool) (accFn : α → Bool)
    (transFn : α → TapeSym → Bool → α × HeadMove × Bool × HeadMove) (st : α) :
    (mkEncSliceTM c hcard initSt haltFn accFn transFn).halted (encStateOf hcard st) = haltFn st := by
  simp [mkEncSliceTM, decStateOf_encStateOf]

private theorem mkEncSliceTM_accept {α : Type} [Fintype α] {s : Nat} (c : Nat)
    (hcard : Fintype.card α ≤ 2 ^ s) (initSt : α) (haltFn : α → Bool) (accFn : α → Bool)
    (transFn : α → TapeSym → Bool → α × HeadMove × Bool × HeadMove) (st : α) :
    (mkEncSliceTM c hcard initSt haltFn accFn transFn).accept (encStateOf hcard st) = accFn st := by
  simp [mkEncSliceTM, decStateOf_encStateOf]

private theorem mkEncSliceTM_step {α : Type} [Fintype α] {s : Nat} (c : Nat)
    (hcard : Fintype.card α ≤ 2 ^ s) (initSt : α) (haltFn : α → Bool) (accFn : α → Bool)
    (transFn : α → TapeSym → Bool → α × HeadMove × Bool × HeadMove)
    (x : Word) (st : α) (hst : haltFn st = false) (inH : Fin (x.length + 2))
    (catH : Fin (max c 1)) (τ : Fin c → Bool) :
    sliceStep (mkEncSliceTM c hcard initSt haltFn accFn transFn) x
        ⟨encStateOf hcard st, inH, catH, τ⟩ =
      let tr := transFn st (readInput x inH.val) (readTapeBit τ catH)
      ⟨encStateOf hcard tr.1, stepInputHead x.length inH tr.2.1,
        stepBoundedHead c catH tr.2.2.2, writeTapeBit τ catH tr.2.2.1⟩ := by
  have hh : (mkEncSliceTM c hcard initSt haltFn accFn transFn).halted (encStateOf hcard st) = false :=
    (mkEncSliceTM_halted c hcard initSt haltFn accFn transFn st).trans hst
  simp only [sliceStep, hh, Bool.false_eq_true, ↓reduceIte]
  simp only [mkEncSliceTM, decStateOf_encStateOf]

private theorem first_halt_slice {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word)
    (τ : Fin c → Bool) :
    ∀ t : Nat, M.halted (sliceExec M x t (initSliceCfg x.length s c M τ)).state = true →
      ∃ t0 : Nat, t0 ≤ t ∧
        M.halted (sliceExec M x t0 (initSliceCfg x.length s c M τ)).state = true ∧
        ∀ u : Nat, u < t0 →
          M.halted (sliceExec M x u (initSliceCfg x.length s c M τ)).state = false
  | 0, hh => ⟨0, le_refl _, hh, fun _ hu => by omega⟩
  | t + 1, hh => by
      by_cases hprev : M.halted (sliceExec M x t (initSliceCfg x.length s c M τ)).state = true
      · obtain ⟨t0, hle, hh0, hmin⟩ := first_halt_slice M x τ t hprev
        exact ⟨t0, Nat.le_succ_of_le hle, hh0, hmin⟩
      · refine ⟨t + 1, le_refl _, hh, fun u hu => ?_⟩
        by_cases hlt : u < t
        · by_contra hne
          have ht_halt := Bool.eq_true_of_not_eq_false hne
          have hst : sliceExec M x t (initSliceCfg x.length s c M τ) =
              sliceExec M x u (initSliceCfg x.length s c M τ) := by
            obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt hlt)
            rw [hd, sliceExec_add]
            exact sliceExec_halted M x _ ht_halt d
          exact hprev (hst ▸ ht_halt)
        · have hu_eq : u = t := by omega
          subst hu_eq
          exact Bool.eq_false_iff.mpr hprev

private def vanderAdd (p M : Nat) {c : Nat} (synd : Fin M → ZMod p) (pos : Fin c) (b : Bool) :
    Fin M → ZMod p :=
  fun k => synd k + (if b then (1 : ZMod p) else 0) * ((pos.val + 1 : Nat) : ZMod p) ^ k.val

private def partialVanderSynd (p M : Nat) {c : Nat} (τ : Fin c → Bool) (j : Nat) : Fin M → ZMod p :=
  fun k => ∑ i : Fin c,
    if i.val < j then (if τ i then (1 : ZMod p) else 0) * ((i.val + 1 : Nat) : ZMod p) ^ k.val else 0

private theorem partialVanderSynd_zero (p M c : Nat) (τ : Fin c → Bool) :
    partialVanderSynd p M τ 0 = fun _ => 0 := by
  ext k; simp [partialVanderSynd]

private theorem partialVanderSynd_eq_full (p M c : Nat) (τ : Fin c → Bool) :
    partialVanderSynd p M τ c = vanderSyndrome p M τ := by
  ext k; simp [partialVanderSynd, vanderSyndrome]

private theorem partialVanderSynd_succ (p M : Nat) {c : Nat} (τ : Fin c → Bool) (j : Nat) (hj : j < c) :
    vanderAdd p M (partialVanderSynd p M τ j) ⟨j, hj⟩ (τ ⟨j, hj⟩) =
      partialVanderSynd p M τ (j + 1) := by
  ext k
  simp only [vanderAdd, partialVanderSynd]
  have hfn : (fun i : Fin c =>
      if i.val < j + 1 then (if τ i then (1 : ZMod p) else 0) * ((i.val + 1 : Nat) : ZMod p) ^ k.val
      else 0) = fun i : Fin c =>
      (if i.val < j then (if τ i then (1 : ZMod p) else 0) * ((i.val + 1 : Nat) : ZMod p) ^ k.val else 0) +
      (if i = ⟨j, hj⟩ then (if τ ⟨j, hj⟩ then (1 : ZMod p) else 0) * ((j + 1 : Nat) : ZMod p) ^ k.val
      else 0) := by
    ext i
    by_cases hlt : i.val < j
    · have hne : i ≠ ⟨j, hj⟩ := fun h => by subst h; exact Nat.lt_irrefl _ hlt
      simp [hlt, Nat.lt_succ_of_lt hlt, hne]
    · by_cases heq : i = ⟨j, hj⟩
      · subst heq; simp
      · have hnot : ¬ (i.val < j + 1) := by
          intro hc; have hv : i.val = j := by omega
          exact heq (Fin.ext hv)
        simp [hlt, heq, hnot]
  rw [hfn, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

private inductive VanderPhase (s c e p : Nat) : Type where
  | initSweep (pos : Fin c) (synd : Fin (2 * e) → ZMod p)
  | initRewind (pos : Fin c) (synd : Fin (2 * e) → ZMod p)
  | sim (q : Fin (2 ^ s)) (synd : Fin (2 * e) → ZMod p)
  | preTestRewind (acc : Bool) (rem : Fin c) (orig : Fin (2 * e) → ZMod p)
  | testSweep (acc : Bool) (idx : Fin ((c + 1) ^ e)) (pos : Fin c)
      (orig cur : Fin (2 * e) → ZMod p)
  | retryRewind (acc : Bool) (idx : Fin ((c + 1) ^ e)) (rem : Fin c)
      (orig : Fin (2 * e) → ZMod p)
  | matchRewind (acc : Bool) (idx : Fin ((c + 1) ^ e)) (rem : Fin c)
  | applyBack (acc : Bool) (idx : Fin ((c + 1) ^ e)) (pos : Fin c)
  | done (acc : Bool)
  deriving DecidableEq

private abbrev VanderTag (s c e p : Nat) : Type :=
  Fin 9 × Bool × Fin (2 ^ s) × Fin c × Fin ((c + 1) ^ e) ×
    (Fin (2 * e) → ZMod p) × (Fin (2 * e) → ZMod p)

private def vanderEncode {s c e p : Nat} (hc : 0 < c) : VanderPhase s c e p → VanderTag s c e p :=
  let zq : Fin (2 ^ s) := ⟨0, Nat.pow_pos (by decide)⟩
  let zc : Fin c := ⟨0, hc⟩
  let zi : Fin ((c + 1) ^ e) := ⟨0, Nat.pow_pos (Nat.succ_pos c)⟩
  let zs : Fin (2 * e) → ZMod p := fun _ => 0
  fun
  | .initSweep pos synd => (0, false, zq, pos, zi, synd, zs)
  | .initRewind pos synd => (1, false, zq, pos, zi, synd, zs)
  | .sim q synd => (2, false, q, zc, zi, synd, zs)
  | .preTestRewind acc rem orig => (3, acc, zq, rem, zi, orig, zs)
  | .testSweep acc idx pos orig cur => (4, acc, zq, pos, idx, orig, cur)
  | .retryRewind acc idx rem orig => (5, acc, zq, rem, idx, orig, zs)
  | .matchRewind acc idx rem => (6, acc, zq, rem, idx, zs, zs)
  | .applyBack acc idx pos => (7, acc, zq, pos, idx, zs, zs)
  | .done acc => (8, acc, zq, zc, zi, zs, zs)

private def vanderDecode? {s c e p : Nat} : VanderTag s c e p → Option (VanderPhase s c e p)
  | (⟨0, _⟩, _, _, pos, _, synd, _) => some (.initSweep pos synd)
  | (⟨1, _⟩, _, _, pos, _, synd, _) => some (.initRewind pos synd)
  | (⟨2, _⟩, _, q, _, _, synd, _) => some (.sim q synd)
  | (⟨3, _⟩, acc, _, rem, _, orig, _) => some (.preTestRewind acc rem orig)
  | (⟨4, _⟩, acc, _, pos, idx, orig, cur) => some (.testSweep acc idx pos orig cur)
  | (⟨5, _⟩, acc, _, rem, idx, orig, _) => some (.retryRewind acc idx rem orig)
  | (⟨6, _⟩, acc, _, rem, idx, _, _) => some (.matchRewind acc idx rem)
  | (⟨7, _⟩, acc, _, pos, idx, _, _) => some (.applyBack acc idx pos)
  | (⟨8, _⟩, acc, _, _, _, _, _) => some (.done acc)
  | _ => none

private theorem vanderDecode_vanderEncode {s c e p : Nat} (hc : 0 < c) (ph : VanderPhase s c e p) :
    vanderDecode? (vanderEncode hc ph) = some ph := by
  cases ph <;> rfl

private theorem vanderEncode_injective {s c e p : Nat} (hc : 0 < c) :
    Function.Injective (vanderEncode (s := s) (c := c) (e := e) (p := p) hc) := by
  intro a b h
  have h1 := congrArg vanderDecode? h
  rw [vanderDecode_vanderEncode hc a, vanderDecode_vanderEncode hc b] at h1
  exact Option.some.inj h1

private noncomputable instance instFintypeVanderPhase {s c e p : Nat} [Fact p.Prime] [NeZero c] :
    Fintype (VanderPhase s c e p) :=
  Fintype.ofInjective (vanderEncode (NeZero.pos c)) (vanderEncode_injective (NeZero.pos c))

private theorem card_vanderTag_le {s c e p : Nat} [Fact p.Prime] (hp2c : p ≤ 2 * c) :
    Fintype.card (VanderTag s c e p) ≤
      2 ^ (s + (5 * e + 2) * Nat.clog 2 (2 * c + 2) + 8) := by
  let W := Nat.clog 2 (2 * c + 2)
  have h2W : 2 * c + 2 ≤ 2 ^ W := Nat.le_pow_clog (by decide) (2 * c + 2)
  have hc_le : c ≤ 2 ^ W := le_trans (by omega) h2W
  have hc1_le : c + 1 ≤ 2 ^ W := le_trans (by omega) h2W
  have hp_le : p ≤ 2 ^ W := le_trans hp2c (le_trans (by omega) h2W)
  have hcard : Fintype.card (VanderTag s c e p) =
      18 * 2 ^ s * c * (c + 1) ^ e * p ^ (2 * e) * p ^ (2 * e) := by
    simp only [VanderTag, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
      Fintype.card_fun, ZMod.card]
    ring
  rw [hcard]
  calc 18 * 2 ^ s * c * (c + 1) ^ e * p ^ (2 * e) * p ^ (2 * e)
      ≤ 2 ^ 8 * 2 ^ s * 2 ^ W * (2 ^ W) ^ e * (2 ^ W) ^ (2 * e) * (2 ^ W) ^ (2 * e) := by
        gcongr
        decide
    _ ≤ 2 ^ (s + (5 * e + 2) * W + 8) := by
        simp only [← pow_mul, ← pow_add]
        apply Nat.pow_le_pow_right (by decide)
        dsimp only [W]
        nlinarith

private def vanderHalt {s c e p : Nat} : VanderPhase s c e p → Bool
  | .done _ => true
  | _ => false

private def vanderAcc {s c e p : Nat} : VanderPhase s c e p → Bool
  | .done acc => acc
  | _ => false

private def vanderTrans {s c e p : Nat} (M : ClockedCatSliceTM s c) (hc : 0 < c) :
    VanderPhase s c e p → TapeSym → Bool → VanderPhase s c e p × HeadMove × Bool × HeadMove
  | .initSweep pos synd, _, bit =>
      let synd' := vanderAdd p (2 * e) synd pos bit
      if h : pos.val + 1 < c then (.initSweep ⟨pos.val + 1, h⟩ synd', .stay, bit, .right)
      else (.initRewind pos synd', .stay, bit, .stay)
  | .initRewind pos synd, _, bit =>
      if h : 0 < pos.val then (.initRewind ⟨pos.val - 1, by omega⟩ synd, .stay, bit, .left)
      else (.sim M.start synd, .stay, bit, .stay)
  | .sim q synd, sym, bit =>
      if M.halted q then (.preTestRewind (M.accept q) ⟨c - 1, by omega⟩ synd, .stay, bit, .stay)
      else
        let tr := M.delta q sym bit
        (.sim tr.1 synd, tr.2.1, tr.2.2.1, tr.2.2.2)
  | .preTestRewind acc rem orig, _, bit =>
      if h : 0 < rem.val then (.preTestRewind acc ⟨rem.val - 1, by omega⟩ orig, .stay, bit, .left)
      else (.testSweep acc ⟨0, Nat.pow_pos (Nat.succ_pos c)⟩ ⟨0, hc⟩ orig (fun _ => 0),
        .stay, bit, .stay)
  | .testSweep acc idx pos orig cur, _, bit =>
      let candBit := Bool.xor bit (flipAt c e idx.val pos.val)
      let cur' := vanderAdd p (2 * e) cur pos candBit
      if h : pos.val + 1 < c then (.testSweep acc idx ⟨pos.val + 1, h⟩ orig cur', .stay, bit, .right)
      else if cur' = orig then (.matchRewind acc idx ⟨c - 1, by omega⟩, .stay, bit, .stay)
      else (.retryRewind acc idx ⟨c - 1, by omega⟩ orig, .stay, bit, .stay)
  | .retryRewind acc idx rem orig, _, bit =>
      if h : 0 < rem.val then (.retryRewind acc idx ⟨rem.val - 1, by omega⟩ orig, .stay, bit, .left)
      else if hnext : idx.val + 1 < (c + 1) ^ e then
        (.testSweep acc ⟨idx.val + 1, hnext⟩ ⟨0, hc⟩ orig (fun _ => 0), .stay, bit, .stay)
      else (.done acc, .stay, bit, .stay)
  | .matchRewind acc idx rem, _, bit =>
      if h : 0 < rem.val then (.matchRewind acc idx ⟨rem.val - 1, by omega⟩, .stay, bit, .left)
      else (.applyBack acc idx ⟨0, hc⟩, .stay, bit, .stay)
  | .applyBack acc idx pos, _, bit =>
      let origBit := Bool.xor bit (flipAt c e idx.val pos.val)
      if h : pos.val + 1 < c then (.applyBack acc idx ⟨pos.val + 1, h⟩, .stay, origBit, .right)
      else (.done acc, .stay, origBit, .stay)
  | .done acc, _, bit => (.done acc, .stay, bit, .stay)

private theorem vander_initSweep_step {s c e p s' : Nat} [Fintype (VanderPhase s c e p)]
    (hcard : Fintype.card (VanderPhase s c e p) ≤ 2 ^ s') (M : ClockedCatSliceTM s c)
    (hc : 0 < c) (x : Word) (inH : Fin (x.length + 2)) (τ : Fin c → Bool) :
    let simM : ClockedCatSliceTM s' c :=
      mkEncSliceTM c hcard (.initSweep ⟨0, hc⟩ (fun _ => 0)) vanderHalt vanderAcc (vanderTrans M hc)
    ∀ (k : Nat) (hk : k < c),
      let pos : Fin c := ⟨k, hk⟩
      let catH : Fin (max c 1) := ⟨k, by omega⟩
      ∃ t : Nat,
        sliceExec simM x t ⟨encStateOf hcard (.initSweep pos (partialVanderSynd p (2 * e) τ k)),
          inH, catH, τ⟩ =
          ⟨encStateOf hcard (.initRewind ⟨c - 1, by omega⟩ (vanderSyndrome p (2 * e) τ)),
            inH, ⟨c - 1, by omega⟩, τ⟩ := by
  intro simM k hk
  induction hd : c - 1 - k generalizing k with
  | zero =>
      have hk_last : k = c - 1 := by omega
      subst hk_last
      refine ⟨1, ?_⟩
      rw [sliceExec_succ, sliceExec, Function.iterate_zero_apply]
      rw [mkEncSliceTM_step c hcard _ vanderHalt vanderAcc (vanderTrans M hc) x _ rfl]
      have hnot : ¬ ((c - 1) + 1 < c) := by omega
      have hread : readTapeBit τ ⟨c - 1, by omega⟩ = τ ⟨c - 1, hk⟩ := readTapeBit_eq τ _ hk
      have hsyn : vanderAdd p (2 * e) (partialVanderSynd p (2 * e) τ (c - 1)) ⟨c - 1, hk⟩
          (τ ⟨c - 1, hk⟩) = vanderSyndrome p (2 * e) τ := by
        rw [← partialVanderSynd_eq_full p (2 * e) c τ]
        have hsucc := partialVanderSynd_succ p (2 * e) τ (c - 1) hk
        rwa [show (c - 1) + 1 = c from by omega] at hsucc
      have hwb : writeTapeBit τ ⟨c - 1, by omega⟩ (τ ⟨c - 1, hk⟩) = τ := by
        rw [← hread]; exact writeTapeBit_readTapeBit τ ⟨c - 1, by omega⟩ hk
      simp only [vanderTrans, hread, hnot, ↓reduceDIte, stepInputHead_stay_eq, stepBoundedHead_stay_eq,
        hwb, hsyn]
  | succ d ih =>
      have hk1 : k + 1 < c := by omega
      obtain ⟨t_rem, ht_rem⟩ := ih (k + 1) hk1 (by omega)
      refine ⟨1 + t_rem, ?_⟩
      rw [sliceExec_add, sliceExec_one]
      rw [mkEncSliceTM_step c hcard _ vanderHalt vanderAcc (vanderTrans M hc) x _ rfl]
      have hread : readTapeBit τ ⟨k, by omega⟩ = τ ⟨k, hk⟩ := readTapeBit_eq τ _ hk
      have hwb : writeTapeBit τ ⟨k, by omega⟩ (τ ⟨k, hk⟩) = τ := by
        rw [← hread]; exact writeTapeBit_readTapeBit τ ⟨k, by omega⟩ hk
      have hsyn := partialVanderSynd_succ p (2 * e) τ k hk
      have hhead : stepBoundedHead c ⟨k, by omega⟩ .right = ⟨k + 1, by omega⟩ := by
        apply Fin.ext
        exact stepBoundedHead_right_val ⟨k, by omega⟩ (Nat.lt_of_lt_of_le hk1 (le_max_left c 1))
      simp only [vanderTrans, hread, hk1, ↓reduceDIte, stepInputHead_stay_eq, hhead, hwb, hsyn]
      exact ht_rem

private theorem vander_rewind_left {s c e p s' : Nat} [Fintype (VanderPhase s c e p)]
    (hcard : Fintype.card (VanderPhase s c e p) ≤ 2 ^ s') (M : ClockedCatSliceTM s c)
    (hc : 0 < c) (x : Word) (inH : Fin (x.length + 2)) (τ : Fin c → Bool)
    (mkSt : Fin c → VanderPhase s c e p) (doneSt : VanderPhase s c e p)
    (hstep_pos : ∀ (r : Fin c), 0 < r.val → ∀ sym bit,
      vanderHalt (mkSt r) = false ∧
      vanderTrans M hc (mkSt r) sym bit = (mkSt ⟨r.val - 1, by omega⟩, .stay, bit, .left))
    (hstep_zero : ∀ (r : Fin c), r.val = 0 → ∀ sym bit,
      vanderHalt (mkSt r) = false ∧
      vanderTrans M hc (mkSt r) sym bit = (doneSt, .stay, bit, .stay)) :
    let simM : ClockedCatSliceTM s' c :=
      mkEncSliceTM c hcard (.initSweep ⟨0, hc⟩ (fun _ => 0)) vanderHalt vanderAcc (vanderTrans M hc)
    ∀ (k : Nat) (hk : k < c) (catH : Fin (max c 1)) (_hcat : catH.val ≤ k),
      ∃ t : Nat,
        sliceExec simM x t ⟨encStateOf hcard (mkSt ⟨k, hk⟩), inH, catH, τ⟩ =
          ⟨encStateOf hcard doneSt, inH, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩, τ⟩ := by
  intro simM k
  induction k with
  | zero =>
      intro hk catH _hcat
      have hcz : catH = ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩ :=
        Fin.ext (Nat.eq_zero_of_le_zero _hcat)
      subst hcz
      have hs0 := hstep_zero ⟨0, hk⟩ rfl (readInput x inH.val)
        (readTapeBit τ ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩)
      refine ⟨1, ?_⟩
      rw [sliceExec_one]
      rw [mkEncSliceTM_step c hcard _ vanderHalt vanderAcc (vanderTrans M hc) x _ hs0.1]
      rw [hs0.2]
      have hwb := writeTapeBit_readTapeBit τ
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩ hk
      simp [stepInputHead_stay_eq, stepBoundedHead_stay_eq, hwb]
  | succ k ih =>
      intro hk catH hcat
      have hsp := hstep_pos ⟨k + 1, hk⟩ (Nat.succ_pos k) (readInput x inH.val) (readTapeBit τ catH)
      let catH' := stepBoundedHead c catH .left
      have hcat' : catH'.val ≤ k := by simp [catH', stepBoundedHead_left_val]; omega
      obtain ⟨t_rem, ht_rem⟩ := ih (by omega) catH' hcat'
      refine ⟨1 + t_rem, ?_⟩
      rw [sliceExec_add, sliceExec_one]
      rw [mkEncSliceTM_step c hcard _ vanderHalt vanderAcc (vanderTrans M hc) x _ hsp.1]
      rw [hsp.2]
      have hwb : writeTapeBit τ catH (readTapeBit τ catH) = τ :=
        writeTapeBit_readTapeBit τ catH (Nat.lt_of_le_of_lt hcat hk)
      simp only [stepInputHead_stay_eq, hwb]
      exact ht_rem

private theorem vander_sim_before_halt {s c e p s' : Nat} [Fintype (VanderPhase s c e p)]
    (hcard : Fintype.card (VanderPhase s c e p) ≤ 2 ^ s') (M : ClockedCatSliceTM s c)
    (hc : 0 < c) (x : Word) (τ : Fin c → Bool) (orig : Fin (2 * e) → ZMod p) :
    let simM : ClockedCatSliceTM s' c :=
      mkEncSliceTM c hcard (.initSweep ⟨0, hc⟩ (fun _ => 0)) vanderHalt vanderAcc (vanderTrans M hc)
    ∀ t : Nat,
      (∀ u : Nat, u < t → M.halted (sliceExec M x u (initSliceCfg x.length s c M τ)).state = false) →
      let cfg := sliceExec M x t (initSliceCfg x.length s c M τ)
      sliceExec simM x t ⟨encStateOf hcard (.sim M.start orig),
          ⟨0, Nat.succ_pos _⟩, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩, τ⟩ =
        ⟨encStateOf hcard (.sim cfg.state orig), cfg.inHead, cfg.catHead, cfg.catTape⟩ := by
  intro simM t hno
  induction t with
  | zero => rfl
  | succ t ih =>
      have ht := ih fun u hu => hno u (Nat.lt_succ_of_lt hu)
      have hh : M.halted (sliceExec M x t (initSliceCfg x.length s c M τ)).state = false :=
        hno t (Nat.lt_succ_self t)
      rw [sliceExec_succ (M := simM), ht, mkEncSliceTM_step c hcard _ vanderHalt vanderAcc (vanderTrans M hc) x _ rfl]
      rw [sliceExec_succ (M := M)]
      dsimp only [sliceStep, vanderTrans]
      simp [hh]

private theorem vander_testSweep_step {s c e p s' : Nat} [Fintype (VanderPhase s c e p)]
    (hcard : Fintype.card (VanderPhase s c e p) ≤ 2 ^ s') (M : ClockedCatSliceTM s c)
    (hc : 0 < c) (x : Word) (inH : Fin (x.length + 2)) (σ : Fin c → Bool)
    (acc : Bool) (idx : Fin ((c + 1) ^ e)) (orig : Fin (2 * e) → ZMod p) :
    let simM : ClockedCatSliceTM s' c :=
      mkEncSliceTM c hcard (.initSweep ⟨0, hc⟩ (fun _ => 0)) vanderHalt vanderAcc (vanderTrans M hc)
    let cand : Fin c → Bool := fun i => Bool.xor (σ i) (flipAt c e idx.val i.val)
    ∀ (k : Nat) (hk : k < c),
      let pos : Fin c := ⟨k, hk⟩
      let catH : Fin (max c 1) := ⟨k, by omega⟩
      ∃ t : Nat,
        sliceExec simM x t ⟨encStateOf hcard
            (.testSweep acc idx pos orig (partialVanderSynd p (2 * e) cand k)), inH, catH, σ⟩ =
          ⟨encStateOf hcard (if vanderSyndrome p (2 * e) cand = orig then
              .matchRewind acc idx ⟨c - 1, by omega⟩
            else .retryRewind acc idx ⟨c - 1, by omega⟩ orig),
            inH, ⟨c - 1, by omega⟩, σ⟩ := by
  intro simM cand k hk
  induction hd : c - 1 - k generalizing k with
  | zero =>
      have hk_last : k = c - 1 := by omega
      subst hk_last
      refine ⟨1, ?_⟩
      rw [sliceExec_one]
      rw [mkEncSliceTM_step c hcard _ vanderHalt vanderAcc (vanderTrans M hc) x _ rfl]
      have hnot : ¬ ((c - 1) + 1 < c) := by omega
      have hread : readTapeBit σ ⟨c - 1, by omega⟩ = σ ⟨c - 1, hk⟩ := readTapeBit_eq σ _ hk
      have hsyn : vanderAdd p (2 * e) (partialVanderSynd p (2 * e) cand (c - 1)) ⟨c - 1, hk⟩
          (cand ⟨c - 1, hk⟩) = vanderSyndrome p (2 * e) cand := by
        rw [← partialVanderSynd_eq_full p (2 * e) c cand]
        have hsucc := partialVanderSynd_succ p (2 * e) cand (c - 1) hk
        rwa [show (c - 1) + 1 = c from by omega] at hsucc
      have hcb : Bool.xor (σ ⟨c - 1, hk⟩) (flipAt c e idx.val (c - 1)) = cand ⟨c - 1, hk⟩ := rfl
      have hwb : writeTapeBit σ ⟨c - 1, by omega⟩ (σ ⟨c - 1, hk⟩) = σ := by
        rw [← hread]; exact writeTapeBit_readTapeBit σ ⟨c - 1, by omega⟩ hk
      by_cases hm : vanderSyndrome p (2 * e) cand = orig
      · simp only [vanderTrans, hread, hcb, hnot, ↓reduceDIte, hsyn, hm, ↓reduceIte,
          stepInputHead_stay_eq, stepBoundedHead_stay_eq, hwb]
      · simp only [vanderTrans, hread, hcb, hnot, ↓reduceDIte, hsyn, hm, ↓reduceIte,
          stepInputHead_stay_eq, stepBoundedHead_stay_eq, hwb]
  | succ d ih =>
      have hk1 : k + 1 < c := by omega
      obtain ⟨t_rem, ht_rem⟩ := ih (k + 1) hk1 (by omega)
      refine ⟨1 + t_rem, ?_⟩
      rw [sliceExec_add, sliceExec_one]
      rw [mkEncSliceTM_step c hcard _ vanderHalt vanderAcc (vanderTrans M hc) x _ rfl]
      have hread : readTapeBit σ ⟨k, by omega⟩ = σ ⟨k, hk⟩ := readTapeBit_eq σ _ hk
      have hwb : writeTapeBit σ ⟨k, by omega⟩ (σ ⟨k, hk⟩) = σ := by
        rw [← hread]; exact writeTapeBit_readTapeBit σ ⟨k, by omega⟩ hk
      have hcb : Bool.xor (σ ⟨k, hk⟩) (flipAt c e idx.val k) = cand ⟨k, hk⟩ := rfl
      have hsyn := partialVanderSynd_succ p (2 * e) cand k hk
      have hhead : stepBoundedHead c ⟨k, by omega⟩ .right = ⟨k + 1, by omega⟩ := by
        apply Fin.ext
        exact stepBoundedHead_right_val ⟨k, by omega⟩ (Nat.lt_of_lt_of_le hk1 (le_max_left c 1))
      simp only [vanderTrans, hread, hcb, hk1, ↓reduceDIte, stepInputHead_stay_eq, hhead, hwb, hsyn]
      exact ht_rem

private theorem vander_testLoop {s c e p s' : Nat} [Fact p.Prime] [Fintype (VanderPhase s c e p)]
    (hcard : Fintype.card (VanderPhase s c e p) ≤ 2 ^ s') (M : ClockedCatSliceTM s c)
    (hc : 0 < c) (hcp : c < p) (x : Word) (inH : Fin (x.length + 2)) (σ τ : Fin c → Bool)
    (acc : Bool) (idxStar : Fin ((c + 1) ^ e))
    (hstar : ∀ i : Fin c, Bool.xor (σ i) (flipAt c e idxStar.val i.val) = τ i) :
    let simM : ClockedCatSliceTM s' c :=
      mkEncSliceTM c hcard (.initSweep ⟨0, hc⟩ (fun _ => 0)) vanderHalt vanderAcc (vanderTrans M hc)
    ∀ (j : Nat) (hj : j ≤ idxStar.val),
      let idx : Fin ((c + 1) ^ e) := ⟨j, lt_of_le_of_lt hj idxStar.isLt⟩
      ∃ (idxMatch : Fin ((c + 1) ^ e)) (t : Nat),
        (∀ i : Fin c, Bool.xor (σ i) (flipAt c e idxMatch.val i.val) = τ i) ∧
        sliceExec simM x t ⟨encStateOf hcard
            (.testSweep acc idx ⟨0, hc⟩ (vanderSyndrome p (2 * e) τ) (fun _ => 0)),
            inH, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩, σ⟩ =
          ⟨encStateOf hcard (.applyBack acc idxMatch ⟨0, hc⟩),
            inH, ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩, σ⟩ := by
  intro simM j hj
  induction hd : idxStar.val - j generalizing j with
  | zero =>
      have hj_eq : j = idxStar.val := by omega
      have hidx : (⟨j, lt_of_le_of_lt hj idxStar.isLt⟩ : Fin ((c + 1) ^ e)) = idxStar := Fin.ext hj_eq
      rw [hidx]
      have hcand_eq : (fun i : Fin c => Bool.xor (σ i) (flipAt c e idxStar.val i.val)) = τ :=
        funext hstar
      obtain ⟨ts, hts⟩ := vander_testSweep_step hcard M hc x inH σ acc idxStar
        (vanderSyndrome p (2 * e) τ) 0 hc
      rw [partialVanderSynd_zero, hcand_eq] at hts
      simp only [↓reduceIte] at hts
      obtain ⟨tr, htr⟩ := vander_rewind_left hcard M hc x inH σ
        (fun r => .matchRewind acc idxStar r) (.applyBack acc idxStar ⟨0, hc⟩)
        (fun r hr _ _ => ⟨rfl, by simp [vanderTrans, hr]⟩)
        (fun r hr _ _ => ⟨rfl, by simp [vanderTrans, hr]⟩)
        (c - 1) (by omega) ⟨c - 1, by omega⟩ (le_refl _)
      exact ⟨idxStar, ts + tr, hstar, by rw [sliceExec_add, hts, htr]⟩
  | succ d ih =>
      let idx : Fin ((c + 1) ^ e) := ⟨j, lt_of_le_of_lt hj idxStar.isLt⟩
      let cand : Fin c → Bool := fun i => Bool.xor (σ i) (flipAt c e idx.val i.val)
      obtain ⟨ts, hts⟩ := vander_testSweep_step hcard M hc x inH σ acc idx
        (vanderSyndrome p (2 * e) τ) 0 hc
      rw [partialVanderSynd_zero] at hts
      by_cases hmatch : vanderSyndrome p (2 * e) cand = vanderSyndrome p (2 * e) τ
      · dsimp only [cand] at hmatch
        simp only [hmatch, ↓reduceIte] at hts
        have hdist_cand : hammingDist σ cand ≤ e := by
          have hset : (Finset.univ.filter fun pos : Fin c => σ pos ≠ cand pos) =
              (Finset.univ.filter fun pos : Fin c => flipAt c e idx.val pos.val = true) := by
            ext pos; simp [cand]; cases σ pos <;> cases flipAt c e idx.val pos.val <;> decide
          dsimp only [hammingDist]; rw [hset]; exact flipAt_weight_le c e idx.val
        have hdist_τ : hammingDist σ τ ≤ e := by
          have hτ : τ = fun i : Fin c => Bool.xor (σ i) (flipAt c e idxStar.val i.val) :=
            (funext hstar).symm
          have hset : (Finset.univ.filter fun pos : Fin c => σ pos ≠ τ pos) =
              (Finset.univ.filter fun pos : Fin c => flipAt c e idxStar.val pos.val = true) := by
            ext pos; simp [hτ]; cases σ pos <;> cases flipAt c e idxStar.val pos.val <;> decide
          dsimp only [hammingDist]; rw [hset]; exact flipAt_weight_le c e idxStar.val
        have hcand_τ : cand = τ := vanderSyndrome_inj_on_ball hcp hdist_cand hdist_τ hmatch
        obtain ⟨tr, htr⟩ := vander_rewind_left hcard M hc x inH σ
          (fun r => .matchRewind acc idx r) (.applyBack acc idx ⟨0, hc⟩)
          (fun r hr _ _ => ⟨rfl, by simp [vanderTrans, hr]⟩)
          (fun r hr _ _ => ⟨rfl, by simp [vanderTrans, hr]⟩)
          (c - 1) (by omega) ⟨c - 1, by omega⟩ (le_refl _)
        exact ⟨idx, ts + tr, fun i => congrFun hcand_τ i, by rw [sliceExec_add, hts, htr]⟩
      · dsimp only [cand] at hmatch
        simp only [hmatch, ↓reduceIte] at hts
        have hj1_lt : j + 1 < (c + 1) ^ e := lt_of_le_of_lt (by omega) idxStar.isLt
        obtain ⟨tr, htr⟩ := vander_rewind_left hcard M hc x inH σ
          (fun r => .retryRewind acc idx r (vanderSyndrome p (2 * e) τ))
          (.testSweep acc ⟨j + 1, hj1_lt⟩ ⟨0, hc⟩ (vanderSyndrome p (2 * e) τ) (fun _ => 0))
          (fun r hr _ _ => ⟨rfl, by simp [vanderTrans, hr]⟩)
          (fun r hr _ _ => ⟨rfl, by dsimp only [vanderTrans, idx]; simp [hr, hj1_lt]⟩)
          (c - 1) (by omega) ⟨c - 1, by omega⟩ (le_refl _)
        obtain ⟨idxMatch, tnext, htok, hnext⟩ := ih (j + 1) (by omega) (by omega)
        exact ⟨idxMatch, ts + tr + tnext, htok, by rw [sliceExec_add, sliceExec_add, hts, htr, hnext]⟩

private theorem vander_applyBack_step {s c e p s' : Nat} [Fintype (VanderPhase s c e p)]
    (hcard : Fintype.card (VanderPhase s c e p) ≤ 2 ^ s') (M : ClockedCatSliceTM s c)
    (hc : 0 < c) (x : Word) (inH : Fin (x.length + 2)) (σ τ : Fin c → Bool)
    (acc : Bool) (idx : Fin ((c + 1) ^ e))
    (hidx : ∀ i : Fin c, Bool.xor (σ i) (flipAt c e idx.val i.val) = τ i) :
    let simM : ClockedCatSliceTM s' c :=
      mkEncSliceTM c hcard (.initSweep ⟨0, hc⟩ (fun _ => 0)) vanderHalt vanderAcc (vanderTrans M hc)
    ∀ (k : Nat) (hk : k < c) (cur : Fin c → Bool)
      (_hcur : ∀ i : Fin c, cur i = if i.val < k then τ i else σ i),
      let pos : Fin c := ⟨k, hk⟩
      let catH : Fin (max c 1) := ⟨k, by omega⟩
      ∃ t : Nat,
        sliceExec simM x t ⟨encStateOf hcard (.applyBack acc idx pos), inH, catH, cur⟩ =
          ⟨encStateOf hcard (.done acc), inH, ⟨c - 1, by omega⟩, τ⟩ := by
  intro simM k hk cur hcur
  induction hd : c - 1 - k generalizing k cur with
  | zero =>
      have hk_last : k = c - 1 := by omega
      subst hk_last
      refine ⟨1, ?_⟩
      rw [sliceExec_one]
      rw [mkEncSliceTM_step c hcard _ vanderHalt vanderAcc (vanderTrans M hc) x _ rfl]
      have hnot : ¬ ((c - 1) + 1 < c) := by omega
      have hread : readTapeBit cur ⟨c - 1, by omega⟩ = σ ⟨c - 1, hk⟩ := by
        rw [readTapeBit_eq cur _ hk, hcur]; simp
      have hwt : writeTapeBit cur ⟨c - 1, by omega⟩ (Bool.xor (σ ⟨c - 1, hk⟩) (flipAt c e idx.val (c - 1))) = τ := by
        funext i
        have hxor : Bool.xor (σ ⟨c - 1, hk⟩) (flipAt c e idx.val (c - 1)) = τ ⟨c - 1, hk⟩ := hidx ⟨c - 1, hk⟩
        rw [hxor]
        dsimp only [writeTapeBit]
        split_ifs with heq
        · congr 1; exact Fin.ext heq.symm
        · rw [hcur i]
          have hlt : i.val < c - 1 := by omega
          simp [hlt]
      simp only [vanderTrans, hread, hnot, ↓reduceDIte, stepInputHead_stay_eq, stepBoundedHead_stay_eq, hwt]
  | succ d ih =>
      have hk1 : k + 1 < c := by omega
      let cur' := writeTapeBit cur ⟨k, by omega⟩ (Bool.xor (σ ⟨k, hk⟩) (flipAt c e idx.val k))
      have hcur' : ∀ i : Fin c, cur' i = if i.val < k + 1 then τ i else σ i := by
        intro i
        dsimp only [cur', writeTapeBit]
        by_cases heq : i.val = k
        · have hi : i = ⟨k, hk⟩ := Fin.ext heq
          subst hi
          simp only [↓reduceIte, Nat.lt_succ_self]
          exact hidx ⟨k, hk⟩
        · simp only [heq, ↓reduceIte, hcur i]
          by_cases hlt : i.val < k
          · simp [hlt, Nat.lt_succ_of_lt hlt]
          · have hnot : ¬ (i.val < k + 1) := by omega
            simp [hlt, hnot]
      obtain ⟨t_rem, ht_rem⟩ := ih (k + 1) hk1 cur' hcur' (by omega)
      refine ⟨1 + t_rem, ?_⟩
      rw [sliceExec_add, sliceExec_one]
      rw [mkEncSliceTM_step c hcard _ vanderHalt vanderAcc (vanderTrans M hc) x _ rfl]
      have hread : readTapeBit cur ⟨k, by omega⟩ = σ ⟨k, hk⟩ := by
        rw [readTapeBit_eq cur _ hk, hcur]; simp
      have hhead : stepBoundedHead c ⟨k, by omega⟩ .right = ⟨k + 1, by omega⟩ := by
        apply Fin.ext
        exact stepBoundedHead_right_val ⟨k, by omega⟩ (Nat.lt_of_lt_of_le hk1 (le_max_left c 1))
      simp only [vanderTrans, hread, hk1, ↓reduceDIte, stepInputHead_stay_eq, hhead]
      exact ht_rem

/-- **Step-Local Lossy-to-Lossless Vandermonde Catalytic Simulation (`FMST '25`):**
eliminates up to `e(n)` catalytic bit-errors per slice using only `O(e(n) log(c(n) + 2))` additional
clean bits and single-bit local catalytic-head Vandermonde moment sweeps over `ZMod p`. -/
theorem clocked_fmst25_lcspace_subset_cspace (sFn cFn eFn : Nat → Nat) (L : Word → Bool)
    (hL : ClockedInLCSPACE sFn cFn eFn L) :
    ClockedInCSPACE (fun n => sFn n + (5 * eFn n + 2) * Nat.clog 2 (2 * cFn n + 2) + 8) cFn L := by
  intro n
  have hn := hL n
  revert hn
  dsimp only
  generalize sFn n = s
  generalize cFn n = c
  generalize eFn n = e
  rintro ⟨M, hM⟩
  let s' := s + (5 * e + 2) * Nat.clog 2 (2 * c + 2) + 8
  by_cases hce : c = 0 ∨ e = 0
  · refine ⟨padSliceClean (by omega : s ≤ s') M, fun x hx τ => ?_⟩
    obtain ⟨t, ht_h, ht_d, ht_a⟩ := hM x hx τ
    have hex := padSliceClean_exec (by omega : s ≤ s') M x τ t
    refine ⟨t, ?_, ?_, ?_⟩
    · rw [hex.1, padSliceClean_halted]; exact ht_h
    · rw [hex.2.2.2]
      rcases hce with hc0 | he0
      · subst hc0
        have heq : (sliceExec M x t (initSliceCfg x.length s 0 M τ)).catTape = τ :=
          funext fun i => Fin.elim0 i
        rw [heq, hammingDist_self]
      · omega
    · rw [hex.1, padSliceClean_accept]; exact ht_a
  · have hc0 : c ≠ 0 := fun h => hce (Or.inl h)
    have hc : 0 < c := Nat.pos_of_ne_zero hc0
    obtain ⟨p, hp, hcp, hp2c⟩ := Nat.exists_prime_lt_and_le_two_mul c hc0
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero c := ⟨hc0⟩
    have hcard : Fintype.card (VanderPhase s c e p) ≤ 2 ^ s' :=
      le_trans (Fintype.card_le_of_injective (vanderEncode hc) (vanderEncode_injective hc))
        (card_vanderTag_le hp2c)
    let simM : ClockedCatSliceTM s' c :=
      mkEncSliceTM c hcard (.initSweep ⟨0, hc⟩ (fun _ => 0)) vanderHalt vanderAcc (vanderTrans M hc)
    refine ⟨simM, fun x hx τ => ?_⟩
    obtain ⟨tM, htM_h, htM_d, htM_a⟩ := hM x hx τ
    obtain ⟨t0, ht0_le, ht0_h, ht0_min⟩ := first_halt_slice M x τ tM htM_h
    have heq_t0 : sliceExec M x t0 (initSliceCfg x.length s c M τ) =
        sliceExec M x tM (initSliceCfg x.length s c M τ) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht0_le
      rw [hd, sliceExec_add]
      exact (sliceExec_halted M x _ ht0_h d).symm
    let cfg0 := sliceExec M x t0 (initSliceCfg x.length s c M τ)
    let σ := cfg0.catTape
    have hσ_dist : hammingDist σ τ ≤ e := by dsimp only [σ, cfg0]; rw [heq_t0]; exact htM_d
    have hσ_acc : M.accept cfg0.state = L x := by dsimp only [cfg0]; rw [heq_t0]; exact htM_a
    obtain ⟨t_init, ht_init⟩ := vander_initSweep_step hcard M hc x ⟨0, Nat.succ_pos _⟩ τ 0 hc
    rw [partialVanderSynd_zero] at ht_init
    obtain ⟨t_ir, ht_ir⟩ := vander_rewind_left hcard M hc x ⟨0, Nat.succ_pos _⟩ τ
      (fun r => .initRewind r (vanderSyndrome p (2 * e) τ)) (.sim M.start (vanderSyndrome p (2 * e) τ))
      (fun r hr _ _ => ⟨rfl, by simp [vanderTrans, hr]⟩)
      (fun r hr _ _ => ⟨rfl, by simp [vanderTrans, hr]⟩)
      (c - 1) (by omega) ⟨c - 1, by omega⟩ (le_refl _)
    have hsim := vander_sim_before_halt hcard M hc x τ (vanderSyndrome p (2 * e) τ) t0 ht0_min
    have hpre : sliceStep simM x (sliceExec simM x t0 ⟨encStateOf hcard (.sim M.start
        (vanderSyndrome p (2 * e) τ)), ⟨0, Nat.succ_pos _⟩,
        ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩, τ⟩) =
        ⟨encStateOf hcard (.preTestRewind (M.accept cfg0.state) ⟨c - 1, by omega⟩
          (vanderSyndrome p (2 * e) τ)), cfg0.inHead, cfg0.catHead, σ⟩ := by
      rw [hsim, mkEncSliceTM_step c hcard _ vanderHalt vanderAcc (vanderTrans M hc) x _ rfl]
      have ht0_h' : M.halted (sliceExec M x t0 (initSliceCfg x.length s c M τ)).state = true := ht0_h
      dsimp only [cfg0, σ]
      simp only [vanderTrans, ht0_h', ↓reduceIte]
      rw [stepInputHead_stay_eq, stepBoundedHead_stay_eq, writeTapeBit_readTapeBit _ _ (by omega)]
    obtain ⟨t_ptr, ht_ptr⟩ := vander_rewind_left hcard M hc x cfg0.inHead σ
      (fun r => .preTestRewind (M.accept cfg0.state) r (vanderSyndrome p (2 * e) τ))
      (.testSweep (M.accept cfg0.state) ⟨0, Nat.pow_pos (Nat.succ_pos c)⟩ ⟨0, hc⟩
        (vanderSyndrome p (2 * e) τ) (fun _ => 0))
      (fun r hr _ _ => ⟨rfl, by simp [vanderTrans, hr]⟩)
      (fun r hr _ _ => ⟨rfl, by simp [vanderTrans, hr]⟩)
      (c - 1) (by omega) cfg0.catHead (by omega)
    obtain ⟨idxStar, hstar⟩ := exists_idx_flipAt_eq σ τ hσ_dist
    obtain ⟨idxMatch, t_loop, hmatch, ht_loop⟩ := vander_testLoop hcard M hc hcp x cfg0.inHead σ τ
      (M.accept cfg0.state) idxStar hstar 0 (Nat.zero_le _)
    obtain ⟨t_ab, ht_ab⟩ := vander_applyBack_step hcard M hc x cfg0.inHead σ τ
      (M.accept cfg0.state) idxMatch hmatch 0 hc σ (fun i => by simp)
    refine ⟨t_init + t_ir + t0 + 1 + t_ptr + t_loop + t_ab, ?_⟩
    have htotal : sliceExec simM x (t_init + t_ir + t0 + 1 + t_ptr + t_loop + t_ab)
        (initSliceCfg x.length s' c simM τ) =
        ⟨encStateOf hcard (.done (M.accept cfg0.state)), cfg0.inHead, ⟨c - 1, by omega⟩, τ⟩ := by
      change sliceExec simM x (t_init + t_ir + t0 + 1 + t_ptr + t_loop + t_ab)
        ⟨encStateOf hcard (.initSweep ⟨0, hc⟩ (fun _ => 0)), ⟨0, Nat.succ_pos _⟩,
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩, τ⟩ = _
      rw [sliceExec_add, sliceExec_add, sliceExec_add, sliceExec_add, sliceExec_add, sliceExec_add]
      rw [ht_init, ht_ir]
      have h1 : sliceExec simM x 1 (sliceExec simM x t0 ⟨encStateOf hcard (.sim M.start
          (vanderSyndrome p (2 * e) τ)), ⟨0, Nat.succ_pos _⟩,
          ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩, τ⟩) =
          sliceStep simM x (sliceExec simM x t0 ⟨encStateOf hcard (.sim M.start
            (vanderSyndrome p (2 * e) τ)), ⟨0, Nat.succ_pos _⟩,
            ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩, τ⟩) := rfl
      rw [h1, hpre, ht_ptr, ht_loop, ht_ab]
    rw [htotal]
    exact ⟨mkEncSliceTM_halted c _ _ _ _ _ _, by simp [hammingDist_self],
      (mkEncSliceTM_accept c _ _ _ _ _ _).trans hσ_acc⟩

/-- **Constant-Error Lossy Catalytic Logspace Equivalence (`FMST '25`):**
for every constant error bound `e : Nat`, slice-bounded lossy catalytic logspace
`ClockedInLossyCLSlice e L` equals exact catalytic logspace `ClockedInCLSlice L`. -/
theorem clocked_fmst25_const_lossy_cl_equiv (e : Nat) (L : Word → Bool) :
    ClockedInLossyCLSlice e L ↔ ClockedInCLSlice L := by
  constructor
  · rintro ⟨K, sFn, cFn, hs, hc, hL⟩
    let s' := fun n => sFn n + (5 * e + 2) * Nat.clog 2 (2 * cFn n + 2) + 8
    refine ⟨K + (5 * e + 2) * (K + 2) + 8, s', cFn, ?_, ?_,
      clocked_fmst25_lcspace_subset_cspace sFn cFn (fun _ => e) L hL⟩
    · intro n
      have h2 : 2 * cFn n + 2 ≤ (n + 2) ^ (K + 2) := by
        have hc_le := hc n
        have h1 : 1 ≤ (n + 2) ^ K := Nat.one_le_pow _ _ (by omega)
        have h4 : 4 ≤ (n + 2) ^ 2 := by
          have : 2 ≤ n + 2 := by omega
          nlinarith
        calc 2 * cFn n + 2 ≤ 2 * (n + 2) ^ K + 2 := by omega
          _ ≤ 4 * (n + 2) ^ K := by omega
          _ ≤ (n + 2) ^ 2 * (n + 2) ^ K := Nat.mul_le_mul_right _ h4
          _ = (n + 2) ^ (K + 2) := by rw [← pow_add, Nat.add_comm 2 K]
      have hclog : Nat.clog 2 (2 * cFn n + 2) ≤ (K + 2) * Nat.clog 2 (n + 2) := by
        rw [Nat.clog_le_iff_le_pow (b := 2) (by decide), Nat.mul_comm (K + 2), pow_mul]
        exact le_trans h2 (Nat.pow_le_pow_left (Nat.le_pow_clog (b := 2) (by decide) (n + 2)) (K + 2))
      have hmul : (5 * e + 2) * Nat.clog 2 (2 * cFn n + 2) ≤
          (5 * e + 2) * (K + 2) * Nat.clog 2 (n + 2) := by
        calc (5 * e + 2) * Nat.clog 2 (2 * cFn n + 2)
            ≤ (5 * e + 2) * ((K + 2) * Nat.clog 2 (n + 2)) := Nat.mul_le_mul_left _ hclog
          _ = (5 * e + 2) * (K + 2) * Nat.clog 2 (n + 2) := by ring
      have hs_n := hs n
      dsimp only [s']
      calc sFn n + (5 * e + 2) * Nat.clog 2 (2 * cFn n + 2) + 8
          ≤ K * Nat.clog 2 (n + 2) + K + (5 * e + 2) * (K + 2) * Nat.clog 2 (n + 2) + 8 := by omega
        _ ≤ (K + (5 * e + 2) * (K + 2) + 8) * Nat.clog 2 (n + 2) +
              (K + (5 * e + 2) * (K + 2) + 8) := by
            have : 0 ≤ (5 * e + 2) * (K + 2) := Nat.zero_le _
            nlinarith
    · intro n
      exact le_trans (hc n) (Nat.pow_le_pow_right (by omega) (by omega))
  · rintro ⟨K, sFn, cFn, hs, hc, hL⟩
    refine ⟨K, sFn, cFn, hs, hc, fun n => ?_⟩
    obtain ⟨M, hM⟩ := hL n
    refine ⟨M, fun x hx τ => ?_⟩
    obtain ⟨t, ht_h, ht_d, ht_a⟩ := hM x hx τ
    exact ⟨t, ht_h, le_trans ht_d (Nat.zero_le e), ht_a⟩


end ClockedFMST25

end PNP.ClockedFMST25LossyCompressionRepair

