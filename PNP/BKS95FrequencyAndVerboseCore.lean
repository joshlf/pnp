/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.PolyTimeTransducerBridge
import Mathlib.Data.Nat.Choose.Sum

/-!
# Polynomial-Time Frequency Computation and Verbose Sets (BKS 1995 Core)

This module establishes the foundational definitions, binary codecs, Hamming-ball combinatorics, and
structural lattice theorems for polynomial-time frequency computation `PF(m, n)`, `(n, k)`-verbose
(`k`-approximable) sets, membership-comparable sets `P-mc(n)`, and `P`-selective sets, following
Richard Beigel, Martin Kummer, and Frank Stephan (1995), *"Approximable Sets"*, *Information and
Computation* **120**(2):304–314 (`doi:10.1006/inco.1995.1115`; conference version in *Proc. 9th
IEEE Structure in Complexity Theory Conference (SCT '94)*, pp. 12–23,
`doi:10.1109/sct.1994.315822`).

## Main Components

1. **Concrete Clocked Word-Machine Interface (`WordProg`, `PolyBound`, `InP`, `InNP`, `InPPoly`,
   `ManyOneRed`):** Anchors every polynomial-time transformation in the repository's concrete
   syntactic clocked `WordExpr` / `CorePolyTimeFn` model (equivalent to clocked one-tape Turing
   machines `BMPolyTimeFn`), with `InP := SATCertificate.InP`, `InNP := UniversalMachineNKt.InBM_NP`,
   and `InPPoly := ConstructiveKarpLipton.InPPoly`.
2. **Self-Delimiting Tuple and Bit-Vector Codecs:** Defines `encodeTuple` / `decodeTuple` over
   iterated `pairWord`, proves round-trip invertibility, and supplies `CorePolyTimeFn` combinators
   for fixed-arity projections, tuple packing, bit negation, and fresh-string padding.
3. **Hamming-Ball Combinatorics:** Proves exact cardinality
   `(hammingBall n r center).length = hammingBallSize n r`, strict sub-hypercube bounds
   `hammingBallSize n (n - m) < 2 ^ n` for all `1 ≤ m ≤ n`, and the exact majority half-cube bound
   `2 * hammingBallSize n (n - m) ≤ 2 ^ n` whenever `2 * m > n`.
4. **Structural Lattice and Closure Laws:** Establishes
   - `InP A ↔ InPFreq n n A ↔ InPVerbose n 1 A` for `n ≥ 1`,
   - `InPSelective A → InPFreq 1 2 A` and `InPFreq 1 2 A ↔ InPMc 2 A`,
   - `InPFreq m n A → InPVerbose n (hammingBallSize n (n - m)) A` and `InPFreq m n A → InPMc n A`,
   - parameter monotonicity (`inPFreq_mono_m`, `inPFreq_mono_n_right`, `inPFreq_drop_one`,
     `inPVerbose_mono_k`), complement invariance, and downward closure under injective polynomial-time
     many-one reductions,
   - necessity of the pairwise-distinctness hypothesis (`inPFreqWithDuplicates_majority_implies_inP`).
-/

set_option autoImplicit false

namespace PNP.BKS95FrequencyAndVerboseCore

open PNP.HeytingRefutationLattice (WordExpr pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le unpairWord_pairWord pairWord_inj)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn CorePolyWitness core_id core_const
  core_consBit core_headBit core_tailW core_isNil core_fst core_snd core_comp
  core_consBit_of core_tailW_of core_isNil_of core_fst_of core_snd_of
  core_pair core_append core_eq core_ite core_iteBool core_loopBits_bounded)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_corePolyTimeFn_singleton inBM_P_iff_satInP
  inBM_P_comp_corePolyTimeFn inBM_NP_of_corePolyTimeReduces)
open PNP.ClockedAlternationHierarchy (inBM_P_complement
  inBM_P_implies_inBM_O2P inBM_O2P_implies_inPPoly inP_iff_inBM_P)

/-! ## Section 1: Concrete Clocked Word-Machine Interface -/

/-- Binary input word over `{false, true}`. -/
abbrev Word := List Bool

/-- Concrete syntactic clocked word-program AST (`HeytingRefutationLattice.WordExpr`). -/
abbrev WordProg := WordExpr

/-- Explicit polynomial bound `coeff * (n + 1) ^ deg` on word-program runtimes and lengths,
storing the leading multiplicative coefficient `coeff` and degree exponent `deg`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  coeff : Nat
  -- Polynomial degree exponent.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (b : PolyBound) (n : Nat) : Nat :=
  b.coeff * (n + 1) ^ b.deg

/-- Extracts the explicit `PolyBound` witnessed by a concrete `CorePolyWitness`. -/
def CorePolyWitness.polyBound {f : Word → Word} (w : CorePolyWitness f) : PolyBound :=
  ⟨w.coeff, w.deg⟩

/-- Deterministic polynomial-time languages (`SATCertificate.InP`, clocked `BinaryMachine`). -/
def InP (A : Word → Bool) : Prop :=
  PNP.SATCertificate.InP A

/-- Nondeterministic polynomial-time languages (`UniversalMachineNKt.InBM_NP`). -/
def InNP (A : Word → Bool) : Prop :=
  PNP.UniversalMachineNKt.InBM_NP A

/-- Non-uniform polynomial-size circuit languages (`ConstructiveKarpLipton.InPPoly`). -/
def InPPoly (A : Word → Bool) : Prop :=
  PNP.ConstructiveKarpLipton.InPPoly A

/-- Polynomial-time many-one reducibility (`≤^p_m`) via concrete `CorePolyTimeFn`. -/
def ManyOneRed (A B : Word → Bool) : Prop :=
  ∃ f : Word → Word, CorePolyTimeFn f ∧ ∀ x : Word, A x = B (f x)

/-- Injective (one-to-one) polynomial-time many-one reducibility (`≤^p_{1}`). -/
def InjectiveManyOneRed (A B : Word → Bool) : Prop :=
  ∃ f : Word → Word, CorePolyTimeFn f ∧ Function.Injective f ∧ ∀ x : Word, A x = B (f x)

/-- `InP A` is equivalent to computing the 1-bit indicator `x ↦ [A x]` in `CorePolyTimeFn`. -/
theorem inP_iff_corePolyTimeFn (A : Word → Bool) :
    InP A ↔ CorePolyTimeFn (fun x : Word => [A x]) := by
  rw [InP, ← inBM_P_iff_satInP, inBM_P_iff_corePolyTimeFn_singleton]

/-- `InP` is closed under complementation. -/
theorem inP_compl {A : Word → Bool} (h : InP A) : InP (fun x => !A x) := by
  rw [InP, inP_iff_inBM_P] at h ⊢
  exact inBM_P_complement h

/-- `InP` is closed downward under polynomial-time many-one reductions. -/
theorem inP_of_manyOneRed {A B : Word → Bool} (hred : ManyOneRed A B) (hB : InP B) : InP A := by
  rcases hred with ⟨f, hf, hcorr⟩
  rw [InP, ← inBM_P_iff_satInP] at hB ⊢
  have hcomp := inBM_P_comp_corePolyTimeFn hB hf
  have heq : (fun x => B (f x)) = A := funext fun x => (hcorr x).symm
  simpa [heq] using hcomp

/-- `InNP` is closed downward under polynomial-time many-one reductions. -/
theorem inNP_of_manyOneRed {A B : Word → Bool} (hred : ManyOneRed A B) (hB : InNP B) : InNP A := by
  rcases hred with ⟨f, hf, hcorr⟩
  exact inBM_NP_of_corePolyTimeReduces f hf hcorr hB

/-- Every deterministic polynomial-time language belongs to `InNP`. -/
theorem inP_implies_inNP {A : Word → Bool} (h : InP A) : InNP A := by
  rw [InP, ← inBM_P_iff_satInP] at h
  exact PNP.PolyTimeTransducerBridge.inBM_P_implies_inBM_NP h

/-- Every deterministic polynomial-time language belongs to `InPPoly`. -/
theorem inP_implies_inPPoly {A : Word → Bool} (h : InP A) : InPPoly A := by
  rw [InP, inP_iff_inBM_P] at h
  exact inBM_O2P_implies_inPPoly (inBM_P_implies_inBM_O2P h)

/-- Reflexivity of polynomial-time many-one reducibility. -/
theorem manyOneRed_refl (A : Word → Bool) : ManyOneRed A A :=
  ⟨id, core_id, fun _ => rfl⟩

/-- Transitivity of polynomial-time many-one reducibility. -/
theorem manyOneRed_trans {A B C : Word → Bool}
    (hAB : ManyOneRed A B) (hBC : ManyOneRed B C) : ManyOneRed A C := by
  rcases hAB with ⟨f, hf, h1⟩
  rcases hBC with ⟨g, hg, h2⟩
  exact ⟨fun x => g (f x), core_comp hg hf, fun x => (h1 x).trans (h2 (f x))⟩

/-- Reflexivity of injective polynomial-time many-one reducibility. -/
theorem injectiveManyOneRed_refl (A : Word → Bool) : InjectiveManyOneRed A A :=
  ⟨id, core_id, Function.injective_id, fun _ => rfl⟩

/-- Transitivity of injective polynomial-time many-one reducibility. -/
theorem injectiveManyOneRed_trans {A B C : Word → Bool}
    (hAB : InjectiveManyOneRed A B) (hBC : InjectiveManyOneRed B C) :
    InjectiveManyOneRed A C := by
  rcases hAB with ⟨f, hf, hinjf, h1⟩
  rcases hBC with ⟨g, hg, hinjg, h2⟩
  exact ⟨fun x => g (f x), core_comp hg hf, hinjg.comp hinjf, fun x => (h1 x).trans (h2 (f x))⟩

/-- Every injective many-one reduction is in particular a many-one reduction. -/
theorem injectiveManyOneRed_to_manyOneRed {A B : Word → Bool}
    (h : InjectiveManyOneRed A B) : ManyOneRed A B := by
  rcases h with ⟨f, hf, _, hcorr⟩
  exact ⟨f, hf, hcorr⟩

/-- Every constant Boolean language lies in `InP`. -/
theorem inP_const (b : Bool) : InP (fun _ : Word => b) :=
  (inP_iff_corePolyTimeFn _).mpr (core_const [b])

/-! ## Section 2: Self-Delimiting Tuple and Bit-Vector Codecs in `CorePolyTimeFn` -/

/-- Self-delimiting right-nested `pairWord` encoding of a list of binary words. -/
def encodeTuple : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeTuple ws)

/-- Every `pairWord x y` has length strictly exceeding `y.length`. -/
theorem pairWord_length_gt_right (x y : Word) : y.length < (pairWord x y).length := by
  rw [pairWord_length]
  omega

/-- Every `pairWord x y` is nonempty. -/
theorem pairWord_ne_nil (x y : Word) : pairWord x y ≠ [] := by
  intro h
  have hlt := pairWord_length_gt_right x y
  simp [h] at hlt

/-- Soundness of `unpairWord`: returning `some (x, y)` implies `z = pairWord x y`. -/
theorem unpairWord_sound {z x y : Word} (h : unpairWord z = some (x, y)) :
    z = pairWord x y := by
  unfold unpairWord at h
  cases hp : PNP.SATCertificate.parseUnary z with
  | none => simp [hp] at h
  | some p =>
      simp only [hp] at h
      split_ifs at h with hle
      · cases h
        have ht : (p.2.take p.1).length = p.1 := List.length_take_of_le hle
        have hsound := PNP.SATCertificate.parseUnary_sound hp
        have hsplit : p.2 = p.2.take p.1 ++ p.2.drop p.1 := (List.take_append_drop p.1 p.2).symm
        calc z = PNP.SATCertificate.unary p.1 ++ p.2 := hsound
          _ = PNP.SATCertificate.unary (p.2.take p.1).length ++ (p.2.take p.1 ++ p.2.drop p.1) := by
              rw [ht, ← hsplit]
          _ = pairWord (p.2.take p.1) (p.2.drop p.1) := by
              simp [pairWord, List.append_assoc]

/-- If `unpairWord z = some (x, y)`, then `y.length < z.length`. -/
theorem unpairWord_snd_length_lt {z x y : Word} (h : unpairWord z = some (x, y)) :
    y.length < z.length := by
  rw [unpairWord_sound h]
  exact pairWord_length_gt_right x y

/-- Total decoder inverting `encodeTuple` by well-founded recursion on word length. -/
def decodeTuple (z : Word) : List Word :=
  match h : unpairWord z with
  | none => []
  | some (w, rest) =>
      have _ : rest.length < z.length := unpairWord_snd_length_lt h
      w :: decodeTuple rest
termination_by z.length

/-- Unfolding lemma for `decodeTuple` when `unpairWord z = none`. -/
theorem decodeTuple_of_unpair_none {z : Word} (h : unpairWord z = none) :
    decodeTuple z = [] := by
  rw [decodeTuple]
  split
  · rfl
  · rename_i _ _ heq; rw [h] at heq; cases heq

/-- Unfolding lemma for `decodeTuple` when `unpairWord z = some (w, rest)`. -/
theorem decodeTuple_of_unpair_some {z w rest : Word} (h : unpairWord z = some (w, rest)) :
    decodeTuple z = w :: decodeTuple rest := by
  rw [decodeTuple]
  split
  · rename_i heq; rw [h] at heq; cases heq
  · rename_i w' rest' heq
    rw [h] at heq
    cases heq
    rfl

/-- `decodeTuple` is a left inverse to `encodeTuple` on every list of words. -/
@[simp] theorem decodeTuple_encodeTuple (ws : List Word) :
    decodeTuple (encodeTuple ws) = ws := by
  induction ws with
  | nil =>
      exact decodeTuple_of_unpair_none rfl
  | cons w ws ih =>
      rw [encodeTuple, decodeTuple_of_unpair_some (unpairWord_pairWord w (encodeTuple ws)), ih]

/-- `encodeTuple` is injective on `List Word`. -/
theorem encodeTuple_injective : Function.Injective encodeTuple := by
  intro xs ys h
  have hdec := congrArg decodeTuple h
  simpa [decodeTuple_encodeTuple] using hdec

/-- Projects the `i`-th entry of an `encodeTuple`-encoded list by `i` right projections and one left projection. -/
def nthTupleWord : Nat → Word → Word
  | 0, z => fstWord z
  | i + 1, z => nthTupleWord i (sndWord z)

/-- `nthTupleWord i` recovers `xs[i]` from `encodeTuple xs` whenever `i < xs.length`. -/
theorem nthTupleWord_encodeTuple :
    ∀ (i : Nat) (xs : List Word) (hi : i < xs.length),
      nthTupleWord i (encodeTuple xs) = xs[i]
  | 0, w :: _, _ => by simp [nthTupleWord, encodeTuple, fstWord_pairWord]
  | i + 1, _ :: ws, hi => by
      simp only [nthTupleWord, encodeTuple, sndWord_pairWord]
      exact nthTupleWord_encodeTuple i ws (Nat.lt_of_succ_lt_succ hi)

/-- `nthTupleWord i` recovers `xs i` from `encodeTuple (List.ofFn xs)` for every `i : Fin n`. -/
theorem nthTupleWord_ofFn {n : Nat} (xs : Fin n → Word) (i : Fin n) :
    nthTupleWord i.val (encodeTuple (List.ofFn xs)) = xs i := by
  have hi : i.val < (List.ofFn xs).length := by simp
  rw [nthTupleWord_encodeTuple i.val (List.ofFn xs) hi]
  simp

/-- For every fixed index `i`, `nthTupleWord i` is computable in `CorePolyTimeFn`. -/
theorem core_nthTupleWord (i : Nat) : CorePolyTimeFn (nthTupleWord i) := by
  induction i with
  | zero => exact core_fst
  | succ i ih => exact CorePolyTimeFn.of_eq (core_comp ih core_snd) (fun _ => rfl)

/-- Packing any fixed finite list of `CorePolyTimeFn` outputs into `encodeTuple` is in `CorePolyTimeFn`. -/
theorem core_encodeTuple_list :
    ∀ (fs : List (Word → Word)),
      (∀ f ∈ fs, CorePolyTimeFn f) →
      CorePolyTimeFn (fun x => encodeTuple (fs.map (fun f => f x)))
  | [], _ => core_const []
  | f :: fs, hfs => by
      have hf : CorePolyTimeFn f := hfs f (by simp)
      have hrest : CorePolyTimeFn (fun x => encodeTuple (fs.map (fun g => g x))) :=
        core_encodeTuple_list fs (fun g hg => hfs g (by simp [hg]))
      exact core_pair hf hrest

/-- Packing a `Fin n`-indexed family of `CorePolyTimeFn` outputs into `encodeTuple` is in `CorePolyTimeFn`. -/
theorem core_encodeTuple_ofFn {n : Nat} (fs : Fin n → Word → Word)
    (hfs : ∀ i : Fin n, CorePolyTimeFn (fs i)) :
    CorePolyTimeFn (fun x => encodeTuple (List.ofFn (fun i => fs i x))) := by
  have hlist := core_encodeTuple_list (List.ofFn fs) (by
    intro f hf
    rw [List.mem_ofFn] at hf
    rcases hf with ⟨i, rfl⟩
    exact hfs i)
  refine CorePolyTimeFn.of_eq hlist (fun x => ?_)
  simp [List.map_ofFn, Function.comp_def]

/-- Combining `n` `CorePolyTimeFn` single-bit predictors into a length-`n` Boolean vector is in `CorePolyTimeFn`. -/
theorem core_bitVec_ofFn {n : Nat} (bs : Fin n → Word → Bool)
    (hbs : ∀ i : Fin n, CorePolyTimeFn (fun x => [bs i x])) :
    CorePolyTimeFn (fun x => List.ofFn (fun i => bs i x)) := by
  induction n with
  | zero =>
      refine CorePolyTimeFn.of_eq (core_const []) (fun _ => ?_)
      simp
  | succ n ih =>
      have h0 : CorePolyTimeFn (fun x => [bs 0 x]) := hbs 0
      have hrest := ih (fun i => bs i.succ) (fun i => hbs i.succ)
      have happ := core_append h0 hrest
      refine CorePolyTimeFn.of_eq happ (fun x => ?_)
      simp [List.ofFn_succ]

/-- Drops the first `k` bits of a word via `k` tail operations. -/
def dropWord : Nat → Word → Word
  | 0, w => w
  | k + 1, w => (dropWord k w).tail

/-- `dropWord k w` equals `w.drop k`. -/
theorem dropWord_eq_drop (k : Nat) (w : Word) : dropWord k w = w.drop k := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
      rw [dropWord, ih]
      cases w with
      | nil => simp
      | cons b ws =>
          simp only [List.drop_succ_cons]
          clear ih
          induction k generalizing ws with
          | zero => simp
          | succ k ih2 =>
              cases ws with
              | nil => simp
              | cons c cs => simp [List.drop_succ_cons]

/-- For every fixed `k`, `fun w => w.drop k` is in `CorePolyTimeFn`. -/
theorem core_drop (k : Nat) : CorePolyTimeFn (fun w : Word => w.drop k) := by
  refine CorePolyTimeFn.of_eq ?_ (fun w => dropWord_eq_drop k w)
  induction k with
  | zero => exact core_id
  | succ k ih => exact core_tailW_of ih

/-- Returns the `i`-th bit of a word (defaulting to `false` if out of bounds) as a 1-bit word. -/
def nthBitWord (i : Nat) (w : Word) : Word :=
  match w.drop i with
  | [] => [false]
  | b :: _ => [b]

/-- `nthBitWord i w` equals `[w.getD i false]`. -/
theorem nthBitWord_eq_getD (i : Nat) (w : Word) :
    nthBitWord i w = [w.getD i false] := by
  unfold nthBitWord
  induction i generalizing w with
  | zero =>
      cases w <;> rfl
  | succ i ih =>
      cases w with
      | nil => rfl
      | cons b ws =>
          simpa [List.getD] using ih ws

/-- For every fixed `i`, `nthBitWord i` is in `CorePolyTimeFn`. -/
theorem core_nthBitWord (i : Nat) : CorePolyTimeFn (nthBitWord i) := by
  have hd := core_drop i
  have hhead := core_comp core_headBit hd
  have hnil := core_isNil_of hd
  have hite := core_ite hnil (core_const [false]) hhead
  refine CorePolyTimeFn.of_eq hite (fun w => ?_)
  cases h : w.drop i with
  | nil => simp [nthBitWord, h]
  | cons b bs => simp [nthBitWord, h]

/-- For every fixed `k`, `fun w => w.take k` is in `CorePolyTimeFn`. -/
theorem core_take (k : Nat) : CorePolyTimeFn (fun w : Word => w.take k) := by
  induction k with
  | zero =>
      refine CorePolyTimeFn.of_eq (core_const []) (fun _ => rfl)
  | succ k ih =>
      have hhead : CorePolyTimeFn (fun w : Word => match w with | [] => [] | b :: _ => [b]) :=
        core_headBit
      have htail : CorePolyTimeFn (fun w : Word => w.tail.take k) :=
        core_comp ih core_tailW
      have happ := core_append hhead htail
      refine CorePolyTimeFn.of_eq happ (fun w => ?_)
      cases w with
      | nil => simp
      | cons b ws => simp

/-- Bitwise negation of a binary word (`w.map (! ·)`). -/
def negateWord (w : Word) : Word :=
  w.map (! ·)

/-- `negateWord` is involutive. -/
@[simp] theorem negateWord_negateWord (w : Word) : negateWord (negateWord w) = w := by
  induction w with
  | nil => rfl
  | cons b ws ih =>
      simp only [negateWord, List.map_cons, Bool.not_not] at ih ⊢
      exact congrArg (List.cons b) ih

/-- `negateWord` preserves word length. -/
@[simp] theorem negateWord_length (w : Word) : (negateWord w).length = w.length :=
  List.length_map _

/-- Bitwise negation `negateWord` is computable in `CorePolyTimeFn`. -/
theorem core_negateWord : CorePolyTimeFn negateWord := by
  let stepFn : Bool → Word → Word → Word := fun b st _ =>
    let rem := fstWord st
    let out := sndWord st
    pairWord rem.tail (if rem.isEmpty then out else out ++ [!b])
  have hstep2 : CorePolyTimeFn (fun p : Word =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hrem := core_fst_of hst
    have hout := core_snd_of hst
    have hremTail := core_tailW_of hrem
    have hremNil := core_isNil_of hrem
    have hbit := core_comp core_headBit core_fst
    have hneg : CorePolyTimeFn (fun p : Word => [!(fstWord p).headD false]) := by
      have hite := core_ite (core_eq hbit (core_const [true]))
        (core_const [false]) (core_const [true])
      refine CorePolyTimeFn.of_eq hite (fun p => ?_)
      cases h : fstWord p with
      | nil => simp
      | cons b bs => cases b <;> simp
    have hnewOut := core_ite hremNil hout (core_append hout hneg)
    refine CorePolyTimeFn.of_eq (core_pair hremTail hnewOut) (fun p => ?_)
    simp only [stepFn]
    cases (fstWord (fstWord (sndWord p))).isEmpty <;> simp
  have hloop2 := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep2
    (fun u st => ∃ rem out, st = pairWord rem out ∧ rem.length + out.length = u.length)
    3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u b st ⟨rem, out, hst, hlen⟩ => by
      subst hst
      refine ⟨?_, ?_⟩
      · rw [pairWord_length]
        simp only [Nat.pow_one]
        omega
      · simp only [stepFn, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil => exact ⟨[], out, rfl, by simpa using hlen⟩
        | cons r rs =>
            refine ⟨rs, out ++ [!b], rfl, ?_⟩
            simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢
            omega)
  have hsnd := core_snd_of hloop2
  refine CorePolyTimeFn.of_eq hsnd (fun u => ?_)
  have hfold : ∀ (xs rem out : Word), xs.length ≤ rem.length →
      sndWord (xs.foldl (fun a b => stepFn b a u) (pairWord rem out)) =
        out ++ negateWord xs := by
    intro xs
    induction xs with
    | nil =>
        intro rem out _
        simp [negateWord]
    | cons x xs ih =>
        intro rem out hle
        cases rem with
        | nil => simp at hle
        | cons r rs =>
            simp only [List.foldl_cons, stepFn, fstWord_pairWord, sndWord_pairWord,
              List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [ih rs (out ++ [!x]) (by simp at hle; omega)]
            simp [negateWord, List.append_assoc]
  simpa using hfold u u [] (Nat.le_refl _)

/-- Produces a word strictly longer than every word in `xs`: `List.replicate (maxLen + 1) false`. -/
def freshWord (xs : List Word) : Word :=
  List.replicate (xs.foldl (fun m w => max m w.length) 0 + 1) false

/-- Helper: folding `max` with initial accumulator `a` is always at least `a`. -/
private theorem foldl_max_ge_init (xs : List Word) (a : Nat) :
    a ≤ xs.foldl (fun m w => max m w.length) a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl a
  | cons x xs ih =>
      exact Nat.le_trans (Nat.le_max_left a x.length) (ih (max a x.length))

/-- Helper: folding `max` dominates the length of every list element. -/
private theorem foldl_max_ge_mem {xs : List Word} {w : Word} (hw : w ∈ xs) (a : Nat) :
    w.length ≤ xs.foldl (fun m u => max m u.length) a := by
  induction xs generalizing a with
  | nil => cases hw
  | cons x xs ih =>
      rcases List.mem_cons.mp hw with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right a w.length) (foldl_max_ge_init xs _)
      · exact ih hmem (max a x.length)

/-- `freshWord xs` is strictly longer than every word in `xs`. -/
theorem freshWord_length_gt {xs : List Word} {w : Word} (hw : w ∈ xs) :
    w.length < (freshWord xs).length := by
  simp only [freshWord, List.length_replicate]
  exact Nat.lt_succ_of_le (foldl_max_ge_mem hw 0)

/-- `freshWord xs` does not belong to `xs`. -/
theorem freshWord_not_mem (xs : List Word) : freshWord xs ∉ xs := by
  intro hmem
  exact Nat.lt_irrefl _ (freshWord_length_gt hmem)

/-- Converts a word to `List.replicate w.length false` in `CorePolyTimeFn`. -/
theorem core_zeroOfLen : CorePolyTimeFn (fun w : Word => List.replicate w.length false) := by
  let stepFn : Bool → Word → Word → Word := fun _ st _ =>
    let rem := fstWord st
    let out := sndWord st
    pairWord rem.tail (if rem.isEmpty then out else false :: out)
  have hstep : CorePolyTimeFn (fun p : Word =>
      stepFn ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hst := core_fst_of core_snd
    have hrem := core_fst_of hst
    have hout := core_snd_of hst
    have hite := core_ite (core_isNil_of hrem) hout (core_consBit_of hout false)
    refine CorePolyTimeFn.of_eq (core_pair (core_tailW_of hrem) hite) (fun p => ?_)
    simp only [stepFn]
    cases (fstWord (fstWord (sndWord p))).isEmpty <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u st => ∃ rem out, st = pairWord rem out ∧ rem.length + out.length = u.length)
    3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u b st ⟨rem, out, hst, hlen⟩ => by
      subst hst
      refine ⟨?_, ?_⟩
      · rw [pairWord_length]
        simp only [Nat.pow_one]
        omega
      · simp only [stepFn, fstWord_pairWord, sndWord_pairWord]
        cases rem with
        | nil => exact ⟨[], out, rfl, by simpa using hlen⟩
        | cons r rs =>
            refine ⟨rs, false :: out, rfl, ?_⟩
            simp only [List.length_cons] at hlen ⊢
            omega)
  refine CorePolyTimeFn.of_eq (core_snd_of hloop) (fun u => ?_)
  have hfold : ∀ (xs rem out : Word), xs.length ≤ rem.length →
      sndWord (xs.foldl (fun a b => stepFn b a u) (pairWord rem out)) =
        List.replicate xs.length false ++ out := by
    intro xs
    induction xs with
    | nil => intro rem out _; simp
    | cons x xs ih =>
        intro rem out hle
        cases rem with
        | nil => simp at hle
        | cons r rs =>
            simp only [List.foldl_cons, stepFn, fstWord_pairWord, sndWord_pairWord,
              List.tail_cons, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            rw [ih rs (false :: out) (by simp at hle; omega)]
            simp only [List.length_cons, List.replicate_succ]
            clear ih hle
            induction xs.length with
            | zero => simp
            | succ m ihm => simp [List.replicate_succ, ihm]
  simpa using hfold u u [] (Nat.le_refl _)

/-- A `CorePolyTimeFn` fresh-word generator: produces `List.replicate (z.length + 1) false`,
which is strictly longer than every entry inside `encodeTuple xs`. -/
def freshTuplePad (z : Word) : Word :=
  false :: List.replicate z.length false

/-- `freshTuplePad` is computable in `CorePolyTimeFn`. -/
theorem core_freshTuplePad : CorePolyTimeFn freshTuplePad :=
  core_consBit_of core_zeroOfLen false

/-- Every entry `w ∈ xs` has length strictly less than `(encodeTuple xs).length` when `xs` is nonempty,
and in all cases strictly less than `(freshTuplePad (encodeTuple xs)).length`. -/
theorem mem_length_lt_freshTuplePad {xs : List Word} {w : Word} (hw : w ∈ xs) :
    w.length < (freshTuplePad (encodeTuple xs)).length := by
  have hle : w.length ≤ (encodeTuple xs).length := by
    induction xs with
    | nil => cases hw
    | cons x xs ih =>
        rcases List.mem_cons.mp hw with rfl | hmem
        · simp only [encodeTuple, pairWord_length]
          omega
        · have hsub := ih hmem
          simp only [encodeTuple, pairWord_length]
          omega
  simp only [freshTuplePad, List.length_cons, List.length_replicate]
  omega

/-- `freshTuplePad (encodeTuple xs)` never belongs to `xs`. -/
theorem freshTuplePad_not_mem (xs : List Word) :
    freshTuplePad (encodeTuple xs) ∉ xs := by
  intro hmem
  exact Nat.lt_irrefl _ (mem_length_lt_freshTuplePad hmem)

/-! ## Section 3: Hamming Distance, Agreement, and Hamming-Ball Combinatorics -/

/-- Canonical list of all `2 ^ n` binary words of exact length `n`. -/
def allBitVecs : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allBitVecs n).map (false :: ·) ++ (allBitVecs n).map (true :: ·)

/-- `allBitVecs n` has exact length `2 ^ n`. -/
@[simp] theorem allBitVecs_length (n : Nat) : (allBitVecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [allBitVecs, ih, Nat.pow_succ, Nat.mul_two]

/-- Membership in `allBitVecs n` characterizes binary words of exact length `n`. -/
theorem mem_allBitVecs_iff (n : Nat) (v : Word) :
    v ∈ allBitVecs n ↔ v.length = n := by
  induction n generalizing v with
  | zero =>
      simp [allBitVecs]
  | succ n ih =>
      simp only [allBitVecs, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
      · intro hv
        cases v with
        | nil => simp at hv
        | cons b u =>
            have hu : u ∈ allBitVecs n := (ih u).mpr (by simpa using hv)
            cases b
            · exact Or.inl ⟨u, hu, rfl⟩
            · exact Or.inr ⟨u, hu, rfl⟩

/-- `allBitVecs n` contains no duplicates. -/
theorem allBitVecs_nodup (n : Nat) : (allBitVecs n).Nodup := by
  induction n with
  | zero => simp [allBitVecs]
  | succ n ih =>
      rw [allBitVecs, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
              ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro x hx1 y hx2 hxy
      subst hxy
      rcases List.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases List.mem_map.mp hx2 with ⟨_, _, h⟩
      cases h

/-- Coordinatewise Hamming distance between two binary words of equal length (counting differing
positions up to the shorter length). -/
def listHammingDist : Word → Word → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => (if a = b then 0 else 1) + listHammingDist xs ys

/-- Coordinatewise Hamming agreement between two binary words (counting matching positions up to
the shorter length). -/
def listHammingAgree : Word → Word → Nat
  | [], _ => 0
  | _, [] => 0
  | a :: xs, b :: ys => (if a = b then 1 else 0) + listHammingAgree xs ys

/-- For words of equal length `n`, Hamming distance plus agreement equals `n`. -/
theorem listHammingDist_add_agree :
    ∀ {u v : Word}, u.length = v.length →
      listHammingDist u v + listHammingAgree u v = u.length
  | [], [], _ => rfl
  | a :: xs, b :: ys, h => by
      have h' : xs.length = ys.length := by simpa using h
      have ih := listHammingDist_add_agree h'
      simp only [listHammingDist, listHammingAgree, List.length_cons]
      by_cases hab : a = b <;> simp [hab] <;> omega

/-- Symmetry of `listHammingDist`. -/
theorem listHammingDist_symm : ∀ (u v : Word), listHammingDist u v = listHammingDist v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, b :: ys => by
      simp only [listHammingDist, listHammingDist_symm xs ys, eq_comm]

/-- Symmetry of `listHammingAgree`. -/
theorem listHammingAgree_symm : ∀ (u v : Word), listHammingAgree u v = listHammingAgree v u
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, b :: ys => by
      simp only [listHammingAgree, listHammingAgree_symm xs ys, eq_comm]

/-- Zero Hamming distance between equal-length words implies equality. -/
theorem eq_of_listHammingDist_eq_zero :
    ∀ {u v : Word}, u.length = v.length → listHammingDist u v = 0 → u = v
  | [], [], _, _ => rfl
  | a :: xs, b :: ys, hlen, hdist => by
      have hlen' : xs.length = ys.length := by simpa using hlen
      simp only [listHammingDist] at hdist
      have hab : a = b := by
        by_contra hne
        simp [hne] at hdist
      have htail : listHammingDist xs ys = 0 := by simpa [hab] using hdist
      rw [hab, eq_of_listHammingDist_eq_zero hlen' htail]

/-- Distance from a word to itself is zero. -/
@[simp] theorem listHammingDist_self : ∀ (u : Word), listHammingDist u u = 0
  | [] => rfl
  | _ :: xs => by simp [listHammingDist, listHammingDist_self xs]

/-- Agreement of a word with itself equals its length. -/
@[simp] theorem listHammingAgree_self : ∀ (u : Word), listHammingAgree u u = u.length
  | [] => rfl
  | _ :: xs => by simp [listHammingAgree, listHammingAgree_self xs]; omega

/-- Negating both words preserves Hamming agreement. -/
theorem listHammingAgree_negateWord :
    ∀ (u v : Word), listHammingAgree (negateWord u) (negateWord v) = listHammingAgree u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, b :: ys => by
      have ih := listHammingAgree_negateWord xs ys
      unfold negateWord at ih ⊢
      simp only [List.map_cons, listHammingAgree, ih]
      cases a <;> cases b <;> rfl

/-- Negating both words preserves Hamming distance. -/
theorem listHammingDist_negateWord :
    ∀ (u v : Word), listHammingDist (negateWord u) (negateWord v) = listHammingDist u v
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | a :: xs, b :: ys => by
      have ih := listHammingDist_negateWord xs ys
      unfold negateWord at ih ⊢
      simp only [List.map_cons, listHammingDist, ih]
      cases a <;> cases b <;> rfl

/-- Triangle inequality for `listHammingDist` on equal-length words. -/
theorem listHammingDist_triangle :
    ∀ {u v w : Word}, u.length = v.length → v.length = w.length →
      listHammingDist u w ≤ listHammingDist u v + listHammingDist v w
  | [], [], [], _, _ => Nat.le_refl 0
  | a :: xs, b :: ys, c :: zs, h1, h2 => by
      have ih := listHammingDist_triangle (by simpa using h1) (by simpa using h2)
      simp only [listHammingDist]
      cases a <;> cases b <;> cases c <;> simp <;> omega

/-- Splitting `listHammingAgree` across list concatenation when left halves have equal length. -/
theorem listHammingAgree_append :
    ∀ {u₁ u₂ v₁ v₂ : Word}, u₁.length = v₁.length →
      listHammingAgree (u₁ ++ u₂) (v₁ ++ v₂) = listHammingAgree u₁ v₁ + listHammingAgree u₂ v₂
  | [], _, [], _, _ => by simp [listHammingAgree]
  | a :: xs, u₂, b :: ys, v₂, h => by
      have ih := listHammingAgree_append (u₂ := u₂) (v₂ := v₂) (by simpa using h)
      simp only [List.cons_append, listHammingAgree, ih]
      omega

/-- Exact Hamming ball of radius `r` around `center` inside `{0, 1}^n`. -/
def hammingBall (n r : Nat) (center : Word) : List Word :=
  (allBitVecs n).filter (fun v => decide (listHammingDist v center ≤ r))

/-- Closed-form Hamming ball cardinality `∑_{j=0}^{r} (n choose j)`. -/
def hammingBallSize (n r : Nat) : Nat :=
  ∑ j ∈ Finset.range (r + 1), Nat.choose n j

/-- Membership characterization for `hammingBall n r center`. -/
theorem mem_hammingBall_iff (n r : Nat) (center v : Word) :
    v ∈ hammingBall n r center ↔ v.length = n ∧ listHammingDist v center ≤ r := by
  simp [hammingBall, mem_allBitVecs_iff]

/-- Pascal recursion for `hammingBallSize`:
`hammingBallSize (n + 1) (r + 1) = hammingBallSize n (r + 1) + hammingBallSize n r`. -/
theorem hammingBallSize_succ_succ (n r : Nat) :
    hammingBallSize (n + 1) (r + 1) = hammingBallSize n (r + 1) + hammingBallSize n r := by
  unfold hammingBallSize
  rw [Finset.sum_range_succ']
  have hstep : ∑ k ∈ Finset.range (r + 1), Nat.choose (n + 1) (k + 1) =
      ∑ k ∈ Finset.range (r + 1), (Nat.choose n k + Nat.choose n (k + 1)) := by
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Nat.choose_succ_succ, Nat.add_comm]
  rw [hstep, Finset.sum_add_distrib]
  have hshift : ∑ k ∈ Finset.range (r + 1), Nat.choose n (k + 1) + Nat.choose n 0 =
      ∑ j ∈ Finset.range (r + 1 + 1), Nat.choose n j :=
    (Finset.sum_range_succ' (fun j => Nat.choose n j) (r + 1)).symm
  have h0 : Nat.choose (n + 1) 0 = Nat.choose n 0 := by simp
  rw [h0]
  omega

/-- Base case `r = 0`: the radius-0 Hamming ball has size `1`. -/
@[simp] theorem hammingBallSize_zero_right (n : Nat) : hammingBallSize n 0 = 1 := by
  simp [hammingBallSize]

/-- Exact cardinality theorem: for every `center` of length `n`,
`(hammingBall n r center).length = hammingBallSize n r`. -/
theorem hammingBall_length (n r : Nat) (center : Word) (hc : center.length = n) :
    (hammingBall n r center).length = hammingBallSize n r := by
  induction n generalizing r center with
  | zero =>
      cases center with
      | nil =>
          simp only [hammingBall, allBitVecs, List.filter, listHammingDist, Nat.zero_le,
            decide_true, List.length_singleton, hammingBallSize]
          rw [Finset.sum_range_succ']
          have hz : ∑ k ∈ Finset.range r, Nat.choose 0 (k + 1) = 0 := by
            refine Finset.sum_eq_zero (fun k _ => Nat.choose_zero_succ k)
          rw [hz]
          simp
      | cons _ _ => simp at hc
  | succ n ih =>
      cases center with
      | nil => simp at hc
      | cons b bs =>
          have hbs : bs.length = n := by simpa using hc
          simp only [hammingBall, allBitVecs, List.filter_append, List.length_append,
            List.filter_map]
          have hfalse : ((allBitVecs n).filter (fun v =>
              decide (listHammingDist (false :: v) (b :: bs) ≤ r))).length =
              if b = false then hammingBallSize n r
              else if r = 0 then 0 else hammingBallSize n (r - 1) := by
            cases b with
            | false =>
                simp only [listHammingDist, ↓reduceIte, Nat.zero_add]
                exact ih r bs hbs
            | true =>
                simp only [listHammingDist, Bool.false_eq_true, ↓reduceIte]
                cases r with
                | zero =>
                    have hnil : (allBitVecs n).filter (fun v =>
                        decide (1 + listHammingDist v bs ≤ 0)) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro v _
                      simp
                    rw [hnil]
                    rfl
                | succ r' =>
                    have hfilt : (allBitVecs n).filter (fun v =>
                        decide (1 + listHammingDist v bs ≤ r' + 1)) =
                        (allBitVecs n).filter (fun v => decide (listHammingDist v bs ≤ r')) := by
                      congr 1; funext v; exact decide_eq_decide.mpr (by omega)
                    rw [hfilt]
                    exact ih r' bs hbs
          have htrue : ((allBitVecs n).filter (fun v =>
              decide (listHammingDist (true :: v) (b :: bs) ≤ r))).length =
              if b = true then hammingBallSize n r
              else if r = 0 then 0 else hammingBallSize n (r - 1) := by
            cases b with
            | true =>
                simp only [listHammingDist, ↓reduceIte, Nat.zero_add]
                exact ih r bs hbs
            | false =>
                simp only [listHammingDist, Bool.true_eq_false, ↓reduceIte]
                cases r with
                | zero =>
                    have hnil : (allBitVecs n).filter (fun v =>
                        decide (1 + listHammingDist v bs ≤ 0)) = [] := by
                      rw [List.filter_eq_nil_iff]
                      intro v _
                      simp
                    rw [hnil]
                    rfl
                | succ r' =>
                    have hfilt : (allBitVecs n).filter (fun v =>
                        decide (1 + listHammingDist v bs ≤ r' + 1)) =
                        (allBitVecs n).filter (fun v => decide (listHammingDist v bs ≤ r')) := by
                      congr 1; funext v; exact decide_eq_decide.mpr (by omega)
                    rw [hfilt]
                    exact ih r' bs hbs
          simp only [List.length_map, Function.comp_def]
          rw [hfalse, htrue]
          cases b <;> cases r with
          | zero => simp
          | succ r' =>
              simp only [Nat.add_sub_cancel, hammingBallSize_succ_succ, ↓reduceIte,
                Bool.false_eq_true, Bool.true_eq_false, Nat.add_eq_zero_iff, Nat.one_ne_zero,
                and_false]
              try omega

/-- The full-radius Hamming ball has cardinality `2 ^ n`. -/
theorem hammingBallSize_self (n : Nat) : hammingBallSize n n = 2 ^ n := by
  simpa [hammingBallSize] using Nat.sum_range_choose n

/-- Monotonicity of `hammingBallSize` in the radius `r`. -/
theorem hammingBallSize_mono {n r₁ r₂ : Nat} (h : r₁ ≤ r₂) :
    hammingBallSize n r₁ ≤ hammingBallSize n r₂ := by
  unfold hammingBallSize
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ h))

/-- Every strict sub-radius Hamming ball has cardinality strictly less than `2 ^ n`. -/
theorem hammingBallSize_lt_two_pow {n r : Nat} (hr : r < n) :
    hammingBallSize n r < 2 ^ n := by
  rw [← hammingBallSize_self n]
  unfold hammingBallSize
  have hle : r + 1 ≤ n := hr
  have hsub : Finset.range (r + 1) ⊆ Finset.range n := Finset.range_mono hle
  have hsum1 : ∑ j ∈ Finset.range (r + 1), Nat.choose n j ≤
      ∑ j ∈ Finset.range n, Nat.choose n j :=
    Finset.sum_le_sum_of_subset hsub
  have hsplit : ∑ j ∈ Finset.range (n + 1), Nat.choose n j =
      ∑ j ∈ Finset.range n, Nat.choose n j + Nat.choose n n :=
    Finset.sum_range_succ (fun j => Nat.choose n j) n
  rw [hsplit, Nat.choose_self]
  omega

/-- Majority half-cube inequality: whenever `2 * m > n` and `m ≤ n`, the Hamming ball of error
radius `n - m` covers at most half of `{0, 1}^n`. -/
theorem two_mul_hammingBallSize_le_two_pow {m n : Nat} (hmn : m ≤ n) (hmaj : n < 2 * m) :
    2 * hammingBallSize n (n - m) ≤ 2 ^ n := by
  set e := n - m
  have he : 2 * e < n := by omega
  have hdisj : Disjoint (Finset.range (e + 1)) ((Finset.range (e + 1)).image (fun j => n - j)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Finset.mem_range] at hx1
    rw [Finset.mem_image] at hx2
    rcases hx2 with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hj
    omega
  have hinj : Set.InjOn (fun j => n - j) (Finset.range (e + 1) : Set Nat) := by
    intro a ha b hb hab
    simp only [Finset.mem_coe, Finset.mem_range] at ha hb
    change n - a = n - b at hab
    omega
  have hsym : ∑ x ∈ (Finset.range (e + 1)).image (fun j => n - j), Nat.choose n x =
      hammingBallSize n e := by
    rw [Finset.sum_image hinj]
    unfold hammingBallSize
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_range] at hj
    exact Nat.choose_symm (by omega)
  have hsub : Finset.range (e + 1) ∪ (Finset.range (e + 1)).image (fun j => n - j) ⊆
      Finset.range (n + 1) := by
    intro x hx
    rw [Finset.mem_union] at hx
    rw [Finset.mem_range]
    rcases hx with hx | hx
    · rw [Finset.mem_range] at hx; omega
    · rw [Finset.mem_image] at hx
      rcases hx with ⟨j, hj, rfl⟩
      omega
  have htot := Finset.sum_le_sum_of_subset (f := fun j => Nat.choose n j) hsub
  rw [Finset.sum_union hdisj, hsym, Nat.sum_range_choose] at htot
  change hammingBallSize n e + hammingBallSize n e ≤ 2 ^ n at htot
  omega

/-- Pads or truncates a word to exact length `n` using trailing `false` bits. -/
def padToLen (n : Nat) (c : Word) : Word :=
  (c ++ List.replicate n false).take n

/-- `padToLen n c` always has exact length `n`. -/
@[simp] theorem padToLen_length (n : Nat) (c : Word) : (padToLen n c).length = n := by
  simp [padToLen]

/-- `padToLen n c` is the identity on words of exact length `n`. -/
@[simp] theorem padToLen_of_length {n : Nat} {c : Word} (hc : c.length = n) :
    padToLen n c = c := by
  simp [padToLen, hc]

/-- For every fixed `n`, `padToLen n` is computable in `CorePolyTimeFn`. -/
theorem core_padToLen (n : Nat) : CorePolyTimeFn (padToLen n) :=
  CorePolyTimeFn.of_eq
    (core_comp (core_take n) (core_append core_id (core_const (List.replicate n false))))
    (fun _ => rfl)

/-- For any fixed finite dispatch table `f : Word → Word`, evaluating `f (padToLen n c)` is
computable in `CorePolyTimeFn`. -/
theorem core_finiteTable (n : Nat) (f : Word → Word) :
    CorePolyTimeFn (fun c : Word => f (padToLen n c)) := by
  have haux : ∀ (us : List Word) (default : Word),
      CorePolyTimeFn (fun c : Word =>
        match us.find? (fun u => decide (padToLen n c = u)) with
        | some u => f u
        | none => default) := by
    intro us default
    induction us with
    | nil =>
        refine CorePolyTimeFn.of_eq (core_const default) (fun _ => rfl)
    | cons u us ih =>
        have hite := core_ite (core_eq (core_padToLen n) (core_const u))
          (core_const (f u)) ih
        refine CorePolyTimeFn.of_eq hite (fun c => ?_)
        by_cases hcu : padToLen n c = u <;> simp [hcu]
  refine CorePolyTimeFn.of_eq (haux (allBitVecs n) []) (fun c => ?_)
  have hmem : padToLen n c ∈ allBitVecs n := (mem_allBitVecs_iff n _).mpr (padToLen_length n c)
  have hfind : ∃ u, (allBitVecs n).find? (fun u => decide (padToLen n c = u)) = some u := by
    cases hf : (allBitVecs n).find? (fun u => decide (padToLen n c = u)) with
    | some u => exact ⟨u, rfl⟩
    | none =>
        have hnone := List.find?_eq_none.mp hf (padToLen n c) hmem
        simp at hnone
  rcases hfind with ⟨u, hu⟩
  have heq : padToLen n c = u := of_decide_eq_true (List.find?_some (p := fun u => decide (padToLen n c = u)) hu)
  rw [hu, heq]

/-- For any fixed `n` and `r`, mapping `c` to the encoded Hamming ball
`encodeTuple (hammingBall n r (padToLen n c))` is computable in `CorePolyTimeFn`. -/
theorem core_hammingBall (n r : Nat) :
    CorePolyTimeFn (fun c : Word => encodeTuple (hammingBall n r (padToLen n c))) :=
  core_finiteTable n (fun u => encodeTuple (hammingBall n r u))

/-! ## Section 4: Frequency Computation `PF(m, n)`, Verbosity, `P-mc(n)`, and `P`-Selectivity -/

/-- Pairwise distinctness of an `n`-tuple of binary words (`Function.Injective xs`). -/
def PairwiseDistinct {n : Nat} (xs : Fin n → Word) : Prop :=
  Function.Injective xs

/-- Characteristic bit-vector `(A (xs 0), …, A (xs (n - 1)))` of language `A` on tuple `xs`. -/
def charVec (A : Word → Bool) {n : Nat} (xs : Fin n → Word) : Word :=
  List.ofFn (fun i : Fin n => A (xs i))

/-- `charVec A xs` has exact length `n`. -/
@[simp] theorem charVec_length (A : Word → Bool) {n : Nat} (xs : Fin n → Word) :
    (charVec A xs).length = n := by
  simp [charVec]

/-- Negating `charVec A xs` produces `charVec (fun x => !A x) xs`. -/
@[simp] theorem negateWord_charVec (A : Word → Bool) {n : Nat} (xs : Fin n → Word) :
    negateWord (charVec A xs) = charVec (fun x => !A x) xs := by
  simp [negateWord, charVec, List.map_ofFn, Function.comp_def]

/-- Consistency of a language `A` with an `(m, n)`-frequency approximator `f`: on every
pairwise-distinct `n`-tuple `xs`, `f` returns an `n`-bit vector agreeing with `charVec A xs`
in at least `m` coordinates. -/
def FreqConsistent (f : Word → Word) (m n : Nat) (A : Word → Bool) : Prop :=
  ∀ xs : Fin n → Word, PairwiseDistinct xs →
    let out := f (encodeTuple (List.ofFn xs))
    out.length = n ∧ m ≤ listHammingAgree out (charVec A xs)

/-- Consistency of a language `A` with an `(n, k)`-verbose approximator `g`: on every
pairwise-distinct `n`-tuple `xs`, `decodeTuple (g (encodeTuple (List.ofFn xs)))` lists at most `k`
candidate vectors and includes the true characteristic vector `charVec A xs`. -/
def VerboseConsistent (g : Word → Word) (n k : Nat) (A : Word → Bool) : Prop :=
  ∀ xs : Fin n → Word, PairwiseDistinct xs →
    let S := decodeTuple (g (encodeTuple (List.ofFn xs)))
    S.length ≤ k ∧ charVec A xs ∈ S

/-- Polynomial-time frequency computation `PF(m, n)` (Beigel–Kummer–Stephan 1995): there exists a
`CorePolyTimeFn` function `f` that on every pairwise-distinct `n`-tuple outputs an `n`-bit vector
agreeing with `A` on at least `m` coordinates. -/
def InPFreq (m n : Nat) (A : Word → Bool) : Prop :=
  ∃ f : Word → Word, CorePolyTimeFn f ∧ FreqConsistent f m n A

/-- Polynomial-time `(n, k)`-verbose (`k`-approximable) sets: there exists a `CorePolyTimeFn`
function `g` that on every pairwise-distinct `n`-tuple outputs a list of at most `k` Boolean
vectors containing `(A (xs 0), …, A (xs (n - 1)))`. -/
def InPVerbose (n k : Nat) (A : Word → Bool) : Prop :=
  ∃ g : Word → Word, CorePolyTimeFn g ∧ VerboseConsistent g n k A

/-- Polynomial-time `n`-membership-comparable sets `P-mc(n)`: equivalently `(n, 2^n - 1)`-verbose,
excluding at least one candidate characteristic vector on every pairwise-distinct `n`-tuple. -/
def InPMc (n : Nat) (A : Word → Bool) : Prop :=
  InPVerbose n (2 ^ n - 1) A

/-- Polynomial-time `P`-selective sets (Selman 1979): a `CorePolyTimeFn` selector `s` on `pairWord x y`
returns either `x` or `y`, and chooses a member of `A` whenever at least one of `{x, y}` lies in `A`. -/
def InPSelective (A : Word → Bool) : Prop :=
  ∃ s : Word → Word, CorePolyTimeFn s ∧
    ∀ x y : Word,
      (s (pairWord x y) = x ∨ s (pairWord x y) = y) ∧
      ((A x = true ∨ A y = true) → A (s (pairWord x y)) = true)

/-- Variant of `PF(m, n)` where the pairwise-distinctness requirement on input tuples is dropped;
used to prove that duplicates collapse every majority threshold `2 * m > n` directly to `InP`. -/
def InPFreqWithDuplicates (m n : Nat) (A : Word → Bool) : Prop :=
  ∃ f : Word → Word, CorePolyTimeFn f ∧
    ∀ xs : Fin n → Word,
      let out := f (encodeTuple (List.ofFn xs))
      out.length = n ∧ m ≤ listHammingAgree out (charVec A xs)

/-! ## Section 5: Exact Structural Lattice and Closure Theorems -/

/-- For every `n ≥ 1`, `InP A` implies `InPFreq n n A` (exact computation on all `n` coordinates). -/
theorem inP_implies_inPFreq_self {n : Nat} (A : Word → Bool) (hA : InP A) :
    InPFreq n n A := by
  have hcore : CorePolyTimeFn (fun x => [A x]) := (inP_iff_corePolyTimeFn A).mp hA
  let f : Word → Word := fun z => List.ofFn (fun i : Fin n => A (nthTupleWord i.val z))
  have hf : CorePolyTimeFn f :=
    core_bitVec_ofFn (fun i z => A (nthTupleWord i.val z))
      (fun i => core_comp hcore (core_nthTupleWord i.val))
  refine ⟨f, hf, fun xs _ => ?_⟩
  have heq : f (encodeTuple (List.ofFn xs)) = charVec A xs := by
    simp [f, charVec, nthTupleWord_ofFn]
  refine ⟨by simp [heq], ?_⟩
  rw [heq, listHammingAgree_self, charVec_length]

/-- Helper: prepending `n - 1` distinct fresh words to `x` yields a pairwise-distinct `n`-tuple
starting at `x`. -/
def padDistinctTuple (n : Nat) (x : Word) : Fin n → Word :=
  fun i => if i.val = 0 then x else List.replicate (x.length + i.val) false

/-- `padDistinctTuple n x` is always pairwise distinct. -/
theorem padDistinctTuple_pairwiseDistinct (n : Nat) (x : Word) :
    PairwiseDistinct (padDistinctTuple n x) := by
  intro i j hij
  ext
  by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
  · omega
  · simp only [padDistinctTuple, hi, hj, ↓reduceIte] at hij
    have hlen := congrArg List.length hij
    simp only [List.length_replicate] at hlen
    omega
  · simp only [padDistinctTuple, hi, hj, ↓reduceIte] at hij
    have hlen := congrArg List.length hij
    simp only [List.length_replicate] at hlen
    omega
  · simp only [padDistinctTuple, hi, hj, ↓reduceIte] at hij
    have hlen := congrArg List.length hij
    simp only [List.length_replicate] at hlen
    omega

/-- Packing `padDistinctTuple n x` into `encodeTuple` is computable in `CorePolyTimeFn`. -/
theorem core_padDistinctTuple (n : Nat) :
    CorePolyTimeFn (fun x => encodeTuple (List.ofFn (padDistinctTuple n x))) := by
  refine core_encodeTuple_ofFn (fun i x => padDistinctTuple n x i) (fun i => ?_)
  by_cases hi : i.val = 0
  · refine CorePolyTimeFn.of_eq core_id (fun x => ?_)
    simp [padDistinctTuple, hi]
  · have hfn : CorePolyTimeFn (fun x : Word =>
        List.replicate x.length false ++ List.replicate i.val false) :=
      core_append core_zeroOfLen (core_const (List.replicate i.val false))
    refine CorePolyTimeFn.of_eq hfn (fun x => ?_)
    simp only [padDistinctTuple, hi, ↓reduceIte]
    rw [List.replicate_add]

/-- For every `n ≥ 1`, `InPFreq n n A` implies `InP A`. -/
theorem inPFreq_self_implies_inP {n : Nat} (hn : 1 ≤ n) {A : Word → Bool}
    (h : InPFreq n n A) : InP A := by
  rcases h with ⟨f, hf, hcons⟩
  rw [inP_iff_corePolyTimeFn]
  have hcomp : CorePolyTimeFn (fun x =>
      nthBitWord 0 (f (encodeTuple (List.ofFn (padDistinctTuple n x))))) :=
    core_comp (core_nthBitWord 0) (core_comp hf (core_padDistinctTuple n))
  refine CorePolyTimeFn.of_eq hcomp (fun x => ?_)
  have hspec := hcons (padDistinctTuple n x) (padDistinctTuple_pairwiseDistinct n x)
  set out := f (encodeTuple (List.ofFn (padDistinctTuple n x)))
  have hlen : out.length = (charVec A (padDistinctTuple n x)).length := by
    simp [hspec.1]
  have hdist0 : listHammingDist out (charVec A (padDistinctTuple n x)) = 0 := by
    have hsum := listHammingDist_add_agree hlen
    have hagree := hspec.2
    omega
  have hout_eq : out = charVec A (padDistinctTuple n x) :=
    eq_of_listHammingDist_eq_zero hlen hdist0
  rw [nthBitWord_eq_getD, hout_eq]
  cases n with
  | zero => omega
  | succ m =>
      simp [charVec, List.ofFn_succ, padDistinctTuple]

/-- Exact characterization of `P` inside the frequency hierarchy: for every `n ≥ 1`,
`InP A ↔ InPFreq n n A`. -/
theorem inP_iff_inPFreq_self {n : Nat} (hn : 1 ≤ n) (A : Word → Bool) :
    InP A ↔ InPFreq n n A :=
  ⟨inP_implies_inPFreq_self A, inPFreq_self_implies_inP hn⟩

/-- Every `(m, n)`-frequency-computable language (with `m ≤ n`) is
`(n, hammingBallSize n (n - m))`-verbose. -/
theorem inPFreq_implies_inPVerbose_hammingBall {m n : Nat} (hmn : m ≤ n) {A : Word → Bool}
    (h : InPFreq m n A) : InPVerbose n (hammingBallSize n (n - m)) A := by
  rcases h with ⟨f, hf, hcons⟩
  refine ⟨fun z => encodeTuple (hammingBall n (n - m) (padToLen n (f z))),
    core_comp (core_hammingBall n (n - m)) hf, fun xs hdist => ?_⟩
  have hspec := hcons xs hdist
  set out := f (encodeTuple (List.ofFn xs))
  rw [decodeTuple_encodeTuple, padToLen_of_length hspec.1]
  refine ⟨?_, ?_⟩
  · rw [hammingBall_length n (n - m) out hspec.1]
  · rw [mem_hammingBall_iff]
    refine ⟨charVec_length A xs, ?_⟩
    have hlen : (charVec A xs).length = out.length := by simp [hspec.1]
    have hsum := listHammingDist_add_agree hlen
    rw [listHammingAgree_symm] at hsum
    have hagree := hspec.2
    simp only [charVec_length] at hsum
    omega

/-- For every `n ≥ 1`, `InP A ↔ InPVerbose n 1 A`. -/
theorem inP_iff_inPVerbose_one {n : Nat} (hn : 1 ≤ n) (A : Word → Bool) :
    InP A ↔ InPVerbose n 1 A := by
  constructor
  · intro hA
    have hfreq := inP_implies_inPFreq_self (n := n) A hA
    have hverb := inPFreq_implies_inPVerbose_hammingBall (Nat.le_refl n) hfreq
    simpa [Nat.sub_self, hammingBallSize_zero_right] using hverb
  · rintro ⟨g, hg, hcons⟩
    rw [inP_iff_corePolyTimeFn]
    have hcomp : CorePolyTimeFn (fun x =>
        nthBitWord 0 (fstWord (g (encodeTuple (List.ofFn (padDistinctTuple n x)))))) :=
      core_comp (core_nthBitWord 0) (core_comp core_fst (core_comp hg (core_padDistinctTuple n)))
    refine CorePolyTimeFn.of_eq hcomp (fun x => ?_)
    have hspec := hcons (padDistinctTuple n x) (padDistinctTuple_pairwiseDistinct n x)
    set z := g (encodeTuple (List.ofFn (padDistinctTuple n x)))
    set S := decodeTuple z
    have hS_eq : S = [charVec A (padDistinctTuple n x)] := by
      cases hS : S with
      | nil =>
          have hmem := hspec.2
          simp [hS] at hmem
      | cons v vs =>
          have hlen := hspec.1
          rw [hS, List.length_cons] at hlen
          have hvs : vs = [] := List.eq_nil_of_length_eq_zero (by omega)
          subst hvs
          have hmem := hspec.2
          rw [hS, List.mem_singleton] at hmem
          rw [hmem]
    have hfst : fstWord z = charVec A (padDistinctTuple n x) := by
      unfold S at hS_eq
      cases hu : unpairWord z with
      | none =>
          rw [decodeTuple_of_unpair_none hu] at hS_eq
          cases hS_eq
      | some p =>
          rw [decodeTuple_of_unpair_some hu] at hS_eq
          have hp1 : p.1 = charVec A (padDistinctTuple n x) := (List.cons.inj hS_eq).1
          rw [unpairWord_sound hu, fstWord_pairWord, hp1]
    rw [nthBitWord_eq_getD, hfst]
    cases n with
    | zero => omega
    | succ m => simp [charVec, List.ofFn_succ, padDistinctTuple]

/-- Monotonicity of `InPVerbose` in the candidate bound `k`. -/
theorem inPVerbose_mono_k {n k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {A : Word → Bool}
    (h : InPVerbose n k₁ A) : InPVerbose n k₂ A := by
  rcases h with ⟨g, hg, hcons⟩
  exact ⟨g, hg, fun xs hdist => ⟨Nat.le_trans (hcons xs hdist).1 hk, (hcons xs hdist).2⟩⟩

/-- Every `(m, n)`-frequency-computable language with `1 ≤ m ≤ n` is `n`-membership-comparable
(`InPMc n A`). -/
theorem inPFreq_implies_inPMc {m n : Nat} (hm1 : 1 ≤ m) (hmn : m ≤ n) {A : Word → Bool}
    (h : InPFreq m n A) : InPMc n A := by
  have hverb := inPFreq_implies_inPVerbose_hammingBall hmn h
  have hlt : hammingBallSize n (n - m) < 2 ^ n := hammingBallSize_lt_two_pow (by omega)
  exact inPVerbose_mono_k (Nat.le_sub_one_of_lt hlt) hverb

/-- Every `P`-selective language belongs to `PF(1, 2)`. -/
theorem inPSelective_implies_inPFreq_one_two {A : Word → Bool} (h : InPSelective A) :
    InPFreq 1 2 A := by
  rcases h with ⟨s, hs, hsel⟩
  let f : Word → Word := fun z =>
    let x := nthTupleWord 0 z
    let y := nthTupleWord 1 z
    if s (pairWord x y) = x then [true, false] else [false, true]
  have hf : CorePolyTimeFn f := by
    have hx := core_nthTupleWord 0
    have hy := core_nthTupleWord 1
    have hsp := core_comp hs (core_pair hx hy)
    have hite := core_ite (core_eq hsp hx) (core_const [true, false]) (core_const [false, true])
    refine CorePolyTimeFn.of_eq hite (fun z => ?_)
    by_cases heq : s (pairWord (nthTupleWord 0 z) (nthTupleWord 1 z)) = nthTupleWord 0 z <;>
      simp [f, heq]
  refine ⟨f, hf, fun xs _ => ?_⟩
  have hx0 : nthTupleWord 0 (encodeTuple (List.ofFn xs)) = xs 0 := nthTupleWord_ofFn xs 0
  have hx1 : nthTupleWord 1 (encodeTuple (List.ofFn xs)) = xs 1 := nthTupleWord_ofFn xs 1
  have hspec := hsel (xs 0) (xs 1)
  have hcv : charVec A xs = [A (xs 0), A (xs 1)] := by
    simp [charVec, List.ofFn_succ]
  simp only [f, hx0, hx1, hcv]
  split_ifs with heq
  · refine ⟨rfl, ?_⟩
    cases h0 : A (xs 0) <;> cases h1 : A (xs 1)
    · decide
    · exfalso
      have htrue := hspec.2 (Or.inr h1)
      rw [heq, h0] at htrue
      exact Bool.false_ne_true htrue
    · decide
    · decide
  · refine ⟨rfl, ?_⟩
    have heq1 : s (pairWord (xs 0) (xs 1)) = xs 1 :=
      hspec.1.resolve_left heq
    cases h0 : A (xs 0) <;> cases h1 : A (xs 1)
    · decide
    · decide
    · exfalso
      have htrue := hspec.2 (Or.inl h0)
      rw [heq1, h1] at htrue
      exact Bool.false_ne_true htrue
    · decide

/-- Exact equivalence `PF(1, 2) = P-mc(2)`: getting at least `1` of `2` coordinates right is
identical to excluding `1` of the `4` Boolean pairs. -/
theorem inPFreq_one_two_iff_inPMc_two (A : Word → Bool) :
    InPFreq 1 2 A ↔ InPMc 2 A := by
  constructor
  · exact inPFreq_implies_inPMc (by omega) (by omega)
  · rintro ⟨g, hg, hcons⟩
    -- Given `g z` encoding `≤ 3` vectors in `{0, 1}^2`, find the first `v ∈ allBitVecs 2`
    -- absent from the first 3 entries of `g z`, and output `negateWord v`!
    let cand0 : Word → Word := fun w => nthTupleWord 0 w
    let cand1 : Word → Word := fun w => nthTupleWord 1 w
    let cand2 : Word → Word := fun w => nthTupleWord 2 w
    let inTop3 (v : Word) : Word → Word := fun w =>
      if cand0 w = v then [true]
      else if cand1 w = v then [true]
      else if cand2 w = v then [true]
      else [false]
    have hInTop3 : ∀ v : Word, CorePolyTimeFn (inTop3 v) := fun v => by
      have h0 := core_eq (core_nthTupleWord 0) (core_const v)
      have h1 := core_eq (core_nthTupleWord 1) (core_const v)
      have h2 := core_eq (core_nthTupleWord 2) (core_const v)
      have hite := core_ite h0 (core_const [true])
        (core_ite h1 (core_const [true])
          (core_ite h2 (core_const [true]) (core_const [false])))
      refine CorePolyTimeFn.of_eq hite (fun w => ?_)
      by_cases e0 : nthTupleWord 0 w = v <;>
        by_cases e1 : nthTupleWord 1 w = v <;>
        by_cases e2 : nthTupleWord 2 w = v <;>
        simp [inTop3, cand0, cand1, cand2, e0, e1, e2]
    let omit2 : Word → Word := fun w =>
      if inTop3 [false, false] w = [false] then [true, true]
      else if inTop3 [false, true] w = [false] then [true, false]
      else if inTop3 [true, false] w = [false] then [false, true]
      else [false, false]
    have homit2 : CorePolyTimeFn omit2 := by
      have hite' :=
        core_ite (core_eq (hInTop3 [false, false]) (core_const [false])) (core_const [true, true])
          (core_ite (core_eq (hInTop3 [false, true]) (core_const [false])) (core_const [true, false])
            (core_ite (core_eq (hInTop3 [true, false]) (core_const [false])) (core_const [false, true])
              (core_const [false, false])))
      refine CorePolyTimeFn.of_eq hite' (fun w => ?_)
      by_cases c0 : inTop3 [false, false] w = [false] <;>
        by_cases c1 : inTop3 [false, true] w = [false] <;>
        by_cases c2 : inTop3 [true, false] w = [false] <;>
        simp [omit2, c0, c1, c2]
    refine ⟨fun z => omit2 (g z), core_comp homit2 hg, fun xs hdist => ?_⟩
    have hspec := hcons xs hdist
    set w := g (encodeTuple (List.ofFn xs))
    set S := decodeTuple w
    have hSlen : S.length ≤ 3 := by simpa using hspec.1
    have hmem : charVec A xs ∈ S := hspec.2
    -- Helper: every element of `S` (which has length `≤ 3`) equals `cand0 w`, `cand1 w`, or `cand2 w`!
    have hmem_top3 : ∀ v ∈ S, inTop3 v w = [true] := by
      intro v hv
      have hdec_enc : ∀ (u : Word), (decodeTuple u).length ≤ 3 →
          ∀ x ∈ decodeTuple u,
            nthTupleWord 0 u = x ∨ nthTupleWord 1 u = x ∨ nthTupleWord 2 u = x := by
        intro u hu x hx
        cases h0 : unpairWord u with
        | none =>
            rw [decodeTuple_of_unpair_none h0] at hx
            cases hx
        | some p0 =>
            have hu0 : u = pairWord p0.1 p0.2 := unpairWord_sound h0
            rw [decodeTuple_of_unpair_some h0] at hx hu
            rcases List.mem_cons.mp hx with rfl | hx1
            · left; simp [nthTupleWord, hu0, fstWord_pairWord]
            · cases h1 : unpairWord p0.2 with
              | none =>
                  rw [decodeTuple_of_unpair_none h1] at hx1
                  cases hx1
              | some p1 =>
                  have hu1 : p0.2 = pairWord p1.1 p1.2 := unpairWord_sound h1
                  rw [decodeTuple_of_unpair_some h1] at hx1 hu
                  rcases List.mem_cons.mp hx1 with rfl | hx2
                  · right; left; simp [nthTupleWord, hu0, hu1, sndWord_pairWord, fstWord_pairWord]
                  · cases h2 : unpairWord p1.2 with
                    | none =>
                        rw [decodeTuple_of_unpair_none h2] at hx2
                        cases hx2
                    | some p2 =>
                        have hu2 : p1.2 = pairWord p2.1 p2.2 := unpairWord_sound h2
                        rw [decodeTuple_of_unpair_some h2] at hx2 hu
                        rcases List.mem_cons.mp hx2 with rfl | hx3
                        · right; right
                          simp [nthTupleWord, hu0, hu1, hu2, sndWord_pairWord, fstWord_pairWord]
                        · exfalso
                          have hlen_p2 : 1 ≤ (decodeTuple p2.2).length :=
                            List.length_pos_of_mem hx3
                          simp only [List.length_cons] at hu
                          omega
      rcases hdec_enc w hSlen v hv with h0 | h1 | h2
      · simp [inTop3, cand0, h0]
      · by_cases e0 : cand0 w = v <;> simp [inTop3, cand0, cand1, e0, h1]
      · by_cases e0 : cand0 w = v <;> by_cases e1 : cand1 w = v <;>
          simp [inTop3, cand0, cand1, cand2, e0, e1, h2]
    have hcv_true : inTop3 (charVec A xs) w = [true] := hmem_top3 _ hmem
    have hcv_form : charVec A xs = [A (xs 0), A (xs 1)] := by
      simp [charVec, List.ofFn_succ]
    -- One of the 4 vectors in `{0,1}^2` is absent from `{cand0 w, cand1 w, cand2 w}`!
    have hex_miss : inTop3 [false, false] w = [false] ∨ inTop3 [false, true] w = [false] ∨
        inTop3 [true, false] w = [false] ∨ inTop3 [true, true] w = [false] := by
      by_contra hall
      push Not at hall
      have hne_false : ∀ v, inTop3 v w ≠ [false] →
          v = cand0 w ∨ v = cand1 w ∨ v = cand2 w := by
        intro v hv
        unfold inTop3 at hv
        split_ifs at hv with e0 e1 e2
        · exact Or.inl e0.symm
        · exact Or.inr (Or.inl e1.symm)
        · exact Or.inr (Or.inr e2.symm)
        · exact absurd rfl hv
      have h1 := hne_false [false, false] hall.1
      have h2 := hne_false [false, true] hall.2.1
      have h3 := hne_false [true, false] hall.2.2.1
      have h4 := hne_false [true, true] hall.2.2.2
      -- 4 distinct elements cannot all belong to a 3-element set `{cand0 w, cand1 w, cand2 w}`!
      rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;>
        rcases h3 with h3 | h3 | h3 <;> rcases h4 with h4 | h4 | h4 <;>
        first
        | exact (by decide : ([false, false] : Word) ≠ [false, true]) (h1.trans h2.symm)
        | exact (by decide : ([false, false] : Word) ≠ [true, false]) (h1.trans h3.symm)
        | exact (by decide : ([false, false] : Word) ≠ [true, true]) (h1.trans h4.symm)
        | exact (by decide : ([false, true] : Word) ≠ [true, false]) (h2.trans h3.symm)
        | exact (by decide : ([false, true] : Word) ≠ [true, true]) (h2.trans h4.symm)
        | exact (by decide : ([true, false] : Word) ≠ [true, true]) (h3.trans h4.symm)
    simp only [omit2]
    split_ifs with c0 c1 c2
    · refine ⟨rfl, ?_⟩
      have hne : charVec A xs ≠ [false, false] := fun heq => by
        rw [heq, c0] at hcv_true; cases hcv_true
      rw [hcv_form] at hne ⊢
      cases h0 : A (xs 0) <;> cases h1 : A (xs 1)
      · exact absurd (by simp [h0, h1]) hne
      · decide
      · decide
      · decide
    · refine ⟨rfl, ?_⟩
      have hne : charVec A xs ≠ [false, true] := fun heq => by
        rw [heq, c1] at hcv_true; cases hcv_true
      rw [hcv_form] at hne ⊢
      cases h0 : A (xs 0) <;> cases h1 : A (xs 1)
      · decide
      · exact absurd (by simp [h0, h1]) hne
      · decide
      · decide
    · refine ⟨rfl, ?_⟩
      have hne : charVec A xs ≠ [true, false] := fun heq => by
        rw [heq, c2] at hcv_true; cases hcv_true
      rw [hcv_form] at hne ⊢
      cases h0 : A (xs 0) <;> cases h1 : A (xs 1)
      · decide
      · decide
      · exact absurd (by simp [h0, h1]) hne
      · decide
    · refine ⟨rfl, ?_⟩
      have c3 : inTop3 [true, true] w = [false] := by
        rcases hex_miss with h | h | h | h
        · exact absurd h c0
        · exact absurd h c1
        · exact absurd h c2
        · exact h
      have hne : charVec A xs ≠ [true, true] := fun heq => by
        rw [heq, c3] at hcv_true; cases hcv_true
      rw [hcv_form] at hne ⊢
      cases h0 : A (xs 0) <;> cases h1 : A (xs 1)
      · decide
      · decide
      · decide
      · exact absurd (by simp [h0, h1]) hne

/-- Monotonicity of `InPFreq` in the accuracy threshold `m`. -/
theorem inPFreq_mono_m {m₁ m₂ n : Nat} (hm : m₁ ≤ m₂) {A : Word → Bool}
    (h : InPFreq m₂ n A) : InPFreq m₁ n A := by
  rcases h with ⟨f, hf, hcons⟩
  exact ⟨f, hf, fun xs hdist => ⟨(hcons xs hdist).1, Nat.le_trans hm (hcons xs hdist).2⟩⟩

/-- Monotonicity of `InPFreq` when increasing tuple arity `n ↦ n + 1` at fixed accuracy `m`:
run `f` on the first `n` distinct inputs and append a dummy `false` bit. -/
theorem inPFreq_mono_n_right {m n : Nat} {A : Word → Bool}
    (h : InPFreq m n A) : InPFreq m (n + 1) A := by
  rcases h with ⟨f, hf, hcons⟩
  let proj : Word → Word := fun z => encodeTuple (List.ofFn (fun i : Fin n => nthTupleWord i.val z))
  have hproj : CorePolyTimeFn proj :=
    core_encodeTuple_ofFn (fun i => nthTupleWord i.val) (fun i => core_nthTupleWord i.val)
  let f' : Word → Word := fun z => f (proj z) ++ [false]
  have hf' : CorePolyTimeFn f' := core_append (core_comp hf hproj) (core_const [false])
  refine ⟨f', hf', fun xs hdist => ?_⟩
  let xsInit : Fin n → Word := fun i => xs i.castSucc
  have hdistInit : PairwiseDistinct xsInit := fun i j hij => by
    have hfin := hdist hij
    exact Fin.ext (by simpa [Fin.castSucc] using congrArg Fin.val hfin)
  have hproj_eq : proj (encodeTuple (List.ofFn xs)) = encodeTuple (List.ofFn xsInit) := by
    simp only [proj, xsInit]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 _
    simp only [List.length_ofFn] at hi1
    simp only [List.getElem_ofFn]
    have hlt : i < n + 1 := Nat.lt_trans hi1 (Nat.lt_succ_self n)
    simpa [Fin.castSucc] using nthTupleWord_ofFn xs ⟨i, hlt⟩
  have hspec := hcons xsInit hdistInit
  have hcv : charVec A xs = charVec A xsInit ++ [A (xs (Fin.last n))] := by
    apply List.ext_getElem (by simp [charVec])
    intro i hi1 hi2
    have hi1' : i < n + 1 := by simpa [charVec] using hi1
    by_cases hlt : i < n
    · have hlenL : i < (charVec A xsInit).length := by simp [charVec, hlt]
      rw [List.getElem_append_left hlenL]
      simp only [charVec, xsInit, List.getElem_ofFn, Fin.castSucc, Fin.castAdd]
      rfl
    · have heq : i = n := by omega
      subst i
      have hlenR : (charVec A xsInit).length ≤ n := by simp [charVec]
      rw [List.getElem_append_right hlenR]
      simp only [charVec, List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
      rfl
  refine ⟨?_, ?_⟩
  · change (f (proj (encodeTuple (List.ofFn xs))) ++ [false]).length = n + 1
    rw [hproj_eq, List.length_append, List.length_singleton, hspec.1]
  · change m ≤ listHammingAgree (f (proj (encodeTuple (List.ofFn xs))) ++ [false]) (charVec A xs)
    rw [hproj_eq, hcv, listHammingAgree_append (by simp [hspec.1])]
    exact Nat.le_trans hspec.2 (Nat.le_add_right _ _)

/-- Simultaneous decrement law `PF(m + 1, n + 1) ⊆ PF(m, n)`: pad any pairwise-distinct `n`-tuple
with the fresh word `freshTuplePad`, invoke the `(m + 1, n + 1)` approximator, and drop the padded
coordinate's output bit. -/
theorem inPFreq_drop_one {m n : Nat} {A : Word → Bool}
    (h : InPFreq (m + 1) (n + 1) A) : InPFreq m n A := by
  rcases h with ⟨f, hf, hcons⟩
  let extFn : Fin (n + 1) → Word → Word := fun i z =>
    if hlt : i.val < n then nthTupleWord i.val z else freshTuplePad z
  have hext : CorePolyTimeFn (fun z => encodeTuple (List.ofFn (fun i => extFn i z))) := by
    refine core_encodeTuple_ofFn extFn (fun i => ?_)
    by_cases hlt : i.val < n
    · refine CorePolyTimeFn.of_eq (core_nthTupleWord i.val) (fun z => ?_)
      simp [extFn, hlt]
    · refine CorePolyTimeFn.of_eq core_freshTuplePad (fun z => ?_)
      simp [extFn, hlt]
  let f' : Word → Word := fun z => (f (encodeTuple (List.ofFn (fun i => extFn i z)))).take n
  have hf' : CorePolyTimeFn f' := core_comp (core_take n) (core_comp hf hext)
  refine ⟨f', hf', fun xs hdist => ?_⟩
  set z := encodeTuple (List.ofFn xs)
  let xsExt : Fin (n + 1) → Word := fun i => extFn i z
  have hxsExt_lt : ∀ i : Fin n, xsExt i.castSucc = xs i := fun i => by
    simp [xsExt, extFn, i.isLt, z, nthTupleWord_ofFn]
  have hxsExt_last : xsExt (Fin.last n) = freshTuplePad z := by
    simp [xsExt, extFn]
  have hdistExt : PairwiseDistinct xsExt := by
    intro i j hij
    by_cases hi : i.val < n <;> by_cases hj : j.val < n
    · have hi' : xsExt i = xs ⟨i.val, hi⟩ := by
        have hcast : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
        simpa [hcast] using hxsExt_lt ⟨i.val, hi⟩
      have hj' : xsExt j = xs ⟨j.val, hj⟩ := by
        have hcast : (⟨j.val, hj⟩ : Fin n).castSucc = j := Fin.ext rfl
        simpa [hcast] using hxsExt_lt ⟨j.val, hj⟩
      rw [hi', hj'] at hij
      have hfin := hdist hij
      have hval : i.val = j.val := by simpa using congrArg Fin.val hfin
      exact Fin.ext hval
    · exfalso
      have hi' : xsExt i = xs ⟨i.val, hi⟩ := by
        have hcast : (⟨i.val, hi⟩ : Fin n).castSucc = i := Fin.ext rfl
        simpa [hcast] using hxsExt_lt ⟨i.val, hi⟩
      have hj' : xsExt j = freshTuplePad z := by
        have hjeq : j = Fin.last n := Fin.ext (by simp [Fin.last]; have := j.isLt; omega)
        rw [hjeq, hxsExt_last]
      rw [hi', hj'] at hij
      have hmem : freshTuplePad z ∈ List.ofFn xs := by
        rw [← hij, List.mem_ofFn]
        exact ⟨⟨i.val, hi⟩, rfl⟩
      exact freshTuplePad_not_mem (List.ofFn xs) hmem
    · exfalso
      have hi' : xsExt i = freshTuplePad z := by
        have hieq : i = Fin.last n := Fin.ext (by simp [Fin.last]; have := i.isLt; omega)
        rw [hieq, hxsExt_last]
      have hj' : xsExt j = xs ⟨j.val, hj⟩ := by
        have hcast : (⟨j.val, hj⟩ : Fin n).castSucc = j := Fin.ext rfl
        simpa [hcast] using hxsExt_lt ⟨j.val, hj⟩
      rw [hi', hj'] at hij
      have hmem : freshTuplePad z ∈ List.ofFn xs := by
        rw [hij, List.mem_ofFn]
        exact ⟨⟨j.val, hj⟩, rfl⟩
      exact freshTuplePad_not_mem (List.ofFn xs) hmem
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have hspec := hcons xsExt hdistExt
  set out := f (encodeTuple (List.ofFn xsExt))
  have hout_eq : out = out.take n ++ out.drop n := (List.take_append_drop n out).symm
  have hcv : charVec A xsExt = charVec A xs ++ [A (freshTuplePad z)] := by
    apply List.ext_getElem (by simp [charVec])
    intro i hi1 hi2
    have hi1' : i < n + 1 := by simpa [charVec] using hi1
    by_cases hlt : i < n
    · have hlenL : i < (charVec A xs).length := by simp [charVec, hlt]
      rw [List.getElem_append_left hlenL]
      have hcast : (⟨i, hlt⟩ : Fin n).castSucc = ⟨i, hi1'⟩ := Fin.ext rfl
      simp only [charVec, List.getElem_ofFn]
      rw [← hcast, hxsExt_lt]
    · have heq : i = n := by omega
      subst i
      have hlenR : (charVec A xs).length ≤ n := by simp [charVec]
      rw [List.getElem_append_right hlenR]
      have hlast : (⟨n, hi1'⟩ : Fin (n + 1)) = Fin.last n := Fin.ext rfl
      simp only [charVec, List.getElem_ofFn, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
      rw [hlast, hxsExt_last]
  have htake_len : (out.take n).length = n := by
    rw [List.length_take, hspec.1, Nat.min_eq_left (Nat.le_succ n)]
  refine ⟨htake_len, ?_⟩
  have hagree : m + 1 ≤ listHammingAgree out (charVec A xsExt) := hspec.2
  rw [hout_eq, hcv, listHammingAgree_append (by simp [htake_len])] at hagree
  have hdrop_le : listHammingAgree (out.drop n) [A (freshTuplePad z)] ≤ 1 := by
    cases hd : out.drop n with
    | nil => simp [listHammingAgree]
    | cons b bs =>
        cases bs <;> simp [listHammingAgree] <;> split_ifs <;> omega
  change m ≤ listHammingAgree (out.take n) (charVec A xs)
  omega

/-- Complementation invariance of `PF(m, n)`: `InPFreq m n (fun x => !A x) ↔ InPFreq m n A`. -/
theorem inPFreq_compl_iff (m n : Nat) (A : Word → Bool) :
    InPFreq m n (fun x => !A x) ↔ InPFreq m n A := by
  have hdir : ∀ B : Word → Bool, InPFreq m n B → InPFreq m n (fun x => !B x) := by
    rintro B ⟨f, hf, hcons⟩
    refine ⟨fun z => negateWord (f z), core_comp core_negateWord hf, fun xs hdist => ?_⟩
    have hspec := hcons xs hdist
    refine ⟨by simpa [negateWord_length] using hspec.1, ?_⟩
    rw [← negateWord_charVec, listHammingAgree_negateWord]
    exact hspec.2
  refine ⟨fun h => ?_, hdir A⟩
  have h2 := hdir (fun x => !A x) h
  simpa [Bool.not_not] using h2

/-- Complementation invariance of `InPVerbose n k`. -/
theorem inPVerbose_compl_iff (n k : Nat) (A : Word → Bool) :
    InPVerbose n k (fun x => !A x) ↔ InPVerbose n k A := by
  have hdir : ∀ B : Word → Bool, InPVerbose n k B → InPVerbose n k (fun x => !B x) := by
    rintro B ⟨g, hg, hcons⟩
    have hmapNegGen : ∀ m : Nat, ∃ fn : Word → Word, CorePolyTimeFn fn ∧
        ∀ z : Word, (decodeTuple z).length ≤ m →
          decodeTuple (fn z) = (decodeTuple z).map negateWord := by
      intro m
      induction m with
      | zero =>
          refine ⟨fun _ => [], core_const [], fun z hz => ?_⟩
          have hnil : decodeTuple z = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hz)
          rw [hnil, decodeTuple_of_unpair_none rfl]
          rfl
      | succ m ih =>
          rcases ih with ⟨fn, hfn, hfn_spec⟩
          let fn' : Word → Word := fun z =>
            if z = pairWord (fstWord z) (sndWord z) then
              pairWord (negateWord (fstWord z)) (fn (sndWord z))
            else []
          have hfn' : CorePolyTimeFn fn' := by
            have hcond := core_eq core_id (core_pair core_fst core_snd)
            have hbody := core_pair (core_comp core_negateWord core_fst) (core_comp hfn core_snd)
            have hite := core_ite hcond hbody (core_const [])
            refine CorePolyTimeFn.of_eq hite (fun z => ?_)
            dsimp only [fn']
            by_cases h : z = pairWord (fstWord z) (sndWord z)
            · have hbeq : (z == pairWord (fstWord z) (sndWord z)) = true := beq_iff_eq.mpr h
              rw [hbeq]
              split_ifs
              · rfl
              · exact absurd rfl (by assumption)
            · have hbeq : (z == pairWord (fstWord z) (sndWord z)) = false :=
                Bool.eq_false_iff.mpr (fun ht => h (beq_iff_eq.mp ht))
              rw [hbeq]
              split_ifs with h1
              · simp at h1
              · rfl
          refine ⟨fn', hfn', fun z hz => ?_⟩
          cases hu : unpairWord z with
          | none =>
              have hne : z ≠ pairWord (fstWord z) (sndWord z) := by
                intro heq
                rw [heq, unpairWord_pairWord] at hu
                cases hu
              rw [decodeTuple_of_unpair_none hu]
              dsimp only [fn']
              split_ifs with h1
              · exact absurd h1 hne
              · rw [List.map_nil]
                exact decodeTuple_of_unpair_none rfl
          | some p =>
              have hz_eq : z = pairWord p.1 p.2 := unpairWord_sound hu
              have hcond_eq : z = pairWord (fstWord z) (sndWord z) := by
                rw [hz_eq, fstWord_pairWord, sndWord_pairWord]
              rw [decodeTuple_of_unpair_some hu] at hz ⊢
              dsimp only [fn']
              split_ifs
              rw [hz_eq, fstWord_pairWord, sndWord_pairWord]
              rw [decodeTuple_of_unpair_some (unpairWord_pairWord _ _)]
              simp only [List.map_cons, List.cons.injEq, true_and]
              exact hfn_spec p.2 (by simp only [List.length_cons] at hz; omega)
    rcases hmapNegGen k with ⟨fn, hfn, hfn_spec⟩
    refine ⟨fun z => fn (g z), core_comp hfn hg, fun xs hdist => ?_⟩
    have hspec := hcons xs hdist
    rw [hfn_spec _ hspec.1]
    refine ⟨by simpa using hspec.1, ?_⟩
    rw [← negateWord_charVec]
    exact List.mem_map.mpr ⟨charVec B xs, hspec.2, rfl⟩
  refine ⟨fun h => ?_, hdir A⟩
  have h2 := hdir (fun x => !A x) h
  simpa [Bool.not_not] using h2

/-- Complementation invariance of `P`-selectivity (`InPSelective`). -/
theorem inPSelective_compl_iff (A : Word → Bool) :
    InPSelective (fun x => !A x) ↔ InPSelective A := by
  have hdir : ∀ B : Word → Bool, InPSelective B → InPSelective (fun x => !B x) := by
    rintro B ⟨s, hs, hsel⟩
    let s' : Word → Word := fun z =>
      if s z = fstWord z then sndWord z else fstWord z
    have hs' : CorePolyTimeFn s' := by
      have hite := core_ite (core_eq hs core_fst) core_snd core_fst
      refine CorePolyTimeFn.of_eq hite (fun z => ?_)
      by_cases h : s z = fstWord z <;> simp [s', h]
    refine ⟨s', hs', fun x y => ?_⟩
    have hspec := hsel x y
    simp only [s', fstWord_pairWord, sndWord_pairWord]
    split_ifs with heq
    · refine ⟨Or.inr rfl, ?_⟩
      intro hor
      by_contra hnot
      have hBy : B y = true := by cases h : B y <;> simp_all
      have hBx : B x = true := by
        have htrue := hspec.2 (Or.inr hBy)
        rwa [heq] at htrue
      rcases hor with h1 | h2 <;> simp_all
    · refine ⟨Or.inl rfl, ?_⟩
      intro hor
      have heqy : s (pairWord x y) = y := hspec.1.resolve_left heq
      by_contra hnot
      have hBx : B x = true := by cases h : B x <;> simp_all
      have hBy : B y = true := by
        have htrue := hspec.2 (Or.inl hBx)
        rwa [heqy] at htrue
      rcases hor with h1 | h2 <;> simp_all
  refine ⟨fun h => ?_, hdir A⟩
  have h2 := hdir (fun x => !A x) h
  simpa [Bool.not_not] using h2

/-- Downward closure of `PF(m, n)` under injective polynomial-time many-one reductions. -/
theorem inPFreq_of_injectiveManyOneRed {m n : Nat} {A B : Word → Bool}
    (hred : InjectiveManyOneRed A B) (hB : InPFreq m n B) : InPFreq m n A := by
  rcases hred with ⟨r, hr, hinj, hcorr⟩
  rcases hB with ⟨f, hf, hcons⟩
  let mapR : Word → Word := fun z => encodeTuple (List.ofFn (fun i : Fin n => r (nthTupleWord i.val z)))
  have hmapR : CorePolyTimeFn mapR :=
    core_encodeTuple_ofFn (fun i z => r (nthTupleWord i.val z))
      (fun i => core_comp hr (core_nthTupleWord i.val))
  refine ⟨fun z => f (mapR z), core_comp hf hmapR, fun xs hdist => ?_⟩
  let rxs : Fin n → Word := fun i => r (xs i)
  have hdistR : PairwiseDistinct rxs := fun i j hij => hdist (hinj hij)
  have hmap_eq : mapR (encodeTuple (List.ofFn xs)) = encodeTuple (List.ofFn rxs) := by
    simp only [mapR, rxs]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, nthTupleWord_ofFn]
  have hcv : charVec A xs = charVec B rxs := by
    simp only [charVec, rxs]
    congr 1
    funext i
    exact hcorr (xs i)
  change (f (mapR (encodeTuple (List.ofFn xs)))).length = n ∧
    m ≤ listHammingAgree (f (mapR (encodeTuple (List.ofFn xs)))) (charVec A xs)
  rw [hmap_eq, hcv]
  exact hcons rxs hdistR

/-- Downward closure of `InPVerbose n k` under injective polynomial-time many-one reductions. -/
theorem inPVerbose_of_injectiveManyOneRed {n k : Nat} {A B : Word → Bool}
    (hred : InjectiveManyOneRed A B) (hB : InPVerbose n k B) : InPVerbose n k A := by
  rcases hred with ⟨r, hr, hinj, hcorr⟩
  rcases hB with ⟨g, hg, hcons⟩
  let mapR : Word → Word := fun z => encodeTuple (List.ofFn (fun i : Fin n => r (nthTupleWord i.val z)))
  have hmapR : CorePolyTimeFn mapR :=
    core_encodeTuple_ofFn (fun i z => r (nthTupleWord i.val z))
      (fun i => core_comp hr (core_nthTupleWord i.val))
  refine ⟨fun z => g (mapR z), core_comp hg hmapR, fun xs hdist => ?_⟩
  let rxs : Fin n → Word := fun i => r (xs i)
  have hdistR : PairwiseDistinct rxs := fun i j hij => hdist (hinj hij)
  have hmap_eq : mapR (encodeTuple (List.ofFn xs)) = encodeTuple (List.ofFn rxs) := by
    simp only [mapR, rxs]
    congr 1
    apply List.ext_getElem (by simp)
    intro i hi1 hi2
    simp only [List.getElem_ofFn, nthTupleWord_ofFn]
  have hcv : charVec A xs = charVec B rxs := by
    simp only [charVec, rxs]
    congr 1
    funext i
    exact hcorr (xs i)
  change (decodeTuple (g (mapR (encodeTuple (List.ofFn xs))))).length ≤ k ∧
    charVec A xs ∈ decodeTuple (g (mapR (encodeTuple (List.ofFn xs))))
  rw [hmap_eq, hcv]
  exact hcons rxs hdistR

/-- Why pairwise distinctness is essential in the definition of `PF(m, n)`: if duplicate inputs
`(x, x, …, x)` were permitted and `2 * m > n`, then majority vote on `f(x, …, x)` would collapse
every such language directly into `InP`. -/
theorem inPFreqWithDuplicates_majority_implies_inP {m n : Nat} (hmaj : n < 2 * m)
    {A : Word → Bool} (h : InPFreqWithDuplicates m n A) : InP A := by
  rcases h with ⟨f, hf, hcons⟩
  rw [inP_iff_corePolyTimeFn]
  let dupN : Word → Word := fun x => encodeTuple (List.ofFn (fun _ : Fin n => x))
  have hdupN : CorePolyTimeFn dupN :=
    core_encodeTuple_ofFn (fun _ : Fin n => id) (fun _ => core_id)
  let majBit : Word → Word := fun v => [decide (m ≤ v.count true)]
  have hmajBit : CorePolyTimeFn (fun c => majBit (padToLen n c)) :=
    core_finiteTable n majBit
  have hcomp : CorePolyTimeFn (fun x => majBit (padToLen n (f (dupN x)))) :=
    core_comp (g := fun c => majBit (padToLen n c)) (f := fun x => f (dupN x))
      hmajBit (core_comp hf hdupN)
  refine CorePolyTimeFn.of_eq hcomp (fun x => ?_)
  have hspec := hcons (fun _ : Fin n => x)
  set out := f (dupN x)
  rw [padToLen_of_length hspec.1]
  have hcount_true : ∀ (u : Word) (b : Bool),
      listHammingAgree u (List.replicate u.length b) = u.count b := by
    intro u b
    induction u with
    | nil => simp [listHammingAgree]
    | cons a us ih =>
        simp only [List.length_cons, List.replicate_succ, listHammingAgree, List.count_cons,
          beq_iff_eq, ih]
        by_cases hab : a = b
        · simp [hab]; omega
        · simp [hab]
  have hcv : charVec A (fun _ : Fin n => x) = List.replicate out.length (A x) := by
    rw [hspec.1]
    simp [charVec, List.ofFn_const]
  have hagree := hspec.2
  rw [hcv, hcount_true] at hagree
  have htot : out.count true + out.count false = out.length := by
    clear hagree hspec hcv hcount_true
    induction out with
    | nil => simp
    | cons a us ih =>
        cases a
        · simp; omega
        · simp; omega
  simp only [majBit]
  cases hAx : A x with
  | true =>
      rw [hAx] at hagree
      simp [hagree]
  | false =>
      rw [hAx] at hagree
      have hlt : out.count true < m := by omega
      simp [Nat.not_le_of_lt hlt]

end PNP.BKS95FrequencyAndVerboseCore

