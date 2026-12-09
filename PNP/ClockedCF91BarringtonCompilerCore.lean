/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ClockedCF91BF99AndKV87SpaceRepair
import PNP.ClockedCF91BottleneckToPSpaceCore
import PNP.CF91QBFBase4TreeCompilerCore
import PNP.CF91SolvableObstructionsAndSharpnessTheorem

/-!
# Clocked Cai–Furst (1991) Generic `CorePolyTimeFn` Base-`4` Barrington Compiler Core

This module completes the clean-room clocked soundness repair of Jin-Yi Cai and Merrick Furst,
*"PSPACE Survives Constant-Width Bottlenecks"*, *Internat. J. Found. Comput. Sci.*
**2**(1):67-76 (1991), `doi:10.1142/s0129054191000054`, proving Direction 2
(`InClockedPSPACE ⊆ InClockedUniformPermBottleneck 5`) over genuine `Type 0`, `Countable`,
non-collapsed clocked machines backed by physical `BinaryMachine.Program` pass transducers, and
assembling the full constant-width equivalence, `TQBF` membership, and `S₄` sharpness bridge.

## Main Results

1. **Generic `CorePolyTimeFn` Base-4 Barrington Compiler (`inClockedUniformPermBottleneck5_of_coreTree`):**
   Compiles any implicit polynomial-depth `AND`/`OR`/`NOT`/leaf tree whose local node-step is
   computable in `CorePolyTimeFn` into a physical `ClockedUniformBottleneckMachine 5` whose every
   pass is a bijection (`Equiv.Perm (Fin 5)`) and whose sequential pass composition evaluates the
   tree root via `CF91QBFBase4TreeCompilerCore.prodRev_barrEvalStep`.
2. **Direction 2 (`clocked_cf91_pspace_subset_width5_perm_bottleneck`):**
   Encodes any canonical deterministic polynomial-space `CKS.TapeATM` (`CanonicalDetSpaceTM`) via
   fixed-width one-hot configurations (`DetCfg`), proves exact halting within `2 ^ B(n)` steps by
   finite pigeonhole, compiles its Savitch midpoint-splitting tree in `CorePolyTimeFn`, and derives
   `InClockedPSPACE L → InClockedUniformPermBottleneck 5 L`.
3. **Full Constant-Width Equivalence, `TQBF`, and `S₄` Sharpness:**
   - `clocked_cf91_pspace_eq_three_bit_bottleneck`: `InClockedPSPACE L ↔ InClockedUniformBottleneck 5 L`.
   - `clocked_cf91_pspace_eq_width5_perm_bottleneck`: `InClockedPSPACE L ↔ InClockedUniformPermBottleneck 5 L`.
   - `clocked_cf91_pspace_eq_widthW_bottleneck` and `clocked_cf91_pspace_eq_widthW_perm_bottleneck`
     for every constant width `W ≥ 5`.
   - `clocked_cf91_tqbf_in_width5_perm_bottleneck` and `clocked_cf91_tqbf_in_pspace`.
   - `clocked_cf91_three_bit_width5_sharpness`: re-anchors the `S₃`/`S₄` solvability versus `A₅`
     universality threshold directly onto the non-collapsed clocked classes.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ClockedCF91BarringtonCompilerCore

open scoped BigOperators
open PNP.HeytingRefutationLattice (Word pairWord unpairWord fstWord sndWord pairWord_length
  fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge
  (BMPolyTimeFn BMTransducerWitness evalTransducer CorePolyTimeFn CorePolyWitness
    corePolyTimeFn_iff_bmPolyTimeFn core_id core_const core_consBit core_headBit core_tailW
    core_isNil core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
    core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
    core_loopBits_bounded core_unaryLenMul core_polyBudget)
open PNP.CKSAlternatingTMCore
open PNP.CF91A5CommutatorAndSafeStorageCore
open PNP.CF91QBFBase4TreeCompilerCore
open PNP.CF91SolvableObstructionsAndSharpnessTheorem
open PNP.ClockedFL93LogSpaceArithCore (encBitsBE encBitsBE_length)
open PNP.ClockedCF91BF99AndKV87SpaceRepair
open PNP.ClockedCF91BottleneckToPSpaceCore

/-! ## Section 1: `CorePolyTimeFn` Bit-List and `S₅` Group Primitives -/

section CorePrimitives

/-- Length of `fstWord u` is at most `u.length`. -/
theorem fstWord_length_le (u : Word) : (fstWord u).length ≤ u.length := by
  unfold fstWord unpairWord
  cases hp : PNP.SATCertificate.parseUnary u with
  | none => simp
  | some p =>
    rcases p with ⟨k, rest⟩
    have hu := congrArg List.length (PNP.SATCertificate.parseUnary_sound hp)
    simp only [List.length_append, PNP.SATCertificate.unary_length] at hu
    by_cases hle : k ≤ rest.length
    · simp only [hle, ↓reduceIte, Option.getD_some, List.length_take]; omega
    · simp only [hle, ↓reduceIte, Option.getD_none, List.length_nil]; omega

/-- Length of `sndWord u` is at most `u.length`. -/
theorem sndWord_length_le (u : Word) : (sndWord u).length ≤ u.length := by
  unfold sndWord unpairWord
  cases hp : PNP.SATCertificate.parseUnary u with
  | none => simp
  | some p =>
    rcases p with ⟨k, rest⟩
    have hu := congrArg List.length (PNP.SATCertificate.parseUnary_sound hp)
    simp only [List.length_append, PNP.SATCertificate.unary_length] at hu
    by_cases hle : k ≤ rest.length
    · simp only [hle, ↓reduceIte, Option.getD_some, List.length_drop]; omega
    · simp only [hle, ↓reduceIte, Option.getD_none, List.length_nil]; omega

/-- Safe head bit `(f u).headD false` in `CorePolyTimeFn`. -/
theorem core_headD_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => [(f u).headD false]) :=
  (core_ite (core_isNil_of hf) (core_const [false]) (core_comp core_headBit hf)).of_eq fun u => by
    cases f u with
    | nil => rfl
    | cons _ _ => rfl

/-- Boolean negation of a 1-bit `CorePolyTimeFn` predicate. -/
theorem core_notB_of {p : Word → Bool} (hp : CorePolyTimeFn (fun u => [p u])) :
    CorePolyTimeFn (fun u => [!p u]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun u => by cases p u <;> rfl

/-- Boolean conjunction of two 1-bit `CorePolyTimeFn` predicates. -/
theorem core_andB_of {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u && q u]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun u => by cases p u <;> cases q u <;> rfl

/-- Boolean disjunction of two 1-bit `CorePolyTimeFn` predicates. -/
theorem core_orB_of {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u || q u]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun u => by cases p u <;> cases q u <;> rfl

/-- Boolean equality of two 1-bit `CorePolyTimeFn` predicates. -/
theorem core_beqB_of {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun u => [p u])) (hq : CorePolyTimeFn (fun u => [q u])) :
    CorePolyTimeFn (fun u => [p u == q u]) :=
  (core_iteBool hp hq (core_notB_of hq)).of_eq fun u => by cases p u <;> cases q u <;> rfl

/-- Bitstring reversal in `CorePolyTimeFn`. -/
theorem core_reverse : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_iteBool (core_headD_of hrem) (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq
      fun p => by
        dsimp only [step]
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩) (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc; refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step, fstWord_pairWord], hl⟩
      | cons b rs =>
        exact ⟨rs, b :: out, by simp [step, fstWord_pairWord, sndWord_pairWord],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs; induction xs with
    | nil =>
      intro rem out u h; cases rem with
      | nil => rfl | cons _ _ => simp at h
    | cons _ xs ih =>
      intro rem out u h; cases rem with
      | nil => simp at h
      | cons b rs =>
        simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        rw [ih rs (b :: out) u (Nat.succ.inj h)]
        simp [List.reverse_cons, List.append_assoc]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

/-- Composed bitstring reversal in `CorePolyTimeFn`. -/
theorem core_reverse_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => (f u).reverse) :=
  core_comp core_reverse hf

/-- Unary `true`-length word `1^{|f u|}` in `CorePolyTimeFn`. -/
theorem core_repTrue_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length true) :=
  (core_unaryLenMul hf (core_const [true])).of_eq fun u => by simp

/-- Unary `false`-length word `0^{|f u|}` in `CorePolyTimeFn`. -/
theorem core_repFalse_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => List.replicate (f u).length false) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc))
        (core_consBit_of (core_snd_of hacc) false))).of_eq fun p => by
      dsimp only [step]; cases fstWord (fstWord (sndWord p)) <;> rfl
  rcases hf with ⟨wf⟩
  have hloop := core_loopBits_bounded ⟨wf⟩ (core_pair ⟨wf⟩ (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (f u).length)
    (3 * wf.coeff + 2) wf.deg (fun u => ⟨f u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      have hfl := wf.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wf.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step, fstWord_pairWord], hl⟩
      | cons _ rs =>
        exact ⟨rs, false :: out, by simp [step, fstWord_pairWord, sndWord_pairWord],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord [] (List.replicate rem.length false ++ out) := by
    intro xs; induction xs with
    | nil =>
      intro rem out u h; cases rem with
      | nil => rfl | cons _ _ => simp at h
    | cons _ xs ih =>
      intro rem out u h; cases rem with
      | nil => simp at h
      | cons _ rs =>
        simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        rw [ih rs (false :: out) u (Nat.succ.inj h)]
        simp [List.replicate_succ', List.append_assoc]
  exact (core_snd_of hloop).of_eq fun u => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold (f u) (f u) [] u rfl)

/-- Constant-offset `List.drop` in `CorePolyTimeFn`. -/
theorem core_drop_const {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∀ k : ℕ, CorePolyTimeFn (fun u => (f u).drop k)
  | 0 => hf
  | k + 1 =>
    (core_tailW_of (core_drop_const hf k)).of_eq fun u => by
      rw [List.tail_drop]

/-- Constant-offset `List.take` in `CorePolyTimeFn`. -/
theorem core_take_const {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∀ k : ℕ, CorePolyTimeFn (fun u => (f u).take k)
  | 0 => core_const []
  | k + 1 =>
    (core_ite (core_isNil_of hf) (core_const [])
      (core_iteBool (core_headD_of hf)
        (core_consBit_of (core_take_const (core_tailW_of hf) k) true)
        (core_consBit_of (core_take_const (core_tailW_of hf) k) false))).of_eq fun u => by
      cases f u with
      | nil => rfl
      | cons b bs => cases b <;> rfl

/-- Unary-length `List.drop` in `CorePolyTimeFn`. -/
theorem core_drop_unary {xsFn kFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => (xsFn u).drop (kFn u).length) := by
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  rcases hxs with ⟨wxs⟩
  have hloop := core_loopBits_bounded hk ⟨wxs⟩ hstep
    (fun u acc => acc.length ≤ (xsFn u).length) wxs.coeff wxs.deg (fun _ => le_rfl)
    (fun u _ acc hle => ⟨le_trans hle (wxs.len_le u), by simp [step]; omega⟩)
  have hfold : ∀ (ys xs u : Word), ys.foldl (fun a b => step b a u) xs = xs.drop ys.length := by
    intro ys; induction ys with
    | nil => intro xs _; simp
    | cons _ ys ih =>
      intro xs u
      simp only [List.foldl_cons]
      rw [ih xs.tail u, List.length_cons, List.drop_tail]
  exact hloop.of_eq fun u => hfold (kFn u) (xsFn u) u

/-- Unary-length `List.take` in `CorePolyTimeFn`. -/
theorem core_take_unary {xsFn kFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hk : CorePolyTimeFn kFn) :
    CorePolyTimeFn (fun u => (xsFn u).take (kFn u).length) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_iteBool (core_headD_of hrem) (core_consBit_of hout true) (core_consBit_of hout false)))).of_eq
      fun p => by
        dsimp only [step]
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  rcases hxs with ⟨wxs⟩
  have hloop := core_loopBits_bounded hk (core_pair ⟨wxs⟩ (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (xsFn u).length)
    (3 * wxs.coeff + 2) wxs.deg (fun u => ⟨xsFn u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      have hxl := wxs.len_le u
      have h1 : 1 ≤ (u.length + 1) ^ wxs.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [step, fstWord_pairWord], hl⟩
      | cons b rs =>
        exact ⟨rs, b :: out, by simp [step, fstWord_pairWord, sndWord_pairWord],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (ys rem out u : Word),
      ys.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord (rem.drop ys.length) ((rem.take ys.length).reverse ++ out) := by
    intro ys; induction ys with
    | nil => intro rem out _; simp
    | cons _ ys ih =>
      intro rem out u; cases rem with
      | nil =>
        have hnil : ∀ zs : Word, zs.foldl (fun a b => step b a u) (pairWord [] out) = pairWord [] out := by
          intro zs; induction zs with
          | nil => rfl
          | cons _ zs ihz =>
            simp only [List.foldl_cons, step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
            exact ihz
        simpa [List.foldl_cons, step, fstWord_pairWord] using hnil ys
      | cons b rs =>
        simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        rw [ih rs (b :: out) u]
        simp [List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc]
  exact (core_reverse_of (core_snd_of hloop)).of_eq fun u => by
    simpa [sndWord_pairWord] using congrArg (fun w => (sndWord w).reverse) (hfold (kFn u) (xsFn u) [] u)

/-- Unary-indexed `List.getD` in `CorePolyTimeFn`. -/
theorem core_getD_unary {xsFn iFn : Word → Word}
    (hxs : CorePolyTimeFn xsFn) (hi : CorePolyTimeFn iFn) :
    CorePolyTimeFn (fun u => [(xsFn u).getD (iFn u).length false]) :=
  (core_headD_of (core_drop_unary hxs hi)).of_eq fun u => by
    congr 1
    generalize xsFn u = xs
    induction (iFn u).length generalizing xs with
    | zero => cases xs <;> rfl
    | succ k ih =>
      cases xs with
      | nil => simp
      | cons b bs => simp [List.drop_succ_cons, ih]

/-- Unary length comparison `|f u| ≤ |g u|` in `CorePolyTimeFn`. -/
theorem core_unaryLe_of {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length ≤ (g u).length)]) :=
  (core_isNil_of (core_drop_unary hf hg)).of_eq fun u => by
    congr 1
    by_cases h : (f u).length ≤ (g u).length
    · rw [List.drop_eq_nil_of_le h]; simp [h]
    · have hne : (f u).drop (g u).length ≠ [] := by
        intro heq
        have := congrArg List.length heq
        simp at this; omega
      cases hd : (f u).drop (g u).length with
      | nil => exact absurd hd hne
      | cons _ _ => simp [h]

/-- Strict unary length comparison `|f u| < |g u|` in `CorePolyTimeFn`. -/
theorem core_unaryLt_of {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide ((f u).length < (g u).length)]) :=
  (core_unaryLe_of (core_consBit_of hf true) hg).of_eq fun u => by
    simp [Nat.succ_le_iff]

/-- Finite constant-table lookup in `CorePolyTimeFn`. -/
theorem core_lookup_list {f defFn : Word → Word}
    (hf : CorePolyTimeFn f) (hdef : CorePolyTimeFn defFn) :
    ∀ tbl : List (Word × Word),
      CorePolyTimeFn (fun u =>
        match tbl.find? (fun p => p.1 == f u) with
        | some p => p.2
        | none => defFn u)
  | [] => hdef
  | (k, v) :: rest =>
    (core_iteBool (core_eq (core_const k) hf) (core_const v)
      (core_lookup_list hf hdef rest)).of_eq fun u => by
      simp only [List.find?_cons]
      cases h : (k == f u) <;> rfl

/-! ### Fixed-Size `S₅` Operations on `15`-Bit `encodePerm5` -/

private def perm5Block (k : ℕ) (w : Word) : Word :=
  (w.drop (3 * k)).take 3

private theorem perm5Block_zero_append (a b : Word) (ha : a.length = 3) :
    perm5Block 0 (a ++ b) = a := by
  simp [perm5Block, List.take_left' ha]

private theorem perm5Block_succ_append (a b : Word) (ha : a.length = 3) (k : ℕ) :
    perm5Block (k + 1) (a ++ b) = perm5Block k b := by
  unfold perm5Block
  rw [show 3 * (k + 1) = 3 + 3 * k by omega, ← List.drop_drop, List.drop_left' ha]

private theorem perm5Block_encodePerm5 (σ : Equiv.Perm (Fin 5)) (k : Fin 5) :
    perm5Block k.val (encodePerm5 σ) = natToBits 3 (σ k).val := by
  unfold encodePerm5
  fin_cases k
  · exact perm5Block_zero_append _ _ (natToBits_length 3 _)
  · rw [perm5Block_succ_append _ _ (natToBits_length 3 _)]
    exact perm5Block_zero_append _ _ (natToBits_length 3 _)
  · rw [perm5Block_succ_append _ _ (natToBits_length 3 _),
        perm5Block_succ_append _ _ (natToBits_length 3 _)]
    exact perm5Block_zero_append _ _ (natToBits_length 3 _)
  · rw [perm5Block_succ_append _ _ (natToBits_length 3 _),
        perm5Block_succ_append _ _ (natToBits_length 3 _),
        perm5Block_succ_append _ _ (natToBits_length 3 _)]
    exact perm5Block_zero_append _ _ (natToBits_length 3 _)
  · rw [perm5Block_succ_append _ _ (natToBits_length 3 _),
        perm5Block_succ_append _ _ (natToBits_length 3 _),
        perm5Block_succ_append _ _ (natToBits_length 3 _),
        perm5Block_succ_append _ _ (natToBits_length 3 _)]
    simp [perm5Block, natToBits_length]

private theorem core_perm5Block {f : Word → Word} (hf : CorePolyTimeFn f) (k : ℕ) :
    CorePolyTimeFn (fun u => perm5Block k (f u)) :=
  core_take_const (core_drop_const hf (3 * k)) 3

private def applyPerm5BitsW (σW idx3 : Word) : Word :=
  if idx3 == natToBits 3 0 then perm5Block 0 σW
  else if idx3 == natToBits 3 1 then perm5Block 1 σW
  else if idx3 == natToBits 3 2 then perm5Block 2 σW
  else if idx3 == natToBits 3 3 then perm5Block 3 σW
  else perm5Block 4 σW

private theorem applyPerm5BitsW_eq (σ : Equiv.Perm (Fin 5)) (i : Fin 5) :
    applyPerm5BitsW (encodePerm5 σ) (natToBits 3 i.val) = natToBits 3 (σ i).val := by
  fin_cases i
  · simpa [applyPerm5BitsW, natToBits] using perm5Block_encodePerm5 σ 0
  · simpa [applyPerm5BitsW, natToBits] using perm5Block_encodePerm5 σ 1
  · simpa [applyPerm5BitsW, natToBits] using perm5Block_encodePerm5 σ 2
  · simpa [applyPerm5BitsW, natToBits] using perm5Block_encodePerm5 σ 3
  · simpa [applyPerm5BitsW, natToBits] using perm5Block_encodePerm5 σ 4

private theorem applyPerm5BitsW_length (σW idx3 : Word) (hσ : σW.length = 15) :
    (applyPerm5BitsW σW idx3).length = 3 := by
  unfold applyPerm5BitsW perm5Block
  split_ifs <;> simp [hσ]

private theorem core_applyPerm5BitsW {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => applyPerm5BitsW (f u) (g u)) :=
  core_iteBool (core_eq hg (core_const (natToBits 3 0))) (core_perm5Block hf 0)
    (core_iteBool (core_eq hg (core_const (natToBits 3 1))) (core_perm5Block hf 1)
      (core_iteBool (core_eq hg (core_const (natToBits 3 2))) (core_perm5Block hf 2)
        (core_iteBool (core_eq hg (core_const (natToBits 3 3))) (core_perm5Block hf 3)
          (core_perm5Block hf 4))))

private def mulPerm5W (σW τW : Word) : Word :=
  applyPerm5BitsW σW (perm5Block 0 τW) ++
    (applyPerm5BitsW σW (perm5Block 1 τW) ++
      (applyPerm5BitsW σW (perm5Block 2 τW) ++
        (applyPerm5BitsW σW (perm5Block 3 τW) ++
          applyPerm5BitsW σW (perm5Block 4 τW))))

private theorem mulPerm5W_eq (σ τ : Equiv.Perm (Fin 5)) :
    mulPerm5W (encodePerm5 σ) (encodePerm5 τ) = encodePerm5 (σ * τ) := by
  have h0 := perm5Block_encodePerm5 τ 0
  have h1 := perm5Block_encodePerm5 τ 1
  have h2 := perm5Block_encodePerm5 τ 2
  have h3 := perm5Block_encodePerm5 τ 3
  have h4 := perm5Block_encodePerm5 τ 4
  dsimp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  change perm5Block 3 (encodePerm5 τ) = natToBits 3 (τ 3).val at h3
  change perm5Block 4 (encodePerm5 τ) = natToBits 3 (τ 4).val at h4
  unfold mulPerm5W
  rw [h0, h1, h2, h3, h4, applyPerm5BitsW_eq, applyPerm5BitsW_eq, applyPerm5BitsW_eq,
    applyPerm5BitsW_eq, applyPerm5BitsW_eq]
  rfl

private theorem mulPerm5W_length (σW τW : Word) (hσ : σW.length = 15) :
    (mulPerm5W σW τW).length = 15 := by
  simp [mulPerm5W, applyPerm5BitsW_length _ _ hσ]

private theorem core_mulPerm5W {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => mulPerm5W (f u) (g u)) :=
  core_append (core_applyPerm5BitsW hf (core_perm5Block hg 0))
    (core_append (core_applyPerm5BitsW hf (core_perm5Block hg 1))
      (core_append (core_applyPerm5BitsW hf (core_perm5Block hg 2))
        (core_append (core_applyPerm5BitsW hf (core_perm5Block hg 3))
          (core_applyPerm5BitsW hf (core_perm5Block hg 4)))))

private def invPerm5SlotW (σW : Word) (y : Fin 5) : Word :=
  if perm5Block 0 σW == natToBits 3 y.val then natToBits 3 0
  else if perm5Block 1 σW == natToBits 3 y.val then natToBits 3 1
  else if perm5Block 2 σW == natToBits 3 y.val then natToBits 3 2
  else if perm5Block 3 σW == natToBits 3 y.val then natToBits 3 3
  else natToBits 3 4

private theorem invPerm5SlotW_eq (σ : Equiv.Perm (Fin 5)) (y : Fin 5) :
    invPerm5SlotW (encodePerm5 σ) y = natToBits 3 (σ⁻¹ y).val := by
  have hinv := fin5LookupInv_perm σ y
  rw [← hinv]
  have hiff : ∀ k : Fin 5, (natToBits 3 (σ k).val == natToBits 3 y.val) = decide (σ k = y) := by
    intro k
    by_cases h : σ k = y
    · simp [h]
    · have hne : natToBits 3 (σ k).val ≠ natToBits 3 y.val := by
        intro heq
        have hb := congrArg bitsToNat heq
        rw [bitsToNat_natToBits_of_lt (by have := (σ k).isLt; omega),
            bitsToNat_natToBits_of_lt (by have := y.isLt; omega)] at hb
        exact h (Fin.ext hb)
      simp [beq_false_of_ne hne, h]
  unfold invPerm5SlotW fin5LookupInv
  have h0 := perm5Block_encodePerm5 σ 0
  have h1 := perm5Block_encodePerm5 σ 1
  have h2 := perm5Block_encodePerm5 σ 2
  have h3 := perm5Block_encodePerm5 σ 3
  change perm5Block 0 (encodePerm5 σ) = _ at h0
  change perm5Block 1 (encodePerm5 σ) = _ at h1
  change perm5Block 2 (encodePerm5 σ) = _ at h2
  change perm5Block 3 (encodePerm5 σ) = _ at h3
  rw [h0, h1, h2, h3]
  simp only [hiff]
  by_cases c0 : σ 0 = y
  · simp [c0]
  · by_cases c1 : σ 1 = y
    · simp [c0, c1]
    · by_cases c2 : σ 2 = y
      · simp [c0, c1, c2]
      · by_cases c3 : σ 3 = y
        · simp [c0, c1, c2, c3]
        · simp [c0, c1, c2, c3]

private theorem invPerm5SlotW_length (σW : Word) (y : Fin 5) :
    (invPerm5SlotW σW y).length = 3 := by
  unfold invPerm5SlotW
  split_ifs <;> rfl

private theorem core_invPerm5SlotW {f : Word → Word} (hf : CorePolyTimeFn f) (y : Fin 5) :
    CorePolyTimeFn (fun u => invPerm5SlotW (f u) y) :=
  core_iteBool (core_eq (core_perm5Block hf 0) (core_const (natToBits 3 y.val)))
    (core_const (natToBits 3 0))
    (core_iteBool (core_eq (core_perm5Block hf 1) (core_const (natToBits 3 y.val)))
      (core_const (natToBits 3 1))
      (core_iteBool (core_eq (core_perm5Block hf 2) (core_const (natToBits 3 y.val)))
        (core_const (natToBits 3 2))
        (core_iteBool (core_eq (core_perm5Block hf 3) (core_const (natToBits 3 y.val)))
          (core_const (natToBits 3 3))
          (core_const (natToBits 3 4)))))

private def invPerm5W (σW : Word) : Word :=
  invPerm5SlotW σW 0 ++
    (invPerm5SlotW σW 1 ++
      (invPerm5SlotW σW 2 ++ (invPerm5SlotW σW 3 ++ invPerm5SlotW σW 4)))

private theorem invPerm5W_eq (σ : Equiv.Perm (Fin 5)) :
    invPerm5W (encodePerm5 σ) = encodePerm5 σ⁻¹ := by
  unfold invPerm5W
  rw [invPerm5SlotW_eq, invPerm5SlotW_eq, invPerm5SlotW_eq, invPerm5SlotW_eq, invPerm5SlotW_eq]
  rfl

private theorem invPerm5W_length (σW : Word) : (invPerm5W σW).length = 15 := by
  simp [invPerm5W, invPerm5SlotW_length]

private theorem core_invPerm5W {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => invPerm5W (f u)) :=
  core_append (core_invPerm5SlotW hf 0)
    (core_append (core_invPerm5SlotW hf 1)
      (core_append (core_invPerm5SlotW hf 2)
        (core_append (core_invPerm5SlotW hf 3) (core_invPerm5SlotW hf 4))))

private noncomputable def fiveCyclesList : List (Equiv.Perm (Fin 5)) :=
  (Finset.univ.filter IsFiveCycle).toList

private theorem mem_fiveCyclesList {c : Equiv.Perm (Fin 5)} :
    c ∈ fiveCyclesList ↔ IsFiveCycle c := by
  simp [fiveCyclesList]

private noncomputable def commLeftTable : List (Word × Word) :=
  fiveCyclesList.map fun c => (encodePerm5 c, encodePerm5 (fiveCycleCommLeft c))

private noncomputable def commRightTable : List (Word × Word) :=
  fiveCyclesList.map fun c => (encodePerm5 c, encodePerm5 (fiveCycleCommRight c))

private noncomputable def commLeftPerm5W (cW : Word) : Word :=
  match commLeftTable.find? (fun p => p.1 == cW) with
  | some p => p.2
  | none => encodePerm5 1

private noncomputable def commRightPerm5W (cW : Word) : Word :=
  match commRightTable.find? (fun p => p.1 == cW) with
  | some p => p.2
  | none => encodePerm5 1

private theorem commLeftPerm5W_eq {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    commLeftPerm5W (encodePerm5 c) = encodePerm5 (fiveCycleCommLeft c) := by
  unfold commLeftPerm5W
  cases hf : commLeftTable.find? (fun p => p.1 == encodePerm5 c) with
  | none =>
    have hmem : (encodePerm5 c, encodePerm5 (fiveCycleCommLeft c)) ∈ commLeftTable :=
      List.mem_map.mpr ⟨c, mem_fiveCyclesList.mpr hc, rfl⟩
    have hfalse := List.find?_eq_none.mp hf _ hmem
    simp at hfalse
  | some p =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    rcases List.mem_map.mp hmem with ⟨c', _, rfl⟩
    have heq : encodePerm5 c' = encodePerm5 c := beq_iff_eq.mp hpred
    have hc' : c' = c := Option.some.inj (by simpa [decodePerm5_encodePerm5] using congrArg decodePerm5 heq)
    subst hc'; rfl

private theorem commRightPerm5W_eq {c : Equiv.Perm (Fin 5)} (hc : IsFiveCycle c) :
    commRightPerm5W (encodePerm5 c) = encodePerm5 (fiveCycleCommRight c) := by
  unfold commRightPerm5W
  cases hf : commRightTable.find? (fun p => p.1 == encodePerm5 c) with
  | none =>
    have hmem : (encodePerm5 c, encodePerm5 (fiveCycleCommRight c)) ∈ commRightTable :=
      List.mem_map.mpr ⟨c, mem_fiveCyclesList.mpr hc, rfl⟩
    have hfalse := List.find?_eq_none.mp hf _ hmem
    simp at hfalse
  | some p =>
    have hmem := List.mem_of_find?_eq_some hf
    have hpred := List.find?_some hf
    rcases List.mem_map.mp hmem with ⟨c', _, rfl⟩
    have heq : encodePerm5 c' = encodePerm5 c := beq_iff_eq.mp hpred
    have hc' : c' = c := Option.some.inj (by simpa [decodePerm5_encodePerm5] using congrArg decodePerm5 heq)
    subst hc'; rfl

private theorem commLeftPerm5W_length (cW : Word) : (commLeftPerm5W cW).length = 15 := by
  unfold commLeftPerm5W
  cases hf : commLeftTable.find? (fun p => p.1 == cW) with
  | none => simp
  | some p =>
    rcases List.mem_map.mp (List.mem_of_find?_eq_some hf) with ⟨c', _, rfl⟩
    simp

private theorem commRightPerm5W_length (cW : Word) : (commRightPerm5W cW).length = 15 := by
  unfold commRightPerm5W
  cases hf : commRightTable.find? (fun p => p.1 == cW) with
  | none => simp
  | some p =>
    rcases List.mem_map.mp (List.mem_of_find?_eq_some hf) with ⟨c', _, rfl⟩
    simp

private theorem core_commLeftPerm5W {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => commLeftPerm5W (f u)) :=
  core_lookup_list hf (core_const (encodePerm5 1)) commLeftTable

private theorem core_commRightPerm5W {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => commRightPerm5W (f u)) :=
  core_lookup_list hf (core_const (encodePerm5 1)) commRightTable

private def bits3ToUnary5W (b3 : Word) : Word :=
  if b3 == natToBits 3 0 then encFinUnary (0 : Fin 5)
  else if b3 == natToBits 3 1 then encFinUnary (1 : Fin 5)
  else if b3 == natToBits 3 2 then encFinUnary (2 : Fin 5)
  else if b3 == natToBits 3 3 then encFinUnary (3 : Fin 5)
  else encFinUnary (4 : Fin 5)

private theorem bits3ToUnary5W_eq (q : Fin 5) :
    bits3ToUnary5W (natToBits 3 q.val) = encFinUnary q := by
  fin_cases q <;> decide

private theorem core_bits3ToUnary5W {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun u => bits3ToUnary5W (f u)) :=
  core_iteBool (core_eq hf (core_const (natToBits 3 0))) (core_const (encFinUnary (0 : Fin 5)))
    (core_iteBool (core_eq hf (core_const (natToBits 3 1))) (core_const (encFinUnary (1 : Fin 5)))
      (core_iteBool (core_eq hf (core_const (natToBits 3 2))) (core_const (encFinUnary (2 : Fin 5)))
        (core_iteBool (core_eq hf (core_const (natToBits 3 3))) (core_const (encFinUnary (3 : Fin 5)))
          (core_const (encFinUnary (4 : Fin 5))))))

private def applyPerm5UnaryW (σW qW : Word) : Word :=
  let b3 :=
    if qW == encFinUnary (0 : Fin 5) then perm5Block 0 σW
    else if qW == encFinUnary (1 : Fin 5) then perm5Block 1 σW
    else if qW == encFinUnary (2 : Fin 5) then perm5Block 2 σW
    else if qW == encFinUnary (3 : Fin 5) then perm5Block 3 σW
    else perm5Block 4 σW
  bits3ToUnary5W b3

private theorem applyPerm5UnaryW_eq (σ : Equiv.Perm (Fin 5)) (q : Fin 5) :
    applyPerm5UnaryW (encodePerm5 σ) (encFinUnary q) = encFinUnary (σ q) := by
  fin_cases q
  · have h := perm5Block_encodePerm5 σ 0; change perm5Block 0 (encodePerm5 σ) = _ at h
    simp only [applyPerm5UnaryW, encFinUnary, beq_self_eq_true, ↓reduceIte, h]; exact bits3ToUnary5W_eq _
  · have h := perm5Block_encodePerm5 σ 1; change perm5Block 1 (encodePerm5 σ) = _ at h
    simp only [applyPerm5UnaryW, encFinUnary, beq_self_eq_true, ↓reduceIte, h,
      show (List.replicate 1 true == List.replicate 0 true) = false from rfl, Bool.false_eq_true]
    exact bits3ToUnary5W_eq _
  · have h := perm5Block_encodePerm5 σ 2; change perm5Block 2 (encodePerm5 σ) = _ at h
    simp only [applyPerm5UnaryW, encFinUnary, beq_self_eq_true, ↓reduceIte, h,
      show (List.replicate 2 true == List.replicate 0 true) = false from rfl,
      show (List.replicate 2 true == List.replicate 1 true) = false from rfl, Bool.false_eq_true]
    exact bits3ToUnary5W_eq _
  · have h := perm5Block_encodePerm5 σ 3; change perm5Block 3 (encodePerm5 σ) = _ at h
    simp only [applyPerm5UnaryW, encFinUnary, beq_self_eq_true, ↓reduceIte, h,
      show (List.replicate 3 true == List.replicate 0 true) = false from rfl,
      show (List.replicate 3 true == List.replicate 1 true) = false from rfl,
      show (List.replicate 3 true == List.replicate 2 true) = false from rfl, Bool.false_eq_true]
    exact bits3ToUnary5W_eq _
  · have h := perm5Block_encodePerm5 σ 4; change perm5Block 4 (encodePerm5 σ) = _ at h
    simp only [applyPerm5UnaryW, encFinUnary, beq_self_eq_true, ↓reduceIte, h,
      show (List.replicate 4 true == List.replicate 0 true) = false from rfl,
      show (List.replicate 4 true == List.replicate 1 true) = false from rfl,
      show (List.replicate 4 true == List.replicate 2 true) = false from rfl,
      show (List.replicate 4 true == List.replicate 3 true) = false from rfl, Bool.false_eq_true]
    exact bits3ToUnary5W_eq _

private theorem core_applyPerm5UnaryW {f g : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => applyPerm5UnaryW (f u) (g u)) :=
  core_bits3ToUnary5W
    (core_iteBool (core_eq hg (core_const (encFinUnary (0 : Fin 5)))) (core_perm5Block hf 0)
      (core_iteBool (core_eq hg (core_const (encFinUnary (1 : Fin 5)))) (core_perm5Block hf 1)
        (core_iteBool (core_eq hg (core_const (encFinUnary (2 : Fin 5)))) (core_perm5Block hf 2)
          (core_iteBool (core_eq hg (core_const (encFinUnary (3 : Fin 5)))) (core_perm5Block hf 3)
            (core_perm5Block hf 4)))))

end CorePrimitives

/-! ## Section 2: Generic `CorePolyTimeFn` Base-`4` Barrington Compiler -/

section GenericCoreBarringtonCompiler

/-- Canonical binary word encoding of `NodeKind` relative to a node encoder `encNode`:
- `[false, false]` + `[b]` for `.leaf b`
- `[false, true]` + `encNode u` for `.idNode u`
- `[true, false]` + `encNode u` for `.notNode u`
- `[true, true, false]` + `pairWord (encNode l) (encNode r)` for `.andNode l r`
- `[true, true, true]` + `pairWord (encNode l) (encNode r)` for `.orNode l r`. -/
def encNodeKind {Node : Type} (encNode : Node → Word) : NodeKind Node → Word
  | .leaf b => pairWord [false, false] [b]
  | .idNode u => pairWord [false, true] (encNode u)
  | .notNode u => pairWord [true, false] (encNode u)
  | .andNode l r => pairWord [true, true, false] (pairWord (encNode l) (encNode r))
  | .orNode l r => pairWord [true, true, true] (pairWord (encNode l) (encNode r))

private theorem encBitsBE_two_succ (d t : ℕ) (ht : t < 4 ^ (d + 1)) :
    let q := t / 4 ^ d
    let r := t % 4 ^ d
    encBitsBE (2 * (d + 1)) t =
      decide (q / 2 = 1) :: decide (q % 2 = 1) :: encBitsBE (2 * d) r := by
  intro q r
  have h4pow : 4 ^ d = 2 ^ (2 * d) := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]
  have h4pos : 0 < 4 ^ d := Nat.pow_pos (by decide)
  have hq_lt : q < 4 := by
    rw [pow_succ] at ht
    exact Nat.div_lt_of_lt_mul ht
  have hr_lt : r < 2 ^ (2 * d) := h4pow ▸ Nat.mod_lt t h4pos
  have ht_eq : t = q * 2 ^ (2 * d) + r := by
    rw [← h4pow, Nat.mul_comm]; exact (Nat.div_add_mod t (4 ^ d)).symm
  have hpow1 : 2 ^ (2 * d + 1) = 2 * 2 ^ (2 * d) := by rw [pow_succ']
  have hdiv1 : t / 2 ^ (2 * d + 1) = q / 2 := by
    rw [ht_eq, hpow1, show q * 2 ^ (2 * d) = (q / 2) * (2 * 2 ^ (2 * d)) + (q % 2) * 2 ^ (2 * d) by
      have := Nat.div_add_mod q 2; nlinarith]
    rw [Nat.add_assoc, Nat.mul_comm (q / 2), Nat.mul_add_div (by positivity)]
    have hrem : (q % 2) * 2 ^ (2 * d) + r < 2 * 2 ^ (2 * d) := by
      have : q % 2 ≤ 1 := by omega
      nlinarith
    rw [Nat.div_eq_of_lt hrem, Nat.add_zero]
  have hmod1 : t % 2 ^ (2 * d + 1) = (q % 2) * 2 ^ (2 * d) + r := by
    rw [ht_eq, hpow1, show q * 2 ^ (2 * d) = (q / 2) * (2 * 2 ^ (2 * d)) + (q % 2) * 2 ^ (2 * d) by
      have := Nat.div_add_mod q 2; nlinarith]
    rw [Nat.add_assoc, Nat.mul_comm (q / 2), Nat.mul_add_mod]
    have hrem : (q % 2) * 2 ^ (2 * d) + r < 2 * 2 ^ (2 * d) := by
      have : q % 2 ≤ 1 := by omega
      nlinarith
    exact Nat.mod_eq_of_lt hrem
  have hdiv2 : (t % 2 ^ (2 * d + 1)) / 2 ^ (2 * d) = q % 2 := by
    rw [hmod1, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hr_lt, Nat.add_zero]
  have hmod2 : (t % 2 ^ (2 * d + 1)) % 2 ^ (2 * d) = r := by
    rw [hmod1, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr_lt]
  have hq2m : (q / 2) % 2 = q / 2 := Nat.mod_eq_of_lt (by omega)
  have hq1m : (q % 2) % 2 = q % 2 := Nat.mod_eq_of_lt (by omega)
  change encBitsBE ((2 * d + 1) + 1) t = _
  simp only [encBitsBE, hdiv1, hq2m, hdiv2, hq1m, hmod2]

private def encBarrW (phase hi active want : Bool) (nodeW targetW postW : Word) : Word :=
  pairWord [phase, hi, active, want] (pairWord nodeW (pairWord targetW postW))

private theorem fstWord_encBarrW (phase hi active want : Bool) (nodeW targetW postW : Word) :
    fstWord (encBarrW phase hi active want nodeW targetW postW) = [phase, hi, active, want] :=
  fstWord_pairWord _ _

private theorem sndWord_encBarrW (phase hi active want : Bool) (nodeW targetW postW : Word) :
    sndWord (encBarrW phase hi active want nodeW targetW postW) =
      pairWord nodeW (pairWord targetW postW) :=
  sndWord_pairWord _ _

private theorem encBarrW_length (phase hi active want : Bool) (nodeW targetW postW : Word) :
    (encBarrW phase hi active want nodeW targetW postW).length =
      2 * nodeW.length + 2 * targetW.length + postW.length + 11 := by
  simp only [encBarrW, pairWord_length, List.length_cons, List.length_nil]
  omega

private def clampNodeW (boundW w : Word) : Word :=
  if w.length ≤ boundW.length then w else []

private theorem clampNodeW_length_le (boundW w : Word) :
    (clampNodeW boundW w).length ≤ boundW.length := by
  unfold clampNodeW; split_ifs with h
  · exact h
  · exact Nat.zero_le _

private theorem clampNodeW_of_le {boundW w : Word} (h : w.length ≤ boundW.length) :
    clampNodeW boundW w = w := by
  simp [clampNodeW, h]

private theorem core_clampNodeW {bFn wFn : Word → Word}
    (hb : CorePolyTimeFn bFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun u => clampNodeW (bFn u) (wFn u)) :=
  (core_iteBool (core_unaryLe_of hw hb) hw (core_const [])).of_eq fun u => by
    unfold clampNodeW
    by_cases h : (wFn u).length ≤ (bFn u).length <;> simp [h]

private noncomputable def barrCommDispatchW (boundW lW rW cW postW : Word)
    (childWant hi lo : Bool) : Word :=
  let aW := commLeftPerm5W cW
  let bW := commRightPerm5W cW
  let idW := encodePerm5 1
  if hi then
    if lo then encBarrW false false true childWant (clampNodeW boundW lW) aW postW
    else encBarrW false false true childWant (clampNodeW boundW rW) bW idW
  else
    if lo then encBarrW false false true childWant (clampNodeW boundW lW) (invPerm5W aW) idW
    else encBarrW false false true childWant (clampNodeW boundW rW) (invPerm5W bW) idW

private noncomputable def barrBitStepW (stepW : Word → Word → Word) (nodeBoundFn : Word → Word)
    (b : Bool) (acc u : Word) : Word :=
  let flags := fstWord acc
  let phase := flags.headD false
  let hi := flags.tail.headD false
  let active := flags.tail.tail.headD false
  let want := flags.tail.tail.tail.headD false
  let body := sndWord acc
  let nodeW := fstWord body
  let tp := sndWord body
  let targetW := fstWord tp
  let postW := sndWord tp
  if !phase then
    encBarrW true b active want nodeW targetW postW
  else if !active then
    encBarrW false false false want nodeW targetW postW
  else
    let x := fstWord u
    let bW := nodeBoundFn x
    let kd := stepW x nodeW
    let tag := fstWord kd
    let pay := sndWord kd
    if tag == [false, false] then
      if hi && b then encBarrW false false true want nodeW targetW postW
      else encBarrW false false false want nodeW targetW postW
    else if tag == [false, true] then
      if hi && b then encBarrW false false true want (clampNodeW bW pay) targetW postW
      else encBarrW false false false want nodeW targetW postW
    else if tag == [true, false] then
      if hi && b then encBarrW false false true (!want) (clampNodeW bW pay) targetW postW
      else encBarrW false false false want nodeW targetW postW
    else if tag == [true, true, false] then
      let lW := fstWord pay
      let rW := sndWord pay
      if want then barrCommDispatchW bW lW rW targetW postW true hi b
      else barrCommDispatchW bW lW rW (invPerm5W targetW) (mulPerm5W postW targetW) true hi b
    else if tag == [true, true, true] then
      let lW := fstWord pay
      let rW := sndWord pay
      if want then barrCommDispatchW bW lW rW (invPerm5W targetW) (mulPerm5W postW targetW) false hi b
      else barrCommDispatchW bW lW rW targetW postW false hi b
    else
      encBarrW false false false want nodeW targetW postW

private def barrExtractPermW (stepW : Word → Word → Word) (x acc : Word) : Word :=
  let flags := fstWord acc
  let active := flags.tail.tail.headD false
  let want := flags.tail.tail.tail.headD false
  let body := sndWord acc
  let nodeW := fstWord body
  let tp := sndWord body
  let targetW := fstWord tp
  let postW := sndWord tp
  if !active then encodePerm5 1
  else
    let kd := stepW x nodeW
    let tag := fstWord kd
    let pay := sndWord kd
    let leafB := if tag == [false, false] then pay.headD false else false
    mulPerm5W postW (if leafB == want then targetW else encodePerm5 1)

private theorem core_encBarrW {ph hi ac wa : Word → Bool} {nW tW pW : Word → Word}
    (hph : CorePolyTimeFn (fun u => [ph u])) (hhi : CorePolyTimeFn (fun u => [hi u]))
    (hac : CorePolyTimeFn (fun u => [ac u])) (hwa : CorePolyTimeFn (fun u => [wa u]))
    (hn : CorePolyTimeFn nW) (ht : CorePolyTimeFn tW) (hp : CorePolyTimeFn pW) :
    CorePolyTimeFn (fun u => encBarrW (ph u) (hi u) (ac u) (wa u) (nW u) (tW u) (pW u)) :=
  (core_pair
    (core_append hph (core_append hhi (core_append hac hwa)))
    (core_pair hn (core_pair ht hp))).of_eq fun _ => rfl

private theorem core_barrCommDispatchW {bFn lFn rFn cFn pFn : Word → Word}
    {hiFn loFn : Word → Bool} (childWant : Bool)
    (hb : CorePolyTimeFn bFn) (hl : CorePolyTimeFn lFn) (hr : CorePolyTimeFn rFn)
    (hc : CorePolyTimeFn cFn) (hp : CorePolyTimeFn pFn)
    (hhi : CorePolyTimeFn (fun u => [hiFn u])) (hlo : CorePolyTimeFn (fun u => [loFn u])) :
    CorePolyTimeFn (fun u =>
      barrCommDispatchW (bFn u) (lFn u) (rFn u) (cFn u) (pFn u) childWant (hiFn u) (loFn u)) := by
  have ha := core_commLeftPerm5W hc
  have hbr := core_commRightPerm5W hc
  have hclL := core_clampNodeW hb hl
  have hclR := core_clampNodeW hb hr
  have hid := core_const (encodePerm5 1)
  have cF := core_const [false]
  have cT := core_const [true]
  have cW := core_const [childWant]
  exact core_iteBool hhi
    (core_iteBool hlo
      (core_encBarrW cF cF cT cW hclL ha hp)
      (core_encBarrW cF cF cT cW hclR hbr hid))
    (core_iteBool hlo
      (core_encBarrW cF cF cT cW hclL (core_invPerm5W ha) hid)
      (core_encBarrW cF cF cT cW hclR (core_invPerm5W hbr) hid))

private theorem core_barrBitStepW {stepW : Word → Word → Word} {nodeBoundFn : Word → Word}
    (hstep : CorePolyTimeFn (fun p => stepW (fstWord p) (sndWord p)))
    (hbnd : CorePolyTimeFn nodeBoundFn) :
    CorePolyTimeFn (fun p =>
      barrBitStepW stepW nodeBoundFn ((fstWord p).headD false)
        (fstWord (sndWord p)) (sndWord (sndWord p))) := by
  have hb : CorePolyTimeFn (fun p => [(fstWord p).headD false]) := core_headD_of core_fst
  have hacc : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_of core_snd
  have hu : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_of core_snd
  have hflags := core_fst_of hacc
  have hphase := core_headD_of hflags
  have hhi := core_headD_of (core_tailW_of hflags)
  have hact := core_headD_of (core_tailW_of (core_tailW_of hflags))
  have hwant := core_headD_of (core_tailW_of (core_tailW_of (core_tailW_of hflags)))
  have hbody := core_snd_of hacc
  have hnode := core_fst_of hbody
  have htp := core_snd_of hbody
  have htarg := core_fst_of htp
  have hpost := core_snd_of htp
  have hx := core_fst_of hu
  have hbW := core_comp hbnd hx
  have hkd : CorePolyTimeFn (fun p => stepW (fstWord (sndWord (sndWord p)))
      (fstWord (sndWord (fstWord (sndWord p))))) :=
    (core_comp hstep (core_pair hx hnode)).of_eq fun p => by
      simp [fstWord_pairWord, sndWord_pairWord]
  have htag := core_fst_of hkd
  have hpay := core_snd_of hkd
  have hlW := core_fst_of hpay
  have hrW := core_snd_of hpay
  have cF := core_const [false]
  have cT := core_const [true]
  have hhiB := core_andB_of hhi hb
  have hdead := core_encBarrW cF cF cF hwant hnode htarg hpost
  have hinvT := core_invPerm5W htarg
  have hmulPT := core_mulPerm5W hpost htarg
  exact core_iteBool (core_notB_of hphase)
    (core_encBarrW cT hb hact hwant hnode htarg hpost)
    (core_iteBool (core_notB_of hact) hdead
      (core_iteBool (core_eq htag (core_const [false, false]))
        (core_iteBool hhiB (core_encBarrW cF cF cT hwant hnode htarg hpost) hdead)
        (core_iteBool (core_eq htag (core_const [false, true]))
          (core_iteBool hhiB (core_encBarrW cF cF cT hwant (core_clampNodeW hbW hpay) htarg hpost) hdead)
          (core_iteBool (core_eq htag (core_const [true, false]))
            (core_iteBool hhiB
              (core_encBarrW cF cF cT (core_notB_of hwant) (core_clampNodeW hbW hpay) htarg hpost)
              hdead)
            (core_iteBool (core_eq htag (core_const [true, true, false]))
              (core_iteBool hwant
                (core_barrCommDispatchW true hbW hlW hrW htarg hpost hhi hb)
                (core_barrCommDispatchW true hbW hlW hrW hinvT hmulPT hhi hb))
              (core_iteBool (core_eq htag (core_const [true, true, true]))
                (core_iteBool hwant
                  (core_barrCommDispatchW false hbW hlW hrW hinvT hmulPT hhi hb)
                  (core_barrCommDispatchW false hbW hlW hrW htarg hpost hhi hb))
                hdead))))))

private theorem barrBitStepW_preserves_inv (stepW : Word → Word → Word) (nodeBoundFn : Word → Word)
    (u : Word) (b : Bool) (acc : Word)
    (hinv : ∃ phase hi active want nodeW targetW postW,
      acc = encBarrW phase hi active want nodeW targetW postW ∧
      nodeW.length ≤ (nodeBoundFn (fstWord u)).length ∧
      targetW.length = 15 ∧ postW.length = 15) :
    ∃ phase' hi' active' want' nodeW' targetW' postW',
      barrBitStepW stepW nodeBoundFn b acc u =
        encBarrW phase' hi' active' want' nodeW' targetW' postW' ∧
      nodeW'.length ≤ (nodeBoundFn (fstWord u)).length ∧
      targetW'.length = 15 ∧ postW'.length = 15 := by
  rcases hinv with ⟨phase, hi, active, want, nodeW, targetW, postW, rfl, hn, ht, hp⟩
  have hdisp : ∀ (bW lW rW cW pW : Word) (cw hi' lo' : Bool),
      pW.length = 15 →
      ∃ n' t' q',
        barrCommDispatchW bW lW rW cW pW cw hi' lo' = encBarrW false false true cw n' t' q' ∧
        n'.length ≤ bW.length ∧ t'.length = 15 ∧ q'.length = 15 := by
    intro bW lW rW cW pW cw hi' lo' hpW
    unfold barrCommDispatchW
    cases hi' <;> cases lo'
    · exact ⟨_, _, _, rfl, clampNodeW_length_le _ _, invPerm5W_length _, encodePerm5_length _⟩
    · exact ⟨_, _, _, rfl, clampNodeW_length_le _ _, invPerm5W_length _, encodePerm5_length _⟩
    · exact ⟨_, _, _, rfl, clampNodeW_length_le _ _, commRightPerm5W_length _, encodePerm5_length _⟩
    · exact ⟨_, _, _, rfl, clampNodeW_length_le _ _, commLeftPerm5W_length _, hpW⟩
  unfold barrBitStepW
  simp only [fstWord_encBarrW, sndWord_encBarrW, fstWord_pairWord, sndWord_pairWord,
    List.headD_cons, List.tail_cons]
  split_ifs
  · exact ⟨_, _, _, _, _, _, _, rfl, hn, ht, hp⟩
  · exact ⟨_, _, _, _, _, _, _, rfl, hn, ht, hp⟩
  · exact ⟨_, _, _, _, _, _, _, rfl, hn, ht, hp⟩
  · exact ⟨_, _, _, _, _, _, _, rfl, hn, ht, hp⟩
  · exact ⟨_, _, _, _, _, _, _, rfl, clampNodeW_length_le _ _, ht, hp⟩
  · exact ⟨_, _, _, _, _, _, _, rfl, hn, ht, hp⟩
  · exact ⟨_, _, _, _, _, _, _, rfl, clampNodeW_length_le _ _, ht, hp⟩
  · exact ⟨_, _, _, _, _, _, _, rfl, hn, ht, hp⟩
  · obtain ⟨n', t', q', heq, hn', ht', hq'⟩ := hdisp _ _ _ _ _ true hi b hp
    exact ⟨false, false, true, true, n', t', q', heq, hn', ht', hq'⟩
  · obtain ⟨n', t', q', heq, hn', ht', hq'⟩ := hdisp _ _ _ _ _ true hi b (mulPerm5W_length _ _ hp)
    exact ⟨false, false, true, true, n', t', q', heq, hn', ht', hq'⟩
  · obtain ⟨n', t', q', heq, hn', ht', hq'⟩ := hdisp _ _ _ _ _ false hi b (mulPerm5W_length _ _ hp)
    exact ⟨false, false, true, false, n', t', q', heq, hn', ht', hq'⟩
  · obtain ⟨n', t', q', heq, hn', ht', hq'⟩ := hdisp _ _ _ _ _ false hi b hp
    exact ⟨false, false, true, false, n', t', q', heq, hn', ht', hq'⟩
  · exact ⟨_, _, _, _, _, _, _, rfl, hn, ht, hp⟩

private theorem barrBitStepW_two_bits {Node : Type} (encNode : Node → Word)
    (step : Node → NodeKind Node) (stepW : Word → Word → Word) (nodeBoundFn : Word → Word)
    (x rest : Word)
    (hnode_le : ∀ v : Node, (encNode v).length ≤ (nodeBoundFn x).length)
    (hstep_eq : ∀ v : Node, stepW x (encNode v) = encNodeKind encNode (step v))
    (st : BarrState Node) (d t : ℕ) (ht : t < 4 ^ (d + 1))
    (hremD : st.remDepth = d + 1) (hremT : st.remT = t)
    (h5c : st.active = true → IsFiveCycle st.target) :
    let u := pairWord x rest
    let q := t / 4 ^ d
    let bHi := decide (q / 2 = 1)
    let bLo := decide (q % 2 = 1)
    let st' := barrIterStep step st
    barrBitStepW stepW nodeBoundFn bLo
      (barrBitStepW stepW nodeBoundFn bHi
        (encBarrW false false st.active st.want (encNode st.node)
          (encodePerm5 st.target) (encodePerm5 st.post)) u) u =
      encBarrW false false st'.active st'.want (encNode st'.node)
        (encodePerm5 st'.target) (encodePerm5 st'.post) ∧
    (st'.active = true → IsFiveCycle st'.target) := by
  intro u q bHi bLo st'
  have hq_lt : q < 4 := by
    rw [pow_succ] at ht; exact Nat.div_lt_of_lt_mul ht
  have h1 : barrBitStepW stepW nodeBoundFn bHi
      (encBarrW false false st.active st.want (encNode st.node)
        (encodePerm5 st.target) (encodePerm5 st.post)) u =
      encBarrW true bHi st.active st.want (encNode st.node)
        (encodePerm5 st.target) (encodePerm5 st.post) := by
    simp [barrBitStepW, encBarrW, fstWord_pairWord, sndWord_pairWord]
  rw [h1]
  have hcomm_eq : ∀ (l rChild : Node) (c post : Equiv.Perm (Fin 5)) (cw : Bool),
      IsFiveCycle c →
      barrCommDispatchW (nodeBoundFn x) (encNode l) (encNode rChild)
        (encodePerm5 c) (encodePerm5 post) cw bHi bLo =
        encBarrW false false
          (barrCommDispatch l rChild c post cw d q (t % 4 ^ d)).active
          (barrCommDispatch l rChild c post cw d q (t % 4 ^ d)).want
          (encNode (barrCommDispatch l rChild c post cw d q (t % 4 ^ d)).node)
          (encodePerm5 (barrCommDispatch l rChild c post cw d q (t % 4 ^ d)).target)
          (encodePerm5 (barrCommDispatch l rChild c post cw d q (t % 4 ^ d)).post) ∧
      IsFiveCycle (barrCommDispatch l rChild c post cw d q (t % 4 ^ d)).target := by
    intro l rChild c post cw hc
    have hq0123 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
      generalize hqdef : q = qv at hq_lt; omega
    rcases hq0123 with hq | hq | hq | hq <;>
      simp only [bHi, bLo, hq, barrCommDispatchW, barrCommDispatch,
        commLeftPerm5W_eq hc, commRightPerm5W_eq hc, invPerm5W_eq,
        clampNodeW_of_le (hnode_le _)]
    · exact ⟨rfl, isFiveCycle_inv (fiveCycleCommRight_isFiveCycle c)⟩
    · exact ⟨rfl, isFiveCycle_inv (fiveCycleCommLeft_isFiveCycle c)⟩
    · exact ⟨rfl, fiveCycleCommRight_isFiveCycle c⟩
    · exact ⟨rfl, fiveCycleCommLeft_isFiveCycle c⟩
  cases hact : st.active with
  | false =>
    have hst' : st' = st := barrIterStep_inactive step st hact
    rw [hst']
    refine ⟨?_, fun h => by rw [hact] at h; cases h⟩
    simp [barrBitStepW, encBarrW, fstWord_pairWord, sndWord_pairWord, hact]
  | true =>
    have hc : IsFiveCycle st.target := h5c hact
    have hq3_iff : (bHi && bLo) = decide (q = 3) := by
      have : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by
        generalize hqdef : q = qv at hq_lt; omega
      rcases this with h | h | h | h <;> simp [bHi, bLo, h]
    have hst_unfold : st' = barrIterStep step st := rfl
    unfold barrIterStep at hst_unfold
    simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hremD, hremT] at hst_unfold
    have hu_x : fstWord u = x := fstWord_pairWord x rest
    unfold barrBitStepW
    simp only [fstWord_encBarrW, sndWord_encBarrW, fstWord_pairWord, sndWord_pairWord,
      List.headD_cons, List.tail_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      hu_x, hstep_eq st.node, hact]
    cases hs : step st.node with
    | leaf b =>
      simp only [hs, encNodeKind, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
        hq3_iff] at hst_unfold ⊢
      by_cases hq3 : q = 3
      · rw [hst_unfold]; simp [hq3, show t / 4 ^ d = 3 from hq3, hc]
      · rw [hst_unfold]; simp [hq3, show t / 4 ^ d ≠ 3 from hq3]
    | idNode v =>
      simp only [hs, encNodeKind, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
        show ([false, true] == [false, false]) = false from rfl, Bool.false_eq_true,
        clampNodeW_of_le (hnode_le v), hq3_iff] at hst_unfold ⊢
      by_cases hq3 : q = 3
      · rw [hst_unfold]; simp [hq3, show t / 4 ^ d = 3 from hq3, hc]
      · rw [hst_unfold]; simp [hq3, show t / 4 ^ d ≠ 3 from hq3]
    | notNode v =>
      simp only [hs, encNodeKind, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
        show ([true, false] == [false, false]) = false from rfl,
        show ([true, false] == [false, true]) = false from rfl, Bool.false_eq_true,
        clampNodeW_of_le (hnode_le v), hq3_iff] at hst_unfold ⊢
      by_cases hq3 : q = 3
      · rw [hst_unfold]; simp [hq3, show t / 4 ^ d = 3 from hq3, hc]
      · rw [hst_unfold]; simp [hq3, show t / 4 ^ d ≠ 3 from hq3]
    | andNode l rChild =>
      simp only [hs, encNodeKind, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
        show ([true, true, false] == [false, false]) = false from rfl,
        show ([true, true, false] == [false, true]) = false from rfl,
        show ([true, true, false] == [true, false]) = false from rfl, Bool.false_eq_true] at hst_unfold ⊢
      cases hw : st.want with
      | true =>
        simp only [hw, ↓reduceIte] at hst_unfold ⊢
        rw [hst_unfold]
        have h := hcomm_eq l rChild st.target st.post true hc
        exact ⟨h.1, fun _ => h.2⟩
      | false =>
        simp only [hw, Bool.false_eq_true, ↓reduceIte, invPerm5W_eq, mulPerm5W_eq] at hst_unfold ⊢
        rw [hst_unfold]
        have h := hcomm_eq l rChild st.target⁻¹ (st.post * st.target) true (isFiveCycle_inv hc)
        exact ⟨h.1, fun _ => h.2⟩
    | orNode l rChild =>
      simp only [hs, encNodeKind, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
        show ([true, true, true] == [false, false]) = false from rfl,
        show ([true, true, true] == [false, true]) = false from rfl,
        show ([true, true, true] == [true, false]) = false from rfl,
        show ([true, true, true] == [true, true, false]) = false from rfl, Bool.false_eq_true] at hst_unfold ⊢
      cases hw : st.want with
      | true =>
        simp only [hw, ↓reduceIte, invPerm5W_eq, mulPerm5W_eq] at hst_unfold ⊢
        rw [hst_unfold]
        have h := hcomm_eq l rChild st.target⁻¹ (st.post * st.target) false (isFiveCycle_inv hc)
        exact ⟨h.1, fun _ => h.2⟩
      | false =>
        simp only [hw, Bool.false_eq_true, ↓reduceIte] at hst_unfold ⊢
        rw [hst_unfold]
        have h := hcomm_eq l rChild st.target st.post false hc
        exact ⟨h.1, fun _ => h.2⟩

private theorem barrIterStep_rem_eq {Node : Type} (step : Node → NodeKind Node)
    (st : BarrState Node) (d : ℕ) (hD : st.remDepth = d + 1) (hact : st.active = true) :
    (barrIterStep step st).remDepth = d ∧ (barrIterStep step st).remT = st.remT % 4 ^ d := by
  unfold barrIterStep
  simp only [hact, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hD]
  cases step st.node with
  | leaf _ => split_ifs <;> exact ⟨rfl, rfl⟩
  | idNode _ => split_ifs <;> exact ⟨rfl, rfl⟩
  | notNode _ => split_ifs <;> exact ⟨rfl, rfl⟩
  | andNode _ _ =>
    split_ifs <;> (dsimp only [barrCommDispatch]; split <;> exact ⟨rfl, rfl⟩)
  | orNode _ _ =>
    split_ifs <;> (dsimp only [barrCommDispatch]; split <;> exact ⟨rfl, rfl⟩)

private theorem barrBitFold_eq_barrIter {Node : Type} (encNode : Node → Word)
    (step : Node → NodeKind Node) (stepW : Word → Word → Word) (nodeBoundFn : Word → Word)
    (x rest : Word)
    (hnode_le : ∀ v : Node, (encNode v).length ≤ (nodeBoundFn x).length)
    (hstep_eq : ∀ v : Node, stepW x (encNode v) = encNodeKind encNode (step v)) :
    ∀ (d : ℕ) (st : BarrState Node) (t : ℕ), t < 4 ^ d →
      st.remDepth = d → st.remT = t → (st.active = true → IsFiveCycle st.target) →
      let u := pairWord x rest
      let stFin := (barrIterStep step)^[d] st
      (encBitsBE (2 * d) t).foldl (fun a b => barrBitStepW stepW nodeBoundFn b a u)
        (encBarrW false false st.active st.want (encNode st.node)
          (encodePerm5 st.target) (encodePerm5 st.post)) =
        encBarrW false false stFin.active stFin.want (encNode stFin.node)
          (encodePerm5 stFin.target) (encodePerm5 stFin.post)
  | 0, st, t, _, _, _, _ => by simp [encBitsBE]
  | d + 1, st, t, ht, hD, hT, h5c => by
    intro u stFin
    rw [encBitsBE_two_succ d t ht, List.foldl_cons, List.foldl_cons]
    have hstep2 := barrBitStepW_two_bits encNode step stepW nodeBoundFn x rest hnode_le hstep_eq
      st d t ht hD hT h5c
    rw [hstep2.1]
    simp only [stFin, Function.iterate_succ_apply]
    cases hact : (barrIterStep step st).active with
    | false =>
      have hinact : ∀ (m : ℕ) (bs : List Bool) (w : Word) (wa : Bool) (nW tW pW : Word),
          bs.length = 2 * m →
          bs.foldl (fun a b => barrBitStepW stepW nodeBoundFn b a w)
            (encBarrW false false false wa nW tW pW) =
          encBarrW false false false wa nW tW pW := by
        intro m; induction m with
        | zero =>
          intro bs _ _ _ _ _ hlen
          have : bs = [] := List.eq_nil_of_length_eq_zero hlen
          subst this; rfl
        | succ m ih =>
          intro bs w wa nW tW pW hlen
          rcases bs with _ | ⟨b1, _ | ⟨b2, bs'⟩⟩
          · simp at hlen
          · simp at hlen; omega
          · simp only [List.foldl_cons]
            have hs1 : barrBitStepW stepW nodeBoundFn b1 (encBarrW false false false wa nW tW pW) w =
                encBarrW true b1 false wa nW tW pW := by
              simp [barrBitStepW, fstWord_encBarrW, sndWord_encBarrW, fstWord_pairWord, sndWord_pairWord]
            have hs2 : barrBitStepW stepW nodeBoundFn b2 (encBarrW true b1 false wa nW tW pW) w =
                encBarrW false false false wa nW tW pW := by
              simp [barrBitStepW, fstWord_encBarrW, sndWord_encBarrW, fstWord_pairWord, sndWord_pairWord]
            rw [hs1, hs2]
            exact ih bs' w wa nW tW pW (by simp at hlen; omega)
      rw [barrIterStep_iterate_inactive step _ hact d, hact,
        hinact d (encBitsBE (2 * d) (t % 4 ^ d)) _ _ _ _ _ (encBitsBE_length _ _)]
    | true =>
      have hst_act : st.active = true := by
        cases hs0 : st.active with
        | true => rfl
        | false =>
          rw [barrIterStep_inactive step st hs0] at hact
          rw [hs0] at hact; cases hact
      have hrem := barrIterStep_rem_eq step st d hD hst_act
      rw [hT] at hrem
      have hmod_lt : t % 4 ^ d < 4 ^ d := Nat.mod_lt t (Nat.pow_pos (by decide))
      have ih := barrBitFold_eq_barrIter encNode step stepW nodeBoundFn x rest hnode_le hstep_eq
        d (barrIterStep step st) (t % 4 ^ d) hmod_lt hrem.1 hrem.2 hstep2.2
      simpa [hact] using ih

private theorem barrExtractPermW_eq {Node : Type} (encNode : Node → Word)
    (step : Node → NodeKind Node) (stepW : Word → Word → Word) (x : Word)
    (hstep_eq : ∀ v : Node, stepW x (encNode v) = encNodeKind encNode (step v))
    (st : BarrState Node) :
    barrExtractPermW stepW x
      (encBarrW false false st.active st.want (encNode st.node)
        (encodePerm5 st.target) (encodePerm5 st.post)) =
      encodePerm5 (barrExtractPerm step st) := by
  unfold barrExtractPermW barrExtractPerm
  simp only [encBarrW, fstWord_pairWord, sndWord_pairWord, List.headD_cons, List.tail_cons]
  cases hact : st.active with
  | false => rfl
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hstep_eq st.node]
    cases hs : step st.node with
    | leaf b =>
      simp only [encNodeKind, fstWord_pairWord, sndWord_pairWord, beq_self_eq_true, ↓reduceIte,
        List.headD_cons]
      cases (b == st.want) <;> simp [mulPerm5W_eq]
    | idNode _ =>
      simp only [encNodeKind, fstWord_pairWord, sndWord_pairWord,
        show ([false, true] == [false, false]) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      cases (false == st.want) <;> simp [mulPerm5W_eq]
    | notNode _ =>
      simp only [encNodeKind, fstWord_pairWord, sndWord_pairWord,
        show ([true, false] == [false, false]) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      cases (false == st.want) <;> simp [mulPerm5W_eq]
    | andNode _ _ =>
      simp only [encNodeKind, fstWord_pairWord, sndWord_pairWord,
        show ([true, true, false] == [false, false]) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      cases (false == st.want) <;> simp [mulPerm5W_eq]
    | orNode _ _ =>
      simp only [encNodeKind, fstWord_pairWord, sndWord_pairWord,
        show ([true, true, true] == [false, false]) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      cases (false == st.want) <;> simp [mulPerm5W_eq]

private theorem core_barrExtractPermW {stepW : Word → Word → Word}
    (hstep : CorePolyTimeFn (fun p => stepW (fstWord p) (sndWord p)))
    {xFn accFn : Word → Word} (hx : CorePolyTimeFn xFn) (hacc : CorePolyTimeFn accFn) :
    CorePolyTimeFn (fun u => barrExtractPermW stepW (xFn u) (accFn u)) := by
  have hflags := core_fst_of hacc
  have hact := core_headD_of (core_tailW_of (core_tailW_of hflags))
  have hwant := core_headD_of (core_tailW_of (core_tailW_of (core_tailW_of hflags)))
  have hbody := core_snd_of hacc
  have hnode := core_fst_of hbody
  have htp := core_snd_of hbody
  have htarg := core_fst_of htp
  have hpost := core_snd_of htp
  have hkd : CorePolyTimeFn (fun u => stepW (xFn u) (fstWord (sndWord (accFn u)))) :=
    (core_comp hstep (core_pair hx hnode)).of_eq fun _ => by simp [fstWord_pairWord, sndWord_pairWord]
  have htag := core_fst_of hkd
  have hpay := core_snd_of hkd
  have hleafB : CorePolyTimeFn (fun u =>
      [if fstWord (stepW (xFn u) (fstWord (sndWord (accFn u)))) == [false, false]
       then (sndWord (stepW (xFn u) (fstWord (sndWord (accFn u))))).headD false else false]) :=
    (core_iteBool (core_eq htag (core_const [false, false])) (core_headD_of hpay)
      (core_const [false])).of_eq fun _ => by split_ifs <;> rfl
  exact core_iteBool (core_notB_of hact) (core_const (encodePerm5 1))
    (core_mulPerm5W hpost (core_iteBool (core_beqB_of hleafB hwant) htarg (core_const (encodePerm5 1))))

/-- **Generic `CorePolyTimeFn` Base-`4` Barrington Compiler (`inClockedUniformPermBottleneck5_of_coreTree`):**
Compiles any implicit Boolean tree family of polynomial depth `D(n) = dC * (n + 2) ^ dD` whose
root encoder, node-size envelope, and local `NodeKind` step are computable in `CorePolyTimeFn`
into a genuine `Type 0`, `Countable` `ClockedUniformBottleneckMachine 5` satisfying `HaltsOnAll`
and `IsPerm`, deciding the root evaluation language `L`. -/
theorem inClockedUniformPermBottleneck5_of_coreTree
    {L : List Bool → Bool} (dC dD : ℕ)
    (Node : Word → Type) (encNode : (x : Word) → Node x → Word)
    (nodeBoundFn : Word → Word) (hnodeBound : CorePolyTimeFn nodeBoundFn)
    (hnode_le : ∀ x (v : Node x), (encNode x v).length ≤ (nodeBoundFn x).length)
    (root : (x : Word) → Node x)
    (hroot : CorePolyTimeFn (fun x => encNode x (root x)))
    (step : (x : Word) → Node x → NodeKind (Node x))
    (stepW : Word → Word → Word)
    (hstep : CorePolyTimeFn (fun p => stepW (fstWord p) (sndWord p)))
    (hstep_eq : ∀ x (v : Node x), stepW x (encNode x v) = encNodeKind (encNode x) (step x v))
    (heval : ∀ x : Word, evalNode (step x) (dC * (x.length + 2) ^ dD) (root x) = L x) :
    InClockedUniformPermBottleneck 5 L := by
  let initFn : Word → Word := fun pkt =>
    encBarrW false false true true (clampNodeW (nodeBoundFn (fstWord pkt)) (encNode (fstWord pkt) (root (fstWord pkt))))
      (encodePerm5 gamma5) (encodePerm5 1)
  have hinit : CorePolyTimeFn initFn :=
    core_encBarrW (core_const [false]) (core_const [false]) (core_const [true]) (core_const [true])
      (core_clampNodeW (core_comp hnodeBound core_fst) (core_comp hroot core_fst))
      (core_const (encodePerm5 gamma5)) (core_const (encodePerm5 1))
  let Inv (u acc : Word) : Prop :=
    ∃ phase hi active want nodeW targetW postW,
      acc = encBarrW phase hi active want nodeW targetW postW ∧
      nodeW.length ≤ (nodeBoundFn (fstWord u)).length ∧
      targetW.length = 15 ∧ postW.length = 15
  rcases hnodeBound with ⟨wb⟩
  have hfold : CorePolyTimeFn (fun pkt =>
      (fstWord (sndWord pkt)).foldl
        (fun a b => barrBitStepW stepW nodeBoundFn b a pkt) (initFn pkt)) :=
    core_loopBits_bounded (core_fst_of core_snd) hinit
      (core_barrBitStepW hstep ⟨wb⟩) Inv (2 * wb.coeff + 60) wb.deg
      (fun pkt => ⟨false, false, true, true, _, _, _, rfl,
        clampNodeW_length_le _ _, encodePerm5_length _, encodePerm5_length _⟩)
      (fun pkt b acc hinv => by
        refine ⟨?_, barrBitStepW_preserves_inv stepW nodeBoundFn pkt b acc hinv⟩
        rcases hinv with ⟨phase, hi, active, want, nodeW, targetW, postW, rfl, hn, ht, hp⟩
        rw [encBarrW_length, ht, hp]
        have hbl := wb.len_le (fstWord pkt)
        have hfx := fstWord_length_le pkt
        have hpow : ((fstWord pkt).length + 1) ^ wb.deg ≤ (pkt.length + 1) ^ wb.deg :=
          Nat.pow_le_pow_left (by omega) wb.deg
        have h1 : 1 ≤ (pkt.length + 1) ^ wb.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hbm : wb.coeff * ((fstWord pkt).length + 1) ^ wb.deg ≤ wb.coeff * (pkt.length + 1) ^ wb.deg :=
          Nat.mul_le_mul_left _ hpow
        rw [Nat.add_mul, Nat.mul_assoc]; omega)
  let passFn : Word → Word := fun pkt =>
    applyPerm5UnaryW (barrExtractPermW stepW (fstWord pkt)
      ((fstWord (sndWord pkt)).foldl
        (fun a b => barrBitStepW stepW nodeBoundFn b a pkt) (initFn pkt)))
      (sndWord (sndWord pkt))
  have hpass : CorePolyTimeFn passFn :=
    core_applyPerm5UnaryW (core_barrExtractPermW hstep core_fst hfold) (core_snd_of core_snd)
  obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn passFn).mp hpass
  let M : ClockedUniformBottleneckMachine 5 :=
    { expC := 2 * dC
      expD := dD
      init := 0
      accept := fun q => decide (q = 3)
      passProg := w.prog
      passCoeff := w.coeff
      passDeg := w.deg }
  have hexp_eq : ∀ n, M.expBound n = 2 * (dC * (n + 2) ^ dD) := fun n => by
    simp [M, ClockedUniformBottleneckMachine.expBound, Nat.mul_assoc]
  have hpow4 : ∀ n, 2 ^ M.expBound n = 4 ^ (dC * (n + 2) ^ dD) := fun n => by
    rw [hexp_eq, pow_mul]; rfl
  have hstep_eval : ∀ (x : Word) (t : ℕ) (q : Fin 5), t < 2 ^ M.expBound x.length →
      evalTransducer M.passProg (M.passPacket x t q)
        (M.passClock (M.passPacket x t q).length) =
        some (encFinUnary (barrEvalStep (step x) (dC * (x.length + 2) ^ dD)
          (root x) gamma5 true 1 t q)) := by
    intro x t q ht
    have hsp := w.spec (M.passPacket x t q)
    change evalTransducer M.passProg (M.passPacket x t q)
      (M.passClock (M.passPacket x t q).length) = some (passFn (M.passPacket x t q)) at hsp
    rw [hsp]; congr 1
    have ht4 : t < 4 ^ (dC * (x.length + 2) ^ dD) := hpow4 x.length ▸ ht
    have hxf : fstWord (M.passPacket x t q) = x := by
      simp [ClockedUniformBottleneckMachine.passPacket, fstWord_pairWord]
    have htb : fstWord (sndWord (M.passPacket x t q)) =
        encBitsBE (2 * (dC * (x.length + 2) ^ dD)) t := by
      simp [ClockedUniformBottleneckMachine.passPacket, fstWord_pairWord, sndWord_pairWord, hexp_eq]
    have hqw : sndWord (sndWord (M.passPacket x t q)) = encFinUnary q := by
      simp [ClockedUniformBottleneckMachine.passPacket, sndWord_pairWord]
    dsimp only [passFn, initFn]
    rw [hxf, htb, hqw, clampNodeW_of_le (hnode_le x (root x))]
    have hbf := barrBitFold_eq_barrIter (encNode x) (step x) stepW nodeBoundFn x
      (pairWord (encBitsBE (M.expBound x.length) t) (encFinUnary q))
      (hnode_le x) (hstep_eq x) (dC * (x.length + 2) ^ dD)
      ⟨true, root x, gamma5, true, 1, dC * (x.length + 2) ^ dD, t⟩ t ht4 rfl rfl
      (fun _ => isFiveCycle_gamma5)
    change applyPerm5UnaryW (barrExtractPermW stepW x _) (encFinUnary q) = _
    rw [show M.passPacket x t q = pairWord x (pairWord (encBitsBE (M.expBound x.length) t) (encFinUnary q)) from rfl]
    rw [hbf, barrExtractPermW_eq (encNode x) (step x) stepW x (hstep_eq x), applyPerm5UnaryW_eq]
    rfl
  have hH : M.HaltsOnAll (by decide) := fun x t q ht => ⟨_, hstep_eval x t q ht⟩
  have hps : ∀ (x : Word) (t : ℕ) (q : Fin 5), t < 2 ^ M.expBound x.length →
      M.passStep (by decide) x t q =
        barrEvalStep (step x) (dC * (x.length + 2) ^ dD) (root x) gamma5 true 1 t q := by
    intro x t q ht
    unfold ClockedUniformBottleneckMachine.passStep
    dsimp only
    rw [hstep_eval x t q ht]
    exact decFinUnary_encFinUnary (by decide) _
  have hP : M.IsPerm (by decide) := fun x t ht => by
    have hfun : M.passStep (by decide) x t =
        barrEvalStep (step x) (dC * (x.length + 2) ^ dD) (root x) gamma5 true 1 t :=
      funext fun q => hps x t q ht
    rw [hfun]; exact Equiv.bijective _
  have hrun : ∀ (x : Word) (k : ℕ), k ≤ 2 ^ M.expBound x.length →
      M.runPasses (by decide) x k =
        (prodRev k (barrEvalStep (step x) (dC * (x.length + 2) ^ dD) (root x) gamma5 true 1)) 0 := by
    intro x k; induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [ClockedUniformBottleneckMachine.runPasses, prodRev, Equiv.Perm.mul_apply]
      rw [ih (Nat.le_of_succ_le hk), hps x k _ (Nat.lt_of_succ_le hk)]
  refine ⟨by decide, M, hH, hP, fun x => ?_⟩
  rw [ClockedUniformBottleneckMachine.eval, hrun x _ le_rfl, hpow4]
  rw [prodRev_barrEvalStep (step x) (dC * (x.length + 2) ^ dD) (root x) gamma5 isFiveCycle_gamma5 true 1,
    one_mul, heval x]
  dsimp only [M]
  cases L x with
  | false => simp
  | true => simp [gamma5_zero_eq]

/-- Inductive witness that every root-to-leaf path from `v` reaches `.leaf` within depth `d`. -/
def TreeTerminates {Node : Type} (step : Node → NodeKind Node) : ℕ → Node → Prop
  | 0, v => ∃ b, step v = .leaf b
  | d + 1, v =>
    match step v with
    | .leaf _ => True
    | .idNode u => TreeTerminates step d u
    | .notNode u => TreeTerminates step d u
    | .andNode l r => TreeTerminates step d l ∧ TreeTerminates step d r
    | .orNode l r => TreeTerminates step d l ∧ TreeTerminates step d r

/-- Once a tree terminates within depth `d`, increasing the depth budget `d' ≥ d` leaves
`evalNode` unchanged. -/
theorem evalNode_eq_of_terminates {Node : Type} (step : Node → NodeKind Node) :
    ∀ {d : ℕ} {v : Node}, TreeTerminates step d v → ∀ d', d ≤ d' →
      evalNode step d' v = evalNode step d v
  | 0, v, ⟨b, hb⟩, d', _ => by rw [evalNode_leaf step hb d', evalNode_leaf step hb 0]
  | d + 1, v, ht, d', hle => by
    obtain ⟨d'', rfl⟩ : ∃ d'', d' = d'' + 1 := ⟨d' - 1, by omega⟩
    unfold TreeTerminates at ht
    cases hv : step v with
    | leaf b => rw [evalNode_leaf step hv, evalNode_leaf step hv]
    | idNode u =>
      simp only [hv] at ht
      simp only [evalNode, hv, evalNode_eq_of_terminates step ht d'' (by omega)]
    | notNode u =>
      simp only [hv] at ht
      simp only [evalNode, hv, evalNode_eq_of_terminates step ht d'' (by omega)]
    | andNode l r =>
      simp only [hv] at ht
      simp only [evalNode, hv, evalNode_eq_of_terminates step ht.1 d'' (by omega),
        evalNode_eq_of_terminates step ht.2 d'' (by omega)]
    | orNode l r =>
      simp only [hv] at ht
      simp only [evalNode, hv, evalNode_eq_of_terminates step ht.1 d'' (by omega),
        evalNode_eq_of_terminates step ht.2 d'' (by omega)]

end GenericCoreBarringtonCompiler


end PNP.ClockedCF91BarringtonCompilerCore
