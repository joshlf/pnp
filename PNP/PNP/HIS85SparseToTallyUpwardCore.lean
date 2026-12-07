/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HIS85SparseCensusPrefixCore
import PNP.OgiwaraWatanabePeqNPTheorem
import PNP.KabanetsImpagliazzoPitVerifier

/-!
# Hartmanis–Immerman–Sewelson (1985) Sparse-to-Tally Reduction and Upward Collapse Core

This module builds the concrete step-counted complexity classes (`ConcreteP`, `ConcreteNP`,
`ConcreteE`, `ConcreteNE`, and `IsPPrintable`) over the pure functional `WordExpr` operational
semantics (`HeytingRefutationLattice.evalExpr` / `HeytingFPBinaryBridge.IsCoreWordExpr`), proves
exact extensional equivalences with the repository's physical clocked `BinaryMachine` classes
(`InBM_P` and `InBM_NP`), and establishes Flagship Theorem 1 of Juris Hartmanis, Neil Immerman,
and Vivian Sewelson (*Information and Control* **65**(2–3):158–181, 1985,
`doi:10.1016/s0019-9958(85)80004-8`):

1. **Concrete Complexity Classes & `BinaryMachine` Bridges (`Section 1`):**
   - `DecidesInTime`, `VerifiesInTime`, `ConcreteP`, `ConcreteNP`, `ConcreteE`, `ConcreteNE`,
     and `IsPPrintable`.
   - Exact equivalences `concreteP_iff_corePolyTimeFn`, `concreteP_iff_inBM_P`,
     `concreteNP_iff_coreVerifier`, `concreteNP_iff_clockedInBM_NP`, and
     `concreteNP_iff_universalInBM_NP`.
   - `isPPrintable_implies_concreteP` and `isPPrintable_implies_isSparse`.
2. **Certified `CorePolyTimeFn` Unary Arithmetic, Cantor Pairing, and Word Combinators
   (`Section 2`):**
   - Step-indexed bounded iteration `core_iterN_rem`, plus `core_isAllTrue`, `core_lenLe`,
     `core_lenEq`, `core_unaryOfLen`, `core_natPair2Unary`, `core_natUnpair2Unary`,
     `core_natPair4Unary`, `core_natUnpair4Unary`, `core_wordLexLt`, `core_isPrefix`, and
     `core_getBitUnary`.
3. **Flagship Theorem 1 — HIS 1985 Sparse-to-Tally Reduction (`Section 3`):**
   - `censusTally_mem_NP`: for every `S ∈ ConcreteNP`, `censusLang S` is a tally set in `ConcreteNP`.
   - `tallyBitLang_mem_NP`: for every `S ∈ ConcreteNP`, `tallyBitLang S` is a tally set in
     `ConcreteNP`.
   - `prefixWithCensus_mem_NP`: both the exact-census prefix language `prefixLang S` and its
     negative witness language `notPrefixLang S` belong to `ConcreteNP`.
   - `isPPrintable_of_census_and_tallyBit_in_P`: if `S` is sparse and both `censusLang S` and
     `tallyBitLang S` are in `ConcreteP`, then `S` is `P`-printable (`IsPPrintable S`), hence in
     `ConcreteP`.
   - `his85_tally_iff_sparse_in_NP_diff_P` and `his85_tally_iff_sparse_inBM_NP_diff_P`:
     unconditional equivalence between *"every tally set in `NP` is in `P`"* and *"every sparse
     set in `NP` is in `P`"*.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.HIS85SparseToTallyUpwardCore

open PNP.HeytingRefutationLattice (WordExpr evalExpr evalExpr_mono evalExpr_take_congr
  evalExpr_length_le evalExpr_eq_of_le evalExpr_rem_le IsClosed isClosed_mono
  pairWord unpairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord
  sndWord_pairWord isPairWord_pairWord fstWord_length_le sndWord_length_le
  encodeWordList length_le_encodeWordList)
open PNP.HeytingFPBinaryBridge (IsCoreWordExpr CorePolyWitness CorePolyTimeFn
  core_id core_const core_consBit core_headBit core_tailW core_isNil core_fst core_snd
  core_comp core_consBit_of core_tailW_of core_isNil_of core_fst_of core_snd_of
  core_pair core_append core_eq core_ite core_iteBool core_loopBits_bounded
  core_polyBudget)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_corePolyTimeFn_singleton inBM_P_iff_clockedInBM_P
  inBM_NP_cookLevin_reduction)
open PNP.YapThirdLevelCollapseCore (evalFormulaWord core_evalFormulaWord
  evalFormulaWord_encodeFormula evalFormulaWord_of_satWord_false core_headD_false
  core_isPairWord)
open PNP.OgiwaraWatanabeLeftSetCore (IsSparse IsTally)
open PNP.OgiwaraWatanabePeqNPTheorem (unaryWord unaryWord_length decodeWordList
  decodeWordList_encodeWordList length_decodeWordList_le encodeWordList_append_length
  core_foldWordList core_foldWordList_add core_loopN_bounded revWordListW
  revWordListW_encodeWordList core_revWordListW mapWordListW mapWordListW_encodeWordList
  core_mapWordListW anyWordListW anyWordListW_encodeWordList core_anyWordListW
  containsWordListW containsWordListW_encodeWordList core_containsWordListW
  countWordListW countWordListW_eq core_countWordListW rangeUnaryW rangeUnaryW_eq
  core_rangeUnaryW getElemUnaryW getElemUnaryW_encodeWordList core_getElemUnaryW)
open PNP.HIS85SparseCensusPrefixCore

/-- Binary word (`List Bool`). -/
abbrev Word := List Bool

/-! ## Section 1: Concrete Step-Counted Complexity Classes and `BinaryMachine` Bridges -/

/-- A pure functional `WordExpr` program `prog` decides `L` within step budget `t |x|`. -/
def DecidesInTime (prog : WordExpr) (t : Nat → Nat) (L : Word → Bool) : Prop :=
  IsClosed 1 prog = true ∧
  IsCoreWordExpr prog = true ∧
  ∀ x : Word, ∃ r : Nat, evalExpr (t x.length) [x] prog = some ([L x], r)

/-- A pure functional `WordExpr` program `prog` verifies `L` within step budget `t |x|` and
witness length bound `wB |x|`, halting with a Boolean verdict on every bounded witness. -/
def VerifiesInTime (prog : WordExpr) (t wB : Nat → Nat) (L : Word → Bool) : Prop :=
  IsClosed 2 prog = true ∧
  IsCoreWordExpr prog = true ∧
  (∀ x w : Word, w.length ≤ wB x.length →
    ∃ b : Bool, ∃ r : Nat, evalExpr (t x.length) [x, w] prog = some ([b], r)) ∧
  ∀ x : Word, L x = true ↔
    ∃ w : Word, w.length ≤ wB x.length ∧
      ∃ r : Nat, evalExpr (t x.length) [x, w] prog = some ([true], r)

/-- Concrete deterministic polynomial time `P` in the step-counted `WordExpr` model. -/
def ConcreteP (L : Word → Bool) : Prop :=
  ∃ (prog : WordExpr) (c d : Nat), DecidesInTime prog (fun n => c * (n + 1) ^ d) L

/-- Concrete nondeterministic polynomial time `NP` in the step-counted `WordExpr` model. -/
def ConcreteNP (L : Word → Bool) : Prop :=
  ∃ (prog : WordExpr) (cw kw ct kt : Nat),
    VerifiesInTime prog (fun n => ct * (n + 1) ^ kt) (fun n => cw * (n + 1) ^ kw) L

/-- Concrete deterministic linear-exponential time `E = DTIME(2^{O(n)})`. -/
def ConcreteE (L : Word → Bool) : Prop :=
  ∃ (prog : WordExpr) (c d : Nat), DecidesInTime prog (fun n => c * 2 ^ (d * (n + 1))) L

/-- Concrete nondeterministic linear-exponential time `NE = NTIME(2^{O(n)})`. -/
def ConcreteNE (L : Word → Bool) : Prop :=
  ∃ (prog : WordExpr) (cw kw ct kt : Nat),
    VerifiesInTime prog (fun n => ct * 2 ^ (kt * (n + 1))) (fun n => cw * 2 ^ (kw * (n + 1))) L

/-- Concrete `P`-printability: a `CorePolyTimeFn` printer mapping `1^n` to the encoded slice
`S ∩ {0,1}^n` (`decodeWordList (printFn (1^n)) = sliceOf S n`). -/
def IsPPrintable (S : Word → Bool) : Prop :=
  ∃ printFn : Word → Word, CorePolyTimeFn printFn ∧
    ∀ n : Nat, decodeWordList (printFn (List.replicate n true)) = sliceOf S n

/-- `ConcreteP L` is definitionally equivalent to `CorePolyTimeFn (fun x => [L x])`. -/
theorem concreteP_iff_corePolyTimeFn (L : Word → Bool) :
    ConcreteP L ↔ CorePolyTimeFn (fun x => [L x]) := by
  constructor
  · rintro ⟨prog, c, d, hcl, hcore, hspec⟩
    exact ⟨⟨⟨prog, hcl, c, d, hspec⟩, hcore⟩⟩
  · rintro ⟨⟨⟨prog, hcl, c, d, hspec⟩, hcore⟩⟩
    exact ⟨prog, c, d, hcl, hcore, hspec⟩

/-- `ConcreteP L` is equivalent to physical clocked `BinaryMachine` polynomial time `InBM_P L`. -/
theorem concreteP_iff_inBM_P (L : Word → Bool) :
    ConcreteP L ↔ PNP.SecondOrderBoundedArith.InBM_P L :=
  (concreteP_iff_corePolyTimeFn L).trans (inBM_P_iff_corePolyTimeFn_singleton L).symm

/-- `ConcreteP L` is equivalent to `ClockedAlternationCore.InBM_P L`. -/
theorem concreteP_iff_clockedInBM_P (L : Word → Bool) :
    ConcreteP L ↔ PNP.ClockedAlternationCore.InBM_P L :=
  (concreteP_iff_inBM_P L).trans (inBM_P_iff_clockedInBM_P L)

/-! ## Section 2: `CorePolyTimeFn` Iteration, Length, Cantor Pairing, and Word Combinators -/

/-- Boolean negation on `[p x]` in `CorePolyTimeFn`. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean conjunction on `[p x && q x]` in `CorePolyTimeFn`. -/
theorem core_andBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean disjunction on `[p x || q x]` in `CorePolyTimeFn`. -/
theorem core_orBool {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by
    cases p x <;> rfl

private theorem repeat_succ_inner_local {α : Type} (f : α → α) :
    ∀ (n : Nat) (x : α), Nat.repeat f (n + 1) x = Nat.repeat f n (f x)
  | 0, _ => rfl
  | n + 1, x => by
      change f (Nat.repeat f (n + 1) x) = f (Nat.repeat f n (f x))
      rw [repeat_succ_inner_local f n x]

/-- Step-indexed bounded `Nat.repeat` combinator in `CorePolyTimeFn`: tracks the remaining counter
explicitly so the state invariant `Inv u k acc` only needs to advance for `k < (boundFn u).length`. -/
theorem core_iterN_rem {boundFn initFn : Word → Word} {stepFn : Word → Word → Word}
    (hbd : CorePolyTimeFn boundFn) (hinit : CorePolyTimeFn initFn)
    (hstep : CorePolyTimeFn (fun p => stepFn (fstWord p) (sndWord p)))
    (Inv : Word → Nat → Word → Prop) (cB kB : Nat)
    (h0 : ∀ u, Inv u 0 (initFn u))
    (hStep : ∀ u k acc, k < (boundFn u).length → Inv u k acc →
      acc.length ≤ cB * (u.length + 1) ^ kB ∧ Inv u (k + 1) (stepFn acc u))
    (hEnd : ∀ u acc, Inv u (boundFn u).length acc → acc.length ≤ cB * (u.length + 1) ^ kB) :
    CorePolyTimeFn (fun u => Nat.repeat (fun a => stepFn a u) (boundFn u).length (initFn u)) := by
  rcases hbd with ⟨wbd⟩
  let stStep : Word → Word → Word := fun st u =>
    let rem := fstWord st
    if rem.isEmpty then st else pairWord rem.tail (stepFn (sndWord st) u)
  have hst := core_fst_of core_snd
  have hrem := core_fst_of hst
  have hacc := core_snd_of hst
  have hstepU : CorePolyTimeFn (fun p => stepFn (sndWord (fstWord (sndWord p))) (sndWord (sndWord p))) :=
    (core_comp hstep (core_pair hacc (core_snd_of core_snd))).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hstStep : CorePolyTimeFn (fun p => stStep (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_isNil_of hrem) hst (core_pair (core_tailW_of hrem) hstepU)).of_eq fun _ => rfl
  let C := 2 * wbd.coeff + cB + 1
  let D := max wbd.deg kB
  have hloop := @core_loopN_bounded boundFn (fun u => pairWord (boundFn u) (initFn u)) stStep
    ⟨wbd⟩ (core_pair ⟨wbd⟩ hinit) hstStep
    (fun u st => ∃ k : Nat, k ≤ (boundFn u).length ∧
      st = pairWord ((boundFn u).drop k) (Nat.repeat (fun a => stepFn a u) k (initFn u)) ∧
      Inv u k (Nat.repeat (fun a => stepFn a u) k (initFn u)))
    C D (fun u => ⟨0, Nat.zero_le _, rfl, h0 u⟩)
    (fun u _ ⟨k, hk, hst_eq, hinv⟩ => by
      subst hst_eq
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
      have hrem_le : ((boundFn u).drop k).length ≤ wbd.coeff * (u.length + 1) ^ D := by
        rw [List.length_drop]
        exact le_trans (Nat.sub_le _ _) (le_trans (wbd.len_le u)
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))))
      by_cases hlt : k < (boundFn u).length
      · set acc := Nat.repeat (fun a => stepFn a u) k (initFn u)
        obtain ⟨hacc_le, hinv'⟩ := hStep u k acc hlt hinv
        have hacc_D : acc.length ≤ cB * (u.length + 1) ^ D :=
          le_trans hacc_le (Nat.mul_le_mul_left cB (Nat.pow_le_pow_right hn (le_max_right wbd.deg kB)))
        let bw := boundFn u
        have hlt' : k < bw.length := hlt
        have hcons : bw.drop k = bw[k] :: bw.drop (k + 1) :=
          List.drop_eq_getElem_cons hlt'
        refine ⟨?_, ⟨k + 1, hlt, ?_, hinv'⟩⟩
        · rw [pairWord_length]; dsimp only [C]
          have hmul : (2 * wbd.coeff + cB + 1) * (u.length + 1) ^ D =
              2 * (wbd.coeff * (u.length + 1) ^ D) + cB * (u.length + 1) ^ D + (u.length + 1) ^ D := by ring
          omega
        · simp only [stStep, fstWord_pairWord, sndWord_pairWord]
          change (if (bw.drop k).isEmpty then _ else _) = _
          rw [hcons]; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]; rfl
      · have hk_eq : k = (boundFn u).length := by omega
        subst hk_eq
        set acc := Nat.repeat (fun a => stepFn a u) (boundFn u).length (initFn u)
        have hacc_D : acc.length ≤ cB * (u.length + 1) ^ D :=
          le_trans (hEnd u acc hinv)
            (Nat.mul_le_mul_left cB (Nat.pow_le_pow_right hn (le_max_right wbd.deg kB)))
        have hnil : (boundFn u).drop (boundFn u).length = [] := List.drop_length
        refine ⟨?_, ⟨(boundFn u).length, le_refl _, ?_, hinv⟩⟩
        · rw [pairWord_length]; dsimp only [C]
          have hmul : (2 * wbd.coeff + cB + 1) * (u.length + 1) ^ D =
              2 * (wbd.coeff * (u.length + 1) ^ D) + cB * (u.length + 1) ^ D + (u.length + 1) ^ D := by ring
          omega
        · simp only [stStep, fstWord_pairWord, hnil, List.isEmpty_nil, ↓reduceIte]; rfl)
  have hrep : ∀ (u : Word) (m : Nat), m ≤ (boundFn u).length →
      Nat.repeat (fun st => stStep st u) m (pairWord (boundFn u) (initFn u)) =
        pairWord ((boundFn u).drop m) (Nat.repeat (fun a => stepFn a u) m (initFn u)) := by
    intro u m
    induction m with
    | zero => intro _; simp [Nat.repeat]
    | succ k ih =>
        intro hk
        change stStep (Nat.repeat (fun st => stStep st u) k (pairWord (boundFn u) (initFn u))) u = _
        rw [ih (Nat.le_of_succ_le hk)]
        let bw := boundFn u
        have hk' : k < bw.length := hk
        have hcons : bw.drop k = bw[k] :: bw.drop (k + 1) :=
          List.drop_eq_getElem_cons hk'
        simp only [stStep, fstWord_pairWord, sndWord_pairWord]
        change (if (bw.drop k).isEmpty then _ else _) = _
        rw [hcons]; simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]; rfl
  exact (core_snd_of hloop).of_eq fun u => by
    rw [hrep u (boundFn u).length (le_refl _), sndWord_pairWord]

/-- Unary length copy `List.replicate (f x).length true` in `CorePolyTimeFn`. -/
theorem core_unaryOfLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (f x).length true) := by
  rcases hf with ⟨wf⟩
  have hloop := @core_iterN_rem f (fun _ => []) (fun acc _ => true :: acc)
    ⟨wf⟩ (core_const []) (core_consBit_of core_fst true)
    (fun _ k acc => acc = List.replicate k true) wf.coeff wf.deg
    (fun _ => rfl)
    (fun u k acc hk hacc => by
      subst hacc; have hfl := wf.len_le u
      exact ⟨by rw [List.length_replicate]; omega, by simp [List.replicate_succ]⟩)
    (fun u acc hacc => by subst hacc; rw [List.length_replicate]; exact wf.len_le u)
  have hrep : ∀ k : Nat, Nat.repeat (fun a : Word => true :: a) k [] = List.replicate k true := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
        change true :: Nat.repeat (fun a : Word => true :: a) k [] = List.replicate (k + 1) true
        rw [ih, List.replicate_succ]
  exact hloop.of_eq fun x => hrep (f x).length

/-- Testing `isAllTrue (f x)` lies in `CorePolyTimeFn`. -/
theorem core_isAllTrue {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [isAllTrue (f x)]) := by
  let step : Bool → Word → Word → Word := fun b acc _ => if b then acc else [false]
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_headD_false core_fst) (core_fst_of core_snd) (core_const [false])).of_eq
      fun _ => rfl
  have hloop := core_loopBits_bounded hf (core_const [true]) hstep
    (fun _ acc => acc.length ≤ 1) 1 0 (fun _ => le_refl 1)
    (fun _ b acc h => ⟨by simpa using h, by cases b <;> simp [step, h]⟩)
  have hfold : ∀ (xs : Word) (b : Bool) (u : Word),
      xs.foldl (fun a bit => step bit a u) [b] = [b && isAllTrue xs] := by
    intro xs
    induction xs with
    | nil => intro b _; simp [isAllTrue]
    | cons x xs ih =>
        intro b u
        simp only [List.foldl_cons, isAllTrue, List.all_cons, beq_iff_eq] at ih ⊢
        cases x
        · simp only [step, Bool.false_eq_true, ↓reduceIte]
          simpa [isAllTrue] using ih false u
        · simp only [step, ↓reduceIte]
          simpa [isAllTrue] using ih b u
  exact hloop.of_eq fun x => by simpa using hfold (f x) true x

/-- Comparing word lengths `decide ((f x).length ≤ (g x).length)` lies in `CorePolyTimeFn`. -/
theorem core_lenLe {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [decide ((f x).length ≤ (g x).length)]) := by
  rcases hf with ⟨wf⟩
  have hloop := @core_loopBits_bounded g f (fun _ acc _ => acc.tail)
    hg ⟨wf⟩ (core_tailW_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (f u).length) wf.coeff wf.deg
    (fun _ => le_refl _)
    (fun u _ acc h => ⟨le_trans h (wf.len_le u), le_trans (by simp) h⟩)
  have hfold : ∀ (ys acc : Word), ys.foldl (fun a _ => a.tail) acc = acc.drop ys.length := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons _ ys ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons, ih]
        cases acc <;> simp
  exact (core_isNil_of hloop).of_eq fun x => by
    rw [hfold (g x) (f x)]
    by_cases h : (f x).length ≤ (g x).length
    · simp [h, List.drop_eq_nil_iff.mpr h]
    · have hne : (f x).drop (g x).length ≠ [] := fun h0 => h (List.drop_eq_nil_iff.mp h0)
      cases hd : (f x).drop (g x).length with
      | nil => exact absurd hd hne
      | cons _ _ => simp [h]

/-- Testing word-length equality `decide ((f x).length = (g x).length)` lies in `CorePolyTimeFn`. -/
theorem core_lenEq {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [decide ((f x).length = (g x).length)]) :=
  (core_andBool (core_lenLe hf hg) (core_lenLe hg hf)).of_eq fun x => by
    by_cases h1 : (f x).length ≤ (g x).length <;>
      by_cases h2 : (g x).length ≤ (f x).length
    · have heq : (f x).length = (g x).length := by omega
      simp [h1, h2, heq]
    · have hne : (f x).length ≠ (g x).length := by omega
      simp [h1, h2, hne]
    · have hne : (f x).length ≠ (g x).length := by omega
      simp [h1, h2, hne]
    · have hne : (f x).length ≠ (g x).length := by omega
      simp [h1, h2, hne]

/-- Exact unary Cantor pair `1^(natPair2 a b)` computed from unary inputs `aU, bU`. -/
def natPair2Unary (aU bU : Word) : Word :=
  List.replicate (natPair2 aU.length bU.length) true

/-- Exact unary Cantor unpair `pairWord (1^a) (1^b)` where `(a, b) = natUnpair2 mU.length`. -/
def natUnpair2Unary (mU : Word) : Word :=
  pairWord (List.replicate (natUnpair2 mU.length).1 true)
    (List.replicate (natUnpair2 mU.length).2 true)

/-- Exact unary 4-tuple Cantor pair `1^(natPair4 n c i j)` from unary inputs. -/
def natPair4Unary (nU cU iU jU : Word) : Word :=
  natPair2Unary (natPair2Unary nU cU) (natPair2Unary iU jU)

/-- `natPair4Unary` produces `List.replicate (natPair4 n c i j) true`. -/
theorem natPair4Unary_eq (nU cU iU jU : Word) :
    natPair4Unary nU cU iU jU =
      List.replicate (natPair4 nU.length cU.length iU.length jU.length) true := by
  simp [natPair4Unary, natPair2Unary, natPair4]

/-- Unary Cantor pairing `natPair2Unary` lies in `CorePolyTimeFn`. -/
theorem core_natPair2Unary {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun x => natPair2Unary (aFn x) (bFn x)) := by
  rcases ha with ⟨wa⟩; rcases hb with ⟨wb⟩
  let sFn : Word → Word := fun x => aFn x ++ bFn x
  have hs : CorePolyTimeFn sFn := core_append ⟨wa⟩ ⟨wb⟩
  let step : Word → Word → Word := fun acc _ =>
    let cnt := true :: fstWord acc
    pairWord cnt (cnt ++ sndWord acc)
  have hcnt := core_consBit_of (core_fst_of core_fst) true
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_pair hcnt (core_append hcnt (core_snd_of core_fst))).of_eq fun _ => rfl
  let D := max wa.deg wb.deg
  let M := wa.coeff + wb.coeff + 1
  have hs_le : ∀ u : Word, (sFn u).length ≤ M * (u.length + 1) ^ D := by
    intro u
    have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
    have h1 : (aFn u).length ≤ wa.coeff * (u.length + 1) ^ D :=
      le_trans (wa.len_le u)
        (Nat.mul_le_mul_left wa.coeff (Nat.pow_le_pow_right hn (le_max_left wa.deg wb.deg)))
    have h2 : (bFn u).length ≤ wb.coeff * (u.length + 1) ^ D :=
      le_trans (wb.len_le u)
        (Nat.mul_le_mul_left wb.coeff (Nat.pow_le_pow_right hn (le_max_right wa.deg wb.deg)))
    dsimp only [sFn, M]
    rw [List.length_append, Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
  have htri_step : ∀ k : Nat, (k + 1) + k * (k + 1) / 2 = (k + 1) * (k + 2) / 2 := by
    intro k
    have h := natPair2_cantorStep (0, k)
    simp only [cantorStep, natPair2, Nat.zero_add, Nat.add_zero] at h
    have h1 : k + 1 + 1 = k + 2 := by omega
    rw [h1] at h; omega
  have hbd_acc : ∀ (u : Word) (k : Nat), k ≤ (sFn u).length →
      (pairWord (List.replicate k true) (List.replicate (k * (k + 1) / 2) true)).length ≤
        (4 * M * M + 2) * (u.length + 1) ^ (2 * D) := by
    intro u k hk
    have hkM : k ≤ M * (u.length + 1) ^ D := le_trans hk (hs_le u)
    have h1 : 1 ≤ (u.length + 1) ^ (2 * D) := Nat.pow_pos (Nat.succ_pos _)
    have hsq : (M * (u.length + 1) ^ D) * (M * (u.length + 1) ^ D) =
        M * M * (u.length + 1) ^ (2 * D) := by
      calc (M * (u.length + 1) ^ D) * (M * (u.length + 1) ^ D)
          = M * M * ((u.length + 1) ^ D * (u.length + 1) ^ D) := by ring
        _ = M * M * (u.length + 1) ^ (D + D) := by rw [Nat.pow_add]
        _ = M * M * (u.length + 1) ^ (2 * D) := by rw [show D + D = 2 * D by omega]
    have hM_le : M * (u.length + 1) ^ D ≤ M * M * (u.length + 1) ^ (2 * D) := by
      rw [← hsq]; exact Nat.le_mul_self _
    have htri_le : k * (k + 1) / 2 ≤ M * M * (u.length + 1) ^ (2 * D) + M * (u.length + 1) ^ D := by
      have hd : k * (k + 1) / 2 ≤ k * (k + 1) := Nat.div_le_self _ _
      have hkk : k * k ≤ M * M * (u.length + 1) ^ (2 * D) := by
        rw [← hsq]; exact Nat.mul_le_mul hkM hkM
      have : k * (k + 1) = k * k + k := by ring
      omega
    rw [pairWord_length, List.length_replicate, List.length_replicate]
    have hmul : (4 * M * M + 2) * (u.length + 1) ^ (2 * D) =
        4 * (M * M * (u.length + 1) ^ (2 * D)) + 2 * (u.length + 1) ^ (2 * D) := by ring
    omega
  have hloop := @core_iterN_rem sFn (fun _ => pairWord [] []) step
    hs (core_const (pairWord [] [])) hstep
    (fun _ k acc => acc = pairWord (List.replicate k true) (List.replicate (k * (k + 1) / 2) true))
    (4 * M * M + 2) (2 * D) (fun _ => rfl)
    (fun u k acc hk hacc => by
      subst hacc
      refine ⟨hbd_acc u k (le_of_lt hk), ?_⟩
      simp only [step, fstWord_pairWord, sndWord_pairWord, ← List.replicate_succ,
        ← List.replicate_add, htri_step k])
    (fun u acc hacc => by subst hacc; exact hbd_acc u (sFn u).length (le_refl _))
  have hrep : ∀ (u : Word) (k : Nat),
      Nat.repeat (fun a => step a u) k (pairWord [] []) =
        pairWord (List.replicate k true) (List.replicate (k * (k + 1) / 2) true) := by
    intro u k
    induction k with
    | zero => rfl
    | succ k ih =>
        change step (Nat.repeat (fun a => step a u) k (pairWord [] [])) u = _
        rw [ih]
        simp only [step, fstWord_pairWord, sndWord_pairWord, ← List.replicate_succ,
          ← List.replicate_add, htri_step k]
  exact (core_append (core_snd_of hloop) (core_unaryOfLen ⟨wb⟩)).of_eq fun x => by
    rw [hrep x (sFn x).length, sndWord_pairWord, ← List.replicate_add]
    simp [natPair2Unary, natPair2, sFn]

/-- Unary Cantor unpairing `natUnpair2Unary` lies in `CorePolyTimeFn`. -/
theorem core_natUnpair2Unary {mFn : Word → Word} (hm : CorePolyTimeFn mFn) :
    CorePolyTimeFn (fun x => natUnpair2Unary (mFn x)) := by
  rcases hm with ⟨wm⟩
  let step : Word → Word → Word := fun acc _ =>
    let a := fstWord acc
    let b := sndWord acc
    if a.isEmpty then pairWord (true :: b) [] else pairWord a.tail (true :: b)
  have ha := core_fst_of core_fst
  have hb := core_snd_of core_fst
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of ha) (core_pair (core_consBit_of hb true) (core_const []))
      (core_pair (core_tailW_of ha) (core_consBit_of hb true))).of_eq fun _ => rfl
  have hstep_eq : ∀ a b u,
      step (pairWord (List.replicate a true) (List.replicate b true)) u =
        pairWord (List.replicate (cantorStep (a, b)).1 true)
          (List.replicate (cantorStep (a, b)).2 true) := by
    intro a b u
    cases a with
    | zero => simp [step, cantorStep, List.replicate_succ]
    | succ a' => simp [step, cantorStep, List.replicate_succ]
  have hbd_acc : ∀ (u : Word) (k : Nat), k ≤ (mFn u).length →
      (pairWord (List.replicate (natUnpair2 k).1 true)
        (List.replicate (natUnpair2 k).2 true)).length ≤
        (3 * wm.coeff + 2) * (u.length + 1) ^ wm.deg := by
    intro u k hk
    have hm_le := wm.len_le u
    have hpq := natPair2_natUnpair2 k
    have ha_le : (natUnpair2 k).1 ≤ k := Nat.le_trans (fst_le_natPair2 _ _) (le_of_eq hpq)
    have hb_le : (natUnpair2 k).2 ≤ k := Nat.le_trans (snd_le_natPair2 _ _) (le_of_eq hpq)
    have h1 : 1 ≤ (u.length + 1) ^ wm.deg := Nat.pow_pos (Nat.succ_pos _)
    rw [pairWord_length, List.length_replicate, List.length_replicate]
    have : (3 * wm.coeff + 2) * (u.length + 1) ^ wm.deg =
        3 * (wm.coeff * (u.length + 1) ^ wm.deg) + 2 * (u.length + 1) ^ wm.deg := by ring
    omega
  have hloop := @core_iterN_rem mFn (fun _ => pairWord [] []) step
    ⟨wm⟩ (core_const (pairWord [] [])) hstep
    (fun _ k acc => acc = pairWord (List.replicate (natUnpair2 k).1 true)
      (List.replicate (natUnpair2 k).2 true))
    (3 * wm.coeff + 2) wm.deg (fun _ => rfl)
    (fun u k acc hk hacc => by
      subst hacc
      exact ⟨hbd_acc u k (le_of_lt hk), by simpa [natUnpair2] using hstep_eq _ _ u⟩)
    (fun u acc hacc => by subst hacc; exact hbd_acc u (mFn u).length (le_refl _))
  have hrep : ∀ (u : Word) (k : Nat),
      Nat.repeat (fun a => step a u) k (pairWord [] []) =
        pairWord (List.replicate (natUnpair2 k).1 true) (List.replicate (natUnpair2 k).2 true) := by
    intro u k
    induction k with
    | zero => rfl
    | succ k ih =>
        change step (Nat.repeat (fun a => step a u) k (pairWord [] [])) u = _
        rw [ih]; simpa [natUnpair2] using hstep_eq _ _ u
  exact hloop.of_eq fun x => hrep x (mFn x).length

/-- Unary 4-tuple Cantor pairing `natPair4Unary` lies in `CorePolyTimeFn`. -/
theorem core_natPair4Unary {nFn cFn iFn jFn : Word → Word}
    (hn : CorePolyTimeFn nFn) (hc : CorePolyTimeFn cFn)
    (hi : CorePolyTimeFn iFn) (hj : CorePolyTimeFn jFn) :
    CorePolyTimeFn (fun x => natPair4Unary (nFn x) (cFn x) (iFn x) (jFn x)) :=
  core_natPair2Unary (core_natPair2Unary hn hc) (core_natPair2Unary hi hj)

/-- Unary 4-tuple Cantor unpairing `pairWord (pairWord 1^n 1^c) (pairWord 1^i 1^j)`. -/
def natUnpair4Unary (mU : Word) : Word :=
  let pq := natUnpair2Unary mU
  pairWord (natUnpair2Unary (fstWord pq)) (natUnpair2Unary (sndWord pq))

/-- `natUnpair4Unary` matches `natUnpair4 mU.length`. -/
theorem natUnpair4Unary_eq (mU : Word) :
    natUnpair4Unary mU =
      let t := natUnpair4 mU.length
      pairWord (pairWord (List.replicate t.1 true) (List.replicate t.2.1 true))
        (pairWord (List.replicate t.2.2.1 true) (List.replicate t.2.2.2 true)) := by
  simp [natUnpair4Unary, natUnpair2Unary, natUnpair4]

/-- `natUnpair4Unary` lies in `CorePolyTimeFn`. -/
theorem core_natUnpair4Unary {mFn : Word → Word} (hm : CorePolyTimeFn mFn) :
    CorePolyTimeFn (fun x => natUnpair4Unary (mFn x)) :=
  core_pair (core_natUnpair2Unary (core_fst_of (core_natUnpair2Unary hm)))
    (core_natUnpair2Unary (core_snd_of (core_natUnpair2Unary hm)))

/-- Strict lexicographic comparison `wordLexLt (aFn x) (bFn x)` lies in `CorePolyTimeFn`. -/
theorem core_wordLexLt {aFn bFn : Word → Word}
    (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun x => [wordLexLt (aFn x) (bFn x)]) := by
  rcases ha with ⟨wa⟩; rcases hb with ⟨wb⟩
  let step : Word → Word → Word := fun st _ =>
    let ab := fstWord st
    let res := sndWord st
    let a := fstWord ab
    let b := sndWord ab
    if !res.isEmpty then st
    else if a.isEmpty then pairWord (pairWord [] []) [!b.isEmpty]
    else if b.isEmpty then pairWord (pairWord [] []) [false]
    else if a.headD false == b.headD false then pairWord (pairWord a.tail b.tail) []
    else pairWord (pairWord [] []) [!(a.headD false) && b.headD false]
  have hab := core_fst_of core_fst
  have hres := core_snd_of core_fst
  have hfa := core_fst_of hab
  have hfb := core_snd_of hab
  have hha := core_headD_false hfa
  have hhb := core_headD_false hfb
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_notBool (core_isNil_of hres)) core_fst
      (core_iteBool (core_isNil_of hfa)
        (core_pair (core_const (pairWord [] [])) (core_notBool (core_isNil_of hfb)))
        (core_iteBool (core_isNil_of hfb)
          (core_const (pairWord (pairWord [] []) [false]))
          (core_iteBool (core_eq hha hhb)
            (core_pair (core_pair (core_tailW_of hfa) (core_tailW_of hfb)) (core_const []))
            (core_pair (core_const (pairWord [] [])) (core_andBool (core_notBool hha) hhb)))))).of_eq
      fun p => by
        dsimp only [step]
        cases h1 : (sndWord (fstWord p)).isEmpty <;> simp only [h1, Bool.not_true, Bool.not_false,
          ↓reduceIte, Bool.false_eq_true]
        cases h2 : (fstWord (fstWord (fstWord p))).isEmpty <;>
          simp only [h2, ↓reduceIte, Bool.false_eq_true]
        cases h3 : (sndWord (fstWord (fstWord p))).isEmpty <;>
          simp only [h3, ↓reduceIte, Bool.false_eq_true]
        cases (fstWord (fstWord (fstWord p))).headD false <;>
          cases (sndWord (fstWord (fstWord p))).headD false <;> rfl
  let boundFn : Word → Word := fun u => true :: (aFn u ++ bFn u)
  have hbd : CorePolyTimeFn boundFn := core_consBit_of (core_append ⟨wa⟩ ⟨wb⟩) true
  have hinit : CorePolyTimeFn (fun u => pairWord (pairWord (aFn u) (bFn u)) []) :=
    core_pair (core_pair ⟨wa⟩ ⟨wb⟩) (core_const [])
  let D := max wa.deg wb.deg
  let C := 4 * wa.coeff + 2 * wb.coeff + 5
  have hloop := @core_iterN_rem boundFn (fun u => pairWord (pairWord (aFn u) (bFn u)) []) step
    hbd hinit hstep
    (fun u _ st => ∃ ra rb res, st = pairWord (pairWord ra rb) res ∧
      ra.length ≤ (aFn u).length ∧ rb.length ≤ (bFn u).length ∧ res.length ≤ 1)
    C D (fun u => ⟨aFn u, bFn u, [], rfl, le_refl _, le_refl _, Nat.zero_le _⟩)
    (fun u _ _ _ ⟨ra, rb, res, hst, hra, hrb, hres_le⟩ => by
      subst hst
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
      have haD : ra.length ≤ wa.coeff * (u.length + 1) ^ D :=
        le_trans hra (le_trans (wa.len_le u)
          (Nat.mul_le_mul_left wa.coeff (Nat.pow_le_pow_right hn (le_max_left wa.deg wb.deg))))
      have hbD : rb.length ≤ wb.coeff * (u.length + 1) ^ D :=
        le_trans hrb (le_trans (wb.len_le u)
          (Nat.mul_le_mul_left wb.coeff (Nat.pow_le_pow_right hn (le_max_right wa.deg wb.deg))))
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length]; dsimp only [C]
        have : (4 * wa.coeff + 2 * wb.coeff + 5) * (u.length + 1) ^ D =
            4 * (wa.coeff * (u.length + 1) ^ D) + 2 * (wb.coeff * (u.length + 1) ^ D) +
            5 * (u.length + 1) ^ D := by ring
        omega
      · simp only [step, fstWord_pairWord, sndWord_pairWord]
        cases res with
        | cons r rs => exact ⟨ra, rb, r :: rs, by simp, hra, hrb, hres_le⟩
        | nil =>
            cases ra with
            | nil => exact ⟨[], [], [!rb.isEmpty], by simp, Nat.zero_le _, Nat.zero_le _, le_refl 1⟩
            | cons x xs =>
                cases rb with
                | nil => exact ⟨[], [], [false], by simp, Nat.zero_le _, Nat.zero_le _, le_refl 1⟩
                | cons y ys =>
                    by_cases hxy : x = y
                    · exact ⟨xs, ys, [], by simp [hxy], by simp at hra; omega,
                        by simp at hrb; omega, Nat.zero_le _⟩
                    · exact ⟨[], [], [!x && y], by simp [hxy], Nat.zero_le _, Nat.zero_le _, le_refl 1⟩)
    (fun u _ ⟨ra, rb, res, hst, hra, hrb, hres_le⟩ => by
      subst hst
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.pow_pos hn
      have haD : ra.length ≤ wa.coeff * (u.length + 1) ^ D :=
        le_trans hra (le_trans (wa.len_le u)
          (Nat.mul_le_mul_left wa.coeff (Nat.pow_le_pow_right hn (le_max_left wa.deg wb.deg))))
      have hbD : rb.length ≤ wb.coeff * (u.length + 1) ^ D :=
        le_trans hrb (le_trans (wb.len_le u)
          (Nat.mul_le_mul_left wb.coeff (Nat.pow_le_pow_right hn (le_max_right wa.deg wb.deg))))
      rw [pairWord_length, pairWord_length]; dsimp only [C]
      have : (4 * wa.coeff + 2 * wb.coeff + 5) * (u.length + 1) ^ D =
          4 * (wa.coeff * (u.length + 1) ^ D) + 2 * (wb.coeff * (u.length + 1) ^ D) +
          5 * (u.length + 1) ^ D := by ring
      omega)
  have hfix : ∀ (u : Word) (m : Nat) (b : Bool),
      Nat.repeat (fun s => step s u) m (pairWord (pairWord [] []) [b]) =
        pairWord (pairWord [] []) [b] := by
    intro u m b
    induction m with
    | zero => rfl
    | succ k ih =>
        change step (Nat.repeat (fun s => step s u) k _) u = _
        rw [ih]; simp [step]
  have hrep : ∀ (u a b : Word) (m : Nat), a.length + 1 ≤ m →
      sndWord (Nat.repeat (fun s => step s u) m (pairWord (pairWord a b) [])) = [wordLexLt a b] := by
    intro u a
    induction a with
    | nil =>
        intro b m hm
        cases m with
        | zero => omega
        | succ k =>
            rw [repeat_succ_inner_local]
            have h1 : step (pairWord (pairWord [] b) []) u = pairWord (pairWord [] []) [!b.isEmpty] := by
              simp [step, fstWord_pairWord, sndWord_pairWord]
            rw [h1, hfix u k (!b.isEmpty), sndWord_pairWord]
            cases b <;> rfl
    | cons x xs ih =>
        intro b m hm
        cases m with
        | zero => omega
        | succ k =>
            rw [repeat_succ_inner_local]
            cases b with
            | nil =>
                have h1 : step (pairWord (pairWord (x :: xs) []) []) u =
                    pairWord (pairWord [] []) [false] := by
                  simp [step, fstWord_pairWord, sndWord_pairWord]
                rw [h1, hfix u k false, sndWord_pairWord]; rfl
            | cons y ys =>
                by_cases hxy : x = y
                · subst hxy
                  have h1 : step (pairWord (pairWord (x :: xs) (x :: ys)) []) u =
                      pairWord (pairWord xs ys) [] := by
                    simp [step, fstWord_pairWord, sndWord_pairWord]
                  rw [h1, ih ys k (by simp at hm; omega)]
                  simp [wordLexLt]
                · have h1 : step (pairWord (pairWord (x :: xs) (y :: ys)) []) u =
                      pairWord (pairWord [] []) [!x && y] := by
                    simp [step, fstWord_pairWord, sndWord_pairWord, hxy]
                  rw [h1, hfix u k (!x && y), sndWord_pairWord]
                  simp [wordLexLt, hxy]
  exact (core_snd_of hloop).of_eq fun x =>
    hrep x (aFn x) (bFn x) (boundFn x).length (by simp [boundFn])

/-- Testing prefix inclusion `isPrefix (uFn x) (wFn x)` lies in `CorePolyTimeFn`. -/
theorem core_isPrefix {uFn wFn : Word → Word}
    (hu : CorePolyTimeFn uFn) (hw : CorePolyTimeFn wFn) :
    CorePolyTimeFn (fun x => [isPrefix (uFn x) (wFn x)]) := by
  rcases hu with ⟨wu⟩; rcases hw with ⟨ww⟩
  let step : Word → Word → Word := fun st _ =>
    let uw := fstWord st
    let ok := sndWord st
    let u := fstWord uw
    let w := sndWord uw
    if u.isEmpty then st
    else if w.isEmpty then pairWord (pairWord [] []) [false]
    else if u.headD false == w.headD false then pairWord (pairWord u.tail w.tail) ok
    else pairWord (pairWord [] []) [false]
  have huw := core_fst_of core_fst
  have hok := core_snd_of core_fst
  have hfu := core_fst_of huw
  have hfw := core_snd_of huw
  have hstep : CorePolyTimeFn (fun p => step (fstWord p) (sndWord p)) :=
    (core_iteBool (core_isNil_of hfu) core_fst
      (core_iteBool (core_isNil_of hfw) (core_const (pairWord (pairWord [] []) [false]))
        (core_iteBool (core_eq (core_headD_false hfu) (core_headD_false hfw))
          (core_pair (core_pair (core_tailW_of hfu) (core_tailW_of hfw)) hok)
          (core_const (pairWord (pairWord [] []) [false]))))).of_eq fun p => by
      dsimp only [step]
      cases h1 : (fstWord (fstWord (fstWord p))).isEmpty <;> simp only [h1, ↓reduceIte, Bool.false_eq_true]
      cases h2 : (sndWord (fstWord (fstWord p))).isEmpty <;> simp only [h2, ↓reduceIte, Bool.false_eq_true]
      cases (fstWord (fstWord (fstWord p))).headD false <;>
        cases (sndWord (fstWord (fstWord p))).headD false <;> rfl
  let D := max wu.deg ww.deg
  let C := 4 * wu.coeff + 2 * ww.coeff + 5
  have hloop := @core_iterN_rem uFn (fun x => pairWord (pairWord (uFn x) (wFn x)) [true]) step
    ⟨wu⟩ (core_pair (core_pair ⟨wu⟩ ⟨ww⟩) (core_const [true])) hstep
    (fun x _ st => ∃ ru rw ok, st = pairWord (pairWord ru rw) ok ∧
      ru.length ≤ (uFn x).length ∧ rw.length ≤ (wFn x).length ∧ ok.length ≤ 1)
    C D (fun x => ⟨uFn x, wFn x, [true], rfl, le_refl _, le_refl _, le_refl 1⟩)
    (fun x _ _ _ ⟨ru, rw, ok, hst, hru, hrw, hok_le⟩ => by
      subst hst
      have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (x.length + 1) ^ D := Nat.pow_pos hn
      have huD : ru.length ≤ wu.coeff * (x.length + 1) ^ D :=
        le_trans hru (le_trans (wu.len_le x)
          (Nat.mul_le_mul_left wu.coeff (Nat.pow_le_pow_right hn (le_max_left wu.deg ww.deg))))
      have hwD : rw.length ≤ ww.coeff * (x.length + 1) ^ D :=
        le_trans hrw (le_trans (ww.len_le x)
          (Nat.mul_le_mul_left ww.coeff (Nat.pow_le_pow_right hn (le_max_right wu.deg ww.deg))))
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length]; dsimp only [C]
        have : (4 * wu.coeff + 2 * ww.coeff + 5) * (x.length + 1) ^ D =
            4 * (wu.coeff * (x.length + 1) ^ D) + 2 * (ww.coeff * (x.length + 1) ^ D) +
            5 * (x.length + 1) ^ D := by ring
        omega
      · simp only [step, fstWord_pairWord, sndWord_pairWord]
        cases ru with
        | nil => exact ⟨[], rw, ok, by simp, Nat.zero_le _, hrw, hok_le⟩
        | cons a as =>
            cases rw with
            | nil => exact ⟨[], [], [false], by simp, Nat.zero_le _, Nat.zero_le _, le_refl 1⟩
            | cons b bs =>
                by_cases hab : a = b
                · exact ⟨as, bs, ok, by simp [hab], by simp at hru; omega,
                    by simp at hrw; omega, hok_le⟩
                · exact ⟨[], [], [false], by simp [hab], Nat.zero_le _, Nat.zero_le _, le_refl 1⟩)
    (fun x _ ⟨ru, rw, ok, hst, hru, hrw, hok_le⟩ => by
      subst hst
      have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (x.length + 1) ^ D := Nat.pow_pos hn
      have huD : ru.length ≤ wu.coeff * (x.length + 1) ^ D :=
        le_trans hru (le_trans (wu.len_le x)
          (Nat.mul_le_mul_left wu.coeff (Nat.pow_le_pow_right hn (le_max_left wu.deg ww.deg))))
      have hwD : rw.length ≤ ww.coeff * (x.length + 1) ^ D :=
        le_trans hrw (le_trans (ww.len_le x)
          (Nat.mul_le_mul_left ww.coeff (Nat.pow_le_pow_right hn (le_max_right wu.deg ww.deg))))
      rw [pairWord_length, pairWord_length]; dsimp only [C]
      have : (4 * wu.coeff + 2 * ww.coeff + 5) * (x.length + 1) ^ D =
          4 * (wu.coeff * (x.length + 1) ^ D) + 2 * (ww.coeff * (x.length + 1) ^ D) +
          5 * (x.length + 1) ^ D := by ring
      omega)
  have hfix : ∀ (ctx : Word) (m : Nat) (rw ok : Word),
      Nat.repeat (fun s => step s ctx) m (pairWord (pairWord [] rw) ok) =
        pairWord (pairWord [] rw) ok := by
    intro ctx m rw ok
    induction m with
    | zero => rfl
    | succ k ih =>
        change step (Nat.repeat (fun s => step s ctx) k _) ctx = _
        rw [ih]; simp [step]
  have hrep : ∀ (ctx u w : Word),
      sndWord (Nat.repeat (fun s => step s ctx) u.length (pairWord (pairWord u w) [true])) =
        [isPrefix u w] := by
    intro ctx u
    induction u with
    | nil => intro w; simp [Nat.repeat, isPrefix]
    | cons a as ih =>
        intro w
        simp only [List.length_cons]
        rw [repeat_succ_inner_local]
        cases w with
        | nil =>
            have h1 : step (pairWord (pairWord (a :: as) []) [true]) ctx =
                pairWord (pairWord [] []) [false] := by
              simp [step, fstWord_pairWord, sndWord_pairWord]
            rw [h1, hfix ctx as.length [] [false], sndWord_pairWord]; simp [isPrefix]
        | cons b bs =>
            by_cases hab : a = b
            · subst hab
              have h1 : step (pairWord (pairWord (a :: as) (a :: bs)) [true]) ctx =
                  pairWord (pairWord as bs) [true] := by
                simp [step, fstWord_pairWord, sndWord_pairWord]
              rw [h1, ih bs]; simp [isPrefix]
            · have h1 : step (pairWord (pairWord (a :: as) (b :: bs)) [true]) ctx =
                  pairWord (pairWord [] []) [false] := by
                simp [step, fstWord_pairWord, sndWord_pairWord, hab]
              rw [h1, hfix ctx as.length [] [false], sndWord_pairWord]
              simp only [isPrefix, List.length_cons, List.take_succ_cons]
              have hne : (b :: bs.take as.length == a :: as) = false := by
                cases a <;> cases b <;> simp_all
              cases hle : decide (as.length + 1 ≤ bs.length + 1) <;> simp [hne]
  exact (core_snd_of hloop).of_eq fun x => hrep x (uFn x) (wFn x)

/-- Reading bit `jU.length` of word `w` (`w[jU.length]? == some true`). -/
def getBitUnary (w jU : Word) : Bool :=
  (w.drop jU.length).head? == some true

/-- `getBitUnary w jU = true` iff `w[jU.length]? = some true`. -/
theorem getBitUnary_iff (w jU : Word) :
    getBitUnary w jU = true ↔ w[jU.length]? = some true := by
  unfold getBitUnary
  have hhd : (w.drop jU.length).head? = w[jU.length]? := by
    by_cases h : jU.length < w.length
    · rw [List.drop_eq_getElem_cons h, List.head?_cons, List.getElem?_eq_getElem h]
    · have hge : w.length ≤ jU.length := Nat.le_of_not_lt h
      rw [List.drop_eq_nil_iff.mpr hge, List.head?_nil, List.getElem?_eq_none hge]
  rw [hhd, beq_iff_eq]

/-- `getBitUnary` lies in `CorePolyTimeFn`. -/
theorem core_getBitUnary {wFn jFn : Word → Word}
    (hw : CorePolyTimeFn wFn) (hj : CorePolyTimeFn jFn) :
    CorePolyTimeFn (fun x => [getBitUnary (wFn x) (jFn x)]) := by
  rcases hw with ⟨ww⟩
  have hloop := @core_loopBits_bounded jFn wFn (fun _ acc _ => acc.tail)
    hj ⟨ww⟩ (core_tailW_of (core_fst_of core_snd))
    (fun u acc => acc.length ≤ (wFn u).length) ww.coeff ww.deg
    (fun _ => le_refl _)
    (fun u _ acc h => ⟨le_trans h (ww.len_le u), le_trans (by simp) h⟩)
  have hfold : ∀ (ys acc : Word), ys.foldl (fun a _ => a.tail) acc = acc.drop ys.length := by
    intro ys
    induction ys with
    | nil => intro acc; simp
    | cons _ ys ih =>
        intro acc
        simp only [List.foldl_cons, List.length_cons, ih]
        cases acc <;> simp
  exact (core_eq (core_comp core_headBit hloop) (core_const [true])).of_eq fun x => by
    rw [hfold (jFn x) (wFn x)]
    unfold getBitUnary
    cases (wFn x).drop (jFn x).length with
    | nil => rfl
    | cons b _ => cases b <;> rfl

/-! ## Section 3: Exact `ConcreteNP` Verifier Bridges and `P`-Printability Properties -/

/-- Exact characterization of `ConcreteNP L` via a `CorePolyTimeFn` binary verifier `V x w`. -/
theorem concreteNP_iff_coreVerifier (L : Word → Bool) :
    ConcreteNP L ↔
      ∃ (V : Word → Word → Bool) (cw kw : Nat),
        CorePolyTimeFn (fun z => [V (fstWord z) (sndWord z)]) ∧
        ∀ x : Word, L x = true ↔
          ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧ V x w = true := by
  constructor
  · rintro ⟨prog, cw, kw, ct, kt, hcl, hcore, hhalt, hspec⟩
    let V : Word → Word → Bool := fun x w =>
      decide (w.length ≤ cw * (x.length + 1) ^ kw) &&
        match evalExpr (ct * (x.length + 1) ^ kt) [x, w] prog with
        | some ([true], _) => true
        | _ => false
    have hV_eq : ∀ x w, w.length ≤ cw * (x.length + 1) ^ kw →
        ∃ r, evalExpr (ct * (x.length + 1) ^ kt) [x, w] prog = some ([V x w], r) := by
      intro x w hw
      obtain ⟨b, r, hr⟩ := hhalt x w hw
      refine ⟨r, ?_⟩
      have hVb : V x w = b := by
        simp only [V, hw, decide_true, Bool.true_and, hr]
        cases b <;> rfl
      rw [hVb]; exact hr
    have hcond : CorePolyTimeFn
        (fun z => [decide ((sndWord z).length ≤ (List.replicate (cw * ((fstWord z).length + 1) ^ kw) true).length)]) :=
      core_lenLe core_snd (core_comp (core_polyBudget cw kw) core_fst)
    rcases hcond with ⟨wcond⟩
    let fullProg : WordExpr :=
      .ite wcond.prog (.letE (.sndE (.var 0)) (.letE (.fstE (.var 1)) prog)) (.const [false])
    have hcl_full : IsClosed 1 fullProg = true := by
      have hcl3 : IsClosed 3 prog = true := isClosed_mono (by decide) hcl
      simp [fullProg, IsClosed, wcond.closed, hcl3]
    have hcore_full : IsCoreWordExpr fullProg = true := by
      simp [fullProg, IsCoreWordExpr, wcond.core, hcore]
    let D := max wcond.deg (max kt 1)
    let C := wcond.coeff + ct + 10
    have hVcore : CorePolyTimeFn (fun z => [V (fstWord z) (sndWord z)]) := by
      refine ⟨⟨⟨fullProg, hcl_full, C, D, fun z => ?_⟩, hcore_full⟩⟩
      have hn : 1 ≤ z.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (z.length + 1) ^ D := Nat.pow_pos hn
      have hz_le : z.length + 1 ≤ (z.length + 1) ^ D := by
        simpa using Nat.pow_le_pow_right hn (le_trans (le_max_right kt 1) (le_max_right wcond.deg _))
      have hwc_le : wcond.coeff * (z.length + 1) ^ wcond.deg ≤
          wcond.coeff * (z.length + 1) ^ D :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _))
      have hfst_le : (fstWord z).length ≤ z.length := fstWord_length_le z
      have hct_le : ct * ((fstWord z).length + 1) ^ kt ≤ ct * (z.length + 1) ^ D :=
        Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left (by omega) kt)
          (Nat.pow_le_pow_right hn (le_trans (le_max_left kt 1) (le_max_right wcond.deg _))))
      have hC_eq : C * (z.length + 1) ^ D =
          wcond.coeff * (z.length + 1) ^ D + ct * (z.length + 1) ^ D + 10 * (z.length + 1) ^ D := by
        dsimp only [C]; ring
      set B := C * (z.length + 1) ^ D
      have hB_pos : 1 ≤ B := by dsimp only [B]; omega
      obtain ⟨r₀, hr₀⟩ := wcond.spec z
      have hwc_lt : wcond.coeff * (z.length + 1) ^ wcond.deg ≤ B - 1 := by dsimp only [B]; omega
      have hcond_ev := evalExpr_mono hwc_lt hr₀
      have hrem_c : B - 1 - wcond.coeff * (z.length + 1) ^ wcond.deg ≤
          r₀ + (B - 1 - wcond.coeff * (z.length + 1) ^ wcond.deg) := by omega
      have hmin_c : min (r₀ + (B - 1 - wcond.coeff * (z.length + 1) ^ wcond.deg)) (B - 1) =
          r₀ + (B - 1 - wcond.coeff * (z.length + 1) ^ wcond.deg) :=
        Nat.min_eq_left (evalExpr_rem_le hcond_ev)
      by_cases hw : (sndWord z).length ≤ cw * ((fstWord z).length + 1) ^ kw
      · obtain ⟨rp, hrp⟩ := hV_eq (fstWord z) (sndWord z) hw
        have hstep1 : ∃ r1,
            evalExpr (B - 1) [z] wcond.prog = some ([true], r1) ∧
              ct * ((fstWord z).length + 1) ^ kt + 4 * z.length + 8 ≤ r1 := by
          refine ⟨r₀ + (B - 1 - wcond.coeff * (z.length + 1) ^ wcond.deg), ?_, ?_⟩
          · simpa [hw] using hcond_ev
          · dsimp only [B]; omega
        obtain ⟨r1, hr1, hr1_ge⟩ := hstep1
        have hmin1 : min r1 (B - 1) = r1 := Nat.min_eq_left (evalExpr_rem_le hr1)
        have hB_succ : B = (B - 1) + 1 := by omega
        have hr1_pos : r1 = (r1 - 1) + 1 := by omega
        have hsnd_ev : evalExpr (r1 - 1) [z] (.sndE (.var 0)) =
            some (sndWord z, r1 - 3 - z.length - (z.length + 1)) := by
          cases hr1a : r1 - 1 with
          | zero => omega
          | succ r1' =>
              cases hr1b : r1' with
              | zero => omega
              | succ r1'' =>
                  simp only [evalExpr, List.getElem?_cons_zero, Option.getD_some,
                    show z.length ≤ r1'' by omega, ↓reduceIte,
                    show z.length < r1'' - z.length by omega]
                  congr 1; congr 1; omega
        set r2 := r1 - 3 - z.length - (z.length + 1)
        have hmin2 : min r2 (r1 - 1) = r2 := by dsimp only [r2]; omega
        have hfst_ev : evalExpr (r2 - 1) [sndWord z, z] (.fstE (.var 1)) =
            some (fstWord z, r2 - 3 - z.length - (z.length + 1)) := by
          cases hr2a : r2 - 1 with
          | zero => omega
          | succ r2' =>
              cases hr2b : r2' with
              | zero => omega
              | succ r2'' =>
                  simp only [evalExpr, List.getElem?_cons_succ, List.getElem?_cons_zero,
                    Option.getD_some, show z.length ≤ r2'' by omega, ↓reduceIte,
                    show z.length < r2'' - z.length by omega]
                  congr 1; congr 1; omega
        set r3 := r2 - 3 - z.length - (z.length + 1)
        have hmin3 : min r3 (r2 - 1) = r3 := by dsimp only [r3]; omega
        have hct_le_r3 : ct * ((fstWord z).length + 1) ^ kt ≤ r3 := by
          dsimp only [r3, r2]; omega
        have hprog_ev : evalExpr r3 [fstWord z, sndWord z, z] prog =
            some ([V (fstWord z) (sndWord z)], rp + (r3 - ct * ((fstWord z).length + 1) ^ kt)) := by
          rw [evalExpr_take_congr r3 2 [fstWord z, sndWord z, z] [fstWord z, sndWord z] prog hcl rfl]
          exact evalExpr_mono hct_le_r3 hrp
        refine ⟨rp + (r3 - ct * ((fstWord z).length + 1) ^ kt), ?_⟩
        rw [hB_succ]
        simp only [fullProg, evalExpr, hr1, List.head?_cons, beq_self_eq_true, ↓reduceIte, hmin1]
        rw [hr1_pos]
        simp only [evalExpr, hsnd_ev, hmin2]
        rw [show r2 = (r2 - 1) + 1 by dsimp only [r2]; omega]
        simp only [evalExpr, hfst_ev, hmin3, hprog_ev]
      · have hVfalse : V (fstWord z) (sndWord z) = false := by simp [V, hw]
        rw [hVfalse]
        have hB_succ : B = (B - 1) + 1 := by omega
        set r1 := r₀ + (B - 1 - wcond.coeff * (z.length + 1) ^ wcond.deg)
        have hr1 : evalExpr (B - 1) [z] wcond.prog = some ([false], r1) := by
          simpa [hw] using hcond_ev
        have hmin1 : min r1 (B - 1) = r1 := Nat.min_eq_left (evalExpr_rem_le hr1)
        have hr1_ge : 2 ≤ r1 := by dsimp only [r1, B]; omega
        refine ⟨r1 - 1 - 1, ?_⟩
        rw [hB_succ]
        simp only [fullProg, evalExpr, hr1, List.head?_cons, show (some false == some true) = false from rfl,
          Bool.false_eq_true, ↓reduceIte, hmin1]
        rw [show r1 = (r1 - 1) + 1 by omega]
        simp [evalExpr, show 1 ≤ r1 - 1 by omega]
    refine ⟨V, cw, kw, hVcore, fun x => ?_⟩
    rw [hspec x]
    constructor
    · rintro ⟨w, hw, r, hr⟩
      refine ⟨w, hw, ?_⟩
      simp [V, hw, hr]
    · rintro ⟨w, hw, hV⟩
      obtain ⟨r, hr⟩ := hV_eq x w hw
      rw [hV] at hr
      exact ⟨w, hw, r, hr⟩
  · rintro ⟨V, cw, kw, ⟨wv⟩, hspec⟩
    let prog : WordExpr := .letE (.pairE (.var 0) (.var 1)) wv.prog
    have hcl : IsClosed 2 prog = true := by
      simp only [prog, IsClosed, Bool.and_eq_true]
      exact ⟨⟨by decide, by decide⟩, isClosed_mono (by decide) wv.closed⟩
    have hcore : IsCoreWordExpr prog = true := by
      simp [prog, IsCoreWordExpr, wv.core]
    let K := cw + 4
    let D := (kw + 1) * wv.deg + kw + 1
    let C := wv.coeff * K ^ wv.deg + 4 * cw + 12
    have heval : ∀ (x w : Word), w.length ≤ cw * (x.length + 1) ^ kw →
        ∃ r, evalExpr (C * (x.length + 1) ^ D) [x, w] prog = some ([V x w], r) := by
      intro x w hw
      have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
      have h1_kw : 1 ≤ (x.length + 1) ^ kw := Nat.pow_pos hn
      have h1_D : 1 ≤ (x.length + 1) ^ D := Nat.pow_pos hn
      have h1_kw1 : (x.length + 1) ^ kw ≤ (x.length + 1) ^ (kw + 1) :=
        Nat.pow_le_pow_right hn (Nat.le_succ kw)
      have hx_le : x.length + 1 ≤ (x.length + 1) ^ (kw + 1) := by
        simpa using Nat.pow_le_pow_right hn (Nat.succ_pos kw)
      have hp_len : (pairWord x w).length + 1 ≤ K * (x.length + 1) ^ (kw + 1) := by
        rw [pairWord_length]; dsimp only [K]
        have : (cw + 4) * (x.length + 1) ^ (kw + 1) =
            cw * (x.length + 1) ^ (kw + 1) + 4 * (x.length + 1) ^ (kw + 1) := by ring
        have hcw_le : cw * (x.length + 1) ^ kw ≤ cw * (x.length + 1) ^ (kw + 1) :=
          Nat.mul_le_mul_left cw h1_kw1
        omega
      have hwv_le : wv.coeff * ((pairWord x w).length + 1) ^ wv.deg ≤
          wv.coeff * K ^ wv.deg * (x.length + 1) ^ D := by
        have hpow := Nat.pow_le_pow_left hp_len wv.deg
        rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
        have hD : (kw + 1) * wv.deg ≤ D := by dsimp only [D]; omega
        calc wv.coeff * ((pairWord x w).length + 1) ^ wv.deg
            ≤ wv.coeff * (K ^ wv.deg * (x.length + 1) ^ ((kw + 1) * wv.deg)) :=
              Nat.mul_le_mul_left _ hpow
          _ = wv.coeff * K ^ wv.deg * (x.length + 1) ^ ((kw + 1) * wv.deg) := by rw [Nat.mul_assoc]
          _ ≤ wv.coeff * K ^ wv.deg * (x.length + 1) ^ D :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn hD)
      have hkw_D : (x.length + 1) ^ kw ≤ (x.length + 1) ^ D :=
        Nat.pow_le_pow_right hn (by dsimp only [D]; omega)
      have hx_D : x.length + 1 ≤ (x.length + 1) ^ D :=
        by simpa using Nat.pow_le_pow_right hn (by dsimp only [D]; omega : 1 ≤ D)
      set B := C * (x.length + 1) ^ D
      have hB_ge : wv.coeff * ((pairWord x w).length + 1) ^ wv.deg + 4 * x.length + 4 * w.length + 10 ≤ B := by
        dsimp only [B, C]
        have hcw_D : cw * (x.length + 1) ^ kw ≤ cw * (x.length + 1) ^ D := Nat.mul_le_mul_left cw hkw_D
        have hmul : (wv.coeff * K ^ wv.deg + 4 * cw + 12) * (x.length + 1) ^ D =
            wv.coeff * K ^ wv.deg * (x.length + 1) ^ D + 4 * (cw * (x.length + 1) ^ D) +
            12 * (x.length + 1) ^ D := by ring
        omega
      obtain ⟨r₀, hr₀⟩ := wv.spec (pairWord x w)
      rw [fstWord_pairWord, sndWord_pairWord] at hr₀
      have hpair_ev : evalExpr (B - 1) [x, w] (.pairE (.var 0) (.var 1)) =
          some (pairWord x w,
            B - 1 - 1 - (x.length + 1) - (w.length + 1) - (2 * x.length + w.length + 1)) := by
        cases hB1 : B - 1 with
        | zero => omega
        | succ f1 =>
            cases hB2 : f1 with
            | zero => omega
            | succ f2 =>
                have hx_le_f2 : x.length ≤ f2 := by omega
                have hr1 : f2 - x.length = (f2 - x.length - 1) + 1 := by omega
                simp only [evalExpr, List.getElem?_cons_zero, Option.getD_some, hx_le_f2, ↓reduceIte,
                  show min (f2 - x.length) (f2 + 1) = f2 - x.length by omega]
                rw [hr1]
                simp only [evalExpr, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
                  show w.length ≤ f2 - x.length - 1 by omega, ↓reduceIte,
                  show 2 * x.length + w.length < f2 - x.length - 1 - w.length by omega]
                congr 1; congr 1; omega
      set r1 := B - 1 - 1 - (x.length + 1) - (w.length + 1) - (2 * x.length + w.length + 1)
      have hmin1 : min r1 (B - 1) = r1 := by dsimp only [r1]; omega
      have hle_r1 : wv.coeff * ((pairWord x w).length + 1) ^ wv.deg ≤ r1 := by dsimp only [r1]; omega
      have hbody := evalExpr_mono hle_r1 hr₀
      rw [← evalExpr_take_congr r1 1 (pairWord x w :: [x, w]) [pairWord x w] wv.prog wv.closed rfl] at hbody
      refine ⟨r₀ + (r1 - wv.coeff * ((pairWord x w).length + 1) ^ wv.deg), ?_⟩
      rw [show B = (B - 1) + 1 by omega]
      simp only [prog, evalExpr, hpair_ev, hmin1, hbody]
    refine ⟨prog, cw, kw, C, D, hcl, hcore, fun x w hw => ?_, fun x => ?_⟩
    · obtain ⟨r, hr⟩ := heval x w hw
      exact ⟨V x w, r, hr⟩
    · rw [hspec x]
      constructor
      · rintro ⟨w, hw, hV⟩
        obtain ⟨r, hr⟩ := heval x w hw
        rw [hV] at hr
        exact ⟨w, hw, r, hr⟩
      · rintro ⟨w, hw, r, hr⟩
        obtain ⟨r', hr'⟩ := heval x w hw
        have heq := evalExpr_eq_of_le hr hr'
        have hV : V x w = true := by injection heq with h; exact h.symm
        exact ⟨w, hw, hV⟩

/-- Every `ConcreteNP L` language belongs to `ClockedAlternationCore.InBM_NP L`. -/
theorem concreteNP_implies_clockedInBM_NP {L : Word → Bool} (h : ConcreteNP L) :
    PNP.ClockedAlternationCore.InBM_NP L := by
  obtain ⟨V, cw, kw, hVcore, hspec⟩ := (concreteNP_iff_coreVerifier L).mp h
  have hVP : PNP.ClockedAlternationCore.InBM_P (fun z => V (fstWord z) (sndWord z)) :=
    (concreteP_iff_clockedInBM_P _).mp ((concreteP_iff_corePolyTimeFn _).mpr hVcore)
  obtain ⟨p, ct, kt, hp⟩ := hVP
  refine ⟨p, cw, kw, ct, kt, fun x => ?_⟩
  rw [hspec x]
  refine exists_congr fun u => and_congr_right fun _ => ?_
  dsimp only
  have hbm : PNP.ClockedAlternationCore.bmTuple2 x u = pairWord x u := rfl
  rw [hbm, hp (pairWord x u)]
  dsimp only
  rw [fstWord_pairWord, sndWord_pairWord]
  simp

/-- Every `UniversalMachineNKt.InBM_NP L` language belongs to `ConcreteNP L`. -/
theorem universalInBM_NP_implies_concreteNP {L : Word → Bool}
    (h : PNP.UniversalMachineNKt.InBM_NP L) : ConcreteNP L := by
  obtain ⟨f, hf, hcorr⟩ := inBM_NP_cookLevin_reduction h
  rcases hf with ⟨wf⟩
  let V : Word → Word → Bool := fun x w => evalFormulaWord (f x) w == [true]
  have hVcore : CorePolyTimeFn (fun z => [V (fstWord z) (sndWord z)]) :=
    core_eq (core_evalFormulaWord (core_comp ⟨wf⟩ core_fst) core_snd) (core_const [true])
  refine (concreteNP_iff_coreVerifier L).mpr ⟨V, wf.coeff, wf.deg, hVcore, fun x => ?_⟩
  rw [hcorr x]
  constructor
  · intro hsat
    have hdec := hsat
    unfold PNP.SATCertificate.satWord at hdec
    cases hd : PNP.SATCertificate.decodeFormula (f x) with
    | none => simp [hd] at hdec
    | some pair =>
        rcases pair with ⟨n, φ⟩
        simp only [hd] at hdec
        have hfx : f x = PNP.SATCertificate.encodeFormula φ :=
          PNP.SATCertificate.decodeFormula_sound hd
        have hn_le : n ≤ (f x).length := by
          rw [hfx, PNP.SATCertificate.encodeFormula, List.length_append,
            PNP.SATCertificate.unary_length]; omega
        obtain ⟨α, hα⟩ := (PNP.FiniteSearch.sat_iff_satisfiable φ).mp hdec
        let w : Word := List.ofFn α
        have hw_len : w.length ≤ wf.coeff * (x.length + 1) ^ wf.deg :=
          le_trans (by simp [w, hn_le]) (wf.len_le x)
        have hα_w : ∀ i : Fin n, w.getD i.val false = α i := by
          intro i
          simp [w, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp : i.val < (List.ofFn α).length)]
        refine ⟨w, hw_len, ?_⟩
        simp only [V, hfx, evalFormulaWord_encodeFormula φ w α hα_w, hα, beq_self_eq_true]
  · rintro ⟨w, _, hV⟩
    by_contra hnsat
    have hfalse : PNP.SATCertificate.satWord (f x) = false := Bool.eq_false_iff.mpr hnsat
    have hev := evalFormulaWord_of_satWord_false hfalse w
    simp [V, hev] at hV

/-- Exact equivalence `ConcreteNP L ↔ ClockedAlternationCore.InBM_NP L`. -/
theorem concreteNP_iff_clockedInBM_NP (L : Word → Bool) :
    ConcreteNP L ↔ PNP.ClockedAlternationCore.InBM_NP L :=
  ⟨concreteNP_implies_clockedInBM_NP, fun h =>
    universalInBM_NP_implies_concreteNP
      ((PNP.KabanetsImpagliazzoPitVerifier.clocked_inBM_NP_iff_universal L).mp h)⟩

/-- Exact equivalence `ConcreteNP L ↔ UniversalMachineNKt.InBM_NP L`. -/
theorem concreteNP_iff_universalInBM_NP (L : Word → Bool) :
    ConcreteNP L ↔ PNP.UniversalMachineNKt.InBM_NP L :=
  (concreteNP_iff_clockedInBM_NP L).trans
    (PNP.KabanetsImpagliazzoPitVerifier.clocked_inBM_NP_iff_universal L)

/-- Every `ConcreteP` language belongs to `ConcreteNP`. -/
theorem concreteP_subset_concreteNP {L : Word → Bool} (h : ConcreteP L) : ConcreteNP L := by
  have hcore := (concreteP_iff_corePolyTimeFn L).mp h
  refine (concreteNP_iff_coreVerifier L).mpr ⟨fun x _ => L x, 0, 0, core_comp hcore core_fst, fun x => ?_⟩
  exact ⟨fun hx => ⟨[], by simp, hx⟩, fun ⟨_, _, hx⟩ => hx⟩

/-- Every `ConcreteE` language belongs to `ConcreteNE`. -/
theorem concreteE_subset_concreteNE {L : Word → Bool} (h : ConcreteE L) : ConcreteNE L := by
  obtain ⟨prog, c, d, hcl, hcore, hspec⟩ := h
  refine ⟨prog, 0, 0, c, d, isClosed_mono (by decide) hcl, hcore, fun x w _ => ?_, fun x => ?_⟩
  · obtain ⟨r, hr⟩ := hspec x
    rw [← evalExpr_take_congr _ 1 [x, w] [x] prog hcl rfl] at hr
    exact ⟨L x, r, hr⟩
  · constructor
    · intro hx
      obtain ⟨r, hr⟩ := hspec x
      rw [hx] at hr
      rw [← evalExpr_take_congr _ 1 [x, []] [x] prog hcl rfl] at hr
      exact ⟨[], by simp, r, hr⟩
    · rintro ⟨w, _, r, hr⟩
      obtain ⟨r0, hr0⟩ := hspec x
      rw [← evalExpr_take_congr _ 1 [x, w] [x] prog hcl rfl] at hr0
      have heq := evalExpr_eq_of_le hr hr0
      injection heq with hL; exact hL.symm

/-- Every `P`-printable language belongs to `ConcreteP`. -/
theorem isPPrintable_implies_concreteP {S : Word → Bool} (h : IsPPrintable S) : ConcreteP S := by
  obtain ⟨printFn, hprint, hspec⟩ := h
  have hmem : CorePolyTimeFn (fun x => [containsWordListW (printFn (List.replicate x.length true)) x]) :=
    core_containsWordListW (core_comp hprint (core_unaryOfLen core_id)) core_id
  refine (concreteP_iff_corePolyTimeFn S).mpr (hmem.of_eq fun x => ?_)
  have hdec := hspec x.length
  have hcont : containsWordListW (printFn (List.replicate x.length true)) x = (sliceOf S x.length).contains x := by
    have haux : ∀ (z q : Word), containsWordListW z q = (decodeWordList z).contains q := by
      intro z q
      have henc : encodeWordList (decodeWordList z) = encodeWordList (decodeWordList z) := rfl
      unfold containsWordListW anyWordListW
      have hfold : ∀ (ws : List Word) (b : Bool),
          ws.foldl (fun acc w => if acc == [true] then [true] else [w == q]) [b] =
            [b || ws.contains q] := by
        intro ws
        induction ws with
        | nil => intro b; cases b <;> rfl
        | cons w ws ih =>
            intro b
            cases b with
            | true =>
                simp only [List.foldl_cons, beq_self_eq_true, ↓reduceIte, Bool.true_or]
                simpa using ih true
            | false =>
                simp only [List.foldl_cons, show ([false] == [true]) = false from rfl,
                  Bool.false_eq_true, ↓reduceIte, List.contains_cons, Bool.false_or]
                have hbq : (w == q) = (q == w) := by
                  by_cases h : w = q <;> simp [h, Ne.symm]
                rw [hbq]; exact ih (q == w)
      rw [hfold (decodeWordList z) false]
      cases (decodeWordList z).contains q <;> rfl
    rw [haux, hdec]
  rw [hcont]
  congr 1
  cases hSx : S x with
  | true =>
      have hin : x ∈ sliceOf S x.length := (mem_sliceOf_iff S x.length x).mpr ⟨rfl, hSx⟩
      exact List.contains_iff_mem.mpr hin
  | false =>
      have hnotin : x ∉ sliceOf S x.length := fun hin => by
        have := ((mem_sliceOf_iff S x.length x).mp hin).2; rw [hSx] at this; cases this
      exact Bool.eq_false_iff.mpr (fun hc => hnotin (List.contains_iff_mem.mp hc))

/-- Every `P`-printable language is polynomially sparse (`IsSparseSlice`). -/
theorem isPPrintable_implies_isSparse {S : Word → Bool} (h : IsPPrintable S) : IsSparseSlice S := by
  obtain ⟨printFn, ⟨wp⟩, hspec⟩ := h
  refine ⟨wp.coeff * 2 ^ wp.deg, wp.deg, fun n => ?_⟩
  have hlen : census S n ≤ (printFn (List.replicate n true)).length := by
    unfold census
    rw [← hspec n]
    exact length_decodeWordList_le _
  have hwp := wp.len_le (List.replicate n true)
  rw [List.length_replicate] at hwp
  have hpow : (n + 1) ^ wp.deg ≤ 2 ^ wp.deg * n ^ wp.deg + 2 ^ wp.deg := by
    cases n with
    | zero =>
        have hpos : 1 ≤ 2 ^ wp.deg := Nat.one_le_pow wp.deg 2 (by decide)
        simp only [Nat.zero_add, one_pow]; omega
    | succ m =>
        have h2 : m + 1 + 1 ≤ 2 * (m + 1) := by omega
        have hp := Nat.pow_le_pow_left h2 wp.deg
        rw [Nat.mul_pow] at hp
        exact Nat.le_add_right_of_le hp
  calc census S n ≤ wp.coeff * (n + 1) ^ wp.deg := le_trans hlen hwp
    _ ≤ wp.coeff * (2 ^ wp.deg * n ^ wp.deg + 2 ^ wp.deg) := Nat.mul_le_mul_left _ hpow
    _ = wp.coeff * 2 ^ wp.deg * n ^ wp.deg + wp.coeff * 2 ^ wp.deg := by rw [Nat.mul_add, Nat.mul_assoc]

/-! ## Section 4: Flagship Theorem 1 — HIS 1985 Sparse-to-Tally Reduction Lemma -/

private def checkWitnessListW (V : Word → Word → Bool) (cw kw : Nat) (nU listW : Word) : Bool :=
  let st := (decodeWordList listW).foldl
    (fun acc item =>
      let ok := fstWord acc
      let hasPrev := fstWord (sndWord acc)
      let prev := sndWord (sndWord acc)
      let w := fstWord item
      let wit := sndWord item
      let itemOk := decide (w.length = nU.length) &&
        decide (wit.length ≤ cw * (nU.length + 1) ^ kw) &&
        V w wit &&
        (if hasPrev == [true] then wordLexLt prev w else true)
      if ok == [true] && itemOk then pairWord [true] (pairWord [true] w)
      else pairWord [false] (pairWord [true] prev))
    (pairWord [true] (pairWord [] []))
  fstWord st == [true]

private theorem checkWitnessListW_iff (V : Word → Word → Bool) (cw kw : Nat)
    (nU listW : Word) :
    checkWitnessListW V cw kw nU listW = true ↔
      (∀ item ∈ decodeWordList listW,
        (fstWord item).length = nU.length ∧
        (sndWord item).length ≤ cw * (nU.length + 1) ^ kw ∧
        V (fstWord item) (sndWord item) = true) ∧
      ((decodeWordList listW).map fstWord).Pairwise (fun a b => wordLexLt a b = true) := by
  let stepF : Word → Word → Word := fun acc item =>
    let ok := fstWord acc
    let hasPrev := fstWord (sndWord acc)
    let prev := sndWord (sndWord acc)
    let w := fstWord item
    let wit := sndWord item
    let itemOk := decide (w.length = nU.length) &&
      decide (wit.length ≤ cw * (nU.length + 1) ^ kw) &&
      V w wit &&
      (if hasPrev == [true] then wordLexLt prev w else true)
    if ok == [true] && itemOk then pairWord [true] (pairWord [true] w)
    else pairWord [false] (pairWord [true] prev)
  have hfalse_stay : ∀ (xs : List Word) (hp prev : Word),
      fstWord (xs.foldl stepF (pairWord [false] (pairWord hp prev))) = [false] := by
    intro xs
    induction xs with
    | nil => intro hp prev; simp
    | cons x xs ih =>
        intro hp prev
        simp only [List.foldl_cons, stepF, fstWord_pairWord, sndWord_pairWord,
          show ([false] == [true]) = false from rfl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
        exact ih [true] prev
  have hfold_ok : ∀ (xs : List Word) (hasPrev : Bool) (prev : Word),
      fstWord (xs.foldl stepF (pairWord [true] (pairWord (if hasPrev then [true] else []) prev))) = [true] ↔
        (∀ item ∈ xs,
          (fstWord item).length = nU.length ∧
          (sndWord item).length ≤ cw * (nU.length + 1) ^ kw ∧
          V (fstWord item) (sndWord item) = true) ∧
        (hasPrev = true → ∀ item ∈ xs, wordLexLt prev (fstWord item) = true) ∧
        (xs.map fstWord).Pairwise (fun a b => wordLexLt a b = true) := by
    intro xs
    induction xs with
    | nil =>
        intro hasPrev prev
        simp
    | cons x xs ih =>
        intro hasPrev prev
        simp only [List.foldl_cons]
        let cond1 : Bool := decide ((fstWord x).length = nU.length) &&
          decide ((sndWord x).length ≤ cw * (nU.length + 1) ^ kw) &&
          V (fstWord x) (sndWord x) &&
          (if hasPrev then wordLexLt prev (fstWord x) else true)
        have hstep_x : stepF (pairWord [true] (pairWord (if hasPrev then [true] else []) prev)) x =
            if cond1 then pairWord [true] (pairWord [true] (fstWord x))
            else pairWord [false] (pairWord [true] prev) := by
          dsimp only [stepF, cond1]
          rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
          cases hasPrev <;> simp
        rw [hstep_x]
        cases hc : cond1 with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, hfalse_stay]
            constructor
            · intro h; cases h
            · rintro ⟨hall, hprev, _⟩
              obtain ⟨hl, hw, hV⟩ := hall x (List.mem_cons_self ..)
              have hct : cond1 = true := by
                dsimp only [cond1]
                simp only [hl, hw, hV, decide_true, Bool.true_and]
                cases hp : hasPrev
                · rfl
                · exact hprev hp x (List.mem_cons_self ..)
              rw [hc] at hct; cases hct
        | true =>
            simp only [↓reduceIte]
            have hc' : (fstWord x).length = nU.length ∧
                (sndWord x).length ≤ cw * (nU.length + 1) ^ kw ∧
                V (fstWord x) (sndWord x) = true ∧
                (hasPrev = true → wordLexLt prev (fstWord x) = true) := by
              dsimp only [cond1] at hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              refine ⟨hc.1.1.1, hc.1.1.2, hc.1.2, fun hp => by simpa [hp] using hc.2⟩
            have hih := ih true (fstWord x)
            simp only [↓reduceIte, forall_const] at hih
            rw [hih]
            constructor
            · rintro ⟨hall_xs, hlt_xs, hpw_xs⟩
              refine ⟨fun item hi => ?_, fun hp item hi => ?_, ?_⟩
              · rcases List.mem_cons.mp hi with rfl | hi'
                · exact ⟨hc'.1, hc'.2.1, hc'.2.2.1⟩
                · exact hall_xs item hi'
              · rcases List.mem_cons.mp hi with rfl | hi'
                · exact hc'.2.2.2 hp
                · exact wordLexLt_trans (hc'.2.2.2 hp) (hlt_xs item hi')
              · simp only [List.map_cons, List.pairwise_cons]
                refine ⟨fun w hw => ?_, hpw_xs⟩
                rcases List.mem_map.mp hw with ⟨item, hi', rfl⟩
                exact hlt_xs item hi'
            · rintro ⟨hall, _, hpw⟩
              simp only [List.map_cons, List.pairwise_cons] at hpw
              refine ⟨fun item hi => hall item (List.mem_cons_of_mem _ hi),
                fun item hi => hpw.1 (fstWord item) (List.mem_map.mpr ⟨item, hi, rfl⟩), hpw.2⟩
  unfold checkWitnessListW
  rw [beq_iff_eq]
  have h0 := hfold_ok (decodeWordList listW) false []
  simp only [Bool.false_eq_true, ↓reduceIte, IsEmpty.forall_iff, true_and] at h0
  exact h0

private theorem core_checkWitnessListW {V : Word → Word → Bool} {cw kw : Nat}
    (hV : CorePolyTimeFn (fun z => [V (fstWord z) (sndWord z)]))
    {nFn listFn : Word → Word} (hn : CorePolyTimeFn nFn) (hlist : CorePolyTimeFn listFn) :
    CorePolyTimeFn (fun u => [checkWitnessListW V cw kw (nFn u) (listFn u)]) := by
  rcases hlist with ⟨wlist⟩
  let step : Word → Word → Word → Word := fun item acc u =>
    let ok := fstWord acc
    let hasPrev := fstWord (sndWord acc)
    let prev := sndWord (sndWord acc)
    let w := fstWord item
    let wit := sndWord item
    let itemOk := decide (w.length = (nFn u).length) &&
      decide (wit.length ≤ cw * ((nFn u).length + 1) ^ kw) &&
      V w wit &&
      (if hasPrev == [true] then wordLexLt prev w else true)
    if ok == [true] && itemOk then pairWord [true] (pairWord [true] w)
    else pairWord [false] (pairWord [true] prev)
  have hitem := core_fst
  have hacc := core_fst_of core_snd
  have hu := core_snd_of core_snd
  have hok := core_fst_of hacc
  have hhp := core_fst_of (core_snd_of hacc)
  have hprev := core_snd_of (core_snd_of hacc)
  have hw := core_fst_of hitem
  have hwit := core_snd_of hitem
  have hnu := core_comp hn hu
  have hbud := core_comp (core_polyBudget cw kw) hnu
  have hItemOk : CorePolyTimeFn (fun p =>
      [decide ((fstWord (fstWord p)).length = (nFn (sndWord (sndWord p))).length) &&
        decide ((sndWord (fstWord p)).length ≤ cw * ((nFn (sndWord (sndWord p))).length + 1) ^ kw) &&
        V (fstWord (fstWord p)) (sndWord (fstWord p)) &&
        (if fstWord (sndWord (fstWord (sndWord p))) == [true] then
          wordLexLt (sndWord (sndWord (fstWord (sndWord p)))) (fstWord (fstWord p)) else true)]) := by
    have h1 := core_lenEq hw hnu
    have h2 : CorePolyTimeFn (fun p =>
        [decide ((sndWord (fstWord p)).length ≤ cw * ((nFn (sndWord (sndWord p))).length + 1) ^ kw)]) :=
      (core_lenLe hwit hbud).of_eq fun p => by simp
    have h3 := core_comp hV hitem
    have h4 : CorePolyTimeFn (fun p =>
        [if fstWord (sndWord (fstWord (sndWord p))) == [true] then
          wordLexLt (sndWord (sndWord (fstWord (sndWord p)))) (fstWord (fstWord p)) else true]) :=
      (core_iteBool (core_eq hhp (core_const [true])) (core_wordLexLt hprev hw) (core_const [true])).of_eq
        fun p => by cases (fstWord (sndWord (fstWord (sndWord p))) == [true]) <;> rfl
    exact core_andBool (core_andBool (core_andBool h1 h2) h3) h4
  have hstep : CorePolyTimeFn
      (fun p => step (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_iteBool (core_andBool (core_eq hok (core_const [true])) hItemOk)
      (core_pair (core_const [true]) (core_pair (core_const [true]) hw))
      (core_pair (core_const [false]) (core_pair (core_const [true]) hprev))).of_eq fun _ => rfl
  have hfold := @core_foldWordList listFn (fun _ => pairWord [true] (pairWord [] [])) step
    ⟨wlist⟩ (core_const (pairWord [true] (pairWord [] []))) hstep
    (fun u _ acc => ∃ b hp prev, acc = pairWord [b] (pairWord hp prev) ∧
      hp.length ≤ 1 ∧ prev.length ≤ (listFn u).length)
    (wlist.coeff + 10) wlist.deg
    (fun _ => ⟨true, [], [], rfl, Nat.zero_le _, Nat.zero_le _⟩)
    (fun u rem acc hrem hp ⟨b, hpr, prev, hacc_eq, hhpr, hprev_le⟩ => by
      subst hacc_eq
      have h1 : 1 ≤ (u.length + 1) ^ wlist.deg := Nat.pow_pos (Nat.succ_pos _)
      have hwl := wlist.len_le u
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, List.length_singleton]
        rw [Nat.add_mul]; omega
      · dsimp only [step]
        rw [fstWord_pairWord, sndWord_pairWord, fstWord_pairWord, sndWord_pairWord]
        by_cases hcond :
            (([b] == [true]) &&
              (decide ((fstWord (fstWord rem)).length = (nFn u).length) &&
               decide ((sndWord (fstWord rem)).length ≤ cw * ((nFn u).length + 1) ^ kw) &&
               V (fstWord (fstWord rem)) (sndWord (fstWord rem)) &&
               if hpr == [true] then wordLexLt prev (fstWord (fstWord rem)) else true)) = true
        · simp only [hcond, ↓reduceIte]
          exact ⟨true, [true], fstWord (fstWord rem), rfl, le_refl 1,
            le_trans (fstWord_length_le (fstWord rem)) (le_trans (fstWord_length_le rem) hrem)⟩
        · simp only [hcond, ↓reduceIte]
          exact ⟨false, [true], prev, rfl, le_refl 1, hprev_le⟩)
    (fun u _ acc _ _ ⟨b, hpr, prev, hacc_eq, hhpr, hprev_le⟩ => by
      subst hacc_eq
      have h1 : 1 ≤ (u.length + 1) ^ wlist.deg := Nat.pow_pos (Nat.succ_pos _)
      have hwl := wlist.len_le u
      rw [pairWord_length, pairWord_length, List.length_singleton, Nat.add_mul]; omega)
  exact (core_eq (core_fst_of hfold) (core_const [true])).of_eq fun _ => rfl

private theorem encodeWordList_length_le_mul (ws : List Word) (B : Nat)
    (h : ∀ w ∈ ws, w.length ≤ B) :
    (encodeWordList ws).length ≤ ws.length * (2 * B + 1) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
      simp only [encodeWordList, pairWord_length, List.length_cons]
      have hw := h w (List.mem_cons_self ..)
      have hws := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
      have hmul : (ws.length + 1) * (2 * B + 1) = ws.length * (2 * B + 1) + (2 * B + 1) := by ring
      omega

private theorem exists_witness_list_length_bound {V : Word → Word → Bool} {cw kw n : Nat}
    {ws : List Word} (hmem : ∀ w ∈ ws, w.length = n ∧ ∃ wit, wit.length ≤ cw * (n + 1) ^ kw ∧ V w wit = true) :
    ∃ items : List Word,
      items.map fstWord = ws ∧
      (∀ item ∈ items,
        (fstWord item).length = n ∧
        (sndWord item).length ≤ cw * (n + 1) ^ kw ∧
        V (fstWord item) (sndWord item) = true) ∧
      (encodeWordList items).length ≤ ws.length * (4 * n + 2 * cw * (n + 1) ^ kw + 3) := by
  induction ws with
  | nil => exact ⟨[], rfl, fun _ h => (by cases h), by simp [encodeWordList]⟩
  | cons w ws ih =>
      obtain ⟨hw_len, wit, hwit_le, hVw⟩ := hmem w (List.mem_cons_self ..)
      obtain ⟨items, hmap, hall, hlen⟩ := ih (fun u hu => hmem u (List.mem_cons_of_mem _ hu))
      refine ⟨pairWord w wit :: items, by simp [hmap], fun item hi => ?_, ?_⟩
      · rcases List.mem_cons.mp hi with rfl | hi'
        · simp [hw_len, hwit_le, hVw]
        · exact hall item hi'
      · simp only [encodeWordList, pairWord_length, List.length_cons]
        have h2w : 2 * wit.length ≤ 2 * cw * (n + 1) ^ kw := by
          rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 2 hwit_le
        have hmul : (ws.length + 1) * (4 * n + 2 * cw * (n + 1) ^ kw + 3) =
            ws.length * (4 * n + 2 * cw * (n + 1) ^ kw + 3) + (4 * n + 2 * cw * (n + 1) ^ kw + 3) := by ring
        omega

/-- **HIS 1985 Lemma 3a (`censusTally_mem_NP`):**
For every language `S ∈ ConcreteNP`, the pure-tally census language `censusLang S` is a tally
language in `ConcreteNP`. -/
theorem censusTally_mem_NP {S : Word → Bool} (hS : ConcreteNP S) :
    IsTally (censusLang S) ∧ ConcreteNP (censusLang S) := by
  refine ⟨censusLang_isTally S, ?_⟩
  obtain ⟨V, cw, kw, hVcore, hVspec⟩ := (concreteNP_iff_coreVerifier S).mp hS
  let checkC : Word → Word → Bool := fun y listW =>
    let nk := natUnpair2Unary y
    let nU := fstWord nk
    let kU := sndWord nk
    isAllTrue y &&
      checkWitnessListW V cw kw nU listW &&
      (countWordListW listW == kU)
  have hnk := core_natUnpair2Unary core_fst
  have hnU := core_fst_of hnk
  have hkU := core_snd_of hnk
  have hcheckCore : CorePolyTimeFn (fun z => [checkC (fstWord z) (sndWord z)]) :=
    core_andBool
      (core_andBool (core_isAllTrue core_fst) (core_checkWitnessListW hVcore hnU core_snd))
      (core_eq (core_countWordListW core_snd) hkU)
  refine (concreteNP_iff_coreVerifier (censusLang S)).mpr ⟨checkC, 4 + 2 * cw + 3, kw + 2, hcheckCore, fun y => ?_⟩
  have hnp := natPair2_natUnpair2 y.length
  have hn_le : (natUnpair2 y.length).1 ≤ y.length :=
    Nat.le_trans (fst_le_natPair2 _ _) (le_of_eq hnp)
  have hk_le : (natUnpair2 y.length).2 ≤ y.length :=
    Nat.le_trans (snd_le_natPair2 _ _) (le_of_eq hnp)
  constructor
  · intro hy
    simp only [censusLang, Bool.and_eq_true, decide_eq_true_eq] at hy
    obtain ⟨hallT, hkle⟩ := hy
    set n := (natUnpair2 y.length).1
    set k := (natUnpair2 y.length).2
    let ws := (sliceOf S n).take k
    have hws_len : ws.length = k := by simp [ws, census] at hkle ⊢; exact hkle
    have hws_pw : ws.Pairwise (fun a b => wordLexLt a b = true) :=
      (sliceOf_pairwise_lexLt S n).sublist (List.take_sublist k _)
    have hws_mem : ∀ w ∈ ws, w.length = n ∧ ∃ wit, wit.length ≤ cw * (n + 1) ^ kw ∧ V w wit = true := by
      intro w hw
      obtain ⟨hl, hSw⟩ := (mem_sliceOf_iff S n w).mp (List.mem_of_mem_take hw)
      rw [← hl]
      exact ⟨rfl, (hVspec w).mp hSw⟩
    obtain ⟨items, hmap, hall_it, hlen_it⟩ := exists_witness_list_length_bound hws_mem
    refine ⟨encodeWordList items, ?_, ?_⟩
    · have h1 : 1 ≤ (y.length + 1) ^ kw := Nat.pow_pos (Nat.succ_pos y.length)
      have hpow_n : (n + 1) ^ kw ≤ (y.length + 1) ^ kw := Nat.pow_le_pow_left (by omega) kw
      have hitem_bd : 4 * n + 2 * cw * (n + 1) ^ kw + 3 ≤
          (4 + 2 * cw + 3) * (y.length + 1) ^ (kw + 1) := by
        have hyn : n ≤ (y.length + 1) ^ (kw + 1) :=
          le_trans hn_le (Nat.le_of_lt (by simpa using Nat.pow_le_pow_right (Nat.succ_pos y.length) (Nat.succ_pos kw)))
        have hkw1 : (y.length + 1) ^ kw ≤ (y.length + 1) ^ (kw + 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos y.length) (Nat.le_succ kw)
        have h1' : 1 ≤ (y.length + 1) ^ (kw + 1) := Nat.pow_pos (Nat.succ_pos y.length)
        have hcw_le : 2 * cw * (n + 1) ^ kw ≤ 2 * cw * (y.length + 1) ^ (kw + 1) :=
          Nat.mul_le_mul_left (2 * cw) (le_trans hpow_n hkw1)
        have hmul : (4 + 2 * cw + 3) * (y.length + 1) ^ (kw + 1) =
            4 * (y.length + 1) ^ (kw + 1) + 2 * cw * (y.length + 1) ^ (kw + 1) +
            3 * (y.length + 1) ^ (kw + 1) := by ring
        omega
      calc (encodeWordList items).length
          ≤ k * (4 * n + 2 * cw * (n + 1) ^ kw + 3) := by rwa [hws_len] at hlen_it
        _ ≤ (y.length + 1) * ((4 + 2 * cw + 3) * (y.length + 1) ^ (kw + 1)) :=
            Nat.mul_le_mul (by omega) hitem_bd
        _ = (4 + 2 * cw + 3) * (y.length + 1) ^ (kw + 2) := by ring
    · simp only [checkC, natUnpair2Unary, fstWord_pairWord, sndWord_pairWord, hallT, Bool.true_and,
        Bool.and_eq_true, beq_iff_eq, countWordListW_eq, decodeWordList_encodeWordList]
      refine ⟨(checkWitnessListW_iff V cw kw _ _).mpr ?_, ?_⟩
      · simp only [decodeWordList_encodeWordList, List.length_replicate, hmap]
        exact ⟨hall_it, hws_pw⟩
      · have hlen_items : items.length = k := by
          have := congrArg List.length hmap; simp only [List.length_map, hws_len] at this; exact this
        rw [hlen_items]; rfl
  · rintro ⟨listW, _, hchk⟩
    simp only [checkC, natUnpair2Unary, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      beq_iff_eq, countWordListW_eq] at hchk
    obtain ⟨⟨hallT, hlist_ok⟩, hcnt⟩ := hchk
    obtain ⟨hall_it, hpw⟩ := (checkWitnessListW_iff V cw kw _ _).mp hlist_ok
    simp only [List.length_replicate] at hall_it
    have hlen_dec : (decodeWordList listW).length = (natUnpair2 y.length).2 := by
      have := congrArg List.length hcnt; simpa [unaryWord] using this
    let ws := (decodeWordList listW).map fstWord
    have hws_mem : ∀ w ∈ ws, w.length = (natUnpair2 y.length).1 ∧ S w = true := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨item, hi, rfl⟩
      obtain ⟨hl, hwit, hV⟩ := hall_it item hi
      rw [← hl] at hwit
      exact ⟨hl, (hVspec _).mpr ⟨sndWord item, hwit, hV⟩⟩
    have hkle : (natUnpair2 y.length).2 ≤ census S (natUnpair2 y.length).1 := by
      have := nodup_length_le_census (pairwise_lexLt_nodup hpw) hws_mem
      simpa [ws, hlen_dec] using this
    simp [censusLang, hallT, hkle]

/-- **HIS 1985 Lemma 3b (`tallyBitLang_mem_NP`):**
For every language `S ∈ ConcreteNP`, the pure-tally index-bit language `tallyBitLang S` is a
tally language in `ConcreteNP`. -/
theorem tallyBitLang_mem_NP {S : Word → Bool} (hS : ConcreteNP S) :
    IsTally (tallyBitLang S) ∧ ConcreteNP (tallyBitLang S) := by
  refine ⟨tallyBitLang_isTally S, ?_⟩
  obtain ⟨V, cw, kw, hVcore, hVspec⟩ := (concreteNP_iff_coreVerifier S).mp hS
  let checkB : Word → Word → Bool := fun y listW =>
    let t := natUnpair4Unary y
    let nU := fstWord (fstWord t)
    let cU := sndWord (fstWord t)
    let iU := fstWord (sndWord t)
    let jU := sndWord (sndWord t)
    isAllTrue y &&
      checkWitnessListW V cw kw nU listW &&
      (countWordListW listW == cU) &&
      decide ((true :: iU).length ≤ cU.length) &&
      getBitUnary (fstWord (getElemUnaryW listW iU)) jU
  have ht := core_natUnpair4Unary core_fst
  have hnU := core_fst_of (core_fst_of ht)
  have hcU := core_snd_of (core_fst_of ht)
  have hiU := core_fst_of (core_snd_of ht)
  have hjU := core_snd_of (core_snd_of ht)
  have hcheckCore : CorePolyTimeFn (fun z => [checkB (fstWord z) (sndWord z)]) :=
    core_andBool
      (core_andBool
        (core_andBool
          (core_andBool (core_isAllTrue core_fst) (core_checkWitnessListW hVcore hnU core_snd))
          (core_eq (core_countWordListW core_snd) hcU))
        (core_lenLe (core_consBit_of hiU true) hcU))
      (core_getBitUnary (core_fst_of (core_getElemUnaryW core_snd hiU)) hjU)
  refine (concreteNP_iff_coreVerifier (tallyBitLang S)).mpr ⟨checkB, 4 + 2 * cw + 3, kw + 2, hcheckCore, fun y => ?_⟩
  obtain ⟨hn_le, hc_le, _, _⟩ := natUnpair4_le y.length
  set t := natUnpair4 y.length
  set n := t.1
  set c := t.2.1
  set i := t.2.2.1
  set j := t.2.2.2
  have ht_eq : natPair4 n c i j = y.length := natPair4_natUnpair4 y.length
  constructor
  · intro hy
    have hallT : isAllTrue y = true := by
      simp only [tallyBitLang, Bool.and_eq_true] at hy; exact hy.1
    have hy_rep : y = List.replicate (natPair4 n c i j) true := by
      rw [ht_eq]; exact (isAllTrue_iff_replicate y).mp hallT
    rw [hy_rep] at hy
    obtain ⟨ws, hws_len, hws_pw, hws_mem, hic, hbit⟩ :=
      (tallyBitLang_iff_exists_witness S n c i j).mp hy
    have hws_wit : ∀ w ∈ ws, w.length = n ∧ ∃ wit, wit.length ≤ cw * (n + 1) ^ kw ∧ V w wit = true := by
      intro w hw
      obtain ⟨hl, hSw⟩ := hws_mem w hw
      rw [← hl]
      exact ⟨rfl, (hVspec w).mp hSw⟩
    obtain ⟨items, hmap, hall_it, hlen_it⟩ := exists_witness_list_length_bound hws_wit
    refine ⟨encodeWordList items, ?_, ?_⟩
    · have hpow_n : (n + 1) ^ kw ≤ (y.length + 1) ^ kw := Nat.pow_le_pow_left (by omega) kw
      have hitem_bd : 4 * n + 2 * cw * (n + 1) ^ kw + 3 ≤
          (4 + 2 * cw + 3) * (y.length + 1) ^ (kw + 1) := by
        have hyn : n ≤ (y.length + 1) ^ (kw + 1) :=
          le_trans hn_le (Nat.le_of_lt (by simpa using Nat.pow_le_pow_right (Nat.succ_pos y.length) (Nat.succ_pos kw)))
        have hkw1 : (y.length + 1) ^ kw ≤ (y.length + 1) ^ (kw + 1) :=
          Nat.pow_le_pow_right (Nat.succ_pos y.length) (Nat.le_succ kw)
        have h1' : 1 ≤ (y.length + 1) ^ (kw + 1) := Nat.pow_pos (Nat.succ_pos y.length)
        have hcw_le : 2 * cw * (n + 1) ^ kw ≤ 2 * cw * (y.length + 1) ^ (kw + 1) :=
          Nat.mul_le_mul_left (2 * cw) (le_trans hpow_n hkw1)
        have hmul : (4 + 2 * cw + 3) * (y.length + 1) ^ (kw + 1) =
            4 * (y.length + 1) ^ (kw + 1) + 2 * cw * (y.length + 1) ^ (kw + 1) +
            3 * (y.length + 1) ^ (kw + 1) := by ring
        omega
      calc (encodeWordList items).length
          ≤ c * (4 * n + 2 * cw * (n + 1) ^ kw + 3) := by rwa [hws_len] at hlen_it
        _ ≤ (y.length + 1) * ((4 + 2 * cw + 3) * (y.length + 1) ^ (kw + 1)) :=
            Nat.mul_le_mul (by omega) hitem_bd
        _ = (4 + 2 * cw + 3) * (y.length + 1) ^ (kw + 2) := by ring
    · have hlen_items : items.length = c := by
        have := congrArg List.length hmap; simp only [List.length_map, hws_len] at this; exact this
      have hi_it : i < items.length := by omega
      have hi_ws : i < ws.length := by omega
      have hget_eq : fstWord (getElemUnaryW (encodeWordList items) (List.replicate i true)) = ws[i] := by
        change fstWord (getElemUnaryW (encodeWordList items) (unaryWord i)) = ws[i]
        rw [getElemUnaryW_encodeWordList, getElem!_pos items i hi_it]
        have hm := congrArg (fun l => l[i]?) hmap
        rw [List.getElem?_map, List.getElem?_eq_getElem hi_it, List.getElem?_eq_getElem hi_ws] at hm
        exact Option.some.inj hm
      simp only [checkB, natUnpair4Unary_eq, fstWord_pairWord, sndWord_pairWord, hallT, Bool.true_and,
        Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, countWordListW_eq, decodeWordList_encodeWordList]
      refine ⟨⟨⟨(checkWitnessListW_iff V cw kw _ _).mpr ?_, ?_⟩, ?_⟩, ?_⟩
      · simp only [decodeWordList_encodeWordList, List.length_replicate, hmap]
        exact ⟨hall_it, hws_pw⟩
      · rw [hlen_items]; rfl
      · simp only [List.length_cons, List.length_replicate]; exact hic
      · rw [hget_eq, getBitUnary_iff, List.length_replicate]
        rw [List.getElem?_eq_getElem hi_ws, Option.bind_some] at hbit
        exact hbit
  · rintro ⟨listW, _, hchk⟩
    simp only [checkB, natUnpair4Unary_eq, fstWord_pairWord, sndWord_pairWord, Bool.and_eq_true,
      beq_iff_eq, decide_eq_true_eq, countWordListW_eq] at hchk
    obtain ⟨⟨⟨⟨hallT, hlist_ok⟩, hcnt⟩, hic_len⟩, hbit_u⟩ := hchk
    obtain ⟨hall_it, hpw⟩ := (checkWitnessListW_iff V cw kw _ _).mp hlist_ok
    simp only [List.length_replicate] at hall_it hic_len
    have hic : i < c := by
      simp only [List.length_cons, List.length_replicate] at hic_len; exact hic_len
    have hlen_dec : (decodeWordList listW).length = c := by
      have := congrArg List.length hcnt; simpa [unaryWord] using this
    let ws := (decodeWordList listW).map fstWord
    have hws_len : ws.length = c := by simp [ws, hlen_dec]
    have hws_mem : ∀ w ∈ ws, w.length = n ∧ S w = true := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨item, hi, rfl⟩
      obtain ⟨hl, hwit, hV⟩ := hall_it item hi
      rw [← hl] at hwit
      exact ⟨hl, (hVspec _).mpr ⟨sndWord item, hwit, hV⟩⟩
    have hdec_get : getElemUnaryW listW (List.replicate i true) =
        (let dec := decodeWordList listW; dec[i]!) := by
      have haux : ∀ (z : Word) (m : Nat),
          getElemUnaryW z (List.replicate m true) = (let dec := decodeWordList z; dec[m]!) := by
        intro z m
        induction m generalizing z with
        | zero =>
            simp only [List.replicate_zero, getElemUnaryW, List.length_nil, Nat.repeat]
            conv_rhs => rw [decodeWordList]
            split
            · rename_i hp; simp [hp]
            · rename_i hnp
              have hf : isPairWord z = false := Bool.eq_false_iff.mpr hnp
              simp [hf]; rfl
        | succ k ih =>
            have hstep : getElemUnaryW z (List.replicate (k + 1) true) =
                getElemUnaryW (PNP.OgiwaraWatanabePeqNPTheorem.tailWordListW z) (List.replicate k true) := by
              simp only [getElemUnaryW, List.length_replicate]
              rw [repeat_succ_inner_local]
            rw [hstep, ih]
            dsimp only
            by_cases hp : isPairWord z = true
            · have hdec : decodeWordList z = fstWord z :: decodeWordList (sndWord z) := by
                conv_lhs => rw [decodeWordList]; simp [hp]
              have htail : PNP.OgiwaraWatanabePeqNPTheorem.tailWordListW z = sndWord z := by
                simp [PNP.OgiwaraWatanabePeqNPTheorem.tailWordListW, hp]
              rw [htail, hdec]; rfl
            · have hf : isPairWord z = false := Bool.eq_false_iff.mpr hp
              have hdec : decodeWordList z = [] := by
                conv_lhs => rw [decodeWordList]; simp [hf]
              have htail : PNP.OgiwaraWatanabePeqNPTheorem.tailWordListW z = [] := by
                simp [PNP.OgiwaraWatanabePeqNPTheorem.tailWordListW, hf]
              have hnil : decodeWordList [] = [] := by
                rw [decodeWordList]
                have : isPairWord [] = false := by
                  simp only [isPairWord, beq_eq_false_iff_ne]
                  intro h0; have := congrArg List.length h0; rw [pairWord_length] at this; simp at this
                simp [this]
              rw [htail, hdec, hnil]; rfl
      exact haux listW i
    have hi_dec : i < (decodeWordList listW).length := by omega
    have hi_ws : i < ws.length := by omega
    have hws_i : ws[i] = fstWord (getElemUnaryW listW (List.replicate i true)) := by
      rw [hdec_get, getElem!_pos _ i hi_dec]; simp [ws]
    have hbit : (ws[i]?.bind fun w => w[j]?) = some true := by
      rw [List.getElem?_eq_getElem hi_ws, Option.bind_some, hws_i]
      simpa [List.length_replicate] using (getBitUnary_iff _ _).mp hbit_u
    have hy_rep : y = List.replicate (natPair4 n c i j) true := by
      rw [ht_eq]; exact (isAllTrue_iff_replicate y).mp hallT
    rw [hy_rep]
    exact (tallyBitLang_iff_exists_witness S n c i j).mpr ⟨ws, hws_len, hpw, hws_mem, hic, hbit⟩

/-- Exact-census prefix language `prefixLang S`: accepts `pairWord (pairWord 1^n 1^c) u` iff
`PrefixWithCensus S n c u` holds (classical Boolean indicator for arbitrary `c`). -/
noncomputable def prefixLang (S : Word → Bool) (x : Word) : Bool :=
  let nc := fstWord x
  let nU := fstWord nc
  let cU := sndWord nc
  let u := sndWord x
  isPairWord x && isPairWord nc && isAllTrue nU && isAllTrue cU &&
    @decide (PrefixWithCensus S nU.length cU.length u) (Classical.propDecidable _)

/-- **HIS 1985 Prefix-Tree `NP` Membership (`prefixWithCensus_mem_NP`):**
For every `S ∈ ConcreteNP`, `prefixLang S` belongs to `ConcreteNP`, and at exact census
`c = census S n`, `prefixLang S (pairWord (pairWord 1^n 1^c) u) = hasPrefixExt S n u`. -/
theorem prefixWithCensus_mem_NP {S : Word → Bool} (hS : ConcreteNP S) :
    ConcreteNP (prefixLang S) ∧
    ∀ (n : Nat) (u : Word),
      prefixLang S (pairWord (pairWord (List.replicate n true) (List.replicate (census S n) true)) u) =
        hasPrefixExt S n u := by
  obtain ⟨V, cw, kw, hVcore, hVspec⟩ := (concreteNP_iff_coreVerifier S).mp hS
  let checkP : Word → Word → Bool := fun x listW =>
    let nc := fstWord x
    let nU := fstWord nc
    let cU := sndWord nc
    let u := sndWord x
    isPairWord x && isPairWord nc && isAllTrue nU && isAllTrue cU &&
      checkWitnessListW V cw kw nU listW &&
      (countWordListW listW == cU) &&
      anyWordListW (fun item pref => isPrefix pref (fstWord item)) listW u
  have hnc := core_fst_of core_fst
  have hnU := core_fst_of hnc
  have hcU := core_snd_of hnc
  have hu := core_snd_of core_fst
  have hpreCore : CorePolyTimeFn (fun q => [isPrefix (sndWord q) (fstWord (fstWord q))]) :=
    core_isPrefix core_snd (core_fst_of core_fst)
  have hcheckCore : CorePolyTimeFn (fun z => [checkP (fstWord z) (sndWord z)]) :=
    core_andBool
      (core_andBool
        (core_andBool
          (core_andBool
            (core_andBool (core_andBool (core_isPairWord core_fst) (core_isPairWord hnc))
              (core_isAllTrue hnU))
            (core_isAllTrue hcU))
          (core_checkWitnessListW hVcore hnU core_snd))
        (core_eq (core_countWordListW core_snd) hcU))
      (core_anyWordListW core_snd hu hpreCore)
  have hnp : ConcreteNP (prefixLang S) := by
    refine (concreteNP_iff_coreVerifier (prefixLang S)).mpr ⟨checkP, 4 + 2 * cw + 3, kw + 2, hcheckCore, fun x => ?_⟩
    set nc := fstWord x
    set nU := fstWord nc
    set cU := sndWord nc
    set u := sndWord x
    have hn_le : nU.length ≤ x.length := le_trans (fstWord_length_le _) (fstWord_length_le _)
    have hc_le : cU.length ≤ x.length := le_trans (sndWord_length_le _) (fstWord_length_le _)
    constructor
    · intro hx
      simp only [prefixLang, Bool.and_eq_true, decide_eq_true_eq] at hx
      obtain ⟨⟨⟨⟨hp1, hp2⟩, ht1⟩, ht2⟩, ⟨ws, hws_len, hws_pw, hws_mem, w0, hw0_ws, hw0_pre⟩⟩ := hx
      have hws_wit : ∀ w ∈ ws, w.length = nU.length ∧
          ∃ wit, wit.length ≤ cw * (nU.length + 1) ^ kw ∧ V w wit = true := by
        intro w hw
        obtain ⟨hl, hSw⟩ := hws_mem w hw
        rw [← hl]
        exact ⟨rfl, (hVspec w).mp hSw⟩
      obtain ⟨items, hmap, hall_it, hlen_it⟩ := exists_witness_list_length_bound hws_wit
      refine ⟨encodeWordList items, ?_, ?_⟩
      · have hpow_n : (nU.length + 1) ^ kw ≤ (x.length + 1) ^ kw := Nat.pow_le_pow_left (by omega) kw
        have hitem_bd : 4 * nU.length + 2 * cw * (nU.length + 1) ^ kw + 3 ≤
            (4 + 2 * cw + 3) * (x.length + 1) ^ (kw + 1) := by
          have hyn : nU.length ≤ (x.length + 1) ^ (kw + 1) :=
            le_trans hn_le (Nat.le_of_lt
              (by simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.succ_pos kw)))
          have hkw1 : (x.length + 1) ^ kw ≤ (x.length + 1) ^ (kw + 1) :=
            Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_succ kw)
          have h1' : 1 ≤ (x.length + 1) ^ (kw + 1) := Nat.pow_pos (Nat.succ_pos x.length)
          have hcw_le : 2 * cw * (nU.length + 1) ^ kw ≤ 2 * cw * (x.length + 1) ^ (kw + 1) :=
            Nat.mul_le_mul_left (2 * cw) (le_trans hpow_n hkw1)
          have hmul : (4 + 2 * cw + 3) * (x.length + 1) ^ (kw + 1) =
              4 * (x.length + 1) ^ (kw + 1) + 2 * cw * (x.length + 1) ^ (kw + 1) +
              3 * (x.length + 1) ^ (kw + 1) := by ring
          omega
        calc (encodeWordList items).length
            ≤ cU.length * (4 * nU.length + 2 * cw * (nU.length + 1) ^ kw + 3) := by rwa [hws_len] at hlen_it
          _ ≤ (x.length + 1) * ((4 + 2 * cw + 3) * (x.length + 1) ^ (kw + 1)) :=
              Nat.mul_le_mul (by omega) hitem_bd
          _ = (4 + 2 * cw + 3) * (x.length + 1) ^ (kw + 2) := by ring
      · have hlen_items : items.length = cU.length := by
          have := congrArg List.length hmap; simp only [List.length_map, hws_len] at this; exact this
        have hcU_rep : unaryWord cU.length = cU := ((isAllTrue_iff_replicate cU).mp ht2).symm
        simp only [checkP, Bool.and_eq_true, beq_iff_eq, countWordListW_eq,
          decodeWordList_encodeWordList, anyWordListW_encodeWordList, List.any_eq_true]
        refine ⟨⟨⟨⟨⟨⟨hp1, hp2⟩, ht1⟩, ht2⟩, (checkWitnessListW_iff V cw kw _ _).mpr ?_⟩, ?_⟩, ?_⟩
        · simp only [decodeWordList_encodeWordList, hmap]; exact ⟨hall_it, hws_pw⟩
        · rw [hlen_items, hcU_rep]
        · rw [← hmap] at hw0_ws
          rcases List.mem_map.mp hw0_ws with ⟨it0, hit0, rfl⟩
          exact ⟨it0, hit0, hw0_pre⟩
    · rintro ⟨listW, _, hchk⟩
      simp only [checkP, Bool.and_eq_true, beq_iff_eq, countWordListW_eq] at hchk
      obtain ⟨⟨⟨⟨⟨⟨hp1, hp2⟩, ht1⟩, ht2⟩, hlist_ok⟩, hcnt⟩, hany⟩ := hchk
      obtain ⟨hall_it, hpw⟩ := (checkWitnessListW_iff V cw kw _ _).mp hlist_ok
      have hlen_dec : (decodeWordList listW).length = cU.length := by
        have := congrArg List.length hcnt; simpa [unaryWord] using this
      have hany_ex : ∃ item ∈ decodeWordList listW, isPrefix u (fstWord item) = true := by
        have haux : ∀ (z ctx : Word), anyWordListW (fun item pref => isPrefix pref (fstWord item)) z ctx =
            (decodeWordList z).any (fun item => isPrefix ctx (fstWord item)) := by
          intro z ctx
          unfold anyWordListW
          have hfold : ∀ (ws : List Word) (b : Bool),
              ws.foldl (fun acc w => if acc == [true] then [true] else [isPrefix ctx (fstWord w)]) [b] =
                [b || ws.any (fun item => isPrefix ctx (fstWord item))] := by
            intro ws
            induction ws with
            | nil => intro b; cases b <;> rfl
            | cons w ws ih =>
                intro b
                cases b with
                | true =>
                    simp only [List.foldl_cons, beq_self_eq_true, ↓reduceIte, Bool.true_or]
                    simpa using ih true
                | false =>
                    simp only [List.foldl_cons, show ([false] == [true]) = false from rfl,
                      Bool.false_eq_true, ↓reduceIte, List.any_cons, Bool.false_or]
                    exact ih (isPrefix ctx (fstWord w))
          rw [hfold (decodeWordList z) false]
          cases (decodeWordList z).any (fun item => isPrefix ctx (fstWord item)) <;> rfl
        rw [haux, List.any_eq_true] at hany; exact hany
      obtain ⟨it0, hit0, hpre0⟩ := hany_ex
      simp only [prefixLang, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨⟨hp1, hp2⟩, ht1⟩, ht2⟩, (decodeWordList listW).map fstWord,
        by simp [hlen_dec, cU, nc], hpw, fun w hw => ?_, fstWord it0,
        List.mem_map.mpr ⟨it0, hit0, rfl⟩, hpre0⟩
      rcases List.mem_map.mp hw with ⟨it, hit, rfl⟩
      obtain ⟨hl, hwit, hV⟩ := hall_it it hit
      rw [← hl] at hwit
      exact ⟨hl, (hVspec _).mpr ⟨sndWord it, hwit, hV⟩⟩
  refine ⟨hnp, fun n u => ?_⟩
  dsimp only [prefixLang]
  rw [isPairWord_pairWord, fstWord_pairWord, sndWord_pairWord, isPairWord_pairWord,
    fstWord_pairWord, sndWord_pairWord, isAllTrue_replicate, isAllTrue_replicate,
    List.length_replicate, List.length_replicate]
  simp only [Bool.true_and]
  have hiff := (prefixWithCensus_exact S n u).1.trans (hasPrefixExt_iff S n u).symm
  cases h : hasPrefixExt S n u with
  | true => exact @decide_eq_true _ (Classical.propDecidable _) (hiff.mpr h)
  | false =>
      exact @decide_eq_false _ (Classical.propDecidable _)
        (fun hp => by have := hiff.mp hp; rw [h] at this; cases this)

/-! ### Constructive `CorePolyTimeFn` Bit-by-Bit Sparse Reconstruction -/

private def findCensusW (cOracle : Word → Bool) (cap : Word → Word) (nU : Word) : Word :=
  (decodeWordList (rangeUnaryW (true :: cap nU))).foldl
    (fun acc kU => if cOracle (natPair2Unary nU kU) then kU else acc) []

private theorem findCensusW_eq (S : Word → Bool) (cap : Word → Word) (nU : Word)
    (hcap : census S nU.length ≤ (cap nU).length) :
    findCensusW (censusLang S) cap nU = List.replicate (census S nU.length) true := by
  unfold findCensusW
  rw [rangeUnaryW_eq, decodeWordList_encodeWordList, List.length_cons]
  have haux : ∀ m : Nat,
      ((List.range m).map unaryWord).foldl
        (fun acc kU => if censusLang S (natPair2Unary nU kU) then kU else acc) [] =
        List.replicate (min (m - 1) (census S nU.length)) true := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
        rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append,
          List.foldl_cons, List.foldl_nil, ih]
        have hnat : natPair2Unary nU (unaryWord k) =
            List.replicate (natPair2 nU.length k) true := by
          simp [natPair2Unary, unaryWord]
        rw [hnat]
        cases hc : censusLang S (List.replicate (natPair2 nU.length k) true) with
        | true =>
            have hk : k ≤ census S nU.length := (censusLang_mem_iff S nU.length k).mp hc
            simp only [↓reduceIte, unaryWord]
            congr 1; omega
        | false =>
            have hk : ¬(k ≤ census S nU.length) := fun hle => by
              have := (censusLang_mem_iff S nU.length k).mpr hle; rw [hc] at this; cases this
            simp only [Bool.false_eq_true, ↓reduceIte]
            congr 1; omega
  rw [haux ((cap nU).length + 1)]
  congr 1; omega

private theorem core_findCensusW {cOracle : Word → Bool} {cap : Word → Word}
    (hcO : CorePolyTimeFn (fun y => [cOracle y])) (hcap : CorePolyTimeFn cap) :
    CorePolyTimeFn (findCensusW cOracle cap) := by
  have hcap' : CorePolyTimeFn (fun u => true :: cap u) := core_consBit_of hcap true
  have hrng : CorePolyTimeFn (fun u => rangeUnaryW (true :: cap u)) := core_rangeUnaryW hcap'
  rcases hrng with ⟨wrng⟩
  have hkU := core_fst
  have hacc := core_fst_of core_snd
  have hnU := core_snd_of core_snd
  have hq := core_comp hcO (core_natPair2Unary hnU hkU)
  have hstep : CorePolyTimeFn (fun p =>
      if cOracle (natPair2Unary (sndWord (sndWord p)) (fstWord p)) then fstWord p else fstWord (sndWord p)) :=
    core_iteBool hq hkU hacc
  exact @core_foldWordList (fun u => rangeUnaryW (true :: cap u)) (fun _ => [])
    (fun kU acc nU => if cOracle (natPair2Unary nU kU) then kU else acc)
    ⟨wrng⟩ (core_const []) hstep
    (fun u _ acc => acc.length ≤ (rangeUnaryW (true :: cap u)).length) wrng.coeff wrng.deg
    (fun _ => Nat.zero_le _)
    (fun u rem acc hrem _ hacc_le => by
      refine ⟨le_trans hacc_le (wrng.len_le u), ?_⟩
      split
      · exact le_trans (fstWord_length_le rem) hrem
      · exact hacc_le)
    (fun u _ acc _ _ hacc_le => le_trans hacc_le (wrng.len_le u))

private def reconstructWordW (bOracle : Word → Bool) (nU cU iU : Word) : Word :=
  (decodeWordList (revWordListW (rangeUnaryW nU))).foldl
    (fun acc jU => bOracle (natPair4Unary nU cU iU jU) :: acc) []

private theorem reconstructWordW_eq (bOracle : Word → Bool) (nU cU iU : Word) :
    reconstructWordW bOracle nU cU iU =
      reconstructWordExec bOracle nU.length cU.length iU.length := by
  unfold reconstructWordW reconstructWordExec
  rw [rangeUnaryW_eq, revWordListW_encodeWordList, decodeWordList_encodeWordList]
  have haux : ∀ (ks : List Nat) (acc : Word),
      (ks.map unaryWord).reverse.foldl
        (fun a jU => bOracle (natPair4Unary nU cU iU jU) :: a) acc =
        (ks.map fun j => bOracle (List.replicate (natPair4 nU.length cU.length iU.length j) true)) ++ acc := by
    intro ks
    induction ks with
    | nil => intro acc; simp
    | cons k ks ih =>
        intro acc
        rw [List.map_cons, List.reverse_cons, List.foldl_append, List.foldl_cons,
          List.foldl_nil, ih, natPair4Unary_eq, unaryWord_length]
        rfl
  simpa using haux (List.range nU.length) []

private theorem core_reconstructWordW {bOracle : Word → Bool}
    (hbO : CorePolyTimeFn (fun y => [bOracle y])) :
    CorePolyTimeFn (fun p =>
      reconstructWordW bOracle (fstWord (sndWord p)) (sndWord (sndWord p)) (fstWord p)) := by
  have hiU := core_fst
  have hnU := core_fst_of core_snd
  have hcU := core_snd_of core_snd
  have hxs := core_revWordListW (core_rangeUnaryW hnU)
  have hjU := core_fst
  have hacc := core_fst_of core_snd
  have hp := core_snd_of core_snd
  have hq := core_comp hbO
    (core_natPair4Unary (core_comp hnU hp) (core_comp hcU hp) (core_comp hiU hp) hjU)
  have hstep : CorePolyTimeFn (fun q =>
      bOracle (natPair4Unary (fstWord (sndWord (sndWord (sndWord q))))
        (sndWord (sndWord (sndWord (sndWord q)))) (fstWord (sndWord (sndWord q))) (fstWord q)) ::
      fstWord (sndWord q)) :=
    (core_iteBool hq (core_consBit_of hacc true) (core_consBit_of hacc false)).of_eq fun q => by
      cases bOracle _ <;> rfl
  exact @core_foldWordList_add
    (fun p => revWordListW (rangeUnaryW (fstWord (sndWord p))))
    (fun _ => [])
    (fun jU acc p => bOracle (natPair4Unary (fstWord (sndWord p)) (sndWord (sndWord p)) (fstWord p) jU) :: acc)
    hxs (core_const []) hstep 1 0 (fun _ _ acc _ => by simp)

/-- **Constructive `P`-Printability from Sparse Tally Oracles (`isPPrintable_of_census_and_tallyBit_in_P`):**
If `S` is polynomially sparse and both `censusLang S` and `tallyBitLang S` belong to `ConcreteP`,
then `S` is `P`-printable via explicit bit-by-bit slice reconstruction. -/
theorem isPPrintable_of_census_and_tallyBit_in_P {S : Word → Bool}
    (hSp : IsSparseSlice S) (hC : ConcreteP (censusLang S)) (hB : ConcreteP (tallyBitLang S)) :
    IsPPrintable S := by
  obtain ⟨cs, ds, hbound⟩ := hSp
  have hcO := (concreteP_iff_corePolyTimeFn _).mp hC
  have hbO := (concreteP_iff_corePolyTimeFn _).mp hB
  let cap : Word → Word := fun nU => List.replicate (2 * cs * (nU.length + 1) ^ ds) true
  have hcapCore : CorePolyTimeFn cap := core_polyBudget (2 * cs) ds
  let cFn : Word → Word := findCensusW (censusLang S) cap
  have hcFnCore : CorePolyTimeFn cFn := core_findCensusW hcO hcapCore
  let printFn : Word → Word := fun nU =>
    mapWordListW (fun iU ctx => reconstructWordW (tallyBitLang S) (fstWord ctx) (sndWord ctx) iU)
      (rangeUnaryW (cFn nU)) (pairWord nU (cFn nU))
  have hprintCore : CorePolyTimeFn printFn :=
    core_mapWordListW (core_rangeUnaryW hcFnCore) (core_pair core_id hcFnCore)
      (core_reconstructWordW hbO) 1 1 fun nU iU _ => by
        rw [fstWord_pairWord, sndWord_pairWord, reconstructWordW_eq]
        simp only [reconstructWordExec, List.length_map, List.length_range, Nat.one_mul, Nat.pow_one]
        omega
  refine ⟨printFn, hprintCore, fun n => ?_⟩
  have hcap_ge : census S n ≤ (cap (List.replicate n true)).length := by
    simp only [cap, List.length_replicate]
    have h1 : 1 ≤ (n + 1) ^ ds := Nat.pow_pos (Nat.succ_pos n)
    have hp : n ^ ds ≤ (n + 1) ^ ds := Nat.pow_le_pow_left (Nat.le_succ n) ds
    have hbn := hbound n
    have hmul : 2 * cs * (n + 1) ^ ds = cs * (n + 1) ^ ds + cs * (n + 1) ^ ds := by ring
    have hc1 : cs * n ^ ds ≤ cs * (n + 1) ^ ds := Nat.mul_le_mul_left cs hp
    have hc2 : cs ≤ cs * (n + 1) ^ ds := Nat.le_mul_of_pos_right cs h1
    omega
  have hc_eq : cFn (List.replicate n true) = List.replicate (census S n) true := by
    simpa [List.length_replicate] using findCensusW_eq S cap (List.replicate n true)
      (by simpa [List.length_replicate] using hcap_ge)
  have hprint_eq : printFn (List.replicate n true) = encodeWordList (sliceOf S n) := by
    dsimp only [printFn]
    rw [hc_eq, rangeUnaryW_eq, List.length_replicate, mapWordListW_encodeWordList]
    congr 1
    rw [List.map_map]
    have hrec := reconstructSliceExec_eq_sliceOf S n (census S n) (le_refl _)
    unfold reconstructSliceExec at hrec
    rw [findCensusExec_eq_census S n (census S n) (le_refl _)] at hrec
    rw [← hrec]
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, fstWord_pairWord, sndWord_pairWord, reconstructWordW_eq,
      List.length_replicate, unaryWord_length]
  rw [hprint_eq, decodeWordList_encodeWordList]

/-- If `∀ T tally ∈ ConcreteNP, T ∈ ConcreteP`, then every sparse `S ∈ ConcreteNP` is
`P`-printable. -/
theorem his85_tally_collapse_implies_sparse_NP_pPrintable
    (hTally : ∀ T : Word → Bool, IsTally T → ConcreteNP T → ConcreteP T) :
    ∀ S : Word → Bool, IsSparseSlice S → ConcreteNP S → IsPPrintable S := by
  intro S hSp hNP
  obtain ⟨hCT, hCNP⟩ := censusTally_mem_NP hNP
  obtain ⟨hBT, hBNP⟩ := tallyBitLang_mem_NP hNP
  exact isPPrintable_of_census_and_tallyBit_in_P hSp (hTally _ hCT hCNP) (hTally _ hBT hBNP)

/-- **Flagship Theorem 1 (HIS 1985 Sparse-to-Tally Equivalence, `ConcreteP`/`ConcreteNP`):**
Every tally set in `NP` lies in `P` if and only if every polynomially sparse set in `NP`
lies in `P`. -/
theorem his85_tally_iff_sparse_in_NP_diff_P :
    (∀ T : Word → Bool, IsTally T → ConcreteNP T → ConcreteP T) ↔
      (∀ S : Word → Bool, IsSparseSlice S → ConcreteNP S → ConcreteP S) := by
  constructor
  · intro hTally S hSp hNP
    exact isPPrintable_implies_concreteP
      (his85_tally_collapse_implies_sparse_NP_pPrintable hTally S hSp hNP)
  · intro hSparse T hT hNP
    exact hSparse T (isTally_to_isSparse hT) hNP

/-- **Flagship Theorem 1 (`BinaryMachine` Transfer, `InBM_P`/`InBM_NP`):**
Unconditional HIS 1985 equivalence directly on the repository's physical clocked `BinaryMachine`
complexity classes `UniversalMachineNKt.InBM_NP` and `SecondOrderBoundedArith.InBM_P`. -/
theorem his85_tally_iff_sparse_inBM_NP_diff_P :
    (∀ T : Word → Bool, IsTally T → PNP.UniversalMachineNKt.InBM_NP T →
        PNP.SecondOrderBoundedArith.InBM_P T) ↔
      (∀ S : Word → Bool, IsSparseSlice S → PNP.UniversalMachineNKt.InBM_NP S →
        PNP.SecondOrderBoundedArith.InBM_P S) := by
  have hiff := his85_tally_iff_sparse_in_NP_diff_P
  constructor
  · intro hT S hSp hSNP
    exact (concreteP_iff_inBM_P S).mp
      (hiff.mp (fun T hTt hTNP => (concreteP_iff_inBM_P T).mpr
        (hT T hTt ((concreteNP_iff_universalInBM_NP T).mp hTNP)))
        S hSp ((concreteNP_iff_universalInBM_NP S).mpr hSNP))
  · intro hS T hTt hTNP
    exact hS T (isTally_to_isSparse hTt) hTNP

end PNP.HIS85SparseToTallyUpwardCore
