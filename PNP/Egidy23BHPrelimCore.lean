/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license; see LICENSE-APACHE / LICENSE-MIT.
-/
import PNP.BKM09OptimalAdviceAndNICCharTheorem
import PNP.PolyTimeTransducerBridge
import PNP.SecondOrderPHDefinability

/-!
# Boolean Hierarchy Preliminaries, `[KMT03]` Transfer Lemmas, & Dynamic Enumeration (`Egidy23` §2, §5)

Foundational constructions for formalizing Fabian Egidy, Christian Glaßer, and Martin Herold
(*Upward Translation of Optimal and P-Optimal Proof Systems in the Boolean Hierarchy over NP*,
MFCS 2023, `arXiv:2304.14702`, `doi:10.4230/LIPIcs.MFCS.2023.44`) without black boxes.

## Main Components

1. **Exact-Length Prefix-Free Tuples & Capped Arithmetic (`Section 1`):**
   Defines `encField`, `encTuple`, `encPair2`, `encPair3`, `encPair4`, `encPair6` with exact length
   `2 * (|u_1| + ... + |u_n| + n)`, prefix-free decoding, dyadic `Nat ↔ Word` bijection bounds,
   and `CorePolyTimeFn` capped unary exponentiation checking (`cappedCExpCheck`).
2. **Total Proof Systems, `[KMT03]` Props 2–6, Dynamic Prop 1, & `BKM09` Bridges (`Section 2`):**
   Formalizes `TotalPS`, `(p-)simulation`, `(p-)optimality`, bridges to `ClockedVerifierFor` and
   `AdviceFreePS`, `[KMT03]` Propositions 2–4 & Corollaries 3–5, `Prop 6` linear padding, universal
   enumeration `univEvalF`, `D_lang` (`DP`-complete), `coD_lang` (`coDP`-complete), and `allNTMReject`.
-/

namespace PNP.Egidy23BHPrelimCore

open PNP.OptimalProofSystems
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
open PNP.FK96InstanceAndKolmogorovModelCore
open PNP.BKM09AdviceAndSparseOracleProofCore
open PNP.BKM09OptimalAdviceAndNICCharTheorem
open PNP.PolyTimeTransducerBridge (corePolyTimeFn_iff_polyTimeBlockMap bmPolyTimeFn_iff_polyTimeBlockMap
  inBM_P_iff_corePolyTimeFn_singleton)
open PNP.SecondOrderPHHierarchy (InBM_SigmaP InBM_PiP altQuantSat allWordsOfLen
  mem_allWordsOfLen_iff inBM_P_iff_corePolyTimeFn core_boundedAll core_boundedAny core_take
  core_drop core_lenLe)

/-- Binary word (`List Bool`) used uniformly across proof systems and transducers. -/
abbrev Word := List Bool

/-! ## Section 1: Exact-Length Prefix-Free Tuples, Dyadic Bijection, & Capped Arithmetic -/

section CoreHelpers

/-- Constant empty word lies in `CorePolyTimeFn`. -/
theorem core_const_empty : CorePolyTimeFn (fun _ : Word => ([] : Word)) :=
  core_const []

/-- Extracting `List.headD x false` as a singleton word lies in `CorePolyTimeFn`. -/
theorem core_headD_bool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [List.headD (f x) false]) := by
  have h1 : CorePolyTimeFn (fun x =>
      if (List.head? [ (f x).isEmpty ] == some true) = true then [false]
      else match f x with | [] => [] | b :: _ => [b]) :=
    core_ite (core_comp core_isNil hf) (core_const [false]) (core_comp core_headBit hf)
  refine h1.of_eq fun x => ?_
  cases hfx : f x with
  | nil => simp
  | cons b bs => simp

/-- Boolean negation on singleton Boolean predicates preserves `CorePolyTimeFn`. -/
theorem core_not_pred {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!(p x)]) := by
  have h1 := core_ite hp (core_const [false]) (core_const [true])
  refine h1.of_eq fun x => ?_
  cases p x <;> rfl

/-- Boolean conjunction on singleton Boolean predicates preserves `CorePolyTimeFn`. -/
theorem core_and_pred {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) := by
  have h1 := core_ite hp hq (core_const [false])
  refine h1.of_eq fun x => ?_
  cases p x <;> cases q x <;> rfl

/-- Boolean disjunction on singleton Boolean predicates preserves `CorePolyTimeFn`. -/
theorem core_or_pred {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) := by
  have h1 := core_ite hp (core_const [true]) hq
  refine h1.of_eq fun x => ?_
  cases p x <;> cases q x <;> rfl

/-- Testing whether a word is empty as a singleton Boolean predicate in `CorePolyTimeFn`. -/
theorem core_isEmpty_pred {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).isEmpty]) :=
  core_comp core_isNil hf

/-- Conditional selection between two `CorePolyTimeFn` words using a `CorePolyTimeFn` predicate. -/
theorem core_cond_word {p : Word → Bool} {t f : Word → Word}
    (hp : CorePolyTimeFn (fun x => [p x])) (ht : CorePolyTimeFn t) (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => if p x then t x else f x) := by
  have h1 := core_ite hp ht hf
  refine h1.of_eq fun x => ?_
  cases p x <;> rfl

/-- Equality test between two `CorePolyTimeFn` functions as a Boolean predicate. -/
theorem core_eq_pred {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => [decide (f x = g x)]) := by
  refine (core_eq hf hg).of_eq fun x => ?_
  by_cases h : f x = g x <;> simp [h]

/-- Taking a fixed constant prefix of a `CorePolyTimeFn` word preserves `CorePolyTimeFn`. -/
theorem core_take_const (k : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).take k) := by
  have h1 := core_take hf (core_const (List.replicate k false))
  simpa only [List.length_replicate] using h1

/-- Dropping a fixed constant prefix of a `CorePolyTimeFn` word preserves `CorePolyTimeFn`. -/
theorem core_drop_const (k : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => (f x).drop k) := by
  have h1 := core_drop hf (core_const (List.replicate k false))
  simpa only [List.length_replicate] using h1

/-- Extracting the first element of `fstWord`/`sndWord` decomposition in `CorePolyTimeFn`. -/
theorem core_fst_comp {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => fstWord (f x)) := core_comp core_fst hf

/-- Extracting the second element of `fstWord`/`sndWord` decomposition in `CorePolyTimeFn`. -/
theorem core_snd_comp {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => sndWord (f x)) := core_comp core_snd hf

/-- Converting a `CorePolyTimeFn` singleton Boolean decider into a `BMDeciderWitness`. -/
noncomputable def bmDeciderWitnessOfCore {L : Word → Bool}
    (hL : CorePolyTimeFn (fun x => [L x])) : BMDeciderWitness L :=
  Classical.choice ((inBM_P_iff_corePolyTimeFn_singleton L).mpr hL)

end CoreHelpers

section TuplesAndCappedArithmetic

/-- Prefix-free encoding of a binary word as `2 * |u| + 2` bits: each payload bit `b` becomes
`[false, b]`, terminated by `[true, false]`. -/
def encField (u : Word) : Word :=
  u.flatMap (fun b => [false, b]) ++ [true, false]

/-- Exact length of `encField u`. -/
theorem encField_length (u : Word) : (encField u).length = 2 * u.length + 2 := by
  induction u with
  | nil => rfl
  | cons b us ih =>
      simp only [encField, List.flatMap_cons, List.cons_append, List.nil_append,
        List.length_cons, List.length_append] at ih ⊢
      omega

/-- Prefix-free encoding of an arbitrary list of binary words as concatenated `encField` frames. -/
def encTuple : List Word → Word
  | [] => []
  | u :: us => encField u ++ encTuple us

/-- Exact length formula `2 * (|u_1| + ... + |u_n| + n)` from `[Egidy23]` Section 2. -/
theorem encTuple_length (ws : List Word) :
    (encTuple ws).length = 2 * ((ws.map List.length).sum + ws.length) := by
  induction ws with
  | nil => rfl
  | cons u us ih =>
      simp only [encTuple, List.length_append, encField_length, List.map_cons, List.sum_cons,
        List.length_cons]
      rw [ih]
      omega

/-- Prefix-free 2-tuple encoding with length `2 * (|a| + |b| + 2)`. -/
def encPair2 (a b : Word) : Word := encField a ++ encField b

/-- Prefix-free 3-tuple encoding with length `2 * (|a| + |b| + |c| + 3)`. -/
def encPair3 (a b c : Word) : Word := encField a ++ encField b ++ encField c

/-- Prefix-free 4-tuple encoding with length `2 * (|a| + |b| + |c| + |d| + 4)`. -/
def encPair4 (a b c d : Word) : Word := encField a ++ encField b ++ encField c ++ encField d

/-- Prefix-free 6-tuple encoding with length `2 * (|a| + |b| + |c| + |d| + |e| + |f| + 6)`. -/
def encPair6 (a b c d e f : Word) : Word :=
  encField a ++ encField b ++ encField c ++ encField d ++ encField e ++ encField f

/-- Exact length of `encPair2`. -/
theorem encPair2_length (a b : Word) :
    (encPair2 a b).length = 2 * (a.length + b.length + 2) := by
  simp only [encPair2, List.length_append, encField_length]; omega

/-- Exact length of `encPair3`. -/
theorem encPair3_length (a b c : Word) :
    (encPair3 a b c).length = 2 * (a.length + b.length + c.length + 3) := by
  simp only [encPair3, List.length_append, encField_length]; omega

/-- Exact length of `encPair4`. -/
theorem encPair4_length (a b c d : Word) :
    (encPair4 a b c d).length = 2 * (a.length + b.length + c.length + d.length + 4) := by
  simp only [encPair4, List.length_append, encField_length]; omega

/-- Exact length of `encPair6`. -/
theorem encPair6_length (a b c d e f : Word) :
    (encPair6 a b c d e f).length =
      2 * (a.length + b.length + c.length + d.length + e.length + f.length + 6) := by
  simp only [encPair6, List.length_append, encField_length]; omega

/-- Structural decoder for a single leading `encField` frame. -/
def splitFieldAux : Word → Option (Word × Word)
  | false :: b :: rest =>
      match splitFieldAux rest with
      | some (u, rem) => some (b :: u, rem)
      | none => none
  | true :: false :: rest => some ([], rest)
  | _ => none

/-- Decoding an `encField u ++ rest` prefix always recovers `(u, rest)`. -/
theorem splitFieldAux_encField_append (u rest : Word) :
    splitFieldAux (encField u ++ rest) = some (u, rest) := by
  induction u with
  | nil => rfl
  | cons b us ih =>
      simp only [encField, List.flatMap_cons, List.cons_append, List.nil_append,
        splitFieldAux] at ih ⊢
      rw [ih]

/-- Exact characterization of `splitFieldAux`. -/
theorem splitFieldAux_eq_some_iff (w u rest : Word) :
    splitFieldAux w = some (u, rest) ↔ w = encField u ++ rest := by
  constructor
  · intro h
    match w with
    | [] => simp [splitFieldAux] at h
    | [false] => simp [splitFieldAux] at h
    | [true] => simp [splitFieldAux] at h
    | true :: true :: _ => simp [splitFieldAux] at h
    | true :: false :: r =>
        simp only [splitFieldAux, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
    | false :: b :: r =>
        simp only [splitFieldAux] at h
        cases hr : splitFieldAux r with
        | none => rw [hr] at h; cases h
        | some p =>
            rw [hr] at h
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have ih := (splitFieldAux_eq_some_iff r p.1 p.2).mp hr
            simp only [encField, List.flatMap_cons, List.cons_append, List.nil_append,
              List.append_assoc]
            simpa [encField, List.append_assoc] using congrArg (false :: b :: ·) ih
  · rintro rfl
    exact splitFieldAux_encField_append u rest

/-- Injectivity of `encField` followed by an arbitrary remainder. -/
theorem encField_append_inj {u₁ r₁ u₂ r₂ : Word} (h : encField u₁ ++ r₁ = encField u₂ ++ r₂) :
    u₁ = u₂ ∧ r₁ = r₂ := by
  have h1 := splitFieldAux_encField_append u₁ r₁
  rw [h, splitFieldAux_encField_append] at h1
  simp only [Option.some.injEq, Prod.mk.injEq] at h1
  exact ⟨h1.1.symm, h1.2.symm⟩

/-- Injectivity of `encField`. -/
theorem encField_inj {u₁ u₂ : Word} (h : encField u₁ = encField u₂) : u₁ = u₂ := by
  have h' : encField u₁ ++ [] = encField u₂ ++ [] := by simp [h]
  exact (encField_append_inj h').1

/-- Injectivity of `encPair2`. -/
theorem encPair2_inj {a₁ b₁ a₂ b₂ : Word} (h : encPair2 a₁ b₁ = encPair2 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  rcases encField_append_inj h with ⟨rfl, hr⟩
  exact ⟨rfl, encField_inj hr⟩

/-- Injectivity of `encPair3`. -/
theorem encPair3_inj {a₁ b₁ c₁ a₂ b₂ c₂ : Word} (h : encPair3 a₁ b₁ c₁ = encPair3 a₂ b₂ c₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ := by
  simp only [encPair3, List.append_assoc] at h
  rcases encField_append_inj h with ⟨rfl, hr1⟩
  rcases encField_append_inj hr1 with ⟨rfl, hr2⟩
  exact ⟨rfl, rfl, encField_inj hr2⟩

/-- Injectivity of `encPair4`. -/
theorem encPair4_inj {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : Word}
    (h : encPair4 a₁ b₁ c₁ d₁ = encPair4 a₂ b₂ c₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  simp only [encPair4, List.append_assoc] at h
  rcases encField_append_inj h with ⟨rfl, hr1⟩
  rcases encField_append_inj hr1 with ⟨rfl, hr2⟩
  rcases encField_append_inj hr2 with ⟨rfl, hr3⟩
  exact ⟨rfl, rfl, rfl, encField_inj hr3⟩

/-- Injectivity of `encPair6`. -/
theorem encPair6_inj {a₁ b₁ c₁ d₁ e₁ f₁ a₂ b₂ c₂ d₂ e₂ f₂ : Word}
    (h : encPair6 a₁ b₁ c₁ d₁ e₁ f₁ = encPair6 a₂ b₂ c₂ d₂ e₂ f₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ ∧ e₁ = e₂ ∧ f₁ = f₂ := by
  simp only [encPair6, List.append_assoc] at h
  rcases encField_append_inj h with ⟨rfl, hr1⟩
  rcases encField_append_inj hr1 with ⟨rfl, hr2⟩
  rcases encField_append_inj hr2 with ⟨rfl, hr3⟩
  rcases encField_append_inj hr3 with ⟨rfl, hr4⟩
  rcases encField_append_inj hr4 with ⟨rfl, hr5⟩
  exact ⟨rfl, rfl, rfl, rfl, rfl, encField_inj hr5⟩

-- `encField` agrees with a guarded left fold over the input bits followed by `[true, false]`.
private def encFieldStep (b : Bool) (acc u : Word) : Word :=
  if (acc ++ [false, b]).length ≤ (u ++ u).length then acc ++ [false, b] else acc

private theorem encFieldStep_flatMap (pref suf : Word) :
    List.foldl (fun a b => encFieldStep b a (pref ++ suf))
        (pref.flatMap (fun b => [false, b])) suf =
      (pref ++ suf).flatMap (fun b => [false, b]) := by
  induction suf generalizing pref with
  | nil => simp
  | cons b bs ih =>
      have hlen :
          (pref.flatMap (fun c => [false, c]) ++ [false, b]).length ≤
            ((pref ++ b :: bs) ++ (pref ++ b :: bs)).length := by
        have hfl : (pref.flatMap (fun c => [false, c])).length = 2 * pref.length := by
          induction pref with
          | nil => rfl
          | cons c cs ihc =>
              simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.length_cons]
                at ihc ⊢
              omega
        simp only [List.length_append, hfl, List.length_cons, List.length_nil]
        omega
      simp only [List.foldl_cons, encFieldStep, hlen, ↓reduceIte]
      have hflat : (pref ++ [b]).flatMap (fun c => [false, c]) =
          pref.flatMap (fun c => [false, c]) ++ [false, b] := by
        simp [List.flatMap_append]
      have hsplit : (pref ++ [b]) ++ bs = pref ++ b :: bs := by simp
      have hnext := ih (pref ++ [b])
      rw [hsplit, hflat] at hnext
      exact hnext

/-- `encField` composed with any `CorePolyTimeFn` lies in `CorePolyTimeFn`. -/
theorem core_encField {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => encField (f x)) := by
  have hfold : CorePolyTimeFn (fun u =>
      List.foldl (fun a b => encFieldStep b a u) ([] : Word) u) := by
    refine core_loopBits_bounded core_id core_const_empty ?_
      (fun u acc => acc.length ≤ (u ++ u).length) 2 1
      (fun _ => by simp) (fun u b acc hacc => ?_)
    · have hcond : CorePolyTimeFn (fun p =>
          if decide ((fstWord (sndWord p) ++ (false :: [List.headD (fstWord p) false])).length ≤
              (sndWord (sndWord p) ++ sndWord (sndWord p)).length)
          then fstWord (sndWord p) ++ (false :: [List.headD (fstWord p) false])
          else fstWord (sndWord p)) :=
        core_cond_word
          (core_lenLe
            (core_append (core_fst_comp core_snd)
              (core_comp (core_consBit false) (core_headD_bool core_fst)))
            (core_append (core_snd_comp core_snd) (core_snd_comp core_snd)))
          (core_append (core_fst_comp core_snd)
            (core_comp (core_consBit false) (core_headD_bool core_fst)))
          (core_fst_comp core_snd)
      refine hcond.of_eq fun p => ?_
      simp [encFieldStep]
    · constructor
      · simp only [List.length_append, Nat.pow_one] at hacc ⊢
        omega
      · simp only [encFieldStep]
        split_ifs with h
        · exact h
        · exact hacc
  have henc : CorePolyTimeFn (fun u => encField u) := by
    have h1 := core_append hfold (core_const [true, false])
    refine h1.of_eq fun u => ?_
    have hm := encFieldStep_flatMap [] u
    simp only [List.nil_append, List.flatMap_nil] at hm
    rw [hm]
    rfl
  exact core_comp henc hf

-- Deterministic 3-bit state transition for linear-pass prefix-free `encField` scanning:
-- `000` (pair start), `001` (payload bit), `010` (after `true`), `100` (done), `111` (error).
private def fieldModeStep (st : Word) (b : Bool) : Word :=
  if st = [false, false, false] then
    if b then [false, true, false] else [false, false, true]
  else if st = [false, false, true] then
    [false, false, false]
  else if st = [false, true, false] then
    if b then [true, true, true] else [true, false, false]
  else st

private theorem fieldModeStep_length {st : Word} (hst : st.length = 3) (b : Bool) :
    (fieldModeStep st b).length = 3 := by
  simp only [fieldModeStep]
  split_ifs <;> simp_all

private theorem core_fieldModeStep {stFn bFn : Word → Word}
    (hst : CorePolyTimeFn stFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun x => fieldModeStep (stFn x) (List.headD (bFn x) false)) := by
  have hbPred : CorePolyTimeFn (fun x => [List.headD (bFn x) false]) := core_headD_bool hb
  have h000 : CorePolyTimeFn (fun x => [decide (stFn x = [false, false, false])]) :=
    core_eq_pred hst (core_const [false, false, false])
  have h001 : CorePolyTimeFn (fun x => [decide (stFn x = [false, false, true])]) :=
    core_eq_pred hst (core_const [false, false, true])
  have h010 : CorePolyTimeFn (fun x => [decide (stFn x = [false, true, false])]) :=
    core_eq_pred hst (core_const [false, true, false])
  have hres :=
    core_cond_word h000
      (core_cond_word hbPred (core_const [false, true, false]) (core_const [false, false, true]))
      (core_cond_word h001 (core_const [false, false, false])
        (core_cond_word h010
          (core_cond_word hbPred (core_const [true, true, true]) (core_const [true, false, false]))
          hst))
  refine hres.of_eq fun x => ?_
  simp [fieldModeStep]

/-- Linear-pass Boolean validator checking whether `w` begins with a complete `encField` frame. -/
def fieldOkBool (w : Word) : Bool :=
  List.foldl (fun st b => fieldModeStep (st.take 3) b) [false, false, false] w == [true, false, false]

private theorem fieldOkBool_after_done (suf : Word) :
    List.foldl (fun st b => fieldModeStep (st.take 3) b) [true, false, false] suf =
      [true, false, false] := by
  induction suf with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.foldl_cons]
      have hs : fieldModeStep ([true, false, false].take 3) b = [true, false, false] := by
        cases b <;> decide
      rw [hs, ih]

private theorem fieldOkBool_after_err (suf : Word) :
    List.foldl (fun st b => fieldModeStep (st.take 3) b) [true, true, true] suf =
      [true, true, true] := by
  induction suf with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.foldl_cons]
      have hs : fieldModeStep ([true, true, true].take 3) b = [true, true, true] := by
        cases b <;> decide
      rw [hs, ih]

private theorem fieldOkBool_fold_aux (w : Word) :
    List.foldl (fun st b => fieldModeStep (st.take 3) b) [false, false, false] w = [true, false, false] ↔
      ∃ u rest, splitFieldAux w = some (u, rest) := by
  match w with
  | [] => simp [splitFieldAux]
  | [false] => simp [splitFieldAux, fieldModeStep]
  | [true] => simp [splitFieldAux, fieldModeStep]
  | true :: true :: r =>
      simp only [List.foldl_cons, splitFieldAux]
      have h1 : fieldModeStep ([false, false, false].take 3) true = [false, true, false] := by decide
      have h2 : fieldModeStep ([false, true, false].take 3) true = [true, true, true] := by decide
      rw [h1, h2, fieldOkBool_after_err]
      simp
  | true :: false :: r =>
      simp only [List.foldl_cons, splitFieldAux]
      have h1 : fieldModeStep ([false, false, false].take 3) true = [false, true, false] := by decide
      have h2 : fieldModeStep ([false, true, false].take 3) false = [true, false, false] := by decide
      rw [h1, h2, fieldOkBool_after_done]
      simp
  | false :: b :: r =>
      have h1 : fieldModeStep ([false, false, false].take 3) false = [false, false, true] := by decide
      have h2 : fieldModeStep ([false, false, true].take 3) b = [false, false, false] := by
        cases b <;> decide
      simp only [List.foldl_cons, h1, h2]
      have ih := fieldOkBool_fold_aux r
      rw [ih]
      simp only [splitFieldAux]
      cases splitFieldAux r with
      | none => simp
      | some p =>
          simp only [Option.some.injEq]
          exact ⟨fun _ => ⟨b :: p.1, p.2, rfl⟩, fun _ => ⟨p.1, p.2, rfl⟩⟩
termination_by w.length

/-- `fieldOkBool w = true` if and only if `w = encField u ++ rest` for some `(u, rest)`. -/
theorem fieldOkBool_eq_true_iff (w : Word) :
    fieldOkBool w = true ↔ ∃ u rest, w = encField u ++ rest := by
  unfold fieldOkBool
  rw [beq_iff_eq, fieldOkBool_fold_aux]
  constructor
  · rintro ⟨u, rest, h⟩
    exact ⟨u, rest, (splitFieldAux_eq_some_iff w u rest).mp h⟩
  · rintro ⟨u, rest, rfl⟩
    exact ⟨u, rest, splitFieldAux_encField_append u rest⟩

/-- `fieldOkBool` holds on any `encField u ++ rest`. -/
theorem fieldOkBool_encField_append (u rest : Word) :
    fieldOkBool (encField u ++ rest) = true :=
  (fieldOkBool_eq_true_iff _).mpr ⟨u, rest, rfl⟩

/-- `fieldOkBool` holds on any bare `encField u`. -/
theorem fieldOkBool_encField (u : Word) : fieldOkBool (encField u) = true := by
  simpa using fieldOkBool_encField_append u []
/-- `fieldOkBool` composed with any `CorePolyTimeFn` lies in `CorePolyTimeFn`. -/
theorem core_fieldOkBool {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [fieldOkBool (f x)]) := by
  have hfold : CorePolyTimeFn (fun w =>
      List.foldl (fun st b => fieldModeStep (st.take 3) b) [false, false, false] w) := by
    refine core_loopBits_bounded core_id (core_const [false, false, false]) ?_
      (fun _ st => st.length = 3) 3 0 (fun _ => rfl) (fun _ b st hst => ?_)
    · exact core_fieldModeStep (core_take_const 3 (core_fst_comp core_snd)) core_fst
    · have htake : st.take 3 = st := List.take_of_length_le (by omega)
      exact ⟨by simp [hst], by rw [htake]; exact fieldModeStep_length hst b⟩
  have hdec : CorePolyTimeFn (fun w =>
      [decide (List.foldl (fun st b => fieldModeStep (st.take 3) b) [false, false, false] w =
        [true, false, false])]) :=
    core_eq_pred hfold (core_const [true, false, false])
  have hpred : CorePolyTimeFn (fun w => [fieldOkBool w]) := by
    refine hdec.of_eq fun w => ?_
    simp [fieldOkBool, Bool.beq_eq_decide_eq]
  exact core_comp_pred hpred hf

-- Linear-pass step function for extracting the first `encField` payload word.
private def fieldValStep (b : Bool) (acc u : Word) : Word :=
  let st := acc.take 3
  let pay := acc.drop 3
  let st' := fieldModeStep st b
  let pay' := if st == [false, false, true] then pay ++ [b] else pay
  let nxt := st' ++ pay'
  if nxt.length ≤ (u ++ [false, false, false]).length then nxt else acc

/-- Extracting the first `encField` payload word (returning `[]` on invalid input). -/
def fieldVal (w : Word) : Word :=
  (List.foldl (fun acc b => fieldValStep b acc w) [false, false, false] w).drop 3

private theorem fieldVal_after_done (pay suf u : Word) :
    List.foldl (fun acc b => fieldValStep b acc u) ([true, false, false] ++ pay) suf =
      [true, false, false] ++ pay := by
  induction suf with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.foldl_cons]
      have hstep : fieldValStep b ([true, false, false] ++ pay) u = [true, false, false] ++ pay := by
        dsimp only [fieldValStep]
        have htake : ([true, false, false] ++ pay).take 3 = [true, false, false] := by simp
        have hdrop : ([true, false, false] ++ pay).drop 3 = pay := by simp
        have hm : fieldModeStep [true, false, false] b = [true, false, false] := by
          cases b <;> decide
        rw [htake, hdrop, hm]
        rw [show ([true, false, false] == [false, false, true]) = false by decide]
        simp only [Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> rfl
      rw [hstep, ih]

private theorem fieldVal_fold_encField (pref suf rest u : Word)
    (hlen : pref.length + 1 + suf.length ≤ u.length) :
    List.foldl (fun acc b => fieldValStep b acc u) ([false, false, false] ++ pref)
        (encField suf ++ rest) =
      [true, false, false] ++ (pref ++ suf) := by
  induction suf generalizing pref with
  | nil =>
      rw [show encField [] ++ rest = [true, false] ++ rest by rfl]
      simp only [List.cons_append, List.nil_append, List.foldl_cons]
      have h1 : fieldValStep true ([false, false, false] ++ pref) u =
          [false, true, false] ++ pref := by
        dsimp only [fieldValStep]
        have ht : ([false, false, false] ++ pref).take 3 = [false, false, false] := by simp
        have hd : ([false, false, false] ++ pref).drop 3 = pref := by simp
        have hm : fieldModeStep [false, false, false] true = [false, true, false] := by decide
        have hl : ([false, true, false] ++ pref).length ≤ (u ++ [false, false, false]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
        rw [ht, hd, hm]
        rw [show ([false, false, false] == [false, false, true]) = false by decide]
        simp only [Bool.false_eq_true, ↓reduceIte, hl]
      have h2 : fieldValStep false ([false, true, false] ++ pref) u =
          [true, false, false] ++ pref := by
        dsimp only [fieldValStep]
        have ht : ([false, true, false] ++ pref).take 3 = [false, true, false] := by simp
        have hd : ([false, true, false] ++ pref).drop 3 = pref := by simp
        have hm : fieldModeStep [false, true, false] false = [true, false, false] := by decide
        have hl : ([true, false, false] ++ pref).length ≤ (u ++ [false, false, false]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
        rw [ht, hd, hm]
        rw [show ([false, true, false] == [false, false, true]) = false by decide]
        simp only [Bool.false_eq_true, ↓reduceIte, hl]
      change List.foldl (fun acc b => fieldValStep b acc u)
          (fieldValStep false (fieldValStep true ([false, false, false] ++ pref) u) u) rest =
        [true, false, false] ++ (pref ++ [])
      rw [h1, h2, fieldVal_after_done, List.append_nil]
  | cons b bs ih =>
      rw [show encField (b :: bs) ++ rest = false :: b :: (encField bs ++ rest) by
        simp [encField, List.flatMap_cons, List.append_assoc]]
      simp only [List.foldl_cons]
      have h1 : fieldValStep false ([false, false, false] ++ pref) u =
          [false, false, true] ++ pref := by
        dsimp only [fieldValStep]
        have ht : ([false, false, false] ++ pref).take 3 = [false, false, false] := by simp
        have hd : ([false, false, false] ++ pref).drop 3 = pref := by simp
        have hm : fieldModeStep [false, false, false] false = [false, false, true] := by decide
        have hl : ([false, false, true] ++ pref).length ≤ (u ++ [false, false, false]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
        rw [ht, hd, hm]
        rw [show ([false, false, false] == [false, false, true]) = false by decide]
        simp only [Bool.false_eq_true, ↓reduceIte, hl]
      have h2 : fieldValStep b ([false, false, true] ++ pref) u =
          [false, false, false] ++ (pref ++ [b]) := by
        dsimp only [fieldValStep]
        have ht : ([false, false, true] ++ pref).take 3 = [false, false, true] := by simp
        have hd : ([false, false, true] ++ pref).drop 3 = pref := by simp
        have hm : fieldModeStep [false, false, true] b = [false, false, false] := by cases b <;> decide
        have hl : ([false, false, false] ++ (pref ++ [b])).length ≤
            (u ++ [false, false, false]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
        rw [ht, hd, hm]
        rw [show ([false, false, true] == [false, false, true]) = true by decide]
        simp only [↓reduceIte, hl]
      change List.foldl (fun acc b => fieldValStep b acc u)
          (fieldValStep b (fieldValStep false ([false, false, false] ++ pref) u) u)
          (encField bs ++ rest) = [true, false, false] ++ (pref ++ b :: bs)
      rw [h1, h2]
      have hlen' : (pref ++ [b]).length + 1 + bs.length ≤ u.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      have hnext := ih (pref ++ [b]) hlen'
      simpa [List.append_assoc] using hnext

/-- `fieldVal (encField u ++ rest) = u`. -/
theorem fieldVal_encField_append (u rest : Word) :
    fieldVal (encField u ++ rest) = u := by
  unfold fieldVal
  have hlen : ([] : Word).length + 1 + u.length ≤ (encField u ++ rest).length := by
    simp only [List.length_nil, List.length_append, encField_length]
    omega
  have h := fieldVal_fold_encField [] u rest (encField u ++ rest) hlen
  change (List.foldl (fun acc b => fieldValStep b acc (encField u ++ rest))
      ([false, false, false] ++ []) (encField u ++ rest)).drop 3 = u
  rw [h]
  simp

/-- `fieldVal (encField u) = u`. -/
theorem fieldVal_encField (u : Word) : fieldVal (encField u) = u := by
  simpa using fieldVal_encField_append u []

/-- `fieldVal` composed with any `CorePolyTimeFn` lies in `CorePolyTimeFn`. -/
theorem core_fieldVal {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => fieldVal (f x)) := by
  have hfold : CorePolyTimeFn (fun w =>
      List.foldl (fun acc b => fieldValStep b acc w) [false, false, false] w) := by
    refine core_loopBits_bounded core_id (core_const [false, false, false]) ?_
      (fun u acc => acc.length ≤ (u ++ [false, false, false]).length) 3 1
      (fun u => by simp) (fun u b acc hacc => ?_)
    · have hst := core_fieldModeStep (core_take_const 3 (core_fst_comp core_snd)) core_fst
      have hpay := core_cond_word
        (core_eq_pred (core_take_const 3 (core_fst_comp core_snd)) (core_const [false, false, true]))
        (core_append (core_drop_const 3 (core_fst_comp core_snd))
          (core_headD_bool core_fst))
        (core_drop_const 3 (core_fst_comp core_snd))
      have hnxt := core_append hst hpay
      have hcond := core_cond_word
        (core_lenLe hnxt (core_append (core_snd_comp core_snd) (core_const [false, false, false])))
        hnxt (core_fst_comp core_snd)
      refine hcond.of_eq fun p => ?_
      simp [fieldValStep, Bool.beq_eq_decide_eq]
    · constructor
      · simp only [List.length_append, List.length_cons, List.length_nil, Nat.pow_one] at hacc ⊢
        omega
      · dsimp only [fieldValStep]
        split_ifs <;> assumption
  exact core_comp (core_drop_const 3 hfold) hf

-- Linear-pass step function for extracting the remainder after the first `encField` frame.
private def fieldRemStep (b : Bool) (acc u : Word) : Word :=
  let st := acc.take 3
  let rem := acc.drop 3
  let st' := fieldModeStep st b
  let rem' := if st == [true, false, false] then rem ++ [b] else rem
  let nxt := st' ++ rem'
  if nxt.length ≤ (u ++ [false, false, false]).length then nxt else acc

/-- Extracting the remainder after the first `encField` frame. -/
def fieldRem (w : Word) : Word :=
  (List.foldl (fun acc b => fieldRemStep b acc w) [false, false, false] w).drop 3

private theorem fieldRem_after_done (pref suf u : Word)
    (hlen : pref.length + suf.length ≤ u.length) :
    List.foldl (fun acc b => fieldRemStep b acc u) ([true, false, false] ++ pref) suf =
      [true, false, false] ++ (pref ++ suf) := by
  induction suf generalizing pref with
  | nil => simp
  | cons b bs ih =>
      have hstep : fieldRemStep b ([true, false, false] ++ pref) u =
          [true, false, false] ++ (pref ++ [b]) := by
        dsimp only [fieldRemStep]
        have ht : ([true, false, false] ++ pref).take 3 = [true, false, false] := by simp
        have hd : ([true, false, false] ++ pref).drop 3 = pref := by simp
        have hm : fieldModeStep [true, false, false] b = [true, false, false] := by
          cases b <;> decide
        have hl : ([true, false, false] ++ (pref ++ [b])).length ≤
            (u ++ [false, false, false]).length := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega
        rw [ht, hd, hm]
        rw [show ([true, false, false] == [true, false, false]) = true by decide]
        simp only [↓reduceIte, hl]
      change List.foldl (fun acc b => fieldRemStep b acc u)
          (fieldRemStep b ([true, false, false] ++ pref) u) bs =
        [true, false, false] ++ (pref ++ b :: bs)
      rw [hstep]
      have hlen' : (pref ++ [b]).length + bs.length ≤ u.length := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢
        omega
      have hnext := ih (pref ++ [b]) hlen'
      simpa [List.append_assoc] using hnext

private theorem fieldRem_fold_encField (u_f rest u : Word)
    (hlen : rest.length ≤ u.length) :
    List.foldl (fun acc b => fieldRemStep b acc u) [false, false, false] (encField u_f ++ rest) =
      [true, false, false] ++ rest := by
  induction u_f with
  | nil =>
      simp only [encField, List.flatMap_nil, List.nil_append, List.cons_append, List.foldl_cons]
      have h1 : fieldRemStep true [false, false, false] u = [false, true, false] := by
        simp [fieldRemStep, fieldModeStep]
      have h2 : fieldRemStep false [false, true, false] u = [true, false, false] := by
        simp [fieldRemStep, fieldModeStep]
      rw [h1, h2]
      have h3 := fieldRem_after_done [] rest u (by simpa using hlen)
      simpa using h3
  | cons b bs ih =>
      simp only [encField, List.flatMap_cons, List.cons_append, List.nil_append, List.append_assoc,
        List.foldl_cons]
      have h1 : fieldRemStep false [false, false, false] u = [false, false, true] := by
        simp [fieldRemStep, fieldModeStep]
      have h2 : fieldRemStep b [false, false, true] u = [false, false, false] := by
        cases b <;> simp [fieldRemStep, fieldModeStep]
      rw [h1, h2]
      simpa [encField, List.append_assoc] using ih

/-- `fieldRem (encField u ++ rest) = rest`. -/
theorem fieldRem_encField_append (u rest : Word) :
    fieldRem (encField u ++ rest) = rest := by
  unfold fieldRem
  have hlen : rest.length ≤ (encField u ++ rest).length := by
    simp only [List.length_append]; omega
  rw [fieldRem_fold_encField u rest (encField u ++ rest) hlen]
  simp

/-- `fieldRem (encField u) = []`. -/
theorem fieldRem_encField (u : Word) : fieldRem (encField u) = [] := by
  simpa using fieldRem_encField_append u []

/-- `fieldRem` composed with any `CorePolyTimeFn` lies in `CorePolyTimeFn`. -/
theorem core_fieldRem {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => fieldRem (f x)) := by
  have hfold : CorePolyTimeFn (fun w =>
      List.foldl (fun acc b => fieldRemStep b acc w) [false, false, false] w) := by
    refine core_loopBits_bounded core_id (core_const [false, false, false]) ?_
      (fun u acc => acc.length ≤ (u ++ [false, false, false]).length) 3 1
      (fun u => by simp) (fun u b acc hacc => ?_)
    · have hst := core_fieldModeStep (core_take_const 3 (core_fst_comp core_snd)) core_fst
      have hrem := core_cond_word
        (core_eq_pred (core_take_const 3 (core_fst_comp core_snd)) (core_const [true, false, false]))
        (core_append (core_drop_const 3 (core_fst_comp core_snd))
          (core_headD_bool core_fst))
        (core_drop_const 3 (core_fst_comp core_snd))
      have hnxt := core_append hst hrem
      have hcond := core_cond_word
        (core_lenLe hnxt (core_append (core_snd_comp core_snd) (core_const [false, false, false])))
        hnxt (core_fst_comp core_snd)
      refine hcond.of_eq fun p => ?_
      simp [fieldRemStep, Bool.beq_eq_decide_eq]
    · constructor
      · simp only [List.length_append, List.length_cons, List.length_nil, Nat.pow_one] at hacc ⊢
        omega
      · dsimp only [fieldRemStep]
        split_ifs <;> assumption
  exact core_comp (core_drop_const 3 hfold) hf

/-- Prefix-free 2-tuple encoding preserves `CorePolyTimeFn`. -/
theorem core_encPair2 {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun x => encPair2 (f x) (g x)) :=
  core_append (core_encField hf) (core_encField hg)

/-- Prefix-free 3-tuple encoding preserves `CorePolyTimeFn`. -/
theorem core_encPair3 {f g h : Word → Word}
    (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) (hh : CorePolyTimeFn h) :
    CorePolyTimeFn (fun x => encPair3 (f x) (g x) (h x)) :=
  core_append (core_encPair2 hf hg) (core_encField hh)

/-- Prefix-free 4-tuple encoding preserves `CorePolyTimeFn`. -/
theorem core_encPair4 {f1 f2 f3 f4 : Word → Word}
    (h1 : CorePolyTimeFn f1) (h2 : CorePolyTimeFn f2)
    (h3 : CorePolyTimeFn f3) (h4 : CorePolyTimeFn f4) :
    CorePolyTimeFn (fun x => encPair4 (f1 x) (f2 x) (f3 x) (f4 x)) :=
  core_append (core_encPair3 h1 h2 h3) (core_encField h4)

/-- Prefix-free 6-tuple encoding preserves `CorePolyTimeFn`. -/
theorem core_encPair6 {f1 f2 f3 f4 f5 f6 : Word → Word}
    (h1 : CorePolyTimeFn f1) (h2 : CorePolyTimeFn f2)
    (h3 : CorePolyTimeFn f3) (h4 : CorePolyTimeFn f4)
    (h5 : CorePolyTimeFn f5) (h6 : CorePolyTimeFn f6) :
    CorePolyTimeFn (fun x => encPair6 (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x)) :=
  core_append (core_append (core_encPair4 h1 h2 h3 h4) (core_encField h5)) (core_encField h6)

/-- Boolean recognizer for exact `encPair2` tuples. -/
def isEncPair2 (w : Word) : Bool :=
  let r1 := fieldRem w
  fieldOkBool w && fieldOkBool r1 && (fieldRem r1).isEmpty

/-- Boolean recognizer for exact `encPair3` tuples. -/
def isEncPair3 (w : Word) : Bool :=
  let r1 := fieldRem w
  let r2 := fieldRem r1
  fieldOkBool w && fieldOkBool r1 && fieldOkBool r2 && (fieldRem r2).isEmpty

/-- Boolean recognizer for exact `encPair4` tuples. -/
def isEncPair4 (w : Word) : Bool :=
  let r1 := fieldRem w
  let r2 := fieldRem r1
  let r3 := fieldRem r2
  fieldOkBool w && fieldOkBool r1 && fieldOkBool r2 && fieldOkBool r3 && (fieldRem r3).isEmpty

/-- Boolean recognizer for exact `encPair6` tuples. -/
def isEncPair6 (w : Word) : Bool :=
  let r1 := fieldRem w
  let r2 := fieldRem r1
  let r3 := fieldRem r2
  let r4 := fieldRem r3
  let r5 := fieldRem r4
  fieldOkBool w && fieldOkBool r1 && fieldOkBool r2 && fieldOkBool r3 &&
    fieldOkBool r4 && fieldOkBool r5 && (fieldRem r5).isEmpty

/-- First component of `encPair2`/`encPair3`/`encPair4`/`encPair6`. -/
def decPair_1 (w : Word) : Word := fieldVal w
/-- Second component of `encPair2`/`encPair3`/`encPair4`/`encPair6`. -/
def decPair_2 (w : Word) : Word := fieldVal (fieldRem w)
/-- Third component of `encPair3`/`encPair4`/`encPair6`. -/
def decPair_3 (w : Word) : Word := fieldVal (fieldRem (fieldRem w))
/-- Fourth component of `encPair4`/`encPair6`. -/
def decPair_4 (w : Word) : Word := fieldVal (fieldRem (fieldRem (fieldRem w)))
/-- Fifth component of `encPair6`. -/
def decPair_5 (w : Word) : Word := fieldVal (fieldRem (fieldRem (fieldRem (fieldRem w))))
/-- Sixth component of `encPair6`. -/
def decPair_6 (w : Word) : Word :=
  fieldVal (fieldRem (fieldRem (fieldRem (fieldRem (fieldRem w)))))

/-- Exact specification of `isEncPair2`. -/
theorem isEncPair2_eq_true_iff (w : Word) :
    isEncPair2 w = true ↔ ∃ a b, w = encPair2 a b := by
  constructor
  · intro h
    simp only [isEncPair2, Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨⟨hw, hr1⟩, hrem⟩
    rcases (fieldOkBool_eq_true_iff w).mp hw with ⟨a, r1, rfl⟩
    rw [fieldRem_encField_append] at hr1 hrem
    rcases (fieldOkBool_eq_true_iff r1).mp hr1 with ⟨b, r2, rfl⟩
    rw [fieldRem_encField_append] at hrem
    subst hrem
    exact ⟨a, b, by simp [encPair2]⟩
  · rintro ⟨a, b, rfl⟩
    simp only [isEncPair2, encPair2, fieldOkBool_encField_append,
      fieldRem_encField_append, fieldOkBool_encField, fieldRem_encField,
      List.isEmpty_nil, Bool.and_true]

/-- Exact specification of `isEncPair3`. -/
theorem isEncPair3_eq_true_iff (w : Word) :
    isEncPair3 w = true ↔ ∃ a b c, w = encPair3 a b c := by
  constructor
  · intro h
    simp only [isEncPair3, Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨⟨⟨hw, hr1⟩, hr2⟩, hrem⟩
    rcases (fieldOkBool_eq_true_iff w).mp hw with ⟨a, r1, rfl⟩
    rw [fieldRem_encField_append] at hr1 hr2 hrem
    rcases (fieldOkBool_eq_true_iff r1).mp hr1 with ⟨b, r2, rfl⟩
    rw [fieldRem_encField_append] at hr2 hrem
    rcases (fieldOkBool_eq_true_iff r2).mp hr2 with ⟨c, r3, rfl⟩
    rw [fieldRem_encField_append] at hrem
    subst hrem
    exact ⟨a, b, c, by simp [encPair3, List.append_assoc]⟩
  · rintro ⟨a, b, c, rfl⟩
    simp only [isEncPair3, encPair3, List.append_assoc, fieldOkBool_encField_append,
      fieldRem_encField_append, fieldOkBool_encField, fieldRem_encField,
      List.isEmpty_nil, Bool.and_true]

/-- Exact specification of `isEncPair4`. -/
theorem isEncPair4_eq_true_iff (w : Word) :
    isEncPair4 w = true ↔ ∃ a b c d, w = encPair4 a b c d := by
  constructor
  · intro h
    simp only [isEncPair4, Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨⟨⟨⟨hw, hr1⟩, hr2⟩, hr3⟩, hrem⟩
    rcases (fieldOkBool_eq_true_iff w).mp hw with ⟨a, r1, rfl⟩
    rw [fieldRem_encField_append] at hr1 hr2 hr3 hrem
    rcases (fieldOkBool_eq_true_iff r1).mp hr1 with ⟨b, r2, rfl⟩
    rw [fieldRem_encField_append] at hr2 hr3 hrem
    rcases (fieldOkBool_eq_true_iff r2).mp hr2 with ⟨c, r3, rfl⟩
    rw [fieldRem_encField_append] at hr3 hrem
    rcases (fieldOkBool_eq_true_iff r3).mp hr3 with ⟨d, r4, rfl⟩
    rw [fieldRem_encField_append] at hrem
    subst hrem
    exact ⟨a, b, c, d, by simp [encPair4, List.append_assoc]⟩
  · rintro ⟨a, b, c, d, rfl⟩
    simp only [isEncPair4, encPair4, List.append_assoc, fieldOkBool_encField_append,
      fieldRem_encField_append, fieldOkBool_encField, fieldRem_encField,
      List.isEmpty_nil, Bool.and_true]

/-- Exact specification of `isEncPair6`. -/
theorem isEncPair6_eq_true_iff (w : Word) :
    isEncPair6 w = true ↔ ∃ a b c d e f, w = encPair6 a b c d e f := by
  constructor
  · intro h
    simp only [isEncPair6, Bool.and_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨⟨⟨⟨⟨⟨hw, hr1⟩, hr2⟩, hr3⟩, hr4⟩, hr5⟩, hrem⟩
    rcases (fieldOkBool_eq_true_iff w).mp hw with ⟨a, r1, rfl⟩
    rw [fieldRem_encField_append] at hr1 hr2 hr3 hr4 hr5 hrem
    rcases (fieldOkBool_eq_true_iff r1).mp hr1 with ⟨b, r2, rfl⟩
    rw [fieldRem_encField_append] at hr2 hr3 hr4 hr5 hrem
    rcases (fieldOkBool_eq_true_iff r2).mp hr2 with ⟨c, r3, rfl⟩
    rw [fieldRem_encField_append] at hr3 hr4 hr5 hrem
    rcases (fieldOkBool_eq_true_iff r3).mp hr3 with ⟨d, r4, rfl⟩
    rw [fieldRem_encField_append] at hr4 hr5 hrem
    rcases (fieldOkBool_eq_true_iff r4).mp hr4 with ⟨e, r5, rfl⟩
    rw [fieldRem_encField_append] at hr5 hrem
    rcases (fieldOkBool_eq_true_iff r5).mp hr5 with ⟨f, r6, rfl⟩
    rw [fieldRem_encField_append] at hrem
    subst hrem
    exact ⟨a, b, c, d, e, f, by simp [encPair6, List.append_assoc]⟩
  · rintro ⟨a, b, c, d, e, f, rfl⟩
    simp only [isEncPair6, encPair6, List.append_assoc, fieldOkBool_encField_append,
      fieldRem_encField_append, fieldOkBool_encField, fieldRem_encField,
      List.isEmpty_nil, Bool.and_true]

/-- `isEncPair2` holds on every `encPair2`. -/
@[simp] theorem isEncPair2_encPair2 (a b : Word) : isEncPair2 (encPair2 a b) = true :=
  (isEncPair2_eq_true_iff _).mpr ⟨a, b, rfl⟩

/-- `isEncPair3` holds on every `encPair3`. -/
@[simp] theorem isEncPair3_encPair3 (a b c : Word) : isEncPair3 (encPair3 a b c) = true :=
  (isEncPair3_eq_true_iff _).mpr ⟨a, b, c, rfl⟩

/-- `isEncPair4` holds on every `encPair4`. -/
@[simp] theorem isEncPair4_encPair4 (a b c d : Word) : isEncPair4 (encPair4 a b c d) = true :=
  (isEncPair4_eq_true_iff _).mpr ⟨a, b, c, d, rfl⟩

/-- `isEncPair6` holds on every `encPair6`. -/
@[simp] theorem isEncPair6_encPair6 (a b c d e f : Word) :
    isEncPair6 (encPair6 a b c d e f) = true :=
  (isEncPair6_eq_true_iff _).mpr ⟨a, b, c, d, e, f, rfl⟩

/-- Projections recover the fields of `encPair2`. -/
theorem decPair2_encPair2 (a b : Word) :
    decPair_1 (encPair2 a b) = a ∧ decPair_2 (encPair2 a b) = b := by
  simp [decPair_1, decPair_2, encPair2, fieldVal_encField_append, fieldVal_encField,
    fieldRem_encField_append]

/-- Projections recover the fields of `encPair3`. -/
theorem decPair3_encPair3 (a b c : Word) :
    decPair_1 (encPair3 a b c) = a ∧ decPair_2 (encPair3 a b c) = b ∧
      decPair_3 (encPair3 a b c) = c := by
  simp [decPair_1, decPair_2, decPair_3, encPair3, List.append_assoc,
    fieldVal_encField_append, fieldVal_encField, fieldRem_encField_append]

/-- Projections recover the fields of `encPair4`. -/
theorem decPair4_encPair4 (a b c d : Word) :
    decPair_1 (encPair4 a b c d) = a ∧ decPair_2 (encPair4 a b c d) = b ∧
      decPair_3 (encPair4 a b c d) = c ∧ decPair_4 (encPair4 a b c d) = d := by
  simp [decPair_1, decPair_2, decPair_3, decPair_4, encPair4, List.append_assoc,
    fieldVal_encField_append, fieldVal_encField, fieldRem_encField_append]

/-- Projections recover the fields of `encPair6`. -/
theorem decPair6_encPair6 (a b c d e f : Word) :
    decPair_1 (encPair6 a b c d e f) = a ∧ decPair_2 (encPair6 a b c d e f) = b ∧
      decPair_3 (encPair6 a b c d e f) = c ∧ decPair_4 (encPair6 a b c d e f) = d ∧
      decPair_5 (encPair6 a b c d e f) = e ∧ decPair_6 (encPair6 a b c d e f) = f := by
  simp [decPair_1, decPair_2, decPair_3, decPair_4, decPair_5, decPair_6, encPair6,
    List.append_assoc, fieldVal_encField_append, fieldVal_encField, fieldRem_encField_append]

/-- `isEncPair2` lies in `CorePolyTimeFn`. -/
theorem core_isEncPair2 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [isEncPair2 (f x)]) := by
  have hr1 := core_fieldRem hf
  exact core_and_pred (core_and_pred (core_fieldOkBool hf) (core_fieldOkBool hr1))
    (core_comp core_isNil (core_fieldRem hr1))

/-- `isEncPair3` lies in `CorePolyTimeFn`. -/
theorem core_isEncPair3 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [isEncPair3 (f x)]) := by
  have hr1 := core_fieldRem hf
  have hr2 := core_fieldRem hr1
  exact core_and_pred
    (core_and_pred (core_and_pred (core_fieldOkBool hf) (core_fieldOkBool hr1))
      (core_fieldOkBool hr2))
    (core_comp core_isNil (core_fieldRem hr2))

/-- `isEncPair4` lies in `CorePolyTimeFn`. -/
theorem core_isEncPair4 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [isEncPair4 (f x)]) := by
  have hr1 := core_fieldRem hf
  have hr2 := core_fieldRem hr1
  have hr3 := core_fieldRem hr2
  exact core_and_pred
    (core_and_pred
      (core_and_pred (core_and_pred (core_fieldOkBool hf) (core_fieldOkBool hr1))
        (core_fieldOkBool hr2))
      (core_fieldOkBool hr3))
    (core_comp core_isNil (core_fieldRem hr3))

/-- `isEncPair6` lies in `CorePolyTimeFn`. -/
theorem core_isEncPair6 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [isEncPair6 (f x)]) := by
  have hr1 := core_fieldRem hf
  have hr2 := core_fieldRem hr1
  have hr3 := core_fieldRem hr2
  have hr4 := core_fieldRem hr3
  have hr5 := core_fieldRem hr4
  exact core_and_pred
    (core_and_pred
      (core_and_pred
        (core_and_pred
          (core_and_pred (core_and_pred (core_fieldOkBool hf) (core_fieldOkBool hr1))
            (core_fieldOkBool hr2))
          (core_fieldOkBool hr3))
        (core_fieldOkBool hr4))
      (core_fieldOkBool hr5))
    (core_comp core_isNil (core_fieldRem hr5))

/-- `decPair_1` preserves `CorePolyTimeFn`. -/
theorem core_decPair_1 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => decPair_1 (f x)) := core_fieldVal hf
/-- `decPair_2` preserves `CorePolyTimeFn`. -/
theorem core_decPair_2 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => decPair_2 (f x)) := core_fieldVal (core_fieldRem hf)
/-- `decPair_3` preserves `CorePolyTimeFn`. -/
theorem core_decPair_3 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => decPair_3 (f x)) := core_fieldVal (core_fieldRem (core_fieldRem hf))
/-- `decPair_4` preserves `CorePolyTimeFn`. -/
theorem core_decPair_4 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => decPair_4 (f x)) :=
  core_fieldVal (core_fieldRem (core_fieldRem (core_fieldRem hf)))
/-- `decPair_5` preserves `CorePolyTimeFn`. -/
theorem core_decPair_5 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => decPair_5 (f x)) :=
  core_fieldVal (core_fieldRem (core_fieldRem (core_fieldRem (core_fieldRem hf))))
/-- `decPair_6` preserves `CorePolyTimeFn`. -/
theorem core_decPair_6 {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => decPair_6 (f x)) :=
  core_fieldVal (core_fieldRem (core_fieldRem (core_fieldRem (core_fieldRem (core_fieldRem hf)))))

/-! ### Dyadic Bijection Length Bounds & Capped Unary Exponential Arithmetic -/

private theorem two_pow_gt_zero (k : Nat) : 0 < 2 ^ k := by positivity

private theorem two_pow_ge_succ (k : Nat) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
      calc
        n + 2 ≤ (n + 1) + (n + 1) := by omega
        _ ≤ 2 ^ n + 2 ^ n := Nat.add_le_add ih ih
        _ = 2 ^ (n + 1) := by ring

private theorem wordToNat_append_true (w : Word) :
    2 ^ w.length ≤ wordToNat (w ++ [true]) ∧ wordToNat (w ++ [true]) < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [wordToNat]
  | cons b bs ih =>
      simp only [List.cons_append, wordToNat, List.length_cons] at ih ⊢
      cases b <;> simp <;> omega

private def posBinSuffix : Nat → Word
  | 0 => []
  | 1 => []
  | n + 2 =>
      let m := n + 2
      (m % 2 == 1) :: posBinSuffix (m / 2)
termination_by n => n

private theorem wordToNat_posBinSuffix_append_true (m : Nat) (hm : 1 ≤ m) :
    wordToNat (posBinSuffix m ++ [true]) = m := by
  match m with
  | 0 => omega
  | 1 => simp [posBinSuffix, wordToNat]
  | k + 2 =>
      have hdiv : 1 ≤ (k + 2) / 2 := by omega
      have ih := wordToNat_posBinSuffix_append_true ((k + 2) / 2) hdiv
      have hdiv_eq : (k + 2) / 2 = k / 2 + 1 := by omega
      rw [hdiv_eq] at ih
      simp only [posBinSuffix, List.cons_append, wordToNat]
      have hmod : (k + 2) % 2 = 0 ∨ (k + 2) % 2 = 1 := Nat.mod_two_eq_zero_or_one _
      rcases hmod with h0 | h1
      · simp [h0]; omega
      · simp [h1]; omega
termination_by m

/-- Inverse identity `wordToBijNat (bijNatToWord n) = n`. -/
theorem wordToBijNat_bijNatToWord (n : Nat) : wordToBijNat (bijNatToWord n) = n := by
  let w := posBinSuffix (n + 1)
  have hw : wordToBijNat w = n := by
    unfold wordToBijNat
    rw [wordToNat_posBinSuffix_append_true (n + 1) (by omega)]
    omega
  have hbij : bijNatToWord n = w := by
    calc
      bijNatToWord n = bijNatToWord (wordToBijNat w) := by rw [hw]
      _ = w := bijNatToWord_wordToBijNat w
  rw [hbij, hw]

/-- Length of `bijNatToWord n` is at most `n` (so `|a| ≤ a` in all `[Egidy23]` exponent bounds). -/
theorem bijNatToWord_length_le (n : Nat) : (bijNatToWord n).length ≤ n := by
  have hpow : 2 ^ (bijNatToWord n).length ≤ wordToNat (bijNatToWord n ++ [true]) :=
    (wordToNat_append_true (bijNatToWord n)).1
  have hval : wordToNat (bijNatToWord n ++ [true]) = n + 1 := by
    have hb : wordToBijNat (bijNatToWord n) = n := wordToBijNat_bijNatToWord n
    have hpos : 1 ≤ wordToNat (bijNatToWord n ++ [true]) :=
      le_trans (two_pow_gt_zero _) hpow
    unfold wordToBijNat at hb
    omega
  have h2 : (bijNatToWord n).length + 1 ≤ 2 ^ (bijNatToWord n).length :=
    two_pow_ge_succ _
  omega

/-- Every word has length at most its dyadic index `wordToBijNat w`. -/
theorem length_le_wordToBijNat (w : Word) : w.length ≤ wordToBijNat w := by
  have h := bijNatToWord_length_le (wordToBijNat w)
  rwa [bijNatToWord_wordToBijNat] at h

/-- Exact characterization of all words of length `≤ p` in terms of `wordToBijNat`. -/
theorem wordToBijNat_lt_two_pow_succ_iff (w : Word) (p : Nat) :
    wordToBijNat w + 1 < 2 ^ (p + 1) ↔ w.length ≤ p := by
  have hbounds := wordToNat_append_true w
  have hpos : 1 ≤ wordToNat (w ++ [true]) := by
    have hp := two_pow_gt_zero w.length
    omega
  have hval : wordToBijNat w + 1 = wordToNat (w ++ [true]) := by
    unfold wordToBijNat
    omega
  rw [hval]
  constructor
  · intro hlt
    by_contra hgt
    have hge : p + 1 ≤ w.length := by omega
    have hpow : 2 ^ (p + 1) ≤ 2 ^ w.length := Nat.pow_le_pow_right (by omega) hge
    omega
  · intro hle
    have hpow : 2 ^ (w.length + 1) ≤ 2 ^ (p + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hle)
    omega

/-- Exact characterization of `bijNatToWord m` having length `≤ p`. -/
theorem bijNatToWord_length_le_iff (m p : Nat) :
    (bijNatToWord m).length ≤ p ↔ m + 1 < 2 ^ (p + 1) := by
  rw [← wordToBijNat_lt_two_pow_succ_iff (bijNatToWord m) p, wordToBijNat_bijNatToWord]

/-- Canonical unary all-`false` string of length `w.length`. -/
def unaryOfLen (w : Word) : Word := List.replicate w.length false

/-- Length of `unaryOfLen w`. -/
@[simp] theorem unaryOfLen_length (w : Word) : (unaryOfLen w).length = w.length :=
  List.length_replicate

private def unaryOfLenStep (_ : Bool) (acc u : Word) : Word :=
  if (acc ++ [false]).length ≤ u.length then acc ++ [false] else acc

private theorem unaryOfLenStep_fold (pref suf : Word) :
    List.foldl (fun a b => unaryOfLenStep b a (pref ++ suf))
        (List.replicate pref.length false) suf =
      List.replicate (pref ++ suf).length false := by
  induction suf generalizing pref with
  | nil => simp
  | cons b bs ih =>
      have hlen : (List.replicate pref.length false ++ [false]).length ≤ (pref ++ b :: bs).length := by
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        omega
      have hstep : unaryOfLenStep b (List.replicate pref.length false) (pref ++ b :: bs) =
          List.replicate (pref ++ [b]).length false := by
        dsimp only [unaryOfLenStep]
        split_ifs with h
        · rw [List.length_append, List.length_cons, List.length_nil, List.replicate_add]
          rfl
        · omega
      change List.foldl (fun a c => unaryOfLenStep c a (pref ++ b :: bs))
          (unaryOfLenStep b (List.replicate pref.length false) (pref ++ b :: bs)) bs =
        List.replicate (pref ++ b :: bs).length false
      rw [hstep]
      have hsplit : (pref ++ [b]) ++ bs = pref ++ b :: bs := by simp
      have hnext := ih (pref ++ [b])
      rwa [hsplit] at hnext

/-- `unaryOfLen` composed with any `CorePolyTimeFn` lies in `CorePolyTimeFn`. -/
theorem core_unaryOfLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryOfLen (f x)) := by
  have hfold : CorePolyTimeFn (fun u =>
      List.foldl (fun a b => unaryOfLenStep b a u) ([] : Word) u) := by
    refine core_loopBits_bounded core_id core_const_empty ?_
      (fun u acc => acc.length ≤ u.length) 1 1 (fun _ => by simp) (fun u b acc hacc => ?_)
    · have hcond := core_cond_word
        (core_lenLe (core_append (core_fst_comp core_snd) (core_const [false]))
          (core_snd_comp core_snd))
        (core_append (core_fst_comp core_snd) (core_const [false]))
        (core_fst_comp core_snd)
      refine hcond.of_eq fun p => ?_
      simp [unaryOfLenStep]
    · constructor
      · simp only [Nat.one_mul, Nat.pow_one]; omega
      · dsimp only [unaryOfLenStep]
        split_ifs <;> assumption
  have hu : CorePolyTimeFn unaryOfLen := by
    refine hfold.of_eq fun u => ?_
    simpa [unaryOfLen] using unaryOfLenStep_fold [] u
  exact core_comp hu hf

/-- Boolean predicate checking that every bit of `w` is `false` (`w = 0^{|w|}`). -/
def allFalse (w : Word) : Bool := decide (w = unaryOfLen w)

/-- `allFalse w = true` if and only if `w = List.replicate w.length false`. -/
theorem allFalse_eq_true_iff (w : Word) :
    allFalse w = true ↔ w = List.replicate w.length false := by
  unfold allFalse unaryOfLen
  exact (@decide_eq_true_eq (w = List.replicate w.length false) _).to_iff

/-- Every `List.replicate n false` satisfies `allFalse`. -/
@[simp] theorem allFalse_replicate (n : Nat) : allFalse (List.replicate n false) = true := by
  simp [allFalse, unaryOfLen]

/-- Every `unaryOfLen w ++ [false]` satisfies `allFalse`. -/
theorem allFalse_unaryOfLen_snoc (w : Word) : allFalse (unaryOfLen w ++ [false]) = true := by
  rw [allFalse_eq_true_iff]
  unfold unaryOfLen
  rw [List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    List.replicate_add]
  rfl

/-- Two all-`false` words are equal iff they have the same length. -/
theorem allFalse_eq_iff {u v : Word} (hu : allFalse u = true) (hv : allFalse v = true) :
    u = v ↔ u.length = v.length := by
  have hu' := (allFalse_eq_true_iff u).mp hu
  have hv' := (allFalse_eq_true_iff v).mp hv
  constructor
  · intro h; exact congrArg List.length h
  · intro h; rw [hu', hv', h]

/-- `allFalse` composed with any `CorePolyTimeFn` lies in `CorePolyTimeFn`. -/
theorem core_allFalse {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [allFalse (f x)]) :=
  core_eq_pred hf (core_unaryOfLen hf)

private def cappedMulStep (_ : Bool) (acc p : Word) : Word :=
  let bound := fstWord p
  let b := sndWord p
  let sum := acc ++ b
  if sum.length ≤ bound.length then sum else bound

/-- Unary length-represented capped multiplication returning `0^{min bound.length (a.length * b.length)}`
whenever `bound` and `b` are all-`false`. -/
def cappedMul (bound a b : Word) : Word :=
  List.foldl (fun acc bit => cappedMulStep bit acc (pairWord bound b)) [] a

private theorem cappedMul_fold_len (bound b init a : Word) (hinit : init.length ≤ bound.length) :
    (List.foldl (fun acc bit => cappedMulStep bit acc (pairWord bound b)) init a).length =
      min bound.length (init.length + a.length * b.length) := by
  induction a generalizing init with
  | nil => simp [hinit]
  | cons x xs ih =>
      simp only [List.foldl_cons, List.length_cons]
      have hstep : (cappedMulStep x init (pairWord bound b)).length =
          min bound.length (init.length + b.length) := by
        dsimp only [cappedMulStep]
        rw [fstWord_pairWord, sndWord_pairWord]
        split_ifs with h
        · rw [List.length_append] at h ⊢; omega
        · rw [List.length_append] at h; omega
      have hle : (cappedMulStep x init (pairWord bound b)).length ≤ bound.length := by
        rw [hstep]; exact min_le_left _ _
      rw [ih _ hle, hstep]
      have hadd : min bound.length (init.length + b.length) + xs.length * b.length ≥
          min bound.length (init.length + (xs.length + 1) * b.length) ∨ True := Or.inr trivial
      rcases le_total bound.length (init.length + b.length) with hge | hlt
      · have hbig : bound.length ≤ init.length + (xs.length + 1) * b.length := by
          nlinarith
        rw [min_eq_left hge, min_eq_left (by omega), min_eq_left hbig]
      · rw [min_eq_right hlt]
        congr 1
        ring

private theorem cappedMul_allFalse (bound b init a : Word)
    (hb : allFalse bound = true) (hbb : allFalse b = true) (hinit : allFalse init = true) :
    allFalse (List.foldl (fun acc bit => cappedMulStep bit acc (pairWord bound b)) init a) = true := by
  induction a generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      apply ih
      dsimp only [cappedMulStep]
      rw [fstWord_pairWord, sndWord_pairWord]
      split_ifs
      · rw [allFalse_eq_true_iff] at hinit hbb ⊢
        rw [List.length_append, hinit, hbb, List.length_replicate, List.length_replicate,
          ← List.replicate_add]
      · exact hb

/-- Exact length of `cappedMul bound a b`. -/
theorem cappedMul_length (bound a b : Word) :
    (cappedMul bound a b).length = min bound.length (a.length * b.length) := by
  simpa [cappedMul] using cappedMul_fold_len bound b [] a (by simp)

/-- Preservation of `allFalse` by `cappedMul`. -/
theorem cappedMul_preserves_allFalse {bound b : Word} (a : Word)
    (hb : allFalse bound = true) (hbb : allFalse b = true) :
    allFalse (cappedMul bound a b) = true :=
  cappedMul_allFalse bound b [] a hb hbb rfl

/-- `cappedMul` composed with `CorePolyTimeFn` functions lies in `CorePolyTimeFn`. -/
theorem core_cappedMul {boundFn aFn bFn : Word → Word}
    (hbd : CorePolyTimeFn boundFn) (ha : CorePolyTimeFn aFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun x => cappedMul (boundFn x) (aFn x) (bFn x)) := by
  have hbase : CorePolyTimeFn (fun p =>
      List.foldl (fun acc bit => cappedMulStep bit acc (pairWord (fstWord p) (sndWord (sndWord p))))
        ([] : Word) (fstWord (sndWord p))) := by
    refine core_loopBits_bounded (core_fst_comp core_snd) core_const_empty ?_
      (fun p acc => acc.length ≤ (fstWord p).length) 1 1
      (fun _ => by simp) (fun p bit acc hacc => ?_)
    · have hbd' := core_fst_comp (core_snd_comp core_snd)
      have hsum := core_append (core_fst_comp core_snd)
        (core_snd_comp (core_snd_comp (core_snd_comp core_snd)))
      have hcond := core_cond_word (core_lenLe hsum hbd') hsum hbd'
      refine hcond.of_eq fun q => ?_
      simp [cappedMulStep, fstWord_pairWord, sndWord_pairWord]
    · constructor
      · have hbd_le : (fstWord p).length ≤ p.length := fstWord_length_le p
        simp only [Nat.one_mul, Nat.pow_one]
        omega
      · dsimp only [cappedMulStep]
        rw [fstWord_pairWord, sndWord_pairWord]
        split_ifs with h
        · exact h
        · rfl
  refine (core_comp hbase (core_pair hbd (core_pair ha hb))).of_eq fun x => ?_
  simp [cappedMul, fstWord_pairWord, sndWord_pairWord]

/-- Unary length-represented capped exponentiation returning
`0^{min bound.length (base.length ^ expW.length)}` whenever `bound` and `base` are all-`false`. -/
def cappedPow (bound base expW : Word) : Word :=
  let oneW := if bound.isEmpty then [] else [false]
  if base.isEmpty then
    if expW.isEmpty then oneW else []
  else if base.length == 1 then
    oneW
  else if bound.length ≤ expW.length then
    bound
  else
    List.foldl (fun acc _ => cappedMul bound acc base) oneW expW

private theorem min_mul_min_right (M c x : Nat) (hc : 1 ≤ c) :
    min M (c * min M x) = min M (c * x) := by
  rcases le_total M x with hle | hlt
  · rw [min_eq_left hle]
    have hcM : M ≤ c * M := Nat.le_mul_of_pos_left M hc
    have hcx : M ≤ c * x := le_trans hcM (Nat.mul_le_mul_left c hle)
    rw [min_eq_left hcM, min_eq_left hcx]
  · rw [min_eq_right hlt]

private theorem cappedPow_fold_len (bound base expW : Word) (hbase : 1 ≤ base.length) :
    (List.foldl (fun acc _ => cappedMul bound acc base)
      (if bound.isEmpty then [] else [false]) expW).length =
      min bound.length (base.length ^ expW.length) := by
  induction expW using List.reverseRecOn with
  | nil =>
      simp only [List.foldl_nil, List.length_nil, Nat.pow_zero]
      cases bound <;> simp
  | append_singleton xs b ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_cons, List.length_nil]
      rw [cappedMul_length, ih, Nat.mul_comm (min bound.length (base.length ^ xs.length)) _,
        min_mul_min_right _ _ _ hbase, Nat.pow_succ, Nat.mul_comm]

/-- Exact length of `cappedPow bound base expW`. -/
theorem cappedPow_length (bound base expW : Word) :
    (cappedPow bound base expW).length = min bound.length (base.length ^ expW.length) := by
  dsimp only [cappedPow]
  by_cases h0 : base.isEmpty
  · have hb0 : base.length = 0 := List.isEmpty_iff.mp h0 |> fun h => by simp [h]
    simp only [h0, ↓reduceIte]
    by_cases he : expW.isEmpty
    · have he0 : expW.length = 0 := List.isEmpty_iff.mp he |> fun h => by simp [h]
      simp only [he, ↓reduceIte, hb0, he0, Nat.pow_zero]
      cases bound <;> simp
    · have hepos : 0 < expW.length := by
        rcases List.exists_cons_of_ne_nil (by simpa [List.isEmpty_iff] using he) with ⟨_, _, rfl⟩
        simp
      simp only [he, Bool.false_eq_true, ↓reduceIte, hb0, Nat.zero_pow hepos]
      simp
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    have hbpos : 1 ≤ base.length := by
      rcases List.exists_cons_of_ne_nil (by simpa [List.isEmpty_iff] using h0) with ⟨_, _, rfl⟩
      simp
    by_cases h1 : base.length == 1
    · simp only [h1, ↓reduceIte]
      have hb1 : base.length = 1 := by simpa using h1
      rw [hb1, Nat.one_pow]
      cases bound <;> simp
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      have hb2 : 2 ≤ base.length := by
        have : base.length ≠ 1 := by simpa using h1
        omega
      by_cases hbig : bound.length ≤ expW.length
      · simp only [hbig, ↓reduceIte]
        have hpow : bound.length ≤ base.length ^ expW.length := by
          have h1p : bound.length ≤ 2 ^ expW.length :=
            le_trans hbig (le_trans (Nat.le_succ _) (two_pow_ge_succ expW.length))
          exact le_trans h1p (Nat.pow_le_pow_left hb2 expW.length)
        rw [min_eq_left hpow]
      · simp only [hbig, ↓reduceIte]
        exact cappedPow_fold_len bound base expW hbpos

/-- Preservation of `allFalse` by `cappedPow`. -/
theorem cappedPow_preserves_allFalse {bound base : Word} (expW : Word)
    (hb : allFalse bound = true) (hba : allFalse base = true) :
    allFalse (cappedPow bound base expW) = true := by
  dsimp only [cappedPow]
  have hone : allFalse (if bound.isEmpty then [] else [false]) = true := by
    split_ifs <;> decide
  by_cases h0 : base.isEmpty
  · simp only [h0, ↓reduceIte]
    by_cases he : expW.isEmpty
    · simp only [he, ↓reduceIte]; exact hone
    · simp only [he, Bool.false_eq_true, ↓reduceIte]; rfl
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    by_cases h1 : base.length == 1
    · simp only [h1, ↓reduceIte]; exact hone
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases hbig : bound.length ≤ expW.length
      · simp only [hbig, ↓reduceIte]; exact hb
      · simp only [hbig, ↓reduceIte]
        induction expW using List.reverseRecOn with
        | nil => exact hone
        | append_singleton xs b _ =>
            simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact cappedMul_preserves_allFalse _ hb hba

/-- `cappedPow` composed with `CorePolyTimeFn` functions lies in `CorePolyTimeFn`. -/
theorem core_cappedPow {boundFn baseFn expFn : Word → Word}
    (hbd : CorePolyTimeFn boundFn) (hbase : CorePolyTimeFn baseFn) (hexp : CorePolyTimeFn expFn) :
    CorePolyTimeFn (fun x => cappedPow (boundFn x) (baseFn x) (expFn x)) := by
  have hfold : CorePolyTimeFn (fun p =>
      List.foldl (fun acc _ =>
        cappedMul (fstWord p) acc (fstWord (sndWord p)))
        (if (fstWord p).isEmpty then [] else [false])
        ((sndWord (sndWord p)).take (fstWord p).length)) := by
    refine core_loopBits_bounded
      (core_take (core_snd_comp core_snd) core_fst)
      (core_cond_word (core_isEmpty_pred core_fst) (core_const []) (core_const [false]))
      ?_
      (fun p acc => acc.length ≤ (fstWord p).length) 1 1
      (fun p => by cases fstWord p <;> simp)
      (fun p _ acc _ => ?_)
    · refine (core_cappedMul
        (core_fst_comp (core_snd_comp core_snd))
        (core_fst_comp core_snd)
        (core_fst_comp (core_snd_comp (core_snd_comp core_snd)))).of_eq fun q => ?_
      rfl
    · constructor
      · have hle : (fstWord p).length ≤ p.length := fstWord_length_le p
        simp only [Nat.one_mul, Nat.pow_one]
        omega
      · rw [cappedMul_length]
        exact min_le_left _ _
  have hcomb : CorePolyTimeFn (fun p =>
      cappedPow (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have hbdp : CorePolyTimeFn fstWord := core_fst
    have hbasep : CorePolyTimeFn (fun p => fstWord (sndWord p)) := core_fst_comp core_snd
    have hexpp : CorePolyTimeFn (fun p => sndWord (sndWord p)) := core_snd_comp core_snd
    have hone := core_cond_word (core_isEmpty_pred hbdp) (core_const []) (core_const [false])
    have hlen1 := core_eq_pred (core_unaryOfLen hbasep) (core_const [false])
    have hres :=
      core_cond_word (core_isEmpty_pred hbasep)
        (core_cond_word (core_isEmpty_pred hexpp) hone (core_const []))
        (core_cond_word hlen1 hone
          (core_cond_word (core_lenLe hbdp hexpp) hbdp hfold))
    refine hres.of_eq fun p => ?_
    have hlen1_iff : decide (unaryOfLen (fstWord (sndWord p)) = [false]) =
        ((fstWord (sndWord p)).length == 1) := by
      apply Bool.eq_iff_iff.mpr
      unfold unaryOfLen
      rw [@decide_eq_true_eq (List.replicate (fstWord (sndWord p)).length false = [false]) _,
        beq_iff_eq]
      constructor
      · intro h
        have hl := congrArg List.length h
        simpa using hl
      · intro h; simp [h]
    dsimp only [cappedPow]
    rw [hlen1_iff]
    by_cases h0 : (fstWord (sndWord p)).isEmpty
    · simp only [h0, ↓reduceIte]
    · simp only [h0, Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : (fstWord (sndWord p)).length = 1
      · have h1b : ((fstWord (sndWord p)).length == 1) = true := by simp [h1]
        simp only [h1b, ↓reduceIte]
      · have h1b : ((fstWord (sndWord p)).length == 1) = false := by simp [h1]
        simp only [h1b, Bool.false_eq_true, ↓reduceIte]
        by_cases hbig : (fstWord p).length ≤ (sndWord (sndWord p)).length
        · simp only [decide_eq_true_eq, hbig, ↓reduceIte]
        · simp only [decide_eq_true_eq, hbig, ↓reduceIte]
          rw [List.take_of_length_le (by omega)]
  refine (core_comp hcomb (core_pair hbd (core_pair hbase hexp))).of_eq fun x => ?_
  simp only [fstWord_pairWord, sndWord_pairWord]

/-- Capped unary evaluator for `(c_u.length + 1) * (baseW.length + 1) ^ (max 1 d_u.length)`,
returning `0^{min (cap.length + 1) value}`. -/
def cappedCExp (cap c_u d_u baseW : Word) : Word :=
  let bound := unaryOfLen cap ++ [false]
  let c1 := unaryOfLen c_u ++ [false]
  let b1 := unaryOfLen baseW ++ [false]
  let d1 := if d_u.isEmpty then [false] else d_u
  cappedMul bound c1 (cappedPow bound b1 d1)

/-- Exact length of `cappedCExp cap c_u d_u baseW`. -/
theorem cappedCExp_length (cap c_u d_u baseW : Word) :
    (cappedCExp cap c_u d_u baseW).length =
      min (cap.length + 1) ((c_u.length + 1) * (baseW.length + 1) ^ (max 1 d_u.length)) := by
  dsimp only [cappedCExp]
  rw [cappedMul_length, cappedPow_length]
  have hbd : (unaryOfLen cap ++ [false]).length = cap.length + 1 := by simp
  have hc1 : (unaryOfLen c_u ++ [false]).length = c_u.length + 1 := by simp
  have hb1 : (unaryOfLen baseW ++ [false]).length = baseW.length + 1 := by simp
  have hd1 : (if d_u.isEmpty then [false] else d_u).length = max 1 d_u.length := by
    cases d_u <;> simp
  rw [hbd, hc1, hb1, hd1]
  exact min_mul_min_right (cap.length + 1) (c_u.length + 1) _ (by omega)

/-- Preservation of `allFalse` by `cappedCExp`. -/
theorem cappedCExp_preserves_allFalse (cap c_u d_u baseW : Word) :
    allFalse (cappedCExp cap c_u d_u baseW) = true :=
  cappedMul_preserves_allFalse _ (allFalse_unaryOfLen_snoc cap)
    (cappedPow_preserves_allFalse _ (allFalse_unaryOfLen_snoc cap) (allFalse_unaryOfLen_snoc baseW))

/-- `cappedCExp` composed with `CorePolyTimeFn` functions lies in `CorePolyTimeFn`. -/
theorem core_cappedCExp {capFn cFn dFn bFn : Word → Word}
    (hcap : CorePolyTimeFn capFn) (hc : CorePolyTimeFn cFn)
    (hd : CorePolyTimeFn dFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun x => cappedCExp (capFn x) (cFn x) (dFn x) (bFn x)) :=
  core_cappedMul
    (core_append (core_unaryOfLen hcap) (core_const [false]))
    (core_append (core_unaryOfLen hc) (core_const [false]))
    (core_cappedPow
      (core_append (core_unaryOfLen hcap) (core_const [false]))
      (core_append (core_unaryOfLen hb) (core_const [false]))
      (core_cond_word (core_isEmpty_pred hd) (core_const [false]) hd))

/-- Exact polynomial-time equality checker testing
`cap.length = (c_u.length + 1) * (baseW.length + 1) ^ (max 1 d_u.length)`. -/
def cappedCExpCheck (cap c_u d_u baseW : Word) : Bool :=
  decide (cappedCExp cap c_u d_u baseW = unaryOfLen cap)

/-- Exact correctness of `cappedCExpCheck`. -/
theorem cappedCExpCheck_eq_true_iff (cap c_u d_u baseW : Word) :
    cappedCExpCheck cap c_u d_u baseW = true ↔
      cap.length = (c_u.length + 1) * (baseW.length + 1) ^ (max 1 d_u.length) := by
  unfold cappedCExpCheck
  rw [decide_eq_true_eq,
    allFalse_eq_iff (cappedCExp_preserves_allFalse cap c_u d_u baseW) (by simp [unaryOfLen]),
    cappedCExp_length, unaryOfLen_length]
  omega

/-- `cappedCExpCheck` composed with `CorePolyTimeFn` functions lies in `CorePolyTimeFn`. -/
theorem core_cappedCExpCheck {capFn cFn dFn bFn : Word → Word}
    (hcap : CorePolyTimeFn capFn) (hc : CorePolyTimeFn cFn)
    (hd : CorePolyTimeFn dFn) (hb : CorePolyTimeFn bFn) :
    CorePolyTimeFn (fun x => [cappedCExpCheck (capFn x) (cFn x) (dFn x) (bFn x)]) :=
  core_eq_pred (core_cappedCExp hcap hc hd hb) (core_unaryOfLen hcap)

/-- Unary `true`-word `List.replicate w.length true` for `decodeIdxWord` enumeration. -/
def unaryTrueOfLen (w : Word) : Word := List.replicate w.length true

/-- Length of `unaryTrueOfLen w`. -/
@[simp] theorem unaryTrueOfLen_length (w : Word) : (unaryTrueOfLen w).length = w.length :=
  List.length_replicate

private def unaryTrueOfLenStep (_ : Bool) (acc u : Word) : Word :=
  if (acc ++ [true]).length ≤ u.length then acc ++ [true] else acc

private theorem unaryTrueOfLenStep_fold (pref suf : Word) :
    List.foldl (fun a b => unaryTrueOfLenStep b a (pref ++ suf))
        (List.replicate pref.length true) suf =
      List.replicate (pref ++ suf).length true := by
  induction suf generalizing pref with
  | nil => simp
  | cons b bs ih =>
      have hlen : (List.replicate pref.length true ++ [true]).length ≤ (pref ++ b :: bs).length := by
        simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil]
        omega
      have hstep : unaryTrueOfLenStep b (List.replicate pref.length true) (pref ++ b :: bs) =
          List.replicate (pref ++ [b]).length true := by
        dsimp only [unaryTrueOfLenStep]
        split_ifs with h
        · rw [List.length_append, List.length_cons, List.length_nil, List.replicate_add]; rfl
        · omega
      change List.foldl (fun a c => unaryTrueOfLenStep c a (pref ++ b :: bs))
          (unaryTrueOfLenStep b (List.replicate pref.length true) (pref ++ b :: bs)) bs =
        List.replicate (pref ++ b :: bs).length true
      rw [hstep]
      have hsplit : (pref ++ [b]) ++ bs = pref ++ b :: bs := by simp
      have hnext := ih (pref ++ [b])
      rwa [hsplit] at hnext

/-- `unaryTrueOfLen` composed with any `CorePolyTimeFn` lies in `CorePolyTimeFn`. -/
theorem core_unaryTrueOfLen {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryTrueOfLen (f x)) := by
  have hfold : CorePolyTimeFn (fun u =>
      List.foldl (fun a b => unaryTrueOfLenStep b a u) ([] : Word) u) := by
    refine core_loopBits_bounded core_id core_const_empty ?_
      (fun u acc => acc.length ≤ u.length) 1 1 (fun _ => by simp) (fun u b acc hacc => ?_)
    · have hcond := core_cond_word
        (core_lenLe (core_append (core_fst_comp core_snd) (core_const [true]))
          (core_snd_comp core_snd))
        (core_append (core_fst_comp core_snd) (core_const [true]))
        (core_fst_comp core_snd)
      refine hcond.of_eq fun p => ?_
      simp [unaryTrueOfLenStep]
    · constructor
      · simp only [Nat.one_mul, Nat.pow_one]; omega
      · dsimp only [unaryTrueOfLenStep]
        split_ifs <;> assumption
  have hu : CorePolyTimeFn unaryTrueOfLen := by
    refine hfold.of_eq fun u => ?_
    simpa [unaryTrueOfLen] using unaryTrueOfLenStep_fold [] u
  exact core_comp hu hf

/-- Exact polynomial-length unary string `0^{c * (|f x| + 1) ^ d}` in `CorePolyTimeFn`. -/
def unaryPoly (c d : Nat) (w : Word) : Word :=
  List.replicate (c * (w.length + 1) ^ d) false

/-- Length of `unaryPoly c d w`. -/
@[simp] theorem unaryPoly_length (c d : Nat) (w : Word) :
    (unaryPoly c d w).length = c * (w.length + 1) ^ d :=
  List.length_replicate

/-- Exact `CorePolyTimeFn` computability of `unaryPoly c d` for arbitrary constants `c, d`. -/
theorem core_unaryPoly (c d : Nat) {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => unaryPoly c d (f x)) := by
  induction d with
  | zero =>
      simp only [unaryPoly, Nat.pow_zero, Nat.mul_one]
      exact core_const (List.replicate c false)
  | succ k ih =>
      have hmul := core_unaryLenMul ih (core_append (core_unaryOfLen hf) (core_const [false]))
      have huf := core_unaryOfLen hmul
      refine huf.of_eq fun x => ?_
      simp only [unaryOfLen, List.length_replicate, List.length_append,
        List.length_cons, List.length_nil, unaryPoly, Nat.pow_succ, Nat.mul_assoc]

end TuplesAndCappedArithmetic

/-! ## Section 2: Total Proof Systems, `BKM09` / `ClockedVerifierFor` Bridges, & `[KMT03]` Props 2–6 -/

section TotalProofSystemsAndKMT03

/-- Polynomial-time surjective proof system for `L` (`f ∈ FP` with `img(f) = L`), following
`[CR79]`, `[KMT03]`, and `[Egidy23]` Section 2. -/
structure TotalPS (L : Word → Bool) where
  -- Deterministic polynomial-time proof-to-theorem mapping `f : Word → Word`.
  fn : Word → Word
  -- Uniform polynomial-time computability in `CorePolyTimeFn`.
  poly : CorePolyTimeFn fn
  -- Soundness: every word maps into `L`.
  sound : ∀ w : Word, L (fn w) = true
  -- Completeness (surjectivity): every word in `L` has at least one `f`-proof.
  complete : ∀ x : Word, L x = true → ∃ w : Word, fn w = x

/-- Polynomial-length simulation (`g` simulates `f`): every `f`-proof `w` has a `g`-proof `y` of
length polynomially bounded in `|w|` proving the same theorem `g y = f w`. -/
def TotalPS.Simulates {L : Word → Bool} (g f : TotalPS L) : Prop :=
  ∃ c d : Nat, ∀ w : Word, ∃ y : Word, g.fn y = f.fn w ∧ y.length ≤ c * (w.length + 1) ^ d

/-- Polynomial-time simulation (`g` `p`-simulates `f`): a single `CorePolyTimeFn` translator `t`
maps every `f`-proof `w` to a `g`-proof `t w` with `g (t w) = f w`. -/
def TotalPS.PSimulates {L : Word → Bool} (g f : TotalPS L) : Prop :=
  ∃ t : Word → Word, CorePolyTimeFn t ∧ ∀ w : Word, g.fn (t w) = f.fn w

/-- Every `p`-simulation is a simulation. -/
theorem TotalPS.PSimulates.toSimulates {L : Word → Bool} {g f : TotalPS L}
    (h : g.PSimulates f) : g.Simulates f := by
  rcases h with ⟨t, ht, heq⟩
  rcases ht with ⟨wt⟩
  refine ⟨wt.coeff, wt.deg, fun w => ⟨t w, heq w, wt.len_le w⟩⟩

/-- Reflexivity of `TotalPS.Simulates`. -/
theorem TotalPS.Simulates.refl {L : Word → Bool} (f : TotalPS L) : f.Simulates f :=
  ⟨1, 1, fun w => ⟨w, rfl, by simp⟩⟩

/-- Reflexivity of `TotalPS.PSimulates`. -/
theorem TotalPS.PSimulates.refl {L : Word → Bool} (f : TotalPS L) : f.PSimulates f :=
  ⟨fun w => w, core_id, fun _ => rfl⟩

/-- Transitivity of `TotalPS.Simulates`. -/
theorem TotalPS.Simulates.trans {L : Word → Bool} {h g f : TotalPS L}
    (h1 : h.Simulates g) (h2 : g.Simulates f) : h.Simulates f := by
  rcases h1 with ⟨c1, d1, hs1⟩
  rcases h2 with ⟨c2, d2, hs2⟩
  refine ⟨c1 * (c2 + 2) ^ d1, (d2 + 1) * d1, fun w => ?_⟩
  rcases hs2 w with ⟨y2, hy2, hlen2⟩
  rcases hs1 y2 with ⟨y1, hy1, hlen1⟩
  refine ⟨y1, hy1.trans hy2, ?_⟩
  have hcb := poly_comp_bound hlen2 hlen1
  simpa only [Nat.mul_assoc] using hcb

/-- Transitivity of `TotalPS.PSimulates`. -/
theorem TotalPS.PSimulates.trans {L : Word → Bool} {h g f : TotalPS L}
    (h1 : h.PSimulates g) (h2 : g.PSimulates f) : h.PSimulates f := by
  rcases h1 with ⟨t1, ht1, he1⟩
  rcases h2 with ⟨t2, ht2, he2⟩
  exact ⟨fun w => t1 (t2 w), core_comp ht1 ht2, fun w => (he1 (t2 w)).trans (he2 w)⟩

/-- Optimality of a `TotalPS` proof system. -/
def TotalPS.IsOptimal {L : Word → Bool} (f : TotalPS L) : Prop :=
  ∀ g : TotalPS L, f.Simulates g

/-- `p`-Optimality of a `TotalPS` proof system. -/
def TotalPS.IsPOptimal {L : Word → Bool} (f : TotalPS L) : Prop :=
  ∀ g : TotalPS L, f.PSimulates g

/-- Every `p`-optimal `TotalPS` proof system is optimal. -/
theorem TotalPS.IsPOptimal.toIsOptimal {L : Word → Bool} {f : TotalPS L}
    (h : f.IsPOptimal) : f.IsOptimal :=
  fun g => (h g).toSimulates

/-- Language `L` admits an optimal `TotalPS` proof system. -/
def HasOptimalPS (L : Word → Bool) : Prop :=
  ∃ f : TotalPS L, f.IsOptimal

/-- Language `L` admits a `p`-optimal `TotalPS` proof system. -/
def HasPOptimalPS (L : Word → Bool) : Prop :=
  ∃ f : TotalPS L, f.IsPOptimal

/-- Complexity class `𝒞` has optimal proof systems for all its nonempty languages. -/
def ClassHasOptimalPS (𝒞 : (Word → Bool) → Prop) : Prop :=
  ∀ L : Word → Bool, 𝒞 L → (∃ x, L x = true) → HasOptimalPS L

/-- Complexity class `𝒞` has `p`-optimal proof systems for all its nonempty languages. -/
def ClassHasPOptimalPS (𝒞 : (Word → Bool) → Prop) : Prop :=
  ∀ L : Word → Bool, 𝒞 L → (∃ x, L x = true) → HasPOptimalPS L

/-- Polynomial-time many-one reducibility (`A ≤_m^p B`). -/
def ManyOnePolyReduces (A B : Word → Bool) : Prop :=
  ∃ r : Word → Word, CorePolyTimeFn r ∧ ∀ x : Word, A x = B (r x)

/-- Reflexivity of `ManyOnePolyReduces`. -/
theorem ManyOnePolyReduces.refl (A : Word → Bool) : ManyOnePolyReduces A A :=
  ⟨fun x => x, core_id, fun _ => rfl⟩

/-- Transitivity of `ManyOnePolyReduces`. -/
theorem ManyOnePolyReduces.trans {A B C : Word → Bool}
    (h1 : ManyOnePolyReduces A B) (h2 : ManyOnePolyReduces B C) :
    ManyOnePolyReduces A C := by
  rcases h1 with ⟨r1, hr1, he1⟩
  rcases h2 with ⟨r2, hr2, he2⟩
  exact ⟨fun x => r2 (r1 x), core_comp hr2 hr1, fun x => (he1 x).trans (he2 (r1 x))⟩

/-- If `A` reduces to `B` and `A` has a `TotalPS` while `B` is nonempty (automatically if `A` has
a `TotalPS`!), or `B` has a `TotalPS`, constructibility transfers cleanly. -/
theorem ManyOnePolyReduces.nonempty {A B : Word → Bool} (h : ManyOnePolyReduces A B)
    (hne : ∃ x, A x = true) : ∃ y, B y = true := by
  rcases h with ⟨r, _, he⟩
  rcases hne with ⟨x, hx⟩
  exact ⟨r x, (he x).symm.trans hx⟩

/-- Converting any `TotalPS L` into a `ClockedVerifierFor L`. -/
noncomputable def clockedVerifierOfTotalPS {L : Word → Bool} (f : TotalPS L) :
    ClockedVerifierFor L :=
  let verPred : Word → Bool := fun z =>
    decide (pairWord (fstWord z) (sndWord z) = z) && decide (f.fn (sndWord z) = fstWord z)
  have hPred : CorePolyTimeFn (fun z => [verPred z]) :=
    core_and_pred
      (core_eq_pred (core_pair core_fst core_snd) core_id)
      (core_eq_pred (core_comp f.poly core_snd) core_fst)
  let w := bmDeciderWitnessOfCore hPred
  { prog := w.prog
    c := w.coeff
    k := w.deg
    total := fun z => ⟨verPred z, w.spec z⟩
    sound := fun x pf hev => by
      have hs := w.spec (pairProof x pf)
      change BinaryMachine.evaluate w.prog (pairWord x pf)
          (w.coeff * ((pairWord x pf).length + 1) ^ w.deg) = some (verPred (pairWord x pf)) at hs
      change BinaryMachine.evaluate w.prog (pairWord x pf)
          (w.coeff * ((pairWord x pf).length + 1) ^ w.deg) = some true at hev
      rw [hev] at hs
      have hvt : verPred (pairWord x pf) = true := Option.some.inj hs.symm
      dsimp only [verPred] at hvt
      simp only [Bool.and_eq_true, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord] at hvt
      rw [← hvt.2]
      exact f.sound pf
    complete := fun x hLx => by
      rcases f.complete x hLx with ⟨pf, hpf⟩
      refine ⟨pf, ?_⟩
      have hs := w.spec (pairProof x pf)
      change BinaryMachine.evaluate w.prog (pairWord x pf)
          (w.coeff * ((pairWord x pf).length + 1) ^ w.deg) =
          some (verPred (pairWord x pf)) at hs
      have hvt : verPred (pairWord x pf) = true := by
        dsimp only [verPred]
        simp [fstWord_pairWord, sndWord_pairWord, hpf]
      rw [hvt] at hs
      exact hs }

/-- Converting any `ClockedVerifierFor L` (with witness `x₀` in `L`) into a `TotalPS L`. -/
noncomputable def totalPSOfClockedVerifier {L : Word → Bool}
    (V : ClockedVerifierFor L) {x₀ : Word} (hx₀ : L x₀ = true) : TotalPS L :=
  let code := encBMProg V.prog
  let budFn : Word → Word := fun w => unaryPoly V.c V.k (pairWord (fstWord w) (sndWord w))
  have hbud : CorePolyTimeFn budFn :=
    core_unaryPoly V.c V.k (core_pair core_fst core_snd)
  let okFn : Word → Word := fun w =>
    encodeOptBool (evalBMCodeDecision code (pairWord (fstWord w) (sndWord w)) (budFn w).length)
  have hok : CorePolyTimeFn okFn :=
    core_evalBMCodeDecision_of_budget (core_const code) (core_pair core_fst core_snd) hbud
  let accPred : Word → Bool := fun w => okFn w == encodeOptBool (some true)
  have hacc : CorePolyTimeFn (fun w => [accPred w]) := by
    have he := core_eq_pred hok (core_const (encodeOptBool (some true)))
    refine he.of_eq fun w => ?_
    simp [accPred, Bool.beq_eq_decide_eq]
  let fn : Word → Word := fun w => if accPred w then fstWord w else x₀
  have hfn : CorePolyTimeFn fn :=
    core_cond_word hacc core_fst (core_const x₀)
  { fn := fn
    poly := hfn
    sound := fun w => by
      dsimp only [fn]
      split_ifs with h
      · have hdec : okFn w = encodeOptBool (some true) := by
          simpa [accPred] using h
        dsimp only [okFn, code, budFn] at hdec
        rw [evalBMCodeDecision_encBMProg, unaryPoly_length] at hdec
        have hopt : BinaryMachine.evaluate V.prog (pairProof (fstWord w) (sndWord w))
            (V.c * ((pairProof (fstWord w) (sndWord w)).length + 1) ^ V.k) = some true := by
          cases hev : BinaryMachine.evaluate V.prog (pairWord (fstWord w) (sndWord w))
              (V.c * ((pairWord (fstWord w) (sndWord w)).length + 1) ^ V.k) with
          | none => rw [hev] at hdec; cases hdec
          | some b =>
              rw [hev] at hdec
              cases b
              · simp [encodeOptBool] at hdec
              · exact hev
        exact V.sound (fstWord w) (sndWord w) hopt
      · exact hx₀
    complete := fun x hLx => by
      rcases V.complete x hLx with ⟨pf, hev⟩
      refine ⟨pairWord x pf, ?_⟩
      have hok_eq : okFn (pairWord x pf) = encodeOptBool (some true) := by
        dsimp only [okFn, code, budFn]
        rw [fstWord_pairWord, sndWord_pairWord, evalBMCodeDecision_encBMProg, unaryPoly_length]
        have hev' : BinaryMachine.evaluate V.prog (pairWord x pf)
            (V.c * ((pairWord x pf).length + 1) ^ V.k) = some true := hev
        rw [hev']
      have hacc_true : accPred (pairWord x pf) = true := by
        simp [accPred, hok_eq]
      dsimp only [fn]
      simp only [hacc_true, ↓reduceIte, fstWord_pairWord] }

/-- Converting any `TotalPS L` directly into a `BKM09.AdviceFreePS L`. -/
def adviceFreePSOfTotalPS {L : Word → Bool} (f : TotalPS L) : AdviceFreePS L where
  trans := fun z => some (f.fn (fstWord z))
  trans_fp := by
    rw [bmPartialPolyTimeFn_iff_core]
    have hcomp : CorePolyTimeFn (fun z => true :: f.fn (fstWord z)) :=
      core_comp (core_consBit true) (core_comp f.poly core_fst)
    refine hcomp.of_eq fun z => rfl
  adv := fun _ => []
  adv_len := fun _ => by simp
  sound := fun π x h => by
    simp only [Option.some.injEq] at h
    rw [← h]
    exact f.sound (fstWord (pairWord π []))
  complete := fun x hx => by
    rcases f.complete x hx with ⟨π, hπ⟩
    exact ⟨π, by simp [fstWord_pairWord, hπ]⟩

/-- Converting any `BKM09.AdviceFreePS L` (with witness `x₀` in `L`) into a `TotalPS L`. -/
noncomputable def totalPSOfAdviceFreePS {L : Word → Bool}
    (f : AdviceFreePS L) {x₀ : Word} (hx₀ : L x₀ = true) : TotalPS L :=
  let hcore : CorePolyTimeFn (fun w => encodeOptWord (f.trans w)) :=
    (bmPartialPolyTimeFn_iff_core f.trans).mp f.trans_fp
  let transPairFn : Word → Word := fun w =>
    encodeOptWord (f.trans (pairWord w (f.adv w.length)))
  have hAdvNil : ∀ n, f.adv n = [] := fun n => List.eq_nil_of_length_eq_zero (by simpa using f.adv_len n)
  have htransPair : CorePolyTimeFn transPairFn := by
    refine (core_comp hcore (core_pair core_id (core_const []))).of_eq fun w => ?_
    simp [transPairFn, hAdvNil]
  let isSomePred : Word → Bool := fun w => !(transPairFn w).isEmpty
  have hisSome : CorePolyTimeFn (fun w => [isSomePred w]) :=
    core_not_pred (core_isEmpty_pred htransPair)
  let fn : Word → Word := fun w =>
    if isSomePred w then (transPairFn w).tail else x₀
  have hfn : CorePolyTimeFn fn :=
    core_cond_word hisSome (core_comp core_tailW htransPair) (core_const x₀)
  { fn := fn
    poly := hfn
    sound := fun w => by
      dsimp only [fn]
      split_ifs with h
      · cases htr : f.trans (pairWord w (f.adv w.length)) with
        | none =>
            have h1 : isSomePred w = false := by
              simp [isSomePred, transPairFn, htr, encodeOptWord]
            rw [h1] at h
            cases h
        | some x =>
            have htail : (transPairFn w).tail = x := by
              simp [transPairFn, htr, encodeOptWord]
            rw [htail]
            exact f.sound w x htr
      · exact hx₀
    complete := fun x hLx => by
      rcases f.complete x hLx with ⟨π, hπ⟩
      refine ⟨π, ?_⟩
      have hs : isSomePred π = true := by
        simp [isSomePred, transPairFn, hπ, encodeOptWord]
      dsimp only [fn]
      simp only [hs, ↓reduceIte]
      simp [transPairFn, hπ, encodeOptWord] }

/-- `totalPSOfClockedVerifier` produces `x` on any accepted `pairWord x pf`. -/
theorem totalPSOfClockedVerifier_complete_with_pf {L : Word → Bool}
    (V : ClockedVerifierFor L) {x₀ : Word} (hx₀ : L x₀ = true) (x pf : Word)
    (hev : BinaryMachine.evaluate V.prog (pairProof x pf)
      (V.c * ((pairProof x pf).length + 1) ^ V.k) = some true) :
    (totalPSOfClockedVerifier V hx₀).fn (pairWord x pf) = x := by
  dsimp only [totalPSOfClockedVerifier]
  have hev2 : evalBMCodeDecision (encBMProg V.prog)
      (pairWord (fstWord (pairWord x pf)) (sndWord (pairWord x pf)))
      (unaryPoly V.c V.k (pairWord (fstWord (pairWord x pf)) (sndWord (pairWord x pf)))).length =
      some true := by
    rw [fstWord_pairWord, sndWord_pairWord, evalBMCodeDecision_encBMProg, unaryPoly_length]
    exact hev
  change (if (encodeOptBool (evalBMCodeDecision (encBMProg V.prog)
      (pairWord (fstWord (pairWord x pf)) (sndWord (pairWord x pf)))
      (unaryPoly V.c V.k (pairWord (fstWord (pairWord x pf)) (sndWord (pairWord x pf)))).length) ==
      encodeOptBool (some true)) = true then fstWord (pairWord x pf) else x₀) = x
  rw [hev2]
  simp [fstWord_pairWord]

/-- Simulation between `TotalPS` systems induces `BKM09.psSimulates` on `AdviceFreePS`. -/
theorem TotalPS.Simulates.toAdviceFree {L : Word → Bool} {g f : TotalPS L}
    (h : g.Simulates f) :
    psSimulates (adviceFreePSOfTotalPS g).toSemantic (adviceFreePSOfTotalPS f).toSemantic := by
  rcases h with ⟨c, d, hsim⟩
  refine ⟨c, d, fun π x hev => ?_⟩
  have heq : f.fn π = x := by
    change some (f.fn (fstWord (pairWord π []))) = some x at hev
    rw [fstWord_pairWord] at hev
    exact Option.some.inj hev
  rcases hsim π with ⟨y, hy, hylen⟩
  refine ⟨y, hylen, ?_⟩
  change some (g.fn (fstWord (pairWord y []))) = some x
  rw [fstWord_pairWord, hy, heq]

/-- `[KMT03]` Proposition 2 (`Simulates` / optimal case): if `A ≤_m^p B`, `A` admits a base
proof system `f_A : TotalPS A`, and `B` has an optimal proof system, then `A` has an optimal
proof system. -/
theorem kmt03_prop2_optimal {A B : Word → Bool}
    (hred : ManyOnePolyReduces A B) (f_A : TotalPS A) (hB : HasOptimalPS B) :
    HasOptimalPS A := by
  rcases hred with ⟨r, hr, hAB⟩
  rcases hB with ⟨g, hg⟩
  let h_fn : Word → Word := fun w =>
    match w with
    | [] => f_A.fn []
    | false :: w' => f_A.fn w'
    | true :: w' =>
        let x := fstWord w'
        let pf := sndWord w'
        if decide (g.fn pf = r x) then x else f_A.fn []
  have hh_poly : CorePolyTimeFn h_fn := by
    have hbranchT : CorePolyTimeFn (fun w' =>
        if decide (g.fn (sndWord w') = r (fstWord w')) then fstWord w' else f_A.fn []) :=
      core_cond_word
        (core_eq_pred (core_comp g.poly core_snd) (core_comp hr core_fst))
        core_fst (core_const (f_A.fn []))
    have hmain := core_cond_word (core_isEmpty_pred core_id)
      (core_const (f_A.fn []))
      (core_cond_word (core_headD_bool core_id)
        (core_comp hbranchT core_tailW)
        (core_comp f_A.poly core_tailW))
    refine hmain.of_eq fun w => ?_
    cases w with
    | nil => simp [h_fn]
    | cons b bs =>
        cases b
        · simp [h_fn]
        · by_cases hq : g.fn (sndWord bs) = r (fstWord bs) <;> simp [h_fn, hq]
  let h_ps : TotalPS A :=
    { fn := h_fn
      poly := hh_poly
      sound := fun w => by
        cases w with
        | nil => exact f_A.sound []
        | cons b bs =>
            cases b
            · exact f_A.sound bs
            · dsimp only [h_fn]
              split_ifs with heq
              · have heq' : g.fn (sndWord bs) = r (fstWord bs) := decide_eq_true_eq.mp heq
                rw [hAB (fstWord bs), ← heq']
                exact g.sound (sndWord bs)
              · exact f_A.sound []
      complete := fun x hx => by
        rcases f_A.complete x hx with ⟨w, hw⟩
        exact ⟨false :: w, by simpa [h_fn] using hw⟩ }
  refine ⟨h_ps, fun f => ?_⟩
  let fB_fn : Word → Word := fun w =>
    match w with
    | [] => r (f_A.fn [])
    | false :: w' => r (f.fn w')
    | true :: w' => g.fn w'
  have hfB_poly : CorePolyTimeFn fB_fn := by
    have hmain := core_cond_word (core_isEmpty_pred core_id)
      (core_const (r (f_A.fn [])))
      (core_cond_word (core_headD_bool core_id)
        (core_comp g.poly core_tailW)
        (core_comp hr (core_comp f.poly core_tailW)))
    refine hmain.of_eq fun w => ?_
    cases w with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  let fB : TotalPS B :=
    { fn := fB_fn
      poly := hfB_poly
      sound := fun w => by
        cases w with
        | nil => rw [← hAB]; exact f_A.sound []
        | cons b bs =>
            cases b
            · rw [← hAB]; exact f.sound bs
            · exact g.sound bs
      complete := fun y hy => by
        rcases g.complete y hy with ⟨w, hw⟩
        exact ⟨true :: w, hw⟩ }
  rcases hg fB with ⟨c, d, hsim⟩
  rcases f.poly with ⟨wf⟩
  refine ⟨2 * wf.coeff + c * 2 ^ d + 2, max wf.deg d, fun w => ?_⟩
  rcases hsim (false :: w) with ⟨y, hy, hylen⟩
  refine ⟨true :: pairWord (f.fn w) y, ?_, ?_⟩
  · have hy' : g.fn y = r (f.fn w) := hy
    simp [h_ps, h_fn, fstWord_pairWord, sndWord_pairWord, hy']
  · have hfl : (f.fn w).length ≤ wf.coeff * (w.length + 1) ^ wf.deg := wf.len_le w
    have hy2 : y.length ≤ c * 2 ^ d * (w.length + 1) ^ d := by
      have hpow : (w.length + 2) ^ d ≤ 2 ^ d * (w.length + 1) ^ d := by
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left (by omega) d
      simp only [List.length_cons] at hylen
      calc
        y.length ≤ c * (w.length + 2) ^ d := hylen
        _ ≤ c * (2 ^ d * (w.length + 1) ^ d) := Nat.mul_le_mul_left c hpow
        _ = c * 2 ^ d * (w.length + 1) ^ d := by ring
    have hpow1 : (w.length + 1) ^ wf.deg ≤ (w.length + 1) ^ max wf.deg d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hpow2 : (w.length + 1) ^ d ≤ (w.length + 1) ^ max wf.deg d :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
    have h1 : (f.fn w).length ≤ wf.coeff * (w.length + 1) ^ max wf.deg d :=
      le_trans hfl (Nat.mul_le_mul_left wf.coeff hpow1)
    have h1x2 : 2 * (f.fn w).length ≤ (2 * wf.coeff) * (w.length + 1) ^ max wf.deg d := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left 2 h1
    have h2 : y.length ≤ c * 2 ^ d * (w.length + 1) ^ max wf.deg d :=
      le_trans hy2 (Nat.mul_le_mul_left (c * 2 ^ d) hpow2)
    have hone : 1 ≤ (w.length + 1) ^ max wf.deg d := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [List.length_cons, pairWord_length]
    simp only [Nat.add_mul]
    omega

/-- `[KMT03]` Proposition 2 (`PSimulates` / `p`-optimal case): if `A ≤_m^p B`, `A` admits a base
proof system `f_A : TotalPS A`, and `B` has a `p`-optimal proof system, then `A` has a
`p`-optimal proof system. -/
theorem kmt03_prop2_pOptimal {A B : Word → Bool}
    (hred : ManyOnePolyReduces A B) (f_A : TotalPS A) (hB : HasPOptimalPS B) :
    HasPOptimalPS A := by
  rcases hred with ⟨r, hr, hAB⟩
  rcases hB with ⟨g, hg⟩
  let h_fn : Word → Word := fun w =>
    match w with
    | [] => f_A.fn []
    | false :: w' => f_A.fn w'
    | true :: w' =>
        let x := fstWord w'
        let pf := sndWord w'
        if decide (g.fn pf = r x) then x else f_A.fn []
  have hh_poly : CorePolyTimeFn h_fn := by
    have hbranchT : CorePolyTimeFn (fun w' =>
        if decide (g.fn (sndWord w') = r (fstWord w')) then fstWord w' else f_A.fn []) :=
      core_cond_word
        (core_eq_pred (core_comp g.poly core_snd) (core_comp hr core_fst))
        core_fst (core_const (f_A.fn []))
    have hmain := core_cond_word (core_isEmpty_pred core_id)
      (core_const (f_A.fn []))
      (core_cond_word (core_headD_bool core_id)
        (core_comp hbranchT core_tailW)
        (core_comp f_A.poly core_tailW))
    refine hmain.of_eq fun w => ?_
    cases w with
    | nil => simp [h_fn]
    | cons b bs =>
        cases b
        · simp [h_fn]
        · by_cases hq : g.fn (sndWord bs) = r (fstWord bs) <;> simp [h_fn, hq]
  let h_ps : TotalPS A :=
    { fn := h_fn
      poly := hh_poly
      sound := fun w => by
        cases w with
        | nil => exact f_A.sound []
        | cons b bs =>
            cases b
            · exact f_A.sound bs
            · dsimp only [h_fn]
              split_ifs with heq
              · have heq' : g.fn (sndWord bs) = r (fstWord bs) := decide_eq_true_eq.mp heq
                rw [hAB (fstWord bs), ← heq']
                exact g.sound (sndWord bs)
              · exact f_A.sound []
      complete := fun x hx => by
        rcases f_A.complete x hx with ⟨w, hw⟩
        exact ⟨false :: w, by simpa [h_fn] using hw⟩ }
  refine ⟨h_ps, fun f => ?_⟩
  let fB_fn : Word → Word := fun w =>
    match w with
    | [] => r (f_A.fn [])
    | false :: w' => r (f.fn w')
    | true :: w' => g.fn w'
  have hfB_poly : CorePolyTimeFn fB_fn := by
    have hmain := core_cond_word (core_isEmpty_pred core_id)
      (core_const (r (f_A.fn [])))
      (core_cond_word (core_headD_bool core_id)
        (core_comp g.poly core_tailW)
        (core_comp hr (core_comp f.poly core_tailW)))
    refine hmain.of_eq fun w => ?_
    cases w with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  let fB : TotalPS B :=
    { fn := fB_fn
      poly := hfB_poly
      sound := fun w => by
        cases w with
        | nil => rw [← hAB]; exact f_A.sound []
        | cons b bs =>
            cases b
            · rw [← hAB]; exact f.sound bs
            · exact g.sound bs
      complete := fun y hy => by
        rcases g.complete y hy with ⟨w, hw⟩
        exact ⟨true :: w, hw⟩ }
  rcases hg fB with ⟨tB, htB, hteq⟩
  refine ⟨fun w => true :: pairWord (f.fn w) (tB (false :: w)),
    core_comp (core_consBit true) (core_pair f.poly (core_comp htB (core_consBit false))),
    fun w => ?_⟩
  have heq' : g.fn (tB (false :: w)) = r (f.fn w) := hteq (false :: w)
  simp [h_ps, h_fn, fstWord_pairWord, sndWord_pairWord, heq']

/-- Class `≤_m^p`-completeness predicate. -/
def IsClassComplete (𝒞 : (Word → Bool) → Prop) (K : Word → Bool) : Prop :=
  𝒞 K ∧ ∀ L : Word → Bool, 𝒞 L → ManyOnePolyReduces L K

/-- `[KMT03]` Corollary 3 (`Simulates` / optimal case): if `K` is `≤_m^p`-complete for `𝒞` and
every nonempty `L ∈ 𝒞` has a `TotalPS`, then `K` has an optimal proof system iff every nonempty
`L ∈ 𝒞` does (assuming `K` is nonempty). -/
theorem kmt03_cor3_complete_optimal {𝒞 : (Word → Bool) → Prop} {K : Word → Bool}
    (hK : IsClassComplete 𝒞 K) (hne : ∃ x, K x = true)
    (hBase : ∀ L : Word → Bool, 𝒞 L → (∃ x, L x = true) → Nonempty (TotalPS L)) :
    HasOptimalPS K ↔ ClassHasOptimalPS 𝒞 := by
  constructor
  · intro hopt L hL hneL
    rcases hBase L hL hneL with ⟨fL⟩
    exact kmt03_prop2_optimal (hK.2 L hL) fL hopt
  · intro hC
    exact hC K hK.1 hne

/-- `[KMT03]` Corollary 3 (`PSimulates` / `p`-optimal case): if `K` is `≤_m^p`-complete for `𝒞`
and every nonempty `L ∈ 𝒞` has a `TotalPS`, then `K` has a `p`-optimal proof system iff every
nonempty `L ∈ 𝒞` does (assuming `K` is nonempty). -/
theorem kmt03_cor3_complete_pOptimal {𝒞 : (Word → Bool) → Prop} {K : Word → Bool}
    (hK : IsClassComplete 𝒞 K) (hne : ∃ x, K x = true)
    (hBase : ∀ L : Word → Bool, 𝒞 L → (∃ x, L x = true) → Nonempty (TotalPS L)) :
    HasPOptimalPS K ↔ ClassHasPOptimalPS 𝒞 := by
  constructor
  · intro hpopt L hL hneL
    rcases hBase L hL hneL with ⟨fL⟩
    exact kmt03_prop2_pOptimal (hK.2 L hL) fL hpopt
  · intro hC
    exact hC K hK.1 hne

/-- Tagged disjoint union (`A ⊕ B`) used in `[KMT03]` Proposition 4. -/
def markedJoin (A B : Word → Bool) : Word → Bool
  | [] => false
  | false :: x => A x
  | true :: x => B x

/-- Left embedding `A ≤_m^p A ⊕ B`. -/
theorem manyOnePolyReduces_markedJoin_left (A B : Word → Bool) :
    ManyOnePolyReduces A (markedJoin A B) :=
  ⟨fun x => false :: x, core_consBit false, fun _ => rfl⟩

/-- Right embedding `B ≤_m^p A ⊕ B`. -/
theorem manyOnePolyReduces_markedJoin_right (A B : Word → Bool) :
    ManyOnePolyReduces B (markedJoin A B) :=
  ⟨fun x => true :: x, core_consBit true, fun _ => rfl⟩

/-- Disjoint sum `fA ⊕ fB` of two `TotalPS` systems. -/
def markedJoinPS {A B : Word → Bool} (fA : TotalPS A) (fB : TotalPS B) :
    TotalPS (markedJoin A B) :=
  let fn : Word → Word := fun w =>
    match w with
    | [] => false :: fA.fn []
    | false :: u => false :: fA.fn u
    | true :: u => true :: fB.fn u
  have hfn : CorePolyTimeFn fn := by
    have hmain := core_cond_word (core_isEmpty_pred core_id)
      (core_const (false :: fA.fn []))
      (core_cond_word (core_headD_bool core_id)
        (core_comp (core_consBit true) (core_comp fB.poly core_tailW))
        (core_comp (core_consBit false) (core_comp fA.poly core_tailW)))
    refine hmain.of_eq fun w => ?_
    cases w with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  { fn := fn
    poly := hfn
    sound := fun w => by
      cases w with
      | nil => exact fA.sound []
      | cons b bs =>
          cases b
          · exact fA.sound bs
          · exact fB.sound bs
    complete := fun x hx => by
      cases x with
      | nil => cases hx
      | cons b xs =>
          cases b
          · rcases fA.complete xs hx with ⟨u, hu⟩
            exact ⟨false :: u, by simp [fn, hu]⟩
          · rcases fB.complete xs hx with ⟨u, hu⟩
            exact ⟨true :: u, by simp [fn, hu]⟩ }

private def projJoinLeft {A B : Word → Bool} (fA : TotalPS A)
    (g : TotalPS (markedJoin A B)) : TotalPS A :=
  let fn : Word → Word := fun w =>
    match g.fn w with
    | false :: x => x
    | _ => fA.fn []
  have hfn : CorePolyTimeFn fn := by
    have hpred : CorePolyTimeFn (fun w => [!(g.fn w).isEmpty && !(List.headD (g.fn w) false)]) :=
      core_and_pred (core_not_pred (core_isEmpty_pred g.poly))
        (core_not_pred (core_headD_bool g.poly))
    have hmain := core_cond_word hpred (core_comp core_tailW g.poly) (core_const (fA.fn []))
    refine hmain.of_eq fun w => ?_
    cases hgw : g.fn w with
    | nil => simp [fn, hgw]
    | cons b bs => cases b <;> simp [fn, hgw]
  { fn := fn
    poly := hfn
    sound := fun w => by
      have hs := g.sound w
      dsimp only [fn]
      cases hgw : g.fn w with
      | nil => exact fA.sound []
      | cons b bs =>
          cases b
          · simpa [hgw, markedJoin] using hs
          · exact fA.sound []
    complete := fun x hx => by
      rcases g.complete (false :: x) hx with ⟨w, hw⟩
      exact ⟨w, by simp [fn, hw]⟩ }

private def projJoinRight {A B : Word → Bool} (fB : TotalPS B)
    (g : TotalPS (markedJoin A B)) : TotalPS B :=
  let fn : Word → Word := fun w =>
    match g.fn w with
    | true :: x => x
    | _ => fB.fn []
  have hfn : CorePolyTimeFn fn := by
    have hpred : CorePolyTimeFn (fun w => [!(g.fn w).isEmpty && List.headD (g.fn w) false]) :=
      core_and_pred (core_not_pred (core_isEmpty_pred g.poly)) (core_headD_bool g.poly)
    have hmain := core_cond_word hpred (core_comp core_tailW g.poly) (core_const (fB.fn []))
    refine hmain.of_eq fun w => ?_
    cases hgw : g.fn w with
    | nil => simp [fn, hgw]
    | cons b bs => cases b <;> simp [fn, hgw]
  { fn := fn
    poly := hfn
    sound := fun w => by
      have hs := g.sound w
      dsimp only [fn]
      cases hgw : g.fn w with
      | nil => exact fB.sound []
      | cons b bs =>
          cases b
          · exact fB.sound []
          · simpa [hgw, markedJoin] using hs
    complete := fun x hx => by
      rcases g.complete (true :: x) hx with ⟨w, hw⟩
      exact ⟨w, by simp [fn, hw]⟩ }

/-- `[KMT03]` Proposition 4 (`Simulates` / optimal case): optimal proof systems are closed
under tagged disjoint union `markedJoin A B`. -/
theorem kmt03_prop4_disjointUnion_optimal {A B : Word → Bool}
    (hA : HasOptimalPS A) (hB : HasOptimalPS B) :
    HasOptimalPS (markedJoin A B) := by
  rcases hA with ⟨fA, hfA⟩
  rcases hB with ⟨fB, hfB⟩
  refine ⟨markedJoinPS fA fB, fun g => ?_⟩
  rcases hfA (projJoinLeft fA g) with ⟨c1, d1, h1⟩
  rcases hfB (projJoinRight fB g) with ⟨c2, d2, h2⟩
  refine ⟨max c1 c2 + 1, max d1 d2, fun w => ?_⟩
  have hs := g.sound w
  cases hgw : g.fn w with
  | nil => simp [hgw, markedJoin] at hs
  | cons b xs =>
      cases b
      · rcases h1 w with ⟨y, hy, hylen⟩
        have hy' : fA.fn y = xs := by simpa [projJoinLeft, hgw] using hy
        refine ⟨false :: y, by simp [markedJoinPS, hy'], ?_⟩
        have hpow : (w.length + 1) ^ d1 ≤ (w.length + 1) ^ max d1 d2 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
        have hone : 1 ≤ (w.length + 1) ^ max d1 d2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hc : c1 ≤ max c1 c2 := le_max_left _ _
        have hmul1 : c1 * (w.length + 1) ^ d1 ≤ max c1 c2 * (w.length + 1) ^ max d1 d2 :=
          Nat.mul_le_mul hc hpow
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
      · rcases h2 w with ⟨y, hy, hylen⟩
        have hy' : fB.fn y = xs := by simpa [projJoinRight, hgw] using hy
        refine ⟨true :: y, by simp [markedJoinPS, hy'], ?_⟩
        have hpow : (w.length + 1) ^ d2 ≤ (w.length + 1) ^ max d1 d2 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
        have hone : 1 ≤ (w.length + 1) ^ max d1 d2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hc : c2 ≤ max c1 c2 := le_max_right _ _
        have hmul2 : c2 * (w.length + 1) ^ d2 ≤ max c1 c2 * (w.length + 1) ^ max d1 d2 :=
          Nat.mul_le_mul hc hpow
        rw [List.length_cons, Nat.add_mul, Nat.one_mul]
        omega

/-- `[KMT03]` Proposition 4 (`PSimulates` / `p`-optimal case): `p`-optimal proof systems are
closed under tagged disjoint union `markedJoin A B`. -/
theorem kmt03_prop4_disjointUnion_pOptimal {A B : Word → Bool}
    (hA : HasPOptimalPS A) (hB : HasPOptimalPS B) :
    HasPOptimalPS (markedJoin A B) := by
  rcases hA with ⟨fA, hfA⟩
  rcases hB with ⟨fB, hfB⟩
  refine ⟨markedJoinPS fA fB, fun g => ?_⟩
  rcases hfA (projJoinLeft fA g) with ⟨tA, htA, heqA⟩
  rcases hfB (projJoinRight fB g) with ⟨tB, htB, heqB⟩
  let t : Word → Word := fun w =>
    if List.headD (g.fn w) false then true :: tB w else false :: tA w
  have ht : CorePolyTimeFn t :=
    core_cond_word (core_headD_bool g.poly)
      (core_comp (core_consBit true) htB)
      (core_comp (core_consBit false) htA)
  refine ⟨t, ht, fun w => ?_⟩
  have hs := g.sound w
  cases hgw : g.fn w with
  | nil => simp [hgw, markedJoin] at hs
  | cons b xs =>
      cases b
      · have hy' : fA.fn (tA w) = xs := by simpa [projJoinLeft, hgw] using heqA w
        simp [t, hgw, markedJoinPS, hy']
      · have hy' : fB.fn (tB w) = xs := by simpa [projJoinRight, hgw] using heqB w
        simp [t, hgw, markedJoinPS, hy']

/-- `[KMT03]` Proposition 4 / Corollary 5 (union with `P`): if `A` has a `p`-optimal proof system
and `Q ∈ InBM_P`, then `A ∪ Q` has a `p`-optimal proof system. -/
theorem kmt03_prop4_union_P_pOptimal {A Q : Word → Bool}
    (hA : HasPOptimalPS A) (hQ : CorePolyTimeFn (fun x => [Q x])) :
    HasPOptimalPS (fun x => A x || Q x) := by
  rcases hA with ⟨fA, hfA⟩
  let fn : Word → Word := fun w =>
    match w with
    | [] => fA.fn []
    | false :: u => fA.fn u
    | true :: x => if Q x then x else fA.fn []
  have hfn : CorePolyTimeFn fn := by
    have hT := core_cond_word (core_comp_pred hQ core_tailW) core_tailW (core_const (fA.fn []))
    have hmain := core_cond_word (core_isEmpty_pred core_id) (core_const (fA.fn []))
      (core_cond_word (core_headD_bool core_id) hT (core_comp fA.poly core_tailW))
    refine hmain.of_eq fun w => ?_
    cases w with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  let fU : TotalPS (fun x => A x || Q x) :=
    { fn := fn
      poly := hfn
      sound := fun w => by
        cases w with
        | nil => simp [fn, fA.sound []]
        | cons b bs =>
            cases b
            · simp [fn, fA.sound bs]
            · dsimp only [fn]
              split_ifs with hq
              · simp [hq]
              · simp [fA.sound []]
      complete := fun x hx => by
        simp only [Bool.or_eq_true] at hx
        rcases hx with hAx | hQx
        · rcases fA.complete x hAx with ⟨u, hu⟩
          exact ⟨false :: u, by simp [fn, hu]⟩
        · exact ⟨true :: x, by simp [fn, hQx]⟩ }
  refine ⟨fU, fun g => ?_⟩
  let gA_fn : Word → Word := fun w =>
    match w with
    | [] => fA.fn []
    | false :: u => fA.fn u
    | true :: u => if Q (g.fn u) then fA.fn [] else g.fn u
  have hgA_poly : CorePolyTimeFn gA_fn := by
    have hT := core_cond_word (core_comp_pred hQ (core_comp g.poly core_tailW))
      (core_const (fA.fn [])) (core_comp g.poly core_tailW)
    have hmain := core_cond_word (core_isEmpty_pred core_id) (core_const (fA.fn []))
      (core_cond_word (core_headD_bool core_id) hT (core_comp fA.poly core_tailW))
    refine hmain.of_eq fun w => ?_
    cases w with
    | nil => rfl
    | cons b bs => cases b <;> rfl
  let gA : TotalPS A :=
    { fn := gA_fn
      poly := hgA_poly
      sound := fun w => by
        cases w with
        | nil => exact fA.sound []
        | cons b bs =>
            cases b
            · exact fA.sound bs
            · dsimp only [gA_fn]
              split_ifs with hq
              · exact fA.sound []
              · have hs := g.sound bs
                simp only [Bool.or_eq_true] at hs
                rcases hs with hAs | hQs
                · exact hAs
                · simp [hq] at hQs
      complete := fun x hx => by
        rcases fA.complete x hx with ⟨u, hu⟩
        exact ⟨false :: u, by simpa [gA_fn] using hu⟩ }
  rcases hfA gA with ⟨tA, htA, heqA⟩
  let t : Word → Word := fun w =>
    if Q (g.fn w) then true :: g.fn w else false :: tA (true :: w)
  have ht : CorePolyTimeFn t :=
    core_cond_word (core_comp_pred hQ g.poly)
      (core_comp (core_consBit true) g.poly)
      (core_comp (core_consBit false) (core_comp htA (core_consBit true)))
  refine ⟨t, ht, fun w => ?_⟩
  dsimp only [t]
  split_ifs with hq
  · simp [fU, fn, hq]
  · have hAeq : fA.fn (tA (true :: w)) = g.fn w := by
      have := heqA (true :: w)
      simpa [gA, gA_fn, hq] using this
    simp [fU, fn, hAeq]

/-- `[KMT03]` Proposition 4 / Corollary 5 (intersection with `P`): if `A` has a `p`-optimal
proof system, `Q ∈ InBM_P`, and `A ∩ Q` is nonempty, then `A ∩ Q` has a `p`-optimal proof system. -/
theorem kmt03_prop4_inter_P_pOptimal {A Q : Word → Bool}
    (hA : HasPOptimalPS A) (hQ : CorePolyTimeFn (fun x => [Q x]))
    {x₀ : Word} (hx₀ : A x₀ = true ∧ Q x₀ = true) :
    HasPOptimalPS (fun x => A x && Q x) := by
  rcases hA with ⟨fA, hfA⟩
  let fBase : TotalPS (fun x => A x && Q x) :=
    { fn := fun w => if Q (fA.fn w) then fA.fn w else x₀
      poly := core_cond_word (core_comp_pred hQ fA.poly) fA.poly (core_const x₀)
      sound := fun w => by
        split_ifs with hq
        · simp [fA.sound w, hq]
        · simp [hx₀.1, hx₀.2]
      complete := fun x hx => by
        simp only [Bool.and_eq_true] at hx
        rcases fA.complete x hx.1 with ⟨w, hw⟩
        exact ⟨w, by simp [hw, hx.2]⟩ }
  by_cases hall : ∀ z : Word, A z = true
  · let fP : TotalPS (fun x => A x && Q x) :=
      { fn := fun w => if Q w then w else x₀
        poly := core_cond_word hQ core_id (core_const x₀)
        sound := fun w => by
          split_ifs with hq <;> simp [hall, hq, hx₀.2]
        complete := fun x hx => by
          simp only [Bool.and_eq_true] at hx
          exact ⟨x, by simp [hx.2]⟩ }
    refine ⟨fP, fun g => ⟨g.fn, g.poly, fun w => ?_⟩⟩
    have hg := g.sound w
    simp only [Bool.and_eq_true] at hg
    simp [fP, hg.2]
  · simp only [not_forall, Bool.not_eq_true] at hall
    rcases hall with ⟨z₀, hz₀⟩
    have hred : ManyOnePolyReduces (fun x => A x && Q x) A :=
      ⟨fun x => if Q x then x else z₀,
        core_cond_word hQ core_id (core_const z₀),
        fun x => by by_cases hq : Q x = true <;> simp [hq, hz₀]⟩
    exact kmt03_prop2_pOptimal hred fBase ⟨fA, hfA⟩

/-- Membership in an explicit finite list `S : List Word` lies in `CorePolyTimeFn`. -/
theorem core_memList (S : List Word) : CorePolyTimeFn (fun w => [decide (w ∈ S)]) := by
  induction S with
  | nil => simpa using core_const [false]
  | cons u us ih =>
      have h1 := core_or_pred (core_eq_pred core_id (core_const u)) ih
      refine h1.of_eq fun w => ?_
      simp [List.mem_cons]

/-- `[KMT03]` Corollary 5 (finite-difference invariance): if `A` and `B` agree on all words of
length `≥ N`, and both are nonempty (`xA ∈ A`, `xB ∈ B`), then `A` has a `p`-optimal proof system
iff `B` does. -/
theorem kmt03_cor5_finiteDiff_pOptimal {A B : Word → Bool} (N : Nat)
    (hagree : ∀ x : Word, N ≤ x.length → A x = B x)
    {xA xB : Word} (hxA : A xA = true) (hxB : B xB = true) :
    HasPOptimalPS A ↔ HasPOptimalPS B := by
  have hdir : ∀ {X Y : Word → Bool} (N : Nat),
      (∀ x : Word, N ≤ x.length → X x = Y x) →
      (∃ x, X x = true) → (∃ y, Y y = true) →
      HasPOptimalPS X → HasPOptimalPS Y := by
    intro X Y N hXY ⟨xX, hxX⟩ ⟨xY, hxY⟩ hoptX
    let S_all : List Word := (List.range (2 ^ N)).map bijNatToWord
    let S_X : List Word := S_all.filter (fun w => w.length < N && X w)
    let S_Y : List Word := S_all.filter (fun w => w.length < N && Y w)
    let maskGeN : Word → Bool := fun w => N ≤ w.length
    have hmaskGeN : CorePolyTimeFn (fun w => [maskGeN w]) :=
      core_lenLe (core_const (List.replicate N false)) core_id |>.of_eq fun w => by
        simp [maskGeN, List.length_replicate]
    let Q_Y_short : Word → Bool := fun w => decide (w ∈ S_Y)
    have hQY_short : CorePolyTimeFn (fun w => [Q_Y_short w]) := core_memList S_Y
    have hmem_Sall : ∀ w : Word, w.length < N → w ∈ S_all := by
      intro w hw
      simp only [S_all, List.mem_map, List.mem_range]
      refine ⟨wordToBijNat w, ?_, bijNatToWord_wordToBijNat w⟩
      cases N with
      | zero => omega
      | succ k =>
          have hk : w.length ≤ k := by omega
          have h1 := (wordToBijNat_lt_two_pow_succ_iff w k).mpr hk
          change wordToBijNat w < 2 ^ (k + 1)
          omega
    have hY_eq : ∀ w : Word, Y w = ((X w && maskGeN w) || Q_Y_short w) := by
      intro w
      by_cases hlt : w.length < N
      · have hge : maskGeN w = false := decide_eq_false (by omega)
        have hm : w ∈ S_Y ↔ Y w = true := by
          simp only [S_Y, List.mem_filter, hmem_Sall w hlt, hlt, decide_true, Bool.true_and,
            true_and]
        rw [hge, Bool.and_false, Bool.false_or]
        simp [Q_Y_short, hm]
      · have hge_n : N ≤ w.length := by omega
        have hge : maskGeN w = true := decide_eq_true hge_n
        have hq : Q_Y_short w = false := by
          simp only [Q_Y_short, decide_eq_false_iff_not, S_Y, List.mem_filter, Bool.and_eq_true,
            decide_eq_true_eq]
          rintro ⟨_, hwlt, _⟩
          omega
        rw [hge, hq, Bool.and_true, Bool.or_false, hXY w hge_n]
    have hY_iff : ∀ h : HasPOptimalPS (fun w => (X w && maskGeN w) || Q_Y_short w),
        HasPOptimalPS Y := by
      rintro ⟨f, hf⟩
      refine ⟨⟨f.fn, f.poly, fun w => by rw [hY_eq]; exact f.sound w,
        fun w hw => f.complete w (by rwa [← hY_eq])⟩, fun g =>
          hf ⟨g.fn, g.poly, fun w => by rw [← hY_eq]; exact g.sound w,
            fun w hw => g.complete w (by rwa [hY_eq])⟩⟩
    by_cases hlong : ∃ z, X z = true ∧ maskGeN z = true
    · rcases hlong with ⟨z₀, hz₀⟩
      have hInter := kmt03_prop4_inter_P_pOptimal hoptX hmaskGeN hz₀
      exact hY_iff (kmt03_prop4_union_P_pOptimal hInter hQY_short)
    · have hshortY : ∀ w : Word, Y w = true → w.length < N := by
        intro w hw
        by_contra hge
        have hge' : N ≤ w.length := by omega
        apply hlong
        exact ⟨w, by rw [hXY w hge', hw], decide_eq_true hge'⟩
      have hY_fin : ∀ w : Word, Y w = Q_Y_short w := by
        intro w
        by_cases hlt : w.length < N
        · have hm : w ∈ S_Y ↔ Y w = true := by
            simp only [S_Y, List.mem_filter, hmem_Sall w hlt, hlt, decide_true, Bool.true_and,
              true_and]
          simp [Q_Y_short, hm]
        · have hYf : Y w = false := by
            cases hYw : Y w with
            | false => rfl
            | true => exact False.elim (hlt (hshortY w hYw))
          have hqf : Q_Y_short w = false := by
            simp only [Q_Y_short, decide_eq_false_iff_not, S_Y, List.mem_filter, Bool.and_eq_true,
              decide_eq_true_eq]
            rintro ⟨_, hwlt, _⟩
            omega
          rw [hYf, hqf]
      let fFin : TotalPS Y :=
        { fn := fun w => if Y w then w else xY
          poly := by
            have hY_core : CorePolyTimeFn (fun w => [Y w]) :=
              hQY_short.of_eq fun w => by simp [hY_fin]
            exact core_cond_word hY_core core_id (core_const xY)
          sound := fun w => by split_ifs with hw <;> [exact hw; exact hxY]
          complete := fun w hw => ⟨w, by simp [hw]⟩ }
      exact ⟨fFin, fun g => ⟨g.fn, g.poly, fun w => by simp [fFin, g.sound w]⟩⟩
  exact ⟨fun h => hdir N hagree ⟨xA, hxA⟩ ⟨xB, hxB⟩ h,
    fun h => hdir N (fun x hx => (hagree x hx).symm) ⟨xB, hxB⟩ ⟨xA, hxA⟩ h⟩

/-- `[Egidy23]` Proposition 6 (clock-padded simulation): every `TotalPS L` is `p`-simulated by a
clock-padded `TotalPS L` whose proof pairs explicitly carry a unary fuel string `pad` bounding
the transducer simulation budget linearly in `|w|`. -/
theorem egidy23_prop6_padded_ps {L : Word → Bool} (f : TotalPS L) :
    ∃ f_pad : TotalPS L, f_pad.PSimulates f ∧
      ∃ p : BinaryMachine.Program, ∃ c d : Nat,
        ∀ w : Word, f_pad.fn w =
          if isEncPair2 w && cappedCExpCheck (decPair_2 w) (List.replicate c false)
              (List.replicate d false) (decPair_1 w) then
            (evalBMCodeOutput (encBMProg p) (decPair_1 w) (decPair_2 w).length).getD (f.fn [])
          else f.fn [] := by
  have hbm : BMPolyTimeFn f.fn := (corePolyTimeFn_iff_bmPolyTimeFn f.fn).mp f.poly
  rcases hbm with ⟨w_bm⟩
  let c := w_bm.coeff
  let d := w_bm.deg
  let p := w_bm.prog
  let code := encBMProg p
  let chkPred : Word → Bool := fun w =>
    isEncPair2 w && cappedCExpCheck (decPair_2 w) (List.replicate c false)
      (List.replicate d false) (decPair_1 w)
  have hchk : CorePolyTimeFn (fun w => [chkPred w]) :=
    core_and_pred (core_isEncPair2 core_id)
      (core_cappedCExpCheck (core_decPair_2 core_id)
        (core_const (List.replicate c false)) (core_const (List.replicate d false))
        (core_decPair_1 core_id))
  let evalOut : Word → Word := fun w =>
    encodeOptWord (evalBMCodeOutput code (decPair_1 w) (decPair_2 w).length)
  have hevalOut : CorePolyTimeFn evalOut :=
    core_evalBMCodeOutput_of_budget (core_const code) (core_decPair_1 core_id)
      (core_decPair_2 core_id)
  let fn : Word → Word := fun w =>
    if chkPred w then
      if !(evalOut w).isEmpty then (evalOut w).tail else f.fn []
    else f.fn []
  have hfn : CorePolyTimeFn fn :=
    core_cond_word hchk
      (core_cond_word (core_not_pred (core_isEmpty_pred hevalOut))
        (core_comp core_tailW hevalOut) (core_const (f.fn [])))
      (core_const (f.fn []))
  have hfn_eq : ∀ w : Word, fn w =
      if isEncPair2 w && cappedCExpCheck (decPair_2 w) (List.replicate c false)
          (List.replicate d false) (decPair_1 w) then
        (evalBMCodeOutput (encBMProg p) (decPair_1 w) (decPair_2 w).length).getD (f.fn [])
      else f.fn [] := by
    intro w
    dsimp only [fn, chkPred]
    split_ifs with h1 h2
    · cases hev : evalBMCodeOutput code (decPair_1 w) (decPair_2 w).length with
      | none =>
          have hne : (evalOut w).isEmpty = true := by simp [evalOut, hev, encodeOptWord]
          rw [hne] at h2; cases h2
      | some out =>
          simp [evalOut, code, hev, encodeOptWord]
    · cases hev : evalBMCodeOutput code (decPair_1 w) (decPair_2 w).length with
      | none => rfl
      | some out =>
          have he : (evalOut w).isEmpty = false := by simp [evalOut, hev, encodeOptWord]
          rw [he] at h2; simp at h2
    · rfl
  have hpad_eval : ∀ pf : Word,
      fn (encPair2 pf (unaryPoly (c + 1) (max 1 d) pf)) = f.fn pf := by
    intro pf
    let pad := unaryPoly (c + 1) (max 1 d) pf
    rw [hfn_eq]
    have hchk1 : isEncPair2 (encPair2 pf pad) = true :=
      (isEncPair2_eq_true_iff _).mpr ⟨pf, pad, rfl⟩
    have hchk2 : cappedCExpCheck pad (List.replicate c false) (List.replicate d false) pf = true :=
      (cappedCExpCheck_eq_true_iff _ _ _ _).mpr (by simp [pad])
    rw [(decPair2_encPair2 pf pad).1, (decPair2_encPair2 pf pad).2, hchk1, hchk2]
    have hbd : c * (pf.length + 1) ^ d ≤ pad.length := by
      simp only [pad, unaryPoly_length]
      have hp : (pf.length + 1) ^ d ≤ (pf.length + 1) ^ max 1 d :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
      exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_left _ hp)
    have hev0 : evalBMCodeOutput (encBMProg p) pf (c * (pf.length + 1) ^ d) = some (f.fn pf) := by
      rw [evalBMCodeOutput_encBMProg]
      exact w_bm.spec pf
    have hev := evalBMCodeOutput_mono hev0 hbd
    change (if true && true = true then
      (evalBMCodeOutput (encBMProg p) pf pad.length).getD (f.fn []) else f.fn []) = f.fn pf
    rw [hev]
    rfl
  let f_pad : TotalPS L :=
    { fn := fn
      poly := hfn
      sound := fun w => by
        rw [hfn_eq]
        split_ifs with h
        · simp only [Bool.and_eq_true] at h
          rcases (isEncPair2_eq_true_iff w).mp h.1 with ⟨pf, pad, rfl⟩
          rw [(decPair2_encPair2 pf pad).1, (decPair2_encPair2 pf pad).2] at h ⊢
          have hlen := (cappedCExpCheck_eq_true_iff _ _ _ _).mp h.2
          simp only [List.length_replicate] at hlen
          have hbd : c * (pf.length + 1) ^ d ≤ pad.length := by
            rw [hlen]
            have hp : (pf.length + 1) ^ d ≤ (pf.length + 1) ^ max 1 d :=
              Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
            exact le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_left _ hp)
          have hev0 : evalBMCodeOutput (encBMProg p) pf (c * (pf.length + 1) ^ d) =
              some (f.fn pf) := by
            rw [evalBMCodeOutput_encBMProg]
            exact w_bm.spec pf
          have hev := evalBMCodeOutput_mono hev0 hbd
          change L ((evalBMCodeOutput (encBMProg p) pf pad.length).getD (f.fn [])) = true
          rw [hev]
          exact f.sound pf
        · exact f.sound []
      complete := fun x hx => by
        rcases f.complete x hx with ⟨pf, hpf⟩
        exact ⟨encPair2 pf (unaryPoly (c + 1) (max 1 d) pf), by rw [hpad_eval pf, hpf]⟩ }
  refine ⟨f_pad, ⟨⟨fun pf => encPair2 pf (unaryPoly (c + 1) (max 1 d) pf),
    core_encPair2 core_id (core_unaryPoly (c + 1) (max 1 d) core_id), hpad_eval⟩,
    p, c, d, hfn_eq⟩⟩

end TotalProofSystemsAndKMT03

section UniversalProofSystemAndDPCoDP

/-- Every `CorePolyTimeFn` admits a polynomial upper bound on its output length. -/
theorem corePolyTimeFn_length_le {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ c d : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ d := by
  rcases hf with ⟨w⟩
  refine ⟨w.coeff, w.deg, fun x => ?_⟩
  obtain ⟨r, hr⟩ := w.spec x
  exact le_trans (evalExpr_length_le hr) (Nat.sub_le _ _)

/-- Arithmetic dominance helper: `c * (n + 1) ^ d ≤ (n + 2) ^ (c + d)`. -/
theorem poly_le_base_two_pow (c d n : Nat) :
    c * (n + 1) ^ d ≤ (n + 2) ^ (c + d) := by
  have hc2 : c ≤ 2 ^ c := le_trans (Nat.le_succ c) (two_pow_ge_succ c)
  have h2n : 2 ^ c ≤ (n + 2) ^ c := Nat.pow_le_pow_left (by omega) c
  have hnd : (n + 1) ^ d ≤ (n + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  calc
    c * (n + 1) ^ d ≤ (n + 2) ^ c * (n + 2) ^ d :=
      Nat.mul_le_mul (le_trans hc2 h2n) hnd
    _ = (n + 2) ^ (c + d) := (Nat.pow_add _ _ _).symm

/-- Encoded `BinaryMachine` transducer program extracted from universal proof-system index `a`. -/
def extractFProg (a : Nat) : Word :=
  let aw := bijNatToWord a
  if isEncPair2 aw then decPair_1 aw else []

/-- Clock bound `(n + 2) ^ (max 1 |bijNatToWord a|)` for universal polynomial-time transducer
`univEvalF a` (`[Egidy23]` Prop 1). Since `|bijNatToWord a| ≤ a`, this is dominated by
`(n + 2) ^ (max 1 a)` and is directly witness-checkable from `bijNatToWord a` via
`cappedCExpCheck`. -/
def T_F (a n : Nat) : Nat :=
  (n + 2) ^ (max 1 (bijNatToWord a).length)

/-- `T_F a n ≥ 1` everywhere. -/
theorem T_F_pos (a n : Nat) : 1 ≤ T_F a n :=
  Nat.one_le_pow _ _ (by omega)

/-- Upper bound `T_F a n ≤ (n + 2) ^ (max 1 a)` since `|bijNatToWord a| ≤ a`. -/
theorem T_F_le_pow (a n : Nat) : T_F a n ≤ (n + 2) ^ (max 1 a) :=
  Nat.pow_le_pow_right (by omega)
    (Nat.max_le.mpr ⟨le_max_left _ _, le_trans (bijNatToWord_length_le a) (le_max_right _ _)⟩)

/-- `cappedCExpCheck pad [] a_w (baseW ++ [false]) = true` characterizes `pad.length = T_F`. -/
theorem T_F_eq_capLen (a_w baseW pad : Word) :
    cappedCExpCheck pad [] a_w (baseW ++ [false]) = true ↔
      pad.length = T_F (wordToBijNat a_w) baseW.length := by
  rw [cappedCExpCheck_eq_true_iff]
  simp [T_F, bijNatToWord_wordToBijNat]

/-- Canonical universal enumeration `F_a` (`[Egidy23]` Prop 1) of all polynomial-time
`BinaryMachine` transducers (`Word → Word`). Output length is capped at `T_F a |y|`. -/
def univEvalF (a : Nat) (y : Word) : Word :=
  let raw := (evalBMCodeOutput (extractFProg a) y (T_F a y.length)).getD []
  if raw.length ≤ T_F a y.length then raw else []

/-- Unconditional output length bound `(univEvalF a y).length ≤ T_F a |y|`. -/
theorem univEvalF_length_le (a : Nat) (y : Word) :
    (univEvalF a y).length ≤ T_F a y.length := by
  dsimp only [univEvalF]
  split_ifs with h
  · exact h
  · simp

/-- Unconditional output length bound `(univEvalF a y).length ≤ (|y| + 2) ^ (max 1 a)`. -/
theorem univEvalF_length_le_pow (a : Nat) (y : Word) :
    (univEvalF a y).length ≤ (y.length + 2) ^ (max 1 a) :=
  le_trans (univEvalF_length_le a y) (T_F_le_pow a y.length)

/-- `Option Word.getD []` equals `(encodeOptWord o).tail`. -/
theorem getD_eq_tail_encodeOptWord (o : Option Word) :
    o.getD [] = (encodeOptWord o).tail := by
  cases o <;> rfl

/-- For every fixed `a : Nat`, `univEvalF a` lies in `CorePolyTimeFn` (`[Egidy23]` Prop 1). -/
theorem prop1_univEvalF_core (a : Nat) : CorePolyTimeFn (univEvalF a) := by
  let prog := extractFProg a
  let deg := max 1 (bijNatToWord a).length
  let budFn : Word → Word := fun y => unaryPoly 1 deg (y ++ [false])
  have hbud : CorePolyTimeFn budFn :=
    core_unaryPoly 1 deg (core_append core_id (core_const [false]))
  have hbud_len : ∀ y : Word, (budFn y).length = T_F a y.length := fun y => by
    simp [budFn, unaryPoly, T_F, deg]
  have hraw : CorePolyTimeFn (fun y => (evalBMCodeOutput prog y (budFn y).length).getD []) :=
    (core_comp core_tailW
      (core_evalBMCodeOutput_of_budget (core_const prog) core_id hbud)).of_eq fun y =>
        (getD_eq_tail_encodeOptWord _).symm
  refine (core_cond_word (core_lenLe hraw hbud) hraw core_const_empty).of_eq fun y => ?_
  simp only [univEvalF, prog, hbud_len y, decide_eq_true_eq]

/-- Every `CorePolyTimeFn` admits arbitrarily large indices `a ≥ N` in `univEvalF`. -/
theorem prop1_univEvalF_complete_ge (N : Nat) {g : Word → Word} (hg : CorePolyTimeFn g) :
    ∃ a : Nat, N ≤ a ∧ ∀ y : Word, univEvalF a y = g y := by
  obtain ⟨c_out, d_out, hout⟩ := corePolyTimeFn_length_le hg
  obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn g).mp hg
  let K := max N (max (w.coeff + w.deg) (c_out + d_out))
  let aw := encPair2 (encBMProg w.prog) (List.replicate K false)
  let a := wordToBijNat aw
  have haw : bijNatToWord a = aw := bijNatToWord_wordToBijNat aw
  have his : isEncPair2 aw = true := isEncPair2_encPair2 _ _
  have hprog : extractFProg a = encBMProg w.prog := by
    dsimp only [extractFProg, aw]
    rw [haw, isEncPair2_encPair2]
    exact (decPair2_encPair2 (encBMProg w.prog) (List.replicate K false)).1
  have hK_aw : K ≤ aw.length := by
    simp [aw, encPair2_length]
    omega
  have hK_a : K ≤ a := le_trans hK_aw (length_le_wordToBijNat aw)
  have hK_exp : K ≤ max 1 (bijNatToWord a).length :=
    le_trans hK_aw (by rw [haw]; exact le_max_right _ _)
  refine ⟨a, le_trans (le_max_left _ _) hK_a, fun y => ?_⟩
  have hn2 : 1 ≤ y.length + 2 := by omega
  have hw_le : w.coeff * (y.length + 1) ^ w.deg ≤ T_F a y.length := by
    calc
      w.coeff * (y.length + 1) ^ w.deg ≤ (y.length + 2) ^ (w.coeff + w.deg) :=
        poly_le_base_two_pow _ _ _
      _ ≤ (y.length + 2) ^ K :=
        Nat.pow_le_pow_right hn2 (le_trans (le_max_left _ _) (le_max_right _ _))
      _ ≤ T_F a y.length := Nat.pow_le_pow_right hn2 hK_exp
  have ho_le : (g y).length ≤ T_F a y.length := by
    calc
      (g y).length ≤ c_out * (y.length + 1) ^ d_out := hout y
      _ ≤ (y.length + 2) ^ (c_out + d_out) := poly_le_base_two_pow _ _ _
      _ ≤ (y.length + 2) ^ K :=
        Nat.pow_le_pow_right hn2 (le_trans (le_max_right _ _) (le_max_right _ _))
      _ ≤ T_F a y.length := Nat.pow_le_pow_right hn2 hK_exp
  have hev0 : evalBMCodeOutput (extractFProg a) y (w.coeff * (y.length + 1) ^ w.deg) =
      some (g y) := by
    rw [hprog, evalBMCodeOutput_encBMProg]
    exact w.spec y
  have hev := evalBMCodeOutput_mono hev0 hw_le
  simp [univEvalF, hev, ho_le]

/-- Universal completeness of `univEvalF`: every `CorePolyTimeFn` equals `univEvalF a`
for some `a : Nat` (`[Egidy23]` Prop 1). -/
theorem prop1_univEvalF_complete {g : Word → Word} (hg : CorePolyTimeFn g) :
    ∃ a : Nat, ∀ y : Word, univEvalF a y = g y :=
  let ⟨a, _, ha⟩ := prop1_univEvalF_complete_ge 0 hg
  ⟨a, ha⟩

/-- Step-bounded nondeterministic verifier evaluation: `evalNTM idx x w p` evaluates coded
`BinaryMachine` program `bijNatToWord idx` on `(x, w)` for `p` steps. -/
def evalNTM (idx : Nat) (x w : Word) (p : Nat) : Bool :=
  decide (evalBMCodeDecision (bijNatToWord idx) (pairWord x w) p = some true)

/-- Monotonicity of `evalNTM` acceptance in the step bound `p`. -/
theorem evalNTM_mono {idx : Nat} {x w : Word} {p q : Nat}
    (hpq : p ≤ q) (h : evalNTM idx x w p = true) : evalNTM idx x w q = true := by
  simp only [evalNTM, decide_eq_true_eq] at h ⊢
  exact evalBMCodeDecision_mono h hpq

/-- Computable bounded search `∃ w : Word, |w| ≤ p ∧ evalNTM idx x w p = true`. -/
def ntmWitnessExists (idx : Nat) (x : Word) (p : Nat) : Bool :=
  (List.range (p + 1)).any fun m =>
    (allWordsOfLen m).any fun w => evalNTM idx x w p

/-- Exact characterization of `ntmWitnessExists`. -/
theorem ntmWitnessExists_eq_true_iff (idx : Nat) (x : Word) (p : Nat) :
    ntmWitnessExists idx x p = true ↔
      ∃ w : Word, w.length ≤ p ∧ evalNTM idx x w p = true := by
  simp only [ntmWitnessExists, List.any_eq_true, List.mem_range, mem_allWordsOfLen_iff]
  constructor
  · rintro ⟨m, hm, w, hw, hev⟩
    exact ⟨w, by omega, hev⟩
  · rintro ⟨w, hw, hev⟩
    exact ⟨w.length, by omega, w, rfl, hev⟩

/-- Monotonicity of `ntmWitnessExists` in the bound `p`. -/
theorem ntmWitnessExists_mono {idx : Nat} {x : Word} {p q : Nat}
    (hpq : p ≤ q) (h : ntmWitnessExists idx x p = true) :
    ntmWitnessExists idx x q = true := by
  rcases (ntmWitnessExists_eq_true_iff idx x p).mp h with ⟨w, hw, hev⟩
  exact (ntmWitnessExists_eq_true_iff idx x q).mpr ⟨w, le_trans hw hpq, evalNTM_mono hpq hev⟩

/-- Every `InBM_SigmaP 1` language `L` admits a coded `evalNTM` verifier `idx` and
polynomial padding bound `C * (|x| + 2)^D` such that above ANY `p ≥ C * (|x| + 2)^D`,
`L x = ntmWitnessExists idx x p`. -/
theorem inBM_SigmaP1_to_ntm {L : Word → Bool} (hL : InBM_SigmaP 1 L) :
    ∃ (idx C D : Nat), ∀ x p : Word,
      C * (x.length + 2) ^ D ≤ p.length →
      L x = ntmWitnessExists idx x p.length := by
  rcases hL with ⟨degs, R, hRP, hspec⟩
  let d0 := degs 0
  let R' : Word → Bool := fun z =>
    R z && decide ((sndWord z).length ≤ ((fstWord z).length + 2) ^ d0)
  have hR_core : CorePolyTimeFn (fun z => [R z]) :=
    (inBM_P_iff_corePolyTimeFn R).mp hRP
  have hR'_core : CorePolyTimeFn (fun z => [R' z]) :=
    core_and_pred hR_core
      (core_lenLe core_snd (core_unaryPoly 1 d0 (core_append core_fst (core_const [false]))))
      |>.of_eq fun z => by
        simp [R', unaryPoly, List.length_replicate]
  let w := bmDeciderWitnessOfCore hR'_core
  let idx := wordToBijNat (encBMProg w.prog)
  have hprog : bijNatToWord idx = encBMProg w.prog := bijNatToWord_wordToBijNat _
  let D := max 1 d0 * w.deg + d0
  let C := w.coeff * 5 ^ w.deg + 1
  refine ⟨idx, C, D, fun x p hp => ?_⟩
  have hx2 : 1 ≤ x.length + 2 := by omega
  have hd0_le : (x.length + 2) ^ d0 ≤ C * (x.length + 2) ^ D := by
    have hp0 : (x.length + 2) ^ d0 ≤ (x.length + 2) ^ D :=
      Nat.pow_le_pow_right hx2 (Nat.le_add_left d0 _)
    have hCpos : 1 ≤ C := by omega
    calc
      (x.length + 2) ^ d0 = 1 * (x.length + 2) ^ d0 := (Nat.one_mul _).symm
      _ ≤ C * (x.length + 2) ^ D := Nat.mul_le_mul hCpos hp0
  have hp_d0 : (x.length + 2) ^ d0 ≤ p.length := le_trans hd0_le hp
  apply Bool.eq_iff_iff.mpr
  rw [hspec x, ntmWitnessExists_eq_true_iff]
  dsimp only [altQuantSat]
  constructor
  · rintro ⟨wit, hwit, hRwit⟩
    have hw_pair_le : (pairWord x wit).length + 1 ≤ 5 * (x.length + 2) ^ max 1 d0 := by
      have hx_le : x.length ≤ (x.length + 2) ^ max 1 d0 :=
        le_trans (by omega) (Nat.le_self_pow (by omega) (x.length + 2))
      have hw_le : wit.length ≤ (x.length + 2) ^ max 1 d0 :=
        le_trans hwit (Nat.pow_le_pow_right hx2 (le_max_right 1 d0))
      have h1 : 1 ≤ (x.length + 2) ^ max 1 d0 := Nat.one_le_pow _ _ hx2
      rw [pairWord_length]
      omega
    have htime : w.coeff * ((pairWord x wit).length + 1) ^ w.deg ≤ p.length := by
      have h5 : (5 * (x.length + 2) ^ max 1 d0) ^ w.deg =
          5 ^ w.deg * (x.length + 2) ^ (max 1 d0 * w.deg) := by
        rw [Nat.mul_pow, ← Nat.pow_mul]
      have hpow := Nat.pow_le_pow_left hw_pair_le w.deg
      rw [h5] at hpow
      have hD : (x.length + 2) ^ (max 1 d0 * w.deg) ≤ (x.length + 2) ^ D :=
        Nat.pow_le_pow_right hx2 (Nat.le_add_right _ d0)
      calc
        w.coeff * ((pairWord x wit).length + 1) ^ w.deg
            ≤ w.coeff * (5 ^ w.deg * (x.length + 2) ^ (max 1 d0 * w.deg)) :=
          Nat.mul_le_mul_left _ hpow
        _ = (w.coeff * 5 ^ w.deg) * (x.length + 2) ^ (max 1 d0 * w.deg) := by ring
        _ ≤ C * (x.length + 2) ^ D := Nat.mul_le_mul (by omega) hD
        _ ≤ p.length := hp
    have hR' : R' (pairWord x wit) = true := by
      simp only [R', fstWord_pairWord, sndWord_pairWord, hRwit, Bool.true_and, decide_eq_true_eq]
      exact hwit
    have hev0 : evalBMCodeDecision (bijNatToWord idx) (pairWord x wit)
        (w.coeff * ((pairWord x wit).length + 1) ^ w.deg) = some true := by
      rw [hprog, evalBMCodeDecision_encBMProg]
      simpa [hR'] using w.spec (pairWord x wit)
    exact ⟨wit, le_trans hwit hp_d0, by
      simp [evalNTM, evalBMCodeDecision_mono hev0 htime]⟩
  · rintro ⟨wit, _, hev⟩
    simp only [evalNTM, decide_eq_true_eq] at hev
    let B := w.coeff * ((pairWord x wit).length + 1) ^ w.deg
    have hev_max : evalBMCodeDecision (bijNatToWord idx) (pairWord x wit) (max p.length B) =
        some true := evalBMCodeDecision_mono hev (le_max_left _ _)
    have hw_max : evalBMCodeDecision (bijNatToWord idx) (pairWord x wit) (max p.length B) =
        some (R' (pairWord x wit)) := by
      have hw0 : evalBMCodeDecision (bijNatToWord idx) (pairWord x wit) B =
          some (R' (pairWord x wit)) := by
        rw [hprog, evalBMCodeDecision_encBMProg]
        exact w.spec (pairWord x wit)
      exact evalBMCodeDecision_mono hw0 (le_max_right _ _)
    rw [hev_max] at hw_max
    have hR' : R' (pairWord x wit) = true := (Option.some.inj hw_max).symm
    simp only [R', Bool.and_eq_true, decide_eq_true_eq, fstWord_pairWord, sndWord_pairWord] at hR'
    exact ⟨wit, hR'.2, hR'.1⟩

/-- Difference polynomial time `DP = { A ∧ ¬B | A, B ∈ NP }`. -/
def InBM_DP (L : Word → Bool) : Prop :=
  ∃ A B : Word → Bool, InBM_SigmaP 1 A ∧ InBM_SigmaP 1 B ∧ ∀ x : Word, L x = (A x && !B x)

/-- Complement of `DP`: `coDP = { L | !L ∈ DP }`. -/
def InBM_coDP (L : Word → Bool) : Prop :=
  InBM_DP (fun x => !L x)

/-- Left `NP` slice of the canonical `DP`-complete language `D` (`[Egidy23]` Sec 3). -/
def D_A (z : Word) : Bool :=
  isEncPair4 z && allFalse (decPair_4 z) &&
    ntmWitnessExists (wordToBijNat (decPair_1 z)) (decPair_3 z) (decPair_4 z).length

/-- Right `NP` slice of the canonical `DP`-complete language `D` (`[Egidy23]` Sec 3). -/
def D_B (z : Word) : Bool :=
  isEncPair4 z && allFalse (decPair_4 z) &&
    ntmWitnessExists (wordToBijNat (decPair_2 z)) (decPair_3 z) (decPair_4 z).length

/-- Canonical `DP`-complete language `D = { ⟨i, j, x, 0^p⟩ | x ∈ L^p(N_i) ∧ x ∉ L^p(N_j) }`
(`[Egidy23]` Sec 3). -/
def D_lang (z : Word) : Bool :=
  D_A z && !(D_B z)

/-- Canonical `coDP`-complete language `coD_lang = ¬D_lang` (`[Egidy23]` Sec 3). -/
def coD_lang (z : Word) : Bool :=
  !(D_lang z)

/-- Equivalence between `encodeOptBool o = [true]` and `o = some true` inside `decide`. -/
theorem encodeOptBool_eq_true_decide (o : Option Bool) :
    decide (encodeOptBool o = [true]) = decide (o = some true) := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

private theorem inBM_P_ntm_slice (pickProg : Word → Word)
    (hPick : CorePolyTimeFn pickProg) :
    CorePolyTimeFn (fun q => [
      let z := fstWord q; let w := sndWord q
      isEncPair4 z && allFalse (decPair_4 z) &&
        decide (w.length ≤ (decPair_4 z).length) &&
        decide (evalBMCodeDecision (pickProg z) (pairWord (decPair_3 z) w)
          (decPair_4 z).length = some true)]) := by
  have h1 := core_and_pred (core_isEncPair4 core_fst) (core_allFalse (core_decPair_4 core_fst))
  have h2 := core_lenLe core_snd (core_decPair_4 core_fst)
  have h3 := core_eq_pred
    (core_evalBMCodeDecision_of_budget (core_comp hPick core_fst)
      (core_pair (core_decPair_3 core_fst) core_snd) (core_decPair_4 core_fst))
    (core_const [true])
  refine (core_and_pred (core_and_pred h1 h2) h3).of_eq fun q => ?_
  dsimp only
  rw [encodeOptBool_eq_true_decide]

/-- `D_A` lies in `InBM_SigmaP 1` (`NP`). -/
theorem d_A_in_NP : InBM_SigmaP 1 D_A := by
  refine ⟨fun _ => 1, fun q =>
    let z := fstWord q; let w := sndWord q
    isEncPair4 z && allFalse (decPair_4 z) &&
      decide (w.length ≤ (decPair_4 z).length) &&
      decide (evalBMCodeDecision (decPair_1 z) (pairWord (decPair_3 z) w)
        (decPair_4 z).length = some true), ?_, fun z => ?_⟩
  · exact (inBM_P_iff_corePolyTimeFn _).mpr (inBM_P_ntm_slice decPair_1 (core_decPair_1 core_id))
  · simp only [D_A, altQuantSat, fstWord_pairWord, sndWord_pairWord,
      Bool.and_eq_true, decide_eq_true_eq, ntmWitnessExists_eq_true_iff, evalNTM,
      bijNatToWord_wordToBijNat]
    constructor
    · rintro ⟨⟨h4, hpad⟩, ⟨w, hw, hev⟩⟩
      rcases (isEncPair4_eq_true_iff z).mp h4 with ⟨a, b, c, d, rfl⟩
      have hd := decPair4_encPair4 a b c d
      have hlen : (decPair_4 (encPair4 a b c d)).length ≤ ((encPair4 a b c d).length + 2) ^ 1 := by
        rw [hd.2.2.2, encPair4_length, Nat.pow_one]; omega
      exact ⟨w, le_trans hw hlen, ⟨⟨⟨h4, hpad⟩, hw⟩, hev⟩⟩
    · rintro ⟨w, _, ⟨⟨⟨h4, hpad⟩, hw⟩, hev⟩⟩
      exact ⟨⟨h4, hpad⟩, ⟨w, hw, hev⟩⟩

/-- `D_B` lies in `InBM_SigmaP 1` (`NP`). -/
theorem d_B_in_NP : InBM_SigmaP 1 D_B := by
  refine ⟨fun _ => 1, fun q =>
    let z := fstWord q; let w := sndWord q
    isEncPair4 z && allFalse (decPair_4 z) &&
      decide (w.length ≤ (decPair_4 z).length) &&
      decide (evalBMCodeDecision (decPair_2 z) (pairWord (decPair_3 z) w)
        (decPair_4 z).length = some true), ?_, fun z => ?_⟩
  · exact (inBM_P_iff_corePolyTimeFn _).mpr (inBM_P_ntm_slice decPair_2 (core_decPair_2 core_id))
  · simp only [D_B, altQuantSat, fstWord_pairWord, sndWord_pairWord,
      Bool.and_eq_true, decide_eq_true_eq, ntmWitnessExists_eq_true_iff, evalNTM,
      bijNatToWord_wordToBijNat]
    constructor
    · rintro ⟨⟨h4, hpad⟩, ⟨w, hw, hev⟩⟩
      rcases (isEncPair4_eq_true_iff z).mp h4 with ⟨a, b, c, d, rfl⟩
      have hd := decPair4_encPair4 a b c d
      have hlen : (decPair_4 (encPair4 a b c d)).length ≤ ((encPair4 a b c d).length + 2) ^ 1 := by
        rw [hd.2.2.2, encPair4_length, Nat.pow_one]; omega
      exact ⟨w, le_trans hw hlen, ⟨⟨⟨h4, hpad⟩, hw⟩, hev⟩⟩
    · rintro ⟨w, _, ⟨⟨⟨h4, hpad⟩, hw⟩, hev⟩⟩
      exact ⟨⟨h4, hpad⟩, ⟨w, hw, hev⟩⟩

/-- `D_lang` lies in `InBM_DP`. -/
theorem d_lang_in_DP : InBM_DP D_lang :=
  ⟨D_A, D_B, d_A_in_NP, d_B_in_NP, fun _ => rfl⟩

/-- `coD_lang` lies in `InBM_coDP`. -/
theorem coD_lang_in_coDP : InBM_coDP coD_lang :=
  ⟨D_A, D_B, d_A_in_NP, d_B_in_NP, fun z => by simp [coD_lang, D_lang]⟩

/-- Every `InBM_DP` language many-one reduces in polynomial time to `D_lang`. -/
theorem d_lang_DP_hard {L : Word → Bool} (hL : InBM_DP L) :
    ManyOnePolyReduces L D_lang := by
  rcases hL with ⟨A, B, hA, hB, hspec⟩
  rcases inBM_SigmaP1_to_ntm hA with ⟨i, CA, DA, hi⟩
  rcases inBM_SigmaP1_to_ntm hB with ⟨j, CB, DB, hj⟩
  let C := max CA CB + 1
  let D := max DA DB
  let padFn : Word → Word := fun x => unaryPoly C D (x ++ [false])
  have hpad_poly : CorePolyTimeFn padFn :=
    core_unaryPoly C D (core_append core_id (core_const [false]))
  let r : Word → Word := fun x => encPair4 (bijNatToWord i) (bijNatToWord j) x (padFn x)
  refine ⟨r, core_encPair4 (core_const _) (core_const _) core_id hpad_poly, fun x => ?_⟩
  have hlen : (padFn x).length = C * (x.length + 2) ^ D := by
    simp [padFn, unaryPoly]
  have hlenA : CA * (x.length + 2) ^ DA ≤ (padFn x).length := by
    rw [hlen]
    exact Nat.mul_le_mul (le_trans (le_max_left _ _) (Nat.le_succ _))
      (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hlenB : CB * (x.length + 2) ^ DB ≤ (padFn x).length := by
    rw [hlen]
    exact Nat.mul_le_mul (le_trans (le_max_right _ _) (Nat.le_succ _))
      (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hd := decPair4_encPair4 (bijNatToWord i) (bijNatToWord j) x (padFn x)
  have hallF : allFalse (padFn x) = true := (allFalse_eq_true_iff _).mpr (by simp [padFn, unaryPoly])
  have hDA : D_A (r x) = A x := by
    dsimp only [D_A, r]
    rw [isEncPair4_encPair4, hd.1, hd.2.2.1, hd.2.2.2, hallF, wordToBijNat_bijNatToWord]
    simp [hi x (padFn x) hlenA]
  have hDB : D_B (r x) = B x := by
    dsimp only [D_B, r]
    rw [isEncPair4_encPair4, hd.2.1, hd.2.2.1, hd.2.2.2, hallF, wordToBijNat_bijNatToWord]
    simp [hj x (padFn x) hlenB]
  rw [hspec x, D_lang, hDA, hDB]

/-- Every `InBM_coDP` language many-one reduces in polynomial time to `coD_lang`. -/
theorem coD_lang_coDP_hard {L : Word → Bool} (hL : InBM_coDP L) :
    ManyOnePolyReduces L coD_lang := by
  rcases d_lang_DP_hard hL with ⟨r, hr, hred⟩
  refine ⟨r, hr, fun x => ?_⟩
  have h1 := hred x
  simp only [coD_lang]
  cases hLx : L x <;> simp_all

/-- Constructive `CorePolyTimeFn` checker verifying `∀ w : Word, |w| ≤ |pad| → ¬evalNTM ...`
via a unary `boundPad` certificate of length `2 ^ (|pad| + 1)` verified by `cappedCExpCheck`. -/
def allNTMReject (prog x pad boundPad : Word) : Bool :=
  cappedCExpCheck boundPad [] (pad ++ [false]) [false] &&
    (List.range boundPad.length).all fun m =>
      let w := decodeIdxWord (List.replicate m true)
      !decide (w.length ≤ pad.length) ||
        !decide (evalBMCodeDecision prog (pairWord x w) pad.length = some true)

private theorem decodeIdxWord_eq_replicate (w : Word) :
    decodeIdxWord w = decodeIdxWord (List.replicate w.length true) := by
  simp [decodeIdxWord]

/-- `allNTMReject` lies in `CorePolyTimeFn`. -/
theorem core_allNTMReject {fprog fx fpad fbound : Word → Word}
    (hp : CorePolyTimeFn fprog) (hx : CorePolyTimeFn fx)
    (hpad : CorePolyTimeFn fpad) (hb : CorePolyTimeFn fbound) :
    CorePolyTimeFn (fun u => [allNTMReject (fprog u) (fx u) (fpad u) (fbound u)]) := by
  let uFn : Word → Word := fun u => encPair3 (fprog u) (fx u) (fpad u)
  have hu : CorePolyTimeFn uFn := core_encPair3 hp hx hpad
  have hcap := core_cappedCExpCheck hb (core_const [])
    (core_append hpad (core_const [false])) (core_const [false])
  let checkAll : Word → Bool := fun q =>
    (List.range (fbound (fstWord q)).length).all fun m =>
      let uu := sndWord q
      let w := decodeIdxWord (List.replicate m true)
      !decide (w.length ≤ (decPair_3 uu).length) ||
        !decide (evalBMCodeDecision (decPair_1 uu) (pairWord (decPair_2 uu) w)
          (decPair_3 uu).length = some true)
  have hall : CorePolyTimeFn (fun q => [checkAll q]) :=
    core_boundedAll (bFn := fun q => fbound (fstWord q))
      (P := fun q m =>
        let uu := sndWord q
        let w := decodeIdxWord (List.replicate m true)
        !decide (w.length ≤ (decPair_3 uu).length) ||
          !decide (evalBMCodeDecision (decPair_1 uu) (pairWord (decPair_2 uu) w)
            (decPair_3 uu).length = some true))
      (core_comp hb core_fst)
      (by
        have hw := core_comp core_decodeIdxWord core_snd
        have hlen := core_not_pred (core_lenLe hw (core_decPair_3 (core_snd_comp core_fst)))
        have hev := core_evalBMCodeDecision_of_budget
          (core_decPair_1 (core_snd_comp core_fst))
          (core_pair (core_decPair_2 (core_snd_comp core_fst)) hw)
          (core_decPair_3 (core_snd_comp core_fst))
        refine (core_or_pred hlen (core_not_pred (core_eq_pred hev (core_const [true])))).of_eq fun p => ?_
        dsimp only
        rw [encodeOptBool_eq_true_decide, ← decodeIdxWord_eq_replicate (sndWord p)])
  have hall_u : CorePolyTimeFn (fun u => [checkAll (pairWord u (uFn u))]) :=
    core_comp hall (core_pair core_id hu)
  refine (core_and_pred hcap hall_u).of_eq fun u => ?_
  have hd := decPair3_encPair3 (fprog u) (fx u) (fpad u)
  dsimp only [allNTMReject, checkAll, uFn]
  rw [fstWord_pairWord, sndWord_pairWord, hd.1, hd.2.1, hd.2.2]

/-- Soundness and completeness of `allNTMReject`: equals `true` iff `boundPad` has length
`2 ^ (pad.length + 1)` and `ntmWitnessExists (wordToBijNat prog) x pad.length = false`. -/
theorem allNTMReject_eq_true_iff (prog x pad boundPad : Word) :
    allNTMReject prog x pad boundPad = true ↔
      boundPad.length = 2 ^ (pad.length + 1) ∧
        ntmWitnessExists (wordToBijNat prog) x pad.length = false := by
  simp only [allNTMReject, Bool.and_eq_true, cappedCExpCheck_eq_true_iff, List.length_nil,
    List.length_singleton, List.length_append, Nat.zero_add, Nat.one_mul,
    Nat.max_eq_right (Nat.succ_pos pad.length), List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨hlen, hall⟩
    refine ⟨hlen, ?_⟩
    rw [Bool.eq_false_iff]
    intro hne
    rcases (ntmWitnessExists_eq_true_iff _ _ _).mp hne with ⟨w, hw, hev⟩
    obtain ⟨m, hm, hdec⟩ := exists_idx_decodeIdxWord hw
    rw [← hlen] at hm
    have hbad := hall m hm
    simp only [evalNTM, bijNatToWord_wordToBijNat, decide_eq_true_eq] at hev
    rw [hdec] at hbad
    rcases hbad with hgt | hbad
    · exact hgt hw
    · exact hbad hev
  · rintro ⟨hlen, hfalse⟩
    refine ⟨hlen, fun m _ => ?_⟩
    by_cases hw : (decodeIdxWord (List.replicate m true)).length ≤ pad.length
    · refine Or.inr fun hev => ?_
      have hpos : ntmWitnessExists (wordToBijNat prog) x pad.length = true :=
        (ntmWitnessExists_eq_true_iff _ _ _).mpr ⟨_, hw, by
          simp [evalNTM, bijNatToWord_wordToBijNat, hev]⟩
      rw [hfalse] at hpos
      cases hpos
    · exact Or.inl hw


end UniversalProofSystemAndDPCoDP

end PNP.Egidy23BHPrelimCore
