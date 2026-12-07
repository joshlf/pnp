/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PolyTimeTransducerBridge

/-!
# Grollmann–Selman (1988): Honest Functions, Worst-Case One-Way Functions, and `UP`

This module establishes the concrete complexity-theoretic foundations for Joachim Grollmann and
Alan L. Selman, *"Complexity Measures for Public-Key Cryptosystems"*, *SIAM Journal on Computing*
17(2):309–335 (1988), `doi:10.1137/0217018` (preliminary version 25th IEEE FOCS, 1984,
`doi:10.1109/sfcs.1984.715952`).

All function and verifier classes are grounded directly in the repository's clocked 3-symbol
`BinaryMachine` transducers (`PNP.HeytingFPBinaryBridge.BMPolyTimeFn`), proved equivalent to the
pure functional fragment `CorePolyTimeFn`, and connected to `PNP.SATCertificate.InP` via
`PNP.PolyTimeTransducerBridge`:

1. **Polynomial-Time Word Combinators (Section 1):**
   Output-length polynomial bounds (`bmPolyTimeFn_len_le`), Boolean connectives, computable prefix
   testing (`isPrefix`, `core_isPrefix`), unary-length encoding and polynomial length tests
   (`core_unaryLen`, `core_lenLe`, `core_lenLePoly`), binary-length computation (`core_binLen`),
   and all-false testing (`isAllFalse`, `core_isAllFalse`).
2. **Concrete `P`, `UP`, `NP`, `co-NP`, and `≤_m^p` Reductions (Section 2):**
   Defines `InP`, `PolyTimeVerifier`, `InNP`, `InUP` (unambiguous polynomial-time witness
   verification with at most one accepting witness per input), `InCoNP`, `InNPInterCoNP`, and
   `PolyManyOneReduces`. Proves `P ⊆ UP ⊆ NP` (`inP_subset_inUP`, `inUP_subset_inNP`), intersection
   closure of `UP` (`inUP_inter`), and downward closure of `P`, `UP`, `NP`, `co-NP`, and
   `NP ∩ co-NP` under polynomial-time many-one reductions (`inUP_of_polyReduces`).
3. **Honest Functions and Worst-Case One-Way Functions (Section 3):**
   Defines `IsHonest`, `InRange`, `IsRightInverseOnRange`, `IsPolyInvertible`, `IsWorstCaseOneWay`,
   and `IsOneWayInjection`, together with their basic algebraic and characterization lemmas.
-/

set_option autoImplicit false

namespace PNP.GS88HonestOneWayAndUPCore

open PNP.HeytingRefutationLattice (pairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord isPairWord_pairWord
  fstWord_length_le sndWord_length_le pairWord_inj evalExpr IsClosed PolyWitness
  bitsToNat bitsToNat_natToBits)
open PNP.WindowCollapseAndMetaComplexity (natToBits)
open PNP.HeytingFPBinaryBridge (BMPolyTimeFn BMPolyTimeBoolFn2 CorePolyTimeFn
  corePolyTimeFn_iff_bmPolyTimeFn
  bmPolyTimeFn_id bmPolyTimeFn_const bmPolyTimeFn_comp bmPolyTimeFn_pair
  bmPolyTimeFn_append bmPolyTimeFn_eq bmPolyTimeFn_ite bmPolyTimeFn_iteBool
  bmPolyTimeFn_fst bmPolyTimeFn_snd bmPolyTimeFn_tailW bmPolyTimeFn_consBit
  bmPolyTimeFn_headBit bmPolyTimeFn_isNil bmPolyTimeFn_isPairWord bmPolyTimeFn_polyBudget
  core_id core_const core_consBit core_headBit core_tailW core_isNil
  core_fst core_snd core_comp core_consBit_of core_tailW_of core_isNil_of
  core_fst_of core_snd_of core_pair core_append core_eq core_ite core_iteBool
  core_loopBits_bounded core_unaryLenMul core_polyBudget)
open PNP.PolyTimeTransducerBridge (inBM_P_iff_satInP inBM_P_iff_corePolyTimeFn_singleton)

/-- Binary word alias (`List Bool`) used across the Grollmann–Selman formalization. -/
abbrev Word := List Bool

/-! ## Section 1: Polynomial-Time Word Combinators and Output-Length Bounds -/

/-- Every `CorePolyTimeFn` admits an explicit polynomial output-length bound. -/
theorem corePolyTimeFn_len_le {f : Word → Word} (hf : CorePolyTimeFn f) :
    ∃ c d : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ d := by
  rcases hf with ⟨wf⟩
  exact ⟨wf.coeff, wf.deg, fun x => wf.toPolyWitness.len_le x⟩

/-- Every clocked `BinaryMachine` polynomial-time function admits a polynomial output-length
bound. -/
theorem bmPolyTimeFn_len_le {f : Word → Word} (hf : BMPolyTimeFn f) :
    ∃ c d : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ d :=
  corePolyTimeFn_len_le ((corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf)

/-- `isPairWord u = true` recovers the exact canonical pair decomposition
`pairWord (fstWord u) (sndWord u) = u`. -/
theorem pairWord_of_isPairWord {u : Word} (hu : isPairWord u = true) :
    pairWord (fstWord u) (sndWord u) = u := by
  unfold isPairWord at hu
  exact beq_iff_eq.mp hu

/-- Testing whether a word is a canonical `pairWord` lies in `CorePolyTimeFn`. -/
theorem core_isPairWord : CorePolyTimeFn (fun u => [isPairWord u]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord

/-- Boolean negation of a singleton-bit `CorePolyTimeFn` predicate. -/
theorem core_notBool {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_iteBool hp (core_const [false]) (core_const [true])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean conjunction of two singleton-bit `CorePolyTimeFn` predicates. -/
theorem core_andBool {p q : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x]))
    (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_iteBool hp hq (core_const [false])).of_eq fun x => by
    cases p x <;> rfl

/-- Boolean disjunction of two singleton-bit `CorePolyTimeFn` predicates. -/
theorem core_orBool {p q : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x]))
    (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_iteBool hp (core_const [true]) hq).of_eq fun x => by
    cases p x <;> rfl

/-- Unary-length encoding `x ↦ 1^{|x|}` lies in `CorePolyTimeFn`. -/
theorem core_unaryLen : CorePolyTimeFn (fun x => List.replicate x.length true) :=
  (core_unaryLenMul core_id (core_const [true])).of_eq fun x => by
    simp only [List.length_singleton, Nat.mul_one]

/-- Unary-length encoding composed with a `CorePolyTimeFn` function. -/
theorem core_unaryLen_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => List.replicate (f x).length true) :=
  core_comp core_unaryLen hf

/-- Computable prefix test deciding whether `u` is a prefix of `x` (`u <+: x`). -/
def isPrefix : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefix as bs

/-- `isPrefix u x = true` holds if and only if `u` is a list prefix of `x` (`u <+: x`). -/
theorem isPrefix_iff : ∀ u x : Word, isPrefix u x = true ↔ u <+: x
  | [], x => by simp [isPrefix]
  | a :: as, [] => by simp [isPrefix]
  | a :: as, b :: bs => by
      simp only [isPrefix, Bool.and_eq_true, beq_iff_eq, List.cons_prefix_cons, isPrefix_iff]

/-- Every word is a prefix of itself under `isPrefix`. -/
@[simp] theorem isPrefix_refl (x : Word) : isPrefix x x = true :=
  (isPrefix_iff x x).mpr (List.prefix_refl x)

/-- The empty word is a prefix of every word under `isPrefix`. -/
@[simp] theorem isPrefix_nil (x : Word) : isPrefix [] x = true := rfl

/-- `isPrefix` on unary words `List.replicate m true` and `List.replicate n true` decides `m ≤ n`. -/
theorem isPrefix_replicate_iff :
    ∀ m n : Nat, isPrefix (List.replicate m true) (List.replicate n true) = decide (m ≤ n)
  | 0, _ => rfl
  | m + 1, 0 => by simp [List.replicate_succ, isPrefix]
  | m + 1, n + 1 => by
      simp only [List.replicate_succ, isPrefix, beq_self_eq_true, Bool.true_and,
        isPrefix_replicate_iff m n]
      by_cases h : m ≤ n
      · have h' : m + 1 ≤ n + 1 := Nat.succ_le_succ h
        simp [h, h']
      · have h' : ¬ m + 1 ≤ n + 1 := fun h1 => h (Nat.le_of_succ_le_succ h1)
        simp [h, h']

private def prefixStep (_ : Bool) (acc _ : Word) : Word :=
  let ru := fstWord acc
  let rx := sndWord acc
  if ru.isEmpty then acc
  else if rx.isEmpty then pairWord [true] []
  else if ru.headD false == rx.headD false then pairWord ru.tail rx.tail
  else pairWord [true] []

private theorem foldl_prefixStep_stuck (u : Word) :
    ∀ ys : Word,
      ys.foldl (fun a b => prefixStep b a u) (pairWord [true] []) = pairWord [true] []
  | [] => rfl
  | _ :: tl => by
      rw [List.foldl_cons]
      have hst' : ∀ b, prefixStep b (pairWord [true] []) u = pairWord [true] [] := fun _ => rfl
      rw [hst']
      exact foldl_prefixStep_stuck u tl

private theorem foldl_prefixStep :
    ∀ (xs ru rx u : Word), ru.length = xs.length →
      (fstWord (xs.foldl (fun a b => prefixStep b a u) (pairWord ru rx))).isEmpty =
        isPrefix ru rx
  | [], [], rx, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | b0 :: xs, a :: rs, [], u, _ => by
      rw [List.foldl_cons]
      have hstep : prefixStep b0 (pairWord (a :: rs) []) u = pairWord [true] [] := by
        simp [prefixStep]
      rw [hstep, foldl_prefixStep_stuck u xs]
      rfl
  | b0 :: xs, a :: rs, b :: bs, u, h => by
      rw [List.foldl_cons]
      by_cases hab : a = b
      · subst hab
        have hstep : prefixStep b0 (pairWord (a :: rs) (a :: bs)) u = pairWord rs bs := by
          simp [prefixStep]
        rw [hstep]
        simpa only [isPrefix, beq_self_eq_true, Bool.true_and] using
          foldl_prefixStep xs rs bs u (Nat.succ.inj h)
      · have hneq : (a == b) = false := beq_false_of_ne hab
        have hstep : prefixStep b0 (pairWord (a :: rs) (b :: bs)) u = pairWord [true] [] := by
          simp [prefixStep, hneq]
        rw [hstep, foldl_prefixStep_stuck u xs]
        simp [isPrefix, hneq]

/-- Prefix testing `isPrefix` on paired inputs lies in `CorePolyTimeFn`. -/
theorem core_isPrefix : CorePolyTimeFn (fun z => [isPrefix (fstWord z) (sndWord z)]) := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hru := core_fst_of hacc
  have hrx := core_snd_of hacc
  have hheadEq : CorePolyTimeFn (fun p : Word =>
      [(((fstWord (fstWord (sndWord p))).headD false) ==
        ((sndWord (fstWord (sndWord p))).headD false))]) := by
    have h1 := core_comp core_headBit hru
    have h2 := core_comp core_headBit hrx
    have hruB := core_ite h1 (core_const [true]) (core_const [false])
    have hrxB := core_ite h2 (core_const [true]) (core_const [false])
    exact (core_eq hruB hrxB).of_eq fun p => by
      rcases fstWord (fstWord (sndWord p)) with _ | ⟨a, _⟩ <;>
        rcases sndWord (fstWord (sndWord p)) with _ | ⟨b, _⟩
      · rfl
      · cases b <;> rfl
      · cases a <;> rfl
      · cases a <;> cases b <;> rfl
  have hstep : CorePolyTimeFn (fun p =>
      prefixStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    refine (core_ite (core_isNil_of hru) hacc
      (core_ite (core_isNil_of hrx) (core_const (pairWord [true] []))
        (core_iteBool hheadEq
          (core_pair (core_tailW_of hru) (core_tailW_of hrx))
          (core_const (pairWord [true] []))))).of_eq fun p => ?_
    dsimp only [prefixStep]
    cases h1 : fstWord (fstWord (sndWord p)) with
    | nil => simp
    | cons a as =>
        cases h2 : sndWord (fstWord (sndWord p)) with
        | nil => simp
        | cons b bs =>
            simp only [List.isEmpty_cons, List.head?_cons, beq_iff_eq, Option.some.injEq,
              Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
  let Inv : Word → Word → Prop := fun z acc =>
    ∃ ru rx, acc = pairWord ru rx ∧ ru.length ≤ (fstWord z).length + 1 ∧
      rx.length ≤ (sndWord z).length
  have hloop := core_loopBits_bounded core_fst (core_pair core_fst core_snd) hstep Inv 4 1
    (fun z => ⟨fstWord z, sndWord z, rfl, Nat.le_succ _, le_rfl⟩)
    (fun z _ acc ⟨ru, rx, haccEq, hruLen, hrxLen⟩ => by
      subst haccEq
      have hf := fstWord_length_le z
      have hs := sndWord_length_le z
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, Nat.pow_one]
        omega
      · cases ru with
        | nil =>
            exact ⟨[], rx, by simp [prefixStep], Nat.zero_le _, hrxLen⟩
        | cons a rs =>
            cases rx with
            | nil =>
                exact ⟨[true], [], by simp [prefixStep], by simp, Nat.zero_le _⟩
            | cons b bs =>
                by_cases hab : a = b
                · subst hab
                  refine ⟨rs, bs, ?_, ?_, ?_⟩
                  · simp [prefixStep]
                  · simp only [List.length_cons] at hruLen; omega
                  · simp only [List.length_cons] at hrxLen; omega
                · have hneq : (a == b) = false := beq_false_of_ne hab
                  refine ⟨[true], [], ?_, by simp, Nat.zero_le _⟩
                  simp [prefixStep, hneq])
  exact (core_isNil_of (core_fst_of hloop)).of_eq fun z => by
    exact congrArg (fun b => [b]) (foldl_prefixStep (fstWord z) (fstWord z) (sndWord z) z rfl)

/-- Prefix testing `isPrefix` on paired inputs lies in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_isPrefix : BMPolyTimeFn (fun z => [isPrefix (fstWord z) (sndWord z)]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_isPrefix

/-- Length comparison `|fstWord z| ≤ |sndWord z|` lies in `CorePolyTimeFn`. -/
theorem core_lenLe :
    CorePolyTimeFn (fun z => [decide ((fstWord z).length ≤ (sndWord z).length)]) :=
  (core_comp core_isPrefix (core_pair (core_unaryLen_of core_fst) (core_unaryLen_of core_snd))).of_eq
    fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord, isPrefix_replicate_iff]

/-- Polynomial length test `|sndWord z| ≤ c * (|fstWord z| + 1) ^ d` lies in `CorePolyTimeFn`. -/
theorem core_lenLePoly (c d : Nat) :
    CorePolyTimeFn (fun z => [decide ((sndWord z).length ≤ c * ((fstWord z).length + 1) ^ d)]) :=
  (core_comp core_lenLe
    (core_pair core_snd (core_comp (core_polyBudget c d) core_fst))).of_eq fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord, List.length_replicate]

/-- Binary-length encoding `x ↦ natToBits |x|` lies in `CorePolyTimeFn` via `.binLenE`. -/
theorem core_binLen : CorePolyTimeFn (fun x => natToBits x.length) :=
  ⟨⟨⟨.binLenE (.var 0), rfl, 4, 1, fun x => ⟨x.length + 1, by
    rw [Nat.pow_one, show 4 * (x.length + 1) = (4 * x.length + 3) + 1 by omega]
    simp only [evalExpr, List.getElem?_cons_zero, Option.getD_some,
      show x.length ≤ 4 * x.length + 2 by omega, ↓reduceIte,
      show 2 * x.length < 4 * x.length + 2 - x.length by omega,
      show 4 * x.length + 2 - x.length - (2 * x.length + 1) = x.length + 1 by omega]⟩⟩, rfl⟩⟩

/-- Binary-length encoding `x ↦ natToBits |x|` lies in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_binLen : BMPolyTimeFn (fun x => natToBits x.length) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_binLen

/-- Computable predicate checking whether every bit of a word is `false`. -/
def isAllFalse (x : Word) : Bool :=
  x.all (!·)

/-- `isAllFalse x = true` holds iff `x` consists solely of `false` bits. -/
theorem isAllFalse_iff (x : Word) : isAllFalse x = true ↔ x = List.replicate x.length false := by
  induction x with
  | nil => simp [isAllFalse]
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [isAllFalse, List.all_cons, Bool.not_false, Bool.true_and,
            List.length_cons, List.replicate_succ, List.cons.injEq, true_and]
          exact ih
      | true =>
          simp [isAllFalse, List.replicate_succ]

/-- Every `List.replicate n false` satisfies `isAllFalse`. -/
@[simp] theorem isAllFalse_replicate (n : Nat) : isAllFalse (List.replicate n false) = true :=
  (isAllFalse_iff _).mpr (by simp)

private theorem foldl_isAllFalse :
    ∀ (xs : Word) (acc : Bool),
      xs.foldl (fun a b => if b then [false] else a) [acc] = [acc && isAllFalse xs]
  | [], acc => by simp [isAllFalse]
  | b :: bs, acc => by
      cases b with
      | false =>
          simp only [List.foldl_cons, Bool.false_eq_true, ↓reduceIte, isAllFalse,
            List.all_cons, Bool.not_false, Bool.true_and]
          exact foldl_isAllFalse bs acc
      | true =>
          simp only [List.foldl_cons, ↓reduceIte, isAllFalse, List.all_cons,
            Bool.not_true, Bool.false_and, Bool.and_false]
          simpa only [Bool.false_and] using foldl_isAllFalse bs false

/-- Testing whether all bits of a word are `false` lies in `CorePolyTimeFn`. -/
theorem core_isAllFalse : CorePolyTimeFn (fun x => [isAllFalse x]) := by
  let step : Bool → Word → Word → Word := fun b acc _ => if b then [false] else acc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite core_fst (core_const [false]) (core_fst_of core_snd)).of_eq fun p => by
      dsimp only [step]
      cases fstWord p with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_const [true]) hstep
    (fun _ acc => acc.length ≤ 1) 1 0
    (fun _ => le_rfl)
    (fun _ b acc hacc => ⟨by simpa using hacc, by cases b <;> simp [step, hacc]⟩)
  exact hloop.of_eq fun x => by
    simpa only [Bool.true_and] using foldl_isAllFalse x true

/-- Testing whether all bits of a word are `false` lies in `BMPolyTimeFn`. -/
theorem bmPolyTimeFn_isAllFalse : BMPolyTimeFn (fun x => [isAllFalse x]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).mp core_isAllFalse

/-! ## Section 2: Concrete `P`, `UP`, `NP`, `co-NP`, and `≤_m^p` Reductions -/

/-- Deterministic polynomial-time languages (`SATCertificate.InP`), decided by concrete clocked
3-symbol `BinaryMachine` programs. -/
def InP (L : Word → Bool) : Prop :=
  SATCertificate.InP L

/-- Exact equivalence between `InP` and singleton-bit `CorePolyTimeFn` computability. -/
theorem inP_iff_corePolyTimeBool (L : Word → Bool) :
    InP L ↔ CorePolyTimeFn (fun x => [L x]) :=
  (inBM_P_iff_satInP L).symm.trans (inBM_P_iff_corePolyTimeFn_singleton L)

/-- Exact equivalence between `InP` and singleton-bit `BMPolyTimeFn` computability. -/
theorem inP_iff_bmPolyTimeBool (L : Word → Bool) :
    InP L ↔ BMPolyTimeFn (fun x => [L x]) :=
  (inP_iff_corePolyTimeBool L).trans (corePolyTimeFn_iff_bmPolyTimeFn _)

/-- Extensionality for `InP`. -/
theorem inP_of_eq {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (heq : ∀ x, L₁ x = L₂ x) : InP L₂ :=
  (inP_iff_corePolyTimeBool L₂).mpr
    (((inP_iff_corePolyTimeBool L₁).mp h₁).of_eq fun x => congrArg (fun b => [b]) (heq x))

/-- `InP` is closed under complement. -/
theorem inP_complement {L : Word → Bool} (h : InP L) : InP (fun x => !L x) :=
  (inP_iff_corePolyTimeBool _).mpr (core_notBool ((inP_iff_corePolyTimeBool L).mp h))

/-- `InP` is closed under intersection. -/
theorem inP_inter {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x && L₂ x) :=
  (inP_iff_corePolyTimeBool _).mpr
    (core_andBool ((inP_iff_corePolyTimeBool L₁).mp h₁) ((inP_iff_corePolyTimeBool L₂).mp h₂))

/-- `InP` is closed under union. -/
theorem inP_union {L₁ L₂ : Word → Bool} (h₁ : InP L₁) (h₂ : InP L₂) :
    InP (fun x => L₁ x || L₂ x) :=
  (inP_iff_corePolyTimeBool _).mpr
    (core_orBool ((inP_iff_corePolyTimeBool L₁).mp h₁) ((inP_iff_corePolyTimeBool L₂).mp h₂))

/-- Concrete polynomial-time binary witness verifier (`BMPolyTimeBoolFn2`). -/
def PolyTimeVerifier (V : Word → Word → Bool) : Prop :=
  BMPolyTimeBoolFn2 V

/-- Equivalence between `PolyTimeVerifier` and `CorePolyTimeFn` on paired `(x, w)` inputs. -/
theorem polyTimeVerifier_iff_core (V : Word → Word → Bool) :
    PolyTimeVerifier V ↔ CorePolyTimeFn (fun z => [V (fstWord z) (sndWord z)]) :=
  (corePolyTimeFn_iff_bmPolyTimeFn _).symm

/-- Concrete nondeterministic polynomial time (`NP`) defined by polynomial-time witness
verifiers with polynomial witness length bounds. -/
def InNP (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word → Bool) (cw kw : Nat),
    PolyTimeVerifier V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧ V x w = true

/-- Concrete unambiguous nondeterministic polynomial time (`UP`, Valiant 1976 / Grollmann–Selman
1988): accepted by a concrete polynomial-time witness verifier `V` with polynomial witness length
bound such that every input `x` has **at most one** accepting witness `w`. -/
def InUP (L : Word → Bool) : Prop :=
  ∃ (V : Word → Word → Bool) (cw kw : Nat),
    PolyTimeVerifier V ∧
    (∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧ V x w = true) ∧
    (∀ x w₁ w₂ : Word, V x w₁ = true → V x w₂ = true → w₁ = w₂)

/-- Concrete `co-NP`: languages whose complements lie in `InNP`. -/
def InCoNP (L : Word → Bool) : Prop :=
  InNP (fun x => !L x)

/-- Concrete `NP ∩ co-NP`: languages lying in both `InNP` and `InCoNP`. -/
def InNPInterCoNP (L : Word → Bool) : Prop :=
  InNP L ∧ InCoNP L

/-- Polynomial-time many-one reducibility (`L₁ ≤_m^p L₂`) witnessed by a concrete clocked
`BinaryMachine` transducer `f : Word → Word`. -/
def PolyManyOneReduces (L₁ L₂ : Word → Bool) : Prop :=
  ∃ f : Word → Word, BMPolyTimeFn f ∧ ∀ x : Word, L₁ x = L₂ (f x)

/-- Extensionality for `InNP`. -/
theorem inNP_of_eq {L₁ L₂ : Word → Bool} (h₁ : InNP L₁) (heq : ∀ x, L₁ x = L₂ x) : InNP L₂ := by
  rcases h₁ with ⟨V, cw, kw, hV, hspec⟩
  exact ⟨V, cw, kw, hV, fun x => by rw [← heq x]; exact hspec x⟩

/-- Extensionality for `InUP`. -/
theorem inUP_of_eq {L₁ L₂ : Word → Bool} (h₁ : InUP L₁) (heq : ∀ x, L₁ x = L₂ x) : InUP L₂ := by
  rcases h₁ with ⟨V, cw, kw, hV, hspec, huniq⟩
  exact ⟨V, cw, kw, hV, fun x => by rw [← heq x]; exact hspec x, huniq⟩

/-- Bounded uniqueness on `|w| ≤ cw * (|x| + 1)^kw` upgrades to global uniqueness in `InUP` by
conjoining the polynomial length check into the verifier. -/
theorem inUP_of_bounded_unique {L : Word → Bool} {V : Word → Word → Bool} {cw kw : Nat}
    (hV : PolyTimeVerifier V)
    (hspec : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧ V x w = true)
    (huniq : ∀ x w₁ w₂ : Word,
      w₁.length ≤ cw * (x.length + 1) ^ kw → w₂.length ≤ cw * (x.length + 1) ^ kw →
      V x w₁ = true → V x w₂ = true → w₁ = w₂) :
    InUP L := by
  let V' : Word → Word → Bool := fun x w => decide (w.length ≤ cw * (x.length + 1) ^ kw) && V x w
  have hV' : PolyTimeVerifier V' :=
    (polyTimeVerifier_iff_core V').mpr
      (core_andBool (core_lenLePoly cw kw) ((polyTimeVerifier_iff_core V).mp hV))
  refine ⟨V', cw, kw, hV', fun x => ?_, fun x w₁ w₂ h1 h2 => ?_⟩
  · rw [hspec x]
    constructor
    · rintro ⟨w, hlen, hv⟩
      exact ⟨w, hlen, by simp [V', hlen, hv]⟩
    · rintro ⟨w, hlen, hv⟩
      simp only [V', Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨w, hlen, hv.2⟩
  · simp only [V', Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    exact huniq x w₁ w₂ h1.1 h2.1 h1.2 h2.2

/-- Unconditional inclusion **`P ⊆ UP`**: every polynomial-time language is accepted with the
unique empty witness `[]`. -/
theorem inP_subset_inUP {L : Word → Bool} (hL : InP L) : InUP L := by
  let V : Word → Word → Bool := fun x w => w.isEmpty && L x
  have hLcore : CorePolyTimeFn (fun x => [L x]) := (inP_iff_corePolyTimeBool L).mp hL
  have hV : PolyTimeVerifier V :=
    (polyTimeVerifier_iff_core V).mpr (core_andBool (core_isNil_of core_snd) (core_comp hLcore core_fst))
  refine ⟨V, 0, 0, hV, fun x => ?_, fun x w₁ w₂ h1 h2 => ?_⟩
  · constructor
    · intro hx
      exact ⟨[], by simp, by simp [V, hx]⟩
    · rintro ⟨w, _, hw⟩
      simp only [V, Bool.and_eq_true] at hw
      exact hw.2
  · simp only [V, Bool.and_eq_true, List.isEmpty_iff] at h1 h2
    rw [h1.1, h2.1]

/-- Unconditional inclusion **`UP ⊆ NP`**: forgetting witness uniqueness embeds `UP` into `NP`. -/
theorem inUP_subset_inNP {L : Word → Bool} (hL : InUP L) : InNP L := by
  rcases hL with ⟨V, cw, kw, hV, hspec, _⟩
  exact ⟨V, cw, kw, hV, hspec⟩

/-- Unconditional inclusion **`P ⊆ NP`**. -/
theorem inP_subset_inNP {L : Word → Bool} (hL : InP L) : InNP L :=
  inUP_subset_inNP (inP_subset_inUP hL)

/-- Unconditional inclusion **`P ⊆ NP ∩ co-NP`**. -/
theorem inP_subset_inNPInterCoNP {L : Word → Bool} (hL : InP L) : InNPInterCoNP L :=
  ⟨inP_subset_inNP hL, inP_subset_inNP (inP_complement hL)⟩

/-- **`UP` is closed under intersection (`inUP_inter`)**: pairing the unique witnesses of `L₁` and
`L₂` via `pairWord` preserves polynomial-time verification, polynomial witness length, and
uniqueness. -/
theorem inUP_inter {L₁ L₂ : Word → Bool} (h₁ : InUP L₁) (h₂ : InUP L₂) :
    InUP (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨V₁, c₁, k₁, hV₁, hs₁, hu₁⟩
  rcases h₂ with ⟨V₂, c₂, k₂, hV₂, hs₂, hu₂⟩
  let V : Word → Word → Bool := fun x w =>
    isPairWord w &&
      decide ((fstWord w).length ≤ c₁ * (x.length + 1) ^ k₁) &&
      decide ((sndWord w).length ≤ c₂ * (x.length + 1) ^ k₂) &&
      V₁ x (fstWord w) && V₂ x (sndWord w)
  have hc₁ : CorePolyTimeFn (fun z => [V₁ (fstWord z) (sndWord z)]) :=
    (polyTimeVerifier_iff_core V₁).mp hV₁
  have hc₂ : CorePolyTimeFn (fun z => [V₂ (fstWord z) (sndWord z)]) :=
    (polyTimeVerifier_iff_core V₂).mp hV₂
  have hV : PolyTimeVerifier V := by
    refine (polyTimeVerifier_iff_core V).mpr ?_
    have hpair := core_comp core_isPairWord core_snd
    have hl1 : CorePolyTimeFn (fun z =>
        [decide ((fstWord (sndWord z)).length ≤ c₁ * ((fstWord z).length + 1) ^ k₁)]) :=
      (core_comp (core_lenLePoly c₁ k₁) (core_pair core_fst (core_fst_of core_snd))).of_eq
        fun z => by simp only [fstWord_pairWord, sndWord_pairWord]
    have hl2 : CorePolyTimeFn (fun z =>
        [decide ((sndWord (sndWord z)).length ≤ c₂ * ((fstWord z).length + 1) ^ k₂)]) :=
      (core_comp (core_lenLePoly c₂ k₂) (core_pair core_fst (core_snd_of core_snd))).of_eq
        fun z => by simp only [fstWord_pairWord, sndWord_pairWord]
    have hv1 : CorePolyTimeFn (fun z => [V₁ (fstWord z) (fstWord (sndWord z))]) :=
      (core_comp hc₁ (core_pair core_fst (core_fst_of core_snd))).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hv2 : CorePolyTimeFn (fun z => [V₂ (fstWord z) (sndWord (sndWord z))]) :=
      (core_comp hc₂ (core_pair core_fst (core_snd_of core_snd))).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact core_andBool (core_andBool (core_andBool (core_andBool hpair hl1) hl2) hv1) hv2
  let C := 2 * c₁ + c₂ + 1
  let K := max k₁ k₂
  refine ⟨V, C, K, hV, fun x => ?_, fun x w₁ w₂ ha hb => ?_⟩
  · simp only [Bool.and_eq_true, hs₁ x, hs₂ x]
    constructor
    · rintro ⟨⟨w₁, hl₁, hv₁⟩, ⟨w₂, hl₂, hv₂⟩⟩
      refine ⟨pairWord w₁ w₂, ?_, ?_⟩
      · have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
        have hp1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K :=
          Nat.pow_le_pow_right hn (le_max_left _ _)
        have hp2 : (x.length + 1) ^ k₂ ≤ (x.length + 1) ^ K :=
          Nat.pow_le_pow_right hn (le_max_right _ _)
        have h1K : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow K _ hn
        have hlen1 : w₁.length ≤ c₁ * (x.length + 1) ^ K :=
          le_trans hl₁ (Nat.mul_le_mul_left c₁ hp1)
        have hlen2 : w₂.length ≤ c₂ * (x.length + 1) ^ K :=
          le_trans hl₂ (Nat.mul_le_mul_left c₂ hp2)
        rw [pairWord_length]
        change 2 * w₁.length + w₂.length + 1 ≤ (2 * c₁ + c₂ + 1) * (x.length + 1) ^ K
        simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
        omega
      · simp [V, isPairWord_pairWord, hl₁, hl₂, hv₁, hv₂]
    · rintro ⟨w, _, hw⟩
      simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hw
      exact ⟨⟨fstWord w, hw.1.1.1.2, hw.1.2⟩, ⟨sndWord w, hw.1.1.2, hw.2⟩⟩
  · simp only [V, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    have hf : fstWord w₁ = fstWord w₂ := hu₁ x _ _ ha.1.2 hb.1.2
    have hs : sndWord w₁ = sndWord w₂ := hu₂ x _ _ ha.2 hb.2
    rw [← pairWord_of_isPairWord ha.1.1.1.1, ← pairWord_of_isPairWord hb.1.1.1.1, hf, hs]

/-- **`NP` is closed under intersection (`inNP_inter`)**. -/
theorem inNP_inter {L₁ L₂ : Word → Bool} (h₁ : InNP L₁) (h₂ : InNP L₂) :
    InNP (fun x => L₁ x && L₂ x) := by
  rcases h₁ with ⟨V₁, c₁, k₁, hV₁, hs₁⟩
  rcases h₂ with ⟨V₂, c₂, k₂, hV₂, hs₂⟩
  let V : Word → Word → Bool := fun x w =>
    isPairWord w &&
      decide ((fstWord w).length ≤ c₁ * (x.length + 1) ^ k₁) &&
      decide ((sndWord w).length ≤ c₂ * (x.length + 1) ^ k₂) &&
      V₁ x (fstWord w) && V₂ x (sndWord w)
  have hc₁ : CorePolyTimeFn (fun z => [V₁ (fstWord z) (sndWord z)]) :=
    (polyTimeVerifier_iff_core V₁).mp hV₁
  have hc₂ : CorePolyTimeFn (fun z => [V₂ (fstWord z) (sndWord z)]) :=
    (polyTimeVerifier_iff_core V₂).mp hV₂
  have hV : PolyTimeVerifier V := by
    refine (polyTimeVerifier_iff_core V).mpr ?_
    have hpair := core_comp core_isPairWord core_snd
    have hl1 : CorePolyTimeFn (fun z =>
        [decide ((fstWord (sndWord z)).length ≤ c₁ * ((fstWord z).length + 1) ^ k₁)]) :=
      (core_comp (core_lenLePoly c₁ k₁) (core_pair core_fst (core_fst_of core_snd))).of_eq
        fun z => by simp only [fstWord_pairWord, sndWord_pairWord]
    have hl2 : CorePolyTimeFn (fun z =>
        [decide ((sndWord (sndWord z)).length ≤ c₂ * ((fstWord z).length + 1) ^ k₂)]) :=
      (core_comp (core_lenLePoly c₂ k₂) (core_pair core_fst (core_snd_of core_snd))).of_eq
        fun z => by simp only [fstWord_pairWord, sndWord_pairWord]
    have hv1 : CorePolyTimeFn (fun z => [V₁ (fstWord z) (fstWord (sndWord z))]) :=
      (core_comp hc₁ (core_pair core_fst (core_fst_of core_snd))).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hv2 : CorePolyTimeFn (fun z => [V₂ (fstWord z) (sndWord (sndWord z))]) :=
      (core_comp hc₂ (core_pair core_fst (core_snd_of core_snd))).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact core_andBool (core_andBool (core_andBool (core_andBool hpair hl1) hl2) hv1) hv2
  let C := 2 * c₁ + c₂ + 1
  let K := max k₁ k₂
  refine ⟨V, C, K, hV, fun x => ?_⟩
  simp only [Bool.and_eq_true, hs₁ x, hs₂ x]
  constructor
  · rintro ⟨⟨w₁, hl₁, hv₁⟩, ⟨w₂, hl₂, hv₂⟩⟩
    refine ⟨pairWord w₁ w₂, ?_, ?_⟩
    · have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
      have hp1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right hn (le_max_left _ _)
      have hp2 : (x.length + 1) ^ k₂ ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right hn (le_max_right _ _)
      have h1K : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow K _ hn
      have hlen1 : w₁.length ≤ c₁ * (x.length + 1) ^ K :=
        le_trans hl₁ (Nat.mul_le_mul_left c₁ hp1)
      have hlen2 : w₂.length ≤ c₂ * (x.length + 1) ^ K :=
        le_trans hl₂ (Nat.mul_le_mul_left c₂ hp2)
      rw [pairWord_length]
      change 2 * w₁.length + w₂.length + 1 ≤ (2 * c₁ + c₂ + 1) * (x.length + 1) ^ K
      simp only [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
      omega
    · simp [V, isPairWord_pairWord, hl₁, hl₂, hv₁, hv₂]
  · rintro ⟨w, _, hw⟩
    simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hw
    exact ⟨⟨fstWord w, hw.1.1.1.2, hw.1.2⟩, ⟨sndWord w, hw.1.1.2, hw.2⟩⟩

/-- **`NP` is closed under union (`inNP_union`)**. -/
theorem inNP_union {L₁ L₂ : Word → Bool} (h₁ : InNP L₁) (h₂ : InNP L₂) :
    InNP (fun x => L₁ x || L₂ x) := by
  rcases h₁ with ⟨V₁, c₁, k₁, hV₁, hs₁⟩
  rcases h₂ with ⟨V₂, c₂, k₂, hV₂, hs₂⟩
  let V : Word → Word → Bool := fun x w =>
    match w with
    | [] => false
    | false :: w' => decide (w'.length ≤ c₁ * (x.length + 1) ^ k₁) && V₁ x w'
    | true :: w' => decide (w'.length ≤ c₂ * (x.length + 1) ^ k₂) && V₂ x w'
  have hc₁ : CorePolyTimeFn (fun z => [V₁ (fstWord z) (sndWord z)]) :=
    (polyTimeVerifier_iff_core V₁).mp hV₁
  have hc₂ : CorePolyTimeFn (fun z => [V₂ (fstWord z) (sndWord z)]) :=
    (polyTimeVerifier_iff_core V₂).mp hV₂
  have hV : PolyTimeVerifier V := by
    refine (polyTimeVerifier_iff_core V).mpr ?_
    have htail := core_tailW_of core_snd
    have hl1 : CorePolyTimeFn (fun z =>
        [decide ((sndWord z).tail.length ≤ c₁ * ((fstWord z).length + 1) ^ k₁)]) :=
      (core_comp (core_lenLePoly c₁ k₁) (core_pair core_fst htail)).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hv1 : CorePolyTimeFn (fun z => [V₁ (fstWord z) (sndWord z).tail]) :=
      (core_comp hc₁ (core_pair core_fst htail)).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hl2 : CorePolyTimeFn (fun z =>
        [decide ((sndWord z).tail.length ≤ c₂ * ((fstWord z).length + 1) ^ k₂)]) :=
      (core_comp (core_lenLePoly c₂ k₂) (core_pair core_fst htail)).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hv2 : CorePolyTimeFn (fun z => [V₂ (fstWord z) (sndWord z).tail]) :=
      (core_comp hc₂ (core_pair core_fst htail)).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hbranch1 := core_andBool hl1 hv1
    have hbranch2 := core_andBool hl2 hv2
    exact (core_ite (core_isNil_of core_snd) (core_const [false])
      (core_ite (core_comp core_headBit core_snd) hbranch2 hbranch1)).of_eq fun z => by
        dsimp only [V]
        cases sndWord z with
        | nil => rfl
        | cons b w' => cases b <;> rfl
  let C := c₁ + c₂ + 1
  let K := max k₁ k₂
  refine ⟨V, C, K, hV, fun x => ?_⟩
  simp only [Bool.or_eq_true, hs₁ x, hs₂ x]
  constructor
  · intro h
    have hn : 1 ≤ x.length + 1 := Nat.succ_pos _
    have h1K : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow K _ hn
    rcases h with ⟨w, hl, hv⟩ | ⟨w, hl, hv⟩
    · refine ⟨false :: w, ?_, by simp [V, hl, hv]⟩
      have hp1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right hn (le_max_left _ _)
      have hlen1 : w.length ≤ c₁ * (x.length + 1) ^ K :=
        le_trans hl (Nat.mul_le_mul_left c₁ hp1)
      simp only [List.length_cons]
      change w.length + 1 ≤ (c₁ + c₂ + 1) * (x.length + 1) ^ K
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    · refine ⟨true :: w, ?_, by simp [V, hl, hv]⟩
      have hp2 : (x.length + 1) ^ k₂ ≤ (x.length + 1) ^ K :=
        Nat.pow_le_pow_right hn (le_max_right _ _)
      have hlen2 : w.length ≤ c₂ * (x.length + 1) ^ K :=
        le_trans hl (Nat.mul_le_mul_left c₂ hp2)
      simp only [List.length_cons]
      change w.length + 1 ≤ (c₁ + c₂ + 1) * (x.length + 1) ^ K
      simp only [Nat.add_mul, Nat.one_mul]
      omega
  · rintro ⟨w, _, hw⟩
    cases w with
    | nil => simp [V] at hw
    | cons b w' =>
        cases b with
        | false =>
            simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hw
            exact Or.inl ⟨w', hw.1, hw.2⟩
        | true =>
            simp only [V, Bool.and_eq_true, decide_eq_true_eq] at hw
            exact Or.inr ⟨w', hw.1, hw.2⟩

/-- `InP` is downward closed under polynomial-time many-one reductions (`≤_m^p`). -/
theorem inP_of_polyReduces {L₁ L₂ : Word → Bool}
    (hred : PolyManyOneReduces L₁ L₂) (h₂ : InP L₂) : InP L₁ := by
  rcases hred with ⟨f, hf, hspec⟩
  have h2bm : BMPolyTimeFn (fun x => [L₂ x]) := (inP_iff_bmPolyTimeBool L₂).mp h₂
  exact (inP_iff_bmPolyTimeBool L₁).mpr
    ((bmPolyTimeFn_comp h2bm hf).of_eq fun x => congrArg (fun b => [b]) (hspec x).symm)

private theorem poly_bound_compose (cf df cw kw n : Nat) :
    cw * (cf * (n + 1) ^ df + 1) ^ kw ≤
      (cw * (cf + 1) ^ kw) * (n + 1) ^ (df * kw) := by
  have hn : 1 ≤ n + 1 := Nat.succ_pos _
  have h1 : 1 ≤ (n + 1) ^ df := Nat.one_le_pow df _ hn
  have hbase : cf * (n + 1) ^ df + 1 ≤ (cf + 1) * (n + 1) ^ df := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hpow : (cf * (n + 1) ^ df + 1) ^ kw ≤ (cf + 1) ^ kw * (n + 1) ^ (df * kw) := by
    calc (cf * (n + 1) ^ df + 1) ^ kw
        ≤ ((cf + 1) * (n + 1) ^ df) ^ kw := Nat.pow_le_pow_left hbase kw
      _ = (cf + 1) ^ kw * ((n + 1) ^ df) ^ kw := Nat.mul_pow _ _ _
      _ = (cf + 1) ^ kw * (n + 1) ^ (df * kw) := by rw [← Nat.pow_mul]
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left cw hpow

/-- **`UP` is downward closed under polynomial-time many-one reductions (`≤_m^p`)**. -/
theorem inUP_of_polyReduces {L₁ L₂ : Word → Bool}
    (hred : PolyManyOneReduces L₁ L₂) (h₂ : InUP L₂) : InUP L₁ := by
  rcases hred with ⟨f, hf, hspec⟩
  rcases h₂ with ⟨V₂, cw, kw, hV₂, hs₂, hu₂⟩
  obtain ⟨cf, df, hflen⟩ := bmPolyTimeFn_len_le hf
  let V₁ : Word → Word → Bool := fun x w =>
    decide (w.length ≤ cw * ((f x).length + 1) ^ kw) && V₂ (f x) w
  have hfcore : CorePolyTimeFn f := (corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf
  have hV2core : CorePolyTimeFn (fun z => [V₂ (fstWord z) (sndWord z)]) :=
    (polyTimeVerifier_iff_core V₂).mp hV₂
  have hV₁ : PolyTimeVerifier V₁ := by
    refine (polyTimeVerifier_iff_core V₁).mpr ?_
    have hpair := core_pair (core_comp hfcore core_fst) core_snd
    have hlen : CorePolyTimeFn (fun z =>
        [decide ((sndWord z).length ≤ cw * ((f (fstWord z)).length + 1) ^ kw)]) :=
      (core_comp (core_lenLePoly cw kw) hpair).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hv : CorePolyTimeFn (fun z => [V₂ (f (fstWord z)) (sndWord z)]) :=
      (core_comp hV2core hpair).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact core_andBool hlen hv
  let C := cw * (cf + 1) ^ kw
  let K := df * kw
  refine ⟨V₁, C, K, hV₁, fun x => ?_, fun x w₁ w₂ ha hb => ?_⟩
  · rw [hspec x, hs₂ (f x)]
    constructor
    · rintro ⟨w, hlen, hv⟩
      have hbound : w.length ≤ C * (x.length + 1) ^ K :=
        le_trans hlen (le_trans
          (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (Nat.succ_le_succ (hflen x)) kw))
          (poly_bound_compose cf df cw kw x.length))
      exact ⟨w, hbound, by simp [V₁, hlen, hv]⟩
    · rintro ⟨w, _, hv⟩
      simp only [V₁, Bool.and_eq_true, decide_eq_true_eq] at hv
      exact ⟨w, hv.1, hv.2⟩
  · simp only [V₁, Bool.and_eq_true, decide_eq_true_eq] at ha hb
    exact hu₂ (f x) w₁ w₂ ha.2 hb.2

/-- **`NP` is downward closed under polynomial-time many-one reductions (`≤_m^p`)**. -/
theorem inNP_of_polyReduces {L₁ L₂ : Word → Bool}
    (hred : PolyManyOneReduces L₁ L₂) (h₂ : InNP L₂) : InNP L₁ := by
  rcases hred with ⟨f, hf, hspec⟩
  rcases h₂ with ⟨V₂, cw, kw, hV₂, hs₂⟩
  obtain ⟨cf, df, hflen⟩ := bmPolyTimeFn_len_le hf
  let V₁ : Word → Word → Bool := fun x w =>
    decide (w.length ≤ cw * ((f x).length + 1) ^ kw) && V₂ (f x) w
  have hfcore : CorePolyTimeFn f := (corePolyTimeFn_iff_bmPolyTimeFn f).mpr hf
  have hV2core : CorePolyTimeFn (fun z => [V₂ (fstWord z) (sndWord z)]) :=
    (polyTimeVerifier_iff_core V₂).mp hV₂
  have hV₁ : PolyTimeVerifier V₁ := by
    refine (polyTimeVerifier_iff_core V₁).mpr ?_
    have hpair := core_pair (core_comp hfcore core_fst) core_snd
    have hlen : CorePolyTimeFn (fun z =>
        [decide ((sndWord z).length ≤ cw * ((f (fstWord z)).length + 1) ^ kw)]) :=
      (core_comp (core_lenLePoly cw kw) hpair).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hv : CorePolyTimeFn (fun z => [V₂ (f (fstWord z)) (sndWord z)]) :=
      (core_comp hV2core hpair).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    exact core_andBool hlen hv
  let C := cw * (cf + 1) ^ kw
  let K := df * kw
  refine ⟨V₁, C, K, hV₁, fun x => ?_⟩
  rw [hspec x, hs₂ (f x)]
  constructor
  · rintro ⟨w, hlen, hv⟩
    have hbound : w.length ≤ C * (x.length + 1) ^ K :=
      le_trans hlen (le_trans
        (Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (Nat.succ_le_succ (hflen x)) kw))
        (poly_bound_compose cf df cw kw x.length))
    exact ⟨w, hbound, by simp [V₁, hlen, hv]⟩
  · rintro ⟨w, _, hv⟩
    simp only [V₁, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨w, hv.1, hv.2⟩

/-- `co-NP` is downward closed under polynomial-time many-one reductions (`≤_m^p`). -/
theorem inCoNP_of_polyReduces {L₁ L₂ : Word → Bool}
    (hred : PolyManyOneReduces L₁ L₂) (h₂ : InCoNP L₂) : InCoNP L₁ := by
  rcases hred with ⟨f, hf, hspec⟩
  exact inNP_of_polyReduces ⟨f, hf, fun x => congrArg (!·) (hspec x)⟩ h₂

/-- `NP ∩ co-NP` is downward closed under polynomial-time many-one reductions (`≤_m^p`). -/
theorem inNPInterCoNP_of_polyReduces {L₁ L₂ : Word → Bool}
    (hred : PolyManyOneReduces L₁ L₂) (h₂ : InNPInterCoNP L₂) : InNPInterCoNP L₁ :=
  ⟨inNP_of_polyReduces hred h₂.1, inCoNP_of_polyReduces hred h₂.2⟩

/-! ## Section 3: Honest Functions and Worst-Case One-Way Functions -/

/-- A function `f : Word → Word` is **honest** (polynomially honest) iff it never shrinks inputs
super-polynomially: `∃ c d, ∀ x, |x| ≤ c * |f x| ^ d + c`. -/
def IsHonest (f : Word → Word) : Prop :=
  ∃ c d : Nat, ∀ x : Word, x.length ≤ c * (f x).length ^ d + c

/-- Equivalent `( |f x| + 1 ) ^ D` formulation of polynomial honesty, convenient for clocked
polynomial-time loop budgets. -/
theorem isHonest_iff_add_one (f : Word → Word) :
    IsHonest f ↔ ∃ C D : Nat, ∀ x : Word, x.length ≤ C * ((f x).length + 1) ^ D := by
  constructor
  · rintro ⟨c, d, h⟩
    refine ⟨2 * c, d, fun x => ?_⟩
    have h1 : 1 ≤ ((f x).length + 1) ^ d := Nat.one_le_pow d _ (Nat.succ_pos _)
    have hp : (f x).length ^ d ≤ ((f x).length + 1) ^ d := Nat.pow_le_pow_left (Nat.le_succ _) d
    have hcx := h x
    calc x.length ≤ c * (f x).length ^ d + c := hcx
      _ ≤ c * ((f x).length + 1) ^ d + c * ((f x).length + 1) ^ d :=
          Nat.add_le_add (Nat.mul_le_mul_left c hp) (Nat.le_mul_of_pos_right c h1)
      _ = (2 * c) * ((f x).length + 1) ^ d := by ring
  · rintro ⟨C, D, h⟩
    refine ⟨C * 2 ^ D, D, fun x => ?_⟩
    have hx := h x
    by_cases h0 : (f x).length = 0
    · rw [h0] at hx ⊢
      simp only [Nat.zero_add, Nat.one_pow, Nat.mul_one] at hx
      have h2 : 1 ≤ 2 ^ D := Nat.one_le_pow D 2 (by omega)
      have : C ≤ C * 2 ^ D := Nat.le_mul_of_pos_right C h2
      omega
    · have hge : 1 ≤ (f x).length := Nat.pos_of_ne_zero h0
      have hbase : (f x).length + 1 ≤ 2 * (f x).length := by omega
      have hpow : ((f x).length + 1) ^ D ≤ 2 ^ D * (f x).length ^ D := by
        rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hbase D
      have hm : C * ((f x).length + 1) ^ D ≤ C * 2 ^ D * (f x).length ^ D := by
        rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left C hpow
      omega

/-- The identity word function is honest. -/
theorem isHonest_id : IsHonest (fun x : Word => x) :=
  ⟨1, 1, fun x => by simp⟩

/-- Any non-shrinking (or bounded-shrinkage) function `|x| ≤ |f x| + k` is honest. -/
theorem isHonest_of_length_le {f : Word → Word} (k : Nat)
    (h : ∀ x : Word, x.length ≤ (f x).length + k) : IsHonest f :=
  ⟨k + 1, 1, fun x => by
    have hx := h x
    rw [Nat.pow_one]
    have : (f x).length ≤ (k + 1) * (f x).length :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos k)
    omega⟩

/-- Composition of two honest functions is honest. -/
theorem isHonest_comp {f g : Word → Word} (hg : IsHonest g) (hf : IsHonest f) :
    IsHonest (fun x => g (f x)) := by
  rw [isHonest_iff_add_one] at hf hg ⊢
  rcases hf with ⟨cf, df, hfl⟩
  rcases hg with ⟨cg, dg, hgl⟩
  refine ⟨cf * (cg + 1) ^ df, dg * df, fun x => ?_⟩
  have h1 := hfl x
  have h2 := hgl (f x)
  have h3 := poly_bound_compose cg dg cf df (g (f x)).length
  exact le_trans h1 (le_trans
    (Nat.mul_le_mul_left cf (Nat.pow_le_pow_left (Nat.succ_le_succ h2) df)) h3)

/-- Range membership `y ∈ Range(f)`. -/
def InRange (f : Word → Word) (y : Word) : Prop :=
  ∃ x : Word, f x = y

/-- `g` is a right inverse of `f` on `Range(f)`: for every `x`, `f (g (f x)) = f x`. -/
def IsRightInverseOnRange (g f : Word → Word) : Prop :=
  ∀ x : Word, f (g (f x)) = f x

/-- Range-quantified characterization of `IsRightInverseOnRange`. -/
theorem isRightInverseOnRange_iff (g f : Word → Word) :
    IsRightInverseOnRange g f ↔ ∀ y : Word, InRange f y → f (g y) = y := by
  constructor
  · rintro h y ⟨x, rfl⟩
    exact h x
  · intro h x
    exact h (f x) ⟨x, rfl⟩

/-- For an injective function `f`, a right inverse on `Range(f)` is a literal left inverse
`g (f x) = x` everywhere. -/
theorem isRightInverseOnRange_injective_iff {f : Word → Word} (hinj : Function.Injective f)
    (g : Word → Word) :
    IsRightInverseOnRange g f ↔ ∀ x : Word, g (f x) = x := by
  constructor
  · intro h x
    exact hinj (h x)
  · intro h x
    rw [h x]

/-- `f` is **polynomial-time invertible** iff some clocked `BinaryMachine` polynomial-time
function `g` computes a preimage for every element of `Range(f)`. -/
def IsPolyInvertible (f : Word → Word) : Prop :=
  ∃ g : Word → Word, BMPolyTimeFn g ∧ IsRightInverseOnRange g f

/-- `f` is a **worst-case one-way function** (Grollmann–Selman 1988) iff `f` is polynomial-time
computable, polynomially honest, and NOT polynomial-time invertible. -/
def IsWorstCaseOneWay (f : Word → Word) : Prop :=
  BMPolyTimeFn f ∧ IsHonest f ∧ ¬ IsPolyInvertible f

/-- `f` is a **worst-case one-way injection** (1-to-1 one-way function, Grollmann–Selman 1988)
iff `f` is a worst-case one-way function and globally injective. -/
def IsOneWayInjection (f : Word → Word) : Prop :=
  IsWorstCaseOneWay f ∧ Function.Injective f

/-- Every one-way injection is in particular a worst-case one-way function. -/
theorem isOneWayInjection_implies_worstCaseOneWay {f : Word → Word}
    (h : IsOneWayInjection f) : IsWorstCaseOneWay f :=
  h.1

/-- The identity word function is polynomial-time invertible. -/
theorem isPolyInvertible_id : IsPolyInvertible (fun x : Word => x) :=
  ⟨fun x => x, bmPolyTimeFn_id, fun _ => rfl⟩

/-- Any function with a polynomial-time left inverse is polynomial-time invertible. -/
theorem isPolyInvertible_of_leftInverse {f g : Word → Word} (hg : BMPolyTimeFn g)
    (hinv : ∀ x : Word, g (f x) = x) : IsPolyInvertible f :=
  ⟨g, hg, fun x => congrArg f (hinv x)⟩

end PNP.GS88HonestOneWayAndUPCore
