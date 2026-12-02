/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.EffectivePSimulationCore
import PNP.CanonicalPairsAndOptimalSystems
import PNP.ExtendedResEquivEF
import PNP.ImplicitResExponentialSpeedup
import PNP.ProofComplexityDiagonalizationAtlas

/-!
# Pitassi–Santhanam Effective Separations, Tseitin Extensions, and Reflection Characterization

This module develops three core structural results around Pitassi and Santhanam's (*ICS 2010*,
pp. 370–382) effectively polynomial simulations, building directly on `PNP.EffectivePSimulationCore`,
`PNP.ExtendedResEquivEF`, `PNP.ImplicitResExponentialSpeedup`, and
`PNP.ProofComplexityDiagonalizationAtlas`:

1. **Unconditional Strict Separation of `≤_p` and `≤_{eff-p}`
   (`pSim_strictly_stronger_than_effPSim`, Sections 1–2):**
   - Constructs a polynomial-time syntactic truth-preserving formula transformation
     `doubleNegZeroVar : Word → Word` (wrapping 0-variable formulas `φ` as `¬¬φ`) and its inverse
     `stripDoubleNegZeroVar`, together with an explicit polynomial-time exponential-length gate
     `isExpLong` (`2 ^ |x| ≤ |pairProof x pf|`) and an infinite family of unsatisfiable 0-variable
     formulas `falsumChainWord k` (`⊥ ∧ (⊥ ∧ ...)`).
   - Constructs two explicit sound and complete `CookReckhowVerifier`s `fastChainVerifier` (`Q`)
     and `gatedDoubleNegVerifier` (`P`) such that `P` **unconditionally effectively `p`-simulates**
     `Q` (even parameter-free: `EffPSim0 P Q` and `EffPSim P Q`), yet `P` **unconditionally does
     NOT simulate** `Q` (`¬ optimalSimulates P Q` and `¬ pSimulates P Q`).
2. **Tseitin-Extension Effective Simulation & Formula-Only Lower-Bound Preservation (Section 3):**
   - Proves equisatisfiability (`erExtendedCNF_unsat_iff`) and linear CNF-size overhead
     (`cnfSize_erExtendedCNF_le`) for Tseitin extension clauses `erExtendedCNF cnf defs`.
   - Shows how formula-level Tseitin extension allows `DAGRes` (`dagResSystem`) to refute
     Tseitin-extended `ER` and `EF` instances—in particular Tseitin-extended `phpCNF n`—in
     polynomial size, while raw `phpCNF n` unconditionally separates `DAGRes` from `ER` and `EF`
     (`dagRes_cannot_p_simulate_er`, `dagRes_cannot_p_simulate_ef`).
   - Formalizes the exact boundary between **proof-independent formula-only extensions** and
     **proof-coupled / reflection-based `f(F, 1^m)` transformations**: any disjoint satisfiable
     extra-variable CNF extension `liftCNF k cnf ++ extra` projects every `DAGResProof` back to
     `DAGResProof cnf` of size `≤ π.size` (`dagRes_project_liftCNF_with_sat_padding`), hence
     preserves the full super-polynomial `DAGRes` lower bound on `phpCNF n`
     (`dagRes_formula_only_padding_preserves_php_lb`).
3. **Exact Reflection Principle Characterization (`effPSim_of_poly_reflection`, Section 4):**
   - Connects directly to `PNP.FinitisticConsistencyAndRefCore` (`RefData`, `PolyProvesRef`,
     `Instantiates`, `ofVerifier`) and `PNP.ProofComplexityDiagonalizationAtlas`.
   - Proves that polynomial-size (resp. polynomial-time) provability of `Ref_Q` in `P` combined
     with effective reflection instantiation yields `EffSim P Q` (resp. `EffPSim P Q`), and proves
     upward transfer of polynomial reflection along effective simulation via `wrapEffVerifier`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PitassiSanthanamSeparations

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.HeytingFPBinaryBridge
open PNP.HeytingRefutationLattice
  (fstWord sndWord pairWord pairWord_length fstWord_pairWord sndWord_pairWord)
open PNP.PolyTimeTransducerBridge hiding Word
open PNP.ProofAutomatabilityCore hiding liftLit liftClause liftCNF liftCNF_eval
open PNP.CanonicalPairsAndOptimalSystems hiding Word
open PNP.EffectivePSimulation
open PNP.FinitisticConsistencyAndRefCore
open PNP.FinitisticConsistencyAndRefCore.ProofRel
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word liftClause
open PNP.ExtendedResAndPR
open PNP.BussFregePHP
open PNP.ImplicitProofs

/-! ## Section 1: Syntactic Double-Negation Transform and Exponential-Length Gate -/

section SyntacticTransform

/-- Auxiliary Boolean check: does `x` start with `[false, false, true, false, true]`
(the canonical encoding of a 0-variable doubly negated formula `¬¬φ`)? -/
def hasDoubleNegTag : Word → Bool
  | false :: false :: true :: false :: true :: _ => true
  | _ => false

/-- Syntactic truth-preserving transformation on raw binary words: wraps any 0-variable word
`false :: body` with double negation `[false, false, true, false, true] ++ body`, leaving all
other words unchanged. -/
def doubleNegZeroVar : Word → Word
  | false :: body => false :: false :: true :: false :: true :: body
  | xs => xs

/-- Left inverse to `doubleNegZeroVar` on tagged words: strips the leading double-negation tag
`[false, false, true, false, true] ++ body ↦ false :: body`. -/
def stripDoubleNegZeroVar : Word → Word
  | false :: false :: true :: false :: true :: body => false :: body
  | xs => xs

/-- Helper: drop `k` leading bits via iterated `List.tail`. -/
def dropHeadBits : Nat → Word → Word
  | 0, xs => xs
  | k + 1, xs => (dropHeadBits k xs).tail

/-- `dropHeadBits k` is polynomial-time computable in `CorePolyTimeFn`. -/
theorem core_dropHeadBits (k : Nat) : CorePolyTimeFn (dropHeadBits k) := by
  induction k with
  | zero => exact core_id
  | succ k ih => exact core_tailW_of ih

/-- Checking whether bit `k` of `x` exists and equals `b`. -/
def hasBitAt (k : Nat) (b : Bool) (x : Word) : Bool :=
  match dropHeadBits k x with
  | [] => false
  | c :: _ => c == b

/-- `hasBitAt k b` is polynomial-time computable in `CorePolyTimeFn`. -/
theorem core_hasBitAt (k : Nat) (b : Bool) : CorePolyTimeFn (fun x => [hasBitAt k b x]) := by
  have hd : CorePolyTimeFn (dropHeadBits k) := core_dropHeadBits k
  have hNil : CorePolyTimeFn (fun x => [(dropHeadBits k x).isEmpty]) := core_isNil_of hd
  have hHead : CorePolyTimeFn (fun x => match dropHeadBits k x with | [] => [] | c :: _ => [c]) :=
    core_comp core_headBit hd
  have hEq : CorePolyTimeFn (fun x =>
      [decide ((match dropHeadBits k x with | [] => [] | c :: _ => [c]) = [b])]) :=
    (core_eq hHead (core_const [b])).of_eq fun x => by
      cases dropHeadBits k x with
      | nil => simp
      | cons c _ => cases c <;> cases b <;> rfl
  refine (core_ite hNil (core_const [false]) hEq).of_eq fun x => ?_
  dsimp only [hasBitAt]
  cases dropHeadBits k x with
  | nil => simp
  | cons c _ => cases c <;> cases b <;> rfl

/-- Boolean conjunction of two `CorePolyTimeFn` predicates. -/
theorem core_boolAnd {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x && q x]) :=
  (core_ite hp hq (core_const [false])).of_eq fun x => by
    cases p x <;> cases q x <;> rfl

/-- Boolean disjunction of two `CorePolyTimeFn` predicates. -/
theorem core_boolOr {p q : Word → Bool}
    (hp : CorePolyTimeFn (fun x => [p x])) (hq : CorePolyTimeFn (fun x => [q x])) :
    CorePolyTimeFn (fun x => [p x || q x]) :=
  (core_ite hp (core_const [true]) hq).of_eq fun x => by
    cases p x <;> cases q x <;> rfl

/-- Boolean negation of a `CorePolyTimeFn` predicate. -/
theorem core_boolNot {p : Word → Bool} (hp : CorePolyTimeFn (fun x => [p x])) :
    CorePolyTimeFn (fun x => [!p x]) :=
  (core_ite hp (core_const [false]) (core_const [true])).of_eq fun x => by
    cases p x <;> rfl

/-- `hasDoubleNegTag` is polynomial-time computable in `CorePolyTimeFn`. -/
theorem core_hasDoubleNegTag : CorePolyTimeFn (fun x => [hasDoubleNegTag x]) := by
  have h0 := core_hasBitAt 0 false
  have h1 := core_hasBitAt 1 false
  have h2 := core_hasBitAt 2 true
  have h3 := core_hasBitAt 3 false
  have h4 := core_hasBitAt 4 true
  have hall := core_boolAnd h0 (core_boolAnd h1 (core_boolAnd h2 (core_boolAnd h3 h4)))
  refine hall.of_eq fun x => ?_
  rcases x with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
  · rfl
  · cases b0 <;> rfl
  · cases b0 <;> cases b1 <;> rfl
  · cases b0 <;> cases b1 <;> cases b2 <;> rfl
  · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

/-- `doubleNegZeroVar` is polynomial-time computable in `CorePolyTimeFn`. -/
theorem core_doubleNegZeroVar : CorePolyTimeFn doubleNegZeroVar := by
  have h0 := core_hasBitAt 0 false
  have hAdd := core_append (core_const [false, false, true, false, true]) (core_tailW_of core_id)
  refine (core_ite h0 hAdd core_id).of_eq fun x => ?_
  cases x with
  | nil => rfl
  | cons b rest => cases b <;> rfl

/-- `stripDoubleNegZeroVar` is polynomial-time computable in `CorePolyTimeFn`. -/
theorem core_stripDoubleNegZeroVar : CorePolyTimeFn stripDoubleNegZeroVar := by
  have hStrip := core_consBit_of (core_dropHeadBits 5) false
  refine (core_ite core_hasDoubleNegTag hStrip core_id).of_eq fun x => ?_
  rcases x with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
  · rfl
  · cases b0 <;> rfl
  · cases b0 <;> cases b1 <;> rfl
  · cases b0 <;> cases b1 <;> cases b2 <;> rfl
  · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> rfl

/-- `stripDoubleNegZeroVar` is a left inverse to `doubleNegZeroVar` on words starting with `false`. -/
theorem stripDoubleNegZeroVar_doubleNegZeroVar_false (body : Word) :
    stripDoubleNegZeroVar (doubleNegZeroVar (false :: body)) = false :: body := rfl

/-- `hasDoubleNegTag (doubleNegZeroVar (false :: body)) = true`. -/
theorem hasDoubleNegTag_doubleNegZeroVar_false (body : Word) :
    hasDoubleNegTag (doubleNegZeroVar (false :: body)) = true := rfl

/-- Exact semantic preservation of `doubleNegZeroVar` on `satWord`. -/
theorem satWord_doubleNegZeroVar (x : Word) : satWord (doubleNegZeroVar x) = satWord x := by
  cases x with
  | nil => rfl
  | cons b body =>
      cases b with
      | true => rfl
      | false =>
          dsimp only [doubleNegZeroVar, satWord]
          rcases h1 : decodeFormula (false :: body) with _ | ⟨n, f⟩
          · rcases h2 : decodeFormula (false :: false :: true :: false :: true :: body) with
              _ | ⟨m, g⟩
            · rfl
            · exfalso
              have heq := (decodeFormula_eq_some_iff _ m g).mp h2
              cases m with
              | succ m' =>
                  simp [encodeFormula, unary, List.replicate_succ] at heq
              | zero =>
                  simp only [encodeFormula, unary, List.replicate_zero, List.nil_append,
                    List.cons_append, List.cons.injEq, true_and] at heq
                  cases g with
                  | falsum => simp [encodeBody] at heq
                  | conj _ _ => simp [encodeBody] at heq
                  | var i => exact Fin.elim0 i
                  | neg g1 =>
                      simp only [encodeBody, List.cons_append, List.nil_append,
                        List.cons.injEq, true_and] at heq
                      cases g1 with
                      | falsum => simp [encodeBody] at heq
                      | conj _ _ => simp [encodeBody] at heq
                      | var i => exact Fin.elim0 i
                      | neg g2 =>
                          simp only [encodeBody, List.cons_append, List.nil_append,
                            List.cons.injEq, true_and] at heq
                          have hfb : false :: body = encodeFormula g2 := by
                            simp [encodeFormula, unary, heq]
                          have hdec := (decodeFormula_eq_some_iff (false :: body) 0 g2).mpr hfb
                          rw [h1] at hdec
                          cases hdec
          · have heq := (decodeFormula_eq_some_iff (false :: body) n f).mp h1
            cases n with
            | succ n' => simp [encodeFormula, unary, List.replicate_succ] at heq
            | zero =>
                simp only [encodeFormula, unary, List.replicate_zero, List.nil_append,
                  List.cons_append, List.cons.injEq, true_and] at heq
                have hdn : false :: false :: true :: false :: true :: body =
                    encodeFormula (FiniteSearch.Formula.neg (FiniteSearch.Formula.neg f)) := by
                  simp [encodeFormula, unary, encodeBody, heq]
                have hdec := (decodeFormula_eq_some_iff _ 0 (.neg (.neg f))).mpr hdn
                rw [hdec]
                dsimp only
                have heval : ∀ a : FiniteSearch.Assignment 0,
                    (FiniteSearch.Formula.neg (FiniteSearch.Formula.neg f)).eval a = f.eval a := by
                  intro a
                  simp [FiniteSearch.Formula.eval]
                cases hsat : FiniteSearch.sat f with
                | true =>
                    obtain ⟨a, ha⟩ := (FiniteSearch.sat_iff_satisfiable f).mp hsat
                    exact (FiniteSearch.sat_iff_satisfiable _).mpr ⟨a, by rw [heval]; exact ha⟩
                | false =>
                    cases hsat2 : FiniteSearch.sat (.neg (.neg f)) with
                    | false => rfl
                    | true =>
                        obtain ⟨a, ha⟩ := (FiniteSearch.sat_iff_satisfiable _).mp hsat2
                        rw [heval] at ha
                        have hcontra := (FiniteSearch.sat_iff_satisfiable f).mpr ⟨a, ha⟩
                        rw [hsat] at hcontra
                        cases hcontra

/-- Exact `coSatWord` preservation of `doubleNegZeroVar`. -/
theorem coSatWord_doubleNegZeroVar (x : Word) : coSatWord x = coSatWord (doubleNegZeroVar x) := by
  simp only [coSatWord, satWord_doubleNegZeroVar]

/-- Exact `coSatWord` preservation of `stripDoubleNegZeroVar`. -/
theorem coSatWord_stripDoubleNegZeroVar (x : Word) :
    coSatWord (stripDoubleNegZeroVar x) = coSatWord x := by
  rcases x with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, rest⟩⟩⟩⟩⟩
  · rfl
  · cases b0 <;> rfl
  · cases b0 <;> cases b1 <;> rfl
  · cases b0 <;> cases b1 <;> cases b2 <;> rfl
  · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl
  · cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
      first | rfl | exact coSatWord_doubleNegZeroVar (false :: rest)

/-- Infinite family of 0-variable unsatisfiable conjunction chains `⊥ ∧ (⊥ ∧ ... ∧ ⊥)`. -/
def conjChainFalsum : Nat → FiniteSearch.Formula 0
  | 0 => .falsum
  | k + 1 => .conj .falsum (conjChainFalsum k)

/-- Every `conjChainFalsum k` is unsatisfiable (`sat = false`). -/
theorem sat_conjChainFalsum (k : Nat) : FiniteSearch.sat (conjChainFalsum k) = false := by
  cases h : FiniteSearch.sat (conjChainFalsum k) with
  | false => rfl
  | true =>
      obtain ⟨a, ha⟩ := (FiniteSearch.sat_iff_satisfiable _).mp h
      cases k with
      | zero => simp [conjChainFalsum, FiniteSearch.Formula.eval] at ha
      | succ k' => simp [conjChainFalsum, FiniteSearch.Formula.eval] at ha

/-- Encoding of `conjChainFalsum u.length` generated directly from witness word `u`. -/
def falsumChainWord (u : Word) : Word :=
  [false] ++ u.flatMap (fun _ => [true, false, false, false]) ++ [false, false]

/-- `falsumChainWord u` equals `encodeFormula (conjChainFalsum u.length)`. -/
theorem falsumChainWord_eq_encodeFormula (u : Word) :
    falsumChainWord u = encodeFormula (conjChainFalsum u.length) := by
  have hbody : ∀ w : Word,
      w.flatMap (fun _ => [true, false, false, false]) ++ [false, false] =
        encodeBody (conjChainFalsum w.length) := by
    intro w
    induction w with
    | nil => rfl
    | cons _ ws ih =>
        simp only [List.flatMap_cons, List.length_cons, conjChainFalsum, encodeBody,
          List.append_assoc]
        rw [← ih]
        rfl
  simp only [falsumChainWord, encodeFormula, unary, List.replicate_zero, List.nil_append,
    List.append_assoc, hbody]

/-- Every `falsumChainWord u` satisfies `coSatWord = true` (and `unSatWord = true`). -/
theorem coSatWord_falsumChainWord (u : Word) : coSatWord (falsumChainWord u) = true := by
  rw [falsumChainWord_eq_encodeFormula, coSatWord_encodeFormula, sat_conjChainFalsum]
  rfl

/-- Exact length of `falsumChainWord u`: `4 * u.length + 3`. -/
theorem falsumChainWord_length (u : Word) : (falsumChainWord u).length = 4 * u.length + 3 := by
  have hfm : ∀ w : Word, (w.flatMap (fun _ => [true, false, false, false])).length = 4 * w.length := by
    intro w
    induction w with
    | nil => rfl
    | cons _ ws ih => simp [List.flatMap_cons, ih]; omega
  simp [falsumChainWord, hfm]

/-- For any nonempty `u`, `falsumChainWord u` does NOT carry the double-negation tag. -/
theorem hasDoubleNegTag_falsumChainWord_cons (b : Bool) (u : Word) :
    hasDoubleNegTag (falsumChainWord (b :: u)) = false := by
  simp [falsumChainWord, hasDoubleNegTag]

private def chainBuildStep (_b : Bool) (acc _u : Word) : Word :=
  let rem := fstWord acc
  let out := sndWord acc
  if rem.isEmpty then acc
  else pairWord rem.tail (true :: false :: false :: false :: out)

private theorem chainBuildStep_foldl (u : Word) :
    ∀ (xs rem out : Word), rem.length = xs.length →
      xs.foldl (fun a b => chainBuildStep b a u) (pairWord rem out) =
        pairWord [] (xs.flatMap (fun _ => [true, false, false, false]) ++ out)
  | [], [], out, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | _ :: xs, _ :: rem, out, h => by
      simp only [List.length_cons, Nat.succ_inj] at h
      have hs' : ∀ d b, chainBuildStep d (pairWord (b :: rem) out) u =
          pairWord rem (true :: false :: false :: false :: out) := fun _ _ => by
        simp [chainBuildStep]
      rw [List.foldl_cons, hs']
      have ih := chainBuildStep_foldl u xs rem (true :: false :: false :: false :: out) h
      have happ : xs.flatMap (fun _ => [true, false, false, false]) ++
          (true :: false :: false :: false :: out) =
          (true :: false :: false :: false ::
            (xs.flatMap (fun _ => [true, false, false, false]) ++ out)) := by
        clear ih h hs'
        induction xs with
        | nil => rfl
        | cons _ ys ihy =>
            simp only [List.flatMap_cons, List.cons_append, List.nil_append] at ihy ⊢
            rw [ihy]
      simpa [List.flatMap_cons, happ] using ih

/-- `falsumChainWord` is polynomial-time computable in `CorePolyTimeFn`. -/
theorem core_falsumChainWord : CorePolyTimeFn falsumChainWord := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hout4 := core_consBit_of (core_consBit_of (core_consBit_of
    (core_consBit_of hout false) false) false) true
  have hstep : CorePolyTimeFn
      (fun p => chainBuildStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem) hout4)).of_eq fun p => by
      dsimp only [chainBuildStep]
      cases fstWord (fstWord (sndWord p)) <;> simp
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [false, false])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ 4 * rem.length + out.length = 4 * u.length + 2)
    15 1
    (fun u => ⟨u, [false, false], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hl⟩ => by
      subst hacc_eq
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], out, by simp [chainBuildStep], hl⟩
      | cons _ rs =>
          exact ⟨rs, true :: false :: false :: false :: out, by simp [chainBuildStep],
            by simp at hl ⊢; omega⟩)
  refine (core_consBit_of (core_snd_of hloop) false).of_eq fun u => ?_
  have hfold := congrArg sndWord (chainBuildStep_foldl u u u [false, false] rfl)
  simp only [sndWord_pairWord] at hfold
  simp [falsumChainWord, hfold]

/-- Bounded length-doubling step used to check `2 ^ |x| ≤ |z|` in linear time. -/
def doubleLenStep (_b : Bool) (acc z : Word) : Word :=
  if (acc ++ acc).length ≤ z.length then acc ++ acc else []

private theorem doubleLenStep_foldl (z : Word) :
    ∀ (xs acc : Word), acc.length ≤ z.length →
      (xs.foldl (fun a b => doubleLenStep b a z) acc).length =
        if acc.length * 2 ^ xs.length ≤ z.length then acc.length * 2 ^ xs.length else 0
  | [], acc, hacc => by
      simp [hacc]
  | b :: xs, acc, _ => by
      rw [List.foldl_cons]
      by_cases h2 : (acc ++ acc).length ≤ z.length
      · have hs : doubleLenStep b acc z = acc ++ acc := by
          simp only [doubleLenStep, h2, ↓reduceIte]
        rw [hs]
        have ih := doubleLenStep_foldl z xs (acc ++ acc) h2
        rw [List.length_append] at ih
        have hmul : (acc.length + acc.length) * 2 ^ xs.length =
            acc.length * 2 ^ (xs.length + 1) := by ring
        simpa [List.length_cons, hmul] using ih
      · have hs : doubleLenStep b acc z = [] := by
          simp only [doubleLenStep, h2, ↓reduceIte]
        rw [hs]
        have ih := doubleLenStep_foldl z xs [] (Nat.zero_le _)
        have hgt : ¬ acc.length * 2 ^ (xs.length + 1) ≤ z.length := by
          rw [List.length_append] at h2
          have hpow : 1 ≤ 2 ^ xs.length := Nat.one_le_pow _ 2 (by decide)
          have hstep : acc.length + acc.length ≤ acc.length * 2 ^ (xs.length + 1) := by
            calc acc.length + acc.length = acc.length * 2 := by omega
              _ ≤ acc.length * 2 * 2 ^ xs.length := Nat.le_mul_of_pos_right _ hpow
              _ = acc.length * 2 ^ (xs.length + 1) := by ring
          omega
        simpa [List.length_cons, hgt] using ih

/-- Exponential-length gate on paired words `z = pairProof x pf`: returns `true` iff
`2 ^ (pairFst z).length ≤ z.length`. -/
def isExpLongPair (z : Word) : Bool :=
  !((pairFst z).foldl (fun a b => doubleLenStep b a z)
      (if 1 ≤ z.length then [true] else [])).isEmpty

/-- Exact specification of `isExpLongPair` on `pairProof x pf`. -/
theorem isExpLongPair_pairProof_iff (x pf : Word) :
    isExpLongPair (pairProof x pf) = true ↔ 2 ^ x.length ≤ (pairProof x pf).length := by
  have h1 : 1 ≤ (pairProof x pf).length := by simp [pairProof_length]
  dsimp only [isExpLongPair]
  simp only [pairFst_pairProof, h1, ↓reduceIte]
  have hlen := doubleLenStep_foldl (pairProof x pf) x [true] (by simp [h1])
  simp only [List.length_singleton, Nat.one_mul] at hlen
  by_cases h : 2 ^ x.length ≤ (pairProof x pf).length
  · simp only [h, ↓reduceIte] at hlen
    have hpos : 0 < 2 ^ x.length := Nat.pos_of_ne_zero (Nat.ne_of_gt (Nat.one_le_pow _ 2 (by decide)))
    have hne : (x.foldl (fun a b => doubleLenStep b a (pairProof x pf)) [true]) ≠ [] := by
      intro hemp; rw [hemp] at hlen; simp at hlen; omega
    exact ⟨fun _ => h, fun _ => by simp [List.isEmpty_iff, hne]⟩
  · simp only [h, ↓reduceIte] at hlen
    have hemp : (x.foldl (fun a b => doubleLenStep b a (pairProof x pf)) [true]) = [] :=
      List.eq_nil_of_length_eq_zero hlen
    exact ⟨fun ht => by simp [hemp] at ht, fun hle => absurd hle h⟩

/-- `isExpLongPair` is polynomial-time computable in `CorePolyTimeFn`. -/
theorem core_isExpLongPair : CorePolyTimeFn (fun z => [isExpLongPair z]) := by
  have hInit : CorePolyTimeFn (fun z => if 1 ≤ z.length then [true] else []) :=
    (core_ite (core_isNil_of core_id) (core_const []) (core_const [true])).of_eq fun z => by
      cases z <;> simp
  have hAcc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hZ : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
  have hDouble : CorePolyTimeFn (fun p : Word => fstWord (sndWord p) ++ fstWord (sndWord p)) :=
    core_append hAcc hAcc
  have hCond : CorePolyTimeFn (fun p : Word =>
      [decide ((fstWord (sndWord p) ++ fstWord (sndWord p)).length ≤ (sndWord (sndWord p)).length)]) :=
    (core_comp core_lenLe (core_pair hDouble hZ)).of_eq fun p => by simp
  have hStep : CorePolyTimeFn (fun p =>
      doubleLenStep ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite hCond hDouble (core_const [])).of_eq fun p => by
      dsimp only [doubleLenStep]
      by_cases h : (fstWord (sndWord p) ++ fstWord (sndWord p)).length ≤ (sndWord (sndWord p)).length
      · simp [h]
      · simp [h]
  have hFold : CorePolyTimeFn (fun z =>
      (pairFst z).foldl (fun a b => doubleLenStep b a z)
        (if 1 ≤ z.length then [true] else [])) :=
    core_loopBits_bounded core_pairFst hInit hStep
      (fun u acc => acc.length ≤ u.length) 1 1
      (fun u => by cases u <;> simp)
      (fun u _ acc hacc => by
        refine ⟨by rw [Nat.one_mul, Nat.pow_one]; omega, ?_⟩
        dsimp only [doubleLenStep]
        split_ifs with h
        · exact h
        · exact Nat.zero_le _)
  exact core_boolNot (core_isNil_of hFold)

end SyntacticTransform

/-! ## Section 2: Unconditional Strict Separation of `≤_p` and `≤_{eff-p}` -/

section StrictSeparation

private def fastChainAccFn (z : Word) : Bool :=
  match unpackPairProof z with
  | none => false
  | some (x, pf) => truthTableVerifier.accepts x pf || decide (x = falsumChainWord pf)

private theorem core_fastChainAcc : CorePolyTimeFn (fun z => [fastChainAccFn z]) := by
  have hOk : CorePolyTimeFn (fun z => [(unpackPairProof z).isSome]) := core_unpackPair_ok core_id
  have hTT := core_runTotalBMProgBool truthTableVerifier.total
    (core_pairProof_of core_pairFst core_pairSnd)
  have hEq := core_eq core_pairFst (core_comp core_falsumChainWord core_pairSnd)
  have hOr : CorePolyTimeFn (fun z =>
      [(decide (BinaryMachine.evaluate truthTableVerifier.prog
          (pairProof (pairFst z) (pairSnd z))
          (truthTableVerifier.c * ((pairProof (pairFst z) (pairSnd z)).length + 1) ^
            truthTableVerifier.k) = some true)) ||
        (pairFst z == falsumChainWord (pairSnd z))]) :=
    core_boolOr hTT hEq
  refine (core_ite hOk hOr (core_const [false])).of_eq fun z => ?_
  have hopt : unpackPairProof z = none ∨ ∃ x pf, unpackPairProof z = some (x, pf) := by
    cases unpackPairProof z with
    | none => exact Or.inl rfl
    | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
  rcases hopt with hz | ⟨x, pf, hz⟩
  · simp [fastChainAccFn, hz]
  · simp only [fastChainAccFn, pairFst, pairSnd, hz, ClockedVerifierFor.accepts,
      Option.isSome_some, List.head?_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq, and_true]
    have h1 : decide (BinaryMachine.evaluate truthTableVerifier.prog (pairProof x pf)
          (truthTableVerifier.c * ((pairProof x pf).length + 1) ^ truthTableVerifier.k) =
            some true) =
        (BinaryMachine.evaluate truthTableVerifier.prog (pairProof x pf)
          (truthTableVerifier.c * ((pairProof x pf).length + 1) ^ truthTableVerifier.k) ==
            some true) := by
      cases BinaryMachine.evaluate truthTableVerifier.prog (pairProof x pf)
        (truthTableVerifier.c * ((pairProof x pf).length + 1) ^ truthTableVerifier.k) with
      | none => rfl
      | some b => cases b <;> rfl
    have h2 : (x == falsumChainWord pf) = decide (x = falsumChainWord pf) := by
      by_cases h : x = falsumChainWord pf <;> simp [h]
    rw [h1, h2]

private noncomputable def fastChainDecider : BMDeciderWitness fastChainAccFn :=
  bmTransducerBool_to_bmDecider
    (Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp core_fastChainAcc))

/-- Concrete sound and complete `CookReckhowVerifier` extending `truthTableVerifier` with linear
proofs `pf = unaryOnes k` for the conjunction-chain family `falsumChainWord (unaryOnes k)`. -/
noncomputable def fastChainVerifier : CookReckhowVerifier where
  prog := fastChainDecider.prog
  c := fastChainDecider.coeff
  k := fastChainDecider.deg
  total := fun z => ⟨fastChainAccFn z, fastChainDecider.spec z⟩
  sound := fun x pf hacc => by
    rw [fastChainDecider.spec (pairProof x pf)] at hacc
    have h1 : fastChainAccFn (pairProof x pf) = true := Option.some.inj hacc
    simp only [fastChainAccFn, unpackPairProof_pairProof, Bool.or_eq_true,
      decide_eq_true_eq] at h1
    rcases h1 with hTT | rfl
    · exact truthTableVerifier.accepts_sound hTT
    · exact coSatWord_falsumChainWord pf
  complete := fun x hx => by
    obtain ⟨pf, hpf⟩ := truthTableVerifier.accepts_complete hx
    refine ⟨pf, ?_⟩
    rw [fastChainDecider.spec (pairProof x pf)]
    simp only [fastChainAccFn, unpackPairProof_pairProof, hpf, Bool.true_or]

/-- Exact acceptance characterization of `fastChainVerifier`. -/
@[simp] theorem fastChainVerifier_accepts (x pf : Word) :
    fastChainVerifier.accepts x pf =
      (truthTableVerifier.accepts x pf || decide (x = falsumChainWord pf)) := by
  change (BinaryMachine.evaluate fastChainDecider.prog (pairProof x pf)
    (fastChainDecider.coeff * ((pairProof x pf).length + 1) ^ fastChainDecider.deg) ==
      some true) = _
  rw [fastChainDecider.spec (pairProof x pf)]
  simp only [fastChainAccFn, unpackPairProof_pairProof]
  cases (truthTableVerifier.accepts x pf || decide (x = falsumChainWord pf)) <;> rfl

private noncomputable def gatedAccFn (z : Word) : Bool :=
  match unpackPairProof z with
  | none => false
  | some (x, pf) =>
      if hasDoubleNegTag x then
        fastChainVerifier.accepts (stripDoubleNegZeroVar x) pf
      else
        match unpackPairProof pf with
        | none => false
        | some (_, pf0) => isExpLongPair z && truthTableVerifier.accepts x pf0

private theorem core_gatedAcc : CorePolyTimeFn (fun z => [gatedAccFn z]) := by
  have hOk1 : CorePolyTimeFn (fun z => [(unpackPairProof z).isSome]) := core_unpackPair_ok core_id
  have hTag : CorePolyTimeFn (fun z => [hasDoubleNegTag (pairFst z)]) :=
    core_comp core_hasDoubleNegTag core_pairFst
  have hFast := core_runTotalBMProgBool fastChainVerifier.total
    (core_pairProof_of (core_comp core_stripDoubleNegZeroVar core_pairFst) core_pairSnd)
  have hOk2 : CorePolyTimeFn (fun z => [(unpackPairProof (pairSnd z)).isSome]) :=
    core_unpackPair_ok core_pairSnd
  have hTT := core_runTotalBMProgBool truthTableVerifier.total
    (core_pairProof_of core_pairFst (core_comp core_pairSnd core_pairSnd))
  have hExpAndTT := core_boolAnd core_isExpLongPair hTT
  have hUntagged := core_ite hOk2 hExpAndTT (core_const [false])
  have hBody := core_ite hTag hFast hUntagged
  refine (core_ite hOk1 hBody (core_const [false])).of_eq fun z => ?_
  have hopt1 : unpackPairProof z = none ∨ ∃ x pf, unpackPairProof z = some (x, pf) := by
    cases unpackPairProof z with
    | none => exact Or.inl rfl
    | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
  rcases hopt1 with hz | ⟨x, pf, hz⟩
  · simp [gatedAccFn, hz]
  · cases htg : hasDoubleNegTag x with
    | true =>
        simp only [gatedAccFn, pairFst, pairSnd, hz, htg, ClockedVerifierFor.accepts,
          Option.isSome_some, List.head?_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq,
          and_true]
        cases BinaryMachine.evaluate fastChainVerifier.prog
          (pairProof (stripDoubleNegZeroVar x) pf)
          (fastChainVerifier.c * ((pairProof (stripDoubleNegZeroVar x) pf).length + 1) ^
            fastChainVerifier.k) with
        | none => rfl
        | some b => cases b <;> rfl
    | false =>
        have hopt2 : unpackPairProof pf = none ∨ ∃ u pf0, unpackPairProof pf = some (u, pf0) := by
          cases unpackPairProof pf with
          | none => exact Or.inl rfl
          | some q => exact Or.inr ⟨q.1, q.2, rfl⟩
        rcases hopt2 with hp | ⟨u, pf0, hp⟩
        · simp [gatedAccFn, pairFst, pairSnd, hz, htg, hp]
        · have hsf : ((some false : Option Bool) == some true) = false := rfl
          simp only [gatedAccFn, pairFst, pairSnd, hz, htg, hp, ClockedVerifierFor.accepts,
            Option.isSome_some, List.head?_cons, beq_self_eq_true, hsf, ↓reduceIte,
            List.cons.injEq, and_true, Bool.false_eq_true]
          have h1 : decide (BinaryMachine.evaluate truthTableVerifier.prog (pairProof x pf0)
                (truthTableVerifier.c * ((pairProof x pf0).length + 1) ^
                  truthTableVerifier.k) = some true) =
              (BinaryMachine.evaluate truthTableVerifier.prog (pairProof x pf0)
                (truthTableVerifier.c * ((pairProof x pf0).length + 1) ^
                  truthTableVerifier.k) == some true) := by
            cases BinaryMachine.evaluate truthTableVerifier.prog (pairProof x pf0)
              (truthTableVerifier.c * ((pairProof x pf0).length + 1) ^ truthTableVerifier.k) with
            | none => rfl
            | some b => cases b <;> rfl
          rw [h1]

private noncomputable def gatedDecider : BMDeciderWitness gatedAccFn :=
  bmTransducerBool_to_bmDecider
    (Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp core_gatedAcc))

/-- Concrete sound and complete `CookReckhowVerifier` that accepts short `fastChainVerifier` proofs
on doubly negated 0-variable formulas (`hasDoubleNegTag x = true`), while enforcing exponential
proof padding (`2 ^ |x| ≤ |pairProof x pf|`) on untagged formulas (`hasDoubleNegTag x = false`). -/
noncomputable def gatedDoubleNegVerifier : CookReckhowVerifier where
  prog := gatedDecider.prog
  c := gatedDecider.coeff
  k := gatedDecider.deg
  total := fun z => ⟨gatedAccFn z, gatedDecider.spec z⟩
  sound := fun x pf hacc => by
    rw [gatedDecider.spec (pairProof x pf)] at hacc
    have h1 : gatedAccFn (pairProof x pf) = true := Option.some.inj hacc
    simp only [gatedAccFn, unpackPairProof_pairProof] at h1
    cases htg : hasDoubleNegTag x with
    | true =>
        simp only [htg, ↓reduceIte] at h1
        rw [← coSatWord_stripDoubleNegZeroVar x]
        exact fastChainVerifier.accepts_sound h1
    | false =>
        simp only [htg, Bool.false_eq_true, ↓reduceIte] at h1
        rcases hp : unpackPairProof pf with _ | ⟨_, pf0⟩
        · simp [hp] at h1
        · simp only [hp, Bool.and_eq_true] at h1
          exact truthTableVerifier.accepts_sound h1.2
  complete := fun x hx => by
    cases htg : hasDoubleNegTag x with
    | true =>
        have hx' : coSatWord (stripDoubleNegZeroVar x) = true := by
          rw [coSatWord_stripDoubleNegZeroVar]; exact hx
        obtain ⟨pf, hpf⟩ := fastChainVerifier.accepts_complete hx'
        refine ⟨pf, ?_⟩
        rw [gatedDecider.spec (pairProof x pf)]
        simp only [gatedAccFn, unpackPairProof_pairProof, htg, ↓reduceIte, hpf]
    | false =>
        obtain ⟨pf0, hpf0⟩ := truthTableVerifier.accepts_complete hx
        let pad := unaryOnes (2 ^ x.length)
        refine ⟨pairProof pad pf0, ?_⟩
        rw [gatedDecider.spec (pairProof x (pairProof pad pf0))]
        have hexp : isExpLongPair (pairProof x (pairProof pad pf0)) = true := by
          rw [isExpLongPair_pairProof_iff]
          simp only [pairProof_length, pad, unaryOnes_length]
          omega
        simp only [gatedAccFn, unpackPairProof_pairProof, htg, Bool.false_eq_true, ↓reduceIte,
          hexp, hpf0, Bool.and_self]

/-- Exact acceptance characterization of `gatedDoubleNegVerifier`. -/
@[simp] theorem gatedDoubleNegVerifier_accepts (x pf : Word) :
    gatedDoubleNegVerifier.accepts x pf =
      (if hasDoubleNegTag x then
        fastChainVerifier.accepts (stripDoubleNegZeroVar x) pf
      else
        match unpackPairProof pf with
        | none => false
        | some (_, pf0) => isExpLongPair (pairProof x pf) && truthTableVerifier.accepts x pf0) := by
  change (BinaryMachine.evaluate gatedDecider.prog (pairProof x pf)
    (gatedDecider.coeff * ((pairProof x pf).length + 1) ^ gatedDecider.deg) == some true) = _
  rw [gatedDecider.spec (pairProof x pf)]
  simp only [gatedAccFn, unpackPairProof_pairProof]
  cases htg : hasDoubleNegTag x with
  | true =>
      simp only [↓reduceIte]
      cases fastChainVerifier.accepts (stripDoubleNegZeroVar x) pf <;> rfl
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases unpackPairProof pf with
      | none => rfl
      | some p =>
          dsimp only
          cases (isExpLongPair (pairProof x pf) && truthTableVerifier.accepts x p.2) <;> rfl

private noncomputable def fastSplitAccFn (z : Word) : Bool :=
  match unpackPairProof z with
  | none => false
  | some (x, pf) =>
      if hasBitAt 0 false x then
        fastChainVerifier.accepts x pf
      else
        gatedDoubleNegVerifier.accepts x pf

private theorem core_fastSplitAcc : CorePolyTimeFn (fun z => [fastSplitAccFn z]) := by
  have hOk : CorePolyTimeFn (fun z => [(unpackPairProof z).isSome]) := core_unpackPair_ok core_id
  have hB0 : CorePolyTimeFn (fun z => [hasBitAt 0 false (pairFst z)]) :=
    core_comp (core_hasBitAt 0 false) core_pairFst
  have hFast := core_runTotalBMProgBool fastChainVerifier.total
    (core_pairProof_of core_pairFst core_pairSnd)
  have hGated := core_runTotalBMProgBool gatedDoubleNegVerifier.total
    (core_pairProof_of core_pairFst core_pairSnd)
  refine (core_ite hOk (core_ite hB0 hFast hGated) (core_const [false])).of_eq fun z => ?_
  have hopt : unpackPairProof z = none ∨ ∃ x pf, unpackPairProof z = some (x, pf) := by
    cases unpackPairProof z with
    | none => exact Or.inl rfl
    | some p => exact Or.inr ⟨p.1, p.2, rfl⟩
  rcases hopt with hz | ⟨x, pf, hz⟩
  · simp [fastSplitAccFn, hz]
  · cases hb : hasBitAt 0 false x with
    | true =>
        simp only [fastSplitAccFn, pairFst, pairSnd, hz, hb, ClockedVerifierFor.accepts,
          Option.isSome_some, List.head?_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq,
          and_true]
        cases BinaryMachine.evaluate fastChainVerifier.prog (pairProof x pf)
          (fastChainVerifier.c * ((pairProof x pf).length + 1) ^ fastChainVerifier.k) with
        | none => rfl
        | some b => cases b <;> rfl
    | false =>
        simp only [fastSplitAccFn, pairFst, pairSnd, hz, hb, ClockedVerifierFor.accepts,
          Option.isSome_some, List.head?_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq,
          and_true, Bool.false_eq_true]
        cases BinaryMachine.evaluate gatedDoubleNegVerifier.prog (pairProof x pf)
          (gatedDoubleNegVerifier.c * ((pairProof x pf).length + 1) ^ gatedDoubleNegVerifier.k) with
        | none => rfl
        | some b => cases b <;> rfl

private noncomputable def fastSplitDecider : BMDeciderWitness fastSplitAccFn :=
  bmTransducerBool_to_bmDecider
    (Classical.choice ((corePolyTimeFn_iff_bmPolyTimeFn _).mp core_fastSplitAcc))

/-- Concrete sound and complete `CookReckhowVerifier` that accepts linear proofs on 0-variable
conjunction-chain formulas (`hasBitAt 0 false x = true`) via `fastChainVerifier` and coincides
with `gatedDoubleNegVerifier` on all other inputs. -/
noncomputable def fastZeroVarVerifier : CookReckhowVerifier where
  prog := fastSplitDecider.prog
  c := fastSplitDecider.coeff
  k := fastSplitDecider.deg
  total := fun z => ⟨fastSplitAccFn z, fastSplitDecider.spec z⟩
  sound := fun x pf hacc => by
    rw [fastSplitDecider.spec (pairProof x pf)] at hacc
    have h1 : fastSplitAccFn (pairProof x pf) = true := Option.some.inj hacc
    simp only [fastSplitAccFn, unpackPairProof_pairProof] at h1
    cases hb : hasBitAt 0 false x with
    | true =>
        simp only [hb, ↓reduceIte] at h1
        exact fastChainVerifier.accepts_sound h1
    | false =>
        simp only [hb, Bool.false_eq_true, ↓reduceIte] at h1
        exact gatedDoubleNegVerifier.accepts_sound h1
  complete := fun x hx => by
    cases hb : hasBitAt 0 false x with
    | true =>
        obtain ⟨pf, hpf⟩ := fastChainVerifier.accepts_complete hx
        refine ⟨pf, ?_⟩
        rw [fastSplitDecider.spec (pairProof x pf)]
        simp only [fastSplitAccFn, unpackPairProof_pairProof, hb, ↓reduceIte, hpf]
    | false =>
        obtain ⟨pf, hpf⟩ := gatedDoubleNegVerifier.accepts_complete hx
        refine ⟨pf, ?_⟩
        rw [fastSplitDecider.spec (pairProof x pf)]
        simp only [fastSplitAccFn, unpackPairProof_pairProof, hb, Bool.false_eq_true, ↓reduceIte, hpf]

/-- Exact acceptance characterization of `fastZeroVarVerifier`. -/
@[simp] theorem fastZeroVarVerifier_accepts (x pf : Word) :
    fastZeroVarVerifier.accepts x pf =
      (if hasBitAt 0 false x then fastChainVerifier.accepts x pf
       else gatedDoubleNegVerifier.accepts x pf) := by
  change (BinaryMachine.evaluate fastSplitDecider.prog (pairProof x pf)
    (fastSplitDecider.coeff * ((pairProof x pf).length + 1) ^ fastSplitDecider.deg) ==
      some true) = _
  rw [fastSplitDecider.spec (pairProof x pf)]
  simp only [fastSplitAccFn, unpackPairProof_pairProof]
  cases hasBitAt 0 false x with
  | true =>
      simp only [↓reduceIte]
      cases fastChainVerifier.accepts x pf <;> rfl
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases gatedDoubleNegVerifier.accepts x pf <;> rfl

/-- **Unconditional parameter-free effective `p`-simulation:**
`gatedDoubleNegVerifier` effectively `p`-simulates `fastZeroVarVerifier` via `doubleNegZeroVar`
and the identity proof projection `pairSnd`. -/
theorem gatedDoubleNeg_effPSim0_fastZeroVar :
    EffPSim0 gatedDoubleNegVerifier fastZeroVarVerifier := by
  refine ⟨doubleNegZeroVar, core_doubleNegZeroVar, coSatWord_doubleNegZeroVar,
    pairSnd, core_pairSnd, fun x π hacc => ?_⟩
  rw [pairSnd_pairProof]
  cases x with
  | nil =>
      simp only [fastZeroVarVerifier_accepts, hasBitAt, dropHeadBits, Bool.false_eq_true,
        ↓reduceIte] at hacc
      simpa [doubleNegZeroVar] using hacc
  | cons b body =>
      cases b with
      | true =>
          simp only [fastZeroVarVerifier_accepts, hasBitAt, dropHeadBits,
            Bool.false_eq_true, ↓reduceIte] at hacc
          simpa [doubleNegZeroVar] using hacc
      | false =>
          have h0 : hasBitAt 0 false (false :: body) = true := rfl
          simp only [fastZeroVarVerifier_accepts, h0, ↓reduceIte] at hacc
          simp only [gatedDoubleNegVerifier_accepts, hasDoubleNegTag_doubleNegZeroVar_false,
            ↓reduceIte, stripDoubleNegZeroVar_doubleNegZeroVar_false]
          exact hacc

/-- **Unconditional non-simulation (`¬ optimalSimulates`):**
`gatedDoubleNegVerifier` does NOT polynomially simulate `fastZeroVarVerifier` on raw formulas
(not even non-uniformly on proof size!), witnessed by the infinite conjunction-chain family
`falsumChainWord (unaryOnes (k + 1))`. -/
theorem gatedDoubleNeg_not_optimalSimulates_fastZeroVar :
    ¬ optimalSimulates gatedDoubleNegVerifier fastZeroVarVerifier := by
  rintro ⟨c, d, hsim⟩
  obtain ⟨m, hm2, hdom⟩ := exp_dominates_poly (d + 1) (c * 5 ^ d + 10)
  let u := unaryOnes (m + 1)
  let x := falsumChainWord u
  have hx_len : x.length = 4 * (m + 1) + 3 := by
    simp [x, u, falsumChainWord_length, unaryOnes_length]
  have hx_tag : hasDoubleNegTag x = false := by
    simp [x, u, unaryOnes, List.replicate_succ, hasDoubleNegTag_falsumChainWord_cons]
  have hx_b0 : hasBitAt 0 false x = true := by
    simp [x, falsumChainWord, hasBitAt, dropHeadBits]
  have hQ : fastZeroVarVerifier.accepts x u = true := by
    simp only [fastZeroVarVerifier_accepts, hx_b0, ↓reduceIte, fastChainVerifier_accepts]
    simp [x]
  obtain ⟨π', hπ'_len, hπ'_acc⟩ := hsim x u hQ
  simp only [gatedDoubleNegVerifier_accepts, hx_tag, Bool.false_eq_true, ↓reduceIte] at hπ'_acc
  rcases hp : unpackPairProof π' with _ | ⟨_, pf0⟩
  · simp [hp] at hπ'_acc
  · simp only [hp, Bool.and_eq_true] at hπ'_acc
    have hexp : 2 ^ x.length ≤ (pairProof x π').length :=
      (isExpLongPair_pairProof_iff x π').mp hπ'_acc.1
    rw [pairProof_length] at hexp
    have hpow_le : 2 ^ m ≤ 2 ^ x.length :=
      Nat.pow_le_pow_right (by decide) (by omega)
    have hxu : x.length + u.length + 1 ≤ 5 * (m + 2) := by
      simp only [u, unaryOnes_length]
      omega
    have hπ'_bd : π'.length ≤ (c * 5 ^ d) * (m + 2) ^ d := by
      calc π'.length
          ≤ c * (x.length + u.length + 1) ^ d := hπ'_len
        _ ≤ c * (5 * (m + 2)) ^ d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left hxu d)
        _ = (c * 5 ^ d) * (m + 2) ^ d := mul_mul_pow_eq c 5 _ d
    have hpow_m : (m + 2) ^ d ≤ (m + 2) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
    have hm_le : m + 2 ≤ (m + 2) ^ (d + 1) := by
      calc m + 2 = (m + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (m + 2) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos d)
    have h2x : 2 * x.length + 1 ≤ 10 * (m + 2) ^ (d + 1) := by omega
    have htotal : 2 * x.length + π'.length + 1 ≤ (c * 5 ^ d + 10) * (m + 2) ^ (d + 1) := by
      have h1 := Nat.le_trans hπ'_bd (Nat.mul_le_mul_left (c * 5 ^ d) hpow_m)
      rw [Nat.add_mul]
      omega
    omega

/-- **Unconditional Strict Separation of `≤_p` and `≤_{eff-p}`
(`pSim_strictly_stronger_than_effPSim`):**
standard Cook–Reckhow `p`-simulation implies Pitassi–Santhanam effective `p`-simulation for all
proof systems, and the inclusion is **unconditionally strict** — witnessed by concrete sound and
complete Cook–Reckhow verifiers `P = gatedDoubleNegVerifier` and `Q = fastZeroVarVerifier`
satisfying `EffPSim0 P Q` and `EffPSim P Q` yet neither `optimalSimulates P Q` nor `pSimulates P Q`. -/
theorem pSim_strictly_stronger_than_effPSim :
    (∀ U V : CookReckhowVerifier, OptimalProofSystems.pSimulates U V → EffPSim U V) ∧
    (∃ P Q : CookReckhowVerifier,
      EffPSim0 P Q ∧ EffPSim P Q ∧
      ¬ optimalSimulates P Q ∧ ¬ OptimalProofSystems.pSimulates P Q) :=
  ⟨fun _ _ h => pSim_implies_effPSim h,
   ⟨gatedDoubleNegVerifier, fastZeroVarVerifier,
    gatedDoubleNeg_effPSim0_fastZeroVar,
    effPSim0_implies_effPSim gatedDoubleNeg_effPSim0_fastZeroVar,
    gatedDoubleNeg_not_optimalSimulates_fastZeroVar,
    fun h => gatedDoubleNeg_not_optimalSimulates_fastZeroVar (pSimulates_imp_optimalSimulates h)⟩⟩

end StrictSeparation

/-! ## Section 3: Tseitin-Extension Effective Simulation and Formula-Only Lower-Bound Boundary -/

section TseitinExtensions

private theorem erExtendWordAux_prefix_local {N : Nat} (acc : List Bool) (defs : List (ERExtDef N))
    (i : Nat) (hi : i < acc.length) :
    (erExtendWordAux acc defs).getD i false = acc.getD i false := by
  induction defs generalizing acc with
  | nil => rfl
  | cons d rest ih =>
      have hi' : i < (acc ++ [d.lit1.eval (wordToAssign N acc) &&
          d.lit2.eval (wordToAssign N acc)]).length := by
        rw [List.length_append, List.length_singleton]; omega
      dsimp only [erExtendWordAux]
      rw [ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem erExtendWordAux_ext_eval_local {n k : Nat} (idx : Nat) (acc : List Bool)
    (defs : List (ERExtDef (n + k))) (hAcc : acc.length = n + idx)
    (hVal : erExtDefsValid n k idx defs = true) (hLen : idx + defs.length ≤ k) :
    (erAllExtClauses n k idx defs).eval (wordToAssign (n + k) (erExtendWordAux acc defs)) = true := by
  induction defs generalizing idx acc with
  | nil => rfl
  | cons d rest ih =>
      simp only [erExtDefsValid, Bool.and_eq_true, decide_eq_true_eq] at hVal
      obtain ⟨⟨hl1, hl2⟩, hrest⟩ := hVal
      have hlt : n + idx < n + k := by rw [List.length_cons] at hLen; omega
      set cur := wordToAssign (n + k) acc
      set bit := d.lit1.eval cur && d.lit2.eval cur
      set acc' := acc ++ [bit]
      set full := wordToAssign (n + k) (erExtendWordAux acc' rest)
      have hAcc' : acc'.length = n + (idx + 1) := by
        rw [List.length_append, List.length_singleton, hAcc]; omega
      have hLen' : (idx + 1) + rest.length ≤ k := by rw [List.length_cons] at hLen; omega
      dsimp only [erAllExtClauses, erExtendWordAux]
      simp only [hlt, ↓reduceDIte]
      rw [CNF.eval_eq_true_iff]
      intro c hc
      rcases List.mem_append.mp hc with hhead | htail
      · have hz : full ⟨n + idx, hlt⟩ = (d.lit1.eval full && d.lit2.eval full) := by
          have hpz := erExtendWordAux_prefix_local acc' rest (n + idx) (by rw [hAcc']; omega)
          have hacc_z : acc'.getD (n + idx) false = bit := by
            dsimp only [acc']
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hAcc),
              hAcc, Nat.sub_self]
            rfl
          have hfull_z : full ⟨n + idx, hlt⟩ = bit := by
            dsimp only [full, wordToAssign]
            simp only [← List.getD_eq_getElem?_getD]
            rw [hpz, hacc_z]
          have hagree : ∀ u : Fin (n + k), u.val < n + idx → full u = cur u := fun u hu => by
            dsimp only [full, cur, wordToAssign]
            simp only [← List.getD_eq_getElem?_getD]
            rw [erExtendWordAux_prefix_local acc' rest u.val (by rw [hAcc']; omega)]
            have hu' : u.val < acc.length := by rw [hAcc]; exact hu
            dsimp only [acc']
            rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hu',
              ← List.getD_eq_getElem?_getD]
          have he1 : d.lit1.eval full = d.lit1.eval cur := by
            dsimp only [Lit.eval]; rw [hagree d.lit1.var hl1]
          have he2 : d.lit2.eval full = d.lit2.eval cur := by
            dsimp only [Lit.eval]; rw [hagree d.lit2.var hl2]
          rw [hfull_z, he1, he2]
        exact (CNF.eval_eq_true_iff _ full).mp (tseitinAndClauses_eval_of_iff hz) c hhead
      · exact (CNF.eval_eq_true_iff _ full).mp (ih (idx + 1) acc' hAcc' hrest hLen') c htail

/-- **Equisatisfiability of Tseitin extension (`erExtendedCNF_unsat_iff`):**
for any valid acyclic list of Tseitin extension definitions `defs`, the extended CNF
`erExtendedCNF cnf defs` is unsatisfiable if and only if `cnf` is unsatisfiable. -/
theorem erExtendedCNF_unsat_iff {n k : Nat} (cnf : CNF n) (defs : List (ERExtDef (n + k)))
    (hLen : defs.length = k) (hVal : erExtDefsValid n k 0 defs = true) :
    (erExtendedCNF cnf defs).Unsatisfiable ↔ cnf.Unsatisfiable := by
  constructor
  · intro hExt a
    cases ha : cnf.eval a with
    | false => rfl
    | true =>
        exfalso
        let a' := erExtendAssign a defs
        have hbase : (liftCNF k cnf).eval a' = true := by
          rw [liftCNF_eval]
          have hfn : (fun v => a' (Fin.castAdd k v)) = a := funext (erExtendAssign_base a defs)
          rwa [hfn]
        have hext : (erAllExtClauses n k 0 defs).eval a' = true :=
          erExtendWordAux_ext_eval_local 0 ((List.finRange n).map a) defs
            (by simp) hVal (by rw [Nat.zero_add, hLen])
        have hall : (erExtendedCNF cnf defs).eval a' = true := by
          rw [CNF.eval_eq_true_iff] at hbase hext ⊢
          intro c hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact hbase c h1
          · exact hext c h2
        have hbad := hExt a'
        rw [hall] at hbad
        cases hbad
  · intro hBase a'
    cases ha' : (erExtendedCNF cnf defs).eval a' with
    | false => rfl
    | true =>
        exfalso
        have hlift : (liftCNF k cnf).eval a' = true := by
          rw [CNF.eval_eq_true_iff] at ha' ⊢
          intro c hc
          exact ha' c (List.mem_append_left _ hc)
        rw [liftCNF_eval] at hlift
        have hbad := hBase (fun v => a' (Fin.castAdd k v))
        rw [hlift] at hbad
        cases hbad

/-- Size of a lifted CNF equals the size of the base CNF. -/
theorem cnfSize_liftCNF {n k : Nat} (cnf : CNF n) :
    cnfSize (liftCNF k cnf) = cnfSize cnf := by
  induction cnf with
  | nil => rfl
  | cons c cs ih =>
      show (liftClause k c).length + 1 + cnfSize (liftCNF k cs) = c.length + 1 + cnfSize cs
      rw [liftClause, List.length_map, ih]

private theorem cnfSize_tseitinAndClauses {N : Nat} (z : Fin N) (d : ERExtDef N) :
    cnfSize (tseitinAndClauses z d) = 10 := by
  simp [tseitinAndClauses, cnfSize]

private theorem cnfSize_erAllExtClauses_le {n k : Nat} :
    ∀ (idx : Nat) (defs : List (ERExtDef (n + k))),
      cnfSize (erAllExtClauses n k idx defs) ≤ 10 * defs.length
  | _, [] => by simp [erAllExtClauses, cnfSize]
  | idx, d :: rest => by
      dsimp only [erAllExtClauses]
      split_ifs with h
      · rw [cnfSize_append, cnfSize_tseitinAndClauses]
        have ih := cnfSize_erAllExtClauses_le (idx + 1) rest
        simp only [List.length_cons]
        omega
      · simp [cnfSize]

/-- Linear CNF-size bound for Tseitin extensions:
`cnfSize (erExtendedCNF cnf defs) ≤ cnfSize cnf + 10 * defs.length`. -/
theorem cnfSize_erExtendedCNF_le {n k : Nat} (cnf : CNF n) (defs : List (ERExtDef (n + k))) :
    cnfSize (erExtendedCNF cnf defs) ≤ cnfSize cnf + 10 * defs.length := by
  unfold erExtendedCNF
  rw [cnfSize_append, cnfSize_liftCNF]
  exact Nat.add_le_add_left (cnfSize_erAllExtClauses_le 0 defs) _

/-- **Tseitin-extension effective simulation of `ER` by `DAGRes`
(`dagRes_tseitin_effectively_simulates_er_proof`):**
every Extended Resolution refutation `π : ERProof cnf` yields an equisatisfiable Tseitin-extended
CNF `G = erExtendedCNF cnf π.extDefs` of linear size `≤ cnfSize cnf + 10 * π.size` that admits a
direct `DAGResProof G` of size `≤ π.size`. -/
theorem dagRes_tseitin_effectively_simulates_er_proof {n : Nat} {cnf : CNF n} (π : ERProof cnf) :
    let G := erExtendedCNF cnf π.extDefs
    (G.Unsatisfiable ↔ cnf.Unsatisfiable) ∧
    cnfSize G ≤ cnfSize cnf + 10 * π.size ∧
    ∃ ρ : DAGResProof G, ρ.size ≤ π.size := by
  refine ⟨erExtendedCNF_unsat_iff cnf π.extDefs π.extLen π.extValid, ?_, π.resProof, ?_⟩
  · have h := cnfSize_erExtendedCNF_le cnf π.extDefs
    rw [π.extLen] at h
    dsimp only [ERProof.size]
    omega
  · dsimp only [ERProof.size]
    omega

/-- **Tseitin-extension effective simulation of `EF` by `DAGRes`
(`dagRes_tseitin_effectively_simulates_ef_proof`):**
composing `efToER` (`PNP.ExtendedResEquivEF`) with `dagRes_tseitin_effectively_simulates_er_proof`,
every Extended Frege refutation `π : EFProof cnf` compiles to an equisatisfiable Tseitin-extended
CNF of polynomial size admitting a polynomial-size `DAGResProof`. -/
theorem dagRes_tseitin_effectively_simulates_ef_proof :
    ∃ c d : Nat, ∀ {n : Nat} {cnf : CNF n} (π : EFProof cnf),
      ∃ (k : Nat) (defs : List (ERExtDef (n + k))),
        defs.length = k ∧ erExtDefsValid n k 0 defs = true ∧
        ((erExtendedCNF cnf defs).Unsatisfiable ↔ cnf.Unsatisfiable) ∧
        cnfSize (erExtendedCNF cnf defs) ≤
          cnfSize cnf + 10 * (c * (π.symbolSize + cnfSize cnf + n + 2) ^ d) ∧
        ∃ ρ : DAGResProof (erExtendedCNF cnf defs),
          ρ.size ≤ c * (π.symbolSize + cnfSize cnf + n + 2) ^ d := by
  obtain ⟨c, d, hsim⟩ := er_p_simulates_ef
  refine ⟨c, d, fun {n cnf} π => ?_⟩
  obtain ⟨πER, hπER⟩ := hsim π
  obtain ⟨heq, hcnf, ρ, hρ⟩ := dagRes_tseitin_effectively_simulates_er_proof πER
  refine ⟨πER.extCount, πER.extDefs, πER.extLen, πER.extValid, heq,
    Nat.le_trans hcnf (Nat.add_le_add_left (Nat.mul_le_mul_left 10 hπER) _),
    ρ, Nat.le_trans hρ hπER⟩

/-- **Unconditional `DAGRes` vs. `ER` / `EF` non-`p`-simulation with Tseitin-extension contrast
(`dagRes_tseitin_php_vs_raw_separation`):**
1. On Tseitin-extended `phpCNF n`, `DAGRes` has polynomial-size refutations (via `er_php_poly`);
2. On raw `phpCNF n`, every `DAGResProof (phpCNF n)` requires super-polynomial size, so
   `DAGRes` unconditionally fails to `p`-simulate both `ER` and `EF`. -/
theorem dagRes_tseitin_php_vs_raw_separation :
    (∃ C K : Nat, ∀ n : Nat,
      ∃ (k : Nat) (defs : List (ERExtDef ((n + 1) * n + k))),
        ((erExtendedCNF (phpCNF n) defs).Unsatisfiable ↔ (phpCNF n).Unsatisfiable) ∧
        cnfSize (erExtendedCNF (phpCNF n) defs) ≤
          cnfSize (phpCNF n) + 10 * (C * (n + 2) ^ K) ∧
        ∃ ρ : DAGResProof (erExtendedCNF (phpCNF n) defs), ρ.size ≤ C * (n + 2) ^ K) ∧
    ¬ PSimulates dagResSystem erSystem ∧
    ¬ PSimulates dagResSystem efSymbolSystem := by
  obtain ⟨C, K, hER⟩ := er_php_poly
  refine ⟨⟨C, K, fun n => ?_⟩, not_dagRes_p_simulates_of_php_poly er_php_poly, ?_⟩
  · obtain ⟨π, hπ⟩ := hER n
    obtain ⟨heq, hcnf, ρ, hρ⟩ := dagRes_tseitin_effectively_simulates_er_proof π
    exact ⟨π.extCount, π.extDefs, heq,
      Nat.le_trans hcnf (Nat.add_le_add_left (Nat.mul_le_mul_left 10 hπ) _),
      ρ, Nat.le_trans hρ hπ⟩
  · have hEF_php : ∃ C' K' : Nat, ∀ n : Nat,
        ∃ π : efSymbolSystem.Proof (phpCNF n), efSymbolSystem.size π ≤ C' * (n + 2) ^ K' :=
      php_poly_transfer er_php_poly er_p_equiv_ef.1
    exact not_dagRes_p_simulates_of_php_poly hEF_php

/-! ### Projection of Disjoint Extra-Variable Extensions Back to `DAGResProof cnf` -/

/-- Boolean check whether literal `l` over `n + k` variables is a fresh variable (`n ≤ l.var`)
satisfied by assignment `β : Fin k → Bool`. -/
def freshLitSat {n k : Nat} (β : Fin k → Bool) (l : Lit (n + k)) : Bool :=
  if h : l.var.val < n then false else (β ⟨l.var.val - n, by have := l.var.isLt; omega⟩ == l.sign)

/-- Partial projection of a clause over `n + k` variables under a fixed Boolean assignment `β` to
the `k` fresh variables: returns `none` if some fresh literal is satisfied by `β`, and otherwise
returns `some c'` with all falsified fresh literals removed and base literals cast down to `Fin n`. -/
def projFreshClause {n k : Nat} (β : Fin k → Bool) : Clause (n + k) → Option (Clause n)
  | [] => some []
  | l :: ls =>
      if h : l.var.val < n then
        (projFreshClause β ls).map (fun c' => ⟨⟨l.var.val, h⟩, l.sign⟩ :: c')
      else
        if freshLitSat β l then none
        else projFreshClause β ls

private theorem projFreshClause_liftClause {n k : Nat} (β : Fin k → Bool) (c : Clause n) :
    projFreshClause β (liftClause k c) = some c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      show (if h : (liftLit k l).var.val < n then
        (projFreshClause β (liftClause k ls)).map
          (fun c' => ⟨⟨(liftLit k l).var.val, h⟩, (liftLit k l).sign⟩ :: c')
      else if freshLitSat β (liftLit k l) then none
        else projFreshClause β (liftClause k ls)) = some (l :: ls)
      have hlt : (liftLit k l).var.val < n := l.var.isLt
      simp only [hlt, ↓reduceDIte, ih, Option.map_some, Option.some.injEq, List.cons.injEq,
        and_true]
      cases l with
      | mk v s => rfl

private theorem projFreshClause_none_of_freshLitSat {n k : Nat} (β : Fin k → Bool)
    {c : Clause (n + k)} {l : Lit (n + k)} (hl : l ∈ c) (hsat : freshLitSat β l = true) :
    projFreshClause β c = none := by
  induction c with
  | nil => cases hl
  | cons l0 ls ih =>
      dsimp only [projFreshClause]
      rcases List.mem_cons.mp hl with rfl | hmem
      · have hge : ¬ l.var.val < n := by
          intro hlt; simp [freshLitSat, hlt] at hsat
        simp [hge, hsat]
      · split_ifs with h0 h1
        · rw [ih hmem]; rfl
        · rfl
        · exact ih hmem

private theorem projFreshClause_none_iff {n k : Nat} (β : Fin k → Bool) (c : Clause (n + k)) :
    projFreshClause β c = none ↔ ∃ l ∈ c, freshLitSat β l = true := by
  constructor
  · induction c with
    | nil => intro h; cases h
    | cons l0 ls ih =>
        intro h
        dsimp only [projFreshClause] at h
        split_ifs at h with hlt hsat
        · rcases hrec : projFreshClause β ls with _ | r
          · obtain ⟨l, hl, hs⟩ := ih hrec
            exact ⟨l, List.mem_cons_of_mem _ hl, hs⟩
          · simp [hrec] at h
        · exact ⟨l0, List.mem_cons_self, hsat⟩
        · obtain ⟨l, hl, hs⟩ := ih h
          exact ⟨l, List.mem_cons_of_mem _ hl, hs⟩
  · rintro ⟨l, hl, hs⟩
    exact projFreshClause_none_of_freshLitSat β hl hs

private theorem projFreshClause_some_mem_iff {n k : Nat} (β : Fin k → Bool) {c : Clause (n + k)}
    {c' : Clause n} (hp : projFreshClause β c = some c') (l : Lit n) :
    l ∈ c' ↔ liftLit k l ∈ c := by
  induction c generalizing c' with
  | nil =>
      simp only [projFreshClause, Option.some.injEq] at hp
      subst hp
      simp
  | cons l0 ls ih =>
      dsimp only [projFreshClause] at hp
      by_cases h0 : l0.var.val < n
      · simp only [h0, ↓reduceDIte] at hp
        rcases hrec : projFreshClause β ls with _ | r
        · simp [hrec] at hp
        · simp only [hrec, Option.map_some, Option.some.injEq] at hp
          subst hp
          simp only [List.mem_cons]
          constructor
          · rintro (rfl | hmem)
            · left
              cases l0 with | mk v s => simp [liftLit, Fin.ext_iff]
            · exact Or.inr ((ih hrec).mp hmem)
          · rintro (heq | hmem)
            · left
              cases l with | mk v s =>
              cases l0 with | mk v0 s0 =>
                simp only [liftLit, Lit.mk.injEq, Fin.ext_iff, Fin.val_castAdd] at heq
                rcases heq with ⟨hv, hs⟩
                subst hs
                congr 1; exact Fin.ext hv
            · exact Or.inr ((ih hrec).mpr hmem)
      · simp only [h0, ↓reduceDIte] at hp
        by_cases h1 : freshLitSat β l0 = true
        · simp [h1] at hp
        · simp only [h1, ↓reduceIte] at hp
          have heq := ih hp
          simp only [List.mem_cons]
          constructor
          · intro hmem; exact Or.inr (heq.mp hmem)
          · rintro (hbad | hmem)
            · exfalso
              have : l.var.val = l0.var.val := by
                have := congrArg (fun x : Lit (n + k) => x.var.val) hbad
                simpa [liftLit] using this
              have := l.var.isLt
              omega
            · exact heq.mpr hmem

private theorem projFreshClause_mono {n k : Nat} (β : Fin k → Bool) {c₀ c : Clause (n + k)}
    {c' : Clause n} (hsub : ∀ l ∈ c₀, l ∈ c) (hp : projFreshClause β c = some c') :
    ∃ c₀' : Clause n, projFreshClause β c₀ = some c₀' ∧ ∀ l ∈ c₀', l ∈ c' := by
  rcases h0 : projFreshClause β c₀ with _ | c₀'
  · exfalso
    obtain ⟨l, hl, hsat⟩ := (projFreshClause_none_iff β c₀).mp h0
    have hnone := projFreshClause_none_of_freshLitSat β (hsub l hl) hsat
    rw [hnone] at hp; cases hp
  · refine ⟨c₀', rfl, fun l hl => ?_⟩
    exact (projFreshClause_some_mem_iff β hp l).mpr
      (hsub _ ((projFreshClause_some_mem_iff β h0 l).mp hl))

/-- A list of extra clauses over `n + k` variables is **purely satisfied by `β` on the fresh
variables** if every clause contains at least one fresh literal satisfied by `β`. -/
def ExtraSatByFresh {n k : Nat} (extra : CNF (n + k)) (β : Fin k → Bool) : Prop :=
  ∀ c ∈ extra, ∃ l ∈ c, freshLitSat β l = true

private theorem projFresh_step_emit {n k : Nat} (cnf : CNF n) (extra : CNF (n + k))
    (β : Fin k → Bool) (hExtra : ExtraSatByFresh extra β)
    (origPrev : List (Clause (n + k))) (newPrev : List (Clause n))
    (idxMap : List (Option Nat))
    (_hLen : origPrev.length = idxMap.length)
    (hMap : ∀ (j : Nat) (c : Clause (n + k)), origPrev[j]? = some c →
      match projFreshClause β c with
      | none => idxMap[j]? = some none
      | some c' => ∃ idx : Nat, idxMap[j]? = some (some idx) ∧ newPrev[idx]? = some c')
    (s : DAGResStep (n + k)) (hs : s.isValid (liftCNF k cnf ++ extra) origPrev = true) :
    match projFreshClause β s.clause with
    | none => True
    | some c' => ∃ s' : DAGResStep n, s'.clause = c' ∧ s'.isValid cnf newPrev = true := by
  cases s with
  | axiomClause c =>
      dsimp only [DAGResStep.clause]
      rcases hp : projFreshClause β c with _ | c'
      · trivial
      · simp only [DAGResStep.isValid, decide_eq_true_eq] at hs
        rcases List.mem_append.mp hs with hLift | hEx
        · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hLift
          rw [projFreshClause_liftClause] at hp
          injection hp with heq; subst heq
          exact ⟨.axiomClause c0, rfl, by simp [DAGResStep.isValid, hc0]⟩
        · obtain ⟨l, hl, hsat⟩ := hExtra c hEx
          have hnone := projFreshClause_none_of_freshLitSat β hl hsat
          rw [hnone] at hp; cases hp
  | weaken idx c =>
      dsimp only [DAGResStep.clause]
      rcases hp : projFreshClause β c with _ | c'
      · trivial
      · dsimp only [DAGResStep.isValid] at hs
        rcases hprev : origPrev[idx]? with _ | c0
        · simp [hprev] at hs
        · simp only [hprev, List.all_eq_true, decide_eq_true_eq] at hs
          obtain ⟨c0', hc0', hsub⟩ := projFreshClause_mono β hs hp
          have hm := hMap idx c0 hprev
          rw [hc0'] at hm
          obtain ⟨idx', _, hnew⟩ := hm
          refine ⟨.weaken idx' c', rfl, ?_⟩
          simp only [DAGResStep.isValid, hnew, List.all_eq_true, decide_eq_true_eq]
          exact hsub
  | resolve v iL iR c =>
      dsimp only [DAGResStep.clause]
      rcases hp : projFreshClause β c with _ | c'
      · trivial
      · dsimp only [DAGResStep.isValid] at hs
        rcases hL : origPrev[iL]? with _ | cL
        · simp [hL] at hs
        · rcases hR : origPrev[iR]? with _ | cR
          · simp [hL, hR] at hs
          · simp only [hL, hR, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
              List.all_eq_true] at hs
            obtain ⟨⟨⟨hvL, hvR⟩, hsubL⟩, hsubR⟩ := hs
            by_cases hv : v.val < n
            · have hproj_ok : ∀ d : Clause (n + k),
                  (∀ l ∈ d, freshLitSat β l = true → l ∈ c) →
                  ∃ d' : Clause n, projFreshClause β d = some d' := fun d hd => by
                rcases hpd : projFreshClause β d with _ | d'
                · exfalso
                  obtain ⟨l, hl, hsat⟩ := (projFreshClause_none_iff β d).mp hpd
                  have hnone := projFreshClause_none_of_freshLitSat β (hd l hl hsat) hsat
                  rw [hnone] at hp; cases hp
                · exact ⟨d', rfl⟩
              have hsubL' : ∀ l ∈ cL, freshLitSat β l = true → l ∈ c := fun l hl hsat => by
                rcases hsubL l hl with rfl | hmem
                · simp [freshLitSat, hv] at hsat
                · exact hmem
              have hsubR' : ∀ l ∈ cR, freshLitSat β l = true → l ∈ c := fun l hl hsat => by
                rcases hsubR l hl with rfl | hmem
                · simp [freshLitSat, hv] at hsat
                · exact hmem
              obtain ⟨cL', hcL'⟩ := hproj_ok cL hsubL'
              obtain ⟨cR', hcR'⟩ := hproj_ok cR hsubR'
              have hmL := hMap iL cL hL; rw [hcL'] at hmL
              obtain ⟨idxL, _, hnewL⟩ := hmL
              have hmR := hMap iR cR hR; rw [hcR'] at hmR
              obtain ⟨idxR, _, hnewR⟩ := hmR
              let v' : Fin n := ⟨v.val, hv⟩
              refine ⟨.resolve v' idxL idxR c', rfl, ?_⟩
              simp only [DAGResStep.isValid, hnewL, hnewR, Bool.and_eq_true, Bool.or_eq_true,
                decide_eq_true_eq, List.all_eq_true]
              have hvL' : (⟨v', true⟩ : Lit n) ∈ cL' := by
                rw [projFreshClause_some_mem_iff β hcL']
                simpa [liftLit, v'] using hvL
              have hvR' : (⟨v', false⟩ : Lit n) ∈ cR' := by
                rw [projFreshClause_some_mem_iff β hcR']
                simpa [liftLit, v'] using hvR
              refine ⟨⟨⟨hvL', hvR'⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
              · have hmem := (projFreshClause_some_mem_iff β hcL' l).mp hl
                rcases hsubL _ hmem with heq | hmemc
                · left
                  cases l with | mk u s =>
                    simp only [liftLit, Lit.mk.injEq, Fin.ext_iff, Fin.val_castAdd] at heq
                    rcases heq with ⟨hu, hs⟩
                    subst hs; congr 1; exact Fin.ext hu
                · exact Or.inr ((projFreshClause_some_mem_iff β hp l).mpr hmemc)
              · have hmem := (projFreshClause_some_mem_iff β hcR' l).mp hl
                rcases hsubR _ hmem with heq | hmemc
                · left
                  cases l with | mk u s =>
                    simp only [liftLit, Lit.mk.injEq, Fin.ext_iff, Fin.val_castAdd] at heq
                    rcases heq with ⟨hu, hs⟩
                    subst hs; congr 1; exact Fin.ext hu
                · exact Or.inr ((projFreshClause_some_mem_iff β hp l).mpr hmemc)
            · cases hβ : β ⟨v.val - n, by have := v.isLt; omega⟩ with
              | false =>
                  have hprojL : ∃ cL' : Clause n, projFreshClause β cL = some cL' ∧
                      ∀ l ∈ cL', l ∈ c' := by
                    rcases hcL' : projFreshClause β cL with _ | cL'
                    · exfalso
                      obtain ⟨l, hl, hsat⟩ := (projFreshClause_none_iff β cL).mp hcL'
                      rcases hsubL l hl with rfl | hmem
                      · simp [freshLitSat, hv, hβ] at hsat
                      · have hnone := projFreshClause_none_of_freshLitSat β hmem hsat
                        rw [hnone] at hp; cases hp
                    · refine ⟨cL', rfl, fun l hl => ?_⟩
                      have hmem := (projFreshClause_some_mem_iff β hcL' l).mp hl
                      rcases hsubL _ hmem with heq | hmemc
                      · exfalso
                        have hval : l.var.val = v.val := by
                          have := congrArg (fun x : Lit (n + k) => x.var.val) heq
                          simpa [liftLit] using this
                        have := l.var.isLt; omega
                      · exact (projFreshClause_some_mem_iff β hp l).mpr hmemc
                  obtain ⟨cL', hcL', hsub'⟩ := hprojL
                  have hmL := hMap iL cL hL; rw [hcL'] at hmL
                  obtain ⟨idxL, _, hnewL⟩ := hmL
                  refine ⟨.weaken idxL c', rfl, ?_⟩
                  simp only [DAGResStep.isValid, hnewL, List.all_eq_true, decide_eq_true_eq]
                  exact hsub'
              | true =>
                  have hprojR : ∃ cR' : Clause n, projFreshClause β cR = some cR' ∧
                      ∀ l ∈ cR', l ∈ c' := by
                    rcases hcR' : projFreshClause β cR with _ | cR'
                    · exfalso
                      obtain ⟨l, hl, hsat⟩ := (projFreshClause_none_iff β cR).mp hcR'
                      rcases hsubR l hl with rfl | hmem
                      · simp [freshLitSat, hv, hβ] at hsat
                      · have hnone := projFreshClause_none_of_freshLitSat β hmem hsat
                        rw [hnone] at hp; cases hp
                    · refine ⟨cR', rfl, fun l hl => ?_⟩
                      have hmem := (projFreshClause_some_mem_iff β hcR' l).mp hl
                      rcases hsubR _ hmem with heq | hmemc
                      · exfalso
                        have hval : l.var.val = v.val := by
                          have := congrArg (fun x : Lit (n + k) => x.var.val) heq
                          simpa [liftLit] using this
                        have := l.var.isLt; omega
                      · exact (projFreshClause_some_mem_iff β hp l).mpr hmemc
                  obtain ⟨cR', hcR', hsub'⟩ := hprojR
                  have hmR := hMap iR cR hR; rw [hcR'] at hmR
                  obtain ⟨idxR, _, hnewR⟩ := hmR
                  refine ⟨.weaken idxR c', rfl, ?_⟩
                  simp only [DAGResStep.isValid, hnewR, List.all_eq_true, decide_eq_true_eq]
                  exact hsub'

private theorem projFresh_steps_aux {n k : Nat} (cnf : CNF n) (extra : CNF (n + k))
    (β : Fin k → Bool) (hExtra : ExtraSatByFresh extra β) :
    ∀ (steps : List (DAGResStep (n + k))) (origPrev : List (Clause (n + k)))
      (newPrev : List (Clause n)) (idxMap : List (Option Nat)),
      origPrev.length = idxMap.length →
      (∀ (j : Nat) (c : Clause (n + k)), origPrev[j]? = some c →
        match projFreshClause β c with
        | none => idxMap[j]? = some none
        | some c' => ∃ idx : Nat, idxMap[j]? = some (some idx) ∧ newPrev[idx]? = some c') →
      dagStepsValid (liftCNF k cnf ++ extra) origPrev steps = true →
      ∃ out : List (DAGResStep n),
        dagStepsValid cnf newPrev out = true ∧
        out.length ≤ steps.length ∧
        (∀ hne : steps ≠ [], (steps.getLast hne).clause = [] →
          ∃ hne' : out ≠ [], (out.getLast hne').clause = [])
  | [], _, _, _, _, _, _ => ⟨[], rfl, Nat.le_refl 0, fun hne _ => absurd rfl hne⟩
  | s :: ss, origPrev, newPrev, idxMap, hLen, hMap, hVal => by
      simp only [dagStepsValid, Bool.and_eq_true] at hVal
      obtain ⟨hs, hss⟩ := hVal
      have hemit := projFresh_step_emit cnf extra β hExtra origPrev newPrev idxMap hLen hMap s hs
      rcases hp : projFreshClause β s.clause with _ | c'
      · let origNext := origPrev ++ [s.clause]
        let idxNext := idxMap ++ [none]
        have hMap' : ∀ (j : Nat) (c : Clause (n + k)), origNext[j]? = some c →
            match projFreshClause β c with
            | none => idxNext[j]? = some none
            | some c0 => ∃ idx : Nat, idxNext[j]? = some (some idx) ∧
                newPrev[idx]? = some c0 := by
          intro j c hj
          dsimp only [origNext, idxNext] at hj ⊢
          by_cases hlt : j < origPrev.length
          · rw [List.getElem?_append_left hlt] at hj
            rw [List.getElem?_append_left (by omega : j < idxMap.length)]
            exact hMap j c hj
          · have hge : origPrev.length ≤ j := Nat.le_of_not_lt hlt
            rw [List.getElem?_append_right hge] at hj
            cases hj' : j - origPrev.length with
            | zero =>
                rw [hj'] at hj
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
                subst hj
                rw [hp, List.getElem?_append_right (by omega : idxMap.length ≤ j)]
                have : j - idxMap.length = 0 := by omega
                simp [this]
            | succ m =>
                rw [hj'] at hj; simp at hj
        obtain ⟨out, houtV, houtL, houtLast⟩ :=
          projFresh_steps_aux cnf extra β hExtra ss origNext newPrev
            idxNext (by simp [origNext, idxNext, hLen]) hMap' hss
        refine ⟨out, houtV, Nat.le_trans houtL (Nat.le_succ _), fun hne hlast => ?_⟩
        cases ss with
        | nil =>
            simp only [List.getLast_singleton] at hlast
            rw [hlast] at hp
            simp [projFreshClause] at hp
        | cons s2 ss2 =>
            exact houtLast (List.cons_ne_nil _ _) (by simpa using hlast)
      · rw [hp] at hemit
        obtain ⟨s', hs'_cl, hs'_val⟩ := hemit
        let origNext := origPrev ++ [s.clause]
        let newNext := newPrev ++ [s'.clause]
        let idxNext := idxMap ++ [some newPrev.length]
        have hMap' : ∀ (j : Nat) (c : Clause (n + k)), origNext[j]? = some c →
            match projFreshClause β c with
            | none => idxNext[j]? = some none
            | some c0 => ∃ idx : Nat, idxNext[j]? = some (some idx) ∧
                newNext[idx]? = some c0 := by
          intro j c hj
          dsimp only [origNext, newNext, idxNext] at hj ⊢
          by_cases hlt : j < origPrev.length
          · rw [List.getElem?_append_left hlt] at hj
            rw [List.getElem?_append_left (by omega : j < idxMap.length)]
            have hm := hMap j c hj
            cases hpc : projFreshClause β c with
            | none => simpa [hpc] using hm
            | some c0 =>
                rw [hpc] at hm
                obtain ⟨idx, hidx, hnp⟩ := hm
                have hidx_lt : idx < newPrev.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hnp
                  cases hnp
                exact ⟨idx, hidx, by rw [List.getElem?_append_left hidx_lt]; exact hnp⟩
          · have hge : origPrev.length ≤ j := Nat.le_of_not_lt hlt
            rw [List.getElem?_append_right hge] at hj
            cases hj' : j - origPrev.length with
            | zero =>
                rw [hj'] at hj
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
                subst hj
                rw [hp]
                refine ⟨newPrev.length, ?_, ?_⟩
                · rw [List.getElem?_append_right (by omega : idxMap.length ≤ j)]
                  have : j - idxMap.length = 0 := by omega
                  simp [this]
                · rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, hs'_cl]
                  rfl
            | succ m =>
                rw [hj'] at hj; simp at hj
        obtain ⟨out, houtV, houtL, houtLast⟩ :=
          projFresh_steps_aux cnf extra β hExtra ss origNext
            newNext idxNext (by simp [origNext, idxNext, hLen]) hMap' hss
        refine ⟨s' :: out, ?_, ?_, fun hne hlast => ?_⟩
        · simp only [dagStepsValid, hs'_val, show newPrev ++ [s'.clause] = newNext from rfl,
            houtV, Bool.and_self]
        · simp only [List.length_cons]; omega
        · cases ss with
          | nil =>
              simp only [List.getLast_singleton] at hlast
              rw [hlast] at hp
              simp only [projFreshClause, Option.some.injEq] at hp
              subst hp
              cases hout_eq : out with
              | nil => exact ⟨List.cons_ne_nil _ _, by simpa using hs'_cl⟩
              | cons _ _ =>
                  exfalso
                  rw [hout_eq] at houtL
                  simp only [List.length_cons, List.length_nil] at houtL
                  omega
          | cons s2 ss2 =>
              obtain ⟨hne', hlast'⟩ := houtLast (List.cons_ne_nil _ _) (by simpa using hlast)
              refine ⟨List.cons_ne_nil _ _, ?_⟩
              rw [List.getLast_cons hne']
              exact hlast'

/-- **Projection of disjoint satisfiable extra-variable padding in `DAGRes`
(`dagRes_project_liftCNF_with_sat_padding`):**
every `DAGResProof` of `liftCNF k cnf ++ extra`, where `extra` is satisfied purely by an
assignment `β` to the `k` fresh variables (including pure variable lifting `extra = []`),
projects constructively to a `DAGResProof cnf` of size `≤ π.size`. -/
theorem dagRes_project_liftCNF_with_sat_padding {n k : Nat} {cnf : CNF n} {extra : CNF (n + k)}
    {β : Fin k → Bool} (hExtra : ExtraSatByFresh extra β)
    (π : DAGResProof (liftCNF k cnf ++ extra)) :
    ∃ π' : DAGResProof cnf, π'.size ≤ π.size := by
  obtain ⟨out, houtV, houtL, houtLast⟩ :=
    projFresh_steps_aux cnf extra β hExtra π.steps [] [] [] rfl
      (fun j c hj => by simp at hj) π.valid
  obtain ⟨hne', hlast'⟩ := houtLast π.nonempty π.last_nil
  exact ⟨⟨out, houtV, hne', hlast'⟩, houtL⟩

/-- **Formula-only disjoint padding preserves `DAGRes` `PHP` lower bounds
(`dagRes_formula_only_padding_preserves_php_lb`):**
unlike proof-coupled Tseitin extensions (`erExtendedCNF`) or Pitassi–Santhanam `f(F, 1^m)`
reflection-based transformations, any formula-only variable lifting or disjoint satisfiable
fresh-variable padding `liftCNF k (phpCNF n) ++ extra` preserves the full super-polynomial
`DAGRes` proof-size lower bound on `phpCNF n`. -/
theorem dagRes_formula_only_padding_preserves_php_lb (K C : Nat) :
    ∃ n : Nat, 2 ≤ n ∧ ∀ (k : Nat) (extra : CNF ((n + 1) * n + k)) (β : Fin k → Bool),
      ExtraSatByFresh extra β →
      ∀ π : DAGResProof (liftCNF k (phpCNF n) ++ extra), C * (n + 2) ^ K < π.size := by
  obtain ⟨n, hn2, hlb⟩ := PNP.TreeCPCommunicationCore.dagRes_php_superpoly_lower_bound K C
  refine ⟨n, hn2, fun k extra β hExtra π => ?_⟩
  obtain ⟨π', hπ'⟩ := dagRes_project_liftCNF_with_sat_padding hExtra π
  exact Nat.lt_of_lt_of_le (hlb π') hπ'

end TseitinExtensions

/-! ## Section 4: Exact Reflection Principle Characterization (`effPSim_of_poly_reflection`) -/

section ReflectionCharacterization

/-- **Polynomial-time reflection provability (`PolyPProvesRef U R`):**
a polynomial-time generator `pGen : Word → Word` produces, from `(1^n, 1^m)` (coded as
`pairProof (unaryOnes n) (unaryOnes m)`), a valid `U`-proof of the reflection formula `R.ref n m`. -/
def PolyPProvesRef (U : CookReckhowVerifier) {V : CookReckhowVerifier}
    (R : RefData (ofVerifier V)) : Prop :=
  ∃ pGen : Word → Word, CorePolyTimeFn pGen ∧
    ∀ n m : Nat, U.accepts (R.ref n m) (pGen (pairProof (unaryOnes n) (unaryOnes m))) = true

/-- Polynomial-time reflection provability implies polynomial-size reflection provability
`PolyProvesRef (ofVerifier U) R`. -/
theorem polyPProvesRef_implies_polyProvesRef {U V : CookReckhowVerifier}
    {R : RefData (ofVerifier V)} (h : PolyPProvesRef U R) :
    PolyProvesRef (ofVerifier U) R := by
  obtain ⟨pGen, hpGen, hacc⟩ := h
  obtain ⟨c, k, hlen⟩ := corePolyTimeFn_length_bound hpGen
  refine ⟨c * 2 ^ k, k, fun n m => ⟨pGen (pairProof (unaryOnes n) (unaryOnes m)), ?_, hacc n m⟩⟩
  have h1 := hlen (pairProof (unaryOnes n) (unaryOnes m))
  have h2 : (pairProof (unaryOnes n) (unaryOnes m)).length + 1 ≤ 2 * (n + m + 1) := by
    simpa [unaryOnes_length] using pairProof_length_add_one_le (unaryOnes n) (unaryOnes m)
  calc (pGen (pairProof (unaryOnes n) (unaryOnes m))).length
      ≤ c * ((pairProof (unaryOnes n) (unaryOnes m)).length + 1) ^ k := h1
    _ ≤ c * (2 * (n + m + 1)) ^ k := Nat.mul_le_mul_left c (Nat.pow_le_pow_left h2 k)
    _ = (c * 2 ^ k) * (n + m + 1) ^ k := mul_mul_pow_eq c 2 _ k

/-- **Effective reflection instantiation (size-bounded, `EffInstantiates U V R f`):**
for a polynomial-time truth-preserving formula transform `f : (x, u) ↦ f (pairProof x u)`,
any `U`-proof of length `≤ a` of `R.ref u.length x.length` together with a `V`-proof `π` of `x`
of length `≤ u.length` yields a `U`-proof of `f (pairProof x u)` of length
`≤ a + c * (|x| + |u| + 1) ^ k`. -/
def EffInstantiates (U V : CookReckhowVerifier) (R : RefData (ofVerifier V))
    (f : Word → Word) : Prop :=
  CorePolyTimeFn f ∧
    (∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u))) ∧
    ∃ c k : Nat, ∀ (x u : Word) (a : Nat),
      (∃ π : Word, π.length ≤ u.length ∧ V.accepts x π = true) →
      (ofVerifier U).Proves (R.ref u.length x.length) a →
      (ofVerifier U).Proves (f (pairProof x u)) (a + c * (x.length + u.length + 1) ^ k)

/-- **Effective polynomial-time reflection instantiation (`EffPInstantiates U V R f`):**
constructive `p`-time counterpart of `EffInstantiates`, providing a `CorePolyTimeFn` instantiator
`inst` that combines a `U`-proof `ρ` of `R.ref u.length x.length` with a `V`-proof `π` of `x`
(`|π| ≤ |u|`) into a `U`-proof of `f (pairProof x u)`. -/
def EffPInstantiates (U V : CookReckhowVerifier) (R : RefData (ofVerifier V))
    (f : Word → Word) : Prop :=
  CorePolyTimeFn f ∧
    (∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u))) ∧
    ∃ inst : Word → Word, CorePolyTimeFn inst ∧
      ∀ (x π u ρ : Word), π.length ≤ u.length → V.accepts x π = true →
        U.accepts (R.ref u.length x.length) ρ = true →
        U.accepts (f (pairProof x u)) (inst (pairProof (pairProof (pairProof x u) π) ρ)) = true

/-- **Reflection Principle Characterization — Size-Bounded Form (`effSim_of_poly_reflection`):**
if `U` proves the reflection principle `Ref_V` in polynomial size (`PolyProvesRef (ofVerifier U) R`)
and effectively instantiates `R` onto `f`, then `U` effectively simulates `V` via `f`
(`EffSimVia U V f` and `EffSim U V`). -/
theorem effSim_of_poly_reflection {U V : CookReckhowVerifier} {R : RefData (ofVerifier V)}
    {f : Word → Word} (hRef : PolyProvesRef (ofVerifier U) R)
    (hInst : EffInstantiates U V R f) : EffSimVia U V f ∧ EffSim U V := by
  obtain ⟨cR, kR, hR⟩ := hRef
  obtain ⟨hf, hcorr, cI, kI, hI⟩ := hInst
  have hVia : EffSimVia U V f := by
    refine ⟨hf, hcorr, cR + cI, kR + kI, fun x u hex => ?_⟩
    have h1 := hI x u (cR * (u.length + x.length + 1) ^ kR) hex (hR u.length x.length)
    have hX : 1 ≤ x.length + u.length + 1 := Nat.succ_pos _
    have hcomm : u.length + x.length + 1 = x.length + u.length + 1 := by omega
    rw [hcomm] at h1
    have hbd := two_pow_terms_le (X := x.length + u.length + 1) (c₁ := cR) (k₁ := kR)
      (c₂ := cI) (k₂ := kI) hX
    exact (ofVerifier U).mono hbd h1
  exact ⟨hVia, ⟨f, hVia⟩⟩

/-- **Exact Reflection Principle Characterization — `p`-Time Form (`effPSim_of_poly_reflection`):**
if `U` constructs polynomial-size proofs of `Ref_V` in polynomial time (`PolyPProvesRef U R`)
and effectively instantiates `R` onto `f` in polynomial time (`EffPInstantiates U V R f`), then
`U` effectively `p`-simulates `V` via `f` (`EffPSimVia U V f` and `EffPSim U V`). -/
theorem effPSim_of_poly_reflection {U V : CookReckhowVerifier} {R : RefData (ofVerifier V)}
    {f : Word → Word} (hRef : PolyPProvesRef U R) (hInst : EffPInstantiates U V R f) :
    EffPSimVia U V f ∧ EffPSim U V := by
  obtain ⟨pGen, hpGen, hR⟩ := hRef
  obtain ⟨hf, hcorr, inst, hinst, hI⟩ := hInst
  let fX : Word → Word := fun w => pairFst (pairFst w)
  let fU : Word → Word := fun w => pairSnd (pairFst w)
  have hX : CorePolyTimeFn fX := core_comp core_pairFst core_pairFst
  have hU : CorePolyTimeFn fU := core_comp core_pairSnd core_pairFst
  have hRho : CorePolyTimeFn (fun w => pGen (pairProof (unaryOnes (fU w).length)
      (unaryOnes (fX w).length))) :=
    core_comp hpGen (core_pairProof_of (core_unaryOnes_of hU) (core_unaryOnes_of hX))
  let g : Word → Word := fun w =>
    inst (pairProof w (pGen (pairProof (unaryOnes (fU w).length) (unaryOnes (fX w).length))))
  have hg : CorePolyTimeFn g := core_comp hinst (core_pairProof_of core_id hRho)
  have hVia : EffPSimVia U V f := by
    refine ⟨hf, hcorr, g, hg, fun x π u hπ hacc => ?_⟩
    have hρ := hR u.length x.length
    have hres := hI x π u _ hπ hacc hρ
    simpa [g, fX, fU] using hres
  exact ⟨hVia, ⟨f, hVia⟩⟩

/-- Standard Krajíček–Pudlák instantiation (`Instantiates (ofVerifier U) R` from
`ProofComplexityDiagonalizationAtlas.consistency_reflection_atlas`) is a special case of
`EffInstantiates` with `f = pairFst`, yielding both `optimalSimulates U V` and `EffSim U V`. -/
theorem effSim_of_standard_reflection {U V : CookReckhowVerifier} {R : RefData (ofVerifier V)}
    (hRef : PolyProvesRef (ofVerifier U) R) (hInst : Instantiates (ofVerifier U) R) :
    optimalSimulates U V ∧ EffSim U V := by
  have hOpt : optimalSimulates U V := optimalSimulates_of_polyProvesRef hRef hInst
  exact ⟨hOpt, optimalSimulates_implies_effSim hOpt⟩

/-- **Upward transfer of reflection along effective simulation (`polyProvesRef_wrap_of_effSim`):**
if `U` effectively simulates `V` via `f` and `V` proves `Ref_W` polynomially, then the wrapped
verifier `wrapEffVerifier U f` proves `Ref_W` polynomially, and `U` polynomially proves the
`f`-transformed reflection family `n, m ↦ f (pairProof (R.ref n m) (unaryOnes (cV * (n + m + 1) ^ kV)))`. -/
theorem polyProvesRef_wrap_of_effSim {U V W : CookReckhowVerifier} {R : RefData (ofVerifier W)}
    {f : Word → Word} (hf : CorePolyTimeFn f)
    (hcorr : ∀ x u : Word, coSatWord x = coSatWord (f (pairProof x u)))
    (hSim : EffSimVia U V f) (hRef : PolyProvesRef (ofVerifier V) R) :
    PolyProvesRef (ofVerifier (wrapEffVerifier U f hf hcorr)) R ∧
    ∃ cV kV cU kU : Nat, ∀ n m : Nat,
      (ofVerifier U).Proves
        (f (pairProof (R.ref n m) (unaryOnes (cV * (n + m + 1) ^ kV))))
        (cU * (n + m + 1) ^ kU) := by
  have hWrapSim : Simulates (ofVerifier (wrapEffVerifier U f hf hcorr)) (ofVerifier V) :=
    (simulates_ofVerifier_iff _ _).mpr (effSimVia_implies_wrap_optimalSimulates hf hcorr hSim)
  have hWrapRef : PolyProvesRef (ofVerifier (wrapEffVerifier U f hf hcorr)) R :=
    PolyProvesRef.of_simulates hWrapSim hRef
  obtain ⟨cV, kV, hRV⟩ := hRef
  obtain ⟨_, _, cU, kU, hU⟩ := hSim
  let C := R.sizeC + cV + 1
  let K := R.sizeK + kV
  refine ⟨hWrapRef, cV, kV, cU * C ^ kU, K * kU, fun n m => ?_⟩
  obtain ⟨π, hπ_len, hπ_acc⟩ := hRV n m
  let u := unaryOnes (cV * (n + m + 1) ^ kV)
  obtain ⟨π', hπ'_len, hπ'_acc⟩ := hU (R.ref n m) u
    ⟨π, by simpa [u, unaryOnes_length] using hπ_len, hπ_acc⟩
  refine ⟨π', ?_, hπ'_acc⟩
  have hX : 1 ≤ n + m + 1 := Nat.succ_pos _
  have hsz : (R.ref n m).length ≤ R.sizeC * (n + m + 1) ^ R.sizeK := R.ref_size_le n m
  have hu : u.length ≤ cV * (n + m + 1) ^ kV := by simp [u, unaryOnes_length]
  have hsum : (R.ref n m).length + u.length + 1 ≤ C * (n + m + 1) ^ K :=
    sum_poly_add_one_le hX hsz hu
  have hpow := Nat.pow_le_pow_left hsum kU
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc π'.length
      ≤ cU * ((R.ref n m).length + u.length + 1) ^ kU := hπ'_len
    _ ≤ cU * (C ^ kU * (n + m + 1) ^ (K * kU)) := Nat.mul_le_mul_left cU hpow
    _ = (cU * C ^ kU) * (n + m + 1) ^ (K * kU) := (Nat.mul_assoc _ _ _).symm

end ReflectionCharacterization

end PNP.PitassiSanthanamSeparations
