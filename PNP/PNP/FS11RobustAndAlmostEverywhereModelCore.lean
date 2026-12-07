/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PolyTimeTransducerBridge
import PNP.SecondOrderPHDefinability
import PNP.UniformOMCollapseCore
import PNP.CodedClockedFamily
import PNP.UniformSATRefuter
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fortnow–Santhanam (2011 / 2017) Core: Concrete Clocked Machines and Robust Simulation Framework

This module establishes the concrete clocked machine models and the exact infinitely-often
(`i.o.`), robust (`ro-`), and almost-everywhere (`a.e.` / significant) simulation framework for
Lance Fortnow and Rahul Santhanam, *"Robust simulations and significant separations"*,
*Information and Computation* **256**:149–159, 2017 (`doi:10.1016/j.ic.2017.07.002`; preliminary
version in *38th ICALP '11*, LNCS 6755, pp. 569–580, 2011, `doi:10.1007/978-3-642-22006-7_48`):

1. **Concrete Polynomial-Time, Nondeterministic, PH, Advice & Circuit Classes (`Section 1`):**
   - `WordProg` wraps 1-closed programs in the pure functional `WordExpr` fragment
     (`IsCoreWordExpr`) with explicit bit-charged step budgets (`evalWordProg`), provably
     equivalent to clocked `BinaryMachine` transducers (`polyWordFn_iff_bmPolyTimeFn`),
     `SATCertificate.InP` (`inP_iff_satInP`), `UniversalMachineNKt.InBM_NP` (`inNP_iff_inBM_NP`),
     and `SecondOrderPHHierarchy.InBM_PH` (`InSigmaP`, `InPiP`, `InPH`).
   - `InPAdvice`, `InSIZE`, and `InPPoly` ground advice and non-uniform circuit classes directly on
     `WordProg` and pure `OracleCircuit.Circuit` bit-lengths (`ConstructiveKarpLipton.InPPoly`).
2. **Concrete Step-Counted Universal Clocked Machine (`Section 2`):**
   - `ClockedProg` is a countable inductive machine syntax with an explicit bijective Gödel coding
     (`encodeCProg` / `decodeCProg`) and strictly fuel-monotone operational semantics (`evalCProg`),
     embedding every `WordExpr` directly and supporting step-charged deterministic, nondeterministic
     witness-tree, and `CodedClockedFamily` universal simulation with zero uncharged computation.
   - Defines `InDTIME`, `InNTIME`, `InDTIMEPoly`, `InNTIMEPoly`, and `InE = DTIME(2^{O(n)})`, and
     proves `InDTIME ⊆ InNTIME`, `InP ⊆ ⋃_k DTIME(O(n^k))`, and `InP ⊆ InE`.
3. **Exact `i.o.`, `ro-`, and `a.e.` Simulation Framework and Lattice Laws (`Section 3`):**
   - Defines `SimulatesOnLen`, `SimulatesOnWindow`, `IsLogDenseLenSet`, `InIOClass`,
     `InRobustClass`, `InRobustPPoly`, and `SignificantSep` (`a.e.`-hardness).
   - Proves the exact inclusion lattice `𝒞 ⊆ ro-𝒞 ⊆ i.o.-𝒞`, polynomial-bound equivalence
     `inRobustClass_iff_polyWindow`, slice-wise `ro-(P/poly)` equivalence
     `inRobustClass_inPPoly_iff_inRobustPPoly`, complement closure, exact `a.e.` duality
     `not_subset_io_iff_exists_significantSep`, and downward closure of `ro-𝒞` under
     polynomially honest and padding many-one reductions (`inRobustClass_closed_polyHonestRed`).
-/

set_option autoImplicit false

namespace PNP.FS11RobustAndAlmostEverywhereModelCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word InP InNP
open PNP.HeytingRefutationLattice
  (pairWord unpairWord fstWord sndWord isPairWord pairWord_length fstWord_pairWord
    sndWord_pairWord isPairWord_pairWord fstWord_length_le sndWord_length_le unpairWord_pairWord
    WordExpr evalExpr evalExpr_mono evalExpr_length_le IsClosed encodeExpr decodeExpr
    decodeExpr_encodeExpr)
open PNP.HeytingFPBinaryBridge
  (IsCoreWordExpr CorePolyTimeFn BMPolyTimeFn corePolyTimeFn_iff_bmPolyTimeFn
    core_id core_const core_comp core_pair core_fst core_snd core_fst_of core_snd_of
    core_ite core_iteBool core_eq core_consBit_of core_tailW_of core_isNil_of
    core_append core_polyBudget core_loopBits_bounded core_unaryLenMul)
open PNP.SecondOrderBoundedArith (core_rev)
open PNP.PolyTimeTransducerBridge
  (inBM_P_iff_corePolyTimeFn_singleton inBM_P_iff_satInP inBM_P_implies_inBM_NP
    inBM_P_complement inBM_P_comp_corePolyTimeFn inBM_NP_cookLevin_reduction
    pairWord_eq_pairProof)
open PNP.SecondOrderPHHierarchy
  (InBM_Alt InBM_SigmaP InBM_PiP InBM_PH altQuantSat altQuantSatBool altQuantSatBool_iff
    inBM_P_not inBM_P_and inBM_P_or inBM_P_iff_corePolyTimeFn
    core_toUnary core_headBool core_notBool core_andBool core_orBool
    core_drop core_take core_lenLe core_lenEq core_polyPlusTwoUnary core_boundedAny
    inBM_SigmaP_zero_iff_inBM_P inBM_PiP_zero_iff_inBM_P
    inBM_SigmaP_compl_iff_inBM_PiP inBM_PiP_compl_iff_inBM_SigmaP
    inBM_PiP_to_PH inBM_SigmaP_mono inBM_PiP_mono inBM_P_to_alt)
open PNP.ConstructiveKarpLipton
  (HasCircuitOfBitSize ComputesSlice evalPure inP_implies_inPPoly)

/-! ## Section 1: Concrete Clocked `WordProg` Model and Polynomial/Circuit Classes -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Binary decision language `Word → Bool`. -/
abbrev Lang := Word → Bool

/-- Pointwise complement of a binary decision language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Double complement cancels pointwise. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- Constant-`false` (empty) language. -/
def alwaysFalseLang : Lang := fun _ => false

/-- Concrete syntactic clocked word program: a 1-closed `WordExpr` in the pure functional
fragment (`IsCoreWordExpr`), compiling bijectively to clocked `BinaryMachine` transducers. -/
structure WordProg where
  -- Underlying pure functional `WordExpr` syntax tree.
  expr : WordExpr
  -- Single-input closedness certificate (`IsClosed 1`).
  closed : IsClosed 1 expr = true
  -- Membership in the pure functional `IsCoreWordExpr` fragment.
  core : IsCoreWordExpr expr = true
  deriving DecidableEq

/-- Execute a `WordProg` on input `x` with explicit bit-charged step budget `fuel`. -/
def evalWordProg (p : WordProg) (fuel : Nat) (x : Word) : Option Word :=
  (evalExpr fuel [x] p.expr).map Prod.fst

/-- Monotonicity of `evalWordProg` in the step budget. -/
theorem evalWordProg_mono {p : WordProg} {f₁ f₂ : Nat} {x out : Word}
    (hle : f₁ ≤ f₂) (h : evalWordProg p f₁ x = some out) :
    evalWordProg p f₂ x = some out := by
  unfold evalWordProg at h ⊢
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v, r⟩, hev, rfl⟩
  simp [evalExpr_mono hle hev]

/-- Output length of any halting `evalWordProg` execution is bounded by `fuel + x.length`. -/
theorem evalWordProg_length_le {p : WordProg} {fuel : Nat} {x out : Word}
    (h : evalWordProg p fuel x = some out) :
    out.length ≤ fuel + x.length := by
  unfold evalWordProg at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v, r⟩, hev, rfl⟩
  have hle := evalExpr_length_le hev
  dsimp only
  omega

/-- A function `f : Word → Word` is polynomial-time computable (`PolyWordFn f`) iff some
`WordProg` computes `f x` within an explicit polynomial bit-charged step bound
`c * (x.length + 1) ^ k`. -/
def PolyWordFn (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (c k : Nat),
    ∀ x : Word, evalWordProg p (c * (x.length + 1) ^ k) x = some (f x)

/-- Exact equivalence between `PolyWordFn` and `CorePolyTimeFn`. -/
theorem polyWordFn_iff_corePolyTimeFn (f : Word → Word) :
    PolyWordFn f ↔ CorePolyTimeFn f := by
  constructor
  · rintro ⟨p, c, k, h⟩
    refine ⟨⟨⟨p.expr, p.closed, c, k, fun x => ?_⟩, p.core⟩⟩
    have hx := h x
    unfold evalWordProg at hx
    rcases Option.map_eq_some_iff.mp hx with ⟨⟨v, r⟩, hev, hEq⟩
    exact ⟨r, hEq ▸ hev⟩
  · rintro ⟨w⟩
    refine ⟨⟨w.prog, w.closed, w.core⟩, w.coeff, w.deg, fun x => ?_⟩
    obtain ⟨r, hev⟩ := w.spec x
    simp [evalWordProg, hev]

/-- Exact equivalence between `PolyWordFn` and physical clocked `BinaryMachine` transducers. -/
theorem polyWordFn_iff_bmPolyTimeFn (f : Word → Word) :
    PolyWordFn f ↔ BMPolyTimeFn f :=
  (polyWordFn_iff_corePolyTimeFn f).trans (corePolyTimeFn_iff_bmPolyTimeFn f)

/-- Identity function lies in `PolyWordFn`. -/
theorem polyWordFn_id : PolyWordFn (fun x => x) :=
  (polyWordFn_iff_corePolyTimeFn _).mpr core_id

/-- Constant word functions lie in `PolyWordFn`. -/
theorem polyWordFn_const (w : Word) : PolyWordFn (fun _ => w) :=
  (polyWordFn_iff_corePolyTimeFn _).mpr (core_const w)

/-- Composition of two `PolyWordFn` maps remains in `PolyWordFn`. -/
theorem polyWordFn_comp {g f : Word → Word} (hg : PolyWordFn g) (hf : PolyWordFn f) :
    PolyWordFn (fun x => g (f x)) :=
  (polyWordFn_iff_corePolyTimeFn _).mpr
    (core_comp ((polyWordFn_iff_corePolyTimeFn g).mp hg)
      ((polyWordFn_iff_corePolyTimeFn f).mp hf))

/-- Every `PolyWordFn` has an explicit polynomial output-length bound. -/
theorem polyWordFn_length_bound {f : Word → Word} (hf : PolyWordFn f) :
    ∃ c k : Nat, ∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ k := by
  rcases hf with ⟨p, c, k, h⟩
  refine ⟨c + 1, max k 1, fun x => ?_⟩
  have hlen := evalWordProg_length_le (h x)
  have h1 : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have h2 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right k 1)
  have h3 : c * (x.length + 1) ^ k ≤ c * (x.length + 1) ^ max k 1 := Nat.mul_le_mul_left c h1
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Deterministic polynomial-time class `InP` defined directly on `WordProg`. -/
def InP (L : Lang) : Prop :=
  PolyWordFn (fun x => [L x])

/-- Exact equivalence between `InP` and `SecondOrderBoundedArith.InBM_P`. -/
theorem inP_iff_inBM_P (L : Lang) : InP L ↔ PNP.SecondOrderBoundedArith.InBM_P L :=
  (polyWordFn_iff_corePolyTimeFn _).trans (inBM_P_iff_corePolyTimeFn_singleton L).symm

/-- Exact equivalence between `InP` and `SATCertificate.InP`. -/
theorem inP_iff_satInP (L : Lang) : InP L ↔ SATCertificate.InP L :=
  (inP_iff_inBM_P L).trans (inBM_P_iff_satInP L)

/-- Exact characterization of `InP` via the clocked `BinaryMachine` enumeration
`CodedClockedFamily.run`. -/
theorem inP_iff_codedClockedFamily (L : Lang) :
    InP L ↔ ∃ w : Nat, ∀ x : Word, PNP.CodedClockedFamily.run w x = some (L x) :=
  (inP_iff_satInP L).trans (PNP.UniformSATRefuter.inP_iff_exists_correctWithinClock L)

/-- The constant-`false` language lies in `InP`. -/
theorem inP_alwaysFalse : InP alwaysFalseLang :=
  polyWordFn_const [false]

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) :=
  (inP_iff_inBM_P _).mpr (inBM_P_complement ((inP_iff_inBM_P L).mp hL))

/-- `InP` is closed under `PolyWordFn` precomposition. -/
theorem inP_comp_polyWordFn {L : Lang} {f : Word → Word} (hL : InP L) (hf : PolyWordFn f) :
    InP (fun x => L (f x)) :=
  (inP_iff_inBM_P _).mpr
    (inBM_P_comp_corePolyTimeFn ((inP_iff_inBM_P L).mp hL)
      ((polyWordFn_iff_corePolyTimeFn f).mp hf))

/-- Strip leading `false` bits from a word. -/
def stripLeadingFalse : Word → Word
  | [] => []
  | false :: rest => stripLeadingFalse rest
  | true :: rest => true :: rest

private theorem stripLeadingFalse_replicate_false (k : Nat) (rest : Word) :
    stripLeadingFalse (List.replicate k false ++ rest) = stripLeadingFalse rest := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [List.replicate_succ, stripLeadingFalse] using ih

private theorem core_stripLeadingFalse : CorePolyTimeFn stripLeadingFalse := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    if acc.isEmpty then []
    else if acc.headD false then acc else acc.tail
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hacc) (core_const [])
      (core_iteBool (core_headBool hacc) hacc (core_tailW_of hacc))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (sndWord p) with
      | nil => rfl
      | cons b tl => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id core_id hstep
    (fun u acc => acc.length ≤ u.length) 1 1
    (fun _ => Nat.le_refl _)
    (fun u _ acc hle => by
      refine ⟨by rw [Nat.one_mul, Nat.pow_one]; omega, ?_⟩
      dsimp only [step]
      cases acc with
      | nil => exact Nat.zero_le _
      | cons b tl =>
          cases b
          · simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.headD_cons,
              List.tail_cons]
            simp only [List.length_cons] at hle; omega
          · simpa using hle)
  have hfold : ∀ (ks acc u : Word),
      acc.length ≤ ks.length →
      ks.foldl (fun a b => step b a u) acc = stripLeadingFalse acc := by
    intro ks
    induction ks with
    | nil =>
        intro acc _ hle
        simp only [List.length_nil] at hle
        have hnil : acc = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil; rfl
    | cons k0 ks ih =>
        intro acc u hle
        rw [List.foldl_cons]
        cases acc with
        | nil =>
            have hst : step k0 [] u = [] := rfl
            rw [hst, ih [] u (Nat.zero_le _)]
        | cons b tl =>
            cases b with
            | false =>
                have hst : step k0 (false :: tl) u = tl := rfl
                rw [hst, ih tl u (by simp at hle; omega)]; rfl
            | true =>
                have hst : step k0 (true :: tl) u = true :: tl := rfl
                rw [hst]
                have hconst : ∀ (ls : Word),
                    ls.foldl (fun a c => step c a u) (true :: tl) = true :: tl := by
                  intro ls; induction ls with
                  | nil => rfl
                  | cons _ ls ihs => rw [List.foldl_cons]; exact ihs
                rw [hconst ks]; rfl
  exact hloop.of_eq fun u => hfold u u u (Nat.le_refl _)

/-- Nondeterministic polynomial-time class `InNP` via `WordProg` polynomial-time verifiers
on self-delimiting pairs `pairWord x w`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Lang) (c k : Nat),
    InP V ∧ ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ k ∧ V (pairWord x w) = true

/-- Polynomial-hierarchy level `Σ_i^P`, grounded on `SecondOrderPHHierarchy.InBM_SigmaP`. -/
def InSigmaP (i : Nat) (L : Lang) : Prop :=
  InBM_SigmaP i L

/-- Universal level `Π_i^P` of the Polynomial Hierarchy. -/
def InPiP (i : Nat) (L : Lang) : Prop :=
  InBM_PiP i L

/-- Full Polynomial Hierarchy `PH = ⋃_i Σ_i^P`. -/
def InPH (L : Lang) : Prop :=
  InBM_PH L

/-- Level `0` of `Σ_i^P` coincides with `InP`. -/
theorem inSigmaP_zero_iff_inP (L : Lang) : InSigmaP 0 L ↔ InP L :=
  (inBM_SigmaP_zero_iff_inBM_P L).trans (inP_iff_inBM_P L).symm

/-- Level `0` of `Π_i^P` coincides with `InP`. -/
theorem inPiP_zero_iff_inP (L : Lang) : InPiP 0 L ↔ InP L :=
  (inBM_PiP_zero_iff_inBM_P L).trans (inP_iff_inBM_P L).symm

/-- Complement duality between `InSigmaP i` and `InPiP i`. -/
theorem inSigmaP_compl_iff_inPiP (i : Nat) (L : Lang) :
    InSigmaP i (complLang L) ↔ InPiP i L :=
  inBM_SigmaP_compl_iff_inBM_PiP i L

/-- Dual complement law between `InPiP i` and `InSigmaP i`. -/
theorem inPiP_compl_iff_inSigmaP (i : Nat) (L : Lang) :
    InPiP i (complLang L) ↔ InSigmaP i L :=
  inBM_PiP_compl_iff_inBM_SigmaP i L

/-- Every `InP` language lies in `InPH`. -/
theorem inP_subset_inPH {L : Lang} (hL : InP L) : InPH L :=
  ⟨0, (inSigmaP_zero_iff_inP L).mpr hL⟩

/-- Every `InSigmaP i` language lies in `InPH`. -/
theorem inSigmaP_subset_inPH {i : Nat} {L : Lang} (hL : InSigmaP i L) : InPH L :=
  ⟨i, hL⟩

/-- Every `InPiP i` language lies in `InPH`. -/
theorem inPiP_subset_inPH {i : Nat} {L : Lang} (hL : InPiP i L) : InPH L :=
  inBM_PiP_to_PH hL

/-- Exact equivalence between `InNP` and `InSigmaP 1`. -/
theorem inNP_iff_inSigmaP_one (L : Lang) : InNP L ↔ InSigmaP 1 L := by
  constructor
  · rintro ⟨V, cw, kw, hV, hspec⟩
    have hV_core : CorePolyTimeFn (fun z => [V z]) := (polyWordFn_iff_corePolyTimeFn _).mp hV
    refine ⟨fun _ => max kw 1 + cw + 2, fun z =>
      decide ((sndWord z).length ≤ cw * ((fstWord z).length + 1) ^ kw) && V z, ?_, fun x => ?_⟩
    · refine (inBM_P_iff_corePolyTimeFn _).mpr ?_
      exact core_andBool
        ((core_lenLe core_snd (core_comp (core_polyBudget cw kw) core_fst)).of_eq fun u => by
          simp only [List.length_replicate])
        hV_core
    · simp only [altQuantSat, Bool.and_eq_true, decide_eq_true_eq,
        fstWord_pairWord, sndWord_pairWord]
      rw [hspec x]
      constructor
      · rintro ⟨w, hw, hVw⟩
        have hbase : 1 ≤ x.length + 2 := by omega
        have hcw : cw ≤ (x.length + 2) ^ cw :=
          Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) cw)
        have hpk : (x.length + 1) ^ kw ≤ (x.length + 2) ^ max kw 1 :=
          Nat.le_trans (Nat.pow_le_pow_left (by omega) kw)
            (Nat.pow_le_pow_right hbase (le_max_left kw 1))
        have hpow : cw * (x.length + 1) ^ kw ≤ (x.length + 2) ^ (max kw 1 + cw + 2) := by
          calc cw * (x.length + 1) ^ kw
              ≤ (x.length + 2) ^ cw * (x.length + 2) ^ max kw 1 := Nat.mul_le_mul hcw hpk
            _ = (x.length + 2) ^ (cw + max kw 1) := (Nat.pow_add _ _ _).symm
            _ ≤ (x.length + 2) ^ (max kw 1 + cw + 2) := Nat.pow_le_pow_right hbase (by omega)
        exact ⟨w, Nat.le_trans hw hpow, hw, hVw⟩
      · rintro ⟨w, _, hw, hVw⟩
        exact ⟨w, hw, hVw⟩
  · rintro ⟨degs, R, hR, hspec⟩
    refine ⟨fun z => decide ((sndWord z).length ≤ ((fstWord z).length + 2) ^ degs 0) && R z,
      2 ^ degs 0, degs 0, ?_, fun x => ?_⟩
    · refine (inP_iff_inBM_P _).mpr ((inBM_P_iff_corePolyTimeFn _).mpr ?_)
      exact core_andBool
        ((core_lenLe core_snd (core_polyPlusTwoUnary core_fst (degs 0))).of_eq fun u => by
          simp only [List.length_replicate])
        ((inBM_P_iff_corePolyTimeFn R).mp hR)
    · rw [hspec x]
      simp only [altQuantSat, Bool.and_eq_true, decide_eq_true_eq,
        fstWord_pairWord, sndWord_pairWord]
      constructor
      · rintro ⟨w, hw, hRw⟩
        have hpow : (x.length + 2) ^ degs 0 ≤ 2 ^ degs 0 * (x.length + 1) ^ degs 0 := by
          rw [← Nat.mul_pow]
          exact Nat.pow_le_pow_left (by omega) _
        exact ⟨w, Nat.le_trans hw hpow, hw, hRw⟩
      · rintro ⟨w, _, hw, hRw⟩
        exact ⟨w, hw, hRw⟩

private theorem bm_evaluate_mono {p : PNP.BinaryMachine.Program} {x : Word}
    {f₁ f₂ : Nat} {b : Bool} (hle : f₁ ≤ f₂)
    (h : PNP.BinaryMachine.evaluate p x f₁ = some b) :
    PNP.BinaryMachine.evaluate p x f₂ = some b := by
  rw [PNP.BinaryMachine.evaluate_spec] at h ⊢
  rcases h with ⟨t, ht, final, hex, hout⟩
  exact ⟨t, le_trans ht hle, final, hex, hout⟩

private theorem inSigmaP_one_implies_inBM_NP {L : Lang} (h : InSigmaP 1 L) :
    PNP.UniversalMachineNKt.InBM_NP L := by
  rcases h with ⟨degs, R, hR, hspec⟩
  set d := degs 0
  have hR_core : CorePolyTimeFn (fun z => [R z]) := (inBM_P_iff_corePolyTimeFn R).mp hR
  let cw := 2 ^ d + 2
  have hB_ge : ∀ n : Nat, (n + 2) ^ d + 1 ≤ cw * (n + 1) ^ d := by
    intro n
    have h1 : (n + 2) ^ d ≤ 2 ^ d * (n + 1) ^ d := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ (n + 1) ^ d := Nat.one_le_pow d (n + 1) (Nat.succ_pos _)
    dsimp only [cw]; rw [Nat.add_mul]
    omega
  let checkSplit : Word → Nat → Bool := fun z m =>
    let x' := z.take m
    let u' := z.drop m
    let r := stripLeadingFalse u'.reverse
    decide (m + cw * (m + 1) ^ d = z.length) &&
      r.headD false &&
      decide (r.tail.length ≤ (x'.length + 2) ^ d) &&
      R (pairWord x' r.tail.reverse)
  let V2 : Lang := fun z => (List.range (z.length + 1)).any (fun m => checkSplit z m)
  have hcheck_core : CorePolyTimeFn (fun p => [checkSplit (fstWord p) (sndWord p).length]) := by
    have hz : CorePolyTimeFn (fun p => fstWord p) := core_fst
    have hm : CorePolyTimeFn (fun p => sndWord p) := core_snd
    have hx' : CorePolyTimeFn (fun p => (fstWord p).take (sndWord p).length) := core_take hz hm
    have hu' : CorePolyTimeFn (fun p => (fstWord p).drop (sndWord p).length) := core_drop hz hm
    have hr : CorePolyTimeFn
        (fun p => stripLeadingFalse ((fstWord p).drop (sndWord p).length).reverse) :=
      core_comp core_stripLeadingFalse (core_comp core_rev hu')
    have hlenEq : CorePolyTimeFn (fun p =>
        [decide ((sndWord p).length + cw * ((sndWord p).length + 1) ^ d = (fstWord p).length)]) :=
      (core_lenEq
        (core_append (core_toUnary hm) (core_comp (core_polyBudget cw d) hm))
        hz).of_eq fun p => by
          simp only [List.length_append, List.length_replicate]
    have htailLe : CorePolyTimeFn (fun p =>
        [decide ((stripLeadingFalse ((fstWord p).drop (sndWord p).length).reverse).tail.length ≤
          (((fstWord p).take (sndWord p).length).length + 2) ^ d)]) :=
      (core_lenLe (core_tailW_of hr) (core_polyPlusTwoUnary hx' d)).of_eq fun p => by
        simp only [List.length_replicate]
    have hRcall : CorePolyTimeFn (fun p =>
        [R (pairWord ((fstWord p).take (sndWord p).length)
          (stripLeadingFalse ((fstWord p).drop (sndWord p).length).reverse).tail.reverse)]) :=
      core_comp hR_core (core_pair hx' (core_comp core_rev (core_tailW_of hr)))
    exact (core_andBool (core_andBool (core_andBool hlenEq (core_headBool hr)) htailLe)
      hRcall).of_eq fun p => rfl
  have hV2_core : CorePolyTimeFn (fun z => [V2 z]) :=
    (core_boundedAny (core_consBit_of core_id true) hcheck_core).of_eq fun z => by simp [V2]
  obtain ⟨p2, c2, k2, hp2⟩ := (inP_iff_satInP V2).mp ((polyWordFn_iff_corePolyTimeFn _).mpr hV2_core)
  let Ctot := c2 * (cw + 2) ^ k2
  let Ktot := max d 1 * k2
  rw [PNP.UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP]
  refine ⟨p2, cw, d, Ctot, Ktot, fun x => ?_⟩
  have hclk_le : ∀ w : Word, w.length = cw * (x.length + 1) ^ d →
      c2 * ((x ++ w).length + 1) ^ k2 ≤ Ctot * (x.length + 1) ^ Ktot := by
    intro w hw
    have hD1 : (x.length + 1) ^ d ≤ (x.length + 1) ^ max d 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hD2 : x.length + 1 ≤ (x.length + 1) ^ max d 1 := by
      simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d 1)
    have hsum : (x ++ w).length + 1 ≤ (cw + 2) * (x.length + 1) ^ max d 1 := by
      rw [List.length_append, hw]
      have hcw : cw * (x.length + 1) ^ d ≤ cw * (x.length + 1) ^ max d 1 :=
        Nat.mul_le_mul_left cw hD1
      set M := (x.length + 1) ^ max d 1
      have h1 : 1 ≤ M := Nat.one_le_pow _ _ (Nat.succ_pos _)
      calc x.length + cw * (x.length + 1) ^ d + 1
          ≤ (x.length + 1) + cw * M := by omega
        _ ≤ M + cw * M := by omega
        _ ≤ cw * M + 2 * M := by omega
        _ = (cw + 2) * M := (Nat.add_mul cw 2 M).symm
    have hpow := Nat.pow_le_pow_left hsum k2
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc c2 * ((x ++ w).length + 1) ^ k2
        ≤ c2 * ((cw + 2) ^ k2 * (x.length + 1) ^ (max d 1 * k2)) := Nat.mul_le_mul_left c2 hpow
      _ = Ctot * (x.length + 1) ^ Ktot := by dsimp only [Ctot, Ktot]; ring
  rw [hspec x]
  simp only [altQuantSat]
  constructor
  · rintro ⟨w, hw, hRw⟩
    let padLen := cw * (x.length + 1) ^ d - (w.length + 1)
    let u := w ++ [true] ++ List.replicate padLen false
    have hw_d : w.length ≤ (x.length + 2) ^ d := hw
    have hpad_ok : w.length + 1 ≤ cw * (x.length + 1) ^ d := by
      have := hB_ge x.length; omega
    have hu_len : u.length = cw * (x.length + 1) ^ d := by
      simp only [u, List.length_append, List.length_singleton, List.length_replicate, padLen]
      omega
    refine ⟨u, hu_len, ?_⟩
    have hev := bm_evaluate_mono (hclk_le u hu_len) (hp2 (x ++ u))
    rw [hev]
    congr 1
    simp only [V2, List.any_eq_true, List.mem_range]
    refine ⟨x.length, by rw [List.length_append]; omega, ?_⟩
    have htake : (x ++ u).take x.length = x := by simp
    have hdrop : (x ++ u).drop x.length = u := by simp
    have hrev : u.reverse = List.replicate padLen false ++ true :: w.reverse := by
      simp [u, List.append_assoc]
    have hstrip : stripLeadingFalse u.reverse = true :: w.reverse := by
      rw [hrev, stripLeadingFalse_replicate_false]; rfl
    simp only [checkSplit, htake, hdrop, hstrip, List.length_append, hu_len, decide_true,
      List.headD_cons, List.tail_cons, List.length_reverse, List.reverse_reverse,
      Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hw, hRw⟩
  · rintro ⟨u, hu_len, hev⟩
    have hev2 := bm_evaluate_mono (hclk_le u hu_len) (hp2 (x ++ u))
    rw [hev2] at hev
    have hV2true : V2 (x ++ u) = true := Option.some.inj hev
    simp only [V2, List.any_eq_true, List.mem_range] at hV2true
    rcases hV2true with ⟨m, _, hm⟩
    simp only [checkSplit, Bool.and_eq_true, decide_eq_true_eq] at hm
    rcases hm with ⟨⟨⟨heq, _⟩, hle⟩, hRtrue⟩
    have hm_eq : m = x.length := by
      rw [List.length_append, hu_len] at heq
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hp : (m + 1) ^ d ≤ (x.length + 1) ^ d := Nat.pow_le_pow_left (by omega) d
        have hm1 : cw * (m + 1) ^ d ≤ cw * (x.length + 1) ^ d := Nat.mul_le_mul_left cw hp
        omega
      · have hp : (x.length + 1) ^ d ≤ (m + 1) ^ d := Nat.pow_le_pow_left (by omega) d
        have hm1 : cw * (x.length + 1) ^ d ≤ cw * (m + 1) ^ d := Nat.mul_le_mul_left cw hp
        omega
    subst hm_eq
    simp only [List.take_left, List.drop_left] at hle hRtrue
    exact ⟨(stripLeadingFalse u.reverse).tail.reverse, by simpa using hle, hRtrue⟩

private theorem inP_satAssignOnInput : InP PNP.UniversalMachineNKt.satAssignOnInput := by
  refine (inP_iff_satInP _).mpr ⟨PNP.UniversalMachineNKt.satAssignVerifierBM,
    PNP.UniversalMachineNKt.satAssignVerifierCost * 10 ^ 3 + 2, 3, fun z => ?_⟩
  refine bm_evaluate_mono ?_ (PNP.UniversalMachineNKt.satAssignVerifierBM_eval z)
  have h10 : z.length + 10 ≤ 10 * (z.length + 1) := by omega
  have hpow := Nat.pow_le_pow_left h10 3
  rw [Nat.mul_pow] at hpow
  have h1 : 1 ≤ (z.length + 1) ^ 3 := Nat.one_le_pow 3 (z.length + 1) (Nat.succ_pos _)
  have hm := Nat.mul_le_mul_left PNP.UniversalMachineNKt.satAssignVerifierCost hpow
  rw [← Nat.mul_assoc] at hm
  rw [Nat.add_mul]
  omega

private theorem satWord_iff_exists_isSatAssignment (F : Word) :
    SATCertificate.satWord F = true ↔
      ∃ w : Word, w.length ≤ F.length ∧ PNP.UniversalMachineNKt.isSatAssignment F w = true := by
  constructor
  · intro hsat
    unfold SATCertificate.satWord at hsat
    cases hd : SATCertificate.decodeFormula F with
    | none => simp [hd] at hsat
    | some nf =>
        rcases nf with ⟨n, f⟩
        simp only [hd] at hsat
        obtain ⟨ρ, hρ⟩ := (PNP.FiniteSearch.sat_iff_satisfiable f).mp hsat
        let w : Word := List.ofFn ρ
        have hw_len : w.length = n := by simp [w]
        have hF : F = SATCertificate.encodeFormula f := SATCertificate.decodeFormula_sound hd
        have hn_le : n ≤ F.length := by
          rw [hF, SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]
          omega
        refine ⟨w, by omega, ?_⟩
        refine (PNP.UniversalMachineNKt.isSatAssignment_eq_true_iff F w).mpr ⟨n, f, hF, hw_len, ?_⟩
        have hget : (fun i : Fin n => w.getD i.val false) = ρ := by
          funext i; simp [w]
        rw [hget]
        exact hρ
  · rintro ⟨w, _, hVw⟩
    exact PNP.UniversalMachineNKt.satWord_eq_true_of_isSatAssignment hVw

private theorem inBM_NP_implies_inNP {L : Lang} (h : PNP.UniversalMachineNKt.InBM_NP L) :
    InNP L := by
  obtain ⟨f, hf_core, hred⟩ := inBM_NP_cookLevin_reduction h
  have hf_poly : PolyWordFn f := (polyWordFn_iff_corePolyTimeFn f).mpr hf_core
  obtain ⟨cf, kf, hflen⟩ := polyWordFn_length_bound hf_poly
  let V : Lang := fun z =>
    PNP.UniversalMachineNKt.satAssignOnInput
      (pairWord (f (fstWord z)) (pairWord (sndWord z) (pairWord [] [])))
  have hV : InP V := by
    refine inP_comp_polyWordFn inP_satAssignOnInput ?_
    exact (polyWordFn_iff_corePolyTimeFn _).mpr
      (core_pair (core_comp hf_core core_fst) (core_pair core_snd (core_const (pairWord [] []))))
  refine ⟨V, cf, kf, hV, fun x => ?_⟩
  have hVeq : ∀ w : Word, V (pairWord x w) = PNP.UniversalMachineNKt.isSatAssignment (f x) w := by
    intro w
    dsimp only [V]
    rw [fstWord_pairWord, sndWord_pairWord]
    simpa only [PNP.UniversalMachineNKt.verifInput, pairWord_eq_pairProof] using
      PNP.UniversalMachineNKt.satAssignOnInput_verifInput (f x) [] w []
  rw [hred x, satWord_iff_exists_isSatAssignment (f x)]
  constructor
  · rintro ⟨w, hw, his⟩
    exact ⟨w, Nat.le_trans hw (hflen x), by rw [hVeq w]; exact his⟩
  · rintro ⟨w, _, hVw⟩
    rw [hVeq w] at hVw
    obtain ⟨n, φ, hF, hwn, _⟩ := (PNP.UniversalMachineNKt.isSatAssignment_eq_true_iff _ _).mp hVw
    have hn_le : n ≤ (f x).length := by
      rw [hF, SATCertificate.encodeFormula, List.length_append, SATCertificate.unary_length]; omega
    exact ⟨w, by omega, hVw⟩

/-- Exact equivalence between `InNP` and `UniversalMachineNKt.InBM_NP`. -/
theorem inNP_iff_inBM_NP (L : Lang) : InNP L ↔ PNP.UniversalMachineNKt.InBM_NP L :=
  ⟨fun h => inSigmaP_one_implies_inBM_NP ((inNP_iff_inSigmaP_one L).mp h), inBM_NP_implies_inNP⟩

/-- Exact equivalence between `InNP` and `SATCertificate.InNP`. -/
theorem inNP_iff_satInNP (L : Lang) : InNP L ↔ SATCertificate.InNP L :=
  (inNP_iff_inBM_NP L).trans (PNP.UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L)

/-- Every `InP` language lies in `InNP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L :=
  (inNP_iff_inBM_NP L).mpr (inBM_P_implies_inBM_NP ((inP_iff_inBM_P L).mp hL))

/-- Every `InNP` language lies in `InPH`. -/
theorem inNP_subset_inPH {L : Lang} (hL : InNP L) : InPH L :=
  ⟨1, (inNP_iff_inSigmaP_one L).mp hL⟩

/-- `SATCertificate.satWord` belongs to `InNP`. -/
theorem inNP_satWord : InNP SATCertificate.satWord :=
  (inNP_iff_inBM_NP _).mpr PNP.UniversalMachineNKt.inBM_NP_satWord

/-- Deterministic polynomial time with `a(n)` bits of advice (`P / a(n)`), defined directly on
`WordProg` taking `pairWord x (adv x.length)`. -/
def InPAdvice (a : Nat → Nat) (L : Lang) : Prop :=
  ∃ (V : Lang) (adv : Nat → Word),
    InP V ∧ (∀ n : Nat, (adv n).length ≤ a n) ∧
    ∀ x : Word, V (pairWord x (adv x.length)) = L x

/-- Non-uniform circuit size class `SIZE(s)` measured in exact encoded pure-circuit bit-length. -/
def InSIZE (s : Nat → Nat) (L : Lang) : Prop :=
  ∀ n : Nat, HasCircuitOfBitSize L n (s n)

/-- Non-uniform polynomial-size circuit class `P/poly`, aliased directly from
`ConstructiveKarpLipton.InPPoly`. -/
abbrev InPPoly : Lang → Prop :=
  PNP.ConstructiveKarpLipton.InPPoly

/-- `InPPoly` coincides with the union of `InSIZE (fun n => c * (n + 1) ^ k)`. -/
theorem inPPoly_iff_exists_inSIZE (L : Lang) :
    InPPoly L ↔ ∃ c k : Nat, InSIZE (fun n => c * (n + 1) ^ k) L :=
  Iff.rfl

/-- Every `InP` language lies in `InPPoly`. -/
theorem inP_subset_inPPoly {L : Lang} (hL : InP L) : InPPoly L :=
  inP_implies_inPPoly ((inP_iff_satInP L).mp hL)

/-! ## Section 2: Concrete Step-Counted Universal Clocked Machine (`ClockedProg`, `InDTIME`, `InNTIME`, `InE`) -/

/-- Self-delimiting node encoding `unary i ++ unary n ++ u` used by deterministic and
nondeterministic witness-tree universal simulations. -/
def encNode (i n : Nat) (u : Word) : Word :=
  SATCertificate.unary i ++ SATCertificate.unary n ++ u

/-- Exact bit-length of `encNode i n u`. -/
@[simp] theorem encNode_length (i n : Nat) (u : Word) :
    (encNode i n u).length = i + n + 2 + u.length := by
  simp only [encNode, List.length_append, SATCertificate.unary_length]
  omega

/-- Exact inverse decoder for `encNode`. -/
def decodeNode (x : Word) : Option (Nat × Nat × Word) :=
  match SATCertificate.parseUnary x with
  | none => none
  | some (i, rest₁) =>
      match SATCertificate.parseUnary rest₁ with
      | none => none
      | some (n, u) => some (i, n, u)

/-- Round-trip law for `decodeNode` and `encNode`. -/
@[simp] theorem decodeNode_encNode (i n : Nat) (u : Word) :
    decodeNode (encNode i n u) = some (i, n, u) := by
  simp [decodeNode, encNode, List.append_assoc]

/-- Fast-growing isolated diagonalization length sequence `roDiagLen` separating `P` from `ro-P`
inside `E`: satisfies `2 ^ (j + 8) ≤ roDiagLen j` and `(roDiagLen j + 1) ^ (j + 2) < roDiagLen (j + 1)`. -/
def roDiagLen : Nat → Nat
  | 0 => 256
  | j + 1 => max ((roDiagLen j + 1) ^ (j + 2) + 2) (2 ^ (j + 9))

/-- Every `roDiagLen j` is at least `2 ^ (j + 8)`. -/
theorem roDiagLen_ge_two_pow (j : Nat) : 2 ^ (j + 8) ≤ roDiagLen j := by
  cases j with
  | zero => decide
  | succ j => exact le_max_right _ _

/-- `roDiagLen` is strictly increasing. -/
theorem roDiagLen_strictMono : StrictMono roDiagLen := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  have h1 : (roDiagLen j + 1) ^ 1 ≤ (roDiagLen j + 1) ^ (j + 2) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (by omega)
  rw [Nat.pow_one] at h1
  have h2 : (roDiagLen j + 1) ^ (j + 2) + 2 ≤ roDiagLen (j + 1) := le_max_left _ _
  omega

/-- Every `roDiagLen j` dominates `j + 256`. -/
theorem roDiagLen_ge_add (j : Nat) : j + 256 ≤ roDiagLen j := by
  induction j with
  | zero => decide
  | succ j ih =>
      have hlt : roDiagLen j < roDiagLen (j + 1) := roDiagLen_strictMono (Nat.lt_succ_self j)
      omega

/-- Bounded search checking whether `n = roDiagLen j` for some `j ≤ n`. -/
def findRoDiagIdx (n : Nat) : Option Nat :=
  (List.range (n + 1)).find? fun j => roDiagLen j == n

/-- `findRoDiagIdx (roDiagLen j) = some j` for every `j`. -/
@[simp] theorem findRoDiagIdx_roDiagLen (j : Nat) :
    findRoDiagIdx (roDiagLen j) = some j := by
  unfold findRoDiagIdx
  have hmem : j ∈ List.range (roDiagLen j + 1) := by
    rw [List.mem_range]; have := roDiagLen_ge_add j; omega
  have hsome : ∃ k, ((List.range (roDiagLen j + 1)).find? fun i => roDiagLen i == roDiagLen j) =
      some k := by
    cases hf : (List.range (roDiagLen j + 1)).find? fun i => roDiagLen i == roDiagLen j with
    | none =>
        have hfalse := List.find?_eq_none.mp hf j hmem
        simp at hfalse
    | some k => exact ⟨k, rfl⟩
  rcases hsome with ⟨k, hk⟩
  rw [hk]
  have hpred := List.find?_some hk
  simp only [beq_iff_eq] at hpred
  exact congrArg some (roDiagLen_strictMono.injective hpred)

/-- If `findRoDiagIdx n = some j`, then `roDiagLen j = n`. -/
theorem roDiagLen_of_findRoDiagIdx {n j : Nat} (h : findRoDiagIdx n = some j) :
    roDiagLen j = n := by
  have hp := List.find?_some h
  simpa only [beq_iff_eq] using hp

/-- Concrete countable clocked machine syntax (`ClockedProg`) with explicit step accounting and
universal simulation of coded `ClockedProg` and `CodedClockedFamily` machines. -/
inductive ClockedProg where
  -- Constant Boolean decision (cost `1`).
  | constB (b : Bool)
  -- Negation of a subprogram (cost `1 + sub`).
  | notP (p : ClockedProg)
  -- Conjunction of two subprograms (cost `1 + sub₁ + sub₂`).
  | andP (p q : ClockedProg)
  -- Direct execution of a pure functional `WordExpr` (cost = exact `WordExpr` fuel).
  | wordExpr (e : WordExpr)
  -- Step-charged deterministic universal node simulator for degree `k` (`DTIME(n^k)` vs `DTIME(n^{k-1})`).
  | univNodeDet (k : Nat)
  -- Step-charged nondeterministic witness-tree universal simulator for degree `k` (`NTIME(n^k)` vs `NTIME(n^{k-1})`).
  | univNodeNondetTree (k : Nat)
  -- Step-charged universal `CodedClockedFamily` simulator for `E` (`mode = 0`: `L_ro`; `1`: `L_lac`; `2`: `L_lin`).
  | univBMDiag (mode : Nat)
  deriving DecidableEq

/-- Bijective encoding of binary words into `Nat` (`[] ↦ 0`, `false :: w ↦ 2 * n + 1`,
`true :: w ↦ 2 * n + 2`). -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: rest => 2 * wordToNat rest + 1
  | true :: rest => 2 * wordToNat rest + 2

/-- Inverse decoding of `Nat` into binary words. -/
def natToWord (n : Nat) : Word :=
  if h0 : n = 0 then []
  else if n % 2 = 1 then false :: natToWord ((n - 1) / 2)
  else true :: natToWord ((n - 2) / 2)
termination_by n
decreasing_by all_goals omega

/-- Exact left-inverse law `natToWord (wordToNat w) = w`. -/
@[simp] theorem natToWord_wordToNat : ∀ w : Word, natToWord (wordToNat w) = w
  | [] => by unfold wordToNat natToWord; rfl
  | false :: rest => by
      conv => lhs; unfold wordToNat natToWord
      have hne : 2 * wordToNat rest + 1 ≠ 0 := by omega
      have hmod : (2 * wordToNat rest + 1) % 2 = 1 := by omega
      have hdiv : (2 * wordToNat rest + 1 - 1) / 2 = wordToNat rest := by omega
      simp only [hne, ↓reduceDIte, hmod, ↓reduceIte, hdiv, natToWord_wordToNat rest]
  | true :: rest => by
      conv => lhs; unfold wordToNat natToWord
      have hne : 2 * wordToNat rest + 2 ≠ 0 := by omega
      have hmod : (2 * wordToNat rest + 2) % 2 ≠ 1 := by omega
      have hdiv : (2 * wordToNat rest + 2 - 2) / 2 = wordToNat rest := by omega
      simp only [hne, ↓reduceDIte, hmod, ↓reduceIte, hdiv, natToWord_wordToNat rest]

/-- Canonical bijective Gödel encoding of `ClockedProg` into `Nat`. -/
def encodeCProg : ClockedProg → Nat
  | .constB false => 0
  | .constB true => 1
  | .notP p => 7 * encodeCProg p + 2
  | .andP p q => 7 * Nat.pair (encodeCProg p) (encodeCProg q) + 3
  | .wordExpr e => 7 * wordToNat (encodeExpr e) + 4
  | .univNodeDet k => 7 * k + 5
  | .univNodeNondetTree k => 7 * k + 6
  | .univBMDiag m => 7 * (m + 1)

/-- Exact inverse Gödel decoder from `Nat` to `ClockedProg`. -/
def decodeCProg (code : Nat) : ClockedProg :=
  if code = 0 then .constB false
  else if code = 1 then .constB true
  else
    let q := code / 7
    match code % 7 with
    | 0 => .univBMDiag (q - 1)
    | 2 => .notP (decodeCProg q)
    | 3 =>
        let pq := q.unpair
        .andP (decodeCProg pq.1) (decodeCProg pq.2)
    | 4 =>
        match decodeExpr (natToWord q) with
        | some e => .wordExpr e
        | none => .constB false
    | 5 => .univNodeDet q
    | 6 => .univNodeNondetTree q
    | _ => .constB false
termination_by code
decreasing_by
  · omega
  · have := Nat.unpair_left_le (code / 7); omega
  · have := Nat.unpair_right_le (code / 7); omega

/-- Exact left-inverse law `decodeCProg (encodeCProg p) = p`. -/
@[simp] theorem decodeCProg_encodeCProg : ∀ p : ClockedProg, decodeCProg (encodeCProg p) = p
  | .constB false => by unfold encodeCProg decodeCProg; rfl
  | .constB true => by unfold encodeCProg decodeCProg; rfl
  | .notP p => by
      conv => lhs; unfold encodeCProg decodeCProg
      have hne0 : 7 * encodeCProg p + 2 ≠ 0 := by omega
      have hne1 : 7 * encodeCProg p + 2 ≠ 1 := by omega
      have hdiv : (7 * encodeCProg p + 2) / 7 = encodeCProg p := by omega
      have hmod : (7 * encodeCProg p + 2) % 7 = 2 := by omega
      simp only [hne0, hne1, ↓reduceIte, hdiv, hmod, decodeCProg_encodeCProg p]
  | .andP p q => by
      conv => lhs; unfold encodeCProg decodeCProg
      have hne0 : 7 * Nat.pair (encodeCProg p) (encodeCProg q) + 3 ≠ 0 := by omega
      have hne1 : 7 * Nat.pair (encodeCProg p) (encodeCProg q) + 3 ≠ 1 := by omega
      have hdiv : (7 * Nat.pair (encodeCProg p) (encodeCProg q) + 3) / 7 =
          Nat.pair (encodeCProg p) (encodeCProg q) := by omega
      have hmod : (7 * Nat.pair (encodeCProg p) (encodeCProg q) + 3) % 7 = 3 := by omega
      simp only [hne0, hne1, ↓reduceIte, hdiv, hmod, Nat.unpair_pair,
        decodeCProg_encodeCProg p, decodeCProg_encodeCProg q]
  | .wordExpr e => by
      conv => lhs; unfold encodeCProg decodeCProg
      have hne0 : 7 * wordToNat (encodeExpr e) + 4 ≠ 0 := by omega
      have hne1 : 7 * wordToNat (encodeExpr e) + 4 ≠ 1 := by omega
      have hdiv : (7 * wordToNat (encodeExpr e) + 4) / 7 = wordToNat (encodeExpr e) := by omega
      have hmod : (7 * wordToNat (encodeExpr e) + 4) % 7 = 4 := by omega
      simp only [hne0, hne1, ↓reduceIte, hdiv, hmod, natToWord_wordToNat, decodeExpr_encodeExpr e]
  | .univNodeDet k => by
      conv => lhs; unfold encodeCProg decodeCProg
      have hne0 : 7 * k + 5 ≠ 0 := by omega
      have hne1 : 7 * k + 5 ≠ 1 := by omega
      have hdiv : (7 * k + 5) / 7 = k := by omega
      have hmod : (7 * k + 5) % 7 = 5 := by omega
      simp only [hne0, hne1, ↓reduceIte, hdiv, hmod]
  | .univNodeNondetTree k => by
      conv => lhs; unfold encodeCProg decodeCProg
      have hne0 : 7 * k + 6 ≠ 0 := by omega
      have hne1 : 7 * k + 6 ≠ 1 := by omega
      have hdiv : (7 * k + 6) / 7 = k := by omega
      have hmod : (7 * k + 6) % 7 = 6 := by omega
      simp only [hne0, hne1, ↓reduceIte, hdiv, hmod]
  | .univBMDiag m => by
      conv => lhs; unfold encodeCProg decodeCProg
      have hne0 : 7 * (m + 1) ≠ 0 := by omega
      have hne1 : 7 * (m + 1) ≠ 1 := by omega
      have hdiv : (7 * (m + 1)) / 7 = m + 1 := by omega
      have hmod : (7 * (m + 1)) % 7 = 0 := by omega
      simp only [hne0, hne1, ↓reduceIte, hdiv, hmod, Nat.add_sub_cancel]

/-- Exact fuel-bounded operational semantics `evalCProg p x w fuel` for `ClockedProg`, returning
`some b` iff `p` halts on input `x` and witness `w` within `fuel` bit-charged steps. Every
recursive simulation strictly charges its sub-budget plus overhead against `fuel`. -/
def evalCProg (p : ClockedProg) (x w : Word) (fuel : Nat) : Option Bool :=
  if fuel = 0 then none
  else
    match p with
    | .constB b => some b
    | .notP p₁ =>
        (evalCProg p₁ x w (fuel - 1)).map (!·)
    | .andP p₁ p₂ =>
        match evalCProg p₁ x w (fuel - 1), evalCProg p₂ x w (fuel - 1) with
        | some b₁, some b₂ => some (b₁ && b₂)
        | _, _ => none
    | .wordExpr e =>
        match evalExpr fuel [x] e with
        | some (v, _) => some (v.headD false)
        | none => none
    | .univNodeDet k =>
        match decodeNode x with
        | none => some false
        | some (i, n, _) =>
            if i.unpair.2 ≤ n then
              if i.unpair.2 * (x.length + 1) ^ (k - 1) + 2 * x.length + 4 ≤ fuel then
                let res := evalCProg (decodeCProg i.unpair.1) x []
                  (i.unpair.2 * (x.length + 1) ^ (k - 1))
                some (!(res == some true))
              else none
            else some false
    | .univNodeNondetTree k =>
        match decodeNode x with
        | none => some false
        | some (i, n, u) =>
            if 3 * i.unpair.2 + 6 ≤ n ∧ u.length ≤ i.unpair.2 * (i + n + 3) ^ (k - 1) then
              if i.unpair.2 * (i + n + 3) ^ (k - 1) +
                  2 * (i.unpair.2 * (x.length + 2) ^ (k - 1)) + 2 * x.length + 16 ≤ fuel then
                let root := encNode i n []
                let rRoot := evalCProg (decodeCProg i.unpair.1) root u
                  (i.unpair.2 * (i + n + 3) ^ (k - 1))
                if rRoot == some true then some false
                else if u.length = i.unpair.2 * (i + n + 3) ^ (k - 1) then some true
                else
                  match unpairWord w with
                  | none => some false
                  | some (w₀, w₁) =>
                      if w₀.length ≤ i.unpair.2 * (x.length + 2) ^ (k - 1) ∧
                          w₁.length ≤ i.unpair.2 * (x.length + 2) ^ (k - 1) then
                        let r0 := evalCProg (decodeCProg i.unpair.1) (encNode i n (u ++ [false]))
                          w₀ (i.unpair.2 * (x.length + 2) ^ (k - 1))
                        let r1 := evalCProg (decodeCProg i.unpair.1) (encNode i n (u ++ [true]))
                          w₁ (i.unpair.2 * (x.length + 2) ^ (k - 1))
                        some ((r0 == some true) && (r1 == some true))
                      else some false
              else none
            else some false
    | .univBMDiag mode =>
        let n := x.length
        if mode = 0 then
          if x.all id then
            match findRoDiagIdx n with
            | none => some false
            | some j =>
                let cand := PNP.CodedClockedFamily.enumerate j
                let t := cand.2.1 * (n + 1) ^ cand.2.2
                if t + n + 2 ≤ fuel then
                  some (!(PNP.CodedClockedFamily.run j x == some true))
                else none
          else some false
        else if mode = 1 then
          if n % 2 = 0 ∧ 256 ≤ n then
            match SATCertificate.parseUnary x with
            | none => some false
            | some (j, _) =>
                if j + 8 ≤ Nat.log2 n then
                  let cand := PNP.CodedClockedFamily.enumerate j
                  let t := cand.2.1 * (n + 1) ^ cand.2.2
                  if t + n + 2 ≤ fuel then
                    some (!(PNP.CodedClockedFamily.run j x == some true))
                  else none
                else some false
          else some false
        else if mode = 2 then
          if 256 ≤ n ∧ (Nat.log2 n) % 3 = 2 then
            match SATCertificate.parseUnary x with
            | none => some false
            | some (j, _) =>
                if j + 8 ≤ Nat.log2 n then
                  let cand := PNP.CodedClockedFamily.enumerate j
                  let t := cand.2.1 * (n + 1) ^ cand.2.2
                  if t + n + 2 ≤ fuel then
                    some (!(PNP.CodedClockedFamily.run j x == some true))
                  else none
                else some false
          else some false
        else some false
termination_by fuel
decreasing_by
  all_goals omega

/-- Fuel monotonicity of `evalCProg`: halting with `some b` at budget `f₁` preserves `some b` at
every budget `f₂ ≥ f₁`. -/
theorem evalCProg_mono :
    ∀ (f₁ : Nat) (p : ClockedProg) (x w : Word) (f₂ : Nat) (b : Bool),
      f₁ ≤ f₂ → evalCProg p x w f₁ = some b → evalCProg p x w f₂ = some b := by
  intro f₁
  induction f₁ using Nat.strongRecOn with
  | ind f₁ ih =>
      intro p x w f₂ b hle hev
      by_cases hf1 : f₁ = 0
      · subst hf1; unfold evalCProg at hev; simp at hev
      · have hf2 : f₂ ≠ 0 := by omega
        cases p with
        | constB b0 =>
            unfold evalCProg at hev ⊢
            simp only [hf1, hf2, ↓reduceIte] at hev ⊢
            exact hev
        | notP p₁ =>
            unfold evalCProg at hev ⊢
            simp only [hf1, hf2, ↓reduceIte] at hev ⊢
            rcases Option.map_eq_some_iff.mp hev with ⟨b₁, hb₁, rfl⟩
            rw [ih (f₁ - 1) (by omega) p₁ x w (f₂ - 1) b₁ (by omega) hb₁]; rfl
        | andP p₁ p₂ =>
            unfold evalCProg at hev ⊢
            simp only [hf1, hf2, ↓reduceIte] at hev ⊢
            cases h1 : evalCProg p₁ x w (f₁ - 1) with
            | none => rw [h1] at hev; cases hev
            | some b₁ =>
                cases h2 : evalCProg p₂ x w (f₁ - 1) with
                | none => rw [h1, h2] at hev; cases hev
                | some b₂ =>
                    rw [h1, h2] at hev
                    rw [ih (f₁ - 1) (by omega) p₁ x w (f₂ - 1) b₁ (by omega) h1,
                      ih (f₁ - 1) (by omega) p₂ x w (f₂ - 1) b₂ (by omega) h2]
                    exact hev
        | wordExpr e =>
            unfold evalCProg at hev ⊢
            simp only [hf1, hf2, ↓reduceIte] at hev ⊢
            cases h1 : evalExpr f₁ [x] e with
            | none => rw [h1] at hev; cases hev
            | some vr =>
                rw [h1] at hev
                rw [evalExpr_mono hle h1]
                exact hev
        | univNodeDet k =>
            unfold evalCProg at hev ⊢
            simp only [hf1, hf2, ↓reduceIte] at hev ⊢
            cases hdn : decodeNode x with
            | none => rw [hdn] at hev; exact hev
            | some t =>
                rcases t with ⟨i, n, u⟩
                rw [hdn] at hev
                dsimp only at hev ⊢
                split at hev
                · rename_i hcn
                  simp only [hcn, ↓reduceIte]
                  split at hev
                  · rename_i hbud
                    have hbud2 : i.unpair.2 * (x.length + 1) ^ (k - 1) + 2 * x.length + 4 ≤ f₂ := by
                      omega
                    simp only [hbud2, ↓reduceIte]
                    exact hev
                  · cases hev
                · rename_i hcn
                  simp only [hcn, ↓reduceIte]
                  exact hev
        | univNodeNondetTree k =>
            unfold evalCProg at hev ⊢
            simp only [hf1, hf2, ↓reduceIte] at hev ⊢
            cases hdn : decodeNode x with
            | none => rw [hdn] at hev; exact hev
            | some t =>
                rcases t with ⟨i, n, u⟩
                rw [hdn] at hev
                dsimp only at hev ⊢
                split at hev
                · rename_i hcond
                  simp only [hcond, and_self, ↓reduceIte]
                  split at hev
                  · rename_i hbud
                    have hbud2 : i.unpair.2 * (i + n + 3) ^ (k - 1) +
                        2 * (i.unpair.2 * (x.length + 2) ^ (k - 1)) +
                        2 * x.length + 16 ≤ f₂ := by omega
                    simp only [hbud2, ↓reduceIte]
                    exact hev
                  · cases hev
                · rename_i hcond
                  simp only [hcond]
                  exact hev
        | univBMDiag mode =>
            unfold evalCProg at hev ⊢
            simp only [hf1, hf2, ↓reduceIte] at hev ⊢
            by_cases hm0 : mode = 0
            · simp only [hm0, ↓reduceIte] at hev ⊢
              by_cases hall : x.all id = true
              · simp only [hall, ↓reduceIte] at hev ⊢
                cases hf : findRoDiagIdx x.length with
                | none => rw [hf] at hev; exact hev
                | some j =>
                    rw [hf] at hev
                    dsimp only at hev ⊢
                    split at hev
                    · rename_i hbud
                      have hbud2 : (PNP.CodedClockedFamily.enumerate j).2.1 *
                          (x.length + 1) ^ (PNP.CodedClockedFamily.enumerate j).2.2 +
                          x.length + 2 ≤ f₂ := by omega
                      simp only [hbud2, ↓reduceIte]
                      exact hev
                    · cases hev
              · simp only [hall] at hev ⊢; exact hev
            · simp only [hm0, ↓reduceIte] at hev ⊢
              by_cases hm1 : mode = 1
              · simp only [hm1, ↓reduceIte] at hev ⊢
                by_cases hcond : x.length % 2 = 0 ∧ 256 ≤ x.length
                · simp only [hcond, and_self, ↓reduceIte] at hev ⊢
                  cases hp : SATCertificate.parseUnary x with
                  | none => rw [hp] at hev; exact hev
                  | some p =>
                      rcases p with ⟨j, rest⟩
                      rw [hp] at hev
                      dsimp only at hev ⊢
                      split at hev
                      · rename_i hj
                        simp only [hj, ↓reduceIte]
                        split at hev
                        · rename_i hbud
                          have hbud2 : (PNP.CodedClockedFamily.enumerate j).2.1 *
                              (x.length + 1) ^ (PNP.CodedClockedFamily.enumerate j).2.2 +
                              x.length + 2 ≤ f₂ := by omega
                          simp only [hbud2, ↓reduceIte]
                          exact hev
                        · cases hev
                      · rename_i hj
                        simp only [hj, ↓reduceIte]; exact hev
                · simp only [hcond, ↓reduceIte] at hev ⊢; exact hev
              · simp only [hm1, ↓reduceIte] at hev ⊢
                by_cases hm2 : mode = 2
                · simp only [hm2, ↓reduceIte] at hev ⊢
                  by_cases hcond : 256 ≤ x.length ∧ (Nat.log2 x.length) % 3 = 2
                  · simp only [hcond, and_self, ↓reduceIte] at hev ⊢
                    cases hp : SATCertificate.parseUnary x with
                    | none => rw [hp] at hev; exact hev
                    | some p =>
                        rcases p with ⟨j, rest⟩
                        rw [hp] at hev
                        dsimp only at hev ⊢
                        split at hev
                        · rename_i hj
                          simp only [hj, ↓reduceIte]
                          split at hev
                          · rename_i hbud
                            have hbud2 : (PNP.CodedClockedFamily.enumerate j).2.1 *
                                (x.length + 1) ^ (PNP.CodedClockedFamily.enumerate j).2.2 +
                                x.length + 2 ≤ f₂ := by omega
                            simp only [hbud2, ↓reduceIte]
                            exact hev
                          · cases hev
                        · rename_i hj
                          simp only [hj, ↓reduceIte]; exact hev
                  · simp only [hcond, ↓reduceIte] at hev ⊢; exact hev
                · simp only [hm2, ↓reduceIte] at hev ⊢; exact hev

/-- Deterministic time class `DTIME(t)` over concrete `ClockedProg` machines (a deterministic
machine halts with `some (L x)` independently of the witness tape `w`). -/
def InDTIME (t : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : ClockedProg, ∀ (x w : Word), evalCProg p x w (t x.length) = some (L x)

/-- Nondeterministic time class `NTIME(t)` over concrete `ClockedProg` machines. -/
def InNTIME (t : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : ClockedProg, ∀ x : Word, L x = true ↔
    ∃ w : Word, w.length ≤ t x.length ∧ evalCProg p x w (t x.length) = some true

/-- Polynomial-degree deterministic time class `DTIME(O(n^k))`. -/
def InDTIMEPoly (k : Nat) (L : Lang) : Prop :=
  ∃ c : Nat, InDTIME (fun n => c * (n + 1) ^ k) L

/-- Polynomial-degree nondeterministic time class `NTIME(O(n^k))`. -/
def InNTIMEPoly (k : Nat) (L : Lang) : Prop :=
  ∃ c : Nat, InNTIME (fun n => c * (n + 1) ^ k) L

/-- Linear-exponential deterministic time class `E = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop :=
  ∃ c : Nat, InDTIME (fun n => 2 ^ (c * (n + 2))) L

/-- Monotonicity of `InDTIME` in the time bound. -/
theorem inDTIME_mono {t₁ t₂ : Nat → Nat} {L : Lang}
    (hle : ∀ n, t₁ n ≤ t₂ n) (h : InDTIME t₁ L) : InDTIME t₂ L := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, fun x w =>
    evalCProg_mono (t₁ x.length) p x w (t₂ x.length) (L x) (hle x.length) (hp x w)⟩

/-- Every `InDTIME t` language lies in `InNTIME t`. -/
theorem inDTIME_subset_inNTIME {t : Nat → Nat} {L : Lang} (h : InDTIME t L) :
    InNTIME t L := by
  rcases h with ⟨p, hp⟩
  refine ⟨p, fun x => ?_⟩
  constructor
  · intro hLx
    exact ⟨[], Nat.zero_le _, by rw [hp x [], hLx]⟩
  · rintro ⟨w, _, hacc⟩
    rw [hp x w] at hacc
    exact Option.some.inj hacc

/-- Every `InDTIMEPoly k` language lies in `InNTIMEPoly k`. -/
theorem inDTIMEPoly_subset_inNTIMEPoly {k : Nat} {L : Lang} (h : InDTIMEPoly k L) :
    InNTIMEPoly k L := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, inDTIME_subset_inNTIME hc⟩

/-- Every `InP` language lies in `InDTIMEPoly k` for some polynomial degree `k`. -/
theorem inP_implies_exists_inDTIMEPoly {L : Lang} (hL : InP L) :
    ∃ k : Nat, InDTIMEPoly k L := by
  rcases hL with ⟨p, c, k, hp⟩
  refine ⟨k, c + 1, .wordExpr p.expr, fun x w => ?_⟩
  have hpos : (c + 1) * (x.length + 1) ^ k ≠ 0 :=
    Nat.ne_of_gt (Nat.mul_pos (Nat.succ_pos c) (Nat.pow_pos (Nat.succ_pos _)))
  have hle : c * (x.length + 1) ^ k ≤ (c + 1) * (x.length + 1) ^ k :=
    Nat.mul_le_mul_right _ (Nat.le_succ c)
  have hx := evalWordProg_mono hle (hp x)
  unfold evalWordProg at hx
  rcases Option.map_eq_some_iff.mp hx with ⟨⟨v, r⟩, hev, hEq⟩
  dsimp only at hEq
  unfold evalCProg
  simp only [hpos, ↓reduceIte, hev, hEq]
  rfl

/-- Every `InP` language lies in `InE = DTIME(2^{O(n)})`. -/
theorem inP_subset_inE {L : Lang} (hL : InP L) : InE L := by
  obtain ⟨k, c, hDT⟩ := inP_implies_exists_inDTIMEPoly hL
  refine ⟨c + k + 2, inDTIME_mono (fun n => ?_) hDT⟩
  have hc : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
  have hn1 : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have hpk : (n + 1) ^ k ≤ 2 ^ (k * (n + 1)) := by
    calc (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k := Nat.pow_le_pow_left hn1 k
      _ = 2 ^ ((n + 1) * k) := (Nat.pow_mul 2 (n + 1) k).symm
      _ = 2 ^ (k * (n + 1)) := by rw [Nat.mul_comm]
  have hmul : c * (n + 1) ^ k ≤ 2 ^ (c + k * (n + 1)) := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hc hpk
  refine Nat.le_trans hmul (Nat.pow_le_pow_right (by omega) ?_)
  nlinarith

/-! ## Section 3: Exact `i.o.`, `ro-`, and `a.e.` Simulation Framework and Lattice Laws -/

/-- `M` agrees with `L` on every binary word of exact length `m`. -/
def SimulatesOnLen (M L : Lang) (m : Nat) : Prop :=
  ∀ x : Word, x.length = m → M x = L x

/-- `M` agrees with `L` on every input length in the closed interval `[a, b]`. -/
def SimulatesOnWindow (M L : Lang) (a b : Nat) : Prop :=
  ∀ m : Nat, a ≤ m → m ≤ b → SimulatesOnLen M L m

/-- A set of input lengths `S : Nat → Prop` is log-dense (contains arbitrarily large polynomial
stretches `[n, n^k]`), the exact Fortnow–Santhanam (2011) window quantifier for `ro-𝒞`. -/
def IsLogDenseLenSet (S : Nat → Prop) : Prop :=
  ∀ k N : Nat, ∃ n ≥ N, ∀ m : Nat, n ≤ m → m ≤ n ^ k → S m

/-- Infinitely-often simulation class `i.o.-𝒞`: some `M ∈ 𝒞` agrees with `L` on infinitely many
input lengths. -/
def InIOClass (𝒞 : Lang → Prop) (L : Lang) : Prop :=
  ∃ M : Lang, 𝒞 M ∧ ∀ N : Nat, ∃ n ≥ N, SimulatesOnLen M L n

/-- Robustly-often simulation class `ro-𝒞` (Fortnow–Santhanam 2011): some `M ∈ 𝒞` agrees with `L`
on arbitrarily large polynomial length windows `[n, n^k]`. -/
def InRobustClass (𝒞 : Lang → Prop) (L : Lang) : Prop :=
  ∃ M : Lang, 𝒞 M ∧ IsLogDenseLenSet (SimulatesOnLen M L)

/-- Slice-wise robust polynomial-size circuits `ro-(P/poly)`: fixed polynomial circuit size
`c * (m + 1)^k` succeeds across arbitrarily large polynomial windows `[n, n^d]`. -/
def InRobustPPoly (L : Lang) : Prop :=
  ∃ c k : Nat, IsLogDenseLenSet (fun m => HasCircuitOfBitSize L m (c * (m + 1) ^ k))

/-- Almost-everywhere (`a.e.`) hardness / strong significant separation of `L` from `𝒞`: every
machine `M ∈ 𝒞` fails on at least one input of every sufficiently large length `n ≥ N`. -/
def SignificantSep (𝒞 : Lang → Prop) (L : Lang) : Prop :=
  ∀ M : Lang, 𝒞 M → ∃ N : Nat, ∀ n ≥ N, ∃ x : Word, x.length = n ∧ M x ≠ L x

/-- Robust non-simulation (`L ∉ ro-𝒞`): every `M ∈ 𝒞` has a polynomial stretch exponent `k`
and threshold `N` such that every window `[n, n^k]` (`n ≥ N`) contains an error of `M`. -/
def RobustNonSim (𝒞 : Lang → Prop) (L : Lang) : Prop :=
  ¬ InRobustClass 𝒞 L

/-- Exact inclusion `𝒞 ⊆ ro-𝒞`. -/
theorem class_subset_ro {𝒞 : Lang → Prop} {L : Lang} (h : 𝒞 L) :
    InRobustClass 𝒞 L :=
  ⟨L, h, fun _ N => ⟨N, Nat.le_refl N, fun _ _ _ _ _ => rfl⟩⟩

/-- Exact inclusion `ro-𝒞 ⊆ i.o.-𝒞`. -/
theorem ro_subset_io {𝒞 : Lang → Prop} {L : Lang} (h : InRobustClass 𝒞 L) :
    InIOClass 𝒞 L := by
  rcases h with ⟨M, hM, hwin⟩
  refine ⟨M, hM, fun N => ?_⟩
  obtain ⟨n, hn, hagree⟩ := hwin 1 N
  exact ⟨n, hn, hagree n (Nat.le_refl n) (by rw [Nat.pow_one])⟩

/-- Exact inclusion `𝒞 ⊆ i.o.-𝒞`. -/
theorem class_subset_io {𝒞 : Lang → Prop} {L : Lang} (h : 𝒞 L) :
    InIOClass 𝒞 L :=
  ro_subset_io (class_subset_ro h)

/-- Monotonicity of `InRobustClass` in the base complexity class. -/
theorem inRobustClass_mono {𝒞₁ 𝒞₂ : Lang → Prop} {L : Lang}
    (hsub : ∀ M, 𝒞₁ M → 𝒞₂ M) (h : InRobustClass 𝒞₁ L) :
    InRobustClass 𝒞₂ L := by
  rcases h with ⟨M, hM, hwin⟩
  exact ⟨M, hsub M hM, hwin⟩

/-- Monotonicity of `InIOClass` in the base complexity class. -/
theorem inIOClass_mono {𝒞₁ 𝒞₂ : Lang → Prop} {L : Lang}
    (hsub : ∀ M, 𝒞₁ M → 𝒞₂ M) (h : InIOClass 𝒞₁ L) :
    InIOClass 𝒞₂ L := by
  rcases h with ⟨M, hM, hio⟩
  exact ⟨M, hsub M hM, hio⟩

/-- Complement closure of `InRobustClass`: if `𝒞` is closed under complement, so is `ro-𝒞`. -/
theorem inRobustClass_compl {𝒞 : Lang → Prop} {L : Lang}
    (hcompl : ∀ M, 𝒞 M → 𝒞 (complLang M)) (h : InRobustClass 𝒞 L) :
    InRobustClass 𝒞 (complLang L) := by
  rcases h with ⟨M, hM, hwin⟩
  refine ⟨complLang M, hcompl M hM, fun k N => ?_⟩
  obtain ⟨n, hn, hagree⟩ := hwin k N
  exact ⟨n, hn, fun m hm1 hm2 x hx => by simp [complLang, hagree m hm1 hm2 x hx]⟩

/-- Polynomial upper-bound helper: for `n ≥ max 2 (c * 2^d)`, `c * (n + 1)^d ≤ n^(d + 2)`. -/
theorem poly_le_pow_window (c d n : Nat) (hn2 : 2 ≤ n) (hnc : c * 2 ^ d ≤ n) :
    c * (n + 1) ^ d ≤ n ^ (d + 2) := by
  have h1 : (n + 1) ^ d ≤ (2 * n) ^ d := Nat.pow_le_pow_left (by omega) d
  rw [Nat.mul_pow] at h1
  have h2 : c * (n + 1) ^ d ≤ (c * 2 ^ d) * n ^ d := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c h1
  have h3 : (c * 2 ^ d) * n ^ d ≤ n * n ^ d := Nat.mul_le_mul_right _ hnc
  have h4 : n * n ^ d = n ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have h5 : n ^ (d + 1) ≤ n ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Equivalent characterization of `InRobustClass` using arbitrary polynomial upper bounds
`c * (n + 1)^d` instead of pure monomials `n^k`. -/
theorem inRobustClass_iff_polyWindow (𝒞 : Lang → Prop) (L : Lang) :
    InRobustClass 𝒞 L ↔
      ∃ M : Lang, 𝒞 M ∧ ∀ c d N : Nat, ∃ n ≥ N, SimulatesOnWindow M L n (c * (n + 1) ^ d) := by
  constructor
  · rintro ⟨M, hM, hwin⟩
    refine ⟨M, hM, fun c d N => ?_⟩
    obtain ⟨n, hn, hagree⟩ := hwin (d + 2) (max N (max 2 (c * 2 ^ d)))
    have hnN : N ≤ n := le_trans (le_max_left _ _) hn
    have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hnc : c * 2 ^ d ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have hpoly : c * (n + 1) ^ d ≤ n ^ (d + 2) := poly_le_pow_window c d n hn2 hnc
    exact ⟨n, hnN, fun m hm1 hm2 => hagree m hm1 (le_trans hm2 hpoly)⟩
  · rintro ⟨M, hM, hpoly⟩
    refine ⟨M, hM, fun k N => ?_⟩
    obtain ⟨n, hn, hagree⟩ := hpoly 1 k N
    have hle : n ^ k ≤ 1 * (n + 1) ^ k := by
      rw [Nat.one_mul]; exact Nat.pow_le_pow_left (Nat.le_succ n) k
    exact ⟨n, hn, fun m hm1 hm2 => hagree m hm1 (le_trans hm2 hle)⟩

/-- Exact duality between `a.e.`-hardness (`SignificantSep`) and non-membership in `i.o.-𝒞`. -/
theorem significantSep_iff_not_inIOClass (𝒞 : Lang → Prop) (L : Lang) :
    SignificantSep 𝒞 L ↔ ¬ InIOClass 𝒞 L := by
  constructor
  · rintro hsep ⟨M, hM, hio⟩
    obtain ⟨N, hN⟩ := hsep M hM
    obtain ⟨n, hn, hagree⟩ := hio N
    obtain ⟨x, hx, hne⟩ := hN n hn
    exact hne (hagree x hx)
  · intro hnot M hM
    by_contra h
    push Not at h
    apply hnot
    refine ⟨M, hM, fun N => ?_⟩
    obtain ⟨n, hn, hall⟩ := h N
    exact ⟨n, hn, hall⟩

/-- Exact class-level `a.e.` separation duality: `𝒜 ⊄ i.o.-ℬ ↔ ∃ L ∈ 𝒜, SignificantSep ℬ L`. -/
theorem not_subset_io_iff_exists_significantSep (𝒜 ℬ : Lang → Prop) :
    (¬ ∀ L : Lang, 𝒜 L → InIOClass ℬ L) ↔ ∃ L : Lang, 𝒜 L ∧ SignificantSep ℬ L := by
  constructor
  · intro h
    by_contra hnone
    push Not at hnone
    apply h
    intro L hAL
    have hnotSep := hnone L hAL
    rw [significantSep_iff_not_inIOClass] at hnotSep
    exact Classical.not_not.mp hnotSep
  · rintro ⟨L, hAL, hsep⟩ hall
    exact (significantSep_iff_not_inIOClass ℬ L).mp hsep (hall L hAL)

/-- `a.e.`-hardness (`SignificantSep`) strictly implies robust non-simulation (`¬ InRobustClass`). -/
theorem significantSep_implies_robustNonSim {𝒞 : Lang → Prop} {L : Lang}
    (h : SignificantSep 𝒞 L) : RobustNonSim 𝒞 L :=
  fun hro => (significantSep_iff_not_inIOClass 𝒞 L).mp h (ro_subset_io hro)

/-- Exact quantifier characterization of `RobustNonSim 𝒞 L` (`L ∉ ro-𝒞`): every `M ∈ 𝒞` fails on
at least one length inside every window `[n, n^k]` above some threshold `N`. -/
theorem robustNonSim_iff_windowRefutation (𝒞 : Lang → Prop) (L : Lang) :
    RobustNonSim 𝒞 L ↔
      ∀ M : Lang, 𝒞 M → ∃ k N : Nat, ∀ n ≥ N,
        ∃ m : Nat, n ≤ m ∧ m ≤ n ^ k ∧ ∃ x : Word, x.length = m ∧ M x ≠ L x := by
  unfold RobustNonSim InRobustClass IsLogDenseLenSet SimulatesOnLen
  push Not
  rfl

/-- Constant-`false` pure `n`-input circuit of linear bit-length `≤ 3 * (n + 1)`. -/
def constFalseCircuit (n : Nat) : PNP.OracleCircuit.Circuit :=
  ⟨n, [.falsum], 0⟩

private theorem constFalseCircuit_computes (n : Nat) :
    ComputesSlice (constFalseCircuit n) alwaysFalseLang n := by
  refine ⟨⟨by simp [constFalseCircuit], fun i => ?_⟩, rfl, fun z _ => rfl⟩
  have hi0 : i.val = 0 := by have := i.isLt; simp [constFalseCircuit] at this; omega
  simp [constFalseCircuit, hi0, PNP.OracleCircuit.Gate.valid]

private theorem constFalseCircuit_encode_length (n : Nat) :
    (PNP.OracleCircuit.encode (constFalseCircuit n)).length ≤ 3 * (n + 1) + 10 := by
  have h1 : (PNP.OracleCircuit.encode (constFalseCircuit n)).length = n + 7 := by
    simp [constFalseCircuit, PNP.OracleCircuit.encode, PNP.OracleCircuit.encodeGates,
      PNP.OracleCircuit.encodeGate, PNP.OracleCircuit.unary_length]
  omega

/-- Exact equivalence between class-level `InRobustClass InPPoly L` and slice-wise
`InRobustPPoly L`. -/
theorem inRobustClass_inPPoly_iff_inRobustPPoly (L : Lang) :
    InRobustClass InPPoly L ↔ InRobustPPoly L := by
  constructor
  · rintro ⟨M, ⟨c, k, hM⟩, hwin⟩
    refine ⟨c, k, fun d N => ?_⟩
    obtain ⟨n, hn, hagree⟩ := hwin d N
    refine ⟨n, hn, fun m hm1 hm2 => ?_⟩
    obtain ⟨C, hCsize, hCwf, hCvar, hCeval⟩ := hM m
    exact ⟨C, hCsize, hCwf, hCvar, fun z hz => (hCeval z hz).trans (hagree m hm1 hm2 z hz)⟩
  · rintro ⟨c, k, hwin⟩
    let S : Nat → Prop := fun m => HasCircuitOfBitSize L m (c * (m + 1) ^ k)
    classical
    let M : Lang := fun x => if S x.length then L x else false
    refine ⟨M, ⟨c + 13, max k 1, fun m => ?_⟩, fun d N => ?_⟩
    · by_cases hSm : S m
      · have ⟨C, hCsize, hCwf, hCvar, hCeval⟩ := hSm
        have hpow : (m + 1) ^ k ≤ (m + 1) ^ max k 1 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
        refine ⟨C, ?_, hCwf, hCvar, fun z hz => ?_⟩
        · calc (PNP.OracleCircuit.encode C).length
              ≤ c * (m + 1) ^ k := hCsize
            _ ≤ c * (m + 1) ^ max k 1 := Nat.mul_le_mul_left c hpow
            _ ≤ (c + 13) * (m + 1) ^ max k 1 := Nat.mul_le_mul_right _ (by omega)
        · rw [hCeval z hz]; simp only [M, hz, hSm, ↓reduceIte]
      · refine ⟨constFalseCircuit m, ?_, (constFalseCircuit_computes m).1,
          (constFalseCircuit_computes m).2.1, fun z hz => ?_⟩
        · have hle := constFalseCircuit_encode_length m
          have h1 : m + 1 ≤ (m + 1) ^ max k 1 := by
            simpa only [Nat.pow_one] using Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right k 1)
          have h2 : 1 ≤ (m + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
          rw [Nat.add_mul]
          omega
        · rw [(constFalseCircuit_computes m).2.2 z hz]
          simp only [M, hz, hSm, ↓reduceIte, alwaysFalseLang]
    · obtain ⟨n, hn, hS⟩ := hwin d N
      exact ⟨n, hn, fun m hm1 hm2 x hx => by
        have hSm : S m := hS m hm1 hm2
        simp only [M, hx, hSm, ↓reduceIte]⟩

/-- Polynomial-time length-nondecreasing (padding) many-one reduction `A ≤_{m,pad}^p B`. -/
def PolyPadRed (A B : Lang) : Prop :=
  ∃ (f : Word → Word) (c d : Nat),
    PolyWordFn f ∧ (∀ x : Word, A x = B (f x)) ∧
    (∀ x : Word, x.length ≤ (f x).length) ∧
    (∀ x : Word, (f x).length ≤ c * (x.length + 1) ^ d)

/-- Polynomial-time polynomially honest many-one reduction `A ≤_{m,hon}^p B`. -/
def PolyHonestRed (A B : Lang) : Prop :=
  ∃ (f : Word → Word) (c₁ k₁ c₂ k₂ : Nat),
    PolyWordFn f ∧ (∀ x : Word, A x = B (f x)) ∧
    (∀ x : Word, x.length ≤ c₁ * ((f x).length + 1) ^ k₁) ∧
    (∀ x : Word, (f x).length ≤ c₂ * (x.length + 1) ^ k₂)

/-- Every `PolyPadRed` is a `PolyHonestRed`. -/
theorem polyPadRed_implies_polyHonestRed {A B : Lang} (h : PolyPadRed A B) :
    PolyHonestRed A B := by
  rcases h with ⟨f, c, d, hf, hcorr, hlo, hhi⟩
  exact ⟨f, 1, 1, c, d, hf, hcorr, fun x => by
    rw [Nat.one_mul, Nat.pow_one]; have := hlo x; omega, hhi⟩

/-- Downward closure of `ro-𝒞` under `PolyPadRed` whenever `𝒞` is closed under `PolyWordFn`
precomposition. -/
theorem inRobustClass_closed_polyPadRed {𝒞 : Lang → Prop} {A B : Lang}
    (hpre : ∀ M f, 𝒞 M → PolyWordFn f → 𝒞 (fun x => M (f x)))
    (hred : PolyPadRed A B) (hB : InRobustClass 𝒞 B) :
    InRobustClass 𝒞 A := by
  rcases hred with ⟨f, c, d, hf, hcorr, hlo, hhi⟩
  rcases hB with ⟨M, hM, hwin⟩
  refine ⟨fun x => M (f x), hpre M f hM hf, fun k N => ?_⟩
  let K := k * d + 2
  let N' := max N (max 2 (c * 2 ^ d))
  obtain ⟨n, hn, hagree⟩ := hwin K N'
  have hnN : N ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnc : c * 2 ^ d ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  refine ⟨n, hnN, fun m hm1 hm2 x hx => ?_⟩
  rw [hcorr x]
  have hflo : n ≤ (f x).length := le_trans hm1 (hx ▸ hlo x)
  have hfhi : (f x).length ≤ n ^ K := by
    have h1 : (f x).length ≤ c * (n ^ k + 1) ^ d := by
      have hfx := hhi x; rw [hx] at hfx
      exact le_trans hfx (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))
    have hnk1 : 1 ≤ n ^ k := Nat.one_le_pow k n (by omega)
    have h2 : (n ^ k + 1) ^ d ≤ (2 * n ^ k) ^ d := Nat.pow_le_pow_left (by omega) d
    rw [Nat.mul_pow, ← Nat.pow_mul] at h2
    have h3 : c * (n ^ k + 1) ^ d ≤ (c * 2 ^ d) * n ^ (k * d) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c h2
    have h4 : (c * 2 ^ d) * n ^ (k * d) ≤ n * n ^ (k * d) := Nat.mul_le_mul_right _ hnc
    have h5 : n * n ^ (k * d) = n ^ (k * d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    have h6 : n ^ (k * d + 1) ≤ n ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact hagree (f x).length hflo hfhi (f x) rfl

/-- Downward closure of `ro-𝒞` under arbitrary polynomially honest reductions `PolyHonestRed`
whenever `𝒞` is closed under `PolyWordFn` precomposition. -/
theorem inRobustClass_closed_polyHonestRed {𝒞 : Lang → Prop} {A B : Lang}
    (hpre : ∀ M f, 𝒞 M → PolyWordFn f → 𝒞 (fun x => M (f x)))
    (hred : PolyHonestRed A B) (hB : InRobustClass 𝒞 B) :
    InRobustClass 𝒞 A := by
  rcases hred with ⟨f, c₁, k₁, c₂, k₂, hf, hcorr, hlo, hhi⟩
  rcases hB with ⟨M, hM, hwin⟩
  refine ⟨fun x => M (f x), hpre M f hM hf, fun k N => ?_⟩
  let deg₁ := k₁ + 2
  let K := (deg₁ * k) * k₂ + 2
  let M0 := max N (max 2 (max (c₁ * 2 ^ k₁ + 2) (c₂ * 2 ^ k₂ + 2)))
  obtain ⟨m₀, hm₀, hagree⟩ := hwin K M0
  have hm₀N : N ≤ m₀ := le_trans (le_max_left _ _) hm₀
  have hm₀2 : 2 ≤ m₀ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm₀
  have hm₀c1 : c₁ * 2 ^ k₁ + 2 ≤ m₀ :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm₀
  have hm₀c2 : c₂ * 2 ^ k₂ + 2 ≤ m₀ :=
    le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hm₀
  let n := m₀ ^ deg₁
  have hm₀_le_n : m₀ ≤ n := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0 < m₀) (by omega : 1 ≤ deg₁)
  have hbound₁ : c₁ * (m₀ + 1) ^ k₁ < n := by
    have h1 := poly_le_pow_window c₁ k₁ m₀ hm₀2 (by omega)
    have h2 : c₁ * (m₀ + 1) ^ k₁ ≤ (c₁ * 2 ^ k₁) * m₀ ^ k₁ := by
      have hp : (m₀ + 1) ^ k₁ ≤ (2 * m₀) ^ k₁ := Nat.pow_le_pow_left (by omega) k₁
      rw [Nat.mul_pow] at hp; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c₁ hp
    have h3 : (c₁ * 2 ^ k₁) * m₀ ^ k₁ < m₀ * m₀ ^ k₁ :=
      Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
    have h4 : m₀ * m₀ ^ k₁ ≤ m₀ ^ deg₁ := by
      rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨n, le_trans hm₀N hm₀_le_n, fun m hm1 hm2 x hx => ?_⟩
  rw [hcorr x]
  have hflo : m₀ ≤ (f x).length := by
    by_contra hlt
    have hle : (f x).length + 1 ≤ m₀ := by omega
    have hxl := hlo x
    have hpow : ((f x).length + 1) ^ k₁ ≤ (m₀ + 1) ^ k₁ := Nat.pow_le_pow_left (by omega) k₁
    have hm1' : c₁ * ((f x).length + 1) ^ k₁ ≤ c₁ * (m₀ + 1) ^ k₁ := Nat.mul_le_mul_left c₁ hpow
    omega
  have hfhi : (f x).length ≤ m₀ ^ K := by
    have hfx := hhi x; rw [hx] at hfx
    have hnk : n ^ k = m₀ ^ (deg₁ * k) := (Nat.pow_mul m₀ deg₁ k).symm
    have h1 : (f x).length ≤ c₂ * (m₀ ^ (deg₁ * k) + 1) ^ k₂ :=
      le_trans hfx (Nat.mul_le_mul_left c₂ (Nat.pow_le_pow_left (by omega) k₂))
    have hp1 : 1 ≤ m₀ ^ (deg₁ * k) := Nat.one_le_pow _ m₀ (by omega)
    have h2 : (m₀ ^ (deg₁ * k) + 1) ^ k₂ ≤ (2 * m₀ ^ (deg₁ * k)) ^ k₂ :=
      Nat.pow_le_pow_left (by omega) k₂
    rw [Nat.mul_pow, ← Nat.pow_mul] at h2
    have h3 : c₂ * (m₀ ^ (deg₁ * k) + 1) ^ k₂ ≤ (c₂ * 2 ^ k₂) * m₀ ^ (deg₁ * k * k₂) := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left c₂ h2
    have h4 : (c₂ * 2 ^ k₂) * m₀ ^ (deg₁ * k * k₂) ≤ m₀ * m₀ ^ (deg₁ * k * k₂) :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : m₀ * m₀ ^ (deg₁ * k * k₂) = m₀ ^ (deg₁ * k * k₂ + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have h6 : m₀ ^ (deg₁ * k * k₂ + 1) ≤ m₀ ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  exact hagree (f x).length hflo hfhi (f x) rfl

end PNP.FS11RobustAndAlmostEverywhereModelCore
