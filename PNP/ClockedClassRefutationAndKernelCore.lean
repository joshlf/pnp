/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.MW18NQPNotInACC0AndCircuitSATCore
import PNP.ChenWilliams19PCPPTighteningAndSumApproxCore
import PNP.AlmostEverywhereAC0THRLowerBoundCore
import PNP.Fortune79CoSparseImpliesPEqNPTheorem
import PNP.AaronsonDruckerMajorityCertQMAPoly
import PNP.Hema87StrongExpHierCore
import PNP.PolyTimeTransducerBridge
import PNP.WilliamsBinaryInstantiationCore
import PNP.BinaryCrossingLowerBound
import PNP.BFP05RandomizedAndPromiseModelCore

/-!
# Formal Refutations of Unclocked Complexity Carriers and Shared `Type 0` Clocked Kernel

This module provides additive soundness refutations of five unclocked complexity-class interfaces
together with a unified `Type 0`, countable/entropy-bounded clocked carrier kernel grounded strictly
in concrete `BinaryMachine`, `OracleProg`, and `TapeATM` primitives:

1. **Additive Refutations of Unclocked Live Carriers (`Section 1`):**
   - `MW18` (`doi:10.1145/3188745.3188910`, `doi:10.1137/18m1195887`): proves
     `mw18_unclocked_inNTIME_collapses_all` (`∀ t L, InNTIME t L`),
     `mw18_nTimeHierarchyGap_isEmpty`, and `mw18_algorithmicLBSystem_isEmpty`.
   - `CW19` (`doi:10.4230/LIPIcs.CCC.2019.19`): proves `cw19_pcppLBSystem_isEmpty` and
     `cw19_sumApproxLBSystem_isEmpty`.
   - `CLW20` (`doi:10.1109/focs46700.2020.00009`): proves `clw20_unclocked_inENP_collapses_all` and
     `clw20_unclocked_pnpMxWitness_collapses_all`.
   - `Fortune79` (`doi:10.1137/0208034`): proves `fortune79_unclocked_polyManyOneRed_collapses`,
     `fortune79_every_nonconstant_lang_is_np_hard_and_conp_hard`, and
     `fortune79_every_world_collapses_to_p_eq_np` via the 1-element sparse singleton
     `singletonNilLang x := decide (x = [])`.
   - `Aaronson–Drucker` (`doi:10.1109/ccc.2006.36`, `doi:10.1137/110856939`): proves
     `ad_unclocked_inPSPACEPoly_collapses_all`.

2. **Shared `Type 0` Clocked Carrier Kernel (`Section 2`):**
   - `ClockedNDVerifier`, `InClockedNTIME`, `InClockedNP`, `InClockedNQP`, `InClockedNEXP`,
     `ClockedHasEasyWitnesses`, and `ClockedNTimeHierarchyGap` over `BinaryMachine.evalCode` and
     `bmPairWord`, with prefix locality and eventual monotonicity (`InClockedNP ⊆ InClockedNQP ⊆
     InClockedNEXP`).
   - `ClockedENPWitness`, `InClockedENP`, `ClockedPNPMxWitness`, and `InClockedPNP` over
     `Hema87StrongExpHierCore.OracleProg` and `InClockedNP`.
   - `ClockedPolyManyOneRed` and `ClockedPolyManyOneReduces` over `HeytingFPBinaryBridge.BMPolyTimeFn`,
     with closure laws on `(InBM_P, InBM_NP, InBM_coNP)`.
   - `CanonicalTapeATM` and `InClockedPSPACEPoly` over `CKSAlternatingTMCore.TapeATM (Fin q) (Fin γ)`
     and `BFP05RandomizedAndPromiseModelCore.pairWord`, together with `tapeATM_transport_equiv` and
     `pspace_subset_inClockedPSPACEPoly`.

3. **Inhabitedness, Countable Cantor Anti-Collapse, and Shannon Advice-Entropy Anti-Collapse
   (`Section 3`):**
   - Explicit inhabitedness witnesses on constant and singleton languages for every clocked class.
   - Universal Cantor diagonal anti-collapse yielding `∃ L, ¬ InClockedNEXP L`,
     `∃ L, ¬ InClockedENP L`, `∃ L, ¬ InBM_P L`, and `∃ L, ¬ InBM_NP L`.
   - Demonstration that `InClockedPSPACEPoly` is uncountable (contains every length-only language
     `fun x => f x.length`), paired with exact Shannon advice-entropy counting at disjoint input
     lengths (`2^{n^k + k + 1} < 2^{2^n}`) proving `∃ L, ¬ InClockedPSPACEPoly L`.
-/

set_option autoImplicit false

namespace PNP.ClockedClassRefutationAndKernelCore

open PNP.BinaryMachine
open PNP.MW18EasyWitnessForNPAndNQPCore
open PNP.MW18NQPNotInACC0AndCircuitSATCore
open PNP.ChenWilliams19PCPPTighteningAndSumApproxCore
open PNP.AlmostEverywhereAC0THRLowerBoundCore
open PNP.Fortune79
open PNP.AaronsonDruckerMajorityCertQMAPoly
open PNP.CKSAlternatingTMCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.Hema87
open PNP.Williams14SymmetricRankCoppersmithEval
open PNP.HeytingFPBinaryBridge
open PNP.WilliamsBinaryInstantiation

/-- Binary word alias (`List Bool`) shared across the clocked carrier kernel. -/
abbrev Word := List Bool

/-! ## Section 1: Formal Additive Refutations of Unclocked Live Carriers -/

section UnclockedRefutations

/-- **Refutation of unclocked `MW18.InNTIME`:** because `MW18.NDVerifier.check` is an unconstrained
Boolean function independent of `timeBound`, every language `L : Word → Bool` lies in
`MW18.InNTIME t` for every time bound `t : Nat → Nat`. -/
theorem mw18_unclocked_inNTIME_collapses_all (t : Nat → Nat) (L : Word → Bool) :
    PNP.MW18EasyWitnessForNPAndNQPCore.InNTIME t L := by
  refine ⟨{ witnessLen := fun _ => 0, timeBound := fun _ => 0, check := fun x _ => L x },
    fun x => ⟨fun h => ⟨[], rfl, h⟩, fun ⟨_, _, h⟩ => h⟩,
    0, fun _ _ => ⟨Nat.zero_le _, Nat.zero_le _⟩⟩

/-- Immediate corollary: unclocked `MW18.InNP` collapses to all binary languages. -/
theorem mw18_unclocked_inNP_collapses_all (L : Word → Bool) :
    PNP.MW18EasyWitnessForNPAndNQPCore.InNP L :=
  ⟨0, 0, mw18_unclocked_inNTIME_collapses_all (polyBound 0 0) L⟩

/-- Immediate corollary: unclocked `MW18.InNQP` collapses to all binary languages. -/
theorem mw18_unclocked_inNQP_collapses_all (L : Word → Bool) :
    PNP.MW18EasyWitnessForNPAndNQPCore.InNQP L :=
  ⟨0, mw18_unclocked_inNTIME_collapses_all (quasipolyBound 0) L⟩

/-- Immediate corollary: unclocked `MW18.InNEXP` collapses to all binary languages. -/
theorem mw18_unclocked_inNEXP_collapses_all (L : Word → Bool) :
    PNP.MW18EasyWitnessForNPAndNQPCore.InNEXP L :=
  ⟨0, mw18_unclocked_inNTIME_collapses_all (expBound 0) L⟩

/-- **Uninhabitability of unclocked `MW18.NTimeHierarchyGap`:** no pair of time bounds `(tSmall,
tBig)` can separate unclocked `MW18.InNTIME`. -/
theorem mw18_nTimeHierarchyGap_isEmpty (tSmall tBig : Nat → Nat) :
    IsEmpty (PNP.MW18EasyWitnessForNPAndNQPCore.NTimeHierarchyGap tSmall tBig) :=
  ⟨fun g => g.not_in_small (mw18_unclocked_inNTIME_collapses_all tSmall g.sepLang)⟩

/-- **Uninhabitability of unclocked `MW18AlgorithmicLBSystem`:** every instance embeds an
uninhabitable `MW18.NTimeHierarchyGap`. -/
theorem mw18_algorithmicLBSystem_isEmpty
    (𝒞 : CircuitClass) (sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat) (w : Nat) :
    IsEmpty (MW18AlgorithmicLBSystem 𝒞 sCirc sCAPP tCAPP wSize tSmall tBig w) :=
  ⟨fun sys => (mw18_nTimeHierarchyGap_isEmpty tSmall tBig).false sys.hier⟩

/-- **Uninhabitability of unclocked `CW19PCPPLBSystem`:** every instance embeds an uninhabitable
`MW18.NTimeHierarchyGap`. -/
theorem cw19_pcppLBSystem_isEmpty
    (𝒞 : CircuitClass) (q : TwoQueryGate)
    (sCirc sCAPP tCAPP wSize tSmall tBig : Nat → Nat) (w : Nat) :
    IsEmpty (CW19PCPPLBSystem 𝒞 q sCirc sCAPP tCAPP wSize tSmall tBig w) :=
  ⟨fun sys => (mw18_nTimeHierarchyGap_isEmpty tSmall tBig).false sys.hier⟩

/-- **Uninhabitability of unclocked `CW19SumApproxLBSystem`:** every instance embeds an
uninhabitable `MW18.NTimeHierarchyGap`. -/
theorem cw19_sumApproxLBSystem_isEmpty
    (m d : Nat) (sBound sCAPP rankBound timeBound wSize tSmall tBig : Nat → Nat)
    (w : Nat) (M : CoppersmithRectMMModel) :
    IsEmpty (CW19SumApproxLBSystem m d sBound sCAPP rankBound timeBound wSize tSmall tBig w M) :=
  ⟨fun sys => (mw18_nTimeHierarchyGap_isEmpty tSmall tBig).false sys.hier⟩

/-- **Refutation of unclocked `CLW20.InENP`:** because `ENPWitness.compute` is an unconstrained
function `(Word → Bool) → Word → Bool`, every language lies in `InENP`. -/
theorem clw20_unclocked_inENP_collapses_all (L : Word → Bool) :
    PNP.AlmostEverywhereAC0THRLowerBoundCore.InENP L :=
  ⟨{ expConst := 1
     expConst_pos := le_rfl
     oracleLang := fun _ => false
     oracle_in_np := mw18_unclocked_inNP_collapses_all (fun _ => false)
     compute := fun _ x => L x
     compute_eq := fun _ => rfl }⟩

/-- **Refutation of unclocked `CLW20.PNPMxWitness`:** every matrix-word generator `gen : Nat → Word`
is trivially witnessed by `PNPMxWitness gen`. -/
theorem clw20_unclocked_pnpMxWitness_collapses_all (gen : Nat → Word) :
    Nonempty (PNPMxWitness gen) :=
  ⟨{ polyDeg := 1
     polyDeg_pos := le_rfl
     oracleLang := fun _ => false
     oracle_in_np := mw18_unclocked_inNP_collapses_all (fun _ => false)
     compute := fun _ n => gen n
     compute_eq := fun _ => rfl }⟩

/-- **Refutation of unclocked `Fortune79.PolyManyOneReduces`:** every language `L₁` reduces in
claimed `timeBound = 1` to any non-constant language `L₂`. -/
theorem fortune79_unclocked_polyManyOneRed_collapses (L₁ L₂ : Word → Bool)
    (hY : ∃ y, L₂ y = true) (hN : ∃ z, L₂ z = false) :
    PolyManyOneReduces L₁ L₂ := by
  rcases hY with ⟨y, hy⟩
  rcases hN with ⟨z, hz⟩
  refine ⟨{
    map := fun x => if L₁ x then y else z
    lenBound := PolyBound.const (max y.length z.length)
    timeBound := PolyBound.const 1
    map_len_le := fun x => by
      rw [PolyBound.eval_const]
      cases L₁ x
      · exact Nat.le_max_right _ _
      · exact Nat.le_max_left _ _
    correct := fun x => by
      cases L₁ x <;> simp [hy, hz]
  }⟩

/-- Every non-constant language `S` is simultaneously `NP`-hard and `coNP`-hard inside every
unclocked `Fortune79ComplexityWorld`. -/
theorem fortune79_every_nonconstant_lang_is_np_hard_and_conp_hard
    (W : Fortune79ComplexityWorld) (S : Word → Bool)
    (hY : ∃ y, S y = true) (hN : ∃ z, S z = false) :
    W.NPHard S ∧ W.CoNPHard S :=
  ⟨fun L _ => fortune79_unclocked_polyManyOneRed_collapses L S hY hN,
   fun L _ => fortune79_unclocked_polyManyOneRed_collapses L S hY hN⟩

/-- Singleton language accepting solely the empty word `[]`. -/
def singletonNilLang (x : Word) : Bool :=
  decide (x = [])

/-- `singletonNilLang` accepts `[]` and rejects `[false]`. -/
theorem singletonNilLang_nonconstant :
    singletonNilLang [] = true ∧ singletonNilLang [false] = false := by
  decide

private theorem filter_singletonNil_length_le_one :
    ∀ xs : List Word, xs.Nodup → (xs.filter singletonNilLang).length ≤ 1
  | [], _ => Nat.zero_le 1
  | x :: xs, hnd => by
      have ⟨hxnot, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [List.filter_cons]
      cases hx : singletonNilLang x with
      | false => exact filter_singletonNil_length_le_one xs hnd'
      | true =>
          have hxnil : x = [] := by
            unfold singletonNilLang at hx
            exact of_decide_eq_true hx
          subst hxnil
          have hzero : xs.filter singletonNilLang = [] := by
            rw [List.filter_eq_nil_iff]
            intro y hy hyt
            have hynil : y = [] := of_decide_eq_true hyt
            exact hxnot (hynil ▸ hy)
          simp [hzero]

/-- `singletonNilLang` is `1`-sparse (`census singletonNilLang n ≤ 1` for every `n`). -/
theorem singletonNilLang_isPolySparse : IsPolySparse singletonNilLang := by
  refine ⟨PolyBound.const 1, fun n => ?_⟩
  rw [PolyBound.eval_const]
  unfold Fortune79.census
  exact filter_singletonNil_length_le_one (Fortune79.wordsUpTo n) (Fortune79.wordsUpTo_nodup n)

/-- **Total Collapse of Every Unclocked `Fortune79ComplexityWorld`:** applying
`fortune79_sparse_conp_hard_implies_p_eq_np` to the `1`-element sparse singleton
`singletonNilLang` proves that EVERY `W : Fortune79ComplexityWorld` unconditionally satisfies
`W.InP satWordCNF` and `W.InP = W.InNP = W.InCoNP` (no `P ≠ NP` world can inhabit
`Fortune79ComplexityWorld`). -/
theorem fortune79_every_world_collapses_to_p_eq_np (W : Fortune79ComplexityWorld) :
    W.InP satWordCNF ∧
    (∀ L : Word → Bool, W.InP L ↔ W.InNP L) ∧
    (∀ L : Word → Bool, W.InP L ↔ W.InCoNP L) := by
  have hHard : W.CoNPHard singletonNilLang :=
    (fortune79_every_nonconstant_lang_is_np_hard_and_conp_hard W singletonNilLang
      ⟨[], singletonNilLang_nonconstant.1⟩ ⟨[false], singletonNilLang_nonconstant.2⟩).2
  exact fortune79_sparse_conp_hard_implies_p_eq_np W singletonNilLang_isPolySparse hHard

/-- **Refutation of unclocked `AaronsonDruckerMajorityCertQMAPoly.InPSPACEPoly`:** because
`PSPACEPolySpectralEvaluator.score` is an unconstrained real function `Word → ℝ`, every language
`L : Word → Bool` lies in `InPSPACEPoly`. -/
theorem ad_unclocked_inPSPACEPoly_collapses_all (L : Word → Bool) :
    PNP.AaronsonDruckerMajorityCertQMAPoly.InPSPACEPoly L :=
  ⟨{ adviceBits := fun _ => 0
     advice_poly := ⟨0, fun _ => Nat.zero_le _⟩
     spaceQubits := fun _ => 0
     space_poly := ⟨0, fun _ => Nat.zero_le _⟩
     score := fun x => if L x then 1 else -1
     threshold := fun _ => 0
     decides := fun x => by
       cases L x <;> simp }⟩

end UnclockedRefutations

/-! ## Section 2: Shared `Type 0` Clocked Carrier Kernel -/

section ClockedNDKernel

/-- Strictly `Type 0`, uniform clocked nondeterministic verifier backed by a physical
`BinaryMachine.Program` Gödel code `code : Nat` and constant small-length slack `pad : Nat`,
halting on every self-delimiting `(x, y)` packet `bmPairWord x y` within `t |x| + pad` steps.
Carries zero unconstrained function fields and zero polymorphic type parameters. -/
structure ClockedNDVerifier (t : Nat → Nat) where
  -- Natural-number Gödel code of the underlying `BinaryMachine.Program`.
  code : Nat
  -- Constant additive step slack absorbing finitely many small input lengths.
  pad : Nat
  -- Total halting guarantee within `t |x| + pad` transitions on every `(x, y)` pair.
  halts : ∀ x y : Word,
    (BinaryMachine.evalCode code (bmPairWord x y) (t x.length + pad)).isSome = true

/-- Acceptance predicate of a `ClockedNDVerifier t` on input `x`. -/
def ClockedNDVerifier.accepts {t : Nat → Nat} (V : ClockedNDVerifier t) (x : Word) : Prop :=
  ∃ y : Word, y.length ≤ t x.length + V.pad ∧
    BinaryMachine.evalCode V.code (bmPairWord x y) (t x.length + V.pad) = some true

/-- `V` decides `L` iff `L x = true ↔ V.accepts x` for every input word `x`. -/
def ClockedNDVerifier.decides {t : Nat → Nat} (V : ClockedNDVerifier t) (L : Word → Bool) : Prop :=
  ∀ x : Word, L x = true ↔ V.accepts x

/-- Prefix locality on `bmPairWord`: within `T` transitions, `BinaryMachine.evalCode` inspects at
most `T` witness bits of `y` (since `encodeDelimX x` occupies `2 * |x| + 2 ≥ 2` cells). -/
theorem evalCode_bmPairWord_take (code : Nat) (x y : Word) (T : Nat) :
    BinaryMachine.evalCode code (bmPairWord x y) T =
      BinaryMachine.evalCode code (bmPairWord x (y.take T)) T := by
  unfold BinaryMachine.evalCode
  apply PNP.BinaryCrossingLowerBound.evaluate_eq_of_take_eq
  unfold bmPairWord
  rw [List.take_append, List.take_append, encodeDelimX_length, List.take_take]
  have hmin : min (T + 1 - (2 * x.length + 2)) T = T + 1 - (2 * x.length + 2) :=
    Nat.min_eq_left (by omega)
  rw [hmin]

/-- Witness-length truncation equivalence: `V.accepts x` is equivalent to existential acceptance
over arbitrary witness words `y : Word`. -/
theorem ClockedNDVerifier.accepts_iff_unbounded {t : Nat → Nat} (V : ClockedNDVerifier t)
    (x : Word) :
    V.accepts x ↔
      ∃ y : Word, BinaryMachine.evalCode V.code (bmPairWord x y) (t x.length + V.pad) = some true := by
  constructor
  · rintro ⟨y, _, hy⟩; exact ⟨y, hy⟩
  · rintro ⟨y, hy⟩
    refine ⟨y.take (t x.length + V.pad), List.length_take_le _ _, ?_⟩
    rwa [← evalCode_bmPairWord_take]

/-- Clocked nondeterministic time class `InClockedNTIME t`: languages decided by a uniform
`ClockedNDVerifier t`. -/
def InClockedNTIME (t : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ V : ClockedNDVerifier t, V.decides L

/-- Uniform clocked `NP = ⋃_{c, k} InClockedNTIME (polyBound c k)`. -/
def InClockedNP (L : Word → Bool) : Prop :=
  ∃ c k : Nat, InClockedNTIME (polyBound c k) L

/-- Uniform clocked `NQP = ⋃_k InClockedNTIME (quasipolyBound k)`. -/
def InClockedNQP (L : Word → Bool) : Prop :=
  ∃ k : Nat, InClockedNTIME (quasipolyBound k) L

/-- Uniform clocked `NEXP = ⋃_k InClockedNTIME (expBound k)`. -/
def InClockedNEXP (L : Word → Bool) : Prop :=
  ∃ k : Nat, InClockedNTIME (expBound k) L

private def maxUpTo (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => max (maxUpTo f n) (f n)

private theorem le_maxUpTo (f : Nat → Nat) : ∀ {n m : Nat}, m < n → f m ≤ maxUpTo f n
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, m, h => by
      simp only [maxUpTo]
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · exact le_trans (le_maxUpTo f hlt) (le_max_left _ _)
      · exact le_max_right _ _

/-- Fuel monotonicity helper for `BinaryMachine.evalCode`. -/
theorem evalCode_mono_fuel_eq {code : Nat} {x : Word} {t₁ t₂ : Nat} {b : Bool}
    (hle : t₁ ≤ t₂) (h : BinaryMachine.evalCode code x t₁ = some b) :
    BinaryMachine.evalCode code x t₂ = some b := by
  unfold BinaryMachine.evalCode at h ⊢
  rw [← PNP.ClockedAlternationCore.bmEvaluate_eq_evaluate] at h ⊢
  exact PNP.ClockedAlternationCore.bmEvaluate_mono_fuel hle h

/-- Eventual monotonicity of `InClockedNTIME`: if `t₁ n ≤ t₂ n` for all `n ≥ n₀`, then
`InClockedNTIME t₁ ⊆ InClockedNTIME t₂`. -/
theorem inClockedNTIME_mono_eventually {t₁ t₂ : Nat → Nat} {L : Word → Bool}
    (hdom : ∃ n₀ : Nat, ∀ n ≥ n₀, t₁ n ≤ t₂ n) (hL : InClockedNTIME t₁ L) :
    InClockedNTIME t₂ L := by
  obtain ⟨V, hdec⟩ := hL
  obtain ⟨n₀, hn₀⟩ := hdom
  let M := maxUpTo t₁ n₀
  have hle_all : ∀ n : Nat, t₁ n + V.pad ≤ t₂ n + (V.pad + M) := fun n => by
    by_cases hn : n < n₀
    · have h1 : t₁ n ≤ M := le_maxUpTo t₁ hn
      omega
    · have h2 : t₁ n ≤ t₂ n := hn₀ n (Nat.le_of_not_lt hn)
      omega
  have heval_eq : ∀ x y : Word,
      BinaryMachine.evalCode V.code (bmPairWord x y) (t₂ x.length + (V.pad + M)) =
        BinaryMachine.evalCode V.code (bmPairWord x y) (t₁ x.length + V.pad) := fun x y => by
    have hs := V.halts x y
    cases hb : BinaryMachine.evalCode V.code (bmPairWord x y) (t₁ x.length + V.pad) with
    | none => simp [hb] at hs
    | some b => exact evalCode_mono_fuel_eq (hle_all x.length) hb
  let V' : ClockedNDVerifier t₂ :=
    { code := V.code
      pad := V.pad + M
      halts := fun x y => by rw [heval_eq x y]; exact V.halts x y }
  refine ⟨V', fun x => ?_⟩
  rw [hdec x, V.accepts_iff_unbounded, V'.accepts_iff_unbounded]
  exact ⟨fun ⟨y, hy⟩ => ⟨y, by rw [heval_eq x y]; exact hy⟩,
         fun ⟨y, hy⟩ => ⟨y, by rw [← heval_eq x y]; exact hy⟩⟩

/-- Inclusion `InClockedNP ⊆ InClockedNQP`. -/
theorem inClockedNP_subset_inClockedNQP {L : Word → Bool} (hL : InClockedNP L) :
    InClockedNQP L := by
  obtain ⟨c, k, hNT⟩ := hL
  exact ⟨2, inClockedNTIME_mono_eventually (polyBound_le_quasipolyBound_eventually c k) hNT⟩

/-- Inclusion `InClockedNQP ⊆ InClockedNEXP`. -/
theorem inClockedNQP_subset_inClockedNEXP {L : Word → Bool} (hL : InClockedNQP L) :
    InClockedNEXP L := by
  obtain ⟨k, hNT⟩ := hL
  exact ⟨1, inClockedNTIME_mono_eventually (quasipolyBound_le_expBound_eventually k) hNT⟩

/-- Clocked Easy-Witness property (`ClockedHasEasyWitnesses V wSize`): every accepted input `x`
of `V : ClockedNDVerifier t` admits an accepted witness `y` of length `≤ t |x| + V.pad` whose
truth table is computed by a `B2Circuit` of size at most `wSize |x|`. -/
def ClockedHasEasyWitnesses {t : Nat → Nat} (V : ClockedNDVerifier t) (wSize : Nat → Nat) : Prop :=
  ∀ x : Word, V.accepts x →
    ∃ y : Word, y.length ≤ t x.length + V.pad ∧
      BinaryMachine.evalCode V.code (bmPairWord x y) (t x.length + V.pad) = some true ∧
      HasWitnessCircuitOfSize (wSize x.length) y

/-- Monotonicity of `ClockedHasEasyWitnesses` in the circuit size bound `wSize`. -/
theorem clockedHasEasyWitnesses_mono {t : Nat → Nat} {V : ClockedNDVerifier t}
    {w₁ w₂ : Nat → Nat} (h : ∀ n, w₁ n ≤ w₂ n) (hEasy : ClockedHasEasyWitnesses V w₁) :
    ClockedHasEasyWitnesses V w₂ := by
  intro x hacc
  obtain ⟨y, hlen, hev, hcirc⟩ := hEasy x hacc
  exact ⟨y, hlen, hev, hasWitnessCircuitOfSize_mono (h x.length) hcirc⟩

/-- **Clocked Nondeterministic Time Hierarchy Gap (`ClockedNTimeHierarchyGap tSmall tBig`):**
Packages a concrete separating language `sepLang ∈ InClockedNTIME tBig \ InClockedNTIME tSmall`. -/
structure ClockedNTimeHierarchyGap (tSmall tBig : Nat → Nat) where
  -- Separating language witnessing `InClockedNTIME tSmall ⊊ InClockedNTIME tBig`.
  sepLang : Word → Bool
  -- `sepLang` lies in `InClockedNTIME tBig`.
  in_big : InClockedNTIME tBig sepLang
  -- `sepLang` escapes `InClockedNTIME tSmall`.
  not_in_small : ¬ InClockedNTIME tSmall sepLang

end ClockedNDKernel

section ClockedOracleKernel

/-- Clocked exponential-time with an `InClockedNP` oracle (`ClockedENPWitness L`), grounded in
the countable syntactic oracle language `Hema87StrongExpHierCore.OracleProg` with explicit
uniform-over-all-oracles step bound `2 ^ (expConst * (|x| + 1))`. -/
structure ClockedENPWitness (L : Word → Bool) where
  -- Exponent constant `c ≥ 1` governing the `2 ^ (c * (n + 1))` step bound.
  expConst : Nat
  -- Positivity of `expConst`.
  expConst_pos : 1 ≤ expConst
  -- Concrete `NP` oracle language.
  oracleLang : Word → Bool
  -- Uniform clocked `NP` membership of `oracleLang`.
  oracle_in_np : InClockedNP oracleLang
  -- Syntactic countable oracle program.
  prog : OracleProg
  -- Uniform-over-all-oracles exponential step certificate.
  steps_le : ∀ (O : Word → Bool) (x : Word),
    (runProg O prog x).steps ≤ 2 ^ (expConst * (x.length + 1))
  -- Exact decision correctness with `oracleLang`.
  compute_eq : ∀ x : Word, wordToBool (runProg oracleLang prog x).val = L x

/-- Uniform clocked `E^{NP}` (`InClockedENP`). -/
def InClockedENP (L : Word → Bool) : Prop :=
  Nonempty (ClockedENPWitness L)

/-- Clocked polynomial-time `P^{NP}` generator (`ClockedPNPMxWitness gen`) over unary input `1^n`,
backed by `Hema87StrongExpHierCore.OracleProg` and `InClockedNP`. -/
structure ClockedPNPMxWitness (gen : Nat → Word) where
  -- Leading polynomial coefficient for step count.
  polyConst : Nat
  -- Polynomial degree `d ≥ 1`.
  polyDeg : Nat
  -- Non-zero degree witness.
  polyDeg_pos : 1 ≤ polyDeg
  -- Concrete `NP` oracle language.
  oracleLang : Word → Bool
  -- Uniform clocked `NP` membership of `oracleLang`.
  oracle_in_np : InClockedNP oracleLang
  -- Syntactic countable oracle program.
  prog : OracleProg
  -- Uniform-over-all-oracles polynomial step certificate on unary `1^n`.
  steps_le : ∀ (O : Word → Bool) (n : Nat),
    (runProg O prog (List.replicate n true)).steps ≤ polyConst * (n + 1) ^ polyDeg
  -- Exact output word correctness on unary `1^n`.
  compute_eq : ∀ n : Nat, (runProg oracleLang prog (List.replicate n true)).val = gen n

/-- Uniform clocked `P^{NP}` output-generator class (`InClockedPNP`). -/
def InClockedPNP (gen : Nat → Word) : Prop :=
  Nonempty (ClockedPNPMxWitness gen)

end ClockedOracleKernel

section ClockedReductionsAndBMClasses

/-- Clocked polynomial-time many-one reduction `L₁ ≤_m^p L₂` backed by a physical clocked
`BinaryMachine` transducer (`BMPolyTimeFn`), which automatically enforces polynomial output
length and transition bounds. -/
structure ClockedPolyManyOneRed (L₁ L₂ : Word → Bool) where
  -- Reduction map `Word → Word`.
  map : Word → Word
  -- Physical polynomial-time `BinaryMachine` transducer certificate.
  computable : BMPolyTimeFn map
  -- Exact many-one correctness: `L₁ x = L₂ (map x)`.
  correct : ∀ x : Word, L₁ x = L₂ (map x)

/-- Propositional existence of a clocked polynomial-time many-one reduction `L₁ ≤_m^p L₂`. -/
def ClockedPolyManyOneReduces (L₁ L₂ : Word → Bool) : Prop :=
  Nonempty (ClockedPolyManyOneRed L₁ L₂)

/-- Reflexivity of `ClockedPolyManyOneRed`. -/
def ClockedPolyManyOneRed.refl (L : Word → Bool) : ClockedPolyManyOneRed L L where
  map := id
  computable := bmPolyTimeFn_id
  correct := fun _ => rfl

/-- Transitivity of `ClockedPolyManyOneRed`. -/
def ClockedPolyManyOneRed.trans {L₁ L₂ L₃ : Word → Bool}
    (R₁ : ClockedPolyManyOneRed L₁ L₂) (R₂ : ClockedPolyManyOneRed L₂ L₃) :
    ClockedPolyManyOneRed L₁ L₃ where
  map := fun x => R₂.map (R₁.map x)
  computable := bmPolyTimeFn_comp R₂.computable R₁.computable
  correct := fun x => by rw [R₁.correct x, R₂.correct (R₁.map x)]

/-- Complement duality of `ClockedPolyManyOneRed`. -/
def ClockedPolyManyOneRed.compl {L₁ L₂ : Word → Bool}
    (R : ClockedPolyManyOneRed L₁ L₂) :
    ClockedPolyManyOneRed (langCompl L₁) (langCompl L₂) where
  map := R.map
  computable := R.computable
  correct := fun x => by simp [langCompl, R.correct x]

/-- Every `ClockedPolyManyOneRed` automatically enjoys a polynomial output-length bound. -/
theorem ClockedPolyManyOneRed.output_length_poly {L₁ L₂ : Word → Bool}
    (R : ClockedPolyManyOneRed L₁ L₂) :
    ∃ p : PolyBound, ∀ x : Word, (R.map x).length ≤ p.eval x.length := by
  obtain ⟨w⟩ := (corePolyTimeFn_iff_bmPolyTimeFn R.map).mpr R.computable
  exact ⟨⟨w.coeff, w.deg⟩, fun x => w.toPolyWitness.len_le x⟩

/-- Uniform clocked `coNP` defined as complement of `UniversalMachineNKt.InBM_NP`. -/
def InBM_coNP (L : Word → Bool) : Prop :=
  PNP.UniversalMachineNKt.InBM_NP (langCompl L)

/-- Exact equivalence between `CorePolyTimeFn (fun x => [L x])`, `BMPolyTimeFn (fun x => [L x])`,
and `ClockedAlternationCore.InBM_P L`. -/
theorem corePolyTimeBool_iff_inBM_P (L : Word → Bool) :
    CorePolyTimeFn (fun x => [L x]) ↔ PNP.ClockedAlternationCore.InBM_P L :=
  (PNP.PolyTimeTransducerBridge.inBM_P_iff_corePolyTimeFn_singleton L).symm.trans
    (PNP.PolyTimeTransducerBridge.inBM_P_iff_clockedInBM_P L)

/-- Downward closure of `ClockedAlternationCore.InBM_P` under `ClockedPolyManyOneReduces`. -/
theorem inBM_P_closed_clockedPolyManyOneRed {L₁ L₂ : Word → Bool}
    (hRed : ClockedPolyManyOneReduces L₁ L₂)
    (h₂ : PNP.ClockedAlternationCore.InBM_P L₂) :
    PNP.ClockedAlternationCore.InBM_P L₁ := by
  rcases hRed with ⟨R⟩
  have hS₂ : CorePolyTimeFn (fun x => [L₂ x]) := (corePolyTimeBool_iff_inBM_P L₂).mpr h₂
  have hMap : CorePolyTimeFn R.map := (corePolyTimeFn_iff_bmPolyTimeFn R.map).mpr R.computable
  have hS₁ : CorePolyTimeFn (fun x => [L₁ x]) :=
    (core_comp hS₂ hMap).of_eq fun x => by simp [R.correct x]
  exact (corePolyTimeBool_iff_inBM_P L₁).mp hS₁

/-- Complement closure of `ClockedAlternationCore.InBM_P`. -/
theorem inBM_P_closed_compl {L : Word → Bool}
    (h : PNP.ClockedAlternationCore.InBM_P L) :
    PNP.ClockedAlternationCore.InBM_P (langCompl L) :=
  PNP.ClockedAlternationHierarchy.inBM_P_complement h

/-- Inclusion `ClockedAlternationCore.InBM_P ⊆ UniversalMachineNKt.InBM_NP`. -/
theorem inBM_P_subset_inBM_NP {L : Word → Bool}
    (h : PNP.ClockedAlternationCore.InBM_P L) :
    PNP.UniversalMachineNKt.InBM_NP L :=
  PNP.PolyTimeTransducerBridge.inBM_P_implies_inBM_NP
    ((PNP.PolyTimeTransducerBridge.inBM_P_iff_clockedInBM_P L).mpr h)

end ClockedReductionsAndBMClasses

section ClockedPSPACEPolyKernel

/-- Strictly `Type 0` canonical finite-state `TapeATM` whose states and work-tape symbols are
explicit finite indices `Fin numStates` and `Fin numSym`. -/
structure CanonicalTapeATM where
  -- Number of control states (`≥ 1`).
  numStates : ℕ
  -- Number of work-tape symbols (`≥ 1`).
  numSym : ℕ
  -- Non-empty state set witness.
  states_pos : 0 < numStates
  -- Non-empty work-alphabet witness.
  sym_pos : 0 < numSym
  -- Underlying `CKSAlternatingTMCore.TapeATM`.
  machine : TapeATM (Fin numStates) (Fin numSym)

/-- Transport a `TapeATM Q₁ Γ₁` along bijections `eQ : Q₁ ≃ Q₂` and `eΓ : Γ₁ ≃ Γ₂`. -/
def transportTapeATM {Q₁ Γ₁ Q₂ Γ₂ : Type} (eQ : Q₁ ≃ Q₂) (eΓ : Γ₁ ≃ Γ₂)
    (M : TapeATM Q₁ Γ₁) : TapeATM Q₂ Γ₂ where
  mode q := M.mode (eQ.symm q)
  start := eQ M.start
  blank := eΓ M.blank
  delta q a g := (M.delta (eQ.symm q) a (eΓ.symm g)).map fun tr =>
    (eQ tr.1, eΓ tr.2.1, tr.2.2.1, tr.2.2.2)

/-- Configuration bijection induced by `(eQ, eΓ)`. -/
def transportTCfg {Q₁ Γ₁ Q₂ Γ₂ : Type} (eQ : Q₁ ≃ Q₂) (eΓ : Γ₁ ≃ Γ₂)
    (c : TCfg Q₁ Γ₁) : TCfg Q₂ Γ₂ :=
  ⟨eQ c.state, c.ihead, c.whead, c.tape.map eΓ⟩

private theorem map_writeAt {Γ₁ Γ₂ : Type} (f : Γ₁ → Γ₂) (blank : Γ₁) (l : List Γ₁)
    (i : ℕ) (a : Γ₁) :
    (writeAt blank l i a).map f = writeAt (f blank) (l.map f) i (f a) := by
  simp [writeAt, List.map_set, List.map_append, List.map_replicate]

private theorem getD_map_symm {Γ₁ Γ₂ : Type} (eΓ : Γ₁ ≃ Γ₂) (l : List Γ₁) (i : ℕ) (b : Γ₁) :
    eΓ.symm ((l.map eΓ).getD i (eΓ b)) = l.getD i b := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : l[i]? with
  | none => simp
  | some v => simp

private theorem transportTapeATM_applyTr {Q₁ Γ₁ Q₂ Γ₂ : Type} (eQ : Q₁ ≃ Q₂) (eΓ : Γ₁ ≃ Γ₂)
    (M : TapeATM Q₁ Γ₁) (n : ℕ) (c : TCfg Q₁ Γ₁) (tr : Q₁ × Γ₁ × Dir × Dir) :
    (transportTapeATM eQ eΓ M).applyTr n (transportTCfg eQ eΓ c)
      (eQ tr.1, eΓ tr.2.1, tr.2.2.1, tr.2.2.2) =
      transportTCfg eQ eΓ (M.applyTr n c tr) := by
  simp [TapeATM.applyTr, transportTCfg, transportTapeATM, map_writeAt]

private theorem transportTapeATM_next {Q₁ Γ₁ Q₂ Γ₂ : Type} (eQ : Q₁ ≃ Q₂) (eΓ : Γ₁ ≃ Γ₂)
    (M : TapeATM Q₁ Γ₁) (x : Word) (c : TCfg Q₁ Γ₁) :
    ((transportTapeATM eQ eΓ M).toATM x).next (transportTCfg eQ eΓ c) =
      ((M.toATM x).next c).map (transportTCfg eQ eΓ) := by
  simp only [TapeATM.toATM, transportTapeATM, transportTCfg, Equiv.symm_apply_apply,
    getD_map_symm, List.map_map]
  refine List.map_congr_left fun tr _ => ?_
  exact transportTapeATM_applyTr eQ eΓ M x.length c tr

private theorem transportTCfg_size {Q₁ Γ₁ Q₂ Γ₂ : Type} (eQ : Q₁ ≃ Q₂) (eΓ : Γ₁ ≃ Γ₂)
    (c : TCfg Q₁ Γ₁) : (transportTCfg eQ eΓ c).size = c.size := by
  simp [transportTCfg, TCfg.size]

private theorem transportTCfg_inj {Q₁ Γ₁ Q₂ Γ₂ : Type} (eQ : Q₁ ≃ Q₂) (eΓ : Γ₁ ≃ Γ₂) :
    Function.Injective (transportTCfg eQ eΓ) := by
  intro c₁ c₂ h
  cases c₁; cases c₂
  simp only [transportTCfg, TCfg.mk.injEq] at h
  rcases h with ⟨h1, h2, h3, h4⟩
  have h1' := eQ.injective h1
  have h4' := List.map_injective_iff.mpr eΓ.injective h4
  subst h1'; subst h2; subst h3; subst h4'
  rfl

/-- Transporting a `TapeATM` along state/alphabet bijections preserves determinism, halting,
space bounds, and acceptance identically. -/
theorem tapeATM_transport_equiv {Q₁ Γ₁ Q₂ Γ₂ : Type} (eQ : Q₁ ≃ Q₂) (eΓ : Γ₁ ≃ Γ₂)
    (M : TapeATM Q₁ Γ₁) (x : Word) :
    let M' := transportTapeATM eQ eΓ M
    (M.IsDet → M'.IsDet) ∧
    (∀ t c, (M.toATM x).HaltsIn t c ↔ (M'.toATM x).HaltsIn t (transportTCfg eQ eΓ c)) ∧
    (∀ s c, (M.toATM x).SpaceBound TCfg.size s c ↔
      (M'.toATM x).SpaceBound TCfg.size s (transportTCfg eQ eΓ c)) ∧
    (∀ c, (M.toATM x).Accepts c ↔ (M'.toATM x).Accepts (transportTCfg eQ eΓ c)) := by
  intro M'
  have hmode : ∀ c, (M'.toATM x).mode (transportTCfg eQ eΓ c) = (M.toATM x).mode c := fun c => by
    simp [M', TapeATM.toATM, transportTapeATM, transportTCfg]
  have hnext : ∀ c, (M'.toATM x).next (transportTCfg eQ eΓ c) =
      ((M.toATM x).next c).map (transportTCfg eQ eΓ) :=
    transportTapeATM_next eQ eΓ M x
  have hdet : M.IsDet → M'.IsDet := fun ⟨hnd, hlen⟩ =>
    ⟨fun q => hnd (eQ.symm q), fun q a g => by
      simp only [M', transportTapeATM, List.length_map]; exact hlen _ _ _⟩
  have hhalts : ∀ t c, (M.toATM x).HaltsIn t c ↔ (M'.toATM x).HaltsIn t (transportTCfg eQ eΓ c) := by
    intro t
    induction t with
    | zero => intro c; simp [ATM.HaltsIn, hmode]
    | succ t ih =>
        intro c
        simp only [ATM.HaltsIn, hmode, hnext, List.mem_map]
        constructor
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr fun d' ⟨d, hd, hEq⟩ => hEq ▸ (ih d).mp (h d hd))
        · rintro (h | h | h)
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact Or.inr (Or.inr fun d hd => (ih d).mpr (h _ ⟨d, hd, rfl⟩))
  have hreach_fwd : ∀ n c d, (M.toATM x).Reach n c d →
      (M'.toATM x).Reach n (transportTCfg eQ eΓ c) (transportTCfg eQ eΓ d) := by
    intro n c d hr
    induction hr with
    | refl _ => exact .refl _
    | step ha hd _ ih =>
        exact .step (by rwa [hmode])
          (by rw [hnext]; exact List.mem_map.mpr ⟨_, hd, rfl⟩) ih
  have hreach_bwd : ∀ n c d', (M'.toATM x).Reach n (transportTCfg eQ eΓ c) d' →
      ∃ d, d' = transportTCfg eQ eΓ d ∧ (M.toATM x).Reach n c d := by
    intro n
    induction n with
    | zero =>
        intro c d' hr
        cases hr
        exact ⟨c, rfl, .refl c⟩
    | succ n ih =>
        intro c d' hr
        cases hr with
        | step ha hd hr' =>
            rw [hmode] at ha
            rw [hnext, List.mem_map] at hd
            rcases hd with ⟨mid, hmid, rfl⟩
            obtain ⟨d, rfl, hrd⟩ := ih mid d' hr'
            exact ⟨d, rfl, .step ha hmid hrd⟩
  have hsp : ∀ s c, (M.toATM x).SpaceBound TCfg.size s c ↔
      (M'.toATM x).SpaceBound TCfg.size s (transportTCfg eQ eΓ c) := by
    intro s c
    constructor
    · intro hB n d' hr'
      obtain ⟨d, rfl, hr⟩ := hreach_bwd n c d' hr'
      rw [transportTCfg_size]
      exact hB n d hr
    · intro hB n d hr
      have := hB n (transportTCfg eQ eΓ d) (hreach_fwd n c d hr)
      rwa [transportTCfg_size] at this
  have hacc : ∀ c, (M.toATM x).Accepts c ↔ (M'.toATM x).Accepts (transportTCfg eQ eΓ c) := by
    have heval : ∀ t c, (M'.toATM x).eval t (transportTCfg eQ eΓ c) = (M.toATM x).eval t c := by
      intro t
      induction t with
      | zero => intro c; simp [ATM.eval, hmode]
      | succ t ih =>
          intro c
          simp only [ATM.eval, hmode, hnext]
          cases (M.toATM x).mode c
          · simp only [List.any_map]; congr 1; funext d; exact ih d
          · simp only [List.all_map]; congr 1; funext d; exact ih d
          · rfl
          · rfl
    intro c
    rw [ATM.accepts_iff_exists_eval, ATM.accepts_iff_exists_eval]
    exact ⟨fun ⟨t, ht⟩ => ⟨t, by rwa [heval]⟩, fun ⟨t, ht⟩ => ⟨t, by rwa [← heval]⟩⟩
  exact ⟨hdet, hhalts, hsp, hacc⟩

/-- **Uniform Clocked `PSPACE/poly` (`InClockedPSPACEPoly`):** strictly `Type 0`, defined over a
concrete deterministic `TapeATM (Fin q) (Fin γ)` reading the self-delimiting input-advice pair
`BFP05.pairWord x (a x.length)` in polynomial work space `S x.length` with polynomial advice
`|(a n)| ≤ n ^ k_adv + k_adv`. -/
def InClockedPSPACEPoly (L : Word → Bool) : Prop :=
  ∃ (M : CanonicalTapeATM) (a : ℕ → Word) (S : ℕ → ℕ),
    M.machine.IsDet ∧
    PolyBounded (fun n => (a n).length) ∧
    PolyBounded S ∧
    ∀ x : Word,
      let inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x (a x.length)
      (∃ t, (M.machine.toATM inp).HaltsIn t M.machine.init) ∧
      (M.machine.toATM inp).SpaceBound TCfg.size (S x.length) M.machine.init ∧
      ((M.machine.toATM inp).Accepts M.machine.init ↔ L x = true)

/-- Helper phases for simulating a `TapeATM Q Γ` on `x` when its input tape carries
`BFP05.pairWord x adv = doubleBits x ++ [false, true] ++ adv`. -/
private inductive UnpairPhase
  | read0
  | read1 (firstBit : Bool)
  | back1
  | back2
  | backFromEnd
  deriving DecidableEq

private instance : Fintype UnpairPhase where
  elems := {.read0, .read1 false, .read1 true, .back1, .back2, .backFromEnd}
  complete := fun p => by cases p with | read1 b => cases b <;> simp | _ => simp

private def unpairWrapTapeATM {Q Γ : Type} (M : TapeATM Q Γ) :
    TapeATM (Q × UnpairPhase) Γ where
  mode qp :=
    match qp.2 with
    | .read0 => M.mode qp.1
    | _ => .exist
  start := (M.start, .read0)
  blank := M.blank
  delta qp a g :=
    match qp.2 with
    | .read0 =>
        match a with
        | some b => [((qp.1, .read1 b), g, .right, .stay)]
        | none =>
            (M.delta qp.1 none g).map fun tr =>
              match tr.2.2.1 with
              | .left => ((tr.1, .backFromEnd), tr.2.1, .left, tr.2.2.2)
              | .stay => ((tr.1, .read0), tr.2.1, .stay, tr.2.2.2)
              | .right => ((tr.1, .read0), tr.2.1, .stay, tr.2.2.2)
    | .read1 b0 =>
        match a with
        | some b1 =>
            if b0 = b1 then
              (M.delta qp.1 (some b0) g).map fun tr =>
                match tr.2.2.1 with
                | .right => ((tr.1, .read0), tr.2.1, .right, tr.2.2.2)
                | .stay => ((tr.1, .read0), tr.2.1, .left, tr.2.2.2)
                | .left => ((tr.1, .back1), tr.2.1, .left, tr.2.2.2)
            else
              (M.delta qp.1 none g).map fun tr =>
                match tr.2.2.1 with
                | .left => ((tr.1, .back1), tr.2.1, .left, tr.2.2.2)
                | .stay => ((tr.1, .read0), tr.2.1, .left, tr.2.2.2)
                | .right => ((tr.1, .read0), tr.2.1, .left, tr.2.2.2)
        | none => []
    | .back1 => [((qp.1, .back2), g, .left, .stay)]
    | .back2 => [((qp.1, .read0), g, .left, .stay)]
    | .backFromEnd => [((qp.1, .read0), g, .left, .stay)]

private theorem doubleBits_getElem_pair (x : Word) :
    ∀ i (hi : i < x.length),
      let db := PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x
      db[2 * i]'(by
        dsimp only [db]; rw [PNP.BFP05RandomizedAndPromiseModelCore.doubleBits_length]; omega) = x[i] ∧
      db[2 * i + 1]'(by
        dsimp only [db]; rw [PNP.BFP05RandomizedAndPromiseModelCore.doubleBits_length]; omega) = x[i] := by
  induction x with
  | nil => intro i hi; cases hi
  | cons b bs ih =>
      intro i hi
      cases i with
      | zero => exact ⟨rfl, rfl⟩
      | succ i =>
          have hi' : i < bs.length := Nat.lt_of_succ_lt_succ hi
          simpa [PNP.BFP05RandomizedAndPromiseModelCore.doubleBits, Nat.mul_succ] using ih i hi'

private theorem pairWord_read_even (x adv : Word) {i : ℕ} (hi : i ≤ x.length) :
    let inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv
    inp[2 * i]? = some (if h : i < x.length then x[i] else false) ∧
    inp[2 * i + 1]? = some (if h : i < x.length then x[i] else true) := by
  intro inp
  have hlen_db : (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x).length = 2 * x.length :=
    PNP.BFP05RandomizedAndPromiseModelCore.doubleBits_length x
  have hlen_inp : inp.length = 2 * x.length + 2 + adv.length :=
    PNP.BFP05RandomizedAndPromiseModelCore.pairWord_length x adv
  by_cases hlt : i < x.length
  · have h0 : 2 * i < (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x).length := by omega
    have h1 : 2 * i + 1 < (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x).length := by omega
    have h0' : 2 * i < (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x ++ [false, true]).length := by
      simp [hlen_db]; omega
    have h1' : 2 * i + 1 < (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x ++ [false, true]).length := by
      simp [hlen_db]; omega
    obtain ⟨heven, hodd⟩ := doubleBits_getElem_pair x i hlt
    constructor
    · rw [List.getElem?_eq_getElem (by omega)]
      simp only [inp, PNP.BFP05RandomizedAndPromiseModelCore.pairWord, List.getElem_append_left h0',
        List.getElem_append_left h0, heven, hlt, ↓reduceDIte]
    · rw [List.getElem?_eq_getElem (by omega)]
      simp only [inp, PNP.BFP05RandomizedAndPromiseModelCore.pairWord, List.getElem_append_left h1',
        List.getElem_append_left h1, hodd, hlt, ↓reduceDIte]
  · have heq : i = x.length := by omega
    subst heq
    have h0' : 2 * x.length < (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x ++ [false, true]).length := by
      simp [hlen_db]
    have h1' : 2 * x.length + 1 < (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x ++ [false, true]).length := by
      simp [hlen_db]
    constructor
    · rw [List.getElem?_eq_getElem (by omega)]
      have hge0 : (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x).length ≤ 2 * x.length := by
        omega
      simp only [inp, PNP.BFP05RandomizedAndPromiseModelCore.pairWord, List.getElem_append_left h0',
        List.getElem_append_right hge0, hlen_db, Nat.sub_self, List.getElem_cons_zero,
        lt_irrefl, ↓reduceDIte]
    · rw [List.getElem?_eq_getElem (by omega)]
      have hge1 :
          (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x).length ≤ 2 * x.length + 1 := by
        omega
      simp only [inp, PNP.BFP05RandomizedAndPromiseModelCore.pairWord, List.getElem_append_left h1',
        List.getElem_append_right hge1, hlen_db,
        show 2 * x.length + 1 - 2 * x.length = 1 by omega, List.getElem_cons_succ,
        List.getElem_cons_zero, lt_irrefl, ↓reduceDIte]

private theorem unpairWrapTapeATM_isDet {Q Γ : Type} {M : TapeATM Q Γ} (hDet : M.IsDet) :
    (unpairWrapTapeATM M).IsDet := by
  refine ⟨fun ⟨q, ph⟩ => ?_, fun ⟨q, ph⟩ a g => ?_⟩
  · cases ph with
    | read0 => exact hDet.1 q
    | _ => simp [unpairWrapTapeATM]
  · cases ph with
    | read0 =>
        cases a with
        | some b => simp [unpairWrapTapeATM]
        | none => simp only [unpairWrapTapeATM, List.length_map]; exact hDet.2 q none g
    | read1 b0 =>
        cases a with
        | none => simp [unpairWrapTapeATM]
        | some b1 =>
            simp only [unpairWrapTapeATM]
            split_ifs
            · simp only [List.length_map]; exact hDet.2 q (some b0) g
            · simp only [List.length_map]; exact hDet.2 q none g
    | back1 => simp [unpairWrapTapeATM]
    | back2 => simp [unpairWrapTapeATM]
    | backFromEnd => simp [unpairWrapTapeATM]

private theorem writeAt_self_getD {Γ : Type} (blank : Γ) (l : List Γ) (i : ℕ) :
    (writeAt blank l i (l.getD i blank)).length = max l.length (i + 1) :=
  writeAt_length blank l i (l.getD i blank)

private theorem writeAt_getD_eq {Γ : Type} (blank : Γ) (l : List Γ) (i j : ℕ) :
    (writeAt blank l i (l.getD i blank)).getD j blank = l.getD j blank := by
  simp only [writeAt, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    have hlt : i < (l ++ List.replicate (i + 1 - l.length) blank).length := by
      simp only [List.length_append, List.length_replicate]; omega
    simp only [↓reduceIte, hlt]
    rfl
  · simp only [hij, ↓reduceIte, List.getElem?_append]
    by_cases hj : j < l.length
    · simp [hj]
    · simp only [hj, ↓reduceIte]
      let rep := List.replicate (i + 1 - l.length) blank
      cases h : rep[j - l.length]? with
      | none =>
          have hnil : l[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
          simp [hnil]
      | some v =>
          have hv : v = blank := by
            have hm := List.mem_of_getElem? h
            exact List.eq_of_mem_replicate hm
          have hnil : l[j]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hj)
          simp [hv, hnil]

/-- Tape equivalence relation up to trailing blanks (`getD` equality and size bound). -/
private def TapeEq {Γ : Type} (blank : Γ) (l₁ l₂ : List Γ) : Prop :=
  ∀ j : ℕ, l₁.getD j blank = l₂.getD j blank

private theorem writeAt_tapeEq {Γ : Type} (blank : Γ) {l₁ l₂ : List Γ} (h : TapeEq blank l₁ l₂)
    (i : ℕ) (a : Γ) : TapeEq blank (writeAt blank l₁ i a) (writeAt blank l₂ i a) := by
  intro j
  simp only [writeAt, List.getD_eq_getElem?_getD, List.getElem?_set]
  by_cases hij : i = j
  · subst hij
    have h1 : i < l₁.length + (i + 1 - l₁.length) := by omega
    have h2 : i < l₂.length + (i + 1 - l₂.length) := by omega
    simp [h1, h2]
  · simp only [hij, ↓reduceIte]
    have hget : ∀ (l : List Γ),
        let ext := l ++ List.replicate (i + 1 - l.length) blank
        ext[j]?.getD blank = l.getD j blank := by
      intro l ext
      dsimp only [ext]
      rw [List.getElem?_append]
      by_cases hj : j < l.length
      · simp [hj, List.getD_eq_getElem?_getD]
      · simp only [hj, ↓reduceIte]
        have hnil : l.getD j blank = blank := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hj)]
        rw [hnil]
        let rep := List.replicate (i + 1 - l.length) blank
        cases hr : rep[j - l.length]? with
        | none => rfl
        | some v => simp [List.eq_of_mem_replicate (List.mem_of_getElem? hr)]
    rw [hget l₁, hget l₂, h j]

private theorem unpairWrap_step_corresp {Q Γ : Type} (M : TapeATM Q Γ) (x adv : Word)
    (c : TCfg Q Γ) (hi : c.ihead ≤ x.length) (l : List Γ) (hl : TapeEq M.blank l c.tape)
    (hl_sz : max l.length (c.whead + 1) ≤ c.size) (ha : ((M.toATM x).mode c).IsActive) :
    let W := unpairWrapTapeATM M
    let inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv
    let c₀ : TCfg (Q × UnpairPhase) Γ := ⟨(c.state, .read0), 2 * c.ihead, c.whead, l⟩
    (W.toATM inp).mode c₀ = (M.toATM x).mode c ∧
    ∀ tr ∈ M.delta c.state x[c.ihead]? (c.tape.getD c.whead M.blank),
      ∃ k ≤ 4, ∃ l', TapeEq M.blank l' (M.applyTr x.length c tr).tape ∧
        max l'.length ((M.applyTr x.length c tr).whead + 1) ≤ (M.applyTr x.length c tr).size ∧
        (W.toATM inp).Reach k c₀
          ⟨((M.applyTr x.length c tr).state, .read0),
            2 * (M.applyTr x.length c tr).ihead,
            (M.applyTr x.length c tr).whead, l'⟩ := by
  intro W inp c₀
  have hlen_inp : inp.length = 2 * x.length + 2 + adv.length :=
    PNP.BFP05RandomizedAndPromiseModelCore.pairWord_length x adv
  obtain ⟨hread0, hread1⟩ := pairWord_read_even x adv hi
  change inp[2 * c.ihead]? = _ at hread0
  change inp[2 * c.ihead + 1]? = _ at hread1
  refine ⟨rfl, fun tr htr => ?_⟩
  have ha0 : ((W.toATM inp).mode c₀).IsActive := ha
  have hlt_inp : 2 * c.ihead + 1 ≤ inp.length := by omega
  have hstep1 :
      ⟨(c.state, .read1 (if h : c.ihead < x.length then x[c.ihead] else false)),
        2 * c.ihead + 1, c.whead, writeAt M.blank l c.whead (l.getD c.whead M.blank)⟩ ∈
        (W.toATM inp).next c₀ := by
    simp only [TapeATM.toATM, W, unpairWrapTapeATM, c₀, hread0, List.map_cons, List.map_nil,
      List.mem_singleton, TapeATM.applyTr, Dir.move, Nat.min_eq_right hlt_inp]
  set l1 := writeAt M.blank l c.whead (l.getD c.whead M.blank)
  have hl1_eq : TapeEq M.blank l1 c.tape := fun j => (writeAt_getD_eq M.blank l c.whead j).trans (hl j)
  have hl1_len : l1.length ≤ c.size := by
    dsimp only [l1]; rw [writeAt_self_getD]; exact hl_sz
  have hget1 : l1.getD c.whead M.blank = c.tape.getD c.whead M.blank := hl1_eq c.whead
  have hread_x : x[c.ihead]? = if h : c.ihead < x.length then some x[c.ihead] else none := by
    by_cases hlt : c.ihead < x.length
    · simp [hlt]
    · simp [hlt]
  set c1 : TCfg (Q × UnpairPhase) Γ :=
    ⟨(c.state, .read1 (if h : c.ihead < x.length then x[c.ihead] else false)),
      2 * c.ihead + 1, c.whead, l1⟩
  have ha1 : ((W.toATM inp).mode c1).IsActive := Or.inl rfl
  have hsz_l2 : max (writeAt M.blank l1 c.whead tr.2.1).length (tr.2.2.2.move c.whead + 1) ≤
      (M.applyTr x.length c tr).size := by
    simp only [TapeATM.applyTr, TCfg.size, writeAt_length]
    have hcs : c.size = max c.tape.length (c.whead + 1) := rfl
    omega
  have hl2_eq : TapeEq M.blank (writeAt M.blank l1 c.whead tr.2.1)
      (M.applyTr x.length c tr).tape := writeAt_tapeEq M.blank hl1_eq c.whead tr.2.1
  by_cases hlt : c.ihead < x.length
  · rw [hread_x] at htr; simp only [hlt, ↓reduceDIte] at htr
    have htr_w : tr ∈ M.delta c.state (some x[c.ihead]) (l1.getD c.whead M.blank) := by
      rwa [hget1]
    cases hdi : tr.2.2.1 with
    | right =>
        have hstep2 :
            ⟨(tr.1, .read0), 2 * (c.ihead + 1), tr.2.2.2.move c.whead,
              writeAt M.blank l1 c.whead tr.2.1⟩ ∈ (W.toATM inp).next c1 := by
          simp only [TapeATM.toATM, W, unpairWrapTapeATM, c1, hread1, hlt, ↓reduceDIte,
            ↓reduceIte, List.map_map, List.mem_map]
          refine ⟨tr, htr_w, ?_⟩
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move,
            Nat.min_eq_right (by omega : 2 * c.ihead + 1 + 1 ≤ inp.length)]
          congr 1
        have hih : (M.applyTr x.length c tr).ihead = c.ihead + 1 := by
          simp only [TapeATM.applyTr, hdi, Dir.move]; omega
        refine ⟨2, by omega, writeAt M.blank l1 c.whead tr.2.1, hl2_eq, hsz_l2, ?_⟩
        rw [hih]
        exact .step ha0 hstep1 (.step ha1 hstep2 (.refl _))
    | stay =>
        have hstep2 :
            ⟨(tr.1, .read0), 2 * c.ihead, tr.2.2.2.move c.whead,
              writeAt M.blank l1 c.whead tr.2.1⟩ ∈ (W.toATM inp).next c1 := by
          simp only [TapeATM.toATM, W, unpairWrapTapeATM, c1, hread1, hlt, ↓reduceDIte,
            ↓reduceIte, List.map_map, List.mem_map]
          refine ⟨tr, htr_w, ?_⟩
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move, Nat.add_sub_cancel,
            Nat.min_eq_right (by omega : 2 * c.ihead ≤ inp.length)]
        have hih : (M.applyTr x.length c tr).ihead = c.ihead := by
          simp only [TapeATM.applyTr, hdi, Dir.move]; omega
        refine ⟨2, by omega, writeAt M.blank l1 c.whead tr.2.1, hl2_eq, hsz_l2, ?_⟩
        rw [hih]
        exact .step ha0 hstep1 (.step ha1 hstep2 (.refl _))
    | left =>
        set l2 := writeAt M.blank l1 c.whead tr.2.1
        set w2 := tr.2.2.2.move c.whead
        have hstep2 : ⟨(tr.1, .back1), 2 * c.ihead, w2, l2⟩ ∈ (W.toATM inp).next c1 := by
          simp only [TapeATM.toATM, W, unpairWrapTapeATM, c1, hread1, hlt, ↓reduceDIte,
            ↓reduceIte, List.map_map, List.mem_map]
          refine ⟨tr, htr_w, ?_⟩
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move, Nat.add_sub_cancel,
            Nat.min_eq_right (by omega : 2 * c.ihead ≤ inp.length), w2, l2]
        set l3 := writeAt M.blank l2 w2 (l2.getD w2 M.blank)
        set l4 := writeAt M.blank l3 w2 (l3.getD w2 M.blank)
        have hstep3 : ⟨(tr.1, .back2), 2 * c.ihead - 1, w2, l3⟩ ∈
            (W.toATM inp).next ⟨(tr.1, .back1), 2 * c.ihead, w2, l2⟩ := by
          simp only [TapeATM.toATM, W, unpairWrapTapeATM, List.map_cons, List.map_nil,
            List.mem_singleton, TapeATM.applyTr, Dir.move,
            Nat.min_eq_right (by omega : 2 * c.ihead - 1 ≤ inp.length), l3]
        have hstep4 : ⟨(tr.1, .read0), 2 * c.ihead - 1 - 1, w2, l4⟩ ∈
            (W.toATM inp).next ⟨(tr.1, .back2), 2 * c.ihead - 1, w2, l3⟩ := by
          simp only [TapeATM.toATM, W, unpairWrapTapeATM, List.map_cons, List.map_nil,
            List.mem_singleton, TapeATM.applyTr, Dir.move,
            Nat.min_eq_right (by omega : 2 * c.ihead - 1 - 1 ≤ inp.length), l4]
        have hih : 2 * (M.applyTr x.length c tr).ihead = 2 * c.ihead - 1 - 1 := by
          simp only [TapeATM.applyTr, hdi, Dir.move]; omega
        have hl4_eq : TapeEq M.blank l4 (M.applyTr x.length c tr).tape := fun j =>
          (writeAt_getD_eq M.blank l3 w2 j).trans
            ((writeAt_getD_eq M.blank l2 w2 j).trans (hl2_eq j))
        have hl4_sz : max l4.length (w2 + 1) ≤ (M.applyTr x.length c tr).size := by
          have h3 : l3.length = max l2.length (w2 + 1) := writeAt_self_getD M.blank l2 w2
          have h4 : l4.length = max l3.length (w2 + 1) := writeAt_self_getD M.blank l3 w2
          omega
        refine ⟨4, le_rfl, l4, hl4_eq, hl4_sz, ?_⟩
        rw [hih]
        exact .step ha0 hstep1 (.step ha1 hstep2
          (.step (Or.inl rfl) hstep3 (.step (Or.inl rfl) hstep4 (.refl _))))
  · rw [hread_x] at htr; simp only [hlt, ↓reduceDIte] at htr
    have htr_w : tr ∈ M.delta c.state none (l1.getD c.whead M.blank) := by rwa [hget1]
    cases hdi : tr.2.2.1 with
    | left =>
        set l2 := writeAt M.blank l1 c.whead tr.2.1
        set w2 := tr.2.2.2.move c.whead
        have hstep2 : ⟨(tr.1, .back1), 2 * c.ihead, w2, l2⟩ ∈ (W.toATM inp).next c1 := by
          simp only [TapeATM.toATM, W, unpairWrapTapeATM, c1, hread1, hlt, ↓reduceDIte,
            Bool.false_eq_true, ↓reduceIte, List.map_map, List.mem_map]
          refine ⟨tr, htr_w, ?_⟩
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move, Nat.add_sub_cancel,
            Nat.min_eq_right (by omega : 2 * c.ihead ≤ inp.length), w2, l2]
        set l3 := writeAt M.blank l2 w2 (l2.getD w2 M.blank)
        set l4 := writeAt M.blank l3 w2 (l3.getD w2 M.blank)
        have hstep3 : ⟨(tr.1, .back2), 2 * c.ihead - 1, w2, l3⟩ ∈
            (W.toATM inp).next ⟨(tr.1, .back1), 2 * c.ihead, w2, l2⟩ := by
          simp only [TapeATM.toATM, W, unpairWrapTapeATM, List.map_cons, List.map_nil,
            List.mem_singleton, TapeATM.applyTr, Dir.move,
            Nat.min_eq_right (by omega : 2 * c.ihead - 1 ≤ inp.length), l3]
        have hstep4 : ⟨(tr.1, .read0), 2 * c.ihead - 1 - 1, w2, l4⟩ ∈
            (W.toATM inp).next ⟨(tr.1, .back2), 2 * c.ihead - 1, w2, l3⟩ := by
          simp only [TapeATM.toATM, W, unpairWrapTapeATM, List.map_cons, List.map_nil,
            List.mem_singleton, TapeATM.applyTr, Dir.move,
            Nat.min_eq_right (by omega : 2 * c.ihead - 1 - 1 ≤ inp.length), l4]
        have hih : 2 * (M.applyTr x.length c tr).ihead = 2 * c.ihead - 1 - 1 := by
          simp only [TapeATM.applyTr, hdi, Dir.move]; omega
        have hl4_eq : TapeEq M.blank l4 (M.applyTr x.length c tr).tape := fun j =>
          (writeAt_getD_eq M.blank l3 w2 j).trans
            ((writeAt_getD_eq M.blank l2 w2 j).trans (hl2_eq j))
        have hl4_sz : max l4.length (w2 + 1) ≤ (M.applyTr x.length c tr).size := by
          have h3 : l3.length = max l2.length (w2 + 1) := writeAt_self_getD M.blank l2 w2
          have h4 : l4.length = max l3.length (w2 + 1) := writeAt_self_getD M.blank l3 w2
          omega
        refine ⟨4, le_rfl, l4, hl4_eq, hl4_sz, ?_⟩
        rw [hih]
        exact .step ha0 hstep1 (.step ha1 hstep2
          (.step (Or.inl rfl) hstep3 (.step (Or.inl rfl) hstep4 (.refl _))))
    | stay =>
        have hstep2 :
            ⟨(tr.1, .read0), 2 * c.ihead, tr.2.2.2.move c.whead,
              writeAt M.blank l1 c.whead tr.2.1⟩ ∈ (W.toATM inp).next c1 := by
          simp only [TapeATM.toATM, W, unpairWrapTapeATM, c1, hread1, hlt, ↓reduceDIte,
            Bool.false_eq_true, ↓reduceIte, List.map_map, List.mem_map]
          refine ⟨tr, htr_w, ?_⟩
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move, Nat.add_sub_cancel,
            Nat.min_eq_right (by omega : 2 * c.ihead ≤ inp.length)]
        have hih : (M.applyTr x.length c tr).ihead = c.ihead := by
          simp only [TapeATM.applyTr, hdi, Dir.move]; omega
        refine ⟨2, by omega, writeAt M.blank l1 c.whead tr.2.1, hl2_eq, hsz_l2, ?_⟩
        rw [hih]
        exact .step ha0 hstep1 (.step ha1 hstep2 (.refl _))
    | right =>
        have hstep2 :
            ⟨(tr.1, .read0), 2 * c.ihead, tr.2.2.2.move c.whead,
              writeAt M.blank l1 c.whead tr.2.1⟩ ∈ (W.toATM inp).next c1 := by
          simp only [TapeATM.toATM, W, unpairWrapTapeATM, c1, hread1, hlt, ↓reduceDIte,
            Bool.false_eq_true, ↓reduceIte, List.map_map, List.mem_map]
          refine ⟨tr, htr_w, ?_⟩
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move, Nat.add_sub_cancel,
            Nat.min_eq_right (by omega : 2 * c.ihead ≤ inp.length)]
        have hih : (M.applyTr x.length c tr).ihead = c.ihead := by
          simp only [TapeATM.applyTr, hdi, Dir.move]; omega
        refine ⟨2, by omega, writeAt M.blank l1 c.whead tr.2.1, hl2_eq, hsz_l2, ?_⟩
        rw [hih]
        exact .step ha0 hstep1 (.step ha1 hstep2 (.refl _))

private theorem unpairWrap_next_read0 {Q Γ : Type} (M : TapeATM Q Γ) (x adv : Word)
    (c : TCfg Q Γ) (hi : c.ihead ≤ x.length) (l : List Γ) :
    let W := unpairWrapTapeATM M
    let inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv
    let c₀ : TCfg (Q × UnpairPhase) Γ := ⟨(c.state, .read0), 2 * c.ihead, c.whead, l⟩
    let c₁ : TCfg (Q × UnpairPhase) Γ :=
      ⟨(c.state, .read1 (if h : c.ihead < x.length then x[c.ihead] else false)),
        2 * c.ihead + 1, c.whead, writeAt M.blank l c.whead (l.getD c.whead M.blank)⟩
    (W.toATM inp).next c₀ = [c₁] := by
  intro W inp c₀ c₁
  have hlen_inp : inp.length = 2 * x.length + 2 + adv.length :=
    PNP.BFP05RandomizedAndPromiseModelCore.pairWord_length x adv
  obtain ⟨hread0, _⟩ := pairWord_read_even x adv hi
  change inp[2 * c.ihead]? = _ at hread0
  simp only [TapeATM.toATM, W, unpairWrapTapeATM, c₀, c₁, hread0, List.map_cons, List.map_nil,
    TapeATM.applyTr, Dir.move, Nat.min_eq_right (by omega : 2 * c.ihead + 1 ≤ inp.length)]

private theorem unpairWrap_next_read1_mem {Q Γ : Type} (M : TapeATM Q Γ) (x adv : Word)
    (c : TCfg Q Γ) (hi : c.ihead ≤ x.length) (l : List Γ) (hl : TapeEq M.blank l c.tape)
    (hl_sz : max l.length (c.whead + 1) ≤ c.size)
    {d₁ : TCfg (Q × UnpairPhase) Γ} :
    let W := unpairWrapTapeATM M
    let inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv
    let l1 := writeAt M.blank l c.whead (l.getD c.whead M.blank)
    let c₁ : TCfg (Q × UnpairPhase) Γ :=
      ⟨(c.state, .read1 (if h : c.ihead < x.length then x[c.ihead] else false)),
        2 * c.ihead + 1, c.whead, l1⟩
    d₁ ∈ (W.toATM inp).next c₁ →
    ∃ tr ∈ M.delta c.state x[c.ihead]? (c.tape.getD c.whead M.blank),
      let d := M.applyTr x.length c tr
      let l2 := writeAt M.blank l1 c.whead tr.2.1
      TapeEq M.blank l2 d.tape ∧
      max l2.length (d.whead + 1) ≤ d.size ∧
      ((d₁ = ⟨(d.state, .read0), 2 * d.ihead, d.whead, l2⟩) ∨
       (tr.2.2.1 = .left ∧ d₁ = ⟨(d.state, .back1), 2 * c.ihead, d.whead, l2⟩)) := by
  intro W inp l1 c₁ hd₁
  have hlen_inp : inp.length = 2 * x.length + 2 + adv.length :=
    PNP.BFP05RandomizedAndPromiseModelCore.pairWord_length x adv
  obtain ⟨_, hread1⟩ := pairWord_read_even x adv hi
  change inp[2 * c.ihead + 1]? = _ at hread1
  have hl1_eq : TapeEq M.blank l1 c.tape := fun j => (writeAt_getD_eq M.blank l c.whead j).trans (hl j)
  have hl1_len : l1.length ≤ c.size := by dsimp only [l1]; rw [writeAt_self_getD]; exact hl_sz
  have hget1 : l1.getD c.whead M.blank = c.tape.getD c.whead M.blank := hl1_eq c.whead
  have hread_x : x[c.ihead]? = if h : c.ihead < x.length then some x[c.ihead] else none := by
    by_cases hlt : c.ihead < x.length
    · simp [hlt]
    · simp [hlt]
  by_cases hlt : c.ihead < x.length
  · simp only [TapeATM.toATM, W, unpairWrapTapeATM, c₁, hread1, hlt, ↓reduceDIte,
      ↓reduceIte, List.map_map, List.mem_map] at hd₁
    rcases hd₁ with ⟨tr, htr, rfl⟩
    rw [hget1] at htr
    refine ⟨tr, by rw [hread_x]; simp only [hlt, ↓reduceDIte]; exact htr,
      writeAt_tapeEq M.blank hl1_eq c.whead tr.2.1, ?_, ?_⟩
    · simp only [TapeATM.applyTr, TCfg.size, writeAt_length]
      have hcs : c.size = max c.tape.length (c.whead + 1) := rfl
      omega
    · cases hdi : tr.2.2.1 with
      | right =>
          left
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move,
            Nat.min_eq_right (by omega : 2 * c.ihead + 1 + 1 ≤ inp.length),
            Nat.min_eq_right (by omega : c.ihead + 1 ≤ x.length)]
          congr 1
      | stay =>
          left
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move, Nat.add_sub_cancel,
            Nat.min_eq_right (by omega : 2 * c.ihead ≤ inp.length), Nat.min_eq_right hi]
      | left =>
          right
          refine ⟨rfl, ?_⟩
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move, Nat.add_sub_cancel,
            Nat.min_eq_right (by omega : 2 * c.ihead ≤ inp.length)]
  · simp only [TapeATM.toATM, W, unpairWrapTapeATM, c₁, hread1, hlt, ↓reduceDIte,
      Bool.false_eq_true, ↓reduceIte, List.map_map, List.mem_map] at hd₁
    rcases hd₁ with ⟨tr, htr, rfl⟩
    rw [hget1] at htr
    refine ⟨tr, by rw [hread_x]; simp only [hlt, ↓reduceDIte]; exact htr,
      writeAt_tapeEq M.blank hl1_eq c.whead tr.2.1, ?_, ?_⟩
    · simp only [TapeATM.applyTr, TCfg.size, writeAt_length]
      have hcs : c.size = max c.tape.length (c.whead + 1) := rfl
      omega
    · cases hdi : tr.2.2.1 with
      | left =>
          right
          refine ⟨rfl, ?_⟩
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move, Nat.add_sub_cancel,
            Nat.min_eq_right (by omega : 2 * c.ihead ≤ inp.length)]
      | stay =>
          left
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move, Nat.add_sub_cancel,
            Nat.min_eq_right (by omega : 2 * c.ihead ≤ inp.length), Nat.min_eq_right hi]
      | right =>
          left
          simp only [Function.comp_def, hdi, TapeATM.applyTr, Dir.move, Nat.add_sub_cancel,
            Nat.min_eq_right (by omega : 2 * c.ihead ≤ inp.length),
            Nat.min_eq_left (by omega : x.length ≤ c.ihead + 1)]
          have heq : c.ihead = x.length := by omega
          rw [heq]

private theorem unpairWrap_back_next {Q Γ : Type} (M : TapeATM Q Γ) (x adv : Word)
    (q : Q) (i w : ℕ) (hi : i ≤ x.length) (l2 : List Γ) :
    let W := unpairWrapTapeATM M
    let inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv
    let l3 := writeAt M.blank l2 w (l2.getD w M.blank)
    let l4 := writeAt M.blank l3 w (l3.getD w M.blank)
    (W.toATM inp).next ⟨(q, .back1), 2 * i, w, l2⟩ = [⟨(q, .back2), 2 * i - 1, w, l3⟩] ∧
    (W.toATM inp).next ⟨(q, .back2), 2 * i - 1, w, l3⟩ = [⟨(q, .read0), 2 * (i - 1), w, l4⟩] := by
  intro W inp l3 l4
  have hlen_inp : inp.length = 2 * x.length + 2 + adv.length :=
    PNP.BFP05RandomizedAndPromiseModelCore.pairWord_length x adv
  constructor
  · simp only [TapeATM.toATM, W, unpairWrapTapeATM, List.map_cons, List.map_nil,
      TapeATM.applyTr, Dir.move, l3]
    rw [Nat.min_eq_right (by omega : 2 * i - 1 ≤ inp.length)]
  · simp only [TapeATM.toATM, W, unpairWrapTapeATM, List.map_cons, List.map_nil,
      TapeATM.applyTr, Dir.move, l4]
    rw [Nat.min_eq_right (by omega : 2 * i - 1 - 1 ≤ inp.length)]
    have : 2 * i - 1 - 1 = 2 * (i - 1) := by omega
    rw [this]

private theorem unpairWrap_halts {Q Γ : Type} (M : TapeATM Q Γ) (x adv : Word) :
    ∀ (t : ℕ) (c : TCfg Q Γ), c.ihead ≤ x.length →
      ∀ (l : List Γ), TapeEq M.blank l c.tape → max l.length (c.whead + 1) ≤ c.size →
        (M.toATM x).HaltsIn t c →
        ((unpairWrapTapeATM M).toATM (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv)).HaltsIn
          (4 * t + 2) ⟨(c.state, .read0), 2 * c.ihead, c.whead, l⟩ := by
  intro t
  induction t with
  | zero =>
      intro c _ l _ _ hH
      rcases hH with hacc | hrej
      · exact ATM.haltsIn_mono_le _ (Nat.zero_le _) (Or.inl hacc)
      · exact ATM.haltsIn_mono_le _ (Nat.zero_le _) (Or.inr hrej)
  | succ t ih =>
      intro c hi l hl hsz hH
      rcases hH with hacc | hrej | hnext
      · exact ATM.haltsIn_mono_le _ (Nat.zero_le _) (Or.inl hacc)
      · exact ATM.haltsIn_mono_le _ (Nat.zero_le _) (Or.inr hrej)
      · refine Or.inr (Or.inr fun c₁ hc₁ => ?_)
        rw [unpairWrap_next_read0 M x adv c hi l, List.mem_singleton] at hc₁
        subst hc₁
        refine Or.inr (Or.inr fun d₁ hd₁ => ?_)
        obtain ⟨tr, htr, hl2, hsz2, hcase⟩ := unpairWrap_next_read1_mem M x adv c hi l hl hsz hd₁
        have hd_mem : M.applyTr x.length c tr ∈ (M.toATM x).next c :=
          List.mem_map.mpr ⟨tr, htr, rfl⟩
        have hd_ih : (M.applyTr x.length c tr).ihead ≤ x.length :=
          M.ihead_succ_le x hd_mem
        have hd_halts := hnext _ hd_mem
        rcases hcase with rfl | ⟨hleft, rfl⟩
        · exact ATM.haltsIn_mono_le _ (by omega : 4 * t + 2 ≤ 4 * (t + 1))
            (ih _ hd_ih _ hl2 hsz2 hd_halts)
        · set d := M.applyTr x.length c tr
          set l1 := writeAt M.blank l c.whead (l.getD c.whead M.blank)
          set l2 := writeAt M.blank l1 c.whead tr.2.1
          set l3 := writeAt M.blank l2 d.whead (l2.getD d.whead M.blank)
          set l4 := writeAt M.blank l3 d.whead (l3.getD d.whead M.blank)
          obtain ⟨hb1, hb2⟩ := unpairWrap_back_next M x adv d.state c.ihead d.whead hi l2
          refine Or.inr (Or.inr fun b2 hb2m => ?_)
          rw [hb1, List.mem_singleton] at hb2m; subst hb2m
          refine Or.inr (Or.inr fun b3 hb3m => ?_)
          rw [hb2, List.mem_singleton] at hb3m; subst hb3m
          have hdi : d.ihead = c.ihead - 1 := by
            simp only [d, TapeATM.applyTr, hleft, Dir.move]; omega
          have hl4_eq : TapeEq M.blank l4 d.tape := fun j =>
            (writeAt_getD_eq M.blank l3 d.whead j).trans
              ((writeAt_getD_eq M.blank l2 d.whead j).trans (hl2 j))
          have hl4_sz : max l4.length (d.whead + 1) ≤ d.size := by
            have h3 : l3.length = max l2.length (d.whead + 1) := writeAt_self_getD M.blank l2 d.whead
            have h4 : l4.length = max l3.length (d.whead + 1) := writeAt_self_getD M.blank l3 d.whead
            omega
          rw [← hdi]
          exact ih d hd_ih l4 hl4_eq hl4_sz hd_halts

private theorem unpairWrap_space {Q Γ : Type} (M : TapeATM Q Γ) (x adv : Word) (S : ℕ) :
    ∀ (n : ℕ) (c : TCfg Q Γ), c.ihead ≤ x.length →
      ∀ (l : List Γ), TapeEq M.blank l c.tape → max l.length (c.whead + 1) ≤ c.size →
        (M.toATM x).SpaceBound TCfg.size S c →
        ∀ e : TCfg (Q × UnpairPhase) Γ,
          ((unpairWrapTapeATM M).toATM (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv)).Reach
            n ⟨(c.state, .read0), 2 * c.ihead, c.whead, l⟩ e →
          e.size ≤ S := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro c hi l hl hsz hSB e hr
      have hc_le : c.size ≤ S := hSB 0 c (.refl c)
      cases hr with
      | refl => exact le_trans hsz hc_le
      | @step _ c₁ _ n₁ ha0 hc₁ hr₁ =>
          rw [unpairWrap_next_read0 M x adv c hi l, List.mem_singleton] at hc₁
          subst hc₁
          have hc1_sz : (writeAt M.blank l c.whead (l.getD c.whead M.blank)).length ≤ c.size := by
            rw [writeAt_self_getD]; exact hsz
          cases hr₁ with
          | refl =>
              show max (writeAt M.blank l c.whead (l.getD c.whead M.blank)).length (c.whead + 1) ≤ S
              have hcs : c.size = max c.tape.length (c.whead + 1) := rfl
              omega
          | @step _ d₁ _ n₂ _ hd₁ hr₂ =>
              obtain ⟨tr, htr, hl2, hsz2, hcase⟩ :=
                unpairWrap_next_read1_mem M x adv c hi l hl hsz hd₁
              set d := M.applyTr x.length c tr
              have hd_mem : d ∈ (M.toATM x).next c := List.mem_map.mpr ⟨tr, htr, rfl⟩
              have hd_ih : d.ihead ≤ x.length := M.ihead_succ_le x hd_mem
              have hd_SB : (M.toATM x).SpaceBound TCfg.size S d :=
                fun m f hf => hSB (m + 1) f (.step ha0 hd_mem hf)
              have hd_le : d.size ≤ S := hd_SB 0 d (.refl d)
              rcases hcase with rfl | ⟨hleft, rfl⟩
              · exact ih n₂ (by omega) d hd_ih _ hl2 hsz2 hd_SB e hr₂
              · set l1 := writeAt M.blank l c.whead (l.getD c.whead M.blank)
                set l2 := writeAt M.blank l1 c.whead tr.2.1
                set l3 := writeAt M.blank l2 d.whead (l2.getD d.whead M.blank)
                set l4 := writeAt M.blank l3 d.whead (l3.getD d.whead M.blank)
                obtain ⟨hb1, hb2⟩ := unpairWrap_back_next M x adv d.state c.ihead d.whead hi l2
                cases hr₂ with
                | refl => exact le_trans hsz2 hd_le
                | @step _ b₂ _ n₃ _ hb2m hr₃ =>
                    rw [hb1, List.mem_singleton] at hb2m; subst hb2m
                    have h3 : l3.length = max l2.length (d.whead + 1) :=
                      writeAt_self_getD M.blank l2 d.whead
                    cases hr₃ with
                    | refl =>
                        show max l3.length (d.whead + 1) ≤ S
                        omega
                    | @step _ b₃ _ n₄ _ hb3m hr₄ =>
                        rw [hb2, List.mem_singleton] at hb3m; subst hb3m
                        have hdi : d.ihead = c.ihead - 1 := by
                          simp only [d, TapeATM.applyTr, hleft, Dir.move]; omega
                        have hl4_eq : TapeEq M.blank l4 d.tape := fun j =>
                          (writeAt_getD_eq M.blank l3 d.whead j).trans
                            ((writeAt_getD_eq M.blank l2 d.whead j).trans (hl2 j))
                        have hl4_sz : max l4.length (d.whead + 1) ≤ d.size := by
                          have h4 : l4.length = max l3.length (d.whead + 1) :=
                            writeAt_self_getD M.blank l3 d.whead
                          omega
                        rw [← hdi] at hr₄
                        exact ih n₄ (by omega) d hd_ih l4 hl4_eq hl4_sz hd_SB e hr₄

private theorem unpairWrap_accepts_of_accepts {Q Γ : Type} (M : TapeATM Q Γ) (hnd : M.IsNondet)
    (x adv : Word) {c : TCfg Q Γ} (hAcc : (M.toATM x).Accepts c) :
    c.ihead ≤ x.length → ∀ (l : List Γ), TapeEq M.blank l c.tape →
      max l.length (c.whead + 1) ≤ c.size →
      ((unpairWrapTapeATM M).toATM (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv)).Accepts
        ⟨(c.state, .read0), 2 * c.ihead, c.whead, l⟩ := by
  induction hAcc with
  | @acc c hm =>
      intro _ l _ _
      exact .acc hm
  | @exist c d hm hd _ ih =>
      intro hi l hl hsz
      rw [TapeATM.toATM, List.mem_map] at hd
      rcases hd with ⟨tr, htr, rfl⟩
      have ha : ((M.toATM x).mode c).IsActive := Or.inl hm
      obtain ⟨_, hstep⟩ := unpairWrap_step_corresp M x adv c hi l hl hsz ha
      obtain ⟨k, _, l', hl', hsz', hreach⟩ := hstep tr htr
      have hd_ih : (M.applyTr x.length c tr).ihead ≤ x.length :=
        M.ihead_succ_le x (List.mem_map.mpr ⟨tr, htr, rfl⟩)
      have hAccD := ih hd_ih l' hl' hsz'
      have hW_nd : ((unpairWrapTapeATM M).toATM
          (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv)).IsNondet :=
        TapeATM.toATM_isNondet (fun ⟨q, ph⟩ => by
          cases ph with | read0 => exact hnd q | _ => simp [unpairWrapTapeATM]) _
      have hlift : ∀ {k' u v},
          ((unpairWrapTapeATM M).toATM
            (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv)).Reach k' u v →
          ((unpairWrapTapeATM M).toATM
            (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv)).Accepts v →
          ((unpairWrapTapeATM M).toATM
            (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv)).Accepts u := by
        intro k' u v hr hAv
        induction hr with
        | refl => exact hAv
        | @step u' v' _ _ ha' hv _ ihR =>
            have hmode : ((unpairWrapTapeATM M).toATM
                (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv)).mode u' = .exist := by
              rcases ha' with h | h
              · exact h
              · exact absurd h (hW_nd u')
            exact .exist hmode hv (ihR hAv)
      exact hlift hreach hAccD
  | @univ c hm _ _ =>
      exact absurd hm (hnd c.state)

private theorem unpairWrap_accepts_bwd {Q Γ : Type} (M : TapeATM Q Γ) (hnd : M.IsNondet)
    (x adv : Word) :
    ∀ (k : ℕ) (c : TCfg Q Γ), c.ihead ≤ x.length →
      ∀ (l : List Γ), TapeEq M.blank l c.tape → max l.length (c.whead + 1) ≤ c.size →
        ((unpairWrapTapeATM M).toATM (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv)).eval
          k ⟨(c.state, .read0), 2 * c.ihead, c.whead, l⟩ = true →
        (M.toATM x).Accepts c := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
      intro c hi l hl hsz hev
      cases k with
      | zero =>
          exact .acc ((ATM.eval_zero_iff _ _).mp hev)
      | succ k₁ =>
          cases hm : (M.toATM x).mode c with
          | acc => exact .acc hm
          | rej =>
              have hrej : ((unpairWrapTapeATM M).toATM
                  (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv)).mode
                  ⟨(c.state, .read0), 2 * c.ihead, c.whead, l⟩ = .rej := hm
              rw [ATM.eval_succ_rej k₁ hrej] at hev
              cases hev
          | univ => exact absurd hm (hnd c.state)
          | exist =>
              have hex0 : ((unpairWrapTapeATM M).toATM
                  (PNP.BFP05RandomizedAndPromiseModelCore.pairWord x adv)).mode
                  ⟨(c.state, .read0), 2 * c.ihead, c.whead, l⟩ = .exist := hm
              obtain ⟨c₁, hc₁, hev₁⟩ := (ATM.eval_succ_exist k₁ hex0).mp hev
              rw [unpairWrap_next_read0 M x adv c hi l, List.mem_singleton] at hc₁
              subst hc₁
              cases k₁ with
              | zero =>
                  have hacc1 := (ATM.eval_zero_iff _ _).mp hev₁
                  simp [TapeATM.toATM, unpairWrapTapeATM] at hacc1
              | succ k₂ =>
                  obtain ⟨d₁, hd₁, hev₂⟩ := (ATM.eval_succ_exist k₂ rfl).mp hev₁
                  obtain ⟨tr, htr, hl2, hsz2, hcase⟩ :=
                    unpairWrap_next_read1_mem M x adv c hi l hl hsz hd₁
                  set d := M.applyTr x.length c tr
                  have hd_mem : d ∈ (M.toATM x).next c := List.mem_map.mpr ⟨tr, htr, rfl⟩
                  have hd_ih : d.ihead ≤ x.length := M.ihead_succ_le x hd_mem
                  rcases hcase with rfl | ⟨hleft, rfl⟩
                  · exact .exist hm hd_mem (ih k₂ (by omega) d hd_ih _ hl2 hsz2 hev₂)
                  · set l1 := writeAt M.blank l c.whead (l.getD c.whead M.blank)
                    set l2 := writeAt M.blank l1 c.whead tr.2.1
                    set l3 := writeAt M.blank l2 d.whead (l2.getD d.whead M.blank)
                    set l4 := writeAt M.blank l3 d.whead (l3.getD d.whead M.blank)
                    obtain ⟨hb1, hb2⟩ := unpairWrap_back_next M x adv d.state c.ihead d.whead hi l2
                    cases k₂ with
                    | zero =>
                        have hacc2 := (ATM.eval_zero_iff _ _).mp hev₂
                        simp [TapeATM.toATM, unpairWrapTapeATM] at hacc2
                    | succ k₃ =>
                        obtain ⟨b₂, hb2m, hev₃⟩ := (ATM.eval_succ_exist k₃ rfl).mp hev₂
                        rw [hb1, List.mem_singleton] at hb2m; subst hb2m
                        cases k₃ with
                        | zero =>
                            have hacc3 := (ATM.eval_zero_iff _ _).mp hev₃
                            simp [TapeATM.toATM, unpairWrapTapeATM] at hacc3
                        | succ k₄ =>
                            obtain ⟨b₃, hb3m, hev₄⟩ := (ATM.eval_succ_exist k₄ rfl).mp hev₃
                            rw [hb2, List.mem_singleton] at hb3m; subst hb3m
                            have hdi : d.ihead = c.ihead - 1 := by
                              simp only [d, TapeATM.applyTr, hleft, Dir.move]; omega
                            have hl4_eq : TapeEq M.blank l4 d.tape := fun j =>
                              (writeAt_getD_eq M.blank l3 d.whead j).trans
                                ((writeAt_getD_eq M.blank l2 d.whead j).trans (hl2 j))
                            have hl4_sz : max l4.length (d.whead + 1) ≤ d.size := by
                              have h3 : l3.length = max l2.length (d.whead + 1) :=
                                writeAt_self_getD M.blank l2 d.whead
                              have h4 : l4.length = max l3.length (d.whead + 1) :=
                                writeAt_self_getD M.blank l3 d.whead
                              omega
                            rw [← hdi] at hev₄
                            exact .exist hm hd_mem (ih k₄ (by omega) d hd_ih l4 hl4_eq hl4_sz hev₄)

/-- **Exact Embedding `PSPACE ⊆ InClockedPSPACEPoly` (`pspace_subset_inClockedPSPACEPoly`):**
Every language in `CKSAPTimeEqPSPACETheorem.PSPACE` lies in `InClockedPSPACEPoly` (with empty
advice `a n = []`) by wrapping the underlying `TapeATM Q Γ` with the 5-phase `pairWord` reader
and transporting `(Q × UnpairPhase, Γ)` to `(Fin q, Fin γ)`. -/
theorem pspace_subset_inClockedPSPACEPoly {L : Word → Bool} (hL : PSPACE L) :
    InClockedPSPACEPoly L := by
  rcases hL with ⟨S, hSpoly, Q, Γ, hQ, hΓ, M, hDet, hDec⟩
  let W := unpairWrapTapeATM M
  have hWDet : W.IsDet := unpairWrapTapeATM_isDet hDet
  let eQ : (Q × UnpairPhase) ≃ Fin (Fintype.card (Q × UnpairPhase)) := Fintype.equivFin _
  let eΓ : Γ ≃ Fin (Fintype.card Γ) := Fintype.equivFin _
  have hQpos : 0 < Fintype.card (Q × UnpairPhase) :=
    Fintype.card_pos_iff.mpr ⟨(M.start, .read0)⟩
  have hΓpos : 0 < Fintype.card Γ := Fintype.card_pos_iff.mpr ⟨M.blank⟩
  let C : CanonicalTapeATM :=
    { numStates := Fintype.card (Q × UnpairPhase)
      numSym := Fintype.card Γ
      states_pos := hQpos
      sym_pos := hΓpos
      machine := transportTapeATM eQ eΓ W }
  refine ⟨C, fun _ => [], S, (tapeATM_transport_equiv eQ eΓ W []).1 hWDet,
    ⟨0, fun _ => by simp⟩, hSpoly, fun x => ?_⟩
  obtain ⟨⟨t, ht⟩, hSB, hAcc⟩ := hDec x
  let inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x []
  obtain ⟨_, hTH, hTS, hTA⟩ := tapeATM_transport_equiv eQ eΓ W inp
  have hinit_eq : C.machine.init = transportTCfg eQ eΓ W.init := rfl
  have hW_halts : (W.toATM inp).HaltsIn (4 * t + 2) W.init :=
    unpairWrap_halts M x [] t M.init (Nat.zero_le _) [] (fun _ => rfl) (le_refl _) ht
  have hW_space : (W.toATM inp).SpaceBound TCfg.size (S x.length) W.init := fun n e hr =>
    unpairWrap_space M x [] (S x.length) n M.init (Nat.zero_le _) [] (fun _ => rfl) (le_refl _)
      hSB e hr
  have hW_acc : (W.toATM inp).Accepts W.init ↔ L x = true := by
    rw [← hAcc]
    constructor
    · intro hWA
      obtain ⟨k, hk⟩ := (W.toATM inp).exists_eval_of_accepts hWA
      exact unpairWrap_accepts_bwd M hDet.1 x [] k M.init (Nat.zero_le _) [] (fun _ => rfl)
        (le_refl _) hk
    · intro hMA
      exact unpairWrap_accepts_of_accepts M hDet.1 x [] hMA (Nat.zero_le _) [] (fun _ => rfl)
        (le_refl _)
  refine ⟨⟨4 * t + 2, ?_⟩, ?_, ?_⟩
  · rw [hinit_eq]; exact (hTH _ _).mp hW_halts
  · rw [hinit_eq]; exact (hTS _ _).mp hW_space
  · rw [hinit_eq]; exact (hTA _).symm.trans hW_acc

end ClockedPSPACEPolyKernel

/-! ## Section 3: Inhabitedness, Cantor Anti-Collapse, and Shannon Advice-Entropy Anti-Collapse -/

section InhabitednessAndAntiCollapse

/-- Minimal physical `BinaryMachine.Program` writing `false` in one step and halting. -/
def writeFalseProgram : BinaryMachine.Program :=
  [[(1, 4), (1, 4), (1, 4)], [(0, 0), (0, 0), (0, 0)]]

/-- `writeTrueProgram` halts with `some true` in `1` step on every binary input word. -/
theorem evaluate_writeTrueProgram_one (w : Word) :
    BinaryMachine.evaluate BinaryMachine.writeTrueProgram w 1 = some true := by
  cases w with
  | nil => decide
  | cons b bs => cases b <;> rfl

/-- `writeFalseProgram` halts with `some false` in `1` step on every binary input word. -/
theorem evaluate_writeFalseProgram_one (w : Word) :
    BinaryMachine.evaluate writeFalseProgram w 1 = some false := by
  cases w with
  | nil => decide
  | cons b bs => cases b <;> rfl

/-- Inhabitedness witness: the constant-`true` language lies in `InClockedNP`. -/
theorem inClockedNP_constTrue : InClockedNP (fun _ => true) := by
  refine ⟨0, 0, ⟨Encodable.encode BinaryMachine.writeTrueProgram, 1, fun x y => ?_⟩, fun x => ?_⟩
  · have h := evalCode_mono_fuel_eq (by omega : 1 ≤ polyBound 0 0 x.length + 1)
      (by rw [BinaryMachine.evalCode_encode]; exact evaluate_writeTrueProgram_one (bmPairWord x y))
    simp [h]
  · simp only [true_iff, ClockedNDVerifier.accepts]
    refine ⟨[], Nat.zero_le _, ?_⟩
    exact evalCode_mono_fuel_eq (by omega : 1 ≤ polyBound 0 0 x.length + 1)
      (by rw [BinaryMachine.evalCode_encode]; exact evaluate_writeTrueProgram_one (bmPairWord x []))

/-- Inhabitedness witness: the constant-`false` language lies in `InClockedNP`. -/
theorem inClockedNP_constFalse : InClockedNP (fun _ => false) := by
  refine ⟨0, 0, ⟨Encodable.encode writeFalseProgram, 1, fun x y => ?_⟩, fun x => ?_⟩
  · have h := evalCode_mono_fuel_eq (by omega : 1 ≤ polyBound 0 0 x.length + 1)
      (by rw [BinaryMachine.evalCode_encode]; exact evaluate_writeFalseProgram_one (bmPairWord x y))
    simp [h]
  · simp only [Bool.false_eq_true, false_iff, ClockedNDVerifier.accepts, not_exists, not_and]
    intro y _ hev
    have h := evalCode_mono_fuel_eq (by omega : 1 ≤ polyBound 0 0 x.length + 1)
      (by rw [BinaryMachine.evalCode_encode]; exact evaluate_writeFalseProgram_one (bmPairWord x y))
    rw [h] at hev
    cases hev

/-- Inhabitedness witness: constant-`true` lies in `InClockedNQP`. -/
theorem inClockedNQP_constTrue : InClockedNQP (fun _ => true) :=
  inClockedNP_subset_inClockedNQP inClockedNP_constTrue

/-- Inhabitedness witness: constant-`true` lies in `InClockedNEXP`. -/
theorem inClockedNEXP_constTrue : InClockedNEXP (fun _ => true) :=
  inClockedNQP_subset_inClockedNEXP inClockedNQP_constTrue

/-- Inhabitedness witness: constant-`true` lies in `InClockedENP`. -/
theorem inClockedENP_constTrue : InClockedENP (fun _ => true) :=
  ⟨{ expConst := 1
     expConst_pos := le_rfl
     oracleLang := fun _ => true
     oracle_in_np := inClockedNP_constTrue
     prog := OracleProg.const [true]
     steps_le := fun _ x => by
       simp only [runProg, List.length_singleton]
       have h2 : 2 ^ 1 ≤ 2 ^ (1 * (x.length + 1)) := by
         rw [Nat.one_mul]
         exact Nat.pow_le_pow_right (by decide) (Nat.succ_pos x.length)
       omega
     compute_eq := fun _ => rfl }⟩

/-- Inhabitedness witness: the constant empty-word generator lies in `InClockedPNP`. -/
theorem inClockedPNP_constNil : InClockedPNP (fun _ => []) :=
  ⟨{ polyConst := 2
     polyDeg := 1
     polyDeg_pos := le_rfl
     oracleLang := fun _ => true
     oracle_in_np := inClockedNP_constTrue
     prog := OracleProg.const []
     steps_le := fun _ n => by simp [runProg]; omega
     compute_eq := fun _ => rfl }⟩

/-- Inhabitedness witness: constant-`true` lies in `ClockedAlternationCore.InBM_P`. -/
theorem inBM_P_constTrue : PNP.ClockedAlternationCore.InBM_P (fun _ => true) :=
  (corePolyTimeBool_iff_inBM_P _).mp (core_const [true])

/-- Inhabitedness witness: the singleton language `singletonNilLang` lies in `InBM_P`. -/
theorem inBM_P_singletonNil : PNP.ClockedAlternationCore.InBM_P singletonNilLang := by
  refine (corePolyTimeBool_iff_inBM_P singletonNilLang).mp ?_
  exact core_isNil.of_eq fun x => by cases x <;> rfl

/-- Constant-output 1-state `CanonicalTapeATM` witnessing `InClockedPSPACEPoly (fun _ => b)`. -/
def constCanonicalTapeATM (b : Bool) : CanonicalTapeATM where
  numStates := 1
  numSym := 1
  states_pos := Nat.zero_lt_one
  sym_pos := Nat.zero_lt_one
  machine :=
    { mode := fun _ => if b then .acc else .rej
      start := 0
      blank := 0
      delta := fun _ _ _ => [] }

/-- Inhabitedness witness: every constant language lies in `InClockedPSPACEPoly`. -/
theorem inClockedPSPACEPoly_const (b : Bool) : InClockedPSPACEPoly (fun _ => b) := by
  refine ⟨constCanonicalTapeATM b, fun _ => [], fun _ => 1, ?_, ⟨0, fun _ => by simp⟩,
    ⟨1, fun _ => by simp⟩, fun x => ?_⟩
  · refine ⟨fun _ => by cases b <;> simp [constCanonicalTapeATM], fun _ _ _ => by
      simp [constCanonicalTapeATM]⟩
  · refine ⟨⟨0, by cases b <;> simp [ATM.HaltsIn, TapeATM.toATM, constCanonicalTapeATM]⟩,
      fun n d hr => ?_, ?_⟩
    · cases hr with
      | refl => simp [TapeATM.init_size]
      | step ha _ _ => cases b <;> simp [TapeATM.toATM, constCanonicalTapeATM, Mode.IsActive] at ha
    · cases b
      · constructor
        · intro hA
          cases hA with
          | acc hm => simp [TapeATM.toATM, constCanonicalTapeATM] at hm
          | exist hm _ _ => simp [TapeATM.toATM, constCanonicalTapeATM] at hm
          | univ hm _ => simp [TapeATM.toATM, constCanonicalTapeATM] at hm
        · intro h; cases h
      · exact ⟨fun _ => rfl, fun _ => .acc (by simp [TapeATM.toATM, constCanonicalTapeATM])⟩

/-- **Universal Countable-Class Cantor Diagonalization (`exists_not_in_countable_class`):**
Any complexity class `𝒞 : (Word → Bool) → Prop` covered by a countable enumeration `enum : Nat →
Word → Bool` omits the explicit diagonal language `fun x => !(enum x.length x)`. -/
theorem exists_not_in_countable_class {𝒞 : (Word → Bool) → Prop}
    (hCount : ∃ enum : Nat → Word → Bool, ∀ L, 𝒞 L → ∃ e, ∀ x, L x = enum e x) :
    ∃ L : Word → Bool, ¬ 𝒞 L := by
  obtain ⟨enum, henum⟩ := hCount
  refine ⟨fun x => !(enum x.length x), fun hC => ?_⟩
  obtain ⟨e, he⟩ := henum _ hC
  have h := he (List.replicate e true)
  simp only [List.length_replicate] at h
  cases hval : enum e (List.replicate e true) <;> simp [hval] at h

/-- **Anti-Collapse for `InClockedNEXP` (`exists_not_inClockedNEXP`):**
`InClockedNEXP` is countable (indexed by `(k, code, pad) : Nat × Nat × Nat`), hence omits a
concrete diagonal language (which simultaneously escapes `InClockedNQP` and `InClockedNP`). -/
theorem exists_not_inClockedNEXP :
    ∃ L : Word → Bool, ¬ InClockedNEXP L ∧ ¬ InClockedNQP L ∧ ¬ InClockedNP L := by
  have hNEXP : ∃ L : Word → Bool, ¬ InClockedNEXP L := by
    apply exists_not_in_countable_class
    let enum : Nat → Word → Bool := fun e x =>
      let p1 := Nat.unpair e
      let k := p1.1
      let p2 := Nat.unpair p1.2
      let code := p2.1
      let pad := p2.2
      (Fortune79.wordsUpTo (expBound k x.length + pad)).any fun y =>
        BinaryMachine.evalCode code (bmPairWord x y) (expBound k x.length + pad) == some true
    refine ⟨enum, fun L hL => ?_⟩
    rcases hL with ⟨k, V, hdec⟩
    refine ⟨Nat.pair k (Nat.pair V.code V.pad), fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [hdec x]
    dsimp only [enum]
    simp only [Nat.unpair_pair, List.any_eq_true, beq_iff_eq, ClockedNDVerifier.accepts]
    constructor
    · rintro ⟨y, hyl, hev⟩
      exact ⟨y, (Fortune79.mem_wordsUpTo_iff _ _).mpr hyl, hev⟩
    · rintro ⟨y, hym, hev⟩
      exact ⟨y, (Fortune79.mem_wordsUpTo_iff _ _).mp hym, hev⟩
  obtain ⟨L, hL⟩ := hNEXP
  exact ⟨L, hL, fun h => hL (inClockedNQP_subset_inClockedNEXP h),
    fun h => hL (inClockedNQP_subset_inClockedNEXP (inClockedNP_subset_inClockedNQP h))⟩

/-- **Anti-Collapse for `InClockedENP` (`exists_not_inClockedENP`):**
Because `InClockedNP` and `OracleProg` (`encodeProg_injective`) are both countable, `InClockedENP`
is countable and omits a concrete diagonal language. -/
theorem exists_not_inClockedENP : ∃ L : Word → Bool, ¬ InClockedENP L := by
  apply exists_not_in_countable_class
  have : Countable OracleProg := Function.Injective.countable encodeProg_injective
  have : Nonempty OracleProg := ⟨.id⟩
  obtain ⟨enumP, hsurjP⟩ := exists_surjective_nat OracleProg
  let npLang (c k code pad : Nat) (x : Word) : Bool :=
    (Fortune79.wordsUpTo (polyBound c k x.length + pad)).any fun y =>
      BinaryMachine.evalCode code (bmPairWord x y) (polyBound c k x.length + pad) == some true
  let enum : Nat → Word → Bool := fun e x =>
    let p1 := Nat.unpair e
    let p2 := Nat.unpair p1.1
    let p3 := Nat.unpair p2.1
    let p4 := Nat.unpair p2.2
    let O := npLang p3.1 p3.2 p4.1 p4.2
    wordToBool (runProg O (enumP p1.2) x).val
  refine ⟨enum, fun L ⟨W⟩ => ?_⟩
  rcases W.oracle_in_np with ⟨c, k, V, hVdec⟩
  obtain ⟨eP, heP⟩ := hsurjP W.prog
  have hOeq : W.oracleLang = npLang c k V.code V.pad := by
    funext x
    apply Bool.eq_iff_iff.mpr
    rw [hVdec x]
    simp only [npLang, List.any_eq_true, beq_iff_eq, ClockedNDVerifier.accepts]
    constructor
    · rintro ⟨y, hyl, hev⟩; exact ⟨y, (Fortune79.mem_wordsUpTo_iff _ _).mpr hyl, hev⟩
    · rintro ⟨y, hym, hev⟩; exact ⟨y, (Fortune79.mem_wordsUpTo_iff _ _).mp hym, hev⟩
  refine ⟨Nat.pair (Nat.pair (Nat.pair c k) (Nat.pair V.code V.pad)) eP, fun x => ?_⟩
  dsimp only [enum]
  simp only [Nat.unpair_pair, heP, ← hOeq, W.compute_eq x]

/-- **Anti-Collapse for `ClockedAlternationCore.InBM_P` and `UniversalMachineNKt.InBM_NP`:**
Both clocked classes are countable (`BinaryMachine.Program` is `Encodable`), hence omit a concrete
diagonal language. -/
theorem exists_not_inBM_NP_and_P :
    ∃ L : Word → Bool, ¬ PNP.UniversalMachineNKt.InBM_NP L ∧
      ¬ PNP.ClockedAlternationCore.InBM_P L := by
  have hNP : ∃ L : Word → Bool, ¬ PNP.UniversalMachineNKt.InBM_NP L := by
    apply exists_not_in_countable_class
    let enum : Nat → Word → Bool := fun e x =>
      let p1 := Nat.unpair e
      let code := p1.1
      let p2 := Nat.unpair p1.2
      let p3 := Nat.unpair p2.1
      let p4 := Nat.unpair p2.2
      let cw := p3.1; let kw := p3.2; let ct := p4.1; let kt := p4.2
      (Fortune79.wordsUpTo (cw * (x.length + 1) ^ kw)).any fun w =>
        decide (w.length = cw * (x.length + 1) ^ kw) &&
          (BinaryMachine.evalCode code (x ++ w) (ct * (x.length + 1) ^ kt) == some true)
    refine ⟨enum, fun L hL => ?_⟩
    obtain ⟨p, cw, kw, ct, kt, hp⟩ :=
      (PNP.UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mp hL
    refine ⟨Nat.pair (Encodable.encode p) (Nat.pair (Nat.pair cw kw) (Nat.pair ct kt)), fun x => ?_⟩
    apply Bool.eq_iff_iff.mpr
    rw [hp x]
    dsimp only [enum]
    simp only [Nat.unpair_pair, BinaryMachine.evalCode_encode, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨w, hwl, hev⟩
      exact ⟨w, (Fortune79.mem_wordsUpTo_iff _ _).mpr (le_of_eq hwl), hwl, hev⟩
    · rintro ⟨w, _, hwl, hev⟩
      exact ⟨w, hwl, hev⟩
  obtain ⟨L, hL⟩ := hNP
  exact ⟨L, hL, fun hP => hL (inBM_P_subset_inBM_NP hP)⟩

/-- Dedicated corollary: there exists a language outside `ClockedAlternationCore.InBM_P`. -/
theorem exists_not_inBM_P : ∃ L : Word → Bool, ¬ PNP.ClockedAlternationCore.InBM_P L :=
  let ⟨L, _, hP⟩ := exists_not_inBM_NP_and_P
  ⟨L, hP⟩

/-! ### Uncountability of `InClockedPSPACEPoly` & Exact Shannon Advice-Entropy Anti-Collapse -/

private inductive LengthAdviceState
  | scan0
  | scan1 (b0 : Bool)
  | readAdv
  | accSt
  | rejSt
  deriving DecidableEq

private instance : Fintype LengthAdviceState where
  elems := {.scan0, .scan1 false, .scan1 true, .readAdv, .accSt, .rejSt}
  complete := fun s => by cases s with | scan1 b => cases b <;> simp | _ => simp

private def lengthAdviceTapeATM : TapeATM LengthAdviceState Unit where
  mode
    | .accSt => .acc
    | .rejSt => .rej
    | _ => .exist
  start := .scan0
  blank := ()
  delta s a _ :=
    match s with
    | .scan0 =>
        match a with
        | some b => [(.scan1 b, (), .right, .stay)]
        | none => [(.rejSt, (), .stay, .stay)]
    | .scan1 b0 =>
        match a with
        | some b1 =>
            if b0 = b1 then [(.scan0, (), .right, .stay)]
            else [(.readAdv, (), .right, .stay)]
        | none => [(.rejSt, (), .stay, .stay)]
    | .readAdv =>
        match a with
        | some true => [(.accSt, (), .stay, .stay)]
        | _ => [(.rejSt, (), .stay, .stay)]
    | .accSt => []
    | .rejSt => []

private theorem lengthAdvice_run (x : Word) (b : Bool) :
    let inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x [b]
    let M := lengthAdviceTapeATM
    ∀ k ≤ x.length,
      (M.toATM inp).HaltsIn (2 * (x.length - k) + 3) ⟨.scan0, 2 * k, 0, []⟩ ∧
      ((M.toATM inp).Accepts ⟨.scan0, 2 * k, 0, []⟩ ↔ b = true) := by
  intro inp M k hk
  have hlen : inp.length = 2 * x.length + 3 := by
    have := PNP.BFP05RandomizedAndPromiseModelCore.pairWord_length x [b]
    simpa using this
  have hread_adv : inp[2 * x.length + 2]? = some b := by
    rw [List.getElem?_eq_getElem (by omega : 2 * x.length + 2 < inp.length)]
    have hdb : (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x).length = 2 * x.length :=
      PNP.BFP05RandomizedAndPromiseModelCore.doubleBits_length x
    have hge_adv :
        (PNP.BFP05RandomizedAndPromiseModelCore.doubleBits x).length ≤ 2 * x.length + 2 := by
      omega
    simp [inp, PNP.BFP05RandomizedAndPromiseModelCore.pairWord, List.append_assoc,
      List.getElem_append_right hge_adv, hdb]
  -- Prove by induction on `d = x.length - k`.
  suffices h : ∀ d : ℕ, ∀ k ≤ x.length, x.length - k = d →
      ∀ l : List Unit,
        (M.toATM inp).HaltsIn (2 * d + 3) ⟨.scan0, 2 * k, 0, l⟩ ∧
        ((M.toATM inp).Accepts ⟨.scan0, 2 * k, 0, l⟩ ↔ b = true) from
    h (x.length - k) k hk rfl []
  intro d
  induction d with
  | zero =>
      intro k hk hsub l
      have hkeq : k = x.length := by omega
      subst hkeq
      obtain ⟨h0, h1⟩ := pairWord_read_even x [b] (le_refl x.length)
      change inp[2 * x.length]? = _ at h0
      change inp[2 * x.length + 1]? = _ at h1
      simp only [lt_irrefl, ↓reduceDIte] at h0 h1
      have hnext0 : (M.toATM inp).next ⟨.scan0, 2 * x.length, 0, l⟩ =
          [⟨.scan1 false, 2 * x.length + 1, 0, writeAt () l 0 ()⟩] := by
        simp [TapeATM.toATM, M, lengthAdviceTapeATM, h0, TapeATM.applyTr, Dir.move,
          Nat.min_eq_right (by omega : 2 * x.length + 1 ≤ inp.length)]
      set l1 := writeAt () l 0 ()
      have hnext1 : (M.toATM inp).next ⟨.scan1 false, 2 * x.length + 1, 0, l1⟩ =
          [⟨.readAdv, 2 * x.length + 2, 0, writeAt () l1 0 ()⟩] := by
        simp [TapeATM.toATM, M, lengthAdviceTapeATM, h1, TapeATM.applyTr, Dir.move,
          Nat.min_eq_right (by omega : 2 * x.length + 2 ≤ inp.length)]
      set l2 := writeAt () l1 0 ()
      have hnext2 : (M.toATM inp).next ⟨.readAdv, 2 * x.length + 2, 0, l2⟩ =
          [⟨if b then .accSt else .rejSt, 2 * x.length + 2, 0, writeAt () l2 0 ()⟩] := by
        cases b <;> simp [TapeATM.toATM, M, lengthAdviceTapeATM, hread_adv, TapeATM.applyTr,
          Dir.move, Nat.min_eq_right (by omega : 2 * x.length + 2 ≤ inp.length)]
      constructor
      · refine Or.inr (Or.inr fun c₁ hc₁ => ?_)
        rw [hnext0, List.mem_singleton] at hc₁; subst hc₁
        refine Or.inr (Or.inr fun c₂ hc₂ => ?_)
        rw [hnext1, List.mem_singleton] at hc₂; subst hc₂
        refine Or.inr (Or.inr fun c₃ hc₃ => ?_)
        rw [hnext2, List.mem_singleton] at hc₃; subst hc₃
        cases b
        · exact Or.inr (by simp [TapeATM.toATM, M, lengthAdviceTapeATM])
        · exact Or.inl (by simp [TapeATM.toATM, M, lengthAdviceTapeATM])
      · constructor
        · intro hA
          cases hA with
          | acc hm => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
          | univ hm _ => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
          | exist _ hc₁ hA₁ =>
              rw [hnext0, List.mem_singleton] at hc₁; subst hc₁
              cases hA₁ with
              | acc hm => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
              | univ hm _ => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
              | exist _ hc₂ hA₂ =>
                  rw [hnext1, List.mem_singleton] at hc₂; subst hc₂
                  cases hA₂ with
                  | acc hm => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
                  | univ hm _ => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
                  | exist _ hc₃ hA₃ =>
                      rw [hnext2, List.mem_singleton] at hc₃; subst hc₃
                      cases b
                      · cases hA₃ with
                        | acc hm => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
                        | exist hm _ _ => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
                        | univ hm _ => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
                      · rfl
        · intro hb
          subst hb
          refine .exist rfl (by rw [hnext0]; exact List.mem_singleton_self _) ?_
          refine .exist rfl (by rw [hnext1]; exact List.mem_singleton_self _) ?_
          refine .exist rfl (by rw [hnext2]; exact List.mem_singleton_self _) ?_
          exact .acc (by simp [TapeATM.toATM, M, lengthAdviceTapeATM])
  | succ d ih =>
      intro k hk hsub l
      have hlt : k < x.length := by omega
      obtain ⟨h0, h1⟩ := pairWord_read_even x [b] hk
      change inp[2 * k]? = _ at h0
      change inp[2 * k + 1]? = _ at h1
      simp only [hlt, ↓reduceDIte] at h0 h1
      have hnext0 : (M.toATM inp).next ⟨.scan0, 2 * k, 0, l⟩ =
          [⟨.scan1 x[k], 2 * k + 1, 0, writeAt () l 0 ()⟩] := by
        simp [TapeATM.toATM, M, lengthAdviceTapeATM, h0, TapeATM.applyTr, Dir.move,
          Nat.min_eq_right (by omega : 2 * k + 1 ≤ inp.length)]
      set l1 := writeAt () l 0 ()
      have hnext1 : (M.toATM inp).next ⟨.scan1 x[k], 2 * k + 1, 0, l1⟩ =
          [⟨.scan0, 2 * (k + 1), 0, writeAt () l1 0 ()⟩] := by
        simp only [TapeATM.toATM, M, lengthAdviceTapeATM, h1, ↓reduceIte, List.map_cons,
          List.map_nil, TapeATM.applyTr, Dir.move]
        rw [Nat.min_eq_right (by omega : 2 * k + 1 + 1 ≤ inp.length)]
        congr 1
      obtain ⟨hH, hA⟩ := ih (k + 1) (by omega) (by omega) (writeAt () l1 0 ())
      constructor
      · refine Or.inr (Or.inr fun c₁ hc₁ => ?_)
        rw [hnext0, List.mem_singleton] at hc₁; subst hc₁
        refine Or.inr (Or.inr fun c₂ hc₂ => ?_)
        rw [hnext1, List.mem_singleton] at hc₂; subst hc₂
        exact hH
      · constructor
        · intro hAcc
          cases hAcc with
          | acc hm => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
          | univ hm _ => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
          | exist _ hc₁ hAcc₁ =>
              rw [hnext0, List.mem_singleton] at hc₁; subst hc₁
              cases hAcc₁ with
              | acc hm => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
              | univ hm _ => simp [TapeATM.toATM, M, lengthAdviceTapeATM] at hm
              | exist _ hc₂ hAcc₂ =>
                  rw [hnext1, List.mem_singleton] at hc₂; subst hc₂
                  exact hA.mp hAcc₂
        · intro hb
          refine .exist rfl (by rw [hnext0]; exact List.mem_singleton_self _) ?_
          refine .exist rfl (by rw [hnext1]; exact List.mem_singleton_self _) ?_
          exact hA.mpr hb

/-- **Uncountability Witness for `InClockedPSPACEPoly`:** every length-only language
`fun x => f x.length` lies in `InClockedPSPACEPoly` via 1-bit advice `a n := [f n]`, confirming
that `InClockedPSPACEPoly` has cardinality `2^ℵ₀` and cannot be separated by naive countability. -/
theorem lengthLang_inClockedPSPACEPoly (f : ℕ → Bool) :
    InClockedPSPACEPoly (fun x => f x.length) := by
  let eQ : LengthAdviceState ≃ Fin (Fintype.card LengthAdviceState) := Fintype.equivFin _
  let eΓ : Unit ≃ Fin 1 := Fintype.equivFin _
  let C : CanonicalTapeATM :=
    { numStates := Fintype.card LengthAdviceState
      numSym := 1
      states_pos := Fintype.card_pos_iff.mpr ⟨.scan0⟩
      sym_pos := Nat.zero_lt_one
      machine := transportTapeATM eQ eΓ lengthAdviceTapeATM }
  have hDet : lengthAdviceTapeATM.IsDet := by
    refine ⟨fun s => by cases s <;> simp [lengthAdviceTapeATM], fun s a _ => ?_⟩
    cases s with
    | scan0 => cases a <;> simp [lengthAdviceTapeATM]
    | scan1 b => cases a <;> simp [lengthAdviceTapeATM]; split_ifs <;> simp
    | readAdv => cases a with | none => simp [lengthAdviceTapeATM] | some b => cases b <;> simp [lengthAdviceTapeATM]
    | accSt => simp [lengthAdviceTapeATM]
    | rejSt => simp [lengthAdviceTapeATM]
  refine ⟨C, fun n => [f n], fun _ => 1, (tapeATM_transport_equiv eQ eΓ lengthAdviceTapeATM []).1 hDet,
    ⟨1, fun n => by simp⟩, ⟨1, fun _ => by simp⟩, fun x => ?_⟩
  let inp := PNP.BFP05RandomizedAndPromiseModelCore.pairWord x [f x.length]
  obtain ⟨_, hTH, hTS, hTA⟩ := tapeATM_transport_equiv eQ eΓ lengthAdviceTapeATM inp
  obtain ⟨hH, hA⟩ := lengthAdvice_run x (f x.length) 0 (Nat.zero_le _)
  have hSB : (lengthAdviceTapeATM.toATM inp).SpaceBound TCfg.size 1 lengthAdviceTapeATM.init := by
    intro n d hr
    have hstay_all : ∀ s a g tr, tr ∈ lengthAdviceTapeATM.delta s a g → tr.2.2.2 = .stay := by
      intro s a g tr htr
      cases s with
      | scan0 =>
          cases a <;> simp [lengthAdviceTapeATM] at htr <;> rcases htr with rfl <;> rfl
      | scan1 b =>
          cases a with
          | none => simp [lengthAdviceTapeATM] at htr; rcases htr with rfl; rfl
          | some b' =>
              simp only [lengthAdviceTapeATM] at htr
              split_ifs at htr <;> simp at htr <;> rcases htr with rfl <;> rfl
      | readAdv =>
          cases a with
          | none => simp [lengthAdviceTapeATM] at htr; rcases htr with rfl; rfl
          | some b =>
              cases b <;> simp [lengthAdviceTapeATM] at htr <;> rcases htr with rfl <;> rfl
      | accSt => simp [lengthAdviceTapeATM] at htr
      | rejSt => simp [lengthAdviceTapeATM] at htr
    have hw : d.whead = 0 ∧ d.tape.length ≤ 1 := by
      have hgen : ∀ m c d, (lengthAdviceTapeATM.toATM inp).Reach m c d →
          c.whead = 0 → c.tape.length ≤ 1 → d.whead = 0 ∧ d.tape.length ≤ 1 := by
        intro m c d hrm
        induction hrm with
        | refl => intro hw hl; exact ⟨hw, hl⟩
        | step _ hd _ ih =>
            intro hw hl
            simp only [TapeATM.toATM, List.mem_map] at hd
            rcases hd with ⟨tr, htr, rfl⟩
            have hstay := hstay_all _ _ _ _ htr
            apply ih
            · simp [TapeATM.applyTr, hstay, Dir.move, hw]
            · simp [TapeATM.applyTr, writeAt_length, hw]; omega
      exact hgen n _ d hr rfl (by simp [TapeATM.init])
    simp only [TCfg.size, hw.1]
    omega
  have hinit : C.machine.init = transportTCfg eQ eΓ lengthAdviceTapeATM.init := rfl
  refine ⟨⟨2 * x.length + 3, ?_⟩, ?_, ?_⟩
  · rw [hinit]; exact (hTH _ _).mp (by simpa [TapeATM.init, lengthAdviceTapeATM, inp] using hH)
  · rw [hinit]; exact (hTS _ _).mp hSB
  · rw [hinit]; exact (hTA _).symm.trans hA

private instance : Countable Mode :=
  Function.Injective.countable (f := fun m : Mode =>
    match m with | .exist => 0 | .univ => 1 | .acc => 2 | .rej => 3)
    (fun a b h => by cases a <;> cases b <;> simp at h <;> rfl)

private instance : Countable Dir :=
  Function.Injective.countable (f := fun d : Dir =>
    match d with | .left => 0 | .stay => 1 | .right => 2)
    (fun a b h => by cases a <;> cases b <;> simp at h <;> rfl)

private instance : Countable CanonicalTapeATM := by
  let enc : CanonicalTapeATM →
      Σ (p : ℕ × ℕ), (Fin p.1 → Mode) × Fin p.1 × Fin p.2 ×
        (Fin p.1 → Option Bool → Fin p.2 → List (Fin p.1 × Fin p.2 × Dir × Dir)) :=
    fun C => ⟨(C.numStates, C.numSym), C.machine.mode, C.machine.start, C.machine.blank, C.machine.delta⟩
  refine Function.Injective.countable (f := enc) ?_
  intro A B h
  cases A with
  | mk q₁ g₁ hq₁ hg₁ M₁ =>
      cases B with
      | mk q₂ g₂ hq₂ hg₂ M₂ =>
          cases M₁; cases M₂
          dsimp only [enc] at h
          have hp : (q₁, g₁) = (q₂, g₂) := congrArg Sigma.fst h
          rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
          have h2 := eq_of_heq (Sigma.mk.inj h).2
          rcases Prod.mk.inj h2 with ⟨hm, h3⟩
          rcases Prod.mk.inj h3 with ⟨hs, h4⟩
          rcases Prod.mk.inj h4 with ⟨hb, hd⟩
          subst hm; subst hs; subst hb; subst hd
          rfl

private theorem nat_pow_le_two_pow_eventually (k : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, n ^ k + k + 1 < 2 ^ n := by
  let B := k + 4
  have hbase : 2 * B * (2 * B + 2) ≤ 2 ^ (2 * B) := by
    have hgen : ∀ b : ℕ, 4 ≤ b → 2 * b * (2 * b + 2) ≤ 2 ^ (2 * b) := by
      intro b hb
      induction b, hb using Nat.le_induction with
      | base => decide
      | succ m hm ih =>
          have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
            rw [show 2 * (m + 1) = 2 * m + 2 by omega, Nat.pow_add]; ring
          rw [hpow]
          nlinarith
    exact hgen B (by dsimp [B]; omega)
  have hlin : ∀ t : ℕ, 2 * B ≤ t → 2 * B * (t + 2) ≤ 2 ^ t := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => exact hbase
    | succ m hm ih =>
        rw [Nat.pow_succ, Nat.mul_two]
        nlinarith
  refine ⟨2 ^ (2 * B), fun n hn => ?_⟩
  have hn_pos : 0 < n := lt_of_lt_of_le (Nat.two_pow_pos (2 * B)) hn
  have ht_ge : 2 * B ≤ Nat.log2 n := (Nat.le_log2 (by omega)).mpr hn
  set t := Nat.log2 n
  have h2t_le : 2 ^ t ≤ n := Nat.log2_self_le (by omega)
  have hn_lt : n < 2 ^ (t + 1) := (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self t)
  have h2B_le : 2 * B * (t + 2) ≤ n := le_trans (hlin t ht_ge) h2t_le
  have hnk : n ^ k ≤ 2 ^ (k * (t + 1)) := by
    calc n ^ k ≤ (2 ^ (t + 1)) ^ k := Nat.pow_le_pow_left (le_of_lt hn_lt) k
      _ = 2 ^ ((t + 1) * k) := (Nat.pow_mul 2 (t + 1) k).symm
      _ = 2 ^ (k * (t + 1)) := by rw [Nat.mul_comm]
  have hk1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
  have hexp : max (k * (t + 1)) (k + 1) + 1 ≤ n := by
    have h1 : k * (t + 1) + 1 ≤ 2 * B * (t + 2) := by
      dsimp [B]; nlinarith
    have h2 : k + 2 ≤ 2 * B * (t + 2) := by
      dsimp [B]; nlinarith
    omega
  have hpow_max : 2 ^ max (k * (t + 1)) (k + 1) + 2 ^ max (k * (t + 1)) (k + 1) ≤ 2 ^ n := by
    rw [← Nat.mul_two, ← Nat.pow_succ]
    exact Nat.pow_le_pow_right (by decide) hexp
  have hnk' : n ^ k ≤ 2 ^ max (k * (t + 1)) (k + 1) :=
    le_trans hnk (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
  have hk1' : k + 1 < 2 ^ max (k * (t + 1)) (k + 1) :=
    lt_of_lt_of_le hk1 (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  omega

/-- Exact finite-domain Shannon counting lemma: whenever `B + 1 < 2 ^ n`, no single deterministic
`TapeATM` can cover all `2 ^ (2 ^ n)` Boolean functions on `{0, 1}^n` using advice strings of
length at most `B`. -/
theorem shannon_advice_entropy_pigeonhole (M : CanonicalTapeATM) (n B : ℕ)
    (hEnt : B + 1 < 2 ^ n) :
    ∃ f : (Fin n → Bool) → Bool,
      ∀ w : Word, w.length ≤ B →
        ∃ v : Fin n → Bool,
          ((M.machine.toATM (PNP.BFP05RandomizedAndPromiseModelCore.pairWord (List.ofFn v) w)).Accepts
            M.machine.init) ↔ f v = false := by
  let S := (Fortune79.wordsUpTo B).toFinset
  have hScard : S.card ≤ (Fortune79.wordsUpTo B).length := List.toFinset_card_le _
  have hLen : (Fortune79.wordsUpTo B).length < 2 ^ (B + 1) := by
    have hsum : ∀ m : ℕ, (Fortune79.wordsUpTo m).length + 1 = 2 ^ (m + 1) := by
      intro m
      induction m with
      | zero => decide
      | succ m ih =>
          have hstep : (Fortune79.wordsUpTo (m + 1)).length =
              (Fortune79.wordsUpTo m).length + 2 ^ (m + 1) := by
            simp [Fortune79.wordsUpTo, List.length_append, Fortune79.wordsOfLen_length]
          rw [Nat.pow_succ, Nat.mul_two]
          omega
    have := hsum B
    omega
  have hCardLt : S.card < Fintype.card ((Fin n → Bool) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    have hpow : 2 ^ (B + 1) ≤ 2 ^ (2 ^ n) := Nat.pow_le_pow_right (by decide) (le_of_lt hEnt)
    omega
  let evalW : Word → ((Fin n → Bool) → Bool) := fun w v =>
    @decide ((M.machine.toATM
      (PNP.BFP05RandomizedAndPromiseModelCore.pairWord (List.ofFn v) w)).Accepts M.machine.init)
      (Classical.propDecidable _)
  have himg_lt : (S.image evalW).card < (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := by
    calc (S.image evalW).card ≤ S.card := Finset.card_image_le
      _ < Fintype.card ((Fin n → Bool) → Bool) := hCardLt
      _ = (Finset.univ : Finset ((Fin n → Bool) → Bool)).card := (Finset.card_univ).symm
  obtain ⟨f, _, hf_not⟩ := Finset.exists_mem_notMem_of_card_lt_card himg_lt
  refine ⟨f, fun w hw => ?_⟩
  have hwS : w ∈ S := List.mem_toFinset.mpr ((Fortune79.mem_wordsUpTo_iff B w).mpr hw)
  have hne : evalW w ≠ f := fun heq => hf_not (Finset.mem_image.mpr ⟨w, hwS, heq⟩)
  have hex : ∃ v : Fin n → Bool, evalW w v ≠ f v := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  obtain ⟨v, hv⟩ := hex
  refine ⟨v, ?_⟩
  dsimp only [evalW] at hv
  cases hfv : f v with
  | false =>
      have hdt : @decide ((M.machine.toATM
          (PNP.BFP05RandomizedAndPromiseModelCore.pairWord (List.ofFn v) w)).Accepts M.machine.init)
          (Classical.propDecidable _) = true := by
        cases hd : @decide ((M.machine.toATM
            (PNP.BFP05RandomizedAndPromiseModelCore.pairWord (List.ofFn v) w)).Accepts M.machine.init)
            (Classical.propDecidable _) <;> simp_all
      exact ⟨fun _ => rfl, fun _ => @of_decide_eq_true _ (Classical.propDecidable _) hdt⟩
  | true =>
      have hdf : @decide ((M.machine.toATM
          (PNP.BFP05RandomizedAndPromiseModelCore.pairWord (List.ofFn v) w)).Accepts M.machine.init)
          (Classical.propDecidable _) = false := by
        cases hd : @decide ((M.machine.toATM
            (PNP.BFP05RandomizedAndPromiseModelCore.pairWord (List.ofFn v) w)).Accepts M.machine.init)
            (Classical.propDecidable _) <;> simp_all
      exact ⟨fun hAcc => absurd hAcc (@of_decide_eq_false _ (Classical.propDecidable _) hdf),
        fun h => by cases h⟩

/-- **Exact Shannon Advice-Entropy Anti-Collapse (`exists_not_inClockedPSPACEPoly`):**
Diagonalizing over all canonical `(TapeATM, k_adv)` pairs at strictly increasing lengths `n_e`
where `n_e ^ k_adv + k_adv + 1 < 2 ^ n_e` constructs a language `L ∉ InClockedPSPACEPoly`. -/
theorem exists_not_inClockedPSPACEPoly : ∃ L : Word → Bool, ¬ InClockedPSPACEPoly L := by
  have : Nonempty CanonicalTapeATM := ⟨constCanonicalTapeATM false⟩
  obtain ⟨enum, hsurj⟩ := exists_surjective_nat (CanonicalTapeATM × ℕ)
  have hStep : ∀ (k M : ℕ), ∃ n : ℕ, M < n ∧ n ^ k + k + 1 < 2 ^ n := fun k M => by
    obtain ⟨n₀, hn₀⟩ := nat_pow_le_two_pow_eventually k
    exact ⟨max n₀ (M + 1), by omega, hn₀ _ (le_max_left _ _)⟩
  let shannonLen : ℕ → ℕ := Nat.rec
    (Classical.choose (hStep (enum 0).2 0))
    (fun e prev => Classical.choose (hStep (enum (e + 1)).2 prev))
  have hLen_gt : ∀ e : ℕ, shannonLen e < shannonLen (e + 1) := fun e =>
    (Classical.choose_spec (hStep (enum (e + 1)).2 (shannonLen e))).1
  have hLen_ent : ∀ e : ℕ,
      (shannonLen e) ^ (enum e).2 + (enum e).2 + 1 < 2 ^ (shannonLen e) := fun e => by
    cases e with
    | zero => exact (Classical.choose_spec (hStep (enum 0).2 0)).2
    | succ e => exact (Classical.choose_spec (hStep (enum (e + 1)).2 (shannonLen e))).2
  have hLen_strictMono : StrictMono shannonLen := strictMono_nat_of_lt_succ hLen_gt
  let sliceFn (e : ℕ) : (Fin (shannonLen e) → Bool) → Bool :=
    Classical.choose (shannon_advice_entropy_pigeonhole (enum e).1 (shannonLen e)
      ((shannonLen e) ^ (enum e).2 + (enum e).2) (hLen_ent e))
  have hSlice_spec (e : ℕ) : ∀ w : Word, w.length ≤ (shannonLen e) ^ (enum e).2 + (enum e).2 →
      ∃ v : Fin (shannonLen e) → Bool,
        (((enum e).1.machine.toATM
          (PNP.BFP05RandomizedAndPromiseModelCore.pairWord (List.ofFn v) w)).Accepts
          (enum e).1.machine.init) ↔ sliceFn e v = false :=
    Classical.choose_spec (shannon_advice_entropy_pigeonhole (enum e).1 (shannonLen e)
      ((shannonLen e) ^ (enum e).2 + (enum e).2) (hLen_ent e))
  let L : Word → Bool := fun x =>
    @dite Bool (∃ e : ℕ, shannonLen e = x.length) (Classical.propDecidable _)
      (fun h =>
        let e := Classical.choose h
        have he : shannonLen e = x.length := Classical.choose_spec h
        sliceFn e (fun i => x[i.val]'(he ▸ i.isLt)))
      (fun _ => false)
  refine ⟨L, fun hP => ?_⟩
  rcases hP with ⟨M, a, S, _, ⟨kAdv, hkAdv⟩, _, hDec⟩
  obtain ⟨e, he⟩ := hsurj (M, kAdv)
  set n := shannonLen e
  have ha_le : (a n).length ≤ n ^ (enum e).2 + (enum e).2 := by
    have := hkAdv n
    rw [he]
    exact this
  obtain ⟨v, hv⟩ := hSlice_spec e (a n) ha_le
  set x := List.ofFn v
  have hx_len : x.length = n := List.length_ofFn
  have hLx : L x = sliceFn e v := by
    have hex : ∃ e' : ℕ, shannonLen e' = x.length := ⟨e, hx_len.symm⟩
    simp only [L, hex, ↓reduceDIte]
    have hchoose_eq : Classical.choose hex = e :=
      hLen_strictMono.injective ((Classical.choose_spec hex).trans hx_len)
    have hvec : ∀ (e' : ℕ) (he' : shannonLen e' = x.length), e' = e →
        sliceFn e' (fun i => x[i.val]'(he' ▸ i.isLt)) = sliceFn e v := by
      rintro _ he' rfl
      congr 1
      funext i
      simp [x]
    exact hvec (Classical.choose hex) (Classical.choose_spec hex) hchoose_eq
  have hAcc := (hDec x).2.2
  rw [hx_len, hLx] at hAcc
  rw [he] at hv
  have hcontra : (sliceFn e v = true) ↔ (sliceFn e v = false) := hAcc.symm.trans hv
  cases hsv : sliceFn e v <;> simp [hsv] at hcontra

end InhabitednessAndAntiCollapse

end PNP.ClockedClassRefutationAndKernelCore
