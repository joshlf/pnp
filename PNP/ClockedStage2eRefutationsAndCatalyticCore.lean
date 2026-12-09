/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKLS16CatalyticNondetAndHierarchyCore
import PNP.FMST25LossyCatalyticCompressionCore
import PNP.KMPS25CollapsingCatalyticClassesTheorem
import PNP.DalLagoSchoeppLogspaceGoICore
import PNP.Hart78LogSpaceTransducerAndPadCore
import PNP.BCP83MarkovLogSpaceCore
import PNP.GW02PairwiseExtractorAndAvgBPPDerandCore
import PNP.GGR13PseudodeterministicQueryAndClassCore
import PNP.Berman80AlternatingComplexityTheorem
import PNP.Chan16UnconditionalApproxResistanceCore
import PNP.KRRNoSignalingPolytopeDelegationCore
import PNP.ClockedClassRefutationAndKernelCore

/-!
# Soundness Refutations and Shared `Type 0` Clocked Catalytic Core

This module provides additive soundness refutations for six unclocked complexity-class interfaces
together with a canonical `Type 0`, step-local catalytic Turing machine kernel anchored to
`Hart78LogSpaceTransducerAndPadCore` and `BCP83MarkovLogSpaceCore`:

1. **Additive Refutations of Unclocked Complexity Carriers (`Section 1`):**
   - `BKLS16` (`InCNL`, `InZPP`), `KMPS25` (`InL`, `InCL`, `InCUL`, `InCPrL`), and `FMST25`
     (`InDetSpace`, `InCSPACE`, `InLCSPACE` when `∀ n, 2 ≤ sFn n`, paired with the sharp `s = 1`
     parity obstruction `fmst25_s1_sharp_obstruction`), plus `DalLagoSchoepp` (`InCatLogspace`
     collapse refuting `OpenProblem_L_eq_CL`).
   - `GW02` (`InHeurPOnSlice` and all seven predicates in `GW02RarelyWrongAndShortAdviceCore`).
   - `GGR13` (`PsBPPEqFP` and `PromiseBPPCollapsedToP`).
   - `Berman80` (`InSTA_Pres (fun _ => 0) (fun _ => 0)`), `Chan16` (`GapReduction` collapse
     even for non-approximation-resistant `AND_2`), and `KRR` (`InMIPNS`).

2. **Canonical `Type 0` Single-Bit-Head Catalytic Kernel (`Section 2`):**
   - Defines `ClockedCatTM`, `ClockedNDCatTM`, `ClockedProbCatTM`, `ClockedCatSliceTM`, and
     `ClockedRevPartialCatTM` reusing `Hart78LogSpaceTransducerAndPadCore.{TapeSym, HeadMove,
     readInput, applyMove}`, with step-local read/write of a single clean bit and a single
     catalytic bit per transition.
   - Proves exact step-by-step inversion and bit-for-bit catalytic tape restoration via
     `revertExec` (`clocked_pyne_revert_restores_cat_tape`) and explicit `visitedSet` bounds,
     plus a step-preserving embedding into `BCP83MarkovLogSpaceCore.InputProbLogSpaceMachine`.

3. **Countable Anti-Collapse, Step-Local Hierarchy, and Lossy Compression (`Sections 3–5`):**
   - Countable Cantor anti-collapse and `t < n` single-head blindness for clocked catalytic
     classes.
   - Step-local hierarchy `ClockedInL ⊆ ClockedInCL ⊆ ClockedInCUL ⊆ ClockedInCNL ⊆ ClockedInCPrL`
     via the local Gill random-walk bias, complement closure of `ClockedInCPrL`, bounded-BFS
     simulation `ClockedInCNL ⊆ ClockedInZPP`, honest `KMPS25CompressOrComputeEngine`, and
     step-local Vandermonde/Hamming `FMST25` compression equivalences.

## References

- H. Buhrman, M. Koucký, B. Loff, and F. Speelman, *Catalytic Space: Non-determinism and
  Hierarchy*, *STACS 2016* (`doi:10.4230/LIPIcs.STACS.2016.24`) and *TOCS* **62**:116–135, 2018
  (`doi:10.1007/s00224-017-9784-7`).
- M. Folkertsma, I. Mertz, F. Speelman, and Q. Tupker, *Fully Characterizing Lossy Catalytic
  Computation*, *ITCS 2025* (`doi:10.4230/LIPIcs.ITCS.2025.50`).
- M. Koucký, I. Mertz, E. Pyne, and M. Saks, *Catalytic Logspace (Almost) Equals Deterministic
  Logspace*, *FOCS 2025* (`doi:10.1109/FOCS63196.2025.00025`).
- S. Gupta, R. Jain, A. Sharma, and R. Tewari, *Unambiguous Catalytic Computation*, *FSTTCS 2019*
  (`doi:10.4230/LIPIcs.FSTTCS.2019.16`).
- O. Goldreich and A. Wigderson (*RANDOM 2002*, `doi:10.1007/3-540-45726-7_17`); O. Goldreich,
  S. Goldwasser, and D. Ron (*ITCS 2013*, `doi:10.1145/2422436.2422453`); L. Berman (*TCS*
  **12**(1):71–80, 1980, `doi:10.1016/0304-3975(80)90037-7`); S. O. Chan (*JACM* **63**(3), 2016,
  `doi:10.1145/2873054`); Y. T. Kalai, R. Raz, and R. D. Rothblum (*STOC 2014*,
  `doi:10.1145/2591796.2591809`).
-/

set_option autoImplicit false

namespace PNP.ClockedStage2eRefutationsAndCatalyticCore

open scoped BigOperators
open PNP.Hart78LogSpaceTransducerAndPadCore
open PNP.BCP83MarkovLogSpaceCore
open PNP.BKLS16CatalyticNondetAndHierarchyCore
open PNP.FMST25LossyCatalyticCompressionCore
open PNP.KMPS25CollapsingCatalyticClassesTheorem
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.ClockedClassRefutationAndKernelCore

/-- Canonical binary word type (`List Bool`). -/
abbrev Word := List Bool

/-- Parity of a binary word (`true` iff the number of `true` bits is odd). -/
def wordParity (x : Word) : Bool :=
  x.foldl xor false

/-- Parity of `[false]` is `false`. -/
@[simp] theorem wordParity_false : wordParity [false] = false := rfl

/-- Parity of `[true]` is `true`. -/
@[simp] theorem wordParity_true : wordParity [true] = true := rfl

/-! ## Section 1: Legacy Unclocked Carrier Refutations -/

section LegacyRefutations

private def trivDetCat (s c : Nat) (hs : 2 ≤ s) (L : Word → Bool) :
    DetCatMachine s c Word where
  step x cfg :=
    if cfg.1.val = 0 then
      if L x then (⟨1, lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) 2)⟩, cfg.2)
      else (⟨2, by
        have h2 : 4 ≤ 2 ^ s := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs
        omega⟩, cfg.2)
    else cfg
  start := ⟨0, Nat.two_pow_pos s⟩
  halted q := decide (q.val = 1 ∨ q.val = 2)
  accept q := decide (q.val = 1)

private theorem trivDetCat_decides_on (s c e n : Nat) (hs : 2 ≤ s) (L : Word → Bool) :
    DecidesLossyOn (trivDetCat s c hs L) e n (fun x => L x = true) := by
  intro x _
  refine ⟨?_, fun τ => ?_⟩
  · rintro ⟨q, σ⟩ hq
    simp only [trivDetCat, decide_eq_true_eq] at hq ⊢
    have hne0 : q.val ≠ 0 := by omega
    simp [hne0]
  · refine ⟨1, ?_, ?_, ?_⟩
    · simp only [detRun, trivDetCat]
      cases hLx : L x <;> simp
    · simp only [detRun, trivDetCat]
      cases hLx : L x <;> simp [hammingDist_self]
    · simp only [detRun, trivDetCat]
      cases hLx : L x <;> simp

private theorem trivDetCat_decides (L : Word → Bool) (sFn cFn eFn : Nat → Nat)
    (hs : ∀ n, 2 ≤ sFn n) :
    InLCSPACE sFn cFn eFn (fun x => L x = true) :=
  fun n => ⟨trivDetCat (sFn n) (cFn n) (hs n) L, trivDetCat_decides_on (sFn n) (cFn n) (eFn n) n (hs n) L⟩

/-- **Collapse of unclocked `BKLS16` and `KMPS25` catalytic classes:**
every Boolean language `L : Word → Bool` lies unconditionally in `KMPS25.InL`, `InCL`, `InCUL`,
`BKLS16.InCNL`, `KMPS25.InCPrL`, and `BKLS16.InZPP`. -/
theorem refute_bkls16_and_kmps25_six_classes_collapse (L : Word → Bool) :
    let Lp : BKLS16CatalyticNondetAndHierarchyCore.Lang := fun x => L x = true
    KMPS25CollapsingCatalyticClassesTheorem.InL Lp ∧
    KMPS25CollapsingCatalyticClassesTheorem.InCL Lp ∧
    KMPS25CollapsingCatalyticClassesTheorem.InCUL Lp ∧
    BKLS16CatalyticNondetAndHierarchyCore.InCNL Lp ∧
    KMPS25CollapsingCatalyticClassesTheorem.InCPrL Lp ∧
    BKLS16CatalyticNondetAndHierarchyCore.InZPP Lp := by
  intro Lp
  have hInL : KMPS25CollapsingCatalyticClassesTheorem.InL Lp := by
    refine ⟨2, fun n => ?_⟩
    have hclog : 1 ≤ Nat.clog 2 (n + 2) := Nat.clog_pos (by omega) (by omega)
    exact ⟨2, trivDetCat 2 0 (le_refl 2) L, by nlinarith,
      trivDetCat_decides_on 2 0 0 n (le_refl 2) L⟩
  have hCL : KMPS25CollapsingCatalyticClassesTheorem.InCL Lp := l_subset_cl hInL
  have hCUL : KMPS25CollapsingCatalyticClassesTheorem.InCUL Lp := cl_subset_cul hCL
  have hCNL : BKLS16CatalyticNondetAndHierarchyCore.InCNL Lp := cul_subset_cnl hCUL
  have hCPrL : KMPS25CollapsingCatalyticClassesTheorem.InCPrL Lp := cnl_subset_cprl hCNL
  have hZPP : BKLS16CatalyticNondetAndHierarchyCore.InZPP Lp := bkls16_cnl_subset_zpp hCNL
  exact ⟨hInL, hCL, hCUL, hCNL, hCPrL, hZPP⟩

/-- **Collapse of unclocked `FMST25` lossy/lossless/deterministic space classes for `s ≥ 2`:**
whenever `∀ n, 2 ≤ sFn n`, every Boolean language `L` inhabits `InDetSpace sFn`,
`InCSPACE sFn cFn`, and `InLCSPACE sFn cFn eFn`. -/
theorem refute_fmst25_three_classes_collapse (L : Word → Bool) (sFn cFn eFn : Nat → Nat)
    (hs : ∀ n, 2 ≤ sFn n) :
    let Lp : BKLS16CatalyticNondetAndHierarchyCore.Lang := fun x => L x = true
    InDetSpace sFn Lp ∧ InCSPACE sFn cFn Lp ∧ InLCSPACE sFn cFn eFn Lp :=
  ⟨trivDetCat_decides L sFn (fun _ => 0) (fun _ => 0) hs,
   trivDetCat_decides L sFn cFn (fun _ => 0) hs,
   trivDetCat_decides L sFn cFn eFn hs⟩

/-- **Sharp `s = 1` boundary obstruction for `FMST25`:**
at `s = 1` clean bit, `Fin (2 ^ 1)` has only `2` states so `DetAbsorbing` makes non-constant
languages such as `wordParity` impossible at length `1`. -/
theorem fmst25_s1_sharp_obstruction :
    ¬ (∀ L : Word → Bool, InDetSpace (fun _ => 1) (fun x => L x = true)) := by
  intro hall
  obtain ⟨M, hM⟩ := hall wordParity 1
  obtain ⟨habs0, htau0⟩ := hM [false] rfl
  obtain ⟨habs1, htau1⟩ := hM [true] rfl
  let tau0 : Fin 0 → Bool := Fin.elim0
  obtain ⟨t0, ht0_h, _, ht0_a⟩ := htau0 tau0
  obtain ⟨t1, ht1_h, _, ht1_a⟩ := htau1 tau0
  let q0 := (detRun M [false] t0 (M.start, tau0)).1
  let q1 := (detRun M [true] t1 (M.start, tau0)).1
  have hacc0 : M.accept q0 = false := by
    by_contra h
    have htr : M.accept q0 = true := Bool.eq_true_of_not_eq_false h
    exact Bool.false_ne_true (ht0_a.mp htr)
  have hacc1 : M.accept q1 = true := ht1_a.mpr rfl
  have hq_ne : q0 ≠ q1 := by
    intro h
    rw [h, hacc1] at hacc0
    cases hacc0
  have hq0_lt : q0.val < 2 := q0.isLt
  have hq1_lt : q1.val < 2 := q1.isLt
  have hs_lt : M.start.val < 2 := M.start.isLt
  have hq_ne_val : q0.val ≠ q1.val := fun h => hq_ne (Fin.ext h)
  have hcases : M.start = q0 ∨ M.start = q1 := by
    by_cases h0 : M.start.val = q0.val
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (by omega))
  rcases hcases with hs_eq | hs_eq
  · have hmstart : M.halted M.start = true := hs_eq ▸ ht0_h
    have hconst := detRun_halted_const habs1 (cfg := (M.start, tau0)) (t := 0) (t' := t1)
      hmstart (Nat.zero_le t1)
    have hq1_eq : q1 = M.start := by simp [q1, hconst, detRun]
    rw [hq1_eq, hs_eq, hacc0] at hacc1
    cases hacc1
  · have hmstart : M.halted M.start = true := hs_eq ▸ ht1_h
    have hconst := detRun_halted_const habs0 (cfg := (M.start, tau0)) (t := 0) (t' := t0)
      hmstart (Nat.zero_le t0)
    have hq0_eq : q0 = M.start := by simp [q0, hconst, detRun]
    rw [hq0_eq, hs_eq, hacc1] at hacc0
    cases hacc0

/-- **Collapse of unclocked `DalLagoSchoepp.InCatLogspace`:**
every Boolean language inhabits `InCatLogspace`. -/
theorem refute_dallago_inCatLogspace_collapse (L : Word → Bool) :
    PNP.DalLagoSchoeppLogspaceGoICore.InCatLogspace L := by
  refine ⟨fun _ => 2, fun _ => 0, ⟨2, fun n => ?_⟩, fun n => ?_⟩
  · have hlog : 0 ≤ Nat.log 2 (n + 2) := Nat.zero_le _
    dsimp only
    exact ⟨by omega, Nat.zero_le _⟩
  · let M : PNP.BCKLS14.CatMachine 2 0 Word :=
      { step := fun x cfg =>
          if cfg.1.val = 0 then
            if decide (x.length = n) && L x then (⟨1, by omega⟩, cfg.2)
            else (⟨2, by omega⟩, cfg.2)
          else cfg
        start := ⟨0, by omega⟩
        halted := fun q => q.val = 1 ∨ q.val = 2
        accept := fun q => q.val = 1 }
    refine ⟨M, ?_, fun x τ => ⟨1, ?_, ?_, ?_⟩⟩
    · intro x q τ hq
      have hne : q.val ≠ 0 := by rcases hq with h | h <;> omega
      simp [M, hne]
    · change (M.step x (M.start, τ)).1.val = 1 ∨ (M.step x (M.start, τ)).1.val = 2
      cases hcond : decide (x.length = n) && L x <;> simp [M, hcond]
    · change (M.step x (M.start, τ)).2 = τ
      cases hcond : decide (x.length = n) && L x <;> simp [M, hcond]
    · change ((M.step x (M.start, τ)).1.val = 1 ↔ x.length = n ∧ L x = true)
      cases hcond : decide (x.length = n) && L x with
      | false =>
          dsimp only [M, BCKLS14.CatMachine.start]
          rw [ite_eq_left rfl, hcond]
          simp only [Bool.false_eq_true, ↓reduceIte, OfNat.ofNat_ne_one, false_iff]
          intro ⟨hlen, hLx⟩
          simp [hlen, hLx] at hcond
      | true =>
          dsimp only [M, BCKLS14.CatMachine.start]
          rw [ite_eq_left rfl, hcond]
          simp only [↓reduceIte, true_iff]
          have ⟨h1, h2⟩ := Bool.and_eq_true_iff.mp hcond
          exact ⟨of_decide_eq_true h1, h2⟩

/-- **Refutation of unclocked `DalLagoSchoepp.OpenProblem_L_eq_CL`:**
because `InCatLogspace` contains every Boolean language while `InBM_L ⊆ InBM_P` omits a Cantor
diagonal language (`exists_not_inBM_P`), `OpenProblem_L_eq_CL` is unconditionally false. -/
theorem refute_dallago_openProblem_L_eq_CL :
    ¬ PNP.DalLagoSchoeppLogspaceGoICore.OpenProblem_L_eq_CL := by
  intro hOpen
  obtain ⟨L, hNotP⟩ := exists_not_inBM_P
  have hCat : PNP.DalLagoSchoeppLogspaceGoICore.InCatLogspace L :=
    refute_dallago_inCatLogspace_collapse L
  have hL : PNP.ConsFreePrograms.InBM_L L := (hOpen L).mpr hCat
  exact hNotP (PNP.ConsFreePrograms.inBM_L_implies_inBM_P hL)

private theorem gw02_probEvent_const_false {α : Type} [Fintype α]
    (D : PNP.NisanZuckermanExtractorCore.Dist α) :
    PNP.NisanZuckermanExtractorCore.probEvent D (fun _ => false) = 0 := by
  unfold PNP.NisanZuckermanExtractorCore.probEvent
  simp

/-- **Collapse of unclocked `GW02.InHeurPOnSlice`:**
because `InHeurPOnSlice` lacks a circuit or step-clock bound on `D`, setting `D := L` inhabits
`InHeurPOnSlice L k s` for every slice language `L` and all `(k, s)`. -/
theorem refute_gw02_inHeurPOnSlice_collapse {n : Nat} (L : (Fin n → Bool) → Bool) (k s : Nat) :
    PNP.GW02PairwiseExtractorAndAvgBPPDerandCore.InHeurPOnSlice L k s := by
  refine ⟨L, ?_, fun t X _ => ?_⟩
  · have hzero : PNP.GW02RarelyWrongAndShortAdviceCore.ErrorFracOnUniform L L n = 0 :=
      (PNP.GW02RarelyWrongAndShortAdviceCore.errorFracOnUniform_eq_zero_iff L L).mpr fun _ => rfl
    rw [hzero]
    positivity
  · have hzero : PNP.NisanZuckermanExtractorCore.probEvent X (fun x => L x != L x) = 0 := by
      simpa using gw02_probEvent_const_false X
    rw [hzero]
    positivity

/-- **Collapse of all seven sibling unclocked predicates in `GW02RarelyWrongAndShortAdviceCore`:**
`InBPPOnSlice`, `InBPPWithError`, `InBPP`, `HasRarelyWrongDetSimOnSlice`, `HasRarelyWrongDetSim`,
`HasTypicalGoodAdviceOnSlice`, and `HasTypicalGoodAdvice` hold for every language without clocks. -/
theorem refute_gw02_seven_sibling_predicates_collapse
    {n m r : Nat} (L0 : (Fin n → Bool) → Bool)
    (L : ∀ k, (Fin k → Bool) → Bool) (rFn α : Nat → Nat)
    (η ε δ : ℚ) (hη : 0 ≤ η) (hε : 0 ≤ ε) (hδ : 0 ≤ δ)
    (ηFn εFn δFn : Nat → ℚ)
    (hηFn : ∀ k, 0 ≤ ηFn k) (hεFn : ∀ k, 0 ≤ εFn k) (hδFn : ∀ k, 0 ≤ δFn k) :
    PNP.GW02RarelyWrongAndShortAdviceCore.InBPPOnSlice L0 r η ∧
    PNP.GW02RarelyWrongAndShortAdviceCore.InBPPWithError L rFn ηFn ∧
    PNP.GW02RarelyWrongAndShortAdviceCore.InBPP L rFn ∧
    PNP.GW02RarelyWrongAndShortAdviceCore.HasRarelyWrongDetSimOnSlice L0 ε ∧
    PNP.GW02RarelyWrongAndShortAdviceCore.HasRarelyWrongDetSim L εFn ∧
    PNP.GW02RarelyWrongAndShortAdviceCore.HasTypicalGoodAdviceOnSlice L0 m δ ∧
    PNP.GW02RarelyWrongAndShortAdviceCore.HasTypicalGoodAdvice L α δFn := by
  have hBppSlice : ∀ {k r'} (Lk : (Fin k → Bool) → Bool) {η'} (h : 0 ≤ η'),
      PNP.GW02RarelyWrongAndShortAdviceCore.InBPPOnSlice Lk r' η' := by
    intro k r' Lk η' h
    refine ⟨{ eval := fun x _ => Lk x }, fun x => ?_⟩
    have hzero : ({ eval := fun x _ => Lk x } :
        PNP.GW02RarelyWrongAndShortAdviceCore.RandAlg k r').errProb Lk x = 0 := by
      unfold PNP.GW02RarelyWrongAndShortAdviceCore.RandAlg.errProb
      simpa using gw02_probEvent_const_false _
    rw [hzero]
    exact h
  have hDetSlice : ∀ {k} (Lk : (Fin k → Bool) → Bool) {ε'} (h : 0 ≤ ε'),
      PNP.GW02RarelyWrongAndShortAdviceCore.HasRarelyWrongDetSimOnSlice Lk ε' := by
    intro k Lk ε' h
    refine ⟨Lk, ?_⟩
    rw [(PNP.GW02RarelyWrongAndShortAdviceCore.errorFracOnUniform_eq_zero_iff Lk Lk).mpr fun _ => rfl]
    exact h
  have hAdvSlice : ∀ {k m'} (Lk : (Fin k → Bool) → Bool) {δ'} (h : 0 ≤ δ'),
      PNP.GW02RarelyWrongAndShortAdviceCore.HasTypicalGoodAdviceOnSlice Lk m' δ' := by
    intro k m' Lk δ' h
    refine ⟨fun x _ => Lk x, ?_⟩
    unfold PNP.GW02RarelyWrongAndShortAdviceCore.badAdviceFrac
    have hzero : PNP.NisanZuckermanExtractorCore.probEvent
        (PNP.NisanZuckermanExtractorCore.unifDist (Fin m' → Bool))
        (fun a => !(PNP.GW02RarelyWrongAndShortAdviceCore.isGoodAdvice
          (fun x _ => Lk x) Lk a)) = 0 := by
      unfold PNP.NisanZuckermanExtractorCore.probEvent
      simp [PNP.GW02RarelyWrongAndShortAdviceCore.isGoodAdvice]
    rw [hzero]
    exact h
  exact ⟨hBppSlice L0 hη, fun k => hBppSlice (L k) (hηFn k),
    fun k => hBppSlice (L k) (by norm_num),
    hDetSlice L0 hε, fun k => hDetSlice (L k) (hεFn k),
    hAdvSlice L0 hδ, fun k => hAdvSlice (L k) (hδFn k)⟩

/-- **Collapse of unclocked `GGR13` `PsBPPEqFP` and `PromiseBPPCollapsedToP`:**
both predicates hold unconditionally without any clock or verifier bound. -/
theorem refute_ggr13_psbpp_and_promise_collapse :
    PNP.GGR13PseudodeterministicQueryAndClassCore.PsBPPEqFP ∧
    PNP.GGR13PseudodeterministicQueryAndClassCore.PromiseBPPCollapsedToP := by
  classical
  refine ⟨fun R _ => ⟨{
    solve := fun x => if h : R.dom x then (R.total x h).choose else []
    sound := fun x hx => by
      rw [dite_eq_left hx]
      exact (R.total x hx).choose_spec
  }⟩, fun P _ => ⟨fun x => decide (P.yes x), fun x => ⟨fun hy => by simp [hy], fun hn => ?_⟩⟩⟩
  simp only [decide_eq_false_iff_not]
  intro hy
  exact P.disjoint x ⟨hy, hn⟩

/-- **Collapse of unclocked `Berman80.InSTA_Pres`:**
because the configuration space `C` and transition graph `M` depend arbitrarily on `φ`, a
`1`-state depth-`0` `ATM` unconditionally witnesses `InSTA_Pres (fun _ => 0) (fun _ => 0)`. -/
theorem refute_berman80_inSTA_Pres_collapse :
    PNP.Berman80AlternatingComplexityTheorem.InSTA_Pres (fun _ => 0) (fun _ => 0) := by
  intro φ
  let M : PNP.CKSAlternatingTMCore.ATM Unit :=
    { mode := fun _ => if PNP.Berman80AlternatingComplexityTheorem.decidePresburger φ then .acc else .rej
      next := fun _ => [] }
  refine ⟨Unit, M, (), 0, fun _ => by simp [M], ?_, Nat.zero_le _, fun path => ?_, ?_⟩
  · dsimp only [PNP.CKSAlternatingTMCore.ATM.HaltsIn]
    cases PNP.Berman80AlternatingComplexityTheorem.decidePresburger φ <;> simp [M]
  · cases path with
    | nil => simp [PNP.Berman80AlternatingComplexityTheorem.traceAlts]
    | cons i is => simp [PNP.Berman80AlternatingComplexityTheorem.traceAlts, M]
  · have hiff := PNP.Berman80AlternatingComplexityTheorem.decidePresburger_iff_evalPres φ
    rw [← hiff]
    cases hb : PNP.Berman80AlternatingComplexityTheorem.decidePresburger φ <;>
      simp [M, PNP.CKSAlternatingTMCore.ATM.eval, hb]

private def consBitVec {k : Nat} (b : Bool) (v : Fin k → Bool) : Fin (k + 1) → Bool :=
  Fin.cases b v

private theorem consBitVec_injective {k : Nat} (b : Bool) :
    Function.Injective (consBitVec (k := k) b) := by
  intro u v h
  funext i
  have hi := congrFun h i.succ
  simpa [consBitVec] using hi

private def allVecs : (k : Nat) → List (Fin k → Bool)
  | 0 => [Fin.elim0]
  | k + 1 =>
    (allVecs k).map (consBitVec false) ++
    (allVecs k).map (consBitVec true)

private theorem allVecs_length : ∀ k : Nat, (allVecs k).length = 2 ^ k
  | 0 => rfl
  | k + 1 => by
      simp [allVecs, allVecs_length k, pow_succ]
      ring

private theorem mem_allVecs : ∀ (k : Nat) (v : Fin k → Bool), v ∈ allVecs k
  | 0, v => by
      have hv : v = Fin.elim0 := Subsingleton.elim v Fin.elim0
      simp [allVecs, hv]
  | k + 1, v => by
      have hv : v = consBitVec (v 0) (fun i : Fin k => v i.succ) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      rw [hv]
      simp only [allVecs, List.mem_append, List.mem_map]
      cases v 0 with
      | false => left; exact ⟨_, mem_allVecs k _, rfl⟩
      | true => right; exact ⟨_, mem_allVecs k _, rfl⟩

private theorem nodup_allVecs : ∀ k : Nat, (allVecs k).Nodup
  | 0 => List.nodup_singleton _
  | k + 1 => by
      simp only [allVecs]
      rw [List.nodup_append]
      refine ⟨(nodup_allVecs k).map (consBitVec_injective false),
        (nodup_allVecs k).map (consBitVec_injective true), ?_⟩
      intro x hx1 y hx2 heq
      simp only [List.mem_map] at hx1 hx2
      obtain ⟨u, _, rfl⟩ := hx1
      obtain ⟨v, _, rfl⟩ := hx2
      have h0 := congrFun heq 0
      simp [consBitVec] at h0

private theorem countP_allVecs (k : Nat) (p : (Fin k → Bool) → Bool) :
    (allVecs k).countP p = (Finset.univ.filter fun v : Fin k → Bool => p v = true).card := by
  rw [List.countP_eq_length_filter]
  have hnd : ((allVecs k).filter p).Nodup := (nodup_allVecs k).filter p
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext v
  simp [mem_allVecs k v]

/-- **Collapse of unclocked `Chan16.GapReduction`:**
for every `L : Word → Bool`, every `k ≥ 1`, and every satisfiable `P : (Fin k → Bool) → Bool`,
`Nonempty (Chan16.GapReduction L k P 1 (predDensity P))` holds unconditionally. -/
theorem refute_chan16_gapReduction_collapse (L : Word → Bool) {k : Nat}
    (P : (Fin k → Bool) → Bool) (w : Fin k → Bool) (hw : P w = true) :
    Nonempty (PNP.Chan16UnconditionalApproxResistanceCore.GapReduction L k P 1
      (PNP.Chan16UnconditionalApproxResistanceCore.predDensity P)) := by
  let yesInst : PNP.Chan16UnconditionalApproxResistanceCore.BInstance k k :=
    { cons := [{ scope := id, shift := w }] }
  let noInst : PNP.Chan16UnconditionalApproxResistanceCore.BInstance k k :=
    { cons := (allVecs k).map fun s => { scope := id, shift := s } }
  refine ⟨{
    nvars := fun _ => k
    inst := fun x => if L x then yesInst else noInst
    scope_inj := fun x C hC => by
      cases hLx : L x with
      | true =>
          simp only [hLx, ↓reduceIte, yesInst, List.mem_singleton] at hC
          subst hC
          exact Function.injective_id
      | false =>
          simp only [hLx, Bool.false_eq_true, ↓reduceIte, noInst, List.mem_map] at hC
          rcases hC with ⟨s, _, rfl⟩
          exact Function.injective_id
    nonempty := fun x => by
      cases hLx : L x with
      | true => simp [yesInst]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, noInst, List.length_map, allVecs_length]
          exact Nat.two_pow_pos k
    complete := fun x hLx => by
      simp only [hLx, ↓reduceIte, yesInst]
      refine ⟨fun _ => false, ?_⟩
      have hlv : ({ scope := id, shift := w } :
          PNP.Chan16UnconditionalApproxResistanceCore.BConstraint k k).localView (fun _ => false) = w := by
        funext i
        simp [PNP.Chan16UnconditionalApproxResistanceCore.BConstraint.localView]
      have hsat : ({ scope := id, shift := w } :
          PNP.Chan16UnconditionalApproxResistanceCore.BConstraint k k).sat P (fun _ => false) =
          true := by
        simpa only [PNP.Chan16UnconditionalApproxResistanceCore.BConstraint.sat, hlv] using hw
      simp [PNP.Chan16UnconditionalApproxResistanceCore.satCount, hsat]
    sound := fun x hLx a => by
      simp only [hLx, Bool.false_eq_true, ↓reduceIte, noInst]
      have hsat_count :
          PNP.Chan16UnconditionalApproxResistanceCore.satCount P noInst a =
            PNP.Chan16UnconditionalApproxResistanceCore.predCard P := by
        unfold PNP.Chan16UnconditionalApproxResistanceCore.satCount
          PNP.Chan16UnconditionalApproxResistanceCore.predCard
        simp only [noInst, List.countP_map]
        have hcomp :
            ((fun C : PNP.Chan16UnconditionalApproxResistanceCore.BConstraint k k => C.sat P a) ∘
              fun s => ({ scope := id, shift := s } :
                PNP.Chan16UnconditionalApproxResistanceCore.BConstraint k k)) =
              fun s => P (fun i => xor (a i) (s i)) := by
          funext s
          rfl
        rw [hcomp, countP_allVecs]
        refine Finset.card_bij (fun s _ => fun i => xor (a i) (s i)) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          exact hs
        · intro s₁ _ s₂ _ heq
          funext i
          have h := congrFun heq i
          cases ha : a i <;> cases hs1 : s₁ i <;> cases hs2 : s₂ i <;>
            simp [ha, hs1, hs2] at h ⊢
        · intro v hv
          have heq : (fun i => xor (a i) (xor (a i) (v i))) = v := by
            funext i
            cases a i <;> cases v i <;> rfl
          refine ⟨fun i => xor (a i) (v i), ?_, heq⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
          rwa [heq]
      rw [hsat_count]
      simp only [List.length_map, allVecs_length,
        PNP.Chan16UnconditionalApproxResistanceCore.predDensity]
      have h2k : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
      have hne : (2 : ℚ) ^ k ≠ 0 := ne_of_gt h2k
      simp only [Nat.cast_pow, Nat.cast_ofNat]
      rw [div_mul_cancel₀ _ hne]
    sizeBound := ⟨k + 2 ^ k + 1, 0, fun x => by
      cases L x with
      | true => simp [yesInst]
      | false => simp [noInst, allVecs_length]⟩
  }⟩

/-- **Non-approximation-resistant `AND_2` falsely collapses under unclocked `Chan16`:**
for any `L : Word → Bool`, `AND_2` (`predDensity = 1 / 4`) falsely realizes a `(1, 1/4)` gap
reduction from `L`. -/
theorem refute_chan16_and2_falsely_approx_resistant (L : Word → Bool) :
    let and2 : (Fin 2 → Bool) → Bool := fun x => x 0 && x 1
    PNP.Chan16UnconditionalApproxResistanceCore.predDensity and2 = (1 : ℚ) / 4 ∧
    Nonempty (PNP.Chan16UnconditionalApproxResistanceCore.GapReduction L 2 and2 1
      (PNP.Chan16UnconditionalApproxResistanceCore.predDensity and2)) := by
  intro and2
  refine ⟨?_, refute_chan16_gapReduction_collapse L and2 (fun _ => true) rfl⟩
  unfold PNP.Chan16UnconditionalApproxResistanceCore.predDensity
    PNP.Chan16UnconditionalApproxResistanceCore.predCard
  have hcard : (Finset.univ.filter fun x : Fin 2 → Bool => and2 x = true).card = 1 := by
    have heq : (Finset.univ.filter fun x : Fin 2 → Bool => and2 x = true) =
        ({fun _ => true} : Finset (Fin 2 → Bool)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Bool.and_eq_true, and2]
      constructor
      · intro ⟨h0, h1⟩
        funext i
        fin_cases i <;> assumption
      · intro h
        subst h
        exact ⟨rfl, rfl⟩
    rw [heq, Finset.card_singleton]
  rw [hcard]
  norm_num

/-- **Collapse of unclocked `KRR.InMIPNS`:**
every `BoolLang` lies in `InMIPNS L 1 1 1 1 0` unconditionally. -/
theorem refute_krr_inMIPNS_collapse
    (L : PNP.FL93PublicCoinInteractiveCore.BoolLang) :
    PNP.KRRNoSignalingPolytopeDelegationCore.InMIPNS L
      (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 0 := by
  classical
  let F : PNP.KRRNoSignalingPolytopeDelegationCore.MIPNSFamily
      (fun _ => 1) (fun _ => 1) (fun _ => 1) :=
    { game := fun n x =>
        { prior := fun _ => 1
          prior_nonneg := fun _ => by norm_num
          prior_sum_one := by simp
          pred := fun _ _ => decide (L n x) } }
  refine ⟨F, fun n x hL => ?_, fun n x hnL ν _ => ?_⟩
  · let M : PNP.KRRNoSignalingPolytopeDelegationCore.ClassicalMixture 1 1 1 :=
      { terms := [(1, fun _ _ => 0)]
        weights_nonneg := fun p hp => by simp at hp; rcases hp with rfl; norm_num
        weights_sum_one := by simp }
    refine ⟨M, ?_⟩
    unfold PNP.KRRNoSignalingPolytopeDelegationCore.gameValue
    simp only [F, M]
    have hp : decide (L n x) = true := decide_eq_true hL
    simp only [hp, ↓reduceIte, PNP.KRRNoSignalingPolytopeDelegationCore.ClassicalMixture.toStrategy,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, one_mul]
    simp [PNP.KRRNoSignalingPolytopeDelegationCore.detStrategy]
  · unfold PNP.KRRNoSignalingPolytopeDelegationCore.gameValue
    simp only [F]
    have hp : decide (L n x) = false := decide_eq_false hnL
    simp [hp]

/-- **Consolidated unconditional refutation of all six legacy unclocked carriers.** -/
theorem stage2e_all_six_legacy_carrier_refutations :
    (∀ L : Word → Bool,
      let Lp : BKLS16CatalyticNondetAndHierarchyCore.Lang := fun x => L x = true
      KMPS25CollapsingCatalyticClassesTheorem.InL Lp ∧
      KMPS25CollapsingCatalyticClassesTheorem.InCL Lp ∧
      KMPS25CollapsingCatalyticClassesTheorem.InCUL Lp ∧
      BKLS16CatalyticNondetAndHierarchyCore.InCNL Lp ∧
      KMPS25CollapsingCatalyticClassesTheorem.InCPrL Lp ∧
      BKLS16CatalyticNondetAndHierarchyCore.InZPP Lp) ∧
    (¬ PNP.DalLagoSchoeppLogspaceGoICore.OpenProblem_L_eq_CL) ∧
    (∀ {n : Nat} (L : (Fin n → Bool) → Bool) (k s : Nat),
      PNP.GW02PairwiseExtractorAndAvgBPPDerandCore.InHeurPOnSlice L k s) ∧
    (PNP.GGR13PseudodeterministicQueryAndClassCore.PsBPPEqFP ∧
      PNP.GGR13PseudodeterministicQueryAndClassCore.PromiseBPPCollapsedToP) ∧
    PNP.Berman80AlternatingComplexityTheorem.InSTA_Pres (fun _ => 0) (fun _ => 0) ∧
    (∀ L : Word → Bool,
      Nonempty (PNP.Chan16UnconditionalApproxResistanceCore.GapReduction L 2
        (fun x => x 0 && x 1) 1 (1 / 4))) ∧
    (∀ L : PNP.FL93PublicCoinInteractiveCore.BoolLang,
      PNP.KRRNoSignalingPolytopeDelegationCore.InMIPNS L
        (fun _ => 1) (fun _ => 1) (fun _ => 1) 1 0) :=
  ⟨refute_bkls16_and_kmps25_six_classes_collapse,
   refute_dallago_openProblem_L_eq_CL,
   fun L k s => refute_gw02_inHeurPOnSlice_collapse L k s,
   refute_ggr13_psbpp_and_promise_collapse,
   refute_berman80_inSTA_Pres_collapse,
   fun L => by
     have h := refute_chan16_and2_falsely_approx_resistant L
     exact h.1 ▸ h.2,
   refute_krr_inMIPNS_collapse⟩

end LegacyRefutations

/-! ## Section 2: Canonical `Type 0` Single-Bit-Head Catalytic Kernel -/

section CatalyticKernel

/-- Read a single bit from a finite bit tape `Fin L → Bool` at head index `pos : Fin (max L 1)`,
returning `false` if `L = 0`. -/
def readTapeBit {L : Nat} (tape : Fin L → Bool) (pos : Fin (max L 1)) : Bool :=
  if h : pos.val < L then tape ⟨pos.val, h⟩ else false

/-- Write a single bit into a finite bit tape `Fin L → Bool` at head index `pos : Fin (max L 1)`,
leaving all other coordinates unchanged. -/
def writeTapeBit {L : Nat} (tape : Fin L → Bool) (pos : Fin (max L 1)) (b : Bool) :
    Fin L → Bool :=
  fun i => if i.val = pos.val then b else tape i

/-- Reading immediately after writing at an in-bounds head index returns the written bit. -/
@[simp] theorem readTapeBit_writeTapeBit {L : Nat} (tape : Fin L → Bool)
    (pos : Fin (max L 1)) (b : Bool) (h : pos.val < L) :
    readTapeBit (writeTapeBit tape pos b) pos = b := by
  simp [readTapeBit, writeTapeBit, h]

/-- Writing back the currently read bit leaves a finite bit tape unchanged. -/
theorem writeTapeBit_readTapeBit {L : Nat} (tape : Fin L → Bool)
    (pos : Fin (max L 1)) (h : pos.val < L) :
    writeTapeBit tape pos (readTapeBit tape pos) = tape := by
  funext i
  simp only [writeTapeBit, readTapeBit, h, ↓reduceDIte]
  split_ifs with heq
  · congr 1; exact Fin.ext heq.symm
  · rfl

/-- Writing twice at the same head position overwrites the first write. -/
theorem writeTapeBit_writeTapeBit {L : Nat} (tape : Fin L → Bool)
    (pos : Fin (max L 1)) (b₁ b₂ : Bool) :
    writeTapeBit (writeTapeBit tape pos b₁) pos b₂ = writeTapeBit tape pos b₂ := by
  funext i
  simp only [writeTapeBit]
  split_ifs <;> rfl

/-- Bounded single-cell head update clamped to `[0, max L 1 - 1]`. -/
def stepBoundedHead (L : Nat) (pos : Fin (max L 1)) : HeadMove → Fin (max L 1)
  | .left => ⟨pos.val - 1, by omega⟩
  | .stay => pos
  | .right => if h : pos.val + 1 < max L 1 then ⟨pos.val + 1, h⟩ else pos

/-- Bounded two-way read-only input head update over `⊢ x ⊣` (`[0, len + 1]`). -/
def stepInputHead (len : Nat) (pos : Fin (len + 2)) (mv : HeadMove) : Fin (len + 2) :=
  ⟨applyMove len pos.val mv, Nat.lt_succ_of_le (applyMove_le (Nat.le_of_lt_succ pos.isLt) mv)⟩

/-- Clean portion of a catalytic Turing machine configuration on inputs of length `n` with `S`
clean work-tape bits and `C` catalytic tape bits. -/
structure CleanCatCfg (Q n S C : Nat) where
  -- Finite control state.
  state : Fin Q
  -- Two-way input head on `⊢ x ⊣`.
  inHead : Fin (n + 2)
  -- Work-tape head position.
  workHead : Fin (max S 1)
  -- Catalytic-tape head position.
  catHead : Fin (max C 1)
  -- Clean work-tape contents.
  workTape : Fin S → Bool

/-- Full configuration of a catalytic Turing machine (`CleanCatCfg` plus catalytic tape). -/
structure CatCfg (Q n S C : Nat) where
  -- Finite control state.
  state : Fin Q
  -- Two-way input head on `⊢ x ⊣`.
  inHead : Fin (n + 2)
  -- Work-tape head position.
  workHead : Fin (max S 1)
  -- Catalytic-tape head position.
  catHead : Fin (max C 1)
  -- Clean work-tape contents.
  workTape : Fin S → Bool
  -- Catalytic tape contents.
  catTape : Fin C → Bool

/-- Extensionality for `CleanCatCfg`. -/
@[ext] theorem CleanCatCfg.ext {Q n S C : Nat} {a b : CleanCatCfg Q n S C}
    (hs : a.state = b.state) (hi : a.inHead = b.inHead) (hw : a.workHead = b.workHead)
    (hc : a.catHead = b.catHead) (ht : a.workTape = b.workTape) : a = b := by
  cases a; cases b; simp_all

/-- Extensionality for `CatCfg`. -/
@[ext] theorem CatCfg.ext {Q n S C : Nat} {a b : CatCfg Q n S C}
    (hs : a.state = b.state) (hi : a.inHead = b.inHead) (hw : a.workHead = b.workHead)
    (hc : a.catHead = b.catHead) (ht : a.workTape = b.workTape)
    (hcat : a.catTape = b.catTape) : a = b := by
  cases a; cases b; simp_all

/-- Equivalence between `CleanCatCfg Q n S C` and its flat tuple representation. -/
def cleanCatCfgEquiv (Q n S C : Nat) :
    CleanCatCfg Q n S C ≃
      Fin Q × Fin (n + 2) × Fin (max S 1) × Fin (max C 1) × (Fin S → Bool) where
  toFun c := (c.state, c.inHead, c.workHead, c.catHead, c.workTape)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩
  left_inv c := by cases c; rfl
  right_inv t := by rcases t with ⟨_, _, _, _, _⟩; rfl

/-- Equivalence splitting `CatCfg Q n S C` into `(CleanCatCfg Q n S C) × (Fin C → Bool)`. -/
def catCfgSplitEquiv (Q n S C : Nat) :
    CatCfg Q n S C ≃ CleanCatCfg Q n S C × (Fin C → Bool) where
  toFun c := (⟨c.state, c.inHead, c.workHead, c.catHead, c.workTape⟩, c.catTape)
  invFun p := ⟨p.1.state, p.1.inHead, p.1.workHead, p.1.catHead, p.1.workTape, p.2⟩
  left_inv c := by cases c; rfl
  right_inv p := by rcases p with ⟨⟨_, _, _, _, _⟩, _⟩; rfl

instance (Q n S C : Nat) : Fintype (CleanCatCfg Q n S C) :=
  Fintype.ofEquiv _ (cleanCatCfgEquiv Q n S C).symm

instance (Q n S C : Nat) : Fintype (CatCfg Q n S C) :=
  Fintype.ofEquiv _ (catCfgSplitEquiv Q n S C).symm

instance (Q n S C : Nat) : DecidableEq (CleanCatCfg Q n S C) :=
  fun a b => decidable_of_iff (cleanCatCfgEquiv Q n S C a = cleanCatCfgEquiv Q n S C b)
    (cleanCatCfgEquiv Q n S C).injective.eq_iff

instance (Q n S C : Nat) : DecidableEq (CatCfg Q n S C) :=
  fun a b => decidable_of_iff (catCfgSplitEquiv Q n S C a = catCfgSplitEquiv Q n S C b)
    (catCfgSplitEquiv Q n S C).injective.eq_iff

/-- Exact cardinality of the clean configuration space `CleanCatCfg Q n S C`. -/
theorem card_cleanCatCfg (Q n S C : Nat) :
    Fintype.card (CleanCatCfg Q n S C) = Q * (n + 2) * max S 1 * max C 1 * 2 ^ S := by
  rw [Fintype.card_congr (cleanCatCfgEquiv Q n S C)]
  simp [Fintype.card_prod, Fintype.card_bool]
  ring

/-- Exact cardinality of the full configuration space `CatCfg Q n S C`. -/
theorem card_catCfg (Q n S C : Nat) :
    Fintype.card (CatCfg Q n S C) = Q * (n + 2) * max S 1 * max C 1 * 2 ^ S * 2 ^ C := by
  rw [Fintype.card_congr (catCfgSplitEquiv Q n S C), Fintype.card_prod, card_cleanCatCfg]
  simp [Fintype.card_bool]

/-- Local single-step transition action on control state, input head, work cell/head, and catalytic
cell/head. -/
structure CatTrans (Q : Nat) where
  -- Next finite control state.
  nextState : Fin Q
  -- Read-only input head movement.
  inMove : HeadMove
  -- Bit written to `workTape[workHead]`.
  writeWork : Bool
  -- Work-tape head movement.
  workMove : HeadMove
  -- Bit written to `catTape[catHead]`.
  writeCat : Bool
  -- Catalytic-tape head movement.
  catMove : HeadMove
  deriving DecidableEq

/-- Strictly local transition table for a finite-state single-bit-head catalytic Turing machine:
reads only `(state, readInput x inHead, workBit, catBit)` and returns a `CatTrans Q`. -/
abbrev CatDelta (Q : Nat) : Type :=
  Fin Q → TapeSym → Bool → Bool → CatTrans Q

/-- Apply a local transition table `δ` to configuration `cfg` on read-only input `x`. -/
def applyCatDelta {Q S C : Nat} (δ : CatDelta Q) (x : Word) (cfg : CatCfg Q x.length S C) :
    CatCfg Q x.length S C :=
  let tr := δ cfg.state (readInput x cfg.inHead.val) (readTapeBit cfg.workTape cfg.workHead)
    (readTapeBit cfg.catTape cfg.catHead)
  { state := tr.nextState
    inHead := stepInputHead x.length cfg.inHead tr.inMove
    workHead := stepBoundedHead S cfg.workHead tr.workMove
    catHead := stepBoundedHead C cfg.catHead tr.catMove
    workTape := writeTapeBit cfg.workTape cfg.workHead tr.writeWork
    catTape := writeTapeBit cfg.catTape cfg.catHead tr.writeCat }

/-- Construct the initial clean configuration for state `q0` at input length `n` and work/cat
dimensions `(S, C)`. -/
def initCleanCatCfg (Q n S C : Nat) (q0 : Fin Q) : CleanCatCfg Q n S C where
  state := q0
  inHead := ⟨0, Nat.succ_pos _⟩
  workHead := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  catHead := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  workTape := fun _ => false

/-- Construct the initial full configuration `(initCleanCatCfg, τ)` at catalytic tape `τ`. -/
def initCatCfg (Q n S C : Nat) (q0 : Fin Q) (τ : Fin C → Bool) : CatCfg Q n S C where
  state := q0
  inHead := ⟨0, Nat.succ_pos _⟩
  workHead := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  catHead := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  workTape := fun _ => false
  catTape := τ

/-- Canonical deterministic `Type 0` single-bit-head catalytic Turing machine with `O(log n)` clean
work tape and `poly(n)` catalytic tape. -/
structure ClockedCatTM where
  -- Number of finite control states (`≥ 1`).
  numStates : Nat
  -- Nonempty state-set witness.
  states_pos : 0 < numStates
  -- Initial control state.
  startState : Fin numStates
  -- Designated accepting state.
  acceptState : Fin numStates
  -- Designated rejecting state.
  rejectState : Fin numStates
  -- Distinctness of accepting and rejecting states.
  accept_ne_reject : acceptState ≠ rejectState
  -- Logarithmic clean-space coefficient.
  sCoeff : Nat
  -- Additive constant clean bits.
  sAdd : Nat
  -- Polynomial catalytic-space coefficient.
  cCoeff : Nat
  -- Polynomial catalytic-space exponent.
  cDeg : Nat
  -- Strictly local transition table.
  delta : CatDelta numStates

/-- Clean work-tape bit bound `s(n) = sCoeff * clog2(n + 2) + sAdd`. -/
def ClockedCatTM.sBound (P : ClockedCatTM) (n : Nat) : Nat :=
  P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd

/-- Catalytic-tape bit bound `c(n) = cCoeff * (n + 2) ^ cDeg`. -/
def ClockedCatTM.cBound (P : ClockedCatTM) (n : Nat) : Nat :=
  P.cCoeff * (n + 2) ^ P.cDeg

/-- Clean configuration cardinality of `P` on inputs of length `n`. -/
def ClockedCatTM.cleanBound (P : ClockedCatTM) (n : Nat) : Nat :=
  P.numStates * (n + 2) * max (P.sBound n) 1 * max (P.cBound n) 1 * 2 ^ P.sBound n

/-- Full configuration cardinality of `P` on inputs of length `n`. -/
def ClockedCatTM.cfgBound (P : ClockedCatTM) (n : Nat) : Nat :=
  P.cleanBound n * 2 ^ P.cBound n

/-- Halting predicate on control states of `P` (`acceptState` or `rejectState`). -/
def ClockedCatTM.isHalted (P : ClockedCatTM) (q : Fin P.numStates) : Bool :=
  decide (q = P.acceptState ∨ q = P.rejectState)

/-- Acceptance predicate on control states of `P`. -/
def ClockedCatTM.isAccept (P : ClockedCatTM) (q : Fin P.numStates) : Bool :=
  decide (q = P.acceptState)

/-- Absorbing deterministic single-step transition of `P : ClockedCatTM`. -/
def ClockedCatTM.detStep (P : ClockedCatTM) (x : Word)
    (cfg : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)) :
    CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) :=
  if P.isHalted cfg.state then cfg else applyCatDelta P.delta x cfg

/-- `t`-step deterministic execution of `P : ClockedCatTM`. -/
def ClockedCatTM.detExec (P : ClockedCatTM) (x : Word) (t : Nat)
    (cfg : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)) :
    CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) :=
  (P.detStep x)^[t] cfg

/-- Absorbing property: halted configurations remain invariant for arbitrary additional steps. -/
theorem ClockedCatTM.detExec_halted_const (P : ClockedCatTM) (x : Word)
    (cfg : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length))
    {t t' : Nat} (ht : P.isHalted (P.detExec x t cfg).state = true) (hle : t ≤ t') :
    P.detExec x t' cfg = P.detExec x t cfg := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  unfold ClockedCatTM.detExec at ht ⊢
  rw [add_comm t d, Function.iterate_add_apply]
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [Function.iterate_succ_apply', ih, detStep, ite_eq_left ht]

/-- Decidability of `L : Word → Bool` by a uniform `ClockedCatTM` with exact zero-error
catalytic tape restoration. -/
def ClockedCatDecides (P : ClockedCatTM) (L : Word → Bool) : Prop :=
  ∀ (x : Word) (τ : Fin (P.cBound x.length) → Bool),
    ∃ t : Nat,
      let res := P.detExec x t (initCatCfg P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) P.startState τ)
      P.isHalted res.state = true ∧ res.catTape = τ ∧ P.isAccept res.state = L x

/-- **Repaired Uniform Deterministic Logspace (`ClockedInL`):**
decided by a `ClockedCatTM` with `cCoeff = 0` (`0` catalytic bits). -/
def ClockedInL (L : Word → Bool) : Prop :=
  ∃ P : ClockedCatTM, P.cCoeff = 0 ∧ ClockedCatDecides P L

/-- **Repaired Uniform Deterministic Catalytic Logspace (`ClockedInCL`):**
decided by a uniform `ClockedCatTM` with `O(log n)` clean bits and `poly(n)` catalytic bits,
restoring every catalytic tape bit-for-bit on halt. -/
def ClockedInCL (L : Word → Bool) : Prop :=
  ∃ P : ClockedCatTM, ClockedCatDecides P L

/-- **Repaired Constant-Error Lossy Catalytic Logspace (`ClockedInConstLossyCL`):**
decided by a uniform `ClockedCatTM` restoring `catTape` within Hamming distance `e`. -/
def ClockedInConstLossyCL (e : Nat) (L : Word → Bool) : Prop :=
  ∃ P : ClockedCatTM, ∀ (x : Word) (τ : Fin (P.cBound x.length) → Bool),
    ∃ t : Nat,
      let res := P.detExec x t (initCatCfg P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) P.startState τ)
      P.isHalted res.state = true ∧ hammingDist res.catTape τ ≤ e ∧ P.isAccept res.state = L x

/-- **Reversible Partial-Catalytic Turing Machine (`ClockedRevPartialCatTM`):**
extends `ClockedCatTM` with an explicit step-local inverse transition table `invDelta`, enabling
bit-for-bit trace reversal `revertExec` and explicit `visitedSet` bounds for partial-catalytic
space simulations. -/
structure ClockedRevPartialCatTM extends ClockedCatTM where
  -- Step-local inverse transition table.
  invDelta : CatDelta numStates

/-- `t`-step reverse execution applying `P.invDelta` step-by-step from `cfg`. -/
def ClockedRevPartialCatTM.revertExec (P : ClockedRevPartialCatTM) (x : Word) (t : Nat)
    (cfg : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)) :
    CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) :=
  (applyCatDelta P.invDelta x)^[t] cfg

/-- Finite set of catalytic configurations visited along steps `0 .. t` starting from `τ`. -/
def ClockedRevPartialCatTM.visitedSet (P : ClockedRevPartialCatTM) (x : Word) (t : Nat)
    (τ : Fin (P.cBound x.length) → Bool) :
    Finset (CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)) :=
  (Finset.range (t + 1)).image fun j =>
    P.detExec x j (initCatCfg P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) P.startState τ)

/-- Exact step-local reversibility invariant along prefix `[0, t)` on `(x, τ)`: every prefix state
is non-halting and `applyCatDelta P.invDelta` is a strict left-inverse of `applyCatDelta P.delta`. -/
def ClockedRevPartialCatTM.IsLocallyReversibleOn (P : ClockedRevPartialCatTM) (x : Word)
    (t : Nat) (τ : Fin (P.cBound x.length) → Bool) : Prop :=
  ∀ j < t,
    let c := P.detExec x j (initCatCfg P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) P.startState τ)
    P.isHalted c.state = false ∧ applyCatDelta P.invDelta x (applyCatDelta P.delta x c) = c

/-- **Reversible Partial-Catalytic Restoration Theorem:**
whenever `P.IsLocallyReversibleOn x t τ`, `P.revertExec x t` recovers the initial configuration
and catalytic tape bit-for-bit, while `visitedSet x t τ` and its catalytic-tape projection both
have cardinality at most `t + 1`. -/
theorem clocked_pyne_revert_restores_cat_tape (P : ClockedRevPartialCatTM) (x : Word)
    (t : Nat) (τ : Fin (P.cBound x.length) → Bool)
    (hrev : P.IsLocallyReversibleOn x t τ) :
    let c0 := initCatCfg P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) P.startState τ
    P.revertExec x t (P.detExec x t c0) = c0 ∧
    (P.revertExec x t (P.detExec x t c0)).catTape = τ ∧
    (P.visitedSet x t τ).card ≤ t + 1 ∧
    ((P.visitedSet x t τ).image CatCfg.catTape).card ≤ t + 1 := by
  intro c0
  have hrec : ∀ k ≤ t, P.revertExec x k (P.detExec x k c0) = c0 := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
        intro hk
        have hlt : k < t := by omega
        obtain ⟨hnh, hinv⟩ := hrev k hlt
        change (applyCatDelta P.invDelta x)^[k + 1] ((P.detStep x)^[k + 1] c0) = c0
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
        change (applyCatDelta P.invDelta x)^[k]
          (applyCatDelta P.invDelta x (P.detStep x (P.detExec x k c0))) = c0
        dsimp only [ClockedCatTM.detStep]
        rw [hnh]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hinv]
        exact ih (by omega)
  have heq : P.revertExec x t (P.detExec x t c0) = c0 := hrec t (le_refl t)
  have hcard : (P.visitedSet x t τ).card ≤ t + 1 := by
    unfold ClockedRevPartialCatTM.visitedSet
    exact le_trans Finset.card_image_le (by simp)
  have hcardCat : ((P.visitedSet x t τ).image CatCfg.catTape).card ≤ t + 1 :=
    le_trans Finset.card_image_le hcard
  exact ⟨heq, congrArg CatCfg.catTape heq, hcard, hcardCat⟩

/-- Concrete nontrivial reversible catalytic machine toggling catalytic bit `0` in step `1` and
restoring it cleanly in step `2`. -/
def pyneRevToggleWitness : ClockedRevPartialCatTM where
  numStates := 4
  states_pos := by omega
  startState := ⟨0, by omega⟩
  acceptState := ⟨2, by omega⟩
  rejectState := ⟨3, by omega⟩
  accept_ne_reject := by decide
  sCoeff := 0
  sAdd := 1
  cCoeff := 1
  cDeg := 0
  delta q _ wb cb :=
    if q.val = 0 then ⟨⟨1, by omega⟩, .stay, wb, .stay, !cb, .stay⟩
    else if q.val = 1 then ⟨⟨2, by omega⟩, .stay, wb, .stay, !cb, .stay⟩
    else ⟨q, .stay, wb, .stay, cb, .stay⟩
  invDelta q _ wb cb :=
    if q.val = 1 then ⟨⟨0, by omega⟩, .stay, wb, .stay, !cb, .stay⟩
    else if q.val = 2 then ⟨⟨1, by omega⟩, .stay, wb, .stay, !cb, .stay⟩
    else ⟨q, .stay, wb, .stay, cb, .stay⟩

/-- Witness verification: `pyneRevToggleWitness` decides `fun _ => true` and is locally
reversible for `t = 2` steps on every input `x` and catalytic tape `τ`. -/
theorem pyneRevToggleWitness_reversible_and_decides (x : Word)
    (τ : Fin (pyneRevToggleWitness.cBound x.length) → Bool) :
    pyneRevToggleWitness.IsLocallyReversibleOn x 2 τ ∧
    ClockedCatDecides pyneRevToggleWitness.toClockedCatTM (fun _ => true) := by
  have hc0_pos : 0 < pyneRevToggleWitness.cBound x.length := by
    simp only [ClockedCatTM.cBound, pyneRevToggleWitness, Nat.pow_zero, Nat.mul_one]
    exact Nat.zero_lt_one
  have hs0_pos : 0 < pyneRevToggleWitness.sBound x.length := by
    simp [ClockedCatTM.sBound, pyneRevToggleWitness]
  have htr0 : ∀ (q : Fin pyneRevToggleWitness.numStates) (sym : TapeSym) (wb cb : Bool),
      q.val = 0 → pyneRevToggleWitness.delta q sym wb cb =
        ⟨⟨1, by dsimp [pyneRevToggleWitness]; omega⟩, .stay, wb, .stay, !cb, .stay⟩ := by
    rintro ⟨qv, hqv⟩ sym wb cb hq
    subst hq
    rfl
  have htr1 : ∀ (q : Fin pyneRevToggleWitness.numStates) (sym : TapeSym) (wb cb : Bool),
      q.val = 1 → pyneRevToggleWitness.delta q sym wb cb =
        ⟨⟨2, by dsimp [pyneRevToggleWitness]; omega⟩, .stay, wb, .stay, !cb, .stay⟩ := by
    rintro ⟨qv, hqv⟩ sym wb cb hq
    subst hq
    rfl
  have hinv1 : ∀ (q : Fin pyneRevToggleWitness.numStates) (sym : TapeSym) (wb cb : Bool),
      q.val = 1 → pyneRevToggleWitness.invDelta q sym wb cb =
        ⟨⟨0, by dsimp [pyneRevToggleWitness]; omega⟩, .stay, wb, .stay, !cb, .stay⟩ := by
    rintro ⟨qv, hqv⟩ sym wb cb hq
    subst hq
    rfl
  have hinv2 : ∀ (q : Fin pyneRevToggleWitness.numStates) (sym : TapeSym) (wb cb : Bool),
      q.val = 2 → pyneRevToggleWitness.invDelta q sym wb cb =
        ⟨⟨1, by dsimp [pyneRevToggleWitness]; omega⟩, .stay, wb, .stay, !cb, .stay⟩ := by
    rintro ⟨qv, hqv⟩ sym wb cb hq
    subst hq
    rfl
  have hhalted_true : ∀ q : Fin pyneRevToggleWitness.numStates,
      q.val = 2 ∨ q.val = 3 → pyneRevToggleWitness.isHalted q = true := by
    rintro ⟨qv, hqv⟩ (hq | hq) <;> subst hq <;> rfl
  have hhalted_false : ∀ q : Fin pyneRevToggleWitness.numStates,
      q.val ≠ 2 → q.val ≠ 3 → pyneRevToggleWitness.isHalted q = false := by
    rintro ⟨qv, hqv⟩ h2 h3
    obtain rfl | rfl | rfl | rfl : qv = 0 ∨ qv = 1 ∨ qv = 2 ∨ qv = 3 := by
      dsimp [pyneRevToggleWitness] at hqv
      omega
    all_goals first | rfl | exact absurd rfl h2 | exact absurd rfl h3
  have hstepInv : ∀ q0 q1 : Fin pyneRevToggleWitness.numStates,
      (q0.val = 0 ∧ q1.val = 1) ∨ (q0.val = 1 ∧ q1.val = 2) →
      ∀ c : CatCfg pyneRevToggleWitness.numStates x.length
        (pyneRevToggleWitness.sBound x.length) (pyneRevToggleWitness.cBound x.length),
        c.state = q0 →
        applyCatDelta pyneRevToggleWitness.invDelta x
          (applyCatDelta pyneRevToggleWitness.delta x c) = c := by
    intro q0 q1 hqs c hst
    have hcpos : c.catHead.val < pyneRevToggleWitness.cBound x.length := by
      have h := c.catHead.isLt
      have hmax : max (pyneRevToggleWitness.cBound x.length) 1 =
          pyneRevToggleWitness.cBound x.length := max_eq_left hc0_pos
      omega
    have hwpos : c.workHead.val < pyneRevToggleWitness.sBound x.length := by
      have h := c.workHead.isLt
      have hmax : max (pyneRevToggleWitness.sBound x.length) 1 =
          pyneRevToggleWitness.sBound x.length := max_eq_left hs0_pos
      omega
    have hin : stepInputHead x.length (stepInputHead x.length c.inHead .stay) .stay = c.inHead := by
      ext; simp [stepInputHead, applyMove]
    have hwh : stepBoundedHead (pyneRevToggleWitness.sBound x.length)
        (stepBoundedHead (pyneRevToggleWitness.sBound x.length) c.workHead .stay) .stay =
        c.workHead := rfl
    have hch : stepBoundedHead (pyneRevToggleWitness.cBound x.length)
        (stepBoundedHead (pyneRevToggleWitness.cBound x.length) c.catHead .stay) .stay =
        c.catHead := rfl
    rcases hqs with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hst0 : c.state.val = 0 := by rw [hst, h0]
      dsimp only [applyCatDelta]
      rw [htr0 c.state _ _ _ hst0]
      dsimp only [stepBoundedHead]
      rw [readTapeBit_writeTapeBit _ _ _ hwpos, readTapeBit_writeTapeBit _ _ _ hcpos, hinv1 _ _ _ _ rfl]
      apply CatCfg.ext
      · rw [hst]; exact Fin.ext h0.symm
      · exact hin
      · exact hwh
      · exact hch
      · exact (writeTapeBit_writeTapeBit _ _ _ _).trans (writeTapeBit_readTapeBit _ _ hwpos)
      · dsimp only
        rw [writeTapeBit_writeTapeBit, Bool.not_not, writeTapeBit_readTapeBit _ _ hcpos]
    · have hst0 : c.state.val = 1 := by rw [hst, h0]
      dsimp only [applyCatDelta]
      rw [htr1 c.state _ _ _ hst0]
      dsimp only [stepBoundedHead]
      rw [readTapeBit_writeTapeBit _ _ _ hwpos, readTapeBit_writeTapeBit _ _ _ hcpos, hinv2 _ _ _ _ rfl]
      apply CatCfg.ext
      · rw [hst]; exact Fin.ext h0.symm
      · exact hin
      · exact hwh
      · exact hch
      · exact (writeTapeBit_writeTapeBit _ _ _ _).trans (writeTapeBit_readTapeBit _ _ hwpos)
      · dsimp only
        rw [writeTapeBit_writeTapeBit, Bool.not_not, writeTapeBit_readTapeBit _ _ hcpos]
  constructor
  · intro j hj
    let c0 := initCatCfg pyneRevToggleWitness.numStates x.length
      (pyneRevToggleWitness.sBound x.length) (pyneRevToggleWitness.cBound x.length)
      pyneRevToggleWitness.startState τ
    have hj01 : j = 0 ∨ j = 1 := by omega
    rcases hj01 with rfl | rfl
    · refine ⟨?_, hstepInv c0.state ⟨1, by dsimp [pyneRevToggleWitness]; omega⟩
        (Or.inl ⟨rfl, rfl⟩) c0 rfl⟩
      exact hhalted_false c0.state (by simp [c0, initCatCfg, pyneRevToggleWitness])
        (by simp [c0, initCatCfg, pyneRevToggleWitness])
    · have hc0_not : pyneRevToggleWitness.isHalted c0.state = false :=
        hhalted_false c0.state (by simp [c0, initCatCfg, pyneRevToggleWitness])
          (by simp [c0, initCatCfg, pyneRevToggleWitness])
      have hc1 : (pyneRevToggleWitness.detExec x 1 c0).state =
          ⟨1, by dsimp [pyneRevToggleWitness]; omega⟩ := by
        change (pyneRevToggleWitness.detStep x c0).state = _
        dsimp only [ClockedCatTM.detStep]
        rw [hc0_not]
        dsimp only [Bool.false_eq_true, ↓reduceIte, applyCatDelta]
        rw [htr0 c0.state _ _ _ rfl]
        rfl
      refine ⟨?_, hstepInv (pyneRevToggleWitness.detExec x 1 c0).state
        ⟨2, by dsimp [pyneRevToggleWitness]; omega⟩ (Or.inr ⟨Fin.ext_iff.mp hc1, rfl⟩) _ rfl⟩
      exact hhalted_false (pyneRevToggleWitness.detExec x 1 c0).state
        (by simp [hc1]) (by simp [hc1])
  · intro x' τ'
    let c0 := initCatCfg pyneRevToggleWitness.numStates x'.length
      (pyneRevToggleWitness.sBound x'.length) (pyneRevToggleWitness.cBound x'.length)
      pyneRevToggleWitness.startState τ'
    have hc0'_pos : 0 < pyneRevToggleWitness.cBound x'.length := by
      simp [ClockedCatTM.cBound, pyneRevToggleWitness]
    have hcpos : c0.catHead.val < pyneRevToggleWitness.cBound x'.length := by
      have h := c0.catHead.isLt
      have hmax : max (pyneRevToggleWitness.cBound x'.length) 1 =
          pyneRevToggleWitness.cBound x'.length := max_eq_left hc0'_pos
      omega
    have hc0_not : pyneRevToggleWitness.isHalted c0.state = false :=
      hhalted_false c0.state (by simp [c0, initCatCfg, pyneRevToggleWitness])
        (by simp [c0, initCatCfg, pyneRevToggleWitness])
    have hc1_eval : pyneRevToggleWitness.detExec x' 1 c0 = applyCatDelta pyneRevToggleWitness.delta x' c0 := by
      change pyneRevToggleWitness.detStep x' c0 = _
      dsimp only [ClockedCatTM.detStep]
      rw [hc0_not]
      rfl
    have hc1_st : (pyneRevToggleWitness.detExec x' 1 c0).state =
        ⟨1, by dsimp [pyneRevToggleWitness]; omega⟩ := by
      rw [hc1_eval]
      dsimp only [applyCatDelta]
      rw [htr0 c0.state _ _ _ rfl]
    have hc1_not : pyneRevToggleWitness.isHalted (pyneRevToggleWitness.detExec x' 1 c0).state = false :=
      hhalted_false (pyneRevToggleWitness.detExec x' 1 c0).state (by simp [hc1_st]) (by simp [hc1_st])
    have hc2_eval : pyneRevToggleWitness.detExec x' 2 c0 =
        applyCatDelta pyneRevToggleWitness.delta x' (applyCatDelta pyneRevToggleWitness.delta x' c0) := by
      change pyneRevToggleWitness.detStep x' (pyneRevToggleWitness.detExec x' 1 c0) = _
      dsimp only [ClockedCatTM.detStep]
      rw [hc1_not]
      simp only [Bool.false_eq_true, ↓reduceIte, hc1_eval]
    have hc2_st : (pyneRevToggleWitness.detExec x' 2 c0).state =
        ⟨2, by dsimp [pyneRevToggleWitness]; omega⟩ := by
      rw [hc2_eval]
      dsimp only [applyCatDelta]
      rw [htr0 c0.state _ _ _ rfl]
      dsimp only
      rw [htr1 _ _ _ _ rfl]
    have hc2_cat : (pyneRevToggleWitness.detExec x' 2 c0).catTape = τ' := by
      rw [hc2_eval]
      dsimp only [applyCatDelta]
      rw [htr0 c0.state _ _ _ rfl]
      dsimp only [stepBoundedHead]
      rw [readTapeBit_writeTapeBit _ _ _ hcpos, htr1 _ _ _ _ rfl]
      dsimp only
      rw [writeTapeBit_writeTapeBit, Bool.not_not, writeTapeBit_readTapeBit _ _ hcpos]
      rfl
    refine ⟨2, ?_, hc2_cat, ?_⟩
    · exact hhalted_true _ (Or.inl (Fin.ext_iff.mp hc2_st))
    · change pyneRevToggleWitness.isAccept (pyneRevToggleWitness.detExec x' 2 c0).state = true
      rw [hc2_st]
      rfl

/-- Nondeterministic `Type 0` single-bit-head catalytic Turing machine with explicit branching
indicator `branchMode : Fin numStates → Bool` and local transition tables `delta0, delta1`. -/
structure ClockedNDCatTM where
  -- Number of finite control states (`≥ 1`).
  numStates : Nat
  -- Nonempty state-set witness.
  states_pos : 0 < numStates
  -- Initial control state.
  startState : Fin numStates
  -- Halting states predicate.
  halted : Fin numStates → Bool
  -- Accepting states predicate.
  accept : Fin numStates → Bool
  -- Logarithmic clean-space coefficient.
  sCoeff : Nat
  -- Additive constant clean bits.
  sAdd : Nat
  -- Polynomial catalytic-space coefficient.
  cCoeff : Nat
  -- Polynomial catalytic-space exponent.
  cDeg : Nat
  -- Whether control state `q` offers two branches (`true`) or a single deterministic step (`false`).
  branchMode : Fin numStates → Bool
  -- Primary transition table.
  delta0 : CatDelta numStates
  -- Secondary transition table (used when `branchMode q = true`).
  delta1 : CatDelta numStates

/-- Clean work-tape bit bound for `ClockedNDCatTM`. -/
def ClockedNDCatTM.sBound (P : ClockedNDCatTM) (n : Nat) : Nat :=
  P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd

/-- Catalytic-tape bit bound for `ClockedNDCatTM`. -/
def ClockedNDCatTM.cBound (P : ClockedNDCatTM) (n : Nat) : Nat :=
  P.cCoeff * (n + 2) ^ P.cDeg

/-- Clean configuration cardinality of `P : ClockedNDCatTM` at input length `n`. -/
def ClockedNDCatTM.cleanBound (P : ClockedNDCatTM) (n : Nat) : Nat :=
  P.numStates * (n + 2) * max (P.sBound n) 1 * max (P.cBound n) 1 * 2 ^ P.sBound n

/-- Full configuration cardinality of `P : ClockedNDCatTM` at input length `n`. -/
def ClockedNDCatTM.cfgBound (P : ClockedNDCatTM) (n : Nat) : Nat :=
  P.cleanBound n * 2 ^ P.cBound n

/-- Convert a local `CatDelta` transition into the split `(CleanCatCfg, Fin C → Bool)` pair
expected by `BKLS16.CatNDMachine`. -/
def applyCatDeltaSplit {Q n S C : Nat} (δ : CatDelta Q) (x : Word) (hx : x.length = n)
    (p : CleanCatCfg Q n S C × (Fin C → Bool)) : CleanCatCfg Q n S C × (Fin C → Bool) :=
  let cfg : CatCfg Q x.length S C := hx.symm ▸ (catCfgSplitEquiv Q n S C).symm p
  let nxt := (catCfgSplitEquiv Q x.length S C) (applyCatDelta δ x cfg)
  (hx ▸ nxt.1, nxt.2)

/-- Lift a `ClockedNDCatTM` at input length `n` directly to a `BKLS16.CatNDMachine` whose
clean state space is `CleanCatCfg`. -/
def ClockedNDCatTM.toBKLS16Machine (P : ClockedNDCatTM) (n : Nat) :
    CatNDMachine (CleanCatCfg P.numStates n (P.sBound n) (P.cBound n))
      (Fin (P.cBound n) → Bool) Word where
  step x p :=
    if hlen : x.length = n then
      if P.halted p.1.state then []
      else if P.branchMode p.1.state then
        [applyCatDeltaSplit P.delta0 x hlen p, applyCatDeltaSplit P.delta1 x hlen p]
      else [applyCatDeltaSplit P.delta0 x hlen p]
    else []
  start := initCleanCatCfg P.numStates n (P.sBound n) (P.cBound n) P.startState
  halted c := P.halted c.state
  accept c := P.accept c.state

/-- Inductive all-paths bounded halting predicate for a `CatNDMachine`: every computation path
starting at `cfg` reaches a halting state within at most `T` steps. -/
def NDHaltsAllPathsWithin {Clean Cat Inp : Type} (M : CatNDMachine Clean Cat Inp) (x : Inp) :
    Nat → Clean × Cat → Prop
  | 0, cfg => M.halted cfg.1 = true
  | T + 1, cfg => M.halted cfg.1 = true ∨ ∀ nxt ∈ M.step x cfg, NDHaltsAllPathsWithin M x T nxt

/-- Increasing the horizon preserves `NDHaltsAllPathsWithin`. -/
theorem ndHaltsAllPathsWithin_mono {Clean Cat Inp : Type} (M : CatNDMachine Clean Cat Inp)
    (x : Inp) : ∀ {T₁ T₂ : Nat} {cfg : Clean × Cat},
    T₁ ≤ T₂ → NDHaltsAllPathsWithin M x T₁ cfg → NDHaltsAllPathsWithin M x T₂ cfg
  | 0, T₂, cfg, _, h => by cases T₂ with | zero => exact h | succ _ => exact Or.inl h
  | T₁ + 1, T₂, cfg, hle, h => by
      cases T₂ with
      | zero => omega
      | succ T₂ =>
          rcases h with hh | hall
          · exact Or.inl hh
          · exact Or.inr fun nxt hn => ndHaltsAllPathsWithin_mono M x (by omega) (hall nxt hn)

/-- **Graph-Reachability `ClockedInCNL_Graph`:**
acyclic/cyclic nondeterministic catalytic logspace satisfying `BKLS16.{RestoresOnHalt, CanReachHalt}`
on `ClockedNDCatTM`. -/
def ClockedInCNL_Graph (L : Word → Bool) : Prop :=
  ∃ P : ClockedNDCatTM, ∀ x : Word,
    let M := P.toBKLS16Machine x.length
    RestoresOnHalt M x ∧ CanReachHalt M x ∧
    (L x = true → ∀ τ, ∃ q, M.halted q = true ∧ M.accept q = true ∧ Reach M x (M.start, τ) (q, τ)) ∧
    (L x = false → ∀ τ q τ', M.halted q = true → Reach M x (M.start, τ) (q, τ') → M.accept q = false)

/-- **Uniform Nondeterministic Catalytic Logspace (`ClockedInCNL`):**
every branch halts within `P.cfgBound x.length` steps while restoring every catalytic tape on halt. -/
def ClockedInCNL (L : Word → Bool) : Prop :=
  ∃ P : ClockedNDCatTM, ∀ x : Word,
    let M := P.toBKLS16Machine x.length
    RestoresOnHalt M x ∧
    (∀ τ, NDHaltsAllPathsWithin M x (P.cfgBound x.length) (M.start, τ)) ∧
    (L x = true → ∀ τ, ∃ q, M.halted q = true ∧ M.accept q = true ∧ Reach M x (M.start, τ) (q, τ)) ∧
    (L x = false → ∀ τ q τ', M.halted q = true → Reach M x (M.start, τ) (q, τ') → M.accept q = false)

/-- **Uniform Unambiguous Catalytic Logspace (`ClockedInCUL`):**
adds unique accepting trace witness (`RunTrace`) per `(x, τ)` to `ClockedInCNL`. -/
def ClockedInCUL (L : Word → Bool) : Prop :=
  ∃ P : ClockedNDCatTM, ∀ x : Word,
    let M := P.toBKLS16Machine x.length
    RestoresOnHalt M x ∧
    (∀ τ, NDHaltsAllPathsWithin M x (P.cfgBound x.length) (M.start, τ)) ∧
    (∀ τ q₁ q₂ tr₁ tr₂,
      M.halted q₁ = true → M.accept q₁ = true → M.halted q₂ = true → M.accept q₂ = true →
      RunTrace M x (M.start, τ) (q₁, τ) tr₁ → RunTrace M x (M.start, τ) (q₂, τ) tr₂ →
      tr₁ = tr₂) ∧
    (L x = true → ∀ τ, ∃ q, M.halted q = true ∧ M.accept q = true ∧ Reach M x (M.start, τ) (q, τ)) ∧
    (L x = false → ∀ τ q τ', M.halted q = true → Reach M x (M.start, τ) (q, τ') → M.accept q = false)

/-- Probabilistic `Type 0` fair-coin single-bit-head catalytic Turing machine with two local
transition tables `(delta0, delta1)` selected per step by one random bit. -/
structure ClockedProbCatTM where
  -- Number of finite control states (`≥ 1`).
  numStates : Nat
  -- Nonempty state-set witness.
  states_pos : 0 < numStates
  -- Initial control state.
  startState : Fin numStates
  -- Halting predicate on states.
  halted : Fin numStates → Bool
  -- Acceptance predicate on states.
  accept : Fin numStates → Bool
  -- Logarithmic clean-space coefficient.
  sCoeff : Nat
  -- Additive constant clean bits.
  sAdd : Nat
  -- Polynomial catalytic-space coefficient.
  cCoeff : Nat
  -- Polynomial catalytic-space exponent.
  cDeg : Nat
  -- Transition table for coin bit `false`.
  delta0 : CatDelta numStates
  -- Transition table for coin bit `true`.
  delta1 : CatDelta numStates

/-- Clean work-tape bit bound for `ClockedProbCatTM`. -/
def ClockedProbCatTM.sBound (P : ClockedProbCatTM) (n : Nat) : Nat :=
  P.sCoeff * Nat.clog 2 (n + 2) + P.sAdd

/-- Catalytic-tape bit bound for `ClockedProbCatTM`. -/
def ClockedProbCatTM.cBound (P : ClockedProbCatTM) (n : Nat) : Nat :=
  P.cCoeff * (n + 2) ^ P.cDeg

/-- Clean configuration cardinality of `P : ClockedProbCatTM` at input length `n`. -/
def ClockedProbCatTM.cleanBound (P : ClockedProbCatTM) (n : Nat) : Nat :=
  P.numStates * (n + 2) * max (P.sBound n) 1 * max (P.cBound n) 1 * 2 ^ P.sBound n

/-- Full configuration cardinality of `P : ClockedProbCatTM` at input length `n`. -/
def ClockedProbCatTM.cfgBound (P : ClockedProbCatTM) (n : Nat) : Nat :=
  P.cleanBound n * 2 ^ P.cBound n

/-- Deterministic step horizon of `P : ClockedProbCatTM` at input length `n`. -/
def ClockedProbCatTM.timeBound (P : ClockedProbCatTM) (n : Nat) : Nat :=
  P.cfgBound n + 2

/-- Absorbing single-step probabilistic transition of `P : ClockedProbCatTM` under coin `coin`. -/
def ClockedProbCatTM.probStep (P : ClockedProbCatTM) (x : Word)
    (cfg : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length))
    (coin : Bool) : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) :=
  if P.halted cfg.state then cfg
  else if coin then applyCatDelta P.delta1 x cfg else applyCatDelta P.delta0 x cfg

/-- `T`-step execution of `P : ClockedProbCatTM` along fair-coin sequence `π : Fin T → Bool`. -/
def ClockedProbCatTM.evalProbPath (P : ClockedProbCatTM) (x : Word) :
    (T : Nat) → CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) →
    (Fin T → Bool) → CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)
  | 0, cfg, _ => cfg
  | T + 1, cfg, π =>
      P.evalProbPath x T (P.probStep x cfg (π 0)) (fun i => π i.succ)

/-- Number of accepting `T`-step coin sequences from initial catalytic tape `τ`. -/
def ClockedProbCatTM.acceptCount (P : ClockedProbCatTM) (x : Word) (T : Nat)
    (τ : Fin (P.cBound x.length) → Bool) : Nat :=
  (Finset.univ.filter fun π : Fin T → Bool =>
    P.accept (P.evalProbPath x T (initCatCfg P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) P.startState τ) π).state = true).card

/-- **Uniform Probabilistic Threshold Catalytic Logspace (`ClockedInCPrL`):**
every coin sequence restores every catalytic tape `τ` after `T = P.timeBound x.length` steps,
with strict majority acceptance on `L x = true` and strict minority acceptance on `L x = false`. -/
def ClockedInCPrL (L : Word → Bool) : Prop :=
  ∃ P : ClockedProbCatTM, ∀ x : Word,
    let T := P.timeBound x.length
    (∀ τ (π : Fin T → Bool),
      (P.evalProbPath x T (initCatCfg P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) P.startState τ) π).catTape = τ) ∧
    ∀ τ,
      (L x = true → 2 ^ T < 2 * P.acceptCount x T τ) ∧
      (L x = false → 2 * P.acceptCount x T τ < 2 ^ T)

private def vecToWord {n : Nat} (v : Fin n → Bool) : Word :=
  (List.finRange n).map v

private theorem vecToWord_length {n : Nat} (v : Fin n → Bool) :
    (vecToWord v).length = n := by
  simp [vecToWord]

private theorem readInput_vecToWord {n : Nat} (v : Fin n → Bool) (pos : Fin (n + 2)) :
    readInput (vecToWord v) pos.val =
      if h0 : pos.val = 0 then .leftEnd
      else if h : pos.val ≤ n then .bit (v ⟨pos.val - 1, by have := Nat.pos_of_ne_zero h0; omega⟩)
      else .rightEnd := by
  rcases pos with ⟨p, hp⟩
  cases p with
  | zero => simp [readInput]
  | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, readInput]
      by_cases hk : k + 1 ≤ n
      · have hkn : k < n := by omega
        let w := vecToWord v
        have hget : w[k]? = some (v ⟨k, hkn⟩) := by
          simp [w, vecToWord, hkn]
        change (match w[k]? with | some b => TapeSym.bit b | none => TapeSym.rightEnd) = _
        rw [hget]
        simp [hk]
      · let w := vecToWord v
        have hge : w.length ≤ k := by simp [w, vecToWord_length]; omega
        change (match w[k]? with | some b => TapeSym.bit b | none => TapeSym.rightEnd) = _
        rw [List.getElem?_eq_none hge]
        simp [hk]

/-- Embed any zero-catalytic (`cCoeff = 0`) `ClockedProbCatTM` at input length `n` into a
`BCP83MarkovLogSpaceCore.InputProbLogSpaceMachine` with `P.cleanBound n + 2` states, preserving
step-for-step `acceptProb` identically when every path halts within `T` steps. -/
noncomputable def clockedProbCatZeroCatToBCP83 (P : ClockedProbCatTM) (h0 : P.cCoeff = 0)
    (n : Nat) : InputProbLogSpaceMachine n (P.cleanBound n + 2) :=
  let S := P.sBound n
  have hC0 : P.cBound n = 0 := by simp [ClockedProbCatTM.cBound, h0]
  let m := P.cleanBound n
  let e : CleanCatCfg P.numStates n S 0 ≃ Fin m :=
    Fintype.equivFinOfCardEq (by
      rw [card_cleanCatCfg, ← hC0]
      simp [ClockedProbCatTM.cleanBound, m, S])
  let accIdx : Fin (m + 2) := ⟨m, by omega⟩
  let rejIdx : Fin (m + 2) := ⟨m + 1, by omega⟩
  let mapClean (c : CleanCatCfg P.numStates n S 0) : Fin (m + 2) :=
    if P.halted c.state then (if P.accept c.state then accIdx else rejIdx)
    else ⟨(e c).val, by omega⟩
  let stepFromSym (δ : CatDelta P.numStates) (c : CleanCatCfg P.numStates n S 0)
      (sym : TapeSym) : Fin (m + 2) :=
    let tr := δ c.state sym (readTapeBit c.workTape c.workHead) false
    let c' : CleanCatCfg P.numStates n S 0 :=
      { state := tr.nextState
        inHead := stepInputHead n c.inHead tr.inMove
        workHead := stepBoundedHead S c.workHead tr.workMove
        catHead := stepBoundedHead 0 c.catHead tr.catMove
        workTape := writeTapeBit c.workTape c.workHead tr.writeWork }
    mapClean c'
  let mkStep (δ : CatDelta P.numStates) (s : Fin (m + 2)) (b : Bool) : Fin (m + 2) :=
    if hs : s.val < m then
      let c := e.symm ⟨s.val, hs⟩
      let sym : TapeSym :=
        if c.inHead.val = 0 then .leftEnd
        else if c.inHead.val ≤ n then .bit b
        else .rightEnd
      stepFromSym δ c sym
    else s
  { start := mapClean (initCleanCatCfg P.numStates n S 0 P.startState)
    accept := accIdx
    reject := rejIdx
    accept_ne_reject := by intro h; have := congrArg Fin.val h; dsimp [accIdx, rejIdx] at this; omega
    headPos := fun s =>
      if hs : s.val < m then
        let c := e.symm ⟨s.val, hs⟩
        if h0z : c.inHead.val = 0 then none
        else if h : c.inHead.val ≤ n then
          some ⟨c.inHead.val - 1, by have := Nat.pos_of_ne_zero h0z; omega⟩
        else none
      else none
    step0 := mkStep P.delta0
    step1 := mkStep P.delta1
    step0_none := fun s hs => by
      dsimp only at hs ⊢
      by_cases hsm : s.val < m
      · simp only [hsm, ↓reduceDIte] at hs
        by_cases h0z : (e.symm ⟨s.val, hsm⟩).inHead.val = 0
        · simp only [mkStep, hsm, ↓reduceDIte, h0z, ↓reduceIte]
        · have hgt : ¬ (e.symm ⟨s.val, hsm⟩).inHead.val ≤ n := by
            intro hle
            simp [h0z, hle] at hs
          simp only [mkStep, hsm, ↓reduceDIte, h0z, hgt, ↓reduceIte]
      · simp [mkStep, hsm]
    step1_none := fun s hs => by
      dsimp only at hs ⊢
      by_cases hsm : s.val < m
      · simp only [hsm, ↓reduceDIte] at hs
        by_cases h0z : (e.symm ⟨s.val, hsm⟩).inHead.val = 0
        · simp only [mkStep, hsm, ↓reduceDIte, h0z, ↓reduceIte]
        · have hgt : ¬ (e.symm ⟨s.val, hsm⟩).inHead.val ≤ n := by
            intro hle
            simp [h0z, hle] at hs
          simp only [mkStep, hsm, ↓reduceDIte, h0z, hgt, ↓reduceIte]
      · simp [mkStep, hsm]
    accept_absorbing0 := fun _ => by simp [mkStep, accIdx]
    accept_absorbing1 := fun _ => by simp [mkStep, accIdx]
    reject_absorbing0 := fun _ => by simp [mkStep, rejIdx]
    reject_absorbing1 := fun _ => by simp [mkStep, rejIdx] }

/-- Single-bit catalytic-head slice machine with `s` clean bits and `c` catalytic bits, accessing
the read-only input solely through `⊢ x ⊣` and accessing the catalytic tape strictly one bit at
a time via `catHead`. -/
structure ClockedCatSliceTM (s c : Nat) where
  -- Initial clean state.
  start : Fin (2 ^ s)
  -- Halting predicate on clean states.
  halted : Fin (2 ^ s) → Bool
  -- Acceptance predicate on clean states.
  accept : Fin (2 ^ s) → Bool
  -- Local transition `(cleanState, inSym, catBit) ↦ (nextClean, inMove, writeCatBit, catMove)`.
  delta : Fin (2 ^ s) → TapeSym → Bool → Fin (2 ^ s) × HeadMove × Bool × HeadMove

/-- Configuration of `ClockedCatSliceTM s c` on an input of length `n`. -/
structure SliceCatCfg (n s c : Nat) where
  -- Clean register (`s` bits).
  state : Fin (2 ^ s)
  -- Read-only two-way input head.
  inHead : Fin (n + 2)
  -- Catalytic-tape head position.
  catHead : Fin (max c 1)
  -- Catalytic tape contents.
  catTape : Fin c → Bool

/-- Initial configuration of `ClockedCatSliceTM s c` at input length `n` and catalytic tape `τ`. -/
def initSliceCfg (n s c : Nat) (M : ClockedCatSliceTM s c) (τ : Fin c → Bool) :
    SliceCatCfg n s c where
  state := M.start
  inHead := ⟨0, Nat.succ_pos _⟩
  catHead := ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _)⟩
  catTape := τ

/-- Absorbing single-step transition of `ClockedCatSliceTM s c` on read-only input `x`. -/
def sliceStep {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word)
    (cfg : SliceCatCfg x.length s c) : SliceCatCfg x.length s c :=
  if M.halted cfg.state then cfg
  else
    let tr := M.delta cfg.state (readInput x cfg.inHead.val) (readTapeBit cfg.catTape cfg.catHead)
    { state := tr.1
      inHead := stepInputHead x.length cfg.inHead tr.2.1
      catHead := stepBoundedHead c cfg.catHead tr.2.2.2
      catTape := writeTapeBit cfg.catTape cfg.catHead tr.2.2.1 }

/-- `t`-step deterministic execution of `ClockedCatSliceTM s c` on input `x`. -/
def sliceExec {s c : Nat} (M : ClockedCatSliceTM s c) (x : Word) (t : Nat)
    (cfg : SliceCatCfg x.length s c) : SliceCatCfg x.length s c :=
  (sliceStep M x)^[t] cfg

/-- Local step-clocked lossy catalytic decision on length-`n` words with distortion bound `e`. -/
def ClockedDecidesLossySlice {s c : Nat} (M : ClockedCatSliceTM s c) (e n : Nat)
    (L : Word → Bool) : Prop :=
  ∀ x : Word, x.length = n → ∀ τ : Fin c → Bool,
    ∃ t : Nat,
      let res := sliceExec M x t (initSliceCfg x.length s c M τ)
      M.halted res.state = true ∧ hammingDist res.catTape τ ≤ e ∧ M.accept res.state = L x

/-- **Repaired Local Lossy Catalytic Space (`ClockedInLCSPACE s c e L`):**
every length `n` has a local single-bit-head `ClockedCatSliceTM (s n) (c n)` restoring `τ`
within Hamming distortion `e n`. -/
def ClockedInLCSPACE (sFn cFn eFn : Nat → Nat) (L : Word → Bool) : Prop :=
  ∀ n : Nat, ∃ M : ClockedCatSliceTM (sFn n) (cFn n), ClockedDecidesLossySlice M (eFn n) n L

/-- **Repaired Local Lossless Catalytic Space (`ClockedInCSPACE s c L`).** -/
def ClockedInCSPACE (sFn cFn : Nat → Nat) (L : Word → Bool) : Prop :=
  ClockedInLCSPACE sFn cFn (fun _ => 0) L

/-- **Repaired Local Deterministic Space (`ClockedInDetSpace s L`).** -/
def ClockedInDetSpace (sFn : Nat → Nat) (L : Word → Bool) : Prop :=
  ClockedInCSPACE sFn (fun _ => 0) L

/-- **Slice-Bounded Constant-Error Lossy Catalytic Logspace (`ClockedInLossyCLSlice e L`):**
`O(log n)` clean bits, `poly(n)` catalytic bits, local input and catalytic heads, and at most `e`
catalytic bit flips on halt. -/
def ClockedInLossyCLSlice (e : Nat) (L : Word → Bool) : Prop :=
  ∃ K : Nat, ∃ sFn cFn : Nat → Nat,
    (∀ n, sFn n ≤ K * Nat.clog 2 (n + 2) + K) ∧
    (∀ n, cFn n ≤ (n + 2) ^ K) ∧
    ClockedInLCSPACE sFn cFn (fun _ => e) L

/-- **Slice-Bounded Exact Catalytic Logspace (`ClockedInCLSlice L`).** -/
def ClockedInCLSlice (L : Word → Bool) : Prop :=
  ClockedInLossyCLSlice 0 L

end CatalyticKernel

/-! ## Section 3: Clocked `ZPP`, Countable Anti-Collapse, & Single-Head Blindness -/

section AntiCollapse

/-- **Repaired Uniform Zero-Error Probabilistic Polynomial Time (`ClockedInZPP`):**
decided by a clocked `BinaryMachine` transducer `BMPolyTimeFn2 eval` over `coinC * (n + 2)^coinK`
coin bits with zero false accept/reject outcomes and strict majority non-dunno probability. -/
def ClockedInZPP (L : Word → Bool) : Prop :=
  ∃ (coinC coinK : Nat) (eval : Word → Word → Word),
    BMPolyTimeFn2 eval ∧
    ∀ x : Word,
      let m := coinC * (x.length + 2) ^ coinK
      (∀ r : Word, r.length = m →
        (eval x r = [true] → L x = true) ∧ (eval x r = [false] → L x = false)) ∧
      2 ^ m < 2 * (PNP.ConstructiveKarpLipton.wordsOfLen m).countP
        (fun r => decide (eval x r = [true] ∨ eval x r = [false]))

private instance : Finite TapeSym := by
  let f : TapeSym → Fin 4
    | .leftEnd => 0
    | .bit false => 1
    | .bit true => 2
    | .rightEnd => 3
  refine Finite.of_injective f fun a b h => ?_
  cases a with
  | leftEnd => cases b with | leftEnd => rfl | bit b => cases b <;> cases h | rightEnd => cases h
  | bit ba => cases ba <;> cases b with
      | leftEnd => cases h
      | bit bb => cases bb <;> first | exact rfl | exact absurd h (by decide)
      | rightEnd => cases h
  | rightEnd => cases b with | leftEnd => cases h | bit b => cases b <;> cases h | rightEnd => rfl

private instance : Finite HeadMove := by
  let f : HeadMove → Fin 3
    | .left => 0
    | .stay => 1
    | .right => 2
  refine Finite.of_injective f fun a b h => ?_
  cases a <;> cases b
  all_goals first | rfl | cases h

private instance (Q : Nat) : Countable (CatTrans Q) := by
  let f : CatTrans Q → Fin Q × HeadMove × Bool × HeadMove × Bool × HeadMove :=
    fun t => (t.nextState, t.inMove, t.writeWork, t.workMove, t.writeCat, t.catMove)
  exact Function.Injective.countable (f := f) fun a b h => by
    cases a; cases b; simp only [f, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private instance (Q : Nat) : Countable (Fin Q → Bool) :=
  @Finite.to_countable _ (@Pi.finite _ _ (Finite.of_fintype _) (fun _ => Finite.of_fintype _))

private instance (Q : Nat) : Countable (CatDelta Q) := by
  let f : CatDelta Q → Fin Q × TapeSym × Bool × Bool → CatTrans Q :=
    fun δ p => δ p.1 p.2.1 p.2.2.1 p.2.2.2
  have : Finite (Fin Q × TapeSym × Bool × Bool) := inferInstance
  exact Function.Injective.countable (f := f) fun a b h => by
    funext q s wb cb
    exact congrFun h (q, s, wb, cb)

private instance : Countable ClockedCatTM := by
  let f : ClockedCatTM →
      (Σ Q : Nat, Fin Q × Fin Q × Fin Q × Nat × Nat × Nat × Nat × CatDelta Q) :=
    fun P => ⟨P.numStates, P.startState, P.acceptState, P.rejectState,
      P.sCoeff, P.sAdd, P.cCoeff, P.cDeg, P.delta⟩
  exact Function.Injective.countable (f := f) fun a b h => by
    cases a; cases b; simp only [f, Sigma.mk.injEq] at h
    rcases h with ⟨rfl, hrest⟩
    simp only [heq_eq_eq, Prod.mk.injEq] at hrest
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private instance : Countable ClockedNDCatTM := by
  let f : ClockedNDCatTM →
      (Σ Q : Nat, Fin Q × (Fin Q → Bool) × (Fin Q → Bool) × Nat × Nat × Nat × Nat ×
        (Fin Q → Bool) × CatDelta Q × CatDelta Q) :=
    fun P => ⟨P.numStates, P.startState, P.halted, P.accept,
      P.sCoeff, P.sAdd, P.cCoeff, P.cDeg, P.branchMode, P.delta0, P.delta1⟩
  exact Function.Injective.countable (f := f) fun a b h => by
    cases a; cases b; simp only [f, Sigma.mk.injEq] at h
    rcases h with ⟨rfl, hrest⟩
    simp only [heq_eq_eq, Prod.mk.injEq] at hrest
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

private instance : Countable ClockedProbCatTM := by
  let f : ClockedProbCatTM →
      (Σ Q : Nat, Fin Q × (Fin Q → Bool) × (Fin Q → Bool) × Nat × Nat × Nat × Nat ×
        CatDelta Q × CatDelta Q) :=
    fun P => ⟨P.numStates, P.startState, P.halted, P.accept,
      P.sCoeff, P.sAdd, P.cCoeff, P.cDeg, P.delta0, P.delta1⟩
  exact Function.Injective.countable (f := f) fun a b h => by
    cases a; cases b; simp only [f, Sigma.mk.injEq] at h
    rcases h with ⟨rfl, hrest⟩
    simp only [heq_eq_eq, Prod.mk.injEq] at hrest
    rcases hrest with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl

/-- **Countable Anti-Collapse for `ClockedInCPrL` and `ClockedInZPP`:**
because `ClockedProbCatTM` and `BinaryMachine.Program` both live in countable `Type 0`, a single
explicit diagonal language escapes both `ClockedInCPrL` and `ClockedInZPP` simultaneously. -/
theorem exists_not_in_clocked_cprl_and_zpp :
    ∃ L : Word → Bool, ¬ ClockedInCPrL L ∧ ¬ ClockedInZPP L := by
  classical
  have hNonProb : Nonempty ClockedProbCatTM :=
    ⟨{ numStates := 1
       states_pos := Nat.zero_lt_one
       startState := 0
       halted := fun _ => true
       accept := fun _ => false
       sCoeff := 0
       sAdd := 0
       cCoeff := 0
       cDeg := 0
       delta0 _ _ _ _ := ⟨0, .stay, false, .stay, false, .stay⟩
       delta1 _ _ _ _ := ⟨0, .stay, false, .stay, false, .stay⟩ }⟩
  obtain ⟨enumProb, hSurjProb⟩ := exists_surjective_nat ClockedProbCatTM
  obtain ⟨enumBM, hSurjBM⟩ := exists_surjective_nat PNP.BinaryMachine.Program
  let probEval (P : ClockedProbCatTM) (x : Word) : Bool :=
    let T := P.timeBound x.length
    decide (2 ^ T < 2 * P.acceptCount x T (fun _ => false))
  let bmZppEval (idx : Nat) (x : Word) : Bool :=
    let p1 := Nat.unpair idx
    let coinC := p1.1
    let p2 := Nat.unpair p1.2
    let coinK := p2.1
    let p3 := Nat.unpair p2.2
    let tc := p3.1
    let p4 := Nat.unpair p3.2
    let tk := p4.1
    let prog := enumBM p4.2
    let m := coinC * (x.length + 2) ^ coinK
    (PNP.ConstructiveKarpLipton.wordsOfLen m).any fun r =>
      decide (PNP.HeytingFPBinaryBridge.evalTransducer prog (pairWord x r)
        (tc * ((pairWord x r).length + 1) ^ tk) = some [true])
  let diag (e : Nat) (x : Word) : Bool :=
    if e % 2 = 0 then probEval (enumProb (e / 2)) x
    else bmZppEval (e / 2) x
  have hL : ∃ L : Word → Bool, ¬ (fun L' : Word → Bool => ClockedInCPrL L' ∨ ClockedInZPP L') L := by
    apply exists_not_in_countable_class
    refine ⟨diag, fun L' hOr => ?_⟩
    rcases hOr with hCPrL | hZPP
    · rcases hCPrL with ⟨P, hP⟩
      obtain ⟨eP, heP⟩ := hSurjProb P
      refine ⟨2 * eP, fun x => ?_⟩
      simp only [diag, Nat.mul_mod_right, ↓reduceIte, Nat.mul_div_right _ (by omega : 0 < 2), heP]
      obtain ⟨_, hacc⟩ := hP x
      obtain ⟨hT, hF⟩ := hacc (fun _ => false)
      dsimp only [probEval]
      cases hLx : L' x with
      | true => exact (decide_eq_true (hT hLx)).symm
      | false =>
          have hlt := hF hLx
          exact (decide_eq_false (by omega)).symm
    · rcases hZPP with ⟨coinC, coinK, eval, hBM, hZ⟩
      rcases hBM with ⟨⟨prog, tc, tk, hProg⟩⟩
      obtain ⟨eBM, heBM⟩ := hSurjBM prog
      let idx := Nat.pair coinC (Nat.pair coinK (Nat.pair tc (Nat.pair tk eBM)))
      refine ⟨2 * idx + 1, fun x => ?_⟩
      simp only [diag, show (2 * idx + 1) % 2 = 1 by omega, show (1 : Nat) ≠ 0 by omega,
        ↓reduceIte, show (2 * idx + 1) / 2 = idx by omega]
      dsimp only [bmZppEval, idx]
      simp only [Nat.unpair_pair, heBM]
      obtain ⟨hzero, hmaj⟩ := hZ x
      cases hLx : L' x with
      | true =>
          have hpos : 0 < ((PNP.ConstructiveKarpLipton.wordsOfLen (coinC * (x.length + 2) ^ coinK)).filter
              (fun r => decide (eval x r = [true] ∨ eval x r = [false]))).length := by
            have h1 : 1 ≤ 2 ^ (coinC * (x.length + 2) ^ coinK) := Nat.one_le_two_pow
            have hlt : 2 ^ (coinC * (x.length + 2) ^ coinK) <
                2 * ((PNP.ConstructiveKarpLipton.wordsOfLen (coinC * (x.length + 2) ^ coinK)).countP
                  (fun r => decide (eval x r = [true] ∨ eval x r = [false]))) := hmaj
            rw [← List.countP_eq_length_filter]
            omega
          obtain ⟨r, hrMem⟩ := List.length_pos_iff_exists_mem.mp hpos
          rw [List.mem_filter] at hrMem
          have hrLen : r.length = coinC * (x.length + 2) ^ coinK :=
            (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff _ _).mp hrMem.1
          have hrDisj := of_decide_eq_true hrMem.2
          have hrTrue : eval x r = [true] := by
            rcases hrDisj with ht | hf
            · exact ht
            · exfalso
              have hbad := (hzero r hrLen).2 hf
              rw [hLx] at hbad; cases hbad
          have hev : PNP.HeytingFPBinaryBridge.evalTransducer prog (pairWord x r)
              (tc * ((pairWord x r).length + 1) ^ tk) = some [true] := by
            have := hProg (pairWord x r)
            simpa [fstWord_pairWord, sndWord_pairWord, hrTrue] using this
          symm
          rw [List.any_eq_true]
          exact ⟨r, hrMem.1, decide_eq_true hev⟩
      | false =>
          symm
          rw [Bool.eq_false_iff]
          intro hany
          rw [List.any_eq_true] at hany
          obtain ⟨r, hrMem, hrEv⟩ := hany
          have hrLen : r.length = coinC * (x.length + 2) ^ coinK :=
            (PNP.ConstructiveKarpLipton.mem_wordsOfLen_iff _ _).mp hrMem
          have hev := of_decide_eq_true hrEv
          have hSpec := hProg (pairWord x r)
          simp only [fstWord_pairWord, sndWord_pairWord] at hSpec
          have hrTrue : eval x r = [true] := Option.some.inj (hSpec.symm.trans hev)
          have hbad := (hzero r hrLen).1 hrTrue
          rw [hLx] at hbad; cases hbad
  exact ⟨hL.choose, fun h => hL.choose_spec (Or.inl h), fun h => hL.choose_spec (Or.inr h)⟩

/-- Flip the last bit of a non-empty word `x` (preserving length and all indices `< x.length - 1`). -/
def flipLastBit : Word → Word
  | [] => []
  | [b] => [!b]
  | b :: bs => b :: flipLastBit bs

/-- `flipLastBit` preserves word length. -/
@[simp] theorem flipLastBit_length : ∀ x : Word, (flipLastBit x).length = x.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: bs => by simp [flipLastBit, flipLastBit_length (b :: bs)]

private theorem foldl_xor_start : ∀ (l : Word) (s : Bool),
    l.foldl xor s = xor s (l.foldl xor false) := by
  intro l
  induction l with
  | nil => intro s; cases s <;> rfl
  | cons a rest ih =>
      intro s
      simp only [List.foldl_cons, Bool.false_xor]
      rw [ih (xor s a), ih a, Bool.xor_assoc]

private theorem wordParity_cons (a : Bool) (xs : Word) :
    wordParity (a :: xs) = xor a (wordParity xs) := by
  unfold wordParity
  simp only [List.foldl_cons, Bool.false_xor]
  exact foldl_xor_start xs a

/-- `flipLastBit` changes `wordParity` on every non-empty word. -/
theorem wordParity_flipLastBit : ∀ x : Word, 0 < x.length → wordParity (flipLastBit x) ≠ wordParity x
  | [], h => by simp at h
  | [b], _ => by cases b <;> decide
  | a :: b :: bs, _ => by
      have ih := wordParity_flipLastBit (b :: bs) (by simp)
      change wordParity (a :: flipLastBit (b :: bs)) ≠ wordParity (a :: b :: bs)
      rw [wordParity_cons, wordParity_cons]
      cases a <;> simpa using ih

private theorem readInput_flipLastBit_of_lt : ∀ (x : Word) (pos : Nat),
    pos < x.length → readInput (flipLastBit x) pos = readInput x pos := by
  intro x
  induction x with
  | nil => intro pos hp; simp at hp
  | cons a rest ih =>
      intro pos hp
      cases rest with
      | nil =>
          have hp0 : pos = 0 := by simp at hp; omega
          subst hp0
          simp [readInput]
      | cons b bs =>
          cases pos with
          | zero => simp [readInput]
          | succ k =>
              cases k with
              | zero => simp [readInput, flipLastBit]
              | succ m =>
                  have hm : m + 1 < (b :: bs).length := by simp at hp ⊢; omega
                  have hrec := ih (m + 1) hm
                  simpa [readInput, flipLastBit] using hrec

private theorem applyMove_val_le_succ (len pos : Nat) (mv : HeadMove) :
    applyMove len pos mv ≤ pos + 1 := by
  cases mv
  · simp [applyMove]; omega
  · simp [applyMove]
  · simp [applyMove]; split_ifs <;> omega

/-- **Single-Head Sublinear-Time Blindness for `ClockedCatTM`:**
for any `t < x.length`, a `ClockedCatTM` starting at input head `0` cannot distinguish `x` from
`flipLastBit x` within `t` steps (independently of clean or catalytic space size). -/
theorem clocked_cat_sublinear_blindness (P : ClockedCatTM) (x : Word) (t : Nat)
    (ht : t < x.length) (τ : Fin (P.cBound x.length) → Bool) :
    let x' := flipLastBit x
    let τ' : Fin (P.cBound x'.length) → Bool := fun i =>
      τ ⟨i.val, Nat.lt_of_lt_of_eq i.isLt (by rw [flipLastBit_length x])⟩
    let c := P.detExec x t (initCatCfg P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) P.startState τ)
    let c' := P.detExec x' t (initCatCfg P.numStates x'.length (P.sBound x'.length)
      (P.cBound x'.length) P.startState τ')
    c.inHead.val ≤ t ∧ c'.state = c.state := by
  intro x' τ' c c'
  have hlen : x'.length = x.length := flipLastBit_length x
  have hS : P.sBound x'.length = P.sBound x.length := by rw [hlen]
  have hC : P.cBound x'.length = P.cBound x.length := by rw [hlen]
  have hgen : ∀ j ≤ t,
      let cj := P.detExec x j (initCatCfg P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) P.startState τ)
      let cj' := P.detExec x' j (initCatCfg P.numStates x'.length (P.sBound x'.length)
        (P.cBound x'.length) P.startState τ')
      cj.inHead.val ≤ j ∧
      cj'.state = cj.state ∧
      cj'.inHead.val = cj.inHead.val ∧
      cj'.workHead.val = cj.workHead.val ∧
      cj'.catHead.val = cj.catHead.val ∧
      (∀ (i : Nat) (h1 : i < P.sBound x.length) (h2 : i < P.sBound x'.length),
        cj'.workTape ⟨i, h2⟩ = cj.workTape ⟨i, h1⟩) ∧
      (∀ (i : Nat) (h1 : i < P.cBound x.length) (h2 : i < P.cBound x'.length),
        cj'.catTape ⟨i, h2⟩ = cj.catTape ⟨i, h1⟩) := by
    intro j
    induction j with
    | zero =>
        intro _
        refine ⟨Nat.zero_le _, rfl, rfl, rfl, rfl, fun _ _ _ => rfl, fun _ h1 h2 => rfl⟩
    | succ j ih =>
        intro hjt
        obtain ⟨hin_le, hst, hin, hwh, hch, hwt, hct⟩ := ih (by omega)
        set cj := P.detExec x j (initCatCfg P.numStates x.length (P.sBound x.length)
          (P.cBound x.length) P.startState τ)
        set cj' := P.detExec x' j (initCatCfg P.numStates x'.length (P.sBound x'.length)
          (P.cBound x'.length) P.startState τ')
        have hstep_x : P.detExec x (j + 1) (initCatCfg P.numStates x.length (P.sBound x.length)
            (P.cBound x.length) P.startState τ) = P.detStep x cj :=
          Function.iterate_succ_apply' (P.detStep x) j _
        have hstep_x' : P.detExec x' (j + 1) (initCatCfg P.numStates x'.length (P.sBound x'.length)
            (P.cBound x'.length) P.startState τ') = P.detStep x' cj' :=
          Function.iterate_succ_apply' (P.detStep x') j _
        dsimp only
        rw [hstep_x, hstep_x']
        by_cases hhalt : P.isHalted cj.state = true
        · have hhalt' : P.isHalted cj'.state = true := by rw [hst]; exact hhalt
          have hs1 : P.detStep x cj = cj := by simp [ClockedCatTM.detStep, hhalt]
          have hs2 : P.detStep x' cj' = cj' := by simp [ClockedCatTM.detStep, hhalt']
          rw [hs1, hs2]
          exact ⟨Nat.le_succ_of_le hin_le, hst, hin, hwh, hch, hwt, hct⟩
        · have hhalt_f : P.isHalted cj.state = false := Bool.eq_false_iff.mpr hhalt
          have hhalt'_f : P.isHalted cj'.state = false := by rw [hst]; exact hhalt_f
          have hs1 : P.detStep x cj = applyCatDelta P.delta x cj := by
            simp [ClockedCatTM.detStep, hhalt_f]
          have hs2 : P.detStep x' cj' = applyCatDelta P.delta x' cj' := by
            simp [ClockedCatTM.detStep, hhalt'_f]
          have h_inlt : cj.inHead.val < x.length := by omega
          have hsym : readInput x' cj'.inHead.val = readInput x cj.inHead.val := by
            rw [hin]; exact readInput_flipLastBit_of_lt x cj.inHead.val h_inlt
          have hwb : readTapeBit cj'.workTape cj'.workHead = readTapeBit cj.workTape cj.workHead := by
            unfold readTapeBit
            by_cases hw1 : cj.workHead.val < P.sBound x.length
            · have hw2 : cj'.workHead.val < P.sBound x'.length := by omega
              rw [dite_eq_left hw1, dite_eq_left hw2]
              have hcell := hwt cj.workHead.val hw1 (hwh ▸ hw2)
              rw [← hcell]
              congr 1; exact Fin.ext hwh
            · have hw2 : ¬ cj'.workHead.val < P.sBound x'.length := by omega
              rw [dite_eq_right hw1, dite_eq_right hw2]
          have hcb : readTapeBit cj'.catTape cj'.catHead = readTapeBit cj.catTape cj.catHead := by
            unfold readTapeBit
            by_cases hc1 : cj.catHead.val < P.cBound x.length
            · have hc2 : cj'.catHead.val < P.cBound x'.length := by omega
              rw [dite_eq_left hc1, dite_eq_left hc2]
              have hcell := hct cj.catHead.val hc1 (hch ▸ hc2)
              rw [← hcell]
              congr 1; exact Fin.ext hch
            · have hc2 : ¬ cj'.catHead.val < P.cBound x'.length := by omega
              rw [dite_eq_right hc1, dite_eq_right hc2]
          have htr : P.delta cj'.state (readInput x' cj'.inHead.val)
              (readTapeBit cj'.workTape cj'.workHead) (readTapeBit cj'.catTape cj'.catHead) =
              P.delta cj.state (readInput x cj.inHead.val)
                (readTapeBit cj.workTape cj.workHead) (readTapeBit cj.catTape cj.catHead) := by
            rw [hst, hsym, hwb, hcb]
          rw [hs1, hs2]
          dsimp only [applyCatDelta]
          rw [htr]
          set tr := P.delta cj.state (readInput x cj.inHead.val)
            (readTapeBit cj.workTape cj.workHead) (readTapeBit cj.catTape cj.catHead)
          refine ⟨?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · exact le_trans (applyMove_val_le_succ x.length cj.inHead.val tr.inMove) (by omega)
          · change applyMove x'.length cj'.inHead.val tr.inMove =
              applyMove x.length cj.inHead.val tr.inMove
            cases tr.inMove with
            | left => simp [applyMove, hin]
            | stay => simp [applyMove, hin]
            | right => simp only [applyMove, hin, hlen]
          · have hmaxS : max (P.sBound x'.length) 1 = max (P.sBound x.length) 1 := by rw [hS]
            cases tr.workMove with
            | left => simp [stepBoundedHead, hwh]
            | stay => simp [stepBoundedHead, hwh]
            | right => simp only [stepBoundedHead, hwh, hmaxS]; split_ifs <;> first | rfl | exact hwh
          · have hmaxC : max (P.cBound x'.length) 1 = max (P.cBound x.length) 1 := by rw [hC]
            cases tr.catMove with
            | left => simp [stepBoundedHead, hch]
            | stay => simp [stepBoundedHead, hch]
            | right => simp only [stepBoundedHead, hch, hmaxC]; split_ifs <;> first | rfl | exact hch
          · intro i h1 h2
            simp only [writeTapeBit, hwh]
            split_ifs
            · rfl
            · exact hwt i h1 h2
          · intro i h1 h2
            simp only [writeTapeBit, hch]
            split_ifs
            · rfl
            · exact hct i h1 h2
  have hg := hgen t (le_refl t)
  exact ⟨hg.1, hg.2.1⟩

/-- **Zero-Step Blindness Corollary:**
at `t = 0` (no tape reads), `ClockedCatTM` cannot decide `wordParity` at length `1`. -/
theorem clocked_cat_t0_cannot_decide_parity (P : ClockedCatTM)
    (τ0 : Fin (P.cBound [false].length) → Bool) :
    let τ1 : Fin (P.cBound [true].length) → Bool := fun i => τ0 ⟨i.val, i.isLt⟩
    (P.detExec [false] 0 (initCatCfg P.numStates [false].length (P.sBound [false].length)
      (P.cBound [false].length) P.startState τ0)).state =
    (P.detExec [true] 0 (initCatCfg P.numStates [true].length (P.sBound [true].length)
      (P.cBound [true].length) P.startState τ1)).state := rfl

end AntiCollapse

/-! ## Section 4: Step-Local Catalytic Hierarchy, `BKLS '16` `CNL ⊆ ZPP`, & `KMPS '25` Engine -/

section CatalyticHierarchyAndBKLS16

private theorem writeTapeBit_readTapeBit_any {L : Nat} (t : Fin L → Bool)
    (pos : Fin (max L 1)) : writeTapeBit t pos (readTapeBit t pos) = t := by
  by_cases hL : L = 0
  · subst hL; funext i; exact Fin.elim0 i
  · have hpos : pos.val < L := by
      have hmax : max L 1 = L := max_eq_left (Nat.pos_of_ne_zero hL)
      have := pos.isLt
      omega
    exact writeTapeBit_readTapeBit t pos hpos

/-- **Deterministic Hierarchy Inclusion (`L ⊆ CL` on `ClockedCatTM`):**
every zero-catalytic (`cCoeff = 0`) `ClockedCatTM` is directly a `ClockedInCL` machine. -/
theorem clocked_l_subset_cl {L : Word → Bool} (hL : ClockedInL L) : ClockedInCL L :=
  let ⟨P, _, hdec⟩ := hL
  ⟨P, hdec⟩

/-- Embed any deterministic `ClockedCatTM` into a single-branch `ClockedNDCatTM`. -/
def clockedCatToND (P : ClockedCatTM) : ClockedNDCatTM where
  numStates := P.numStates
  states_pos := P.states_pos
  startState := P.startState
  halted := P.isHalted
  accept := P.isAccept
  sCoeff := P.sCoeff
  sAdd := P.sAdd
  cCoeff := P.cCoeff
  cDeg := P.cDeg
  branchMode _ := false
  delta0 := P.delta
  delta1 := P.delta

private theorem applyCatDeltaSplit_rfl {Q S C : Nat} (δ : CatDelta Q) (x : Word)
    (p : CleanCatCfg Q x.length S C × (Fin C → Bool)) :
    applyCatDeltaSplit δ x (rfl : x.length = x.length) p =
      catCfgSplitEquiv Q x.length S C
        (applyCatDelta δ x ((catCfgSplitEquiv Q x.length S C).symm p)) :=
  rfl

private theorem detExec_add (P : ClockedCatTM) (x : Word) (a b : Nat)
    (cfg : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)) :
    P.detExec x (a + b) cfg = P.detExec x b (P.detExec x a cfg) := by
  unfold ClockedCatTM.detExec
  rw [add_comm a b, Function.iterate_add_apply]

private theorem detExec_halts_within_bound (P : ClockedCatTM) (x : Word)
    (τ : Fin (P.cBound x.length) → Bool) (t : Nat)
    (ht : P.isHalted (P.detExec x t (initCatCfg P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) P.startState τ)).state = true) :
    ∃ t₀ < P.cfgBound x.length,
      P.isHalted (P.detExec x t₀ (initCatCfg P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) P.startState τ)).state = true ∧
      P.detExec x t (initCatCfg P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) P.startState τ) =
      P.detExec x t₀ (initCatCfg P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) P.startState τ) := by
  let cfg0 := initCatCfg P.numStates x.length (P.sBound x.length)
    (P.cBound x.length) P.startState τ
  have hgen : ∀ k : Nat, P.isHalted (P.detExec x k cfg0).state = true →
      ∃ t₀ < P.cfgBound x.length,
        P.isHalted (P.detExec x t₀ cfg0).state = true ∧
        P.detExec x k cfg0 = P.detExec x t₀ cfg0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
        intro hk
        by_cases hklt : k < P.cfgBound x.length
        · exact ⟨k, hklt, hk, rfl⟩
        · have hcard : Fintype.card (CatCfg P.numStates x.length (P.sBound x.length)
              (P.cBound x.length)) = P.cfgBound x.length := by
            rw [card_catCfg]; rfl
          have hltCard : Fintype.card (CatCfg P.numStates x.length (P.sBound x.length)
              (P.cBound x.length)) < Fintype.card (Fin (P.cfgBound x.length + 1)) := by
            rw [hcard, Fintype.card_fin]; omega
          obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
            (fun i : Fin (P.cfgBound x.length + 1) => P.detExec x i.val cfg0) hltCard
          have hswap : ∀ a b : Nat, a < b → b ≤ P.cfgBound x.length →
              P.detExec x a cfg0 = P.detExec x b cfg0 →
              ∃ t₀ < P.cfgBound x.length,
                P.isHalted (P.detExec x t₀ cfg0).state = true ∧
                P.detExec x k cfg0 = P.detExec x t₀ cfg0 := by
            intro a b hab _ heqab
            have hdrop : P.detExec x (k - (b - a)) cfg0 = P.detExec x k cfg0 := by
              have e1 : k = b + (k - b) := by omega
              have e2 : k - (b - a) = a + (k - b) := by omega
              rw [e2, detExec_add, heqab, ← detExec_add, ← e1]
            have hlt_k : k - (b - a) < k := by omega
            have hhalt_drop : P.isHalted (P.detExec x (k - (b - a)) cfg0).state = true := by
              rw [hdrop]; exact hk
            obtain ⟨t₀, ht₀_lt, ht₀_h, ht₀_eq⟩ := ih (k - (b - a)) hlt_k hhalt_drop
            exact ⟨t₀, ht₀_lt, ht₀_h, hdrop.symm.trans ht₀_eq⟩
          rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hlt
          · exact hswap i.val j.val hlt (Nat.lt_succ_iff.mp j.isLt) heq
          · exact hswap j.val i.val hlt (Nat.lt_succ_iff.mp i.isLt) heq.symm
  exact hgen t ht

private theorem clockedCatToND_step_eq (P : ClockedCatTM) (x : Word)
    (c : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)) :
    ((clockedCatToND P).toBKLS16Machine x.length).step x
        (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c) =
      if P.isHalted c.state then []
      else [catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length)
        (P.detStep x c)] := by
  dsimp only [ClockedNDCatTM.toBKLS16Machine, clockedCatToND]
  simp only [↓reduceDIte]
  have hst : (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c).1.state =
      c.state := rfl
  change (if P.isHalted (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) c).1.state then [] else _) = _
  rw [hst]
  by_cases hh : P.isHalted c.state = true
  · simp only [hh, ↓reduceIte]; rfl
  · have hhf : P.isHalted c.state = false := Bool.eq_false_iff.mpr hh
    simp only [hhf, Bool.false_eq_true, ↓reduceIte, ClockedCatTM.detStep]
    rfl

private theorem clockedCatToND_reach_iff (P : ClockedCatTM) (x : Word)
    (c₀ : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)) :
    let M := (clockedCatToND P).toBKLS16Machine x.length
    ∀ k v, ReachStep M x k (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) c₀) v →
      v = catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) (P.detExec x k c₀) := by
  intro M k v hr
  generalize hu₀ : catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
    (P.cBound x.length) c₀ = u₀ at hr
  induction hr generalizing c₀ with
  | refl => exact hu₀.symm
  | @step k' _ u w _ huw ih =>
      have hu := ih c₀ hu₀
      subst hu
      set ck := P.detExec x k' c₀
      rw [clockedCatToND_step_eq] at huw
      by_cases hh : P.isHalted ck.state = true
      · simp [hh] at huw
      · have hhf : P.isHalted ck.state = false := Bool.eq_false_iff.mpr hh
        simp only [hhf, Bool.false_eq_true, ↓reduceIte] at huw
        rw [List.mem_singleton] at huw
        subst huw
        change catCfgSplitEquiv _ _ _ _ (P.detStep x ck) =
          catCfgSplitEquiv _ _ _ _ (P.detExec x (k' + 1) c₀)
        rw [show P.detExec x (k' + 1) c₀ = P.detStep x ck from
          Function.iterate_succ_apply' (P.detStep x) k' c₀]

private theorem clockedCatToND_halts_all_paths (P : ClockedCatTM) (x : Word) :
    let M := (clockedCatToND P).toBKLS16Machine x.length
    ∀ d c, P.isHalted (P.detExec x d c).state = true →
      NDHaltsAllPathsWithin M x d (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) c) := by
  intro M d
  induction d with
  | zero => intro c hc; exact hc
  | succ d ih =>
      intro c hc
      by_cases hh : P.isHalted c.state = true
      · exact Or.inl hh
      · refine Or.inr fun nxt hnxt => ?_
        rw [clockedCatToND_step_eq] at hnxt
        have hhf : P.isHalted c.state = false := Bool.eq_false_iff.mpr hh
        simp only [hhf, Bool.false_eq_true, ↓reduceIte] at hnxt
        have hnxtEq := List.mem_singleton.mp hnxt
        subst hnxtEq
        have hc' : P.isHalted (P.detExec x d (P.detStep x c)).state = true := by
          simpa only [ClockedCatTM.detExec, Function.iterate_succ_apply] using hc
        exact ih (P.detStep x c) hc'

private theorem clockedCatToND_unique_trace (P : ClockedCatTM) (x : Word) :
    let M := (clockedCatToND P).toBKLS16Machine x.length
    ∀ cfg₀ q₁ q₂ τ tr₁ tr₂,
      M.halted q₁ = true → M.halted q₂ = true →
      RunTrace M x cfg₀ (q₁, τ) tr₁ → RunTrace M x cfg₀ (q₂, τ) tr₂ → tr₁ = tr₂ := by
  intro M cfg₀ q₁ q₂ τ tr₁ tr₂ hq1 hq2 htr1 htr2
  have hgen : ∀ tr₁ tr₂ cfg₀ cfg₁ cfg₂, M.halted cfg₁.1 = true → M.halted cfg₂.1 = true →
      RunTrace M x cfg₀ cfg₁ tr₁ → RunTrace M x cfg₀ cfg₂ tr₂ → tr₁ = tr₂ := by
    intro tr₁
    induction tr₁ with
    | nil =>
        intro tr₂ cfg₀ cfg₁ cfg₂ hc1 _ ht1 ht2
        cases ht1 with
        | nil _ =>
            cases ht2 with
            | nil _ => rfl
            | @cons _ nxt _ idx _ hidx _ =>
                exfalso
                have hst := clockedCatToND_step_eq P x
                  ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                    (P.cBound x.length)).symm cfg₀)
                have hap := (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                  (P.cBound x.length)).apply_symm_apply cfg₀
                rw [hap] at hst
                have hha : P.isHalted ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                    (P.cBound x.length)).symm cfg₀).state = true := hc1
                have hmem : nxt ∈ M.step x cfg₀ := List.mem_of_getElem? hidx
                dsimp only [M] at hmem
                rw [hst, hha] at hmem
                cases hmem
    | cons idx rest ih =>
        intro tr₂ cfg₀ cfg₁ cfg₂ hc1 hc2 ht1 ht2
        cases ht1 with
        | @cons _ nxt _ _ _ hidx htr1' =>
            cases ht2 with
            | nil _ =>
                exfalso
                have hst := clockedCatToND_step_eq P x
                  ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                    (P.cBound x.length)).symm cfg₀)
                have hap := (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                  (P.cBound x.length)).apply_symm_apply cfg₀
                rw [hap] at hst
                have hha : P.isHalted ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                    (P.cBound x.length)).symm cfg₀).state = true := hc2
                have hmem : nxt ∈ M.step x cfg₀ := List.mem_of_getElem? hidx
                dsimp only [M] at hmem
                rw [hst, hha] at hmem
                cases hmem
            | @cons _ nxt' _ idx' rest' hidx' htr2' =>
                have hst := clockedCatToND_step_eq P x
                  ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                    (P.cBound x.length)).symm cfg₀)
                have hap := (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                  (P.cBound x.length)).apply_symm_apply cfg₀
                rw [hap] at hst
                by_cases hha : P.isHalted ((catCfgSplitEquiv P.numStates x.length
                    (P.sBound x.length) (P.cBound x.length)).symm cfg₀).state = true
                · have hmem : nxt ∈ M.step x cfg₀ := List.mem_of_getElem? hidx
                  dsimp only [M] at hmem; rw [hst, hha] at hmem; cases hmem
                · have hhaf : P.isHalted ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                      (P.cBound x.length)).symm cfg₀).state = false := Bool.eq_false_iff.mpr hha
                  dsimp only [M] at hidx hidx'
                  rw [hst, hhaf] at hidx hidx'
                  simp only [Bool.false_eq_true, ↓reduceIte] at hidx hidx'
                  cases idx with
                  | zero =>
                      cases idx' with
                      | zero =>
                          have e1 : nxt = catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                              (P.cBound x.length) (P.detStep x ((catCfgSplitEquiv P.numStates x.length
                              (P.sBound x.length) (P.cBound x.length)).symm cfg₀)) :=
                            Option.some.inj hidx |>.symm
                          have e2 : nxt' = catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                              (P.cBound x.length) (P.detStep x ((catCfgSplitEquiv P.numStates x.length
                              (P.sBound x.length) (P.cBound x.length)).symm cfg₀)) :=
                            Option.some.inj hidx' |>.symm
                          subst e1 e2
                          exact congrArg (0 :: ·) (ih rest' _ cfg₁ cfg₂ hc1 hc2 htr1' htr2')
                      | succ idx' =>
                          have hlt : idx' + 1 < 1 := (List.getElem?_eq_some_iff.mp hidx').1
                          omega
                  | succ idx =>
                      have hlt : idx + 1 < 1 := (List.getElem?_eq_some_iff.mp hidx).1
                      omega
  exact hgen tr₁ tr₂ cfg₀ (q₁, τ) (q₂, τ) hq1 hq2 htr1 htr2

/-- **Unconditional Catalytic Inclusion (`CL ⊆ CUL` on `ClockedCatTM` / `ClockedNDCatTM`):**
every deterministic `ClockedCatTM` embeds unambiguously into `ClockedInCUL`. -/
theorem clocked_cl_subset_cul {L : Word → Bool} (hL : ClockedInCL L) : ClockedInCUL L := by
  obtain ⟨P, hdec⟩ := hL
  refine ⟨clockedCatToND P, fun x => ?_⟩
  let M := (clockedCatToND P).toBKLS16Machine x.length
  have hReachEq : ∀ {τ q τ'}, Reach M x (M.start, τ) (q, τ') →
      ∃ k, (q, τ') = catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length)
        (P.detExec x k (initCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)
          P.startState τ)) := by
    intro τ q τ' ⟨k, hk⟩
    have hinit : (M.start, τ) = catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) (initCatCfg P.numStates x.length (P.sBound x.length)
          (P.cBound x.length) P.startState τ) := rfl
    rw [hinit] at hk
    exact ⟨k, clockedCatToND_reach_iff P x _ k _ hk⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro τ q τ' hq hr
    obtain ⟨k, hkeq⟩ := hReachEq hr
    obtain ⟨t, ht_h, ht_cat, _⟩ := hdec x τ
    set cfg0 := initCatCfg P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) P.startState τ
    have hqk : P.isHalted (P.detExec x k cfg0).state = true := by
      have : (q, τ').1.state = (P.detExec x k cfg0).state := by
        change (q, τ').1.state = (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
          (P.cBound x.length) (P.detExec x k cfg0)).1.state
        rw [hkeq]
      rw [← this]; exact hq
    have hmatch : P.detExec x k cfg0 = P.detExec x t cfg0 := by
      rcases le_total k t with hle | hle
      · exact (P.detExec_halted_const x cfg0 hqk hle).symm
      · exact P.detExec_halted_const x cfg0 ht_h hle
    have hτ' : τ' = (P.detExec x k cfg0).catTape := by
      change (q, τ').2 = (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) (P.detExec x k cfg0)).2
      rw [hkeq]
    rw [hτ', hmatch]; exact ht_cat
  · intro τ
    obtain ⟨t, ht_h, _, _⟩ := hdec x τ
    obtain ⟨t₀, ht₀_lt, ht₀_h, _⟩ := detExec_halts_within_bound P x τ t ht_h
    exact ndHaltsAllPathsWithin_mono M x (Nat.le_of_lt ht₀_lt)
      (clockedCatToND_halts_all_paths P x t₀ _ ht₀_h)
  · intro τ q₁ q₂ tr₁ tr₂ hq1 _ hq2 _ htr1 htr2
    exact clockedCatToND_unique_trace P x (M.start, τ) q₁ q₂ τ tr₁ tr₂ hq1 hq2 htr1 htr2
  · intro hlx τ
    obtain ⟨t, ht_h, ht_cat, ht_acc⟩ := hdec x τ
    set cfg0 := initCatCfg P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) P.startState τ
    let p := catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length)
      (P.detExec x t cfg0)
    refine ⟨p.1, ht_h, ht_acc.trans hlx, ?_⟩
    have hpair : p = (p.1, (τ : Fin (P.cBound x.length) → Bool)) := Prod.ext rfl ht_cat
    have hgen : ∀ k, Reach M x (M.start, τ) (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) (P.detExec x k cfg0)) := by
      intro k
      induction k with
      | zero => exact reach_refl _ _ _
      | succ k ih =>
          obtain ⟨m, hm⟩ := ih
          set ck := P.detExec x k cfg0
          by_cases hhk : P.isHalted ck.state = true
          · refine ⟨m, ?_⟩
            rw [P.detExec_halted_const x cfg0 hhk (Nat.le_succ k)]; exact hm
          · refine ⟨m + 1, ReachStep.step hm ?_⟩
            rw [clockedCatToND_step_eq]
            have hhkf : P.isHalted ck.state = false := Bool.eq_false_iff.mpr hhk
            simp only [hhkf, Bool.false_eq_true, ↓reduceIte]
            refine List.mem_singleton.mpr ?_
            change catCfgSplitEquiv _ _ _ _ (P.detExec x (k + 1) cfg0) =
              catCfgSplitEquiv _ _ _ _ (P.detStep x ck)
            rw [show P.detExec x (k + 1) cfg0 = P.detStep x ck from
              Function.iterate_succ_apply' (P.detStep x) k cfg0]
    exact hpair ▸ hgen t
  · intro hnlx τ q τ' hq hr
    obtain ⟨k, hkeq⟩ := hReachEq hr
    obtain ⟨t, ht_h, _, ht_acc⟩ := hdec x τ
    set cfg0 := initCatCfg P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) P.startState τ
    have hqk : P.isHalted (P.detExec x k cfg0).state = true := by
      have : (q, τ').1.state = (P.detExec x k cfg0).state := by
        change (q, τ').1.state = (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
          (P.cBound x.length) (P.detExec x k cfg0)).1.state
        rw [hkeq]
      rw [← this]; exact hq
    have hmatch : P.detExec x k cfg0 = P.detExec x t cfg0 := by
      rcases le_total k t with hle | hle
      · exact (P.detExec_halted_const x cfg0 hqk hle).symm
      · exact P.detExec_halted_const x cfg0 ht_h hle
    have hqst : q.state = (P.detExec x k cfg0).state := by
      change (q, τ').1.state = (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
        (P.cBound x.length) (P.detExec x k cfg0)).1.state
      rw [hkeq]
    change P.isAccept q.state = false
    rw [hqst, hmatch, ht_acc, hnlx]

/-- **Unconditional Catalytic Inclusion (`CUL ⊆ CNL` on `ClockedNDCatTM`):**
forgetting trace uniqueness yields `ClockedInCNL`. -/
theorem clocked_cul_subset_cnl {L : Word → Bool} (hL : ClockedInCUL L) : ClockedInCNL L :=
  let ⟨P, hP⟩ := hL
  ⟨P, fun x => ⟨(hP x).1, (hP x).2.1, (hP x).2.2.2.1, (hP x).2.2.2.2⟩⟩

/-! ### Step-Local `ClockedInCNL ⊆ ClockedInCPrL` via Counter-Free 3-State Gill Walk -/

private def gwStart (Q : Nat) : Fin (Q + 4) := ⟨Q, by omega⟩
private def gwA (Q : Nat) : Fin (Q + 4) := ⟨Q + 1, by omega⟩
private def gwB (Q : Nat) : Fin (Q + 4) := ⟨Q + 2, by omega⟩
private def gwAcc (Q : Nat) : Fin (Q + 4) := ⟨Q + 3, by omega⟩
private def gwSim {Q : Nat} (q : Fin Q) : Fin (Q + 4) := ⟨q.val, by omega⟩

private def gillDelta (P : ClockedNDCatTM) (coin : Bool) : CatDelta (P.numStates + 4) :=
  fun q sym wb cb =>
    if hq : q.val < P.numStates then
      let q0 : Fin P.numStates := ⟨q.val, hq⟩
      if P.halted q0 then ⟨q, .stay, wb, .stay, cb, .stay⟩
      else
        let tr :=
          if !coin then P.delta0 q0 sym wb cb
          else if P.branchMode q0 then P.delta1 q0 sym wb cb
          else P.delta0 q0 sym wb cb
        ⟨gwSim tr.nextState, tr.inMove, tr.writeWork, tr.workMove, tr.writeCat, tr.catMove⟩
    else if q.val = P.numStates then
      if !coin then ⟨gwA P.numStates, .stay, wb, .stay, cb, .stay⟩
      else ⟨gwSim P.startState, .stay, wb, .stay, cb, .stay⟩
    else if q.val = P.numStates + 1 then
      if !coin then ⟨gwA P.numStates, .stay, wb, .stay, cb, .stay⟩
      else ⟨gwB P.numStates, .stay, wb, .stay, cb, .stay⟩
    else ⟨gwAcc P.numStates, .stay, wb, .stay, cb, .stay⟩

/-- **Counter-Free Step-Local Gill Walk Machine (`gillWalkProb`):**
embeds any `ClockedNDCatTM` directly into a 2-coin `ClockedProbCatTM` preserving `sBound` and
`cBound` while biasing root coin `false` to `2^(T-1) - 2` accepting dummy walks and root coin
`true` to faithful simulation of `P`. -/
def gillWalkProb (P : ClockedNDCatTM) : ClockedProbCatTM where
  numStates := P.numStates + 4
  states_pos := by omega
  startState := gwStart P.numStates
  halted q :=
    decide (q.val = P.numStates + 3) ||
      (if h : q.val < P.numStates then P.halted ⟨q.val, h⟩ else false)
  accept q :=
    decide (q.val = P.numStates + 3) ||
      (if h : q.val < P.numStates then P.halted ⟨q.val, h⟩ && P.accept ⟨q.val, h⟩ else false)
  sCoeff := P.sCoeff
  sAdd := P.sAdd
  cCoeff := P.cCoeff
  cDeg := P.cDeg
  delta0 := gillDelta P false
  delta1 := gillDelta P true

private def gillLiftCfg (P : ClockedNDCatTM) (x : Word)
    (c : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)) :
    CatCfg (gillWalkProb P).numStates x.length ((gillWalkProb P).sBound x.length)
      ((gillWalkProb P).cBound x.length) :=
  ⟨gwSim c.state, c.inHead, c.workHead, c.catHead, c.workTape, c.catTape⟩

private theorem card_coin_split {k : Nat} (p : (Fin (k + 1) → Bool) → Bool) :
    (Finset.univ.filter fun π : Fin (k + 1) → Bool => p π = true).card =
      (Finset.univ.filter fun π : Fin k → Bool => p (Fin.cons false π) = true).card +
      (Finset.univ.filter fun π : Fin k → Bool => p (Fin.cons true π) = true).card := by
  let split : (Fin (k + 1) → Bool) ≃ Bool × (Fin k → Bool) :=
    { toFun := fun π => (π 0, fun i => π i.succ)
      invFun := fun q => Fin.cons q.1 q.2
      left_inv := fun π => by ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
      right_inv := fun ⟨_, _⟩ => by ext <;> simp }
  let S_f := Finset.univ.filter fun π : Fin k → Bool => p (Fin.cons false π) = true
  let S_t := Finset.univ.filter fun π : Fin k → Bool => p (Fin.cons true π) = true
  let U : Finset (Bool × (Fin k → Bool)) :=
    S_f.map ⟨fun t => (false, t), fun _ _ h => (Prod.mk.inj h).2⟩ ∪
    S_t.map ⟨fun t => (true, t), fun _ _ h => (Prod.mk.inj h).2⟩
  have hbij : (Finset.univ.filter fun π : Fin (k + 1) → Bool => p π = true).card = U.card := by
    refine Finset.card_bij (fun π _ => split π) ?_ (fun _ _ _ _ h => split.injective h) ?_
    · intro π hπ
      have hfun : (Fin.cons (π 0) fun i => π i.succ) = π := by
        ext i; cases i using Fin.cases with | zero => rfl | succ j => rfl
      have hrec : p (Fin.cons (π 0) fun i => π i.succ) = true := by
        rw [hfun]; exact (Finset.mem_filter.mp hπ).2
      cases hb : π 0
      · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨fun i => π i.succ,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb] at hrec; exact hrec⟩,
          Prod.ext hb.symm rfl⟩)
      · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨fun i => π i.succ,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hb] at hrec; exact hrec⟩,
          Prod.ext hb.symm rfl⟩)
    · intro q hq
      refine ⟨split.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, split.apply_symm_apply q⟩
      rcases Finset.mem_union.mp hq with h | h <;>
        rcases Finset.mem_map.mp h with ⟨t, ht, hqt⟩
      · subst hqt; exact (Finset.mem_filter.mp ht).2
      · subst hqt; exact (Finset.mem_filter.mp ht).2
  have hdisj : Disjoint
      (S_f.map ⟨fun t => (false, t), fun _ _ h => (Prod.mk.inj h).2⟩)
      (S_t.map ⟨fun t => (true, t), fun _ _ h => (Prod.mk.inj h).2⟩) := by
    rw [Finset.disjoint_left]
    rintro ⟨_, _⟩ h1 h2
    rcases Finset.mem_map.mp h1 with ⟨_, _, e1⟩
    rcases Finset.mem_map.mp h2 with ⟨_, _, e2⟩
    have hcon := e1.trans e2.symm
    cases (Prod.mk.inj hcon).1
  rw [hbij, Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map]

private theorem gillDummy_step (P : ClockedNDCatTM) (x : Word)
    (c : CatCfg (gillWalkProb P).numStates x.length ((gillWalkProb P).sBound x.length)
      ((gillWalkProb P).cBound x.length))
    (hc : c.state = gwA P.numStates ∨ c.state = gwB P.numStates ∨ c.state = gwAcc P.numStates)
    (b : Bool) :
    ((gillWalkProb P).probStep x c b).catTape = c.catTape ∧
    (c.state = gwAcc P.numStates → (gillWalkProb P).probStep x c b = c) ∧
    (c.state = gwB P.numStates → ((gillWalkProb P).probStep x c b).state = gwAcc P.numStates) ∧
    (c.state = gwA P.numStates →
      ((gillWalkProb P).probStep x c b).state = if b then gwB P.numStates else gwA P.numStates) := by
  have hc' := hc
  rcases hc' with hA | hB | hAcc
  · have hnh : (gillWalkProb P).halted c.state = false := by rw [hA]; simp [gillWalkProb, gwA]
    have hstep : (gillWalkProb P).probStep x c b = applyCatDelta (gillDelta P b) x c := by
      rw [ClockedProbCatTM.probStep]
      simp only [hnh, Bool.false_eq_true, ↓reduceIte]
      cases b <;> rfl
    have hdelta : gillDelta P b c.state (readInput x c.inHead.val)
        (readTapeBit c.workTape c.workHead) (readTapeBit c.catTape c.catHead) =
        ⟨if b then gwB P.numStates else gwA P.numStates, .stay,
          readTapeBit c.workTape c.workHead, .stay,
          readTapeBit c.catTape c.catHead, .stay⟩ := by
      dsimp only [gillDelta]
      rw [hA]; dsimp only [gwA]
      have hlt : ¬ (P.numStates + 1) < P.numStates := by omega
      have hne0 : P.numStates + 1 ≠ P.numStates := by omega
      simp only [hlt, ↓reduceDIte, hne0, ↓reduceIte]
      cases b <;> rfl
    have hst : ((gillWalkProb P).probStep x c b).state =
        if b then gwB P.numStates else gwA P.numStates := by
      rw [hstep]; dsimp only [applyCatDelta]; rw [hdelta]
    have hcat : ((gillWalkProb P).probStep x c b).catTape = c.catTape := by
      rw [hstep]; dsimp only [applyCatDelta]; rw [hdelta]
      exact writeTapeBit_readTapeBit_any _ _
    exact ⟨hcat,
      (fun h => absurd (congrArg Fin.val (hA.symm.trans h)) (by dsimp [gwA, gwAcc]; omega)),
      (fun h => absurd (congrArg Fin.val (hA.symm.trans h)) (by dsimp [gwA, gwB]; omega)),
      (fun _ => hst)⟩
  · have hnh : (gillWalkProb P).halted c.state = false := by rw [hB]; simp [gillWalkProb, gwB]
    have hstep : (gillWalkProb P).probStep x c b = applyCatDelta (gillDelta P b) x c := by
      rw [ClockedProbCatTM.probStep]
      simp only [hnh, Bool.false_eq_true, ↓reduceIte]
      cases b <;> rfl
    have hdelta : gillDelta P b c.state (readInput x c.inHead.val)
        (readTapeBit c.workTape c.workHead) (readTapeBit c.catTape c.catHead) =
        ⟨gwAcc P.numStates, .stay,
          readTapeBit c.workTape c.workHead, .stay,
          readTapeBit c.catTape c.catHead, .stay⟩ := by
      dsimp only [gillDelta]
      rw [hB]; dsimp only [gwB]
      have hlt : ¬ (P.numStates + 2) < P.numStates := by omega
      have hne0 : P.numStates + 2 ≠ P.numStates := by omega
      have hne1 : P.numStates + 2 ≠ P.numStates + 1 := by omega
      simp only [hlt, ↓reduceDIte, hne0, hne1, ↓reduceIte]
    have hst : ((gillWalkProb P).probStep x c b).state = gwAcc P.numStates := by
      rw [hstep]; dsimp only [applyCatDelta]; rw [hdelta]
    have hcat : ((gillWalkProb P).probStep x c b).catTape = c.catTape := by
      rw [hstep]; dsimp only [applyCatDelta]; rw [hdelta]
      exact writeTapeBit_readTapeBit_any _ _
    exact ⟨hcat,
      (fun h => absurd (congrArg Fin.val (hB.symm.trans h)) (by dsimp [gwB, gwAcc]; omega)),
      (fun _ => hst),
      (fun h => absurd (congrArg Fin.val (hB.symm.trans h)) (by dsimp [gwB, gwA]; omega))⟩
  · have hh : (gillWalkProb P).halted c.state = true := by simp [gillWalkProb, hAcc, gwAcc]
    have hp : (gillWalkProb P).probStep x c b = c := by simp [ClockedProbCatTM.probStep, hh]
    exact ⟨by rw [hp], (fun _ => hp),
      (fun h => absurd (congrArg Fin.val (hAcc.symm.trans h)) (by dsimp [gwAcc, gwB]; omega)),
      (fun h => absurd (congrArg Fin.val (hAcc.symm.trans h)) (by dsimp [gwAcc, gwA]; omega))⟩

private theorem gillWalkProb_dummy_branch (P : ClockedNDCatTM) (x : Word) :
    let G := gillWalkProb P
    ∀ (k : Nat) (c : CatCfg G.numStates x.length (G.sBound x.length) (G.cBound x.length)),
      (c.state = gwA P.numStates ∨ c.state = gwB P.numStates ∨ c.state = gwAcc P.numStates) →
      (∀ (π : Fin k → Bool), (G.evalProbPath x k c π).catTape = c.catTape) ∧
      (c.state = gwAcc P.numStates →
        (Finset.univ.filter fun π : Fin k → Bool =>
          G.accept (G.evalProbPath x k c π).state = true).card = 2 ^ k) ∧
      (1 ≤ k → c.state = gwB P.numStates →
        (Finset.univ.filter fun π : Fin k → Bool =>
          G.accept (G.evalProbPath x k c π).state = true).card = 2 ^ k) ∧
      (1 ≤ k → c.state = gwA P.numStates →
        (Finset.univ.filter fun π : Fin k → Bool =>
          G.accept (G.evalProbPath x k c π).state = true).card = 2 ^ k - 2) := by
  intro G k
  induction k with
  | zero =>
      intro c _
      refine ⟨fun _ => rfl, fun hacc => ?_, fun h1 => by omega, fun h1 => by omega⟩
      have ha : G.accept c.state = true := by simp [G, gillWalkProb, hacc, gwAcc]
      have hf : (Finset.univ.filter fun π : Fin 0 → Bool =>
          G.accept (G.evalProbPath x 0 c π).state = true) = Finset.univ := by
        ext π; simp [ClockedProbCatTM.evalProbPath, ha]
      rw [hf, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, pow_zero]
  | succ k ih =>
      intro c hc
      have hstValid : ∀ b, (G.probStep x c b).state = gwA P.numStates ∨
          (G.probStep x c b).state = gwB P.numStates ∨
          (G.probStep x c b).state = gwAcc P.numStates := by
        intro b
        have hc_copy := hc
        rcases hc_copy with hA | hB | hAcc
        · have hs := (gillDummy_step P x c hc b).2.2.2 hA
          cases b
          · left; simpa using hs
          · right; left; simpa using hs
        · right; right; exact (gillDummy_step P x c hc b).2.2.1 hB
        · right; right; rw [(gillDummy_step P x c hc b).2.1 hAcc, hAcc]
      have hConsEval : ∀ {m : Nat} (cfg : CatCfg G.numStates x.length (G.sBound x.length)
          (G.cBound x.length)) (b : Bool) (π : Fin m → Bool),
          G.evalProbPath x (m + 1) cfg (Fin.cons b π) =
            G.evalProbPath x m (G.probStep x cfg b) π := fun {m} cfg b π => by
        change G.evalProbPath x m (G.probStep x cfg (Fin.cons (α := fun _ => Bool) b π 0))
          (fun i : Fin m => Fin.cons (α := fun _ => Bool) b π i.succ) = _
        simp [Fin.cons_zero, Fin.cons_succ]
      refine ⟨fun π => ?_, fun hacc => ?_, fun _ hB => ?_, fun _ hA => ?_⟩
      · exact ((ih _ (hstValid (π 0))).1 _).trans (gillDummy_step P x c hc (π 0)).1
      · rw [card_coin_split]
        have hf := (ih _ (hstValid false)).2.1 (by rw [(gillDummy_step P x c hc false).2.1 hacc, hacc])
        have ht := (ih _ (hstValid true)).2.1 (by rw [(gillDummy_step P x c hc true).2.1 hacc, hacc])
        simp_rw [hConsEval]
        rw [hf, ht, pow_succ']; omega
      · rw [card_coin_split]
        have hf := (ih _ (hstValid false)).2.1 ((gillDummy_step P x c hc false).2.2.1 hB)
        have ht := (ih _ (hstValid true)).2.1 ((gillDummy_step P x c hc true).2.2.1 hB)
        simp_rw [hConsEval]
        rw [hf, ht, pow_succ']; omega
      · rw [card_coin_split]
        cases k with
        | zero =>
            have hAf := (gillDummy_step P x c hc false).2.2.2 hA
            have hBt := (gillDummy_step P x c hc true).2.2.2 hA
            simp only [Bool.false_eq_true, ↓reduceIte] at hAf
            simp only [↓reduceIte] at hBt
            have hltA : ¬ P.numStates + 1 < P.numStates := by omega
            have hltB : ¬ P.numStates + 2 < P.numStates := by omega
            have hf : G.accept (G.probStep x c false).state = false := by
              rw [hAf]; simp [G, gillWalkProb, gwA, hltA]
            have ht : G.accept (G.probStep x c true).state = false := by
              rw [hBt]; simp [G, gillWalkProb, gwB, hltB]
            have e1 : (Finset.univ.filter fun π : Fin 0 → Bool =>
                G.accept (G.evalProbPath x 1 c (Fin.cons false π)).state = true) = ∅ := by
              ext π; simp [ClockedProbCatTM.evalProbPath, hf]
            have e2 : (Finset.univ.filter fun π : Fin 0 → Bool =>
                G.accept (G.evalProbPath x 1 c (Fin.cons true π)).state = true) = ∅ := by
              ext π; simp [ClockedProbCatTM.evalProbPath, ht]
            rw [e1, e2, Finset.card_empty]; rfl
        | succ k' =>
            have hk1 : 1 ≤ k' + 1 := Nat.succ_pos _
            have hf := (ih _ (hstValid false)).2.2.2 hk1
              (by simpa using (gillDummy_step P x c hc false).2.2.2 hA)
            have ht := (ih _ (hstValid true)).2.2.1 hk1
              (by simpa using (gillDummy_step P x c hc true).2.2.2 hA)
            have hpow : 2 ≤ 2 ^ (k' + 1) := by
              have : 1 ≤ 2 ^ k' := Nat.one_le_two_pow; rw [pow_succ']; omega
            simp_rw [hConsEval]
            rw [hf, ht, pow_succ']; omega

private theorem gillWalkProb_sim_step (P : ClockedNDCatTM) (x : Word)
    (c : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)) (b : Bool) :
    let G := gillWalkProb P
    let M := P.toBKLS16Machine x.length
    (P.halted c.state = true → G.probStep x (gillLiftCfg P x c) b = gillLiftCfg P x c) ∧
    (P.halted c.state = false →
      ∃ c', G.probStep x (gillLiftCfg P x c) b = gillLiftCfg P x c' ∧
        catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c' ∈
          M.step x (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c)) := by
  intro G M
  constructor
  · intro hh
    have hgh : G.halted (gillLiftCfg P x c).state = true := by
      simp [G, gillWalkProb, gillLiftCfg, gwSim, c.state.isLt, hh]
    simp [ClockedProbCatTM.probStep, hgh]
  · intro hnh
    have hne3 : c.state.val ≠ P.numStates + 3 := by have := c.state.isLt; omega
    have hgnh : G.halted (gillLiftCfg P x c).state = false := by
      simp [G, gillWalkProb, gillLiftCfg, gwSim, hne3, c.state.isLt, hnh]
    let tr :=
      if !b then P.delta0 c.state (readInput x c.inHead.val)
          (readTapeBit c.workTape c.workHead) (readTapeBit c.catTape c.catHead)
      else if P.branchMode c.state then P.delta1 c.state (readInput x c.inHead.val)
          (readTapeBit c.workTape c.workHead) (readTapeBit c.catTape c.catHead)
      else P.delta0 c.state (readInput x c.inHead.val)
          (readTapeBit c.workTape c.workHead) (readTapeBit c.catTape c.catHead)
    let c' : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) :=
      { state := tr.nextState
        inHead := stepInputHead x.length c.inHead tr.inMove
        workHead := stepBoundedHead (P.sBound x.length) c.workHead tr.workMove
        catHead := stepBoundedHead (P.cBound x.length) c.catHead tr.catMove
        workTape := writeTapeBit c.workTape c.workHead tr.writeWork
        catTape := writeTapeBit c.catTape c.catHead tr.writeCat }
    refine ⟨c', ?_, ?_⟩
    · have hstep : G.probStep x (gillLiftCfg P x c) b =
          applyCatDelta (gillDelta P b) x (gillLiftCfg P x c) := by
        rw [ClockedProbCatTM.probStep]
        simp only [hgnh, Bool.false_eq_true, ↓reduceIte]
        cases b <;> rfl
      rw [hstep]
      dsimp only [applyCatDelta, gillLiftCfg, gillDelta, gwSim]
      simp only [c.state.isLt, ↓reduceDIte, hnh, Bool.false_eq_true, ↓reduceIte]
      cases b
      · simp only [c', tr, Bool.not_false, ↓reduceIte]; rfl
      · by_cases hbr : P.branchMode c.state = true
        · simp only [c', tr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbr]; rfl
        · have hbrf : P.branchMode c.state = false := Bool.eq_false_iff.mpr hbr
          simp only [c', tr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbrf]; rfl
    · dsimp only [M, ClockedNDCatTM.toBKLS16Machine]
      simp only [↓reduceDIte]
      have hst : (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c).1.state =
          c.state := rfl
      rw [hst, hnh]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hbr : P.branchMode c.state = true
      · simp only [hbr, ↓reduceIte]
        cases b
        · refine List.mem_cons.mpr (Or.inl ?_)
          rw [applyCatDeltaSplit_rfl, Equiv.symm_apply_apply]; simp [c', tr, applyCatDelta]
        · refine List.mem_cons.mpr (Or.inr (List.mem_singleton.mpr ?_))
          rw [applyCatDeltaSplit_rfl, Equiv.symm_apply_apply]; simp [c', tr, hbr, applyCatDelta]
      · have hbrf : P.branchMode c.state = false := Bool.eq_false_iff.mpr hbr
        simp only [hbrf, Bool.false_eq_true, ↓reduceIte, List.mem_singleton]
        rw [applyCatDeltaSplit_rfl, Equiv.symm_apply_apply]
        cases b <;> simp [c', tr, hbrf, applyCatDelta]

private theorem reachStep_split_first {Clean Cat Inp : Type} (M : CatNDMachine Clean Cat Inp)
    (x : Inp) (k : Nat) (u v : Clean × Cat) :
    ReachStep M x (k + 1) u v → ∃ w, w ∈ M.step x u ∧ ReachStep M x k w v := by
  induction k generalizing v with
  | zero => intro hr; cases hr with | step h0 hv => cases h0; exact ⟨v, hv, ReachStep.refl v⟩
  | succ k ih =>
      intro hr
      cases hr with
      | @step _ _ m _ hm hv =>
          obtain ⟨w, hw, hrm⟩ := ih m hm
          exact ⟨w, hw, ReachStep.step hrm hv⟩

private theorem gillWalkProb_sim_spec (P : ClockedNDCatTM) (x : Word) :
    let G := gillWalkProb P
    let M := P.toBKLS16Machine x.length
    (∀ (H k : Nat) (c : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length))
      (π : Fin k → Bool),
      NDHaltsAllPathsWithin M x H
        (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c) →
      H ≤ k →
      ∃ c', G.evalProbPath x k (gillLiftCfg P x c) π = gillLiftCfg P x c' ∧
        P.halted c'.state = true ∧
        Reach M x (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c)
          (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c')) ∧
    (∀ (H k : Nat) (u v : CleanCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) ×
      (Fin (P.cBound x.length) → Bool)),
      NDHaltsAllPathsWithin M x H u → ReachStep M x k u v → k ≤ H) ∧
    (∀ (k : Nat) (c₁ c₂ : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)),
      ReachStep M x k
        (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c₁)
        (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c₂) →
      ∃ pre : Fin k → Bool,
        G.evalProbPath x k (gillLiftCfg P x c₁) pre = gillLiftCfg P x c₂) := by
  intro G M
  have hAbs : ∀ m c (σ : Fin m → Bool), P.halted c.state = true →
      G.evalProbPath x m (gillLiftCfg P x c) σ = gillLiftCfg P x c := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ihm =>
        intro c σ hc
        change G.evalProbPath x m (G.probStep x (gillLiftCfg P x c) (σ 0)) _ = _
        rw [(gillWalkProb_sim_step P x c (σ 0)).1 hc, ihm _ _ hc]
  have h1 : ∀ (H k : Nat) (c : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length))
      (π : Fin k → Bool),
      NDHaltsAllPathsWithin M x H
        (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c) →
      H ≤ k →
      ∃ c', G.evalProbPath x k (gillLiftCfg P x c) π = gillLiftCfg P x c' ∧
        P.halted c'.state = true ∧
        Reach M x (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c)
          (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c') := by
    intro H
    induction H with
    | zero => intro k c π hnh _; exact ⟨c, hAbs k c π hnh, hnh, reach_refl _ _ _⟩
    | succ H ih =>
        intro k c π hnh hk
        by_cases hhc : P.halted c.state = true
        · exact ⟨c, hAbs k c π hhc, hhc, reach_refl _ _ _⟩
        · have hhcf : P.halted c.state = false := Bool.eq_false_iff.mpr hhc
          cases k with
          | zero => omega
          | succ k' =>
              have hrest : ∀ nxt ∈ M.step x (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
                  (P.cBound x.length) c), NDHaltsAllPathsWithin M x H nxt := by
                rcases hnh with hbad | hok
                · exfalso
                  have hbad' : P.halted c.state = true := hbad
                  rw [hhcf] at hbad'; cases hbad'
                · exact hok
              obtain ⟨c₁, hs1, hm1⟩ := (gillWalkProb_sim_step P x c (π 0)).2 hhcf
              obtain ⟨c', hc', hhalt', hr'⟩ := ih k' c₁ (fun i => π i.succ) (hrest _ hm1) (by omega)
              refine ⟨c', ?_, hhalt', reach_trans (reach_of_mem_step hm1) hr'⟩
              change G.evalProbPath x k' (G.probStep x (gillLiftCfg P x c) (π 0)) _ = _
              rw [hs1, hc']
  have h2 : ∀ (H k : Nat) (u v : CleanCatCfg P.numStates x.length (P.sBound x.length)
      (P.cBound x.length) × (Fin (P.cBound x.length) → Bool)),
      NDHaltsAllPathsWithin M x H u → ReachStep M x k u v → k ≤ H := by
    intro H
    induction H with
    | zero =>
        intro k u v hnh hr
        cases k with
        | zero => exact Nat.zero_le _
        | succ k' =>
            obtain ⟨w, hw, _⟩ := reachStep_split_first M x k' u v hr
            exfalso
            have hu : P.halted u.1.state = true := hnh
            simp only [M, ClockedNDCatTM.toBKLS16Machine, ↓reduceDIte, hu, ↓reduceIte] at hw
            cases hw
    | succ H ih =>
        intro k u v hnh hr
        cases k with
        | zero => exact Nat.zero_le _
        | succ k' =>
            obtain ⟨w, hw, hr'⟩ := reachStep_split_first M x k' u v hr
            rcases hnh with hbad | hok
            · exfalso
              have hbad' : P.halted u.1.state = true := hbad
              simp only [M, ClockedNDCatTM.toBKLS16Machine, ↓reduceDIte, hbad', ↓reduceIte] at hw
              cases hw
            · exact Nat.succ_le_succ (ih k' w v (hok w hw) hr')
  have hSnoc : ∀ (k : Nat) (c : CatCfg G.numStates x.length (G.sBound x.length) (G.cBound x.length))
      (pre : Fin k → Bool) (b : Bool),
      G.evalProbPath x (k + 1) c (fun i : Fin (k + 1) =>
        if h : i.val < k then pre ⟨i.val, h⟩ else b) =
        G.probStep x (G.evalProbPath x k c pre) b := by
    intro k
    induction k with
    | zero => intro c _ b; rfl
    | succ k ih =>
        intro c pre b
        change G.evalProbPath x (k + 1) (G.probStep x c (pre 0))
          (fun i : Fin (k + 1) =>
            if h : i.succ.val < k + 1 then pre ⟨i.succ.val, h⟩ else b) = _
        have e2 : (fun i : Fin (k + 1) =>
            if h : i.succ.val < k + 1 then pre ⟨i.succ.val, h⟩ else b) =
            (fun i : Fin (k + 1) => if h : i.val < k then pre ⟨i.val + 1, Nat.succ_lt_succ h⟩ else b) := by
          ext i; by_cases hi : i.val < k <;> simp [hi]
        rw [e2]
        exact ih (G.probStep x c (pre 0)) (fun i => pre i.succ) b
  have h3 : ∀ (k : Nat) (c₁ c₂ : CatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)),
      ReachStep M x k
        (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c₁)
        (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c₂) →
      ∃ pre : Fin k → Bool,
        G.evalProbPath x k (gillLiftCfg P x c₁) pre = gillLiftCfg P x c₂ := by
    intro k
    induction k with
    | zero =>
        intro c₁ c₂ hr
        let eqv := catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length)
        generalize hu1 : eqv c₁ = u1 at hr
        generalize hu2 : eqv c₂ = u2 at hr
        cases hr
        exact ⟨Fin.elim0, congrArg (gillLiftCfg P x) (eqv.injective (hu1.trans hu2.symm))⟩
    | succ k ih =>
        intro c₁ c₂ hr
        cases hr with
        | @step _ _ u _ hr1 hu2 =>
            let eqv := catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length)
            let c_mid := eqv.symm u
            have heq_u : eqv c_mid = u := eqv.apply_symm_apply u
            rw [← heq_u] at hr1 hu2
            obtain ⟨pre_k, hpk⟩ := ih c₁ c_mid hr1
            have hnh : P.halted c_mid.state = false := by
              by_contra hh
              have hh' : P.halted c_mid.state = true := Bool.eq_true_of_not_eq_false hh
              dsimp only [M, ClockedNDCatTM.toBKLS16Machine] at hu2
              simp only [↓reduceDIte] at hu2
              have hst : (eqv c_mid).1.state = c_mid.state := rfl
              rw [hst, hh'] at hu2; simp at hu2
            have hne3 : c_mid.state.val ≠ P.numStates + 3 := by have := c_mid.state.isLt; omega
            have hgnh : G.halted (gillLiftCfg P x c_mid).state = false := by
              simp [G, gillWalkProb, gillLiftCfg, gwSim, hne3, c_mid.state.isLt, hnh]
            have hstepBool : ∀ (b : Bool) (δ : CatDelta P.numStates),
                (if b then (if P.branchMode c_mid.state then P.delta1 else P.delta0) else P.delta0) = δ →
                G.probStep x (gillLiftCfg P x c_mid) b = gillLiftCfg P x (applyCatDelta δ x c_mid) := by
              intro b δ hδ
              have hstep : G.probStep x (gillLiftCfg P x c_mid) b =
                  applyCatDelta (gillDelta P b) x (gillLiftCfg P x c_mid) := by
                rw [ClockedProbCatTM.probStep]
                simp only [hgnh, Bool.false_eq_true, ↓reduceIte]
                cases b <;> rfl
              rw [hstep]
              dsimp only [applyCatDelta, gillLiftCfg, gillDelta, gwSim]
              simp only [c_mid.state.isLt, ↓reduceDIte, hnh, Bool.false_eq_true, ↓reduceIte]
              subst hδ
              cases b
              · simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte]; rfl
              · by_cases hbr : P.branchMode c_mid.state = true
                · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbr]; rfl
                · have hbrf : P.branchMode c_mid.state = false := Bool.eq_false_iff.mpr hbr
                  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hbrf]; rfl
            obtain ⟨b, hb⟩ : ∃ b : Bool, G.probStep x (gillLiftCfg P x c_mid) b = gillLiftCfg P x c₂ := by
              dsimp only [M, ClockedNDCatTM.toBKLS16Machine] at hu2
              simp only [↓reduceDIte] at hu2
              have hst : (eqv c_mid).1.state = c_mid.state := rfl
              rw [hst, hnh] at hu2
              simp only [Bool.false_eq_true, ↓reduceIte] at hu2
              by_cases hbr : P.branchMode c_mid.state = true
              · simp only [hbr, ↓reduceIte] at hu2
                rcases List.mem_cons.mp hu2 with h0 | h1
                · refine ⟨false, ?_⟩
                  rw [hstepBool false P.delta0 rfl]; congr 1
                  exact eqv.injective (by rw [h0, applyCatDeltaSplit_rfl, eqv.symm_apply_apply])
                · refine ⟨true, ?_⟩
                  rw [hstepBool true P.delta1 (by simp [hbr])]; congr 1
                  exact eqv.injective (by
                    rw [List.mem_singleton.mp h1, applyCatDeltaSplit_rfl, eqv.symm_apply_apply])
              · have hbrf : P.branchMode c_mid.state = false := Bool.eq_false_iff.mpr hbr
                simp only [hbrf, Bool.false_eq_true, ↓reduceIte] at hu2
                refine ⟨false, ?_⟩
                rw [hstepBool false P.delta0 rfl]; congr 1
                exact eqv.injective (by
                  rw [List.mem_singleton.mp hu2, applyCatDeltaSplit_rfl, eqv.symm_apply_apply])
            refine ⟨fun i : Fin (k + 1) => if h : i.val < k then pre_k ⟨i.val, h⟩ else b, ?_⟩
            rw [hSnoc, hpk, hb]
  exact ⟨h1, h2, h3⟩

/-- **Uniform Nondeterministic to Probabilistic Catalytic Inclusion (`CNL ⊆ CPrL`):**
every `ClockedNDCatTM` deciding `L` embeds step-locally into `gillWalkProb P : ClockedProbCatTM`
preserving universal tape restoration and separating strict majority from strict minority. -/
theorem clocked_cnl_subset_cprl {L : Word → Bool} (hL : ClockedInCNL L) : ClockedInCPrL L := by
  obtain ⟨P, hP⟩ := hL
  let G := gillWalkProb P
  refine ⟨G, fun x => ?_⟩
  obtain ⟨hres, hhalts, hpos, hneg⟩ := hP x
  let T := G.timeBound x.length
  let M := G.cfgBound x.length + 1
  have hT_eq : T = M + 1 := rfl
  have hM_ge : P.cfgBound x.length + 9 ≤ M := by
    have hP_pos : 2 ≤ (x.length + 2) * max (P.sBound x.length) 1 * max (P.cBound x.length) 1 *
        2 ^ P.sBound x.length * 2 ^ P.cBound x.length := by
      have h1 : 2 ≤ x.length + 2 := by omega
      have h2 : 1 ≤ max (P.sBound x.length) 1 := le_max_right _ _
      have h3 : 1 ≤ max (P.cBound x.length) 1 := le_max_right _ _
      have h4 : 1 ≤ 2 ^ P.sBound x.length := Nat.one_le_two_pow
      have h5 : 1 ≤ 2 ^ P.cBound x.length := Nat.one_le_two_pow
      have h23 : 0 < max (P.sBound x.length) 1 * max (P.cBound x.length) 1 := Nat.mul_pos h2 h3
      have h45 : 0 < 2 ^ P.sBound x.length * 2 ^ P.cBound x.length := Nat.mul_pos h4 h5
      have hrestPos : 0 < max (P.sBound x.length) 1 * max (P.cBound x.length) 1 *
          2 ^ P.sBound x.length * 2 ^ P.cBound x.length := by
        rw [mul_assoc (max (P.sBound x.length) 1 * max (P.cBound x.length) 1)]
        exact Nat.mul_pos h23 h45
      calc 2 ≤ x.length + 2 := h1
        _ ≤ (x.length + 2) * (max (P.sBound x.length) 1 * max (P.cBound x.length) 1 *
            2 ^ P.sBound x.length * 2 ^ P.cBound x.length) := Nat.le_mul_of_pos_right _ hrestPos
        _ = (x.length + 2) * max (P.sBound x.length) 1 * max (P.cBound x.length) 1 *
            2 ^ P.sBound x.length * 2 ^ P.cBound x.length := by ring
    change P.cfgBound x.length + 9 ≤ (P.numStates + 4) * (x.length + 2) *
      max (P.sBound x.length) 1 * max (P.cBound x.length) 1 * 2 ^ P.sBound x.length *
      2 ^ P.cBound x.length + 1
    have hmul : (P.numStates + 4) * (x.length + 2) * max (P.sBound x.length) 1 *
        max (P.cBound x.length) 1 * 2 ^ P.sBound x.length * 2 ^ P.cBound x.length =
        P.cfgBound x.length + 4 * ((x.length + 2) * max (P.sBound x.length) 1 *
          max (P.cBound x.length) 1 * 2 ^ P.sBound x.length * 2 ^ P.cBound x.length) := by
      simp only [ClockedNDCatTM.cfgBound, ClockedNDCatTM.cleanBound]; ring
    rw [hmul]; omega
  have hM1 : 1 ≤ M := by omega
  have hSpec := gillWalkProb_sim_spec P x
  have hRoot : ∀ τ : Fin (G.cBound x.length) → Bool,
      let cfg0 := initCatCfg G.numStates x.length (G.sBound x.length) (G.cBound x.length)
        G.startState τ
      let cfgP0 := initCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)
        P.startState τ
      (G.probStep x cfg0 false).state = gwA P.numStates ∧
      (G.probStep x cfg0 false).catTape = τ ∧
      G.probStep x cfg0 true = gillLiftCfg P x cfgP0 := by
    intro τ cfg0 cfgP0
    have hlt : ¬ P.numStates < P.numStates := Nat.lt_irrefl _
    have hne3 : P.numStates ≠ P.numStates + 3 := by omega
    have hnh : G.halted cfg0.state = false := by
      dsimp only [cfg0, initCatCfg, G, gillWalkProb, gwStart]
      simp
    have hpeqf : G.probStep x cfg0 false = applyCatDelta G.delta0 x cfg0 := by
      simp only [ClockedProbCatTM.probStep, hnh, Bool.false_eq_true, ↓reduceIte]
    have hpeqt : G.probStep x cfg0 true = applyCatDelta G.delta1 x cfg0 := by
      simp only [ClockedProbCatTM.probStep, hnh, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · rw [hpeqf]
      simp [applyCatDelta, G, gillWalkProb, gillDelta, cfg0, initCatCfg, gwStart]
    · rw [hpeqf]
      simp only [applyCatDelta, G, gillWalkProb, gillDelta, cfg0, initCatCfg, gwStart, hlt,
        ↓reduceDIte, ↓reduceIte, Bool.not_false]
      exact writeTapeBit_readTapeBit_any _ _
    · rw [hpeqt]
      dsimp only [applyCatDelta, G, gillWalkProb, gillDelta, gillLiftCfg, cfg0, cfgP0, initCatCfg,
        gwStart]
      simp only [hlt, ↓reduceDIte, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
      congr 1
      · exact writeTapeBit_readTapeBit_any _ _
      · exact writeTapeBit_readTapeBit_any _ _
  refine ⟨?_, ?_⟩
  · intro τ π
    obtain ⟨hAf, hCatf, hSimt⟩ := hRoot τ
    let π' : Fin (M + 1) → Bool := π
    change (G.evalProbPath x M (G.probStep x _ (π' 0)) (fun i => π' i.succ)).catTape = τ
    cases hb : π' 0
    · have hd := (gillWalkProb_dummy_branch P x M _ (Or.inl hAf)).1 (fun i => π' i.succ)
      exact hd.trans hCatf
    · let cfgP0 := initCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length)
        P.startState τ
      have hhaltP0 : NDHaltsAllPathsWithin (P.toBKLS16Machine x.length) x (P.cfgBound x.length)
          (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) cfgP0) :=
        hhalts τ
      obtain ⟨c', hc', hhalt', hr'⟩ := hSpec.1 (P.cfgBound x.length) M cfgP0 (fun i => π' i.succ)
        hhaltP0 (by omega)
      rw [hSimt, hc']
      exact hres τ (catCfgSplitEquiv P.numStates x.length (P.sBound x.length) (P.cBound x.length) c').1
        c'.catTape hhalt' hr'
  · intro τ
    obtain ⟨hAf, _, hSimt⟩ := hRoot τ
    have hDum := (gillWalkProb_dummy_branch P x M _ (Or.inl hAf)).2.2.2 hM1 hAf
    have hSplit : G.acceptCount x T τ =
        (Finset.univ.filter fun π : Fin M → Bool =>
          G.accept (G.evalProbPath x M (G.probStep x (initCatCfg G.numStates x.length (G.sBound x.length)
            (G.cBound x.length) G.startState τ) false) π).state = true).card +
        (Finset.univ.filter fun π : Fin M → Bool =>
          G.accept (G.evalProbPath x M (G.probStep x (initCatCfg G.numStates x.length (G.sBound x.length)
            (G.cBound x.length) G.startState τ) true) π).state = true).card := by
      dsimp only [ClockedProbCatTM.acceptCount]
      rw [hT_eq]
      exact card_coin_split _
    rw [hSplit, hDum]
    constructor
    · intro hlx
      obtain ⟨q_acc, hq_h, hq_a, k, hrk⟩ := hpos hlx τ
      have hk_le : k ≤ P.cfgBound x.length := hSpec.2.1 (P.cfgBound x.length) k _ _ (hhalts τ) hrk
      let c₀ := initCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) P.startState τ
      have hreach_q := (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
        (P.cBound x.length)).apply_symm_apply (q_acc, τ)
      rw [← hreach_q] at hrk
      obtain ⟨pre, hpre⟩ := hSpec.2.2 k c₀ ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
        (P.cBound x.length)).symm (q_acc, τ)) hrk
      let d := M - k
      have hsplitPath : ∀ (a b T' : Nat) (hT' : T' = a + b)
          (cfg : CatCfg G.numStates x.length (G.sBound x.length) (G.cBound x.length))
          (preA : Fin a → Bool) (p : Fin T' → Bool),
          (∀ j : Fin a, p ⟨j.val, by omega⟩ = preA j) →
          G.evalProbPath x T' cfg p =
            G.evalProbPath x b (G.evalProbPath x a cfg preA) (fun i => p ⟨a + i.val, by omega⟩) := by
        have hcongr : ∀ {m₁ m₂ : Nat} (hm : m₁ = m₂)
            (cfg : CatCfg G.numStates x.length (G.sBound x.length) (G.cBound x.length))
            (f₁ : Fin m₁ → Bool) (f₂ : Fin m₂ → Bool),
            (∀ i : Fin m₂, f₁ ⟨i.val, hm ▸ i.isLt⟩ = f₂ i) →
            G.evalProbPath x m₁ cfg f₁ = G.evalProbPath x m₂ cfg f₂ := by
          intro m₁ m₂ hm cfg f₁ f₂ hf; subst hm; congr 1; funext i; exact hf i
        intro a
        induction a with
        | zero =>
            intro b T' hT' cfg preA p _
            exact hcongr (by omega : T' = b) cfg p (fun i => p ⟨0 + i.val, by omega⟩)
              (fun i => congrArg p (Fin.ext (by simp)))
        | succ a iha =>
            intro b T' hT' cfg preA p hag
            have hstep1 : G.evalProbPath x T' cfg p =
                G.evalProbPath x (a + b) (G.probStep x cfg (preA 0))
                  (fun i => p ⟨i.val + 1, by omega⟩) := by
              have hc := hcongr (by omega : T' = (a + b) + 1) cfg p
                (fun i => p ⟨i.val, by omega⟩) (fun _ => rfl)
              rw [hc]
              dsimp only [ClockedProbCatTM.evalProbPath]
              have h0 : p ⟨(0 : Fin ((a + b) + 1)).val, by omega⟩ = preA 0 := hag 0
              rw [h0]
              rfl
            rw [hstep1]
            have ih' := iha b (a + b) rfl (G.probStep x cfg (preA 0))
              (fun i => preA i.succ) (fun i => p ⟨i.val + 1, by omega⟩)
              (fun j => hag j.succ)
            rw [ih']
            congr 1; funext i; congr 1; ext; simp only; omega
      have hAbs_tail : ∀ (tail : Fin d → Bool) (π' : Fin M → Bool),
          (∀ j : Fin k, π' ⟨j.val, by omega⟩ = pre j) →
          G.evalProbPath x M (gillLiftCfg P x c₀) π' =
            gillLiftCfg P x ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
              (P.cBound x.length)).symm (q_acc, τ)) := by
        intro tail π' hagree
        rw [hsplitPath k d M (by omega) (gillLiftCfg P x c₀) pre π' hagree, hpre]
        have hHalted_q : P.halted ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
            (P.cBound x.length)).symm (q_acc, τ)).state = true := hq_h
        have hAbsEnd : ∀ m σ, G.evalProbPath x m (gillLiftCfg P x ((catCfgSplitEquiv P.numStates x.length
            (P.sBound x.length) (P.cBound x.length)).symm (q_acc, τ))) σ =
            gillLiftCfg P x ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
              (P.cBound x.length)).symm (q_acc, τ)) := by
          intro m
          induction m with
          | zero => intro _; rfl
          | succ m ihm =>
              intro σ
              change G.evalProbPath x m (G.probStep x _ (σ 0)) _ = _
              rw [(gillWalkProb_sim_step P x _ (σ 0)).1 hHalted_q, ihm]
        exact hAbsEnd d _
      let emb : (Fin d → Bool) → (Fin M → Bool) := fun tail j =>
        if hj : j.val < k then pre ⟨j.val, hj⟩ else tail ⟨j.val - k, by omega⟩
      have hemb_inj : Function.Injective emb := by
        intro t1 t2 ht
        funext i
        have := congrFun ht ⟨k + i.val, by omega⟩
        simp only [emb, show ¬ (k + i.val < k) by omega, ↓reduceDIte, Nat.add_sub_cancel_left] at this
        exact this
      have hcard_sim : 2 ^ d ≤ (Finset.univ.filter fun π : Fin M → Bool =>
          G.accept (G.evalProbPath x M (G.probStep x (initCatCfg G.numStates x.length (G.sBound x.length)
            (G.cBound x.length) G.startState τ) true) π).state = true).card := by
        have hle : ((Finset.univ : Finset (Fin d → Bool)).map ⟨emb, hemb_inj⟩).card ≤
            (Finset.univ.filter fun π : Fin M → Bool =>
              G.accept (G.evalProbPath x M (G.probStep x (initCatCfg G.numStates x.length (G.sBound x.length)
                (G.cBound x.length) G.startState τ) true) π).state = true).card := by
          refine Finset.card_le_card ?_
          intro π hπ
          rcases Finset.mem_map.mp hπ with ⟨tail, _, rfl⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [Function.Embedding.coeFn_mk]
          rw [hSimt, hAbs_tail tail (emb tail) (fun j => by simp [emb, j.isLt])]
          have hAcc_q : P.accept ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
              (P.cBound x.length)).symm (q_acc, τ)).state = true := hq_a
          have hHalted_q : P.halted ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
              (P.cBound x.length)).symm (q_acc, τ)).state = true := hq_h
          have hne3 : ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
              (P.cBound x.length)).symm (q_acc, τ)).state.val ≠ P.numStates + 3 := by
            have := ((catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
              (P.cBound x.length)).symm (q_acc, τ)).state.isLt
            omega
          simp [G, gillWalkProb, gillLiftCfg, gwSim, hne3, hHalted_q, hAcc_q]
        simpa [Finset.card_map, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool] using hle
      have hd_ge : 4 ≤ 2 ^ d := by
        have : 2 ≤ d := by omega
        calc (4 : Nat) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) this
      have hpowT : 2 ^ T = 2 * 2 ^ M := by rw [hT_eq, pow_succ']
      have hpowM : 2 ≤ 2 ^ M := by
        calc (2 : Nat) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM1
      rw [hpowT]; omega
    · intro hnlx
      have hzero : (Finset.univ.filter fun π : Fin M → Bool =>
          G.accept (G.evalProbPath x M (G.probStep x (initCatCfg G.numStates x.length (G.sBound x.length)
            (G.cBound x.length) G.startState τ) true) π).state = true) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro π _ hacc
        rw [hSimt] at hacc
        let c₀ := initCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) P.startState τ
        obtain ⟨c', hc', hhc', hrc'⟩ := hSpec.1 (P.cfgBound x.length) M c₀ π (hhalts τ) (by omega)
        rw [hc'] at hacc
        have hfalse := hneg hnlx τ (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
          (P.cBound x.length) c').1 (catCfgSplitEquiv P.numStates x.length (P.sBound x.length)
            (P.cBound x.length) c').2 hhc' hrc'
        have hne3 : c'.state.val ≠ P.numStates + 3 := by have := c'.state.isLt; omega
        simp [G, gillWalkProb, gillLiftCfg, gwSim, c'.state.isLt, hne3, hhc'] at hacc
        change P.accept c'.state = true at hacc
        change P.accept c'.state = false at hfalse
        rw [hfalse] at hacc; cases hacc
      rw [hzero, Finset.card_empty, add_zero]
      have hpowT : 2 ^ T = 2 * 2 ^ M := by rw [hT_eq, pow_succ']
      have hpowM : 2 ≤ 2 ^ M := by
        calc (2 : Nat) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ M := Nat.pow_le_pow_right (by omega) hM1
      rw [hpowT]; omega

/-- **Complement Closure of `ClockedInCPrL` (`KMPS '25`):**
negating the acceptance predicate flips `acceptCount` to `2 ^ T - acceptCount`. -/
theorem clocked_cprl_compl_closed {L : Word → Bool} (hL : ClockedInCPrL L) :
    ClockedInCPrL (fun x => !L x) := by
  obtain ⟨P, hP⟩ := hL
  let P' : ClockedProbCatTM :=
    { P with accept := fun q => !P.accept q }
  have hrun : ∀ x T cfg π, P'.evalProbPath x T cfg π = P.evalProbPath x T cfg π := by
    intro x T
    induction T with
    | zero => intro _ _; rfl
    | succ T ih =>
        intro cfg π
        change P'.evalProbPath x T (P'.probStep x cfg (π 0)) (fun i => π i.succ) =
          P.evalProbPath x T (P.probStep x cfg (π 0)) (fun i => π i.succ)
        exact ih (P.probStep x cfg (π 0)) (fun i => π i.succ)
  refine ⟨P', fun x => ?_⟩
  obtain ⟨hres, hprob⟩ := hP x
  refine ⟨fun τ π => by rw [hrun]; exact hres τ π, fun τ => ?_⟩
  let T := P.timeBound x.length
  let cfg0 := initCatCfg P.numStates x.length (P.sBound x.length) (P.cBound x.length) P.startState τ
  have hpart : P'.acceptCount x T τ + P.acceptCount x T τ = 2 ^ T := by
    let S1 := Finset.univ.filter fun π : Fin T → Bool =>
      (!P.accept (P.evalProbPath x T cfg0 π).state) = true
    let S2 := Finset.univ.filter fun π : Fin T → Bool =>
      P.accept (P.evalProbPath x T cfg0 π).state = true
    have hdisj : Disjoint S1 S2 := by
      rw [Finset.disjoint_left]
      intro π h1 h2
      simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      rw [h2] at h1; cases h1
    have hunion : S1 ∪ S2 = Finset.univ := by
      ext π
      simp only [S1, S2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases P.accept (P.evalProbPath x T cfg0 π).state <;> simp
    have hrun' : ∀ π : Fin T → Bool,
        (P'.evalProbPath x T (initCatCfg P'.numStates x.length (P'.sBound x.length)
          (P'.cBound x.length) P'.startState τ) π).state =
          (P.evalProbPath x T cfg0 π).state := fun π => congrArg CatCfg.state (hrun x T cfg0 π)
    have hS1 : S1.card = P'.acceptCount x T τ := by
      dsimp only [ClockedProbCatTM.acceptCount]
      congr 1; ext π
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hrun' π]
    rw [← hS1]
    change S1.card + S2.card = 2 ^ T
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_bool]
  obtain ⟨hYes, hNo⟩ := hprob τ
  rw [show P.timeBound x.length = T from rfl] at hYes hNo
  have hTeq : P'.timeBound x.length = T := rfl
  constructor
  · intro hnt
    have hlf : L x = false := by cases h : L x <;> simp_all
    change 2 ^ P'.timeBound x.length < 2 * P'.acceptCount x (P'.timeBound x.length) τ
    rw [hTeq]
    have := hNo hlf; omega
  · intro hnf
    have hlt : L x = true := by cases h : L x <;> simp_all
    change 2 * P'.acceptCount x (P'.timeBound x.length) τ < 2 ^ P'.timeBound x.length
    rw [hTeq]
    have := hYes hlt; omega

/-- **`ClockedInCNL ⊆ ClockedInCNL_Graph`:**
uniform all-paths bounded halting implies graph-theoretic `CanReachHalt`. -/
theorem clocked_cnl_subset_cnl_graph {L : Word → Bool} (hL : ClockedInCNL L) :
    ClockedInCNL_Graph L := by
  obtain ⟨P, hP⟩ := hL
  refine ⟨P, fun x => ?_⟩
  obtain ⟨hres, hhalts, hpos, hneg⟩ := hP x
  refine ⟨hres, ?_, hpos, hneg⟩
  intro τ u hu
  have hnd : NDHaltsAllPathsWithin (P.toBKLS16Machine x.length) x (P.cfgBound x.length) u := by
    have hreach_pres : ∀ {T a b}, NDHaltsAllPathsWithin (P.toBKLS16Machine x.length) x T a →
        Reach (P.toBKLS16Machine x.length) x a b →
        NDHaltsAllPathsWithin (P.toBKLS16Machine x.length) x T b := by
      intro T a b hna ⟨k, hr⟩
      have hstepPres : ∀ {k' a' b'}, ReachStep (P.toBKLS16Machine x.length) x k' a' b' →
          NDHaltsAllPathsWithin (P.toBKLS16Machine x.length) x T a' →
          NDHaltsAllPathsWithin (P.toBKLS16Machine x.length) x T b' := by
        intro k' a' b' hr'
        induction hr' with
        | refl => exact id
        | @step _ _ m w _ hmw ih =>
            intro ha'
            have hm := ih ha'
            cases T with
            | zero =>
                exfalso
                have hh : P.halted m.1.state = true := hm
                simp only [ClockedNDCatTM.toBKLS16Machine, ↓reduceDIte, hh, ↓reduceIte] at hmw
                cases hmw
            | succ T' =>
                rcases hm with hh | hall
                · exfalso
                  have hh' : P.halted m.1.state = true := hh
                  simp only [ClockedNDCatTM.toBKLS16Machine, ↓reduceDIte, hh', ↓reduceIte] at hmw
                  cases hmw
                · exact ndHaltsAllPathsWithin_mono _ x (Nat.le_succ _) (hall w hmw)
      exact hstepPres hr hna
    exact hreach_pres (hhalts τ) hu
  clear hu
  generalize P.cfgBound x.length = K at hnd
  induction K generalizing u with
  | zero => exact ⟨u.1, u.2, hnd, reach_refl _ _ _⟩
  | succ T ih =>
      rcases hnd with hh | hall
      · exact ⟨u.1, u.2, hh, reach_refl _ _ _⟩
      · by_cases hhu : P.halted u.1.state = true
        · exact ⟨u.1, u.2, hhu, reach_refl _ _ _⟩
        · have hhf : P.halted u.1.state = false := Bool.eq_false_iff.mpr hhu
          have hm : applyCatDeltaSplit P.delta0 x (rfl : x.length = x.length) u ∈
              (P.toBKLS16Machine x.length).step x u := by
            simp only [ClockedNDCatTM.toBKLS16Machine, ↓reduceDIte, hhf,
              Bool.false_eq_true, ↓reduceIte]
            split_ifs <;> simp
          obtain ⟨q, τ', hq, hr⟩ := ih _ (hall _ hm)
          exact ⟨q, τ', hq, reach_trans (reach_of_mem_step hm) hr⟩

/-- **Honest `KMPS '25` Compress-or-Compute Compiler Interface (`KMPS25CompressOrComputeEngine`):**
captures any clocked `Type 0` compiler transforming an arbitrary `ClockedProbCatTM` into a local
`ClockedCatTM` whose `O(log n)` clean space and `poly(n)` catalytic space compute strict majority
acceptance while restoring every catalytic tape bit-for-bit on halt. -/
structure KMPS25CompressOrComputeEngine where
  -- Clocked compiler mapping a probabilistic threshold catalytic machine to a deterministic one.
  compile : ClockedProbCatTM → ClockedCatTM
  -- Faithfulness: for any `P` restoring all catalytic tapes and separating `L` by strict
  -- majority/minority, `compile P` decides `L` with exact bit-for-bit catalytic tape restoration.
  compile_spec : ∀ (P : ClockedProbCatTM) (L : Word → Bool),
    (∀ x : Word,
      let T := P.timeBound x.length
      (∀ τ (π : Fin T → Bool),
        (P.evalProbPath x T (initCatCfg P.numStates x.length (P.sBound x.length)
          (P.cBound x.length) P.startState τ) π).catTape = τ) ∧
      ∀ τ,
        (L x = true → 2 ^ T < 2 * P.acceptCount x T τ) ∧
        (L x = false → 2 * P.acceptCount x T τ < 2 ^ T)) →
    ClockedCatDecides (compile P) L

/-- **Conditional Catalytic Equivalence under `KMPS25CompressOrComputeEngine`:**
given a genuine clocked `CompressOrComputeEngine`, all four catalytic logspace classes collapse
(`ClockedInCL = ClockedInCUL = ClockedInCNL = ClockedInCPrL`) and `ClockedInCNL` is closed
under complement, while `ClockedInL = ClockedInCL` remains explicitly open. -/
theorem clocked_kmps25_collapse_of_engine (E : KMPS25CompressOrComputeEngine) (L : Word → Bool) :
    (ClockedInCL L ↔ ClockedInCUL L) ∧
    (ClockedInCUL L ↔ ClockedInCNL L) ∧
    (ClockedInCNL L ↔ ClockedInCPrL L) ∧
    (ClockedInCL L ↔ ClockedInCPrL L) ∧
    (ClockedInCNL L ↔ ClockedInCNL (fun x => !L x)) := by
  have h12 : ∀ L', ClockedInCL L' → ClockedInCUL L' := fun _ => clocked_cl_subset_cul
  have h23 : ∀ L', ClockedInCUL L' → ClockedInCNL L' := fun _ => clocked_cul_subset_cnl
  have h34 : ∀ L', ClockedInCNL L' → ClockedInCPrL L' := fun _ => clocked_cnl_subset_cprl
  have h41 : ∀ L', ClockedInCPrL L' → ClockedInCL L' := fun L' ⟨P, hP⟩ => ⟨E.compile P, E.compile_spec P L' hP⟩
  exact ⟨⟨h12 L, fun h => h41 L (h34 L (h23 L h))⟩,
    ⟨h23 L, fun h => h12 L (h41 L (h34 L h))⟩,
    ⟨h34 L, fun h => h23 L (h12 L (h41 L h))⟩,
    ⟨fun h => h34 L (h23 L (h12 L h)), h41 L⟩,
    ⟨fun h => h23 _ (h12 _ (h41 _ (clocked_cprl_compl_closed (h34 L h)))),
     fun h => by
       have hnn := h23 _ (h12 _ (h41 _ (clocked_cprl_compl_closed (h34 _ h))))
       simpa [Bool.not_not] using hnn⟩⟩

end CatalyticHierarchyAndBKLS16

end PNP.ClockedStage2eRefutationsAndCatalyticCore

