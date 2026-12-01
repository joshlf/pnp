/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KabanetsImpagliazzoPitVerifier
import PNP.KabanetsImpagliazzoShamirNEXP
import PNP.AlgebraicNisanWigdersonHSG

/-!
# Kabanets–Impagliazzo `PIT` Derandomization Dichotomy and `IKW` Collapse

This module assembles the Kabanets–Impagliazzo (*STOC 2003* / *Comput. Complex.* 13:1–46, 2004)
and Impagliazzo–Kabanets–Wigderson (*CCC 2002*) lower-bound consequences of derandomizing
Polynomial Identity Testing (`PIT`):

1. **Permanent Self-Reducibility & `PIT` Certificate Verification (`Section 1`):**
   - Exposes Laplace row-0 self-reducibility of `IdealProofSystem.permanentFamily R` and
     sound-and-complete verification of candidate permanent circuits `(C_1, …, C_N)` via `WhiteBoxPIT`,
     `circuitPITLang`, or `ExplicitHSG.testCircuit` (`explicitHSG_verifies_permanent_circuit`).
   - Packages exact unsigned modular extraction (`valiant_circuit_mod2Pow_exact`) showing that any
     `PIT`-verified unit-constant permanent circuit family recovers `4^(3m) * #SAT(Φ)` exactly modulo
     `2^(N^2 + 2N + 1)` via `evalCircuitModNat`.

2. **`PIT ∈ P ∧ Perm ∈ VP` Uniform Collapses (`Section 2`):**
   - Combines `KabanetsImpagliazzoPitStepCore` and `KabanetsImpagliazzoPitVerifier` to prove that
     `InBM_P circuitPITLang` together with `InUnitConstVP (permanentFamily ℤ)` or
     `InBitBoundedVP (permanentFamily ℤ)` collapses `unSatWord` and `coSatWord` into
     `ClockedAlternationCore.InBM_NP`, collapsing `coNP ⊆ NP`, `Σ₂^p ⊆ NP`, `Π₂^p ⊆ NP`, and
     `UniformEPrMANearMaxBounds.InBM_Sigma2Exp ⊆ WilliamsBinaryInstantiation.InBM_NEXP`, while
     producing polynomially bounded Cook–Reckhow propositional proof systems.

3. **Impagliazzo–Kabanets–Wigderson Collapse Under `NEXP ⊆ P/poly` (`Section 3`):**
   - Uses `KabanetsImpagliazzoShamirNEXP.tvQBF_inBM_NEXP` (`tvQBF ∈ InBM_NEXP`) to prove that
     `InBM_NEXP ⊆ ConstructiveKarpLipton.InPPoly` implies `InPPoly tvQBF`, collapsing `tvQBF` into
     clocked `InBM_prMA` and collapsing `diagonalHardLang` into `InBM_Sigma2Exp ∩ InBM_ExpPrMA`
     (with near-maximum `2^n / (c * n)` circuit lower bounds at every `c ≥ 1, n ≥ 2`).
   - Derives the contradiction `unSatWord ∈ InBM_NP → InBM_NEXP ⊆ InPPoly → False` and hence
     `InBM_NEXP ⊆ InPPoly → NP ≠ coNP`.

4. **The Kabanets–Impagliazzo Dichotomy (`Section 4`):**
   - Proves `kabanets_impagliazzo_pit_in_p_dichotomy`: if `InBM_P circuitPITLang` (`PIT ∈ P`), then
     either `∃ L, InBM_NEXP L ∧ ¬ InPPoly L` (`NEXP ⊄ P/poly`) or
     `¬ InBitBoundedVP (permanentFamily ℤ)` (`Perm ∉ VP`, together with `¬ InUnitConstVP`), with
     explicit contrapositive and `VNP` separation corollaries.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.KabanetsImpagliazzoPITLowerBound

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ConstructiveKarpLipton
open PNP.ClockedAlternationCore
open PNP.WilliamsBinaryInstantiation
open PNP.IdealProofSystem
open PNP.SchwartzZippelPIT
open PNP.ValiantPermanentSelfReduce
open PNP.ValiantPermanentAssembly
open PNP.KabanetsImpagliazzoPitStepCore
open PNP.KabanetsImpagliazzoPitVerifier
open PNP.KabanetsImpagliazzoShamirNEXP
open PNP.UniformEPrMANearMaxSynth
open PNP.UniformEPrMANearMaxBounds
open PNP.NearMaxCircuitAndLinearBounds

private abbrev Word := List Bool

/-! ## Section 1: Permanent Self-Reducibility and `PIT` Certificate Verification -/

section PermSelfReduceAndPIT

/-- **Permanent Laplace Expansion & `VNP` Membership (`permanent_laplace_self_reducibility`):**
Packages the base identities `permanentFamily_zero` (`1`) and `permanentFamily_one` (`X_{0,0}`),
row-0 Laplace self-reducibility `permanentFamily_succ_laplace`, and Ryser's `permanent_in_vnp`
(`permanentFamily R ∈ InVNP R`) over any commutative ring `R`. -/
theorem permanent_laplace_self_reducibility (R : Type) [CommRing R] :
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (X : Fin (0 * 0) → S),
      (permanentFamily R).evalHom ι 0 X = 1) ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (X : Fin (1 * 1) → S),
      (permanentFamily R).evalHom ι 1 X = X ⟨0, by decide⟩) ∧
    (∀ {S : Type} [CommRing S] (ι : R →+* S) (n : Nat) (X : Fin ((n + 1) * (n + 1)) → S),
      (permanentFamily R).evalHom ι (n + 1) X =
        ((List.finRange (n + 1)).map fun j =>
          X (matEntryIdx (n + 1) 0 j) *
            (permanentFamily R).evalHom ι n (minorMatrix n j X)).sum) ∧
    InVNP R (permanentFamily R) :=
  ⟨fun ι X => permanentFamily_zero ι X,
   fun ι X => permanentFamily_one ι X,
   fun ι n X => permanentFamily_succ_laplace ι n X,
   permanent_in_vnp R⟩

/-- **White-Box `PIT` Verification of Permanent Circuits:**
A candidate family `C : (k : Nat) → AlgCircuit R (k * k)` passes the `N` base and Laplace
self-reducibility `WhiteBoxPIT` checks if and only if `C k` computes `permanentFamily R` at every
dimension `1 ≤ k ≤ N`. -/
theorem whiteBoxPIT_verifies_permanent_circuit {R : Type} [CommRing R] (W : WhiteBoxPIT R)
    (C : (k : Nat) → AlgCircuit R (k * k)) {N : Nat} (hN : 1 ≤ N) :
    checkPermCircuitsWithPIT W C N = true ↔
      ∀ k : Nat, 1 ≤ k → k ≤ N → (C k).ComputesAt (permanentFamily R) k :=
  checkPermCircuitsWithPIT_iff W C hN

private def castAlgCircuit {R : Type} {m n : Nat} (h : m = n) (C : AlgCircuit R m) : AlgCircuit R n :=
  h ▸ C

private theorem testCircuit_cast_isZeroPoly {R : Type} [CommRing R] [DecidableEq R]
    (G : ExplicitHSG R) (i : Nat) {m : Nat} (hm : G.numVars i = m) (D : AlgCircuit R m)
    (hs : D.size ≤ G.sizeBound i) (hd : D.formalDegree ≤ G.degBound i) :
    G.testCircuit i (castAlgCircuit hm.symm D) = true ↔ D.IsZeroPoly := by
  have hsz : (castAlgCircuit hm.symm D).size ≤ G.sizeBound i := by
    cases hm.symm; exact hs
  have hdg : (castAlgCircuit hm.symm D).formalDegree ≤ G.degBound i := by
    cases hm.symm; exact hd
  have hiff := G.testCircuit_iff_isZeroPoly i (castAlgCircuit hm.symm D) hsz hdg
  refine hiff.trans ?_
  cases hm.symm
  rfl

/-- **Black-Box `ExplicitHSG` Verification of Permanent Circuits (`explicitHSG_verifies_permanent_circuit`):**
Suppose `G` is a family of explicit hitting-set generators `G m` for `m * m`-variate circuits
(`(G m).numVars idx = m * m`) whose size and degree bounds cover `permBaseDiff (C 1)` (at `m = 1`)
and `permStepDiff k (C k) (C (k + 1))` (at `m = k + 1`) for all `1 ≤ k < N`. Then testing those `N`
identity-check circuits with `ExplicitHSG.testCircuit` is sound and complete for verifying that `C k`
computes `permanentFamily R` for every `1 ≤ k ≤ N`. -/
theorem explicitHSG_verifies_permanent_circuit {R : Type} [CommRing R] [DecidableEq R]
    (G : Nat → ExplicitHSG R) (idx : Nat → Nat)
    (hvars : ∀ m : Nat, (G m).numVars (idx m) = m * m)
    (C : (k : Nat) → AlgCircuit R (k * k)) {N : Nat} (hN : 1 ≤ N)
    (hsize1 : (permBaseDiff (C 1)).size ≤ (G 1).sizeBound (idx 1))
    (hdeg1 : (permBaseDiff (C 1)).formalDegree ≤ (G 1).degBound (idx 1))
    (hsizeStep : ∀ k : Nat, 1 ≤ k → k < N →
      (permStepDiff k (C k) (C (k + 1))).size ≤ (G (k + 1)).sizeBound (idx (k + 1)))
    (hdegStep : ∀ k : Nat, 1 ≤ k → k < N →
      (permStepDiff k (C k) (C (k + 1))).formalDegree ≤ (G (k + 1)).degBound (idx (k + 1))) :
    ((G 1).testCircuit (idx 1) (castAlgCircuit (hvars 1).symm (permBaseDiff (C 1))) = true ∧
      ∀ k : Nat, 1 ≤ k → k < N →
        (G (k + 1)).testCircuit (idx (k + 1))
          (castAlgCircuit (hvars (k + 1)).symm
            (permStepDiff k (C k) (C (k + 1)))) = true) ↔
    (∀ k : Nat, 1 ≤ k → k ≤ N → (C k).ComputesAt (permanentFamily R) k) := by
  rw [← pit_verifies_permanent_circuit C hN]
  constructor
  · rintro ⟨hb, hs⟩
    exact ⟨(testCircuit_cast_isZeroPoly (G 1) (idx 1) (hvars 1) (permBaseDiff (C 1))
        hsize1 hdeg1).mp hb,
      fun k hk1 hkN => (testCircuit_cast_isZeroPoly (G (k + 1)) (idx (k + 1)) (hvars (k + 1))
        (permStepDiff k (C k) (C (k + 1))) (hsizeStep k hk1 hkN) (hdegStep k hk1 hkN)).mp
        (hs k hk1 hkN)⟩
  · rintro ⟨hb, hs⟩
    exact ⟨(testCircuit_cast_isZeroPoly (G 1) (idx 1) (hvars 1) (permBaseDiff (C 1))
        hsize1 hdeg1).mpr hb,
      fun k hk1 hkN => (testCircuit_cast_isZeroPoly (G (k + 1)) (idx (k + 1)) (hvars (k + 1))
        (permStepDiff k (C k) (C (k + 1))) (hsizeStep k hk1 hkN) (hdegStep k hk1 hkN)).mpr
        (hs k hk1 hkN)⟩

/-- **Black-Box `ExplicitHSG` Verification + Exact `#SAT` Extraction (`explicitHSG_verifies_valiant_mod2Pow`):**
Whenever an `ExplicitHSG ℤ` generator family `G` verifies the `N = valiantDim n Φ.length`
self-reducibility checks for candidate integer permanent circuits `C`, unsigned modular evaluation
modulo `2 ^ (N^2 + 2N + 1)` recovers `4 ^ (3 * Φ.length) * satCount3 Φ` exactly. -/
theorem explicitHSG_verifies_valiant_mod2Pow
    (G : Nat → ExplicitHSG ℤ) (idx : Nat → Nat)
    (hvars : ∀ m : Nat, (G m).numVars (idx m) = m * m)
    {n : Nat} (Φ : ThreeCNF n)
    (C : (k : Nat) → AlgCircuit ℤ (k * k))
    (hsize1 : (permBaseDiff (C 1)).size ≤ (G 1).sizeBound (idx 1))
    (hdeg1 : (permBaseDiff (C 1)).formalDegree ≤ (G 1).degBound (idx 1))
    (hsizeStep : ∀ k : Nat, 1 ≤ k → k < valiantDim n Φ.length →
      (permStepDiff k (C k) (C (k + 1))).size ≤ (G (k + 1)).sizeBound (idx (k + 1)))
    (hdegStep : ∀ k : Nat, 1 ≤ k → k < valiantDim n Φ.length →
      (permStepDiff k (C k) (C (k + 1))).formalDegree ≤ (G (k + 1)).degBound (idx (k + 1)))
    (hcheck : (G 1).testCircuit (idx 1)
        (castAlgCircuit (hvars 1).symm (permBaseDiff (C 1))) = true ∧
      ∀ k : Nat, 1 ≤ k → k < valiantDim n Φ.length →
        (G (k + 1)).testCircuit (idx (k + 1))
          (castAlgCircuit (hvars (k + 1)).symm
            (permStepDiff k (C k) (C (k + 1)))) = true) :
    let N := valiantDim n Φ.length
    let M : Nat := 2 ^ (N * N + 2 * N + 1)
    let varMod : Fin (N * N) → Nat := fun idx =>
      ((flatMat (valiantMatrix Φ) idx % (M : ℤ) + (M : ℤ)) % (M : ℤ)).toNat
    evalCircuitModNat M (C N) varMod = 4 ^ (3 * Φ.length) * satCount3 Φ := by
  intro N M varMod
  have hN1 : 1 ≤ N := one_le_valiantDim n Φ.length
  have hall := (explicitHSG_verifies_permanent_circuit G idx hvars C hN1
    hsize1 hdeg1 hsizeStep hdegStep).mp hcheck
  have hzero := (pit_verifies_permanent_circuit C hN1).mpr hall
  let W : WhiteBoxPIT ℤ :=
    { decideZero := decideAlgCircuitIntZero
      sound_complete := decideAlgCircuitIntZero_eq_true_iff }
  exact valiant_circuit_mod2Pow_exact W Φ C
    ⟨(W.sound_complete _).mpr hzero.1, fun k hk1 hkN => (W.sound_complete _).mpr (hzero.2 k hk1 hkN)⟩

/-- **Verified Permanent Circuit + `ThreeCNF` Modular `#SAT` Extraction (`perm_in_vp_pit_extracts_satCount3`):**
Given any `WhiteBoxPIT ℤ` and any `InUnitConstVP (permanentFamily ℤ)` witness `C`, the base and
inductive `PIT` checks accept all dimensions `1 ≤ k < N` (`N = valiantDim n Φ.length`) and exact
unsigned modular evaluation recovers `4 ^ (3 * Φ.length) * satCount3 Φ` on every `ThreeCNF n`. -/
theorem perm_in_vp_pit_extracts_satCount3 (pit : WhiteBoxPIT ℤ)
    (hperm : InUnitConstVP (permanentFamily ℤ)) {n : Nat} (Φ : ThreeCNF n) :
    ∃ C : (k : Nat) → AlgCircuit ℤ (k * k),
      (∀ k, HasUnitConstGates (C k)) ∧
      (pit.decideZero (permBaseDiff (C 1)) = true ∧
        ∀ k : Nat, 1 ≤ k → k < valiantDim n Φ.length →
          pit.decideZero (permStepDiff k (C k) (C (k + 1))) = true) ∧
      (let N := valiantDim n Φ.length
       let M : Nat := 2 ^ (N * N + 2 * N + 1)
       let varMod : Fin (N * N) → Nat := fun idx =>
         ((flatMat (valiantMatrix Φ) idx % (M : ℤ) + (M : ℤ)) % (M : ℤ)).toNat
       evalCircuitModNat M (C N) varMod = 4 ^ (3 * Φ.length) * satCount3 Φ) := by
  obtain ⟨_, C, _, _, _, _, hu, _, _, hcomp⟩ := hperm
  let Ck : (k : Nat) → AlgCircuit ℤ (k * k) := fun k => C k
  have hcomp_k : ∀ k : Nat, (Ck k).ComputesAt (permanentFamily ℤ) k := hcomp
  have hN1 : 1 ≤ valiantDim n Φ.length := one_le_valiantDim n Φ.length
  have hzero := (pit_verifies_permanent_circuit Ck hN1).mpr fun k _ _ => hcomp_k k
  have hpit : pit.decideZero (permBaseDiff (Ck 1)) = true ∧
      ∀ k : Nat, 1 ≤ k → k < valiantDim n Φ.length →
        pit.decideZero (permStepDiff k (Ck k) (Ck (k + 1))) = true :=
    ⟨(pit.sound_complete _).mpr hzero.1, fun k hk1 hkN => (pit.sound_complete _).mpr (hzero.2 k hk1 hkN)⟩
  exact ⟨Ck, hu, hpit, valiant_circuit_mod2Pow_exact pit Φ Ck hpit⟩

end PermSelfReduceAndPIT

/-! ## Section 2: `PIT ∈ P ∧ Perm ∈ VP` Uniform Collapses -/

section PITPermCollapses

/-- **Uniform Collapse Bundle Under `PIT ∈ P ∧ Perm ∈ BitBoundedVP`:**
Whenever `circuitPITLang ∈ InBM_P` and `permanentFamily ℤ ∈ InBitBoundedVP`:
1. `unSatWord ∈ InBM_NP` and `coSatWord ∈ InBM_NP`;
2. `coNP ⊆ NP` (`∀ L, InBM_NP L → InBM_NP (fun x => !L x)`);
3. `InBM_Sigma2 ⊆ InBM_NP` and `InBM_Pi2 ⊆ InBM_NP`;
4. `InBM_Sigma2Exp ⊆ InBM_NEXP`;
5. There exists a polynomially bounded `CookReckhowSystem` for propositional tautologies. -/
theorem pit_and_bitBoundedPerm_collapses_all
    (hpit : InBM_P circuitPITLang)
    (hperm : InBitBoundedVP (permanentFamily ℤ)) :
    InBM_NP unSatWord ∧
    InBM_NP coSatWord ∧
    (∀ L : Word → Bool, InBM_NP L → InBM_NP (fun x => !L x)) ∧
    (∀ L : Word → Bool, InBM_Sigma2 L → InBM_NP L) ∧
    (∀ L : Word → Bool, InBM_Pi2 L → InBM_NP L) ∧
    (∀ L : Word → Bool, InBM_Sigma2Exp L → InBM_NEXP L) ∧
    (∃ S : CookReckhowSystem, PolyBoundedFor S) := by
  have hu : InBM_NP unSatWord := pit_and_perm_in_bitBoundedVP_implies_unSatWord_inBM_NP hpit hperm
  have hco : InBM_NP coSatWord := pit_and_perm_in_bitBoundedVP_implies_coSatWord_inBM_NP hpit hperm
  have hu_np : SATCertificate.InNP unSatWord := by
    rw [clocked_inBM_NP_iff_universal, UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP] at hu
    exact hu
  refine ⟨hu, hco,
    unSatWord_inBM_NP_collapses_coNP_to_NP hu,
    fun _ hL => inBM_sigma2_subset_inBM_np hu hL,
    fun _ hL => inBM_pi2_subset_inBM_np hu hL,
    fun _ hL => inBM_sigma2Exp_subset_inBM_nexp hu hL,
    inNP_unSatWord_iff_polyBounded_proofSystem.mp hu_np⟩

/-- **Uniform Collapse Bundle Under `PIT ∈ P ∧ Perm ∈ UnitConstVP`:**
Every consequence of `pit_and_bitBoundedPerm_collapses_all` specialized to standard `{-1, 0, 1}`
unit-constant `VP`. -/
theorem pit_and_unitConstPerm_collapses_all
    (hpit : InBM_P circuitPITLang)
    (hperm : InUnitConstVP (permanentFamily ℤ)) :
    InBM_NP unSatWord ∧
    InBM_NP coSatWord ∧
    (∀ L : Word → Bool, InBM_NP L → InBM_NP (fun x => !L x)) ∧
    (∀ L : Word → Bool, InBM_Sigma2 L → InBM_NP L) ∧
    (∀ L : Word → Bool, InBM_Pi2 L → InBM_NP L) ∧
    (∀ L : Word → Bool, InBM_Sigma2Exp L → InBM_NEXP L) ∧
    (∃ S : CookReckhowSystem, PolyBoundedFor S) :=
  pit_and_bitBoundedPerm_collapses_all hpit
    ((inBitBoundedVP_iff_inUnitConstVP (permanentFamily ℤ)).mpr hperm)

end PITPermCollapses

/-! ## Section 3: Impagliazzo–Kabanets–Wigderson (`NEXP ⊆ P/poly`) Collapse -/

section IKWCollapse

/-- Uniform hypothesis `NEXP ⊆ P/poly` on clocked `BinaryMachine` languages (`InBM_NEXP ⊆ InPPoly`). -/
def NEXPSubsetPPoly : Prop :=
  ∀ L : Word → Bool, InBM_NEXP L → InPPoly L

/-- Under `NEXP ⊆ P/poly`, `SanthanamMA1LowerBound.tvQBF` admits polynomial-size Boolean circuits
(via `KabanetsImpagliazzoShamirNEXP.tvQBF_inBM_NEXP`). -/
theorem nexp_subset_ppoly_implies_tvQBF_inPPoly (h : NEXPSubsetPPoly) :
    InPPoly SanthanamMA1LowerBound.tvQBF :=
  h SanthanamMA1LowerBound.tvQBF tvQBF_inBM_NEXP

/-- **Impagliazzo–Kabanets–Wigderson (`IKW 2002`) Collapse for `tvQBF`:**
Under `NEXP ⊆ P/poly`, `tvQBF` belongs to uniform clocked promise-`MA` (`InBM_prMA`), while the
diagonal language `diagonalHardLang` collapses into `InBM_Sigma2Exp ∩ InBM_ExpPrMA` and still
defeats `2^n / (c * n)`-bit circuits at every `c ≥ 1, n ≥ 2`. -/
theorem ikw_nexp_subset_ppoly_collapse (h : NEXPSubsetPPoly) :
    InPPoly SanthanamMA1LowerBound.tvQBF ∧
    InBM_prMA SanthanamMA1LowerBound.tvQBF (fun q => !SanthanamMA1LowerBound.tvQBF q) ∧
    InBM_Sigma2Exp diagonalHardLang ∧
    InBM_ExpPrMA diagonalHardLang ∧
    ∀ c n : Nat, 1 ≤ c → 2 ≤ n → NearMaxHardAt diagonalHardLang c n := by
  have htv : InPPoly SanthanamMA1LowerBound.tvQBF := nexp_subset_ppoly_implies_tvQBF_inPPoly h
  have hpr : InBM_prMA SanthanamMA1LowerBound.tvQBF (fun q => !SanthanamMA1LowerBound.tvQBF q) :=
    tvQBF_in_prMA_of_inPPoly_unconditional htv
  have ⟨hexp, hnear⟩ := easy_pspace_e_prma_near_max_lower_bound_unconditional htv
  exact ⟨htv, hpr, diagonalHardLang_inBM_sigma2Exp_of_inPPoly htv, hexp, hnear⟩

/-- **Core Collapse Obstruction (`unSatWord ∈ InBM_NP` + `NEXP ⊆ P/poly` is Unsatisfiable):**
If `unSatWord ∈ InBM_NP` (equivalently `coNP = NP`), then `NEXP ⊆ P/poly` is false: `IKW` puts
`diagonalHardLang` in `InBM_Sigma2Exp`, `Σ₂^E ⊆ NEXP` puts it in `InBM_NEXP`, and `NEXP ⊆ P/poly`
puts it in `InPPoly`, contradicting `diagonalHardLang_not_inPPoly`. -/
theorem unsat_inBM_NP_and_nexp_subset_ppoly_false
    (hunsat : InBM_NP unSatWord) (h : NEXPSubsetPPoly) : False := by
  have hsig2 : InBM_Sigma2Exp diagonalHardLang :=
    diagonalHardLang_inBM_sigma2Exp_of_inPPoly (nexp_subset_ppoly_implies_tvQBF_inPPoly h)
  have hnexp : InBM_NEXP diagonalHardLang :=
    inBM_sigma2Exp_subset_inBM_nexp hunsat hsig2
  exact diagonalHardLang_not_inPPoly (h diagonalHardLang hnexp)

/-- **`NEXP ⊆ P/poly ⇒ NP ≠ coNP` (`unSatWord ∉ InBM_NP` and `coSatWord ∉ InBM_NP`):**
Directly contraposes `unsat_inBM_NP_and_nexp_subset_ppoly_false`. -/
theorem nexp_subset_ppoly_implies_coNP_ne_NP (h : NEXPSubsetPPoly) :
    ¬ InBM_NP unSatWord ∧ ¬ InBM_NP coSatWord := by
  have hnot_u : ¬ InBM_NP unSatWord := fun hu => unsat_inBM_NP_and_nexp_subset_ppoly_false hu h
  refine ⟨hnot_u, fun hco => hnot_u ?_⟩
  rw [clocked_inBM_NP_iff_universal, UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP] at hco ⊢
  exact inNP_unSatWord_iff_inNP_coSatWord.mpr hco

end IKWCollapse

/-! ## Section 4: The Main Kabanets–Impagliazzo Dichotomy Theorems -/

section KabanetsImpagliazzoDichotomy

/-- **Three-Way Contradiction (`BitBoundedVP`):**
`circuitPITLang ∈ InBM_P`, `InBM_NEXP ⊆ InPPoly`, and `permanentFamily ℤ ∈ InBitBoundedVP` are
mutually inconsistent. -/
theorem kabanets_impagliazzo_contradiction_bitBoundedVP
    (hpit : InBM_P circuitPITLang)
    (hnexp : NEXPSubsetPPoly)
    (hperm : InBitBoundedVP (permanentFamily ℤ)) : False :=
  unsat_inBM_NP_and_nexp_subset_ppoly_false
    (pit_and_perm_in_bitBoundedVP_implies_unSatWord_inBM_NP hpit hperm) hnexp

/-- **Three-Way Contradiction (`UnitConstVP`):**
`circuitPITLang ∈ InBM_P`, `InBM_NEXP ⊆ InPPoly`, and `permanentFamily ℤ ∈ InUnitConstVP` are
mutually inconsistent. -/
theorem kabanets_impagliazzo_contradiction_unitConstVP
    (hpit : InBM_P circuitPITLang)
    (hnexp : NEXPSubsetPPoly)
    (hperm : InUnitConstVP (permanentFamily ℤ)) : False :=
  unsat_inBM_NP_and_nexp_subset_ppoly_false
    (pit_and_perm_in_unitConstVP_implies_unSatWord_inBM_NP hpit hperm) hnexp

/-- **Kabanets–Impagliazzo Dichotomy (`kabanets_impagliazzo_pit_in_p_dichotomy`):**
If polynomial identity testing for integer algebraic circuits lies in polynomial time
(`InBM_P circuitPITLang`), then **either**:
- `NEXP ⊄ P/poly` (`∃ L, InBM_NEXP L ∧ ¬ InPPoly L`), **or**
- `Perm ∉ VP` (`¬ InBitBoundedVP (permanentFamily ℤ)` and `¬ InUnitConstVP (permanentFamily ℤ)`).

Explicit witness variant: whenever `NEXP ⊆ P/poly` holds, `permanentFamily ℤ` unconditionally
escapes both `InBitBoundedVP` and `InUnitConstVP` while lying in `InVNP ℤ`. -/
theorem kabanets_impagliazzo_pit_in_p_dichotomy
    (hpit : InBM_P circuitPITLang) :
    ((∃ L : Word → Bool, InBM_NEXP L ∧ ¬ InPPoly L) ∨
      ¬ InBitBoundedVP (permanentFamily ℤ)) ∧
    ((∃ L : Word → Bool, InBM_NEXP L ∧ ¬ InPPoly L) ∨
      ¬ InUnitConstVP (permanentFamily ℤ)) := by
  by_cases hperm_b : InBitBoundedVP (permanentFamily ℤ)
  · have hnot_nexp : ¬ NEXPSubsetPPoly := fun hn =>
      kabanets_impagliazzo_contradiction_bitBoundedVP hpit hn hperm_b
    have hex_sep : ∃ L : Word → Bool, InBM_NEXP L ∧ ¬ InPPoly L := by
      unfold NEXPSubsetPPoly at hnot_nexp
      push Not at hnot_nexp
      exact hnot_nexp
    exact ⟨Or.inl hex_sep, Or.inl hex_sep⟩
  · have hnot_u : ¬ InUnitConstVP (permanentFamily ℤ) := fun hu =>
      hperm_b ((inBitBoundedVP_iff_inUnitConstVP (permanentFamily ℤ)).mpr hu)
    exact ⟨Or.inr hperm_b, Or.inr hnot_u⟩

/-- **Explicit Disjunction Without Classical Choice Inside `InPPoly` Witnesses (`kabanets_impagliazzo_pit_or`):**
`InBM_P circuitPITLang → ¬ NEXPSubsetPPoly ∨ ¬ InBitBoundedVP (permanentFamily ℤ)`. -/
theorem kabanets_impagliazzo_pit_or
    (hpit : InBM_P circuitPITLang) :
    ¬ NEXPSubsetPPoly ∨ ¬ InBitBoundedVP (permanentFamily ℤ) := by
  by_cases hperm : InBitBoundedVP (permanentFamily ℤ)
  · exact Or.inl fun hn => kabanets_impagliazzo_contradiction_bitBoundedVP hpit hn hperm
  · exact Or.inr hperm

/-- **Upper-Bound Hypothesis Form (`permanent_in_vp_and_nexp_in_ppoly_implies_pit_not_in_p`):**
If `Perm ∈ InBitBoundedVP` (or `InUnitConstVP`) and `NEXP ⊆ P/poly`, then `circuitPITLang ∉ InBM_P`. -/
theorem permanent_in_vp_and_nexp_in_ppoly_implies_pit_not_in_p
    (hperm : InBitBoundedVP (permanentFamily ℤ))
    (hnexp : NEXPSubsetPPoly) :
    ¬ InBM_P circuitPITLang :=
  fun hpit => kabanets_impagliazzo_contradiction_bitBoundedVP hpit hnexp hperm

/-- **Conditional Valiant Permanent Separation (`pit_and_nexp_in_ppoly_separates_permanent_from_vp`):**
If `circuitPITLang ∈ InBM_P` and `NEXP ⊆ P/poly`, then `permanentFamily ℤ` witnesses a separation
`InVNP ℤ (permanentFamily ℤ)` while escaping both `InBitBoundedVP` and `InUnitConstVP`. -/
theorem pit_and_nexp_in_ppoly_separates_permanent_from_vp
    (hpit : InBM_P circuitPITLang) (hnexp : NEXPSubsetPPoly) :
    InVNP ℤ (permanentFamily ℤ) ∧
    ¬ InBitBoundedVP (permanentFamily ℤ) ∧
    ¬ InUnitConstVP (permanentFamily ℤ) :=
  ⟨permanent_in_vnp ℤ,
    fun hb => kabanets_impagliazzo_contradiction_bitBoundedVP hpit hnexp hb,
    fun hu => kabanets_impagliazzo_contradiction_unitConstVP hpit hnexp hu⟩

end KabanetsImpagliazzoDichotomy

end PNP.KabanetsImpagliazzoPITLowerBound
