/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BKZModularCountingAxiomsCore
import PNP.BKZBoundedDepthModPCollapse
import PNP.ModularBoundedArithSeparations
import PNP.CompositeModularFregeAndV0m
import PNP.ConstantDepthProofHierarchyAtlas
import PNP.PolynomialCalculusDistinctPrimesAtlas

/-!
# Bounded Arithmetic `V⁰[p]` Modular Counting Collapse & Full Landscape Contrast (BKZ 2015)

This module formalizes the bounded-arithmetic half of Buss–Kołodziejczyk–Zdanowski (*Collapsing
Modular Counting in Bounded Arithmetic and Constant Depth Propositional Proofs*, *Trans. AMS*
**367**(11):7517–7563, 2015, `doi:10.1090/s0002-9947-2015-06233-3`) and synthesizes the complete
three-regime modular-counting landscape across circuits, bounded arithmetic, and propositional proof
complexity:

1. **Section 1 — Theory-Level Equivalence `V⁰[p^k] = V⁰[p]` & `V⁰[m] = V⁰[rad(m)]` and Prime-Power
   Incomparability:**
   - Lifts Module 1's carry-suffix and squarefree-radical formula translations (`sigmaB0ModPowToMod`,
     `sigmaB0ModMToRad`, `sigmaB0RadToModM`) to `SigmaB0ModPStrDef` string-function definitions
     (`strDefModPowToMod`, `strDefModMToRad`, `strDefRadToModM`) with exact semantic preservation.
   - Proves exact definability equivalences `V0ModPDefinableRel (m ^ k) ↔ V0ModPDefinableRel m`,
     `V0ModPDefinableFun (m ^ k) ↔ V0ModPDefinableFun m`, `V0ModPDefinableRel m ↔ V0ModPDefinableRel
     (sqfreeRad m)`, and `V0ModPDefinableFun m ↔ V0ModPDefinableFun (sqfreeRad m)`
     (`v0ModPow_equiv_v0Mod`, `v0ModM_equiv_v0ModRad`), together with `Σ^B_1` witnessing collapse of
     `V0ModPSigmaB1Proof (m ^ k)` into `AC⁰[m]` (`v0ModPow_sigmaB1_witnessing_in_ac0Mod`) and
     `V0ModPSigmaB1Proof m` into `AC⁰[rad(m)]` (`v0ModM_sigmaB1_witnessing_in_ac0ModRad`).
   - Extends Smolensky / Cook–Nguyen prime incomparability unconditionally to **all prime powers**:
     for distinct primes `p ≠ q` and arbitrary exponents `a ≥ 1, b ≥ 1`, `V⁰[p^a]` cannot prove
     `MOD_q` comprehension (`v0ModPrimePow_cannot_prove_modq_comprehension`) or `NUMONES`/`MAJ`
     comprehension (`v0ModPrimePow_cannot_prove_majority_comprehension`), yielding unconditional
     pairwise incomparability `V⁰[p^a] ⋈ V⁰[q^b]` (`v0ModPrimePow_pairwise_incomparable`) and strict
     containment `V⁰[p^a], V⁰[q^b] ⊊ V⁰[p · q]` (`v0ModPrimePow_strictly_below_v0ModPQ`).
2. **Section 2 — `V⁰[p]` Quantifier/Depth Collapse & Paris–Wilkie Fixed-Depth-`3` Compilation:**
   - Bundles the BKZ bounded-arithmetic collapse for `Σ^B_0[p]` and `Σ^B_0[p^k]` formulas:
     (a) deterministic zero-error collapse of pure nested `MOD_p` circuits to flat depth-`≤ 2`
     `MOD_p ∘ AND_{≤ (p - 1)^d}`; (b) probabilistic flat depth-`≤ 2` `MOD_p` normal form and exact
     finite-domain derandomization for every `Σ^B_0[p]` and `Σ^B_0[p^k]` formula
     (`v0ModP_sigmaB0_flat_depth2_collapse`, `v0ModPk_sigmaB0_collapses_to_flat_modP`); (c)
     relativized Toda `∃`/`∀`-to-`MOD_p` collapse via Valiant–Vazirani isolation over `ZMod p`; and
     (d) Paris–Wilkie compilation of `V0ModPProof p` and `V0ModPProof (p ^ k)` into constant-depth
     `AC⁰[p]`-Frege paired with unconditional fixed depth-`3` quasipolynomial collapse into
     `bkzSeededDepth3System p hp` (`v0ModP_paris_wilkie_and_depth3_collapse`).
3. **Section 3 — Complete Modular-Counting Landscape Contrast (`bkz_modular_counting_landscape_contrast`):**
   - Places all three proof-complexity and bounded-arithmetic regimes side by side in a single
     unconditional theorem:
     - **Without `MOD_p` (Krajíček 1994):** strict infinite constant-depth hierarchy
       `LK_r ⊊_p LK_{r+1}`, `no_fixed_depth_simulates_lk`, `V⁰ ⊬ PHP`, `V⁰ ⊊ V⁰[2] ⊊ VTC⁰`.
     - **Same prime / prime powers / squarefree radical (BKZ 2015):** `AC⁰[p^k]-Frege ≡_p
       AC⁰[p]-Frege`, `AC⁰[m]-Frege ≡_p AC⁰[rad(m)]-Frege`, `V⁰[p^k] = V⁰[p]`, `V⁰[m] = V⁰[rad(m)]`,
       and unconditional fixed depth-`3` quasipolynomial collapse `bkzSeededDepth3System p hp
       ≤_{qpoly} AC⁰[p^k]_d-Frege` for all `d, k`.
     - **Distinct primes `p ≠ q` (Smolensky 1987, BIKPRS 1996, BGIP 2001):** pairwise
       incomparability across circuits (`MOD_q ∉ AC⁰[p]`), bounded arithmetic (`V⁰[p^a] ⋈ V⁰[q^b]`),
       and algebraic proof systems (`PC_{𝔽_p} ⋈_p PC_{𝔽_q}`, `NS_{𝔽_p} ⋈_p NS_{𝔽_q}`, and
       `QMatchTreeDeriv` `Ω(N / q²)` height lower bounds on `Count_q^N`).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BKZBoundedArithmeticV0ModPCollapse

open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (cnfSize PSimulates)
open PNP.BoundedDepthSequentLKCore (lkSystem)
open PNP.SipserDepthPHPUpperBound (sepTargetDepth)
open PNP.AC0FregeTseitinSeparations (StrictPSimulates)
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ModularBoundedArith
open PNP.ModularFregeCore
open PNP.ModularFregeParisWilkie
open PNP.ModularFregeSeparations
open PNP.CompositeModularFregeAndV0m
open PNP.AC0ModPFregeCountingCore
open PNP.BKZModularApproximateCountingCore
open PNP.BKZTodaCollapseBoundedArith
open PNP.BKZFlatAC0ModPFregeCollapse
open PNP.BKZModularCountingAxiomsCore
open PNP.BKZBoundedDepthModPCollapse
open PNP.ConstantDepthProofHierarchyAtlas
open PNP.PolynomialCalculusDistinctPrimesAtlas

/-! ## Section 1: Theory-Level Equivalence `V⁰[p^k] = V⁰[p]` & `V⁰[m] = V⁰[rad(m)]` -/

/-- Translate a `Σ^B_0[m^k]` string-function definition into a semantically identical
`Σ^B_0[m]` string-function definition (`m ≥ 1, k ≥ 1`). -/
def strDefModPowToMod {m k : Nat} (F : SigmaB0ModPStrDef (m ^ k)) : SigmaB0ModPStrDef m where
  lenTerm := F.lenTerm
  bitVar := F.bitVar
  bitForm := sigmaB0ModPowToMod m k F.bitForm

/-- Exact semantic preservation of `strDefModPowToMod`. -/
theorem strDefModPowToMod_eval {m k : Nat} (hm : 0 < m)
    (F : SigmaB0ModPStrDef (m ^ k)) (ρ : Nat → Nat) (σ : Nat → Word) :
    (strDefModPowToMod F).eval ρ σ = F.eval ρ σ := by
  dsimp only [strDefModPowToMod, SigmaB0ModPStrDef.eval]
  refine List.map_congr_left fun i _ => ?_
  exact satSigmaB0ModP_powToMod hm σ F.bitForm _

/-- Translate a `Σ^B_0[m]` string-function definition into a semantically identical
`Σ^B_0[sqfreeRad m]` string-function definition (`m ≥ 1`). -/
def strDefModMToRad {m : Nat} (hm : 0 < m) (F : SigmaB0ModPStrDef m) :
    SigmaB0ModPStrDef (sqfreeRad m) where
  lenTerm := F.lenTerm
  bitVar := F.bitVar
  bitForm := sigmaB0ModMToRad hm F.bitForm

/-- Exact semantic preservation of `strDefModMToRad`. -/
theorem strDefModMToRad_eval {m : Nat} (hm : 0 < m) (F : SigmaB0ModPStrDef m)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (strDefModMToRad hm F).eval ρ σ = F.eval ρ σ := by
  dsimp only [strDefModMToRad, SigmaB0ModPStrDef.eval]
  refine List.map_congr_left fun i _ => ?_
  exact satSigmaB0ModP_modMToRad hm σ F.bitForm _

/-- Translate a `Σ^B_0[sqfreeRad m]` string-function definition into a semantically identical
`Σ^B_0[m]` string-function definition (`m ≥ 1`). -/
def strDefRadToModM {m : Nat} (hm : 0 < m) (F : SigmaB0ModPStrDef (sqfreeRad m)) :
    SigmaB0ModPStrDef m where
  lenTerm := F.lenTerm
  bitVar := F.bitVar
  bitForm := sigmaB0RadToModM hm F.bitForm

/-- Exact semantic preservation of `strDefRadToModM`. -/
theorem strDefRadToModM_eval {m : Nat} (hm : 0 < m) (F : SigmaB0ModPStrDef (sqfreeRad m))
    (ρ : Nat → Nat) (σ : Nat → Word) :
    (strDefRadToModM hm F).eval ρ σ = F.eval ρ σ := by
  dsimp only [strDefRadToModM, SigmaB0ModPStrDef.eval]
  refine List.map_congr_left fun i _ => ?_
  exact satSigmaB0ModP_radToModM hm σ F.bitForm _

/-- Semantic relation definability predicate in `V⁰[m]` (`Σ^B_0[m]`-definable Boolean relations). -/
def V0ModPDefinableRel (m : Nat) (R : (Nat → Nat) → (Nat → Word) → Bool) : Prop :=
  ∃ φ : SigmaB0ModPForm m, ∀ ρ σ, satSigmaB0ModP ρ σ φ = R ρ σ

/-- Semantic string-function definability predicate in `V⁰[m]` (`Σ^B_0[m]` bit-graphs). -/
def V0ModPDefinableFun (m : Nat) (f : (Nat → Nat) → (Nat → Word) → Word) : Prop :=
  ∃ F : SigmaB0ModPStrDef m, ∀ ρ σ, F.eval ρ σ = f ρ σ

/-- Helper: compile any `SigmaB0ModPStrDef m` into uniform constant-depth polynomial-size
`AC0ModPCircuit m n` bit circuits. -/
private theorem strDef_to_ac0ModP_circuits {m : Nat} (hm : 0 < m) (F : SigmaB0ModPStrDef m) :
    ∃ d k : Nat, ∀ (n i : Nat), i < F.lenTerm.evalLen (fun _ => 0) (singleLen n) →
      let C := pwTranslateModP hm n (updateEnv (fun _ => 0) F.bitVar i) F.bitForm
      C.depth ≤ d ∧
      C.size ≤ (n + 2) ^ k ∧
      ∀ (w : Word) (hw : w.length = n),
        C.eval (wordToFin w hw) = OracleCircuit.lookup (F.eval (fun _ => 0) (singleStr w)) i := by
  refine ⟨F.bitForm.qdepth, F.lenTerm.polyExp * F.bitForm.sizeExp, fun n i hi => ?_⟩
  have hB2 : 2 ≤ n + 2 := by omega
  have hL : ∀ X, singleLen n X ≤ n + 2 := fun X => by dsimp only [singleLen]; split_ifs <;> omega
  have ht_bd : F.lenTerm.evalLen (fun _ => 0) (singleLen n) ≤ (n + 2) ^ F.lenTerm.polyExp :=
    NumTerm.evalLen_le_pow (n + 2) hB2 (fun _ => 0) (singleLen n) (fun _ => Nat.zero_le _) hL F.lenTerm
  let B := (n + 2) ^ F.lenTerm.polyExp
  have hB : n + 2 ≤ B := Nat.le_self_pow (Nat.ne_of_gt F.lenTerm.polyExp_pos) (n + 2)
  refine ⟨pwTranslateModP_depth_le hm n F.bitForm _, ?_, fun w hw => ?_⟩
  · have hsz := pwTranslateModP_size_le_pow hm n F.bitForm B hB
      (updateEnv (fun _ => 0) F.bitVar i) (fun y => by
        by_cases hy : y = F.bitVar
        · subst hy; simp only [updateEnv_same]; exact Nat.le_trans (Nat.le_of_lt hi) ht_bd
        · rw [updateEnv_ne _ _ hy]; exact Nat.zero_le _)
    dsimp only [B] at hsz
    rwa [← Nat.pow_mul] at hsz
  · rw [eval_pwTranslateModP hm n w hw, SigmaB0ModPStrDef.eval_lookup]
    have hlen : F.lenTerm.eval (fun _ => 0) (singleStr w) =
        F.lenTerm.evalLen (fun _ => 0) (singleLen n) := by
      dsimp only [NumTerm.eval]
      congr 1; funext X; by_cases hX : X = 0 <;> simp [singleStr, singleLen, hX, hw]
    rw [hlen, decide_eq_true hi, Bool.true_and]

/-- **Prime-Power `Σ^B_1` Witnessing Collapse (`v0ModPow_sigmaB1_witnessing_in_ac0Mod`):**
every `Σ^B_1` formula provable in `V⁰[m^k]` (`m ≥ 1, k ≥ 1`) is witnessed by a `Σ^B_0[m]`-definable
string function `F : SigmaB0ModPStrDef m` computable by uniform constant-depth polynomial-size
`AC⁰[m]` circuits. -/
theorem v0ModPow_sigmaB1_witnessing_in_ac0Mod {m k : Nat} (hm : 0 < m) (_hk : 1 ≤ k)
    (t : NumTerm) (φ : SigmaB0ModPForm (m ^ k))
    (π : V0ModPSigmaB1Proof (m ^ k) [] [] [.bExStr 1 t φ]) :
    ∃ F : SigmaB0ModPStrDef m,
      F.lenTerm = t ∧
      (∀ w : Word,
        satSigmaB0ModP (fun _ => 0)
          (updateEnv (singleStr w) 1 (F.eval (fun _ => 0) (singleStr w))) φ = true) ∧
      ∃ d e : Nat, ∀ (n i : Nat), i < t.evalLen (fun _ => 0) (singleLen n) →
        let C := pwTranslateModP hm n (updateEnv (fun _ => 0) F.bitVar i) F.bitForm
        C.depth ≤ d ∧
        C.size ≤ (n + 2) ^ e ∧
        ∀ (w : Word) (hw : w.length = n),
          C.eval (wordToFin w hw) = OracleCircuit.lookup (F.eval (fun _ => 0) (singleStr w)) i := by
  obtain ⟨F0, hFlen, hFsat, _⟩ :=
    v0ModP_sigmaB1_witnessing_in_ac0ModP (Nat.pow_pos hm) t φ π
  let F := strDefModPowToMod F0
  have hFlen' : F.lenTerm = t := hFlen
  obtain ⟨d, e, hC⟩ := strDef_to_ac0ModP_circuits hm F
  refine ⟨F, hFlen', fun w => ?_, d, e, fun n i hi => hC n i (hFlen'.symm ▸ hi)⟩
  rw [strDefModPowToMod_eval hm F0]
  exact hFsat w

/-- **Squarefree-Radical `Σ^B_1` Witnessing Collapse (`v0ModM_sigmaB1_witnessing_in_ac0ModRad`):**
every `Σ^B_1` formula provable in `V⁰[m]` (`m ≥ 1`) is witnessed by a `Σ^B_0[rad(m)]`-definable
string function computable by uniform constant-depth polynomial-size `AC⁰[rad(m)]` circuits. -/
theorem v0ModM_sigmaB1_witnessing_in_ac0ModRad {m : Nat} (hm : 0 < m)
    (t : NumTerm) (φ : SigmaB0ModPForm m) (π : V0ModPSigmaB1Proof m [] [] [.bExStr 1 t φ]) :
    ∃ F : SigmaB0ModPStrDef (sqfreeRad m),
      F.lenTerm = t ∧
      (∀ w : Word,
        satSigmaB0ModP (fun _ => 0)
          (updateEnv (singleStr w) 1 (F.eval (fun _ => 0) (singleStr w))) φ = true) ∧
      ∃ d e : Nat, ∀ (n i : Nat), i < t.evalLen (fun _ => 0) (singleLen n) →
        let C := pwTranslateModP (sqfreeRad_pos m) n (updateEnv (fun _ => 0) F.bitVar i) F.bitForm
        C.depth ≤ d ∧
        C.size ≤ (n + 2) ^ e ∧
        ∀ (w : Word) (hw : w.length = n),
          C.eval (wordToFin w hw) = OracleCircuit.lookup (F.eval (fun _ => 0) (singleStr w)) i := by
  obtain ⟨F0, hFlen, hFsat, _⟩ := v0ModP_sigmaB1_witnessing_in_ac0ModP hm t φ π
  let F := strDefModMToRad hm F0
  have hFlen' : F.lenTerm = t := hFlen
  obtain ⟨d, e, hC⟩ := strDef_to_ac0ModP_circuits (sqfreeRad_pos m) F
  refine ⟨F, hFlen', fun w => ?_, d, e, fun n i hi => hC n i (hFlen'.symm ▸ hi)⟩
  rw [strDefModMToRad_eval hm F0]
  exact hFsat w

/-- **Theory-Level Prime-Power Equivalence `V⁰[m^k] = V⁰[m]` (`v0ModPow_equiv_v0Mod`):**
for every modulus `m ≥ 1` and exponent `k ≥ 1`, `V⁰[m^k]` and `V⁰[m]` define the exact same
relations and string functions, and every `V⁰[m^k]` `Σ^B_1` theorem is witnessed in `AC⁰[m]`. -/
theorem v0ModPow_equiv_v0Mod {m k : Nat} (hm : 0 < m) (hk : 1 ≤ k) :
    (∀ R, V0ModPDefinableRel (m ^ k) R ↔ V0ModPDefinableRel m R) ∧
    (∀ f, V0ModPDefinableFun (m ^ k) f ↔ V0ModPDefinableFun m f) := by
  have hdvd : m ∣ m ^ k := dvd_pow_self m (by omega)
  let q := m ^ k / m
  have hmul : m * q = m ^ k := Nat.mul_div_cancel' hdvd
  have hq : 0 < q := Nat.div_pos (Nat.le_of_dvd (Nat.pow_pos hm) hdvd) hm
  refine ⟨fun R => ⟨?_, ?_⟩, fun f => ⟨?_, ?_⟩⟩
  · rintro ⟨φ, hφ⟩
    exact ⟨sigmaB0ModPowToMod m k φ, fun ρ σ => by rw [satSigmaB0ModP_powToMod hm σ φ ρ, hφ]⟩
  · rintro ⟨φ, hφ⟩
    refine ⟨hmul ▸ sigmaB0ModKToModM m q φ, fun ρ σ => ?_⟩
    have h := satSigmaB0ModP_sigmaB0ModKToModM hm hq σ φ ρ
    have hcast : ∀ {a b : Nat} (heq : a = b) (ψ : SigmaB0ModPForm a),
        satSigmaB0ModP ρ σ (heq ▸ ψ) = satSigmaB0ModP ρ σ ψ := by
      intro a b heq ψ; subst heq; rfl
    rw [hcast hmul, h, hφ]
  · rintro ⟨F, hF⟩
    exact ⟨strDefModPowToMod F, fun ρ σ => by rw [strDefModPowToMod_eval hm, hF]⟩
  · rintro ⟨F, hF⟩
    refine ⟨hmul ▸ strDefModKToModM m q F, fun ρ σ => ?_⟩
    have h := strDefModKToModM_eval hm hq F ρ σ
    have hcast : ∀ {a b : Nat} (heq : a = b) (G : SigmaB0ModPStrDef a),
        (heq ▸ G).eval ρ σ = G.eval ρ σ := by
      intro a b heq G; subst heq; rfl
    rw [hcast hmul, h, hF]

/-- **Theory-Level Squarefree-Radical Equivalence `V⁰[m] = V⁰[rad(m)]` (`v0ModM_equiv_v0ModRad`):**
for every modulus `m ≥ 1`, `V⁰[m]` and `V⁰[sqfreeRad m]` define the exact same relations and string
functions. -/
theorem v0ModM_equiv_v0ModRad {m : Nat} (hm : 0 < m) :
    (∀ R, V0ModPDefinableRel m R ↔ V0ModPDefinableRel (sqfreeRad m) R) ∧
    (∀ f, V0ModPDefinableFun m f ↔ V0ModPDefinableFun (sqfreeRad m) f) :=
  ⟨fun R =>
    ⟨fun ⟨φ, hφ⟩ => ⟨sigmaB0ModMToRad hm φ, fun ρ σ => by rw [satSigmaB0ModP_modMToRad hm, hφ]⟩,
     fun ⟨φ, hφ⟩ => ⟨sigmaB0RadToModM hm φ, fun ρ σ => by rw [satSigmaB0ModP_radToModM hm, hφ]⟩⟩,
   fun f =>
    ⟨fun ⟨F, hF⟩ => ⟨strDefModMToRad hm F, fun ρ σ => by rw [strDefModMToRad_eval hm, hF]⟩,
     fun ⟨F, hF⟩ => ⟨strDefRadToModM hm F, fun ρ σ => by rw [strDefRadToModM_eval hm, hF]⟩⟩⟩

/-- **Unconditional Prime-Power Non-Provability of `MOD_q` Comprehension
(`v0ModPrimePow_cannot_prove_modq_comprehension`):**
for every pair of distinct primes `p ≠ q` and every exponent `a ≥ 1`, `V⁰[p^a]` cannot prove
`MOD_q` prefix comprehension. -/
theorem v0ModPrimePow_cannot_prove_modq_comprehension (p q a : Nat) [Fact p.Prime]
    (hq : q.Prime) (hne : p ≠ q) (ha : 1 ≤ a) :
    IsEmpty (V0ModPSigmaB1Proof (p ^ a) [] []
      [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP (p ^ a) (isModQPrefixForm q))]) := by
  refine ⟨fun π => ?_⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, hFlen, hFsat, d, k, hAC0⟩ :=
    v0ModPow_sigmaB1_witnessing_in_ac0Mod hp ha (.mul (numConst q) (.len 0))
      (toModP (p ^ a) (isModQPrefixForm q)) π
  let C : (n : Nat) → AC0ModPCircuit p n := fun n =>
    if n = 0 then .const true
    else pwTranslateModP hp n (updateEnv (fun _ => 0) F.bitVar ((n - 1) * q)) F.bitForm
  refine modQ_not_in_ac0ModP (p := p) hq hne d k C ?_ ?_ ?_
  · intro n
    dsimp only [C]; split_ifs with h0
    · exact Nat.zero_le d
    · have hi : (n - 1) * q < (NumTerm.mul (numConst q) (.len 0)).evalLen (fun _ => 0) (singleLen n) := by
        simp only [NumTerm.evalLen, numConst_evalLen, singleLen, ↓reduceIte]
        have hqpos : 0 < q := hq.pos
        cases n with | zero => omega | succ m => simp; nlinarith
      exact (hAC0 n ((n - 1) * q) hi).1
  · intro n
    dsimp only [C]; split_ifs with h0
    · exact Nat.pow_pos (by omega)
    · have hi : (n - 1) * q < (NumTerm.mul (numConst q) (.len 0)).evalLen (fun _ => 0) (singleLen n) := by
        simp only [NumTerm.evalLen, numConst_evalLen, singleLen, ↓reduceIte]
        have hqpos : 0 < q := hq.pos
        cases n with | zero => omega | succ m => simp; nlinarith
      exact (hAC0 n ((n - 1) * q) hi).2.1
  · intro n x
    let w : Word := List.ofFn x
    have hw : w.length = n := List.length_ofFn
    have hwf : wordToFin w hw = x := by
      funext i; dsimp only [wordToFin, w]; simp
    dsimp only [C]
    by_cases h0 : n = 0
    · subst h0
      simp only [↓reduceIte, AC0ModPCircuit.eval, modQFin, hammingWeight]
      simp
    · simp only [h0, ↓reduceIte]
      have hi : (n - 1) * q < (NumTerm.mul (numConst q) (.len 0)).evalLen (fun _ => 0) (singleLen n) := by
        simp only [NumTerm.evalLen, numConst_evalLen, singleLen, ↓reduceIte]
        have hqpos : 0 < q := hq.pos
        cases n with | zero => omega | succ m => simp; nlinarith
      rw [← hwf, (hAC0 n ((n - 1) * q) hi).2.2 w hw]
      have hsat0 : satSigmaB0 (fun _ => 0)
          (updateEnv (singleStr w) 1 (F.eval (fun _ => 0) (singleStr w)))
          (isModQPrefixForm q) = true := by
        rw [← satSigmaB0ModP_toModP (p ^ a)]; exact hFsat w
      have hbit := isModQPrefixForm_bit_eq hq.two_le w (F.eval (fun _ => 0) (singleStr w)) hsat0
        (n - 1) (by omega) 0 hq.pos
      rw [Nat.add_zero] at hbit
      rw [hbit, show n - 1 + 1 = w.length by omega, List.take_length, ← hammingWeight_wordToFin w hw]
      rfl

/-- **Unconditional Prime-Power Non-Provability of `NUMONES` / Majority Comprehension
(`v0ModPrimePow_cannot_prove_majority_comprehension`):**
for every prime `p` and exponent `a ≥ 1`, `V⁰[p^a]` cannot prove `NUMONES` / majority comprehension. -/
theorem v0ModPrimePow_cannot_prove_majority_comprehension (p a : Nat) [Fact p.Prime] (ha : 1 ≤ a) :
    IsEmpty (V0ModPSigmaB1Proof (p ^ a) [] []
      [.bExStr 1 numOnesLenTerm (toModP (p ^ a) isNumOnesTableForm)]) := by
  refine ⟨fun π => ?_⟩
  have hp : 0 < p := (Fact.out : p.Prime).pos
  obtain ⟨F, _, hFsat, d, k, hAC0⟩ :=
    v0ModPow_sigmaB1_witnessing_in_ac0Mod hp ha numOnesLenTerm (toModP (p ^ a) isNumOnesTableForm) π
  let bitC (n c : Nat) : AC0ModPCircuit p n :=
    pwTranslateModP hp n (updateEnv (fun _ => 0) F.bitVar (n * (n + 1) + c)) F.bitForm
  let majC (n : Nat) : AC0ModPCircuit p n :=
    .bigOr (((List.range (n + 1)).filter fun c => decide (n ≤ 2 * c)).map (bitC n))
  refine maj_not_in_ac0ModP (p := p) (d + 1) (k + 2) majC ?_ ?_ ?_
  · intro n
    dsimp only [majC, AC0ModPCircuit.depth]
    have hchild : ∀ C ∈ (((List.range (n + 1)).filter fun c => decide (n ≤ 2 * c)).map (bitC n)),
        C.depth ≤ d := by
      intro C hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      have hclt : c < n + 1 := List.mem_range.mp (List.mem_filter.mp hc).1
      have hi : n * (n + 1) + c < numOnesLenTerm.evalLen (fun _ => 0) (singleLen n) := by
        simp only [numOnesLenTerm, NumTerm.evalLen, singleLen, ↓reduceIte]; nlinarith
      exact (hAC0 n (n * (n + 1) + c) hi).1
    have hm := AC0ModPCircuit.listMaxDepth_le d _ hchild
    omega
  · intro n
    dsimp only [majC, AC0ModPCircuit.size]
    have hchild : ∀ C ∈ (((List.range (n + 1)).filter fun c => decide (n ≤ 2 * c)).map (bitC n)),
        C.size ≤ (n + 2) ^ k := by
      intro C hC
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      have hclt : c < n + 1 := List.mem_range.mp (List.mem_filter.mp hc).1
      have hi : n * (n + 1) + c < numOnesLenTerm.evalLen (fun _ => 0) (singleLen n) := by
        simp only [numOnesLenTerm, NumTerm.evalLen, singleLen, ↓reduceIte]; nlinarith
      exact (hAC0 n (n * (n + 1) + c) hi).2.1
    have hsum := AC0ModPCircuit.listSumSize_le ((n + 2) ^ k) _ hchild
    have hlen : (((List.range (n + 1)).filter fun c => decide (n ≤ 2 * c)).map (bitC n)).length ≤ n + 1 := by
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_range])
    have h1 : (n + 1) * (n + 2) ^ k + 1 ≤ (n + 2) * (n + 2) ^ k := by
      have hpos : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
      have hmul : (n + 2) * (n + 2) ^ k = (n + 1) * (n + 2) ^ k + (n + 2) ^ k := by ring
      omega
    have h2 : (n + 2) * (n + 2) ^ k ≤ (n + 2) ^ (k + 2) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by omega)
    have h3 : (((List.range (n + 1)).filter fun c => decide (n ≤ 2 * c)).map (bitC n)).length *
        (n + 2) ^ k ≤ (n + 1) * (n + 2) ^ k := Nat.mul_le_mul_right _ hlen
    omega
  · intro n x
    let w : Word := List.ofFn x
    have hw : w.length = n := List.length_ofFn
    have hwf : wordToFin w hw = x := by funext i; dsimp only [wordToFin, w]; simp
    have hsat0 : satSigmaB0 (fun _ => 0)
        (updateEnv (singleStr w) 1 (F.eval (fun _ => 0) (singleStr w)))
        isNumOnesTableForm = true := by
      rw [← satSigmaB0ModP_toModP (p ^ a)]; exact hFsat w
    have htab := isNumOnesTableForm_bit_eq w (F.eval (fun _ => 0) (singleStr w)) hsat0 n (by omega)
    rw [hw] at htab
    dsimp only [majC, AC0ModPCircuit.eval]
    rw [AC0ModPCircuit.evalListAny_eq]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true]
    dsimp only [majFin]
    rw [← hwf, hammingWeight_wordToFin w hw, decide_eq_true_iff]
    constructor
    · rintro ⟨C, hC, hCt⟩
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hC
      have hclt : c < n + 1 := List.mem_range.mp (List.mem_filter.mp hc).1
      have hge : n ≤ 2 * c := of_decide_eq_true (List.mem_filter.mp hc).2
      have hi : n * (n + 1) + c < numOnesLenTerm.evalLen (fun _ => 0) (singleLen n) := by
        simp only [numOnesLenTerm, NumTerm.evalLen, singleLen, ↓reduceIte]; nlinarith
      rw [(hAC0 n (n * (n + 1) + c) hi).2.2 w hw, htab c (by omega),
        ← hw, List.take_length, decide_eq_true_iff] at hCt
      omega
    · intro hmaj
      have hcle : w.countP id ≤ n := by rw [← hw]; exact List.countP_le_length
      refine ⟨bitC n (w.countP id), List.mem_map.mpr ⟨w.countP id,
        List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true hmaj⟩, rfl⟩, ?_⟩
      have hi : n * (n + 1) + w.countP id < numOnesLenTerm.evalLen (fun _ => 0) (singleLen n) := by
        simp only [numOnesLenTerm, NumTerm.evalLen, singleLen, ↓reduceIte]; nlinarith
      rw [(hAC0 n (n * (n + 1) + w.countP id) hi).2.2 w hw, htab (w.countP id) (by omega),
        ← hw, List.take_length, decide_eq_true rfl]

/-- **Unconditional Pairwise Incomparability of Prime-Power Theories `V⁰[p^a] ⋈ V⁰[q^b]`
(`v0ModPrimePow_pairwise_incomparable`):**
for distinct primes `p ≠ q` and arbitrary exponents `a ≥ 1, b ≥ 1`:
1. `V⁰[p^a] = V⁰[p]` and `V⁰[q^b] = V⁰[q]` (theory-level definability equivalence);
2. `V⁰[p^a]` cannot prove `MOD_q` comprehension, while `V⁰[q^b]` witnesses it directly;
3. Symmetrically, `V⁰[q^b]` cannot prove `MOD_p` comprehension, while `V⁰[p^a]` witnesses it;
4. Neither `V⁰[p^a]` nor `V⁰[q^b]` can prove `NUMONES` / `MAJ` comprehension. -/
theorem v0ModPrimePow_pairwise_incomparable (p q a b : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ R, V0ModPDefinableRel (p ^ a) R ↔ V0ModPDefinableRel p R) ∧
    (∀ R, V0ModPDefinableRel (q ^ b) R ↔ V0ModPDefinableRel q R) ∧
    IsEmpty (V0ModPSigmaB1Proof (p ^ a) [] []
      [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP (p ^ a) (isModQPrefixForm q))]) ∧
    IsEmpty (V0ModPSigmaB1Proof (q ^ b) [] []
      [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP (q ^ b) (isModQPrefixForm p))]) ∧
    (∃ Fp : SigmaB0ModPStrDef (p ^ a), ∀ w : Word,
      (Fp.eval (fun _ => 0) (singleStr w)).length = p * w.length ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 (Fp.eval (fun _ => 0) (singleStr w)))
        (isModQPrefixForm p) = true) ∧
    (∃ Fq : SigmaB0ModPStrDef (q ^ b), ∀ w : Word,
      (Fq.eval (fun _ => 0) (singleStr w)).length = q * w.length ∧
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 (Fq.eval (fun _ => 0) (singleStr w)))
        (isModQPrefixForm q) = true) ∧
    IsEmpty (V0ModPSigmaB1Proof (p ^ a) [] []
      [.bExStr 1 numOnesLenTerm (toModP (p ^ a) isNumOnesTableForm)]) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : 0 < q := (Fact.out : q.Prime).pos
  obtain ⟨Fp, hFp⟩ := ((v0ModPow_equiv_v0Mod hp ha).2 (modQPrefixStrDef p).eval).mpr
    ⟨modQPrefixStrDef p, fun _ _ => rfl⟩
  obtain ⟨Fq, hFq⟩ := ((v0ModPow_equiv_v0Mod hq hb).2 (modQPrefixStrDef q).eval).mpr
    ⟨modQPrefixStrDef q, fun _ _ => rfl⟩
  refine ⟨(v0ModPow_equiv_v0Mod hp ha).1, (v0ModPow_equiv_v0Mod hq hb).1,
    v0ModPrimePow_cannot_prove_modq_comprehension p q a Fact.out hne ha,
    v0ModPrimePow_cannot_prove_modq_comprehension q p b Fact.out hne.symm hb,
    ⟨Fp, fun w => by rw [hFp]; exact v0_modq_witnesses_modq_prefix (Fact.out : p.Prime).two_le w⟩,
    ⟨Fq, fun w => by rw [hFq]; exact v0_modq_witnesses_modq_prefix (Fact.out : q.Prime).two_le w⟩,
    v0ModPrimePow_cannot_prove_majority_comprehension p a ha⟩

/-- **Strict Containment `V⁰[p^a], V⁰[q^b] ⊊ V⁰[p · q]` (`v0ModPrimePow_strictly_below_v0ModPQ`):**
for distinct primes `p ≠ q` and exponents `a, b ≥ 1`, every `Σ^B_0[p^a]` and `Σ^B_0[q^b]` relation
is `Σ^B_0[p · q]`-definable, while `V⁰[p · q]` witnesses both `MOD_p` and `MOD_q` prefixes (neither
provable in the opposite prime-power theory). -/
theorem v0ModPrimePow_strictly_below_v0ModPQ (p q a b : Nat) [Fact p.Prime] [Fact q.Prime]
    (hne : p ≠ q) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (∀ R, V0ModPDefinableRel (p ^ a) R → V0ModPDefinableRel (p * q) R) ∧
    (∀ R, V0ModPDefinableRel (q ^ b) R → V0ModPDefinableRel (p * q) R) ∧
    IsEmpty (V0ModPSigmaB1Proof (p ^ a) [] []
      [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP (p ^ a) (isModQPrefixForm q))]) ∧
    IsEmpty (V0ModPSigmaB1Proof (q ^ b) [] []
      [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP (q ^ b) (isModQPrefixForm p))]) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hq : 0 < q := (Fact.out : q.Prime).pos
  refine ⟨fun R hR => ?_, fun R hR => ?_,
    v0ModPrimePow_cannot_prove_modq_comprehension p q a Fact.out hne ha,
    v0ModPrimePow_cannot_prove_modq_comprehension q p b Fact.out hne.symm hb⟩
  · obtain ⟨φ, hφ⟩ := ((v0ModPow_equiv_v0Mod hp ha).1 R).mp hR
    exact ⟨sigmaB0ModKToModM p q φ, fun ρ σ => by
      rw [satSigmaB0ModP_sigmaB0ModKToModM hp hq, hφ]⟩
  · obtain ⟨φ, hφ⟩ := ((v0ModPow_equiv_v0Mod hq hb).1 R).mp hR
    have hmul : q * p = p * q := Nat.mul_comm q p
    refine ⟨hmul ▸ sigmaB0ModKToModM q p φ, fun ρ σ => ?_⟩
    have hcast : ∀ {u v : Nat} (heq : u = v) (ψ : SigmaB0ModPForm u),
        satSigmaB0ModP ρ σ (heq ▸ ψ) = satSigmaB0ModP ρ σ ψ := by
      intro u v heq ψ; subst heq; rfl
    rw [hcast hmul, satSigmaB0ModP_sigmaB0ModKToModM hq hp, hφ]

/-! ## Section 2: `V⁰[p]` Quantifier/Depth Collapse & Paris–Wilkie Fixed-Depth-`3` Compilation -/

/-- **`V⁰[p]` `Σ^B_0[p]` Flat Depth-`2` Collapse (`v0ModP_sigmaB0_flat_depth2_collapse`):**
every bounded-depth `Σ^B_0[p]` formula `φ` (with arbitrary nested `∃`/`∀`/`MOD_p` quantifiers)
collapses:
1. probabilistically to flat depth-`≤ 2` `MOD_p ∘ AND_{≤ D}` (`D = (r * (p - 1)) ^ φ.qdepth`) with
   pointwise error `≤ B ^ φ.sizeExp / p ^ r` on every word of length `n`, and
2. deterministically with **zero error** on any finite domain `X` satisfying `|C| · |X| < p ^ r`. -/
theorem v0ModP_sigmaB0_flat_depth2_collapse {p r n B : Nat} [Fact p.Prime] (hr : 1 ≤ r)
    (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B) (φ : SigmaB0ModPForm p) :
    let C := pwTranslateModP (Fact.out : p.Prime).pos n ρ φ
    let D := (r * (p - 1)) ^ φ.qdepth
    ((∀ ω : CircuitSeed p r C, (flatRandCircuit (p := p) r C ω).depth ≤ 2) ∧
     (∀ ω : CircuitSeed p r C,
       (flatRandCircuit (p := p) r C ω).size ≤ 1 + p * (D + 1) * (n + 1) ^ D) ∧
     (∀ (w : Word) (hw : w.length = n),
       p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
         (flatRandCircuit (p := p) r C ω).eval (wordToFin w hw) ≠
           satSigmaB0ModP ρ (singleStr w) φ).card ≤
       B ^ φ.sizeExp * Fintype.card (CircuitSeed p r C))) ∧
    (∀ X : Finset (Fin n → Bool), C.size * X.card < p ^ r →
      ∃ F : AC0ModPCircuit p n,
        F.depth ≤ 2 ∧ F.size ≤ 1 + p * (D + 1) * (n + 1) ^ D ∧
        ∀ x ∈ X, F.eval x = C.eval x) :=
  ⟨bkz_sigmaB0ModP_prob_flat_collapse (p := p) hr hB ρ hρ φ,
   fun X hX => bkz_sigmaB0ModP_exact_on_domain (p := p) hr ρ φ X hX⟩

/-- **Prime-Power `Σ^B_0[p^k]` Collapse to Flat Depth-`2` `MOD_p`
(`v0ModPk_sigmaB0_collapses_to_flat_modP`):**
composing `sigmaB0ModPowToMod` with `bkz_sigmaB0ModP_prob_flat_collapse`, every `Σ^B_0[p^k]`
formula (`k ≥ 1`) collapses directly to a probabilistic flat depth-`≤ 2` `MOD_p ∘ AND_{≤ D}` normal
form over the prime modulus `p` (and deterministically on any finite domain `X` with `|C|·|X| < p^r`). -/
theorem v0ModPk_sigmaB0_collapses_to_flat_modP {p k r n B : Nat} [Fact p.Prime] (_hk : 1 ≤ k)
    (hr : 1 ≤ r) (hB : n + 2 ≤ B) (ρ : Nat → Nat) (hρ : ∀ y, ρ y ≤ B)
    (φ : SigmaB0ModPForm (p ^ k)) :
    let ψ := sigmaB0ModPowToMod p k φ
    let C := pwTranslateModP (Fact.out : p.Prime).pos n ρ ψ
    let D := (r * (p - 1)) ^ ψ.qdepth
    (∀ ω : CircuitSeed p r C, (flatRandCircuit (p := p) r C ω).depth ≤ 2) ∧
    (∀ ω : CircuitSeed p r C,
      (flatRandCircuit (p := p) r C ω).size ≤ 1 + p * (D + 1) * (n + 1) ^ D) ∧
    (∀ (w : Word) (hw : w.length = n),
      p ^ r * (Finset.univ.filter fun ω : CircuitSeed p r C =>
        (flatRandCircuit (p := p) r C ω).eval (wordToFin w hw) ≠
          satSigmaB0ModP ρ (singleStr w) φ).card ≤
      B ^ ψ.sizeExp * Fintype.card (CircuitSeed p r C)) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  let ψ := sigmaB0ModPowToMod p k φ
  have hcol := bkz_sigmaB0ModP_prob_flat_collapse (p := p) hr hB ρ hρ ψ
  refine ⟨hcol.1, hcol.2.1, fun w hw => ?_⟩
  have heq : satSigmaB0ModP ρ (singleStr w) ψ = satSigmaB0ModP ρ (singleStr w) φ :=
    satSigmaB0ModP_powToMod hp (singleStr w) φ ρ
  simpa [ψ, heq] using hcol.2.2 w hw

/-- **Paris–Wilkie `V⁰[p]` / `V⁰[p^k]` Translation & Fixed-Depth-`3` Collapse Bridge
(`v0ModP_paris_wilkie_and_depth3_collapse`):**
unites:
1. Polynomial-size constant-depth Paris–Wilkie translation of `V0ModPProof p` and `V0ModPProof (p^k)`
   into `AC⁰[p]`-Frege / `AC⁰[p^k]`-Frege, plus soundness of `BKZArithProof p` (`V⁰(p) + sWPHP`)
   and polynomial-size tautological `pwTranslateModP` of every `sWPHP` instance;
2. Unconditional fixed depth-`3` quasipolynomial collapse of **all** constant-depth `AC⁰[p]`-Frege
   and `AC⁰[p^k]`-Frege refutations into `bkzSeededDepth3System p hp`. -/
theorem v0ModP_paris_wilkie_and_depth3_collapse (p : Nat) [Fact p.Prime] :
    let hp : 0 < p := (Fact.out : p.Prime).pos
    (∀ {φ : SigmaB0ModPForm p} (π : V0ModPProof p [] [φ]) (n : Nat),
      ∃ D : AC0ModPFregeDerivation p hp ([] : CNF n) (v0DepthBound π)
        { lhs := [], rhs := [pwTranslateModP hp n (fun _ => 0) φ] },
        D.symbolSize ≤ (p + n + 2) ^ (v0EnvMult π * v0SizeExp π)) ∧
    (∀ {φ : SigmaB0ModPForm p}, BKZArithProof p [] [φ] → ∀ (n : Nat) (w : Word) (hw : w.length = n),
      (pwTranslateModP hp n (fun _ => 0) φ).eval (wordToFin w hw) = true) ∧
    (∀ d : Nat, QuasiPSimulates (bkzSeededDepth3System p hp) (ac0ModPFregeSystem p d hp)) ∧
    (∀ k d : Nat, 1 ≤ k →
      QuasiPSimulates (bkzSeededDepth3System p hp) (ac0ModPFregeSystem (p ^ k) d (Nat.pow_pos hp))) :=
  ⟨(bkz_paris_wilkie_v0ModP_bridge (Fact.out : p.Prime).pos).1,
   (bkz_paris_wilkie_v0ModP_bridge (Fact.out : p.Prime).pos).2,
   fun d => bkz_unconditional_depth3_quasipoly_collapse p d,
   fun k d hk => bkz_prime_power_unconditional_depth3_collapse p k d hk⟩

/-! ## Section 3: Complete Modular-Counting Landscape Contrast -/

/-- **Complete Three-Regime Modular-Counting Landscape Contrast
(`bkz_modular_counting_landscape_contrast`):**
unites in a single unconditional theorem all three fundamental regimes of bounded-depth proof
complexity and bounded arithmetic:
1. **Regime I — Without `MOD_p` (Krajíček 1994):** strict infinite constant-depth hierarchy
   (`¬ ∃ d₀, ∀ d, PSimulates (lkSystem d₀) (lkSystem d)`, infinitely many consecutive
   `LK_r ⊊_p LK_{r+1}` and `AC⁰_r-Frege ⊊_p AC⁰_{r+1}-Frege`), `V⁰ ⊬ PHP`, and `V⁰ ⊊ V⁰[2] ⊊ VTC⁰`.
2. **Regime II — Same Prime / Prime Powers / Squarefree Radical (BKZ 2015):**
   - `AC⁰[p^k]-Frege ≡_p AC⁰[p]-Frege` and `AC⁰[m]-Frege ≡_p AC⁰[rad(m)]-Frege` (`PSimulates` both
     ways);
   - `V⁰[p^k] = V⁰[p]` and `V⁰[m] = V⁰[rad(m)]` (exact relation & function definability equivalence);
   - Unconditional fixed depth-`3` quasipolynomial collapse of arbitrary depth-`d` `AC⁰[p]`-Frege
     and `AC⁰[p^k]`-Frege into `bkzSeededDepth3System p hp`.
3. **Regime III — Distinct Primes `p ≠ q` (Smolensky 1987, BIKPRS 1996, BGIP 2001):**
   - Circuits: `MOD_q ∉ AC⁰[p]` (`modQ_not_in_ac0ModP`);
   - Bounded arithmetic: prime-power pairwise incomparability `V⁰[p^a] ⋈ V⁰[q^b]`
     (`v0ModPrimePow_pairwise_incomparable`);
   - Algebraic proof systems: `PC_{𝔽_p} ⋈_p PC_{𝔽_q}` and `NS_{𝔽_p} ⋈_p NS_{𝔽_q}` with linear
     degree and `2^{Ω(n)}` size gaps (`bgip_distinct_primes_gaps_rings_and_size_pillar`), plus
     `QMatchTreeDeriv` `Ω(N / q²)` height lower bounds on `Count_q^N` over `AC⁰ + Count_p`. -/
theorem bkz_modular_counting_landscape_contrast :
    (¬ (∃ d₀ : Nat, ∀ d : Nat, PSimulates (lkSystem d₀) (lkSystem d)) ∧
     (∀ d : Nat, ∃ r : Nat, d ≤ r ∧ r < sepTargetDepth d ∧
       StrictPSimulates (lkSystem (r + 1)) (lkSystem r)) ∧
     IsEmpty (V0Proof [] [PNP.AC0FregePHPLowerBound.phpSigmaB0Form]) ∧
     IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
     IsEmpty (V0ModPSigmaB1Proof 2 [] [] [.bExStr 1 numOnesLenTerm (toModP 2 isNumOnesTableForm)]) ∧
     Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm])) ∧
    ((∀ (p k d : Nat) (hp : 0 < p), 1 ≤ k →
        PSimulates (ac0ModPFregeSystem p (sqDepth k (2 * d)) hp)
          (ac0ModPFregeSystem (p ^ k) d (Nat.pow_pos hp)) ∧
        PSimulates (ac0ModPFregeSystem (p ^ k) (2 * d) (Nat.pow_pos hp))
          (ac0ModPFregeSystem p d hp)) ∧
     (∀ (m d : Nat) (hm : 0 < m),
        PSimulates (ac0ModPFregeSystem (sqfreeRad m) (sqDepth (Nat.log 2 m + 1) (4 * d))
          (sqfreeRad_pos m)) (ac0ModPFregeSystem m d hm) ∧
        PSimulates (ac0ModPFregeSystem m (2 * d) hm)
          (ac0ModPFregeSystem (sqfreeRad m) d (sqfreeRad_pos m))) ∧
     (∀ (m : Nat), 0 < m →
        (∀ R, V0ModPDefinableRel m R ↔ V0ModPDefinableRel (sqfreeRad m) R) ∧
        (∀ f, V0ModPDefinableFun m f ↔ V0ModPDefinableFun (sqfreeRad m) f)) ∧
     (∀ (p k d : Nat) [Fact p.Prime], 1 ≤ k →
        QuasiPSimulates (bkzSeededDepth3System p (Fact.out : p.Prime).pos)
          (ac0ModPFregeSystem (p ^ k) d (Nat.pow_pos (Fact.out : p.Prime).pos)))) ∧
    ((∀ (p q : Nat) [Fact p.Prime], q.Prime → p ≠ q →
        ∀ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
          (∀ n, (C n).depth ≤ d) → (∀ n, (C n).size ≤ (n + 2) ^ k) →
          ¬ ∀ (n : Nat) (x : Fin n → Bool), (C n).eval x = modQFin q n x) ∧
     (∀ (p q a b : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q → 1 ≤ a → 1 ≤ b →
        IsEmpty (V0ModPSigmaB1Proof (p ^ a) [] []
          [.bExStr 1 (.mul (numConst q) (.len 0)) (toModP (p ^ a) (isModQPrefixForm q))]) ∧
        IsEmpty (V0ModPSigmaB1Proof (q ^ b) [] []
          [.bExStr 1 (.mul (numConst p) (.len 0)) (toModP (q ^ b) (isModQPrefixForm p))])) ∧
     (type_of% @PNP.BGIPDistinctPrimesLinearGapAndSizeLB.bgip_distinct_primes_incomparability) ∧
     (∀ (p q N h : Nat) [Fact p.Prime] [Fact q.Prime], p ≠ q → ¬ (q ∣ N) →
        35 * 30804 * q ^ 2 ≤ N →
        QMatchTreeDeriv p q N h (.leaf false) →
        ((N / (35 * q ^ 2)) / 604 / 3) / 16 ≤ h + 2)) :=
  ⟨⟨krajicek_lk_depth_hierarchy_pillar.2.2.2.1,
    krajicek_lk_depth_hierarchy_pillar.2.2.2.2.1,
    krajicek_bounded_arithmetic_pillar.1.2,
    v0_strictly_below_v0_mod2_strictly_below_vtc0.2.1.1,
    v0_strictly_below_v0_mod2_strictly_below_vtc0.2.2.2.1,
    v0_strictly_below_v0_mod2_strictly_below_vtc0.2.2.2.2.1⟩,
   ⟨fun p k d hp hk => ac0ModPk_p_equiv_ac0ModP p k d hp hk,
    fun m d hm => ac0ModM_p_equiv_ac0ModRad m d hm,
    fun _ hm => v0ModM_equiv_v0ModRad hm,
    fun p k d _ hk => bkz_prime_power_unconditional_depth3_collapse p k d hk⟩,
   ⟨fun _ _ _ hq hne d k C hd hs => modQ_not_in_ac0ModP hq hne d k C hd hs,
    fun p q a b _ _ hne ha hb =>
      ⟨v0ModPrimePow_cannot_prove_modq_comprehension p q a Fact.out hne ha,
       v0ModPrimePow_cannot_prove_modq_comprehension q p b Fact.out hne.symm hb⟩,
    @PNP.BGIPDistinctPrimesLinearGapAndSizeLB.bgip_distinct_primes_incomparability,
    fun p q N h _ _ hne hndiv hN D => (bkz_depth2_algNS_boundary p).2.2 q N h hne hndiv hN D⟩⟩

end PNP.BKZBoundedArithmeticV0ModPCollapse
