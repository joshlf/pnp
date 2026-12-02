/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CookMoriokaTreeRecVNC1Core
import PNP.CookMoriokaVNC1FregeTranslation
import PNP.CookNguyenSevenTierLatticeAtlas
import PNP.ModularBoundedArithSeparations
import PNP.AC0ModPFregeCountingSeparations
import PNP.CompositeModularFregeAndV0m
import PNP.BussFregePHPPolyProof
import PNP.BFVPNC1Completeness
import PNP.FormulaEvalAndNC1Atlas

/-!
# Cook–Morioka (2005): `VNC¹ ↔ NC¹ / ALOGTIME` Witnessing and Second-Order Hierarchy

This module formalizes the complexity-theoretic witnessing, definability, counting, and hierarchy
theorems of Stephen Cook and Tsuyoshi Morioka (*Quantified Propositional Calculus and a
Second-Order Theory for `NC¹`*, *Archive for Mathematical Logic* **44**(6):711–749, 2005;
Cook–Nguyen, *Logical Foundations of Proof Complexity*, Chapters IX–X) atop
`PNP.CookMoriokaTreeRecVNC1Core`, `PNP.CookMoriokaVNC1FregeTranslation`, and the published
bounded-arithmetic and proof-complexity stack:

1. **`VNC¹ ↔ NC¹ / ALOGTIME` Witnessing & Converse `TreeRec` Definability (`Section 1`):**
   - `vnc1_sigmaB1_witnessed_by_nc1` and `vnc1TreeRec_sigmaB1_witnessed_by_nc1`: every closed
     `Σ^B_1` theorem of `VNC1Proof` or `VNC1TreeRecProof` is witnessed by an `NC1Witnessable`
     (`O(log n)`-depth bounded-fan-in) function whose projected bit languages lie in `InNC1`,
     `InAlogtime`, `InRATMAlogtime`, and `InLogDepthCircuit`.
   - `provablyDefinesLang_vnc1_iff_uniform_nc1_and_alogtime`: exact equivalence
     `ProvablyDefinesLang .vnc1 L ↔ InUniformNC1 L ↔ InUniformAlogtime L`.
   - Converse definability (`treeRecBitLang_definable_in_vnc1`, `uniform_treeRec_definable_in_vnc1`,
     `uniform_treeRec_fn_witnessed_and_definable`): every language or multi-bit trace computed by a
     closed `Σ^B_0`-uniform balanced binary tree (`TreeRecSpec`, modeling a uniform `O(log n)`-depth
     circuit family) is `Σ^B_1`-definable in both `VNC1TreeRecProof` and `VNC1Proof`, and therefore
     lies in `InUniformNC1`, `InUniformAlogtime`, `InNC1`, and `InAlogtime`.
   - `vnc1_bfvp_and_nc1_completeness`: bridges `VNC¹` provability of `BFVP`/`MFV` with
     unconditional `NC¹`- and `ALOGTIME`-completeness of `bfvpWord`.
2. **`VNC¹` Provability of `PHP`, `Count_q`, `Majority`, `Parity`, & Unconditional Separations
   (`Section 2`):**
   - `majWord_in_uniform_tc0_and_nc1`: `majWord` lies in `InUniformTC0`, `InUniformNC1`, and
     `InUniformAlogtime`.
   - `vtc0_proves_countQ_comprehension` and `vnc1_proves_countQ_comprehension`: explicit syntactic
     proofs of both single-bit and running-prefix modular counting `Count_q` for every modulus
     `q ≥ 1` over `isMajorityWitnessForm` (itself proved unconditionally in `VTC⁰` and `VNC¹`),
     with exact bit-level semantic soundness (`sat_modQCountBitForm`, `sat_modQPrefixBitForm`).
   - `vnc1_proves_php_and_count_matching_frege`: matches `VNC¹` provability of `PHP`, `Count_q`,
     `NUMONES`, `Parity`, and `Majority` with Buss's polynomial-size `Frege` refutations of `PHP_n`,
     polynomial-size `Frege` refutations of `Count_m^N`, and `Frege` `p`-simulation of
     `AC⁰[m]`-Frege.
   - `v0_strictly_below_v0ModP_strictly_below_vnc1`: unconditional strict chain
     `V⁰ ⊊ V⁰[2] ⊊ VTC⁰ ⊆ VNC¹` and `V⁰[p] ⊊ VTC⁰ ⊆ VNC¹` for every prime `p`.
3. **Complete Cook–Morioka Second-Order Inclusion Chain (`Section 3`):**
   - `cook_morioka_second_order_chain`: assembles the full theory chain
     `V⁰ ⊊ V⁰[p] ⊊ VTC⁰ ⊆ VNC¹ (V⁰ + TreeRec ⊆ V⁰ + BFV) ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹ ⊆ U¹₂ ⊆ V¹₂`,
     the uniform complexity tower `AC⁰ ⊊ TC⁰ ⊆ U-ALOGTIME = U-NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`,
     exact witnessing at every level, and bounded reverse-mathematics collapse transfers.

## Scope & Uniformity Notes

Non-uniform `InNC1` contains arbitrary undecidable tally languages, whereas `VNC¹` characterizes
the uniform class `InUniformNC1 = InUniformAlogtime` (`U_{E*}-NC¹`). All theorems rely solely on
Lean's standard axioms (`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.CookMoriokaVNC1

open PNP.OracleCircuit (Word lookup)
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.SecondOrderBoundedArith
open PNP.VLVNLSecondOrder
open PNP.ThresholdAndNaturalProofsFrontier (InTC0)
open PNP.ModularBoundedArith hiding numConst numConst_evalLen
open PNP.ModularCountingPrinciplesCore (UniformCountSpec countCNF)
open PNP.ModularFregeCore (ac0ModPFregeSystem)
open PNP.AC0ModPFregeCountingSeparations
open PNP.CompositeModularFregeAndV0m
open PNP.PigeonholeTreeResolution (phpCNF)
open PNP.AC0FregePHPLowerBound (v0_cannot_prove_php)
open PNP.BussFregePHP (FregeRefutation PSimulates pkFregeSystem
  buss_frege_php_poly_proof frege_strictly_stronger_than_ac0_frege)
open PNP.AlogtimeAndBFVP
open PNP.FormulaEvalAndNC1Atlas

/-! ## Section 1: Cook–Morioka `VNC¹ ↔ NC¹ / ALOGTIME` Witnessing & Converse `TreeRec` Definability -/

/-- **Cook–Morioka `VNC¹ → NC¹ / ALOGTIME` `Σ^B_1` Witnessing (`vnc1_sigmaB1_witnessed_by_nc1`):**
Every closed `Σ^B_1` string-existence theorem `VNC1Proof [] [] [.bExStr 1 lenTerm φ]` is witnessed
by a multi-bit function `G : Word → Word` that is `NC1Witnessable` (`O(log n)`-depth polynomial-size
bounded-fan-in formulas), whose projected bit languages lie in `InNC1`, `InAlogtime`,
`InRATMAlogtime`, and `InLogDepthCircuit`, and satisfies `φ(x, G(x))` on every input `x`. -/
theorem vnc1_sigmaB1_witnessed_by_nc1 (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : VNC1Proof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      NC1Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
      (∀ idxFn : Nat → Nat,
        let L : Word → Bool := fun x => lookup (G x) (idxFn x.length)
        InNC1 L ∧ InAlogtime L ∧ InRATMAlogtime L ∧ InLogDepthCircuit L) ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true := by
  obtain ⟨G, hNC1, hsat⟩ := vnc1_sigmaB1_witnessing_in_nc1 lenTerm φ π
  refine ⟨G, hNC1, fun idxFn => ?_, hsat⟩
  have hL_nc1 : InNC1 (fun x => lookup (G x) (idxFn x.length)) :=
    nc1Witnessable_lookup_inNC1 hNC1
  have hL_alog : InAlogtime (fun x => lookup (G x) (idxFn x.length)) :=
    (inAlogtime_iff_inNC1 _).mpr hL_nc1
  have hL_ratm : InRATMAlogtime (fun x => lookup (G x) (idxFn x.length)) :=
    (ratm_iff_altTree _).mpr hL_alog
  have hL_logd : InLogDepthCircuit (fun x => lookup (G x) (idxFn x.length)) :=
    (inLogDepthCircuit_iff_inAlogtime _).mpr hL_alog
  exact ⟨hL_nc1, hL_alog, hL_ratm, hL_logd⟩

/-- **Cook–Morioka `VNC¹` (`V⁰ + TreeRec`) `Σ^B_1` Witnessing
(`vnc1TreeRec_sigmaB1_witnessed_by_nc1`):**
Every closed `Σ^B_1` theorem of `VNC1TreeRecProof` is witnessed by an `NC1Witnessable` function
whose projected bit languages lie in `InNC1`, `InAlogtime`, `InRATMAlogtime`, and
`InLogDepthCircuit`. -/
theorem vnc1TreeRec_sigmaB1_witnessed_by_nc1 (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : VNC1TreeRecProof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      NC1Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
      (∀ idxFn : Nat → Nat,
        let L : Word → Bool := fun x => lookup (G x) (idxFn x.length)
        InNC1 L ∧ InAlogtime L ∧ InRATMAlogtime L ∧ InLogDepthCircuit L) ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true :=
  vnc1_sigmaB1_witnessed_by_nc1 lenTerm φ (vnc1TreeRec_to_vnc1 π)

/-- Closed `Σ^B_1` provable Boolean language definability inside Cook–Morioka's `V⁰ + TreeRec`
calculus (`VNC1TreeRecProof`). -/
def ProvablyDefinesLangTreeRec (L : Word → Bool) : Prop :=
  ∃ (lenTerm outTerm : NumTerm) (φ : SigmaB0Form),
    lenTerm.maxVar = 0 ∧ (∀ U, U ≠ 0 → lenTerm.hasStrVar U = false) ∧
    outTerm.maxVar = 0 ∧ (∀ U, U ≠ 0 → outTerm.hasStrVar U = false) ∧
    Nonempty (VNC1TreeRecProof [] [] [.bExStr 1 lenTerm φ]) ∧
    ∀ (x y : Word), y.length = lenTerm.eval (fun _ => 0) (singleStr x) →
      satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) φ = true →
      lookup y (outTerm.eval (fun _ => 0) (singleStr x)) = L x

/-- Every language provably `Σ^B_1`-defined in `VNC1TreeRecProof` is provably `Σ^B_1`-defined in
`VNC1Proof`. -/
theorem provablyDefinesLangTreeRec_to_vnc1 {L : Word → Bool} (h : ProvablyDefinesLangTreeRec L) :
    ProvablyDefinesLang .vnc1 L := by
  obtain ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, ⟨π⟩, hcorr⟩ := h
  exact ⟨lenTerm, outTerm, φ, hlm, hls, hom, hos, ⟨vnc1TreeRec_to_vnc1 π⟩, hcorr⟩

/-- Every language provably `Σ^B_1`-defined in `VNC¹` lies in `InNC1`. -/
theorem vnc1_defines_implies_inNC1 {L : Word → Bool} (h : ProvablyDefinesLang .vnc1 L) :
    InNC1 L := by
  obtain ⟨lenTerm, outTerm, φ, _, _, _, _, ⟨π⟩, hcorr⟩ := h
  obtain ⟨G, hNC1, _, hsat⟩ := vnc1_sigmaB1_witnessed_by_nc1 lenTerm φ π
  obtain ⟨c, d, A, k, F, hwf, hdep, hsz, hev⟩ :=
    nc1Witnessable_lookup_inNC1 (idxFn := fun n => outTerm.evalLen (fun _ => 0) (singleLen n)) hNC1
  refine ⟨c, d, A, k, F, hwf, hdep, hsz, fun n x hx => ?_⟩
  rw [hev n x hx]
  have hlen : (G x).length = lenTerm.eval (fun _ => 0) (singleStr x) := by
    rw [hNC1.1 x]; dsimp only [NumTerm.eval]; rw [singleStr_len]
  have hout : outTerm.evalLen (fun _ => 0) (singleLen x.length) =
      outTerm.eval (fun _ => 0) (singleStr x) := by
    dsimp only [NumTerm.eval]; rw [singleStr_len]
  dsimp only
  rw [hout, hcorr x (G x) hlen (hsat x)]

/-- **Exact Characterization of `VNC¹`-Provably-Definable Languages:**
A Boolean language `L` is `Σ^B_1`-definable in `VNC¹` iff `L ∈ InUniformNC1` iff
`L ∈ InUniformAlogtime`; and every `VNC1TreeRecProof`-definable language lies in all of
`InUniformNC1`, `InUniformAlogtime`, `InNC1`, `InAlogtime`, `InRATMAlogtime`, and
`InLogDepthCircuit`. -/
theorem provablyDefinesLang_vnc1_iff_uniform_nc1_and_alogtime (L : Word → Bool) :
    (ProvablyDefinesLang .vnc1 L ↔ InUniformNC1 L) ∧
    (ProvablyDefinesLang .vnc1 L ↔ InUniformAlogtime L) ∧
    (ProvablyDefinesLangTreeRec L →
      ProvablyDefinesLang .vnc1 L ∧ InUniformNC1 L ∧ InUniformAlogtime L ∧
      InNC1 L ∧ InAlogtime L ∧ InRATMAlogtime L ∧ InLogDepthCircuit L) := by
  have hiff1 : ProvablyDefinesLang .vnc1 L ↔ InUniformNC1 L :=
    ⟨fun h => ⟨vnc1_defines_implies_inNC1 h, h⟩, fun h => h.2⟩
  have hiff2 : ProvablyDefinesLang .vnc1 L ↔ InUniformAlogtime L :=
    hiff1.trans (alogtime_iff_uniform_nc1 L).symm
  refine ⟨hiff1, hiff2, fun htr => ?_⟩
  have hv := provablyDefinesLangTreeRec_to_vnc1 htr
  have hu := hiff1.mp hv
  have ha := hiff2.mp hv
  have hnc1 := hu.1
  have halog := (inAlogtime_iff_inNC1 L).mpr hnc1
  exact ⟨hv, hu, ha, hnc1, halog, (ratm_iff_altTree L).mpr halog,
    (inLogDepthCircuit_iff_inAlogtime L).mpr halog⟩

/-- Language reading output bit `outTerm(|X₀|)` from the unique balanced-tree evaluation trace
`evalTreeRecSpec spec` on input `X₀`. -/
def treeRecBitLang (spec : TreeRecSpec) (outTerm : NumTerm) (x : Word) : Bool :=
  lookup (evalTreeRecSpec spec (fun _ => 0) (singleStr x))
    (outTerm.eval (fun _ => 0) (singleStr x))

/-- Language computed at the root node `1` of a `Σ^B_0`-specified balanced binary tree
(`TreeRecSpec`) on input `X₀`. -/
def treeRecRootLang (spec : TreeRecSpec) (x : Word) : Bool :=
  lookup (evalTreeRecSpec spec (fun _ => 0) (singleStr x)) 1

/-- Uniform `Σ^B_0`-presented `NC¹` language class (`U_{E*}-NC¹` via balanced binary trees):
languages computed at root `1` of a closed polynomial-size `TreeRecSpec` over input `X₀`. -/
def InSigmaB0UniformNC1 (L : Word → Bool) : Prop :=
  ∃ spec : TreeRecSpec,
    spec.aTerm.maxVar = 0 ∧
    (∀ U, U ≠ 0 → spec.aTerm.hasStrVar U = false) ∧
    spec.hasStrVar 1 = false ∧
    ∀ x : Word, treeRecRootLang spec x = L x

/-- **Converse `TreeRec` Definability for Arbitrary Output Bits
(`treeRecBitLang_definable_in_vnc1`):**
For every closed `TreeRecSpec` and closed output position `outTerm`, `treeRecBitLang spec outTerm`
is `Σ^B_1`-definable in both `VNC1TreeRecProof` and `VNC1Proof`, and therefore belongs to
`InUniformNC1`, `InUniformAlogtime`, `InNC1`, `InAlogtime`, `InRATMAlogtime`, and
`InLogDepthCircuit`. -/
theorem treeRecBitLang_definable_in_vnc1 (spec : TreeRecSpec) (outTerm : NumTerm)
    (haVar : spec.aTerm.maxVar = 0)
    (haStr : ∀ U, U ≠ 0 → spec.aTerm.hasStrVar U = false)
    (h1 : spec.hasStrVar 1 = false)
    (hoVar : outTerm.maxVar = 0)
    (hoStr : ∀ U, U ≠ 0 → outTerm.hasStrVar U = false)
    (hpos : ∀ x : Word, 1 ≤ outTerm.eval (fun _ => 0) (singleStr x)) :
    ProvablyDefinesLangTreeRec (treeRecBitLang spec outTerm) ∧
    ProvablyDefinesLang .vnc1 (treeRecBitLang spec outTerm) ∧
    InUniformNC1 (treeRecBitLang spec outTerm) ∧
    InUniformAlogtime (treeRecBitLang spec outTerm) ∧
    InNC1 (treeRecBitLang spec outTerm) ∧
    InAlogtime (treeRecBitLang spec outTerm) ∧
    InRATMAlogtime (treeRecBitLang spec outTerm) ∧
    InLogDepthCircuit (treeRecBitLang spec outTerm) := by
  have htr : ProvablyDefinesLangTreeRec (treeRecBitLang spec outTerm) := by
    refine ⟨spec.lenTerm, outTerm, treeRecForm spec 1, ?_, ?_, hoVar, hoStr,
      ⟨.treeRecAx spec 1 h1⟩, fun x y hylen hsat => ?_⟩
    · dsimp only [TreeRecSpec.lenTerm, NumTerm.maxVar]; omega
    · intro U hU
      dsimp only [TreeRecSpec.lenTerm, NumTerm.hasStrVar]
      rw [haStr U hU]; rfl
    · let ρ0 : Nat → Nat := fun _ => 0
      let σ0 : Nat → Word := singleStr x
      let a := spec.aTerm.eval ρ0 σ0
      have hylen' : y.length = 2 * a := by
        simpa [TreeRecSpec.lenTerm, NumTerm.eval, NumTerm.evalLen, a, Nat.two_mul] using hylen
      have htrY : IsTreeEvalTrace a (spec.leafVal ρ0 σ0) (spec.gateFn ρ0 σ0) (lookup y) :=
        (treeRecForm_matches_isTreeEvalTrace spec 1 h1 ρ0 σ0 y).mp hsat
      have htrE : IsTreeEvalTrace a (spec.leafVal ρ0 σ0) (spec.gateFn ρ0 σ0)
          (lookup (evalTreeRecSpec spec ρ0 σ0)) :=
        (treeRecForm_matches_isTreeEvalTrace spec 1 h1 ρ0 σ0
          (evalTreeRecSpec spec ρ0 σ0)).mp (sat_treeRecForm_evalTreeRecSpec spec 1 h1 ρ0 σ0)
      let idx := outTerm.eval ρ0 σ0
      dsimp only [treeRecBitLang]
      change lookup y idx = lookup (evalTreeRecSpec spec ρ0 σ0) idx
      by_cases hlt : idx < 2 * a
      · exact treeEvalTrace_unique a (spec.leafVal ρ0 σ0) (spec.gateFn ρ0 σ0)
          htrY htrE idx (hpos x) hlt
      · have hyge : y.length ≤ idx := by omega
        have hege : (evalTreeRecSpec spec ρ0 σ0).length ≤ idx := by
          dsimp only [evalTreeRecSpec, evalTreeRecWord]
          rw [List.length_map, List.length_range]; omega
        dsimp only [lookup]
        rw [List.getElem?_eq_none hyge, List.getElem?_eq_none hege]
  exact ⟨htr, (provablyDefinesLang_vnc1_iff_uniform_nc1_and_alogtime _).2.2 htr⟩

/-- **Converse `TreeRec` Definability (`uniform_treeRec_definable_in_vnc1`):**
Every `Σ^B_0`-uniform `NC¹` language (`InSigmaB0UniformNC1 L`) is `Σ^B_1`-definable in both
`VNC1TreeRecProof` and `VNC1Proof`, and hence belongs to `InUniformNC1`, `InUniformAlogtime`,
`InNC1`, `InAlogtime`, `InRATMAlogtime`, and `InLogDepthCircuit`. -/
theorem uniform_treeRec_definable_in_vnc1 {L : Word → Bool} (hL : InSigmaB0UniformNC1 L) :
    ProvablyDefinesLangTreeRec L ∧
    ProvablyDefinesLang .vnc1 L ∧
    InUniformNC1 L ∧
    InUniformAlogtime L ∧
    InNC1 L ∧
    InAlogtime L ∧
    InRATMAlogtime L ∧
    InLogDepthCircuit L := by
  obtain ⟨spec, haVar, haStr, h1, hEq⟩ := hL
  have hfun : treeRecBitLang spec .one = L := by
    funext x
    have : treeRecBitLang spec .one x = treeRecRootLang spec x := rfl
    rw [this, hEq x]
  rw [← hfun]
  exact treeRecBitLang_definable_in_vnc1 spec .one haVar haStr h1 rfl (fun _ _ => rfl)
    (fun _ => Nat.le_refl 1)

/-- **Multi-Bit `TreeRec` Function Witnessing and Provable Definability
(`uniform_treeRec_fn_witnessed_and_definable`):**
For every closed `TreeRecSpec`, the full `2 · a(|X₀|)`-bit evaluation trace
`G(x) = evalTreeRecSpec spec 0 (singleStr x)` is provably total in both `VNC1TreeRecProof` and
`VNC1Proof`, uniquely satisfies `treeRecForm spec 1`, and is `NC1Witnessable`. -/
theorem uniform_treeRec_fn_witnessed_and_definable (spec : TreeRecSpec)
    (h1 : spec.hasStrVar 1 = false) :
    let G : Word → Word := fun x => evalTreeRecSpec spec (fun _ => 0) (singleStr x)
    Nonempty (VNC1TreeRecProof [] [] [.bExStr 1 spec.lenTerm (treeRecForm spec 1)]) ∧
    Nonempty (VNC1Proof [] [] [.bExStr 1 spec.lenTerm (treeRecForm spec 1)]) ∧
    NC1Witnessable G (fun n => spec.lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
    (∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x))
      (treeRecForm spec 1) = true) := by
  intro G
  have hπtr : VNC1TreeRecProof [] [] [.bExStr 1 spec.lenTerm (treeRecForm spec 1)] :=
    .treeRecAx spec 1 h1
  have hπv : VNC1Proof [] [] [.bExStr 1 spec.lenTerm (treeRecForm spec 1)] :=
    vnc1_derives_treeRec spec 1 h1
  obtain ⟨G', hNC1', _, hsat'⟩ := vnc1_sigmaB1_witnessed_by_nc1 spec.lenTerm (treeRecForm spec 1) hπv
  obtain ⟨_, c, d, A, k, F, hF⟩ := hNC1'
  have hG_nc1 : NC1Witnessable G (fun n => spec.lenTerm.evalLen (fun _ => 0) (singleLen n)) := by
    refine ⟨fun x => ?_, c, d, A + 1, k, fun n i => if i = 0 then .const false else F n i,
      fun n i hi => ?_⟩
    · dsimp only [G, evalTreeRecSpec, evalTreeRecWord, TreeRecSpec.lenTerm, NumTerm.evalLen]
      rw [List.length_map, List.length_range]
      have haeq : spec.aTerm.eval (fun _ => 0) (singleStr x) =
          spec.aTerm.evalLen (fun _ => 0) (singleLen x.length) := by
        dsimp only [NumTerm.eval]; rw [singleStr_len]
      rw [haeq, Nat.two_mul]
    · have hp : 1 ≤ (n + 2) ^ k := Nat.pow_pos (by omega)
      dsimp only
      split_ifs with hi0
      · subst hi0
        refine ⟨rfl, Nat.zero_le _, by simp only [NC1Formula.size, Nat.add_mul, Nat.one_mul]; omega,
          fun x hx => ?_⟩
        dsimp only [NC1Formula.eval, G, evalTreeRecSpec, evalTreeRecWord]
        have hlen : (evalTreeRecWord (spec.aTerm.eval (fun _ => 0) (singleStr x))
            (spec.leafVal (fun _ => 0) (singleStr x))
            (spec.gateFn (fun _ => 0) (singleStr x))).length =
            spec.lenTerm.evalLen (fun _ => 0) (singleLen n) := by
          rw [evalTreeRecWord, List.length_map, List.length_range]
          have haeq : spec.aTerm.eval (fun _ => 0) (singleStr x) =
              spec.aTerm.evalLen (fun _ => 0) (singleLen n) := by
            dsimp only [NumTerm.eval]; rw [singleStr_len, hx]
          dsimp only [TreeRecSpec.lenTerm, NumTerm.evalLen]; rw [haeq, Nat.two_mul]
        dsimp only [evalTreeRecWord, lookup]
        have hpos0 : 0 < 2 * spec.aTerm.eval (fun _ => 0) (singleStr x) := by
          dsimp only [evalTreeRecWord] at hlen
          rw [List.length_map, List.length_range] at hlen
          dsimp only at hi
          omega
        rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hpos0),
          Option.getD_some, List.getElem_map, List.getElem_range]
        dsimp only [evalTreeRecTrace]
        cases h2a : 2 * spec.aTerm.eval (fun _ => 0) (singleStr x) with
        | zero => omega
        | succ m => simp [evalTreeRecNode]; omega
      · have hFi := hF n i hi
        refine ⟨hFi.1, hFi.2.1,
          Nat.le_trans hFi.2.2.1 (by rw [Nat.add_mul, Nat.one_mul]; omega), fun x hx => ?_⟩
        rw [hFi.2.2.2 x hx]
        let ρ0 : Nat → Nat := fun _ => 0
        let σ0 : Nat → Word := singleStr x
        let a := spec.aTerm.eval ρ0 σ0
        have haeq : spec.lenTerm.evalLen ρ0 (singleLen n) = 2 * a := by
          dsimp only [TreeRecSpec.lenTerm, NumTerm.evalLen, a, NumTerm.eval]
          rw [singleStr_len, hx, Nat.two_mul]
        have htrG : IsTreeEvalTrace a (spec.leafVal ρ0 σ0) (spec.gateFn ρ0 σ0) (lookup (G x)) :=
          (treeRecForm_matches_isTreeEvalTrace spec 1 h1 ρ0 σ0 (G x)).mp
            (sat_treeRecForm_evalTreeRecSpec spec 1 h1 ρ0 σ0)
        have htrG' : IsTreeEvalTrace a (spec.leafVal ρ0 σ0) (spec.gateFn ρ0 σ0) (lookup (G' x)) :=
          (treeRecForm_matches_isTreeEvalTrace spec 1 h1 ρ0 σ0 (G' x)).mp (hsat' x)
        have hi2a : i < 2 * a := by
          dsimp only at hi
          change i < spec.lenTerm.evalLen ρ0 (singleLen n) at hi
          omega
        exact treeEvalTrace_unique a (spec.leafVal ρ0 σ0) (spec.gateFn ρ0 σ0)
          htrG' htrG i (by omega) hi2a
  exact ⟨⟨hπtr⟩, ⟨hπv⟩, hG_nc1, fun x =>
    sat_treeRecForm_evalTreeRecSpec spec 1 h1 (fun _ => 0) (singleStr x)⟩

/-- **`VNC¹` Provability of `BFVP` / `MFV` and Unconditional `NC¹`-Completeness of `bfvpWord`:**
Combines syntactic `VNC1TreeRecProof` / `VNC1Proof` proofs of balanced Boolean formula evaluation
(`BFVP`) and monotone balanced formula evaluation (`MFV`) with `bfvp_is_nc1_complete`. -/
theorem vnc1_bfvp_and_nc1_completeness :
    (∀ (L O0 O1 Z : Nat) (aTerm : NumTerm),
      Z ≠ L → Z ≠ O0 → Z ≠ O1 → aTerm.hasStrVar Z = false →
      Nonempty (VNC1TreeRecProof [] []
        [.bExStr Z (.add aTerm aTerm) (treeRecForm (bfvpTreeRecSpec L O0 O1 aTerm) Z)]) ∧
      Nonempty (VNC1Proof [] []
        [.bExStr Z (.add aTerm aTerm) (treeRecForm (bfvpTreeRecSpec L O0 O1 aTerm) Z)])) ∧
    (∀ (X G Z : Nat) (aTerm : NumTerm),
      Z ≠ X → Z ≠ G → aTerm.hasStrVar Z = false →
      Nonempty (VNC1TreeRecProof [] []
        [.bExStr Z (.add aTerm aTerm) (treeRecForm (mfvTreeRecSpec X G aTerm) Z)])) ∧
    (InAlogtime bfvpWord ∧ InNC1 bfvpWord ∧
      (∀ L : Word → Bool, InAlogtime L → ProjReduces L bfvpWord) ∧
      (∀ L : Word → Bool, InNC1 L → ProjReduces L bfvpWord) ∧
      (∀ L : Word → Bool, InNC1 L ↔ ProjReduces L bfvpWord) ∧
      (∀ L : Word → Bool, InNC1 L ↔ NC1Reduces L bfvpWord)) :=
  ⟨fun L O0 O1 Z aTerm hZL hZ0 hZ1 hZa =>
     ⟨⟨vnc1TreeRec_proves_bfvp L O0 O1 Z aTerm hZL hZ0 hZ1 hZa⟩,
      ⟨vnc1_proves_bfvp L O0 O1 Z aTerm hZL hZ0 hZ1 hZa⟩⟩,
   fun X G Z aTerm hZX hZG hZa => ⟨vnc1TreeRec_proves_mfv X G Z aTerm hZX hZG hZa⟩,
   bfvp_is_nc1_complete⟩

/-! ## Section 2: `VNC¹` Provability of `PHP`, `Count_q`, `Majority`, `Parity`, & Separations -/

/-- Majority Boolean language `majWord x = true ↔ |x| ≤ 2 * countOnes(x)`. -/
def majWord (x : Word) : Bool :=
  decide (x.length ≤ 2 * countOnesPrefix x x.length)

/-- `majWord` is provably `Σ^B_1`-defined in both `VTC⁰` and `VNC¹`, and hence lies in
`InUniformTC0`, `InUniformNC1`, and `InUniformAlogtime`. -/
theorem majWord_in_uniform_tc0_and_nc1 :
    ProvablyDefinesLang .vtc0 majWord ∧
    ProvablyDefinesLang .vnc1 majWord ∧
    InUniformTC0 majWord ∧
    InUniformNC1 majWord ∧
    InUniformAlogtime majWord := by
  have hdefTC0 : ProvablyDefinesLang .vtc0 majWord := by
    refine ⟨majLenTerm, majDecBitIdx, isMajorityWitnessForm,
      rfl, fun U hU => by
        dsimp only [majLenTerm, majNTerm, majWTerm, NumTerm.hasStrVar]
        simp [Ne.symm hU],
      rfl, fun U hU => by
        dsimp only [majDecBitIdx, majNTerm, majWTerm, NumTerm.hasStrVar]
        simp [Ne.symm hU],
      ⟨vtc0_proves_majority⟩, fun x y _ hsat => ?_⟩
    have hev : majDecBitIdx.eval (fun _ => 0) (singleStr x) =
        2 * (x.length + 1) * (x.length + 2) := by
      dsimp only [majDecBitIdx, majNTerm, majWTerm, NumTerm.eval, NumTerm.evalLen, singleStr]
      simp only [↓reduceIte]
      have h1 : (x.length + 1) + (x.length + 1) = 2 * (x.length + 1) := by omega
      have h2 : x.length + (1 + 1) = x.length + 2 := rfl
      rw [h1, h2]
    rw [hev]
    exact isMajorityWitnessForm_bit_eq x y hsat
  have hdefNC1 : ProvablyDefinesLang .vnc1 majWord := by
    obtain ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨π⟩, hcorr⟩ := hdefTC0
    exact ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨vtc0_to_vnc1 π⟩, hcorr⟩
  have hTC0 : InTC0 majWord := by
    obtain ⟨G, hG, hsat⟩ := vtc0_sigmaB1_witnessing_in_tc0 majLenTerm isMajorityWitnessForm
      vtc0_proves_majority
    obtain ⟨d, A, k, C, hwf, hvc, hdep, hsz, hwt, hev⟩ :=
      tc0Witnessable_lookup_inTC0 (idxFn := fun n => majDecBitIdx.evalLen (fun _ => 0) (singleLen n))
        hG
    refine ⟨d, A, k, C, hwf, hvc, hdep, hsz, hwt, fun n x hx => ?_⟩
    rw [hev n x hx]
    have hidx : majDecBitIdx.evalLen (fun _ => 0) (singleLen x.length) =
        2 * (x.length + 1) * (x.length + 2) := by
      dsimp only [majDecBitIdx, majNTerm, majWTerm, NumTerm.evalLen, singleLen]
      simp only [↓reduceIte]
      have h1 : (x.length + 1) + (x.length + 1) = 2 * (x.length + 1) := by omega
      have h2 : x.length + (1 + 1) = x.length + 2 := rfl
      rw [h1, h2]
    dsimp only
    rw [hidx]
    exact isMajorityWitnessForm_bit_eq x (G x) (hsat x)
  have huNC1 : InUniformNC1 majWord :=
    (provablyDefinesLang_vnc1_iff_uniform_nc1_and_alogtime majWord).1.mp hdefNC1
  have huAlog : InUniformAlogtime majWord :=
    (provablyDefinesLang_vnc1_iff_uniform_nc1_and_alogtime majWord).2.1.mp hdefNC1
  exact ⟨hdefTC0, hdefNC1, ⟨hTC0, hdefTC0⟩, huNC1, huAlog⟩

/-- Pure `Σ^B_0` predicate testing `countOnes(X₀) ≡ 0 (mod q)` directly against the binary
`NUMONES` and counter tables stored inside an `isMajorityWitnessForm` witness string `X₁`. -/
def modQCountBitForm (q : Nat) : SigmaB0Form :=
  .bEx 7 (.add majNTerm .one)
    (.and (.le (.mul (.var 7) (numConst q)) majNTerm)
      (binEqForm (rowBV 1 majNTerm majWTerm)
        (rowBV 1 (.add (.add majNTerm .one) (.mul (.var 7) (numConst q))) majWTerm)
        majWTerm))

/-- Pure `Σ^B_0` running-prefix modular counting predicate testing `countOnes(X₀[0..i]) ≡ 0 (mod q)`
(for free position variable `8`, `0 ≤ i < |X₀|`) against an `isMajorityWitnessForm` witness `X₁`. -/
def modQPrefixBitForm (q : Nat) : SigmaB0Form :=
  .bEx 7 (.add majNTerm .one)
    (.and (.le (.mul (.var 7) (numConst q)) majNTerm)
      (binEqForm (rowBV 1 (.add (.var 8) .one) majWTerm)
        (rowBV 1 (.add (.add majNTerm .one) (.mul (.var 7) (numConst q))) majWTerm)
        majWTerm))

private theorem evalNat_eq_of_bits_eq2_cm (A B : BitVecForm) (ρ₁ ρ₂ : Nat → Nat)
    (σ : Nat → Word) (w : Nat)
    (h : ∀ k < w, A.evalBit ρ₁ σ k = B.evalBit ρ₂ σ k) :
    A.evalNat ρ₁ σ w = B.evalNat ρ₂ σ w := by
  induction w with
  | zero => rfl
  | succ w ih =>
      dsimp only [BitVecForm.evalNat]
      rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h w (Nat.lt_succ_self w)]

private theorem evalNat_lt_pow2_cm (A : BitVecForm) (ρ : Nat → Nat) (σ : Nat → Word) (w : Nat) :
    A.evalNat ρ σ w < 2 ^ w := by
  induction w with
  | zero => exact Nat.zero_lt_one
  | succ w ih =>
      dsimp only [BitVecForm.evalNat]
      rw [Nat.pow_succ]
      cases A.evalBit ρ σ w <;> simp <;> omega

private theorem majTable_rows_evalNat (x y : Word)
    (hsat : satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) isMajorityWitnessForm = true) :
    let ρ0 : Nat → Nat := fun _ => 0
    let σ : Nat → Word := updateEnv (singleStr x) 1 y
    let n := x.length
    let w := n + 2
    (∀ i ≤ n, (rowBV 1 (numConst i) majWTerm).evalNat ρ0 σ w = countOnesPrefix x i) ∧
    (∀ r ≤ n, (rowBV 1 (.add (.add majNTerm .one) (numConst r)) majWTerm).evalNat ρ0 σ w = r) := by
  intro ρ0 σ n w
  have hlen0 : (σ 0).length = n := by simp [σ, singleStr, n]
  have hw_eval : majWTerm.eval ρ0 σ = w := by simp [NumTerm.eval, NumTerm.evalLen, hlen0, w]
  have hn_eval : majNTerm.eval ρ0 σ = n := by simp [NumTerm.eval, NumTerm.evalLen, hlen0]
  have hpow2 : n + 1 < 2 ^ w := by
    have hpow1 : ∀ k, k < 2 ^ (k + 1) := fun k => by
      induction k with
      | zero => decide
      | succ k ih => rw [Nat.pow_succ]; omega
    have h1 := hpow1 n
    dsimp only [w]; rw [Nat.pow_succ]; omega
  dsimp only [isMajorityWitnessForm] at hsat
  simp only [satSigmaB0, Bool.and_eq_true, satSigmaB0_iff, beq_iff_eq] at hsat
  obtain ⟨hnum, ⟨hbaseN, hstepN⟩, _⟩ := hsat
  constructor
  · intro i hi
    have hrow := numOnesForm_row_evalNat 0 1 majNTerm majWTerm ρ0 σ hnum i (by rw [hn_eval]; exact hi)
    rw [hw_eval, show σ 0 = x by simp [σ, singleStr]] at hrow
    rw [hrow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (countOnesPrefix_le x i) (by omega))
  · intro r
    induction r with
    | zero =>
        intro _
        have hbits := (sat_binEqForm_iff (rowBV 1 (.add majNTerm .one) majWTerm)
          zeroBV majWTerm ρ0 σ).mp hbaseN
        rw [hw_eval] at hbits
        have heq1 : (rowBV 1 (.add (.add majNTerm .one) .zero) majWTerm).evalNat ρ0 σ w =
            (rowBV 1 (.add majNTerm .one) majWTerm).evalNat ρ0 σ w :=
          evalNat_eq_of_bits_eq _ _ ρ0 σ w fun k _ => by
            dsimp only [rowBV, NumTerm.eval, NumTerm.evalLen]
        have heq2 := evalNat_eq_of_bits_eq _ _ ρ0 σ w hbits
        have hz : ∀ m, zeroBV.evalNat ρ0 σ m = 0 := fun m => by
          induction m with
          | zero => rfl
          | succ m ih => dsimp only [BitVecForm.evalNat]; rw [ih]; rfl
        dsimp only [numConst]; rw [heq1, heq2, hz w]
    | succ r ih =>
        intro hr
        simp only [List.all_eq_true, List.mem_range] at hstepN
        have hst := hstepN r (by rw [hn_eval]; omega)
        let ρr := updateEnv ρ0 3 r
        have hsucc := (sat_binSuccForm_iff
          (rowBV 1 (.add (.add majNTerm .one) (.var 3)) majWTerm)
          (rowBV 1 (.add (.add majNTerm .one) (.add (.var 3) .one)) majWTerm)
          majWTerm ρr σ).mp hst
        have hwr : majWTerm.eval ρr σ = w := by simp [NumTerm.eval, NumTerm.evalLen, hlen0, w]
        rw [hwr] at hsucc
        have heqL : (rowBV 1 (.add (.add majNTerm .one) (.var 3)) majWTerm).evalNat ρr σ w =
            (rowBV 1 (.add (.add majNTerm .one) (numConst r)) majWTerm).evalNat ρ0 σ w :=
          evalNat_eq_of_bits_eq2_cm _ _ ρr ρ0 σ w fun k _ => by
            dsimp only [rowBV, majNTerm, majWTerm, ρr, NumTerm.eval, NumTerm.evalLen]
            rw [updateEnv_same, numConst_evalLen]
        have heqR : (rowBV 1 (.add (.add majNTerm .one) (.add (.var 3) .one)) majWTerm).evalNat
              ρr σ w =
            (rowBV 1 (.add (.add majNTerm .one) (numConst (r + 1))) majWTerm).evalNat ρ0 σ w :=
          evalNat_eq_of_bits_eq2_cm _ _ ρr ρ0 σ w fun k _ => by
            dsimp only [rowBV, majNTerm, majWTerm, ρr, NumTerm.eval, NumTerm.evalLen]
            rw [updateEnv_same, numConst_evalLen]
        rw [heqL, heqR, ih (by omega)] at hsucc
        rw [hsucc]
        exact Nat.mod_eq_of_lt (by omega)

private theorem evalNat_inj_of_bits (A B : BitVecForm) (ρ : Nat → Nat) (σ : Nat → Word) (w : Nat) :
    (∀ k < w, A.evalBit ρ σ k = B.evalBit ρ σ k) ↔ A.evalNat ρ σ w = B.evalNat ρ σ w := by
  constructor
  · exact evalNat_eq_of_bits_eq A B ρ σ w
  · induction w with
    | zero => intro _ k hk; exact absurd hk (Nat.not_lt_zero _)
    | succ w ih =>
        intro heq k hk
        dsimp only [BitVecForm.evalNat] at heq
        have hltA : A.evalNat ρ σ w < 2 ^ w := evalNat_lt_pow2_cm A ρ σ w
        have hltB : B.evalNat ρ σ w < 2 ^ w := evalNat_lt_pow2_cm B ρ σ w
        have hbit : A.evalBit ρ σ w = B.evalBit ρ σ w := by
          cases hA : A.evalBit ρ σ w <;> cases hB : B.evalBit ρ σ w
          · rfl
          · rw [hA, hB] at heq; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
            omega
          · rw [hA, hB] at heq; simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at heq
            omega
          · rfl
        have hlo : A.evalNat ρ σ w = B.evalNat ρ σ w := by
          rw [hbit] at heq; cases B.evalBit ρ σ w <;> simp at heq <;> omega
        by_cases hkw : k = w
        · subst hkw; exact hbit
        · exact ih hlo k (by omega)

/-- Exact semantic correctness of `modQCountBitForm q`: on any witness `y` satisfying
`isMajorityWitnessForm` for input `x`, `modQCountBitForm q` evaluates to
`decide (countOnesPrefix x x.length % q = 0)` for every `q ≥ 1`. -/
theorem sat_modQCountBitForm (q : Nat) (hq : 1 ≤ q) (x y : Word)
    (hsat : satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) isMajorityWitnessForm = true) :
    satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) (modQCountBitForm q) =
      decide (countOnesPrefix x x.length % q = 0) := by
  let ρ0 : Nat → Nat := fun _ => 0
  let σ : Nat → Word := updateEnv (singleStr x) 1 y
  let n := x.length
  let w := n + 2
  have hlen0 : (σ 0).length = n := by simp [σ, singleStr, n]
  obtain ⟨hcnt, hnum⟩ := majTable_rows_evalNat x y hsat
  dsimp only [modQCountBitForm, satSigmaB0]
  have hbnd : (NumTerm.add majNTerm .one).eval ρ0 σ = n + 1 := by
    simp [NumTerm.eval, NumTerm.evalLen, hlen0]
  rw [hbnd]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, _, hle, hbin⟩
    have hle' : k * q ≤ n := by
      simpa [majNTerm, NumTerm.eval, NumTerm.evalLen, singleStr, updateEnv_same, numConst_evalLen, n]
        using hle
    have hbits := (sat_binEqForm_iff _ _ majWTerm (updateEnv ρ0 7 k) σ).mp hbin
    have hwk : majWTerm.eval (updateEnv ρ0 7 k) σ = w := by
      simp [NumTerm.eval, NumTerm.evalLen, hlen0, w]
    rw [hwk] at hbits
    have heqNat := evalNat_eq_of_bits_eq _ _ (updateEnv ρ0 7 k) σ w hbits
    have hL : (rowBV 1 majNTerm majWTerm).evalNat (updateEnv ρ0 7 k) σ w =
        (rowBV 1 (numConst n) majWTerm).evalNat ρ0 σ w :=
      evalNat_eq_of_bits_eq2_cm _ _ (updateEnv ρ0 7 k) ρ0 σ w fun j _ => by
        dsimp only [rowBV, majNTerm, majWTerm, NumTerm.eval, NumTerm.evalLen]
        rw [hlen0, numConst_evalLen]
    have hR : (rowBV 1 (.add (.add majNTerm .one) (.mul (.var 7) (numConst q))) majWTerm).evalNat
          (updateEnv ρ0 7 k) σ w =
        (rowBV 1 (.add (.add majNTerm .one) (numConst (k * q))) majWTerm).evalNat ρ0 σ w :=
      evalNat_eq_of_bits_eq2_cm _ _ (updateEnv ρ0 7 k) ρ0 σ w fun j _ => by
        dsimp only [rowBV, majNTerm, majWTerm, NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_same, numConst_evalLen, numConst_evalLen]
    rw [hL, hR, hcnt n (Nat.le_refl n), hnum (k * q) hle'] at heqNat
    rw [heqNat]; exact Nat.mul_mod_left k q
  · intro hmod
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hcnt_le : countOnesPrefix x n ≤ n := countOnesPrefix_le x n
    have hkq_eq : k * q = countOnesPrefix x n := by rw [Nat.mul_comm, ← hk]
    have hkq_le : k * q ≤ n := by omega
    have hk_le : k ≤ n := by
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * q := Nat.mul_le_mul_left k hq
        _ ≤ n := hkq_le
    refine ⟨k, Nat.lt_succ_of_le hk_le, ?_, ?_⟩
    · simpa [majNTerm, NumTerm.eval, NumTerm.evalLen, singleStr, updateEnv_same, numConst_evalLen, n]
        using hkq_le
    · apply (sat_binEqForm_iff _ _ majWTerm (updateEnv ρ0 7 k) σ).mpr
      have hwk : majWTerm.eval (updateEnv ρ0 7 k) σ = w := by
        simp [NumTerm.eval, NumTerm.evalLen, hlen0, w]
      rw [hwk]
      apply (evalNat_inj_of_bits _ _ (updateEnv ρ0 7 k) σ w).mpr
      have hL : (rowBV 1 majNTerm majWTerm).evalNat (updateEnv ρ0 7 k) σ w =
          (rowBV 1 (numConst n) majWTerm).evalNat ρ0 σ w :=
        evalNat_eq_of_bits_eq2_cm _ _ (updateEnv ρ0 7 k) ρ0 σ w fun j _ => by
          dsimp only [rowBV, majNTerm, majWTerm, NumTerm.eval, NumTerm.evalLen]
          rw [hlen0, numConst_evalLen]
      have hR : (rowBV 1 (.add (.add majNTerm .one) (.mul (.var 7) (numConst q))) majWTerm).evalNat
            (updateEnv ρ0 7 k) σ w =
          (rowBV 1 (.add (.add majNTerm .one) (numConst (k * q))) majWTerm).evalNat ρ0 σ w :=
        evalNat_eq_of_bits_eq2_cm _ _ (updateEnv ρ0 7 k) ρ0 σ w fun j _ => by
          dsimp only [rowBV, majNTerm, majWTerm, NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_same, numConst_evalLen, numConst_evalLen]
      rw [hL, hR, hcnt n (Nat.le_refl n), hnum (k * q) hkq_le, hkq_eq]

/-- Exact semantic correctness of `modQPrefixBitForm q`: on any witness `y` satisfying
`isMajorityWitnessForm` for input `x` and any position `i < |x|`, `modQPrefixBitForm q` evaluates
to `decide (countOnesPrefix x (i + 1) % q = 0)` for every `q ≥ 1`. -/
theorem sat_modQPrefixBitForm (q : Nat) (hq : 1 ≤ q) (x y : Word) (i : Nat) (hi : i < x.length)
    (hsat : satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) isMajorityWitnessForm = true) :
    satSigmaB0 (updateEnv (fun _ => 0) 8 i) (updateEnv (singleStr x) 1 y) (modQPrefixBitForm q) =
      decide (countOnesPrefix x (i + 1) % q = 0) := by
  let ρ0 : Nat → Nat := fun _ => 0
  let ρi : Nat → Nat := updateEnv ρ0 8 i
  let σ : Nat → Word := updateEnv (singleStr x) 1 y
  let n := x.length
  let w := n + 2
  have hlen0 : (σ 0).length = n := by simp [σ, singleStr, n]
  obtain ⟨hcnt, hnum⟩ := majTable_rows_evalNat x y hsat
  dsimp only [modQPrefixBitForm, satSigmaB0]
  have hbnd : (NumTerm.add majNTerm .one).eval ρi σ = n + 1 := by
    simp [NumTerm.eval, NumTerm.evalLen, hlen0]
  rw [hbnd]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨k, _, hle, hbin⟩
    have hle' : k * q ≤ n := by
      simpa [majNTerm, NumTerm.eval, NumTerm.evalLen, singleStr, updateEnv_same, numConst_evalLen, n]
        using hle
    have hbits := (sat_binEqForm_iff _ _ majWTerm (updateEnv ρi 7 k) σ).mp hbin
    have hwk : majWTerm.eval (updateEnv ρi 7 k) σ = w := by
      simp [NumTerm.eval, NumTerm.evalLen, hlen0, w]
    rw [hwk] at hbits
    have heqNat := evalNat_eq_of_bits_eq _ _ (updateEnv ρi 7 k) σ w hbits
    have hL : (rowBV 1 (.add (.var 8) .one) majWTerm).evalNat (updateEnv ρi 7 k) σ w =
        (rowBV 1 (numConst (i + 1)) majWTerm).evalNat ρ0 σ w :=
      evalNat_eq_of_bits_eq2_cm _ _ (updateEnv ρi 7 k) ρ0 σ w fun j _ => by
        dsimp only [rowBV, majWTerm, ρi, NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_ne _ _ (by decide : (8 : Nat) ≠ 7), updateEnv_same, numConst_evalLen]
    have hR : (rowBV 1 (.add (.add majNTerm .one) (.mul (.var 7) (numConst q))) majWTerm).evalNat
          (updateEnv ρi 7 k) σ w =
        (rowBV 1 (.add (.add majNTerm .one) (numConst (k * q))) majWTerm).evalNat ρ0 σ w :=
      evalNat_eq_of_bits_eq2_cm _ _ (updateEnv ρi 7 k) ρ0 σ w fun j _ => by
        dsimp only [rowBV, majNTerm, majWTerm, NumTerm.eval, NumTerm.evalLen]
        rw [updateEnv_same, numConst_evalLen, numConst_evalLen]
    rw [hL, hR, hcnt (i + 1) (Nat.succ_le_of_lt hi), hnum (k * q) hle'] at heqNat
    rw [heqNat]; exact Nat.mul_mod_left k q
  · intro hmod
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hcnt_le : countOnesPrefix x (i + 1) ≤ n :=
      Nat.le_trans (countOnesPrefix_le x (i + 1)) (Nat.succ_le_of_lt hi)
    have hkq_eq : k * q = countOnesPrefix x (i + 1) := by rw [Nat.mul_comm, ← hk]
    have hkq_le : k * q ≤ n := by omega
    have hk_le : k ≤ n := by
      calc k = k * 1 := (Nat.mul_one k).symm
        _ ≤ k * q := Nat.mul_le_mul_left k hq
        _ ≤ n := hkq_le
    refine ⟨k, Nat.lt_succ_of_le hk_le, ?_, ?_⟩
    · simpa [majNTerm, NumTerm.eval, NumTerm.evalLen, singleStr, updateEnv_same, numConst_evalLen, n]
        using hkq_le
    · apply (sat_binEqForm_iff _ _ majWTerm (updateEnv ρi 7 k) σ).mpr
      have hwk : majWTerm.eval (updateEnv ρi 7 k) σ = w := by
        simp [NumTerm.eval, NumTerm.evalLen, hlen0, w]
      rw [hwk]
      apply (evalNat_inj_of_bits _ _ (updateEnv ρi 7 k) σ w).mpr
      have hL : (rowBV 1 (.add (.var 8) .one) majWTerm).evalNat (updateEnv ρi 7 k) σ w =
          (rowBV 1 (numConst (i + 1)) majWTerm).evalNat ρ0 σ w :=
        evalNat_eq_of_bits_eq2_cm _ _ (updateEnv ρi 7 k) ρ0 σ w fun j _ => by
          dsimp only [rowBV, majWTerm, ρi, NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_ne _ _ (by decide : (8 : Nat) ≠ 7), updateEnv_same, numConst_evalLen]
      have hR : (rowBV 1 (.add (.add majNTerm .one) (.mul (.var 7) (numConst q))) majWTerm).evalNat
            (updateEnv ρi 7 k) σ w =
          (rowBV 1 (.add (.add majNTerm .one) (numConst (k * q))) majWTerm).evalNat ρ0 σ w :=
        evalNat_eq_of_bits_eq2_cm _ _ (updateEnv ρi 7 k) ρ0 σ w fun j _ => by
          dsimp only [rowBV, majNTerm, majWTerm, NumTerm.eval, NumTerm.evalLen]
          rw [updateEnv_same, numConst_evalLen, numConst_evalLen]
      rw [hL, hR, hcnt (i + 1) (Nat.succ_le_of_lt hi), hnum (k * q) hkq_le, hkq_eq]

private theorem modQPrefixBitForm_hasStrVar_2 (q : Nat) :
    (modQPrefixBitForm q).hasStrVar 2 = false := by
  simp [modQPrefixBitForm, binEqForm, rowBV, majNTerm, majWTerm,
    SigmaB0Form.hasStrVar, SigmaB0Form.iff, SigmaB0Form.imp, NumTerm.hasStrVar]

/-- Syntactic `VTC⁰` (`VTC0Proof`) comprehension of the running modular-`q` count string `X₂`
over the `isMajorityWitnessForm` counting table (proved unconditionally by `vtc0_proves_majority`),
for every modulus `q : Nat`. -/
def vtc0_proves_countQ_comprehension (q : Nat) :
    VTC0Proof [(1, majLenTerm)] [isMajorityWitnessForm]
      [.bExStr 2 (.len 0) (.bAll 8 (.len 0) (.iff (.mem (.var 8) 2) (modQPrefixBitForm q)))] :=
  .comp 2 (.len 0) (modQPrefixBitForm q) 8 (by decide) rfl (modQPrefixBitForm_hasStrVar_2 q)

/-- Syntactic `VNC¹` (`VNC1Proof`) comprehension of the running modular-`q` count string `X₂`
over the `isMajorityWitnessForm` counting table (proved unconditionally by `vnc1_proves_majority`),
for every modulus `q : Nat`. -/
def vnc1_proves_countQ_comprehension (q : Nat) :
    VNC1Proof [(1, majLenTerm)] [isMajorityWitnessForm]
      [.bExStr 2 (.len 0) (.bAll 8 (.len 0) (.iff (.mem (.var 8) 2) (modQPrefixBitForm q)))] :=
  vtc0_to_vnc1 (vtc0_proves_countQ_comprehension q)

/-- **`VNC¹` Provability of `PHP` and `Count_q` Matching Propositional `Frege` Collapse:**
1. `VNC¹` syntactically proves and refutes `PHP_n^{n+1}` (while `V⁰` cannot), matching Buss's
   polynomial-size `Frege` refutations of `phpCNF n` and the unconditional exponential separation
   of `Frege` from `AC⁰`-Frege;
2. `VNC¹` syntactically proves `NUMONES`, `Parity`, `Majority`, and running-prefix `Count_q`
   comprehension for every `q ≥ 1` (with exact semantic correctness), matching polynomial-size
   `TC⁰`-Frege and unrestricted `Frege` refutations of `Count_m^N` (`m ∤ N`) and `Frege`'s
   `p`-simulation of `AC⁰[m]`-Frege for all `m ≥ 1`. -/
theorem vnc1_proves_php_and_count_matching_frege :
    (Nonempty (VNC1Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
      Nonempty (VNC1Proof [] [phpSigmaB0Form] []) ∧
      IsEmpty (V0Proof [] [PNP.AC0FregePHPLowerBound.phpSigmaB0Form]) ∧
      (∀ n : Nat, ∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
      (∀ d : Nat, PSimulates pkFregeSystem (ac0PKFregeSystem d) ∧
        ¬ PSimulates (ac0PKFregeSystem d) pkFregeSystem)) ∧
    (Nonempty (VNC1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      Nonempty (VNC1Proof [] [] [.bExStr 1 majLenTerm isMajorityWitnessForm]) ∧
      (∀ q : Nat, Nonempty (VNC1Proof [(1, majLenTerm)] [isMajorityWitnessForm]
        [.bExStr 2 (.len 0) (.bAll 8 (.len 0) (.iff (.mem (.var 8) 2) (modQPrefixBitForm q)))])) ∧
      (∀ (q : Nat), 1 ≤ q → ∀ (x y : Word) (i : Nat), i < x.length →
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 y) isMajorityWitnessForm = true →
        satSigmaB0 (updateEnv (fun _ => 0) 8 i) (updateEnv (singleStr x) 1 y)
          (modQPrefixBitForm q) = decide (countOnesPrefix x (i + 1) % q = 0)) ∧
      (∀ (m : Nat) (S : UniformCountSpec m), 1 ≤ m → ¬ (m ∣ S.numV) →
        ∃ π : FregeRefutation (countCNF S),
          π.symbolSize ≤
            2 ^ 51 * 8192 * (2 ^ 38 * (56 * (S.numV + S.numE + 2) ^ 5) ^ 7 + 2) ^ 26) ∧
      (∀ (m d : Nat) (hm : 0 < m), PSimulates pkFregeSystem (ac0ModPFregeSystem m d hm))) :=
  ⟨⟨⟨vnc1_proves_php⟩, ⟨vnc1_refutes_php⟩, v0_cannot_prove_php,
    buss_frege_php_poly_proof, frege_strictly_stronger_than_ac0_frege⟩,
   ⟨⟨vnc1_proves_parity_comprehension⟩, ⟨vnc1_proves_majority⟩,
    fun q => ⟨vnc1_proves_countQ_comprehension q⟩,
    fun q hq x y i hi hsat => sat_modQPrefixBitForm q hq x y i hi hsat,
    fun _ S hm hndiv => countCNF_frege_poly_refutation S hm hndiv,
    frege_p_simulates_ac0ModM⟩⟩

/-- **Unconditional Strict Chain `V⁰ ⊊ V⁰[p] ⊊ VTC⁰ ⊆ VNC¹` (`v0_strictly_below_v0ModP_strictly_below_vnc1`):**
Establishes unconditionally across all primes `p` and distinct primes `p ≠ q`:
1. `V⁰ ⊆ V⁰[p]` syntactically and semantically, with `V⁰ ⊊ V⁰[2]` (via `PARITY`);
2. Pairwise incomparability `V⁰[p] ⊬ MOD_q` for all distinct primes `p ≠ q`;
3. `V⁰[p] ⊊ VTC⁰` for every prime `p` (`V⁰[p] ⊆ VTC⁰` via `modPToTC0 p`, `V⁰[p] ⊬ MAJ/NUMONES`
   via `v0_modp_cannot_prove_majority_comprehension`, while `VTC⁰` proves `NUMONES` and `MAJ`);
4. `VTC⁰ ⊆ VNC¹` (with `VNC¹` proving `PHP`, `PARITY`, `MAJ`, `NUMONES`, `Count_q`, `MFV`, and
   `BFVP`). -/
theorem v0_strictly_below_v0ModP_strictly_below_vnc1 :
    (∀ (p : Nat) L Γ Δ, Nonempty (V0SigmaB1Proof L Γ Δ) →
      Nonempty (V0ModPSigmaB1Proof p L (Γ.map (toModP p)) (Δ.map (sigmaB1ToModP p)))) ∧
    (IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      (∀ w : Word,
        let y := (modQPrefixStrDef 2).eval (fun _ => 0) (singleStr w)
        y.length = 2 * w.length ∧
        satSigmaB0 (fun _ => 0) (updateEnv (singleStr w) 1 y) (isModQPrefixForm 2) = true)) ∧
    (∀ (p q : Nat) [Fact p.Prime], q.Prime → p ≠ q →
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 (.mul (PNP.ModularBoundedArith.numConst q) (.len 0))
          (toModP p (isModQPrefixForm q))])) ∧
    (∀ (p : Nat) [Fact p.Prime],
      (∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word),
        satSigmaB0TC0 ρ σ (modPToTC0 p φ) = satSigmaB0ModP ρ σ φ) ∧
      IsEmpty (V0ModPSigmaB1Proof p [] []
        [.bExStr 1 numOnesLenTerm (toModP p isNumOnesTableForm)]) ∧
      Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm])) ∧
    (∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
    (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
    (∀ L Γ Δ, Nonempty (VNC1TreeRecProof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
    Nonempty (VNC1Proof [] [] [.s0 (.neg phpSigmaB0Form)]) ∧
    Nonempty (VNC1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
    Nonempty (VNC1Proof [] [] [.bExStr 1 majLenTerm isMajorityWitnessForm]) :=
  ⟨fun p _ _ _ => Nonempty.map (v0SigmaB1_to_v0ModPSigmaB1 p),
   v0_strictly_below_v0_mod2_strictly_below_vtc0.2.1,
   fun p q _ hq hne => v0_modp_cannot_prove_modq_comprehension p q hq hne,
   fun p _ => ⟨fun φ ρ σ => satSigmaB0TC0_modPToTC0 (Fact.out : p.Prime).one_lt.le σ φ ρ,
     v0_modp_cannot_prove_majority_comprehension p, ⟨vtc0_proves_numOnes⟩⟩,
   fun _ _ _ => Nonempty.map (v0Calc_to_theory .vtc0),
   fun _ _ _ => Nonempty.map vtc0_to_vnc1,
   fun _ _ _ => Nonempty.map vnc1TreeRec_to_vnc1,
   ⟨vnc1_proves_php⟩,
   ⟨vnc1_proves_parity_comprehension⟩,
   ⟨vnc1_proves_majority⟩⟩

/-! ## Section 3: Complete Cook–Morioka Second-Order Inclusion Chain -/

/-- **Complete Cook–Morioka Second-Order Inclusion Chain (`cook_morioka_second_order_chain`):**
Unifies the full second-order bounded-arithmetic chain
`V⁰ ⊊ V⁰[p] ⊊ VTC⁰ ⊆ VNC¹ (V⁰ + TreeRec ⊆ V⁰ + BFV) ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹ ⊆ U¹₂ ⊆ V¹₂`,
the exact `VNC¹ ↔ U-NC¹ = U-ALOGTIME` witnessing and converse `TreeRec` definability theorems,
the complete uniform complexity tower
`AC⁰ ⊊ TC⁰ ⊆ U-ALOGTIME = U-NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`,
`PHP` and `Count_q` provability in `VNC¹` matching `Frege`, and all bounded reverse-mathematics
collapse transfers. -/
theorem cook_morioka_second_order_chain :
    -- (1) Full syntactic/semantic chain `V⁰ ⊊ V⁰[p] ⊊ VTC⁰ ⊆ VNC¹ ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹ ⊆ U¹₂ ⊆ V¹₂`
    ((∀ (p : Nat) L Γ Δ, Nonempty (V0SigmaB1Proof L Γ Δ) →
        Nonempty (V0ModPSigmaB1Proof p L (Γ.map (toModP p)) (Δ.map (sigmaB1ToModP p)))) ∧
      IsEmpty (V0SigmaB1Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      (∀ (p : Nat) [Fact p.Prime],
        (∀ (φ : SigmaB0ModPForm p) (ρ : Nat → Nat) (σ : Nat → Word),
          satSigmaB0TC0 ρ σ (modPToTC0 p φ) = satSigmaB0ModP ρ σ φ) ∧
        IsEmpty (V0ModPSigmaB1Proof p [] []
          [.bExStr 1 numOnesLenTerm (toModP p isNumOnesTableForm)]) ∧
        Nonempty (VTC0SigmaB1Proof [] [] [.bExStr 1 numOnesLenTerm isNumOnesTableForm])) ∧
      (∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC1TreeRecProof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (VLProof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VLProof L Γ Δ) → Nonempty (VNLProof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNLProof L Γ Δ) → Nonempty (VNC2Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC2Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
      (∀ (S : Nat → Bool) Γ Δ,
        Nonempty (PNP.SecondOrderPSpaceExpArith.V1Proof S Γ Δ) →
        Nonempty (PNP.SecondOrderPSpaceExpArith.U12Proof Γ Δ)) ∧
      (∀ Γ Δ,
        Nonempty (PNP.SecondOrderPSpaceExpArith.U12Proof Γ Δ) →
        Nonempty (PNP.SecondOrderPSpaceExpArith.V12Proof Γ Δ))) ∧
    -- (2) `VNC¹ ↔ U-NC¹ = U-ALOGTIME` witnessing & converse `TreeRec` definability
    ((∀ lenTerm φ, VNC1Proof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G : Word → Word,
          NC1Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
          (∀ idxFn : Nat → Nat,
            let L : Word → Bool := fun x => lookup (G x) (idxFn x.length)
            InNC1 L ∧ InAlogtime L ∧ InRATMAlogtime L ∧ InLogDepthCircuit L) ∧
          ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
      (∀ lenTerm φ, VNC1TreeRecProof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G : Word → Word,
          NC1Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
          (∀ idxFn : Nat → Nat,
            let L : Word → Bool := fun x => lookup (G x) (idxFn x.length)
            InNC1 L ∧ InAlogtime L ∧ InRATMAlogtime L ∧ InLogDepthCircuit L) ∧
          ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
      (∀ L : Word → Bool, ProvablyDefinesLang .vnc1 L ↔ InUniformNC1 L) ∧
      (∀ L : Word → Bool, ProvablyDefinesLang .vnc1 L ↔ InUniformAlogtime L) ∧
      (∀ L : Word → Bool, InSigmaB0UniformNC1 L →
        ProvablyDefinesLangTreeRec L ∧ ProvablyDefinesLang .vnc1 L ∧
        InUniformNC1 L ∧ InUniformAlogtime L ∧ InNC1 L ∧ InAlogtime L ∧
        InRATMAlogtime L ∧ InLogDepthCircuit L)) ∧
    -- (3) Complete uniform complexity tower `AC⁰ ⊊ TC⁰ ⊆ U-ALOGTIME = U-NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`
    (type_of% alogtime_seven_tier_complexity_tower) ∧
    -- (4) `VNC¹` provability of `PHP`, `Count_q`, `Majority`, `Parity` matching `Frege`
    (type_of% vnc1_proves_php_and_count_matching_frege) ∧
    -- (5) Reverse-mathematics collapse transfers (`VTC⁰ = VNC¹`, `VNC¹ = V¹`, `VL = VNL`, `VNL = V¹`, `VNC² = V¹`)
    (((∀ lenTerm φ, Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VTC0Proof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InUniformNC1 L →
          InUniformTC0 L ∧ PNP.ThresholdAndNaturalProofsFrontier.InTC0 L) ∧
      ((∀ lenTerm φ, Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ])) →
        (∀ L : Word → Bool, InBM_P L → InUniformAlogtime L ∧ InUniformNC1 L ∧ InNC1 L) ∧
        ProjReduces cvpWord bfvpWord ∧ NC1Reduces cvpWord bfvpWord) ∧
      ((∀ lenTerm φ, Nonempty (VNLProof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VLProof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InNL L → InL L) ∧
      ((∀ lenTerm φ, Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VNLProof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InBM_P L → InNL L) ∧
      ((∀ lenTerm φ, Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VNC2Proof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InBM_P L → InNC2 L ∧ InNC2Circuit L)) := by
  have hL := cook_nguyen_seven_tier_lattice_atlas
  have hSep := v0_strictly_below_v0ModP_strictly_below_vnc1
  exact ⟨⟨hSep.1, hSep.2.1.1, hSep.2.2.2.1,
      hL.1.1.1, hL.1.1.2.2.2.1, hSep.2.2.2.2.2.2.1,
      hL.1.1.2.2.2.2.1, hL.1.1.2.2.2.2.2.2.1, hL.1.1.2.2.2.2.2.2.2.1,
      hL.1.1.2.2.2.2.2.2.2.2.1, hL.1.1.2.2.2.2.2.2.2.2.2.1, hL.1.1.2.2.2.2.2.2.2.2.2.2⟩,
    ⟨vnc1_sigmaB1_witnessed_by_nc1,
      vnc1TreeRec_sigmaB1_witnessed_by_nc1,
      fun L => (provablyDefinesLang_vnc1_iff_uniform_nc1_and_alogtime L).1,
      fun L => (provablyDefinesLang_vnc1_iff_uniform_nc1_and_alogtime L).2.1,
      fun _ h => uniform_treeRec_definable_in_vnc1 h⟩,
    alogtime_seven_tier_complexity_tower,
    vnc1_proves_php_and_count_matching_frege,
    ⟨hL.2.2.2.2.1, vnc1_eq_v1_implies_cvp_reduces_to_bfvp,
      vl_eq_vnl_implies_l_eq_nl, vnl_eq_v1_implies_nl_eq_p, vnc2_eq_v1_implies_nc2_eq_p⟩⟩

end PNP.CookMoriokaVNC1
