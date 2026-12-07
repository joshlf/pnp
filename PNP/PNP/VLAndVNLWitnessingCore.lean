/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderBoundedArithHierarchy
import PNP.VLVNLSecondOrderCore
import PNP.VLAndVNLWitnessExtraction
import PNP.VLAndVNLCompletenessCompilers
import PNP.VLAndVNLCharacterizations

/-!
# Cook–Nguyen Ch. IX Exact Witnessing & Complexity Characterizations (`VL`, `VNL`, `VNC²`)

This module unifies the constructive witnessing theorems and exact complexity-class
characterizations of Cook and Nguyen (2010, Chapter IX, *Logical Foundations of Proof Complexity*,
Cambridge University Press) for the theories `VL`, `VNL`, and `VNC²`:

1. **Uniform `NC²` Language Class (`InNC2`):**
   Defines `InNC2 L := InNC2Circuit L ∧ ProvablyDefinesLangCN .vnc2 L`, matching the uniform
   circuit definitions `InUniformAC0`, `InUniformTC0`, and `InUniformNC1` in
   `PNP.SecondOrderBoundedArithWitnessing`.
2. **Proof-Level `Σ^B_1` Witnessing (`VL → L`, `VNL → NL`, `VNC² → NC²`):**
   Combines `extractSOWitnessCN` with `vl_witnessing_in_L`, `vnl_witnessing_in_NL`, and
   `vnc2_witnessing_in_NC2` to extract explicit `LogSpaceWitnessable`, `NLWitnessable`, and
   `NC2Witnessable` witness functions directly from `VLProof`, `VNLProof`, and `VNC2Proof`
   derivations of `Σ^B_1` string-existence sentences.
3. **Exact Definability Characterizations:**
   - `vl_characterizes_L : ∀ L, InL L ↔ ProvablyDefinesLangCN .vl L`,
   - `vnl_characterizes_NL : ∀ L, InNL L ↔ ProvablyDefinesLangCN .vnl L`,
   - `vnc2_defines_iff_inNC2 : ∀ L, InNC2 L ↔ ProvablyDefinesLangCN .vnc2 L`.
4. **Uniform Complexity Inclusion Chain `NC¹ ⊆ L ⊆ NL ⊆ NC² ⊆ P`:**
   Proves `inUniformNC1_subset_inL`, `inL_subset_inNL`, `inNL_subset_inNC2`,
   `inNC2_subset_inNC2Circuit`, and `inNC2_subset_inBM_P`, and bundles the full witnessing layer
   into `vl_vnl_vnc2_witnessing_synthesis`.

All definitions and proofs rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Uniform `NC²` Language Class & Proof-Level `Σ^B_1` Witnessing -/

/-- Uniform `NC²` language class: languages decidable by polynomial-size, `O(log² n)`-depth
fan-in-2 Boolean circuits (`InNC2Circuit`) and `Σ^B_1`-provably definable in `VNC²`. -/
def InNC2 (L : Word → Bool) : Prop :=
  InNC2Circuit L ∧ ProvablyDefinesLangCN .vnc2 L

/-- **Proof-Level `VL` `Σ^B_1` Witnessing (`VL → FL`):** Every `VLProof` of a `Σ^B_1`
string-existence sentence `∃ Y ≤ lenTerm, φ(X, Y)` admits a `LogSpaceWitnessable` witness function
`G : Word → Word` of length `closedNumTermLenFn lenTerm |x|`. -/
theorem vl_sigmaB1_witnessing_in_L (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : VLProof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      LogSpaceWitnessable G (closedNumTermLenFn lenTerm) ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true := by
  obtain ⟨W, hW⟩ := extractSOWitnessCN π
  rcases W with ⟨⟨w, hwlen⟩, _⟩
  refine ⟨fun x => w.eval (fun _ => 0) (singleStr x), ?_, fun x => ?_⟩
  · simpa only [hwlen] using vl_witnessing_in_L w
  · have hsat := hW (fun _ => 0) (singleStr x) (fun _ h => by cases h) (fun _ h => by cases h)
    dsimp only [satSOWitListCN] at hsat
    exact hsat.resolve_right False.elim

/-- **Proof-Level `VNL` `Σ^B_1` Witnessing (`VNL → FL^{NL}`):** Every `VNLProof` of a `Σ^B_1`
string-existence sentence `∃ Y ≤ lenTerm, φ(X, Y)` admits an `NLWitnessable` witness function
`G : Word → Word` of length `closedNumTermLenFn lenTerm |x|`. -/
theorem vnl_sigmaB1_witnessing_in_NL (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : VNLProof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      NLWitnessable G (closedNumTermLenFn lenTerm) ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true := by
  obtain ⟨W, hW⟩ := extractSOWitnessCN π
  rcases W with ⟨⟨w, hwlen⟩, _⟩
  refine ⟨fun x => w.eval (fun _ => 0) (singleStr x), ?_, fun x => ?_⟩
  · simpa only [hwlen] using vnl_witnessing_in_NL w
  · have hsat := hW (fun _ => 0) (singleStr x) (fun _ h => by cases h) (fun _ h => by cases h)
    dsimp only [satSOWitListCN] at hsat
    exact hsat.resolve_right False.elim

/-- **Proof-Level `VNC²` `Σ^B_1` Witnessing (`VNC² → NC²`):** Every `VNC2Proof` of a `Σ^B_1`
string-existence sentence `∃ Y ≤ lenTerm, φ(X, Y)` admits an `NC2Witnessable` witness function
`G : Word → Word` of length `closedNumTermLenFn lenTerm |x|`. -/
theorem vnc2_sigmaB1_witnessing_in_NC2 (lenTerm : NumTerm) (φ : SigmaB0Form)
    (π : VNC2Proof [] [] [.bExStr 1 lenTerm φ]) :
    ∃ G : Word → Word,
      NC2Witnessable G (closedNumTermLenFn lenTerm) ∧
      ∀ x : Word, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true := by
  obtain ⟨W, hW⟩ := extractSOWitnessCN π
  rcases W with ⟨⟨w, hwlen⟩, _⟩
  refine ⟨fun x => w.eval (fun _ => 0) (singleStr x), ?_, fun x => ?_⟩
  · simpa only [hwlen] using vnc2_witnessing_in_NC2 w
  · have hsat := hW (fun _ => 0) (singleStr x) (fun _ h => by cases h) (fun _ h => by cases h)
    dsimp only [satSOWitListCN] at hsat
    exact hsat.resolve_right False.elim

/-! ## Section 2: Exact Complexity Characterizations (`VL ↔ L`, `VNL ↔ NL`, `VNC² ↔ InNC2`) -/

/-- **Cook–Nguyen Theorem IX.2 (`VL ↔ L`):** A language `L : Word → Bool` is decidable in
deterministic logspace (`InL L`) if and only if it is `Σ^B_1`-provably definable in `VL`. -/
theorem vl_characterizes_L (L : Word → Bool) :
    InL L ↔ ProvablyDefinesLangCN .vl L :=
  ⟨inL_to_provablyDefinesLang_vl, vl_defines_to_inL⟩

/-- **Cook–Nguyen Theorem IX.3 (`VNL ↔ NL`):** A language `L : Word → Bool` is decidable in
nondeterministic logspace (`InNL L`) if and only if it is `Σ^B_1`-provably definable in `VNL`. -/
theorem vnl_characterizes_NL (L : Word → Bool) :
    InNL L ↔ ProvablyDefinesLangCN .vnl L :=
  ⟨inNL_to_provablyDefinesLang_vnl, vnl_defines_to_inNL⟩

/-- **Uniform `VNC²` Characterization (`VNC² ↔ InNC2`):** A language belongs to uniform `NC²`
(`InNC2 L`) if and only if it is `Σ^B_1`-provably definable in `VNC²`. -/
theorem vnc2_defines_iff_inNC2 (L : Word → Bool) :
    InNC2 L ↔ ProvablyDefinesLangCN .vnc2 L :=
  ⟨fun h => h.2, fun h => ⟨vnc2_defines_to_inNC2Circuit h, h⟩⟩

/-! ## Section 3: Uniform Complexity Inclusion Chain (`NC¹ ⊆ L ⊆ NL ⊆ NC² ⊆ P`) -/

/-- **Uniform Inclusion `NC¹ ⊆ L`:** Every `VNC¹`-uniform `NC¹` language is decidable in
deterministic logspace (`InL`). -/
theorem inUniformNC1_subset_inL (L : Word → Bool) (hL : InUniformNC1 L) : InL L :=
  vl_defines_to_inL
    (provablyDefinesLangCN_vnc1_to_vl ((provablyDefinesLang_iff_cn .vnc1 L).mp hL.2))

/-- **Proof-Theoretic Complexity Inclusion `L ⊆ NL` (`VL ⊆ VNL` Route):** Alternate proof-theoretic
derivation of `InL L → InNL L` factoring through `VL ⊆ VNL` (`inL_subset_inNL` in
`PNP.VLAndVNLMachineCore` gives the direct machine-level embedding). -/
theorem inL_subset_inNL_via_vl (L : Word → Bool) (hL : InL L) : InNL L :=
  vnl_defines_to_inNL (provablyDefinesLangCN_vl_to_vnl (inL_to_provablyDefinesLang_vl hL))

/-- **Savitch Uniform Inclusion `NL ⊆ NC²`:** Every nondeterministic logspace language lies in
uniform `NC²` (`InNC2`), both as an `O(log² n)`-depth polynomial-size circuit family and as a
`VNC²`-provably definable language. -/
theorem inNL_subset_inNC2 (L : Word → Bool) (hL : InNL L) : InNC2 L :=
  ⟨inNL_subset_inNC2Circuit L hL,
    provablyDefinesLangCN_vnl_to_vnc2 (inNL_to_provablyDefinesLang_vnl hL)⟩

/-- Every uniform `NC²` language (`InNC2 L`) has polynomial-size `O(log² n)`-depth Boolean
circuits (`InNC2Circuit L`). -/
theorem inNC2_subset_inNC2Circuit (L : Word → Bool) (hL : InNC2 L) : InNC2Circuit L :=
  hL.1

/-- **Uniform Inclusion `NC² ⊆ P`:** Every uniform `NC²` language is decidable by a
polynomial-time clocked `BinaryMachine` (`InBM_P`). -/
theorem inNC2_subset_inBM_P (L : Word → Bool) (hL : InNC2 L) : InBM_P L :=
  (inBM_P_iff_provablyDefinesLang_v1 L).mpr
    ((provablyDefinesLang_iff_cn .v1 L).mpr (provablyDefinesLangCN_vnc2_to_v1 hL.2))

/-- **Bundled Synthesis — `VL`, `VNL`, and `VNC²` Exact Witnessing & Complexity Chain:**
Packages proof-level `Σ^B_1` witnessing (`VL → FL`, `VNL → FL^{NL}`, `VNC² → NC²`), exact
characterizations (`VL ↔ L`, `VNL ↔ NL`, `VNC² ↔ InNC2`), Savitch and Immerman–Szelepcsényi
computational corollaries, and the uniform chain `NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`. -/
theorem vl_vnl_vnc2_witnessing_synthesis :
    -- (1) Exact proof-level `Σ^B_1` witnessing (`VL → L`, `VNL → NL`, `VNC² → NC²`)
    ((∀ lenTerm φ, VLProof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, LogSpaceWitnessable G (closedNumTermLenFn lenTerm) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ lenTerm φ, VNLProof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, NLWitnessable G (closedNumTermLenFn lenTerm) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ lenTerm φ, VNC2Proof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, NC2Witnessable G (closedNumTermLenFn lenTerm) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true)) ∧
    -- (2) Exact characterizations (`VL ↔ L`, `VNL ↔ NL`, `VNC² ↔ InNC2`)
    ((∀ L, InL L ↔ ProvablyDefinesLangCN .vl L) ∧
     (∀ L, InNL L ↔ ProvablyDefinesLangCN .vnl L) ∧
     (∀ L, InNC2 L ↔ ProvablyDefinesLangCN .vnc2 L)) ∧
    -- (3) Uniform inclusion chain `NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`
    ((∀ L, InUniformNC1 L → InL L) ∧
     (∀ L, InL L → InNL L) ∧
     (∀ L, InNL L ↔ InNL (fun x => !L x)) ∧
     (∀ L, InNL L → InNC2 L) ∧
     (∀ L, InNL L → InNC2Circuit L) ∧
     (∀ L, InNC2 L → InBM_P L)) :=
  ⟨⟨vl_sigmaB1_witnessing_in_L, vnl_sigmaB1_witnessing_in_NL, vnc2_sigmaB1_witnessing_in_NC2⟩,
   ⟨vl_characterizes_L, vnl_characterizes_NL, vnc2_defines_iff_inNC2⟩,
   ⟨inUniformNC1_subset_inL, inL_subset_inNL, inNL_eq_coNL, inNL_subset_inNC2,
    inNL_subset_inNC2Circuit, inNC2_subset_inBM_P⟩⟩

end PNP.VLVNLSecondOrder
