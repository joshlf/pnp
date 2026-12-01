/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderBoundedArithCarrySave
import PNP.VLVNLSecondOrderAxioms
import PNP.VNC1ToVLTreeWalk
import PNP.VNLToVNC2Savitch
import PNP.VLVNLUpperInclusions

/-!
# Cook–Nguyen Ch. IX Second-Order Bounded Arithmetic Core (`VL`, `VNL`, `VNC²`)

This module unifies the complete seven-tier syntactic hierarchy of Cook and Nguyen (2010,
Chapter IX, *Logical Foundations of Proof Complexity*, Cambridge University Press) atop the
two-sorted bounded-arithmetic stack (`PNP.SecondOrderBoundedArithCore`,
`PNP.SecondOrderBoundedArithCalculi`, `PNP.SecondOrderBoundedArithInclusions`,
`PNP.SecondOrderBoundedArithCarrySave`, and `PNP.SecondOrderBoundedArithWitnessing`):

1. **Canonical Ch. IX `SOForm` Axioms & Standard-Model Validity (`PNP.VLVNLSecondOrderAxioms`):**
   - **`PATH` (`VL` axiom):** `pathForm`, `evalPath`, `pathAxiomSOForm`, `pathUniversalSOForm`,
     `pathUniversalSOForm_valid`.
   - **`CONN` (`VNL` axiom):** `connForm`, `evalConn`, `connAxiomSOForm`, `connUniversalSOForm`,
     `connUniversalSOForm_valid`.
   - **`MATPOW` / Savitch (`VNC²` axiom):** `matPowForm`, `evalMatPow`, `matPowAxiomSOForm`,
     `matPowUniversalSOForm`, `matPowUniversalSOForm_valid`.
2. **Standard-Model Soundness of All Seven Calculi (`V⁰`, `VTC⁰`, `VNC¹`, `VL`, `VNL`, `VNC²`, `V¹`):**
   Re-exported via `CookNguyenTheory`, `CookNguyenProof`, `VLProof`, `VNLProof`, `VNC2Proof`,
   `cookNguyenProof_sound`, `vl_sound`, `vnl_sound`, and `vnc2_sound`.
3. **Complete Seven-Tier Syntactic Inclusion Chain `V⁰ ⊆ VTC⁰ ⊆ VNC¹ ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹`:**
   - `V⁰ ⊆ VTC⁰` (`v0_sub_vtc0`, `v0_cn_sub_vtc0`),
   - `VTC⁰ ⊆ VNC¹` (`vtc0_sub_vnc1`, `vtc0_cn_sub_vnc1`, carry-save `BFV` compilation),
   - `VNC¹ ⊆ VL` (`vnc1_sub_vl`, `vnc1_sub_vl_cn`, deterministic tree-walk `PATH` simulation of `BFV`),
   - `VL ⊆ VNL` (`vl_sub_vnl`, compiling `PATH` from `CONN`),
   - `VNL ⊆ VNC²` (`vnl_sub_vnc2`, compiling `CONN` from `MATPOW` via Savitch repeated squaring),
   - `VNC² ⊆ V¹` (`vnc2_sub_v1`, `vnc2_to_v1Proof`, compiling `MATPOW` from `V¹` `Σ^B_1`-induction).
4. **Monotonicity of `ProvablyDefinesLangCN` & Bundled Core Synthesis:**
   Lifts all six proof translations to `ProvablyDefinesLangCN` monotonicity and packages the entire
   seven-tier syntactic core into `cook_nguyen_seven_tier_syntactic_core`.

All definitions in this module are computable and all proofs rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith
open PNP.SecondOrderPSpaceExpArith (SOForm SOSat)

/-! ## Section 1: Lower Syntactic Inclusions (`V⁰ ⊆ VTC⁰ ⊆ VNC¹`) & Transitive Chain -/

/-- **Syntactic Inclusion `V⁰ ⊆ VTC⁰` (`SecondOrderProof`):** translates every `V0CalcProof` into
a `VTC0Proof`. -/
def v0_sub_vtc0 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : V0CalcProof L Γ Δ) : VTC0Proof L Γ Δ :=
  v0Calc_to_theory .vtc0 π

/-- **Syntactic Inclusion `V⁰ ⊆ VTC⁰` (`CookNguyenProof`):** translates every `CookNguyenProof .v0`
into a `CookNguyenProof .vtc0`. -/
def v0_cn_sub_vtc0 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : CookNguyenProof .v0 L Γ Δ) : CookNguyenProof .vtc0 L Γ Δ :=
  v0Calc_to_cookNguyen .vtc0 (cookNguyen_to_secondOrder (T := .v0) π)

/-- **Syntactic Inclusion `VTC⁰ ⊆ VNC¹` (`SecondOrderProof`):** translates every `VTC0Proof` into
a `VNC1Proof` via carry-save `BFV` compilation (`vtc0_to_vnc1`). -/
def vtc0_sub_vnc1 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VTC0Proof L Γ Δ) : VNC1Proof L Γ Δ :=
  vtc0_to_vnc1 π

/-- **Syntactic Inclusion `VTC⁰ ⊆ VNC¹` (`CookNguyenProof`):** translates every
`CookNguyenProof .vtc0` into a `CookNguyenProof .vnc1`. -/
def vtc0_cn_sub_vnc1 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : CookNguyenProof .vtc0 L Γ Δ) : CookNguyenProof .vnc1 L Γ Δ :=
  secondOrderProof_to_cookNguyen (T := .vnc1)
    (vtc0_to_vnc1 (cookNguyen_to_secondOrder (T := .vtc0) π))

/-- **Transitive Syntactic Inclusion `V⁰ ⊆ VL`:** embeds every `V0CalcProof` into `VLProof`. -/
def v0_sub_vl {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : V0CalcProof L Γ Δ) : VLProof L Γ Δ :=
  v0Calc_to_cookNguyen .vl π

/-- **Transitive Syntactic Inclusion `V⁰ ⊆ VNL`:** embeds every `V0CalcProof` into `VNLProof`. -/
def v0_sub_vnl {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : V0CalcProof L Γ Δ) : VNLProof L Γ Δ :=
  v0Calc_to_cookNguyen .vnl π

/-- **Transitive Syntactic Inclusion `V⁰ ⊆ VNC²`:** embeds every `V0CalcProof` into `VNC2Proof`. -/
def v0_sub_vnc2 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : V0CalcProof L Γ Δ) : VNC2Proof L Γ Δ :=
  v0Calc_to_cookNguyen .vnc2 π

/-- **Transitive Syntactic Inclusion `VTC⁰ ⊆ VL`:** composes `vtc0_sub_vnc1` and `vnc1_sub_vl`. -/
def vtc0_sub_vl {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VTC0Proof L Γ Δ) : VLProof L Γ Δ :=
  vnc1_sub_vl (vtc0_sub_vnc1 π)

/-- **Transitive Syntactic Inclusion `VL ⊆ VNC²`:** composes `vl_sub_vnl` and `vnl_sub_vnc2`. -/
def vl_sub_vnc2 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VLProof L Γ Δ) : VNC2Proof L Γ Δ :=
  vnl_sub_vnc2 (vl_sub_vnl π)

/-- **Transitive Syntactic Inclusion `VL ⊆ V¹` (`CookNguyenProof`):** composes `vl_sub_vnl`,
`vnl_sub_vnc2`, and `vnc2_sub_v1`. -/
def vl_sub_v1 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VLProof L Γ Δ) : CookNguyenProof .v1 L Γ Δ :=
  vnc2_sub_v1 (vl_sub_vnc2 π)

/-- **Transitive Syntactic Inclusion `VL ⊆ V¹` (`V1Proof`):** translates every `VLProof` into a
`V1Proof = SecondOrderProof .v1`. -/
def vl_to_v1Proof {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VLProof L Γ Δ) : V1Proof L Γ Δ :=
  vnc2_to_v1Proof (vl_sub_vnc2 π)

/-- **Transitive Syntactic Inclusion `VNL ⊆ V¹` (`CookNguyenProof`):** composes `vnl_sub_vnc2`
and `vnc2_sub_v1`. -/
def vnl_sub_v1 {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VNLProof L Γ Δ) : CookNguyenProof .v1 L Γ Δ :=
  vnc2_sub_v1 (vnl_sub_vnc2 π)

/-- **Transitive Syntactic Inclusion `VNL ⊆ V¹` (`V1Proof`):** translates every `VNLProof` into a
`V1Proof = SecondOrderProof .v1`. -/
def vnl_to_v1Proof {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VNLProof L Γ Δ) : V1Proof L Γ Δ :=
  vnc2_to_v1Proof (vnl_sub_vnc2 π)

/-! ## Section 2: Monotonicity of `ProvablyDefinesLangCN` Across All Seven Tiers -/

/-- Generic transport of `ProvablyDefinesLangCN` along any syntactic proof translation between
Cook–Nguyen theories `T₁` and `T₂`. -/
theorem provablyDefinesLangCN_mono {T₁ T₂ : CookNguyenTheory}
    (tr : ∀ {L Γ Δ}, CookNguyenProof T₁ L Γ Δ → CookNguyenProof T₂ L Γ Δ)
    {L : Word → Bool} (h : ProvablyDefinesLangCN T₁ L) :
    ProvablyDefinesLangCN T₂ L := by
  obtain ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨π⟩, hc⟩ := h
  exact ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, ⟨tr π⟩, hc⟩

/-- Every language provably defined in `V⁰` is provably defined in `VTC⁰`. -/
theorem provablyDefinesLangCN_v0_to_vtc0 {L : Word → Bool}
    (h : ProvablyDefinesLangCN .v0 L) : ProvablyDefinesLangCN .vtc0 L :=
  provablyDefinesLangCN_mono v0_cn_sub_vtc0 h

/-- Every language provably defined in `VTC⁰` is provably defined in `VNC¹`. -/
theorem provablyDefinesLangCN_vtc0_to_vnc1 {L : Word → Bool}
    (h : ProvablyDefinesLangCN .vtc0 L) : ProvablyDefinesLangCN .vnc1 L :=
  provablyDefinesLangCN_mono vtc0_cn_sub_vnc1 h

/-- Every language provably defined in `VNC¹` is provably defined in `VL`. -/
theorem provablyDefinesLangCN_vnc1_to_vl {L : Word → Bool}
    (h : ProvablyDefinesLangCN .vnc1 L) : ProvablyDefinesLangCN .vl L :=
  provablyDefinesLangCN_mono vnc1_sub_vl_cn h

/-- Every language provably defined in `VL` is provably defined in `VNL`. -/
theorem provablyDefinesLangCN_vl_to_vnl {L : Word → Bool}
    (h : ProvablyDefinesLangCN .vl L) : ProvablyDefinesLangCN .vnl L :=
  provablyDefinesLangCN_mono vl_sub_vnl h

/-- Every language provably defined in `VNL` is provably defined in `VNC²`. -/
theorem provablyDefinesLangCN_vnl_to_vnc2 {L : Word → Bool}
    (h : ProvablyDefinesLangCN .vnl L) : ProvablyDefinesLangCN .vnc2 L :=
  provablyDefinesLangCN_mono vnl_sub_vnc2 h

/-- Every language provably defined in `VNC²` is provably defined in `V¹`. -/
theorem provablyDefinesLangCN_vnc2_to_v1 {L : Word → Bool}
    (h : ProvablyDefinesLangCN .vnc2 L) : ProvablyDefinesLangCN .v1 L :=
  provablyDefinesLangCN_mono vnc2_sub_v1 h

/-! ## Section 3: Bundled Seven-Tier Syntactic Core Synthesis -/

/-- **Cook–Nguyen (`2010`, Ch. IX) Seven-Tier Syntactic Core Synthesis:**
Packages the complete choice-free proof-theoretic infrastructure for `V⁰`, `VTC⁰`, `VNC¹`, `VL`,
`VNL`, `VNC²`, and `V¹`:
1. Standard-model validity of the three canonical Ch. IX `SOForm` axioms (`PATH`, `CONN`,
   `MATPOW`);
2. Choice-free standard-model soundness of `VLProof`, `VNLProof`, `VNC2Proof`, and all seven
   theories in `CookNguyenProof`;
3. All six constructive syntactic inclusions `V⁰ ⊆ VTC⁰ ⊆ VNC¹ ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹` together
   with direct `VNC² → V¹` (`V1Proof`) compilation;
4. Provable language-definability monotonicity across all six steps of the seven-tier chain. -/
theorem cook_nguyen_seven_tier_syntactic_core :
    -- (1) Standard-model validity of `PATH`, `CONN`, and `MATPOW` `SOForm` axioms
    ((∀ B ρ σ, SOSat ρ σ (pathUniversalSOForm B)) ∧
     (∀ B ρ σ, SOSat ρ σ (connUniversalSOForm B)) ∧
     (∀ B ρ σ, SOSat ρ σ (matPowUniversalSOForm B))) ∧
    -- (2) Standard-model soundness of `VL`, `VNL`, `VNC²`, and all 7 `CookNguyenTheory` calculi
    ((∀ L Γ Δ, VLProof L Γ Δ → ∀ ρ σ, satSigmaB1Sequent ρ σ L Γ Δ) ∧
     (∀ L Γ Δ, VNLProof L Γ Δ → ∀ ρ σ, satSigmaB1Sequent ρ σ L Γ Δ) ∧
     (∀ L Γ Δ, VNC2Proof L Γ Δ → ∀ ρ σ, satSigmaB1Sequent ρ σ L Γ Δ) ∧
     (∀ T L Γ Δ, CookNguyenProof T L Γ Δ → ∀ ρ σ, satSigmaB1Sequent ρ σ L Γ Δ)) ∧
    -- (3) Complete 6-step syntactic inclusion chain `V⁰ ⊆ VTC⁰ ⊆ VNC¹ ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹`
    ((∀ L Γ Δ, Nonempty (CookNguyenProof .v0 L Γ Δ) → Nonempty (CookNguyenProof .vtc0 L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (CookNguyenProof .vtc0 L Γ Δ) → Nonempty (CookNguyenProof .vnc1 L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (CookNguyenProof .vnc1 L Γ Δ) → Nonempty (VLProof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VLProof L Γ Δ) → Nonempty (VNLProof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNLProof L Γ Δ) → Nonempty (VNC2Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNC2Proof L Γ Δ) → Nonempty (CookNguyenProof .v1 L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VNC2Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ))) ∧
    -- (4) `ProvablyDefinesLangCN` monotonicity along all 6 steps
    ((∀ L, ProvablyDefinesLangCN .v0 L → ProvablyDefinesLangCN .vtc0 L) ∧
     (∀ L, ProvablyDefinesLangCN .vtc0 L → ProvablyDefinesLangCN .vnc1 L) ∧
     (∀ L, ProvablyDefinesLangCN .vnc1 L → ProvablyDefinesLangCN .vl L) ∧
     (∀ L, ProvablyDefinesLangCN .vl L → ProvablyDefinesLangCN .vnl L) ∧
     (∀ L, ProvablyDefinesLangCN .vnl L → ProvablyDefinesLangCN .vnc2 L) ∧
     (∀ L, ProvablyDefinesLangCN .vnc2 L → ProvablyDefinesLangCN .v1 L)) :=
  ⟨⟨pathUniversalSOForm_valid, connUniversalSOForm_valid, matPowUniversalSOForm_valid⟩,
   ⟨fun _ _ _ => vl_sound, fun _ _ _ => vnl_sound, fun _ _ _ => vnc2_sound,
    fun _ _ _ _ => cookNguyenProof_sound⟩,
   ⟨fun _ _ _ => Nonempty.map v0_cn_sub_vtc0,
    fun _ _ _ => Nonempty.map vtc0_cn_sub_vnc1,
    fun _ _ _ => Nonempty.map vnc1_sub_vl_cn,
    fun _ _ _ => Nonempty.map vl_sub_vnl,
    fun _ _ _ => Nonempty.map vnl_sub_vnc2,
    fun _ _ _ => Nonempty.map vnc2_sub_v1,
    fun _ _ _ => Nonempty.map vnc2_to_v1Proof⟩,
   ⟨fun _ => provablyDefinesLangCN_v0_to_vtc0,
    fun _ => provablyDefinesLangCN_vtc0_to_vnc1,
    fun _ => provablyDefinesLangCN_vnc1_to_vl,
    fun _ => provablyDefinesLangCN_vl_to_vnl,
    fun _ => provablyDefinesLangCN_vnl_to_vnc2,
    fun _ => provablyDefinesLangCN_vnc2_to_v1⟩⟩

end PNP.VLVNLSecondOrder
