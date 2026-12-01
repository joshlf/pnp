/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderBoundedArithHierarchy
import PNP.SecondOrderPSpaceExpArith
import PNP.VLVNLSecondOrderCore
import PNP.VLAndVNLWitnessingCore
import PNP.VNLImmermanSzelepcsenyi

/-!
# The Seven-Tier Cook–Nguyen Bounded Arithmetic Lattice & Buss `U¹₂`/`V¹₂` Tower Atlas

This module synthesizes the complete Cook–Nguyen (2010, Chapters V–IX, *Logical Foundations of
Proof Complexity*, Cambridge University Press) second-order bounded-arithmetic lattice together
with Buss's `U¹₂` (`PSPACE`) and `V¹₂` (`EXP`) extensions into a single verified atlas:

`V⁰ (= AC⁰) ⊊ VTC⁰ (= TC⁰) ⊆ VNC¹ (= NC¹) ⊆ VL (= L) ⊆ VNL (= NL = coNL)`
`⊆ VNC² (⊆ NC²) ⊆ V¹ (= P) ⊆ U¹₂ (= PSPACE) ⊆ V¹₂ (= EXP)`.

**Prior-art context:** In first-order descriptive complexity,
`PierreSenellart/descriptive-complexity` (`ImmermanSzelepcsenyi.lean`) mechanizes the
model-theoretic Immerman–Szelepcsényi theorem for `FO(TC)`. This atlas unites our proof-theoretic
Cook–Nguyen `VL`/`VNL`/`VNC²` sequent calculi, exact `Σ^B_1` witnessing theorems, the `VNL`
inductive-counting proof of `coSTCONN`, and the full nine-level bounded reverse-mathematics tower:

1. **Bounded Reverse-Mathematics Collapse Transfers (`Section 1`):**
   - `vnl_to_vl_of_conn` & `vl_proves_conn_implies_l_eq_nl` (`VL ⊢ CONN → L = NL`),
   - `vl_eq_vnl_implies_l_eq_nl` (`VL =_{Σ^B_1} VNL → L = NL`),
   - `vnl_eq_v1_implies_nl_eq_p` (`VNL =_{Σ^B_1} V¹ → NL = P`),
   - `vl_eq_v1_implies_l_eq_p` (`VL =_{Σ^B_1} V¹ → L = P`),
   - `vnc2_eq_v1_implies_nc2_eq_p` (`VNC² =_{Σ^B_1} V¹ → NC² = P`),
   complementing `v0_strictly_below_vtc0` (`V⁰ ⊊ VTC⁰` unconditionally via Ajtai/Parity),
   `vtc0_eq_vnc1_implies_nc1_eq_tc0`, `vtc0_proves_bfv_implies_nc1_eq_tc0`,
   `vtc0_eq_v1_implies_p_eq_tc0`, `vnc1_eq_v1_implies_p_eq_nc1`,
   `v1_eq_u12_implies_p_eq_pspace`, and `u12_eq_v12_implies_pspace_eq_exp`.
2. **Uniform Seven-Tier Complexity Tower (`Section 2`):**
   `cook_nguyen_seven_tier_complexity_tower` bundles
   `InUniformAC0 ⊊ InUniformTC0 ⊆ InUniformNC1 ⊆ InL ⊆ InNL = coNL ⊆ InNC2 (⊆ InNC2Circuit) ⊆ InBM_P`.
3. **Grand Atlas Theorem (`Section 3`):**
   `cook_nguyen_seven_tier_lattice_atlas` packages all five verified pillars—syntactic tower &
   soundness, Immerman–Szelepcsényi inside `VNL`, exact witnessing & definability across every
   tier, the complete uniform complexity tower, and all bounded reverse-mathematics collapse
   transfers—in one self-contained theorem.

All definitions and proofs rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Bounded Reverse-Mathematics Collapse Transfers (`VL`, `VNL`, `VNC²`, `V¹`) -/

/-- If `VL` proves every instance of `VNL`'s `CONN` axiom (`connForm`), then every `VNLProof`
sequent derivation translates into a `VLProof` derivation. -/
theorem vnl_to_vl_of_conn
    (hCONN : ∀ (E Y : Nat) (aTerm sTerm : NumTerm),
      Y ≠ E → aTerm.hasStrVar Y = false → sTerm.hasStrVar Y = false →
      Nonempty (VLProof [] [] [.bExStr Y (pathLenTerm aTerm sTerm) (connForm E Y aTerm sTerm)]))
    {L : List (Nat × NumTerm)} {Γ : List SigmaB0Form} {Δ : List SigmaB1Form}
    (π : VNLProof L Γ Δ) : Nonempty (VLProof L Γ Δ) := by
  induction π with
  | ofV0 p => exact ⟨.ofV0 p⟩
  | ofV0Ext p => exact ⟨.ofV0Ext p⟩
  | lenAx X t h => exact ⟨.lenAx X t h⟩
  | weakLen p _ ih => exact ih.map (.weakLen p)
  | weakL φ _ ih => exact ih.map (.weakL φ)
  | weakR δ _ ih => exact ih.map (.weakR δ)
  | contrL φ _ ih => exact ih.map (.contrL φ)
  | contrR δ _ ih => exact ih.map (.contrR δ)
  | exchL φ ψ _ ih => exact ih.map (.exchL φ ψ)
  | exchR δ₁ δ₂ _ ih => exact ih.map (.exchR δ₁ δ₂)
  | exStrR Y t φ F hlen _ ih => exact ih.map (.exStrR Y t φ F hlen)
  | exStrRename Y Z t φ h _ ih => exact ih.map (.exStrRename Y Z t φ h)
  | comp Y t ψ x hx hYt hYψ => exact ⟨.comp Y t ψ x hx hYt hYψ⟩
  | cutSigmaB0 φ _ _ ih1 ih2 =>
      rcases ih1 with ⟨p1⟩; rcases ih2 with ⟨p2⟩; exact ⟨.cutSigmaB0 φ p1 p2⟩
  | cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ _ _ ih1 ih2 =>
      rcases ih1 with ⟨p1⟩; rcases ih2 with ⟨p2⟩
      exact ⟨.cutSigmaB1 Y Z t φ hZL hZt hZΓ hZΔ hZφ p1 p2⟩
  | numOnesAx hT => cases hT
  | bfvAx hT => cases hT
  | pathAx hT => cases hT
  | @connAx L' Γ' Δ' _ E Y aTerm sTerm hYE hYa hYs =>
      rcases hCONN E Y aTerm sTerm hYE hYa hYs with ⟨pc⟩
      exact ⟨cnLiftSingleton L' Γ' Δ' pc⟩
  | matPowAx hT => cases hT
  | indSigmaB1 hT => cases hT

/-- **Bounded Reverse-Mathematics Collapse (`VL =_{Σ^B_1} VNL → L = NL`):**
If `VL` proves every `VNL`-provable `Σ^B_1` string-existence sentence, then every nondeterministic
logspace language (`InNL L`) is decidable in deterministic logspace (`InL L`). -/
theorem vl_eq_vnl_implies_l_eq_nl
    (hEq : ∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
      Nonempty (VNLProof [] [] [.bExStr 1 lenTerm φ]) →
      Nonempty (VLProof [] [] [.bExStr 1 lenTerm φ])) :
    ∀ L : Word → Bool, InNL L → InL L := by
  intro L hL
  obtain ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, hπ, hcorr⟩ := inNL_to_provablyDefinesLang_vnl hL
  exact vl_defines_to_inL ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, hEq lenTerm φ hπ, hcorr⟩

/-- **Axiomatic Collapse (`VL ⊢ CONN → L = NL`):**
If `VL` proves the directed-graph reachability axiom `CONN`, then `VL` proves every theorem of
`VNL` and hence `NL` collapses to `L`. -/
theorem vl_proves_conn_implies_l_eq_nl
    (hCONN : ∀ (E Y : Nat) (aTerm sTerm : NumTerm),
      Y ≠ E → aTerm.hasStrVar Y = false → sTerm.hasStrVar Y = false →
      Nonempty (VLProof [] [] [.bExStr Y (pathLenTerm aTerm sTerm) (connForm E Y aTerm sTerm)])) :
    ∀ L : Word → Bool, InNL L → InL L :=
  vl_eq_vnl_implies_l_eq_nl fun _ _ ⟨π⟩ => vnl_to_vl_of_conn hCONN π

/-- **Bounded Reverse-Mathematics Collapse (`VNL =_{Σ^B_1} V¹ → NL = P`):**
If `VNL` proves every `V¹`-provable `Σ^B_1` string-existence sentence, then every polynomial-time
clocked `BinaryMachine` language (`InBM_P L`) lies in nondeterministic logspace (`InNL L`). -/
theorem vnl_eq_v1_implies_nl_eq_p
    (hEq : ∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
      Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
      Nonempty (VNLProof [] [] [.bExStr 1 lenTerm φ])) :
    ∀ L : Word → Bool, InBM_P L → InNL L := by
  intro L hL
  obtain ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, hπ, hcorr⟩ :=
    (inBM_P_iff_provablyDefinesLang_v1 L).mp hL
  exact vnl_defines_to_inNL ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, hEq lenTerm φ hπ, hcorr⟩

/-- **Bounded Reverse-Mathematics Collapse (`VL =_{Σ^B_1} V¹ → L = P`):**
If `VL` proves every `V¹`-provable `Σ^B_1` string-existence sentence, then every polynomial-time
clocked `BinaryMachine` language (`InBM_P L`) lies in deterministic logspace (`InL L`). -/
theorem vl_eq_v1_implies_l_eq_p
    (hEq : ∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
      Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
      Nonempty (VLProof [] [] [.bExStr 1 lenTerm φ])) :
    ∀ L : Word → Bool, InBM_P L → InL L := by
  intro L hL
  obtain ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, hπ, hcorr⟩ :=
    (inBM_P_iff_provablyDefinesLang_v1 L).mp hL
  exact vl_defines_to_inL ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, hEq lenTerm φ hπ, hcorr⟩

/-- **Bounded Reverse-Mathematics Collapse (`VNC² =_{Σ^B_1} V¹ → NC² = P`):**
If `VNC²` proves every `V¹`-provable `Σ^B_1` string-existence sentence, then every polynomial-time
clocked `BinaryMachine` language (`InBM_P L`) lies in uniform `NC²` (`InNC2 L` and
`InNC2Circuit L`). -/
theorem vnc2_eq_v1_implies_nc2_eq_p
    (hEq : ∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
      Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
      Nonempty (VNC2Proof [] [] [.bExStr 1 lenTerm φ])) :
    ∀ L : Word → Bool, InBM_P L → InNC2 L ∧ InNC2Circuit L := by
  intro L hL
  obtain ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, hπ, hcorr⟩ :=
    (inBM_P_iff_provablyDefinesLang_v1 L).mp hL
  have hdef : ProvablyDefinesLangCN .vnc2 L :=
    ⟨lenTerm, outTerm, φ, h1, h2, h3, h4, hEq lenTerm φ hπ, hcorr⟩
  have hCirc : InNC2Circuit L := vnc2_defines_to_inNC2Circuit hdef
  exact ⟨⟨hCirc, hdef⟩, hCirc⟩

/-! ## Section 2: Complete Seven-Tier Uniform Complexity Tower -/

/-- **Complete Seven-Tier Uniform Complexity Hierarchy
(`AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`):**
Unifies the unconditional Ajtai/Parity separation `InUniformAC0 ⊊ InUniformTC0` with the full
inclusion tower through `NC¹`, deterministic logspace `L`, nondeterministic logspace `NL = coNL`,
Savitch `NC²`, and polynomial time `P`. -/
theorem cook_nguyen_seven_tier_complexity_tower :
    (∀ L, InUniformAC0 L → InUniformTC0 L) ∧
    (InUniformTC0 AC0ParityLowerBound.parityWord ∧
      ¬ InUniformAC0 AC0ParityLowerBound.parityWord) ∧
    (∀ L, InUniformTC0 L → InUniformNC1 L) ∧
    (∀ L, InUniformNC1 L → InL L) ∧
    (∀ L, InL L → InNL L) ∧
    (∀ L, InNL L ↔ InNL (fun x => !L x)) ∧
    (∀ L, InNL L → InNC2 L) ∧
    (∀ L, InNL L → InNC2Circuit L) ∧
    (∀ L, InNC2 L → InBM_P L) :=
  ⟨ac0_strictly_below_tc0_sub_nc1_sub_p.1,
   ac0_strictly_below_tc0_sub_nc1_sub_p.2.2.2,
   ac0_strictly_below_tc0_sub_nc1_sub_p.2.1,
   inUniformNC1_subset_inL,
   inL_subset_inNL,
   inNL_eq_coNL,
   inNL_subset_inNC2,
   inNL_subset_inNC2Circuit,
   inNC2_subset_inBM_P⟩

/-! ## Section 3: Grand Synthesis — Seven-Tier Cook–Nguyen Lattice & `U¹₂`/`V¹₂` Tower Atlas -/

/-- **Grand Synthesis — Complete Seven-Tier Cook–Nguyen Bounded Arithmetic Lattice & Buss
`U¹₂`/`V¹₂` Tower Atlas:**
`V⁰ (= AC⁰) ⊊ VTC⁰ (= TC⁰) ⊆ VNC¹ (= NC¹) ⊆ VL (= L) ⊆ VNL (= NL = coNL)`
`⊆ VNC² (⊆ NC²) ⊆ V¹ (= P) ⊆ U¹₂ (= PSPACE) ⊆ V¹₂ (= EXP)`.

Packages all five verified pillars:
1. Complete nine-level syntactic inclusion chain (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹`
   with unconditional `V⁰ ⊊ VTC⁰` and direct `VTC⁰ ⊆ VNL` counting, plus Buss's
   `V¹ ⊆ U¹₂ ⊆ V¹₂`) and standard-model soundness for every theory;
2. Immerman–Szelepcsényi (`NL = coNL`) inside `VNL`: inductive counting proof of `coSTCONN`,
   dual reachability/non-reachability certification, `Π^B_1` path refutation reflection,
   negation closure of `VNL`-provable `Σ^B_1` definability, and `InNL = coNL`;
3. Exact constructive `Σ^B_1` witnessing and complexity characterizations across every tier
   (`V⁰ → AC⁰`, `VTC⁰ → TC⁰`, `VNC¹ → NC¹`, `VL ↔ L`, `VNL ↔ NL`, `VNC² ↔ InNC2`, `V¹ ↔ P`,
   `U¹₂ → PSPACE`, `V¹₂ → EXP`);
4. The complete uniform complexity tower `AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`;
5. All bounded reverse-mathematics collapse transfers (`VTC⁰ = VNC¹ / VTC⁰ ⊢ BFV → NC¹ = TC⁰`,
   `VTC⁰ = V¹ → P = TC⁰`, `VNC¹ = V¹ → P = NC¹`, `VL = VNL / VL ⊢ CONN → L = NL`,
   `VNL = V¹ → NL = P`, `VL = V¹ → L = P`, `VNC² = V¹ → NC² = P`,
   `V¹ = U¹₂ → P = PSPACE`, and `U¹₂ = V¹₂ → PSPACE = EXP`). -/
theorem cook_nguyen_seven_tier_lattice_atlas :
    -- (1) Syntactic tower `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ VL ⊆ VNL ⊆ VNC² ⊆ V¹ ⊆ U¹₂ ⊆ V¹₂` & soundness
    (((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
      Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (VLProof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNLProof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VLProof L Γ Δ) → Nonempty (VNLProof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNLProof L Γ Δ) → Nonempty (VNC2Proof L Γ Δ)) ∧
      (∀ L Γ Δ, Nonempty (VNC2Proof L Γ Δ) → Nonempty (V1Proof L Γ Δ)) ∧
      (∀ (S : Nat → Bool) Γ Δ,
        Nonempty (PNP.SecondOrderPSpaceExpArith.V1Proof S Γ Δ) →
        Nonempty (PNP.SecondOrderPSpaceExpArith.U12Proof Γ Δ)) ∧
      (∀ Γ Δ,
        Nonempty (PNP.SecondOrderPSpaceExpArith.U12Proof Γ Δ) →
        Nonempty (PNP.SecondOrderPSpaceExpArith.V12Proof Γ Δ))) ∧
     ((∀ (T : CookNguyenTheory) L Γ Δ,
        CookNguyenProof T L Γ Δ → ∀ ρ σ, satSigmaB1Sequent ρ σ L Γ Δ) ∧
      (∀ Γ Δ, PNP.SecondOrderPSpaceExpArith.V12Proof Γ Δ → ∀ ρ σ,
        (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
        ∃ δ ∈ Δ, PNP.SecondOrderPSpaceExpArith.SOSat ρ σ δ.toSO))) ∧
    -- (2) Immerman–Szelepcsényi (`NL = coNL`) inside `VNL`
    ((∀ (E W : Nat) (aTerm sTerm tTerm : NumTerm),
        W ≠ E → aTerm.hasStrVar W = false → sTerm.hasStrVar W = false →
        tTerm.hasStrVar W = false →
        Nonempty (VNLProof [] [.lt sTerm aTerm, .lt tTerm aTerm]
          [.bExStr W (certLenTerm aTerm)
            (.or (reachCertForm E W aTerm sTerm tTerm)
                 (nonReachCertForm E W aTerm sTerm tTerm))])) ∧
     (∀ (E W P : Nat) (aTerm lTerm sTerm tTerm : NumTerm),
        Nonempty (VNLProof []
          [nonReachCertForm E W aTerm sTerm tTerm, .lt sTerm aTerm, .lt tTerm aTerm,
           isPathForm E P aTerm lTerm sTerm tTerm]
          [])) ∧
     (∀ L, ProvablyDefinesLangCN .vnl L → ProvablyDefinesLangCN .vnl (fun x => !L x)) ∧
     (∀ L, InNL L ↔ InNL (fun x => !L x))) ∧
    -- (3) Exact witnessing & characterizations across all tiers
    ((∀ lenTerm φ, V0CalcProof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, AC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ lenTerm φ, VTC0Proof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, TC0Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ lenTerm φ, VNC1Proof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, NC1Witnessable G (fun n => lenTerm.evalLen (fun _ => 0) (singleLen n)) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ lenTerm φ, VLProof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, LogSpaceWitnessable G (closedNumTermLenFn lenTerm) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ lenTerm φ, VNLProof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, NLWitnessable G (closedNumTermLenFn lenTerm) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ lenTerm φ, VNC2Proof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, NC2Witnessable G (closedNumTermLenFn lenTerm) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ lenTerm φ, V1Proof [] [] [.bExStr 1 lenTerm φ] →
        ∃ G, InBM_FP G ∧
          (∀ x, (G x).length = lenTerm.eval (fun _ => 0) (singleStr x)) ∧
          ∀ x, satSigmaB0 (fun _ => 0) (updateEnv (singleStr x) 1 (G x)) φ = true) ∧
     (∀ L, InL L ↔ ProvablyDefinesLangCN .vl L) ∧
     (∀ L, InNL L ↔ ProvablyDefinesLangCN .vnl L) ∧
     (∀ L, InNC2 L ↔ ProvablyDefinesLangCN .vnc2 L) ∧
     (∀ L, InBM_P L ↔ ProvablyDefinesLang .v1 L) ∧
     (∀ Γ X t φ, PNP.SecondOrderPSpaceExpArith.U12Proof Γ [.ex X t φ] →
        ∃ W : PNP.SecondOrderPSpaceExpArith.PSpaceWitness, W.len = t ∧
          ∀ ρ σ, (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
            satSigmaB0 ρ (updateEnv σ X
              (PNP.SecondOrderPSpaceExpArith.tab (t.eval ρ σ) (W.prog.sem ρ σ))) φ = true) ∧
     (∀ Γ X t φ, PNP.SecondOrderPSpaceExpArith.V12Proof Γ [.ex X t φ] →
        ∃ W : PNP.SecondOrderPSpaceExpArith.ExpTimeWitness, W.len = t ∧
          ∀ ρ σ, (∀ γ ∈ Γ, satSigmaB0 ρ σ γ = true) →
            satSigmaB0 ρ (updateEnv σ X
              (PNP.SecondOrderPSpaceExpArith.tab (t.eval ρ σ) (W.prog.sem ρ σ))) φ = true)) ∧
    -- (4) Complete uniform complexity tower `AC⁰ ⊊ TC⁰ ⊆ NC¹ ⊆ L ⊆ NL = coNL ⊆ NC² ⊆ P`
    ((∀ L, InUniformAC0 L → InUniformTC0 L) ∧
     (InUniformTC0 AC0ParityLowerBound.parityWord ∧
       ¬ InUniformAC0 AC0ParityLowerBound.parityWord) ∧
     (∀ L, InUniformTC0 L → InUniformNC1 L) ∧
     (∀ L, InUniformNC1 L → InL L) ∧
     (∀ L, InL L → InNL L) ∧
     (∀ L, InNL L ↔ InNL (fun x => !L x)) ∧
     (∀ L, InNL L → InNC2 L) ∧
     (∀ L, InNL L → InNC2Circuit L) ∧
     (∀ L, InNC2 L → InBM_P L)) ∧
    -- (5) Bounded reverse-mathematics collapse transfers
    (((∀ lenTerm φ, Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VTC0Proof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InUniformNC1 L →
          InUniformTC0 L ∧ PNP.ThresholdAndNaturalProofsFrontier.InTC0 L) ∧
     ((∀ lenTerm φ, Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VTC0Proof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InBM_P L →
          InUniformTC0 L ∧ PNP.ThresholdAndNaturalProofsFrontier.InTC0 L) ∧
     ((∀ lenTerm φ, Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InBM_P L → InUniformNC1 L ∧ InNC1 L) ∧
     ((∀ lenTerm φ, Nonempty (VNLProof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VLProof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InNL L → InL L) ∧
     ((∀ E Y aTerm sTerm, Y ≠ E → aTerm.hasStrVar Y = false → sTerm.hasStrVar Y = false →
        Nonempty (VLProof [] [] [.bExStr Y (pathLenTerm aTerm sTerm)
          (connForm E Y aTerm sTerm)])) →
        ∀ L, InNL L → InL L) ∧
     ((∀ lenTerm φ, Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VNLProof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InBM_P L → InNL L) ∧
     ((∀ lenTerm φ, Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VLProof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InBM_P L → InL L) ∧
     ((∀ lenTerm φ, Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VNC2Proof [] [] [.bExStr 1 lenTerm φ])) →
        ∀ L, InBM_P L → InNC2 L ∧ InNC2Circuit L) ∧
     (∀ S, (∀ X t φ,
        Nonempty (PNP.SecondOrderPSpaceExpArith.U12Proof [] [.ex X t φ]) →
        Nonempty (PNP.SecondOrderPSpaceExpArith.V1Proof S [] [.ex X t φ])) →
        ∃ W : PNP.SecondOrderPSpaceExpArith.PTimeWitness S,
          ∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
            let ρ : Nat → Nat := fun i => if i = 0 then 2 ^ qs.length else 0
            let σ : Nat → Word := fun i =>
              if i = 0 then PNP.SecondOrderPSpaceExpArith.qbfMatrixWord qs f
              else if i = 1 then PNP.SecondOrderPSpaceExpArith.qbfQuantWord qs else []
            W.prog.sem ρ σ 1 = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
     ((∀ X t φ,
        Nonempty (PNP.SecondOrderPSpaceExpArith.V12Proof [] [.ex X t φ]) →
        Nonempty (PNP.SecondOrderPSpaceExpArith.U12Proof [] [.ex X t φ])) →
        ∀ ν, PNP.SecondOrderPSpaceExpArith.TransFresh ν →
          ∃ W : PNP.SecondOrderPSpaceExpArith.PSpaceWitness,
            W.len = PNP.SecondOrderPSpaceExpArith.expLen ∧
            ∀ ρ σ e, e ≤ ρ 1 →
              PNP.SecondOrderPSpaceExpArith.rowOf
                (PNP.SecondOrderPSpaceExpArith.tab
                  (PNP.SecondOrderPSpaceExpArith.expLen.eval ρ σ) (W.prog.sem ρ σ))
                (ρ 0) e =
                PNP.SecondOrderPSpaceExpArith.traceRow ν ρ σ e)) :=
  ⟨⟨⟨fun _ _ _ => Nonempty.map v0_sub_vtc0,
     v0_strictly_below_vtc0.2.2.1,
     v0_strictly_below_vtc0.2.2.2.1,
     fun _ _ _ => Nonempty.map vtc0_sub_vnc1,
     fun _ _ _ => Nonempty.map vnc1_sub_vl,
     fun _ _ _ => Nonempty.map vtc0_sub_vnl,
     fun _ _ _ => Nonempty.map vl_sub_vnl,
     fun _ _ _ => Nonempty.map vnl_sub_vnc2,
     fun _ _ _ => Nonempty.map vnc2_to_v1Proof,
     fun _ _ _ ⟨q⟩ => ⟨PNP.SecondOrderPSpaceExpArith.v1_to_u12 q⟩,
     fun _ _ ⟨q⟩ => ⟨PNP.SecondOrderPSpaceExpArith.u12_to_v12 q⟩⟩,
    ⟨fun _ _ _ _ π => cookNguyenProof_sound π,
     fun _ _ q => PNP.SecondOrderPSpaceExpArith.v12_sound q⟩⟩,
   ⟨fun E W a s t h1 h2 h3 h4 => ⟨vnl_proves_immerman_szelepcsenyi E W a s t h1 h2 h3 h4⟩,
    fun E W P a l s t => ⟨vnl_proves_coSTCONN_reflection E W P a l s t⟩,
    fun _ h => vnl_sigmaB1_closed_under_negation h,
    inNL_eq_coNL⟩,
   ⟨v0Calc_sigmaB1_witnessing_in_ac0,
    vtc0_sigmaB1_witnessing_in_tc0,
    vnc1_sigmaB1_witnessing_in_nc1,
    vl_sigmaB1_witnessing_in_L,
    vnl_sigmaB1_witnessing_in_NL,
    vnc2_sigmaB1_witnessing_in_NC2,
    v1_sigmaB1_witnessing_in_bm_fp,
    vl_characterizes_L,
    vnl_characterizes_NL,
    vnc2_defines_iff_inNC2,
    inBM_P_iff_provablyDefinesLang_v1,
    fun _ _ _ _ q => PNP.SecondOrderPSpaceExpArith.u12_sigma11b_witnessing_pspace q,
    fun _ _ _ _ q => PNP.SecondOrderPSpaceExpArith.v12_sigma11b_witnessing_exp q⟩,
   cook_nguyen_seven_tier_complexity_tower,
   ⟨vtc0_eq_vnc1_implies_nc1_eq_tc0,
    vtc0_eq_v1_implies_p_eq_tc0,
    vnc1_eq_v1_implies_p_eq_nc1,
    vl_eq_vnl_implies_l_eq_nl,
    vl_proves_conn_implies_l_eq_nl,
    vnl_eq_v1_implies_nl_eq_p,
    vl_eq_v1_implies_l_eq_p,
    vnc2_eq_v1_implies_nc2_eq_p,
    fun S hEq => (PNP.SecondOrderPSpaceExpArith.v1_eq_u12_implies_p_eq_pspace S hEq).1,
    fun hEq ν hν => PNP.SecondOrderPSpaceExpArith.u12_eq_v12_implies_pspace_eq_exp hEq ν hν⟩⟩

end PNP.VLVNLSecondOrder
