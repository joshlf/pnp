/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VTC0PKTReflectionTheorem
import PNP.VTC0ToTC0FregeTranslation
import PNP.VNC1FregeReflectionTheorem
import PNP.SecondOrderBoundedArithHierarchy

/-!
# Cook–Nguyen Chapters IX–X: Bidirectional `VTC⁰ ↔ PKT` & `VNC¹ ↔ Frege` Reflection Atlas

This module unites the forward propositional translations (`VTC⁰ → PKT` and
`VNC¹ → NC¹-Frege ≡_p Frege`) with the converse bounded-arithmetic reflection theorems
(`VTC⁰ ⊢ RFN_d(PKT)` and `VNC¹ ⊢ RFN(NC¹-Frege / Frege)`), completing the Cook–Nguyen
(2010, Chapters IX–X) correspondence:

1. **Converse Reflection Certificates & Soundness (`Section 1`):**
   - Packages `vtc0_pkt_reflection_cert` (`VTC⁰ ⊢ RFN_d(PKT)`) and `vnc1_frege_reflection_cert`
     (`VNC¹ ⊢ RFN(NC¹-Frege / Frege)`), and deduces `pkt_refutation_sound_via_vtc0_rfn` from
     `vtc0_proves_pkt_reflection`, `vtc0_sound`, and `pktCode_adequate`.
2. **Reflection-Driven `p`-Simulation & `PKT` Self-Reflection (`Section 2`):**
   - Defines two-sorted `Σ^B_0` proof-system codings (`VTC0CodedSystem`), proves the general
     Cook–Nguyen Ch. X §2 simulation theorem `vtc0_rfn_implies_pkt_p_simulates` (`VTC⁰ ⊢ RFN(S)`
     implies `TC⁰-Frege` `p`-simulates `S`), and instantiates it at `pktVTC0CodedSystem d` to
     obtain `tc0_frege_self_reflection` (`PKT` proves constant-depth polynomial-size `RFN_d(PKT)`
     and self-simulates via cut).
3. **`NC¹`-Frege Self-Reflection & Conditional Collapse Corollaries (`Section 3`):**
   - Proves `nc1_frege_self_reflection` (`NC¹`-Frege proves `O(log n)`-depth polynomial-size
     `RFN(NC¹-Frege)` and self-reflects across `logDepthFregeCNFSystem`, `dagFregeCNFSystem`, and
     `treeFregeCNFSystem`), together with `vtc0_proves_nc1_rfn_implies_tc0_frege_simulates_frege`,
     `vtc0_eq_vnc1_implies_tc0_frege_equiv_frege_reflection`, and
     `vtc0_proves_bfv_implies_nc1_eq_tc0_and_pkt_rfn`.
4. **Grand Cook–Nguyen Correspondence Synthesis (`Section 4`):**
   - Bundles the entire Chapter IX–X hierarchy, lower-bound transfer theorems, reflection
     certificates, self-reflection laws, unconditional `AC⁰-Frege ⊊_p TC⁰-Frege` & `V⁰ ⊊ VTC⁰`
     separations, and conditional `TC⁰-Frege ≡_p Frege` / `NC¹ = TC⁰` collapse equivalences in
     `cook_nguyen_vtc0_vnc1_propositional_correspondence_atlas`.
-/

namespace PNP.VTC0AndVNC1FregeReflection

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.ParisWilkieAC0FregeIndependence
open PNP.ThresholdAndNaturalProofsFrontier (InTC0)
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem)
open PNP.BussFregePHP (PSimulates cnfSize length_lt_cnfSize cnfSize_append pkFregeSystem)
open PNP.SecondOrderBoundedArith
open PNP.TC0Frege
open PNP.VTC0ToTC0FregeTranslation
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.VNC1ToFregeTranslation

open PNP.VTC0PKTReflection
  ( sAlpha sCPos sCNeg vN vC vF vSm1 vM pktStride mem2D
    pktLenCtx pktSatCNF pktValidCode pktValidCode_hasStrVar_alpha
    pktEncodeRho pktEncodeProofSigma pktEncodeSigma pktEncodeProofSigma_len
    pktLookup_sCPos pktLookup_sCNeg pktCode_adequate )

open PNP.VNC1FregeReflection
  ( nvN nvC nvA nvM nc1TwoA nc1GridLen nc1LenCtx nc1ValidCode nc1ValidCode_hasStrVar_alpha
    nc1EncodeRho nc1EncodeSigma nc1Code_adequate nc1Code_adequate_logDepth
    nc1WordCPos nc1WordCNeg nc1Tab2D nc1Tab2D_length nc1Tab2D_lookup
    nsInCnfAnd nsClauseRoot nsInClause )

/-! ## Section 1: Reflection Certificates & Soundness via Bounded Arithmetic -/

/-- Bundled Cook–Nguyen Ch. X §2 reflection certificate for depth-`≤ d` `TC⁰`-Frege (`PKT`) in
`VTC⁰`, recording the length context, validity/CNF formulas, polynomial two-sorted proof coding,
both `VTC⁰` reflection proofs, and semantic CNF soundness deduced through `VTC⁰` soundness. -/
structure VTC0ReflectionCert (d : Nat) where
  lenCtx : List (Nat × NumTerm)
  validCode : SigmaB0Form
  satCNF : SigmaB0Form
  encodeRho : {n : Nat} → {cnf : CNF n} → PKTRefutation cnf d → Nat → Nat
  encodeSigma : {n : Nat} → {cnf : CNF n} → PKTRefutation cnf d → Assignment n → Nat → Word
  adequate : ∀ {n : Nat} {cnf : CNF n} (π : PKTRefutation cnf d) (a : Assignment n),
    (∀ x, encodeRho π x ≤ π.symbolSize + cnf.length + n + 2) ∧
    (∀ p ∈ lenCtx, (encodeSigma π a p.1).length = p.2.eval (encodeRho π) (encodeSigma π a)) ∧
    satSigmaB0 (encodeRho π) (encodeSigma π a) validCode = true ∧
    (cnf.eval a = true ↔ satSigmaB0 (encodeRho π) (encodeSigma π a) satCNF = true)
  rfnProof : VTC0Proof lenCtx [validCode, satCNF] []
  rfnImpProof : VTC0Proof lenCtx [validCode] [.s0 (.neg satCNF)]
  soundFromRfn : ∀ {n : Nat} {cnf : CNF n}, PKTRefutation cnf d → cnf.Unsatisfiable

/-- **`VTC⁰ ⊢ RFN_d(PKT)`** (sequent form): delegates directly to the constructive `VTC⁰`
proof in `PNP.VTC0PKTReflection`. -/
def vtc0_proves_pkt_reflection (d : Nat) :
    VTC0Proof (pktLenCtx d) [pktValidCode d, pktSatCNF] [] :=
  PNP.VTC0PKTReflection.vtc0_proves_pkt_reflection d

/-- Implicational form of `VTC⁰ ⊢ RFN_d(PKT)`:
`pktLenCtx d; [pktValidCode d] ⊢ [.s0 (.neg pktSatCNF)]`. -/
def vtc0_proves_pkt_reflection_imp (d : Nat) :
    VTC0Proof (pktLenCtx d) [pktValidCode d] [.s0 (.neg pktSatCNF)] :=
  PNP.VTC0PKTReflection.vtc0_proves_pkt_reflection_imp d

/-- Semantic soundness of depth-`≤ d` `TC⁰`-Frege (`PKTRefutation cnf d`) deduced directly from
`vtc0_proves_pkt_reflection d`, `vtc0_sound`, and `pktCode_adequate`. -/
theorem pkt_refutation_sound_via_vtc0_rfn {n d : Nat} {cnf : CNF n} (π : PKTRefutation cnf d) :
    cnf.Unsatisfiable := by
  intro a
  cases hsat : cnf.eval a
  · rfl
  · obtain ⟨_, hlen, hval, hcnf⟩ := pktCode_adequate π a
    have hs := vtc0_sound (vtc0_proves_pkt_reflection d) (pktEncodeRho π) (pktEncodeSigma π a)
      (fun p hp => hlen p hp)
      (fun γ hγ => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
        rcases hγ with rfl | rfl
        · exact hval
        · exact hcnf.mp hsat)
    rcases hs with ⟨_, hmem, _⟩
    cases hmem

/-- Constructive `VTC⁰ ⊢ RFN_d(PKT)` certificate for every depth bound `d`. -/
def vtc0_pkt_reflection_cert (d : Nat) : VTC0ReflectionCert d where
  lenCtx := pktLenCtx d
  validCode := pktValidCode d
  satCNF := pktSatCNF
  encodeRho := pktEncodeRho
  encodeSigma := pktEncodeSigma
  adequate := fun π a => pktCode_adequate π a
  rfnProof := vtc0_proves_pkt_reflection d
  rfnImpProof := vtc0_proves_pkt_reflection_imp d
  soundFromRfn := fun π => pkt_refutation_sound_via_vtc0_rfn π

/-- **`VNC¹ ⊢ RFN(NC¹-Frege)`**: delegates to `PNP.VNC1FregeReflection`. -/
def vnc1_proves_nc1_frege_reflection :
    VNC1Proof nc1LenCtx [nc1ValidCode, pktSatCNF] [] :=
  PNP.VNC1FregeReflection.vnc1_proves_nc1_frege_reflection

/-- Implicational form of `VNC¹ ⊢ RFN(NC¹-Frege)`. -/
def vnc1_proves_nc1_frege_reflection_imp :
    VNC1Proof nc1LenCtx [nc1ValidCode] [.s0 (.neg pktSatCNF)] :=
  PNP.VNC1FregeReflection.vnc1_proves_nc1_frege_reflection_imp

/-- **`VNC¹ ⊢ RFN(Frege)`**: delegates to `PNP.VNC1FregeReflection`. -/
def vnc1_proves_frege_reflection :
    VNC1Proof nc1LenCtx [nc1ValidCode, pktSatCNF] [] :=
  PNP.VNC1FregeReflection.vnc1_proves_frege_reflection

/-- Implicational form of `VNC¹ ⊢ RFN(Frege)`. -/
def vnc1_proves_frege_reflection_imp :
    VNC1Proof nc1LenCtx [nc1ValidCode] [.s0 (.neg pktSatCNF)] :=
  PNP.VNC1FregeReflection.vnc1_proves_frege_reflection_imp

/-- Soundness of `logDepthFregeCNFSystem C₁ C₂` via `vnc1_proves_nc1_frege_reflection`. -/
theorem nc1_frege_refutation_sound_via_vnc1_rfn {C₁ C₂ n : Nat} {cnf : CNF n}
    (π : (logDepthFregeCNFSystem C₁ C₂).Proof cnf) : cnf.Unsatisfiable :=
  PNP.VNC1FregeReflection.nc1_frege_refutation_sound_via_vnc1_rfn π

/-- Soundness of unrestricted `dagFregeCNFSystem` and `treeFregeCNFSystem` via
`vnc1_proves_frege_reflection`. -/
theorem frege_refutation_sound_via_vnc1_rfn {n : Nat} {cnf : CNF n} :
    (dagFregeCNFSystem.Proof cnf → cnf.Unsatisfiable) ∧
    (treeFregeCNFSystem.Proof cnf → cnf.Unsatisfiable) :=
  PNP.VNC1FregeReflection.frege_refutation_sound_via_vnc1_rfn

/-- Bundled Cook–Nguyen Ch. X §3 reflection certificate for `NC¹`-Frege (`logDepthFregeCNFSystem`)
and unrestricted propositional Frege (`dagFregeCNFSystem` / `treeFregeCNFSystem`) inside `VNC¹`. -/
structure VNC1ReflectionCert where
  lenCtx : List (Nat × NumTerm)
  validCode : SigmaB0Form
  satCNF : SigmaB0Form
  encodeRho : {n : Nat} → {cnf : CNF n} → DAGFregeProof (.neg (cnfToBalBForm cnf)) → Nat → Nat
  encodeSigma : {n : Nat} → {cnf : CNF n} →
    DAGFregeProof (.neg (cnfToBalBForm cnf)) → (Fin n → Bool) → Nat → Word
  adequate : ∀ {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool),
    (∀ x, encodeRho π x ≤ max 64 (2 * 4 ^ π.dagMaxDepth) + π.dagSize + cnf.length + n) ∧
    (∀ p ∈ lenCtx, (encodeSigma π α p.1).length = p.2.eval (encodeRho π) (encodeSigma π α)) ∧
    satSigmaB0 (encodeRho π) (encodeSigma π α) validCode = true ∧
    (cnf.eval α = true ↔ satSigmaB0 (encodeRho π) (encodeSigma π α) satCNF = true)
  adequateLogDepth : ∀ {C₁ C₂ n : Nat} {cnf : CNF n}
    (π : (logDepthFregeCNFSystem C₁ C₂).Proof cnf) (α : Fin n → Bool),
    (∀ x, encodeRho π.1 x ≤
        64 + 2 * 4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁) + π.1.dagSize + cnf.length + n) ∧
    (∀ p ∈ lenCtx,
      (encodeSigma π.1 α p.1).length = p.2.eval (encodeRho π.1) (encodeSigma π.1 α)) ∧
    satSigmaB0 (encodeRho π.1) (encodeSigma π.1 α) validCode = true ∧
    (cnf.eval α = true ↔ satSigmaB0 (encodeRho π.1) (encodeSigma π.1 α) satCNF = true)
  rfnNC1Proof : VNC1Proof lenCtx [validCode, satCNF] []
  rfnNC1ImpProof : VNC1Proof lenCtx [validCode] [.s0 (.neg satCNF)]
  rfnFregeProof : VNC1Proof lenCtx [validCode, satCNF] []
  rfnFregeImpProof : VNC1Proof lenCtx [validCode] [.s0 (.neg satCNF)]
  soundNC1FromRfn : ∀ {C₁ C₂ n : Nat} {cnf : CNF n},
    (logDepthFregeCNFSystem C₁ C₂).Proof cnf → cnf.Unsatisfiable
  soundFregeFromRfn : ∀ {n : Nat} {cnf : CNF n},
    (dagFregeCNFSystem.Proof cnf → cnf.Unsatisfiable) ∧
    (treeFregeCNFSystem.Proof cnf → cnf.Unsatisfiable)

/-- Constructive `VNC¹ ⊢ RFN(NC¹-Frege / Frege)` certificate. -/
def vnc1_frege_reflection_cert : VNC1ReflectionCert where
  lenCtx := nc1LenCtx
  validCode := nc1ValidCode
  satCNF := pktSatCNF
  encodeRho := nc1EncodeRho
  encodeSigma := nc1EncodeSigma
  adequate := fun π α => nc1Code_adequate π α
  adequateLogDepth := fun π α => nc1Code_adequate_logDepth π α
  rfnNC1Proof := vnc1_proves_nc1_frege_reflection
  rfnNC1ImpProof := vnc1_proves_nc1_frege_reflection_imp
  rfnFregeProof := vnc1_proves_frege_reflection
  rfnFregeImpProof := vnc1_proves_frege_reflection_imp
  soundNC1FromRfn := fun π => nc1_frege_refutation_sound_via_vnc1_rfn π
  soundFregeFromRfn := frege_refutation_sound_via_vnc1_rfn

/-! ## Section 2: Coded Systems, `VTC⁰ ⊢ RFN(S) ⇒ PKT` Simulation, & `PKT` Self-Reflection -/

private theorem length_le_cnfSize {n : Nat} : ∀ cnf : CNF n, cnf.length ≤ cnfSize cnf
  | [] => Nat.le_refl 0
  | c :: cs => by
      have ih := length_le_cnfSize cs
      simp only [List.length_cons, cnfSize]
      omega

private theorem numTerm_eval_updateStr_fresh (σ : Nat → Word) (Y : Nat) (w : Word)
    (ρ : Nat → Nat) :
    ∀ t : NumTerm, t.hasStrVar Y = false → t.eval ρ (updateEnv σ Y w) = t.eval ρ σ
  | .var _, _ | .zero, _ | .one, _ => rfl
  | .len X, h => by
      simp only [NumTerm.hasStrVar, decide_eq_false_iff_not] at h
      simp only [NumTerm.eval, NumTerm.evalLen, updateEnv_ne _ _ h]
  | .add t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      change t₁.eval ρ (updateEnv σ Y w) + t₂.eval ρ (updateEnv σ Y w) = t₁.eval ρ σ + t₂.eval ρ σ
      rw [numTerm_eval_updateStr_fresh σ Y w ρ t₁ h.1, numTerm_eval_updateStr_fresh σ Y w ρ t₂ h.2]
  | .mul t₁ t₂, h => by
      simp only [NumTerm.hasStrVar, Bool.or_eq_false_iff] at h
      change t₁.eval ρ (updateEnv σ Y w) * t₂.eval ρ (updateEnv σ Y w) = t₁.eval ρ σ * t₂.eval ρ σ
      rw [numTerm_eval_updateStr_fresh σ Y w ρ t₁ h.1, numTerm_eval_updateStr_fresh σ Y w ρ t₂ h.2]

private theorem satSigmaB0_updateStr_fresh (σ : Nat → Word) (Y : Nat) (w : Word) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat), φ.hasStrVar Y = false →
      satSigmaB0 ρ (updateEnv σ Y w) φ = satSigmaB0 ρ σ φ
  | .eq t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      change decide (t₁.eval ρ (updateEnv σ Y w) = t₂.eval ρ (updateEnv σ Y w)) =
        decide (t₁.eval ρ σ = t₂.eval ρ σ)
      rw [numTerm_eval_updateStr_fresh σ Y w ρ t₁ h.1, numTerm_eval_updateStr_fresh σ Y w ρ t₂ h.2]
  | .le t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      change decide (t₁.eval ρ (updateEnv σ Y w) ≤ t₂.eval ρ (updateEnv σ Y w)) =
        decide (t₁.eval ρ σ ≤ t₂.eval ρ σ)
      rw [numTerm_eval_updateStr_fresh σ Y w ρ t₁ h.1, numTerm_eval_updateStr_fresh σ Y w ρ t₂ h.2]
  | .lt t₁ t₂, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      change decide (t₁.eval ρ (updateEnv σ Y w) < t₂.eval ρ (updateEnv σ Y w)) =
        decide (t₁.eval ρ σ < t₂.eval ρ σ)
      rw [numTerm_eval_updateStr_fresh σ Y w ρ t₁ h.1, numTerm_eval_updateStr_fresh σ Y w ρ t₂ h.2]
  | .mem t X, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at h
      change OracleCircuit.lookup (updateEnv σ Y w X) (t.eval ρ (updateEnv σ Y w)) =
        OracleCircuit.lookup (σ X) (t.eval ρ σ)
      rw [numTerm_eval_updateStr_fresh σ Y w ρ t h.1, updateEnv_ne _ _ h.2]
  | .const _, _, _ => rfl
  | .neg φ, ρ, h =>
      congrArg (!·) (satSigmaB0_updateStr_fresh σ Y w φ ρ h)
  | .and φ ψ, ρ, h | .or φ ψ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [satSigmaB0_updateStr_fresh σ Y w φ ρ h.1, satSigmaB0_updateStr_fresh σ Y w ψ ρ h.2]
  | .bAll x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateStr_fresh σ Y w ρ b h.1]
      congr 1; funext k
      exact satSigmaB0_updateStr_fresh σ Y w φ (updateEnv ρ x k) h.2
  | .bEx x b φ, ρ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateStr_fresh σ Y w ρ b h.1]
      congr 1; funext k
      exact satSigmaB0_updateStr_fresh σ Y w φ (updateEnv ρ x k) h.2

mutual
  /-- Variable-free constant `PKTFormula n` (no `.var` or `.th` connectives). -/
  def pktIsPureConst {n : Nat} : PKTFormula n → Bool
    | .var _ => false
    | .const _ => true
    | .neg φ => pktIsPureConst φ
    | .andList fs => pktIsPureConstList fs
    | .orList fs => pktIsPureConstList fs
    | .th _ _ => false

  /-- List predicate checking `pktIsPureConst` on every element. -/
  def pktIsPureConstList {n : Nat} : List (PKTFormula n) → Bool
    | [] => true
    | f :: fs => pktIsPureConst f && pktIsPureConstList fs
end

private theorem pktIsPureConstList_iff {n : Nat} :
    ∀ fs : List (PKTFormula n),
      pktIsPureConstList fs = true ↔ ∀ f ∈ fs, pktIsPureConst f = true
  | [] => by simp [pktIsPureConstList]
  | f :: fs => by
      simp only [pktIsPureConstList, Bool.and_eq_true, List.mem_cons,
        forall_eq_or_imp, pktIsPureConstList_iff fs]

/-- Propositional `PKT` environment obtained from a fixed binary word table `σ`, keeping string
`sAlpha = 0` as the `n` propositional input variables `[var 0, ..., var (n - 1)]` and mapping
every syntactic table `X ≠ 0` to constant `.const` gates. -/
def pktCodedEnv (n : Nat) (σ : Nat → Word) : Nat → List (PKTFormula n) :=
  fun X => if X = sAlpha then (List.finRange n).map PKTFormula.var else (σ X).map PKTFormula.const

private theorem pktCodedEnv_length (n : Nat) (σ : Nat → Word)
    (hAlpha : (σ sAlpha).length = n) (X : Nat) :
    (pktCodedEnv n σ X).length = (σ X).length := by
  dsimp only [pktCodedEnv]
  split_ifs with hX
  · subst hX; simp [hAlpha]
  · simp

private theorem pktCodedEnv_bounded {n B : Nat} {σ : Nat → Word}
    (hAlpha : (σ sAlpha).length = n) (hσ : ∀ X, (σ X).length ≤ B) :
    PKTEnvBounded B 0 1 (pktCodedEnv n σ) := by
  refine ⟨fun X => ?_, fun X f hf => ?_⟩
  · rw [pktCodedEnv_length n σ hAlpha X]; exact hσ X
  · dsimp only [pktCodedEnv] at hf
    split_ifs at hf with hX
    · obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf; exact ⟨Nat.le_refl 0, Nat.le_refl 1⟩
    · obtain ⟨b, _, rfl⟩ := List.mem_map.mp hf; exact ⟨Nat.le_refl 0, Nat.le_refl 1⟩

private theorem pktCodedEnv_matchesLen {n : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    (hAlpha : (σ sAlpha).length = n) (L : List (Nat × NumTerm))
    (hL : ∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ) :
    PKTEnvMatchesLen ρ (pktCodedEnv n σ) L := by
  intro p hp
  have hlen : (fun U => (pktCodedEnv n σ U).length) = (fun U => (σ U).length) :=
    funext (pktCodedEnv_length n σ hAlpha)
  rw [pktCodedEnv_length n σ hAlpha p.1, hlen]
  exact hL p hp

private theorem pktCodedEnv_lookup_const {n : Nat} (σ : Nat → Word) {X : Nat} (hX : X ≠ sAlpha)
    (k : Nat) :
    (pktCodedEnv n σ X).getD k (.const false) = .const (OracleCircuit.lookup (σ X) k) := by
  dsimp only [pktCodedEnv, OracleCircuit.lookup]
  simp only [hX, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases GetElem?.getElem? (σ X) k <;> rfl

private theorem pktEnvToWord_pktCodedEnv_ne {n : Nat} (σ : Nat → Word) (a : Assignment n)
    {X : Nat} (hX : X ≠ sAlpha) :
    pktEnvToWord (pktCodedEnv n σ) a X = σ X := by
  dsimp only [pktEnvToWord, pktCodedEnv]
  simp only [hX, ↓reduceIte, List.map_map]
  have hid : (PKTFormula.eval a ∘ PKTFormula.const) = id := by
    funext b; rfl
  rw [hid, List.map_id]

private theorem pktTranslate_isPureConst {n : Nat} (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ φ : SigmaB0Form, φ.hasStrVar sAlpha = false →
      pktIsPureConst (pktTranslate ρ (pktCodedEnv n σ) φ) = true
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .const _, _ => rfl
  | .mem t X, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff,
        decide_eq_false_iff_not] at h
      dsimp only [pktTranslate]
      rw [pktCodedEnv_lookup_const σ h.2]; rfl
  | .neg φ, h => pktTranslate_isPureConst ρ σ φ h
  | .and φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [pktTranslate, pktIsPureConst, pktIsPureConstList,
        Bool.and_eq_true, Bool.and_true]
      exact ⟨pktTranslate_isPureConst ρ σ φ h.1, pktTranslate_isPureConst ρ σ ψ h.2⟩
  | .or φ ψ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      simp only [pktTranslate, pktIsPureConst, pktIsPureConstList,
        Bool.and_eq_true, Bool.and_true]
      exact ⟨pktTranslate_isPureConst ρ σ φ h.1, pktTranslate_isPureConst ρ σ ψ h.2⟩
  | .bAll x b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [pktTranslate, pktIsPureConst]
      rw [pktIsPureConstList_iff]
      intro f hf
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
      exact pktTranslate_isPureConst (updateEnv ρ x k) σ φ h.2
  | .bEx x b φ, h => by
      simp only [SigmaB0Form.hasStrVar, Bool.or_eq_false_iff] at h
      dsimp only [pktTranslate, pktIsPureConst]
      rw [pktIsPureConstList_iff]
      intro f hf
      obtain ⟨k, _, rfl⟩ := List.mem_map.mp hf
      exact pktTranslate_isPureConst (updateEnv ρ x k) σ φ h.2

private theorem pktTranslate_eval_of_fresh_alpha {n : Nat} (ρ : Nat → Nat) (σ : Nat → Word)
    (a : Assignment n) (φ : SigmaB0Form) (hf : φ.hasStrVar sAlpha = false) :
    (pktTranslate ρ (pktCodedEnv n σ) φ).eval a = satSigmaB0 ρ σ φ := by
  rw [eval_pktTranslate_eq_satSigmaB0]
  have hcut : pktEnvToWord (pktCodedEnv n σ) a =
      updateEnv σ sAlpha (pktEnvToWord (pktCodedEnv n σ) a sAlpha) := by
    funext X
    by_cases hX : X = sAlpha
    · subst hX; simp [updateEnv]
    · simp only [updateEnv_ne _ _ hX, pktEnvToWord_pktCodedEnv_ne σ a hX]
  rw [hcut]
  exact satSigmaB0_updateStr_fresh σ sAlpha _ φ ρ hf

private theorem pkt_depth_mem_le_maxDepth {n : Nat} {f : PKTFormula n} :
    ∀ {fs : List (PKTFormula n)}, f ∈ fs → f.depth ≤ PKTFormula.depth.maxDepth fs
  | [], h => by cases h
  | g :: gs, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · simp only [PKTFormula.depth.maxDepth]; exact Nat.le_max_left _ _
      · have ih := pkt_depth_mem_le_maxDepth h'
        simp only [PKTFormula.depth.maxDepth]; exact Nat.le_trans ih (Nat.le_max_right _ _)

private theorem list_all_false_idx {α : Type} (p : α → Bool) :
    ∀ l : List α, l.all p = false → ∃ j : Nat, ∃ hj : j < l.length, p (l[j]'hj) = false
  | [], h => by simp at h
  | x :: xs, h => by
      simp only [List.all_cons, Bool.and_eq_false_iff] at h
      rcases h with hx | hxs
      · exact ⟨0, Nat.zero_lt_succ _, hx⟩
      · obtain ⟨j, hj, hp⟩ := list_all_false_idx p xs hxs
        exact ⟨j + 1, Nat.succ_lt_succ hj, hp⟩

private theorem list_any_true_idx {α : Type} (p : α → Bool) :
    ∀ l : List α, l.any p = true → ∃ j : Nat, ∃ hj : j < l.length, p (l[j]'hj) = true
  | [], h => by simp at h
  | x :: xs, h => by
      simp only [List.any_cons, Bool.or_eq_true] at h
      rcases h with hx | hxs
      · exact ⟨0, Nat.zero_lt_succ _, hx⟩
      · obtain ⟨j, hj, hp⟩ := list_any_true_idx p xs hxs
        exact ⟨j + 1, Nat.succ_lt_succ hj, hp⟩

private theorem pkt_decides_pureConst_aux {n : Nat} (cnf : CNF n) (avail : List (PKTSequent n))
    (d w : Nat) (a₀ : Assignment n) :
    ∀ (sz : Nat) (φ : PKTFormula n), φ.size ≤ sz →
      pktIsPureConst φ = true → φ.depth ≤ d → φ.size + 4 ≤ w →
      PKTDecides cnf avail d w [] φ (φ.eval a₀) (4 * φ.size)
  | sz, .var _, _, hc, _, _ => by cases hc
  | sz, .th _ _, _, hc, _, _ => by cases hc
  | sz, .const b, _, _, _, hw => by
      dsimp only [PKTDecides, PKTFormula.eval]
      cases b
      · have h := PKTDerives.constFalseL (cnf := cnf) (avail := avail) (d := d) (w := w)
          (Γ := [.const false]) (Δ := []) List.mem_cons_self
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]; exact Nat.zero_le d)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hw ⊢; omega)
        exact h.steps_le (by simp [PKTFormula.size])
      · have h := PKTDerives.constTrueR (cnf := cnf) (avail := avail) (d := d) (w := w)
          (Γ := []) (Δ := [.const true]) List.mem_cons_self
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth]; exact Nat.zero_le d)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size] at hw ⊢; omega)
        exact h.steps_le (by simp [PKTFormula.size])
  | 0, φ, hsz, _, _, _ => absurd hsz (by have := φ.size_pos; omega)
  | sz + 1, .neg ψ, hsz, hc, hd, hw => by
      have hψd : ψ.depth ≤ d := hd
      have hψsz : ψ.size ≤ sz := by simp only [PKTFormula.size] at hsz; omega
      have hψw : ψ.size + 4 ≤ w := by simp only [PKTFormula.size] at hw; omega
      have ih : PKTDecides cnf avail d w [] ψ (ψ.eval a₀) (4 * ψ.size) :=
        pkt_decides_pureConst_aux cnf avail d w a₀ sz ψ hψsz hc hψd hψw
      have hseqd : (⟨[.neg ψ], []⟩ : PKTSequent n).depth ≤ d := by
        simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_zero]
        exact hd
      have hseqd' : (⟨[], [.neg ψ]⟩ : PKTSequent n).depth ≤ d := by
        simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_zero]
        exact hd
      have hseqw : (⟨[.neg ψ], []⟩ : PKTSequent n).size ≤ w := by
        simp only [PKTSequent.size, PKTFormula.size.sumSize] at hw ⊢; omega
      have hseqw' : (⟨[], [.neg ψ]⟩ : PKTSequent n).size ≤ w := by
        simp only [PKTSequent.size, PKTFormula.size.sumSize] at hw ⊢; omega
      dsimp only [PKTDecides, PKTFormula.eval] at ih ⊢
      cases hev : ψ.eval a₀
      · simp only [hev, Bool.false_eq_true, ↓reduceIte, Bool.not_false] at ih ⊢
        exact (PKTDerives.negR ψ ih hseqd' hseqw').steps_le (by simp only [PKTFormula.size]; omega)
      · simp only [hev, ↓reduceIte, Bool.not_true, Bool.false_eq_true] at ih ⊢
        exact (PKTDerives.negL ψ ih hseqd hseqw).steps_le (by simp only [PKTFormula.size]; omega)
  | sz + 1, .andList fs, hsz, hc, hd, hw => by
      have hc' : ∀ f ∈ fs, pktIsPureConst f = true :=
        (pktIsPureConstList_iff fs).mp hc
      have hfs_d : ∀ f ∈ fs, f.depth ≤ d := fun f hf => by
        have h1 := pkt_depth_mem_le_maxDepth hf
        simp only [PKTFormula.depth] at hd; omega
      have hfs_sz : ∀ f ∈ fs, f.size ≤ sz := fun f hf => by
        have h1 := PKTFormula.size_le_sumSize_of_mem hf
        simp only [PKTFormula.size] at hsz; omega
      have hfs_w : ∀ f ∈ fs, f.size + 4 ≤ w := fun f hf => by
        have h1 := PKTFormula.size_le_sumSize_of_mem hf
        simp only [PKTFormula.size] at hw; omega
      have ih : ∀ f ∈ fs, PKTDecides cnf avail d w [] f (f.eval a₀) (4 * f.size) :=
        fun f hf => pkt_decides_pureConst_aux cnf avail d w a₀ sz f (hfs_sz f hf) (hc' f hf)
          (hfs_d f hf) (hfs_w f hf)
      have hall_der : ∀ gs : List (PKTFormula n),
          (∀ g ∈ gs, PKTDerives cnf avail d w ⟨[], [g]⟩ (4 * g.size)) →
          PKTDerivesL cnf avail d w (gs.map fun g => ⟨[], [g]⟩)
            (4 * PKTFormula.size.sumSize gs) := by
        intro gs hgs
        induction gs with
        | nil => exact PKTDerivesL.nil
        | cons g gs ihgs =>
            have h1 := hgs g List.mem_cons_self
            have h2 := ihgs (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
            simpa only [List.map_cons, PKTFormula.size.sumSize, Nat.mul_add] using
              PKTDerivesL.cons h1 h2
      dsimp only [PKTDecides, PKTFormula.eval]
      rw [PKTFormula.evalAnd_eq_all]
      cases hall : fs.all (PKTFormula.eval a₀)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨j, hj, hfev⟩ := list_all_false_idx (PKTFormula.eval a₀) fs hall
        have hjmem : fs[j]'hj ∈ fs := List.getElem_mem hj
        have hjdec := ih _ hjmem
        dsimp only [PKTDecides] at hjdec
        rw [hfev] at hjdec
        have hget : fs.getD j (.const false) = fs[j]'hj := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        have hstep := PKTDerives.andL j fs hj (by rwa [hget])
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, Nat.max_zero]; exact hd)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize] at hw ⊢; omega)
        have hle := PKTFormula.size_le_sumSize_of_mem hjmem
        exact hstep.steps_le (by simp only [PKTFormula.size]; omega)
      · simp only [↓reduceIte]
        have hall' := List.all_eq_true.mp hall
        have hL := hall_der fs (fun f hf => by
          have hdec := ih f hf
          dsimp only [PKTDecides] at hdec
          rwa [hall' f hf] at hdec)
        have hstep := PKTDerives.andR fs hL
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, Nat.max_zero]; exact hd)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize] at hw ⊢; omega)
        exact hstep.steps_le (by simp only [PKTFormula.size]; omega)
  | sz + 1, .orList fs, hsz, hc, hd, hw => by
      have hc' : ∀ f ∈ fs, pktIsPureConst f = true :=
        (pktIsPureConstList_iff fs).mp hc
      have hfs_d : ∀ f ∈ fs, f.depth ≤ d := fun f hf => by
        have h1 := pkt_depth_mem_le_maxDepth hf
        simp only [PKTFormula.depth] at hd; omega
      have hfs_sz : ∀ f ∈ fs, f.size ≤ sz := fun f hf => by
        have h1 := PKTFormula.size_le_sumSize_of_mem hf
        simp only [PKTFormula.size] at hsz; omega
      have hfs_w : ∀ f ∈ fs, f.size + 4 ≤ w := fun f hf => by
        have h1 := PKTFormula.size_le_sumSize_of_mem hf
        simp only [PKTFormula.size] at hw; omega
      have ih : ∀ f ∈ fs, PKTDecides cnf avail d w [] f (f.eval a₀) (4 * f.size) :=
        fun f hf => pkt_decides_pureConst_aux cnf avail d w a₀ sz f (hfs_sz f hf) (hc' f hf)
          (hfs_d f hf) (hfs_w f hf)
      have hall_der : ∀ gs : List (PKTFormula n),
          (∀ g ∈ gs, PKTDerives cnf avail d w ⟨[g], []⟩ (4 * g.size)) →
          PKTDerivesL cnf avail d w (gs.map fun g => ⟨[g], []⟩)
            (4 * PKTFormula.size.sumSize gs) := by
        intro gs hgs
        induction gs with
        | nil => exact PKTDerivesL.nil
        | cons g gs ihgs =>
            have h1 := hgs g List.mem_cons_self
            have h2 := ihgs (fun x hx => hgs x (List.mem_cons_of_mem _ hx))
            simpa only [List.map_cons, PKTFormula.size.sumSize, Nat.mul_add] using
              PKTDerivesL.cons h1 h2
      dsimp only [PKTDecides, PKTFormula.eval]
      rw [PKTFormula.evalOr_eq_any]
      cases hany : fs.any (PKTFormula.eval a₀)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hL := hall_der fs (fun f hf => by
          have hdec := ih f hf
          dsimp only [PKTDecides] at hdec
          have hff : f.eval a₀ = false := by
            cases hv : f.eval a₀
            · rfl
            · have : fs.any (PKTFormula.eval a₀) = true := List.any_eq_true.mpr ⟨f, hf, hv⟩
              rw [hany] at this; cases this
          rwa [hff] at hdec)
        have hstep := PKTDerives.orL fs hL
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, Nat.max_zero]; exact hd)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize] at hw ⊢; omega)
        exact hstep.steps_le (by simp only [PKTFormula.size]; omega)
      · simp only [↓reduceIte]
        obtain ⟨j, hj, hfev⟩ := list_any_true_idx (PKTFormula.eval a₀) fs hany
        have hjmem : fs[j]'hj ∈ fs := List.getElem_mem hj
        have hjdec := ih _ hjmem
        dsimp only [PKTDecides] at hjdec
        rw [hfev] at hjdec
        have hget : fs.getD j (.const false) = fs[j]'hj := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
        have hstep := PKTDerives.orR j fs hj (by rwa [hget])
          (by simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, Nat.max_zero]; exact hd)
          (by simp only [PKTSequent.size, PKTFormula.size.sumSize] at hw ⊢; omega)
        have hle := PKTFormula.size_le_sumSize_of_mem hjmem
        exact hstep.steps_le (by simp only [PKTFormula.size]; omega)

/-- Any pure-constant `PKTFormula n` (no variables or thresholds) is constructively decided in
`PKT` at depth `φ.depth`, sequent width `φ.size + 4`, and `4 * φ.size` steps. -/
theorem pkt_decides_pureConst {n : Nat} {cnf : CNF n} {avail : List (PKTSequent n)}
    {d w : Nat} (a₀ : Assignment n) (φ : PKTFormula n)
    (hc : pktIsPureConst φ = true) (hd : φ.depth ≤ d) (hw : φ.size + 4 ≤ w) :
    PKTDecides cnf avail d w [] φ (φ.eval a₀) (4 * φ.size) :=
  pkt_decides_pureConst_aux cnf avail d w a₀ φ.size φ (Nat.le_refl _) hc hd hw

private theorem pkt_derives_pktSatCNF_lit {n : Nat} {cnf : CNF n} {d w : Nat}
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hN : ρ vN = n) (hC : ρ vC = cnf.length) (hAlpha : (σ sAlpha).length = n)
    (hcPos : ∀ {i v : Nat}, i < cnf.length → v < n →
      OracleCircuit.lookup (σ sCPos) (i * n + v) =
        decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = true))
    (hcNeg : ∀ {i v : Nat}, i < cnf.length → v < n →
      OracleCircuit.lookup (σ sCNeg) (i * n + v) =
        decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = false))
    (i : Nat) (hi : i < cnf.length) (l : Lit n) (hl : l ∈ cnf[i]'hi)
    (hd : 5 ≤ d)
    (hw : (pktTranslate ρ (pktCodedEnv n σ) pktSatCNF).size + 16 ≤ w) :
    let E := pktCodedEnv n σ
    let clauseDisj := pktTranslate (updateEnv ρ 11 i) E
      (.bEx 19 (.var vN)
        (.or
          (.and (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.mem (.var 19) sAlpha))
          (.and (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (.neg (.mem (.var 19) sAlpha)))))
    PKTDerives cnf [] d w ⟨[litToPKT l], [clauseDisj]⟩ 10 := by
  intro E clauseDisj
  have hlenE : (fun U => (E U).length) = (fun U => (σ U).length) :=
    funext (pktCodedEnv_length n σ hAlpha)
  let ρ1 := updateEnv ρ 11 i
  have hN1 : ρ1 vN = n := by dsimp only [ρ1]; rw [updateEnv_ne _ _ (by decide)]; exact hN
  have hmE : (NumTerm.var vN).evalLen ρ1 (fun U => (E U).length) = n := hN1
  have hcd_sz : clauseDisj.size ≤ (pktTranslate ρ (pktCodedEnv n σ) pktSatCNF).size := by
    have hmem : clauseDisj ∈ (List.range cnf.length).map (fun j => pktTranslate (updateEnv ρ 11 j) E _) :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have hle := PKTFormula.size_le_sumSize_of_mem hmem
    have hsat_eq : pktTranslate ρ E pktSatCNF = .andList ((List.range cnf.length).map fun j =>
        pktTranslate (updateEnv ρ 11 j) E
          (.bEx 19 (.var vN)
            (.or
              (.and (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.mem (.var 19) sAlpha))
              (.and (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (.neg (.mem (.var 19) sAlpha)))))) := by
      dsimp only [pktSatCNF, pktTranslate]
      change PKTFormula.andList ((List.range (ρ vC)).map _) = _
      rw [hC]
    change clauseDisj.size ≤ (pktTranslate ρ E pktSatCNF).size
    rw [hsat_eq]
    simp only [PKTFormula.size]
    omega
  have hcd_d : clauseDisj.depth ≤ 4 := by
    dsimp only [clauseDisj, pktTranslate, NumTerm.evalLen]
    rw [PKTFormula.depth, Nat.add_comm 1]
    refine Nat.add_le_add_right ((PKTFormula.maxDepth_le_iff _ 3).mpr fun f hf => ?_) 1
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    have hc1 : ∀ g, (pktCodedEnv n σ sCPos).getD g (.const false) =
        .const (OracleCircuit.lookup (σ sCPos) g) := pktCodedEnv_lookup_const σ (by decide)
    have hc2 : ∀ g, (pktCodedEnv n σ sCNeg).getD g (.const false) =
        .const (OracleCircuit.lookup (σ sCNeg) g) := pktCodedEnv_lookup_const σ (by decide)
    have hda : ((E sAlpha).getD (updateEnv ρ1 19 v 19) (.const false)).depth = 0 := by
      dsimp only [E, pktCodedEnv]
      simp only [↓reduceIte, List.getD_eq_getElem?_getD]
      cases hget : GetElem?.getElem? ((List.finRange n).map PKTFormula.var)
          (updateEnv ρ1 19 v 19) with
      | none => rfl
      | some f =>
          obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hget)
          rfl
    change (PKTFormula.orList
      [ PKTFormula.andList [pktCodedEnv n σ sCPos |>.getD _ (.const false),
          (E sAlpha).getD (updateEnv ρ1 19 v 19) (.const false)]
      , PKTFormula.andList [pktCodedEnv n σ sCNeg |>.getD _ (.const false),
          .neg ((E sAlpha).getD (updateEnv ρ1 19 v 19) (.const false))] ]).depth ≤ 3
    rw [hc1, hc2]
    simp only [PKTFormula.depth, PKTFormula.depth.maxDepth, hda, Nat.max_zero, Nat.max_self]
    decide
  let v := l.var.val
  have hv : v < n := l.var.isLt
  have hdisj_eq : clauseDisj = .orList ((List.range n).map fun w =>
      pktTranslate (updateEnv ρ1 19 w) E
        (.or
          (.and (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.mem (.var 19) sAlpha))
          (.and (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (.neg (.mem (.var 19) sAlpha))))) := by
    dsimp only [clauseDisj, pktTranslate]
    rw [hmE]
  let entry := pktTranslate (updateEnv ρ1 19 v) E
    (.or
      (.and (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.mem (.var 19) sAlpha))
      (.and (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (.neg (.mem (.var 19) sAlpha))))
  have hentry_mem : entry ∈ (List.range n).map fun w =>
      pktTranslate (updateEnv ρ1 19 w) E
        (.or
          (.and (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.mem (.var 19) sAlpha))
          (.and (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (.neg (.mem (.var 19) sAlpha)))) :=
    List.mem_map.mpr ⟨v, List.mem_range.mpr hv, rfl⟩
  have h19 : updateEnv ρ1 19 v 19 = v := updateEnv_same _ _ _
  have h11 : updateEnv ρ1 19 v 11 = i := by
    dsimp only [ρ1]; rw [updateEnv_ne _ _ (by decide), updateEnv_same]
  have hNv : updateEnv ρ1 19 v vN = n := by
    rw [updateEnv_ne _ _ (by decide)]; exact hN1
  have hidx_eq : ((NumTerm.add (.mul (.var 11) (.var vN)) (.var 19)).evalLen (updateEnv ρ1 19 v)
      (fun U => (E U).length)) = i * n + v := by
    simp only [NumTerm.evalLen, h11, hNv, h19]
  have halpha_v : (E sAlpha).getD v (.const false) = .var ⟨v, hv⟩ := by
    have hlt : v < ((List.finRange n).map PKTFormula.var).length := by simp [hv]
    dsimp only [E, pktCodedEnv]
    simp only [↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hlt, Option.getD_some, List.getElem_map, List.getElem_finRange]
    rfl
  have hl_getD : cnf.getD i [] = cnf[i]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  have hpos_lookup : (E sCPos).getD (i * n + v) (.const false) =
      .const (OracleCircuit.lookup (σ sCPos) (i * n + v)) :=
    pktCodedEnv_lookup_const σ (by decide) (i * n + v)
  have hneg_lookup : (E sCNeg).getD (i * n + v) (.const false) =
      .const (OracleCircuit.lookup (σ sCNeg) (i * n + v)) :=
    pktCodedEnv_lookup_const σ (by decide) (i * n + v)
  have hseq_d : (⟨[litToPKT l], [clauseDisj]⟩ : PKTSequent n).depth ≤ d := by
    simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, depth_litToPKT, Nat.max_zero]
    omega
  have hseq_w : (⟨[litToPKT l], [clauseDisj]⟩ : PKTSequent n).size ≤ w := by
    have hlsz := size_litToPKT_le l
    simp only [PKTSequent.size, PKTFormula.size.sumSize]
    omega
  have hentry_sz : entry.size ≤ clauseDisj.size := by
    have hle := PKTFormula.size_le_sumSize_of_mem hentry_mem
    rw [hdisj_eq]; simp only [PKTFormula.size]; omega
  have hentry_d : entry.depth ≤ 3 := by
    have hle := pkt_depth_mem_le_maxDepth hentry_mem
    have hle2 : clauseDisj.depth ≤ 4 := hcd_d
    rw [hdisj_eq, PKTFormula.depth] at hle2
    omega
  cases hsg : l.sign with
  | true =>
      have hl_eq : litToPKT l = .var ⟨v, hv⟩ := by simp [litToPKT, hsg, v]
      have hbit : OracleCircuit.lookup (σ sCPos) (i * n + v) = true := by
        rw [hcPos hi hv, hl_getD, decide_eq_true_eq]
        exact ⟨l, hl, rfl, hsg⟩
      have hentry_eq : entry = .orList
          [ .andList [.const true, .var ⟨v, hv⟩]
          , .andList [(E sCNeg).getD (i * n + v) (.const false), .neg (.var ⟨v, hv⟩)] ] := by
        dsimp only [entry, pktTranslate, mem2D]
        rw [hidx_eq, hpos_lookup, hbit]
        simp only [NumTerm.evalLen, h19, halpha_v]
      have h1 : PKTDerives cnf [] d w ⟨[litToPKT l], [.const true]⟩ 2 := by
        refine PKTDerives.constTrueR List.mem_cons_self ?_ ?_
        · simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, depth_litToPKT, PKTFormula.depth,
            Nat.max_zero]
          omega
        · have := size_litToPKT_le l
          simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega
      have h2 : PKTDerives cnf [] d w ⟨[litToPKT l], [.var ⟨v, hv⟩]⟩ 2 := by
        refine PKTDerives.ax (.var ⟨v, hv⟩) (by simp [hl_eq]) List.mem_cons_self ?_ ?_
        · simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, depth_litToPKT, PKTFormula.depth,
            Nat.max_zero]
          omega
        · have := size_litToPKT_le l
          simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega
      have hand : PKTDerives cnf [] d w ⟨[litToPKT l], [.andList [.const true, .var ⟨v, hv⟩]]⟩ 5 :=
        pkt_andR2 h1 h2
          (by
            simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, depth_litToPKT, PKTFormula.depth,
              Nat.max_zero]
            omega)
          (by
            have := size_litToPKT_le l
            simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
      have hor1 : PKTDerives cnf [] d w ⟨[litToPKT l], [entry]⟩ 6 := by
        rw [hentry_eq]
        refine PKTDerives.orR 0 _ (Nat.zero_lt_succ 1) hand ?_ ?_
        · rw [← hentry_eq]
          simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, depth_litToPKT, Nat.max_zero]
          omega
        · rw [← hentry_eq]
          have hlsz := size_litToPKT_le l
          simp only [PKTSequent.size, PKTFormula.size.sumSize]
          omega
      have hor2 : PKTDerives cnf [] d w ⟨[litToPKT l], [clauseDisj]⟩ 7 := by
        rw [hdisj_eq]
        refine PKTDerives.orR_mem hentry_mem hor1 ?_ ?_
        · rw [← hdisj_eq]; exact hseq_d
        · rw [← hdisj_eq]; exact hseq_w
      exact hor2.steps_le (by decide)
  | false =>
      have hl_eq : litToPKT l = .neg (.var ⟨v, hv⟩) := by simp [litToPKT, hsg, v]
      have hbit : OracleCircuit.lookup (σ sCNeg) (i * n + v) = true := by
        rw [hcNeg hi hv, hl_getD, decide_eq_true_eq]
        exact ⟨l, hl, rfl, hsg⟩
      have hentry_eq : entry = .orList
          [ .andList [(E sCPos).getD (i * n + v) (.const false), .var ⟨v, hv⟩]
          , .andList [.const true, .neg (.var ⟨v, hv⟩)] ] := by
        dsimp only [entry, pktTranslate, mem2D]
        rw [hidx_eq, hneg_lookup, hbit]
        simp only [NumTerm.evalLen, h19, halpha_v]
      have h1 : PKTDerives cnf [] d w ⟨[litToPKT l], [.const true]⟩ 2 := by
        refine PKTDerives.constTrueR List.mem_cons_self ?_ ?_
        · simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, depth_litToPKT, PKTFormula.depth,
            Nat.max_zero]
          omega
        · have := size_litToPKT_le l
          simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega
      have h2 : PKTDerives cnf [] d w ⟨[litToPKT l], [.neg (.var ⟨v, hv⟩)]⟩ 2 := by
        refine PKTDerives.ax (.neg (.var ⟨v, hv⟩)) (by simp [hl_eq]) List.mem_cons_self ?_ ?_
        · simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, depth_litToPKT, PKTFormula.depth,
            Nat.max_zero]
          omega
        · have := size_litToPKT_le l
          simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega
      have hand : PKTDerives cnf [] d w
          ⟨[litToPKT l], [.andList [.const true, .neg (.var ⟨v, hv⟩)]]⟩ 5 :=
        pkt_andR2 h1 h2
          (by
            simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, depth_litToPKT, PKTFormula.depth,
              Nat.max_zero]
            omega)
          (by
            have := size_litToPKT_le l
            simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
      have hor1 : PKTDerives cnf [] d w ⟨[litToPKT l], [entry]⟩ 6 := by
        rw [hentry_eq]
        refine PKTDerives.orR 1 _ (Nat.lt_succ_self 1) hand ?_ ?_
        · rw [← hentry_eq]
          simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, depth_litToPKT, Nat.max_zero]
          omega
        · rw [← hentry_eq]
          have hlsz := size_litToPKT_le l
          simp only [PKTSequent.size, PKTFormula.size.sumSize]
          omega
      have hor2 : PKTDerives cnf [] d w ⟨[litToPKT l], [clauseDisj]⟩ 7 := by
        rw [hdisj_eq]
        refine PKTDerives.orR_mem hentry_mem hor1 ?_ ?_
        · rw [← hdisj_eq]; exact hseq_d
        · rw [← hdisj_eq]; exact hseq_w
      exact hor2.steps_le (by decide)

private theorem pkt_derives_pktSatCNF {n : Nat} {cnf : CNF n} {d w : Nat}
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hN : ρ vN = n) (hC : ρ vC = cnf.length) (hAlpha : (σ sAlpha).length = n)
    (hcPos : ∀ {i v : Nat}, i < cnf.length → v < n →
      OracleCircuit.lookup (σ sCPos) (i * n + v) =
        decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = true))
    (hcNeg : ∀ {i v : Nat}, i < cnf.length → v < n →
      OracleCircuit.lookup (σ sCNeg) (i * n + v) =
        decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = false))
    (hd : 5 ≤ d)
    (hw : (pktTranslate ρ (pktCodedEnv n σ) pktSatCNF).size + 2 * cnfSize cnf + 32 ≤ w) :
    PKTDerives cnf [] d w ⟨[], [pktTranslate ρ (pktCodedEnv n σ) pktSatCNF]⟩
      (11 * cnfSize cnf + 2) := by
  let E := pktCodedEnv n σ
  have hlenE : (fun U => (E U).length) = (fun U => (σ U).length) :=
    funext (pktCodedEnv_length n σ hAlpha)
  let body := SigmaB0Form.bEx 19 (.var vN)
    (.or
      (.and (mem2D sCPos (.var vN) (.var 11) (.var 19)) (.mem (.var 19) sAlpha))
      (.and (mem2D sCNeg (.var vN) (.var 11) (.var 19)) (.neg (.mem (.var 19) sAlpha))))
  let clauseDisj (i : Nat) : PKTFormula n := pktTranslate (updateEnv ρ 11 i) E body
  have hsat_eq : pktTranslate ρ E pktSatCNF =
      .andList ((List.range cnf.length).map clauseDisj) := by
    dsimp only [pktSatCNF, pktTranslate, NumTerm.evalLen, body, clauseDisj]
    rw [hC]
  have hcd_sz : ∀ i < cnf.length, (clauseDisj i).size ≤ (pktTranslate ρ E pktSatCNF).size := by
    intro i hi
    have hmem : clauseDisj i ∈ (List.range cnf.length).map clauseDisj :=
      List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    have hle := PKTFormula.size_le_sumSize_of_mem hmem
    rw [hsat_eq]; simp only [PKTFormula.size]; omega
  have hcd_d : ∀ i < cnf.length, (clauseDisj i).depth ≤ 4 := by
    intro i _
    dsimp only [clauseDisj, body, pktTranslate, NumTerm.evalLen]
    rw [PKTFormula.depth, Nat.add_comm 1]
    refine Nat.add_le_add_right ((PKTFormula.maxDepth_le_iff _ 3).mpr fun f hf => ?_) 1
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hf
    have hc1 : ∀ g, (pktCodedEnv n σ sCPos).getD g (.const false) =
        .const (OracleCircuit.lookup (σ sCPos) g) := pktCodedEnv_lookup_const σ (by decide)
    have hc2 : ∀ g, (pktCodedEnv n σ sCNeg).getD g (.const false) =
        .const (OracleCircuit.lookup (σ sCNeg) g) := pktCodedEnv_lookup_const σ (by decide)
    have hda : ∀ g, ((E sAlpha).getD g (.const false)).depth = 0 := by
      intro g
      dsimp only [E, pktCodedEnv]
      simp only [↓reduceIte, List.getD_eq_getElem?_getD]
      cases hget : GetElem?.getElem? ((List.finRange n).map PKTFormula.var) g with
      | none => rfl
      | some f => obtain ⟨u, _, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hget); rfl
    change (PKTFormula.orList
      [ PKTFormula.andList [(pktCodedEnv n σ sCPos).getD _ (.const false),
          (E sAlpha).getD _ (.const false)]
      , PKTFormula.andList [(pktCodedEnv n σ sCNeg).getD _ (.const false),
          .neg ((E sAlpha).getD _ (.const false))] ]).depth ≤ 3
    rw [hc1, hc2]
    simp only [PKTFormula.depth, PKTFormula.depth.maxDepth, hda, Nat.max_zero, Nat.max_self]
    decide
  have hsat_d : (pktTranslate ρ E pktSatCNF).depth ≤ 5 := by
    rw [hsat_eq, PKTFormula.depth, Nat.add_comm 1]
    refine Nat.add_le_add_right ((PKTFormula.maxDepth_le_iff _ 4).mpr fun f hf => ?_) 1
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
    exact hcd_d i (List.mem_range.mp hi)
  have hclause : ∀ i (hi : i < cnf.length),
      PKTDerives cnf [] d w ⟨[], [clauseDisj i]⟩ (11 * ((cnf[i]'hi).length + 1)) := by
    intro i hi
    let c := cnf[i]'hi
    have hcl_sz := size_clauseToPKT_le c
    have hcl_lt : c.length < cnfSize cnf := length_lt_cnfSize (List.getElem_mem hi)
    have hhyp : PKTDerives cnf [] d w ⟨[], [clauseToPKT c]⟩ 1 :=
      PKTDerives.hyp (List.getElem_mem hi) (by omega) (by omega)
    have hlits : ∀ ls : List (Lit n), (∀ l ∈ ls, l ∈ c) →
        PKTDerivesL cnf [] d w ((ls.map litToPKT).map fun f => ⟨[f], [clauseDisj i]⟩)
          (10 * ls.length) := by
      intro ls hls
      induction ls with
      | nil => exact PKTDerivesL.nil
      | cons l ls ih =>
          have h1 := pkt_derives_pktSatCNF_lit (d := d) (w := w) ρ σ hN hC hAlpha hcPos hcNeg i hi l
            (hls l List.mem_cons_self) hd (by omega)
          have h2 := ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))
          simpa only [List.map_cons, List.length_cons, Nat.mul_add, Nat.mul_one,
            Nat.add_comm 10 (10 * ls.length)] using PKTDerivesL.cons h1 h2
    have horL : PKTDerives cnf [] d w ⟨[clauseToPKT c], [clauseDisj i]⟩ (10 * c.length + 1) := by
      refine PKTDerives.orL (c.map litToPKT) (hlits c fun _ hx => hx) ?_ ?_
      · change (⟨[clauseToPKT c], [clauseDisj i]⟩ : PKTSequent n).depth ≤ d
        simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, depth_clauseToPKT, Nat.max_zero]
        have := hcd_d i hi; omega
      · change (⟨[clauseToPKT c], [clauseDisj i]⟩ : PKTSequent n).size ≤ w
        have hcdi := hcd_sz i hi
        dsimp only [E] at hcdi
        simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega
    have hcl_eq : c.length = (cnf[i]'hi).length := rfl
    have hhypW : PKTDerives cnf [] d w ⟨[], [clauseToPKT c, clauseDisj i]⟩ 2 :=
      PKTDerives.struct hhyp (fun _ hx => by cases hx)
        (fun x hx => by rw [List.mem_singleton.mp hx]; exact List.mem_cons_self)
        (by
          simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, depth_clauseToPKT, Nat.max_zero]
          have := hcd_d i hi; omega)
        (by
          have hcdi := hcd_sz i hi
          dsimp only [E] at hcdi
          simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
    have hcut := PKTDerives.cut (clauseToPKT c) hhypW horL
      (by
        simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, Nat.max_zero]
        have := hcd_d i hi; omega)
      (by
        have hcdi := hcd_sz i hi
        dsimp only [E] at hcdi
        simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
    exact hcut.steps_le (by omega)
  have hprefix : ∀ m ≤ cnf.length,
      PKTDerivesL cnf [] d w (((List.range m).map clauseDisj).map fun f => ⟨[], [f]⟩)
        (11 * cnfSize (cnf.take m)) := by
    intro m hm
    induction m with
    | zero =>
        simp only [List.take_zero, cnfSize, Nat.mul_zero, List.range_zero, List.map_nil]
        exact PKTDerivesL.nil
    | succ m ih =>
        have h1 := ih (Nat.le_of_succ_le hm)
        have hm_lt : m < cnf.length := hm
        have h2 := hclause m hm_lt
        have htake_aux : ∀ {α : Type} (xs : List α) (k : Nat) (hk : k < xs.length),
            xs.take (k + 1) = xs.take k ++ [xs[k]'hk] := by
          intro α xs; induction xs with
          | nil => intro k hk; cases hk
          | cons x xs ihxs =>
              intro k hk
              cases k with
              | zero => rfl
              | succ k =>
                  show x :: xs.take (k + 1) = x :: (xs.take k ++ [xs[k]'(Nat.lt_of_succ_lt_succ hk)])
                  rw [ihxs k (Nat.lt_of_succ_lt_succ hk)]
        have htake : cnf.take (m + 1) = cnf.take m ++ [cnf[m]'hm_lt] := htake_aux cnf m hm_lt
        have hcsz : cnfSize (cnf.take (m + 1)) =
            cnfSize (cnf.take m) + ((cnf[m]'hm_lt).length + 1) := by
          rw [htake, cnfSize_append]; simp [cnfSize]
        rw [hcsz, Nat.mul_add, List.range_succ, List.map_append, List.map_cons, List.map_nil,
          List.map_append, List.map_cons, List.map_nil]
        exact PKTDerivesL.append h1 h2
  have hall := hprefix cnf.length (Nat.le_refl _)
  rw [List.take_length] at hall
  have handR : PKTDerives cnf [] d w ⟨[], [pktTranslate ρ E pktSatCNF]⟩ (11 * cnfSize cnf + 1) := by
    rw [hsat_eq]
    exact PKTDerives.andR ((List.range cnf.length).map clauseDisj) hall
      (by
        rw [← hsat_eq]; simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, Nat.max_zero]; omega)
      (by
        rw [← hsat_eq]; dsimp only [E]
        simp only [PKTSequent.size, PKTFormula.size.sumSize]; omega)
  exact handR.steps_le (by omega)

private def vtc0PairAndL {L : List (Nat × NumTerm)} {A B : SigmaB0Form}
    (π : VTC0Proof L [A, B] []) : VTC0Proof L [.and A B] [] :=
  let C := SigmaB0Form.and A B
  let hA : VTC0Proof L [C] [.s0 A] := .ofV0Ext (.andL₁ A B (.ax A))
  let hB : VTC0Proof L [A, C] [.s0 B] := .weakL A (.ofV0Ext (.andL₂ A B (.ax B)))
  let h1 : VTC0Proof L [C, A, B] [] := .weakL C π
  let h2 : VTC0Proof L [A, C, B] [] := .exchL (Γ₁ := []) C A h1
  let h3 : VTC0Proof L [A, B, C] [] := .exchL (Γ₁ := [A]) C B h2
  let h4 : VTC0Proof L [B, A, C] [] := .exchL (Γ₁ := []) A B h3
  .cutSigmaB0 A hA (.cutSigmaB0 B hB h4)

/-- A coded `VTC⁰` proof-system representation for `S : CNFProofSystem`: provides a length
context `lenCtx`, a `Σ^B_0` syntactic validity predicate `validCode` free of `sAlpha`, and
polynomial two-sorted proof encoders `(encodeRho, encodeProofSigma)` encoding the input CNF in
`sCPos` and `sCNeg`. -/
structure VTC0CodedSystem (S : CNFProofSystem) where
  lenCtx : List (Nat × NumTerm)
  validCode : SigmaB0Form
  validAlphaFresh : validCode.hasStrVar sAlpha = false
  encodeRho : {n : Nat} → {cnf : CNF n} → S.Proof cnf → Nat → Nat
  encodeProofSigma : {n : Nat} → {cnf : CNF n} → S.Proof cnf → Nat → Word
  rho_vN : ∀ {n : Nat} {cnf : CNF n} (π : S.Proof cnf), encodeRho π vN = n
  rho_vC : ∀ {n : Nat} {cnf : CNF n} (π : S.Proof cnf), encodeRho π vC = cnf.length
  alpha_len : ∀ {n : Nat} {cnf : CNF n} (π : S.Proof cnf), (encodeProofSigma π sAlpha).length = n
  cPos_spec : ∀ {n : Nat} {cnf : CNF n} (π : S.Proof cnf) {i v : Nat},
    i < cnf.length → v < n →
    OracleCircuit.lookup (encodeProofSigma π sCPos) (i * n + v) =
      decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = true)
  cNeg_spec : ∀ {n : Nat} {cnf : CNF n} (π : S.Proof cnf) {i v : Nat},
    i < cnf.length → v < n →
    OracleCircuit.lookup (encodeProofSigma π sCNeg) (i * n + v) =
      decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = false)
  len_ok : ∀ {n : Nat} {cnf : CNF n} (π : S.Proof cnf),
    ∀ p ∈ lenCtx, (encodeProofSigma π p.1).length = p.2.eval (encodeRho π) (encodeProofSigma π)
  valid_ok : ∀ {n : Nat} {cnf : CNF n} (π : S.Proof cnf),
    satSigmaB0 (encodeRho π) (encodeProofSigma π) validCode = true
  poly_bound : ∃ c k : Nat, ∀ {n : Nat} {cnf : CNF n} (π : S.Proof cnf),
    let B := c * (S.size π + cnfSize cnf + n + 2) ^ k
    2 ≤ B ∧ (∀ x, encodeRho π x ≤ B) ∧ (∀ X, (encodeProofSigma π X).length ≤ B)

private theorem pkt_refutation_of_vtc0_rfn_at {L : List (Nat × NumTerm)} {validCode : SigmaB0Form}
    (hFresh : validCode.hasStrVar sAlpha = false)
    (d₀ eK eSz : Nat)
    (hTrans : ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S → ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
      (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E L →
      ∃ D_pkt : PKTDerivation ([] : CNF N) (D + d₀)
        ⟨[.and validCode pktSatCNF].map (pktTranslate ρ E),
         ([] : List SigmaB0Form).map (pktTranslate ρ E)⟩,
        D_pkt.stepCount ≤ B ^ eK + 1 ∧ D_pkt.symbolSize ≤ B ^ eSz * S)
    {n : Nat} {cnf : CNF n} (ρ : Nat → Nat) (σ : Nat → Word) (B : Nat)
    (hB2 : 2 ≤ B) (hρB : ∀ x, ρ x ≤ B) (hσB : ∀ X, (σ X).length ≤ B)
    (hL : ∀ p ∈ L, (σ p.1).length = p.2.eval ρ σ)
    (hN : ρ vN = n) (hC : ρ vC = cnf.length) (hAlpha : (σ sAlpha).length = n)
    (hcPos : ∀ {i v : Nat}, i < cnf.length → v < n →
      OracleCircuit.lookup (σ sCPos) (i * n + v) =
        decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = true))
    (hcNeg : ∀ {i v : Nat}, i < cnf.length → v < n →
      OracleCircuit.lookup (σ sCNeg) (i * n + v) =
        decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = false))
    (hVal : satSigmaB0 ρ σ validCode = true) :
    let d_pkt := max (max 6 (validCode.qdepth + 1)) d₀
    let e_all := 2 * max (max (pktSizeExp validCode) (pktSizeExp pktSatCNF)) (max 1 eSz)
    ∃ R : PKTRefutation cnf d_pkt,
      R.symbolSize ≤ 250000 * (B + cnfSize cnf + 2) ^ e_all := by
  intro d_pkt e_all
  let S_all := B + cnfSize cnf + 2
  let eMax := max (max (pktSizeExp validCode) (pktSizeExp pktSatCNF)) (max 1 eSz)
  let E := pktCodedEnv n σ
  have hEB : PKTEnvBounded B 0 1 E := pktCodedEnv_bounded hAlpha hσB
  have hEL : PKTEnvMatchesLen ρ E L := pktCodedEnv_matchesLen ρ σ hAlpha L hL
  obtain ⟨D_pkt0, _, hDsz⟩ := hTrans n B 0 1 hB2 (Nat.le_refl 1) ρ E hρB hEB hEL
  let D_pkt : PKTDerivation ([] : CNF n) d_pkt
      ⟨[pktTranslate ρ E (.and validCode pktSatCNF)], []⟩ :=
    D_pkt0.monoDepth (d₂ := d_pkt) (by omega)
  have hDsz' : D_pkt.symbolSize ≤ B ^ eSz := by
    change D_pkt0.symbolSize ≤ B ^ eSz
    simpa only [Nat.mul_one] using hDsz
  let φ_v := pktTranslate ρ E validCode
  let φ_s := pktTranslate ρ E pktSatCNF
  have hDv : φ_v.depth ≤ validCode.qdepth := by
    simpa only [φ_v, Nat.zero_add] using depth_pktTranslate_le hEB validCode ρ
  have hSzv : φ_v.size ≤ B ^ pktSizeExp validCode := by
    simpa only [Nat.mul_one] using size_pktTranslate_le validCode B 0 1 hB2 (Nat.le_refl 1) ρ E hρB hEB
  have hSzs : φ_s.size ≤ B ^ pktSizeExp pktSatCNF := by
    simpa only [Nat.mul_one] using size_pktTranslate_le pktSatCNF B 0 1 hB2 (Nat.le_refl 1) ρ E hρB hEB
  let w := 4 * (φ_v.size + φ_s.size + cnfSize cnf + 32)
  have hdecV := pkt_decides_pureConst (cnf := cnf) (avail := []) (d := d_pkt) (w := w)
    (fun _ => false) φ_v (pktTranslate_isPureConst ρ σ validCode hFresh)
    (by dsimp only [d_pkt]; omega) (by dsimp only [w]; omega)
  have hevV : φ_v.eval (fun _ => false) = true := by
    rw [pktTranslate_eval_of_fresh_alpha ρ σ _ validCode hFresh]; exact hVal
  rw [hevV] at hdecV
  dsimp only [PKTDecides] at hdecV
  have hsatS := pkt_derives_pktSatCNF (cnf := cnf) (d := d_pkt) (w := w)
    ρ σ hN hC hAlpha hcPos hcNeg (by dsimp only [d_pkt]; omega)
    (by change φ_s.size + 2 * cnfSize cnf + 32 ≤ w; dsimp only [w]; omega)
  have hds : φ_s.depth ≤ 5 := by
    have hdp : φ_s.depth ≤ 0 + pktSatCNF.qdepth := depth_pktTranslate_le hEB pktSatCNF ρ
    have hq : pktSatCNF.qdepth ≤ 5 := by decide
    omega
  have hand : PKTDerives cnf [] d_pkt w ⟨[], [.andList [φ_v, φ_s]]⟩
      (4 * φ_v.size + (11 * cnfSize cnf + 2) + 1) := by
    refine pkt_andR2 hdecV hsatS ?_ ?_
    · simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_zero]
      dsimp only [d_pkt]; omega
    · simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega
  obtain ⟨D_left, _, hLsz⟩ := hand.toDerivation
    (by
      simp only [PKTSequent.depth, PKTFormula.depth.maxDepth, PKTFormula.depth, Nat.max_zero]
      dsimp only [d_pkt]; omega)
    (by simp only [PKTSequent.size, PKTFormula.size.sumSize, PKTFormula.size]; omega)
  change PKTDerivation cnf d_pkt ⟨[], [pktTranslate ρ E (.and validCode pktSatCNF)]⟩ at D_left
  obtain ⟨R, hRsz⟩ := pktDerivation_cut_to_refutation D_left D_pkt
  refine ⟨R.monoDepth (by omega), ?_⟩
  change R.symbolSize ≤ 250000 * (B + cnfSize cnf + 2) ^ e_all
  have hSpos : 1 ≤ S_all := by dsimp only [S_all]; omega
  have hBS : B ≤ S_all := by dsimp only [S_all]; omega
  have hPowMax : ∀ k, k ≤ eMax → S_all ^ k ≤ S_all ^ eMax := fun k hk =>
    Nat.pow_le_pow_right hSpos hk
  have hS1 : S_all ≤ S_all ^ eMax := by
    simpa only [Nat.pow_one] using hPowMax 1 (by dsimp only [eMax]; omega)
  have h1 : B ^ pktSizeExp validCode ≤ S_all ^ eMax :=
    Nat.le_trans (Nat.pow_le_pow_left hBS _) (hPowMax _ (by dsimp only [eMax]; omega))
  have h2 : B ^ pktSizeExp pktSatCNF ≤ S_all ^ eMax :=
    Nat.le_trans (Nat.pow_le_pow_left hBS _) (hPowMax _ (by dsimp only [eMax]; omega))
  have h3 : B ^ eSz ≤ S_all ^ eMax :=
    Nat.le_trans (Nat.pow_le_pow_left hBS _) (hPowMax _ (by dsimp only [eMax]; omega))
  have hEmaxPos : 1 ≤ S_all ^ eMax := Nat.pow_pos hSpos
  have hcs : cnfSize cnf ≤ S_all ^ eMax := Nat.le_trans (by dsimp only [S_all]; omega) hS1
  have hM : φ_v.size + φ_s.size + cnfSize cnf + 32 ≤ 35 * S_all ^ eMax := by omega
  have hwM : w ≤ 140 * S_all ^ eMax := by dsimp only [w]; omega
  have hkM : 4 * φ_v.size + (11 * cnfSize cnf + 2) + 2 ≤ 19 * S_all ^ eMax := by omega
  have hsq : S_all ^ eMax * S_all ^ eMax = S_all ^ e_all := by
    rw [← Nat.pow_add]; congr 1; dsimp only [e_all, eMax]; omega
  have hprod : (4 * φ_v.size + (11 * cnfSize cnf + 2) + 2) * w ≤ 2660 * S_all ^ e_all := by
    calc (4 * φ_v.size + (11 * cnfSize cnf + 2) + 2) * w
        ≤ (19 * S_all ^ eMax) * (140 * S_all ^ eMax) := Nat.mul_le_mul hkM hwM
      _ = 2660 * (S_all ^ eMax * S_all ^ eMax) := by
          have : 19 * 140 = 2660 := rfl; rw [← this]; ac_rfl
      _ = 2660 * S_all ^ e_all := by rw [hsq]
  have hE2Pos : 1 ≤ S_all ^ e_all := Nat.pow_pos hSpos
  have hE1le2 : S_all ^ eMax ≤ S_all ^ e_all :=
    Nat.pow_le_pow_right hSpos (by dsimp only [e_all, eMax]; omega)
  have hLsz' : D_left.symbolSize ≤ (4 * φ_v.size + (11 * cnfSize cnf + 2) + 2) * w + 1 := by
    have heq : 4 * φ_v.size + (11 * cnfSize cnf + 2) + 1 + 1 =
        4 * φ_v.size + (11 * cnfSize cnf + 2) + 2 := by omega
    rwa [heq] at hLsz
  have hDpkt_le : D_pkt.symbolSize ≤ S_all ^ e_all :=
    Nat.le_trans hDsz' (Nat.le_trans h3 hE1le2)
  have hDleft_le : D_left.symbolSize ≤ 2660 * S_all ^ e_all + 1 :=
    Nat.le_trans hLsz' (Nat.add_le_add_right hprod 1)
  have hRfin : R.symbolSize ≤ D_left.symbolSize + D_pkt.symbolSize + 1 := hRsz
  change R.symbolSize ≤ 250000 * S_all ^ e_all
  calc R.symbolSize
      ≤ D_left.symbolSize + D_pkt.symbolSize + 1 := hRfin
    _ ≤ (2660 * S_all ^ e_all + 1) + S_all ^ e_all + 1 :=
        Nat.add_le_add_right (Nat.add_le_add hDleft_le hDpkt_le) 1
    _ ≤ 250000 * S_all ^ e_all := by omega

private theorem poly_lift_base {cB kB e_all T B : Nat}
    (hB : B = cB * T ^ kB) (hT : 2 ≤ T) :
    (B + T + 2) ^ e_all ≤ (cB + 2) ^ e_all * T ^ ((kB + 1) * e_all) := by
  have hTpos : 1 ≤ T := by omega
  have h1 : T ≤ T ^ (kB + 1) := Nat.le_self_pow (Nat.succ_ne_zero kB) T
  have h2 : T ^ kB ≤ T ^ (kB + 1) := Nat.pow_le_pow_right hTpos (Nat.le_succ kB)
  have h3 : 2 ≤ T ^ (kB + 1) := Nat.le_trans hT h1
  have h4 : B + T + 2 ≤ (cB + 2) * T ^ (kB + 1) := by
    calc B + T + 2 = cB * T ^ kB + T + 2 := by rw [hB]
      _ ≤ cB * T ^ (kB + 1) + T ^ (kB + 1) + T ^ (kB + 1) := by
          have hm := Nat.mul_le_mul_left cB h2; omega
      _ = (cB + 2) * T ^ (kB + 1) := by simp only [Nat.add_mul]; omega
  calc (B + T + 2) ^ e_all
      ≤ ((cB + 2) * T ^ (kB + 1)) ^ e_all := Nat.pow_le_pow_left h4 e_all
    _ = (cB + 2) ^ e_all * (T ^ (kB + 1)) ^ e_all := Nat.mul_pow _ _ e_all
    _ = (cB + 2) ^ e_all * T ^ ((kB + 1) * e_all) := by rw [Nat.pow_mul]

/-- **Cook–Nguyen Chapter X §2 Simulation-via-Reflection (`vtc0_rfn_implies_pkt_p_simulates`):**
If `S : CNFProofSystem` admits a polynomial two-sorted `VTC⁰` coding (`VTC0CodedSystem S`)
whose reflection principle `RFN(S)` is provable in `VTC⁰`, then constant-depth `TC⁰`-Frege
(`tc0PKFregeSystem d`) `p`-simulates `S`. -/
theorem vtc0_rfn_implies_pkt_p_simulates {S : CNFProofSystem} (C : VTC0CodedSystem S)
    (hRfn : Nonempty (VTC0Proof C.lenCtx [C.validCode, pktSatCNF] [])) :
    ∃ d : Nat, PSimulates (tc0PKFregeSystem d) S := by
  obtain ⟨πR⟩ := hRfn
  have hPair : VTC0Proof C.lenCtx [.and C.validCode pktSatCNF] [] := vtc0PairAndL πR
  obtain ⟨d₀, eK, eSz, hTrans⟩ := vtc0_proof_translates_to_poly_pkt_env (Δ := []) hPair
  obtain ⟨cB, kB, hPoly⟩ := C.poly_bound
  let d_pkt := max (max 6 (C.validCode.qdepth + 1)) d₀
  let e_all := 2 * max (max (pktSizeExp C.validCode) (pktSizeExp pktSatCNF)) (max 1 eSz)
  refine ⟨d_pkt, 250000 * (cB + 2) ^ e_all, (kB + 1) * e_all, fun {n} {cnf} π => ?_⟩
  obtain ⟨hB2, hρB, hσB⟩ := hPoly π
  obtain ⟨R, hRsz⟩ := pkt_refutation_of_vtc0_rfn_at C.validAlphaFresh d₀ eK eSz hTrans
    (C.encodeRho π) (C.encodeProofSigma π) (cB * (S.size π + cnfSize cnf + n + 2) ^ kB)
    hB2 hρB hσB (C.len_ok π) (C.rho_vN π) (C.rho_vC π) (C.alpha_len π)
    (C.cPos_spec π) (C.cNeg_spec π) (C.valid_ok π)
  refine ⟨R, ?_⟩
  let T := S.size π + cnfSize cnf + n + 2
  have hT2 : 2 ≤ T := by dsimp only [T]; omega
  have hlift := poly_lift_base (cB := cB) (kB := kB) (e_all := e_all) (T := T) rfl hT2
  have hc_pos : cnfSize cnf ≤ T := by dsimp only [T]; omega
  have hBmono : cB * T ^ kB + cnfSize cnf + 2 ≤ cB * T ^ kB + T + 2 := by omega
  have hpowmono : (cB * T ^ kB + cnfSize cnf + 2) ^ e_all ≤ (cB * T ^ kB + T + 2) ^ e_all :=
    Nat.pow_le_pow_left hBmono e_all
  calc (tc0PKFregeSystem d_pkt).size R
      ≤ 250000 * (cB * T ^ kB + cnfSize cnf + 2) ^ e_all := hRsz
    _ ≤ 250000 * (cB * T ^ kB + T + 2) ^ e_all := Nat.mul_le_mul_left _ hpowmono
    _ ≤ 250000 * ((cB + 2) ^ e_all * T ^ ((kB + 1) * e_all)) := Nat.mul_le_mul_left _ hlift
    _ = 250000 * (cB + 2) ^ e_all * T ^ ((kB + 1) * e_all) := (Nat.mul_assoc _ _ _).symm

/-- Constructive `VTC0CodedSystem` instance for depth-`d` `TC⁰`-Frege (`tc0PKFregeSystem d`). -/
def pktVTC0CodedSystem (d : Nat) : VTC0CodedSystem (tc0PKFregeSystem d) where
  lenCtx := pktLenCtx d
  validCode := pktValidCode d
  validAlphaFresh := pktValidCode_hasStrVar_alpha d
  encodeRho := fun π => pktEncodeRho π
  encodeProofSigma := fun π => pktEncodeSigma π (fun _ => false)
  rho_vN := fun _ => rfl
  rho_vC := fun _ => rfl
  alpha_len := fun {n} _ => by simp [pktEncodeSigma, sAlpha]
  cPos_spec := fun {n} {cnf} π {i v} hi hv => by
    have hne : sCPos ≠ sAlpha := by decide
    dsimp only [pktEncodeSigma]
    rw [updateEnv_ne _ _ hne, pktLookup_sCPos π hi hv,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  cNeg_spec := fun {n} {cnf} π {i v} hi hv => by
    have hne : sCNeg ≠ sAlpha := by decide
    dsimp only [pktEncodeSigma]
    rw [updateEnv_ne _ _ hne, pktLookup_sCNeg π hi hv,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  len_ok := fun π => (pktCode_adequate π (fun _ => false)).2.1
  valid_ok := fun π => (pktCode_adequate π (fun _ => false)).2.2.1
  poly_bound := by
    refine ⟨d + 2, 3, fun {n} {cnf} π => ?_⟩
    let T := (tc0PKFregeSystem d).size π + cnfSize cnf + n + 2
    let B := (d + 2) * T ^ 3
    have hT2 : 2 ≤ T := by dsimp only [T]; omega
    have h1 : 1 ≤ T := by omega
    have hT3 : T ≤ T ^ 3 := Nat.le_self_pow (by decide) T
    have hC : cnf.length ≤ cnfSize cnf := length_le_cnfSize cnf
    have hR0 : ∀ x, pktEncodeRho π x ≤ T := by
      intro x
      have had := (pktCode_adequate π (fun _ => false)).1 x
      exact Nat.le_trans had (by dsimp only [T, tc0PKFregeSystem]; omega)
    have hB2 : 2 ≤ B := by
      have : 2 ≤ (d + 2) * 2 := by omega
      exact Nat.le_trans this (Nat.mul_le_mul_left (d + 2) (Nat.le_trans hT2 hT3))
    refine ⟨hB2, fun x => Nat.le_trans (hR0 x) (Nat.le_trans hT3 (Nat.le_mul_of_pos_left _ (by omega))), ?_⟩
    have hlen := (pktCode_adequate π (fun _ => false)).2.1
    intro X
    have hmem : ∀ p ∈ pktLenCtx d,
        (pktEncodeSigma π (fun _ => false) p.1).length ≤ (d + 2) * T ^ 3 := by
      intro p hp
      rw [hlen p hp]
      have hN : pktEncodeRho π vN ≤ T := hR0 vN
      have hC' : pktEncodeRho π vC ≤ T := hR0 vC
      have hF : pktEncodeRho π vF ≤ T := hR0 vF
      have hSm1 : pktEncodeRho π vSm1 ≤ T := hR0 vSm1
      have hM : pktEncodeRho π vM ≤ T := hR0 vM
      have hStr : (pktStride).eval (pktEncodeRho π) (pktEncodeSigma π (fun _ => false)) ≤ T + 1 := by
        dsimp only [pktStride, NumTerm.eval, NumTerm.evalLen]; omega
      have hd1 : (numConst (d + 1)).eval (pktEncodeRho π) (pktEncodeSigma π (fun _ => false)) ≤ d + 2 := by
        dsimp only [NumTerm.eval]; rw [numConst_evalLen]; omega
      have hTT : T * T ≤ T ^ 3 := by
        rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.pow_two]
        exact Nat.le_mul_of_pos_right _ (by omega)
      have hTTT : T * T * T = T ^ 3 := by
        rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.pow_two]
      have hT1 : T * (T + 1) ≤ 2 * T ^ 2 := by
        have hTle : T ≤ T * T := Nat.le_mul_of_pos_right _ h1
        rw [Nat.pow_two, Nat.mul_add, Nat.mul_one]; omega
      simp only [pktLenCtx, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        try (exact Nat.le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega)))
        try (
          exact Nat.le_trans (Nat.mul_le_mul (by omega) (by omega))
            (Nat.le_trans hTT (Nat.le_mul_of_pos_left _ (by omega))))
        try (
          have hm := Nat.mul_le_mul hF (by omega : pktEncodeRho π vSm1 + 1 ≤ T + 1)
          have h2T : 2 * T ^ 2 ≤ (d + 2) * T ^ 3 := by
            have hT23 : T ^ 2 ≤ T ^ 3 := Nat.pow_le_pow_right h1 (by decide : 2 ≤ 3)
            exact Nat.le_trans (Nat.mul_le_mul_left 2 hT23) (Nat.mul_le_mul_right _ (by omega))
          exact Nat.le_trans hm (Nat.le_trans hT1 h2T))
        try (
          have hm := Nat.mul_le_mul
            (Nat.mul_le_mul hF (by omega : pktEncodeRho π vSm1 + 1 ≤ T + 1)) hF
          have hm2 : T * (T + 1) * T ≤ (d + 2) * T ^ 3 := by
            have hstep := Nat.mul_le_mul_right T hT1
            have hmul : 2 * T ^ 2 * T = 2 * T ^ 3 := by
              rw [Nat.mul_assoc, ← Nat.pow_succ T 2]
            rw [hmul] at hstep
            exact Nat.le_trans hstep (Nat.mul_le_mul_right _ (by omega))
          exact Nat.le_trans hm hm2)
        try (
          have hm := Nat.mul_le_mul hF hd1
          have h1' : T * (d + 2) ≤ (d + 2) * T ^ 3 := by
            rw [Nat.mul_comm T (d + 2)]
            exact Nat.mul_le_mul_left (d + 2) hT3
          exact Nat.le_trans hm h1')
    rcases Nat.lt_or_ge X 20 with hlt | hge
    · have hfst : (pktLenCtx d).map Prod.fst = List.range 20 := rfl
      have hFin : ∀ k : Fin 20, k.val ∈ List.range 20 := by decide
      have hXmem : X ∈ (pktLenCtx d).map Prod.fst := by rw [hfst]; exact hFin ⟨X, hlt⟩
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hXmem
      exact hmem p hp
    · have hsA : sAlpha = 0 := rfl
      have hnil : pktEncodeSigma π (fun _ => false) X = [] := by
        dsimp only [pktEncodeSigma]
        rw [updateEnv_ne _ _ (by omega)]
        match X with
        | n + 20 => rfl
      rw [hnil, List.length_nil]
      exact Nat.zero_le _

/-- **Self-Reflection of `TC⁰`-Frege (`tc0_frege_self_reflection`):**
For every depth bound `d`:
1. `TC⁰`-Frege (`PKT`) proves its own reflection principle `⟦pktValidCode d, pktSatCNF ⇒⟧_{ρ, E}`
   in constant depth `D + d₀` and polynomial size `B ^ eSz * S` for every bounded formula
   environment `E` matching `pktLenCtx d`;
2. Via `vtc0_rfn_implies_pkt_p_simulates`, some fixed constant-depth `tc0PKFregeSystem d'`
   `p`-simulates `tc0PKFregeSystem d` through the reflection cut. -/
theorem tc0_frege_self_reflection (d : Nat) :
    (∃ d₀ eK eSz : Nat, ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
        (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E (pktLenCtx d) →
        ∃ D_pkt : PKTDerivation ([] : CNF N) (D + d₀)
          ⟨[pktTranslate ρ E (pktValidCode d), pktTranslate ρ E pktSatCNF], []⟩,
          D_pkt.stepCount ≤ B ^ eK + 1 ∧ D_pkt.symbolSize ≤ B ^ eSz * S) ∧
    (∃ d' : Nat, PSimulates (tc0PKFregeSystem d') (tc0PKFregeSystem d)) := by
  refine ⟨?_, vtc0_rfn_implies_pkt_p_simulates (pktVTC0CodedSystem d) ⟨vtc0_proves_pkt_reflection d⟩⟩
  simpa only [List.map] using vtc0_proof_translates_to_poly_pkt_env (Δ := []) (vtc0_proves_pkt_reflection d)

/-! ## Section 3: `NC¹`-Frege Self-Reflection & Conditional Collapse Bridges -/

/-- **`NC¹`-Frege Self-Reflection (`nc1_frege_self_reflection`):**
1. Compiling `vnc1_proves_nc1_frege_reflection` via `vnc1_proof_translates_to_poly_frege_env`
   yields `O(log B)`-depth, polynomial-size `DAGFregeProof`s of the coded reflection principle
   `⟦nc1ValidCode, pktSatCNF ⇒⟧_{ρ, E}` across every `BFormEnvBounded` environment `E` matching
   `nc1LenCtx`;
2. Unrestricted `dagFregeCNFSystem` and `treeFregeCNFSystem` `p`-simulate every
   `logDepthFregeCNFSystem C₁ C₂` and reciprocally `logDepthFrege_p_simulates_frege` compiles
   every Frege refutation into `O(log n)`-depth `NC¹`-Frege. -/
theorem nc1_frege_self_reflection :
    (∃ cD dC eSz : Nat, ∀ (B D S : Nat), 2 ≤ B → 1 ≤ S →
      ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
        (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen nc1LenCtx ρ E →
        ∃ D_dag : DAGFregeProof (bSeqForm ([nc1ValidCode, pktSatCNF].map (bformTranslate ρ E)) []),
          D_dag.dagMaxDepth ≤ D + cD * (Nat.log2 B + 1) + dC ∧ D_dag.dagSize ≤ B ^ eSz * S) ∧
    (∀ C₁ C₂ : Nat, PSimulates dagFregeCNFSystem (logDepthFregeCNFSystem C₁ C₂)) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : DAGFregeProof (.neg (cnfToBalBForm cnf))),
      ∃ π₀ : DAGFregeProof (.neg (cnfToBalBForm cnf)),
        π₀.dagSize ≤ 2 * 10 ^ 11 * (π.dagSize + 1) ^ 10 ∧
        π₀.dagMaxDepth ≤ max (BForm.neg (cnfToBalBForm cnf)).bDepth (13 * Nat.log2 (π.dagSize + 1) + 145) + 40) := by
  refine ⟨?_, fun _ _ => ⟨1, 1, fun π => ⟨π.1, by simp [dagFregeCNFSystem, logDepthFregeCNFSystem]; omega⟩⟩, ?_⟩
  · simpa only [List.map] using
      vnc1_proof_translates_to_poly_frege_env (Δ := []) vnc1_proves_nc1_frege_reflection
  · intro n cnf π
    exact (logDepthFrege_p_simulates_frege π).2.2.1

private theorem nc1LenCtx_bounds {M C₁ C₂ : Nat} (hM : 1 ≤ M) (hC₁ : 1 ≤ C₁)
    (ρ : Nat → Nat) (σ : Nat → Word)
    (hLen : ∀ p ∈ nc1LenCtx, (σ p.1).length = p.2.eval ρ σ)
    (hR : ∀ x, ρ x ≤ C₁ * M ^ C₂)
    (hNil : ∀ X, (X = 30 ∨ 34 ≤ X) → σ X = []) :
    (∀ x, ρ x ≤ (2 * C₁ + 1) ^ 3 * M ^ (3 * C₂)) ∧
    (∀ X, (σ X).length ≤ (2 * C₁ + 1) ^ 3 * M ^ (3 * C₂)) := by
  let R := C₁ * M ^ C₂
  have h1 : 1 ≤ R := Nat.mul_pos hC₁ (Nat.pow_pos hM)
  have hBound : ∀ X, X ≤ 33 → (σ X).length ≤ (2 * R) ^ 3 := by
    intro X hX
    have hOne : ∀ p ∈ nc1LenCtx, (σ p.1).length ≤ (2 * R) ^ 3 := by
      intro p hp
      rw [hLen p hp]
      have hN : ρ nvN ≤ R := hR nvN
      have hC : ρ nvC ≤ R := hR nvC
      have hA : ρ nvA ≤ R := hR nvA
      have hMv : ρ nvM ≤ R := hR nvM
      have h2A : nc1TwoA.evalLen ρ (fun U => (σ U).length) ≤ 2 * R := by
        dsimp only [nc1TwoA, NumTerm.evalLen]; omega
      have hGrid : nc1GridLen.evalLen ρ (fun U => (σ U).length) ≤ 2 * R * R := by
        dsimp only [nc1GridLen, NumTerm.evalLen]
        exact Nat.mul_le_mul h2A hMv
      have hR1 : R ≤ 2 * R := by omega
      have hRR : R * R ≤ (2 * R) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul hR1 hR1
      have h2R12 : (2 * R) ≤ (2 * R) ^ 3 := Nat.le_self_pow (by decide) (2 * R)
      have h2R23 : (2 * R) ^ 2 ≤ (2 * R) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have hGrid3 : 2 * R * R ≤ (2 * R) ^ 3 := by
        have h12 : 2 * R * R ≤ (2 * R) ^ 2 * (2 * R) := by
          have h2le : 2 * R ≤ (2 * R) ^ 2 := by
            rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
          exact Nat.mul_le_mul h2le (by omega)
        simpa only [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ] using h12
      simp only [nc1LenCtx, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl
      all_goals
        dsimp only [NumTerm.eval, NumTerm.evalLen]
        try exact Nat.le_trans hN (Nat.le_trans hR1 h2R12)
        try exact Nat.le_trans hMv (Nat.le_trans hR1 h2R12)
        try exact Nat.le_trans hR1 h2R12
        try exact Nat.le_trans (Nat.mul_le_mul hC hN) (Nat.le_trans hRR h2R23)
        try exact Nat.le_trans hGrid hGrid3
        try exact Nat.le_trans h2A h2R12
        try exact Nat.le_trans (Nat.mul_le_mul hMv hMv) (Nat.le_trans hRR h2R23)
        try
          exact Nat.le_trans (Nat.mul_le_mul hC h2A)
            (Nat.le_trans (by rw [Nat.pow_two]; exact Nat.mul_le_mul hR1 (Nat.le_refl _)) h2R23)
        try (
          have hm := Nat.mul_le_mul hGrid hN
          have hm2 : 2 * R * R * R ≤ (2 * R) ^ 3 :=
            calc 2 * R * R * R
                ≤ 2 * R * (2 * R) * (2 * R) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left (2 * R) hR1) hR1
              _ = (2 * R) ^ 3 := by
                  rw [show (3 : Nat) = 2 + 1 from rfl, Nat.pow_succ, Nat.pow_two]
          exact Nat.le_trans hm hm2)
        try (
          have hm := Nat.mul_le_mul hMv (Nat.mul_le_mul h2A h2A)
          have hm2 : R * (2 * R * (2 * R)) ≤ (2 * R) ^ 3 :=
            calc R * (2 * R * (2 * R))
                ≤ (2 * R) * (2 * R * (2 * R)) := Nat.mul_le_mul hR1 (Nat.le_refl _)
              _ = (2 * R) * (2 * R) ^ 2 := by rw [Nat.pow_two]
              _ = (2 * R) ^ 3 := by rw [Nat.mul_comm, ← Nat.pow_succ]
          exact Nat.le_trans hm hm2)
    by_cases h30 : X = 30
    · subst h30; rw [hNil 30 (Or.inl rfl)]; exact Nat.zero_le _
    · have hFin : ∀ k : Fin 34, k.val ≠ 30 → nc1LenCtx.any (fun p => p.1 == k.val) = true := by
        decide
      obtain ⟨p, hp, hpeq⟩ := List.any_eq_true.mp (hFin ⟨X, by omega⟩ h30)
      have hp1 : p.1 = X := beq_iff_eq.mp hpeq
      rw [← hp1]
      exact hOne p hp
  have hPowEq : (2 * R) ^ 3 = (2 * C₁) ^ 3 * M ^ (3 * C₂) := by
    calc (2 * R) ^ 3 = (2 * C₁ * M ^ C₂) ^ 3 := by dsimp only [R]; rw [Nat.mul_assoc]
      _ = (2 * C₁) ^ 3 * (M ^ C₂) ^ 3 := Nat.mul_pow _ _ 3
      _ = (2 * C₁) ^ 3 * M ^ (3 * C₂) := by rw [← Nat.pow_mul, Nat.mul_comm C₂ 3]
  have hC_le : (2 * C₁) ^ 3 ≤ (2 * C₁ + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hFin : (2 * R) ^ 3 ≤ (2 * C₁ + 1) ^ 3 * M ^ (3 * C₂) := by
    rw [hPowEq]; exact Nat.mul_le_mul_right _ hC_le
  refine ⟨fun x => ?_, fun X => ?_⟩
  · have hR_le : R ≤ (2 * R) ^ 3 := Nat.le_trans (by omega : R ≤ 2 * R)
      (Nat.le_self_pow (by decide) (2 * R))
    exact Nat.le_trans (hR x) (Nat.le_trans hR_le hFin)
  · rcases Nat.lt_or_ge X 34 with hlt | hge
    · exact Nat.le_trans (hBound X (by omega)) hFin
    · rw [hNil X (Or.inr hge), List.length_nil]; exact Nat.zero_le _

private theorem nc1EncodeSigma_nil {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    (X : Nat) (hX : X = 30 ∨ 34 ≤ X) :
    nc1EncodeSigma π α X = [] := by
  rcases hX with rfl | hge
  · rfl
  · match X with
    | m + 34 => rfl

private theorem nc1_cPos_spec {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {i v : Nat} (hi : i < cnf.length) (hv : v < n) :
    OracleCircuit.lookup (nc1EncodeSigma π α sCPos) (i * n + v) =
      decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = true) := by
  dsimp only [nc1EncodeSigma, sCPos, nc1WordCPos]
  exact nc1Tab2D_lookup _ hi hv

private theorem nc1_cNeg_spec {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf))) (α : Fin n → Bool)
    {i v : Nat} (hi : i < cnf.length) (hv : v < n) :
    OracleCircuit.lookup (nc1EncodeSigma π α sCNeg) (i * n + v) =
      decide (∃ l ∈ cnf.getD i [], l.var.val = v ∧ l.sign = false) := by
  dsimp only [nc1EncodeSigma, sCNeg, nc1WordCNeg]
  exact nc1Tab2D_lookup _ hi hv

/-- Constructive `VTC0CodedSystem` instance for `logDepthFregeCNFSystem C₁ C₂` (`NC¹`-Frege). -/
def nc1VTC0CodedSystem (C₁ C₂ : Nat) : VTC0CodedSystem (logDepthFregeCNFSystem C₁ C₂) where
  lenCtx := nc1LenCtx
  validCode := nc1ValidCode
  validAlphaFresh := nc1ValidCode_hasStrVar_alpha
  encodeRho := fun π => nc1EncodeRho π.1
  encodeProofSigma := fun π => nc1EncodeSigma π.1 (fun _ => false)
  rho_vN := fun _ => rfl
  rho_vC := fun _ => rfl
  alpha_len := fun {n} _ => by simp [nc1EncodeSigma, sAlpha]
  cPos_spec := fun {n} {cnf} π {i v} hi hv => nc1_cPos_spec π.1 (fun _ => false) hi hv
  cNeg_spec := fun {n} {cnf} π {i v} hi hv => nc1_cNeg_spec π.1 (fun _ => false) hi hv
  len_ok := fun π => (nc1Code_adequate_logDepth π (fun _ => false)).2.1
  valid_ok := fun π => (nc1Code_adequate_logDepth π (fun _ => false)).2.2.1
  poly_bound := by
    let c₀ := 64 + 2 * 4 ^ C₂ + 2
    let k₀ := 2 * C₁ + 1
    refine ⟨(2 * c₀ + 1) ^ 3, 3 * k₀, fun {n} {cnf} π => ?_⟩
    let T := (logDepthFregeCNFSystem C₁ C₂).size π + cnfSize cnf + n + 2
    have hT2 : 2 ≤ T := by dsimp only [T]; omega
    have had := nc1Code_adequate_logDepth π (fun _ => false)
    have hC : cnf.length ≤ cnfSize cnf := length_le_cnfSize cnf
    have hSz1 : π.1.dagSize + 2 ≤ T := by
      dsimp only [T, logDepthFregeCNFSystem]; omega
    have hPow1 : (π.1.dagSize + 2) ^ (2 * C₁) ≤ T ^ k₀ :=
      Nat.le_trans (Nat.pow_le_pow_left hSz1 (2 * C₁))
        (Nat.pow_le_pow_right (by omega) (by dsimp only [k₀]; omega))
    have h1_le_Tk : 1 ≤ T ^ k₀ := Nat.pow_pos (by omega)
    have hT_le_Tk : T ≤ T ^ k₀ := Nat.le_self_pow (by dsimp only [k₀]; omega) T
    have hRho : ∀ x, nc1EncodeRho π.1 x ≤ c₀ * T ^ k₀ := by
      intro x
      have hax := had.1 x
      have h64 : 64 ≤ 64 * T ^ k₀ := by omega
      have h2C : 2 * 4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁) ≤ (2 * 4 ^ C₂) * T ^ k₀ :=
        Nat.mul_le_mul_left _ hPow1
      have hRest : π.1.dagSize + cnf.length + n ≤ T ^ k₀ :=
        Nat.le_trans (by dsimp only [T, logDepthFregeCNFSystem]; omega) hT_le_Tk
      have hSum : 64 + 2 * 4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁) +
          π.1.dagSize + cnf.length + n ≤ c₀ * T ^ k₀ := by
        dsimp only [c₀]; simp only [Nat.add_mul]; omega
      exact Nat.le_trans hax hSum
    have hc0 : 1 ≤ c₀ := by dsimp only [c₀]; omega
    have hk0 : 1 ≤ k₀ := by dsimp only [k₀]; omega
    have ⟨hR', hS'⟩ := nc1LenCtx_bounds (by omega : 1 ≤ T) hc0 (nc1EncodeRho π.1)
      (nc1EncodeSigma π.1 (fun _ => false)) had.2.1 hRho
      (fun X hX => nc1EncodeSigma_nil π.1 (fun _ => false) X hX)
    have hB2 : 2 ≤ (2 * c₀ + 1) ^ 3 * T ^ (3 * k₀) := by
      have h1' : 2 ≤ (2 * c₀ + 1) ^ 3 := by
        have : 3 ≤ 2 * c₀ + 1 := by omega
        exact Nat.le_trans (by omega) (Nat.le_self_pow (by decide) (2 * c₀ + 1))
      exact Nat.le_trans h1' (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    refine ⟨hB2, ?_, ?_⟩
    · intro x; simpa only [T, logDepthFregeCNFSystem] using hR' x
    · intro X; simpa only [T, logDepthFregeCNFSystem] using hS' X

private theorem dagFrege_4pow_depth_poly {n : Nat} {cnf : CNF n}
    (π : DAGFregeProof (.neg (cnfToBalBForm cnf)))
    {π₀ : DAGFregeProof (.neg (cnfToBalBForm cnf))}
    (hSz : π₀.dagSize ≤ 2 * 10 ^ 11 * (π.dagSize + 1) ^ 10)
    (hDep : π₀.dagMaxDepth ≤ max (BForm.neg (cnfToBalBForm cnf)).bDepth
      (13 * Nat.log2 (π.dagSize + 1) + 145) + 40) :
    let T := π.dagSize + cnfSize cnf + n + 2
    max 64 (2 * 4 ^ π₀.dagMaxDepth) + π₀.dagSize + cnf.length + n ≤
      (2 * 10 ^ 11 + 2 * 4 ^ 185 + 66) * T ^ 26 := by
  intro T
  have hT2 : 2 ≤ T := by dsimp only [T]; omega
  have hcLen : ∀ c ∈ cnf, c.length ≤ cnfSize cnf + 1 := fun c hc => by
    have := length_lt_cnfSize hc; omega
  have hCnfD : (BForm.neg (cnfToBalBForm cnf)).bDepth ≤
      2 * Nat.log2 cnf.length + Nat.log2 (cnfSize cnf + 1) + 5 := by
    have hb := bDepth_cnfToBalBForm_le cnf (cnfSize cnf + 1) hcLen
    dsimp only [BForm.bDepth]; omega
  have hl1 : Nat.log2 cnf.length ≤ Nat.log2 T :=
    nat_log2_mono (Nat.le_trans (length_le_cnfSize cnf) (by dsimp only [T]; omega))
  have hl2 : Nat.log2 (cnfSize cnf + 1) ≤ Nat.log2 T := nat_log2_mono (by dsimp only [T]; omega)
  have hl3 : Nat.log2 (π.dagSize + 1) ≤ Nat.log2 T := nat_log2_mono (by dsimp only [T]; omega)
  have hD : π₀.dagMaxDepth ≤ 13 * Nat.log2 T + 185 := by omega
  have h2log : 2 ^ Nat.log2 T ≤ T := Nat.log2_self_le (by omega)
  have h4log : 4 ^ Nat.log2 T ≤ T ^ 2 := by
    rw [show (4 : Nat) = 2 ^ 2 from rfl, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
    exact Nat.pow_le_pow_left h2log 2
  have h4pow : 4 ^ π₀.dagMaxDepth ≤ 4 ^ 185 * T ^ 26 := by
    calc 4 ^ π₀.dagMaxDepth ≤ 4 ^ (13 * Nat.log2 T + 185) := Nat.pow_le_pow_right (by decide) hD
      _ = 4 ^ (13 * Nat.log2 T) * 4 ^ 185 := Nat.pow_add _ _ _
      _ = 4 ^ 185 * (4 ^ Nat.log2 T) ^ 13 := by rw [Nat.mul_comm 13, Nat.pow_mul, Nat.mul_comm]
      _ ≤ 4 ^ 185 * (T ^ 2) ^ 13 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4log 13)
      _ = 4 ^ 185 * T ^ 26 := by rw [← Nat.pow_mul]
  have h2pow : 2 * 4 ^ π₀.dagMaxDepth ≤ 2 * 4 ^ 185 * T ^ 26 := by
    calc 2 * 4 ^ π₀.dagMaxDepth ≤ 2 * (4 ^ 185 * T ^ 26) := Nat.mul_le_mul_left 2 h4pow
      _ = 2 * 4 ^ 185 * T ^ 26 := (Nat.mul_assoc _ _ _).symm
  have h1_le_T26 : 1 ≤ T ^ 26 := Nat.pow_pos (by omega)
  have hT_le_T26 : T ≤ T ^ 26 := Nat.le_self_pow (by decide) T
  have hMax : max 64 (2 * 4 ^ π₀.dagMaxDepth) ≤ (64 + 2 * 4 ^ 185) * T ^ 26 := by
    refine Nat.max_le.mpr ⟨?_, ?_⟩
    · have h1 : 64 ≤ 64 * T ^ 26 := Nat.le_mul_of_pos_right 64 h1_le_T26
      have h2 : 64 * T ^ 26 ≤ (64 + 2 * 4 ^ 185) * T ^ 26 := Nat.mul_le_mul_right _ (by omega)
      exact Nat.le_trans h1 h2
    · exact Nat.le_trans h2pow (Nat.mul_le_mul_right _ (by omega))
  have hSz1 : π₀.dagSize ≤ 2 * 10 ^ 11 * T ^ 26 := by
    have h1 : π.dagSize + 1 ≤ T := by dsimp only [T]; omega
    have h2 : (π.dagSize + 1) ^ 10 ≤ T ^ 26 :=
      Nat.le_trans (Nat.pow_le_pow_left h1 10) (Nat.pow_le_pow_right (by omega) (by decide))
    exact Nat.le_trans hSz (Nat.mul_le_mul_left _ h2)
  have hRest : cnf.length + n ≤ 2 * T ^ 26 :=
    Nat.le_trans (Nat.le_trans (Nat.add_le_add (length_le_cnfSize cnf) (Nat.le_refl n))
      (by dsimp only [T]; omega)) (Nat.le_trans hT_le_T26 (by omega))
  simp only [Nat.add_mul]
  omega

/-- **Cook–Nguyen Chapter X §3 Conditional Collapse (`VTC⁰ ⊢ RFN(NC¹-Frege) ⇒ TC⁰-Frege ≡_p Frege`):**
If `VTC⁰` proves the coded reflection principle `nc1ValidCode, pktSatCNF ⇒` (`VTC0Proof nc1LenCtx
[nc1ValidCode, pktSatCNF] []`), then a fixed constant-depth `tc0PKFregeSystem d` `p`-simulates
EVERY `logDepthFregeCNFSystem C₁ C₂`, unrestricted `dagFregeCNFSystem`, and `treeFregeCNFSystem`,
and reciprocally `pkFregeSystem` `p`-simulates `tc0PKFregeSystem d`. -/
theorem vtc0_proves_nc1_rfn_implies_tc0_frege_simulates_frege
    (hRfn : Nonempty (VTC0Proof nc1LenCtx [nc1ValidCode, pktSatCNF] [])) :
    ∃ d : Nat,
      (∀ C₁ C₂ : Nat, PSimulates (tc0PKFregeSystem d) (logDepthFregeCNFSystem C₁ C₂)) ∧
      PSimulates (tc0PKFregeSystem d) dagFregeCNFSystem ∧
      PSimulates (tc0PKFregeSystem d) treeFregeCNFSystem ∧
      PSimulates pkFregeSystem (tc0PKFregeSystem d) := by
  obtain ⟨πR⟩ := hRfn
  have hPair : VTC0Proof nc1LenCtx [.and nc1ValidCode pktSatCNF] [] := vtc0PairAndL πR
  obtain ⟨d₀, eK, eSz, hTrans⟩ := vtc0_proof_translates_to_poly_pkt_env (Δ := []) hPair
  let d_pkt := max (max 6 (nc1ValidCode.qdepth + 1)) d₀
  let e_all := 2 * max (max (pktSizeExp nc1ValidCode) (pktSizeExp pktSatCNF)) (max 1 eSz)
  refine ⟨d_pkt, ?_, ?_, ?_, frege_p_simulates_tc0_frege d_pkt⟩
  · intro C₁ C₂
    let c₀ := 64 + 2 * 4 ^ C₂ + 2
    let k₀ := 2 * C₁ + 1
    let cB := (2 * c₀ + 1) ^ 3
    let kB := 3 * k₀
    refine ⟨250000 * (cB + 2) ^ e_all, (kB + 1) * e_all, fun {n} {cnf} π => ?_⟩
    let C := nc1VTC0CodedSystem C₁ C₂
    have hPB := C.poly_bound
    have had := nc1Code_adequate_logDepth π (fun _ => false)
    let T := (logDepthFregeCNFSystem C₁ C₂).size π + cnfSize cnf + n + 2
    have hT2 : 2 ≤ T := by dsimp only [T]; omega
    have hSz1 : π.1.dagSize + 2 ≤ T := by dsimp only [T, logDepthFregeCNFSystem]; omega
    have hPow1 : (π.1.dagSize + 2) ^ (2 * C₁) ≤ T ^ k₀ :=
      Nat.le_trans (Nat.pow_le_pow_left hSz1 (2 * C₁))
        (Nat.pow_le_pow_right (by omega) (by dsimp only [k₀]; omega))
    have h1_le_Tk : 1 ≤ T ^ k₀ := Nat.pow_pos (by omega)
    have hT_le_Tk : T ≤ T ^ k₀ := Nat.le_self_pow (by dsimp only [k₀]; omega) T
    have hRho : ∀ x, nc1EncodeRho π.1 x ≤ c₀ * T ^ k₀ := fun x => by
      have hax := had.1 x
      have hC := length_le_cnfSize cnf
      have h2C : 2 * 4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁) ≤ (2 * 4 ^ C₂) * T ^ k₀ :=
        Nat.mul_le_mul_left _ hPow1
      have hRest : π.1.dagSize + cnf.length + n ≤ T ^ k₀ :=
        Nat.le_trans (by dsimp only [T, logDepthFregeCNFSystem]; omega) hT_le_Tk
      have hSum : 64 + 2 * 4 ^ C₂ * (π.1.dagSize + 2) ^ (2 * C₁) +
          π.1.dagSize + cnf.length + n ≤ c₀ * T ^ k₀ := by
        dsimp only [c₀]; simp only [Nat.add_mul]; omega
      exact Nat.le_trans hax hSum
    have hc0 : 1 ≤ c₀ := by dsimp only [c₀]; omega
    have ⟨hR', hS'⟩ := nc1LenCtx_bounds (by omega : 1 ≤ T) hc0 (nc1EncodeRho π.1)
      (nc1EncodeSigma π.1 (fun _ => false)) had.2.1 hRho
      (fun X hX => nc1EncodeSigma_nil π.1 (fun _ => false) X hX)
    have hB2 : 2 ≤ cB * T ^ kB := by
      have h1' : 2 ≤ cB := by
        dsimp only [cB]; have : 3 ≤ 2 * c₀ + 1 := by omega
        exact Nat.le_trans (by omega) (Nat.le_self_pow (by decide) (2 * c₀ + 1))
      exact Nat.le_trans h1' (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    obtain ⟨R, hRsz⟩ := pkt_refutation_of_vtc0_rfn_at nc1ValidCode_hasStrVar_alpha d₀ eK eSz hTrans
      (nc1EncodeRho π.1) (nc1EncodeSigma π.1 (fun _ => false)) (cB * T ^ kB)
      hB2 hR' hS' had.2.1 (by simp [nc1EncodeRho, vN]) (by simp [nc1EncodeRho, vC])
      (by simp [nc1EncodeSigma, sAlpha])
      (fun {i v} hi hv => nc1_cPos_spec π.1 (fun _ => false) hi hv)
      (fun {i v} hi hv => nc1_cNeg_spec π.1 (fun _ => false) hi hv)
      had.2.2.1
    refine ⟨R, ?_⟩
    have hlift := poly_lift_base (cB := cB) (kB := kB) (e_all := e_all) (T := T) rfl hT2
    have hBmono : cB * T ^ kB + cnfSize cnf + 2 ≤ cB * T ^ kB + T + 2 := by
      have : cnfSize cnf ≤ T := by dsimp only [T]; omega
      omega
    calc (tc0PKFregeSystem d_pkt).size R
        ≤ 250000 * (cB * T ^ kB + cnfSize cnf + 2) ^ e_all := hRsz
      _ ≤ 250000 * (cB * T ^ kB + T + 2) ^ e_all :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBmono e_all)
      _ ≤ 250000 * ((cB + 2) ^ e_all * T ^ ((kB + 1) * e_all)) := Nat.mul_le_mul_left _ hlift
      _ = 250000 * (cB + 2) ^ e_all * T ^ ((kB + 1) * e_all) := (Nat.mul_assoc _ _ _).symm
  · let c₀ := 2 * 10 ^ 11 + 2 * 4 ^ 185 + 66
    let cB := (2 * c₀ + 1) ^ 3
    let kB := 3 * 26
    refine ⟨250000 * (cB + 2) ^ e_all, (kB + 1) * e_all, fun {n} {cnf} π => ?_⟩
    obtain ⟨_, _, ⟨π₀, hπ₀sz, hπ₀d⟩, _⟩ := logDepthFrege_p_simulates_frege π
    let T := dagFregeCNFSystem.size π + cnfSize cnf + n + 2
    have hT2 : 2 ≤ T := by dsimp only [T]; omega
    have had := nc1Code_adequate π₀ (fun _ => false)
    have hRho0 := dagFrege_4pow_depth_poly π hπ₀sz hπ₀d
    have hRho : ∀ x, nc1EncodeRho π₀ x ≤ c₀ * T ^ 26 := fun x =>
      Nat.le_trans (had.1 x) (by simpa only [c₀, T, dagFregeCNFSystem] using hRho0)
    have hc0 : 1 ≤ c₀ := by dsimp only [c₀]; omega
    have ⟨hR', hS'⟩ := nc1LenCtx_bounds (by omega : 1 ≤ T) hc0 (nc1EncodeRho π₀)
      (nc1EncodeSigma π₀ (fun _ => false)) had.2.1 hRho
      (fun X hX => nc1EncodeSigma_nil π₀ (fun _ => false) X hX)
    have hB2 : 2 ≤ cB * T ^ kB := by
      have h1' : 2 ≤ cB := by
        dsimp only [cB]; have : 3 ≤ 2 * c₀ + 1 := by omega
        exact Nat.le_trans (by omega) (Nat.le_self_pow (by decide) (2 * c₀ + 1))
      exact Nat.le_trans h1' (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    obtain ⟨R, hRsz⟩ := pkt_refutation_of_vtc0_rfn_at nc1ValidCode_hasStrVar_alpha d₀ eK eSz hTrans
      (nc1EncodeRho π₀) (nc1EncodeSigma π₀ (fun _ => false)) (cB * T ^ kB)
      hB2 hR' hS' had.2.1 (by simp [nc1EncodeRho, vN]) (by simp [nc1EncodeRho, vC])
      (by simp [nc1EncodeSigma, sAlpha])
      (fun {i v} hi hv => nc1_cPos_spec π₀ (fun _ => false) hi hv)
      (fun {i v} hi hv => nc1_cNeg_spec π₀ (fun _ => false) hi hv)
      had.2.2.1
    refine ⟨R, ?_⟩
    have hlift := poly_lift_base (cB := cB) (kB := kB) (e_all := e_all) (T := T) rfl hT2
    have hBmono : cB * T ^ kB + cnfSize cnf + 2 ≤ cB * T ^ kB + T + 2 := by
      have : cnfSize cnf ≤ T := by dsimp only [T]; omega
      omega
    calc (tc0PKFregeSystem d_pkt).size R
        ≤ 250000 * (cB * T ^ kB + cnfSize cnf + 2) ^ e_all := hRsz
      _ ≤ 250000 * (cB * T ^ kB + T + 2) ^ e_all :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBmono e_all)
      _ ≤ 250000 * ((cB + 2) ^ e_all * T ^ ((kB + 1) * e_all)) := Nat.mul_le_mul_left _ hlift
      _ = 250000 * (cB + 2) ^ e_all * T ^ ((kB + 1) * e_all) := (Nat.mul_assoc _ _ _).symm
  · let c₀ := 2 * 10 ^ 11 + 2 * 4 ^ 185 + 66
    let cB := (2 * c₀ + 1) ^ 3
    let kB := 3 * 26
    refine ⟨250000 * (cB + 2) ^ e_all, (kB + 1) * e_all, fun {n} {cnf} τ => ?_⟩
    let π := treeToDAGFrege τ
    obtain ⟨_, _, ⟨π₀, hπ₀sz, hπ₀d⟩, _⟩ := logDepthFrege_p_simulates_frege π
    let T := treeFregeCNFSystem.size τ + cnfSize cnf + n + 2
    have hT2 : 2 ≤ T := by dsimp only [T]; omega
    have hπτ : π.dagSize = τ.treeSize := treeToDAGFrege_size τ
    have had := nc1Code_adequate π₀ (fun _ => false)
    have hRho0 := dagFrege_4pow_depth_poly π hπ₀sz hπ₀d
    have hRho : ∀ x, nc1EncodeRho π₀ x ≤ c₀ * T ^ 26 := fun x => by
      have h1 := Nat.le_trans (had.1 x) hRho0
      dsimp only [T, treeFregeCNFSystem, c₀]
      rwa [← hπτ]
    have hc0 : 1 ≤ c₀ := by dsimp only [c₀]; omega
    have ⟨hR', hS'⟩ := nc1LenCtx_bounds (by omega : 1 ≤ T) hc0 (nc1EncodeRho π₀)
      (nc1EncodeSigma π₀ (fun _ => false)) had.2.1 hRho
      (fun X hX => nc1EncodeSigma_nil π₀ (fun _ => false) X hX)
    have hB2 : 2 ≤ cB * T ^ kB := by
      have h1' : 2 ≤ cB := by
        dsimp only [cB]; have : 3 ≤ 2 * c₀ + 1 := by omega
        exact Nat.le_trans (by omega) (Nat.le_self_pow (by decide) (2 * c₀ + 1))
      exact Nat.le_trans h1' (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega)))
    obtain ⟨R, hRsz⟩ := pkt_refutation_of_vtc0_rfn_at nc1ValidCode_hasStrVar_alpha d₀ eK eSz hTrans
      (nc1EncodeRho π₀) (nc1EncodeSigma π₀ (fun _ => false)) (cB * T ^ kB)
      hB2 hR' hS' had.2.1 (by simp [nc1EncodeRho, vN]) (by simp [nc1EncodeRho, vC])
      (by simp [nc1EncodeSigma, sAlpha])
      (fun {i v} hi hv => nc1_cPos_spec π₀ (fun _ => false) hi hv)
      (fun {i v} hi hv => nc1_cNeg_spec π₀ (fun _ => false) hi hv)
      had.2.2.1
    refine ⟨R, ?_⟩
    have hlift := poly_lift_base (cB := cB) (kB := kB) (e_all := e_all) (T := T) rfl hT2
    have hBmono : cB * T ^ kB + cnfSize cnf + 2 ≤ cB * T ^ kB + T + 2 := by
      have : cnfSize cnf ≤ T := by dsimp only [T]; omega
      omega
    calc (tc0PKFregeSystem d_pkt).size R
        ≤ 250000 * (cB * T ^ kB + cnfSize cnf + 2) ^ e_all := hRsz
      _ ≤ 250000 * (cB * T ^ kB + T + 2) ^ e_all :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBmono e_all)
      _ ≤ 250000 * ((cB + 2) ^ e_all * T ^ ((kB + 1) * e_all)) := Nat.mul_le_mul_left _ hlift
      _ = 250000 * (cB + 2) ^ e_all * T ^ ((kB + 1) * e_all) := (Nat.mul_assoc _ _ _).symm

/-- **Cook–Nguyen Chapter X §3 Equivalence Collapse (`VTC⁰ = VNC¹ ⇒ TC⁰-Frege ≡_p Frege` &
`NC¹ = TC⁰`):**
If `VTC⁰` proves every `VNC¹`-provable sequent (over `Σ^B_0` and `Σ^B_1`), then:
1. `VTC⁰ ⊢ RFN(Frege)` and hence `tc0PKFregeSystem d` `p`-simulates `NC¹`-Frege
   (`logDepthFregeCNFSystem C₁ C₂`), `dagFregeCNFSystem`, and `treeFregeCNFSystem`, while
   `pkFregeSystem` `p`-simulates `tc0PKFregeSystem d`;
2. Every `VNC¹`-provable `Σ^B_0` tautology compiles into constant-depth polynomial-size `PKT`;
3. Every uniform `NC¹` language collapses into uniform `TC⁰`. -/
theorem vtc0_eq_vnc1_implies_tc0_frege_equiv_frege_reflection
    (hEq : ∀ (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form),
      Nonempty (VNC1Proof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) :
    Nonempty (VTC0Proof nc1LenCtx [nc1ValidCode, pktSatCNF] []) ∧
    (∃ d : Nat,
      (∀ C₁ C₂ : Nat, PSimulates (tc0PKFregeSystem d) (logDepthFregeCNFSystem C₁ C₂)) ∧
      PSimulates (tc0PKFregeSystem d) dagFregeCNFSystem ∧
      PSimulates (tc0PKFregeSystem d) treeFregeCNFSystem ∧
      PSimulates pkFregeSystem (tc0PKFregeSystem d)) ∧
    (∀ {Γ Δ : List SigmaB0Form}, Nonempty (VNC1Proof [] Γ (Δ.map .s0)) →
      ∃ d k : Nat, ∀ n : Nat, ∃ D_pkt : PKTDerivation ([] : CNF n) d
        ⟨Γ.map (pktTranslate (fun _ => 0) (stdPKTEnv n)),
         Δ.map (pktTranslate (fun _ => 0) (stdPKTEnv n))⟩,
        D_pkt.symbolSize ≤ (n + 2) ^ k) ∧
    (∀ L : Word → Bool, InUniformNC1 L → InUniformTC0 L ∧ InTC0 L) := by
  have hRfn : Nonempty (VTC0Proof nc1LenCtx [nc1ValidCode, pktSatCNF] []) :=
    hEq nc1LenCtx [nc1ValidCode, pktSatCNF] [] ⟨vnc1_proves_frege_reflection⟩
  refine ⟨hRfn, vtc0_proves_nc1_rfn_implies_tc0_frege_simulates_frege hRfn, ?_, ?_⟩
  · intro Γ Δ hπ
    obtain ⟨πtc⟩ := hEq [] Γ (Δ.map .s0) hπ
    exact vtc0_proof_translates_to_poly_pkt πtc
  · exact vtc0_eq_vnc1_implies_nc1_eq_tc0 (fun lenTerm φ h => hEq [] [] [.bExStr 1 lenTerm φ] h)

/-- **Cook–Nguyen Axiomatic Collapse (`VTC⁰ ⊢ BFV ⇒ VTC⁰ = VNC¹`, `NC¹ = TC⁰`, `VTC⁰ ⊢ RFN(Frege)`,
& `TC⁰-Frege ≡_p Frege`):**
If `VTC⁰` proves the balanced Boolean formula value axiom `BFV`, then `VTC⁰` absorbs `VNC¹`, proves
Frege reflection `RFN(Frege)`, causes constant-depth `TC⁰`-Frege to `p`-simulate `NC¹`-Frege and
unrestricted Frege, and collapses `NC¹ = TC⁰`. -/
theorem vtc0_proves_bfv_implies_nc1_eq_tc0_and_pkt_rfn
    (hBFV : ∀ (spec : BFVSpec) (Y : Nat), spec.hasStrVar Y = false →
      Nonempty (VTC0Proof [] [] [.bExStr Y spec.lenTerm (bfvForm spec Y)])) :
    (∀ (L : List (Nat × NumTerm)) (Γ : List SigmaB0Form) (Δ : List SigmaB1Form),
      Nonempty (VNC1Proof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
    Nonempty (VTC0Proof nc1LenCtx [nc1ValidCode, pktSatCNF] []) ∧
    (∃ d : Nat,
      (∀ C₁ C₂ : Nat, PSimulates (tc0PKFregeSystem d) (logDepthFregeCNFSystem C₁ C₂)) ∧
      PSimulates (tc0PKFregeSystem d) dagFregeCNFSystem ∧
      PSimulates (tc0PKFregeSystem d) treeFregeCNFSystem ∧
      PSimulates pkFregeSystem (tc0PKFregeSystem d)) ∧
    (∀ L : Word → Bool, InUniformNC1 L → InUniformTC0 L ∧ InTC0 L) := by
  have hSub : ∀ L Γ Δ, Nonempty (VNC1Proof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ) :=
    fun _ _ _ ⟨π⟩ => vnc1_to_vtc0_of_bfv hBFV π
  have hCol := vtc0_eq_vnc1_implies_tc0_frege_equiv_frege_reflection hSub
  exact ⟨hSub, hCol.1, hCol.2.1, vtc0_proves_bfv_implies_nc1_eq_tc0 hBFV⟩

/-! ## Section 4: Grand Synthesis — Cook–Nguyen Chapters IX–X Bidirectional Correspondence Atlas -/

/-- **Cook–Nguyen (`2010`, Chapters IX–X) Bidirectional Propositional Translation & Reflection
Grand Atlas (`cook_nguyen_vtc0_vnc1_propositional_correspondence_atlas`):**
Unifies the complete verified architecture across second-order bounded arithmetic and
propositional proof complexity:
1. **Forward `VTC⁰ → PKT` (`TC⁰`-Frege) Translation & Lower-Bound Transfer:** every `VTC⁰` proof
   compiles constructively into constant-depth polynomial-size `PKT` derivations
   (`vtc0_proof_translates_to_poly_pkt`), transferring superpolynomial `TC⁰`-Frege lower bounds to
   `VTC⁰` unprovability (`tc0_frege_superpoly_lb_implies_vtc0_unprovable`,
   `tc0_frege_cnf_superpoly_lb_implies_vtc0_unprovable`);
2. **Converse `VTC⁰ ⊢ RFN_d(PKT)`, Soundness, `PKT` Self-Reflection, & `p`-Simulation:**
   `VTC⁰` proves constant-depth `PKT` reflection (`vtc0_proves_pkt_reflection`), yielding
   soundness (`pkt_refutation_sound_via_vtc0_rfn`), `PKT` self-reflection
   (`tc0_frege_self_reflection`), and the general reflection-to-simulation theorem
   (`vtc0_rfn_implies_pkt_p_simulates`);
3. **Forward `VNC¹ → NC¹-Frege ≡_p Frege` Translation & Lower-Bound Transfer:** every `VNC¹`
   proof compiles constructively into `O(log n)`-depth polynomial-size `NC¹`-Frege and unrestricted
   Frege derivations (`vnc1_proof_translates_to_poly_nc1_frege`,
   `vnc1_proof_translates_to_poly_frege`), transferring superpolynomial Frege lower bounds to
   `VNC¹` unprovability (`frege_superpoly_lb_implies_vnc1_unprovable`,
   `frege_cnf_superpoly_lb_implies_vnc1_unprovable`);
4. **Converse `VNC¹ ⊢ RFN(NC¹-Frege / Frege)`, Soundness, & `NC¹`-Frege Self-Reflection:**
   `VNC¹` proves `NC¹`-Frege and unrestricted Frege reflection (`vnc1_proves_nc1_frege_reflection`,
   `vnc1_proves_frege_reflection`), yielding CNF soundness (`nc1_frege_refutation_sound_via_vnc1_rfn`,
   `frege_refutation_sound_via_vnc1_rfn`) and `NC¹`-Frege self-reflection
   (`nc1_frege_self_reflection`);
5. **Unconditional Hierarchy & Separations (`AC⁰-Frege ⊊_p TC⁰-Frege ≤_p Frege` &
   `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹`):** from `tc0_frege_hierarchy_chain`,
   `frege_tree_dag_logdepth_grand_synthesis`, and `cook_nguyen_bounded_reverse_math_synthesis`;
6. **Conditional Collapse Bridges (`VTC⁰ ⊢ RFN(Frege)`, `VTC⁰ = VNC¹`, `VTC⁰ ⊢ BFV`):**
   `vtc0_proves_nc1_rfn_implies_tc0_frege_simulates_frege`,
   `vtc0_eq_vnc1_implies_tc0_frege_equiv_frege_reflection`, and
   `vtc0_proves_bfv_implies_nc1_eq_tc0_and_pkt_rfn`. -/
theorem cook_nguyen_vtc0_vnc1_propositional_correspondence_atlas :
    -- (1) Forward `VTC⁰ → PKT` translation & lower-bound transfer
    ((∀ {Γ Δ : List SigmaB0Form}, VTC0Proof [] Γ (Δ.map .s0) →
        ∃ d k : Nat, ∀ n : Nat, ∃ D_pkt : PKTDerivation ([] : CNF n) d
          ⟨Γ.map (pktTranslate (fun _ => 0) (stdPKTEnv n)),
           Δ.map (pktTranslate (fun _ => 0) (stdPKTEnv n))⟩,
          D_pkt.symbolSize ≤ (n + 2) ^ k) ∧
      (∀ (φ : SigmaB0Form),
        (∀ d k : Nat, ∃ n : Nat,
          ∀ D_pkt : PKTDerivation ([] : CNF n) d ⟨[], [pktTranslate (fun _ => 0) (stdPKTEnv n) φ]⟩,
            (n + 2) ^ k < D_pkt.symbolSize) →
        IsEmpty (VTC0Proof [] [] [.s0 φ])) ∧
      (∀ (cnf : (n : Nat) → CNF n) (Φ : SigmaB0Form) (d₀ k₀ : Nat),
        (∀ n : Nat,
          ∃ D₀ : PKTDerivation (cnf n) d₀ ⟨[], [pktTranslate (fun _ => 0) (stdPKTEnv n) Φ]⟩,
            D₀.symbolSize ≤ (n + 2) ^ k₀) →
        (∀ d k : Nat, ∃ n : Nat,
          ∀ R : (tc0PKFregeSystem d).Proof (cnf n), (n + 2) ^ k < (tc0PKFregeSystem d).size R) →
        IsEmpty (VTC0Proof [] [Φ] []))) ∧
    -- (2) Converse `VTC⁰ ⊢ RFN_d(PKT)`, soundness, & `PKT` self-reflection
    ((∀ d : Nat, Nonempty (VTC0Proof (pktLenCtx d) [pktValidCode d, pktSatCNF] []) ∧
        Nonempty (VTC0Proof (pktLenCtx d) [pktValidCode d] [.s0 (.neg pktSatCNF)])) ∧
      (∀ {n d : Nat} {cnf : CNF n}, PKTRefutation cnf d → cnf.Unsatisfiable) ∧
      (∀ d : Nat,
        (∃ d₀ eK eSz : Nat, ∀ (N B D S : Nat), 2 ≤ B → 1 ≤ S →
          ∀ (ρ : Nat → Nat) (E : Nat → List (PKTFormula N)),
            (∀ x, ρ x ≤ B) → PKTEnvBounded B D S E → PKTEnvMatchesLen ρ E (pktLenCtx d) →
            ∃ D_pkt : PKTDerivation ([] : CNF N) (D + d₀)
              ⟨[pktTranslate ρ E (pktValidCode d), pktTranslate ρ E pktSatCNF], []⟩,
              D_pkt.stepCount ≤ B ^ eK + 1 ∧ D_pkt.symbolSize ≤ B ^ eSz * S) ∧
        (∃ d' : Nat, PSimulates (tc0PKFregeSystem d') (tc0PKFregeSystem d)))) ∧
    -- (3) Forward `VNC¹ → NC¹-Frege ≡_p Frege` translation & lower-bound transfer
    ((∀ {Γ Δ : List SigmaB0Form}, VNC1Proof [] Γ (Δ.map .s0) →
        ∃ c₁ c₂ k cT₁ cT₂ kT : Nat, ∀ n : Nat,
          (∃ D_nc1 : DAGFregeProof (bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
              (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))),
            D_nc1.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ ∧ D_nc1.dagSize ≤ (n + 2) ^ k) ∧
          (∃ T_tree : TreeFregeProof (bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
              (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))),
            T_tree.treeMaxDepth ≤ cT₁ * (Nat.log2 (n + 2) + 1) + cT₂ ∧ T_tree.treeSize ≤ (n + 2) ^ kT)) ∧
      (∀ {Γ Δ : List SigmaB0Form}, VNC1Proof [] Γ (Δ.map .s0) →
        ∃ k kT : Nat, ∀ n : Nat,
          (∃ D_frege : DAGFregeProof (bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
              (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))),
            D_frege.dagSize ≤ (n + 2) ^ k) ∧
          (∃ T_frege : TreeFregeProof (bSeqForm (Γ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))
              (Δ.map (bformTranslate (fun _ => 0) (stdBFormEnv n)))),
            T_frege.treeSize ≤ (n + 2) ^ kT)) ∧
      (∀ (φ : SigmaB0Form),
        (∀ c₁ c₂ k : Nat, ∃ n : Nat,
          ∀ D_dag : DAGFregeProof (bformTranslate (fun _ => 0) (stdBFormEnv n) φ),
            D_dag.dagMaxDepth ≤ c₁ * (Nat.log2 (n + 2) + 1) + c₂ →
            (n + 2) ^ k < D_dag.dagSize) →
        IsEmpty (VNC1Proof [] [] [.s0 φ])) ∧
      (∀ (cnf : (n : Nat) → CNF n) (Φ : SigmaB0Form) (k₀ : Nat),
        (∀ n : Nat,
          ∃ D₀ : DAGFregeProof (.imp (cnfToBalBForm (cnf n)) (bformTranslate (fun _ => 0) (stdBFormEnv n) Φ)),
            D₀.dagSize ≤ (n + 2) ^ k₀) →
        (∀ k : Nat, ∃ n : Nat,
          ∀ R : dagFregeCNFSystem.Proof (cnf n), (n + 2) ^ k < dagFregeCNFSystem.size R) →
        IsEmpty (VNC1Proof [] [Φ] []))) ∧
    -- (4) Converse `VNC¹ ⊢ RFN(NC¹-Frege / Frege)`, soundness, & `NC¹`-Frege self-reflection
    (Nonempty (VNC1Proof nc1LenCtx [nc1ValidCode, pktSatCNF] []) ∧
      Nonempty (VNC1Proof nc1LenCtx [nc1ValidCode] [.s0 (.neg pktSatCNF)]) ∧
      (∀ {C₁ C₂ n : Nat} {cnf : CNF n}, (logDepthFregeCNFSystem C₁ C₂).Proof cnf → cnf.Unsatisfiable) ∧
      (∀ {n : Nat} {cnf : CNF n},
        (dagFregeCNFSystem.Proof cnf → cnf.Unsatisfiable) ∧
        (treeFregeCNFSystem.Proof cnf → cnf.Unsatisfiable)) ∧
      ((∃ cD dC eSz : Nat, ∀ (B D S : Nat), 2 ≤ B → 1 ≤ S →
          ∀ (ρ : Nat → Nat) (E : Nat → List BForm),
            (∀ y, ρ y ≤ B) → BFormEnvBounded B D S E → bformEnvMatchesLen nc1LenCtx ρ E →
            ∃ D_dag : DAGFregeProof (bSeqForm ([nc1ValidCode, pktSatCNF].map (bformTranslate ρ E)) []),
              D_dag.dagMaxDepth ≤ D + cD * (Nat.log2 B + 1) + dC ∧ D_dag.dagSize ≤ B ^ eSz * S) ∧
        (∀ C₁ C₂ : Nat, PSimulates dagFregeCNFSystem (logDepthFregeCNFSystem C₁ C₂)))) ∧
    -- (5) Unconditional separations & bounded reverse-math synthesis
    ((∀ d : Nat, 1 ≤ d →
        PSimulates (tc0PKFregeSystem d) (ac0PKFregeSystem d) ∧
        ∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (tc0PKFregeSystem d)) ∧
      (∀ d : Nat, PSimulates pkFregeSystem (tc0PKFregeSystem d)) ∧
      (Nonempty (VTC0Proof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]) ∧
        IsEmpty (V0CalcProof [] [] [.bExStr 1 (.len 0) isParityPrefixForm]))) ∧
    -- (6) Conditional collapse bridges
    ((Nonempty (VTC0Proof nc1LenCtx [nc1ValidCode, pktSatCNF] []) →
        ∃ d : Nat,
          (∀ C₁ C₂ : Nat, PSimulates (tc0PKFregeSystem d) (logDepthFregeCNFSystem C₁ C₂)) ∧
          PSimulates (tc0PKFregeSystem d) dagFregeCNFSystem ∧
          PSimulates (tc0PKFregeSystem d) treeFregeCNFSystem ∧
          PSimulates pkFregeSystem (tc0PKFregeSystem d)) ∧
      ((∀ spec Y, spec.hasStrVar Y = false →
          Nonempty (VTC0Proof [] [] [.bExStr Y spec.lenTerm (bfvForm spec Y)])) →
        Nonempty (VTC0Proof nc1LenCtx [nc1ValidCode, pktSatCNF] []) ∧
        (∃ d : Nat,
          (∀ C₁ C₂ : Nat, PSimulates (tc0PKFregeSystem d) (logDepthFregeCNFSystem C₁ C₂)) ∧
          PSimulates (tc0PKFregeSystem d) dagFregeCNFSystem ∧
          PSimulates (tc0PKFregeSystem d) treeFregeCNFSystem ∧
          PSimulates pkFregeSystem (tc0PKFregeSystem d)) ∧
        ∀ L : Word → Bool, InUniformNC1 L → InUniformTC0 L ∧ InTC0 L)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun π => vtc0_proof_translates_to_poly_pkt π,
      fun φ h => tc0_frege_superpoly_lb_implies_vtc0_unprovable φ h,
      fun cnf Φ d₀ k₀ hb hlb => tc0_frege_cnf_superpoly_lb_implies_vtc0_unprovable cnf Φ d₀ k₀ hb hlb⟩
  · refine ⟨fun d => ⟨⟨vtc0_proves_pkt_reflection d⟩, ⟨vtc0_proves_pkt_reflection_imp d⟩⟩,
      fun π => pkt_refutation_sound_via_vtc0_rfn π,
      fun d => tc0_frege_self_reflection d⟩
  · exact ⟨fun π => vnc1_proof_translates_to_poly_nc1_frege π,
      fun π => vnc1_proof_translates_to_poly_frege π,
      fun φ h => frege_superpoly_lb_implies_vnc1_unprovable φ h,
      fun cnf Φ k₀ hb hlb => frege_cnf_superpoly_lb_implies_vnc1_unprovable cnf Φ k₀ hb hlb⟩
  · exact ⟨⟨vnc1_proves_nc1_frege_reflection⟩, ⟨vnc1_proves_nc1_frege_reflection_imp⟩,
      fun π => nc1_frege_refutation_sound_via_vnc1_rfn π,
      frege_refutation_sound_via_vnc1_rfn,
      nc1_frege_self_reflection.1, nc1_frege_self_reflection.2.1⟩
  · exact ⟨tc0_frege_hierarchy_chain.2.1, tc0_frege_hierarchy_chain.2.2.2.2.2.2.1,
      cook_nguyen_bounded_reverse_math_synthesis.1.2.2.2.2.1,
      cook_nguyen_bounded_reverse_math_synthesis.1.2.2.2.2.2.1⟩
  · refine ⟨vtc0_proves_nc1_rfn_implies_tc0_frege_simulates_frege, fun hBFV => ?_⟩
    have h := vtc0_proves_bfv_implies_nc1_eq_tc0_and_pkt_rfn hBFV
    exact ⟨h.2.1, h.2.2.1, h.2.2.2⟩

end PNP.VTC0AndVNC1FregeReflection



