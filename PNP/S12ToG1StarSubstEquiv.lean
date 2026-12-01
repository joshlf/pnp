import PNP.S12ToG1StarSubstCongr

/-!
# Unified `Σ^b_1` Substitution Congruence in `G_1^*` (`S12ToG1StarSubstEquiv`)

This module is Part 15 of the `S¹₂ → G_1^* ≡_p EF` and `T¹₂ → G_1 ≤_p G_2^*` compiler suite.
Building on the `SubstOracle` algebra, atomic substitution equivalences, bounded-existential
pack/unpack combinators, and polynomial envelopes in `PNP.S12ToG1StarSubstCongr`, it proves the
general structural substitution congruence theorem `g1StarB_translate_subst_equiv` across all
`Σ^b_1` formulas (`IsSigma1b φ = true`), including mixed-width `.exB` and sharply bounded
`.exSharp`/`.allSharp` quantifiers.

## Contents

- **Section 1 (Quantifier Envelope Bounds & Case Helpers):**
  - `liftSharpOracle`, `contraStep_fwd_le`, `contraStep_bwd_le`, `exBWrap_fwd_le`, `exBWrap_bwd_le`.
  - Forward and backward `G_1^*` quantifier congruence helpers for `.exSharp`, `.allSharp`, and `.exB`.
- **Section 2 (Unified `Σ^b_1` Substitution Congruence):**
  - `g1StarB_translate_subst_equiv`: bidirectional `G_1^*` equivalence
    `⟦φ[σ]⟧_{(m₂, env₂)} ↔ ⟦φ⟧_{(m₁, env₁)}` for every `IsSigma1b φ = true` within uniform
    polynomial budget `(substEquivPoly σ pσ φ).eval M`.
-/

namespace PNP.S12ToG1Star

open PNP.QuantifiedFregeG
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ## Section 1: Quantifier Envelope Bounds & Case Helpers -/

/-- `termSizePoly u` is bounded by `atomCircuitPoly u u`. -/
private theorem eval_termSizePoly_le_atomCircuitPoly {ctx : Nat} (u : PV1Term false ctx) (M : Nat) :
    (termSizePoly u).eval M ≤ (atomCircuitPoly u u).eval M := by
  dsimp only [atomCircuitPoly]
  have h1 := PolyBound.le_eval_add (termSizePoly u) (termSizePoly u) M
  have h2 := PolyBound.le_eval_add ((termSizePoly u).add (termSizePoly u))
    (((PolyBound.const 6).mul ((termBitPoly u).max (termBitPoly u))).add (PolyBound.const 2)) M
  omega

/-- `bitLenTerm` commutes with term substitution `PV1Term.subst σ`. -/
private theorem bitLenTerm_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (t : PV1Term false ctx₁) : (bitLenTerm t).subst σ = bitLenTerm (t.subst σ) := by
  simp only [bitLenTerm, PV1Term.subst]

/-- `bitAt (bvConst W y) k` equals `if y.testBit k then .top else .bot` whenever `y < 2 ^ W`. -/
private theorem bitAt_bvConst_eq {W y : Nat} (hy : y < 2 ^ W) (k : Nat) :
    bitAt (bvConst W y) k = if y.testBit k then .top else .bot := by
  dsimp only [bitAt, bvConst]
  by_cases hk : k < W
  · simp only [hk, ↓reduceDIte]
  · simp only [hk, ↓reduceDIte]
    have hlt : y < 2 ^ k :=
      Nat.lt_of_lt_of_le hy (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_of_not_lt hk))
    rw [Nat.testBit_lt_two_pow hlt]; rfl

/-- Direct `G_0^*` derivation of `bvBitEq (bvConst Wy₂ y) (bvConst Wy₁ y) k` with `polyCost 10 Γ Δ`. -/
private def g0StarB_bvBitEq_bvConst_same {Wy₁ Wy₂ y : Nat}
    (h1 : y < 2 ^ Wy₁) (h2 : y < 2 ^ Wy₂) (k : Nat) {Γ Δ : List QForm} :
    GStarBounded 0 Γ (bvBitEq (bvConst Wy₂ y) (bvConst Wy₁ y) k :: Δ) (polyCost 10 Γ Δ) := by
  have hEq : bitAt (bvConst Wy₂ y) k = bitAt (bvConst Wy₁ y) k := by
    rw [bitAt_bvConst_eq h2 k, bitAt_bvConst_eq h1 k]
  let a := bitAt (bvConst Wy₁ y) k
  have haSz : qSize a = 1 := qSize_bitAt (bitVecAtom_bvConst Wy₁ y) k
  let dId : GStarProof 0 Γ (.imp a a :: Δ) :=
    .impR a a (.ax a List.mem_cons_self List.mem_cons_self)
  let dIff : GStarProof 0 Γ (qIff a a :: Δ) := .andR (.imp a a) (.imp a a) dId dId
  have hB : bvBitEq (bvConst Wy₂ y) (bvConst Wy₁ y) k = qIff a a := by
    dsimp only [bvBitEq, a]; rw [hEq]
  refine ⟨gStarCastR (congrArg (· :: Δ) hB.symm) dIff, ?_⟩
  rw [gStarSize_castR]
  have hSz : gStarSize dIff = 5 * seqSize Γ Δ + 17 := by
    simp only [dIff, dId, gStarSize, seqSize, qListSize, qIff, qSize, haSz]; omega
  rw [hSz]
  dsimp only [polyCost]
  have h1 : 1 ≤ (Γ.length + Δ.length + 10 + 20) ^ 2 := one_le_sq_add20 _
  have h2 : 10 ≤ 10 * (Γ.length + Δ.length + 10 + 20) ^ 2 := by
    have hm := Nat.mul_le_mul_left 10 h1; rwa [Nat.mul_one] at hm
  have h3 := Nat.mul_le_mul h2 (Nat.le_refl (seqSize Γ Δ + 10 + 20))
  omega

/-- Lift a `SubstOracle` by a pair of matching constant bit-vectors `(bvConst Wy₁ y, bvConst Wy₂ y)`. -/
private def liftSharpOracle {ctx₁ ctx₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    {env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)} {env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i)}
    {M M' : Nat} {Γ : List QForm} (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (Wy₁ Wy₂ y : Nat) (h1 : y < 2 ^ Wy₁) (h2 : y < 2 ^ Wy₂)
    (hMM' : M ≤ M') (hW1 : Wy₁ ≤ M') (hW2 : Wy₂ ≤ M') :
    SubstOracle (liftSubst σ) (liftSharpOraclePoly pσ)
      (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
      (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂) M' Γ :=
  o.lift (bitVecAtom_bvConst Wy₁ y) (bitVecAtom_bvConst Wy₂ y) hMM' hW1 hW2
    (fun {Γ' Δ'} B' _ dB => by
      let dAcc := g0StarBAccumCuts (bvBitEq (bvConst Wy₂ y) (bvConst Wy₁ y))
        (isQFree_bvBitEq (bitVecAtom_bvConst Wy₂ y) (bitVecAtom_bvConst Wy₁ y))
        10 7 B' (Nat.max Wy₂ Wy₁)
        (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_bvConst Wy₂ y)
          (bitVecAtom_bvConst Wy₁ y) k))
        (fun k _ => g0StarB_bvBitEq_bvConst_same h1 h2 k) dB
      refine dAcc.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ') B')
      have hMax : Nat.max Wy₂ Wy₁ ≤ M' := Nat.max_le.mpr ⟨hW2, hW1⟩
      have hC := PolyBound.le_eval_add ((PolyBound.const 50).mul PolyBound.id) (PolyBound.const 50) M'
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at hC
      dsimp only [constEqOraclePoly]; omega)

/-- Forward `bitLenTerm` substitution equality callback for `g1StarB_const_le_bitLen_contra`. -/
private def g0StarB_subst_bitLen_fwd {ctx₁ ctx₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) {c₁ c₂ cTot₁ cTot₂ : QCircuit} {b₁ b₂ : Nat}
    {Γ Δ : List QForm} (B : Nat)
    (e₁ : (compileTerm c₁ m₂ env₂ (bitLenTerm (t.subst σ))).circuit.Extends cTot₁)
    (e₂ : (compileTerm c₂ m₁ env₁ (bitLenTerm t)).circuit.Extends cTot₂)
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (dB : GStarBounded 0
      (bvEqList (circuitBitVec b₁ (compileTerm c₁ m₂ env₂ (bitLenTerm (t.subst σ))).wires)
        (circuitBitVec b₂ (compileTerm c₂ m₁ env₁ (bitLenTerm t)).wires) ++ Γ) Δ B) :
    GStarBounded 0 Γ Δ (B + polyCost ((termSubstPoly σ pσ (bitLenTerm t)).eval M) Γ Δ) := by
  generalize hU : bitLenTerm (t.subst σ) = u at e₁ dB
  rw [← bitLenTerm_subst σ t] at hU; subst hU
  exact g0StarB_subst_term_bvEq (bitLenTerm t) env₁ env₂ hA₁ hA₂ hM₁ hM₂ e₁ e₂ B hDef₁ hDef₂ o dB

/-- Backward `bitLenTerm` substitution equality callback for `g1StarB_const_le_bitLen_contra`. -/
private def g0StarB_subst_bitLen_bwd {ctx₁ ctx₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) {c₁ c₂ cTot₁ cTot₂ : QCircuit} {b₁ b₂ : Nat}
    {Γ Δ : List QForm} (B : Nat)
    (e₁ : (compileTerm c₁ m₁ env₁ (bitLenTerm t)).circuit.Extends cTot₁)
    (e₂ : (compileTerm c₂ m₂ env₂ (bitLenTerm (t.subst σ))).circuit.Extends cTot₂)
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (dB : GStarBounded 0
      (bvEqList (circuitBitVec b₁ (compileTerm c₁ m₁ env₁ (bitLenTerm t)).wires)
        (circuitBitVec b₂ (compileTerm c₂ m₂ env₂ (bitLenTerm (t.subst σ))).wires) ++ Γ) Δ B) :
    GStarBounded 0 Γ Δ (B + polyCost ((termSubstPoly σ pσ (bitLenTerm t)).eval M +
      4500 * (termWidth m₂ (bitLenTerm (t.subst σ)) + termWidth m₁ (bitLenTerm t)) + 4500) Γ Δ) :=
  (g0StarB_bvEq_oracle_symm (bitVecAtom_circuitBitVec b₂ _) (bitVecAtom_circuitBitVec b₁ _)
    (fun B' dC => g0StarB_subst_bitLen_fwd env₁ env₂ hA₁ hA₂ hM₁ hM₂ t B' e₂ e₁ hDef₂ hDef₁ o dC)
    dB).mono (Nat.add_le_add_left (polyCost_mono (by
      have hM : Nat.max (termWidth m₂ (bitLenTerm (t.subst σ))) (termWidth m₁ (bitLenTerm t)) ≤
          termWidth m₂ (bitLenTerm (t.subst σ)) + termWidth m₁ (bitLenTerm t) :=
        Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
      omega) Γ Δ) B)

/-- Pure `Nat` combiner for `contraStep_fwd_le` and `contraStep_bwd_le`. -/
private theorem contra_combine_le {a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 out : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 + a4 ≤ b3) (h4 : a6 + a7 ≤ b4) (h5 : a5 + 20 ≤ b5)
    (hout : b1 + b2 + b3 + b4 + b5 ≤ out) :
    a1 + a2 + a3 + a4 + a5 + a6 + a7 + 20 ≤ out := by
  omega

/-- Pure `Nat` combiner for `exBWrap_fwd_le` and `exBWrap_bwd_le`. -/
private theorem exB_combine_le {a1 a2 a3 a4 a5 b1 b2 b3 b4 out : Nat}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 + a4 ≤ b3) (h4 : a5 ≤ b4)
    (hout : b1 + b2 + b3 + b4 ≤ out) :
    a1 + a2 + a3 + a4 + a5 ≤ out := by
  omega

/-- Arithmetic dominance of `contraStepPoly` over forward `g1StarB_const_le_bitLen_contra` (plus
optional `.allSharp` guard polarity bridge). -/
private theorem contraStep_fwd_le {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) (y : Nat) :
    let M' := (quantBoundPoly σ t).eval M
    let W₂ := termWidth m₂ (t.subst σ)
    let Wy₂ := bitLen W₂
    let S := 6 + Wy₂ + W₂ + 3 * termWidth m₁ t
    let leL := compileLeCircuit (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
      (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))
    let rBLR := compileTerm QCircuit.empty m₁ env₁ (bitLenTerm t)
    (termSubstPoly σ pσ (bitLenTerm t)).eval M +
      20000000 * (S * S * S * S * S) +
      30 * (circuitPackBudget leL.1 + leL.1.size) +
      30 * (circuitPackBudget rBLR.circuit + rBLR.circuit.size) + 100000 +
      (polEquivPoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))).eval M' +
      (formSizePoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))).eval M' + 20 ≤
      (contraStepPoly σ pσ t).eval M' := by
  have hQ := quantBound_le σ hM₁ hM₂ t
  let M' := (quantBoundPoly σ t).eval M
  let W₂ := termWidth m₂ (t.subst σ)
  let Wy₂ := bitLen W₂
  let S := 6 + Wy₂ + W₂ + 3 * termWidth m₁ t
  let leL := compileLeCircuit (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
    (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))
  let rBLR := compileTerm QCircuit.empty m₁ env₁ (bitLenTerm t)
  have hMM' : M ≤ M' := hQ.1
  have hW1 : termWidth m₁ t ≤ M' := hQ.2.1
  have hW2 : W₂ ≤ M' := hQ.2.2.1
  have hWy2 : Wy₂ ≤ M' := Nat.le_trans (bitLen_le_self W₂) hW2
  have hMY2 : maxBitBound (consBounds Wy₂ m₂) ≤ M' := hQ.2.2.2.2.2.2
  let pS := ((PolyBound.const 5).mul PolyBound.id).add (PolyBound.const 6)
  let pS5 := pS.mul (pS.mul (pS.mul (pS.mul pS)))
  have hSLe : S ≤ pS.eval M' := by
    have h := PolyBound.le_eval_add ((PolyBound.const 5).mul PolyBound.id) (PolyBound.const 6) M'
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id, PolyBound.eval_const] at h
    dsimp only [S, pS]; omega
  have hS5Le : S * S * S * S * S ≤ pS5.eval M' := by
    have h2 := Nat.mul_le_mul hSLe hSLe
    have h3 := Nat.mul_le_mul h2 hSLe
    have h4 := Nat.mul_le_mul h3 hSLe
    have h5 := Nat.mul_le_mul h4 hSLe
    have hEq : pS5.eval M' = pS.eval M' * pS.eval M' * pS.eval M' * pS.eval M' * pS.eval M' := by
      dsimp only [pS5]; simp only [PolyBound.eval_mul, Nat.mul_assoc]
    rw [hEq]; exact h5
  have hSpL := compileLeCircuit_spec (fun _ => false) (consBounds Wy₂ m₂)
    (consBitVec (bvConst Wy₂ y) env₂)
    (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂ i))
    (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))
  have hPackL : circuitPackBudget leL.1 + leL.1.size ≤
      2 * (atomDualPoly (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))).eval M' :=
    circuitPack_plus_size_le leL.1 (atomCircuitPoly (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))) M'
      (Nat.le_trans hSpL.2.1 (PolyBound.eval_mono _ hMY2))
      (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom _ _
        (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂)))
  have hSpR := compileTerm_spec (fun _ => false) m₁ env₁ (fun i => bitVecQFree_of_atom (hA₁ i))
    (bitLenTerm t) QCircuit.empty
  have hMlR : rBLR.circuit.maxLeafSize ≤ 1 := by
    have h := hSpR.2.2.2.2
    have h0 : QCircuit.empty.maxLeafSize = 1 := rfl
    rw [h0] at h
    exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_refl 1, envMaxQSize_of_atom m₁ env₁ hA₁⟩)
  have hPackR : circuitPackBudget rBLR.circuit + rBLR.circuit.size ≤
      2 * (atomDualPoly (bitLenTerm t) (bitLenTerm t)).eval M' :=
    circuitPack_plus_size_le rBLR.circuit (atomCircuitPoly (bitLenTerm t) (bitLenTerm t)) M'
      (Nat.le_trans (Nat.le_trans hSpR.1 (by change 0 + _ ≤ _; omega))
        (Nat.le_trans (PolyBound.eval_mono _ (Nat.le_trans hM₁ hMM'))
          (eval_termSizePoly_le_atomCircuitPoly (bitLenTerm t) M'))) hMlR
  let pEq := ((termSubstPoly σ pσ (bitLenTerm t)).add
    ((PolyBound.const 9000).mul PolyBound.id)).add (PolyBound.const 5000)
  let pCirc1 := (atomDualPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
    (atomDualPoly (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))
  let pCirc2 := (atomDualPoly (bitLenTerm t) (bitLenTerm t)).add
    (atomDualPoly (bitLenTerm (t.subst σ)) (bitLenTerm (t.subst σ)))
  let pPol := ((polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).add
    (polEquivPoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))))).add
    ((formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).add
      (formSizePoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))))
  have hpEq : (termSubstPoly σ pσ (bitLenTerm t)).eval M ≤ pEq.eval M' := by
    have h0 := (termSubstPoly σ pσ (bitLenTerm t)).eval_mono hMM'
    have h1 := PolyBound.le_eval_add (termSubstPoly σ pσ (bitLenTerm t))
      ((PolyBound.const 9000).mul PolyBound.id) M'
    have h2 := PolyBound.le_eval_add
      ((termSubstPoly σ pσ (bitLenTerm t)).add ((PolyBound.const 9000).mul PolyBound.id))
      (PolyBound.const 5000) M'
    dsimp only [pEq]; omega
  have hpC : 30 * (circuitPackBudget leL.1 + leL.1.size) +
      30 * (circuitPackBudget rBLR.circuit + rBLR.circuit.size) ≤
      ((PolyBound.const 60).mul (pCirc1.add pCirc2)).eval M' := by
    have h1 := PolyBound.le_eval_add (atomDualPoly (.var 0) (bitLenTerm (t.rename Fin.succ)))
      (atomDualPoly (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))) M'
    have h2 := PolyBound.le_eval_add (atomDualPoly (bitLenTerm t) (bitLenTerm t))
      (atomDualPoly (bitLenTerm (t.subst σ)) (bitLenTerm (t.subst σ))) M'
    have h3 := PolyBound.le_eval_add pCirc1 pCirc2 M'
    rw [PolyBound.eval_mul, PolyBound.eval_const]
    have hS1 : (atomDualPoly (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))).eval M' +
        (atomDualPoly (bitLenTerm t) (bitLenTerm t)).eval M' ≤ (pCirc1.add pCirc2).eval M' := by
      dsimp only [pCirc1, pCirc2] at h3 ⊢; omega
    have hm := Nat.mul_le_mul_left 60 hS1
    have hRe : 60 * ((atomDualPoly (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))).eval M' +
        (atomDualPoly (bitLenTerm t) (bitLenTerm t)).eval M') =
        30 * (2 * (atomDualPoly (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))).eval M') +
        30 * (2 * (atomDualPoly (bitLenTerm t) (bitLenTerm t)).eval M') := by omega
    have hM2 : 60 * (pCirc1.add pCirc2).eval M' ≤ (60 + 1) * (pCirc1.add pCirc2).eval M' :=
      Nat.mul_le_mul_right _ (Nat.le_succ 60)
    omega
  have hpPol : (polEquivPoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))).eval M' +
      (formSizePoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))).eval M' ≤ pPol.eval M' := by
    have h1 := PolyBound.le_eval_add
      (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))
      (polEquivPoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))) M'
    have h2 := PolyBound.le_eval_add
      (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))
      (formSizePoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))) M'
    have h3 := PolyBound.le_eval_add
      ((polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).add
        (polEquivPoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))))
      ((formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).add
        (formSizePoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))))) M'
    dsimp only [pPol]; omega
  have hS5M : 20000000 * (S * S * S * S * S) ≤ ((PolyBound.const 20000000).mul pS5).eval M' := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]
    exact Nat.mul_le_mul (Nat.le_succ 20000000) hS5Le
  have ha1 := PolyBound.le_eval_add pEq ((PolyBound.const 20000000).mul pS5) M'
  have ha2 := PolyBound.le_eval_add (pEq.add ((PolyBound.const 20000000).mul pS5))
    ((PolyBound.const 60).mul (pCirc1.add pCirc2)) M'
  have ha3 := PolyBound.le_eval_add
    ((pEq.add ((PolyBound.const 20000000).mul pS5)).add ((PolyBound.const 60).mul (pCirc1.add pCirc2)))
    pPol M'
  have ha4 := PolyBound.le_eval_add
    (((pEq.add ((PolyBound.const 20000000).mul pS5)).add ((PolyBound.const 60).mul (pCirc1.add pCirc2))).add
      pPol) (PolyBound.const 200000) M'
  rw [PolyBound.eval_const] at ha4
  have hout : pEq.eval M' + ((PolyBound.const 20000000).mul pS5).eval M' +
      ((PolyBound.const 60).mul (pCirc1.add pCirc2)).eval M' + pPol.eval M' + (200000 + 1) ≤
      (contraStepPoly σ pσ t).eval M' :=
    Nat.le_trans
      (Nat.add_le_add_right
        (Nat.le_trans (Nat.add_le_add_right
          (Nat.le_trans (Nat.add_le_add_right ha1 _) ha2) _) ha3) _) ha4
  exact contra_combine_le hpEq hS5M hpC hpPol (by decide : 100000 + 20 ≤ 200000 + 1) hout

/-- Arithmetic dominance of `contraStepPoly` over backward `g1StarB_const_le_bitLen_contra` (plus
optional `.allSharp` guard polarity bridge). -/
private theorem contraStep_bwd_le {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) (y : Nat) :
    let M' := (quantBoundPoly σ t).eval M
    let W₁ := termWidth m₁ t
    let Wy₁ := bitLen W₁
    let S := 6 + Wy₁ + W₁ + 3 * termWidth m₂ (t.subst σ)
    let leL := compileLeCircuit (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
      (.var 0) (bitLenTerm (t.rename Fin.succ))
    let rBLR := compileTerm QCircuit.empty m₂ env₂ (bitLenTerm (t.subst σ))
    ((termSubstPoly σ pσ (bitLenTerm t)).eval M +
      4500 * (termWidth m₂ (bitLenTerm (t.subst σ)) + termWidth m₁ (bitLenTerm t)) + 4500) +
      20000000 * (S * S * S * S * S) +
      30 * (circuitPackBudget leL.1 + leL.1.size) +
      30 * (circuitPackBudget rBLR.circuit + rBLR.circuit.size) + 100000 +
      (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).eval M' +
      (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).eval M' + 20 ≤
      (contraStepPoly σ pσ t).eval M' := by
  have hQ := quantBound_le σ hM₁ hM₂ t
  let M' := (quantBoundPoly σ t).eval M
  let W₁ := termWidth m₁ t
  let Wy₁ := bitLen W₁
  let S := 6 + Wy₁ + W₁ + 3 * termWidth m₂ (t.subst σ)
  let leL := compileLeCircuit (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
    (.var 0) (bitLenTerm (t.rename Fin.succ))
  let rBLR := compileTerm QCircuit.empty m₂ env₂ (bitLenTerm (t.subst σ))
  have hMM' : M ≤ M' := hQ.1
  have hW1 : W₁ ≤ M' := hQ.2.1
  have hW2 : termWidth m₂ (t.subst σ) ≤ M' := hQ.2.2.1
  have hWy1 : Wy₁ ≤ M' := Nat.le_trans (bitLen_le_self W₁) hW1
  have hMY1 : maxBitBound (consBounds Wy₁ m₁) ≤ M' := hQ.2.2.2.2.2.1
  let pS := ((PolyBound.const 5).mul PolyBound.id).add (PolyBound.const 6)
  let pS5 := pS.mul (pS.mul (pS.mul (pS.mul pS)))
  have hSLe : S ≤ pS.eval M' := by
    have h := PolyBound.le_eval_add ((PolyBound.const 5).mul PolyBound.id) (PolyBound.const 6) M'
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id, PolyBound.eval_const] at h
    dsimp only [S, pS]; omega
  have hS5Le : S * S * S * S * S ≤ pS5.eval M' := by
    have h2 := Nat.mul_le_mul hSLe hSLe
    have h3 := Nat.mul_le_mul h2 hSLe
    have h4 := Nat.mul_le_mul h3 hSLe
    have h5 := Nat.mul_le_mul h4 hSLe
    have hEq : pS5.eval M' = pS.eval M' * pS.eval M' * pS.eval M' * pS.eval M' * pS.eval M' := by
      dsimp only [pS5]; simp only [PolyBound.eval_mul, Nat.mul_assoc]
    rw [hEq]; exact h5
  have hSpL := compileLeCircuit_spec (fun _ => false) (consBounds Wy₁ m₁)
    (consBitVec (bvConst Wy₁ y) env₁)
    (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁ i))
    (.var 0) (bitLenTerm (t.rename Fin.succ))
  have hPackL : circuitPackBudget leL.1 + leL.1.size ≤
      2 * (atomDualPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval M' :=
    circuitPack_plus_size_le leL.1 (atomCircuitPoly (.var 0) (bitLenTerm (t.rename Fin.succ))) M'
      (Nat.le_trans hSpL.2.1 (PolyBound.eval_mono _ hMY1))
      (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom _ _
        (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁)))
  have hSpR := compileTerm_spec (fun _ => false) m₂ env₂ (fun i => bitVecQFree_of_atom (hA₂ i))
    (bitLenTerm (t.subst σ)) QCircuit.empty
  have hMlR : rBLR.circuit.maxLeafSize ≤ 1 := by
    have h := hSpR.2.2.2.2
    have h0 : QCircuit.empty.maxLeafSize = 1 := rfl
    rw [h0] at h
    exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_refl 1, envMaxQSize_of_atom m₂ env₂ hA₂⟩)
  have hPackR : circuitPackBudget rBLR.circuit + rBLR.circuit.size ≤
      2 * (atomDualPoly (bitLenTerm (t.subst σ)) (bitLenTerm (t.subst σ))).eval M' :=
    circuitPack_plus_size_le rBLR.circuit
      (atomCircuitPoly (bitLenTerm (t.subst σ)) (bitLenTerm (t.subst σ))) M'
      (Nat.le_trans (Nat.le_trans hSpR.1 (by change 0 + _ ≤ _; omega))
        (Nat.le_trans (PolyBound.eval_mono _ (Nat.le_trans hM₂ hMM'))
          (eval_termSizePoly_le_atomCircuitPoly (bitLenTerm (t.subst σ)) M'))) hMlR
  let pEq := ((termSubstPoly σ pσ (bitLenTerm t)).add
    ((PolyBound.const 9000).mul PolyBound.id)).add (PolyBound.const 5000)
  let pCirc1 := (atomDualPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).add
    (atomDualPoly (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))
  let pCirc2 := (atomDualPoly (bitLenTerm t) (bitLenTerm t)).add
    (atomDualPoly (bitLenTerm (t.subst σ)) (bitLenTerm (t.subst σ)))
  let pPol := ((polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).add
    (polEquivPoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))))).add
    ((formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).add
      (formSizePoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))))
  have hWbl1 : termWidth m₁ (bitLenTerm t) = W₁ := Nat.zero_max W₁
  have hWbl2 : termWidth m₂ (bitLenTerm (t.subst σ)) = termWidth m₂ (t.subst σ) := Nat.zero_max _
  have hpEq : (termSubstPoly σ pσ (bitLenTerm t)).eval M +
      4500 * (termWidth m₂ (bitLenTerm (t.subst σ)) + termWidth m₁ (bitLenTerm t)) + 4500 ≤
      pEq.eval M' := by
    have h0 := (termSubstPoly σ pσ (bitLenTerm t)).eval_mono hMM'
    have h1 := PolyBound.le_eval_add (termSubstPoly σ pσ (bitLenTerm t))
      ((PolyBound.const 9000).mul PolyBound.id) M'
    have h2 := PolyBound.le_eval_add
      ((termSubstPoly σ pσ (bitLenTerm t)).add ((PolyBound.const 9000).mul PolyBound.id))
      (PolyBound.const 5000) M'
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at h1
    rw [PolyBound.eval_const] at h2
    have hMul : 4500 * (termWidth m₂ (bitLenTerm (t.subst σ)) + termWidth m₁ (bitLenTerm t)) ≤
        (9000 + 1) * (M' + 1) := by
      rw [hWbl1, hWbl2]
      have hSum : termWidth m₂ (t.subst σ) + W₁ ≤ 2 * (M' + 1) := by omega
      have hm := Nat.mul_le_mul_left 4500 hSum
      have hRe : 4500 * (2 * (M' + 1)) = 9000 * (M' + 1) := by rw [← Nat.mul_assoc]
      rw [hRe] at hm
      exact Nat.le_trans hm (Nat.mul_le_mul_right (M' + 1) (Nat.le_succ 9000))
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.add_le_add h0 hMul) h1) (by decide : 4500 ≤ 5000 + 1)) h2
  have hpC : 30 * (circuitPackBudget leL.1 + leL.1.size) +
      30 * (circuitPackBudget rBLR.circuit + rBLR.circuit.size) ≤
      ((PolyBound.const 60).mul (pCirc1.add pCirc2)).eval M' := by
    have h1 := PolyBound.le_eval_add (atomDualPoly (.var 0) (bitLenTerm (t.rename Fin.succ)))
      (atomDualPoly (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))) M'
    have h2 := PolyBound.le_eval_add (atomDualPoly (bitLenTerm t) (bitLenTerm t))
      (atomDualPoly (bitLenTerm (t.subst σ)) (bitLenTerm (t.subst σ))) M'
    have h3 := PolyBound.le_eval_add pCirc1 pCirc2 M'
    rw [PolyBound.eval_mul, PolyBound.eval_const]
    have hS1 : (atomDualPoly (.var 0) (bitLenTerm (t.rename Fin.succ))).eval M' +
        (atomDualPoly (bitLenTerm (t.subst σ)) (bitLenTerm (t.subst σ))).eval M' ≤
        (pCirc1.add pCirc2).eval M' := by
      dsimp only [pCirc1, pCirc2] at h3 ⊢; omega
    have hm := Nat.mul_le_mul_left 60 hS1
    have hM2 : 60 * (pCirc1.add pCirc2).eval M' ≤ (60 + 1) * (pCirc1.add pCirc2).eval M' :=
      Nat.mul_le_mul_right _ (Nat.le_succ 60)
    omega
  have hpPol : (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).eval M' +
      (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).eval M' ≤ pPol.eval M' := by
    have h1 := PolyBound.le_eval_add
      (polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))
      (polEquivPoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))) M'
    have h2 := PolyBound.le_eval_add
      (formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))
      (formSizePoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))) M'
    have h3 := PolyBound.le_eval_add
      ((polEquivPoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).add
        (polEquivPoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))))
      ((formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).add
        (formSizePoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))))) M'
    dsimp only [pPol]; omega
  have hS5M : 20000000 * (S * S * S * S * S) ≤ ((PolyBound.const 20000000).mul pS5).eval M' := by
    rw [PolyBound.eval_mul, PolyBound.eval_const]
    exact Nat.mul_le_mul (Nat.le_succ 20000000) hS5Le
  have ha1 := PolyBound.le_eval_add pEq ((PolyBound.const 20000000).mul pS5) M'
  have ha2 := PolyBound.le_eval_add (pEq.add ((PolyBound.const 20000000).mul pS5))
    ((PolyBound.const 60).mul (pCirc1.add pCirc2)) M'
  have ha3 := PolyBound.le_eval_add
    ((pEq.add ((PolyBound.const 20000000).mul pS5)).add ((PolyBound.const 60).mul (pCirc1.add pCirc2)))
    pPol M'
  have ha4 := PolyBound.le_eval_add
    (((pEq.add ((PolyBound.const 20000000).mul pS5)).add ((PolyBound.const 60).mul (pCirc1.add pCirc2))).add
      pPol) (PolyBound.const 200000) M'
  rw [PolyBound.eval_const] at ha4
  have hout : pEq.eval M' + ((PolyBound.const 20000000).mul pS5).eval M' +
      ((PolyBound.const 60).mul (pCirc1.add pCirc2)).eval M' + pPol.eval M' + (200000 + 1) ≤
      (contraStepPoly σ pσ t).eval M' :=
    Nat.le_trans
      (Nat.add_le_add_right
        (Nat.le_trans (Nat.add_le_add_right
          (Nat.le_trans (Nat.add_le_add_right ha1 _) ha2) _) ha3) _) ha4
  exact contra_combine_le hpEq hS5M hpC hpPol (by decide : 100000 + 20 ≤ 200000 + 1) hout

/-- Arithmetic dominance of `exBWrapPoly` over forward `g1StarB_le_trunc_context`. -/
private theorem exBWrap_fwd_le {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) (u₂ : BitVecQ (termWidth m₂ (t.subst σ))) (hu₂ : BitVecAtom u₂) :
    let M' := (quantBoundPoly σ t).eval M
    let W₂ := termWidth m₂ (t.subst σ)
    let leL := compileLeCircuit (consBounds W₂ m₂) (consBitVec u₂ env₂)
      (.var 0) ((t.subst σ).rename Fin.succ)
    let rT₁ := compileTerm QCircuit.empty m₁ env₁ t
    (termSubstPoly σ pσ t).eval M + 50000 * (3 + W₂ + W₂ + termWidth m₁ t) +
      30 * (circuitPackBudget leL.1 + leL.1.size) +
      30 * (circuitPackBudget rT₁.circuit + rT₁.circuit.size) + 50000 ≤
      (exBWrapPoly σ pσ t).eval M' := by
  have hQ := quantBound_le σ hM₁ hM₂ t
  let M' := (quantBoundPoly σ t).eval M
  let W₂ := termWidth m₂ (t.subst σ)
  let leL := compileLeCircuit (consBounds W₂ m₂) (consBitVec u₂ env₂)
    (.var 0) ((t.subst σ).rename Fin.succ)
  let rT₁ := compileTerm QCircuit.empty m₁ env₁ t
  have hMM' : M ≤ M' := hQ.1
  have hW1 : termWidth m₁ t ≤ M' := hQ.2.1
  have hW2 : W₂ ≤ M' := hQ.2.2.1
  have hMY2 : maxBitBound (consBounds W₂ m₂) ≤ M' := hQ.2.2.2.2.1
  have hSpL := compileLeCircuit_spec (fun _ => false) (consBounds W₂ m₂) (consBitVec u₂ env₂)
    (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec hu₂ hA₂ i))
    (.var 0) ((t.subst σ).rename Fin.succ)
  have hPackL : circuitPackBudget leL.1 + leL.1.size ≤
      2 * (atomDualPoly (.var 0) ((t.subst σ).rename Fin.succ)).eval M' :=
    circuitPack_plus_size_le leL.1 (atomCircuitPoly (.var 0) ((t.subst σ).rename Fin.succ)) M'
      (Nat.le_trans hSpL.2.1 (PolyBound.eval_mono _ hMY2))
      (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom _ _ (bitVecAtom_consBitVec hu₂ hA₂)))
  have hSpR := compileTerm_spec (fun _ => false) m₁ env₁ (fun i => bitVecQFree_of_atom (hA₁ i))
    t QCircuit.empty
  have hMlR : rT₁.circuit.maxLeafSize ≤ 1 := by
    have h := hSpR.2.2.2.2
    have h0 : QCircuit.empty.maxLeafSize = 1 := rfl
    rw [h0] at h
    exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_refl 1, envMaxQSize_of_atom m₁ env₁ hA₁⟩)
  have hPackR : circuitPackBudget rT₁.circuit + rT₁.circuit.size ≤
      2 * (atomDualPoly t t).eval M' :=
    circuitPack_plus_size_le rT₁.circuit (atomCircuitPoly t t) M'
      (Nat.le_trans (Nat.le_trans hSpR.1 (by change 0 + _ ≤ _; omega))
        (Nat.le_trans (PolyBound.eval_mono _ (Nat.le_trans hM₁ hMM'))
          (eval_termSizePoly_le_atomCircuitPoly t M'))) hMlR
  let pEq := ((termSubstPoly σ pσ t).add ((PolyBound.const 9000).mul PolyBound.id)).add
    (PolyBound.const 5000)
  let pCirc1 := (atomDualPoly (.var 0) (t.rename Fin.succ)).add
    (atomDualPoly (.var 0) ((t.subst σ).rename Fin.succ))
  let pCirc2 := (atomDualPoly t t).add (atomDualPoly (t.subst σ) (t.subst σ))
  have hpEq : (termSubstPoly σ pσ t).eval M ≤ pEq.eval M' := by
    have h0 := (termSubstPoly σ pσ t).eval_mono hMM'
    have h1 := PolyBound.le_eval_add (termSubstPoly σ pσ t) ((PolyBound.const 9000).mul PolyBound.id) M'
    have h2 := PolyBound.le_eval_add
      ((termSubstPoly σ pσ t).add ((PolyBound.const 9000).mul PolyBound.id)) (PolyBound.const 5000) M'
    dsimp only [pEq]; omega
  have hpC : 30 * (circuitPackBudget leL.1 + leL.1.size) +
      30 * (circuitPackBudget rT₁.circuit + rT₁.circuit.size) ≤
      ((PolyBound.const 60).mul (pCirc1.add pCirc2)).eval M' := by
    have h1 := PolyBound.le_eval_add (atomDualPoly (.var 0) (t.rename Fin.succ))
      (atomDualPoly (.var 0) ((t.subst σ).rename Fin.succ)) M'
    have h2 := PolyBound.le_eval_add (atomDualPoly t t) (atomDualPoly (t.subst σ) (t.subst σ)) M'
    have h3 := PolyBound.le_eval_add pCirc1 pCirc2 M'
    rw [PolyBound.eval_mul, PolyBound.eval_const]
    have hS1 : (atomDualPoly (.var 0) ((t.subst σ).rename Fin.succ)).eval M' +
        (atomDualPoly t t).eval M' ≤ (pCirc1.add pCirc2).eval M' := by
      dsimp only [pCirc1, pCirc2] at h3 ⊢; omega
    have hm := Nat.mul_le_mul_left 60 hS1
    have hM2 : 60 * (pCirc1.add pCirc2).eval M' ≤ (60 + 1) * (pCirc1.add pCirc2).eval M' :=
      Nat.mul_le_mul_right _ (Nat.le_succ 60)
    omega
  have ha1 := PolyBound.le_eval_add pEq ((PolyBound.const 150000).mul PolyBound.id) M'
  have ha2 := PolyBound.le_eval_add (pEq.add ((PolyBound.const 150000).mul PolyBound.id))
    ((PolyBound.const 60).mul (pCirc1.add pCirc2)) M'
  have ha3 := PolyBound.le_eval_add
    ((pEq.add ((PolyBound.const 150000).mul PolyBound.id)).add
      ((PolyBound.const 60).mul (pCirc1.add pCirc2))) (PolyBound.const 250000) M'
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at ha1
  rw [PolyBound.eval_const] at ha3
  have hMid : 50000 * (3 + W₂ + W₂ + termWidth m₁ t) ≤ (150000 + 1) * (M' + 1) := by
    have hS : 3 + W₂ + W₂ + termWidth m₁ t ≤ 3 * (M' + 1) := by omega
    have hm := Nat.mul_le_mul_left 50000 hS
    have hRe : 50000 * (3 * (M' + 1)) = 150000 * (M' + 1) := by rw [← Nat.mul_assoc]
    rw [hRe] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (M' + 1) (Nat.le_succ 150000))
  have hout : pEq.eval M' + (150000 + 1) * (M' + 1) +
      ((PolyBound.const 60).mul (pCirc1.add pCirc2)).eval M' + (250000 + 1) ≤
      (exBWrapPoly σ pσ t).eval M' :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right ha1 _) ha2) _) ha3
  exact exB_combine_le hpEq hMid hpC (by decide : 50000 ≤ 250000 + 1) hout

/-- Arithmetic dominance of `exBWrapPoly` over backward `g1StarB_le_trunc_context`. -/
private theorem exBWrap_bwd_le {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) (u₁ : BitVecQ (termWidth m₁ t)) (hu₁ : BitVecAtom u₁) :
    let M' := (quantBoundPoly σ t).eval M
    let W₁ := termWidth m₁ t
    let leL := compileLeCircuit (consBounds W₁ m₁) (consBitVec u₁ env₁) (.var 0) (t.rename Fin.succ)
    let rT₂ := compileTerm QCircuit.empty m₂ env₂ (t.subst σ)
    ((termSubstPoly σ pσ t).eval M + 4500 * (termWidth m₂ (t.subst σ) + W₁) + 4500) +
      50000 * (3 + W₁ + W₁ + termWidth m₂ (t.subst σ)) +
      30 * (circuitPackBudget leL.1 + leL.1.size) +
      30 * (circuitPackBudget rT₂.circuit + rT₂.circuit.size) + 50000 ≤
      (exBWrapPoly σ pσ t).eval M' := by
  have hQ := quantBound_le σ hM₁ hM₂ t
  let M' := (quantBoundPoly σ t).eval M
  let W₁ := termWidth m₁ t
  let leL := compileLeCircuit (consBounds W₁ m₁) (consBitVec u₁ env₁) (.var 0) (t.rename Fin.succ)
  let rT₂ := compileTerm QCircuit.empty m₂ env₂ (t.subst σ)
  have hMM' : M ≤ M' := hQ.1
  have hW1 : W₁ ≤ M' := hQ.2.1
  have hW2 : termWidth m₂ (t.subst σ) ≤ M' := hQ.2.2.1
  have hMY1 : maxBitBound (consBounds W₁ m₁) ≤ M' := hQ.2.2.2.1
  have hSpL := compileLeCircuit_spec (fun _ => false) (consBounds W₁ m₁) (consBitVec u₁ env₁)
    (fun i => bitVecQFree_of_atom (bitVecAtom_consBitVec hu₁ hA₁ i)) (.var 0) (t.rename Fin.succ)
  have hPackL : circuitPackBudget leL.1 + leL.1.size ≤
      2 * (atomDualPoly (.var 0) (t.rename Fin.succ)).eval M' :=
    circuitPack_plus_size_le leL.1 (atomCircuitPoly (.var 0) (t.rename Fin.succ)) M'
      (Nat.le_trans hSpL.2.1 (PolyBound.eval_mono _ hMY1))
      (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom _ _ (bitVecAtom_consBitVec hu₁ hA₁)))
  have hSpR := compileTerm_spec (fun _ => false) m₂ env₂ (fun i => bitVecQFree_of_atom (hA₂ i))
    (t.subst σ) QCircuit.empty
  have hMlR : rT₂.circuit.maxLeafSize ≤ 1 := by
    have h := hSpR.2.2.2.2
    have h0 : QCircuit.empty.maxLeafSize = 1 := rfl
    rw [h0] at h
    exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_refl 1, envMaxQSize_of_atom m₂ env₂ hA₂⟩)
  have hPackR : circuitPackBudget rT₂.circuit + rT₂.circuit.size ≤
      2 * (atomDualPoly (t.subst σ) (t.subst σ)).eval M' :=
    circuitPack_plus_size_le rT₂.circuit (atomCircuitPoly (t.subst σ) (t.subst σ)) M'
      (Nat.le_trans (Nat.le_trans hSpR.1 (by change 0 + _ ≤ _; omega))
        (Nat.le_trans (PolyBound.eval_mono _ (Nat.le_trans hM₂ hMM'))
          (eval_termSizePoly_le_atomCircuitPoly (t.subst σ) M'))) hMlR
  let pEq := ((termSubstPoly σ pσ t).add ((PolyBound.const 9000).mul PolyBound.id)).add
    (PolyBound.const 5000)
  let pCirc1 := (atomDualPoly (.var 0) (t.rename Fin.succ)).add
    (atomDualPoly (.var 0) ((t.subst σ).rename Fin.succ))
  let pCirc2 := (atomDualPoly t t).add (atomDualPoly (t.subst σ) (t.subst σ))
  have hpEq : (termSubstPoly σ pσ t).eval M + 4500 * (termWidth m₂ (t.subst σ) + W₁) + 4500 ≤
      pEq.eval M' := by
    have h0 := (termSubstPoly σ pσ t).eval_mono hMM'
    have h1 := PolyBound.le_eval_add (termSubstPoly σ pσ t) ((PolyBound.const 9000).mul PolyBound.id) M'
    have h2 := PolyBound.le_eval_add
      ((termSubstPoly σ pσ t).add ((PolyBound.const 9000).mul PolyBound.id)) (PolyBound.const 5000) M'
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at h1
    rw [PolyBound.eval_const] at h2
    have hMul : 4500 * (termWidth m₂ (t.subst σ) + W₁) ≤ (9000 + 1) * (M' + 1) := by
      have hSum : termWidth m₂ (t.subst σ) + W₁ ≤ 2 * (M' + 1) := by omega
      have hm := Nat.mul_le_mul_left 4500 hSum
      have hRe : 4500 * (2 * (M' + 1)) = 9000 * (M' + 1) := by rw [← Nat.mul_assoc]
      rw [hRe] at hm
      exact Nat.le_trans hm (Nat.mul_le_mul_right (M' + 1) (Nat.le_succ 9000))
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans (Nat.add_le_add h0 hMul) h1)
      (by decide : 4500 ≤ 5000 + 1)) h2
  have hpC : 30 * (circuitPackBudget leL.1 + leL.1.size) +
      30 * (circuitPackBudget rT₂.circuit + rT₂.circuit.size) ≤
      ((PolyBound.const 60).mul (pCirc1.add pCirc2)).eval M' := by
    have h1 := PolyBound.le_eval_add (atomDualPoly (.var 0) (t.rename Fin.succ))
      (atomDualPoly (.var 0) ((t.subst σ).rename Fin.succ)) M'
    have h2 := PolyBound.le_eval_add (atomDualPoly t t) (atomDualPoly (t.subst σ) (t.subst σ)) M'
    have h3 := PolyBound.le_eval_add pCirc1 pCirc2 M'
    rw [PolyBound.eval_mul, PolyBound.eval_const]
    have hS1 : (atomDualPoly (.var 0) (t.rename Fin.succ)).eval M' +
        (atomDualPoly (t.subst σ) (t.subst σ)).eval M' ≤ (pCirc1.add pCirc2).eval M' := by
      dsimp only [pCirc1, pCirc2] at h3 ⊢; omega
    have hm := Nat.mul_le_mul_left 60 hS1
    have hM2 : 60 * (pCirc1.add pCirc2).eval M' ≤ (60 + 1) * (pCirc1.add pCirc2).eval M' :=
      Nat.mul_le_mul_right _ (Nat.le_succ 60)
    omega
  have ha1 := PolyBound.le_eval_add pEq ((PolyBound.const 150000).mul PolyBound.id) M'
  have ha2 := PolyBound.le_eval_add (pEq.add ((PolyBound.const 150000).mul PolyBound.id))
    ((PolyBound.const 60).mul (pCirc1.add pCirc2)) M'
  have ha3 := PolyBound.le_eval_add
    ((pEq.add ((PolyBound.const 150000).mul PolyBound.id)).add
      ((PolyBound.const 60).mul (pCirc1.add pCirc2))) (PolyBound.const 250000) M'
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at ha1
  rw [PolyBound.eval_const] at ha3
  have hMid : 50000 * (3 + W₁ + W₁ + termWidth m₂ (t.subst σ)) ≤ (150000 + 1) * (M' + 1) := by
    have hS : 3 + W₁ + W₁ + termWidth m₂ (t.subst σ) ≤ 3 * (M' + 1) := by omega
    have hm := Nat.mul_le_mul_left 50000 hS
    have hRe : 50000 * (3 * (M' + 1)) = 150000 * (M' + 1) := by rw [← Nat.mul_assoc]
    rw [hRe] at hm
    exact Nat.le_trans hm (Nat.mul_le_mul_right (M' + 1) (Nat.le_succ 150000))
  have hout : pEq.eval M' + (150000 + 1) * (M' + 1) +
      ((PolyBound.const 60).mul (pCirc1.add pCirc2)).eval M' + (250000 + 1) ≤
      (exBWrapPoly σ pσ t).eval M' :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right ha1 _) ha2) _) ha3
  exact exB_combine_le hpEq hMid hpC (by decide : 50000 ≤ 250000 + 1) hout

/-- Forward `.exSharp` case of `g1StarB_translate_subst_equiv`. -/
private def g1StarB_subst_exSharp_fwd {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) (ψ : BussForm (ctx₁ + 1)) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (hIH : ∀ {W₁' W₂' : Nat} (u₁ : BitVecQ W₁') (u₂ : BitVecQ W₂'),
      BitVecAtom u₁ → BitVecAtom u₂ →
      maxBitBound (consBounds W₁' m₁) ≤ (quantBoundPoly σ t).eval M →
      maxBitBound (consBounds W₂' m₂) ≤ (quantBoundPoly σ t).eval M →
      ∀ {Γ' Δ' : List QForm},
        SubstOracle (liftSubst σ) (liftSharpOraclePoly pσ)
          (consBounds W₁' m₁) (consBitVec u₁ env₁) (consBounds W₂' m₂) (consBitVec u₂ env₂)
          ((quantBoundPoly σ t).eval M) Γ' →
        GStarBounded 1
          (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
            (ψ.subst (liftSubst σ)) :: Γ')
          (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Δ')
          (polyCost ((substEquivPoly (liftSubst σ) (liftSharpOraclePoly pσ) ψ).eval
            ((quantBoundPoly σ t).eval M))
            (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
              (ψ.subst (liftSubst σ)) :: Γ')
            (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Δ'))) :
    GStarBounded 1 (translateBussFormPol true m₂ env₂ ((BussForm.exSharp t ψ).subst σ) :: Γ)
      (translateBussFormPol true m₁ env₁ (.exSharp t ψ) :: Δ)
      (polyCost ((substEquivPoly σ pσ (.exSharp t ψ)).eval M)
        (translateBussFormPol true m₂ env₂ ((BussForm.exSharp t ψ).subst σ) :: Γ)
        (translateBussFormPol true m₁ env₁ (.exSharp t ψ) :: Δ)) := by
  have hQ := quantBound_le σ hM₁ hM₂ t
  let M' := (quantBoundPoly σ t).eval M
  let W₁ := termWidth m₁ t; let Wy₁ := bitLen W₁
  let W₂ := termWidth m₂ (t.subst σ); let Wy₂ := bitLen W₂
  let pLift := liftSharpOraclePoly pσ
  let pGuard := leSubstEquivPoly (liftSubst σ) pLift (.var 0) (bitLenTerm (t.rename Fin.succ))
  let pBody := substEquivPoly (liftSubst σ) pLift ψ
  let pStep := ((pGuard.add pBody).add (contraStepPoly σ pσ t)).add
    (((PolyBound.const 4).mul PolyBound.id).add (PolyBound.const 100))
  let fs₁ := (List.range (W₁ + 1)).map fun y =>
    QForm.and
      (translateLePol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
        (.var 0) (bitLenTerm (t.rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ)
  let fs₂ := (List.range (W₂ + 1)).map fun y =>
    QForm.and
      (translateLePol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
        (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
        (ψ.subst (liftSubst σ)))
  have hStepLe : pGuard.eval M' + pBody.eval M' + 4 * (W₁ + 1) + 50 ≤ pStep.eval M' ∧
      (contraStepPoly σ pσ t).eval M' + 4 ≤ pStep.eval M' := by
    have h1 := PolyBound.le_eval_add pGuard pBody M'
    have h2 := PolyBound.le_eval_add (pGuard.add pBody) (contraStepPoly σ pσ t) M'
    have h3 := PolyBound.le_eval_add ((PolyBound.const 4).mul PolyBound.id) (PolyBound.const 100) M'
    have h4 := PolyBound.le_eval_add ((pGuard.add pBody).add (contraStepPoly σ pσ t))
      (((PolyBound.const 4).mul PolyBound.id).add (PolyBound.const 100)) M'
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id, PolyBound.eval_const] at h3
    have hW1 : W₁ ≤ M' := hQ.2.1
    dsimp only [pStep]; omega
  let dElim := gStarB_qDisj_elimL (r := 1) (Pstep := pStep.eval M') (Γ := Γ) (Δ := qDisj fs₁ :: Δ)
    fs₂ (fun y hy => by
      have hy2 : y < W₂ + 1 := by simp only [fs₂, List.length_map, List.length_range] at hy; exact hy
      have hElem2 : fs₂[y] = QForm.and
          (translateLePol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
            (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))
          (translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
            (ψ.subst (liftSubst σ))) := by
        simp only [fs₂, List.getElem_map, List.getElem_range]
      rw [hElem2]
      by_cases hy1 : y ≤ W₁
      · have hylt1 : y < fs₁.length := by simp only [fs₁, List.length_map, List.length_range]; omega
        have hElem1 : fs₁[y]'hylt1 = QForm.and
            (translateLePol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
              (.var 0) (bitLenTerm (t.rename Fin.succ)))
            (translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ) := by
          simp only [fs₁, List.getElem_map, List.getElem_range]
        let oLift := liftSharpOracle o Wy₁ Wy₂ y
          (Nat.lt_of_le_of_lt hy1 (lt_two_pow_bitLen W₁))
          (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hy2) (lt_two_pow_bitLen W₂))
          hQ.1 (Nat.le_trans (bitLen_le_self W₁) hQ.2.1)
          (Nat.le_trans (bitLen_le_self W₂) hQ.2.2.1)
        let g₁ := translateLePol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
          (.var 0) (bitLenTerm (t.rename Fin.succ))
        let g₂ := translateLePol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
          (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))
        let b₁ := translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ
        let b₂ := translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
          (ψ.subst (liftSubst σ))
        have hEqG : translateLePol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
            ((PV1Term.var 0).subst (liftSubst σ))
            ((bitLenTerm (t.rename Fin.succ)).subst (liftSubst σ)) = g₂ := by
          dsimp only [g₂]; rw [bitLenTerm_subst_liftSubst_rename_succ]; rfl
        let dG : GStarBounded 1 (g₂ :: b₂ :: Γ) (g₁ :: Δ)
            (polyCost (pGuard.eval M') (g₂ :: b₂ :: Γ) (g₁ :: Δ)) :=
          ((g1StarB_le_subst_equiv (consBitVec (bvConst Wy₁ y) env₁) (consBitVec (bvConst Wy₂ y) env₂)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂)
            hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2 (.var 0) (bitLenTerm (t.rename Fin.succ))
            (Γ := b₂ :: Γ) (Δ := Δ) (oLift.weaken (fun _ h => List.mem_cons_of_mem _ h))).1.castHeadL' hEqG).mono
            (by rw [hEqG])
        let dB : GStarBounded 1 (g₂ :: b₂ :: Γ) (b₁ :: Δ)
            (polyCost (pBody.eval M' + 2) (g₂ :: b₂ :: Γ) (b₁ :: Δ)) :=
          gStarB_exchangeL0 b₂ g₂ (hIH (bvConst Wy₁ y) (bvConst Wy₂ y)
            (bitVecAtom_bvConst Wy₁ y) (bitVecAtom_bvConst Wy₂ y)
            hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2 (Γ' := g₂ :: Γ) (Δ' := Δ)
            (oLift.weaken (fun _ h => List.mem_cons_of_mem _ h)))
        let dPair := gStarB_andL_poly2 g₂ b₂ (gStarB_andR_poly g₁ b₁ dG dB)
        let dMem := gStarB_qDisj_memR fs₁ y hylt1 ((dPair.castHeadR' hElem1.symm).mono (by rw [hElem1]))
        refine dMem.mono (polyCost_mono ?_ _ _)
        have hLen1 : fs₁.length = W₁ + 1 := by simp [fs₁]
        rw [hLen1]; omega
      · have hyGt : termWidth m₁ t < y := Nat.lt_of_not_ge hy1
        have hyLt : y < 2 ^ Wy₂ := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hy2) (lt_two_pow_bitLen W₂)
        let b₂ := translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
          (ψ.subst (liftSubst σ))
        let dContra := g1StarB_const_le_bitLen_contra env₂ env₁ hA₂ hA₁ (t.subst σ) t Wy₂ y hyLt hyGt
          ((termSubstPoly σ pσ (bitLenTerm t)).eval M) (Γ := b₂ :: Γ) (Δ := qDisj fs₁ :: Δ)
          (fun B' e₁ e₂ hSub hDef₁ hDef₂ dB =>
            g0StarB_subst_bitLen_fwd env₁ env₂ hA₁ hA₂ hM₁ hM₂ t B' e₁ e₂
              hDef₁ hDef₂ (o.weaken (fun _ h => hSub _ (List.mem_cons_of_mem _ h))) dB)
        have hC := contraStep_fwd_le σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t y
        dsimp only at hC
        have hStep2 : (contraStepPoly σ pσ t).eval ((quantBoundPoly σ t).eval M) + 4 ≤
            pStep.eval M' := hStepLe.2
        exact (gStarB_andL_poly2 _ b₂ dContra).mono
          (polyCost_mono (by dsimp only [W₂, Wy₂] at hC ⊢; omega) _ _))
  refine dElim.mono (polyCost_mono ?_ _ _)
  have hLen2 : fs₂.length = W₂ + 1 := by simp [fs₂]
  have hW2 : W₂ ≤ M' := hQ.2.2.1
  let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul
    (pStep.add (PolyBound.const 10))).add (PolyBound.const 20)
  have hA1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) M'
  have hA2 := PolyBound.le_eval_add pStep (PolyBound.const 10) M'
  have hA3 := PolyBound.le_eval_add
    ((PolyBound.id.add (PolyBound.const 1)).mul (pStep.add (PolyBound.const 10)))
    (PolyBound.const 20) M'
  rw [PolyBound.eval_id, PolyBound.eval_const] at hA1
  rw [PolyBound.eval_const] at hA2
  rw [PolyBound.eval_mul, PolyBound.eval_const] at hA3
  have hProd := Nat.mul_le_mul (by omega : W₂ + 1 ≤ (PolyBound.id.add (PolyBound.const 1)).eval M')
    (by omega : pStep.eval M' + 3 ≤ (pStep.add (PolyBound.const 10)).eval M')
  have hComp : pInner.eval M' ≤ (pInner.comp (quantBoundPoly σ t)).eval M :=
    PolyBound.le_eval_comp pInner (quantBoundPoly σ t) M
  rw [hLen2]
  change (W₂ + 1) * (pStep.eval M' + 3) + 2 ≤ (pInner.comp (quantBoundPoly σ t)).eval M
  dsimp only [pInner] at hA3 hComp ⊢; omega

/-- Backward `.exSharp` case of `g1StarB_translate_subst_equiv`. -/
private def g1StarB_subst_exSharp_bwd {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) (ψ : BussForm (ctx₁ + 1)) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (hIH : ∀ {W₁' W₂' : Nat} (u₁ : BitVecQ W₁') (u₂ : BitVecQ W₂'),
      BitVecAtom u₁ → BitVecAtom u₂ →
      maxBitBound (consBounds W₁' m₁) ≤ (quantBoundPoly σ t).eval M →
      maxBitBound (consBounds W₂' m₂) ≤ (quantBoundPoly σ t).eval M →
      ∀ {Γ' Δ' : List QForm},
        SubstOracle (liftSubst σ) (liftSharpOraclePoly pσ)
          (consBounds W₁' m₁) (consBitVec u₁ env₁) (consBounds W₂' m₂) (consBitVec u₂ env₂)
          ((quantBoundPoly σ t).eval M) Γ' →
        GStarBounded 1
          (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Γ')
          (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
            (ψ.subst (liftSubst σ)) :: Δ')
          (polyCost ((substEquivPoly (liftSubst σ) (liftSharpOraclePoly pσ) ψ).eval
            ((quantBoundPoly σ t).eval M))
            (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Γ')
            (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
              (ψ.subst (liftSubst σ)) :: Δ'))) :
    GStarBounded 1 (translateBussFormPol true m₁ env₁ (.exSharp t ψ) :: Γ)
      (translateBussFormPol true m₂ env₂ ((BussForm.exSharp t ψ).subst σ) :: Δ)
      (polyCost ((substEquivPoly σ pσ (.exSharp t ψ)).eval M)
        (translateBussFormPol true m₁ env₁ (.exSharp t ψ) :: Γ)
        (translateBussFormPol true m₂ env₂ ((BussForm.exSharp t ψ).subst σ) :: Δ)) := by
  have hQ := quantBound_le σ hM₁ hM₂ t
  let M' := (quantBoundPoly σ t).eval M
  let W₁ := termWidth m₁ t; let Wy₁ := bitLen W₁
  let W₂ := termWidth m₂ (t.subst σ); let Wy₂ := bitLen W₂
  let pLift := liftSharpOraclePoly pσ
  let pGuard := leSubstEquivPoly (liftSubst σ) pLift (.var 0) (bitLenTerm (t.rename Fin.succ))
  let pBody := substEquivPoly (liftSubst σ) pLift ψ
  let pStep := ((pGuard.add pBody).add (contraStepPoly σ pσ t)).add
    (((PolyBound.const 4).mul PolyBound.id).add (PolyBound.const 100))
  let fs₁ := (List.range (W₁ + 1)).map fun y =>
    QForm.and
      (translateLePol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
        (.var 0) (bitLenTerm (t.rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ)
  let fs₂ := (List.range (W₂ + 1)).map fun y =>
    QForm.and
      (translateLePol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
        (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
        (ψ.subst (liftSubst σ)))
  have hStepLe : pGuard.eval M' + pBody.eval M' + 4 * (W₂ + 1) + 50 ≤ pStep.eval M' ∧
      (contraStepPoly σ pσ t).eval M' + 4 ≤ pStep.eval M' := by
    have h1 := PolyBound.le_eval_add pGuard pBody M'
    have h2 := PolyBound.le_eval_add (pGuard.add pBody) (contraStepPoly σ pσ t) M'
    have h3 := PolyBound.le_eval_add ((PolyBound.const 4).mul PolyBound.id) (PolyBound.const 100) M'
    have h4 := PolyBound.le_eval_add ((pGuard.add pBody).add (contraStepPoly σ pσ t))
      (((PolyBound.const 4).mul PolyBound.id).add (PolyBound.const 100)) M'
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id, PolyBound.eval_const] at h3
    have hW2 : W₂ ≤ M' := hQ.2.2.1
    dsimp only [pStep]; omega
  let dElim := gStarB_qDisj_elimL (r := 1) (Pstep := pStep.eval M') (Γ := Γ) (Δ := qDisj fs₂ :: Δ)
    fs₁ (fun y hy => by
      have hy1 : y < W₁ + 1 := by simp only [fs₁, List.length_map, List.length_range] at hy; exact hy
      have hElem1 : fs₁[y] = QForm.and
          (translateLePol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
            (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ) := by
        simp only [fs₁, List.getElem_map, List.getElem_range]
      rw [hElem1]
      by_cases hy2 : y ≤ W₂
      · have hylt2 : y < fs₂.length := by simp only [fs₂, List.length_map, List.length_range]; omega
        have hElem2 : fs₂[y]'hylt2 = QForm.and
            (translateLePol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
              (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))
            (translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
              (ψ.subst (liftSubst σ))) := by
          simp only [fs₂, List.getElem_map, List.getElem_range]
        let oLift := liftSharpOracle o Wy₁ Wy₂ y
          (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hy1) (lt_two_pow_bitLen W₁))
          (Nat.lt_of_le_of_lt hy2 (lt_two_pow_bitLen W₂))
          hQ.1 (Nat.le_trans (bitLen_le_self W₁) hQ.2.1)
          (Nat.le_trans (bitLen_le_self W₂) hQ.2.2.1)
        let g₁ := translateLePol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
          (.var 0) (bitLenTerm (t.rename Fin.succ))
        let g₂ := translateLePol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
          (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))
        let b₁ := translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ
        let b₂ := translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
          (ψ.subst (liftSubst σ))
        have hEqG : translateLePol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
            ((PV1Term.var 0).subst (liftSubst σ))
            ((bitLenTerm (t.rename Fin.succ)).subst (liftSubst σ)) = g₂ := by
          dsimp only [g₂]; rw [bitLenTerm_subst_liftSubst_rename_succ]; rfl
        let dG : GStarBounded 1 (g₁ :: b₁ :: Γ) (g₂ :: Δ)
            (polyCost (pGuard.eval M') (g₁ :: b₁ :: Γ) (g₂ :: Δ)) :=
          ((g1StarB_le_subst_equiv (consBitVec (bvConst Wy₁ y) env₁) (consBitVec (bvConst Wy₂ y) env₂)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂)
            hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2 (.var 0) (bitLenTerm (t.rename Fin.succ))
            (Γ := b₁ :: Γ) (Δ := Δ) (oLift.weaken (fun _ h => List.mem_cons_of_mem _ h))).2.castHeadR' hEqG).mono
            (by rw [hEqG])
        let dB : GStarBounded 1 (g₁ :: b₁ :: Γ) (b₂ :: Δ)
            (polyCost (pBody.eval M' + 2) (g₁ :: b₁ :: Γ) (b₂ :: Δ)) :=
          gStarB_exchangeL0 b₁ g₁ (hIH (bvConst Wy₁ y) (bvConst Wy₂ y)
            (bitVecAtom_bvConst Wy₁ y) (bitVecAtom_bvConst Wy₂ y)
            hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2 (Γ' := g₁ :: Γ) (Δ' := Δ)
            (oLift.weaken (fun _ h => List.mem_cons_of_mem _ h)))
        let dPair := gStarB_andL_poly2 g₁ b₁ (gStarB_andR_poly g₂ b₂ dG dB)
        let dMem := gStarB_qDisj_memR fs₂ y hylt2 ((dPair.castHeadR' hElem2.symm).mono (by rw [hElem2]))
        refine dMem.mono (polyCost_mono ?_ _ _)
        have hLen2 : fs₂.length = W₂ + 1 := by simp [fs₂]
        rw [hLen2]; omega
      · have hyGt : termWidth m₂ (t.subst σ) < y := Nat.lt_of_not_ge hy2
        have hyLt : y < 2 ^ Wy₁ := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hy1) (lt_two_pow_bitLen W₁)
        let b₁ := translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ
        let dContra := g1StarB_const_le_bitLen_contra env₁ env₂ hA₁ hA₂ t (t.subst σ) Wy₁ y hyLt hyGt
          ((termSubstPoly σ pσ (bitLenTerm t)).eval M +
            4500 * (termWidth m₂ (bitLenTerm (t.subst σ)) + termWidth m₁ (bitLenTerm t)) + 4500)
          (Γ := b₁ :: Γ) (Δ := qDisj fs₂ :: Δ)
          (fun B' e₁ e₂ hSub hDef₁ hDef₂ dB =>
            g0StarB_subst_bitLen_bwd env₁ env₂ hA₁ hA₂ hM₁ hM₂ t B' e₁ e₂
              hDef₁ hDef₂ (o.weaken (fun _ h => hSub _ (List.mem_cons_of_mem _ h))) dB)
        have hC := contraStep_bwd_le σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t y
        dsimp only at hC
        have hStep2 : (contraStepPoly σ pσ t).eval ((quantBoundPoly σ t).eval M) + 4 ≤
            pStep.eval M' := hStepLe.2
        exact (gStarB_andL_poly2 _ b₁ dContra).mono
          (polyCost_mono (by dsimp only [W₁, Wy₁] at hC ⊢; omega) _ _))
  refine dElim.mono (polyCost_mono ?_ _ _)
  have hLen1 : fs₁.length = W₁ + 1 := by simp [fs₁]
  have hW1 : W₁ ≤ M' := hQ.2.1
  let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul
    (pStep.add (PolyBound.const 10))).add (PolyBound.const 20)
  have hA1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) M'
  have hA2 := PolyBound.le_eval_add pStep (PolyBound.const 10) M'
  have hA3 := PolyBound.le_eval_add
    ((PolyBound.id.add (PolyBound.const 1)).mul (pStep.add (PolyBound.const 10)))
    (PolyBound.const 20) M'
  rw [PolyBound.eval_id, PolyBound.eval_const] at hA1
  rw [PolyBound.eval_const] at hA2
  rw [PolyBound.eval_mul, PolyBound.eval_const] at hA3
  have hProd := Nat.mul_le_mul (by omega : W₁ + 1 ≤ (PolyBound.id.add (PolyBound.const 1)).eval M')
    (by omega : pStep.eval M' + 3 ≤ (pStep.add (PolyBound.const 10)).eval M')
  have hComp : pInner.eval M' ≤ (pInner.comp (quantBoundPoly σ t)).eval M :=
    PolyBound.le_eval_comp pInner (quantBoundPoly σ t) M
  rw [hLen1]
  change (W₁ + 1) * (pStep.eval M' + 3) + 2 ≤ (pInner.comp (quantBoundPoly σ t)).eval M
  dsimp only [pInner] at hA3 hComp ⊢; omega

/-- Forward `.allSharp` case of `g1StarB_translate_subst_equiv`. -/
private def g1StarB_subst_allSharp_fwd {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) (ψ : BussForm (ctx₁ + 1)) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (hIH : ∀ {W₁' W₂' : Nat} (u₁ : BitVecQ W₁') (u₂ : BitVecQ W₂'),
      BitVecAtom u₁ → BitVecAtom u₂ →
      maxBitBound (consBounds W₁' m₁) ≤ (quantBoundPoly σ t).eval M →
      maxBitBound (consBounds W₂' m₂) ≤ (quantBoundPoly σ t).eval M →
      ∀ {Γ' Δ' : List QForm},
        SubstOracle (liftSubst σ) (liftSharpOraclePoly pσ)
          (consBounds W₁' m₁) (consBitVec u₁ env₁) (consBounds W₂' m₂) (consBitVec u₂ env₂)
          ((quantBoundPoly σ t).eval M) Γ' →
        GStarBounded 1
          (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
            (ψ.subst (liftSubst σ)) :: Γ')
          (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Δ')
          (polyCost ((substEquivPoly (liftSubst σ) (liftSharpOraclePoly pσ) ψ).eval
            ((quantBoundPoly σ t).eval M))
            (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
              (ψ.subst (liftSubst σ)) :: Γ')
            (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Δ'))) :
    GStarBounded 1 (translateBussFormPol true m₂ env₂ ((BussForm.allSharp t ψ).subst σ) :: Γ)
      (translateBussFormPol true m₁ env₁ (.allSharp t ψ) :: Δ)
      (polyCost ((substEquivPoly σ pσ (.allSharp t ψ)).eval M)
        (translateBussFormPol true m₂ env₂ ((BussForm.allSharp t ψ).subst σ) :: Γ)
        (translateBussFormPol true m₁ env₁ (.allSharp t ψ) :: Δ)) := by
  have hQ := quantBound_le σ hM₁ hM₂ t
  let M' := (quantBoundPoly σ t).eval M
  let W₁ := termWidth m₁ t; let Wy₁ := bitLen W₁
  let W₂ := termWidth m₂ (t.subst σ); let Wy₂ := bitLen W₂
  let pLift := liftSharpOraclePoly pσ
  let pGuard := (leSubstEquivPoly (liftSubst σ) pLift (.var 0)
    (bitLenTerm (t.rename Fin.succ))).add
    (sigma0bPolBridgePoly (liftSubst σ) (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))
  let pBody := substEquivPoly (liftSubst σ) pLift ψ
  let pStep := ((pGuard.add pBody).add (contraStepPoly σ pσ t)).add
    (((PolyBound.const 4).mul PolyBound.id).add (PolyBound.const 100))
  let fs₁ := (List.range (W₁ + 1)).map fun y =>
    QForm.imp
      (translateLePol false (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
        (.var 0) (bitLenTerm (t.rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ)
  let fs₂ := (List.range (W₂ + 1)).map fun y =>
    QForm.imp
      (translateLePol false (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
        (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
        (ψ.subst (liftSubst σ)))
  have hStepLe : pGuard.eval M' + pBody.eval M' + 4 * (W₂ + 1) + 50 ≤ pStep.eval M' ∧
      (contraStepPoly σ pσ t).eval M' + 4 ≤ pStep.eval M' := by
    have h1 := PolyBound.le_eval_add pGuard pBody M'
    have h2 := PolyBound.le_eval_add (pGuard.add pBody) (contraStepPoly σ pσ t) M'
    have h3 := PolyBound.le_eval_add ((PolyBound.const 4).mul PolyBound.id) (PolyBound.const 100) M'
    have h4 := PolyBound.le_eval_add ((pGuard.add pBody).add (contraStepPoly σ pσ t))
      (((PolyBound.const 4).mul PolyBound.id).add (PolyBound.const 100)) M'
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id, PolyBound.eval_const] at h3
    have hW2 : W₂ ≤ M' := hQ.2.2.1
    dsimp only [pStep]; omega
  let dIntro := gStarB_qConj_introR (r := 1) (Pstep := pStep.eval M') (Γ := qConj fs₂ :: Γ) (Δ := Δ)
    fs₁ (fun y hy => by
      have hy1 : y < W₁ + 1 := by simp only [fs₁, List.length_map, List.length_range] at hy; exact hy
      have hElem1 : fs₁[y] = QForm.imp
          (translateLePol false (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
            (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ) := by
        simp only [fs₁, List.getElem_map, List.getElem_range]
      rw [hElem1]
      let g₁Neg := translateLePol false (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
        (.var 0) (bitLenTerm (t.rename Fin.succ))
      let b₁ := translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ
      by_cases hy2 : y ≤ W₂
      · have hylt2 : y < fs₂.length := by simp only [fs₂, List.length_map, List.length_range]; omega
        have hElem2 : fs₂[y]'hylt2 = QForm.imp
            (translateLePol false (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
              (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))
            (translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
              (ψ.subst (liftSubst σ))) := by
          simp only [fs₂, List.getElem_map, List.getElem_range]
        let oLift := liftSharpOracle o Wy₁ Wy₂ y
          (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hy1) (lt_two_pow_bitLen W₁))
          (Nat.lt_of_le_of_lt hy2 (lt_two_pow_bitLen W₂))
          hQ.1 (Nat.le_trans (bitLen_le_self W₁) hQ.2.1)
          (Nat.le_trans (bitLen_le_self W₂) hQ.2.2.1)
        let g₂Neg := translateLePol false (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
          (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))
        let b₂ := translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
          (ψ.subst (liftSubst σ))
        have hEqNeg : translateBussFormPol false (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
            ((BussForm.le (.var 0) (bitLenTerm (t.rename Fin.succ))).subst (liftSubst σ)) = g₂Neg := by
          dsimp only [translateBussFormPol, BussForm.subst, g₂Neg]
          rw [bitLenTerm_subst_liftSubst_rename_succ]; rfl
        let dG := ((g1StarB_sigma0b_pol_bridge (σ := liftSubst σ)
          (consBitVec (bvConst Wy₁ y) env₁) (consBitVec (bvConst Wy₂ y) env₂)
          (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁)
          (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂)
          hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2 (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) rfl
          (P := (leSubstEquivPoly (liftSubst σ) pLift (.var 0) (bitLenTerm (t.rename Fin.succ))).eval M')
          (Γ := Γ) (Δ := b₁ :: Δ)
          (fun {Γ' Δ'} hS => (g1StarB_le_subst_equiv
            (consBitVec (bvConst Wy₁ y) env₁) (consBitVec (bvConst Wy₂ y) env₂)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂)
            hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2
            (.var 0) (bitLenTerm (t.rename Fin.succ)) (Γ := Γ') (Δ := Δ') (oLift.weaken hS)).1)
          (fun {Γ' Δ'} hS => (g1StarB_le_subst_equiv
            (consBitVec (bvConst Wy₁ y) env₁) (consBitVec (bvConst Wy₂ y) env₂)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂)
            hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2
            (.var 0) (bitLenTerm (t.rename Fin.succ)) (Γ := Γ') (Δ := Δ') (oLift.weaken hS)).2)).2.castHeadR'
            hEqNeg).mono (by rw [hEqNeg])
        let dB := hIH (bvConst Wy₁ y) (bvConst Wy₂ y)
          (bitVecAtom_bvConst Wy₁ y) (bitVecAtom_bvConst Wy₂ y)
          hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2 (Γ' := g₁Neg :: Γ) (Δ' := Δ)
          (oLift.weaken (fun _ h => List.mem_cons_of_mem _ h))
        let dImp := gStarB_impL_poly g₂Neg b₂ dG dB
        let dMem := gStarB_qConj_memL fs₂ y hylt2 ((dImp.castHeadL' hElem2.symm).mono (by rw [hElem2]))
        let dFin := gStarB_impR_poly2 g₁Neg b₁ (gStarB_exchangeL0 (qConj fs₂) g₁Neg dMem)
        refine dFin.mono (polyCost_mono ?_ _ _)
        have hLen2 : fs₂.length = W₂ + 1 := by simp [fs₂]
        have hGLe := PolyBound.le_eval_add
          (leSubstEquivPoly (liftSubst σ) pLift (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (sigma0bPolBridgePoly (liftSubst σ) (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))) M'
        rw [hLen2]; dsimp only [pGuard, pBody, pLift, M'] at hStepLe hGLe ⊢; omega
      · have hyGt : termWidth m₂ (t.subst σ) < y := Nat.lt_of_not_ge hy2
        have hyLt : y < 2 ^ Wy₁ := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hy1) (lt_two_pow_bitLen W₁)
        let g₁Pos := translateLePol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
          (.var 0) (bitLenTerm (t.rename Fin.succ))
        let dPol := (g1StarB_sigma0b_pol_equiv (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) rfl
          (consBitVec (bvConst Wy₁ y) env₁)
          (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁)
          hQ.2.2.2.2.2.1 (Γ := qConj fs₂ :: Γ) (Δ := b₁ :: Δ)).2
        let dContra := g1StarB_const_le_bitLen_contra env₁ env₂ hA₁ hA₂ t (t.subst σ) Wy₁ y hyLt hyGt
          ((termSubstPoly σ pσ (bitLenTerm t)).eval M +
            4500 * (termWidth m₂ (bitLenTerm (t.subst σ)) + termWidth m₁ (bitLenTerm t)) + 4500)
          (Γ := g₁Neg :: qConj fs₂ :: Γ) (Δ := b₁ :: Δ)
          (fun B' e₁ e₂ hSub hDef₁ hDef₂ dB =>
            g0StarB_subst_bitLen_bwd env₁ env₂ hA₁ hA₂ hM₁ hM₂ t B' e₁ e₂
              hDef₁ hDef₂ (o.weaken (fun _ h =>
                hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))) dB)
        let dCut := gStarB_cut_poly g₁Pos
          ((formSizePoly (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))).eval M')
          (isSigmaQ1_translateBussFormPol_atom _ _
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁)
            (φ := .le (.var 0) (bitLenTerm (t.rename Fin.succ))) rfl)
          (qSize_translateBussFormPol_atom true _ _
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁) hQ.2.2.2.2.2.1
            (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))
          dPol dContra
        have hC := contraStep_bwd_le σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t y
        dsimp only at hC
        have hStep2 : (contraStepPoly σ pσ t).eval ((quantBoundPoly σ t).eval M) + 4 ≤
            pStep.eval M' := hStepLe.2
        exact (gStarB_impR_poly2 g₁Neg b₁ dCut).mono
          (polyCost_mono (by dsimp only [W₁, Wy₁] at hC ⊢; dsimp only [M'] at hStep2 ⊢; omega) _ _))
  refine dIntro.mono (polyCost_mono ?_ _ _)
  have hLen1 : fs₁.length = W₁ + 1 := by simp [fs₁]
  have hW1 : W₁ ≤ M' := hQ.2.1
  let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul
    (pStep.add (PolyBound.const 10))).add (PolyBound.const 20)
  have hA1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) M'
  have hA2 := PolyBound.le_eval_add pStep (PolyBound.const 10) M'
  have hA3 := PolyBound.le_eval_add
    ((PolyBound.id.add (PolyBound.const 1)).mul (pStep.add (PolyBound.const 10)))
    (PolyBound.const 20) M'
  rw [PolyBound.eval_id, PolyBound.eval_const] at hA1
  rw [PolyBound.eval_const] at hA2
  rw [PolyBound.eval_mul, PolyBound.eval_const] at hA3
  have hProd := Nat.mul_le_mul (by omega : W₁ + 1 ≤ (PolyBound.id.add (PolyBound.const 1)).eval M')
    (by omega : pStep.eval M' + 3 ≤ (pStep.add (PolyBound.const 10)).eval M')
  have hComp : pInner.eval M' ≤ (pInner.comp (quantBoundPoly σ t)).eval M :=
    PolyBound.le_eval_comp pInner (quantBoundPoly σ t) M
  rw [hLen1]
  change (W₁ + 1) * (pStep.eval M' + 3) + 2 ≤ (pInner.comp (quantBoundPoly σ t)).eval M
  dsimp only [pInner] at hA3 hComp ⊢; omega

/-- Backward `.allSharp` case of `g1StarB_translate_subst_equiv`. -/
private def g1StarB_subst_allSharp_bwd {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) (ψ : BussForm (ctx₁ + 1)) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (hIH : ∀ {W₁' W₂' : Nat} (u₁ : BitVecQ W₁') (u₂ : BitVecQ W₂'),
      BitVecAtom u₁ → BitVecAtom u₂ →
      maxBitBound (consBounds W₁' m₁) ≤ (quantBoundPoly σ t).eval M →
      maxBitBound (consBounds W₂' m₂) ≤ (quantBoundPoly σ t).eval M →
      ∀ {Γ' Δ' : List QForm},
        SubstOracle (liftSubst σ) (liftSharpOraclePoly pσ)
          (consBounds W₁' m₁) (consBitVec u₁ env₁) (consBounds W₂' m₂) (consBitVec u₂ env₂)
          ((quantBoundPoly σ t).eval M) Γ' →
        GStarBounded 1
          (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Γ')
          (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
            (ψ.subst (liftSubst σ)) :: Δ')
          (polyCost ((substEquivPoly (liftSubst σ) (liftSharpOraclePoly pσ) ψ).eval
            ((quantBoundPoly σ t).eval M))
            (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Γ')
            (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
              (ψ.subst (liftSubst σ)) :: Δ'))) :
    GStarBounded 1 (translateBussFormPol true m₁ env₁ (.allSharp t ψ) :: Γ)
      (translateBussFormPol true m₂ env₂ ((BussForm.allSharp t ψ).subst σ) :: Δ)
      (polyCost ((substEquivPoly σ pσ (.allSharp t ψ)).eval M)
        (translateBussFormPol true m₁ env₁ (.allSharp t ψ) :: Γ)
        (translateBussFormPol true m₂ env₂ ((BussForm.allSharp t ψ).subst σ) :: Δ)) := by
  have hQ := quantBound_le σ hM₁ hM₂ t
  let M' := (quantBoundPoly σ t).eval M
  let W₁ := termWidth m₁ t; let Wy₁ := bitLen W₁
  let W₂ := termWidth m₂ (t.subst σ); let Wy₂ := bitLen W₂
  let pLift := liftSharpOraclePoly pσ
  let pGuard := (leSubstEquivPoly (liftSubst σ) pLift (.var 0)
    (bitLenTerm (t.rename Fin.succ))).add
    (sigma0bPolBridgePoly (liftSubst σ) (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))
  let pBody := substEquivPoly (liftSubst σ) pLift ψ
  let pStep := ((pGuard.add pBody).add (contraStepPoly σ pσ t)).add
    (((PolyBound.const 4).mul PolyBound.id).add (PolyBound.const 100))
  let fs₁ := (List.range (W₁ + 1)).map fun y =>
    QForm.imp
      (translateLePol false (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
        (.var 0) (bitLenTerm (t.rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ)
  let fs₂ := (List.range (W₂ + 1)).map fun y =>
    QForm.imp
      (translateLePol false (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
        (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))
      (translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
        (ψ.subst (liftSubst σ)))
  have hStepLe : pGuard.eval M' + pBody.eval M' + 4 * (W₁ + 1) + 50 ≤ pStep.eval M' ∧
      (contraStepPoly σ pσ t).eval M' + 4 ≤ pStep.eval M' := by
    have h1 := PolyBound.le_eval_add pGuard pBody M'
    have h2 := PolyBound.le_eval_add (pGuard.add pBody) (contraStepPoly σ pσ t) M'
    have h3 := PolyBound.le_eval_add ((PolyBound.const 4).mul PolyBound.id) (PolyBound.const 100) M'
    have h4 := PolyBound.le_eval_add ((pGuard.add pBody).add (contraStepPoly σ pσ t))
      (((PolyBound.const 4).mul PolyBound.id).add (PolyBound.const 100)) M'
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id, PolyBound.eval_const] at h3
    have hW1 : W₁ ≤ M' := hQ.2.1
    dsimp only [pStep]; omega
  let dIntro := gStarB_qConj_introR (r := 1) (Pstep := pStep.eval M') (Γ := qConj fs₁ :: Γ) (Δ := Δ)
    fs₂ (fun y hy => by
      have hy2 : y < W₂ + 1 := by simp only [fs₂, List.length_map, List.length_range] at hy; exact hy
      have hElem2 : fs₂[y] = QForm.imp
          (translateLePol false (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
            (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))
          (translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
            (ψ.subst (liftSubst σ))) := by
        simp only [fs₂, List.getElem_map, List.getElem_range]
      rw [hElem2]
      let g₂Neg := translateLePol false (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
        (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))
      let b₂ := translateBussFormPol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
        (ψ.subst (liftSubst σ))
      by_cases hy1 : y ≤ W₁
      · have hylt1 : y < fs₁.length := by simp only [fs₁, List.length_map, List.length_range]; omega
        have hElem1 : fs₁[y]'hylt1 = QForm.imp
            (translateLePol false (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
              (.var 0) (bitLenTerm (t.rename Fin.succ)))
            (translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ) := by
          simp only [fs₁, List.getElem_map, List.getElem_range]
        let oLift := liftSharpOracle o Wy₁ Wy₂ y
          (Nat.lt_of_le_of_lt hy1 (lt_two_pow_bitLen W₁))
          (Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hy2) (lt_two_pow_bitLen W₂))
          hQ.1 (Nat.le_trans (bitLen_le_self W₁) hQ.2.1)
          (Nat.le_trans (bitLen_le_self W₂) hQ.2.2.1)
        let g₁Neg := translateLePol false (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁)
          (.var 0) (bitLenTerm (t.rename Fin.succ))
        let b₁ := translateBussFormPol true (consBounds Wy₁ m₁) (consBitVec (bvConst Wy₁ y) env₁) ψ
        have hEqNeg : translateBussFormPol false (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
            ((BussForm.le (.var 0) (bitLenTerm (t.rename Fin.succ))).subst (liftSubst σ)) = g₂Neg := by
          dsimp only [translateBussFormPol, BussForm.subst, g₂Neg]
          rw [bitLenTerm_subst_liftSubst_rename_succ]; rfl
        let dG := ((g1StarB_sigma0b_pol_bridge (σ := liftSubst σ)
          (consBitVec (bvConst Wy₁ y) env₁) (consBitVec (bvConst Wy₂ y) env₂)
          (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁)
          (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂)
          hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2 (.le (.var 0) (bitLenTerm (t.rename Fin.succ))) rfl
          (P := (leSubstEquivPoly (liftSubst σ) pLift (.var 0) (bitLenTerm (t.rename Fin.succ))).eval M')
          (Γ := Γ) (Δ := b₂ :: Δ)
          (fun {Γ' Δ'} hS => (g1StarB_le_subst_equiv
            (consBitVec (bvConst Wy₁ y) env₁) (consBitVec (bvConst Wy₂ y) env₂)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂)
            hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2
            (.var 0) (bitLenTerm (t.rename Fin.succ)) (Γ := Γ') (Δ := Δ') (oLift.weaken hS)).1)
          (fun {Γ' Δ'} hS => (g1StarB_le_subst_equiv
            (consBitVec (bvConst Wy₁ y) env₁) (consBitVec (bvConst Wy₂ y) env₂)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₁ y) hA₁)
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂)
            hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2
            (.var 0) (bitLenTerm (t.rename Fin.succ)) (Γ := Γ') (Δ := Δ') (oLift.weaken hS)).2)).1.castHeadL'
            hEqNeg).mono (by rw [hEqNeg])
        let dB := hIH (bvConst Wy₁ y) (bvConst Wy₂ y)
          (bitVecAtom_bvConst Wy₁ y) (bitVecAtom_bvConst Wy₂ y)
          hQ.2.2.2.2.2.1 hQ.2.2.2.2.2.2 (Γ' := g₂Neg :: Γ) (Δ' := Δ)
          (oLift.weaken (fun _ h => List.mem_cons_of_mem _ h))
        let dImp := gStarB_impL_poly g₁Neg b₁ dG dB
        let dMem := gStarB_qConj_memL fs₁ y hylt1 ((dImp.castHeadL' hElem1.symm).mono (by rw [hElem1]))
        let dFin := gStarB_impR_poly2 g₂Neg b₂ (gStarB_exchangeL0 (qConj fs₁) g₂Neg dMem)
        refine dFin.mono (polyCost_mono ?_ _ _)
        have hLen1 : fs₁.length = W₁ + 1 := by simp [fs₁]
        have hGLe := PolyBound.le_eval_add
          (leSubstEquivPoly (liftSubst σ) pLift (.var 0) (bitLenTerm (t.rename Fin.succ)))
          (sigma0bPolBridgePoly (liftSubst σ) (.le (.var 0) (bitLenTerm (t.rename Fin.succ)))) M'
        rw [hLen1]; dsimp only [pGuard, pBody, pLift, M'] at hStepLe hGLe ⊢; omega
      · have hyGt : termWidth m₁ t < y := Nat.lt_of_not_ge hy1
        have hyLt : y < 2 ^ Wy₂ := Nat.lt_of_le_of_lt (Nat.le_of_lt_succ hy2) (lt_two_pow_bitLen W₂)
        let g₂Pos := translateLePol true (consBounds Wy₂ m₂) (consBitVec (bvConst Wy₂ y) env₂)
          (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))
        let dPol := (g1StarB_sigma0b_pol_equiv
          (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))) rfl
          (consBitVec (bvConst Wy₂ y) env₂)
          (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂)
          hQ.2.2.2.2.2.2 (Γ := qConj fs₁ :: Γ) (Δ := b₂ :: Δ)).2
        let dContra := g1StarB_const_le_bitLen_contra env₂ env₁ hA₂ hA₁ (t.subst σ) t Wy₂ y hyLt hyGt
          ((termSubstPoly σ pσ (bitLenTerm t)).eval M)
          (Γ := g₂Neg :: qConj fs₁ :: Γ) (Δ := b₂ :: Δ)
          (fun B' e₁ e₂ hSub hDef₁ hDef₂ dB =>
            g0StarB_subst_bitLen_fwd env₁ env₂ hA₁ hA₂ hM₁ hM₂ t B' e₁ e₂
              hDef₁ hDef₂ (o.weaken (fun _ h =>
                hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))) dB)
        let dCut := gStarB_cut_poly g₂Pos
          ((formSizePoly (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ)))).eval M')
          (isSigmaQ1_translateBussFormPol_atom _ _
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂)
            (φ := .le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))) rfl)
          (qSize_translateBussFormPol_atom true _ _
            (bitVecAtom_consBitVec (bitVecAtom_bvConst Wy₂ y) hA₂) hQ.2.2.2.2.2.2
            (.le (.var 0) (bitLenTerm ((t.subst σ).rename Fin.succ))))
          dPol dContra
        have hC := contraStep_fwd_le σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t y
        dsimp only at hC
        have hStep2 : (contraStepPoly σ pσ t).eval ((quantBoundPoly σ t).eval M) + 4 ≤
            pStep.eval M' := hStepLe.2
        exact (gStarB_impR_poly2 g₂Neg b₂ dCut).mono
          (polyCost_mono (by dsimp only [W₂, Wy₂] at hC ⊢; dsimp only [M'] at hStep2 ⊢; omega) _ _))
  refine dIntro.mono (polyCost_mono ?_ _ _)
  have hLen2 : fs₂.length = W₂ + 1 := by simp [fs₂]
  have hW2 : W₂ ≤ M' := hQ.2.2.1
  let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul
    (pStep.add (PolyBound.const 10))).add (PolyBound.const 20)
  have hA1 := PolyBound.le_eval_add PolyBound.id (PolyBound.const 1) M'
  have hA2 := PolyBound.le_eval_add pStep (PolyBound.const 10) M'
  have hA3 := PolyBound.le_eval_add
    ((PolyBound.id.add (PolyBound.const 1)).mul (pStep.add (PolyBound.const 10)))
    (PolyBound.const 20) M'
  rw [PolyBound.eval_id, PolyBound.eval_const] at hA1
  rw [PolyBound.eval_const] at hA2
  rw [PolyBound.eval_mul, PolyBound.eval_const] at hA3
  have hProd := Nat.mul_le_mul (by omega : W₂ + 1 ≤ (PolyBound.id.add (PolyBound.const 1)).eval M')
    (by omega : pStep.eval M' + 3 ≤ (pStep.add (PolyBound.const 10)).eval M')
  have hComp : pInner.eval M' ≤ (pInner.comp (quantBoundPoly σ t)).eval M :=
    PolyBound.le_eval_comp pInner (quantBoundPoly σ t) M
  rw [hLen2]
  change (W₂ + 1) * (pStep.eval M' + 3) + 2 ≤ (pInner.comp (quantBoundPoly σ t)).eval M
  dsimp only [pInner] at hA3 hComp ⊢; omega

/-- Forward `.exB` case of `g1StarB_translate_subst_equiv`. -/
private def g1StarB_subst_exB_fwd {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) (ψ : BussForm (ctx₁ + 1)) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (hIH : ∀ {W₁' W₂' : Nat} (u₁ : BitVecQ W₁') (u₂ : BitVecQ W₂'),
      BitVecAtom u₁ → BitVecAtom u₂ →
      maxBitBound (consBounds W₁' m₁) ≤ (quantBoundPoly σ t).eval M →
      maxBitBound (consBounds W₂' m₂) ≤ (quantBoundPoly σ t).eval M →
      ∀ {Γ' Δ' : List QForm},
        SubstOracle (liftSubst σ) (liftExBOraclePoly pσ)
          (consBounds W₁' m₁) (consBitVec u₁ env₁) (consBounds W₂' m₂) (consBitVec u₂ env₂)
          ((quantBoundPoly σ t).eval M) Γ' →
        GStarBounded 1
          (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
            (ψ.subst (liftSubst σ)) :: Γ')
          (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Δ')
          (polyCost ((substEquivPoly (liftSubst σ) (liftExBOraclePoly pσ) ψ).eval
            ((quantBoundPoly σ t).eval M))
            (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
              (ψ.subst (liftSubst σ)) :: Γ')
            (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Δ'))) :
    GStarBounded 1 (translateBussFormPol true m₂ env₂ ((BussForm.exB t ψ).subst σ) :: Γ)
      (translateBussFormPol true m₁ env₁ (.exB t ψ) :: Δ)
      (polyCost ((substEquivPoly σ pσ (.exB t ψ)).eval M)
        (translateBussFormPol true m₂ env₂ ((BussForm.exB t ψ).subst σ) :: Γ)
        (translateBussFormPol true m₁ env₁ (.exB t ψ) :: Δ)) := by
  have hQ := quantBound_le σ hM₁ hM₂ t
  let M' := (quantBoundPoly σ t).eval M
  let W₁ := termWidth m₁ t
  let W₂ := termWidth m₂ (t.subst σ)
  let pLift := liftExBOraclePoly pσ
  let pGuard := leSubstEquivPoly (liftSubst σ) pLift (.var 0) (t.rename Fin.succ)
  let pBody := substEquivPoly (liftSubst σ) pLift ψ
  let pCont := (((PolyBound.const 2).mul (pGuard.add pBody)).add PolyBound.id).add
    (PolyBound.const 200)
  let pInner := (((PolyBound.const 2).mul (pCont.add (exBWrapPoly σ pσ t))).add
    PolyBound.id).add (PolyBound.const 150)
  let ΔR := translateBussFormPol true m₁ env₁ (.exB t ψ) :: Δ
  let dUnp := g1StarB_unpackExBL env₂ hA₂ (t.subst σ) (ψ.subst (liftSubst σ)) (Γ := Γ) (Δ := ΔR)
    (PCont := 2 * (pCont.eval M' + (exBWrapPoly σ pσ t).eval M') + 60) (by
      let bNew := Nat.max (envMaxFVar m₂ env₂) (Nat.max (listMaxFVar Γ) (listMaxFVar ΔR))
      let u₂ := bvFVars bNew W₂
      have hu₂ : BitVecAtom u₂ := bitVecAtom_bvFVars bNew W₂
      let guard₂ := translateLePol true (consBounds W₂ m₂) (consBitVec u₂ env₂)
        (.var 0) ((t.subst σ).rename Fin.succ)
      let body₂ := translateBussFormPol true (consBounds W₂ m₂) (consBitVec u₂ env₂)
        (ψ.subst (liftSubst σ))
      let dTrunc := g1StarB_le_trunc_context env₁ env₂ hA₁ hA₂ u₂ hu₂ (t.subst σ) t
        ((termSubstPoly σ pσ t).eval M) (pCont.eval M') (Γ := guard₂ :: body₂ :: Γ) (Δ := ΔR)
        (fun B' e₂ e₁ hSub hDef₂ hDef₁ dB =>
          g0StarB_subst_term_bvEq t env₁ env₂ hA₁ hA₂ hM₁ hM₂ e₂ e₁ B' hDef₂ hDef₁
            (o.weaken (fun _ h => hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))) dB)
        (fun {Γ'} hSub hTrunc => by
          let u₁ := truncBitVec u₂ W₁
          have hu₁ : BitVecAtom u₁ := bitVecAtom_truncBitVec hu₂ W₁
          let oLift := (o.weaken (fun _ h =>
            hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))).lift (pNew := truncOraclePoly)
            hu₁ hu₂ hQ.1 hQ.2.1 hQ.2.2.1 (fun {Γ'' Δ''} B'' hS dB => by
              refine (hTrunc B'' hS dB).mono (Nat.add_le_add_left (polyCost_mono ?_ Γ'' Δ'') B'')
              have hS3 : 3 + W₂ + W₂ + W₁ ≤ 3 * (M' + 1) := by have := hQ.2.1; have := hQ.2.2.1; omega
              have hSq : (3 + W₂ + W₂ + W₁) * (3 + W₂ + W₂ + W₁) ≤ 9 * ((M' + 1) * (M' + 1)) := by
                have hm := Nat.mul_le_mul hS3 hS3
                have hRe : 3 * (M' + 1) * (3 * (M' + 1)) = 9 * ((M' + 1) * (M' + 1)) := by
                  rw [Nat.mul_assoc 3, Nat.mul_left_comm (M' + 1) 3, ← Nat.mul_assoc 3 3]
                rwa [hRe] at hm
              have hTr := PolyBound.le_eval_add
                ((PolyBound.const 1000000).mul (PolyBound.id.mul PolyBound.id))
                (PolyBound.const 1000000) M'
              rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_const,
                PolyBound.eval_id] at hTr
              have hm2 := Nat.mul_le_mul_left 60000 hSq
              have hRe2 : 60000 * (9 * ((M' + 1) * (M' + 1))) = 540000 * ((M' + 1) * (M' + 1)) := by
                rw [← Nat.mul_assoc]
              rw [hRe2] at hm2
              have hM3 : 540000 * ((M' + 1) * (M' + 1)) ≤
                  (1000000 + 1) * ((M' + 1) * (M' + 1)) :=
                Nat.mul_le_mul_right _ (by decide)
              dsimp only [W₁, W₂, M'] at hm2 hM3 ⊢
              dsimp only [M'] at hTr
              dsimp only [truncOraclePoly]
              omega)
          have hEqG : translateLePol true (consBounds W₂ m₂) (consBitVec u₂ env₂)
              ((PV1Term.var 0).subst (liftSubst σ)) ((t.rename Fin.succ).subst (liftSubst σ)) = guard₂ := by
            dsimp only [guard₂]; rw [PV1Term.subst_liftSubst_rename_succ]; rfl
          let dG := gStarB_absorbHeadL (hSub _ List.mem_cons_self)
            (((g1StarB_le_subst_equiv (consBitVec u₁ env₁) (consBitVec u₂ env₂)
              (bitVecAtom_consBitVec hu₁ hA₁) (bitVecAtom_consBitVec hu₂ hA₂)
              hQ.2.2.2.1 hQ.2.2.2.2.1 (.var 0) (t.rename Fin.succ)
              (Γ := Γ') (Δ := Δ) oLift).1.castHeadL' hEqG).mono (by rw [hEqG]))
          let dB := gStarB_absorbHeadL (hSub _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (hIH u₁ u₂ hu₁ hu₂ hQ.2.2.2.1 hQ.2.2.2.2.1 (Γ' := Γ') (Δ' := Δ) oLift)
          let dPack := g1StarB_packExBR env₁ hA₁ t ψ u₁ hu₁ dG dB
          refine dPack.mono (polyCost_mono ?_ Γ' ΔR)
          have h1 := PolyBound.le_eval_add pGuard pBody M'
          have h2 := PolyBound.le_eval_add ((PolyBound.const 2).mul (pGuard.add pBody)) PolyBound.id M'
          have h3 := PolyBound.le_eval_add
            (((PolyBound.const 2).mul (pGuard.add pBody)).add PolyBound.id) (PolyBound.const 200) M'
          rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at h2
          rw [PolyBound.eval_const] at h3
          have hW1 : W₁ ≤ M' := hQ.2.1
          dsimp only [pCont, pGuard, pBody, pLift, liftExBOraclePoly, W₁, M'] at h1 h2 h3 hW1 ⊢
          omega)
      have hWr := exBWrap_fwd_le σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t u₂ hu₂
      dsimp only at hWr
      let dT1 : GStarBounded 1 (guard₂ :: guard₂ :: body₂ :: Γ) ΔR
          (polyCost (pCont.eval M' + (exBWrapPoly σ pσ t).eval M')
            (guard₂ :: guard₂ :: body₂ :: Γ) ΔR) :=
        dTrunc.mono (polyCost_mono (by dsimp only [W₁, W₂, M'] at hWr ⊢; omega) _ _)
      exact (gStarB_absorbHeadL List.mem_cons_self dT1).mono
        (polyCost_mono (by omega) _ _))
  refine dUnp.mono (polyCost_mono ?_ _ _)
  have hW2 : W₂ ≤ M' := hQ.2.2.1
  have h1 := PolyBound.le_eval_add pCont (exBWrapPoly σ pσ t) M'
  have h2 := PolyBound.le_eval_add ((PolyBound.const 2).mul (pCont.add (exBWrapPoly σ pσ t)))
    PolyBound.id M'
  have h3 := PolyBound.le_eval_add
    (((PolyBound.const 2).mul (pCont.add (exBWrapPoly σ pσ t))).add PolyBound.id)
    (PolyBound.const 150) M'
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at h2
  rw [PolyBound.eval_const] at h3
  have hComp : pInner.eval M' ≤ (pInner.comp (quantBoundPoly σ t)).eval M :=
    PolyBound.le_eval_comp pInner (quantBoundPoly σ t) M
  change 2 * (pCont.eval M' + (exBWrapPoly σ pσ t).eval M') + 60 + W₂ + 8 ≤
    (pInner.comp (quantBoundPoly σ t)).eval M
  dsimp only [pInner] at h3 hComp ⊢; omega

/-- Backward `.exB` case of `g1StarB_translate_subst_equiv`. -/
private def g1StarB_subst_exB_bwd {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t : PV1Term false ctx₁) (ψ : BussForm (ctx₁ + 1)) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (hIH : ∀ {W₁' W₂' : Nat} (u₁ : BitVecQ W₁') (u₂ : BitVecQ W₂'),
      BitVecAtom u₁ → BitVecAtom u₂ →
      maxBitBound (consBounds W₁' m₁) ≤ (quantBoundPoly σ t).eval M →
      maxBitBound (consBounds W₂' m₂) ≤ (quantBoundPoly σ t).eval M →
      ∀ {Γ' Δ' : List QForm},
        SubstOracle (liftSubst σ) (liftExBOraclePoly pσ)
          (consBounds W₁' m₁) (consBitVec u₁ env₁) (consBounds W₂' m₂) (consBitVec u₂ env₂)
          ((quantBoundPoly σ t).eval M) Γ' →
        GStarBounded 1
          (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Γ')
          (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
            (ψ.subst (liftSubst σ)) :: Δ')
          (polyCost ((substEquivPoly (liftSubst σ) (liftExBOraclePoly pσ) ψ).eval
            ((quantBoundPoly σ t).eval M))
            (translateBussFormPol true (consBounds W₁' m₁) (consBitVec u₁ env₁) ψ :: Γ')
            (translateBussFormPol true (consBounds W₂' m₂) (consBitVec u₂ env₂)
              (ψ.subst (liftSubst σ)) :: Δ'))) :
    GStarBounded 1 (translateBussFormPol true m₁ env₁ (.exB t ψ) :: Γ)
      (translateBussFormPol true m₂ env₂ ((BussForm.exB t ψ).subst σ) :: Δ)
      (polyCost ((substEquivPoly σ pσ (.exB t ψ)).eval M)
        (translateBussFormPol true m₁ env₁ (.exB t ψ) :: Γ)
        (translateBussFormPol true m₂ env₂ ((BussForm.exB t ψ).subst σ) :: Δ)) := by
  have hQ := quantBound_le σ hM₁ hM₂ t
  let M' := (quantBoundPoly σ t).eval M
  let W₁ := termWidth m₁ t
  let W₂ := termWidth m₂ (t.subst σ)
  let pLift := liftExBOraclePoly pσ
  let pGuard := leSubstEquivPoly (liftSubst σ) pLift (.var 0) (t.rename Fin.succ)
  let pBody := substEquivPoly (liftSubst σ) pLift ψ
  let pCont := (((PolyBound.const 2).mul (pGuard.add pBody)).add PolyBound.id).add
    (PolyBound.const 200)
  let pInner := (((PolyBound.const 2).mul (pCont.add (exBWrapPoly σ pσ t))).add
    PolyBound.id).add (PolyBound.const 150)
  let ΔR := translateBussFormPol true m₂ env₂ ((BussForm.exB t ψ).subst σ) :: Δ
  let dUnp := g1StarB_unpackExBL env₁ hA₁ t ψ (Γ := Γ) (Δ := ΔR)
    (PCont := 2 * (pCont.eval M' + (exBWrapPoly σ pσ t).eval M') + 60) (by
      let bNew := Nat.max (envMaxFVar m₁ env₁) (Nat.max (listMaxFVar Γ) (listMaxFVar ΔR))
      let u₁ := bvFVars bNew W₁
      have hu₁ : BitVecAtom u₁ := bitVecAtom_bvFVars bNew W₁
      let guard₁ := translateLePol true (consBounds W₁ m₁) (consBitVec u₁ env₁)
        (.var 0) (t.rename Fin.succ)
      let body₁ := translateBussFormPol true (consBounds W₁ m₁) (consBitVec u₁ env₁) ψ
      let dTrunc := g1StarB_le_trunc_context env₂ env₁ hA₂ hA₁ u₁ hu₁ t (t.subst σ)
        ((termSubstPoly σ pσ t).eval M + 4500 * (W₂ + W₁) + 4500)
        (pCont.eval M') (Γ := guard₁ :: body₁ :: Γ) (Δ := ΔR)
        (fun B' e₁ e₂ hSub hDef₁ hDef₂ dB =>
          (g0StarB_bvEq_oracle_symm (bitVecAtom_circuitBitVec _ _) (bitVecAtom_circuitBitVec _ _)
            (fun B0 dC => g0StarB_subst_term_bvEq t env₁ env₂ hA₁ hA₂ hM₁ hM₂ e₂ e₁ B0 hDef₂ hDef₁
              (o.weaken (fun _ h => hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))) dC)
            dB).mono (Nat.add_le_add_left (polyCost_mono (by
              have hM : Nat.max W₂ W₁ ≤ W₂ + W₁ := Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_add_left _ _⟩
              dsimp only [W₁, W₂] at hM ⊢; omega) _ _) B'))
        (fun {Γ'} hSub hTrunc => by
          let u₂ := truncBitVec u₁ W₂
          have hu₂ : BitVecAtom u₂ := bitVecAtom_truncBitVec hu₁ W₂
          let oLift := (o.weaken (fun _ h =>
            hSub _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)))).lift (pNew := truncOraclePoly)
            hu₁ hu₂ hQ.1 hQ.2.1 hQ.2.2.1 (fun {Γ'' Δ''} B'' hS dB => by
              refine (g0StarB_bvEq_oracle_symm hu₁ hu₂ (fun B' dC => hTrunc B' hS dC) dB).mono
                (Nat.add_le_add_left (polyCost_mono ?_ Γ'' Δ'') B'')
              have hS3 : 3 + W₁ + W₁ + W₂ ≤ 3 * (M' + 1) := by have := hQ.2.1; have := hQ.2.2.1; omega
              have hSq : (3 + W₁ + W₁ + W₂) * (3 + W₁ + W₁ + W₂) ≤ 9 * ((M' + 1) * (M' + 1)) := by
                have hm := Nat.mul_le_mul hS3 hS3
                have hRe : 3 * (M' + 1) * (3 * (M' + 1)) = 9 * ((M' + 1) * (M' + 1)) := by
                  rw [Nat.mul_assoc 3, Nat.mul_left_comm (M' + 1) 3, ← Nat.mul_assoc 3 3]
                rwa [hRe] at hm
              have hMax : Nat.max W₁ W₂ ≤ M' + 1 :=
                Nat.max_le.mpr ⟨Nat.le_trans hQ.2.1 (Nat.le_succ _),
                  Nat.le_trans hQ.2.2.1 (Nat.le_succ _)⟩
              have hMaxSq : Nat.max W₁ W₂ ≤ (M' + 1) * (M' + 1) :=
                Nat.le_trans hMax (Nat.le_mul_of_pos_right (M' + 1) (Nat.succ_pos M'))
              have hTr := PolyBound.le_eval_add
                ((PolyBound.const 1000000).mul (PolyBound.id.mul PolyBound.id))
                (PolyBound.const 1000000) M'
              rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_const,
                PolyBound.eval_id] at hTr
              have hm2 := Nat.mul_le_mul_left 60000 hSq
              have hRe2 : 60000 * (9 * ((M' + 1) * (M' + 1))) = 540000 * ((M' + 1) * (M' + 1)) := by
                rw [← Nat.mul_assoc]
              rw [hRe2] at hm2
              have hM3 : 540000 * ((M' + 1) * (M' + 1)) + 1500 * Nat.max W₁ W₂ ≤
                  (1000000 + 1) * ((M' + 1) * (M' + 1)) := by
                have h15 := Nat.mul_le_mul_left 1500 hMaxSq
                have hSum : 540000 * ((M' + 1) * (M' + 1)) + 1500 * ((M' + 1) * (M' + 1)) =
                    541500 * ((M' + 1) * (M' + 1)) := (Nat.add_mul _ _ _).symm
                have hLe := Nat.mul_le_mul_right ((M' + 1) * (M' + 1)) (by decide : 541500 ≤ 1000001)
                omega
              dsimp only [W₁, W₂, M'] at hm2 hM3 ⊢
              dsimp only [M'] at hTr
              dsimp only [truncOraclePoly]
              omega)
          have hEqG : translateLePol true (consBounds W₂ m₂) (consBitVec u₂ env₂)
              ((PV1Term.var 0).subst (liftSubst σ)) ((t.rename Fin.succ).subst (liftSubst σ)) =
              translateLePol true (consBounds W₂ m₂) (consBitVec u₂ env₂)
                (.var 0) ((t.subst σ).rename Fin.succ) := by
            rw [PV1Term.subst_liftSubst_rename_succ]; rfl
          let dG := gStarB_absorbHeadL (hSub _ List.mem_cons_self)
            (((g1StarB_le_subst_equiv (consBitVec u₁ env₁) (consBitVec u₂ env₂)
              (bitVecAtom_consBitVec hu₁ hA₁) (bitVecAtom_consBitVec hu₂ hA₂)
              hQ.2.2.2.1 hQ.2.2.2.2.1 (.var 0) (t.rename Fin.succ)
              (Γ := Γ') (Δ := Δ) oLift).2.castHeadR' hEqG).mono (by rw [hEqG]))
          let dB := gStarB_absorbHeadL (hSub _ (List.mem_cons_of_mem _ List.mem_cons_self))
            (hIH u₁ u₂ hu₁ hu₂ hQ.2.2.2.1 hQ.2.2.2.2.1 (Γ' := Γ') (Δ' := Δ) oLift)
          let dPack := g1StarB_packExBR env₂ hA₂ (t.subst σ) (ψ.subst (liftSubst σ)) u₂ hu₂ dG dB
          refine dPack.mono (polyCost_mono ?_ Γ' ΔR)
          have h1 := PolyBound.le_eval_add pGuard pBody M'
          have h2 := PolyBound.le_eval_add ((PolyBound.const 2).mul (pGuard.add pBody)) PolyBound.id M'
          have h3 := PolyBound.le_eval_add
            (((PolyBound.const 2).mul (pGuard.add pBody)).add PolyBound.id) (PolyBound.const 200) M'
          rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at h2
          rw [PolyBound.eval_const] at h3
          have hW2 : W₂ ≤ M' := hQ.2.2.1
          dsimp only [pCont, pGuard, pBody, pLift, liftExBOraclePoly, W₂, M'] at h1 h2 h3 hW2 ⊢
          omega)
      have hWr := exBWrap_bwd_le σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t u₁ hu₁
      dsimp only at hWr
      let dT1 : GStarBounded 1 (guard₁ :: guard₁ :: body₁ :: Γ) ΔR
          (polyCost (pCont.eval M' + (exBWrapPoly σ pσ t).eval M')
            (guard₁ :: guard₁ :: body₁ :: Γ) ΔR) :=
        dTrunc.mono (polyCost_mono (by
          simpa only [Nat.add_assoc] using Nat.add_le_add_left hWr (pCont.eval M')) _ _)
      exact (gStarB_absorbHeadL List.mem_cons_self dT1).mono
        (polyCost_mono (by omega) _ _))
  refine dUnp.mono (polyCost_mono ?_ _ _)
  have hW1 : W₁ ≤ M' := hQ.2.1
  have h1 := PolyBound.le_eval_add pCont (exBWrapPoly σ pσ t) M'
  have h2 := PolyBound.le_eval_add ((PolyBound.const 2).mul (pCont.add (exBWrapPoly σ pσ t)))
    PolyBound.id M'
  have h3 := PolyBound.le_eval_add
    (((PolyBound.const 2).mul (pCont.add (exBWrapPoly σ pσ t))).add PolyBound.id)
    (PolyBound.const 150) M'
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at h2
  rw [PolyBound.eval_const] at h3
  have hComp : pInner.eval M' ≤ (pInner.comp (quantBoundPoly σ t)).eval M :=
    PolyBound.le_eval_comp pInner (quantBoundPoly σ t) M
  change 2 * (pCont.eval M' + (exBWrapPoly σ pσ t).eval M') + 60 + W₁ + 8 ≤
    (pInner.comp (quantBoundPoly σ t)).eval M
  dsimp only [pInner] at h3 hComp ⊢; omega

/-- **Unified `Σ^b_1` Substitution Congruence in `G_1^*` (`g1StarB_translate_subst_equiv`):**
For every `Σ^b_1` formula `φ : BussForm ctx₁` (`IsSigma1b φ = true`), any substitution
`σ : Fin ctx₁ → PV1Term false ctx₂`, and any `SubstOracle σ pσ` equating `σ i` over `(m₂, env₂)`
with `env₁ i` inside context `Γ`, constructs both `⟦φ[σ]⟧^+ :: Γ ⊢ ⟦φ⟧^+ :: Δ` and
`⟦φ⟧^+ :: Γ ⊢ ⟦φ[σ]⟧^+ :: Δ` in `G_1^*` within uniform polynomial budget `(substEquivPoly σ pσ φ).eval M`. -/
def g1StarB_translate_subst_equiv : ∀ {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound) (φ : BussForm ctx₁),
    IsSigma1b φ = true →
    ∀ {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
      (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i)),
      (∀ i, BitVecAtom (env₁ i)) → (∀ i, BitVecAtom (env₂ i)) →
      ∀ {M : Nat}, maxBitBound m₁ ≤ M → maxBitBound m₂ ≤ M →
      ∀ {Γ Δ : List QForm},
        SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ →
        GStarBounded 1 (translateBussFormPol true m₂ env₂ (φ.subst σ) :: Γ)
          (translateBussFormPol true m₁ env₁ φ :: Δ)
          (polyCost ((substEquivPoly σ pσ φ).eval M)
            (translateBussFormPol true m₂ env₂ (φ.subst σ) :: Γ)
            (translateBussFormPol true m₁ env₁ φ :: Δ)) ×
        GStarBounded 1 (translateBussFormPol true m₁ env₁ φ :: Γ)
          (translateBussFormPol true m₂ env₂ (φ.subst σ) :: Δ)
          (polyCost ((substEquivPoly σ pσ φ).eval M)
            (translateBussFormPol true m₁ env₁ φ :: Γ)
            (translateBussFormPol true m₂ env₂ (φ.subst σ) :: Δ))
  | _, _, σ, pσ, .bot, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨(gStarB_ax_poly .bot List.mem_cons_self List.mem_cons_self).mono
          (polyCost_mono (by rw [substEquivPoly, PolyBound.eval_const]; omega) _ _),
       (gStarB_ax_poly .bot List.mem_cons_self List.mem_cons_self).mono
          (polyCost_mono (by rw [substEquivPoly, PolyBound.eval_const]; omega) _ _)⟩
  | _, _, σ, pσ, .top, _, _, _, _, _, _, _, _, _, _, _, _, _ =>
      ⟨(gStarB_ax_poly .top List.mem_cons_self List.mem_cons_self).mono
          (polyCost_mono (by rw [substEquivPoly, PolyBound.eval_const]; omega) _ _),
       (gStarB_ax_poly .top List.mem_cons_self List.mem_cons_self).mono
          (polyCost_mono (by rw [substEquivPoly, PolyBound.eval_const]; omega) _ _)⟩
  | _, _, σ, pσ, .eq t₁ t₂, _, _, _, env₁, env₂, hA₁, hA₂, _, hM₁, hM₂, _, _, o =>
      g1StarB_eq_subst_equiv env₁ env₂ hA₁ hA₂ hM₁ hM₂ t₁ t₂ o
  | _, _, σ, pσ, .le t₁ t₂, _, _, _, env₁, env₂, hA₁, hA₂, _, hM₁, hM₂, _, _, o =>
      g1StarB_le_subst_equiv env₁ env₂ hA₁ hA₂ hM₁ hM₂ t₁ t₂ o
  | _, _, σ, pσ, .neg ψ, hφ, m₁, m₂, env₁, env₂, hA₁, hA₂, M, hM₁, hM₂, Γ, Δ, o => by
      have hψ : IsSigma0b ψ = true := hφ
      have h1 := PolyBound.le_eval_add (substEquivPoly σ pσ ψ) (sigma0bPolBridgePoly σ ψ) M
      have h2 := PolyBound.le_eval_add ((substEquivPoly σ pσ ψ).add (sigma0bPolBridgePoly σ ψ))
        (PolyBound.const 10) M
      rw [PolyBound.eval_const] at h2
      let a₁ := translateBussFormPol false m₁ env₁ ψ
      let a₂ := translateBussFormPol false m₂ env₂ (ψ.subst σ)
      let br := g1StarB_sigma0b_pol_bridge env₁ env₂ hA₁ hA₂ hM₁ hM₂ ψ hψ (Γ := Γ) (Δ := Δ)
        (fun hS => (g1StarB_translate_subst_equiv σ pσ ψ (isSigma1b_of_isSigma0b hψ)
          env₁ env₂ hA₁ hA₂ hM₁ hM₂ (o.weaken hS)).1)
        (fun hS => (g1StarB_translate_subst_equiv σ pσ ψ (isSigma1b_of_isSigma0b hψ)
          env₁ env₂ hA₁ hA₂ hM₁ hM₂ (o.weaken hS)).2)
      exact ⟨(gStarB_negR_poly a₁ (gStarB_exchangeL0 (.neg a₂) a₁ (gStarB_negL_poly a₂ br.2))).mono
          (polyCost_mono (by dsimp only [substEquivPoly]; omega) _ _),
        (gStarB_negR_poly a₂ (gStarB_exchangeL0 (.neg a₁) a₂ (gStarB_negL_poly a₁ br.1))).mono
          (polyCost_mono (by dsimp only [substEquivPoly]; omega) _ _)⟩
  | _, _, σ, pσ, .conj ψ θ, hφ, m₁, m₂, env₁, env₂, hA₁, hA₂, M, hM₁, hM₂, Γ, Δ, o => by
      rcases Bool.and_eq_true_iff.mp hφ with ⟨hψ, hθ⟩
      have h1 := PolyBound.le_eval_add (substEquivPoly σ pσ ψ) (substEquivPoly σ pσ θ) M
      have h2 := PolyBound.le_eval_add ((substEquivPoly σ pσ ψ).add (substEquivPoly σ pσ θ))
        (PolyBound.const 20) M
      rw [PolyBound.eval_const] at h2
      let a₁ := translateBussFormPol true m₁ env₁ ψ
      let b₁ := translateBussFormPol true m₁ env₁ θ
      let a₂ := translateBussFormPol true m₂ env₂ (ψ.subst σ)
      let b₂ := translateBussFormPol true m₂ env₂ (θ.subst σ)
      let dF1 := (g1StarB_translate_subst_equiv σ pσ ψ hψ env₁ env₂ hA₁ hA₂ hM₁ hM₂
        (Γ := b₂ :: Γ) (Δ := Δ) (o.weaken (fun _ h => List.mem_cons_of_mem _ h))).1
      let dF2 := gStarB_exchangeL0 b₂ a₂
        (g1StarB_translate_subst_equiv σ pσ θ hθ env₁ env₂ hA₁ hA₂ hM₁ hM₂
          (Γ := a₂ :: Γ) (Δ := Δ) (o.weaken (fun _ h => List.mem_cons_of_mem _ h))).1
      let dB1 := (g1StarB_translate_subst_equiv σ pσ ψ hψ env₁ env₂ hA₁ hA₂ hM₁ hM₂
        (Γ := b₁ :: Γ) (Δ := Δ) (o.weaken (fun _ h => List.mem_cons_of_mem _ h))).2
      let dB2 := gStarB_exchangeL0 b₁ a₁
        (g1StarB_translate_subst_equiv σ pσ θ hθ env₁ env₂ hA₁ hA₂ hM₁ hM₂
          (Γ := a₁ :: Γ) (Δ := Δ) (o.weaken (fun _ h => List.mem_cons_of_mem _ h))).2
      exact ⟨(gStarB_andL_poly2 a₂ b₂ (gStarB_andR_poly a₁ b₁ dF1 dF2)).mono
          (polyCost_mono (by dsimp only [substEquivPoly]; omega) _ _),
        (gStarB_andL_poly2 a₁ b₁ (gStarB_andR_poly a₂ b₂ dB1 dB2)).mono
          (polyCost_mono (by dsimp only [substEquivPoly]; omega) _ _)⟩
  | _, _, σ, pσ, .disj ψ θ, hφ, m₁, m₂, env₁, env₂, hA₁, hA₂, M, hM₁, hM₂, Γ, Δ, o => by
      rcases Bool.and_eq_true_iff.mp hφ with ⟨hψ, hθ⟩
      have h1 := PolyBound.le_eval_add (substEquivPoly σ pσ ψ) (substEquivPoly σ pσ θ) M
      have h2 := PolyBound.le_eval_add ((substEquivPoly σ pσ ψ).add (substEquivPoly σ pσ θ))
        (PolyBound.const 20) M
      rw [PolyBound.eval_const] at h2
      let a₁ := translateBussFormPol true m₁ env₁ ψ
      let b₁ := translateBussFormPol true m₁ env₁ θ
      let a₂ := translateBussFormPol true m₂ env₂ (ψ.subst σ)
      let b₂ := translateBussFormPol true m₂ env₂ (θ.subst σ)
      let dF1 := gStarB_orR_poly2 a₁ b₁
        (g1StarB_translate_subst_equiv σ pσ ψ hψ env₁ env₂ hA₁ hA₂ hM₁ hM₂
          (Γ := Γ) (Δ := b₁ :: Δ) o).1
      let dF2 := gStarB_orR_poly2 a₁ b₁
        (gStarB_weakenR_poly a₁
          (g1StarB_translate_subst_equiv σ pσ θ hθ env₁ env₂ hA₁ hA₂ hM₁ hM₂
            (Γ := Γ) (Δ := Δ) o).1)
      let dB1 := gStarB_orR_poly2 a₂ b₂
        (g1StarB_translate_subst_equiv σ pσ ψ hψ env₁ env₂ hA₁ hA₂ hM₁ hM₂
          (Γ := Γ) (Δ := b₂ :: Δ) o).2
      let dB2 := gStarB_orR_poly2 a₂ b₂
        (gStarB_weakenR_poly a₂
          (g1StarB_translate_subst_equiv σ pσ θ hθ env₁ env₂ hA₁ hA₂ hM₁ hM₂
            (Γ := Γ) (Δ := Δ) o).2)
      exact ⟨(gStarB_orL_poly a₂ b₂ dF1 dF2).mono
          (polyCost_mono (by dsimp only [substEquivPoly]; omega) _ _),
        (gStarB_orL_poly a₁ b₁ dB1 dB2).mono
          (polyCost_mono (by dsimp only [substEquivPoly]; omega) _ _)⟩
  | _, _, σ, pσ, .impl ψ θ, hφ, m₁, m₂, env₁, env₂, hA₁, hA₂, M, hM₁, hM₂, Γ, Δ, o => by
      rcases Bool.and_eq_true_iff.mp hφ with ⟨hψ, hθ⟩
      have h1 := PolyBound.le_eval_add (substEquivPoly σ pσ ψ) (sigma0bPolBridgePoly σ ψ) M
      have h2 := PolyBound.le_eval_add ((substEquivPoly σ pσ ψ).add (sigma0bPolBridgePoly σ ψ))
        (substEquivPoly σ pσ θ) M
      have h3 := PolyBound.le_eval_add
        (((substEquivPoly σ pσ ψ).add (sigma0bPolBridgePoly σ ψ)).add (substEquivPoly σ pσ θ))
        (PolyBound.const 20) M
      rw [PolyBound.eval_const] at h3
      let a₁ := translateBussFormPol false m₁ env₁ ψ
      let b₁ := translateBussFormPol true m₁ env₁ θ
      let a₂ := translateBussFormPol false m₂ env₂ (ψ.subst σ)
      let b₂ := translateBussFormPol true m₂ env₂ (θ.subst σ)
      let brF := (g1StarB_sigma0b_pol_bridge env₁ env₂ hA₁ hA₂ hM₁ hM₂ ψ hψ (Γ := Γ) (Δ := b₁ :: Δ)
        (fun hS => (g1StarB_translate_subst_equiv σ pσ ψ (isSigma1b_of_isSigma0b hψ)
          env₁ env₂ hA₁ hA₂ hM₁ hM₂ (o.weaken hS)).1)
        (fun hS => (g1StarB_translate_subst_equiv σ pσ ψ (isSigma1b_of_isSigma0b hψ)
          env₁ env₂ hA₁ hA₂ hM₁ hM₂ (o.weaken hS)).2)).2
      let dθF := (g1StarB_translate_subst_equiv σ pσ θ hθ env₁ env₂ hA₁ hA₂ hM₁ hM₂
        (Γ := a₁ :: Γ) (Δ := Δ) (o.weaken (fun _ h => List.mem_cons_of_mem _ h))).1
      let dF := gStarB_impR_poly2 a₁ b₁
        (gStarB_exchangeL0 (.imp a₂ b₂) a₁ (gStarB_impL_poly a₂ b₂ brF dθF))
      let brB := (g1StarB_sigma0b_pol_bridge env₁ env₂ hA₁ hA₂ hM₁ hM₂ ψ hψ (Γ := Γ) (Δ := b₂ :: Δ)
        (fun hS => (g1StarB_translate_subst_equiv σ pσ ψ (isSigma1b_of_isSigma0b hψ)
          env₁ env₂ hA₁ hA₂ hM₁ hM₂ (o.weaken hS)).1)
        (fun hS => (g1StarB_translate_subst_equiv σ pσ ψ (isSigma1b_of_isSigma0b hψ)
          env₁ env₂ hA₁ hA₂ hM₁ hM₂ (o.weaken hS)).2)).1
      let dθB := (g1StarB_translate_subst_equiv σ pσ θ hθ env₁ env₂ hA₁ hA₂ hM₁ hM₂
        (Γ := a₂ :: Γ) (Δ := Δ) (o.weaken (fun _ h => List.mem_cons_of_mem _ h))).2
      let dB := gStarB_impR_poly2 a₂ b₂
        (gStarB_exchangeL0 (.imp a₁ b₁) a₂ (gStarB_impL_poly a₁ b₁ brB dθB))
      exact ⟨dF.mono (polyCost_mono (by dsimp only [substEquivPoly]; omega) _ _),
        dB.mono (polyCost_mono (by dsimp only [substEquivPoly]; omega) _ _)⟩
  | _, _, σ, pσ, .exSharp t ψ, hφ, _, _, env₁, env₂, hA₁, hA₂, _, hM₁, hM₂, _, _, o =>
      ⟨g1StarB_subst_exSharp_fwd σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t ψ o
          (fun {W₁' W₂'} u₁ u₂ hu₁ hu₂ h1 h2 {Γ' Δ'} oL => (g1StarB_translate_subst_equiv (liftSubst σ)
            (liftSharpOraclePoly pσ) ψ hφ _ _ (bitVecAtom_consBitVec hu₁ hA₁)
            (bitVecAtom_consBitVec hu₂ hA₂) h1 h2 (Γ := Γ') (Δ := Δ') oL).1),
       g1StarB_subst_exSharp_bwd σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t ψ o
          (fun {W₁' W₂'} u₁ u₂ hu₁ hu₂ h1 h2 {Γ' Δ'} oL => (g1StarB_translate_subst_equiv (liftSubst σ)
            (liftSharpOraclePoly pσ) ψ hφ _ _ (bitVecAtom_consBitVec hu₁ hA₁)
            (bitVecAtom_consBitVec hu₂ hA₂) h1 h2 (Γ := Γ') (Δ := Δ') oL).2)⟩
  | _, _, σ, pσ, .allSharp t ψ, hφ, _, _, env₁, env₂, hA₁, hA₂, _, hM₁, hM₂, _, _, o =>
      ⟨g1StarB_subst_allSharp_fwd σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t ψ o
          (fun {W₁' W₂'} u₁ u₂ hu₁ hu₂ h1 h2 {Γ' Δ'} oL => (g1StarB_translate_subst_equiv (liftSubst σ)
            (liftSharpOraclePoly pσ) ψ hφ _ _ (bitVecAtom_consBitVec hu₁ hA₁)
            (bitVecAtom_consBitVec hu₂ hA₂) h1 h2 (Γ := Γ') (Δ := Δ') oL).1),
       g1StarB_subst_allSharp_bwd σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t ψ o
          (fun {W₁' W₂'} u₁ u₂ hu₁ hu₂ h1 h2 {Γ' Δ'} oL => (g1StarB_translate_subst_equiv (liftSubst σ)
            (liftSharpOraclePoly pσ) ψ hφ _ _ (bitVecAtom_consBitVec hu₁ hA₁)
            (bitVecAtom_consBitVec hu₂ hA₂) h1 h2 (Γ := Γ') (Δ := Δ') oL).2)⟩
  | _, _, σ, pσ, .exB t ψ, hφ, _, _, env₁, env₂, hA₁, hA₂, _, hM₁, hM₂, _, _, o =>
      ⟨g1StarB_subst_exB_fwd σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t ψ o
          (fun {W₁' W₂'} u₁ u₂ hu₁ hu₂ h1 h2 {Γ' Δ'} oL => (g1StarB_translate_subst_equiv (liftSubst σ)
            (liftExBOraclePoly pσ) ψ hφ _ _ (bitVecAtom_consBitVec hu₁ hA₁)
            (bitVecAtom_consBitVec hu₂ hA₂) h1 h2 (Γ := Γ') (Δ := Δ') oL).1),
       g1StarB_subst_exB_bwd σ pσ env₁ env₂ hA₁ hA₂ hM₁ hM₂ t ψ o
          (fun {W₁' W₂'} u₁ u₂ hu₁ hu₂ h1 h2 {Γ' Δ'} oL => (g1StarB_translate_subst_equiv (liftSubst σ)
            (liftExBOraclePoly pσ) ψ hφ _ _ (bitVecAtom_consBitVec hu₁ hA₁)
            (bitVecAtom_consBitVec hu₂ hA₂) h1 h2 (Γ := Γ') (Δ := Δ') oL).2)⟩
  | _, _, _, _, .allB _ _, hφ, _, _, _, _, _, _, _, _, _, _, _, _ => Bool.noConfusion hφ

end PNP.S12ToG1Star




