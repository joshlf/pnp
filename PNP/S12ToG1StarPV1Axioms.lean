import PNP.S12ToG1StarCircuitSpecs

/-!
# `G_1^*` Circuit Bridges & `LRN` Congruence Engine (`S12ToG1StarPV1Axioms`)

This module bridges flat-gate `G_0^*` wire derivations and quantified `G_1^*` circuit formulas,
establishing mixed-width bit-vector congruence for `addIsBitLenVec`, `addSmash`, and mixed-iteration
Cobham `compileLRNLoop` (Krajíček and Pudlák 1990; Krajíček 1995):

1. **Section 1 — `G_1^*` Dual Tseitin Bridges, `addIsBitLenVec` & `addSmash` Congruence:**
   `g1StarB_packCircuitPiR`, `g1StarB_unpackCircuitPiL`, `g1StarB_unpackNegCircuitSigmaL`,
   `LeChain.congr`, `g0StarB_bvEq_extend`, `g0StarB_addIsBitLenVec_congr`, `g0StarB_addSmash_congr`.
2. **Section 2 — Continuation Combinators & Mixed-Width `compileLRNLoop` Congruence:**
   `g0StarB_seq_bvEq`, `g0StarB_pipe_bvEq`, `g0StarB_compileLRNStep_congr`,
   `g0StarB_compileLRNLoop_zero_prefix`, and `g0StarB_compileLRNLoop_lockstep`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.QuantifiedFregeG
open PNP.S12FreeCutElimination
open PNP.KPTStudentTeacherAndT12PLS hiding evalTermPure bitLenTerm bitLen_le_self

/-! ## Section 1: `G_1^*` Circuit Bridges, `addBvMin` Order Laws & `addSmash` Congruence -/

/-- Extended polynomial budget covering dual `Σ^q_1 ↔ Π^q_1` circuit conversions in `G_1^*`. -/
def circuitDualBudget (c : QCircuit) : Nat :=
  (c.size + 1) * (8000 * c.maxLeafSize + 8000)

/-- Proof-by-contradiction combinator in `G_r^*`: from `¬A :: Γ ⊢ Δ` (with `IsSigmaQ r (¬A)` and
`qSize A ≤ ASz`), derive `Γ ⊢ A :: Δ`. -/
def gStarB_byContra {r : Nat} {Γ Δ : List QForm} (A : QForm) {P : Nat} (ASz : Nat)
    (hSigNeg : IsSigmaQ r (.neg A) = true) (hSz : qSize A ≤ ASz)
    (d : GStarBounded r (.neg A :: Γ) Δ (polyCost P (.neg A :: Γ) Δ)) :
    GStarBounded r Γ (A :: Δ) (polyCost (P + 3 * ASz + 20) Γ Δ) := by
  let dAx : GStarBounded r (A :: Γ) (A :: Δ) (polyCost 1 (A :: Γ) (A :: Δ)) :=
    (GStarBounded.ax A List.mem_cons_self List.mem_cons_self).mono (seqSize_le_polyCost _ _)
  let dW : GStarBounded r (.neg A :: Γ) (A :: Δ) (polyCost (P + 2) (.neg A :: Γ) (A :: Δ)) :=
    ⟨.weakenR A d.proof, by
      have hd := d.size_le
      have h1 : seqSize (.neg A :: Γ) (A :: Δ) ≤ polyCost 1 (.neg A :: Γ) (A :: Δ) :=
        seqSize_le_polyCost _ _
      have h2 : polyCost P (.neg A :: Γ) Δ ≤ polyCost P (.neg A :: Γ) (A :: Δ) :=
        polyCost_mono_consR P (.neg A :: Γ) Δ A
      have h3 : polyCost 1 (.neg A :: Γ) (A :: Δ) + polyCost P (.neg A :: Γ) (A :: Δ) ≤
          polyCost (P + 2) (.neg A :: Γ) (A :: Δ) :=
        polyCost_add _ _ (by omega)
      simp only [gStarSize]; omega⟩
  exact ((gStarB_caseSplit A ASz hSigNeg hSz dAx dW).dropRPoly (Rsz := ASz) hSz).mono
    (polyCost_mono (by omega) Γ Δ)

/-- Pure `circuitPackBudget` lower-bound helper (zero proof/circuit `let` bindings). -/
theorem circuitPackBudget_bounds (cs ml qdef qsig P0 P : Nat)
    (hP0 : P0 = (cs + 1) * (12 * ml + 80) + 120)
    (hP : P = P0 + 40)
    (hQ0 : qdef ≤ cs * (2 * ml + 9))
    (hSig0 : qsig ≤ cs * (2 * ml + 11) + 3) :
    qdef ≤ P0 ∧ qsig ≤ P0 + 3 ∧ cs ≤ P0 ∧ P0 ≤ P ∧ P0 + 0 ≤ P := by
  have h1 : cs * (2 * ml + 12) ≤ cs * (12 * ml + 80) :=
    Nat.mul_le_mul_left cs (by omega)
  have hm : cs * (2 * ml + 11) + cs = cs * (2 * ml + 12) := by
    simpa only [Nat.succ_eq_add_one] using (Nat.mul_succ cs (2 * ml + 11)).symm
  have hExp : (cs + 1) * (12 * ml + 80) = cs * (12 * ml + 80) + (12 * ml + 80) := by
    rw [Nat.add_mul, Nat.one_mul]
  have hQd : qdef ≤ cs * (2 * ml + 11) :=
    Nat.le_trans hQ0 (Nat.mul_le_mul_left cs (by omega))
  omega

/-- Pure `circuitDualBudget` lower-bound helper for `g1StarB_unpackCircuitPiL`. -/
theorem circuitDualBudget_unpack_bounds (cs ml gl dl qg qd qsig qpi P0 P A M : Nat)
    (hP0 : P0 = (cs + 1) * (12 * ml + 80) + 120)
    (hP : P = (cs + 1) * (8000 * ml + 8000))
    (hA : A = (gl + dl + P + 20) ^ 2)
    (hM : M = (qg + qd + 1) + P + 20)
    (hSig0 : qsig ≤ cs * (2 * ml + 11) + 3)
    (hPi0 : qpi ≤ cs * (2 * ml + 11) + 3) :
    qpi + qsig ≤ P ∧ P0 + 6000 ≤ P ∧ P0 + 0 ≤ P ∧ 1 ≤ A ∧
      (cs + gl + dl + 12) ^ 2 ≤ A ∧
      (qg + qd + 1) + (cs + 1) * (2 * ml + 20) ≤ M := by
  have hK2 : cs * (2 * ml + 11) + 3 ≤ (cs + 1) * (2 * ml + 20) := by
    have hm : cs * (2 * ml + 11) ≤ cs * (2 * ml + 20) :=
      Nat.mul_le_mul_left cs (by omega)
    have hExp : (cs + 1) * (2 * ml + 20) = cs * (2 * ml + 20) + (2 * ml + 20) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hBig : (cs + 1) * (12 * ml + 80) + 2 * ((cs + 1) * (2 * ml + 20)) + cs + 6200 ≤
      (cs + 1) * (8000 * ml + 8000) := by
    have h1 := Nat.mul_le_mul_left (cs + 1)
      (by omega : (12 * ml + 80) + 2 * (2 * ml + 20) + 6201 ≤ 8000 * ml + 8000)
    have h2 : (cs + 1) * ((12 * ml + 80) + 2 * (2 * ml + 20) + 6201) =
        (cs + 1) * (12 * ml + 80) + 2 * ((cs + 1) * (2 * ml + 20)) + (cs + 1) * 6201 := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_left_comm (cs + 1) 2 (2 * ml + 20)]
    have h3 : cs + 6200 ≤ (cs + 1) * 6201 := by
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.le_mul_of_pos_right cs (by decide : 0 < 6201)
      omega
    omega
  have hA1 : 1 ≤ A := by
    rw [hA, Nat.pow_two]
    have h1 : 1 ≤ gl + dl + P + 20 := by omega
    exact Nat.mul_le_mul h1 h1
  have hASq : (cs + gl + dl + 12) ^ 2 ≤ A := by
    rw [hA]
    exact Nat.pow_le_pow_left (by omega) 2
  refine ⟨by omega, by omega, by omega, hA1, hASq, by omega⟩

/-- Pure `circuitDualBudget` lower-bound helper for `g1StarB_packCircuitPiR`. -/
theorem circuitDualBudget_pack_bounds (cs ml gl dl qg qd qdef qpi P0 P A M : Nat)
    (hP0 : P0 = (cs + 1) * (12 * ml + 80) + 120)
    (hP : P = (cs + 1) * (8000 * ml + 8000))
    (hA : A = (gl + dl + P + 20) ^ 2)
    (hM : M = (qg + qd + 1) + P + 20)
    (hQ0 : qdef ≤ cs * (2 * ml + 9))
    (hPi0 : qpi ≤ cs * (2 * ml + 11) + 3) :
    qdef + qpi + 10 ≤ P ∧ P0 + 6000 ≤ P ∧ P0 + 1 ≤ P ∧ P0 + qpi ≤ P ∧ 1 ≤ A ∧
      (cs + gl + dl + 12) ^ 2 ≤ A ∧
      (qg + qd + 1) + (cs + 1) * (120 * ml + 75) ≤ M := by
  have hQPiK2 : qdef + qpi + 10 ≤ (cs + 1) * (120 * ml + 75) := by
    have hm : cs * (2 * ml + 9) + cs * (2 * ml + 11) = cs * (4 * ml + 20) := by
      rw [← Nat.mul_add]; congr 1; omega
    have h2 : cs * (4 * ml + 20) ≤ cs * (120 * ml + 75) :=
      Nat.mul_le_mul_left cs (by omega)
    have hExp : (cs + 1) * (120 * ml + 75) = cs * (120 * ml + 75) + (120 * ml + 75) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hBig : (cs + 1) * (12 * ml + 80) + (cs + 1) * (120 * ml + 75) + cs + 6200 ≤
      (cs + 1) * (8000 * ml + 8000) := by
    have h1 := Nat.mul_le_mul_left (cs + 1)
      (by omega : (12 * ml + 80) + (120 * ml + 75) + 6201 ≤ 8000 * ml + 8000)
    have h2 : (cs + 1) * ((12 * ml + 80) + (120 * ml + 75) + 6201) =
        (cs + 1) * (12 * ml + 80) + (cs + 1) * (120 * ml + 75) + (cs + 1) * 6201 := by
      rw [← Nat.mul_add, ← Nat.mul_add]
    have h3 : cs + 6200 ≤ (cs + 1) * 6201 := by
      rw [Nat.add_mul, Nat.one_mul]
      have := Nat.le_mul_of_pos_right cs (by decide : 0 < 6201)
      omega
    omega
  have hA1 : 1 ≤ A := by
    rw [hA, Nat.pow_two]
    have h1 : 1 ≤ gl + dl + P + 20 := by omega
    exact Nat.mul_le_mul h1 h1
  have hASq : (cs + gl + dl + 12) ^ 2 ≤ A := by
    rw [hA]
    exact Nat.pow_le_pow_left (by omega) 2
  refine ⟨by omega, by omega, by omega, by omega, hA1, hASq, by omega⟩

/-- Pure size-bound arithmetic helper for `g1StarB_unpackNegCircuitSigmaL`. -/
theorem unpackNegCircuitSigmaL_arith
    (cs gl dl qg qd qdef qsig BBody pc0 P0 P A M : Nat)
    (hQd : qdef ≤ P0) (hSig : qsig ≤ P0 + 3) (hCs : cs ≤ P0)
    (hP : P0 + 40 ≤ P) (hA1 : 1 ≤ A) (hM : (qg + qd + 1) + P + 20 ≤ M)
    (hG : gl ≤ qg) (hD : dl ≤ qd) (hpc0 : pc0 ≤ P0 * A * M) :
    (qsig + 1 + qg + qd + 1) +
      (BBody + 4 * (cs + gl) + 4 * dl + 6 * (qdef + qg + (1 + qd) + 1) + 20 + pc0) ≤
      BBody + P * A * M := by
  have hLin : (qsig + 1 + qg + qd + 1) +
      (4 * (cs + gl) + 4 * dl + 6 * (qdef + qg + (1 + qd) + 1) + 20) ≤
      25 * M := by
    clear hA1 hpc0; omega
  have hExtra : (qsig + 1 + qg + qd + 1) +
      (4 * (cs + gl) + 4 * dl + 6 * (qdef + qg + (1 + qd) + 1) + 20) ≤
      25 * A * M := by
    refine Nat.le_trans hLin ?_
    have h25 : 25 ≤ 25 * A := Nat.le_mul_of_pos_right 25 hA1
    exact Nat.mul_le_mul_right M h25
  have hSum : 25 * A * M + P0 * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A (by clear hLin hExtra hpc0; omega))
  have hEK := Nat.le_trans (Nat.add_le_add hExtra hpc0) hSum
  clear hLin hExtra hSum hpc0 hA1
  omega

/-- Pure `1 ≤ (x + 20) ^ 2` helper. -/
theorem one_le_sq_add20 (x : Nat) : 1 ≤ (x + 20) ^ 2 := by
  have h1 : 1 ≤ x + 20 := by omega
  rw [Nat.pow_two]; exact Nat.mul_le_mul h1 h1

/-- Unpack a negated `circuitSigma c outWire` hypothesis on the left in `G_1^*`: reduces proving
`.neg (circuitSigma c outWire) :: Γ ⊢ Δ` to proving
`.neg (.fvar (b + outWire)) :: (circuitDefList c b ++ Γ) ⊢ Δ` at a fresh wire block `b`. -/
def g1StarB_unpackNegCircuitSigmaL (c : QCircuit) (outWire b : Nat) (Γ Δ : List QForm) (BBody : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) (hb : c.maxFVar ≤ b)
    (hΓ : ∀ g ∈ Γ, ∀ u, b ≤ u → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, b ≤ u → usesVarQ u d = false)
    (dBody : GStarBounded 1 (.neg (.fvar (b + outWire)) :: (circuitDefList c b ++ Γ)) Δ BBody) :
    GStarBounded 1 (.neg (circuitSigma c outWire) :: Γ) Δ
      (BBody + polyCost (circuitPackBudget c + 40) Γ Δ) := by
  let dPos : GStarBounded 1 (circuitDefList c b ++ Γ) (.fvar (b + outWire) :: Δ)
      (BBody + 4 * (circuitDefList c b ++ Γ).length + 4 * Δ.length +
        6 * seqSize (circuitDefList c b ++ Γ) (.fvar (b + outWire) :: Δ) + 20) := by
    let dAx : GStarProof 1 (.fvar (b + outWire) :: (circuitDefList c b ++ Γ))
        (.fvar (b + outWire) :: Δ) :=
      .ax (.fvar (b + outWire)) List.mem_cons_self List.mem_cons_self
    let dWeak : GStarProof 1 (.neg (.fvar (b + outWire)) :: (circuitDefList c b ++ Γ))
        (.fvar (b + outWire) :: Δ) :=
      .weakenR (.fvar (b + outWire)) dBody.proof
    let dNR : GStarProof 1 (circuitDefList c b ++ Γ)
        (.neg (.fvar (b + outWire)) :: .fvar (b + outWire) :: Δ) :=
      .negR (.fvar (b + outWire)) dAx
    refine ⟨.cut (.neg (.fvar (b + outWire))) (isSigmaQ_of_isQFree 1 rfl) dNR dWeak, ?_⟩
    have hB := dBody.size_le
    simp only [dNR, dAx, dWeak, gStarSize, seqSize, qListSize, qSize]
    omega
  let dSig := g1StarB_packCircuitR c outWire b Γ Δ _ hout hqf hb hΓ hΔ dPos
  refine ⟨.negL (circuitSigma c outWire) dSig.proof, ?_⟩
  have hS := dSig.size_le
  let P0 := circuitPackBudget c
  let P := P0 + 40
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let M := seqSize Γ Δ + P + 20
  have hQ0 : qListSize (circuitDefList c b) ≤ c.size * (2 * c.maxLeafSize + 9) :=
    qListSize_circuitDefListAux_le b c.gatesRev
  have hSig0 : qSize (circuitSigma c outWire) ≤ c.size * (2 * c.maxLeafSize + 11) + 3 :=
    qSize_circuitSigmaAt_le c outWire c.maxFVar
  have ⟨hQd, hSig, hCs, _, hP0P⟩ := circuitPackBudget_bounds c.size c.maxLeafSize
    (qListSize (circuitDefList c b)) (qSize (circuitSigma c outWire)) P0 P rfl rfl hQ0 hSig0
  have hA1 : 1 ≤ A := one_le_sq_add20 (Γ.length + Δ.length + P)
  have hpc0 : polyCost P0 Γ Δ ≤ P0 * A * M := by
    dsimp only [A, M]
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := P0) (P₂ := P) (K := 0) (Q := 0)
        Γ Δ [] [] (by simp) (by simp [qListSize]) hP0P hP0P
  have hBound := unpackNegCircuitSigmaL_arith c.size Γ.length Δ.length
    (qListSize Γ) (qListSize Δ) (qListSize (circuitDefList c b)) (qSize (circuitSigma c outWire))
    BBody (polyCost P0 Γ Δ) P0 P A M
    hQd hSig hCs (Nat.le_refl _) hA1 (by dsimp only [M, seqSize]; exact Nat.le_refl _)
    (length_le_qListSize Γ) (length_le_qListSize Δ) hpc0
  have hStep : gStarSize (.negL (circuitSigma c outWire) dSig.proof) ≤
      (qSize (circuitSigma c outWire) + 1 + qListSize Γ + qListSize Δ + 1) +
        (BBody + 4 * (c.size + Γ.length) + 4 * Δ.length +
          6 * (qListSize (circuitDefList c b) + qListSize Γ + (1 + qListSize Δ) + 1) + 20 +
          polyCost P0 Γ Δ) := by
    dsimp only [gStarSize, seqSize, qListSize, qSize]
    refine Nat.le_trans (Nat.add_le_add_left hS _) ?_
    dsimp only [P0, seqSize, qListSize, qSize]
    rw [List.length_append, show (circuitDefList c b).length = c.size from
      circuitDefListAux_length b c.gatesRev, qListSize_append]
  change gStarSize (.negL (circuitSigma c outWire) dSig.proof) ≤ BBody + P * A * M
  exact Nat.le_trans hStep hBound

/-- Pure size-bound arithmetic helper for `g1StarB_unpackCircuitPiL`. -/
theorem unpackCircuitPiL_arith (qg qd qsig qpi BCont pc0 szPi P0 P A M : Nat)
    (hqp : qpi + qsig ≤ P) (hPP : P0 + 6000 ≤ P)
    (hA1 : 1 ≤ A) (hM2 : (qg + qd + 1) + P + 20 ≤ M)
    (h100 : szPi ≤ 100 * A * M) (hpc0 : pc0 ≤ P0 * A * M) :
    (qpi + qg + qd + 1) +
      (szPi + ((qsig + (qpi + qg) + qd + 1) + ((qpi + (qsig + qg) + qd + 1) + (BCont + pc0)))) ≤
      BCont + P * A * M := by
  have hLin : (qpi + qg + qd + 1) + (qsig + (qpi + qg) + qd + 1) + (qpi + (qsig + qg) + qd + 1) ≤
      10 * M := by
    clear hA1 h100 hpc0; omega
  have hSeq : (qpi + qg + qd + 1) + (qsig + (qpi + qg) + qd + 1) + (qpi + (qsig + qg) + qd + 1) ≤
      10 * A * M := by
    refine Nat.le_trans hLin ?_
    exact Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right 10 hA1)
  have hSum : 100 * A * M + P0 * A * M + 10 * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A (by clear hLin hSeq h100 hpc0; omega))
  have hTot := Nat.le_trans (Nat.add_le_add (Nat.add_le_add h100 hpc0) hSeq) hSum
  clear hLin hSeq hSum h100 hpc0 hA1
  omega

/-- Unpack a `circuitPi c outWire` hypothesis on the left in `G_1^*` into flat gate equations at
fresh block `b` (via `g1Star_circuitPi_to_circuitSigma` + `g1StarB_unpackCircuitL`). -/
def g1StarB_unpackCircuitPiL (c : QCircuit) (outWire b : Nat) (Γ Δ : List QForm) (BCont : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) (hb : c.maxFVar ≤ b)
    (hΓ : ∀ g ∈ Γ, ∀ u, b ≤ u → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, b ≤ u → usesVarQ u d = false)
    (dCont : GStarBounded 1 (.fvar (b + outWire) :: (circuitDefList c b ++ Γ)) Δ BCont) :
    GStarBounded 1 (circuitPi c outWire :: Γ) Δ
      (BCont + polyCost (circuitDualBudget c) Γ Δ) := by
  let dSig := g1StarB_unpackCircuitL c outWire b Γ Δ BCont hout hqf hb hΓ hΔ dCont
  let dPiToSig := g1Star_circuitPi_to_circuitSigma c outWire Γ Δ hout hqf
  let dSigW : GStarProof 1 (circuitSigma c outWire :: circuitPi c outWire :: Γ) Δ :=
    .exchangeL (Γ₁ := []) (circuitPi c outWire) (circuitSigma c outWire)
      (.weakenL (circuitPi c outWire) dSig.proof)
  refine ⟨.cut (circuitSigma c outWire) (isSigmaQ1_circuitSigmaAt c outWire c.maxFVar hqf)
    dPiToSig dSigW, ?_⟩
  have hPiSz := g1Star_circuitPi_to_circuitSigma_size c outWire Γ Δ hout hqf
  have hSig := dSig.size_le
  let P0 := circuitPackBudget c
  let P := circuitDualBudget c
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let M := seqSize Γ Δ + P + 20
  have ⟨hqp, hPP, hP0P, hA1, hASq, hMK2⟩ := circuitDualBudget_unpack_bounds
    c.size c.maxLeafSize Γ.length Δ.length (qListSize Γ) (qListSize Δ)
    (qSize (circuitSigma c outWire)) (qSize (circuitPi c outWire)) P0 P A M
    rfl rfl rfl rfl
    (qSize_circuitSigmaAt_le c outWire c.maxFVar)
    (qSize_circuitPiAt_le c outWire c.maxFVar)
  have h100 : gStarSize dPiToSig ≤ 100 * A * M :=
    Nat.le_trans hPiSz (Nat.mul_le_mul (Nat.mul_le_mul_left 100 hASq) hMK2)
  have hpc0 : polyCost P0 Γ Δ ≤ P0 * A * M := by
    dsimp only [A, M]
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := P0) (P₂ := P) (K := 0) (Q := 0)
        Γ Δ [] [] (by simp) (by simp [qListSize]) hP0P hP0P
  have hBound := unpackCircuitPiL_arith
    (qListSize Γ) (qListSize Δ) (qSize (circuitSigma c outWire)) (qSize (circuitPi c outWire))
    BCont (polyCost P0 Γ Δ) (gStarSize dPiToSig) P0 P A M
    hqp hPP hA1 (by dsimp only [M, seqSize]; exact Nat.le_refl _) h100 hpc0
  have hStep : gStarSize (.cut (circuitSigma c outWire)
      (isSigmaQ1_circuitSigmaAt c outWire c.maxFVar hqf) dPiToSig dSigW) ≤
      (qSize (circuitPi c outWire) + qListSize Γ + qListSize Δ + 1) +
        (gStarSize dPiToSig +
          ((qSize (circuitSigma c outWire) + (qSize (circuitPi c outWire) + qListSize Γ) + qListSize Δ + 1) +
            ((qSize (circuitPi c outWire) + (qSize (circuitSigma c outWire) + qListSize Γ) + qListSize Δ + 1) +
              (BCont + polyCost P0 Γ Δ)))) := by
    dsimp only [dSigW, gStarSize, List.nil_append, seqSize, qListSize]
    exact Nat.add_le_add_left
      (Nat.add_le_add_left (Nat.add_le_add_left (Nat.add_le_add_left hSig _) _) _) _
  change gStarSize (.cut (circuitSigma c outWire)
    (isSigmaQ1_circuitSigmaAt c outWire c.maxFVar hqf) dPiToSig dSigW) ≤ BCont + P * A * M
  exact Nat.le_trans hStep hBound

/-- Pure size-bound arithmetic helper for `g1StarB_packCircuitPiR`. -/
theorem packCircuitPiR_arith (qg qd qdef qpi BBody pc0 szSP P0 P A M : Nat)
    (hQPi : qdef + qpi + 10 ≤ P) (hPP : P0 + 6000 ≤ P)
    (hA1 : 1 ≤ A) (hM2 : (qg + qd + 1) + P + 20 ≤ M)
    (h5200 : szSP ≤ 5200 * A * M) (hpc0 : pc0 ≤ P0 * A * M) :
    (qg + (qpi + qd) + 1) +
      ((BBody + 2 * (qdef + qg + (qpi + qd) + 1) + 4 + pc0) + szSP) ≤
      BBody + P * A * M := by
  have hLin : (qg + (qpi + qd) + 1) + 2 * (qdef + qg + (qpi + qd) + 1) + 4 ≤ 10 * M := by
    clear hA1 h5200 hpc0; omega
  have hSeq : (qg + (qpi + qd) + 1) + 2 * (qdef + qg + (qpi + qd) + 1) + 4 ≤ 10 * A * M := by
    refine Nat.le_trans hLin ?_
    exact Nat.mul_le_mul_right M (Nat.le_mul_of_pos_right 10 hA1)
  have hSum : 5200 * A * M + P0 * A * M + 10 * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A (by clear hLin hSeq h5200 hpc0; omega))
  have hTot := Nat.le_trans (Nat.add_le_add (Nat.add_le_add h5200 hpc0) hSeq) hSum
  clear hLin hSeq hSum h5200 hpc0 hA1
  omega

/-- Pure size-bound helper for `dBodyW` in `g1StarB_packCircuitPiR`. -/
theorem dBodyW_size_arith (bSz BBody g pi d : Nat) (hB : bSz ≤ BBody) :
    (g + (1 + (pi + d)) + 1) + ((g + (pi + (1 + d)) + 1) + bSz) ≤
      BBody + 2 * (g + (pi + d) + 1) + 4 := by
  omega

/-- Pack an output-wire derivation `circuitDefList c b ++ Γ ⊢ .fvar (b + outWire) :: Δ` into
`Γ ⊢ circuitPi c outWire :: Δ` in `G_1^*`
(via `g1StarB_packCircuitR` + `g1Star_circuitSigma_to_circuitPi`). -/
def g1StarB_packCircuitPiR (c : QCircuit) (outWire b : Nat) (Γ Δ : List QForm) (BBody : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) (hb : c.maxFVar ≤ b)
    (hΓ : ∀ g ∈ Γ, ∀ u, b ≤ u → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, b ≤ u → usesVarQ u d = false)
    (dBody : GStarBounded 1 (circuitDefList c b ++ Γ) (.fvar (b + outWire) :: Δ) BBody) :
    GStarBounded 1 Γ (circuitPi c outWire :: Δ)
      (BBody + polyCost (circuitDualBudget c) Γ Δ) := by
  have hPiFresh : ∀ u, b ≤ u → usesVarQ u (circuitPi c outWire) = false := by
    intro u hu
    cases h : usesVarQ u (circuitPi c outWire) with
    | false => rfl
    | true =>
        exact absurd (Nat.lt_of_lt_of_le (usesVarQ_circuitPiAt_lt c hout h) hb) (Nat.not_lt.mpr hu)
  let dBodyW : GStarBounded 1 (circuitDefList c b ++ Γ)
      (.fvar (b + outWire) :: circuitPi c outWire :: Δ)
      (BBody + 2 * seqSize (circuitDefList c b ++ Γ) (circuitPi c outWire :: Δ) + 4) :=
    ⟨.exchangeR (Δ₁ := []) (circuitPi c outWire) (.fvar (b + outWire))
      (.weakenR (circuitPi c outWire) dBody.proof), by
      dsimp only [gStarSize, List.nil_append, seqSize, qListSize, qSize]
      exact dBodyW_size_arith _ BBody (qListSize (circuitDefList c b ++ Γ))
        (qSize (circuitPi c outWire)) (qListSize Δ) dBody.size_le⟩
  let dSig := g1StarB_packCircuitR c outWire b Γ (circuitPi c outWire :: Δ) _ hout hqf hb hΓ
    (fun d hd u hu => by
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hPiFresh u hu
      · exact hΔ d hd' u hu)
    dBodyW
  let dSigToPi := g1Star_circuitSigma_to_circuitPi c outWire Γ Δ hout hqf
  refine ⟨.cut (circuitSigma c outWire) (isSigmaQ1_circuitSigmaAt c outWire c.maxFVar hqf)
    dSig.proof dSigToPi, ?_⟩
  have hSP := g1Star_circuitSigma_to_circuitPi_size c outWire Γ Δ hout hqf
  have hS := dSig.size_le
  let P0 := circuitPackBudget c
  let P := circuitDualBudget c
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let M := seqSize Γ Δ + P + 20
  have hQ0 : qListSize (circuitDefList c b) ≤ c.size * (2 * c.maxLeafSize + 9) :=
    qListSize_circuitDefListAux_le b c.gatesRev
  have ⟨hQPi, hPP, hP01, hP0Pi, hA1, hASq, hMK2⟩ := circuitDualBudget_pack_bounds
    c.size c.maxLeafSize Γ.length Δ.length (qListSize Γ) (qListSize Δ)
    (qListSize (circuitDefList c b)) (qSize (circuitPi c outWire)) P0 P A M
    rfl rfl rfl rfl hQ0 (qSize_circuitPiAt_le c outWire c.maxFVar)
  have h5200 : gStarSize dSigToPi ≤ 5200 * A * M :=
    Nat.le_trans hSP (Nat.mul_le_mul (Nat.mul_le_mul_left 5200 hASq) hMK2)
  have hpc0 : polyCost P0 Γ (circuitPi c outWire :: Δ) ≤ P0 * A * M := by
    dsimp only [A, M]
    simpa only [List.nil_append, List.cons_append] using
      polyCost_ext (P₁ := P0) (P₂ := P)
        (K := 1) (Q := qSize (circuitPi c outWire)) Γ Δ [] [circuitPi c outWire]
        (by simp) (by simp [qListSize]) hP01 hP0Pi
  have hBound := packCircuitPiR_arith
    (qListSize Γ) (qListSize Δ) (qListSize (circuitDefList c b)) (qSize (circuitPi c outWire))
    BBody (polyCost P0 Γ (circuitPi c outWire :: Δ)) (gStarSize dSigToPi) P0 P A M
    hQPi hPP hA1 (by dsimp only [M, seqSize]; exact Nat.le_refl _) h5200 hpc0
  have hStep : gStarSize (.cut (circuitSigma c outWire)
      (isSigmaQ1_circuitSigmaAt c outWire c.maxFVar hqf) dSig.proof dSigToPi) ≤
      (qListSize Γ + (qSize (circuitPi c outWire) + qListSize Δ) + 1) +
        ((BBody + 2 * (qListSize (circuitDefList c b) + qListSize Γ +
            (qSize (circuitPi c outWire) + qListSize Δ) + 1) + 4 +
          polyCost P0 Γ (circuitPi c outWire :: Δ)) + gStarSize dSigToPi) := by
    dsimp only [gStarSize, seqSize, qListSize]
    refine Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hS (Nat.le_refl _)) _) ?_
    dsimp only [P0, seqSize, qListSize]
    rw [qListSize_append]
  change gStarSize (.cut (circuitSigma c outWire)
    (isSigmaQ1_circuitSigmaAt c outWire c.maxFVar hqf) dSig.proof dSigToPi) ≤ BBody + P * A * M
  exact Nat.le_trans hStep hBound

/-- Exact `qSize` of `qIff (.fvar u) (.fvar v)`. -/
theorem qSize_qIff_fvar (u v : Nat) : qSize (qIff (.fvar u) (.fvar v)) = 7 := rfl

/-- Exact `qSize` of `qIff (.fvar u) .bot`. -/
theorem qSize_qIff_fvar_bot (u : Nat) : qSize (qIff (.fvar u) .bot) = 7 := rfl

/-- Exact `qSize` of `qIff (.and (.fvar u) (.fvar v)) .bot`. -/
theorem qSize_qIff_and_fvar_bot (u v : Nat) :
    qSize (qIff (.and (.fvar u) (.fvar v)) .bot) = 11 := rfl

/-- Relax the step-cost bound `PStep` of a `LeChain`. -/
def LeChain.monoP {Γ : List QForm} {W₁ W₂ N P₁ P₂ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} (ch : LeChain Γ u v N P₁) (hP : P₁ ≤ P₂) :
    LeChain Γ u v N P₂ where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base Γ' Δ' hSub := (ch.base Γ' Δ' hSub).mono (polyCost_mono hP Γ' Δ')
  step k hk Γ' Δ' hSub := (ch.step k hk Γ' Δ' hSub).mono (polyCost_mono hP Γ' Δ')

/-- Weaken the context of a `LeChain` along a subset inclusion `∀ a ∈ Γ, a ∈ Γ'`. -/
def LeChain.weaken {Γ Γ' : List QForm} {W₁ W₂ N PStep : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂}
    (ch : LeChain Γ u v N PStep) (hSub : ∀ a ∈ Γ, a ∈ Γ') : LeChain Γ' u v N PStep where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base Γ'' Δ' hSub' := ch.base Γ'' Δ' (fun a ha => hSub' a (hSub a ha))
  step k hk Γ'' Δ' hSub' := ch.step k hk Γ'' Δ' (fun a ha => hSub' a (hSub a ha))

/-- Transport a `LeChain Γ u₁ v₁ N P` across bitwise equalities `u₁ = u₂` and `v₁ = v₂` while
keeping the identical `wire` family. -/
def LeChain.congr {Γ : List QForm} {W₁ W₂ W₃ W₄ N PStep : Nat}
    {u₁ : BitVecQ W₁} {v₁ : BitVecQ W₂} {u₂ : BitVecQ W₃} {v₂ : BitVecQ W₄}
    (hu₁ : BitVecAtom u₁) (hv₁ : BitVecAtom v₁) (hu₂ : BitVecAtom u₂) (hv₂ : BitVecAtom v₂)
    (ch : LeChain Γ u₁ v₁ N PStep)
    (hU : ∀ k < N, bvBitEq u₁ u₂ k ∈ Γ) (hV : ∀ k < N, bvBitEq v₁ v₂ k ∈ Γ) :
    LeChain Γ u₂ v₂ N (PStep + 1500) where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base Γ' Δ' hSub := (ch.base Γ' Δ' hSub).mono (polyCost_mono (by omega) Γ' Δ')
  step k hk Γ' Δ' hSub := by
    let goal := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u₂ k) (bitAt v₂ k) (ch.wire k))
    let qS := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u₁ k) (bitAt v₁ k) (ch.wire k))
    have dS := ch.step k hk Γ' (goal :: Δ') hSub
    have dFin := g0StarBRuleR (k := 6)
      ![ch.wire (k + 1), ch.wire k, bitAt u₁ k, bitAt v₁ k, bitAt u₂ k, bitAt v₂ k]
      (fun r => by
        fin_cases r
        · exact (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
        · exact (ch.wire_atom k (Nat.le_of_lt hk)).1
        · exact isQFree_bitAt hu₁ k
        · exact isQFree_bitAt hv₁ k
        · exact isQFree_bitAt hu₂ k
        · exact isQFree_bitAt hv₂ k)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 2) (.var 3) (.var 1)),
       BoolForm.iff (.var 2) (.var 4), BoolForm.iff (.var 3) (.var 5)]
      (BoolForm.iff (.var 0) (bvLeStepBF (.var 4) (.var 5) (.var 1)))
      (qS :: Γ') Δ' (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hSub _ (hU k hk))
        · exact List.mem_cons_of_mem _ (hSub _ (hV k hk)))
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r
        · exact Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2
        · exact Nat.le_of_eq (ch.wire_atom k (Nat.le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hu₁ k)
        · exact Nat.le_of_eq (qSize_bitAt hv₁ k)
        · exact Nat.le_of_eq (qSize_bitAt hu₂ k)
        · exact Nat.le_of_eq (qSize_bitAt hv₂ k))
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
    have hSQF : IsQFree qS = true :=
      isQFree_qIff (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
        (isQFree_bvLeStepForm (isQFree_bitAt hu₁ k) (isQFree_bitAt hv₁ k)
          (ch.wire_atom k (Nat.le_of_lt hk)).1)
    have hSSz : qSize qS ≤ 30 := by
      dsimp only [qS]
      simp only [qIff, qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu₁ k) (qSize_bitAt hv₁ k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]
      omega
    have hGSz : qSize goal ≤ 30 := by
      dsimp only [goal]
      simp only [qIff, qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu₂ k) (qSize_bitAt hv₂ k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]
      omega
    exact ((g0StarBCut qS 30 hSQF hSSz dS (dFin.castRPoly rfl)).dropRPoly (Rsz := 30) hGSz).mono
      (polyCost_mono (by omega) Γ' Δ')

/-- Extend `bvEqList u v` in `Γ` to `accumList (bvBitEq u v) N` for any `N : Nat` (continuation style). -/
def g0StarB_bvEq_extend {W₁ W₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (N BCont : Nat) {Γ Δ : List QForm}
    (hEq : ∀ k < Nat.max W₁ W₂, bvBitEq u v k ∈ Γ)
    (dCont : GStarBounded 0 (accumList (bvBitEq u v) N ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (N * 1409 + 1401) Γ Δ) :=
  g0StarBAccumCuts (bvBitEq u v) (isQFree_bvBitEq hu hv) 1400 7 BCont N
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hv k))
    (fun k _ => g0StarB_bvBitEq_any hu hv _ _ (fun j hj => List.mem_append_right _ (hEq j hj)) k)
    dCont

/-- Defining Boolean formula for bit `k` of `addIsBitLenVec` in terms of `sufV = addSuffixOr`:
`¬suf[0]` at `k = 0`, and `suf[j] ∧ ¬suf[j + 1]` at `k = j + 1`. -/
def isBitLenStepForm {W : Nat} (sufV : BitVecQ W) : Nat → QForm
  | 0 => .neg (bitAt sufV 0)
  | j + 1 => .and (bitAt sufV j) (.neg (bitAt sufV (j + 1)))

/-- `isBitLenStepForm` is quantifier-free for atomic `sufV`. -/
theorem isQFree_isBitLenStepForm {W : Nat} {sufV : BitVecQ W} (hS : BitVecAtom sufV) :
    ∀ k, IsQFree (isBitLenStepForm sufV k) = true
  | 0 => by
      dsimp only [isBitLenStepForm]
      have h0 := isQFree_bitAt hS 0
      simp only [IsQFree, noQuant, lcQ] at h0 ⊢; exact h0
  | j + 1 => by
      dsimp only [isBitLenStepForm]
      have h1 := isQFree_bitAt hS j; have h2 := isQFree_bitAt hS (j + 1)
      simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `isBitLenStepForm` has `qSize ≤ 5` for atomic `sufV`. -/
theorem qSize_isBitLenStepForm_le {W : Nat} {sufV : BitVecQ W} (hS : BitVecAtom sufV) :
    ∀ k, qSize (isBitLenStepForm sufV k) ≤ 5
  | 0 => by simp only [isBitLenStepForm, qSize, qSize_bitAt hS 0]; omega
  | j + 1 => by simp only [isBitLenStepForm, qSize, qSize_bitAt hS j, qSize_bitAt hS (j + 1)]; omega

/-- Wire specification for `addIsBitLenAux` at every `a : Fin m` (`m ≤ W + 1`). -/
def g0StarB_addIsBitLenAux_wire {W : Nat} {c cTot : QCircuit}
    (suf : Fin W → Nat) (hsuf : ∀ j, suf j < c.size) :
    ∀ (m : Nat) (hm : m ≤ W + 1),
      (addIsBitLenAux c suf hsuf m hm).circuit.Extends cTot →
      ∀ {b : Nat} {Γ Δ : List QForm},
        (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) → (a : Fin m) →
        GStarBounded 0 Γ
          (qIff (.fvar (b + (addIsBitLenAux c suf hsuf m hm).wires a))
            (isBitLenStepForm (circuitBitVec b suf) a.val) :: Δ)
          (polyCost 3500 Γ Δ)
  | 0, _, _, _, _, _, _, a => Fin.elim0 a
  | k + 1, hk, hExt, b, Γ, Δ, hDef, a => by
      dsimp only [addIsBitLenAux] at hExt ⊢
      let rPrev := addIsBitLenAux c suf hsuf k (by omega)
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let rBit : CWire rPrev.circuit :=
        if h0 : k = 0 then
          if hW : 0 < W then
            addNeg rPrev.circuit (suf ⟨0, hW⟩) (Nat.lt_of_lt_of_le (hsuf ⟨0, hW⟩) h1)
          else addConstTrue rPrev.circuit
        else if hltW : k < W then
          let rN := addNeg rPrev.circuit (suf ⟨k, hltW⟩) (Nat.lt_of_lt_of_le (hsuf ⟨k, hltW⟩) h1)
          let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rN.ext)
          let rA := addAnd rN.circuit (suf ⟨k - 1, by omega⟩) rN.wire
            (Nat.lt_of_lt_of_le (hsuf ⟨k - 1, by omega⟩) (Nat.le_trans h1 h2)) rN.lt
          ⟨rA.circuit, rA.wire, rPrev.circuit.logicExtends_trans rN.ext rA.ext, rA.lt⟩
        else
          addCopy rPrev.circuit (suf ⟨k - 1, by omega⟩) (Nat.lt_of_lt_of_le (hsuf ⟨k - 1, by omega⟩) h1)
      have eBit : rBit.circuit.Extends cTot := hExt
      have ePrev : rPrev.circuit.Extends cTot :=
        rPrev.circuit.extends_trans (rPrev.circuit.extends_of_logicExtends rBit.ext) eBit
      if hak : a.val < k then
        exact (g0StarB_addIsBitLenAux_wire suf hsuf k (by omega) ePrev hDef ⟨a.val, hak⟩).castR
          (by simp only [hak, ↓reduceDIte])
      else
        cases a with
        | mk av hav =>
            dsimp only at hak
            have haeq : av = k := by omega
            subst haeq
            if h0 : av = 0 then
              subst h0
              if hW : 0 < W then
                have eNeg : (addNeg rPrev.circuit (suf ⟨0, hW⟩)
                    (Nat.lt_of_lt_of_le (hsuf ⟨0, hW⟩) h1)).circuit.Extends cTot := by
                  simpa only [rBit, ↓reduceDIte, hW] using eBit
                have mNeg := mem_addNeg eNeg hDef
                exact ((g0StarBRule (k := 2)
                  ![.fvar (b + (addNeg rPrev.circuit (suf ⟨0, hW⟩)
                      (Nat.lt_of_lt_of_le (hsuf ⟨0, hW⟩) h1)).wire),
                    .fvar (b + suf ⟨0, hW⟩)]
                  (fun r => by fin_cases r <;> rfl)
                  [BoolForm.iff (.var 0) (.neg (.var 1))]
                  (BoolForm.iff (.var 0) (.neg (.var 1))) Γ Δ (by decide)
                  (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact mNeg)
                  1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
                  ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR
                  (by
                    simp only [BoolForm.inst, Nat.lt_irrefl, hW, ↓reduceDIte,
                      isBitLenStepForm, bitAt, circuitBitVec]; rfl)).mono
                  (polyCost_mono (by omega) Γ Δ)
              else
                have eT : (addConstTrue rPrev.circuit).circuit.Extends cTot := by
                  simpa only [rBit, ↓reduceDIte, hW] using eBit
                have mT := mem_addConstTrue eT hDef
                exact ((g0StarBRule (k := 1) ![.fvar (b + (addConstTrue rPrev.circuit).wire)]
                  (fun r => by fin_cases r; rfl)
                  [BoolForm.iff (.var 0) .top] (BoolForm.iff (.var 0) (.neg .bot)) Γ Δ (by decide)
                  (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact mT)
                  1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
                  ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR
                  (by
                    simp only [BoolForm.inst, Nat.lt_irrefl, hW, ↓reduceDIte,
                      isBitLenStepForm, bitAt]; rfl)).mono
                  (polyCost_mono (by omega) Γ Δ)
            else
              cases av with
              | zero => exact absurd rfl h0
              | succ j =>
                  if hltW : j + 1 < W then
                    let rN := addNeg rPrev.circuit (suf ⟨j + 1, hltW⟩)
                      (Nat.lt_of_lt_of_le (hsuf ⟨j + 1, hltW⟩) h1)
                    let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rN.ext)
                    let rA := addAnd rN.circuit (suf ⟨j, by omega⟩) rN.wire
                      (Nat.lt_of_lt_of_le (hsuf ⟨j, by omega⟩) (Nat.le_trans h1 h2)) rN.lt
                    have eA : rA.circuit.Extends cTot := by
                      simpa only [rBit, h0, hltW, ↓reduceDIte, Nat.add_sub_cancel] using eBit
                    have eN : rN.circuit.Extends cTot :=
                      rN.circuit.extends_trans (rN.circuit.extends_of_logicExtends rA.ext) eA
                    have mN := mem_addNeg eN hDef; have mA := mem_addAnd eA hDef
                    exact ((g0StarBRule (k := 4)
                      ![.fvar (b + rA.wire), .fvar (b + suf ⟨j, by omega⟩),
                        .fvar (b + suf ⟨j + 1, hltW⟩), .fvar (b + rN.wire)]
                      (fun r => by fin_cases r <;> rfl)
                      [BoolForm.iff (.var 3) (.neg (.var 2)),
                       BoolForm.iff (.var 0) (.and (.var 1) (.var 3))]
                      (BoolForm.iff (.var 0) (.and (.var 1) (.neg (.var 2)))) Γ Δ (by decide)
                      (fun g hg => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                        rcases hg with rfl | rfl
                        · exact mN
                        · exact mA)
                      1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
                      ⟨(fun g hg => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                        rcases hg with rfl | rfl <;> decide), by decide⟩).castR
                      (by
                        have hjW : j < W := by omega
                        simp only [BoolForm.inst, Nat.lt_irrefl, h0, hltW, hjW, ↓reduceDIte,
                          isBitLenStepForm, bitAt, circuitBitVec, Nat.add_sub_cancel]; rfl)).mono
                      (polyCost_mono (by omega) Γ Δ)
                  else
                    have hjW : j < W := by omega
                    let rC := addCopy rPrev.circuit (suf ⟨j, hjW⟩) (Nat.lt_of_lt_of_le (hsuf ⟨j, hjW⟩) h1)
                    have eC : rC.circuit.Extends cTot := by
                      simpa only [rBit, h0, hltW, ↓reduceDIte, Nat.add_sub_cancel] using eBit
                    have mC := mem_addCopy eC hDef
                    exact ((g0StarBRule (k := 2) ![.fvar (b + rC.wire), .fvar (b + suf ⟨j, hjW⟩)]
                      (fun r => by fin_cases r <;> rfl)
                      [BoolForm.iff (.var 0) (.var 1)]
                      (BoolForm.iff (.var 0) (.and (.var 1) (.neg .bot))) Γ Δ (by decide)
                      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact mC)
                      1 (Nat.le_refl 1) (fun r => by fin_cases r <;> rfl) (by decide) (by decide)
                      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR
                      (by
                        simp only [BoolForm.inst, Nat.lt_irrefl, h0, hltW, hjW, ↓reduceDIte,
                          isBitLenStepForm, bitAt, circuitBitVec, Nat.add_sub_cancel]; rfl)).mono
                      (polyCost_mono (by omega) Γ Δ)

/-- Uniform `bitAt` specification of `addIsBitLenVec c ws hlt` for ALL `k : Nat` (including `k > W`). -/
def g0StarB_addIsBitLenVec_bit {W : Nat} {c cTot : QCircuit}
    (ws : Fin W → Nat) (hlt : ∀ j, ws j < c.size)
    (hExt : (addIsBitLenVec c ws hlt).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) (k : Nat) :
    GStarBounded 0 Γ
      (qIff (bitAt (circuitBitVec b (addIsBitLenVec c ws hlt).wires) k)
        (isBitLenStepForm (circuitBitVec b (addSuffixOr c ws hlt).wires) k) :: Δ)
      (polyCost 3500 Γ Δ) :=
  if hk : k < W + 1 then by
    dsimp only [addIsBitLenVec] at hExt ⊢
    let rSuf := addSuffixOr c ws hlt
    exact (g0StarB_addIsBitLenAux_wire rSuf.wires rSuf.lt (W + 1) (Nat.le_refl _) hExt hDef ⟨k, hk⟩).castR
      (by simp only [bitAt, circuitBitVec, hk, ↓reduceDIte]; rfl)
  else
    match k with
    | 0 => absurd (Nat.zero_lt_succ W) hk
    | j + 1 => by
        have hjW : ¬(j < W) := by omega
        have hj1W : ¬(j + 1 < W) := by omega
        exact ((g0StarBRule (k := 1) ![.bot] (fun r => by fin_cases r; rfl)
          [] (BoolForm.iff .bot (.and .bot (.neg .bot))) Γ Δ (by decide) (fun _ h => nomatch h)
          1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
          ⟨(fun _ h => nomatch h), by decide⟩).castR (by
            simp only [BoolForm.inst, isBitLenStepForm, bitAt, hk, hjW, hj1W, ↓reduceDIte]; rfl)).mono
          (polyCost_mono (by omega) Γ Δ)

/-- Mixed-width congruence for `addIsBitLenVec`: from `ws₁ = ws₂`, expose
`bvEqList (addIsBitLenVec ws₁) (addIsBitLenVec ws₂) ++ Γ` in `G_0^*` (continuation style). -/
def g0StarB_addIsBitLenVec_congr {W₁ W₂ : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {ws₁ : Fin W₁ → Nat} {ws₂ : Fin W₂ → Nat}
    {h₁ : ∀ j, ws₁ j < c₁.size} {h₂ : ∀ j, ws₂ j < c₂.size}
    (hExt₁ : (addIsBitLenVec c₁ ws₁ h₁).circuit.Extends cTot₁)
    (hExt₂ : (addIsBitLenVec c₂ ws₂ h₂).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hEq : ∀ k < Nat.max W₁ W₂, bvBitEq (circuitBitVec b₁ ws₁) (circuitBitVec b₂ ws₂) k ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b₁ (addIsBitLenVec c₁ ws₁ h₁).wires)
        (circuitBitVec b₂ (addIsBitLenVec c₂ ws₂ h₂).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((W₁ + W₂ + 2) * 20000 + 20000) Γ Δ) := by
  let rSuf₁ := addSuffixOr c₁ ws₁ h₁; let rSuf₂ := addSuffixOr c₂ ws₂ h₂
  have eSuf₁ : rSuf₁.circuit.Extends cTot₁ := by
    dsimp only [addIsBitLenVec] at hExt₁
    let rI := addIsBitLenAux rSuf₁.circuit rSuf₁.wires rSuf₁.lt (W₁ + 1) (Nat.le_refl _)
    exact rSuf₁.circuit.extends_trans (rSuf₁.circuit.extends_of_logicExtends rI.ext) hExt₁
  have eSuf₂ : rSuf₂.circuit.Extends cTot₂ := by
    dsimp only [addIsBitLenVec] at hExt₂
    let rI := addIsBitLenAux rSuf₂.circuit rSuf₂.wires rSuf₂.lt (W₂ + 1) (Nat.le_refl _)
    exact rSuf₂.circuit.extends_trans (rSuf₂.circuit.extends_of_logicExtends rI.ext) hExt₂
  let suf₁ := circuitBitVec b₁ rSuf₁.wires; let suf₂ := circuitBitVec b₂ rSuf₂.wires
  let out₁ := circuitBitVec b₁ (addIsBitLenVec c₁ ws₁ h₁).wires
  let out₂ := circuitBitVec b₂ (addIsBitLenVec c₂ ws₂ h₂).wires
  have hS₁ := bitVecAtom_circuitBitVec b₁ rSuf₁.wires
  have hS₂ := bitVecAtom_circuitBitVec b₂ rSuf₂.wires
  have hO₁ := bitVecAtom_circuitBitVec b₁ (addIsBitLenVec c₁ ws₁ h₁).wires
  have hO₂ := bitVecAtom_circuitBitVec b₂ (addIsBitLenVec c₂ ws₂ h₂).wires
  let N := Nat.max W₁ W₂
  let M := Nat.max (W₁ + 1) (W₂ + 1)
  let ΓS := bvEqList suf₁ suf₂ ++ Γ
  let BBits := BCont + polyCost (32 + N + N * 7) (bvEqList out₁ out₂ ++ ΓS) Δ +
    polyCost (M * (12500 + 7 + 2) + 12500 + 1) ΓS Δ
  let dBits : GStarBounded 0 ΓS Δ BBits :=
    g0StarBAccumCuts (bvBitEq out₁ out₂) (isQFree_bvBitEq hO₁ hO₂) 12500 7
      (BCont + polyCost (32 + N + N * 7) (bvEqList out₁ out₂ ++ ΓS) Δ) M
      (fun k _ => Nat.le_of_eq (qSize_bvBitEq hO₁ hO₂ k))
      (fun k _ => by
        let Γk := accumList (bvBitEq out₁ out₂) k ++ ΓS
        let goal := bvBitEq out₁ out₂ k
        let qB₁ := qIff (bitAt out₁ k) (isBitLenStepForm suf₁ k)
        let qB₂ := qIff (bitAt out₂ k) (isBitLenStepForm suf₂ k)
        have dB₁ := g0StarB_addIsBitLenVec_bit ws₁ h₁ hExt₁ (Γ := Γk) (Δ := goal :: Δ)
          (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (hDef₁ φ hφ))) k
        have dB₂ := g0StarB_addIsBitLenVec_bit ws₂ h₂ hExt₂ (Γ := qB₁ :: Γk) (Δ := goal :: Δ)
          (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (hDef₂ φ hφ)))) k
        have dCore : GStarBounded 0 (qB₂ :: qB₁ :: Γk) (goal :: Δ)
            (polyCost 5000 (qB₂ :: qB₁ :: Γk) (goal :: Δ)) := by
          cases k with
          | zero =>
              let qE0 := bvBitEq suf₁ suf₂ 0
              have dE0 := g0StarB_bvBitEq_any hS₁ hS₂ (qB₂ :: qB₁ :: Γk) (goal :: Δ)
                (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hj))))) 0
              have dFin := g0StarBRuleR (k := 4)
                ![bitAt out₁ 0, bitAt out₂ 0, bitAt suf₁ 0, bitAt suf₂ 0]
                (fun r => by
                  fin_cases r
                  · exact isQFree_bitAt hO₁ 0
                  · exact isQFree_bitAt hO₂ 0
                  · exact isQFree_bitAt hS₁ 0
                  · exact isQFree_bitAt hS₂ 0)
                [BoolForm.iff (.var 0) (.neg (.var 2)), BoolForm.iff (.var 1) (.neg (.var 3)),
                 BoolForm.iff (.var 2) (.var 3)]
                (BoolForm.iff (.var 0) (.var 1)) (qE0 :: qB₂ :: qB₁ :: Γk) Δ (by decide)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_self)
                1 (Nat.le_refl 1)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_of_eq (qSize_bitAt hO₁ 0)
                  · exact Nat.le_of_eq (qSize_bitAt hO₂ 0)
                  · exact Nat.le_of_eq (qSize_bitAt hS₁ 0)
                  · exact Nat.le_of_eq (qSize_bitAt hS₂ 0))
                (by decide) (by decide)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
              exact (g0StarBCut qE0 7 (isQFree_bvBitEq hS₁ hS₂ 0) (Nat.le_of_eq (qSize_bvBitEq hS₁ hS₂ 0))
                dE0 (dFin.castRPoly rfl)).mono (polyCost_mono (P₂ := 5000) (by omega) _ _)
          | succ j =>
              let qEj := bvBitEq suf₁ suf₂ j
              let qEj1 := bvBitEq suf₁ suf₂ (j + 1)
              have dEj := g0StarB_bvBitEq_any hS₁ hS₂ (qB₂ :: qB₁ :: Γk) (goal :: Δ)
                (fun i hi => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hi))))) j
              have dEj1 := g0StarB_bvBitEq_any hS₁ hS₂ (qEj :: qB₂ :: qB₁ :: Γk) (goal :: Δ)
                (fun i hi => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hi)))))) (j + 1)
              have dFin := g0StarBRuleR (k := 6)
                ![bitAt out₁ (j + 1), bitAt out₂ (j + 1), bitAt suf₁ j, bitAt suf₂ j,
                  bitAt suf₁ (j + 1), bitAt suf₂ (j + 1)]
                (fun r => by
                  fin_cases r <;> (first
                    | exact isQFree_bitAt hO₁ (j + 1) | exact isQFree_bitAt hO₂ (j + 1)
                    | exact isQFree_bitAt hS₁ j | exact isQFree_bitAt hS₂ j
                    | exact isQFree_bitAt hS₁ (j + 1) | exact isQFree_bitAt hS₂ (j + 1)))
                [BoolForm.iff (.var 0) (.and (.var 2) (.neg (.var 4))),
                 BoolForm.iff (.var 1) (.and (.var 3) (.neg (.var 5))),
                 BoolForm.iff (.var 2) (.var 3), BoolForm.iff (.var 4) (.var 5)]
                (BoolForm.iff (.var 0) (.var 1)) (qEj1 :: qEj :: qB₂ :: qB₁ :: Γk) Δ (by decide)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_self)
                1 (Nat.le_refl 1)
                (fun r => by
                  fin_cases r <;> (first
                    | exact Nat.le_of_eq (qSize_bitAt hO₁ (j + 1)) | exact Nat.le_of_eq (qSize_bitAt hO₂ (j + 1))
                    | exact Nat.le_of_eq (qSize_bitAt hS₁ j) | exact Nat.le_of_eq (qSize_bitAt hS₂ j)
                    | exact Nat.le_of_eq (qSize_bitAt hS₁ (j + 1)) | exact Nat.le_of_eq (qSize_bitAt hS₂ (j + 1))))
                (by decide) (by decide)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩
              exact (g0StarBCut qEj 7 (isQFree_bvBitEq hS₁ hS₂ j) (Nat.le_of_eq (qSize_bvBitEq hS₁ hS₂ j)) dEj
                (g0StarBCut qEj1 7 (isQFree_bvBitEq hS₁ hS₂ (j + 1)) (Nat.le_of_eq (qSize_bvBitEq hS₁ hS₂ (j + 1)))
                  dEj1 (dFin.castRPoly rfl))).mono (polyCost_mono (P₂ := 5000) (by omega) _ _)
        have hSz1 := qSize_isBitLenStepForm_le hS₁ k
        have hSz2 := qSize_isBitLenStepForm_le hS₂ k
        exact ((g0StarBCut qB₁ 18 (isQFree_qIff (isQFree_bitAt hO₁ k) (isQFree_isBitLenStepForm hS₁ k))
          (by dsimp only [qB₁, out₁, suf₁]; simp only [qIff, qSize, qSize_bitAt hO₁ k]; omega) dB₁
          (g0StarBCut qB₂ 18 (isQFree_qIff (isQFree_bitAt hO₂ k) (isQFree_isBitLenStepForm hS₂ k))
            (by dsimp only [qB₂, out₂, suf₂]; simp only [qIff, qSize, qSize_bitAt hO₂ k]; omega) dB₂
            dCore)).dropRPoly (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hO₁ hO₂ k))).mono
          (polyCost_mono (P₂ := 12500) (by omega) Γk Δ))
      (dCont.subsetPoly (K := N) (Q := N * 7)
        (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_append_right _ h2))
        (fun _ h => h)
        (by
          dsimp only [bvEqList, bvEqListN, out₁, out₂, suf₁, suf₂, ΓS, M, N]
          simp only [List.length_append, accumList_length]
          omega)
        (by
          have hq := qListSize_accumList_le (bvBitEq suf₁ suf₂) 7 N
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq hS₁ hS₂ k))
          dsimp only [bvEqList, bvEqListN, out₁, out₂, suf₁, suf₂, ΓS, M, N] at hq ⊢
          simp only [seqSize, qListSize_append] at hq ⊢; omega))
  let dAll := g0StarB_addSuffixOr_congr eSuf₁ eSuf₂ (Γ := Γ) (Δ := Δ) BBits hDef₁ hDef₂ hEq dBits
  refine dAll.mono ?_
  clear dAll dBits dCont
  let P := (W₁ + W₂ + 2) * 20000 + 20000
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let K := seqSize Γ Δ + P + 20
  let C1 := 32 + N + N * 7
  let C2 := M * (12500 + 7 + 2) + 12500 + 1
  let C3 := (N + 1) * 5500 + 5500
  have hNM : N ≤ W₁ + W₂ ∧ M ≤ W₁ + W₂ + 1 :=
    ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  have hP1 : polyCost C1 (bvEqList out₁ out₂ ++ ΓS) Δ ≤ C1 * A * K := by
    have hL : (bvEqList out₁ out₂ ++ bvEqList suf₁ suf₂).length + ([] : List QForm).length ≤ M + N := by
      dsimp only [out₁, out₂, suf₁, suf₂, M, N]
      simp only [bvEqList, bvEqListN, List.length_append, accumList_length, List.length_nil]; omega
    have hQ : qListSize (bvEqList out₁ out₂ ++ bvEqList suf₁ suf₂) + qListSize [] ≤ M * 7 + N * 7 := by
      have hq1 := qListSize_accumList_le (bvBitEq out₁ out₂) 7 M (fun k _ => Nat.le_of_eq (qSize_bvBitEq hO₁ hO₂ k))
      have hq2 := qListSize_accumList_le (bvBitEq suf₁ suf₂) 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hS₁ hS₂ k))
      dsimp only [out₁, out₂, suf₁, suf₂, M, N] at hq1 hq2 ⊢
      simp only [bvEqList, bvEqListN, qListSize_append, qListSize]; omega
    have hAssoc : bvEqList out₁ out₂ ++ ΓS = (bvEqList out₁ out₂ ++ bvEqList suf₁ suf₂) ++ Γ := by
      simp only [ΓS, List.append_assoc]
    rw [hAssoc]
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C1) (P₂ := P) Γ Δ (bvEqList out₁ out₂ ++ bvEqList suf₁ suf₂) [] hL hQ
        (by dsimp only [C1, P]; omega) (by dsimp only [C1, P]; omega)
  have hP2 : polyCost C2 ΓS Δ ≤ C2 * A * K := by
    have hL : (bvEqList suf₁ suf₂).length + ([] : List QForm).length ≤ N := by
      dsimp only [suf₁, suf₂, N]
      simp only [bvEqList, bvEqListN, accumList_length, List.length_nil]; omega
    have hQ : qListSize (bvEqList suf₁ suf₂) + qListSize [] ≤ N * 7 := by
      have hq2 := qListSize_accumList_le (bvBitEq suf₁ suf₂) 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hS₁ hS₂ k))
      dsimp only [suf₁, suf₂, N] at hq2 ⊢
      simpa only [bvEqList, bvEqListN, qListSize, Nat.add_zero] using hq2
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C2) (P₂ := P) Γ Δ (bvEqList suf₁ suf₂) [] hL hQ
        (by dsimp only [C2, P]; omega) (by dsimp only [C2, P]; omega)
  have hP3 : polyCost C3 Γ Δ ≤ C3 * A * K := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C3) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
        (by simp) (by simp [qListSize]) (by dsimp only [C3, P]; omega) (by dsimp only [C3, P]; omega)
  have hSum : C1 * A * K + C2 * A * K + C3 * A * K ≤ P * A * K := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right K (Nat.mul_le_mul_right A (by dsimp only [C1, C2, C3, P]; omega))
  dsimp only [polyCost]
  change BBits + polyCost C3 Γ Δ ≤ BCont + P * A * K
  dsimp only [BBits]
  rw [Nat.add_assoc, Nat.add_assoc]
  have h123 : polyCost C1 (bvEqList out₁ out₂ ++ ΓS) Δ + (polyCost C2 ΓS Δ + polyCost C3 Γ Δ) ≤ P * A * K := by
    rw [← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hP1 hP2) hP3) hSum
  exact Nat.add_le_add_left h123 BCont

/-- Tail-invariance for `addSmashBitInner`: if for every `k ∈ [m₀, m)` with `a * k = r`, the pair
conjunction `lenU[a] ∧ lenV[k]` is provably `.bot` in `G_0^*`, then `inner(m) ↔ inner(m₀)`. -/
def g0StarB_addSmashBitInner_tail {W₁ W₂ : Nat} {c cTot : QCircuit}
    {lenU : Fin (W₁ + 1) → Nat} {lenV : Fin (W₂ + 1) → Nat}
    {hU : ∀ i, lenU i < c.size} {hV : ∀ j, lenV j < c.size}
    (r a : Nat) (ha : a ≤ W₁) (m₀ : Nat) (hm₀ : m₀ ≤ W₂ + 1) :
    ∀ (m : Nat) (hm : m ≤ W₂ + 1),
      (addSmashBitInner c lenU lenV hU hV r a ha m hm).circuit.Extends cTot →
      ∀ {b : Nat} {Γ Δ : List QForm},
        (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) →
        (∀ (k : Nat) (hk : k < m), m₀ ≤ k → a * k = r →
          ∀ {Γ' Δ' : List QForm}, (∀ g ∈ Γ, g ∈ Γ') →
            GStarBounded 0 Γ'
              (qIff (.and (.fvar (b + lenU ⟨a, Nat.lt_succ_of_le ha⟩))
                (.fvar (b + lenV ⟨k, Nat.lt_of_lt_of_le hk hm⟩))) .bot :: Δ')
              (polyCost 3000 Γ' Δ')) →
        m₀ ≤ m →
        GStarBounded 0 Γ
          (qIff (.fvar (b + (addSmashBitInner c lenU lenV hU hV r a ha m hm).wire))
            (.fvar (b + (addSmashBitInner c lenU lenV hU hV r a ha m₀ hm₀).wire)) :: Δ)
          (polyCost ((m + 1) * 9000 + 2000) Γ Δ)
  | 0, hm, _, b, Γ, Δ, _, _, hm0 => by
      have h0 : m₀ = 0 := by omega
      subst h0
      exact (g0StarBRule (k := 1)
        ![.fvar (b + (addSmashBitInner c lenU lenV hU hV r a ha 0 hm).wire)]
        (fun i => by fin_cases i; rfl) [] (BoolForm.iff (.var 0) (.var 0)) Γ Δ (by decide)
        (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun i => by fin_cases i; rfl)
        (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).mono
        (polyCost_mono (by omega) Γ Δ)
  | k + 1, hm, hExt, b, Γ, Δ, hDef, hBot, hm0 => by
      if hk0 : k < m₀ then
        have heq : m₀ = k + 1 := by omega
        subst heq
        exact (g0StarBRule (k := 1)
          ![.fvar (b + (addSmashBitInner c lenU lenV hU hV r a ha (k + 1) hm).wire)]
          (fun i => by fin_cases i; rfl) [] (BoolForm.iff (.var 0) (.var 0)) Γ Δ (by decide)
          (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun i => by fin_cases i; rfl)
          (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).mono
          (polyCost_mono (by omega) Γ Δ)
      else
        dsimp only [addSmashBitInner] at hExt ⊢
        let rPrev := addSmashBitInner c lenU lenV hU hV r a ha k (by omega)
        if hmul : a * k = r then
          let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
          let rA := addAnd rPrev.circuit (lenU ⟨a, Nat.lt_succ_of_le ha⟩) (lenV ⟨k, by omega⟩)
            (Nat.lt_of_lt_of_le (hU _) h1) (Nat.lt_of_lt_of_le (hV _) h1)
          let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rA.ext)
          let rO := addOr rA.circuit rPrev.wire rA.wire (Nat.lt_of_lt_of_le rPrev.lt h2) rA.lt
          have eO : rO.circuit.Extends cTot := by simpa only [hmul, ↓reduceDIte] using hExt
          have eA : rA.circuit.Extends cTot :=
            rA.circuit.extends_trans (rA.circuit.extends_of_logicExtends rO.ext) eO
          have ePrev : rPrev.circuit.Extends cTot :=
            rPrev.circuit.extends_trans (rPrev.circuit.extends_of_logicExtends rA.ext) eA
          have mA := mem_addAnd eA hDef; have mO := mem_addOr eO hDef
          let w0 := (addSmashBitInner c lenU lenV hU hV r a ha m₀ hm₀).wire
          let goal := qIff (.fvar (b + rO.wire)) (.fvar (b + w0))
          let qPrev := qIff (.fvar (b + rPrev.wire)) (.fvar (b + w0))
          let pairF := QForm.and (.fvar (b + lenU ⟨a, Nat.lt_succ_of_le ha⟩))
            (.fvar (b + lenV ⟨k, by omega⟩))
          let qBot := qIff pairF .bot
          have dPrev := g0StarB_addSmashBitInner_tail r a ha m₀ hm₀ k (by omega) ePrev
            (Δ := goal :: Δ) hDef
            (fun j hj hj0 hmj {_ _} hSub => hBot j (Nat.lt_succ_of_lt hj) hj0 hmj hSub) (by omega)
          have dBot := hBot k (Nat.lt_succ_self k) (by omega) hmul
            (Γ' := qPrev :: Γ) (Δ' := goal :: Δ) (fun _ h => List.mem_cons_of_mem _ h)
          have dFin := g0StarBRuleR (k := 5)
            ![.fvar (b + rO.wire), .fvar (b + w0), .fvar (b + rPrev.wire),
              .fvar (b + rA.wire), pairF]
            (fun i => by fin_cases i <;> rfl)
            [BoolForm.iff (.var 3) (.var 4),
             BoolForm.iff (.var 0) (.or (.var 2) (.var 3)),
             BoolForm.iff (.var 2) (.var 1),
             BoolForm.iff (.var 4) .bot]
            (BoolForm.iff (.var 0) (.var 1))
            (qBot :: qPrev :: Γ) Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl | rfl
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mA)
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mO)
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self)
            3 (by decide)
            (fun i => by
              fin_cases i
              · change 1 ≤ 3; decide
              · change 1 ≤ 3; decide
              · change 1 ≤ 3; decide
              · change 1 ≤ 3; decide
              · change 3 ≤ 3; decide)
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩
          exact (((g0StarBCut qPrev 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dPrev
            (g0StarBCut qBot 11 rfl (Nat.le_of_eq (qSize_qIff_and_fvar_bot _ _)) dBot
              (dFin.castRPoly rfl))).dropRPoly
            (Rsz := 7) (Nat.le_of_eq (qSize_qIff_fvar _ _))).mono
            (polyCost_mono (by
              have hStep : (((k + 1) * 9000 + 2000) + (3000 + (400 * 3 + 1000) + 11 + 5) + 7 + 5) + 7 + 2 ≤
                  (k + 1 + 1) * 9000 + 2000 := by
                rw [Nat.add_mul, Nat.one_mul]; clear dPrev dBot dFin eO eA ePrev mA mO; omega
              exact hStep) Γ Δ)).castR (by simp only [hmul, ↓reduceDIte]; rfl)
        else
          have ePrev : rPrev.circuit.Extends cTot := by simpa only [hmul, ↓reduceDIte] using hExt
          exact ((g0StarB_addSmashBitInner_tail r a ha m₀ hm₀ k (by omega) ePrev hDef
            (fun j hj hj0 hmj {_ _} hSub => hBot j (Nat.lt_succ_of_lt hj) hj0 hmj hSub)
            (by omega)).castR (by simp only [hmul, ↓reduceDIte])).mono
            (polyCost_mono (by
              rw [Nat.add_mul (k + 1) 1 9000, Nat.one_mul]
              exact Nat.add_le_add_right (Nat.le_add_right _ _) 2000) Γ Δ)

/-- Zero-output lemma for `addSmashBitInner`: if every matching pair `a * k = r` (`k < m`) has
`lenU[a] ∧ lenV[k] ↔ .bot`, then `inner(m) ↔ .bot`. -/
def g0StarB_addSmashBitInner_bot {W₁ W₂ : Nat} {c cTot : QCircuit}
    {lenU : Fin (W₁ + 1) → Nat} {lenV : Fin (W₂ + 1) → Nat}
    {hU : ∀ i, lenU i < c.size} {hV : ∀ j, lenV j < c.size}
    (r a : Nat) (ha : a ≤ W₁) (m : Nat) (hm : m ≤ W₂ + 1)
    (hExt : (addSmashBitInner c lenU lenV hU hV r a ha m hm).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hBot : ∀ (k : Nat) (hk : k < m), a * k = r →
      ∀ {Γ' Δ' : List QForm}, (∀ g ∈ Γ, g ∈ Γ') →
        GStarBounded 0 Γ'
          (qIff (.and (.fvar (b + lenU ⟨a, Nat.lt_succ_of_le ha⟩))
            (.fvar (b + lenV ⟨k, Nat.lt_of_lt_of_le hk hm⟩))) .bot :: Δ')
          (polyCost 3000 Γ' Δ')) :
    GStarBounded 0 Γ
      (qIff (.fvar (b + (addSmashBitInner c lenU lenV hU hV r a ha m hm).wire)) .bot :: Δ)
      (polyCost ((m + 1) * 9000 + 4000) Γ Δ) := by
  have e0 : (addConstFalse c).circuit.Extends cTot := by
    have hSub : ∀ (n : Nat) (hn : n ≤ W₂ + 1),
        (addConstFalse c).circuit.Extends (addSmashBitInner c lenU lenV hU hV r a ha n hn).circuit := by
      intro n; induction n with
      | zero => intro _; exact (addConstFalse c).circuit.extends_refl
      | succ k ih =>
          intro hk; dsimp only [addSmashBitInner]
          let rPrev := addSmashBitInner c lenU lenV hU hV r a ha k (by omega)
          if hmul : a * k = r then
            simp only [hmul, ↓reduceDIte]
            let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
            let rA := addAnd rPrev.circuit (lenU ⟨a, Nat.lt_succ_of_le ha⟩) (lenV ⟨k, by omega⟩)
              (Nat.lt_of_lt_of_le (hU _) h1) (Nat.lt_of_lt_of_le (hV _) h1)
            let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rA.ext)
            let rO := addOr rA.circuit rPrev.wire rA.wire (Nat.lt_of_lt_of_le rPrev.lt h2) rA.lt
            exact (addConstFalse c).circuit.extends_trans (ih (by omega))
              (rPrev.circuit.extends_of_logicExtends (rPrev.circuit.logicExtends_trans rA.ext rO.ext))
          else
            simp only [hmul, ↓reduceDIte]; exact ih (by omega)
    exact (addConstFalse c).circuit.extends_trans (hSub m hm) hExt
  have mF := mem_addConstFalse e0 hDef
  let wm := (addSmashBitInner c lenU lenV hU hV r a ha m hm).wire
  let w0 := (addConstFalse c).wire
  let qTail := qIff (.fvar (b + wm)) (.fvar (b + w0))
  have dTail := g0StarB_addSmashBitInner_tail r a ha 0 (Nat.zero_le _) m hm hExt
    (Δ := qIff (.fvar (b + wm)) .bot :: Δ) hDef (fun k hk _ hmul {_ _} hSub => hBot k hk hmul hSub)
    (Nat.zero_le _)
  have dFin := g0StarBRuleR (k := 2) ![.fvar (b + wm), .fvar (b + w0)]
    (fun i => by fin_cases i <;> rfl)
    [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) .bot]
    (BoolForm.iff (.var 0) .bot) (qTail :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ mF)
    1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
    ⟨(fun g hg => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> decide),
     by decide⟩
  exact ((g0StarBCut qTail 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dTail (dFin.castRPoly rfl)).dropRPoly
    (Rsz := 7) (Nat.le_of_eq (qSize_qIff_fvar_bot _))).mono
    (polyCost_mono (by clear dTail dFin e0 mF; omega) Γ Δ)

/-- Lockstep congruence for `addSmashBitInner` across a common prefix `m ≤ min (W₂a + 1) (W₂b + 1)`. -/
def g0StarB_addSmashBitInner_sync {W₁a W₂a W₁b W₂b : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {lenU₁ : Fin (W₁a + 1) → Nat} {lenV₁ : Fin (W₂a + 1) → Nat}
    {lenU₂ : Fin (W₁b + 1) → Nat} {lenV₂ : Fin (W₂b + 1) → Nat}
    {hU₁ : ∀ i, lenU₁ i < c₁.size} {hV₁ : ∀ j, lenV₁ j < c₁.size}
    {hU₂ : ∀ i, lenU₂ i < c₂.size} {hV₂ : ∀ j, lenV₂ j < c₂.size}
    (r a : Nat) (ha₁ : a ≤ W₁a) (ha₂ : a ≤ W₁b) :
    ∀ (m : Nat) (hm₁ : m ≤ W₂a + 1) (hm₂ : m ≤ W₂b + 1),
      (addSmashBitInner c₁ lenU₁ lenV₁ hU₁ hV₁ r a ha₁ m hm₁).circuit.Extends cTot₁ →
      (addSmashBitInner c₂ lenU₂ lenV₂ hU₂ hV₂ r a ha₂ m hm₂).circuit.Extends cTot₂ →
      ∀ {b₁ b₂ : Nat} {Γ Δ : List QForm},
        (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) →
        (∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ) →
        qIff (.fvar (b₁ + lenU₁ ⟨a, Nat.lt_succ_of_le ha₁⟩))
          (.fvar (b₂ + lenU₂ ⟨a, Nat.lt_succ_of_le ha₂⟩)) ∈ Γ →
        (∀ (k : Nat) (hk : k < m),
          qIff (.fvar (b₁ + lenV₁ ⟨k, Nat.lt_of_lt_of_le hk hm₁⟩))
            (.fvar (b₂ + lenV₂ ⟨k, Nat.lt_of_lt_of_le hk hm₂⟩)) ∈ Γ) →
        GStarBounded 0 Γ
          (qIff (.fvar (b₁ + (addSmashBitInner c₁ lenU₁ lenV₁ hU₁ hV₁ r a ha₁ m hm₁).wire))
            (.fvar (b₂ + (addSmashBitInner c₂ lenU₂ lenV₂ hU₂ hV₂ r a ha₂ m hm₂).wire)) :: Δ)
          (polyCost ((m + 1) * 6000 + 2000) Γ Δ)
  | 0, _, _, e₁, e₂, b₁, b₂, Γ, Δ, hD₁, hD₂, _, _ => by
      dsimp only [addSmashBitInner] at e₁ e₂ ⊢
      have mF₁ := mem_addConstFalse e₁ hD₁; have mF₂ := mem_addConstFalse e₂ hD₂
      exact (g0StarBRule (k := 2)
        ![.fvar (b₁ + (addConstFalse c₁).wire), .fvar (b₂ + (addConstFalse c₂).wire)]
        (fun i => by fin_cases i <;> rfl)
        [BoolForm.iff (.var 0) .bot, BoolForm.iff (.var 1) .bot]
        (BoolForm.iff (.var 0) (.var 1)) Γ Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact mF₁
          · exact mF₂)
        1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide),
         by decide⟩).mono (polyCost_mono (by omega) Γ Δ)
  | k + 1, hm₁, hm₂, e₁, e₂, b₁, b₂, Γ, Δ, hD₁, hD₂, hEqU, hEqV => by
      dsimp only [addSmashBitInner] at e₁ e₂ ⊢
      let rP₁ := addSmashBitInner c₁ lenU₁ lenV₁ hU₁ hV₁ r a ha₁ k (by omega)
      let rP₂ := addSmashBitInner c₂ lenU₂ lenV₂ hU₂ hV₂ r a ha₂ k (by omega)
      if hmul : a * k = r then
        let h1₁ := c₁.size_le_of_extends (c₁.extends_of_logicExtends rP₁.ext)
        let rA₁ := addAnd rP₁.circuit (lenU₁ ⟨a, Nat.lt_succ_of_le ha₁⟩) (lenV₁ ⟨k, by omega⟩)
          (Nat.lt_of_lt_of_le (hU₁ _) h1₁) (Nat.lt_of_lt_of_le (hV₁ _) h1₁)
        let h2₁ := rP₁.circuit.size_le_of_extends (rP₁.circuit.extends_of_logicExtends rA₁.ext)
        let rO₁ := addOr rA₁.circuit rP₁.wire rA₁.wire (Nat.lt_of_lt_of_le rP₁.lt h2₁) rA₁.lt
        let h1₂ := c₂.size_le_of_extends (c₂.extends_of_logicExtends rP₂.ext)
        let rA₂ := addAnd rP₂.circuit (lenU₂ ⟨a, Nat.lt_succ_of_le ha₂⟩) (lenV₂ ⟨k, by omega⟩)
          (Nat.lt_of_lt_of_le (hU₂ _) h1₂) (Nat.lt_of_lt_of_le (hV₂ _) h1₂)
        let h2₂ := rP₂.circuit.size_le_of_extends (rP₂.circuit.extends_of_logicExtends rA₂.ext)
        let rO₂ := addOr rA₂.circuit rP₂.wire rA₂.wire (Nat.lt_of_lt_of_le rP₂.lt h2₂) rA₂.lt
        have eO₁ : rO₁.circuit.Extends cTot₁ := by simpa only [hmul, ↓reduceDIte] using e₁
        have eA₁ : rA₁.circuit.Extends cTot₁ :=
          rA₁.circuit.extends_trans (rA₁.circuit.extends_of_logicExtends rO₁.ext) eO₁
        have eP₁ : rP₁.circuit.Extends cTot₁ :=
          rP₁.circuit.extends_trans (rP₁.circuit.extends_of_logicExtends rA₁.ext) eA₁
        have eO₂ : rO₂.circuit.Extends cTot₂ := by simpa only [hmul, ↓reduceDIte] using e₂
        have eA₂ : rA₂.circuit.Extends cTot₂ :=
          rA₂.circuit.extends_trans (rA₂.circuit.extends_of_logicExtends rO₂.ext) eO₂
        have eP₂ : rP₂.circuit.Extends cTot₂ :=
          rP₂.circuit.extends_trans (rP₂.circuit.extends_of_logicExtends rA₂.ext) eA₂
        have mA₁ := mem_addAnd eA₁ hD₁; have mO₁ := mem_addOr eO₁ hD₁
        have mA₂ := mem_addAnd eA₂ hD₂; have mO₂ := mem_addOr eO₂ hD₂
        let goal := qIff (.fvar (b₁ + rO₁.wire)) (.fvar (b₂ + rO₂.wire))
        let qPrev := qIff (.fvar (b₁ + rP₁.wire)) (.fvar (b₂ + rP₂.wire))
        let qAnd := qIff (.fvar (b₁ + rA₁.wire)) (.fvar (b₂ + rA₂.wire))
        have dPrev := g0StarB_addSmashBitInner_sync r a ha₁ ha₂ k (by omega) (by omega) eP₁ eP₂
          (Δ := goal :: Δ) hD₁ hD₂ hEqU (fun j hj => hEqV j (Nat.lt_succ_of_lt hj))
        have dAnd := g0StarBRuleR (k := 6)
          ![.fvar (b₁ + rA₁.wire), .fvar (b₂ + rA₂.wire),
            .fvar (b₁ + lenU₁ ⟨a, Nat.lt_succ_of_le ha₁⟩),
            .fvar (b₂ + lenU₂ ⟨a, Nat.lt_succ_of_le ha₂⟩),
            .fvar (b₁ + lenV₁ ⟨k, by omega⟩), .fvar (b₂ + lenV₂ ⟨k, by omega⟩)]
          (fun i => by fin_cases i <;> rfl)
          [BoolForm.iff (.var 0) (.and (.var 2) (.var 4)),
           BoolForm.iff (.var 1) (.and (.var 3) (.var 5)),
           BoolForm.iff (.var 2) (.var 3), BoolForm.iff (.var 4) (.var 5)]
          (BoolForm.iff (.var 0) (.var 1)) (qPrev :: Γ) (goal :: Δ) (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ mA₁
            · exact List.mem_cons_of_mem _ mA₂
            · exact List.mem_cons_of_mem _ hEqU
            · exact List.mem_cons_of_mem _ (hEqV k (Nat.lt_succ_self k)))
          1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩
        have dOr := g0StarBRuleR (k := 6)
          ![.fvar (b₁ + rO₁.wire), .fvar (b₂ + rO₂.wire),
            .fvar (b₁ + rP₁.wire), .fvar (b₂ + rP₂.wire),
            .fvar (b₁ + rA₁.wire), .fvar (b₂ + rA₂.wire)]
          (fun i => by fin_cases i <;> rfl)
          [BoolForm.iff (.var 0) (.or (.var 2) (.var 4)),
           BoolForm.iff (.var 1) (.or (.var 3) (.var 5)),
           BoolForm.iff (.var 2) (.var 3), BoolForm.iff (.var 4) (.var 5)]
          (BoolForm.iff (.var 0) (.var 1)) (qAnd :: qPrev :: Γ) Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mO₁)
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mO₂)
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_self)
          1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩
        exact (((g0StarBCut qPrev 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dPrev
          (g0StarBCut qAnd 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _))
            (dAnd.dropRPoly (Rsz := 7) (Nat.le_of_eq (qSize_qIff_fvar _ _)))
            (dOr.castRPoly rfl))).dropRPoly (Rsz := 7) (Nat.le_of_eq (qSize_qIff_fvar _ _))).mono
          (polyCost_mono (by
            rw [Nat.add_mul (k + 1) 1 6000, Nat.one_mul]
            clear dPrev dAnd dOr eO₁ eA₁ eP₁ eO₂ eA₂ eP₂ mA₁ mO₁ mA₂ mO₂
            omega) Γ Δ)).castR (by simp only [hmul, ↓reduceDIte]; rfl)
      else
        have eP₁ : rP₁.circuit.Extends cTot₁ := by simpa only [hmul, ↓reduceDIte] using e₁
        have eP₂ : rP₂.circuit.Extends cTot₂ := by simpa only [hmul, ↓reduceDIte] using e₂
        exact ((g0StarB_addSmashBitInner_sync r a ha₁ ha₂ k (by omega) (by omega) eP₁ eP₂
          hD₁ hD₂ hEqU (fun j hj => hEqV j (Nat.lt_succ_of_lt hj))).castR
          (by simp only [hmul, ↓reduceDIte])).mono
          (polyCost_mono (by
            rw [Nat.add_mul (k + 1) 1 6000, Nat.one_mul]
            exact Nat.add_le_add_right (Nat.le_add_right _ _) 2000) Γ Δ)

/-- Extends monotonicity of `addSmashBitInner` along `m₀ ≤ m`. -/
theorem addSmashBitInner_extends_le {W₁ W₂ : Nat} (c : QCircuit)
    (lenU : Fin (W₁ + 1) → Nat) (lenV : Fin (W₂ + 1) → Nat)
    (hU : ∀ i, lenU i < c.size) (hV : ∀ j, lenV j < c.size)
    (r a : Nat) (ha : a ≤ W₁) {m₀ : Nat} (hm₀ : m₀ ≤ W₂ + 1) :
    ∀ (m : Nat) (hm : m ≤ W₂ + 1), m₀ ≤ m →
      (addSmashBitInner c lenU lenV hU hV r a ha m₀ hm₀).circuit.Extends
        (addSmashBitInner c lenU lenV hU hV r a ha m hm).circuit
  | 0, _, hm0 => by
      have h0 : m₀ = 0 := by omega
      subst h0; exact (addSmashBitInner c lenU lenV hU hV r a ha 0 _).circuit.extends_refl
  | k + 1, hm, hm0 => by
      if hk0 : k < m₀ then
        have heq : m₀ = k + 1 := by omega
        subst heq; exact (addSmashBitInner c lenU lenV hU hV r a ha (k + 1) hm).circuit.extends_refl
      else
        dsimp only [addSmashBitInner]
        let rPrev := addSmashBitInner c lenU lenV hU hV r a ha k (by omega)
        have ih := addSmashBitInner_extends_le c lenU lenV hU hV r a ha hm₀ k (by omega) (by omega)
        if hmul : a * k = r then
          simp only [hmul, ↓reduceDIte]
          let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
          let rA := addAnd rPrev.circuit (lenU ⟨a, Nat.lt_succ_of_le ha⟩) (lenV ⟨k, by omega⟩)
            (Nat.lt_of_lt_of_le (hU _) h1) (Nat.lt_of_lt_of_le (hV _) h1)
          let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rA.ext)
          let rO := addOr rA.circuit rPrev.wire rA.wire (Nat.lt_of_lt_of_le rPrev.lt h2) rA.lt
          exact (addSmashBitInner c lenU lenV hU hV r a ha m₀ hm₀).circuit.extends_trans ih
            (rPrev.circuit.extends_of_logicExtends (rPrev.circuit.logicExtends_trans rA.ext rO.ext))
        else
          simp only [hmul, ↓reduceDIte]; exact ih

/-- Full mixed-width congruence for `addSmashBitInner` at any `a ≤ min W₁a W₁b`. -/
def g0StarB_addSmashBitInner_congr {W₁a W₂a W₁b W₂b : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {lenU₁ : Fin (W₁a + 1) → Nat} {lenV₁ : Fin (W₂a + 1) → Nat}
    {lenU₂ : Fin (W₁b + 1) → Nat} {lenV₂ : Fin (W₂b + 1) → Nat}
    {hU₁ : ∀ i, lenU₁ i < c₁.size} {hV₁ : ∀ j, lenV₁ j < c₁.size}
    {hU₂ : ∀ i, lenU₂ i < c₂.size} {hV₂ : ∀ j, lenV₂ j < c₂.size}
    (r a : Nat) (ha₁ : a ≤ W₁a) (ha₂ : a ≤ W₁b)
    (e₁ : (addSmashBitInner c₁ lenU₁ lenV₁ hU₁ hV₁ r a ha₁ (W₂a + 1) (Nat.le_refl _)).circuit.Extends cTot₁)
    (e₂ : (addSmashBitInner c₂ lenU₂ lenV₂ hU₂ hV₂ r a ha₂ (W₂b + 1) (Nat.le_refl _)).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm}
    (hD₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (hD₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hEqU : bvBitEq (circuitBitVec b₁ lenU₁) (circuitBitVec b₂ lenU₂) a ∈ Γ)
    (hEqV : ∀ k < Nat.max (W₂a + 1) (W₂b + 1),
      bvBitEq (circuitBitVec b₁ lenV₁) (circuitBitVec b₂ lenV₂) k ∈ Γ) :
    GStarBounded 0 Γ
      (qIff
        (.fvar (b₁ + (addSmashBitInner c₁ lenU₁ lenV₁ hU₁ hV₁ r a ha₁ (W₂a + 1) (Nat.le_refl _)).wire))
        (.fvar (b₂ + (addSmashBitInner c₂ lenU₂ lenV₂ hU₂ hV₂ r a ha₂ (W₂b + 1) (Nat.le_refl _)).wire)) :: Δ)
      (polyCost ((W₂a + W₂b + 3) * 24000 + 10000) Γ Δ) := by
  let m₀ := Nat.min (W₂a + 1) (W₂b + 1)
  have hm₀₁ : m₀ ≤ W₂a + 1 := Nat.min_le_left _ _
  have hm₀₂ : m₀ ≤ W₂b + 1 := Nat.min_le_right _ _
  have em₀₁ := (addSmashBitInner c₁ lenU₁ lenV₁ hU₁ hV₁ r a ha₁ m₀ hm₀₁).circuit.extends_trans
    (addSmashBitInner_extends_le c₁ lenU₁ lenV₁ hU₁ hV₁ r a ha₁ hm₀₁ (W₂a + 1) (Nat.le_refl _) hm₀₁) e₁
  have em₀₂ := (addSmashBitInner c₂ lenU₂ lenV₂ hU₂ hV₂ r a ha₂ m₀ hm₀₂).circuit.extends_trans
    (addSmashBitInner_extends_le c₂ lenU₂ lenV₂ hU₂ hV₂ r a ha₂ hm₀₂ (W₂b + 1) (Nat.le_refl _) hm₀₂) e₂
  let w₁ := (addSmashBitInner c₁ lenU₁ lenV₁ hU₁ hV₁ r a ha₁ (W₂a + 1) (Nat.le_refl _)).wire
  let w₂ := (addSmashBitInner c₂ lenU₂ lenV₂ hU₂ hV₂ r a ha₂ (W₂b + 1) (Nat.le_refl _)).wire
  let w₁₀ := (addSmashBitInner c₁ lenU₁ lenV₁ hU₁ hV₁ r a ha₁ m₀ hm₀₁).wire
  let w₂₀ := (addSmashBitInner c₂ lenU₂ lenV₂ hU₂ hV₂ r a ha₂ m₀ hm₀₂).wire
  let goal := qIff (.fvar (b₁ + w₁)) (.fvar (b₂ + w₂))
  let qT₁ := qIff (.fvar (b₁ + w₁)) (.fvar (b₁ + w₁₀))
  let qT₂ := qIff (.fvar (b₂ + w₂)) (.fvar (b₂ + w₂₀))
  let qS := qIff (.fvar (b₁ + w₁₀)) (.fvar (b₂ + w₂₀))
  have hEqUW : qIff (.fvar (b₁ + lenU₁ ⟨a, Nat.lt_succ_of_le ha₁⟩))
      (.fvar (b₂ + lenU₂ ⟨a, Nat.lt_succ_of_le ha₂⟩)) ∈ Γ := by
    have ha1' : a < W₁a + 1 := Nat.lt_succ_of_le ha₁
    have ha2' : a < W₁b + 1 := Nat.lt_succ_of_le ha₂
    simpa only [bvBitEq, bitAt, circuitBitVec, ha1', ha2', ↓reduceDIte] using hEqU
  have dT₁ := g0StarB_addSmashBitInner_tail r a ha₁ m₀ hm₀₁ (W₂a + 1) (Nat.le_refl _) e₁
    (Δ := goal :: Δ) hD₁
    (fun k hk hk0 _ {Γ' Δ'} hSub => by
      have hk2 : ¬(k < W₂b + 1) := by
        simp only [m₀, Nat.min_def] at hk0; split at hk0 <;> omega
      have hkMax : k < Nat.max (W₂a + 1) (W₂b + 1) := Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)
      have hMem : qIff (.fvar (b₁ + lenV₁ ⟨k, hk⟩)) .bot ∈ Γ' := by
        have hv := hSub _ (hEqV k hkMax)
        simpa only [bvBitEq, bitAt, circuitBitVec, hk, hk2, ↓reduceDIte] using hv
      exact (g0StarBRule (k := 2)
        ![.fvar (b₁ + lenU₁ ⟨a, Nat.lt_succ_of_le ha₁⟩), .fvar (b₁ + lenV₁ ⟨k, hk⟩)]
        (fun i => by fin_cases i <;> rfl)
        [BoolForm.iff (.var 1) .bot] (BoolForm.iff (.and (.var 0) (.var 1)) .bot) Γ' Δ' (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hMem)
        1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).mono
        (polyCost_mono (by omega) Γ' Δ'))
    hm₀₁
  have dT₂ := g0StarB_addSmashBitInner_tail r a ha₂ m₀ hm₀₂ (W₂b + 1) (Nat.le_refl _) e₂
    (Γ := qT₁ :: Γ) (Δ := goal :: Δ)
    (fun φ hφ => List.mem_cons_of_mem _ (hD₂ φ hφ))
    (fun k hk hk0 _ {Γ' Δ'} hSub => by
      have hk1 : ¬(k < W₂a + 1) := by
        simp only [m₀, Nat.min_def] at hk0; split at hk0 <;> omega
      have hkMax : k < Nat.max (W₂a + 1) (W₂b + 1) := Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)
      have hMem : qIff .bot (.fvar (b₂ + lenV₂ ⟨k, hk⟩)) ∈ Γ' := by
        have hv := hSub _ (List.mem_cons_of_mem _ (hEqV k hkMax))
        simpa only [bvBitEq, bitAt, circuitBitVec, hk1, hk, ↓reduceDIte] using hv
      exact (g0StarBRule (k := 2)
        ![.fvar (b₂ + lenU₂ ⟨a, Nat.lt_succ_of_le ha₂⟩), .fvar (b₂ + lenV₂ ⟨k, hk⟩)]
        (fun i => by fin_cases i <;> rfl)
        [BoolForm.iff .bot (.var 1)] (BoolForm.iff (.and (.var 0) (.var 1)) .bot) Γ' Δ' (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hMem)
        1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).mono
        (polyCost_mono (by omega) Γ' Δ'))
    hm₀₂
  have dS := g0StarB_addSmashBitInner_sync r a ha₁ ha₂ m₀ hm₀₁ hm₀₂ em₀₁ em₀₂
    (Γ := qT₂ :: qT₁ :: Γ) (Δ := goal :: Δ)
    (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hD₁ φ hφ)))
    (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hD₂ φ hφ)))
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hEqUW))
    (fun k hk => by
      have hk1 : k < W₂a + 1 := Nat.lt_of_lt_of_le hk hm₀₁
      have hk2 : k < W₂b + 1 := Nat.lt_of_lt_of_le hk hm₀₂
      have hkMax : k < Nat.max (W₂a + 1) (W₂b + 1) := Nat.lt_of_lt_of_le hk1 (Nat.le_max_left _ _)
      have hv := hEqV k hkMax
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (by simpa only [bvBitEq, bitAt, circuitBitVec, hk1, hk2, ↓reduceDIte] using hv)))
  have dFin := g0StarBRuleR (k := 4)
    ![.fvar (b₁ + w₁), .fvar (b₂ + w₂), .fvar (b₁ + w₁₀), .fvar (b₂ + w₂₀)]
    (fun i => by fin_cases i <;> rfl)
    [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
    (BoolForm.iff (.var 0) (.var 1)) (qS :: qT₂ :: qT₁ :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self)
    1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide),
     by decide⟩
  have hStepB :
      (((W₂a + 1 + 1) * 9000 + 2000) +
        (((W₂b + 1 + 1) * 9000 + 2000) +
          (((m₀ + 1) * 6000 + 2000) + (400 * 1 + 1000) + 7 + 5) + 7 + 5) + 7 + 5) + 7 + 2 ≤
        (W₂a + W₂b + 3) * 24000 + 10000 := by
    have h1 : (W₂a + 1 + 1) * 9000 ≤ (W₂a + W₂b + 3) * 9000 :=
      Nat.mul_le_mul_right 9000 (by clear dT₁ dT₂ dS dFin em₀₁ em₀₂ hEqUW; omega)
    have h2 : (W₂b + 1 + 1) * 9000 ≤ (W₂a + W₂b + 3) * 9000 :=
      Nat.mul_le_mul_right 9000 (by clear dT₁ dT₂ dS dFin em₀₁ em₀₂ hEqUW h1; omega)
    have h3 : (m₀ + 1) * 6000 ≤ (W₂a + W₂b + 3) * 6000 :=
      Nat.mul_le_mul_right 6000 (by clear dT₁ dT₂ dS dFin em₀₁ em₀₂ hEqUW h1 h2; omega)
    have hD : (W₂a + W₂b + 3) * 24000 =
        (W₂a + W₂b + 3) * 9000 + (W₂a + W₂b + 3) * 9000 + (W₂a + W₂b + 3) * 6000 := by
      rw [← Nat.mul_add, ← Nat.mul_add]
    rw [hD]
    have hL : ∀ A B C X Y Z : Nat, A ≤ X → B ≤ Y → C ≤ Z →
        ((A + 2000) + ((B + 2000) + ((C + 2000) + (400 * 1 + 1000) + 7 + 5) + 7 + 5) + 7 + 5) + 7 + 2 ≤
          (X + Y + Z) + 10000 := by
      intro A B C X Y Z _ _ _; clear dT₁ dT₂ dS dFin em₀₁ em₀₂ hEqUW h1 h2 h3 hD; omega
    exact hL _ _ _ _ _ _ h1 h2 h3
  exact ((g0StarBCut qT₁ 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dT₁
    (g0StarBCut qT₂ 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dT₂
      (g0StarBCut qS 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dS (dFin.castRPoly rfl)))).dropRPoly
    (Rsz := 7) (Nat.le_of_eq (qSize_qIff_fvar _ _))).mono (polyCost_mono hStepB Γ Δ)

/-- Extends monotonicity of `addSmashBitOuter` along `m₀ ≤ m`. -/
theorem addSmashBitOuter_extends_le {W₁ W₂ : Nat} (c : QCircuit)
    (lenU : Fin (W₁ + 1) → Nat) (lenV : Fin (W₂ + 1) → Nat)
    (hU : ∀ i, lenU i < c.size) (hV : ∀ j, lenV j < c.size)
    (r : Nat) {m₀ : Nat} (hm₀ : m₀ ≤ W₁ + 1) :
    ∀ (m : Nat) (hm : m ≤ W₁ + 1), m₀ ≤ m →
      (addSmashBitOuter c lenU lenV hU hV r m₀ hm₀).circuit.Extends
        (addSmashBitOuter c lenU lenV hU hV r m hm).circuit
  | 0, _, hm0 => by
      have h0 : m₀ = 0 := by omega
      subst h0; exact (addSmashBitOuter c lenU lenV hU hV r 0 _).circuit.extends_refl
  | a + 1, hm, hm0 => by
      if ha0 : a < m₀ then
        have heq : m₀ = a + 1 := by omega
        subst heq; exact (addSmashBitOuter c lenU lenV hU hV r (a + 1) hm).circuit.extends_refl
      else
        dsimp only [addSmashBitOuter]
        let rPrev := addSmashBitOuter c lenU lenV hU hV r a (by omega)
        let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
        let rIn := addSmashBitInner rPrev.circuit lenU lenV
          (fun i => Nat.lt_of_lt_of_le (hU i) h1) (fun j => Nat.lt_of_lt_of_le (hV j) h1)
          r a (by omega) (W₂ + 1) (Nat.le_refl _)
        let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rIn.ext)
        let rO := addOr rIn.circuit rPrev.wire rIn.wire (Nat.lt_of_lt_of_le rPrev.lt h2) rIn.lt
        exact (addSmashBitOuter c lenU lenV hU hV r m₀ hm₀).circuit.extends_trans
          (addSmashBitOuter_extends_le c lenU lenV hU hV r hm₀ a (by omega) (by omega))
          (rPrev.circuit.extends_of_logicExtends (rPrev.circuit.logicExtends_trans rIn.ext rO.ext))

/-- Tail-invariance for `addSmashBitOuter`: if every matching `(a, k)` with `m₀ ≤ a < m` and
`a * k = r` has `lenU[a] ∧ lenV[k] ↔ .bot`, then `outer(m) ↔ outer(m₀)`. -/
def g0StarB_addSmashBitOuter_tail {W₁ W₂ : Nat} {c cTot : QCircuit}
    {lenU : Fin (W₁ + 1) → Nat} {lenV : Fin (W₂ + 1) → Nat}
    {hU : ∀ i, lenU i < c.size} {hV : ∀ j, lenV j < c.size}
    (r m₀ : Nat) (hm₀ : m₀ ≤ W₁ + 1) :
    ∀ (m : Nat) (hm : m ≤ W₁ + 1),
      (addSmashBitOuter c lenU lenV hU hV r m hm).circuit.Extends cTot →
      ∀ {b : Nat} {Γ Δ : List QForm},
        (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) →
        (∀ (a : Nat) (ha : a < m) (k : Nat) (hk : k < W₂ + 1), m₀ ≤ a → a * k = r →
          ∀ {Γ' Δ' : List QForm}, (∀ g ∈ Γ, g ∈ Γ') →
            GStarBounded 0 Γ'
              (qIff (.and (.fvar (b + lenU ⟨a, Nat.lt_of_lt_of_le ha hm⟩))
                (.fvar (b + lenV ⟨k, hk⟩))) .bot :: Δ')
              (polyCost 3000 Γ' Δ')) →
        m₀ ≤ m →
        GStarBounded 0 Γ
          (qIff (.fvar (b + (addSmashBitOuter c lenU lenV hU hV r m hm).wire))
            (.fvar (b + (addSmashBitOuter c lenU lenV hU hV r m₀ hm₀).wire)) :: Δ)
          (polyCost ((m + 1) * ((W₂ + 2) * 9000 + 7000) + 2000) Γ Δ)
  | 0, hm, _, b, Γ, Δ, _, _, hm0 => by
      have h0 : m₀ = 0 := by omega
      subst h0
      exact (g0StarBRule (k := 1)
        ![.fvar (b + (addSmashBitOuter c lenU lenV hU hV r 0 hm).wire)]
        (fun i => by fin_cases i; rfl) [] (BoolForm.iff (.var 0) (.var 0)) Γ Δ (by decide)
        (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun i => by fin_cases i; rfl)
        (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).mono
        (polyCost_mono (by omega) Γ Δ)
  | a + 1, hm, hExt, b, Γ, Δ, hDef, hBot, hm0 => by
      if ha0 : a < m₀ then
        have heq : m₀ = a + 1 := by omega
        subst heq
        exact (g0StarBRule (k := 1)
          ![.fvar (b + (addSmashBitOuter c lenU lenV hU hV r (a + 1) hm).wire)]
          (fun i => by fin_cases i; rfl) [] (BoolForm.iff (.var 0) (.var 0)) Γ Δ (by decide)
          (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun i => by fin_cases i; rfl)
          (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).mono
          (polyCost_mono (by omega) Γ Δ)
      else
        dsimp only [addSmashBitOuter] at hExt ⊢
        let rPrev := addSmashBitOuter c lenU lenV hU hV r a (by omega)
        let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
        let rIn := addSmashBitInner rPrev.circuit lenU lenV
          (fun i => Nat.lt_of_lt_of_le (hU i) h1) (fun j => Nat.lt_of_lt_of_le (hV j) h1)
          r a (by omega) (W₂ + 1) (Nat.le_refl _)
        let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rIn.ext)
        let rO := addOr rIn.circuit rPrev.wire rIn.wire (Nat.lt_of_lt_of_le rPrev.lt h2) rIn.lt
        have eO : rO.circuit.Extends cTot := hExt
        have eIn : rIn.circuit.Extends cTot :=
          rIn.circuit.extends_trans (rIn.circuit.extends_of_logicExtends rO.ext) eO
        have ePrev : rPrev.circuit.Extends cTot :=
          rPrev.circuit.extends_trans (rPrev.circuit.extends_of_logicExtends rIn.ext) eIn
        have mO := mem_addOr eO hDef
        let w0 := (addSmashBitOuter c lenU lenV hU hV r m₀ hm₀).wire
        let goal := qIff (.fvar (b + rO.wire)) (.fvar (b + w0))
        let qPrev := qIff (.fvar (b + rPrev.wire)) (.fvar (b + w0))
        let qIn := qIff (.fvar (b + rIn.wire)) .bot
        have dPrev := g0StarB_addSmashBitOuter_tail r m₀ hm₀ a (by omega) ePrev
          (Δ := goal :: Δ) hDef
          (fun a' ha' k hk ha0' hmul {_ _} hSub => hBot a' (Nat.lt_succ_of_lt ha') k hk ha0' hmul hSub)
          (by omega)
        have dIn := g0StarB_addSmashBitInner_bot r a (by omega) (W₂ + 1) (Nat.le_refl _) eIn
          (Γ := qPrev :: Γ) (Δ := goal :: Δ) (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ))
          (fun k hk hmul {_ _} hSub =>
            hBot a (Nat.lt_succ_self a) k hk (by omega) hmul (fun g hg => hSub g (List.mem_cons_of_mem _ hg)))
        have dFin := g0StarBRuleR (k := 4)
          ![.fvar (b + rO.wire), .fvar (b + w0), .fvar (b + rPrev.wire), .fvar (b + rIn.wire)]
          (fun i => by fin_cases i <;> rfl)
          [BoolForm.iff (.var 0) (.or (.var 2) (.var 3)),
           BoolForm.iff (.var 2) (.var 1), BoolForm.iff (.var 3) .bot]
          (BoolForm.iff (.var 0) (.var 1)) (qIn :: qPrev :: Γ) Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mO)
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_self)
          1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide),
           by decide⟩
        exact ((g0StarBCut qPrev 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dPrev
          (g0StarBCut qIn 7 rfl (Nat.le_of_eq (qSize_qIff_fvar_bot _)) dIn
            (dFin.castRPoly rfl))).dropRPoly
          (Rsz := 7) (Nat.le_of_eq (qSize_qIff_fvar _ _))).mono (polyCost_mono (by
            have hEqW : (W₂ + 1 + 1) * 9000 = (W₂ + 2) * 9000 := rfl
            rw [hEqW, Nat.add_mul (a + 1) 1 ((W₂ + 2) * 9000 + 7000), Nat.one_mul]
            set P := (a + 1) * ((W₂ + 2) * 9000 + 7000)
            set U := (W₂ + 2) * 9000
            have hEqL : ((P + 2000) + ((U + 4000) + (400 * 1 + 1000) + 7 + 5) + 7 + 5) + 7 + 2 =
                (P + U) + (2000 + (4000 + (400 * 1 + 1000) + 7 + 5 + 7 + 5 + 7 + 2)) := by
              simp only [Nat.add_assoc, Nat.add_left_comm]
            have hEqR : (P + (U + 7000)) + 2000 = (P + U) + (7000 + 2000) := by
              simp only [Nat.add_assoc]
            rw [hEqL, hEqR]
            exact Nat.add_le_add_left (by decide) (P + U)) Γ Δ)

/-- Zero-output lemma for `addSmashBitOuter`: if every matching `(a, k)` with `a < m`, `k ≤ W₂`, and
`a * k = r` has `lenU[a] ∧ lenV[k] ↔ .bot`, then `outer(m) ↔ .bot`. -/
def g0StarB_addSmashBitOuter_bot {W₁ W₂ : Nat} {c cTot : QCircuit}
    {lenU : Fin (W₁ + 1) → Nat} {lenV : Fin (W₂ + 1) → Nat}
    {hU : ∀ i, lenU i < c.size} {hV : ∀ j, lenV j < c.size}
    (r m : Nat) (hm : m ≤ W₁ + 1)
    (hExt : (addSmashBitOuter c lenU lenV hU hV r m hm).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hBot : ∀ (a : Nat) (ha : a < m) (k : Nat) (hk : k < W₂ + 1), a * k = r →
      ∀ {Γ' Δ' : List QForm}, (∀ g ∈ Γ, g ∈ Γ') →
        GStarBounded 0 Γ'
          (qIff (.and (.fvar (b + lenU ⟨a, Nat.lt_of_lt_of_le ha hm⟩))
            (.fvar (b + lenV ⟨k, hk⟩))) .bot :: Δ')
          (polyCost 3000 Γ' Δ')) :
    GStarBounded 0 Γ
      (qIff (.fvar (b + (addSmashBitOuter c lenU lenV hU hV r m hm).wire)) .bot :: Δ)
      (polyCost ((m + 1) * ((W₂ + 2) * 9000 + 7000) + 5000) Γ Δ) := by
  have e0 : (addConstFalse c).circuit.Extends cTot :=
    (addConstFalse c).circuit.extends_trans
      (addSmashBitOuter_extends_le c lenU lenV hU hV r (Nat.zero_le _) m hm (Nat.zero_le _)) hExt
  have mF := mem_addConstFalse e0 hDef
  let wm := (addSmashBitOuter c lenU lenV hU hV r m hm).wire
  let w0 := (addConstFalse c).wire
  let qTail := qIff (.fvar (b + wm)) (.fvar (b + w0))
  have dTail := g0StarB_addSmashBitOuter_tail r 0 (Nat.zero_le _) m hm hExt
    (Δ := qIff (.fvar (b + wm)) .bot :: Δ) hDef
    (fun a ha k hk _ hmul {_ _} hSub => hBot a ha k hk hmul hSub) (Nat.zero_le _)
  have dFin := g0StarBRuleR (k := 2) ![.fvar (b + wm), .fvar (b + w0)]
    (fun i => by fin_cases i <;> rfl)
    [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) .bot]
    (BoolForm.iff (.var 0) .bot) (qTail :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ mF)
    1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
    ⟨(fun g hg => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hg; rcases hg with rfl | rfl <;> decide),
     by decide⟩
  exact ((g0StarBCut qTail 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dTail (dFin.castRPoly rfl)).dropRPoly
    (Rsz := 7) (Nat.le_of_eq (qSize_qIff_fvar_bot _))).mono
    (polyCost_mono (by clear dTail dFin e0 mF; omega) Γ Δ)

/-- Lockstep congruence for `addSmashBitOuter` across `m ≤ min (W₁a + 1) (W₁b + 1)`. -/
def g0StarB_addSmashBitOuter_sync {W₁a W₂a W₁b W₂b : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {lenU₁ : Fin (W₁a + 1) → Nat} {lenV₁ : Fin (W₂a + 1) → Nat}
    {lenU₂ : Fin (W₁b + 1) → Nat} {lenV₂ : Fin (W₂b + 1) → Nat}
    {hU₁ : ∀ i, lenU₁ i < c₁.size} {hV₁ : ∀ j, lenV₁ j < c₁.size}
    {hU₂ : ∀ i, lenU₂ i < c₂.size} {hV₂ : ∀ j, lenV₂ j < c₂.size}
    (r : Nat) :
    ∀ (m : Nat) (hm₁ : m ≤ W₁a + 1) (hm₂ : m ≤ W₁b + 1),
      (addSmashBitOuter c₁ lenU₁ lenV₁ hU₁ hV₁ r m hm₁).circuit.Extends cTot₁ →
      (addSmashBitOuter c₂ lenU₂ lenV₂ hU₂ hV₂ r m hm₂).circuit.Extends cTot₂ →
      ∀ {b₁ b₂ : Nat} {Γ Δ : List QForm},
        (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) →
        (∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ) →
        (∀ a < m, bvBitEq (circuitBitVec b₁ lenU₁) (circuitBitVec b₂ lenU₂) a ∈ Γ) →
        (∀ k < Nat.max (W₂a + 1) (W₂b + 1),
          bvBitEq (circuitBitVec b₁ lenV₁) (circuitBitVec b₂ lenV₂) k ∈ Γ) →
        GStarBounded 0 Γ
          (qIff (.fvar (b₁ + (addSmashBitOuter c₁ lenU₁ lenV₁ hU₁ hV₁ r m hm₁).wire))
            (.fvar (b₂ + (addSmashBitOuter c₂ lenU₂ lenV₂ hU₂ hV₂ r m hm₂).wire)) :: Δ)
          (polyCost ((m + 1) * ((W₂a + W₂b + 3) * 24000 + 13000) + 2000) Γ Δ)
  | 0, _, _, e₁, e₂, b₁, b₂, Γ, Δ, hD₁, hD₂, _, _ => by
      dsimp only [addSmashBitOuter] at e₁ e₂ ⊢
      have mF₁ := mem_addConstFalse e₁ hD₁; have mF₂ := mem_addConstFalse e₂ hD₂
      exact (g0StarBRule (k := 2)
        ![.fvar (b₁ + (addConstFalse c₁).wire), .fvar (b₂ + (addConstFalse c₂).wire)]
        (fun i => by fin_cases i <;> rfl)
        [BoolForm.iff (.var 0) .bot, BoolForm.iff (.var 1) .bot]
        (BoolForm.iff (.var 0) (.var 1)) Γ Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact mF₁
          · exact mF₂)
        1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide),
         by decide⟩).mono (polyCost_mono (by omega) Γ Δ)
  | a + 1, hm₁, hm₂, e₁, e₂, b₁, b₂, Γ, Δ, hD₁, hD₂, hEqU, hEqV => by
      dsimp only [addSmashBitOuter] at e₁ e₂ ⊢
      let rP₁ := addSmashBitOuter c₁ lenU₁ lenV₁ hU₁ hV₁ r a (by omega)
      let h1₁ := c₁.size_le_of_extends (c₁.extends_of_logicExtends rP₁.ext)
      let rIn₁ := addSmashBitInner rP₁.circuit lenU₁ lenV₁
        (fun i => Nat.lt_of_lt_of_le (hU₁ i) h1₁) (fun j => Nat.lt_of_lt_of_le (hV₁ j) h1₁)
        r a (by omega) (W₂a + 1) (Nat.le_refl _)
      let h2₁ := rP₁.circuit.size_le_of_extends (rP₁.circuit.extends_of_logicExtends rIn₁.ext)
      let rO₁ := addOr rIn₁.circuit rP₁.wire rIn₁.wire (Nat.lt_of_lt_of_le rP₁.lt h2₁) rIn₁.lt
      let rP₂ := addSmashBitOuter c₂ lenU₂ lenV₂ hU₂ hV₂ r a (by omega)
      let h1₂ := c₂.size_le_of_extends (c₂.extends_of_logicExtends rP₂.ext)
      let rIn₂ := addSmashBitInner rP₂.circuit lenU₂ lenV₂
        (fun i => Nat.lt_of_lt_of_le (hU₂ i) h1₂) (fun j => Nat.lt_of_lt_of_le (hV₂ j) h1₂)
        r a (by omega) (W₂b + 1) (Nat.le_refl _)
      let h2₂ := rP₂.circuit.size_le_of_extends (rP₂.circuit.extends_of_logicExtends rIn₂.ext)
      let rO₂ := addOr rIn₂.circuit rP₂.wire rIn₂.wire (Nat.lt_of_lt_of_le rP₂.lt h2₂) rIn₂.lt
      have eIn₁ : rIn₁.circuit.Extends cTot₁ :=
        rIn₁.circuit.extends_trans (rIn₁.circuit.extends_of_logicExtends rO₁.ext) e₁
      have eP₁ : rP₁.circuit.Extends cTot₁ :=
        rP₁.circuit.extends_trans (rP₁.circuit.extends_of_logicExtends rIn₁.ext) eIn₁
      have eIn₂ : rIn₂.circuit.Extends cTot₂ :=
        rIn₂.circuit.extends_trans (rIn₂.circuit.extends_of_logicExtends rO₂.ext) e₂
      have eP₂ : rP₂.circuit.Extends cTot₂ :=
        rP₂.circuit.extends_trans (rP₂.circuit.extends_of_logicExtends rIn₂.ext) eIn₂
      have mO₁ := mem_addOr e₁ hD₁; have mO₂ := mem_addOr e₂ hD₂
      let goal := qIff (.fvar (b₁ + rO₁.wire)) (.fvar (b₂ + rO₂.wire))
      let qPrev := qIff (.fvar (b₁ + rP₁.wire)) (.fvar (b₂ + rP₂.wire))
      let qIn := qIff (.fvar (b₁ + rIn₁.wire)) (.fvar (b₂ + rIn₂.wire))
      have dPrev := g0StarB_addSmashBitOuter_sync r a (by omega) (by omega) eP₁ eP₂
        (Δ := goal :: Δ) hD₁ hD₂ (fun i hi => hEqU i (Nat.lt_succ_of_lt hi)) hEqV
      have dIn := g0StarB_addSmashBitInner_congr r a (by omega) (by omega) eIn₁ eIn₂
        (Γ := qPrev :: Γ) (Δ := goal :: Δ)
        (fun φ hφ => List.mem_cons_of_mem _ (hD₁ φ hφ))
        (fun φ hφ => List.mem_cons_of_mem _ (hD₂ φ hφ))
        (List.mem_cons_of_mem _ (hEqU a (Nat.lt_succ_self a)))
        (fun k hk => List.mem_cons_of_mem _ (hEqV k hk))
      have dFin := g0StarBRuleR (k := 6)
        ![.fvar (b₁ + rO₁.wire), .fvar (b₂ + rO₂.wire),
          .fvar (b₁ + rP₁.wire), .fvar (b₂ + rP₂.wire),
          .fvar (b₁ + rIn₁.wire), .fvar (b₂ + rIn₂.wire)]
        (fun i => by fin_cases i <;> rfl)
        [BoolForm.iff (.var 0) (.or (.var 2) (.var 4)),
         BoolForm.iff (.var 1) (.or (.var 3) (.var 5)),
         BoolForm.iff (.var 2) (.var 3), BoolForm.iff (.var 4) (.var 5)]
        (BoolForm.iff (.var 0) (.var 1)) (qIn :: qPrev :: Γ) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mO₁)
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mO₂)
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self)
        1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩
      exact ((g0StarBCut qPrev 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dPrev
        (g0StarBCut qIn 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dIn
          (dFin.castRPoly rfl))).dropRPoly
        (Rsz := 7) (Nat.le_of_eq (qSize_qIff_fvar _ _))).mono (polyCost_mono (by
          rw [Nat.add_mul (a + 1) 1 ((W₂a + W₂b + 3) * 24000 + 13000), Nat.one_mul]
          set P := (a + 1) * ((W₂a + W₂b + 3) * 24000 + 13000)
          set U := (W₂a + W₂b + 3) * 24000
          have hEqL : ((P + 2000) + ((U + 10000) + (400 * 1 + 1000) + 7 + 5) + 7 + 5) + 7 + 2 =
              (P + U) + (2000 + (10000 + (400 * 1 + 1000) + 7 + 5 + 7 + 5 + 7 + 2)) := by
            simp only [Nat.add_assoc, Nat.add_left_comm]
          have hEqR : (P + (U + 13000)) + 2000 = (P + U) + (13000 + 2000) := by
            simp only [Nat.add_assoc]
          rw [hEqL, hEqR]
          exact Nat.add_le_add_left (by decide) (P + U)) Γ Δ)

/-- Pure index helper for `Nat.min` tail bounds (`Nat.min A B ≤ a → a < A → ¬(a < B)`). -/
theorem not_lt_right_of_min_le {A B a : Nat} (ha0 : Nat.min A B ≤ a) (ha : a < A) : ¬(a < B) := by
  simp only [Nat.min_def] at ha0; split at ha0 <;> omega

/-- Pure index helper for `Nat.min` tail bounds (`Nat.min A B ≤ a → a < B → ¬(a < A)`). -/
theorem not_lt_left_of_min_le {A B a : Nat} (ha0 : Nat.min A B ≤ a) (ha : a < B) : ¬(a < A) := by
  simp only [Nat.min_def] at ha0; split at ha0 <;> omega

/-- Bound `(u + 2) * 9000 + 7000 ≤ (u + v + 3) * 16000` without `omega` on right multipliers. -/
theorem mul_9000_add_7000_le_16000 (u v : Nat) (huv : u ≤ u + v) :
    (u + 2) * 9000 + 7000 ≤ (u + v + 3) * 16000 := by
  have h1 : (u + 2) * 9000 ≤ (u + v + 2) * 9000 :=
    Nat.mul_le_mul_right 9000 (Nat.add_le_add_right huv 2)
  have h2 : (u + v + 2) * 9000 ≤ (u + v + 2) * 16000 :=
    Nat.mul_le_mul_left (u + v + 2) (by decide)
  have h3 : (u + v + 3) * 16000 = (u + v + 2) * 16000 + 16000 := by
    show ((u + v + 2) + 1) * 16000 = _
    rw [Nat.add_mul, Nat.one_mul]
  rw [h3]
  exact Nat.add_le_add (Nat.le_trans h1 h2) (by decide)

/-- Pure budget arithmetic helper for `g0StarB_addSmashBitOuter_congr` (zero `let` bindings). -/
theorem smashBitOuter_congr_arith (W₁a W₂a W₁b W₂b m₀ : Nat) (hm₀₁ : m₀ ≤ W₁a + 1) :
    (((W₁a + 1 + 1) * ((W₂a + 2) * 9000 + 7000) + 2000) +
      (((W₁b + 1 + 1) * ((W₂b + 2) * 9000 + 7000) + 2000) +
        (((m₀ + 1) * ((W₂a + W₂b + 3) * 24000 + 13000) + 2000) +
          (400 * 1 + 1000) + 7 + 5) + 7 + 5) + 7 + 5) + 7 + 2 ≤
      (W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000 := by
  have hm1 : (W₁a + 1 + 1) * ((W₂a + 2) * 9000 + 7000) ≤
      (W₁a + W₁b + 3) * ((W₂a + W₂b + 3) * 16000) :=
    Nat.mul_le_mul (by omega) (mul_9000_add_7000_le_16000 W₂a W₂b (Nat.le_add_right _ _))
  have hm2 : (W₁b + 1 + 1) * ((W₂b + 2) * 9000 + 7000) ≤
      (W₁a + W₁b + 3) * ((W₂a + W₂b + 3) * 16000) :=
    Nat.mul_le_mul (by omega) (by
      rw [Nat.add_comm W₂a W₂b]
      exact mul_9000_add_7000_le_16000 W₂b W₂a (Nat.le_add_right _ _))
  have hm3 : (m₀ + 1) * ((W₂a + W₂b + 3) * 24000 + 13000) ≤
      (W₁a + W₁b + 3) * ((W₂a + W₂b + 3) * 29000) := by
    refine Nat.mul_le_mul (by omega) ?_
    have hD : (W₂a + W₂b + 3) * 29000 = (W₂a + W₂b + 3) * 24000 + (W₂a + W₂b + 3) * 5000 := by
      rw [← Nat.mul_add, show 24000 + 5000 = 29000 from by decide]
    have h5 : 13000 ≤ (W₂a + W₂b + 3) * 5000 :=
      Nat.le_trans (by decide : 13000 ≤ 3 * 5000) (Nat.mul_le_mul_right 5000 (by omega))
    rw [hD]; exact Nat.add_le_add_left h5 _
  rw [← Nat.mul_assoc] at hm1 hm2 hm3
  have hProd : 1 ≤ (W₁a + W₁b + 3) * (W₂a + W₂b + 3) :=
    Nat.le_trans (by decide : 1 ≤ 3 * 3) (Nat.mul_le_mul (by omega) (by omega))
  set Z := (W₁a + W₁b + 3) * (W₂a + W₂b + 3)
  have hSum : Z * 16000 + Z * 16000 + Z * 29000 + 8000 ≤ Z * 70000 := by
    have h8 : 8000 ≤ Z * 9000 :=
      Nat.le_trans (by decide : 8000 ≤ 1 * 9000) (Nat.mul_le_mul_right 9000 hProd)
    have hAdd := Nat.add_le_add_left h8 (Z * 16000 + Z * 16000 + Z * 29000)
    have hMul : Z * 16000 + Z * 16000 + Z * 29000 + Z * 9000 = Z * 70000 := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
        show 16000 + 16000 + 29000 + 9000 = 70000 from by decide]
    rw [← hMul]; exact hAdd
  set X₁ := (W₁a + 1 + 1) * ((W₂a + 2) * 9000 + 7000)
  set X₂ := (W₁b + 1 + 1) * ((W₂b + 2) * 9000 + 7000)
  set X₃ := (m₀ + 1) * ((W₂a + W₂b + 3) * 24000 + 13000)
  have hEq : ((X₁ + 2000) + ((X₂ + 2000) + ((X₃ + 2000) + (400 * 1 + 1000) + 7 + 5) + 7 + 5) + 7 + 5) + 7 + 2 =
      (X₁ + X₂ + X₃) + (2000 + (2000 + (2000 + (400 * 1 + 1000) + 7 + 5 + 7 + 5) + 7 + 5) + 7 + 2) := by
    simp only [Nat.add_assoc, Nat.add_left_comm]
  rw [hEq]
  exact Nat.le_trans
    (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hm1 hm2) hm3)
      (by decide : 2000 + (2000 + (2000 + (400 * 1 + 1000) + 7 + 5 + 7 + 5) + 7 + 5) + 7 + 2 ≤ 8000))
    hSum

/-- Full mixed-width congruence for `addSmashBitOuter` at bit `r`. -/
def g0StarB_addSmashBitOuter_congr {W₁a W₂a W₁b W₂b : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {lenU₁ : Fin (W₁a + 1) → Nat} {lenV₁ : Fin (W₂a + 1) → Nat}
    {lenU₂ : Fin (W₁b + 1) → Nat} {lenV₂ : Fin (W₂b + 1) → Nat}
    {hU₁ : ∀ i, lenU₁ i < c₁.size} {hV₁ : ∀ j, lenV₁ j < c₁.size}
    {hU₂ : ∀ i, lenU₂ i < c₂.size} {hV₂ : ∀ j, lenV₂ j < c₂.size}
    (r : Nat)
    (e₁ : (addSmashBitOuter c₁ lenU₁ lenV₁ hU₁ hV₁ r (W₁a + 1) (Nat.le_refl _)).circuit.Extends cTot₁)
    (e₂ : (addSmashBitOuter c₂ lenU₂ lenV₂ hU₂ hV₂ r (W₁b + 1) (Nat.le_refl _)).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm}
    (hD₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (hD₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hEqU : ∀ a < Nat.max (W₁a + 1) (W₁b + 1),
      bvBitEq (circuitBitVec b₁ lenU₁) (circuitBitVec b₂ lenU₂) a ∈ Γ)
    (hEqV : ∀ k < Nat.max (W₂a + 1) (W₂b + 1),
      bvBitEq (circuitBitVec b₁ lenV₁) (circuitBitVec b₂ lenV₂) k ∈ Γ) :
    GStarBounded 0 Γ
      (qIff (.fvar (b₁ + (addSmashBitOuter c₁ lenU₁ lenV₁ hU₁ hV₁ r (W₁a + 1) (Nat.le_refl _)).wire))
        (.fvar (b₂ + (addSmashBitOuter c₂ lenU₂ lenV₂ hU₂ hV₂ r (W₁b + 1) (Nat.le_refl _)).wire)) :: Δ)
      (polyCost ((W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000) Γ Δ) := by
  let m₀ := Nat.min (W₁a + 1) (W₁b + 1)
  have hm₀₁ : m₀ ≤ W₁a + 1 := Nat.min_le_left _ _
  have hm₀₂ : m₀ ≤ W₁b + 1 := Nat.min_le_right _ _
  have em₀₁ := (addSmashBitOuter c₁ lenU₁ lenV₁ hU₁ hV₁ r m₀ hm₀₁).circuit.extends_trans
    (addSmashBitOuter_extends_le c₁ lenU₁ lenV₁ hU₁ hV₁ r hm₀₁ (W₁a + 1) (Nat.le_refl _) hm₀₁) e₁
  have em₀₂ := (addSmashBitOuter c₂ lenU₂ lenV₂ hU₂ hV₂ r m₀ hm₀₂).circuit.extends_trans
    (addSmashBitOuter_extends_le c₂ lenU₂ lenV₂ hU₂ hV₂ r hm₀₂ (W₁b + 1) (Nat.le_refl _) hm₀₂) e₂
  let w₁ := (addSmashBitOuter c₁ lenU₁ lenV₁ hU₁ hV₁ r (W₁a + 1) (Nat.le_refl _)).wire
  let w₂ := (addSmashBitOuter c₂ lenU₂ lenV₂ hU₂ hV₂ r (W₁b + 1) (Nat.le_refl _)).wire
  let w₁₀ := (addSmashBitOuter c₁ lenU₁ lenV₁ hU₁ hV₁ r m₀ hm₀₁).wire
  let w₂₀ := (addSmashBitOuter c₂ lenU₂ lenV₂ hU₂ hV₂ r m₀ hm₀₂).wire
  let goal := qIff (.fvar (b₁ + w₁)) (.fvar (b₂ + w₂))
  let qT₁ := qIff (.fvar (b₁ + w₁)) (.fvar (b₁ + w₁₀))
  let qT₂ := qIff (.fvar (b₂ + w₂)) (.fvar (b₂ + w₂₀))
  let qS := qIff (.fvar (b₁ + w₁₀)) (.fvar (b₂ + w₂₀))
  have dT₁ := g0StarB_addSmashBitOuter_tail r m₀ hm₀₁ (W₁a + 1) (Nat.le_refl _) e₁
    (Δ := goal :: Δ) hD₁
    (fun a ha k hk ha0 _ {Γ' Δ'} hSub => by
      have ha2 : ¬(a < W₁b + 1) := not_lt_right_of_min_le ha0 ha
      have haMax : a < Nat.max (W₁a + 1) (W₁b + 1) := Nat.lt_of_lt_of_le ha (Nat.le_max_left _ _)
      have hMem : qIff (.fvar (b₁ + lenU₁ ⟨a, ha⟩)) .bot ∈ Γ' := by
        have hu := hSub _ (hEqU a haMax)
        simpa only [bvBitEq, bitAt, circuitBitVec, ha, ha2, ↓reduceDIte] using hu
      exact (g0StarBRule (k := 2)
        ![.fvar (b₁ + lenU₁ ⟨a, ha⟩), .fvar (b₁ + lenV₁ ⟨k, hk⟩)]
        (fun i => by fin_cases i <;> rfl)
        [BoolForm.iff (.var 0) .bot] (BoolForm.iff (.and (.var 0) (.var 1)) .bot) Γ' Δ' (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hMem)
        1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).mono
        (polyCost_mono (by decide) Γ' Δ'))
    hm₀₁
  have dT₂ := g0StarB_addSmashBitOuter_tail r m₀ hm₀₂ (W₁b + 1) (Nat.le_refl _) e₂
    (Γ := qT₁ :: Γ) (Δ := goal :: Δ)
    (fun φ hφ => List.mem_cons_of_mem _ (hD₂ φ hφ))
    (fun a ha k hk ha0 _ {Γ' Δ'} hSub => by
      have ha1 : ¬(a < W₁a + 1) := not_lt_left_of_min_le ha0 ha
      have haMax : a < Nat.max (W₁a + 1) (W₁b + 1) := Nat.lt_of_lt_of_le ha (Nat.le_max_right _ _)
      have hMem : qIff .bot (.fvar (b₂ + lenU₂ ⟨a, ha⟩)) ∈ Γ' := by
        have hu := hSub _ (List.mem_cons_of_mem _ (hEqU a haMax))
        simpa only [bvBitEq, bitAt, circuitBitVec, ha1, ha, ↓reduceDIte] using hu
      exact (g0StarBRule (k := 2)
        ![.fvar (b₂ + lenU₂ ⟨a, ha⟩), .fvar (b₂ + lenV₂ ⟨k, hk⟩)]
        (fun i => by fin_cases i <;> rfl)
        [BoolForm.iff .bot (.var 0)] (BoolForm.iff (.and (.var 0) (.var 1)) .bot) Γ' Δ' (by decide)
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hMem)
        1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).mono
        (polyCost_mono (by decide) Γ' Δ'))
    hm₀₂
  have dS := g0StarB_addSmashBitOuter_sync r m₀ hm₀₁ hm₀₂ em₀₁ em₀₂
    (Γ := qT₂ :: qT₁ :: Γ) (Δ := goal :: Δ)
    (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hD₁ φ hφ)))
    (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hD₂ φ hφ)))
    (fun a ha => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (hEqU a (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le ha hm₀₁) (Nat.le_max_left _ _)))))
    (fun k hk => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hEqV k hk)))
  have dFin := g0StarBRuleR (k := 4)
    ![.fvar (b₁ + w₁), .fvar (b₂ + w₂), .fvar (b₁ + w₁₀), .fvar (b₂ + w₂₀)]
    (fun i => by fin_cases i <;> rfl)
    [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
    (BoolForm.iff (.var 0) (.var 1)) (qS :: qT₂ :: qT₁ :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self)
    1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide),
     by decide⟩
  exact ((g0StarBCut qT₁ 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dT₁
    (g0StarBCut qT₂ 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dT₂
      (g0StarBCut qS 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dS (dFin.castRPoly rfl)))).dropRPoly
    (Rsz := 7) (Nat.le_of_eq (qSize_qIff_fvar _ _))).mono
    (polyCost_mono (P₂ := (W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000)
      (smashBitOuter_congr_arith W₁a W₂a W₁b W₂b m₀ hm₀₁) Γ Δ)

/-- Zero-overhead wire-projection combinator for `addSmashVecAux`: lifts any `addSmashBitOuter`
wire derivation at bit `r < n` directly to `(addSmashVecAux ... n).wires ⟨r, hr⟩`. -/
def g0StarB_addSmashVecAux_lift {W₁ W₂ : Nat} {c cTot : QCircuit}
    {lenU : Fin (W₁ + 1) → Nat} {lenV : Fin (W₂ + 1) → Nat}
    {hU : ∀ i, lenU i < c.size} {hV : ∀ j, lenV j < c.size}
    (F : Nat → QForm) {Γ Δ : List QForm} {B : Nat} (r : Nat)
    (hStep : ∀ (c' : QCircuit) (hU' : ∀ i, lenU i < c'.size) (hV' : ∀ j, lenV j < c'.size),
      (addSmashBitOuter c' lenU lenV hU' hV' r (W₁ + 1) (Nat.le_refl _)).circuit.Extends cTot →
      GStarBounded 0 Γ
        (F (addSmashBitOuter c' lenU lenV hU' hV' r (W₁ + 1) (Nat.le_refl _)).wire :: Δ) B) :
    ∀ (n : Nat) (hr : r < n),
      (addSmashVecAux c lenU lenV hU hV n).circuit.Extends cTot →
      GStarBounded 0 Γ (F ((addSmashVecAux c lenU lenV hU hV n).wires ⟨r, hr⟩) :: Δ) B
  | 0, hr, _ => nomatch hr
  | k + 1, hr, hExt => by
      dsimp only [addSmashVecAux] at hExt ⊢
      let rPrev := addSmashVecAux c lenU lenV hU hV k
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let rBit := addSmashBitOuter rPrev.circuit lenU lenV
        (fun i => Nat.lt_of_lt_of_le (hU i) h1) (fun j => Nat.lt_of_lt_of_le (hV j) h1)
        k (W₁ + 1) (Nat.le_refl _)
      if hrk : r < k then
        have ePrev : rPrev.circuit.Extends cTot :=
          rPrev.circuit.extends_trans (rPrev.circuit.extends_of_logicExtends rBit.ext) hExt
        exact (g0StarB_addSmashVecAux_lift F r hStep k hrk ePrev).castR
          (by simp only [hrk, ↓reduceDIte])
      else
        have hreq : r = k := Nat.le_antisymm (Nat.le_of_lt_succ hr) (Nat.not_lt.mp hrk)
        subst hreq
        exact (hStep rPrev.circuit _ _ hExt).castR (by dsimp only [rPrev]; simp only [Nat.lt_irrefl, ↓reduceDIte])

/-- Pure per-bit step budget bounds for `g0StarB_addSmash_congr` (zero `let` bindings). -/
theorem addSmash_step_arith (W₁a W₂a W₁b W₂b : Nat) :
    let Pstep := (W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000 + 2000
    (W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000 ≤ Pstep ∧
    ((W₁a + 1 + 1) * ((W₂a + 2) * 9000 + 7000) + 5000) ≤ Pstep ∧
    ((((W₁b + 1 + 1) * ((W₂b + 2) * 9000 + 7000) + 5000) + (400 * 1 + 1000) + 7 + 5) + 7 + 2) ≤ Pstep ∧
    400 * 1 + 1000 ≤ Pstep := by
  dsimp only
  have hmA : (W₁a + 1 + 1) * ((W₂a + 2) * 9000 + 7000) ≤
      (W₁a + W₁b + 3) * ((W₂a + W₂b + 3) * 16000) :=
    Nat.mul_le_mul (by omega) (mul_9000_add_7000_le_16000 W₂a W₂b (Nat.le_add_right _ _))
  have hmB : (W₁b + 1 + 1) * ((W₂b + 2) * 9000 + 7000) ≤
      (W₁a + W₁b + 3) * ((W₂a + W₂b + 3) * 16000) :=
    Nat.mul_le_mul (by omega) (by
      rw [Nat.add_comm W₂a W₂b]
      exact mul_9000_add_7000_le_16000 W₂b W₂a (Nat.le_add_right _ _))
  rw [← Nat.mul_assoc] at hmA hmB
  set Z := (W₁a + W₁b + 3) * (W₂a + W₂b + 3)
  have h1 : 1 ≤ Z :=
    Nat.le_trans (by decide : 1 ≤ 3 * 3) (Nat.mul_le_mul (by omega) (by omega))
  have h16_70 : Z * 16000 + 7000 ≤ Z * 70000 + 2000 := by
    have hZ : Z * 16000 ≤ Z * 70000 := Nat.mul_le_mul_left Z (by decide)
    have h7 : 7000 ≤ Z * 54000 + 2000 :=
      Nat.le_trans (by decide : 7000 ≤ 1 * 54000 + 2000)
        (Nat.add_le_add_right (Nat.mul_le_mul_right 54000 h1) 2000)
    have hEq : Z * 70000 + 2000 = Z * 16000 + (Z * 54000 + 2000) := by
      rw [← Nat.add_assoc, ← Nat.mul_add]
    rw [hEq]; exact Nat.add_le_add_left h7 _
  refine ⟨Nat.le_add_right _ _,
    Nat.le_trans (Nat.add_le_add hmA (by decide : 5000 ≤ 7000)) h16_70,
    Nat.le_trans (by
      have hL : ∀ X : Nat, (((X + 5000) + (400 * 1 + 1000) + 7 + 5) + 7 + 2) ≤ X + 7000 := by
        intro X; clear hmA hmB h1 h16_70; omega
      exact Nat.le_trans (hL _) (Nat.add_le_add_right hmB 7000)) h16_70,
    Nat.le_trans (by decide : 400 * 1 + 1000 ≤ 2000) (Nat.le_add_left 2000 _)⟩

/-- Pure out-of-range product helper (`¬(r < A * B + 1) → a * k = r → a ≤ A → ¬(k < B + 1)`). -/
theorem smash_bot_not_lt {A B r a k : Nat} (hr : ¬(r < A * B + 1)) (hmul : a * k = r) (ha : a ≤ A) :
    ¬(k < B + 1) := by
  intro hk
  have hm := Nat.mul_le_mul ha (Nat.le_of_lt_succ hk)
  omega

/-- Pure negation of `a ≤ W` into `¬(a < W + 1)`. -/
theorem not_lt_succ_of_not_le {a W : Nat} (h : ¬(a ≤ W)) : ¬(a < W + 1) := by omega

/-- Pure list-length helper for `g0StarB_addSmash_congr`. -/
theorem smash_subset_len_le (N g D M2 M1 : Nat) :
    (N + g) + D ≤ (N + (M2 + (M1 + g))) + D + (M1 + M2) := by omega

/-- Pure `seqSize` helper for `g0StarB_addSmash_congr`. -/
theorem smash_subset_seqSize_le (qo qg d qlu qlv M1 M2 : Nat)
    (hq1 : qlu ≤ M1 * 7) (hq2 : qlv ≤ M2 * 7) :
    (qo + qg) + d + 1 ≤ (qo + (qlv + (qlu + qg)) + d + 1) + (M1 * 7 + M2 * 7) := by omega

/-- Pure 3-segment list-length helper. -/
theorem smash_len3_le (N M2 M1 : Nat) : (N + M2 + M1) + 0 ≤ N + M2 + M1 := by omega

/-- Pure 3-segment `qListSize` helper. -/
theorem smash_qsize3_le (q0 q1 q2 N M1 M2 : Nat)
    (h0 : q0 ≤ N * 7) (h1 : q1 ≤ M1 * 7) (h2 : q2 ≤ M2 * 7) :
    (q0 + q2 + q1) + 0 ≤ N * 7 + M1 * 7 + M2 * 7 := by omega

/-- Pure 2-segment `qListSize` helper. -/
theorem smash_qsize2_le (q1 q2 M1 M2 : Nat) (h1 : q1 ≤ M1 * 7) (h2 : q2 ≤ M2 * 7) :
    (q2 + q1) + 0 ≤ M1 * 7 + M2 * 7 := by omega

/-- Pure `N + M2 + M1 ≤ N * 7 + M1 * 7 + M2 * 7` helper. -/
theorem smash_sum3_le_mul7 (N M2 M1 : Nat) : N + M2 + M1 ≤ N * 7 + M1 * 7 + M2 * 7 := by omega

/-- Pure `M1 + M2 ≤ M1 * 7 + M2 * 7` helper. -/
theorem smash_sum2_le_mul7 (M1 M2 : Nat) : M1 + M2 ≤ M1 * 7 + M2 * 7 := by omega

/-- Pure `M1 ≤ M1 * 7` helper. -/
theorem smash_sum1_le_mul7 (M1 : Nat) : M1 ≤ M1 * 7 := by omega

/-- Pure 5-term associativity helper. -/
theorem add5_reassoc (b p1 p2 p3 p4 : Nat) :
    b + p1 + p2 + p3 + p4 = b + (((p1 + p2) + p3) + p4) := by omega

/-- Pure budget arithmetic helper for `g0StarB_addSmash_congr` (zero `let` bindings). -/
theorem addSmash_congr_budget_arith (W₁a W₂a W₁b W₂b : Nat) :
    let S := W₁a + W₂a + W₁b + W₂b + 3
    (32 + (Nat.max (W₁a + 1) (W₁b + 1) + Nat.max (W₂a + 1) (W₂b + 1)) +
      (Nat.max (W₁a + 1) (W₁b + 1) * 7 + Nat.max (W₂a + 1) (W₂b + 1) * 7)) +
      (Nat.max (W₁a * W₂a + 1) (W₁b * W₂b + 1) * 7 +
        Nat.max (W₁a + 1) (W₁b + 1) * 7 + Nat.max (W₂a + 1) (W₂b + 1) * 7) ≤
      (S * S) * (S * S) * 200000 ∧
    (Nat.max (W₁a * W₂a + 1) (W₁b * W₂b + 1) *
      (((W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000 + 2000) + 7 + 2) +
      ((W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000 + 2000) + 1) +
      (Nat.max (W₁a + 1) (W₁b + 1) * 7 + Nat.max (W₂a + 1) (W₂b + 1) * 7) ≤
      (S * S) * (S * S) * 200000 ∧
    ((W₂a + W₂b + 2) * 20000 + 20000) + (Nat.max (W₁a + 1) (W₁b + 1) * 7) ≤
      (S * S) * (S * S) * 200000 ∧
    ((W₁a + W₁b + 2) * 20000 + 20000) + 0 ≤
      (S * S) * (S * S) * 200000 ∧
    (32 + (Nat.max (W₁a + 1) (W₁b + 1) + Nat.max (W₂a + 1) (W₂b + 1)) +
      (Nat.max (W₁a + 1) (W₁b + 1) * 7 + Nat.max (W₂a + 1) (W₂b + 1) * 7)) +
    (Nat.max (W₁a * W₂a + 1) (W₁b * W₂b + 1) *
      (((W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000 + 2000) + 7 + 2) +
      ((W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000 + 2000) + 1) +
    ((W₂a + W₂b + 2) * 20000 + 20000) +
    ((W₁a + W₁b + 2) * 20000 + 20000) ≤
      (S * S) * (S * S) * 200000 := by
  dsimp only
  have hS1 : 1 ≤ W₁a + W₂a + W₁b + W₂b + 3 := by omega
  have hSq1 : W₁a + W₂a + W₁b + W₂b + 3 ≤
      (W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3) :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hQ1 : 1 ≤ (W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3) :=
    Nat.le_trans hS1 hSq1
  have hQ4 : (W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3) ≤
      ((W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3)) *
        ((W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3)) :=
    Nat.le_mul_of_pos_left _ hQ1
  have hNOut : Nat.max (W₁a * W₂a + 1) (W₁b * W₂b + 1) ≤
      (W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3) := by
    apply Nat.max_le.mpr
    refine ⟨?_, ?_⟩
    · have hm := Nat.mul_le_mul (by omega : W₁a ≤ W₁a + W₂a + W₁b + W₂b + 2)
        (by omega : W₂a ≤ W₁a + W₂a + W₁b + W₂b + 2)
      have hSqStep : ∀ U : Nat, (U * U) + 1 ≤ (U + 1) * (U + 1) := by
        intro U; rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; clear hS1 hSq1 hQ1 hQ4 hm; omega
      exact Nat.le_trans (Nat.add_le_add_right hm 1) (hSqStep (W₁a + W₂a + W₁b + W₂b + 2))
    · have hm := Nat.mul_le_mul (by omega : W₁b ≤ W₁a + W₂a + W₁b + W₂b + 2)
        (by omega : W₂b ≤ W₁a + W₂a + W₁b + W₂b + 2)
      have hSqStep : ∀ U : Nat, (U * U) + 1 ≤ (U + 1) * (U + 1) := by
        intro U; rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; clear hS1 hSq1 hQ1 hQ4 hm; omega
      exact Nat.le_trans (Nat.add_le_add_right hm 1) (hSqStep (W₁a + W₂a + W₁b + W₂b + 2))
  have hmAB : (W₁a + W₁b + 3) * (W₂a + W₂b + 3) ≤
      (W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hPStep0 : (W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000 + 2000 ≤
      ((W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3)) * 73000 := by
    have hL : ∀ X Y : Nat, 1 ≤ Y → X ≤ Y → X * 70000 + 2000 ≤ Y * 73000 := by
      intro X Y _ _; clear hS1 hSq1 hQ1 hQ4 hNOut hmAB; omega
    exact hL _ _ hQ1 hmAB
  have hPStep : ((W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000 + 2000) + 7 + 2 ≤
      ((W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3)) * 73000 := by
    have hL : ∀ X Y : Nat, 1 ≤ Y → X ≤ Y → (X * 70000 + 2000) + 7 + 2 ≤ Y * 73000 := by
      intro X Y _ _; clear hS1 hSq1 hQ1 hQ4 hNOut hmAB hPStep0; omega
    exact hL _ _ hQ1 hmAB
  have hProd := Nat.mul_le_mul hNOut hPStep
  rw [← Nat.mul_assoc] at hProd
  have hMU : Nat.max (W₁a + 1) (W₁b + 1) ≤ W₁a + W₂a + W₁b + W₂b + 3 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hMV : Nat.max (W₂a + 1) (W₂b + 1) ≤ W₁a + W₂a + W₁b + W₂b + 3 :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have hLin : ∀ (S Q Z N M1 M2 P0 X : Nat),
      S = W₁a + W₂a + W₁b + W₂b + 3 →
      S ≤ Q → Q ≤ Z → N ≤ Q → M1 ≤ S → M2 ≤ S →
      P0 ≤ Q * 73000 → X ≤ Z * 73000 →
      (32 + (M1 + M2) + (M1 * 7 + M2 * 7)) + (N * 7 + M1 * 7 + M2 * 7) ≤ Z * 200000 ∧
      (X + P0 + 1) + (M1 * 7 + M2 * 7) ≤ Z * 200000 ∧
      ((W₂a + W₂b + 2) * 20000 + 20000) + M1 * 7 ≤ Z * 200000 ∧
      ((W₁a + W₁b + 2) * 20000 + 20000) + 0 ≤ Z * 200000 ∧
      (32 + (M1 + M2) + (M1 * 7 + M2 * 7)) + (X + P0 + 1) +
        ((W₂a + W₂b + 2) * 20000 + 20000) + ((W₁a + W₁b + 2) * 20000 + 20000) ≤ Z * 200000 := by
    intro S Q Z N M1 M2 P0 X _ _ _ _ _ _ _ _
    clear hS1 hSq1 hQ1 hQ4 hNOut hmAB hPStep0 hPStep hProd hMU hMV
    refine ⟨by omega, by omega, by omega, by omega, by omega⟩
  exact hLin _ _ _ _ _ _
    ((W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000 + 2000) _
    rfl hSq1 hQ4 hNOut hMU hMV hPStep0 hProd

/-- Mixed-width congruence for Cobham `addSmash`: from `u₁ = u₂` and `v₁ = v₂`, expose
`bvEqList (addSmash u₁ v₁) (addSmash u₂ v₂) ++ Γ` in `G_0^*` (continuation style). -/
def g0StarB_addSmash_congr {W₁a W₂a W₁b W₂b : Nat} {c₁ c₂ cTot₁ cTot₂ : QCircuit}
    {u₁ : Fin W₁a → Nat} {v₁ : Fin W₂a → Nat} {u₂ : Fin W₁b → Nat} {v₂ : Fin W₂b → Nat}
    {hu₁ : ∀ j, u₁ j < c₁.size} {hv₁ : ∀ j, v₁ j < c₁.size}
    {hu₂ : ∀ j, u₂ j < c₂.size} {hv₂ : ∀ j, v₂ j < c₂.size}
    (hExt₁ : (addSmash c₁ u₁ v₁ hu₁ hv₁).circuit.Extends cTot₁)
    (hExt₂ : (addSmash c₂ u₂ v₂ hu₂ hv₂).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hD₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (hD₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hEqU : ∀ k < Nat.max W₁a W₁b, bvBitEq (circuitBitVec b₁ u₁) (circuitBitVec b₂ u₂) k ∈ Γ)
    (hEqV : ∀ k < Nat.max W₂a W₂b, bvBitEq (circuitBitVec b₁ v₁) (circuitBitVec b₂ v₂) k ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b₁ (addSmash c₁ u₁ v₁ hu₁ hv₁).wires)
        (circuitBitVec b₂ (addSmash c₂ u₂ v₂ hu₂ hv₂).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (((W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3)) *
        ((W₁a + W₂a + W₁b + W₂b + 3) * (W₁a + W₂a + W₁b + W₂b + 3)) * 200000) Γ Δ) := by
  have ⟨hSt1, hSt2, hSt3, hSt4⟩ := addSmash_step_arith W₁a W₂a W₁b W₂b
  let rLU₁ := addIsBitLenVec c₁ u₁ hu₁
  let h1₁ := c₁.size_le_of_extends (c₁.extends_of_logicExtends rLU₁.ext)
  let rLV₁ := addIsBitLenVec rLU₁.circuit v₁ (fun j => Nat.lt_of_lt_of_le (hv₁ j) h1₁)
  let h2₁ := rLU₁.circuit.size_le_of_extends (rLU₁.circuit.extends_of_logicExtends rLV₁.ext)
  let rVec₁ := addSmashVecAux rLV₁.circuit rLU₁.wires rLV₁.wires
    (fun a => Nat.lt_of_lt_of_le (rLU₁.lt a) h2₁) rLV₁.lt (W₁a * W₂a + 1)
  have eVec₁ : rVec₁.circuit.Extends cTot₁ := hExt₁
  have eLV₁ : rLV₁.circuit.Extends cTot₁ :=
    rLV₁.circuit.extends_trans (rLV₁.circuit.extends_of_logicExtends rVec₁.ext) eVec₁
  have eLU₁ : rLU₁.circuit.Extends cTot₁ :=
    rLU₁.circuit.extends_trans (rLU₁.circuit.extends_of_logicExtends rLV₁.ext) eLV₁
  let rLU₂ := addIsBitLenVec c₂ u₂ hu₂
  let h1₂ := c₂.size_le_of_extends (c₂.extends_of_logicExtends rLU₂.ext)
  let rLV₂ := addIsBitLenVec rLU₂.circuit v₂ (fun j => Nat.lt_of_lt_of_le (hv₂ j) h1₂)
  let h2₂ := rLU₂.circuit.size_le_of_extends (rLU₂.circuit.extends_of_logicExtends rLV₂.ext)
  let rVec₂ := addSmashVecAux rLV₂.circuit rLU₂.wires rLV₂.wires
    (fun a => Nat.lt_of_lt_of_le (rLU₂.lt a) h2₂) rLV₂.lt (W₁b * W₂b + 1)
  have eVec₂ : rVec₂.circuit.Extends cTot₂ := hExt₂
  have eLV₂ : rLV₂.circuit.Extends cTot₂ :=
    rLV₂.circuit.extends_trans (rLV₂.circuit.extends_of_logicExtends rVec₂.ext) eVec₂
  have eLU₂ : rLU₂.circuit.Extends cTot₂ :=
    rLU₂.circuit.extends_trans (rLU₂.circuit.extends_of_logicExtends rLV₂.ext) eLV₂
  let lu₁ := circuitBitVec b₁ rLU₁.wires; let lu₂ := circuitBitVec b₂ rLU₂.wires
  let lv₁ := circuitBitVec b₁ rLV₁.wires; let lv₂ := circuitBitVec b₂ rLV₂.wires
  let out₁ := circuitBitVec b₁ (addSmash c₁ u₁ v₁ hu₁ hv₁).wires
  let out₂ := circuitBitVec b₂ (addSmash c₂ u₂ v₂ hu₂ hv₂).wires
  have hLU₁ := bitVecAtom_circuitBitVec b₁ rLU₁.wires
  have hLU₂ := bitVecAtom_circuitBitVec b₂ rLU₂.wires
  have hLV₁ := bitVecAtom_circuitBitVec b₁ rLV₁.wires
  have hLV₂ := bitVecAtom_circuitBitVec b₂ rLV₂.wires
  have hO₁ := bitVecAtom_circuitBitVec b₁ (addSmash c₁ u₁ v₁ hu₁ hv₁).wires
  have hO₂ := bitVecAtom_circuitBitVec b₂ (addSmash c₂ u₂ v₂ hu₂ hv₂).wires
  let M1 := Nat.max (W₁a + 1) (W₁b + 1)
  let M2 := Nat.max (W₂a + 1) (W₂b + 1)
  let N := Nat.max (W₁a * W₂a + 1) (W₁b * W₂b + 1)
  let ΓU := bvEqList lu₁ lu₂ ++ Γ
  let ΓUV := bvEqList lv₁ lv₂ ++ ΓU
  let Pstep := (W₁a + W₁b + 3) * (W₂a + W₂b + 3) * 70000 + 2000
  let C1 := 32 + (M1 + M2) + (M1 * 7 + M2 * 7)
  let C2 := N * (Pstep + 7 + 2) + Pstep + 1
  let BLoop := BCont + polyCost C1 (bvEqList out₁ out₂ ++ ΓUV) Δ + polyCost C2 ΓUV Δ
  let dLoop : GStarBounded 0 ΓUV Δ BLoop :=
    g0StarBAccumCuts (bvBitEq out₁ out₂) (isQFree_bvBitEq hO₁ hO₂) Pstep 7
      (BCont + polyCost C1 (bvEqList out₁ out₂ ++ ΓUV) Δ) N
      (fun r _ => Nat.le_of_eq (qSize_bvBitEq hO₁ hO₂ r))
      (fun r _ => by
        let Γr := accumList (bvBitEq out₁ out₂) r ++ ΓUV
        have hMemLU : ∀ a < M1, bvBitEq lu₁ lu₂ a ∈ Γr := fun a ha =>
          List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ ha)))
        have hMemLV : ∀ k < M2, bvBitEq lv₁ lv₂ k ∈ Γr := fun k hk =>
          List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk))
        if hr1 : r < W₁a * W₂a + 1 then
          if hr2 : r < W₁b * W₂b + 1 then
            exact ((g0StarB_addSmashVecAux_lift
              (fun w1 => qIff (.fvar (b₁ + w1)) (.fvar (b₂ + rVec₂.wires ⟨r, hr2⟩))) r
              (fun c1' hU1' hV1' eB1 =>
                g0StarB_addSmashVecAux_lift
                  (fun w2 => qIff
                    (.fvar (b₁ + (addSmashBitOuter c1' rLU₁.wires rLV₁.wires hU1' hV1'
                      r (W₁a + 1) (Nat.le_refl _)).wire))
                    (.fvar (b₂ + w2))) r
                  (fun c2' hU2' hV2' eB2 =>
                    g0StarB_addSmashBitOuter_congr r eB1 eB2 (Γ := Γr) (Δ := Δ)
                      (fun φ hφ => List.mem_append_right _ (List.mem_append_right _
                        (List.mem_append_right _ (hD₁ φ hφ))))
                      (fun φ hφ => List.mem_append_right _ (List.mem_append_right _
                        (List.mem_append_right _ (hD₂ φ hφ))))
                      hMemLU hMemLV)
                  (W₁b * W₂b + 1) hr2 eVec₂)
              (W₁a * W₂a + 1) hr1 eVec₁).castR (by
                dsimp only [bvBitEq, out₁, out₂, addSmash]
                simp only [bitAt, circuitBitVec, hr1, hr2, ↓reduceDIte]; rfl)).mono
              (polyCost_mono (P₂ := Pstep) hSt1 Γr Δ)
          else
            exact ((g0StarB_addSmashVecAux_lift (fun w1 => qIff (.fvar (b₁ + w1)) .bot) r
              (fun c1' hU1' hV1' eB1 =>
                g0StarB_addSmashBitOuter_bot r (W₁a + 1) (Nat.le_refl _) eB1 (Γ := Γr) (Δ := Δ)
                  (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (hD₁ φ hφ))))
                  (fun a ha k hk hmul {Γ' Δ'} hSub => by
                    if hab : a ≤ W₁b then
                      have hkb : ¬(k < W₂b + 1) := smash_bot_not_lt hr2 hmul hab
                      have hkMax : k < M2 := Nat.lt_of_lt_of_le hk (Nat.le_max_left _ _)
                      have hMem : qIff (.fvar (b₁ + rLV₁.wires ⟨k, hk⟩)) .bot ∈ Γ' := by
                        have hv := hSub _ (hMemLV k hkMax)
                        simpa only [bvBitEq, lv₁, lv₂, bitAt, circuitBitVec, hk, hkb, ↓reduceDIte] using hv
                      exact (g0StarBRule (k := 2)
                        ![.fvar (b₁ + rLU₁.wires ⟨a, ha⟩), .fvar (b₁ + rLV₁.wires ⟨k, hk⟩)]
                        (fun i => by fin_cases i <;> rfl)
                        [BoolForm.iff (.var 1) .bot] (BoolForm.iff (.and (.var 0) (.var 1)) .bot) Γ' Δ' (by decide)
                        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hMem)
                        1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
                        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).mono
                        (polyCost_mono (by decide) Γ' Δ')
                    else
                      have hab' : ¬(a < W₁b + 1) := not_lt_succ_of_not_le hab
                      have haMax : a < M1 := Nat.lt_of_lt_of_le ha (Nat.le_max_left _ _)
                      have hMem : qIff (.fvar (b₁ + rLU₁.wires ⟨a, ha⟩)) .bot ∈ Γ' := by
                        have hu := hSub _ (hMemLU a haMax)
                        simpa only [bvBitEq, lu₁, lu₂, bitAt, circuitBitVec, ha, hab', ↓reduceDIte] using hu
                      exact (g0StarBRule (k := 2)
                        ![.fvar (b₁ + rLU₁.wires ⟨a, ha⟩), .fvar (b₁ + rLV₁.wires ⟨k, hk⟩)]
                        (fun i => by fin_cases i <;> rfl)
                        [BoolForm.iff (.var 0) .bot] (BoolForm.iff (.and (.var 0) (.var 1)) .bot) Γ' Δ' (by decide)
                        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hMem)
                        1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
                        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).mono
                        (polyCost_mono (by decide) Γ' Δ')))
              (W₁a * W₂a + 1) hr1 eVec₁).castR (by
                dsimp only [bvBitEq, out₁, out₂, addSmash]
                simp only [bitAt, circuitBitVec, hr1, hr2, ↓reduceDIte]; rfl)).mono
              (polyCost_mono (P₂ := Pstep) hSt2 Γr Δ)
        else
          if hr2 : r < W₁b * W₂b + 1 then
            have dB2 := g0StarB_addSmashVecAux_lift (fun w2 => qIff (.fvar (b₂ + w2)) .bot) r
              (fun c2' hU2' hV2' eB2 =>
                g0StarB_addSmashBitOuter_bot r (W₁b + 1) (Nat.le_refl _) eB2
                  (Γ := Γr) (Δ := bvBitEq out₁ out₂ r :: Δ)
                  (fun φ hφ => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (hD₂ φ hφ))))
                  (fun a ha k hk hmul {Γ' Δ'} hSub => by
                    if haa : a ≤ W₁a then
                      have hka : ¬(k < W₂a + 1) := smash_bot_not_lt hr1 hmul haa
                      have hkMax : k < M2 := Nat.lt_of_lt_of_le hk (Nat.le_max_right _ _)
                      have hMem : qIff .bot (.fvar (b₂ + rLV₂.wires ⟨k, hk⟩)) ∈ Γ' := by
                        have hv := hSub _ (hMemLV k hkMax)
                        simpa only [bvBitEq, lv₁, lv₂, bitAt, circuitBitVec, hka, hk, ↓reduceDIte] using hv
                      exact (g0StarBRule (k := 2)
                        ![.fvar (b₂ + rLU₂.wires ⟨a, ha⟩), .fvar (b₂ + rLV₂.wires ⟨k, hk⟩)]
                        (fun i => by fin_cases i <;> rfl)
                        [BoolForm.iff .bot (.var 1)] (BoolForm.iff (.and (.var 0) (.var 1)) .bot) Γ' Δ' (by decide)
                        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hMem)
                        1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
                        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).mono
                        (polyCost_mono (by decide) Γ' Δ')
                    else
                      have haa' : ¬(a < W₁a + 1) := not_lt_succ_of_not_le haa
                      have haMax : a < M1 := Nat.lt_of_lt_of_le ha (Nat.le_max_right _ _)
                      have hMem : qIff .bot (.fvar (b₂ + rLU₂.wires ⟨a, ha⟩)) ∈ Γ' := by
                        have hu := hSub _ (hMemLU a haMax)
                        simpa only [bvBitEq, lu₁, lu₂, bitAt, circuitBitVec, haa', ha, ↓reduceDIte] using hu
                      exact (g0StarBRule (k := 2)
                        ![.fvar (b₂ + rLU₂.wires ⟨a, ha⟩), .fvar (b₂ + rLV₂.wires ⟨k, hk⟩)]
                        (fun i => by fin_cases i <;> rfl)
                        [BoolForm.iff .bot (.var 0)] (BoolForm.iff (.and (.var 0) (.var 1)) .bot) Γ' Δ' (by decide)
                        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hMem)
                        1 (Nat.le_refl 1) (fun i => by fin_cases i <;> rfl) (by decide) (by decide)
                        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).mono
                        (polyCost_mono (by decide) Γ' Δ')))
              (W₁b * W₂b + 1) hr2 eVec₂
            let w2 := rVec₂.wires ⟨r, hr2⟩
            have dSym := g0StarBRuleR (k := 1) ![.fvar (b₂ + w2)] (fun i => by fin_cases i; rfl)
              [BoolForm.iff (.var 0) .bot] (BoolForm.iff .bot (.var 0))
              (qIff (.fvar (b₂ + w2)) .bot :: Γr) Δ (by decide)
              (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
              1 (Nat.le_refl 1) (fun i => by fin_cases i; rfl) (by decide) (by decide)
              ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
            exact (((g0StarBCut (qIff (.fvar (b₂ + w2)) .bot) 7 rfl
              (Nat.le_of_eq (qSize_qIff_fvar_bot _)) dB2
              (dSym.castRPoly (by
                dsimp only [bvBitEq, out₁, out₂, addSmash, BoolForm.inst]
                simp only [bitAt, circuitBitVec, hr1, hr2, ↓reduceDIte]; rfl))).dropRPoly
              (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hO₁ hO₂ r))).mono
              (polyCost_mono (P₂ := Pstep) hSt3 Γr Δ))
          else
            exact ((g0StarBRule (k := 1) ![.bot] (fun i => by fin_cases i; rfl)
              [] (BoolForm.iff .bot .bot) Γr Δ (by decide) (fun _ h => nomatch h)
              1 (Nat.le_refl 1) (fun i => by fin_cases i; rfl) (by decide) (by decide)
              ⟨(fun _ h => nomatch h), by decide⟩).castR (by
                dsimp only [bvBitEq, out₁, out₂, BoolForm.inst]
                simp only [bitAt, hr1, hr2, ↓reduceDIte]; rfl)).mono
              (polyCost_mono (P₂ := Pstep) hSt4 Γr Δ))
      (dCont.subsetPoly (K := M1 + M2) (Q := M1 * 7 + M2 * 7)
        (fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · exact List.mem_append_left _ h1
          · exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ h2)))
        (fun _ h => h)
        (by
          dsimp only [bvEqList, bvEqListN, out₁, out₂, lv₁, lv₂, lu₁, lu₂, ΓUV, ΓU, N, M1, M2]
          simp only [List.length_append, accumList_length]
          exact smash_subset_len_le N Γ.length Δ.length M2 M1)
        (by
          have hq1 := qListSize_accumList_le (bvBitEq lu₁ lu₂) 7 M1
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq hLU₁ hLU₂ k))
          have hq2 := qListSize_accumList_le (bvBitEq lv₁ lv₂) 7 M2
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq hLV₁ hLV₂ k))
          dsimp only [bvEqList, bvEqListN, out₁, out₂, lv₁, lv₂, lu₁, lu₂, ΓUV, ΓU, N, M1, M2] at hq1 hq2 ⊢
          simp only [seqSize, qListSize_append]
          exact smash_subset_seqSize_le _ (qListSize Γ) (qListSize Δ) _ _ M1 M2 hq1 hq2))
  let C3 := (W₂a + W₂b + 2) * 20000 + 20000
  let C4 := (W₁a + W₁b + 2) * 20000 + 20000
  let dLV := g0StarB_addIsBitLenVec_congr eLV₁ eLV₂ (Γ := ΓU) (Δ := Δ) BLoop
    (fun φ hφ => List.mem_append_right _ (hD₁ φ hφ))
    (fun φ hφ => List.mem_append_right _ (hD₂ φ hφ))
    (fun k hk => List.mem_append_right _ (hEqV k hk)) dLoop
  let dLU := g0StarB_addIsBitLenVec_congr eLU₁ eLU₂ (Γ := Γ) (Δ := Δ) (BLoop + polyCost C3 ΓU Δ)
    hD₁ hD₂ hEqU dLV
  refine dLU.mono ?_
  clear dLU dLV dLoop dCont
  let S := W₁a + W₂a + W₁b + W₂b + 3
  let P := (S * S) * (S * S) * 200000
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let K := seqSize Γ Δ + P + 20
  have ⟨hA1, hA2, hA3, hA4, hASum⟩ := addSmash_congr_budget_arith W₁a W₂a W₁b W₂b
  have hP1 : polyCost C1 (bvEqList out₁ out₂ ++ ΓUV) Δ ≤ C1 * A * K := by
    have hL : (bvEqList out₁ out₂ ++ bvEqList lv₁ lv₂ ++ bvEqList lu₁ lu₂).length + ([] : List QForm).length ≤
        N + M2 + M1 := by
      dsimp only [out₁, out₂, lv₁, lv₂, lu₁, lu₂, N, M1, M2]
      simp only [bvEqList, bvEqListN, List.length_append, accumList_length, List.length_nil]
      exact smash_len3_le N M2 M1
    have hQ : qListSize (bvEqList out₁ out₂ ++ bvEqList lv₁ lv₂ ++ bvEqList lu₁ lu₂) + qListSize [] ≤
        N * 7 + M1 * 7 + M2 * 7 := by
      have hq0 := qListSize_accumList_le (bvBitEq out₁ out₂) 7 N (fun k _ => Nat.le_of_eq (qSize_bvBitEq hO₁ hO₂ k))
      have hq1 := qListSize_accumList_le (bvBitEq lu₁ lu₂) 7 M1 (fun k _ => Nat.le_of_eq (qSize_bvBitEq hLU₁ hLU₂ k))
      have hq2 := qListSize_accumList_le (bvBitEq lv₁ lv₂) 7 M2 (fun k _ => Nat.le_of_eq (qSize_bvBitEq hLV₁ hLV₂ k))
      dsimp only [out₁, out₂, lv₁, lv₂, lu₁, lu₂, N, M1, M2] at hq0 hq1 hq2 ⊢
      simp only [bvEqList, bvEqListN, qListSize_append, qListSize]
      exact smash_qsize3_le _ _ _ N M1 M2 hq0 hq1 hq2
    have hAssoc : bvEqList out₁ out₂ ++ ΓUV = (bvEqList out₁ out₂ ++ bvEqList lv₁ lv₂ ++ bvEqList lu₁ lu₂) ++ Γ := by
      simp only [ΓUV, ΓU, List.append_assoc]
    rw [hAssoc]
    have hK1 : C1 + (N + M2 + M1) ≤ P :=
      Nat.le_trans (Nat.add_le_add_left (smash_sum3_le_mul7 N M2 M1) C1) hA1
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C1) (P₂ := P) Γ Δ (bvEqList out₁ out₂ ++ bvEqList lv₁ lv₂ ++ bvEqList lu₁ lu₂) []
        hL hQ hK1 hA1
  have hP2 : polyCost C2 ΓUV Δ ≤ C2 * A * K := by
    have hL : (bvEqList lv₁ lv₂ ++ bvEqList lu₁ lu₂).length + ([] : List QForm).length ≤ M1 + M2 := by
      dsimp only [lv₁, lv₂, lu₁, lu₂, M1, M2]
      simp only [bvEqList, bvEqListN, List.length_append, accumList_length, List.length_nil]
      exact Nat.le_of_eq (Nat.add_comm M2 M1)
    have hQ : qListSize (bvEqList lv₁ lv₂ ++ bvEqList lu₁ lu₂) + qListSize [] ≤ M1 * 7 + M2 * 7 := by
      have hq1 := qListSize_accumList_le (bvBitEq lu₁ lu₂) 7 M1 (fun k _ => Nat.le_of_eq (qSize_bvBitEq hLU₁ hLU₂ k))
      have hq2 := qListSize_accumList_le (bvBitEq lv₁ lv₂) 7 M2 (fun k _ => Nat.le_of_eq (qSize_bvBitEq hLV₁ hLV₂ k))
      dsimp only [lv₁, lv₂, lu₁, lu₂, M1, M2] at hq1 hq2 ⊢
      simp only [bvEqList, bvEqListN, qListSize_append, qListSize]
      exact smash_qsize2_le _ _ M1 M2 hq1 hq2
    have hAssoc : ΓUV = (bvEqList lv₁ lv₂ ++ bvEqList lu₁ lu₂) ++ Γ := by simp only [ΓUV, ΓU, List.append_assoc]
    rw [hAssoc]
    have hK2 : C2 + (M1 + M2) ≤ P :=
      Nat.le_trans (Nat.add_le_add_left (smash_sum2_le_mul7 M1 M2) C2) hA2
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C2) (P₂ := P) Γ Δ (bvEqList lv₁ lv₂ ++ bvEqList lu₁ lu₂) [] hL hQ hK2 hA2
  have hP3 : polyCost C3 ΓU Δ ≤ C3 * A * K := by
    have hL : (bvEqList lu₁ lu₂).length + ([] : List QForm).length ≤ M1 := by
      dsimp only [lu₁, lu₂, M1]
      simp only [bvEqList, bvEqListN, accumList_length, List.length_nil, Nat.add_zero]
      exact Nat.le_refl M1
    have hQ : qListSize (bvEqList lu₁ lu₂) + qListSize [] ≤ M1 * 7 := by
      have hq1 := qListSize_accumList_le (bvBitEq lu₁ lu₂) 7 M1 (fun k _ => Nat.le_of_eq (qSize_bvBitEq hLU₁ hLU₂ k))
      dsimp only [lu₁, lu₂, M1] at hq1 ⊢; simpa only [bvEqList, bvEqListN, qListSize, Nat.add_zero] using hq1
    have hK3 : C3 + M1 ≤ P :=
      Nat.le_trans (Nat.add_le_add_left (smash_sum1_le_mul7 M1) C3) hA3
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C3) (P₂ := P) Γ Δ (bvEqList lu₁ lu₂) [] hL hQ hK3 hA3
  have hP4 : polyCost C4 Γ Δ ≤ C4 * A * K := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C4) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
        (by simp) (by simp [qListSize]) hA4 hA4
  have hSum : C1 * A * K + C2 * A * K + C3 * A * K + C4 * A * K ≤ P * A * K := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right K (Nat.mul_le_mul_right A hASum)
  change BLoop + polyCost C3 ΓU Δ + polyCost C4 Γ Δ ≤ BCont + P * A * K
  dsimp only [BLoop]
  rw [add5_reassoc]
  exact Nat.add_le_add_left
    (Nat.le_trans (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hP1 hP2) hP3) hP4) hSum) BCont

/-! ## Section 2: Mixed-Width `compileFunc` & `compileTerm` Congruence and Term Substitution -/

/-- Compose a continuation-style context extension `Γ ⇝ E₁ ++ Γ` (`|E₁| ≤ K₁`, `qListSize E₁ ≤ Q₁`)
with a continuation derivation over `E₁ ++ Γ` of cost `BCont + polyCost P₂ (E₁ ++ Γ) Δ`. -/
def g0StarB_seq_ctx {r : Nat} {Γ E₁ Δ : List QForm} {BCont P₁ P₂ K₁ Q₁ : Nat}
    (hK₁ : E₁.length ≤ K₁) (hQ₁ : qListSize E₁ ≤ Q₁)
    (step₁ : ∀ B, GStarBounded r (E₁ ++ Γ) Δ B → GStarBounded r Γ Δ (B + polyCost P₁ Γ Δ))
    (d₂ : GStarBounded r (E₁ ++ Γ) Δ (BCont + polyCost P₂ (E₁ ++ Γ) Δ)) :
    GStarBounded r Γ Δ (BCont + polyCost (P₁ + P₂ + K₁ + Q₁) Γ Δ) := by
  have hExt : polyCost P₂ (E₁ ++ Γ) Δ ≤ polyCost (P₂ + K₁ + Q₁) Γ Δ := by
    have h0 := polyCost_ext (P₁ := P₂) (P₂ := P₂ + K₁ + Q₁) (K := K₁) (Q := Q₁) Γ Δ E₁ []
      (by simp only [List.length_nil]; omega) (by simp only [qListSize]; omega)
      (by omega) (by omega)
    simp only [List.nil_append] at h0
    exact Nat.le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  let d₂' := d₂.mono (Nat.add_le_add_left hExt BCont)
  refine (step₁ (BCont + polyCost (P₂ + K₁ + Q₁) Γ Δ) d₂').mono ?_
  clear d₂' d₂ step₁
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (polyCost_add Γ Δ (by omega)) BCont

/-- Pipeline two continuation-style context extensions `Γ ⇝ E₁ ++ Γ ⇝ E₂ ++ E₁ ++ Γ` while dropping
the intermediate context `E₁` before invoking `dCont : GStarBounded r (E₂ ++ Γ) Δ BCont`. -/
def g0StarB_pipe_ctx {r : Nat} {Γ E₁ E₂ Δ : List QForm} {BCont P₁ P₂ K₁ Q₁ K₂ Q₂ : Nat}
    (hK₁ : E₁.length ≤ K₁) (hQ₁ : qListSize E₁ ≤ Q₁)
    (hK₂ : E₂.length ≤ K₂) (hQ₂ : qListSize E₂ ≤ Q₂)
    (step₁ : ∀ B, GStarBounded r (E₁ ++ Γ) Δ B → GStarBounded r Γ Δ (B + polyCost P₁ Γ Δ))
    (step₂ : ∀ B, GStarBounded r (E₂ ++ (E₁ ++ Γ)) Δ B →
      GStarBounded r (E₁ ++ Γ) Δ (B + polyCost P₂ (E₁ ++ Γ) Δ))
    (dCont : GStarBounded r (E₂ ++ Γ) Δ BCont) :
    GStarBounded r Γ Δ (BCont + polyCost (P₁ + P₂ + K₁ + Q₁ + K₂ + Q₂ + 32) Γ Δ) := by
  let dLift := dCont.subsetPoly (Γ₂ := E₂ ++ (E₁ ++ Γ)) (Δ₂ := Δ) (K := 0) (Q := 0)
    (fun a ha => by
      rcases List.mem_append.mp ha with h2 | h0
      · exact List.mem_append_left _ h2
      · exact List.mem_append_right _ (List.mem_append_right _ h0))
    (fun _ h => h)
    (by simp only [List.length_append]; omega)
    (by simp only [seqSize, qListSize_append]; omega)
  have hDrop₂ : polyCost (32 + 0 + 0) (E₂ ++ (E₁ ++ Γ)) Δ ≤
      polyCost (32 + K₂ + Q₂) (E₁ ++ Γ) Δ := by
    have h0 := polyCost_ext (P₁ := 32 + 0 + 0) (P₂ := 32 + K₂ + Q₂) (K := K₂) (Q := Q₂)
      (E₁ ++ Γ) Δ E₂ []
      (by simp only [List.length_nil]; omega) (by simp only [qListSize]; omega)
      (by omega) (by omega)
    simp only [List.nil_append] at h0
    exact Nat.le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  let dLift' := dLift.mono (Nat.add_le_add_left hDrop₂ BCont)
  let dMid : GStarBounded r (E₁ ++ Γ) Δ
      (BCont + polyCost (P₂ + K₂ + Q₂ + 32) (E₁ ++ Γ) Δ) :=
    (step₂ _ dLift').mono (by
      rw [Nat.add_assoc]
      exact Nat.add_le_add_left (polyCost_add (E₁ ++ Γ) Δ (by omega)) BCont)
  exact (g0StarB_seq_ctx hK₁ hQ₁ step₁ dMid).mono
    (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- `bvEqList` specialization of `g0StarB_seq_ctx` (`|bvEqList| = max W₁ W₂`, `qListSize ≤ 7 * max`). -/
def g0StarB_seq_bvEq {W₁ W₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm} {BCont P₁ P₂ : Nat}
    (step₁ : ∀ B, GStarBounded 0 (bvEqList u v ++ Γ) Δ B →
      GStarBounded 0 Γ Δ (B + polyCost P₁ Γ Δ))
    (d₂ : GStarBounded 0 (bvEqList u v ++ Γ) Δ
      (BCont + polyCost P₂ (bvEqList u v ++ Γ) Δ)) :
    GStarBounded 0 Γ Δ (BCont + polyCost (P₁ + P₂ + 8 * Nat.max W₁ W₂) Γ Δ) :=
  (g0StarB_seq_ctx (K₁ := Nat.max W₁ W₂) (Q₁ := Nat.max W₁ W₂ * 7)
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hv k)))
    step₁ d₂).mono
    (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- `bvEqList` specialization of `g0StarB_pipe_ctx` dropping the intermediate `bvEqList u₁ v₁`. -/
def g0StarB_pipe_bvEq {W₁a W₁b W₂a W₂b : Nat}
    {u₁ : BitVecQ W₁a} {v₁ : BitVecQ W₁b} {u₂ : BitVecQ W₂a} {v₂ : BitVecQ W₂b}
    (hu₁ : BitVecAtom u₁) (hv₁ : BitVecAtom v₁) (hu₂ : BitVecAtom u₂) (hv₂ : BitVecAtom v₂)
    {Γ Δ : List QForm} {BCont P₁ P₂ : Nat}
    (step₁ : ∀ B, GStarBounded 0 (bvEqList u₁ v₁ ++ Γ) Δ B →
      GStarBounded 0 Γ Δ (B + polyCost P₁ Γ Δ))
    (step₂ : ∀ B, GStarBounded 0 (bvEqList u₂ v₂ ++ (bvEqList u₁ v₁ ++ Γ)) Δ B →
      GStarBounded 0 (bvEqList u₁ v₁ ++ Γ) Δ (B + polyCost P₂ (bvEqList u₁ v₁ ++ Γ) Δ))
    (dCont : GStarBounded 0 (bvEqList u₂ v₂ ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (P₁ + P₂ + 8 * Nat.max W₁a W₁b + 8 * Nat.max W₂a W₂b + 32) Γ Δ) :=
  (g0StarB_pipe_ctx
    (K₁ := Nat.max W₁a W₁b) (Q₁ := Nat.max W₁a W₁b * 7)
    (K₂ := Nat.max W₂a W₂b) (Q₂ := Nat.max W₂a W₂b * 7)
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu₁ hv₁ k)))
    (Nat.le_of_eq (accumList_length _ _))
    (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu₂ hv₂ k)))
    step₁ step₂ dCont).mono
    (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- Cut a single quantifier-free formula `Q` (`qSize Q ≤ QSz`) into a continuation proof of cost
`BCont + polyCost P₂ (Q :: Γ) Δ`. -/
def g0StarB_cut_single_cont {Γ Δ : List QForm} (Q : QForm) {BCont P₁ P₂ : Nat} (QSz : Nat)
    (hQF : IsQFree Q = true) (hQSz : qSize Q ≤ QSz)
    (d₁ : GStarBounded 0 Γ (Q :: Δ) (polyCost P₁ Γ Δ))
    (d₂ : GStarBounded 0 (Q :: Γ) Δ (BCont + polyCost P₂ (Q :: Γ) Δ)) :
    GStarBounded 0 Γ Δ (BCont + polyCost (P₁ + P₂ + QSz + 6) Γ Δ) := by
  refine (GStarBounded.cutQFree Q hQF d₁ d₂).mono ?_
  let P := P₁ + P₂ + QSz + 6
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let M := seqSize Γ Δ + P + 20
  have hS : seqSize Γ Δ ≤ 1 * A * M := by
    have hs := seqSize_le_polyCost Γ Δ
    have he := polyCost_ext (P₁ := 1) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
      (by simp) (by simp [qListSize]) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
    simp only [List.nil_append] at he
    exact Nat.le_trans hs he
  have h1 : polyCost P₁ Γ Δ ≤ P₁ * A * M := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := P₁) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] []
        (by simp) (by simp [qListSize]) (by dsimp only [P]; omega) (by dsimp only [P]; omega)
  have h2 : polyCost P₂ (Q :: Γ) Δ ≤ P₂ * A * M := by
    simpa only [List.nil_append, List.cons_append] using
      polyCost_ext (P₁ := P₂) (P₂ := P) (K := 1) (Q := QSz) Γ Δ [Q] []
        (by simp) (by simp only [qListSize]; omega)
        (by dsimp only [P]; omega) (by dsimp only [P]; omega)
  have hSum : 1 * A * M + P₁ * A * M + P₂ * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A (by dsimp only [P]; omega))
  change seqSize Γ Δ + polyCost P₁ Γ Δ + (BCont + polyCost P₂ (Q :: Γ) Δ) ≤ BCont + P * A * M
  have hRe : ∀ s p1 b p2 : Nat, s + p1 + (b + p2) = b + ((s + p1) + p2) := by
    intro s p1 b p2; omega
  rw [hRe]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add (Nat.add_le_add hS h1) h2) hSum) BCont

/-- Discharge a `bvEqList u v` continuation directly when every bit equation already lies in `Γ`. -/
def g0StarB_bvEq_from_mem {W₁ W₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm} (BCont : Nat)
    (hMem : ∀ k < Nat.max W₁ W₂, bvBitEq u v k ∈ Γ)
    (dCont : GStarBounded 0 (bvEqList u v ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (8 * Nat.max W₁ W₂ + 32) Γ Δ) :=
  (dCont.subsetPoly (K := Nat.max W₁ W₂) (Q := Nat.max W₁ W₂ * 7)
    (fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · rcases mem_accumList_exists (bvBitEq u v) (Nat.max W₁ W₂) h1 with ⟨k, hk, rfl⟩
        exact hMem k hk
      · exact h2)
    (fun _ h => h)
    (by simp only [bvEqList, bvEqListN, List.length_append, accumList_length]; omega)
    (by
      have hq := qListSize_accumList_le (bvBitEq u v) 7 (Nat.max W₁ W₂)
        (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hv k))
      simp only [bvEqList, bvEqListN, seqSize, qListSize_append]; omega)).mono
    (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- Pointwise bit equivalence for `padWireVec W ws zWire` (`W₀ ≤ W`): bit `k` agrees with
`bitAt (circuitBitVec b ws) k` whenever `fvar (b + zWire) ↔ ⊥` lies in `Γ`. -/
def g0StarB_padWireVec_bit {W W₀ : Nat} (hW : W₀ ≤ W) (ws : Fin W₀ → Nat) (zWire b : Nat)
    {Γ Δ : List QForm} (hZ : qIff (.fvar (b + zWire)) .bot ∈ Γ) (k : Nat) :
    GStarBounded 0 Γ
      (bvBitEq (circuitBitVec b (padWireVec W ws zWire)) (circuitBitVec b ws) k :: Δ)
      (polyCost 1400 Γ Δ) :=
  if hk0 : k < W₀ then by
    have hkW : k < W := Nat.lt_of_lt_of_le hk0 hW
    exact (g0StarBRule (k := 1) ![.fvar (b + ws ⟨k, hk0⟩)] (fun r => by fin_cases r; rfl)
      [] (BoolForm.iff (.var 0) (.var 0)) Γ Δ (by decide) (fun _ h => nomatch h)
      1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
      ⟨(fun _ h => nomatch h), by decide⟩).castR (by
        simp only [BoolForm.inst, bvBitEq, padWireVec, bitAt, circuitBitVec, hk0, hkW, ↓reduceDIte]
        rfl)
  else if hkW : k < W then by
    have hEq : bvBitEq (circuitBitVec b (padWireVec W ws zWire)) (circuitBitVec b ws) k =
        qIff (.fvar (b + zWire)) .bot := by
      simp only [bvBitEq, padWireVec, bitAt, circuitBitVec, hk0, hkW, ↓reduceDIte]
    exact (GStarBounded.ax (Δ := bvBitEq (circuitBitVec b (padWireVec W ws zWire))
        (circuitBitVec b ws) k :: Δ)
      (qIff (.fvar (b + zWire)) .bot) hZ (by rw [hEq]; exact List.mem_cons_self)).mono (by
        have hs := seqSize_le_polyCost Γ
          (bvBitEq (circuitBitVec b (padWireVec W ws zWire)) (circuitBitVec b ws) k :: Δ)
        have hE := polyCost_ext (P₁ := 1) (P₂ := 1400) (K := 1) (Q := 7) Γ Δ []
          [bvBitEq (circuitBitVec b (padWireVec W ws zWire)) (circuitBitVec b ws) k]
          (by simp) (by rw [hEq]; simp only [qListSize, qSize_qIff_fvar_bot]; decide)
          (by decide) (by decide)
        simp only [List.nil_append, List.cons_append] at hE
        exact Nat.le_trans hs (Nat.le_trans hE
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))))
  else
    (g0StarBRule (k := 0) Fin.elim0 (fun r => Fin.elim0 r)
      [] (BoolForm.iff .bot .bot) Γ Δ (by decide) (fun _ h => nomatch h)
      1 (Nat.le_refl 1) (fun r => Fin.elim0 r) (by decide) (by decide)
      ⟨(fun _ h => nomatch h), by decide⟩).castR (by
        simp only [BoolForm.inst, bvBitEq, bitAt, hk0, hkW, ↓reduceDIte]; rfl)

/-- Mixed-width congruence for `padWireVec` (`W₀a ≤ Wa`, `W₀b ≤ Wb`) in continuation style. -/
def g0StarB_padWireVec_congr {Wa W₀a Wb W₀b : Nat} (hWa : W₀a ≤ Wa) (hWb : W₀b ≤ Wb)
    (ua : Fin W₀a → Nat) (ub : Fin W₀b → Nat) (za zb ba bb : Nat)
    {Γ Δ : List QForm} (BCont : Nat)
    (hZa : qIff (.fvar (ba + za)) .bot ∈ Γ)
    (hZb : qIff (.fvar (bb + zb)) .bot ∈ Γ)
    (hEq : ∀ k < Nat.max W₀a W₀b, bvBitEq (circuitBitVec ba ua) (circuitBitVec bb ub) k ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec ba (padWireVec Wa ua za))
        (circuitBitVec bb (padWireVec Wb ub zb)) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (Nat.max Wa Wb * 5800 + 5800) Γ Δ) := by
  let pA := circuitBitVec ba (padWireVec Wa ua za)
  let pB := circuitBitVec bb (padWireVec Wb ub zb)
  let uA := circuitBitVec ba ua; let uB := circuitBitVec bb ub
  have hpA := bitVecAtom_circuitBitVec ba (padWireVec Wa ua za)
  have hpB := bitVecAtom_circuitBitVec bb (padWireVec Wb ub zb)
  have huA := bitVecAtom_circuitBitVec ba ua
  have huB := bitVecAtom_circuitBitVec bb ub
  exact (g0StarBAccumCuts (bvBitEq pA pB) (isQFree_bvBitEq hpA hpB) 5750 7 BCont (Nat.max Wa Wb)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hpA hpB k))
    (fun k _ => by
      let Γk := accumList (bvBitEq pA pB) k ++ Γ
      let goal := bvBitEq pA pB k
      have d1 := g0StarB_padWireVec_bit hWa ua za ba (Γ := Γk) (Δ := goal :: Δ)
        (List.mem_append_right _ hZa) k
      have d2 := g0StarB_padWireVec_bit hWb ub zb bb (Γ := bvBitEq pA uA k :: Γk) (Δ := goal :: Δ)
        (List.mem_cons_of_mem _ (List.mem_append_right _ hZb)) k
      have d3 := g0StarB_bvBitEq_any huA huB (bvBitEq pB uB k :: bvBitEq pA uA k :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (hEq j hj)))) k
      have d4 := g0StarBRuleR (k := 4) ![bitAt pA k, bitAt uA k, bitAt pB k, bitAt uB k]
        (fun r => by
          fin_cases r
          · exact isQFree_bitAt hpA k
          · exact isQFree_bitAt huA k
          · exact isQFree_bitAt hpB k
          · exact isQFree_bitAt huB k)
        [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 3),
         BoolForm.iff (.var 1) (.var 3)]
        (BoolForm.iff (.var 0) (.var 2))
        (bvBitEq uA uB k :: bvBitEq pB uB k :: bvBitEq pA uA k :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self)
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r
          · exact Nat.le_of_eq (qSize_bitAt hpA k)
          · exact Nat.le_of_eq (qSize_bitAt huA k)
          · exact Nat.le_of_eq (qSize_bitAt hpB k)
          · exact Nat.le_of_eq (qSize_bitAt huB k))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      have dAll := g0StarBCut (bvBitEq pA uA k) 7 (isQFree_bvBitEq hpA huA k)
        (Nat.le_of_eq (qSize_bvBitEq hpA huA k)) d1
        (g0StarBCut (bvBitEq pB uB k) 7 (isQFree_bvBitEq hpB huB k)
          (Nat.le_of_eq (qSize_bvBitEq hpB huB k)) d2
          (g0StarBCut (bvBitEq uA uB k) 7 (isQFree_bvBitEq huA huB k)
            (Nat.le_of_eq (qSize_bvBitEq huA huB k)) d3 d4))
      exact (dAll.dropRPoly (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hpA hpB k))).mono
        (polyCost_mono (by decide) Γk Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- Pointwise bit specification for `shiftRightWires s v zWire`: bit `k` agrees with
`bitAt (circuitBitVec b v) (k + s)` whenever `fvar (b + zWire) ↔ ⊥` lies in `Γ`. -/
def g0StarB_shiftRightWires_bit {W : Nat} (s : Nat) (v : Fin W → Nat) (zWire b : Nat)
    {Γ Δ : List QForm} (hZ : qIff (.fvar (b + zWire)) .bot ∈ Γ) (k : Nat) :
    GStarBounded 0 Γ
      (qIff (bitAt (circuitBitVec b (shiftRightWires s v zWire)) k)
        (bitAt (circuitBitVec b v) (k + s)) :: Δ)
      (polyCost 1400 Γ Δ) :=
  if hks : k + s < W then by
    have hk : k < W := by omega
    exact (g0StarBRule (k := 1) ![.fvar (b + v ⟨k + s, hks⟩)] (fun r => by fin_cases r; rfl)
      [] (BoolForm.iff (.var 0) (.var 0)) Γ Δ (by decide) (fun _ h => nomatch h)
      1 (Nat.le_refl 1) (fun r => by fin_cases r; rfl) (by decide) (by decide)
      ⟨(fun _ h => nomatch h), by decide⟩).castR (by
        simp only [BoolForm.inst, shiftRightWires, bitAt, circuitBitVec, hk, hks, ↓reduceDIte]
        rfl)
  else if hk : k < W then by
    have hEq : qIff (bitAt (circuitBitVec b (shiftRightWires s v zWire)) k)
        (bitAt (circuitBitVec b v) (k + s)) = qIff (.fvar (b + zWire)) .bot := by
      simp only [shiftRightWires, bitAt, circuitBitVec, hk, hks, ↓reduceDIte]
    exact (GStarBounded.ax (Δ := qIff (bitAt (circuitBitVec b (shiftRightWires s v zWire)) k)
        (bitAt (circuitBitVec b v) (k + s)) :: Δ)
      (qIff (.fvar (b + zWire)) .bot) hZ (by rw [hEq]; exact List.mem_cons_self)).mono (by
        have hs := seqSize_le_polyCost Γ
          (qIff (bitAt (circuitBitVec b (shiftRightWires s v zWire)) k)
            (bitAt (circuitBitVec b v) (k + s)) :: Δ)
        have hE := polyCost_ext (P₁ := 1) (P₂ := 1400) (K := 1) (Q := 7) Γ Δ []
          [qIff (bitAt (circuitBitVec b (shiftRightWires s v zWire)) k)
            (bitAt (circuitBitVec b v) (k + s))]
          (by simp) (by rw [hEq]; simp only [qListSize, qSize_qIff_fvar_bot]; decide)
          (by decide) (by decide)
        simp only [List.nil_append, List.cons_append] at hE
        exact Nat.le_trans hs (Nat.le_trans hE
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))))
  else
    (g0StarBRule (k := 0) Fin.elim0 (fun r => Fin.elim0 r)
      [] (BoolForm.iff .bot .bot) Γ Δ (by decide) (fun _ h => nomatch h)
      1 (Nat.le_refl 1) (fun r => Fin.elim0 r) (by decide) (by decide)
      ⟨(fun _ h => nomatch h), by decide⟩).castR (by
        simp only [BoolForm.inst, bitAt, hk, hks, ↓reduceDIte]; rfl)

/-- Mixed-width congruence for `shiftRightWires s` in continuation style. -/
def g0StarB_shiftRightWires_congr {Wa Wb : Nat} (s : Nat)
    (ua : Fin Wa → Nat) (ub : Fin Wb → Nat) (za zb ba bb : Nat)
    {Γ Δ : List QForm} (BCont : Nat)
    (hZa : qIff (.fvar (ba + za)) .bot ∈ Γ)
    (hZb : qIff (.fvar (bb + zb)) .bot ∈ Γ)
    (hEq : ∀ k < Nat.max Wa Wb, bvBitEq (circuitBitVec ba ua) (circuitBitVec bb ub) k ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec ba (shiftRightWires s ua za))
        (circuitBitVec bb (shiftRightWires s ub zb)) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (Nat.max Wa Wb * 5800 + 5800) Γ Δ) := by
  let sA := circuitBitVec ba (shiftRightWires s ua za)
  let sB := circuitBitVec bb (shiftRightWires s ub zb)
  let uA := circuitBitVec ba ua; let uB := circuitBitVec bb ub
  have hsA := bitVecAtom_circuitBitVec ba (shiftRightWires s ua za)
  have hsB := bitVecAtom_circuitBitVec bb (shiftRightWires s ub zb)
  have huA := bitVecAtom_circuitBitVec ba ua
  have huB := bitVecAtom_circuitBitVec bb ub
  exact (g0StarBAccumCuts (bvBitEq sA sB) (isQFree_bvBitEq hsA hsB) 5750 7 BCont (Nat.max Wa Wb)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hsA hsB k))
    (fun k _ => by
      let Γk := accumList (bvBitEq sA sB) k ++ Γ
      let goal := bvBitEq sA sB k
      let qA := qIff (bitAt sA k) (bitAt uA (k + s))
      let qB := qIff (bitAt sB k) (bitAt uB (k + s))
      have d1 := g0StarB_shiftRightWires_bit s ua za ba (Γ := Γk) (Δ := goal :: Δ)
        (List.mem_append_right _ hZa) k
      have d2 := g0StarB_shiftRightWires_bit s ub zb bb (Γ := qA :: Γk) (Δ := goal :: Δ)
        (List.mem_cons_of_mem _ (List.mem_append_right _ hZb)) k
      have d3 := g0StarB_bvBitEq_any huA huB (qB :: qA :: Γk) (goal :: Δ)
        (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_append_right _ (hEq j hj)))) (k + s)
      have d4 := g0StarBRuleR (k := 4)
        ![bitAt sA k, bitAt uA (k + s), bitAt sB k, bitAt uB (k + s)]
        (fun r => by
          fin_cases r
          · exact isQFree_bitAt hsA k
          · exact isQFree_bitAt huA (k + s)
          · exact isQFree_bitAt hsB k
          · exact isQFree_bitAt huB (k + s))
        [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) (.var 3),
         BoolForm.iff (.var 1) (.var 3)]
        (BoolForm.iff (.var 0) (.var 2))
        (bvBitEq uA uB (k + s) :: qB :: qA :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_cons_of_mem _ List.mem_cons_self
          · exact List.mem_cons_self)
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r
          · exact Nat.le_of_eq (qSize_bitAt hsA k)
          · exact Nat.le_of_eq (qSize_bitAt huA (k + s))
          · exact Nat.le_of_eq (qSize_bitAt hsB k)
          · exact Nat.le_of_eq (qSize_bitAt huB (k + s)))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      have hqAQF : IsQFree qA = true := isQFree_qIff (isQFree_bitAt hsA k) (isQFree_bitAt huA (k + s))
      have hqBQF : IsQFree qB = true := isQFree_qIff (isQFree_bitAt hsB k) (isQFree_bitAt huB (k + s))
      have hqASz : qSize qA ≤ 7 := by
        dsimp only [qA, sA, uA]
        rw [qSize_qIff, qSize_bitAt hsA k, qSize_bitAt huA (k + s)]
      have hqBSz : qSize qB ≤ 7 := by
        dsimp only [qB, sB, uB]
        rw [qSize_qIff, qSize_bitAt hsB k, qSize_bitAt huB (k + s)]
      have dAll := g0StarBCut qA 7 hqAQF hqASz d1
        (g0StarBCut qB 7 hqBQF hqBSz d2
          (g0StarBCut (bvBitEq uA uB (k + s)) 7 (isQFree_bvBitEq huA huB (k + s))
            (Nat.le_of_eq (qSize_bvBitEq huA huB (k + s))) d3 d4))
      exact (dAll.dropRPoly (Rsz := 7) (Nat.le_of_eq (qSize_bvBitEq hsA hsB k))).mono
        (polyCost_mono (by decide) Γk Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- Mixed-width congruence for prepending two matching LSB wires `Fin.cases w₀ u` (`s0` / `s1`). -/
def g0StarB_consWire_congr {Wa Wb : Nat} (w0a w0b : Nat)
    (ua : Fin Wa → Nat) (ub : Fin Wb → Nat) (ba bb : Nat)
    {Γ Δ : List QForm} (BCont : Nat)
    (h0 : GStarBounded 0 Γ (qIff (.fvar (ba + w0a)) (.fvar (bb + w0b)) :: Δ) (polyCost 1500 Γ Δ))
    (hEq : ∀ k < Nat.max Wa Wb, bvBitEq (circuitBitVec ba ua) (circuitBitVec bb ub) k ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec ba (Fin.cases w0a ua))
        (circuitBitVec bb (Fin.cases w0b ub)) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((Nat.max Wa Wb + 1) * 1550 + 1550) Γ Δ) := by
  let cA := circuitBitVec ba (Fin.cases w0a ua)
  let cB := circuitBitVec bb (Fin.cases w0b ub)
  have hcA := bitVecAtom_circuitBitVec ba (Fin.cases w0a ua)
  have hcB := bitVecAtom_circuitBitVec bb (Fin.cases w0b ub)
  have huA := bitVecAtom_circuitBitVec ba ua
  have huB := bitVecAtom_circuitBitVec bb ub
  have hMax : Nat.max (Wa + 1) (Wb + 1) = Nat.max Wa Wb + 1 := Nat.succ_max_succ Wa Wb
  exact (g0StarBAccumCuts (bvBitEq cA cB) (isQFree_bvBitEq hcA hcB) 1540 7 BCont
    (Nat.max (Wa + 1) (Wb + 1)) (fun k _ => Nat.le_of_eq (qSize_bvBitEq hcA hcB k))
    (fun k _ => by
      let Γk := accumList (bvBitEq cA cB) k ++ Γ
      cases k with
      | zero =>
          have hGoal0 : bvBitEq cA cB 0 = qIff (.fvar (ba + w0a)) (.fvar (bb + w0b)) := by
            simp only [bvBitEq, cA, cB, bitAt, circuitBitVec, Nat.zero_lt_succ, ↓reduceDIte]
            rfl
          exact (h0.castR (by rw [hGoal0])).mono (polyCost_mono (by decide) Γk Δ)
      | succ j =>
          have hBitA : bitAt cA (j + 1) = bitAt (circuitBitVec ba ua) j := by
            if hj : j < Wa then
              have hj1 : j + 1 < Wa + 1 := by omega
              have hEqF : (⟨j + 1, hj1⟩ : Fin (Wa + 1)) = (⟨j, hj⟩ : Fin Wa).succ := rfl
              simp only [cA, bitAt, circuitBitVec, hj, hj1, ↓reduceDIte, hEqF, Fin.cases_succ]
            else
              have hj1 : ¬(j + 1 < Wa + 1) := by omega
              simp only [cA, bitAt, hj, hj1, ↓reduceDIte]
          have hBitB : bitAt cB (j + 1) = bitAt (circuitBitVec bb ub) j := by
            if hj : j < Wb then
              have hj1 : j + 1 < Wb + 1 := by omega
              have hEqF : (⟨j + 1, hj1⟩ : Fin (Wb + 1)) = (⟨j, hj⟩ : Fin Wb).succ := rfl
              simp only [cB, bitAt, circuitBitVec, hj, hj1, ↓reduceDIte, hEqF, Fin.cases_succ]
            else
              have hj1 : ¬(j + 1 < Wb + 1) := by omega
              simp only [cB, bitAt, hj, hj1, ↓reduceDIte]
          exact ((g0StarB_bvBitEq_any huA huB Γk Δ
            (fun r hr => List.mem_append_right _ (hEq r hr)) j).castR
            (by dsimp only [bvBitEq]; rw [hBitA, hBitB])).mono
            (polyCost_mono (by decide) Γk Δ))
    dCont).mono (by
      apply Nat.add_le_add_left
      rw [hMax]
      exact polyCost_mono (by omega) Γ Δ)

/-- Convert a single-wire biconditional `fvar (ba + wa) ↔ fvar (bb + wb)` into a width-1
`bvEqList` continuation (`compileEqB` / `compileLeB`). -/
def g0StarB_unitWire_congr (wa wb ba bb : Nat) {Γ Δ : List QForm} {P BCont : Nat}
    (dIff : GStarBounded 0 Γ (qIff (.fvar (ba + wa)) (.fvar (bb + wb)) :: Δ) (polyCost P Γ Δ))
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec ba (fun _ : Fin 1 => wa))
        (circuitBitVec bb (fun _ : Fin 1 => wb)) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (P + 13) Γ Δ) :=
  let q := qIff (.fvar (ba + wa)) (.fvar (bb + wb))
  have hCtx : bvEqList (circuitBitVec ba (fun _ : Fin 1 => wa))
      (circuitBitVec bb (fun _ : Fin 1 => wb)) ++ Γ = q :: Γ := rfl
  let dCont' : GStarBounded 0 (q :: Γ) Δ (BCont + polyCost 0 (q :: Γ) Δ) :=
    (dCont.castL hCtx).mono (Nat.le_add_right BCont (polyCost 0 (q :: Γ) Δ))
  (g0StarB_cut_single_cont q 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _)) dIff dCont').mono
    (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- Weaken `E ++ Γ` to `E ++ (A :: Γ)` with `polyCost` expressed over `A :: Γ`. -/
def GStarBounded.weakenMidLPoly {r : Nat} (A : QForm) {Γ E Δ : List QForm} {B K Q : Nat}
    (hK : E.length ≤ K) (hQ : qListSize E ≤ Q)
    (d : GStarBounded r (E ++ Γ) Δ B) :
    GStarBounded r (E ++ (A :: Γ)) Δ (B + polyCost (32 + K + Q) (A :: Γ) Δ) := by
  let d1 := d.subsetPoly (Γ₂ := E ++ (A :: Γ)) (Δ₂ := Δ) (K := 0) (Q := 0)
    (fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ h2))
    (fun _ h => h)
    (by simp only [List.length_append, List.length_cons]; omega)
    (by simp only [seqSize, qListSize_append, qListSize]; omega)
  refine d1.mono (Nat.add_le_add_left ?_ B)
  have h0 := polyCost_ext (P₁ := 32 + 0 + 0) (P₂ := 32 + K + Q) (K := K) (Q := Q) (A :: Γ) Δ E []
    (by simp only [List.length_nil]; omega) (by simp only [qListSize]; omega)
    (by omega) (by omega)
  simp only [List.nil_append] at h0
  exact Nat.le_trans h0 (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Weaken `E ++ Γ₁` to `E ++ Γ₂` (`Γ₁ ⊆ Γ₂` with monotone length/size) in `polyCost 32`. -/
def GStarBounded.weakenSubLPoly {r : Nat} {Γ₁ Γ₂ E Δ : List QForm} {B : Nat}
    (hSub : ∀ a ∈ Γ₁, a ∈ Γ₂) (hLen : Γ₁.length ≤ Γ₂.length) (hSz : qListSize Γ₁ ≤ qListSize Γ₂)
    (d : GStarBounded r (E ++ Γ₁) Δ B) :
    GStarBounded r (E ++ Γ₂) Δ (B + polyCost 32 (E ++ Γ₂) Δ) :=
  (d.subsetPoly (Γ₂ := E ++ Γ₂) (Δ₂ := Δ) (K := 0) (Q := 0)
    (fun a ha => by
      rcases List.mem_append.mp ha with h1 | h2
      · exact List.mem_append_left _ h1
      · exact List.mem_append_right _ (hSub a h2))
    (fun _ h => h)
    (by simp only [List.length_append]; omega)
    (by simp only [seqSize, qListSize_append]; omega)).mono
    (Nat.add_le_add_left (polyCost_mono (by decide) (E ++ Γ₂) Δ) B)

/-- Length and `qListSize` monotonicity across the 7-stage `compileLRNStep` context stack. -/
theorem lrn_ctx7_len_sz (E1 E2 E3 E4 E5 E6 Γ : List QForm) (qZ : QForm) :
    Γ.length ≤ (E6 ++ (E5 ++ (E4 ++ (E3 ++ (E2 ++ (qZ :: (E1 ++ Γ))))))).length ∧
    qListSize Γ ≤ qListSize (E6 ++ (E5 ++ (E4 ++ (E3 ++ (E2 ++ (qZ :: (E1 ++ Γ))))))) := by
  simp only [List.length_append, List.length_cons, qListSize_append, qListSize]
  exact ⟨by omega, by omega⟩

/-- Pure budget bound helper for `g0StarB_compileLRNStep_congr`. -/
theorem compileLRNStep_congr_arith (W0a Wouta Ws0a Ws1a Wbda W0b Woutb Ws0b Ws1b Wbdb
    P0 P1 Pbd S Z : Nat)
    (hS : S = W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2)
    (hZ : Z = P0 + P1 + Pbd + S * S * 400000) :
    (Nat.max W0a W0b * 5800 + 5800) +
      (((W0a + W0b + 1) * (W0a + W0b + 1) * 18000) +
        (P0 + (P1 + ((Nat.max (Nat.max Ws0a Ws1a) (Nat.max Ws0b Ws1b) + 1) * 26200 + 26200 +
          (Pbd + ((Wouta + Nat.max Ws0a Ws1a + Wbda + Woutb + Nat.max Ws0b Ws1b + Wbdb + 1) *
            (Wouta + Nat.max Ws0a Ws1a + Wbda + Woutb + Nat.max Ws0b Ws1b + Wbdb + 1) * 300000 +
            ((Nat.max Wouta Woutb + 1) * 26200 + 26200 + 32 + 8 * Nat.max Wouta Woutb) +
            8 * Nat.max Wouta Woutb) +
          8 * Nat.max Wbda Wbdb) +
          8 * Nat.max (Nat.max Ws0a Ws1a) (Nat.max Ws0b Ws1b)) +
        8 * Nat.max Ws1a Ws1b) +
        8 * Nat.max Ws0a Ws0b) + 7 + 6) +
      8 * Nat.max W0a W0b ≤ Z := by
  have hS2 : 2 ≤ S := by omega
  have h1 : W0a + W0b + 1 ≤ S := by omega
  have hSq1 : (W0a + W0b + 1) * (W0a + W0b + 1) * 18000 ≤ S * S * 18000 :=
    Nat.mul_le_mul_right 18000 (Nat.mul_le_mul h1 h1)
  have hm1 : Nat.max Ws0a Ws0b ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm2 : Nat.max Ws1a Ws1b ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm3 : Nat.max Wbda Wbdb ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm4 : Nat.max Wouta Woutb ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm5 : Nat.max W0a W0b ≤ S := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm6a : Nat.max Ws0a Ws1a ≤ Ws0a + Ws1a := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm6b : Nat.max Ws0b Ws1b ≤ Ws0b + Ws1b := Nat.max_le.mpr ⟨by omega, by omega⟩
  have hm6 : Nat.max (Nat.max Ws0a Ws1a) (Nat.max Ws0b Ws1b) ≤ S :=
    Nat.max_le.mpr ⟨by omega, by omega⟩
  have h2 : Wouta + Nat.max Ws0a Ws1a + Wbda + Woutb + Nat.max Ws0b Ws1b + Wbdb + 1 ≤ S := by omega
  have hSq2 : (Wouta + Nat.max Ws0a Ws1a + Wbda + Woutb + Nat.max Ws0b Ws1b + Wbdb + 1) *
      (Wouta + Nat.max Ws0a Ws1a + Wbda + Woutb + Nat.max Ws0b Ws1b + Wbdb + 1) * 300000 ≤
      S * S * 300000 :=
    Nat.mul_le_mul_right 300000 (Nat.mul_le_mul h2 h2)
  have h2S : 2 * S ≤ S * S := Nat.mul_le_mul_right S hS2
  have hLin : ∀ (Q1 Q2 SQ : Nat),
      2 ≤ S → 2 * S ≤ SQ → Q1 ≤ SQ * 18000 → Q2 ≤ SQ * 300000 →
      (Nat.max W0a W0b * 5800 + 5800) +
        (Q1 +
          (P0 + (P1 + ((Nat.max (Nat.max Ws0a Ws1a) (Nat.max Ws0b Ws1b) + 1) * 26200 + 26200 +
            (Pbd + (Q2 +
              ((Nat.max Wouta Woutb + 1) * 26200 + 26200 + 32 + 8 * Nat.max Wouta Woutb) +
              8 * Nat.max Wouta Woutb) +
            8 * Nat.max Wbda Wbdb) +
            8 * Nat.max (Nat.max Ws0a Ws1a) (Nat.max Ws0b Ws1b)) +
          8 * Nat.max Ws1a Ws1b) +
          8 * Nat.max Ws0a Ws0b) + 7 + 6) +
        8 * Nat.max W0a W0b ≤ P0 + P1 + Pbd + SQ * 400000 := by
    intro Q1 Q2 SQ _ _ _ _
    clear hS h1 hSq1 h2 hSq2 h2S hZ
    omega
  rw [hZ]
  exact hLin _ _ (S * S) hS2 h2S hSq1 hSq2

/-- Single-step mixed-width congruence for `compileLRNStep` at a shared shift index `s`. -/
def g0StarB_compileLRNStep_congr {W0a Wouta Ws0a Ws1a Wbda W0b Woutb Ws0b Ws1b Wbdb : Nat}
    {c₁ c₂ cTot₁ cTot₂ : QCircuit} {x₁ : Fin W0a → Nat} {x₂ : Fin W0b → Nat} {z₁ z₂ : Nat}
    {hx₁ : ∀ j, x₁ j < c₁.size} {hz₁ : z₁ < c₁.size} {hx₂ : ∀ j, x₂ j < c₂.size} {hz₂ : z₂ < c₂.size}
    {step0a : ∀ (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin Wouta → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0a}
    {step0b : ∀ (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin Woutb → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0b}
    {step1a : ∀ (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin Wouta → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1a}
    {step1b : ∀ (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin Woutb → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1b}
    {bounda : ∀ (c' : QCircuit) (curW : Fin W0a → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbda}
    {boundb : ∀ (c' : QCircuit) (curW : Fin W0b → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbdb}
    (hWbda : Wbda ≤ Wouta) (hWbdb : Wbdb ≤ Woutb)
    (rPrev₁ : CWireVec c₁ Wouta) (rPrev₂ : CWireVec c₂ Woutb)
    (s : Nat) (hsa : s < W0a) (hsb : s < W0b)
    (e₁ : (compileLRNStep c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda rPrev₁ s hsa).circuit.Extends cTot₁)
    (e₂ : (compileLRNStep c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb rPrev₂ s hsb).circuit.Extends cTot₂)
    (P0 P1 Pbd : Nat) {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ) (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hZ₁ : qIff (.fvar (b₁ + z₁)) .bot ∈ Γ) (hZ₂ : qIff (.fvar (b₂ + z₂)) .bot ∈ Γ)
    (hXEq : ∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ x₁) (circuitBitVec b₂ x₂) k ∈ Γ)
    (hPrevEq : ∀ k < Nat.max Wouta Woutb,
      bvBitEq (circuitBitVec b₁ rPrev₁.wires) (circuitBitVec b₂ rPrev₂.wires) k ∈ Γ)
    (hS0 : ∀ {c₁' c₂' cur₁ cur₂ prev₁ prev₂ he₁ he₂ hc₁ hp₁ hc₂ hp₂},
      (step0a c₁' cur₁ prev₁ he₁ hc₁ hp₁).circuit.Extends cTot₁ →
      (step0b c₂' cur₂ prev₂ he₂ hc₂ hp₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        (∀ k < Nat.max Wouta Woutb, bvBitEq (circuitBitVec b₁ prev₁) (circuitBitVec b₂ prev₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (step0a c₁' cur₁ prev₁ he₁ hc₁ hp₁).wires)
            (circuitBitVec b₂ (step0b c₂' cur₂ prev₂ he₂ hc₂ hp₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost P0 Γ' Δ))
    (hS1 : ∀ {c₁' c₂' cur₁ cur₂ prev₁ prev₂ he₁ he₂ hc₁ hp₁ hc₂ hp₂},
      (step1a c₁' cur₁ prev₁ he₁ hc₁ hp₁).circuit.Extends cTot₁ →
      (step1b c₂' cur₂ prev₂ he₂ hc₂ hp₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        (∀ k < Nat.max Wouta Woutb, bvBitEq (circuitBitVec b₁ prev₁) (circuitBitVec b₂ prev₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (step1a c₁' cur₁ prev₁ he₁ hc₁ hp₁).wires)
            (circuitBitVec b₂ (step1b c₂' cur₂ prev₂ he₂ hc₂ hp₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost P1 Γ' Δ))
    (hBd : ∀ {c₁' c₂' cur₁ cur₂ he₁ he₂ hc₁ hc₂},
      (bounda c₁' cur₁ he₁ hc₁).circuit.Extends cTot₁ →
      (boundb c₂' cur₂ he₂ hc₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (bounda c₁' cur₁ he₁ hc₁).wires)
            (circuitBitVec b₂ (boundb c₂' cur₂ he₂ hc₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost Pbd Γ' Δ))
    (dCont : GStarBounded 0
      (bvEqList
        (circuitBitVec b₁ (compileLRNStep c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda rPrev₁ s hsa).wires)
        (circuitBitVec b₂ (compileLRNStep c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb rPrev₂ s hsb).wires) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost (P0 + P1 + Pbd +
        (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) *
          (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) * 400000)
        Γ Δ) :=
  let cur₁ := shiftRightWires s x₁ z₁
  let cur₂ := shiftRightWires s x₂ z₂
  let h1a := c₁.size_le_of_extends (c₁.extends_of_logicExtends rPrev₁.ext)
  let h1b := c₂.size_le_of_extends (c₂.extends_of_logicExtends rPrev₂.ext)
  let hcur₁ : ∀ j, cur₁ j < rPrev₁.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (shiftRightWires_lt s hx₁ hz₁ j) h1a
  let hcur₂ : ∀ j, cur₂ j < rPrev₂.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (shiftRightWires_lt s hx₂ hz₂ j) h1b
  let rZero₁ := addIsZero rPrev₁.circuit cur₁ hcur₁
  let rZero₂ := addIsZero rPrev₂.circuit cur₂ hcur₂
  let h2a := rPrev₁.circuit.size_le_of_extends (rPrev₁.circuit.extends_of_logicExtends rZero₁.ext)
  let h2b := rPrev₂.circuit.size_le_of_extends (rPrev₂.circuit.extends_of_logicExtends rZero₂.ext)
  let eZa := c₁.logicExtends_trans rPrev₁.ext rZero₁.ext
  let eZb := c₂.logicExtends_trans rPrev₂.ext rZero₂.ext
  let rS0₁ := step0a rZero₁.circuit cur₁ rPrev₁.wires eZa
    (fun j => Nat.lt_of_lt_of_le (hcur₁ j) h2a) (fun j => Nat.lt_of_lt_of_le (rPrev₁.lt j) h2a)
  let rS0₂ := step0b rZero₂.circuit cur₂ rPrev₂.wires eZb
    (fun j => Nat.lt_of_lt_of_le (hcur₂ j) h2b) (fun j => Nat.lt_of_lt_of_le (rPrev₂.lt j) h2b)
  let h3a := rZero₁.circuit.size_le_of_extends (rZero₁.circuit.extends_of_logicExtends rS0₁.ext)
  let h3b := rZero₂.circuit.size_le_of_extends (rZero₂.circuit.extends_of_logicExtends rS0₂.ext)
  let eS0a := c₁.logicExtends_trans eZa rS0₁.ext
  let eS0b := c₂.logicExtends_trans eZb rS0₂.ext
  let rS1₁ := step1a rS0₁.circuit cur₁ rPrev₁.wires eS0a
    (fun j => Nat.lt_of_lt_of_le (hcur₁ j) (Nat.le_trans h2a h3a))
    (fun j => Nat.lt_of_lt_of_le (rPrev₁.lt j) (Nat.le_trans h2a h3a))
  let rS1₂ := step1b rS0₂.circuit cur₂ rPrev₂.wires eS0b
    (fun j => Nat.lt_of_lt_of_le (hcur₂ j) (Nat.le_trans h2b h3b))
    (fun j => Nat.lt_of_lt_of_le (rPrev₂.lt j) (Nat.le_trans h2b h3b))
  let h4a := rS0₁.circuit.size_le_of_extends (rS0₁.circuit.extends_of_logicExtends rS1₁.ext)
  let h4b := rS0₂.circuit.size_le_of_extends (rS0₂.circuit.extends_of_logicExtends rS1₂.ext)
  let eS1a := c₁.logicExtends_trans eS0a rS1₁.ext
  let eS1b := c₂.logicExtends_trans eS0b rS1₂.ext
  let hBit0a : x₁ ⟨s, hsa⟩ < rS1₁.circuit.size :=
    Nat.lt_of_lt_of_le (hx₁ ⟨s, hsa⟩) (Nat.le_trans h1a (Nat.le_trans h2a (Nat.le_trans h3a h4a)))
  let hBit0b : x₂ ⟨s, hsb⟩ < rS1₂.circuit.size :=
    Nat.lt_of_lt_of_le (hx₂ ⟨s, hsb⟩) (Nat.le_trans h1b (Nat.le_trans h2b (Nat.le_trans h3b h4b)))
  let rRaw₁ := addBvIte rS1₁.circuit (Nat.max Ws0a Ws1a) (x₁ ⟨s, hsa⟩) rS1₁.wires rS0₁.wires
    hBit0a rS1₁.lt (fun j => Nat.lt_of_lt_of_le (rS0₁.lt j) h4a)
  let rRaw₂ := addBvIte rS1₂.circuit (Nat.max Ws0b Ws1b) (x₂ ⟨s, hsb⟩) rS1₂.wires rS0₂.wires
    hBit0b rS1₂.lt (fun j => Nat.lt_of_lt_of_le (rS0₂.lt j) h4b)
  let h5a := rS1₁.circuit.size_le_of_extends (rS1₁.circuit.extends_of_logicExtends rRaw₁.ext)
  let h5b := rS1₂.circuit.size_le_of_extends (rS1₂.circuit.extends_of_logicExtends rRaw₂.ext)
  let eRawa := c₁.logicExtends_trans eS1a rRaw₁.ext
  let eRawb := c₂.logicExtends_trans eS1b rRaw₂.ext
  let rBd₁ := bounda rRaw₁.circuit cur₁ eRawa
    (fun j => Nat.lt_of_lt_of_le (hcur₁ j) (Nat.le_trans h2a (Nat.le_trans h3a (Nat.le_trans h4a h5a))))
  let rBd₂ := boundb rRaw₂.circuit cur₂ eRawb
    (fun j => Nat.lt_of_lt_of_le (hcur₂ j) (Nat.le_trans h2b (Nat.le_trans h3b (Nat.le_trans h4b h5b))))
  let h6a := rRaw₁.circuit.size_le_of_extends (rRaw₁.circuit.extends_of_logicExtends rBd₁.ext)
  let h6b := rRaw₂.circuit.size_le_of_extends (rRaw₂.circuit.extends_of_logicExtends rBd₂.ext)
  let rMin₁ := addBvMin rBd₁.circuit Wouta rRaw₁.wires rBd₁.wires
    (fun j => Nat.lt_of_lt_of_le (rRaw₁.lt j) h6a) rBd₁.lt
  let rMin₂ := addBvMin rBd₂.circuit Woutb rRaw₂.wires rBd₂.wires
    (fun j => Nat.lt_of_lt_of_le (rRaw₂.lt j) h6b) rBd₂.lt
  let h7a := rBd₁.circuit.size_le_of_extends (rBd₁.circuit.extends_of_logicExtends rMin₁.ext)
  let h7b := rBd₂.circuit.size_le_of_extends (rBd₂.circuit.extends_of_logicExtends rMin₂.ext)
  let rNext₁ := addBvIte rMin₁.circuit Wouta rZero₁.wire rPrev₁.wires rMin₁.wires
    (Nat.lt_of_lt_of_le rZero₁.lt
      (Nat.le_trans h3a (Nat.le_trans h4a (Nat.le_trans h5a (Nat.le_trans h6a h7a)))))
    (fun j => Nat.lt_of_lt_of_le (rPrev₁.lt j)
      (Nat.le_trans h2a (Nat.le_trans h3a (Nat.le_trans h4a (Nat.le_trans h5a (Nat.le_trans h6a h7a))))))
    rMin₁.lt
  let rNext₂ := addBvIte rMin₂.circuit Woutb rZero₂.wire rPrev₂.wires rMin₂.wires
    (Nat.lt_of_lt_of_le rZero₂.lt
      (Nat.le_trans h3b (Nat.le_trans h4b (Nat.le_trans h5b (Nat.le_trans h6b h7b)))))
    (fun j => Nat.lt_of_lt_of_le (rPrev₂.lt j)
      (Nat.le_trans h2b (Nat.le_trans h3b (Nat.le_trans h4b (Nat.le_trans h5b (Nat.le_trans h6b h7b))))))
    rMin₂.lt
  have exNext₁ : rNext₁.circuit.Extends cTot₁ := e₁
  have exNext₂ : rNext₂.circuit.Extends cTot₂ := e₂
  have exMin₁ : rMin₁.circuit.Extends cTot₁ :=
    rMin₁.circuit.extends_trans (rMin₁.circuit.extends_of_logicExtends rNext₁.ext) exNext₁
  have exMin₂ : rMin₂.circuit.Extends cTot₂ :=
    rMin₂.circuit.extends_trans (rMin₂.circuit.extends_of_logicExtends rNext₂.ext) exNext₂
  have exBd₁ : rBd₁.circuit.Extends cTot₁ :=
    rBd₁.circuit.extends_trans (rBd₁.circuit.extends_of_logicExtends rMin₁.ext) exMin₁
  have exBd₂ : rBd₂.circuit.Extends cTot₂ :=
    rBd₂.circuit.extends_trans (rBd₂.circuit.extends_of_logicExtends rMin₂.ext) exMin₂
  have exRaw₁ : rRaw₁.circuit.Extends cTot₁ :=
    rRaw₁.circuit.extends_trans (rRaw₁.circuit.extends_of_logicExtends rBd₁.ext) exBd₁
  have exRaw₂ : rRaw₂.circuit.Extends cTot₂ :=
    rRaw₂.circuit.extends_trans (rRaw₂.circuit.extends_of_logicExtends rBd₂.ext) exBd₂
  have exS1₁ : rS1₁.circuit.Extends cTot₁ :=
    rS1₁.circuit.extends_trans (rS1₁.circuit.extends_of_logicExtends rRaw₁.ext) exRaw₁
  have exS1₂ : rS1₂.circuit.Extends cTot₂ :=
    rS1₂.circuit.extends_trans (rS1₂.circuit.extends_of_logicExtends rRaw₂.ext) exRaw₂
  have exS0₁ : rS0₁.circuit.Extends cTot₁ :=
    rS0₁.circuit.extends_trans (rS0₁.circuit.extends_of_logicExtends rS1₁.ext) exS1₁
  have exS0₂ : rS0₂.circuit.Extends cTot₂ :=
    rS0₂.circuit.extends_trans (rS0₂.circuit.extends_of_logicExtends rS1₂.ext) exS1₂
  have exZ₁ : rZero₁.circuit.Extends cTot₁ :=
    rZero₁.circuit.extends_trans (rZero₁.circuit.extends_of_logicExtends rS0₁.ext) exS0₁
  have exZ₂ : rZero₂.circuit.Extends cTot₂ :=
    rZero₂.circuit.extends_trans (rZero₂.circuit.extends_of_logicExtends rS0₂.ext) exS0₂
  have hBitMem : qIff (.fvar (b₁ + x₁ ⟨s, hsa⟩)) (.fvar (b₂ + x₂ ⟨s, hsb⟩)) ∈ Γ := by
    have hlt : s < Nat.max W0a W0b := Nat.lt_of_lt_of_le hsa (Nat.le_max_left W0a W0b)
    simpa only [bvBitEq, bitAt, circuitBitVec, hsa, hsb, ↓reduceDIte] using hXEq s hlt
  let qZ := qIff (.fvar (b₁ + rZero₁.wire)) (.fvar (b₂ + rZero₂.wire))
  let Γ1 := bvEqList (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) ++ Γ
  let Γ2 := qZ :: Γ1
  let Γ3 := bvEqList (circuitBitVec b₁ rS0₁.wires) (circuitBitVec b₂ rS0₂.wires) ++ Γ2
  let Γ4 := bvEqList (circuitBitVec b₁ rS1₁.wires) (circuitBitVec b₂ rS1₂.wires) ++ Γ3
  let Γ5 := bvEqList (circuitBitVec b₁ rRaw₁.wires) (circuitBitVec b₂ rRaw₂.wires) ++ Γ4
  let Γ6 := bvEqList (circuitBitVec b₁ rBd₁.wires) (circuitBitVec b₂ rBd₂.wires) ++ Γ5
  let Γ7 := bvEqList (circuitBitVec b₁ rMin₁.wires) (circuitBitVec b₂ rMin₂.wires) ++ Γ6
  let subΓ2 : ∀ a ∈ Γ, a ∈ Γ2 := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  let subΓ3 : ∀ a ∈ Γ, a ∈ Γ3 := fun _ h => List.mem_append_right _ (subΓ2 _ h)
  let subΓ4 : ∀ a ∈ Γ, a ∈ Γ4 := fun _ h => List.mem_append_right _ (subΓ3 _ h)
  let subΓ5 : ∀ a ∈ Γ, a ∈ Γ5 := fun _ h => List.mem_append_right _ (subΓ4 _ h)
  let subΓ6 : ∀ a ∈ Γ, a ∈ Γ6 := fun _ h => List.mem_append_right _ (subΓ5 _ h)
  let subΓ7 : ∀ a ∈ Γ, a ∈ Γ7 := fun _ h => List.mem_append_right _ (subΓ6 _ h)
  let hCtx7 := lrn_ctx7_len_sz
    (bvEqList (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂))
    (bvEqList (circuitBitVec b₁ rS0₁.wires) (circuitBitVec b₂ rS0₂.wires))
    (bvEqList (circuitBitVec b₁ rS1₁.wires) (circuitBitVec b₂ rS1₂.wires))
    (bvEqList (circuitBitVec b₁ rRaw₁.wires) (circuitBitVec b₂ rRaw₂.wires))
    (bvEqList (circuitBitVec b₁ rBd₁.wires) (circuitBitVec b₂ rBd₂.wires))
    (bvEqList (circuitBitVec b₁ rMin₁.wires) (circuitBitVec b₂ rMin₂.wires)) Γ qZ
  let dLeaf := dCont.weakenSubLPoly subΓ7 hCtx7.1 hCtx7.2
  let d7 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rNext₁.wires)
    (bitVecAtom_circuitBitVec b₂ rNext₂.wires)
    (fun B dB => g0StarB_addBvIte_congr (Nat.le_refl Wouta) (Nat.le_refl Wouta)
      (Nat.le_refl Woutb) (Nat.le_refl Woutb) exNext₁ exNext₂ (Γ := Γ7) (Δ := Δ) B
      (fun φ hφ => subΓ7 φ (hDef₁ φ hφ)) (fun φ hφ => subΓ7 φ (hDef₂ φ hφ))
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_append_right _ List.mem_cons_self)))))
      (fun k hk => subΓ7 _ (hPrevEq k hk))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dB)
    dLeaf
  let d6 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rMin₁.wires)
    (bitVecAtom_circuitBitVec b₂ rMin₂.wires)
    (fun B dB => g0StarB_addBvMin_congr hWbda hWbdb exMin₁ exMin₂ (Γ := Γ6) (Δ := Δ) B
      (fun φ hφ => subΓ6 φ (hDef₁ φ hφ)) (fun φ hφ => subΓ6 φ (hDef₂ φ hφ))
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dB)
    d7
  let d5 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rBd₁.wires)
    (bitVecAtom_circuitBitVec b₂ rBd₂.wires)
    (fun B dB => hBd exBd₁ exBd₂ (Γ' := Γ5) B subΓ5
      (fun k hk => List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_cons_of_mem _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))))) dB)
    d6
  let d4 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rRaw₁.wires)
    (bitVecAtom_circuitBitVec b₂ rRaw₂.wires)
    (fun B dB => g0StarB_addBvIte_congr (Nat.le_max_right Ws0a Ws1a) (Nat.le_max_left Ws0a Ws1a)
      (Nat.le_max_right Ws0b Ws1b) (Nat.le_max_left Ws0b Ws1b) exRaw₁ exRaw₂ (Γ := Γ4) (Δ := Δ) B
      (fun φ hφ => subΓ4 φ (hDef₁ φ hφ)) (fun φ hφ => subΓ4 φ (hDef₂ φ hφ)) (subΓ4 _ hBitMem)
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk))) dB)
    d5
  let d3 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rS1₁.wires)
    (bitVecAtom_circuitBitVec b₂ rS1₂.wires)
    (fun B dB => hS1 exS1₁ exS1₂ (Γ' := Γ3) B subΓ3
      (fun k hk => List.mem_append_right _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (mem_accumList_of_lt _ hk))))
      (fun k hk => subΓ3 _ (hPrevEq k hk)) dB)
    d4
  let d2 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ rS0₁.wires)
    (bitVecAtom_circuitBitVec b₂ rS0₂.wires)
    (fun B dB => hS0 exS0₁ exS0₂ (Γ' := Γ2) B subΓ2
      (fun k hk => List.mem_cons_of_mem _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      (fun k hk => subΓ2 _ (hPrevEq k hk)) dB)
    d3
  let d1 := g0StarB_cut_single_cont qZ 7 rfl (Nat.le_of_eq (qSize_qIff_fvar _ _))
    (g0StarB_addIsZero_congr exZ₁ exZ₂ (Γ := Γ1) (Δ := Δ)
      (fun φ hφ => List.mem_append_right _ (hDef₁ φ hφ))
      (fun φ hφ => List.mem_append_right _ (hDef₂ φ hφ))
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    d2
  let d0 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b₁ cur₁) (bitVecAtom_circuitBitVec b₂ cur₂)
    (fun B dB => g0StarB_shiftRightWires_congr s x₁ x₂ z₁ z₂ b₁ b₂ B hZ₁ hZ₂ hXEq dB)
    d1
  d0.mono (Nat.add_le_add_left
    (polyCost_mono (compileLRNStep_congr_arith W0a Wouta Ws0a Ws1a Wbda W0b Woutb Ws0b Ws1b Wbdb
      P0 P1 Pbd _ _ rfl rfl) Γ Δ) BCont)

/-- Zero-prefix invariance for `compileLRNLoop`: if all bits `k ∈ [K, W0)` of `x` are `⊥` in `Γ`,
then for every `d ≤ W0 - K`, `compileLRNLoop ... d` equals `base` in `G_0^*`. -/
def g0StarB_compileLRNLoop_zero_prefix {W0 Wout Ws0 Ws1 Wbd : Nat}
    {c cTot : QCircuit} {x : Fin W0 → Nat} {z : Nat}
    {hx : ∀ j, x j < c.size} {hz : z < c.size}
    {step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    {hWbd : Wbd ≤ Wout} {base : Fin Wout → Nat} {hbase : ∀ j, base j < c.size}
    (K : Nat) :
    ∀ (d : Nat) (hd : d ≤ W0) (_hdK : d ≤ W0 - K),
      (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d hd).circuit.Extends cTot →
      ∀ {b : Nat} {Γ Δ : List QForm} (BCont : Nat),
        (∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) →
        qIff (.fvar (b + z)) .bot ∈ Γ →
        (∀ k (hk : k < W0), K ≤ k → qIff (.fvar (b + x ⟨k, hk⟩)) .bot ∈ Γ) →
        GStarBounded 0
          (bvEqList (circuitBitVec b base)
            (circuitBitVec b (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn
              hWbd base hbase d hd).wires) ++ Γ) Δ BCont →
        GStarBounded 0 Γ Δ
          (BCont + polyCost ((d + 1) * ((W0 + Wout + 1) * 20000) + 20000) Γ Δ)
  | 0, _, _, _, b, Γ, Δ, BCont, _, _, _, dCont =>
      (g0StarB_bvEq_refl (bitVecAtom_circuitBitVec b base) Γ Δ BCont dCont).mono
        (Nat.add_le_add_left (polyCost_mono (by
          simp only [Nat.zero_add, Nat.one_mul]; omega) Γ Δ) BCont)
  | d + 1, hd, hdK, hExt, b, Γ, Δ, BCont, hDef, hZ, hHiBot, dCont => by
      dsimp only [compileLRNLoop] at hExt dCont
      let rPrev := compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d (by omega)
      let s := W0 - (d + 1)
      have hs : s < W0 := by omega
      have hsK : K ≤ s := by omega
      dsimp only [compileLRNStep] at hExt dCont
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let cur := shiftRightWires s x z
      let hcur : ∀ j, cur j < rPrev.circuit.size := fun j =>
        Nat.lt_of_lt_of_le (shiftRightWires_lt s hx hz j) h1
      let rZero := addIsZero rPrev.circuit cur hcur
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rZero.ext)
      let eZ := c.logicExtends_trans rPrev.ext rZero.ext
      let rS0 := step0Fn rZero.circuit cur rPrev.wires eZ
        (fun j => Nat.lt_of_lt_of_le (hcur j) h2) (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) h2)
      let h3 := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
      let eS0 := c.logicExtends_trans eZ rS0.ext
      let rS1 := step1Fn rS0.circuit cur rPrev.wires eS0
        (fun j => Nat.lt_of_lt_of_le (hcur j) (Nat.le_trans h2 h3))
        (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2 h3))
      let h4 := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
      let eS1 := c.logicExtends_trans eS0 rS1.ext
      let rRaw := addBvIte rS1.circuit (Nat.max Ws0 Ws1) (x ⟨s, hs⟩) rS1.wires rS0.wires
        (Nat.lt_of_lt_of_le (hx ⟨s, hs⟩) (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))))
        rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4)
      let h5 := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
      let eRaw := c.logicExtends_trans eS1 rRaw.ext
      let rBd := boundFn rRaw.circuit cur eRaw
        (fun j => Nat.lt_of_lt_of_le (hcur j) (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
      let h6 := rRaw.circuit.size_le_of_extends (rRaw.circuit.extends_of_logicExtends rBd.ext)
      let rMin := addBvMin rBd.circuit Wout rRaw.wires rBd.wires
        (fun j => Nat.lt_of_lt_of_le (rRaw.lt j) h6) rBd.lt
      let h7 := rBd.circuit.size_le_of_extends (rBd.circuit.extends_of_logicExtends rMin.ext)
      let rNext := addBvIte rMin.circuit Wout rZero.wire rPrev.wires rMin.wires
        (Nat.lt_of_lt_of_le rZero.lt
          (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7)))))
        (fun j => Nat.lt_of_lt_of_le (rPrev.lt j)
          (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7))))))
        rMin.lt
      have exNext : rNext.circuit.Extends cTot := hExt
      have exZ : rZero.circuit.Extends cTot :=
        rZero.circuit.extends_trans (rZero.circuit.extends_of_logicExtends
          (rZero.circuit.logicExtends_trans rS0.ext
            (rS0.circuit.logicExtends_trans rS1.ext
              (rS1.circuit.logicExtends_trans rRaw.ext
                (rRaw.circuit.logicExtends_trans rBd.ext
                  (rBd.circuit.logicExtends_trans rMin.ext rNext.ext)))))) exNext
      have exPrev : rPrev.circuit.Extends cTot :=
        rPrev.circuit.extends_trans (rPrev.circuit.extends_of_logicExtends rZero.ext) exZ
      have hCurBot : ∀ j : Fin W0, qIff (.fvar (b + cur j)) .bot ∈ Γ := fun j => by
        dsimp only [cur, shiftRightWires]
        if hjs : j.val + s < W0 then
          simp only [hjs, ↓reduceDIte]
          exact hHiBot (j.val + s) hjs (by omega)
        else
          simp only [hjs, ↓reduceDIte]
          exact hZ
      let hBaseA := bitVecAtom_circuitBitVec b base
      let hPrevA := bitVecAtom_circuitBitVec b rPrev.wires
      let hNextA := bitVecAtom_circuitBitVec b rNext.wires
      let dStepEq : ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
          (∀ k < Nat.max Wout Wout,
            bvBitEq (circuitBitVec b base) (circuitBitVec b rPrev.wires) k ∈ Γ') →
          GStarBounded 0 (bvEqList (circuitBitVec b base) (circuitBitVec b rNext.wires) ++ Γ') Δ B' →
          GStarBounded 0 Γ' Δ (B' + polyCost ((W0 + Wout + 1) * 18500) Γ' Δ) := by
        intro Γ' B' hSub hBP dB
        let dZ := g0StarB_addIsZero_intro cur hcur exZ (Γ := Γ') (Δ := Δ)
          (fun φ hφ => hSub φ (hDef φ hφ)) (fun j => hSub _ (hCurBot j))
        let ΓZ := QForm.fvar (b + rZero.wire) :: Γ'
        let dLeafZ := dB.weakenMidLPoly (.fvar (b + rZero.wire))
          (K := Nat.max Wout Wout) (Q := Nat.max Wout Wout * 7)
          (Nat.le_of_eq (accumList_length _ _))
          (qListSize_accumList_le _ 7 _ (fun k _ => Nat.le_of_eq (qSize_bvBitEq hBaseA hNextA k)))
        let dTrans := g0StarB_pipe_bvEq hNextA hPrevA hBaseA hNextA
          (Γ := ΓZ) (Δ := Δ)
          (fun B1 dB1 => g0StarB_addBvIte_true (Nat.le_refl Wout) exNext (Γ := ΓZ) (Δ := Δ) B1
            (fun φ hφ => List.mem_cons_of_mem _ (hSub φ (hDef φ hφ))) List.mem_cons_self dB1)
          (fun B2 dB2 => g0StarB_pipe_bvEq hPrevA hNextA hBaseA hNextA
            (Γ := bvEqList (circuitBitVec b rNext.wires) (circuitBitVec b rPrev.wires) ++ ΓZ) (Δ := Δ)
            (fun B3 dB3 => g0StarB_bvEq_symm hNextA hPrevA _ Δ B3
              (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dB3)
            (fun B4 dB4 => g0StarB_bvEq_trans hBaseA hPrevA hNextA _ Δ B4
              (fun k hk => List.mem_append_right _ (List.mem_append_right _
                (List.mem_cons_of_mem _ (hBP k hk))))
              (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dB4)
            dB2)
          dLeafZ
        let P_leaf := 32 + Nat.max Wout Wout + Nat.max Wout Wout * 7
        let P_mid := ((Wout + 1) * 10500 + 10500) +
          ((Nat.max Wout Wout * 1409 + 1401) + (Nat.max Wout Wout * 4300 + 4300) +
            8 * Nat.max Wout Wout + 8 * Nat.max Wout Wout + 32) +
          8 * Nat.max Wout Wout + 8 * Nat.max Wout Wout + 32
        let dTrans' : GStarBounded 0 ΓZ Δ (B' + polyCost (P_leaf + P_mid) ΓZ Δ) :=
          dTrans.mono (by
            change (B' + polyCost P_leaf ΓZ Δ) + polyCost P_mid ΓZ Δ ≤ _
            rw [Nat.add_assoc]
            exact Nat.add_le_add_left (polyCost_add_self ΓZ Δ) B')
        let dCut := g0StarB_cut_single_cont (.fvar (b + rZero.wire)) 1 rfl (Nat.le_refl 1) dZ dTrans'
        exact dCut.mono (Nat.add_le_add_left (polyCost_mono (by
          dsimp only [P_leaf, P_mid]
          have hm : Nat.max Wout Wout = Wout := Nat.max_self Wout
          omega) Γ' Δ) B')
      exact (g0StarB_pipe_bvEq hBaseA hPrevA hBaseA hNextA
        (fun B1 dB1 => g0StarB_compileLRNLoop_zero_prefix K d (by omega) (by omega)
          exPrev B1 hDef hZ hHiBot dB1)
        (fun B2 dB2 => dStepEq B2 (fun a ha => List.mem_append_right _ ha)
          (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) dB2)
        dCont).mono (Nat.add_le_add_left (polyCost_mono (by
          have hm : Nat.max Wout Wout = Wout := Nat.max_self Wout
          have hMul : (d + 1 + 1) * ((W0 + Wout + 1) * 20000) =
              (d + 1) * ((W0 + Wout + 1) * 20000) + (W0 + Wout + 1) * 20000 := by
            rw [Nat.add_mul, Nat.one_mul]
          omega) Γ Δ) BCont)

/-- `compileLRNStep` extends `rPrev.circuit` purely logically. -/
theorem compileLRNStep_extends_prev {W0 Wout Ws0 Ws1 Wbd : Nat} (c : QCircuit)
    (xWires : Fin W0 → Nat) (zWire : Nat)
    (hx : ∀ j, xWires j < c.size) (hz : zWire < c.size)
    (step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0)
    (step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1)
    (boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd)
    (rPrev : CWireVec c Wout) (s : Nat) (hs : s < W0) :
    rPrev.circuit.LogicExtends
      (compileLRNStep c xWires zWire hx hz step0Fn step1Fn boundFn rPrev s hs).circuit := by
  dsimp only [compileLRNStep]
  let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
  let cur := shiftRightWires s xWires zWire
  let hcur : ∀ j, cur j < rPrev.circuit.size := fun j =>
    Nat.lt_of_lt_of_le (shiftRightWires_lt s hx hz j) h1
  let rZ := addIsZero rPrev.circuit cur hcur
  let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rZ.ext)
  let r0 := step0Fn rZ.circuit cur rPrev.wires (c.logicExtends_trans rPrev.ext rZ.ext)
    (fun j => Nat.lt_of_lt_of_le (hcur j) h2) (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) h2)
  let h3 := rZ.circuit.size_le_of_extends (rZ.circuit.extends_of_logicExtends r0.ext)
  let r1 := step1Fn r0.circuit cur rPrev.wires
    (c.logicExtends_trans (c.logicExtends_trans rPrev.ext rZ.ext) r0.ext)
    (fun j => Nat.lt_of_lt_of_le (hcur j) (Nat.le_trans h2 h3))
    (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2 h3))
  let h4 := r0.circuit.size_le_of_extends (r0.circuit.extends_of_logicExtends r1.ext)
  let rR := addBvIte r1.circuit (Nat.max Ws0 Ws1) (xWires ⟨s, hs⟩) r1.wires r0.wires
    (Nat.lt_of_lt_of_le (hx ⟨s, hs⟩) (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4))))
    r1.lt (fun j => Nat.lt_of_lt_of_le (r0.lt j) h4)
  let h5 := r1.circuit.size_le_of_extends (r1.circuit.extends_of_logicExtends rR.ext)
  let rB := boundFn rR.circuit cur
    (c.logicExtends_trans (c.logicExtends_trans (c.logicExtends_trans rPrev.ext rZ.ext) r0.ext)
      (r0.circuit.logicExtends_trans r1.ext rR.ext))
    (fun j => Nat.lt_of_lt_of_le (hcur j) (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
  let h6 := rR.circuit.size_le_of_extends (rR.circuit.extends_of_logicExtends rB.ext)
  let rM := addBvMin rB.circuit Wout rR.wires rB.wires
    (fun j => Nat.lt_of_lt_of_le (rR.lt j) h6) rB.lt
  let h7 := rB.circuit.size_le_of_extends (rB.circuit.extends_of_logicExtends rM.ext)
  let rN := addBvIte rM.circuit Wout rZ.wire rPrev.wires rM.wires
    (Nat.lt_of_lt_of_le rZ.lt (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7)))))
    (fun j => Nat.lt_of_lt_of_le (rPrev.lt j)
      (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_trans h5 (Nat.le_trans h6 h7))))))
    rM.lt
  exact rPrev.circuit.logicExtends_trans rZ.ext
    (rZ.circuit.logicExtends_trans r0.ext
      (r0.circuit.logicExtends_trans r1.ext
        (r1.circuit.logicExtends_trans rR.ext
          (rR.circuit.logicExtends_trans rB.ext
            (rB.circuit.logicExtends_trans rM.ext rN.ext)))))

/-- Lockstep `t`-iteration congruence for `compileLRNLoop` starting from offset `(W0a - K, W0b - K)`
for `K ≤ W0a` and `K ≤ W0b`. -/
def g0StarB_compileLRNLoop_lockstep {W0a Wouta Ws0a Ws1a Wbda W0b Woutb Ws0b Ws1b Wbdb : Nat}
    {c₁ c₂ cTot₁ cTot₂ : QCircuit} {x₁ : Fin W0a → Nat} {x₂ : Fin W0b → Nat} {z₁ z₂ : Nat}
    {hx₁ : ∀ j, x₁ j < c₁.size} {hz₁ : z₁ < c₁.size} {hx₂ : ∀ j, x₂ j < c₂.size} {hz₂ : z₂ < c₂.size}
    {step0a : ∀ (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin Wouta → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0a}
    {step0b : ∀ (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin Woutb → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0b}
    {step1a : ∀ (c' : QCircuit) (curW : Fin W0a → Nat) (prevW : Fin Wouta → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1a}
    {step1b : ∀ (c' : QCircuit) (curW : Fin W0b → Nat) (prevW : Fin Woutb → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1b}
    {bounda : ∀ (c' : QCircuit) (curW : Fin W0a → Nat),
      c₁.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbda}
    {boundb : ∀ (c' : QCircuit) (curW : Fin W0b → Nat),
      c₂.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbdb}
    (hWbda : Wbda ≤ Wouta) (hWbdb : Wbdb ≤ Woutb)
    {base₁ : Fin Wouta → Nat} {hb₁ : ∀ j, base₁ j < c₁.size}
    {base₂ : Fin Woutb → Nat} {hb₂ : ∀ j, base₂ j < c₂.size}
    (K : Nat) (hKa : K ≤ W0a) (hKb : K ≤ W0b) (PInit P0 P1 Pbd : Nat) {b₁ b₂ : Nat}
    {Γ Δ : List QForm} (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (hZ₁ : qIff (.fvar (b₁ + z₁)) .bot ∈ Γ) (hZ₂ : qIff (.fvar (b₂ + z₂)) .bot ∈ Γ)
    (hXEq : ∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ x₁) (circuitBitVec b₂ x₂) k ∈ Γ)
    (hInit : ∀ (B' : Nat),
      GStarBounded 0
        (bvEqList
          (circuitBitVec b₁ (compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda hWbda base₁ hb₁
            (W0a - K) (Nat.sub_le _ _)).wires)
          (circuitBitVec b₂ (compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb hWbdb base₂ hb₂
            (W0b - K) (Nat.sub_le _ _)).wires) ++ Γ) Δ B' →
      GStarBounded 0 Γ Δ (B' + polyCost PInit Γ Δ))
    (hS0 : ∀ {c₁' c₂' cur₁ cur₂ prev₁ prev₂ he₁ he₂ hc₁ hp₁ hc₂ hp₂},
      (step0a c₁' cur₁ prev₁ he₁ hc₁ hp₁).circuit.Extends cTot₁ →
      (step0b c₂' cur₂ prev₂ he₂ hc₂ hp₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        (∀ k < Nat.max Wouta Woutb, bvBitEq (circuitBitVec b₁ prev₁) (circuitBitVec b₂ prev₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (step0a c₁' cur₁ prev₁ he₁ hc₁ hp₁).wires)
            (circuitBitVec b₂ (step0b c₂' cur₂ prev₂ he₂ hc₂ hp₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost P0 Γ' Δ))
    (hS1 : ∀ {c₁' c₂' cur₁ cur₂ prev₁ prev₂ he₁ he₂ hc₁ hp₁ hc₂ hp₂},
      (step1a c₁' cur₁ prev₁ he₁ hc₁ hp₁).circuit.Extends cTot₁ →
      (step1b c₂' cur₂ prev₂ he₂ hc₂ hp₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        (∀ k < Nat.max Wouta Woutb, bvBitEq (circuitBitVec b₁ prev₁) (circuitBitVec b₂ prev₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (step1a c₁' cur₁ prev₁ he₁ hc₁ hp₁).wires)
            (circuitBitVec b₂ (step1b c₂' cur₂ prev₂ he₂ hc₂ hp₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost P1 Γ' Δ))
    (hBd : ∀ {c₁' c₂' cur₁ cur₂ he₁ he₂ hc₁ hc₂},
      (bounda c₁' cur₁ he₁ hc₁).circuit.Extends cTot₁ →
      (boundb c₂' cur₂ he₂ hc₂).circuit.Extends cTot₂ →
      ∀ {Γ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
        (∀ k < Nat.max W0a W0b, bvBitEq (circuitBitVec b₁ cur₁) (circuitBitVec b₂ cur₂) k ∈ Γ') →
        GStarBounded 0
          (bvEqList (circuitBitVec b₁ (bounda c₁' cur₁ he₁ hc₁).wires)
            (circuitBitVec b₂ (boundb c₂' cur₂ he₂ hc₂).wires) ++ Γ') Δ B' →
        GStarBounded 0 Γ' Δ (B' + polyCost Pbd Γ' Δ)) :
    ∀ (t : Nat) (_ht : t ≤ K) (hda : W0a - K + t ≤ W0a) (hdb : W0b - K + t ≤ W0b),
      (compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda hWbda base₁ hb₁
        (W0a - K + t) hda).circuit.Extends cTot₁ →
      (compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb hWbdb base₂ hb₂
        (W0b - K + t) hdb).circuit.Extends cTot₂ →
      ∀ (BCont : Nat),
        GStarBounded 0
          (bvEqList
            (circuitBitVec b₁ (compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda hWbda base₁ hb₁
              (W0a - K + t) hda).wires)
            (circuitBitVec b₂ (compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb hWbdb base₂ hb₂
              (W0b - K + t) hdb).wires) ++ Γ) Δ BCont →
        GStarBounded 0 Γ Δ
          (BCont + polyCost (PInit + t * (P0 + P1 + Pbd +
            (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) *
              (W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2) * 410000))
            Γ Δ)
  | 0, _, _, _, _, _, BCont, dCont =>
      (hInit BCont dCont).mono (Nat.add_le_add_left (polyCost_mono (by
        simp only [Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _) Γ Δ) BCont)
  | t + 1, ht, hda, hdb, e₁, e₂, BCont, dCont => by
      have hAddA : W0a - K + (t + 1) = (W0a - K + t) + 1 := (Nat.add_assoc _ _ _).symm
      have hAddB : W0b - K + (t + 1) = (W0b - K + t) + 1 := (Nat.add_assoc _ _ _).symm
      let da := W0a - K + t
      let db := W0b - K + t
      have hda' : da ≤ W0a := by omega
      have hdb' : db ≤ W0b := by omega
      let rPrev₁ := compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda hWbda base₁ hb₁ da hda'
      let rPrev₂ := compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb hWbdb base₂ hb₂ db hdb'
      let s := W0a - (da + 1)
      have hsa : s < W0a := by omega
      have hsb : s < W0b := by omega
      have hsEq : W0b - (db + 1) = s := by omega
      let rStep₁ := compileLRNStep c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda rPrev₁ s hsa
      let rStep₂ := compileLRNStep c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb rPrev₂ s hsb
      have hEq1 : compileLRNLoop c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda hWbda base₁ hb₁
          (W0a - K + (t + 1)) hda = rStep₁ := by cases hAddA; rfl
      have hEq2 : compileLRNLoop c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb hWbdb base₂ hb₂
          (W0b - K + (t + 1)) hdb = rStep₂ := by
        cases hAddB
        dsimp only [compileLRNLoop, rPrev₂, rStep₂]
        congr 1
      have eStep₁ : rStep₁.circuit.Extends cTot₁ := hEq1 ▸ e₁
      have eStep₂ : rStep₂.circuit.Extends cTot₂ := hEq2 ▸ e₂
      have ePrev₁ : rPrev₁.circuit.Extends cTot₁ :=
        rPrev₁.circuit.extends_trans (rPrev₁.circuit.extends_of_logicExtends
          (compileLRNStep_extends_prev c₁ x₁ z₁ hx₁ hz₁ step0a step1a bounda rPrev₁ s hsa)) eStep₁
      have ePrev₂ : rPrev₂.circuit.Extends cTot₂ :=
        rPrev₂.circuit.extends_trans (rPrev₂.circuit.extends_of_logicExtends
          (compileLRNStep_extends_prev c₂ x₂ z₂ hx₂ hz₂ step0b step1b boundb rPrev₂ s hsb)) eStep₂
      let dCont' : GStarBounded 0
          (bvEqList (circuitBitVec b₁ rStep₁.wires) (circuitBitVec b₂ rStep₂.wires) ++ Γ) Δ BCont :=
        dCont.castL (by rw [hEq1, hEq2])
      exact (g0StarB_pipe_bvEq (bitVecAtom_circuitBitVec b₁ rPrev₁.wires)
        (bitVecAtom_circuitBitVec b₂ rPrev₂.wires) (bitVecAtom_circuitBitVec b₁ rStep₁.wires)
        (bitVecAtom_circuitBitVec b₂ rStep₂.wires)
        (fun B1 dB1 => g0StarB_compileLRNLoop_lockstep hWbda hWbdb K hKa hKb PInit P0 P1 Pbd
          hDef₁ hDef₂ hZ₁ hZ₂ hXEq hInit hS0 hS1 hBd t (by omega) hda' hdb' ePrev₁ ePrev₂ B1 dB1)
        (fun B2 dB2 => g0StarB_compileLRNStep_congr hWbda hWbdb rPrev₁ rPrev₂ s hsa hsb
          eStep₁ eStep₂ P0 P1 Pbd B2
          (fun φ hφ => List.mem_append_right _ (hDef₁ φ hφ))
          (fun φ hφ => List.mem_append_right _ (hDef₂ φ hφ))
          (List.mem_append_right _ hZ₁) (List.mem_append_right _ hZ₂)
          (fun k hk => List.mem_append_right _ (hXEq k hk))
          (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
          (fun {_ _ _ _ _ _ _ _ _ _ _ _} ex0a ex0b {_} B' hSub hcEq hpEq dB =>
            hS0 ex0a ex0b B' (fun a ha => hSub a (List.mem_append_right _ ha)) hcEq hpEq dB)
          (fun {_ _ _ _ _ _ _ _ _ _ _ _} ex1a ex1b {_} B' hSub hcEq hpEq dB =>
            hS1 ex1a ex1b B' (fun a ha => hSub a (List.mem_append_right _ ha)) hcEq hpEq dB)
          (fun {_ _ _ _ _ _ _ _} exba exbb {_} B' hSub hcEq dB =>
            hBd exba exbb B' (fun a ha => hSub a (List.mem_append_right _ ha)) hcEq dB) dB2)
        dCont').mono (Nat.add_le_add_left (polyCost_mono (by
          let S := W0a + Wouta + Ws0a + Ws1a + Wbda + W0b + Woutb + Ws0b + Ws1b + Wbdb + 2
          have hSS : S ≤ S * S := Nat.le_mul_of_pos_left S (by dsimp only [S]; omega)
          have hm : Nat.max Wouta Woutb ≤ S :=
            Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩
          have hMul : (t + 1) * (P0 + P1 + Pbd + S * S * 410000) =
              t * (P0 + P1 + Pbd + S * S * 410000) + (P0 + P1 + Pbd + S * S * 410000) := by
            rw [Nat.add_mul, Nat.one_mul]
          have hLin : ∀ Q : Nat, S ≤ Q → (P0 + P1 + Pbd + Q * 400000) + 8 * Nat.max Wouta Woutb +
              8 * Nat.max Wouta Woutb + 32 ≤ P0 + P1 + Pbd + Q * 410000 := by
            intro Q _; omega
          have hStepLe := hLin (S * S) hSS
          change (PInit + t * (P0 + P1 + Pbd + S * S * 410000)) +
            (P0 + P1 + Pbd + S * S * 400000) + 8 * Nat.max Wouta Woutb +
            8 * Nat.max Wouta Woutb + 32 ≤ PInit + (t + 1) * (P0 + P1 + Pbd + S * S * 410000)
          rw [hMul]
          omega) Γ Δ) BCont)

end PNP.S12ToG1Star


