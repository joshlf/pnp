import PNP.ProofAutomatabilityCore

/-!
# Extended Frege Non-Automatability Barrier via `EFTFNPCanonicalPair`

This module specializes `PNP.ProofAutomatabilityCore` to Extended Frege (`EF`) and wires it
directly to `PNP.EFTFNPCanonicalPair.efConcreteCanonPair_isCanonical` (`TIER 1F`):
1. `efProof_restrict` shows that `EFProof` is closed under twin-variable `z`-restrictions
   (`splitTwinCNF split z`) whenever `split.evalB y z = true`.
2. `eftfnpBot_to_efProof` converts every `EFTFNPProof botCircuitTFNP cnf` into a pure
   `EFProof cnf` with linear proof-size overhead.
3. `ef_weaklyAutomatable_implies_concrete_canon_pair_separable`,
   `ef_not_weaklyAutomatable_of_hard_disjoint_np_pair`,
   `ef_not_weaklyAutomatable_of_crypto_commitment`, and
   `ef_weaklyAutomatable_iff_poly_distinguisher_canon_pair` establish that any hard disjoint
   NP pair or `EF`-refuted cryptographic commitment blocks (weak) automatability of `EF`.
4. `p_optimal_and_automatable_bridge` combines `p`-optimal disjoint-NP-pair separation with
   the `EF` canonical-pair barrier.
-/

namespace PNP.EFAutomatabilityBarrier

open PNP.SATCertificate
open PNP.OptimalProofSystems
open PNP.ProofAutomatabilityCore
open PNP.BoundedDepthFregeAndInterpolation
open PNP.ExtendedFregeTFNPWitnessing
open PNP.EFTFNPCanonicalPair
open PNP.PigeonholeTreeResolution (Lit Clause CNF)

/-! ## Section 1: Twin-Variable Restriction and `EFTFNP` → `EF` Translation -/


/-! ### 4.1 Twin-Variable `Y`-Restriction for `EFProof` (`efProof_restrict`) -/

/-- Variable substitution replacing `Y`-variables in `Fin (nA + nB + nZ + m)` by Boolean
constants determined by `y : FiniteSearch.Assignment nB`, preserving `X`- and `Z`-variables, and
shifting extension indices from `nA + nB + nZ + i` to `nA + nB + 2 * nZ + i`. -/
def substYVar {nA nB nZ m : Nat} (y : FiniteSearch.Assignment nB)
    (v : Fin (nA + nB + nZ + m)) : FregeFormula (nA + nB + 2 * nZ + m) :=
  if _ : v.val < nA then .var ⟨v.val, by omega⟩
  else if _ : v.val < nA + nB then
    if y ⟨v.val - nA, by omega⟩ then fregeTop else .falsum
  else if _ : v.val < nA + nB + nZ then .var ⟨v.val, by omega⟩
  else .var ⟨v.val + nZ, by omega⟩

/-- Propositional substitution along `substYVar y`. -/
def substYFormula {nA nB nZ m : Nat} (y : FiniteSearch.Assignment nB)
    (φ : FregeFormula (nA + nB + nZ + m)) : FregeFormula (nA + nB + 2 * nZ + m) :=
  substFormula (substYVar y) φ

private theorem substYVar_ext {nA nB nZ m : Nat} (y : FiniteSearch.Assignment nB)
    (i : Nat) (hi : i < m) :
    substYVar y ⟨(nA + nB + nZ) + i, by omega⟩ =
      (.var ⟨(nA + nB + 2 * nZ) + i, by omega⟩ : FregeFormula (nA + nB + 2 * nZ + m)) := by
  dsimp only [substYVar]
  have h1 : ¬((nA + nB + nZ) + i < nA) := by omega
  have h2 : ¬((nA + nB + nZ) + i < nA + nB) := by omega
  have h3 : ¬((nA + nB + nZ) + i < nA + nB + nZ) := by omega
  simp only [h1, h2, h3, ↓reduceDIte]
  congr 1; apply Fin.ext; dsimp; omega

private theorem substYVar_usesVarsLt {nA nB nZ m k : Nat} (y : FiniteSearch.Assignment nB)
    (v : Fin (nA + nB + nZ + m)) (hv : v.val < nA + nB + nZ + k) :
    formulaUsesVarsLt (nA + nB + 2 * nZ + k) (substYVar y v) = true := by
  dsimp only [substYVar]
  split_ifs with h1 h2 h3 hy
  · simp only [formulaUsesVarsLt, decide_eq_true_eq]; omega
  · rfl
  · rfl
  · simp only [formulaUsesVarsLt, decide_eq_true_eq]; omega
  · simp only [formulaUsesVarsLt, decide_eq_true_eq]; omega

private theorem substYFormula_usesVarsLt {nA nB nZ m k : Nat} (y : FiniteSearch.Assignment nB)
    {φ : FregeFormula (nA + nB + nZ + m)} (hφ : formulaUsesVarsLt (nA + nB + nZ + k) φ = true) :
    formulaUsesVarsLt (nA + nB + 2 * nZ + k) (substYFormula y φ) = true := by
  induction φ with
  | var v => exact substYVar_usesVarsLt y v (of_decide_eq_true hφ)
  | falsum => rfl
  | imp φ ψ ih₁ ih₂ =>
      simp only [substYFormula, substFormula, formulaUsesVarsLt, Bool.and_eq_true] at hφ ⊢
      exact ⟨ih₁ hφ.1, ih₂ hφ.2⟩

private theorem substYFormula_extDefsValid {nA nB nZ m : Nat} (y : FiniteSearch.Assignment nB) :
    ∀ (idx : Nat) (defs : List (FregeFormula (nA + nB + nZ + m))),
      extDefsValid (nA + nB + nZ) m idx defs = true →
      extDefsValid (nA + nB + 2 * nZ) m idx (defs.map (substYFormula y)) = true
  | _, [], _ => rfl
  | idx, φ :: rest, h => by
      simp only [extDefsValid, Bool.and_eq_true, List.map_cons] at h ⊢
      exact ⟨substYFormula_usesVarsLt y h.1, substYFormula_extDefsValid y (idx + 1) rest h.2⟩

private theorem substYFormula_lift_isAClause {nA nB nZ m : Nat} (y : FiniteSearch.Assignment nB) :
    ∀ (c : Clause (nA + nB + nZ)),
      isAClause nA nB nZ c = true →
      substYFormula y (liftFormula m (clauseToFrege c)) =
        liftFormula m (clauseToFrege (liftClause (by omega : nA + nB + nZ ≤ nA + nB + 2 * nZ) c))
  | [], _ => rfl
  | l :: ls, hc => by
      simp only [isAClause, List.all_cons, Bool.and_eq_true] at hc
      have ih := substYFormula_lift_isAClause (m := m) y ls hc.2
      have hLit : substYFormula y (liftFormula m (litToFrege l)) =
          liftFormula m (litToFrege (liftLit (by omega : nA + nB + nZ ≤ nA + nB + 2 * nZ) l)) := by
        have hNotY := hc.1
        dsimp only [isVarY, Bool.not_eq_true'] at hNotY
        have hv : l.var.val < nA ∨ nA + nB ≤ l.var.val := by
          simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hNotY
          rcases hNotY with hA | hB
          · exact Or.inl (Nat.lt_of_not_le hA)
          · rcases Nat.lt_or_ge l.var.val nA with hA | hGe
            · exact Or.inl hA
            · exact Or.inr (Nat.le_of_not_lt hB)
        have hSub : substYVar y (Fin.castAdd m l.var) =
            FregeFormula.var (Fin.castAdd m (liftLit (by omega) l).var) := by
          dsimp only [substYVar, liftLit, Fin.castAdd, Fin.castLE]
          rcases hv with hA | hGe
          · simp only [hA, ↓reduceDIte]
          · have h1 : ¬(l.var.val < nA) := Nat.not_lt_of_ge (by omega)
            have h2 : ¬(l.var.val < nA + nB) := Nat.not_lt_of_ge hGe
            have h3 : l.var.val < nA + nB + nZ := l.var.isLt
            simp only [h1, h2, h3, ↓reduceDIte]
        cases hs : l.sign <;>
          simp only [litToFrege, liftFormula, FregeFormula.neg, substYFormula, substFormula, liftLit, hs,
            ↓reduceIte, Bool.false_eq_true]
        · change (substYVar y (Fin.castAdd m l.var)).imp FregeFormula.falsum =
            (FregeFormula.var (Fin.castAdd m (liftLit (by omega) l).var)).imp FregeFormula.falsum
          rw [hSub]
        · exact hSub
      change FregeFormula.imp (substYFormula y (liftFormula m (litToFrege l))).neg
          (substYFormula y (liftFormula m (clauseToFrege ls))) =
        FregeFormula.imp (liftFormula m (litToFrege (liftLit (by omega) l))).neg
          (liftFormula m (clauseToFrege (liftClause (by omega) ls)))
      rw [hLit, ih]

private theorem substYFormula_imp {nA nB nZ m : Nat} (y : FiniteSearch.Assignment nB)
    (φ ψ : FregeFormula (nA + nB + nZ + m)) :
    substYFormula y (.imp φ ψ) = .imp (substYFormula y φ) (substYFormula y ψ) := rfl

private theorem substYFormula_falsum {nA nB nZ m : Nat} (y : FiniteSearch.Assignment nB) :
    substYFormula (nA := nA) (nB := nB) (nZ := nZ) (m := m) y .falsum = .falsum := rfl

private theorem substYFormula_neg {nA nB nZ m : Nat} (y : FiniteSearch.Assignment nB)
    (φ : FregeFormula (nA + nB + nZ + m)) :
    substYFormula y φ.neg = (substYFormula y φ).neg := rfl

private theorem splitTwinXorClauses_mem {nA nB nZ : Nat} (j : Fin nZ) (b : Bool) :
    let vj : Fin (nA + nB + 2 * nZ) := ⟨nA + nB + j.val, by omega⟩
    let wj : Fin (nA + nB + 2 * nZ) := ⟨nA + nB + nZ + j.val, by omega⟩
    [⟨vj, b⟩, ⟨wj, b⟩] ∈ splitTwinXorClauses nA nB nZ := by
  dsimp only [splitTwinXorClauses]
  refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
  cases b <;> simp

private theorem splitTwinPinClauses_mem {nA nB nZ : Nat} (z : FiniteSearch.Assignment nZ)
    (j : Fin nZ) :
    splitTwinPinClause nA nB nZ j (z j) ∈ splitTwinPinClauses nA nB nZ z :=
  List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩

/-- Target `EF` formula for a shared `Z`-pin variable `j : Fin nZ` under `z`. -/
private def twinZPinFormula {nA nB nZ m : Nat} (z : FiniteSearch.Assignment nZ) (j : Fin nZ) :
    FregeFormula (nA + nB + 2 * nZ + m) :=
  let vj : Fin (nA + nB + 2 * nZ + m) := ⟨nA + nB + j.val, by omega⟩
  if z j then FregeFormula.var vj else (FregeFormula.var vj).neg

private def EFExtends {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b0 b1 : EFBuilder hyps extDefs) : Prop :=
  b0.lines.length ≤ b1.lines.length ∧ ∀ idx χ, b0.HasLine idx χ → b1.HasLine idx χ

private theorem EFExtends.refl {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs) : EFExtends b b :=
  ⟨Nat.le_refl _, fun _ _ h => h⟩

private theorem EFExtends.trans {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b0 b1 b2 : EFBuilder hyps extDefs}
    (h01 : EFExtends b0 b1) (h12 : EFExtends b1 b2) : EFExtends b0 b2 :=
  ⟨Nat.le_trans h01.1 h12.1, fun idx χ h => h12.2 idx χ (h01.2 idx χ h)⟩

private def EFDerives {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    (φ : FregeFormula (n + m)) : Prop :=
  ∃ idx, b.HasLine idx φ

private theorem EFDerives.mono {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b0 b1 : EFBuilder hyps extDefs}
    {φ : FregeFormula (n + m)} (hExt : EFExtends b0 b1) (h : EFDerives b0 φ) : EFDerives b1 φ :=
  let ⟨idx, hidx⟩ := h
  ⟨idx, hExt.2 idx φ hidx⟩

private def EFStepBound {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b0 : EFBuilder hyps extDefs)
    (cost : Nat) (φ : FregeFormula (n + m)) : Prop :=
  ∃ b1 : EFBuilder hyps extDefs,
    EFExtends b0 b1 ∧ b1.lines.length ≤ b0.lines.length + cost ∧ EFDerives b1 φ

private theorem hasCast {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b : EFBuilder hyps extDefs} {i : Nat}
    {φ ψ : FregeFormula (n + m)} (h : φ = ψ) (hi : b.HasLine i φ) : b.HasLine i ψ :=
  h ▸ hi

private theorem bRes_extends {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b0 : EFBuilder hyps extDefs}
    {φ : FregeFormula (n + m)} {c : Nat} (r : BRes b0 φ c) : EFExtends b0 r.b := by
  refine ⟨?_, r.mono⟩
  by_cases h0 : b0.lines.length = 0
  · rw [h0]; exact Nat.zero_le _
  · have hlt : b0.lines.length - 1 < b0.lines.length := Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
    have hline : b0.HasLine (b0.lines.length - 1) (b0.lines[b0.lines.length - 1]'hlt) :=
      ⟨hlt, by simp [List.getD_eq_getElem?_getD, hlt]⟩
    have := (r.mono _ _ hline).1
    omega

private theorem step_ofBRes {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b0 : EFBuilder hyps extDefs}
    {φ : FregeFormula (n + m)} {c : Nat} (r : BRes b0 φ c) : EFStepBound b0 c φ :=
  ⟨r.b, bRes_extends r, r.len_le, ⟨r.idx, r.has⟩⟩

private theorem step_ofDerives {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b0 : EFBuilder hyps extDefs}
    {φ : FregeFormula (n + m)} (h : EFDerives b0 φ) : EFStepBound b0 0 φ :=
  ⟨b0, EFExtends.refl b0, Nat.le_refl _, h⟩

private theorem step_widen {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b0 : EFBuilder hyps extDefs}
    {φ : FregeFormula (n + m)} {c₁ c₂ : Nat} (h : EFStepBound b0 c₁ φ) (hle : c₁ ≤ c₂) :
    EFStepBound b0 c₂ φ :=
  let ⟨b1, hExt, hLen, hDer⟩ := h
  ⟨b1, hExt, Nat.le_trans hLen (Nat.add_le_add_left hle _), hDer⟩

private theorem step_mp {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b0 : EFBuilder hyps extDefs}
    {φ ψ : FregeFormula (n + m)} (hφ : EFDerives b0 φ) (hφψ : EFDerives b0 (.imp φ ψ)) :
    EFStepBound b0 1 ψ := by
  obtain ⟨i, hi⟩ := hφ
  obtain ⟨j, hj⟩ := hφψ
  exact step_ofBRes (bMP b0 hi hj)

private theorem derives_copyLast {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} {b0 : EFBuilder hyps extDefs}
    {φ : FregeFormula (n + m)} (h : EFDerives b0 φ) :
    ∃ b1 : EFBuilder hyps extDefs,
      EFExtends b0 b1 ∧ b1.lines.length ≤ b0.lines.length + 8 ∧
      b1.steps ≠ [] ∧ b1.HasLine (b1.lines.length - 1) φ := by
  obtain ⟨i, hi⟩ := h
  let rTop := bTop b0
  let rImp := bWeakenImp rTop.b (rTop.mono _ _ hi) fregeTop
  let rFin := bMP rImp.b (rImp.mono _ _ rTop.has) rImp.has
  let rAll := rTop.chain (rImp.chain rFin)
  have hne : rAll.b.steps ≠ [] := by
    intro he
    have h0 : rAll.b.lines.length = 0 := by rw [rAll.b.lines_length, he, List.length_nil]
    have := rAll.has.1
    omega
  have hlast : rAll.b.HasLine (rAll.b.lines.length - 1) φ := by
    have hidx : rAll.idx = rAll.b.lines.length - 1 := by
      dsimp only [rAll, BRes.chain, rFin, bMP, EFBuilder.push]
      simp
    exact hidx ▸ rAll.has
  exact ⟨rAll.b, bRes_extends rAll, rAll.len_le, hne, hlast⟩

private theorem twinZPin_step {nA nB nZ m : Nat}
    {split : SplitCNF nA nB nZ} {z : FiniteSearch.Assignment nZ}
    {extDefs : List (FregeFormula (nA + nB + 2 * nZ + m))}
    (b0 : EFBuilder ((splitTwinCNF split z).map clauseToFrege) extDefs) (j : Fin nZ) :
    EFStepBound b0 35 (twinZPinFormula z j) := by
  let hyps := (splitTwinCNF split z).map clauseToFrege
  let vj0 : Fin (nA + nB + 2 * nZ) := ⟨nA + nB + j.val, by omega⟩
  let wj0 : Fin (nA + nB + 2 * nZ) := ⟨nA + nB + nZ + j.val, by omega⟩
  let vj : Fin (nA + nB + 2 * nZ + m) := ⟨nA + nB + j.val, by omega⟩
  let wj : Fin (nA + nB + 2 * nZ + m) := ⟨nA + nB + nZ + j.val, by omega⟩
  cases hz : z j with
  | true =>
      have hxXor : clauseToFrege [⟨vj0, true⟩, ⟨wj0, true⟩] ∈ hyps :=
        List.mem_map.mpr ⟨_, List.mem_append_left _
          (List.mem_append_right _ (splitTwinXorClauses_mem j true)), rfl⟩
      have hxPin : clauseToFrege (splitTwinPinClause nA nB nZ j true) ∈ hyps :=
        List.mem_map.mpr ⟨_, List.mem_append_right _ (hz ▸ splitTwinPinClauses_mem z j), rfl⟩
      have hF1 : liftFormula m (clauseToFrege [⟨vj0, true⟩, ⟨wj0, true⟩]) =
          FregeFormula.imp (FregeFormula.var vj).neg
            (FregeFormula.imp (FregeFormula.var wj).neg FregeFormula.falsum) := rfl
      have hF2 : liftFormula m (clauseToFrege (splitTwinPinClause nA nB nZ j true)) =
          FregeFormula.imp (FregeFormula.var vj).neg
            (FregeFormula.imp (FregeFormula.var wj).neg.neg FregeFormula.falsum) := by
        dsimp only [splitTwinPinClause]; rfl
      let r1 := bHyp b0 (clauseToFrege [⟨vj0, true⟩, ⟨wj0, true⟩]) hxXor
      let r2 := bHyp r1.b (clauseToFrege (splitTwinPinClause nA nB nZ j true)) hxPin
      let r3 := bImpMP r2.b (r2.mono _ _ (hasCast hF1 r1.has)) (hasCast hF2 r2.has)
      let r4 := bDN r3.b r3.has
      have hRes : FregeFormula.var vj = twinZPinFormula (m := m) z j := by
        simp [twinZPinFormula, hz, vj]
      exact step_ofBRes (hRes ▸ (r1.chain (r2.chain (r3.chain r4))).widen (by decide))
  | false =>
      have hxXor : clauseToFrege [⟨vj0, false⟩, ⟨wj0, false⟩] ∈ hyps :=
        List.mem_map.mpr ⟨_, List.mem_append_left _
          (List.mem_append_right _ (splitTwinXorClauses_mem j false)), rfl⟩
      have hxPin : clauseToFrege (splitTwinPinClause nA nB nZ j false) ∈ hyps :=
        List.mem_map.mpr ⟨_, List.mem_append_right _ (hz ▸ splitTwinPinClauses_mem z j), rfl⟩
      have hF1 : liftFormula m (clauseToFrege [⟨vj0, false⟩, ⟨wj0, false⟩]) =
          FregeFormula.imp (FregeFormula.var vj).neg.neg
            (FregeFormula.imp (FregeFormula.var wj).neg.neg FregeFormula.falsum) := rfl
      have hF2 : liftFormula m (clauseToFrege (splitTwinPinClause nA nB nZ j false)) =
          FregeFormula.imp (FregeFormula.var vj).neg.neg
            (FregeFormula.imp (FregeFormula.var wj).neg FregeFormula.falsum) := by
        dsimp only [splitTwinPinClause]; rfl
      let r1 := bHyp b0 (clauseToFrege [⟨vj0, false⟩, ⟨wj0, false⟩]) hxXor
      let r2 := bHyp r1.b (clauseToFrege (splitTwinPinClause nA nB nZ j false)) hxPin
      let r3 := bImpMP r2.b (hasCast hF2 r2.has) (r2.mono _ _ (hasCast hF1 r1.has))
      let r4 := bDNI r3.b (FregeFormula.var vj)
      let r5 := bSyll r4.b r4.has (r4.mono _ _ r3.has)
      have hRes : (FregeFormula.var vj).neg = twinZPinFormula (m := m) z j := by
        simp [twinZPinFormula, hz, vj]
      exact step_ofBRes (hRes ▸ (r1.chain (r2.chain (r3.chain (r4.chain r5)))).widen (by decide))

private theorem deriveTwinZPins {nA nB nZ m : Nat}
    (split : SplitCNF nA nB nZ) (z : FiniteSearch.Assignment nZ)
    (extDefs : List (FregeFormula (nA + nB + 2 * nZ + m)))
    (b0 : EFBuilder ((splitTwinCNF split z).map clauseToFrege) extDefs) :
    ∀ k ≤ nZ, ∃ b1 : EFBuilder ((splitTwinCNF split z).map clauseToFrege) extDefs,
      EFExtends b0 b1 ∧ b1.lines.length ≤ b0.lines.length + 35 * k ∧
      ∀ j : Fin nZ, j.val < k → EFDerives b1 (twinZPinFormula z j)
  | 0, _ => ⟨b0, EFExtends.refl b0, by simp, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | k + 1, hk => by
      obtain ⟨bPrev, hExt1, hLen1, hHas1⟩ := deriveTwinZPins split z extDefs b0 k (by omega)
      obtain ⟨bNext, hExt2, hLen2, hDer⟩ := twinZPin_step bPrev ⟨k, hk⟩
      refine ⟨bNext, hExt1.trans hExt2, by omega, fun j hj => ?_⟩
      by_cases hjk : j.val < k
      · exact EFDerives.mono hExt2 (hHas1 j hjk)
      · have hjv : j.val = k := by omega
        have hjeq : j = ⟨k, hk⟩ := Fin.ext hjv
        exact hjeq ▸ hDer

private theorem lit_eval_splitAssign_notX {nA nB nZ : Nat}
    (y : FiniteSearch.Assignment nB) (z : FiniteSearch.Assignment nZ)
    (l : Lit (nA + nB + nZ)) (hnx : ¬(l.var.val < nA)) :
    (l.eval (splitAssign (fun _ => false) y z) = true) ↔
      (if hB : l.var.val < nA + nB then y ⟨l.var.val - nA, by omega⟩ = l.sign
       else z ⟨l.var.val - (nA + nB), by omega⟩ = l.sign) := by
  dsimp only [Lit.eval, splitAssign]
  by_cases hB : l.var.val < nA + nB <;> simp [hnx, hB, beq_iff_eq]

private theorem substLitSat_step {nA nB nZ m : Nat}
    {split : SplitCNF nA nB nZ} {z : FiniteSearch.Assignment nZ}
    {extDefs : List (FregeFormula (nA + nB + 2 * nZ + m))}
    (y : FiniteSearch.Assignment nB)
    (b0 : EFBuilder ((splitTwinCNF split z).map clauseToFrege) extDefs)
    (hbPins : ∀ j : Fin nZ, EFDerives b0 (twinZPinFormula z j))
    (l : Lit (nA + nB + nZ)) (hnx : ¬(l.var.val < nA))
    (hl : l.eval (splitAssign (fun _ => false) y z) = true) :
    EFStepBound b0 5 (substYFormula y (liftFormula m (litToFrege l))) := by
  by_cases hB : l.var.val < nA + nB
  · have hy : y ⟨l.var.val - nA, by omega⟩ = l.sign := by
      simpa [hB] using (lit_eval_splitAssign_notX y z l hnx).mp hl
    have hsub : substYVar (m := m) y (Fin.castAdd m l.var) =
        (if l.sign then fregeTop else FregeFormula.falsum) := by
      dsimp only [substYVar]
      simp only [Fin.val_castAdd, hnx, hB, ↓reduceDIte, hy]
    have hTarget : fregeTop = substYFormula y (liftFormula m (litToFrege l)) := by
      cases hs : l.sign <;>
        simp only [litToFrege, hs, ↓reduceIte, Bool.false_eq_true, liftFormula, FregeFormula.neg,
          substYFormula, substFormula] <;>
        rw [hsub, hs] <;> rfl
    exact step_ofBRes (hTarget ▸ bTop b0)
  · have hz : z ⟨l.var.val - (nA + nB), by omega⟩ = l.sign := by
      simpa [hB] using (lit_eval_splitAssign_notX y z l hnx).mp hl
    let j : Fin nZ := ⟨l.var.val - (nA + nB), by omega⟩
    have hZ : l.var.val < nA + nB + nZ := l.var.isLt
    have hsub : substYVar (m := m) y (Fin.castAdd m l.var) =
        FregeFormula.var ⟨nA + nB + j.val, by omega⟩ := by
      dsimp only [substYVar]
      simp only [Fin.val_castAdd, hnx, hB, hZ, ↓reduceDIte]
      congr 1; apply Fin.ext; dsimp [j]; omega
    have hTarget : twinZPinFormula (m := m) z j =
        substYFormula y (liftFormula m (litToFrege l)) := by
      cases hs : l.sign
      · simp only [litToFrege, hs, ↓reduceIte, Bool.false_eq_true, liftFormula, FregeFormula.neg,
          substYFormula, substFormula]
        rw [hsub]
        have hzj : z j = false := hz.trans hs
        simp [twinZPinFormula, hzj, FregeFormula.neg]
      · simp only [litToFrege, hs, ↓reduceIte, liftFormula, substYFormula, substFormula]
        rw [hsub]
        have hzj : z j = true := hz.trans hs
        simp [twinZPinFormula, hzj]
    exact step_widen (step_ofDerives (hTarget ▸ hbPins j)) (by omega)

private theorem substClauseSat_step {nA nB nZ m : Nat}
    {split : SplitCNF nA nB nZ} {z : FiniteSearch.Assignment nZ}
    {extDefs : List (FregeFormula (nA + nB + 2 * nZ + m))}
    (y : FiniteSearch.Assignment nB) :
    ∀ (c : Clause (nA + nB + nZ)),
      isBClause nA nB nZ c = true →
      c.eval (splitAssign (fun _ => false) y z) = true →
      ∀ (b0 : EFBuilder ((splitTwinCNF split z).map clauseToFrege) extDefs),
      (∀ j : Fin nZ, EFDerives b0 (twinZPinFormula z j)) →
      EFStepBound b0 (40 * c.length) (substYFormula y (liftFormula m (clauseToFrege c)))
  | [], _, hc, _, _ => False.elim (by simp [Clause.eval] at hc)
  | l :: ls, hB, hc, b0, hbPins => by
      simp only [isBClause, List.all_cons, Bool.and_eq_true] at hB
      have hnx : ¬(l.var.val < nA) := by
        have h1 := hB.1
        dsimp only [isVarX, Bool.not_eq_true'] at h1
        intro hlt; rw [decide_eq_true hlt] at h1; cases h1
      change EFStepBound b0 (40 * (l :: ls).length)
        (FregeFormula.imp (substYFormula y (liftFormula m (litToFrege l))).neg
          (substYFormula y (liftFormula m (clauseToFrege ls))))
      by_cases hl : l.eval (splitAssign (fun _ => false) y z) = true
      · obtain ⟨b1, hE1, hL1, ⟨i1, hi1⟩⟩ := substLitSat_step y b0 hbPins l hnx hl
        let L := substYFormula y (liftFormula m (litToFrege l))
        let r2 := bDNI b1 L
        let r3 := bMP r2.b (r2.mono _ _ hi1) r2.has
        let r4 := bNotToImp r3.b r3.has (substYFormula y (liftFormula m (clauseToFrege ls)))
        let rAll := r2.chain (r3.chain r4)
        have hLen : rAll.b.lines.length ≤ b0.lines.length + 40 * (l :: ls).length := by
          have := rAll.len_le
          have hcl : (l :: ls).length = ls.length + 1 := rfl
          omega
        exact ⟨rAll.b, hE1.trans (bRes_extends rAll), hLen, ⟨rAll.idx, rAll.has⟩⟩
      · have hls : Clause.eval ls (splitAssign (fun _ => false) y z) = true := by
          simp only [Clause.eval_cons, Bool.or_eq_true] at hc
          exact hc.elim (fun h1 => absurd h1 hl) id
        obtain ⟨b1, hE1, hL1, ⟨i1, hi1⟩⟩ := substClauseSat_step y ls hB.2 hls b0 hbPins
        let r2 := bWeakenImp b1 hi1 (substYFormula y (liftFormula m (litToFrege l))).neg
        have hLen : r2.b.lines.length ≤ b0.lines.length + 40 * (l :: ls).length := by
          have := r2.len_le
          have hcl : (l :: ls).length = ls.length + 1 := rfl
          omega
        exact ⟨r2.b, hE1.trans (bRes_extends r2), hLen, ⟨r2.idx, r2.has⟩⟩

private theorem deriveBClauses {nA nB nZ m : Nat}
    (split : SplitCNF nA nB nZ) (y : FiniteSearch.Assignment nB) (z : FiniteSearch.Assignment nZ)
    (extDefs : List (FregeFormula (nA + nB + 2 * nZ + m))) :
    ∀ (cs : List (Clause (nA + nB + nZ))),
      (∀ c ∈ cs, isBClause nA nB nZ c = true ∧ c.eval (splitAssign (fun _ => false) y z) = true) →
      ∀ (b0 : EFBuilder ((splitTwinCNF split z).map clauseToFrege) extDefs),
      (∀ j : Fin nZ, EFDerives b0 (twinZPinFormula z j)) →
      ∃ b1 : EFBuilder ((splitTwinCNF split z).map clauseToFrege) extDefs,
        EFExtends b0 b1 ∧ b1.lines.length ≤ b0.lines.length + 40 * (cs.map List.length).sum ∧
        ∀ c ∈ cs, EFDerives b1 (substYFormula y (liftFormula m (clauseToFrege c)))
  | [], _, b0, _ =>
      ⟨b0, EFExtends.refl b0, by simp, fun _ hc => False.elim (by cases hc)⟩
  | c :: cs, hcs, b0, hbPins => by
      have hc0 := hcs c List.mem_cons_self
      obtain ⟨b1, hE1, hL1, hD1⟩ := substClauseSat_step y c hc0.1 hc0.2 b0 hbPins
      obtain ⟨b2, hE2, hL2, hD2⟩ := deriveBClauses split y z extDefs cs
        (fun d hd => hcs d (List.mem_cons_of_mem _ hd)) b1 (fun j => EFDerives.mono hE1 (hbPins j))
      refine ⟨b2, hE1.trans hE2, ?_, fun d hd => ?_⟩
      · simp only [List.map_cons, List.sum_cons, Nat.mul_add]; omega
      · rcases List.mem_cons.mp hd with rfl | hd
        · exact EFDerives.mono hE2 hD1
        · exact hD2 d hd

private theorem replayTransformedSteps {n₁ m₁ n₂ m₂ : Nat}
    {hyps₁ : List (FregeFormula n₁)} {hyps₂ : List (FregeFormula n₂)}
    {extDefs₁ : List (FregeFormula (n₁ + m₁))} {extDefs₂ : List (FregeFormula (n₂ + m₂))}
    (tr : FregeFormula (n₁ + m₁) → FregeFormula (n₂ + m₂))
    (htrImp : ∀ φ ψ, tr (.imp φ ψ) = .imp (tr φ) (tr ψ))
    (htrFalsum : tr .falsum = .falsum)
    (shift : Nat) (hShift : shift + m₁ ≤ m₂) (hExtLen₂ : extDefs₂.length = m₂)
    (hShiftExt : ∀ (i : Nat) (_hi : i < m₁),
      tr (.var ⟨n₁ + i, by omega⟩) = .var ⟨n₂ + (shift + i), by omega⟩)
    (hShiftDef : ∀ (i : Nat) (_hi : i < m₁) (_hiL : i < extDefs₁.length),
      tr (extDefs₁.getD i .falsum) = extDefs₂.getD (shift + i) .falsum)
    (bInit : EFBuilder hyps₂ extDefs₂)
    (hHyp : ∀ (b : EFBuilder hyps₂ extDefs₂) (φ : FregeFormula n₁),
      EFExtends bInit b → φ ∈ hyps₁ → EFStepBound b 1 (tr (liftFormula m₁ φ))) :
    ∀ (ss : List (EFStep n₁ m₁)) (prev : List (FregeFormula (n₁ + m₁))),
      efStepsValid hyps₁ extDefs₁ prev ss = true →
      ∀ (b : EFBuilder hyps₂ extDefs₂), EFExtends bInit b →
      (∀ k, k < prev.length → EFDerives b (tr (prev.getD k .falsum))) →
      ∃ b1 : EFBuilder hyps₂ extDefs₂,
        EFExtends b b1 ∧ b1.lines.length ≤ b.lines.length + ss.length ∧
        ∀ k, k < (efRun extDefs₁ prev ss).length →
          EFDerives b1 (tr ((efRun extDefs₁ prev ss).getD k .falsum))
  | [], prev, _, b, _, hinv => ⟨b, EFExtends.refl b, Nat.le_refl _, hinv⟩
  | s :: ss, prev, hval, b, hbInit, hinv => by
      simp only [efStepsValid, Bool.and_eq_true] at hval
      obtain ⟨hsVal, hssVal⟩ := hval
      have hStep : EFStepBound b 1 (tr (s.formula extDefs₁ prev)) := by
        cases s with
        | hyp φ => exact hHyp b φ hbInit (of_decide_eq_true hsVal)
        | extFwd i =>
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsVal
            let r := bExtFwd b (shift + i) (by omega) (by rw [hExtLen₂]; omega)
            have hEq : (FregeFormula.var ⟨n₂ + (shift + i), by omega⟩).imp
                  (extDefs₂.getD (shift + i) .falsum) =
                tr (EFStep.formula extDefs₁ prev (.extFwd i)) := by
              simp only [EFStep.formula, hsVal.1, ↓reduceDIte, htrImp]
              rw [hShiftExt i hsVal.1, hShiftDef i hsVal.1 hsVal.2]
            exact step_ofBRes (hEq ▸ r)
        | extBwd i =>
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsVal
            let r := bExtBwd b (shift + i) (by omega) (by rw [hExtLen₂]; omega)
            have hEq : (extDefs₂.getD (shift + i) .falsum).imp
                  (FregeFormula.var ⟨n₂ + (shift + i), by omega⟩) =
                tr (EFStep.formula extDefs₁ prev (.extBwd i)) := by
              simp only [EFStep.formula, hsVal.1, ↓reduceDIte, htrImp]
              rw [hShiftExt i hsVal.1, hShiftDef i hsVal.1 hsVal.2]
            exact step_ofBRes (hEq ▸ r)
        | axK φ ψ =>
            have hEq : (tr φ).imp ((tr ψ).imp (tr φ)) = tr (EFStep.formula extDefs₁ prev (.axK φ ψ)) := by
              simp only [EFStep.formula, htrImp]
            exact step_ofBRes (hEq ▸ bAxK b (tr φ) (tr ψ))
        | axS φ ψ χ =>
            have hEq : ((tr φ).imp ((tr ψ).imp (tr χ))).imp
                  (((tr φ).imp (tr ψ)).imp ((tr φ).imp (tr χ))) =
                tr (EFStep.formula extDefs₁ prev (.axS φ ψ χ)) := by
              simp only [EFStep.formula, htrImp]
            exact step_ofBRes (hEq ▸ bAxS b (tr φ) (tr ψ) (tr χ))
        | axDN φ =>
            have hEq : (tr φ).neg.neg.imp (tr φ) =
                tr (EFStep.formula extDefs₁ prev (.axDN φ)) := by
              simp only [EFStep.formula, FregeFormula.neg, htrImp, htrFalsum]
            exact step_ofBRes (hEq ▸ bAxDN b (tr φ))
        | mp i j =>
            simp only [EFStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hsVal
            obtain ⟨⟨hi, hj⟩, hmatch⟩ := hsVal
            cases heq : prev.getD j .falsum with
            | var _ => rw [heq] at hmatch; cases hmatch
            | falsum => rw [heq] at hmatch; cases hmatch
            | imp φ ψ =>
                rw [heq] at hmatch
                have hφeq : prev.getD i .falsum = φ := of_decide_eq_true hmatch
                have hpi : EFDerives b (tr φ) := hφeq ▸ hinv i hi
                have hpj : EFDerives b (.imp (tr φ) (tr ψ)) := by
                  have := hinv j hj; rw [heq, htrImp] at this; exact this
                have hEq : tr ψ = tr (EFStep.formula extDefs₁ prev (.mp i j)) := by
                  dsimp only [EFStep.formula]; rw [heq]
                exact hEq ▸ step_mp hpi hpj
      obtain ⟨bMid, hE1, hL1, hD1⟩ := hStep
      have hinv1 : ∀ k, k < (prev ++ [s.formula extDefs₁ prev]).length →
          EFDerives bMid (tr ((prev ++ [s.formula extDefs₁ prev]).getD k .falsum)) := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          exact EFDerives.mono hE1 (by simpa [List.getD_eq_getElem?_getD] using hinv k hlt)
        · have hkeq : k = prev.length := by omega
          subst hkeq
          rw [List.getD_eq_getElem?_getD]
          simp only [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
            List.getElem?_cons_zero, Option.getD_some]
          exact hD1
      obtain ⟨bEnd, hE2, hL2, hInvEnd⟩ := replayTransformedSteps tr htrImp htrFalsum shift hShift hExtLen₂
        hShiftExt hShiftDef bInit hHyp ss (prev ++ [s.formula extDefs₁ prev]) hssVal
        bMid (hbInit.trans hE1) hinv1
      exact ⟨bEnd, hE1.trans hE2, by simp only [List.length_cons]; omega, hInvEnd⟩

/-- **Twin-Variable `Y`-Restriction for Extended Frege (`efProof_restrict`):**
given any `EFProof split.toCNF` together with `(y, z)` satisfying `split.evalB y z = true`,
constructs an `EFProof (splitTwinCNF split z)` with bounded overhead in `nZ` and
the total literal count of `split.clausesB`. -/
theorem efProof_restrict {nA nB nZ : Nat} (split : SplitCNF nA nB nZ)
    (π : EFProof split.toCNF) (z : FiniteSearch.Assignment nZ)
    (y : FiniteSearch.Assignment nB) (hy : split.evalB y z = true) :
    ∃ π' : EFProof (splitTwinCNF split z),
      π'.size ≤ π.extCount + (35 * nZ + 40 * (split.clausesB.map List.length).sum + π.steps.length + 8) := by
  let hyps := (splitTwinCNF split z).map clauseToFrege
  let extDefs' := π.extDefs.map (substYFormula y)
  let b0 := EFBuilder.empty hyps extDefs'
  obtain ⟨bPins, _, hL1, hPins⟩ := deriveTwinZPins split z extDefs' b0 nZ (Nat.le_refl nZ)
  have hBValid : ∀ c ∈ split.clausesB,
      isBClause nA nB nZ c = true ∧ c.eval (splitAssign (fun _ => false) y z) = true :=
    fun c hc => ⟨split.onlyYZ c hc, (CNF.eval_eq_true_iff split.clausesB _).mp hy c hc⟩
  obtain ⟨bCl, _, hL2, hCl⟩ := deriveBClauses split y z extDefs' split.clausesB hBValid bPins
    (fun j => hPins j j.isLt)
  have hExtLen : extDefs'.length = π.extCount := by simp [extDefs', π.extLen]
  have hHyp : ∀ (b : EFBuilder hyps extDefs') (φ : FregeFormula (nA + nB + nZ)),
      EFExtends bCl b → φ ∈ split.toCNF.map clauseToFrege →
      EFStepBound b 1 (substYFormula y (liftFormula π.extCount φ)) := by
    intro b φ hbExt hφ
    obtain ⟨c, hcMem, hcEq⟩ := List.mem_map.mp hφ
    rw [← hcEq]
    rcases List.mem_append.mp hcMem with hcA | hcB
    · have hcTwin : liftClause (by omega : nA + nB + nZ ≤ nA + nB + 2 * nZ) c ∈ splitTwinCNF split z :=
        List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨c, hcA, rfl⟩))
      have hHypTwin : clauseToFrege (liftClause (by omega : nA + nB + nZ ≤ nA + nB + 2 * nZ) c) ∈ hyps :=
        List.mem_map.mpr ⟨_, hcTwin, rfl⟩
      have hEq : liftFormula π.extCount (clauseToFrege (liftClause (by omega) c)) =
          substYFormula y (liftFormula π.extCount (clauseToFrege c)) :=
        (substYFormula_lift_isAClause y c (split.onlyXZ c hcA)).symm
      exact step_ofBRes (hEq ▸ bHyp b _ hHypTwin)
    · exact step_widen (step_ofDerives (EFDerives.mono hbExt (hCl c hcB))) (Nat.zero_le 1)
  have hShiftExt : ∀ (i : Nat) (hi : i < π.extCount),
      substYFormula y (.var ⟨(nA + nB + nZ) + i, by omega⟩ : FregeFormula (nA + nB + nZ + π.extCount)) =
        .var ⟨(nA + nB + 2 * nZ) + (0 + i), by omega⟩ := fun i hi => by
    simpa only [substYFormula, substFormula, Nat.zero_add] using substYVar_ext (m := π.extCount) y i hi
  have hShiftDef : ∀ (i : Nat) (_hi : i < π.extCount) (hiL : i < π.extDefs.length),
      substYFormula y (π.extDefs.getD i .falsum) = extDefs'.getD (0 + i) .falsum := by
    intro i _ hiL
    simp only [extDefs', Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hiL, Option.map_some, Option.getD_some]
  obtain ⟨bEnd, _, hL3, hInvEnd⟩ := replayTransformedSteps (m₁ := π.extCount) (substYFormula y)
    (substYFormula_imp y) (substYFormula_falsum y) 0 (by omega) hExtLen hShiftExt hShiftDef
    bCl hHyp π.steps [] π.valid bCl (EFExtends.refl bCl)
    (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
  have hLastIdx : π.steps.length - 1 < (efRun π.extDefs [] π.steps).length := by
    rw [ExtendedFregeTFNPWitnessing.efRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt (List.length_pos_of_ne_nil π.nonempty) Nat.one_pos
  have hHasBot : EFDerives bEnd (liftFormula π.extCount .falsum) := by
    have hInv := hInvEnd (π.steps.length - 1) hLastIdx
    rw [π.last_eq] at hInv
    simpa only [liftFormula, substYFormula_falsum] using hInv
  obtain ⟨bFin, _, hL4, hne, hlast⟩ := derives_copyLast hHasBot
  have hExtVal : extDefsValid (nA + nB + 2 * nZ) π.extCount 0 extDefs' = true :=
    substYFormula_extDefsValid y 0 π.extDefs π.extValid
  let π' : EFProof (splitTwinCNF split z) := bFin.toDeriv hExtLen hExtVal hne hlast
  refine ⟨π', ?_⟩
  have hStepsLen : π'.steps.length = bFin.lines.length := bFin.lines_length.symm
  have hSz : π'.size = π.extCount + π'.steps.length := rfl
  have hp0 : b0.lines.length = 0 := rfl
  omega

/-! ### 4.2 Converting `EFTFNPProof botCircuitTFNP` to Pure `EFProof` (`eftfnpBot_to_efProof`) -/

private def liftRightFormula {n M K : Nat} (φ : FregeFormula (n + M)) :
    FregeFormula (n + (M + K)) :=
  substFormula (fun v => .var ⟨v.val, by omega⟩) φ

private def shiftExtFormula (n M K : Nat) (φ : FregeFormula ((n + M) + K)) :
    FregeFormula (n + (M + K)) :=
  substFormula (fun v => .var ⟨v.val, by omega⟩) φ

private theorem shiftExtFormula_usesVarsLt {n M K k : Nat} {φ : FregeFormula ((n + M) + K)}
    (hk : formulaUsesVarsLt k φ = true) :
    formulaUsesVarsLt k (shiftExtFormula n M K φ) = true := by
  induction φ with
  | var _ => exact hk
  | falsum => rfl
  | imp _ _ ih₁ ih₂ =>
      simp only [shiftExtFormula, substFormula, formulaUsesVarsLt, Bool.and_eq_true] at hk ⊢
      exact ⟨ih₁ hk.1, ih₂ hk.2⟩

private theorem liftRightFormula_usesVarsLt {n M K k : Nat} {φ : FregeFormula (n + M)}
    (hk : formulaUsesVarsLt k φ = true) :
    formulaUsesVarsLt k (liftRightFormula (K := K) φ) = true := by
  induction φ with
  | var _ => exact hk
  | falsum => rfl
  | imp _ _ ih₁ ih₂ =>
      simp only [liftRightFormula, substFormula, formulaUsesVarsLt, Bool.and_eq_true] at hk ⊢
      exact ⟨ih₁ hk.1, ih₂ hk.2⟩

private theorem shiftExtFormula_extDefsValid {n M K : Nat} :
    ∀ (t : Nat) (xs : List (FregeFormula ((n + M) + K))),
      extDefsValid (n + M) K t xs = true →
      extDefsValid n (M + K) (M + t) (xs.map (shiftExtFormula n M K)) = true
  | _, [], _ => rfl
  | t, φ :: rest, h => by
      simp only [extDefsValid, Bool.and_eq_true] at h
      have h1 : formulaUsesVarsLt (n + (M + t)) (shiftExtFormula n M K φ) = true :=
        (Nat.add_assoc n M t) ▸ shiftExtFormula_usesVarsLt h.1
      have h2 := shiftExtFormula_extDefsValid (t + 1) rest h.2
      rw [show M + (t + 1) = (M + t) + 1 by omega] at h2
      simp only [List.map_cons, extDefsValid, Bool.and_eq_true]
      exact ⟨h1, h2⟩

private theorem extDefsValid_append_right {n M K : Nat} :
    ∀ (idx : Nat) (l₁ : List (FregeFormula (n + (M + K))))
      (l₂ : List (FregeFormula ((n + M) + K))),
      l₁.length + idx = M →
      (∀ (j : Nat) (hj : j < l₁.length), formulaUsesVarsLt (n + (idx + j)) l₁[j] = true) →
      extDefsValid (n + M) K 0 l₂ = true →
      extDefsValid n (M + K) idx (l₁ ++ l₂.map (shiftExtFormula n M K)) = true
  | idx, [], l₂, hEq, _, h2 => by
      have hidx : idx = M := by simp at hEq; exact hEq
      rw [hidx, List.nil_append]
      simpa only [Nat.add_zero] using shiftExtFormula_extDefsValid 0 l₂ h2
  | idx, φ :: l₁, l₂, hEq, h1, h2 => by
      simp only [List.cons_append, extDefsValid, Bool.and_eq_true]
      refine ⟨by simpa using h1 0 (Nat.zero_lt_succ _), ?_⟩
      exact extDefsValid_append_right (idx + 1) l₁ l₂ (by simp at hEq; omega)
        (fun j hj => by
          have h1j := h1 (j + 1) (Nat.succ_lt_succ hj)
          simpa only [List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using h1j) h2

private theorem liftRightFormula_imp {n M K : Nat} (φ ψ : FregeFormula (n + M)) :
    liftRightFormula (K := K) (.imp φ ψ) =
      .imp (liftRightFormula (K := K) φ) (liftRightFormula (K := K) ψ) := rfl

private theorem shiftExtFormula_imp {n M K : Nat} (φ ψ : FregeFormula ((n + M) + K)) :
    shiftExtFormula n M K (.imp φ ψ) =
      .imp (shiftExtFormula n M K φ) (shiftExtFormula n M K ψ) := rfl

private theorem shiftExtFormula_lift {n M K : Nat} (φ : FregeFormula (n + M)) :
    shiftExtFormula n M K (liftFormula K φ) = liftRightFormula (K := K) φ := by
  induction φ with
  | var _ => rfl
  | falsum => rfl
  | imp _ _ ih₁ ih₂ => simp only [liftFormula, shiftExtFormula_imp, liftRightFormula_imp, ih₁, ih₂]

private theorem liftRightFormula_liftClause {n M K : Nat} (c : Clause n) :
    liftRightFormula (K := K) (ExtendedFregeTFNPWitnessing.liftClause 0 M c) =
      liftFormula (M + K) (clauseToFrege c) := by
  suffices h : ∀ φ : FregeFormula n,
      liftRightFormula (K := K) (substFormula (fun v : Fin n => FregeFormula.var ⟨v.val, by omega⟩) φ) =
        liftFormula (M + K) φ from h (clauseToFrege c)
  intro φ
  induction φ with
  | var _ => rfl
  | falsum => rfl
  | imp _ _ ih₁ ih₂ => simp only [substFormula, liftFormula, liftRightFormula_imp, ih₁, ih₂]

private theorem liftRightFormula_fregeDisj {n M K : Nat} (ds : List (FregeFormula (n + M))) :
    liftRightFormula (K := K) (fregeDisj ds) =
      fregeDisj (ds.map (liftRightFormula (K := K))) := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
      simp only [fregeDisj, List.map_cons]
      change FregeFormula.imp (liftRightFormula (K := K) d).neg
          (liftRightFormula (K := K) (fregeDisj ds)) = _
      rw [ih]; rfl

private theorem deriveGateEquivHyps {n M K : Nat}
    (hyps : List (FregeFormula n)) (gs : List (InterpGate n)) (hgs : gs.length = M)
    (extDefs : List (FregeFormula (n + (M + K)))) (hExtLen : extDefs.length = M + K)
    (hExtGate : ∀ (j : Nat) (hj : j < M),
      extDefs.getD j .falsum = liftRightFormula (K := K) (gateToFrege M (gs[j]'(hgs ▸ hj))))
    (b0 : EFBuilder hyps extDefs) :
    ∀ k ≤ M, ∃ b1 : EFBuilder hyps extDefs,
      EFExtends b0 b1 ∧ b1.lines.length ≤ b0.lines.length + 48 * k ∧
      ∀ (j : Nat) (_hj : j < k) (hjm : j < M),
        EFDerives b1 (liftRightFormula (K := K)
          (fregeIff (.var ⟨n + j, by omega⟩) (gateToFrege M (gs[j]'(hgs ▸ hjm)))))
  | 0, _ => ⟨b0, EFExtends.refl b0, by simp, fun _ hj => False.elim (Nat.not_lt_zero _ hj)⟩
  | k + 1, hk => by
      obtain ⟨bPrev, hE1, hL1, hH1⟩ := deriveGateEquivHyps hyps gs hgs extDefs hExtLen hExtGate b0 k (by omega)
      let r1 := bExtFwd bPrev k (by omega) (by rw [hExtLen]; omega)
      let r2 := bExtBwd r1.b k (by omega) (by rw [hExtLen]; omega)
      let r3 := bAndIntro r2.b (r2.mono _ _ r1.has) r2.has
      let rAll := r1.chain (r2.chain r3)
      have hTarget : fregeAnd
          ((FregeFormula.var ⟨n + k, by omega⟩).imp (extDefs.getD k .falsum))
          ((extDefs.getD k .falsum).imp (.var ⟨n + k, by omega⟩)) =
          liftRightFormula (K := K) (fregeIff (.var ⟨n + k, by omega⟩) (gateToFrege M (gs[k]'(hgs ▸ hk)))) := by
        rw [hExtGate k hk]; rfl
      refine ⟨rAll.b, hE1.trans (bRes_extends rAll), ?_, fun j hj hjm => ?_⟩
      · have := rAll.len_le; omega
      · by_cases hjk : j < k
        · exact EFDerives.mono (bRes_extends rAll) (hH1 j hjk hjm)
        · have hjeq : j = k := by omega
          subst hjeq
          exact ⟨rAll.idx, hTarget ▸ rAll.has⟩

private theorem notAndNeg_step {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))} (b : EFBuilder hyps extDefs)
    {C : FregeFormula (n + m)} (W : FregeFormula (n + m)) (hC : EFDerives b C) :
    EFStepBound b 42 (fregeAnd W C.neg).neg := by
  obtain ⟨i, hi⟩ := hC
  let r1 := bDNI b C
  let r2 := bMP r1.b (r1.mono _ _ hi) r1.has
  let r3 := bWeakenImp r2.b r2.has W
  let r4 := bDNI r3.b (FregeFormula.imp W C.neg.neg)
  let r5 := bMP r4.b (r4.mono _ _ r3.has) r4.has
  exact step_ofBRes ((r1.chain (r2.chain (r3.chain (r4.chain r5)))).widen (by decide))

private theorem elimDisjList_step {n m : Nat} {hyps : List (FregeFormula n)}
    {extDefs : List (FregeFormula (n + m))}
    (cnf : CNF n) (wWire : Fin cnf.length → FregeFormula (n + m))
    (hmem : ∀ c ∈ cnf, clauseToFrege c ∈ hyps) :
    ∀ (is : List (Fin cnf.length)) (b0 : EFBuilder hyps extDefs),
      EFDerives b0 (fregeDisj (is.map (fun i =>
        fregeAnd (wWire i) (liftFormula m (clauseToFrege cnf[i.val])).neg))) →
      EFStepBound b0 (44 * is.length) (liftFormula m .falsum)
  | [], b0, hDisj => step_ofDerives hDisj
  | i :: rest, b0, hDisj => by
      let rC := bHyp b0 (clauseToFrege cnf[i.val]) (hmem _ (List.getElem_mem i.isLt))
      obtain ⟨b1, hE1, hL1, ⟨iNeg, hiNeg⟩⟩ := notAndNeg_step rC.b (wWire i) ⟨rC.idx, rC.has⟩
      obtain ⟨iDisj, hiDisj⟩ := hDisj
      let rStep := bMP b1 hiNeg (hE1.2 _ _ (rC.mono _ _ hiDisj))
      obtain ⟨b2, hE2, hL2, hBot⟩ :=
        elimDisjList_step cnf wWire hmem rest rStep.b ⟨rStep.idx, rStep.has⟩
      refine ⟨b2, (bRes_extends rC).trans (hE1.trans ((bRes_extends rStep).trans hE2)), ?_, hBot⟩
      have hcL := rC.len_le
      have hsL := rStep.len_le
      have hlen : (i :: rest).length = rest.length + 1 := rfl
      omega

/-- **Pure `EF` Conversion of `botCircuitTFNP` (`eftfnpBot_to_efProof`):**
converts every `EFTFNPProof botCircuitTFNP cnf` into a genuine `EFProof cnf` with strictly
linear size overhead in `π.size + cnf.length + 1`. -/
theorem eftfnpBot_to_efProof {n : Nat} {cnf : CNF n} (π : EFTFNPProof botCircuitTFNP cnf) :
    ∃ π' : EFProof cnf, π'.size ≤ 50 * (π.size + cnf.length + 1) := by
  let C : MultiCircuit n (1 + cnf.length) := efTFNPCombined botCircuitTFNP π.instSize π.fwd π.bwd
  have hCwf : C.WellFormed :=
    efTFNPCombined_wf (R := botCircuitTFNP) (instSize := π.instSize) π.fwd_wf π.bwd_wf
  let M := C.gates.length
  let K := π.soundDeriv.extCount
  let origExtDefs : List (FregeFormula ((n + M) + K)) := π.soundDeriv.extDefs
  let origSteps : List (EFStep (n + M) K) := π.soundDeriv.steps
  have hOrigExtLen : origExtDefs.length = K := π.soundDeriv.extLen
  have hOrigExtVal : extDefsValid (n + M) K 0 origExtDefs = true := π.soundDeriv.extValid
  let hyps := cnf.map clauseToFrege
  let extDefs : List (FregeFormula (n + (M + K))) :=
    (C.gates.map (fun g => liftRightFormula (K := K) (gateToFrege M g))) ++
    (origExtDefs.map (shiftExtFormula n M K))
  have hExtLen : extDefs.length = M + K := by
    simp only [extDefs, List.length_append, List.length_map]
    omega
  have hExtVal : extDefsValid n (M + K) 0 extDefs = true := by
    refine extDefsValid_append_right 0
      (C.gates.map (fun g => liftRightFormula (K := K) (gateToFrege M g)))
      origExtDefs (by simp [M]) ?_ hOrigExtVal
    intro j hj
    have hjM : j < C.gates.length := by simpa using hj
    have hgate : C.gates[j].valid j = true := hCwf.2 j hjM
    have hW : ∀ w : InterpWire n, w.valid j = true →
        formulaUsesVarsLt (n + j) (wireToFrege M w) = true := fun w hw => by
      rcases w with b | ⟨v, sg⟩ | gi
      · cases b <;> rfl
      · have hvl := v.isLt; cases sg <;> simp [wireToFrege, FregeFormula.neg, formulaUsesVarsLt] <;> omega
      · have hgi : gi < j := of_decide_eq_true hw
        have hgm : gi < M := Nat.lt_trans hgi hjM
        simp [wireToFrege, hgm, formulaUsesVarsLt, hgi]
    have hu : formulaUsesVarsLt (n + j) (gateToFrege M C.gates[j]) = true := by
      cases hg : C.gates[j] with
      | not w =>
          rw [hg] at hgate
          simp [gateToFrege, formulaUsesVarsLt, FregeFormula.neg, hW w hgate]
      | and l r =>
          rw [hg] at hgate
          simp only [InterpGate.valid, Bool.and_eq_true] at hgate
          simp [gateToFrege, fregeAnd, FregeFormula.neg, formulaUsesVarsLt, hW l hgate.1, hW r hgate.2]
      | or l r =>
          rw [hg] at hgate
          simp only [InterpGate.valid, Bool.and_eq_true] at hgate
          simp [gateToFrege, fregeOr, FregeFormula.neg, formulaUsesVarsLt, hW l hgate.1, hW r hgate.2]
    simpa [List.getElem_map] using liftRightFormula_usesVarsLt (K := K) hu
  let b0 := EFBuilder.empty hyps extDefs
  have hExtGate : ∀ (j : Nat) (hj : j < M),
      extDefs.getD j .falsum = liftRightFormula (K := K) (gateToFrege M (C.gates[j]'hj)) := by
    intro j hj
    have hjL : j < (C.gates.map (fun g => liftRightFormula (K := K) (gateToFrege M g))).length := by
      simpa [M] using hj
    dsimp only [extDefs]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hjL, List.getElem?_eq_getElem hjL,
      Option.getD_some, List.getElem_map]
  obtain ⟨bG, _, hL1, hGates⟩ := deriveGateEquivHyps hyps C.gates rfl extDefs hExtLen hExtGate b0 M (Nat.le_refl M)
  let rTop := bTop bG
  have hbInitExt : EFExtends bG rTop.b := bRes_extends rTop
  have hShiftExt : ∀ (i : Nat) (_hi : i < K),
      shiftExtFormula n M K (.var ⟨(n + M) + i, by omega⟩) =
        .var ⟨n + (M + i), by omega⟩ := fun i _ => by
    dsimp only [shiftExtFormula, substFormula]
    congr 1; apply Fin.ext; dsimp; omega
  have hShiftDef : ∀ (i : Nat) (_hi : i < K) (hiL : i < origExtDefs.length),
      shiftExtFormula n M K (origExtDefs.getD i .falsum) = extDefs.getD (M + i) .falsum := by
    intro i _ hiL
    let l1 := C.gates.map (fun g => liftRightFormula (K := K) (gateToFrege M g))
    let l2 := origExtDefs.map (shiftExtFormula n M K)
    have hL : l1.length = M := by simp [l1, M]
    change shiftExtFormula n M K (origExtDefs.getD i .falsum) = (l1 ++ l2).getD (M + i) .falsum
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega), hL, Nat.add_sub_cancel_left]
    simp only [l2, List.getElem?_map, List.getElem?_eq_getElem hiL, Option.map_some, Option.getD_some]
  have hHyp : ∀ (b : EFBuilder hyps extDefs) (φ : FregeFormula (n + M)),
      EFExtends rTop.b b → φ ∈ (gateEquivHyps C.gates ++ [fregeTop]) →
      EFStepBound b 1 (shiftExtFormula n M K (liftFormula K φ)) := by
    intro b φ hbExt hφ
    rw [shiftExtFormula_lift]
    rcases List.mem_append.mp hφ with hG | hT
    · obtain ⟨j, _, hjEq⟩ := List.mem_map.mp hG
      rw [← hjEq]
      exact step_widen (step_ofDerives (EFDerives.mono (hbInitExt.trans hbExt)
        (hGates j.val j.isLt j.isLt))) (Nat.zero_le 1)
    · rw [List.mem_singleton.mp hT]
      exact step_widen (step_ofDerives ⟨rTop.idx, hbExt.2 _ _ rTop.has⟩) (Nat.zero_le 1)
  have hSoundVal : efStepsValid (gateEquivHyps C.gates ++ [fregeTop]) origExtDefs [] origSteps = true := by
    exact π.soundDeriv.valid
  obtain ⟨bMid, _, hL3, hInvEnd⟩ := replayTransformedSteps (shiftExtFormula n M K)
    (shiftExtFormula_imp (n := n) (M := M) (K := K)) rfl M (Nat.le_refl _) hExtLen
    hShiftExt hShiftDef rTop.b hHyp origSteps [] hSoundVal rTop.b (EFExtends.refl rTop.b)
    (fun _ hk => False.elim (Nat.not_lt_zero _ hk))
  have hOrigNonempty : origSteps ≠ [] := π.soundDeriv.nonempty
  have hLastIdxS : origSteps.length - 1 < (efRun origExtDefs [] origSteps).length := by
    rw [ExtendedFregeTFNPWitnessing.efRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt (List.length_pos_of_ne_nil hOrigNonempty) Nat.one_pos
  have hDisj : EFDerives bMid
      (fregeDisj ((List.finRange cnf.length).map (fun i : Fin cnf.length =>
        fregeAnd (liftRightFormula (K := K) (wireToFrege M (C.outputs.getD (1 + i.val) (.const false))))
          (liftFormula (M + K) (clauseToFrege cnf[i.val])).neg))) := by
    have hInv := hInvEnd (origSteps.length - 1) hLastIdxS
    let goalF : FregeFormula (n + M) := efTFNPGoalDisj (R := botCircuitTFNP) cnf π.fwd π.bwd
    have hLast : (efRun origExtDefs [] origSteps).getD (origSteps.length - 1) .falsum =
        liftFormula K goalF :=
      π.soundDeriv.last_eq
    rw [hLast, shiftExtFormula_lift (φ := goalF)] at hInv
    change EFDerives bMid (liftRightFormula (K := K) (fregeDisj ((List.finRange cnf.length).map
      (fun i : Fin cnf.length =>
        fregeAnd (wireToFrege M (C.outputs.getD (1 + i.val) (.const false)))
          (ExtendedFregeTFNPWitnessing.liftClause 0 M cnf[i.val]).neg)))) at hInv
    rw [liftRightFormula_fregeDisj] at hInv
    have hLAnd : ∀ a b : FregeFormula (n + M),
        liftRightFormula (K := K) (fregeAnd a b) =
          fregeAnd (liftRightFormula (K := K) a) (liftRightFormula (K := K) b) := fun _ _ => rfl
    have hLNeg : ∀ a : FregeFormula (n + M),
        liftRightFormula (K := K) a.neg = (liftRightFormula (K := K) a).neg := fun _ => rfl
    simpa only [List.map_map, Function.comp_def, hLAnd, hLNeg, liftRightFormula_liftClause] using hInv
  obtain ⟨bBot, _, hL4, hBot⟩ := elimDisjList_step cnf
    (fun i => liftRightFormula (K := K) (wireToFrege M (C.outputs.getD (1 + i.val) (.const false))))
    (fun c hc => List.mem_map.mpr ⟨c, hc, rfl⟩)
    (List.finRange cnf.length) bMid hDisj
  obtain ⟨bFin, _, hL5, hne, hlast⟩ := derives_copyLast hBot
  let π' : EFProof cnf := bFin.toDeriv hExtLen hExtVal hne hlast
  refine ⟨π', ?_⟩
  have hFwdSz : π.fwd.size = π.fwd.gates.length + π.instSize := by simp [MultiCircuit.size]
  have hBwdSz : π.bwd.size = π.bwd.gates.length + cnf.length := by simp [MultiCircuit.size]
  have hM_le : M ≤ π.fwd.size + π.bwd.size := by
    have h1 : M =
        (interpToMulti (composeSplitCircuit π.fwd (botCircuitTFNP.verifier π.instSize))).gates.length +
        π.bwd.gates.length := by
      dsimp only [M, C, efTFNPCombined, pairMultiCircuit]
      exact (List.length_append (as := _) (bs := _)).trans (congrArg _ (List.length_map _))
    have h2 :
        (interpToMulti (composeSplitCircuit π.fwd (botCircuitTFNP.verifier π.instSize))).gates.length =
        π.fwd.gates.length + π.instSize := by
      dsimp only [interpToMulti, composeSplitCircuit, substMultiCircuit, castAddMulti, botCircuitTFNP]
      simp
    omega
  have hSz : π'.size = (M + K) + bFin.lines.length := by
    dsimp only [π', EFProof.size, EFDeriv.size, EFBuilder.toDeriv]
    rw [bFin.lines_length]
  have hp0 : b0.lines.length = 0 := rfl
  have hL4' : bBot.lines.length ≤ bMid.lines.length + 44 * cnf.length := by
    simpa [List.length_finRange] using hL4
  have hrTop : rTop.b.lines.length ≤ bG.lines.length + 5 := rTop.len_le
  have hPiSz : π.size = π.fwd.size + π.bwd.size + (K + origSteps.length) + 1 := rfl
  omega

/-! ### 4.3 Non-Automatability of Extended Frege via `EFTFNPCanonicalPair` -/


/-! ## Section 2: Krajíček–Pudlák / `TIER 1F` Canonical-Pair Reduction & EF Barriers -/

private theorem termsToClauses_clause_len_le {N : Nat} (ts : List (TseitinTerm N))
    (c : Clause N) (hc : c ∈ termsToClauses ts) : c.length ≤ ts.length := by
  dsimp only [termsToClauses] at hc
  split_ifs at hc
  · cases hc
  · obtain rfl := List.mem_singleton.mp hc
    exact List.length_filterMap_le _ _

private theorem gateTseitinClauses_clause_len_le {m N : Nat}
    (wireTerm : InterpWire m → Bool → TseitinTerm N) (outVar : Fin N) (g : InterpGate m)
    (c : Clause N) (hc : c ∈ gateTseitinClauses wireTerm outVar g) : c.length ≤ 3 := by
  cases g with
  | not w =>
      dsimp only [gateTseitinClauses] at hc
      rcases List.mem_append.mp hc with h1 | h2
      · exact le_trans (termsToClauses_clause_len_le _ _ h1) (by simp)
      · exact le_trans (termsToClauses_clause_len_le _ _ h2) (by simp)
  | and l r =>
      dsimp only [gateTseitinClauses] at hc
      rcases List.mem_append.mp hc with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact le_trans (termsToClauses_clause_len_le _ _ h1) (by simp)
        · exact le_trans (termsToClauses_clause_len_le _ _ h2) (by simp)
      · exact le_trans (termsToClauses_clause_len_le _ _ h3) (by simp)
  | or l r =>
      dsimp only [gateTseitinClauses] at hc
      rcases List.mem_append.mp hc with h12 | h3
      · rcases List.mem_append.mp h12 with h1 | h2
        · exact le_trans (termsToClauses_clause_len_le _ _ h1) (by simp)
        · exact le_trans (termsToClauses_clause_len_le _ _ h2) (by simp)
      · exact le_trans (termsToClauses_clause_len_le _ _ h3) (by simp)

private theorem tseitinGatesAux_clause_len_le {m N : Nat}
    (wireTerm : InterpWire m → Bool → TseitinTerm N) (outVar : Nat → Option (Fin N))
    (idx : Nat) (gs : List (InterpGate m)) :
    ∀ c ∈ tseitinGatesAux wireTerm outVar idx gs, c.length ≤ 3 := by
  induction gs generalizing idx with
  | nil => intro c hc; cases hc
  | cons g gs ih =>
      intro c hc
      dsimp only [tseitinGatesAux] at hc
      cases h : outVar idx with
      | none => rw [h] at hc; cases hc
      | some v =>
          rw [h] at hc
          rcases List.mem_append.mp hc with h1 | h2
          · exact gateTseitinClauses_clause_len_le wireTerm v g c h1
          · exact ih (idx + 1) c h2

private theorem sum_clause_len_le_of_all_le {N k : Nat} (cs : CNF N)
    (h : ∀ c ∈ cs, c.length ≤ k) : (cs.map List.length).sum ≤ k * cs.length := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
      have hc := h c List.mem_cons_self
      have hcs := ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add]
      omega

private theorem splitTwinCNF_bounds_of_circuitPair {nA nB nZ : Nat}
    (C_A : InterpCircuit (nA + nZ)) (C_B : InterpCircuit (nB + nZ))
    (z : FiniteSearch.Assignment nZ) :
    let split := circuitPairToSplitCNF C_A C_B
    let twin := splitTwinCNF split z
    ((split.clausesB.map List.length).sum ≤ 3 * (3 * C_A.gates.length + 3 * C_B.gates.length + 2)) ∧
    twin.length ≤ 3 * C_A.gates.length + 3 * C_B.gates.length + 2 + 3 * nZ ∧
    (twin.map List.length).sum ≤ 3 * (3 * C_A.gates.length + 3 * C_B.gates.length + 2) + 6 * nZ := by
  intro split twin
  have hAll3 : ∀ c ∈ split.toCNF, c.length ≤ 3 := by
    intro c hc
    dsimp only [SplitCNF.toCNF, split, circuitPairToSplitCNF] at hc
    rcases List.mem_append.mp hc with hA | hB
    · rcases List.mem_append.mp hA with h1 | h2
      · exact tseitinGatesAux_clause_len_le _ _ _ _ c h1
      · exact le_trans (termsToClauses_clause_len_le _ c h2) (by simp)
    · rcases List.mem_append.mp hB with h1 | h2
      · exact tseitinGatesAux_clause_len_le _ _ _ _ c h1
      · exact le_trans (termsToClauses_clause_len_le _ c h2) (by simp)
  have hCl : split.toCNF.length ≤ 3 * C_A.gates.length + 3 * C_B.gates.length + 2 :=
    circuitPairToSplitCNF_clauses_le C_A C_B
  have hBsum : (split.clausesB.map List.length).sum ≤ 3 * split.clausesB.length :=
    sum_clause_len_le_of_all_le split.clausesB
      (fun c hc => hAll3 c (List.mem_append_right _ hc))
  have hBLen : split.clausesB.length ≤ split.toCNF.length := by
    dsimp only [SplitCNF.toCNF]; simp
  have hALen : split.clausesA.length ≤ split.toCNF.length := by
    dsimp only [SplitCNF.toCNF]; simp
  have hAsum : (split.clausesA.map List.length).sum ≤ 3 * split.clausesA.length :=
    sum_clause_len_le_of_all_le split.clausesA
      (fun c hc => hAll3 c (List.mem_append_left _ hc))
  have hLiftSum : ((liftCNF (by omega : nA + C_A.gates.length + (nB + C_B.gates.length) + nZ ≤
      nA + C_A.gates.length + (nB + C_B.gates.length) + 2 * nZ) split.clausesA).map List.length).sum =
      (split.clausesA.map List.length).sum := by
    dsimp only [liftCNF]
    rw [List.map_map]
    congr 1
    apply congrArg (fun f => List.map f split.clausesA)
    funext c
    simp [ProofAutomatabilityCore.liftClause]
  have hXorLen : (splitTwinXorClauses (nA + C_A.gates.length) (nB + C_B.gates.length) nZ).length =
      2 * nZ := by
    simp [splitTwinXorClauses, List.length_flatMap]
    omega
  have hXorSum : ((splitTwinXorClauses (nA + C_A.gates.length) (nB + C_B.gates.length) nZ).map
      List.length).sum ≤ 4 * nZ := by
    have h2 : ∀ c ∈ splitTwinXorClauses (nA + C_A.gates.length) (nB + C_B.gates.length) nZ,
        c.length ≤ 2 := by
      intro c hc
      obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> simp
    have hsum := sum_clause_len_le_of_all_le _ h2
    rw [hXorLen] at hsum
    omega
  have hPinLen : (splitTwinPinClauses (nA + C_A.gates.length) (nB + C_B.gates.length) nZ z).length =
      nZ := by
    simp [splitTwinPinClauses]
  have hPinSum : ((splitTwinPinClauses (nA + C_A.gates.length) (nB + C_B.gates.length) nZ z).map
      List.length).sum ≤ 2 * nZ := by
    have h2 : ∀ c ∈ splitTwinPinClauses (nA + C_A.gates.length) (nB + C_B.gates.length) nZ z,
        c.length ≤ 2 := by
      intro c hc
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [splitTwinPinClause]
      split_ifs <;> simp
    have hsum := sum_clause_len_le_of_all_le _ h2
    rw [hPinLen] at hsum
    exact hsum
  refine ⟨le_trans hBsum (Nat.mul_le_mul_left 3 (le_trans hBLen hCl)), ?_, ?_⟩
  · dsimp only [twin, splitTwinCNF]
    rw [List.length_append, List.length_append, liftCNF, List.length_map, hXorLen, hPinLen]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_right (le_trans hALen hCl) _) _) (by omega)
  · dsimp only [twin, splitTwinCNF]
    rw [List.map_append, List.map_append, List.sum_append, List.sum_append, hLiftSum]
    have hA3 : (split.clausesA.map List.length).sum ≤ 3 * (3 * C_A.gates.length + 3 * C_B.gates.length + 2) :=
      le_trans hAsum (Nat.mul_le_mul_left 3 (le_trans hALen hCl))
    omega

private theorem castInterpCircuit_size' {m n : Nat} (h : m = n) (C : InterpCircuit m) :
    (castInterpCircuit h C).size = C.size := by subst h; rfl

private theorem concreteBotCanonPair_size_poly :
    ∃ cP : Nat, ∀ m : Nat,
      let P0 := concreteEFTFNPCanonPair botCircuitTFNP
      P0.witnessLenA m + (P0.verifierA m).size + P0.witnessLenB m + (P0.verifierB m).size ≤
        cP * (m + 1) ^ 6 := by
  have hD : dagBudgetConst = 256 := rfl
  let D : Nat := 256
  let cG : Nat := 268
  let cP : Nat := 1 + 300 + 3000 * cG +
    ((200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * D + 6 * cG + 2) + 100
  refine ⟨cP, fun m => ?_⟩
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hm_sq : m + 1 ≤ (m + 1) ^ 2 := Nat.le_self_pow (show 2 ≠ 0 by decide) (m + 1)
  have hm_26 : (m + 1) ^ 2 ≤ (m + 1) ^ 6 := Nat.pow_le_pow_right hm1 (by decide)
  have hm_46 : (m + 1) ^ 4 ≤ (m + 1) ^ 6 := Nat.pow_le_pow_right hm1 (by decide)
  have hb := sliceParams_bounds m
  set instSize := (sliceParams m).1
  set s := (sliceParams m).2
  have h1 : instSize ≤ m := hb.1
  have h2 : s ≤ m := hb.2.1
  have hwa : (concreteEFTFNPCanonPair botCircuitTFNP).witnessLenA m ≤ m + 1 := by
    dsimp only [concreteEFTFNPCanonPair, s]; omega
  by_cases hm32 : m < 32
  · have hva : ((concreteEFTFNPCanonPair botCircuitTFNP).verifierA m).size ≤ 1 := by
      simp only [concreteEFTFNPCanonPair, hm32, ↓reduceDIte]
      rw [castInterpCircuit_size']
      simp [constFalseCircuit, InterpCircuit.size]
    have hwb : (concreteEFTFNPCanonPair botCircuitTFNP).witnessLenB m = 0 := by
      simp [concreteEFTFNPCanonPair, concreteWitLenB, hm32]
    have hvb : ((concreteEFTFNPCanonPair botCircuitTFNP).verifierB m).size ≤ 1 := by
      simp only [concreteEFTFNPCanonPair, hm32, ↓reduceDIte]
      rw [castInterpCircuit_size']
      simp [constFalseCircuit, InterpCircuit.size]
    have hp6 : 1 ≤ (m + 1) ^ 6 := Nat.one_le_pow 6 _ hm1
    dsimp only [cP, cG, D]; omega
  · have hss : s * s ≤ (m + 1) ^ 2 := by
      simpa [Nat.pow_two] using Nat.mul_le_mul (show s ≤ m + 1 by omega) (show s ≤ m + 1 by omega)
    have hG : DagLayout.totalNodes botCircuitTFNP instSize s ≤ cG * (m + 1) ^ 2 := by
      dsimp only [DagLayout.totalNodes, DagLayout.pfBase, DagLayout.rBase, DagLayout.yNegBase,
        DagLayout.uNegBase, DagLayout.yBase, DagLayout.fwdBase, botCircuitTFNP,
        List.length_nil, Nat.add_zero, Nat.mul_zero]
      rw [hD]
      have h12 : 2 + 2 * s + (4 * s + 2 * instSize) + instSize ≤ 12 * (m + 1) ^ 2 := by omega
      have h256 : 256 * (s * s) ≤ 256 * (m + 1) ^ 2 := Nat.mul_le_mul_left 256 hss
      dsimp only [cG]; omega
    have hva : ((concreteEFTFNPCanonPair botCircuitTFNP).verifierA m).size ≤ 300 * (m + 1) ^ 2 := by
      have hA := DagLayout.mkVerifierA_size_le (sliceParams m).2 m (sliceParams_pos hm32) hb.2.2
      simp only [concreteEFTFNPCanonPair, hm32, ↓reduceDIte]
      have hmul : (8 * s + 10) * (2 + 2 * s) ≤ (18 * (m + 1)) * (4 * (m + 1)) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hmul2 : (18 * (m + 1)) * (4 * (m + 1)) = 72 * (m + 1) ^ 2 := by
        rw [Nat.pow_two]; ring
      have hp2 : 1 ≤ (m + 1) ^ 2 := Nat.one_le_pow 2 _ hm1
      change (DagLayout.mkVerifierA (sliceParams m).2 m _ _).size ≤ 300 * (m + 1) ^ 2
      have hA' : (DagLayout.mkVerifierA (sliceParams m).2 m (sliceParams_pos hm32) hb.2.2).size ≤
          (8 * s + 10) * (2 + 2 * s) + 1 := hA
      have h72 : (8 * s + 10) * (2 + 2 * s) ≤ 72 * (m + 1) ^ 2 := hmul2 ▸ hmul
      omega
    have hwb : (concreteEFTFNPCanonPair botCircuitTFNP).witnessLenB m ≤ 3000 * cG * (m + 1) ^ 4 := by
      simp only [concreteEFTFNPCanonPair, concreteWitLenB, hm32, ↓reduceIte]
      dsimp only [DagLayout.witLenB]
      rw [hD]
      set G := DagLayout.totalNodes botCircuitTFNP instSize s
      have hW0 : 4 * s + 2 * instSize + 256 * (s * s) ≤ 262 * (m + 1) ^ 2 := by
        have h256 : 256 * (s * s) ≤ 256 * (m + 1) ^ 2 := Nat.mul_le_mul_left 256 hss
        omega
      have hp1 : (4 * s + 2 * instSize + 256 * (s * s)) * (2 * G) ≤
          (262 * (m + 1) ^ 2) * (2 * (cG * (m + 1) ^ 2)) :=
        Nat.mul_le_mul hW0 (Nat.mul_le_mul_left 2 hG)
      have hp2 : 256 * (s * s) * (9 * G) ≤ (256 * (m + 1) ^ 2) * (9 * (cG * (m + 1) ^ 2)) :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 256 hss) (Nat.mul_le_mul_left 9 hG)
      have hpow4 : (m + 1) ^ 2 * (m + 1) ^ 2 = (m + 1) ^ 4 := by rw [← Nat.pow_add]
      have h1 : (262 * (m + 1) ^ 2) * (2 * (cG * (m + 1) ^ 2)) = 524 * cG * (m + 1) ^ 4 := by
        calc _ = 524 * cG * ((m + 1) ^ 2 * (m + 1) ^ 2) := by ring
          _ = _ := by rw [hpow4]
      have h2 : (256 * (m + 1) ^ 2) * (9 * (cG * (m + 1) ^ 2)) = 2304 * cG * (m + 1) ^ 4 := by
        calc _ = 2304 * cG * ((m + 1) ^ 2 * (m + 1) ^ 2) := by ring
          _ = _ := by rw [hpow4]
      rw [h1] at hp1
      rw [h2] at hp2
      change (4 * s + 2 * instSize + 256 * (s * s)) * (2 * G) + 256 * (s * s) * (9 * G) ≤
        3000 * cG * (m + 1) ^ 4
      calc (4 * s + 2 * instSize + 256 * (s * s)) * (2 * G) + 256 * (s * s) * (9 * G)
          ≤ 524 * cG * (m + 1) ^ 4 + 2304 * cG * (m + 1) ^ 4 := Nat.add_le_add hp1 hp2
        _ = 2828 * cG * (m + 1) ^ 4 := by ring
        _ ≤ 3000 * cG * (m + 1) ^ 4 := Nat.mul_le_mul_right _ (by decide)
    have hvb : ((concreteEFTFNPCanonPair botCircuitTFNP).verifierB m).size ≤
        ((200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * D + 6 * cG + 2) * (m + 1) ^ 6 := by
      have hB := DagLayout.mkVerifierB_size_le botCircuitTFNP instSize s m (sliceParams_pos hm32) hb.2.2
      simp only [concreteEFTFNPCanonPair, hm32, ↓reduceDIte]
      rw [castInterpCircuit_size']
      rw [hD] at hB
      set G := DagLayout.totalNodes botCircuitTFNP instSize s
      have hG1 : G + 1 ≤ (cG + 1) * (m + 1) ^ 2 := by
        have := Nat.one_le_pow 2 _ hm1; rw [Nat.add_mul, Nat.one_mul]; omega
      have hT1 : 256 * (s * s) + 1 ≤ (D + 1) * (m + 1) ^ 2 := by
        have := Nat.one_le_pow 2 _ hm1
        have h256 := Nat.mul_le_mul_left 256 hss
        dsimp only [D]; rw [Nat.add_mul, Nat.one_mul]; omega
      have hG1sq : (G + 1) ^ 2 ≤ (cG + 1) ^ 2 * (m + 1) ^ 4 := by
        rw [show (m + 1) ^ 4 = ((m + 1) ^ 2) ^ 2 by rw [← Nat.pow_mul], ← Nat.mul_pow]
        exact Nat.pow_le_pow_left hG1 2
      have hprod : (256 * (s * s) + 1) * (G + 1) ≤ (D + 1) * (cG + 1) * (m + 1) ^ 4 := by
        calc (256 * (s * s) + 1) * (G + 1)
            ≤ ((D + 1) * (m + 1) ^ 2) * ((cG + 1) * (m + 1) ^ 2) := Nat.mul_le_mul hT1 hG1
          _ = (D + 1) * (cG + 1) * ((m + 1) ^ 2 * (m + 1) ^ 2) := by ring
          _ = (D + 1) * (cG + 1) * (m + 1) ^ 4 := by rw [← Nat.pow_add]
      have hL : 200 * (G + 1) ^ 2 + 14 * (256 * (s * s) + 1) * (G + 1) ≤
          (200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * (m + 1) ^ 4 := by
        calc 200 * (G + 1) ^ 2 + 14 * (256 * (s * s) + 1) * (G + 1)
            = 200 * (G + 1) ^ 2 + 14 * ((256 * (s * s) + 1) * (G + 1)) := by ring
          _ ≤ 200 * ((cG + 1) ^ 2 * (m + 1) ^ 4) + 14 * ((D + 1) * (cG + 1) * (m + 1) ^ 4) :=
              Nat.add_le_add (Nat.mul_le_mul_left 200 hG1sq) (Nat.mul_le_mul_left 14 hprod)
          _ = (200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * (m + 1) ^ 4 := by ring
      have hprod6 : (200 * (G + 1) ^ 2 + 14 * (256 * (s * s) + 1) * (G + 1)) * (256 * (s * s)) ≤
          ((200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * D) * (m + 1) ^ 6 := by
        calc (200 * (G + 1) ^ 2 + 14 * (256 * (s * s) + 1) * (G + 1)) * (256 * (s * s))
            ≤ ((200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * (m + 1) ^ 4) * (D * (m + 1) ^ 2) :=
              Nat.mul_le_mul hL (Nat.mul_le_mul_left 256 hss)
          _ = ((200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * D) * ((m + 1) ^ 4 * (m + 1) ^ 2) := by ring
          _ = ((200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * D) * (m + 1) ^ 6 := by rw [← Nat.pow_add]
      have h6g : 6 * G ≤ 6 * cG * (m + 1) ^ 2 := by
        simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 6 hG
      have h6g6 : 6 * G ≤ 6 * cG * (m + 1) ^ 6 :=
        calc 6 * G ≤ 6 * cG * (m + 1) ^ 2 := h6g
          _ ≤ 6 * cG * (m + 1) ^ 6 := Nat.mul_le_mul_left (6 * cG) hm_26
      have hp6 : 2 ≤ 2 * (m + 1) ^ 6 := by
        have := Nat.one_le_pow 6 _ hm1; omega
      have hB' : (DagLayout.mkVerifierB botCircuitTFNP (sliceParams m).1 (sliceParams m).2 m
          (sliceParams_pos hm32) hb.2.2).size ≤
          (200 * (G + 1) ^ 2 + 14 * (256 * (s * s) + 1) * (G + 1)) * (256 * (s * s)) + 6 * G + 2 := hB
      calc (DagLayout.mkVerifierB botCircuitTFNP (sliceParams m).1 (sliceParams m).2 m
            (sliceParams_pos hm32) hb.2.2).size
          ≤ (200 * (G + 1) ^ 2 + 14 * (256 * (s * s) + 1) * (G + 1)) * (256 * (s * s)) + 6 * G + 2 := hB'
        _ ≤ ((200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * D) * (m + 1) ^ 6 +
            6 * cG * (m + 1) ^ 6 + 2 * (m + 1) ^ 6 :=
            Nat.add_le_add (Nat.add_le_add hprod6 h6g6) hp6
        _ = ((200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * D + 6 * cG + 2) * (m + 1) ^ 6 := by ring
    have hwa6 : (concreteEFTFNPCanonPair botCircuitTFNP).witnessLenA m ≤ 1 * (m + 1) ^ 6 := by
      simpa [Nat.one_mul] using le_trans hwa (le_trans hm_sq hm_26)
    have hva6 : ((concreteEFTFNPCanonPair botCircuitTFNP).verifierA m).size ≤ 300 * (m + 1) ^ 6 :=
      le_trans hva (Nat.mul_le_mul_left 300 hm_26)
    have hwb6 : (concreteEFTFNPCanonPair botCircuitTFNP).witnessLenB m ≤ 3000 * cG * (m + 1) ^ 6 :=
      le_trans hwb (Nat.mul_le_mul_left _ hm_46)
    calc (concreteEFTFNPCanonPair botCircuitTFNP).witnessLenA m +
          ((concreteEFTFNPCanonPair botCircuitTFNP).verifierA m).size +
          (concreteEFTFNPCanonPair botCircuitTFNP).witnessLenB m +
          ((concreteEFTFNPCanonPair botCircuitTFNP).verifierB m).size
        ≤ 1 * (m + 1) ^ 6 + 300 * (m + 1) ^ 6 + 3000 * cG * (m + 1) ^ 6 +
            ((200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * D + 6 * cG + 2) * (m + 1) ^ 6 :=
            Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hwa6 hva6) hwb6) hvb
      _ ≤ cP * (m + 1) ^ 6 := by
            have hc : 1 + 300 + 3000 * cG +
                ((200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * D + 6 * cG + 2) ≤ cP := by
              dsimp only [cP]; omega
            calc _ = (1 + 300 + 3000 * cG +
                  ((200 * (cG + 1) ^ 2 + 14 * (D + 1) * (cG + 1)) * D + 6 * cG + 2)) * (m + 1) ^ 6 := by
                  ring
              _ ≤ cP * (m + 1) ^ 6 := Nat.mul_le_mul_right _ hc

/-- **Krajíček–Pudlák / `TIER 1F` Canonical-Pair Reduction for Extended Frege:**
if any `CookReckhowVerifier V` both polynomially simulates `EFProof` (`SimulatesEF V`) and is
weakly automatable (`WeaklyAutomatable V`), then `concreteEFTFNPCanonPair botCircuitTFNP` is
polynomially separable (`PolySeparableDisjointPair`). -/
theorem ef_weaklyAutomatable_implies_concrete_canon_pair_separable
    {V : CookReckhowVerifier} (hSim : SimulatesEF V) (hW : WeaklyAutomatable V) :
    PolySeparableDisjointPair (concreteEFTFNPCanonPair botCircuitTFNP) := by
  let P0 := concreteEFTFNPCanonPair botCircuitTFNP
  obtain ⟨cI, kI, hInterp⟩ := weaklyAutomatable_splitTwin_interpolant hW
  obtain ⟨cS, kS, hVsim⟩ := hSim
  obtain ⟨cP, hPpoly⟩ := concreteBotCanonPair_size_poly
  let cRef := efConcreteCanonPair_isCanonical.cRef
  let kRef := efConcreteCanonPair_isCanonical.kRef
  let kTot := max 6 kRef
  let cTot := 60 * cRef + 1000 * cP + 600
  let sBound := fun m : Nat => cS * cTot ^ kS * (m + 1) ^ (kTot * kS)
  refine ⟨cI * ((cTot + 14) * (27 * cP + 12) + cTot + 36 * cP + 30 + cS * cTot ^ kS + 1) ^ kI,
    kI * max 12 (kTot * kS), fun m => ?_⟩
  obtain ⟨π_tfnp, hπ_tfnp⟩ := efConcreteCanonPair_isCanonical.poly_reflection m
  obtain ⟨π_ef, hπ_ef⟩ := eftfnpBot_to_efProof π_tfnp
  let split := circuitPairToSplitCNF (P0.verifierA m) (P0.verifierB m)
  have hPm : P0.witnessLenA m + (P0.verifierA m).size + P0.witnessLenB m + (P0.verifierB m).size ≤
      cP * (m + 1) ^ 6 := hPpoly m
  have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
  have hAg : (P0.verifierA m).gates.length ≤ (P0.verifierA m).size := by simp [InterpCircuit.size]
  have hBg : (P0.verifierB m).gates.length ≤ (P0.verifierB m).size := by simp [InterpCircuit.size]
  have hABg : (P0.verifierA m).gates.length + (P0.verifierB m).gates.length ≤ cP * (m + 1) ^ 6 := by
    omega
  have h3AB : 3 * ((P0.verifierA m).gates.length + (P0.verifierB m).gates.length) ≤
      9 * cP * (m + 1) ^ 6 := by
    calc 3 * ((P0.verifierA m).gates.length + (P0.verifierB m).gates.length)
        ≤ 3 * (cP * (m + 1) ^ 6) := Nat.mul_le_mul_left 3 hABg
      _ = 3 * cP * (m + 1) ^ 6 := by ring
      _ ≤ 9 * cP * (m + 1) ^ 6 := Nat.mul_le_mul_right _ (by omega)
  have h9AB : 9 * ((P0.verifierA m).gates.length + (P0.verifierB m).gates.length) ≤
      9 * cP * (m + 1) ^ 6 := by
    calc 9 * ((P0.verifierA m).gates.length + (P0.verifierB m).gates.length)
        ≤ 9 * (cP * (m + 1) ^ 6) := Nat.mul_le_mul_left 9 hABg
      _ = 9 * cP * (m + 1) ^ 6 := by ring
  have hBds : ∀ z : FiniteSearch.Assignment m,
      (split.clausesB.map List.length).sum ≤ 9 * cP * (m + 1) ^ 6 + 6 ∧
      (splitTwinCNF split z).length ≤ 9 * cP * (m + 1) ^ 6 + 3 * m + 2 ∧
      ((splitTwinCNF split z).map List.length).sum ≤ 27 * cP * (m + 1) ^ 6 + 6 * m + 6 := by
    intro z
    have hs := splitTwinCNF_bounds_of_circuitPair (P0.verifierA m) (P0.verifierB m) z
    have h9_27 : 9 * cP * (m + 1) ^ 6 ≤ 27 * cP * (m + 1) ^ 6 := by
      calc 9 * cP * (m + 1) ^ 6 = (9 * cP) * (m + 1) ^ 6 := rfl
        _ ≤ (27 * cP) * (m + 1) ^ 6 := Nat.mul_le_mul_right _ (by omega)
        _ = 27 * cP * (m + 1) ^ 6 := rfl
    dsimp only [split] at hs ⊢
    refine ⟨?_, ?_, ?_⟩
    · exact le_trans hs.1 (by omega)
    · exact le_trans hs.2.1 (by omega)
    · exact le_trans hs.2.2 (by omega)
  have hB_ref : ∀ z : FiniteSearch.Assignment m,
      (∃ y, split.evalB y z = true) →
      ∃ pf : BWord, V.accepts (encodeFormula (splitTwinCNF split z).toFormula) pf = true ∧
        pf.length ≤ sBound m := by
    intro z ⟨y, hy⟩
    obtain ⟨π_twin, hπ_twin⟩ := efProof_restrict split π_ef z y hy
    obtain ⟨pf, hacc, hpf_len⟩ := hVsim (splitTwinCNF split z) π_twin
    refine ⟨pf, hacc, ?_⟩
    have hzB := hBds z
    have hSplitLen : split.toCNF.length ≤ 9 * cP * (m + 1) ^ 6 + 2 := by
      have hcl := circuitPairToSplitCNF_clauses_le (P0.verifierA m) (P0.verifierB m)
      rw [← Nat.mul_add] at hcl
      exact le_trans hcl (Nat.add_le_add_right h3AB 2)
    have hEF : π_ef.size ≤ 50 * (cRef * (m + 1) ^ kRef + (9 * cP * (m + 1) ^ 6 + 2) + 1) :=
      le_trans hπ_ef (Nat.mul_le_mul_left 50 (Nat.add_le_add_right (Nat.add_le_add hπ_tfnp hSplitLen) 1))
    have hMk6 : (m + 1) ^ 6 ≤ (m + 1) ^ kTot := Nat.pow_le_pow_right hm1 (le_max_left _ _)
    have hMkR : (m + 1) ^ kRef ≤ (m + 1) ^ kTot := Nat.pow_le_pow_right hm1 (le_max_right _ _)
    have hMk1 : m + 1 ≤ (m + 1) ^ kTot :=
      le_trans (Nat.le_self_pow (show 6 ≠ 0 by decide) (m + 1)) hMk6
    have h1kT : 1 ≤ (m + 1) ^ kTot := Nat.one_le_pow _ _ hm1
    have hPiExt : π_ef.extCount + π_ef.steps.length ≤ π_ef.size := by simp [EFProof.size, EFDeriv.size]
    have hC_ef : π_ef.size ≤ (50 * cRef + 450 * cP + 150) * (m + 1) ^ kTot := by
      have hcR := Nat.mul_le_mul_left cRef hMkR
      have hcP := Nat.mul_le_mul_left (9 * cP) hMk6
      have hM : 50 * (cRef * (m + 1) ^ kRef + (9 * cP * (m + 1) ^ 6 + 2) + 1) ≤
          50 * (cRef * (m + 1) ^ kTot + 9 * cP * (m + 1) ^ kTot + 3 * (m + 1) ^ kTot) := by
        have : 3 ≤ 3 * (m + 1) ^ kTot := by omega
        omega
      have hR : 50 * (cRef * (m + 1) ^ kTot + 9 * cP * (m + 1) ^ kTot + 3 * (m + 1) ^ kTot) =
          (50 * cRef + 450 * cP + 150) * (m + 1) ^ kTot := by ring
      omega
    have hC_sum : ((splitTwinCNF split z).map List.length).sum ≤ (27 * cP + 12) * (m + 1) ^ kTot := by
      have hcP := Nat.mul_le_mul_left (27 * cP) hMk6
      rw [Nat.add_mul]
      omega
    have hC_len : (splitTwinCNF split z).length ≤ (9 * cP + 5) * (m + 1) ^ kTot := by
      have hcP := Nat.mul_le_mul_left (9 * cP) hMk6
      rw [Nat.add_mul]
      omega
    have hC_twin : (P0.witnessLenA m + (P0.verifierA m).gates.length) +
        (P0.witnessLenB m + (P0.verifierB m).gates.length) + 2 * m ≤ (cP + 2) * (m + 1) ^ kTot := by
      have hcP := Nat.mul_le_mul_left cP hMk6
      rw [Nat.add_mul]
      omega
    have hC_piTwin : π_twin.size ≤ (50 * cRef + 810 * cP + 433) * (m + 1) ^ kTot := by
      have hBsum : 40 * (split.clausesB.map List.length).sum ≤
          360 * cP * (m + 1) ^ kTot + 240 * (m + 1) ^ kTot := by
        have hcP := Nat.mul_le_mul_left (360 * cP) hMk6
        calc 40 * (split.clausesB.map List.length).sum
            ≤ 40 * (9 * cP * (m + 1) ^ 6 + 6) := Nat.mul_le_mul_left 40 hzB.1
          _ = 360 * cP * (m + 1) ^ 6 + 240 := by ring
          _ ≤ 360 * cP * (m + 1) ^ kTot + 240 * (m + 1) ^ kTot := by omega
      have hmT : 35 * m + 8 ≤ 43 * (m + 1) ^ kTot := by omega
      calc π_twin.size
          ≤ π_ef.extCount + (35 * m + 40 * (split.clausesB.map List.length).sum +
              π_ef.steps.length + 8) := hπ_twin
        _ = (π_ef.extCount + π_ef.steps.length) + (35 * m + 8) +
              40 * (split.clausesB.map List.length).sum := by omega
        _ ≤ (50 * cRef + 450 * cP + 150) * (m + 1) ^ kTot + 43 * (m + 1) ^ kTot +
              (360 * cP * (m + 1) ^ kTot + 240 * (m + 1) ^ kTot) := by omega
        _ = (50 * cRef + 810 * cP + 433) * (m + 1) ^ kTot := by ring
    have hArg : (P0.witnessLenA m + (P0.verifierA m).gates.length) +
        (P0.witnessLenB m + (P0.verifierB m).gates.length) + 2 * m +
        ((splitTwinCNF split z).map List.length).sum + (splitTwinCNF split z).length +
        π_twin.size + 1 ≤ cTot * (m + 1) ^ kTot := by
      have hTotSum : ((cP + 2) + (27 * cP + 12) + (9 * cP + 5) + (50 * cRef + 810 * cP + 433) + 1) ≤
          cTot := by
        dsimp only [cTot]; omega
      have hSum1 : (P0.witnessLenA m + (P0.verifierA m).gates.length) +
          (P0.witnessLenB m + (P0.verifierB m).gates.length) + 2 * m +
          ((splitTwinCNF split z).map List.length).sum + (splitTwinCNF split z).length +
          π_twin.size + 1 ≤
          ((cP + 2) + (27 * cP + 12) + (9 * cP + 5) + (50 * cRef + 810 * cP + 433) + 1) *
            (m + 1) ^ kTot := by
        calc _ ≤ (cP + 2) * (m + 1) ^ kTot + (27 * cP + 12) * (m + 1) ^ kTot +
                (9 * cP + 5) * (m + 1) ^ kTot + (50 * cRef + 810 * cP + 433) * (m + 1) ^ kTot +
                1 * (m + 1) ^ kTot := by omega
          _ = _ := by ring
      exact le_trans hSum1 (Nat.mul_le_mul_right _ hTotSum)
    have hpow := Nat.pow_le_pow_left hArg kS
    rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
    calc pf.length
        ≤ cS * _ ^ kS := hpf_len
      _ ≤ cS * (cTot ^ kS * (m + 1) ^ (kTot * kS)) := Nat.mul_le_mul_left cS hpow
      _ = sBound m := (Nat.mul_assoc _ _ _).symm
  obtain ⟨I, hIWF, hISz, hIA, hIB⟩ := hInterp split (sBound m) hB_ref
  refine ⟨I, ⟨hIWF, ?_, ?_⟩, ?_⟩
  · intro z x hx
    exact hIA z ((circuitPairToSplitCNF_evalA_iff (P0.verifierA m) (P0.verifierB m) (P0.wfA m) z).mpr ⟨x, hx⟩)
  · intro z y hy
    exact hIB z ((circuitPairToSplitCNF_evalB_iff (P0.verifierA m) (P0.verifierB m) (P0.wfB m) z).mpr ⟨y, hy⟩)
  · have hz0 := hBds (fun _ => false)
    have henc0 := encodeFormula_cnf_toFormula_le (splitTwinCNF split (fun _ => false))
    let kM := max 12 (kTot * kS)
    have hkM12 : 12 ≤ kM := le_max_left _ _
    have hkMS : kTot * kS ≤ kM := le_max_right _ _
    have hM6 : (m + 1) ^ 6 ≤ (m + 1) ^ kM := Nat.pow_le_pow_right hm1 (by omega)
    have hM12 : (m + 1) ^ 12 ≤ (m + 1) ^ kM := Nat.pow_le_pow_right hm1 hkM12
    have hMks : (m + 1) ^ (kTot * kS) ≤ (m + 1) ^ kM := Nat.pow_le_pow_right hm1 hkMS
    have h1M : 1 ≤ (m + 1) ^ kM := Nat.one_le_pow _ _ hm1
    have h16 : 1 ≤ (m + 1) ^ 6 := Nat.one_le_pow 6 _ hm1
    have hm6 : m ≤ (m + 1) ^ 6 :=
      le_trans (Nat.le_succ m)
        (le_trans (Nat.le_self_pow (show 2 ≠ 0 by decide) (m + 1)) (Nat.pow_le_pow_right hm1 (by decide)))
    have hAg : (P0.verifierA m).gates.length ≤ (P0.verifierA m).size := by simp [InterpCircuit.size]
    have hBg : (P0.verifierB m).gates.length ≤ (P0.verifierB m).size := by simp [InterpCircuit.size]
    have hN0 : (P0.witnessLenA m + (P0.verifierA m).gates.length) +
        (P0.witnessLenB m + (P0.verifierB m).gates.length) + 2 * m ≤ cTot * (m + 1) ^ 6 := by
      have hP_le : cP + 2 ≤ cTot := by dsimp only [cTot]; omega
      have hBase : (P0.witnessLenA m + (P0.verifierA m).gates.length) +
          (P0.witnessLenB m + (P0.verifierB m).gates.length) ≤ cP * (m + 1) ^ 6 := by omega
      have h1 : (P0.witnessLenA m + (P0.verifierA m).gates.length) +
          (P0.witnessLenB m + (P0.verifierB m).gates.length) + 2 * m ≤ (cP + 2) * (m + 1) ^ 6 := by
        rw [Nat.add_mul]; omega
      exact le_trans h1 (Nat.mul_le_mul_right _ hP_le)
    have hSum0 : ((splitTwinCNF split (fun _ => false)).map List.length).sum ≤
        (27 * cP + 12) * (m + 1) ^ 6 := by
      rw [Nat.add_mul]; omega
    have hNmul : ((P0.witnessLenA m + (P0.verifierA m).gates.length) +
        (P0.witnessLenB m + (P0.verifierB m).gates.length) + 2 * m + 14) *
        ((splitTwinCNF split (fun _ => false)).map List.length).sum ≤
        ((cTot + 14) * (27 * cP + 12)) * (m + 1) ^ 12 := by
      have h1 : (P0.witnessLenA m + (P0.verifierA m).gates.length) +
          (P0.witnessLenB m + (P0.verifierB m).gates.length) + 2 * m + 14 ≤ (cTot + 14) * (m + 1) ^ 6 := by
        rw [Nat.add_mul]; omega
      have h2 : (m + 1) ^ 6 * (m + 1) ^ 6 = (m + 1) ^ 12 := by rw [← Nat.pow_add]
      calc _ ≤ ((cTot + 14) * (m + 1) ^ 6) * ((27 * cP + 12) * (m + 1) ^ 6) := Nat.mul_le_mul h1 hSum0
        _ = ((cTot + 14) * (27 * cP + 12)) * (m + 1) ^ 12 := by rw [← h2]; ring
    have henc_bd : (encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length ≤
        ((cTot + 14) * (27 * cP + 12) + cTot + 36 * cP + 30) * (m + 1) ^ kM := by
      have hNM' : ((P0.witnessLenA m + (P0.verifierA m).gates.length) +
          (P0.witnessLenB m + (P0.verifierB m).gates.length) + 2 * m + 14) *
          ((splitTwinCNF split (fun _ => false)).map List.length).sum ≤
          ((cTot + 14) * (27 * cP + 12)) * (m + 1) ^ kM :=
        le_trans hNmul (Nat.mul_le_mul_left _ hM12)
      have hN6' : (P0.witnessLenA m + (P0.verifierA m).gates.length) +
          (P0.witnessLenB m + (P0.verifierB m).gates.length) + 2 * m ≤ cTot * (m + 1) ^ kM :=
        le_trans hN0 (Nat.mul_le_mul_left cTot hM6)
      have h4L : 4 * (splitTwinCNF split (fun _ => false)).length + 5 ≤
          (36 * cP + 30) * (m + 1) ^ kM := by
        have hlen0 := hz0.2.1
        have h4a : 4 * (splitTwinCNF split (fun _ => false)).length + 5 ≤
            4 * (9 * cP * (m + 1) ^ 6 + 3 * m + 2) + 5 := by omega
        have h4b : 4 * (9 * cP * (m + 1) ^ 6 + 3 * m + 2) + 5 ≤ (36 * cP + 30) * (m + 1) ^ 6 := by
          calc 4 * (9 * cP * (m + 1) ^ 6 + 3 * m + 2) + 5
              = 36 * cP * (m + 1) ^ 6 + (12 * m + 13) := by ring
            _ ≤ 36 * cP * (m + 1) ^ 6 + 30 * (m + 1) ^ 6 := by omega
            _ = (36 * cP + 30) * (m + 1) ^ 6 := by ring
        exact le_trans (le_trans h4a h4b) (Nat.mul_le_mul_left _ hM6)
      calc (encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length
          ≤ ((P0.witnessLenA m + (P0.verifierA m).gates.length) +
              (P0.witnessLenB m + (P0.verifierB m).gates.length) + 2 * m + 14) *
              ((splitTwinCNF split (fun _ => false)).map List.length).sum +
              ((P0.witnessLenA m + (P0.verifierA m).gates.length) +
                (P0.witnessLenB m + (P0.verifierB m).gates.length) + 2 * m) +
              (4 * (splitTwinCNF split (fun _ => false)).length + 5) := by
              have := henc0; omega
        _ ≤ ((cTot + 14) * (27 * cP + 12)) * (m + 1) ^ kM + cTot * (m + 1) ^ kM +
              (36 * cP + 30) * (m + 1) ^ kM :=
              Nat.add_le_add (Nat.add_le_add hNM' hN6') h4L
        _ = ((cTot + 14) * (27 * cP + 12) + cTot + 36 * cP + 30) * (m + 1) ^ kM := by ring
    have hs_bd : sBound m ≤ (cS * cTot ^ kS) * (m + 1) ^ kM :=
      Nat.mul_le_mul_left _ hMks
    have htot : (encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length + sBound m + 1 ≤
        ((cTot + 14) * (27 * cP + 12) + cTot + 36 * cP + 30 + cS * cTot ^ kS + 1) * (m + 1) ^ kM := by
      calc (encodeFormula (splitTwinCNF split (fun _ => false)).toFormula).length + sBound m + 1
          ≤ ((cTot + 14) * (27 * cP + 12) + cTot + 36 * cP + 30) * (m + 1) ^ kM +
              (cS * cTot ^ kS) * (m + 1) ^ kM + 1 * (m + 1) ^ kM := by
              have := Nat.add_le_add (Nat.add_le_add henc_bd hs_bd) h1M
              simpa [Nat.one_mul] using this
        _ = ((cTot + 14) * (27 * cP + 12) + cTot + 36 * cP + 30 + cS * cTot ^ kS + 1) *
              (m + 1) ^ kM := by ring
    have hpowI := Nat.pow_le_pow_left htot kI
    rw [Nat.mul_pow, ← Nat.pow_mul, show kM * kI = kI * kM from Nat.mul_comm _ _] at hpowI
    exact le_trans hISz (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left cI hpowI)

/-- **Non-Weak-Automatability of Extended Frege under Any Hard Disjoint NP Pair:**
assuming any superpolynomially hard disjoint NP pair on `concreteEFTFNPCanonPair botCircuitTFNP`,
no `CookReckhowVerifier V` that polynomially simulates Extended Frege (`SimulatesEF V`) can be
weakly automatable (and in particular none can be automatable). -/
theorem ef_not_weaklyAutomatable_of_hard_disjoint_np_pair
    (hHard : BoundedDepthFregeAndInterpolation.SuperPolyDisjointPairHard
      (concreteEFTFNPCanonPair botCircuitTFNP))
    {V : CookReckhowVerifier} (hSim : SimulatesEF V) :
    ¬ WeaklyAutomatable V ∧ ¬ Automatable V := by
  have hnW : ¬ WeaklyAutomatable V := fun hW =>
    polySeparable_not_superPolyHard _ (ef_weaklyAutomatable_implies_concrete_canon_pair_separable hSim hW) hHard
  exact ⟨hnW, fun hA => hnW (automatable_implies_weaklyAutomatable hA)⟩

/-- **Non-Weak-Automatability of Extended Frege under Cryptographic Commitment Assumptions:**
if any `CryptoCommitmentPair` `C` admits polynomial-size `EFProof` refutations of its
disjointness tautologies, then no `CookReckhowVerifier V` simulating Extended Frege can be
weakly automatable (nor automatable). -/
theorem ef_not_weaklyAutomatable_of_crypto_commitment
    (C : BoundedDepthFregeAndInterpolation.CryptoCommitmentPair) {cRef kRef : Nat}
    (hPolyRef : ∀ n : Nat,
      ∃ π : EFProof (C.toDisjointPair.splitCNF n).toCNF,
        π.size + (C.toDisjointPair.splitCNF n).toCNF.length ≤ cRef * (n + 1) ^ kRef)
    {V : CookReckhowVerifier} (hSim : SimulatesEF V) :
    ¬ WeaklyAutomatable V ∧ ¬ Automatable V := by
  have hTFNP : ∀ n : Nat,
      ∃ π' : EFTFNPProof botCircuitTFNP (C.toDisjointPair.splitCNF n).toCNF,
        π'.size ≤ (200000 * (4 * cRef + 1) ^ 3 + 1) * (n + 1) ^ (3 * kRef) := by
    intro n
    obtain ⟨π, hπ⟩ := hPolyRef n
    obtain ⟨π', hπ'⟩ := ef_tfnp_p_simulates_ef botCircuitTFNP π
    refine ⟨π', ?_⟩
    have hAll3 : ∀ c ∈ (C.toDisjointPair.splitCNF n).toCNF, c.length ≤ 3 := by
      intro c hc
      dsimp only [BoundedDepthFregeAndInterpolation.SplitCNF.toCNF,
        BoundedDepthFregeAndInterpolation.DisjointNPVerifierPair.splitCNF,
        BoundedDepthFregeAndInterpolation.circuitPairToSplitCNF] at hc
      rcases List.mem_append.mp hc with hA | hB
      · rcases List.mem_append.mp hA with h1 | h2
        · exact tseitinGatesAux_clause_len_le _ _ _ _ c h1
        · exact le_trans (termsToClauses_clause_len_le _ c h2) (by simp)
      · rcases List.mem_append.mp hB with h1 | h2
        · exact tseitinGatesAux_clause_len_le _ _ _ _ c h1
        · exact le_trans (termsToClauses_clause_len_le _ c h2) (by simp)
    have hsum : ((C.toDisjointPair.splitCNF n).toCNF.map List.length).sum ≤
        3 * (C.toDisjointPair.splitCNF n).toCNF.length :=
      sum_clause_len_le_of_all_le _ hAll3
    have h1n : 1 ≤ (n + 1) ^ kRef := Nat.one_le_pow kRef _ (Nat.succ_pos n)
    have hbase : π.size + ((C.toDisjointPair.splitCNF n).toCNF.map List.length).sum +
        (C.toDisjointPair.splitCNF n).toCNF.length + 1 ≤ (4 * cRef + 1) * (n + 1) ^ kRef := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]; omega
    have hpow := Nat.pow_le_pow_left hbase 3
    rw [Nat.mul_pow, ← Nat.pow_mul, show kRef * 3 = 3 * kRef from Nat.mul_comm _ _] at hpow
    have hmul := Nat.mul_le_mul_left 200000 hpow
    rw [← Nat.mul_assoc] at hmul
    exact le_trans hπ' (le_trans hmul (Nat.mul_le_mul_right _ (by omega)))
  have hNoSep : ¬ PolySeparableDisjointPair (concreteEFTFNPCanonPair botCircuitTFNP) :=
    (crypto_commitment_blocks_concrete_canon_pair botCircuitTFNP C hTFNP).2
  have hnW : ¬ WeaklyAutomatable V := fun hW =>
    hNoSep (ef_weaklyAutomatable_implies_concrete_canon_pair_separable hSim hW)
  exact ⟨hnW, fun hA => hnW (automatable_implies_weaklyAutomatable hA)⟩

/-- Characterization equivalence for Extended Frege: weak automatability of any `V` simulating `EF`
implies both polynomial-time distinguishability of `CanonPair(V)` and polynomial-size separability
of `concreteEFTFNPCanonPair botCircuitTFNP`. -/
theorem ef_weaklyAutomatable_iff_poly_distinguisher_canon_pair
    {V : CookReckhowVerifier} (hSim : SimulatesEF V) :
    (WeaklyAutomatable V ↔ PolyDistinguishesCanonPair V) ∧
    (WeaklyAutomatable V → PolySeparableDisjointPair (concreteEFTFNPCanonPair botCircuitTFNP)) :=
  ⟨weaklyAutomatable_iff_poly_distinguisher_sat_ref V,
   ef_weaklyAutomatable_implies_concrete_canon_pair_separable hSim⟩


/-- **Unified `p`-Optimality & Automatability Bridge Theorem (`p_optimal_and_automatable_bridge`):**
if a `p`-optimal proof system `U` is automatable, then:
1. Every `CookReckhowVerifier V` is weakly automatable and `CanonPair(V)` is `P`-separable;
2. Every clocked disjoint NP pair `(A, B)` reducing to `coSatWord` reduces to its canonical pair
   `CanonPair(V_P)` and is `P`-separable;
3. Every `CookReckhowVerifier V` simulating Extended Frege collapses
   `concreteEFTFNPCanonPair botCircuitTFNP` to polynomial-size circuit separability. -/
theorem p_optimal_and_automatable_bridge
    {U : CookReckhowVerifier} (hPOpt : IsPOptimalProofSystem U) (hAuto : Automatable U) :
    (∀ V : CookReckhowVerifier, WeaklyAutomatable V ∧ PolyDistinguishesCanonPair V) ∧
    (∀ P : ClockedDisjointNPPair, ∃ sep : BWord → Bool,
      SATCertificate.InP sep ∧ (∀ x, P.A x = true → sep x = false) ∧ (∀ x, P.B x = true → sep x = true)) ∧
    ((∃ V : CookReckhowVerifier, SimulatesEF V) →
      PolySeparableDisjointPair (concreteEFTFNPCanonPair botCircuitTFNP)) := by
  obtain ⟨h1, h2⟩ := p_optimal_and_automatable_core_bridge hPOpt hAuto
  refine ⟨h1, h2, ?_⟩
  rintro ⟨V, hSim⟩
  exact ef_weaklyAutomatable_implies_concrete_canon_pair_separable hSim (h1 V).1

end PNP.EFAutomatabilityBarrier
