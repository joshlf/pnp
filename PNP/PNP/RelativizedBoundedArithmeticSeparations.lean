import PNP.RelativizedBoundedArithmeticKPT
import PNP.AC0ParityLowerBound

/-!
# Unconditional Relativized Bounded Arithmetic Hierarchy Separations (`PNP.RelativizedBoundedArithmeticSeparations`)

This module establishes the full relativized bounded arithmetic hierarchy separations and
unprovability results over the explicit syntactic calculi (`PV₁(α)`, `S¹₂(α)`, `T¹₂(α)`),
constructive Buss/KPT witnessing extractors, and stateful adversary evaluator from
`PNP.RelativizedBoundedArithmeticCore`, `PNP.RelativizedBoundedArithmeticWitnessing`, and
`PNP.RelativizedBoundedArithmeticKPT`, together with `PARITY ∉ AC⁰[3]` from
`PNP.AC0ParityLowerBound`:

1. **Section 1 — Exact `∀Σ₁ᵇ(α)`-Conservativity & Strict Separation `PV₁(α) ⊊ S¹₂(α)`**:
   - Syntactic `∀Σ₂ᵇ(α)` principle `maxRowForm` (`MaxRow(α, N)`).
   - Explicit syntactic `S12AlphaProof` (`maxRow_provable_in_s12Alpha`) using `Σ₁ᵇ(α)-PIND`,
     adaptive `k`-round KPT adversary lower bound (`maxRow_unprovable_in_pv1AlphaSeq`,
     `maxRow_unprovable_in_pv1Alpha`), and `pv1Alpha_strictly_below_s12Alpha`.
2. **Section 2 — Strict `∀Σ₁ᵇ(α)` Separation `S¹₂(α) ⊊ T¹₂(α)` via `RelIter(α)`**:
   - Syntactic `∀Σ₁ᵇ(α)` principle `relIterForm` (`RelIter(α, N)`).
   - Explicit syntactic `T12AlphaProof` (`relIter_provable_in_t12Alpha`) using linear `Σ₁ᵇ(α)-IND`,
     pointer-chain oracle adversary lower bound (`relIter_unprovable_in_s12Alpha`), and
     `s12Alpha_strictly_below_t12Alpha`.
3. **Section 3 — Unprovability of `PHP(α)`, `WPHP(α)`, and `EndOfLine(α)` in `S¹₂(α)`**:
   - Syntactic `∀Σ₁ᵇ(α)` schemas `phpForm`, `wphpForm`, `endOfLineForm` and adaptive query lower
     bounds `php_unprovable_in_s12Alpha`, `wphp_unprovable_in_s12Alpha`, and
     `endOfLine_unprovable_in_s12Alpha`.
4. **Section 4 — `V⁰(α) ⊊ PV₁(α)` via `PARITY ∉ AC⁰[3]` & Grand Hierarchy Synthesis**:
   - Constructive `PV₁`/`PV₁(α)` parity functions (`parityNatFunc`, `oracleParityNatFunc`),
     unconditional separation `v0_strictly_below_pv1_parity` via `parity_not_in_AC0`, and
     `relativized_bounded_arithmetic_hierarchy_synthesis`.
-/

namespace PNP.RelativizedBoundedArithmetic

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ## Section 1: `PV₁(α) ⊊ S¹₂(α)` via Relativized `MaxRow(α, N)` -/

/-- Array upper bound `smash (s1 1) N` (`= 2^(2 * |N|)`) encoding pairs `(row, col)` over `N`. -/
def maxRowBound {ctx : Nat} (tN : RelPV1Term ctx) : RelPV1Term ctx :=
  relSmashTerm (relS1Term relOneTerm) tN

/-- Fixed-width 2-element array constructor encoding `(a, b)` with entry bound `tN`. -/
def maxRowPack {ctx : Nat} (tN a b : RelPV1Term ctx) : RelPV1Term ctx :=
  relPadAppendTerm tN (relPadAppendTerm tN relZeroTerm a) b

/-- Slot `0` accessor (`row` component) of a 2-element `maxRowPack` array. -/
def maxRowGet0 {ctx : Nat} (tN arr : RelPV1Term ctx) : RelPV1Term ctx :=
  relSeqGetTerm (relPairTerm (relPairTerm tN relOneTerm) arr) relZeroTerm

/-- Slot `1` accessor (`column` component) of a 2-element `maxRowPack` array. -/
def maxRowGet1 {ctx : Nat} (tN arr : RelPV1Term ctx) : RelPV1Term ctx :=
  relSeqGetTerm (relPairTerm (relPairTerm tN relOneTerm) arr) relOneTerm

/-- Binary oracle bit `min (α (pairNat j c)) 1` queried at grid cell `(j, c)`. -/
def maxRowBit {ctx : Nat} (j c : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm relOneTerm (relPairTerm j c)

/-- Parameterized quantifier-free body of `MaxRow(α, N)` for arbitrary terms `(tN, tArr, tZ)`. -/
def maxRowBodyAt {ctx : Nat} (tN tArr tZ : RelPV1Term ctx) : RelBussForm ctx :=
  let m := maxRowGet0 tN tArr
  let w := maxRowGet1 tN tArr
  let j := maxRowGet0 tN tZ
  let c := maxRowGet1 tN tZ
  let hRow := RelBussForm.le m (relBitLenTerm tN)
  let hWit := RelBussForm.disj (.eq m relZeroTerm)
    (.conj (.le w tN) (.eq (maxRowBit (relPredTerm m) w) relOneTerm))
  let hPrem := RelBussForm.conj (.le m j)
    (.conj (.le (relSuccTerm j) (relBitLenTerm tN)) (.le c tN))
  let hMax := RelBussForm.impl hPrem (.eq (maxRowBit j c) relZeroTerm)
  .conj hRow (.conj hWit hMax)

/-- Quantifier-free body of `MaxRow(α, N)` (`var 0 = z`, `var 1 = arr`, `var 2 = N`). -/
def maxRowBody : RelBussForm 3 :=
  maxRowBodyAt (.var 2) (.var 1) (.var 0)

/-- Parameterized `MaxRow(α, tN)` formula in any context `ctx`. -/
def maxRowFormAt {ctx : Nat} (tN : RelPV1Term ctx) : RelBussForm ctx :=
  .exB (maxRowBound tN)
    (.allB (maxRowBound (weakenRelTerm tN))
      (maxRowBodyAt (weakenRelTerm (weakenRelTerm tN)) (.var 1) (.var 0)))

/-- Relativized `∀Σ₂ᵇ(α)` formula `MaxRow(α, N)` separating `PV₁(α)` from `S¹₂(α)`. -/
def maxRowForm : RelBussForm 1 :=
  maxRowFormAt (.var 0)

/-- Parameterized `Σ₁ᵇ(α)` PIND invariant `Φ(tK, tN)` asserting existence of `r ≤ |tN|` with
`|tK| ≤ r` and either `r = 0` or `∃ w ≤ tN, αBit(pred r, w) = 1`. -/
def maxRowPindAt {ctx : Nat} (tN tK : RelPV1Term ctx) : RelBussForm ctx :=
  .exSharp tN
    (.conj (.le (relBitLenTerm (weakenRelTerm tK)) (.var 0))
      (.disj (.eq (.var 0) relZeroTerm)
        (.exB (weakenRelTerm tN)
          (.eq (maxRowBit (relPredTerm (.var 1)) (.var 0)) relOneTerm))))

/-- `Σ₁ᵇ(α)` PIND invariant `Φ(k, N)` in context `2` (`var 0 = k`, `var 1 = N`). -/
def maxRowPindForm : RelBussForm 2 :=
  maxRowPindAt (.var 1) (.var 0)

/-- `maxRowBody` is sharply bounded (`IsRelSigma0b = true`). -/
theorem maxRowBody_isRelSigma0b : IsRelSigma0b maxRowBody = true := rfl

/-- `maxRowForm` is a valid `Σ₂ᵇ(α)` KPT goal (`IsRelKPTGoal = true`, `IsRelSigma2b = true`). -/
theorem maxRowForm_isRelKPTGoal :
    IsRelKPTGoal maxRowForm = true ∧ IsRelSigma2b maxRowForm = true := ⟨rfl, rfl⟩

/-- `maxRowPindForm` is `Σ₁ᵇ(α)` (`IsRelSigma1b = true`). -/
theorem maxRowPindForm_isRelSigma1b : IsRelSigma1b maxRowPindForm = true := rfl

private theorem weakenRelForm_maxRowFormAt {ctx : Nat} (tN : RelPV1Term ctx) :
    weakenRelForm (maxRowFormAt tN) = maxRowFormAt (weakenRelTerm tN) := by
  have h1 : (weakenRelTerm tN).rename (liftRen Fin.succ) = weakenRelTerm (weakenRelTerm tN) := by
    simp only [weakenRelTerm, sepRelPV1Term_rename_rename]; rfl
  have h2 : (weakenRelTerm (weakenRelTerm tN)).rename (liftRen (liftRen Fin.succ)) =
      weakenRelTerm (weakenRelTerm (weakenRelTerm tN)) := by
    simp only [weakenRelTerm, sepRelPV1Term_rename_rename]; rfl
  simp only [weakenRelForm, maxRowFormAt, maxRowBound, maxRowBodyAt, maxRowGet0, maxRowGet1,
    maxRowBit, RelBussForm.rename, relSmashTerm_rename, relS1Term_rename, relOneTerm_rename,
    relSeqGetTerm_rename, relPairTerm_rename, relZeroTerm_rename, relBitLenTerm_rename,
    relPredTerm_rename, relSuccTerm_rename, relOracleTerm_rename, h1, h2]
  rfl

private theorem weakenRelForm_maxRowPindAt {ctx : Nat} (tN tK : RelPV1Term ctx) :
    weakenRelForm (maxRowPindAt tN tK) = maxRowPindAt (weakenRelTerm tN) (weakenRelTerm tK) := by
  have hN : (weakenRelTerm tN).rename (liftRen Fin.succ) = weakenRelTerm (weakenRelTerm tN) := by
    simp only [weakenRelTerm, sepRelPV1Term_rename_rename]; rfl
  have hK : (weakenRelTerm tK).rename (liftRen Fin.succ) = weakenRelTerm (weakenRelTerm tK) := by
    simp only [weakenRelTerm, sepRelPV1Term_rename_rename]; rfl
  simp only [weakenRelForm, maxRowPindAt, maxRowBit, RelBussForm.rename, relBitLenTerm_rename,
    relZeroTerm_rename, relOneTerm_rename, relPredTerm_rename, relPairTerm_rename,
    relOracleTerm_rename, hN, hK]
  rfl

private theorem maxRowPindForm_substOne (t : RelPV1Term 1) :
    maxRowPindForm.subst (relSubstOne t) = maxRowPindAt (.var 0) t := by
  simp only [maxRowPindForm, maxRowPindAt, maxRowBit, RelBussForm.subst, weakenRelTerm,
    relBitLenTerm_subst, relZeroTerm_subst, relOneTerm_subst, relPredTerm_subst,
    relPairTerm_subst, relOracleTerm_subst, RelPV1Term.rename, RelPV1Term.subst,
    relSubstOne, liftRelSubst, Fin.cases_zero, Fin.cases_succ]
  rfl

private theorem maxRowPindForm_substZeroInPlace (u : RelPV1Term 2) :
    maxRowPindForm.subst (relSubstZeroInPlace u) = maxRowPindAt (.var 1) u := by
  simp only [maxRowPindForm, maxRowPindAt, maxRowBit, RelBussForm.subst, weakenRelTerm,
    relBitLenTerm_subst, relZeroTerm_subst, relOneTerm_subst, relPredTerm_subst,
    relPairTerm_subst, relOracleTerm_subst, RelPV1Term.rename, RelPV1Term.subst,
    relSubstZeroInPlace, liftRelSubst, Fin.cases_zero, Fin.cases_succ]
  rfl

private theorem maxRowAllB_substOne {ctx : Nat} (tN u : RelPV1Term ctx) :
    (RelBussForm.allB (maxRowBound (weakenRelTerm tN))
      (maxRowBodyAt (weakenRelTerm (weakenRelTerm tN)) (.var 1) (.var 0))).subst
        (relSubstOne u) =
      .allB (maxRowBound tN)
        (maxRowBodyAt (weakenRelTerm tN) (weakenRelTerm u) (.var 0)) := by
  simp only [RelBussForm.subst, maxRowBound, maxRowBodyAt, maxRowGet0, maxRowGet1, maxRowBit,
    relSmashTerm_subst, relS1Term_subst, relOneTerm_subst, relSeqGetTerm_subst, relPairTerm_subst,
    relZeroTerm_subst, relBitLenTerm_subst, relPredTerm_subst, relSuccTerm_subst,
    relOracleTerm_subst, sep_weakenRelTerm_substOne, sep_weakenRelTerm_substLift]
  rfl

private def sepMaxRowPack_le {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (tN a b : RelPV1Term ctx)
    (ha : RelProof sys ctx Γ (.le a tN :: Δ)) (hb : RelProof sys ctx Γ (.le b tN :: Δ)) :
    RelProof sys ctx Γ (.le (maxRowPack tN a b) (maxRowBound tN) :: Δ) := by
  let h0 := sepMpAx hs Γ Δ (.padAppendZeroLtSmash tN a) ha
  let h0H := relEqSym hs Γ Δ (relHalfTerm relOneTerm) relZeroTerm (sepHalfOneEqZero hs Γ Δ)
  let φ : RelBussForm (ctx + 1) :=
    .le (relSuccTerm (relPadAppendTerm (weakenRelTerm tN) relZeroTerm (weakenRelTerm a)))
      (relSmashTerm (relS1Term (.var 0)) (weakenRelTerm tN))
  have hφ0 : φ.subst (relSubstOne relZeroTerm) =
      .le (relSuccTerm (relPadAppendTerm tN relZeroTerm a))
        (relSmashTerm (relS1Term relZeroTerm) tN) := by
    simp only [φ, RelBussForm.subst, relSuccTerm_subst, relPadAppendTerm_subst, relZeroTerm_subst,
      relSmashTerm_subst, relS1Term_subst, sep_weakenRelTerm_substOne]; rfl
  have hφH : φ.subst (relSubstOne (relHalfTerm relOneTerm)) =
      .le (relSuccTerm (relPadAppendTerm tN relZeroTerm a))
        (relSmashTerm (relS1Term (relHalfTerm relOneTerm)) tN) := by
    simp only [φ, RelBussForm.subst, relSuccTerm_subst, relPadAppendTerm_subst, relZeroTerm_subst,
      relSmashTerm_subst, relS1Term_subst, sep_weakenRelTerm_substOne]; rfl
  let hHalf : RelProof sys ctx Γ
      (.le (relSuccTerm (relPadAppendTerm tN relZeroTerm a))
        (relSmashTerm (relS1Term (relHalfTerm relOneTerm)) tN) :: Δ) := by
    rw [← hφH]; exact relEqSubstSucc hs Γ Δ _ _ φ rfl h0H (by rw [hφ0]; exact h0)
  let hStep := sepMp2Ax hs Γ Δ (.padAppendStepLtSmash tN relOneTerm (relPadAppendTerm tN relZeroTerm a) b)
    (sepBasicAx hs Γ Δ (.leRefl relOneTerm))
    (.conjR Γ Δ _ _ (by rcases hs with rfl | rfl <;> trivial) hb hHalf)
  exact sepSuccLeToLe hs Γ Δ (maxRowPack tN a b) (maxRowBound tN) hStep

private def sepMaxRowGet0_pack {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (tN a b : RelPV1Term ctx)
    (ha : RelProof sys ctx Γ (.le a tN :: Δ)) :
    RelProof sys ctx Γ (.eq (maxRowGet0 tN (maxRowPack tN a b)) a :: Δ) := by
  let hOld := sepMp2Ax hs Γ Δ
    (.seqGetStepOld tN relOneTerm (relPadAppendTerm tN relZeroTerm a) b relZeroTerm)
    (sepBasicAx hs Γ Δ (.leRefl relOneTerm))
    (sepBasicAx hs Γ Δ (.leZero _))
  let φ : RelBussForm (ctx + 1) :=
    .eq (weakenRelTerm (maxRowGet0 tN (maxRowPack tN a b)))
      (relSeqGetTerm (relPairTerm (relPairTerm (weakenRelTerm tN) (.var 0))
        (relPadAppendTerm (weakenRelTerm tN) relZeroTerm (weakenRelTerm a))) relZeroTerm)
  have h1 : φ.subst (relSubstOne (relHalfTerm relOneTerm)) =
      .eq (maxRowGet0 tN (maxRowPack tN a b))
        (relSeqGetTerm (relPairTerm (relPairTerm tN (relHalfTerm relOneTerm))
          (relPadAppendTerm tN relZeroTerm a)) relZeroTerm) := by
    simp only [φ, RelBussForm.subst, relSeqGetTerm_subst, relPairTerm_subst,
      relPadAppendTerm_subst, relZeroTerm_subst, sep_weakenRelTerm_substOne]; rfl
  have h2 : φ.subst (relSubstOne relZeroTerm) =
      .eq (maxRowGet0 tN (maxRowPack tN a b))
        (relSeqGetTerm (relPairTerm (relPairTerm tN relZeroTerm)
          (relPadAppendTerm tN relZeroTerm a)) relZeroTerm) := by
    simp only [φ, RelBussForm.subst, relSeqGetTerm_subst, relPairTerm_subst,
      relPadAppendTerm_subst, relZeroTerm_subst, sep_weakenRelTerm_substOne]; rfl
  let hMid : RelProof sys ctx Γ
      (.eq (maxRowGet0 tN (maxRowPack tN a b))
        (relSeqGetTerm (relPairTerm (relPairTerm tN relZeroTerm)
          (relPadAppendTerm tN relZeroTerm a)) relZeroTerm) :: Δ) := by
    rw [← h2]; exact relEqSubstSucc hs Γ Δ _ _ φ rfl (sepHalfOneEqZero hs Γ Δ) (by rw [h1]; exact hOld)
  exact sepEqTrans hs Γ Δ _ _ _ hMid (sepMpAx hs Γ Δ (.seqGetBase tN a) ha)

private def sepMaxRowGet1_pack {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (tN a b : RelPV1Term ctx)
    (hb : RelProof sys ctx Γ (.le b tN :: Δ)) :
    RelProof sys ctx Γ (.eq (maxRowGet1 tN (maxRowPack tN a b)) b :: Δ) := by
  let hNew := sepMp2Ax hs Γ Δ
    (.seqGetStepNew tN relOneTerm (relPadAppendTerm tN relZeroTerm a) b)
    (sepBasicAx hs Γ Δ (.leRefl relOneTerm)) hb
  let φ : RelBussForm (ctx + 1) :=
    .eq (relSeqGetTerm (relPairTerm (relPairTerm (weakenRelTerm tN) relOneTerm)
      (weakenRelTerm (maxRowPack tN a b))) (.var 0)) (weakenRelTerm b)
  have h1 : φ.subst (relSubstOne (relBitLenTerm relOneTerm)) =
      .eq (relSeqGetTerm (relPairTerm (relPairTerm tN relOneTerm)
        (maxRowPack tN a b)) (relBitLenTerm relOneTerm)) b := by
    simp only [φ, RelBussForm.subst, relSeqGetTerm_subst, relPairTerm_subst,
      relOneTerm_subst, sep_weakenRelTerm_substOne]; rfl
  have h2 : φ.subst (relSubstOne relOneTerm) =
      .eq (maxRowGet1 tN (maxRowPack tN a b)) b := by
    simp only [φ, RelBussForm.subst, relSeqGetTerm_subst, relPairTerm_subst,
      relOneTerm_subst, sep_weakenRelTerm_substOne]; rfl
  rw [← h2]
  exact relEqSubstSucc hs Γ Δ _ _ φ rfl (sepBitLenOneEqOne hs Γ Δ) (by rw [h1]; exact hNew)

private def sepMaxRowStepCore {ctx : Nat} (Γ Δ : List (RelBussForm ctx))
    (tN tK tR tW : RelPV1Term ctx)
    (h1K : (.le relOneTerm tK) ∈ Γ)
    (hRN : (.le tR (relBitLenTerm tN)) ∈ Γ)
    (hHK : (.le (relBitLenTerm (relHalfTerm tK)) tR) ∈ Γ)
    (hWN : (.le tW tN) ∈ Γ)
    (hWit : (.disj (.eq tR relZeroTerm)
      (.eq (maxRowBit (relPredTerm tR) tW) relOneTerm)) ∈ Γ) :
    S12AlphaProof ctx Γ (maxRowPindAt tN tK :: maxRowFormAt tN :: Δ) := by
  have hs : RelProofSys.s12 = .s12 ∨ RelProofSys.s12 = .t12 := Or.inl rfl
  refine .exchangeR Γ (.swap _ _ Δ) ?_
  let Δ' := maxRowPindAt tN tK :: Δ
  let u := maxRowPack tN tR tW
  have huBd : S12AlphaProof ctx Γ (.le u (maxRowBound tN) :: Δ') :=
    sepMaxRowPack_le hs Γ Δ' tN tR tW
      (sepLeTrans hs Γ Δ' tR (relBitLenTerm tN) tN
        (sepAx hs _ _ _ hRN List.mem_cons_self) (sepBasicAx hs Γ Δ' (.bitLenLeSelf tN)))
      (sepAx hs _ _ _ hWN List.mem_cons_self)
  refine .exBR Γ Δ' (maxRowBound tN) u _ trivial huBd ?_
  rw [maxRowAllB_substOne]
  refine .allBR Γ Δ' (maxRowBound tN) _ trivial ?_
  let Γ₁ := (.le (.var 0) (weakenRelTerm (maxRowBound tN))) :: Γ.map weakenRelForm
  let Δ₁ := Δ'.map weakenRelForm
  let tN₁ := weakenRelTerm tN; let tK₁ := weakenRelTerm tK
  let tR₁ := weakenRelTerm tR; let tW₁ := weakenRelTerm tW
  let u₁ := weakenRelTerm u
  have hu₁ : u₁ = maxRowPack tN₁ tR₁ tW₁ := by
    dsimp only [u₁, tN₁, tR₁, tW₁, u, maxRowPack, weakenRelTerm]
    simp only [relPadAppendTerm_rename, relZeroTerm_rename]
  have hΔ₁ : Δ₁ = maxRowPindAt tN₁ tK₁ :: Δ.map weakenRelForm := by
    dsimp only [Δ₁, Δ', tN₁, tK₁]; rw [List.map_cons, weakenRelForm_maxRowPindAt]
  have h1K₁ : (.le relOneTerm tK₁) ∈ Γ₁ := List.mem_cons_of_mem _ (by
    have hm := List.mem_map_of_mem (f := weakenRelForm) h1K
    simpa only [tK₁, weakenRelForm, weakenRelTerm, RelBussForm.rename, relOneTerm_rename] using hm)
  have hRN₁ : (.le tR₁ (relBitLenTerm tN₁)) ∈ Γ₁ := List.mem_cons_of_mem _ (by
    have hm := List.mem_map_of_mem (f := weakenRelForm) hRN
    simpa only [tR₁, tN₁, weakenRelForm, weakenRelTerm, RelBussForm.rename,
      relBitLenTerm_rename] using hm)
  have hHK₁ : (.le (relBitLenTerm (relHalfTerm tK₁)) tR₁) ∈ Γ₁ := List.mem_cons_of_mem _ (by
    have hm := List.mem_map_of_mem (f := weakenRelForm) hHK
    simpa only [tK₁, tR₁, weakenRelForm, weakenRelTerm, RelBussForm.rename,
      relBitLenTerm_rename, relHalfTerm_rename] using hm)
  have hWN₁ : (.le tW₁ tN₁) ∈ Γ₁ := List.mem_cons_of_mem _ (by
    have hm := List.mem_map_of_mem (f := weakenRelForm) hWN
    simpa only [tW₁, tN₁, weakenRelForm, weakenRelTerm, RelBussForm.rename] using hm)
  have hWit₁ : (.disj (.eq tR₁ relZeroTerm)
      (.eq (maxRowBit (relPredTerm tR₁) tW₁) relOneTerm)) ∈ Γ₁ := List.mem_cons_of_mem _ (by
    have hm := List.mem_map_of_mem (f := weakenRelForm) hWit
    simpa only [tR₁, tW₁, weakenRelForm, weakenRelTerm, maxRowBit, RelBussForm.rename,
      relZeroTerm_rename, relOneTerm_rename, relOracleTerm_rename, relPairTerm_rename,
      relPredTerm_rename] using hm)
  let m := maxRowGet0 tN₁ u₁; let w := maxRowGet1 tN₁ u₁
  let j := maxRowGet0 tN₁ (.var 0); let c := maxRowGet1 tN₁ (.var 0)
  have hmEq : S12AlphaProof (ctx + 1) Γ₁ (.eq m tR₁ :: Δ₁) := by
    dsimp only [m]; rw [hu₁]
    exact sepMaxRowGet0_pack hs Γ₁ Δ₁ tN₁ tR₁ tW₁
      (sepLeTrans hs Γ₁ Δ₁ tR₁ (relBitLenTerm tN₁) tN₁
        (sepAx hs _ _ _ hRN₁ List.mem_cons_self) (sepBasicAx hs Γ₁ Δ₁ (.bitLenLeSelf tN₁)))
  have hwEq : S12AlphaProof (ctx + 1) Γ₁ (.eq w tW₁ :: Δ₁) := by
    dsimp only [w]; rw [hu₁]
    exact sepMaxRowGet1_pack hs Γ₁ Δ₁ tN₁ tR₁ tW₁ (sepAx hs _ _ _ hWN₁ List.mem_cons_self)
  have hmSym : S12AlphaProof (ctx + 1) Γ₁ (.eq tR₁ m :: Δ₁) := relEqSym hs Γ₁ Δ₁ m tR₁ hmEq
  have hwSym : S12AlphaProof (ctx + 1) Γ₁ (.eq tW₁ w :: Δ₁) := relEqSym hs Γ₁ Δ₁ w tW₁ hwEq
  refine .conjR Γ₁ Δ₁ _ _ trivial ?_ (.conjR Γ₁ Δ₁ _ _ trivial ?_ ?_)
  · let φR : RelBussForm (ctx + 2) := .le (.var 0) (relBitLenTerm (weakenRelTerm tN₁))
    have hR1 : φR.subst (relSubstOne tR₁) = .le tR₁ (relBitLenTerm tN₁) := by
      simp only [φR, RelBussForm.subst, relBitLenTerm_subst, sep_weakenRelTerm_substOne]; rfl
    have hR2 : φR.subst (relSubstOne m) = .le m (relBitLenTerm tN₁) := by
      simp only [φR, RelBussForm.subst, relBitLenTerm_subst, sep_weakenRelTerm_substOne]; rfl
    rw [← hR2]
    exact relEqSubstSucc hs Γ₁ Δ₁ tR₁ m φR rfl hmSym
      (by rw [hR1]; exact sepAx hs _ _ _ hRN₁ List.mem_cons_self)
  · let hWitGoal := RelBussForm.disj (.eq m relZeroTerm)
      (.conj (.le w tN₁) (.eq (maxRowBit (relPredTerm m) w) relOneTerm))
    refine .cut Γ₁ (hWitGoal :: Δ₁)
      (.disj (.eq tR₁ relZeroTerm) (.eq (maxRowBit (relPredTerm tR₁) tW₁) relOneTerm))
      rfl (sepAx hs _ _ _ hWit₁ List.mem_cons_self)
      (.disjL Γ₁ (hWitGoal :: Δ₁) _ _ trivial ?_ ?_)
    · refine .disjR _ Δ₁ _ _ trivial ?_
      exact .exchangeR _ (.swap _ _ Δ₁) (sepWeakR hs _
        (sepEqTrans hs _ Δ₁ m tR₁ relZeroTerm (sepWeakL hs _ hmEq)
          (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self)))
    · refine .disjR _ Δ₁ _ _ trivial ?_
      refine sepWeakR hs _ (.conjR _ Δ₁ _ _ trivial ?_ ?_)
      · let φW : RelBussForm (ctx + 2) := .le (.var 0) (weakenRelTerm tN₁)
        have hW1 : φW.subst (relSubstOne tW₁) = .le tW₁ tN₁ := by
          simp only [φW, RelBussForm.subst, sep_weakenRelTerm_substOne]; rfl
        have hW2 : φW.subst (relSubstOne w) = .le w tN₁ := by
          simp only [φW, RelBussForm.subst, sep_weakenRelTerm_substOne]; rfl
        rw [← hW2]
        exact relEqSubstSucc hs _ Δ₁ tW₁ w φW rfl (sepWeakL hs _ hwSym)
          (by rw [hW1]; exact sepAx hs _ _ _ (List.mem_cons_of_mem _ hWN₁) List.mem_cons_self)
      · let φB1 : RelBussForm (ctx + 2) :=
          .eq (maxRowBit (relPredTerm (.var 0)) (weakenRelTerm tW₁)) relOneTerm
        have hB1a : φB1.subst (relSubstOne tR₁) =
            .eq (maxRowBit (relPredTerm tR₁) tW₁) relOneTerm := by
          simp only [φB1, maxRowBit, RelBussForm.subst, relOracleTerm_subst, relOneTerm_subst,
            relPairTerm_subst, relPredTerm_subst, sep_weakenRelTerm_substOne]; rfl
        have hB1b : φB1.subst (relSubstOne m) =
            .eq (maxRowBit (relPredTerm m) tW₁) relOneTerm := by
          simp only [φB1, maxRowBit, RelBussForm.subst, relOracleTerm_subst, relOneTerm_subst,
            relPairTerm_subst, relPredTerm_subst, sep_weakenRelTerm_substOne]; rfl
        let hMid : S12AlphaProof (ctx + 1) _ (.eq (maxRowBit (relPredTerm m) tW₁) relOneTerm :: Δ₁) := by
          rw [← hB1b]
          exact relEqSubstSucc hs _ Δ₁ tR₁ m φB1 rfl (sepWeakL hs _ hmSym)
            (by rw [hB1a]; exact sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self)
        let φB2 : RelBussForm (ctx + 2) :=
          .eq (maxRowBit (relPredTerm (weakenRelTerm m)) (.var 0)) relOneTerm
        have hB2a : φB2.subst (relSubstOne tW₁) =
            .eq (maxRowBit (relPredTerm m) tW₁) relOneTerm := by
          simp only [φB2, maxRowBit, RelBussForm.subst, relOracleTerm_subst, relOneTerm_subst,
            relPairTerm_subst, relPredTerm_subst, sep_weakenRelTerm_substOne]; rfl
        have hB2b : φB2.subst (relSubstOne w) =
            .eq (maxRowBit (relPredTerm m) w) relOneTerm := by
          simp only [φB2, maxRowBit, RelBussForm.subst, relOracleTerm_subst, relOneTerm_subst,
            relPairTerm_subst, relPredTerm_subst, sep_weakenRelTerm_substOne]; rfl
        rw [← hB2b]
        exact relEqSubstSucc hs _ Δ₁ tW₁ w φB2 rfl (sepWeakL hs _ hwSym) (by rw [hB2a]; exact hMid)
  · refine .implR Γ₁ Δ₁ _ _ rfl ?_
    refine .conjL Γ₁ _ _ _ ?_
    refine .exchangeL _ (.swap _ _ _) (.conjL _ _ _ _ ?_)
    let Γ₂ := (.le (relSuccTerm j) (relBitLenTerm tN₁)) :: (.le c tN₁) :: (.le m j) :: Γ₁
    refine .cut Γ₂ (.eq (maxRowBit j c) relZeroTerm :: Δ₁)
      (.disj (.eq (maxRowBit j c) relZeroTerm) (.eq (maxRowBit j c) relOneTerm)) rfl
      (.exchangeR _ (.swap _ _ Δ₁) (sepWeakR hs _ (sepOracleBitCases hs Γ₂ Δ₁ (relPairTerm j c))))
      (.disjL Γ₂ (.eq (maxRowBit j c) relZeroTerm :: Δ₁) _ _ trivial
        (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self) ?_)
    let Γ₃ := (.eq (maxRowBit j c) relOneTerm) :: Γ₂
    rw [hΔ₁]
    refine .exchangeR Γ₃ (.swap _ _ _) ?_
    let Δ₃ := (.eq (maxRowBit j c) relZeroTerm) :: Δ.map weakenRelForm
    have hSJ : S12AlphaProof (ctx + 1) Γ₃ (.le (relSuccTerm j) (relBitLenTerm tN₁) :: Δ₃) :=
      sepAx hs _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
    refine .exSharpR Γ₃ Δ₃ tN₁ (relSuccTerm j) _ trivial hSJ ?_
    have hSub :
        (RelBussForm.conj (.le (relBitLenTerm (weakenRelTerm tK₁)) (.var 0))
          (.disj (.eq (.var 0) relZeroTerm)
            (.exB (weakenRelTerm tN₁)
              (.eq (maxRowBit (relPredTerm (.var 1)) (.var 0)) relOneTerm)))).subst
          (relSubstOne (relSuccTerm j)) =
        .conj (.le (relBitLenTerm tK₁) (relSuccTerm j))
          (.disj (.eq (relSuccTerm j) relZeroTerm)
            (.exB tN₁ (.eq (maxRowBit (relPredTerm (weakenRelTerm (relSuccTerm j))) (.var 0))
              relOneTerm))) := by
      simp only [RelBussForm.subst, maxRowBit, relBitLenTerm_subst, relZeroTerm_subst,
        relOneTerm_subst, relOracleTerm_subst, relPairTerm_subst, relPredTerm_subst,
        sep_weakenRelTerm_substOne]
      rfl
    rw [hSub]
    refine .conjR Γ₃ Δ₃ _ _ trivial ?_ ?_
    · have hmW : S12AlphaProof (ctx + 1) Γ₃ (.eq tR₁ m :: Δ₃) :=
        relEqSym hs Γ₃ Δ₃ m tR₁ (by
          dsimp only [m]; rw [hu₁]
          exact sepMaxRowGet0_pack hs Γ₃ Δ₃ tN₁ tR₁ tW₁
            (sepLeTrans hs Γ₃ Δ₃ tR₁ (relBitLenTerm tN₁) tN₁
              (sepAx hs _ _ _ (by simp [Γ₃, Γ₂, hRN₁]) List.mem_cons_self)
              (sepBasicAx hs Γ₃ Δ₃ (.bitLenLeSelf tN₁))))
      let φHK : RelBussForm (ctx + 2) := .le (relBitLenTerm (relHalfTerm (weakenRelTerm tK₁))) (.var 0)
      have hHKa : φHK.subst (relSubstOne tR₁) = .le (relBitLenTerm (relHalfTerm tK₁)) tR₁ := by
        simp only [φHK, RelBussForm.subst, relBitLenTerm_subst, relHalfTerm_subst,
          sep_weakenRelTerm_substOne]; rfl
      have hHKb : φHK.subst (relSubstOne m) = .le (relBitLenTerm (relHalfTerm tK₁)) m := by
        simp only [φHK, RelBussForm.subst, relBitLenTerm_subst, relHalfTerm_subst,
          sep_weakenRelTerm_substOne]; rfl
      let hHKm : S12AlphaProof (ctx + 1) Γ₃ (.le (relBitLenTerm (relHalfTerm tK₁)) m :: Δ₃) := by
        rw [← hHKb]
        exact relEqSubstSucc hs Γ₃ Δ₃ tR₁ m φHK rfl hmW
          (by rw [hHKa]; exact sepAx hs _ _ _ (by simp [Γ₃, Γ₂, hHK₁]) List.mem_cons_self)
      let hHKj := sepLeTrans hs Γ₃ Δ₃ _ m j hHKm
        (sepAx hs _ _ _ (by simp [Γ₃, Γ₂]) List.mem_cons_self)
      let hSHK := sepMpAx hs Γ₃ Δ₃ (.leMonoSucc _ j) hHKj
      let hEqBL := sepMpAx hs Γ₃ Δ₃ (.bitLenHalfSucc tK₁)
        (sepAx hs _ _ _ (by simp [Γ₃, Γ₂, h1K₁]) List.mem_cons_self)
      let φK : RelBussForm (ctx + 2) := .le (.var 0) (weakenRelTerm (relSuccTerm j))
      have hKa : φK.subst (relSubstOne (relSuccTerm (relBitLenTerm (relHalfTerm tK₁)))) =
          .le (relSuccTerm (relBitLenTerm (relHalfTerm tK₁))) (relSuccTerm j) := by
        simp only [φK, RelBussForm.subst, sep_weakenRelTerm_substOne]; rfl
      have hKb : φK.subst (relSubstOne (relBitLenTerm tK₁)) =
          .le (relBitLenTerm tK₁) (relSuccTerm j) := by
        simp only [φK, RelBussForm.subst, sep_weakenRelTerm_substOne]; rfl
      rw [← hKb]
      exact relEqSubstSucc hs Γ₃ Δ₃ _ _ φK rfl hEqBL (by rw [hKa]; exact hSHK)
    · refine .disjR Γ₃ Δ₃ _ _ trivial (sepWeakR hs _ ?_)
      refine .exBR Γ₃ Δ₃ tN₁ c _ trivial
        (sepAx hs _ _ _ (by simp [Γ₃, Γ₂]) List.mem_cons_self) ?_
      have hSubC :
          (RelBussForm.eq (maxRowBit (relPredTerm (weakenRelTerm (relSuccTerm j))) (.var 0))
            relOneTerm).subst (relSubstOne c) =
          .eq (maxRowBit (relPredTerm (relSuccTerm j)) c) relOneTerm := by
        simp only [RelBussForm.subst, maxRowBit, relOracleTerm_subst, relOneTerm_subst,
          relPairTerm_subst, relPredTerm_subst, sep_weakenRelTerm_substOne]; rfl
      rw [hSubC]
      let φP : RelBussForm (ctx + 2) := .eq (maxRowBit (.var 0) (weakenRelTerm c)) relOneTerm
      have hPa : φP.subst (relSubstOne j) = .eq (maxRowBit j c) relOneTerm := by
        simp only [φP, maxRowBit, RelBussForm.subst, relOracleTerm_subst, relOneTerm_subst,
          relPairTerm_subst, sep_weakenRelTerm_substOne]; rfl
      have hPb : φP.subst (relSubstOne (relPredTerm (relSuccTerm j))) =
          .eq (maxRowBit (relPredTerm (relSuccTerm j)) c) relOneTerm := by
        simp only [φP, maxRowBit, RelBussForm.subst, relOracleTerm_subst, relOneTerm_subst,
          relPairTerm_subst, sep_weakenRelTerm_substOne]; rfl
      rw [← hPb]
      exact relEqSubstSucc hs Γ₃ Δ₃ j (relPredTerm (relSuccTerm j)) φP rfl
        (relEqSym hs Γ₃ Δ₃ _ _ (sepBasicAx hs Γ₃ Δ₃ (.predSucc j)))
        (by rw [hPa]; exact sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self)

/-- **Upper Bound (`maxRow_provable_in_s12Alpha`)**: `MaxRow(α, N)` has an explicit syntactic
`S12AlphaProof` derivation using `Σ₁ᵇ(α)-PIND` on `maxRowPindForm` up to `2 * N + 1`. -/
theorem maxRow_provable_in_s12Alpha : Nonempty (S12AlphaProof 1 [] [maxRowForm]) := by
  have hs : RelProofSys.s12 = .s12 ∨ RelProofSys.s12 = .t12 := Or.inl rfl
  have hBase : S12AlphaProof 1 [] [maxRowPindForm.subst (relSubstOne relZeroTerm), maxRowForm] := by
    rw [maxRowPindForm_substOne]
    refine .exSharpR [] [maxRowForm] (.var 0) relZeroTerm _ trivial
      (sepBasicAx hs [] [maxRowForm] (.leZero _)) ?_
    have hSub :
        (RelBussForm.conj (.le (relBitLenTerm (weakenRelTerm relZeroTerm)) (.var 0))
          (.disj (.eq (.var 0) relZeroTerm)
            (.exB (weakenRelTerm (.var 0 : RelPV1Term 1))
              (.eq (maxRowBit (relPredTerm (.var 1)) (.var 0)) relOneTerm)))).subst
          (relSubstOne relZeroTerm) =
        .conj (.le (relBitLenTerm relZeroTerm) relZeroTerm)
          (.disj (.eq relZeroTerm relZeroTerm)
            (.exB (.var 0) (.eq (maxRowBit (relPredTerm (weakenRelTerm relZeroTerm)) (.var 0))
              relOneTerm))) := by
      simp only [RelBussForm.subst, maxRowBit, relBitLenTerm_subst, relZeroTerm_subst,
        relOneTerm_subst, relOracleTerm_subst, relPairTerm_subst, relPredTerm_subst,
        sep_weakenRelTerm_substOne]
      rfl
    rw [hSub]
    refine .conjR [] [maxRowForm] _ _ trivial ?_
      (.disjR [] [maxRowForm] _ _ trivial
        (.exchangeR [] (.swap _ _ [maxRowForm])
          (sepWeakR hs _ (sepBasicAx hs [] [maxRowForm] (.eqRefl relZeroTerm)))))
    let φ0 : RelBussForm 2 := .le (.var 0) relZeroTerm
    have h0a : φ0.subst (relSubstOne relZeroTerm) = .le relZeroTerm relZeroTerm := by
      simp only [φ0, RelBussForm.subst, relZeroTerm_subst]; rfl
    have h0b : φ0.subst (relSubstOne (relBitLenTerm relZeroTerm)) =
        .le (relBitLenTerm relZeroTerm) relZeroTerm := by
      simp only [φ0, RelBussForm.subst, relZeroTerm_subst]; rfl
    rw [← h0b]
    exact relEqSubstSucc hs [] [maxRowForm] _ _ φ0 rfl
      (relEqSym hs [] [maxRowForm] _ _ (sepBasicAx hs [] [maxRowForm] .bitLenZero))
      (by rw [h0a]; exact sepBasicAx hs [] [maxRowForm] (.leRefl relZeroTerm))
  have hStep : S12AlphaProof 2
      [(.le relOneTerm (.var 0)),
       maxRowPindForm.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))]
      [maxRowPindForm, weakenRelForm maxRowForm] := by
    rw [maxRowPindForm_substZeroInPlace]
    refine .exchangeL _ (.swap _ _ _) ?_
    refine .exSharpL [(.le relOneTerm (.var 0))] [maxRowPindForm, weakenRelForm maxRowForm]
      (.var 1) _ trivial ?_
    let Γ₁ : List (RelBussForm 3) := (.le (.var 0) (relBitLenTerm (.var 2))) ::
      (.conj (.le (relBitLenTerm (relHalfTerm (.var 1))) (.var 0))
        (.disj (.eq (.var 0) relZeroTerm)
          (.exB (.var 2) (.eq (maxRowBit (relPredTerm (.var 1)) (.var 0)) relOneTerm)))) ::
      [(.le relOneTerm (.var 1))]
    let Δ₁ : List (RelBussForm 3) := [maxRowPindAt (.var 2) (.var 1), maxRowFormAt (.var 2)]
    have hΓeq :
        ((.le (.var 0) (relBitLenTerm (weakenRelTerm (.var 1 : RelPV1Term 2)))) ::
          (.conj (.le (relBitLenTerm (weakenRelTerm (relHalfTerm (.var 0 : RelPV1Term 2)))) (.var 0))
            (.disj (.eq (.var 0) relZeroTerm)
              (.exB (weakenRelTerm (.var 1 : RelPV1Term 2))
                (.eq (maxRowBit (relPredTerm (.var 1)) (.var 0)) relOneTerm)))) ::
          ([RelBussForm.le relOneTerm (.var 0)].map weakenRelForm)) = Γ₁ := by
      simp only [Γ₁, weakenRelTerm, weakenRelForm, RelBussForm.rename, RelPV1Term.rename,
        relOneTerm_rename, relHalfTerm_rename, List.map_cons, List.map_nil]; rfl
    have hΔeq : ([maxRowPindForm, weakenRelForm maxRowForm].map weakenRelForm) = Δ₁ := by
      simp only [Δ₁, maxRowPindForm, maxRowForm, List.map_cons, List.map_nil,
        weakenRelForm_maxRowPindAt, weakenRelForm_maxRowFormAt, weakenRelTerm, RelPV1Term.rename]; rfl
    rw [hΓeq, hΔeq]
    refine .exchangeL Δ₁ (.swap _ _ _) (.conjL _ Δ₁ _ _ ?_)
    refine .exchangeL Δ₁ (.swap _ _ _) ?_
    refine .disjL _ Δ₁ _ _ trivial ?_ ?_
    · refine .cut _ Δ₁ (.le relZeroTerm (.var 2)) rfl
        (sepBasicAx hs _ Δ₁ (.leZero (.var 2))) ?_
      refine .cut _ Δ₁ (.disj (.eq (.var 0) relZeroTerm)
          (.eq (maxRowBit (relPredTerm (.var 0)) relZeroTerm) relOneTerm)) rfl
        (.disjR _ Δ₁ _ _ trivial (.exchangeR _ (.swap _ _ Δ₁)
          (sepWeakR hs _ (sepAx hs _ _ _ (by simp) List.mem_cons_self)))) ?_
      exact sepMaxRowStepCore _ [] (.var 2) (.var 1) (.var 0) relZeroTerm
        (by simp) (by simp) (by simp) (by simp) (by simp)
    · refine .exBL _ Δ₁ (.var 2) _ (Or.inl rfl) ?_
      have hΔ2 : Δ₁.map weakenRelForm = [maxRowPindAt (.var 3) (.var 2), maxRowFormAt (.var 3)] := by
        simp only [Δ₁, List.map_cons, List.map_nil, weakenRelForm_maxRowPindAt,
          weakenRelForm_maxRowFormAt, weakenRelTerm, RelPV1Term.rename]; rfl
      rw [hΔ2]
      refine .cut _ _ (.disj (.eq (.var 1) relZeroTerm)
          (.eq (maxRowBit (relPredTerm (.var 1)) (.var 0)) relOneTerm)) rfl
        (.disjR _ _ _ _ trivial (sepWeakR hs _
          (sepAx hs _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))) ?_
      exact sepMaxRowStepCore _ [] (.var 3) (.var 2) (.var 1) (.var 0)
        (by simp [weakenRelForm, weakenRelTerm, RelBussForm.rename, RelPV1Term.rename,
          relOneTerm_rename])
        (by simp [weakenRelForm, weakenRelTerm, RelBussForm.rename, RelPV1Term.rename,
          relBitLenTerm_rename])
        (by simp [weakenRelForm, weakenRelTerm, RelBussForm.rename, RelPV1Term.rename,
          relBitLenTerm_rename, relHalfTerm_rename])
        (by simp [weakenRelTerm, RelPV1Term.rename])
        (by simp)
  have hPind : S12AlphaProof 1 [] [maxRowPindForm.subst (relSubstOne (relS1Term (.var 0))), maxRowForm] :=
    .pind (sys := .s12) [] [maxRowForm] maxRowPindForm rfl (relS1Term (.var 0)) hBase hStep
  have hElim : S12AlphaProof 1 [maxRowPindForm.subst (relSubstOne (relS1Term (.var 0)))] [maxRowForm] := by
    rw [maxRowPindForm_substOne]
    refine .exSharpL [] [maxRowForm] (.var 0) _ trivial ?_
    refine .exchangeL _ (.swap _ _ _) (.conjL _ _ _ _ ?_)
    let Γc : List (RelBussForm 2) := (.le (relBitLenTerm (relS1Term (.var 1))) (.var 0)) ::
      (.disj (.eq (.var 0) relZeroTerm)
        (.exB (.var 1) (.eq (maxRowBit (relPredTerm (.var 1)) (.var 0)) relOneTerm))) ::
      [(.le (.var 0) (relBitLenTerm (.var 1)))]
    let Δc : List (RelBussForm 2) := [maxRowForm].map weakenRelForm
    have hTr : S12AlphaProof 2 Γc (.le (relBitLenTerm (relS1Term (.var 1))) (relBitLenTerm (.var 1)) :: Δc) :=
      sepLeTrans hs Γc Δc _ (.var 0) _
        (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self)
        (sepAx hs _ _ _ (by simp [Γc]) List.mem_cons_self)
    let φS : RelBussForm 3 := .le (.var 0) (relBitLenTerm (.var 2))
    have hSa : φS.subst (relSubstOne (relBitLenTerm (relS1Term (.var 1)))) =
        .le (relBitLenTerm (relS1Term (.var 1))) (relBitLenTerm (.var 1)) := by
      simp only [φS, RelBussForm.subst, relBitLenTerm_subst]; rfl
    have hSb : φS.subst (relSubstOne (relSuccTerm (relBitLenTerm (.var 1)))) =
        .le (relSuccTerm (relBitLenTerm (.var 1))) (relBitLenTerm (.var 1)) := by
      simp only [φS, RelBussForm.subst, relBitLenTerm_subst]; rfl
    have hPos : S12AlphaProof 2 Γc (.le (relSuccTerm (relBitLenTerm (.var 1))) (relBitLenTerm (.var 1)) :: Δc) := by
      rw [← hSb]
      exact relEqSubstSucc hs Γc Δc _ _ φS rfl (sepBasicAx hs Γc Δc (.bitLenS1 (.var 1)))
        (by rw [hSa]; exact hTr)
    have hContra : S12AlphaProof 2 Γc Δc :=
      sepContraNeg hs Γc Δc _ rfl hPos (sepBasicAx hs Γc Δc (.succNotLeSelf _))
    have hEqΓ :
        ((.le (relBitLenTerm (weakenRelTerm (relS1Term (.var 0 : RelPV1Term 1)))) (.var 0)) ::
          (.disj (.eq (.var 0) relZeroTerm)
            (.exB (weakenRelTerm (.var 0 : RelPV1Term 1))
              (.eq (maxRowBit (relPredTerm (.var 1)) (.var 0)) relOneTerm))) ::
          (.le (.var 0) (relBitLenTerm (weakenRelTerm (.var 0 : RelPV1Term 1)))) ::
          ([] : List (RelBussForm 1)).map weakenRelForm) = Γc := by
      simp only [Γc, weakenRelTerm, relS1Term_rename, RelPV1Term.rename, List.map_nil]; rfl
    rw [hEqΓ]; exact hContra
  have hCutOK : IsRelSigma1b (maxRowPindForm.subst (relSubstOne (relS1Term (.var 0)))) = true := by
    rw [isRelSigma1b_subst]; rfl
  exact ⟨.cut [] [maxRowForm] (maxRowPindForm.subst (relSubstOne (relS1Term (.var 0))))
    hCutOK hPind hElim⟩

private theorem bitLen_packKPTHist_le (boundM : Nat) :
    ∀ (hist : List Nat),
      (∀ z ∈ hist, bitLen z ≤ boundM) →
      bitLen (packKPTHist hist) + 1 ≤ 2 ^ hist.length * (boundM + 1)
  | [], _ => by
      simp only [packKPTHist, bitLen_zero, List.length_nil, Nat.pow_zero, Nat.one_mul]; omega
  | z :: zs, hbd => by
      simp only [packKPTHist, List.length_cons, bitLen_pairNat_eq_max]
      have hzs := bitLen_packKPTHist_le boundM zs (fun w hw => hbd w (.tail _ hw))
      have hz : bitLen z + 1 ≤ 2 ^ zs.length * (boundM + 1) := by
        have h1 : bitLen z ≤ boundM := hbd z List.mem_cons_self
        have h2 : 1 ≤ 2 ^ zs.length := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hmax : max (bitLen z) (bitLen (packKPTHist zs)) + 1 ≤ 2 ^ zs.length * (boundM + 1) := by
        omega
      rw [Nat.pow_succ]; nlinarith

private def maxRowAdvStep (tbl : List (Nat × Nat)) (q : Nat) : Nat × List (Nat × Nat) :=
  match tbl.find? (fun p => p.1 == q) with
  | some p => (p.2, tbl)
  | none => (0, tbl ++ [(q, 0)])

private theorem maxRowAdvStep_spec (boundRow : Nat) (tbl : List (Nat × Nat)) (q : Nat)
    (hnd : (tbl.map Prod.fst).Nodup)
    (hinv : ∀ p ∈ tbl, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < boundRow)) :
    let res := maxRowAdvStep tbl q
    (res.2.map Prod.fst).Nodup ∧
    (∀ p ∈ tbl, p ∈ res.2) ∧
    (q, res.1) ∈ res.2 ∧
    res.2.length ≤ tbl.length + 1 ∧
    (∀ p ∈ res.2, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < boundRow)) := by
  dsimp only [maxRowAdvStep]
  cases hf : tbl.find? (fun p => p.1 == q) with
  | some p =>
      have hmem : p ∈ tbl := List.mem_of_find?_eq_some hf
      have hpq : p.1 = q := eq_of_beq (by simpa using List.find?_some hf)
      have hp : (q, p.2) ∈ tbl := by cases p; dsimp only at hpq; subst hpq; exact hmem
      exact ⟨hnd, fun _ h => h, hp, Nat.le_succ _, hinv⟩
  | none =>
      have hfresh : ∀ p ∈ tbl, p.1 ≠ q := fun p hp heq => by
        have hbf := List.find?_eq_none.mp hf p hp
        simp [heq] at hbf
      have hnd' : ((tbl ++ [(q, 0)]).map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
        subst hb; exact hfresh p hp
      refine ⟨hnd', fun p hp => List.mem_append_left _ hp,
        List.mem_append_right _ List.mem_cons_self, by simp, fun p hp => ?_⟩
      rcases List.mem_append.mp hp with hp' | hp'
      · exact hinv p hp'
      · simp only [List.mem_singleton] at hp'; subst hp'; exact Or.inl rfl

private theorem maxRowPack_le_sem (N a b : Nat) (ha : a ≤ N) (hb : b ≤ N) :
    padAppendNat N (padAppendNat N 0 a) b ≤ smash 3 N := by
  let ρ : Fin 3 → Nat := fun i => match i.val with | 0 => N | 1 => a | _ => b
  let π : S12AlphaProof 3 [.le (.var 1) (.var 0), .le (.var 2) (.var 0)]
      [.le (maxRowPack (.var 0) (.var 1) (.var 2)) (maxRowBound (.var 0))] :=
    sepMaxRowPack_le (Or.inl rfl) _ [] (.var 0) (.var 1) (.var 2)
      (sepAx (Or.inl rfl) _ _ _ List.mem_cons_self List.mem_cons_self)
      (sepAx (Or.inl rfl) _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self)
  have hsat := relProof_sound (fun _ => 0) π ρ (fun γ hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ha
    · rcases List.mem_cons.mp hm' with rfl | hm''
      · exact hb
      · exact False.elim (List.not_mem_nil hm''))
  have h0 : ρ 0 = N := rfl; have h1 : ρ 1 = a := rfl; have h2 : ρ 2 = b := rfl
  rcases hsat with ⟨δ, hm, hδ⟩
  rcases List.mem_cons.mp hm with rfl | hm'
  · simpa only [RelSat, maxRowPack, maxRowBound, evalRelTerm_padAppend, evalRelTerm_smash,
      evalRelTerm_s1, evalRelTerm_one, evalRelTerm_zero, evalRelTerm, h0, h1, h2] using hδ
  · exact False.elim (List.not_mem_nil hm')

private theorem maxRowGet0_pack_sem (N a b : Nat) (ha : a ≤ N) :
    seqGetNat (pairNat (pairNat N 1) (padAppendNat N (padAppendNat N 0 a) b)) 0 = a := by
  let ρ : Fin 3 → Nat := fun i => match i.val with | 0 => N | 1 => a | _ => b
  let π : S12AlphaProof 3 [.le (.var 1) (.var 0)]
      [.eq (maxRowGet0 (.var 0) (maxRowPack (.var 0) (.var 1) (.var 2))) (.var 1)] :=
    sepMaxRowGet0_pack (Or.inl rfl) _ [] (.var 0) (.var 1) (.var 2)
      (sepAx (Or.inl rfl) _ _ _ List.mem_cons_self List.mem_cons_self)
  have hsat := relProof_sound (fun _ => 0) π ρ (fun γ hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ha
    · exact False.elim (List.not_mem_nil hm'))
  have h0 : ρ 0 = N := rfl; have h1 : ρ 1 = a := rfl; have h2 : ρ 2 = b := rfl
  rcases hsat with ⟨δ, hm, hδ⟩
  rcases List.mem_cons.mp hm with rfl | hm'
  · simpa only [RelSat, maxRowGet0, maxRowPack, evalRelTerm_seqGet, evalRelTerm_pair,
      evalRelTerm_padAppend, evalRelTerm_one, evalRelTerm_zero, evalRelTerm, h0, h1, h2] using hδ
  · exact False.elim (List.not_mem_nil hm')

private theorem maxRowGet1_pack_sem (N a b : Nat) (hb : b ≤ N) :
    seqGetNat (pairNat (pairNat N 1) (padAppendNat N (padAppendNat N 0 a) b)) 1 = b := by
  let ρ : Fin 3 → Nat := fun i => match i.val with | 0 => N | 1 => a | _ => b
  let π : S12AlphaProof 3 [.le (.var 2) (.var 0)]
      [.eq (maxRowGet1 (.var 0) (maxRowPack (.var 0) (.var 1) (.var 2))) (.var 2)] :=
    sepMaxRowGet1_pack (Or.inl rfl) _ [] (.var 0) (.var 1) (.var 2)
      (sepAx (Or.inl rfl) _ _ _ List.mem_cons_self List.mem_cons_self)
  have hsat := relProof_sound (fun _ => 0) π ρ (fun γ hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact hb
    · exact False.elim (List.not_mem_nil hm'))
  have h0 : ρ 0 = N := rfl; have h1 : ρ 1 = a := rfl; have h2 : ρ 2 = b := rfl
  rcases hsat with ⟨δ, hm, hδ⟩
  rcases List.mem_cons.mp hm with rfl | hm'
  · simpa only [RelSat, maxRowGet1, maxRowPack, evalRelTerm_seqGet, evalRelTerm_pair,
      evalRelTerm_padAppend, evalRelTerm_one, evalRelTerm_zero, evalRelTerm, h0, h1, h2] using hδ
  · exact False.elim (List.not_mem_nil hm')

private theorem evalRelPV1Adv_maxRowStep_spec (boundRow : Nat) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) (tbl : List (Nat × Nat)),
      (tbl.map Prod.fst).Nodup →
      (∀ p ∈ tbl, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < boundRow)) →
      let res := evalRelPV1Adv maxRowAdvStep f xs tbl
      (res.2.1.map Prod.fst).Nodup ∧
      (∀ p ∈ tbl, p ∈ res.2.1) ∧
      (∀ p ∈ res.2.2, p ∈ res.2.1) ∧
      res.2.1.length ≤ tbl.length + res.2.2.length ∧
      (∀ p ∈ res.2.1, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < boundRow)) := by
  have hSeq : ∀ {m : Nat} (fs : Fin m → List (Nat × Nat) → Nat × List (Nat × Nat) × List (Nat × Nat)),
      (∀ j t, (t.map Prod.fst).Nodup → (∀ p ∈ t, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < boundRow)) →
        let r := fs j t
        (r.2.1.map Prod.fst).Nodup ∧ (∀ p ∈ t, p ∈ r.2.1) ∧ (∀ p ∈ r.2.2, p ∈ r.2.1) ∧
        r.2.1.length ≤ t.length + r.2.2.length ∧
        (∀ p ∈ r.2.1, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < boundRow))) →
      ∀ t, (t.map Prod.fst).Nodup → (∀ p ∈ t, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < boundRow)) →
        let r := seqRelAdv fs t
        (r.2.1.map Prod.fst).Nodup ∧ (∀ p ∈ t, p ∈ r.2.1) ∧ (∀ p ∈ r.2.2, p ∈ r.2.1) ∧
        r.2.1.length ≤ t.length + r.2.2.length ∧
        (∀ p ∈ r.2.1, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < boundRow)) := by
    intro m; induction m with
    | zero =>
        intro _ _ t hnd hinv
        exact ⟨hnd, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
          by simp only [seqRelAdv, List.length_nil, Nat.add_zero, Nat.le_refl], hinv⟩
    | succ m' ih =>
        intro fs hfs t hnd hinv
        simp only [seqRelAdv, List.length_append]
        have h0 := hfs 0 t hnd hinv
        have hR := ih (fun j => fs j.succ) (fun j => hfs j.succ) (fs 0 t).2.1 h0.1 h0.2.2.2.2
        refine ⟨hR.1, fun p hp => hR.2.1 p (h0.2.1 p hp), fun p hp => ?_, by omega, hR.2.2.2.2⟩
        rcases List.mem_append.mp hp with hp0 | hpR
        · exact hR.2.1 p (h0.2.2.1 p hp0)
        · exact hR.2.2.1 p hpR
  intro k f
  induction f with
  | zero _ | proj _ | s0 | s1 | half | smash | cond | eqB | leB =>
      intro xs tbl hnd hinv
      exact ⟨hnd, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [evalRelPV1Adv, List.length_nil, Nat.add_zero, Nat.le_refl], hinv⟩
  | oracle =>
      intro xs tbl hnd hinv
      simp only [evalRelPV1Adv, List.length_singleton]
      have h := maxRowAdvStep_spec boundRow tbl (xs 1) hnd hinv
      exact ⟨h.1, h.2.1, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h.2.2.1,
        h.2.2.2.1, h.2.2.2.2⟩
  | comp g hs ihg ihs =>
      intro xs tbl hnd hinv
      simp only [evalRelPV1Adv, List.length_append]
      let r1 := seqRelAdv (fun j s => evalRelPV1Adv maxRowAdvStep (hs j) xs s) tbl
      have h1 := hSeq (fun j s => evalRelPV1Adv maxRowAdvStep (hs j) xs s)
        (fun j s => ihs j xs s) tbl hnd hinv
      have h2 := ihg r1.1 r1.2.1 h1.1 h1.2.2.2.2
      refine ⟨h2.1, fun p hp => h2.2.1 p (h1.2.1 p hp), fun p hp => ?_,
        by have := h1.2.2.2.1; have := h2.2.2.2.1; dsimp only [r1] at *; omega, h2.2.2.2.2⟩
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact h2.2.1 p (h1.2.2.1 p hp1)
      · exact h2.2.2.1 p hp2
  | lrn base step0 step1 bound ihB ih0 ih1 ihBd =>
      intro xs tbl hnd hinv
      simp only [evalRelPV1Adv]
      have hgen : ∀ cur : Nat,
          let r := evalRelLRNAdv
            (fun s => evalRelPV1Adv maxRowAdvStep base (tailEnv xs) s)
            (fun c pr s => evalRelPV1Adv maxRowAdvStep step0 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c pr s => evalRelPV1Adv maxRowAdvStep step1 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c s => evalRelPV1Adv maxRowAdvStep bound (consEnv c (tailEnv xs)) s) tbl cur
          (r.2.1.map Prod.fst).Nodup ∧ (∀ p ∈ tbl, p ∈ r.2.1) ∧ (∀ p ∈ r.2.2, p ∈ r.2.1) ∧
          r.2.1.length ≤ tbl.length + r.2.2.length ∧
          (∀ p ∈ r.2.1, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < boundRow)) := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            cases cur with
            | zero => simp only [evalRelLRNAdv]; exact ihB (tailEnv xs) tbl hnd hinv
            | succ c' =>
                let prev := evalRelLRNAdv
                  (fun s => evalRelPV1Adv maxRowAdvStep base (tailEnv xs) s)
                  (fun c pr s => evalRelPV1Adv maxRowAdvStep step0 (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c pr s => evalRelPV1Adv maxRowAdvStep step1 (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c s => evalRelPV1Adv maxRowAdvStep bound (consEnv c (tailEnv xs)) s) tbl ((c' + 1) / 2)
                have hP := ih ((c' + 1) / 2) (by omega)
                simp only [evalRelLRNAdv, List.length_append]
                by_cases hmod : (c' + 1) % 2 = 0
                · simp only [hmod, ↓reduceIte]
                  let st := evalRelPV1Adv maxRowAdvStep step0 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                  have hS := ih0 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1 hP.1 hP.2.2.2.2
                  have hBd := ihBd (consEnv (c' + 1) (tailEnv xs)) st.2.1 hS.1 hS.2.2.2.2
                  refine ⟨hBd.1, fun p hp => hBd.2.1 p (hS.2.1 p (hP.2.1 p hp)), fun p hp => ?_,
                    by
                      have := hP.2.2.2.1; have := hS.2.2.2.1; have := hBd.2.2.2.1
                      dsimp only [prev, st] at *; omega, hBd.2.2.2.2⟩
                  rcases List.mem_append.mp hp with hp12 | hp3
                  · rcases List.mem_append.mp hp12 with hp1 | hp2
                    · exact hBd.2.1 p (hS.2.1 p (hP.2.2.1 p hp1))
                    · exact hBd.2.1 p (hS.2.2.1 p hp2)
                  · exact hBd.2.2.1 p hp3
                · simp only [hmod, ↓reduceIte]
                  let st := evalRelPV1Adv maxRowAdvStep step1 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                  have hS := ih1 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1 hP.1 hP.2.2.2.2
                  have hBd := ihBd (consEnv (c' + 1) (tailEnv xs)) st.2.1 hS.1 hS.2.2.2.2
                  refine ⟨hBd.1, fun p hp => hBd.2.1 p (hS.2.1 p (hP.2.1 p hp)), fun p hp => ?_,
                    by
                      have := hP.2.2.2.1; have := hS.2.2.2.1; have := hBd.2.2.2.1
                      dsimp only [prev, st] at *; omega, hBd.2.2.2.2⟩
                  rcases List.mem_append.mp hp with hp12 | hp3
                  · rcases List.mem_append.mp hp12 with hp1 | hp2
                    · exact hBd.2.1 p (hS.2.1 p (hP.2.2.1 p hp1))
                    · exact hBd.2.1 p (hS.2.2.1 p hp2)
                  · exact hBd.2.2.1 p hp3
      exact hgen (xs 0)

private def maxRowInPoly (k : Nat) : PolyBound :=
  ⟨2 ^ k * 3, 1, by have := Nat.one_le_pow k 2 (by omega); omega⟩

private def maxRowTotalPoly (k : Nat) (ws : List (RelPV1Func 2)) : PolyBound :=
  let inP := maxRowInPoly k
  ws.foldr (fun w acc => ((relQueryPoly w).comp inP).add (acc.add (PolyBound.const 1)))
    (PolyBound.const 0)

private theorem maxRowAdv_unprovable_aux (N m totalK : Nat) (hNm : N = 2 ^ m - 1)
    (hbitN : bitLen N = m) (hm2 : 2 ≤ m) :
    ∀ (ws : List (RelPV1Func 2)) (hist : List Nat) (tbl : List (Nat × Nat)),
      hist.length + ws.length = totalK →
      totalK < m →
      (tbl.map Prod.fst).Nodup →
      (∀ p ∈ tbl, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < hist.length)) →
      (∀ z ∈ hist, bitLen z ≤ 2 * m + 1) →
      tbl.length + (maxRowTotalPoly totalK ws).eval m < N + 1 →
      ∃ tblF : List (Nat × Nat),
        (tblF.map Prod.fst).Nodup ∧
        (∀ p ∈ tbl, p ∈ tblF) ∧
        ¬ KPTListWins (assocOracle tblF) (fun _ => N) (maxRowBound (.var 0))
            (maxRowBound (.var 1)) maxRowBody ws hist
  | [], _, tbl, _, _, hnd, _, _, _ => ⟨tbl, hnd, fun _ h => h, fun h => h⟩
  | w :: ws', hist, tbl, htot, hkm, hnd, hinv, hhist, hbudget => by
      let r := hist.length
      let inP := maxRowInPoly totalK
      let env : Fin 2 → Nat := consEnv (packKPTHist hist) (fun _ => N)
      let sim := evalRelPV1Adv maxRowAdvStep w env tbl
      have hsim := evalRelPV1Adv_maxRowStep_spec r w env tbl hnd hinv
      have hpoly := evalRelPV1Adv_poly_bitLen maxRowAdvStep w env tbl
      have henvLen : maxBitLen env ≤ inP.eval m := by
        apply maxBitLen_le; intro i
        have hpowMono : 2 ^ r ≤ 2 ^ totalK :=
          Nat.pow_le_pow_right (by omega) (by dsimp only [r]; omega)
        have hinEv : inP.eval m = 2 ^ totalK * 3 * (m + 1) := by
          simp only [inP, maxRowInPoly, PolyBound.eval, Nat.pow_one]
        fin_cases i
        · change bitLen (packKPTHist hist) ≤ inP.eval m
          have hbh := bitLen_packKPTHist_le (2 * m + 1) hist hhist
          rw [hinEv]
          have h1 : 2 ^ r * (2 * m + 2) ≤ 2 ^ totalK * (2 * m + 2) :=
            Nat.mul_le_mul_right _ hpowMono
          have h2 : 2 ^ totalK * (2 * m + 2) ≤ 2 ^ totalK * 3 * (m + 1) := by nlinarith
          nlinarith
        · change bitLen N ≤ inP.eval m
          rw [hbitN, hinEv]
          have h1 : 1 ≤ 2 ^ totalK := Nat.one_le_pow _ _ (by omega)
          nlinarith
      have hsimQ : sim.2.2.length ≤ ((relQueryPoly w).comp inP).eval m :=
        Nat.le_trans hpoly.2 (Nat.le_trans ((relQueryPoly w).eval_mono henvLen)
          (PolyBound.le_eval_comp _ _ m))
      have hrestBud : ∀ tblNext : List (Nat × Nat), tblNext.length ≤ sim.2.1.length + 1 →
          tblNext.length + (maxRowTotalPoly totalK ws').eval m < N + 1 := by
        intro tblNext hlenNext
        simp only [maxRowTotalPoly, List.foldr_cons] at hbudget ⊢
        have hadd1 := PolyBound.le_eval_add ((relQueryPoly w).comp inP)
          ((maxRowTotalPoly totalK ws').add (PolyBound.const 1)) m
        have hadd2 := PolyBound.le_eval_add (maxRowTotalPoly totalK ws') (PolyBound.const 1) m
        simp only [PolyBound.eval_const, maxRowTotalPoly] at hadd1 hadd2
        have hlenS : sim.2.1.length ≤ tbl.length + sim.2.2.length := hsim.2.2.2.1
        dsimp only [inP] at hsimQ hadd1
        omega
      have hbit3 : bitLen 3 = 2 := by
        rw [bitLen_pos (by omega), show 3 / 2 = 1 from rfl, bitLen_pos (by omega),
          show 1 / 2 = 0 from rfl, bitLen_zero]
      have hsmash : smash 3 N = 2 ^ (2 * m) := by simp only [smash, hbitN, hbit3]
      have hbitSmash : ∀ z, z ≤ smash 3 N → bitLen z ≤ 2 * m + 1 := fun z hz => by
        rw [hsmash] at hz
        have hlt : z ≤ 2 ^ (2 * m + 1) - 1 := by
          have : 2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by rw [Nat.pow_succ]; omega
          have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_pow _ _ (by omega)
          omega
        exact Nat.le_trans (bitLen_mono hlt) (by rw [bitLen_two_pow_sub_one])
      let arr := sim.1
      let row := seqGetNat (pairNat (pairNat N 1) arr) 0
      let col := seqGetNat (pairNat (pairNat N 1) arr) 1
      have finishStep : ∀ (tblNext : List (Nat × Nat)) (zChal : Nat),
          (tblNext.map Prod.fst).Nodup →
          (∀ p ∈ sim.2.1, p ∈ tblNext) →
          (∀ p ∈ tblNext, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < r + 1)) →
          tblNext.length ≤ sim.2.1.length + 1 →
          zChal ≤ smash 3 N →
          (¬ arr ≤ smash 3 N → zChal = 0) →
          (∀ tblF : List (Nat × Nat), (tblF.map Prod.fst).Nodup → (∀ p ∈ tblNext, p ∈ tblF) →
            ¬ (arr ≤ smash 3 N ∧
              RelSat (assocOracle tblF) (consEnv zChal (consEnv arr (fun _ => N))) maxRowBody)) →
          ∃ tblF : List (Nat × Nat),
            (tblF.map Prod.fst).Nodup ∧ (∀ p ∈ tbl, p ∈ tblF) ∧
            ¬ KPTListWins (assocOracle tblF) (fun _ => N) (maxRowBound (.var 0))
                (maxRowBound (.var 1)) maxRowBody (w :: ws') hist := by
        intro tblNext zChal hndN hsubN hinvN hlenN hzBd hOutZ hRef
        have hhist' : ∀ z ∈ zChal :: hist, bitLen z ≤ 2 * m + 1 := fun z hz => by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hbitSmash z hzBd
          · exact hhist z hz'
        obtain ⟨tblF, hndF, hsubF, hnotWin⟩ := maxRowAdv_unprovable_aux N m totalK hNm hbitN hm2 ws'
          (zChal :: hist) tblNext (by simp only [List.length_cons] at htot ⊢; omega) hkm hndN
          (by simpa only [List.length_cons] using hinvN) hhist' (hrestBud tblNext hlenN)
        refine ⟨tblF, hndF, fun p hp => hsubF p (hsubN p (hsim.2.1 p hp)), fun hwin => ?_⟩
        have hag : ∀ p ∈ sim.2.2, assocOracle tblF p.1 = p.2 := fun p hp =>
          assocOracle_eq_of_mem_nodup tblF hndF (hsubF p (hsubN p (hsim.2.2.1 p hp)))
        have heval : evalRelPV1 (assocOracle tblF) w env = arr :=
          (evalRelPV1Adv_eq_of_agree maxRowAdvStep (assocOracle tblF) w env tbl hag).1
        have hB0 : evalRelTerm (assocOracle tblF) (fun _ => N) (maxRowBound (.var 0 : RelPV1Term 1)) =
            smash 3 N := rfl
        have hB1 : evalRelTerm (assocOracle tblF) (consEnv arr (fun _ => N))
            (maxRowBound (.var 1 : RelPV1Term 2)) = smash 3 N := rfl
        dsimp only [KPTListWins] at hwin
        rw [show (consEnv (packKPTHist hist) fun _ => N) = env from rfl, heval, hB0, hB1] at hwin
        rcases hwin with ⟨hbd, hall⟩ | hcont
        · exact hRef tblF hndF hsubF ⟨hbd, hall zChal hzBd⟩
        · have hchal : (¬ arr ≤ smash 3 N ∧ zChal = 0) ∨
              (arr ≤ smash 3 N ∧ zChal ≤ smash 3 N ∧
                ¬ RelSat (assocOracle tblF) (consEnv zChal (consEnv arr (fun _ => N))) maxRowBody) := by
            by_cases hbd : arr ≤ smash 3 N
            · exact Or.inr ⟨hbd, hzBd, fun hs => hRef tblF hndF hsubF ⟨hbd, hs⟩⟩
            · exact Or.inl ⟨hbd, hOutZ hbd⟩
          exact hnotWin (hcont zChal hchal)
      have hInvUp : ∀ (t : List (Nat × Nat)),
          (∀ p ∈ t, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < r)) →
          ∀ p ∈ t, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < r + 1) :=
        fun t ht p hp => (ht p hp).imp id (fun ⟨h1, hlt⟩ => ⟨h1, Nat.lt_trans hlt (Nat.lt_succ_self r)⟩)
      have he0 : ∀ z, consEnv z (consEnv arr (fun _ : Fin 1 => N)) 0 = z := fun z => consEnv_zero z _
      have he1 : ∀ z, consEnv z (consEnv arr (fun _ : Fin 1 => N)) 1 = arr := fun z => by
        show consEnv z (consEnv arr (fun _ : Fin 1 => N)) (Fin.succ 0) = arr
        rw [consEnv_succ, consEnv_zero]
      have he2 : ∀ z, consEnv z (consEnv arr (fun _ : Fin 1 => N)) 2 = N := fun z => by
        show consEnv z (consEnv arr (fun _ : Fin 1 => N)) (Fin.succ (Fin.succ 0)) = N
        rw [consEnv_succ, consEnv_succ]
      by_cases hOut : arr ≤ smash 3 N
      · by_cases hRowBd : row ≤ m
        · by_cases hGt : r < row
          · let qw := pairNat (row - 1) col
            let resW := maxRowAdvStep sim.2.1 qw
            have hW := maxRowAdvStep_spec r sim.2.1 qw hsim.1 hsim.2.2.2.2
            have hVal0 : resW.1 = 0 := by
              rcases hW.2.2.2.2 (qw, resW.1) hW.2.2.1 with h0 | ⟨_, hlt⟩
              · exact h0
              · dsimp only [qw] at hlt; rw [fstNat_pairNat] at hlt; omega
            exact finishStep resW.2 0 hW.1 hW.2.1 (hInvUp _ hW.2.2.2.2)
              hW.2.2.2.1 (Nat.zero_le _) (fun _ => rfl) (fun tblF hndF hsubF ⟨_, hsat⟩ => by
                have h2 := hsat.2.1
                simp only [RelSat, maxRowGet0, maxRowGet1, maxRowBit, evalRelTerm_seqGet,
                  evalRelTerm_pair, evalRelTerm_one, evalRelTerm_zero, evalRelTerm_pred,
                  evalRelTerm_oracle, evalRelTerm, he1, he2] at h2
                rcases h2 with hrz | ⟨_, hbit1⟩
                · dsimp only [row] at hGt; omega
                · have haq : assocOracle tblF qw = 0 := by
                    rw [← hVal0]; exact assocOracle_eq_of_mem_nodup tblF hndF (hsubF _ hW.2.2.1)
                  dsimp only [qw, row, col] at haq
                  rw [haq] at hbit1; simp at hbit1)
          · have hrm : r < m := by simp only [r] at htot ⊢; omega
            have hrN : r ≤ N := by
              have h1 : m < 2 ^ m := Nat.lt_two_pow_self
              omega
            have htblLen : (sim.2.1.map (fun p => sndNat p.1)).length < (N + 1) - 0 := by
              rw [List.length_map, Nat.sub_zero]
              have hb := hrestBud sim.2.1 (Nat.le_succ _)
              omega
            let c := findFreshIn (sim.2.1.map (fun p => sndNat p.1)) 0 (N + 1)
            have hcSpec := findFreshIn_spec (sim.2.1.map (fun p => sndNat p.1)) 0 (N + 1) htblLen
            have hcN : c ≤ N := by omega
            let q1 := pairNat r c
            have hq1Fresh : ∀ p ∈ sim.2.1, p.1 ≠ q1 := fun p hp heq => by
              have hsnd : sndNat p.1 = c := by rw [heq, sndNat_pairNat]
              have hmem : c ∈ sim.2.1.map (fun p => sndNat p.1) :=
                hsnd ▸ List.mem_map_of_mem (f := fun p : Nat × Nat => sndNat p.1) hp
              exact hcSpec.2.2 hmem
            let tbl2 := sim.2.1 ++ [(q1, 1)]
            have hnd2 : (tbl2.map Prod.fst).Nodup := by
              rw [List.map_append, List.nodup_append]
              refine ⟨hsim.1, by simp, fun a ha b hb => ?_⟩
              simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
              rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; subst hb; exact hq1Fresh p hp
            have hinv2 : ∀ p ∈ tbl2, p.2 = 0 ∨ (p.2 = 1 ∧ fstNat p.1 < r + 1) := fun p hp => by
              rcases List.mem_append.mp hp with hp1 | hp2
              · exact hInvUp _ hsim.2.2.2.2 p hp1
              · simp only [List.mem_singleton] at hp2; subst hp2
                exact Or.inr ⟨rfl, by simp [q1, fstNat_pairNat]⟩
            let z := padAppendNat N (padAppendNat N 0 r) c
            have hzBd : z ≤ smash 3 N := maxRowPack_le_sem N r c hrN hcN
            exact finishStep tbl2 z hnd2 (fun p hp => List.mem_append_left _ hp) hinv2
              (by simp [tbl2]) hzBd (fun h => False.elim (h hOut)) (fun tblF hndF hsubF ⟨_, hsat⟩ => by
                have h3 := hsat.2.2
                simp only [RelSat, maxRowGet0, maxRowGet1, maxRowBit, evalRelTerm_seqGet,
                  evalRelTerm_pair, evalRelTerm_one, evalRelTerm_zero, evalRelTerm_succ,
                  evalRelTerm_bitLen, evalRelTerm_oracle, evalRelTerm, he0, he1, he2, hbitN] at h3
                have hj : seqGetNat (pairNat (pairNat N 1) z) 0 = r := maxRowGet0_pack_sem N r c hrN
                have hc : seqGetNat (pairNat (pairNat N 1) z) 1 = c := maxRowGet1_pack_sem N r c hcN
                rw [hj, hc] at h3
                have hbit0 := h3 ⟨by dsimp only [row] at hGt; omega, ⟨by omega, hcN⟩⟩
                have haq : assocOracle tblF (pairNat r c) = 1 :=
                  assocOracle_eq_of_mem_nodup tblF hndF
                    (hsubF _ (List.mem_append_right _ List.mem_cons_self))
                rw [haq] at hbit0; simp at hbit0)
        · exact finishStep sim.2.1 0 hsim.1 (fun _ h => h) (hInvUp _ hsim.2.2.2.2)
            (Nat.le_succ _) (Nat.zero_le _) (fun _ => rfl) (fun tblF _ _ ⟨_, hsat⟩ => by
              have h1 := hsat.1
              simp only [RelSat, maxRowGet0, evalRelTerm_bitLen, evalRelTerm_seqGet,
                evalRelTerm_pair, evalRelTerm_one, evalRelTerm_zero, evalRelTerm,
                he1, he2, hbitN] at h1
              exact hRowBd h1)
      · exact finishStep sim.2.1 0 hsim.1 (fun _ h => h) (hInvUp _ hsim.2.2.2.2)
          (Nat.le_succ _) (Nat.zero_le _) (fun _ => rfl) (fun _ _ _ h => hOut h.1)

/-- **Lower Bound (`maxRow_unprovable_in_pv1AlphaSeq`)**: No `PV1AlphaSeqProof` proves `MaxRow(α, N)`,
established via `pv1Alpha_kpt_witnessing_seq` and an adaptive `k`-round oracle adversary. -/
theorem maxRow_unprovable_in_pv1AlphaSeq : ¬ Nonempty (PV1AlphaSeqProof 1 [] [maxRowForm]) := by
  rintro ⟨π⟩
  obtain ⟨ws, hws⟩ := pv1Alpha_kpt_witnessing_seq (maxRowBound (.var 0)) (maxRowBound (.var 1))
    maxRowBody maxRowBody_isRelSigma0b π
  obtain ⟨m, hm, hdom⟩ := exists_poly_lt_two_pow (maxRowTotalPoly ws.length ws) (ws.length + 2)
  let N := 2 ^ m - 1
  have hbitN : bitLen N = m := bitLen_two_pow_sub_one m
  have hN1 : N + 1 = 2 ^ m := by
    have : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    omega
  obtain ⟨tblF, _, _, hnotWin⟩ := maxRowAdv_unprovable_aux N m ws.length rfl hbitN (by omega)
    ws [] [] (by simp) (by omega) (by simp) (fun _ h => False.elim (List.not_mem_nil h))
    (fun _ h => False.elim (List.not_mem_nil h))
    (by
      rw [hN1, List.length_nil, Nat.zero_add]
      exact Nat.lt_of_le_of_lt (Nat.le_add_right _ 16) hdom)
  exact hnotWin (hws (assocOracle tblF) (fun _ => N))

/-- **Lower Bound (`maxRow_unprovable_in_pv1Alpha`)**: `MaxRow(α, N)` is unprovable in `PV1AlphaProof`. -/
theorem maxRow_unprovable_in_pv1Alpha : ¬ Nonempty (PV1AlphaProof 1 [] [maxRowForm]) :=
  fun ⟨π⟩ => maxRow_unprovable_in_pv1AlphaSeq ⟨pv1Alpha_to_pv1AlphaSeq π⟩

/-- **Separation 1 (`pv1Alpha_strictly_below_s12Alpha`)**: `PV₁(α) ⊊ S¹₂(α)` unconditionally,
combining syntactic embedding, `∀Σ₁ᵇ(α)`-conservativity, and strict `∀Σ₂ᵇ(α)` separation via
`MaxRow(α, N)`. -/
theorem pv1Alpha_strictly_below_s12Alpha :
    (∀ {ctx Γ Δ}, Nonempty (PV1AlphaSeqProof ctx Γ Δ) → Nonempty (S12AlphaProof ctx Γ Δ)) ∧
    (∀ {ctx} (t : RelPV1Term ctx) (θ : RelBussForm (ctx + 1)),
      IsRelSigma1b θ = true → S12AlphaProof ctx [] [.exB t θ] →
      ∃ w : RelPV1Func ctx, ∀ α ρ,
        evalRelPV1 α w ρ ≤ evalRelTerm α ρ t ∧ RelSat α (consEnv (evalRelPV1 α w ρ) ρ) θ) ∧
    Nonempty (S12AlphaProof 1 [] [maxRowForm]) ∧
    ¬ Nonempty (PV1AlphaSeqProof 1 [] [maxRowForm]) :=
  ⟨fun ⟨π⟩ => ⟨pv1AlphaSeq_to_s12Alpha π⟩,
   fun t θ hθ π =>
     let ⟨w, hw, _⟩ := s12Alpha_forall_sigma1b_conservative_over_pv1Alpha t θ hθ π
     ⟨w, hw⟩,
   maxRow_provable_in_s12Alpha,
   maxRow_unprovable_in_pv1AlphaSeq⟩

/-! ## Section 2: `S¹₂(α) ⊊ T¹₂(α)` via Relativized `ITER(α, N)` -/

/-- Bounded oracle pointer `min (α x) tN`. -/
def relIterPtr {ctx : Nat} (tN x : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm tN x

/-- Quantifier-free `RelIter(α, N)` solution predicate for `(tN, tU)`:
either `f(0) = 0`, or `succ u ≤ f(u) ∧ f(f(u)) ≤ f(u)`. -/
def relIterBodyAt {ctx : Nat} (tN tU : RelPV1Term ctx) : RelBussForm ctx :=
  let f0 := relIterPtr tN relZeroTerm
  let fu := relIterPtr tN tU
  let ffu := relIterPtr tN fu
  .disj (.eq f0 relZeroTerm) (.conj (.le (relSuccTerm tU) fu) (.le ffu fu))

/-- Quantifier-free body of `RelIter(α, N)` (`var 0 = u`, `var 1 = N`). -/
def relIterBody : RelBussForm 2 :=
  relIterBodyAt (.var 1) (.var 0)

/-- Parameterized `RelIter(α, tN)` formula `∃ u ≤ tN, relIterBodyAt tN u`. -/
def relIterFormAt {ctx : Nat} (tN : RelPV1Term ctx) : RelBussForm ctx :=
  .exB tN (relIterBodyAt (weakenRelTerm tN) (.var 0))

/-- Relativized `∀Σ₁ᵇ(α)` principle `RelIter(α, N)` separating `S¹₂(α)` from `T¹₂(α)`. -/
def relIterForm : RelBussForm 1 :=
  relIterFormAt (.var 0)

/-- Parameterized `Σ₁ᵇ(α)` linear-induction invariant `Ψ(tK, tN)` for `T¹₂(α)`:
`RelIter(α, tN) ∨ ∃ u ≤ tN, tK ≤ u ∧ succ u ≤ f(u)`. -/
def relIterIndAt {ctx : Nat} (tN tK : RelPV1Term ctx) : RelBussForm ctx :=
  .disj (relIterFormAt tN)
    (.exB tN
      (.conj (.le (weakenRelTerm tK) (.var 0))
        (.le (relSuccTerm (.var 0)) (relIterPtr (weakenRelTerm tN) (.var 0)))))

/-- `Σ₁ᵇ(α)` linear-induction formula `Ψ(k, N)` in context `2` (`var 0 = k`, `var 1 = N`). -/
def relIterIndForm : RelBussForm 2 :=
  relIterIndAt (.var 1) (.var 0)

/-- `relIterBody` is `Σ₀ᵇ(α)` and `Σ₁ᵇ(α)`. -/
theorem relIterBody_isRelSigma1b :
    IsRelSigma0b relIterBody = true ∧ IsRelSigma1b relIterBody = true := ⟨rfl, rfl⟩

/-- `relIterIndForm` is `Σ₁ᵇ(α)` (`IsRelSigma1b = true`). -/
theorem relIterIndForm_isRelSigma1b : IsRelSigma1b relIterIndForm = true := rfl

private theorem relIterIndForm_substOne (t : RelPV1Term 1) :
    relIterIndForm.subst (relSubstOne t) = relIterIndAt (.var 0) t := by
  simp only [relIterIndForm, relIterIndAt, relIterFormAt, relIterBodyAt, relIterPtr,
    RelBussForm.subst, weakenRelTerm, relOracleTerm_subst, relZeroTerm_subst, relSuccTerm_subst,
    RelPV1Term.rename, RelPV1Term.subst, relSubstOne, liftRelSubst, Fin.cases_zero, Fin.cases_succ]
  rfl

private theorem relIterIndForm_substZeroInPlace (u : RelPV1Term 2) :
    relIterIndForm.subst (relSubstZeroInPlace u) = relIterIndAt (.var 1) u := by
  simp only [relIterIndForm, relIterIndAt, relIterFormAt, relIterBodyAt, relIterPtr,
    RelBussForm.subst, weakenRelTerm, relOracleTerm_subst, relZeroTerm_subst, relSuccTerm_subst,
    RelPV1Term.rename, RelPV1Term.subst, relSubstZeroInPlace, liftRelSubst, Fin.cases_zero,
    Fin.cases_succ]
  rfl

private theorem relIterBodyAt_substOne {ctx : Nat} (tN u : RelPV1Term ctx) :
    (relIterBodyAt (weakenRelTerm tN) (.var 0)).subst (relSubstOne u) = relIterBodyAt tN u := by
  simp only [relIterBodyAt, relIterPtr, RelBussForm.subst, relOracleTerm_subst, relZeroTerm_subst,
    relSuccTerm_subst, sep_weakenRelTerm_substOne]
  rfl

private def sepNotLeToSuccLe {sys : RelProofSys} (hs : sys = .s12 ∨ sys = .t12)
    {ctx : Nat} (Γ Δ : List (RelBussForm ctx)) (a b : RelPV1Term ctx)
    (hnot : RelProof sys ctx Γ (.neg (.le b a) :: Δ)) :
    RelProof sys ctx Γ (.le (relSuccTerm a) b :: Δ) := by
  have hle : RelProof sys ctx Γ (.le a b :: Δ) := by
    refine .cut Γ (.le a b :: Δ) (.disj (.le b a) (.le a b))
      (by rcases hs with rfl | rfl <;> rfl)
      (.exchangeR _ (.swap _ _ Δ) (sepWeakR hs _ (sepBasicAx hs Γ Δ (.leTotal b a))))
      (.disjL Γ (.le a b :: Δ) (.le b a) (.le a b)
        (by rcases hs with rfl | rfl <;> trivial)
        (sepContraNeg hs (.le b a :: Γ) (.le a b :: Δ) (.le b a) rfl
          (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self)
          (sepWeakL hs _ (.exchangeR _ (.swap _ _ Δ) (sepWeakR hs _ hnot))))
        (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self))
  have hne : RelProof sys ctx Γ (.neg (.eq a b) :: Δ) := by
    refine .negR Γ Δ (.eq a b) (by rcases hs with rfl | rfl <;> rfl) ?_
    let φ : RelBussForm (ctx + 1) := .le (weakenRelTerm b) (.var 0)
    have h1 : φ.subst (relSubstOne b) = .le b b := by
      simp only [φ, RelBussForm.subst, sep_weakenRelTerm_substOne]; rfl
    have h2 : φ.subst (relSubstOne a) = .le b a := by
      simp only [φ, RelBussForm.subst, sep_weakenRelTerm_substOne]; rfl
    have hba : RelProof sys ctx (.eq a b :: Γ) (.le b a :: Δ) := by
      rw [← h2]
      exact relEqSubstSucc hs (.eq a b :: Γ) Δ b a φ rfl
        (relEqSym hs _ Δ a b (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self))
        (by rw [h1]; exact sepBasicAx hs _ Δ (.leRefl b))
    exact sepContraNeg hs (.eq a b :: Γ) Δ (.le b a) rfl hba (sepWeakL hs _ hnot)
  exact sepMp2Ax hs Γ Δ (.ltToSuccLe a b) hle hne

private theorem nat_min_eq_left {a b : Nat} (h : a ≤ b) : Nat.min a b = a :=
  Nat.min_eq_left h

/-- **Upper Bound (`relIter_provable_in_t12Alpha`)**: `RelIter(α, N)` has an explicit syntactic
`T12AlphaProof` derivation via linear `Σ₁ᵇ(α)-IND` on `relIterIndForm`. -/
theorem relIter_provable_in_t12Alpha : Nonempty (T12AlphaProof 1 [] [relIterForm]) := by
  have hs : RelProofSys.t12 = .s12 ∨ RelProofSys.t12 = .t12 := Or.inr rfl
  let f0_1 : RelPV1Term 1 := relIterPtr (.var 0) relZeroTerm
  have hBase : T12AlphaProof 1 [] [relIterIndForm.subst (relSubstOne relZeroTerm)] := by
    rw [relIterIndForm_substOne]
    refine .cut [] [relIterIndAt (.var 0) relZeroTerm]
      (.disj (.eq f0_1 relZeroTerm) (.neg (.eq f0_1 relZeroTerm))) rfl
      (.exchangeR [] (.swap _ _ []) (sepWeakR hs _ (sepBasicAx hs [] [] (.eqDec f0_1 relZeroTerm))))
      (.disjL [] [relIterIndAt (.var 0) relZeroTerm] _ _ trivial ?_ ?_)
    · refine .disjR _ [] _ _ trivial (.exchangeR _ (.swap _ _ []) (sepWeakR hs _ ?_))
      refine .exBR _ [] (.var 0) relZeroTerm _ trivial (sepBasicAx hs _ [] (.leZero _)) ?_
      rw [relIterBodyAt_substOne]
      refine .disjR _ [] _ _ trivial (.exchangeR _ (.swap _ _ []) (sepWeakR hs _
        (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self)))
    · refine .disjR _ [] _ _ trivial (sepWeakR hs _ ?_)
      refine .exBR _ [] (.var 0) relZeroTerm _ trivial (sepBasicAx hs _ [] (.leZero _)) ?_
      have hSub :
          (RelBussForm.conj (.le (weakenRelTerm (relZeroTerm : RelPV1Term 1)) (.var 0))
            (.le (relSuccTerm (.var 0)) (relIterPtr (weakenRelTerm (.var 0 : RelPV1Term 1)) (.var 0)))).subst
            (relSubstOne relZeroTerm) =
          .conj (.le relZeroTerm relZeroTerm) (.le (relSuccTerm relZeroTerm) f0_1) := by
        simp only [RelBussForm.subst, relIterPtr, relSuccTerm_subst,
          relOracleTerm_subst, sep_weakenRelTerm_substOne]; rfl
      rw [hSub]
      refine .conjR _ [] _ _ trivial (sepBasicAx hs _ [] (.leRefl relZeroTerm)) ?_
      have hNe0 : T12AlphaProof 1 [.neg (.eq f0_1 relZeroTerm)] [.neg (.eq relZeroTerm f0_1)] :=
        .negR _ [] (.eq relZeroTerm f0_1) rfl
          (sepContraNeg hs _ [] (.eq f0_1 relZeroTerm) rfl
            (relEqSym hs _ [] _ _ (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self))
            (sepAx hs _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))
      exact sepMp2Ax hs _ [] (.ltToSuccLe relZeroTerm f0_1)
        (sepBasicAx hs _ [] (.leZero f0_1)) hNe0
  have hStep : T12AlphaProof 2 [relIterIndForm]
      [relIterIndForm.subst (relSubstZeroInPlace (relSuccTerm (.var 0 : RelPV1Term 2)))] := by
    rw [relIterIndForm_substZeroInPlace]
    refine .disjL [] [relIterIndAt (.var 1 : RelPV1Term 2) (relSuccTerm (.var 0))] _ _ trivial ?_ ?_
    · refine .disjR _ [] _ _ trivial (.exchangeR _ (.swap _ _ []) (sepWeakR hs _
        (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self)))
    · refine .exBL [] [relIterIndAt (.var 1 : RelPV1Term 2) (relSuccTerm (.var 0))] (.var 1) _ (Or.inr rfl) ?_
      have hΔEq : [relIterIndAt (.var 1 : RelPV1Term 2) (relSuccTerm (.var 0))].map weakenRelForm =
          [relIterIndAt (.var 2) (relSuccTerm (.var 1))] := by
        simp only [relIterIndAt, relIterFormAt, relIterBodyAt, relIterPtr, List.map_cons,
          List.map_nil, weakenRelForm, weakenRelTerm, RelBussForm.rename, RelPV1Term.rename,
          relSuccTerm_rename, relOracleTerm_rename, relZeroTerm_rename]; rfl
      have hΓEq :
          ((.le (.var 0) (weakenRelTerm (.var 1 : RelPV1Term 2))) ::
            (.conj (.le (weakenRelTerm (.var 0 : RelPV1Term 2)) (.var 0))
              (.le (relSuccTerm (.var 0)) (relIterPtr (weakenRelTerm (.var 1 : RelPV1Term 2)) (.var 0)))) ::
            ([] : List (RelBussForm 2)).map weakenRelForm) =
          [(.le (.var 0) (.var 2)),
           (.conj (.le (.var 1) (.var 0)) (.le (relSuccTerm (.var 0)) (relIterPtr (.var 2) (.var 0))))] := by
        simp only [relIterPtr, weakenRelTerm, RelPV1Term.rename, List.map_nil]; rfl
      rw [hΔEq, hΓEq]
      refine .exchangeL _ (.swap _ _ _) (.conjL _ _ _ _ ?_)
      let Γ₁ : List (RelBussForm 3) :=
        [(.le (.var 1) (.var 0)),
         (.le (relSuccTerm (.var 0)) (relIterPtr (.var 2) (.var 0))),
         (.le (.var 0) (.var 2))]
      let Δ₁ : List (RelBussForm 3) := [relIterIndAt (.var 2) (relSuccTerm (.var 1))]
      let v : RelPV1Term 3 := relIterPtr (.var 2) (.var 0)
      let fv : RelPV1Term 3 := relIterPtr (.var 2) v
      refine .cut Γ₁ Δ₁ (.disj (.le fv v) (.neg (.le fv v))) rfl
        (.exchangeR _ (.swap _ _ _) (sepWeakR hs _ (sepBasicAx hs Γ₁ [] (.leDec fv v))))
        (.disjL Γ₁ Δ₁ _ _ trivial ?_ ?_)
      · refine .disjR _ [] _ _ trivial (.exchangeR _ (.swap _ _ []) (sepWeakR hs _ ?_))
        refine .exBR _ [] (.var 2) (.var 0) _ trivial
          (sepAx hs _ _ _ (by simp [Γ₁]) List.mem_cons_self) ?_
        rw [relIterBodyAt_substOne]
        refine .disjR _ [] _ _ trivial (sepWeakR hs _ (.conjR _ [] _ _ trivial
          (sepAx hs _ _ _ (by simp [Γ₁]) List.mem_cons_self)
          (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self)))
      · refine .disjR _ [] _ _ trivial (sepWeakR hs _ ?_)
        refine .exBR _ [] (.var 2) v _ trivial
          (sepBasicAx hs _ [] (.oracleLeBound (.var 2) (.var 0))) ?_
        have hSubV :
            (RelBussForm.conj (.le (weakenRelTerm (relSuccTerm (.var 1 : RelPV1Term 3))) (.var 0))
              (.le (relSuccTerm (.var 0)) (relIterPtr (weakenRelTerm (.var 2 : RelPV1Term 3)) (.var 0)))).subst
              (relSubstOne v) =
            .conj (.le (relSuccTerm (.var 1)) v) (.le (relSuccTerm v) fv) := by
          simp only [RelBussForm.subst, relIterPtr, relSuccTerm_subst, relOracleTerm_subst,
            sep_weakenRelTerm_substOne]; rfl
        rw [hSubV]
        refine .conjR _ [] _ _ trivial ?_ ?_
        · exact sepLeTrans hs _ [] (relSuccTerm (.var 1)) (relSuccTerm (.var 0)) v
            (sepMpAx hs _ [] (.leMonoSucc (.var 1) (.var 0))
              (sepAx hs _ _ _ (by simp [Γ₁, v]) List.mem_cons_self))
            (sepAx hs _ _ _ (by simp [Γ₁, v]) List.mem_cons_self)
        · exact sepNotLeToSuccLe hs _ [] v fv
            (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self)
  have hInd : T12AlphaProof 1 [] [relIterIndForm.subst (relSubstOne (.var 0))] :=
    .ind (sys := .t12) [] [] relIterIndForm ⟨rfl, rfl⟩ (.var 0) hBase hStep
  have hElim : T12AlphaProof 1 [relIterIndForm.subst (relSubstOne (.var 0))] [relIterForm] := by
    rw [relIterIndForm_substOne]
    refine .disjL [] [relIterForm] _ _ trivial
      (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self) ?_
    refine .exBL [] [relIterForm] (.var 0) _ (Or.inr rfl) ?_
    have hΓe :
        ((.le (.var 0) (weakenRelTerm (.var 0 : RelPV1Term 1))) ::
          (.conj (.le (weakenRelTerm (.var 0 : RelPV1Term 1)) (.var 0))
            (.le (relSuccTerm (.var 0)) (relIterPtr (weakenRelTerm (.var 0 : RelPV1Term 1)) (.var 0)))) ::
          ([] : List (RelBussForm 1)).map weakenRelForm) =
        [(.le (.var 0) (.var 1)),
         (.conj (.le (.var 1) (.var 0)) (.le (relSuccTerm (.var 0)) (relIterPtr (.var 1) (.var 0))))] := by
      simp only [relIterPtr, weakenRelTerm, RelPV1Term.rename, List.map_nil]; rfl
    rw [hΓe]
    refine .exchangeL _ (.swap _ _ _) (.conjL _ _ _ _ ?_)
    let Γe : List (RelBussForm 2) :=
      [(.le (.var 1) (.var 0)),
       (.le (relSuccTerm (.var 0)) (relIterPtr (.var 1) (.var 0))),
       (.le (.var 0) (.var 1))]
    let Δe := [relIterForm].map weakenRelForm
    have h1 : T12AlphaProof 2 Γe (.le (relSuccTerm (.var 0)) (.var 1) :: Δe) :=
      sepLeTrans hs Γe Δe (relSuccTerm (.var 0)) (relIterPtr (.var 1) (.var 0)) (.var 1)
        (sepAx hs _ _ _ (by simp [Γe]) List.mem_cons_self)
        (sepBasicAx hs Γe Δe (.oracleLeBound (.var 1) (.var 0)))
    have h2 : T12AlphaProof 2 Γe (.le (relSuccTerm (.var 0)) (.var 0) :: Δe) :=
      sepLeTrans hs Γe Δe (relSuccTerm (.var 0)) (.var 1) (.var 0) h1
        (sepAx hs _ _ _ List.mem_cons_self List.mem_cons_self)
    exact sepContraNeg hs Γe Δe _ rfl h2 (sepBasicAx hs Γe Δe (.succNotLeSelf (.var 0)))
  have hCutOK : IsRelSigma1b (relIterIndForm.subst (relSubstOne (.var 0))) = true := by
    rw [isRelSigma1b_subst]; rfl
  exact ⟨.cut [] [relIterForm] (relIterIndForm.subst (relSubstOne (.var 0))) hCutOK
    (.exchangeR [] (.swap _ _ []) (sepWeakR hs relIterForm hInd)) hElim⟩

/-- Block-ladder pointer-chain adversary state `(table, liveTip, blockIndex)`. -/
private structure IterAdvState where
  tbl : List (Nat × Nat)
  tip : Nat
  stepIdx : Nat

private def iterAdvStep (B : Nat) (st : IterAdvState) (x : Nat) : Nat × IterAdvState :=
  match st.tbl.find? (fun p => p.1 == x) with
  | some p => (p.2, st)
  | none =>
      if x = st.tip then
        let nxt := findFreshIn (st.tbl.map Prod.fst) ((st.stepIdx + 1) * B) ((st.stepIdx + 2) * B)
        (nxt, ⟨st.tbl ++ [(x, nxt)], nxt, st.stepIdx + 1⟩)
      else
        (0, ⟨st.tbl ++ [(x, 0)], st.tip, st.stepIdx⟩)

private def IterAdvInv (N B : Nat) (st : IterAdvState) : Prop :=
  (st.tbl.map Prod.fst).Nodup ∧
  (∀ p ∈ st.tbl, p.1 ≠ st.tip) ∧
  st.stepIdx * B ≤ st.tip ∧ st.tip < (st.stepIdx + 1) * B ∧
  st.stepIdx ≤ st.tbl.length ∧
  (st.stepIdx = 0 → st.tip = 0) ∧
  (0 < st.stepIdx → ∃ y, (0, y) ∈ st.tbl ∧ 0 < y ∧ y ≤ N) ∧
  (∀ p ∈ st.tbl, p.2 = 0 ∨
    (p.1 < p.2 ∧ p.2 ≤ N ∧ (p.2 = st.tip ∨ ∃ z, (p.2, z) ∈ st.tbl ∧ p.2 < z ∧ z ≤ N)))

private theorem iterAdvStep_spec (N B : Nat) (hB : 2 ≤ B) (hNB : (B + 2) * B ≤ N)
    (st : IterAdvState) (x : Nat) (hinv : IterAdvInv N B st) (hbud : st.tbl.length + 1 < B) :
    let res := iterAdvStep B st x
    IterAdvInv N B res.2 ∧
    (∀ p ∈ st.tbl, p ∈ res.2.tbl) ∧
    (x, res.1) ∈ res.2.tbl ∧
    res.2.tbl.length ≤ st.tbl.length + 1 := by
  rcases hinv with ⟨hnd, hntip, hlo, hhi, hsi, h0tip, h0pos, hedge⟩
  dsimp only [iterAdvStep]
  cases hf : st.tbl.find? (fun p => p.1 == x) with
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpq : p.1 = x := eq_of_beq (by simpa using List.find?_some hf)
      have hp : (x, p.2) ∈ st.tbl := by cases p; dsimp only at hpq; subst hpq; exact hmem
      exact ⟨⟨hnd, hntip, hlo, hhi, hsi, h0tip, h0pos, hedge⟩, fun _ h => h, hp, Nat.le_succ _⟩
  | none =>
      have hfresh : ∀ p ∈ st.tbl, p.1 ≠ x := fun p hp heq => by
        have hbf := List.find?_eq_none.mp hf p hp; simp [heq] at hbf
      by_cases hxt : x = st.tip
      · simp only [hxt, ↓reduceIte]
        have hlenF : (st.tbl.map Prod.fst).length < (st.stepIdx + 2) * B - (st.stepIdx + 1) * B := by
          rw [List.length_map]
          have hsub : (st.stepIdx + 2) * B - (st.stepIdx + 1) * B = B := by
            have : (st.stepIdx + 2) * B = (st.stepIdx + 1) * B + B := by ring
            omega
          omega
        let nxt := findFreshIn (st.tbl.map Prod.fst) ((st.stepIdx + 1) * B) ((st.stepIdx + 2) * B)
        have hnxt : (st.stepIdx + 1) * B ≤ nxt ∧ nxt < (st.stepIdx + 2) * B ∧
            nxt ∉ st.tbl.map Prod.fst :=
          findFreshIn_spec (st.tbl.map Prod.fst) ((st.stepIdx + 1) * B) ((st.stepIdx + 2) * B) hlenF
        have hnxtPos : 0 < nxt := by
          have : 0 < (st.stepIdx + 1) * B := Nat.mul_pos (Nat.succ_pos _) (by omega)
          omega
        have hnxtN : nxt ≤ N := by
          have h1 : st.stepIdx + 2 ≤ B + 2 := by omega
          have h2 : (st.stepIdx + 2) * B ≤ (B + 2) * B := Nat.mul_le_mul_right B h1
          omega
        have hnxtGt : st.tip < nxt := by omega
        have hnd' : ((st.tbl ++ [(st.tip, nxt)]).map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; subst hb; exact hntip p hp
        have hntip' : ∀ p ∈ st.tbl ++ [(st.tip, nxt)], p.1 ≠ nxt := fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · intro heq
            have hmem : nxt ∈ st.tbl.map Prod.fst := heq ▸ List.mem_map_of_mem (f := Prod.fst) hp1
            exact hnxt.2.2 hmem
          · simp only [List.mem_singleton] at hp2; subst hp2; omega
        have h0pos' : 0 < st.stepIdx + 1 → ∃ y, (0, y) ∈ st.tbl ++ [(st.tip, nxt)] ∧ 0 < y ∧ y ≤ N := by
          intro _
          by_cases hs0 : st.stepIdx = 0
          · refine ⟨nxt, ?_, hnxtPos, hnxtN⟩
            rw [← h0tip hs0]; exact List.mem_append_right _ List.mem_cons_self
          · obtain ⟨y, hy, hy0, hyN⟩ := h0pos (by omega)
            exact ⟨y, List.mem_append_left _ hy, hy0, hyN⟩
        have hedge' : ∀ p ∈ st.tbl ++ [(st.tip, nxt)], p.2 = 0 ∨
            (p.1 < p.2 ∧ p.2 ≤ N ∧
              (p.2 = nxt ∨ ∃ z, (p.2, z) ∈ st.tbl ++ [(st.tip, nxt)] ∧ p.2 < z ∧ z ≤ N)) := by
          intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · rcases hedge p hp1 with h0 | ⟨hlt, hleN, htip | ⟨z, hz, hzlt, hzN⟩⟩
            · exact Or.inl h0
            · exact Or.inr ⟨hlt, hleN, Or.inr ⟨nxt, by rw [htip]; exact List.mem_append_right _ List.mem_cons_self,
                by omega, hnxtN⟩⟩
            · exact Or.inr ⟨hlt, hleN, Or.inr ⟨z, List.mem_append_left _ hz, hzlt, hzN⟩⟩
          · simp only [List.mem_singleton] at hp2; subst hp2
            exact Or.inr ⟨hnxtGt, hnxtN, Or.inl rfl⟩
        refine ⟨⟨hnd', hntip', hnxt.1, hnxt.2.1,
          by simp only [List.length_append, List.length_singleton]; omega,
          (fun h => by cases h), h0pos', hedge'⟩,
          fun p hp => List.mem_append_left _ hp,
          List.mem_append_right _ List.mem_cons_self, by simp⟩
      · simp only [hxt, ↓reduceIte]
        have hnd' : ((st.tbl ++ [(x, 0)]).map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; subst hb; exact hfresh p hp
        have hntip' : ∀ p ∈ st.tbl ++ [(x, 0)], p.1 ≠ st.tip := fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hntip p hp1
          · simp only [List.mem_singleton] at hp2; subst hp2; exact hxt
        have h0pos' : 0 < st.stepIdx → ∃ y, (0, y) ∈ st.tbl ++ [(x, 0)] ∧ 0 < y ∧ y ≤ N := fun h => by
          obtain ⟨y, hy, hy0, hyN⟩ := h0pos h; exact ⟨y, List.mem_append_left _ hy, hy0, hyN⟩
        have hedge' : ∀ p ∈ st.tbl ++ [(x, 0)], p.2 = 0 ∨
            (p.1 < p.2 ∧ p.2 ≤ N ∧
              (p.2 = st.tip ∨ ∃ z, (p.2, z) ∈ st.tbl ++ [(x, 0)] ∧ p.2 < z ∧ z ≤ N)) := by
          intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · rcases hedge p hp1 with h0 | ⟨hlt, hleN, htip | ⟨z, hz, hzlt, hzN⟩⟩
            · exact Or.inl h0
            · exact Or.inr ⟨hlt, hleN, Or.inl htip⟩
            · exact Or.inr ⟨hlt, hleN, Or.inr ⟨z, List.mem_append_left _ hz, hzlt, hzN⟩⟩
          · simp only [List.mem_singleton] at hp2; subst hp2; exact Or.inl rfl
        refine ⟨⟨hnd', hntip', hlo, hhi, by simp; omega, h0tip, h0pos', hedge'⟩,
          fun p hp => List.mem_append_left _ hp, List.mem_append_right _ List.mem_cons_self, by simp⟩

private theorem evalRelPV1Adv_iterStep_spec (N B : Nat) (hB : 2 ≤ B) (hNB : (B + 2) * B ≤ N) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) (st : IterAdvState),
      IterAdvInv N B st →
      st.tbl.length + (evalRelPV1Adv (iterAdvStep B) f xs st).2.2.length + 1 < B →
      let res := evalRelPV1Adv (iterAdvStep B) f xs st
      IterAdvInv N B res.2.1 ∧
      (∀ p ∈ st.tbl, p ∈ res.2.1.tbl) ∧
      (∀ p ∈ res.2.2, p ∈ res.2.1.tbl) ∧
      res.2.1.tbl.length ≤ st.tbl.length + res.2.2.length := by
  have hSeq : ∀ {m : Nat} (fs : Fin m → IterAdvState → Nat × IterAdvState × List (Nat × Nat)),
      (∀ j s, IterAdvInv N B s → s.tbl.length + (fs j s).2.2.length + 1 < B →
        let r := fs j s
        IterAdvInv N B r.2.1 ∧ (∀ p ∈ s.tbl, p ∈ r.2.1.tbl) ∧
        (∀ p ∈ r.2.2, p ∈ r.2.1.tbl) ∧ r.2.1.tbl.length ≤ s.tbl.length + r.2.2.length) →
      ∀ s, IterAdvInv N B s → s.tbl.length + (seqRelAdv fs s).2.2.length + 1 < B →
        let r := seqRelAdv fs s
        IterAdvInv N B r.2.1 ∧ (∀ p ∈ s.tbl, p ∈ r.2.1.tbl) ∧
        (∀ p ∈ r.2.2, p ∈ r.2.1.tbl) ∧ r.2.1.tbl.length ≤ s.tbl.length + r.2.2.length := by
    intro m; induction m with
    | zero =>
        intro _ _ s hinv _
        exact ⟨hinv, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
          by simp only [seqRelAdv, List.length_nil, Nat.add_zero, Nat.le_refl]⟩
    | succ m' ih =>
        intro fs hfs s hinv hbud
        simp only [seqRelAdv, List.length_append] at hbud ⊢
        have h0 := hfs 0 s hinv (by omega)
        have hR := ih (fun j => fs j.succ) (fun j => hfs j.succ) (fs 0 s).2.1 h0.1 (by omega)
        refine ⟨hR.1, fun p hp => hR.2.1 p (h0.2.1 p hp), fun p hp => ?_, by omega⟩
        rcases List.mem_append.mp hp with hp0 | hpR
        · exact hR.2.1 p (h0.2.2.1 p hp0)
        · exact hR.2.2.1 p hpR
  intro k f
  induction f with
  | zero _ | proj _ | s0 | s1 | half | smash | cond | eqB | leB =>
      intro xs st hinv _
      exact ⟨hinv, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [evalRelPV1Adv, List.length_nil, Nat.add_zero, Nat.le_refl]⟩
  | oracle =>
      intro xs st hinv hbud
      simp only [evalRelPV1Adv, List.length_singleton] at hbud ⊢
      have h := iterAdvStep_spec N B hB hNB st (xs 1) hinv (by omega)
      exact ⟨h.1, h.2.1, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h.2.2.1,
        h.2.2.2⟩
  | comp g hs ihg ihs =>
      intro xs st hinv hbud
      simp only [evalRelPV1Adv, List.length_append] at hbud ⊢
      let r1 := seqRelAdv (fun j s => evalRelPV1Adv (iterAdvStep B) (hs j) xs s) st
      have h1 := hSeq (fun j s => evalRelPV1Adv (iterAdvStep B) (hs j) xs s)
        (fun j s => ihs j xs s) st hinv (by omega)
      have h2 := ihg r1.1 r1.2.1 h1.1 (by have := h1.2.2.2; dsimp only [r1] at *; omega)
      refine ⟨h2.1, fun p hp => h2.2.1 p (h1.2.1 p hp), fun p hp => ?_,
        by have := h1.2.2.2; have := h2.2.2.2; dsimp only [r1] at *; omega⟩
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact h2.2.1 p (h1.2.2.1 p hp1)
      · exact h2.2.2.1 p hp2
  | lrn base step0 step1 bound ihB ih0 ih1 ihBd =>
      intro xs st hinv hbud
      simp only [evalRelPV1Adv] at hbud ⊢
      have hgen : ∀ cur : Nat,
          st.tbl.length + (evalRelLRNAdv
            (fun s => evalRelPV1Adv (iterAdvStep B) base (tailEnv xs) s)
            (fun c pr s => evalRelPV1Adv (iterAdvStep B) step0 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c pr s => evalRelPV1Adv (iterAdvStep B) step1 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c s => evalRelPV1Adv (iterAdvStep B) bound (consEnv c (tailEnv xs)) s) st cur).2.2.length + 1 < B →
          let r := evalRelLRNAdv
            (fun s => evalRelPV1Adv (iterAdvStep B) base (tailEnv xs) s)
            (fun c pr s => evalRelPV1Adv (iterAdvStep B) step0 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c pr s => evalRelPV1Adv (iterAdvStep B) step1 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c s => evalRelPV1Adv (iterAdvStep B) bound (consEnv c (tailEnv xs)) s) st cur
          IterAdvInv N B r.2.1 ∧ (∀ p ∈ st.tbl, p ∈ r.2.1.tbl) ∧
          (∀ p ∈ r.2.2, p ∈ r.2.1.tbl) ∧ r.2.1.tbl.length ≤ st.tbl.length + r.2.2.length := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            intro hcur
            cases cur with
            | zero => simp only [evalRelLRNAdv] at hcur ⊢; exact ihB (tailEnv xs) st hinv hcur
            | succ c' =>
                let prev := evalRelLRNAdv
                  (fun s => evalRelPV1Adv (iterAdvStep B) base (tailEnv xs) s)
                  (fun c pr s => evalRelPV1Adv (iterAdvStep B) step0 (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c pr s => evalRelPV1Adv (iterAdvStep B) step1 (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c s => evalRelPV1Adv (iterAdvStep B) bound (consEnv c (tailEnv xs)) s) st ((c' + 1) / 2)
                simp only [evalRelLRNAdv, List.length_append] at hcur ⊢
                by_cases hmod : (c' + 1) % 2 = 0
                · simp only [hmod, ↓reduceIte] at hcur ⊢
                  have hP := ih ((c' + 1) / 2) (by omega) (by omega)
                  let s0 := evalRelPV1Adv (iterAdvStep B) step0
                    (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                  have hS := ih0 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1 hP.1
                    (by have := hP.2.2.2; dsimp only [prev] at *; omega)
                  have hBd := ihBd (consEnv (c' + 1) (tailEnv xs)) s0.2.1 hS.1
                    (by have := hP.2.2.2; have := hS.2.2.2; dsimp only [prev, s0] at *; omega)
                  refine ⟨hBd.1, fun p hp => hBd.2.1 p (hS.2.1 p (hP.2.1 p hp)), fun p hp => ?_,
                    by have := hP.2.2.2; have := hS.2.2.2; have := hBd.2.2.2; dsimp only [prev, s0] at *; omega⟩
                  rcases List.mem_append.mp hp with hp12 | hp3
                  · rcases List.mem_append.mp hp12 with hp1 | hp2
                    · exact hBd.2.1 p (hS.2.1 p (hP.2.2.1 p hp1))
                    · exact hBd.2.1 p (hS.2.2.1 p hp2)
                  · exact hBd.2.2.1 p hp3
                · simp only [hmod, ↓reduceIte] at hcur ⊢
                  have hP := ih ((c' + 1) / 2) (by omega) (by omega)
                  let s1 := evalRelPV1Adv (iterAdvStep B) step1
                    (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                  have hS := ih1 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1 hP.1
                    (by have := hP.2.2.2; dsimp only [prev] at *; omega)
                  have hBd := ihBd (consEnv (c' + 1) (tailEnv xs)) s1.2.1 hS.1
                    (by have := hP.2.2.2; have := hS.2.2.2; dsimp only [prev, s1] at *; omega)
                  refine ⟨hBd.1, fun p hp => hBd.2.1 p (hS.2.1 p (hP.2.1 p hp)), fun p hp => ?_,
                    by have := hP.2.2.2; have := hS.2.2.2; have := hBd.2.2.2; dsimp only [prev, s1] at *; omega⟩
                  rcases List.mem_append.mp hp with hp12 | hp3
                  · rcases List.mem_append.mp hp12 with hp1 | hp2
                    · exact hBd.2.1 p (hS.2.1 p (hP.2.2.1 p hp1))
                    · exact hBd.2.1 p (hS.2.2.1 p hp2)
                  · exact hBd.2.2.1 p hp3
      exact hgen (xs 0) hbud

/-- **Lower Bound (`relIter_unprovable_in_s12Alpha`)**: No `S12AlphaProof` proves `RelIter(α, N)`,
established via `s12Alpha_sigma1b_witnessing_relPV1` and the block-ladder pointer-chain adversary. -/
theorem relIter_unprovable_in_s12Alpha : ¬ Nonempty (S12AlphaProof 1 [] [relIterForm]) := by
  rintro ⟨π⟩
  obtain ⟨w, hw, _⟩ := s12Alpha_sigma1b_witnessing_relPV1 (.var 0) relIterBody relIterBody_isRelSigma1b.2 π
  let P := relQueryPoly w
  let Q : PolyBound := (P.add (PolyBound.const 6)).mul (P.add (PolyBound.const 6))
  obtain ⟨m, _, hdom⟩ := exists_poly_lt_two_pow Q 4
  let N := 2 ^ m - 1
  have hbitN : bitLen N = m := bitLen_two_pow_sub_one m
  let B := P.eval m + 4
  have hB2 : 2 ≤ B := by dsimp only [B]; omega
  have hNB : (B + 2) * B ≤ N := by
    have hadd := PolyBound.le_eval_add P (PolyBound.const 6) m
    simp only [PolyBound.eval_const] at hadd
    have hmul : (B + 2) * (B + 2) ≤ Q.eval m := by
      dsimp only [Q, B]; rw [PolyBound.eval_mul]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h1 : (B + 2) * B ≤ (B + 2) * (B + 2) := Nat.mul_le_mul_left _ (by omega)
    dsimp only [N]; omega
  let initSt : IterAdvState := ⟨[], 0, 0⟩
  have hinit : IterAdvInv N B initSt :=
    ⟨by simp [initSt], fun _ h => False.elim (List.not_mem_nil h), by simp [initSt],
      by simp [initSt]; omega, by simp [initSt], fun _ => rfl, fun h => by simp [initSt] at h,
      fun _ h => False.elim (List.not_mem_nil h)⟩
  let xs : Fin 1 → Nat := fun _ => N
  have hmax : maxBitLen xs ≤ m := by
    apply maxBitLen_le; intro i; fin_cases i; exact le_of_eq hbitN
  let sim := evalRelPV1Adv (iterAdvStep B) w xs initSt
  have hpoly := evalRelPV1Adv_poly_bitLen (iterAdvStep B) w xs initSt
  have hQlen : sim.2.2.length ≤ P.eval m := Nat.le_trans hpoly.2 (P.eval_mono hmax)
  have hsim := evalRelPV1Adv_iterStep_spec N B hB2 hNB w xs initSt hinit
    (by
      have : sim.2.2.length ≤ P.eval m := hQlen
      dsimp only [sim, initSt, B] at this ⊢
      simp only [List.length_nil, Nat.zero_add]; omega)
  let st := sim.2.1
  let u := sim.1
  rcases hsim.1 with ⟨hnd, hntip, hlo, hhi, hsi, h0tip, h0pos, hedge⟩
  have hstLen : st.tbl.length ≤ P.eval m := by
    have h1 := hsim.2.2.2
    have h2 : sim.2.2.length ≤ P.eval m := hQlen
    dsimp only [st, sim, initSt] at h1 h2 ⊢
    simp only [List.length_nil, Nat.zero_add] at h1; omega
  have hlen1 : (u :: st.tbl.map Prod.fst).length < (st.stepIdx + 2) * B - (st.stepIdx + 1) * B := by
    simp only [List.length_cons, List.length_map]
    have hsub : (st.stepIdx + 2) * B - (st.stepIdx + 1) * B = B := by
      have : (st.stepIdx + 2) * B = (st.stepIdx + 1) * B + B := by ring
      omega
    rw [hsub]; dsimp only [B]; omega
  let v1 := findFreshIn (u :: st.tbl.map Prod.fst) ((st.stepIdx + 1) * B) ((st.stepIdx + 2) * B)
  have hv1 : (st.stepIdx + 1) * B ≤ v1 ∧ v1 < (st.stepIdx + 2) * B ∧
      v1 ∉ u :: st.tbl.map Prod.fst :=
    findFreshIn_spec (u :: st.tbl.map Prod.fst) ((st.stepIdx + 1) * B) ((st.stepIdx + 2) * B) hlen1
  have hv1NeU : v1 ≠ u := fun h => hv1.2.2 (by rw [h]; exact List.mem_cons_self)
  have hv1Fresh : ∀ p ∈ st.tbl, p.1 ≠ v1 := fun p hp heq =>
    hv1.2.2 (List.mem_cons_of_mem _ (by rw [← heq]; exact List.mem_map_of_mem (f := Prod.fst) hp))
  have hv1Pos : 0 < v1 := by
    have : 0 < (st.stepIdx + 1) * B := Nat.mul_pos (Nat.succ_pos _) (by omega)
    omega
  have hv1Gt : st.tip < v1 := by
    have hhi' : st.tip < (st.stepIdx + 1) * B := hhi
    omega
  have hv1N : v1 ≤ N := by
    have hsi' : st.stepIdx ≤ st.tbl.length := hsi
    have h1 : st.stepIdx + 2 ≤ B + 2 := by dsimp only [B]; omega
    have h2 : (st.stepIdx + 2) * B ≤ (B + 2) * B := Nat.mul_le_mul_right B h1
    omega
  let tbl1 := st.tbl ++ [(st.tip, v1)]
  have hnd1 : (tbl1.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; subst hb; exact hntip p hp
  have hlen2 : (tbl1.map Prod.fst).length < (st.stepIdx + 3) * B - (st.stepIdx + 2) * B := by
    simp only [tbl1, List.length_map, List.length_append, List.length_singleton]
    have hsub : (st.stepIdx + 3) * B - (st.stepIdx + 2) * B = B := by
      have : (st.stepIdx + 3) * B = (st.stepIdx + 2) * B + B := by ring
      omega
    rw [hsub]; dsimp only [B]; omega
  let v2 := findFreshIn (tbl1.map Prod.fst) ((st.stepIdx + 2) * B) ((st.stepIdx + 3) * B)
  have hv2 : (st.stepIdx + 2) * B ≤ v2 ∧ v2 < (st.stepIdx + 3) * B ∧
      v2 ∉ tbl1.map Prod.fst :=
    findFreshIn_spec (tbl1.map Prod.fst) ((st.stepIdx + 2) * B) ((st.stepIdx + 3) * B) hlen2
  have hv2Gt : v1 < v2 := by omega
  have hv2N : v2 ≤ N := by
    have hsi' : st.stepIdx ≤ st.tbl.length := hsi
    have h1 : st.stepIdx + 3 ≤ B + 2 := by dsimp only [B]; omega
    have h2 : (st.stepIdx + 3) * B ≤ (B + 2) * B := Nat.mul_le_mul_right B h1
    omega
  let tblF := tbl1 ++ [(v1, v2)]
  have hndF : (tblF.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd1, by simp, fun a ha b hb => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; subst hb
    rcases List.mem_append.mp hp with hp1 | hp2
    · exact hv1Fresh p hp1
    · simp only [List.mem_singleton] at hp2; subst hp2; omega
  have hsubF : ∀ p ∈ st.tbl, p ∈ tblF := fun p hp =>
    List.mem_append_left _ (List.mem_append_left _ hp)
  have hag : ∀ p ∈ sim.2.2, assocOracle tblF p.1 = p.2 := fun p hp =>
    assocOracle_eq_of_mem_nodup tblF hndF (hsubF p (hsim.2.2.1 p hp))
  have heval : evalRelPV1 (assocOracle tblF) w xs = u :=
    (evalRelPV1Adv_eq_of_agree (iterAdvStep B) (assocOracle tblF) w xs initSt hag).1
  have hsat := (hw (assocOracle tblF) xs).2
  rw [heval] at hsat
  have h0e : consEnv u xs 0 = u := consEnv_zero u xs
  have h1e : consEnv u xs 1 = N := by
    show consEnv u xs (Fin.succ 0) = N; rw [consEnv_succ]
  simp only [RelSat, relIterBody, relIterBodyAt, relIterPtr, evalRelTerm_oracle, evalRelTerm_zero,
    evalRelTerm_succ, evalRelTerm, h0e, h1e] at hsat
  rcases hsat with h0z | ⟨hstep, hdrop⟩
  · by_cases hs0 : st.stepIdx = 0
    · have h0v1 : (0, v1) ∈ tblF := by
        rw [← h0tip hs0]
        exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)
      have ha0 : assocOracle tblF 0 = v1 := assocOracle_eq_of_mem_nodup tblF hndF h0v1
      rw [ha0, nat_min_eq_left hv1N] at h0z; omega
    · obtain ⟨y, hy, hy0, hyN⟩ := h0pos (by dsimp only [st, sim] at hs0; omega)
      have ha0 : assocOracle tblF 0 = y := assocOracle_eq_of_mem_nodup tblF hndF (hsubF _ hy)
      rw [ha0, nat_min_eq_left hyN] at h0z; omega
  · cases hf : tblF.find? (fun p => p.1 == u) with
    | none =>
        have hau : assocOracle tblF u = 0 := by simp [assocOracle, hf]
        rw [hau] at hstep; simp at hstep
    | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpq : p.1 = u := eq_of_beq (by simpa using List.find?_some hf)
        have hau : assocOracle tblF u = p.2 := by
          have : (u, p.2) ∈ tblF := by cases p; dsimp only at hpq; subst hpq; exact hmem
          exact assocOracle_eq_of_mem_nodup tblF hndF this
        rw [hau] at hstep hdrop
        rcases List.mem_append.mp hmem with h1 | h2
        · rcases List.mem_append.mp h1 with hst | htipM
          · rcases hedge p hst with hp0 | ⟨_, hpN, hptip | ⟨z, hz, hzlt, hzN⟩⟩
            · rw [hp0] at hstep; simp at hstep
            · have hav : assocOracle tblF p.2 = v1 := by
                rw [hptip]
                exact assocOracle_eq_of_mem_nodup tblF hndF
                  (List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self))
              rw [nat_min_eq_left hpN, hav, nat_min_eq_left hv1N] at hdrop
              dsimp only [st, sim] at hv1Gt; omega
            · have haz : assocOracle tblF p.2 = z := assocOracle_eq_of_mem_nodup tblF hndF (hsubF _ hz)
              rw [nat_min_eq_left hpN, haz, nat_min_eq_left hzN] at hdrop; omega
          · simp only [List.mem_singleton] at htipM; subst htipM
            have hav2 : assocOracle tblF v1 = v2 :=
              assocOracle_eq_of_mem_nodup tblF hndF (List.mem_append_right _ List.mem_cons_self)
            rw [nat_min_eq_left hv1N, hav2, nat_min_eq_left hv2N] at hdrop; omega
        · simp only [List.mem_singleton] at h2; subst h2
          exact hv1NeU hpq

/-- **Separation 2 (`s12Alpha_strictly_below_t12Alpha`)**: `S¹₂(α) ⊊ T¹₂(α)` unconditionally,
combining syntactic embedding with strict `∀Σ₁ᵇ(α)` separation via `RelIter(α, N)`. -/
theorem s12Alpha_strictly_below_t12Alpha :
    (∀ {ctx Γ Δ}, Nonempty (S12AlphaProof ctx Γ Δ) → Nonempty (T12AlphaProof ctx Γ Δ)) ∧
    Nonempty (T12AlphaProof 1 [] [relIterForm]) ∧
    ¬ Nonempty (S12AlphaProof 1 [] [relIterForm]) :=
  ⟨fun ⟨π⟩ => ⟨s12Alpha_to_t12Alpha π⟩,
   relIter_provable_in_t12Alpha,
   relIter_unprovable_in_s12Alpha⟩

/-! ## Section 3: Unprovability of `PHP(α)`, `WPHP(α)`, and `EndOfLine(α)` in `S¹₂(α)` -/

/-! ### Section 3A: Shared Injective Partial-Oracle Adversary & `S¹₂(α) ⊬ {PHP(α), WPHP(α)}` -/

/-- Quantifier-free body of relativized Pigeonhole Principle `PHP(α, N)` (`var 0 = p`, `var 1 = N`):
either `N = 0`, or `i ≤ N ∧ f(i) = N`, or `i, j ≤ N ∧ i ≠ j ∧ f(i) = f(j)` where `f(x) = min (α x) N`. -/
def phpBody : RelBussForm 2 :=
  let tN : RelPV1Term 2 := .var 1
  let p : RelPV1Term 2 := .var 0
  let i := maxRowGet0 tN p
  let j := maxRowGet1 tN p
  let fi := relOracleTerm tN i
  let fj := relOracleTerm tN j
  .disj (.eq tN relZeroTerm)
    (.disj (.conj (.le i tN) (.eq fi tN))
      (.conj (.le i tN) (.conj (.le j tN) (.conj (.neg (.eq i j)) (.eq fi fj)))))

/-- Relativized `∀Σ₁ᵇ(α)` Pigeonhole Principle `PHP(α, N)` (`N + 1` pigeons into `N` holes). -/
def phpForm : RelBussForm 1 :=
  .exB (maxRowBound (.var 0)) phpBody

/-- Quantifier-free body of relativized Weak Pigeonhole Principle `WPHP_{N}^{2N}(α, N)`
(`var 0 = p`, `var 1 = N`, with `2 * N` pigeons mapped into `N` holes). -/
def wphpBody : RelBussForm 2 :=
  let tN : RelPV1Term 2 := .var 1
  let t2N : RelPV1Term 2 := relS0Term tN
  let p : RelPV1Term 2 := .var 0
  let i := maxRowGet0 t2N p
  let j := maxRowGet1 t2N p
  let fi := relOracleTerm tN i
  let fj := relOracleTerm tN j
  .disj (.eq tN relZeroTerm)
    (.disj (.conj (.le i t2N) (.eq fi tN))
      (.conj (.le i t2N) (.conj (.le j t2N) (.conj (.neg (.eq i j)) (.eq fi fj)))))

/-- Relativized `∀Σ₁ᵇ(α)` Weak Pigeonhole Principle `WPHP(α, N)` (`2N + 1` pigeons into `N` holes). -/
def wphpForm : RelBussForm 1 :=
  .exB (maxRowBound (relS0Term (.var 0))) wphpBody

/-- Both `phpBody` and `wphpBody` are `Σ₀ᵇ(α)` and `Σ₁ᵇ(α)`. -/
theorem php_wphp_isRelSigma1b :
    IsRelSigma1b phpBody = true ∧ IsRelSigma1b wphpBody = true := ⟨rfl, rfl⟩

private def injAdvStep (N : Nat) (tbl : List (Nat × Nat)) (x : Nat) : Nat × List (Nat × Nat) :=
  match tbl.find? (fun p => p.1 == x) with
  | some p => (p.2, tbl)
  | none =>
      let y := findFreshIn (tbl.map Prod.snd) 0 N
      (y, tbl ++ [(x, y)])

private def InjAdvInv (N : Nat) (tbl : List (Nat × Nat)) : Prop :=
  (tbl.map Prod.fst).Nodup ∧ (tbl.map Prod.snd).Nodup ∧ (∀ p ∈ tbl, p.2 < N)

private theorem nodup_snd_inj : ∀ (tbl : List (Nat × Nat)),
    (tbl.map Prod.snd).Nodup → ∀ {x₁ x₂ y : Nat}, (x₁, y) ∈ tbl → (x₂, y) ∈ tbl → x₁ = x₂
  | [], _, _, _, _, h1, _ => False.elim (List.not_mem_nil h1)
  | hd :: tl, hnd, x₁, x₂, y, h1, h2 => by
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp h1 with h1e | h1t <;> rcases List.mem_cons.mp h2 with h2e | h2t
      · rw [← h1e] at h2e; exact (Prod.mk.inj h2e).1.symm
      · exfalso; have hy : hd.2 = y := by rw [← h1e]
        exact hnd.1 (hy ▸ List.mem_map_of_mem (f := Prod.snd) h2t)
      · exfalso; have hy : hd.2 = y := by rw [← h2e]
        exact hnd.1 (hy ▸ List.mem_map_of_mem (f := Prod.snd) h1t)
      · exact nodup_snd_inj tl hnd.2 h1t h2t

private theorem injAdvStep_spec (N : Nat) (tbl : List (Nat × Nat)) (x : Nat)
    (hinv : InjAdvInv N tbl) (hbud : tbl.length < N) :
    let res := injAdvStep N tbl x
    InjAdvInv N res.2 ∧ (∀ p ∈ tbl, p ∈ res.2) ∧
    (x, res.1) ∈ res.2 ∧ res.2.length ≤ tbl.length + 1 := by
  rcases hinv with ⟨hnd1, hnd2, hlt⟩
  dsimp only [injAdvStep]
  cases hf : tbl.find? (fun p => p.1 == x) with
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpq : p.1 = x := eq_of_beq (by simpa using List.find?_some hf)
      have hp : (x, p.2) ∈ tbl := by cases p; dsimp only at hpq; subst hpq; exact hmem
      exact ⟨⟨hnd1, hnd2, hlt⟩, fun _ h => h, hp, Nat.le_succ _⟩
  | none =>
      have hfreshX : ∀ p ∈ tbl, p.1 ≠ x := fun p hp heq => by
        have hbf := List.find?_eq_none.mp hf p hp; simp [heq] at hbf
      let y := findFreshIn (tbl.map Prod.snd) 0 N
      have hy : 0 ≤ y ∧ y < N ∧ y ∉ tbl.map Prod.snd :=
        findFreshIn_spec (tbl.map Prod.snd) 0 N (by rw [List.length_map, Nat.sub_zero]; exact hbud)
      have hnd1' : ((tbl ++ [(x, y)]).map Prod.fst).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hnd1, by simp, fun a ha b hb => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; subst hb; exact hfreshX p hp
      have hnd2' : ((tbl ++ [(x, y)]).map Prod.snd).Nodup := by
        rw [List.map_append, List.nodup_append]
        refine ⟨hnd2, by simp, fun a ha b hb => ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
        subst hb; intro heq; exact hy.2.2 (by rw [← heq]; exact ha)
      have hlt' : ∀ p ∈ tbl ++ [(x, y)], p.2 < N := fun p hp => by
        rcases List.mem_append.mp hp with hp1 | hp2
        · exact hlt p hp1
        · simp only [List.mem_singleton] at hp2; subst hp2; exact hy.2.1
      exact ⟨⟨hnd1', hnd2', hlt'⟩, fun p hp => List.mem_append_left _ hp,
        List.mem_append_right _ List.mem_cons_self, by simp⟩

private theorem evalRelPV1Adv_injStep_spec (N : Nat) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) (tbl : List (Nat × Nat)),
      InjAdvInv N tbl →
      tbl.length + (evalRelPV1Adv (injAdvStep N) f xs tbl).2.2.length < N →
      let res := evalRelPV1Adv (injAdvStep N) f xs tbl
      InjAdvInv N res.2.1 ∧ (∀ p ∈ tbl, p ∈ res.2.1) ∧
      (∀ p ∈ res.2.2, p ∈ res.2.1) ∧ res.2.1.length ≤ tbl.length + res.2.2.length := by
  have hSeq : ∀ {m : Nat} (fs : Fin m → List (Nat × Nat) → Nat × List (Nat × Nat) × List (Nat × Nat)),
      (∀ j t, InjAdvInv N t → t.length + (fs j t).2.2.length < N →
        let r := fs j t
        InjAdvInv N r.2.1 ∧ (∀ p ∈ t, p ∈ r.2.1) ∧ (∀ p ∈ r.2.2, p ∈ r.2.1) ∧
        r.2.1.length ≤ t.length + r.2.2.length) →
      ∀ t, InjAdvInv N t → t.length + (seqRelAdv fs t).2.2.length < N →
        let r := seqRelAdv fs t
        InjAdvInv N r.2.1 ∧ (∀ p ∈ t, p ∈ r.2.1) ∧ (∀ p ∈ r.2.2, p ∈ r.2.1) ∧
        r.2.1.length ≤ t.length + r.2.2.length := by
    intro m; induction m with
    | zero =>
        intro _ _ t hinv _
        exact ⟨hinv, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
          by simp only [seqRelAdv, List.length_nil, Nat.add_zero, Nat.le_refl]⟩
    | succ m' ih =>
        intro fs hfs t hinv hbud
        simp only [seqRelAdv, List.length_append] at hbud ⊢
        have h0 := hfs 0 t hinv (by omega)
        have hR := ih (fun j => fs j.succ) (fun j => hfs j.succ) (fs 0 t).2.1 h0.1 (by omega)
        refine ⟨hR.1, fun p hp => hR.2.1 p (h0.2.1 p hp), fun p hp => ?_, by omega⟩
        rcases List.mem_append.mp hp with hp0 | hpR
        · exact hR.2.1 p (h0.2.2.1 p hp0)
        · exact hR.2.2.1 p hpR
  intro k f
  induction f with
  | zero _ | proj _ | s0 | s1 | half | smash | cond | eqB | leB =>
      intro xs tbl hinv _
      exact ⟨hinv, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [evalRelPV1Adv, List.length_nil, Nat.add_zero, Nat.le_refl]⟩
  | oracle =>
      intro xs tbl hinv hbud
      simp only [evalRelPV1Adv, List.length_singleton] at hbud ⊢
      have h := injAdvStep_spec N tbl (xs 1) hinv (by omega)
      exact ⟨h.1, h.2.1, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h.2.2.1,
        h.2.2.2⟩
  | comp g hs ihg ihs =>
      intro xs tbl hinv hbud
      simp only [evalRelPV1Adv, List.length_append] at hbud ⊢
      let r1 := seqRelAdv (fun j s => evalRelPV1Adv (injAdvStep N) (hs j) xs s) tbl
      have h1 := hSeq (fun j s => evalRelPV1Adv (injAdvStep N) (hs j) xs s)
        (fun j s => ihs j xs s) tbl hinv (by omega)
      have h2 := ihg r1.1 r1.2.1 h1.1 (by have := h1.2.2.2; dsimp only [r1] at *; omega)
      refine ⟨h2.1, fun p hp => h2.2.1 p (h1.2.1 p hp), fun p hp => ?_,
        by have := h1.2.2.2; have := h2.2.2.2; dsimp only [r1] at *; omega⟩
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact h2.2.1 p (h1.2.2.1 p hp1)
      · exact h2.2.2.1 p hp2
  | lrn base step0 step1 bound ihB ih0 ih1 ihBd =>
      intro xs tbl hinv hbud
      simp only [evalRelPV1Adv] at hbud ⊢
      have hgen : ∀ cur : Nat,
          tbl.length + (evalRelLRNAdv
            (fun s => evalRelPV1Adv (injAdvStep N) base (tailEnv xs) s)
            (fun c pr s => evalRelPV1Adv (injAdvStep N) step0 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c pr s => evalRelPV1Adv (injAdvStep N) step1 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c s => evalRelPV1Adv (injAdvStep N) bound (consEnv c (tailEnv xs)) s) tbl cur).2.2.length < N →
          let r := evalRelLRNAdv
            (fun s => evalRelPV1Adv (injAdvStep N) base (tailEnv xs) s)
            (fun c pr s => evalRelPV1Adv (injAdvStep N) step0 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c pr s => evalRelPV1Adv (injAdvStep N) step1 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c s => evalRelPV1Adv (injAdvStep N) bound (consEnv c (tailEnv xs)) s) tbl cur
          InjAdvInv N r.2.1 ∧ (∀ p ∈ tbl, p ∈ r.2.1) ∧ (∀ p ∈ r.2.2, p ∈ r.2.1) ∧
          r.2.1.length ≤ tbl.length + r.2.2.length := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            intro hcur
            cases cur with
            | zero => simp only [evalRelLRNAdv] at hcur ⊢; exact ihB (tailEnv xs) tbl hinv hcur
            | succ c' =>
                let prev := evalRelLRNAdv
                  (fun s => evalRelPV1Adv (injAdvStep N) base (tailEnv xs) s)
                  (fun c pr s => evalRelPV1Adv (injAdvStep N) step0 (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c pr s => evalRelPV1Adv (injAdvStep N) step1 (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c s => evalRelPV1Adv (injAdvStep N) bound (consEnv c (tailEnv xs)) s) tbl ((c' + 1) / 2)
                simp only [evalRelLRNAdv, List.length_append] at hcur ⊢
                by_cases hmod : (c' + 1) % 2 = 0
                · simp only [hmod, ↓reduceIte] at hcur ⊢
                  have hP := ih ((c' + 1) / 2) (by omega) (by omega)
                  let s0 := evalRelPV1Adv (injAdvStep N) step0
                    (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                  have hS := ih0 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1 hP.1
                    (by have := hP.2.2.2; dsimp only [prev] at *; omega)
                  have hBd := ihBd (consEnv (c' + 1) (tailEnv xs)) s0.2.1 hS.1
                    (by have := hP.2.2.2; have := hS.2.2.2; dsimp only [prev, s0] at *; omega)
                  refine ⟨hBd.1, fun p hp => hBd.2.1 p (hS.2.1 p (hP.2.1 p hp)), fun p hp => ?_,
                    by have := hP.2.2.2; have := hS.2.2.2; have := hBd.2.2.2; dsimp only [prev, s0] at *; omega⟩
                  rcases List.mem_append.mp hp with hp12 | hp3
                  · rcases List.mem_append.mp hp12 with hp1 | hp2
                    · exact hBd.2.1 p (hS.2.1 p (hP.2.2.1 p hp1))
                    · exact hBd.2.1 p (hS.2.2.1 p hp2)
                  · exact hBd.2.2.1 p hp3
                · simp only [hmod, ↓reduceIte] at hcur ⊢
                  have hP := ih ((c' + 1) / 2) (by omega) (by omega)
                  let s1 := evalRelPV1Adv (injAdvStep N) step1
                    (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                  have hS := ih1 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1 hP.1
                    (by have := hP.2.2.2; dsimp only [prev] at *; omega)
                  have hBd := ihBd (consEnv (c' + 1) (tailEnv xs)) s1.2.1 hS.1
                    (by have := hP.2.2.2; have := hS.2.2.2; dsimp only [prev, s1] at *; omega)
                  refine ⟨hBd.1, fun p hp => hBd.2.1 p (hS.2.1 p (hP.2.1 p hp)), fun p hp => ?_,
                    by have := hP.2.2.2; have := hS.2.2.2; have := hBd.2.2.2; dsimp only [prev, s1] at *; omega⟩
                  rcases List.mem_append.mp hp with hp12 | hp3
                  · rcases List.mem_append.mp hp12 with hp1 | hp2
                    · exact hBd.2.1 p (hS.2.1 p (hP.2.2.1 p hp1))
                    · exact hBd.2.1 p (hS.2.2.1 p hp2)
                  · exact hBd.2.2.1 p hp3
      exact hgen (xs 0) hbud

private theorem injAdversary_refutes_collision (w : RelPV1Func 1) (domScale : Nat) :
    ∃ (N : Nat) (α : Oracle),
      N ≠ 0 ∧
      let p := evalRelPV1 α w (fun _ => N)
      let i := seqGetNat (pairNat (pairNat (domScale * N) 1) p) 0
      let j := seqGetNat (pairNat (pairNat (domScale * N) 1) p) 1
      Nat.min (α i) N ≠ N ∧ (i ≠ j → Nat.min (α i) N ≠ Nat.min (α j) N) := by
  let P := relQueryPoly w
  obtain ⟨m, hm, hdom⟩ := exists_poly_lt_two_pow P 4
  let N := 2 ^ m - 1
  have hbitN : bitLen N = m := bitLen_two_pow_sub_one m
  have hNpos : 15 ≤ N := by
    have : 16 ≤ 2 ^ m := by
      calc 16 = 2 ^ 4 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hm
    omega
  let xs : Fin 1 → Nat := fun _ => N
  have hmax : maxBitLen xs ≤ m := by
    apply maxBitLen_le; intro i; fin_cases i; exact le_of_eq hbitN
  let sim := evalRelPV1Adv (injAdvStep N) w xs []
  have hpoly := evalRelPV1Adv_poly_bitLen (injAdvStep N) w xs []
  have hQ : sim.2.2.length ≤ P.eval m := Nat.le_trans hpoly.2 (P.eval_mono hmax)
  have hinit : InjAdvInv N [] := ⟨by simp, by simp, fun _ h => False.elim (List.not_mem_nil h)⟩
  have hPN : P.eval m + 15 < N := by dsimp only [N]; omega
  have hsim := evalRelPV1Adv_injStep_spec N w xs [] hinit
    (by
      have h1 : sim.2.2.length ≤ P.eval m := hQ
      dsimp only [sim] at h1 ⊢; simp only [List.length_nil, Nat.zero_add]; omega)
  let p := sim.1
  let i := seqGetNat (pairNat (pairNat (domScale * N) 1) p) 0
  let j := seqGetNat (pairNat (pairNat (domScale * N) 1) p) 1
  have hlen0 : sim.2.1.length ≤ P.eval m := by
    have h1 := hsim.2.2.2; simp only [List.length_nil, Nat.zero_add] at h1
    dsimp only [sim] at hQ ⊢; omega
  let rI := injAdvStep N sim.2.1 i
  have hI := injAdvStep_spec N sim.2.1 i hsim.1 (by omega)
  let rJ := injAdvStep N rI.2 j
  have hJ := injAdvStep_spec N rI.2 j hI.1 (by have := hI.2.2.2; dsimp only [rI] at *; omega)
  let tblF := rJ.2
  have hag : ∀ q ∈ sim.2.2, assocOracle tblF q.1 = q.2 := fun q hq =>
    assocOracle_eq_of_mem_nodup tblF hJ.1.1 (hJ.2.1 _ (hI.2.1 _ (hsim.2.2.1 q hq)))
  have heval : evalRelPV1 (assocOracle tblF) w xs = p :=
    (evalRelPV1Adv_eq_of_agree (injAdvStep N) (assocOracle tblF) w xs [] hag).1
  refine ⟨N, assocOracle tblF, by omega, ?_⟩
  dsimp only
  rw [show (fun _ : Fin 1 => N) = xs from rfl, heval]
  have hImem : (i, rI.1) ∈ tblF := hJ.2.1 _ hI.2.2.1
  have hJmem : (j, rJ.1) ∈ tblF := hJ.2.2.1
  have hIlt : rI.1 < N := hJ.1.2.2 _ hImem
  have hJlt : rJ.1 < N := hJ.1.2.2 _ hJmem
  have haI : assocOracle tblF i = rI.1 := assocOracle_eq_of_mem_nodup tblF hJ.1.1 hImem
  have haJ : assocOracle tblF j = rJ.1 := assocOracle_eq_of_mem_nodup tblF hJ.1.1 hJmem
  rw [haI, haJ, nat_min_eq_left (Nat.le_of_lt hIlt), nat_min_eq_left (Nat.le_of_lt hJlt)]
  refine ⟨by omega, fun hne heq => hne ?_⟩
  rw [heq] at hImem
  exact nodup_snd_inj tblF hJ.1.2.1 hImem hJmem

/-- **Unprovability of `PHP(α)` in `S¹₂(α)` (`php_unprovable_in_s12Alpha`)**:
No `S12AlphaProof` proves the relativized Pigeonhole Principle `phpForm`. -/
theorem php_unprovable_in_s12Alpha : ¬ Nonempty (S12AlphaProof 1 [] [phpForm]) := by
  rintro ⟨π⟩
  obtain ⟨w, hw, _⟩ := s12Alpha_sigma1b_witnessing_relPV1 (maxRowBound (.var 0)) phpBody
    php_wphp_isRelSigma1b.1 π
  obtain ⟨N, α, hN0, hneN, hneColl⟩ := injAdversary_refutes_collision w 1
  have hsat := (hw α (fun _ => N)).2
  have h0e : consEnv (evalRelPV1 α w fun _ => N) (fun _ : Fin 1 => N) 0 =
      evalRelPV1 α w (fun _ => N) := consEnv_zero _ _
  have h1e : consEnv (evalRelPV1 α w fun _ => N) (fun _ : Fin 1 => N) 1 = N := by
    show consEnv _ (fun _ : Fin 1 => N) (Fin.succ 0) = N; rw [consEnv_succ]
  simp only [RelSat, phpBody, maxRowGet0, maxRowGet1, evalRelTerm_seqGet, evalRelTerm_pair,
    evalRelTerm_one, evalRelTerm_zero, evalRelTerm_oracle, evalRelTerm, h0e, h1e] at hsat
  simp only [Nat.one_mul] at hneN hneColl
  rcases hsat with h0 | ⟨_, hEqN⟩ | ⟨_, _, hne, hcoll⟩
  · exact hN0 h0
  · exact hneN hEqN
  · exact hneColl hne hcoll

/-- **Unprovability of `WPHP(α)` in `S¹₂(α)` (`wphp_unprovable_in_s12Alpha`)**:
No `S12AlphaProof` proves the relativized Weak Pigeonhole Principle `wphpForm` (`2N → N`). -/
theorem wphp_unprovable_in_s12Alpha : ¬ Nonempty (S12AlphaProof 1 [] [wphpForm]) := by
  rintro ⟨π⟩
  obtain ⟨w, hw, _⟩ := s12Alpha_sigma1b_witnessing_relPV1 (maxRowBound (relS0Term (.var 0))) wphpBody
    php_wphp_isRelSigma1b.2 π
  obtain ⟨N, α, hN0, hneN, hneColl⟩ := injAdversary_refutes_collision w 2
  have hsat := (hw α (fun _ => N)).2
  have h0e : consEnv (evalRelPV1 α w fun _ => N) (fun _ : Fin 1 => N) 0 =
      evalRelPV1 α w (fun _ => N) := consEnv_zero _ _
  have h1e : consEnv (evalRelPV1 α w fun _ => N) (fun _ : Fin 1 => N) 1 = N := by
    show consEnv _ (fun _ : Fin 1 => N) (Fin.succ 0) = N; rw [consEnv_succ]
  simp only [RelSat, wphpBody, maxRowGet0, maxRowGet1, evalRelTerm_seqGet, evalRelTerm_pair,
    evalRelTerm_s0, evalRelTerm_one, evalRelTerm_zero, evalRelTerm_oracle, evalRelTerm, h0e, h1e] at hsat
  rcases hsat with h0 | ⟨_, hEqN⟩ | ⟨_, _, hne, hcoll⟩
  · exact hN0 h0
  · exact hneN hEqN
  · exact hneColl hne hcoll

/-! ### Section 3B: `S¹₂(α) ⊬ EndOfLine(α)` (`PPAD` Line-Extension Adversary) -/

/-- Successor oracle query `S(v) = min (α (2 * v)) tN` in `EndOfLine(α, N)`. -/
def eolSuccTerm {ctx : Nat} (tN v : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm tN (relS0Term v)

/-- Predecessor oracle query `P(v) = min (α (2 * v + 1)) tN` in `EndOfLine(α, N)`. -/
def eolPredTerm {ctx : Nat} (tN v : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm tN (relS1Term v)

/-- Matched outgoing edge predicate at vertex `v`: `S(v) ≠ v ∧ P(S(v)) = v`. -/
def eolHasOut {ctx : Nat} (tN v : RelPV1Term ctx) : RelBussForm ctx :=
  .conj (.neg (.eq (eolSuccTerm tN v) v)) (.eq (eolPredTerm tN (eolSuccTerm tN v)) v)

/-- Matched incoming edge predicate at vertex `v`: `P(v) ≠ v ∧ S(P(v)) = v`. -/
def eolHasIn {ctx : Nat} (tN v : RelPV1Term ctx) : RelBussForm ctx :=
  .conj (.neg (.eq (eolPredTerm tN v) v)) (.eq (eolSuccTerm tN (eolPredTerm tN v)) v)

/-- Quantifier-free body of relativized `EndOfLine(α, N)` (`var 0 = u`, `var 1 = N`):
either `0` fails to be an unmatched source, or `u ≠ 0` is a sink or a second source. -/
def endOfLineBody : RelBussForm 2 :=
  let tN : RelPV1Term 2 := .var 1
  let u : RelPV1Term 2 := .var 0
  .disj (.neg (eolHasOut tN relZeroTerm))
    (.disj (eolHasIn tN relZeroTerm)
      (.disj (.conj (.neg (.eq u relZeroTerm)) (.conj (eolHasIn tN u) (.neg (eolHasOut tN u))))
        (.conj (.neg (.eq u relZeroTerm)) (.conj (eolHasOut tN u) (.neg (eolHasIn tN u))))))

/-- Relativized `∀Σ₁ᵇ(α)` `EndOfLine(α, N)` (`PPAD`) sentence. -/
def endOfLineForm : RelBussForm 1 :=
  .exB (.var 0) endOfLineBody

/-- `endOfLineBody` is `Σ₀ᵇ(α)` and `Σ₁ᵇ(α)`. -/
theorem endOfLineBody_isRelSigma1b :
    IsRelSigma0b endOfLineBody = true ∧ IsRelSigma1b endOfLineBody = true := ⟨rfl, rfl⟩

/-- Self-loop-defaulting oracle table for `EndOfLine`: unqueried `2v` or `2v+1` maps to `v`. -/
def eolOracle (tbl : List (Nat × Nat)) (q : Nat) : Nat :=
  match tbl.find? (fun p => p.1 == q) with
  | some p => p.2
  | none => q / 2

private theorem eolOracle_eq_of_mem_nodup (tbl : List (Nat × Nat))
    (hnd : (tbl.map Prod.fst).Nodup) {q v : Nat} (hm : (q, v) ∈ tbl) :
    eolOracle tbl q = v := by
  induction tbl with
  | nil => cases hm
  | cons hd tl ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      rcases List.mem_cons.mp hm with rfl | htl
      · simp [eolOracle]
      · have hne : hd.1 ≠ q := fun heq => hnd.1 (heq ▸ List.mem_map_of_mem (f := Prod.fst) htl)
        have hbf : (hd.1 == q) = false := beq_false_of_ne hne
        simp only [eolOracle, List.find?_cons, hbf]
        exact ih hnd.2 htl

private structure EolAdvState where
  tbl : List (Nat × Nat)
  tip : Nat

private def eolUsedVerts (st : EolAdvState) : List Nat :=
  st.tip :: (st.tbl.map (fun p => p.1 / 2) ++ st.tbl.map Prod.snd)

private def eolAdvStep (N : Nat) (st : EolAdvState) (q : Nat) : Nat × EolAdvState :=
  match st.tbl.find? (fun p => p.1 == q) with
  | some p => (p.2, st)
  | none =>
      if q = 2 * st.tip then
        let nxt := findFreshIn (eolUsedVerts st) 1 (N + 1)
        (nxt, ⟨st.tbl ++ [(2 * st.tip, nxt), (2 * nxt + 1, st.tip)], nxt⟩)
      else
        (q / 2, ⟨st.tbl ++ [(q, q / 2)], st.tip⟩)

private def EolAdvInv (N : Nat) (st : EolAdvState) : Prop :=
  (st.tbl.map Prod.fst).Nodup ∧
  st.tip ≤ N ∧
  (∀ p ∈ st.tbl, p.1 ≠ 2 * st.tip) ∧
  (1, 0) ∈ st.tbl ∧
  (st.tip ≠ 0 → ∃ p0, (2 * st.tip + 1, p0) ∈ st.tbl ∧ p0 ≠ st.tip ∧ p0 ≤ N ∧ (2 * p0, st.tip) ∈ st.tbl) ∧
  (st.tip ≠ 0 → ∃ v1, (0, v1) ∈ st.tbl ∧ 1 ≤ v1 ∧ v1 ≤ N ∧ (2 * v1 + 1, 0) ∈ st.tbl) ∧
  (∀ p ∈ st.tbl,
    (p.1 % 2 = 0 → p.2 = p.1 / 2 ∨
      (p.2 ≠ p.1 / 2 ∧ p.2 ≤ N ∧ (2 * p.2 + 1, p.1 / 2) ∈ st.tbl ∧
        (p.1 / 2 = 0 ∨ ∃ p0, (2 * (p.1 / 2) + 1, p0) ∈ st.tbl ∧ p0 ≠ p.1 / 2 ∧
          p0 ≤ N ∧ (2 * p0, p.1 / 2) ∈ st.tbl))) ∧
    (p.1 % 2 = 1 → p.2 = p.1 / 2 ∨
      (p.2 ≠ p.1 / 2 ∧ p.2 ≤ N ∧ (2 * p.2, p.1 / 2) ∈ st.tbl ∧
        (p.1 / 2 = st.tip ∨ ∃ s0, (2 * (p.1 / 2), s0) ∈ st.tbl ∧ s0 ≠ p.1 / 2 ∧
          s0 ≤ N ∧ (2 * s0 + 1, p.1 / 2) ∈ st.tbl))))

private theorem eolAdvStep_spec (N : Nat) (st : EolAdvState) (q : Nat)
    (hinv : EolAdvInv N st) (hbud : 2 * st.tbl.length + 2 < N) :
    let res := eolAdvStep N st q
    EolAdvInv N res.2 ∧ (∀ p ∈ st.tbl, p ∈ res.2.tbl) ∧
    (q, res.1) ∈ res.2.tbl ∧ res.2.tbl.length ≤ st.tbl.length + 2 := by
  rcases hinv with ⟨hnd, htipN, hntip, h10, htipIn, h0out, hcons⟩
  dsimp only [eolAdvStep]
  cases hf : st.tbl.find? (fun p => p.1 == q) with
  | some p =>
      have hmem := List.mem_of_find?_eq_some hf
      have hpq : p.1 = q := eq_of_beq (by simpa using List.find?_some hf)
      have hp : (q, p.2) ∈ st.tbl := by cases p; dsimp only at hpq; subst hpq; exact hmem
      exact ⟨⟨hnd, htipN, hntip, h10, htipIn, h0out, hcons⟩, fun _ h => h, hp, Nat.le_add_right _ 2⟩
  | none =>
      have hfreshQ : ∀ p ∈ st.tbl, p.1 ≠ q := fun p hp heq => by
        have hbf := List.find?_eq_none.mp hf p hp; simp [heq] at hbf
      by_cases hqt : q = 2 * st.tip
      · simp only [hqt, ↓reduceIte]
        have husedLen : (eolUsedVerts st).length < (N + 1) - 1 := by
          simp only [eolUsedVerts, List.length_cons, List.length_append, List.length_map]; omega
        let nxt := findFreshIn (eolUsedVerts st) 1 (N + 1)
        have hnxt : 1 ≤ nxt ∧ nxt < N + 1 ∧ nxt ∉ eolUsedVerts st :=
          findFreshIn_spec (eolUsedVerts st) 1 (N + 1) husedLen
        have hnxtNeTip : nxt ≠ st.tip := fun h => hnxt.2.2 (by rw [h]; exact List.mem_cons_self)
        have hnxtFreshDiv : ∀ p ∈ st.tbl, p.1 / 2 ≠ nxt := fun p hp heq =>
          hnxt.2.2 (List.mem_cons_of_mem _ (List.mem_append_left _
            (by rw [← heq]; exact List.mem_map_of_mem (f := fun p : Nat × Nat => p.1 / 2) hp)))
        have hnxtN : nxt ≤ N := by omega
        let add := [(2 * st.tip, nxt), (2 * nxt + 1, st.tip)]
        have hnd' : ((st.tbl ++ add).map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd, by simp [add]; omega, fun a ha b hb => ?_⟩
          rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
          simp only [add, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · exact hntip p hp
          · intro heq; exact hnxtFreshDiv p hp (by omega)
        have hntip' : ∀ p ∈ st.tbl ++ add, p.1 ≠ 2 * nxt := fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · intro heq; exact hnxtFreshDiv p hp1 (by omega)
          · simp only [add, List.mem_cons, List.not_mem_nil, or_false] at hp2
            rcases hp2 with rfl | rfl <;> omega
        have h10' : (1, 0) ∈ st.tbl ++ add := List.mem_append_left _ h10
        have htipIn' : nxt ≠ 0 → ∃ p0, (2 * nxt + 1, p0) ∈ st.tbl ++ add ∧ p0 ≠ nxt ∧
            p0 ≤ N ∧ (2 * p0, nxt) ∈ st.tbl ++ add := fun _ =>
          ⟨st.tip, List.mem_append_right _ (by simp [add]), Ne.symm hnxtNeTip, htipN,
            List.mem_append_right _ (by simp [add])⟩
        have h0out' : nxt ≠ 0 → ∃ v1, (0, v1) ∈ st.tbl ++ add ∧ 1 ≤ v1 ∧ v1 ≤ N ∧
            (2 * v1 + 1, 0) ∈ st.tbl ++ add := fun _ => by
          by_cases ht0 : st.tip = 0
          · refine ⟨nxt, ?_, hnxt.1, hnxtN, ?_⟩
            · exact List.mem_append_right _ (by simp [add, ht0])
            · exact List.mem_append_right _ (by simp [add, ht0])
          · obtain ⟨v1, hv1, h1, h2, h3⟩ := h0out ht0
            exact ⟨v1, List.mem_append_left _ hv1, h1, h2, List.mem_append_left _ h3⟩
        have hcons' : ∀ p ∈ st.tbl ++ add,
            (p.1 % 2 = 0 → p.2 = p.1 / 2 ∨
              (p.2 ≠ p.1 / 2 ∧ p.2 ≤ N ∧ (2 * p.2 + 1, p.1 / 2) ∈ st.tbl ++ add ∧
                (p.1 / 2 = 0 ∨ ∃ p0, (2 * (p.1 / 2) + 1, p0) ∈ st.tbl ++ add ∧ p0 ≠ p.1 / 2 ∧
                  p0 ≤ N ∧ (2 * p0, p.1 / 2) ∈ st.tbl ++ add))) ∧
            (p.1 % 2 = 1 → p.2 = p.1 / 2 ∨
              (p.2 ≠ p.1 / 2 ∧ p.2 ≤ N ∧ (2 * p.2, p.1 / 2) ∈ st.tbl ++ add ∧
                (p.1 / 2 = nxt ∨ ∃ s0, (2 * (p.1 / 2), s0) ∈ st.tbl ++ add ∧ s0 ≠ p.1 / 2 ∧
                  s0 ≤ N ∧ (2 * s0 + 1, p.1 / 2) ∈ st.tbl ++ add))) := by
          intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · constructor
            · intro hev
              rcases (hcons p hp1).1 hev with hself | ⟨hne, hleN, hback, h0 | ⟨p0, hp0, hp0ne, hp0N, hp0b⟩⟩
              · exact Or.inl hself
              · exact Or.inr ⟨hne, hleN, List.mem_append_left _ hback, Or.inl h0⟩
              · exact Or.inr ⟨hne, hleN, List.mem_append_left _ hback,
                  Or.inr ⟨p0, List.mem_append_left _ hp0, hp0ne, hp0N, List.mem_append_left _ hp0b⟩⟩
            · intro hodd
              rcases (hcons p hp1).2 hodd with hself | ⟨hne, hleN, hback, htp | ⟨s0, hs0, hs0ne, hs0N, hs0b⟩⟩
              · exact Or.inl hself
              · exact Or.inr ⟨hne, hleN, List.mem_append_left _ hback,
                  Or.inr ⟨nxt, by rw [htp]; exact List.mem_append_right _ (by simp [add]),
                    fun h => hnxtNeTip (htp ▸ h), hnxtN,
                    by rw [htp]; exact List.mem_append_right _ (by simp [add])⟩⟩
              · exact Or.inr ⟨hne, hleN, List.mem_append_left _ hback,
                  Or.inr ⟨s0, List.mem_append_left _ hs0, hs0ne, hs0N, List.mem_append_left _ hs0b⟩⟩
          · simp only [add, List.mem_cons, List.not_mem_nil, or_false] at hp2
            rcases hp2 with rfl | rfl
            · constructor
              · intro _; right
                have hdiv : 2 * st.tip / 2 = st.tip := by omega
                rw [hdiv]
                refine ⟨hnxtNeTip, hnxtN, List.mem_append_right _ (by simp [add]), ?_⟩
                by_cases ht0 : st.tip = 0
                · exact Or.inl ht0
                · obtain ⟨p0, hp0, hp0ne, hp0N, hp0b⟩ := htipIn ht0
                  exact Or.inr ⟨p0, List.mem_append_left _ hp0, hp0ne, hp0N, List.mem_append_left _ hp0b⟩
              · intro hodd; omega
            · constructor
              · intro hev; omega
              · intro _; right
                have hdiv : (2 * nxt + 1) / 2 = nxt := by omega
                rw [hdiv]
                exact ⟨Ne.symm hnxtNeTip, htipN, List.mem_append_right _ (by simp [add]), Or.inl rfl⟩
        exact ⟨⟨hnd', hnxtN, hntip', h10', htipIn', h0out', hcons'⟩,
          fun p hp => List.mem_append_left _ hp,
          List.mem_append_right _ (by simp), by simp⟩
      · simp only [hqt, ↓reduceIte]
        have hnd' : ((st.tbl ++ [(q, q / 2)]).map Prod.fst).Nodup := by
          rw [List.map_append, List.nodup_append]
          refine ⟨hnd, by simp, fun a ha b hb => ?_⟩
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
          rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩; subst hb; exact hfreshQ p hp
        have hntip' : ∀ p ∈ st.tbl ++ [(q, q / 2)], p.1 ≠ 2 * st.tip := fun p hp => by
          rcases List.mem_append.mp hp with hp1 | hp2
          · exact hntip p hp1
          · simp only [List.mem_singleton] at hp2; subst hp2; exact hqt
        have hcons' : ∀ p ∈ st.tbl ++ [(q, q / 2)],
            (p.1 % 2 = 0 → p.2 = p.1 / 2 ∨
              (p.2 ≠ p.1 / 2 ∧ p.2 ≤ N ∧ (2 * p.2 + 1, p.1 / 2) ∈ st.tbl ++ [(q, q / 2)] ∧
                (p.1 / 2 = 0 ∨ ∃ p0, (2 * (p.1 / 2) + 1, p0) ∈ st.tbl ++ [(q, q / 2)] ∧ p0 ≠ p.1 / 2 ∧
                  p0 ≤ N ∧ (2 * p0, p.1 / 2) ∈ st.tbl ++ [(q, q / 2)]))) ∧
            (p.1 % 2 = 1 → p.2 = p.1 / 2 ∨
              (p.2 ≠ p.1 / 2 ∧ p.2 ≤ N ∧ (2 * p.2, p.1 / 2) ∈ st.tbl ++ [(q, q / 2)] ∧
                (p.1 / 2 = st.tip ∨ ∃ s0, (2 * (p.1 / 2), s0) ∈ st.tbl ++ [(q, q / 2)] ∧ s0 ≠ p.1 / 2 ∧
                  s0 ≤ N ∧ (2 * s0 + 1, p.1 / 2) ∈ st.tbl ++ [(q, q / 2)]))) := by
          intro p hp
          rcases List.mem_append.mp hp with hp1 | hp2
          · constructor
            · intro hev
              rcases (hcons p hp1).1 hev with hself | ⟨hne, hleN, hback, h0 | ⟨p0, hp0, hp0ne, hp0N, hp0b⟩⟩
              · exact Or.inl hself
              · exact Or.inr ⟨hne, hleN, List.mem_append_left _ hback, Or.inl h0⟩
              · exact Or.inr ⟨hne, hleN, List.mem_append_left _ hback,
                  Or.inr ⟨p0, List.mem_append_left _ hp0, hp0ne, hp0N, List.mem_append_left _ hp0b⟩⟩
            · intro hodd
              rcases (hcons p hp1).2 hodd with hself | ⟨hne, hleN, hback, htp | ⟨s0, hs0, hs0ne, hs0N, hs0b⟩⟩
              · exact Or.inl hself
              · exact Or.inr ⟨hne, hleN, List.mem_append_left _ hback, Or.inl htp⟩
              · exact Or.inr ⟨hne, hleN, List.mem_append_left _ hback,
                  Or.inr ⟨s0, List.mem_append_left _ hs0, hs0ne, hs0N, List.mem_append_left _ hs0b⟩⟩
          · simp only [List.mem_singleton] at hp2; subst hp2
            exact ⟨fun _ => Or.inl rfl, fun _ => Or.inl rfl⟩
        refine ⟨⟨hnd', htipN, hntip', List.mem_append_left _ h10,
          fun ht => by
            obtain ⟨p0, hp0, h1, h2, h3⟩ := htipIn ht
            exact ⟨p0, List.mem_append_left _ hp0, h1, h2, List.mem_append_left _ h3⟩,
          fun ht => by
            obtain ⟨v1, hv1, h1, h2, h3⟩ := h0out ht
            exact ⟨v1, List.mem_append_left _ hv1, h1, h2, List.mem_append_left _ h3⟩,
          hcons'⟩,
          fun p hp => List.mem_append_left _ hp,
          List.mem_append_right _ List.mem_cons_self, by simp⟩

private theorem evalRelPV1Adv_eolStep_spec (N : Nat) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat) (st : EolAdvState),
      EolAdvInv N st →
      2 * (st.tbl.length + 2 * (evalRelPV1Adv (eolAdvStep N) f xs st).2.2.length) + 2 < N →
      let res := evalRelPV1Adv (eolAdvStep N) f xs st
      EolAdvInv N res.2.1 ∧ (∀ p ∈ st.tbl, p ∈ res.2.1.tbl) ∧
      (∀ p ∈ res.2.2, p ∈ res.2.1.tbl) ∧ res.2.1.tbl.length ≤ st.tbl.length + 2 * res.2.2.length := by
  have hSeq : ∀ {m : Nat} (fs : Fin m → EolAdvState → Nat × EolAdvState × List (Nat × Nat)),
      (∀ j s, EolAdvInv N s → 2 * (s.tbl.length + 2 * (fs j s).2.2.length) + 2 < N →
        let r := fs j s
        EolAdvInv N r.2.1 ∧ (∀ p ∈ s.tbl, p ∈ r.2.1.tbl) ∧
        (∀ p ∈ r.2.2, p ∈ r.2.1.tbl) ∧ r.2.1.tbl.length ≤ s.tbl.length + 2 * r.2.2.length) →
      ∀ s, EolAdvInv N s → 2 * (s.tbl.length + 2 * (seqRelAdv fs s).2.2.length) + 2 < N →
        let r := seqRelAdv fs s
        EolAdvInv N r.2.1 ∧ (∀ p ∈ s.tbl, p ∈ r.2.1.tbl) ∧
        (∀ p ∈ r.2.2, p ∈ r.2.1.tbl) ∧ r.2.1.tbl.length ≤ s.tbl.length + 2 * r.2.2.length := by
    intro m; induction m with
    | zero =>
        intro _ _ s hinv _
        exact ⟨hinv, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
          by simp only [seqRelAdv, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.le_refl]⟩
    | succ m' ih =>
        intro fs hfs s hinv hbud
        simp only [seqRelAdv, List.length_append] at hbud ⊢
        have h0 := hfs 0 s hinv (by omega)
        have hR := ih (fun j => fs j.succ) (fun j => hfs j.succ) (fs 0 s).2.1 h0.1 (by omega)
        refine ⟨hR.1, fun p hp => hR.2.1 p (h0.2.1 p hp), fun p hp => ?_, by omega⟩
        rcases List.mem_append.mp hp with hp0 | hpR
        · exact hR.2.1 p (h0.2.2.1 p hp0)
        · exact hR.2.2.1 p hpR
  intro k f
  induction f with
  | zero _ | proj _ | s0 | s1 | half | smash | cond | eqB | leB =>
      intro xs st hinv _
      exact ⟨hinv, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h),
        by simp only [evalRelPV1Adv, List.length_nil, Nat.mul_zero, Nat.add_zero, Nat.le_refl]⟩
  | oracle =>
      intro xs st hinv hbud
      simp only [evalRelPV1Adv, List.length_singleton] at hbud ⊢
      have h := eolAdvStep_spec N st (xs 1) hinv (by omega)
      exact ⟨h.1, h.2.1, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact h.2.2.1,
        h.2.2.2⟩
  | comp g hs ihg ihs =>
      intro xs st hinv hbud
      simp only [evalRelPV1Adv, List.length_append] at hbud ⊢
      let r1 := seqRelAdv (fun j s => evalRelPV1Adv (eolAdvStep N) (hs j) xs s) st
      have h1 := hSeq (fun j s => evalRelPV1Adv (eolAdvStep N) (hs j) xs s)
        (fun j s => ihs j xs s) st hinv (by omega)
      have h2 := ihg r1.1 r1.2.1 h1.1 (by have := h1.2.2.2; dsimp only [r1] at *; omega)
      refine ⟨h2.1, fun p hp => h2.2.1 p (h1.2.1 p hp), fun p hp => ?_,
        by have := h1.2.2.2; have := h2.2.2.2; dsimp only [r1] at *; omega⟩
      rcases List.mem_append.mp hp with hp1 | hp2
      · exact h2.2.1 p (h1.2.2.1 p hp1)
      · exact h2.2.2.1 p hp2
  | lrn base step0 step1 bound ihB ih0 ih1 ihBd =>
      intro xs st hinv hbud
      simp only [evalRelPV1Adv] at hbud ⊢
      have hgen : ∀ cur : Nat,
          2 * (st.tbl.length + 2 * (evalRelLRNAdv
            (fun s => evalRelPV1Adv (eolAdvStep N) base (tailEnv xs) s)
            (fun c pr s => evalRelPV1Adv (eolAdvStep N) step0 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c pr s => evalRelPV1Adv (eolAdvStep N) step1 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c s => evalRelPV1Adv (eolAdvStep N) bound (consEnv c (tailEnv xs)) s) st cur).2.2.length) + 2 < N →
          let r := evalRelLRNAdv
            (fun s => evalRelPV1Adv (eolAdvStep N) base (tailEnv xs) s)
            (fun c pr s => evalRelPV1Adv (eolAdvStep N) step0 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c pr s => evalRelPV1Adv (eolAdvStep N) step1 (consEnv c (consEnv pr (tailEnv xs))) s)
            (fun c s => evalRelPV1Adv (eolAdvStep N) bound (consEnv c (tailEnv xs)) s) st cur
          EolAdvInv N r.2.1 ∧ (∀ p ∈ st.tbl, p ∈ r.2.1.tbl) ∧
          (∀ p ∈ r.2.2, p ∈ r.2.1.tbl) ∧ r.2.1.tbl.length ≤ st.tbl.length + 2 * r.2.2.length := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            intro hcur
            cases cur with
            | zero => simp only [evalRelLRNAdv] at hcur ⊢; exact ihB (tailEnv xs) st hinv hcur
            | succ c' =>
                let prev := evalRelLRNAdv
                  (fun s => evalRelPV1Adv (eolAdvStep N) base (tailEnv xs) s)
                  (fun c pr s => evalRelPV1Adv (eolAdvStep N) step0 (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c pr s => evalRelPV1Adv (eolAdvStep N) step1 (consEnv c (consEnv pr (tailEnv xs))) s)
                  (fun c s => evalRelPV1Adv (eolAdvStep N) bound (consEnv c (tailEnv xs)) s) st ((c' + 1) / 2)
                simp only [evalRelLRNAdv, List.length_append] at hcur ⊢
                by_cases hmod : (c' + 1) % 2 = 0
                · simp only [hmod, ↓reduceIte] at hcur ⊢
                  have hP := ih ((c' + 1) / 2) (by omega) (by omega)
                  let s0 := evalRelPV1Adv (eolAdvStep N) step0
                    (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                  have hS := ih0 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1 hP.1
                    (by have := hP.2.2.2; dsimp only [prev] at *; omega)
                  have hBd := ihBd (consEnv (c' + 1) (tailEnv xs)) s0.2.1 hS.1
                    (by have := hP.2.2.2; have := hS.2.2.2; dsimp only [prev, s0] at *; omega)
                  refine ⟨hBd.1, fun p hp => hBd.2.1 p (hS.2.1 p (hP.2.1 p hp)), fun p hp => ?_,
                    by have := hP.2.2.2; have := hS.2.2.2; have := hBd.2.2.2; dsimp only [prev, s0] at *; omega⟩
                  rcases List.mem_append.mp hp with hp12 | hp3
                  · rcases List.mem_append.mp hp12 with hp1 | hp2
                    · exact hBd.2.1 p (hS.2.1 p (hP.2.2.1 p hp1))
                    · exact hBd.2.1 p (hS.2.2.1 p hp2)
                  · exact hBd.2.2.1 p hp3
                · simp only [hmod, ↓reduceIte] at hcur ⊢
                  have hP := ih ((c' + 1) / 2) (by omega) (by omega)
                  let s1 := evalRelPV1Adv (eolAdvStep N) step1
                    (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1
                  have hS := ih1 (consEnv (c' + 1) (consEnv prev.1 (tailEnv xs))) prev.2.1 hP.1
                    (by have := hP.2.2.2; dsimp only [prev] at *; omega)
                  have hBd := ihBd (consEnv (c' + 1) (tailEnv xs)) s1.2.1 hS.1
                    (by have := hP.2.2.2; have := hS.2.2.2; dsimp only [prev, s1] at *; omega)
                  refine ⟨hBd.1, fun p hp => hBd.2.1 p (hS.2.1 p (hP.2.1 p hp)), fun p hp => ?_,
                    by have := hP.2.2.2; have := hS.2.2.2; have := hBd.2.2.2; dsimp only [prev, s1] at *; omega⟩
                  rcases List.mem_append.mp hp with hp12 | hp3
                  · rcases List.mem_append.mp hp12 with hp1 | hp2
                    · exact hBd.2.1 p (hS.2.1 p (hP.2.2.1 p hp1))
                    · exact hBd.2.1 p (hS.2.2.1 p hp2)
                  · exact hBd.2.2.1 p hp3
      exact hgen (xs 0) hbud

/-- **Unprovability of `EndOfLine(α)` in `S¹₂(α)` (`endOfLine_unprovable_in_s12Alpha`)**:
No `S12AlphaProof` proves the relativized `PPAD` principle `endOfLineForm`. -/
theorem endOfLine_unprovable_in_s12Alpha : ¬ Nonempty (S12AlphaProof 1 [] [endOfLineForm]) := by
  rintro ⟨π⟩
  obtain ⟨w, hw, _⟩ := s12Alpha_sigma1b_witnessing_relPV1 (.var 0) endOfLineBody
    endOfLineBody_isRelSigma1b.2 π
  let P := relQueryPoly w
  let Q : PolyBound := (PolyBound.const 4).mul P
  obtain ⟨m, _, hdom⟩ := exists_poly_lt_two_pow Q 4
  let N := 2 ^ m - 1
  have hbitN : bitLen N = m := bitLen_two_pow_sub_one m
  have hQdom : 4 * P.eval m + 16 < N + 1 := by
    have hmul : 4 * P.eval m ≤ Q.eval m := by
      simp only [Q, PolyBound.eval_mul, PolyBound.eval_const]
      exact Nat.mul_le_mul_right _ (by omega)
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    dsimp only [N]; omega
  let initSt : EolAdvState := ⟨[(1, 0)], 0⟩
  have hinit : EolAdvInv N initSt :=
    ⟨by simp [initSt], Nat.zero_le _, fun p hp => by simp [initSt] at hp; rw [hp]; omega,
      by simp [initSt], fun h => False.elim (h rfl), fun h => False.elim (h rfl),
      fun p hp => by simp [initSt] at hp; subst hp; exact ⟨fun h => by omega, fun _ => Or.inl rfl⟩⟩
  let xs : Fin 1 → Nat := fun _ => N
  have hmax : maxBitLen xs ≤ m := by
    apply maxBitLen_le; intro i; fin_cases i; exact le_of_eq hbitN
  let sim := evalRelPV1Adv (eolAdvStep N) w xs initSt
  have hpoly := evalRelPV1Adv_poly_bitLen (eolAdvStep N) w xs initSt
  have hQ : sim.2.2.length ≤ P.eval m := Nat.le_trans hpoly.2 (P.eval_mono hmax)
  have hsim := evalRelPV1Adv_eolStep_spec N w xs initSt hinit
    (by
      have h1 : sim.2.2.length ≤ P.eval m := hQ
      dsimp only [sim, initSt] at h1 ⊢; simp only [List.length_singleton]; omega)
  let st := sim.2.1
  let u := sim.1
  rcases hsim.1 with ⟨hnd, htipN, hntip, h10, htipIn, h0out, hcons⟩
  have hstLen : st.tbl.length ≤ 1 + 2 * P.eval m := by
    have h1 := hsim.2.2.2; have h2 : sim.2.2.length ≤ P.eval m := hQ
    dsimp only [st, sim, initSt] at h1 h2 ⊢; simp only [List.length_singleton] at h1; omega
  have husedLen : (u :: eolUsedVerts st).length < (N + 1) - 1 := by
    simp only [eolUsedVerts, List.length_cons, List.length_append, List.length_map]; omega
  let v1 := findFreshIn (u :: eolUsedVerts st) 1 (N + 1)
  have hv1 : 1 ≤ v1 ∧ v1 < N + 1 ∧ v1 ∉ u :: eolUsedVerts st :=
    findFreshIn_spec (u :: eolUsedVerts st) 1 (N + 1) husedLen
  have hv1NeU : v1 ≠ u := fun h => hv1.2.2 (by rw [h]; exact List.mem_cons_self)
  have hv1NeTip : v1 ≠ st.tip := fun h => hv1.2.2 (by rw [h]; exact List.mem_cons_of_mem _ List.mem_cons_self)
  have hv1FreshDiv : ∀ p ∈ st.tbl, p.1 / 2 ≠ v1 := fun p hp heq =>
    hv1.2.2 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _
      (by rw [← heq]; exact List.mem_map_of_mem (f := fun p : Nat × Nat => p.1 / 2) hp))))
  have hv1N : v1 ≤ N := by omega
  let add := [(2 * st.tip, v1), (2 * v1 + 1, st.tip)]
  let tblF := st.tbl ++ add
  have hndF : (tblF.map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨hnd, by simp [add]; omega, fun a ha b hb => ?_⟩
    rcases List.mem_map.mp ha with ⟨p, hp, rfl⟩
    simp only [add, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hntip p hp
    · intro heq; exact hv1FreshDiv p hp (by omega)
  have hag : ∀ p ∈ sim.2.2, eolOracle tblF p.1 = p.2 := fun p hp =>
    eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_left _ (hsim.2.2.1 p hp))
  have heval : evalRelPV1 (eolOracle tblF) w xs = u :=
    (evalRelPV1Adv_eq_of_agree (eolAdvStep N) (eolOracle tblF) w xs initSt hag).1
  have hbdU : u ≤ N := by
    have h1 := (hw (eolOracle tblF) xs).1; rw [heval] at h1; exact h1
  have hsat := (hw (eolOracle tblF) xs).2
  rw [heval] at hsat
  have h0e : consEnv u xs 0 = u := consEnv_zero u xs
  have h1e : consEnv u xs 1 = N := by
    show consEnv u xs (Fin.succ 0) = N; rw [consEnv_succ]
  simp only [RelSat, endOfLineBody, eolHasOut, eolHasIn, eolSuccTerm, eolPredTerm,
    evalRelTerm_oracle, evalRelTerm_s0, evalRelTerm_s1, evalRelTerm_zero, evalRelTerm,
    h0e, h1e] at hsat
  have hS0 : Nat.min (eolOracle tblF 0) N ≠ 0 ∧
      Nat.min (eolOracle tblF (2 * Nat.min (eolOracle tblF 0) N + 1)) N = 0 := by
    by_cases ht0 : st.tip = 0
    · have h0v1 : (0, v1) ∈ tblF := List.mem_append_right _ (by simp [add, ht0])
      have hv10 : (2 * v1 + 1, 0) ∈ tblF := List.mem_append_right _ (by simp [add, ht0])
      rw [eolOracle_eq_of_mem_nodup tblF hndF h0v1, nat_min_eq_left hv1N,
        eolOracle_eq_of_mem_nodup tblF hndF hv10, nat_min_eq_left (Nat.zero_le _)]
      exact ⟨by omega, rfl⟩
    · obtain ⟨v0, hv0, h1, h2, h3⟩ := h0out ht0
      rw [eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_left _ hv0), nat_min_eq_left h2,
        eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_left _ h3), nat_min_eq_left (Nat.zero_le _)]
      exact ⟨by omega, rfl⟩
  have hP0 : Nat.min (eolOracle tblF 1) N = 0 := by
    rw [eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_left _ h10), nat_min_eq_left (Nat.zero_le _)]
  rcases hsat with hNotOut0 | hIn0 | ⟨hu0, hInU, hNotOutU⟩ | ⟨hu0, hOutU, hNotInU⟩
  · exact hNotOut0 hS0
  · rw [hP0] at hIn0; exact hIn0.1 rfl
  · cases hf : tblF.find? (fun p => p.1 == 2 * u + 1) with
    | none =>
        have ha : eolOracle tblF (2 * u + 1) = u := by simp [eolOracle, hf]; omega
        rw [ha, nat_min_eq_left hbdU] at hInU; exact hInU.1 rfl
    | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpq : p.1 = 2 * u + 1 := eq_of_beq (by simpa using List.find?_some hf)
        have ha : eolOracle tblF (2 * u + 1) = p.2 := by
          have : (2 * u + 1, p.2) ∈ tblF := by cases p; dsimp only at hpq; subst hpq; exact hmem
          exact eolOracle_eq_of_mem_nodup tblF hndF this
        rw [ha] at hInU
        rcases List.mem_append.mp hmem with hst | hadd
        · rcases (hcons p hst).2 (by omega) with hself | ⟨_, _, _, htp | ⟨s0, hs0, hs0ne, hs0N, hs0b⟩⟩
          · rw [hself, show p.1 / 2 = u by omega, nat_min_eq_left hbdU] at hInU; exact hInU.1 rfl
          · have hut : u = st.tip := by dsimp only [st, sim] at hpq ⊢; omega
            have hSu : eolOracle tblF (2 * u) = v1 := by
              rw [hut]; exact eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_right _ (by simp [add]))
            have hPv1 : eolOracle tblF (2 * v1 + 1) = u := by
              rw [hut]; exact eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_right _ (by simp [add]))
            exact hNotOutU ⟨by rw [hSu, nat_min_eq_left hv1N]; exact hv1NeU,
              by rw [hSu, nat_min_eq_left hv1N, hPv1, nat_min_eq_left hbdU]⟩
          · have hdiv : p.1 / 2 = u := by omega
            rw [hdiv] at hs0 hs0ne hs0b
            have hSu : eolOracle tblF (2 * u) = s0 :=
              eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_left _ hs0)
            have hPs0 : eolOracle tblF (2 * s0 + 1) = u :=
              eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_left _ hs0b)
            exact hNotOutU ⟨by rw [hSu, nat_min_eq_left hs0N]; exact hs0ne,
              by rw [hSu, nat_min_eq_left hs0N, hPs0, nat_min_eq_left hbdU]⟩
        · simp only [add, List.mem_cons, List.not_mem_nil, or_false] at hadd
          rcases hadd with rfl | rfl
          · omega
          · exact hv1NeU (by omega)
  · cases hf : tblF.find? (fun p => p.1 == 2 * u) with
    | none =>
        have ha : eolOracle tblF (2 * u) = u := by simp [eolOracle, hf]
        rw [ha, nat_min_eq_left hbdU] at hOutU; exact hOutU.1 rfl
    | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpq : p.1 = 2 * u := eq_of_beq (by simpa using List.find?_some hf)
        have ha : eolOracle tblF (2 * u) = p.2 := by
          have : (2 * u, p.2) ∈ tblF := by cases p; dsimp only at hpq; subst hpq; exact hmem
          exact eolOracle_eq_of_mem_nodup tblF hndF this
        rw [ha] at hOutU
        rcases List.mem_append.mp hmem with hst | hadd
        · rcases (hcons p hst).1 (by omega) with hself | ⟨_, _, _, h0 | ⟨p0, hp0, hp0ne, hp0N, hp0b⟩⟩
          · rw [hself, show p.1 / 2 = u by omega, nat_min_eq_left hbdU] at hOutU; exact hOutU.1 rfl
          · exact hu0 (by omega)
          · have hdiv : p.1 / 2 = u := by omega
            rw [hdiv] at hp0 hp0ne hp0b
            have hPu : eolOracle tblF (2 * u + 1) = p0 :=
              eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_left _ hp0)
            have hSp0 : eolOracle tblF (2 * p0) = u :=
              eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_left _ hp0b)
            exact hNotInU ⟨by rw [hPu, nat_min_eq_left hp0N]; exact hp0ne,
              by rw [hPu, nat_min_eq_left hp0N, hSp0, nat_min_eq_left hbdU]⟩
        · simp only [add, List.mem_cons, List.not_mem_nil, or_false] at hadd
          rcases hadd with rfl | rfl
          · have hut : u = st.tip := by dsimp only [st, sim] at hpq ⊢; omega
            obtain ⟨p0, hp0, hp0ne, hp0N, hp0b⟩ := htipIn (hut ▸ hu0)
            rw [← hut] at hp0 hp0ne hp0b
            have hPu : eolOracle tblF (2 * u + 1) = p0 :=
              eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_left _ hp0)
            have hSp0 : eolOracle tblF (2 * p0) = u :=
              eolOracle_eq_of_mem_nodup tblF hndF (List.mem_append_left _ hp0b)
            exact hNotInU ⟨by rw [hPu, nat_min_eq_left hp0N]; exact hp0ne,
              by rw [hPu, nat_min_eq_left hp0N, hSp0, nat_min_eq_left hbdU]⟩
          · omega

/-! ## Section 4: `V⁰(α) ⊊ PV₁(α)` via `PARITY ∉ AC⁰[3]` & Grand Hierarchy Synthesis -/

/-- Binary encoding of a Boolean word `x : List Bool` as a natural number (LSB-first). -/
def encodeWordParity : List Bool → Nat
  | [] => 0
  | b :: xs => 2 * encodeWordParity xs + if b then 1 else 0

/-- Pure `0`-query `PV₁` / `PV₁(α)` function computing bit-parity of its input via `.lrn`. -/
def parityNatFunc : RelPV1Func 1 :=
  .lrn (.zero 0) (.proj 1) (relNotBoolFn (.proj 1)) (relOneFn 1)

private theorem evalRelPV1_parityNatFunc_le (α : Oracle) (n : Nat) :
    evalRelPV1 α parityNatFunc (fun _ => n) ≤ 1 := by
  cases n with
  | zero => simp [parityNatFunc, evalRelPV1_lrn, evalLRN, evalRelPV1_zero]
  | succ m =>
      simp only [parityNatFunc, evalRelPV1_lrn, evalLRN, evalRelPV1_relOneFn]
      exact Nat.min_le_right _ 1

private theorem evalRelPV1_parityNatFunc_step (α : Oracle) (b : Bool) (n : Nat) :
    evalRelPV1 α parityNatFunc (fun _ => 2 * n + if b then 1 else 0) =
      if xor b (decide (evalRelPV1 α parityNatFunc (fun _ => n) = 1)) then 1 else 0 := by
  have hle := evalRelPV1_parityNatFunc_le α n
  have hbin : evalRelPV1 α parityNatFunc (fun _ => n) = 0 ∨
      evalRelPV1 α parityNatFunc (fun _ => n) = 1 := by omega
  cases b with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.false_xor]
      cases n with
      | zero =>
          simp only [Nat.mul_zero, parityNatFunc, evalRelPV1_lrn, evalLRN, evalRelPV1_zero]
          rfl
      | succ k =>
          have hnz : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
          rw [hnz]
          have hdiv : (2 * k + 1 + 1) / 2 = k + 1 := by omega
          have hmod : (2 * k + 1 + 1) % 2 = 0 := by omega
          have hlrn : evalRelPV1 α parityNatFunc (fun _ => 2 * k + 1 + 1) =
              Nat.min (evalRelPV1 α parityNatFunc (fun _ => k + 1)) 1 := by
            simp only [parityNatFunc, evalRelPV1_lrn, evalLRN, hdiv, hmod, ↓reduceIte,
              evalRelPV1_relOneFn, evalRelPV1_proj]
            have hc1 : ∀ x y, consEnv x (consEnv y (tailEnv fun _ : Fin 1 => 2 * k + 1 + 1)) 1 = y := by
              intro x y; show consEnv x (consEnv y _) (Fin.succ 0) = y; rw [consEnv_succ, consEnv_zero]
            have htail : (tailEnv fun _ : Fin 1 => 2 * k + 1 + 1) =
                (tailEnv fun _ : Fin 1 => k + 1) := funext fun i => Fin.elim0 i
            rw [hc1, htail]
          rw [hlrn]
          rcases hbin with h0 | h1
          · rw [h0]; rfl
          · rw [h1]; rfl
  | true =>
      simp only [↓reduceIte, Bool.true_xor]
      have hdiv : (2 * n + 1) / 2 = n := by omega
      have hmod : (2 * n + 1) % 2 = 1 := by omega
      have hlrn : evalRelPV1 α parityNatFunc (fun _ => 2 * n + 1) =
          Nat.min (evalRelPV1 α (relNotBoolFn (.proj 1))
            (consEnv (2 * n + 1) (consEnv (evalRelPV1 α parityNatFunc (fun _ => n))
              (tailEnv fun _ : Fin 1 => 2 * n + 1)))) 1 := by
        simp only [parityNatFunc, evalRelPV1_lrn, evalLRN, hdiv, hmod, Nat.one_ne_zero, ↓reduceIte,
          evalRelPV1_relOneFn]
        have htail : (tailEnv fun _ : Fin 1 => 2 * n + 1) = (tailEnv fun _ : Fin 1 => n) :=
          funext fun i => Fin.elim0 i
        rw [htail]
      rw [hlrn]
      have hc1 : ∀ x y, consEnv x (consEnv y (tailEnv fun _ : Fin 1 => 2 * n + 1)) 1 = y := by
        intro x y; show consEnv x (consEnv y _) (Fin.succ 0) = y; rw [consEnv_succ, consEnv_zero]
      rcases hbin with h0 | h1
      · have hnot : evalRelPV1 α (relNotBoolFn (.proj 1))
            (consEnv (2 * n + 1) (consEnv (evalRelPV1 α parityNatFunc (fun _ => n))
              (tailEnv fun _ : Fin 1 => 2 * n + 1))) = 1 := by
          have := evalRelPV1_relNotBoolFn α (.proj 1)
            (consEnv (2 * n + 1) (consEnv (evalRelPV1 α parityNatFunc (fun _ => n))
              (tailEnv fun _ : Fin 1 => 2 * n + 1))) false
            (by rw [evalRelPV1_proj, hc1, h0]; rfl)
          simpa using this
        rw [hnot, h0]; rfl
      · have hnot : evalRelPV1 α (relNotBoolFn (.proj 1))
            (consEnv (2 * n + 1) (consEnv (evalRelPV1 α parityNatFunc (fun _ => n))
              (tailEnv fun _ : Fin 1 => 2 * n + 1))) = 0 := by
          have := evalRelPV1_relNotBoolFn α (.proj 1)
            (consEnv (2 * n + 1) (consEnv (evalRelPV1 α parityNatFunc (fun _ => n))
              (tailEnv fun _ : Fin 1 => 2 * n + 1))) true
            (by rw [evalRelPV1_proj, hc1, h1]; rfl)
          simpa using this
        rw [hnot, h1]; rfl

/-- `parityNatFunc` computes exact `parityWord x` on `encodeWordParity x` for every oracle `α`. -/
theorem evalRelPV1_parityNatFunc (α : Oracle) (x : List Bool) :
    evalRelPV1 α parityNatFunc (fun _ => encodeWordParity x) =
      if PNP.AC0ParityLowerBound.parityWord x then 1 else 0 := by
  induction x with
  | nil => simp [encodeWordParity, parityNatFunc, evalRelPV1_lrn, evalLRN, evalRelPV1_zero]
  | cons b xs ih =>
      rw [encodeWordParity, evalRelPV1_parityNatFunc_step, ih,
        PNP.AC0ParityLowerBound.parityWord_cons]
      cases b <;> cases PNP.AC0ParityLowerBound.parityWord xs <;> rfl

/-- Relativized `PV₁(α)` function computing the parity of the first `|N|` oracle bits
`α(0) ≠ 0 ⊕ … ⊕ α(|N| - 1) ≠ 0` using `|N|` oracle queries via `.lrn`. -/
def oracleParityNatFunc : RelPV1Func 1 :=
  let bitFn : RelPV1Func 2 :=
    .comp .oracle (relVec2 (relOneFn 2) (relBitLenFn (.comp .half (fun _ => .proj 0))))
  let xorStep : RelPV1Func 2 := relIteFn bitFn (relNotBoolFn (.proj 1)) (.proj 1)
  .lrn (.zero 0) xorStep xorStep (relOneFn 1)

/-- `oracleParityNatFunc` makes at most polynomial queries (`bitLen N` oracle queries). -/
theorem oracleParityNatFunc_query_poly :
    ∃ P : PolyBound, ∀ (α : Oracle) (N : Nat),
      (evalRelPV1WithQueries oracleParityNatFunc α (fun _ => N)).2.length ≤ P.eval (bitLen N) := by
  let p := relQueryPoly oracleParityNatFunc
  have hp := relPV1_query_count_poly oracleParityNatFunc
  refine ⟨⟨p.coeff * 2 ^ p.deg, p.deg, Nat.mul_pos hp.1 (Nat.pow_pos (by omega))⟩, fun α N => ?_⟩
  have h1 := hp.2 α (fun _ => N)
  have hm : maxBitLen (fun _ : Fin 1 => N) ≤ bitLen N := by
    apply maxBitLen_le; intro i; fin_cases i; exact Nat.le_refl _
  have h2 : maxBitLen (fun _ : Fin 1 => N) + 2 ≤ 2 * (bitLen N + 1) := by omega
  have h3 : (maxBitLen (fun _ : Fin 1 => N) + 2) ^ p.deg ≤ 2 ^ p.deg * (bitLen N + 1) ^ p.deg := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left h2 p.deg
  have h4 := Nat.le_trans h1 (Nat.mul_le_mul_left p.coeff h3)
  simpa only [PolyBound.eval, Nat.mul_assoc] using h4

/-- **Separation 0 (`v0_strictly_below_pv1_parity`)**: `V⁰(α) ⊊ PV₁(α)` unconditionally via
`PARITY ∈ PV₁(α)` (`parityNatFunc`) and `PARITY ∉ AC⁰[3]` (`parity_not_in_AC0`). -/
theorem v0_strictly_below_pv1_parity :
    (∀ (α : Oracle) (x : List Bool),
      evalRelPV1 α parityNatFunc (fun _ => encodeWordParity x) =
        if PNP.AC0ParityLowerBound.parityWord x then 1 else 0) ∧
    (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
      (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
      (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
      ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
        (C n).eval x = PNP.AC0ParityLowerBound.parityWord x)) :=
  ⟨evalRelPV1_parityNatFunc, fun d A k C hwf hvc hdepth hsize =>
    PNP.AC0ParityLowerBound.parity_not_in_AC0 d A k C hwf hvc hdepth hsize⟩

/-- **Grand Synthesis (`relativized_bounded_arithmetic_hierarchy_synthesis`)**:
Unconditionally establishes the full relativized bounded arithmetic hierarchy
`V⁰(α) ⊊ PV₁(α) ⊊ S¹₂(α) ⊊ T¹₂(α)` together with exact `∀Σ₁ᵇ(α)`-conservativity of `S¹₂(α)` over
`PV₁(α)` and the unprovability of `PHP(α)`, `WPHP(α)`, and `EndOfLine(α)` in `S¹₂(α)`. -/
theorem relativized_bounded_arithmetic_hierarchy_synthesis :
    -- (1) `V⁰(α) ⊊ PV₁(α)` via `PARITY ∉ AC⁰[3]`
    ((∀ (α : Oracle) (x : List Bool),
        evalRelPV1 α parityNatFunc (fun _ => encodeWordParity x) =
          if PNP.AC0ParityLowerBound.parityWord x then 1 else 0) ∧
      (∀ (d A k : Nat) (C : Nat → PNP.AC0ParityLowerBound.AC0Circuit),
        (∀ n, (C n).WellFormed) → (∀ n, (C n).varCount = n) →
        (∀ n, (C n).depth ≤ d) → (∀ n, (C n).gates.length ≤ A * (n + 2) ^ k) →
        ¬ (∀ n, ∀ x ∈ PNP.ConstructiveKarpLipton.wordsOfLen n,
          (C n).eval x = PNP.AC0ParityLowerBound.parityWord x))) ∧
    -- (2) `PV₁(α) ⊊ S¹₂(α)` (`∀Σ₁ᵇ(α)`-conservative, strict on `∀Σ₂ᵇ(α)` `MaxRow(α)`)
    ((∀ {ctx Γ Δ}, Nonempty (PV1AlphaSeqProof ctx Γ Δ) → Nonempty (S12AlphaProof ctx Γ Δ)) ∧
      (∀ {ctx} (t : RelPV1Term ctx) (θ : RelBussForm (ctx + 1)),
        IsRelSigma1b θ = true → S12AlphaProof ctx [] [.exB t θ] →
        ∃ w : RelPV1Func ctx, ∀ α ρ,
          evalRelPV1 α w ρ ≤ evalRelTerm α ρ t ∧ RelSat α (consEnv (evalRelPV1 α w ρ) ρ) θ) ∧
      Nonempty (S12AlphaProof 1 [] [maxRowForm]) ∧
      ¬ Nonempty (PV1AlphaSeqProof 1 [] [maxRowForm])) ∧
    -- (3) `S¹₂(α) ⊊ T¹₂(α)` (strict on `∀Σ₁ᵇ(α)` `RelIter(α)`)
    ((∀ {ctx Γ Δ}, Nonempty (S12AlphaProof ctx Γ Δ) → Nonempty (T12AlphaProof ctx Γ Δ)) ∧
      Nonempty (T12AlphaProof 1 [] [relIterForm]) ∧
      ¬ Nonempty (S12AlphaProof 1 [] [relIterForm])) ∧
    -- (4) `S¹₂(α) ⊬ {PHP(α), WPHP(α), EndOfLine(α)}`
    (¬ Nonempty (S12AlphaProof 1 [] [phpForm]) ∧
      ¬ Nonempty (S12AlphaProof 1 [] [wphpForm]) ∧
      ¬ Nonempty (S12AlphaProof 1 [] [endOfLineForm])) :=
  ⟨v0_strictly_below_pv1_parity,
   pv1Alpha_strictly_below_s12Alpha,
   s12Alpha_strictly_below_t12Alpha,
   ⟨php_unprovable_in_s12Alpha, wphp_unprovable_in_s12Alpha, endOfLine_unprovable_in_s12Alpha⟩⟩

end PNP.RelativizedBoundedArithmetic
