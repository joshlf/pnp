import PNP.S12ToG1StarBussOrder

/-!
# Complete `BussBasicAx` & `bitLenMono` Compilation in Tree-Like `G_1^*`

This module completes the propositional `G_1^*` compilation of Buss's `BASIC` axiom system
(`BussBasicAx` from `PNP.BussS12WitnessingCore`) at uniform polynomial proof size
(Krajíček and Pudlák 1990; Krajíček 1995, Ch. 9):

1. **Section 1 — Order, Equality, & Binary-Notation `BussBasicAx` Compilers:**
   - Rank-`1` combinators (`gStarBCutQFreePoly`, `g1StarB_proveLeR_g1`, `g1StarB_proveImpLeLeR_g1`,
     `LeChain.transferBvEq`).
   - Uniform polynomial-size `G_1^*` derivations of `leZero`, `leRefl`, `leTrans`, `leAntisym`,
     `leTotal`, `eqDec`, `leDec`, `halfLe`, `leS0`, `s0LeS1`, `bitLenZero`, `binaryCases`, and
     `bitLenLeSelf`.
2. **Section 2 — Propositional `bitLenMono` (`t₁ ≤ t₂ → |t₁| ≤ |t₂|`):**
   - High-bit zero propagation `g0StarB_le_tail_zero` on `LeChain`s.
   - Synchronized top-down `compileLRNLoop` monotonicity induction `g1StarB_bitLenLoop_sync_mono`
     combining `g0StarB_le_shiftRight_mono`, `g0StarB_compileLRNLoop_zero_prefix`,
     `g0StarB_compileSucc_spec`, `g0StarB_succ_mono`, and `g0StarB_addBvMin_mono`.
3. **Section 3 — Choice-Free `BussBasicAxData` & Unified Compiler (`g1StarB_bussBasicAxData`):**
   - `BussBasicAxData`, choice-free reification `bussBasicAx_to_nonempty_data`, `bussBasicAxPoly`,
     and `g1StarB_bussBasicAxData` covering all 15 `BussBasicAx` constructors.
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

/-! ## Section 1: Order, Equality, & Binary-Notation `BussBasicAx` Compilers -/

/-- Cast the head succedent formula of a `GStarBounded` derivation with arbitrary budget `B`. -/
private def GStarBounded.castHeadR {r : Nat} {Γ Δ : List QForm} {R₁ R₂ : QForm} {B : Nat}
    (d : GStarBounded r Γ (R₁ :: Δ) B) (h : R₁ = R₂) :
    GStarBounded r Γ (R₂ :: Δ) B := by
  subst h; exact d

/-- Rank-polymorphic quantifier-free cut in `GStarBounded r` with `polyCost` accounting. -/
def gStarBCutQFreePoly {r : Nat} {Γ Δ : List QForm} {Q : QForm} {P₁ P₂ : Nat} (QSz : Nat)
    (hQF : IsQFree Q = true) (hQSz : qSize Q ≤ QSz)
    (d₁ : GStarBounded r Γ (Q :: Δ) (polyCost P₁ Γ Δ))
    (d₂ : GStarBounded r (Q :: Γ) Δ (polyCost P₂ (Q :: Γ) Δ)) :
    GStarBounded r Γ Δ (polyCost (P₁ + P₂ + QSz + 5) Γ Δ) :=
  (GStarBounded.cutQFree Q hQF d₁ d₂).mono (by
    let P := P₁ + P₂ + QSz + 5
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
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hS h1) h2) hSum)

/-- Rank-`1` variant of `g1StarB_proveLeR` allowing `G_1^*` fresh `LeChain` allocations inside `hBody`. -/
def g1StarB_proveLeR_g1 {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (t₁ t₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBody : ∀ (b : Nat) {Γ' Δ' : List QForm},
      (∀ a ∈ Γ, a ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env t₁ t₂).1 b, φ ∈ Γ') →
      GStarBounded 1 Γ' (.fvar (b + (compileLeCircuit m env t₁ t₂).2) :: Δ')
        (polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.le t₁ t₂) :: Δ)
      (polyCost ((proveLePoly pBody t₁ t₂).eval M) Γ Δ) :=
  let hSpec := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  let b := freshBase (compileLeCircuit m env t₁ t₂).1 Γ Δ
  let dG1 := (hBody b (fun _ ha => List.mem_append_right _ ha)
    (fun _ hφ => List.mem_append_left _ hφ)).mono (polyCost_mono_consR _ _ Δ _)
  let dPack := g1StarB_packSigmaR_auto
    (compileLeCircuit m env t₁ t₂).1 (compileLeCircuit m env t₁ t₂).2 Γ Δ _ hSpec.1 hSpec.2.2.1 dG1
  let hb := atomDualPoly_bounds (compileLeCircuit m env t₁ t₂).1.size
    (compileLeCircuit m env t₁ t₂).1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpec.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  dPack.mono (proveLePoly_arith
    (compileLeCircuit m env t₁ t₂).1.size (compileLeCircuit m env t₁ t₂).1.maxLeafSize
    (circuitPackBudget (compileLeCircuit m env t₁ t₂).1)
    (qListSize (circuitDefList (compileLeCircuit m env t₁ t₂).1 b)) M
    pBody (atomDualPoly t₁ t₂) hb.2.2.2
    (Nat.le_trans hSpec.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    (qListSize_circuitDefListAux_le b (compileLeCircuit m env t₁ t₂).1.gatesRev)
    hb.1 Γ Δ (circuitDefList (compileLeCircuit m env t₁ t₂).1 b)
    (.fvar (b + (compileLeCircuit m env t₁ t₂).2))
    (circuitDefListAux_length b (compileLeCircuit m env t₁ t₂).1.gatesRev)
    (Nat.le_refl _) rfl)

/-- Rank-`1` variant of `g1StarB_proveImpLeLeR` allowing `G_1^*` fresh `LeChain` allocations inside `hBody`. -/
def g1StarB_proveImpLeLeR_g1 {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M)
    (l₁ l₂ r₁ r₂ : PV1Term false ctx) (pBody : PolyBound) (Γ Δ : List QForm)
    (hBody : ∀ (bL bR : Nat) {Γ' Δ' : List QForm},
      .fvar (bL + (compileLeCircuit m env l₁ l₂).2) ∈ Γ' →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env l₁ l₂).1 bL, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList (compileLeCircuit m env r₁ r₂).1 bR, φ ∈ Γ') →
      GStarBounded 1 Γ' (.fvar (bR + (compileLeCircuit m env r₁ r₂).2) :: Δ')
        (polyCost (pBody.eval M) Γ' Δ')) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.le l₁ l₂) (.le r₁ r₂)) :: Δ)
      (polyCost ((impAtomLePoly pBody l₁ l₂ r₁ r₂).eval M) Γ Δ) :=
  let hSzL := (qSize_atomPol_le_dualPoly hA hM false l₁ l₂).2
  let hSzR := (qSize_atomPol_le_dualPoly hA hM true r₁ r₂).2
  let dLe := (g1StarB_proveLeR_g1 env hA hM r₁ r₂ pBody
    (.fvar (freshBase (compileLeCircuit m env l₁ l₂).1 Γ
        (translateBussFormPol true m env (.le r₁ r₂) :: Δ) +
        (compileLeCircuit m env l₁ l₂).2) ::
      (circuitDefList (compileLeCircuit m env l₁ l₂).1
        (freshBase (compileLeCircuit m env l₁ l₂).1 Γ
          (translateBussFormPol true m env (.le r₁ r₂) :: Δ)) ++ Γ))
    Δ
    (fun bR {_ _} hSubL hDefR =>
      hBody _ bR (hSubL _ List.mem_cons_self)
        (fun _ hφ => hSubL _ (List.mem_cons_of_mem _ (List.mem_append_left _ hφ)))
        hDefR)).mono (polyCost_mono_consR _ _ Δ (translateBussFormPol true m env (.le r₁ r₂)))
  let dUn := g1StarB_unpackLeFalseL env hA hM l₁ l₂ (proveLePoly pBody r₁ r₂) Γ
    (translateBussFormPol true m env (.le r₁ r₂) :: Δ) dLe
  (gStarB_impR_polyR
    (translateBussFormPol false m env (.le l₁ l₂))
    (translateBussFormPol true m env (.le r₁ r₂))
    ((atomDualPoly l₁ l₂).eval M + 1) ((atomDualPoly r₁ r₂).eval M)
    (Nat.le_trans hSzL (Nat.le_succ _)) hSzR dUn).mono
    (impAtomEqPoly_arith M _ _ (unpackAtomPoly (proveLePoly pBody r₁ r₂) l₁ l₂)
      (atomDualPoly l₁ l₂) (atomDualPoly r₁ r₂) (Nat.le_refl _) (Nat.le_refl _))

/-- `G_0^*` tautology `qIff .bot .bot` in `polyCost 1400`. -/
def g0StarB_bot_iff_bot1400 {Γ Δ : List QForm} :
    GStarBounded 0 Γ (qIff .bot .bot :: Δ) (polyCost 1400 Γ Δ) :=
  (g0StarBRule (k := 0) Fin.elim0 (fun r => Fin.elim0 r)
    [] (BoolForm.iff .bot .bot) Γ Δ (by decide) (fun _ h => nomatch h)
    1 (Nat.le_refl 1) (fun r => Fin.elim0 r) (by decide) (by decide)
    ⟨(fun _ h => nomatch h), by decide⟩).castR rfl

/-- `G_0^*` tautology `qIff A A` for unit-size quantifier-free atom `A` in `polyCost 1400`. -/
private def g0StarB_atom_iff_refl1400 {Γ Δ : List QForm} (A : QForm)
    (hQF : IsQFree A = true) (hSz : qSize A = 1) :
    GStarBounded 0 Γ (qIff A A :: Δ) (polyCost 1400 Γ Δ) :=
  (g0StarBRule (k := 1) ![A] (fun r => by fin_cases r; exact hQF)
    [] (BoolForm.iff (.var 0) (.var 0)) Γ Δ (by decide) (fun _ h => nomatch h)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq hSz)
    (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castR rfl

/-- Lift a membership `Q ∈ Γ` (`qSize Q ≤ 7`) into `GStarBounded 0 Γ (Q :: Δ) (polyCost 1400 Γ Δ)`. -/
private def g0StarB_mem_poly1400 {Γ Δ : List QForm} (Q : QForm) (hMem : Q ∈ Γ) (hSz : qSize Q ≤ 7) :
    GStarBounded 0 Γ (Q :: Δ) (polyCost 1400 Γ Δ) :=
  (GStarBounded.ax Q hMem List.mem_cons_self).mono (by
    have hs := seqSize_le_polyCost Γ (Q :: Δ)
    have hE := polyCost_ext (P₁ := 1) (P₂ := 1400) (K := 1) (Q := 7) Γ Δ [] [Q]
      (by simp) (by simp only [qListSize]; omega) (by decide) (by decide)
    simp only [List.nil_append, List.cons_append] at hE
    exact Nat.le_trans hs (Nat.le_trans hE
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))))

/-- Modus ponens for unit-size quantifier-free atoms: from `A ∈ Γ` and `Γ ⊢ A → B, B :: Δ`,
derive `Γ ⊢ B :: Δ`. -/
private def g0StarB_mp_atom {Γ Δ : List QForm} {P : Nat} (A B : QForm)
    (hAQF : IsQFree A = true) (hASz : qSize A = 1)
    (hBQF : IsQFree B = true) (hBSz : qSize B = 1) (hA : A ∈ Γ)
    (dImp : GStarBounded 0 Γ (.imp A B :: B :: Δ) (polyCost P Γ (B :: Δ))) :
    GStarBounded 0 Γ (B :: Δ) (polyCost (P + 1500) Γ Δ) :=
  have hImpQF : IsQFree (.imp A B) = true := by
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hAQF hBQF ⊢
    exact ⟨⟨hAQF.1, hBQF.1⟩, ⟨hAQF.2, hBQF.2⟩⟩
  have hImpSz : qSize (.imp A B) ≤ 3 := by simp only [qSize, hASz, hBSz]; decide
  let dR := g0StarBRuleR (k := 2) ![A, B]
    (fun r => by fin_cases r; exact hAQF; exact hBQF)
    [.var 0, .imp (.var 0) (.var 1)] (.var 1) (.imp A B :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact List.mem_cons_of_mem _ hA
      · exact List.mem_cons_self)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq hASz; exact Nat.le_of_eq hBSz)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> decide), by decide⟩
  ((g0StarBCutPolyGen 3 hImpQF hImpSz dImp (dR.castHeadR rfl)).dropRPoly
    (Nat.le_of_eq hBSz)).mono (polyCost_mono (by omega) Γ Δ)

/-- Binary modus ponens for unit-size atoms: from `A, B ∈ Γ` and `Γ ⊢ (A ∧ B) → C, C :: Δ`,
derive `Γ ⊢ C :: Δ`. -/
private def g0StarB_mp_and_atoms {Γ Δ : List QForm} {P : Nat} (A B C : QForm)
    (hAQF : IsQFree A = true) (hASz : qSize A = 1)
    (hBQF : IsQFree B = true) (hBSz : qSize B = 1)
    (hCQF : IsQFree C = true) (hCSz : qSize C = 1) (hA : A ∈ Γ) (hB : B ∈ Γ)
    (dImp : GStarBounded 0 Γ (.imp (.and A B) C :: C :: Δ) (polyCost P Γ (C :: Δ))) :
    GStarBounded 0 Γ (C :: Δ) (polyCost (P + 1500) Γ Δ) :=
  have hImpQF : IsQFree (.imp (.and A B) C) = true := by
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hAQF hBQF hCQF ⊢
    exact ⟨⟨⟨hAQF.1, hBQF.1⟩, hCQF.1⟩, ⟨⟨hAQF.2, hBQF.2⟩, hCQF.2⟩⟩
  have hImpSz : qSize (.imp (.and A B) C) ≤ 5 := by simp only [qSize, hASz, hBSz, hCSz]; decide
  let dR := g0StarBRuleR (k := 3) ![A, B, C]
    (fun r => by fin_cases r; exact hAQF; exact hBQF; exact hCQF)
    [.var 0, .var 1, .imp (.and (.var 0) (.var 1)) (.var 2)] (.var 2)
    (.imp (.and A B) C :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ hA
      · exact List.mem_cons_of_mem _ hB
      · exact List.mem_cons_self)
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq hASz
      · exact Nat.le_of_eq hBSz
      · exact Nat.le_of_eq hCSz)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
  ((g0StarBCutPolyGen 5 hImpQF hImpSz dImp (dR.castHeadR rfl)).dropRPoly
    (Nat.le_of_eq hCSz)).mono (polyCost_mono (by omega) Γ Δ)

/-- Convert a `GStarBounded r Γ Δ B` into continuation form `0 + B`. -/
private def GStarBounded.toZeroAdd {r : Nat} {Γ Δ : List QForm} {B : Nat}
    (d : GStarBounded r Γ Δ B) :
    GStarBounded r Γ Δ (0 + B) :=
  d.mono (by rw [Nat.zero_add])

/-- Strip a leading `0 +` from a `GStarBounded` budget. -/
private def GStarBounded.ofZeroAdd {r : Nat} {Γ Δ : List QForm} {B : Nat}
    (d : GStarBounded r Γ Δ (0 + B)) :
    GStarBounded r Γ Δ B :=
  d.mono (by rw [Nat.zero_add])

/-- Transfer any `LeChain Γ u v N PStep` across pointwise `bvEqList` to `LeChain Γ u' v' N (PStep + 5000)`. -/
def LeChain.transferBvEq {W₁ W₂ W₃ W₄ N PStep : Nat} {Γ : List QForm}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {u' : BitVecQ W₃} {v' : BitVecQ W₄}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hu' : BitVecAtom u') (hv' : BitVecAtom v')
    (ch : LeChain Γ u v N PStep)
    (hU : ∀ k < Nat.max W₃ W₁, bvBitEq u' u k ∈ Γ)
    (hV : ∀ k < Nat.max W₄ W₂, bvBitEq v' v k ∈ Γ) :
    LeChain Γ u' v' N (PStep + 5000) where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base := fun Γ' Δ' hSub => (ch.base Γ' Δ' hSub).mono (polyCost_mono (by omega) _ _)
  step := fun k hk Γ' Δ' hSub => by
    let goal := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u' k) (bitAt v' k) (ch.wire k))
    let qS := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v k) (ch.wire k))
    let dS := ch.step k hk Γ' (goal :: Δ') hSub
    let dEqU := g0StarB_bvBitEq_any hu' hu (qS :: Γ') (goal :: Δ')
      (fun j hj => List.mem_cons_of_mem _ (hSub _ (hU j hj))) k
    let dEqV := g0StarB_bvBitEq_any hv' hv (bvBitEq u' u k :: qS :: Γ') (goal :: Δ')
      (fun j hj => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hSub _ (hV j hj)))) k
    let dFin := g0StarBRuleR (k := 6)
      ![ch.wire (k + 1), bitAt u k, bitAt v k, ch.wire k, bitAt u' k, bitAt v' k]
      (fun r => by
        fin_cases r
        · exact (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
        · exact isQFree_bitAt hu k
        · exact isQFree_bitAt hv k
        · exact (ch.wire_atom k (Nat.le_of_lt hk)).1
        · exact isQFree_bitAt hu' k
        · exact isQFree_bitAt hv' k)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 4) (.var 1), BoolForm.iff (.var 5) (.var 2)]
      (BoolForm.iff (.var 0) (bvLeStepBF (.var 4) (.var 5) (.var 3)))
      (bvBitEq v' v k :: bvBitEq u' u k :: qS :: Γ') Δ' (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r
        · exact Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hu k)
        · exact Nat.le_of_eq (qSize_bitAt hv k)
        · exact Nat.le_of_eq (ch.wire_atom k (Nat.le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hu' k)
        · exact Nat.le_of_eq (qSize_bitAt hv' k))
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
    have hSzS : qSize qS ≤ 30 := by
      dsimp only [qS, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu k) (qSize_bitAt hv k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hSzG : qSize goal ≤ 30 := by
      dsimp only [goal, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu' k) (qSize_bitAt hv' k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hQFS : IsQFree qS = true := isQFree_qIff
      (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
      (isQFree_bvLeStepForm (isQFree_bitAt hu k) (isQFree_bitAt hv k)
        (ch.wire_atom k (Nat.le_of_lt hk)).1)
    exact ((g0StarBCutPolyGen 30 hQFS hSzS dS
      (g0StarBCutPolyGen 7 (isQFree_bvBitEq hu' hu k) (Nat.le_of_eq (qSize_bvBitEq hu' hu k)) dEqU
        (g0StarBCutPolyGen 7 (isQFree_bvBitEq hv' hv k) (Nat.le_of_eq (qSize_bvBitEq hv' hv k)) dEqV
          (dFin.castHeadR rfl)))).dropRPoly hSzG).mono
      (polyCost_mono (by omega) Γ' Δ')

/-- Transfer a `LeChain Γ u v N PStep` on the left argument only (`u' = u`). -/
def LeChain.transferBvEqL {W₁ W₂ W₃ N PStep : Nat} {Γ : List QForm}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {u' : BitVecQ W₃}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hu' : BitVecAtom u')
    (ch : LeChain Γ u v N PStep)
    (hU : ∀ k < Nat.max W₃ W₁, bvBitEq u' u k ∈ Γ) :
    LeChain Γ u' v N (PStep + 3500) where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base := fun Γ' Δ' hSub => (ch.base Γ' Δ' hSub).mono (polyCost_mono (by omega) _ _)
  step := fun k hk Γ' Δ' hSub => by
    let goal := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u' k) (bitAt v k) (ch.wire k))
    let qS := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v k) (ch.wire k))
    let dS := ch.step k hk Γ' (goal :: Δ') hSub
    let dEqU := g0StarB_bvBitEq_any hu' hu (qS :: Γ') (goal :: Δ')
      (fun j hj => List.mem_cons_of_mem _ (hSub _ (hU j hj))) k
    let dFin := g0StarBRuleR (k := 5)
      ![ch.wire (k + 1), bitAt u k, bitAt v k, ch.wire k, bitAt u' k]
      (fun r => by
        fin_cases r
        · exact (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
        · exact isQFree_bitAt hu k
        · exact isQFree_bitAt hv k
        · exact (ch.wire_atom k (Nat.le_of_lt hk)).1
        · exact isQFree_bitAt hu' k)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 4) (.var 1)]
      (BoolForm.iff (.var 0) (bvLeStepBF (.var 4) (.var 2) (.var 3)))
      (bvBitEq u' u k :: qS :: Γ') Δ' (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r
        · exact Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hu k)
        · exact Nat.le_of_eq (qSize_bitAt hv k)
        · exact Nat.le_of_eq (ch.wire_atom k (Nat.le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hu' k))
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩
    have hSzS : qSize qS ≤ 30 := by
      dsimp only [qS, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu k) (qSize_bitAt hv k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hSzG : qSize goal ≤ 30 := by
      dsimp only [goal, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu' k) (qSize_bitAt hv k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hQFS : IsQFree qS = true := isQFree_qIff
      (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
      (isQFree_bvLeStepForm (isQFree_bitAt hu k) (isQFree_bitAt hv k)
        (ch.wire_atom k (Nat.le_of_lt hk)).1)
    exact ((g0StarBCutPolyGen 30 hQFS hSzS dS
      (g0StarBCutPolyGen 7 (isQFree_bvBitEq hu' hu k) (Nat.le_of_eq (qSize_bvBitEq hu' hu k)) dEqU
        (dFin.castHeadR rfl))).dropRPoly hSzG).mono
      (polyCost_mono (by omega) Γ' Δ')

/-- Transfer a `LeChain Γ u v N PStep` on the right argument only (`v' = v`). -/
def LeChain.transferBvEqR {W₁ W₂ W₄ N PStep : Nat} {Γ : List QForm}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {v' : BitVecQ W₄}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hv' : BitVecAtom v')
    (ch : LeChain Γ u v N PStep)
    (hV : ∀ k < Nat.max W₄ W₂, bvBitEq v' v k ∈ Γ) :
    LeChain Γ u v' N (PStep + 3500) where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base := fun Γ' Δ' hSub => (ch.base Γ' Δ' hSub).mono (polyCost_mono (by omega) _ _)
  step := fun k hk Γ' Δ' hSub => by
    let goal := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v' k) (ch.wire k))
    let qS := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v k) (ch.wire k))
    let dS := ch.step k hk Γ' (goal :: Δ') hSub
    let dEqV := g0StarB_bvBitEq_any hv' hv (qS :: Γ') (goal :: Δ')
      (fun j hj => List.mem_cons_of_mem _ (hSub _ (hV j hj))) k
    let dFin := g0StarBRuleR (k := 5)
      ![ch.wire (k + 1), bitAt u k, bitAt v k, ch.wire k, bitAt v' k]
      (fun r => by
        fin_cases r
        · exact (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
        · exact isQFree_bitAt hu k
        · exact isQFree_bitAt hv k
        · exact (ch.wire_atom k (Nat.le_of_lt hk)).1
        · exact isQFree_bitAt hv' k)
      [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
       BoolForm.iff (.var 4) (.var 2)]
      (BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 4) (.var 3)))
      (bvBitEq v' v k :: qS :: Γ') Δ' (by decide)
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl
        · exact List.mem_cons_of_mem _ List.mem_cons_self
        · exact List.mem_cons_self)
      1 (Nat.le_refl 1)
      (fun r => by
        fin_cases r
        · exact Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hu k)
        · exact Nat.le_of_eq (qSize_bitAt hv k)
        · exact Nat.le_of_eq (ch.wire_atom k (Nat.le_of_lt hk)).2
        · exact Nat.le_of_eq (qSize_bitAt hv' k))
      (by decide) (by decide)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl <;> decide), by decide⟩
    have hSzS : qSize qS ≤ 30 := by
      dsimp only [qS, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu k) (qSize_bitAt hv k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hSzG : qSize goal ≤ 30 := by
      dsimp only [goal, qIff]
      simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).2,
        qSize_bvLeStepForm (qSize_bitAt hu k) (qSize_bitAt hv' k)
          (ch.wire_atom k (Nat.le_of_lt hk)).2]; decide
    have hQFS : IsQFree qS = true := isQFree_qIff
      (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hk)).1
      (isQFree_bvLeStepForm (isQFree_bitAt hu k) (isQFree_bitAt hv k)
        (ch.wire_atom k (Nat.le_of_lt hk)).1)
    exact ((g0StarBCutPolyGen 30 hQFS hSzS dS
      (g0StarBCutPolyGen 7 (isQFree_bvBitEq hv' hv k) (Nat.le_of_eq (qSize_bvBitEq hv' hv k)) dEqV
        (dFin.castHeadR rfl))).dropRPoly hSzG).mono
      (polyCost_mono (by omega) Γ' Δ')

/-- Pure arithmetic budget lemma for `g1StarB_buss_leZero`. -/
private theorem buss_leZero_arith (N W : Nat) (hNW : N ≤ W) :
    1400 + ((N + 1) * (9000 + 1460) + 9000 + 1460) + 7 + 5 + 1 + 2 ≤
      (14000 + 1) * W + (25000 + 1) := by
  omega

/-- Pure arithmetic budget lemma for `g1StarB_buss_leRefl`. -/
private theorem buss_leRefl_arith (C N W : Nat) (hNW : N ≤ W) :
    C + ((N + 1) * (9000 + 3500) + 9000 + 3500) + 8 * N + 1 + 2 ≤
      C + (14000 + 1) * W + (26000 + 1) := by
  omega

/-- Pure arithmetic budget lemma for `g1StarB_buss_leTrans`. -/
private theorem buss_leTrans_arith (C1 C2 C3 N W1 W2 W3 W : Nat)
    (hNW : N ≤ W) (hW1 : W1 ≤ W) (hW2 : W2 ≤ W) (hW3 : W3 ≤ W) :
    C1 + (C2 + (C3 + ((N + 1) * (9000 + (9000 + 3500) + (9000 + 5000) + 7100) +
      9000 + (9000 + 3500) + (9000 + 5000) + 7100 + 1500) + 8 * W3) + 8 * W2) + 8 * W1 + 1 + 2 ≤
      (C1 + C2 + C3) + (90000 + 1) * W + (150000 + 1) := by
  omega

/-- Pure arithmetic budget lemma for `g1StarB_buss_leAntisym`. -/
private theorem buss_leAntisym_arith (C1 C2 N W1 W2 W : Nat)
    (hNW : N ≤ W) (hW1 : W1 ≤ W) (hW2 : W2 ≤ W) :
    C1 + (C2 + (C2 + (C1 + (((N + 1) * (2 * (9000 + 5000) + 2 * (9000 + 5000) + 3200) +
      2 * (9000 + 5000) + 2 * (9000 + 5000) + 3200) + 32 + 8 * N) + 8 * W1) + 8 * W2) + 8 * W2) + 8 * W1 ≤
      ((C1 + C1) + (C2 + C2)) + (90000 + 1) * W + (150000 + 1) := by
  omega

/-- Pure arithmetic budget lemma for `g1StarB_buss_leTotal`. -/
private theorem buss_leTotal_arith (C1 C2 N W1 W2 W : Nat)
    (hNW : N ≤ W) (hW1 : W1 ≤ W) (hW2 : W2 ≤ W) :
    C1 + (C2 + ((N + 1) * (9000 + (9000 + 5000) + 1500) + 9000 + (9000 + 5000) + 1500) + 8 * W2) +
      8 * W1 + 3 + 2 ≤ (C1 + C2) + (40000 + 1) * W + (60000 + 1) := by
  omega

/-- Pure arithmetic budget lemma for `g1StarB_buss_halfLe`. -/
private theorem buss_halfLe_arith (C W B : Nat) (hWB : W ≤ B) :
    C + ((W * (1400 + 7 + 2) + 1400 + 1) + ((W + 1) * (9000 + 3500 + 1500) +
      (9000 + 3500) + 3000) + W + 7 * W) + 8 * W + 1 + 2 ≤
      C + (25000 + 1) * B + (55000 + 1) := by
  omega

/-- Pure arithmetic budget lemma for `g1StarB_buss_leS0`. -/
private theorem buss_leS0_arith (C W B : Nat) (hWB : W ≤ B) :
    C + (((W + 1) * (1400 + 7 + 2) + 1400 + 1) + (((W + 1) + 1) * (9000 + 3500 + 1500) +
      (9000 + 3500) + 3000) + (W + 1) + 7 * (W + 1)) + 8 * W + 1 + 2 ≤
      C + (25000 + 1) * B + (55000 + 1) := by
  omega

/-- Pure arithmetic budget lemma for `g1StarB_buss_s0LeS1`. -/
private theorem buss_s0LeS1_arith (C W B : Nat) (hWB : W ≤ B) :
    C + (((W + 1) + 1) * (9000 + 1460) + 9000 + 1460) + 8 * W + 1 + 2 ≤
      C + (25000 + 1) * B + (55000 + 1) := by
  omega

/-- Constructive `PolyBound` envelope for `BussBasicAx.leZero t`. -/
def bussLeZeroBodyPoly {ctx : Nat} (t : PV1Term false ctx) : PolyBound :=
  ((PolyBound.const 14000).mul (termBitPoly t)).add (PolyBound.const 25000)

/-- `BussBasicAx.leZero`: `0 ≤ t` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_leZero {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.le zeroTerm t) :: Δ)
      (polyCost ((proveLePoly (bussLeZeroBodyPoly t) zeroTerm t).eval M) Γ Δ) :=
  g1StarB_proveLeR env hA hM zeroTerm t (bussLeZeroBodyPoly t) Γ Δ (fun b {Γ' Δ'} _ hDef => by
    let r1 := compileTerm QCircuit.empty m env zeroTerm
    let r2 := compileTerm r1.circuit m env t
    let N := Nat.max (termWidth m zeroTerm) (termWidth m t)
    have hW1 : termWidth m zeroTerm = 0 := rfl
    have hNW : N ≤ (termBitPoly t).eval M := by
      have ht := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
      exact Nat.max_le.mpr ⟨by rw [hW1]; exact Nat.zero_le _, ht⟩
    let dBot := g0StarB_bot_iff_bot1400 (Γ := Γ')
      (Δ := .fvar (b + (compileLeCircuit m env zeroTerm t).2) :: Δ')
    have hZeroMem : ∀ k < N, qIff (bitAt (circuitBitVec b r1.wires) k) .bot ∈
        qIff .bot .bot :: Γ' := by
      intro k _
      have hBot : bitAt (circuitBitVec b r1.wires) k = .bot := by
        simp only [bitAt, hW1, Nat.not_lt_zero, ↓reduceDIte]
      rw [hBot]; exact List.mem_cons_self
    let ch' := leChain_compileLe m env zeroTerm t N (Nat.le_refl N) b (qIff .bot .bot :: Γ')
      (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ))
    let dLe := ((g0StarB_leZero (bitVecAtom_circuitBitVec b r1.wires)
      (bitVecAtom_circuitBitVec b r2.wires) ch' hZeroMem (Δ := Δ')).castHeadR
      (leChain_compileLe_wire_top m env zeroTerm t N (Nat.le_refl N) b (qIff .bot .bot :: Γ')
        (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ)))).mono
      (polyCost_mono_consR _ _ Δ' (.fvar (b + (compileLeCircuit m env zeroTerm t).2)))
    let dCut := (g0StarBCutPolyGen 7 rfl (by dsimp only [qIff]; simp only [qSize]; decide) dBot
      dLe).dropRPoly (Nat.le_refl 1)
    refine dCut.mono (polyCost_mono ?_ Γ' Δ')
    have h1 := PolyBound.le_eval_add ((PolyBound.const 14000).mul (termBitPoly t))
      (PolyBound.const 25000) M
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
    exact Nat.le_trans (buss_leZero_arith N ((termBitPoly t).eval M) hNW) h1)

/-- Constructive `PolyBound` envelope for `BussBasicAx.leRefl t`. -/
def bussLeReflBodyPoly {ctx : Nat} (t : PV1Term false ctx) : PolyBound :=
  ((termCongrPoly t).add ((PolyBound.const 14000).mul (termBitPoly t))).add (PolyBound.const 26000)

/-- `BussBasicAx.leRefl`: `t ≤ t` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_leRefl {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.le t t) :: Δ)
      (polyCost ((proveLePoly (bussLeReflBodyPoly t) t t).eval M) Γ Δ) :=
  g1StarB_proveLeR env hA hM t t (bussLeReflBodyPoly t) Γ Δ (fun b {Γ' Δ'} _ hDef => by
    let r1 := compileTerm QCircuit.empty m env t
    let r2 := compileTerm r1.circuit m env t
    let rLe := addBvLeFlex r2.circuit r1.wires r2.wires
      (fun j => Nat.lt_of_lt_of_le (r1.lt j) (r1.circuit.size_le_of_extends r2.ext)) r2.lt
    have e2 : r2.circuit.Extends (compileLeCircuit m env t t).1 :=
      r2.circuit.extends_of_logicExtends rLe.ext
    have e1 : r1.circuit.Extends (compileLeCircuit m env t t).1 :=
      r1.circuit.extends_trans r2.ext e2
    let N := Nat.max (termWidth m t) (termWidth m t)
    have hNW : N ≤ (termBitPoly t).eval M := by
      have ht := Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
      exact Nat.max_le.mpr ⟨ht, ht⟩
    let Eeq := bvEqList (circuitBitVec b r1.wires) (circuitBitVec b r2.wires)
    let ch := leChain_compileLe m env t t N (Nat.le_refl N) b (Eeq ++ Γ')
      (fun φ hφ => List.mem_append_right _ (hDef φ hφ))
    let dLeaf := ((g0StarB_leRefl_of_bvEq (bitVecAtom_circuitBitVec b r1.wires)
      (bitVecAtom_circuitBitVec b r2.wires) ch
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) (Δ := Δ')).castHeadR
      (leChain_compileLe_wire_top m env t t N (Nat.le_refl N) b (Eeq ++ Γ')
        (fun φ hφ => List.mem_append_right _ (hDef φ hφ)))).toZeroAdd
    let dAll := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b r1.wires)
      (bitVecAtom_circuitBitVec b r2.wires)
      (fun B dB => g0StarB_compileTerm_sameEnv_congr t env hA M hM e1 e2 B hDef hDef dB)
      (dLeaf.mono (Nat.add_le_add_left
        (polyCost_mono_consR _ _ Δ' (.fvar (b + (compileLeCircuit m env t t).2))) 0))).ofZeroAdd.dropRPoly
      (Nat.le_refl 1)
    refine dAll.mono (polyCost_mono ?_ Γ' Δ')
    have h1 := PolyBound.le_eval_add (termCongrPoly t) ((PolyBound.const 14000).mul (termBitPoly t)) M
    have h2 := PolyBound.le_eval_add
      ((termCongrPoly t).add ((PolyBound.const 14000).mul (termBitPoly t)))
      (PolyBound.const 26000) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h1
    rw [PolyBound.eval_const] at h2
    exact Nat.le_trans
      (buss_leRefl_arith ((termCongrPoly t).eval M) N ((termBitPoly t).eval M) hNW)
      (Nat.le_trans (Nat.add_le_add_right h1 (26000 + 1)) h2))

/-- Constructive `PolyBound` envelope for `BussBasicAx.leTrans t₁ t₂ t₃`. -/
def bussLeTransBodyPoly {ctx : Nat} (t₁ t₂ t₃ : PV1Term false ctx) : PolyBound :=
  let wSum := ((termBitPoly t₁).add (termBitPoly t₂)).add (termBitPoly t₃)
  let cSum := ((termCongrPoly t₁).add (termCongrPoly t₂)).add (termCongrPoly t₃)
  (cSum.add ((PolyBound.const 90000).mul wSum)).add (PolyBound.const 150000)

/-- `BussBasicAx.leTrans`: `(t₁ ≤ t₂ ∧ t₂ ≤ t₃) → t₁ ≤ t₃` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_leTrans {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ t₃ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.conj (.le t₁ t₂) (.le t₂ t₃)) (.le t₁ t₃)) :: Δ)
      (polyCost ((impConjLeWrapperPoly (proveLePoly (bussLeTransBodyPoly t₁ t₂ t₃) t₁ t₃)
        t₁ t₂ t₂ t₃ t₁ t₃).eval M) Γ Δ) :=
  g1StarB_proveImpConjLeLeR env hA hM t₁ t₂ t₂ t₃ t₁ t₃ (bussLeTransBodyPoly t₁ t₂ t₃) Γ Δ
    (fun bA bB bR {Γ' Δ'} hAIn hBIn hDefA hDefB hDefR => by
      let r1A := compileTerm QCircuit.empty m env t₁
      let r2A := compileTerm r1A.circuit m env t₂
      let rLeA := addBvLeFlex r2A.circuit r1A.wires r2A.wires
        (fun j => Nat.lt_of_lt_of_le (r1A.lt j) (r1A.circuit.size_le_of_extends r2A.ext)) r2A.lt
      have e2A : r2A.circuit.Extends (compileLeCircuit m env t₁ t₂).1 :=
        r2A.circuit.extends_of_logicExtends rLeA.ext
      have e1A : r1A.circuit.Extends (compileLeCircuit m env t₁ t₂).1 :=
        r1A.circuit.extends_trans r2A.ext e2A
      let r2B := compileTerm QCircuit.empty m env t₂
      let r3B := compileTerm r2B.circuit m env t₃
      let rLeB := addBvLeFlex r3B.circuit r2B.wires r3B.wires
        (fun j => Nat.lt_of_lt_of_le (r2B.lt j) (r2B.circuit.size_le_of_extends r3B.ext)) r3B.lt
      have e3B : r3B.circuit.Extends (compileLeCircuit m env t₂ t₃).1 :=
        r3B.circuit.extends_of_logicExtends rLeB.ext
      have e2B : r2B.circuit.Extends (compileLeCircuit m env t₂ t₃).1 :=
        r2B.circuit.extends_trans r3B.ext e3B
      let r1R := compileTerm QCircuit.empty m env t₁
      let r3R := compileTerm r1R.circuit m env t₃
      let rLeR := addBvLeFlex r3R.circuit r1R.wires r3R.wires
        (fun j => Nat.lt_of_lt_of_le (r1R.lt j) (r1R.circuit.size_le_of_extends r3R.ext)) r3R.lt
      have e3R : r3R.circuit.Extends (compileLeCircuit m env t₁ t₃).1 :=
        r3R.circuit.extends_of_logicExtends rLeR.ext
      have e1R : r1R.circuit.Extends (compileLeCircuit m env t₁ t₃).1 :=
        r1R.circuit.extends_trans r3R.ext e3R
      let W1 := termWidth m t₁; let W2 := termWidth m t₂; let W3 := termWidth m t₃
      let N := Nat.max (Nat.max W1 W2) W3
      have hN1 : Nat.max W1 W2 ≤ N := Nat.le_max_left _ _
      have hN2 : Nat.max W2 W3 ≤ N := Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.le_max_right W1 W2) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
      have hN3 : Nat.max W1 W3 ≤ N := Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.le_max_left W1 W2) (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
      let u1A := circuitBitVec bA r1A.wires; let u2A := circuitBitVec bA r2A.wires
      let u2B := circuitBitVec bB r2B.wires; let u3B := circuitBitVec bB r3B.wires
      let u1R := circuitBitVec bR r1R.wires; let u3R := circuitBitVec bR r3R.wires
      let Γ1 := bvEqList u1A u1R ++ Γ'
      let Γ2 := bvEqList u2A u2B ++ Γ1
      let Γ3 := bvEqList u3B u3R ++ Γ2
      have sub1 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have sub2 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ (sub1 _ h)
      have sub3 : ∀ a ∈ Γ', a ∈ Γ3 := fun _ h => List.mem_append_right _ (sub2 _ h)
      let chA := leChain_compileLe m env t₁ t₂ N hN1 bA Γ3 (fun φ hφ => sub3 _ (hDefA φ hφ))
      let chB := (leChain_compileLe m env t₂ t₃ N hN2 bB Γ3 (fun φ hφ => sub3 _ (hDefB φ hφ))).transferBvEqL
        (bitVecAtom_circuitBitVec bB r2B.wires) (bitVecAtom_circuitBitVec bB r3B.wires)
        (bitVecAtom_circuitBitVec bA r2A.wires)
        (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      let chR := (leChain_compileLe m env t₁ t₃ N hN3 bR Γ3 (fun φ hφ => sub3 _ (hDefR φ hφ))).transferBvEq
        (bitVecAtom_circuitBitVec bR r1R.wires) (bitVecAtom_circuitBitVec bR r3R.wires)
        (bitVecAtom_circuitBitVec bA r1A.wires) (bitVecAtom_circuitBitVec bB r3B.wires)
        (fun k hk => List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (mem_accumList_of_lt _ hk))))
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      let dTr := g0StarB_leTrans (bitVecAtom_circuitBitVec bA r1A.wires)
        (bitVecAtom_circuitBitVec bA r2A.wires) (bitVecAtom_circuitBitVec bB r3B.wires)
        chA chB chR (Δ := chR.wire N :: Δ')
      have hTopA : chA.wire N = .fvar (bA + (compileLeCircuit m env t₁ t₂).2) :=
        leChain_compileLe_wire_top m env t₁ t₂ N hN1 bA Γ3 (fun φ hφ => sub3 _ (hDefA φ hφ))
      have hTopB : chB.wire N = .fvar (bB + (compileLeCircuit m env t₂ t₃).2) :=
        leChain_compileLe_wire_top m env t₂ t₃ N hN2 bB Γ3 (fun φ hφ => sub3 _ (hDefB φ hφ))
      have hTopR : chR.wire N = .fvar (bR + (compileLeCircuit m env t₁ t₃).2) :=
        leChain_compileLe_wire_top m env t₁ t₃ N hN3 bR Γ3 (fun φ hφ => sub3 _ (hDefR φ hφ))
      let dLeaf := ((g0StarB_mp_and_atoms (chA.wire N) (chB.wire N) (chR.wire N)
        (chA.wire_atom N (Nat.le_refl _)).1 (chA.wire_atom N (Nat.le_refl _)).2
        (chB.wire_atom N (Nat.le_refl _)).1 (chB.wire_atom N (Nat.le_refl _)).2
        (chR.wire_atom N (Nat.le_refl _)).1 (chR.wire_atom N (Nat.le_refl _)).2
        (by rw [hTopA]; exact sub3 _ hAIn) (by rw [hTopB]; exact sub3 _ hBIn) dTr).castHeadR
        hTopR).toZeroAdd.mono (Nat.add_le_add_left
          (polyCost_mono_consR _ _ Δ' (.fvar (bR + (compileLeCircuit m env t₁ t₃).2))) 0)
      let d3 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec bB r3B.wires)
        (bitVecAtom_circuitBitVec bR r3R.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₃ env hA M hM e3B e3R B
          (fun φ hφ => sub2 _ (hDefB φ hφ)) (fun φ hφ => sub2 _ (hDefR φ hφ)) dB) dLeaf
      let d2 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec bA r2A.wires)
        (bitVecAtom_circuitBitVec bB r2B.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM e2A e2B B
          (fun φ hφ => sub1 _ (hDefA φ hφ)) (fun φ hφ => sub1 _ (hDefB φ hφ)) dB) d3
      let d1 := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec bA r1A.wires)
        (bitVecAtom_circuitBitVec bR r1R.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM e1A e1R B hDefA hDefR dB)
        d2).ofZeroAdd.dropRPoly (Nat.le_refl 1)
      refine d1.mono (polyCost_mono ?_ Γ' Δ')
      have hW1 : W1 ≤ (termBitPoly t₁).eval M :=
        Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
      have hW2 : W2 ≤ (termBitPoly t₂).eval M :=
        Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM)
      have hW3 : W3 ≤ (termBitPoly t₃).eval M :=
        Nat.le_trans (termWidth_le_poly m t₃) ((termBitPoly t₃).eval_mono hM)
      let wSum := ((termBitPoly t₁).add (termBitPoly t₂)).add (termBitPoly t₃)
      let cSum := ((termCongrPoly t₁).add (termCongrPoly t₂)).add (termCongrPoly t₃)
      have hwA := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
      have hwB := PolyBound.le_eval_add ((termBitPoly t₁).add (termBitPoly t₂)) (termBitPoly t₃) M
      have hcA := PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₂) M
      have hcB := PolyBound.le_eval_add ((termCongrPoly t₁).add (termCongrPoly t₂)) (termCongrPoly t₃) M
      have ha1 := PolyBound.le_eval_add cSum ((PolyBound.const 90000).mul wSum) M
      have ha2 := PolyBound.le_eval_add (cSum.add ((PolyBound.const 90000).mul wSum))
        (PolyBound.const 150000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
      rw [PolyBound.eval_const] at ha2
      have hW1s : W1 ≤ wSum.eval M :=
        Nat.le_trans hW1
          (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hwA) (Nat.le_trans (Nat.le_add_right _ _) hwB))
      have hW2s : W2 ≤ wSum.eval M :=
        Nat.le_trans hW2
          (Nat.le_trans (Nat.le_trans (Nat.le_add_left _ _) hwA) (Nat.le_trans (Nat.le_add_right _ _) hwB))
      have hW3s : W3 ≤ wSum.eval M := Nat.le_trans hW3 (Nat.le_trans (Nat.le_add_left _ _) hwB)
      have hNW : N ≤ wSum.eval M := Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hW1s, hW2s⟩, hW3s⟩
      have hCsum : (termCongrPoly t₁).eval M + (termCongrPoly t₂).eval M + (termCongrPoly t₃).eval M ≤
          cSum.eval M := Nat.le_trans (Nat.add_le_add_right hcA _) hcB
      simp only [Nat.max_self]
      exact Nat.le_trans
        (buss_leTrans_arith ((termCongrPoly t₁).eval M) ((termCongrPoly t₂).eval M)
          ((termCongrPoly t₃).eval M) N W1 W2 W3 (wSum.eval M) hNW hW1s hW2s hW3s)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right hCsum _) ha1) _) ha2))

/-- Constructive `PolyBound` envelope for `BussBasicAx.leAntisym t₁ t₂`. -/
def bussLeAntisymBodyPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  let wSum := (termBitPoly t₁).add (termBitPoly t₂)
  let cSum := ((termCongrPoly t₁).add (termCongrPoly t₁)).add
    ((termCongrPoly t₂).add (termCongrPoly t₂))
  (cSum.add ((PolyBound.const 90000).mul wSum)).add (PolyBound.const 150000)

/-- `BussBasicAx.leAntisym`: `(t₁ ≤ t₂ ∧ t₂ ≤ t₁) → t₁ = t₂` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_leAntisym {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env (.impl (.conj (.le t₁ t₂) (.le t₂ t₁)) (.eq t₁ t₂)) :: Δ)
      (polyCost ((impConjLeWrapperPoly (proveEqPoly (bussLeAntisymBodyPoly t₁ t₂) t₁ t₂)
        t₁ t₂ t₂ t₁ t₁ t₂).eval M) Γ Δ) :=
  g1StarB_proveImpConjLeEqR env hA hM t₁ t₂ t₂ t₁ t₁ t₂ (bussLeAntisymBodyPoly t₁ t₂) Γ Δ
    (fun bA bB bR {Γ' Δ'} B' hAIn hBIn hDefA hDefB hDefR dCont => by
      let r1A := compileTerm QCircuit.empty m env t₁
      let r2A := compileTerm r1A.circuit m env t₂
      let rLeA := addBvLeFlex r2A.circuit r1A.wires r2A.wires
        (fun j => Nat.lt_of_lt_of_le (r1A.lt j) (r1A.circuit.size_le_of_extends r2A.ext)) r2A.lt
      have e2A : r2A.circuit.Extends (compileLeCircuit m env t₁ t₂).1 :=
        r2A.circuit.extends_of_logicExtends rLeA.ext
      have e1A : r1A.circuit.Extends (compileLeCircuit m env t₁ t₂).1 :=
        r1A.circuit.extends_trans r2A.ext e2A
      let r2B := compileTerm QCircuit.empty m env t₂
      let r1B := compileTerm r2B.circuit m env t₁
      let rLeB := addBvLeFlex r1B.circuit r2B.wires r1B.wires
        (fun j => Nat.lt_of_lt_of_le (r2B.lt j) (r2B.circuit.size_le_of_extends r1B.ext)) r1B.lt
      have e1B : r1B.circuit.Extends (compileLeCircuit m env t₂ t₁).1 :=
        r1B.circuit.extends_of_logicExtends rLeB.ext
      have e2B : r2B.circuit.Extends (compileLeCircuit m env t₂ t₁).1 :=
        r2B.circuit.extends_trans r1B.ext e1B
      let r1R := compileTerm QCircuit.empty m env t₁
      let r2R := compileTerm r1R.circuit m env t₂
      let rEqR := addBvEqFlex r2R.circuit r1R.wires r2R.wires
        (fun j => Nat.lt_of_lt_of_le (r1R.lt j) (r1R.circuit.size_le_of_extends r2R.ext)) r2R.lt
      have e2R : r2R.circuit.Extends (compileEqCircuit m env t₁ t₂).1 :=
        r2R.circuit.extends_of_logicExtends rEqR.ext
      have e1R : r1R.circuit.Extends (compileEqCircuit m env t₁ t₂).1 :=
        r1R.circuit.extends_trans r2R.ext e2R
      let W1 := termWidth m t₁; let W2 := termWidth m t₂; let N := Nat.max W1 W2
      have hN21 : Nat.max W2 W1 ≤ N := Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.le_max_left _ _⟩
      let u1A := circuitBitVec bA r1A.wires; let u2A := circuitBitVec bA r2A.wires
      let u2B := circuitBitVec bB r2B.wires; let u1B := circuitBitVec bB r1B.wires
      let u1R := circuitBitVec bR r1R.wires; let u2R := circuitBitVec bR r2R.wires
      let Γ1 := bvEqList u1R u1A ++ Γ'
      let Γ2 := bvEqList u2R u2A ++ Γ1
      let Γ3 := bvEqList u2R u2B ++ Γ2
      let Γ4 := bvEqList u1R u1B ++ Γ3
      have sub1 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have sub2 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ (sub1 _ h)
      have sub3 : ∀ a ∈ Γ', a ∈ Γ3 := fun _ h => List.mem_append_right _ (sub2 _ h)
      have sub4 : ∀ a ∈ Γ', a ∈ Γ4 := fun _ h => List.mem_append_right _ (sub3 _ h)
      let chUV := (leChain_compileLe m env t₁ t₂ N (Nat.le_refl N) bA Γ4
        (fun φ hφ => sub4 _ (hDefA φ hφ))).transferBvEq
        (bitVecAtom_circuitBitVec bA r1A.wires) (bitVecAtom_circuitBitVec bA r2A.wires)
        (bitVecAtom_circuitBitVec bR r1R.wires) (bitVecAtom_circuitBitVec bR r2R.wires)
        (fun k hk => List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))))
        (fun k hk => List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_left _ (mem_accumList_of_lt _ hk))))
      let chVU := (leChain_compileLe m env t₂ t₁ N hN21 bB Γ4
        (fun φ hφ => sub4 _ (hDefB φ hφ))).transferBvEq
        (bitVecAtom_circuitBitVec bB r2B.wires) (bitVecAtom_circuitBitVec bB r1B.wires)
        (bitVecAtom_circuitBitVec bR r2R.wires) (bitVecAtom_circuitBitVec bR r1R.wires)
        (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      have hTopA : chUV.wire N = .fvar (bA + (compileLeCircuit m env t₁ t₂).2) :=
        leChain_compileLe_wire_top m env t₁ t₂ N (Nat.le_refl N) bA Γ4 (fun φ hφ => sub4 _ (hDefA φ hφ))
      have hTopB : chVU.wire N = .fvar (bB + (compileLeCircuit m env t₂ t₁).2) :=
        leChain_compileLe_wire_top m env t₂ t₁ N hN21 bB Γ4 (fun φ hφ => sub4 _ (hDefB φ hφ))
      have hLen4 : Γ'.length ≤ Γ4.length := by simp only [Γ4, Γ3, Γ2, Γ1, List.length_append]; omega
      have hSz4 : qListSize Γ' ≤ qListSize Γ4 := by
        simp only [Γ4, Γ3, Γ2, Γ1, qListSize_append]; omega
      let dCont4 := dCont.weakenSubLPoly sub4 hLen4 hSz4
      let dAnti := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec bR r1R.wires)
        (bitVecAtom_circuitBitVec bR r2R.wires)
        (fun B dB => g0StarB_leAntisym (bitVecAtom_circuitBitVec bR r1R.wires)
          (bitVecAtom_circuitBitVec bR r2R.wires) B chUV chVU
          (by rw [hTopA]; exact sub4 _ hAIn) (by rw [hTopB]; exact sub4 _ hBIn) dB)
        dCont4
      let d4 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec bR r1R.wires)
        (bitVecAtom_circuitBitVec bB r1B.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM e1R e1B B
          (fun φ hφ => sub3 _ (hDefR φ hφ)) (fun φ hφ => sub3 _ (hDefB φ hφ)) dB) dAnti
      let d3 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec bR r2R.wires)
        (bitVecAtom_circuitBitVec bB r2B.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM e2R e2B B
          (fun φ hφ => sub2 _ (hDefR φ hφ)) (fun φ hφ => sub2 _ (hDefB φ hφ)) dB) d4
      let d2 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec bR r2R.wires)
        (bitVecAtom_circuitBitVec bA r2A.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM e2R e2A B
          (fun φ hφ => sub1 _ (hDefR φ hφ)) (fun φ hφ => sub1 _ (hDefA φ hφ)) dB) d3
      let d1 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec bR r1R.wires)
        (bitVecAtom_circuitBitVec bA r1A.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM e1R e1A B hDefR hDefA dB) d2
      refine d1.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ') B')
      have hW1 : W1 ≤ (termBitPoly t₁).eval M :=
        Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
      have hW2 : W2 ≤ (termBitPoly t₂).eval M :=
        Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM)
      let wSum := (termBitPoly t₁).add (termBitPoly t₂)
      let cSum := ((termCongrPoly t₁).add (termCongrPoly t₁)).add
        ((termCongrPoly t₂).add (termCongrPoly t₂))
      have hw := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
      have hc1 := PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₁) M
      have hc2 := PolyBound.le_eval_add (termCongrPoly t₂) (termCongrPoly t₂) M
      have hc3 := PolyBound.le_eval_add
        ((termCongrPoly t₁).add (termCongrPoly t₁))
        ((termCongrPoly t₂).add (termCongrPoly t₂)) M
      have ha1 := PolyBound.le_eval_add cSum ((PolyBound.const 90000).mul wSum) M
      have ha2 := PolyBound.le_eval_add (cSum.add ((PolyBound.const 90000).mul wSum))
        (PolyBound.const 150000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
      rw [PolyBound.eval_const] at ha2
      have hW1s : W1 ≤ wSum.eval M := Nat.le_trans hW1 (Nat.le_trans (Nat.le_add_right _ _) hw)
      have hW2s : W2 ≤ wSum.eval M := Nat.le_trans hW2 (Nat.le_trans (Nat.le_add_left _ _) hw)
      have hNW : N ≤ wSum.eval M := Nat.max_le.mpr ⟨hW1s, hW2s⟩
      have hCsum : ((termCongrPoly t₁).eval M + (termCongrPoly t₁).eval M) +
          ((termCongrPoly t₂).eval M + (termCongrPoly t₂).eval M) ≤ cSum.eval M :=
        Nat.le_trans (Nat.add_le_add hc1 hc2) hc3
      simp only [Nat.max_self]
      exact Nat.le_trans
        (buss_leAntisym_arith ((termCongrPoly t₁).eval M) ((termCongrPoly t₂).eval M) N W1 W2
          (wSum.eval M) hNW hW1s hW2s)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right hCsum _) ha1) _) ha2))

/-- Constructive `PolyBound` envelope for `BussBasicAx.leTotal t₁ t₂`. -/
def bussLeTotalBodyPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  let wSum := (termBitPoly t₁).add (termBitPoly t₂)
  let cSum := (termCongrPoly t₁).add (termCongrPoly t₂)
  (cSum.add ((PolyBound.const 40000).mul wSum)).add (PolyBound.const 60000)

/-- Full `PolyBound` envelope for `BussBasicAx.leTotal t₁ t₂`. -/
def bussLeTotalPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  (((bussLeTotalBodyPoly t₁ t₂).add ((PolyBound.const 40).mul (atomDualPoly t₁ t₂))).add
    ((PolyBound.const 40).mul (atomDualPoly t₂ t₁))).add (PolyBound.const 4000)

/-- `BussBasicAx.leTotal`: `t₁ ≤ t₂ ∨ t₂ ≤ t₁` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_leTotal {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.disj (.le t₁ t₂) (.le t₂ t₁)) :: Δ)
      (polyCost ((bussLeTotalPoly t₁ t₂).eval M) Γ Δ) := by
  let res1 := compileLeCircuit m env t₁ t₂
  let res2 := compileLeCircuit m env t₂ t₁
  have hS1 := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  have hS2 := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₂ t₁
  have hb1 := atomDualPoly_bounds res1.1.size res1.1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hS1.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hS1.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  have hb2 := atomDualPoly_bounds res2.1.size res2.1.maxLeafSize (atomCircuitPoly t₂ t₁) M
    (Nat.le_trans hS2.2.1 ((atomCircuitPoly t₂ t₁).eval_mono hM))
    (Nat.le_trans hS2.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  let D1 := (atomDualPoly t₁ t₂).eval M
  let D2 := (atomDualPoly t₂ t₁).eval M
  let dDisj := g1StarB_proveDisjSigmaR res1.1 res2.1 res1.2 res2.2 Γ Δ
    ((bussLeTotalBodyPoly t₁ t₂).eval M) D1 D2 hS1.1 hS1.2.2.1 hS2.1 hS2.2.2.1
    (Nat.le_trans hS1.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    (Nat.le_trans hS2.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    hb1.2.2.2 hb2.2.2.2 hb1.1 hb2.1
    (qSize_atomPol_le_dualPoly hA hM true t₁ t₂).2
    (qSize_atomPol_le_dualPoly hA hM true t₂ t₁).2
    (fun b1 b2 {Γ' Δ'} _ hDef1 hDef2 => by
      let r1A := compileTerm QCircuit.empty m env t₁
      let r2A := compileTerm r1A.circuit m env t₂
      let rLeA := addBvLeFlex r2A.circuit r1A.wires r2A.wires
        (fun j => Nat.lt_of_lt_of_le (r1A.lt j) (r1A.circuit.size_le_of_extends r2A.ext)) r2A.lt
      have e2A : r2A.circuit.Extends res1.1 := r2A.circuit.extends_of_logicExtends rLeA.ext
      have e1A : r1A.circuit.Extends res1.1 := r1A.circuit.extends_trans r2A.ext e2A
      let r2B := compileTerm QCircuit.empty m env t₂
      let r1B := compileTerm r2B.circuit m env t₁
      let rLeB := addBvLeFlex r1B.circuit r2B.wires r1B.wires
        (fun j => Nat.lt_of_lt_of_le (r2B.lt j) (r2B.circuit.size_le_of_extends r1B.ext)) r1B.lt
      have e1B : r1B.circuit.Extends res2.1 := r1B.circuit.extends_of_logicExtends rLeB.ext
      have e2B : r2B.circuit.Extends res2.1 := r2B.circuit.extends_trans r1B.ext e1B
      let W1 := termWidth m t₁; let W2 := termWidth m t₂; let N := Nat.max W1 W2
      have hN21 : Nat.max W2 W1 ≤ N := Nat.max_le.mpr ⟨Nat.le_max_right _ _, Nat.le_max_left _ _⟩
      let u1A := circuitBitVec b1 r1A.wires; let u2A := circuitBitVec b1 r2A.wires
      let u2B := circuitBitVec b2 r2B.wires; let u1B := circuitBitVec b2 r1B.wires
      let Γ1 := bvEqList u1A u1B ++ Γ'
      let Γ2 := bvEqList u2A u2B ++ Γ1
      have sub1 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have sub2 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ (sub1 _ h)
      let chUV := leChain_compileLe m env t₁ t₂ N (Nat.le_refl N) b1 Γ2 (fun φ hφ => sub2 _ (hDef1 φ hφ))
      let chVU := (leChain_compileLe m env t₂ t₁ N hN21 b2 Γ2
        (fun φ hφ => sub2 _ (hDef2 φ hφ))).transferBvEq
        (bitVecAtom_circuitBitVec b2 r2B.wires) (bitVecAtom_circuitBitVec b2 r1B.wires)
        (bitVecAtom_circuitBitVec b1 r2A.wires) (bitVecAtom_circuitBitVec b1 r1A.wires)
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
        (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
      have hTop1 : chUV.wire N = .fvar (b1 + res1.2) :=
        leChain_compileLe_wire_top m env t₁ t₂ N (Nat.le_refl N) b1 Γ2 (fun φ hφ => sub2 _ (hDef1 φ hφ))
      have hTop2 : chVU.wire N = .fvar (b2 + res2.2) :=
        leChain_compileLe_wire_top m env t₂ t₁ N hN21 b2 Γ2 (fun φ hφ => sub2 _ (hDef2 φ hφ))
      let dTot := ((g0StarB_leTotal (bitVecAtom_circuitBitVec b1 r1A.wires)
        (bitVecAtom_circuitBitVec b1 r2A.wires) chUV chVU (Δ := Δ')).castHeadR
        (congrArg₂ QForm.or hTop1 hTop2)).toZeroAdd.mono
        (Nat.add_le_add_left (polyCost_mono_consR _ _ Δ' (.or (.fvar (b1 + res1.2)) (.fvar (b2 + res2.2)))) 0)
      let d2 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b1 r2A.wires)
        (bitVecAtom_circuitBitVec b2 r2B.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₂ env hA M hM e2A e2B B
          (fun φ hφ => sub1 _ (hDef1 φ hφ)) (fun φ hφ => sub1 _ (hDef2 φ hφ)) dB) dTot
      let d1 := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b1 r1A.wires)
        (bitVecAtom_circuitBitVec b2 r1B.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t₁ env hA M hM e1A e1B B hDef1 hDef2 dB)
        d2).ofZeroAdd.dropRPoly (Rsz := 3) (by dsimp only [qSize]; decide)
      refine d1.mono (polyCost_mono ?_ Γ' Δ')
      have hW1 : W1 ≤ (termBitPoly t₁).eval M :=
        Nat.le_trans (termWidth_le_poly m t₁) ((termBitPoly t₁).eval_mono hM)
      have hW2 : W2 ≤ (termBitPoly t₂).eval M :=
        Nat.le_trans (termWidth_le_poly m t₂) ((termBitPoly t₂).eval_mono hM)
      let wSum := (termBitPoly t₁).add (termBitPoly t₂)
      let cSum := (termCongrPoly t₁).add (termCongrPoly t₂)
      have hw := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
      have hc := PolyBound.le_eval_add (termCongrPoly t₁) (termCongrPoly t₂) M
      have ha1 := PolyBound.le_eval_add cSum ((PolyBound.const 40000).mul wSum) M
      have ha2 := PolyBound.le_eval_add (cSum.add ((PolyBound.const 40000).mul wSum))
        (PolyBound.const 60000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
      rw [PolyBound.eval_const] at ha2
      have hW1s : W1 ≤ wSum.eval M := Nat.le_trans hW1 (Nat.le_trans (Nat.le_add_right _ _) hw)
      have hW2s : W2 ≤ wSum.eval M := Nat.le_trans hW2 (Nat.le_trans (Nat.le_add_left _ _) hw)
      have hNW : N ≤ wSum.eval M := Nat.max_le.mpr ⟨hW1s, hW2s⟩
      simp only [Nat.max_self]
      exact Nat.le_trans
        (buss_leTotal_arith ((termCongrPoly t₁).eval M) ((termCongrPoly t₂).eval M) N W1 W2
          (wSum.eval M) hNW hW1s hW2s)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right hc _) ha1) _) ha2))
  refine dDisj.mono (polyCost_mono ?_ Γ Δ)
  have h1 := PolyBound.le_eval_add (bussLeTotalBodyPoly t₁ t₂)
    ((PolyBound.const 40).mul (atomDualPoly t₁ t₂)) M
  have h2 := PolyBound.le_eval_add
    ((bussLeTotalBodyPoly t₁ t₂).add ((PolyBound.const 40).mul (atomDualPoly t₁ t₂)))
    ((PolyBound.const 40).mul (atomDualPoly t₂ t₁)) M
  have h3 := PolyBound.le_eval_add
    (((bussLeTotalBodyPoly t₁ t₂).add ((PolyBound.const 40).mul (atomDualPoly t₁ t₂))).add
      ((PolyBound.const 40).mul (atomDualPoly t₂ t₁))) (PolyBound.const 4000) M
  rw [PolyBound.eval_mul, PolyBound.eval_const] at h1 h2
  rw [PolyBound.eval_const] at h3
  have hL : (bussLeTotalBodyPoly t₁ t₂).eval M + 40 * D1 + 40 * D2 + 4000 ≤
      ((bussLeTotalBodyPoly t₁ t₂).eval M + (40 + 1) * D1) + (40 + 1) * D2 + (4000 + 1) := by
    have hD1 : 40 * D1 ≤ (40 + 1) * D1 := Nat.mul_le_mul_right D1 (by decide)
    have hD2 : 40 * D2 ≤ (40 + 1) * D2 := Nat.mul_le_mul_right D2 (by decide)
    omega
  exact Nat.le_trans hL
    (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right h1 _) h2) _) h3)

/-- Constructive `PolyBound` envelope for `BussBasicAx.eqDec` and `BussBasicAx.leDec`. -/
def bussAtomDecPoly {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : PolyBound :=
  ((PolyBound.const 3000).mul (atomDualPoly t₁ t₂)).add (PolyBound.const 5000)

/-- `BussBasicAx.eqDec`: `(t₁ = t₂) ∨ ¬(t₁ = t₂)` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_eqDec {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.disj (.eq t₁ t₂) (.neg (.eq t₁ t₂))) :: Δ)
      (polyCost ((bussAtomDecPoly t₁ t₂).eval M) Γ Δ) := by
  let res := compileEqCircuit m env t₁ t₂
  have hS := compileEqCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  have hb := atomDualPoly_bounds res.1.size res.1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hS.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hS.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  refine (g1StarB_circuit_lem res.1 res.2 Γ Δ hS.1 hS.2.2.1 ((atomDualPoly t₁ t₂).eval M)
    (qSize_atomPol_le_dualPoly hA hM true t₁ t₂).1
    (qSize_atomPol_le_dualPoly hA hM false t₁ t₂).1
    (Nat.le_trans hS.2.2.2.2.1 (envMaxQSize_of_atom m env hA)) hb.2.2.2).mono (polyCost_mono ?_ Γ Δ)
  have h1 := PolyBound.le_eval_add ((PolyBound.const 3000).mul (atomDualPoly t₁ t₂))
    (PolyBound.const 5000) M
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
  exact Nat.le_trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 3000 ≤ 3000 + 1)) (Nat.le_succ 5000)) h1

/-- `BussBasicAx.leDec`: `(t₁ ≤ t₂) ∨ ¬(t₁ ≤ t₂)` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_leDec {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t₁ t₂ : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.disj (.le t₁ t₂) (.neg (.le t₁ t₂))) :: Δ)
      (polyCost ((bussAtomDecPoly t₁ t₂).eval M) Γ Δ) := by
  let res := compileLeCircuit m env t₁ t₂
  have hS := compileLeCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t₁ t₂
  have hb := atomDualPoly_bounds res.1.size res.1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hS.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM))
    (Nat.le_trans hS.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  refine (g1StarB_circuit_lem res.1 res.2 Γ Δ hS.1 hS.2.2.1 ((atomDualPoly t₁ t₂).eval M)
    (qSize_atomPol_le_dualPoly hA hM true t₁ t₂).2
    (qSize_atomPol_le_dualPoly hA hM false t₁ t₂).2
    (Nat.le_trans hS.2.2.2.2.1 (envMaxQSize_of_atom m env hA)) hb.2.2.2).mono (polyCost_mono ?_ Γ Δ)
  have h1 := PolyBound.le_eval_add ((PolyBound.const 3000).mul (atomDualPoly t₁ t₂))
    (PolyBound.const 5000) M
  rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
  exact Nat.le_trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ (by decide : 3000 ≤ 3000 + 1)) (Nat.le_succ 5000)) h1

/-- Constructive `PolyBound` envelope for `halfLe`, `leS0`, and `s0LeS1`. -/
def bussUnaryOrderBodyPoly {ctx : Nat} (t : PV1Term false ctx) : PolyBound :=
  ((termCongrPoly t).add ((PolyBound.const 25000).mul (termBitPoly t))).add (PolyBound.const 55000)

/-- `BussBasicAx.halfLe`: `⌊t/2⌋ ≤ t` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_halfLe {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.le (halfTerm t) t) :: Δ)
      (polyCost ((proveLePoly (bussUnaryOrderBodyPoly t) (halfTerm t) t).eval M) Γ Δ) :=
  g1StarB_proveLeR env hA hM (halfTerm t) t (bussUnaryOrderBodyPoly t) Γ Δ (fun b {Γ' Δ'} _ hDef => by
    let rH := compileTerm QCircuit.empty m env (halfTerm t)
    let rT1 := compileTerm QCircuit.empty m env t
    let rZ := addConstFalse rT1.circuit
    let rT2 := compileTerm rH.circuit m env t
    let rLe := addBvLeFlex rT2.circuit rH.wires rT2.wires
      (fun j => Nat.lt_of_lt_of_le (rH.lt j) (rH.circuit.size_le_of_extends rT2.ext)) rT2.lt
    have eT2 : rT2.circuit.Extends (compileLeCircuit m env (halfTerm t) t).1 :=
      rT2.circuit.extends_of_logicExtends rLe.ext
    have eH : rH.circuit.Extends (compileLeCircuit m env (halfTerm t) t).1 :=
      rH.circuit.extends_trans rT2.ext eT2
    have eZ : rZ.circuit.Extends (compileLeCircuit m env (halfTerm t) t).1 := eH
    have eT1 : rT1.circuit.Extends (compileLeCircuit m env (halfTerm t) t).1 :=
      rT1.circuit.extends_trans (rT1.circuit.extends_of_logicExtends rZ.ext) eZ
    have mZ : qIff (.fvar (b + rZ.wire)) .bot ∈ Γ' := mem_addConstFalse eZ hDef
    let W := termWidth m t
    have hWH : termWidth m (halfTerm t) = W := rfl
    have hWLe : W ≤ (termBitPoly t).eval M :=
      Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
    let uH := circuitBitVec b rH.wires
    let uT1 := circuitBitVec b rT1.wires
    let uT2 := circuitBitVec b rT2.wires
    let Γ1 := bvEqList uT1 uT2 ++ Γ'
    let halfPred : Nat → QForm := fun k => qIff (bitAt uH k) (bitAt uT1 (k + 1))
    let Γ2 := accumList halfPred W ++ Γ1
    have sub1 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
    have sub2 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ (sub1 _ h)
    have hNLe : Nat.max (termWidth m (halfTerm t)) (termWidth m t) ≤ W :=
      Nat.max_le.mpr ⟨by rw [hWH], Nat.le_refl W⟩
    have hDef2 : ∀ φ ∈ circuitDefList (compileLeCircuit m env (halfTerm t) t).1 b, φ ∈ Γ2 :=
      fun φ hφ => sub2 _ (hDef φ hφ)
    let chRaw := leChain_compileLe m env (halfTerm t) t W hNLe b Γ2 hDef2
    let ch := chRaw.transferBvEqR (bitVecAtom_circuitBitVec b rH.wires)
      (bitVecAtom_circuitBitVec b rT2.wires) (bitVecAtom_circuitBitVec b rT1.wires)
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    have hTop : ch.wire W = .fvar (b + (compileLeCircuit m env (halfTerm t) t).2) :=
      leChain_compileLe_wire_top m env (halfTerm t) t W hNLe b Γ2 hDef2
    let dLeaf := ((g0StarB_halfLe (bitVecAtom_circuitBitVec b rH.wires)
      (bitVecAtom_circuitBitVec b rT1.wires) ch (Nat.le_refl W)
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) (Δ := Δ')).castHeadR
      hTop).toZeroAdd.mono (Nat.add_le_add_left
        (polyCost_mono_consR _ _ Δ' (.fvar (b + (compileLeCircuit m env (halfTerm t) t).2))) 0)
    have hHalfQF : ∀ k, IsQFree (halfPred k) = true := fun k =>
      isQFree_qIff (isQFree_bitAt (bitVecAtom_circuitBitVec b rH.wires) k)
        (isQFree_bitAt (bitVecAtom_circuitBitVec b rT1.wires) (k + 1))
    have hHalfSz : ∀ k < W, qSize (halfPred k) ≤ 7 := fun k _ => by
      dsimp only [halfPred, qIff, uH, uT1]
      simp only [qSize, qSize_bitAt (bitVecAtom_circuitBitVec b rH.wires) k,
        qSize_bitAt (bitVecAtom_circuitBitVec b rT1.wires) (k + 1)]; decide
    let dHalf := g0StarB_seq_ctx (K₁ := W) (Q₁ := 7 * W)
      (by rw [accumList_length])
      (by
        have hq := qListSize_accumList_le halfPred 7 W hHalfSz
        rw [Nat.mul_comm]; exact hq)
      (fun B dB => g0StarBAccumCuts halfPred hHalfQF 1400 7 B W hHalfSz
        (fun k hk => by
          by_cases hk1 : k + 1 < termWidth m t
          · have hEq : bitAt uH k = bitAt uT1 (k + 1) := by
              have hHk : k < termWidth m (halfTerm t) := hk
              simp only [bitAt, hHk, hk1, ↓reduceDIte, uH, uT1, circuitBitVec]
              change QForm.fvar (b + shiftRightWires 1 rT1.wires rZ.wire ⟨k, hk⟩) = _
              simp only [shiftRightWires, hk1, ↓reduceDIte]
            dsimp only [halfPred]; rw [hEq]
            exact g0StarB_atom_iff_refl1400 (bitAt uT1 (k + 1))
              (isQFree_bitAt (bitVecAtom_circuitBitVec b rT1.wires) (k + 1))
              (qSize_bitAt (bitVecAtom_circuitBitVec b rT1.wires) (k + 1))
          · have hHk : k < termWidth m (halfTerm t) := hk
            have hEqL : bitAt uH k = .fvar (b + rZ.wire) := by
              simp only [bitAt, hHk, ↓reduceDIte, uH, circuitBitVec]
              change QForm.fvar (b + shiftRightWires 1 rT1.wires rZ.wire ⟨k, hk⟩) = _
              simp only [shiftRightWires, hk1, ↓reduceDIte]
            have hEqR : bitAt uT1 (k + 1) = .bot := by
              simp only [bitAt, hk1, ↓reduceDIte]
            dsimp only [halfPred]; rw [hEqL, hEqR]
            exact g0StarB_mem_poly1400 (qIff (.fvar (b + rZ.wire)) .bot)
              (List.mem_append_right _ (sub1 _ mZ))
              (by dsimp only [qIff]; simp only [qSize]; decide))
        dB)
      dLeaf
    let dAll := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b rT1.wires)
      (bitVecAtom_circuitBitVec b rT2.wires)
      (fun B dB => g0StarB_compileTerm_sameEnv_congr t env hA M hM eT1 eT2 B hDef hDef dB)
      dHalf).ofZeroAdd.dropRPoly (Nat.le_refl 1)
    refine dAll.mono (polyCost_mono ?_ Γ' Δ')
    have h1 := PolyBound.le_eval_add (termCongrPoly t) ((PolyBound.const 25000).mul (termBitPoly t)) M
    have h2 := PolyBound.le_eval_add
      ((termCongrPoly t).add ((PolyBound.const 25000).mul (termBitPoly t)))
      (PolyBound.const 55000) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h1
    rw [PolyBound.eval_const] at h2
    simp only [Nat.max_self]
    exact Nat.le_trans
      (buss_halfLe_arith ((termCongrPoly t).eval M) W ((termBitPoly t).eval M) hWLe)
      (Nat.le_trans (Nat.add_le_add_right h1 _) h2))

/-- `BussBasicAx.leS0`: `t ≤ 2 * t` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_leS0 {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.le t (s0Term t)) :: Δ)
      (polyCost ((proveLePoly (bussUnaryOrderBodyPoly t) t (s0Term t)).eval M) Γ Δ) :=
  g1StarB_proveLeR env hA hM t (s0Term t) (bussUnaryOrderBodyPoly t) Γ Δ (fun b {Γ' Δ'} _ hDef => by
    let rT1 := compileTerm QCircuit.empty m env t
    let rS0 := compileTerm rT1.circuit m env (s0Term t)
    let rT2 := compileTerm rT1.circuit m env t
    let rZ := addConstFalse rT2.circuit
    let rLe := addBvLeFlex rS0.circuit rT1.wires rS0.wires
      (fun j => Nat.lt_of_lt_of_le (rT1.lt j) (rT1.circuit.size_le_of_extends rS0.ext)) rS0.lt
    have eS0 : rS0.circuit.Extends (compileLeCircuit m env t (s0Term t)).1 :=
      rS0.circuit.extends_of_logicExtends rLe.ext
    have eT1 : rT1.circuit.Extends (compileLeCircuit m env t (s0Term t)).1 :=
      rT1.circuit.extends_trans rS0.ext eS0
    have eZ : rZ.circuit.Extends (compileLeCircuit m env t (s0Term t)).1 := eS0
    have eT2 : rT2.circuit.Extends (compileLeCircuit m env t (s0Term t)).1 :=
      rT2.circuit.extends_trans (rT2.circuit.extends_of_logicExtends rZ.ext) eZ
    have mZ : qIff (.fvar (b + rZ.wire)) .bot ∈ Γ' := mem_addConstFalse eZ hDef
    let W := termWidth m t
    have hWS0 : termWidth m (s0Term t) = W + 1 := rfl
    have hWLe : W ≤ (termBitPoly t).eval M :=
      Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
    let N := W + 1
    let uT1 := circuitBitVec b rT1.wires
    let uT2 := circuitBitVec b rT2.wires
    let uS0 := circuitBitVec b rS0.wires
    let Γ1 := bvEqList uT2 uT1 ++ Γ'
    let s0Pred : Nat → QForm := fun k => qIff (bitAt uS0 k) (bitPrev uT2 k)
    let Γ2 := accumList s0Pred N ++ Γ1
    have sub1 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
    have sub2 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ (sub1 _ h)
    have hNLe : Nat.max (termWidth m t) (termWidth m (s0Term t)) ≤ N :=
      Nat.max_le.mpr ⟨Nat.le_succ W, by rw [hWS0]⟩
    have hDef2 : ∀ φ ∈ circuitDefList (compileLeCircuit m env t (s0Term t)).1 b, φ ∈ Γ2 :=
      fun φ hφ => sub2 _ (hDef φ hφ)
    let chRaw := leChain_compileLe m env t (s0Term t) N hNLe b Γ2 hDef2
    let ch := chRaw.transferBvEqL (bitVecAtom_circuitBitVec b rT1.wires)
      (bitVecAtom_circuitBitVec b rS0.wires) (bitVecAtom_circuitBitVec b rT2.wires)
      (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    have hTop : ch.wire N = .fvar (b + (compileLeCircuit m env t (s0Term t)).2) :=
      leChain_compileLe_wire_top m env t (s0Term t) N hNLe b Γ2 hDef2
    let dLeaf := ((g0StarB_leS0 (bitVecAtom_circuitBitVec b rT2.wires)
      (bitVecAtom_circuitBitVec b rS0.wires) ch (Nat.lt_succ_self W)
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) (Δ := Δ')).castHeadR
      hTop).toZeroAdd.mono (Nat.add_le_add_left
        (polyCost_mono_consR _ _ Δ' (.fvar (b + (compileLeCircuit m env t (s0Term t)).2))) 0)
    have hS0QF : ∀ k, IsQFree (s0Pred k) = true := fun k =>
      isQFree_qIff (isQFree_bitAt (bitVecAtom_circuitBitVec b rS0.wires) k)
        (isQFree_bitPrev (bitVecAtom_circuitBitVec b rT2.wires) k)
    have hS0Sz : ∀ k < N, qSize (s0Pred k) ≤ 7 := fun k _ => by
      dsimp only [s0Pred, qIff, uS0, uT2]
      simp only [qSize, qSize_bitAt (bitVecAtom_circuitBitVec b rS0.wires) k,
        qSize_bitPrev (bitVecAtom_circuitBitVec b rT2.wires) k]; decide
    let dS0 := g0StarB_seq_ctx (K₁ := N) (Q₁ := 7 * N)
      (by rw [accumList_length])
      (by
        have hq := qListSize_accumList_le s0Pred 7 N hS0Sz
        rw [Nat.mul_comm]; exact hq)
      (fun B dB => g0StarBAccumCuts s0Pred hS0QF 1400 7 B N hS0Sz
        (fun k hk => by
          cases k with
          | zero =>
              have hEqL : bitAt uS0 0 = .fvar (b + rZ.wire) := by
                have h0 : 0 < termWidth m (s0Term t) := Nat.succ_pos W
                simp only [bitAt, h0, ↓reduceDIte, uS0, circuitBitVec]
                rfl
              dsimp only [s0Pred, bitPrev]; rw [hEqL]
              exact g0StarB_mem_poly1400 (qIff (.fvar (b + rZ.wire)) .bot)
                (List.mem_append_right _ (sub1 _ mZ))
                (by dsimp only [qIff]; simp only [qSize]; decide)
          | succ j =>
              have hj : j < termWidth m t := Nat.lt_of_succ_lt_succ hk
              have hEq : bitAt uS0 (j + 1) = bitAt uT2 j := by
                have hj1 : j + 1 < termWidth m (s0Term t) := hk
                simp only [bitAt, hj1, hj, ↓reduceDIte, uS0, uT2, circuitBitVec]
                rfl
              dsimp only [s0Pred, bitPrev]; rw [hEq]
              exact g0StarB_atom_iff_refl1400 (bitAt uT2 j)
                (isQFree_bitAt (bitVecAtom_circuitBitVec b rT2.wires) j)
                (qSize_bitAt (bitVecAtom_circuitBitVec b rT2.wires) j))
        dB)
      dLeaf
    let dAll := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b rT2.wires)
      (bitVecAtom_circuitBitVec b rT1.wires)
      (fun B dB => g0StarB_compileTerm_sameEnv_congr t env hA M hM eT2 eT1 B hDef hDef dB)
      dS0).ofZeroAdd.dropRPoly (Nat.le_refl 1)
    refine dAll.mono (polyCost_mono ?_ Γ' Δ')
    have h1 := PolyBound.le_eval_add (termCongrPoly t) ((PolyBound.const 25000).mul (termBitPoly t)) M
    have h2 := PolyBound.le_eval_add
      ((termCongrPoly t).add ((PolyBound.const 25000).mul (termBitPoly t)))
      (PolyBound.const 55000) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h1
    rw [PolyBound.eval_const] at h2
    simp only [Nat.max_self]
    exact Nat.le_trans
      (buss_leS0_arith ((termCongrPoly t).eval M) W ((termBitPoly t).eval M) hWLe)
      (Nat.le_trans (Nat.add_le_add_right h1 _) h2))

/-- `BussBasicAx.s0LeS1`: `2 * t ≤ 2 * t + 1` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_s0LeS1 {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.le (s0Term t) (s1Term t)) :: Δ)
      (polyCost ((proveLePoly (bussUnaryOrderBodyPoly t) (s0Term t) (s1Term t)).eval M) Γ Δ) :=
  g1StarB_proveLeR env hA hM (s0Term t) (s1Term t) (bussUnaryOrderBodyPoly t) Γ Δ (fun b {Γ' Δ'} _ hDef => by
    let rS0 := compileTerm QCircuit.empty m env (s0Term t)
    let rT1 := compileTerm QCircuit.empty m env t
    let rZ := addConstFalse rT1.circuit
    let rS1 := compileTerm rS0.circuit m env (s1Term t)
    let rT2 := compileTerm rS0.circuit m env t
    let r1 := addConstTrue rT2.circuit
    let rLe := addBvLeFlex rS1.circuit rS0.wires rS1.wires
      (fun j => Nat.lt_of_lt_of_le (rS0.lt j) (rS0.circuit.size_le_of_extends rS1.ext)) rS1.lt
    have eS1 : rS1.circuit.Extends (compileLeCircuit m env (s0Term t) (s1Term t)).1 :=
      rS1.circuit.extends_of_logicExtends rLe.ext
    have eS0 : rS0.circuit.Extends (compileLeCircuit m env (s0Term t) (s1Term t)).1 :=
      rS0.circuit.extends_trans rS1.ext eS1
    have eZ : rZ.circuit.Extends (compileLeCircuit m env (s0Term t) (s1Term t)).1 := eS0
    have eT1 : rT1.circuit.Extends (compileLeCircuit m env (s0Term t) (s1Term t)).1 :=
      rT1.circuit.extends_trans (rT1.circuit.extends_of_logicExtends rZ.ext) eZ
    have e1 : r1.circuit.Extends (compileLeCircuit m env (s0Term t) (s1Term t)).1 := eS1
    have eT2 : rT2.circuit.Extends (compileLeCircuit m env (s0Term t) (s1Term t)).1 :=
      rT2.circuit.extends_trans (rT2.circuit.extends_of_logicExtends r1.ext) e1
    have mZ : qIff (.fvar (b + rZ.wire)) .bot ∈ Γ' := mem_addConstFalse eZ hDef
    have m1 : qIff (.fvar (b + r1.wire)) .top ∈ Γ' := mem_addConstTrue e1 hDef
    let W := termWidth m t
    have hWS0 : termWidth m (s0Term t) = W + 1 := rfl
    have hWS1 : termWidth m (s1Term t) = W + 1 := rfl
    have hWLe : W ≤ (termBitPoly t).eval M :=
      Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
    let N := W + 1
    let uT1 := circuitBitVec b rT1.wires
    let uT2 := circuitBitVec b rT2.wires
    let uS0 := circuitBitVec b rS0.wires
    let uS1 := circuitBitVec b rS1.wires
    let Γ1 := bvEqList uT1 uT2 ++ Γ'
    have sub1 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
    let ch := leChain_compileLe m env (s0Term t) (s1Term t) N
      (Nat.max_le.mpr ⟨by rw [hWS0], by rw [hWS1]⟩)
      b Γ1 (fun φ hφ => sub1 _ (hDef φ hφ))
    have h0U : qIff (bitAt uS0 0) .bot ∈ Γ1 := by
      have h0 : 0 < termWidth m (s0Term t) := Nat.succ_pos W
      have hEq : bitAt uS0 0 = .fvar (b + rZ.wire) := by
        simp only [bitAt, h0, ↓reduceDIte, uS0, circuitBitVec]; rfl
      rw [hEq]; exact sub1 _ mZ
    have h0V : qIff (bitAt uS1 0) .top ∈ Γ1 := by
      have h0 : 0 < termWidth m (s1Term t) := Nat.succ_pos W
      have hEq : bitAt uS1 0 = .fvar (b + r1.wire) := by
        simp only [bitAt, h0, ↓reduceDIte, uS1, circuitBitVec]; rfl
      rw [hEq]; exact sub1 _ m1
    have hHi : ∀ k, 0 < k → k < N → bvBitEq uS0 uS1 k ∈ Γ1 := by
      intro k hkPos hkLt
      cases k with
      | zero => omega
      | succ j =>
          have hj : j < termWidth m t := Nat.lt_of_succ_lt_succ hkLt
          have hEq1 : bitAt uS0 (j + 1) = bitAt uT1 j := by
            have hj1 : j + 1 < termWidth m (s0Term t) := hkLt
            simp only [bitAt, hj1, hj, ↓reduceDIte, uS0, uT1, circuitBitVec]; rfl
          have hEq2 : bitAt uS1 (j + 1) = bitAt uT2 j := by
            have hj1 : j + 1 < termWidth m (s1Term t) := hkLt
            simp only [bitAt, hj1, hj, ↓reduceDIte, uS1, uT2, circuitBitVec]; rfl
          have hEq : bvBitEq uS0 uS1 (j + 1) = bvBitEq uT1 uT2 j := by
            dsimp only [bvBitEq]; rw [hEq1, hEq2]
          rw [hEq]
          exact List.mem_append_left _ (mem_accumList_of_lt _ (by simp only [Nat.max_self]; exact hj))
    let dLeaf := ((g0StarB_s0LeS1 (bitVecAtom_circuitBitVec b rS0.wires)
      (bitVecAtom_circuitBitVec b rS1.wires) ch h0U h0V hHi (Δ := Δ')).castHeadR
      (leChain_compileLe_wire_top m env (s0Term t) (s1Term t) N
        (Nat.max_le.mpr ⟨by rw [hWS0], by rw [hWS1]⟩)
        b Γ1 (fun φ hφ => sub1 _ (hDef φ hφ)))).toZeroAdd
    let dAll := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b rT1.wires)
      (bitVecAtom_circuitBitVec b rT2.wires)
      (fun B dB => g0StarB_compileTerm_sameEnv_congr t env hA M hM eT1 eT2 B hDef hDef dB)
      (dLeaf.mono (Nat.add_le_add_left
        (polyCost_mono_consR _ _ Δ'
          (.fvar (b + (compileLeCircuit m env (s0Term t) (s1Term t)).2))) 0))).ofZeroAdd.dropRPoly
      (Nat.le_refl 1)
    refine dAll.mono (polyCost_mono ?_ Γ' Δ')
    have h1 := PolyBound.le_eval_add (termCongrPoly t) ((PolyBound.const 25000).mul (termBitPoly t)) M
    have h2 := PolyBound.le_eval_add
      ((termCongrPoly t).add ((PolyBound.const 25000).mul (termBitPoly t)))
      (PolyBound.const 55000) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h1
    rw [PolyBound.eval_const] at h2
    simp only [Nat.max_self]
    exact Nat.le_trans
      (buss_s0LeS1_arith ((termCongrPoly t).eval M) W ((termBitPoly t).eval M) hWLe)
      (Nat.le_trans (Nat.add_le_add_right h1 _) h2))

/-- `BussBasicAx.bitLenZero`: `|0| = 0` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_bitLenZero {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.eq (bitLenTerm (zeroTerm (ctx := ctx))) (zeroTerm (ctx := ctx))) :: Δ)
      (polyCost ((proveEqPoly (PolyBound.const 10) (bitLenTerm (zeroTerm (ctx := ctx)))
        (zeroTerm (ctx := ctx))).eval M) Γ Δ) :=
  g1StarB_proveEqR env hA hM (bitLenTerm (zeroTerm (ctx := ctx))) (zeroTerm (ctx := ctx))
    (PolyBound.const 10) Γ Δ
    (fun b {_ _} B' _ _ dCont => by
      have hNil : bvEqList
          (circuitBitVec b (compileTerm QCircuit.empty m env (bitLenTerm (zeroTerm (ctx := ctx)))).wires)
          (circuitBitVec b (compileTerm
            (compileTerm QCircuit.empty m env (bitLenTerm (zeroTerm (ctx := ctx)))).circuit
            m env (zeroTerm (ctx := ctx))).wires) = [] := rfl
      rw [hNil, List.nil_append] at dCont
      exact dCont.mono (Nat.le_add_right B' _))

/-- Left disjunction introduction `Γ ⊢ A :: Δ ⇝ Γ ⊢ (A ∨ B) :: Δ` with `polyCost` accounting. -/
private def gStarB_orR1 {r : Nat} {Γ Δ : List QForm} (A B : QForm) {P : Nat} (ASz BSz : Nat)
    (hASz : qSize A ≤ ASz) (hBSz : qSize B ≤ BSz)
    (d : GStarBounded r Γ (A :: Δ) (polyCost P Γ Δ)) :
    GStarBounded r Γ (.or A B :: Δ) (polyCost (P + 2 * ASz + 2 * BSz + 50) Γ Δ) :=
  let dSub := (d.subsetPoly (K := 0) (Q := 0) (fun _ h => h)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
    (by simp only [List.length_cons]; omega)
    (by simp only [seqSize, qListSize]; omega)).mono (by
      have h1 : polyCost P Γ Δ ≤ polyCost P Γ (A :: B :: Δ) :=
        Nat.le_trans (polyCost_mono_consR P Γ Δ B) (polyCost_mono_consR P Γ (B :: Δ) A)
      exact Nat.le_trans (Nat.add_le_add_right h1 _)
        (polyCost_add Γ (A :: B :: Δ) (P₁ := P) (P₂ := 32 + 0 + 0) (P := P + 32) (by omega)))
  (gStarB_orR_poly A B ASz BSz hASz hBSz dSub).mono (polyCost_mono (by omega) Γ Δ)

/-- Right disjunction introduction `Γ ⊢ B :: Δ ⇝ Γ ⊢ (A ∨ B) :: Δ` with `polyCost` accounting. -/
private def gStarB_orR2 {r : Nat} {Γ Δ : List QForm} (A B : QForm) {P : Nat} (ASz BSz : Nat)
    (hASz : qSize A ≤ ASz) (hBSz : qSize B ≤ BSz)
    (d : GStarBounded r Γ (B :: Δ) (polyCost P Γ Δ)) :
    GStarBounded r Γ (.or A B :: Δ) (polyCost (P + 2 * ASz + 2 * BSz + 50) Γ Δ) :=
  let dSub := (d.subsetPoly (K := 0) (Q := 0) (fun _ h => h)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx'))
    (by simp only [List.length_cons]; omega)
    (by simp only [seqSize, qListSize]; omega)).mono (by
      have h1 : polyCost P Γ Δ ≤ polyCost P Γ (A :: B :: Δ) :=
        Nat.le_trans (polyCost_mono_consR P Γ Δ B) (polyCost_mono_consR P Γ (B :: Δ) A)
      exact Nat.le_trans (Nat.add_le_add_right h1 _)
        (polyCost_add Γ (A :: B :: Δ) (P₁ := P) (P₂ := 32 + 0 + 0) (P := P + 32) (by omega)))
  (gStarB_orR_poly A B ASz BSz hASz hBSz dSub).mono (polyCost_mono (by omega) Γ Δ)

/-- Propositional symmetry of a `qIff X .bot` hypothesis into `qIff .bot X`. -/
private def g0StarB_iff_bot_symm {Γ Δ : List QForm} (X : QForm)
    (hXQF : IsQFree X = true) (hXSz : qSize X = 1) (hMem : qIff X .bot ∈ Γ) :
    GStarBounded 0 Γ (qIff .bot X :: Δ) (polyCost 1400 Γ Δ) :=
  (g0StarBRule (k := 1) ![X] (fun r => by fin_cases r; exact hXQF)
    [BoolForm.iff (.var 0) .bot] (BoolForm.iff .bot (.var 0)) Γ Δ (by decide)
    (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact hMem)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq hXSz)
    (by decide) (by decide) ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR rfl

/-- When `.neg (.fvar (b + cond)) ∈ Γ` and `W₂ ≤ W`, introduce
`bvEqList (circuitBitVec b e) (circuitBitVec b (addBvIte c W cond t e ...).wires)` into `Γ`. -/
def g0StarB_addBvIte_false_bvEq {W W₁ W₂ : Nat} {c cTot : QCircuit}
    {cond : Nat} {t : Fin W₁ → Nat} {e : Fin W₂ → Nat}
    {hc : cond < c.size} {ht : ∀ j, t j < c.size} {he : ∀ j, e j < c.size}
    (hW₂ : W₂ ≤ W)
    (hExt : (addBvIte c W cond t e hc ht he).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hNeg : .neg (.fvar (b + cond)) ∈ Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b e) (circuitBitVec b (addBvIte c W cond t e hc ht he).wires) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((W + 1) * 10500 + 10500) Γ Δ) := by
  let uIte := circuitBitVec b (addBvIte c W cond t e hc ht he).wires
  let uE := circuitBitVec b e
  have hMax : Nat.max W₂ W = W := Nat.max_eq_right hW₂
  have huI := bitVecAtom_circuitBitVec b (addBvIte c W cond t e hc ht he).wires
  have huE := bitVecAtom_circuitBitVec b e
  have hQF : ∀ k, IsQFree (bvBitEq uE uIte k) = true := fun k => isQFree_bvBitEq huE huI k
  have hSz : ∀ k < Nat.max W₂ W, qSize (bvBitEq uE uIte k) ≤ 7 := fun k _ =>
    Nat.le_of_eq (qSize_bvBitEq huE huI k)
  refine (g0StarBAccumCuts (bvBitEq uE uIte) hQF 10200 7 BCont (Nat.max W₂ W) hSz
    (fun k hk => by
      have hkW : k < W := by rw [hMax] at hk; exact hk
      let j : Fin W := ⟨k, hkW⟩
      let Γk := accumList (bvBitEq uE uIte) k ++ Γ
      have hSub : ∀ a ∈ Γ, a ∈ Γk := fun _ h => List.mem_append_right _ h
      let condF := QForm.fvar (b + cond)
      let yF := QForm.fvar (b + (addBvIte c W cond t e hc ht he).wires j)
      let tF := bitAt (circuitBitVec b t) k
      let eF := bitAt uE k
      let qI := qIff yF (qIte condF tF eF)
      let dW := g0StarB_addBvIte_wire hExt (Γ := Γk) (Δ := bvBitEq uE uIte k :: Δ)
        (fun φ hφ => hSub _ (hDef φ hφ)) j
      have hIteQF : IsQFree qI = true := by
        have htQ := isQFree_bitAt (bitVecAtom_circuitBitVec b t) k
        have heQ := isQFree_bitAt huE k
        have hIteQ : IsQFree (qIte condF tF eF) = true := by
          dsimp only [qIte, condF, tF, eF, uE]
          simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at htQ heQ ⊢
          exact ⟨⟨⟨trivial, htQ.1⟩, ⟨trivial, heQ.1⟩⟩, ⟨⟨trivial, htQ.2⟩, ⟨trivial, heQ.2⟩⟩⟩
        exact isQFree_qIff rfl hIteQ
      have hIteSz : qSize qI ≤ 25 := by
        have htS := qSize_bitAt (bitVecAtom_circuitBitVec b t) k
        have heS := qSize_bitAt huE k
        dsimp only [qI, qIff, qIte, condF, yF, tF, eF, uE]
        simp only [qSize, htS, heS]; decide
      let dElim := g0StarBRuleR (k := 4) ![yF, condF, tF, eF]
        (fun r => by
          fin_cases r
          · rfl
          · rfl
          · exact isQFree_bitAt (bitVecAtom_circuitBitVec b t) k
          · exact isQFree_bitAt huE k)
        [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)), .neg (.var 1)]
        (BoolForm.iff (.var 3) (.var 0))
        (qI :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hSub _ hNeg))
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r
          · exact Nat.le_refl 1
          · exact Nat.le_refl 1
          · exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b t) k)
          · exact Nat.le_of_eq (qSize_bitAt huE k))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩
      have hEqBit : bitAt uIte k = yF := by
        simp only [bitAt, hkW, ↓reduceDIte, uIte, circuitBitVec, yF, j]
      have hGoalEq : qIff eF yF = bvBitEq uE uIte k := by
        dsimp only [bvBitEq, eF]; rw [hEqBit]
      exact ((g0StarBCutPolyGen 25 hIteQF hIteSz dW
        (dElim.castRPoly (congrArg (· :: Δ) hGoalEq))).dropRPoly (Rsz := 7)
        (Nat.le_of_eq (qSize_bvBitEq huE huI k))).mono (polyCost_mono (by omega) Γk Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by rw [hMax]; omega) Γ Δ) BCont)

/-- Given `bvEqList (circuitBitVec b (padWireVec W Fin.elim0 z)) (circuitBitVec b v)` in `Γ` and
`qIff (.fvar (b + z)) .bot ∈ Γ`, derive `qIff (bitAt (circuitBitVec b v) k) .bot` for all `k < N`
into `Γ` in continuation form. -/
private def g0StarB_bvZero_of_bvEq_constFalse {W Wv : Nat} (z : Nat) (v : Fin Wv → Nat)
    (b N : Nat) {Γ Δ : List QForm} (BCont : Nat)
    (hZ : qIff (.fvar (b + z)) .bot ∈ Γ)
    (hEq : ∀ k < Nat.max W Wv,
      bvBitEq (circuitBitVec b (padWireVec W Fin.elim0 z)) (circuitBitVec b v) k ∈ Γ)
    (dCont : GStarBounded 0 (accumList (fun k => qIff (bitAt (circuitBitVec b v) k) .bot) N ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (N * 3200 + 3200) Γ Δ) := by
  let uPad := circuitBitVec b (padWireVec W Fin.elim0 z)
  let uV := circuitBitVec b v
  have hPad := bitVecAtom_circuitBitVec b (padWireVec W Fin.elim0 z)
  have hV := bitVecAtom_circuitBitVec b v
  let F : Nat → QForm := fun k => qIff (bitAt uV k) .bot
  have hQF : ∀ k, IsQFree (F k) = true := fun k => isQFree_qIff (isQFree_bitAt hV k) rfl
  have hSz : ∀ k < N, qSize (F k) ≤ 7 := fun k _ => by
    dsimp only [F, qIff, uV]; simp only [qSize, qSize_bitAt hV k]; decide
  refine (g0StarBAccumCuts F hQF 3100 7 BCont N hSz (fun k _ => by
    let Γk := accumList F k ++ Γ
    have hSub : ∀ a ∈ Γ, a ∈ Γk := fun _ h => List.mem_append_right _ h
    let dEq := g0StarB_bvBitEq_any hPad hV Γk (F k :: Δ) (fun j hj => hSub _ (hEq j hj)) k
    by_cases hkW : k < W
    · have hPadBit : bitAt uPad k = .fvar (b + z) := by
        simp only [bitAt, hkW, ↓reduceDIte, uPad, circuitBitVec, padWireVec, Nat.not_lt_zero, ↓reduceDIte]
      let dStep := g0StarBRuleR (k := 2) ![bitAt uPad k, bitAt uV k]
        (fun r => by fin_cases r; exact isQFree_bitAt hPad k; exact isQFree_bitAt hV k)
        [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 0) .bot]
        (BoolForm.iff (.var 1) .bot)
        (bvBitEq uPad uV k :: Γk) Δ (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (by rw [hPadBit]; exact hSub _ hZ))
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r
          · exact Nat.le_of_eq (qSize_bitAt hPad k)
          · exact Nat.le_of_eq (qSize_bitAt hV k))
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl <;> decide), by decide⟩
      exact ((g0StarBCutPolyGen 7 (isQFree_bvBitEq hPad hV k)
        (Nat.le_of_eq (qSize_bvBitEq hPad hV k)) dEq (dStep.castHeadR rfl)).dropRPoly (Rsz := 7)
        (by dsimp only [F, qIff, uV]; simp only [qSize, qSize_bitAt hV k]; decide)).mono
        (polyCost_mono (by omega) Γk Δ)
    · have hPadBit : bitAt uPad k = .bot := by simp only [bitAt, hkW, ↓reduceDIte]
      let dStep := g0StarBRuleR (k := 1) ![bitAt uV k]
        (fun r => by fin_cases r; exact isQFree_bitAt hV k)
        [BoolForm.iff .bot (.var 0)] (BoolForm.iff (.var 0) .bot)
        (bvBitEq uPad uV k :: Γk) Δ (by decide)
        (fun g hg => by
          rcases List.mem_singleton.mp hg with rfl
          change qIff .bot (bitAt uV k) ∈ _
          have hEqB : qIff .bot (bitAt uV k) = bvBitEq uPad uV k := by
            dsimp only [bvBitEq]; rw [hPadBit]
          rw [hEqB]; exact List.mem_cons_self)
        1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hV k))
        (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
      exact ((g0StarBCutPolyGen 7 (isQFree_bvBitEq hPad hV k)
        (Nat.le_of_eq (qSize_bvBitEq hPad hV k)) dEq (dStep.castHeadR rfl)).dropRPoly (Rsz := 7)
        (by dsimp only [F, qIff, uV]; simp only [qSize, qSize_bitAt hV k]; decide)).mono
        (polyCost_mono (by omega) Γk Δ)) dCont).mono
    (Nat.add_le_add_left (polyCost_mono (by omega) Γ Δ) BCont)

/-- Pure arithmetic budget lemma for `g1StarB_buss_binaryCases` body. -/
private theorem buss_binaryCases_body_arith (C W B : Nat) (hWB : W ≤ B) :
    C + (C + (C + ((((W + 1) * (3100 + 7 + 2) + 3100 + 1) +
      (((W + 1) + 1) * 10550 + 10550 + 2 + 2 + 50) + (W + 1) + 7 * (W + 1) + 5) +
      (((W + 1) * (3100 + 7 + 2) + 3100 + 1) +
        (((W + 1) + 1) * 10550 + 10550 + 2 + 2 + 50) + (W + 1) + 7 * (W + 1) + 5) + 1 + 10) +
      8 * W) + 8 * W) + 8 * W + 3 + 2 ≤
      (C + C + C) + (40000 + 1) * B + (90000 + 1) := by
  omega

/-- Constructive `PolyBound` body envelope for `BussBasicAx.binaryCases t`. -/
def bussBinaryCasesBodyPoly {ctx : Nat} (t : PV1Term false ctx) : PolyBound :=
  let c3 := ((termCongrPoly t).add (termCongrPoly t)).add (termCongrPoly t)
  (c3.add ((PolyBound.const 40000).mul (termBitPoly t))).add (PolyBound.const 90000)

/-- Full `PolyBound` envelope for `BussBasicAx.binaryCases t`. -/
def bussBinaryCasesPoly {ctx : Nat} (t : PV1Term false ctx) : PolyBound :=
  let d0 := atomDualPoly t zeroTerm
  let d1 := atomDualPoly t (s0Term (halfTerm t))
  let d2 := atomDualPoly t (s1Term (halfTerm t))
  ((((bussBinaryCasesBodyPoly t).add ((PolyBound.const 45).mul d1)).add
    ((PolyBound.const 45).mul d2)).add ((PolyBound.const 5).mul d0)).add (PolyBound.const 5000)

/-- `BussBasicAx.binaryCases`: `(t = 0) ∨ (t = 2⌊t/2⌋ ∨ t = 2⌊t/2⌋ + 1)` in `G_1^*` with polynomial
proof size. -/
def g1StarB_buss_binaryCases {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ
      (translateBussFormPol true m env
        (.disj (.eq t zeroTerm)
          (.disj (.eq t (s0Term (halfTerm t))) (.eq t (s1Term (halfTerm t))))) :: Δ)
      (polyCost ((bussBinaryCasesPoly t).eval M) Γ Δ) := by
  let tS0 := s0Term (halfTerm t)
  let tS1 := s1Term (halfTerm t)
  let res0 := compileEqCircuit m env t zeroTerm
  let res1 := compileEqCircuit m env t tS0
  let res2 := compileEqCircuit m env t tS1
  have hS1 := compileEqCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t tS0
  have hS2 := compileEqCircuit_spec (fun _ => false) m env (fun i => bitVecQFree_of_atom (hA i)) t tS1
  have hb1 := atomDualPoly_bounds res1.1.size res1.1.maxLeafSize (atomCircuitPoly t tS0) M
    (Nat.le_trans hS1.2.1 ((atomCircuitPoly t tS0).eval_mono hM))
    (Nat.le_trans hS1.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  have hb2 := atomDualPoly_bounds res2.1.size res2.1.maxLeafSize (atomCircuitPoly t tS1) M
    (Nat.le_trans hS2.2.1 ((atomCircuitPoly t tS1).eval_mono hM))
    (Nat.le_trans hS2.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
  let D0 := (atomDualPoly t zeroTerm).eval M
  let D1 := (atomDualPoly t tS0).eval M
  let D2 := (atomDualPoly t tS1).eval M
  have hSig0 : qSize (circuitSigma res0.1 res0.2) ≤ D0 :=
    (qSize_atomPol_le_dualPoly hA hM true t zeroTerm).1
  have hSig1 : qSize (circuitSigma res1.1 res1.2) ≤ D1 :=
    (qSize_atomPol_le_dualPoly hA hM true t tS0).1
  have hSig2 : qSize (circuitSigma res2.1 res2.2) ≤ D2 :=
    (qSize_atomPol_le_dualPoly hA hM true t tS1).1
  let d12 := g1StarB_proveDisjSigmaR res1.1 res2.1 res1.2 res2.2 Γ Δ
    ((bussBinaryCasesBodyPoly t).eval M) D1 D2 hS1.1 hS1.2.2.1 hS2.1 hS2.2.2.1
    (Nat.le_trans hS1.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    (Nat.le_trans hS2.2.2.2.2.1 (envMaxQSize_of_atom m env hA))
    hb1.2.2.2 hb2.2.2.2 hb1.1 hb2.1 hSig1 hSig2
    (fun b1 b2 {Γ' Δ'} _ hDef1 hDef2 => by
      let rT1 := compileTerm QCircuit.empty m env t
      let rS0 := compileTerm rT1.circuit m env tS0
      let rH1 := compileTerm rT1.circuit m env (halfTerm t)
      let rT1' := compileTerm rT1.circuit m env t
      let rZH1 := addConstFalse rT1'.circuit
      let rZ0 := addConstFalse rH1.circuit
      let rEq1 := addBvEqFlex rS0.circuit rT1.wires rS0.wires
        (fun j => Nat.lt_of_lt_of_le (rT1.lt j) (rT1.circuit.size_le_of_extends rS0.ext)) rS0.lt
      have eEq1 : rEq1.circuit.Extends res1.1 := ⟨[], rfl⟩
      have eS0 : rS0.circuit.Extends res1.1 := rS0.circuit.extends_of_logicExtends rEq1.ext
      have eT1 : rT1.circuit.Extends res1.1 := rT1.circuit.extends_trans rS0.ext eS0
      have eZ0 : rZ0.circuit.Extends res1.1 := eS0
      have eH1 : rH1.circuit.Extends res1.1 :=
        rH1.circuit.extends_trans (rH1.circuit.extends_of_logicExtends rZ0.ext) eZ0
      have eZH1 : rZH1.circuit.Extends res1.1 := eH1
      have eT1' : rT1'.circuit.Extends res1.1 :=
        rT1'.circuit.extends_trans (rT1'.circuit.extends_of_logicExtends rZH1.ext) eZH1
      have mZ0 : qIff (.fvar (b1 + rZ0.wire)) .bot ∈ Γ' := mem_addConstFalse eZ0 hDef1
      have mZH1 : qIff (.fvar (b1 + rZH1.wire)) .bot ∈ Γ' := mem_addConstFalse eZH1 hDef1
      let rT2 := compileTerm QCircuit.empty m env t
      let rS1 := compileTerm rT2.circuit m env tS1
      let rH2 := compileTerm rT2.circuit m env (halfTerm t)
      let rT2' := compileTerm rT2.circuit m env t
      let rZH2 := addConstFalse rT2'.circuit
      let r1 := addConstTrue rH2.circuit
      let rEq2 := addBvEqFlex rS1.circuit rT2.wires rS1.wires
        (fun j => Nat.lt_of_lt_of_le (rT2.lt j) (rT2.circuit.size_le_of_extends rS1.ext)) rS1.lt
      have eEq2 : rEq2.circuit.Extends res2.1 := ⟨[], rfl⟩
      have eS1 : rS1.circuit.Extends res2.1 := rS1.circuit.extends_of_logicExtends rEq2.ext
      have eT2 : rT2.circuit.Extends res2.1 := rT2.circuit.extends_trans rS1.ext eS1
      have e1 : r1.circuit.Extends res2.1 := eS1
      have eH2 : rH2.circuit.Extends res2.1 :=
        rH2.circuit.extends_trans (rH2.circuit.extends_of_logicExtends r1.ext) e1
      have eZH2 : rZH2.circuit.Extends res2.1 := eH2
      have eT2' : rT2'.circuit.Extends res2.1 :=
        rT2'.circuit.extends_trans (rT2'.circuit.extends_of_logicExtends rZH2.ext) eZH2
      have m1 : qIff (.fvar (b2 + r1.wire)) .top ∈ Γ' := mem_addConstTrue e1 hDef2
      have mZH2 : qIff (.fvar (b2 + rZH2.wire)) .bot ∈ Γ' := mem_addConstFalse eZH2 hDef2
      let W := termWidth m t
      have hWLe : W ≤ (termBitPoly t).eval M :=
        Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
      have hWS0 : termWidth m tS0 = W + 1 := rfl
      have hWS1 : termWidth m tS1 = W + 1 := rfl
      have hMax1 : Nat.max W (termWidth m tS0) = W + 1 := Nat.max_eq_right (Nat.le_succ W)
      have hMax2 : Nat.max W (termWidth m tS1) = W + 1 := Nat.max_eq_right (Nat.le_succ W)
      let uT1 := circuitBitVec b1 rT1.wires; let uT1' := circuitBitVec b1 rT1'.wires
      let uS0 := circuitBitVec b1 rS0.wires
      let uT2 := circuitBitVec b2 rT2.wires; let uT2' := circuitBitVec b2 rT2'.wires
      let uS1 := circuitBitVec b2 rS1.wires
      let Γ1 := bvEqList uT1 uT1' ++ Γ'
      let Γ2 := bvEqList uT2 uT2' ++ Γ1
      let Γ3 := bvEqList uT1 uT2 ++ Γ2
      have sub1 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have sub2 : ∀ a ∈ Γ', a ∈ Γ2 := fun _ h => List.mem_append_right _ (sub1 _ h)
      have sub3 : ∀ a ∈ Γ', a ∈ Γ3 := fun _ h => List.mem_append_right _ (sub2 _ h)
      let f1 := QForm.fvar (b1 + res1.2)
      let f2 := QForm.fvar (b2 + res2.2)
      let bit0 := bitAt uT1 0
      have hBit0QF : IsQFree bit0 = true := isQFree_bitAt (bitVecAtom_circuitBitVec b1 rT1.wires) 0
      have hBit0Sz : qSize bit0 = 1 := qSize_bitAt (bitVecAtom_circuitBitVec b1 rT1.wires) 0
      -- True branch (`bitAt uT1 0 ∈ bit0 :: Γ3`): prove `t = s1(half(t))` (`f2`).
      let ΓT := bit0 :: Γ3
      let dTrue : GStarBounded 0 ΓT (.or f1 f2 :: Δ')
          (polyCost (((W + 1) * (3100 + 7 + 2) + 3100 + 1) +
            (((W + 1) + 1) * 10550 + 10550 + 2 + 2 + 50) + (W + 1) + 7 * (W + 1) + 5) ΓT Δ') := by
        let Eq2 := bvEqList uT2 uS1
        have hEq2Len : Eq2.length ≤ W + 1 := by
          dsimp only [Eq2, bvEqList, bvEqListN]; rw [accumList_length, hMax2]
        have hEq2Sz : qListSize Eq2 ≤ 7 * (W + 1) := by
          have hq := qListSize_accumList_le (bvBitEq uT2 uS1) 7 (W + 1)
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b2 rT2.wires)
              (bitVecAtom_circuitBitVec b2 rS1.wires) k))
          dsimp only [Eq2, bvEqList, bvEqListN]; rw [hMax2, Nat.mul_comm]; exact hq
        let dIntro2 : GStarBounded 0 (Eq2 ++ ΓT) (.or f1 f2 :: Δ')
            (0 + polyCost (((W + 1) + 1) * 10550 + 10550 + 2 + 2 + 50) (Eq2 ++ ΓT) (.or f1 f2 :: Δ')) :=
          ((gStarB_orR2 f1 f2 1 1 (Nat.le_refl 1) (Nat.le_refl 1)
            ((g0StarB_addBvEqFlex_intro eEq2 (b := b2) (Γ := Eq2 ++ ΓT) (Δ := Δ')
              (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _ (sub3 _ (hDef2 φ hφ))))
              (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))).mono
              (polyCost_mono (by rw [hMax2]) _ _))).mono
            (polyCost_mono_consR _ _ Δ' (.or f1 f2))).toZeroAdd
        have hStep2 : ∀ B, GStarBounded 0 (Eq2 ++ ΓT) (.or f1 f2 :: Δ') B →
            GStarBounded 0 ΓT (.or f1 f2 :: Δ')
              (B + polyCost ((W + 1) * (3100 + 7 + 2) + 3100 + 1) ΓT (.or f1 f2 :: Δ')) :=
          fun B dB => (g0StarBAccumCuts (bvBitEq uT2 uS1)
            (fun k => isQFree_bvBitEq (bitVecAtom_circuitBitVec b2 rT2.wires)
              (bitVecAtom_circuitBitVec b2 rS1.wires) k)
            3100 7 B (Nat.max W (termWidth m tS1))
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b2 rT2.wires)
              (bitVecAtom_circuitBitVec b2 rS1.wires) k))
            (fun k hk => by
              let Γk := accumList (bvBitEq uT2 uS1) k ++ ΓT
              have hSubK : ∀ a ∈ ΓT, a ∈ Γk := fun _ h => List.mem_append_right _ h
              cases k with
              | zero =>
                  have hS10 : bitAt uS1 0 = .fvar (b2 + r1.wire) := by
                    have h0 : 0 < termWidth m tS1 := Nat.succ_pos W
                    simp only [bitAt, h0, ↓reduceDIte, uS1, circuitBitVec]; rfl
                  let dEq0 := g0StarB_bvBitEq_any (bitVecAtom_circuitBitVec b1 rT1.wires)
                    (bitVecAtom_circuitBitVec b2 rT2.wires) Γk (bvBitEq uT2 uS1 0 :: .or f1 f2 :: Δ')
                    (fun j hj => hSubK _ (List.mem_cons_of_mem _
                      (List.mem_append_left _ (mem_accumList_of_lt _ hj)))) 0
                  let dR := g0StarBRuleR (k := 3) ![bit0, bitAt uT2 0, bitAt uS1 0]
                    (fun r => by
                      fin_cases r
                      · exact hBit0QF
                      · exact isQFree_bitAt (bitVecAtom_circuitBitVec b2 rT2.wires) 0
                      · exact isQFree_bitAt (bitVecAtom_circuitBitVec b2 rS1.wires) 0)
                    [.var 0, BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 2) .top]
                    (BoolForm.iff (.var 1) (.var 2))
                    (bvBitEq uT1 uT2 0 :: Γk) (.or f1 f2 :: Δ') (by decide)
                    (fun g hg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl | rfl
                      · exact List.mem_cons_of_mem _ (hSubK _ List.mem_cons_self)
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (hSubK _ (List.mem_cons_of_mem _
                          (by rw [hS10]; exact sub3 _ m1))))
                    1 (Nat.le_refl 1)
                    (fun r => by
                      fin_cases r
                      · exact Nat.le_of_eq hBit0Sz
                      · exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b2 rT2.wires) 0)
                      · exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b2 rS1.wires) 0))
                    (by decide) (by decide)
                    ⟨(fun g hg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
                  exact ((g0StarBCutPolyGen 7
                    (isQFree_bvBitEq (bitVecAtom_circuitBitVec b1 rT1.wires)
                      (bitVecAtom_circuitBitVec b2 rT2.wires) 0)
                    (Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b1 rT1.wires)
                      (bitVecAtom_circuitBitVec b2 rT2.wires) 0))
                    dEq0 (dR.castHeadR rfl)).dropRPoly
                    (Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b2 rT2.wires)
                      (bitVecAtom_circuitBitVec b2 rS1.wires) 0))).mono
                    (polyCost_mono (by omega) Γk (.or f1 f2 :: Δ'))
              | succ j =>
                  have hjLt : j < W := by rw [hMax2] at hk; exact Nat.lt_of_succ_lt_succ hk
                  by_cases hj1 : j + 1 < termWidth m t
                  · have hS1j : bitAt uS1 (j + 1) = bitAt uT2' (j + 1) := by
                      have hLtS1 : j + 1 < termWidth m tS1 := by rw [hMax2] at hk; exact hk
                      simp only [bitAt, hLtS1, hj1, ↓reduceDIte, uS1, uT2', circuitBitVec]
                      change QForm.fvar (b2 + shiftRightWires 1 rT2'.wires rZH2.wire ⟨j, hjLt⟩) = _
                      simp only [shiftRightWires, hj1, ↓reduceDIte]
                    have hEqF : bvBitEq uT2 uS1 (j + 1) = bvBitEq uT2 uT2' (j + 1) := by
                      dsimp only [bvBitEq]; rw [hS1j]
                    rw [hEqF]
                    exact (g0StarB_mem_poly1400 (bvBitEq uT2 uT2' (j + 1))
                      (hSubK _ (List.mem_cons_of_mem _ (List.mem_append_right _
                        (List.mem_append_left _ (mem_accumList_of_lt _
                          (by simp only [Nat.max_self]; exact hj1))))))
                      (Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b2 rT2.wires)
                        (bitVecAtom_circuitBitVec b2 rT2'.wires) (j + 1)))).mono
                      (polyCost_mono (by omega) Γk (.or f1 f2 :: Δ'))
                  · have hT2j : bitAt uT2 (j + 1) = .bot := by simp only [bitAt, hj1, ↓reduceDIte]
                    have hS1j : bitAt uS1 (j + 1) = .fvar (b2 + rZH2.wire) := by
                      have hLtS1 : j + 1 < termWidth m tS1 := by rw [hMax2] at hk; exact hk
                      simp only [bitAt, hLtS1, ↓reduceDIte, uS1, circuitBitVec]
                      change QForm.fvar (b2 + shiftRightWires 1 rT2'.wires rZH2.wire ⟨j, hjLt⟩) = _
                      simp only [shiftRightWires, hj1, ↓reduceDIte]
                    have hEqF : bvBitEq uT2 uS1 (j + 1) = qIff .bot (.fvar (b2 + rZH2.wire)) := by
                      dsimp only [bvBitEq]; rw [hT2j, hS1j]
                    rw [hEqF]
                    exact (g0StarB_iff_bot_symm (.fvar (b2 + rZH2.wire)) rfl rfl
                      (hSubK _ (List.mem_cons_of_mem _ (sub3 _ mZH2)))).mono
                      (polyCost_mono (by omega) Γk (.or f1 f2 :: Δ')))
            dB).mono (Nat.add_le_add_left (polyCost_mono (by rw [hMax2]) _ _) B)
        exact ((g0StarB_seq_ctx hEq2Len hEq2Sz hStep2 dIntro2).ofZeroAdd.dropRPoly (Rsz := 3)
          (by simp only [f1, f2, qSize]; decide)).mono (polyCost_mono (by omega) ΓT Δ')
      -- False branch (`.neg (bitAt uT1 0) ∈ .neg bit0 :: Γ3`): prove `t = s0(half(t))` (`f1`).
      let ΓF := .neg bit0 :: Γ3
      let dFalse : GStarBounded 0 ΓF (.or f1 f2 :: Δ')
          (polyCost (((W + 1) * (3100 + 7 + 2) + 3100 + 1) +
            (((W + 1) + 1) * 10550 + 10550 + 2 + 2 + 50) + (W + 1) + 7 * (W + 1) + 5) ΓF Δ') := by
        let Eq1 := bvEqList uT1 uS0
        have hEq1Len : Eq1.length ≤ W + 1 := by
          dsimp only [Eq1, bvEqList, bvEqListN]; rw [accumList_length, hMax1]
        have hEq1Sz : qListSize Eq1 ≤ 7 * (W + 1) := by
          have hq := qListSize_accumList_le (bvBitEq uT1 uS0) 7 (W + 1)
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b1 rT1.wires)
              (bitVecAtom_circuitBitVec b1 rS0.wires) k))
          dsimp only [Eq1, bvEqList, bvEqListN]; rw [hMax1, Nat.mul_comm]; exact hq
        let dIntro1 : GStarBounded 0 (Eq1 ++ ΓF) (.or f1 f2 :: Δ')
            (0 + polyCost (((W + 1) + 1) * 10550 + 10550 + 2 + 2 + 50) (Eq1 ++ ΓF) (.or f1 f2 :: Δ')) :=
          ((gStarB_orR1 f1 f2 1 1 (Nat.le_refl 1) (Nat.le_refl 1)
            ((g0StarB_addBvEqFlex_intro eEq1 (b := b1) (Γ := Eq1 ++ ΓF) (Δ := Δ')
              (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _ (sub3 _ (hDef1 φ hφ))))
              (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))).mono
              (polyCost_mono (by rw [hMax1]) _ _))).mono
            (polyCost_mono_consR _ _ Δ' (.or f1 f2))).toZeroAdd
        have hStep1 : ∀ B, GStarBounded 0 (Eq1 ++ ΓF) (.or f1 f2 :: Δ') B →
            GStarBounded 0 ΓF (.or f1 f2 :: Δ')
              (B + polyCost ((W + 1) * (3100 + 7 + 2) + 3100 + 1) ΓF (.or f1 f2 :: Δ')) :=
          fun B dB => (g0StarBAccumCuts (bvBitEq uT1 uS0)
            (fun k => isQFree_bvBitEq (bitVecAtom_circuitBitVec b1 rT1.wires)
              (bitVecAtom_circuitBitVec b1 rS0.wires) k)
            3100 7 B (Nat.max W (termWidth m tS0))
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b1 rT1.wires)
              (bitVecAtom_circuitBitVec b1 rS0.wires) k))
            (fun k hk => by
              let Γk := accumList (bvBitEq uT1 uS0) k ++ ΓF
              have hSubK : ∀ a ∈ ΓF, a ∈ Γk := fun _ h => List.mem_append_right _ h
              cases k with
              | zero =>
                  have hS00 : bitAt uS0 0 = .fvar (b1 + rZ0.wire) := by
                    have h0 : 0 < termWidth m tS0 := Nat.succ_pos W
                    simp only [bitAt, h0, ↓reduceDIte, uS0, circuitBitVec]; rfl
                  exact ((g0StarBRule (k := 2) ![bit0, bitAt uS0 0]
                    (fun r => by
                      fin_cases r
                      · exact hBit0QF
                      · exact isQFree_bitAt (bitVecAtom_circuitBitVec b1 rS0.wires) 0)
                    [.neg (.var 0), BoolForm.iff (.var 1) .bot]
                    (BoolForm.iff (.var 0) (.var 1))
                    Γk (.or f1 f2 :: Δ') (by decide)
                    (fun g hg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl
                      · exact hSubK _ List.mem_cons_self
                      · exact hSubK _ (List.mem_cons_of_mem _ (by rw [hS00]; exact sub3 _ mZ0)))
                    1 (Nat.le_refl 1)
                    (fun r => by
                      fin_cases r
                      · exact Nat.le_of_eq hBit0Sz
                      · exact Nat.le_of_eq (qSize_bitAt (bitVecAtom_circuitBitVec b1 rS0.wires) 0))
                    (by decide) (by decide)
                    ⟨(fun g hg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl <;> decide), by decide⟩).castHeadR rfl).mono
                    (polyCost_mono (by omega) Γk (.or f1 f2 :: Δ'))
              | succ j =>
                  have hjLt : j < W := by rw [hMax1] at hk; exact Nat.lt_of_succ_lt_succ hk
                  by_cases hj1 : j + 1 < termWidth m t
                  · have hS0j : bitAt uS0 (j + 1) = bitAt uT1' (j + 1) := by
                      have hLtS0 : j + 1 < termWidth m tS0 := by rw [hMax1] at hk; exact hk
                      simp only [bitAt, hLtS0, hj1, ↓reduceDIte, uS0, uT1', circuitBitVec]
                      change QForm.fvar (b1 + shiftRightWires 1 rT1'.wires rZH1.wire ⟨j, hjLt⟩) = _
                      simp only [shiftRightWires, hj1, ↓reduceDIte]
                    have hEqF : bvBitEq uT1 uS0 (j + 1) = bvBitEq uT1 uT1' (j + 1) := by
                      dsimp only [bvBitEq]; rw [hS0j]
                    rw [hEqF]
                    exact (g0StarB_mem_poly1400 (bvBitEq uT1 uT1' (j + 1))
                      (hSubK _ (List.mem_cons_of_mem _ (List.mem_append_right _
                        (List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _
                          (by simp only [Nat.max_self]; exact hj1)))))))
                      (Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b1 rT1.wires)
                        (bitVecAtom_circuitBitVec b1 rT1'.wires) (j + 1)))).mono
                      (polyCost_mono (by omega) Γk (.or f1 f2 :: Δ'))
                  · have hT1j : bitAt uT1 (j + 1) = .bot := by simp only [bitAt, hj1, ↓reduceDIte]
                    have hS0j : bitAt uS0 (j + 1) = .fvar (b1 + rZH1.wire) := by
                      have hLtS0 : j + 1 < termWidth m tS0 := by rw [hMax1] at hk; exact hk
                      simp only [bitAt, hLtS0, ↓reduceDIte, uS0, circuitBitVec]
                      change QForm.fvar (b1 + shiftRightWires 1 rT1'.wires rZH1.wire ⟨j, hjLt⟩) = _
                      simp only [shiftRightWires, hj1, ↓reduceDIte]
                    have hEqF : bvBitEq uT1 uS0 (j + 1) = qIff .bot (.fvar (b1 + rZH1.wire)) := by
                      dsimp only [bvBitEq]; rw [hT1j, hS0j]
                    rw [hEqF]
                    exact (g0StarB_iff_bot_symm (.fvar (b1 + rZH1.wire)) rfl rfl
                      (hSubK _ (List.mem_cons_of_mem _ (sub3 _ mZH1)))).mono
                      (polyCost_mono (by omega) Γk (.or f1 f2 :: Δ')))
            dB).mono (Nat.add_le_add_left (polyCost_mono (by rw [hMax1]) _ _) B)
        exact ((g0StarB_seq_ctx hEq1Len hEq1Sz hStep1 dIntro1).ofZeroAdd.dropRPoly (Rsz := 3)
          (by simp only [f1, f2, qSize]; decide)).mono (polyCost_mono (by omega) ΓF Δ')
      have hNegBit0Sig : IsSigmaQ 0 (.neg bit0) = true := by
        have hq : IsQFree (.neg bit0) = true := by
          simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hBit0QF ⊢; exact hBit0QF
        exact isSigmaQ_of_isQFree 0 hq
      let dSplit := (gStarB_caseSplit bit0 1 hNegBit0Sig (Nat.le_of_eq hBit0Sz)
        (dTrue.mono (polyCost_mono_consR _ _ Δ' (.or f1 f2)))
        (dFalse.mono (polyCost_mono_consR _ _ Δ' (.or f1 f2)))).toZeroAdd
      let d3 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b1 rT1.wires)
        (bitVecAtom_circuitBitVec b2 rT2.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t env hA M hM eT1 eT2 B
          (fun φ hφ => sub2 _ (hDef1 φ hφ)) (fun φ hφ => sub2 _ (hDef2 φ hφ)) dB) dSplit
      let d2 := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b2 rT2.wires)
        (bitVecAtom_circuitBitVec b2 rT2'.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t env hA M hM eT2 eT2' B
          (fun φ hφ => sub1 _ (hDef2 φ hφ)) (fun φ hφ => sub1 _ (hDef2 φ hφ)) dB) d3
      let d1 := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b1 rT1.wires)
        (bitVecAtom_circuitBitVec b1 rT1'.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t env hA M hM eT1 eT1' B hDef1 hDef1 dB)
        d2).ofZeroAdd.dropRPoly (Rsz := 3) (by simp only [f1, f2, qSize]; decide)
      refine d1.mono (polyCost_mono ?_ Γ' Δ')
      let c3 := ((termCongrPoly t).add (termCongrPoly t)).add (termCongrPoly t)
      have hc1 := PolyBound.le_eval_add (termCongrPoly t) (termCongrPoly t) M
      have hc2 := PolyBound.le_eval_add ((termCongrPoly t).add (termCongrPoly t)) (termCongrPoly t) M
      have ha1 := PolyBound.le_eval_add c3 ((PolyBound.const 40000).mul (termBitPoly t)) M
      have ha2 := PolyBound.le_eval_add (c3.add ((PolyBound.const 40000).mul (termBitPoly t)))
        (PolyBound.const 90000) M
      rw [PolyBound.eval_mul, PolyBound.eval_const] at ha1
      rw [PolyBound.eval_const] at ha2
      have hC3 : (termCongrPoly t).eval M + (termCongrPoly t).eval M + (termCongrPoly t).eval M ≤
          c3.eval M := Nat.le_trans (Nat.add_le_add_right hc1 _) hc2
      simp only [Nat.max_self]
      exact Nat.le_trans
        (buss_binaryCases_body_arith ((termCongrPoly t).eval M) W ((termBitPoly t).eval M) hWLe)
        (Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right hC3 _) ha1) _) ha2))
  let dFull := gStarB_orR2 (circuitSigma res0.1 res0.2)
    (.or (circuitSigma res1.1 res1.2) (circuitSigma res2.1 res2.2)) D0 (D1 + D2 + 1)
    hSig0 (by simp only [qSize]; omega) d12
  refine dFull.mono (polyCost_mono ?_ Γ Δ)
  have h1 := PolyBound.le_eval_add (bussBinaryCasesBodyPoly t)
    ((PolyBound.const 45).mul (atomDualPoly t tS0)) M
  have h2 := PolyBound.le_eval_add
    ((bussBinaryCasesBodyPoly t).add ((PolyBound.const 45).mul (atomDualPoly t tS0)))
    ((PolyBound.const 45).mul (atomDualPoly t tS1)) M
  have h3 := PolyBound.le_eval_add
    (((bussBinaryCasesBodyPoly t).add ((PolyBound.const 45).mul (atomDualPoly t tS0))).add
      ((PolyBound.const 45).mul (atomDualPoly t tS1)))
    ((PolyBound.const 5).mul (atomDualPoly t zeroTerm)) M
  have h4 := PolyBound.le_eval_add
    ((((bussBinaryCasesBodyPoly t).add ((PolyBound.const 45).mul (atomDualPoly t tS0))).add
      ((PolyBound.const 45).mul (atomDualPoly t tS1))).add
      ((PolyBound.const 5).mul (atomDualPoly t zeroTerm)))
    (PolyBound.const 5000) M
  rw [PolyBound.eval_mul, PolyBound.eval_const] at h1 h2 h3
  rw [PolyBound.eval_const] at h4
  have hL : (bussBinaryCasesBodyPoly t).eval M + 40 * D1 + 40 * D2 + 4000 + 2 * D0 +
      2 * (D1 + D2 + 1) + 50 ≤
      ((((bussBinaryCasesBodyPoly t).eval M + (45 + 1) * D1) + (45 + 1) * D2) + (5 + 1) * D0) +
        (5000 + 1) := by
    have hA1 : 42 * D1 ≤ (45 + 1) * D1 := Nat.mul_le_mul_right D1 (by decide)
    have hA2 : 42 * D2 ≤ (45 + 1) * D2 := Nat.mul_le_mul_right D2 (by decide)
    have hA0 : 2 * D0 ≤ (5 + 1) * D0 := Nat.mul_le_mul_right D0 (by decide)
    omega
  exact Nat.le_trans hL
    (Nat.le_trans (Nat.add_le_add_right
      (Nat.le_trans (Nat.add_le_add_right
        (Nat.le_trans (Nat.add_le_add_right h1 _) h2) _) h3) _) h4)

/-- Pure arithmetic bound for `g0StarB_compileBitLen_le_input` (true branch). -/
private theorem bitLen_le_self_true_arith (W N PStep : Nat) (hWN : W ≤ N) :
    ((W + 1) * ((W + 1) * 1500 + 1500 + 7 + 2) + ((W + 1) * 1500 + 1500) + 1) +
      ((((W + 1) + 1) * ((W + 1 + (W + 1) + 1) * 20000) + 20000) +
        ((N * 3200 + 3200) + ((N + 1) * (PStep + 1460) + PStep + 1460) + N + 7 * N) +
        8 * (W + 1)) +
      (W + 1) + 7 * (W + 1) + 1 + 2 ≤
      (600000 + PStep) * ((4 + W + N) * (4 + W + N)) := by
  set Q := (4 + W + N) * (4 + W + N) with hQDef
  have h1 : W + 1 ≤ 4 + W + N := by omega
  have h2 : N + 1 ≤ 4 + W + N := by omega
  have hQPos : 1 ≤ Q := Nat.mul_pos (by omega) (by omega)
  have hWQ : W + 1 ≤ Q := Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
  have hNQ : N + 2 ≤ Q := Nat.le_trans (by omega : N + 2 ≤ 4 + W + N) (Nat.le_mul_of_pos_right _ (by omega))
  have hW2Q : (W + 1) * (W + 1) ≤ Q := Nat.mul_le_mul h1 h1
  have h4 : (W + 1 + 1) * (W + 1 + (W + 1) + 1) ≤ 2 * Q := by
    have hm := Nat.mul_le_mul (by omega : W + 1 + 1 ≤ 4 + W + N)
      (by omega : W + 1 + (W + 1) + 1 ≤ 2 * (4 + W + N))
    rw [Nat.mul_left_comm] at hm; exact hm
  have hPS : (N + 1) * PStep + PStep ≤ PStep * Q := by
    have hEq : (N + 1) * PStep + PStep = PStep * (N + 2) := by
      rw [Nat.mul_comm PStep (N + 2), show N + 2 = (N + 1) + 1 by omega,
        Nat.add_mul (N + 1) 1 PStep, Nat.one_mul]
    rw [hEq]; exact Nat.mul_le_mul_left PStep hNQ
  have h10 : (W + 1) * ((W + 1) * 1500 + 1500 + 7 + 2) =
      1500 * ((W + 1) * (W + 1)) + 1509 * (W + 1) := by
    have hC : (W + 1) * 1500 + 1500 + 7 + 2 = (W + 1) * 1500 + 1509 := by omega
    rw [hC, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm _ 1500, Nat.mul_comm _ 1509]
  have h11 : (W + 1 + 1) * ((W + 1 + (W + 1) + 1) * 20000) =
      20000 * ((W + 1 + 1) * (W + 1 + (W + 1) + 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm _ 20000]
  have h9 : (N + 1) * (PStep + 1460) = (N + 1) * PStep + 1460 * (N + 1) := by
    rw [Nat.mul_add, Nat.mul_comm (N + 1) 1460]
  have hDist : (600000 + PStep) * Q = 600000 * Q + PStep * Q := Nat.add_mul 600000 PStep Q
  have hL1 : 1500 * ((W + 1) * (W + 1)) ≤ 1500 * Q := Nat.mul_le_mul_left 1500 hW2Q
  have hL2 : 20000 * ((W + 1 + 1) * (W + 1 + (W + 1) + 1)) ≤ 40000 * Q := by
    have hm := Nat.mul_le_mul_left 20000 h4
    rw [← Nat.mul_assoc 20000 2 Q] at hm; exact hm
  rw [hDist, h9, h10, h11]
  have h1500W : (W + 1) * 1500 = 1500 * (W + 1) := Nat.mul_comm _ 1500
  have h3200N : N * 3200 = 3200 * N := Nat.mul_comm _ 3200
  rw [h1500W, h3200N]
  clear hQDef h1 h2 hW2Q h4
  omega

/-- Cast the right bit-vector of a `LeChain` along an equality `v₁ = v₂`, preserving `wire` by `rfl`. -/
private def LeChain.castV {W₁ W₂ N PStep : Nat} {Γ : List QForm}
    {u : BitVecQ W₁} {v₁ v₂ : BitVecQ W₂} (ch : LeChain Γ u v₁ N PStep) (h : v₁ = v₂) :
    LeChain Γ u v₂ N PStep where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base := ch.base
  step := fun k hk Γ' Δ' hSub => by subst h; exact ch.step k hk Γ' Δ' hSub

/-- Pure `Nat` helper reordering `a + b + c + d + e = b + (a + c + d + e)`. -/
private theorem add_reorder5 (a b c d e : Nat) : a + b + c + d + e = b + (a + c + d + e) := by
  omega

/-- Pure arithmetic bound for `g0StarB_compileBitLen_le_input` (false branch). -/
private theorem bitLen_le_self_false_arith (W N PStep : Nat) :
    (((W + 1) + 1) * 10500 + 10500) +
      ((W + 1 + (W + 1 + 1) + (W + 1) + N + 4) * (W + 1 + (W + 1 + 1) + (W + 1) + N + 4) *
        (PStep + 3500 + 300000)) + 8 * (W + 1) + 1 + 2 ≤
      (600000 + PStep) * (16 * ((4 + W + N) * (4 + W + N))) := by
  set Q := (4 + W + N) * (4 + W + N) with hQDef
  have hQPos : 1 ≤ Q := Nat.mul_pos (by omega) (by omega)
  have hWQ : W + 2 ≤ Q := Nat.le_trans (by omega : W + 2 ≤ 4 + W + N) (Nat.le_mul_of_pos_right _ (by omega))
  have hS : W + 1 + (W + 1 + 1) + (W + 1) + N + 4 ≤ 4 * (4 + W + N) := by omega
  have hSq : (W + 1 + (W + 1 + 1) + (W + 1) + N + 4) * (W + 1 + (W + 1 + 1) + (W + 1) + N + 4) ≤
      16 * Q := by
    have hm := Nat.mul_le_mul hS hS
    have hRe : 4 * (4 + W + N) * (4 * (4 + W + N)) = 16 * Q := by
      rw [Nat.mul_assoc, Nat.mul_left_comm (4 + W + N) 4, ← Nat.mul_assoc 4 4]
    rw [hRe] at hm; exact hm
  have hMain : (W + 1 + (W + 1 + 1) + (W + 1) + N + 4) * (W + 1 + (W + 1 + 1) + (W + 1) + N + 4) *
      (PStep + 3500 + 300000) ≤ (303500 + PStep) * (16 * Q) := by
    rw [Nat.mul_comm (303500 + PStep) (16 * Q)]
    exact Nat.mul_le_mul hSq (by omega)
  have hDist : (600000 + PStep) * (16 * Q) = (303500 + PStep) * (16 * Q) + 296500 * (16 * Q) := by
    rw [← Nat.add_mul]; congr 1; omega
  have hTail : ((W + 1) + 1) * 10500 + 10500 + 8 * (W + 1) + 1 + 2 ≤ 296500 * (16 * Q) := by
    rw [Nat.mul_comm ((W + 1) + 1) 10500, ← Nat.mul_assoc 296500 16 Q]
    have hC : 296500 * 16 = 4744000 := by decide
    rw [hC]
    clear hQDef hS hSq hMain hDist
    omega
  rw [hDist, add_reorder5]
  exact Nat.add_le_add hMain hTail

/-- Pure arithmetic bound for `g0StarB_compileBitLen_le_input` (`W = 0` case). -/
private theorem bitLen_le_self_zero_arith (N PStep : Nat) :
    1400 + ((N + 1) * (PStep + 1460) + PStep + 1460) + 7 + 5 + 1 + 2 ≤
      (600000 + PStep) * (18 * ((4 + 0 + N) * (4 + 0 + N))) := by
  set Q := (4 + 0 + N) * (4 + 0 + N) with hQDef
  have hQPos : 1 ≤ Q := Nat.mul_pos (by omega) (by omega)
  have hNQ : N + 2 ≤ Q := Nat.le_trans (by omega : N + 2 ≤ 4 + 0 + N) (Nat.le_mul_of_pos_right _ (by omega))
  have hA : (N + 1) * (PStep + 1460) = (N + 1) * PStep + 1460 * (N + 1) := by
    rw [Nat.mul_add, Nat.mul_comm (N + 1) 1460]
  have hP : (N + 1) * PStep + PStep ≤ PStep * (18 * Q) := by
    have hEq : (N + 1) * PStep + PStep = PStep * (N + 2) := by
      rw [Nat.mul_comm PStep (N + 2), show N + 2 = (N + 1) + 1 by omega,
        Nat.add_mul (N + 1) 1 PStep, Nat.one_mul]
    rw [hEq]; exact Nat.mul_le_mul_left PStep (by omega)
  have hB : (600000 + PStep) * (18 * Q) = 600000 * (18 * Q) + PStep * (18 * Q) := Nat.add_mul _ _ _
  rw [hA, hB]
  clear hQDef
  omega

/-- Pure `Nat` helper grouping `a + b + c + d + e = a + (b + c + d + e)`. -/
private theorem add_group4 (a b c d e : Nat) : a + b + c + d + e = a + (b + c + d + e) := by
  omega

/-- Pure arithmetic merge bound for `g0StarB_compileBitLen_le_input` (`W' + 1` case). -/
private theorem bitLen_le_self_merge_arith (W' N PStep : Nat) :
    (600000 + PStep) * ((4 + W' + N) * (4 + W' + N)) +
      (600000 + PStep) * (16 * ((4 + W' + N) * (4 + W' + N))) + 1 + 10 + 1 + 2 ≤
      (600000 + PStep) * (18 * ((4 + (W' + 1) + N) * (4 + (W' + 1) + N))) := by
  set Q1 := (4 + W' + N) * (4 + W' + N) with hQ1Def
  set Q2 := (4 + (W' + 1) + N) * (4 + (W' + 1) + N) with hQ2Def
  have hQ12 : Q1 ≤ Q2 := Nat.mul_le_mul (by omega) (by omega)
  have hQ2Pos : 1 ≤ Q2 := Nat.mul_pos (by omega) (by omega)
  have h1 : (600000 + PStep) * Q1 ≤ (600000 + PStep) * Q2 := Nat.mul_le_mul_left _ hQ12
  have h16 : (600000 + PStep) * (16 * Q1) ≤ (600000 + PStep) * (16 * Q2) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 16 hQ12)
  have h14 : 1 + 10 + 1 + 2 ≤ (600000 + PStep) * Q2 :=
    Nat.le_trans (by omega : 14 ≤ 600000 + PStep) (Nat.le_mul_of_pos_right _ hQ2Pos)
  have hSplit : (600000 + PStep) * (18 * Q2) =
      (600000 + PStep) * Q2 + (600000 + PStep) * (16 * Q2) + (600000 + PStep) * Q2 := by
    rw [← Nat.mul_add, ← Nat.mul_add]
    exact congrArg ((600000 + PStep) * ·) (by omega)
  rw [hSplit, add_group4]
  exact Nat.add_le_add (Nat.add_le_add h1 h16) h14

/-- Generic `G_0^*` upper bound `rLoop ≤ x` for any `compileLRNLoop` whose bound function returns
`curW` (abstracting over `step0Fn`, `step1Fn`, `boundFn` so kernel `isDefEq` never unfolds them). -/
private def g0StarB_compileLRNLoop_le_input {W Wout Ws0 Ws1 Wbd : Nat}
    {c cTot : QCircuit} {x : Fin W → Nat} {z : Nat}
    {hx : ∀ j, x j < c.size} {hz : z < c.size}
    {step0Fn : ∀ (c' : QCircuit) (curW : Fin W → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {step1Fn : ∀ (c' : QCircuit) (curW : Fin W → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {boundFn : ∀ (c' : QCircuit) (curW : Fin W → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    {hWbd : Wbd ≤ Wout}
    (hWoutW : Wout = W) (hWbdW : Wbd = W) (hWs0 : Ws0 = W + 1) (hWs1 : Ws1 = W + 1)
    {base : Fin Wout → Nat} {hbase : ∀ j, base j < c.size}
    (hBasePad : base = padWireVec Wout Fin.elim0 z)
    (hBdEq : ∀ (c' : QCircuit) (curW : Fin W → Nat) (he : c.LogicExtends c')
      (hc : ∀ j, curW j < c'.size) (j : Fin Wbd),
      (boundFn c' curW he hc).wires j = curW ⟨j.val, by rw [← hWbdW]; exact j.isLt⟩)
    (hExt : (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase W
      (Nat.le_refl W)).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (mZ : qIff (.fvar (b + z)) .bot ∈ Γ)
    {N PStep : Nat} (hN : W + 1 ≤ N)
    (ch : LeChain Γ
      (circuitBitVec b (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase W
        (Nat.le_refl W)).wires)
      (circuitBitVec b x) N PStep) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((600000 + PStep) * (18 * ((4 + W + N) * (4 + W + N)))) Γ Δ) := by
  cases W with
  | zero =>
      let rLoop := compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase 0 (Nat.le_refl 0)
      let dBot := g0StarB_bot_iff_bot1400 (Γ := Γ) (Δ := ch.wire N :: Δ)
      have hZeroMem : ∀ k < N, qIff (bitAt (circuitBitVec b rLoop.wires) k) .bot ∈
          qIff .bot .bot :: Γ := by
        intro k _
        have hB : bitAt (circuitBitVec b rLoop.wires) k = .bot := by
          simp only [bitAt, hWoutW, Nat.not_lt_zero, ↓reduceDIte]
        rw [hB]; exact List.mem_cons_self
      let dLe := (g0StarB_leZero (bitVecAtom_circuitBitVec b rLoop.wires)
        (bitVecAtom_circuitBitVec b x)
        (ch.weaken (Γ' := qIff .bot .bot :: Γ) (fun _ h => List.mem_cons_of_mem _ h))
        hZeroMem (Δ := Δ)).mono (polyCost_mono_consR _ _ Δ (ch.wire N))
      let dCut := (g0StarBCutPolyGen 7 rfl (by dsimp only [qIff]; simp only [qSize]; decide)
        dBot dLe).dropRPoly (Rsz := 1) (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
      exact dCut.mono (polyCost_mono (bitLen_le_self_zero_arith N PStep) Γ Δ)
  | succ W' =>
      let rLoop := compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase (W' + 1)
        (Nat.le_refl (W' + 1))
      let rPrev := compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase W' (Nat.le_succ W')
      let h1 := c.size_le_of_extends (c.extends_of_logicExtends rPrev.ext)
      let curW : Fin (W' + 1) → Nat := shiftRightWires ((W' + 1) - (W' + 1)) x z
      have hcurEq : ∀ j : Fin (W' + 1), curW j = x j := fun j => by
        have hs0 : (W' + 1) - (W' + 1) = 0 := Nat.sub_self (W' + 1)
        dsimp only [curW, shiftRightWires]
        simp only [hs0, Nat.add_zero, j.isLt, ↓reduceDIte]
      let hcur1 : ∀ j, curW j < rPrev.circuit.size := fun j =>
        Nat.lt_of_lt_of_le (shiftRightWires_lt ((W' + 1) - (W' + 1)) hx hz j) h1
      let rZero := addIsZero rPrev.circuit curW hcur1
      let h2 := rPrev.circuit.size_le_of_extends (rPrev.circuit.extends_of_logicExtends rZero.ext)
      let eZ := c.logicExtends_trans rPrev.ext rZero.ext
      let rS0 := step0Fn rZero.circuit curW rPrev.wires eZ
        (fun j => Nat.lt_of_lt_of_le (hcur1 j) h2) (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) h2)
      let h3 := rZero.circuit.size_le_of_extends (rZero.circuit.extends_of_logicExtends rS0.ext)
      let eS0 := c.logicExtends_trans eZ rS0.ext
      let rS1 := step1Fn rS0.circuit curW rPrev.wires eS0
        (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 h3))
        (fun j => Nat.lt_of_lt_of_le (rPrev.lt j) (Nat.le_trans h2 h3))
      let h4 := rS0.circuit.size_le_of_extends (rS0.circuit.extends_of_logicExtends rS1.ext)
      let curBit0 : Nat := x ⟨(W' + 1) - (W' + 1), Nat.sub_lt (Nat.succ_pos W') (Nat.succ_pos W')⟩
      let hBit0 : curBit0 < rS1.circuit.size :=
        Nat.lt_of_lt_of_le (hx ⟨(W' + 1) - (W' + 1), Nat.sub_lt (Nat.succ_pos W') (Nat.succ_pos W')⟩)
          (Nat.le_trans h1 (Nat.le_trans h2 (Nat.le_trans h3 h4)))
      let rRaw := addBvIte rS1.circuit (Nat.max Ws0 Ws1) curBit0 rS1.wires rS0.wires hBit0
        rS1.lt (fun j => Nat.lt_of_lt_of_le (rS0.lt j) h4)
      let h5 := rS1.circuit.size_le_of_extends (rS1.circuit.extends_of_logicExtends rRaw.ext)
      let rBd := boundFn rRaw.circuit curW
        (c.logicExtends_trans eS0 (rS0.circuit.logicExtends_trans rS1.ext rRaw.ext))
        (fun j => Nat.lt_of_lt_of_le (hcur1 j) (Nat.le_trans h2 (Nat.le_trans h3 (Nat.le_trans h4 h5))))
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
      have eNext : rNext.circuit.Extends cTot := hExt
      have eMin : rMin.circuit.Extends cTot :=
        rMin.circuit.extends_trans (rMin.circuit.extends_of_logicExtends rNext.ext) eNext
      have eBd : rBd.circuit.Extends cTot :=
        rBd.circuit.extends_trans (rBd.circuit.extends_of_logicExtends rMin.ext) eMin
      have eRaw : rRaw.circuit.Extends cTot :=
        rRaw.circuit.extends_trans (rRaw.circuit.extends_of_logicExtends rBd.ext) eBd
      have eS1 : rS1.circuit.Extends cTot :=
        rS1.circuit.extends_trans (rS1.circuit.extends_of_logicExtends rRaw.ext) eRaw
      have eS0' : rS0.circuit.Extends cTot :=
        rS0.circuit.extends_trans (rS0.circuit.extends_of_logicExtends rS1.ext) eS1
      have eZero : rZero.circuit.Extends cTot :=
        rZero.circuit.extends_trans (rZero.circuit.extends_of_logicExtends rS0.ext) eS0'
      let condZ := QForm.fvar (b + rZero.wire)
      -- Branch 1 (`condZ ∈ ΓT`): all bits of `x` are zero -> `rLoop = base = 0` -> `0 ≤ x`.
      let ΓT := condZ :: Γ
      let dTrue : GStarBounded 0 ΓT (ch.wire N :: Δ)
          (polyCost ((600000 + PStep) * ((4 + W' + N) * (4 + W' + N))) ΓT (ch.wire N :: Δ)) := by
        let xZeroF : Nat → QForm := fun k => qIff (bitAt (circuitBitVec b x) k) .bot
        let ΓT1 := accumList xZeroF (W' + 1) ++ ΓT
        let ΓT2 := bvEqList (circuitBitVec b base) (circuitBitVec b rLoop.wires) ++ ΓT1
        let zOutF : Nat → QForm := fun k => qIff (bitAt (circuitBitVec b rLoop.wires) k) .bot
        let ΓT3 := accumList zOutF N ++ ΓT2
        have subT1 : ∀ a ∈ Γ, a ∈ ΓT1 := fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
        have subT2 : ∀ a ∈ Γ, a ∈ ΓT2 := fun _ h => List.mem_append_right _ (subT1 _ h)
        have subT3 : ∀ a ∈ Γ, a ∈ ΓT3 := fun _ h => List.mem_append_right _ (subT2 _ h)
        let dLe := ((g0StarB_leZero (bitVecAtom_circuitBitVec b rLoop.wires)
          (bitVecAtom_circuitBitVec b x) (ch.weaken subT3)
          (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) (Δ := Δ)).mono
          (polyCost_mono_consR _ _ Δ (ch.wire N))).toZeroAdd
        have hZOutLen : (accumList zOutF N).length ≤ N := by rw [accumList_length]
        have hZOutSz : qListSize (accumList zOutF N) ≤ 7 * N := by
          have hq := qListSize_accumList_le zOutF 7 N (fun k _ => by
            dsimp only [zOutF, qIff]; simp only [qSize, qSize_bitAt (bitVecAtom_circuitBitVec b rLoop.wires) k]; decide)
          rw [Nat.mul_comm]; exact hq
        let dOutZ := g0StarB_seq_ctx hZOutLen hZOutSz
          (fun B dB => g0StarB_bvZero_of_bvEq_constFalse (W := Wout) z rLoop.wires b N B
            (subT2 _ mZ)
            (fun k hk => by
              rw [← hBasePad]
              exact List.mem_append_left _ (mem_accumList_of_lt _ hk)) dB) dLe
        let dZP := g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b base)
          (bitVecAtom_circuitBitVec b rLoop.wires)
          (fun B dB => g0StarB_compileLRNLoop_zero_prefix (W0 := W' + 1) (Wout := Wout) 0 (W' + 1)
            (Nat.le_refl (W' + 1)) (by omega) hExt B
            (fun φ hφ => subT1 _ (hDef φ hφ)) (subT1 _ mZ)
            (fun k hk _ => by
              have hEq : qIff (.fvar (b + x ⟨k, hk⟩)) .bot = xZeroF k := by
                dsimp only [xZeroF]; simp only [bitAt, hk, ↓reduceDIte, circuitBitVec]
              rw [hEq]; exact List.mem_append_left _ (mem_accumList_of_lt _ hk)) dB) dOutZ
        have hXQF : ∀ k, IsQFree (xZeroF k) = true := fun k =>
          isQFree_qIff (isQFree_bitAt (bitVecAtom_circuitBitVec b x) k) rfl
        have hXSz : ∀ k < W' + 1, qSize (xZeroF k) ≤ 7 := fun k _ => by
          dsimp only [xZeroF, qIff]; simp only [qSize, qSize_bitAt (bitVecAtom_circuitBitVec b x) k]; decide
        have hXLen : (accumList xZeroF (W' + 1)).length ≤ W' + 1 := by rw [accumList_length]
        have hXSzL : qListSize (accumList xZeroF (W' + 1)) ≤ 7 * (W' + 1) := by
          have hq := qListSize_accumList_le xZeroF 7 (W' + 1) hXSz
          rw [Nat.mul_comm]; exact hq
        let dAllT := (g0StarB_seq_ctx hXLen hXSzL
          (fun B dB => g0StarBAccumCuts xZeroF hXQF ((W' + 1) * 1500 + 1500) 7 B (W' + 1) hXSz
            (fun k hk => by
              let Γk := accumList xZeroF k ++ ΓT
              have hEq : xZeroF k = qIff (.fvar (b + curW ⟨k, hk⟩)) .bot := by
                dsimp only [xZeroF]; simp only [bitAt, hk, ↓reduceDIte, circuitBitVec, hcurEq]
              rw [hEq]
              exact g0StarB_addIsZero_elim_bit curW hcur1 eZero (b := b) (Γ := Γk)
                (Δ := ch.wire N :: Δ)
                (fun φ hφ => List.mem_append_right _ (List.mem_cons_of_mem _ (hDef φ hφ)))
                (List.mem_append_right _ List.mem_cons_self) ⟨k, hk⟩) dB)
          dZP).ofZeroAdd.dropRPoly (Rsz := 1) (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
        refine (dAllT.mono (polyCost_mono_consR _ _ Δ (ch.wire N))).mono (polyCost_mono ?_ ΓT (ch.wire N :: Δ))
        rw [hWoutW]
        simp only [Nat.max_self]
        exact bitLen_le_self_true_arith W' N PStep (by omega)
      -- Branch 2 (`.neg condZ ∈ ΓF`): `rNext = rMin` -> `rMin ≤ rBd = x` via `g0StarB_addBvMin_le_right`.
      let ΓF := .neg condZ :: Γ
      let dFalse : GStarBounded 0 ΓF (ch.wire N :: Δ)
          (polyCost ((600000 + PStep) * (16 * ((4 + W' + N) * (4 + W' + N)))) ΓF (ch.wire N :: Δ)) := by
        let ΓF1 := bvEqList (circuitBitVec b rMin.wires) (circuitBitVec b rNext.wires) ++ ΓF
        have subF1 : ∀ a ∈ Γ, a ∈ ΓF1 := fun _ h => List.mem_append_right _ (List.mem_cons_of_mem _ h)
        have hBdBitEq : ∀ k, bitAt (circuitBitVec b rBd.wires) k = bitAt (circuitBitVec b x) k := fun k => by
          by_cases hk : k < Wbd
          · have hkW : k < W' + 1 := by rw [← hWbdW]; exact hk
            simp only [bitAt, hk, hkW, ↓reduceDIte, circuitBitVec]
            exact congrArg (fun w => QForm.fvar (b + w))
              (Eq.trans (hBdEq _ _ _ _ ⟨k, hk⟩) (hcurEq ⟨k, hkW⟩))
          · have hkW : ¬(k < W' + 1) := by rw [← hWbdW]; exact hk
            simp only [bitAt, hk, hkW, ↓reduceDIte]
        let chMin0 := (ch.weaken subF1).transferBvEqL (bitVecAtom_circuitBitVec b rNext.wires)
          (bitVecAtom_circuitBitVec b x) (bitVecAtom_circuitBitVec b rMin.wires)
          (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
        let chMin : LeChain ΓF1 (circuitBitVec b rMin.wires) (circuitBitVec b rBd.wires) N (PStep + 3500) :=
          { wire := chMin0.wire
            wire_atom := chMin0.wire_atom
            base := chMin0.base
            step := fun k hk Γ'' Δ'' hSub => by
              have hS := chMin0.step k hk Γ'' Δ'' hSub
              rw [← hBdBitEq k] at hS
              exact hS }
        have hMaxRawBd : Nat.max (Nat.max Ws0 Ws1) Wbd ≤ N := by
          rw [hWs0, hWs1, hWbdW]; simp only [Nat.max_self]; exact Nat.max_le.mpr ⟨hN, by omega⟩
        let dMin := (g0StarB_addBvMin_le_right (W := Wout) hWbd hMaxRawBd eMin
          (b := b) (Γ := ΓF1) (Δ := Δ) (fun φ hφ => subF1 _ (hDef φ hφ)) chMin).mono
          (polyCost_mono_consR _ _ Δ (ch.wire N))
        let dAllF := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b rMin.wires)
          (bitVecAtom_circuitBitVec b rNext.wires)
          (fun B dB => g0StarB_addBvIte_false_bvEq (Nat.le_refl Wout) eNext B
            (fun φ hφ => List.mem_cons_of_mem _ (hDef φ hφ)) List.mem_cons_self dB)
          dMin.toZeroAdd).ofZeroAdd.dropRPoly (Rsz := 1) (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
        refine (dAllF.mono (polyCost_mono_consR _ _ Δ (ch.wire N))).mono (polyCost_mono ?_ ΓF (ch.wire N :: Δ))
        rw [hWoutW, hWs0, hWs1, hWbdW]
        simp only [Nat.max_self]
        exact bitLen_le_self_false_arith W' N PStep
      exact ((gStarB_caseSplit condZ 1 rfl (Nat.le_refl 1) dTrue dFalse).dropRPoly (Rsz := 1)
        (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)).mono
        (polyCost_mono (bitLen_le_self_merge_arith W' N PStep) Γ Δ)

/-- Circuit-level `|x| ≤ x` in `G_0^*`: for any `x : Fin W → Nat`, `compileFunc c bitLenFunc`
satisfies `ch.wire N` whenever `W + 1 ≤ N`. -/
def g0StarB_compileBitLen_le_input {W : Nat} {c cTot : QCircuit}
    (x : Fin W → Nat) (hx : ∀ j, x j < c.size)
    (hExt : (compileFunc c bitLenFunc (fun _ : Fin 1 => x) (fun _ => hx)).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    {N PStep : Nat} (hN : W + 1 ≤ N)
    (ch : LeChain Γ
      (circuitBitVec b (compileFunc c bitLenFunc (fun _ : Fin 1 => x) (fun _ => hx)).wires)
      (circuitBitVec b x) N PStep) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((600000 + PStep) * (18 * ((4 + W + N) * (4 + W + N)))) Γ Δ) := by
  have hExt0 : (compileFuncCore bitLenFunc c (fun _ : Fin 1 => x) (fun _ => hx)).circuit.Extends cTot := hExt
  -- `compileFuncCore bitLenFunc` is `compileLRN` with `rZ := addConstFalse c` and `basePad`.
  have eRZ : (addConstFalse c).circuit.Extends cTot := by
    let rOut := compileFunc c bitLenFunc (fun _ : Fin 1 => x) (fun _ => hx)
    -- Extract `rZ.circuit.Extends rOut.circuit` from the `compileLRN` loop extension!
    dsimp only [compileFunc, compileFuncCore, bitLenFunc] at hExt0
    exact (addConstFalse c).circuit.extends_trans
      ((addConstFalse c).circuit.extends_of_logicExtends
        (compileLRNLoop (addConstFalse c).circuit x (addConstFalse c).wire _ (addConstFalse c).lt
          _ _ _ (Nat.le_max_right 0 W) _ _ W (Nat.le_refl W)).ext) hExt0
  have mZ : qIff (.fvar (b + (addConstFalse c).wire)) .bot ∈ Γ := mem_addConstFalse eRZ hDef
  exact g0StarB_compileLRNLoop_le_input (W := W)
    (Nat.zero_max W) rfl
    (by
      change Nat.max 0 (Nat.max 0 W + 1) = W + 1
      simp only [Nat.zero_max])
    (by
      change Nat.max 0 (Nat.max 0 W + 1) = W + 1
      simp only [Nat.zero_max])
    rfl (fun _ curW _ _ j => rfl) hExt0 hDef mZ hN ch

/-- Pure arithmetic outer budget lemma for `g1StarB_buss_bitLenLeSelf`. -/
private theorem buss_bitLenLeSelf_arith (C W N wP : Nat) (hW : W ≤ wP) (hWN : 4 + W + N ≤ 2 * wP)
    (hwPPos : 1 ≤ wP) :
    C + (600000 + (9000 + 3500)) * (18 * ((4 + W + N) * (4 + W + N))) + 8 * W + 1 + 2 ≤
      C + (60000000 + 1) * (wP * wP) + (50000 + 1) := by
  set Q := wP * wP with hQDef
  have hSq : (4 + W + N) * (4 + W + N) ≤ 4 * Q := by
    have hm := Nat.mul_le_mul hWN hWN
    have hRe : 2 * wP * (2 * wP) = 4 * Q := by
      rw [Nat.mul_assoc, Nat.mul_left_comm wP 2, ← Nat.mul_assoc 2 2]
    rw [hRe] at hm; exact hm
  have h18 : 18 * ((4 + W + N) * (4 + W + N)) ≤ 72 * Q := by
    have hm := Nat.mul_le_mul_left 18 hSq
    rw [← Nat.mul_assoc 18 4 Q] at hm; exact hm
  have hMain : (600000 + (9000 + 3500)) * (18 * ((4 + W + N) * (4 + W + N))) ≤ 44100000 * Q := by
    have hm := Nat.mul_le_mul_left (600000 + (9000 + 3500)) h18
    rw [← Nat.mul_assoc (600000 + (9000 + 3500)) 72 Q] at hm; exact hm
  have hWQ : W ≤ Q := Nat.le_trans hW (Nat.le_mul_of_pos_right wP hwPPos)
  clear hQDef hSq h18
  omega

/-- Constructive `PolyBound` body envelope for `BussBasicAx.bitLenLeSelf t`. -/
def bussBitLenLeSelfBodyPoly {ctx : Nat} (t : PV1Term false ctx) : PolyBound :=
  let w2 := ((termBitPoly t).add (PolyBound.const 5)).mul ((termBitPoly t).add (PolyBound.const 5))
  ((termCongrPoly t).add ((PolyBound.const 60000000).mul w2)).add (PolyBound.const 50000)

/-- `BussBasicAx.bitLenLeSelf`: `|t| ≤ t` in `G_1^*` with polynomial proof size. -/
def g1StarB_buss_bitLenLeSelf {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (t : PV1Term false ctx) (Γ Δ : List QForm) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.le (bitLenTerm t) t) :: Δ)
      (polyCost ((proveLePoly (bussBitLenLeSelfBodyPoly t) (bitLenTerm t) t).eval M) Γ Δ) :=
  g1StarB_proveLeR env hA hM (bitLenTerm t) t (bussBitLenLeSelfBodyPoly t) Γ Δ
    (fun b {Γ' Δ'} _ hDef => by
      let rBL := compileTerm QCircuit.empty m env (bitLenTerm t)
      let rT1 := compileTerm QCircuit.empty m env t
      let rT2 := compileTerm rBL.circuit m env t
      let rLe := addBvLeFlex rT2.circuit rBL.wires rT2.wires
        (fun j => Nat.lt_of_lt_of_le (rBL.lt j) (rBL.circuit.size_le_of_extends rT2.ext)) rT2.lt
      have eT2 : rT2.circuit.Extends (compileLeCircuit m env (bitLenTerm t) t).1 :=
        rT2.circuit.extends_of_logicExtends rLe.ext
      have eBL : rBL.circuit.Extends (compileLeCircuit m env (bitLenTerm t) t).1 :=
        rBL.circuit.extends_trans rT2.ext eT2
      have eT1 : rT1.circuit.Extends (compileLeCircuit m env (bitLenTerm t) t).1 := by
        let rOut := compileFunc rT1.circuit bitLenFunc (fun _ => rT1.wires) (fun _ => rT1.lt)
        exact rT1.circuit.extends_trans (rT1.circuit.extends_of_logicExtends rOut.ext) eBL
      let W := termWidth m t
      have hWBL : termWidth m (bitLenTerm t) = W := Nat.zero_max W
      have hWLe : W ≤ (termBitPoly t).eval M :=
        Nat.le_trans (termWidth_le_poly m t) ((termBitPoly t).eval_mono hM)
      let N := W + 1
      let uBL := circuitBitVec b rBL.wires
      let uT1 := circuitBitVec b rT1.wires
      let uT2 := circuitBitVec b rT2.wires
      let Γ1 := bvEqList uT1 uT2 ++ Γ'
      have sub1 : ∀ a ∈ Γ', a ∈ Γ1 := fun _ h => List.mem_append_right _ h
      have hNLe : Nat.max (termWidth m (bitLenTerm t)) (termWidth m t) ≤ N :=
        Nat.max_le.mpr ⟨by rw [hWBL]; exact Nat.le_succ W, Nat.le_succ W⟩
      have hDef1 : ∀ φ ∈ circuitDefList (compileLeCircuit m env (bitLenTerm t) t).1 b, φ ∈ Γ1 :=
        fun φ hφ => sub1 _ (hDef φ hφ)
      let chRaw := leChain_compileLe m env (bitLenTerm t) t N hNLe b Γ1 hDef1
      let ch := chRaw.transferBvEqR (bitVecAtom_circuitBitVec b rBL.wires)
        (bitVecAtom_circuitBitVec b rT2.wires) (bitVecAtom_circuitBitVec b rT1.wires)
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      have hTop : ch.wire N = .fvar (b + (compileLeCircuit m env (bitLenTerm t) t).2) :=
        leChain_compileLe_wire_top m env (bitLenTerm t) t N hNLe b Γ1 hDef1
      let dLeaf := ((g0StarB_compileBitLen_le_input rT1.wires rT1.lt eBL (b := b) (Γ := Γ1) (Δ := Δ')
        hDef1 (Nat.le_refl N) ch).castHeadR hTop).toZeroAdd.mono
        (Nat.add_le_add_left
          (polyCost_mono_consR _ Γ1 Δ' (.fvar (b + (compileLeCircuit m env (bitLenTerm t) t).2))) 0)
      let dAll := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b rT1.wires)
        (bitVecAtom_circuitBitVec b rT2.wires)
        (fun B dB => g0StarB_compileTerm_sameEnv_congr t env hA M hM eT1 eT2 B hDef hDef dB)
        dLeaf).ofZeroAdd.dropRPoly (R := .fvar (b + (compileLeCircuit m env (bitLenTerm t) t).2))
        (Rsz := 1) (Nat.le_refl 1)
      refine dAll.mono (polyCost_mono ?_ Γ' Δ')
      let wP := (termBitPoly t).add (PolyBound.const 5)
      have hwP : (termBitPoly t).eval M + (5 + 1) ≤ wP.eval M := by
        have h0 := PolyBound.le_eval_add (termBitPoly t) (PolyBound.const 5) M
        rw [PolyBound.eval_const] at h0; exact h0
      have ha1 := PolyBound.le_eval_add (termCongrPoly t) ((PolyBound.const 60000000).mul (wP.mul wP)) M
      have ha2 := PolyBound.le_eval_add
        ((termCongrPoly t).add ((PolyBound.const 60000000).mul (wP.mul wP)))
        (PolyBound.const 50000) M
      rw [PolyBound.eval_mul, PolyBound.eval_mul, PolyBound.eval_const] at ha1
      rw [PolyBound.eval_const] at ha2
      simp only [Nat.max_self]
      exact Nat.le_trans
        (buss_bitLenLeSelf_arith ((termCongrPoly t).eval M) W N (wP.eval M)
          (by omega) (by dsimp only [N]; omega) (by omega))
        (Nat.le_trans (Nat.add_le_add_right ha1 _) ha2))

/-! ## Section 2: Propositional `bitLenMono` (`t₁ ≤ t₂ → |t₁| ≤ |t₂|`) -/

/-- Pure arithmetic bound for `g0StarB_le_tail_zero`. -/
private theorem le_tail_zero_arith (N k PStep : Nat) (hkN : k < N) :
    (N - (k + 1) + 1) * (PStep + 1900 + 3 * 1 + 10) + (PStep + 1900) + 3 * 1 + 10 +
      (PStep + (400 * 1 + 1000) + 30 + 5) + 1 + 5 + 7 + 2 ≤
      (N + 1) * (PStep + 2000) + 2 * PStep + 5000 := by
  have h1 : (N - (k + 1) + 1) * (PStep + 1900 + 3 * 1 + 10) ≤ (N + 1) * (PStep + 2000) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h2 : (PStep + 1900) + 3 * 1 + 10 + (PStep + (400 * 1 + 1000) + 30 + 5) + 1 + 5 + 7 + 2 ≤
      2 * PStep + 5000 := by omega
  have hL : ∀ a b c d e f g h i : Nat, a + b + c + d + e + f + g + h + i =
      a + (b + c + d + e + f + g + h + i) := by intros; omega
  exact Nat.le_trans (Nat.le_of_eq (hL _ _ _ _ _ _ _ _ _))
    (Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_of_eq (Nat.add_assoc _ _ _).symm))

/-- High-bit zero propagation on a `LeChain`: if `ch.wire N ∈ Γ` and every bit of `v` at index
`K ≤ j < N` satisfies `qIff (bitAt v j) .bot ∈ Γ`, then for every `K ≤ k < N` we derive
`qIff (bitAt u k) .bot` in `G_0^*` with `polyCost` linear in `N`. -/
def g0StarB_le_tail_zero {W₁ W₂ N PStep : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm}
    (ch : LeChain Γ u v N PStep) (hTop : ch.wire N ∈ Γ) (K : Nat)
    (hVZero : ∀ j, K ≤ j → j < N → qIff (bitAt v j) .bot ∈ Γ)
    (k : Nat) (hKk : K ≤ k) (hkN : k < N) :
    GStarBounded 0 Γ (qIff (bitAt u k) .bot :: Δ)
      (polyCost ((N + 1) * (PStep + 2000) + 2 * PStep + 5000) Γ Δ) := by
  let F : Nat → QForm := fun j => ch.wire (N - Nat.min j (N - K))
  have hQF : ∀ j, IsQFree (F j) = true := fun j =>
    (ch.wire_atom (N - Nat.min j (N - K)) (Nat.sub_le N _)).1
  have hSz : ∀ j ≤ N - (k + 1), qSize (F j) ≤ 1 := fun j _ =>
    Nat.le_of_eq (ch.wire_atom (N - Nat.min j (N - K)) (Nat.sub_le N _)).2
  let target := qIff (bitAt u k) .bot
  let dLoop := g0StarB_chainLoop F hQF (PStep + 1900) 1 (N - (k + 1)) hSz Γ (target :: Δ)
    (fun Δ' =>
      have hF0 : F 0 = ch.wire N := by simp only [F, Nat.zero_min, Nat.sub_zero]
      (((g0StarB_mem_poly1400 (ch.wire N) hTop (by rw [(ch.wire_atom N (Nat.le_refl N)).2]; decide)
        (Δ := Δ')).mono (polyCost_mono_consR 1400 Γ Δ' (ch.wire N))).castRPoly
        (congrArg (· :: Δ') hF0.symm)).mono (polyCost_mono (by omega) Γ (F 0 :: Δ')))
    (fun j hj Δ' => by
      let Γj := accumList F (j + 1) ++ Γ
      have hSubJ : ∀ a ∈ Γ, a ∈ Γj := fun _ h => List.mem_append_right _ h
      have hFjIn : F j ∈ Γj := List.mem_append_left _ List.mem_cons_self
      let idx := N - (j + 1)
      have hIdxLt : idx < N := by dsimp only [idx]; omega
      have hKIdx : K ≤ idx := by dsimp only [idx]; omega
      have hFj : F j = ch.wire (idx + 1) := by
        have hMin : Nat.min j (N - K) = j := Nat.min_eq_left (by omega)
        have hSub : N - j = idx + 1 := by dsimp only [idx]; omega
        simp only [F, hMin, hSub]
      have hFj1 : F (j + 1) = ch.wire idx := by
        have hMin : Nat.min (j + 1) (N - K) = j + 1 := Nat.min_eq_left (by omega)
        simp only [F, hMin, idx]
      let qS := qIff (ch.wire (idx + 1)) (bvLeStepForm (bitAt u idx) (bitAt v idx) (ch.wire idx))
      let dS := ch.step idx hIdxLt Γj (F (j + 1) :: Δ') hSubJ
      let dRule := g0StarBRuleR (k := 4) ![ch.wire (idx + 1), bitAt u idx, bitAt v idx, ch.wire idx]
        (fun r => by
          fin_cases r
          · exact (ch.wire_atom (idx + 1) (Nat.succ_le_of_lt hIdxLt)).1
          · exact isQFree_bitAt hu idx
          · exact isQFree_bitAt hv idx
          · exact (ch.wire_atom idx (Nat.le_of_lt hIdxLt)).1)
        [.var 0, BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
         BoolForm.iff (.var 2) .bot]
        (.var 3) (qS :: Γj) Δ' (by decide)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (by rw [← hFj]; exact hFjIn)
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hSubJ _ (hVZero idx hKIdx hIdxLt)))
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r
          · exact Nat.le_of_eq (ch.wire_atom (idx + 1) (Nat.succ_le_of_lt hIdxLt)).2
          · exact Nat.le_of_eq (qSize_bitAt hu idx)
          · exact Nat.le_of_eq (qSize_bitAt hv idx)
          · exact Nat.le_of_eq (ch.wire_atom idx (Nat.le_of_lt hIdxLt)).2)
        (by decide) (by decide)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
      have hQFS : IsQFree qS = true := isQFree_qIff
        (ch.wire_atom (idx + 1) (Nat.succ_le_of_lt hIdxLt)).1
        (isQFree_bvLeStepForm (isQFree_bitAt hu idx) (isQFree_bitAt hv idx)
          (ch.wire_atom idx (Nat.le_of_lt hIdxLt)).1)
      have hSzS : qSize qS ≤ 30 := by
        dsimp only [qS, qIff]
        simp only [qSize, (ch.wire_atom (idx + 1) (Nat.succ_le_of_lt hIdxLt)).2,
          qSize_bvLeStepForm (qSize_bitAt hu idx) (qSize_bitAt hv idx)
            (ch.wire_atom idx (Nat.le_of_lt hIdxLt)).2]; decide
      exact (g0StarBCutPolyGen 30 hQFS hSzS dS
        (dRule.castRPoly (congrArg (· :: Δ') hFj1.symm))).mono
        (polyCost_mono (by omega) Γj (F (j + 1) :: Δ')))
  have hFEnd : F (N - (k + 1)) = ch.wire (k + 1) := by
    have hMin : Nat.min (N - (k + 1)) (N - K) = N - (k + 1) := Nat.min_eq_left (by omega)
    have hSub : N - (N - (k + 1)) = k + 1 := by omega
    simp only [F, hMin, hSub]
  let qSk := qIff (ch.wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v k) (ch.wire k))
  let dSk := ch.step k hkN (ch.wire (k + 1) :: Γ) (target :: Δ)
    (fun _ h => List.mem_cons_of_mem _ h)
  let dFin := g0StarBRuleR (k := 4) ![ch.wire (k + 1), bitAt u k, bitAt v k, ch.wire k]
    (fun r => by
      fin_cases r
      · exact (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).1
      · exact isQFree_bitAt hu k
      · exact isQFree_bitAt hv k
      · exact (ch.wire_atom k (Nat.le_of_lt hkN)).1)
    [.var 0, BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
     BoolForm.iff (.var 2) .bot]
    (BoolForm.iff (.var 1) .bot) (qSk :: ch.wire (k + 1) :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_of_mem _ List.mem_cons_self
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hVZero k hKk hkN)))
    1 (Nat.le_refl 1)
    (fun r => by
      fin_cases r
      · exact Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).2
      · exact Nat.le_of_eq (qSize_bitAt hu k)
      · exact Nat.le_of_eq (qSize_bitAt hv k)
      · exact Nat.le_of_eq (ch.wire_atom k (Nat.le_of_lt hkN)).2)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
  have hQFSk : IsQFree qSk = true := isQFree_qIff
    (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).1
    (isQFree_bvLeStepForm (isQFree_bitAt hu k) (isQFree_bitAt hv k)
      (ch.wire_atom k (Nat.le_of_lt hkN)).1)
  have hSzSk : qSize qSk ≤ 30 := by
    dsimp only [qSk, qIff]
    simp only [qSize, (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).2,
      qSize_bvLeStepForm (qSize_bitAt hu k) (qSize_bitAt hv k)
        (ch.wire_atom k (Nat.le_of_lt hkN)).2]; decide
  have hTargetSz : qSize target ≤ 7 := by
    dsimp only [target, qIff]; simp only [qSize, qSize_bitAt hu k]; decide
  let dCutK := g0StarBCutPolyGen 30 hQFSk hSzSk dSk (dFin.castRPoly rfl)
  let dOut := (g0StarBCutPolyGen 1 (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).1
    (Nat.le_of_eq (ch.wire_atom (k + 1) (Nat.succ_le_of_lt hkN)).2)
    (dLoop.castHeadR hFEnd) dCutK).dropRPoly (Rsz := 7) hTargetSz
  exact dOut.mono (polyCost_mono (le_tail_zero_arith N k PStep hkN) Γ Δ)

/-- Direct `G_0^*` refutation of `andPrefix u j` whenever `W < j` (since `bitAt u W = .bot`). -/
private def g0Star_andPrefix_contra {W : Nat} (u : BitVecQ W) :
    ∀ (j : Nat), W < j → ∀ (Γ Δ : List QForm), GStarProof 0 (andPrefix u j :: Γ) Δ
  | 0, h, _, _ => absurd h (Nat.not_lt_zero W)
  | j + 1, h, Γ, Δ =>
      if hj : W < j then
        .andL (andPrefix u j) (bitAt u j)
          (g0Star_andPrefix_contra u j hj (bitAt u j :: Γ) Δ)
      else
        have hEq : j = W := by omega
        have hBot : bitAt u j = .bot := by
          rw [hEq]; simp only [bitAt, Nat.lt_irrefl, ↓reduceDIte]
        .andL (andPrefix u j) (bitAt u j)
          (.botL (by rw [hBot]; exact List.mem_cons_of_mem _ List.mem_cons_self))

/-- Additive size bound for `g0Star_andPrefix_contra`. -/
private theorem g0Star_andPrefix_contra_size {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u) :
    ∀ (j : Nat) (hj : W < j) (Γ Δ : List QForm),
      gStarSize (g0Star_andPrefix_contra u j hj Γ Δ) ≤
        (j + 1) * (seqSize Γ Δ + 3 * j + 3)
  | 0, h, _, _ => absurd h (Nat.not_lt_zero W)
  | j + 1, h, Γ, Δ => by
      dsimp only [g0Star_andPrefix_contra]
      by_cases hj : W < j
      · simp only [hj, ↓reduceDIte]
        have ih := g0Star_andPrefix_contra_size hu j hj (bitAt u j :: Γ) Δ
        have hRoot : seqSize (andPrefix u (j + 1) :: Γ) Δ =
            seqSize Γ Δ + 2 * j + 3 := by
          simp only [seqSize, qListSize, qSize_andPrefix hu (j + 1)]; omega
        have hSub : seqSize (bitAt u j :: Γ) Δ = seqSize Γ Δ + 1 := by
          simp only [seqSize, qListSize, qSize_bitAt hu j]; omega
        rw [hSub] at ih
        dsimp only [gStarSize]
        rw [hRoot]
        have hMul : (j + 1) * (seqSize Γ Δ + 1 + 3 * j + 3) ≤
            (j + 1) * (seqSize Γ Δ + 3 * (j + 1) + 3) :=
          Nat.mul_le_mul_left (j + 1) (by omega)
        have hNext : (j + 1 + 1) * (seqSize Γ Δ + 3 * (j + 1) + 3) =
            (j + 1) * (seqSize Γ Δ + 3 * (j + 1) + 3) + (seqSize Γ Δ + 3 * (j + 1) + 3) := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [hNext]; omega
      · simp only [hj, ↓reduceDIte]
        have hBot : seqSize (andPrefix u j :: bitAt u j :: Γ) Δ = seqSize Γ Δ + 2 * j + 2 := by
          simp only [seqSize, qListSize, qSize_andPrefix hu j, qSize_bitAt hu j]; omega
        have hRoot : seqSize (andPrefix u (j + 1) :: Γ) Δ = seqSize Γ Δ + 2 * j + 3 := by
          simp only [seqSize, qListSize, qSize_andPrefix hu (j + 1)]; omega
        dsimp only [gStarSize]
        rw [hRoot, hBot]
        have hPos : 2 ≤ j + 1 + 1 := by omega
        have hMul := Nat.mul_le_mul hPos (by omega : seqSize Γ Δ + 2 * j + 3 ≤ seqSize Γ Δ + 3 * (j + 1) + 3)
        omega

/-- High-index `bvSuccBit u y k` holds unconditionally in `G_0^*` whenever `W₁ < k` and `W₂ ≤ k`. -/
private def g0StarB_bvSuccBit_above {W₁ W₂ : Nat} {u : BitVecQ W₁} {y : BitVecQ W₂}
    (hu : BitVecAtom u) (k : Nat) (hk1 : W₁ < k) (hk2 : W₂ ≤ k) (Γ Δ : List QForm) :
    GStarBounded 0 Γ (bvSuccBit u y k :: Δ) (polyCost (10 * k + 100) Γ Δ) := by
  have hBitU : bitAt u k = .bot := by
    have h : ¬(k < W₁) := by omega
    simp only [bitAt, h, ↓reduceDIte]
  have hBitY : bitAt y k = .bot := by
    have h : ¬(k < W₂) := by omega
    simp only [bitAt, h, ↓reduceDIte]
  have hEq : bvSuccBit u y k = qIff .bot (qXor .bot (andPrefix u k)) := by
    dsimp only [bvSuccBit]; rw [hBitU, hBitY]
  let A := andPrefix u k
  have hSwap : ∀ a ∈ A :: .neg .bot :: Γ, a ∈ .neg .bot :: A :: Γ := fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · rcases List.mem_cons.mp ha' with rfl | ha''
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha'')
  let dContra := g0Star_andPrefix_contra u k hk1 (.neg .bot :: Γ) (.bot :: Δ)
  let dRight : GStarProof 0 (.and (.neg .bot) A :: Γ) (.bot :: Δ) :=
    .andL (.neg .bot) A (gStarSubset hSwap (fun _ h => h) dContra)
  let dOr : GStarProof 0 (qXor .bot A :: Γ) (.bot :: Δ) :=
    .orL (.and .bot (.neg A)) (.and (.neg .bot) A)
      (.andL .bot (.neg A) (.botL List.mem_cons_self))
      dRight
  let dProof : GStarProof 0 Γ (qIff .bot (qXor .bot A) :: Δ) :=
    .andR (.imp .bot (qXor .bot A)) (.imp (qXor .bot A) .bot)
      (.impR .bot (qXor .bot A) (.botL List.mem_cons_self))
      (.impR (qXor .bot A) .bot dOr)
  refine (⟨dProof, ?_⟩ : GStarBounded 0 Γ (qIff .bot (qXor .bot A) :: Δ)
      (polyCost (10 * k + 100) Γ Δ)).castHeadR hEq.symm
  have hASz : qSize A = 2 * k + 1 := qSize_andPrefix hu k
  have hXorSz : qSize (qXor .bot A) = 4 * k + 9 := by
    dsimp only [qXor]; simp only [qSize, hASz]; omega
  have hIffSz : qSize (qIff .bot (qXor .bot A)) = 8 * k + 23 := by
    dsimp only [qIff]; simp only [qSize, hXorSz]; omega
  have hC1 := g0Star_andPrefix_contra_size hu k hk1 (.neg .bot :: Γ) (.bot :: Δ)
  have hSub := gStarSubset_size (Γ₁ := A :: .neg .bot :: Γ) (Γ₂ := .neg .bot :: A :: Γ)
    (Δ₁ := .bot :: Δ) (Δ₂ := .bot :: Δ) hSwap (fun _ h => h) dContra
  have hSeqContra : seqSize (.neg .bot :: Γ) (.bot :: Δ) = seqSize Γ Δ + 3 := by
    simp only [seqSize, qListSize, qSize]; omega
  have hSeqSub : seqSize (.neg .bot :: A :: Γ) (.bot :: Δ) = seqSize Γ Δ + 2 * k + 4 := by
    simp only [seqSize, qListSize, qSize, hASz]; omega
  have hSeqSub1 : seqSize (A :: .neg .bot :: Γ) (.bot :: Δ) = seqSize Γ Δ + 2 * k + 4 := by
    simp only [seqSize, qListSize, qSize, hASz]; omega
  rw [hSeqContra] at hC1
  rw [hSeqSub, hSeqSub1] at hSub
  have hLen1 : (A :: .neg .bot :: Γ).length + (.neg .bot :: A :: Γ).length +
      (.bot :: Δ).length + (.bot :: Δ).length + 1 = 2 * (Γ.length + Δ.length) + 7 := by
    simp only [List.length_cons]; omega
  rw [hLen1] at hSub
  set L := Γ.length + Δ.length + (10 * k + 100) + 20 with hLDef
  set S := seqSize Γ Δ + (10 * k + 100) + 20 with hSDef
  have hLPos : 1 ≤ L := by omega
  have hSPos : 1 ≤ S := by omega
  have hL2 : 2 * (Γ.length + Δ.length) + 7 ≤ 2 * L := by omega
  have hSq : (2 * (Γ.length + Δ.length) + 7) ^ 2 ≤ 4 * L ^ 2 := by
    have h0 := Nat.pow_le_pow_left hL2 2
    have hRe : (2 * L) ^ 2 = 4 * L ^ 2 := by
      simp only [Nat.pow_two]; rw [Nat.mul_assoc 2, Nat.mul_left_comm L 2, ← Nat.mul_assoc 2 2]
    rw [hRe] at h0; exact h0
  have hSubBound : 4 * (2 * (Γ.length + Δ.length) + 7) ^ 2 *
      ((seqSize Γ Δ + 2 * k + 4) + (seqSize Γ Δ + 2 * k + 4)) ≤ 32 * L ^ 2 * S := by
    have h2S : (seqSize Γ Δ + 2 * k + 4) + (seqSize Γ Δ + 2 * k + 4) ≤ 2 * S := by omega
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hSq) h2S
    have hRe : 4 * (4 * L ^ 2) * (2 * S) = 32 * L ^ 2 * S := by
      rw [← Nat.mul_assoc 4 4, Nat.mul_assoc 16, Nat.mul_left_comm (L ^ 2) 2, ← Nat.mul_assoc 16 2,
        ← Nat.mul_assoc 32]
    rw [hRe] at hm; exact hm
  have hC1Bound : (k + 1) * (seqSize Γ Δ + 3 + 3 * k + 3) ≤ (k + 1) * L ^ 2 * S := by
    have h1 : seqSize Γ Δ + 3 + 3 * k + 3 ≤ S := by omega
    have hLsq1 : 1 ≤ L ^ 2 := by simp only [Nat.pow_two]; exact Nat.mul_pos hLPos hLPos
    have h2 : (k + 1) * (seqSize Γ Δ + 3 + 3 * k + 3) ≤ (k + 1) * S := Nat.mul_le_mul_left _ h1
    have h3 : (k + 1) * S ≤ (k + 1) * L ^ 2 * S :=
      Nat.mul_le_mul_right S (Nat.le_mul_of_pos_right (k + 1) hLsq1)
    exact Nat.le_trans h2 h3
  have hConst : gStarSize dProof ≤
      gStarSize (gStarSubset hSwap (fun _ h => h) dContra) + 12 * S := by
    dsimp only [dProof, dOr, dRight, gStarSize]
    simp only [seqSize, qListSize, qSize, hASz, hXorSz, hIffSz]
    dsimp only [S, seqSize]
    omega
  have hLsq1 : 1 ≤ L ^ 2 := by simp only [Nat.pow_two]; exact Nat.mul_pos hLPos hLPos
  have h12S : 12 * S ≤ 12 * L ^ 2 * S :=
    Nat.mul_le_mul_right S (Nat.le_mul_of_pos_right 12 hLsq1)
  have hSum : (k + 1) * L ^ 2 * S + 32 * L ^ 2 * S + 12 * L ^ 2 * S ≤
      (10 * k + 100) * L ^ 2 * S := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right S (Nat.mul_le_mul_right (L ^ 2) (by omega))
  dsimp only [polyCost]
  change gStarSize dProof ≤ (10 * k + 100) * L ^ 2 * S
  exact Nat.le_trans hConst (Nat.le_trans
    (Nat.add_le_add_right (Nat.le_trans hSub (Nat.add_le_add (Nat.le_trans hC1 hC1Bound) hSubBound)) _)
    (Nat.le_trans (Nat.add_le_add_left h12S _) hSum))

/-- If an `addBvIte` gate selects between `rS1` and `rS0` that BOTH satisfy `bvSuccBit uPrev _ k`
at bit `k < Wraw`, then the `addBvIte` output also satisfies `bvSuccBit uPrev _ k`. -/
private def g0StarB_bvSuccBit_ite_same {Wprev Wraw Ws1 Ws0 : Nat} {c cTot : QCircuit}
    {cond : Nat} {s1 : Fin Ws1 → Nat} {s0 : Fin Ws0 → Nat}
    {hc : cond < c.size} {h1 : ∀ j, s1 j < c.size} {h0 : ∀ j, s0 j < c.size}
    (hExt : (addBvIte c Wraw cond s1 s0 hc h1 h0).circuit.Extends cTot)
    {b : Nat} {uPrev : BitVecQ Wprev} (huP : BitVecAtom uPrev)
    {Γ Δ : List QForm} (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (k : Nat) (hk : k < Wraw)
    (hS1 : bvSuccBit uPrev (circuitBitVec b s1) k ∈ Γ)
    (hS0 : bvSuccBit uPrev (circuitBitVec b s0) k ∈ Γ) :
    GStarBounded 0 Γ (bvSuccBit uPrev (circuitBitVec b (addBvIte c Wraw cond s1 s0 hc h1 h0).wires) k :: Δ)
      (polyCost (4000 * k + 18000) Γ Δ) := by
  let rIte := addBvIte c Wraw cond s1 s0 hc h1 h0
  let uRaw := circuitBitVec b rIte.wires
  let u1 := circuitBitVec b s1
  let u0 := circuitBitVec b s0
  let yF := QForm.fvar (b + rIte.wires ⟨k, hk⟩)
  let cF := QForm.fvar (b + cond)
  let y1 := bitAt u1 k
  let y0 := bitAt u0 k
  let targetXor := qXor (bitAt uPrev k) (andPrefix uPrev k)
  let qI := qIff yF (qIte cF y1 y0)
  have hu1 := bitVecAtom_circuitBitVec b s1
  have hu0 := bitVecAtom_circuitBitVec b s0
  have hXorQF : IsQFree targetXor = true := by
    have h1q := isQFree_bitAt huP k
    have h2q := isQFree_andPrefix huP k
    dsimp only [targetXor, qXor]
    simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1q h2q ⊢
    exact ⟨⟨⟨h1q.1, h2q.1⟩, ⟨h1q.1, h2q.1⟩⟩, ⟨⟨h1q.2, h2q.2⟩, ⟨h1q.2, h2q.2⟩⟩⟩
  have hXorSz : qSize targetXor ≤ 4 * k + 12 := by
    dsimp only [targetXor, qXor]
    simp only [qSize, qSize_bitAt huP k, qSize_andPrefix huP k]; omega
  have hIteQF : IsQFree qI = true := by
    have h1q := isQFree_bitAt hu1 k
    have h0q := isQFree_bitAt hu0 k
    have hQ : IsQFree (qIte cF y1 y0) = true := by
      dsimp only [qIte, cF, y1, y0, u1, u0]
      simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1q h0q ⊢
      exact ⟨⟨⟨trivial, h1q.1⟩, ⟨trivial, h0q.1⟩⟩, ⟨⟨trivial, h1q.2⟩, ⟨trivial, h0q.2⟩⟩⟩
    exact isQFree_qIff rfl hQ
  have hIteSz : qSize qI ≤ 25 := by
    have h1s := qSize_bitAt hu1 k
    have h0s := qSize_bitAt hu0 k
    dsimp only [qI, qIff, qIte, yF, cF, y1, y0, u1, u0]
    simp only [qSize, h1s, h0s]; decide
  have hGoalEq : qIff yF targetXor = bvSuccBit uPrev uRaw k := by
    dsimp only [bvSuccBit, targetXor, uRaw, yF]
    simp only [bitAt, hk, ↓reduceDIte, circuitBitVec]
  let dW := g0StarB_addBvIte_wire hExt (b := b) (Γ := Γ) (Δ := bvSuccBit uPrev uRaw k :: Δ) hDef ⟨k, hk⟩
  let dRule := g0StarBRuleR (k := 5) ![yF, cF, y1, y0, targetXor]
    (fun r => by
      fin_cases r
      · rfl
      · rfl
      · exact isQFree_bitAt hu1 k
      · exact isQFree_bitAt hu0 k
      · exact hXorQF)
    [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)),
     BoolForm.iff (.var 2) (.var 4), BoolForm.iff (.var 3) (.var 4)]
    (BoolForm.iff (.var 0) (.var 4)) (qI :: Γ) Δ (by decide)
    (fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ hS1
      · exact List.mem_cons_of_mem _ hS0)
    (4 * k + 12) (by omega)
    (fun r => by
      fin_cases r
      · change qSize yF ≤ 4 * k + 12; dsimp only [yF, qSize]; omega
      · change qSize cF ≤ 4 * k + 12; dsimp only [cF, qSize]; omega
      · change qSize y1 ≤ 4 * k + 12; dsimp only [y1, u1]; rw [qSize_bitAt hu1 k]; omega
      · change qSize y0 ≤ 4 * k + 12; dsimp only [y0, u0]; rw [qSize_bitAt hu0 k]; omega
      · exact hXorSz)
    (by decide) (by decide)
    ⟨(fun g hg => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> decide), by decide⟩
  have hGoalSz : qSize (bvSuccBit uPrev uRaw k) ≤ 8 * k + 29 := by
    rw [← hGoalEq]; dsimp only [qIff, yF]; simp only [qSize]; omega
  exact ((g0StarBCutPolyGen 25 hIteQF hIteSz dW
    (dRule.castRPoly (congrArg (· :: Δ) hGoalEq))).dropRPoly (Rsz := 8 * k + 29) hGoalSz).mono
    (polyCost_mono (by omega) Γ Δ)

/-- Zero-prefix `G_0^*` bridge for `compileLRNLoop`: when `d ≤ W0 - K` and all high input bits
`x[k]` (`K ≤ k < W0`) are `.bot` in `Γ`, the loop output equals `base = padWireVec Wout Fin.elim0 z`,
so `chOut.wire N` holds against any `v`. -/
def g0StarB_bitLen_zero_chain {W0 Wout Ws0 Ws1 Wbd W2 N : Nat}
    {c cTot : QCircuit} {x : Fin W0 → Nat} {z : Nat}
    {hx : ∀ j, x j < c.size} {hz : z < c.size}
    {step0Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws0}
    {step1Fn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → (∀ j, prevW j < c'.size) → CWireVec c' Ws1}
    {boundFn : ∀ (c' : QCircuit) (curW : Fin W0 → Nat),
      c.LogicExtends c' → (∀ j, curW j < c'.size) → CWireVec c' Wbd}
    {hWbd : Wbd ≤ Wout} {base : Fin Wout → Nat} {hbase : ∀ j, base j < c.size}
    (hBasePad : base = padWireVec Wout Fin.elim0 z) (K d : Nat) (hd : d ≤ W0) (hdK : d ≤ W0 - K)
    (hExt : (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d hd).circuit.Extends cTot)
    {b : Nat} {v : BitVecQ W2} (hv : BitVecAtom v) {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ) (mZ : qIff (.fvar (b + z)) .bot ∈ Γ)
    (hHi : ∀ k (hk : k < W0), K ≤ k → qIff (.fvar (b + x ⟨k, hk⟩)) .bot ∈ Γ)
    (chOut : LeChain Γ
      (circuitBitVec b (compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d hd).wires)
      v N 14000) :
    GStarBounded 0 Γ (chOut.wire N :: Δ)
      (polyCost (50000 * ((4 + W0 + Wout + N) * (4 + W0 + Wout + N))) Γ Δ) := by
  let rLoop := compileLRNLoop c x z hx hz step0Fn step1Fn boundFn hWbd base hbase d hd
  let Γ1 := bvEqList (circuitBitVec b base) (circuitBitVec b rLoop.wires) ++ Γ
  let zOutF : Nat → QForm := fun k => qIff (bitAt (circuitBitVec b rLoop.wires) k) .bot
  let Γ2 := accumList zOutF N ++ Γ1
  have sub1 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_append_right _ h
  have sub2 : ∀ a ∈ Γ, a ∈ Γ2 := fun _ h => List.mem_append_right _ (sub1 _ h)
  let dLe := ((g0StarB_leZero (bitVecAtom_circuitBitVec b rLoop.wires) hv (chOut.weaken sub2)
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk)) (Δ := Δ)).mono
    (polyCost_mono_consR _ _ Δ (chOut.wire N))).toZeroAdd
  have hZLen : (accumList zOutF N).length ≤ N := by rw [accumList_length]
  have hZSz : qListSize (accumList zOutF N) ≤ 7 * N := by
    have hq := qListSize_accumList_le zOutF 7 N (fun k _ => by
      dsimp only [zOutF, qIff]; simp only [qSize, qSize_bitAt (bitVecAtom_circuitBitVec b rLoop.wires) k]; decide)
    rw [Nat.mul_comm]; exact hq
  let dOutZ := g0StarB_seq_ctx hZLen hZSz
    (fun B dB => g0StarB_bvZero_of_bvEq_constFalse (W := Wout) z rLoop.wires b N B
      (sub1 _ mZ) (fun k hk => by rw [← hBasePad]; exact List.mem_append_left _ (mem_accumList_of_lt _ hk))
      dB) dLe
  let dAll := (g0StarB_seq_bvEq (bitVecAtom_circuitBitVec b base) (bitVecAtom_circuitBitVec b rLoop.wires)
    (fun B dB => g0StarB_compileLRNLoop_zero_prefix K d hd hdK hExt B hDef mZ hHi dB)
    dOutZ).ofZeroAdd.dropRPoly (Rsz := 1) (Nat.le_of_eq (chOut.wire_atom N (Nat.le_refl N)).2)
  refine dAll.mono (polyCost_mono ?_ Γ Δ)
  set Q := (4 + W0 + Wout + N) * (4 + W0 + Wout + N) with hQDef
  have hQ16 : 16 ≤ Q :=
    Nat.mul_le_mul (by omega : 4 ≤ 4 + W0 + Wout + N) (by omega : 4 ≤ 4 + W0 + Wout + N)
  have hD : d + 1 ≤ 4 + W0 + Wout + N := by omega
  have hWW : W0 + Wout + 1 ≤ 4 + W0 + Wout + N := by omega
  have hDQ : (d + 1) * (W0 + Wout + 1) ≤ Q := Nat.mul_le_mul hD hWW
  have h4N : 4 * (N + 1) ≤ Q :=
    Nat.mul_le_mul (by omega : 4 ≤ 4 + W0 + Wout + N) (by omega : N + 1 ≤ 4 + W0 + Wout + N)
  have h4O : 4 * Wout ≤ Q :=
    Nat.mul_le_mul (by omega : 4 ≤ 4 + W0 + Wout + N) (by omega : Wout ≤ 4 + W0 + Wout + N)
  have hR1 : (d + 1) * ((W0 + Wout + 1) * 20000) = 20000 * ((d + 1) * (W0 + Wout + 1)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm _ 20000]
  have hL1 : 20000 * ((d + 1) * (W0 + Wout + 1)) ≤ 20000 * Q := Nat.mul_le_mul_left 20000 hDQ
  have hR2 : (N + 1) * (14000 + 1460) = 15460 * (N + 1) := by
    rw [Nat.mul_comm (N + 1)]
  have hR3 : N * 3200 = 3200 * N := Nat.mul_comm N 3200
  rw [hR1, hR2, hR3]
  simp only [Nat.max_self]
  clear hQDef hD hWW hDQ dAll dOutZ dLe chOut hHi hDef mZ hExt
  omega

/-- Introduce `accumList (bvSuccBit (circuitBitVec b prevW) (circuitBitVec b rRaw.wires)) N` into
`Γ` from `bvSuccBit` specs for both `rS0` and `rS1` of `addBvIte`. -/
def g0StarB_bitLenStep_bvSuccBit {Wprev Ws0 Ws1 N : Nat} {c cTot : QCircuit}
    {prevW : Fin Wprev → Nat} {cond : Nat} {s1 : Fin Ws1 → Nat} {s0 : Fin Ws0 → Nat}
    {hc : cond < c.size} {h1 : ∀ j, s1 j < c.size} {h0 : ∀ j, s0 j < c.size}
    (hWs1 : Ws1 = Wprev + 1) (hWs0 : Ws0 = Wprev + 1)
    (hExt : (addBvIte c (Nat.max Ws0 Ws1) cond s1 s0 hc h1 h0).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hSucc1 : ∀ k < Wprev + 2, bvSuccBit (circuitBitVec b prevW) (circuitBitVec b s1) k ∈ Γ)
    (hSucc0 : ∀ k < Wprev + 2, bvSuccBit (circuitBitVec b prevW) (circuitBitVec b s0) k ∈ Γ)
    (dCont : GStarBounded 0
      (accumList (bvSuccBit (circuitBitVec b prevW)
        (circuitBitVec b (addBvIte c (Nat.max Ws0 Ws1) cond s1 s0 hc h1 h0).wires)) N ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (25000 * ((4 + Wprev + N) * (4 + Wprev + N))) Γ Δ) := by
  let rRaw := addBvIte c (Nat.max Ws0 Ws1) cond s1 s0 hc h1 h0
  let uP := circuitBitVec b prevW
  let uR := circuitBitVec b rRaw.wires
  have huP := bitVecAtom_circuitBitVec b prevW
  have huR := bitVecAtom_circuitBitVec b rRaw.wires
  have hWraw : Nat.max Ws0 Ws1 = Wprev + 1 := by rw [hWs0, hWs1]; exact Nat.max_self _
  have hQF : ∀ k, IsQFree (bvSuccBit uP uR k) = true := fun k => isQFree_bvSuccBit huP huR k
  have hSz : ∀ k < N, qSize (bvSuccBit uP uR k) ≤ 8 * N + 25 := fun k hk =>
    Nat.le_trans (qSize_bvSuccBit_le huP huR k) (by omega)
  refine (g0StarBAccumCuts (bvSuccBit uP uR) hQF (4000 * N + 18000) (8 * N + 25) BCont N hSz
    (fun k hk => by
      let Γk := accumList (bvSuccBit uP uR) k ++ Γ
      have hSub : ∀ a ∈ Γ, a ∈ Γk := fun _ h => List.mem_append_right _ h
      by_cases hkRaw : k < Nat.max Ws0 Ws1
      · have hk2 : k < Wprev + 2 := by rw [hWraw] at hkRaw; omega
        exact (g0StarB_bvSuccBit_ite_same hExt huP (fun φ hφ => hSub _ (hDef φ hφ)) k hkRaw
          (hSub _ (hSucc1 k hk2)) (hSub _ (hSucc0 k hk2))).mono (polyCost_mono (by omega) Γk Δ)
      · have hk1 : Wprev < k := by rw [hWraw] at hkRaw; omega
        have hk2 : Nat.max Ws0 Ws1 ≤ k := by omega
        exact (g0StarB_bvSuccBit_above huP k hk1 hk2 Γk Δ).mono (polyCost_mono (by omega) Γk Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  set Q := (4 + Wprev + N) * (4 + Wprev + N) with hQDef
  have hQ16 : 16 ≤ Q :=
    Nat.mul_le_mul (by omega : 4 ≤ 4 + Wprev + N) (by omega : 4 ≤ 4 + Wprev + N)
  have hNQ : N ≤ 4 + Wprev + N := by omega
  have hN2Q : N * N ≤ Q := Nat.mul_le_mul hNQ hNQ
  have h4N : 4 * N ≤ Q := Nat.mul_le_mul (by omega : 4 ≤ 4 + Wprev + N) hNQ
  have hExp : N * (4000 * N + 18000 + (8 * N + 25) + 2) = 4008 * (N * N) + 18027 * N := by
    have hC : 4000 * N + 18000 + (8 * N + 25) + 2 = 4008 * N + 18027 := by omega
    rw [hC, Nat.mul_add, Nat.mul_left_comm N 4008 N, Nat.mul_comm N 18027]
  have hL : 4008 * (N * N) ≤ 4008 * Q := Nat.mul_le_mul_left 4008 hN2Q
  rw [hExp]
  clear hQDef hNQ hN2Q dCont hSucc0 hSucc1 hDef hExt
  omega

/-- Shift-right monotonicity bridge in `G_0^*`: from `chIn : LeChain Γ x₁ x₂ N 14000` with
`chIn.wire N ∈ Γ` and `s ≤ W₁`, `s ≤ W₂`, derives `chCur.wire N` for `shiftRightWires s` of
`x₁` and `x₂`. -/
def g0StarB_le_shiftRight_chain {W₁ W₂ N : Nat}
    {x₁ : Fin W₁ → Nat} {x₂ : Fin W₂ → Nat} {z₁ z₂ : Nat}
    (b₁ b₂ s : Nat) (hN1 : Nat.max W₁ W₂ ≤ N)
    {Γ Δ : List QForm}
    (mZ₁ : qIff (.fvar (b₁ + z₁)) .bot ∈ Γ) (mZ₂ : qIff (.fvar (b₂ + z₂)) .bot ∈ Γ)
    (chIn : LeChain Γ (circuitBitVec b₁ x₁) (circuitBitVec b₂ x₂) N 14000)
    (hInTop : chIn.wire N ∈ Γ)
    (chCur : LeChain Γ (circuitBitVec b₁ (shiftRightWires s x₁ z₁))
      (circuitBitVec b₂ (shiftRightWires s x₂ z₂)) N 14000) :
    GStarBounded 0 Γ (chCur.wire N :: Δ)
      (polyCost (50000 * (4 + W₁ + W₂ + N)) Γ Δ) := by
  let u₁ := circuitBitVec b₁ x₁; let u₂ := circuitBitVec b₂ x₂
  let u₁' := circuitBitVec b₁ (shiftRightWires s x₁ z₁)
  let u₂' := circuitBitVec b₂ (shiftRightWires s x₂ z₂)
  have hu₁ := bitVecAtom_circuitBitVec b₁ x₁; have hu₂ := bitVecAtom_circuitBitVec b₂ x₂
  have hu₁' := bitVecAtom_circuitBitVec b₁ (shiftRightWires s x₁ z₁)
  have hu₂' := bitVecAtom_circuitBitVec b₂ (shiftRightWires s x₂ z₂)
  let pU : Nat → QForm := fun k => qIff (bitAt u₁' k) (bitAt u₁ (s + k))
  let pV : Nat → QForm := fun k => qIff (bitAt u₂' k) (bitAt u₂ (s + k))
  let Γ1 := accumList pU N ++ Γ
  let Γ2 := accumList pV N ++ Γ1
  have sub1 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_append_right _ h
  have sub2 : ∀ a ∈ Γ, a ∈ Γ2 := fun _ h => List.mem_append_right _ (sub1 _ h)
  let chO := (chIn.weaken sub2).extend hN1 (s + N) (Nat.le_add_left N s)
  have hOExt : chO.wire (s + N) = chIn.wire N := by
    have hm : Nat.min (s + N) N = N := Nat.min_eq_right (Nat.le_add_left N s)
    dsimp only [chO, LeChain.extend]; rw [hm]; rfl
  let dImp := g0StarB_le_shiftRight_mono hu₁ hu₂ hu₁' hu₂' chO (chCur.weaken sub2)
    (fun k hk => List.mem_append_right _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
    (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
    (Δ := chCur.wire N :: Δ)
  let dMp := ((g0StarB_mp_atom (chO.wire (s + N)) (chCur.wire N)
    (chO.wire_atom (s + N) (Nat.le_refl _)).1 (chO.wire_atom (s + N) (Nat.le_refl _)).2
    (chCur.wire_atom N (Nat.le_refl _)).1 (chCur.wire_atom N (Nat.le_refl _)).2
    (by rw [hOExt]; exact sub2 _ hInTop) dImp).mono
    (polyCost_mono_consR _ _ Δ (chCur.wire N))).toZeroAdd
  have hStepShift : ∀ {W : Nat} (x : Fin W → Nat) (z b : Nat) {Γ' Δ' : List QForm}
      (mZ : qIff (.fvar (b + z)) .bot ∈ Γ') (k : Nat),
      GStarBounded 0 Γ'
        (qIff (bitAt (circuitBitVec b (shiftRightWires s x z)) k)
          (bitAt (circuitBitVec b x) (s + k)) :: Δ') (polyCost 1400 Γ' Δ') := by
    intro W x z b Γ' Δ' mZ k
    by_cases hk : k < W
    · by_cases hsk : k + s < W
      · have hsk' : s + k < W := by omega
        have hEq : bitAt (circuitBitVec b (shiftRightWires s x z)) k =
            bitAt (circuitBitVec b x) (s + k) := by
          simp only [bitAt, hk, hsk', ↓reduceDIte, circuitBitVec, shiftRightWires, hsk]
          exact congrArg (fun p : Fin W => QForm.fvar (b + x p)) (Fin.ext (Nat.add_comm k s))
        rw [hEq]
        exact g0StarB_atom_iff_refl1400 _ (isQFree_bitAt (bitVecAtom_circuitBitVec b x) (s + k))
          (qSize_bitAt (bitVecAtom_circuitBitVec b x) (s + k))
      · have hsk' : ¬(s + k < W) := by omega
        have hL : bitAt (circuitBitVec b (shiftRightWires s x z)) k = .fvar (b + z) := by
          simp only [bitAt, hk, ↓reduceDIte, circuitBitVec, shiftRightWires, hsk]
        have hR : bitAt (circuitBitVec b x) (s + k) = .bot := by simp only [bitAt, hsk', ↓reduceDIte]
        rw [hL, hR]
        exact g0StarB_mem_poly1400 (qIff (.fvar (b + z)) .bot) mZ (by dsimp only [qIff]; simp only [qSize]; decide)
    · have hsk' : ¬(s + k < W) := by omega
      have hL : bitAt (circuitBitVec b (shiftRightWires s x z)) k = .bot := by simp only [bitAt, hk, ↓reduceDIte]
      have hR : bitAt (circuitBitVec b x) (s + k) = .bot := by simp only [bitAt, hsk', ↓reduceDIte]
      rw [hL, hR]
      exact g0StarB_bot_iff_bot1400
  have hUQF : ∀ k, IsQFree (pU k) = true := fun k =>
    isQFree_qIff (isQFree_bitAt hu₁' k) (isQFree_bitAt hu₁ (s + k))
  have hVQF : ∀ k, IsQFree (pV k) = true := fun k =>
    isQFree_qIff (isQFree_bitAt hu₂' k) (isQFree_bitAt hu₂ (s + k))
  have hUSz : ∀ k < N, qSize (pU k) ≤ 7 := fun k _ => by
    dsimp only [pU, qIff, u₁', u₁]; simp only [qSize, qSize_bitAt hu₁' k, qSize_bitAt hu₁ (s + k)]; decide
  have hVSz : ∀ k < N, qSize (pV k) ≤ 7 := fun k _ => by
    dsimp only [pV, qIff, u₂', u₂]; simp only [qSize, qSize_bitAt hu₂' k, qSize_bitAt hu₂ (s + k)]; decide
  have hVLen : (accumList pV N).length ≤ N := by rw [accumList_length]
  have hVSzL : qListSize (accumList pV N) ≤ 7 * N := by
    have hq := qListSize_accumList_le pV 7 N hVSz; rw [Nat.mul_comm]; exact hq
  have hULen : (accumList pU N).length ≤ N := by rw [accumList_length]
  have hUSzL : qListSize (accumList pU N) ≤ 7 * N := by
    have hq := qListSize_accumList_le pU 7 N hUSz; rw [Nat.mul_comm]; exact hq
  let d2 := g0StarB_seq_ctx hVLen hVSzL
    (fun B dB => g0StarBAccumCuts pV hVQF 1400 7 B N hVSz
      (fun k _ => hStepShift x₂ z₂ b₂ (List.mem_append_right _ (sub1 _ mZ₂)) k) dB) dMp
  let d1 := (g0StarB_seq_ctx hULen hUSzL
    (fun B dB => g0StarBAccumCuts pU hUQF 1400 7 B N hUSz
      (fun k _ => hStepShift x₁ z₁ b₁ (List.mem_append_right _ mZ₁) k) dB)
    d2).ofZeroAdd.dropRPoly (Rsz := 1) (Nat.le_of_eq (chCur.wire_atom N (Nat.le_refl N)).2)
  refine d1.mono (polyCost_mono ?_ Γ Δ)
  have hMax14 : Nat.max 14000 1400 = 14000 := by decide
  rw [hMax14]
  clear hOExt d1 d2 dMp dImp chO chIn chCur hInTop mZ₁ mZ₂ hStepShift hUQF hVQF hUSz hVSz hVLen hVSzL hULen hUSzL
  omega

/-- Cast both bit-vectors of a `LeChain` along pointwise `bitAt` equalities, preserving `wire` by `rfl`. -/
def LeChain.castBitAt {W₁ W₂ W₁' W₂' N PStep : Nat} {Γ : List QForm}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {u' : BitVecQ W₁'} {v' : BitVecQ W₂'}
    (ch : LeChain Γ u v N PStep)
    (hU : ∀ k, bitAt u k = bitAt u' k) (hV : ∀ k, bitAt v k = bitAt v' k) :
    LeChain Γ u' v' N PStep where
  wire := ch.wire
  wire_atom := ch.wire_atom
  base := ch.base
  step := fun k hk Γ' Δ' hSub => by
    rw [← hU k, ← hV k]
    exact ch.step k hk Γ' Δ' hSub

/-- Bitwise successor spec for the `bitLenFunc` step `.comp succFunc (fun _ => .proj 1)` in `G_0^*`. -/
def g0StarB_bitLen_succStep_spec {W0 Wout : Nat} (c' cTot : QCircuit)
    (curW : Fin W0 → Nat) (prevW : Fin Wout → Nat)
    (hcur : ∀ j, curW j < c'.size) (hprev : ∀ j, prevW j < c'.size)
    (hEx : (compileFuncCore (.comp succFunc (fun _ => .proj 1)) c'
      (ws := consBounds W0 (consBounds Wout Fin.elim0))
      (consWires curW (consWires prevW (fun i : Fin 0 => Fin.elim0 i)))
      (consWires_lt hcur (consWires_lt hprev (fun i => Fin.elim0 i)))).circuit.Extends cTot)
    {b : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (dCont : GStarBounded 0
      (accumList (bvSuccBit (circuitBitVec b prevW)
        (circuitBitVec b (compileFuncCore (.comp succFunc (fun _ => .proj 1)) c'
          (ws := consBounds W0 (consBounds Wout Fin.elim0))
          (consWires curW (consWires prevW (fun i : Fin 0 => Fin.elim0 i)))
          (consWires_lt hcur (consWires_lt hprev (fun i => Fin.elim0 i)))).wires)) (Wout + 2) ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((Wout + 1) * (45000 * ((4 + Wout) * (4 + Wout) * (4 + Wout)))) Γ Δ) :=
  g0StarB_compileSucc_spec c' cTot (fun _ : Fin 1 => prevW) (fun _ => hprev) hEx BCont hDef dCont

end PNP.S12ToG1Star
