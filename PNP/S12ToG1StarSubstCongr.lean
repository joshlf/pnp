import PNP.S12ToG1StarSubstAndQuant

/-!
# `Σ^b_1` Substitution Congruence & Quantifier Helpers in `G_1^*` (`S12ToG1StarSubstCongr`)

This module is Part 14 of the `S¹₂ → G_1^* ≡_p EF` and `T¹₂ → G_1 ≤_p G_2^*` compiler suite.
It builds the general continuation-passing substitution congruence theorem for `translateBussFormPol`
across all `Σ^b_1` formulas (`IsSigma1b φ = true`), including mixed-width bounded existential
quantifiers (`.exB`) and sharply bounded quantifiers (`.exSharp`, `.allSharp`).

## Contents

- **Section 1 (`SubstOracle` & Atomic Substitution Equivalence):**
  - `SubstOracle`: rank-`0` continuation-passing bitwise equality oracle equating each substituted
    term `compileTerm c₁' m₂ env₂ (σ i)` with `env₁ i` within polynomial budget `pσ`.
  - `SubstOracle.weaken`, `SubstOracle.lift`, `SubstOracle.ofSubstOne`, `SubstOracle.ofZeroInPlace`.
  - `g1StarB_eq_subst_equiv` and `g1StarB_le_subst_equiv`: bidirectional `G_1^*` substitution
    equivalence for atomic `=` and `≤` formulas.
  - `g1StarB_const_le_bitLen_contra`: width-mismatch contradiction for sharply bounded indices
    `y > W` under `y ≤ |s|` when `s` matches a `W`-bit vector.
- **Section 2 (Bounded Existential `.exB` Pack/Unpack & Width-Truncation Context):**
  - `g1StarB_unpackExBL` and `g1StarB_packExBR`: alpha-shifted `G_1^*` left-unpacking and
    atomic-witness right-packing for `translateBussFormPol true m env (.exB t φ)`.
  - `g1StarB_le_trunc_context`: derives a rank-`0` truncation oracle `u₂ ≈ u₁` (`W₁`-bit prefix
    of `u₂`) from `u₂ ≤ t₂` and `t₂ ≈ t₁` via `g0StarB_le_tail_zero`.
- **Section 3 (Substitution Congruence Envelopes & Bridges):**
  - `gStarB_absorbHeadL`, `g0StarB_bvEq_oracle_symm`, `g1StarB_sigma0b_pol_bridge`, and the
    constructive polynomial envelopes `contraStepPoly`, `exBWrapPoly`, and `substEquivPoly`
    consumed by `PNP.S12ToG1StarSubstEquiv`.
-/

namespace PNP.S12ToG1Star

open PNP.QuantifiedFregeG
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ## Section 1: `SubstOracle` & Atomic Substitution Equivalence -/

/-- Local helper: prepend `0 +` to a `GStarBounded` budget. -/
private def GStarBounded.toZeroAdd' {r : Nat} {Γ Δ : List QForm} {B : Nat}
    (d : GStarBounded r Γ Δ B) : GStarBounded r Γ Δ (0 + B) :=
  d.mono (by omega)

/-- Local helper: drop a leading `0 +` from a `GStarBounded` budget. -/
private def GStarBounded.ofZeroAdd' {r : Nat} {Γ Δ : List QForm} {B : Nat}
    (d : GStarBounded r Γ Δ (0 + B)) : GStarBounded r Γ Δ B :=
  d.mono (by omega)

/-- Local helper: cast the head of the LHS sequent without changing proof size. -/
def GStarBounded.castHeadL' {r : Nat} {A A' : QForm} {Γ Δ : List QForm} {B : Nat}
    (h : A = A') (d : GStarBounded r (A :: Γ) Δ B) : GStarBounded r (A' :: Γ) Δ B :=
  ⟨gStarCastL (congrArg (· :: Γ) h) d.proof, by rw [gStarSize_castL]; exact d.size_le⟩

/-- Local helper: cast the head of the RHS sequent without changing proof size. -/
def GStarBounded.castHeadR' {r : Nat} {A A' : QForm} {Γ Δ : List QForm} {B : Nat}
    (h : A = A') (d : GStarBounded r Γ (A :: Δ) B) : GStarBounded r Γ (A' :: Δ) B :=
  ⟨gStarCastR (congrArg (· :: Δ) h) d.proof, by rw [gStarSize_castR]; exact d.size_le⟩

/-- Local helper: cast `qIff .bot .bot` tautology in `G_0^*` with cost `polyCost 1450`. -/
private def g0StarB_bot_iff_bot' {Γ Δ : List QForm} :
    GStarBounded 0 Γ (qIff .bot .bot :: Δ) (polyCost 1450 Γ Δ) :=
  ((g0StarBRuleR (k := 0) Fin.elim0 (fun r => Fin.elim0 r) [] (BoolForm.iff .bot .bot)
    Γ Δ (by decide) (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun r => Fin.elim0 r)
    (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castHeadR' rfl).dropRPoly
    (Rsz := 7) (by change qSize (qIff .bot .bot) ≤ 7; dsimp only [qIff]; simp only [qSize]; decide)
    |>.mono (polyCost_mono (by decide) Γ Δ)

/-- Local helper: `G_0^*` reflexivity `qIff a a` for any atomic formula `a`. -/
private def g0StarB_qIff_refl_atom {a : QForm} (hqf : IsQFree a = true) (hsz : qSize a = 1)
    {Γ Δ : List QForm} : GStarBounded 0 Γ (qIff a a :: Δ) (polyCost 1450 Γ Δ) :=
  ((g0StarBRuleR (k := 1) ![a] (fun r => by fin_cases r; exact hqf)
    [] (BoolForm.iff (.var 0) (.var 0)) Γ Δ (by decide) (fun _ h => nomatch h)
    1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq hsz)
    (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castHeadR' rfl).dropRPoly
    (Rsz := 7) (by change qSize (qIff a a) ≤ 7; dsimp only [qIff]; simp only [qSize, hsz]; decide)
    |>.mono (polyCost_mono (by omega) Γ Δ)

/-- Local helper: derive `polyCost P₂ Γ Δ` from `polyCost_ext` when `P₁ + K ≤ P₂` and `P₁ + Q ≤ P₂`. -/
private theorem polyCost_ext_le {P₁ P₂ K Q : Nat} (Γ Δ E₁ E₂ : List QForm)
    (hLen : E₁.length + E₂.length ≤ K) (hQ : qListSize E₁ + qListSize E₂ ≤ Q)
    (hPK : P₁ + K ≤ P₂) (hPQ : P₁ + Q ≤ P₂) :
    polyCost P₁ (E₁ ++ Γ) (E₂ ++ Δ) ≤ polyCost P₂ Γ Δ :=
  Nat.le_trans (polyCost_ext Γ Δ E₁ E₂ hLen hQ hPK hPQ)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Local helper: `polyCost P Γ Δ ≤ polyCost P (A :: Γ) Δ`. -/
private theorem polyCost_mono_consL' (P : Nat) (Γ Δ : List QForm) (A : QForm) :
    polyCost P Γ Δ ≤ polyCost P (A :: Γ) Δ := by
  dsimp only [polyCost]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
    (by simp only [seqSize, qListSize]; omega)

/-- Local helper: `polyCost P Γ Δ ≤ polyCost P Γ (A :: Δ)`. -/
private theorem polyCost_mono_consR' (P : Nat) (Γ Δ : List QForm) (A : QForm) :
    polyCost P Γ Δ ≤ polyCost P Γ (A :: Δ) := by
  dsimp only [polyCost]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
    (by simp only [seqSize, qListSize]; omega)

/-- Local helper: `maxBitBound (consBounds w m) ≤ Nat.max w (maxBitBound m)`. -/
theorem maxBitBound_consBounds_le {ctx : Nat} (w : Nat) (m : Fin ctx → Nat) :
    maxBitBound (consBounds w m) ≤ Nat.max w (maxBitBound m) := by
  refine maxBitBound_le (m := consBounds w m) (fun i => ?_)
  cases i using Fin.cases with
  | zero => exact Nat.le_max_left w (maxBitBound m)
  | succ j => exact Nat.le_trans (le_maxBitBound m j) (Nat.le_max_right w (maxBitBound m))

/-- Local helper: `IsSigmaQ 1` for `translateBussFormPol true m env φ` whenever `IsSigma1b φ = true`
and every environment bit is atomic. -/
theorem isSigmaQ1_translateBussFormPol_atom {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {φ : BussForm ctx} (hφ : IsSigma1b φ = true) :
    IsSigmaQ 1 (translateBussFormPol true m env φ) = true :=
  (rank_translateBussFormPol φ m env (fun i => bitVecQFree_of_atom (hA i))).1 hφ

/-- Local helper: `qSize (translateBussFormPol pol m env φ) ≤ (formSizePoly φ).eval M` under atomic
environments and `maxBitBound m ≤ M`. -/
theorem qSize_translateBussFormPol_atom {ctx : Nat} (pol : Bool) (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    {M : Nat} (hM : maxBitBound m ≤ M) (φ : BussForm ctx) :
    qSize (translateBussFormPol pol m env φ) ≤ (formSizePoly φ).eval M := by
  have h1 := qSize_translateBussFormPol_le φ pol m env (fun i => bitVecQFree_of_atom (hA i))
  have h2 := envMaxQSize_of_atom m env hA
  have h3 := PolyBound.eval_mono (formSizePoly φ) hM
  have hm := Nat.mul_le_mul h3 h2
  rw [Nat.mul_one] at hm
  exact Nat.le_trans h1 hm

/-- Rank-`0` continuation-passing bitwise substitution oracle: for every variable `i : Fin ctx₁`
and every compilation of `σ i` over `(m₂, env₂)`, eliminates `bvEqList` against `env₁ i` in
polynomial `G_0^*` budget `pσ.eval M`. -/
structure SubstOracle {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    (m₁ : Fin ctx₁ → Nat) (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i))
    (m₂ : Fin ctx₂ → Nat) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (M : Nat) (Γ : List QForm) where
  -- Eliminate `bvEqList (compileTerm c₁' m₂ env₂ (σ i)) (env₁ i)` inside any `G_0^*` continuation
  -- whose antecedent extends `Γ` and contains the circuit definitions of `cTot₁`.
  elim : ∀ (i : Fin ctx₁) {c₁' cTot₁ : QCircuit} {b₁ : Nat}
    (_ex₁ : (compileTerm c₁' m₂ env₂ (σ i)).circuit.Extends cTot₁)
    {Γ' Δ' : List QForm} (B' : Nat),
    (∀ a ∈ Γ, a ∈ Γ') →
    (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ') →
    GStarBounded 0
      (bvEqList (circuitBitVec b₁ (compileTerm c₁' m₂ env₂ (σ i)).wires) (env₁ i) ++ Γ') Δ' B' →
    GStarBounded 0 Γ' Δ' (B' + polyCost (pσ.eval M) Γ' Δ')

/-- Weaken a `SubstOracle` to a larger context `Γ₂ ⊇ Γ₁`. -/
def SubstOracle.weaken {ctx₁ ctx₂ : Nat} {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)}
    {m₂ : Fin ctx₂ → Nat} {env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i)}
    {M : Nat} {Γ₁ Γ₂ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ₁) (hSub : ∀ a ∈ Γ₁, a ∈ Γ₂) :
    SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ₂ where
  elim := fun i {_ _ _} ex₁ {_ _} B' hSub' hDef dB =>
    o.elim i ex₁ B' (fun _ h => hSub' _ (hSub _ h)) hDef dB

/-- Monotonically raise the budget `pσ` and parameter `M` of a `SubstOracle`. -/
def SubstOracle.mono {ctx₁ ctx₂ : Nat} {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ pσ' : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)}
    {m₂ : Fin ctx₂ → Nat} {env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i)}
    {M M' : Nat} {Γ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ) (hP : pσ.eval M ≤ pσ'.eval M') :
    SubstOracle σ pσ' m₁ env₁ m₂ env₂ M' Γ where
  elim := fun i {_ _ _} ex₁ {_ _} B' hSub hDef dB =>
    (o.elim i ex₁ B' hSub hDef dB).mono (Nat.add_le_add_left (polyCost_mono hP _ _) B')

/-- Lift a `SubstOracle` along `liftSubst σ` by adjoining a new variable pair `(u₁, u₂)` equipped
with a rank-`0` oracle eliminating `bvEqList u₂ u₁` in budget `pNew.eval M'`. -/
def SubstOracle.lift {ctx₁ ctx₂ W₁ W₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ pNew : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)}
    {m₂ : Fin ctx₂ → Nat} {env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i)}
    {u₁ : BitVecQ W₁} {u₂ : BitVecQ W₂}
    (hu₁ : BitVecAtom u₁) (hu₂ : BitVecAtom u₂)
    {M M' : Nat} (hMM' : M ≤ M') (hW₁ : W₁ ≤ M') (hW₂ : W₂ ≤ M') {Γ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (hNew : ∀ {Γ' Δ' : List QForm} (B' : Nat), (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 0 (bvEqList u₂ u₁ ++ Γ') Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost (pNew.eval M') Γ' Δ')) :
    SubstOracle (liftSubst σ)
      (((pσ.add pNew).add ((PolyBound.const 20000).mul PolyBound.id)).add (PolyBound.const 20000))
      (consBounds W₁ m₁) (consBitVec u₁ env₁) (consBounds W₂ m₂) (consBitVec u₂ env₂) M' Γ where
  elim := fun i {c₁' cTot₁ b₁} ex₁ {Γ' Δ'} B' hSub hDef dB => by
    let pOut := ((pσ.add pNew).add ((PolyBound.const 20000).mul PolyBound.id)).add (PolyBound.const 20000)
    have hp1 := PolyBound.le_eval_add pσ pNew M'
    have hp2 := PolyBound.le_eval_add (pσ.add pNew) ((PolyBound.const 20000).mul PolyBound.id) M'
    have hp3 := PolyBound.le_eval_add
      ((pσ.add pNew).add ((PolyBound.const 20000).mul PolyBound.id)) (PolyBound.const 20000) M'
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at hp2
    rw [PolyBound.eval_const] at hp3
    cases i using Fin.cases with
    | zero =>
        dsimp only [liftSubst, consBounds, consBitVec, Fin.cases_zero] at ex₁ dB ⊢
        let wVar := circuitBitVec b₁ (addInputVec c₁' u₂).wires
        have hwVar : BitVecAtom wVar := bitVecAtom_circuitBitVec b₁ _
        have hmIn := mem_bvBitEq_addInputVec u₂ ex₁ hDef
        let dStep1 : ∀ {Γ'' : List QForm} (B'' : Nat), (∀ a ∈ Γ', a ∈ Γ'') →
            GStarBounded 0 (bvEqList wVar u₂ ++ Γ'') Δ' B'' →
            GStarBounded 0 Γ'' Δ' (B'' + polyCost (W₂ * 4320 + 4500) Γ'' Δ') := fun {Γ''} B'' hS dC => by
          have hSubC : ∀ a ∈ bvEqList wVar u₂ ++ Γ'', a ∈ Γ'' := fun a ha => by
            rcases List.mem_append.mp ha with h1 | h2
            · dsimp only [bvEqList, bvEqListN] at h1
              rcases mem_accumList_inv h1 with ⟨k, hk, rfl⟩
              exact hS _ (hmIn k hk)
            · exact h2
          exact (dC.subsetPoly (K := W₂) (Q := 7 * W₂) hSubC (fun _ h => h)
            (by simp only [List.length_append, bvEqList, bvEqListN, accumList_length, Nat.max_self]; omega)
            (by
              have hq := qListSize_accumList_le (bvBitEq wVar u₂) 7 W₂
                (fun k _ => Nat.le_of_eq (qSize_bvBitEq hwVar hu₂ k))
              simp only [seqSize, qListSize_append, bvEqList, bvEqListN, Nat.max_self]
              rw [Nat.mul_comm] at hq; omega)).mono
            (Nat.add_le_add_left (polyCost_mono (by omega) Γ'' Δ') B'')
        let dAll := g0StarB_chain_bvEq hwVar hu₂ hu₁ dStep1
          (fun {Γ''} B'' hS dC => hNew B'' (fun _ h => hS _ (hSub _ h)) dC) dB
        refine dAll.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ') B')
        have hM12 : Nat.max W₂ W₁ ≤ M' := Nat.max_le.mpr ⟨hW₂, hW₁⟩
        have hM22 : Nat.max W₂ W₂ = W₂ := Nat.max_self W₂
        rw [hM22]
        have hM21 : Nat.max W₂ W₁ * 4320 = 4320 * Nat.max W₂ W₁ := Nat.mul_comm _ _
        have hW2C : W₂ * 4320 = 4320 * W₂ := Nat.mul_comm _ _
        rw [hM21, hW2C]
        have hP : pσ.eval M' + pNew.eval M' + (20000 + 1) * (M' + 1) + (20000 + 1) ≤
            (((pσ.add pNew).add ((PolyBound.const 20000).mul PolyBound.id)).add
              (PolyBound.const 20000)).eval M' :=
          Nat.le_trans (Nat.add_le_add_right (Nat.le_trans (Nat.add_le_add_right hp1 _) hp2) _) hp3
        refine Nat.le_trans ?_ hP
        clear hP hp1 hp2 hp3 pOut dAll dStep1 hmIn hwVar wVar dB hDef hSub ex₁ hNew o
        omega
    | succ j =>
        dsimp only [liftSubst, consBounds, consBitVec, Fin.cases_succ] at ex₁ dB ⊢
        have hRen := compileTerm_rename Fin.succ (consBounds W₂ m₂) (consBitVec u₂ env₂) (σ j) c₁'
        have hW : termWidth (consBounds W₂ m₂) ((σ j).rename Fin.succ) = termWidth m₂ (σ j) := by
          exact termWidth_rename Fin.succ (consBounds W₂ m₂) (σ j)
        have ex₁' : (compileTerm c₁' m₂ env₂ (σ j)).circuit.Extends cTot₁ := by
          rwa [hRen.1] at ex₁
        have hBvEq : bvEqList (circuitBitVec b₁ (compileTerm c₁' (consBounds W₂ m₂)
            (consBitVec u₂ env₂) ((σ j).rename Fin.succ)).wires) (env₁ j) =
            bvEqList (circuitBitVec b₁ (compileTerm c₁' m₂ env₂ (σ j)).wires) (env₁ j) := by
          dsimp only [bvEqList, bvEqListN]
          have hFn : bvBitEq (circuitBitVec b₁ (compileTerm c₁' (consBounds W₂ m₂)
              (consBitVec u₂ env₂) ((σ j).rename Fin.succ)).wires) (env₁ j) =
              bvBitEq (circuitBitVec b₁ (compileTerm c₁' m₂ env₂ (σ j)).wires) (env₁ j) := by
            funext k
            dsimp only [bvBitEq, bitAt, circuitBitVec]
            by_cases hk : k < termWidth m₂ (σ j)
            · have hk1 : k < termWidth (consBounds W₂ m₂) ((σ j).rename Fin.succ) := by rwa [hW]
              simp only [hk, hk1, ↓reduceDIte]
              exact congrArg (fun w => qIff (.fvar (b₁ + w)) _) (hRen.2 k hk1 hk)
            · have hk1 : ¬ k < termWidth (consBounds W₂ m₂) ((σ j).rename Fin.succ) := by rwa [hW]
              simp only [hk, hk1, ↓reduceDIte]
          rw [hFn, hW]
        have dB' : GStarBounded 0
            (bvEqList (circuitBitVec b₁ (compileTerm c₁' m₂ env₂ (σ j)).wires) (env₁ j) ++ Γ') Δ' B' :=
          hBvEq ▸ dB
        exact (o.elim j ex₁' B' hSub hDef dB').mono
          (Nat.add_le_add_left (polyCost_mono (by
            have hm := PolyBound.eval_mono pσ hMM'; omega) Γ' Δ') B')

/-- Construct a `SubstOracle` for `substOne u` matching `0 ↦ v₀` and `j.succ ↦ env j` from a single
rank-`0` oracle equating `compileTerm c₁' m env u` with `v₀`. -/
def SubstOracle.ofSubstOne {ctx W₀ : Nat} {m : Fin ctx → Nat}
    {env : ∀ i : Fin ctx, BitVecQ (m i)} (hA : ∀ i, BitVecAtom (env i))
    {u : PV1Term false ctx} {v₀ : BitVecQ W₀} {p₀ : PolyBound} {M : Nat}
    (hM : maxBitBound m ≤ M) {Γ : List QForm}
    (h0 : ∀ {c₁' cTot₁ : QCircuit} {b₁ : Nat}
      (_ex₁ : (compileTerm c₁' m env u).circuit.Extends cTot₁)
      {Γ' Δ' : List QForm} (B' : Nat),
      (∀ a ∈ Γ, a ∈ Γ') → (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec b₁ (compileTerm c₁' m env u).wires) v₀ ++ Γ') Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost (p₀.eval M) Γ' Δ')) :
    SubstOracle (substOne u)
      ((p₀.add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64))
      (consBounds W₀ m) (consBitVec v₀ env) m env M Γ where
  elim := fun i {c₁' cTot₁ b₁} ex₁ {Γ' Δ'} B' hSub hDef dB => by
    have hp1 := PolyBound.le_eval_add p₀ ((PolyBound.const 16).mul PolyBound.id) M
    have hp2 := PolyBound.le_eval_add (p₀.add ((PolyBound.const 16).mul PolyBound.id))
      (PolyBound.const 64) M
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at hp1
    rw [PolyBound.eval_const] at hp2
    cases i using Fin.cases with
    | zero =>
        dsimp only [substOne, consBounds, consBitVec, Fin.cases_zero] at ex₁ dB ⊢
        exact (h0 ex₁ B' hSub hDef dB).mono (Nat.add_le_add_left (polyCost_mono (by omega) Γ' Δ') B')
    | succ j =>
        dsimp only [substOne, consBounds, consBitVec, Fin.cases_succ] at ex₁ dB ⊢
        let wVar := circuitBitVec b₁ (addInputVec c₁' (env j)).wires
        have hwVar : BitVecAtom wVar := bitVecAtom_circuitBitVec b₁ _
        have hmIn := mem_bvBitEq_addInputVec (env j) ex₁ hDef
        have hSelf : Nat.max (m j) (m j) = m j := Nat.max_self (m j)
        have hSubC : ∀ a ∈ bvEqList wVar (env j) ++ Γ', a ∈ Γ' := fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · dsimp only [bvEqList, bvEqListN] at h1
            rcases mem_accumList_inv h1 with ⟨k, hk, rfl⟩
            exact hmIn k hk
          · exact h2
        have hmj : m j ≤ M := Nat.le_trans (le_maxBitBound m j) hM
        exact (dB.subsetPoly (K := m j) (Q := 7 * m j) hSubC (fun _ h => h)
          (by simp only [List.length_append, bvEqList, bvEqListN, accumList_length, hSelf]; omega)
          (by
            have hq := qListSize_accumList_le (bvBitEq wVar (env j)) 7 (m j)
              (fun k _ => Nat.le_of_eq (qSize_bvBitEq hwVar (hA j) k))
            simp only [seqSize, qListSize_append, bvEqList, bvEqListN, hSelf]
            rw [Nat.mul_comm] at hq; omega)).mono
          (Nat.add_le_add_left (polyCost_mono (by omega) Γ' Δ') B')

/-- Construct a `SubstOracle` for `substZeroInPlace u` (`0 ↦ u`, `j.succ ↦ .var j.succ`) matching
`(consBounds W₁ m, consBitVec v₁ env)` against `(consBounds W₂ m, consBitVec v₂ env)`. -/
def SubstOracle.ofZeroInPlace {ctx W₁ W₂ : Nat} {m : Fin ctx → Nat}
    {env : ∀ i : Fin ctx, BitVecQ (m i)} (hA : ∀ i, BitVecAtom (env i))
    {u : PV1Term false (ctx + 1)} {v₁ : BitVecQ W₁} {v₂ : BitVecQ W₂}
    {p₀ : PolyBound} {M : Nat} (hM : maxBitBound m ≤ M) {Γ : List QForm}
    (h0 : ∀ {c₁' cTot₁ : QCircuit} {b₁ : Nat}
      (_ex₁ : (compileTerm c₁' (consBounds W₂ m) (consBitVec v₂ env) u).circuit.Extends cTot₁)
      {Γ' Δ' : List QForm} (B' : Nat),
      (∀ a ∈ Γ, a ∈ Γ') → (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec b₁
          (compileTerm c₁' (consBounds W₂ m) (consBitVec v₂ env) u).wires) v₁ ++ Γ') Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost (p₀.eval M) Γ' Δ')) :
    SubstOracle (substZeroInPlace u)
      ((p₀.add ((PolyBound.const 16).mul PolyBound.id)).add (PolyBound.const 64))
      (consBounds W₁ m) (consBitVec v₁ env)
      (consBounds W₂ m) (consBitVec v₂ env) M Γ where
  elim := fun i {c₁' cTot₁ b₁} ex₁ {Γ' Δ'} B' hSub hDef dB => by
    have hp1 := PolyBound.le_eval_add p₀ ((PolyBound.const 16).mul PolyBound.id) M
    have hp2 := PolyBound.le_eval_add (p₀.add ((PolyBound.const 16).mul PolyBound.id))
      (PolyBound.const 64) M
    rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_id] at hp1
    rw [PolyBound.eval_const] at hp2
    cases i using Fin.cases with
    | zero =>
        dsimp only [substZeroInPlace, consBounds, consBitVec, Fin.cases_zero] at ex₁ dB ⊢
        exact (h0 ex₁ B' hSub hDef dB).mono (Nat.add_le_add_left (polyCost_mono (by omega) Γ' Δ') B')
    | succ j =>
        dsimp only [substZeroInPlace, consBounds, consBitVec, Fin.cases_succ] at ex₁ dB ⊢
        let wVar := circuitBitVec b₁ (addInputVec c₁' (env j)).wires
        have hwVar : BitVecAtom wVar := bitVecAtom_circuitBitVec b₁ _
        have hmIn := mem_bvBitEq_addInputVec (env j) ex₁ hDef
        have hSelf : Nat.max (m j) (m j) = m j := Nat.max_self (m j)
        have hSubC : ∀ a ∈ bvEqList wVar (env j) ++ Γ', a ∈ Γ' := fun a ha => by
          rcases List.mem_append.mp ha with h1 | h2
          · dsimp only [bvEqList, bvEqListN] at h1
            rcases mem_accumList_inv h1 with ⟨k, hk, rfl⟩
            exact hmIn k hk
          · exact h2
        have hmj : m j ≤ M := Nat.le_trans (le_maxBitBound m j) hM
        exact (dB.subsetPoly (K := m j) (Q := 7 * m j) hSubC (fun _ h => h)
          (by simp only [List.length_append, bvEqList, bvEqListN, accumList_length, hSelf]; omega)
          (by
            have hq := qListSize_accumList_le (bvBitEq wVar (env j)) 7 (m j)
              (fun k _ => Nat.le_of_eq (qSize_bvBitEq hwVar (hA j) k))
            simp only [seqSize, qListSize_append, bvEqList, bvEqListN, hSelf]
            rw [Nat.mul_comm] at hq; omega)).mono
          (Nat.add_le_add_left (polyCost_mono (by omega) Γ' Δ') B')

/-- Shared inner body `PolyBound` for atomic `=` and `≤` substitution equivalence. -/
private def substAtomBodyPoly {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (pσ : PolyBound) (t₁ t₂ : PV1Term false ctx₁) : PolyBound :=
  let s₁ := termSubstPoly σ pσ t₁
  let s₂ := termSubstPoly σ pσ t₂
  let wSum := (((termBitPoly t₁).add (termBitPoly t₂)).add
    (termBitPoly (t₁.subst σ))).add (termBitPoly (t₂.subst σ))
  ((s₁.add s₂).add ((PolyBound.const 60000).mul wSum)).add (PolyBound.const 80000)

/-- Lower bound for `substAtomBodyPoly`. -/
private theorem substAtomBodyPoly_ge {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (pσ : PolyBound) (t₁ t₂ : PV1Term false ctx₁) (M : Nat) :
    (termSubstPoly σ pσ t₁).eval M + (termSubstPoly σ pσ t₂).eval M +
      60000 * ((((termBitPoly t₁).add (termBitPoly t₂)).add
        (termBitPoly (t₁.subst σ))).add (termBitPoly (t₂.subst σ))).eval M + 80000 ≤
      (substAtomBodyPoly σ pσ t₁ t₂).eval M := by
  let s₁ := termSubstPoly σ pσ t₁
  let s₂ := termSubstPoly σ pσ t₂
  let wSum := (((termBitPoly t₁).add (termBitPoly t₂)).add
    (termBitPoly (t₁.subst σ))).add (termBitPoly (t₂.subst σ))
  have h1 := PolyBound.le_eval_add s₁ s₂ M
  have h2 := PolyBound.le_eval_add (s₁.add s₂) ((PolyBound.const 60000).mul wSum) M
  have h3 := PolyBound.le_eval_add ((s₁.add s₂).add ((PolyBound.const 60000).mul wSum))
    (PolyBound.const 80000) M
  rw [PolyBound.eval_mul, PolyBound.eval_const] at h2
  rw [PolyBound.eval_const] at h3
  change s₁.eval M + s₂.eval M + 60000 * wSum.eval M + 80000 ≤
    (((s₁.add s₂).add ((PolyBound.const 60000).mul wSum)).add (PolyBound.const 80000)).eval M
  omega

/-- Polynomial budget for bidirectional atomic equality substitution equivalence. -/
def eqSubstEquivPoly {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    (t₁ t₂ : PV1Term false ctx₁) : PolyBound :=
  let body := substAtomBodyPoly σ pσ t₁ t₂
  let fwd := ((proveEqPoly body t₁ t₂).add
    ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ)))).add (PolyBound.const 200)
  let bwd := ((proveEqPoly body (t₁.subst σ) (t₂.subst σ)).add
    ((PolyBound.const 30).mul (atomDualPoly t₁ t₂))).add (PolyBound.const 200)
  fwd.add bwd

/-- Clean scaled `polyCost` arithmetic envelope for `g1StarB_unpackSigmaL_auto` /
`g1StarB_elimCircuitDef_auto`. -/
private theorem unpack_polyCost_arith (cs ml cpb ql M P : Nat) (pDual : PolyBound)
    (h1 : cpb ≤ pDual.eval M) (h2 : ml ≤ 1) (h3 : ql ≤ cs * (2 * ml + 9))
    (h4 : cs ≤ pDual.eval M) (Γ Δ E : List QForm) (headL wOut : QForm)
    (hELen : E.length = cs) (hEQ : qListSize E ≤ ql) (hW : qSize wOut = 1) :
    polyCost P (wOut :: (E ++ Γ)) Δ + polyCost cpb Γ Δ ≤
      polyCost (P + 30 * pDual.eval M + 10) (headL :: Γ) Δ := by
  have hml1 : 2 * ml + 9 ≤ 11 := by omega
  have hQle : qListSize E ≤ 11 * pDual.eval M := by
    have hmul : cs * (2 * ml + 9) ≤ pDual.eval M * 11 := Nat.mul_le_mul h4 hml1
    rw [Nat.mul_comm (pDual.eval M) 11] at hmul; omega
  let Ptot := P + 30 * pDual.eval M + 10
  have hA1 : polyCost P (wOut :: (E ++ Γ)) Δ ≤
      P * (Γ.length + Δ.length + Ptot + 20) ^ 2 * (seqSize Γ Δ + Ptot + 20) := by
    simpa only [List.cons_append, List.nil_append] using
      polyCost_ext (P₁ := P) (P₂ := Ptot) (K := cs + 1) (Q := 11 * pDual.eval M + 1)
        Γ Δ (wOut :: E) []
        (by simp only [List.length_cons, List.length_nil, hELen]; omega)
        (by simp only [qListSize, hW]; omega)
        (by dsimp only [Ptot]; omega) (by dsimp only [Ptot]; omega)
  have hA2 : polyCost cpb Γ Δ ≤
      cpb * (Γ.length + Δ.length + Ptot + 20) ^ 2 * (seqSize Γ Δ + Ptot + 20) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left cpb (Nat.pow_le_pow_left (by dsimp only [Ptot]; omega) 2))
      (by dsimp only [Ptot]; omega)
  have hSum : (P + cpb) * (Γ.length + Δ.length + Ptot + 20) ^ 2 * (seqSize Γ Δ + Ptot + 20) ≤
      polyCost Ptot Γ Δ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [Ptot]; omega))
  rw [Nat.add_mul, Nat.add_mul] at hSum
  exact Nat.le_trans (Nat.le_trans (Nat.add_le_add hA1 hA2) hSum)
    (polyCost_mono_consL' Ptot Γ Δ headL)

/-- Clean scaled `polyCost` arithmetic envelope for `g1StarB_elimCircuitDef_auto`. -/
private theorem elimCircuit_polyCost_arith (cs ml cpb ql M P : Nat) (pDual : PolyBound)
    (h1 : cpb ≤ pDual.eval M) (h2 : ml ≤ 1) (h3 : ql ≤ cs * (2 * ml + 9))
    (h4 : cs ≤ pDual.eval M) (Γ Δ E : List QForm)
    (hELen : E.length = cs) (hEQ : qListSize E ≤ ql) :
    polyCost P (E ++ Γ) Δ + polyCost cpb Γ Δ ≤
      polyCost (P + 30 * pDual.eval M + 10) Γ Δ := by
  have hml1 : 2 * ml + 9 ≤ 11 := by omega
  have hQle : qListSize E ≤ 11 * pDual.eval M := by
    have hmul : cs * (2 * ml + 9) ≤ pDual.eval M * 11 := Nat.mul_le_mul h4 hml1
    rw [Nat.mul_comm (pDual.eval M) 11] at hmul; omega
  let Ptot := P + 30 * pDual.eval M + 10
  have hA1 : polyCost P (E ++ Γ) Δ ≤
      P * (Γ.length + Δ.length + Ptot + 20) ^ 2 * (seqSize Γ Δ + Ptot + 20) := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := P) (P₂ := Ptot) (K := cs) (Q := 11 * pDual.eval M)
        Γ Δ E [] (by simp only [List.length_nil, hELen]; omega)
        (by simp only [qListSize]; omega)
        (by dsimp only [Ptot]; omega) (by dsimp only [Ptot]; omega)
  have hA2 : polyCost cpb Γ Δ ≤
      cpb * (Γ.length + Δ.length + Ptot + 20) ^ 2 * (seqSize Γ Δ + Ptot + 20) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left cpb (Nat.pow_le_pow_left (by dsimp only [Ptot]; omega) 2))
      (by dsimp only [Ptot]; omega)
  have hSum : (P + cpb) * (Γ.length + Δ.length + Ptot + 20) ^ 2 * (seqSize Γ Δ + Ptot + 20) ≤
      polyCost Ptot Γ Δ :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by dsimp only [Ptot]; omega))
  rw [Nat.add_mul, Nat.add_mul] at hSum
  exact Nat.le_trans (Nat.add_le_add hA1 hA2) hSum

/-- Helper: compose a `SubstOracle` with `g0StarB_compileTerm_subst_bvEq` (forward `t[σ] ≈ t`)
and its symmetric reversal (`t ≈ t[σ]`). -/
def g0StarB_subst_term_bvEq {ctx₁ ctx₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound} (t : PV1Term false ctx₁)
    {c₁ c₂ cTot₁ cTot₂ : QCircuit} {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (e₁ : (compileTerm c₁ m₂ env₂ (t.subst σ)).circuit.Extends cTot₁)
    (e₂ : (compileTerm c₂ m₁ env₁ t).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b₁ (compileTerm c₁ m₂ env₂ (t.subst σ)).wires)
        (circuitBitVec b₂ (compileTerm c₂ m₁ env₁ t).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((termSubstPoly σ pσ t).eval M) Γ Δ) :=
  g0StarB_compileTerm_subst_bvEq σ pσ t env₁ env₂ hA₁ hA₂ M hM₁ hM₂ e₁ e₂ BCont hDef₁ hDef₂
    (fun i _ ex₁ {_} B' hSub dB =>
      o.elim i ex₁ B' hSub (fun φ hφ => hSub _ (hDef₁ φ hφ)) dB)
    dCont

/-- Helper: symmetric form of `g0StarB_subst_term_bvEq` (`t ≈ t[σ]`) with explicit linear budget. -/
def g0StarB_subst_term_bvEq_rev {ctx₁ ctx₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound} (t : PV1Term false ctx₁)
    {c₁ c₂ cTot₁ cTot₂ : QCircuit} {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (e₁ : (compileTerm c₁ m₂ env₂ (t.subst σ)).circuit.Extends cTot₁)
    (e₂ : (compileTerm c₂ m₁ env₁ t).circuit.Extends cTot₂)
    {b₁ b₂ : Nat} {Γ Δ : List QForm} (BCont : Nat)
    (hDef₁ : ∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ)
    (hDef₂ : ∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ)
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ)
    (dCont : GStarBounded 0
      (bvEqList (circuitBitVec b₂ (compileTerm c₂ m₁ env₁ t).wires)
        (circuitBitVec b₁ (compileTerm c₁ m₂ env₂ (t.subst σ)).wires) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((termSubstPoly σ pσ t).eval M +
        4500 * ((termBitPoly t).eval M + (termBitPoly (t.subst σ)).eval M) + 4500) Γ Δ) := by
  let w₁ := circuitBitVec b₁ (compileTerm c₁ m₂ env₂ (t.subst σ)).wires
  let w₂ := circuitBitVec b₂ (compileTerm c₂ m₁ env₁ t).wires
  have hw₁ : BitVecAtom w₁ := bitVecAtom_circuitBitVec b₁ _
  have hw₂ : BitVecAtom w₂ := bitVecAtom_circuitBitVec b₂ _
  let dAll := g0StarB_subst_term_bvEq t env₁ env₂ hA₁ hA₂ hM₁ hM₂ e₁ e₂ _ hDef₁ hDef₂ o
    (g0StarB_bvEq_symm hw₁ hw₂ (bvEqList w₁ w₂ ++ Γ) Δ
      (BCont + polyCost 32 (bvEqList w₂ w₁ ++ (bvEqList w₁ w₂ ++ Γ)) Δ)
      (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
      (dCont.subsetPoly (K := 0) (Q := 0) (fun a ha => by
        rcases List.mem_append.mp ha with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_append_right _ h2))
        (fun _ h => h)
        (by simp only [List.length_append, w₁, w₂]; omega)
        (by simp only [seqSize, qListSize_append, w₁, w₂]; omega)))
  refine dAll.mono ?_
  have hW1 : termWidth m₁ t ≤ (termBitPoly t).eval M :=
    Nat.le_trans (termWidth_le_poly m₁ t) ((termBitPoly t).eval_mono hM₁)
  have hW2 : termWidth m₂ (t.subst σ) ≤ (termBitPoly (t.subst σ)).eval M :=
    Nat.le_trans (termWidth_le_poly m₂ (t.subst σ)) ((termBitPoly (t.subst σ)).eval_mono hM₂)
  let Wsum := (termBitPoly t).eval M + (termBitPoly (t.subst σ)).eval M
  have hMax12 : Nat.max (termWidth m₁ t) (termWidth m₂ (t.subst σ)) ≤ Wsum :=
    Nat.max_le.mpr ⟨by dsimp only [Wsum]; omega, by dsimp only [Wsum]; omega⟩
  have hMax21 : Nat.max (termWidth m₂ (t.subst σ)) (termWidth m₁ t) ≤ Wsum :=
    Nat.max_le.mpr ⟨by dsimp only [Wsum]; omega, by dsimp only [Wsum]; omega⟩
  have hQ1 : qListSize (bvEqList w₁ w₂) ≤ 7 * Wsum := by
    have hq := qListSize_accumList_le (bvBitEq w₁ w₂) 7
      (Nat.max (termWidth m₂ (t.subst σ)) (termWidth m₁ t))
      (fun k _ => Nat.le_of_eq (qSize_bvBitEq hw₁ hw₂ k))
    rw [Nat.mul_comm] at hq
    change qListSize (accumList (bvBitEq w₁ w₂)
      (Nat.max (termWidth m₂ (t.subst σ)) (termWidth m₁ t))) ≤ 7 * Wsum
    exact Nat.le_trans hq (Nat.mul_le_mul_left 7 hMax21)
  have hQ2 : qListSize (bvEqList w₂ w₁) ≤ 7 * Wsum := by
    have hq := qListSize_accumList_le (bvBitEq w₂ w₁) 7
      (Nat.max (termWidth m₁ t) (termWidth m₂ (t.subst σ)))
      (fun k _ => Nat.le_of_eq (qSize_bvBitEq hw₂ hw₁ k))
    rw [Nat.mul_comm] at hq
    change qListSize (accumList (bvBitEq w₂ w₁)
      (Nat.max (termWidth m₁ t) (termWidth m₂ (t.subst σ)))) ≤ 7 * Wsum
    exact Nat.le_trans hq (Nat.mul_le_mul_left 7 hMax12)
  have hE1 : polyCost 32 (bvEqList w₂ w₁ ++ (bvEqList w₁ w₂ ++ Γ)) Δ ≤
      polyCost (32 + 16 * Wsum) Γ Δ := by
    have hAssoc : bvEqList w₂ w₁ ++ (bvEqList w₁ w₂ ++ Γ) =
        (bvEqList w₂ w₁ ++ bvEqList w₁ w₂) ++ Γ := (List.append_assoc _ _ _).symm
    rw [hAssoc]
    simpa only [List.nil_append] using
      polyCost_ext_le (P₁ := 32) (P₂ := 32 + 16 * Wsum) (K := 2 * Wsum) (Q := 14 * Wsum)
        Γ Δ (bvEqList w₂ w₁ ++ bvEqList w₁ w₂) []
        (by simp only [List.length_append, List.length_nil, bvEqList, bvEqListN, accumList_length]; omega)
        (by simp only [qListSize_append, qListSize]; omega)
        (by omega) (by omega)
  have hE2 : polyCost (Nat.max (termWidth m₂ (t.subst σ)) (termWidth m₁ t) * 1409 + 1401)
      (bvEqList w₁ w₂ ++ Γ) Δ ≤
      polyCost (1420 * Wsum + 1401) Γ Δ := by
    have hMul : Nat.max (termWidth m₂ (t.subst σ)) (termWidth m₁ t) * 1409 ≤ 1409 * Wsum := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left 1409 hMax21
    simpa only [List.nil_append] using
      polyCost_ext_le (P₁ := Nat.max (termWidth m₂ (t.subst σ)) (termWidth m₁ t) * 1409 + 1401)
        (P₂ := 1420 * Wsum + 1401) (K := Wsum) (Q := 7 * Wsum)
        Γ Δ (bvEqList w₁ w₂) []
        (by simp only [List.length_nil, bvEqList, bvEqListN, accumList_length]; omega)
        (by simp only [qListSize]; omega)
        (by
          have h1 : Nat.max (termWidth m₂ (t.subst σ)) (termWidth m₁ t) * 1409 + 1401 + Wsum ≤
              1409 * Wsum + 1401 + Wsum :=
            Nat.add_le_add_right (Nat.add_le_add_right hMul 1401) Wsum
          have h2 : 1409 * Wsum + 1401 + Wsum = (1409 + 1) * Wsum + 1401 := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_right_comm]
          exact Nat.le_trans h1 (h2 ▸ Nat.add_le_add_right (Nat.mul_le_mul_right Wsum (by decide)) 1401))
        (by
          have h1 : Nat.max (termWidth m₂ (t.subst σ)) (termWidth m₁ t) * 1409 + 1401 + 7 * Wsum ≤
              1409 * Wsum + 1401 + 7 * Wsum :=
            Nat.add_le_add_right (Nat.add_le_add_right hMul 1401) (7 * Wsum)
          have h2 : 1409 * Wsum + 1401 + 7 * Wsum = (1409 + 7) * Wsum + 1401 := by
            rw [Nat.add_mul, Nat.add_right_comm]
          exact Nat.le_trans h1 (h2 ▸ Nat.add_le_add_right (Nat.mul_le_mul_right Wsum (by decide)) 1401))
  have hSum1 := polyCost_add_self (P₁ := 32 + 16 * Wsum) (P₂ := 1420 * Wsum + 1401) Γ Δ
  have hSum2 := polyCost_add_self (P₁ := (32 + 16 * Wsum) + (1420 * Wsum + 1401))
    (P₂ := (termSubstPoly σ pσ t).eval M) Γ Δ
  have hFin : polyCost (32 + 16 * Wsum) Γ Δ + polyCost (1420 * Wsum + 1401) Γ Δ +
      polyCost ((termSubstPoly σ pσ t).eval M) Γ Δ ≤
      polyCost ((termSubstPoly σ pσ t).eval M + 4500 * Wsum + 4500) Γ Δ :=
    Nat.le_trans (Nat.add_le_add_right hSum1 _)
      (Nat.le_trans hSum2 (polyCost_mono (by
        clear dAll dCont hDef₁ hDef₂ o e₁ e₂ hSum1 hSum2 hE1 hE2 hQ1 hQ2
        omega) Γ Δ))
  have hComb : polyCost 32 (bvEqList w₂ w₁ ++ (bvEqList w₁ w₂ ++ Γ)) Δ +
      polyCost (Nat.max (termWidth m₂ (t.subst σ)) (termWidth m₁ t) * 1409 + 1401)
        (bvEqList w₁ w₂ ++ Γ) Δ +
      polyCost ((termSubstPoly σ pσ t).eval M) Γ Δ ≤
      polyCost ((termSubstPoly σ pσ t).eval M + 4500 * Wsum + 4500) Γ Δ :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hE1 hE2) _) hFin
  dsimp only [Wsum] at hComb
  clear dAll dCont hDef₁ hDef₂ o e₁ e₂ hSum1 hSum2 hE1 hE2 hQ1 hQ2 hFin
  omega

/-- Forward direction of `g1StarB_eq_subst_equiv` (`t₁[σ] = t₂[σ] ⊢ t₁ = t₂`). -/
private def g1StarB_eq_subst_fwd {ctx₁ ctx₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t₁ t₂ : PV1Term false ctx₁) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ) :
    GStarBounded 1 (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)) :: Γ)
      (translateBussFormPol true m₁ env₁ (.eq t₁ t₂) :: Δ)
      (polyCost ((eqSubstEquivPoly σ pσ t₁ t₂).eval M)
        (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)) :: Γ)
        (translateBussFormPol true m₁ env₁ (.eq t₁ t₂) :: Δ)) := by
  let s₁ := termSubstPoly σ pσ t₁
  let s₂ := termSubstPoly σ pσ t₂
  let wSum := (((termBitPoly t₁).add (termBitPoly t₂)).add
    (termBitPoly (t₁.subst σ))).add (termBitPoly (t₂.subst σ))
  let body := substAtomBodyPoly σ pσ t₁ t₂
  have hW1 : termWidth m₁ t₁ ≤ (termBitPoly t₁).eval M :=
    Nat.le_trans (termWidth_le_poly m₁ t₁) ((termBitPoly t₁).eval_mono hM₁)
  have hW2 : termWidth m₁ t₂ ≤ (termBitPoly t₂).eval M :=
    Nat.le_trans (termWidth_le_poly m₁ t₂) ((termBitPoly t₂).eval_mono hM₁)
  have hW1s : termWidth m₂ (t₁.subst σ) ≤ (termBitPoly (t₁.subst σ)).eval M :=
    Nat.le_trans (termWidth_le_poly m₂ (t₁.subst σ)) ((termBitPoly (t₁.subst σ)).eval_mono hM₂)
  have hW2s : termWidth m₂ (t₂.subst σ) ≤ (termBitPoly (t₂.subst σ)).eval M :=
    Nat.le_trans (termWidth_le_poly m₂ (t₂.subst σ)) ((termBitPoly (t₂.subst σ)).eval_mono hM₂)
  have hwSum : (termBitPoly t₁).eval M + (termBitPoly t₂).eval M +
      (termBitPoly (t₁.subst σ)).eval M + (termBitPoly (t₂.subst σ)).eval M ≤ wSum.eval M := by
    have h1 := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
    have h2 := PolyBound.le_eval_add ((termBitPoly t₁).add (termBitPoly t₂)) (termBitPoly (t₁.subst σ)) M
    have h3 := PolyBound.le_eval_add
      (((termBitPoly t₁).add (termBitPoly t₂)).add (termBitPoly (t₁.subst σ)))
      (termBitPoly (t₂.subst σ)) M
    dsimp only [wSum]; omega
  have hBody : s₁.eval M + s₂.eval M + 60000 * wSum.eval M + 80000 ≤ body.eval M :=
    substAtomBodyPoly_ge σ pσ t₁ t₂ M
  have hFwdLe : (proveEqPoly body t₁ t₂).eval M +
      30 * (atomDualPoly (t₁.subst σ) (t₂.subst σ)).eval M + 10 ≤
      (eqSubstEquivPoly σ pσ t₁ t₂).eval M := by
    have h1 := PolyBound.le_eval_add (proveEqPoly body t₁ t₂)
      ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ))) M
    have h2 := PolyBound.le_eval_add
      ((proveEqPoly body t₁ t₂).add ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ))))
      (PolyBound.const 200) M
    have h3 := PolyBound.le_eval_add
      (((proveEqPoly body t₁ t₂).add ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ)))).add
        (PolyBound.const 200))
      (((proveEqPoly body (t₁.subst σ) (t₂.subst σ)).add ((PolyBound.const 30).mul (atomDualPoly t₁ t₂))).add
        (PolyBound.const 200)) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h1
    rw [PolyBound.eval_const] at h2
    change _ ≤ (((proveEqPoly body t₁ t₂).add
      ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ)))).add (PolyBound.const 200) |>.add
      (((proveEqPoly body (t₁.subst σ) (t₂.subst σ)).add
        ((PolyBound.const 30).mul (atomDualPoly t₁ t₂))).add (PolyBound.const 200))).eval M
    omega
  let eqL := compileEqCircuit m₂ env₂ (t₁.subst σ) (t₂.subst σ)
  have hSpL := compileEqCircuit_spec (fun _ => false) m₂ env₂
    (fun i => bitVecQFree_of_atom (hA₂ i)) (t₁.subst σ) (t₂.subst σ)
  let r1L := compileTerm QCircuit.empty m₂ env₂ (t₁.subst σ)
  let r2L := compileTerm r1L.circuit m₂ env₂ (t₂.subst σ)
  have hSzL := r1L.circuit.size_le_of_extends r2L.ext
  have eEqL : (addBvEqFlex r2L.circuit r1L.wires r2L.wires
      (fun j => Nat.lt_of_lt_of_le (r1L.lt j) hSzL) r2L.lt).circuit.Extends eqL.1 := ⟨[], rfl⟩
  have e2L : r2L.circuit.Extends eqL.1 :=
    r2L.circuit.extends_of_logicExtends (addBvEqFlex r2L.circuit r1L.wires r2L.wires
      (fun j => Nat.lt_of_lt_of_le (r1L.lt j) hSzL) r2L.lt).ext
  have e1L : r1L.circuit.Extends eqL.1 := r1L.circuit.extends_trans r2L.ext e2L
  let bL := freshBase eqL.1 Γ (translateBussFormPol true m₁ env₁ (.eq t₁ t₂) :: Δ)
  let Γ1 := .fvar (bL + eqL.2) :: (circuitDefList eqL.1 bL ++ Γ)
  have s01 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  let dProve := g1StarB_proveEqR env₁ hA₁ hM₁ t₁ t₂ body Γ1 Δ
    (fun bR {Γ' Δ'} B' hSub hDefR dCont => by
      let eqR := compileEqCircuit m₁ env₁ t₁ t₂
      let r1R := compileTerm QCircuit.empty m₁ env₁ t₁
      let r2R := compileTerm r1R.circuit m₁ env₁ t₂
      have hSzR := r1R.circuit.size_le_of_extends r2R.ext
      have e2R : r2R.circuit.Extends eqR.1 :=
        r2R.circuit.extends_of_logicExtends (addBvEqFlex r2R.circuit r1R.wires r2R.wires
          (fun j => Nat.lt_of_lt_of_le (r1R.lt j) hSzR) r2R.lt).ext
      have e1R : r1R.circuit.Extends eqR.1 := r1R.circuit.extends_trans r2R.ext e2R
      have hDefL : ∀ φ ∈ circuitDefList eqL.1 bL, φ ∈ Γ' :=
        fun _ h => hSub _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      have hOutL : .fvar (bL + eqL.2) ∈ Γ' := hSub _ List.mem_cons_self
      let w1L := circuitBitVec bL r1L.wires; let w2L := circuitBitVec bL r2L.wires
      let w1R := circuitBitVec bR r1R.wires; let w2R := circuitBitVec bR r2R.wires
      have hw1L : BitVecAtom w1L := bitVecAtom_circuitBitVec bL _
      have hw2L : BitVecAtom w2L := bitVecAtom_circuitBitVec bL _
      have hw1R : BitVecAtom w1R := bitVecAtom_circuitBitVec bR _
      have hw2R : BitVecAtom w2R := bitVecAtom_circuitBitVec bR _
      have hm1 : Nat.max (termWidth m₁ t₁) (termWidth m₂ (t₂.subst σ)) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hm2 : Nat.max (termWidth m₁ t₁) (termWidth m₂ (t₁.subst σ)) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hm3 : Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₂ (t₂.subst σ)) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hm4 : Nat.max (termWidth m₁ t₁) (termWidth m₁ t₂) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hm5 : Nat.max (termWidth m₂ (t₂.subst σ)) (termWidth m₁ t₂) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      let dStep12 : ∀ {Γ'' : List QForm} (B'' : Nat), (∀ a ∈ Γ', a ∈ Γ'') →
          GStarBounded 0 (bvEqList w1R w2L ++ Γ'') Δ' B'' →
          GStarBounded 0 Γ'' Δ' (B'' + polyCost (s₁.eval M + 52000 * wSum.eval M + 55000) Γ'' Δ') :=
        fun {Γ''} B'' hS dC => by
          let dCh := g0StarB_chain_bvEq hw1R hw1L hw2L
            (fun {Γa} Ba hSa dCa =>
              g0StarB_subst_term_bvEq_rev t₁ env₁ env₂ hA₁ hA₂ hM₁ hM₂ e1L e1R Ba
                (fun _ h => hSa _ (hS _ (hDefL _ h))) (fun _ h => hSa _ (hS _ (hDefR _ h)))
                (o.weaken (fun _ h => hSa _ (hS _ (hSub _ (s01 _ h))))) dCa)
            (fun {Γa} Ba hSa dCa =>
              g0StarB_addBvEqFlex_elim eEqL Ba (fun _ h => hSa _ (hS _ (hDefL _ h)))
                (hSa _ (hS _ hOutL)) dCa)
            dC
          refine dCh.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ'' Δ') B'')
          have hr1 : (Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₂ (t₂.subst σ)) + 1) * 21500 =
              21500 * (Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₂ (t₂.subst σ)) + 1) :=
            Nat.mul_comm _ _
          have hr2 : Nat.max (termWidth m₁ t₁) (termWidth m₂ (t₂.subst σ)) * 4320 =
              4320 * Nat.max (termWidth m₁ t₁) (termWidth m₂ (t₂.subst σ)) := Nat.mul_comm _ _
          rw [hr1, hr2]
          clear dCh dC dCont hDefL hDefR hSub hS hOutL
          dsimp only [s₁]; omega
      let dAll := g0StarB_chain_bvEq hw1R hw2L hw2R dStep12
        (fun {Γ''} B'' hS dC =>
          g0StarB_subst_term_bvEq t₂ env₁ env₂ hA₁ hA₂ hM₁ hM₂ e2L e2R B''
            (fun _ h => hS _ (hDefL _ h)) (fun _ h => hS _ (hDefR _ h))
            (o.weaken (fun _ h => hS _ (hSub _ (s01 _ h)))) dC)
        dCont
      refine dAll.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ') B')
      have hr3 : Nat.max (termWidth m₁ t₁) (termWidth m₁ t₂) * 4320 =
          4320 * Nat.max (termWidth m₁ t₁) (termWidth m₁ t₂) := Nat.mul_comm _ _
      rw [hr3]
      clear dAll dStep12 dCont hDefL hDefR hSub hOutL
      dsimp only [s₁, s₂] at hBody ⊢; omega)
  let dUnp := g1StarB_unpackSigmaL_auto eqL.1 eqL.2 Γ
    (translateBussFormPol true m₁ env₁ (.eq t₁ t₂) :: Δ) _ hSpL.1 hSpL.2.2.1
    (dProve.mono (polyCost_mono_consR' _ _ Δ (translateBussFormPol true m₁ env₁ (.eq t₁ t₂))))
  have hbL := atomDualPoly_bounds eqL.1.size eqL.1.maxLeafSize
    (atomCircuitPoly (t₁.subst σ) (t₂.subst σ)) M
    (Nat.le_trans hSpL.2.1 ((atomCircuitPoly (t₁.subst σ) (t₂.subst σ)).eval_mono hM₂))
    (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom m₂ env₂ hA₂))
  exact dUnp.mono (Nat.le_trans (unpack_polyCost_arith eqL.1.size eqL.1.maxLeafSize
    (circuitPackBudget eqL.1) (qListSize (circuitDefList eqL.1 bL)) M
    ((proveEqPoly body t₁ t₂).eval M) (atomDualPoly (t₁.subst σ) (t₂.subst σ))
    (Nat.le_trans (Nat.le_add_right _ 60) hbL.1) (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom m₂ env₂ hA₂))
    (qListSize_circuitDefListAux_le bL eqL.1.gatesRev) hbL.2.2.2 Γ
    (translateBussFormPol true m₁ env₁ (.eq t₁ t₂) :: Δ) (circuitDefList eqL.1 bL)
    (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ))) (.fvar (bL + eqL.2))
    (circuitDefListAux_length bL eqL.1.gatesRev) (Nat.le_refl _) rfl)
    (polyCost_mono hFwdLe _ _))

/-- Backward direction of `g1StarB_eq_subst_equiv` (`t₁ = t₂ ⊢ t₁[σ] = t₂[σ]`). -/
private def g1StarB_eq_subst_bwd {ctx₁ ctx₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t₁ t₂ : PV1Term false ctx₁) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ) :
    GStarBounded 1 (translateBussFormPol true m₁ env₁ (.eq t₁ t₂) :: Γ)
      (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)) :: Δ)
      (polyCost ((eqSubstEquivPoly σ pσ t₁ t₂).eval M)
        (translateBussFormPol true m₁ env₁ (.eq t₁ t₂) :: Γ)
        (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)) :: Δ)) := by
  let s₁ := termSubstPoly σ pσ t₁
  let s₂ := termSubstPoly σ pσ t₂
  let wSum := (((termBitPoly t₁).add (termBitPoly t₂)).add
    (termBitPoly (t₁.subst σ))).add (termBitPoly (t₂.subst σ))
  let body := substAtomBodyPoly σ pσ t₁ t₂
  have hW1 : termWidth m₁ t₁ ≤ (termBitPoly t₁).eval M :=
    Nat.le_trans (termWidth_le_poly m₁ t₁) ((termBitPoly t₁).eval_mono hM₁)
  have hW2 : termWidth m₁ t₂ ≤ (termBitPoly t₂).eval M :=
    Nat.le_trans (termWidth_le_poly m₁ t₂) ((termBitPoly t₂).eval_mono hM₁)
  have hW1s : termWidth m₂ (t₁.subst σ) ≤ (termBitPoly (t₁.subst σ)).eval M :=
    Nat.le_trans (termWidth_le_poly m₂ (t₁.subst σ)) ((termBitPoly (t₁.subst σ)).eval_mono hM₂)
  have hW2s : termWidth m₂ (t₂.subst σ) ≤ (termBitPoly (t₂.subst σ)).eval M :=
    Nat.le_trans (termWidth_le_poly m₂ (t₂.subst σ)) ((termBitPoly (t₂.subst σ)).eval_mono hM₂)
  have hwSum : (termBitPoly t₁).eval M + (termBitPoly t₂).eval M +
      (termBitPoly (t₁.subst σ)).eval M + (termBitPoly (t₂.subst σ)).eval M ≤ wSum.eval M := by
    have h1 := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
    have h2 := PolyBound.le_eval_add ((termBitPoly t₁).add (termBitPoly t₂)) (termBitPoly (t₁.subst σ)) M
    have h3 := PolyBound.le_eval_add
      (((termBitPoly t₁).add (termBitPoly t₂)).add (termBitPoly (t₁.subst σ)))
      (termBitPoly (t₂.subst σ)) M
    dsimp only [wSum]; omega
  have hBody : s₁.eval M + s₂.eval M + 60000 * wSum.eval M + 80000 ≤ body.eval M :=
    substAtomBodyPoly_ge σ pσ t₁ t₂ M
  have hBwdLe : (proveEqPoly body (t₁.subst σ) (t₂.subst σ)).eval M +
      30 * (atomDualPoly t₁ t₂).eval M + 10 ≤
      (eqSubstEquivPoly σ pσ t₁ t₂).eval M := by
    have h1 := PolyBound.le_eval_add (proveEqPoly body (t₁.subst σ) (t₂.subst σ))
      ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)) M
    have h2 := PolyBound.le_eval_add
      ((proveEqPoly body (t₁.subst σ) (t₂.subst σ)).add ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)))
      (PolyBound.const 200) M
    have h3 := PolyBound.le_eval_add
      (((proveEqPoly body t₁ t₂).add ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ)))).add
        (PolyBound.const 200))
      (((proveEqPoly body (t₁.subst σ) (t₂.subst σ)).add ((PolyBound.const 30).mul (atomDualPoly t₁ t₂))).add
        (PolyBound.const 200)) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h1
    rw [PolyBound.eval_const] at h2
    change _ ≤ (((proveEqPoly body t₁ t₂).add
      ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ)))).add (PolyBound.const 200) |>.add
      (((proveEqPoly body (t₁.subst σ) (t₂.subst σ)).add
        ((PolyBound.const 30).mul (atomDualPoly t₁ t₂))).add (PolyBound.const 200))).eval M
    omega
  let eqL := compileEqCircuit m₁ env₁ t₁ t₂
  have hSpL := compileEqCircuit_spec (fun _ => false) m₁ env₁
    (fun i => bitVecQFree_of_atom (hA₁ i)) t₁ t₂
  let r1L := compileTerm QCircuit.empty m₁ env₁ t₁
  let r2L := compileTerm r1L.circuit m₁ env₁ t₂
  have hSzL := r1L.circuit.size_le_of_extends r2L.ext
  have eEqL : (addBvEqFlex r2L.circuit r1L.wires r2L.wires
      (fun j => Nat.lt_of_lt_of_le (r1L.lt j) hSzL) r2L.lt).circuit.Extends eqL.1 := ⟨[], rfl⟩
  have e2L : r2L.circuit.Extends eqL.1 :=
    r2L.circuit.extends_of_logicExtends (addBvEqFlex r2L.circuit r1L.wires r2L.wires
      (fun j => Nat.lt_of_lt_of_le (r1L.lt j) hSzL) r2L.lt).ext
  have e1L : r1L.circuit.Extends eqL.1 := r1L.circuit.extends_trans r2L.ext e2L
  let bL := freshBase eqL.1 Γ (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)) :: Δ)
  let Γ1 := .fvar (bL + eqL.2) :: (circuitDefList eqL.1 bL ++ Γ)
  have s01 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  let dProve := g1StarB_proveEqR env₂ hA₂ hM₂ (t₁.subst σ) (t₂.subst σ) body Γ1 Δ
    (fun bR {Γ' Δ'} B' hSub hDefR dCont => by
      let eqR := compileEqCircuit m₂ env₂ (t₁.subst σ) (t₂.subst σ)
      let r1R := compileTerm QCircuit.empty m₂ env₂ (t₁.subst σ)
      let r2R := compileTerm r1R.circuit m₂ env₂ (t₂.subst σ)
      have hSzR := r1R.circuit.size_le_of_extends r2R.ext
      have e2R : r2R.circuit.Extends eqR.1 :=
        r2R.circuit.extends_of_logicExtends (addBvEqFlex r2R.circuit r1R.wires r2R.wires
          (fun j => Nat.lt_of_lt_of_le (r1R.lt j) hSzR) r2R.lt).ext
      have e1R : r1R.circuit.Extends eqR.1 := r1R.circuit.extends_trans r2R.ext e2R
      have hDefL : ∀ φ ∈ circuitDefList eqL.1 bL, φ ∈ Γ' :=
        fun _ h => hSub _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      have hOutL : .fvar (bL + eqL.2) ∈ Γ' := hSub _ List.mem_cons_self
      let w1L := circuitBitVec bL r1L.wires; let w2L := circuitBitVec bL r2L.wires
      let w1R := circuitBitVec bR r1R.wires; let w2R := circuitBitVec bR r2R.wires
      have hw1L : BitVecAtom w1L := bitVecAtom_circuitBitVec bL _
      have hw2L : BitVecAtom w2L := bitVecAtom_circuitBitVec bL _
      have hw1R : BitVecAtom w1R := bitVecAtom_circuitBitVec bR _
      have hw2R : BitVecAtom w2R := bitVecAtom_circuitBitVec bR _
      have hm1 : Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₁ t₂) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hm2 : Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₁ t₁) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hm3 : Nat.max (termWidth m₁ t₁) (termWidth m₁ t₂) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hm4 : Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₂ (t₂.subst σ)) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hm5 : Nat.max (termWidth m₁ t₂) (termWidth m₂ (t₂.subst σ)) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      let dStep12 : ∀ {Γ'' : List QForm} (B'' : Nat), (∀ a ∈ Γ', a ∈ Γ'') →
          GStarBounded 0 (bvEqList w1R w2L ++ Γ'') Δ' B'' →
          GStarBounded 0 Γ'' Δ' (B'' + polyCost (s₁.eval M + 48000 * wSum.eval M + 50000) Γ'' Δ') :=
        fun {Γ''} B'' hS dC => by
          let dCh := g0StarB_chain_bvEq hw1R hw1L hw2L
            (fun {Γa} Ba hSa dCa =>
              g0StarB_subst_term_bvEq t₁ env₁ env₂ hA₁ hA₂ hM₁ hM₂ e1R e1L Ba
                (fun _ h => hSa _ (hS _ (hDefR _ h))) (fun _ h => hSa _ (hS _ (hDefL _ h)))
                (o.weaken (fun _ h => hSa _ (hS _ (hSub _ (s01 _ h))))) dCa)
            (fun {Γa} Ba hSa dCa =>
              g0StarB_addBvEqFlex_elim eEqL Ba (fun _ h => hSa _ (hS _ (hDefL _ h)))
                (hSa _ (hS _ hOutL)) dCa)
            dC
          refine dCh.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ'' Δ') B'')
          have hr1 : (Nat.max (termWidth m₁ t₁) (termWidth m₁ t₂) + 1) * 21500 =
              21500 * (Nat.max (termWidth m₁ t₁) (termWidth m₁ t₂) + 1) := Nat.mul_comm _ _
          have hr2 : Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₁ t₂) * 4320 =
              4320 * Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₁ t₂) := Nat.mul_comm _ _
          rw [hr1, hr2]
          clear dCh dC dCont hDefL hDefR hSub hS hOutL
          dsimp only [s₁]; omega
      let dAll := g0StarB_chain_bvEq hw1R hw2L hw2R dStep12
        (fun {Γ''} B'' hS dC =>
          g0StarB_subst_term_bvEq_rev t₂ env₁ env₂ hA₁ hA₂ hM₁ hM₂ e2R e2L B''
            (fun _ h => hS _ (hDefR _ h)) (fun _ h => hS _ (hDefL _ h))
            (o.weaken (fun _ h => hS _ (hSub _ (s01 _ h)))) dC)
        dCont
      refine dAll.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ' Δ') B')
      have hr3 : Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₂ (t₂.subst σ)) * 4320 =
          4320 * Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₂ (t₂.subst σ)) := Nat.mul_comm _ _
      rw [hr3]
      clear dAll dStep12 dCont hDefL hDefR hSub hOutL
      dsimp only [s₁, s₂] at hBody ⊢; omega)
  let dUnp := g1StarB_unpackSigmaL_auto eqL.1 eqL.2 Γ
    (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)) :: Δ) _ hSpL.1 hSpL.2.2.1
    (dProve.mono (polyCost_mono_consR' _ _ Δ
      (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)))))
  have hbL := atomDualPoly_bounds eqL.1.size eqL.1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpL.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM₁))
    (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom m₁ env₁ hA₁))
  exact dUnp.mono (Nat.le_trans (unpack_polyCost_arith eqL.1.size eqL.1.maxLeafSize
    (circuitPackBudget eqL.1) (qListSize (circuitDefList eqL.1 bL)) M
    ((proveEqPoly body (t₁.subst σ) (t₂.subst σ)).eval M) (atomDualPoly t₁ t₂)
    (Nat.le_trans (Nat.le_add_right _ 60) hbL.1) (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom m₁ env₁ hA₁))
    (qListSize_circuitDefListAux_le bL eqL.1.gatesRev) hbL.2.2.2 Γ
    (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)) :: Δ)
    (circuitDefList eqL.1 bL) (translateBussFormPol true m₁ env₁ (.eq t₁ t₂)) (.fvar (bL + eqL.2))
    (circuitDefListAux_length bL eqL.1.gatesRev) (Nat.le_refl _) rfl)
    (polyCost_mono hBwdLe _ _))

/-- **Bidirectional Atomic Equality Substitution Equivalence (`g1StarB_eq_subst_equiv`):**
Under a `SubstOracle σ pσ`, proves both `⟦t₁[σ] = t₂[σ]⟧^+ ⊢ ⟦t₁ = t₂⟧^+` and
`⟦t₁ = t₂⟧^+ ⊢ ⟦t₁[σ] = t₂[σ]⟧^+` in `G_1^*` with uniform polynomial budget `eqSubstEquivPoly`. -/
def g1StarB_eq_subst_equiv {ctx₁ ctx₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t₁ t₂ : PV1Term false ctx₁) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ) :
    GStarBounded 1 (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)) :: Γ)
      (translateBussFormPol true m₁ env₁ (.eq t₁ t₂) :: Δ)
      (polyCost ((eqSubstEquivPoly σ pσ t₁ t₂).eval M)
        (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)) :: Γ)
        (translateBussFormPol true m₁ env₁ (.eq t₁ t₂) :: Δ)) ×
    GStarBounded 1 (translateBussFormPol true m₁ env₁ (.eq t₁ t₂) :: Γ)
      (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)) :: Δ)
      (polyCost ((eqSubstEquivPoly σ pσ t₁ t₂).eval M)
        (translateBussFormPol true m₁ env₁ (.eq t₁ t₂) :: Γ)
        (translateBussFormPol true m₂ env₂ (.eq (t₁.subst σ) (t₂.subst σ)) :: Δ)) :=
  ⟨g1StarB_eq_subst_fwd env₁ env₂ hA₁ hA₂ hM₁ hM₂ t₁ t₂ o,
   g1StarB_eq_subst_bwd env₁ env₂ hA₁ hA₂ hM₁ hM₂ t₁ t₂ o⟩

/-- Polynomial budget for bidirectional atomic inequality substitution equivalence. -/
def leSubstEquivPoly {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    (t₁ t₂ : PV1Term false ctx₁) : PolyBound :=
  let body := substAtomBodyPoly σ pσ t₁ t₂
  let fwd := ((proveLePoly body t₁ t₂).add
    ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ)))).add (PolyBound.const 200)
  let bwd := ((proveLePoly body (t₁.subst σ) (t₂.subst σ)).add
    ((PolyBound.const 30).mul (atomDualPoly t₁ t₂))).add (PolyBound.const 200)
  fwd.add bwd

/-- Forward direction of `g1StarB_le_subst_equiv` (`t₁[σ] ≤ t₂[σ] ⊢ t₁ ≤ t₂`). -/
private def g1StarB_le_subst_fwd {ctx₁ ctx₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t₁ t₂ : PV1Term false ctx₁) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ) :
    GStarBounded 1 (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ) :: Γ)
      (translateLePol true m₁ env₁ t₁ t₂ :: Δ)
      (polyCost ((leSubstEquivPoly σ pσ t₁ t₂).eval M)
        (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ) :: Γ)
        (translateLePol true m₁ env₁ t₁ t₂ :: Δ)) := by
  let s₁ := termSubstPoly σ pσ t₁
  let s₂ := termSubstPoly σ pσ t₂
  let wSum := (((termBitPoly t₁).add (termBitPoly t₂)).add
    (termBitPoly (t₁.subst σ))).add (termBitPoly (t₂.subst σ))
  let body := substAtomBodyPoly σ pσ t₁ t₂
  have hW1 : termWidth m₁ t₁ ≤ (termBitPoly t₁).eval M :=
    Nat.le_trans (termWidth_le_poly m₁ t₁) ((termBitPoly t₁).eval_mono hM₁)
  have hW2 : termWidth m₁ t₂ ≤ (termBitPoly t₂).eval M :=
    Nat.le_trans (termWidth_le_poly m₁ t₂) ((termBitPoly t₂).eval_mono hM₁)
  have hW1s : termWidth m₂ (t₁.subst σ) ≤ (termBitPoly (t₁.subst σ)).eval M :=
    Nat.le_trans (termWidth_le_poly m₂ (t₁.subst σ)) ((termBitPoly (t₁.subst σ)).eval_mono hM₂)
  have hW2s : termWidth m₂ (t₂.subst σ) ≤ (termBitPoly (t₂.subst σ)).eval M :=
    Nat.le_trans (termWidth_le_poly m₂ (t₂.subst σ)) ((termBitPoly (t₂.subst σ)).eval_mono hM₂)
  have hwSum : (termBitPoly t₁).eval M + (termBitPoly t₂).eval M +
      (termBitPoly (t₁.subst σ)).eval M + (termBitPoly (t₂.subst σ)).eval M ≤ wSum.eval M := by
    have h1 := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
    have h2 := PolyBound.le_eval_add ((termBitPoly t₁).add (termBitPoly t₂)) (termBitPoly (t₁.subst σ)) M
    have h3 := PolyBound.le_eval_add
      (((termBitPoly t₁).add (termBitPoly t₂)).add (termBitPoly (t₁.subst σ)))
      (termBitPoly (t₂.subst σ)) M
    dsimp only [wSum]; omega
  have hBody : s₁.eval M + s₂.eval M + 60000 * wSum.eval M + 80000 ≤ body.eval M :=
    substAtomBodyPoly_ge σ pσ t₁ t₂ M
  have hFwdLe : (proveLePoly body t₁ t₂).eval M +
      30 * (atomDualPoly (t₁.subst σ) (t₂.subst σ)).eval M + 10 ≤
      (leSubstEquivPoly σ pσ t₁ t₂).eval M := by
    have h1 := PolyBound.le_eval_add (proveLePoly body t₁ t₂)
      ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ))) M
    have h2 := PolyBound.le_eval_add
      ((proveLePoly body t₁ t₂).add ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ))))
      (PolyBound.const 200) M
    have h3 := PolyBound.le_eval_add
      (((proveLePoly body t₁ t₂).add ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ)))).add
        (PolyBound.const 200))
      (((proveLePoly body (t₁.subst σ) (t₂.subst σ)).add ((PolyBound.const 30).mul (atomDualPoly t₁ t₂))).add
        (PolyBound.const 200)) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h1
    rw [PolyBound.eval_const] at h2
    change _ ≤ (((proveLePoly body t₁ t₂).add
      ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ)))).add (PolyBound.const 200) |>.add
      (((proveLePoly body (t₁.subst σ) (t₂.subst σ)).add
        ((PolyBound.const 30).mul (atomDualPoly t₁ t₂))).add (PolyBound.const 200))).eval M
    omega
  let N := Nat.max (Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₂ (t₂.subst σ)))
    (Nat.max (termWidth m₁ t₁) (termWidth m₁ t₂))
  have hNLe : N ≤ wSum.eval M :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  let leL := compileLeCircuit m₂ env₂ (t₁.subst σ) (t₂.subst σ)
  have hSpL := compileLeCircuit_spec (fun _ => false) m₂ env₂
    (fun i => bitVecQFree_of_atom (hA₂ i)) (t₁.subst σ) (t₂.subst σ)
  let r1L := compileTerm QCircuit.empty m₂ env₂ (t₁.subst σ)
  let r2L := compileTerm r1L.circuit m₂ env₂ (t₂.subst σ)
  have hSzL := r1L.circuit.size_le_of_extends r2L.ext
  have e2L : r2L.circuit.Extends leL.1 :=
    r2L.circuit.extends_of_logicExtends (addBvLeFlex r2L.circuit r1L.wires r2L.wires
      (fun j => Nat.lt_of_lt_of_le (r1L.lt j) hSzL) r2L.lt).ext
  have e1L : r1L.circuit.Extends leL.1 := r1L.circuit.extends_trans r2L.ext e2L
  let bL := freshBase leL.1 Γ (translateLePol true m₁ env₁ t₁ t₂ :: Δ)
  let Γ1 := .fvar (bL + leL.2) :: (circuitDefList leL.1 bL ++ Γ)
  have s01 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  let dProve := g1StarB_proveLeR_g1 env₁ hA₁ hM₁ t₁ t₂ body Γ1 Δ
    (fun bR {Γ' Δ'} hSub hDefR => by
      let leR := compileLeCircuit m₁ env₁ t₁ t₂
      let r1R := compileTerm QCircuit.empty m₁ env₁ t₁
      let r2R := compileTerm r1R.circuit m₁ env₁ t₂
      have hSzR := r1R.circuit.size_le_of_extends r2R.ext
      have e2R : r2R.circuit.Extends leR.1 :=
        r2R.circuit.extends_of_logicExtends (addBvLeFlex r2R.circuit r1R.wires r2R.wires
          (fun j => Nat.lt_of_lt_of_le (r1R.lt j) hSzR) r2R.lt).ext
      have e1R : r1R.circuit.Extends leR.1 := r1R.circuit.extends_trans r2R.ext e2R
      have hDefL : ∀ φ ∈ circuitDefList leL.1 bL, φ ∈ Γ' :=
        fun _ h => hSub _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      have hOutL : .fvar (bL + leL.2) ∈ Γ' := hSub _ List.mem_cons_self
      let w1L := circuitBitVec bL r1L.wires; let w2L := circuitBitVec bL r2L.wires
      let w1R := circuitBitVec bR r1R.wires; let w2R := circuitBitVec bR r2R.wires
      have hw1L : BitVecAtom w1L := bitVecAtom_circuitBitVec bL _
      have hw2L : BitVecAtom w2L := bitVecAtom_circuitBitVec bL _
      have hw1R : BitVecAtom w1R := bitVecAtom_circuitBitVec bR _
      have hw2R : BitVecAtom w2R := bitVecAtom_circuitBitVec bR _
      let E1 := bvEqList w1L w1R; let E2 := bvEqList w2L w2R
      let Γa := E1 ++ Γ'; let Γb := E2 ++ Γa
      have sa : ∀ a ∈ Γ', a ∈ Γa := fun _ h => List.mem_append_right _ h
      have sab : ∀ a ∈ Γa, a ∈ Γb := fun _ h => List.mem_append_right _ h
      have sb : ∀ a ∈ Γ', a ∈ Γb := fun _ h => sab _ (sa _ h)
      let chL := leChain_compileLe m₂ env₂ (t₁.subst σ) (t₂.subst σ) N (Nat.le_max_left _ _) bL Γb
        (fun _ h => sb _ (hDefL _ h))
      let chR := leChain_compileLe m₁ env₁ t₁ t₂ N (Nat.le_max_right _ _) bR Γb
        (fun _ h => sb _ (hDefR _ h))
      have hwL : chL.wire N = .fvar (bL + leL.2) :=
        leChain_compileLe_wire_top m₂ env₂ (t₁.subst σ) (t₂.subst σ) N (Nat.le_max_left _ _) bL Γb _
      have hwR : chR.wire N = .fvar (bR + leR.2) :=
        leChain_compileLe_wire_top m₁ env₁ t₁ t₂ N (Nat.le_max_right _ _) bR Γb _
      let dLeaf := ((g0StarB_leCongr_mp hw1L hw2L hw1R hw2R chL chR (hwL.symm ▸ sb _ hOutL)
        (fun k hk => sab _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
        (Δ := Δ')).castHeadR' hwR).mono (polyCost_mono_consR' _ _ Δ' (.fvar (bR + leR.2))) |>.toZeroAdd'
      let dE2 := g0StarB_seq_bvEq hw2L hw2R
        (fun B dB => g0StarB_subst_term_bvEq t₂ env₁ env₂ hA₁ hA₂ hM₁ hM₂ e2L e2R B
          (fun _ h => sa _ (hDefL _ h)) (fun _ h => sa _ (hDefR _ h))
          (o.weaken (fun _ h => sa _ (hSub _ (s01 _ h)))) dB) dLeaf
      let dE1 := (g0StarB_seq_bvEq hw1L hw1R
        (fun B dB => g0StarB_subst_term_bvEq t₁ env₁ env₂ hA₁ hA₂ hM₁ hM₂ e1L e1R B
          (fun _ h => hDefL _ h) (fun _ h => hDefR _ h)
          (o.weaken (fun _ h => hSub _ (s01 _ h))) dB) dE2).ofZeroAdd'.dropRPoly (Nat.le_refl 1)
      refine (dE1.monoRank (Nat.zero_le 1)).mono (polyCost_mono ?_ Γ' Δ')
      have hM1 : Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₁ t₁) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hM2 : Nat.max (termWidth m₂ (t₂.subst σ)) (termWidth m₁ t₂) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hNmul : (N + 1) * (9000 + 9000 + 12000) = 30000 * (N + 1) := Nat.mul_comm _ _
      rw [hNmul]
      clear dE1 dE2 dLeaf chL chR hwL hwR hDefL hDefR hSub hOutL
      dsimp only [s₁, s₂] at hBody ⊢; omega)
  let dUnp := g1StarB_unpackSigmaL_auto leL.1 leL.2 Γ
    (translateLePol true m₁ env₁ t₁ t₂ :: Δ) _ hSpL.1 hSpL.2.2.1
    (dProve.mono (polyCost_mono_consR' _ _ Δ (translateLePol true m₁ env₁ t₁ t₂)))
  have hbL := atomDualPoly_bounds leL.1.size leL.1.maxLeafSize
    (atomCircuitPoly (t₁.subst σ) (t₂.subst σ)) M
    (Nat.le_trans hSpL.2.1 ((atomCircuitPoly (t₁.subst σ) (t₂.subst σ)).eval_mono hM₂))
    (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom m₂ env₂ hA₂))
  exact dUnp.mono (Nat.le_trans (unpack_polyCost_arith leL.1.size leL.1.maxLeafSize
    (circuitPackBudget leL.1) (qListSize (circuitDefList leL.1 bL)) M
    ((proveLePoly body t₁ t₂).eval M) (atomDualPoly (t₁.subst σ) (t₂.subst σ))
    (Nat.le_trans (Nat.le_add_right _ 60) hbL.1) (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom m₂ env₂ hA₂))
    (qListSize_circuitDefListAux_le bL leL.1.gatesRev) hbL.2.2.2 Γ
    (translateLePol true m₁ env₁ t₁ t₂ :: Δ) (circuitDefList leL.1 bL)
    (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ)) (.fvar (bL + leL.2))
    (circuitDefListAux_length bL leL.1.gatesRev) (Nat.le_refl _) rfl)
    (polyCost_mono hFwdLe _ _))

/-- Backward direction of `g1StarB_le_subst_equiv` (`t₁ ≤ t₂ ⊢ t₁[σ] ≤ t₂[σ]`). -/
private def g1StarB_le_subst_bwd {ctx₁ ctx₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t₁ t₂ : PV1Term false ctx₁) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ) :
    GStarBounded 1 (translateLePol true m₁ env₁ t₁ t₂ :: Γ)
      (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ) :: Δ)
      (polyCost ((leSubstEquivPoly σ pσ t₁ t₂).eval M)
        (translateLePol true m₁ env₁ t₁ t₂ :: Γ)
        (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ) :: Δ)) := by
  let s₁ := termSubstPoly σ pσ t₁
  let s₂ := termSubstPoly σ pσ t₂
  let wSum := (((termBitPoly t₁).add (termBitPoly t₂)).add
    (termBitPoly (t₁.subst σ))).add (termBitPoly (t₂.subst σ))
  let body := substAtomBodyPoly σ pσ t₁ t₂
  have hW1 : termWidth m₁ t₁ ≤ (termBitPoly t₁).eval M :=
    Nat.le_trans (termWidth_le_poly m₁ t₁) ((termBitPoly t₁).eval_mono hM₁)
  have hW2 : termWidth m₁ t₂ ≤ (termBitPoly t₂).eval M :=
    Nat.le_trans (termWidth_le_poly m₁ t₂) ((termBitPoly t₂).eval_mono hM₁)
  have hW1s : termWidth m₂ (t₁.subst σ) ≤ (termBitPoly (t₁.subst σ)).eval M :=
    Nat.le_trans (termWidth_le_poly m₂ (t₁.subst σ)) ((termBitPoly (t₁.subst σ)).eval_mono hM₂)
  have hW2s : termWidth m₂ (t₂.subst σ) ≤ (termBitPoly (t₂.subst σ)).eval M :=
    Nat.le_trans (termWidth_le_poly m₂ (t₂.subst σ)) ((termBitPoly (t₂.subst σ)).eval_mono hM₂)
  have hwSum : (termBitPoly t₁).eval M + (termBitPoly t₂).eval M +
      (termBitPoly (t₁.subst σ)).eval M + (termBitPoly (t₂.subst σ)).eval M ≤ wSum.eval M := by
    have h1 := PolyBound.le_eval_add (termBitPoly t₁) (termBitPoly t₂) M
    have h2 := PolyBound.le_eval_add ((termBitPoly t₁).add (termBitPoly t₂)) (termBitPoly (t₁.subst σ)) M
    have h3 := PolyBound.le_eval_add
      (((termBitPoly t₁).add (termBitPoly t₂)).add (termBitPoly (t₁.subst σ)))
      (termBitPoly (t₂.subst σ)) M
    dsimp only [wSum]; omega
  have hBody : s₁.eval M + s₂.eval M + 60000 * wSum.eval M + 80000 ≤ body.eval M :=
    substAtomBodyPoly_ge σ pσ t₁ t₂ M
  have hBwdLe : (proveLePoly body (t₁.subst σ) (t₂.subst σ)).eval M +
      30 * (atomDualPoly t₁ t₂).eval M + 10 ≤
      (leSubstEquivPoly σ pσ t₁ t₂).eval M := by
    have h1 := PolyBound.le_eval_add (proveLePoly body (t₁.subst σ) (t₂.subst σ))
      ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)) M
    have h2 := PolyBound.le_eval_add
      ((proveLePoly body (t₁.subst σ) (t₂.subst σ)).add ((PolyBound.const 30).mul (atomDualPoly t₁ t₂)))
      (PolyBound.const 200) M
    have h3 := PolyBound.le_eval_add
      (((proveLePoly body t₁ t₂).add ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ)))).add
        (PolyBound.const 200))
      (((proveLePoly body (t₁.subst σ) (t₂.subst σ)).add ((PolyBound.const 30).mul (atomDualPoly t₁ t₂))).add
        (PolyBound.const 200)) M
    rw [PolyBound.eval_mul, PolyBound.eval_const] at h1
    rw [PolyBound.eval_const] at h2
    change _ ≤ (((proveLePoly body t₁ t₂).add
      ((PolyBound.const 30).mul (atomDualPoly (t₁.subst σ) (t₂.subst σ)))).add (PolyBound.const 200) |>.add
      (((proveLePoly body (t₁.subst σ) (t₂.subst σ)).add
        ((PolyBound.const 30).mul (atomDualPoly t₁ t₂))).add (PolyBound.const 200))).eval M
    omega
  let N := Nat.max (Nat.max (termWidth m₂ (t₁.subst σ)) (termWidth m₂ (t₂.subst σ)))
    (Nat.max (termWidth m₁ t₁) (termWidth m₁ t₂))
  have hNLe : N ≤ wSum.eval M :=
    Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega, by omega⟩, Nat.max_le.mpr ⟨by omega, by omega⟩⟩
  let leL := compileLeCircuit m₁ env₁ t₁ t₂
  have hSpL := compileLeCircuit_spec (fun _ => false) m₁ env₁
    (fun i => bitVecQFree_of_atom (hA₁ i)) t₁ t₂
  let r1L := compileTerm QCircuit.empty m₁ env₁ t₁
  let r2L := compileTerm r1L.circuit m₁ env₁ t₂
  have hSzL := r1L.circuit.size_le_of_extends r2L.ext
  have e2L : r2L.circuit.Extends leL.1 :=
    r2L.circuit.extends_of_logicExtends (addBvLeFlex r2L.circuit r1L.wires r2L.wires
      (fun j => Nat.lt_of_lt_of_le (r1L.lt j) hSzL) r2L.lt).ext
  have e1L : r1L.circuit.Extends leL.1 := r1L.circuit.extends_trans r2L.ext e2L
  let bL := freshBase leL.1 Γ (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ) :: Δ)
  let Γ1 := .fvar (bL + leL.2) :: (circuitDefList leL.1 bL ++ Γ)
  have s01 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  let dProve := g1StarB_proveLeR_g1 env₂ hA₂ hM₂ (t₁.subst σ) (t₂.subst σ) body Γ1 Δ
    (fun bR {Γ' Δ'} hSub hDefR => by
      let leR := compileLeCircuit m₂ env₂ (t₁.subst σ) (t₂.subst σ)
      let r1R := compileTerm QCircuit.empty m₂ env₂ (t₁.subst σ)
      let r2R := compileTerm r1R.circuit m₂ env₂ (t₂.subst σ)
      have hSzR := r1R.circuit.size_le_of_extends r2R.ext
      have e2R : r2R.circuit.Extends leR.1 :=
        r2R.circuit.extends_of_logicExtends (addBvLeFlex r2R.circuit r1R.wires r2R.wires
          (fun j => Nat.lt_of_lt_of_le (r1R.lt j) hSzR) r2R.lt).ext
      have e1R : r1R.circuit.Extends leR.1 := r1R.circuit.extends_trans r2R.ext e2R
      have hDefL : ∀ φ ∈ circuitDefList leL.1 bL, φ ∈ Γ' :=
        fun _ h => hSub _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))
      have hOutL : .fvar (bL + leL.2) ∈ Γ' := hSub _ List.mem_cons_self
      let w1L := circuitBitVec bL r1L.wires; let w2L := circuitBitVec bL r2L.wires
      let w1R := circuitBitVec bR r1R.wires; let w2R := circuitBitVec bR r2R.wires
      have hw1L : BitVecAtom w1L := bitVecAtom_circuitBitVec bL _
      have hw2L : BitVecAtom w2L := bitVecAtom_circuitBitVec bL _
      have hw1R : BitVecAtom w1R := bitVecAtom_circuitBitVec bR _
      have hw2R : BitVecAtom w2R := bitVecAtom_circuitBitVec bR _
      let E1 := bvEqList w1L w1R; let E2 := bvEqList w2L w2R
      let Γa := E1 ++ Γ'; let Γb := E2 ++ Γa
      have sa : ∀ a ∈ Γ', a ∈ Γa := fun _ h => List.mem_append_right _ h
      have sab : ∀ a ∈ Γa, a ∈ Γb := fun _ h => List.mem_append_right _ h
      have sb : ∀ a ∈ Γ', a ∈ Γb := fun _ h => sab _ (sa _ h)
      let chL := leChain_compileLe m₁ env₁ t₁ t₂ N (Nat.le_max_right _ _) bL Γb
        (fun _ h => sb _ (hDefL _ h))
      let chR := leChain_compileLe m₂ env₂ (t₁.subst σ) (t₂.subst σ) N (Nat.le_max_left _ _) bR Γb
        (fun _ h => sb _ (hDefR _ h))
      have hwL : chL.wire N = .fvar (bL + leL.2) :=
        leChain_compileLe_wire_top m₁ env₁ t₁ t₂ N (Nat.le_max_right _ _) bL Γb _
      have hwR : chR.wire N = .fvar (bR + leR.2) :=
        leChain_compileLe_wire_top m₂ env₂ (t₁.subst σ) (t₂.subst σ) N (Nat.le_max_left _ _) bR Γb _
      let dLeaf := ((g0StarB_leCongr_mp hw1L hw2L hw1R hw2R chL chR (hwL.symm ▸ sb _ hOutL)
        (fun k hk => sab _ (List.mem_append_left _ (mem_accumList_of_lt _ hk)))
        (fun k hk => List.mem_append_left _ (mem_accumList_of_lt _ hk))
        (Δ := Δ')).castHeadR' hwR).mono (polyCost_mono_consR' _ _ Δ' (.fvar (bR + leR.2))) |>.toZeroAdd'
      let dE2 := g0StarB_seq_bvEq hw2L hw2R
        (fun B dB => g0StarB_subst_term_bvEq_rev t₂ env₁ env₂ hA₁ hA₂ hM₁ hM₂ e2R e2L B
          (fun _ h => sa _ (hDefR _ h)) (fun _ h => sa _ (hDefL _ h))
          (o.weaken (fun _ h => sa _ (hSub _ (s01 _ h)))) dB) dLeaf
      let dE1 := (g0StarB_seq_bvEq hw1L hw1R
        (fun B dB => g0StarB_subst_term_bvEq_rev t₁ env₁ env₂ hA₁ hA₂ hM₁ hM₂ e1R e1L B
          (fun _ h => hDefR _ h) (fun _ h => hDefL _ h)
          (o.weaken (fun _ h => hSub _ (s01 _ h))) dB) dE2).ofZeroAdd'.dropRPoly (Nat.le_refl 1)
      refine (dE1.monoRank (Nat.zero_le 1)).mono (polyCost_mono ?_ Γ' Δ')
      have hM1 : Nat.max (termWidth m₁ t₁) (termWidth m₂ (t₁.subst σ)) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hM2 : Nat.max (termWidth m₁ t₂) (termWidth m₂ (t₂.subst σ)) ≤ wSum.eval M :=
        Nat.max_le.mpr ⟨by omega, by omega⟩
      have hNmul : (N + 1) * (9000 + 9000 + 12000) = 30000 * (N + 1) := Nat.mul_comm _ _
      rw [hNmul]
      clear dE1 dE2 dLeaf chL chR hwL hwR hDefL hDefR hSub hOutL
      dsimp only [s₁, s₂] at hBody ⊢; omega)
  let dUnp := g1StarB_unpackSigmaL_auto leL.1 leL.2 Γ
    (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ) :: Δ) _ hSpL.1 hSpL.2.2.1
    (dProve.mono (polyCost_mono_consR' _ _ Δ
      (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ))))
  have hbL := atomDualPoly_bounds leL.1.size leL.1.maxLeafSize (atomCircuitPoly t₁ t₂) M
    (Nat.le_trans hSpL.2.1 ((atomCircuitPoly t₁ t₂).eval_mono hM₁))
    (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom m₁ env₁ hA₁))
  exact dUnp.mono (Nat.le_trans (unpack_polyCost_arith leL.1.size leL.1.maxLeafSize
    (circuitPackBudget leL.1) (qListSize (circuitDefList leL.1 bL)) M
    ((proveLePoly body (t₁.subst σ) (t₂.subst σ)).eval M) (atomDualPoly t₁ t₂)
    (Nat.le_trans (Nat.le_add_right _ 60) hbL.1) (Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom m₁ env₁ hA₁))
    (qListSize_circuitDefListAux_le bL leL.1.gatesRev) hbL.2.2.2 Γ
    (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ) :: Δ)
    (circuitDefList leL.1 bL) (translateLePol true m₁ env₁ t₁ t₂) (.fvar (bL + leL.2))
    (circuitDefListAux_length bL leL.1.gatesRev) (Nat.le_refl _) rfl)
    (polyCost_mono hBwdLe _ _))

/-- **Bidirectional Atomic Inequality Substitution Equivalence (`g1StarB_le_subst_equiv`):**
Under a `SubstOracle σ pσ`, proves both `⟦t₁[σ] ≤ t₂[σ]⟧^+ ⊢ ⟦t₁ ≤ t₂⟧^+` and
`⟦t₁ ≤ t₂⟧^+ ⊢ ⟦t₁[σ] ≤ t₂[σ]⟧^+` in `G_1^*` with uniform polynomial budget `leSubstEquivPoly`. -/
def g1StarB_le_subst_equiv {ctx₁ ctx₂ : Nat}
    {σ : Fin ctx₁ → PV1Term false ctx₂} {pσ : PolyBound}
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (t₁ t₂ : PV1Term false ctx₁) {Γ Δ : List QForm}
    (o : SubstOracle σ pσ m₁ env₁ m₂ env₂ M Γ) :
    GStarBounded 1 (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ) :: Γ)
      (translateLePol true m₁ env₁ t₁ t₂ :: Δ)
      (polyCost ((leSubstEquivPoly σ pσ t₁ t₂).eval M)
        (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ) :: Γ)
        (translateLePol true m₁ env₁ t₁ t₂ :: Δ)) ×
    GStarBounded 1 (translateLePol true m₁ env₁ t₁ t₂ :: Γ)
      (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ) :: Δ)
      (polyCost ((leSubstEquivPoly σ pσ t₁ t₂).eval M)
        (translateLePol true m₁ env₁ t₁ t₂ :: Γ)
        (translateLePol true m₂ env₂ (t₁.subst σ) (t₂.subst σ) :: Δ)) :=
  ⟨g1StarB_le_subst_fwd env₁ env₂ hA₁ hA₂ hM₁ hM₂ t₁ t₂ o,
   g1StarB_le_subst_bwd env₁ env₂ hA₁ hA₂ hM₁ hM₂ t₁ t₂ o⟩

/-- Local helper: derive `c` from an implication `(a ∧ b) → c` in `G_0^*` when `a, b ∈ Γ`
(direct sequent derivation, zero `decide` overhead). -/
private def g0StarB_mp_and_atoms' (a b c : QForm) (ha : IsQFree a = true) (hsa : qSize a = 1)
    (hb : IsQFree b = true) (hsb : qSize b = 1) (hc : IsQFree c = true) (hsc : qSize c = 1)
    {Γ Δ : List QForm} {P : Nat} (ma : a ∈ Γ) (mb : b ∈ Γ)
    (dImp : GStarBounded 0 Γ (.imp (.and a b) c :: Δ) (polyCost P Γ Δ)) :
    GStarBounded 0 Γ (c :: Δ) (polyCost (P + 80) Γ Δ) := by
  let qI := QForm.imp (.and a b) c
  have hQFI : IsQFree qI = true := by
    simp only [qI, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb hc ⊢
    exact ⟨⟨⟨ha.1, hb.1⟩, hc.1⟩, ⟨⟨ha.2, hb.2⟩, hc.2⟩⟩
  have hSzI : qSize qI ≤ 5 := by
    dsimp only [qI]; simp only [qSize, hsa, hsb, hsc]; decide
  have hSubR : ∀ x ∈ qI :: Δ, x ∈ qI :: c :: Δ := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h')
  let dImpW : GStarBounded 0 Γ (qI :: c :: Δ) (polyCost (P + 40) Γ (c :: Δ)) :=
    (dImp.subsetPoly (K := 0) (Q := 0) (fun _ h => h) hSubR
      (by simp only [List.length_cons]; omega)
      (by simp only [seqSize, qListSize]; omega)).mono (by
        have h1 : polyCost P Γ Δ ≤ polyCost P Γ (c :: Δ) := polyCost_mono_consR' P Γ Δ c
        have h2 : polyCost 32 Γ (qI :: c :: Δ) ≤ polyCost 38 Γ (c :: Δ) := by
          simpa only [List.nil_append, List.cons_append] using
            polyCost_ext_le (P₁ := 32) (P₂ := 38) (K := 1) (Q := 5) Γ (c :: Δ) [] [qI]
              (by simp) (by simp only [qListSize]; omega) (by omega) (by omega)
        have hSum := polyCost_add_self (P₁ := P) (P₂ := 38) Γ (c :: Δ)
        -- Actually use `P + 40`:
        exact Nat.le_trans (Nat.add_le_add h1 h2) (Nat.le_trans hSum (polyCost_mono (by omega) _ _)))
  let dAB : GStarBounded 0 Γ (.and a b :: c :: Δ) (polyCost 10 Γ (.and a b :: c :: Δ)) :=
    (gStarB_andR_poly a b (gStarB_ax_poly a ma List.mem_cons_self)
      (gStarB_ax_poly b mb List.mem_cons_self)).mono (polyCost_mono (by omega) _ _)
  let dMp : GStarBounded 0 (qI :: Γ) (c :: Δ) (polyCost 15 (qI :: Γ) (c :: Δ)) :=
    (gStarB_impL_poly (.and a b) c dAB
      (gStarB_ax_poly c List.mem_cons_self List.mem_cons_self)).mono (polyCost_mono (by omega) _ _)
  exact ((g0StarBCutPolyGen 5 hQFI hSzI dImpW dMp).dropRPoly
    (Rsz := 1) (Nat.le_of_eq hsc)).mono (polyCost_mono (by omega) Γ Δ)

private theorem const_le_bitLen_contra_arith (Peq N M Wterm S S2 S4 S5 : Nat)
    (h6S : 6 * S ≤ S2) (h6S2 : 6 * S2 ≤ S4) (h6S4 : 6 * S4 ≤ S5)
    (hNLeS : N + 4 ≤ S) (hMmax : M ≤ S) (hWS5 : Wterm ≤ 15000000 * S5) :
    Wterm +
      (Peq + (35000 * (N + 1) + 9000 + 14000 + 12000) + 8 * M + 3 + 32 + 1 + 2 +
        (49100 * (N + 1) + 14000 + 14000 + 14000 + 7100 + 80 + (15500 * (N + 1) + 40) + 1 + 5) +
        1 + 5) + 1 + 5 ≤ Peq + 15500000 * S5 := by
  omega

/-- **Width-Mismatch Contradiction for Sharply Bounded Indices (`g1StarB_const_le_bitLen_contra`):**
If `W_ref < y < 2 ^ Wy` and `bitLenTerm s` matches `bitLenTerm tRef` (where `termWidth mR tRef = W_ref`)
via a rank-`0` oracle `hEqBL`, then `translateLePol true (consBounds Wy mS) (consBitVec (bvConst Wy y) envS)
(.var 0) (bitLenTerm (s.rename Fin.succ)) :: Γ ⊢ Δ` is derivable in `G_1^*` with polynomial budget. -/
def g1StarB_const_le_bitLen_contra {ctxS ctxR : Nat}
    {mS : Fin ctxS → Nat} {mR : Fin ctxR → Nat}
    (envS : ∀ i : Fin ctxS, BitVecQ (mS i)) (envR : ∀ i : Fin ctxR, BitVecQ (mR i))
    (hAS : ∀ i, BitVecAtom (envS i)) (hAR : ∀ i, BitVecAtom (envR i))
    (s : PV1Term false ctxS) (tRef : PV1Term false ctxR)
    (Wy y : Nat) (hyLt : y < 2 ^ Wy) (hyGt : termWidth mR tRef < y)
    (Peq : Nat) {Γ Δ : List QForm}
    (hEqBL : ∀ {c₁ c₂ cTot₁ cTot₂ : QCircuit} {b₁ b₂ : Nat} {Γ' Δ' : List QForm} (B' : Nat),
      (compileTerm c₁ mS envS (bitLenTerm s)).circuit.Extends cTot₁ →
      (compileTerm c₂ mR envR (bitLenTerm tRef)).circuit.Extends cTot₂ →
      (∀ a ∈ Γ, a ∈ Γ') →
      (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec b₁ (compileTerm c₁ mS envS (bitLenTerm s)).wires)
          (circuitBitVec b₂ (compileTerm c₂ mR envR (bitLenTerm tRef)).wires) ++ Γ') Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost Peq Γ' Δ')) :
    GStarBounded 1
      (translateLePol true (consBounds Wy mS) (consBitVec (bvConst Wy y) envS)
        (.var 0) (bitLenTerm (s.rename Fin.succ)) :: Γ) Δ
      (polyCost (Peq + 20000000 * ((6 + Wy + termWidth mS s + 3 * termWidth mR tRef) *
        (6 + Wy + termWidth mS s + 3 * termWidth mR tRef) *
        (6 + Wy + termWidth mS s + 3 * termWidth mR tRef) *
        (6 + Wy + termWidth mS s + 3 * termWidth mR tRef) *
        (6 + Wy + termWidth mS s + 3 * termWidth mR tRef)) +
        30 * (circuitPackBudget (compileLeCircuit (consBounds Wy mS)
          (consBitVec (bvConst Wy y) envS) (.var 0) (bitLenTerm (s.rename Fin.succ))).1 +
          (compileLeCircuit (consBounds Wy mS)
            (consBitVec (bvConst Wy y) envS) (.var 0) (bitLenTerm (s.rename Fin.succ))).1.size) +
        30 * (circuitPackBudget (compileTerm QCircuit.empty mR envR (bitLenTerm tRef)).circuit +
          (compileTerm QCircuit.empty mR envR (bitLenTerm tRef)).circuit.size) + 100000)
        (translateLePol true (consBounds Wy mS) (consBitVec (bvConst Wy y) envS)
          (.var 0) (bitLenTerm (s.rename Fin.succ)) :: Γ) Δ) := by
  let mY := consBounds Wy mS
  let envY := consBitVec (bvConst Wy y) envS
  have hAY : ∀ i, BitVecAtom (envY i) := bitVecAtom_consBitVec (bitVecAtom_bvConst Wy y) hAS
  let Ws := termWidth mS s
  let Wr := termWidth mR tRef
  let N := Nat.max (Nat.max Wy (bitLen Wr)) (Nat.max Ws Wr) + 2
  let S := 6 + Wy + Ws + 3 * Wr
  have hBlWr : bitLen Wr ≤ Wr := bitLen_le_self Wr
  have hNLeS : N + 4 ≤ S := by
    have h1 : Nat.max Wy (bitLen Wr) ≤ Wy + Wr := Nat.max_le.mpr ⟨by omega, by omega⟩
    have h2 : Nat.max Ws Wr ≤ Ws + Wr := Nat.max_le.mpr ⟨by omega, by omega⟩
    have h3 : Nat.max (Nat.max Wy (bitLen Wr)) (Nat.max Ws Wr) ≤ Wy + Ws + Wr :=
      Nat.max_le.mpr ⟨by omega, by omega⟩
    dsimp only [N, S]; omega
  let leL := compileLeCircuit mY envY (.var 0) (bitLenTerm (s.rename Fin.succ))
  have hSpL := compileLeCircuit_spec (fun _ => false) mY envY
    (fun i => bitVecQFree_of_atom (hAY i)) (.var 0) (bitLenTerm (s.rename Fin.succ))
  let rY := compileTerm QCircuit.empty mY envY (.var 0)
  let rBLS := compileTerm rY.circuit mY envY (bitLenTerm (s.rename Fin.succ))
  let rRef := compileTerm QCircuit.empty mR envR tRef
  let rBLR := compileTerm QCircuit.empty mR envR (bitLenTerm tRef)
  have hSpBLR := compileTerm_spec (fun _ => false) mR envR
    (fun i => bitVecQFree_of_atom (hAR i)) (bitLenTerm tRef) QCircuit.empty
  have hW_BLS : termWidth mY (bitLenTerm (s.rename Fin.succ)) = Ws := by
    have h1 : termWidth mY (bitLenTerm (s.rename Fin.succ)) =
        termWidth mS (bitLenTerm s) := by
      rw [← bitLenTerm_rename]
      exact termWidth_rename Fin.succ mY (bitLenTerm s)
    rw [h1]
    change Nat.max 0 Ws = Ws
    exact Nat.zero_max Ws
  have hW_BLR : termWidth mR (bitLenTerm tRef) = Wr := by
    change Nat.max 0 Wr = Wr; exact Nat.zero_max Wr
  have hSzL := rY.circuit.size_le_of_extends rBLS.ext
  have eBLS : rBLS.circuit.Extends leL.1 :=
    rBLS.circuit.extends_of_logicExtends (addBvLeFlex rBLS.circuit rY.wires rBLS.wires
      (fun j => Nat.lt_of_lt_of_le (rY.lt j) hSzL) rBLS.lt).ext
  have eRY : rY.circuit.Extends leL.1 := rY.circuit.extends_trans rBLS.ext eBLS
  have hRenS := compileTerm_rename Fin.succ mY envY (bitLenTerm s) rY.circuit
  have hEqRenCirc : (compileTerm rY.circuit mS envS (bitLenTerm s)).circuit = rBLS.circuit := by
    dsimp only [rBLS]; rw [← bitLenTerm_rename]; exact hRenS.1.symm
  have eBLS_orig : (compileTerm rY.circuit mS envS (bitLenTerm s)).circuit.Extends leL.1 := by
    rwa [hEqRenCirc]
  let bL := freshBase leL.1 Γ Δ
  let Γ1 := .fvar (bL + leL.2) :: (circuitDefList leL.1 bL ++ Γ)
  have s01 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  let bR := freshBase rBLR.circuit Γ1 Δ
  let Γ2 := circuitDefList rBLR.circuit bR ++ Γ1
  have s12 : ∀ a ∈ Γ1, a ∈ Γ2 := fun _ h => List.mem_append_right _ h
  have s02 : ∀ a ∈ Γ, a ∈ Γ2 := fun _ h => s12 _ (s01 _ h)
  have hN_L : Nat.max (termWidth mY (.var 0)) (termWidth mY (bitLenTerm (s.rename Fin.succ))) ≤ N := by
    have hW0 : termWidth mY (.var 0) = Wy := rfl
    rw [hW0, hW_BLS]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left Wy (bitLen Wr))
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ 2)),
       Nat.le_trans (Nat.le_max_left Ws Wr)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ 2))⟩
  have hN_Mid : Nat.max (termWidth mR (bitLenTerm tRef)) (bitLen Wr) ≤ N := by
    rw [hW_BLR]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_right Ws Wr)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ 2)),
       Nat.le_trans (Nat.le_max_right Wy (bitLen Wr))
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ 2))⟩
  have hN_YRef : Nat.max Wy (bitLen Wr) ≤ N :=
    Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ 2)
  have hN_YBLR : Nat.max Wy (termWidth mR (bitLenTerm tRef)) ≤ N := by
    rw [hW_BLR]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left Wy (bitLen Wr))
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ 2)),
       Nat.le_trans (Nat.le_max_right Ws Wr)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_add_right _ 2))⟩
  have hN_Wr1 : Wr + 1 ≤ N :=
    Nat.add_le_add_right (Nat.le_trans (Nat.le_max_right Ws Wr) (Nat.le_max_right _ _)) 1
      |>.trans (Nat.le_succ _)
  let S2 := S * S; let S4 := S2 * S2; let S5 := S * S4
  have hS4_6 : 6 ≤ S := by dsimp only [S]; omega
  have hS2_36 : 36 ≤ S2 := Nat.mul_le_mul hS4_6 hS4_6
  have hS4_36 : 36 * S2 ≤ S4 := by
    have hm := Nat.mul_le_mul hS2_36 (Nat.le_refl S2)
    have hRe : S2 * S2 = S4 := rfl; rwa [hRe] at hm
  have hS5_6 : 6 * S4 ≤ S5 := Nat.mul_le_mul hS4_6 (Nat.le_refl S4)
  let dBody : GStarBounded 1 Γ2 Δ (polyCost (Peq + 18000000 * S5) Γ2 Δ) :=
    (g1StarB_withLeChain (bitVecAtom_circuitBitVec bR rBLR.wires)
      (bitVecAtom_bvConst (bitLen Wr) Wr) N (Peq + 17000000 * S5) hN_Mid (Γ := Γ2) (Δ := Δ)
      (fun {Γ3} s23 chMid =>
        (g1StarB_withLeChain (bitVecAtom_bvConst Wy y) (bitVecAtom_circuitBitVec bR rBLR.wires)
          N (Peq + 16000000 * S5) hN_YBLR (Γ := Γ3) (Δ := Δ)
          (fun {Γ4} s34 chYBLR =>
            (g1StarB_withLeChain (bitVecAtom_bvConst Wy y) (bitVecAtom_bvConst (bitLen Wr) Wr)
              N (Peq + 15500000 * S5) hN_YRef (Γ := Γ4) (Δ := Δ)
              (fun {Γ5} s45 chYRef => by
                have s25 : ∀ a ∈ Γ2, a ∈ Γ5 := fun _ h => s45 _ (s34 _ (s23 _ h))
                have s15 : ∀ a ∈ Γ1, a ∈ Γ5 := fun _ h => s25 _ (s12 _ h)
                have s05 : ∀ a ∈ Γ, a ∈ Γ5 := fun _ h => s15 _ (s01 _ h)
                -- 1. Prove `chMid.wire N` (`|tRef| ≤ Wr`) in `G_1^*` via `g1StarB_compileBitLen_le_width`!
                have eBLR : (compileFunc rRef.circuit bitLenFunc
                    (fun _ : Fin 1 => rRef.wires) (fun _ => rRef.lt)).circuit.Extends rBLR.circuit :=
                  ⟨[], rfl⟩
                let dMid := g1StarB_compileBitLen_le_width rRef.wires rRef.lt eBLR
                  (b := bR) (Γ := Γ5) (Δ := Δ)
                  (fun _ h => s25 _ (List.mem_append_left _ h)) hN_Wr1
                  (chMid.weaken (fun _ h => s45 _ (s34 _ h)))
                -- 2. Prove `chYBLR.wire N` (`y ≤ |tRef|`) in `G_0^*` from `leL` + `hEqBL`!
                let wBLS_orig := circuitBitVec bL (compileTerm rY.circuit mS envS (bitLenTerm s)).wires
                let wBLS := circuitBitVec bL rBLS.wires
                let wBLR := circuitBitVec bR rBLR.wires
                have hwBLS : BitVecAtom wBLS := bitVecAtom_circuitBitVec bL _
                have hwBLS_o : BitVecAtom wBLS_orig := bitVecAtom_circuitBitVec bL _
                have hwBLR : BitVecAtom wBLR := bitVecAtom_circuitBitVec bR _
                let Γ5A := bvEqList wBLS_orig wBLR ++ Γ5
                have s5A : ∀ a ∈ Γ5, a ∈ Γ5A := fun _ h => List.mem_append_right _ h
                let chL := leChain_compileLe mY envY (.var 0) (bitLenTerm (s.rename Fin.succ))
                  N hN_L bL Γ5A (fun _ h => s5A _ (s15 _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))))
                have hwL : chL.wire N = .fvar (bL + leL.2) :=
                  leChain_compileLe_wire_top mY envY (.var 0) (bitLenTerm (s.rename Fin.succ))
                    N hN_L bL Γ5A _
                have hInRY := mem_bvBitEq_addInputVec (bvConst Wy y) eRY (b := bL) (Γ := Γ5A)
                  (fun _ h => s5A _ (s15 _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))))
                have hBitEqS : ∀ k < Nat.max (termWidth mY (bitLenTerm (s.rename Fin.succ)))
                    (termWidth mR (bitLenTerm tRef)), bvBitEq wBLS wBLR k ∈ Γ5A := fun k hk => by
                  have hEqK : bvBitEq wBLS wBLR k = bvBitEq wBLS_orig wBLR k := by
                    dsimp only [bvBitEq, bitAt, wBLS, wBLS_orig, circuitBitVec, rBLS]
                    have hW1 : termWidth mY (bitLenTerm (s.rename Fin.succ)) =
                        termWidth mS (bitLenTerm s) := by
                      rw [← bitLenTerm_rename]; exact termWidth_rename Fin.succ mY (bitLenTerm s)
                    by_cases hks : k < termWidth mS (bitLenTerm s)
                    · have hks1 : k < termWidth mY (bitLenTerm (s.rename Fin.succ)) := by rwa [hW1]
                      simp only [hks, hks1, ↓reduceDIte]
                      have hrenW : (compileTerm rY.circuit mY envY
                          (bitLenTerm (s.rename Fin.succ))).wires ⟨k, hks1⟩ =
                          (compileTerm rY.circuit mS envS (bitLenTerm s)).wires ⟨k, hks⟩ :=
                        hRenS.2 k hks1 hks
                      exact congrArg (fun w => qIff (.fvar (bL + w)) _) hrenW
                    · have hks1 : ¬ k < termWidth mY (bitLenTerm (s.rename Fin.succ)) := by rwa [hW1]
                      simp only [hks, hks1, ↓reduceDIte]
                  rw [hEqK]
                  have hk' : k < Nat.max (termWidth mS (bitLenTerm s)) (termWidth mR (bitLenTerm tRef)) := by
                    have hW1 : termWidth mY (bitLenTerm (s.rename Fin.succ)) =
                        termWidth mS (bitLenTerm s) := by
                      rw [← bitLenTerm_rename]; exact termWidth_rename Fin.succ mY (bitLenTerm s)
                    rwa [← hW1]
                  exact List.mem_append_left _ (mem_accumList_of_lt _ hk')
                let dYBLR_leaf := (g0StarB_leCongr_mp (bitVecAtom_circuitBitVec bL rY.wires) hwBLS
                  (bitVecAtom_bvConst Wy y) hwBLR chL (chYBLR.weaken (fun _ h => s5A _ (s45 _ h)))
                  (hwL.symm ▸ s5A _ (s15 _ List.mem_cons_self))
                  (fun k hk => hInRY k hk) hBitEqS (Δ := Δ)).mono
                  (polyCost_mono_consR' _ _ Δ (chYBLR.wire N)) |>.toZeroAdd'
                let dYBLR := ((g0StarB_seq_bvEq hwBLS_o hwBLR
                  (fun B dB => hEqBL B eBLS_orig ⟨[], rfl⟩ s05
                    (fun _ h => s15 _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
                    (fun _ h => s25 _ (List.mem_append_left _ h)) dB)
                  dYBLR_leaf).ofZeroAdd'.dropRPoly (Rsz := 1)
                  (Nat.le_of_eq (chYBLR.wire_atom N (Nat.le_refl N)).2)).monoRank (Nat.zero_le 1)
                -- 3. Combine `chYBLR.wire N` and `chMid.wire N` -> `chYRef.wire N` -> contradiction!
                let Γ6 := chYBLR.wire N :: chMid.wire N :: Γ5
                have s56 : ∀ a ∈ Γ5, a ∈ Γ6 := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
                let dTrImp := g0StarB_leTrans (bitVecAtom_bvConst Wy y) hwBLR
                  (bitVecAtom_bvConst (bitLen Wr) Wr)
                  (chYBLR.weaken (fun _ h => s56 _ (s45 _ h)))
                  (chMid.weaken (fun _ h => s56 _ (s45 _ (s34 _ h))))
                  (chYRef.weaken s56) (Δ := Δ)
                let dYRef := g0StarB_mp_and_atoms' (chYBLR.wire N) (chMid.wire N) (chYRef.wire N)
                  (chYBLR.wire_atom N (Nat.le_refl N)).1 (chYBLR.wire_atom N (Nat.le_refl N)).2
                  (chMid.wire_atom N (Nat.le_refl N)).1 (chMid.wire_atom N (Nat.le_refl N)).2
                  (chYRef.wire_atom N (Nat.le_refl N)).1 (chYRef.wire_atom N (Nat.le_refl N)).2
                  List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self) dTrImp
                let dContra := g0StarB_le_bvConst_contra hyLt (lt_two_pow_bitLen Wr) hyGt hN_YRef
                  (chYRef.weaken (fun _ h => List.mem_cons_of_mem _ (s56 _ h))) List.mem_cons_self (Δ := Δ)
                let dRefCut := (g0StarBCutPolyGen 1 (chYRef.wire_atom N (Nat.le_refl N)).1
                  (Nat.le_of_eq (chYRef.wire_atom N (Nat.le_refl N)).2)
                  dYRef dContra).monoRank (Nat.zero_le 1)
                let dCut1 := gStarBCutQFreePoly 1 (chYBLR.wire_atom N (Nat.le_refl N)).1
                  (Nat.le_of_eq (chYBLR.wire_atom N (Nat.le_refl N)).2)
                  (dYBLR.subsetPoly (K := 0) (Q := 0) (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h)
                    (by simp only [List.length_cons]; omega) (by simp only [seqSize, qListSize]; omega)
                    |>.mono (by
                      have h1 : polyCost (Peq + ((N + 1) * (9000 + 14000 + 12000) + 9000 + 14000 + 12000) +
                          8 * Nat.max (termWidth mS (bitLenTerm s)) (termWidth mR (bitLenTerm tRef)) + 1 + 2)
                          Γ5 Δ ≤
                          polyCost (Peq + ((N + 1) * (9000 + 14000 + 12000) + 9000 + 14000 + 12000) +
                            8 * Nat.max (termWidth mS (bitLenTerm s)) (termWidth mR (bitLenTerm tRef)) + 3)
                            (chMid.wire N :: Γ5) (chYBLR.wire N :: Δ) :=
                        Nat.le_trans (polyCost_mono_consL' _ Γ5 Δ (chMid.wire N))
                          (polyCost_mono_consR' _ (chMid.wire N :: Γ5) Δ (chYBLR.wire N))
                      have h2 := polyCost_add_self
                        (P₁ := Peq + ((N + 1) * (9000 + 14000 + 12000) + 9000 + 14000 + 12000) +
                          8 * Nat.max (termWidth mS (bitLenTerm s)) (termWidth mR (bitLenTerm tRef)) + 3)
                        (P₂ := 32) (chMid.wire N :: Γ5) (chYBLR.wire N :: Δ)
                      exact Nat.le_trans (Nat.add_le_add_right h1 _) h2) |>.dropRPoly (Rsz := 1)
                      (Nat.le_of_eq (chYBLR.wire_atom N (Nat.le_refl N)).2))
                  dRefCut
                let dCut2 := gStarBCutQFreePoly 1 (chMid.wire_atom N (Nat.le_refl N)).1
                  (Nat.le_of_eq (chMid.wire_atom N (Nat.le_refl N)).2) dMid dCut1
                refine dCut2.mono (polyCost_mono ?_ Γ5 Δ)
                have hWS5 : (Wr + 1) * (15000000 * ((4 + Wr + bitLen Wr + N) * (4 + Wr + bitLen Wr + N) *
                    (4 + Wr + bitLen Wr + N) * (4 + Wr + bitLen Wr + N))) ≤ 15000000 * S5 := by
                  have hBase : 4 + Wr + bitLen Wr + N ≤ S := by
                    have h1 : Nat.max Wy (bitLen Wr) ≤ Wy + Wr := Nat.max_le.mpr ⟨by omega, by omega⟩
                    have h2 : Nat.max Ws Wr ≤ Ws + Wr := Nat.max_le.mpr ⟨by omega, by omega⟩
                    have h3 : Nat.max (Nat.max Wy (bitLen Wr)) (Nat.max Ws Wr) ≤ Wy + Ws + Wr :=
                      Nat.max_le.mpr ⟨by omega, by omega⟩
                    dsimp only [N, S]; omega
                  have h2 : (4 + Wr + bitLen Wr + N) * (4 + Wr + bitLen Wr + N) ≤ S2 :=
                    Nat.mul_le_mul hBase hBase
                  have h4 : (4 + Wr + bitLen Wr + N) * (4 + Wr + bitLen Wr + N) *
                      (4 + Wr + bitLen Wr + N) * (4 + Wr + bitLen Wr + N) ≤ S4 := by
                    have hm := Nat.mul_le_mul h2 h2
                    have hRe : (4 + Wr + bitLen Wr + N) * (4 + Wr + bitLen Wr + N) *
                        ((4 + Wr + bitLen Wr + N) * (4 + Wr + bitLen Wr + N)) =
                        (4 + Wr + bitLen Wr + N) * (4 + Wr + bitLen Wr + N) *
                          (4 + Wr + bitLen Wr + N) * (4 + Wr + bitLen Wr + N) := by
                      rw [← Nat.mul_assoc]
                    rw [hRe] at hm; exact hm
                  have hm := Nat.mul_le_mul (by dsimp only [S]; omega : Wr + 1 ≤ S)
                    (Nat.mul_le_mul_left 15000000 h4)
                  have hRe : S * (15000000 * S4) = 15000000 * S5 := by
                    dsimp only [S5]; rw [Nat.mul_left_comm S 15000000 S4]
                  rwa [hRe] at hm
                have hTr1 : (N + 1) * (14000 + 14000 + 14000 + 7100) = 49100 * (N + 1) :=
                  Nat.mul_comm _ _
                have hC1 : (N + 1) * (9000 + 14000 + 12000) = 35000 * (N + 1) := Nat.mul_comm _ _
                have hCo1 : (N + 1) * (14000 + 1500) = 15500 * (N + 1) := Nat.mul_comm _ _
                have hMmax : Nat.max (termWidth mS (bitLenTerm s)) (termWidth mR (bitLenTerm tRef)) ≤ S := by
                  have h1 : termWidth mS (bitLenTerm s) = Ws := by
                    change Nat.max 0 Ws = Ws; exact Nat.zero_max Ws
                  rw [h1, hW_BLR]
                  exact Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩
                have hS6 : 6 ≤ S := by dsimp only [S]; omega
                have h6S : 6 * S ≤ S2 := Nat.mul_le_mul hS6 (Nat.le_refl S)
                have h6S2 : 6 * S2 ≤ S4 := Nat.mul_le_mul (Nat.le_trans (by decide : 6 ≤ 36) hS2_36) (Nat.le_refl S2)
                have h6S4 : 6 * S4 ≤ S5 := Nat.mul_le_mul hS6 (Nat.le_refl S4)
                rw [hTr1, hC1, hCo1]
                exact const_le_bitLen_contra_arith Peq N
                  (Nat.max (termWidth mS (bitLenTerm s)) (termWidth mR (bitLenTerm tRef)))
                  ((Wr + 1) * (15000000 * ((4 + Wr + bitLen Wr + N) * (4 + Wr + bitLen Wr + N) *
                    (4 + Wr + bitLen Wr + N) * (4 + Wr + bitLen Wr + N))))
                  S S2 S4 S5 h6S h6S2 h6S4 hNLeS hMmax hWS5)).mono (polyCost_mono (by
                  have hS6 : 6 ≤ S := by dsimp only [S]; omega
                  have h6S : 6 * S ≤ S2 := Nat.mul_le_mul hS6 (Nat.le_refl S)
                  have h6S2 : 6 * S2 ≤ S4 := Nat.mul_le_mul (Nat.le_trans (by decide : 6 ≤ 36) hS2_36) (Nat.le_refl S2)
                  have h6S4 : 6 * S4 ≤ S5 := Nat.mul_le_mul hS6 (Nat.le_refl S4)
                  have hAux : ∀ a b c d : Nat, 6 * a ≤ b → 6 * b ≤ c → 6 * c ≤ d →
                      N + 4 ≤ a → Peq + 15500000 * d + 3000 * (N + 1) + 5000 ≤ Peq + 16000000 * d := by
                    intros; omega
                  exact hAux S S2 S4 S5 h6S h6S2 h6S4 hNLeS) _ _))).mono
          (polyCost_mono (by
            have hS6 : 6 ≤ S := by dsimp only [S]; omega
            have h6S : 6 * S ≤ S2 := Nat.mul_le_mul hS6 (Nat.le_refl S)
            have h6S2 : 6 * S2 ≤ S4 := Nat.mul_le_mul (Nat.le_trans (by decide : 6 ≤ 36) hS2_36) (Nat.le_refl S2)
            have h6S4 : 6 * S4 ≤ S5 := Nat.mul_le_mul hS6 (Nat.le_refl S4)
            have hAux : ∀ a b c d : Nat, 6 * a ≤ b → 6 * b ≤ c → 6 * c ≤ d →
                N + 4 ≤ a → Peq + 16000000 * d + 3000 * (N + 1) + 5000 ≤ Peq + 17000000 * d := by
              intros; omega
            exact hAux S S2 S4 S5 h6S h6S2 h6S4 hNLeS) _ _))).mono
      (polyCost_mono (by
        have hS6 : 6 ≤ S := by dsimp only [S]; omega
        have h6S : 6 * S ≤ S2 := Nat.mul_le_mul hS6 (Nat.le_refl S)
        have h6S2 : 6 * S2 ≤ S4 := Nat.mul_le_mul (Nat.le_trans (by decide : 6 ≤ 36) hS2_36) (Nat.le_refl S2)
        have h6S4 : 6 * S4 ≤ S5 := Nat.mul_le_mul hS6 (Nat.le_refl S4)
        have hAux : ∀ a b c d : Nat, 6 * a ≤ b → 6 * b ≤ c → 6 * c ≤ d →
            N + 4 ≤ a → Peq + 17000000 * d + 3000 * (N + 1) + 5000 ≤ Peq + 18000000 * d := by
          intros; omega
        exact hAux S S2 S4 S5 h6S h6S2 h6S4 hNLeS) _ _)
  let dElimR := g1StarB_elimCircuitDef_auto rBLR.circuit Γ1 Δ _ (hSpBLR.2.2.1 rfl) dBody
  have hMlR : rBLR.circuit.maxLeafSize ≤ 1 := by
    have h := hSpBLR.2.2.2.2
    have hE := envMaxQSize_of_atom mR envR hAR
    have h0 : QCircuit.empty.maxLeafSize = 1 := rfl
    rw [h0] at h
    exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_refl 1, hE⟩)
  let pR := circuitPackBudget rBLR.circuit + rBLR.circuit.size
  let dElimR' : GStarBounded 1 Γ1 Δ (polyCost (Peq + 18000000 * S5 + 30 * pR + 40) Γ1 Δ) :=
    dElimR.mono (elimCircuit_polyCost_arith rBLR.circuit.size rBLR.circuit.maxLeafSize
      (circuitPackBudget rBLR.circuit) (qListSize (circuitDefList rBLR.circuit bR)) 0
      (Peq + 18000000 * S5) (PolyBound.const pR)
      (by rw [PolyBound.eval_const]; dsimp only [pR]; omega) hMlR
      (qListSize_circuitDefListAux_le bR rBLR.circuit.gatesRev)
      (by rw [PolyBound.eval_const]; dsimp only [pR]; omega) Γ1 Δ
      (circuitDefList rBLR.circuit bR) (circuitDefListAux_length bR rBLR.circuit.gatesRev)
      (Nat.le_refl _)) |>.mono (polyCost_mono (by rw [PolyBound.eval_const]; omega) Γ1 Δ)
  let dUnp := g1StarB_unpackSigmaL_auto leL.1 leL.2 Γ Δ _ hSpL.1 hSpL.2.2.1 dElimR'
  have hMlL : leL.1.maxLeafSize ≤ 1 := Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom mY envY hAY)
  let pL := circuitPackBudget leL.1 + leL.1.size
  refine dUnp.mono (Nat.le_trans (unpack_polyCost_arith leL.1.size leL.1.maxLeafSize
    (circuitPackBudget leL.1) (qListSize (circuitDefList leL.1 bL)) 0
    (Peq + 18000000 * S5 + 30 * pR + 40) (PolyBound.const pL)
    (by rw [PolyBound.eval_const]; dsimp only [pL]; omega) hMlL
    (qListSize_circuitDefListAux_le bL leL.1.gatesRev)
    (by rw [PolyBound.eval_const]; dsimp only [pL]; omega) Γ Δ
    (circuitDefList leL.1 bL)
    (translateLePol true mY envY (.var 0) (bitLenTerm (s.rename Fin.succ))) (.fvar (bL + leL.2))
    (circuitDefListAux_length bL leL.1.gatesRev) (Nat.le_refl _) rfl)
    (polyCost_mono (by
      rw [PolyBound.eval_const]
      have hS5Eq : S5 = S * S * S * S * S := by
        dsimp only [S5, S4, S2]; simp only [Nat.mul_assoc]
      rw [hS5Eq]
      dsimp only [S, pR, pL, Ws, Wr, rBLR, leL, mY, envY]
      omega) _ _))

/-! ## Section 2: Bounded Existential (`.exB`) Pack/Unpack & Width-Truncation Context -/

/-- Truncate an atomic `W₂`-bit vector to its low `W₁` bits (padding with `.bot` if `W₁ > W₂`). -/
def truncBitVec {W₂ : Nat} (u : BitVecQ W₂) (W₁ : Nat) : BitVecQ W₁ :=
  fun j => bitAt u j.val

/-- `truncBitVec u W₁` preserves atomicity (`BitVecAtom`). -/
theorem bitVecAtom_truncBitVec {W₂ : Nat} {u : BitVecQ W₂} (hu : BitVecAtom u) (W₁ : Nat) :
    BitVecAtom (truncBitVec u W₁) :=
  fun j => ⟨isQFree_bitAt hu j.val, qSize_bitAt hu j.val⟩

/-- `bitAt (truncBitVec u W₁) k` agrees with `bitAt u k` for `k < W₁` and equals `.bot` otherwise. -/
theorem bitAt_truncBitVec {W₂ : Nat} (u : BitVecQ W₂) (W₁ k : Nat) :
    bitAt (truncBitVec u W₁) k = if k < W₁ then bitAt u k else .bot := by
  dsimp only [bitAt, truncBitVec]
  by_cases h1 : k < W₁
  · simp only [h1, ↓reduceDIte, ↓reduceIte]
  · simp only [h1, ↓reduceDIte, ↓reduceIte]

/-- Evaluation of `listSubst (varRange b W) ((List.finRange W).map w)` on variables `< b` and in
`[b, b + W)`. -/
private theorem listSubst_varRange_map :
    ∀ (W b : Nat) (w : BitVecQ W),
      (∀ u < b, listSubst (varRange b W) ((List.finRange W).map w) u = .fvar u) ∧
      (∀ j : Fin W, listSubst (varRange b W) ((List.finRange W).map w) (b + j.val) = w j)
  | 0, b, _ => ⟨fun _ _ => rfl, fun j => Fin.elim0 j⟩
  | W + 1, b, w => by
      have ih := listSubst_varRange_map W (b + 1) (fun j : Fin W => w j.succ)
      have hMap : (List.finRange (W + 1)).map w = w 0 :: (List.finRange W).map (fun j => w j.succ) := by
        rw [List.finRange_succ, List.map_cons, List.map_map]; rfl
      refine ⟨fun u hu => ?_, fun j => ?_⟩
      · rw [varRange_succ, hMap]
        dsimp only [listSubst]
        have hne : u ≠ b := Nat.ne_of_lt hu
        simp only [hne, ↓reduceIte]
        exact ih.1 u (Nat.lt_succ_of_lt hu)
      · rw [varRange_succ, hMap]
        dsimp only [listSubst]
        cases j using Fin.cases with
        | zero => simp only [Fin.val_zero, Nat.add_zero, ↓reduceIte]
        | succ j' =>
            have hne : b + (j'.val + 1) ≠ b := by omega
            simp only [Fin.val_succ, hne, ↓reduceIte]
            have heq : b + (j'.val + 1) = (b + 1) + j'.val := by omega
            rw [heq]; exact ih.2 j'

/-- Shifting `[base, base + W)` to `[bNew, bNew + W)` maps `consBitVec (bvFVars base W) env` to
`consBitVec (bvFVars bNew W) env` whenever `envMaxFVar m env ≤ base ≤ bNew`. -/
private theorem renameFVar_shiftBlock_consBitVec {ctx W : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (base bNew : Nat)
    (hEnv : envMaxFVar m env ≤ base) :
    (fun (i : Fin (ctx + 1)) (j : Fin (consBounds W m i)) =>
      renameFVar (shiftBlock base bNew W) (consBitVec (bvFVars base W) env i j)) =
      consBitVec (bvFVars bNew W) env := by
  funext i
  cases i using Fin.cases with
  | zero =>
      funext j
      change QForm.fvar (shiftBlock base bNew W (base + j.val)) = QForm.fvar (bNew + j.val)
      dsimp only [shiftBlock]
      have h1 : base ≤ base + j.val := Nat.le_add_right _ _
      have h2 : base + j.val < base + W := Nat.add_lt_add_left j.isLt base
      simp only [h1, h2, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
  | succ i' =>
      funext j
      change substFVar (fun u => .fvar (shiftBlock base bNew W u)) (env i' j) = env i' j
      have hEq : substFVar (fun u => .fvar (shiftBlock base bNew W u)) (env i' j) =
          substFVar QForm.fvar (env i' j) := by
        apply substFVar_congr
        intro u hu
        have hlt : u < base := Nat.lt_of_lt_of_le (lt_envMaxFVar m env i' j hu) hEnv
        dsimp only [shiftBlock]
        have hnot : ¬ (base ≤ u ∧ u < base + W) := fun h => Nat.not_lt_of_ge h.1 hlt
        simp only [hnot, ↓reduceIte]
      rw [hEq, substFVar_id]

/-- Substituting `varRange bNew W ↦ w` maps `consBitVec (bvFVars bNew W) env` to
`consBitVec w env` whenever `envMaxFVar m env ≤ bNew`. -/
private theorem substFVar_listSubst_consBitVec {ctx W : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (w : BitVecQ W) (bNew : Nat)
    (hEnv : envMaxFVar m env ≤ bNew) :
    (fun (i : Fin (ctx + 1)) (j : Fin (consBounds W m i)) =>
      substFVar (listSubst (varRange bNew W) ((List.finRange W).map w))
        (consBitVec (bvFVars bNew W) env i j)) =
      consBitVec w env := by
  have hLS := listSubst_varRange_map W bNew w
  funext i
  cases i using Fin.cases with
  | zero =>
      funext j
      change listSubst (varRange bNew W) ((List.finRange W).map w) (bNew + j.val) = w j
      exact hLS.2 j
  | succ i' =>
      funext j
      change substFVar (listSubst (varRange bNew W) ((List.finRange W).map w)) (env i' j) = env i' j
      have hEq : substFVar (listSubst (varRange bNew W) ((List.finRange W).map w)) (env i' j) =
          substFVar QForm.fvar (env i' j) := by
        apply substFVar_congr
        intro u hu
        exact hLS.1 u (Nat.lt_of_lt_of_le (lt_envMaxFVar m env i' j hu) hEnv)
      rw [hEq, substFVar_id]

/-- Alpha-equivalence of `translateBussFormPol true m env (.exB t φ)` under shifting the witness
block from `envMaxFVar m env` to any `bNew ≥ envMaxFVar m env`. -/
private theorem exB_shiftBlock_eq {ctx : Nat} (m : Fin ctx → Nat)
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (t : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (bNew : Nat) (hb : envMaxFVar m env ≤ bNew) :
    let W := termWidth m t
    let mY := consBounds W m
    let envNew := consBitVec (bvFVars bNew W) env
    closeExVars (varRange bNew W) (.and
      (translateLePol true mY envNew (.var 0) (t.rename Fin.succ))
      (translateBussFormPol true mY envNew φ)) =
    translateBussFormPol true m env (.exB t φ) := by
  let W := termWidth m t
  let base := envMaxFVar m env
  let mY := consBounds W m
  let env0 := consBitVec (bvFVars base W) env
  let envNew := consBitVec (bvFVars bNew W) env
  have hQF0 : ∀ i, BitVecQFree (env0 i) := fun i =>
    bitVecQFree_of_atom (bitVecAtom_consBitVec (bitVecAtom_bvFVars base W) hA i)
  have hEnvMax : envMaxFVar mY env0 ≤ base + W := by
    change Nat.max (maxFVarBitVec (bvFVars base W)) (envMaxFVar m env) ≤ base + W
    have h1 : maxFVarBitVec (bvFVars base W) ≤ base + W := by
      have hgen : ∀ (k b0 : Nat), maxFVarBitVec (bvFVars b0 k) ≤ b0 + k := by
        intro k; induction k with
        | zero => intro _; exact Nat.zero_le _
        | succ k' ih =>
            intro b0
            change Nat.max (b0 + 0 + 1) (maxFVarBitVec (fun j : Fin k' => bvFVars b0 (k' + 1) j.succ)) ≤
              b0 + (k' + 1)
            have hSub : (fun j : Fin k' => bvFVars b0 (k' + 1) j.succ) = bvFVars (b0 + 1) k' := by
              funext j; dsimp only [bvFVars]; congr 1; simp only [Fin.val_succ]; omega
            rw [hSub]
            exact Nat.max_le.mpr ⟨by omega, Nat.le_trans (ih (b0 + 1)) (by omega)⟩
      exact hgen W base
    exact Nat.max_le.mpr ⟨h1, Nat.le_add_right base W⟩
  let body0 := QForm.and (translateLePol true mY env0 (.var 0) (t.rename Fin.succ))
    (translateBussFormPol true mY env0 φ)
  have hRenBody : renameFVar (shiftBlock base bNew W) body0 =
      .and (translateLePol true mY envNew (.var 0) (t.rename Fin.succ))
        (translateBussFormPol true mY envNew φ) := by
    have hL := renameFVar_translateBussFormPol (shiftBlock base bNew W)
      (.le (.var 0) (t.rename Fin.succ)) true mY env0 hQF0
    have hR := renameFVar_translateBussFormPol (shiftBlock base bNew W) φ true mY env0 hQF0
    have hEnvEq := renameFVar_shiftBlock_consBitVec (W := W) m env base bNew (Nat.le_refl base)
    dsimp only [body0]
    change QForm.and (renameFVar (shiftBlock base bNew W) (translateLePol true mY env0 (.var 0) (t.rename Fin.succ)))
      (renameFVar (shiftBlock base bNew W) (translateBussFormPol true mY env0 φ)) = _
    dsimp only [translateBussFormPol] at hL hR
    rw [hL, hR, hEnvEq]
  dsimp only
  rw [← hRenBody]
  refine closeExVars_shiftBlock_eq base bNew W body0 ?_ ?_
  · intro u hu
    have hlt : u < base + W := by
      dsimp only [body0, usesVarQ] at hu
      rcases Bool.or_eq_true_iff.mp hu with h1 | h2
      · exact Nat.lt_of_lt_of_le
          (usesVarQ_translateBussFormPol_lt (.le (.var 0) (t.rename Fin.succ)) true mY env0 hQF0
            (show usesVarQ u (translateBussFormPol true mY env0 (.le (.var 0) (t.rename Fin.succ))) = true from h1))
          hEnvMax
      · exact Nat.lt_of_lt_of_le (usesVarQ_translateBussFormPol_lt φ true mY env0 hQF0 h2) hEnvMax
    by_cases hltB : u < base
    · exact Or.inl hltB
    · exact Or.inr ⟨Nat.le_of_not_lt hltB, hlt⟩
  · intro u _ hlt; exact Nat.lt_of_lt_of_le hlt hb

/-- **Left-Unpacking for Bounded Existential `.exB` in `G_1^*` (`g1StarB_unpackExBL`):**
Eliminates the `termWidth m t`-bit existential block of `translateBussFormPol true m env (.exB t φ)`
on the LHS into fresh witness bits `bvFVars bNew W` with linear overhead `+ (W + 8)`. -/
def g1StarB_unpackExBL {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (t : PV1Term false ctx) (φ : BussForm (ctx + 1)) {Γ Δ : List QForm} {PCont : Nat}
    (dCont :
      let W := termWidth m t
      let bNew := Nat.max (envMaxFVar m env) (Nat.max (listMaxFVar Γ) (listMaxFVar Δ))
      let mY := consBounds W m
      let envNew := consBitVec (bvFVars bNew W) env
      GStarBounded 1
        (translateLePol true mY envNew (.var 0) (t.rename Fin.succ) ::
          translateBussFormPol true mY envNew φ :: Γ) Δ
        (polyCost PCont
          (translateLePol true mY envNew (.var 0) (t.rename Fin.succ) ::
            translateBussFormPol true mY envNew φ :: Γ) Δ)) :
    GStarBounded 1 (translateBussFormPol true m env (.exB t φ) :: Γ) Δ
      (polyCost (PCont + termWidth m t + 8)
        (translateBussFormPol true m env (.exB t φ) :: Γ) Δ) := by
  let W := termWidth m t
  let bNew := Nat.max (envMaxFVar m env) (Nat.max (listMaxFVar Γ) (listMaxFVar Δ))
  let mY := consBounds W m
  let envNew := consBitVec (bvFVars bNew W) env
  let guard := translateLePol true mY envNew (.var 0) (t.rename Fin.succ)
  let body := translateBussFormPol true mY envNew φ
  have hQFNew : ∀ i, BitVecQFree (envNew i) := fun i =>
    bitVecQFree_of_atom (bitVecAtom_consBitVec (bitVecAtom_bvFVars bNew W) hA i)
  have hlc : lcQ 0 (.and guard body) = true := by
    have h1 := lcQ_translateBussFormPol (.le (.var 0) (t.rename Fin.succ)) true mY envNew hQFNew
    have h2 := lcQ_translateBussFormPol φ true mY envNew hQFNew
    dsimp only [translateBussFormPol] at h1
    simp only [lcQ, guard, body, h1, h2, Bool.and_self]
  let dAnd := gStarB_andL_poly2 guard body dCont
  have hFrΓ : ∀ v ∈ varRange bNew W, ∀ g ∈ Γ, usesVarQ v g = false := fun v hv g hg =>
    usesVarQ_false_of_listMaxFVar_le
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) g hg v
      (mem_varRange_iff.mp hv).1
  have hFrΔ : ∀ v ∈ varRange bNew W, ∀ d ∈ Δ, usesVarQ v d = false := fun v hv d hd =>
    usesVarQ_false_of_listMaxFVar_le
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) d hd v
      (mem_varRange_iff.mp hv).1
  let dEx := gStarMultiExL hlc (varRange bNew W) hFrΓ hFrΔ dAnd.proof
  have hEqEx : closeExVars (varRange bNew W) (.and guard body) =
      translateBussFormPol true m env (.exB t φ) :=
    exB_shiftBlock_eq m env hA t φ bNew (Nat.le_max_left _ _)
  refine ⟨gStarCastL (congrArg (· :: Γ) hEqEx) dEx, ?_⟩
  rw [gStarSize_castL]
  have hSz := gStarMultiExL_size hlc (varRange bNew W) hFrΓ hFrΔ dAnd.proof
  have hVLen : (varRange bNew W).length = W := by simp [varRange]
  rw [hVLen] at hSz
  have hQLe : qSize (.and guard body) ≤ qSize (translateBussFormPol true m env (.exB t φ)) := by
    rw [← hEqEx, qSize_closeExVars, hVLen]; omega
  have hSeqLe : seqSize (.and guard body :: Γ) Δ ≤
      seqSize (translateBussFormPol true m env (.exB t φ) :: Γ) Δ := by
    simp only [seqSize, qListSize]; omega
  have hD1 : gStarSize dAnd.proof ≤
      polyCost (PCont + 2) (translateBussFormPol true m env (.exB t φ) :: Γ) Δ := by
    refine Nat.le_trans dAnd.size_le ?_
    dsimp only [polyCost]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.le_refl _)) (by omega)
  have hD2 : W * (seqSize (.and guard body :: Γ) Δ + W) ≤
      polyCost (W + 1) (translateBussFormPol true m env (.exB t φ) :: Γ) Δ := by
    dsimp only [polyCost]
    have h1 : 1 ≤ ((translateBussFormPol true m env (.exB t φ) :: Γ).length + Δ.length + (W + 1) + 20) ^ 2 :=
      one_le_sq_add20 _
    have h2 : W ≤ (W + 1) * ((translateBussFormPol true m env (.exB t φ) :: Γ).length +
        Δ.length + (W + 1) + 20) ^ 2 := by
      have hm := Nat.mul_le_mul (Nat.le_succ W) h1
      rw [Nat.mul_one] at hm; exact hm
    exact Nat.mul_le_mul h2 (by omega)
  have hSum := polyCost_add_self (P₁ := PCont + 2) (P₂ := W + 1)
    (translateBussFormPol true m env (.exB t φ) :: Γ) Δ
  exact Nat.le_trans hSz
    (Nat.le_trans (Nat.add_le_add hD1 hD2) (Nat.le_trans hSum (polyCost_mono (by omega) _ _)))

/-- **Right-Packing for Bounded Existential `.exB` in `G_1^*` (`g1StarB_packExBR`):**
Introduces `translateBussFormPol true m env (.exB t φ)` on the RHS from any atomic witness vector
`w : BitVecQ (termWidth m t)` proving both `w ≤ t` and `φ(w)`, with linear overhead `+ (W + 8)`. -/
def g1StarB_packExBR {ctx : Nat} {m : Fin ctx → Nat}
    (env : ∀ i : Fin ctx, BitVecQ (m i)) (hA : ∀ i, BitVecAtom (env i))
    (t : PV1Term false ctx) (φ : BussForm (ctx + 1))
    (w : BitVecQ (termWidth m t)) (hw : BitVecAtom w)
    {Γ Δ : List QForm} {P₁ P₂ : Nat}
    (dGuard : GStarBounded 1 Γ
      (translateLePol true (consBounds (termWidth m t) m) (consBitVec w env)
        (.var 0) (t.rename Fin.succ) :: Δ)
      (polyCost P₁ Γ
        (translateLePol true (consBounds (termWidth m t) m) (consBitVec w env)
          (.var 0) (t.rename Fin.succ) :: Δ)))
    (dBody : GStarBounded 1 Γ
      (translateBussFormPol true (consBounds (termWidth m t) m) (consBitVec w env) φ :: Δ)
      (polyCost P₂ Γ
        (translateBussFormPol true (consBounds (termWidth m t) m) (consBitVec w env) φ :: Δ))) :
    GStarBounded 1 Γ (translateBussFormPol true m env (.exB t φ) :: Δ)
      (polyCost (P₁ + P₂ + termWidth m t + 10) Γ
        (translateBussFormPol true m env (.exB t φ) :: Δ)) := by
  let W := termWidth m t
  let bNew := Nat.max (envMaxFVar m env)
    (Nat.max (maxFVarBitVec w) (Nat.max (listMaxFVar Γ) (listMaxFVar Δ)))
  let mY := consBounds W m
  let envNew := consBitVec (bvFVars bNew W) env
  let guardN := translateLePol true mY envNew (.var 0) (t.rename Fin.succ)
  let bodyN := translateBussFormPol true mY envNew φ
  let guardW := translateLePol true mY (consBitVec w env) (.var 0) (t.rename Fin.succ)
  let bodyW := translateBussFormPol true mY (consBitVec w env) φ
  have hQFNew : ∀ i, BitVecQFree (envNew i) := fun i =>
    bitVecQFree_of_atom (bitVecAtom_consBitVec (bitVecAtom_bvFVars bNew W) hA i)
  have hlc : lcQ 0 (.and guardN bodyN) = true := by
    have h1 := lcQ_translateBussFormPol (.le (.var 0) (t.rename Fin.succ)) true mY envNew hQFNew
    have h2 := lcQ_translateBussFormPol φ true mY envNew hQFNew
    dsimp only [translateBussFormPol] at h1
    simp only [lcQ, guardN, bodyN, h1, h2, Bool.and_self]
  let ws : List QForm := (List.finRange W).map w
  have hLen : (varRange bNew W).length = ws.length := by simp [varRange, ws]
  have hNd : (varRange bNew W).Nodup := nodup_varRange bNew W
  have hWQF : ∀ x ∈ ws, IsQFree x = true := fun x hx => by
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact (hw j).1
  have hWSz : ∀ x ∈ ws, qSize x ≤ 1 := fun x hx => by
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩; exact Nat.le_of_eq (hw j).2
  have hWFr : ∀ x ∈ ws, ∀ v ∈ varRange bNew W, usesVarQ v x = false := fun x hx v hv => by
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    cases h : usesVarQ v (w j) with
    | false => rfl
    | true =>
        have hlt : v < maxFVarBitVec w := lt_maxFVarBitVec w j h
        have hge : maxFVarBitVec w ≤ v :=
          Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
            (mem_varRange_iff.mp hv).1
        omega
  have hLSQF : ∀ u, IsQFree (listSubst (varRange bNew W) ws u) = true := fun u => by
    have hgen : ∀ (vs' : List Nat) (ws' : List QForm),
        (∀ x ∈ ws', IsQFree x = true) → IsQFree (listSubst vs' ws' u) = true := by
      intro vs'; induction vs' with
      | nil => intro _ _; rfl
      | cons v' rest ih =>
          intro ws' hq
          cases ws' with
          | nil => rfl
          | cons y ys =>
              dsimp only [listSubst]
              split
              · exact hq y List.mem_cons_self
              · exact ih ys (fun x hx => hq x (List.mem_cons_of_mem _ hx))
    exact hgen (varRange bNew W) ws hWQF
  have hSubEq : substFVar (listSubst (varRange bNew W) ws) (.and guardN bodyN) = .and guardW bodyW := by
    have hL := substFVar_translateBussFormPol (listSubst (varRange bNew W) ws) hLSQF
      (.le (.var 0) (t.rename Fin.succ)) true mY envNew hQFNew
    have hR := substFVar_translateBussFormPol (listSubst (varRange bNew W) ws) hLSQF
      φ true mY envNew hQFNew
    have hEnvEq := substFVar_listSubst_consBitVec m env w bNew (Nat.le_max_left _ _)
    dsimp only [substFVar, guardN, bodyN, guardW, bodyW]
    dsimp only [translateBussFormPol] at hL hR
    rw [hL, hR, hEnvEq]
  let dAnd := gStarB_andR_poly guardW bodyW dGuard dBody
  let dEx := gStarMultiExR (varRange bNew W) ws (.and guardN bodyN) hLen hNd hWQF hWFr hlc
    (gStarCastR (congrArg (· :: Δ) hSubEq.symm) dAnd.proof)
  have hEqEx : closeExVars (varRange bNew W) (.and guardN bodyN) =
      translateBussFormPol true m env (.exB t φ) :=
    exB_shiftBlock_eq m env hA t φ bNew (Nat.le_max_left _ _)
  refine ⟨gStarCastR (congrArg (· :: Δ) hEqEx) dEx, ?_⟩
  rw [gStarSize_castR]
  have hSz := gStarMultiExR_size 1 (Nat.le_refl 1) (varRange bNew W) ws (.and guardN bodyN)
    hLen hNd hWQF hWFr hlc hWSz (gStarCastR (congrArg (· :: Δ) hSubEq.symm) dAnd.proof)
  rw [gStarSize_castR] at hSz
  have hVLen : (varRange bNew W).length = W := by simp [varRange]
  rw [hVLen, Nat.mul_one] at hSz
  have hQEqW : qSize (.and guardW bodyW) ≤ qSize (.and guardN bodyN) := by
    rw [← hSubEq]
    have hq1 : ∀ (σ : Nat → QForm), (∀ u, qSize (σ u) ≤ 1) → ∀ ψ : QForm, qSize (substFVar σ ψ) ≤ qSize ψ := by
      intro σ hσ ψ
      induction ψ with
      | bot | top | bvar _ => exact Nat.le_refl 1
      | fvar u => exact hσ u
      | neg a ih | ex a ih | all a ih => simp only [substFVar, qSize]; omega
      | and a b ih1 ih2 | or a b ih1 ih2 | imp a b ih1 ih2 => simp only [substFVar, qSize]; omega
    exact hq1 (listSubst (varRange bNew W) ws) (fun u => by
      have hgen : ∀ (vs' : List Nat) (ws' : List QForm),
          (∀ x ∈ ws', qSize x ≤ 1) → qSize (listSubst vs' ws' u) ≤ 1 := by
        intro vs'; induction vs' with
        | nil => intro _ _; exact Nat.le_refl 1
        | cons v' rest ih =>
            intro ws' hs
            cases ws' with
            | nil => exact Nat.le_refl 1
            | cons y ys =>
                dsimp only [listSubst]
                split
                · exact hs y List.mem_cons_self
                · exact ih ys (fun x hx => hs x (List.mem_cons_of_mem _ hx))
      exact hgen (varRange bNew W) ws hWSz) (.and guardN bodyN)
  have hQLe : qSize (.and guardN bodyN) ≤ qSize (translateBussFormPol true m env (.exB t φ)) := by
    rw [← hEqEx, qSize_closeExVars, hVLen]; omega
  have hSeqW : seqSize Γ (.and guardW bodyW :: Δ) ≤
      seqSize Γ (translateBussFormPol true m env (.exB t φ) :: Δ) := by
    simp only [seqSize, qListSize]; omega
  have hD1 : gStarSize dAnd.proof ≤
      polyCost (P₁ + P₂ + 4) Γ (translateBussFormPol true m env (.exB t φ) :: Δ) := by
    refine Nat.le_trans dAnd.size_le ?_
    dsimp only [polyCost]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul (by omega)
        (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
      (by omega)
  have hD2 : W * (seqSize Γ Δ + qSize (.and guardN bodyN) + W) ≤
      polyCost (W + 1) Γ (translateBussFormPol true m env (.exB t φ) :: Δ) := by
    dsimp only [polyCost]
    have h1 : 1 ≤ (Γ.length + (translateBussFormPol true m env (.exB t φ) :: Δ).length + (W + 1) + 20) ^ 2 :=
      one_le_sq_add20 _
    have h2 : W ≤ (W + 1) * (Γ.length + (translateBussFormPol true m env (.exB t φ) :: Δ).length +
        (W + 1) + 20) ^ 2 := by
      have hm := Nat.mul_le_mul (Nat.le_succ W) h1
      rw [Nat.mul_one] at hm; exact hm
    have h3 : seqSize Γ Δ + qSize (.and guardN bodyN) + W ≤
        seqSize Γ (translateBussFormPol true m env (.exB t φ) :: Δ) + (W + 1) + 20 := by
      simp only [seqSize, qListSize]; omega
    exact Nat.mul_le_mul h2 h3
  have hSum := polyCost_add_self (P₁ := P₁ + P₂ + 4) (P₂ := W + 1)
    Γ (translateBussFormPol true m env (.exB t φ) :: Δ)
  exact Nat.le_trans hSz
    (Nat.le_trans (Nat.add_le_add hD1 hD2) (Nat.le_trans hSum (polyCost_mono (by omega) _ _)))

/-- **Width-Truncation Context for `.exB` & `exBR` (`g1StarB_le_trunc_context`):**
Given `u₂ ≤ t₂` on the LHS and a rank-`0` oracle `hEqT` equating `t₂` with `t₁` (of width `W₁`),
extends the context to `Γ' ⊇ Γ` providing a rank-`0` bitwise-equality oracle eliminating
`bvEqList u₂ (truncBitVec u₂ W₁)` in polynomial budget `O(N^2)`. -/
def g1StarB_le_trunc_context {ctx₁ ctx₂ W₂ : Nat}
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    (u₂ : BitVecQ W₂) (hu₂ : BitVecAtom u₂)
    (t₂ : PV1Term false ctx₂) (t₁ : PV1Term false ctx₁)
    (Peq PCont : Nat) {Γ Δ : List QForm}
    (hEqT : ∀ {c₂ c₁ cTot₂ cTot₁ : QCircuit} {b₂ b₁ : Nat} {Γ' Δ' : List QForm} (B' : Nat),
      (compileTerm c₂ m₂ env₂ t₂).circuit.Extends cTot₂ →
      (compileTerm c₁ m₁ env₁ t₁).circuit.Extends cTot₁ →
      (∀ a ∈ Γ, a ∈ Γ') →
      (∀ φ ∈ circuitDefList cTot₂ b₂, φ ∈ Γ') →
      (∀ φ ∈ circuitDefList cTot₁ b₁, φ ∈ Γ') →
      GStarBounded 0
        (bvEqList (circuitBitVec b₂ (compileTerm c₂ m₂ env₂ t₂).wires)
          (circuitBitVec b₁ (compileTerm c₁ m₁ env₁ t₁).wires) ++ Γ') Δ' B' →
      GStarBounded 0 Γ' Δ' (B' + polyCost Peq Γ' Δ'))
    (dCont : ∀ {Γ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      (∀ {Γ'' Δ'' : List QForm} (B'' : Nat), (∀ a ∈ Γ', a ∈ Γ'') →
        GStarBounded 0 (bvEqList u₂ (truncBitVec u₂ (termWidth m₁ t₁)) ++ Γ'') Δ'' B'' →
        GStarBounded 0 Γ'' Δ'' (B'' + polyCost
          (60000 * ((3 + W₂ + termWidth m₂ t₂ + termWidth m₁ t₁) *
            (3 + W₂ + termWidth m₂ t₂ + termWidth m₁ t₁))) Γ'' Δ'')) →
      GStarBounded 1 Γ' Δ (polyCost PCont Γ' Δ)) :
    GStarBounded 1
      (translateLePol true (consBounds W₂ m₂) (consBitVec u₂ env₂) (.var 0) (t₂.rename Fin.succ) :: Γ)
      Δ
      (polyCost (PCont + Peq + 50000 * (3 + W₂ + termWidth m₂ t₂ + termWidth m₁ t₁) +
        30 * (circuitPackBudget (compileLeCircuit (consBounds W₂ m₂) (consBitVec u₂ env₂)
          (.var 0) (t₂.rename Fin.succ)).1 +
          (compileLeCircuit (consBounds W₂ m₂) (consBitVec u₂ env₂)
            (.var 0) (t₂.rename Fin.succ)).1.size) +
        30 * (circuitPackBudget (compileTerm QCircuit.empty m₁ env₁ t₁).circuit +
          (compileTerm QCircuit.empty m₁ env₁ t₁).circuit.size) + 50000)
        (translateLePol true (consBounds W₂ m₂) (consBitVec u₂ env₂) (.var 0) (t₂.rename Fin.succ) :: Γ)
        Δ) := by
  let W₁ := termWidth m₁ t₁
  let Wt₂ := termWidth m₂ t₂
  let N := Nat.max W₂ (Nat.max Wt₂ W₁) + 1
  let S := 3 + W₂ + Wt₂ + W₁
  let S2 := S * S
  have hNLeS : N + 1 ≤ S := by
    have h1 : Nat.max Wt₂ W₁ ≤ Wt₂ + W₁ := Nat.max_le.mpr ⟨by omega, by omega⟩
    have h2 : Nat.max W₂ (Nat.max Wt₂ W₁) ≤ W₂ + Wt₂ + W₁ := Nat.max_le.mpr ⟨by omega, by omega⟩
    dsimp only [N, S]; omega
  let mY := consBounds W₂ m₂
  let envY := consBitVec u₂ env₂
  have hAY : ∀ i, BitVecAtom (envY i) := bitVecAtom_consBitVec hu₂ hA₂
  let leL := compileLeCircuit mY envY (.var 0) (t₂.rename Fin.succ)
  have hSpL := compileLeCircuit_spec (fun _ => false) mY envY
    (fun i => bitVecQFree_of_atom (hAY i)) (.var 0) (t₂.rename Fin.succ)
  let rU := compileTerm QCircuit.empty mY envY (.var 0)
  let rT₂ := compileTerm rU.circuit mY envY (t₂.rename Fin.succ)
  let rT₁ := compileTerm QCircuit.empty m₁ env₁ t₁
  have hSpT₁ := compileTerm_spec (fun _ => false) m₁ env₁
    (fun i => bitVecQFree_of_atom (hA₁ i)) t₁ QCircuit.empty
  have hWT₂ : termWidth mY (t₂.rename Fin.succ) = Wt₂ := termWidth_rename Fin.succ mY t₂
  have hSzL := rU.circuit.size_le_of_extends rT₂.ext
  have eT₂ : rT₂.circuit.Extends leL.1 :=
    rT₂.circuit.extends_of_logicExtends (addBvLeFlex rT₂.circuit rU.wires rT₂.wires
      (fun j => Nat.lt_of_lt_of_le (rU.lt j) hSzL) rT₂.lt).ext
  have eRU : rU.circuit.Extends leL.1 := rU.circuit.extends_trans rT₂.ext eT₂
  have hRenT : (compileTerm rU.circuit mY envY (t₂.rename Fin.succ)).circuit =
      (compileTerm rU.circuit m₂ env₂ t₂).circuit ∧
      ∀ j (h1 : j < termWidth mY (t₂.rename Fin.succ)) (h2 : j < termWidth m₂ t₂),
        (compileTerm rU.circuit mY envY (t₂.rename Fin.succ)).wires ⟨j, h1⟩ =
          (compileTerm rU.circuit m₂ env₂ t₂).wires ⟨j, h2⟩ :=
    compileTerm_rename Fin.succ mY envY t₂ rU.circuit
  have eT₂_orig : (compileTerm rU.circuit m₂ env₂ t₂).circuit.Extends leL.1 := by
    rwa [← hRenT.1]
  let bL := freshBase leL.1 Γ Δ
  let Γ1 := .fvar (bL + leL.2) :: (circuitDefList leL.1 bL ++ Γ)
  have s01 : ∀ a ∈ Γ, a ∈ Γ1 := fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h)
  let b1 := freshBase rT₁.circuit Γ1 Δ
  let Γ2 := circuitDefList rT₁.circuit b1 ++ Γ1
  have s12 : ∀ a ∈ Γ1, a ∈ Γ2 := fun _ h => List.mem_append_right _ h
  have s02 : ∀ a ∈ Γ, a ∈ Γ2 := fun _ h => s12 _ (s01 _ h)
  have hN_L : Nat.max (termWidth mY (.var 0)) (termWidth mY (t₂.rename Fin.succ)) ≤ N := by
    have hW0 : termWidth mY (.var 0) = W₂ := rfl
    rw [hW0, hWT₂]
    exact Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _),
       Nat.le_trans (Nat.le_max_left Wt₂ W₁) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))⟩
  have hN_1 : Nat.max W₂ W₁ ≤ N :=
    Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_succ _),
       Nat.le_trans (Nat.le_max_right Wt₂ W₁) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_succ _))⟩
  let wT₁ := circuitBitVec b1 rT₁.wires
  have hwT₁ : BitVecAtom wT₁ := bitVecAtom_circuitBitVec b1 _
  let dBody : GStarBounded 1 Γ2 Δ (polyCost (PCont + Peq + 45000 * S + 40000) Γ2 Δ) :=
    (g1StarB_withLeChain hu₂ hwT₁ N (PCont + Peq + 42000 * S + 32000) hN_1 (Γ := Γ2) (Δ := Δ)
      (fun {Γ3} s23 ch1 => by
        have s13 : ∀ a ∈ Γ1, a ∈ Γ3 := fun _ h => s23 _ (s12 _ h)
        have s03 : ∀ a ∈ Γ, a ∈ Γ3 := fun _ h => s13 _ (s01 _ h)
        -- 1. Prove `ch1.wire N` (`u₂ ≤ rT₁`) in `G_0^*` from `u₂ ≤ t₂` and `t₂ ≈ t₁`!
        let wT₂_o := circuitBitVec bL (compileTerm rU.circuit m₂ env₂ t₂).wires
        let wT₂ := circuitBitVec bL rT₂.wires
        have hwT₂_o : BitVecAtom wT₂_o := bitVecAtom_circuitBitVec bL _
        have hwT₂ : BitVecAtom wT₂ := bitVecAtom_circuitBitVec bL _
        let Γ3A := bvEqList wT₂_o wT₁ ++ Γ3
        have s3A : ∀ a ∈ Γ3, a ∈ Γ3A := fun _ h => List.mem_append_right _ h
        let chL := leChain_compileLe mY envY (.var 0) (t₂.rename Fin.succ) N hN_L bL Γ3A
          (fun _ h => s3A _ (s13 _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))))
        have hwL : chL.wire N = .fvar (bL + leL.2) :=
          leChain_compileLe_wire_top mY envY (.var 0) (t₂.rename Fin.succ) N hN_L bL Γ3A _
        have hInU := mem_bvBitEq_addInputVec u₂ eRU (b := bL) (Γ := Γ3A)
          (fun _ h => s3A _ (s13 _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))))
        have hBitEqT : ∀ k < Nat.max (termWidth mY (t₂.rename Fin.succ)) W₁,
            bvBitEq wT₂ wT₁ k ∈ Γ3A := fun k hk => by
          have hEqK : bvBitEq wT₂ wT₁ k = bvBitEq wT₂_o wT₁ k := by
            dsimp only [bvBitEq, bitAt, wT₂, wT₂_o, circuitBitVec, rT₂]
            by_cases hkt : k < Wt₂
            · have hkt1 : k < termWidth mY (t₂.rename Fin.succ) := by rwa [hWT₂]
              have hkt' : k < termWidth m₂ t₂ := hkt
              simp only [hkt', hkt1, ↓reduceDIte]
              exact congrArg (fun w => qIff (.fvar (bL + w)) _) (hRenT.2 k hkt1 hkt')
            · have hkt1 : ¬ k < termWidth mY (t₂.rename Fin.succ) := by rwa [hWT₂]
              have hkt' : ¬ k < termWidth m₂ t₂ := hkt
              simp only [hkt', hkt1, ↓reduceDIte]
          rw [hEqK]
          have hk' : k < Nat.max Wt₂ W₁ := by rwa [← hWT₂]
          exact List.mem_append_left _ (mem_accumList_of_lt _ hk')
        let dCh1_leaf := (g0StarB_leCongr_mp (bitVecAtom_circuitBitVec bL rU.wires) hwT₂
          hu₂ hwT₁ chL (ch1.weaken s3A) (hwL.symm ▸ s3A _ (s13 _ List.mem_cons_self))
          (fun k hk => hInU k hk) hBitEqT (Δ := Δ)).mono
          (polyCost_mono_consR' _ _ Δ (ch1.wire N)) |>.toZeroAdd'
        let dCh1 := ((g0StarB_seq_bvEq hwT₂_o hwT₁
          (fun B dB => hEqT B eT₂_orig ⟨[], rfl⟩ s03
            (fun _ h => s13 _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
            (fun _ h => s23 _ (List.mem_append_left _ h)) dB)
          dCh1_leaf).ofZeroAdd'.dropRPoly (Rsz := 1)
          (Nat.le_of_eq (ch1.wire_atom N (Nat.le_refl N)).2)).monoRank (Nat.zero_le 1)
        -- 2. Cut `qIff .bot .bot` and `ch1.wire N` into context -> pure rank-`0` truncation oracle!
        let Γ4 := ch1.wire N :: Γ3
        let Γ5 := qIff .bot .bot :: Γ4
        have s35 : ∀ a ∈ Γ3, a ∈ Γ5 := fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
        let dOracle : ∀ {Γ'' Δ'' : List QForm} (B'' : Nat), (∀ a ∈ Γ5, a ∈ Γ'') →
            GStarBounded 0 (bvEqList u₂ (truncBitVec u₂ W₁) ++ Γ'') Δ'' B'' →
            GStarBounded 0 Γ'' Δ'' (B'' + polyCost (60000 * S2) Γ'' Δ'') := fun {Γ'' Δ''} B'' hS dB => by
          let Pstep := (N + 1) * 16000 + 34000
          let dAcc := g0StarBAccumCuts (Γ := Γ'') (Δ := Δ'')
            (bvBitEq u₂ (truncBitVec u₂ W₁))
            (isQFree_bvBitEq hu₂ (bitVecAtom_truncBitVec hu₂ W₁))
            Pstep 7 B'' (Nat.max W₂ W₁)
            (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu₂ (bitVecAtom_truncBitVec hu₂ W₁) k))
            (fun k hk => by
              let Γk := accumList (bvBitEq u₂ (truncBitVec u₂ W₁)) k ++ Γ''
              have sK : ∀ a ∈ Γ'', a ∈ Γk := fun _ h => List.mem_append_right _ h
              by_cases hk1 : k < W₁
              · have hEqBit : bvBitEq u₂ (truncBitVec u₂ W₁) k = qIff (bitAt u₂ k) (bitAt u₂ k) := by
                  dsimp only [bvBitEq]; rw [bitAt_truncBitVec]; simp only [hk1, ↓reduceIte]
                exact ((g0StarB_qIff_refl_atom (isQFree_bitAt hu₂ k) (qSize_bitAt hu₂ k)
                  (Γ := Γk) (Δ := Δ'')).castHeadR' hEqBit.symm).mono
                  (polyCost_mono (by dsimp only [Pstep]; omega) Γk Δ'')
              · have hW1Le : W₁ ≤ k := Nat.le_of_not_lt hk1
                have hkN : k < N := Nat.lt_of_lt_of_le hk hN_1
                have hEqBit : bvBitEq u₂ (truncBitVec u₂ W₁) k = qIff (bitAt u₂ k) .bot := by
                  dsimp only [bvBitEq]; rw [bitAt_truncBitVec]; simp only [hk1, ↓reduceIte]
                have hVZero : ∀ j, W₁ ≤ j → j < N → qIff (bitAt wT₁ j) .bot ∈ Γk := fun j hj _ => by
                  have hb : bitAt wT₁ j = .bot := by
                    dsimp only [bitAt, wT₁, circuitBitVec]
                    have hnot : ¬ j < termWidth m₁ t₁ := Nat.not_lt_of_ge hj
                    simp only [hnot, ↓reduceDIte]
                  rw [hb]; exact sK _ (hS _ List.mem_cons_self)
                exact ((g0StarB_le_tail_zero hu₂ hwT₁
                  (ch1.weaken (fun _ h => sK _ (hS _ (s35 _ h))))
                  (sK _ (hS _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                  W₁ hVZero k hW1Le hkN (Δ := Δ'')).castHeadR' hEqBit.symm).mono
                  (polyCost_mono (by
                    have hR : (N + 1) * (14000 + 2000) = (N + 1) * 16000 := rfl
                    dsimp only [Pstep]; omega) Γk Δ'')) dB
          refine dAcc.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ'' Δ'') B'')
          have hS3 : 3 ≤ S := by dsimp only [S]; omega
          have h3S : 3 * S ≤ S2 := Nat.mul_le_mul hS3 (Nat.le_refl S)
          have hS2_9 : 9 ≤ S2 := Nat.mul_le_mul hS3 hS3
          have hMLeS : Nat.max W₂ W₁ ≤ S :=
            Nat.max_le.mpr ⟨by dsimp only [S]; omega, by dsimp only [S]; omega⟩
          have hR1 : (N + 1) * 16000 = 16000 * (N + 1) := Nat.mul_comm _ _
          have hPs : Pstep + 7 + 2 ≤ 28000 * S := by
            dsimp only [Pstep]; rw [hR1]; omega
          have hPr : Nat.max W₂ W₁ * (Pstep + 7 + 2) ≤ 28000 * S2 := by
            have hm := Nat.mul_le_mul hMLeS hPs
            have hRe : S * (28000 * S) = 28000 * S2 := by rw [Nat.mul_left_comm S 28000 S]
            rwa [hRe] at hm
          have hPsLe : Pstep ≤ 28000 * S := by
            dsimp only [Pstep]; rw [hR1]; omega
          have hSLeS2 : S ≤ S2 :=
            Nat.le_trans (Nat.le_mul_of_pos_left S (by decide : 0 < 3)) h3S
          have hPsS2 : Pstep ≤ 28000 * S2 :=
            Nat.le_trans hPsLe (Nat.mul_le_mul_left 28000 hSLeS2)
          have hOneS2 : 1 ≤ 4000 * S2 :=
            Nat.le_trans (Nat.le_trans (by decide : 1 ≤ 9) hS2_9)
              (Nat.le_mul_of_pos_left S2 (by decide : 0 < 4000))
          have hSumEq : 28000 * S2 + 28000 * S2 + 4000 * S2 = 60000 * S2 := by
            rw [← Nat.add_mul, ← Nat.add_mul]
          exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hPr hPsS2) hOneS2)
            (Nat.le_of_eq hSumEq)
        let dUse := dCont (fun _ h => s35 _ (s03 _ h)) dOracle
        let dBot := (g0StarB_bot_iff_bot' (Γ := Γ4) (Δ := Δ)).monoRank (Nat.zero_le 1)
        let dCutB := gStarBCutQFreePoly 7 rfl
          (by dsimp only [qIff]; simp only [qSize]; decide)
          dBot dUse
        let dCutC := gStarBCutQFreePoly 1 (ch1.wire_atom N (Nat.le_refl N)).1
          (Nat.le_of_eq (ch1.wire_atom N (Nat.le_refl N)).2) dCh1 dCutB
        refine dCutC.mono (polyCost_mono ?_ Γ3 Δ)
        have hC1 : (N + 1) * (9000 + 14000 + 12000) = 35000 * (N + 1) := Nat.mul_comm _ _
        have hMaxTW : Nat.max (termWidth m₂ t₂) (termWidth m₁ t₁) ≤ S :=
          Nat.max_le.mpr ⟨by dsimp only [S, Wt₂]; omega, by dsimp only [S, W₁]; omega⟩
        rw [hC1]
        have hS3 : 3 ≤ S := by dsimp only [S]; omega
        clear dCutC dCutB dBot dUse dOracle dCh1 dCh1_leaf hwL chL hEqT dCont hBitEqT hInU
          s35 s03 s13 s23
        omega)).mono (polyCost_mono (by
          clear hEqT dCont
          have hS3 : 3 ≤ S := by dsimp only [S]; omega
          omega) _ _)
  let dElim1 := g1StarB_elimCircuitDef_auto rT₁.circuit Γ1 Δ _ (hSpT₁.2.2.1 rfl) dBody
  have hMl1 : rT₁.circuit.maxLeafSize ≤ 1 := by
    have h := hSpT₁.2.2.2.2
    have hE := envMaxQSize_of_atom m₁ env₁ hA₁
    have h0 : QCircuit.empty.maxLeafSize = 1 := rfl
    rw [h0] at h
    exact Nat.le_trans h (Nat.max_le.mpr ⟨Nat.le_refl 1, hE⟩)
  let p1 := circuitPackBudget rT₁.circuit + rT₁.circuit.size
  let dElim1' : GStarBounded 1 Γ1 Δ (polyCost (PCont + Peq + 45000 * S + 40000 + 30 * p1 + 40) Γ1 Δ) :=
    dElim1.mono (elimCircuit_polyCost_arith rT₁.circuit.size rT₁.circuit.maxLeafSize
      (circuitPackBudget rT₁.circuit) (qListSize (circuitDefList rT₁.circuit b1)) 0
      (PCont + Peq + 45000 * S + 40000) (PolyBound.const p1)
      (by rw [PolyBound.eval_const]; dsimp only [p1]; omega) hMl1
      (qListSize_circuitDefListAux_le b1 rT₁.circuit.gatesRev)
      (by rw [PolyBound.eval_const]; dsimp only [p1]; omega) Γ1 Δ
      (circuitDefList rT₁.circuit b1) (circuitDefListAux_length b1 rT₁.circuit.gatesRev)
      (Nat.le_refl _)) |>.mono (polyCost_mono (by rw [PolyBound.eval_const]; omega) Γ1 Δ)
  let dUnp := g1StarB_unpackSigmaL_auto leL.1 leL.2 Γ Δ _ hSpL.1 hSpL.2.2.1 dElim1'
  have hMlL : leL.1.maxLeafSize ≤ 1 := Nat.le_trans hSpL.2.2.2.2.1 (envMaxQSize_of_atom mY envY hAY)
  let pL := circuitPackBudget leL.1 + leL.1.size
  refine dUnp.mono (Nat.le_trans (unpack_polyCost_arith leL.1.size leL.1.maxLeafSize
    (circuitPackBudget leL.1) (qListSize (circuitDefList leL.1 bL)) 0
    (PCont + Peq + 45000 * S + 40000 + 30 * p1 + 40) (PolyBound.const pL)
    (by rw [PolyBound.eval_const]; dsimp only [pL]; omega) hMlL
    (qListSize_circuitDefListAux_le bL leL.1.gatesRev)
    (by rw [PolyBound.eval_const]; dsimp only [pL]; omega) Γ Δ
    (circuitDefList leL.1 bL)
    (translateLePol true mY envY (.var 0) (t₂.rename Fin.succ)) (.fvar (bL + leL.2))
    (circuitDefListAux_length bL leL.1.gatesRev) (Nat.le_refl _) rfl)
    (polyCost_mono (by
      rw [PolyBound.eval_const]
      dsimp only [S, p1, pL, W₁, Wt₂, rT₁, leL, mY, envY]
      omega) _ _))

/-! ## Section 3: Unified `Σ^b_1` Substitution Congruence -/

/-- Substitution preserves `IsSigma0b`. -/
theorem isSigma0b_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) :
    ∀ φ : BussForm ctx₁, IsSigma0b (φ.subst σ) = IsSigma0b φ
  | .bot | .top | .eq _ _ | .le _ _ | .exB _ _ | .allB _ _ => rfl
  | .neg φ => isSigma0b_subst σ φ
  | .conj φ ψ | .disj φ ψ | .impl φ ψ => by
      simp only [BussForm.subst, IsSigma0b, isSigma0b_subst σ φ, isSigma0b_subst σ ψ]
  | .exSharp _ φ | .allSharp _ φ => isSigma0b_subst (liftSubst σ) φ

/-- Substitution preserves `IsSigma1b`. -/
theorem isSigma1b_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) :
    ∀ φ : BussForm ctx₁, IsSigma1b (φ.subst σ) = IsSigma1b φ
  | .bot | .top | .eq _ _ | .le _ _ | .allB _ _ => rfl
  | .neg φ => isSigma0b_subst σ φ
  | .conj φ ψ | .disj φ ψ => by
      simp only [BussForm.subst, IsSigma1b, isSigma1b_subst σ φ, isSigma1b_subst σ ψ]
  | .impl φ ψ => by
      simp only [BussForm.subst, IsSigma1b, isSigma0b_subst σ φ, isSigma1b_subst σ ψ]
  | .exB _ φ | .exSharp _ φ | .allSharp _ φ => isSigma1b_subst (liftSubst σ) φ

/-- Commutation of `PV1Term.rename Fin.succ` with `PV1Term.subst (liftSubst σ)`. -/
theorem PV1Term.subst_liftSubst_rename_succ {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) :
    ∀ t : PV1Term false ctx₁,
      (t.rename Fin.succ).subst (liftSubst σ) = (t.subst σ).rename Fin.succ
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename, PV1Term.subst]
      congr 1; funext j; exact PV1Term.subst_liftSubst_rename_succ σ (args j)

/-- Commutation of `bitLenTerm` and `rename Fin.succ` with `subst (liftSubst σ)`. -/
theorem bitLenTerm_subst_liftSubst_rename_succ {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → PV1Term false ctx₂) (t : PV1Term false ctx₁) :
    (bitLenTerm (t.rename Fin.succ)).subst (liftSubst σ) =
      bitLenTerm ((t.subst σ).rename Fin.succ) := by
  simp only [bitLenTerm, PV1Term.subst]
  congr 1; funext j; fin_cases j
  exact PV1Term.subst_liftSubst_rename_succ σ t

/-- Every member of a formula list has `qSize` bounded by `qListSize`. -/
private theorem qSize_le_qListSize_of_mem {A : QForm} :
    ∀ {Γ : List QForm}, A ∈ Γ → qSize A ≤ qListSize Γ
  | [], h => nomatch h
  | _ :: _, h => by
      rcases List.mem_cons.mp h with rfl | h'
      · simp only [qListSize]; omega
      · have ih := qSize_le_qListSize_of_mem h'
        simp only [qListSize]; omega

/-- Absorb a duplicate antecedent `A ∈ Γ` at the head of the LHS with `qSize`-independent budget
`2 * P + 60`. -/
def gStarB_absorbHeadL {r : Nat} {A : QForm} {Γ Δ : List QForm} {P : Nat} (hMem : A ∈ Γ)
    (d : GStarBounded r (A :: Γ) Δ (polyCost P (A :: Γ) Δ)) :
    GStarBounded r Γ Δ (polyCost (2 * P + 60) Γ Δ) := by
  have hSub : ∀ x ∈ A :: Γ, x ∈ Γ := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | h'
    · exact hMem
    · exact h'
  have hSzA : qSize A ≤ seqSize Γ Δ := by
    have h1 := qSize_le_qListSize_of_mem hMem
    simp only [seqSize]; omega
  refine (d.subset hSub (fun _ h => h)).mono ?_
  let P' := 2 * P + 60
  let L := Γ.length + Δ.length + P' + 20
  let S := seqSize Γ Δ + P' + 20
  have hLen1 : (A :: Γ).length + Δ.length + P + 20 ≤ L := by
    simp only [L, P', List.length_cons]; omega
  have hSeq1 : seqSize (A :: Γ) Δ + P + 20 ≤ 2 * S := by
    simp only [S, P', seqSize, qListSize] at hSzA ⊢; omega
  have h1 : polyCost P (A :: Γ) Δ ≤ (2 * P) * L ^ 2 * S := by
    dsimp only [polyCost]
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left P (Nat.pow_le_pow_left hLen1 2)) hSeq1
    have hRe : P * L ^ 2 * (2 * S) = 2 * P * L ^ 2 * S := by
      rw [Nat.mul_left_comm (P * L ^ 2) 2 S, ← Nat.mul_assoc, ← Nat.mul_assoc]
    rwa [hRe] at hm
  have hLen2 : (A :: Γ).length + Γ.length + Δ.length + Δ.length + 1 ≤ 2 * L := by
    simp only [L, P', List.length_cons]; omega
  have hSq2 : ((A :: Γ).length + Γ.length + Δ.length + Δ.length + 1) ^ 2 ≤ 4 * L ^ 2 := by
    have hsq := Nat.pow_le_pow_left hLen2 2
    have h4 : (2 * L) ^ 2 = 4 * L ^ 2 := by
      simp only [Nat.pow_two]; rw [Nat.mul_assoc 2, Nat.mul_left_comm L 2, ← Nat.mul_assoc 2 2]
    rwa [h4] at hsq
  have hSeq2 : seqSize (A :: Γ) Δ + seqSize Γ Δ ≤ 3 * S := by
    simp only [S, P', seqSize, qListSize] at hSzA ⊢; omega
  have h2 : 4 * ((A :: Γ).length + Γ.length + Δ.length + Δ.length + 1) ^ 2 *
      (seqSize (A :: Γ) Δ + seqSize Γ Δ) ≤ 48 * L ^ 2 * S := by
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hSq2) hSeq2
    have hRe : 4 * (4 * L ^ 2) * (3 * S) = 48 * L ^ 2 * S := by
      rw [← Nat.mul_assoc 4 4 (L ^ 2), Nat.mul_left_comm (16 * L ^ 2) 3 S,
        ← Nat.mul_assoc, ← Nat.mul_assoc]
    rwa [hRe] at hm
  have hSum : (2 * P + 48) * L ^ 2 * S ≤ polyCost P' Γ Δ :=
    Nat.mul_le_mul_right S (Nat.mul_le_mul_right (L ^ 2) (by dsimp only [P']; omega))
  rw [Nat.add_mul, Nat.add_mul] at hSum
  exact Nat.le_trans (Nat.add_le_add h1 h2) hSum

/-- Reverse a rank-`0` `bvEqList u v` oracle into a rank-`0` `bvEqList v u` oracle. -/
def g0StarB_bvEq_oracle_symm {W₁ W₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm} {P B : Nat}
    (hUV : ∀ B', GStarBounded 0 (bvEqList u v ++ Γ) Δ B' →
      GStarBounded 0 Γ Δ (B' + polyCost P Γ Δ))
    (dB : GStarBounded 0 (bvEqList v u ++ Γ) Δ B) :
    GStarBounded 0 Γ Δ (B + polyCost (P + 1500 * Nat.max W₁ W₂ + 1500) Γ Δ) := by
  let Γ1 := bvEqList u v ++ Γ
  let W := Nat.max W₁ W₂
  have hSub : ∀ a ∈ bvEqList v u ++ Γ, a ∈ bvEqList v u ++ Γ1 := fun a ha => by
    rcases List.mem_append.mp ha with h1 | h2
    · exact List.mem_append_left _ h1
    · exact List.mem_append_right _ (List.mem_append_right _ h2)
  let dW := dB.subsetPoly (K := 0) (Q := 0) hSub (fun _ h => h)
    (by simp only [List.length_append, Γ1]; omega)
    (by simp only [seqSize, qListSize_append, Γ1]; omega)
  let dSym := g0StarB_bvEq_symm hu hv Γ1 Δ _
    (fun j hj => List.mem_append_left _ (mem_accumList_of_lt _ hj)) dW
  let dFin := hUV _ dSym
  refine dFin.mono ?_
  have hLenUV : (bvEqList u v).length = W := by
    simp only [bvEqList, bvEqListN, accumList_length, W]
  have hLenVU : (bvEqList v u).length = W := by
    simp only [bvEqList, bvEqListN, accumList_length, W, Nat.max_comm]
  have hQUV : qListSize (bvEqList u v) ≤ 7 * W := by
    have h := qListSize_accumList_le (bvBitEq u v) 7 W
      (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hv k))
    rw [Nat.mul_comm] at h; exact h
  have hQVU : qListSize (bvEqList v u) ≤ 7 * W := by
    have h := qListSize_accumList_le (bvBitEq v u) 7 (Nat.max W₂ W₁)
      (fun k _ => Nat.le_of_eq (qSize_bvBitEq hv hu k))
    have hEq : Nat.max W₂ W₁ = W := Nat.max_comm W₂ W₁
    rw [Nat.mul_comm] at h
    exact hEq ▸ h
  have hE1 : polyCost (32 + 0 + 0) (bvEqList v u ++ Γ1) Δ ≤ polyCost (32 + 16 * W) Γ Δ := by
    have h := polyCost_ext_le (P₁ := 32) (P₂ := 32 + 16 * W) (K := 2 * W) (Q := 14 * W)
      Γ Δ (bvEqList v u ++ bvEqList u v) []
      (by simp only [List.length_append, List.length_nil, hLenUV, hLenVU]; omega)
      (by simp only [qListSize_append, qListSize]; omega) (by omega) (by omega)
    simpa only [List.append_assoc, List.nil_append, Γ1] using h
  have hE2 : polyCost (W * 1409 + 1401) Γ1 Δ ≤ polyCost (1417 * W + 1401) Γ Δ := by
    have hM : W * 1409 = 1409 * W := Nat.mul_comm W 1409
    rw [hM]
    simpa only [List.nil_append, Γ1] using
      polyCost_ext_le (P₁ := 1409 * W + 1401) (P₂ := 1417 * W + 1401) (K := W) (Q := 7 * W)
        Γ Δ (bvEqList u v) [] (by simp only [List.length_nil, hLenUV]; omega)
        (by simp only [qListSize]; omega) (by omega) (by omega)
  have hS1 := polyCost_add_self (P₁ := 32 + 16 * W) (P₂ := 1417 * W + 1401) Γ Δ
  have hS2 := polyCost_add_self (P₁ := (32 + 16 * W) + (1417 * W + 1401)) (P₂ := P) Γ Δ
  have hComb : polyCost (32 + 0 + 0) (bvEqList v u ++ Γ1) Δ +
      polyCost (W * 1409 + 1401) Γ1 Δ + polyCost P Γ Δ ≤
      polyCost (P + 1500 * W + 1500) Γ Δ :=
    Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add hE1 hE2) _)
      (Nat.le_trans (Nat.add_le_add_right hS1 _)
        (Nat.le_trans hS2 (polyCost_mono (by omega) Γ Δ)))
  dsimp only [W] at hComb; omega

/-- Bound `circuitPackBudget c + c.size` by `2 * (((ac + 1) * 16000) + 200).eval M`. -/
theorem circuitPack_plus_size_le (c : QCircuit) (ac : PolyBound) (M : Nat)
    (hSz : c.size ≤ ac.eval M) (hLf : c.maxLeafSize ≤ 1) :
    circuitPackBudget c + c.size ≤
      2 * ((((ac.add (PolyBound.const 1)).mul (PolyBound.const 16000)).add
        (PolyBound.const 200)).eval M) := by
  have hb := atomDualPoly_bounds c.size c.maxLeafSize ac M hSz hLf
  have hP : circuitPackBudget c = (c.size + 1) * (12 * c.maxLeafSize + 80) + 120 := rfl
  rw [hP]; omega

/-- Polynomial overhead for `g1StarB_sigma0b_pol_bridge`. -/
def sigma0bPolBridgePoly {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (ψ : BussForm ctx₁) : PolyBound :=
  (((polEquivPoly ψ).add (polEquivPoly (ψ.subst σ))).add
    ((formSizePoly ψ).add (formSizePoly (ψ.subst σ)))).add (PolyBound.const 20)

/-- Bridge a positive `Σ^q_1` substitution equivalence `⟦ψ[σ]⟧^+ ↔ ⟦ψ⟧^+` for a `Σ^b_0` formula
`ψ` to its dual negative `Π^q_1` equivalence `⟦ψ[σ]⟧^- ↔ ⟦ψ⟧^-` using only `Σ^q_1` cuts. -/
def g1StarB_sigma0b_pol_bridge {ctx₁ ctx₂ : Nat} {σ : Fin ctx₁ → PV1Term false ctx₂}
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat}
    (env₁ : ∀ i : Fin ctx₁, BitVecQ (m₁ i)) (env₂ : ∀ i : Fin ctx₂, BitVecQ (m₂ i))
    (hA₁ : ∀ i, BitVecAtom (env₁ i)) (hA₂ : ∀ i, BitVecAtom (env₂ i))
    {M : Nat} (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M)
    (ψ : BussForm ctx₁) (hψ : IsSigma0b ψ = true) {P : Nat} {Γ Δ : List QForm}
    (hFwd : ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 1 (translateBussFormPol true m₂ env₂ (ψ.subst σ) :: Γ')
        (translateBussFormPol true m₁ env₁ ψ :: Δ')
        (polyCost P (translateBussFormPol true m₂ env₂ (ψ.subst σ) :: Γ')
          (translateBussFormPol true m₁ env₁ ψ :: Δ')))
    (hBwd : ∀ {Γ' Δ' : List QForm}, (∀ a ∈ Γ, a ∈ Γ') →
      GStarBounded 1 (translateBussFormPol true m₁ env₁ ψ :: Γ')
        (translateBussFormPol true m₂ env₂ (ψ.subst σ) :: Δ')
        (polyCost P (translateBussFormPol true m₁ env₁ ψ :: Γ')
          (translateBussFormPol true m₂ env₂ (ψ.subst σ) :: Δ'))) :
    GStarBounded 1 (translateBussFormPol false m₂ env₂ (ψ.subst σ) :: Γ)
      (translateBussFormPol false m₁ env₁ ψ :: Δ)
      (polyCost (P + (sigma0bPolBridgePoly σ ψ).eval M)
        (translateBussFormPol false m₂ env₂ (ψ.subst σ) :: Γ)
        (translateBussFormPol false m₁ env₁ ψ :: Δ)) ×
    GStarBounded 1 (translateBussFormPol false m₁ env₁ ψ :: Γ)
      (translateBussFormPol false m₂ env₂ (ψ.subst σ) :: Δ)
      (polyCost (P + (sigma0bPolBridgePoly σ ψ).eval M)
        (translateBussFormPol false m₁ env₁ ψ :: Γ)
        (translateBussFormPol false m₂ env₂ (ψ.subst σ) :: Δ)) := by
  have hψs : IsSigma0b (ψ.subst σ) = true := by rw [isSigma0b_subst]; exact hψ
  have hS1 : IsSigmaQ 1 (translateBussFormPol true m₁ env₁ ψ) = true :=
    isSigmaQ1_translateBussFormPol_atom m₁ env₁ hA₁ (isSigma1b_of_isSigma0b hψ)
  have hS2 : IsSigmaQ 1 (translateBussFormPol true m₂ env₂ (ψ.subst σ)) = true :=
    isSigmaQ1_translateBussFormPol_atom m₂ env₂ hA₂ (isSigma1b_of_isSigma0b hψs)
  have hQ1 : qSize (translateBussFormPol true m₁ env₁ ψ) ≤ (formSizePoly ψ).eval M :=
    qSize_translateBussFormPol_atom true m₁ env₁ hA₁ hM₁ ψ
  have hQ2 : qSize (translateBussFormPol true m₂ env₂ (ψ.subst σ)) ≤
      (formSizePoly (ψ.subst σ)).eval M :=
    qSize_translateBussFormPol_atom true m₂ env₂ hA₂ hM₂ (ψ.subst σ)
  have hBr : (polEquivPoly ψ).eval M + (polEquivPoly (ψ.subst σ)).eval M +
      (formSizePoly ψ).eval M + (formSizePoly (ψ.subst σ)).eval M + 12 ≤
      (sigma0bPolBridgePoly σ ψ).eval M := by
    have h1 := PolyBound.le_eval_add (polEquivPoly ψ) (polEquivPoly (ψ.subst σ)) M
    have h2 := PolyBound.le_eval_add (formSizePoly ψ) (formSizePoly (ψ.subst σ)) M
    have h3 := PolyBound.le_eval_add
      ((polEquivPoly ψ).add (polEquivPoly (ψ.subst σ)))
      ((formSizePoly ψ).add (formSizePoly (ψ.subst σ))) M
    have h4 := PolyBound.le_eval_add
      (((polEquivPoly ψ).add (polEquivPoly (ψ.subst σ))).add
        ((formSizePoly ψ).add (formSizePoly (ψ.subst σ))))
      (PolyBound.const 20) M
    rw [PolyBound.eval_const] at h4
    dsimp only [sigma0bPolBridgePoly]; omega
  refine ⟨?_, ?_⟩
  · let ΓF := translateBussFormPol false m₂ env₂ (ψ.subst σ) :: Γ
    let ΔF := translateBussFormPol false m₁ env₁ ψ :: Δ
    let d1 := (g1StarB_sigma0b_pol_equiv (ψ.subst σ) hψs env₂ hA₂ hM₂ (Γ := Γ) (Δ := ΔF)).2
    let d2 := hFwd (Γ' := ΓF) (Δ' := ΔF) (fun _ h => List.mem_cons_of_mem _ h)
    let d3 := (g1StarB_sigma0b_pol_equiv ψ hψ env₁ hA₁ hM₁
      (Γ := translateBussFormPol true m₂ env₂ (ψ.subst σ) :: ΓF) (Δ := Δ)).1
    let d23 := gStarB_cut_poly (translateBussFormPol true m₁ env₁ ψ) ((formSizePoly ψ).eval M)
      hS1 hQ1 d2 d3
    let d123 := gStarB_cut_poly (translateBussFormPol true m₂ env₂ (ψ.subst σ))
      ((formSizePoly (ψ.subst σ)).eval M) hS2 hQ2 d1 d23
    exact d123.mono (polyCost_mono (by omega) ΓF ΔF)
  · let ΓB := translateBussFormPol false m₁ env₁ ψ :: Γ
    let ΔB := translateBussFormPol false m₂ env₂ (ψ.subst σ) :: Δ
    let d1 := (g1StarB_sigma0b_pol_equiv ψ hψ env₁ hA₁ hM₁ (Γ := Γ) (Δ := ΔB)).2
    let d2 := hBwd (Γ' := ΓB) (Δ' := ΔB) (fun _ h => List.mem_cons_of_mem _ h)
    let d3 := (g1StarB_sigma0b_pol_equiv (ψ.subst σ) hψs env₂ hA₂ hM₂
      (Γ := translateBussFormPol true m₁ env₁ ψ :: ΓB) (Δ := Δ)).1
    let d23 := gStarB_cut_poly (translateBussFormPol true m₂ env₂ (ψ.subst σ))
      ((formSizePoly (ψ.subst σ)).eval M) hS2 hQ2 d2 d3
    let d123 := gStarB_cut_poly (translateBussFormPol true m₁ env₁ ψ) ((formSizePoly ψ).eval M)
      hS1 hQ1 d1 d23
    exact d123.mono (polyCost_mono (by omega) ΓB ΔB)

/-- Rank-`0` oracle polynomial for matching constant bit-vectors `bvConst Wy₂ y` and `bvConst Wy₁ y`. -/
def constEqOraclePoly : PolyBound :=
  ((PolyBound.const 50).mul PolyBound.id).add (PolyBound.const 50)

/-- Lifted `SubstOracle` polynomial for sharply bounded quantifiers (`.exSharp`, `.allSharp`). -/
def liftSharpOraclePoly (pσ : PolyBound) : PolyBound :=
  (((pσ.add constEqOraclePoly).add ((PolyBound.const 20000).mul PolyBound.id)).add
    (PolyBound.const 20000))

/-- Rank-`0` oracle polynomial for width-truncation `u₂ ≈ truncBitVec u₂ W₁` (both directions). -/
def truncOraclePoly : PolyBound :=
  ((PolyBound.const 1000000).mul (PolyBound.id.mul PolyBound.id)).add (PolyBound.const 1000000)

/-- Lifted `SubstOracle` polynomial for bounded existential quantifiers (`.exB`). -/
def liftExBOraclePoly (pσ : PolyBound) : PolyBound :=
  (((pσ.add truncOraclePoly).add ((PolyBound.const 20000).mul PolyBound.id)).add
    (PolyBound.const 20000))

/-- Extended bit-width envelope `M' = (quantBoundPoly σ t).eval M` dominating `M`, `termWidth m₁ t`,
and `termWidth m₂ (t.subst σ)`. -/
def quantBoundPoly {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    (t : PV1Term false ctx₁) : PolyBound :=
  PolyBound.id.add ((termBitPoly t).add (termBitPoly (t.subst σ)))

/-- Bounds satisfied by `M' := (quantBoundPoly σ t).eval M`. -/
theorem quantBound_le {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂)
    {m₁ : Fin ctx₁ → Nat} {m₂ : Fin ctx₂ → Nat} {M : Nat}
    (hM₁ : maxBitBound m₁ ≤ M) (hM₂ : maxBitBound m₂ ≤ M) (t : PV1Term false ctx₁) :
    let M' := (quantBoundPoly σ t).eval M
    M ≤ M' ∧ termWidth m₁ t ≤ M' ∧ termWidth m₂ (t.subst σ) ≤ M' ∧
    maxBitBound (consBounds (termWidth m₁ t) m₁) ≤ M' ∧
    maxBitBound (consBounds (termWidth m₂ (t.subst σ)) m₂) ≤ M' ∧
    maxBitBound (consBounds (bitLen (termWidth m₁ t)) m₁) ≤ M' ∧
    maxBitBound (consBounds (bitLen (termWidth m₂ (t.subst σ))) m₂) ≤ M' := by
  have h1 := PolyBound.le_eval_add (termBitPoly t) (termBitPoly (t.subst σ)) M
  have h2 := PolyBound.le_eval_add PolyBound.id ((termBitPoly t).add (termBitPoly (t.subst σ))) M
  rw [PolyBound.eval_id] at h2
  have hW1 : termWidth m₁ t ≤ (termBitPoly t).eval M :=
    Nat.le_trans (termWidth_le_poly m₁ t) ((termBitPoly t).eval_mono hM₁)
  have hW2 : termWidth m₂ (t.subst σ) ≤ (termBitPoly (t.subst σ)).eval M :=
    Nat.le_trans (termWidth_le_poly m₂ (t.subst σ)) ((termBitPoly (t.subst σ)).eval_mono hM₂)
  have hMM' : M ≤ (quantBoundPoly σ t).eval M := by dsimp only [quantBoundPoly]; omega
  have hW1' : termWidth m₁ t ≤ (quantBoundPoly σ t).eval M := by dsimp only [quantBoundPoly]; omega
  have hW2' : termWidth m₂ (t.subst σ) ≤ (quantBoundPoly σ t).eval M := by
    dsimp only [quantBoundPoly]; omega
  have hB1 : bitLen (termWidth m₁ t) ≤ (quantBoundPoly σ t).eval M :=
    Nat.le_trans (bitLen_le_self _) hW1'
  have hB2 : bitLen (termWidth m₂ (t.subst σ)) ≤ (quantBoundPoly σ t).eval M :=
    Nat.le_trans (bitLen_le_self _) hW2'
  refine ⟨hMM', hW1', hW2', ?_, ?_, ?_, ?_⟩
  · exact Nat.le_trans (maxBitBound_consBounds_le _ m₁)
      (Nat.max_le.mpr ⟨hW1', Nat.le_trans hM₁ hMM'⟩)
  · exact Nat.le_trans (maxBitBound_consBounds_le _ m₂)
      (Nat.max_le.mpr ⟨hW2', Nat.le_trans hM₂ hMM'⟩)
  · exact Nat.le_trans (maxBitBound_consBounds_le _ m₁)
      (Nat.max_le.mpr ⟨hB1, Nat.le_trans hM₁ hMM'⟩)
  · exact Nat.le_trans (maxBitBound_consBounds_le _ m₂)
      (Nat.max_le.mpr ⟨hB2, Nat.le_trans hM₂ hMM'⟩)

/-- Polynomial envelope (in `M'`) for out-of-range contradiction branches in `.exSharp` and
`.allSharp` (both forward and backward). -/
def contraStepPoly {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    (t : PV1Term false ctx₁) : PolyBound :=
  let pS := ((PolyBound.const 5).mul PolyBound.id).add (PolyBound.const 6)
  let pS5 := pS.mul (pS.mul (pS.mul (pS.mul pS)))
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
  (((pEq.add ((PolyBound.const 20000000).mul pS5)).add
    ((PolyBound.const 60).mul (pCirc1.add pCirc2))).add pPol).add (PolyBound.const 200000)

/-- Polynomial envelope (in `M'`) for the `g1StarB_le_trunc_context` wrapper in `.exB` (both
forward and backward). -/
def exBWrapPoly {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → PV1Term false ctx₂) (pσ : PolyBound)
    (t : PV1Term false ctx₁) : PolyBound :=
  let pEq := ((termSubstPoly σ pσ t).add
    ((PolyBound.const 9000).mul PolyBound.id)).add (PolyBound.const 5000)
  let pCirc1 := (atomDualPoly (.var 0) (t.rename Fin.succ)).add
    (atomDualPoly (.var 0) ((t.subst σ).rename Fin.succ))
  let pCirc2 := (atomDualPoly t t).add (atomDualPoly (t.subst σ) (t.subst σ))
  ((pEq.add ((PolyBound.const 150000).mul PolyBound.id)).add
    ((PolyBound.const 60).mul (pCirc1.add pCirc2))).add (PolyBound.const 250000)

/-- Constructive polynomial proof-size envelope for `g1StarB_translate_subst_equiv`. -/
def substEquivPoly : ∀ {ctx₁ ctx₂ : Nat} (_σ : Fin ctx₁ → PV1Term false ctx₂) (_pσ : PolyBound),
    BussForm ctx₁ → PolyBound
  | _, _, _, _, .bot => PolyBound.const 10
  | _, _, _, _, .top => PolyBound.const 10
  | _, _, σ, pσ, .eq t₁ t₂ => eqSubstEquivPoly σ pσ t₁ t₂
  | _, _, σ, pσ, .le t₁ t₂ => leSubstEquivPoly σ pσ t₁ t₂
  | _, _, σ, pσ, .neg ψ =>
      ((substEquivPoly σ pσ ψ).add (sigma0bPolBridgePoly σ ψ)).add (PolyBound.const 10)
  | _, _, σ, pσ, .conj ψ θ =>
      ((substEquivPoly σ pσ ψ).add (substEquivPoly σ pσ θ)).add (PolyBound.const 20)
  | _, _, σ, pσ, .disj ψ θ =>
      ((substEquivPoly σ pσ ψ).add (substEquivPoly σ pσ θ)).add (PolyBound.const 20)
  | _, _, σ, pσ, .impl ψ θ =>
      (((substEquivPoly σ pσ ψ).add (sigma0bPolBridgePoly σ ψ)).add
        (substEquivPoly σ pσ θ)).add (PolyBound.const 20)
  | _, _, σ, pσ, .exSharp t ψ =>
      let pLift := liftSharpOraclePoly pσ
      let pGuard := leSubstEquivPoly (liftSubst σ) pLift (.var 0) (bitLenTerm (t.rename Fin.succ))
      let pBody := substEquivPoly (liftSubst σ) pLift ψ
      let pStep := ((pGuard.add pBody).add (contraStepPoly σ pσ t)).add
        (((PolyBound.const 4).mul PolyBound.id).add (PolyBound.const 100))
      let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul
        (pStep.add (PolyBound.const 10))).add (PolyBound.const 20)
      pInner.comp (quantBoundPoly σ t)
  | _, _, σ, pσ, .allSharp t ψ =>
      let pLift := liftSharpOraclePoly pσ
      let pGuard := (leSubstEquivPoly (liftSubst σ) pLift (.var 0)
        (bitLenTerm (t.rename Fin.succ))).add
        (sigma0bPolBridgePoly (liftSubst σ) (.le (.var 0) (bitLenTerm (t.rename Fin.succ))))
      let pBody := substEquivPoly (liftSubst σ) pLift ψ
      let pStep := ((pGuard.add pBody).add (contraStepPoly σ pσ t)).add
        (((PolyBound.const 4).mul PolyBound.id).add (PolyBound.const 100))
      let pInner := ((PolyBound.id.add (PolyBound.const 1)).mul
        (pStep.add (PolyBound.const 10))).add (PolyBound.const 20)
      pInner.comp (quantBoundPoly σ t)
  | _, _, σ, pσ, .exB t ψ =>
      let pLift := liftExBOraclePoly pσ
      let pGuard := leSubstEquivPoly (liftSubst σ) pLift (.var 0) (t.rename Fin.succ)
      let pBody := substEquivPoly (liftSubst σ) pLift ψ
      let pCont := (((PolyBound.const 2).mul (pGuard.add pBody)).add PolyBound.id).add
        (PolyBound.const 200)
      let pInner := (((PolyBound.const 2).mul (pCont.add (exBWrapPoly σ pσ t))).add
        PolyBound.id).add (PolyBound.const 150)
      pInner.comp (quantBoundPoly σ t)
  | _, _, _, _, .allB _ _ => PolyBound.const 10

end PNP.S12ToG1Star
