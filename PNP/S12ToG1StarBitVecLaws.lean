import PNP.S12ToG1StarArithCore

/-!
# Bit-Vector Wire Algebra, Circuit Primitive Specifications & `PV₁` / `BASIC` Axioms in `G_1^*`

This module extends the quantified propositional proof combinators and Tseitin engine from
`PNP.S12ToG1StarArithCore` with:

1. **Section 1 — Size-Bundled Proofs (`GStarBounded`), Uniform `polyCost` Envelopes & Circuit
   Unpacking/Packing:**
   - Constructive size-bundled `GStarProof` records (`GStarBounded r Γ Δ B`) with closed additive
     and iterative composition laws (`polyCost`), list-map lifting (`gStarB_disjMapImp`,
     `gStarB_conjMapImp`), and Tseitin circuit introduction/elimination (`g1StarB_elimCircuitDef`,
     `g1StarB_unpackCircuitL`, `g1StarB_packCircuitR`).
2. **Section 2 — Atomic Bit-Vector Algebra (`bvEqList`, `LeChain`, `SuccRel`) in `G_0^*`:**
   - Bitwise equality equivalence laws (`refl`, `symm`, `trans`), unsigned comparison chain laws
     (`leZero`, `leRefl`, `leCongr`, `leTrans`, `leAntisym`, `leTotal`, `leS0`, `halfLe`, `s0LeS1`,
     `le_shiftRight_mono`), and ripple-carry `+ 1` arithmetic (`succ_le_s1`, `succ_mono`, `leOrGt`).
3. **Section 3 — Flat-Gate `G_0^*` Circuit Primitive Specs & `compileFunc` Congruence:**
   - Gate-level Tseitin accessors for `addIff`, `addIte`, `addIsZero`, `addBvEqFlex`,
     `addBvLeFlex`, `addBvIte`, `addBvMin`, `addSuffixOr`, `addIsBitLenVec`, `addSmash`,
     `addInputVec`, and full structural bit-vector congruence across arbitrary circuits and widths
     for every pure `PV₁` function (`g0StarB_compileFunc_bvEq_congr`) and term
     (`g0StarB_compileTerm_bvEq_congr`, `g0StarB_compileTerm_subst`).
4. **Section 4 — `succFunc`, `bitLenFunc`, All 14 `PV1EqAx` & All 15 `BussBasicAx` in `G_1^*`:**
   - Top-down `compileLRNLoop` base and step specifications (`lrnBase`, `lrnStepEven`,
     `lrnStepOdd`), ripple-carry `+ 1` verification of `succFunc`, bit-length order laws
     (`bitLenZero`, `bitLenLeSelf`, `bitLenMono`), and polynomial-size `G_1^*` derivations of every
     pure `PV₁` defining equation (`g1StarB_pv1EqAx`) and Buss `BASIC` axiom (`g1StarB_bussBasicAx`).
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

/-! ## Section 1: Size-Bundled Proofs (`GStarBounded`), `polyCost` & Circuit Unpacking/Packing -/

/-- Constructive `G_r^*` proof paired with an explicit `gStarSize` upper bound `B`. -/
structure GStarBounded (r : Nat) (Γ Δ : List QForm) (B : Nat) : Type where
  proof : GStarProof r Γ Δ
  size_le : gStarSize proof ≤ B

/-- Uniform polynomial overhead envelope `P * (|Γ| + |Δ| + P + 20)^2 * (seqSize Γ Δ + P + 20)`,
closed under additive composition, context extension, and bounded iteration with fixed degree. -/
def polyCost (P : Nat) (Γ Δ : List QForm) : Nat :=
  P * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20)

/-- `polyCost` is monotone in the budget parameter `P`. -/
theorem polyCost_mono {P₁ P₂ : Nat} (hP : P₁ ≤ P₂) (Γ Δ : List QForm) :
    polyCost P₁ Γ Δ ≤ polyCost P₂ Γ Δ := by
  dsimp only [polyCost]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul hP (Nat.pow_le_pow_left (by omega) 2))
    (by omega)

/-- `polyCost` is monotone under consing onto the antecedent. -/
theorem polyCost_mono_consL (P : Nat) (Γ Δ : List QForm) (φ : QForm) :
    polyCost P Γ Δ ≤ polyCost P (φ :: Γ) Δ := by
  dsimp only [polyCost]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
    (by simp only [seqSize, qListSize]; omega)

/-- `polyCost` is monotone under consing onto the succedent. -/
theorem polyCost_mono_consR (P : Nat) (Γ Δ : List QForm) (φ : QForm) :
    polyCost P Γ Δ ≤ polyCost P Γ (φ :: Δ) := by
  dsimp only [polyCost]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by simp only [List.length_cons]; omega) 2))
    (by simp only [seqSize, qListSize]; omega)

/-- `polyCost` is monotone under appending a prefix onto the antecedent. -/
theorem polyCost_mono_appendL (P : Nat) (E Γ Δ : List QForm) :
    polyCost P Γ Δ ≤ polyCost P (E ++ Γ) Δ := by
  dsimp only [polyCost]
  exact Nat.mul_le_mul
    (Nat.mul_le_mul_left P (Nat.pow_le_pow_left (by simp only [List.length_append]; omega) 2))
    (by simp only [seqSize, qListSize_append]; omega)

/-- `polyCost` absorbs an extra context extension `(E₁, E₂)` into the budget parameter `P`. -/
theorem polyCost_ext {P₁ P₂ K Q : Nat} (Γ Δ E₁ E₂ : List QForm)
    (hLen : E₁.length + E₂.length ≤ K) (hQ : qListSize E₁ + qListSize E₂ ≤ Q)
    (hPK : P₁ + K ≤ P₂) (hPQ : P₁ + Q ≤ P₂) :
    polyCost P₁ (E₁ ++ Γ) (E₂ ++ Δ) ≤
      P₁ * (Γ.length + Δ.length + P₂ + 20) ^ 2 * (seqSize Γ Δ + P₂ + 20) := by
  dsimp only [polyCost]
  have h1 : (E₁ ++ Γ).length + (E₂ ++ Δ).length + P₁ + 20 ≤ Γ.length + Δ.length + P₂ + 20 := by
    simp only [List.length_append]; omega
  have h2 : seqSize (E₁ ++ Γ) (E₂ ++ Δ) + P₁ + 20 ≤ seqSize Γ Δ + P₂ + 20 := by
    simp only [seqSize, qListSize_append]; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left P₁ (Nat.pow_le_pow_left h1 2)) h2

/-- Additive composition of two `polyCost` terms over extended contexts. -/
theorem polyCost_add_ext {P₁ P₂ P K₁ Q₁ K₂ Q₂ : Nat} (Γ Δ E₁L E₁R E₂L E₂R : List QForm)
    (hL1 : E₁L.length + E₁R.length ≤ K₁) (hQ1 : qListSize E₁L + qListSize E₁R ≤ Q₁)
    (hL2 : E₂L.length + E₂R.length ≤ K₂) (hQ2 : qListSize E₂L + qListSize E₂R ≤ Q₂)
    (hP1 : P₁ + K₁ ≤ P) (hP1q : P₁ + Q₁ ≤ P)
    (hP2 : P₂ + K₂ ≤ P) (hP2q : P₂ + Q₂ ≤ P)
    (hSum : P₁ + P₂ ≤ P) :
    polyCost P₁ (E₁L ++ Γ) (E₁R ++ Δ) + polyCost P₂ (E₂L ++ Γ) (E₂R ++ Δ) ≤ polyCost P Γ Δ := by
  have h1 := polyCost_ext Γ Δ E₁L E₁R hL1 hQ1 hP1 hP1q
  have h2 := polyCost_ext Γ Δ E₂L E₂R hL2 hQ2 hP2 hP2q
  set A := (Γ.length + Δ.length + P + 20) ^ 2
  set B := seqSize Γ Δ + P + 20
  have hAdd : P₁ * A * B + P₂ * A * B = (P₁ + P₂) * A * B := by
    rw [← Nat.add_mul, ← Nat.add_mul]
  have hLe : (P₁ + P₂) * A * B ≤ P * A * B :=
    Nat.mul_le_mul_right B (Nat.mul_le_mul_right A hSum)
  change polyCost P₁ (E₁L ++ Γ) (E₁R ++ Δ) + polyCost P₂ (E₂L ++ Γ) (E₂R ++ Δ) ≤ P * A * B
  omega

/-- Direct additive composition of two `polyCost` terms on the same sequent. -/
theorem polyCost_add {P₁ P₂ P : Nat} (Γ Δ : List QForm) (h : P₁ + P₂ ≤ P) :
    polyCost P₁ Γ Δ + polyCost P₂ Γ Δ ≤ polyCost P Γ Δ := by
  simpa only [List.nil_append] using
    polyCost_add_ext (K₁ := 0) (Q₁ := 0) (K₂ := 0) (Q₂ := 0) Γ Δ [] [] [] []
      (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0) (Nat.le_refl 0)
      (by omega) (by omega) (by omega) (by omega) h

/-- `seqSize Γ Δ` is bounded by `polyCost 1 Γ Δ`. -/
theorem seqSize_le_polyCost (Γ Δ : List QForm) :
    seqSize Γ Δ ≤ polyCost 1 Γ Δ := by
  dsimp only [polyCost]
  have hsq : 1 ≤ (Γ.length + Δ.length + 1 + 20) ^ 2 := by
    have h1 : 1 ≤ Γ.length + Δ.length + 1 + 20 := by omega
    simpa only [Nat.pow_two] using Nat.mul_le_mul h1 h1
  have h1 : seqSize Γ Δ ≤ seqSize Γ Δ + 1 + 20 := by omega
  have h2 := Nat.mul_le_mul hsq h1
  simpa only [Nat.one_mul] using h2

/-- Relax the upper bound on a `GStarBounded` derivation. -/
def GStarBounded.mono {r : Nat} {Γ Δ : List QForm} {B₁ B₂ : Nat}
    (d : GStarBounded r Γ Δ B₁) (h : B₁ ≤ B₂) : GStarBounded r Γ Δ B₂ :=
  ⟨d.proof, Nat.le_trans d.size_le h⟩

/-- Transport the antecedent list of a `GStarBounded` derivation along an equality. -/
def GStarBounded.castL {r : Nat} {Γ₁ Γ₂ Δ : List QForm} {B : Nat}
    (h : Γ₁ = Γ₂) (d : GStarBounded r Γ₁ Δ B) : GStarBounded r Γ₂ Δ B :=
  ⟨gStarCastL h d.proof, by rw [gStarSize_castL]; exact d.size_le⟩

/-- Transport the succedent list of a `GStarBounded` derivation along an equality. -/
def GStarBounded.castR {r : Nat} {Γ Δ₁ Δ₂ : List QForm} {B : Nat}
    (h : Δ₁ = Δ₂) (d : GStarBounded r Γ Δ₁ B) : GStarBounded r Γ Δ₂ B :=
  ⟨gStarCastR h d.proof, by rw [gStarSize_castR]; exact d.size_le⟩

/-- Transport both the succedent and `polyCost` bound along a succedent equality. -/
def GStarBounded.castRPoly {r P : Nat} {Γ Δ₁ Δ₂ : List QForm} (h : Δ₁ = Δ₂)
    (d : GStarBounded r Γ Δ₁ (polyCost P Γ Δ₁)) :
    GStarBounded r Γ Δ₂ (polyCost P Γ Δ₂) :=
  h ▸ d

/-- Lift a `GStarBounded` derivation to a higher quantifier rank `r₁ ≤ r₂`. -/
def GStarBounded.monoRank {r₁ r₂ : Nat} {Γ Δ : List QForm} {B : Nat}
    (h : r₁ ≤ r₂) (d : GStarBounded r₁ Γ Δ B) : GStarBounded r₂ Γ Δ B :=
  ⟨gStarMonoRank h d.proof, by rw [gStar_mono_rank]; exact d.size_le⟩

/-- Bounded axiom leaf `Γ ⊢ Δ` when `φ ∈ Γ` and `φ ∈ Δ`. -/
def GStarBounded.ax {r : Nat} {Γ Δ : List QForm} (φ : QForm) (hL : φ ∈ Γ) (hR : φ ∈ Δ) :
    GStarBounded r Γ Δ (seqSize Γ Δ) :=
  ⟨.ax φ hL hR, Nat.le_refl _⟩

/-- Bounded `Σ^q_r`-cut combining `d₁ : Γ ⊢ A :: Δ` and `d₂ : A :: Γ ⊢ Δ`. -/
def GStarBounded.cut {r : Nat} {Γ Δ : List QForm} {B₁ B₂ : Nat} (A : QForm)
    (hSig : IsSigmaQ r A = true)
    (d₁ : GStarBounded r Γ (A :: Δ) B₁) (d₂ : GStarBounded r (A :: Γ) Δ B₂) :
    GStarBounded r Γ Δ (seqSize Γ Δ + B₁ + B₂) :=
  ⟨.cut A hSig d₁.proof d₂.proof, by
    have h1 := d₁.size_le; have h2 := d₂.size_le
    simp only [gStarSize]; omega⟩

/-- Bounded quantifier-free cut in `G_r^*`. -/
def GStarBounded.cutQFree {r : Nat} {Γ Δ : List QForm} {B₁ B₂ : Nat} (A : QForm)
    (hQF : IsQFree A = true)
    (d₁ : GStarBounded r Γ (A :: Δ) B₁) (d₂ : GStarBounded r (A :: Γ) Δ B₂) :
    GStarBounded r Γ Δ (seqSize Γ Δ + B₁ + B₂) :=
  GStarBounded.cut A (isSigmaQ_of_isQFree r hQF) d₁ d₂

/-- Bounded `Π^q_r`-cut via `gStarCutPi`. -/
def GStarBounded.cutPi {r : Nat} {Γ Δ : List QForm} {B₁ B₂ : Nat} (A : QForm)
    (hPi : IsPiQ r A = true)
    (d₁ : GStarBounded r Γ (A :: Δ) B₁) (d₂ : GStarBounded r (A :: Γ) Δ B₂) :
    GStarBounded r Γ Δ (B₁ + B₂ + 3 * seqSize Γ Δ + 2 * qSize A + 2) :=
  ⟨gStarCutPi A hPi d₁.proof d₂.proof, by
    rw [gStarCutPi_size]; have h1 := d₁.size_le; have h2 := d₂.size_le; omega⟩

/-- Bounded structural subset transfer `gStarSubset` with explicit `polyCost` overhead. -/
def GStarBounded.subset {r : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List QForm} {B : Nat}
    (hL : ∀ a ∈ Γ₁, a ∈ Γ₂) (hR : ∀ b ∈ Δ₁, b ∈ Δ₂)
    (d : GStarBounded r Γ₁ Δ₁ B) :
    GStarBounded r Γ₂ Δ₂
      (B + 4 * (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 1) ^ 2 *
        (seqSize Γ₁ Δ₁ + seqSize Γ₂ Δ₂)) :=
  ⟨gStarSubset hL hR d.proof, by
    have h1 := gStarSubset_size hL hR d.proof
    have h2 := d.size_le; omega⟩

/-- Bounded structural subset transfer expressed in `polyCost` form whenever `Γ₁, Δ₁` have bounded
excess over `Γ₂, Δ₂`. -/
def GStarBounded.subsetPoly {r : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List QForm} {B K Q : Nat}
    (hL : ∀ a ∈ Γ₁, a ∈ Γ₂) (hR : ∀ b ∈ Δ₁, b ∈ Δ₂)
    (hLen : Γ₁.length + Δ₁.length ≤ Γ₂.length + Δ₂.length + K)
    (hSz : seqSize Γ₁ Δ₁ ≤ seqSize Γ₂ Δ₂ + Q)
    (d : GStarBounded r Γ₁ Δ₁ B) :
    GStarBounded r Γ₂ Δ₂ (B + polyCost (32 + K + Q) Γ₂ Δ₂) :=
  (d.subset hL hR).mono (by
    apply Nat.add_le_add_left
    dsimp only [polyCost]
    have h1 : Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 1 ≤
        2 * (Γ₂.length + Δ₂.length + (32 + K + Q) + 20) := by omega
    have h2 : (Γ₁.length + Γ₂.length + Δ₁.length + Δ₂.length + 1) ^ 2 ≤
        4 * (Γ₂.length + Δ₂.length + (32 + K + Q) + 20) ^ 2 := by
      have hsq := Nat.pow_le_pow_left h1 2
      have h4 : (2 * (Γ₂.length + Δ₂.length + (32 + K + Q) + 20)) ^ 2 =
          4 * (Γ₂.length + Δ₂.length + (32 + K + Q) + 20) ^ 2 := by
        simp only [Nat.pow_two]; rw [Nat.mul_assoc 2, Nat.mul_left_comm _ 2, ← Nat.mul_assoc 2 2]
      rw [h4] at hsq; exact hsq
    have h3 : seqSize Γ₁ Δ₁ + seqSize Γ₂ Δ₂ ≤ 2 * (seqSize Γ₂ Δ₂ + (32 + K + Q) + 20) := by omega
    have hProd := Nat.mul_le_mul (Nat.mul_le_mul_left 4 h2) h3
    have hRe : 4 * (4 * (Γ₂.length + Δ₂.length + (32 + K + Q) + 20) ^ 2) *
        (2 * (seqSize Γ₂ Δ₂ + (32 + K + Q) + 20)) =
        32 * (Γ₂.length + Δ₂.length + (32 + K + Q) + 20) ^ 2 *
          (seqSize Γ₂ Δ₂ + (32 + K + Q) + 20) := by
      set U := (Γ₂.length + Δ₂.length + (32 + K + Q) + 20) ^ 2
      set V := seqSize Γ₂ Δ₂ + (32 + K + Q) + 20
      calc 4 * (4 * U) * (2 * V)
          = (16 * U) * (2 * V) := by rw [← Nat.mul_assoc 4 4 U]
        _ = 16 * (U * (2 * V)) := Nat.mul_assoc 16 U (2 * V)
        _ = 16 * (2 * (U * V)) := by rw [Nat.mul_left_comm U 2 V]
        _ = 32 * (U * V) := by rw [← Nat.mul_assoc]
        _ = 32 * U * V := (Nat.mul_assoc 32 U V).symm
    have h32 : 32 ≤ 32 + K + Q := by omega
    exact Nat.le_trans hProd
      (by rw [hRe]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h32)))

/-- Bounded biconditional introduction `Γ ⊢ qIff A B :: Δ`. -/
def GStarBounded.iffIntro {r : Nat} {Γ Δ : List QForm} {A B : QForm} {B₁ B₂ : Nat}
    (d₁ : GStarBounded r (A :: Γ) (B :: Δ) B₁) (d₂ : GStarBounded r (B :: Γ) (A :: Δ) B₂) :
    GStarBounded r Γ (qIff A B :: Δ) (B₁ + B₂ + 3 * seqSize Γ Δ + 4 * qSize A + 4 * qSize B + 5) :=
  ⟨gStarIffIntro d₁.proof d₂.proof, by
    rw [gStarIffIntro_size]; have h1 := d₁.size_le; have h2 := d₂.size_le; omega⟩

/-- Bounded small-arity `G_0^*` Boolean rule (`k ≤ 6`, `|Γs| ≤ 5`, `M ≤ 50`, atoms of `qSize ≤ A`). -/
def g0StarBRule {k : Nat} (xs : Fin k → QForm) (hQF : ∀ j, IsQFree (xs j) = true)
    (Γs : List (BoolForm k)) (goal : BoolForm k) (Γ Δ : List QForm)
    (hValid : boolSeqValidAll Γs [goal] = true) (hIn : ∀ g ∈ Γs, g.inst xs ∈ Γ)
    (A : Nat) (hA : 1 ≤ A) (hxs : ∀ j, qSize (xs j) ≤ A)
    (hk : k ≤ 6) (hLen : Γs.length ≤ 5)
    (hM : (∀ g ∈ Γs, g.size ≤ 50) ∧ goal.size ≤ 50) :
    GStarBounded 0 Γ (goal.inst xs :: Δ) (polyCost (400 * A + 1000) Γ Δ) := by
  refine ⟨g0StarRule xs hQF Γs goal Γ Δ hValid hIn, ?_⟩
  have hR := g0StarRule_size xs hQF Γs goal Γ Δ hValid hIn A 50 hA hxs hM
  have h2k : 2 ^ k ≤ 64 := Nat.pow_le_pow_right (Nat.le_succ 1) hk
  have hk2 : k * k ≤ 36 := Nat.mul_le_mul hk hk
  have hGoalSz : qSize (goal.inst xs) ≤ 50 * A :=
    Nat.le_trans (BoolForm.qSize_inst_le xs A hA hxs goal) (Nat.mul_le_mul_right A hM.2)
  set P := 400 * A + 1000
  set N := Γ.length + Δ.length + P + 20
  have hC1 : 2 ^ k * (3 * 50 + 2 * (k + Γs.length + 1 + Γ.length + Δ.length) + 1 + (k * k + k)) +
      Γs.length * (2 * (Γs.length + Γ.length) + 1) ≤ P * (N ^ 2) := by
    have hA1 : 2 ^ k * (3 * 50 + 2 * (k + Γs.length + 1 + Γ.length + Δ.length) + 1 + (k * k + k)) ≤
        64 * (2 * Γ.length + 2 * Δ.length + 220) := Nat.mul_le_mul h2k (by omega)
    have hB1 : Γs.length * (2 * (Γs.length + Γ.length) + 1) ≤ 5 * (2 * Γ.length + 11) :=
      Nat.mul_le_mul hLen (by omega)
    have hLin : 64 * (2 * Γ.length + 2 * Δ.length + 220) + 5 * (2 * Γ.length + 11) ≤ 150 * N := by
      simp only [N, P]; omega
    have hN1 : 1 ≤ N := by simp only [N]; omega
    have hNN : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right N hN1
    have h150 : 150 ≤ P := by simp only [P]; omega
    exact Nat.le_trans (Nat.add_le_add hA1 hB1) (Nat.le_trans hLin (Nat.mul_le_mul h150 hNN))
  have hC2 : seqSize Γ (goal.inst xs :: Δ) + (k + (Γs.length + 1) * 50) * A ≤
      seqSize Γ Δ + P + 20 := by
    have hKA : (k + (Γs.length + 1) * 50) * A ≤ 310 * A := Nat.mul_le_mul_right A (by omega)
    simp only [seqSize, qListSize, P]; omega
  dsimp only [polyCost]
  exact Nat.le_trans hR (Nat.mul_le_mul hC1 hC2)

/-- Variant of `g0StarBRule` whose `polyCost` bound already includes `goal.inst xs` in the succedent. -/
def g0StarBRuleR {k : Nat} (xs : Fin k → QForm) (hQF : ∀ j, IsQFree (xs j) = true)
    (Γs : List (BoolForm k)) (goal : BoolForm k) (Γ Δ : List QForm)
    (hValid : boolSeqValidAll Γs [goal] = true) (hIn : ∀ g ∈ Γs, g.inst xs ∈ Γ)
    (A : Nat) (hA : 1 ≤ A) (hxs : ∀ j, qSize (xs j) ≤ A)
    (hk : k ≤ 6) (hLen : Γs.length ≤ 5)
    (hM : (∀ g ∈ Γs, g.size ≤ 50) ∧ goal.size ≤ 50) :
    GStarBounded 0 Γ (goal.inst xs :: Δ) (polyCost (400 * A + 1000) Γ (goal.inst xs :: Δ)) :=
  (g0StarBRule xs hQF Γs goal Γ Δ hValid hIn A hA hxs hk hLen hM).mono
    (polyCost_mono_consR _ Γ Δ _)

/-- Bounded small-arity `G_0^*` Boolean refutation (`k ≤ 6`, `|Γs| ≤ 6`, `M ≤ 30`, atoms `qSize ≤ A`). -/
def g0StarBRuleBot {k : Nat} (xs : Fin k → QForm) (hQF : ∀ j, IsQFree (xs j) = true)
    (Γs : List (BoolForm k)) (Γ Δ : List QForm)
    (hValid : boolSeqValidAll Γs [] = true) (hIn : ∀ g ∈ Γs, g.inst xs ∈ Γ)
    (A : Nat) (hA : 1 ≤ A) (hxs : ∀ j, qSize (xs j) ≤ A)
    (hk : k ≤ 6) (hLen : Γs.length ≤ 6) (hM : ∀ g ∈ Γs, g.size ≤ 30) :
    GStarBounded 0 Γ Δ (polyCost (400 * A + 1000) Γ Δ) := by
  refine ⟨g0StarRuleBot xs hQF Γs Γ Δ hValid hIn, ?_⟩
  have hR := g0StarRuleBot_size xs hQF Γs Γ Δ hValid hIn A 30 hA hxs hM
  have h2k : 2 ^ k ≤ 64 := Nat.pow_le_pow_right (Nat.le_succ 1) hk
  have hk2 : k * k ≤ 36 := Nat.mul_le_mul hk hk
  set P := 400 * A + 1000
  set N := Γ.length + Δ.length + P + 20
  have hC1 : 2 ^ k * (3 * 30 + 2 * (k + Γs.length + 0 + Γ.length + Δ.length) + 1 + (k * k + k)) +
      Γs.length * (2 * (Γs.length + Γ.length) + 1) ≤ P * (N ^ 2) := by
    have hA1 : 2 ^ k * (3 * 30 + 2 * (k + Γs.length + 0 + Γ.length + Δ.length) + 1 + (k * k + k)) ≤
        64 * (2 * Γ.length + 2 * Δ.length + 160) := Nat.mul_le_mul h2k (by omega)
    have hB1 : Γs.length * (2 * (Γs.length + Γ.length) + 1) ≤ 6 * (2 * Γ.length + 13) :=
      Nat.mul_le_mul hLen (by omega)
    have hLin : 64 * (2 * Γ.length + 2 * Δ.length + 160) + 6 * (2 * Γ.length + 13) ≤ 150 * N := by
      simp only [N, P]; omega
    have hN1 : 1 ≤ N := by simp only [N]; omega
    have hNN : N ≤ N ^ 2 := by rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right N hN1
    have h150 : 150 ≤ P := by simp only [P]; omega
    exact Nat.le_trans (Nat.add_le_add hA1 hB1) (Nat.le_trans hLin (Nat.mul_le_mul h150 hNN))
  have hC2 : seqSize Γ Δ + (k + (Γs.length + 1) * 30) * A ≤ seqSize Γ Δ + P + 20 := by
    have hKA : (k + (Γs.length + 1) * 30) * A ≤ 220 * A := Nat.mul_le_mul_right A (by omega)
    simp only [P]; omega
  dsimp only [polyCost]
  exact Nat.le_trans hR (Nat.mul_le_mul hC1 hC2)

/-- Bounded continuation-style `G_0^*` cut-accumulator with `polyCost` overhead. -/
def g0StarBAccumCuts {Γ Δ : List QForm} (F : Nat → QForm) (hQF : ∀ k, IsQFree (F k) = true)
    (Pstep S BCont : Nat) (n : Nat)
    (hS : ∀ k < n, qSize (F k) ≤ S)
    (steps : ∀ k < n, GStarBounded 0 (accumList F k ++ Γ) (F k :: Δ)
      (polyCost Pstep (accumList F k ++ Γ) Δ))
    (dCont : GStarBounded 0 (accumList F n ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (n * (Pstep + S + 2) + Pstep + 1) Γ Δ) := by
  set P := n * (Pstep + S + 2) + Pstep + 1
  set BStep := Pstep * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20)
  refine ⟨g0StarAccumCuts F hQF n (fun k hk => (steps k hk).proof) dCont.proof, ?_⟩
  have hStepB : ∀ k (hk : k < n), gStarSize (steps k hk).proof ≤ BStep := by
    intro k hk
    refine Nat.le_trans (steps k hk).size_le ?_
    have hL : (accumList F k).length + ([] : List QForm).length ≤ n := by
      simp only [accumList_length, List.length_nil]; omega
    have hQ : qListSize (accumList F k) + qListSize [] ≤ n * S := by
      have hq := qListSize_accumList_le F S k (fun j hj => hS j (Nat.lt_trans hj hk))
      have hkn : k * S ≤ n * S := Nat.mul_le_mul_right S (Nat.le_of_lt hk)
      simp only [qListSize]; omega
    have hPn : Pstep + n ≤ P := by
      have hn : n * 1 ≤ n * (Pstep + S + 2) := Nat.mul_le_mul_left n (by omega)
      simp only [P, Nat.mul_one] at hn ⊢; omega
    have hPnS : Pstep + n * S ≤ P := by
      have hns : n * S ≤ n * (Pstep + S + 2) := Nat.mul_le_mul_left n (by omega)
      simp only [P]; omega
    simpa only [List.nil_append] using polyCost_ext Γ Δ (accumList F k) [] hL hQ hPn hPnS
  have hAcc := g0StarAccumCuts_size F hQF BStep S n
    (fun k hk => (steps k hk).proof) dCont.proof hS hStepB
  refine Nat.le_trans hAcc (Nat.add_le_add dCont.size_le ?_)
  set A := (Γ.length + Δ.length + P + 20) ^ 2
  set M := seqSize Γ Δ + P + 20
  have hA1 : 1 ≤ A := by
    have h1 : 1 ≤ Γ.length + Δ.length + P + 20 := by omega
    simpa only [A, Nat.pow_two] using Nat.mul_le_mul h1 h1
  have hTail : seqSize Γ Δ + n * S ≤ A * M := by
    have hns : n * S ≤ P := by
      have := Nat.mul_le_mul_left n (by omega : S ≤ Pstep + S + 2)
      simp only [P]; omega
    have hLe : seqSize Γ Δ + n * S ≤ M := by simp only [M]; omega
    exact Nat.le_trans hLe (Nat.le_mul_of_pos_left M hA1)
  have hOne : BStep + seqSize Γ Δ + n * S ≤ (Pstep + 1) * A * M := by
    have hDist : (Pstep + 1) * A * M = Pstep * A * M + A * M := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    change Pstep * A * M + seqSize Γ Δ + n * S ≤ (Pstep + 1) * A * M
    omega
  have hMul := Nat.mul_le_mul_left n hOne
  have hRe : n * ((Pstep + 1) * A * M) = (n * (Pstep + 1)) * A * M := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  have hNP : n * (Pstep + 1) ≤ P := by
    have := Nat.mul_le_mul_left n (by omega : Pstep + 1 ≤ Pstep + S + 2)
    simp only [P]; omega
  dsimp only [polyCost]
  exact Nat.le_trans hMul (by rw [hRe]; exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A hNP))

private theorem qSize_qDisj_le : ∀ fs : List QForm, qSize (qDisj fs) ≤ qListSize fs + fs.length + 1
  | [] => by simp [qDisj, qSize, qListSize]
  | a :: rest => by
      have ih := qSize_qDisj_le rest
      simp only [qDisj, qSize, qListSize, List.length_cons]; omega

private theorem qSize_qConj_le : ∀ fs : List QForm, qSize (qConj fs) ≤ qListSize fs + fs.length + 1
  | [] => by simp [qConj, qSize, qListSize]
  | a :: rest => by
      have ih := qSize_qConj_le rest
      simp only [qConj, qSize, qListSize, List.length_cons]; omega

/-- Lift pairwise implications `∀ k < n, A k :: Γ ⊢ B k :: Δ` to `qDisj A :: Γ ⊢ qDisj B :: Δ` in
strictly additive proof size. -/
def gStarB_disjMapImp {r : Nat} {Γ Δ : List QForm} (BStep : Nat) :
    (as bs : List QForm) → as.length = bs.length →
    (∀ (k : Nat) (h1 : k < as.length) (h2 : k < bs.length),
      GStarBounded r (as[k]'h1 :: Γ) (bs[k]'h2 :: Δ) BStep) →
    GStarBounded r (qDisj as :: Γ) (qDisj bs :: Δ)
      (as.length * (BStep + 5 * seqSize Γ Δ + 6 * qListSize as + 6 * qListSize bs + 8 * as.length + 24) +
        seqSize Γ Δ + 2)
  | [], [], _, _ =>
      ⟨.botL List.mem_cons_self, by simp only [qDisj, gStarSize, seqSize, qListSize, qSize]; omega⟩
  | a :: as', b :: bs', hlen, hStep => by
      have hlen' : as'.length = bs'.length := by simp only [List.length_cons] at hlen; omega
      let d0 := hStep 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      let dRest := gStarB_disjMapImp BStep as' bs' hlen'
        (fun k h1 h2 => hStep (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      let hProof : GStarProof r (qDisj (a :: as') :: Γ) (qDisj (b :: bs') :: Δ) :=
        .orR b (qDisj bs')
          (.orL a (qDisj as')
            (.exchangeR (Δ₁ := []) (qDisj bs') b (.weakenR (qDisj bs') d0.proof))
            (.weakenR b dRest.proof))
      refine ⟨hProof, ?_⟩
      have h1 := d0.size_le
      have h2 := dRest.size_le
      have hqa := qSize_qDisj_le as'
      have hqb := qSize_qDisj_le bs'
      have hDist : (as'.length + 1) *
          (BStep + 5 * seqSize Γ Δ + 6 * (qSize a + qListSize as') +
            6 * (qSize b + qListSize bs') + 8 * (as'.length + 1) + 24) =
          as'.length *
            (BStep + 5 * seqSize Γ Δ + 6 * (qSize a + qListSize as') +
              6 * (qSize b + qListSize bs') + 8 * (as'.length + 1) + 24) +
          (BStep + 5 * seqSize Γ Δ + 6 * (qSize a + qListSize as') +
            6 * (qSize b + qListSize bs') + 8 * (as'.length + 1) + 24) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hMono : as'.length *
          (BStep + 5 * seqSize Γ Δ + 6 * qListSize as' + 6 * qListSize bs' + 8 * as'.length + 24) ≤
          as'.length *
          (BStep + 5 * seqSize Γ Δ + 6 * (qSize a + qListSize as') +
            6 * (qSize b + qListSize bs') + 8 * (as'.length + 1) + 24) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [hProof, gStarSize, List.nil_append, seqSize, qListSize, qDisj, qSize,
        List.length_cons] at h1 h2 hDist hMono ⊢
      omega
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, [], hlen, _ => nomatch hlen

/-- Lift pairwise implications `∀ k < n, A k :: Γ ⊢ B k :: Δ` to `qConj A :: Γ ⊢ qConj B :: Δ` in
strictly additive proof size. -/
def gStarB_conjMapImp {r : Nat} {Γ Δ : List QForm} (BStep : Nat) :
    (as bs : List QForm) → as.length = bs.length →
    (∀ (k : Nat) (h1 : k < as.length) (h2 : k < bs.length),
      GStarBounded r (as[k]'h1 :: Γ) (bs[k]'h2 :: Δ) BStep) →
    GStarBounded r (qConj as :: Γ) (qConj bs :: Δ)
      (as.length * (BStep + 5 * seqSize Γ Δ + 6 * qListSize as + 6 * qListSize bs + 8 * as.length + 24) +
        seqSize Γ Δ + 2)
  | [], [], _, _ =>
      ⟨.topR List.mem_cons_self, by simp only [qConj, gStarSize, seqSize, qListSize, qSize]; omega⟩
  | a :: as', b :: bs', hlen, hStep => by
      have hlen' : as'.length = bs'.length := by simp only [List.length_cons] at hlen; omega
      let d0 := hStep 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
      let dRest := gStarB_conjMapImp BStep as' bs' hlen'
        (fun k h1 h2 => hStep (k + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
      let hProof : GStarProof r (qConj (a :: as') :: Γ) (qConj (b :: bs') :: Δ) :=
        .andL a (qConj as')
          (.andR b (qConj bs')
            (.exchangeL (Γ₁ := []) (qConj as') a (.weakenL (qConj as') d0.proof))
            (.weakenL a dRest.proof))
      refine ⟨hProof, ?_⟩
      have h1 := d0.size_le
      have h2 := dRest.size_le
      have hqa := qSize_qConj_le as'
      have hqb := qSize_qConj_le bs'
      have hDist : (as'.length + 1) *
          (BStep + 5 * seqSize Γ Δ + 6 * (qSize a + qListSize as') +
            6 * (qSize b + qListSize bs') + 8 * (as'.length + 1) + 24) =
          as'.length *
            (BStep + 5 * seqSize Γ Δ + 6 * (qSize a + qListSize as') +
              6 * (qSize b + qListSize bs') + 8 * (as'.length + 1) + 24) +
          (BStep + 5 * seqSize Γ Δ + 6 * (qSize a + qListSize as') +
            6 * (qSize b + qListSize bs') + 8 * (as'.length + 1) + 24) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hMono : as'.length *
          (BStep + 5 * seqSize Γ Δ + 6 * qListSize as' + 6 * qListSize bs' + 8 * as'.length + 24) ≤
          as'.length *
          (BStep + 5 * seqSize Γ Δ + 6 * (qSize a + qListSize as') +
            6 * (qSize b + qListSize bs') + 8 * (as'.length + 1) + 24) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [hProof, gStarSize, List.nil_append, seqSize, qListSize, qConj, qSize,
        List.length_cons] at h1 h2 hDist hMono ⊢
      omega
  | [], _ :: _, hlen, _ => nomatch hlen
  | _ :: _, [], hlen, _ => nomatch hlen

private theorem circuitDef_eq_qConj_bv (c : QCircuit) (b : Nat) :
    qConj (circuitDefList c b) = circuitDef c b := rfl

/-- Uniform polynomial budget sufficient for unpacking/packing a circuit `c` in `G_1^*`. -/
def circuitPackBudget (c : QCircuit) : Nat :=
  (c.size + 1) * (12 * c.maxLeafSize + 80) + 120

/-- Introduce a fresh circuit's Tseitin gate equations `circuitDefList c b` into the antecedent of
any `G_1^*` sequent `Γ ⊢ Δ` via `g1Star_circuit_totality` + `gStarMultiExL` + `gStarUnpackConjL`. -/
def g1StarB_elimCircuitDef (c : QCircuit) (b : Nat) (Γ Δ : List QForm) (BCont : Nat)
    (hqf : c.inputsQFree = true) (hb : c.maxFVar ≤ b)
    (hΓ : ∀ g ∈ Γ, ∀ u, b ≤ u → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, b ≤ u → usesVarQ u d = false)
    (dCont : GStarBounded 1 (circuitDefList c b ++ Γ) Δ BCont) :
    GStarBounded 1 Γ Δ (BCont + polyCost (circuitPackBudget c) Γ Δ) := by
  have hDefQF : IsQFree (circuitDef c b) = true := isQFree_circuitDef c b hqf
  have hDefLc : lcQ 0 (circuitDef c b) = true := (Bool.and_eq_true_iff.mp hDefQF).2
  have hTotSig : IsSigmaQ 1 (closeExVars (varRange b c.size) (circuitDef c b)) = true :=
    isSigmaQ_closeExVars (isSigmaQ_of_isQFree 1 hDefQF) _
  let dTot := g1Star_circuit_totality c b Γ Δ hqf hb
    (fun g hg u hu _ => hΓ g hg u hu) (fun d hd u hu _ => hΔ d hd u hu)
  let dUnp : GStarProof 1 (circuitDef c b :: Γ) Δ :=
    gStarCastL (congrArg (· :: Γ) (circuitDef_eq_qConj_bv c b))
      (gStarUnpackConjL (circuitDefList c b) dCont.proof)
  let dExL : GStarProof 1 (closeExVars (varRange b c.size) (circuitDef c b) :: Γ) Δ :=
    gStarMultiExL hDefLc (varRange b c.size)
      (fun v hv g hg => hΓ g hg v (mem_varRange_iff.mp hv).1)
      (fun v hv d hd => hΔ d hd v (mem_varRange_iff.mp hv).1)
      dUnp
  refine ⟨.cut (closeExVars (varRange b c.size) (circuitDef c b)) hTotSig dTot dExL, ?_⟩
  have hTotSz := g1Star_circuit_totality_size c b Γ Δ hqf hb
    (fun g hg u hu _ => hΓ g hg u hu) (fun d hd u hu _ => hΔ d hd u hu)
  have hExSz := gStarMultiExL_size hDefLc (varRange b c.size)
    (fun v hv g hg => hΓ g hg v (mem_varRange_iff.mp hv).1)
    (fun v hv d hd => hΔ d hd v (mem_varRange_iff.mp hv).1) dUnp
  have hUnpSz := gStarUnpackConjL_size (circuitDefList c b) dCont.proof
  have hL : (circuitDefList c b).length = c.size := circuitDefListAux_length b c.gatesRev
  have hQ : qListSize (circuitDefList c b) ≤ c.size * (2 * c.maxLeafSize + 9) :=
    qListSize_circuitDefListAux_le b c.gatesRev
  have hD : qSize (circuitDef c b) ≤ c.size * (2 * c.maxLeafSize + 10) + 1 :=
    qSize_circuitDef_le c b
  set P := circuitPackBudget c
  set N := Γ.length + Δ.length + P + 20
  set M := seqSize Γ Δ + P + 20
  have hN1 : 1 ≤ N := by simp only [N]; omega
  have hNN : N ^ 2 = N * N := Nat.pow_two N
  have hCsP : c.size + 1 ≤ P := by
    have := Nat.le_mul_of_pos_right (c.size + 1) (by omega : 0 < 12 * c.maxLeafSize + 80)
    simp only [P, circuitPackBudget]; omega
  have hK : (c.size + 1) * (2 * c.maxLeafSize + 12) ≤ P := by
    have := Nat.mul_le_mul_left (c.size + 1) (by omega : 2 * c.maxLeafSize + 12 ≤ 12 * c.maxLeafSize + 80)
    simp only [P, circuitPackBudget]; omega
  have hQle : qListSize (circuitDefList c b) ≤ P := by
    have := Nat.mul_le_mul (by omega : c.size ≤ c.size + 1)
      (by omega : 2 * c.maxLeafSize + 9 ≤ 12 * c.maxLeafSize + 80)
    simp only [P, circuitPackBudget]; omega
  have hDle : qSize (circuitDef c b) + c.size ≤ P := by
    have := Nat.mul_le_mul (by omega : c.size ≤ c.size + 1)
      (by omega : 2 * c.maxLeafSize + 11 ≤ 12 * c.maxLeafSize + 80)
    have hmul : c.size * (2 * c.maxLeafSize + 10) + c.size = c.size * (2 * c.maxLeafSize + 11) := by
      simp only [Nat.mul_add, Nat.mul_one]; omega
    simp only [P, circuitPackBudget]; omega
  have h1 : gStarSize dTot ≤ 4 * (c.size + 1) * N * M := by
    refine Nat.le_trans hTotSz ?_
    have h4 : 4 * c.size + 15 ≤ 4 * N := by simp only [N]; omega
    have hM1 : seqSize Γ Δ + (c.size + 1) * (2 * c.maxLeafSize + 12) ≤ M := by simp only [M]; omega
    have hMul := Nat.mul_le_mul (Nat.mul_le_mul_left (c.size + 1) h4) hM1
    have hRe : (c.size + 1) * (4 * N) * M = 4 * (c.size + 1) * N * M := by
      rw [Nat.mul_left_comm (c.size + 1) 4 N, ← Nat.mul_assoc 4]
    rw [← hRe]; exact hMul
  have h2 : c.size * (seqSize (circuitDef c b :: Γ) Δ + c.size) ≤ (c.size + 1) * N * M := by
    have hS : seqSize (circuitDef c b :: Γ) Δ + c.size ≤ M := by
      simp only [M, seqSize, qListSize]; omega
    have hL1 : c.size ≤ (c.size + 1) * N := Nat.le_trans (Nat.le_succ _) (Nat.le_mul_of_pos_right _ hN1)
    exact Nat.mul_le_mul hL1 hS
  have h3 : (c.size + 1) * (c.size + 1) * (qListSize (circuitDefList c b) + seqSize Γ Δ + 2) ≤
      (c.size + 1) * N * M := by
    have hL1 : (c.size + 1) * (c.size + 1) ≤ (c.size + 1) * N :=
      Nat.mul_le_mul_left _ (by simp only [N]; omega)
    have hS : qListSize (circuitDefList c b) + seqSize Γ Δ + 2 ≤ M := by simp only [M]; omega
    exact Nat.mul_le_mul hL1 hS
  have h4 : seqSize Γ Δ ≤ (c.size + 1) * N * M := by
    have h1n : 1 ≤ (c.size + 1) * N := Nat.mul_le_mul (Nat.succ_pos _) hN1
    exact Nat.le_trans (by simp only [M]; omega : seqSize Γ Δ ≤ M) (Nat.le_mul_of_pos_left M h1n)
  have h7 : 7 * (c.size + 1) * N * M ≤ P * (N ^ 2) * M := by
    rw [hNN]
    have h7P : 7 * (c.size + 1) ≤ P := by
      have := Nat.mul_le_mul_left (c.size + 1) (by omega : 7 ≤ 12 * c.maxLeafSize + 80)
      rw [Nat.mul_comm] at this
      simp only [P, circuitPackBudget]; omega
    have hLe := Nat.mul_le_mul h7P (Nat.le_mul_of_pos_right N hN1)
    have hRe : P * (N * N) = P * (N * N) := rfl
    have hLre : 7 * (c.size + 1) * N ≤ P * (N * N) := by
      calc 7 * (c.size + 1) * N ≤ P * N := Nat.mul_le_mul_right N h7P
        _ ≤ P * (N * N) := Nat.mul_le_mul_left P (Nat.le_mul_of_pos_right N hN1)
    exact Nat.mul_le_mul_right M hLre
  have hSum7 : 4 * (c.size + 1) * N * M + (c.size + 1) * N * M + (c.size + 1) * N * M +
      (c.size + 1) * N * M = 7 * (c.size + 1) * N * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    congr 2; omega
  have hUnp : gStarSize dUnp ≤
      BCont + (c.size + 1) * (c.size + 1) * (qListSize (circuitDefList c b) + seqSize Γ Δ + 2) := by
    dsimp only [dUnp]; rw [gStarSize_castL]; rw [hL] at hUnpSz
    have hB := dCont.size_le; omega
  have hExSz' : gStarSize dExL ≤ gStarSize dUnp + c.size * (seqSize (circuitDef c b :: Γ) Δ + c.size) := by
    rw [varRange_length] at hExSz; exact hExSz
  have hRoot : gStarSize (.cut (closeExVars (varRange b c.size) (circuitDef c b)) hTotSig dTot dExL) =
      seqSize Γ Δ + (gStarSize dTot + gStarSize dExL) := rfl
  rw [hRoot]
  dsimp only [polyCost]
  change seqSize Γ Δ + (gStarSize dTot + gStarSize dExL) ≤ BCont + P * N ^ 2 * M
  omega

/-- Unpack `circuitSigma c outWire` on the LHS into its output wire `.fvar (b + outWire)` and
Tseitin gate list `circuitDefList c b` at any fresh wire block `b ≥ c.maxFVar`. -/
def g1StarB_unpackCircuitL (c : QCircuit) (outWire b : Nat) (Γ Δ : List QForm) (BCont : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) (hb : c.maxFVar ≤ b)
    (hΓ : ∀ g ∈ Γ, ∀ u, b ≤ u → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, b ≤ u → usesVarQ u d = false)
    (dCont : GStarBounded 1 (.fvar (b + outWire) :: (circuitDefList c b ++ Γ)) Δ BCont) :
    GStarBounded 1 (circuitSigma c outWire :: Γ) Δ (BCont + polyCost (circuitPackBudget c) Γ Δ) := by
  have hDefQF : IsQFree (circuitDef c b) = true := isQFree_circuitDef c b hqf
  have hDefLc : lcQ 0 (circuitDef c b) = true := (Bool.and_eq_true_iff.mp hDefQF).2
  have hAndLc : lcQ 0 (.and (circuitDef c b) (.fvar (b + outWire))) = true := by
    simp only [lcQ, hDefLc, Bool.and_self]
  let dMove : GStarProof 1 (circuitDefList c b ++ (.fvar (b + outWire) :: Γ)) Δ :=
    gStarCastL (by simp)
      (gStarMoveLRight [] (.fvar (b + outWire)) (circuitDefList c b) (suf := Γ)
        (gStarCastL (by simp) dCont.proof))
  let dUnp : GStarProof 1 (circuitDef c b :: .fvar (b + outWire) :: Γ) Δ :=
    gStarCastL (congrArg (· :: _) (circuitDef_eq_qConj_bv c b))
      (gStarUnpackConjL (circuitDefList c b) dMove)
  let dAnd : GStarProof 1 (.and (circuitDef c b) (.fvar (b + outWire)) :: Γ) Δ :=
    .andL (circuitDef c b) (.fvar (b + outWire)) dUnp
  let dEx : GStarProof 1
      (closeExVars (varRange b c.size) (.and (circuitDef c b) (.fvar (b + outWire))) :: Γ) Δ :=
    gStarMultiExL hAndLc (varRange b c.size)
      (fun v hv g hg => hΓ g hg v (mem_varRange_iff.mp hv).1)
      (fun v hv d hd => hΔ d hd v (mem_varRange_iff.mp hv).1)
      dAnd
  have hSigEq : closeExVars (varRange b c.size) (.and (circuitDef c b) (.fvar (b + outWire))) =
      circuitSigma c outWire := circuitSigmaAt_eq_circuitSigma c hout hb
  refine ⟨gStarCastL (congrArg (· :: Γ) hSigEq) dEx, ?_⟩
  rw [gStarSize_castL]
  have hExSz := gStarMultiExL_size hAndLc (varRange b c.size)
    (fun v hv g hg => hΓ g hg v (mem_varRange_iff.mp hv).1)
    (fun v hv d hd => hΔ d hd v (mem_varRange_iff.mp hv).1) dAnd
  have hUnpSz := gStarUnpackConjL_size (circuitDefList c b) dMove
  have hMvSz := gStarMoveLRight_size [] (.fvar (b + outWire)) (circuitDefList c b) (suf := Γ)
    (gStarCastL (by simp) dCont.proof)
  have hL : (circuitDefList c b).length = c.size := circuitDefListAux_length b c.gatesRev
  have hQ : qListSize (circuitDefList c b) ≤ c.size * (2 * c.maxLeafSize + 9) :=
    qListSize_circuitDefListAux_le b c.gatesRev
  have hD : qSize (circuitDef c b) ≤ c.size * (2 * c.maxLeafSize + 10) + 1 :=
    qSize_circuitDef_le c b
  set P := circuitPackBudget c
  set N := Γ.length + Δ.length + P + 20
  set M := seqSize Γ Δ + P + 20
  have hN1 : 1 ≤ N := by simp only [N]; omega
  have hNN : N ^ 2 = N * N := Nat.pow_two N
  have hQle : qListSize (circuitDefList c b) + 10 ≤ P := by
    have := Nat.mul_le_mul (by omega : c.size ≤ c.size + 1)
      (by omega : 2 * c.maxLeafSize + 9 ≤ 12 * c.maxLeafSize + 80)
    simp only [P, circuitPackBudget]; omega
  have hDle : qSize (circuitDef c b) + c.size + 10 ≤ P := by
    have := Nat.mul_le_mul (by omega : c.size ≤ c.size + 1)
      (by omega : 2 * c.maxLeafSize + 11 ≤ 12 * c.maxLeafSize + 80)
    have hmul : c.size * (2 * c.maxLeafSize + 10) + c.size = c.size * (2 * c.maxLeafSize + 11) := by
      simp only [Nat.mul_add, Nat.mul_one]; omega
    simp only [P, circuitPackBudget]; omega
  have hCsN : c.size + 1 ≤ N := by
    have := Nat.le_mul_of_pos_right (c.size + 1) (by omega : 0 < 12 * c.maxLeafSize + 80)
    simp only [N, P, circuitPackBudget]; omega
  have hMv : gStarSize dMove ≤ BCont + c.size * M := by
    dsimp only [dMove]; rw [gStarSize_castL]
    rw [gStarSize_castL] at hMvSz
    have hS : seqSize ([] ++ circuitDefList c b ++ [.fvar (b + outWire)] ++ Γ) Δ ≤ M := by
      simp only [M, seqSize, List.nil_append, qListSize_append, qListSize, qSize]; omega
    have hB := dCont.size_le
    rw [hL] at hMvSz
    have := Nat.mul_le_mul_left c.size hS
    omega
  have hUnp : gStarSize dUnp ≤ BCont + c.size * M + (c.size + 1) * (c.size + 1) * M := by
    dsimp only [dUnp]; rw [gStarSize_castL]
    rw [hL] at hUnpSz
    have hS : qListSize (circuitDefList c b) + seqSize (.fvar (b + outWire) :: Γ) Δ + 2 ≤ M := by
      simp only [M, seqSize, qListSize, qSize]; omega
    have := Nat.mul_le_mul_left ((c.size + 1) * (c.size + 1)) hS
    omega
  have hAndSz : gStarSize dAnd ≤
      BCont + c.size * M + (c.size + 1) * (c.size + 1) * M + M := by
    dsimp only [dAnd, gStarSize]
    have hS : seqSize (QForm.and (circuitDef c b) (.fvar (b + outWire)) :: Γ) Δ ≤ M := by
      simp only [M, seqSize, qListSize, qSize]; omega
    omega
  have hExSz' : gStarSize dEx ≤
      gStarSize dAnd + c.size * (seqSize (QForm.and (circuitDef c b) (.fvar (b + outWire)) :: Γ) Δ + c.size) := by
    rw [varRange_length] at hExSz; exact hExSz
  have hEx1 : c.size * (seqSize (QForm.and (circuitDef c b) (.fvar (b + outWire)) :: Γ) Δ + c.size) ≤
      c.size * M :=
    Nat.mul_le_mul_left c.size (by simp only [M, seqSize, qListSize, qSize]; omega)
  have hTot : c.size * M + (c.size + 1) * (c.size + 1) * M + M + c.size * M ≤ P * N ^ 2 * M := by
    have h1 : c.size + (c.size + 1) * (c.size + 1) + 1 + c.size ≤ 4 * (c.size + 1) * N := by
      have hsq : (c.size + 1) * (c.size + 1) ≤ (c.size + 1) * N := Nat.mul_le_mul_left _ hCsN
      have h1n : c.size + 1 ≤ (c.size + 1) * N := Nat.le_mul_of_pos_right _ hN1
      have h4 : 4 * (c.size + 1) * N =
          (c.size + 1) * N + (c.size + 1) * N + (c.size + 1) * N + (c.size + 1) * N := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        congr 1; omega
      omega
    have h4P : 4 * (c.size + 1) * N ≤ P * N ^ 2 := by
      rw [hNN]
      have h4p : 4 * (c.size + 1) ≤ P := by
        have := Nat.mul_le_mul_left (c.size + 1) (by omega : 4 ≤ 12 * c.maxLeafSize + 80)
        rw [Nat.mul_comm] at this
        simp only [P, circuitPackBudget]; omega
      exact Nat.le_trans (Nat.mul_le_mul_right N h4p)
        (Nat.mul_le_mul_left P (Nat.le_mul_of_pos_right N hN1))
    have hSum : c.size * M + (c.size + 1) * (c.size + 1) * M + M + c.size * M =
        (c.size + (c.size + 1) * (c.size + 1) + 1 + c.size) * M := by
      simp only [Nat.add_mul, Nat.one_mul]
    rw [hSum]
    exact Nat.mul_le_mul_right M (Nat.le_trans h1 h4P)
  dsimp only [polyCost]
  change gStarSize dEx ≤ BCont + P * N ^ 2 * M
  omega

/-- Pack an output-wire derivation `circuitDefList c b ++ Γ ⊢ .fvar (b + outWire) :: Δ` into
`Γ ⊢ circuitSigma c outWire :: Δ` in `G_1^*` using `g1Star_circuit_totality`. -/
def g1StarB_packCircuitR (c : QCircuit) (outWire b : Nat) (Γ Δ : List QForm) (BBody : Nat)
    (hout : outWire < c.size) (hqf : c.inputsQFree = true) (hb : c.maxFVar ≤ b)
    (hΓ : ∀ g ∈ Γ, ∀ u, b ≤ u → usesVarQ u g = false)
    (hΔ : ∀ d ∈ Δ, ∀ u, b ≤ u → usesVarQ u d = false)
    (dBody : GStarBounded 1 (circuitDefList c b ++ Γ) (.fvar (b + outWire) :: Δ) BBody) :
    GStarBounded 1 Γ (circuitSigma c outWire :: Δ) (BBody + polyCost (circuitPackBudget c) Γ Δ) := by
  have hDefQF : IsQFree (circuitDef c b) = true := isQFree_circuitDef c b hqf
  have hDefLc : lcQ 0 (circuitDef c b) = true := (Bool.and_eq_true_iff.mp hDefQF).2
  have hAndLc : lcQ 0 (.and (circuitDef c b) (.fvar (b + outWire))) = true := by
    simp only [lcQ, hDefLc, Bool.and_self]
  have hTotSig : IsSigmaQ 1 (closeExVars (varRange b c.size) (circuitDef c b)) = true :=
    isSigmaQ_closeExVars (isSigmaQ_of_isQFree 1 hDefQF) _
  have hSigFresh : ∀ u, b ≤ u → usesVarQ u (circuitSigma c outWire) = false := by
    intro u hu
    cases h : usesVarQ u (circuitSigma c outWire) with
    | false => rfl
    | true => have hlt := usesVarQ_circuitSigmaAt_lt c hout h; omega
  let dTot := g1Star_circuit_totality c b Γ (circuitSigma c outWire :: Δ) hqf hb
    (fun g hg u hu _ => hΓ g hg u hu)
    (fun d hd u hu _ => by
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hSigFresh u hu
      · exact hΔ d hd' u hu)
  let dW : GStarProof 1 (circuitDefList c b ++ (circuitDef c b :: Γ)) (.fvar (b + outWire) :: Δ) :=
    gStarCastL (by simp)
      (gStarMoveLRight [] (circuitDef c b) (circuitDefList c b) (suf := Γ)
        (gStarCastL (by simp) (.weakenL (circuitDef c b) dBody.proof)))
  let dUnp : GStarProof 1 (circuitDef c b :: circuitDef c b :: Γ) (.fvar (b + outWire) :: Δ) :=
    gStarCastL (congrArg (· :: _) (circuitDef_eq_qConj_bv c b))
      (gStarUnpackConjL (circuitDefList c b) dW)
  let dCon : GStarProof 1 (circuitDef c b :: Γ) (.fvar (b + outWire) :: Δ) :=
    .contractL (circuitDef c b) dUnp
  let dAnd : GStarProof 1 (circuitDef c b :: Γ) (.and (circuitDef c b) (.fvar (b + outWire)) :: Δ) :=
    .andR (circuitDef c b) (.fvar (b + outWire))
      (.ax (circuitDef c b) List.mem_cons_self List.mem_cons_self) dCon
  have hSigEq : closeExVars (varRange b c.size) (.and (circuitDef c b) (.fvar (b + outWire))) =
      circuitSigma c outWire := circuitSigmaAt_eq_circuitSigma c hout hb
  let dExR : GStarProof 1 (circuitDef c b :: Γ) (circuitSigma c outWire :: Δ) :=
    gStarCastR (congrArg (· :: Δ) hSigEq) (gStarMultiExRSelf hAndLc (varRange b c.size) dAnd)
  let dExL : GStarProof 1 (closeExVars (varRange b c.size) (circuitDef c b) :: Γ)
      (circuitSigma c outWire :: Δ) :=
    gStarMultiExL hDefLc (varRange b c.size)
      (fun v hv g hg => hΓ g hg v (mem_varRange_iff.mp hv).1)
      (fun v hv d hd => by
        rcases List.mem_cons.mp hd with rfl | hd'
        · exact hSigFresh v (mem_varRange_iff.mp hv).1
        · exact hΔ d hd' v (mem_varRange_iff.mp hv).1)
      dExR
  refine ⟨.cut (closeExVars (varRange b c.size) (circuitDef c b)) hTotSig dTot dExL, ?_⟩
  have hTotSz := g1Star_circuit_totality_size c b Γ (circuitSigma c outWire :: Δ) hqf hb
    (fun g hg u hu _ => hΓ g hg u hu)
    (fun d hd u hu _ => by
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hSigFresh u hu
      · exact hΔ d hd' u hu)
  have hExLSz := gStarMultiExL_size hDefLc (varRange b c.size)
    (fun v hv g hg => hΓ g hg v (mem_varRange_iff.mp hv).1)
    (fun v hv d hd => by
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hSigFresh v (mem_varRange_iff.mp hv).1
      · exact hΔ d hd' v (mem_varRange_iff.mp hv).1) dExR
  have hExRSz := gStarMultiExRSelf_size hAndLc (varRange b c.size) dAnd
  have hUnpSz := gStarUnpackConjL_size (circuitDefList c b) dW
  have hMvSz := gStarMoveLRight_size [] (circuitDef c b) (circuitDefList c b) (suf := Γ)
    (gStarCastL (by simp) (.weakenL (circuitDef c b) dBody.proof))
  have hL : (circuitDefList c b).length = c.size := circuitDefListAux_length b c.gatesRev
  have hQ : qListSize (circuitDefList c b) ≤ c.size * (2 * c.maxLeafSize + 9) :=
    qListSize_circuitDefListAux_le b c.gatesRev
  have hD : qSize (circuitDef c b) ≤ c.size * (2 * c.maxLeafSize + 10) + 1 :=
    qSize_circuitDef_le c b
  have hSig : qSize (circuitSigma c outWire) ≤ c.size * (2 * c.maxLeafSize + 11) + 3 :=
    qSize_circuitSigmaAt_le c outWire c.maxFVar
  set P := circuitPackBudget c
  set N := Γ.length + Δ.length + P + 20
  set M := seqSize Γ Δ + P + 20
  have hN1 : 1 ≤ N := by simp only [N]; omega
  have hNN : N ^ 2 = N * N := Nat.pow_two N
  have hCsN : c.size + 1 ≤ N := by
    have := Nat.le_mul_of_pos_right (c.size + 1) (by omega : 0 < 12 * c.maxLeafSize + 80)
    simp only [N, P, circuitPackBudget]; omega
  have hSumP : qListSize (circuitDefList c b) + qSize (circuitDef c b) + qSize (circuitDef c b) +
      qSize (circuitSigma c outWire) + c.size + (c.size + 1) * (2 * c.maxLeafSize + 12) + 20 ≤ P := by
    have h1 := Nat.mul_le_mul (by omega : c.size ≤ c.size + 1)
      (by omega : 2 * c.maxLeafSize + 9 ≤ 2 * c.maxLeafSize + 12)
    have h2 := Nat.mul_le_mul (by omega : c.size ≤ c.size + 1)
      (by omega : 2 * c.maxLeafSize + 10 ≤ 2 * c.maxLeafSize + 12)
    have h3 := Nat.mul_le_mul (by omega : c.size ≤ c.size + 1)
      (by omega : 2 * c.maxLeafSize + 11 ≤ 2 * c.maxLeafSize + 12)
    have h4 := Nat.mul_le_mul (by omega : c.size ≤ c.size + 1)
      (by omega : 1 ≤ 2 * c.maxLeafSize + 12)
    have h6 : 6 * ((c.size + 1) * (2 * c.maxLeafSize + 12)) ≤ (c.size + 1) * (12 * c.maxLeafSize + 80) := by
      rw [Nat.mul_left_comm]
      exact Nat.mul_le_mul_left (c.size + 1) (by omega)
    simp only [P, circuitPackBudget, Nat.mul_one] at h1 h2 h3 h4 h6 ⊢
    omega
  have hTotM : gStarSize dTot ≤ 4 * (c.size + 1) * N * M := by
    refine Nat.le_trans hTotSz ?_
    have h4 : 4 * c.size + 15 ≤ 4 * N := by simp only [N]; omega
    have hM1 : seqSize Γ (circuitSigma c outWire :: Δ) + (c.size + 1) * (2 * c.maxLeafSize + 12) ≤ M := by
      simp only [M, seqSize, qListSize]; omega
    have hMul := Nat.mul_le_mul (Nat.mul_le_mul_left (c.size + 1) h4) hM1
    have hRe : (c.size + 1) * (4 * N) * M = 4 * (c.size + 1) * N * M := by
      rw [Nat.mul_left_comm (c.size + 1) 4 N, ← Nat.mul_assoc 4]
    rw [← hRe]; exact hMul
  have hW : gStarSize dW ≤ BBody + (c.size + 1) * M := by
    dsimp only [dW]; rw [gStarSize_castL]
    rw [gStarSize_castL, hL] at hMvSz
    have hWe : gStarSize (.weakenL (circuitDef c b) dBody.proof) ≤ BBody + M := by
      simp only [gStarSize]
      have hS : seqSize (circuitDef c b :: (circuitDefList c b ++ Γ)) (.fvar (b + outWire) :: Δ) ≤ M := by
        simp only [M, seqSize, qListSize_append, qListSize, qSize]; omega
      have hB := dBody.size_le; omega
    have hS2 : seqSize ([] ++ circuitDefList c b ++ [circuitDef c b] ++ Γ) (.fvar (b + outWire) :: Δ) ≤ M := by
      simp only [M, seqSize, List.nil_append, qListSize_append, qListSize, qSize]; omega
    have hMul := Nat.mul_le_mul_left c.size hS2
    have hAdd : (c.size + 1) * M = c.size * M + M := by rw [Nat.add_mul, Nat.one_mul]
    omega
  have hUnp : gStarSize dUnp ≤ BBody + (c.size + 1) * M + (c.size + 1) * (c.size + 1) * M := by
    dsimp only [dUnp]; rw [gStarSize_castL]
    rw [hL] at hUnpSz
    have hS : qListSize (circuitDefList c b) + seqSize (circuitDef c b :: Γ) (.fvar (b + outWire) :: Δ) + 2 ≤ M := by
      simp only [M, seqSize, qListSize, qSize]; omega
    have := Nat.mul_le_mul_left ((c.size + 1) * (c.size + 1)) hS
    omega
  have hAnd : gStarSize dAnd ≤ BBody + (c.size + 1) * M + (c.size + 1) * (c.size + 1) * M + 3 * M := by
    dsimp only [dAnd, dCon, gStarSize]
    have hS1 : seqSize (circuitDef c b :: Γ) (QForm.and (circuitDef c b) (.fvar (b + outWire)) :: Δ) ≤ M := by
      simp only [M, seqSize, qListSize, qSize]; omega
    have hS2 : seqSize (circuitDef c b :: Γ) (circuitDef c b :: Δ) ≤ M := by
      simp only [M, seqSize, qListSize]; omega
    have hS3 : seqSize (circuitDef c b :: Γ) (.fvar (b + outWire) :: Δ) ≤ M := by
      simp only [M, seqSize, qListSize, qSize]; omega
    omega
  have hExLSz' : gStarSize dExL ≤
      gStarSize dExR + c.size * (seqSize (circuitDef c b :: Γ) (circuitSigma c outWire :: Δ) + c.size) := by
    rw [varRange_length] at hExLSz; exact hExLSz
  rw [varRange_length] at hExRSz
  have hExR : gStarSize dExR ≤
      BBody + (c.size + 1) * M + (c.size + 1) * (c.size + 1) * M + 3 * M + c.size * M := by
    dsimp only [dExR]; rw [gStarSize_castR]
    have hS : seqSize (circuitDef c b :: Γ) (QForm.and (circuitDef c b) (.fvar (b + outWire)) :: Δ) + c.size ≤ M := by
      simp only [M, seqSize, qListSize, qSize]; omega
    have := Nat.mul_le_mul_left c.size hS
    omega
  have hExL : gStarSize dExL ≤
      BBody + (c.size + 1) * M + (c.size + 1) * (c.size + 1) * M + 3 * M + c.size * M + c.size * M := by
    have hS : seqSize (circuitDef c b :: Γ) (circuitSigma c outWire :: Δ) + c.size ≤ M := by
      simp only [M, seqSize, qListSize]; omega
    have := Nat.mul_le_mul_left c.size hS
    omega
  have hRootS : seqSize Γ (circuitSigma c outWire :: Δ) ≤ M := by
    simp only [M, seqSize, qListSize]; omega
  have hRest : (c.size + 1) * M + (c.size + 1) * (c.size + 1) * M + 3 * M + c.size * M + c.size * M + M ≤
      7 * (c.size + 1) * N * M := by
    have h1 : (c.size + 1) + (c.size + 1) * (c.size + 1) + 3 + c.size + c.size + 1 ≤ 7 * (c.size + 1) * N := by
      have hsq : (c.size + 1) * (c.size + 1) ≤ (c.size + 1) * N := Nat.mul_le_mul_left _ hCsN
      have h1n : c.size + 1 ≤ (c.size + 1) * N := Nat.le_mul_of_pos_right _ hN1
      have h7 : 7 * (c.size + 1) * N =
          (c.size + 1) * N + (c.size + 1) * N + (c.size + 1) * N + (c.size + 1) * N +
          (c.size + 1) * N + (c.size + 1) * N + (c.size + 1) * N := by
        rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        congr 1; omega
      omega
    have hSum : (c.size + 1) * M + (c.size + 1) * (c.size + 1) * M + 3 * M + c.size * M + c.size * M + M =
        ((c.size + 1) + (c.size + 1) * (c.size + 1) + 3 + c.size + c.size + 1) * M := by
      simp only [Nat.add_mul, Nat.one_mul]
    rw [hSum]
    exact Nat.mul_le_mul_right M h1
  have h11 : 4 * (c.size + 1) * N * M + 7 * (c.size + 1) * N * M ≤ P * N ^ 2 * M := by
    have hAdd : 4 * (c.size + 1) * N * M + 7 * (c.size + 1) * N * M = 11 * (c.size + 1) * N * M := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    rw [hAdd, hNN]
    have h11p : 11 * (c.size + 1) ≤ P := by
      have := Nat.mul_le_mul_left (c.size + 1) (by omega : 11 ≤ 12 * c.maxLeafSize + 80)
      rw [Nat.mul_comm] at this
      simp only [P, circuitPackBudget]; omega
    exact Nat.mul_le_mul_right M
      (Nat.le_trans (Nat.mul_le_mul_right N h11p)
        (Nat.mul_le_mul_left P (Nat.le_mul_of_pos_right N hN1)))
  have hCut : gStarSize (.cut (closeExVars (varRange b c.size) (circuitDef c b)) hTotSig dTot dExL) =
      seqSize Γ (circuitSigma c outWire :: Δ) + (gStarSize dTot + gStarSize dExL) := rfl
  rw [hCut]
  dsimp only [polyCost]
  change seqSize Γ (circuitSigma c outWire :: Δ) + (gStarSize dTot + gStarSize dExL) ≤ BBody + P * N ^ 2 * M
  omega

/-- Lift a flat-gate `G_0^*` implication between two output wires into a `G_1^*` implication
`circuitSigma c₁ o₁ :: Γ ⊢ circuitSigma c₂ o₂ :: Δ`. -/
def g1StarB_circuitSigma_imp_of_g0Star (c₁ c₂ : QCircuit) (o₁ o₂ : Nat) (Γ Δ : List QForm)
    (ho₁ : o₁ < c₁.size) (ho₂ : o₂ < c₂.size)
    (hqf₁ : c₁.inputsQFree = true) (hqf₂ : c₂.inputsQFree = true)
    (BInner : Nat)
    (hBody : ∀ (b₁ b₂ : Nat),
      c₁.maxFVar ≤ b₁ → c₂.maxFVar ≤ b₂ → b₁ + c₁.size ≤ b₂ →
      GStarBounded 0
        (.fvar (b₁ + o₁) :: (circuitDefList c₂ b₂ ++ (circuitDefList c₁ b₁ ++ Γ)))
        (.fvar (b₂ + o₂) :: Δ) BInner) :
    GStarBounded 1 (circuitSigma c₁ o₁ :: Γ) (circuitSigma c₂ o₂ :: Δ)
      (BInner + polyCost (circuitPackBudget c₁ + circuitPackBudget c₂ + 60)
        Γ (circuitSigma c₂ o₂ :: Δ)) := by
  let b₁ := Nat.max c₁.maxFVar (Nat.max c₂.maxFVar (Nat.max (maxFVarList Γ) (maxFVarList Δ)))
  let b₂ := b₁ + c₁.size
  have hb₁ : c₁.maxFVar ≤ b₁ := Nat.le_max_left _ _
  have hb₂ : c₂.maxFVar ≤ b₂ :=
    Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (Nat.le_add_right _ _)
  have hΓ₁ : ∀ g ∈ Γ, ∀ u, b₁ ≤ u → usesVarQ u g = false := fun _ hg _ hu =>
    usesVarQ_of_ge_maxFVarList hg
      (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hu)
  have hΔ₁ : ∀ d ∈ Δ, ∀ u, b₁ ≤ u → usesVarQ u d = false := fun _ hd _ hu =>
    usesVarQ_of_ge_maxFVarList hd
      (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _)
        (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))) hu)
  have hSig2 : ∀ u, b₁ ≤ u → usesVarQ u (circuitSigma c₂ o₂) = false := by
    intro u hu
    cases h : usesVarQ u (circuitSigma c₂ o₂) with
    | false => rfl
    | true =>
        have hlt := usesVarQ_circuitSigmaAt_lt c₂ ho₂ h
        have hc2 : c₂.maxFVar ≤ b₁ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
        omega
  have hDef1Fresh : ∀ g ∈ circuitDefList c₁ b₁, ∀ u, b₂ ≤ u → usesVarQ u g = false := by
    intro g hg u hu
    cases h : usesVarQ u g with
    | false => rfl
    | true =>
        have hq : usesVarQ u (circuitDef c₁ b₁) = true := by
          have hmem : ∀ {fs : List QForm}, g ∈ fs → usesVarQ u g = true → usesVarQ u (qConj fs) = true := by
            intro fs
            induction fs with
            | nil => intro hm; nomatch hm
            | cons a rest ih =>
                intro hm hu'
                rcases List.mem_cons.mp hm with rfl | hm'
                · simp only [qConj, usesVarQ, hu', Bool.true_or]
                · simp only [qConj, usesVarQ, ih hm' hu', Bool.or_true]
          exact hmem hg h
        rcases usesVarQ_circuitDef_aux b₁ c₁.wf hq with hlt | hblk
        · have h1 : gatesMaxFVar c₁.gatesRev ≤ b₁ := hb₁; omega
        · have h2 : c₁.gatesRev.length = c₁.size := rfl; omega
  let d0 : GStarBounded 1
      (circuitDefList c₂ b₂ ++ (.fvar (b₁ + o₁) :: (circuitDefList c₁ b₁ ++ Γ)))
      (.fvar (b₂ + o₂) :: Δ)
      (BInner + polyCost 32
        (circuitDefList c₂ b₂ ++ (.fvar (b₁ + o₁) :: (circuitDefList c₁ b₁ ++ Γ)))
        (.fvar (b₂ + o₂) :: Δ)) :=
    ((hBody b₁ b₂ hb₁ hb₂ (Nat.le_refl b₂)).monoRank (Nat.zero_le 1)).subsetPoly (K := 0) (Q := 0)
      (fun a ha => by
        rcases List.mem_cons.mp ha with rfl | ha1
        · exact List.mem_append_right _ List.mem_cons_self
        · rcases List.mem_append.mp ha1 with h2 | h1
          · exact List.mem_append_left _ h2
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ h1))
      (fun _ h => h)
      (by simp only [List.length_cons, List.length_append]; omega)
      (by simp only [seqSize, qListSize_append, qListSize]; omega)
  let dPack := g1StarB_packCircuitR c₂ o₂ b₂ (.fvar (b₁ + o₁) :: (circuitDefList c₁ b₁ ++ Γ)) Δ _
    ho₂ hqf₂ hb₂
    (fun g hg u hu => by
      rcases List.mem_cons.mp hg with rfl | hg1
      · simp only [usesVarQ]; exact decide_eq_false (by omega)
      · rcases List.mem_append.mp hg1 with h1 | h2
        · exact hDef1Fresh g h1 u hu
        · exact hΓ₁ g h2 u (Nat.le_trans (Nat.le_add_right _ _) hu))
    (fun d hd u hu => hΔ₁ d hd u (Nat.le_trans (Nat.le_add_right _ _) hu))
    d0
  let dUnp := g1StarB_unpackCircuitL c₁ o₁ b₁ Γ (circuitSigma c₂ o₂ :: Δ) _
    ho₁ hqf₁ hb₁ hΓ₁
    (fun d hd u hu => by
      rcases List.mem_cons.mp hd with rfl | hd'
      · exact hSig2 u hu
      · exact hΔ₁ d hd' u hu)
    dPack
  refine dUnp.mono ?_
  have hL1 : (circuitDefList c₁ b₁).length = c₁.size := circuitDefListAux_length b₁ c₁.gatesRev
  have hL2 : (circuitDefList c₂ b₂).length = c₂.size := circuitDefListAux_length b₂ c₂.gatesRev
  have hQ1 : qListSize (circuitDefList c₁ b₁) ≤ c₁.size * (2 * c₁.maxLeafSize + 9) :=
    qListSize_circuitDefListAux_le b₁ c₁.gatesRev
  have hQ2 : qListSize (circuitDefList c₂ b₂) ≤ c₂.size * (2 * c₂.maxLeafSize + 9) :=
    qListSize_circuitDefListAux_le b₂ c₂.gatesRev
  set P1 := circuitPackBudget c₁
  set P2 := circuitPackBudget c₂
  set P := P1 + P2 + 60
  set Δ' := circuitSigma c₂ o₂ :: Δ
  have h1le : c₁.size + 1 ≤ P1 := by
    have := Nat.le_mul_of_pos_right (c₁.size + 1) (by omega : 0 < 12 * c₁.maxLeafSize + 80)
    simp only [P1, circuitPackBudget]; omega
  have h2le : c₂.size + 1 ≤ P2 := by
    have := Nat.le_mul_of_pos_right (c₂.size + 1) (by omega : 0 < 12 * c₂.maxLeafSize + 80)
    simp only [P2, circuitPackBudget]; omega
  have hQ1le : qListSize (circuitDefList c₁ b₁) + 2 ≤ P1 := by
    have := Nat.mul_le_mul (by omega : c₁.size ≤ c₁.size + 1)
      (by omega : 2 * c₁.maxLeafSize + 9 ≤ 12 * c₁.maxLeafSize + 80)
    simp only [P1, circuitPackBudget]; omega
  have hQ2le : qListSize (circuitDefList c₂ b₂) + 2 ≤ P2 := by
    have := Nat.mul_le_mul (by omega : c₂.size ≤ c₂.size + 1)
      (by omega : 2 * c₂.maxLeafSize + 9 ≤ 12 * c₂.maxLeafSize + 80)
    simp only [P2, circuitPackBudget]; omega
  have h32 : polyCost 32
      (circuitDefList c₂ b₂ ++ (.fvar (b₁ + o₁) :: (circuitDefList c₁ b₁ ++ Γ)))
      (.fvar (b₂ + o₂) :: Δ) ≤
      32 * (Γ.length + Δ'.length + P + 20) ^ 2 * (seqSize Γ Δ' + P + 20) := by
    dsimp only [polyCost]
    have hA : (circuitDefList c₂ b₂ ++ (.fvar (b₁ + o₁) :: (circuitDefList c₁ b₁ ++ Γ))).length +
        (QForm.fvar (b₂ + o₂) :: Δ).length + 32 + 20 ≤ Γ.length + Δ'.length + P + 20 := by
      simp only [Δ', List.length_append, List.length_cons, hL1, hL2, P]; omega
    have hB : seqSize (circuitDefList c₂ b₂ ++ (.fvar (b₁ + o₁) :: (circuitDefList c₁ b₁ ++ Γ)))
        (.fvar (b₂ + o₂) :: Δ) + 32 + 20 ≤ seqSize Γ Δ' + P + 20 := by
      simp only [Δ', seqSize, qListSize_append, qListSize, qSize, P]; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 32 (Nat.pow_le_pow_left hA 2)) hB
  have hP2b : polyCost P2 (.fvar (b₁ + o₁) :: (circuitDefList c₁ b₁ ++ Γ)) Δ ≤
      P2 * (Γ.length + Δ'.length + P + 20) ^ 2 * (seqSize Γ Δ' + P + 20) := by
    dsimp only [polyCost]
    have hA : (QForm.fvar (b₁ + o₁) :: (circuitDefList c₁ b₁ ++ Γ)).length + Δ.length + P2 + 20 ≤
        Γ.length + Δ'.length + P + 20 := by
      simp only [Δ', List.length_append, List.length_cons, hL1, P]; omega
    have hB : seqSize (.fvar (b₁ + o₁) :: (circuitDefList c₁ b₁ ++ Γ)) Δ + P2 + 20 ≤
        seqSize Γ Δ' + P + 20 := by
      simp only [Δ', seqSize, qListSize_append, qListSize, qSize, P]; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P2 (Nat.pow_le_pow_left hA 2)) hB
  have hP1b : polyCost P1 Γ Δ' ≤
      P1 * (Γ.length + Δ'.length + P + 20) ^ 2 * (seqSize Γ Δ' + P + 20) := by
    dsimp only [polyCost]
    exact Nat.mul_le_mul
      (Nat.mul_le_mul_left P1 (Nat.pow_le_pow_left (by simp only [P]; omega) 2))
      (by simp only [P]; omega)
  set A := (Γ.length + Δ'.length + P + 20) ^ 2
  set B := seqSize Γ Δ' + P + 20
  have hSum : 32 * A * B + P2 * A * B + P1 * A * B ≤ P * A * B := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right B (Nat.mul_le_mul_right A (by simp only [P]; omega))
  dsimp only [polyCost]
  change BInner + polyCost 32 _ _ + polyCost P2 _ _ + polyCost P1 Γ Δ' ≤ BInner + P * A * B
  omega

/-! ## Section 2: Atomic Bit-Vector Algebra (`bvEqList`, `LeChain`, `SuccRel`) in `G_0^*` -/

/-- An atomic bit-vector has every bit quantifier-free of `qSize = 1` (`.bot`, `.top`, or `.fvar`). -/
def BitVecAtom {W : Nat} (v : BitVecQ W) : Prop :=
  ∀ j : Fin W, IsQFree (v j) = true ∧ qSize (v j) = 1

/-- Every `BitVecAtom` is quantifier-free (`BitVecQFree`). -/
theorem bitVecQFree_of_atom {W : Nat} {v : BitVecQ W} (h : BitVecAtom v) : BitVecQFree v :=
  fun j => (h j).1

/-- Every `BitVecAtom` has `maxQSizeBitVec ≤ 1`. -/
theorem maxQSizeBitVec_of_atom : ∀ {W : Nat} {v : BitVecQ W}, BitVecAtom v → maxQSizeBitVec v ≤ 1
  | 0, _, _ => Nat.le_refl 1
  | _ + 1, _, h =>
      Nat.max_le.mpr ⟨Nat.le_of_eq (h 0).2, maxQSizeBitVec_of_atom (fun j => h j.succ)⟩

/-- Zero-padded bit lookup on a `BitVecQ W`: returns `v ⟨j, h⟩` for `j < W` and `.bot` otherwise. -/
def bitAt {W : Nat} (v : BitVecQ W) (j : Nat) : QForm :=
  if h : j < W then v ⟨j, h⟩ else .bot

/-- `bitAt v j` is quantifier-free whenever `BitVecAtom v`. -/
theorem isQFree_bitAt {W : Nat} {v : BitVecQ W} (h : BitVecAtom v) (j : Nat) :
    IsQFree (bitAt v j) = true := by
  dsimp only [bitAt]
  split
  · exact (h _).1
  · rfl

/-- `bitAt v j` has `qSize = 1` whenever `BitVecAtom v`. -/
theorem qSize_bitAt {W : Nat} {v : BitVecQ W} (h : BitVecAtom v) (j : Nat) :
    qSize (bitAt v j) = 1 := by
  dsimp only [bitAt]
  split
  · exact (h _).2
  · rfl

/-- Wire-vector view of a circuit's output wires `ws : Fin W → Nat` at base `b` as an atomic `BitVecQ`. -/
def circuitBitVec (b : Nat) {W : Nat} (ws : Fin W → Nat) : BitVecQ W :=
  fun j => .fvar (b + ws j)

/-- `circuitBitVec b ws` is always atomic. -/
theorem bitVecAtom_circuitBitVec (b : Nat) {W : Nat} (ws : Fin W → Nat) :
    BitVecAtom (circuitBitVec b ws) :=
  fun _ => ⟨rfl, rfl⟩

/-- `bvConst W y` is always atomic. -/
theorem bitVecAtom_bvConst (W y : Nat) : BitVecAtom (bvConst W y) := by
  intro j; dsimp only [bvConst]; cases y.testBit j.val <;> exact ⟨rfl, rfl⟩

/-- `bvFVars base W` is always atomic. -/
theorem bitVecAtom_bvFVars (base W : Nat) : BitVecAtom (bvFVars base W) :=
  fun _ => ⟨rfl, rfl⟩

/-- `stdVarEnv m i` is always atomic. -/
theorem bitVecAtom_stdVarEnv {ctx : Nat} (m : Fin ctx → Nat) (i : Fin ctx) :
    BitVecAtom (stdVarEnv m i) :=
  fun _ => ⟨rfl, rfl⟩

/-- `consBitVec` preserves atomicity. -/
theorem bitVecAtom_consBitVec {ctx W₀ : Nat} {m : Fin ctx → Nat} {v : BitVecQ W₀}
    {env : ∀ i : Fin ctx, BitVecQ (m i)} (hv : BitVecAtom v) (henv : ∀ i, BitVecAtom (env i)) :
    ∀ i : Fin (ctx + 1), BitVecAtom (consBitVec v env i) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hv
  | succ i' => exact henv i'

/-- Bitwise equivalence formula `bitAt u j ↔ bitAt v j` (`qSize = 7`). -/
def bvBitEq {W₁ W₂ : Nat} (u : BitVecQ W₁) (v : BitVecQ W₂) (j : Nat) : QForm :=
  qIff (bitAt u j) (bitAt v j)

/-- `bvBitEq u v j` is quantifier-free for atomic bit-vectors. -/
theorem isQFree_bvBitEq {W₁ W₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (j : Nat) :
    IsQFree (bvBitEq u v j) = true :=
  isQFree_qIff (isQFree_bitAt hu j) (isQFree_bitAt hv j)

/-- `bvBitEq u v j` has constant `qSize = 7` for atomic bit-vectors. -/
theorem qSize_bvBitEq {W₁ W₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (j : Nat) :
    qSize (bvBitEq u v j) = 7 := by
  simp only [bvBitEq, qIff, qSize, qSize_bitAt hu j, qSize_bitAt hv j]

/-- Prefix list of bitwise equivalences `[bvBitEq u v (n - 1), ..., bvBitEq u v 0]`. -/
def bvEqListN {W₁ W₂ : Nat} (u : BitVecQ W₁) (v : BitVecQ W₂) (n : Nat) : List QForm :=
  accumList (bvBitEq u v) n

/-- Canonical bitwise equality list covering all active bits `0 .. max W₁ W₂ - 1`. -/
def bvEqList {W₁ W₂ : Nat} (u : BitVecQ W₁) (v : BitVecQ W₂) : List QForm :=
  bvEqListN u v (Nat.max W₁ W₂)

/-- Derive `bvBitEq u v k` for any bit index `k : Nat` when all active bits `j < max W₁ W₂` lie in `Γ`. -/
def g0StarB_bvBitEq_any {W₁ W₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (Γ Δ : List QForm)
    (hMem : ∀ j < Nat.max W₁ W₂, bvBitEq u v j ∈ Γ) (k : Nat) :
    GStarBounded 0 Γ (bvBitEq u v k :: Δ) (polyCost 1400 Γ Δ) :=
  if hk : k < Nat.max W₁ W₂ then
    (GStarBounded.ax (bvBitEq u v k) (hMem k hk) List.mem_cons_self).mono (by
      have h1 : seqSize Γ (bvBitEq u v k :: Δ) ≤ seqSize Γ Δ + 7 := by
        simp only [seqSize, qListSize, qSize_bvBitEq hu hv k]; omega
      dsimp only [polyCost]
      have hsq : 1 ≤ (Γ.length + Δ.length + 1400 + 20) ^ 2 := by
        have hpos : 1 ≤ Γ.length + Δ.length + 1400 + 20 := by omega
        simpa only [Nat.pow_two] using Nat.mul_le_mul hpos hpos
      have hM : seqSize Γ Δ + 7 ≤ seqSize Γ Δ + 1400 + 20 := by omega
      have h1400 : 1 ≤ 1400 * (Γ.length + Δ.length + 1400 + 20) ^ 2 :=
        Nat.mul_le_mul (by omega : 1 ≤ 1400) hsq
      exact Nat.le_trans h1 (Nat.le_trans hM (Nat.le_mul_of_pos_left _ h1400)))
  else by
    have h1 : ¬(k < W₁) := fun h => hk (Nat.lt_of_lt_of_le h (Nat.le_max_left _ _))
    have h2 : ¬(k < W₂) := fun h => hk (Nat.lt_of_lt_of_le h (Nat.le_max_right _ _))
    have hEq : bvBitEq u v k = qIff .bot .bot := by
      simp only [bvBitEq, bitAt, h1, h2, ↓reduceDIte]
    exact (g0StarBRule (k := 0) Fin.elim0 (fun j => Fin.elim0 j) [] (BoolForm.iff .bot .bot)
      Γ Δ (by decide) (fun _ h => nomatch h) 1 (Nat.le_refl 1) (fun j => Fin.elim0 j)
      (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).castR
      (by simp only [BoolForm.inst, BoolForm.iff, hEq, qIff])

/-- Reflexivity of `bvEqList` in `G_0^*` (continuation style). -/
def g0StarB_bvEq_refl {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u)
    (Γ Δ : List QForm) (BCont : Nat)
    (dCont : GStarBounded 0 (bvEqList u u ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (W * 1409 + 1401) Γ Δ) :=
  (g0StarBAccumCuts (bvBitEq u u) (isQFree_bvBitEq hu hu) 1400 7 BCont (Nat.max W W)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hu k))
    (fun k _ =>
      g0StarBRule (k := 1) ![bitAt u k] (fun r => by fin_cases r; exact isQFree_bitAt hu k)
        [] (BoolForm.iff (.var 0) (.var 0)) (accumList (bvBitEq u u) k ++ Γ) Δ
        (by decide) (fun _ h => nomatch h) 1 (Nat.le_refl 1)
        (fun r => by fin_cases r; exact Nat.le_of_eq (qSize_bitAt hu k))
        (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩)
    dCont).mono (by
      have hMax : Nat.max W W = W := Nat.max_self W
      rw [hMax])

/-- Symmetry of `bvEqList` in `G_0^*` (continuation style). -/
def g0StarB_bvEq_symm {W₁ W₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (Γ Δ : List QForm) (BCont : Nat)
    (hUV : ∀ j < Nat.max W₁ W₂, bvBitEq u v j ∈ Γ)
    (dCont : GStarBounded 0 (bvEqList v u ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (Nat.max W₁ W₂ * 1409 + 1401) Γ Δ) :=
  (g0StarBAccumCuts (bvBitEq v u) (isQFree_bvBitEq hv hu) 1400 7 BCont (Nat.max W₂ W₁)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hv hu k))
    (fun k hk =>
      have hk' : k < Nat.max W₁ W₂ := Nat.lt_of_lt_of_eq hk (Nat.max_comm W₂ W₁)
      g0StarBRule (k := 2) ![bitAt u k, bitAt v k]
        (fun r => by
          fin_cases r
          · exact isQFree_bitAt hu k
          · exact isQFree_bitAt hv k)
        [BoolForm.iff (.var 0) (.var 1)] (BoolForm.iff (.var 1) (.var 0))
        (accumList (bvBitEq v u) k ++ Γ) Δ (by decide)
        (fun g hg => by
          rcases List.mem_singleton.mp hg with rfl
          exact List.mem_append_right _ (hUV k hk'))
        1 (Nat.le_refl 1)
        (fun r => by
          fin_cases r
          · exact Nat.le_of_eq (qSize_bitAt hu k)
          · exact Nat.le_of_eq (qSize_bitAt hv k))
        (by decide) (by decide)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩)
    dCont).mono (by
      have hC : Nat.max W₂ W₁ = Nat.max W₁ W₂ := Nat.max_comm W₂ W₁
      rw [hC])

/-- Transitivity of `bvEqList` in `G_0^*` (continuation style, supporting arbitrary mixed widths). -/
def g0StarB_bvEq_trans {W₁ W₂ W₃ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂} {w : BitVecQ W₃}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hw : BitVecAtom w) (Γ Δ : List QForm) (BCont : Nat)
    (hUV : ∀ j < Nat.max W₁ W₂, bvBitEq u v j ∈ Γ)
    (hVW : ∀ j < Nat.max W₂ W₃, bvBitEq v w j ∈ Γ)
    (dCont : GStarBounded 0 (bvEqList u w ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost (Nat.max W₁ W₃ * 4300 + 4300) Γ Δ) :=
  (g0StarBAccumCuts (bvBitEq u w) (isQFree_bvBitEq hu hw) 4250 7 BCont (Nat.max W₁ W₃)
    (fun k _ => Nat.le_of_eq (qSize_bvBitEq hu hw k))
    (fun k _ => by
      let Γk := accumList (bvBitEq u w) k ++ Γ
      let d1 : GStarBounded 0 Γk (bvBitEq u v k :: (bvBitEq u w k :: Δ)) (polyCost 1400 Γk (bvBitEq u w k :: Δ)) :=
        g0StarB_bvBitEq_any hu hv Γk (bvBitEq u w k :: Δ)
          (fun j hj => List.mem_append_right _ (hUV j hj)) k
      let d2 : GStarBounded 0 (bvBitEq u v k :: Γk) (bvBitEq v w k :: (bvBitEq u w k :: Δ))
          (polyCost 1400 (bvBitEq u v k :: Γk) (bvBitEq u w k :: Δ)) :=
        g0StarB_bvBitEq_any hv hw (bvBitEq u v k :: Γk) (bvBitEq u w k :: Δ)
          (fun j hj => List.mem_cons_of_mem _ (List.mem_append_right _ (hVW j hj))) k
      let d3 : GStarBounded 0 (bvBitEq v w k :: bvBitEq u v k :: Γk) (bvBitEq u w k :: Δ)
          (polyCost 1400 (bvBitEq v w k :: bvBitEq u v k :: Γk) Δ) :=
        g0StarBRule (k := 3) ![bitAt u k, bitAt v k, bitAt w k]
          (fun r => by
            fin_cases r <;> first | exact isQFree_bitAt hu k | exact isQFree_bitAt hv k | exact isQFree_bitAt hw k)
          [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) (.var 2)]
          (BoolForm.iff (.var 0) (.var 2)) (bvBitEq v w k :: bvBitEq u v k :: Γk) Δ (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_self)
          1 (Nat.le_refl 1)
          (fun r => by fin_cases r <;> first | exact Nat.le_of_eq (qSize_bitAt hu k) |
            exact Nat.le_of_eq (qSize_bitAt hv k) | exact Nat.le_of_eq (qSize_bitAt hw k))
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl <;> decide), by decide⟩
      let dCut2 := GStarBounded.cutQFree (bvBitEq v w k) (isQFree_bvBitEq hv hw k) d2 d3
      let dCut1 := GStarBounded.cutQFree (bvBitEq u v k) (isQFree_bvBitEq hu hv k) d1 dCut2
      refine dCut1.mono ?_
      set A := (Γk.length + Δ.length + 4250 + 20) ^ 2
      set M := seqSize Γk Δ + 4250 + 20
      have hS1 : seqSize Γk (bvBitEq u w k :: Δ) ≤ 1 * A * M := by
        have h := seqSize_le_polyCost Γk (bvBitEq u w k :: Δ)
        have hExt := polyCost_ext (P₁ := 1) (P₂ := 4250) (K := 1) (Q := 7) Γk Δ [] [bvBitEq u w k]
          (by simp) (by simp [qListSize, qSize_bvBitEq hu hw k]) (by omega) (by omega)
        simp only [List.nil_append] at hExt
        exact Nat.le_trans h hExt
      have hS2 : seqSize (bvBitEq u v k :: Γk) (bvBitEq u w k :: Δ) ≤ 1 * A * M := by
        have h := seqSize_le_polyCost (bvBitEq u v k :: Γk) (bvBitEq u w k :: Δ)
        have hExt := polyCost_ext (P₁ := 1) (P₂ := 4250) (K := 2) (Q := 14) Γk Δ
          [bvBitEq u v k] [bvBitEq u w k]
          (by simp) (by simp [qListSize, qSize_bvBitEq hu hv k, qSize_bvBitEq hu hw k]) (by omega) (by omega)
        exact Nat.le_trans h hExt
      have hP1 : polyCost 1400 Γk (bvBitEq u w k :: Δ) ≤ 1400 * A * M := by
        have h := polyCost_ext (P₁ := 1400) (P₂ := 4250) (K := 1) (Q := 7) Γk Δ [] [bvBitEq u w k]
          (by simp) (by simp [qListSize, qSize_bvBitEq hu hw k]) (by omega) (by omega)
        simpa only [List.nil_append, List.cons_append] using h
      have hP2 : polyCost 1400 (bvBitEq u v k :: Γk) (bvBitEq u w k :: Δ) ≤ 1400 * A * M :=
        polyCost_ext (P₁ := 1400) (P₂ := 4250) (K := 2) (Q := 14) Γk Δ [bvBitEq u v k] [bvBitEq u w k]
          (by simp) (by simp [qListSize, qSize_bvBitEq hu hv k, qSize_bvBitEq hu hw k]) (by omega) (by omega)
      have hP3 : polyCost 1400 (bvBitEq v w k :: bvBitEq u v k :: Γk) Δ ≤ 1400 * A * M := by
        have h := polyCost_ext (P₁ := 1400) (P₂ := 4250) (K := 2) (Q := 14) Γk Δ
          [bvBitEq v w k, bvBitEq u v k] []
          (by simp) (by simp [qListSize, qSize_bvBitEq hv hw k, qSize_bvBitEq hu hv k]) (by omega) (by omega)
        simpa only [List.nil_append, List.cons_append] using h
      have hSum : 1 * A * M + 1400 * A * M + (1 * A * M + 1400 * A * M + 1400 * A * M) ≤
          4250 * A * M := by
        have hE : 1 * A * M + 1400 * A * M + (1 * A * M + 1400 * A * M + 1400 * A * M) =
            4202 * A * M := by
          simp only [← Nat.add_mul]
        rw [hE]; exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A (by omega))
      dsimp only [polyCost]
      change seqSize Γk (bvBitEq u w k :: Δ) + polyCost 1400 Γk (bvBitEq u w k :: Δ) +
        (seqSize (bvBitEq u v k :: Γk) (bvBitEq u w k :: Δ) +
          polyCost 1400 (bvBitEq u v k :: Γk) (bvBitEq u w k :: Δ) +
          polyCost 1400 (bvBitEq v w k :: bvBitEq u v k :: Γk) Δ) ≤ 4250 * A * M
      omega)
    dCont).mono (by apply Nat.add_le_add_left; exact polyCost_mono (by omega) Γ Δ)

/-- One-bit unsigned comparison recurrence formula `(¬a ∧ b) ∨ ((¬a ∨ b) ∧ p)`. -/
def bvLeStepForm (a b p : QForm) : QForm :=
  .or (.and (.neg a) b) (.and (.or (.neg a) b) p)

/-- Schematic `BoolForm` version of `bvLeStepForm`. -/
def bvLeStepBF {k : Nat} (a b p : BoolForm k) : BoolForm k :=
  .or (.and (.neg a) b) (.and (.or (.neg a) b) p)

/-- `bvLeStepBF` instantiates definitionally to `bvLeStepForm`. -/
@[simp] theorem inst_bvLeStepBF {k : Nat} (xs : Fin k → QForm) (a b p : BoolForm k) :
    (bvLeStepBF a b p).inst xs = bvLeStepForm (a.inst xs) (b.inst xs) (p.inst xs) := rfl

/-- `bvLeStepForm` is quantifier-free for quantifier-free inputs. -/
theorem isQFree_bvLeStepForm {a b p : QForm}
    (ha : IsQFree a = true) (hb : IsQFree b = true) (hp : IsQFree p = true) :
    IsQFree (bvLeStepForm a b p) = true := by
  simp only [bvLeStepForm, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb hp ⊢
  exact ⟨⟨⟨ha.1, hb.1⟩, ⟨⟨ha.1, hb.1⟩, hp.1⟩⟩, ⟨⟨ha.2, hb.2⟩, ⟨⟨ha.2, hb.2⟩, hp.2⟩⟩⟩

/-- `bvLeStepForm` has `qSize = 11` for atomic inputs. -/
theorem qSize_bvLeStepForm {a b p : QForm} (ha : qSize a = 1) (hb : qSize b = 1) (hp : qSize p = 1) :
    qSize (bvLeStepForm a b p) = 11 := by
  simp only [bvLeStepForm, qSize, ha, hb, hp]

/-- Abstract LSB-to-MSB unsigned comparison wire chain in `G_0^*` over ambient hypotheses `Γ`:
`wire 0 ↔ ⊤` and `wire (k + 1) ↔ bvLeStepForm (bitAt u k) (bitAt v k) (wire k)` for all `k < N`. -/
structure LeChain (Γ : List QForm) {W₁ W₂ : Nat} (u : BitVecQ W₁) (v : BitVecQ W₂)
    (N PStep : Nat) : Type where
  wire : Nat → QForm
  wire_atom : ∀ k ≤ N, IsQFree (wire k) = true ∧ qSize (wire k) = 1
  base : ∀ (Γ' Δ' : List QForm), (∀ a ∈ Γ, a ∈ Γ') →
    GStarBounded 0 Γ' (qIff (wire 0) .top :: Δ') (polyCost PStep Γ' Δ')
  step : ∀ (k : Nat), k < N → ∀ (Γ' Δ' : List QForm), (∀ a ∈ Γ, a ∈ Γ') →
    GStarBounded 0 Γ'
      (qIff (wire (k + 1)) (bvLeStepForm (bitAt u k) (bitAt v k) (wire k)) :: Δ')
      (polyCost PStep Γ' Δ')

/-- Extend a `LeChain` of length `N ≥ max W₁ W₂` to any larger length `M ≥ N` by clamping `wire`
at `N` (since all bits `k ≥ max W₁ W₂` are `.bot`). -/
def LeChain.extend {Γ : List QForm} {W₁ W₂ N PStep : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (ch : LeChain Γ u v N PStep) (hN : Nat.max W₁ W₂ ≤ N) (M : Nat) (_hNM : N ≤ M) :
    LeChain Γ u v M (Nat.max PStep 1400) where
  wire k := ch.wire (Nat.min k N)
  wire_atom k _ := ch.wire_atom (Nat.min k N) (Nat.min_le_right k N)
  base Γ' Δ' hSub := by
    have h0 : Nat.min 0 N = 0 := Nat.zero_min N
    exact ((ch.base Γ' Δ' hSub).mono (polyCost_mono (Nat.le_max_left _ _) Γ' Δ')).castR (by rw [h0])
  step k hk Γ' Δ' hSub :=
    if hkN : k < N then by
      have h1 : Nat.min (k + 1) N = k + 1 := Nat.min_eq_left (Nat.succ_le_of_lt hkN)
      have h2 : Nat.min k N = k := Nat.min_eq_left (Nat.le_of_lt hkN)
      exact ((ch.step k hkN Γ' Δ' hSub).mono (polyCost_mono (Nat.le_max_left _ _) Γ' Δ')).castR
        (by rw [h1, h2])
    else by
      have h1 : Nat.min (k + 1) N = N := Nat.min_eq_right (by omega)
      have h2 : Nat.min k N = N := Nat.min_eq_right (by omega)
      have hu0 : ¬(k < W₁) := fun h =>
        hkN (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h (Nat.le_max_left W₁ W₂)) hN)
      have hv0 : ¬(k < W₂) := fun h =>
        hkN (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le h (Nat.le_max_right W₁ W₂)) hN)
      have hEq : qIff (ch.wire (Nat.min (k + 1) N))
            (bvLeStepForm (bitAt u k) (bitAt v k) (ch.wire (Nat.min k N))) =
          qIff (ch.wire N) (bvLeStepForm .bot .bot (ch.wire N)) := by
        simp only [h1, h2, bitAt, hu0, hv0, ↓reduceDIte]
      exact ((g0StarBRule (k := 1) ![ch.wire N]
        (fun r => by fin_cases r; exact (ch.wire_atom N (Nat.le_refl N)).1)
        [] (BoolForm.iff (.var 0) (bvLeStepBF .bot .bot (.var 0))) Γ' Δ'
        (by decide) (fun _ h => nomatch h) 1 (Nat.le_refl 1)
        (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
        (by decide) (by decide) ⟨(fun _ h => nomatch h), by decide⟩).mono
        (polyCost_mono (Nat.le_max_right _ _) Γ' Δ')).castR (by
          apply congrArg (· :: Δ')
          rw [hEq]; rfl)

/-- Cut a quantifier-free formula `Q` of `qSize Q ≤ QSz` between two `polyCost` proofs. -/
def g0StarBCutPolyGen {Γ Δ : List QForm} {Q : QForm} {P₁ P₂ : Nat} (QSz : Nat)
    (hQF : IsQFree Q = true) (hQSz : qSize Q ≤ QSz)
    (d₁ : GStarBounded 0 Γ (Q :: Δ) (polyCost P₁ Γ Δ))
    (d₂ : GStarBounded 0 (Q :: Γ) Δ (polyCost P₂ (Q :: Γ) Δ)) :
    GStarBounded 0 Γ Δ (polyCost (P₁ + P₂ + QSz + 5) Γ Δ) :=
  (GStarBounded.cutQFree Q hQF d₁ d₂).mono (by
    set P := P₁ + P₂ + QSz + 5
    set A := (Γ.length + Δ.length + P + 20) ^ 2
    set M := seqSize Γ Δ + P + 20
    have hS : seqSize Γ Δ ≤ 1 * A * M := by
      have h1 := seqSize_le_polyCost Γ Δ
      have h2 := polyCost_ext (P₁ := 1) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] [] (by simp) (by simp [qListSize])
        (by simp only [P]; omega) (by simp only [P]; omega)
      simp only [List.nil_append] at h2
      exact Nat.le_trans h1 h2
    have h1 : polyCost P₁ Γ Δ ≤ P₁ * A * M := by
      have h := polyCost_ext (P₁ := P₁) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] [] (by simp) (by simp [qListSize])
        (by simp only [P]; omega) (by simp only [P]; omega)
      simpa only [List.nil_append] using h
    have h2 : polyCost P₂ (Q :: Γ) Δ ≤ P₂ * A * M := by
      have h := polyCost_ext (P₁ := P₂) (P₂ := P) (K := 1) (Q := QSz) Γ Δ [Q] []
        (by simp) (by simp [qListSize]; omega) (by simp only [P]; omega) (by simp only [P]; omega)
      simpa only [List.nil_append, List.cons_append] using h
    have hSum : 1 * A * M + P₁ * A * M + P₂ * A * M ≤ P * A * M := by
      rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
      exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A (by simp only [P]; omega))
    dsimp only [polyCost]
    change seqSize Γ Δ + polyCost P₁ Γ Δ + polyCost P₂ (Q :: Γ) Δ ≤ P * A * M
    omega)

/-- Generic `G_0^*` bit-loop induction driver: given parametric base `Γ ⊢ F 0 :: Δ'` and step
`accumList F (m + 1) ++ Γ ⊢ F (m + 1) :: Δ'` (each bounded by `polyCost Pstep _ (F _ :: Δ')`),
derives `Γ ⊢ F N :: Δ` in `polyCost ((N + 1) * (Pstep + 3 * S + 10) + Pstep + 3 * S + 10) Γ Δ`. -/
def g0StarB_chainLoop (F : Nat → QForm) (hQF : ∀ k, IsQFree (F k) = true)
    (Pstep S N : Nat) (hS : ∀ k ≤ N, qSize (F k) ≤ S) (Γ Δ : List QForm)
    (hBase : ∀ Δ', GStarBounded 0 Γ (F 0 :: Δ') (polyCost Pstep Γ (F 0 :: Δ')))
    (hStep : ∀ m < N, ∀ Δ',
      GStarBounded 0 (accumList F (m + 1) ++ Γ) (F (m + 1) :: Δ')
        (polyCost Pstep (accumList F (m + 1) ++ Γ) (F (m + 1) :: Δ'))) :
    GStarBounded 0 Γ (F N :: Δ)
      (polyCost ((N + 1) * (Pstep + 3 * S + 10) + Pstep + 3 * S + 10) Γ Δ) := by
  let dCont : GStarBounded 0 (accumList F (N + 1) ++ Γ) (F N :: Δ)
      (seqSize (accumList F (N + 1) ++ Γ) (F N :: Δ)) :=
    GStarBounded.ax (F N)
      (List.mem_append_left _ (mem_accumList_of_lt F (Nat.lt_succ_self N)))
      List.mem_cons_self
  let dAll := g0StarBAccumCuts F hQF (Pstep + S + 1) S _ (N + 1) (fun k hk => hS k (Nat.le_of_lt_succ hk))
    (fun k hk =>
      match k with
      | 0 =>
          ((hBase (F N :: Δ)).castL (by simp [accumList])).mono (by
            have h0 : qSize (F 0) ≤ S := hS 0 (Nat.zero_le N)
            have hExt := polyCost_ext (P₁ := Pstep) (P₂ := Pstep + S + 1) (K := 1) (Q := S)
              (accumList F 0 ++ Γ) (F N :: Δ) [] [F 0]
              (by simp) (by simp only [qListSize]; omega) (by omega) (by omega)
            simp only [List.nil_append] at hExt
            dsimp only [polyCost]
            exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))))
      | m + 1 =>
          (hStep m (by omega) (F N :: Δ)).mono (by
            have hm1 : qSize (F (m + 1)) ≤ S := hS (m + 1) (by omega)
            have hExt := polyCost_ext (P₁ := Pstep) (P₂ := Pstep + S + 1) (K := 1) (Q := S)
              (accumList F (m + 1) ++ Γ) (F N :: Δ) [] [F (m + 1)]
              (by simp) (by simp only [qListSize]; omega) (by omega) (by omega)
            simp only [List.nil_append] at hExt
            dsimp only [polyCost]
            exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
    dCont
  refine dAll.mono ?_
  have hL : (accumList F (N + 1)).length = N + 1 := accumList_length F (N + 1)
  have hQ : qListSize (accumList F (N + 1)) ≤ (N + 1) * S :=
    qListSize_accumList_le F S (N + 1) (fun k hk => hS k (Nat.le_of_lt_succ hk))
  have hFN : qSize (F N) ≤ S := hS N (Nat.le_refl N)
  set P := (N + 1) * (Pstep + 3 * S + 10) + Pstep + 3 * S + 10
  set P2 := (N + 1) * (Pstep + S + 1 + S + 2) + (Pstep + S + 1) + 1
  have h1 : seqSize (accumList F (N + 1) ++ Γ) (F N :: Δ) ≤
      1 * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) := by
    have hs := seqSize_le_polyCost (accumList F (N + 1) ++ Γ) (F N :: Δ)
    have hK : (accumList F (N + 1)).length + ([F N] : List QForm).length ≤ (N + 1) + 1 := by
      simp only [hL, List.length_singleton]; exact Nat.le_refl _
    have hQs : qListSize (accumList F (N + 1)) + qListSize [F N] ≤ (N + 1) * S + S := by
      simp only [qListSize]; omega
    have hP_K : 1 + ((N + 1) + 1) ≤ P := by
      have h1n : (N + 1) * 1 ≤ (N + 1) * (Pstep + 3 * S + 10) := Nat.mul_le_mul_left _ (by omega)
      simp only [P, Nat.mul_one] at h1n ⊢; omega
    have hP_Q : 1 + ((N + 1) * S + S) ≤ P := by
      have h1n : (N + 1) * S ≤ (N + 1) * (Pstep + 3 * S + 10) := Nat.mul_le_mul_left _ (by omega)
      simp only [P]; omega
    exact Nat.le_trans hs (polyCost_ext (P₁ := 1) (P₂ := P) Γ Δ (accumList F (N + 1)) [F N] hK hQs hP_K hP_Q)
  have h2 : polyCost P2 Γ (F N :: Δ) ≤
      P2 * (Γ.length + Δ.length + P + 20) ^ 2 * (seqSize Γ Δ + P + 20) := by
    have hK : ([] : List QForm).length + ([F N] : List QForm).length ≤ 1 := by simp
    have hQs : qListSize [] + qListSize [F N] ≤ S := by simp only [qListSize]; omega
    have hP2_S : P2 + S + 1 ≤ P := by
      have hmul : (N + 1) * (Pstep + S + 1 + S + 2) ≤ (N + 1) * (Pstep + 3 * S + 10) :=
        Nat.mul_le_mul_left _ (by omega)
      simp only [P, P2]; omega
    simpa only [List.nil_append, List.cons_append] using
      polyCost_ext (P₁ := P2) (P₂ := P) Γ Δ [] [F N] hK hQs (by omega) (by omega)
  have hSum : 1 + P2 ≤ P := by
    have hmul : (N + 1) * (Pstep + S + 1 + S + 2) ≤ (N + 1) * (Pstep + 3 * S + 10) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [P, P2]; omega
  set A := (Γ.length + Δ.length + P + 20) ^ 2
  set M := seqSize Γ Δ + P + 20
  have hAdd : 1 * A * M + P2 * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A hSum)
  dsimp only [polyCost]
  change seqSize (accumList F (N + 1) ++ Γ) (F N :: Δ) + polyCost P2 Γ (F N :: Δ) ≤ P * A * M
  omega

/-- Cut the base equation `wire 0 ↔ ⊤` of a `LeChain` into a `G_0^*` continuation. -/
def LeChain.cutBase {Γ Γ' Δ' : List QForm} {W₁ W₂ N PStep P₂ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} (ch : LeChain Γ u v N PStep)
    (hSub : ∀ a ∈ Γ, a ∈ Γ')
    (dCont : GStarBounded 0 (qIff (ch.wire 0) .top :: Γ') Δ'
      (polyCost P₂ (qIff (ch.wire 0) .top :: Γ') Δ')) :
    GStarBounded 0 Γ' Δ' (polyCost (PStep + P₂ + 12) Γ' Δ') :=
  g0StarBCutPolyGen 7 (isQFree_qIff (ch.wire_atom 0 (Nat.zero_le _)).1 rfl)
    (by simp [qIff, qSize, (ch.wire_atom 0 (Nat.zero_le _)).2])
    (ch.base Γ' Δ' hSub) dCont

/-- Cut the bit-`m` recurrence `wire (m + 1) ↔ bvLeStepForm u_m v_m (wire m)` of a `LeChain`. -/
def LeChain.cutStep {Γ Γ' Δ' : List QForm} {W₁ W₂ N PStep P₂ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} (hu : BitVecAtom u) (hv : BitVecAtom v)
    (ch : LeChain Γ u v N PStep) (m : Nat) (hm : m < N) (hSub : ∀ a ∈ Γ, a ∈ Γ')
    (dCont : GStarBounded 0
      (qIff (ch.wire (m + 1)) (bvLeStepForm (bitAt u m) (bitAt v m) (ch.wire m)) :: Γ') Δ'
      (polyCost P₂
        (qIff (ch.wire (m + 1)) (bvLeStepForm (bitAt u m) (bitAt v m) (ch.wire m)) :: Γ') Δ')) :
    GStarBounded 0 Γ' Δ' (polyCost (PStep + P₂ + 35) Γ' Δ') :=
  g0StarBCutPolyGen 30
    (isQFree_qIff (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
      (isQFree_bvLeStepForm (isQFree_bitAt hu m) (isQFree_bitAt hv m)
        (ch.wire_atom m (Nat.le_of_lt hm)).1))
    (by
      simp only [qIff, qSize, (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2,
        qSize_bvLeStepForm (qSize_bitAt hu m) (qSize_bitAt hv m)
          (ch.wire_atom m (Nat.le_of_lt hm)).2]
      omega)
    (ch.step m hm Γ' Δ' hSub) dCont

/-- Pure arithmetic helper for simplifying `g0StarB_chainLoop` output coefficients without
triggering recursion-depth issues in large proof contexts. -/
theorem chainLoop_coeff_le (N Pstep S A B : Nat) (h : Pstep + 3 * S + 10 ≤ A + B) :
    (N + 1) * (Pstep + 3 * S + 10) + Pstep + 3 * S + 10 ≤ (N + 1) * (A + B) + A + B := by
  have h1 : (N + 1) * (Pstep + 3 * S + 10) ≤ (N + 1) * (A + B) := Nat.mul_le_mul_left (N + 1) h
  omega

/-- Two-parameter `g0StarB_chainLoop` output coefficient monotonicity helper. -/
theorem chainLoop_coeff_le2 (N Pstep S A B C : Nat) (h : Pstep + 3 * S + 10 ≤ A + B + C) :
    (N + 1) * (Pstep + 3 * S + 10) + Pstep + 3 * S + 10 ≤ (N + 1) * (A + B + C) + A + B + C := by
  have h1 : (N + 1) * (Pstep + 3 * S + 10) ≤ (N + 1) * (A + B + C) := Nat.mul_le_mul_left (N + 1) h
  omega

/-- Three-parameter `g0StarB_chainLoop` output coefficient monotonicity helper. -/
theorem chainLoop_coeff_le3 (N Pstep S A B C D : Nat) (h : Pstep + 3 * S + 10 ≤ A + B + C + D) :
    (N + 1) * (Pstep + 3 * S + 10) + Pstep + 3 * S + 10 ≤
      (N + 1) * (A + B + C + D) + A + B + C + D := by
  have h1 : (N + 1) * (Pstep + 3 * S + 10) ≤ (N + 1) * (A + B + C + D) := Nat.mul_le_mul_left (N + 1) h
  omega

/-- `0 ≤ v` (`leZero`): if every bit `u_k ↔ ⊥` for `k < N`, then `ch.wire N` holds in `G_0^*`. -/
def g0StarB_leZero {W₁ W₂ N PStep : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm}
    (ch : LeChain Γ u v N PStep) (hZero : ∀ k < N, qIff (bitAt u k) .bot ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 1460) + PStep + 1460) Γ Δ) := by
  let F : Nat → QForm := fun k => ch.wire (Nat.min k N)
  have hQF : ∀ k, IsQFree (F k) = true := fun k => (ch.wire_atom _ (Nat.min_le_right k N)).1
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 1 := fun k _ => Nat.le_of_eq (ch.wire_atom _ (Nat.min_le_right k N)).2
  refine (g0StarB_chainLoop F hQF (PStep + 1435) 1 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = ch.wire 0 := by simp only [F, Nat.zero_min]
      (ch.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 1) ![ch.wire 0]
          (fun r => by fin_cases r; exact (ch.wire_atom 0 (Nat.zero_le _)).1)
          [BoolForm.iff (.var 0) .top] (.var 0) (qIff (ch.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom 0 (Nat.zero_le _)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
          (by simp only [BoolForm.inst, hF0]; rfl))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = ch.wire m := by simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = ch.wire (m + 1) := by simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      (ch.cutStep hu hv m hm (fun _ h => List.mem_append_right _ h)
        ((g0StarBRuleR (k := 4) ![ch.wire (m + 1), bitAt u m, bitAt v m, ch.wire m]
          (fun r => by
            fin_cases r
            · exact (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
            · exact isQFree_bitAt hu m
            · exact isQFree_bitAt hv m
            · exact (ch.wire_atom m (Nat.le_of_lt hm)).1)
          [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
            BoolForm.iff (.var 1) .bot, .var 3]
          (.var 0)
          (qIff (ch.wire (m + 1)) (bvLeStepForm (bitAt u m) (bitAt v m) (ch.wire m)) :: (accumList F (m + 1) ++ Γ))
          Δ' (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hZero m hm))
            · exact List.mem_cons_of_mem _
                (List.mem_append_left _ (hFm ▸ mem_accumList_of_lt F (Nat.lt_succ_self m))))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2
            · exact Nat.le_of_eq (qSize_bitAt hu m)
            · exact Nat.le_of_eq (qSize_bitAt hv m)
            · exact Nat.le_of_eq (ch.wire_atom m (Nat.le_of_lt hm)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
          (by simp only [BoolForm.inst, hFm1]; rfl))).mono (polyCost_mono (by omega) _ _))).castR
      (by simp only [F, Nat.min_self])
    |>.mono (polyCost_mono (chainLoop_coeff_le N (PStep + 1435) 1 PStep 1460 (by omega)) Γ Δ)

/-- Reflexivity `u ≤ u` (`leRefl`): if `bvBitEq u v k ∈ Γ` for `k < N`, then `ch.wire N` holds. -/
def g0StarB_leRefl {W₁ W₂ N PStep : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm}
    (ch : LeChain Γ u v N PStep) (hEq : ∀ k < N, bvBitEq u v k ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 1460) + PStep + 1460) Γ Δ) := by
  let F : Nat → QForm := fun k => ch.wire (Nat.min k N)
  have hQF : ∀ k, IsQFree (F k) = true := fun k => (ch.wire_atom _ (Nat.min_le_right k N)).1
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 1 := fun k _ => Nat.le_of_eq (ch.wire_atom _ (Nat.min_le_right k N)).2
  refine (g0StarB_chainLoop F hQF (PStep + 1435) 1 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = ch.wire 0 := by simp only [F, Nat.zero_min]
      (ch.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 1) ![ch.wire 0]
          (fun r => by fin_cases r; exact (ch.wire_atom 0 (Nat.zero_le _)).1)
          [BoolForm.iff (.var 0) .top] (.var 0) (qIff (ch.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom 0 (Nat.zero_le _)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
          (by simp only [BoolForm.inst, hF0]; rfl))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = ch.wire m := by simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = ch.wire (m + 1) := by simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      (ch.cutStep hu hv m hm (fun _ h => List.mem_append_right _ h)
        ((g0StarBRuleR (k := 4) ![ch.wire (m + 1), bitAt u m, bitAt v m, ch.wire m]
          (fun r => by
            fin_cases r
            · exact (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
            · exact isQFree_bitAt hu m
            · exact isQFree_bitAt hv m
            · exact (ch.wire_atom m (Nat.le_of_lt hm)).1)
          [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
            BoolForm.iff (.var 1) (.var 2), .var 3]
          (.var 0)
          (qIff (ch.wire (m + 1)) (bvLeStepForm (bitAt u m) (bitAt v m) (ch.wire m)) :: (accumList F (m + 1) ++ Γ))
          Δ' (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hEq m hm))
            · exact List.mem_cons_of_mem _
                (List.mem_append_left _ (hFm ▸ mem_accumList_of_lt F (Nat.lt_succ_self m))))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2
            · exact Nat.le_of_eq (qSize_bitAt hu m)
            · exact Nat.le_of_eq (qSize_bitAt hv m)
            · exact Nat.le_of_eq (ch.wire_atom m (Nat.le_of_lt hm)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
          (by simp only [BoolForm.inst, hFm1]; rfl))).mono (polyCost_mono (by omega) _ _))).castR
      (by simp only [F, Nat.min_self])
    |>.mono (polyCost_mono (chainLoop_coeff_le N (PStep + 1435) 1 PStep 1460 (by omega)) Γ Δ)

/-- Totality `u ≤ v ∨ v ≤ u` (`leTotal`) on any two opposing `LeChain`s of equal length `N`. -/
def g0StarB_leTotal {W₁ W₂ N P₁ P₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm}
    (chUV : LeChain Γ u v N P₁) (chVU : LeChain Γ v u N P₂) :
    GStarBounded 0 Γ (.or (chUV.wire N) (chVU.wire N) :: Δ)
      (polyCost ((N + 1) * (P₁ + P₂ + 1500) + P₁ + P₂ + 1500) Γ Δ) := by
  let F : Nat → QForm := fun k => .or (chUV.wire (Nat.min k N)) (chVU.wire (Nat.min k N))
  have hQF : ∀ k, IsQFree (F k) = true := fun k => by
    have h1 := (chUV.wire_atom _ (Nat.min_le_right k N)).1
    have h2 := (chVU.wire_atom _ (Nat.min_le_right k N)).1
    simp only [F, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 3 := fun k _ => by
    simp only [F, qSize, (chUV.wire_atom _ (Nat.min_le_right k N)).2,
      (chVU.wire_atom _ (Nat.min_le_right k N)).2]; exact Nat.le_refl 3
  refine (g0StarB_chainLoop F hQF (P₁ + P₂ + 1480) 3 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = .or (chUV.wire 0) (chVU.wire 0) := by simp only [F, Nat.zero_min]
      (chUV.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 2) ![chUV.wire 0, chVU.wire 0]
          (fun r => by
            fin_cases r
            · exact (chUV.wire_atom 0 (Nat.zero_le _)).1
            · exact (chVU.wire_atom 0 (Nat.zero_le _)).1)
          [BoolForm.iff (.var 0) .top] (.or (.var 0) (.var 1)) (qIff (chUV.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (chUV.wire_atom 0 (Nat.zero_le _)).2
            · exact Nat.le_of_eq (chVU.wire_atom 0 (Nat.zero_le _)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
          (by simp only [BoolForm.inst, hF0]; rfl))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = .or (chUV.wire m) (chVU.wire m) := by simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = .or (chUV.wire (m + 1)) (chVU.wire (m + 1)) := by
        simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      let qUV := qIff (chUV.wire (m + 1)) (bvLeStepForm (bitAt u m) (bitAt v m) (chUV.wire m))
      let qVU := qIff (chVU.wire (m + 1)) (bvLeStepForm (bitAt v m) (bitAt u m) (chVU.wire m))
      (chUV.cutStep hu hv m hm (fun _ h => List.mem_append_right _ h)
        (chVU.cutStep hv hu m hm (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          ((g0StarBRuleR (k := 6)
            ![chUV.wire (m + 1), chVU.wire (m + 1), bitAt u m, bitAt v m, chUV.wire m, chVU.wire m]
            (fun r => by
              fin_cases r
              · exact (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
              · exact (chVU.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
              · exact isQFree_bitAt hu m
              · exact isQFree_bitAt hv m
              · exact (chUV.wire_atom m (Nat.le_of_lt hm)).1
              · exact (chVU.wire_atom m (Nat.le_of_lt hm)).1)
            [BoolForm.iff (.var 0) (bvLeStepBF (.var 2) (.var 3) (.var 4)),
             BoolForm.iff (.var 1) (bvLeStepBF (.var 3) (.var 2) (.var 5)),
             .or (.var 4) (.var 5)]
            (.or (.var 0) (.var 1)) (qVU :: qUV :: (accumList F (m + 1) ++ Γ)) Δ' (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_left _ (by
                    change QForm.or (chUV.wire m) (chVU.wire m) ∈ accumList F (m + 1)
                    rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m)))))
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2
              · exact Nat.le_of_eq (chVU.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2
              · exact Nat.le_of_eq (qSize_bitAt hu m)
              · exact Nat.le_of_eq (qSize_bitAt hv m)
              · exact Nat.le_of_eq (chUV.wire_atom m (Nat.le_of_lt hm)).2
              · exact Nat.le_of_eq (chVU.wire_atom m (Nat.le_of_lt hm)).2)
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
            (by simp only [BoolForm.inst, hFm1]; rfl)))).mono (polyCost_mono (by omega) _ _))).castR
      (by simp only [F, Nat.min_self])
    |>.mono (polyCost_mono (chainLoop_coeff_le2 N (P₁ + P₂ + 1480) 3 P₁ P₂ 1500 (by omega)) Γ Δ)

/-- Congruence `u₁ = u₂ ∧ v₁ = v₂ ⊢ wire₁ N ↔ wire₂ N` on two `LeChain`s of equal length `N`. -/
def g0StarB_leCongr {W₁ W₂ W₃ W₄ N P₁ P₂ : Nat}
    {u₁ : BitVecQ W₁} {v₁ : BitVecQ W₂} {u₂ : BitVecQ W₃} {v₂ : BitVecQ W₄}
    (hu₁ : BitVecAtom u₁) (hv₁ : BitVecAtom v₁) (hu₂ : BitVecAtom u₂) (hv₂ : BitVecAtom v₂)
    {Γ Δ : List QForm}
    (ch₁ : LeChain Γ u₁ v₁ N P₁) (ch₂ : LeChain Γ u₂ v₂ N P₂)
    (hU : ∀ k < N, bvBitEq u₁ u₂ k ∈ Γ) (hV : ∀ k < N, bvBitEq v₁ v₂ k ∈ Γ) :
    GStarBounded 0 Γ (qIff (ch₁.wire N) (ch₂.wire N) :: Δ)
      (polyCost ((N + 1) * (P₁ + P₂ + 7000) + P₁ + P₂ + 7000) Γ Δ) := by
  let F : Nat → QForm := fun k => qIff (ch₁.wire (Nat.min k N)) (ch₂.wire (Nat.min k N))
  have hQF : ∀ k, IsQFree (F k) = true := fun k =>
    isQFree_qIff (ch₁.wire_atom _ (Nat.min_le_right k N)).1 (ch₂.wire_atom _ (Nat.min_le_right k N)).1
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 7 := fun k _ => by
    simp only [F, qIff, qSize, (ch₁.wire_atom _ (Nat.min_le_right k N)).2,
      (ch₂.wire_atom _ (Nat.min_le_right k N)).2]; exact Nat.le_refl 7
  refine (g0StarB_chainLoop F hQF (P₁ + P₂ + 6950) 7 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = qIff (ch₁.wire 0) (ch₂.wire 0) := by simp only [F, Nat.zero_min]
      (ch₁.cutBase (fun _ h => h)
        (ch₂.cutBase (fun _ h => List.mem_cons_of_mem _ h)
          ((g0StarBRuleR (k := 2) ![ch₁.wire 0, ch₂.wire 0]
            (fun r => by
              fin_cases r
              · exact (ch₁.wire_atom 0 (Nat.zero_le _)).1
              · exact (ch₂.wire_atom 0 (Nat.zero_le _)).1)
            [BoolForm.iff (.var 0) .top, BoolForm.iff (.var 1) .top] (BoolForm.iff (.var 0) (.var 1))
            (qIff (ch₂.wire 0) .top :: qIff (ch₁.wire 0) .top :: Γ) Δ' (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self)
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (ch₁.wire_atom 0 (Nat.zero_le _)).2
              · exact Nat.le_of_eq (ch₂.wire_atom 0 (Nat.zero_le _)).2)
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide),
             by decide⟩).castRPoly (by apply congrArg (· :: Δ'); rw [hF0]; rfl)))).mono
          (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = qIff (ch₁.wire m) (ch₂.wire m) := by simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = qIff (ch₁.wire (m + 1)) (ch₂.wire (m + 1)) := by
        simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      let s1 := bvLeStepForm (bitAt u₁ m) (bitAt v₁ m) (ch₁.wire m)
      let s2 := bvLeStepForm (bitAt u₂ m) (bitAt v₂ m) (ch₂.wire m)
      let q1 := qIff (ch₁.wire (m + 1)) s1
      let q2 := qIff (ch₂.wire (m + 1)) s2
      have hs1QF : IsQFree s1 = true :=
        isQFree_bvLeStepForm (isQFree_bitAt hu₁ m) (isQFree_bitAt hv₁ m) (ch₁.wire_atom m (Nat.le_of_lt hm)).1
      have hs2QF : IsQFree s2 = true :=
        isQFree_bvLeStepForm (isQFree_bitAt hu₂ m) (isQFree_bitAt hv₂ m) (ch₂.wire_atom m (Nat.le_of_lt hm)).1
      have hs1Sz : qSize s1 = 11 :=
        qSize_bvLeStepForm (qSize_bitAt hu₁ m) (qSize_bitAt hv₁ m) (ch₁.wire_atom m (Nat.le_of_lt hm)).2
      have hs2Sz : qSize s2 = 11 :=
        qSize_bvLeStepForm (qSize_bitAt hu₂ m) (qSize_bitAt hv₂ m) (ch₂.wire_atom m (Nat.le_of_lt hm)).2
      (ch₁.cutStep hu₁ hv₁ m hm (fun _ h => List.mem_append_right _ h)
        (ch₂.cutStep hu₂ hv₂ m hm (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (g0StarBCutPolyGen 50 (isQFree_qIff hs1QF hs2QF) (by simp only [qIff, qSize, hs1Sz, hs2Sz]; omega)
            ((g0StarBRule (k := 6)
              ![bitAt u₁ m, bitAt v₁ m, ch₁.wire m, bitAt u₂ m, bitAt v₂ m, ch₂.wire m]
              (fun r => by
                fin_cases r
                · exact isQFree_bitAt hu₁ m
                · exact isQFree_bitAt hv₁ m
                · exact (ch₁.wire_atom m (Nat.le_of_lt hm)).1
                · exact isQFree_bitAt hu₂ m
                · exact isQFree_bitAt hv₂ m
                · exact (ch₂.wire_atom m (Nat.le_of_lt hm)).1)
              [BoolForm.iff (.var 0) (.var 3), BoolForm.iff (.var 1) (.var 4), BoolForm.iff (.var 2) (.var 5)]
              (BoolForm.iff (bvLeStepBF (.var 0) (.var 1) (.var 2)) (bvLeStepBF (.var 3) (.var 4) (.var 5)))
              (q2 :: q1 :: (accumList F (m + 1) ++ Γ)) (F (m + 1) :: Δ') (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hU m hm)))
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hV m hm)))
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ (by
                      change qIff (ch₁.wire m) (ch₂.wire m) ∈ accumList F (m + 1)
                      rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m)))))
              1 (Nat.le_refl 1)
              (fun r => by
                fin_cases r
                · exact Nat.le_of_eq (qSize_bitAt hu₁ m)
                · exact Nat.le_of_eq (qSize_bitAt hv₁ m)
                · exact Nat.le_of_eq (ch₁.wire_atom m (Nat.le_of_lt hm)).2
                · exact Nat.le_of_eq (qSize_bitAt hu₂ m)
                · exact Nat.le_of_eq (qSize_bitAt hv₂ m)
                · exact Nat.le_of_eq (ch₂.wire_atom m (Nat.le_of_lt hm)).2)
              (by decide) (by decide)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castR
              (by rfl))
            ((g0StarBRuleR (k := 4) ![ch₁.wire (m + 1), ch₂.wire (m + 1), s1, s2]
              (fun r => by
                fin_cases r
                · exact (ch₁.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
                · exact (ch₂.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
                · exact hs1QF
                · exact hs2QF)
              [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3), BoolForm.iff (.var 2) (.var 3)]
              (BoolForm.iff (.var 0) (.var 1)) (qIff s1 s2 :: q2 :: q1 :: (accumList F (m + 1) ++ Γ)) Δ' (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_self)
              11 (by omega)
              (fun r => by
                fin_cases r
                · exact Nat.le_trans (Nat.le_of_eq (ch₁.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by decide)
                · exact Nat.le_trans (Nat.le_of_eq (ch₂.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by decide)
                · exact Nat.le_of_eq hs1Sz
                · exact Nat.le_of_eq hs2Sz)
              (by decide) (by decide)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
              (by apply congrArg (· :: Δ'); rw [hFm1]; rfl))))).mono (polyCost_mono (by omega) _ _))).castR
      (by simp only [F, Nat.min_self])
    |>.mono (polyCost_mono (chainLoop_coeff_le2 N (P₁ + P₂ + 6950) 7 P₁ P₂ 7000 (by omega)) Γ Δ)

/-- Transitivity `(u ≤ v ∧ v ≤ w) → u ≤ w` (`leTrans`) on three `LeChain`s of equal length `N`. -/
def g0StarB_leTrans {W₁ W₂ W₃ N P₁ P₂ P₃ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {w : BitVecQ W₃}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hw : BitVecAtom w) {Γ Δ : List QForm}
    (chUV : LeChain Γ u v N P₁) (chVW : LeChain Γ v w N P₂) (chUW : LeChain Γ u w N P₃) :
    GStarBounded 0 Γ (.imp (.and (chUV.wire N) (chVW.wire N)) (chUW.wire N) :: Δ)
      (polyCost ((N + 1) * (P₁ + P₂ + P₃ + 7100) + P₁ + P₂ + P₃ + 7100) Γ Δ) := by
  let F : Nat → QForm := fun k =>
    .imp (.and (chUV.wire (Nat.min k N)) (chVW.wire (Nat.min k N))) (chUW.wire (Nat.min k N))
  have hQF : ∀ k, IsQFree (F k) = true := fun k => by
    have h1 := (chUV.wire_atom _ (Nat.min_le_right k N)).1
    have h2 := (chVW.wire_atom _ (Nat.min_le_right k N)).1
    have h3 := (chUW.wire_atom _ (Nat.min_le_right k N)).1
    simp only [F, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1.1, h2.1⟩, h3.1⟩, ⟨⟨h1.2, h2.2⟩, h3.2⟩⟩
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 5 := fun k _ => by
    simp only [F, qSize, (chUV.wire_atom _ (Nat.min_le_right k N)).2,
      (chVW.wire_atom _ (Nat.min_le_right k N)).2,
      (chUW.wire_atom _ (Nat.min_le_right k N)).2]; exact Nat.le_refl 5
  refine (g0StarB_chainLoop F hQF (P₁ + P₂ + P₃ + 7050) 5 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = .imp (.and (chUV.wire 0) (chVW.wire 0)) (chUW.wire 0) := by simp only [F, Nat.zero_min]
      (chUW.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 3) ![chUV.wire 0, chVW.wire 0, chUW.wire 0]
          (fun r => by
            fin_cases r
            · exact (chUV.wire_atom 0 (Nat.zero_le _)).1
            · exact (chVW.wire_atom 0 (Nat.zero_le _)).1
            · exact (chUW.wire_atom 0 (Nat.zero_le _)).1)
          [BoolForm.iff (.var 2) .top] (.imp (.and (.var 0) (.var 1)) (.var 2))
          (qIff (chUW.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (chUV.wire_atom 0 (Nat.zero_le _)).2
            · exact Nat.le_of_eq (chVW.wire_atom 0 (Nat.zero_le _)).2
            · exact Nat.le_of_eq (chUW.wire_atom 0 (Nat.zero_le _)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
          (by apply congrArg (· :: Δ'); rw [hF0]; rfl))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = .imp (.and (chUV.wire m) (chVW.wire m)) (chUW.wire m) := by
        simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = .imp (.and (chUV.wire (m + 1)) (chVW.wire (m + 1))) (chUW.wire (m + 1)) := by
        simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      let sUV := bvLeStepForm (bitAt u m) (bitAt v m) (chUV.wire m)
      let sVW := bvLeStepForm (bitAt v m) (bitAt w m) (chVW.wire m)
      let sUW := bvLeStepForm (bitAt u m) (bitAt w m) (chUW.wire m)
      let qUV := qIff (chUV.wire (m + 1)) sUV
      let qVW := qIff (chVW.wire (m + 1)) sVW
      let qUW := qIff (chUW.wire (m + 1)) sUW
      have hsUV_qf : IsQFree sUV = true :=
        isQFree_bvLeStepForm (isQFree_bitAt hu m) (isQFree_bitAt hv m) (chUV.wire_atom m (Nat.le_of_lt hm)).1
      have hsVW_qf : IsQFree sVW = true :=
        isQFree_bvLeStepForm (isQFree_bitAt hv m) (isQFree_bitAt hw m) (chVW.wire_atom m (Nat.le_of_lt hm)).1
      have hsUW_qf : IsQFree sUW = true :=
        isQFree_bvLeStepForm (isQFree_bitAt hu m) (isQFree_bitAt hw m) (chUW.wire_atom m (Nat.le_of_lt hm)).1
      have hsUV_sz : qSize sUV = 11 :=
        qSize_bvLeStepForm (qSize_bitAt hu m) (qSize_bitAt hv m) (chUV.wire_atom m (Nat.le_of_lt hm)).2
      have hsVW_sz : qSize sVW = 11 :=
        qSize_bvLeStepForm (qSize_bitAt hv m) (qSize_bitAt hw m) (chVW.wire_atom m (Nat.le_of_lt hm)).2
      have hsUW_sz : qSize sUW = 11 :=
        qSize_bvLeStepForm (qSize_bitAt hu m) (qSize_bitAt hw m) (chUW.wire_atom m (Nat.le_of_lt hm)).2
      let midF := QForm.imp (.and sUV sVW) sUW
      have hMidQF : IsQFree midF = true := by
        simp only [midF, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hsUV_qf hsVW_qf hsUW_qf ⊢
        exact ⟨⟨⟨hsUV_qf.1, hsVW_qf.1⟩, hsUW_qf.1⟩, ⟨⟨hsUV_qf.2, hsVW_qf.2⟩, hsUW_qf.2⟩⟩
      have hMidSz : qSize midF ≤ 40 := by simp only [midF, qSize, hsUV_sz, hsVW_sz, hsUW_sz]; omega
      (chUV.cutStep hu hv m hm (fun _ h => List.mem_append_right _ h)
        (chVW.cutStep hv hw m hm (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (chUW.cutStep hu hw m hm
            (fun _ h => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
            (g0StarBCutPolyGen 40 hMidQF hMidSz
              ((g0StarBRule (k := 6)
                ![bitAt u m, bitAt v m, bitAt w m, chUV.wire m, chVW.wire m, chUW.wire m]
                (fun r => by
                  fin_cases r
                  · exact isQFree_bitAt hu m
                  · exact isQFree_bitAt hv m
                  · exact isQFree_bitAt hw m
                  · exact (chUV.wire_atom m (Nat.le_of_lt hm)).1
                  · exact (chVW.wire_atom m (Nat.le_of_lt hm)).1
                  · exact (chUW.wire_atom m (Nat.le_of_lt hm)).1)
                [.imp (.and (.var 3) (.var 4)) (.var 5)]
                (.imp (.and (bvLeStepBF (.var 0) (.var 1) (.var 3)) (bvLeStepBF (.var 1) (.var 2) (.var 4)))
                  (bvLeStepBF (.var 0) (.var 2) (.var 5)))
                (qUW :: qVW :: qUV :: (accumList F (m + 1) ++ Γ)) (F (m + 1) :: Δ') (by decide)
                (fun g hg => by
                  rcases List.mem_singleton.mp hg with rfl
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ (by
                      change QForm.imp (.and (chUV.wire m) (chVW.wire m)) (chUW.wire m) ∈ accumList F (m + 1)
                      rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m))))))
                1 (Nat.le_refl 1)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_of_eq (qSize_bitAt hu m)
                  · exact Nat.le_of_eq (qSize_bitAt hv m)
                  · exact Nat.le_of_eq (qSize_bitAt hw m)
                  · exact Nat.le_of_eq (chUV.wire_atom m (Nat.le_of_lt hm)).2
                  · exact Nat.le_of_eq (chVW.wire_atom m (Nat.le_of_lt hm)).2
                  · exact Nat.le_of_eq (chUW.wire_atom m (Nat.le_of_lt hm)).2)
                (by decide) (by decide)
                ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR
                (by rfl))
              ((g0StarBRuleR (k := 6)
                ![chUV.wire (m + 1), chVW.wire (m + 1), chUW.wire (m + 1), sUV, sVW, sUW]
                (fun r => by
                  fin_cases r
                  · exact (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
                  · exact (chVW.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
                  · exact (chUW.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
                  · exact hsUV_qf
                  · exact hsVW_qf
                  · exact hsUW_qf)
                [BoolForm.iff (.var 0) (.var 3), BoolForm.iff (.var 1) (.var 4),
                 BoolForm.iff (.var 2) (.var 5), .imp (.and (.var 3) (.var 4)) (.var 5)]
                (.imp (.and (.var 0) (.var 1)) (.var 2))
                (midF :: qUW :: qVW :: qUV :: (accumList F (m + 1) ++ Γ)) Δ' (by decide)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_self)
                11 (by omega)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_trans (Nat.le_of_eq (chUV.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by decide)
                  · exact Nat.le_trans (Nat.le_of_eq (chVW.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by decide)
                  · exact Nat.le_trans (Nat.le_of_eq (chUW.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by decide)
                  · exact Nat.le_of_eq hsUV_sz
                  · exact Nat.le_of_eq hsVW_sz
                  · exact Nat.le_of_eq hsUW_sz)
                (by decide) (by decide)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
                (by apply congrArg (· :: Δ'); rw [hFm1]; rfl)))))).mono (polyCost_mono (by omega) _ _))).castR
      (by simp only [F, Nat.min_self])
    |>.mono (polyCost_mono (chainLoop_coeff_le3 N (P₁ + P₂ + P₃ + 7050) 5 P₁ P₂ P₃ 7100 (by omega)) Γ Δ)

/-- Pure arithmetic inequalities for combining the three `polyCost` phases in `g0StarB_leAntisym`. -/
theorem leAntisym_budget_arith (N P₁ P₂ : Nat) :
    ((32 + (N + 1) + 3 * (N + 1)) + (2 * N + 1) ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200) ∧
    ((32 + (N + 1) + 3 * (N + 1)) + (10 * N + 3) ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200) ∧
    ((N * (P₁ + P₂ + 1480 + 7 + 2) + (P₁ + P₂ + 1480) + 1) + (N + 1) ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200) ∧
    ((N * (P₁ + P₂ + 1480 + 7 + 2) + (P₁ + P₂ + 1480) + 1) + (3 * N + 3) ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200) ∧
    ((N + 1) * (P₁ + P₂ + 1480 + 3 + 2) + (P₁ + P₂ + 1480) + 1 ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200) ∧
    ((32 + (N + 1) + 3 * (N + 1)) +
      (N * (P₁ + P₂ + 1480 + 7 + 2) + (P₁ + P₂ + 1480) + 1) +
      ((N + 1) * (P₁ + P₂ + 1480 + 3 + 2) + (P₁ + P₂ + 1480) + 1) ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200) := by
  have h10 : 10 * (N + 1) ≤ (N + 1) * (2 * P₁ + 2 * P₂ + 3200) := by
    rw [Nat.mul_comm 10 (N + 1)]; exact Nat.mul_le_mul_left (N + 1) (by omega)
  have h20 : 20 * (N + 1) ≤ (N + 1) * (2 * P₁ + 2 * P₂ + 3200) := by
    rw [Nat.mul_comm 20 (N + 1)]; exact Nat.mul_le_mul_left (N + 1) (by omega)
  have hNle : N * (P₁ + P₂ + 1480 + 7 + 2) ≤ (N + 1) * (P₁ + P₂ + 1480 + 7 + 2) :=
    Nat.mul_le_mul_right _ (Nat.le_succ N)
  have hAdd3 : (N + 1) * (P₁ + P₂ + 1480 + 7 + 2) + 3 * (N + 1) ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) := by
    rw [Nat.mul_comm 3 (N + 1), ← Nat.mul_add]; exact Nat.mul_le_mul_left (N + 1) (by omega)
  have hC3m : (N + 1) * (P₁ + P₂ + 1480 + 3 + 2) ≤ (N + 1) * (2 * P₁ + 2 * P₂ + 3200) :=
    Nat.mul_le_mul_left (N + 1) (by omega)
  have hComb : 4 * (N + 1) + (N + 1) * (P₁ + P₂ + 1480 + 7 + 2) +
      (N + 1) * (P₁ + P₂ + 1480 + 3 + 2) ≤ (N + 1) * (2 * P₁ + 2 * P₂ + 3200) := by
    rw [Nat.mul_comm 4 (N + 1), ← Nat.mul_add, ← Nat.mul_add]
    exact Nat.mul_le_mul_left (N + 1) (by omega)
  have hAssoc : (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + (2 * P₁ + 2 * P₂ + 3200) =
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200 := by
    simp only [Nat.add_assoc]
  have h1K : (32 + (N + 1) + 3 * (N + 1)) + (2 * N + 1) ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200 := by
    rw [← hAssoc]
    have hL : (32 + (N + 1) + 3 * (N + 1)) + (2 * N + 1) ≤ 10 * (N + 1) + (2 * P₁ + 2 * P₂ + 3200) := by
      clear h10 h20 hNle hAdd3 hC3m hComb hAssoc; omega
    exact Nat.le_trans hL (Nat.add_le_add_right h10 _)
  have h1Q : (32 + (N + 1) + 3 * (N + 1)) + (10 * N + 3) ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200 := by
    rw [← hAssoc]
    have hL : (32 + (N + 1) + 3 * (N + 1)) + (10 * N + 3) ≤ 20 * (N + 1) + (2 * P₁ + 2 * P₂ + 3200) := by
      clear h10 h20 hNle hAdd3 hC3m hComb hAssoc h1K; omega
    exact Nat.le_trans hL (Nat.add_le_add_right h20 _)
  have h2Q : (N * (P₁ + P₂ + 1480 + 7 + 2) + (P₁ + P₂ + 1480) + 1) + (3 * N + 3) ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200 := by
    rw [← hAssoc]
    have hA : N * (P₁ + P₂ + 1480 + 7 + 2) + 3 * (N + 1) ≤ (N + 1) * (2 * P₁ + 2 * P₂ + 3200) :=
      Nat.le_trans (Nat.add_le_add_right hNle _) hAdd3
    have hB : (P₁ + P₂ + 1480) + 1 ≤ 2 * P₁ + 2 * P₂ + 3200 := by
      clear h10 h20 hNle hAdd3 hC3m hComb hAssoc h1K h1Q hA; omega
    have hEq : (N * (P₁ + P₂ + 1480 + 7 + 2) + (P₁ + P₂ + 1480) + 1) + (3 * N + 3) =
        (N * (P₁ + P₂ + 1480 + 7 + 2) + 3 * (N + 1)) + ((P₁ + P₂ + 1480) + 1) := by
      generalize N * (P₁ + P₂ + 1480 + 7 + 2) = z
      clear h10 h20 hNle hAdd3 hC3m hComb hAssoc h1K h1Q hA hB; omega
    rw [hEq]; exact Nat.add_le_add hA hB
  have h2K : (N * (P₁ + P₂ + 1480 + 7 + 2) + (P₁ + P₂ + 1480) + 1) + (N + 1) ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200 :=
    Nat.le_trans (Nat.add_le_add_left (by clear h10 h20 hNle hAdd3 hC3m hComb hAssoc h1K h1Q h2Q; omega) _) h2Q
  have h3K : (N + 1) * (P₁ + P₂ + 1480 + 3 + 2) + (P₁ + P₂ + 1480) + 1 ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200 := by
    rw [← hAssoc, Nat.add_assoc]
    have hB : (P₁ + P₂ + 1480) + 1 ≤ 2 * P₁ + 2 * P₂ + 3200 := by
      clear h10 h20 hNle hAdd3 hC3m hComb hAssoc h1K h1Q h2Q h2K; omega
    exact Nat.add_le_add hC3m hB
  have hSum : (32 + (N + 1) + 3 * (N + 1)) +
      (N * (P₁ + P₂ + 1480 + 7 + 2) + (P₁ + P₂ + 1480) + 1) +
      ((N + 1) * (P₁ + P₂ + 1480 + 3 + 2) + (P₁ + P₂ + 1480) + 1) ≤
      (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200 := by
    rw [← hAssoc]
    have hA : 4 * (N + 1) + N * (P₁ + P₂ + 1480 + 7 + 2) +
        (N + 1) * (P₁ + P₂ + 1480 + 3 + 2) ≤ (N + 1) * (2 * P₁ + 2 * P₂ + 3200) :=
      Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left hNle _) _) hComb
    have hB : 32 + ((P₁ + P₂ + 1480) + 1) + ((P₁ + P₂ + 1480) + 1) ≤ 2 * P₁ + 2 * P₂ + 3200 := by
      clear h10 h20 hNle hAdd3 hC3m hComb hAssoc h1K h1Q h2Q h2K h3K hA; omega
    have hEq : ∀ a b c d e f : Nat, (a + b) + (c + d) + (e + f) = (b + c + e) + (a + d + f) := by
      intro a b c d e f; omega
    have h4 : (N + 1) + 3 * (N + 1) = 4 * (N + 1) := by
      clear h10 h20 hNle hAdd3 hC3m hComb hAssoc h1K h1Q h2Q h2K h3K hA hB; omega
    have hRe : (32 + (N + 1) + 3 * (N + 1)) +
        (N * (P₁ + P₂ + 1480 + 7 + 2) + (P₁ + P₂ + 1480) + 1) +
        ((N + 1) * (P₁ + P₂ + 1480 + 3 + 2) + (P₁ + P₂ + 1480) + 1) =
        (4 * (N + 1) + N * (P₁ + P₂ + 1480 + 7 + 2) + (N + 1) * (P₁ + P₂ + 1480 + 3 + 2)) +
        (32 + ((P₁ + P₂ + 1480) + 1) + ((P₁ + P₂ + 1480) + 1)) := by
      rw [Nat.add_assoc 32, h4, Nat.add_assoc (N * _), Nat.add_assoc ((N + 1) * _)]
      exact hEq 32 (4 * (N + 1)) (N * (P₁ + P₂ + 1480 + 7 + 2)) ((P₁ + P₂ + 1480) + 1)
        ((N + 1) * (P₁ + P₂ + 1480 + 3 + 2)) ((P₁ + P₂ + 1480) + 1)
    rw [hRe]; exact Nat.add_le_add hA hB
  exact ⟨h1K, h1Q, h2K, h2Q, h3K, hSum⟩

/-- Antisymmetry `(u ≤ v ∧ v ≤ u) ⊢ bvEqListN u v N` (continuation style, top-down induction). -/
def g0StarB_leAntisym {W₁ W₂ N P₁ P₂ : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm} (BCont : Nat)
    (chUV : LeChain Γ u v N P₁) (chVU : LeChain Γ v u N P₂)
    (hUV : chUV.wire N ∈ Γ) (hVU : chVU.wire N ∈ Γ)
    (dCont : GStarBounded 0 (bvEqListN u v N ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200) Γ Δ) := by
  -- First accumulate top-down `both (N - k) = chUV.wire (N - k) ∧ chVU.wire (N - k)` for `k = 0..N`
  let both : Nat → QForm := fun k => .and (chUV.wire (N - k)) (chVU.wire (N - k))
  have hBothQF : ∀ k, IsQFree (both k) = true := fun k => by
    have h1 := (chUV.wire_atom (N - k) (Nat.sub_le N k)).1
    have h2 := (chVU.wire_atom (N - k) (Nat.sub_le N k)).1
    simp only [both, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  have hBothSz : ∀ k < N + 1, qSize (both k) ≤ 3 := fun k _ => by
    simp only [both, qSize, (chUV.wire_atom (N - k) (Nat.sub_le N k)).2,
      (chVU.wire_atom (N - k) (Nat.sub_le N k)).2]; exact Nat.le_refl 3
  -- From `accumList both (N + 1)`, derive every `bvBitEq u v j` for `j < N`
  let ΓB := accumList both (N + 1) ++ Γ
  let dEq := g0StarBAccumCuts (bvBitEq u v) (isQFree_bvBitEq hu hv) (P₁ + P₂ + 1480) 7
    (BCont + polyCost (32 + (N + 1) + 3 * (N + 1)) (bvEqListN u v N ++ ΓB) Δ) N
    (fun j _ => Nat.le_of_eq (qSize_bvBitEq hu hv j))
    (fun j hj => by
      have hSubEq : N - (N - (j + 1)) = j + 1 := by omega
      have hIdxLt : N - (j + 1) < N + 1 := by omega
      have hBothMem : QForm.and (chUV.wire (j + 1)) (chVU.wire (j + 1)) ∈ accumList both (N + 1) := by
        have hm := mem_accumList_of_lt both hIdxLt
        simp only [both, hSubEq] at hm; exact hm
      let qUV := qIff (chUV.wire (j + 1)) (bvLeStepForm (bitAt u j) (bitAt v j) (chUV.wire j))
      let qVU := qIff (chVU.wire (j + 1)) (bvLeStepForm (bitAt v j) (bitAt u j) (chVU.wire j))
      have dStep := chUV.cutStep hu hv j hj (fun _ h => List.mem_append_right _ (List.mem_append_right _ h))
        (chVU.cutStep hv hu j hj
          (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ h)))
          ((g0StarBRuleR (k := 6)
            ![chUV.wire (j + 1), chVU.wire (j + 1), bitAt u j, bitAt v j, chUV.wire j, chVU.wire j]
            (fun r => by
              fin_cases r
              · exact (chUV.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).1
              · exact (chVU.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).1
              · exact isQFree_bitAt hu j
              · exact isQFree_bitAt hv j
              · exact (chUV.wire_atom j (Nat.le_of_lt hj)).1
              · exact (chVU.wire_atom j (Nat.le_of_lt hj)).1)
            [BoolForm.iff (.var 0) (bvLeStepBF (.var 2) (.var 3) (.var 4)),
             BoolForm.iff (.var 1) (bvLeStepBF (.var 3) (.var 2) (.var 5)),
             .and (.var 0) (.var 1)]
            (BoolForm.iff (.var 2) (.var 3))
            (qVU :: qUV :: (accumList (bvBitEq u v) j ++ ΓB)) Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                  (List.mem_append_right _ (List.mem_append_left _ hBothMem))))
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (chUV.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).2
              · exact Nat.le_of_eq (chVU.wire_atom (j + 1) (Nat.succ_le_of_lt hj)).2
              · exact Nat.le_of_eq (qSize_bitAt hu j)
              · exact Nat.le_of_eq (qSize_bitAt hv j)
              · exact Nat.le_of_eq (chUV.wire_atom j (Nat.le_of_lt hj)).2
              · exact Nat.le_of_eq (chVU.wire_atom j (Nat.le_of_lt hj)).2)
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
            (by rfl)))
      exact dStep.mono (by
        have hExt := polyCost_ext (P₁ := P₁ + (P₂ + (400 * 1 + 1000) + 35) + 35) (P₂ := P₁ + P₂ + 1480)
          (K := 1) (Q := 7) (accumList (bvBitEq u v) j ++ ΓB) Δ [] [bvBitEq u v j]
          (by simp) (by simp only [qListSize, qSize_bvBitEq hu hv j]; omega) (by omega) (by omega)
        simp only [List.nil_append, List.cons_append] at hExt
        dsimp only [polyCost]
        exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
    (dCont.subsetPoly (K := N + 1) (Q := 3 * (N + 1))
      (fun a ha => by
        rcases List.mem_append.mp ha with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (List.mem_append_right _ h2))
      (fun _ h => h)
      (by simp only [bvEqListN, ΓB, List.length_append, accumList_length]; omega)
      (by simp only [bvEqListN, ΓB, seqSize, qListSize_append]; omega))
  -- Now discharge `accumList both (N + 1)` from `Γ`
  let dAll := g0StarBAccumCuts both hBothQF (P₁ + P₂ + 1480) 3 _ (N + 1) hBothSz
    (fun k hk =>
      match k with
      | 0 => by
          have hSub0 : N - 0 = N := Nat.sub_zero N
          exact (g0StarBRule (k := 2) ![chUV.wire N, chVU.wire N]
            (fun r => by
              fin_cases r
              · exact (chUV.wire_atom N (Nat.le_refl N)).1
              · exact (chVU.wire_atom N (Nat.le_refl N)).1)
            [.var 0, .var 1] (.and (.var 0) (.var 1)) (accumList both 0 ++ Γ) Δ (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_append_right _ hUV
              · exact List.mem_append_right _ hVU)
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (chUV.wire_atom N (Nat.le_refl N)).2
              · exact Nat.le_of_eq (chVU.wire_atom N (Nat.le_refl N)).2)
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide),
             by decide⟩).castR (by simp only [BoolForm.inst, both, hSub0]; rfl)
            |>.mono (polyCost_mono (by omega) _ _)
      | m + 1 => by
          have hmN : N - (m + 1) < N := by omega
          set j := N - (m + 1)
          have hJ1 : N - m = j + 1 := by omega
          have hPrevMem : QForm.and (chUV.wire (j + 1)) (chVU.wire (j + 1)) ∈ accumList both (m + 1) := by
            have hm := mem_accumList_of_lt both (Nat.lt_succ_self m)
            simp only [both, hJ1] at hm; exact hm
          let qUV := qIff (chUV.wire (j + 1)) (bvLeStepForm (bitAt u j) (bitAt v j) (chUV.wire j))
          let qVU := qIff (chVU.wire (j + 1)) (bvLeStepForm (bitAt v j) (bitAt u j) (chVU.wire j))
          have dStep := chUV.cutStep hu hv j hmN (fun _ h => List.mem_append_right _ h)
            (chVU.cutStep hv hu j hmN (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
              ((g0StarBRuleR (k := 6)
                ![chUV.wire (j + 1), chVU.wire (j + 1), bitAt u j, bitAt v j, chUV.wire j, chVU.wire j]
                (fun r => by
                  fin_cases r
                  · exact (chUV.wire_atom (j + 1) (Nat.succ_le_of_lt hmN)).1
                  · exact (chVU.wire_atom (j + 1) (Nat.succ_le_of_lt hmN)).1
                  · exact isQFree_bitAt hu j
                  · exact isQFree_bitAt hv j
                  · exact (chUV.wire_atom j (Nat.le_of_lt hmN)).1
                  · exact (chVU.wire_atom j (Nat.le_of_lt hmN)).1)
                [BoolForm.iff (.var 0) (bvLeStepBF (.var 2) (.var 3) (.var 4)),
                 BoolForm.iff (.var 1) (bvLeStepBF (.var 3) (.var 2) (.var 5)),
                 .and (.var 0) (.var 1)]
                (.and (.var 4) (.var 5)) (qVU :: qUV :: (accumList both (m + 1) ++ Γ)) Δ (by decide)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_self
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hPrevMem)))
                1 (Nat.le_refl 1)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_of_eq (chUV.wire_atom (j + 1) (Nat.succ_le_of_lt hmN)).2
                  · exact Nat.le_of_eq (chVU.wire_atom (j + 1) (Nat.succ_le_of_lt hmN)).2
                  · exact Nat.le_of_eq (qSize_bitAt hu j)
                  · exact Nat.le_of_eq (qSize_bitAt hv j)
                  · exact Nat.le_of_eq (chUV.wire_atom j (Nat.le_of_lt hmN)).2
                  · exact Nat.le_of_eq (chVU.wire_atom j (Nat.le_of_lt hmN)).2)
                (by decide) (by decide)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
                (by rfl)))
          exact dStep.mono (by
            have hExt := polyCost_ext (P₁ := P₁ + (P₂ + (400 * 1 + 1000) + 35) + 35) (P₂ := P₁ + P₂ + 1480)
              (K := 1) (Q := 3) (accumList both (m + 1) ++ Γ) Δ [] [both (m + 1)]
              (by simp) (by simp only [qListSize]; have := hBothSz (m + 1) hk; omega) (by omega) (by omega)
            simp only [List.nil_append, List.cons_append] at hExt
            dsimp only [polyCost]
            exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))))
    dEq
  refine dAll.mono ?_
  clear dAll dEq dCont
  have hLB : (accumList both (N + 1)).length = N + 1 := accumList_length both (N + 1)
  have hQB : qListSize (accumList both (N + 1)) ≤ (N + 1) * 3 := qListSize_accumList_le both 3 (N + 1) hBothSz
  have hLE : (bvEqListN u v N).length = N := accumList_length (bvBitEq u v) N
  have hQE : qListSize (bvEqListN u v N) ≤ N * 7 :=
    qListSize_accumList_le (bvBitEq u v) 7 N (fun j _ => Nat.le_of_eq (qSize_bvBitEq hu hv j))
  let P := (N + 1) * (2 * P₁ + 2 * P₂ + 3200) + 2 * P₁ + 2 * P₂ + 3200
  let A := (Γ.length + Δ.length + P + 20) ^ 2
  let M := seqSize Γ Δ + P + 20
  let C1 := 32 + (N + 1) + 3 * (N + 1)
  let C2 := N * (P₁ + P₂ + 1480 + 7 + 2) + (P₁ + P₂ + 1480) + 1
  let C3 := (N + 1) * (P₁ + P₂ + 1480 + 3 + 2) + (P₁ + P₂ + 1480) + 1
  have ⟨h1K, h1Q, h2K, h2Q, h3K, hSum⟩ := leAntisym_budget_arith N P₁ P₂
  have hP1 : polyCost C1 (bvEqListN u v N ++ ΓB) Δ ≤ C1 * A * M := by
    have hL : (bvEqListN u v N ++ accumList both (N + 1)).length + ([] : List QForm).length ≤ 2 * N + 1 := by
      simp only [List.length_append, hLE, hLB, List.length_nil]; omega
    have hQ : qListSize (bvEqListN u v N ++ accumList both (N + 1)) + qListSize [] ≤ 10 * N + 3 := by
      simp only [qListSize_append, qListSize]; omega
    have hAssoc : bvEqListN u v N ++ ΓB = (bvEqListN u v N ++ accumList both (N + 1)) ++ Γ := by
      simp only [ΓB, List.append_assoc]
    rw [hAssoc]
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C1) (P₂ := P) Γ Δ (bvEqListN u v N ++ accumList both (N + 1)) [] hL hQ h1K h1Q
  have hP2 : polyCost C2 ΓB Δ ≤ C2 * A * M := by
    have hL : (accumList both (N + 1)).length + ([] : List QForm).length ≤ N + 1 := by
      simp only [hLB, List.length_nil]; omega
    have hQ : qListSize (accumList both (N + 1)) + qListSize [] ≤ 3 * N + 3 := by
      simp only [qListSize]; omega
    simpa only [List.nil_append] using polyCost_ext (P₁ := C2) (P₂ := P) Γ Δ (accumList both (N + 1)) [] hL hQ h2K h2Q
  have hP3 : polyCost C3 Γ Δ ≤ C3 * A * M := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := C3) (P₂ := P) (K := 0) (Q := 0) Γ Δ [] [] (by simp) (by simp [qListSize]) h3K h3K
  have hAdd : C1 * A * M + C2 * A * M + C3 * A * M ≤ P * A * M := by
    rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right M (Nat.mul_le_mul_right A hSum)
  dsimp only [polyCost]
  change BCont + polyCost C1 (bvEqListN u v N ++ ΓB) Δ + polyCost C2 ΓB Δ + polyCost C3 Γ Δ ≤
    BCont + P * A * M
  rw [Nat.add_assoc, Nat.add_assoc]
  have h123 : polyCost C1 (bvEqListN u v N ++ ΓB) Δ + (polyCost C2 ΓB Δ + polyCost C3 Γ Δ) ≤
      P * A * M := by
    rw [← Nat.add_assoc]
    exact Nat.le_trans (Nat.add_le_add (Nat.add_le_add hP1 hP2) hP3) hAdd
  exact Nat.add_le_add_left h123 BCont

/-- Preceding bit of `u` shifted up by 1 with `⊥` at position `0` (the bit pattern of `s0 u`). -/
def bitPrev {W : Nat} (u : BitVecQ W) (k : Nat) : QForm :=
  match k with
  | 0 => .bot
  | j + 1 => bitAt u j

/-- `bitPrev u k` is quantifier-free for atomic `u`. -/
theorem isQFree_bitPrev {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u) (k : Nat) :
    IsQFree (bitPrev u k) = true := by
  cases k with
  | zero => rfl
  | succ j => exact isQFree_bitAt hu j

/-- `bitPrev u k` has `qSize = 1` for atomic `u`. -/
theorem qSize_bitPrev {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u) (k : Nat) :
    qSize (bitPrev u k) = 1 := by
  cases k with
  | zero => rfl
  | succ j => exact qSize_bitAt hu j

/-- `u ≤ s0 u` (`leS0`): if `v_k ↔ bitPrev u k` for `k < N` and `W₁ < N`, then `ch.wire N` holds. -/
def g0StarB_leS0 {W₁ W₂ N PStep : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm}
    (ch : LeChain Γ u v N PStep) (hW₁ : W₁ < N)
    (hS0 : ∀ k < N, qIff (bitAt v k) (bitPrev u k) ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 1500) + PStep + 3000) Γ Δ) := by
  let F : Nat → QForm := fun k => .imp (.neg (bitPrev u k)) (ch.wire (Nat.min k N))
  have hQF : ∀ k, IsQFree (F k) = true := fun k => by
    have h1 := isQFree_bitPrev hu k
    have h2 := (ch.wire_atom _ (Nat.min_le_right k N)).1
    simp only [F, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 4 := fun k _ => by
    simp only [F, qSize, qSize_bitPrev hu k, (ch.wire_atom _ (Nat.min_le_right k N)).2]
    exact Nat.le_refl 4
  let dLoop := g0StarB_chainLoop F hQF (PStep + 1460) 4 N hSz Γ (ch.wire N :: Δ)
    (fun Δ' =>
      have hF0 : F 0 = .imp (.neg .bot) (ch.wire 0) := by simp only [F, bitPrev, Nat.zero_min]
      (ch.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 1) ![ch.wire 0]
          (fun r => by fin_cases r; exact (ch.wire_atom 0 (Nat.zero_le _)).1)
          [BoolForm.iff (.var 0) .top] (.imp (.neg .bot) (.var 0))
          (qIff (ch.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom 0 (Nat.zero_le _)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
          (by apply congrArg (· :: Δ'); rw [hF0]; rfl))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = .imp (.neg (bitPrev u m)) (ch.wire m) := by
        simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = .imp (.neg (bitAt u m)) (ch.wire (m + 1)) := by
        simp only [F, bitPrev, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      (ch.cutStep hu hv m hm (fun _ h => List.mem_append_right _ h)
        ((g0StarBRuleR (k := 5) ![ch.wire (m + 1), bitAt u m, bitAt v m, ch.wire m, bitPrev u m]
          (fun r => by
            fin_cases r
            · exact (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
            · exact isQFree_bitAt hu m
            · exact isQFree_bitAt hv m
            · exact (ch.wire_atom m (Nat.le_of_lt hm)).1
            · exact isQFree_bitPrev hu m)
          [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
           BoolForm.iff (.var 2) (.var 4), .imp (.neg (.var 4)) (.var 3)]
          (.imp (.neg (.var 1)) (.var 0))
          (qIff (ch.wire (m + 1)) (bvLeStepForm (bitAt u m) (bitAt v m) (ch.wire m)) :: (accumList F (m + 1) ++ Γ))
          Δ' (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hS0 m hm))
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ (by
                change QForm.imp (.neg (bitPrev u m)) (ch.wire m) ∈ accumList F (m + 1)
                rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m))))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2
            · exact Nat.le_of_eq (qSize_bitAt hu m)
            · exact Nat.le_of_eq (qSize_bitAt hv m)
            · exact Nat.le_of_eq (ch.wire_atom m (Nat.le_of_lt hm)).2
            · exact Nat.le_of_eq (qSize_bitPrev hu m))
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
          (by apply congrArg (· :: Δ'); rw [hFm1]; rfl))).mono (polyCost_mono (by omega) _ _))
  have hPrevN : bitPrev u N = .bot := by
    have hEq : N = (N - 1) + 1 := by omega
    rw [hEq]; simp only [bitPrev, bitAt, show ¬(N - 1 < W₁) by omega, ↓reduceDIte]
  have hFN : F N = .imp (.neg .bot) (ch.wire N) := by
    simp only [F, hPrevN, Nat.min_self]
  let dEnd : GStarBounded 0 (F N :: Γ) (ch.wire N :: Δ) (polyCost 1400 (F N :: Γ) Δ) :=
    (g0StarBRule (k := 1) ![ch.wire N]
      (fun r => by fin_cases r; exact (ch.wire_atom N (Nat.le_refl N)).1)
      [.imp (.neg .bot) (.var 0)] (.var 0) (F N :: Γ) Δ (by decide)
      (fun g hg => by
        rcases List.mem_singleton.mp hg with rfl
        change QForm.imp (.neg .bot) (ch.wire N) ∈ F N :: Γ
        rw [← hFN]; exact List.mem_cons_self)
      1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
      (by decide) (by decide)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩)
  let dFin := g0StarBCutPolyGen 4 (hQF N) (hSz N (Nat.le_refl N))
    (dLoop.mono (polyCost_mono (chainLoop_coeff_le N (PStep + 1460) 4 PStep 1490 (by omega)) Γ (ch.wire N :: Δ)))
    (dEnd.mono (polyCost_mono_consR _ _ _ _))
  refine dFin.mono ?_
  clear dFin dEnd dLoop
  have hExt := polyCost_ext (P₁ := ((N + 1) * (PStep + 1490) + PStep + 1490) + 1400 + 4 + 5)
    (P₂ := (N + 1) * (PStep + 1500) + PStep + 3000) (K := 1) (Q := 1) Γ Δ [] [ch.wire N]
    (by simp) (by simp only [qListSize, (ch.wire_atom N (Nat.le_refl N)).2]; omega)
    (by have h1 := Nat.mul_le_mul_left (N + 1) (by omega : PStep + 1490 ≤ PStep + 1500); omega)
    (by have h1 := Nat.mul_le_mul_left (N + 1) (by omega : PStep + 1490 ≤ PStep + 1500); omega)
  simp only [List.nil_append, List.cons_append] at hExt
  dsimp only [polyCost]
  exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by have h1 := Nat.mul_le_mul_left (N + 1) (by omega : PStep + 1490 ≤ PStep + 1500); omega)))

/-- `half u ≤ u` (`halfLe`): if `h_k ↔ u_{k+1}` for `k < N` and `W₂ ≤ N`, then `ch.wire N` holds. -/
def g0StarB_halfLe {W₁ W₂ N PStep : Nat} {h : BitVecQ W₁} {u : BitVecQ W₂}
    (hh : BitVecAtom h) (hu : BitVecAtom u) {Γ Δ : List QForm}
    (ch : LeChain Γ h u N PStep) (hW₂ : W₂ ≤ N)
    (hHalf : ∀ k < N, qIff (bitAt h k) (bitAt u (k + 1)) ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 1500) + PStep + 3000) Γ Δ) := by
  let F : Nat → QForm := fun k => .imp (.neg (bitAt u k)) (ch.wire (Nat.min k N))
  have hQF : ∀ k, IsQFree (F k) = true := fun k => by
    have h1 := isQFree_bitAt hu k
    have h2 := (ch.wire_atom _ (Nat.min_le_right k N)).1
    simp only [F, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 4 := fun k _ => by
    simp only [F, qSize, qSize_bitAt hu k, (ch.wire_atom _ (Nat.min_le_right k N)).2]
    exact Nat.le_refl 4
  let dLoop := g0StarB_chainLoop F hQF (PStep + 1460) 4 N hSz Γ (ch.wire N :: Δ)
    (fun Δ' =>
      have hF0 : F 0 = .imp (.neg (bitAt u 0)) (ch.wire 0) := by simp only [F, Nat.zero_min]
      (ch.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 2) ![ch.wire 0, bitAt u 0]
          (fun r => by
            fin_cases r
            · exact (ch.wire_atom 0 (Nat.zero_le _)).1
            · exact isQFree_bitAt hu 0)
          [BoolForm.iff (.var 0) .top] (.imp (.neg (.var 1)) (.var 0))
          (qIff (ch.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (ch.wire_atom 0 (Nat.zero_le _)).2
            · exact Nat.le_of_eq (qSize_bitAt hu 0))
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
          (by apply congrArg (· :: Δ'); rw [hF0]; rfl))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = .imp (.neg (bitAt u m)) (ch.wire m) := by
        simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = .imp (.neg (bitAt u (m + 1))) (ch.wire (m + 1)) := by
        simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      (ch.cutStep hh hu m hm (fun _ h => List.mem_append_right _ h)
        ((g0StarBRuleR (k := 5) ![ch.wire (m + 1), bitAt h m, bitAt u m, ch.wire m, bitAt u (m + 1)]
          (fun r => by
            fin_cases r
            · exact (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
            · exact isQFree_bitAt hh m
            · exact isQFree_bitAt hu m
            · exact (ch.wire_atom m (Nat.le_of_lt hm)).1
            · exact isQFree_bitAt hu (m + 1))
          [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
           BoolForm.iff (.var 1) (.var 4), .imp (.neg (.var 2)) (.var 3)]
          (.imp (.neg (.var 4)) (.var 0))
          (qIff (ch.wire (m + 1)) (bvLeStepForm (bitAt h m) (bitAt u m) (ch.wire m)) :: (accumList F (m + 1) ++ Γ))
          Δ' (by decide)
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hHalf m hm))
            · exact List.mem_cons_of_mem _ (List.mem_append_left _ (by
                change QForm.imp (.neg (bitAt u m)) (ch.wire m) ∈ accumList F (m + 1)
                rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m))))
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2
            · exact Nat.le_of_eq (qSize_bitAt hh m)
            · exact Nat.le_of_eq (qSize_bitAt hu m)
            · exact Nat.le_of_eq (ch.wire_atom m (Nat.le_of_lt hm)).2
            · exact Nat.le_of_eq (qSize_bitAt hu (m + 1)))
          (by decide) (by decide)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
          (by apply congrArg (· :: Δ'); rw [hFm1]; rfl))).mono (polyCost_mono (by omega) _ _))
  have hFN : F N = .imp (.neg .bot) (ch.wire N) := by
    have hnot : ¬(N < W₂) := by omega
    simp only [F, bitAt, hnot, ↓reduceDIte, Nat.min_self]
  let dEnd : GStarBounded 0 (F N :: Γ) (ch.wire N :: Δ) (polyCost 1400 (F N :: Γ) Δ) :=
    g0StarBRule (k := 1) ![ch.wire N]
      (fun r => by fin_cases r; exact (ch.wire_atom N (Nat.le_refl N)).1)
      [.imp (.neg .bot) (.var 0)] (.var 0) (F N :: Γ) Δ (by decide)
      (fun g hg => by
        rcases List.mem_singleton.mp hg with rfl
        change QForm.imp (.neg .bot) (ch.wire N) ∈ F N :: Γ
        rw [← hFN]; exact List.mem_cons_self)
      1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2)
      (by decide) (by decide)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
  let dFin := g0StarBCutPolyGen 4 (hQF N) (hSz N (Nat.le_refl N))
    (dLoop.mono (polyCost_mono (chainLoop_coeff_le N (PStep + 1460) 4 PStep 1490 (by omega)) Γ (ch.wire N :: Δ)))
    (dEnd.mono (polyCost_mono_consR _ _ _ _))
  refine dFin.mono ?_
  clear dFin dEnd dLoop
  have hExt := polyCost_ext (P₁ := ((N + 1) * (PStep + 1490) + PStep + 1490) + 1400 + 4 + 5)
    (P₂ := (N + 1) * (PStep + 1500) + PStep + 3000) (K := 1) (Q := 1) Γ Δ [] [ch.wire N]
    (by simp) (by simp only [qListSize, (ch.wire_atom N (Nat.le_refl N)).2]; omega)
    (by have h1 := Nat.mul_le_mul_left (N + 1) (by omega : PStep + 1490 ≤ PStep + 1500); omega)
    (by have h1 := Nat.mul_le_mul_left (N + 1) (by omega : PStep + 1490 ≤ PStep + 1500); omega)
  simp only [List.nil_append, List.cons_append] at hExt
  dsimp only [polyCost]
  exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (by have h1 := Nat.mul_le_mul_left (N + 1) (by omega : PStep + 1490 ≤ PStep + 1500); omega)))

/-- `s0 u ≤ s1 u` (`s0LeS1`): if `u_0 ↔ ⊥`, `v_0 ↔ ⊤`, and `u_k ↔ v_k` for `0 < k < N`, then `ch.wire N`. -/
def g0StarB_s0LeS1 {W₁ W₂ N PStep : Nat} {u : BitVecQ W₁} {v : BitVecQ W₂}
    (hu : BitVecAtom u) (hv : BitVecAtom v) {Γ Δ : List QForm}
    (ch : LeChain Γ u v N PStep)
    (h0U : qIff (bitAt u 0) .bot ∈ Γ) (h0V : qIff (bitAt v 0) .top ∈ Γ)
    (hHi : ∀ k, 0 < k → k < N → bvBitEq u v k ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 1460) + PStep + 1460) Γ Δ) := by
  let F : Nat → QForm := fun k => ch.wire (Nat.min k N)
  have hQF : ∀ k, IsQFree (F k) = true := fun k => (ch.wire_atom _ (Nat.min_le_right k N)).1
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 1 := fun k _ => Nat.le_of_eq (ch.wire_atom _ (Nat.min_le_right k N)).2
  refine (g0StarB_chainLoop F hQF (PStep + 1435) 1 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = ch.wire 0 := by simp only [F, Nat.zero_min]
      (ch.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 1) ![ch.wire 0]
          (fun r => by fin_cases r; exact (ch.wire_atom 0 (Nat.zero_le _)).1)
          [BoolForm.iff (.var 0) .top] (.var 0) (qIff (ch.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom 0 (Nat.zero_le _)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
          (by simp only [BoolForm.inst, hF0]; rfl))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = ch.wire m := by simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = ch.wire (m + 1) := by simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      match m with
      | 0 =>
          (ch.cutStep hu hv 0 hm (fun _ h => List.mem_append_right _ h)
            ((g0StarBRuleR (k := 4) ![ch.wire 1, bitAt u 0, bitAt v 0, ch.wire 0]
              (fun r => by
                fin_cases r
                · exact (ch.wire_atom 1 (Nat.succ_le_of_lt hm)).1
                · exact isQFree_bitAt hu 0
                · exact isQFree_bitAt hv 0
                · exact (ch.wire_atom 0 (Nat.zero_le _)).1)
              [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
               BoolForm.iff (.var 1) .bot, BoolForm.iff (.var 2) .top]
              (.var 0)
              (qIff (ch.wire 1) (bvLeStepForm (bitAt u 0) (bitAt v 0) (ch.wire 0)) :: (accumList F 1 ++ Γ))
              Δ' (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ h0U)
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ h0V))
              1 (Nat.le_refl 1)
              (fun r => by
                fin_cases r
                · exact Nat.le_of_eq (ch.wire_atom 1 (Nat.succ_le_of_lt hm)).2
                · exact Nat.le_of_eq (qSize_bitAt hu 0)
                · exact Nat.le_of_eq (qSize_bitAt hv 0)
                · exact Nat.le_of_eq (ch.wire_atom 0 (Nat.zero_le _)).2)
              (by decide) (by decide)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
              (by simp only [BoolForm.inst, hFm1]; rfl))).mono (polyCost_mono (by omega) _ _)
      | j + 1 =>
          (ch.cutStep hu hv (j + 1) hm (fun _ h => List.mem_append_right _ h)
            ((g0StarBRuleR (k := 4) ![ch.wire (j + 2), bitAt u (j + 1), bitAt v (j + 1), ch.wire (j + 1)]
              (fun r => by
                fin_cases r
                · exact (ch.wire_atom (j + 2) (Nat.succ_le_of_lt hm)).1
                · exact isQFree_bitAt hu (j + 1)
                · exact isQFree_bitAt hv (j + 1)
                · exact (ch.wire_atom (j + 1) (Nat.le_of_lt hm)).1)
              [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
               BoolForm.iff (.var 1) (.var 2), .var 3]
              (.var 0)
              (qIff (ch.wire (j + 2)) (bvLeStepForm (bitAt u (j + 1)) (bitAt v (j + 1)) (ch.wire (j + 1))) ::
                (accumList F (j + 2) ++ Γ))
              Δ' (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl
                · exact List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hHi (j + 1) (Nat.succ_pos j) hm))
                · exact List.mem_cons_of_mem _ (List.mem_append_left _ (by
                    change ch.wire (j + 1) ∈ accumList F (j + 2)
                    rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self (j + 1)))))
              1 (Nat.le_refl 1)
              (fun r => by
                fin_cases r
                · exact Nat.le_of_eq (ch.wire_atom (j + 2) (Nat.succ_le_of_lt hm)).2
                · exact Nat.le_of_eq (qSize_bitAt hu (j + 1))
                · exact Nat.le_of_eq (qSize_bitAt hv (j + 1))
                · exact Nat.le_of_eq (ch.wire_atom (j + 1) (Nat.le_of_lt hm)).2)
              (by decide) (by decide)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
              (by simp only [BoolForm.inst, hFm1]; rfl))).mono (polyCost_mono (by omega) _ _))).castR
      (by simp only [F, Nat.min_self])
    |>.mono (polyCost_mono (chainLoop_coeff_le N (PStep + 1435) 1 PStep 1460 (by omega)) Γ Δ)

/-- Right-shift monotonicity `u ≤ v → (u / 2^s) ≤ (v / 2^s)` on two `LeChain`s. -/
def g0StarB_le_shiftRight_mono {W₁ W₂ W₃ W₄ s N P₁ P₂ : Nat}
    {u : BitVecQ W₁} {v : BitVecQ W₂} {u' : BitVecQ W₃} {v' : BitVecQ W₄}
    (hu : BitVecAtom u) (hv : BitVecAtom v) (hu' : BitVecAtom u') (hv' : BitVecAtom v')
    {Γ Δ : List QForm} (chO : LeChain Γ u v (s + N) P₁) (chS : LeChain Γ u' v' N P₂)
    (hU : ∀ k < N, qIff (bitAt u' k) (bitAt u (s + k)) ∈ Γ)
    (hV : ∀ k < N, qIff (bitAt v' k) (bitAt v (s + k)) ∈ Γ) :
    GStarBounded 0 Γ (.imp (chO.wire (s + N)) (chS.wire N) :: Δ)
      (polyCost ((N + 1) * (P₁ + P₂ + 8500) + P₁ + P₂ + 8500) Γ Δ) := by
  let F : Nat → QForm := fun k => .imp (chO.wire (s + Nat.min k N)) (chS.wire (Nat.min k N))
  have hQF : ∀ k, IsQFree (F k) = true := fun k => by
    have h1 := (chO.wire_atom (s + Nat.min k N) (Nat.add_le_add_left (Nat.min_le_right k N) s)).1
    have h2 := (chS.wire_atom (Nat.min k N) (Nat.min_le_right k N)).1
    simp only [F, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
    exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 3 := fun k _ => by
    simp only [F, qSize, (chO.wire_atom (s + Nat.min k N) (Nat.add_le_add_left (Nat.min_le_right k N) s)).2,
      (chS.wire_atom (Nat.min k N) (Nat.min_le_right k N)).2]; exact Nat.le_refl 3
  refine (g0StarB_chainLoop F hQF (P₁ + P₂ + 8450) 3 N hSz Γ Δ
    (fun Δ' =>
      have hF0 : F 0 = .imp (chO.wire s) (chS.wire 0) := by simp only [F, Nat.zero_min, Nat.add_zero]
      (chS.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 2) ![chO.wire s, chS.wire 0]
          (fun r => by
            fin_cases r
            · exact (chO.wire_atom s (Nat.le_add_right s N)).1
            · exact (chS.wire_atom 0 (Nat.zero_le _)).1)
          [BoolForm.iff (.var 1) .top] (.imp (.var 0) (.var 1))
          (qIff (chS.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (chO.wire_atom s (Nat.le_add_right s N)).2
            · exact Nat.le_of_eq (chS.wire_atom 0 (Nat.zero_le _)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
          (by apply congrArg (· :: Δ'); rw [hF0]; rfl))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hsm : s + m < s + N := Nat.add_lt_add_left hm s
      have hFm : F m = .imp (chO.wire (s + m)) (chS.wire m) := by
        simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = .imp (chO.wire (s + m + 1)) (chS.wire (m + 1)) := by
        simp only [F, Nat.min_eq_left (Nat.succ_le_of_lt hm), Nat.add_assoc]
      let sO := bvLeStepForm (bitAt u (s + m)) (bitAt v (s + m)) (chO.wire (s + m))
      let sS := bvLeStepForm (bitAt u (s + m)) (bitAt v (s + m)) (chS.wire m)
      let sS' := bvLeStepForm (bitAt u' m) (bitAt v' m) (chS.wire m)
      let qO := qIff (chO.wire (s + m + 1)) sO
      let qS := qIff (chS.wire (m + 1)) sS'
      have hsO_qf := isQFree_bvLeStepForm (isQFree_bitAt hu (s + m)) (isQFree_bitAt hv (s + m))
        (chO.wire_atom (s + m) (Nat.le_of_lt hsm)).1
      have hsS_qf := isQFree_bvLeStepForm (isQFree_bitAt hu (s + m)) (isQFree_bitAt hv (s + m))
        (chS.wire_atom m (Nat.le_of_lt hm)).1
      have hsS'_qf := isQFree_bvLeStepForm (isQFree_bitAt hu' m) (isQFree_bitAt hv' m)
        (chS.wire_atom m (Nat.le_of_lt hm)).1
      have hsO_sz := qSize_bvLeStepForm (qSize_bitAt hu (s + m)) (qSize_bitAt hv (s + m))
        (chO.wire_atom (s + m) (Nat.le_of_lt hsm)).2
      have hsS_sz := qSize_bvLeStepForm (qSize_bitAt hu (s + m)) (qSize_bitAt hv (s + m))
        (chS.wire_atom m (Nat.le_of_lt hm)).2
      have hsS'_sz := qSize_bvLeStepForm (qSize_bitAt hu' m) (qSize_bitAt hv' m)
        (chS.wire_atom m (Nat.le_of_lt hm)).2
      have hImpQF : IsQFree (.imp sO sS) = true := by
        simp only [IsQFree, noQuant, lcQ, Bool.and_eq_true] at hsO_qf hsS_qf ⊢
        exact ⟨⟨hsO_qf.1, hsS_qf.1⟩, ⟨hsO_qf.2, hsS_qf.2⟩⟩
      (chO.cutStep hu hv (s + m) hsm (fun _ h => List.mem_append_right _ h)
        (chS.cutStep hu' hv' m hm (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (g0StarBCutPolyGen 50 (isQFree_qIff hsS'_qf hsS_qf) (by simp only [qIff, qSize, hsS'_sz, hsS_sz]; omega)
            ((g0StarBRule (k := 5) ![bitAt u' m, bitAt v' m, bitAt u (s + m), bitAt v (s + m), chS.wire m]
              (fun r => by
                fin_cases r
                · exact isQFree_bitAt hu' m
                · exact isQFree_bitAt hv' m
                · exact isQFree_bitAt hu (s + m)
                · exact isQFree_bitAt hv (s + m)
                · exact (chS.wire_atom m (Nat.le_of_lt hm)).1)
              [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3)]
              (BoolForm.iff (bvLeStepBF (.var 0) (.var 1) (.var 4)) (bvLeStepBF (.var 2) (.var 3) (.var 4)))
              (qS :: qO :: (accumList F (m + 1) ++ Γ)) (F (m + 1) :: Δ') (by decide)
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hU m hm)))
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hV m hm))))
              1 (Nat.le_refl 1)
              (fun r => by
                fin_cases r
                · exact Nat.le_of_eq (qSize_bitAt hu' m)
                · exact Nat.le_of_eq (qSize_bitAt hv' m)
                · exact Nat.le_of_eq (qSize_bitAt hu (s + m))
                · exact Nat.le_of_eq (qSize_bitAt hv (s + m))
                · exact Nat.le_of_eq (chS.wire_atom m (Nat.le_of_lt hm)).2)
              (by decide) (by decide)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl <;> decide),
               by decide⟩).castR rfl)
            (g0StarBCutPolyGen 25 hImpQF
              (by simp only [qSize, show qSize sO = 11 from hsO_sz, show qSize sS = 11 from hsS_sz]; omega)
              ((g0StarBRule (k := 4) ![bitAt u (s + m), bitAt v (s + m), chO.wire (s + m), chS.wire m]
                (fun r => by
                  fin_cases r
                  · exact isQFree_bitAt hu (s + m)
                  · exact isQFree_bitAt hv (s + m)
                  · exact (chO.wire_atom (s + m) (Nat.le_of_lt hsm)).1
                  · exact (chS.wire_atom m (Nat.le_of_lt hm)).1)
                [.imp (.var 2) (.var 3)]
                (.imp (bvLeStepBF (.var 0) (.var 1) (.var 2)) (bvLeStepBF (.var 0) (.var 1) (.var 3)))
                (qIff sS' sS :: qS :: qO :: (accumList F (m + 1) ++ Γ)) (F (m + 1) :: Δ') (by decide)
                (fun g hg => by
                  rcases List.mem_singleton.mp hg with rfl
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ (by
                      change QForm.imp (chO.wire (s + m)) (chS.wire m) ∈ accumList F (m + 1)
                      rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m))))))
                1 (Nat.le_refl 1)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_of_eq (qSize_bitAt hu (s + m))
                  · exact Nat.le_of_eq (qSize_bitAt hv (s + m))
                  · exact Nat.le_of_eq (chO.wire_atom (s + m) (Nat.le_of_lt hsm)).2
                  · exact Nat.le_of_eq (chS.wire_atom m (Nat.le_of_lt hm)).2)
                (by decide) (by decide)
                ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR rfl)
              ((g0StarBRuleR (k := 5) ![chO.wire (s + m + 1), chS.wire (m + 1), sO, sS', sS]
                (fun r => by
                  fin_cases r
                  · exact (chO.wire_atom (s + m + 1) (Nat.succ_le_of_lt hsm)).1
                  · exact (chS.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
                  · exact hsO_qf
                  · exact hsS'_qf
                  · exact hsS_qf)
                [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3),
                 BoolForm.iff (.var 3) (.var 4), .imp (.var 2) (.var 4)]
                (.imp (.var 0) (.var 1))
                (QForm.imp sO sS :: qIff sS' sS :: qS :: qO :: (accumList F (m + 1) ++ Γ)) Δ' (by decide)
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                  · exact List.mem_cons_of_mem _ List.mem_cons_self
                  · exact List.mem_cons_self)
                11 (by omega)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_trans (Nat.le_of_eq (chO.wire_atom (s + m + 1) (Nat.succ_le_of_lt hsm)).2) (by decide)
                  · exact Nat.le_trans (Nat.le_of_eq (chS.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by decide)
                  · exact Nat.le_of_eq hsO_sz
                  · exact Nat.le_of_eq hsS'_sz
                  · exact Nat.le_of_eq hsS_sz)
                (by decide) (by decide)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
                (by apply congrArg (· :: Δ'); rw [hFm1]; rfl)))))).mono (polyCost_mono (by omega) _ _))).castR
      (by simp only [F, Nat.min_self])
    |>.mono (polyCost_mono (chainLoop_coeff_le2 N (P₁ + P₂ + 8450) 3 P₁ P₂ 8500 (by omega)) Γ Δ)

/-- Exclusive-OR formula `(a ∧ ¬b) ∨ (¬a ∧ b)`. -/
def qXor (a b : QForm) : QForm :=
  .or (.and a (.neg b)) (.and (.neg a) b)

/-- Schematic `BoolForm` version of `qXor`. -/
def qXorBF {k : Nat} (a b : BoolForm k) : BoolForm k :=
  .or (.and a (.neg b)) (.and (.neg a) b)

/-- `qXorBF` instantiates definitionally to `qXor`. -/
@[simp] theorem inst_qXorBF {k : Nat} (xs : Fin k → QForm) (a b : BoolForm k) :
    (qXorBF a b).inst xs = qXor (a.inst xs) (b.inst xs) := rfl

/-- `qXor` is quantifier-free for quantifier-free inputs. -/
theorem isQFree_qXor {a b : QForm} (ha : IsQFree a = true) (hb : IsQFree b = true) :
    IsQFree (qXor a b) = true := by
  simp only [qXor, IsQFree, noQuant, lcQ, Bool.and_eq_true] at ha hb ⊢
  exact ⟨⟨⟨ha.1, hb.1⟩, ⟨ha.1, hb.1⟩⟩, ⟨⟨ha.2, hb.2⟩, ⟨ha.2, hb.2⟩⟩⟩

/-- `qXor` size identity. -/
theorem qSize_qXor (a b : QForm) : qSize (qXor a b) = 2 * qSize a + 2 * qSize b + 5 := by
  simp only [qXor, qSize]; omega

/-- Prefix-AND carry formula `u_0 ∧ u_1 ∧ ... ∧ u_{k-1}` (with `andPrefix u 0 = ⊤`), encoding the
incoming ripple carry at bit `k` of `u + 1` with zero auxiliary circuit wires. -/
def andPrefix {W : Nat} (u : BitVecQ W) : Nat → QForm
  | 0 => .top
  | k + 1 => .and (andPrefix u k) (bitAt u k)

/-- `andPrefix u k` is quantifier-free for atomic `u`. -/
theorem isQFree_andPrefix {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u) :
    ∀ k, IsQFree (andPrefix u k) = true
  | 0 => rfl
  | k + 1 => by
      have h1 := isQFree_andPrefix hu k
      have h2 := isQFree_bitAt hu k
      simp only [andPrefix, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- Exact formula size `qSize (andPrefix u k) = 2 * k + 1` for atomic `u`. -/
theorem qSize_andPrefix {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u) :
    ∀ k, qSize (andPrefix u k) = 2 * k + 1
  | 0 => rfl
  | k + 1 => by
      simp only [andPrefix, qSize, qSize_andPrefix hu k, qSize_bitAt hu k]; omega

/-- Bit-`k` ripple-carry successor equation `y_k ↔ (u_k ⊕ andPrefix u k)`. -/
def bvSuccBit {W₁ W₂ : Nat} (u : BitVecQ W₁) (y : BitVecQ W₂) (k : Nat) : QForm :=
  qIff (bitAt y k) (qXor (bitAt u k) (andPrefix u k))

/-- Preceding bit of `u` shifted up by 1 with `⊤` at position `0` (the bit pattern of `s1 u`). -/
def bitPrevTop {W : Nat} (u : BitVecQ W) (k : Nat) : QForm :=
  match k with
  | 0 => .top
  | j + 1 => bitAt u j

/-- `bitPrevTop u k` is quantifier-free for atomic `u`. -/
theorem isQFree_bitPrevTop {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u) (k : Nat) :
    IsQFree (bitPrevTop u k) = true := by
  cases k with
  | zero => rfl
  | succ j => exact isQFree_bitAt hu j

/-- `bitPrevTop u k` has `qSize = 1` for atomic `u`. -/
theorem qSize_bitPrevTop {W : Nat} {u : BitVecQ W} (hu : BitVecAtom u) (k : Nat) :
    qSize (bitPrevTop u k) = 1 := by
  cases k with
  | zero => rfl
  | succ j => exact qSize_bitAt hu j

/-- `u + 1 ≤ s1 u` (`succ_le_s1`): if `y` satisfies `bvSuccBit u y k`, `v_k ↔ bitPrevTop u k`
for all `k < N`, and `W_u < N`, then `ch.wire N` holds in `G_0^*`. -/
def g0StarB_succ_le_s1 {W₁ W₂ W₃ N PStep : Nat} {u : BitVecQ W₁} {y : BitVecQ W₂} {v : BitVecQ W₃}
    (hu : BitVecAtom u) (hy : BitVecAtom y) (hv : BitVecAtom v) {Γ Δ : List QForm}
    (ch : LeChain Γ y v N PStep) (hW₁ : W₁ < N)
    (hSucc : ∀ k < N, bvSuccBit u y k ∈ Γ)
    (hS1 : ∀ k < N, qIff (bitAt v k) (bitPrevTop u k) ∈ Γ) :
    GStarBounded 0 Γ (ch.wire N :: Δ)
      (polyCost ((N + 1) * (PStep + 850 * N + 3200) + PStep + 1700 * N + 5000) Γ Δ) := by
  let F : Nat → QForm := fun k =>
    .and (.imp (andPrefix u k) (bitPrevTop u k))
      (.imp (.or (.neg (bitPrevTop u k)) (andPrefix u k)) (ch.wire (Nat.min k N)))
  have hQF : ∀ k, IsQFree (F k) = true := fun k => by
    have h1 := isQFree_andPrefix hu k
    have h2 := isQFree_bitPrevTop hu k
    have h3 := (ch.wire_atom _ (Nat.min_le_right k N)).1
    simp only [F, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 h3 ⊢
    exact ⟨⟨⟨h1.1, h2.1⟩, ⟨⟨h2.1, h1.1⟩, h3.1⟩⟩, ⟨⟨h1.2, h2.2⟩, ⟨⟨h2.2, h1.2⟩, h3.2⟩⟩⟩
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 4 * N + 10 := fun k hk => by
    simp only [F, qSize, qSize_andPrefix hu k, qSize_bitPrevTop hu k,
      (ch.wire_atom _ (Nat.min_le_right k N)).2]; omega
  let dLoop := g0StarB_chainLoop F hQF (PStep + 800 * N + 3000) (4 * N + 10) N hSz Γ (ch.wire N :: Δ)
    (fun Δ' =>
      have hF0 : F 0 = .and (.imp .top .top) (.imp (.or (.neg .top) .top) (ch.wire 0)) := by
        simp only [F, andPrefix, bitPrevTop, Nat.zero_min]
      (ch.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 1) ![ch.wire 0]
          (fun r => by fin_cases r; exact (ch.wire_atom 0 (Nat.zero_le _)).1)
          [BoolForm.iff (.var 0) .top]
          (.and (.imp .top .top) (.imp (.or (.neg .top) .top) (.var 0)))
          (qIff (ch.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1) (fun r => by fin_cases r; exact Nat.le_of_eq (ch.wire_atom 0 (Nat.zero_le _)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
          (by apply congrArg (· :: Δ'); rw [hF0]; rfl))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = .and (.imp (andPrefix u m) (bitPrevTop u m))
          (.imp (.or (.neg (bitPrevTop u m)) (andPrefix u m)) (ch.wire m)) := by
        simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) = .and (.imp (.and (andPrefix u m) (bitAt u m)) (bitAt u m))
          (.imp (.or (.neg (bitAt u m)) (.and (andPrefix u m) (bitAt u m))) (ch.wire (m + 1))) := by
        simp only [F, andPrefix, bitPrevTop, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      let qStep := qIff (ch.wire (m + 1)) (bvLeStepForm (bitAt y m) (bitAt v m) (ch.wire m))
      let qSub := qIff (ch.wire (m + 1)) (bvLeStepForm (bitAt y m) (bitPrevTop u m) (ch.wire m))
      have hSubQF : IsQFree qSub = true :=
        isQFree_qIff (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
          (isQFree_bvLeStepForm (isQFree_bitAt hy m) (isQFree_bitPrevTop hu m) (ch.wire_atom m (Nat.le_of_lt hm)).1)
      have hSubSz : qSize qSub ≤ 30 := by
        simp only [qSub, qIff, qSize, (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2,
          qSize_bvLeStepForm (qSize_bitAt hy m) (qSize_bitPrevTop hu m) (ch.wire_atom m (Nat.le_of_lt hm)).2]; omega
      (ch.cutStep hy hv m hm (fun _ h => List.mem_append_right _ h)
        (g0StarBCutPolyGen 30 hSubQF hSubSz
          ((g0StarBRule (k := 5) ![ch.wire (m + 1), bitAt y m, bitAt v m, ch.wire m, bitPrevTop u m]
            (fun r => by
              fin_cases r
              · exact (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
              · exact isQFree_bitAt hy m
              · exact isQFree_bitAt hv m
              · exact (ch.wire_atom m (Nat.le_of_lt hm)).1
              · exact isQFree_bitPrevTop hu m)
            [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)), BoolForm.iff (.var 2) (.var 4)]
            (BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 4) (.var 3)))
            (qStep :: (accumList F (m + 1) ++ Γ)) (F (m + 1) :: Δ') (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ (hS1 m hm)))
            1 (Nat.le_refl 1)
            (fun r => by
              fin_cases r
              · exact Nat.le_of_eq (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2
              · exact Nat.le_of_eq (qSize_bitAt hy m)
              · exact Nat.le_of_eq (qSize_bitAt hv m)
              · exact Nat.le_of_eq (ch.wire_atom m (Nat.le_of_lt hm)).2
              · exact Nat.le_of_eq (qSize_bitPrevTop hu m))
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> decide),
             by decide⟩).castR rfl)
          ((g0StarBRuleR (k := 6) ![ch.wire (m + 1), bitAt y m, bitPrevTop u m, ch.wire m, bitAt u m, andPrefix u m]
            (fun r => by
              fin_cases r
              · exact (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
              · exact isQFree_bitAt hy m
              · exact isQFree_bitPrevTop hu m
              · exact (ch.wire_atom m (Nat.le_of_lt hm)).1
              · exact isQFree_bitAt hu m
              · exact isQFree_andPrefix hu m)
            [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
             BoolForm.iff (.var 1) (qXorBF (.var 4) (.var 5)),
             .and (.imp (.var 5) (.var 2)) (.imp (.or (.neg (.var 2)) (.var 5)) (.var 3))]
            (.and (.imp (.and (.var 5) (.var 4)) (.var 4))
              (.imp (.or (.neg (.var 4)) (.and (.var 5) (.var 4))) (.var 0)))
            (qSub :: qStep :: (accumList F (m + 1) ++ Γ)) Δ' (by decide)
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (hSucc m hm)))
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (by
                  change QForm.and (.imp (andPrefix u m) (bitPrevTop u m))
                    (.imp (.or (.neg (bitPrevTop u m)) (andPrefix u m)) (ch.wire m)) ∈ accumList F (m + 1)
                  rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m)))))
            (2 * N + 1) (by omega)
            (fun r => by
              fin_cases r
              · exact Nat.le_trans (Nat.le_of_eq (ch.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by omega)
              · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hy m)) (by omega)
              · exact Nat.le_trans (Nat.le_of_eq (qSize_bitPrevTop hu m)) (by omega)
              · exact Nat.le_trans (Nat.le_of_eq (ch.wire_atom m (Nat.le_of_lt hm)).2) (by omega)
              · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hu m)) (by omega)
              · exact Nat.le_trans (Nat.le_of_eq (qSize_andPrefix hu m)) (by omega))
            (by decide) (by decide)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl | rfl <;> decide), by decide⟩).castRPoly
            (by apply congrArg (· :: Δ'); rw [hFm1]; rfl)))).mono (polyCost_mono (by omega) _ _))
  have hPrevN : bitPrevTop u N = .bot := by
    have hEq : N = (N - 1) + 1 := by omega
    rw [hEq]; simp only [bitPrevTop, bitAt, show ¬(N - 1 < W₁) by omega, ↓reduceDIte]
  have hFN : F N = .and (.imp (andPrefix u N) .bot)
      (.imp (.or (.neg .bot) (andPrefix u N)) (ch.wire N)) := by
    simp only [F, hPrevN, Nat.min_self]
  let dEnd : GStarBounded 0 (F N :: Γ) (ch.wire N :: Δ) (polyCost (400 * (2 * N + 1) + 1000) (F N :: Γ) Δ) :=
    g0StarBRule (k := 2) ![ch.wire N, andPrefix u N]
      (fun r => by
        fin_cases r
        · exact (ch.wire_atom N (Nat.le_refl N)).1
        · exact isQFree_andPrefix hu N)
      [.and (.imp (.var 1) .bot) (.imp (.or (.neg .bot) (.var 1)) (.var 0))] (.var 0)
      (F N :: Γ) Δ (by decide)
      (fun g hg => by
        rcases List.mem_singleton.mp hg with rfl
        change QForm.and (.imp (andPrefix u N) .bot) (.imp (.or (.neg .bot) (andPrefix u N)) (ch.wire N)) ∈ F N :: Γ
        rw [← hFN]; exact List.mem_cons_self)
      (2 * N + 1) (by omega)
      (fun r => by
        fin_cases r
        · exact Nat.le_trans (Nat.le_of_eq (ch.wire_atom N (Nat.le_refl N)).2) (by omega)
        · exact Nat.le_of_eq (qSize_andPrefix hu N))
      (by decide) (by decide)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
  let dFin := g0StarBCutPolyGen (4 * N + 10) (hQF N) (hSz N (Nat.le_refl N))
    (dLoop.mono (polyCost_mono (chainLoop_coeff_le2 N (PStep + 800 * N + 3000) (4 * N + 10)
      PStep (850 * N) 3200 (by omega)) Γ (ch.wire N :: Δ)))
    (dEnd.mono (polyCost_mono_consR _ _ _ _))
  refine dFin.mono ?_
  clear dFin dEnd dLoop
  have hExt := polyCost_ext
    (P₁ := ((N + 1) * (PStep + 850 * N + 3200) + PStep + 850 * N + 3200) +
      (400 * (2 * N + 1) + 1000) + (4 * N + 10) + 5)
    (P₂ := (N + 1) * (PStep + 850 * N + 3200) + PStep + 1700 * N + 5000) (K := 1) (Q := 1) Γ Δ [] [ch.wire N]
    (by simp) (by simp only [qListSize, (ch.wire_atom N (Nat.le_refl N)).2]; omega)
    (by omega) (by omega)
  simp only [List.nil_append, List.cons_append] at hExt
  exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

/-- Successor monotonicity `u₁ ≤ u₂ → u₁ + 1 ≤ u₂ + 1` in `G_0^*` (assuming `W_u2 < N` so no
carry overflows bit `N`). -/
def g0StarB_succ_mono {W₁ W₂ W₃ W₄ N P₁ P₂ : Nat}
    {u₁ : BitVecQ W₁} {u₂ : BitVecQ W₂} {y₁ : BitVecQ W₃} {y₂ : BitVecQ W₄}
    (hu₁ : BitVecAtom u₁) (hu₂ : BitVecAtom u₂) (hy₁ : BitVecAtom y₁) (hy₂ : BitVecAtom y₂)
    {Γ Δ : List QForm} (chU : LeChain Γ u₁ u₂ N P₁) (chY : LeChain Γ y₁ y₂ N P₂)
    (hW₂ : W₂ < N)
    (hS1 : ∀ k < N, bvSuccBit u₁ y₁ k ∈ Γ) (hS2 : ∀ k < N, bvSuccBit u₂ y₂ k ∈ Γ) :
    GStarBounded 0 Γ (.imp (chU.wire N) (chY.wire N) :: Δ)
      (polyCost ((N + 1) * (P₁ + P₂ + 13000 * N + 50000) + P₁ + P₂ + 14000 * N + 52000) Γ Δ) := by
  let F : Nat → QForm := fun k =>
    .and (.imp (.and (chU.wire (Nat.min k N)) (andPrefix u₁ k)) (andPrefix u₂ k))
      (.imp (.or (andPrefix u₁ k) (.and (chU.wire (Nat.min k N)) (.neg (andPrefix u₂ k))))
        (chY.wire (Nat.min k N)))
  have hQF : ∀ k, IsQFree (F k) = true := fun k => by
    have h1 := (chU.wire_atom _ (Nat.min_le_right k N)).1
    have h2 := (chY.wire_atom _ (Nat.min_le_right k N)).1
    have h3 := isQFree_andPrefix hu₁ k
    have h4 := isQFree_andPrefix hu₂ k
    simp only [F, IsQFree, noQuant, lcQ, Bool.and_eq_true] at h1 h2 h3 h4 ⊢
    exact ⟨⟨⟨⟨h1.1, h3.1⟩, h4.1⟩, ⟨⟨h3.1, ⟨h1.1, h4.1⟩⟩, h2.1⟩⟩,
           ⟨⟨⟨h1.2, h3.2⟩, h4.2⟩, ⟨⟨h3.2, ⟨h1.2, h4.2⟩⟩, h2.2⟩⟩⟩
  have hSz : ∀ k ≤ N, qSize (F k) ≤ 8 * N + 16 := fun k hk => by
    simp only [F, qSize, (chU.wire_atom _ (Nat.min_le_right k N)).2,
      (chY.wire_atom _ (Nat.min_le_right k N)).2, qSize_andPrefix hu₁ k, qSize_andPrefix hu₂ k]; omega
  let dLoop := g0StarB_chainLoop F hQF (P₁ + P₂ + 12500 * N + 48000) (8 * N + 16) N hSz Γ
    (.imp (chU.wire N) (chY.wire N) :: Δ)
    (fun Δ' =>
      have hF0 : F 0 = .and (.imp (.and (chU.wire 0) .top) .top)
          (.imp (.or .top (.and (chU.wire 0) (.neg .top))) (chY.wire 0)) := by
        simp only [F, andPrefix, Nat.zero_min]
      (chY.cutBase (fun _ h => h)
        ((g0StarBRuleR (k := 2) ![chU.wire 0, chY.wire 0]
          (fun r => by
            fin_cases r
            · exact (chU.wire_atom 0 (Nat.zero_le _)).1
            · exact (chY.wire_atom 0 (Nat.zero_le _)).1)
          [BoolForm.iff (.var 1) .top]
          (.and (.imp (.and (.var 0) .top) .top) (.imp (.or .top (.and (.var 0) (.neg .top))) (.var 1)))
          (qIff (chY.wire 0) .top :: Γ) Δ' (by decide)
          (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
          1 (Nat.le_refl 1)
          (fun r => by
            fin_cases r
            · exact Nat.le_of_eq (chU.wire_atom 0 (Nat.zero_le _)).2
            · exact Nat.le_of_eq (chY.wire_atom 0 (Nat.zero_le _)).2)
          (by decide) (by decide)
          ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castRPoly
          (by apply congrArg (· :: Δ'); rw [hF0]; rfl))).mono (polyCost_mono (by omega) _ _))
    (fun m hm Δ' =>
      have hFm : F m = .and (.imp (.and (chU.wire m) (andPrefix u₁ m)) (andPrefix u₂ m))
          (.imp (.or (andPrefix u₁ m) (.and (chU.wire m) (.neg (andPrefix u₂ m)))) (chY.wire m)) := by
        simp only [F, Nat.min_eq_left (Nat.le_of_lt hm)]
      have hFm1 : F (m + 1) =
          .and (.imp (.and (chU.wire (m + 1)) (.and (andPrefix u₁ m) (bitAt u₁ m)))
            (.and (andPrefix u₂ m) (bitAt u₂ m)))
          (.imp (.or (.and (andPrefix u₁ m) (bitAt u₁ m))
            (.and (chU.wire (m + 1)) (.neg (.and (andPrefix u₂ m) (bitAt u₂ m)))))
            (chY.wire (m + 1))) := by
        simp only [F, andPrefix, Nat.min_eq_left (Nat.succ_le_of_lt hm)]
      let c1 := andPrefix u₁ m
      let c2 := andPrefix u₂ m
      let b1 := qXor (bitAt u₁ m) c1
      let b2 := qXor (bitAt u₂ m) c2
      let cond := QForm.or (.and c1 (bitAt u₁ m)) (.and (chU.wire (m + 1)) (.neg (.and c2 (bitAt u₂ m))))
      let p2 := QForm.or c1 (.and (chU.wire m) (.neg c2))
      let H1 := QForm.imp (.and (chU.wire (m + 1)) (.and c1 (bitAt u₁ m))) (.and c2 (bitAt u₂ m))
      let H2 := QForm.imp cond (.or (.neg b1) b2)
      let H3 := QForm.imp cond (.or (.and (.neg b1) b2) p2)
      let H4 := QForm.imp cond (bvLeStepForm (bitAt y₁ m) (bitAt y₂ m) p2)
      let H5 := QForm.imp cond (chY.wire (m + 1))
      let qU := qIff (chU.wire (m + 1)) (bvLeStepForm (bitAt u₁ m) (bitAt u₂ m) (chU.wire m))
      let qY := qIff (chY.wire (m + 1)) (bvLeStepForm (bitAt y₁ m) (bitAt y₂ m) (chY.wire m))
      let Γ0 := qY :: qU :: (accumList F (m + 1) ++ Γ)
      have hC1q := isQFree_andPrefix hu₁ m
      have hC2q := isQFree_andPrefix hu₂ m
      have hB1q := isQFree_qXor (isQFree_bitAt hu₁ m) hC1q
      have hB2q := isQFree_qXor (isQFree_bitAt hu₂ m) hC2q
      have hU1q := (chU.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
      have hU0q := (chU.wire_atom m (Nat.le_of_lt hm)).1
      have hY1q := (chY.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).1
      have hY0q := (chY.wire_atom m (Nat.le_of_lt hm)).1
      have hCondQ : IsQFree cond = true := by
        have ha := isQFree_bitAt hu₁ m; have hb := isQFree_bitAt hu₂ m
        simp only [cond, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hC1q hC2q hU1q ha hb ⊢
        exact ⟨⟨⟨hC1q.1, ha.1⟩, ⟨hU1q.1, ⟨hC2q.1, hb.1⟩⟩⟩, ⟨⟨hC1q.2, ha.2⟩, ⟨hU1q.2, ⟨hC2q.2, hb.2⟩⟩⟩⟩
      have hP2Q : IsQFree p2 = true := by
        simp only [p2, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hC1q hC2q hU0q ⊢
        exact ⟨⟨hC1q.1, ⟨hU0q.1, hC2q.1⟩⟩, ⟨hC1q.2, ⟨hU0q.2, hC2q.2⟩⟩⟩
      have hH1Q : IsQFree H1 = true := by
        have ha := isQFree_bitAt hu₁ m; have hb := isQFree_bitAt hu₂ m
        simp only [H1, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hC1q hC2q hU1q ha hb ⊢
        exact ⟨⟨⟨hU1q.1, ⟨hC1q.1, ha.1⟩⟩, ⟨hC2q.1, hb.1⟩⟩, ⟨⟨hU1q.2, ⟨hC1q.2, ha.2⟩⟩, ⟨hC2q.2, hb.2⟩⟩⟩
      have hH2Q : IsQFree H2 = true := by
        simp only [H2, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hCondQ hB1q hB2q ⊢
        exact ⟨⟨hCondQ.1, ⟨hB1q.1, hB2q.1⟩⟩, ⟨hCondQ.2, ⟨hB1q.2, hB2q.2⟩⟩⟩
      have hH3Q : IsQFree H3 = true := by
        simp only [H3, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hCondQ hB1q hB2q hP2Q ⊢
        exact ⟨⟨hCondQ.1, ⟨⟨hB1q.1, hB2q.1⟩, hP2Q.1⟩⟩, ⟨hCondQ.2, ⟨⟨hB1q.2, hB2q.2⟩, hP2Q.2⟩⟩⟩
      have hH4Q : IsQFree H4 = true := by
        have hs := isQFree_bvLeStepForm (isQFree_bitAt hy₁ m) (isQFree_bitAt hy₂ m) hP2Q
        simp only [H4, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hCondQ hs ⊢
        exact ⟨⟨hCondQ.1, hs.1⟩, ⟨hCondQ.2, hs.2⟩⟩
      have hH5Q : IsQFree H5 = true := by
        simp only [H5, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hCondQ hY1q ⊢
        exact ⟨⟨hCondQ.1, hY1q.1⟩, ⟨hCondQ.2, hY1q.2⟩⟩
      have hC1s : qSize c1 ≤ 2 * N + 1 := by simp only [c1, qSize_andPrefix hu₁ m]; omega
      have hC2s : qSize c2 ≤ 2 * N + 1 := by simp only [c2, qSize_andPrefix hu₂ m]; omega
      have hB1s : qSize b1 ≤ 4 * N + 15 := by simp only [b1, qSize_qXor, qSize_bitAt hu₁ m]; omega
      have hB2s : qSize b2 ≤ 4 * N + 15 := by simp only [b2, qSize_qXor, qSize_bitAt hu₂ m]; omega
      have hCondS : qSize cond ≤ 4 * N + 15 := by
        simp only [cond, qSize, (chU.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2,
          qSize_bitAt hu₁ m, qSize_bitAt hu₂ m]; omega
      have hP2S : qSize p2 ≤ 4 * N + 15 := by
        simp only [p2, qSize, (chU.wire_atom m (Nat.le_of_lt hm)).2]; omega
      have hH1S : qSize H1 ≤ 8 * N + 20 := by
        simp only [H1, qSize, (chU.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2,
          qSize_bitAt hu₁ m, qSize_bitAt hu₂ m]; omega
      have hH2S : qSize H2 ≤ 12 * N + 50 := by simp only [H2, qSize]; omega
      have hH3S : qSize H3 ≤ 16 * N + 65 := by simp only [H3, qSize]; omega
      have hH4S : qSize H4 ≤ 10 * N + 50 := by
        simp only [H4, bvLeStepForm, qSize, qSize_bitAt hy₁ m, qSize_bitAt hy₂ m]; omega
      have hH5S : qSize H5 ≤ 8 * N + 20 := by
        simp only [H5, qSize, (chY.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2]; omega
      let xs6 : Fin 6 → QForm := ![chU.wire (m + 1), bitAt u₁ m, bitAt u₂ m, chU.wire m, c1, c2]
      have hxs6Q : ∀ r, IsQFree (xs6 r) = true := fun r => by
        fin_cases r
        · exact hU1q
        · exact isQFree_bitAt hu₁ m
        · exact isQFree_bitAt hu₂ m
        · exact hU0q
        · exact hC1q
        · exact hC2q
      have hxs6S : ∀ r, qSize (xs6 r) ≤ 2 * N + 1 := fun r => by
        fin_cases r
        · exact Nat.le_trans (Nat.le_of_eq (chU.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hu₁ m)) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hu₂ m)) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (chU.wire_atom m (Nat.le_of_lt hm)).2) (by omega)
        · exact hC1s
        · exact hC2s
      let condBF : BoolForm 6 :=
        .or (.and (.var 4) (.var 1)) (.and (.var 0) (.neg (.and (.var 5) (.var 2))))
      let p2BF : BoolForm 6 := .or (.var 4) (.and (.var 3) (.neg (.var 5)))
      let fmBF : BoolForm 6 :=
        .and (.imp (.and (.var 3) (.var 4)) (.var 5)) (.imp p2BF (.var 3))
      -- Note: H1, H2, H3 only need the first conjunct of F m: `(chU.wire m ∧ c1) → c2`!
      let fm1BF : BoolForm 6 := .imp (.and (.var 3) (.var 4)) (.var 5)
      let stepUBF : BoolForm 6 := BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3))
      have hFmMem : QForm.and (.imp (.and (chU.wire m) c1) c2) (.imp p2 (chY.wire m)) ∈ accumList F (m + 1) := by
        rw [← hFm]; exact mem_accumList_of_lt F (Nat.lt_succ_self m)
      -- Split F m into its two conjuncts via a tiny 0-cost cut of `fm1`? Better: cut `H1` directly from `F m`!
      -- Wait: `F m` mentions `chY.wire m`, so cut `fm1 := (chU.wire m ∧ c1) → c2` and `fm2 := p2 → chY.wire m` first!
      let fm1 := QForm.imp (.and (chU.wire m) c1) c2
      let fm2 := QForm.imp p2 (chY.wire m)
      have hfm1Q : IsQFree fm1 = true := by
        simp only [fm1, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hU0q hC1q hC2q ⊢
        exact ⟨⟨⟨hU0q.1, hC1q.1⟩, hC2q.1⟩, ⟨⟨hU0q.2, hC1q.2⟩, hC2q.2⟩⟩
      have hfm2Q : IsQFree fm2 = true := by
        simp only [fm2, IsQFree, noQuant, lcQ, Bool.and_eq_true] at hP2Q hY0q ⊢
        exact ⟨⟨hP2Q.1, hY0q.1⟩, ⟨hP2Q.2, hY0q.2⟩⟩
      have hfm1S : qSize fm1 ≤ 4 * N + 15 := by
        simp only [fm1, qSize, (chU.wire_atom m (Nat.le_of_lt hm)).2]; omega
      have hfm2S : qSize fm2 ≤ 4 * N + 20 := by
        simp only [fm2, qSize, (chY.wire_atom m (Nat.le_of_lt hm)).2]; omega
      (chU.cutStep hu₁ hu₂ m hm (fun _ h => List.mem_append_right _ h)
        (chY.cutStep hy₁ hy₂ m hm (fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ h))
          (g0StarBCutPolyGen (4 * N + 15) hfm1Q hfm1S
            ((g0StarBRule (k := 2) ![fm1, fm2] (fun r => by fin_cases r <;> [exact hfm1Q; exact hfm2Q])
              [.and (.var 0) (.var 1)] (.var 0) Γ0 (F (m + 1) :: Δ') (by decide)
              (fun g hg => by
                rcases List.mem_singleton.mp hg with rfl
                exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hFmMem)))
              (4 * N + 20) (by omega)
              (fun r => by
                fin_cases r
                · exact Nat.le_trans hfm1S (by omega)
                · exact hfm2S)
              (by decide) (by decide)
              ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR rfl)
            (g0StarBCutPolyGen (4 * N + 20) hfm2Q hfm2S
              ((g0StarBRule (k := 2) ![fm1, fm2] (fun r => by fin_cases r <;> [exact hfm1Q; exact hfm2Q])
                [.and (.var 0) (.var 1)] (.var 1) (fm1 :: Γ0) (F (m + 1) :: Δ') (by decide)
                (fun g hg => by
                  rcases List.mem_singleton.mp hg with rfl
                  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (List.mem_append_left _ hFmMem))))
                (4 * N + 20) (by omega)
                (fun r => by
                  fin_cases r
                  · exact Nat.le_trans hfm1S (by omega)
                  · exact hfm2S)
                (by decide) (by decide)
                ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩).castR rfl)
              (g0StarBCutPolyGen (8 * N + 20) hH1Q hH1S
                ((g0StarBRule (k := 6) xs6 hxs6Q [stepUBF, fm1BF]
                  (.imp (.and (.var 0) (.and (.var 4) (.var 1))) (.and (.var 5) (.var 2)))
                  (fm2 :: fm1 :: Γ0) (F (m + 1) :: Δ') (by decide)
                  (fun g hg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl
                    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    · exact List.mem_cons_of_mem _ List.mem_cons_self)
                  (2 * N + 1) (by omega) hxs6S (by decide) (by decide)
                  ⟨(fun g hg => by
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                    rcases hg with rfl | rfl <;> decide),
                   by decide⟩).castR rfl)
                (g0StarBCutPolyGen (12 * N + 50) hH2Q hH2S
                  ((g0StarBRule (k := 6) xs6 hxs6Q [stepUBF, fm1BF]
                    (.imp condBF (.or (.neg (qXorBF (.var 1) (.var 4))) (qXorBF (.var 2) (.var 5))))
                    (H1 :: fm2 :: fm1 :: Γ0) (F (m + 1) :: Δ') (by decide)
                    (fun g hg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                    (2 * N + 1) (by omega) hxs6S (by decide) (by decide)
                    ⟨(fun g hg => by
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                      rcases hg with rfl | rfl <;> decide),
                     by decide⟩).castR rfl)
                  (g0StarBCutPolyGen (16 * N + 65) hH3Q hH3S
                    ((g0StarBRule (k := 6) xs6 hxs6Q [stepUBF, fm1BF]
                      (.imp condBF (.or (.and (.neg (qXorBF (.var 1) (.var 4))) (qXorBF (.var 2) (.var 5))) p2BF))
                      (H2 :: H1 :: fm2 :: fm1 :: Γ0) (F (m + 1) :: Δ') (by decide)
                      (fun g hg => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                        rcases hg with rfl | rfl
                        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
                        · exact List.mem_cons_of_mem _
                            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                      (2 * N + 1) (by omega) hxs6S (by decide) (by decide)
                      ⟨(fun g hg => by
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                        rcases hg with rfl | rfl <;> decide),
                       by decide⟩).castR rfl)
                    (g0StarBCutPolyGen (10 * N + 50) hH4Q hH4S
                      ((g0StarBRule (k := 6) ![bitAt y₁ m, bitAt y₂ m, b1, b2, cond, p2]
                        (fun r => by
                          fin_cases r
                          · exact isQFree_bitAt hy₁ m
                          · exact isQFree_bitAt hy₂ m
                          · exact hB1q
                          · exact hB2q
                          · exact hCondQ
                          · exact hP2Q)
                        [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 3),
                         .imp (.var 4) (.or (.neg (.var 2)) (.var 3)),
                         .imp (.var 4) (.or (.and (.neg (.var 2)) (.var 3)) (.var 5))]
                        (.imp (.var 4) (bvLeStepBF (.var 0) (.var 1) (.var 5)))
                        (H3 :: H2 :: H1 :: fm2 :: fm1 :: Γ0) (F (m + 1) :: Δ') (by decide)
                        (fun g hg => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                          rcases hg with rfl | rfl | rfl | rfl
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                (List.mem_cons_of_mem _ (List.mem_append_right _ (hS1 m hm))))))))
                          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                (List.mem_cons_of_mem _ (List.mem_append_right _ (hS2 m hm))))))))
                          · exact List.mem_cons_of_mem _ List.mem_cons_self
                          · exact List.mem_cons_self)
                        (4 * N + 15) (by omega)
                        (fun r => by
                          fin_cases r
                          · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hy₁ m)) (by omega)
                          · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hy₂ m)) (by omega)
                          · exact hB1s
                          · exact hB2s
                          · exact hCondS
                          · exact hP2S)
                        (by decide) (by decide)
                        ⟨(fun g hg => by
                          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                          rcases hg with rfl | rfl | rfl | rfl <;> decide),
                         by decide⟩).castR rfl)
                      (g0StarBCutPolyGen (8 * N + 20) hH5Q hH5S
                        ((g0StarBRule (k := 6) ![chY.wire (m + 1), bitAt y₁ m, bitAt y₂ m, chY.wire m, cond, p2]
                          (fun r => by
                            fin_cases r
                            · exact hY1q
                            · exact isQFree_bitAt hy₁ m
                            · exact isQFree_bitAt hy₂ m
                            · exact hY0q
                            · exact hCondQ
                            · exact hP2Q)
                          [BoolForm.iff (.var 0) (bvLeStepBF (.var 1) (.var 2) (.var 3)),
                           .imp (.var 5) (.var 3),
                           .imp (.var 4) (bvLeStepBF (.var 1) (.var 2) (.var 5))]
                          (.imp (.var 4) (.var 0))
                          (H4 :: H3 :: H2 :: H1 :: fm2 :: fm1 :: Γ0) (F (m + 1) :: Δ') (by decide)
                          (fun g hg => by
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                            rcases hg with rfl | rfl | rfl
                            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                                  (List.mem_cons_of_mem _ List.mem_cons_self)))))
                            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                            · exact List.mem_cons_self)
                          (4 * N + 15) (by omega)
                          (fun r => by
                            fin_cases r
                            · exact Nat.le_trans
                                (Nat.le_of_eq (chY.wire_atom (m + 1) (Nat.succ_le_of_lt hm)).2) (by omega)
                            · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hy₁ m)) (by omega)
                            · exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hy₂ m)) (by omega)
                            · exact Nat.le_trans (Nat.le_of_eq (chY.wire_atom m (Nat.le_of_lt hm)).2) (by omega)
                            · exact hCondS
                            · exact hP2S)
                          (by decide) (by decide)
                          ⟨(fun g hg => by
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                            rcases hg with rfl | rfl | rfl <;> decide),
                           by decide⟩).castR rfl)
                        ((g0StarBRuleR (k := 2) ![H1, H5] (fun r => by fin_cases r <;> [exact hH1Q; exact hH5Q])
                          [.var 0, .var 1] (.and (.var 0) (.var 1))
                          (H5 :: H4 :: H3 :: H2 :: H1 :: fm2 :: fm1 :: Γ0) Δ' (by decide)
                          (fun g hg => by
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                            rcases hg with rfl | rfl
                            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
                            · exact List.mem_cons_self)
                          (8 * N + 20) (by omega) (fun r => by fin_cases r <;> [exact hH1S; exact hH5S])
                          (by decide) (by decide)
                          ⟨(fun g hg => by
                            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                            rcases hg with rfl | rfl <;> decide),
                           by decide⟩).castRPoly
                          (by apply congrArg (· :: Δ'); rw [hFm1]; rfl))))))))))).mono
        (polyCost_mono (by omega) _ _))
  have hAndN : andPrefix u₂ N = .and (andPrefix u₂ (N - 1)) .bot := by
    have hEq : N = (N - 1) + 1 := by omega
    conv_lhs => rw [hEq]
    simp only [andPrefix, bitAt, show ¬(N - 1 < W₂) by omega, ↓reduceDIte]
  have hFN : F N = .and (.imp (.and (chU.wire N) (andPrefix u₁ N)) (.and (andPrefix u₂ (N - 1)) .bot))
      (.imp (.or (andPrefix u₁ N) (.and (chU.wire N) (.neg (.and (andPrefix u₂ (N - 1)) .bot)))) (chY.wire N)) := by
    simp only [F, hAndN, Nat.min_self]
  let dEnd : GStarBounded 0 (F N :: Γ) (.imp (chU.wire N) (chY.wire N) :: Δ)
      (polyCost (400 * (2 * N + 1) + 1000) (F N :: Γ) Δ) :=
    g0StarBRule (k := 4) ![chU.wire N, chY.wire N, andPrefix u₁ N, andPrefix u₂ (N - 1)]
      (fun r => by
        fin_cases r
        · exact (chU.wire_atom N (Nat.le_refl N)).1
        · exact (chY.wire_atom N (Nat.le_refl N)).1
        · exact isQFree_andPrefix hu₁ N
        · exact isQFree_andPrefix hu₂ (N - 1))
      [.and (.imp (.and (.var 0) (.var 2)) (.and (.var 3) .bot))
        (.imp (.or (.var 2) (.and (.var 0) (.neg (.and (.var 3) .bot)))) (.var 1))]
      (.imp (.var 0) (.var 1)) (F N :: Γ) Δ (by decide)
      (fun g hg => by
        rcases List.mem_singleton.mp hg with rfl
        change QForm.and (.imp (.and (chU.wire N) (andPrefix u₁ N)) (.and (andPrefix u₂ (N - 1)) .bot))
          (.imp (.or (andPrefix u₁ N) (.and (chU.wire N) (.neg (.and (andPrefix u₂ (N - 1)) .bot))))
            (chY.wire N)) ∈ F N :: Γ
        rw [← hFN]; exact List.mem_cons_self)
      (2 * N + 1) (by omega)
      (fun r => by
        fin_cases r
        · exact Nat.le_trans (Nat.le_of_eq (chU.wire_atom N (Nat.le_refl N)).2) (by omega)
        · exact Nat.le_trans (Nat.le_of_eq (chY.wire_atom N (Nat.le_refl N)).2) (by omega)
        · exact Nat.le_of_eq (qSize_andPrefix hu₁ N)
        · exact Nat.le_trans (Nat.le_of_eq (qSize_andPrefix hu₂ (N - 1))) (by omega))
      (by decide) (by decide)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; decide), by decide⟩
  let dFin := g0StarBCutPolyGen (8 * N + 16) (hQF N) (hSz N (Nat.le_refl N))
    (dLoop.mono (polyCost_mono (chainLoop_coeff_le3 N (P₁ + P₂ + 12500 * N + 48000) (8 * N + 16)
      P₁ P₂ (13000 * N) 50000 (by omega)) Γ (.imp (chU.wire N) (chY.wire N) :: Δ)))
    (dEnd.mono (polyCost_mono_consR _ _ _ _))
  refine dFin.mono ?_
  clear dFin dEnd dLoop
  have hExt := polyCost_ext
    (P₁ := ((N + 1) * (P₁ + P₂ + 13000 * N + 50000) + P₁ + P₂ + 13000 * N + 50000) +
      (400 * (2 * N + 1) + 1000) + (8 * N + 16) + 5)
    (P₂ := (N + 1) * (P₁ + P₂ + 13000 * N + 50000) + P₁ + P₂ + 14000 * N + 52000) (K := 1) (Q := 3)
    Γ Δ [] [.imp (chU.wire N) (chY.wire N)]
    (by simp)
    (by simp only [qListSize, qSize, (chU.wire_atom N (Nat.le_refl N)).2,
      (chY.wire_atom N (Nat.le_refl N)).2]; omega)
    (by omega) (by omega)
  simp only [List.nil_append, List.cons_append] at hExt
  exact Nat.le_trans hExt (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))

end PNP.S12ToG1Star
