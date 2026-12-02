/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DeepInferenceCalculusOfStructuresCore
import PNP.FregeTreeAndDepthCore
import PNP.MonotoneSequentMLKCore

/-!
# Bruscoli–Guglielmi (2009): Polynomial Equivalence `SKS ≡_p Frege` & `LK ≤_p SKS`

This module formalizes the bidirectional polynomial equivalence between the propositional Calculus
of Structures with atomic cut (`SKS`) and standard Hilbert-style Frege systems (`DAGFregeProof` and
`TreeFregeProof` from `PNP.FregeTreeAndDepthCore`), together with a direct polynomial compilation
from Gentzen's DAG sequent calculus (`LKProof` from `PNP.MonotoneSequentMLKCore`) into `SKS`
(Paola Bruscoli & Alessio Guglielmi, *On the Proof Complexity of Deep Inference*, *ACM Trans.
Comput. Logic* **10**(2):14, 2009, `doi:10.1145/1462179.1462186`). All theorems are constructive
and `Classical.choice`-free (`[propext, Quot.sound]`).

## Main Components

1. **Exact Linear Formula & Sequent Translations (`Section 1`):**
   - `bFormToKS : Bool → BForm → KSForm` translates arbitrary binary Frege formulas into NNF
     `KSForm` with zero size blowup (`size ≤ φ.bSize`) and exact De Morgan polarity duality.
   - `ksToBForm : KSForm → BForm` embeds `KSForm` back into `BForm` with `bSize ≤ 2 * φ.size`.
   - `classicalToKS` and `classicalSeqToKS` translate `MonotoneSequentMLK.ClassicalForm` and
     `ClassicalSequent` (`Γ ⊢ Δ`) into `(bigAnd Γ).dual ∨ bigOr Δ` with linear size and exact
     semantic agreement (`eval_classicalSeqToKS`).
2. **Hilbert Frege to `SKS` (`Section 2`, `Frege ≤_p SKS`):**
   - `sksFregeAxiom` derives all 13 `FregeAxiom` schemas directly in `KS`/`SKS` in linear size.
   - `sks_p_simulates_dagFrege` compiles any `DAGFregeProof φ` into an `SKSProof (bFormToKS true φ)`
     via prefix conjunctions (`bigAnd`), co-contraction (`ksPlus_general_cocontr`), projection
     (`ksUp_projL`/`R`), and cut-based modus ponens (`sks_modus_ponens`), with explicit cubic
     symbol-size bound `O((π.dagSize + 1) ^ 3)`.
   - `sks_p_simulates_treeFrege` derives the matching simulation from `TreeFregeProof`.
3. **Gentzen Sequent Calculus `LK` to `SKS` (`Section 3`, `LK ≤_p SKS`):**
   - `ks_bigOr_subset` proves structural subsumption (`L₁ ⊆ L₂ → bigOr L₁ ⊢_{KS} bigOr L₂`) in
     pure `KS`.
   - `sks_p_simulates_lk` compiles every DAG `LKProof S` (including Buss's polynomial `LK` proof of
     `phpMonotoneSequent n`) into an `SKSProof (classicalSeqToKS S)` of polynomial symbol size.
4. **`SKS` to Hilbert Frege (`Section 4`, `SKS ≤_p Frege`):**
   - `tfLocalRule` proves every `CoSLocalRule` implication `r.prem → r.concl` in `TreeFregeProof`
     with linear size.
   - `tfCtxMono` lifts implications through arbitrary deep contexts `KSCtx` with polynomial size.
   - `dagFrege_p_simulates_sks` and `treeFrege_p_simulates_sks` compile every `SKSProof φ` into
     `DAGFregeProof (ksToBForm φ)` and `TreeFregeProof (ksToBForm φ)` of polynomial size.
5. **Headline Equivalence (`Section 5`):**
   - `bruscoli_guglielmi_sks_p_equiv_frege` packages the full bidirectional polynomial equivalence
     `SKS ≡_p DAGFrege ≡_p TreeFrege` together with `LK ≤_p SKS`.
-/

set_option linter.unusedSimpArgs false

namespace PNP.BruscoliGuglielmi

open PNP.DeepInference
open PNP.FregeTreeAndDepth
open PNP.MonotoneSequentMLK

/-! ## Section 1: Exact Formula & Sequent Translations (`BForm` / `ClassicalForm` ↔ `KSForm`) -/

/-- Polarity-indexed NNF translation from Hilbert Frege `BForm` into `KSForm`:
`pol = true` translates `φ`, while `pol = false` translates `¬φ`. -/
def bFormToKS : Bool → BForm → KSForm
  | true, .var v => .pos v
  | false, .var v => .neg v
  | true, .bot => .ff
  | false, .bot => .tt
  | true, .top => .tt
  | false, .top => .ff
  | pol, .neg φ => bFormToKS (!pol) φ
  | true, .and φ ψ => .and (bFormToKS true φ) (bFormToKS true ψ)
  | false, .and φ ψ => .or (bFormToKS false φ) (bFormToKS false ψ)
  | true, .or φ ψ => .or (bFormToKS true φ) (bFormToKS true ψ)
  | false, .or φ ψ => .and (bFormToKS false φ) (bFormToKS false ψ)
  | true, .imp φ ψ => .or (bFormToKS false φ) (bFormToKS true ψ)
  | false, .imp φ ψ => .and (bFormToKS true φ) (bFormToKS false ψ)

/-- Polarity flip agrees exactly with `KSForm.dual`. -/
theorem bFormToKS_dual : ∀ (pol : Bool) (φ : BForm),
    (bFormToKS pol φ).dual = bFormToKS (!pol) φ
  | true, .var _ | false, .var _ | true, .bot | false, .bot | true, .top | false, .top => rfl
  | true, .neg φ => by simpa [bFormToKS] using bFormToKS_dual false φ
  | false, .neg φ => by simpa [bFormToKS] using bFormToKS_dual true φ
  | true, .and φ ψ => by simp [bFormToKS, KSForm.dual, bFormToKS_dual true φ, bFormToKS_dual true ψ]
  | false, .and φ ψ => by
      simp [bFormToKS, KSForm.dual, bFormToKS_dual false φ, bFormToKS_dual false ψ]
  | true, .or φ ψ => by simp [bFormToKS, KSForm.dual, bFormToKS_dual true φ, bFormToKS_dual true ψ]
  | false, .or φ ψ => by
      simp [bFormToKS, KSForm.dual, bFormToKS_dual false φ, bFormToKS_dual false ψ]
  | true, .imp φ ψ => by
      simp [bFormToKS, KSForm.dual, bFormToKS_dual false φ, bFormToKS_dual true ψ]
  | false, .imp φ ψ => by
      simp [bFormToKS, KSForm.dual, bFormToKS_dual true φ, bFormToKS_dual false ψ]

/-- Semantic soundness of `bFormToKS`. -/
theorem eval_bFormToKS (α : Nat → Bool) : ∀ (pol : Bool) (φ : BForm),
    (bFormToKS pol φ).eval α = if pol then φ.bEval α else !(φ.bEval α)
  | true, .var _ => rfl
  | false, .var _ => rfl
  | true, .bot => rfl
  | false, .bot => rfl
  | true, .top => rfl
  | false, .top => rfl
  | true, .neg φ => by simpa [bFormToKS, BForm.bEval] using eval_bFormToKS α false φ
  | false, .neg φ => by simpa [bFormToKS, BForm.bEval] using eval_bFormToKS α true φ
  | true, .and φ ψ => by
      simp [bFormToKS, KSForm.eval, BForm.bEval, eval_bFormToKS α true φ, eval_bFormToKS α true ψ]
  | false, .and φ ψ => by
      simp [bFormToKS, KSForm.eval, BForm.bEval, eval_bFormToKS α false φ, eval_bFormToKS α false ψ]
  | true, .or φ ψ => by
      simp [bFormToKS, KSForm.eval, BForm.bEval, eval_bFormToKS α true φ, eval_bFormToKS α true ψ]
  | false, .or φ ψ => by
      simp [bFormToKS, KSForm.eval, BForm.bEval, eval_bFormToKS α false φ, eval_bFormToKS α false ψ]
  | true, .imp φ ψ => by
      simp [bFormToKS, KSForm.eval, BForm.bEval, eval_bFormToKS α false φ, eval_bFormToKS α true ψ]
  | false, .imp φ ψ => by
      simp [bFormToKS, KSForm.eval, BForm.bEval, eval_bFormToKS α true φ, eval_bFormToKS α false ψ]

/-- Exact zero-blowup size bound for `bFormToKS`: `(bFormToKS pol φ).size ≤ φ.bSize`. -/
theorem size_bFormToKS_le : ∀ (pol : Bool) (φ : BForm), (bFormToKS pol φ).size ≤ φ.bSize
  | true, .var _ | false, .var _ | true, .bot | false, .bot | true, .top | false, .top =>
      Nat.le_refl 1
  | true, .neg φ => Nat.le_trans (size_bFormToKS_le false φ) (Nat.le_succ _)
  | false, .neg φ => Nat.le_trans (size_bFormToKS_le true φ) (Nat.le_succ _)
  | true, .and φ ψ => by
      have h1 := size_bFormToKS_le true φ
      have h2 := size_bFormToKS_le true ψ
      simp only [bFormToKS, KSForm.size, BForm.bSize]; omega
  | false, .and φ ψ => by
      have h1 := size_bFormToKS_le false φ
      have h2 := size_bFormToKS_le false ψ
      simp only [bFormToKS, KSForm.size, BForm.bSize]; omega
  | true, .or φ ψ => by
      have h1 := size_bFormToKS_le true φ
      have h2 := size_bFormToKS_le true ψ
      simp only [bFormToKS, KSForm.size, BForm.bSize]; omega
  | false, .or φ ψ => by
      have h1 := size_bFormToKS_le false φ
      have h2 := size_bFormToKS_le false ψ
      simp only [bFormToKS, KSForm.size, BForm.bSize]; omega
  | true, .imp φ ψ => by
      have h1 := size_bFormToKS_le false φ
      have h2 := size_bFormToKS_le true ψ
      simp only [bFormToKS, KSForm.size, BForm.bSize]; omega
  | false, .imp φ ψ => by
      have h1 := size_bFormToKS_le true φ
      have h2 := size_bFormToKS_le false ψ
      simp only [bFormToKS, KSForm.size, BForm.bSize]; omega

/-- Faithful embedding of `KSForm` back into Hilbert Frege `BForm`. -/
def ksToBForm : KSForm → BForm
  | .tt => .top
  | .ff => .bot
  | .pos v => .var v
  | .neg v => .neg (.var v)
  | .and φ ψ => .and (ksToBForm φ) (ksToBForm ψ)
  | .or φ ψ => .or (ksToBForm φ) (ksToBForm ψ)

/-- Exact semantic preservation of `ksToBForm`. -/
@[simp] theorem eval_ksToBForm (α : Nat → Bool) :
    ∀ φ : KSForm, (ksToBForm φ).bEval α = φ.eval α
  | .tt | .ff | .pos _ | .neg _ => rfl
  | .and φ ψ => by simp [ksToBForm, BForm.bEval, KSForm.eval, eval_ksToBForm α φ, eval_ksToBForm α ψ]
  | .or φ ψ => by simp [ksToBForm, BForm.bEval, KSForm.eval, eval_ksToBForm α φ, eval_ksToBForm α ψ]

/-- Linear size bound for `ksToBForm`: `(ksToBForm φ).bSize ≤ 2 * φ.size`. -/
theorem size_ksToBForm_le : ∀ φ : KSForm, (ksToBForm φ).bSize ≤ 2 * φ.size
  | .tt | .ff | .pos _ | .neg _ => by simp [ksToBForm, BForm.bSize, KSForm.size]
  | .and φ ψ => by
      have h1 := size_ksToBForm_le φ
      have h2 := size_ksToBForm_le ψ
      simp only [ksToBForm, BForm.bSize, KSForm.size]; omega
  | .or φ ψ => by
      have h1 := size_ksToBForm_le φ
      have h2 := size_ksToBForm_le ψ
      simp only [ksToBForm, BForm.bSize, KSForm.size]; omega

/-- Polarity-indexed NNF translation from `MonotoneSequentMLK.ClassicalForm` into `KSForm`. -/
def classicalToKS : Bool → ClassicalForm → KSForm
  | true, .var v => .pos v
  | false, .var v => .neg v
  | true, .bot => .ff
  | false, .bot => .tt
  | true, .top => .tt
  | false, .top => .ff
  | pol, .neg φ => classicalToKS (!pol) φ
  | true, .and φ ψ => .and (classicalToKS true φ) (classicalToKS true ψ)
  | false, .and φ ψ => .or (classicalToKS false φ) (classicalToKS false ψ)
  | true, .or φ ψ => .or (classicalToKS true φ) (classicalToKS true ψ)
  | false, .or φ ψ => .and (classicalToKS false φ) (classicalToKS false ψ)

/-- Polarity flip on `classicalToKS` agrees with `KSForm.dual`. -/
theorem classicalToKS_dual : ∀ (pol : Bool) (φ : ClassicalForm),
    (classicalToKS pol φ).dual = classicalToKS (!pol) φ
  | true, .var _ | false, .var _ | true, .bot | false, .bot | true, .top | false, .top => rfl
  | true, .neg φ => by simpa [classicalToKS] using classicalToKS_dual false φ
  | false, .neg φ => by simpa [classicalToKS] using classicalToKS_dual true φ
  | true, .and φ ψ => by
      simp [classicalToKS, KSForm.dual, classicalToKS_dual true φ, classicalToKS_dual true ψ]
  | false, .and φ ψ => by
      simp [classicalToKS, KSForm.dual, classicalToKS_dual false φ, classicalToKS_dual false ψ]
  | true, .or φ ψ => by
      simp [classicalToKS, KSForm.dual, classicalToKS_dual true φ, classicalToKS_dual true ψ]
  | false, .or φ ψ => by
      simp [classicalToKS, KSForm.dual, classicalToKS_dual false φ, classicalToKS_dual false ψ]

/-- Semantic soundness of `classicalToKS`. -/
theorem eval_classicalToKS (α : Nat → Bool) : ∀ (pol : Bool) (φ : ClassicalForm),
    (classicalToKS pol φ).eval α = if pol then φ.eval α else !(φ.eval α)
  | true, .var _ | false, .var _ | true, .bot | false, .bot | true, .top | false, .top => rfl
  | true, .neg φ => by simpa [classicalToKS, ClassicalForm.eval] using eval_classicalToKS α false φ
  | false, .neg φ => by simpa [classicalToKS, ClassicalForm.eval] using eval_classicalToKS α true φ
  | true, .and φ ψ => by
      simp [classicalToKS, KSForm.eval, ClassicalForm.eval,
        eval_classicalToKS α true φ, eval_classicalToKS α true ψ]
  | false, .and φ ψ => by
      simp [classicalToKS, KSForm.eval, ClassicalForm.eval,
        eval_classicalToKS α false φ, eval_classicalToKS α false ψ]
  | true, .or φ ψ => by
      simp [classicalToKS, KSForm.eval, ClassicalForm.eval,
        eval_classicalToKS α true φ, eval_classicalToKS α true ψ]
  | false, .or φ ψ => by
      simp [classicalToKS, KSForm.eval, ClassicalForm.eval,
        eval_classicalToKS α false φ, eval_classicalToKS α false ψ]

/-- Zero-blowup size bound for `classicalToKS`. -/
theorem size_classicalToKS_le : ∀ (pol : Bool) (φ : ClassicalForm),
    (classicalToKS pol φ).size ≤ φ.size
  | true, .var _ | false, .var _ | true, .bot | false, .bot | true, .top | false, .top =>
      Nat.le_refl 1
  | true, .neg φ => Nat.le_trans (size_classicalToKS_le false φ) (Nat.le_succ _)
  | false, .neg φ => Nat.le_trans (size_classicalToKS_le true φ) (Nat.le_succ _)
  | true, .and φ ψ => by
      have h1 := size_classicalToKS_le true φ
      have h2 := size_classicalToKS_le true ψ
      simp only [classicalToKS, KSForm.size, ClassicalForm.size]; omega
  | false, .and φ ψ => by
      have h1 := size_classicalToKS_le false φ
      have h2 := size_classicalToKS_le false ψ
      simp only [classicalToKS, KSForm.size, ClassicalForm.size]; omega
  | true, .or φ ψ => by
      have h1 := size_classicalToKS_le true φ
      have h2 := size_classicalToKS_le true ψ
      simp only [classicalToKS, KSForm.size, ClassicalForm.size]; omega
  | false, .or φ ψ => by
      have h1 := size_classicalToKS_le false φ
      have h2 := size_classicalToKS_le false ψ
      simp only [classicalToKS, KSForm.size, ClassicalForm.size]; omega

/-- Translation of a Gentzen sequent `Γ ⊢ Δ` (`ClassicalSequent`) into a single `KSForm`:
`bigOr (Γ.map (classicalToKS false)) ∨ bigOr (Δ.map (classicalToKS true))`. -/
def classicalSeqToKS (S : ClassicalSequent) : KSForm :=
  .or (KSForm.bigOr (S.lhs.map (classicalToKS false)))
      (KSForm.bigOr (S.rhs.map (classicalToKS true)))

/-- Exact semantic agreement between `classicalSeqToKS S` and `ClassicalSequent.eval`. -/
theorem eval_classicalSeqToKS (α : Nat → Bool) (S : ClassicalSequent) :
    (classicalSeqToKS S).eval α = S.eval α := by
  have hL : ∀ fs : List ClassicalForm,
      (fs.map (classicalToKS false)).any (KSForm.eval α) = !(fs.all (ClassicalForm.eval α)) := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.map_cons, List.any_cons, List.all_cons, eval_classicalToKS α false f, ih,
          Bool.not_and]
        rfl
  have hR : ∀ fs : List ClassicalForm,
      (fs.map (classicalToKS true)).any (KSForm.eval α) = fs.any (ClassicalForm.eval α) := by
    intro fs
    induction fs with
    | nil => rfl
    | cons f rest ih =>
        simp only [List.map_cons, List.any_cons, eval_classicalToKS α true f, ih]
        rfl
  simp only [classicalSeqToKS, KSForm.eval, KSForm.eval_bigOr, ClassicalSequent.eval, hL, hR]

/-- Linear size bound for `classicalSeqToKS`: `(classicalSeqToKS S).size ≤ 2 * S.size + 3`. -/
theorem size_classicalSeqToKS_le (S : ClassicalSequent) :
    (classicalSeqToKS S).size ≤ 2 * S.size + 3 := by
  have hlist : ∀ (pol : Bool) (fs : List ClassicalForm),
      KSForm.listSize (fs.map (classicalToKS pol)) + fs.length ≤ 2 * ClassicalForm.listSize fs := by
    intro pol fs
    induction fs with
    | nil => simp [KSForm.listSize, ClassicalForm.listSize]
    | cons f rest ih =>
        have hf := size_classicalToKS_le pol f
        have hpos := f.size_pos
        simp only [List.map_cons, KSForm.listSize, List.length_cons, ClassicalForm.listSize]
        omega
  have h1 := hlist false S.lhs
  have h2 := hlist true S.rhs
  simp only [classicalSeqToKS, KSForm.size, KSForm.size_bigOr, List.length_map,
    ClassicalSequent.size]
  omega

/-! ## Section 2: `Frege ≤_p SKS` (`sks_p_simulates_dagFrege` & `sks_p_simulates_treeFrege`) -/

/-- Helper: left-distributivity of addition over `max` on `Nat`. -/
private theorem add_max_eq (a b c : Nat) : a + max b c = max (a + b) (a + c) := by omega

/-- Helper: right-distributivity of addition over `max` on `Nat`. -/
private theorem max_add_eq (a b c : Nat) : max a b + c = max (a + c) (b + c) := by omega

/-- Helper: derive `tt ⊢_{KS} A* ∨ (B* ∨ A)` (`axK`). -/
private def ksAxK (A B : KSForm) : KSProof (.or A.dual (.or B.dual A)) :=
  (ks_general_id A).trans <|
  (ksStep (.orComm A A.dual) rfl).trans <|
  (ks_weak_orL B.dual A).inCtx (.orR A.dual .hole)

/-- Helper: derive `tt ⊢_{KS} (A ∧ (B ∧ C*)) ∨ ((A ∧ B*) ∨ (A* ∨ C))` (`axS`). -/
private def ksAxS (A B C : KSForm) :
    KSProof (.or (.and A (.and B C.dual)) (.or (.and A B.dual) (.or A.dual C))) :=
  -- Start from `((A ∨ A*) ∧ (A ∨ A*)) ∧ ((B ∨ B*) ∧ (C ∨ C*))`
  -- Step 1: `(B ∨ B*) ∧ (C ∨ C*) ⊢ (B ∧ C*) ∨ (B* ∨ C)`
  let dBC : KSProof (.or (.and B C.dual) (.or B.dual C)) :=
    (ksStep (.andUnitIntro .tt) rfl).trans <|
    ((ks_general_id B).andCong ((ks_general_id C).trans (ksStep (.orComm C C.dual) rfl))).trans <|
    (ksSwitchR (.or B B.dual) C.dual C).trans <|
    ((ksStep (.switch B B.dual C.dual) rfl).inCtx (.orL .hole C)).trans <|
    ksStep (.orAssocL (.and B C.dual) B.dual C) rfl
  -- Step 2: `A ∨ A*` combined with `dBC` twice via `A`:
  -- `tt ⊢ (A ∨ A*) ∧ ((B ∧ C*) ∨ (B* ∨ C)) ⊢ (A ∧ (B ∧ C*)) ∨ (A* ∨ (B* ∨ C))`
  let d1 : KSProof (.or (.and A (.and B C.dual)) (.or A.dual (.or B.dual C))) :=
    (ksStep (.andUnitIntro .tt) rfl).trans <|
    ((ks_general_id A).andCong dBC).trans <|
    (ksSwitchR (.or A A.dual) (.and B C.dual) (.or B.dual C)).trans <|
    ((ksStep (.switch A A.dual (.and B C.dual)) rfl).inCtx (.orL .hole (.or B.dual C))).trans <|
    ksStep (.orAssocL (.and A (.and B C.dual)) A.dual (.or B.dual C)) rfl
  -- Step 3: combine `(A ∨ A*)` with `B* ∨ C` inside `.orR (.and A (.and B C*)) (.orR A* .hole)`:
  -- `B* ∨ C ⊢ (A ∨ A*) ∧ (B* ∨ C) ⊢ (A ∧ B*) ∨ (A* ∨ C)`
  let d2 : CoSDeriv .ks (.or B.dual C) (.or (.and A B.dual) (.or A.dual C)) :=
    (ksStep (.andUnitIntro (.or B.dual C)) rfl).trans <|
    (ksStep (.andComm (.or B.dual C) .tt) rfl).trans <|
    ((ks_general_id A).inCtx (.andL .hole (.or B.dual C))).trans <|
    (ksSwitchR (.or A A.dual) B.dual C).trans <|
    ((ksStep (.switch A A.dual B.dual) rfl).inCtx (.orL .hole C)).trans <|
    ksStep (.orAssocL (.and A B.dual) A.dual C) rfl
  -- Step 4: contract the two copies of `A*` inside `A* ∨ ((A ∧ B*) ∨ (A* ∨ C))`
  let d3 : CoSDeriv .ks (.or A.dual (.or (.and A B.dual) (.or A.dual C)))
      (.or (.and A B.dual) (.or A.dual C)) :=
    (ksStep (.orAssocR A.dual (.and A B.dual) (.or A.dual C)) rfl).trans <|
    ((ksStep (.orComm A.dual (.and A B.dual)) rfl).inCtx (.orL .hole (.or A.dual C))).trans <|
    (ksStep (.orAssocL (.and A B.dual) A.dual (.or A.dual C)) rfl).trans <|
    ((ksStep (.orAssocR A.dual A.dual C) rfl).inCtx (.orR (.and A B.dual) .hole)).trans <|
    ((ks_general_contr A.dual).inCtx (.orR (.and A B.dual) (.orL .hole C)))
  d1.trans ((d2.inCtx (.orR (.and A (.and B C.dual)) (.orR A.dual .hole))).trans
    (d3.inCtx (.orR (.and A (.and B C.dual)) .hole)))

/-- Step-count bound for `ksAxS`: `≤ 28 * (A.size + B.size + C.size) + 25`. -/
private theorem stepCount_ksAxS (A B C : KSForm) :
    (ksAxS A B C).stepCount ≤ 28 * (A.size + B.size + C.size) + 25 := by
  have h1 := stepCount_ks_general_id (frag := .ks) A
  have h2 := stepCount_ks_general_id (frag := .ks) B
  have h3 := stepCount_ks_general_id (frag := .ks) C
  have h4 := stepCount_ks_general_contr (frag := .ks) A.dual
  have hds := KSForm.dual_size A
  dsimp only [ksAxS, ksSwitchR]
  simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount_andCong,
    ksStep, CoSDeriv.single, CoSDeriv.stepCount]
  omega

/-- Max-formula-size bound for `ksAxS`: `≤ 4 * (A.size + B.size + C.size) + 20`. -/
private theorem maxFormSize_ksAxS (A B C : KSForm) :
    (ksAxS A B C).maxFormSize ≤ 4 * (A.size + B.size + C.size) + 20 := by
  have h1 := maxFormSize_ks_general_id (frag := .ks) A
  have h2 := maxFormSize_ks_general_id (frag := .ks) B
  have h3 := maxFormSize_ks_general_id (frag := .ks) C
  have h4 := maxFormSize_ks_general_contr (frag := .ks) A.dual
  have hdA := KSForm.dual_size A
  have hdB := KSForm.dual_size B
  have hdC := KSForm.dual_size C
  -- Bound the inner `dBC` first so `omega` stays small and fast
  let dC : KSProof (.or C.dual C) :=
    (ks_general_id C).trans (ksStep (.orComm C C.dual) rfl)
  have hdC_mf : dC.maxFormSize ≤ 2 * C.size + 2 := by
    dsimp only [dC]; rw [CoSDeriv.maxFormSize_trans]
    simp only [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, KSForm.size, KSForm.dual_size]; omega
  let dBC : KSProof (.or (.and B C.dual) (.or B.dual C)) :=
    (ksStep (.andUnitIntro .tt) rfl).trans <|
    ((ks_general_id B).andCong dC).trans <|
    (ksSwitchR (.or B B.dual) C.dual C).trans <|
    ((ksStep (.switch B B.dual C.dual) rfl).inCtx (.orL .hole C)).trans <|
    ksStep (.orAssocL (.and B C.dual) B.dual C) rfl
  have hdBC_mf : dBC.maxFormSize ≤ 2 * B.size + 2 * C.size + 5 := by
    have hc1 := CoSDeriv.maxFormSize_andCong (ks_general_id (frag := .ks) B) dC
    dsimp only [dBC, ksSwitchR]
    simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
      CoSDeriv.maxFormSize, KSCtx.size, KSForm.size, KSForm.dual_size] at hc1 ⊢
    omega
  have hc2 := CoSDeriv.maxFormSize_andCong (ks_general_id (frag := .ks) A) dBC
  have heq : ksAxS A B C =
      ((ksStep (.andUnitIntro .tt) rfl).trans <|
        ((ks_general_id A).andCong dBC).trans <|
        (ksSwitchR (.or A A.dual) (.and B C.dual) (.or B.dual C)).trans <|
        ((ksStep (.switch A A.dual (.and B C.dual)) rfl).inCtx (.orL .hole (.or B.dual C))).trans <|
        ksStep (.orAssocL (.and A (.and B C.dual)) A.dual (.or B.dual C)) rfl).trans
      ((((ksStep (.andUnitIntro (.or B.dual C)) rfl).trans <|
          (ksStep (.andComm (.or B.dual C) .tt) rfl).trans <|
          ((ks_general_id A).inCtx (.andL .hole (.or B.dual C))).trans <|
          (ksSwitchR (.or A A.dual) B.dual C).trans <|
          ((ksStep (.switch A A.dual B.dual) rfl).inCtx (.orL .hole C)).trans <|
          ksStep (.orAssocL (.and A B.dual) A.dual C) rfl).inCtx
        (.orR (.and A (.and B C.dual)) (.orR A.dual .hole))).trans
      (((ksStep (.orAssocR A.dual (.and A B.dual) (.or A.dual C)) rfl).trans <|
          ((ksStep (.orComm A.dual (.and A B.dual)) rfl).inCtx (.orL .hole (.or A.dual C))).trans <|
          (ksStep (.orAssocL (.and A B.dual) A.dual (.or A.dual C)) rfl).trans <|
          ((ksStep (.orAssocR A.dual A.dual C) rfl).inCtx (.orR (.and A B.dual) .hole)).trans <|
          ((ks_general_contr A.dual).inCtx (.orR (.and A B.dual) (.orL .hole C)))).inCtx
        (.orR (.and A (.and B C.dual)) .hole))) := rfl
  rw [heq]
  simp only [ksSwitchR, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep,
    CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
    KSCtx.size, KSForm.size, KSForm.dual_size] at hc2 ⊢
  simp only [add_max_eq, max_add_eq, Nat.max_le]
  repeat' apply And.intro
  all_goals omega

/-- Helper: derive `tt ⊢_{KS} (A ∧ C*) ∨ ((B ∧ C*) ∨ ((A* ∧ B*) ∨ C))` (`axOrE`). -/
private def ksAxOrE (A B C : KSForm) :
    KSProof (.or (.and A C.dual) (.or (.and B C.dual) (.or (.and A.dual B.dual) C))) :=
  -- `tt ⊢ (A ∨ A*) ∧ (B ∨ B*) ⊢ A ∨ (B ∨ (A* ∧ B*))`
  let dAB : KSProof (.or A (.or B (.and A.dual B.dual))) :=
    (ksStep (.andUnitIntro .tt) rfl).trans <|
    ((ks_general_id A).andCong (ks_general_id B)).trans <|
    (ksSwitchLL A A.dual (.or B B.dual)).trans <|
    ((ksSwitchRL A.dual B B.dual).inCtx (.orR A .hole))
  -- Inject `C* ∨ C` onto `A`: `A ⊢ (A ∧ C*) ∨ C`
  let dA : CoSDeriv .ks A (.or (.and A C.dual) C) :=
    (ksStep (.andUnitIntro A) rfl).trans <|
    (((ks_general_id C).trans (ksStep (.orComm C C.dual) rfl)).inCtx (.andR A .hole)).trans <|
    ksSwitchR A C.dual C
  -- Inject `C* ∨ C` onto `B`: `B ⊢ (B ∧ C*) ∨ C`
  let dB : CoSDeriv .ks B (.or (.and B C.dual) C) :=
    (ksStep (.andUnitIntro B) rfl).trans <|
    (((ks_general_id C).trans (ksStep (.orComm C C.dual) rfl)).inCtx (.andR B .hole)).trans <|
    ksSwitchR B C.dual C
  -- Move the two `C`s to the right and contract
  dAB.trans <|
  (dA.inCtx (.orL .hole (.or B (.and A.dual B.dual)))).trans <|
  (dB.inCtx (.orR (.or (.and A C.dual) C) (.orL .hole (.and A.dual B.dual)))).trans <|
  (ksStep (.orAssocL (.and A C.dual) C (.or (.or (.and B C.dual) C) (.and A.dual B.dual))) rfl).trans <|
  ((ksStep (.orAssocL (.and B C.dual) C (.and A.dual B.dual)) rfl).inCtx
    (.orR (.and A C.dual) (.orR C .hole))).trans <|
  ((ksStep (.orComm C (.and A.dual B.dual)) rfl).inCtx
    (.orR (.and A C.dual) (.orR C (.orR (.and B C.dual) .hole)))).trans <|
  ((ksStep (.orAssocR C (.and B C.dual) (.or (.and A.dual B.dual) C)) rfl).inCtx
    (.orR (.and A C.dual) .hole)).trans <|
  ((ksStep (.orComm C (.and B C.dual)) rfl).inCtx
    (.orR (.and A C.dual) (.orL .hole (.or (.and A.dual B.dual) C)))).trans <|
  ((ksStep (.orAssocL (.and B C.dual) C (.or (.and A.dual B.dual) C)) rfl).inCtx
    (.orR (.and A C.dual) .hole)).trans <|
  ((ksStep (.orAssocR C (.and A.dual B.dual) C) rfl).inCtx
    (.orR (.and A C.dual) (.orR (.and B C.dual) .hole))).trans <|
  ((ksStep (.orComm C (.and A.dual B.dual)) rfl).inCtx
    (.orR (.and A C.dual) (.orR (.and B C.dual) (.orL .hole C)))).trans <|
  ((ksStep (.orAssocL (.and A.dual B.dual) C C) rfl).inCtx
    (.orR (.and A C.dual) (.orR (.and B C.dual) .hole))).trans <|
  ((ks_general_contr C).inCtx
    (.orR (.and A C.dual) (.orR (.and B C.dual) (.orR (.and A.dual B.dual) .hole))))

/-- Step-count bound for `ksAxOrE`: `≤ 30 * (A.size + B.size + C.size) + 35`. -/
private theorem stepCount_ksAxOrE (A B C : KSForm) :
    (ksAxOrE A B C).stepCount ≤ 30 * (A.size + B.size + C.size) + 35 := by
  have h1 := stepCount_ks_general_id (frag := .ks) A
  have h2 := stepCount_ks_general_id (frag := .ks) B
  have h3 := stepCount_ks_general_id (frag := .ks) C
  have h4 := stepCount_ks_general_contr (frag := .ks) C
  dsimp only [ksAxOrE, ksSwitchR, ksSwitchRL, ksSwitchLL]
  simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, CoSDeriv.stepCount_andCong,
    ksStep, CoSDeriv.single, CoSDeriv.stepCount]
  omega

/-- Max-formula-size bound for `ksAxOrE`: `≤ 4 * (A.size + B.size + C.size) + 20`. -/
private theorem maxFormSize_ksAxOrE (A B C : KSForm) :
    (ksAxOrE A B C).maxFormSize ≤ 4 * (A.size + B.size + C.size) + 20 := by
  have h1 := maxFormSize_ks_general_id (frag := .ks) A
  have h2 := maxFormSize_ks_general_id (frag := .ks) B
  have h3 := maxFormSize_ks_general_id (frag := .ks) C
  have h4 := maxFormSize_ks_general_contr (frag := .ks) C
  have hcong := CoSDeriv.maxFormSize_andCong
    (ks_general_id (frag := .ks) A) (ks_general_id (frag := .ks) B)
  have hdA := KSForm.dual_size A
  have hdB := KSForm.dual_size B
  have hdC := KSForm.dual_size C
  dsimp only [ksAxOrE, ksSwitchR, ksSwitchRL, ksSwitchLL]
  simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
    CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl,
    KSCtx.size, KSForm.size, KSForm.dual_size] at hcong ⊢
  simp only [add_max_eq, max_add_eq, Nat.max_le]
  repeat' apply And.intro
  all_goals omega

/-- Helper: derive `tt ⊢_{KS} A* ∨ (B* ∨ (A ∧ B))` (`axAndI`). -/
private def ksAxAndI (A B : KSForm) : KSProof (.or A.dual (.or B.dual (.and A B))) :=
  (ks_general_id (frag := .ks) (KSForm.and A B)).trans <|
  (ksStep (.orComm (KSForm.and A B) (KSForm.and A B).dual) rfl).trans <|
  (CoSDeriv.castEq (rfl : KSForm.or (KSForm.and A B).dual (KSForm.and A B) =
    KSForm.or (.or A.dual B.dual) (KSForm.and A B))).trans <|
  ksStep (.orAssocL A.dual B.dual (KSForm.and A B)) rfl

/-- Step-count bound for `ksAxAndI`: `≤ 10 * (A.size + B.size) + 12`. -/
private theorem stepCount_ksAxAndI (A B : KSForm) :
    (ksAxAndI A B).stepCount ≤ 10 * (A.size + B.size) + 12 := by
  have h1 := stepCount_ks_general_id (frag := .ks) (.and A B)
  simp only [KSForm.size] at h1
  unfold ksAxAndI
  dsimp only [CoSDeriv.castEq]
  rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_trans]
  simp only [ksStep, CoSDeriv.single, CoSDeriv.trans, CoSDeriv.stepCount]
  omega

/-- Max-formula-size bound for `ksAxAndI`: `≤ 2 * (A.size + B.size) + 5`. -/
private theorem maxFormSize_ksAxAndI (A B : KSForm) :
    (ksAxAndI A B).maxFormSize ≤ 2 * (A.size + B.size) + 5 := by
  have h1 := maxFormSize_ks_general_id (frag := .ks) (.and A B)
  simp only [KSForm.size] at h1
  unfold ksAxAndI
  dsimp only [CoSDeriv.castEq]
  rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_trans]
  simp only [ksStep, CoSDeriv.single, CoSDeriv.trans, CoSDeriv.maxFormSize, CoSLocalRule.prem,
    CoSLocalRule.concl, KSForm.size, KSForm.dual_size]
  omega

/-- **All 13 Hilbert `FregeAxiom` schemas compile directly into pure cut-free `KS` (and hence
`SKS`)!** -/
def ksFregeAxiom (a : FregeAxiom) : KSProof (bFormToKS true a.formula) :=
  match a with
  | .axK φ ψ =>
      (ksAxK (bFormToKS true φ) (bFormToKS true ψ)).trans
        (CoSDeriv.castEq (by simp [FregeAxiom.formula, bFormToKS, bFormToKS_dual]))
  | .axS φ ψ χ =>
      (ksAxS (bFormToKS true φ) (bFormToKS true ψ) (bFormToKS true χ)).trans
        (CoSDeriv.castEq (by simp [FregeAxiom.formula, bFormToKS, bFormToKS_dual]))
  | .axTop => .refl .tt
  | .axBotE φ => ks_weak_orR (frag := .ks) .tt (bFormToKS true φ)
  | .axNegI φ =>
      ((ks_general_id (frag := .ks) (bFormToKS true φ)).trans
        ((ksStep (.andUnitIntro (bFormToKS true φ)) rfl).inCtx
          (.orL .hole (bFormToKS true φ).dual))).trans
        (CoSDeriv.castEq (by simp [FregeAxiom.formula, bFormToKS, bFormToKS_dual]))
  | .axNegE φ =>
      ((ks_general_id (frag := .ks) (bFormToKS true φ)).trans
        ((ksStep (.orUnitIntro (bFormToKS true φ).dual) rfl).inCtx
          (.orR (bFormToKS true φ) .hole))).trans
        (CoSDeriv.castEq (by simp [FregeAxiom.formula, bFormToKS, bFormToKS_dual]))
  | .axDNE φ =>
      ((ks_general_id (frag := .ks) (bFormToKS true φ)).trans
        (ksStep (.orComm (bFormToKS true φ) (bFormToKS true φ).dual) rfl)).trans
        (CoSDeriv.castEq (by simp [FregeAxiom.formula, bFormToKS, bFormToKS_dual]))
  | .axAndI φ ψ =>
      (ksAxAndI (bFormToKS true φ) (bFormToKS true ψ)).trans
        (CoSDeriv.castEq (by simp [FregeAxiom.formula, bFormToKS, bFormToKS_dual]))
  | .axAndEL φ ψ =>
      let A := bFormToKS true φ
      let B := bFormToKS true ψ
      ((ks_general_id (frag := .ks) A).trans <|
        (ksStep (.orComm A A.dual) rfl).trans <|
        (ks_weak_orR A.dual B.dual).inCtx (.orL .hole A)).trans
        (CoSDeriv.castEq (by simp [A, B, FregeAxiom.formula, bFormToKS, bFormToKS_dual]))
  | .axAndER φ ψ =>
      let A := bFormToKS true φ
      let B := bFormToKS true ψ
      ((ks_general_id (frag := .ks) B).trans <|
        (ksStep (.orComm B B.dual) rfl).trans <|
        (ks_weak_orL A.dual B.dual).inCtx (.orL .hole B)).trans
        (CoSDeriv.castEq (by simp [A, B, FregeAxiom.formula, bFormToKS, bFormToKS_dual]))
  | .axOrIL φ ψ =>
      let A := bFormToKS true φ
      let B := bFormToKS true ψ
      ((ks_general_id (frag := .ks) A).trans <|
        (ksStep (.orComm A A.dual) rfl).trans <|
        (ks_weak_orR A B).inCtx (.orR A.dual .hole)).trans
        (CoSDeriv.castEq (by simp [A, B, FregeAxiom.formula, bFormToKS, bFormToKS_dual]))
  | .axOrIR φ ψ =>
      let A := bFormToKS true φ
      let B := bFormToKS true ψ
      ((ks_general_id (frag := .ks) B).trans <|
        (ksStep (.orComm B B.dual) rfl).trans <|
        (ks_weak_orL A B).inCtx (.orR B.dual .hole)).trans
        (CoSDeriv.castEq (by simp [A, B, FregeAxiom.formula, bFormToKS, bFormToKS_dual]))
  | .axOrE φ ψ χ =>
      (ksAxOrE (bFormToKS true φ) (bFormToKS true ψ) (bFormToKS true χ)).trans
        (CoSDeriv.castEq (by simp [FregeAxiom.formula, bFormToKS, bFormToKS_dual]))

/-- Linear step-count bound for `ksFregeAxiom`: `≤ 40 * a.formula.bSize`. -/
theorem stepCount_ksFregeAxiom (a : FregeAxiom) :
    (ksFregeAxiom a).stepCount ≤ 40 * a.formula.bSize := by
  cases a with
  | axK φ ψ =>
      have h1 := stepCount_ks_general_id (frag := .ks) (bFormToKS true φ)
      have h2 := stepCount_ks_weak_orL (frag := .ks) (bFormToKS true ψ).dual (bFormToKS true φ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom, ksAxK]
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]
      simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.stepCount, FregeAxiom.formula, BForm.bSize, KSForm.dual_size] at h1 h2 ⊢
      omega
  | axS φ ψ χ =>
      have h1 := stepCount_ksAxS (bFormToKS true φ) (bFormToKS true ψ) (bFormToKS true χ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      have hs3 := size_bFormToKS_le true χ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]
      simp only [FregeAxiom.formula, BForm.bSize]
      omega
  | axTop => simp [ksFregeAxiom, FregeAxiom.formula, BForm.bSize]
  | axBotE φ =>
      have h1 := stepCount_ks_weak_orR (frag := .ks) .tt (bFormToKS true φ)
      have hs1 := size_bFormToKS_le true φ
      dsimp only [ksFregeAxiom]
      change (ks_weak_orR (frag := .ks) .tt (bFormToKS true φ)).stepCount ≤ _
      simp only [FregeAxiom.formula, BForm.bSize, KSForm.size] at h1 ⊢; omega
  | axNegI φ =>
      have h1 := stepCount_ks_general_id (frag := .ks) (bFormToKS true φ)
      have hs1 := size_bFormToKS_le true φ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]
      simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.stepCount, FregeAxiom.formula, BForm.bSize]; omega
  | axNegE φ =>
      have h1 := stepCount_ks_general_id (frag := .ks) (bFormToKS true φ)
      have hs1 := size_bFormToKS_le true φ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]
      simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.stepCount, FregeAxiom.formula, BForm.bSize]; omega
  | axDNE φ =>
      have h1 := stepCount_ks_general_id (frag := .ks) (bFormToKS true φ)
      have hs1 := size_bFormToKS_le true φ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]
      simp only [CoSDeriv.stepCount_trans, ksStep, CoSDeriv.single, CoSDeriv.stepCount,
        FregeAxiom.formula, BForm.bSize]; omega
  | axAndI φ ψ =>
      have h1 := stepCount_ksAxAndI (bFormToKS true φ) (bFormToKS true ψ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]
      simp only [FregeAxiom.formula, BForm.bSize]; omega
  | axAndEL φ ψ =>
      have h1 := stepCount_ks_general_id (frag := .ks) (bFormToKS true φ)
      have h2 := stepCount_ks_weak_orR (frag := .ks) (bFormToKS true φ).dual (bFormToKS true ψ).dual
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]
      simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.stepCount, FregeAxiom.formula, BForm.bSize, KSForm.dual_size] at h1 h2 ⊢; omega
  | axAndER φ ψ =>
      have h1 := stepCount_ks_general_id (frag := .ks) (bFormToKS true ψ)
      have h2 := stepCount_ks_weak_orL (frag := .ks) (bFormToKS true φ).dual (bFormToKS true ψ).dual
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]
      simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.stepCount, FregeAxiom.formula, BForm.bSize, KSForm.dual_size] at h1 h2 ⊢; omega
  | axOrIL φ ψ =>
      have h1 := stepCount_ks_general_id (frag := .ks) (bFormToKS true φ)
      have h2 := stepCount_ks_weak_orR (frag := .ks) (bFormToKS true φ) (bFormToKS true ψ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]
      simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.stepCount, FregeAxiom.formula, BForm.bSize] at h1 h2 ⊢; omega
  | axOrIR φ ψ =>
      have h1 := stepCount_ks_general_id (frag := .ks) (bFormToKS true ψ)
      have h2 := stepCount_ks_weak_orL (frag := .ks) (bFormToKS true φ) (bFormToKS true ψ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]
      simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.stepCount, FregeAxiom.formula, BForm.bSize] at h1 h2 ⊢; omega
  | axOrE φ ψ χ =>
      have h1 := stepCount_ksAxOrE (bFormToKS true φ) (bFormToKS true ψ) (bFormToKS true χ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      have hs3 := size_bFormToKS_le true χ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq]
      simp only [FregeAxiom.formula, BForm.bSize]
      omega

/-- Linear max-formula-size bound for `ksFregeAxiom`: `≤ 4 * a.formula.bSize + 10`. -/
theorem maxFormSize_ksFregeAxiom (a : FregeAxiom) :
    (ksFregeAxiom a).maxFormSize ≤ 4 * a.formula.bSize + 10 := by
  cases a with
  | axK φ ψ =>
      have h1 := maxFormSize_ks_general_id (frag := .ks) (bFormToKS true φ)
      have h2 := maxFormSize_ks_weak_orL (frag := .ks) (bFormToKS true ψ).dual (bFormToKS true φ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom, ksAxK]
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.maxFormSize, FregeAxiom.formula, BForm.bSize, KSCtx.size, KSForm.size,
        KSForm.dual_size] at h1 h2 ⊢
      omega
  | axS φ ψ χ =>
      have h1 := maxFormSize_ksAxS (bFormToKS true φ) (bFormToKS true ψ) (bFormToKS true χ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      have hs3 := size_bFormToKS_le true χ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      simp only [FregeAxiom.formula, BForm.bSize, KSForm.size, KSForm.dual_size]
      omega
  | axTop => simp [ksFregeAxiom, FregeAxiom.formula, BForm.bSize, KSForm.size]
  | axBotE φ =>
      have h1 := maxFormSize_ks_weak_orR (frag := .ks) .tt (bFormToKS true φ)
      have hs1 := size_bFormToKS_le true φ
      dsimp only [ksFregeAxiom]
      change (ks_weak_orR (frag := .ks) .tt (bFormToKS true φ)).maxFormSize ≤ _
      simp only [FregeAxiom.formula, BForm.bSize, KSForm.size] at h1 ⊢; omega
  | axNegI φ =>
      have h1 := maxFormSize_ks_general_id (frag := .ks) (bFormToKS true φ)
      have hs1 := size_bFormToKS_le true φ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl, FregeAxiom.formula,
        BForm.bSize, KSCtx.size, KSForm.size, KSForm.dual_size] at h1 ⊢
      omega
  | axNegE φ =>
      have h1 := maxFormSize_ks_general_id (frag := .ks) (bFormToKS true φ)
      have hs1 := size_bFormToKS_le true φ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl, FregeAxiom.formula,
        BForm.bSize, KSCtx.size, KSForm.size, KSForm.dual_size] at h1 ⊢
      omega
  | axDNE φ =>
      have h1 := maxFormSize_ks_general_id (frag := .ks) (bFormToKS true φ)
      have hs1 := size_bFormToKS_le true φ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      simp only [CoSDeriv.maxFormSize_trans, ksStep, CoSDeriv.single, CoSDeriv.maxFormSize,
        CoSLocalRule.prem, CoSLocalRule.concl, FregeAxiom.formula, BForm.bSize, KSForm.size,
        KSForm.dual_size] at h1 ⊢; omega
  | axAndI φ ψ =>
      have h1 := maxFormSize_ksAxAndI (bFormToKS true φ) (bFormToKS true ψ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      simp only [FregeAxiom.formula, BForm.bSize, KSForm.size, KSForm.dual_size]; omega
  | axAndEL φ ψ =>
      have h1 := maxFormSize_ks_general_id (frag := .ks) (bFormToKS true φ)
      have h2 := maxFormSize_ks_weak_orR (frag := .ks) (bFormToKS true φ).dual (bFormToKS true ψ).dual
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.maxFormSize, FregeAxiom.formula, BForm.bSize, KSCtx.size, KSForm.size,
        KSForm.dual_size] at h1 h2 ⊢
      omega
  | axAndER φ ψ =>
      have h1 := maxFormSize_ks_general_id (frag := .ks) (bFormToKS true ψ)
      have h2 := maxFormSize_ks_weak_orL (frag := .ks) (bFormToKS true φ).dual (bFormToKS true ψ).dual
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.maxFormSize, FregeAxiom.formula, BForm.bSize, KSCtx.size, KSForm.size,
        KSForm.dual_size] at h1 h2 ⊢
      omega
  | axOrIL φ ψ =>
      have h1 := maxFormSize_ks_general_id (frag := .ks) (bFormToKS true φ)
      have h2 := maxFormSize_ks_weak_orR (frag := .ks) (bFormToKS true φ) (bFormToKS true ψ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.maxFormSize, FregeAxiom.formula, BForm.bSize, KSCtx.size, KSForm.size,
        KSForm.dual_size] at h1 h2 ⊢
      omega
  | axOrIR φ ψ =>
      have h1 := maxFormSize_ks_general_id (frag := .ks) (bFormToKS true ψ)
      have h2 := maxFormSize_ks_weak_orL (frag := .ks) (bFormToKS true φ) (bFormToKS true ψ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
        CoSDeriv.maxFormSize, FregeAxiom.formula, BForm.bSize, KSCtx.size, KSForm.size,
        KSForm.dual_size] at h1 h2 ⊢
      omega
  | axOrE φ ψ χ =>
      have h1 := maxFormSize_ksAxOrE (bFormToKS true φ) (bFormToKS true ψ) (bFormToKS true χ)
      have hs1 := size_bFormToKS_le true φ
      have hs2 := size_bFormToKS_le true ψ
      have hs3 := size_bFormToKS_le true χ
      dsimp only [ksFregeAxiom]
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq]
      simp only [FregeAxiom.formula, BForm.bSize, KSForm.size, KSForm.dual_size]
      omega

/-- Project the `k`-th member from a `bigAnd` prefix inside `CutFreeSKS` (`ksUp`). -/
def ksUp_bigAnd_proj {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag) :
    (fs : List KSForm) → (k : Nat) → (φ : KSForm) → fs[k]? = some φ →
    CoSDeriv frag (KSForm.bigAnd fs) φ
  | [], _, _, h => by simp at h
  | f :: rest, 0, φ, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact ksUp_projL hfrag f (KSForm.bigAnd rest)
  | f :: rest, k + 1, φ, h =>
      (ksUp_projR hfrag f (KSForm.bigAnd rest)).trans
        (ksUp_bigAnd_proj hfrag rest k φ (by simpa using h))

/-- Step-count bound for `ksUp_bigAnd_proj`: `≤ 2 * (bigAnd fs).size`. -/
theorem stepCount_ksUp_bigAnd_proj {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag) :
    ∀ (fs : List KSForm) (k : Nat) (φ : KSForm) (h : fs[k]? = some φ),
      (ksUp_bigAnd_proj hfrag fs k φ h).stepCount ≤ 2 * (KSForm.bigAnd fs).size
  | [], _, _, h => by simp at h
  | f :: rest, 0, φ, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      have h1 := stepCount_ksUp_projL hfrag f (KSForm.bigAnd rest)
      have hf := f.size_pos
      simp only [ksUp_bigAnd_proj, KSForm.bigAnd, KSForm.size]; omega
  | f :: rest, k + 1, φ, h => by
      have ih := stepCount_ksUp_bigAnd_proj hfrag rest k φ (by simpa using h)
      have h1 := stepCount_ksUp_projR hfrag f (KSForm.bigAnd rest)
      simp only [ksUp_bigAnd_proj, CoSDeriv.stepCount_trans, KSForm.bigAnd, KSForm.size]; omega

/-- Exact max-formula-size bound for `ksUp_bigAnd_proj`: `≤ (bigAnd fs).size`. -/
theorem maxFormSize_ksUp_bigAnd_proj {frag : CoSFrag} (hfrag : CoSFrag.le .ksUp frag) :
    ∀ (fs : List KSForm) (k : Nat) (φ : KSForm) (h : fs[k]? = some φ),
      (ksUp_bigAnd_proj hfrag fs k φ h).maxFormSize ≤ (KSForm.bigAnd fs).size
  | [], _, _, h => by simp at h
  | f :: rest, 0, φ, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact maxFormSize_ksUp_projL hfrag f (KSForm.bigAnd rest)
  | f :: rest, k + 1, φ, h => by
      have ih := maxFormSize_ksUp_bigAnd_proj hfrag rest k φ (by simpa using h)
      have h1 := maxFormSize_ksUp_projR hfrag f (KSForm.bigAnd rest)
      simp only [ksUp_bigAnd_proj, CoSDeriv.maxFormSize_trans, KSForm.bigAnd, KSForm.size]; omega

/-- Append a new formula `ψ` to the end of a `bigAnd` prefix:
`bigAnd fs ∧ ψ ⊢_{KS} bigAnd (fs ++ [ψ])`. -/
def ks_bigAnd_snoc {frag : CoSFrag} (ψ : KSForm) :
    (fs : List KSForm) → CoSDeriv frag (.and (KSForm.bigAnd fs) ψ) (KSForm.bigAnd (fs ++ [ψ]))
  | [] =>
      (ksStep (.andComm .tt ψ) rfl).trans (ksStep (.andUnitElim ψ) rfl) |>.trans
        (ksStep (.andUnitIntro ψ) rfl)
  | f :: rest =>
      (ksStep (.andAssocL f (KSForm.bigAnd rest) ψ) rfl).trans
        ((ks_bigAnd_snoc ψ rest).inCtx (.andR f .hole))

/-- Step-count bound for `ks_bigAnd_snoc`: `≤ fs.length + 3`. -/
theorem stepCount_ks_bigAnd_snoc {frag : CoSFrag} (ψ : KSForm) :
    ∀ fs : List KSForm, (ks_bigAnd_snoc (frag := frag) ψ fs).stepCount ≤ fs.length + 3
  | [] => by simp [ks_bigAnd_snoc, ksStep, CoSDeriv.single]
  | f :: rest => by
      have ih := stepCount_ks_bigAnd_snoc (frag := frag) ψ rest
      change ((ksStep (frag := frag) (.andAssocL f (KSForm.bigAnd rest) ψ) rfl).trans
        ((ks_bigAnd_snoc (frag := frag) ψ rest).inCtx (.andR f .hole))).stepCount ≤ _
      rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_single, CoSDeriv.stepCount_inCtx]
      simp only [List.length_cons]
      omega

/-- Max-formula-size bound for `ks_bigAnd_snoc`: `≤ (bigAnd fs).size + ψ.size + 3`. -/
theorem maxFormSize_ks_bigAnd_snoc {frag : CoSFrag} (ψ : KSForm) :
    ∀ fs : List KSForm,
      (ks_bigAnd_snoc (frag := frag) ψ fs).maxFormSize ≤ (KSForm.bigAnd fs).size + ψ.size + 3
  | [] => by simp [ks_bigAnd_snoc, ksStep, CoSDeriv.single, KSForm.bigAnd, KSForm.size]; omega
  | f :: rest => by
      have ih := maxFormSize_ks_bigAnd_snoc (frag := frag) ψ rest
      change ((ksStep (frag := frag) (.andAssocL f (KSForm.bigAnd rest) ψ) rfl).trans
        ((ks_bigAnd_snoc (frag := frag) ψ rest).inCtx (.andR f .hole))).maxFormSize ≤ _
      rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_single, CoSDeriv.maxFormSize_inCtx]
      simp only [CoSLocalRule.prem, CoSLocalRule.concl, KSForm.bigAnd, KSForm.size, KSCtx.size]
        at ih ⊢
      omega

/-- Extract `ψ` from `(φ* ∨ ψ) ∧ φ ⊢_{SKS} ψ` in `SKS` using `sks_general_cut`. -/
def sks_mp_pair (φ ψ : KSForm) : CoSDeriv .sks (.and (.or φ.dual ψ) φ) ψ :=
  (ksStep (.switch φ.dual ψ φ) rfl).trans <|
  ((ksStep (.andComm φ.dual φ) rfl).inCtx (.orL .hole ψ)).trans <|
  ((sks_general_cut φ).inCtx (.orL .hole ψ)).trans <|
  (ksStep (.orComm .ff ψ) rfl).trans <|
  ksStep (.orUnitElim ψ) rfl

/-- Step-count bound for `sks_mp_pair`: `≤ 20 * φ.size + 4`. -/
theorem stepCount_sks_mp_pair (φ ψ : KSForm) :
    (sks_mp_pair φ ψ).stepCount ≤ 20 * φ.size + 4 := by
  have h1 := stepCount_sks_general_cut φ
  simp [sks_mp_pair, ksStep, CoSDeriv.single]; omega

/-- Max-formula-size bound for `sks_mp_pair`: `≤ 2 * φ.size + ψ.size + 3`. -/
theorem maxFormSize_sks_mp_pair (φ ψ : KSForm) :
    (sks_mp_pair φ ψ).maxFormSize ≤ 2 * φ.size + ψ.size + 3 := by
  have h1 := maxFormSize_sks_general_cut φ
  simp [sks_mp_pair, ksStep, CoSDeriv.single, KSCtx.size, KSForm.size, KSForm.dual_size]; omega

/-- Helper: compile one valid `DAGStep` given the `bigAnd` prefix of prior translated lines,
bundled directly with its step-count and max-formula-size bounds. -/
private def dagStepToSKSBundle (prev : List BForm) (s : DAGStep) (hv : s.isValid prev = true) :
    { d : CoSDeriv .sks (KSForm.bigAnd (prev.map (bFormToKS true))) (bFormToKS true s.formula) //
      d.stepCount ≤ 12 * (KSForm.bigAnd (prev.map (bFormToKS true))).size + 40 * s.formula.bSize +
        25 * (prev.map BForm.bSize).sum + 10 ∧
      d.maxFormSize ≤ 3 * (KSForm.bigAnd (prev.map (bFormToKS true))).size + 4 * s.formula.bSize +
        2 * (prev.map BForm.bSize).sum + 12 } := by
  cases s with
  | ax a =>
      let hcw := ksUp_general_coweak (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
        (KSForm.bigAnd (prev.map (bFormToKS true)))
      let hax := CoSDeriv.liftFrag (f₁ := .ks) (f₂ := .sks) (by decide : CoSFrag.le .ks .sks)
        (ksFregeAxiom a)
      refine ⟨hcw.trans hax, ?_, ?_⟩
      · have h1 := stepCount_ksUp_general_coweak (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          (KSForm.bigAnd (prev.map (bFormToKS true)))
        have h2 := stepCount_ksFregeAxiom a
        have htr := CoSDeriv.stepCount_trans hcw hax
        have hlf := CoSDeriv.stepCount_liftFrag (f₁ := .ks) (f₂ := .sks)
          (by decide : CoSFrag.le .ks .sks) (ksFregeAxiom a)
        dsimp only [hcw, hax, DAGStep.formula] at htr hlf ⊢; omega
      · have h1 := maxFormSize_ksUp_general_coweak (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          (KSForm.bigAnd (prev.map (bFormToKS true)))
        have h2 := maxFormSize_ksFregeAxiom a
        have htr := CoSDeriv.maxFormSize_trans hcw hax
        have hlf := CoSDeriv.maxFormSize_liftFrag (f₁ := .ks) (f₂ := .sks)
          (by decide : CoSFrag.le .ks .sks) (ksFregeAxiom a)
        dsimp only [hcw, hax, DAGStep.formula] at htr hlf ⊢; omega
  | mp i j concl =>
      dsimp only [DAGStep.isValid] at hv
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some fi =>
          rw [hi] at hv
          cases fi with
          | imp ant c =>
              cases hj : prev[j]? with
              | none => rw [hj] at hv; cases hv
              | some ant' =>
                  rw [hj] at hv
                  simp only [decide_eq_true_eq] at hv
                  obtain ⟨rfl, rfl⟩ := hv
                  let ksPrev := prev.map (bFormToKS true)
                  have hi' : ksPrev[i]? =
                      some (.or (bFormToKS true ant).dual (bFormToKS true c)) := by
                    dsimp only [ksPrev]
                    rw [List.getElem?_map, hi, Option.map_some]
                    simp [bFormToKS, bFormToKS_dual]
                  have hj' : ksPrev[j]? = some (bFormToKS true ant) := by
                    dsimp only [ksPrev]; rw [List.getElem?_map, hj]; rfl
                  let dCC := ksPlus_general_cocontr (frag := .sks)
                    (by decide : CoSFrag.le .ksPlus .sks) (KSForm.bigAnd ksPrev)
                  let dP1 := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
                    ksPrev i _ hi'
                  let dP2 := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
                    ksPrev j _ hj'
                  let dMP := sks_mp_pair (bFormToKS true ant) (bFormToKS true c)
                  refine ⟨dCC.trans ((dP1.andCong dP2).trans dMP), ?_, ?_⟩
                  · have hant_mem : ant ∈ prev := List.mem_of_getElem? hj
                    have hant_le : ant.bSize ≤ (prev.map BForm.bSize).sum :=
                      nat_le_sum_of_mem (List.mem_map.mpr ⟨ant, hant_mem, rfl⟩)
                    have hant_ks := size_bFormToKS_le true ant
                    have hc1 := stepCount_ksPlus_general_cocontr (frag := .sks)
                      (by decide : CoSFrag.le .ksPlus .sks) (KSForm.bigAnd ksPrev)
                    have hp1 := stepCount_ksUp_bigAnd_proj (frag := .sks)
                      (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
                    have hp2 := stepCount_ksUp_bigAnd_proj (frag := .sks)
                      (by decide : CoSFrag.le .ksUp .sks) ksPrev j _ hj'
                    have hmp := stepCount_sks_mp_pair (bFormToKS true ant) (bFormToKS true c)
                    have htr1 := CoSDeriv.stepCount_trans dCC ((dP1.andCong dP2).trans dMP)
                    have htr2 := CoSDeriv.stepCount_trans (dP1.andCong dP2) dMP
                    have hand := CoSDeriv.stepCount_andCong dP1 dP2
                    dsimp only [dCC, dP1, dP2, dMP, ksPrev, DAGStep.formula] at *
                    omega
                  · have hant_mem : ant ∈ prev := List.mem_of_getElem? hj
                    have hant_le : ant.bSize ≤ (prev.map BForm.bSize).sum :=
                      nat_le_sum_of_mem (List.mem_map.mpr ⟨ant, hant_mem, rfl⟩)
                    have hant_ks := size_bFormToKS_le true ant
                    have hc_ks := size_bFormToKS_le true c
                    have hc1 := maxFormSize_ksPlus_general_cocontr (frag := .sks)
                      (by decide : CoSFrag.le .ksPlus .sks) (KSForm.bigAnd ksPrev)
                    have hp1 := maxFormSize_ksUp_bigAnd_proj (frag := .sks)
                      (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
                    have hp2 := maxFormSize_ksUp_bigAnd_proj (frag := .sks)
                      (by decide : CoSFrag.le .ksUp .sks) ksPrev j _ hj'
                    have hcong := CoSDeriv.maxFormSize_andCong dP1 dP2
                    have hmp := maxFormSize_sks_mp_pair (bFormToKS true ant) (bFormToKS true c)
                    have htr1 := CoSDeriv.maxFormSize_trans dCC ((dP1.andCong dP2).trans dMP)
                    have htr2 := CoSDeriv.maxFormSize_trans (dP1.andCong dP2) dMP
                    dsimp only [dCC, dP1, dP2, dMP, ksPrev, DAGStep.formula] at *
                    omega
          | var _ | bot | top | neg _ | and _ _ | or _ _ => simp at hv

private def dagStepToSKS (prev : List BForm) (s : DAGStep) (hv : s.isValid prev = true) :
    CoSDeriv .sks (KSForm.bigAnd (prev.map (bFormToKS true))) (bFormToKS true s.formula) :=
  (dagStepToSKSBundle prev s hv).1

private theorem stepCount_dagStepToSKS (prev : List BForm) (s : DAGStep)
    (hv : s.isValid prev = true) :
    (dagStepToSKS prev s hv).stepCount ≤
      12 * (KSForm.bigAnd (prev.map (bFormToKS true))).size + 40 * s.formula.bSize + 25 *
        (prev.map BForm.bSize).sum + 10 :=
  (dagStepToSKSBundle prev s hv).2.1

private theorem maxFormSize_dagStepToSKS (prev : List BForm) (s : DAGStep)
    (hv : s.isValid prev = true) :
    (dagStepToSKS prev s hv).maxFormSize ≤
      3 * (KSForm.bigAnd (prev.map (bFormToKS true))).size + 4 * s.formula.bSize +
        2 * (prev.map BForm.bSize).sum + 12 :=
  (dagStepToSKSBundle prev s hv).2.2

/-- Helper: every `BForm` has `bSize ≥ 1`. -/
private theorem bForm_bSize_pos (f : BForm) : 1 ≤ f.bSize := by
  cases f <;> simp [BForm.bSize]

/-- Helper: bound `(bigAnd (fs.map (bFormToKS true))).size ≤ 2 * (fs.map BForm.bSize).sum + 1`. -/
private theorem size_bigAnd_bFormToKS_le (fs : List BForm) :
    (KSForm.bigAnd (fs.map (bFormToKS true))).size ≤ 2 * (fs.map BForm.bSize).sum + 1 := by
  induction fs with
  | nil => simp [KSForm.bigAnd, KSForm.size]
  | cons f rest ih =>
      have h1 := size_bFormToKS_le true f
      have h2 := bForm_bSize_pos f
      simp only [List.map_cons, KSForm.bigAnd, KSForm.size, List.sum_cons]; omega

/-- Helper: build the prefix conjunction of the first `k` lines of a `DAGFregeProof` in `SKS`. -/
private def dagPrefixToSKS (steps : List DAGStep) (hv : DAGStepsValid steps) :
    (k : Nat) → k ≤ steps.length →
    SKSProof (KSForm.bigAnd (((steps.take k).map DAGStep.formula).map (bFormToKS true)))
  | 0, _ => .refl .tt
  | k + 1, hk =>
      let hlt : k < steps.length := Nat.lt_of_succ_le hk
      let prev := (steps.take k).map DAGStep.formula
      let s := steps[k]
      let hs : s.isValid prev = true := hv k hlt
      let dPrev := dagPrefixToSKS steps hv k (Nat.le_of_lt hlt)
      let dStep := dagStepToSKS prev s hs
      let dExt : CoSDeriv .sks (KSForm.bigAnd (prev.map (bFormToKS true)))
          (KSForm.bigAnd (prev.map (bFormToKS true) ++ [bFormToKS true s.formula])) :=
        (ksPlus_general_cocontr (frag := .sks) (by decide : CoSFrag.le .ksPlus .sks) _).trans <|
        (dStep.inCtx (.andR (KSForm.bigAnd (prev.map (bFormToKS true))) .hole)).trans <|
        ks_bigAnd_snoc (bFormToKS true s.formula) (prev.map (bFormToKS true))
      have heq : KSForm.bigAnd (prev.map (bFormToKS true) ++ [bFormToKS true s.formula]) =
          KSForm.bigAnd (((steps.take (k + 1)).map DAGStep.formula).map (bFormToKS true)) := by
        rw [List.take_succ_eq_append_getElem hlt, List.map_append, List.map_append]
        rfl
      (dPrev.trans dExt).trans (CoSDeriv.castEq heq)

/-- Step-count and max-formula-size bounds for `dagPrefixToSKS`. -/
private theorem dagPrefixToSKS_bounds (steps : List DAGStep) (hv : DAGStepsValid steps) :
    ∀ (k : Nat) (hk : k ≤ steps.length),
      let S := ((steps.map DAGStep.formula).map BForm.bSize).sum
      (dagPrefixToSKS steps hv k hk).stepCount ≤ k * (120 * S + 40) ∧
      (dagPrefixToSKS steps hv k hk).maxFormSize ≤ 20 * S + 20 := by
  have hsum_take : ∀ (xs : List Nat) (k : Nat), (xs.take k).sum ≤ xs.sum := by
    intro xs k
    conv_rhs => rw [← List.take_append_drop k xs]
    rw [List.sum_append]; exact Nat.le_add_right _ _
  intro k
  induction k with
  | zero =>
      intro hk
      simp [dagPrefixToSKS, KSForm.size]
  | succ k ih =>
      intro hk
      set S := ((steps.map DAGStep.formula).map BForm.bSize).sum
      have hlt : k < steps.length := Nat.lt_of_succ_le hk
      obtain ⟨ih1, ih2⟩ := ih (Nat.le_of_lt hlt)
      set prev := (steps.take k).map DAGStep.formula
      set s := steps[k]
      have hprev_sum : (prev.map BForm.bSize).sum ≤ S := by
        have h1 : prev.map BForm.bSize = ((steps.map DAGStep.formula).map BForm.bSize).take k := by
          simp [prev, List.map_take]
        rw [h1]; exact hsum_take _ k
      have hs_le : s.formula.bSize ≤ S := by
        refine nat_le_sum_of_mem ?_
        exact List.mem_map.mpr ⟨s.formula, List.mem_map.mpr ⟨s, List.getElem_mem hlt, rfl⟩, rfl⟩
      have hba : (KSForm.bigAnd (prev.map (bFormToKS true))).size ≤ 2 * S + 1 :=
        Nat.le_trans (size_bigAnd_bFormToKS_le prev) (by omega)
      have hlen : prev.length ≤ S := by
        have h1 : ∀ fs : List BForm, fs.length ≤ (fs.map BForm.bSize).sum := by
          intro fs
          induction fs with
          | nil => exact Nat.le_refl 0
          | cons f rs ihr =>
              have hf := bForm_bSize_pos f
              simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
        exact Nat.le_trans (h1 prev) hprev_sum
      have hcc_sc := stepCount_ksPlus_general_cocontr (frag := .sks)
        (by decide : CoSFrag.le .ksPlus .sks) (KSForm.bigAnd (prev.map (bFormToKS true)))
      have hcc_mf := maxFormSize_ksPlus_general_cocontr (frag := .sks)
        (by decide : CoSFrag.le .ksPlus .sks) (KSForm.bigAnd (prev.map (bFormToKS true)))
      have hds_sc := stepCount_dagStepToSKS prev s (hv k hlt)
      have hds_mf := maxFormSize_dagStepToSKS prev s (hv k hlt)
      have hsn_sc := stepCount_ks_bigAnd_snoc (frag := .sks) (bFormToKS true s.formula)
        (prev.map (bFormToKS true))
      have hsn_mf := maxFormSize_ks_bigAnd_snoc (frag := .sks) (bFormToKS true s.formula)
        (prev.map (bFormToKS true))
      have hs_ks := size_bFormToKS_le true s.formula
      have hba_app :
          (KSForm.bigAnd (prev.map (bFormToKS true) ++ [bFormToKS true s.formula])).size ≤
            (KSForm.bigAnd (prev.map (bFormToKS true))).size + (bFormToKS true s.formula).size + 3 :=
        Nat.le_trans (ks_bigAnd_snoc (frag := .sks) (bFormToKS true s.formula)
          (prev.map (bFormToKS true))).end_size_le_maxFormSize hsn_mf
      have hmul : (k + 1) * (120 * S + 40) = k * (120 * S + 40) + (120 * S + 40) := by
        rw [Nat.add_mul, Nat.one_mul]
      constructor
      · simp only [dagPrefixToSKS, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq,
          CoSDeriv.stepCount_inCtx, List.length_map] at hsn_sc ⊢
        dsimp only [prev, s] at *
        omega
      · simp only [dagPrefixToSKS, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq,
          CoSDeriv.maxFormSize_inCtx, KSCtx.size]
        dsimp only [prev, s] at *
        omega

/-- **Bruscoli–Guglielmi Direction 1 (`sks_p_simulates_dagFrege`, `Frege ≤_p SKS`):**
every Hilbert `DAGFregeProof φ` compiles into an `SKSProof (bFormToKS true φ)` of explicit cubic
symbol size `≤ 2 ^ 12 * (π.dagSize + 1) ^ 3`. -/
theorem sks_p_simulates_dagFrege {φ : BForm} (π : DAGFregeProof φ) :
    ∃ π' : SKSProof (bFormToKS true φ),
      π'.symbolSize ≤ 2 ^ 12 * (π.dagSize + 1) ^ 3 := by
  have hpos : 0 < π.steps.length := list_length_pos_of_ne_nil π.nonempty
  let ksLines := ((π.steps.take π.steps.length).map DAGStep.formula).map (bFormToKS true)
  have hlast : ksLines[π.steps.length - 1]? = some (bFormToKS true φ) := by
    dsimp only [ksLines]
    rw [List.take_length, List.getElem?_map, List.getElem?_map,
      List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos)]
    simp only [Option.map_some, Option.some.injEq]
    rw [← List.getLast_eq_getElem π.nonempty, π.concl_eq]
  let dPref := dagPrefixToSKS π.steps π.valid π.steps.length (Nat.le_refl _)
  let dProj := ksUp_bigAnd_proj (frag := .sks) (Nat.le_succ 2) ksLines (π.steps.length - 1)
    (bFormToKS true φ) hlast
  refine ⟨dPref.trans dProj, ?_⟩
  obtain ⟨hPref_sc, hPref_mf⟩ := dagPrefixToSKS_bounds π.steps π.valid π.steps.length (Nat.le_refl _)
  have hlen : π.steps.length ≤ π.dagSize := π.length_le_dagSize
  have hba : (KSForm.bigAnd ksLines).size ≤ 2 * π.dagSize + 1 := by
    dsimp only [ksLines]
    rw [List.take_length]
    exact size_bigAnd_bFormToKS_le π.lines
  have hProj_sc := stepCount_ksUp_bigAnd_proj (frag := .sks) (Nat.le_succ 2) ksLines _ _ hlast
  have hProj_mf := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (Nat.le_succ 2) ksLines _ _ hlast
  have hsz := (dPref.trans dProj).symbolSize_le_steps_mul_max
  set S := π.dagSize
  have hsc : (dPref.trans dProj).stepCount + 1 ≤ 128 * (S + 1) ^ 2 := by
    rw [CoSDeriv.stepCount_trans]
    dsimp only [dPref, dProj]
    have hmul : π.steps.length * (120 * S + 40) ≤ S * (120 * S + 40) :=
      Nat.mul_le_mul_right _ hlen
    have hexp : 128 * (S + 1) ^ 2 = 128 * (S * S + 2 * S + 1) := by
      have hsq : (S + 1) ^ 2 = S * S + 2 * S + 1 := by
        rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      rw [hsq]
    have h1 : S * (120 * S + 40) = 120 * (S * S) + 40 * S := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm S 120, Nat.mul_assoc, Nat.mul_comm S 40]
    have hS : ((π.steps.map DAGStep.formula).map BForm.bSize).sum = S := rfl
    rw [hS] at hPref_sc
    omega
  have hmf : (dPref.trans dProj).maxFormSize ≤ 32 * (S + 1) := by
    rw [CoSDeriv.maxFormSize_trans]
    dsimp only [dPref, dProj]
    have hS : ((π.steps.map DAGStep.formula).map BForm.bSize).sum = S := rfl
    rw [hS] at hPref_mf
    omega
  calc (dPref.trans dProj).symbolSize
      ≤ ((dPref.trans dProj).stepCount + 1) * (dPref.trans dProj).maxFormSize := hsz
    _ ≤ (128 * (S + 1) ^ 2) * (32 * (S + 1)) := Nat.mul_le_mul hsc hmf
    _ = 2 ^ 12 * (S + 1) ^ 3 := by
        rw [Nat.pow_succ (S + 1) 2]
        have h128 : 128 * 32 = 2 ^ 12 := rfl
        rw [← Nat.mul_assoc, Nat.mul_assoc 128, Nat.mul_comm ((S + 1) ^ 2) 32,
          ← Nat.mul_assoc 128, h128, Nat.mul_assoc (2 ^ 12)]

/-- **Tree-Like Frege to `SKS` (`sks_p_simulates_treeFrege`):** immediate corollary via
`treeToDAGFrege`. -/
theorem sks_p_simulates_treeFrege {φ : BForm} (π : TreeFregeProof φ) :
    ∃ π' : SKSProof (bFormToKS true φ),
      π'.symbolSize ≤ 2 ^ 12 * (π.treeSize + 1) ^ 3 := by
  obtain ⟨π', hsz⟩ := sks_p_simulates_dagFrege (treeToDAGFrege π)
  have hle := treeToDAGFrege_size π
  refine ⟨π', Nat.le_trans hsz (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 3))⟩

/-! ## Section 3: Gentzen Sequent Calculus `LK` to `SKS` (`sks_p_simulates_lk`) -/

/-- Pure `KS` membership injection into `bigOr`: `φ ∈ fs → φ ⊢_{KS} bigOr fs`. -/
def ks_bigOr_mem {frag : CoSFrag} (φ : KSForm) :
    (fs : List KSForm) → φ ∈ fs → CoSDeriv frag φ (KSForm.bigOr fs)
  | [], h => nomatch h
  | f :: rest, h =>
      if heq : φ = f then
        (CoSDeriv.castEq heq).trans (ks_weak_orR f (KSForm.bigOr rest))
      else
        have hmem : φ ∈ rest := by
          rcases List.mem_cons.mp h with rfl | hr
          · exact absurd rfl heq
          · exact hr
        (ks_bigOr_mem φ rest hmem).trans (ks_weak_orL f (KSForm.bigOr rest))

/-- Step-count bound for `ks_bigOr_mem`: `≤ 2 * (bigOr fs).size`. -/
theorem stepCount_ks_bigOr_mem {frag : CoSFrag} (φ : KSForm) :
    ∀ (fs : List KSForm) (h : φ ∈ fs),
      (ks_bigOr_mem (frag := frag) φ fs h).stepCount ≤ 2 * (KSForm.bigOr fs).size
  | [], h => nomatch h
  | f :: rest, h => by
      dsimp only [ks_bigOr_mem]
      split
      · rename_i heq; subst heq
        have h1 := stepCount_ks_weak_orR (frag := frag) φ (KSForm.bigOr rest)
        have hφ := φ.size_pos
        simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq, KSForm.bigOr, KSForm.size]
        omega
      · rename_i hne
        have hmem : φ ∈ rest := by
          rcases List.mem_cons.mp h with rfl | hr
          · exact absurd rfl hne
          · exact hr
        have ih := stepCount_ks_bigOr_mem (frag := frag) φ rest hmem
        have h1 := stepCount_ks_weak_orL (frag := frag) f (KSForm.bigOr rest)
        simp only [CoSDeriv.stepCount_trans, KSForm.bigOr, KSForm.size]; omega

/-- Exact max-formula-size bound for `ks_bigOr_mem`: `≤ (bigOr fs).size`. -/
theorem maxFormSize_ks_bigOr_mem {frag : CoSFrag} (φ : KSForm) :
    ∀ (fs : List KSForm) (h : φ ∈ fs),
      (ks_bigOr_mem (frag := frag) φ fs h).maxFormSize ≤ (KSForm.bigOr fs).size
  | [], h => nomatch h
  | f :: rest, h => by
      dsimp only [ks_bigOr_mem]
      split
      · rename_i heq; subst heq
        have h1 := maxFormSize_ks_weak_orR (frag := frag) φ (KSForm.bigOr rest)
        simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq, KSForm.bigOr,
          KSForm.size] at h1 ⊢; omega
      · rename_i hne
        have hmem : φ ∈ rest := by
          rcases List.mem_cons.mp h with rfl | hr
          · exact absurd rfl hne
          · exact hr
        have ih := maxFormSize_ks_bigOr_mem (frag := frag) φ rest hmem
        have h1 := maxFormSize_ks_weak_orL (frag := frag) f (KSForm.bigOr rest)
        simp only [CoSDeriv.maxFormSize_trans, KSForm.bigOr, KSForm.size]; omega

/-- Helper: combine two sequents with shared context
`(G ∨ (A ∨ D)) ∧ (G ∨ (B ∨ D)) ⊢_{KS} G ∨ ((A ∧ B) ∨ D)`. -/
private def ks_seq_andR {frag : CoSFrag} (G A B D : KSForm) :
    CoSDeriv frag (.and (.or G (.or A D)) (.or G (.or B D))) (.or G (.or (.and A B) D)) :=
  ((ksStep (.orComm G (.or A D)) rfl).andCong (ksStep (.orComm G (.or B D)) rfl)).trans <|
  (ks_pull_or_and (.or A D) (.or B D) G).trans <|
  ((ks_pull_or_and A B D).inCtx (.orL .hole G)).trans <|
  ksStep (.orComm (.or (.and A B) D) G) rfl

/-- Helper: combine two sequents with shared context
`((A ∨ G) ∨ D) ∧ ((B ∨ G) ∨ D) ⊢_{KS} ((A ∧ B) ∨ G) ∨ D`. -/
private def ks_seq_orL {frag : CoSFrag} (A B G D : KSForm) :
    CoSDeriv frag (.and (.or (.or A G) D) (.or (.or B G) D)) (.or (.or (.and A B) G) D) :=
  (ks_pull_or_and (.or A G) (.or B G) D).trans <|
  ((ks_pull_or_and A B G).inCtx (.orL .hole D))

/-- Clean cut of two `KSForm` sequents: `(G ∨ (A ∨ D)) ∧ ((A* ∨ G) ∨ D) ⊢_{SKS} G ∨ D`. -/
def sks_cut_sequents (G A D : KSForm) :
    CoSDeriv .sks (.and (.or G (.or A D)) (.or (.or A.dual G) D)) (.or G D) :=
  let p1 : CoSDeriv .sks (.or G (.or A D)) (.or A (.or G D)) :=
    (ksStep (.orAssocR G A D) rfl).trans <|
    ((ksStep (.orComm G A) rfl).inCtx (.orL .hole D)).trans <|
    ksStep (.orAssocL A G D) rfl
  let p2 : CoSDeriv .sks (.or (.or A.dual G) D) (.or A.dual (.or G D)) :=
    ksStep (.orAssocL A.dual G D) rfl
  (p1.andCong p2).trans <|
  (ks_pull_or_and A A.dual (.or G D)).trans <|
  ((sks_general_cut A).inCtx (.orL .hole (.or G D))).trans <|
  (ksStep (.orComm .ff (.or G D)) rfl).trans <|
  ksStep (.orUnitElim (.or G D)) rfl

/-- Step-count bound for `sks_cut_sequents`. -/
theorem stepCount_sks_cut_sequents (G A D : KSForm) :
    (sks_cut_sequents G A D).stepCount ≤ 20 * A.size + 6 * (G.size + D.size) + 20 := by
  have h1 := stepCount_ks_pull_or_and (frag := .sks) A A.dual (.or G D)
  have h2 := stepCount_sks_general_cut A
  simp [sks_cut_sequents, ksStep, CoSDeriv.single, KSForm.size] at h1 ⊢; omega

/-- Max-formula-size bound for `sks_cut_sequents`. -/
theorem maxFormSize_sks_cut_sequents (G A D : KSForm) :
    (sks_cut_sequents G A D).maxFormSize ≤ 3 * (G.size + A.size + D.size) + 12 := by
  have h1 := maxFormSize_ks_pull_or_and (frag := .sks) A A.dual (.or G D)
  have h2 := maxFormSize_sks_general_cut A
  have hcong := CoSDeriv.maxFormSize_andCong
    ((ksStep (frag := .sks) (.orAssocR G A D) rfl).trans <|
      ((ksStep (.orComm G A) rfl).inCtx (.orL .hole D)).trans <|
      ksStep (.orAssocL A G D) rfl)
    (ksStep (frag := .sks) (.orAssocL A.dual G D) rfl)
  simp [sks_cut_sequents, ksStep, CoSDeriv.single, CoSDeriv.inCtx, KSCtx.size, KSForm.size,
    KSForm.dual_size] at h1 h2 hcong ⊢
  omega

/-- Tight max-formula-size bound for `ks_bigOr_subset` via a clean direct proof (avoids linear
blowup in `L₁.length`): `≤ (bigOr L₁).size + (bigOr L₂).size + 2 * (bigOr L₂).size`?
Specifically, `ks_bigOr_subset` replaces elements of `L₁` one by one into `L₂`, so we use
`ks_bigOr_subset_tight` that folds `L₁` directly into `L₂` via `bigOr L₁ ∨ bigOr L₂ ⊢ bigOr L₂`! -/
def ks_bigOr_fold {frag : CoSFrag} (L₂ : List KSForm) :
    (L₁ : List KSForm) → (∀ x ∈ L₁, x ∈ L₂) →
    CoSDeriv frag (.or (KSForm.bigOr L₁) (KSForm.bigOr L₂)) (KSForm.bigOr L₂)
  | [], _ =>
      (ksStep (.orComm .ff (KSForm.bigOr L₂)) rfl).trans (ksStep (.orUnitElim (KSForm.bigOr L₂)) rfl)
  | x :: rest, hsub =>
      -- `(x ∨ bigOr rest) ∨ B ⊢ (bigOr rest ∨ x) ∨ B ⊢ bigOr rest ∨ (x ∨ B)`
      -- `⊢ bigOr rest ∨ (B ∨ B) ⊢ bigOr rest ∨ B ⊢ B`
      ((ksStep (.orComm x (KSForm.bigOr rest)) rfl).inCtx (.orL .hole (KSForm.bigOr L₂))).trans <|
      (ksStep (.orAssocL (KSForm.bigOr rest) x (KSForm.bigOr L₂)) rfl).trans <|
      ((ks_bigOr_mem x L₂ (hsub x List.mem_cons_self)).inCtx
        (.orR (KSForm.bigOr rest) (.orL .hole (KSForm.bigOr L₂)))).trans <|
      ((ks_general_contr (KSForm.bigOr L₂)).inCtx (.orR (KSForm.bigOr rest) .hole)).trans <|
      ks_bigOr_fold L₂ rest (fun y hy => hsub y (List.mem_cons_of_mem _ hy))

/-- Tight pure `KS` structural subsumption `bigOr L₁ ⊢_{KS} bigOr L₂` with strictly linear
`maxFormSize ≤ (bigOr L₁).size + 2 * (bigOr L₂).size + 2`! -/
def ks_bigOr_sub {frag : CoSFrag} (L₁ L₂ : List KSForm) (hsub : ∀ x ∈ L₁, x ∈ L₂) :
    CoSDeriv frag (KSForm.bigOr L₁) (KSForm.bigOr L₂) :=
  (ks_weak_orR (KSForm.bigOr L₁) (KSForm.bigOr L₂)).trans (ks_bigOr_fold L₂ L₁ hsub)

/-- Step-count bound for `ks_bigOr_sub`: `≤ (L₁.length + 1) * (8 * (bigOr L₂).size + 5)`. -/
theorem stepCount_ks_bigOr_sub {frag : CoSFrag} (L₁ L₂ : List KSForm) (hsub : ∀ x ∈ L₁, x ∈ L₂) :
    (ks_bigOr_sub (frag := frag) L₁ L₂ hsub).stepCount ≤
      (L₁.length + 1) * (8 * (KSForm.bigOr L₂).size + 5) := by
  have hfold : ∀ (xs : List KSForm) (hx : ∀ y ∈ xs, y ∈ L₂),
      (ks_bigOr_fold (frag := frag) L₂ xs hx).stepCount ≤
        xs.length * (8 * (KSForm.bigOr L₂).size + 5) + 2 := by
    intro xs
    induction xs with
    | nil => intro _; simp [ks_bigOr_fold, ksStep, CoSDeriv.single]
    | cons x rest ih =>
        intro hx
        have h1 := stepCount_ks_bigOr_mem (frag := frag) x L₂ (hx x List.mem_cons_self)
        have h2 := stepCount_ks_general_contr (frag := frag) (KSForm.bigOr L₂)
        have h3 := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        have hmul : (rest.length + 1) * (8 * (KSForm.bigOr L₂).size + 5) =
            rest.length * (8 * (KSForm.bigOr L₂).size + 5) + (8 * (KSForm.bigOr L₂).size + 5) := by
          rw [Nat.add_mul, Nat.one_mul]
        simp [ks_bigOr_fold, ksStep, CoSDeriv.single, CoSDeriv.inCtx]; omega
  have h1 := stepCount_ks_weak_orR (frag := frag) (KSForm.bigOr L₁) (KSForm.bigOr L₂)
  have h2 := hfold L₁ hsub
  have hmul : (L₁.length + 1) * (8 * (KSForm.bigOr L₂).size + 5) =
      L₁.length * (8 * (KSForm.bigOr L₂).size + 5) + (8 * (KSForm.bigOr L₂).size + 5) := by
    rw [Nat.add_mul, Nat.one_mul]
  simp only [ks_bigOr_sub, CoSDeriv.stepCount_trans]
  omega

/-- Strictly linear max-formula-size bound for `ks_bigOr_sub`:
`≤ (bigOr L₁).size + 2 * (bigOr L₂).size + 2`. -/
theorem maxFormSize_ks_bigOr_sub {frag : CoSFrag} (L₁ L₂ : List KSForm) (hsub : ∀ x ∈ L₁, x ∈ L₂) :
    (ks_bigOr_sub (frag := frag) L₁ L₂ hsub).maxFormSize ≤
      (KSForm.bigOr L₁).size + 2 * (KSForm.bigOr L₂).size + 2 := by
  have hfold : ∀ (xs : List KSForm) (hx : ∀ y ∈ xs, y ∈ L₂),
      (ks_bigOr_fold (frag := frag) L₂ xs hx).maxFormSize ≤
        (KSForm.bigOr xs).size + 2 * (KSForm.bigOr L₂).size + 2 := by
    intro xs
    induction xs with
    | nil =>
        intro _
        simp [ks_bigOr_fold, ksStep, CoSDeriv.single, KSForm.bigOr, KSForm.size]; omega
    | cons x rest ih =>
        intro hx
        have h1 := maxFormSize_ks_bigOr_mem (frag := frag) x L₂ (hx x List.mem_cons_self)
        have h2 := maxFormSize_ks_general_contr (frag := frag) (KSForm.bigOr L₂)
        have h3 := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
        have hxpos := x.size_pos
        simp [ks_bigOr_fold, ksStep, CoSDeriv.single, CoSDeriv.inCtx, KSCtx.size,
          KSForm.bigOr, KSForm.size] at h1 h2 h3 ⊢
        omega
  have h1 := maxFormSize_ks_weak_orR (frag := frag) (KSForm.bigOr L₁) (KSForm.bigOr L₂)
  have h2 := hfold L₁ hsub
  simp only [ks_bigOr_sub, CoSDeriv.maxFormSize_trans]
  omega

/-- Helper: bound `bigAnd (prev.map classicalSeqToKS)` by `6 * sumSizes prev + 1`. -/
private theorem size_bigAnd_classicalSeq_le (prev : List ClassicalSequent) :
    (KSForm.bigAnd (prev.map classicalSeqToKS)).size ≤
      6 * (prev.foldl (fun acc Q => acc + Q.size) 0) + 1 := by
  have hfold : ∀ (xs : List ClassicalSequent) (init : Nat),
      xs.foldl (fun acc Q => acc + Q.size) init =
        init + xs.foldl (fun acc Q => acc + Q.size) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x rs ih =>
        intro init
        simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + x.size), ih x.size]
        omega
  induction prev with
  | nil => simp [KSForm.bigAnd, KSForm.size]
  | cons Q rest ih =>
      have hQ := size_classicalSeqToKS_le Q
      have hQpos : 1 ≤ Q.size := by simp [ClassicalSequent.size]
      simp only [List.map_cons, KSForm.bigAnd, KSForm.size, List.foldl_cons, Nat.zero_add]
      rw [hfold rest Q.size]
      omega

/-- Helper: every element `Q ∈ prev` satisfies `Q.size ≤ prev.foldl (fun acc R => acc + R.size) 0`. -/
private theorem seqSize_le_foldl_sum (prev : List ClassicalSequent) {Q : ClassicalSequent}
    (hQ : Q ∈ prev) : Q.size ≤ prev.foldl (fun acc R => acc + R.size) 0 := by
  have hfold : ∀ (xs : List ClassicalSequent) (init : Nat),
      xs.foldl (fun acc R => acc + R.size) init =
        init + xs.foldl (fun acc R => acc + R.size) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x rs ih =>
        intro init; simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + x.size), ih x.size]; omega
  induction prev with
  | nil => cases hQ
  | cons x rs ih =>
      simp only [List.foldl_cons, Nat.zero_add]; rw [hfold rs x.size]
      rcases List.mem_cons.mp hQ with rfl | hr
      · exact Nat.le_add_right _ _
      · exact Nat.le_trans (ih hr) (Nat.le_add_left _ _)

/-- Helper: length of `Q.lhs` or `Q.rhs` is bounded by `Q.size`. -/
private theorem seq_list_length_le_size (Q : ClassicalSequent) :
    Q.lhs.length ≤ Q.size ∧ Q.rhs.length ≤ Q.size := by
  have hl : ∀ fs : List ClassicalForm, fs.length ≤ ClassicalForm.listSize fs := by
    intro fs
    induction fs with
    | nil => exact Nat.le_refl 0
    | cons f rs ih =>
        have hf := f.size_pos
        simp only [List.length_cons, ClassicalForm.listSize]; omega
  have h1 := hl Q.lhs
  have h2 := hl Q.rhs
  simp only [ClassicalSequent.size]; omega

/-- Compile one valid pure `LKStep` (with `hyps = []`) given the `bigAnd` prefix of prior translated
sequents into an `SKS` derivation of `classicalSeqToKS s.sequent`, bundled with its exact
step-count and max-formula-size bounds. -/
private def lkStepToSKSBundle (prev : List ClassicalSequent) (s : LKStep)
    (hv : s.isValid [] prev = true) :
    let P := prev.foldl (fun acc Q => acc + Q.size) 0
    let M := s.sequent.size + P + 1
    { d : CoSDeriv .sks (KSForm.bigAnd (prev.map classicalSeqToKS)) (classicalSeqToKS s.sequent) //
      d.stepCount ≤ 110 * M ^ 2 + 110 ∧ d.maxFormSize ≤ 35 * M + 40 } := by
  let ksPrev := prev.map classicalSeqToKS
  set P := prev.foldl (fun acc Q => acc + Q.size) 0
  have hba : (KSForm.bigAnd ksPrev).size ≤ 6 * P + 1 := size_bigAnd_classicalSeq_le prev
  have hM1 : 1 ≤ s.sequent.size + P + 1 := by omega
  have hMle : s.sequent.size + P + 1 ≤ (s.sequent.size + P + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ hM1
  let dCC := ksPlus_general_cocontr (frag := .sks)
    (by decide : CoSFrag.le .ksPlus .sks) (KSForm.bigAnd ksPrev)
  let dCW := ksUp_general_coweak (frag := .sks)
    (by decide : CoSFrag.le .ksUp .sks) (KSForm.bigAnd ksPrev)
  have hcc_sc := stepCount_ksPlus_general_cocontr (frag := .sks)
    (by decide : CoSFrag.le .ksPlus .sks) (KSForm.bigAnd ksPrev)
  have hcc_mf := maxFormSize_ksPlus_general_cocontr (frag := .sks)
    (by decide : CoSFrag.le .ksPlus .sks) (KSForm.bigAnd ksPrev)
  have hcw_sc := stepCount_ksUp_general_coweak (frag := .sks)
    (by decide : CoSFrag.le .ksUp .sks) (KSForm.bigAnd ksPrev)
  have hcw_mf := maxFormSize_ksUp_general_coweak (frag := .sks)
    (by decide : CoSFrag.le .ksUp .sks) (KSForm.bigAnd ksPrev)
  cases s with
  | hyp H => simp [LKStep.isValid] at hv
  | ax φ =>
      let A := classicalToKS true φ
      let d1 : SKSProof (.or A A.dual) := ks_general_id A
      let d2 : CoSDeriv .sks (.or A A.dual) (.or A.dual A) := ksStep (.orComm A A.dual) rfl
      let d3 : CoSDeriv .sks (.or A.dual A) (.or (.or A.dual .ff) (.or A .ff)) :=
        (ksStep (.orUnitIntro A.dual) rfl).orCong (ksStep (.orUnitIntro A) rfl)
      let dCast : CoSDeriv .sks (.or (.or A.dual .ff) (.or A .ff))
          (classicalSeqToKS (LKStep.ax φ).sequent) :=
        CoSDeriv.castEq (by simp [A, classicalSeqToKS, LKStep.sequent, KSForm.bigOr, classicalToKS_dual])
      refine ⟨dCW.trans ((d1.trans (d2.trans d3)).trans dCast), ?_, ?_⟩
      · have hφ := size_classicalToKS_le true φ
        have h1 := stepCount_ks_general_id (frag := .sks) A
        have hseq : φ.size ≤ (LKStep.ax φ).sequent.size + P + 1 := by
          simp [LKStep.sequent, ClassicalSequent.size, ClassicalForm.listSize]; omega
        have ht1 := CoSDeriv.stepCount_trans dCW ((d1.trans (d2.trans d3)).trans dCast)
        have ht2 := CoSDeriv.stepCount_trans (d1.trans (d2.trans d3)) dCast
        have ht3 := CoSDeriv.stepCount_trans d1 (d2.trans d3)
        have ht4 := CoSDeriv.stepCount_trans d2 d3
        have hc := CoSDeriv.stepCount_castEq (frag := .sks)
          (by simp [A, classicalSeqToKS, LKStep.sequent, KSForm.bigOr, classicalToKS_dual] :
            KSForm.or (.or A.dual .ff) (.or A .ff) = classicalSeqToKS (LKStep.ax φ).sequent)
        have hd2 : d2.stepCount = 1 := rfl
        have hd3 : d3.stepCount = 2 := by
          dsimp only [d3]; rw [CoSDeriv.stepCount_orCong]; rfl
        dsimp only [dCW, d1, dCast, A] at h1 ht1 ht2 ht3 ht4 hc ⊢
        omega
      · have hφ := size_classicalToKS_le true φ
        have h2 := maxFormSize_ks_general_id (frag := .sks) A
        have hseq : φ.size ≤ (LKStep.ax φ).sequent.size + P + 1 := by
          simp [LKStep.sequent, ClassicalSequent.size, ClassicalForm.listSize]; omega
        have ht1 := CoSDeriv.maxFormSize_trans dCW ((d1.trans (d2.trans d3)).trans dCast)
        have ht2 := CoSDeriv.maxFormSize_trans (d1.trans (d2.trans d3)) dCast
        have ht3 := CoSDeriv.maxFormSize_trans d1 (d2.trans d3)
        have ht4 := CoSDeriv.maxFormSize_trans d2 d3
        have hc := CoSDeriv.maxFormSize_castEq (frag := .sks)
          (by simp [A, classicalSeqToKS, LKStep.sequent, KSForm.bigOr, classicalToKS_dual] :
            KSForm.or (.or A.dual .ff) (.or A .ff) = classicalSeqToKS (LKStep.ax φ).sequent)
        have hd3_sz : d3.maxFormSize ≤ 2 * A.size + 5 := by
          have h := CoSDeriv.maxFormSize_orCong
            (ksStep (frag := .sks) (.orUnitIntro A.dual) rfl)
            (ksStep (frag := .sks) (.orUnitIntro A) rfl)
          dsimp only [d3]
          simp only [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem,
            CoSLocalRule.concl, KSForm.size, KSForm.dual_size] at h ⊢
          omega
        have hd2_sz : d2.maxFormSize ≤ 2 * A.size + 1 := by
          dsimp only [d2]
          simp only [ksStep, CoSDeriv.single, CoSDeriv.maxFormSize, CoSLocalRule.prem,
            CoSLocalRule.concl, KSForm.size, KSForm.dual_size]
          omega
        rw [ht1, ht2, ht3, ht4, hc]
        simp only [KSForm.size, KSForm.dual_size]
        dsimp only [dCW, d1, A] at h2 hd2_sz hd3_sz ⊢
        omega
  | botL =>
      let hb : SKSProof (.or (.or .tt .ff) .ff) :=
        (ksStep (.orUnitIntro .tt) rfl).trans (ksStep (.orUnitIntro (.or .tt .ff)) rfl)
      let dCast : CoSDeriv .sks (.or (.or .tt .ff) .ff) (classicalSeqToKS LKStep.botL.sequent) :=
        CoSDeriv.castEq (by simp [classicalSeqToKS, LKStep.sequent, KSForm.bigOr, classicalToKS])
      refine ⟨dCW.trans (hb.trans dCast), ?_, ?_⟩
      · have ht1 := CoSDeriv.stepCount_trans dCW (hb.trans dCast)
        have ht2 := CoSDeriv.stepCount_trans hb dCast
        have hc : dCast.stepCount = 0 := CoSDeriv.stepCount_castEq _
        have hhb : hb.stepCount = 2 := rfl
        dsimp only [dCW] at ht1 ⊢; omega
      · have ht1 := CoSDeriv.maxFormSize_trans dCW (hb.trans dCast)
        have ht2 := CoSDeriv.maxFormSize_trans hb dCast
        have hc : dCast.maxFormSize = 5 := CoSDeriv.maxFormSize_castEq _
        have hhb : hb.maxFormSize = 5 := by decide
        dsimp only [dCW] at ht1 ⊢; omega
  | topR =>
      let ht : SKSProof (.or .ff (.or .tt .ff)) :=
        (ksStep (.orUnitIntro .tt) rfl).trans <|
        (ksStep (.orUnitIntro (.or .tt .ff)) rfl).trans <|
        ksStep (.orComm (.or .tt .ff) .ff) rfl
      let dCast : CoSDeriv .sks (.or .ff (.or .tt .ff)) (classicalSeqToKS LKStep.topR.sequent) :=
        CoSDeriv.castEq (by simp [classicalSeqToKS, LKStep.sequent, KSForm.bigOr, classicalToKS])
      refine ⟨dCW.trans (ht.trans dCast), ?_, ?_⟩
      · have ht1 := CoSDeriv.stepCount_trans dCW (ht.trans dCast)
        have ht2 := CoSDeriv.stepCount_trans ht dCast
        have hc : dCast.stepCount = 0 := CoSDeriv.stepCount_castEq _
        have hht : ht.stepCount = 3 := rfl
        dsimp only [dCW] at ht1 ⊢; omega
      · have ht1 := CoSDeriv.maxFormSize_trans dCW (ht.trans dCast)
        have ht2 := CoSDeriv.maxFormSize_trans ht dCast
        have hc : dCast.maxFormSize = 5 := CoSDeriv.maxFormSize_castEq _
        have hht : ht.maxFormSize = 5 := by decide
        dsimp only [dCW] at ht1 ⊢; omega
  | struct i Γ' Δ' =>
      dsimp only [LKStep.isValid] at hv
      cases hi : prev[i]? with
      | none => rw [hi] at hv; cases hv
      | some Q =>
          rw [hi, Bool.and_eq_true] at hv
          have hsubL := (listSubset_eq_true_iff Q.lhs Γ').mp hv.1
          have hsubR := (listSubset_eq_true_iff Q.rhs Δ').mp hv.2
          have hi' : ksPrev[i]? = some (classicalSeqToKS Q) := by
            dsimp only [ksPrev]; rw [List.getElem?_map, hi]; rfl
          let dP := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
            ksPrev i _ hi'
          have hsubL' : ∀ x ∈ Q.lhs.map (classicalToKS false), x ∈ Γ'.map (classicalToKS false) :=
            fun x hx => by
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
              exact List.mem_map.mpr ⟨a, hsubL a ha, rfl⟩
          have hsubR' : ∀ x ∈ Q.rhs.map (classicalToKS true), x ∈ Δ'.map (classicalToKS true) :=
            fun x hx => by
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
              exact List.mem_map.mpr ⟨a, hsubR a ha, rfl⟩
          let dL := ks_bigOr_sub (frag := .sks) (Q.lhs.map (classicalToKS false))
            (Γ'.map (classicalToKS false)) hsubL'
          let dR := ks_bigOr_sub (frag := .sks) (Q.rhs.map (classicalToKS true))
            (Δ'.map (classicalToKS true)) hsubR'
          have hQmem : Q ∈ prev := List.mem_of_getElem? hi
          have hQsz : Q.size ≤ P := seqSize_le_foldl_sum prev hQmem
          have hQlen := seq_list_length_le_size Q
          have hQks := size_classicalSeqToKS_le Q
          have hSks := size_classicalSeqToKS_le ⟨Γ', Δ'⟩
          set M' := (LKStep.struct i Γ' Δ').sequent.size + P + 1
          have hboL : (KSForm.bigOr (Γ'.map (classicalToKS false))).size ≤ 2 * M' + 3 := by
            simp only [classicalSeqToKS, KSForm.size] at hSks
            simp only [M', LKStep.sequent]; omega
          have hboR : (KSForm.bigOr (Δ'.map (classicalToKS true))).size ≤ 2 * M' + 3 := by
            simp only [classicalSeqToKS, KSForm.size] at hSks
            simp only [M', LKStep.sequent]; omega
          have hboQL : (KSForm.bigOr (Q.lhs.map (classicalToKS false))).size ≤ 2 * P + 3 := by
            simp only [classicalSeqToKS, KSForm.size] at hQks; omega
          have hboQR : (KSForm.bigOr (Q.rhs.map (classicalToKS true))).size ≤ 2 * P + 3 := by
            simp only [classicalSeqToKS, KSForm.size] at hQks; omega
          refine ⟨dP.trans (dL.orCong dR), ?_, ?_⟩
          · have hp := stepCount_ksUp_bigAnd_proj (frag := .sks)
              (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
            have hsL := stepCount_ks_bigOr_sub (frag := .sks) (Q.lhs.map (classicalToKS false))
              (Γ'.map (classicalToKS false)) hsubL'
            have hsR := stepCount_ks_bigOr_sub (frag := .sks) (Q.rhs.map (classicalToKS true))
              (Δ'.map (classicalToKS true)) hsubR'
            have hmulL : (Q.lhs.length + 1) * (8 * (KSForm.bigOr (Γ'.map (classicalToKS false))).size + 5) ≤
                M' * (16 * M' + 29) := Nat.mul_le_mul (by omega) (by omega)
            have hmulR : (Q.rhs.length + 1) * (8 * (KSForm.bigOr (Δ'.map (classicalToKS true))).size + 5) ≤
                M' * (16 * M' + 29) := Nat.mul_le_mul (by omega) (by omega)
            have hexp : M' * (16 * M' + 29) = 16 * M' ^ 2 + 29 * M' := by
              rw [Nat.pow_two, Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm M' 16, Nat.mul_assoc,
                Nat.mul_comm M' 29]
            simp only [List.length_map] at hsL hsR
            have hstep : (dP.trans (dL.orCong dR)).stepCount = dP.stepCount + (dL.stepCount + dR.stepCount) :=
              (CoSDeriv.stepCount_trans dP (dL.orCong dR)).trans
                (congrArg (dP.stepCount + ·) (CoSDeriv.stepCount_orCong dL dR))
            calc (dP.trans (dL.orCong dR)).stepCount
                = dP.stepCount + (dL.stepCount + dR.stepCount) := hstep
              _ ≤ 2 * (KSForm.bigAnd ksPrev).size +
                    ((Q.lhs.length + 1) * (8 * (KSForm.bigOr (Γ'.map (classicalToKS false))).size + 5) +
                     (Q.rhs.length + 1) * (8 * (KSForm.bigOr (Δ'.map (classicalToKS true))).size + 5)) :=
                  Nat.add_le_add hp (Nat.add_le_add hsL hsR)
              _ ≤ 110 * M' ^ 2 + 110 := by
                  have hM'le : M' ≤ M' ^ 2 := by
                    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by dsimp only [M']; omega)
                  dsimp only [M'] at hmulL hmulR hexp hM'le ⊢
                  omega
          · have hp := maxFormSize_ksUp_bigAnd_proj (frag := .sks)
              (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
            have hsL := maxFormSize_ks_bigOr_sub (frag := .sks) (Q.lhs.map (classicalToKS false))
              (Γ'.map (classicalToKS false)) hsubL'
            have hsR := maxFormSize_ks_bigOr_sub (frag := .sks) (Q.rhs.map (classicalToKS true))
              (Δ'.map (classicalToKS true)) hsubR'
            have hor := CoSDeriv.maxFormSize_orCong dL dR
            have htr : (dP.trans (dL.orCong dR)).maxFormSize = max dP.maxFormSize (dL.orCong dR).maxFormSize :=
              CoSDeriv.maxFormSize_trans dP (dL.orCong dR)
            calc (dP.trans (dL.orCong dR)).maxFormSize
                = max dP.maxFormSize (dL.orCong dR).maxFormSize := htr
              _ ≤ 35 * M' + 40 := Nat.max_le.mpr ⟨by dsimp only [dP, M'] at hp ⊢; omega,
                  Nat.le_trans hor (by dsimp only [dL, dR, M'] at hsL hsR ⊢; omega)⟩
  | andL1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hv
      have hi' : ksPrev[i]? = some (classicalSeqToKS ⟨φ :: Γ, Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hi]; rfl
      let dP := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
      let C := KSCtx.orL (.orL .hole (KSForm.bigOr (Γ.map (classicalToKS false))))
        (KSForm.bigOr (Δ.map (classicalToKS true)))
      let dW := ks_weak_orR (frag := .sks) (classicalToKS false φ) (classicalToKS false ψ)
      have hSks := size_classicalSeqToKS_le ⟨.and φ ψ :: Γ, Δ⟩
      simp only [classicalSeqToKS, List.map_cons, KSForm.bigOr, classicalToKS, KSForm.size] at hSks
      refine ⟨dP.trans (dW.inCtx C), ?_, ?_⟩
      · have hp := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hw := stepCount_ks_weak_orR (frag := .sks) (classicalToKS false φ) (classicalToKS false ψ)
        have heq : (dP.trans (dW.inCtx C)).stepCount = dP.stepCount + dW.stepCount :=
          (CoSDeriv.stepCount_trans dP (dW.inCtx C)).trans
            (congrArg (dP.stepCount + ·) (CoSDeriv.stepCount_inCtx C dW))
        calc (dP.trans (dW.inCtx C)).stepCount
            = dP.stepCount + dW.stepCount := heq
          _ ≤ 2 * (KSForm.bigAnd ksPrev).size + (2 * (classicalToKS false ψ).size + 1) :=
              Nat.add_le_add hp hw
          _ ≤ 110 * ((LKStep.andL1 i φ ψ Γ Δ).sequent.size + P + 1) ^ 2 + 110 := by
              dsimp only [LKStep.sequent] at hM1 hMle ⊢; omega
      · have hp := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hw := maxFormSize_ks_weak_orR (frag := .sks) (classicalToKS false φ) (classicalToKS false ψ)
        have heq : (dP.trans (dW.inCtx C)).maxFormSize = max dP.maxFormSize (C.size + dW.maxFormSize) :=
          (CoSDeriv.maxFormSize_trans dP (dW.inCtx C)).trans
            (congrArg (max dP.maxFormSize) (CoSDeriv.maxFormSize_inCtx C dW))
        calc (dP.trans (dW.inCtx C)).maxFormSize
            = max dP.maxFormSize (C.size + dW.maxFormSize) := heq
          _ ≤ max (KSForm.bigAnd ksPrev).size
                (C.size + ((classicalToKS false φ).size + (classicalToKS false ψ).size + 1)) :=
              Nat.max_le.mpr ⟨Nat.le_trans hp (Nat.le_max_left _ _),
                Nat.le_trans (Nat.add_le_add_left hw _) (Nat.le_max_right _ _)⟩
          _ ≤ 35 * ((LKStep.andL1 i φ ψ Γ Δ).sequent.size + P + 1) + 40 := by
              simp only [C, KSCtx.size, LKStep.sequent]; omega
  | andL2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨ψ :: Γ, Δ⟩ := of_decide_eq_true hv
      have hi' : ksPrev[i]? = some (classicalSeqToKS ⟨ψ :: Γ, Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hi]; rfl
      let dP := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
      let C := KSCtx.orL (.orL .hole (KSForm.bigOr (Γ.map (classicalToKS false))))
        (KSForm.bigOr (Δ.map (classicalToKS true)))
      let dW := ks_weak_orL (frag := .sks) (classicalToKS false φ) (classicalToKS false ψ)
      have hSks := size_classicalSeqToKS_le ⟨.and φ ψ :: Γ, Δ⟩
      simp only [classicalSeqToKS, List.map_cons, KSForm.bigOr, classicalToKS, KSForm.size] at hSks
      refine ⟨dP.trans (dW.inCtx C), ?_, ?_⟩
      · have hp := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hw := stepCount_ks_weak_orL (frag := .sks) (classicalToKS false φ) (classicalToKS false ψ)
        have heq : (dP.trans (dW.inCtx C)).stepCount = dP.stepCount + dW.stepCount :=
          (CoSDeriv.stepCount_trans dP (dW.inCtx C)).trans
            (congrArg (dP.stepCount + ·) (CoSDeriv.stepCount_inCtx C dW))
        calc (dP.trans (dW.inCtx C)).stepCount
            = dP.stepCount + dW.stepCount := heq
          _ ≤ 2 * (KSForm.bigAnd ksPrev).size + (2 * (classicalToKS false φ).size + 2) :=
              Nat.add_le_add hp hw
          _ ≤ 110 * ((LKStep.andL2 i φ ψ Γ Δ).sequent.size + P + 1) ^ 2 + 110 := by
              dsimp only [LKStep.sequent] at hM1 hMle ⊢; omega
      · have hp := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hw := maxFormSize_ks_weak_orL (frag := .sks) (classicalToKS false φ) (classicalToKS false ψ)
        have heq : (dP.trans (dW.inCtx C)).maxFormSize = max dP.maxFormSize (C.size + dW.maxFormSize) :=
          (CoSDeriv.maxFormSize_trans dP (dW.inCtx C)).trans
            (congrArg (max dP.maxFormSize) (CoSDeriv.maxFormSize_inCtx C dW))
        calc (dP.trans (dW.inCtx C)).maxFormSize
            = max dP.maxFormSize (C.size + dW.maxFormSize) := heq
          _ ≤ max (KSForm.bigAnd ksPrev).size
                (C.size + ((classicalToKS false φ).size + (classicalToKS false ψ).size + 1)) :=
              Nat.max_le.mpr ⟨Nat.le_trans hp (Nat.le_max_left _ _),
                Nat.le_trans (Nat.add_le_add_left hw _) (Nat.le_max_right _ _)⟩
          _ ≤ 35 * ((LKStep.andL2 i φ ψ Γ Δ).sequent.size + P + 1) + 40 := by
              simp only [C, KSCtx.size, LKStep.sequent]; omega
  | andR i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hi' : ksPrev[i]? = some (classicalSeqToKS ⟨Γ, φ :: Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hv.1]; rfl
      have hj' : ksPrev[j]? = some (classicalSeqToKS ⟨Γ, ψ :: Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hv.2]; rfl
      let dP1 := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
      let dP2 := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev j _ hj'
      let G := KSForm.bigOr (Γ.map (classicalToKS false))
      let A := classicalToKS true φ
      let B := classicalToKS true ψ
      let D := KSForm.bigOr (Δ.map (classicalToKS true))
      let dComb := ks_seq_andR (frag := .sks) G A B D
      have hSks := size_classicalSeqToKS_le ⟨Γ, .and φ ψ :: Δ⟩
      simp only [classicalSeqToKS, List.map_cons, KSForm.bigOr, classicalToKS, KSForm.size] at hSks
      have hsum : G.size + A.size + B.size + D.size ≤ 2 * (⟨Γ, .and φ ψ :: Δ⟩ : ClassicalSequent).size := by
        dsimp only [G, A, B, D]; omega
      refine ⟨dCC.trans ((dP1.andCong dP2).trans dComb), ?_, ?_⟩
      · have hp1 := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hp2 := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev j _ hj'
        have hpa1 := stepCount_ks_pull_or_and (frag := .sks) (.or A D) (.or B D) G
        have hpa2 := stepCount_ks_pull_or_and (frag := .sks) A B D
        have hdComb : dComb.stepCount ≤ 6 * (G.size + A.size + B.size + D.size) + 20 := by
          dsimp only [dComb, ks_seq_andR]
          simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_andCong, CoSDeriv.stepCount_inCtx,
            ksStep, CoSDeriv.single, CoSDeriv.stepCount]
          omega
        have heq : (dCC.trans ((dP1.andCong dP2).trans dComb)).stepCount =
            dCC.stepCount + ((dP1.stepCount + dP2.stepCount) + dComb.stepCount) :=
          Eq.trans (CoSDeriv.stepCount_trans dCC ((dP1.andCong dP2).trans dComb))
            (congrArg (dCC.stepCount + ·)
              (Eq.trans (CoSDeriv.stepCount_trans (dP1.andCong dP2) dComb)
                (congrArg (· + dComb.stepCount) (CoSDeriv.stepCount_andCong dP1 dP2))))
        calc (dCC.trans ((dP1.andCong dP2).trans dComb)).stepCount
            = dCC.stepCount + ((dP1.stepCount + dP2.stepCount) + dComb.stepCount) := heq
          _ ≤ 6 * (KSForm.bigAnd ksPrev).size +
                ((2 * (KSForm.bigAnd ksPrev).size + 2 * (KSForm.bigAnd ksPrev).size) +
                  (6 * (G.size + A.size + B.size + D.size) + 20)) :=
              Nat.add_le_add hcc_sc (Nat.add_le_add (Nat.add_le_add hp1 hp2) hdComb)
          _ ≤ 110 * ((LKStep.andR i j φ ψ Γ Δ).sequent.size + P + 1) ^ 2 + 110 := by
              dsimp only [LKStep.sequent] at hM1 hMle ⊢; omega
      · have hp1 := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hp2 := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev j _ hj'
        have hpa1 := maxFormSize_ks_pull_or_and (frag := .sks) (.or A D) (.or B D) G
        have hpa2 := maxFormSize_ks_pull_or_and (frag := .sks) A B D
        have ha := CoSDeriv.maxFormSize_andCong dP1 dP2
        have hdComb : dComb.maxFormSize ≤ 4 * (G.size + A.size + B.size + D.size) + 12 := by
          have hc2 := CoSDeriv.maxFormSize_andCong
            (ksStep (frag := .sks) (.orComm G (.or A D)) rfl)
            (ksStep (frag := .sks) (.orComm G (.or B D)) rfl)
          dsimp only [dComb, ks_seq_andR]
          simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
            CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl, KSCtx.size, KSForm.size]
            at hpa1 hpa2 hc2 ⊢
          omega
        have heq : (dCC.trans ((dP1.andCong dP2).trans dComb)).maxFormSize =
            max dCC.maxFormSize (max (dP1.andCong dP2).maxFormSize dComb.maxFormSize) :=
          Eq.trans (CoSDeriv.maxFormSize_trans dCC ((dP1.andCong dP2).trans dComb))
            (congrArg (max dCC.maxFormSize) (CoSDeriv.maxFormSize_trans (dP1.andCong dP2) dComb))
        calc (dCC.trans ((dP1.andCong dP2).trans dComb)).maxFormSize
            = max dCC.maxFormSize (max (dP1.andCong dP2).maxFormSize dComb.maxFormSize) := heq
          _ ≤ 35 * ((LKStep.andR i j φ ψ Γ Δ).sequent.size + P + 1) + 40 := by
              refine Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, ?_⟩⟩
              · exact Nat.le_trans hcc_mf (by dsimp only [LKStep.sequent]; omega)
              · exact Nat.le_trans ha (by
                  have h1 : dP1.maxFormSize ≤ (KSForm.bigAnd ksPrev).size := hp1
                  have h2 : dP2.maxFormSize ≤ (KSForm.bigAnd ksPrev).size := hp2
                  dsimp only [LKStep.sequent]; omega)
              · exact Nat.le_trans hdComb (by dsimp only [LKStep.sequent]; omega)
  | orL i j φ ψ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hi' : ksPrev[i]? = some (classicalSeqToKS ⟨φ :: Γ, Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hv.1]; rfl
      have hj' : ksPrev[j]? = some (classicalSeqToKS ⟨ψ :: Γ, Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hv.2]; rfl
      let dP1 := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
      let dP2 := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev j _ hj'
      let A := classicalToKS false φ
      let B := classicalToKS false ψ
      let G := KSForm.bigOr (Γ.map (classicalToKS false))
      let D := KSForm.bigOr (Δ.map (classicalToKS true))
      let dComb := ks_seq_orL (frag := .sks) A B G D
      have hSks := size_classicalSeqToKS_le ⟨.or φ ψ :: Γ, Δ⟩
      simp only [classicalSeqToKS, List.map_cons, KSForm.bigOr, classicalToKS, KSForm.size] at hSks
      have hsum : G.size + A.size + B.size + D.size ≤ 2 * (⟨.or φ ψ :: Γ, Δ⟩ : ClassicalSequent).size := by
        dsimp only [G, A, B, D]; omega
      refine ⟨dCC.trans ((dP1.andCong dP2).trans dComb), ?_, ?_⟩
      · have hp1 := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hp2 := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev j _ hj'
        have hpa1 := stepCount_ks_pull_or_and (frag := .sks) (.or A G) (.or B G) D
        have hpa2 := stepCount_ks_pull_or_and (frag := .sks) A B G
        have hdComb : dComb.stepCount ≤ 6 * (G.size + A.size + B.size + D.size) + 20 := by
          dsimp only [dComb, ks_seq_orL]
          simp only [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx]
          omega
        have heq : (dCC.trans ((dP1.andCong dP2).trans dComb)).stepCount =
            dCC.stepCount + ((dP1.stepCount + dP2.stepCount) + dComb.stepCount) :=
          Eq.trans (CoSDeriv.stepCount_trans dCC ((dP1.andCong dP2).trans dComb))
            (congrArg (dCC.stepCount + ·)
              (Eq.trans (CoSDeriv.stepCount_trans (dP1.andCong dP2) dComb)
                (congrArg (· + dComb.stepCount) (CoSDeriv.stepCount_andCong dP1 dP2))))
        calc (dCC.trans ((dP1.andCong dP2).trans dComb)).stepCount
            = dCC.stepCount + ((dP1.stepCount + dP2.stepCount) + dComb.stepCount) := heq
          _ ≤ 6 * (KSForm.bigAnd ksPrev).size +
                ((2 * (KSForm.bigAnd ksPrev).size + 2 * (KSForm.bigAnd ksPrev).size) +
                  (6 * (G.size + A.size + B.size + D.size) + 20)) :=
              Nat.add_le_add hcc_sc (Nat.add_le_add (Nat.add_le_add hp1 hp2) hdComb)
          _ ≤ 110 * ((LKStep.orL i j φ ψ Γ Δ).sequent.size + P + 1) ^ 2 + 110 := by
              dsimp only [LKStep.sequent] at hM1 hMle ⊢; omega
      · have hp1 := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hp2 := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev j _ hj'
        have hpa1 := maxFormSize_ks_pull_or_and (frag := .sks) (.or A G) (.or B G) D
        have hpa2 := maxFormSize_ks_pull_or_and (frag := .sks) A B G
        have ha := CoSDeriv.maxFormSize_andCong dP1 dP2
        have hdComb : dComb.maxFormSize ≤ 4 * (G.size + A.size + B.size + D.size) + 12 := by
          dsimp only [dComb, ks_seq_orL]
          simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, KSCtx.size,
            KSForm.size] at hpa1 hpa2 ⊢
          omega
        have heq : (dCC.trans ((dP1.andCong dP2).trans dComb)).maxFormSize =
            max dCC.maxFormSize (max (dP1.andCong dP2).maxFormSize dComb.maxFormSize) :=
          Eq.trans (CoSDeriv.maxFormSize_trans dCC ((dP1.andCong dP2).trans dComb))
            (congrArg (max dCC.maxFormSize) (CoSDeriv.maxFormSize_trans (dP1.andCong dP2) dComb))
        calc (dCC.trans ((dP1.andCong dP2).trans dComb)).maxFormSize
            = max dCC.maxFormSize (max (dP1.andCong dP2).maxFormSize dComb.maxFormSize) := heq
          _ ≤ 35 * ((LKStep.orL i j φ ψ Γ Δ).sequent.size + P + 1) + 40 := by
              refine Nat.max_le.mpr ⟨?_, Nat.max_le.mpr ⟨?_, ?_⟩⟩
              · exact Nat.le_trans hcc_mf (by dsimp only [LKStep.sequent]; omega)
              · exact Nat.le_trans ha (by
                  have h1 : dP1.maxFormSize ≤ (KSForm.bigAnd ksPrev).size := hp1
                  have h2 : dP2.maxFormSize ≤ (KSForm.bigAnd ksPrev).size := hp2
                  dsimp only [LKStep.sequent]; omega)
              · exact Nat.le_trans hdComb (by dsimp only [LKStep.sequent]; omega)
  | orR1 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hv
      have hi' : ksPrev[i]? = some (classicalSeqToKS ⟨Γ, φ :: Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hi]; rfl
      let dP := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
      let C := KSCtx.orR (KSForm.bigOr (Γ.map (classicalToKS false)))
        (.orL .hole (KSForm.bigOr (Δ.map (classicalToKS true))))
      let dW := ks_weak_orR (frag := .sks) (classicalToKS true φ) (classicalToKS true ψ)
      have hSks := size_classicalSeqToKS_le ⟨Γ, .or φ ψ :: Δ⟩
      simp only [classicalSeqToKS, List.map_cons, KSForm.bigOr, classicalToKS, KSForm.size] at hSks
      refine ⟨dP.trans (dW.inCtx C), ?_, ?_⟩
      · have hp := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hw := stepCount_ks_weak_orR (frag := .sks) (classicalToKS true φ) (classicalToKS true ψ)
        have heq : (dP.trans (dW.inCtx C)).stepCount = dP.stepCount + dW.stepCount :=
          (CoSDeriv.stepCount_trans dP (dW.inCtx C)).trans
            (congrArg (dP.stepCount + ·) (CoSDeriv.stepCount_inCtx C dW))
        calc (dP.trans (dW.inCtx C)).stepCount
            = dP.stepCount + dW.stepCount := heq
          _ ≤ 2 * (KSForm.bigAnd ksPrev).size + (2 * (classicalToKS true ψ).size + 1) :=
              Nat.add_le_add hp hw
          _ ≤ 110 * ((LKStep.orR1 i φ ψ Γ Δ).sequent.size + P + 1) ^ 2 + 110 := by
              dsimp only [LKStep.sequent] at hM1 hMle ⊢; omega
      · have hp := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hw := maxFormSize_ks_weak_orR (frag := .sks) (classicalToKS true φ) (classicalToKS true ψ)
        have heq : (dP.trans (dW.inCtx C)).maxFormSize = max dP.maxFormSize (C.size + dW.maxFormSize) :=
          (CoSDeriv.maxFormSize_trans dP (dW.inCtx C)).trans
            (congrArg (max dP.maxFormSize) (CoSDeriv.maxFormSize_inCtx C dW))
        calc (dP.trans (dW.inCtx C)).maxFormSize
            = max dP.maxFormSize (C.size + dW.maxFormSize) := heq
          _ ≤ max (KSForm.bigAnd ksPrev).size
                (C.size + ((classicalToKS true φ).size + (classicalToKS true ψ).size + 1)) :=
              Nat.max_le.mpr ⟨Nat.le_trans hp (Nat.le_max_left _ _),
                Nat.le_trans (Nat.add_le_add_left hw _) (Nat.le_max_right _ _)⟩
          _ ≤ 35 * ((LKStep.orR1 i φ ψ Γ Δ).sequent.size + P + 1) + 40 := by
              simp only [C, KSCtx.size, LKStep.sequent]; omega
  | orR2 i φ ψ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, ψ :: Δ⟩ := of_decide_eq_true hv
      have hi' : ksPrev[i]? = some (classicalSeqToKS ⟨Γ, ψ :: Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hi]; rfl
      let dP := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
      let C := KSCtx.orR (KSForm.bigOr (Γ.map (classicalToKS false)))
        (.orL .hole (KSForm.bigOr (Δ.map (classicalToKS true))))
      let dW := ks_weak_orL (frag := .sks) (classicalToKS true φ) (classicalToKS true ψ)
      have hSks := size_classicalSeqToKS_le ⟨Γ, .or φ ψ :: Δ⟩
      simp only [classicalSeqToKS, List.map_cons, KSForm.bigOr, classicalToKS, KSForm.size] at hSks
      refine ⟨dP.trans (dW.inCtx C), ?_, ?_⟩
      · have hp := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hw := stepCount_ks_weak_orL (frag := .sks) (classicalToKS true φ) (classicalToKS true ψ)
        have heq : (dP.trans (dW.inCtx C)).stepCount = dP.stepCount + dW.stepCount :=
          (CoSDeriv.stepCount_trans dP (dW.inCtx C)).trans
            (congrArg (dP.stepCount + ·) (CoSDeriv.stepCount_inCtx C dW))
        calc (dP.trans (dW.inCtx C)).stepCount
            = dP.stepCount + dW.stepCount := heq
          _ ≤ 2 * (KSForm.bigAnd ksPrev).size + (2 * (classicalToKS true φ).size + 2) :=
              Nat.add_le_add hp hw
          _ ≤ 110 * ((LKStep.orR2 i φ ψ Γ Δ).sequent.size + P + 1) ^ 2 + 110 := by
              dsimp only [LKStep.sequent] at hM1 hMle ⊢; omega
      · have hp := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hw := maxFormSize_ks_weak_orL (frag := .sks) (classicalToKS true φ) (classicalToKS true ψ)
        have heq : (dP.trans (dW.inCtx C)).maxFormSize = max dP.maxFormSize (C.size + dW.maxFormSize) :=
          (CoSDeriv.maxFormSize_trans dP (dW.inCtx C)).trans
            (congrArg (max dP.maxFormSize) (CoSDeriv.maxFormSize_inCtx C dW))
        calc (dP.trans (dW.inCtx C)).maxFormSize
            = max dP.maxFormSize (C.size + dW.maxFormSize) := heq
          _ ≤ max (KSForm.bigAnd ksPrev).size
                (C.size + ((classicalToKS true φ).size + (classicalToKS true ψ).size + 1)) :=
              Nat.max_le.mpr ⟨Nat.le_trans hp (Nat.le_max_left _ _),
                Nat.le_trans (Nat.add_le_add_left hw _) (Nat.le_max_right _ _)⟩
          _ ≤ 35 * ((LKStep.orR2 i φ ψ Γ Δ).sequent.size + P + 1) + 40 := by
              simp only [C, KSCtx.size, LKStep.sequent]; omega
  | negL i φ Γ Δ =>
      have hi : prev[i]? = some ⟨Γ, φ :: Δ⟩ := of_decide_eq_true hv
      have hi' : ksPrev[i]? = some (classicalSeqToKS ⟨Γ, φ :: Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hi]; rfl
      let dP := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
      let G := KSForm.bigOr (Γ.map (classicalToKS false))
      let A := classicalToKS true φ
      let D := KSForm.bigOr (Δ.map (classicalToKS true))
      let dSw : CoSDeriv .sks (.or G (.or A D)) (.or (.or A G) D) :=
        (ksStep (.orAssocR G A D) rfl).trans ((ksStep (.orComm G A) rfl).inCtx (.orL .hole D))
      have hSks := size_classicalSeqToKS_le ⟨.neg φ :: Γ, Δ⟩
      simp only [classicalSeqToKS, List.map_cons, KSForm.bigOr, classicalToKS, Bool.not_false,
        KSForm.size] at hSks
      have hsum : G.size + A.size + D.size ≤ 2 * (⟨.neg φ :: Γ, Δ⟩ : ClassicalSequent).size + 1 := by
        dsimp only [G, A, D]; omega
      refine ⟨dP.trans dSw, ?_, ?_⟩
      · have hp := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hsw : dSw.stepCount = 2 := by
          dsimp only [dSw]
          rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx]; rfl
        have heq : (dP.trans dSw).stepCount = dP.stepCount + 2 :=
          (CoSDeriv.stepCount_trans dP dSw).trans (congrArg (dP.stepCount + ·) hsw)
        calc (dP.trans dSw).stepCount
            = dP.stepCount + 2 := heq
          _ ≤ 2 * (KSForm.bigAnd ksPrev).size + 2 := Nat.add_le_add_right hp 2
          _ ≤ 110 * ((LKStep.negL i φ Γ Δ).sequent.size + P + 1) ^ 2 + 110 := by
              dsimp only [LKStep.sequent] at hM1 hMle ⊢; omega
      · have hp := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hsw : dSw.maxFormSize ≤ G.size + A.size + D.size + 4 := by
          dsimp only [dSw]
          simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
            CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl, KSCtx.size, KSForm.size]
          omega
        have heq : (dP.trans dSw).maxFormSize = max dP.maxFormSize dSw.maxFormSize :=
          CoSDeriv.maxFormSize_trans dP dSw
        calc (dP.trans dSw).maxFormSize
            = max dP.maxFormSize dSw.maxFormSize := heq
          _ ≤ 35 * ((LKStep.negL i φ Γ Δ).sequent.size + P + 1) + 40 :=
              Nat.max_le.mpr ⟨Nat.le_trans hp (by omega),
                Nat.le_trans hsw (by dsimp only [LKStep.sequent]; omega)⟩
  | negR i φ Γ Δ =>
      have hi : prev[i]? = some ⟨φ :: Γ, Δ⟩ := of_decide_eq_true hv
      have hi' : ksPrev[i]? = some (classicalSeqToKS ⟨φ :: Γ, Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hi]; rfl
      let dP := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
      let G := KSForm.bigOr (Γ.map (classicalToKS false))
      let A := classicalToKS false φ
      let D := KSForm.bigOr (Δ.map (classicalToKS true))
      let dSw : CoSDeriv .sks (.or (.or A G) D) (.or G (.or A D)) :=
        ((ksStep (.orComm A G) rfl).inCtx (.orL .hole D)).trans (ksStep (.orAssocL G A D) rfl)
      have hSks := size_classicalSeqToKS_le ⟨Γ, .neg φ :: Δ⟩
      simp only [classicalSeqToKS, List.map_cons, KSForm.bigOr, classicalToKS, Bool.not_true,
        KSForm.size] at hSks
      have hsum : G.size + A.size + D.size ≤ 2 * (⟨Γ, .neg φ :: Δ⟩ : ClassicalSequent).size + 1 := by
        dsimp only [G, A, D]; omega
      refine ⟨dP.trans dSw, ?_, ?_⟩
      · have hp := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hsw : dSw.stepCount = 2 := by
          dsimp only [dSw]
          rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx]; rfl
        have heq : (dP.trans dSw).stepCount = dP.stepCount + 2 :=
          (CoSDeriv.stepCount_trans dP dSw).trans (congrArg (dP.stepCount + ·) hsw)
        calc (dP.trans dSw).stepCount
            = dP.stepCount + 2 := heq
          _ ≤ 2 * (KSForm.bigAnd ksPrev).size + 2 := Nat.add_le_add_right hp 2
          _ ≤ 110 * ((LKStep.negR i φ Γ Δ).sequent.size + P + 1) ^ 2 + 110 := by
              dsimp only [LKStep.sequent] at hM1 hMle ⊢; omega
      · have hp := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hsw : dSw.maxFormSize ≤ G.size + A.size + D.size + 4 := by
          dsimp only [dSw]
          simp only [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx, ksStep, CoSDeriv.single,
            CoSDeriv.maxFormSize, CoSLocalRule.prem, CoSLocalRule.concl, KSCtx.size, KSForm.size]
          omega
        have heq : (dP.trans dSw).maxFormSize = max dP.maxFormSize dSw.maxFormSize :=
          CoSDeriv.maxFormSize_trans dP dSw
        calc (dP.trans dSw).maxFormSize
            = max dP.maxFormSize dSw.maxFormSize := heq
          _ ≤ 35 * ((LKStep.negR i φ Γ Δ).sequent.size + P + 1) + 40 :=
              Nat.max_le.mpr ⟨Nat.le_trans hp (by omega),
                Nat.le_trans hsw (by dsimp only [LKStep.sequent]; omega)⟩
  | cut i j φ Γ Δ =>
      simp only [LKStep.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hi' : ksPrev[i]? = some (classicalSeqToKS ⟨Γ, φ :: Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hv.1]; rfl
      have hj' : ksPrev[j]? = some (classicalSeqToKS ⟨φ :: Γ, Δ⟩) := by
        dsimp only [ksPrev]; rw [List.getElem?_map, hv.2]; rfl
      let dP1 := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev i _ hi'
      let dP2 := ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks) ksPrev j _ hj'
      let G := KSForm.bigOr (Γ.map (classicalToKS false))
      let A := classicalToKS true φ
      let D := KSForm.bigOr (Δ.map (classicalToKS true))
      let dCast : CoSDeriv .sks
          (.and (classicalSeqToKS ⟨Γ, φ :: Δ⟩) (classicalSeqToKS ⟨φ :: Γ, Δ⟩))
          (.and (.or G (.or A D)) (.or (.or A.dual G) D)) :=
        CoSDeriv.castEq (by simp [G, A, D, classicalSeqToKS, KSForm.bigOr, classicalToKS_dual])
      let dCut := sks_cut_sequents G A D
      have hQ1sz : (⟨Γ, φ :: Δ⟩ : ClassicalSequent).size ≤ P :=
        seqSize_le_foldl_sum prev (List.mem_of_getElem? hv.1)
      have hQ2sz : (⟨φ :: Γ, Δ⟩ : ClassicalSequent).size ≤ P :=
        seqSize_le_foldl_sum prev (List.mem_of_getElem? hv.2)
      have hQ1ks_raw := size_classicalSeqToKS_le ⟨Γ, φ :: Δ⟩
      have hQ1ks := hQ1ks_raw
      have hQ2ks := size_classicalSeqToKS_le ⟨φ :: Γ, Δ⟩
      simp only [classicalSeqToKS, List.map_cons, KSForm.bigOr, KSForm.size] at hQ1ks
      refine ⟨dCC.trans ((dP1.andCong dP2).trans (dCast.trans dCut)), ?_, ?_⟩
      · have hp1 := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hp2 := stepCount_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev j _ hj'
        have hcut := stepCount_sks_cut_sequents G A D
        have ht1 := CoSDeriv.stepCount_trans dCC ((dP1.andCong dP2).trans (dCast.trans dCut))
        have ht2 := CoSDeriv.stepCount_trans (dP1.andCong dP2) (dCast.trans dCut)
        have ht3 := CoSDeriv.stepCount_trans dCast dCut
        have ha := CoSDeriv.stepCount_andCong dP1 dP2
        have hc : dCast.stepCount = 0 := CoSDeriv.stepCount_castEq _
        change (dCC.trans ((dP1.andCong dP2).trans (dCast.trans dCut))).stepCount ≤ _
        rw [ht1, ht2, ht3, ha, hc]
        have hsum : G.size + A.size + D.size ≤ 2 * P + 1 := by
          dsimp only [G, A, D]; omega
        dsimp only [dCC, dP1, dP2, dCut, LKStep.sequent] at hM1 hMle hcut ⊢
        omega
      · have hp1 := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev i _ hi'
        have hp2 := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (by decide : CoSFrag.le .ksUp .sks)
          ksPrev j _ hj'
        have hcut := maxFormSize_sks_cut_sequents G A D
        have ht1 := CoSDeriv.maxFormSize_trans dCC ((dP1.andCong dP2).trans (dCast.trans dCut))
        have ht2 := CoSDeriv.maxFormSize_trans (dP1.andCong dP2) (dCast.trans dCut)
        have ht3 := CoSDeriv.maxFormSize_trans dCast dCut
        have ha := CoSDeriv.maxFormSize_andCong dP1 dP2
        have hc : dCast.maxFormSize =
            (classicalSeqToKS ⟨Γ, φ :: Δ⟩).size + (classicalSeqToKS ⟨φ :: Γ, Δ⟩).size + 1 :=
          CoSDeriv.maxFormSize_castEq _
        change (dCC.trans ((dP1.andCong dP2).trans (dCast.trans dCut))).maxFormSize ≤ _
        rw [ht1, ht2, ht3, hc]
        have hsum : G.size + A.size + D.size ≤ 2 * P + 1 := by
          dsimp only [G, A, D]; omega
        dsimp only [dCC, dP1, dP2, dCut, LKStep.sequent] at hM1 hMle ha hcut ⊢
        omega

private def lkStepToSKS (prev : List ClassicalSequent) (s : LKStep)
    (hv : s.isValid [] prev = true) :
    CoSDeriv .sks (KSForm.bigAnd (prev.map classicalSeqToKS)) (classicalSeqToKS s.sequent) :=
  (lkStepToSKSBundle prev s hv).1

private theorem lkStepToSKS_bounds (prev : List ClassicalSequent) (s : LKStep)
    (hv : s.isValid [] prev = true) :
    let P := prev.foldl (fun acc Q => acc + Q.size) 0
    let M := s.sequent.size + P + 1
    (lkStepToSKS prev s hv).stepCount ≤ 110 * M ^ 2 + 110 ∧
    (lkStepToSKS prev s hv).maxFormSize ≤ 35 * M + 40 :=
  (lkStepToSKSBundle prev s hv).2

/-- Helper: extend a prefix `SKSProof` by one valid `LKStep`. -/
private def lkStepExt (prev : List ClassicalSequent) (s : LKStep)
    (hs : s.isValid [] prev = true)
    (dPrev : SKSProof (KSForm.bigAnd (prev.map classicalSeqToKS))) :
    SKSProof (KSForm.bigAnd ((prev ++ [s.sequent]).map classicalSeqToKS)) :=
  (dPrev.trans <|
    (ksPlus_general_cocontr (frag := .sks) (by decide : CoSFrag.le .ksPlus .sks) _).trans <|
    ((lkStepToSKS prev s hs).inCtx (.andR (KSForm.bigAnd (prev.map classicalSeqToKS)) .hole)).trans <|
    ks_bigAnd_snoc (classicalSeqToKS s.sequent) (prev.map classicalSeqToKS)).trans
    (CoSDeriv.castEq (by simp))

/-- Helper: fold a valid list of `LKStep`s into a single `SKSProof` of the prefix conjunction of all
derived sequents. -/
private def lkStepsToSKSAux (prev : List ClassicalSequent) (ss : List LKStep)
    (hv : lkStepsValid [] prev ss = true)
    (dPrev : SKSProof (KSForm.bigAnd (prev.map classicalSeqToKS))) :
    SKSProof (KSForm.bigAnd ((lkRun prev ss).map classicalSeqToKS)) :=
  match ss with
  | [] => dPrev
  | s :: rest =>
      have hv' : s.isValid [] prev = true ∧ lkStepsValid [] (prev ++ [s.sequent]) rest = true := by
        simpa [lkStepsValid, Bool.and_eq_true] using hv
      lkStepsToSKSAux (prev ++ [s.sequent]) rest hv'.2 (lkStepExt prev s hv'.1 dPrev)

/-- Step-count and max-formula-size bounds for `lkStepsToSKSAux`. -/
private theorem lkStepsToSKSAux_bounds (prev : List ClassicalSequent) (ss : List LKStep)
    (hv : lkStepsValid [] prev ss = true)
    (dPrev : SKSProof (KSForm.bigAnd (prev.map classicalSeqToKS))) :
    let T := (lkRun prev ss).foldl (fun acc Q => acc + Q.size) 0 + 1
    (lkStepsToSKSAux prev ss hv dPrev).stepCount ≤
      dPrev.stepCount + ss.length * (160 * T ^ 2 + 160) ∧
    (lkStepsToSKSAux prev ss hv dPrev).maxFormSize ≤
      max dPrev.maxFormSize (45 * T + 50) := by
  have hfold_add : ∀ (xs : List ClassicalSequent) (init : Nat),
      xs.foldl (fun acc Q => acc + Q.size) init =
        init + xs.foldl (fun acc Q => acc + Q.size) 0 := by
    intro xs
    induction xs with
    | nil => intro init; simp
    | cons x rs ih =>
        intro init; simp only [List.foldl_cons, Nat.zero_add]
        rw [ih (init + x.size), ih x.size]; omega
  induction ss generalizing prev dPrev with
  | nil =>
      refine ⟨?_, ?_⟩
      · dsimp only [lkStepsToSKSAux]
        simp only [List.length_nil, Nat.zero_mul, Nat.add_zero]
        exact Nat.le_refl _
      · dsimp only [lkStepsToSKSAux]
        exact Nat.le_max_left _ _
  | cons s rest ih =>
      have hv' : s.isValid [] prev = true ∧ lkStepsValid [] (prev ++ [s.sequent]) rest = true := by
        simpa [lkStepsValid, Bool.and_eq_true] using hv
      set T := (lkRun prev (s :: rest)).foldl (fun acc Q => acc + Q.size) 0 + 1
      have hrun_eq : lkRun prev (s :: rest) =
          (prev ++ [s.sequent]) ++ rest.map LKStep.sequent := by
        simp only [lkRun, lkRun_eq_append_map]
      have hP_le : prev.foldl (fun acc Q => acc + Q.size) 0 + s.sequent.size + 1 ≤ T := by
        dsimp only [T]
        rw [hrun_eq, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [hfold_add (rest.map LKStep.sequent)]
        omega
      have hP_le2 : prev.foldl (fun acc Q => acc + Q.size) 0 ≤ T := by omega
      have hlen_le : prev.length ≤ T := by
        have hl : ∀ xs : List ClassicalSequent,
            xs.length ≤ xs.foldl (fun acc Q => acc + Q.size) 0 := by
          intro xs
          induction xs with
          | nil => exact Nat.le_refl 0
          | cons x rs ihr =>
              have hx : 1 ≤ x.size := by simp [ClassicalSequent.size]
              simp only [List.length_cons, List.foldl_cons, Nat.zero_add]
              rw [hfold_add rs x.size]; omega
        exact Nat.le_trans (hl prev) hP_le2
      have hba : (KSForm.bigAnd (prev.map classicalSeqToKS)).size ≤ 6 * T + 1 :=
        Nat.le_trans (size_bigAnd_classicalSeq_le prev) (by omega)
      have hTle : T ≤ T ^ 2 := by
        rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right T (by omega)
      obtain ⟨hstep_sc, hstep_mf⟩ := lkStepToSKS_bounds prev s hv'.1
      have hM_le_T : s.sequent.size + prev.foldl (fun acc Q => acc + Q.size) 0 + 1 ≤ T := by omega
      have hM2_le_T2 : (s.sequent.size + prev.foldl (fun acc Q => acc + Q.size) 0 + 1) ^ 2 ≤
          T ^ 2 := Nat.pow_le_pow_left hM_le_T 2
      have hcc_sc := stepCount_ksPlus_general_cocontr (frag := .sks)
        (by decide : CoSFrag.le .ksPlus .sks) (KSForm.bigAnd (prev.map classicalSeqToKS))
      have hcc_mf := maxFormSize_ksPlus_general_cocontr (frag := .sks)
        (by decide : CoSFrag.le .ksPlus .sks) (KSForm.bigAnd (prev.map classicalSeqToKS))
      have hsn_sc := stepCount_ks_bigAnd_snoc (frag := .sks) (classicalSeqToKS s.sequent)
        (prev.map classicalSeqToKS)
      have hsn_mf := maxFormSize_ks_bigAnd_snoc (frag := .sks) (classicalSeqToKS s.sequent)
        (prev.map classicalSeqToKS)
      have hs_ks := size_classicalSeqToKS_le s.sequent
      have hba_app :
          (KSForm.bigAnd (prev.map classicalSeqToKS ++ [classicalSeqToKS s.sequent])).size ≤
            (KSForm.bigAnd (prev.map classicalSeqToKS)).size + (classicalSeqToKS s.sequent).size + 3 :=
        Nat.le_trans (ks_bigAnd_snoc (frag := .sks) (classicalSeqToKS s.sequent)
          (prev.map classicalSeqToKS)).end_size_le_maxFormSize hsn_mf
      let dNext := lkStepExt prev s hv'.1 dPrev
      obtain ⟨ih1, ih2⟩ := ih (prev ++ [s.sequent]) hv'.2 dNext
      have hdNext_sc : dNext.stepCount ≤ dPrev.stepCount + (160 * T ^ 2 + 160) := by
        dsimp only [dNext, lkStepExt]
        rw [CoSDeriv.stepCount_trans, CoSDeriv.stepCount_castEq, CoSDeriv.stepCount_trans,
          CoSDeriv.stepCount_trans, CoSDeriv.stepCount_trans, CoSDeriv.stepCount_inCtx]
        simp only [List.length_map] at hsn_sc
        omega
      have hdNext_mf : dNext.maxFormSize ≤ max dPrev.maxFormSize (45 * T + 50) := by
        dsimp only [dNext, lkStepExt]
        rw [CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_castEq, CoSDeriv.maxFormSize_trans,
          CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_trans, CoSDeriv.maxFormSize_inCtx]
        simp only [KSCtx.size]
        omega
      have hmul : (rest.length + 1) * (160 * T ^ 2 + 160) =
          rest.length * (160 * T ^ 2 + 160) + (160 * T ^ 2 + 160) := by
        rw [Nat.add_mul, Nat.one_mul]
      have hT_eq : (lkRun (prev ++ [s.sequent]) rest).foldl (fun acc Q => acc + Q.size) 0 + 1 = T :=
        rfl
      rw [hT_eq] at ih1 ih2
      constructor
      · have heq_aux : lkStepsToSKSAux prev (s :: rest) hv dPrev =
            lkStepsToSKSAux (prev ++ [s.sequent]) rest hv'.2 dNext := rfl
        rw [heq_aux, List.length_cons]
        exact Nat.le_trans ih1 (by dsimp only [dNext, T] at hdNext_sc hmul ⊢; omega)
      · have heq_aux : lkStepsToSKSAux prev (s :: rest) hv dPrev =
            lkStepsToSKSAux (prev ++ [s.sequent]) rest hv'.2 dNext := rfl
        rw [heq_aux]
        exact Nat.le_trans ih2 (by dsimp only [dNext, T] at hdNext_mf ⊢; omega)

/-- **Polynomial Compilation from Gentzen `LK` to `SKS` (`sks_p_simulates_lk`, `LK ≤_p SKS`):**
every DAG `LKProof S` compiles into an `SKSProof (classicalSeqToKS S)` of explicit quartic
symbol size `≤ 2 ^ 14 * (π.symbolSize + 1) ^ 4`. -/
theorem sks_p_simulates_lk {S : ClassicalSequent} (π : LKProof S) :
    ∃ π' : SKSProof (classicalSeqToKS S),
      π'.symbolSize ≤ 2 ^ 14 * (π.symbolSize + 1) ^ 4 := by
  let dAll := lkStepsToSKSAux [] π.steps π.valid (.refl .tt)
  have hpos : 0 < π.steps.length := List.length_pos_of_ne_nil π.nonempty
  let run := lkRun [] π.steps
  have hlt : π.steps.length - 1 < run.length := by
    dsimp only [run]; rw [lkRun_length, List.length_nil, Nat.zero_add]
    exact Nat.sub_lt hpos Nat.one_pos
  let ksRun := run.map classicalSeqToKS
  have hlast : ksRun[π.steps.length - 1]? = some (classicalSeqToKS S) := by
    dsimp only [ksRun]
    rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some, Option.some.injEq]
    have hget : run.getD (π.steps.length - 1) ⟨[], []⟩ = run[π.steps.length - 1] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    rw [← hget]
    exact congrArg classicalSeqToKS π.last_eq
  let dProj := ksUp_bigAnd_proj (frag := .sks) (Nat.le_succ 2) ksRun (π.steps.length - 1)
    (classicalSeqToKS S) hlast
  refine ⟨dAll.trans dProj, ?_⟩
  obtain ⟨hAll_sc, hAll_mf⟩ := lkStepsToSKSAux_bounds [] π.steps π.valid (.refl .tt)
  have hT_eq : (lkRun [] π.steps).foldl (fun acc Q => acc + Q.size) 0 + 1 = π.symbolSize := rfl
  rw [hT_eq] at hAll_sc hAll_mf
  have hba : (KSForm.bigAnd ksRun).size ≤ 6 * π.symbolSize + 1 := by
    dsimp only [ksRun, run]
    have h1 := size_bigAnd_classicalSeq_le (lkRun [] π.steps)
    have : (lkRun [] π.steps).foldl (fun acc Q => acc + Q.size) 0 ≤ π.symbolSize :=
      Nat.le_succ _
    omega
  have hlen : π.steps.length ≤ π.symbolSize := by
    have hfold : ∀ (xs : List ClassicalSequent) (init : Nat),
        xs.foldl (fun acc Q => acc + Q.size) init =
          init + xs.foldl (fun acc Q => acc + Q.size) 0 := by
      intro xs
      induction xs with
      | nil => intro init; simp
      | cons x rs ih =>
          intro init; simp only [List.foldl_cons, Nat.zero_add]
          rw [ih (init + x.size), ih x.size]; omega
    have hl : ∀ xs : List ClassicalSequent,
        xs.length ≤ xs.foldl (fun acc Q => acc + Q.size) 0 := by
      intro xs
      induction xs with
      | nil => exact Nat.le_refl 0
      | cons x rs ihr =>
          have hx : 1 ≤ x.size := by simp [ClassicalSequent.size]
          simp only [List.length_cons, List.foldl_cons, Nat.zero_add]
          rw [hfold rs x.size]; omega
    have h1 := hl (lkRun [] π.steps)
    rw [lkRun_length, List.length_nil, Nat.zero_add] at h1
    dsimp only [LKDeriv.symbolSize]; omega
  have hProj_sc := stepCount_ksUp_bigAnd_proj (frag := .sks) (Nat.le_succ 2) ksRun _ _ hlast
  have hProj_mf := maxFormSize_ksUp_bigAnd_proj (frag := .sks) (Nat.le_succ 2) ksRun _ _ hlast
  have hsz := (dAll.trans dProj).symbolSize_le_steps_mul_max
  set N := π.symbolSize
  have hN1 : 1 ≤ N := by dsimp only [N, LKDeriv.symbolSize]; omega
  have hsc : (dAll.trans dProj).stepCount + 1 ≤ 256 * (N + 1) ^ 3 := by
    rw [CoSDeriv.stepCount_trans]
    dsimp only [dAll, dProj]
    simp only [CoSDeriv.stepCount] at hAll_sc
    have h1 : π.steps.length * (160 * N ^ 2 + 160) ≤ (N + 1) * (240 * (N + 1) ^ 2) := by
      have hsq : 160 * N ^ 2 + 160 ≤ 240 * (N + 1) ^ 2 := by
        have hN2 : N ^ 2 ≤ (N + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ N) 2
        have h4 : 4 ≤ (N + 1) ^ 2 := by
          rw [Nat.pow_two]
          exact Nat.mul_le_mul (by omega : 2 ≤ N + 1) (by omega : 2 ≤ N + 1)
        omega
      exact Nat.mul_le_mul (by omega) hsq
    have h2 : (N + 1) * (240 * (N + 1) ^ 2) = 240 * (N + 1) ^ 3 := by
      rw [Nat.pow_succ (N + 1) 2, Nat.mul_comm (N + 1) (240 * (N + 1) ^ 2), Nat.mul_assoc]
    have h3 : (N + 1) ≤ (N + 1) ^ 3 := by
      have hp : 1 ≤ (N + 1) ^ 2 := Nat.pow_pos (by omega)
      rw [Nat.pow_succ (N + 1) 2, Nat.mul_comm]
      exact Nat.le_mul_of_pos_right (N + 1) hp
    omega
  have hmf : (dAll.trans dProj).maxFormSize ≤ 64 * (N + 1) := by
    rw [CoSDeriv.maxFormSize_trans]
    dsimp only [dAll, dProj]
    simp only [CoSDeriv.maxFormSize, KSForm.size] at hAll_mf
    omega
  calc (dAll.trans dProj).symbolSize
      ≤ ((dAll.trans dProj).stepCount + 1) * (dAll.trans dProj).maxFormSize := hsz
    _ ≤ (256 * (N + 1) ^ 3) * (64 * (N + 1)) := Nat.mul_le_mul hsc hmf
    _ = 2 ^ 14 * (N + 1) ^ 4 := by
        rw [Nat.pow_succ (N + 1) 3]
        have h256 : 256 * 64 = 2 ^ 14 := rfl
        rw [← Nat.mul_assoc, Nat.mul_assoc 256, Nat.mul_comm ((N + 1) ^ 3) 64,
          ← Nat.mul_assoc 256, h256, Nat.mul_assoc (2 ^ 14)]

/-! ## Section 4: `SKS ≤_p Frege` (`dagFrege_p_simulates_sks` & `treeFrege_p_simulates_sks`) -/

/-- Helper: disjunction elimination in `TreeFregeProof`: from `A → C` and `B → C`, derive
`(A ∨ B) → C`. -/
private def tfOrElim {A B C : BForm} (d1 : TreeFregeProof (.imp A C))
    (d2 : TreeFregeProof (.imp B C)) : TreeFregeProof (.imp (.or A B) C) :=
  .mp (.mp (.ax (.axOrE A B C)) d1) d2

/-- Size bound for `tfOrElim`. -/
private theorem tfOrElim_size {A B C : BForm} (d1 : TreeFregeProof (.imp A C))
    (d2 : TreeFregeProof (.imp B C)) :
    (tfOrElim d1 d2).treeSize ≤ d1.treeSize + d2.treeSize + 8 * (A.bSize + B.bSize + C.bSize) + 20 := by
  dsimp only [tfOrElim, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]
  omega

/-- Helper: build `A → (B ∧ C)` from `A → B` and `A → C` in `TreeFregeProof`. -/
private def tfAndPair {A B C : BForm} (d1 : TreeFregeProof (.imp A B))
    (d2 : TreeFregeProof (.imp A C)) : TreeFregeProof (.imp A (.and B C)) :=
  tfMP_under (tfSyl d1 (.ax (.axAndI B C))) d2

/-- Size bound for `tfAndPair`. -/
private theorem tfAndPair_size {A B C : BForm} (d1 : TreeFregeProof (.imp A B))
    (d2 : TreeFregeProof (.imp A C)) :
    (tfAndPair d1 d2).treeSize ≤
      d1.treeSize + d2.treeSize + 80 * (A.bSize + B.bSize + C.bSize) + 120 := by
  have h1 := tfMP_under_size (tfSyl d1 (.ax (.axAndI B C))) d2
  have h2 := tfSyl_size d1 (.ax (.axAndI B C))
  dsimp only [tfAndPair, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize] at h1 h2 ⊢
  omega

/-- Helper: `A ∨ B → B ∨ A` in `TreeFregeProof`. -/
private def tfOrComm (A B : BForm) : TreeFregeProof (.imp (.or A B) (.or B A)) :=
  tfOrElim (.ax (.axOrIR B A)) (.ax (.axOrIL B A))

/-- Helper: `(A ∨ B) ∨ C → A ∨ (B ∨ C)` in `TreeFregeProof`. -/
private def tfOrAssocL (A B C : BForm) :
    TreeFregeProof (.imp (.or (.or A B) C) (.or A (.or B C))) :=
  tfOrElim
    (tfOrElim (.ax (.axOrIL A (.or B C)))
      (tfSyl (.ax (.axOrIL B C)) (.ax (.axOrIR A (.or B C)))))
    (tfSyl (.ax (.axOrIR B C)) (.ax (.axOrIR A (.or B C))))

/-- Helper: `A ∨ (B ∨ C) → (A ∨ B) ∨ C` in `TreeFregeProof`. -/
private def tfOrAssocR (A B C : BForm) :
    TreeFregeProof (.imp (.or A (.or B C)) (.or (.or A B) C)) :=
  tfOrElim
    (tfSyl (.ax (.axOrIL A B)) (.ax (.axOrIL (.or A B) C)))
    (tfOrElim (tfSyl (.ax (.axOrIR A B)) (.ax (.axOrIL (.or A B) C)))
      (.ax (.axOrIR (.or A B) C)))

/-- Helper: `(A ∧ B) ∧ C → A ∧ (B ∧ C)` in `TreeFregeProof`. -/
private def tfAndAssocL (A B C : BForm) :
    TreeFregeProof (.imp (.and (.and A B) C) (.and A (.and B C))) :=
  tfAndPair
    (tfSyl (.ax (.axAndEL (.and A B) C)) (.ax (.axAndEL A B)))
    (tfAndPair (tfSyl (.ax (.axAndEL (.and A B) C)) (.ax (.axAndER A B)))
      (.ax (.axAndER (.and A B) C)))

/-- Helper: `A ∧ (B ∧ C) → (A ∧ B) ∧ C` in `TreeFregeProof`. -/
private def tfAndAssocR (A B C : BForm) :
    TreeFregeProof (.imp (.and A (.and B C)) (.and (.and A B) C)) :=
  tfAndPair
    (tfAndPair (.ax (.axAndEL A (.and B C)))
      (tfSyl (.ax (.axAndER A (.and B C))) (.ax (.axAndEL B C))))
    (tfSyl (.ax (.axAndER A (.and B C))) (.ax (.axAndER B C)))

/-- Helper: switch `(A ∨ B) ∧ C → (A ∧ C) ∨ B` in `TreeFregeProof`. -/
private def tfSwitch (A B C : BForm) :
    TreeFregeProof (.imp (.and (.or A B) C) (.or (.and A C) B)) :=
  -- Uncurry `(A ∨ B) → (C → (A ∧ C) ∨ B)`
  tfUncurry <| tfOrElim
    (tfFlip (tfCurry (tfSyl (tfAndComm C A) (.ax (.axOrIL (.and A C) B)))))
    (tfSyl (.ax (.axOrIR (.and A C) B)) (.ax (.axK (.or (.and A C) B) C)))

/-- Helper: medial `(A ∧ B) ∨ (C ∧ D) → (A ∨ C) ∧ (B ∨ D)` in `TreeFregeProof`. -/
private def tfMedial (A B C D : BForm) :
    TreeFregeProof (.imp (.or (.and A B) (.and C D)) (.and (.or A C) (.or B D))) :=
  tfOrElim
    (tfAndPair (tfSyl (.ax (.axAndEL A B)) (.ax (.axOrIL A C)))
      (tfSyl (.ax (.axAndER A B)) (.ax (.axOrIL B D))))
    (tfAndPair (tfSyl (.ax (.axAndEL C D)) (.ax (.axOrIR A C)))
      (tfSyl (.ax (.axAndER C D)) (.ax (.axOrIR B D))))

/-- Helper: law of excluded middle `⊤ → (φ ∨ ¬φ)` in `TreeFregeProof`. -/
private def tfLEM (φ : BForm) : TreeFregeProof (.imp .top (.or φ (.neg φ))) :=
  tfWeaken .top (tfCaseSplit (.ax (.axOrIL φ (.neg φ))) (.ax (.axOrIR φ (.neg φ))))

/-- Local Frege soundness of every `CoSLocalRule`: produces a `TreeFregeProof` of
`ksToBForm r.prem → ksToBForm r.concl` with linear tree size. -/
def tfLocalRule (r : CoSLocalRule) :
    TreeFregeProof (.imp (ksToBForm r.prem) (ksToBForm r.concl)) := by
  cases r with
  | orComm A B => exact tfOrComm (ksToBForm A) (ksToBForm B)
  | andComm A B => exact tfAndComm (ksToBForm A) (ksToBForm B)
  | orAssocL A B C => exact tfOrAssocL (ksToBForm A) (ksToBForm B) (ksToBForm C)
  | orAssocR A B C => exact tfOrAssocR (ksToBForm A) (ksToBForm B) (ksToBForm C)
  | andAssocL A B C => exact tfAndAssocL (ksToBForm A) (ksToBForm B) (ksToBForm C)
  | andAssocR A B C => exact tfAndAssocR (ksToBForm A) (ksToBForm B) (ksToBForm C)
  | orUnitIntro A => exact .ax (.axOrIL (ksToBForm A) .bot)
  | orUnitElim A => exact tfOrElim (tfId (ksToBForm A)) (.ax (.axBotE (ksToBForm A)))
  | andUnitIntro A => exact tfAndPair (tfId (ksToBForm A)) (tfWeaken (ksToBForm A) (.ax .axTop))
  | andUnitElim A => exact .ax (.axAndEL (ksToBForm A) .top)
  | ttOrIntro => exact .ax (.axOrIL .top .top)
  | ttOrElim => exact tfWeaken (.or .top .top) (.ax .axTop)
  | ffAndIntro => exact tfAndPair (tfId .bot) (tfId .bot)
  | ffAndElim => exact .ax (.axAndEL .bot .bot)
  | switch A B C => exact tfSwitch (ksToBForm A) (ksToBForm B) (ksToBForm C)
  | medial A B C D => exact tfMedial (ksToBForm A) (ksToBForm B) (ksToBForm C) (ksToBForm D)
  | aiDown v => exact tfLEM (.var v)
  | awDownPos v => exact .ax (.axBotE (.var v))
  | awDownNeg v => exact .ax (.axBotE (.neg (.var v)))
  | uwDown => exact .ax (.axBotE .top)
  | acDownPos v => exact tfOrElim (tfId (.var v)) (tfId (.var v))
  | acDownNeg v => exact tfOrElim (tfId (.neg (.var v))) (tfId (.neg (.var v)))
  | acUpPos v => exact tfAndPair (tfId (.var v)) (tfId (.var v))
  | acUpNeg v => exact tfAndPair (tfId (.neg (.var v))) (tfId (.neg (.var v)))
  | awUpPos v => exact tfWeaken (.var v) (.ax .axTop)
  | awUpNeg v => exact tfWeaken (.neg (.var v)) (.ax .axTop)
  | aiUp v =>
      -- `(var v ∧ ¬var v) → ⊥`
      exact tfSyl (tfAndComm (.var v) (.neg (.var v))) (tfUncurry (.ax (.axNegE (.var v))))

private theorem orElim_sz {A B C : BForm} {d1 : TreeFregeProof (.imp A C)}
    {d2 : TreeFregeProof (.imp B C)} {M1 M2 : Nat} (h1 : d1.treeSize ≤ M1) (h2 : d2.treeSize ≤ M2) :
    (tfOrElim d1 d2).treeSize ≤ M1 + M2 + 8 * (A.bSize + B.bSize + C.bSize) + 20 :=
  Nat.le_trans (tfOrElim_size d1 d2) (by omega)

private theorem andPair_sz {A B C : BForm} {d1 : TreeFregeProof (.imp A B)}
    {d2 : TreeFregeProof (.imp A C)} {M1 M2 : Nat} (h1 : d1.treeSize ≤ M1) (h2 : d2.treeSize ≤ M2) :
    (tfAndPair d1 d2).treeSize ≤ M1 + M2 + 80 * (A.bSize + B.bSize + C.bSize) + 120 :=
  Nat.le_trans (tfAndPair_size d1 d2) (by omega)

private theorem syl_sz' {A B C : BForm} {d1 : TreeFregeProof (.imp A B)}
    {d2 : TreeFregeProof (.imp B C)} {M1 M2 : Nat} (h1 : d1.treeSize ≤ M1) (h2 : d2.treeSize ≤ M2) :
    (tfSyl d1 d2).treeSize ≤ M1 + M2 + 8 * A.bSize + 7 * B.bSize + 7 * C.bSize + 16 :=
  Nat.le_trans (tfSyl_size d1 d2) (by omega)

private theorem uncurry_sz' {A B C : BForm} {d : TreeFregeProof (.imp A (.imp B C))} {M : Nat}
    (h : d.treeSize ≤ M) :
    (tfUncurry d).treeSize ≤ M + 30 * (A.bSize + B.bSize + C.bSize) + 60 :=
  Nat.le_trans (tfUncurry_size d) (by omega)

private theorem curry_sz' {A B C : BForm} {d : TreeFregeProof (.imp (.and A B) C)} {M : Nat}
    (h : d.treeSize ≤ M) :
    (tfCurry d).treeSize ≤ M + 80 * (A.bSize + B.bSize + C.bSize) + 120 :=
  Nat.le_trans (tfCurry_size d) (by omega)

private theorem flip_sz' {A B C : BForm} {d : TreeFregeProof (.imp A (.imp B C))} {M : Nat}
    (h : d.treeSize ≤ M) :
    (tfFlip d).treeSize ≤ M + 240 * (A.bSize + B.bSize + C.bSize) + 360 :=
  Nat.le_trans (tfFlip_size d) (by omega)

private theorem weaken_sz' (A : BForm) {B : BForm} {d : TreeFregeProof B} {M : Nat}
    (h : d.treeSize ≤ M) :
    (tfWeaken A d).treeSize ≤ M + 2 * A.bSize + 3 * B.bSize + 3 :=
  Nat.le_trans (tfWeaken_size A d) (by omega)

/-- Linear tree-size bound for `tfLocalRule`: `≤ 2500 * (r.prem.size + r.concl.size) + 8000`. -/
theorem size_tfLocalRule (r : CoSLocalRule) :
    (tfLocalRule r).treeSize ≤ 2500 * (r.prem.size + r.concl.size) + 8000 := by
  cases r with
  | orComm A B =>
      have sA := size_ksToBForm_le A; have sB := size_ksToBForm_le B
      dsimp only [tfLocalRule, tfOrComm, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (tfOrElim_size _ _) ?_
      dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | andComm A B =>
      have sA := size_ksToBForm_le A; have sB := size_ksToBForm_le B
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      exact Nat.le_trans (tfAndComm_size _ _) (by omega)
  | orAssocL A B C =>
      have sA := size_ksToBForm_le A; have sB := size_ksToBForm_le B; have sC := size_ksToBForm_le C
      dsimp only [tfLocalRule, tfOrAssocL, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (orElim_sz (orElim_sz (Nat.le_refl _) (tfSyl_size _ _)) (tfSyl_size _ _)) ?_
      dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | orAssocR A B C =>
      have sA := size_ksToBForm_le A; have sB := size_ksToBForm_le B; have sC := size_ksToBForm_le C
      dsimp only [tfLocalRule, tfOrAssocR, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (orElim_sz (tfSyl_size _ _) (orElim_sz (tfSyl_size _ _) (Nat.le_refl _))) ?_
      dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | andAssocL A B C =>
      have sA := size_ksToBForm_le A; have sB := size_ksToBForm_le B; have sC := size_ksToBForm_le C
      dsimp only [tfLocalRule, tfAndAssocL, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (andPair_sz (tfSyl_size _ _) (andPair_sz (tfSyl_size _ _) (Nat.le_refl _))) ?_
      dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | andAssocR A B C =>
      have sA := size_ksToBForm_le A; have sB := size_ksToBForm_le B; have sC := size_ksToBForm_le C
      dsimp only [tfLocalRule, tfAndAssocR, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (andPair_sz (andPair_sz (Nat.le_refl _) (tfSyl_size _ _)) (tfSyl_size _ _)) ?_
      dsimp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | orUnitIntro A =>
      have sA := size_ksToBForm_le A
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, TreeFregeProof.treeSize,
        FregeAxiom.formula, BForm.bSize, KSForm.size]; omega
  | orUnitElim A =>
      have sA := size_ksToBForm_le A
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (orElim_sz (tfId_size _) (Nat.le_refl _)) ?_
      dsimp only [ksToBForm, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | andUnitIntro A =>
      have sA := size_ksToBForm_le A
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (andPair_sz (tfId_size _) (tfWeaken_size _ _)) ?_
      dsimp only [ksToBForm, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | andUnitElim A =>
      have sA := size_ksToBForm_le A
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, ksToBForm,
        TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, KSForm.size]; omega
  | ttOrIntro | ffAndElim | awDownPos _ | awDownNeg _ | uwDown =>
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, ksToBForm,
        TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, KSForm.size]; omega
  | ttOrElim =>
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (tfWeaken_size _ _) ?_
      dsimp only [ksToBForm, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | ffAndIntro =>
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (andPair_sz (tfId_size _) (tfId_size _)) ?_
      dsimp only [ksToBForm, BForm.bSize]; omega
  | switch A B C =>
      have sA := size_ksToBForm_le A; have sB := size_ksToBForm_le B; have sC := size_ksToBForm_le C
      dsimp only [tfLocalRule, tfSwitch, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (uncurry_sz' (orElim_sz
        (flip_sz' (curry_sz' (syl_sz' (tfAndComm_size _ _) (Nat.le_refl _))))
        (tfSyl_size _ _))) ?_
      dsimp only [ksToBForm, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | medial A B C D =>
      have sA := size_ksToBForm_le A; have sB := size_ksToBForm_le B
      have sC := size_ksToBForm_le C; have sD := size_ksToBForm_le D
      dsimp only [tfLocalRule, tfMedial, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (orElim_sz
        (andPair_sz (tfSyl_size _ _) (tfSyl_size _ _))
        (andPair_sz (tfSyl_size _ _) (tfSyl_size _ _))) ?_
      dsimp only [ksToBForm, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | aiDown v =>
      dsimp only [tfLocalRule, tfLEM, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (weaken_sz' _ (tfCaseSplit_size _ _)) ?_
      dsimp only [ksToBForm, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | acDownPos v =>
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (orElim_sz (tfId_size _) (tfId_size _)) ?_
      dsimp only [ksToBForm, BForm.bSize]; omega
  | acDownNeg v =>
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (orElim_sz (tfId_size _) (tfId_size _)) ?_
      dsimp only [ksToBForm, BForm.bSize]; omega
  | acUpPos v =>
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (andPair_sz (tfId_size _) (tfId_size _)) ?_
      dsimp only [ksToBForm, BForm.bSize]; omega
  | acUpNeg v =>
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (andPair_sz (tfId_size _) (tfId_size _)) ?_
      dsimp only [ksToBForm, BForm.bSize]; omega
  | awUpPos v =>
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (tfWeaken_size _ _) ?_
      dsimp only [ksToBForm, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | awUpNeg v =>
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (tfWeaken_size _ _) ?_
      dsimp only [ksToBForm, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega
  | aiUp v =>
      dsimp only [tfLocalRule, CoSLocalRule.prem, CoSLocalRule.concl, KSForm.size]
      refine Nat.le_trans (syl_sz' (tfAndComm_size _ _) (tfUncurry_size _)) ?_
      dsimp only [ksToBForm, TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize]; omega

/-- **Deep-Context Monotonicity in Hilbert Frege (`tfCtxMono`):**
lifts any implication `ksToBForm A → ksToBForm B` into `ksToBForm (C.fill A) → ksToBForm (C.fill B)`
using the subproof `π` **exactly once** (preventing exponential blowup!). -/
def tfCtxMono : (C : KSCtx) → {A B : KSForm} →
    TreeFregeProof (.imp (ksToBForm A) (ksToBForm B)) →
    TreeFregeProof (.imp (ksToBForm (C.fill A)) (ksToBForm (C.fill B)))
  | .hole, _, _, π => π
  | .andL C R, A, _, π =>
      let ih := tfCtxMono C π
      tfAndPair (tfSyl (.ax (.axAndEL (ksToBForm (C.fill A)) (ksToBForm R))) ih)
        (.ax (.axAndER (ksToBForm (C.fill A)) (ksToBForm R)))
  | .andR L C, A, _, π =>
      let ih := tfCtxMono C π
      tfAndPair (.ax (.axAndEL (ksToBForm L) (ksToBForm (C.fill A))))
        (tfSyl (.ax (.axAndER (ksToBForm L) (ksToBForm (C.fill A)))) ih)
  | .orL C R, _, B, π =>
      let ih := tfCtxMono C π
      tfOrElim (tfSyl ih (.ax (.axOrIL (ksToBForm (C.fill B)) (ksToBForm R))))
        (.ax (.axOrIR (ksToBForm (C.fill B)) (ksToBForm R)))
  | .orR L C, _, B, π =>
      let ih := tfCtxMono C π
      tfOrElim (.ax (.axOrIL (ksToBForm L) (ksToBForm (C.fill B))))
        (tfSyl ih (.ax (.axOrIR (ksToBForm L) (ksToBForm (C.fill B)))))

/-- Quadratic tree-size bound for `tfCtxMono`: additive overhead `≤ 1200 * (C.size + A.size + B.size + 1) ^ 2`. -/
theorem size_tfCtxMono (C : KSCtx) {A B : KSForm}
    (π : TreeFregeProof (.imp (ksToBForm A) (ksToBForm B))) :
    (tfCtxMono C π).treeSize ≤
      π.treeSize + C.size * (600 * (C.size + A.size + B.size) + 250) := by
  induction C with
  | hole => simp [tfCtxMono, KSCtx.size]
  | andL C R ih =>
      have s1 := size_ksToBForm_le (C.fill A)
      have s2 := size_ksToBForm_le (C.fill B)
      have sR := size_ksToBForm_le R
      have hmul :
          C.size * (600 * (C.size + A.size + B.size) + 250) +
            (600 * (C.size + R.size + 1 + A.size + B.size) + 250) ≤
          (C.size + R.size + 1) * (600 * (C.size + R.size + 1 + A.size + B.size) + 250) := by
        have hmono : C.size * (600 * (C.size + A.size + B.size) + 250) ≤
            C.size * (600 * (C.size + R.size + 1 + A.size + B.size) + 250) :=
          Nat.mul_le_mul_left _ (by omega)
        have hstep : (C.size + 1) * (600 * (C.size + R.size + 1 + A.size + B.size) + 250) ≤
            (C.size + R.size + 1) * (600 * (C.size + R.size + 1 + A.size + B.size) + 250) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hstep
        exact Nat.le_trans (Nat.add_le_add_right hmono _) hstep
      dsimp only [tfCtxMono]
      refine Nat.le_trans (andPair_sz (syl_sz' (Nat.le_refl _) ih) (Nat.le_refl _)) ?_
      simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, KSCtx.size,
        KSCtx.size_fill, ksToBForm] at s1 s2 ⊢
      omega
  | andR L C ih =>
      have s1 := size_ksToBForm_le (C.fill A)
      have s2 := size_ksToBForm_le (C.fill B)
      have sL := size_ksToBForm_le L
      have hmul :
          C.size * (600 * (C.size + A.size + B.size) + 250) +
            (600 * (L.size + C.size + 1 + A.size + B.size) + 250) ≤
          (L.size + C.size + 1) * (600 * (L.size + C.size + 1 + A.size + B.size) + 250) := by
        have hmono : C.size * (600 * (C.size + A.size + B.size) + 250) ≤
            C.size * (600 * (L.size + C.size + 1 + A.size + B.size) + 250) :=
          Nat.mul_le_mul_left _ (by omega)
        have hstep : (C.size + 1) * (600 * (L.size + C.size + 1 + A.size + B.size) + 250) ≤
            (L.size + C.size + 1) * (600 * (L.size + C.size + 1 + A.size + B.size) + 250) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hstep
        exact Nat.le_trans (Nat.add_le_add_right hmono _) hstep
      dsimp only [tfCtxMono]
      refine Nat.le_trans (andPair_sz (Nat.le_refl _) (syl_sz' (Nat.le_refl _) ih)) ?_
      simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, KSCtx.size,
        KSCtx.size_fill, ksToBForm] at s1 s2 ⊢
      omega
  | orL C R ih =>
      have s1 := size_ksToBForm_le (C.fill A)
      have s2 := size_ksToBForm_le (C.fill B)
      have sR := size_ksToBForm_le R
      have hmul :
          C.size * (600 * (C.size + A.size + B.size) + 250) +
            (600 * (C.size + R.size + 1 + A.size + B.size) + 250) ≤
          (C.size + R.size + 1) * (600 * (C.size + R.size + 1 + A.size + B.size) + 250) := by
        have hmono : C.size * (600 * (C.size + A.size + B.size) + 250) ≤
            C.size * (600 * (C.size + R.size + 1 + A.size + B.size) + 250) :=
          Nat.mul_le_mul_left _ (by omega)
        have hstep : (C.size + 1) * (600 * (C.size + R.size + 1 + A.size + B.size) + 250) ≤
            (C.size + R.size + 1) * (600 * (C.size + R.size + 1 + A.size + B.size) + 250) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hstep
        exact Nat.le_trans (Nat.add_le_add_right hmono _) hstep
      dsimp only [tfCtxMono]
      refine Nat.le_trans (orElim_sz (syl_sz' ih (Nat.le_refl _)) (Nat.le_refl _)) ?_
      simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, KSCtx.size,
        KSCtx.size_fill, ksToBForm] at s1 s2 ⊢
      omega
  | orR L C ih =>
      have s1 := size_ksToBForm_le (C.fill A)
      have s2 := size_ksToBForm_le (C.fill B)
      have sL := size_ksToBForm_le L
      have hmul :
          C.size * (600 * (C.size + A.size + B.size) + 250) +
            (600 * (L.size + C.size + 1 + A.size + B.size) + 250) ≤
          (L.size + C.size + 1) * (600 * (L.size + C.size + 1 + A.size + B.size) + 250) := by
        have hmono : C.size * (600 * (C.size + A.size + B.size) + 250) ≤
            C.size * (600 * (L.size + C.size + 1 + A.size + B.size) + 250) :=
          Nat.mul_le_mul_left _ (by omega)
        have hstep : (C.size + 1) * (600 * (L.size + C.size + 1 + A.size + B.size) + 250) ≤
            (L.size + C.size + 1) * (600 * (L.size + C.size + 1 + A.size + B.size) + 250) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hstep
        exact Nat.le_trans (Nat.add_le_add_right hmono _) hstep
      dsimp only [tfCtxMono]
      refine Nat.le_trans (orElim_sz (Nat.le_refl _) (syl_sz' ih (Nat.le_refl _))) ?_
      simp only [TreeFregeProof.treeSize, FregeAxiom.formula, BForm.bSize, KSCtx.size,
        KSCtx.size_fill, ksToBForm] at s1 s2 ⊢
      omega

/-- Pure arithmetic step bound for `cosDerivToDAGBuilder`. -/
private theorem cosDerivToDAGBuilder_step_arith
    {dbSz tImpSz b0Sz restSc restMf a0Sz resSz ctxSz premSz conclSz : Nat}
    (hres : resSz ≤ dbSz + tImpSz + b0Sz + restSc * (20000 * (restMf + 1) ^ 2))
    (hctx : tImpSz ≤ (2500 * (premSz + conclSz) + 8000) +
      ctxSz * (600 * (ctxSz + premSz + conclSz) + 250))
    (hA0 : ctxSz + premSz ≤ max a0Sz restMf)
    (hB0 : ctxSz + conclSz ≤ max a0Sz restMf)
    (hB0_sz : b0Sz ≤ 2 * (max a0Sz restMf + 1)) :
    resSz ≤ dbSz + (restSc + 1) * (20000 * (max a0Sz restMf + 1) ^ 2) := by
  set M := max a0Sz restMf
  have hmul1 : ctxSz * (600 * (ctxSz + premSz + conclSz) + 250) ≤
      (M + 1) * (1450 * (M + 1)) := Nat.mul_le_mul (by omega) (by omega)
  have hmul2 : (M + 1) * (1450 * (M + 1)) = 1450 * (M + 1) ^ 2 := by
    rw [Nat.pow_two, Nat.mul_comm (M + 1) (1450 * (M + 1)), Nat.mul_assoc]
  have hM1 : M + 1 ≤ (M + 1) ^ 2 := by
    rw [Nat.pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h1 : 1 ≤ (M + 1) ^ 2 := Nat.pow_pos (by omega)
  have hmono : restSc * (20000 * (restMf + 1) ^ 2) ≤ restSc * (20000 * (M + 1) ^ 2) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.le_max_right _ _) 1) 2))
  have hdist : (restSc + 1) * (20000 * (M + 1) ^ 2) =
      restSc * (20000 * (M + 1) ^ 2) + 20000 * (M + 1) ^ 2 := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- Helper: fold a `CoSDeriv frag A B` into a `DAGBuilder`, advancing a derived line holding
`ksToBForm A` to a derived line holding `ksToBForm B`. -/
private theorem cosDerivToDAGBuilder {frag : CoSFrag} {A B : KSForm}
    (d : CoSDeriv frag A B) :
    ∀ (DB : DAGBuilder) (idx : Nat),
      getElem? (DB.steps.map DAGStep.formula) idx = some (ksToBForm A) →
      ∃ (DB' : DAGBuilder) (idx' : Nat),
        getElem? (DB'.steps.map DAGStep.formula) idx' = some (ksToBForm B) ∧
        DB'.steps ≠ [] ∧
        DB'.size ≤ DB.size + d.stepCount * (20000 * (d.maxFormSize + 1) ^ 2) := by
  induction d with
  | refl A =>
      intro DB idx hidx
      have hne : DB.steps ≠ [] := fun hnil => by rw [hnil] at hidx; simp at hidx
      exact ⟨DB, idx, hidx, hne, by simp⟩
  | step ctx r hfrag hp hm rest ih =>
      subst hp; subst hm
      intro DB idx hidx
      let A₀ := ctx.fill r.prem
      let B₀ := ctx.fill r.concl
      let tImp : TreeFregeProof (.imp (ksToBForm A₀) (ksToBForm B₀)) :=
        tfCtxMono ctx (tfLocalRule r)
      let p1 := DB.embedTree tImp
      have hIdx1 : getElem? (p1.1.steps.map DAGStep.formula) idx = some (ksToBForm A₀) := by
        dsimp only [p1, DAGBuilder.embedTree, DAGBuilder.appendProof]
        rw [List.map_append]
        exact getElem?_append_preserve _ _ hidx
      have hImp1 : getElem? (p1.1.steps.map DAGStep.formula) p1.2 =
          some (.imp (ksToBForm A₀) (ksToBForm B₀)) :=
        DB.embedTree_getElem? tImp
      let p2 := p1.1.pushMP p1.2 idx (ksToBForm A₀) (ksToBForm B₀) hImp1 hIdx1
      have hIdx2 : getElem? (p2.1.steps.map DAGStep.formula) p2.2 = some (ksToBForm B₀) :=
        p1.1.pushMP_getElem? p1.2 idx (ksToBForm A₀) (ksToBForm B₀) hImp1 hIdx1
      obtain ⟨DB', idx', hB, hne, hres_raw⟩ := ih p2.1 p2.2 hIdx2
      refine ⟨DB', idx', hB, hne, ?_⟩
      have hp1_sz : p1.1.size = DB.size + tImp.treeSize := DB.embedTree_size tImp
      have hp2_sz : p2.1.size = p1.1.size + (ksToBForm B₀).bSize := by
        simp [p2, DAGBuilder.pushMP, DAGBuilder.size, DAGStep.formula]
      have hres : DB'.size ≤
          DB.size + tImp.treeSize + (ksToBForm B₀).bSize +
            rest.stepCount * (20000 * (rest.maxFormSize + 1) ^ 2) := by
        omega
      have hctx : tImp.treeSize ≤
          (2500 * (r.prem.size + r.concl.size) + 8000) +
            ctx.size * (600 * (ctx.size + r.prem.size + r.concl.size) + 250) :=
        Nat.le_trans (size_tfCtxMono ctx (tfLocalRule r))
          (Nat.add_le_add_right (size_tfLocalRule r) _)
      have hA0 : ctx.size + r.prem.size ≤ max A₀.size rest.maxFormSize := by
        dsimp only [A₀]; rw [← KSCtx.size_fill]; exact Nat.le_max_left _ _
      have hB0 : ctx.size + r.concl.size ≤ max A₀.size rest.maxFormSize := by
        rw [← KSCtx.size_fill]
        exact Nat.le_trans rest.start_size_le_maxFormSize (Nat.le_max_right _ _)
      have hB0_sz : (ksToBForm B₀).bSize ≤ 2 * (max A₀.size rest.maxFormSize + 1) := by
        have h1 := size_ksToBForm_le B₀
        have h2 : B₀.size ≤ rest.maxFormSize := rest.start_size_le_maxFormSize
        omega
      exact cosDerivToDAGBuilder_step_arith hres hctx hA0 hB0 hB0_sz

/-- **Bruscoli–Guglielmi Direction 2 (`dagFrege_p_simulates_sks`, `SKS ≤_p DAGFrege`):**
every `SKSProof φ` (and hence every `KS`/`KS⁺`/`CutFreeSKS` proof) compiles into a Hilbert
`DAGFregeProof (ksToBForm φ)` of explicit cubic symbol size `≤ 2 ^ 15 * (π.symbolSize + 1) ^ 3`. -/
theorem dagFrege_p_simulates_sks {frag : CoSFrag} {φ : KSForm} (π : CoSDeriv frag .tt φ) :
    ∃ π' : DAGFregeProof (ksToBForm φ),
      π'.dagSize ≤ 2 ^ 15 * (π.symbolSize + 1) ^ 3 := by
  let p0 := DAGBuilder.empty.pushAx .axTop
  have h0 : getElem? (p0.1.steps.map DAGStep.formula) p0.2 = some (ksToBForm .tt) :=
    DAGBuilder.empty.pushAx_getElem? .axTop
  obtain ⟨DB, idx, hidx, hne, hsz⟩ := cosDerivToDAGBuilder π p0.1 p0.2 h0
  -- Slice `DB.steps` to `idx + 1` so `idx` is the final line (in fact `idx = DB.steps.length - 1`)
  have hlt : idx < DB.steps.length := by
    have h := (List.getElem?_eq_some_iff.mp hidx).1
    simpa using h
  let steps' := DB.steps.take (idx + 1)
  have hne' : steps' ≠ [] := by
    intro hnil
    have : steps'.length = 0 := by rw [hnil]; rfl
    simp [steps', Nat.min_eq_left (Nat.succ_le_of_lt hlt)] at this
  have hval' : DAGStepsValid steps' := by
    intro k hk
    have hlen' : steps'.length = idx + 1 := by
      simp [steps', Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    have hk_lt : k < DB.steps.length := Nat.lt_of_lt_of_le hk (by rw [hlen']; exact hlt)
    have htake : (steps'.take k) = DB.steps.take k := by
      dsimp only [steps']; rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [htake, List.getElem_take]
    exact DB.valid k hk_lt
  have hconcl : (steps'.getLast hne').formula = ksToBForm φ := by
    have hlen' : steps'.length = idx + 1 := by
      simp [steps', Nat.min_eq_left (Nat.succ_le_of_lt hlt)]
    rw [List.getLast_eq_getElem hne']
    have h1 : steps'[steps'.length - 1] = DB.steps[idx] := by
      simp [steps', hlen']
    rw [h1]
    have h2 : getElem? (DB.steps.map DAGStep.formula) idx = some (DB.steps[idx]).formula := by
      rw [List.getElem?_map, List.getElem?_eq_getElem hlt, Option.map_some]
    rw [h2] at hidx
    exact Option.some.inj hidx
  refine ⟨⟨steps', hne', hval', hconcl⟩, ?_⟩
  have hd_le_DB : (⟨steps', hne', hval', hconcl⟩ : DAGFregeProof (ksToBForm φ)).dagSize ≤ DB.size := by
    dsimp only [DAGFregeProof.dagSize, DAGFregeProof.lines, DAGBuilder.size, steps']
    conv_rhs => rw [← List.take_append_drop (idx + 1) DB.steps]
    rw [List.map_append, List.map_append, List.sum_append]
    exact Nat.le_add_right _ _
  have hp0_sz : p0.1.size = 1 := rfl
  have hsc_le : π.stepCount ≤ π.symbolSize := by
    have := π.stepCount_succ_le_symbolSize; omega
  have hmf_le : π.maxFormSize ≤ π.symbolSize := π.maxFormSize_le_symbolSize
  set S := π.symbolSize
  have hmul : π.stepCount * (20000 * (π.maxFormSize + 1) ^ 2) ≤
      (S + 1) * (20000 * (S + 1) ^ 2) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
  have h1 : (S + 1) * (20000 * (S + 1) ^ 2) = 20000 * (S + 1) ^ 3 := by
    rw [Nat.pow_succ (S + 1) 2, Nat.mul_comm (S + 1) (20000 * (S + 1) ^ 2), Nat.mul_assoc]
  have hpos3 : 1 ≤ (S + 1) ^ 3 := Nat.pow_pos (by omega)
  have hpow15 : (2 ^ 15 : Nat) = 32768 := rfl
  omega

/-- **`SKS ≤_p TreeFrege` (`treeFrege_p_simulates_sks`):** immediate polynomial simulation into
tree-like Frege via Krajíček's `dagToTreeFrege`. -/
theorem treeFrege_p_simulates_sks {frag : CoSFrag} {φ : KSForm} (π : CoSDeriv frag .tt φ) :
    ∃ π' : TreeFregeProof (ksToBForm φ),
      π'.treeSize ≤ 2 ^ 65 * (π.symbolSize + 1) ^ 9 := by
  obtain ⟨d, hd⟩ := dagFrege_p_simulates_sks π
  refine ⟨dagToTreeFrege d, ?_⟩
  have ht := treeFrege_p_simulates_dagFrege d
  set S := π.symbolSize
  have h1 : d.dagSize + 1 ≤ 2 ^ 16 * (S + 1) ^ 3 := by
    have hp : 1 ≤ (S + 1) ^ 3 := Nat.pow_pos (by omega)
    omega
  have hcube : (d.dagSize + 1) ^ 3 ≤ (2 ^ 16 * (S + 1) ^ 3) ^ 3 := Nat.pow_le_pow_left h1 3
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hcube
  have h2 : 3500 * (2 ^ (16 * 3) * (S + 1) ^ (3 * 3)) ≤ 2 ^ 65 * (S + 1) ^ 9 := by
    rw [← Nat.mul_assoc]
    refine Nat.mul_le_mul_right ((S + 1) ^ 9) ?_
    have h3500 : 3500 ≤ 2 ^ 17 := by decide
    have hpow : 2 ^ 17 * 2 ^ (16 * 3) = 2 ^ 65 := by rw [← Nat.pow_add]
    exact hpow ▸ Nat.mul_le_mul_right (2 ^ (16 * 3)) h3500
  exact Nat.le_trans ht (Nat.le_trans (Nat.mul_le_mul_left 3500 hcube) h2)

/-! ## Section 5: Bruscoli–Guglielmi (2009) Headline Polynomial Equivalence `SKS ≡_p Frege` -/

/-- **Bruscoli–Guglielmi (2009) Bidirectional Polynomial Equivalence `SKS ≡_p Frege`
(`bruscoli_guglielmi_sks_p_equiv_frege`):**
packages all four polynomial simulations establishing that propositional deep inference with atomic
cut (`SKS`) is polynomially equivalent to both DAG and tree-like Hilbert Frege systems and
polynomially simulates Gentzen's sequent calculus `LK`:
1. `DAGFrege ≤_p SKS` (`O(S^3)`),
2. `SKS ≤_p DAGFrege` (`O(S^3)`),
3. `TreeFrege ≤_p SKS` (`O(S^3)`) and `SKS ≤_p TreeFrege` (`O(S^9)`),
4. `LK ≤_p SKS` (`O(S^4)`). -/
theorem bruscoli_guglielmi_sks_p_equiv_frege :
    (∀ {φ : BForm} (π : DAGFregeProof φ),
      ∃ π' : SKSProof (bFormToKS true φ), π'.symbolSize ≤ 2 ^ 12 * (π.dagSize + 1) ^ 3) ∧
    (∀ {φ : KSForm} (π : SKSProof φ),
      ∃ π' : DAGFregeProof (ksToBForm φ), π'.dagSize ≤ 2 ^ 15 * (π.symbolSize + 1) ^ 3) ∧
    (∀ {φ : BForm} (π : TreeFregeProof φ),
      ∃ π' : SKSProof (bFormToKS true φ), π'.symbolSize ≤ 2 ^ 12 * (π.treeSize + 1) ^ 3) ∧
    (∀ {φ : KSForm} (π : SKSProof φ),
      ∃ π' : TreeFregeProof (ksToBForm φ), π'.treeSize ≤ 2 ^ 65 * (π.symbolSize + 1) ^ 9) ∧
    (∀ {S : ClassicalSequent} (π : LKProof S),
      ∃ π' : SKSProof (classicalSeqToKS S), π'.symbolSize ≤ 2 ^ 14 * (π.symbolSize + 1) ^ 4) :=
  ⟨fun π => sks_p_simulates_dagFrege π,
   fun π => dagFrege_p_simulates_sks π,
   fun π => sks_p_simulates_treeFrege π,
   fun π => treeFrege_p_simulates_sks π,
   fun π => sks_p_simulates_lk π⟩

end PNP.BruscoliGuglielmi
