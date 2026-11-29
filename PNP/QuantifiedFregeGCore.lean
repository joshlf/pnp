import PNP.ExtendedFregeTFNPWitnessing

/-!
# Quantified Propositional Calculi `G`, `G_i`, `G_i^*` and `G_0 ≡_p Frege` Core (`QuantifiedFregeGCore`)

This module mechanizes the foundational syntax, semantics, Gentzen sequent calculi (`G_i^*`, `G_i`,
and full `G`), hierarchy simulations, and `G_0 ≡_p Frege` polynomial equivalence from Krajíček and
Pudlák (1990), *Quantified propositional calculi and fragments of bounded arithmetic*:

1. **Quantified Propositional Formulas (`QForm`) & Alternation Hierarchy (`Σ^q_i` / `Π^q_i`):**
   - Locally nameless quantified Boolean formulas (`bot`, `top`, `fvar`, `bvar`, `neg`, `and`, `or`,
     `imp`, `ex`, `all`) with computable Boolean evaluation `qEval`, formula size `qSize`, capture-free
     binder opening `openQ`, free-variable substitution `substFVar`, and variable renaming
     `renameFVar`.
   - Syntactic quantifier-alternation predicates `IsQFree`, `IsSigmaQ i`, and `IsPiQ i` with
     constructive rank monotonicity, negation duality, and substitution invariance lemmas.
2. **Tree-Like (`G_i^*`) and DAG (`G_i`, `G`) Quantified Propositional Sequent Calculi:**
   - Tree-like Gentzen calculus `GStarProof i Γ Δ` (`G_i^*`) with propositional rules, quantifier
     rules (`∃R` and `∀L` restricted to quantifier-free witnesses, `∃L` and `∀R` with fresh
     eigenvariables), and `Σ^q_i`-Cut.
   - DAG sequent calculus `GDAGProofBound bound` unifying bounded-cut `GDAGProof i` (`G_i`) and
     unbounded-cut `FullGProof` (`G`), with constructive soundness (`gStarProof_sound`,
     `gDagProof_sound`) and polynomial-size hierarchy simulations (`gStar_to_gDag`,
     `gStar_mono_rank`, `gDag_mono_rank`, `gDag_to_fullG`, and `gDag_to_next_gStar`:
     `G_i ≤_p G_{i+1}^*`).
3. **Downstream Modules:**
   - `PNP.QuantifiedFregeG0AndG1Star`: `G_0 ≡_p Frege` (`g0_p_equiv_ef_frege`) and Krajíček–Pudlák
     `G_1^* ≡_p Extended Frege` (`g1Star_p_equiv_ef`).
   - `PNP.QuantifiedFregeGEquiv`: Bounded Arithmetic ↔ `G_i` translations (`S¹₂ → G_1^*`,
     `T¹₂ → G_1 ≤_p G_2^*`) and grand synthesis.
-/

set_option autoImplicit false

namespace PNP.QuantifiedFregeG

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing
open List (mem_cons_self mem_cons_of_mem)

/-! ## Section 1: Quantified Propositional Formulas (`QForm`), `Σ^q_i` / `Π^q_i`, and Substitution -/

/-- Locally nameless quantified propositional formulas (`fvar` for free variables, `bvar` for
de Bruijn bound indices under `ex`/`all`). -/
inductive QForm : Type
  | bot : QForm
  | top : QForm
  | fvar (v : Nat) : QForm
  | bvar (k : Nat) : QForm
  | neg (φ : QForm) : QForm
  | and (φ ψ : QForm) : QForm
  | or (φ ψ : QForm) : QForm
  | imp (φ ψ : QForm) : QForm
  | ex (body : QForm) : QForm
  | all (body : QForm) : QForm
  deriving DecidableEq, Repr

/-- Derived biconditional `(φ → ψ) ∧ (ψ → φ)` on `QForm`. -/
def qIff (φ ψ : QForm) : QForm :=
  .and (.imp φ ψ) (.imp ψ φ)

/-- Finite conjunction over a list of `QForm`s (`[] ↦ ⊤`). -/
def qConj : List QForm → QForm
  | [] => .top
  | φ :: rest => .and φ (qConj rest)

/-- Finite disjunction over a list of `QForm`s (`[] ↦ ⊥`). -/
def qDisj : List QForm → QForm
  | [] => .bot
  | φ :: rest => .or φ (qDisj rest)

/-- Syntactic AST size of a `QForm`. -/
def qSize : QForm → Nat
  | .bot | .top | .fvar _ | .bvar _ => 1
  | .neg φ => qSize φ + 1
  | .and φ ψ | .or φ ψ | .imp φ ψ => qSize φ + qSize ψ + 1
  | .ex body | .all body => qSize body + 1

/-- Every `QForm` has positive syntactic size (`1 ≤ qSize φ`). -/
theorem qSize_pos (φ : QForm) : 1 ≤ qSize φ := by
  cases φ <;> simp only [qSize] <;> omega

/-- Total syntactic size of a list of `QForm`s. -/
def qListSize : List QForm → Nat
  | [] => 0
  | φ :: rest => qSize φ + qListSize rest

/-- Total syntactic size of a sequent `Γ ⊢ Δ`. -/
def seqSize (Γ Δ : List QForm) : Nat :=
  qListSize Γ + qListSize Δ + 1

/-- Size bound for `qIff`. -/
theorem qSize_qIff (φ ψ : QForm) :
    qSize (qIff φ ψ) = 2 * qSize φ + 2 * qSize ψ + 3 := by
  simp only [qIff, qSize]; omega

/-- Size of a finite conjunction `qConj`. -/
theorem qSize_qConj (fs : List QForm) :
    qSize (qConj fs) = qListSize fs + fs.length + 1 := by
  induction fs with
  | nil => rfl
  | cons φ rest ih => simp only [qConj, qSize, qListSize, List.length_cons, ih]; omega

/-- Size of a finite disjunction `qDisj`. -/
theorem qSize_qDisj (fs : List QForm) :
    qSize (qDisj fs) = qListSize fs + fs.length + 1 := by
  induction fs with
  | nil => rfl
  | cons φ rest ih => simp only [qDisj, qSize, qListSize, List.length_cons, ih]; omega

/-- `qListSize` distributes over list concatenation. -/
theorem qListSize_append (l₁ l₂ : List QForm) :
    qListSize (l₁ ++ l₂) = qListSize l₁ + qListSize l₂ := by
  induction l₁ with
  | nil => simp [qListSize]
  | cons x xs ih => simp only [List.cons_append, qListSize, ih]; omega

/-- Pointwise update of a Boolean assignment `ρ : Nat → Bool` at free variable `v`. -/
def updateEnv (ρ : Nat → Bool) (v : Nat) (b : Bool) : Nat → Bool :=
  fun u => if u = v then b else ρ u

/-- Evaluating `updateEnv ρ v b` at `v` yields `b`. -/
@[simp] theorem updateEnv_self (ρ : Nat → Bool) (v : Nat) (b : Bool) :
    updateEnv ρ v b v = b := by
  simp [updateEnv]

/-- Evaluating `updateEnv ρ v b` at `u ≠ v` agrees with `ρ u`. -/
@[simp] theorem updateEnv_ne (ρ : Nat → Bool) {u v : Nat} (hne : u ≠ v) (b : Bool) :
    updateEnv ρ v b u = ρ u := by
  simp [updateEnv, hne]

/-- Computable Boolean semantics of `QForm` under bound-variable stack `β` and free-variable
assignment `ρ`. -/
def evalQ (β : List Bool) (ρ : Nat → Bool) : QForm → Bool
  | .bot => false
  | .top => true
  | .fvar v => ρ v
  | .bvar k => β.getD k false
  | .neg φ => !(evalQ β ρ φ)
  | .and φ ψ => evalQ β ρ φ && evalQ β ρ ψ
  | .or φ ψ => evalQ β ρ φ || evalQ β ρ ψ
  | .imp φ ψ => !(evalQ β ρ φ) || evalQ β ρ ψ
  | .ex body => evalQ (false :: β) ρ body || evalQ (true :: β) ρ body
  | .all body => evalQ (false :: β) ρ body && evalQ (true :: β) ρ body

/-- Top-level Boolean evaluation of a `QForm` under free-variable assignment `ρ`. -/
def qEval (ρ : Nat → Bool) (φ : QForm) : Bool :=
  evalQ [] ρ φ

/-- Semantic evaluation of `qIff`. -/
@[simp] theorem evalQ_qIff (β : List Bool) (ρ : Nat → Bool) (φ ψ : QForm) :
    evalQ β ρ (qIff φ ψ) = (evalQ β ρ φ == evalQ β ρ ψ) := by
  dsimp only [qIff, evalQ]
  cases evalQ β ρ φ <;> cases evalQ β ρ ψ <;> rfl

/-- Semantic evaluation of `qConj`. -/
theorem evalQ_qConj (β : List Bool) (ρ : Nat → Bool) (fs : List QForm) :
    evalQ β ρ (qConj fs) = fs.all (fun φ => evalQ β ρ φ) := by
  induction fs with
  | nil => rfl
  | cons φ rest ih => simp only [qConj, evalQ, List.all_cons, ih]

/-- Semantic evaluation of `qDisj`. -/
theorem evalQ_qDisj (β : List Bool) (ρ : Nat → Bool) (fs : List QForm) :
    evalQ β ρ (qDisj fs) = fs.any (fun φ => evalQ β ρ φ) := by
  induction fs with
  | nil => rfl
  | cons φ rest ih => simp only [qDisj, evalQ, List.any_cons, ih]

/-- Quantifier-absence check (`true` iff `φ` contains neither `ex` nor `all`). -/
def noQuant : QForm → Bool
  | .bot | .top | .fvar _ | .bvar _ => true
  | .neg φ => noQuant φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => noQuant φ && noQuant ψ
  | .ex _ | .all _ => false

/-- Local closure check at binder depth `d`: every `bvar k` satisfies `k < d`. -/
def lcQ (d : Nat) : QForm → Bool
  | .bot | .top | .fvar _ => true
  | .bvar k => decide (k < d)
  | .neg φ => lcQ d φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => lcQ d φ && lcQ d ψ
  | .ex body | .all body => lcQ (d + 1) body

/-- Monotonicity of local closure `lcQ` in the binder depth `d`. -/
theorem lcQ_mono {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) : ∀ φ : QForm, lcQ d₁ φ = true → lcQ d₂ φ = true
  | .bot, h | .top, h | .fvar _, h => h
  | .bvar _, h => decide_eq_true (Nat.lt_of_lt_of_le (of_decide_eq_true h) hd)
  | .neg φ, h => lcQ_mono hd φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h ⊢
      exact ⟨lcQ_mono hd φ h.1, lcQ_mono hd ψ h.2⟩
  | .ex body, h | .all body, h => lcQ_mono (Nat.succ_le_succ hd) body h

/-- Locally closed quantifier-free formulas (`noQuant φ && lcQ 0 φ`). -/
def IsQFree (φ : QForm) : Bool :=
  noQuant φ && lcQ 0 φ

/-- `IsQFree` for derived biconditional `qIff`. -/
theorem isQFree_qIff {φ ψ : QForm} (hφ : IsQFree φ = true) (hψ : IsQFree ψ = true) :
    IsQFree (qIff φ ψ) = true := by
  simp only [IsQFree, qIff, noQuant, lcQ, Bool.and_eq_true] at hφ hψ ⊢
  exact ⟨⟨⟨hφ.1, hψ.1⟩, ⟨hψ.1, hφ.1⟩⟩, ⟨⟨hφ.2, hψ.2⟩, ⟨hψ.2, hφ.2⟩⟩⟩

/-- `IsQFree` for finite conjunction `qConj`. -/
theorem isQFree_qConj {fs : List QForm} (h : ∀ φ ∈ fs, IsQFree φ = true) :
    IsQFree (qConj fs) = true := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
      have h1 := h φ mem_cons_self
      have h2 := ih (fun x hx => h x (mem_cons_of_mem _ hx))
      simp only [IsQFree, qConj, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `IsQFree` for finite disjunction `qDisj`. -/
theorem isQFree_qDisj {fs : List QForm} (h : ∀ φ ∈ fs, IsQFree φ = true) :
    IsQFree (qDisj fs) = true := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
      have h1 := h φ mem_cons_self
      have h2 := ih (fun x hx => h x (mem_cons_of_mem _ hx))
      simp only [IsQFree, qDisj, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

private abbrev andMp {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := Bool.and_eq_true a b |>.mp h
private abbrev andMpr {a b : Bool} (h : a = true ∧ b = true) : (a && b) = true := Bool.and_eq_true a b |>.mpr h
private abbrev orMp {a b : Bool} (h : (a || b) = true) : a = true ∨ b = true := Bool.or_eq_true a b |>.mp h
private abbrev orMpr {a b : Bool} (h : a = true ∨ b = true) : (a || b) = true := Bool.or_eq_true a b |>.mpr h
private theorem lcQ_qf {φ : QForm} (h : IsQFree φ = true) : lcQ 0 φ = true := (andMp h).2
private theorem andBool {a b c d : Bool} (h₁ : a = true → c = true) (h₂ : b = true → d = true) :
    (a && b) = true → (c && d) = true := fun h => let ⟨x, y⟩ := andMp h; andMpr ⟨h₁ x, h₂ y⟩

/-- Evaluation invariance for locally closed formulas under stack extension. -/
theorem evalQ_of_lcQ :
    ∀ (φ : QForm) (d : Nat) (β extra : List Bool) (ρ : Nat → Bool),
      d ≤ β.length → lcQ d φ = true → evalQ (β ++ extra) ρ φ = evalQ β ρ φ
  | .bot, _, _, _, _, _, _ | .top, _, _, _, _, _, _ | .fvar _, _, _, _, _, _, _ => rfl
  | .bvar k, d, β, _, _, hd, h => by
      have hk : k < β.length := Nat.lt_of_lt_of_le (of_decide_eq_true h) hd
      simp only [evalQ, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  | .neg φ, d, β, extra, ρ, hd, h => congrArg Bool.not (evalQ_of_lcQ φ d β extra ρ hd h)
  | .and φ ψ, d, β, extra, ρ, hd, h => let ⟨h1, h2⟩ := andMp h
      congrArg₂ Bool.and (evalQ_of_lcQ φ d β extra ρ hd h1) (evalQ_of_lcQ ψ d β extra ρ hd h2)
  | .or φ ψ, d, β, extra, ρ, hd, h => let ⟨h1, h2⟩ := andMp h
      congrArg₂ Bool.or (evalQ_of_lcQ φ d β extra ρ hd h1) (evalQ_of_lcQ ψ d β extra ρ hd h2)
  | .imp φ ψ, d, β, extra, ρ, hd, h => let ⟨h1, h2⟩ := andMp h
      congrArg₂ (fun a b => !a || b) (evalQ_of_lcQ φ d β extra ρ hd h1) (evalQ_of_lcQ ψ d β extra ρ hd h2)
  | .ex body, d, β, extra, ρ, hd, h =>
      congrArg₂ Bool.or (evalQ_of_lcQ body (d + 1) (false :: β) extra ρ (Nat.succ_le_succ hd) h)
        (evalQ_of_lcQ body (d + 1) (true :: β) extra ρ (Nat.succ_le_succ hd) h)
  | .all body, d, β, extra, ρ, hd, h =>
      congrArg₂ Bool.and (evalQ_of_lcQ body (d + 1) (false :: β) extra ρ (Nat.succ_le_succ hd) h)
        (evalQ_of_lcQ body (d + 1) (true :: β) extra ρ (Nat.succ_le_succ hd) h)

/-- A locally closed formula (`lcQ 0 φ = true`) evaluates identically under any stack `β` as under
the empty stack `[]`. -/
theorem evalQ_eq_qEval_of_lcQ {φ : QForm} (hlc : lcQ 0 φ = true) (β : List Bool) (ρ : Nat → Bool) :
    evalQ β ρ φ = qEval ρ φ := by
  simpa only [List.nil_append, qEval] using evalQ_of_lcQ φ 0 [] β ρ (Nat.zero_le _) hlc

mutual
  private def hasSigmaStep (prevSigma prevPi : QForm → Bool) : QForm → Bool
    | .bot | .top | .fvar _ | .bvar _ => true
    | .neg φ => hasPiStep prevSigma prevPi φ
    | .and φ ψ | .or φ ψ =>
        hasSigmaStep prevSigma prevPi φ && hasSigmaStep prevSigma prevPi ψ
    | .imp φ ψ => hasPiStep prevSigma prevPi φ && hasSigmaStep prevSigma prevPi ψ
    | .ex body => hasSigmaStep prevSigma prevPi body
    | .all body => prevPi (.all body)

  private def hasPiStep (prevSigma prevPi : QForm → Bool) : QForm → Bool
    | .bot | .top | .fvar _ | .bvar _ => true
    | .neg φ => hasSigmaStep prevSigma prevPi φ
    | .and φ ψ | .or φ ψ =>
        hasPiStep prevSigma prevPi φ && hasPiStep prevSigma prevPi ψ
    | .imp φ ψ => hasSigmaStep prevSigma prevPi φ && hasPiStep prevSigma prevPi ψ
    | .ex body => prevSigma (.ex body)
    | .all body => hasPiStep prevSigma prevPi body
end

private def hasRankPair : Nat → (QForm → Bool) × (QForm → Bool)
  | 0 => (noQuant, noQuant)
  | i + 1 =>
      let rp := hasRankPair i
      (hasSigmaStep rp.1 rp.2, hasPiStep rp.1 rp.2)

/-- Syntactic `Σ^q_i` quantifier-alternation rank (`hasSigmaRank i φ`) ignoring local closure. -/
def hasSigmaRank (i : Nat) (φ : QForm) : Bool :=
  (hasRankPair i).1 φ

/-- Syntactic `Π^q_i` quantifier-alternation rank (`hasPiRank i φ`) ignoring local closure. -/
def hasPiRank (i : Nat) (φ : QForm) : Bool :=
  (hasRankPair i).2 φ

/-- Krajíček–Pudlák `Σ^q_i` formula class (`hasSigmaRank i φ && lcQ 0 φ`). -/
def IsSigmaQ (i : Nat) (φ : QForm) : Bool :=
  hasSigmaRank i φ && lcQ 0 φ

/-- Krajíček–Pudlák `Π^q_i` formula class (`hasPiRank i φ && lcQ 0 φ`). -/
def IsPiQ (i : Nat) (φ : QForm) : Bool :=
  hasPiRank i φ && lcQ 0 φ

/-- `IsSigmaQ 0` coincides with `IsQFree`. -/
@[simp] theorem isSigmaQ_zero (φ : QForm) : IsSigmaQ 0 φ = IsQFree φ := rfl

/-- `IsPiQ 0` coincides with `IsQFree`. -/
@[simp] theorem isPiQ_zero (φ : QForm) : IsPiQ 0 φ = IsQFree φ := rfl

private theorem hasStep_mono (s₁ p₁ s₂ p₂ : QForm → Bool)
    (hs : ∀ φ, s₁ φ = true → s₂ φ = true)
    (hp : ∀ φ, p₁ φ = true → p₂ φ = true) :
    ∀ φ : QForm,
      (hasSigmaStep s₁ p₁ φ = true → hasSigmaStep s₂ p₂ φ = true) ∧
      (hasPiStep s₁ p₁ φ = true → hasPiStep s₂ p₂ φ = true)
  | .bot | .top | .fvar _ | .bvar _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .neg φ =>
      let ih := hasStep_mono s₁ p₁ s₂ p₂ hs hp φ; ⟨ih.2, ih.1⟩
  | .and φ ψ | .or φ ψ =>
      let ih1 := hasStep_mono s₁ p₁ s₂ p₂ hs hp φ; let ih2 := hasStep_mono s₁ p₁ s₂ p₂ hs hp ψ
      ⟨andBool ih1.1 ih2.1, andBool ih1.2 ih2.2⟩
  | .imp φ ψ =>
      let ih1 := hasStep_mono s₁ p₁ s₂ p₂ hs hp φ; let ih2 := hasStep_mono s₁ p₁ s₂ p₂ hs hp ψ
      ⟨andBool ih1.2 ih2.1, andBool ih1.1 ih2.2⟩
  | .ex body => let ih := hasStep_mono s₁ p₁ s₂ p₂ hs hp body; ⟨ih.1, hs (.ex body)⟩
  | .all body => let ih := hasStep_mono s₁ p₁ s₂ p₂ hs hp body; ⟨hp (.all body), ih.2⟩

private theorem noQuant_to_hasStep_base :
    ∀ φ : QForm,
      (noQuant φ = true → hasSigmaStep noQuant noQuant φ = true) ∧
      (noQuant φ = true → hasPiStep noQuant noQuant φ = true)
  | .bot | .top | .fvar _ | .bvar _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .neg φ => let ih := noQuant_to_hasStep_base φ; ⟨ih.2, ih.1⟩
  | .and φ ψ | .or φ ψ =>
      let ih1 := noQuant_to_hasStep_base φ; let ih2 := noQuant_to_hasStep_base ψ
      ⟨andBool ih1.1 ih2.1, andBool ih1.2 ih2.2⟩
  | .imp φ ψ =>
      let ih1 := noQuant_to_hasStep_base φ; let ih2 := noQuant_to_hasStep_base ψ
      ⟨andBool ih1.2 ih2.1, andBool ih1.1 ih2.2⟩
  | .ex _ | .all _ => ⟨Bool.noConfusion, Bool.noConfusion⟩

private theorem hasRank_step_aux :
    ∀ (i : Nat) (φ : QForm),
      (hasSigmaRank i φ = true → hasSigmaRank (i + 1) φ = true) ∧
      (hasPiRank i φ = true → hasPiRank (i + 1) φ = true)
  | 0, φ => noQuant_to_hasStep_base φ
  | i + 1, φ =>
      hasStep_mono _ _ _ _
        (fun ψ => (hasRank_step_aux i ψ).1)
        (fun ψ => (hasRank_step_aux i ψ).2) φ

/-- Rank monotonicity for `IsSigmaQ` when `i ≤ j`. -/
theorem isSigmaQ_mono {i j : Nat} (hij : i ≤ j) (φ : QForm) :
    IsSigmaQ i φ = true → IsSigmaQ j φ = true := by
  induction hij with
  | refl => exact id
  | step _ ih =>
      intro h
      have h1 := ih h
      simp only [IsSigmaQ, Bool.and_eq_true] at h1 ⊢
      exact ⟨(hasRank_step_aux _ φ).1 h1.1, h1.2⟩

/-- Rank monotonicity for `IsPiQ` when `i ≤ j`. -/
theorem isPiQ_mono {i j : Nat} (hij : i ≤ j) (φ : QForm) :
    IsPiQ i φ = true → IsPiQ j φ = true := by
  induction hij with
  | refl => exact id
  | step _ ih =>
      intro h
      have h1 := ih h
      simp only [IsPiQ, Bool.and_eq_true] at h1 ⊢
      exact ⟨(hasRank_step_aux _ φ).2 h1.1, h1.2⟩

private theorem hasPi_to_hasSigma_succ :
    ∀ (i : Nat) (φ : QForm),
      (hasPiRank i φ = true → hasSigmaRank (i + 1) φ = true) ∧
      (hasSigmaRank i φ = true → hasPiRank (i + 1) φ = true)
  | 0, φ => ⟨(hasRank_step_aux 0 φ).1, (hasRank_step_aux 0 φ).2⟩
  | _ + 1, .bot | _ + 1, .top | _ + 1, .fvar _ | _ + 1, .bvar _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | i + 1, .neg φ =>
      let ih := hasPi_to_hasSigma_succ (i + 1) φ; ⟨ih.2, ih.1⟩
  | i + 1, .and φ ψ | i + 1, .or φ ψ =>
      let ih1 := hasPi_to_hasSigma_succ (i + 1) φ; let ih2 := hasPi_to_hasSigma_succ (i + 1) ψ
      ⟨andBool ih1.1 ih2.1, andBool ih1.2 ih2.2⟩
  | i + 1, .imp φ ψ =>
      let ih1 := hasPi_to_hasSigma_succ (i + 1) φ; let ih2 := hasPi_to_hasSigma_succ (i + 1) ψ
      ⟨andBool ih1.2 ih2.1, andBool ih1.1 ih2.2⟩
  | i + 1, .ex body =>
      ⟨fun h => (hasRank_step_aux (i + 1) (.ex body)).1 ((hasRank_step_aux i (.ex body)).1 h), id⟩
  | i + 1, .all body =>
      ⟨id, fun h => (hasRank_step_aux (i + 1) (.all body)).2 ((hasRank_step_aux i (.all body)).2 h)⟩

/-- Every `Π^q_i` formula belongs to `Σ^q_{i+1}`. -/
theorem isPiQ_to_isSigmaQ_succ {i : Nat} (φ : QForm) :
    IsPiQ i φ = true → IsSigmaQ (i + 1) φ = true := by
  simp only [IsPiQ, IsSigmaQ, Bool.and_eq_true]
  intro h; exact ⟨(hasPi_to_hasSigma_succ i φ).1 h.1, h.2⟩

/-- Every `Σ^q_i` formula belongs to `Π^q_{i+1}`. -/
theorem isSigmaQ_to_isPiQ_succ {i : Nat} (φ : QForm) :
    IsSigmaQ i φ = true → IsPiQ (i + 1) φ = true := by
  simp only [IsPiQ, IsSigmaQ, Bool.and_eq_true]
  intro h; exact ⟨(hasPi_to_hasSigma_succ i φ).2 h.1, h.2⟩

/-- Negation dualizes `Σ^q_i` and `Π^q_i`. -/
@[simp] theorem isSigmaQ_neg (i : Nat) (φ : QForm) : IsSigmaQ i (.neg φ) = IsPiQ i φ := by
  cases i <;> rfl

/-- Negation dualizes `Π^q_i` and `Σ^q_i`. -/
@[simp] theorem isPiQ_neg (i : Nat) (φ : QForm) : IsPiQ i (.neg φ) = IsSigmaQ i φ := by
  cases i <;> rfl

/-- Every quantifier-free formula belongs to `Σ^q_i` for all `i`. -/
theorem isSigmaQ_of_isQFree (i : Nat) {φ : QForm} (h : IsQFree φ = true) :
    IsSigmaQ i φ = true :=
  isSigmaQ_mono (Nat.zero_le i) φ h

/-- Every quantifier-free formula belongs to `Π^q_i` for all `i`. -/
theorem isPiQ_of_isQFree (i : Nat) {φ : QForm} (h : IsQFree φ = true) :
    IsPiQ i φ = true :=
  isPiQ_mono (Nat.zero_le i) φ h

/-- `IsSigmaQ (i + 1)` closure under conjunction. -/
theorem isSigmaQ_and_succ {i : Nat} {φ ψ : QForm}
    (h1 : IsSigmaQ (i + 1) φ = true) (h2 : IsSigmaQ (i + 1) ψ = true) :
    IsSigmaQ (i + 1) (.and φ ψ) = true := by
  simp only [IsSigmaQ, hasSigmaRank, hasRankPair, hasSigmaStep, lcQ, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `IsSigmaQ (i + 1)` closure under disjunction. -/
theorem isSigmaQ_or_succ {i : Nat} {φ ψ : QForm}
    (h1 : IsSigmaQ (i + 1) φ = true) (h2 : IsSigmaQ (i + 1) ψ = true) :
    IsSigmaQ (i + 1) (.or φ ψ) = true := by
  simp only [IsSigmaQ, hasSigmaRank, hasRankPair, hasSigmaStep, lcQ, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `IsSigmaQ (i + 1)` closure under implication `Π^q_{i+1} → Σ^q_{i+1}`. -/
theorem isSigmaQ_imp_succ {i : Nat} {φ ψ : QForm}
    (h1 : IsPiQ (i + 1) φ = true) (h2 : IsSigmaQ (i + 1) ψ = true) :
    IsSigmaQ (i + 1) (.imp φ ψ) = true := by
  simp only [IsSigmaQ, IsPiQ, hasSigmaRank, hasPiRank, hasRankPair,
    hasSigmaStep, lcQ, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `IsPiQ (i + 1)` closure under implication `Σ^q_{i+1} → Π^q_{i+1}`. -/
theorem isPiQ_imp_succ {i : Nat} {φ ψ : QForm}
    (h1 : IsSigmaQ (i + 1) φ = true) (h2 : IsPiQ (i + 1) ψ = true) :
    IsPiQ (i + 1) (.imp φ ψ) = true := by
  simp only [IsSigmaQ, IsPiQ, hasSigmaRank, hasPiRank, hasRankPair,
    hasPiStep, lcQ, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- Capture-free opening of de Bruijn index `k` with a formula `B`. -/
def openQ (k : Nat) (B : QForm) : QForm → QForm
  | .bot => .bot
  | .top => .top
  | .fvar v => .fvar v
  | .bvar m => if m = k then B else .bvar m
  | .neg φ => .neg (openQ k B φ)
  | .and φ ψ => .and (openQ k B φ) (openQ k B ψ)
  | .or φ ψ => .or (openQ k B φ) (openQ k B ψ)
  | .imp φ ψ => .imp (openQ k B φ) (openQ k B ψ)
  | .ex body => .ex (openQ (k + 1) B body)
  | .all body => .all (openQ (k + 1) B body)

/-- Opening a locally closed formula (`lcQ d φ = true`) at index `k ≥ d` is the identity. -/
theorem openQ_id_of_lcQ {d k : Nat} (hk : d ≤ k) (B : QForm) :
    ∀ φ : QForm, lcQ d φ = true → openQ k B φ = φ
  | .bot, _ | .top, _ | .fvar _, _ => rfl
  | .bvar m, h => by
      have hm : m < d := of_decide_eq_true h
      have hne : m ≠ k := by omega
      simp [openQ, hne]
  | .neg φ, h => congrArg QForm.neg (openQ_id_of_lcQ hk B φ h)
  | .and φ ψ, h => let ⟨h1, h2⟩ := andMp h
      congrArg₂ QForm.and (openQ_id_of_lcQ hk B φ h1) (openQ_id_of_lcQ hk B ψ h2)
  | .or φ ψ, h => let ⟨h1, h2⟩ := andMp h
      congrArg₂ QForm.or (openQ_id_of_lcQ hk B φ h1) (openQ_id_of_lcQ hk B ψ h2)
  | .imp φ ψ, h => let ⟨h1, h2⟩ := andMp h
      congrArg₂ QForm.imp (openQ_id_of_lcQ hk B φ h1) (openQ_id_of_lcQ hk B ψ h2)
  | .ex body, h => congrArg QForm.ex (openQ_id_of_lcQ (Nat.succ_le_succ hk) B body h)
  | .all body, h => congrArg QForm.all (openQ_id_of_lcQ (Nat.succ_le_succ hk) B body h)

/-- Local closure preservation under `openQ`: if `lcQ (d + 1) φ` and `lcQ 0 B`, then `lcQ d (openQ d B φ)`. -/
theorem lcQ_openQ {B : QForm} (hB : lcQ 0 B = true) :
    ∀ (d : Nat) (φ : QForm), lcQ (d + 1) φ = true → lcQ d (openQ d B φ) = true
  | _, .bot, _ | _, .top, _ | _, .fvar _, _ => rfl
  | d, .bvar m, h => by
      have hm : m < d + 1 := of_decide_eq_true h; dsimp only [openQ]; split
      · exact lcQ_mono (Nat.zero_le d) B hB
      · next hne => exact decide_eq_true (by omega)
  | d, .neg φ, h => lcQ_openQ hB d φ h
  | d, .and φ ψ, h | d, .or φ ψ, h | d, .imp φ ψ, h =>
      let ⟨h1, h2⟩ := andMp h; andMpr ⟨lcQ_openQ hB d φ h1, lcQ_openQ hB d ψ h2⟩
  | d, .ex body, h | d, .all body, h => lcQ_openQ hB (d + 1) body h

/-- Opening preserves quantifier-free formulas when `B` is quantifier-free. -/
theorem noQuant_openQ {B : QForm} (hB : noQuant B = true) :
    ∀ (k : Nat) (φ : QForm), noQuant φ = true → noQuant (openQ k B φ) = true
  | _, .bot, _ | _, .top, _ | _, .fvar _, _ => rfl
  | k, .bvar _, _ => by dsimp only [openQ]; split <;> [exact hB; rfl]
  | k, .neg φ, h => noQuant_openQ hB k φ h
  | k, .and φ ψ, h | k, .or φ ψ, h | k, .imp φ ψ, h =>
      let ⟨h1, h2⟩ := andMp h; andMpr ⟨noQuant_openQ hB k φ h1, noQuant_openQ hB k ψ h2⟩
  | _, .ex _, h | _, .all _, h => Bool.noConfusion h

private theorem hasRank_of_noQuant (i : Nat) {B : QForm} (hB : noQuant B = true) :
    hasSigmaRank i B = true ∧ hasPiRank i B = true := by
  induction i with
  | zero => exact ⟨hB, hB⟩
  | succ _ ih => exact ⟨(hasRank_step_aux _ B).1 ih.1, (hasRank_step_aux _ B).2 ih.2⟩

/-- Opening preserves syntactic `hasSigmaRank` / `hasPiRank` when `noQuant B = true`. -/
theorem hasRank_openQ {B : QForm} (hB : noQuant B = true) :
    ∀ (i k : Nat) (φ : QForm),
      (hasSigmaRank i φ = true → hasSigmaRank i (openQ k B φ) = true) ∧
      (hasPiRank i φ = true → hasPiRank i (openQ k B φ) = true) := by
  intro i; induction i with
  | zero => intro k φ; exact ⟨noQuant_openQ hB k φ, noQuant_openQ hB k φ⟩
  | succ i ih =>
      intro k φ; induction φ generalizing k with
      | bot | top | fvar _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | bvar _ =>
          dsimp only [openQ]; split
          · exact ⟨fun _ => (hasRank_of_noQuant (i + 1) hB).1, fun _ => (hasRank_of_noQuant (i + 1) hB).2⟩
          · exact ⟨fun _ => rfl, fun _ => rfl⟩
      | neg _ h => exact ⟨(h k).2, (h k).1⟩
      | and _ _ h1 h2 | or _ _ h1 h2 => exact ⟨andBool (h1 k).1 (h2 k).1, andBool (h1 k).2 (h2 k).2⟩
      | imp _ _ h1 h2 => exact ⟨andBool (h1 k).2 (h2 k).1, andBool (h1 k).1 (h2 k).2⟩
      | ex body h => exact ⟨(h (k + 1)).1, (ih k (.ex body)).1⟩
      | all body h => exact ⟨(ih k (.all body)).2, (h (k + 1)).2⟩

/-- Opening `.ex body` or `.all body` with `B : IsQFree` preserves `IsSigmaQ i` and `IsPiQ i`. -/
theorem isSigmaQ_openQ_ex {i : Nat} {A B : QForm} (hA : IsSigmaQ i (.ex A) = true)
    (hB : IsQFree B = true) : IsSigmaQ i (openQ 0 B A) = true := by
  cases i with
  | zero => exact Bool.noConfusion hA
  | succ i' =>
      simp only [IsSigmaQ, hasSigmaRank, hasRankPair, hasSigmaStep, lcQ, Bool.and_eq_true] at hA ⊢
      simp only [IsQFree, Bool.and_eq_true] at hB
      exact ⟨(hasRank_openQ hB.1 (i' + 1) 0 A).1 hA.1, lcQ_openQ hB.2 0 A hA.2⟩

/-- Opening `.all body` with `B : IsQFree` preserves `IsPiQ i`. -/
theorem isPiQ_openQ_all {i : Nat} {A B : QForm} (hA : IsPiQ i (.all A) = true)
    (hB : IsQFree B = true) : IsPiQ i (openQ 0 B A) = true := by
  cases i with
  | zero => exact Bool.noConfusion hA
  | succ i' =>
      simp only [IsPiQ, hasPiRank, hasRankPair, hasPiStep, lcQ, Bool.and_eq_true] at hA ⊢
      simp only [IsQFree, Bool.and_eq_true] at hB
      exact ⟨(hasRank_openQ hB.1 (i' + 1) 0 A).2 hA.1, lcQ_openQ hB.2 0 A hA.2⟩

/-- Semantic evaluation of `openQ` when `B` is locally closed and `φ` has bound variables `< β.length + 1`. -/
theorem evalQ_openQ {B : QForm} (hB : lcQ 0 B = true) :
    ∀ (φ : QForm) (β : List Bool) (ρ : Nat → Bool),
      lcQ (β.length + 1) φ = true →
      evalQ β ρ (openQ β.length B φ) = evalQ (β ++ [qEval ρ B]) ρ φ
  | .bot, _, _, _ => rfl
  | .top, _, _, _ => rfl
  | .fvar _, _, _, _ => rfl
  | .bvar m, β, ρ, h => by
      have hm : m < β.length + 1 := of_decide_eq_true h
      dsimp only [openQ]
      by_cases heq : m = β.length
      · subst heq
        simp only [↓reduceIte, evalQ, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero,
          Option.getD_some]
        exact evalQ_eq_qEval_of_lcQ hB β ρ
      · have hlt : m < β.length := by omega
        simp only [heq, ↓reduceIte, evalQ, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hlt]
  | .neg φ, β, ρ, h => congrArg Bool.not (evalQ_openQ hB φ β ρ h)
  | .and φ ψ, β, ρ, h => let ⟨h1, h2⟩ := andMp h
      congrArg₂ Bool.and (evalQ_openQ hB φ β ρ h1) (evalQ_openQ hB ψ β ρ h2)
  | .or φ ψ, β, ρ, h => let ⟨h1, h2⟩ := andMp h
      congrArg₂ Bool.or (evalQ_openQ hB φ β ρ h1) (evalQ_openQ hB ψ β ρ h2)
  | .imp φ ψ, β, ρ, h => let ⟨h1, h2⟩ := andMp h
      congrArg₂ (fun a b => !a || b) (evalQ_openQ hB φ β ρ h1) (evalQ_openQ hB ψ β ρ h2)
  | .ex body, β, ρ, h =>
      congrArg₂ Bool.or (evalQ_openQ hB body (false :: β) ρ h) (evalQ_openQ hB body (true :: β) ρ h)
  | .all body, β, ρ, h =>
      congrArg₂ Bool.and (evalQ_openQ hB body (false :: β) ρ h) (evalQ_openQ hB body (true :: β) ρ h)

/-- Top-level evaluation of `openQ 0 B φ`. -/
theorem qEval_openQ {B φ : QForm} (hB : lcQ 0 B = true) (hφ : lcQ 1 φ = true) (ρ : Nat → Bool) :
    qEval ρ (openQ 0 B φ) = evalQ [qEval ρ B] ρ φ :=
  evalQ_openQ hB φ [] ρ hφ

/-- Size bound for `openQ k B φ`. -/
theorem qSize_openQ_le (k : Nat) (B : QForm) :
    ∀ φ : QForm, qSize (openQ k B φ) ≤ qSize φ * qSize B
  | .bot | .top | .fvar _ => by simp only [openQ, qSize, Nat.one_mul]; exact qSize_pos B
  | .bvar _ => by
      dsimp only [openQ]; split
      · simp only [qSize, Nat.one_mul]; exact Nat.le_refl _
      · simp only [qSize, Nat.one_mul]; exact qSize_pos B
  | .neg φ => by
      have ih := qSize_openQ_le k B φ; have hB := qSize_pos B
      simp only [openQ, qSize, Nat.add_mul, Nat.one_mul]; omega
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have ih1 := qSize_openQ_le k B φ; have ih2 := qSize_openQ_le k B ψ; have hB := qSize_pos B
      simp only [openQ, qSize, Nat.add_mul, Nat.one_mul]; omega
  | .ex body | .all body => by
      have ih := qSize_openQ_le (k + 1) B body; have hB := qSize_pos B
      simp only [openQ, qSize, Nat.add_mul, Nat.one_mul]; omega

/-- Check whether free variable `q` occurs in `φ`. -/
def usesVarQ (q : Nat) : QForm → Bool
  | .bot | .top | .bvar _ => false
  | .fvar v => decide (v = q)
  | .neg φ | .ex φ | .all φ => usesVarQ q φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => usesVarQ q φ || usesVarQ q ψ

/-- Check whether free variable `q` is fresh for sequent `(Γ, Δ)` and principal body `A`. -/
def freshForSeq (q : Nat) (Γ Δ : List QForm) (A : QForm) : Bool :=
  !(Γ.any (usesVarQ q)) && !(Δ.any (usesVarQ q)) && !(usesVarQ q A)

/-- Updating an unused variable `q` in `ρ` leaves `evalQ β ρ φ` unchanged. -/
theorem evalQ_update_of_not_usesVarQ (q : Nat) (b : Bool) :
    ∀ (φ : QForm) (β : List Bool) (ρ : Nat → Bool),
      usesVarQ q φ = false → evalQ β (updateEnv ρ q b) φ = evalQ β ρ φ
  | .bot, _, _, _ => rfl
  | .top, _, _, _ => rfl
  | .bvar _, _, _, _ => rfl
  | .fvar v, _, ρ, h => by
      have hne : v ≠ q := by
        simpa [usesVarQ, decide_eq_false_iff_not] using h
      exact updateEnv_ne ρ hne b
  | .neg φ, β, ρ, h => congrArg Bool.not (evalQ_update_of_not_usesVarQ q b φ β ρ h)
  | .and φ ψ, β, ρ, h =>
      let ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      congrArg₂ Bool.and (evalQ_update_of_not_usesVarQ q b φ β ρ h1)
        (evalQ_update_of_not_usesVarQ q b ψ β ρ h2)
  | .or φ ψ, β, ρ, h =>
      let ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      congrArg₂ Bool.or (evalQ_update_of_not_usesVarQ q b φ β ρ h1)
        (evalQ_update_of_not_usesVarQ q b ψ β ρ h2)
  | .imp φ ψ, β, ρ, h =>
      let ⟨h1, h2⟩ := Bool.or_eq_false_iff.mp h
      congrArg₂ (fun a c => !a || c) (evalQ_update_of_not_usesVarQ q b φ β ρ h1)
        (evalQ_update_of_not_usesVarQ q b ψ β ρ h2)
  | .ex body, β, ρ, h =>
      congrArg₂ Bool.or (evalQ_update_of_not_usesVarQ q b body (false :: β) ρ h)
        (evalQ_update_of_not_usesVarQ q b body (true :: β) ρ h)
  | .all body, β, ρ, h =>
      congrArg₂ Bool.and (evalQ_update_of_not_usesVarQ q b body (false :: β) ρ h)
        (evalQ_update_of_not_usesVarQ q b body (true :: β) ρ h)

/-- Capture-free simultaneous free-variable substitution `σ : Nat → QForm` (for locally closed `σ`). -/
def substFVar (σ : Nat → QForm) : QForm → QForm
  | .bot => .bot
  | .top => .top
  | .fvar v => σ v
  | .bvar k => .bvar k
  | .neg φ => .neg (substFVar σ φ)
  | .and φ ψ => .and (substFVar σ φ) (substFVar σ ψ)
  | .or φ ψ => .or (substFVar σ φ) (substFVar σ ψ)
  | .imp φ ψ => .imp (substFVar σ φ) (substFVar σ ψ)
  | .ex body => .ex (substFVar σ body)
  | .all body => .all (substFVar σ body)

/-- Single free-variable substitution `[v := B]` on `QForm`. -/
def substOneFVar (v : Nat) (B : QForm) : QForm → QForm :=
  substFVar (fun u => if u = v then B else .fvar u)

/-- Semantic soundness of `substFVar` when every image `σ v` is locally closed (`lcQ 0 (σ v) = true`). -/
theorem evalQ_substFVar (σ : Nat → QForm) (hσ : ∀ v, lcQ 0 (σ v) = true) :
    ∀ (φ : QForm) (β : List Bool) (ρ : Nat → Bool),
      evalQ β ρ (substFVar σ φ) = evalQ β (fun v => qEval ρ (σ v)) φ
  | .bot, _, _ => rfl
  | .top, _, _ => rfl
  | .bvar _, _, _ => rfl
  | .fvar v, β, ρ => evalQ_eq_qEval_of_lcQ (hσ v) β ρ
  | .neg φ, β, ρ => congrArg Bool.not (evalQ_substFVar σ hσ φ β ρ)
  | .and φ ψ, β, ρ =>
      congrArg₂ Bool.and (evalQ_substFVar σ hσ φ β ρ) (evalQ_substFVar σ hσ ψ β ρ)
  | .or φ ψ, β, ρ =>
      congrArg₂ Bool.or (evalQ_substFVar σ hσ φ β ρ) (evalQ_substFVar σ hσ ψ β ρ)
  | .imp φ ψ, β, ρ =>
      congrArg₂ (fun a b => !a || b) (evalQ_substFVar σ hσ φ β ρ) (evalQ_substFVar σ hσ ψ β ρ)
  | .ex body, β, ρ =>
      congrArg₂ Bool.or (evalQ_substFVar σ hσ body (false :: β) ρ)
        (evalQ_substFVar σ hσ body (true :: β) ρ)
  | .all body, β, ρ =>
      congrArg₂ Bool.and (evalQ_substFVar σ hσ body (false :: β) ρ)
        (evalQ_substFVar σ hσ body (true :: β) ρ)

/-- Top-level semantic evaluation of `substFVar`. -/
theorem qEval_subst (σ : Nat → QForm) (hσ : ∀ v, lcQ 0 (σ v) = true)
    (φ : QForm) (ρ : Nat → Bool) :
    qEval ρ (substFVar σ φ) = qEval (fun v => qEval ρ (σ v)) φ :=
  evalQ_substFVar σ hσ φ [] ρ

/-- Size bound for `substFVar` when all substituted formulas have size `≤ M` (`1 ≤ M`). -/
theorem qSize_subst_le (σ : Nat → QForm) (M : Nat) (hM : 1 ≤ M)
    (hσ : ∀ v, qSize (σ v) ≤ M) :
    ∀ φ : QForm, qSize (substFVar σ φ) ≤ qSize φ * M
  | .bot | .top | .bvar _ => by simp only [substFVar, qSize, Nat.one_mul]; exact hM
  | .fvar v => by simpa only [substFVar, qSize, Nat.one_mul] using hσ v
  | .neg φ | .ex φ | .all φ => by
      have ih := qSize_subst_le σ M hM hσ φ
      simp only [substFVar, qSize, Nat.add_mul, Nat.one_mul]; omega
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have ih1 := qSize_subst_le σ M hM hσ φ; have ih2 := qSize_subst_le σ M hM hσ ψ
      simp only [substFVar, qSize, Nat.add_mul, Nat.one_mul]; omega

/-- Size bound for single-variable substitution `substOneFVar`. -/
theorem qSize_substOne_le (v : Nat) (B φ : QForm) :
    qSize (substOneFVar v B φ) ≤ qSize φ * qSize B :=
  qSize_subst_le _ (qSize B) (qSize_pos B) (fun u => by
    by_cases h : u = v
    · simp only [h, ↓reduceIte]; exact Nat.le_refl _
    · simp only [h, ↓reduceIte, qSize]; exact qSize_pos B) φ

/-- Free-variable renaming `r : Nat → Nat` on `QForm`. -/
def renameFVar (r : Nat → Nat) : QForm → QForm :=
  substFVar (fun v => .fvar (r v))

/-- Renaming preserves `qSize` identically. -/
theorem qSize_renameFVar (r : Nat → Nat) : ∀ φ : QForm, qSize (renameFVar r φ) = qSize φ
  | .bot | .top | .fvar _ | .bvar _ => rfl
  | .neg φ | .ex φ | .all φ => congrArg (· + 1) (qSize_renameFVar r φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have ih1 := qSize_renameFVar r φ
      have ih2 := qSize_renameFVar r ψ
      dsimp only [renameFVar] at ih1 ih2 ⊢
      simp only [substFVar, qSize]; omega

/-- Renaming preserves `noQuant`, `lcQ`, `hasSigmaRank`, and `hasPiRank`. -/
theorem renameFVar_preserves_lcQ (r : Nat → Nat) :
    ∀ (d : Nat) (φ : QForm), lcQ d (renameFVar r φ) = lcQ d φ
  | _, .bot | _, .top | _, .fvar _ | _, .bvar _ => rfl
  | d, .neg φ => renameFVar_preserves_lcQ r d φ
  | d, .and φ ψ | d, .or φ ψ | d, .imp φ ψ =>
      congrArg₂ Bool.and (renameFVar_preserves_lcQ r d φ) (renameFVar_preserves_lcQ r d ψ)
  | d, .ex body | d, .all body => renameFVar_preserves_lcQ r (d + 1) body

/-- Semantic evaluation of `renameFVar`. -/
theorem qEval_renameFVar (r : Nat → Nat) (φ : QForm) (ρ : Nat → Bool) :
    qEval ρ (renameFVar r φ) = qEval (fun v => ρ (r v)) φ :=
  qEval_subst _ (fun _ => rfl) φ ρ

/-! ## Section 2: Gentzen Quantified Propositional Sequent Calculi (`G_i^*`, `G_i`, `G`) -/

/-- Semantic validity of a sequent `Γ ⊢ Δ` under assignment `ρ`: if all `γ ∈ Γ` evaluate to
`true`, some `δ ∈ Δ` evaluates to `true`. -/
def SeqValidAt (ρ : Nat → Bool) (Γ Δ : List QForm) : Prop :=
  (∀ γ ∈ Γ, qEval ρ γ = true) → ∃ δ ∈ Δ, qEval ρ δ = true

/-- Universal semantic validity of a sequent `Γ ⊢ Δ`. -/
def SeqValid (Γ Δ : List QForm) : Prop :=
  ∀ ρ : Nat → Bool, SeqValidAt ρ Γ Δ

/-- Tree-like Gentzen quantified propositional calculus `G_i^*` (`GStarProof i Γ Δ`) with
quantifier-free witnesses on `∃R`/`∀L`, fresh eigenvariables on `∃L`/`∀R`, and `Σ^q_i`-Cut. -/
inductive GStarProof (i : Nat) : List QForm → List QForm → Type
  | ax {Γ Δ : List QForm} (A : QForm) (hL : A ∈ Γ) (hR : A ∈ Δ) : GStarProof i Γ Δ
  | botL {Γ Δ : List QForm} (h : QForm.bot ∈ Γ) : GStarProof i Γ Δ
  | topR {Γ Δ : List QForm} (h : QForm.top ∈ Δ) : GStarProof i Γ Δ
  | weakenL {Γ Δ : List QForm} (A : QForm) (d : GStarProof i Γ Δ) : GStarProof i (A :: Γ) Δ
  | weakenR {Γ Δ : List QForm} (A : QForm) (d : GStarProof i Γ Δ) : GStarProof i Γ (A :: Δ)
  | contractL {Γ Δ : List QForm} (A : QForm) (d : GStarProof i (A :: A :: Γ) Δ) :
      GStarProof i (A :: Γ) Δ
  | contractR {Γ Δ : List QForm} (A : QForm) (d : GStarProof i Γ (A :: A :: Δ)) :
      GStarProof i Γ (A :: Δ)
  | exchangeL {Γ₁ Γ₂ Δ : List QForm} (A B : QForm)
      (d : GStarProof i (Γ₁ ++ A :: B :: Γ₂) Δ) : GStarProof i (Γ₁ ++ B :: A :: Γ₂) Δ
  | exchangeR {Γ Δ₁ Δ₂ : List QForm} (A B : QForm)
      (d : GStarProof i Γ (Δ₁ ++ A :: B :: Δ₂)) : GStarProof i Γ (Δ₁ ++ B :: A :: Δ₂)
  | negL {Γ Δ : List QForm} (A : QForm) (d : GStarProof i Γ (A :: Δ)) :
      GStarProof i (.neg A :: Γ) Δ
  | negR {Γ Δ : List QForm} (A : QForm) (d : GStarProof i (A :: Γ) Δ) :
      GStarProof i Γ (.neg A :: Δ)
  | andL {Γ Δ : List QForm} (A B : QForm) (d : GStarProof i (A :: B :: Γ) Δ) :
      GStarProof i (.and A B :: Γ) Δ
  | andR {Γ Δ : List QForm} (A B : QForm)
      (d₁ : GStarProof i Γ (A :: Δ)) (d₂ : GStarProof i Γ (B :: Δ)) :
      GStarProof i Γ (.and A B :: Δ)
  | orL {Γ Δ : List QForm} (A B : QForm)
      (d₁ : GStarProof i (A :: Γ) Δ) (d₂ : GStarProof i (B :: Γ) Δ) :
      GStarProof i (.or A B :: Γ) Δ
  | orR {Γ Δ : List QForm} (A B : QForm) (d : GStarProof i Γ (A :: B :: Δ)) :
      GStarProof i Γ (.or A B :: Δ)
  | impL {Γ Δ : List QForm} (A B : QForm)
      (d₁ : GStarProof i Γ (A :: Δ)) (d₂ : GStarProof i (B :: Γ) Δ) :
      GStarProof i (.imp A B :: Γ) Δ
  | impR {Γ Δ : List QForm} (A B : QForm) (d : GStarProof i (A :: Γ) (B :: Δ)) :
      GStarProof i Γ (.imp A B :: Δ)
  | exR {Γ Δ : List QForm} (A B : QForm) (hB : IsQFree B = true)
      (d : GStarProof i Γ (openQ 0 B A :: Δ)) : GStarProof i Γ (.ex A :: Δ)
  | exL {Γ Δ : List QForm} (A : QForm) (q : Nat)
      (hFresh : freshForSeq q Γ Δ A = true)
      (d : GStarProof i (openQ 0 (.fvar q) A :: Γ) Δ) : GStarProof i (.ex A :: Γ) Δ
  | allL {Γ Δ : List QForm} (A B : QForm) (hB : IsQFree B = true)
      (d : GStarProof i (openQ 0 B A :: Γ) Δ) : GStarProof i (.all A :: Γ) Δ
  | allR {Γ Δ : List QForm} (A : QForm) (q : Nat)
      (hFresh : freshForSeq q Γ Δ A = true)
      (d : GStarProof i Γ (openQ 0 (.fvar q) A :: Δ)) : GStarProof i Γ (.all A :: Δ)
  | cut {Γ Δ : List QForm} (A : QForm) (hSig : IsSigmaQ i A = true)
      (d₁ : GStarProof i Γ (A :: Δ)) (d₂ : GStarProof i (A :: Γ) Δ) : GStarProof i Γ Δ

/-- Number of sequent nodes in a tree-like `GStarProof`. -/
def gStarStepCount {i : Nat} : ∀ {Γ Δ : List QForm}, GStarProof i Γ Δ → Nat
  | _, _, .ax _ _ _ => 1
  | _, _, .botL _ => 1
  | _, _, .topR _ => 1
  | _, _, .weakenL _ d => gStarStepCount d + 1
  | _, _, .weakenR _ d => gStarStepCount d + 1
  | _, _, .contractL _ d => gStarStepCount d + 1
  | _, _, .contractR _ d => gStarStepCount d + 1
  | _, _, .exchangeL _ _ d => gStarStepCount d + 1
  | _, _, .exchangeR _ _ d => gStarStepCount d + 1
  | _, _, .negL _ d => gStarStepCount d + 1
  | _, _, .negR _ d => gStarStepCount d + 1
  | _, _, .andL _ _ d => gStarStepCount d + 1
  | _, _, .andR _ _ d₁ d₂ => gStarStepCount d₁ + gStarStepCount d₂ + 1
  | _, _, .orL _ _ d₁ d₂ => gStarStepCount d₁ + gStarStepCount d₂ + 1
  | _, _, .orR _ _ d => gStarStepCount d + 1
  | _, _, .impL _ _ d₁ d₂ => gStarStepCount d₁ + gStarStepCount d₂ + 1
  | _, _, .impR _ _ d => gStarStepCount d + 1
  | _, _, .exR _ _ _ d => gStarStepCount d + 1
  | _, _, .exL _ _ _ d => gStarStepCount d + 1
  | _, _, .allL _ _ _ d => gStarStepCount d + 1
  | _, _, .allR _ _ _ d => gStarStepCount d + 1
  | _, _, .cut _ _ d₁ d₂ => gStarStepCount d₁ + gStarStepCount d₂ + 1

/-- Total syntactic proof size of a tree-like `GStarProof`, summing `seqSize` over all nodes. -/
def gStarSize {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ) : Nat :=
  seqSize Γ Δ + match d with
  | .ax _ _ _ => 0
  | .botL _ => 0
  | .topR _ => 0
  | .weakenL _ d => gStarSize d
  | .weakenR _ d => gStarSize d
  | .contractL _ d => gStarSize d
  | .contractR _ d => gStarSize d
  | .exchangeL _ _ d => gStarSize d
  | .exchangeR _ _ d => gStarSize d
  | .negL _ d => gStarSize d
  | .negR _ d => gStarSize d
  | .andL _ _ d => gStarSize d
  | .andR _ _ d₁ d₂ => gStarSize d₁ + gStarSize d₂
  | .orL _ _ d₁ d₂ => gStarSize d₁ + gStarSize d₂
  | .orR _ _ d => gStarSize d
  | .impL _ _ d₁ d₂ => gStarSize d₁ + gStarSize d₂
  | .impR _ _ d => gStarSize d
  | .exR _ _ _ d => gStarSize d
  | .exL _ _ _ d => gStarSize d
  | .allL _ _ _ d => gStarSize d
  | .allR _ _ _ d => gStarSize d
  | .cut _ _ d₁ d₂ => gStarSize d₁ + gStarSize d₂

/-- Every `GStarProof` has positive `gStarStepCount`. -/
theorem gStarStepCount_pos {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ) :
    1 ≤ gStarStepCount d := by
  cases d <;> first | exact Nat.le_refl 1 | exact Nat.le_add_left 1 _

/-- `gStarSize d` always bounds `seqSize Γ Δ` and `gStarStepCount d`. -/
theorem gStarSize_ge_seqSize {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ) :
    seqSize Γ Δ ≤ gStarSize d ∧ gStarStepCount d ≤ gStarSize d := by
  induction d with
  | ax _ _ _ | botL _ | topR _ =>
      refine ⟨Nat.le_add_right _ _, ?_⟩
      change 1 ≤ seqSize _ _ + 0; simp only [seqSize]; omega
  | weakenL _ _ ih | weakenR _ _ ih | contractL _ _ ih | contractR _ _ ih
  | exchangeL _ _ _ ih | exchangeR _ _ _ ih | negL _ _ ih | negR _ _ ih
  | andL _ _ _ ih | orR _ _ _ ih | impR _ _ _ ih
  | exR _ _ _ _ ih | exL _ _ _ _ ih | allL _ _ _ _ ih | allR _ _ _ _ ih =>
      refine ⟨Nat.le_add_right _ _, ?_⟩
      change _ + 1 ≤ seqSize _ _ + _; simp only [seqSize] at ih ⊢; omega
  | andR _ _ _ _ ih₁ ih₂ | orL _ _ _ _ ih₁ ih₂ | impL _ _ _ _ ih₁ ih₂
  | cut _ _ _ _ ih₁ ih₂ =>
      refine ⟨Nat.le_add_right _ _, ?_⟩
      change _ + _ + 1 ≤ seqSize _ _ + (_ + _); simp only [seqSize] at ih₁ ih₂ ⊢; omega

/-- Rank monotonicity for `GStarProof`: embeds `G_i^*` into `G_j^*` for `i ≤ j` with identical size. -/
def gStarMonoRank {i j : Nat} (hij : i ≤ j) :
    ∀ {Γ Δ : List QForm}, GStarProof i Γ Δ → GStarProof j Γ Δ
  | _, _, .ax A hL hR => .ax A hL hR
  | _, _, .botL h => .botL h
  | _, _, .topR h => .topR h
  | _, _, .weakenL A d => .weakenL A (gStarMonoRank hij d)
  | _, _, .weakenR A d => .weakenR A (gStarMonoRank hij d)
  | _, _, .contractL A d => .contractL A (gStarMonoRank hij d)
  | _, _, .contractR A d => .contractR A (gStarMonoRank hij d)
  | _, _, .exchangeL A B d => .exchangeL A B (gStarMonoRank hij d)
  | _, _, .exchangeR A B d => .exchangeR A B (gStarMonoRank hij d)
  | _, _, .negL A d => .negL A (gStarMonoRank hij d)
  | _, _, .negR A d => .negR A (gStarMonoRank hij d)
  | _, _, .andL A B d => .andL A B (gStarMonoRank hij d)
  | _, _, .andR A B d₁ d₂ => .andR A B (gStarMonoRank hij d₁) (gStarMonoRank hij d₂)
  | _, _, .orL A B d₁ d₂ => .orL A B (gStarMonoRank hij d₁) (gStarMonoRank hij d₂)
  | _, _, .orR A B d => .orR A B (gStarMonoRank hij d)
  | _, _, .impL A B d₁ d₂ => .impL A B (gStarMonoRank hij d₁) (gStarMonoRank hij d₂)
  | _, _, .impR A B d => .impR A B (gStarMonoRank hij d)
  | _, _, .exR A B hB d => .exR A B hB (gStarMonoRank hij d)
  | _, _, .exL A q hF d => .exL A q hF (gStarMonoRank hij d)
  | _, _, .allL A B hB d => .allL A B hB (gStarMonoRank hij d)
  | _, _, .allR A q hF d => .allR A q hF (gStarMonoRank hij d)
  | _, _, .cut A hSig d₁ d₂ =>
      .cut A (isSigmaQ_mono hij A hSig) (gStarMonoRank hij d₁) (gStarMonoRank hij d₂)

/-- `gStarMonoRank` preserves `gStarSize` exactly. -/
theorem gStar_mono_rank {i j : Nat} (hij : i ≤ j) {Γ Δ : List QForm} (d : GStarProof i Γ Δ) :
    gStarSize (gStarMonoRank hij d) = gStarSize d := by
  induction d <;> simp [gStarMonoRank, gStarSize, *]

private theorem forall_cons_of {P : QForm → Prop} {a : QForm} {l : List QForm}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx; rcases List.mem_cons.mp hx with rfl | hx'; exact ha; exact hl x hx'

private theorem forall_cons2_of {P : QForm → Prop} {a b : QForm} {l : List QForm}
    (ha : P a) (hb : P b) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: b :: l, P x :=
  forall_cons_of ha (forall_cons_of hb hl)

private theorem all_not_usesVarQ_of_any_false {q : Nat} {l : List QForm}
    (h : l.any (usesVarQ q) = false) : ∀ x ∈ l, usesVarQ q x = false := fun x hx => by
  by_contra hc
  have : l.any (usesVarQ q) = true :=
    List.any_eq_true.mpr ⟨x, hx, Bool.eq_true_of_not_eq_false hc⟩
  rw [this] at h; cases h

private theorem mem_swap {α : Type} {l₁ l₂ : List α} {a b x : α}
    (h : x ∈ l₁ ++ a :: b :: l₂) : x ∈ l₁ ++ b :: a :: l₂ := by
  rcases List.mem_append.mp h with h1 | h2
  · exact List.mem_append_left _ h1
  · rcases List.mem_cons.mp h2 with rfl | h3
    · exact List.mem_append_right _ (mem_cons_of_mem _ mem_cons_self)
    · rcases List.mem_cons.mp h3 with rfl | h4
      · exact List.mem_append_right _ mem_cons_self
      · exact List.mem_append_right _ (mem_cons_of_mem _ (mem_cons_of_mem _ h4))

private theorem forall_tail {p : QForm → Prop} {a : QForm} {l : List QForm}
    (h : ∀ x ∈ a :: l, p x) : ∀ x ∈ l, p x := fun _ hx => h _ (mem_cons_of_mem _ hx)

private theorem qEval_upd {q : Nat} {b : Bool} {φ : QForm} {ρ : Nat → Bool}
    (h : usesVarQ q φ = false) : qEval (updateEnv ρ q b) φ = qEval ρ φ :=
  evalQ_update_of_not_usesVarQ q b φ [] ρ h

private theorem seqValid_negL {A : QForm} {Γ Δ : List QForm} (h : SeqValid Γ (A :: Δ)) :
    SeqValid (.neg A :: Γ) Δ := fun ρ hΓ => by
  have hAf : qEval ρ A = false := by
    simpa only [qEval, evalQ, Bool.not_eq_true'] using hΓ (.neg A) mem_cons_self
  obtain ⟨δ, hm, hv⟩ := h ρ (forall_tail hΓ)
  rcases List.mem_cons.mp hm with rfl | hm'
  · rw [hAf] at hv; cases hv
  · exact ⟨δ, hm', hv⟩

private theorem seqValid_negR {A : QForm} {Γ Δ : List QForm} (h : SeqValid (A :: Γ) Δ) :
    SeqValid Γ (.neg A :: Δ) := fun ρ hΓ => by
  cases hA : qEval ρ A with
  | false => exact ⟨.neg A, mem_cons_self, by simp only [qEval, evalQ]; exact congrArg Bool.not hA⟩
  | true =>
      obtain ⟨δ, hm, hv⟩ := h ρ (forall_cons_of hA hΓ)
      exact ⟨δ, mem_cons_of_mem _ hm, hv⟩

private theorem seqValid_andL {A B : QForm} {Γ Δ : List QForm} (h : SeqValid (A :: B :: Γ) Δ) :
    SeqValid (.and A B :: Γ) Δ := fun ρ hΓ => by
  have hAB := hΓ (.and A B) mem_cons_self
  simp only [qEval, evalQ, Bool.and_eq_true] at hAB
  exact h ρ (forall_cons2_of hAB.1 hAB.2 (fun x hx => hΓ x (mem_cons_of_mem _ hx)))

private theorem seqValid_andR {A B : QForm} {Γ Δ : List QForm}
    (h₁ : SeqValid Γ (A :: Δ)) (h₂ : SeqValid Γ (B :: Δ)) : SeqValid Γ (.and A B :: Δ) := fun ρ hΓ => by
  obtain ⟨δ₁, hm₁, hv₁⟩ := h₁ ρ hΓ
  rcases List.mem_cons.mp hm₁ with hEq1 | hm₁'
  · obtain ⟨δ₂, hm₂, hv₂⟩ := h₂ ρ hΓ
    rcases List.mem_cons.mp hm₂ with hEq2 | hm₂'
    · exact ⟨.and A B, mem_cons_self, by
        simp only [qEval, evalQ, Bool.and_eq_true]; exact ⟨hEq1 ▸ hv₁, hEq2 ▸ hv₂⟩⟩
    · exact ⟨δ₂, mem_cons_of_mem _ hm₂', hv₂⟩
  · exact ⟨δ₁, mem_cons_of_mem _ hm₁', hv₁⟩

private theorem seqValid_orL {A B : QForm} {Γ Δ : List QForm}
    (h₁ : SeqValid (A :: Γ) Δ) (h₂ : SeqValid (B :: Γ) Δ) : SeqValid (.or A B :: Γ) Δ := fun ρ hΓ => by
  rcases orMp (hΓ (.or A B) mem_cons_self) with hA | hB
  · exact h₁ ρ (forall_cons_of hA (forall_tail hΓ))
  · exact h₂ ρ (forall_cons_of hB (forall_tail hΓ))

private theorem seqValid_orR {A B : QForm} {Γ Δ : List QForm} (h : SeqValid Γ (A :: B :: Δ)) :
    SeqValid Γ (.or A B :: Δ) := fun ρ hΓ => by
  obtain ⟨δ, hm, hv⟩ := h ρ hΓ
  rcases List.mem_cons.mp hm with hEq1 | hm'
  · exact ⟨.or A B, mem_cons_self, by simp only [qEval, evalQ, Bool.or_eq_true]; exact Or.inl (hEq1 ▸ hv)⟩
  · rcases List.mem_cons.mp hm' with hEq2 | hm''
    · exact ⟨.or A B, mem_cons_self, by simp only [qEval, evalQ, Bool.or_eq_true]; exact Or.inr (hEq2 ▸ hv)⟩
    · exact ⟨δ, mem_cons_of_mem _ hm'', hv⟩

private theorem seqValid_impL {A B : QForm} {Γ Δ : List QForm}
    (h₁ : SeqValid Γ (A :: Δ)) (h₂ : SeqValid (B :: Γ) Δ) : SeqValid (.imp A B :: Γ) Δ := fun ρ hΓ => by
  have hAB := hΓ (.imp A B) mem_cons_self
  simp only [qEval, evalQ, Bool.or_eq_true, Bool.not_eq_true'] at hAB
  obtain ⟨δ₁, hm₁, hv₁⟩ := h₁ ρ (forall_tail hΓ)
  rcases List.mem_cons.mp hm₁ with rfl | hm₁'
  · have hB : qEval ρ B = true := by
      dsimp only [qEval] at hv₁; rcases hAB with hAf | hBt; rw [hv₁] at hAf; cases hAf; exact hBt
    exact h₂ ρ (forall_cons_of hB (forall_tail hΓ))
  · exact ⟨δ₁, hm₁', hv₁⟩

private theorem seqValid_impR {A B : QForm} {Γ Δ : List QForm} (h : SeqValid (A :: Γ) (B :: Δ)) :
    SeqValid Γ (.imp A B :: Δ) := fun ρ hΓ => by
  cases hA : qEval ρ A with
  | false => exact ⟨.imp A B, mem_cons_self, by
      simp only [qEval, evalQ, Bool.or_eq_true, Bool.not_eq_true']; exact Or.inl hA⟩
  | true =>
      obtain ⟨δ, hm, hv⟩ := h ρ (forall_cons_of hA hΓ)
      rcases List.mem_cons.mp hm with hEq | hm'
      · exact ⟨.imp A B, mem_cons_self, by simp only [qEval, evalQ, Bool.or_eq_true]; exact Or.inr (hEq ▸ hv)⟩
      · exact ⟨δ, mem_cons_of_mem _ hm', hv⟩

private theorem seqValid_exR {A B : QForm} {Γ Δ : List QForm} (hlcB : lcQ 0 B = true)
    (hlcA : lcQ 1 A = true) (h : SeqValid Γ (openQ 0 B A :: Δ)) :
    SeqValid Γ (.ex A :: Δ) := fun ρ hΓ => by
  obtain ⟨δ, hm, hv⟩ := h ρ hΓ
  rcases List.mem_cons.mp hm with rfl | hm'
  · rw [qEval_openQ hlcB hlcA ρ] at hv
    cases hb : qEval ρ B <;> (rw [hb] at hv; exact ⟨.ex A, mem_cons_self,
      by simp only [qEval, evalQ, hv, Bool.or_true, Bool.true_or]⟩)
  · exact ⟨δ, mem_cons_of_mem _ hm', hv⟩

private theorem seqValid_exL {A : QForm} {q : Nat} {Γ Δ : List QForm} (hlcA : lcQ 1 A = true)
    (hF : freshForSeq q Γ Δ A = true) (h : SeqValid (openQ 0 (.fvar q) A :: Γ) Δ) :
    SeqValid (.ex A :: Γ) Δ := fun ρ hΓ => by
  simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true'] at hF
  have hqΓ := all_not_usesVarQ_of_any_false hF.1.1; have hqΔ := all_not_usesVarQ_of_any_false hF.1.2
  let hTail := forall_tail hΓ
  have ⟨b, hb⟩ : ∃ b : Bool, evalQ [b] ρ A = true :=
    (orMp (hΓ (.ex A) mem_cons_self)).elim (fun h0 => ⟨false, h0⟩) (fun h1 => ⟨true, h1⟩)
  let ρ' := updateEnv ρ q b
  obtain ⟨δ, hm, hv⟩ := h ρ' (forall_cons_of (by
    rw [qEval_openQ rfl hlcA ρ']; dsimp only [qEval, evalQ, ρ']; rw [updateEnv_self]
    simpa only [ρ', evalQ_update_of_not_usesVarQ q b A [b] ρ hF.2] using hb)
    (fun x hx => by simpa only [ρ', qEval_upd (hqΓ x hx)] using hTail x hx))
  exact ⟨δ, hm, by simpa only [ρ', qEval_upd (hqΔ δ hm)] using hv⟩

private theorem seqValid_allL {A B : QForm} {Γ Δ : List QForm} (hlcB : lcQ 0 B = true)
    (hlcA : lcQ 1 A = true) (h : SeqValid (openQ 0 B A :: Γ) Δ) :
    SeqValid (.all A :: Γ) Δ := fun ρ hΓ => by
  have hAll := andMp (hΓ (.all A) mem_cons_self)
  have hInst : qEval ρ (openQ 0 B A) = true := by
    rw [qEval_openQ hlcB hlcA ρ]; cases qEval ρ B <;> [exact hAll.1; exact hAll.2]
  exact h ρ (forall_cons_of hInst (forall_tail hΓ))

private theorem seqValid_allR {A : QForm} {q : Nat} {Γ Δ : List QForm} (hlcA : lcQ 1 A = true)
    (hF : freshForSeq q Γ Δ A = true) (h : SeqValid Γ (openQ 0 (.fvar q) A :: Δ)) :
    SeqValid Γ (.all A :: Δ) := fun ρ hΓ => by
  simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true'] at hF
  have hqΓ := all_not_usesVarQ_of_any_false hF.1.1; have hqΔ := all_not_usesVarQ_of_any_false hF.1.2
  have hbranch : ∀ b : Bool, (∃ δ ∈ Δ, qEval ρ δ = true) ∨ evalQ [b] ρ A = true := fun b => by
    let ρ' := updateEnv ρ q b
    obtain ⟨δ, hm, hv⟩ := h ρ' (fun γ hγ => by simpa only [ρ', qEval_upd (hqΓ γ hγ)] using hΓ γ hγ)
    rcases List.mem_cons.mp hm with rfl | hm'
    · right; rw [qEval_openQ rfl hlcA ρ'] at hv; dsimp only [qEval, evalQ, ρ'] at hv
      rw [updateEnv_self] at hv; simpa only [ρ', evalQ_update_of_not_usesVarQ q b A [b] ρ hF.2] using hv
    · left; exact ⟨δ, hm', by simpa only [ρ', qEval_upd (hqΔ δ hm')] using hv⟩
  rcases hbranch false with ⟨δ, hm, hv⟩ | hf
  · exact ⟨δ, mem_cons_of_mem _ hm, hv⟩
  · rcases hbranch true with ⟨δ, hm, hv⟩ | ht
    · exact ⟨δ, mem_cons_of_mem _ hm, hv⟩
    · exact ⟨.all A, mem_cons_self, by simp only [qEval, evalQ, hf, ht, Bool.and_true]⟩

private theorem seqValid_cut {A : QForm} {Γ Δ : List QForm}
    (h₁ : SeqValid Γ (A :: Δ)) (h₂ : SeqValid (A :: Γ) Δ) : SeqValid Γ Δ := fun ρ hΓ => by
  obtain ⟨δ₁, hm₁, hv₁⟩ := h₁ ρ hΓ
  rcases List.mem_cons.mp hm₁ with rfl | hm₁'
  · exact h₂ ρ (forall_cons_of hv₁ hΓ)
  · exact ⟨δ₁, hm₁', hv₁⟩

/-- Soundness of tree-like `G_i^*` (`gStarProof_sound`, `[propext, Quot.sound]`, choice-free):
if all formulas in `Γ ⊢ Δ` are locally closed and `GStarProof i Γ Δ` is inhabited, then `SeqValid Γ Δ`. -/
theorem gStarProof_sound {i : Nat} :
    ∀ {Γ Δ : List QForm}, GStarProof i Γ Δ →
      (∀ γ ∈ Γ, lcQ 0 γ = true) → (∀ δ ∈ Δ, lcQ 0 δ = true) → SeqValid Γ Δ := by
  intro Γ Δ d; induction d with
  | ax A hL hR => exact fun _ _ _ hΓ => ⟨A, hR, hΓ A hL⟩
  | botL h => exact fun _ _ _ hΓ => Bool.noConfusion (hΓ .bot h)
  | topR h => exact fun _ _ _ _ => ⟨.top, h, rfl⟩
  | weakenL _ _ ih =>
      exact fun hL hR ρ hΓ => ih (forall_tail hL) hR ρ (forall_tail hΓ)
  | weakenR _ _ ih =>
      exact fun hL hR ρ hΓ =>
        let ⟨δ, hm, hv⟩ := ih hL (forall_tail hR) ρ hΓ; ⟨δ, mem_cons_of_mem _ hm, hv⟩
  | contractL A _ ih =>
      exact fun hL hR ρ hΓ =>
        ih (forall_cons_of (hL A mem_cons_self) hL) hR ρ
          (forall_cons_of (hΓ A mem_cons_self) hΓ)
  | contractR A _ ih =>
      exact fun hL hR ρ hΓ => by
        obtain ⟨δ, hm, hv⟩ := ih hL (forall_cons_of (hR A mem_cons_self) hR) ρ hΓ
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨_, mem_cons_self, hv⟩
        · exact ⟨δ, hm', hv⟩
  | exchangeL _ _ _ ih =>
      exact fun hL hR ρ hΓ =>
        ih (fun _ h => hL _ (mem_swap h)) hR ρ (fun _ h => hΓ _ (mem_swap h))
  | exchangeR _ _ _ ih =>
      exact fun hL hR ρ hΓ =>
        let ⟨δ, hm, hv⟩ := ih hL (fun _ h => hR _ (mem_swap h)) ρ hΓ; ⟨δ, mem_swap hm, hv⟩
  | negL A _ ih =>
      exact fun hL hR => seqValid_negL (ih (forall_tail hL) (forall_cons_of (hL (.neg A) mem_cons_self) hR))
  | negR A _ ih =>
      exact fun hL hR => seqValid_negR (ih (forall_cons_of (hR (.neg A) mem_cons_self) hL) (forall_tail hR))
  | andL A B _ ih =>
      exact fun hL hR => let ⟨h1, h2⟩ := andMp (hL _ mem_cons_self)
      seqValid_andL (ih (forall_cons2_of h1 h2 (forall_tail hL)) hR)
  | andR A B _ _ ih₁ ih₂ =>
      exact fun hL hR => let ⟨h1, h2⟩ := andMp (hR _ mem_cons_self)
      seqValid_andR (ih₁ hL (forall_cons_of h1 (forall_tail hR))) (ih₂ hL (forall_cons_of h2 (forall_tail hR)))
  | orL A B _ _ ih₁ ih₂ =>
      exact fun hL hR => let ⟨h1, h2⟩ := andMp (hL _ mem_cons_self)
      seqValid_orL (ih₁ (forall_cons_of h1 (forall_tail hL)) hR) (ih₂ (forall_cons_of h2 (forall_tail hL)) hR)
  | orR A B _ ih =>
      exact fun hL hR => let ⟨h1, h2⟩ := andMp (hR _ mem_cons_self)
      seqValid_orR (ih hL (forall_cons2_of h1 h2 (forall_tail hR)))
  | impL A B _ _ ih₁ ih₂ =>
      exact fun hL hR => let ⟨h1, h2⟩ := andMp (hL _ mem_cons_self)
      seqValid_impL (ih₁ (forall_tail hL) (forall_cons_of h1 hR)) (ih₂ (forall_cons_of h2 (forall_tail hL)) hR)
  | impR A B _ ih =>
      exact fun hL hR => let ⟨h1, h2⟩ := andMp (hR _ mem_cons_self)
      seqValid_impR (ih (forall_cons_of h1 hL) (forall_cons_of h2 (forall_tail hR)))
  | exR A B hB _ ih =>
      exact fun hL hR =>
      let hlcB := lcQ_qf hB; let hlcA : lcQ 1 A = true := hR (.ex A) mem_cons_self
      seqValid_exR hlcB hlcA (ih hL (forall_cons_of (lcQ_openQ hlcB 0 A hlcA) (forall_tail hR)))
  | exL A _ hF _ ih =>
      exact fun hL hR => let hlcA : lcQ 1 A = true := hL (.ex A) mem_cons_self
      seqValid_exL hlcA hF (ih (forall_cons_of (lcQ_openQ rfl 0 A hlcA) (forall_tail hL)) hR)
  | allL A B hB _ ih =>
      exact fun hL hR =>
      let hlcB := lcQ_qf hB; let hlcA : lcQ 1 A = true := hL (.all A) mem_cons_self
      seqValid_allL hlcB hlcA (ih (forall_cons_of (lcQ_openQ hlcB 0 A hlcA) (forall_tail hL)) hR)
  | allR A _ hF _ ih =>
      exact fun hL hR => let hlcA : lcQ 1 A = true := hR (.all A) mem_cons_self
      seqValid_allR hlcA hF (ih hL (forall_cons_of (lcQ_openQ rfl 0 A hlcA) (forall_tail hR)))
  | cut _ hSig _ _ ih₁ ih₂ =>
      exact fun hL hR =>
      let hlcA := (andMp (by simpa only [IsSigmaQ] using hSig)).2
      seqValid_cut (ih₁ hL (forall_cons_of hlcA hR)) (ih₂ (forall_cons_of hlcA hL) hR)

/-! ### Reusable `GStarProof` Combinators -/

/-- Prepend a list of formulas on the LHS of a `GStarProof`. -/
def gStarWeakenLList {i : Nat} : (extra : List QForm) →
    {Γ Δ : List QForm} → GStarProof i Γ Δ → GStarProof i (extra ++ Γ) Δ
  | [], _, _, d => d
  | a :: rest, _, _, d => .weakenL a (gStarWeakenLList rest d)

@[simp] private theorem qListSize_listAppend (l₁ l₂ : List QForm) :
    qListSize (l₁.append l₂) = qListSize l₁ + qListSize l₂ :=
  qListSize_append l₁ l₂

/-- Size bound for `gStarWeakenLList`. -/
theorem gStarWeakenLList_size {i : Nat} (extra : List QForm) {Γ Δ : List QForm}
    (d : GStarProof i Γ Δ) :
    gStarSize (gStarWeakenLList extra d) ≤
      gStarSize d + extra.length * (qListSize extra + seqSize Γ Δ) := by
  induction extra with
  | nil => simp [gStarWeakenLList]
  | cons a rest ih =>
      simp only [gStarWeakenLList, gStarSize, List.length_cons, seqSize, qListSize, qListSize_listAppend,
        Nat.add_assoc] at ih ⊢
      have := Nat.mul_le_mul_left rest.length
        (Nat.le_add_left (qListSize rest + (qListSize Γ + (qListSize Δ + 1))) (qSize a))
      rw [Nat.add_mul, Nat.one_mul]; omega

/-- Prepend a list of formulas on the RHS of a `GStarProof`. -/
def gStarWeakenRList {i : Nat} : (extra : List QForm) →
    {Γ Δ : List QForm} → GStarProof i Γ Δ → GStarProof i Γ (extra ++ Δ)
  | [], _, _, d => d
  | a :: rest, _, _, d => .weakenR a (gStarWeakenRList rest d)

/-- Size bound for `gStarWeakenRList`. -/
theorem gStarWeakenRList_size {i : Nat} (extra : List QForm) {Γ Δ : List QForm}
    (d : GStarProof i Γ Δ) :
    gStarSize (gStarWeakenRList extra d) ≤
      gStarSize d + extra.length * (qListSize extra + seqSize Γ Δ) := by
  induction extra with
  | nil => simp [gStarWeakenRList]
  | cons a rest ih =>
      simp only [gStarWeakenRList, gStarSize, List.length_cons, seqSize, qListSize, qListSize_listAppend,
        Nat.add_assoc] at ih ⊢
      have := Nat.mul_le_mul_left rest.length
        (Nat.le_add_left (qListSize rest + (qListSize Γ + (qListSize Δ + 1))) (qSize a))
      rw [Nat.add_mul, Nat.one_mul]; omega

private def gStarCastL {i : Nat} {Γ₁ Γ₂ Δ : List QForm} (h : Γ₁ = Γ₂)
    (d : GStarProof i Γ₁ Δ) : GStarProof i Γ₂ Δ := h ▸ d

private def gStarCastR {i : Nat} {Γ Δ₁ Δ₂ : List QForm} (h : Δ₁ = Δ₂)
    (d : GStarProof i Γ Δ₁) : GStarProof i Γ Δ₂ := h ▸ d

@[simp] private theorem gStarSize_castL {i : Nat} {Γ₁ Γ₂ Δ : List QForm} (h : Γ₁ = Γ₂)
    (d : GStarProof i Γ₁ Δ) : gStarSize (gStarCastL h d) = gStarSize d := by subst h; rfl

@[simp] private theorem gStarSize_castR {i : Nat} {Γ Δ₁ Δ₂ : List QForm} (h : Δ₁ = Δ₂)
    (d : GStarProof i Γ Δ₁) : gStarSize (gStarCastR h d) = gStarSize d := by subst h; rfl

/-- Move formula `A` rightward across `mid` on the LHS using `exchangeL`. -/
def gStarMoveLRight {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {suf Δ : List QForm} →
    GStarProof i (pref ++ A :: (mid ++ suf)) Δ →
    GStarProof i ((pref ++ mid) ++ A :: suf) Δ
  | [], _, _, d => gStarCastL (by simp) d
  | m :: rest, suf, _, d => gStarCastL (by simp)
      (gStarMoveLRight (pref ++ [m]) A rest (suf := suf) (gStarCastL (by simp) (.exchangeL A m d)))

/-- Move formula `A` leftward across `mid` on the LHS using `exchangeL`. -/
def gStarMoveLLeft {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {suf Δ : List QForm} →
    GStarProof i ((pref ++ mid) ++ A :: suf) Δ →
    GStarProof i (pref ++ A :: (mid ++ suf)) Δ
  | [], _, _, d => gStarCastL (by simp) d
  | m :: rest, suf, _, d =>
      .exchangeL m A (gStarCastL (by simp) (gStarMoveLLeft (pref ++ [m]) A rest (suf := suf) (gStarCastL (by simp) d)))

/-- Move formula `A` rightward across `mid` on the RHS using `exchangeR`. -/
def gStarMoveRRight {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {Γ suf : List QForm} →
    GStarProof i Γ (pref ++ A :: (mid ++ suf)) →
    GStarProof i Γ ((pref ++ mid) ++ A :: suf)
  | [], _, _, d => gStarCastR (by simp) d
  | m :: rest, _, suf, d => gStarCastR (by simp)
      (gStarMoveRRight (pref ++ [m]) A rest (suf := suf) (gStarCastR (by simp) (.exchangeR A m d)))

/-- Move formula `A` leftward across `mid` on the RHS using `exchangeR`. -/
def gStarMoveRLeft {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {Γ suf : List QForm} →
    GStarProof i Γ ((pref ++ mid) ++ A :: suf) →
    GStarProof i Γ (pref ++ A :: (mid ++ suf))
  | [], _, _, d => gStarCastR (by simp) d
  | m :: rest, _, suf, d =>
      .exchangeR m A (gStarCastR (by simp) (gStarMoveRLeft (pref ++ [m]) A rest (suf := suf) (gStarCastR (by simp) d)))

/-- Size bound for `gStarMoveLRight`. -/
theorem gStarMoveLRight_size {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {suf Δ : List QForm} →
    (d : GStarProof i (pref ++ A :: (mid ++ suf)) Δ) →
    gStarSize (gStarMoveLRight pref A mid d) ≤
      gStarSize d + mid.length * seqSize (pref ++ mid ++ [A] ++ suf) Δ := by
  intro mid; induction mid generalizing pref with
  | nil => intro _ _ d; simp [gStarMoveLRight]
  | cons m rest ih =>
      intro suf Δ d
      have h := ih (pref ++ [m]) (suf := suf) (gStarCastL (by simp) (.exchangeL A m d))
      simp only [gStarMoveLRight, gStarSize_castL, gStarSize, List.length_cons,
        seqSize, qListSize_append, qListSize_listAppend, qListSize, Nat.add_zero, Nat.add_assoc,
        Nat.add_mul, Nat.one_mul] at h ⊢; omega

/-- Size bound for `gStarMoveLLeft`. -/
theorem gStarMoveLLeft_size {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {suf Δ : List QForm} →
    (d : GStarProof i ((pref ++ mid) ++ A :: suf) Δ) →
    gStarSize (gStarMoveLLeft pref A mid d) ≤
      gStarSize d + mid.length * seqSize (pref ++ mid ++ [A] ++ suf) Δ := by
  intro mid; induction mid generalizing pref with
  | nil => intro _ _ d; simp [gStarMoveLLeft]
  | cons m rest ih =>
      intro suf Δ d
      have h := ih (pref ++ [m]) (suf := suf) (gStarCastL (by simp) d)
      simp only [gStarMoveLLeft, gStarSize_castL, gStarSize, List.length_cons,
        seqSize, qListSize_append, qListSize_listAppend, qListSize, Nat.add_zero, Nat.add_assoc,
        Nat.add_mul, Nat.one_mul] at h ⊢; omega

/-- Size bound for `gStarMoveRRight`. -/
theorem gStarMoveRRight_size {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {Γ suf : List QForm} →
    (d : GStarProof i Γ (pref ++ A :: (mid ++ suf))) →
    gStarSize (gStarMoveRRight pref A mid d) ≤
      gStarSize d + mid.length * seqSize Γ (pref ++ mid ++ [A] ++ suf) := by
  intro mid; induction mid generalizing pref with
  | nil => intro _ _ d; simp [gStarMoveRRight]
  | cons m rest ih =>
      intro Γ suf d
      have h := ih (pref ++ [m]) (suf := suf) (gStarCastR (by simp) (.exchangeR A m d))
      simp only [gStarMoveRRight, gStarSize_castR, gStarSize, List.length_cons,
        seqSize, qListSize_append, qListSize_listAppend, qListSize, Nat.add_zero, Nat.add_assoc,
        Nat.add_mul, Nat.one_mul] at h ⊢; omega

/-- Size bound for `gStarMoveRLeft`. -/
theorem gStarMoveRLeft_size {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {Γ suf : List QForm} →
    (d : GStarProof i Γ ((pref ++ mid) ++ A :: suf)) →
    gStarSize (gStarMoveRLeft pref A mid d) ≤
      gStarSize d + mid.length * seqSize Γ (pref ++ mid ++ [A] ++ suf) := by
  intro mid; induction mid generalizing pref with
  | nil => intro _ _ d; simp [gStarMoveRLeft]
  | cons m rest ih =>
      intro Γ suf d
      have h := ih (pref ++ [m]) (suf := suf) (gStarCastR (by simp) d)
      simp only [gStarMoveRLeft, gStarSize_castR, gStarSize, List.length_cons,
        seqSize, qListSize_append, qListSize_listAppend, qListSize, Nat.add_zero, Nat.add_assoc,
        Nat.add_mul, Nat.one_mul] at h ⊢; omega

/-- Derive `Γ ⊢ A :: Δ` from `Γ ⊢ Δ, A` (moving `A` from the end of `Δ` or vice versa). -/
def gStarId {i : Nat} (Γ Δ : List QForm) (A : QForm) : GStarProof i (A :: Γ) (A :: Δ) :=
  .ax A mem_cons_self mem_cons_self

/-- Derive `Γ ⊢ qConj Δ → qDisj Δ` helper: prove `Γ ⊢ qIff A A :: Δ` in `O(|A| + seqSize)` size. -/
def gStarIffRefl {i : Nat} (Γ Δ : List QForm) (A : QForm) : GStarProof i Γ (qIff A A :: Δ) :=
  .andR (.imp A A) (.imp A A) (.impR A A (.ax A mem_cons_self mem_cons_self))
    (.impR A A (.ax A mem_cons_self mem_cons_self))

/-- Derive `Γ ⊢ (A → (B → A)) :: Δ` (Hilbert K axiom) in `O(|A| + |B| + seqSize)` size. -/
def gStarAxK {i : Nat} (Γ Δ : List QForm) (A B : QForm) :
    GStarProof i Γ (.imp A (.imp B A) :: Δ) :=
  .impR A (.imp B A) (.impR B A (.ax A (mem_cons_of_mem _ mem_cons_self) mem_cons_self))

/-- Derive `Γ ⊢ ((A → (B → C)) → ((A → B) → (A → C))) :: Δ` (Hilbert S axiom) in `O(seqSize)` size. -/
def gStarAxS {i : Nat} (Γ Δ : List QForm) (A B C : QForm) :
    GStarProof i Γ (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)) :: Δ) :=
  let dBC := .impL B C (.ax B mem_cons_self mem_cons_self) (.ax C mem_cons_self mem_cons_self)
  let dABC := .impL A (.imp B C) (.ax A (mem_cons_of_mem _ mem_cons_self) mem_cons_self) dBC
  let dBA := .exchangeL (Γ₁ := [B]) (.imp A (.imp B C)) A (.exchangeL (Γ₁ := []) (.imp A (.imp B C)) B dABC)
  let dAB := .impL A B (.ax A mem_cons_self mem_cons_self) dBA
  .impR (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))
    (.impR (.imp A B) (.imp A C) (.impR A C (.exchangeL (Γ₁ := []) (.imp A B) A dAB)))

/-- Derive `Γ ⊢ (((A → ⊥) → ⊥) → A) :: Δ` (double-negation elimination) in `O(seqSize)` size. -/
def gStarAxDN {i : Nat} (Γ Δ : List QForm) (A : QForm) :
    GStarProof i Γ (.imp (.imp (.imp A .bot) .bot) A :: Δ) :=
  .impR (.imp (.imp A .bot) .bot) A
    (.impL (.imp A .bot) .bot
      (.impR A .bot (.ax A mem_cons_self (mem_cons_of_mem _ mem_cons_self)))
      (.botL mem_cons_self))

/-- Convert a list implication `qDisj_to_list` from `Γ, qConj fs ⊢ Δ` to `Γ, f₁, ..., f_k ⊢ Δ` or
prove `Γ ⊢ qConj fs :: Δ` given proofs of `Γ ⊢ f :: Δ` for each `f ∈ fs`. -/
def gStarConjRList {i : Nat} {Γ Δ : List QForm} :
    (fs : List QForm) → ((f : QForm) → f ∈ fs → GStarProof i Γ (f :: Δ)) →
    GStarProof i Γ (qConj fs :: Δ)
  | [], _ => .topR mem_cons_self
  | f :: rest, h =>
      .andR f (qConj rest) (h f mem_cons_self)
        (gStarConjRList rest (fun g hg => h g (mem_cons_of_mem _ hg)))

/-- Unpack `qConj fs` on the LHS into individual formulas `fs ++ Γ`. -/
def gStarUnpackConjL {i : Nat} : (fs : List QForm) → {Γ Δ : List QForm} →
    GStarProof i (fs ++ Γ) Δ → GStarProof i (qConj fs :: Γ) Δ
  | [], _, _, d => .weakenL .top d
  | f :: rest, _, _, d =>
      .andL f (qConj rest) (.exchangeL (Γ₁ := []) (qConj rest) f (gStarUnpackConjL rest (gStarMoveLRight [] f rest d)))

/-- Pack individual formulas `fs ++ Δ` on the RHS into `qDisj fs :: Δ`. -/
def gStarPackDisjR {i : Nat} : (fs : List QForm) → {Γ Δ : List QForm} →
    GStarProof i Γ (fs ++ Δ) → GStarProof i Γ (qDisj fs :: Δ)
  | [], _, _, d => .weakenR .bot d
  | f :: rest, _, _, d =>
      .orR f (qDisj rest) (.exchangeR (Δ₁ := []) (qDisj rest) f (gStarPackDisjR rest (gStarMoveRRight [] f rest d)))

private theorem sq_succ_mul (r B : Nat) (hB : 2 ≤ B) :
    (r + 1) * (r + 1) * B + r * B + 2 * B + 2 * r ≤ (r + 1 + 1) * (r + 1 + 1) * B := by
  have h2r : 2 * r ≤ r * B := Nat.le_trans (by omega) (Nat.mul_le_mul_left r hB)
  have he : (r + 1) * (r + 1) * B + 2 * (r * B) + 3 * B = (r + 1 + 1) * (r + 1 + 1) * B := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_assoc]
    omega
  omega

/-- Size bound for `gStarUnpackConjL`. -/
theorem gStarUnpackConjL_size {i : Nat} :
    (fs : List QForm) → {Γ Δ : List QForm} → (d : GStarProof i (fs ++ Γ) Δ) →
    gStarSize (gStarUnpackConjL fs d) ≤
      gStarSize d + (fs.length + 1) * (fs.length + 1) * (qListSize fs + seqSize Γ Δ + 2) := by
  intro fs; induction fs with
  | nil =>
      intro _ _ d
      simp only [gStarUnpackConjL, gStarSize, seqSize, qConj, qListSize, qSize,
        List.length_nil]; omega
  | cons f rest ih =>
      intro Γ Δ d; dsimp only [gStarUnpackConjL]
      have h2 := gStarMoveLRight_size [] f rest d
      have h3 := ih (gStarMoveLRight [] f rest d)
      set B := qListSize (f :: rest) + seqSize Γ Δ + 2
      have h2' := Nat.le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (by simp only [B, List.nil_append, seqSize, qListSize_append, qListSize]; omega :
          seqSize ([] ++ rest ++ [f] ++ Γ) Δ ≤ B)) _)
      have h3' := Nat.le_trans h3 (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (by simp only [B, seqSize, qListSize]; omega : qListSize rest + seqSize (f :: Γ) Δ + 2 ≤ B)) _)
      have hsq := sq_succ_mul rest.length B (by simp only [B]; omega)
      have hBd : B = qSize f + qListSize rest + qListSize Γ + qListSize Δ + 3 := by
        simp only [B, qListSize, seqSize]; omega
      simp only [gStarSize, List.length_cons, qListSize, qSize_qConj, seqSize] at *; omega

/-- Size bound for `gStarPackDisjR`. -/
theorem gStarPackDisjR_size {i : Nat} :
    (fs : List QForm) → {Γ Δ : List QForm} → (d : GStarProof i Γ (fs ++ Δ)) →
    gStarSize (gStarPackDisjR fs d) ≤
      gStarSize d + (fs.length + 1) * (fs.length + 1) * (qListSize fs + seqSize Γ Δ + 2) := by
  intro fs; induction fs with
  | nil =>
      intro _ _ d
      simp only [gStarPackDisjR, gStarSize, seqSize, qDisj, qListSize, qSize, List.length_nil]; omega
  | cons f rest ih =>
      intro Γ Δ d; dsimp only [gStarPackDisjR]
      have h2 := gStarMoveRRight_size [] f rest d
      have h3 := ih (gStarMoveRRight [] f rest d)
      set B := qListSize (f :: rest) + seqSize Γ Δ + 2
      have h2' := Nat.le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (by simp only [B, List.nil_append, seqSize, qListSize_append, qListSize]; omega :
          seqSize Γ ([] ++ rest ++ [f] ++ Δ) ≤ B)) _)
      have h3' := Nat.le_trans h3 (Nat.add_le_add_left (Nat.mul_le_mul_left _
        (by simp only [B, seqSize, qListSize]; omega : qListSize rest + seqSize Γ (f :: Δ) + 2 ≤ B)) _)
      have hsq := sq_succ_mul rest.length B (by simp only [B]; omega)
      have hBd : B = qSize f + qListSize rest + qListSize Γ + qListSize Δ + 3 := by
        simp only [B, qListSize, seqSize]; omega
      simp only [gStarSize, List.length_cons, qListSize, qSize_qDisj, seqSize] at *; omega

/-- Disjunctive elimination over a list `fs` on the LHS (`qDisj fs :: Γ ⊢ Δ`). -/
def gStarDisjLList {i : Nat} {Γ Δ : List QForm} :
    (fs : List QForm) → ((f : QForm) → f ∈ fs → GStarProof i (f :: Γ) Δ) →
    GStarProof i (qDisj fs :: Γ) Δ
  | [], _ => .botL mem_cons_self
  | f :: rest, h =>
      .orL f (qDisj rest) (h f mem_cons_self)
        (gStarDisjLList rest (fun g hg => h g (mem_cons_of_mem _ hg)))

/-- Check whether every formula in a list belongs to `Σ^q_i ∪ Π^q_i`. -/
def allSigOrPi (i : Nat) (fs : List QForm) : Bool :=
  fs.all (fun φ => IsSigmaQ i φ || IsPiQ i φ)

/-- Check whether a formula belongs to `Σ^q_i ∪ Π^q_i`. -/
def isSigOrPi (i : Nat) (φ : QForm) : Bool :=
  IsSigmaQ i φ || IsPiQ i φ

/-- Every formula in `Σ^q_i ∪ Π^q_i` is locally closed (`lcQ 0 φ = true`). -/
theorem lcQ_of_isSigOrPi {i : Nat} {φ : QForm} (h : isSigOrPi i φ = true) :
    lcQ 0 φ = true := by
  simp only [isSigOrPi, Bool.or_eq_true, IsSigmaQ, IsPiQ, Bool.and_eq_true] at h
  rcases h with h1 | h2 <;> [exact h1.2; exact h2.2]

/-- Monotonicity of `isSigOrPi` for `i ≤ j`. -/
theorem isSigOrPi_mono {i j : Nat} (hij : i ≤ j) {φ : QForm} (h : isSigOrPi i φ = true) :
    isSigOrPi j φ = true := by
  simp only [isSigOrPi, Bool.or_eq_true] at h ⊢
  rcases h with h1 | h2
  · exact Or.inl (isSigmaQ_mono hij φ h1)
  · exact Or.inr (isPiQ_mono hij φ h2)

/-- For `i = 0`, `isSigOrPi 0 φ = IsQFree φ`. -/
@[simp] theorem isSigOrPi_zero (φ : QForm) : isSigOrPi 0 φ = IsQFree φ := by
  simp [isSigOrPi]

/-- Both `qConj fs` and `qDisj fs` over `Σ^q_i ∪ Π^q_i` formulas belong to `IsPiQ (i + 1)` and
`IsSigmaQ (i + 1)`. -/
theorem isSigmaPiQ_qConj_qDisj {i : Nat} {fs : List QForm} (h : allSigOrPi i fs = true) :
    IsSigmaQ (i + 1) (qConj fs) = true ∧ IsPiQ (i + 1) (qConj fs) = true ∧
    IsSigmaQ (i + 1) (qDisj fs) = true ∧ IsPiQ (i + 1) (qDisj fs) = true := by
  induction fs with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons φ rest ih =>
      simp only [allSigOrPi, List.all_cons, Bool.and_eq_true] at h
      have hih := ih h.2
      have hφ : IsSigmaQ (i + 1) φ = true ∧ IsPiQ (i + 1) φ = true :=
        (orMp h.1).elim
          (fun hs => ⟨isSigmaQ_mono (Nat.le_succ i) φ hs, isSigmaQ_to_isPiQ_succ φ hs⟩)
          (fun hp => ⟨isPiQ_to_isSigmaQ_succ φ hp, isPiQ_mono (Nat.le_succ i) φ hp⟩)
      simp only [qConj, qDisj, IsSigmaQ, IsPiQ, hasSigmaRank, hasPiRank, hasRankPair,
        hasSigmaStep, hasPiStep, lcQ, Bool.and_eq_true] at hφ hih ⊢
      exact ⟨⟨⟨hφ.1.1, hih.1.1⟩, ⟨hφ.1.2, hih.1.2⟩⟩,
        ⟨⟨hφ.2.1, hih.2.1.1⟩, ⟨hφ.2.2, hih.2.1.2⟩⟩,
        ⟨⟨hφ.1.1, hih.2.2.1.1⟩, ⟨hφ.1.2, hih.2.2.1.2⟩⟩,
        ⟨⟨hφ.2.1, hih.2.2.2.1⟩, ⟨hφ.2.2, hih.2.2.2.2⟩⟩⟩

/-- Convert a sequent `(Γ, Δ)` into the single implication formula `qConj Γ → qDisj Δ`. -/
def seqToForm (Γ Δ : List QForm) : QForm :=
  .imp (qConj Γ) (qDisj Δ)

/-- Size bound for `seqToForm Γ Δ`. -/
theorem qSize_seqToForm (Γ Δ : List QForm) :
    qSize (seqToForm Γ Δ) = qListSize Γ + Γ.length + qListSize Δ + Δ.length + 3 := by
  simp only [seqToForm, qSize, qSize_qConj, qSize_qDisj]; omega

/-- For any sequent `(Γ, Δ)` whose formulas belong to `Σ^q_i ∪ Π^q_i`, `seqToForm Γ Δ` is
in `Σ^q_{i+1}`. -/
theorem isSigmaQ_seqToForm {i : Nat} {Γ Δ : List QForm}
    (hΓ : allSigOrPi i Γ = true) (hΔ : allSigOrPi i Δ = true) :
    IsSigmaQ (i + 1) (seqToForm Γ Δ) = true :=
  isSigmaQ_imp_succ (isSigmaPiQ_qConj_qDisj hΓ).2.1 (isSigmaPiQ_qConj_qDisj hΔ).2.2.1

/-- For any sequent `(Γ, Δ)` whose formulas belong to `Σ^q_i ∪ Π^q_i`, `seqToForm Γ Δ` is
also in `Π^q_{i+1}`. -/
theorem isPiQ_seqToForm {i : Nat} {Γ Δ : List QForm}
    (hΓ : allSigOrPi i Γ = true) (hΔ : allSigOrPi i Δ = true) :
    IsPiQ (i + 1) (seqToForm Γ Δ) = true :=
  isPiQ_imp_succ (isSigmaPiQ_qConj_qDisj hΓ).1 (isSigmaPiQ_qConj_qDisj hΔ).2.2.2

/-- Inference rule tag for DAG quantified propositional proofs `G_i` and `G`. -/
inductive GDAGRule : Type
  | ax (A : QForm)
  | botL
  | topR
  | weakenL (idx : Nat) (A : QForm)
  | weakenR (idx : Nat) (A : QForm)
  | contractL (idx : Nat) (A : QForm)
  | contractR (idx : Nat) (A : QForm)
  | exchangeL (idx : Nat) (Γ₁ Γ₂ : List QForm) (A B : QForm)
  | exchangeR (idx : Nat) (Δ₁ Δ₂ : List QForm) (A B : QForm)
  | negL (idx : Nat) (A : QForm)
  | negR (idx : Nat) (A : QForm)
  | andL (idx : Nat) (A B : QForm)
  | andR (idx₁ idx₂ : Nat) (A B : QForm)
  | orL (idx₁ idx₂ : Nat) (A B : QForm)
  | orR (idx : Nat) (A B : QForm)
  | impL (idx₁ idx₂ : Nat) (A B : QForm)
  | impR (idx : Nat) (A B : QForm)
  | exR (idx : Nat) (A B : QForm)
  | exL (idx : Nat) (A : QForm) (q : Nat)
  | allL (idx : Nat) (A B : QForm)
  | allR (idx : Nat) (A : QForm) (q : Nat)
  | cut (idx₁ idx₂ : Nat) (A : QForm)
  deriving DecidableEq, Repr

/-- Single line in a DAG `G` / `G_i` proof: conclusion sequent `(lhs ⊢ rhs)` and rule justification. -/
structure GDAGLine : Type where
  lhs : List QForm
  rhs : List QForm
  rule : GDAGRule
  deriving DecidableEq, Repr

/-- Rank check for formulas in a `GDAGLine` under cut-bound `bound : Option Nat` (`some i` restricts
all formulas to `Σ^q_i ∪ Π^q_i`; `none` allows arbitrary locally closed `QForm`s). -/
def lineFormulasAllowed (bound : Option Nat) (lhs rhs : List QForm) : Bool :=
  match bound with
  | some i => allSigOrPi i lhs && allSigOrPi i rhs
  | none => lhs.all (lcQ 0) && rhs.all (lcQ 0)

/-- Cut-formula rank check under `bound : Option Nat`. -/
def cutFormulaAllowed (bound : Option Nat) (A : QForm) : Bool :=
  match bound with
  | some i => IsSigmaQ i A
  | none => lcQ 0 A

private abbrev SeqPair := List QForm × List QForm

/-- Decidable step checker for a `GDAGLine` against previously derived sequents `prev`. -/
def GDAGLine.isValid (bound : Option Nat) (prev : List (List QForm × List QForm))
    (ln : GDAGLine) : Bool :=
  lineFormulasAllowed bound ln.lhs ln.rhs &&
  match ln.rule with
  | .ax A => decide (A ∈ ln.lhs) && decide (A ∈ ln.rhs)
  | .botL => decide (QForm.bot ∈ ln.lhs)
  | .topR => decide (QForm.top ∈ ln.rhs)
  | .weakenL idx A =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      decide (ln.lhs = A :: s.1) && decide (ln.rhs = s.2)
  | .weakenR idx A =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      decide (ln.lhs = s.1) && decide (ln.rhs = A :: s.2)
  | .contractL idx A =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      match ln.lhs with
      | A' :: Γ => decide (A' = A) && decide (s.1 = A :: A :: Γ) && decide (ln.rhs = s.2)
      | _ => false
  | .contractR idx A =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      match ln.rhs with
      | A' :: Δ => decide (A' = A) && decide (ln.lhs = s.1) && decide (s.2 = A :: A :: Δ)
      | _ => false
  | .exchangeL idx Γ₁ Γ₂ A B =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      decide (s.1 = Γ₁ ++ A :: B :: Γ₂) &&
      decide (ln.lhs = Γ₁ ++ B :: A :: Γ₂) && decide (ln.rhs = s.2)
  | .exchangeR idx Δ₁ Δ₂ A B =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      decide (ln.lhs = s.1) &&
      decide (s.2 = Δ₁ ++ A :: B :: Δ₂) && decide (ln.rhs = Δ₁ ++ B :: A :: Δ₂)
  | .negL idx A =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      decide (ln.lhs = .neg A :: s.1) && decide (s.2 = A :: ln.rhs)
  | .negR idx A =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      decide (s.1 = A :: ln.lhs) && decide (ln.rhs = .neg A :: s.2)
  | .andL idx A B =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      decide (ln.lhs = .and A B :: s.1.drop 2) &&
      decide (s.1 = A :: B :: s.1.drop 2) && decide (ln.rhs = s.2)
  | .andR idx₁ idx₂ A B =>
      decide (idx₁ < prev.length) && decide (idx₂ < prev.length) &&
      let s₁ := prev.getD idx₁ ([], [])
      let s₂ := prev.getD idx₂ ([], [])
      decide (s₁.1 = ln.lhs) && decide (s₂.1 = ln.lhs) &&
      match ln.rhs with
      | .and A' B' :: Δ =>
          decide (A' = A) && decide (B' = B) &&
          decide (s₁.2 = A :: Δ) && decide (s₂.2 = B :: Δ)
      | _ => false
  | .orL idx₁ idx₂ A B =>
      decide (idx₁ < prev.length) && decide (idx₂ < prev.length) &&
      let s₁ := prev.getD idx₁ ([], [])
      let s₂ := prev.getD idx₂ ([], [])
      decide (s₁.2 = ln.rhs) && decide (s₂.2 = ln.rhs) &&
      match ln.lhs with
      | .or A' B' :: Γ =>
          decide (A' = A) && decide (B' = B) &&
          decide (s₁.1 = A :: Γ) && decide (s₂.1 = B :: Γ)
      | _ => false
  | .orR idx A B =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      decide (ln.lhs = s.1) &&
      decide (ln.rhs = .or A B :: s.2.drop 2) && decide (s.2 = A :: B :: s.2.drop 2)
  | .impL idx₁ idx₂ A B =>
      decide (idx₁ < prev.length) && decide (idx₂ < prev.length) &&
      let s₁ := prev.getD idx₁ ([], [])
      let s₂ := prev.getD idx₂ ([], [])
      match ln.lhs with
      | .imp A' B' :: Γ =>
          decide (A' = A) && decide (B' = B) &&
          decide (s₁.1 = Γ) && decide (s₁.2 = A :: ln.rhs) &&
          decide (s₂.1 = B :: Γ) && decide (s₂.2 = ln.rhs)
      | _ => false
  | .impR idx A B =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      match ln.rhs with
      | .imp A' B' :: Δ =>
          decide (A' = A) && decide (B' = B) &&
          decide (s.1 = A :: ln.lhs) && decide (s.2 = B :: Δ)
      | _ => false
  | .exR idx A B =>
      decide (idx < prev.length) && IsQFree B &&
      let s := prev.getD idx ([], [])
      decide (ln.lhs = s.1) &&
      match ln.rhs with
      | .ex A' :: Δ => decide (A' = A) && decide (s.2 = openQ 0 B A :: Δ)
      | _ => false
  | .exL idx A q =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      match ln.lhs with
      | .ex A' :: Γ =>
          decide (A' = A) && freshForSeq q Γ ln.rhs A &&
          decide (s.1 = openQ 0 (.fvar q) A :: Γ) && decide (s.2 = ln.rhs)
      | _ => false
  | .allL idx A B =>
      decide (idx < prev.length) && IsQFree B &&
      let s := prev.getD idx ([], [])
      decide (ln.rhs = s.2) &&
      match ln.lhs with
      | .all A' :: Γ => decide (A' = A) && decide (s.1 = openQ 0 B A :: Γ)
      | _ => false
  | .allR idx A q =>
      decide (idx < prev.length) &&
      let s := prev.getD idx ([], [])
      match ln.rhs with
      | .all A' :: Δ =>
          decide (A' = A) && freshForSeq q ln.lhs Δ A &&
          decide (s.1 = ln.lhs) && decide (s.2 = openQ 0 (.fvar q) A :: Δ)
      | _ => false
  | .cut idx₁ idx₂ A =>
      decide (idx₁ < prev.length) && decide (idx₂ < prev.length) &&
      cutFormulaAllowed bound A &&
      let s₁ := prev.getD idx₁ ([], [])
      let s₂ := prev.getD idx₂ ([], [])
      decide (s₁.1 = ln.lhs) && decide (s₁.2 = A :: ln.rhs) &&
      decide (s₂.1 = A :: ln.lhs) && decide (s₂.2 = ln.rhs)

/-- Sequential validity checker for a list of `GDAGLine`s. -/
def gDagLinesValid (bound : Option Nat) (prev : List (List QForm × List QForm)) :
    List GDAGLine → Bool
  | [] => true
  | ln :: rest =>
      ln.isValid bound prev && gDagLinesValid bound (prev ++ [(ln.lhs, ln.rhs)]) rest

/-- DAG quantified propositional proof (`GDAGProofBound (some i)` is `G_i`; `none` is full `G`). -/
structure GDAGProofBound (bound : Option Nat) (Γ Δ : List QForm) : Type where
  lines : List GDAGLine
  valid : gDagLinesValid bound [] lines = true
  nonempty : lines ≠ []
  last_eq :
    let last := lines.getD (lines.length - 1) ⟨[], [], .botL⟩
    last.lhs = Γ ∧ last.rhs = Δ

/-- Bounded-rank DAG quantified propositional calculus `G_i`. -/
abbrev GDAGProof (i : Nat) (Γ Δ : List QForm) : Type :=
  GDAGProofBound (some i) Γ Δ

/-- Unbounded-cut DAG quantified propositional calculus `G`. -/
abbrev FullGProof (Γ Δ : List QForm) : Type :=
  GDAGProofBound none Γ Δ

/-- Number of sequent lines in a DAG proof. -/
def gDagStepCount {bound : Option Nat} {Γ Δ : List QForm}
    (π : GDAGProofBound bound Γ Δ) : Nat :=
  π.lines.length

/-- Total syntactic size of a DAG proof (sum of `seqSize` over all lines). -/
def gDagLinesSize : List GDAGLine → Nat
  | [] => 0
  | ln :: rest => seqSize ln.lhs ln.rhs + gDagLinesSize rest

/-- Total syntactic proof size of a `GDAGProofBound`. -/
def gDagSize {bound : Option Nat} {Γ Δ : List QForm}
    (π : GDAGProofBound bound Γ Δ) : Nat :=
  gDagLinesSize π.lines

/-- `gDagLinesSize` distributes over list append. -/
theorem gDagLinesSize_append (l₁ l₂ : List GDAGLine) :
    gDagLinesSize (l₁ ++ l₂) = gDagLinesSize l₁ + gDagLinesSize l₂ := by
  induction l₁ with
  | nil => simp [gDagLinesSize]
  | cons x xs ih => simp only [List.cons_append, gDagLinesSize, ih]; omega

private theorem all_lcQ_of_lineFormulasAllowed {bound : Option Nat} {lhs rhs : List QForm}
    (h : lineFormulasAllowed bound lhs rhs = true) :
    (∀ γ ∈ lhs, lcQ 0 γ = true) ∧ (∀ δ ∈ rhs, lcQ 0 δ = true) := by
  cases bound with
  | none =>
      simp only [lineFormulasAllowed, Bool.and_eq_true, List.all_eq_true] at h
      exact h
  | some i =>
      simp only [lineFormulasAllowed, allSigOrPi, Bool.and_eq_true, List.all_eq_true] at h
      exact ⟨fun γ hγ => lcQ_of_isSigOrPi (h.1 γ hγ), fun δ hδ => lcQ_of_isSigOrPi (h.2 δ hδ)⟩

private abbrev g1 (p : List SeqPair) (i : Nat) : List QForm := (p.getD i ([], [])).1
private abbrev g2 (p : List SeqPair) (i : Nat) : List QForm := (p.getD i ([], [])).2

private def ruleSpec (b : Option Nat) (p : List SeqPair) (l r : List QForm) : GDAGRule → Prop
  | .ax A => A ∈ l ∧ A ∈ r
  | .botL => .bot ∈ l
  | .topR => .top ∈ r
  | .weakenL i A => i < p.length ∧ l = A :: g1 p i ∧ r = g2 p i
  | .weakenR i A => i < p.length ∧ l = g1 p i ∧ r = A :: g2 p i
  | .contractL i A => i < p.length ∧ l = A :: l.tail ∧ g1 p i = A :: A :: l.tail ∧ r = g2 p i
  | .contractR i A => i < p.length ∧ r = A :: r.tail ∧ l = g1 p i ∧ g2 p i = A :: A :: r.tail
  | .exchangeL i g₁ g₂ A B => i < p.length ∧ g1 p i = g₁ ++ A :: B :: g₂ ∧ l = g₁ ++ B :: A :: g₂ ∧ r = g2 p i
  | .exchangeR i d₁ d₂ A B => i < p.length ∧ l = g1 p i ∧ g2 p i = d₁ ++ A :: B :: d₂ ∧ r = d₁ ++ B :: A :: d₂
  | .negL i A => i < p.length ∧ l = .neg A :: g1 p i ∧ g2 p i = A :: r
  | .negR i A => i < p.length ∧ g1 p i = A :: l ∧ r = .neg A :: g2 p i
  | .andL i A B => i < p.length ∧ l = .and A B :: (g1 p i).drop 2 ∧ g1 p i = A :: B :: (g1 p i).drop 2 ∧ r = g2 p i
  | .andR i₁ i₂ A B =>
      i₁ < p.length ∧ i₂ < p.length ∧ r = .and A B :: r.tail ∧
        g1 p i₁ = l ∧ g2 p i₁ = A :: r.tail ∧ g1 p i₂ = l ∧ g2 p i₂ = B :: r.tail
  | .orL i₁ i₂ A B =>
      i₁ < p.length ∧ i₂ < p.length ∧ l = .or A B :: l.tail ∧
        g1 p i₁ = A :: l.tail ∧ g2 p i₁ = r ∧ g1 p i₂ = B :: l.tail ∧ g2 p i₂ = r
  | .orR i A B => i < p.length ∧ l = g1 p i ∧ r = .or A B :: (g2 p i).drop 2 ∧ g2 p i = A :: B :: (g2 p i).drop 2
  | .impL i₁ i₂ A B =>
      i₁ < p.length ∧ i₂ < p.length ∧ l = .imp A B :: l.tail ∧
        g1 p i₁ = l.tail ∧ g2 p i₁ = A :: r ∧ g1 p i₂ = B :: l.tail ∧ g2 p i₂ = r
  | .impR i A B => i < p.length ∧ r = .imp A B :: r.tail ∧ g1 p i = A :: l ∧ g2 p i = B :: r.tail
  | .exR i A B => i < p.length ∧ IsQFree B = true ∧ l = g1 p i ∧ r = .ex A :: r.tail ∧ g2 p i = openQ 0 B A :: r.tail
  | .exL i A q =>
      i < p.length ∧ l = .ex A :: l.tail ∧ freshForSeq q l.tail r A = true ∧
        g1 p i = openQ 0 (.fvar q) A :: l.tail ∧ g2 p i = r
  | .allL i A B =>
      i < p.length ∧ IsQFree B = true ∧ r = g2 p i ∧ l = .all A :: l.tail ∧ g1 p i = openQ 0 B A :: l.tail
  | .allR i A q =>
      i < p.length ∧ r = .all A :: r.tail ∧ freshForSeq q l r.tail A = true ∧
        g1 p i = l ∧ g2 p i = openQ 0 (.fvar q) A :: r.tail
  | .cut i₁ i₂ A =>
      i₁ < p.length ∧ i₂ < p.length ∧ cutFormulaAllowed b A = true ∧
        g1 p i₁ = l ∧ g2 p i₁ = A :: r ∧ g1 p i₂ = A :: l ∧ g2 p i₂ = r

local macro "rs_simp" h:ident : tactic =>
  `(tactic| simp only [ruleSpec, g1, g2, Bool.and_eq_true, and_assoc, decide_eq_true_eq] at $h ⊢)
local macro "nk" h:term : tactic => `(tactic| exact absurd $h (by simp))

private theorem isValid_ruleSpec {b : Option Nat} {p : List SeqPair} {l r : List QForm}
    {rl : GDAGRule} (hv : (GDAGLine.mk l r rl).isValid b p = true) : ruleSpec b p l r rl := by
  have h := (Bool.and_eq_true _ _ |>.mp (by simpa only [GDAGLine.isValid] using hv)).2
  cases rl with
  | ax _ => simpa only [ruleSpec, Bool.and_eq_true, decide_eq_true_eq] using h
  | botL | topR => dsimp only [ruleSpec]; exact of_decide_eq_true h
  | weakenL _ _ | weakenR _ _ | exchangeL _ _ _ _ _ | exchangeR _ _ _ _ _
  | negL _ _ | negR _ _ | andL _ _ _ | orR _ _ _ | cut _ _ _ => rs_simp h; exact h
  | contractL _ _ =>
      rcases l with _ | ⟨_, _⟩
      · nk h
      · rs_simp h; rcases h with ⟨h1, rfl, hr⟩; exact ⟨h1, rfl, hr⟩
  | contractR _ _ =>
      rcases r with _ | ⟨_, _⟩
      · nk h
      · rs_simp h; rcases h with ⟨h1, rfl, hr⟩; exact ⟨h1, rfl, hr⟩
  | andR _ _ _ _ =>
      rcases r with _ | ⟨f, _⟩ <;> [nk h; (cases f with
        | and _ _ => rs_simp h; rcases h with ⟨h1, h2, h3, h4, rfl, rfl, hr⟩; exact ⟨h1, h2, rfl, h3, hr.1, h4, hr.2⟩
        | _ => nk h)]
  | orL _ _ _ _ =>
      rcases l with _ | ⟨f, _⟩ <;> [nk h; (cases f with
        | or _ _ => rs_simp h; rcases h with ⟨h1, h2, h3, h4, rfl, rfl, hr⟩; exact ⟨h1, h2, rfl, hr.1, h3, hr.2, h4⟩
        | _ => nk h)]
  | impL _ _ _ _ =>
      rcases l with _ | ⟨f, _⟩ <;> [nk h; (cases f with
        | imp _ _ => rs_simp h; rcases h with ⟨h1, h2, rfl, rfl, hr⟩; exact ⟨h1, h2, rfl, hr⟩
        | _ => nk h)]
  | impR _ _ _ =>
      rcases r with _ | ⟨f, _⟩ <;> [nk h; (cases f with
        | imp _ _ => rs_simp h; rcases h with ⟨h1, rfl, rfl, hr⟩; exact ⟨h1, rfl, hr⟩
        | _ => nk h)]
  | exR _ _ _ =>
      rcases r with _ | ⟨f, _⟩ <;> [nk h; (cases f with
        | ex _ => rs_simp h; rcases h with ⟨h1, h2, h3, rfl, hr⟩; exact ⟨h1, h2, h3, rfl, hr⟩
        | _ => nk h)]
  | exL _ _ _ =>
      rcases l with _ | ⟨f, _⟩ <;> [nk h; (cases f with
        | ex _ => rs_simp h; rcases h with ⟨h1, rfl, hr⟩; exact ⟨h1, rfl, hr⟩
        | _ => nk h)]
  | allL _ _ _ =>
      rcases l with _ | ⟨f, _⟩ <;> [nk h; (cases f with
        | all _ => rs_simp h; rcases h with ⟨h1, h2, h3, rfl, hr⟩; exact ⟨h1, h2, h3, rfl, hr⟩
        | _ => nk h)]
  | allR _ _ _ =>
      rcases r with _ | ⟨f, _⟩ <;> [nk h; (cases f with
        | all _ => rs_simp h; rcases h with ⟨h1, rfl, hr⟩; exact ⟨h1, rfl, hr⟩
        | _ => nk h)]

private theorem gDagLine_sound {bound : Option Nat} {prev : List SeqPair}
    {ln : GDAGLine} (hval : ln.isValid bound prev = true)
    (hprev : ∀ k < prev.length,
      (∀ γ ∈ (prev.getD k ([], [])).1, lcQ 0 γ = true) ∧
      (∀ δ ∈ (prev.getD k ([], [])).2, lcQ 0 δ = true) ∧
      SeqValid (prev.getD k ([], [])).1 (prev.getD k ([], [])).2) :
    (∀ γ ∈ ln.lhs, lcQ 0 γ = true) ∧ (∀ δ ∈ ln.rhs, lcQ 0 δ = true) ∧ SeqValid ln.lhs ln.rhs := by
  have hlc := all_lcQ_of_lineFormulasAllowed
    (andMp (by simpa only [GDAGLine.isValid] using hval)).1
  refine ⟨hlc.1, hlc.2, ?_⟩
  rcases ln with ⟨lhs, rhs, rule⟩
  dsimp only at hlc ⊢
  have hs := isValid_ruleSpec hval
  let sv : ∀ k < prev.length, SeqValid (g1 prev k) (g2 prev k) := fun k hk => (hprev k hk).2.2
  cases rule with
  | ax A => exact fun _ hΓ => ⟨A, hs.2, hΓ A hs.1⟩
  | botL => exact fun _ hΓ => Bool.noConfusion (hΓ .bot hs)
  | topR => exact fun _ _ => ⟨.top, hs, rfl⟩
  | weakenL idx _ => exact fun ρ hΓ => (hs.2.2 ▸ sv idx hs.1) ρ (forall_tail (hs.2.1 ▸ hΓ))
  | weakenR idx _ =>
      exact fun ρ hΓ => let ⟨δ, hm, hv⟩ := (hs.2.1 ▸ sv idx hs.1) ρ hΓ; ⟨δ, hs.2.2 ▸ mem_cons_of_mem _ hm, hv⟩
  | contractL idx _ =>
      exact fun ρ hΓ => (hs.2.2.1 ▸ hs.2.2.2 ▸ sv idx hs.1) ρ
        (forall_cons_of ((hs.2.1 ▸ hΓ) _ mem_cons_self) (hs.2.1 ▸ hΓ))
  | contractR idx _ =>
      exact fun ρ hΓ => let ⟨δ, hm, hv⟩ := (hs.2.2.1 ▸ hs.2.2.2 ▸ sv idx hs.1) ρ hΓ
      hs.2.1 ▸ (List.mem_cons.mp hm).elim (fun e => ⟨_, mem_cons_self, e ▸ hv⟩) (fun hm' => ⟨δ, hm', hv⟩)
  | exchangeL idx _ _ _ _ =>
      exact fun ρ hΓ => (hs.2.1 ▸ hs.2.2.2 ▸ sv idx hs.1) ρ fun γ hγ => (hs.2.2.1 ▸ hΓ) γ (mem_swap hγ)
  | exchangeR idx _ _ _ _ =>
      exact fun ρ hΓ => let ⟨δ, hm, hv⟩ := (hs.2.1 ▸ hs.2.2.1 ▸ sv idx hs.1) ρ hΓ; ⟨δ, hs.2.2.2 ▸ mem_swap hm, hv⟩
  | negL idx _ => exact hs.2.1 ▸ seqValid_negL (hs.2.2 ▸ sv idx hs.1)
  | negR idx _ => exact hs.2.2 ▸ seqValid_negR (hs.2.1 ▸ sv idx hs.1)
  | andL idx _ _ => exact hs.2.1 ▸ seqValid_andL (hs.2.2.1 ▸ hs.2.2.2 ▸ sv idx hs.1)
  | andR i₁ i₂ _ _ =>
      obtain ⟨h1, h2, hr, l1, r1, l2, r2⟩ := hs
      exact hr ▸ seqValid_andR (l1 ▸ r1 ▸ sv i₁ h1) (l2 ▸ r2 ▸ sv i₂ h2)
  | orL i₁ i₂ _ _ =>
      obtain ⟨h1, h2, hl, l1, r1, l2, r2⟩ := hs
      exact hl ▸ seqValid_orL (l1 ▸ r1 ▸ sv i₁ h1) (l2 ▸ r2 ▸ sv i₂ h2)
  | orR idx _ _ => exact hs.2.2.1 ▸ seqValid_orR (hs.2.1 ▸ hs.2.2.2 ▸ sv idx hs.1)
  | impL i₁ i₂ _ _ =>
      obtain ⟨h1, h2, hl, l1, r1, l2, r2⟩ := hs
      exact hl ▸ seqValid_impL (l1 ▸ r1 ▸ sv i₁ h1) (l2 ▸ r2 ▸ sv i₂ h2)
  | impR idx _ _ => exact hs.2.1 ▸ seqValid_impR (hs.2.2.1 ▸ hs.2.2.2 ▸ sv idx hs.1)
  | exR idx _ _ =>
      exact hs.2.2.2.1 ▸ seqValid_exR (lcQ_qf hs.2.1) (hlc.2 (.ex _) (hs.2.2.2.1.symm ▸ mem_cons_self))
        (hs.2.2.1 ▸ hs.2.2.2.2 ▸ sv idx hs.1)
  | exL idx _ _ =>
      exact hs.2.1 ▸ seqValid_exL (hlc.1 (.ex _) (hs.2.1.symm ▸ mem_cons_self)) hs.2.2.1
        (hs.2.2.2.1 ▸ hs.2.2.2.2 ▸ sv idx hs.1)
  | allL idx _ _ =>
      exact hs.2.2.2.1 ▸ seqValid_allL (lcQ_qf hs.2.1) (hlc.1 (.all _) (hs.2.2.2.1.symm ▸ mem_cons_self))
        (hs.2.2.2.2 ▸ hs.2.2.1 ▸ sv idx hs.1)
  | allR idx _ _ =>
      exact hs.2.1 ▸ seqValid_allR (hlc.2 (.all _) (hs.2.1.symm ▸ mem_cons_self)) hs.2.2.1
        (hs.2.2.2.1 ▸ hs.2.2.2.2 ▸ sv idx hs.1)
  | cut i₁ i₂ _ =>
      obtain ⟨h1, h2, _, l1, r1, l2, r2⟩ := hs
      exact seqValid_cut (l1 ▸ r1 ▸ sv i₁ h1) (l2 ▸ r2 ▸ sv i₂ h2)

private theorem getD_append_singleton {α : Type} (xs : List α) (x d : α) {k : Nat}
    (hk : k < (xs ++ [x]).length) :
    (xs ++ [x]).getD k d = if k < xs.length then xs.getD k d else x := by
  rw [List.length_append, List.length_singleton] at hk
  by_cases hlt : k < xs.length
  · simp only [hlt, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
  · have heq : k = xs.length := by omega
    subst heq
    simp only [Nat.lt_irrefl, ↓reduceIte, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]

private theorem gDagLines_sound_inv (bound : Option Nat) :
    ∀ (lines : List GDAGLine) (prev : List SeqPair),
      gDagLinesValid bound prev lines = true →
      (∀ k < prev.length,
        (∀ γ ∈ (prev.getD k ([], [])).1, lcQ 0 γ = true) ∧
        (∀ δ ∈ (prev.getD k ([], [])).2, lcQ 0 δ = true) ∧
        SeqValid (prev.getD k ([], [])).1 (prev.getD k ([], [])).2) →
      ∀ k < lines.length,
        let ln := lines.getD k ⟨[], [], .botL⟩
        (∀ γ ∈ ln.lhs, lcQ 0 γ = true) ∧ (∀ δ ∈ ln.rhs, lcQ 0 δ = true) ∧
          SeqValid ln.lhs ln.rhs := by
  intro lines; induction lines with
  | nil => intro _ _ _ _ hk; exact False.elim (Nat.not_lt_zero _ hk)
  | cons ln rest ih =>
      intro prev hv hp k hk
      simp only [gDagLinesValid, Bool.and_eq_true] at hv
      have hln := gDagLine_sound hv.1 hp
      cases k with
      | zero => exact hln
      | succ k' =>
          refine ih (prev ++ [(ln.lhs, ln.rhs)]) hv.2 (fun j hj => ?_) k'
            (by simp only [List.length_cons] at hk; omega)
          rw [getD_append_singleton _ _ _ hj]; split <;> [exact hp j ‹_›; exact hln]

/-- Soundness of DAG quantified propositional calculus `G` and `G_i` (`gDagProof_sound`,
`[propext, Quot.sound]`, choice-free). -/
theorem gDagProof_sound {bound : Option Nat} {Γ Δ : List QForm}
    (π : GDAGProofBound bound Γ Δ) : SeqValid Γ Δ := by
  have hpos : 0 < π.lines.length := List.length_pos_of_ne_nil π.nonempty
  have hlast := gDagLines_sound_inv bound π.lines [] π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h)) (π.lines.length - 1) (by omega)
  have heq := π.last_eq
  dsimp only at hlast heq
  rw [heq.1, heq.2] at hlast
  exact hlast.2.2

/-- Cons unfolding for `allSigOrPi`. -/
theorem allSigOrPi_cons {i : Nat} {A : QForm} {l : List QForm} :
    allSigOrPi i (A :: l) = (isSigOrPi i A && allSigOrPi i l) := rfl

/-- Append unfolding for `allSigOrPi`. -/
theorem allSigOrPi_append {i : Nat} {l₁ l₂ : List QForm} :
    allSigOrPi i (l₁ ++ l₂) = (allSigOrPi i l₁ && allSigOrPi i l₂) := by
  simp only [allSigOrPi, List.all_append]

private theorem isSigOrPi_neg_iff {i : Nat} (A : QForm) :
    isSigOrPi i (.neg A) = isSigOrPi i A := by
  simp only [isSigOrPi, isSigmaQ_neg, isPiQ_neg, Bool.or_comm]

private theorem isSigOrPi_and_iff {i : Nat} (A B : QForm) :
    isSigOrPi i (.and A B) = true → isSigOrPi i A = true ∧ isSigOrPi i B = true := by
  cases i with
  | zero =>
      simp only [isSigOrPi_zero, IsQFree, noQuant, lcQ, Bool.and_eq_true]
      exact fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  | succ _ =>
      simp only [isSigOrPi, IsSigmaQ, IsPiQ, hasSigmaRank, hasPiRank, hasRankPair,
        hasSigmaStep, hasPiStep, lcQ, Bool.or_eq_true, Bool.and_eq_true]
      rintro (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩) <;>
        [exact ⟨Or.inl ⟨h1, h3⟩, Or.inl ⟨h2, h4⟩⟩; exact ⟨Or.inr ⟨h1, h3⟩, Or.inr ⟨h2, h4⟩⟩]

private theorem isSigOrPi_or_iff {i : Nat} (A B : QForm) :
    isSigOrPi i (.or A B) = true → isSigOrPi i A = true ∧ isSigOrPi i B = true := by
  cases i with
  | zero =>
      simp only [isSigOrPi_zero, IsQFree, noQuant, lcQ, Bool.and_eq_true]
      exact fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  | succ _ =>
      simp only [isSigOrPi, IsSigmaQ, IsPiQ, hasSigmaRank, hasPiRank, hasRankPair,
        hasSigmaStep, hasPiStep, lcQ, Bool.or_eq_true, Bool.and_eq_true]
      rintro (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩) <;>
        [exact ⟨Or.inl ⟨h1, h3⟩, Or.inl ⟨h2, h4⟩⟩; exact ⟨Or.inr ⟨h1, h3⟩, Or.inr ⟨h2, h4⟩⟩]

private theorem isSigOrPi_imp_iff {i : Nat} (A B : QForm) :
    isSigOrPi i (.imp A B) = true → isSigOrPi i A = true ∧ isSigOrPi i B = true := by
  cases i with
  | zero =>
      simp only [isSigOrPi_zero, IsQFree, noQuant, lcQ, Bool.and_eq_true]
      exact fun h => ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  | succ _ =>
      simp only [isSigOrPi, IsSigmaQ, IsPiQ, hasSigmaRank, hasPiRank, hasRankPair,
        hasSigmaStep, hasPiStep, lcQ, Bool.or_eq_true, Bool.and_eq_true]
      rintro (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩) <;>
        [exact ⟨Or.inr ⟨h1, h3⟩, Or.inl ⟨h2, h4⟩⟩; exact ⟨Or.inl ⟨h1, h3⟩, Or.inr ⟨h2, h4⟩⟩]

private theorem isSigOrPi_openQ_ex {i : Nat} {A B : QForm}
    (hA : isSigOrPi i (.ex A) = true) (hB : IsQFree B = true) :
    isSigOrPi i (openQ 0 B A) = true := by
  cases i with
  | zero => exact Bool.noConfusion hA
  | succ i' =>
      rcases Bool.or_eq_true _ _ |>.mp hA with hs | hp
      · exact orMpr (Or.inl (isSigmaQ_openQ_ex hs hB))
      · cases i' with
        | zero => exact Bool.noConfusion hp
        | succ _ => exact orMpr (Or.inr (isSigmaQ_to_isPiQ_succ _ (isSigmaQ_openQ_ex hp hB)))

private theorem isSigOrPi_openQ_all {i : Nat} {A B : QForm}
    (hA : isSigOrPi i (.all A) = true) (hB : IsQFree B = true) :
    isSigOrPi i (openQ 0 B A) = true := by
  cases i with
  | zero => exact Bool.noConfusion hA
  | succ i' =>
      rcases Bool.or_eq_true _ _ |>.mp hA with hs | hp
      · cases i' with
        | zero => exact Bool.noConfusion hs
        | succ _ => exact orMpr (Or.inl (isPiQ_to_isSigmaQ_succ _ (isPiQ_openQ_all hs hB)))
      · exact orMpr (Or.inr (isPiQ_openQ_all hp hB))

/-- Shift all premise indices in a `GDAGRule` upward by `off`. -/
def shiftRuleIndices (off : Nat) : GDAGRule → GDAGRule
  | .ax A => .ax A
  | .botL => .botL
  | .topR => .topR
  | .weakenL idx A => .weakenL (off + idx) A
  | .weakenR idx A => .weakenR (off + idx) A
  | .contractL idx A => .contractL (off + idx) A
  | .contractR idx A => .contractR (off + idx) A
  | .exchangeL idx Γ₁ Γ₂ A B => .exchangeL (off + idx) Γ₁ Γ₂ A B
  | .exchangeR idx Δ₁ Δ₂ A B => .exchangeR (off + idx) Δ₁ Δ₂ A B
  | .negL idx A => .negL (off + idx) A
  | .negR idx A => .negR (off + idx) A
  | .andL idx A B => .andL (off + idx) A B
  | .andR i₁ i₂ A B => .andR (off + i₁) (off + i₂) A B
  | .orL i₁ i₂ A B => .orL (off + i₁) (off + i₂) A B
  | .orR idx A B => .orR (off + idx) A B
  | .impL i₁ i₂ A B => .impL (off + i₁) (off + i₂) A B
  | .impR idx A B => .impR (off + idx) A B
  | .exR idx A B => .exR (off + idx) A B
  | .exL idx A q => .exL (off + idx) A q
  | .allL idx A B => .allL (off + idx) A B
  | .allR idx A q => .allR (off + idx) A q
  | .cut i₁ i₂ A => .cut (off + i₁) (off + i₂) A

/-- Shift all premise indices in a `GDAGLine` upward by `off`. -/
def shiftLineIndices (off : Nat) (ln : GDAGLine) : GDAGLine :=
  ⟨ln.lhs, ln.rhs, shiftRuleIndices off ln.rule⟩

private theorem shiftRule_isValid (bound : Option Nat) (pref prev : List SeqPair)
    (ln : GDAGLine) (hv : ln.isValid bound prev = true) :
    (shiftLineIndices pref.length ln).isValid bound (pref ++ prev) = true := by
  have hget : ∀ idx, (pref ++ prev).getD (pref.length + idx) ([], []) = prev.getD idx ([], []) := fun idx => by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have hlt : ∀ idx < prev.length, pref.length + idx < (pref ++ prev).length := fun idx _ => by
    rw [List.length_append]; omega
  simp only [shiftLineIndices, GDAGLine.isValid, Bool.and_eq_true] at hv ⊢
  refine ⟨hv.1, ?_⟩
  have hr := hv.2
  cases hrule : ln.rule with
  | ax _ | botL | topR => rw [hrule] at hr; exact hr
  | weakenL idx _ | weakenR idx _ | contractL idx _ | contractR idx _
  | exchangeL idx _ _ _ _ | exchangeR idx _ _ _ _ | negL idx _ | negR idx _
  | andL idx _ _ | orR idx _ _ | impR idx _ _ | exR idx _ _ | exL idx _ _
  | allL idx _ _ | allR idx _ _ =>
      rw [hrule] at hr
      have hi : idx < prev.length := by
        have h' := hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at h'; exact h'.1
      simp only [shiftRuleIndices, hget] at hr ⊢
      simp only [hlt idx hi, hi, decide_true, Bool.true_and] at hr ⊢; exact hr
  | andR i₁ i₂ _ _ | orL i₁ i₂ _ _ | impL i₁ i₂ _ _ | cut i₁ i₂ _ =>
      rw [hrule] at hr
      have h' := hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at h'
      simp only [shiftRuleIndices, hget] at hr ⊢
      simp only [hlt i₁ h'.1, hlt i₂ h'.2.1, h'.1, h'.2.1, decide_true, Bool.true_and, Bool.and_self] at hr ⊢
      exact hr

/-- Shifting a valid `GDAGLine` block by `pref.length` preserves validity after prefix `pref`. -/
theorem gDagLinesValid_shift_append (bound : Option Nat) (pref prev : List SeqPair) :
    ∀ lines : List GDAGLine, gDagLinesValid bound prev lines = true →
      gDagLinesValid bound (pref ++ prev) (lines.map (shiftLineIndices pref.length)) = true
  | [], _ => rfl
  | ln :: rest, hv => by
      simp only [gDagLinesValid, Bool.and_eq_true, List.map_cons] at hv ⊢
      refine ⟨shiftRule_isValid bound pref prev ln hv.1, ?_⟩
      have hih := gDagLinesValid_shift_append bound pref (prev ++ [(ln.lhs, ln.rhs)]) rest hv.2
      simpa only [List.append_assoc, shiftLineIndices] using hih

/-- `gDagLinesValid` distributes over list append. -/
theorem gDagLinesValid_append (bound : Option Nat) (prev : List SeqPair) (l₁ l₂ : List GDAGLine) :
    gDagLinesValid bound prev (l₁ ++ l₂) =
      (gDagLinesValid bound prev l₁ &&
        gDagLinesValid bound (prev ++ l₁.map (fun x => (x.lhs, x.rhs))) l₂) := by
  induction l₁ generalizing prev with
  | nil => simp only [List.nil_append, gDagLinesValid, List.map_nil, List.append_nil, Bool.true_and]
  | cons ln rest ih =>
      simp only [List.cons_append, gDagLinesValid, Bool.and_assoc, List.map_cons]
      rw [ih (prev ++ [(ln.lhs, ln.rhs)])]
      simp only [List.append_assoc, List.singleton_append]

/-- Shifting premise indices preserves `gDagLinesSize` identically. -/
theorem gDagLinesSize_map_shift (off : Nat) (lines : List GDAGLine) :
    gDagLinesSize (lines.map (shiftLineIndices off)) = gDagLinesSize lines := by
  induction lines with
  | nil => rfl
  | cons ln rest ih => simp only [List.map_cons, shiftLineIndices, gDagLinesSize, ih]

private def gdlU (lhs rhs : List QForm) (l : List GDAGLine) (mk : Nat → GDAGRule) : List GDAGLine :=
  l ++ [⟨lhs, rhs, mk (l.length - 1)⟩]

private def gdlB (lhs rhs : List QForm) (l₁ l₂ : List GDAGLine) (mk : Nat → Nat → GDAGRule) :
    List GDAGLine :=
  l₁ ++ l₂.map (shiftLineIndices l₁.length) ++
    [⟨lhs, rhs, mk (l₁.length - 1) (l₁.length + (l₂.length - 1))⟩]

private theorem snoc_ne_last (xs : List GDAGLine) (lhs rhs : List QForm) (r : GDAGRule) :
    xs ++ [(⟨lhs, rhs, r⟩ : GDAGLine)] ≠ [] ∧
    let z := (xs ++ [(⟨lhs, rhs, r⟩ : GDAGLine)]).getD
      ((xs ++ [(⟨lhs, rhs, r⟩ : GDAGLine)]).length - 1) ⟨[], [], .botL⟩
    z.lhs = lhs ∧ z.rhs = rhs := by
  refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_⟩
  rw [List.getD_eq_getElem?_getD, List.length_append, List.length_singleton, Nat.add_sub_cancel,
    List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  exact ⟨rfl, rfl⟩

private abbrev linePairs (l : List GDAGLine) : List SeqPair :=
  l.map (fun x => (x.lhs, x.rhs))

private abbrev binPairs (l₁ l₂ : List GDAGLine) : List SeqPair :=
  linePairs l₁ ++ linePairs (l₂.map (shiftLineIndices l₁.length))

private theorem linePairs_getD {l : List GDAGLine} {k : Nat} (hk : k < l.length) :
    (linePairs l).getD k ([], []) = ((l.getD k ⟨[], [], .botL⟩).lhs, (l.getD k ⟨[], [], .botL⟩).rhs) := by
  simp only [linePairs, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk,
    Option.map_some, Option.getD_some]

private theorem gdlU_valid_raw {i : Nat} {lhs rhs Γ Δ : List QForm} {l : List GDAGLine}
    (hv : gDagLinesValid (some i) [] l = true) (hne : l ≠ [])
    (hlast : (l.getD (l.length - 1) ⟨[], [], .botL⟩).lhs = Γ ∧
      (l.getD (l.length - 1) ⟨[], [], .botL⟩).rhs = Δ)
    (mk : Nat → GDAGRule)
    (hmk : ∀ idx, idx < (linePairs l).length → (linePairs l).getD idx ([], []) = (Γ, Δ) →
      (GDAGLine.mk lhs rhs (mk idx)).isValid (some i) (linePairs l) = true) :
    gDagLinesValid (some i) [] (gdlU lhs rhs l mk) = true := by
  have hlt : l.length - 1 < l.length := Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.zero_lt_one
  have hs : (linePairs l).getD (l.length - 1) ([], []) = (Γ, Δ) :=
    (linePairs_getD hlt).trans (Prod.ext hlast.1 hlast.2)
  simpa only [gdlU, gDagLinesValid_append, hv, Bool.true_and, gDagLinesValid, Bool.and_true,
    List.nil_append] using hmk _ (by simpa only [List.length_map] using hlt) hs

private theorem gdlB_valid_raw {i : Nat} {lhs rhs Γ₁ Δ₁ Γ₂ Δ₂ : List QForm} {l₁ l₂ : List GDAGLine}
    (hv₁ : gDagLinesValid (some i) [] l₁ = true) (hne₁ : l₁ ≠ [])
    (hl₁ : (l₁.getD (l₁.length - 1) ⟨[], [], .botL⟩).lhs = Γ₁ ∧
      (l₁.getD (l₁.length - 1) ⟨[], [], .botL⟩).rhs = Δ₁)
    (hv₂ : gDagLinesValid (some i) [] l₂ = true) (hne₂ : l₂ ≠ [])
    (hl₂ : (l₂.getD (l₂.length - 1) ⟨[], [], .botL⟩).lhs = Γ₂ ∧
      (l₂.getD (l₂.length - 1) ⟨[], [], .botL⟩).rhs = Δ₂)
    (mk : Nat → Nat → GDAGRule)
    (hmk : ∀ idx₁ idx₂, idx₁ < l₁.length → idx₂ < l₂.length →
      (binPairs l₁ l₂).getD idx₁ ([], []) = (Γ₁, Δ₁) →
      (binPairs l₁ l₂).getD (l₁.length + idx₂) ([], []) = (Γ₂, Δ₂) →
      (GDAGLine.mk lhs rhs (mk idx₁ (l₁.length + idx₂))).isValid (some i) (binPairs l₁ l₂) = true) :
    gDagLinesValid (some i) [] (gdlB lhs rhs l₁ l₂ mk) = true := by
  let off := l₁.length; let idx₁ := l₁.length - 1
  have hlt1 : idx₁ < l₁.length := Nat.sub_lt (List.length_pos_of_ne_nil hne₁) Nat.zero_lt_one
  have hlt2 : l₂.length - 1 < l₂.length := Nat.sub_lt (List.length_pos_of_ne_nil hne₂) Nat.zero_lt_one
  let prev₁ := linePairs l₁; let prev₂ := linePairs (l₂.map (shiftLineIndices off))
  have hs1 : (prev₁ ++ prev₂).getD idx₁ ([], []) = (Γ₁, Δ₁) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp only [prev₁, List.length_map]; exact hlt1),
      ← List.getD_eq_getElem?_getD]
    exact (linePairs_getD hlt1).trans (Prod.ext hl₁.1 hl₁.2)
  have hs2 : (prev₁ ++ prev₂).getD (off + (l₂.length - 1)) ([], []) = (Γ₂, Δ₂) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp only [prev₁, off, List.length_map]; omega),
      show off + (l₂.length - 1) - prev₁.length = l₂.length - 1 by
        simp only [prev₁, off, List.length_map, Nat.add_sub_cancel_left],
      ← List.getD_eq_getElem?_getD]
    have h2a := hl₂.1; have h2b := hl₂.2
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some] at h2a h2b
    simpa only [prev₂, linePairs, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hlt2, Option.map_some, Option.getD_some, shiftLineIndices] using Prod.ext h2a h2b
  rw [gdlB, List.append_assoc, gDagLinesValid_append, hv₁, Bool.true_and]
  have hsh := gDagLinesValid_shift_append (some i) prev₁ [] l₂ hv₂
  simp only [List.append_nil, show prev₁.length = off from List.length_map _] at hsh
  rw [gDagLinesValid_append]; simp only [List.nil_append]
  change (gDagLinesValid (some i) prev₁ (l₂.map (shiftLineIndices off)) && _) = true
  rw [hsh, Bool.true_and]; simp only [gDagLinesValid, Bool.and_true]
  simpa only [prev₁, prev₂, binPairs, off, List.map_append] using hmk idx₁ (l₂.length - 1) hlt1 hlt2 hs1 hs2

/-- Append one unary rule line to a `GDAGProof i`. -/
def gDagAppendUnary {i : Nat} (lhs rhs : List QForm) (hL : allSigOrPi i lhs = true)
    (hR : allSigOrPi i rhs = true) {Γ Δ : List QForm} (p : GDAGProof i Γ Δ)
    (mkRule : Nat → GDAGRule)
    (hmk : ∀ idx, idx < p.lines.length → (linePairs p.lines).getD idx ([], []) = (Γ, Δ) →
      (GDAGLine.mk lhs rhs (mkRule idx)).isValid (some i) (linePairs p.lines) = true) :
    GDAGProof i lhs rhs :=
  { lines := gdlU lhs rhs p.lines mkRule
    valid := by
      have _ := hL; have _ := hR
      exact gdlU_valid_raw p.valid p.nonempty p.last_eq mkRule fun idx hlt hs =>
        hmk idx (by simpa only [List.length_map] using hlt) hs
    nonempty := (snoc_ne_last p.lines lhs rhs _).1
    last_eq := (snoc_ne_last p.lines lhs rhs _).2 }

/-- Combine two `GDAGProof i` derivations with a binary rule line. -/
def gDagAppendBinary {i : Nat} (lhs rhs : List QForm) (hL : allSigOrPi i lhs = true)
    (hR : allSigOrPi i rhs = true) {Γ₁ Δ₁ Γ₂ Δ₂ : List QForm}
    (p₁ : GDAGProof i Γ₁ Δ₁) (p₂ : GDAGProof i Γ₂ Δ₂)
    (mkRule : Nat → Nat → GDAGRule)
    (hmk : ∀ idx₁ idx₂, idx₁ < p₁.lines.length → idx₂ < p₂.lines.length →
      (binPairs p₁.lines p₂.lines).getD idx₁ ([], []) = (Γ₁, Δ₁) →
      (binPairs p₁.lines p₂.lines).getD (p₁.lines.length + idx₂) ([], []) = (Γ₂, Δ₂) →
      (GDAGLine.mk lhs rhs (mkRule idx₁ (p₁.lines.length + idx₂))).isValid (some i)
        (binPairs p₁.lines p₂.lines) = true) :
    GDAGProof i lhs rhs :=
  { lines := gdlB lhs rhs p₁.lines p₂.lines mkRule
    valid := by
      have _ := hL; have _ := hR
      exact gdlB_valid_raw p₁.valid p₁.nonempty p₁.last_eq p₂.valid p₂.nonempty p₂.last_eq mkRule hmk
    nonempty := (snoc_ne_last (p₁.lines ++ p₂.lines.map (shiftLineIndices p₁.lines.length)) lhs rhs _).1
    last_eq := (snoc_ne_last (p₁.lines ++ p₂.lines.map (shiftLineIndices p₁.lines.length)) lhs rhs _).2 }

private def gStarToGDagLines {i : Nat} : ∀ {Γ Δ : List QForm}, GStarProof i Γ Δ → List GDAGLine
  | Γ, Δ, .ax A _ _ => [⟨Γ, Δ, .ax A⟩]
  | Γ, Δ, .botL _ => [⟨Γ, Δ, .botL⟩]
  | Γ, Δ, .topR _ => [⟨Γ, Δ, .topR⟩]
  | _, Δ, .weakenL (Γ := Γ') A d => gdlU (A :: Γ') Δ (gStarToGDagLines d) (.weakenL · A)
  | Γ, _, .weakenR (Δ := Δ') A d => gdlU Γ (A :: Δ') (gStarToGDagLines d) (.weakenR · A)
  | _, Δ, .contractL (Γ := Γ') A d => gdlU (A :: Γ') Δ (gStarToGDagLines d) (.contractL · A)
  | Γ, _, .contractR (Δ := Δ') A d => gdlU Γ (A :: Δ') (gStarToGDagLines d) (.contractR · A)
  | _, Δ, .exchangeL (Γ₁ := Γ₁) (Γ₂ := Γ₂) A B d =>
      gdlU (Γ₁ ++ B :: A :: Γ₂) Δ (gStarToGDagLines d) (.exchangeL · Γ₁ Γ₂ A B)
  | Γ, _, .exchangeR (Δ₁ := Δ₁) (Δ₂ := Δ₂) A B d =>
      gdlU Γ (Δ₁ ++ B :: A :: Δ₂) (gStarToGDagLines d) (.exchangeR · Δ₁ Δ₂ A B)
  | _, Δ, .negL (Γ := Γ') A d => gdlU (.neg A :: Γ') Δ (gStarToGDagLines d) (.negL · A)
  | Γ, _, .negR (Δ := Δ') A d => gdlU Γ (.neg A :: Δ') (gStarToGDagLines d) (.negR · A)
  | _, Δ, .andL (Γ := Γ') A B d => gdlU (.and A B :: Γ') Δ (gStarToGDagLines d) (.andL · A B)
  | Γ, _, .andR (Δ := Δ') A B d₁ d₂ =>
      gdlB Γ (.and A B :: Δ') (gStarToGDagLines d₁) (gStarToGDagLines d₂) (.andR · · A B)
  | _, Δ, .orL (Γ := Γ') A B d₁ d₂ =>
      gdlB (.or A B :: Γ') Δ (gStarToGDagLines d₁) (gStarToGDagLines d₂) (.orL · · A B)
  | Γ, _, .orR (Δ := Δ') A B d => gdlU Γ (.or A B :: Δ') (gStarToGDagLines d) (.orR · A B)
  | _, Δ, .impL (Γ := Γ') A B d₁ d₂ =>
      gdlB (.imp A B :: Γ') Δ (gStarToGDagLines d₁) (gStarToGDagLines d₂) (.impL · · A B)
  | Γ, _, .impR (Δ := Δ') A B d => gdlU Γ (.imp A B :: Δ') (gStarToGDagLines d) (.impR · A B)
  | Γ, _, .exR (Δ := Δ') A B _ d => gdlU Γ (.ex A :: Δ') (gStarToGDagLines d) (.exR · A B)
  | _, Δ, .exL (Γ := Γ') A q _ d => gdlU (.ex A :: Γ') Δ (gStarToGDagLines d) (.exL · A q)
  | _, Δ, .allL (Γ := Γ') A B _ d => gdlU (.all A :: Γ') Δ (gStarToGDagLines d) (.allL · A B)
  | Γ, _, .allR (Δ := Δ') A q _ d => gdlU Γ (.all A :: Δ') (gStarToGDagLines d) (.allR · A q)
  | Γ, Δ, .cut A _ d₁ d₂ =>
      gdlB Γ Δ (gStarToGDagLines d₁) (gStarToGDagLines d₂) (.cut · · A)

private theorem gStarToGDagLines_ne_and_last {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ) :
    gStarToGDagLines d ≠ [] ∧
    let z := (gStarToGDagLines d).getD ((gStarToGDagLines d).length - 1) ⟨[], [], .botL⟩
    z.lhs = Γ ∧ z.rhs = Δ := by
  cases d <;> simp only [gStarToGDagLines, gdlU, gdlB]
  · exact ⟨List.cons_ne_nil _ _, rfl, rfl⟩
  · exact ⟨List.cons_ne_nil _ _, rfl, rfl⟩
  · exact ⟨List.cons_ne_nil _ _, rfl, rfl⟩
  all_goals exact snoc_ne_last _ _ _ _

local macro "okU" : tactic => `(tactic| exact fun _ hlt hs => by
    simp only [GDAGLine.isValid, lineFormulasAllowed, List.drop, decide_true, Bool.and_self, *])
local macro "okB" : tactic => `(tactic| exact fun _ _ hi1 hi2 hs1 hs2 => by
    simp only [GDAGLine.isValid, lineFormulasAllowed, cutFormulaAllowed, decide_true, Bool.and_self, *])

private theorem gdlU_valid {i : Nat} {lhs rhs Γ Δ : List QForm} (d : GStarProof i Γ Δ)
    (hv : gDagLinesValid (some i) [] (gStarToGDagLines d) = true) (mk : Nat → GDAGRule)
    (hmk : ∀ idx, idx < (linePairs (gStarToGDagLines d)).length →
      (linePairs (gStarToGDagLines d)).getD idx ([], []) = (Γ, Δ) →
      (GDAGLine.mk lhs rhs (mk idx)).isValid (some i) (linePairs (gStarToGDagLines d)) = true := by okU) :
    gDagLinesValid (some i) [] (gdlU lhs rhs (gStarToGDagLines d) mk) = true :=
  have nl := gStarToGDagLines_ne_and_last d
  gdlU_valid_raw hv nl.1 nl.2 mk hmk

private theorem gdlB_valid {i : Nat} {lhs rhs Γ₁ Δ₁ Γ₂ Δ₂ : List QForm}
    (d₁ : GStarProof i Γ₁ Δ₁) (d₂ : GStarProof i Γ₂ Δ₂)
    (hv₁ : gDagLinesValid (some i) [] (gStarToGDagLines d₁) = true)
    (hv₂ : gDagLinesValid (some i) [] (gStarToGDagLines d₂) = true)
    (mk : Nat → Nat → GDAGRule)
    (hmk : ∀ idx₁ idx₂, idx₁ < (binPairs (gStarToGDagLines d₁) (gStarToGDagLines d₂)).length →
      (gStarToGDagLines d₁).length + idx₂ < (binPairs (gStarToGDagLines d₁) (gStarToGDagLines d₂)).length →
      (binPairs (gStarToGDagLines d₁) (gStarToGDagLines d₂)).getD idx₁ ([], []) = (Γ₁, Δ₁) →
      (binPairs (gStarToGDagLines d₁) (gStarToGDagLines d₂)).getD
        ((gStarToGDagLines d₁).length + idx₂) ([], []) = (Γ₂, Δ₂) →
      (GDAGLine.mk lhs rhs (mk idx₁ ((gStarToGDagLines d₁).length + idx₂))).isValid (some i)
        (binPairs (gStarToGDagLines d₁) (gStarToGDagLines d₂)) = true := by okB) :
    gDagLinesValid (some i) [] (gdlB lhs rhs (gStarToGDagLines d₁) (gStarToGDagLines d₂) mk) = true :=
  let n1 := gStarToGDagLines_ne_and_last d₁; let n2 := gStarToGDagLines_ne_and_last d₂
  gdlB_valid_raw hv₁ n1.1 n1.2 hv₂ n2.1 n2.2 mk fun idx₁ idx₂ hi1 hi2 hs1 hs2 =>
    hmk idx₁ idx₂
      (by simp only [binPairs, List.length_append, List.length_map]
          exact Nat.lt_of_lt_of_le hi1 (Nat.le_add_right _ _))
      (by simp only [binPairs, List.length_append, List.length_map]; exact Nat.add_lt_add_left hi2 _) hs1 hs2

private theorem asp_c {i : Nat} {A : QForm} {l : List QForm}
    (hA : isSigOrPi i A = true) (hl : allSigOrPi i l = true) : allSigOrPi i (A :: l) = true :=
  andMpr ⟨hA, hl⟩
private theorem asp_1 {i : Nat} {A : QForm} {l : List QForm} (h : allSigOrPi i (A :: l) = true) :
    isSigOrPi i A = true := (andMp h).1
private theorem asp_2 {i : Nat} {A : QForm} {l : List QForm} (h : allSigOrPi i (A :: l) = true) :
    allSigOrPi i l = true := (andMp h).2
private theorem asp_swap {i : Nat} {l₁ l₂ : List QForm} {A B : QForm}
    (h : allSigOrPi i (l₁ ++ B :: A :: l₂) = true) : allSigOrPi i (l₁ ++ A :: B :: l₂) = true := by
  simp only [allSigOrPi_append, allSigOrPi_cons, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, h.2.2.1, h.2.1, h.2.2.2⟩

private theorem gStarToGDagLines_valid {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ) :
    allSigOrPi i Γ = true → allSigOrPi i Δ = true →
    gDagLinesValid (some i) [] (gStarToGDagLines d) = true := by
  induction d with
  | ax _ hL hR =>
      intro hΓ hΔ
      simp only [gStarToGDagLines, gDagLinesValid, GDAGLine.isValid, lineFormulasAllowed,
        hΓ, hΔ, hL, hR, decide_true, Bool.and_self]
  | botL h | topR h =>
      intro hΓ hΔ
      simp only [gStarToGDagLines, gDagLinesValid, GDAGLine.isValid, lineFormulasAllowed,
        hΓ, hΔ, h, decide_true, Bool.and_self]
  | weakenL A d ih => intro hΓ hΔ; exact gdlU_valid d (ih (asp_2 hΓ) hΔ) (.weakenL · A)
  | weakenR A d ih => intro hΓ hΔ; exact gdlU_valid d (ih hΓ (asp_2 hΔ)) (.weakenR · A)
  | contractL A d ih => intro hΓ hΔ; exact gdlU_valid d (ih (asp_c (asp_1 hΓ) hΓ) hΔ) (.contractL · A)
  | contractR A d ih => intro hΓ hΔ; exact gdlU_valid d (ih hΓ (asp_c (asp_1 hΔ) hΔ)) (.contractR · A)
  | exchangeL A B d ih => intro hΓ hΔ; exact gdlU_valid d (ih (asp_swap hΓ) hΔ) (.exchangeL · _ _ A B)
  | exchangeR A B d ih => intro hΓ hΔ; exact gdlU_valid d (ih hΓ (asp_swap hΔ)) (.exchangeR · _ _ A B)
  | negL A d ih =>
      intro hΓ hΔ; exact gdlU_valid d (ih (asp_2 hΓ) (asp_c (isSigOrPi_neg_iff A ▸ asp_1 hΓ) hΔ)) (.negL · A)
  | negR A d ih =>
      intro hΓ hΔ; exact gdlU_valid d (ih (asp_c (isSigOrPi_neg_iff A ▸ asp_1 hΔ) hΓ) (asp_2 hΔ)) (.negR · A)
  | andL A B d ih =>
      intro hΓ hΔ; have hAB := isSigOrPi_and_iff A B (asp_1 hΓ)
      exact gdlU_valid d (ih (asp_c hAB.1 (asp_c hAB.2 (asp_2 hΓ))) hΔ) (.andL · A B)
  | andR A B d₁ d₂ ih₁ ih₂ =>
      intro hΓ hΔ; have hAB := isSigOrPi_and_iff A B (asp_1 hΔ)
      exact gdlB_valid d₁ d₂ (ih₁ hΓ (asp_c hAB.1 (asp_2 hΔ))) (ih₂ hΓ (asp_c hAB.2 (asp_2 hΔ))) (.andR · · A B)
  | orL A B d₁ d₂ ih₁ ih₂ =>
      intro hΓ hΔ; have hAB := isSigOrPi_or_iff A B (asp_1 hΓ)
      exact gdlB_valid d₁ d₂ (ih₁ (asp_c hAB.1 (asp_2 hΓ)) hΔ) (ih₂ (asp_c hAB.2 (asp_2 hΓ)) hΔ) (.orL · · A B)
  | orR A B d ih =>
      intro hΓ hΔ; have hAB := isSigOrPi_or_iff A B (asp_1 hΔ)
      exact gdlU_valid d (ih hΓ (asp_c hAB.1 (asp_c hAB.2 (asp_2 hΔ)))) (.orR · A B)
  | impL A B d₁ d₂ ih₁ ih₂ =>
      intro hΓ hΔ; have hAB := isSigOrPi_imp_iff A B (asp_1 hΓ)
      exact gdlB_valid d₁ d₂ (ih₁ (asp_2 hΓ) (asp_c hAB.1 hΔ)) (ih₂ (asp_c hAB.2 (asp_2 hΓ)) hΔ) (.impL · · A B)
  | impR A B d ih =>
      intro hΓ hΔ; have hAB := isSigOrPi_imp_iff A B (asp_1 hΔ)
      exact gdlU_valid d (ih (asp_c hAB.1 hΓ) (asp_c hAB.2 (asp_2 hΔ))) (.impR · A B)
  | exR A B hB d ih =>
      intro hΓ hΔ
      exact gdlU_valid d (ih hΓ (asp_c (isSigOrPi_openQ_ex (asp_1 hΔ) hB) (asp_2 hΔ))) (.exR · A B)
  | exL A q hF d ih =>
      intro hΓ hΔ
      exact gdlU_valid d (ih (asp_c (isSigOrPi_openQ_ex (B := .fvar q) (asp_1 hΓ) rfl) (asp_2 hΓ)) hΔ) (.exL · A q)
  | allL A B hB d ih =>
      intro hΓ hΔ
      exact gdlU_valid d (ih (asp_c (isSigOrPi_openQ_all (asp_1 hΓ) hB) (asp_2 hΓ)) hΔ) (.allL · A B)
  | allR A q hF d ih =>
      intro hΓ hΔ
      exact gdlU_valid d (ih hΓ (asp_c (isSigOrPi_openQ_all (B := .fvar q) (asp_1 hΔ) rfl) (asp_2 hΔ))) (.allR · A q)
  | cut A hSig d₁ d₂ ih₁ ih₂ =>
      intro hΓ hΔ; have hA : isSigOrPi i A = true := orMpr (Or.inl hSig)
      exact gdlB_valid d₁ d₂ (ih₁ hΓ (asp_c hA hΔ)) (ih₂ (asp_c hA hΓ) hΔ) (.cut · · A)

/-- Linear-size embedding `G_i^* ≤_p G_i` (`gStar_to_gDag`, `[propext, Quot.sound]`): every
tree-like `GStarProof i Γ Δ` whose root lies in `Σ^q_i ∪ Π^q_i` compiles directly into a DAG
`GDAGProof i Γ Δ` with exact step and size preservation (`gDagSize = gStarSize`). -/
def gStarToGDag {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ)
    (hΓ : allSigOrPi i Γ = true) (hΔ : allSigOrPi i Δ = true) : GDAGProof i Γ Δ where
  lines := gStarToGDagLines d
  valid := gStarToGDagLines_valid d hΓ hΔ
  nonempty := (gStarToGDagLines_ne_and_last d).1
  last_eq := (gStarToGDagLines_ne_and_last d).2

private theorem gdlU_size (lhs rhs : List QForm) (l : List GDAGLine) (mk : Nat → GDAGRule) :
    gDagLinesSize (gdlU lhs rhs l mk) = seqSize lhs rhs + gDagLinesSize l ∧
    (gdlU lhs rhs l mk).length = l.length + 1 := by
  refine ⟨?_, by simp only [gdlU, List.length_append, List.length_singleton]⟩
  dsimp only [gdlU]; rw [gDagLinesSize_append]; simp only [gDagLinesSize, Nat.add_zero]
  exact Nat.add_comm _ _

private theorem gdlB_size (lhs rhs : List QForm) (l₁ l₂ : List GDAGLine)
    (mk : Nat → Nat → GDAGRule) :
    gDagLinesSize (gdlB lhs rhs l₁ l₂ mk) =
      seqSize lhs rhs + gDagLinesSize l₁ + gDagLinesSize l₂ ∧
    (gdlB lhs rhs l₁ l₂ mk).length = l₁.length + l₂.length + 1 := by
  refine ⟨?_, by
    simp only [gdlB, List.length_append, List.length_map, List.length_singleton, Nat.add_assoc]⟩
  dsimp only [gdlB]; rw [gDagLinesSize_append, gDagLinesSize_append]
  simp only [gDagLinesSize, gDagLinesSize_map_shift]; omega

/-- Exact size and step-count equations for `gDagAppendUnary`. -/
theorem gDagAppendUnary_size {i : Nat} {lhs rhs : List QForm} {Γ Δ : List QForm}
    {hL : allSigOrPi i lhs = true} {hR : allSigOrPi i rhs = true} {p : GDAGProof i Γ Δ}
    {mkRule : Nat → GDAGRule} {hmk} :
    gDagSize (gDagAppendUnary lhs rhs hL hR p mkRule hmk) = seqSize lhs rhs + gDagSize p ∧
    gDagStepCount (gDagAppendUnary lhs rhs hL hR p mkRule hmk) = gDagStepCount p + 1 :=
  gdlU_size lhs rhs p.lines mkRule

/-- Exact size and step-count equations for `gDagAppendBinary`. -/
theorem gDagAppendBinary_size {i : Nat} {lhs rhs Γ₁ Δ₁ Γ₂ Δ₂ : List QForm}
    {hL : allSigOrPi i lhs = true} {hR : allSigOrPi i rhs = true}
    {p₁ : GDAGProof i Γ₁ Δ₁} {p₂ : GDAGProof i Γ₂ Δ₂} {mkRule : Nat → Nat → GDAGRule} {hmk} :
    gDagSize (gDagAppendBinary lhs rhs hL hR p₁ p₂ mkRule hmk) =
      seqSize lhs rhs + gDagSize p₁ + gDagSize p₂ ∧
    gDagStepCount (gDagAppendBinary lhs rhs hL hR p₁ p₂ mkRule hmk) =
      gDagStepCount p₁ + gDagStepCount p₂ + 1 :=
  gdlB_size lhs rhs p₁.lines p₂.lines mkRule

private theorem gStarToGDagLines_size {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ) :
    gDagLinesSize (gStarToGDagLines d) = gStarSize d ∧
    (gStarToGDagLines d).length = gStarStepCount d := by
  induction d with
  | ax _ _ _ | botL _ | topR _ => exact ⟨Nat.add_zero _, rfl⟩
  | weakenL _ _ ih | weakenR _ _ ih | contractL _ _ ih | contractR _ _ ih
  | exchangeL _ _ _ ih | exchangeR _ _ _ ih | negL _ _ ih | negR _ _ ih
  | andL _ _ _ ih | orR _ _ _ ih | impR _ _ _ ih | exR _ _ _ _ ih
  | exL _ _ _ _ ih | allL _ _ _ _ ih | allR _ _ _ _ ih =>
      exact ⟨(gdlU_size _ _ _ _).1.trans (congrArg (seqSize _ _ + ·) ih.1),
        (gdlU_size _ _ _ _).2.trans (congrArg (· + 1) ih.2)⟩
  | andR _ _ _ _ ih₁ ih₂ | orL _ _ _ _ ih₁ ih₂ | impL _ _ _ _ ih₁ ih₂ | cut _ _ _ _ ih₁ ih₂ =>
      exact ⟨by dsimp only [gStarToGDagLines]; rw [(gdlB_size _ _ _ _ _).1, ih₁.1, ih₂.1, Nat.add_assoc]; rfl,
        by dsimp only [gStarToGDagLines]; rw [(gdlB_size _ _ _ _ _).2, ih₁.2, ih₂.2]; rfl⟩

/-- Exact size preservation of `gStarToGDag` (`gDagSize (gStarToGDag d) = gStarSize d`). -/
theorem gStar_to_gDag_size {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ)
    (hΓ : allSigOrPi i Γ = true) (hΔ : allSigOrPi i Δ = true) :
    gDagSize (gStarToGDag d hΓ hΔ) = gStarSize d ∧
    gDagStepCount (gStarToGDag d hΓ hΔ) = gStarStepCount d :=
  gStarToGDagLines_size d

private theorem lineFormulasAllowed_mono {i j : Nat} (hij : i ≤ j) {lhs rhs : List QForm}
    (h : lineFormulasAllowed (some i) lhs rhs = true) :
    lineFormulasAllowed (some j) lhs rhs = true := by
  simp only [lineFormulasAllowed, allSigOrPi, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨fun x hx => isSigOrPi_mono hij (h.1 x hx), fun x hx => isSigOrPi_mono hij (h.2 x hx)⟩

private theorem lineFormulasAllowed_to_none {i : Nat} {lhs rhs : List QForm}
    (h : lineFormulasAllowed (some i) lhs rhs = true) :
    lineFormulasAllowed none lhs rhs = true := by
  simp only [lineFormulasAllowed, allSigOrPi, Bool.and_eq_true, List.all_eq_true] at h ⊢
  exact ⟨fun x hx => lcQ_of_isSigOrPi (h.1 x hx), fun x hx => lcQ_of_isSigOrPi (h.2 x hx)⟩

private theorem gDagLine_isValid_mono {bound₁ bound₂ : Option Nat}
    (hLine : ∀ l r, lineFormulasAllowed bound₁ l r = true → lineFormulasAllowed bound₂ l r = true)
    (hCut : ∀ A, cutFormulaAllowed bound₁ A = true → cutFormulaAllowed bound₂ A = true)
    (prev : List SeqPair) (ln : GDAGLine) (hv : ln.isValid bound₁ prev = true) :
    ln.isValid bound₂ prev = true := by
  rcases ln with ⟨lhs, rhs, rule⟩
  simp only [GDAGLine.isValid, Bool.and_eq_true] at hv ⊢
  refine ⟨hLine lhs rhs hv.1, ?_⟩
  cases rule <;> first | exact hv.2 | (
    have h2 := hv.2; simp only [Bool.and_eq_true, and_assoc] at h2 ⊢
    exact ⟨h2.1, h2.2.1, hCut _ h2.2.2.1, h2.2.2.2⟩)

private theorem gDagLinesValid_mono {bound₁ bound₂ : Option Nat}
    (hLine : ∀ l r, lineFormulasAllowed bound₁ l r = true → lineFormulasAllowed bound₂ l r = true)
    (hCut : ∀ A, cutFormulaAllowed bound₁ A = true → cutFormulaAllowed bound₂ A = true) :
    ∀ prev lines, gDagLinesValid bound₁ prev lines = true →
      gDagLinesValid bound₂ prev lines = true
  | _, [], _ => rfl
  | prev, ln :: rest, hv => by
      simp only [gDagLinesValid, Bool.and_eq_true] at hv ⊢
      exact ⟨gDagLine_isValid_mono hLine hCut prev ln hv.1,
        gDagLinesValid_mono hLine hCut (prev ++ [(ln.lhs, ln.rhs)]) rest hv.2⟩

/-- Rank monotonicity for DAG `G_i`: embeds `GDAGProof i` into `GDAGProof j` (`i ≤ j`) with
identical lines and size. -/
def gDagMonoRank {i j : Nat} (hij : i ≤ j) {Γ Δ : List QForm}
    (π : GDAGProof i Γ Δ) : GDAGProof j Γ Δ where
  lines := π.lines
  valid := gDagLinesValid_mono (fun _ _ => lineFormulasAllowed_mono hij)
    (fun A => isSigmaQ_mono hij A) [] π.lines π.valid
  nonempty := π.nonempty
  last_eq := π.last_eq

/-- `gDagMonoRank` preserves `gDagSize` and `gDagStepCount` identically. -/
theorem gDag_mono_rank {i j : Nat} (hij : i ≤ j) {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) :
    gDagSize (gDagMonoRank hij π) = gDagSize π := rfl

/-- Embed `G_i` into unbounded `G` (`FullGProof`) with identical lines and size (`G_i ≤_p G`). -/
def gDagToFullG {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) : FullGProof Γ Δ where
  lines := π.lines
  valid := gDagLinesValid_mono (fun _ _ => lineFormulasAllowed_to_none)
    (fun _ h => by simp only [cutFormulaAllowed, IsSigmaQ, Bool.and_eq_true] at h ⊢; exact h.2)
    [] π.lines π.valid
  nonempty := π.nonempty
  last_eq := π.last_eq

/-- `gDagToFullG` preserves `gDagSize` identically. -/
theorem gDag_to_fullG {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) :
    gDagSize (gDagToFullG π) = gDagSize π := rfl

/-! ### `G_i ≤_p G_{i+1}^*`: Tree-Like Simulation of DAG `G_i` in `G_{i+1}^*` -/

/-- Collect deduplicated free variables occurring in a `QForm`. -/
def fvarsQ : QForm → List Nat
  | .bot | .top | .bvar _ => []
  | .fvar v => [v]
  | .neg φ | .ex φ | .all φ => fvarsQ φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => fvarsQ φ ++ fvarsQ ψ

/-- Every variable used in `φ` belongs to `fvarsQ φ`. -/
theorem usesVarQ_imp_mem_fvarsQ {q : Nat} :
    ∀ φ : QForm, usesVarQ q φ = true → q ∈ fvarsQ φ
  | .fvar v, h => by
      have : v = q := of_decide_eq_true h
      subst this; exact mem_cons_self
  | .neg φ, h | .ex φ, h | .all φ, h => usesVarQ_imp_mem_fvarsQ φ h
  | .and φ ψ, h | .or φ ψ, h | .imp φ ψ, h => by
      simp only [usesVarQ, Bool.or_eq_true] at h
      simp only [fvarsQ, List.mem_append]
      rcases h with h1 | h2
      · exact Or.inl (usesVarQ_imp_mem_fvarsQ φ h1)
      · exact Or.inr (usesVarQ_imp_mem_fvarsQ ψ h2)

/-- Replace free variable `v` with de Bruijn bound index `k` (locally nameless variable closing). -/
def closeOne (k v : Nat) : QForm → QForm
  | .bot => .bot
  | .top => .top
  | .fvar u => if u = v then .bvar k else .fvar u
  | .bvar m => .bvar m
  | .neg φ => .neg (closeOne k v φ)
  | .and φ ψ => .and (closeOne k v φ) (closeOne k v ψ)
  | .or φ ψ => .or (closeOne k v φ) (closeOne k v ψ)
  | .imp φ ψ => .imp (closeOne k v φ) (closeOne k v ψ)
  | .ex body => .ex (closeOne (k + 1) v body)
  | .all body => .all (closeOne (k + 1) v body)

/-- Opening `closeOne k v φ` with `.fvar v` recovers `φ` whenever `lcQ k φ = true`. -/
theorem openQ_closeOne (v : Nat) :
    ∀ (k : Nat) (φ : QForm), lcQ k φ = true → openQ k (.fvar v) (closeOne k v φ) = φ
  | _, .bot, _ | _, .top, _ => rfl
  | k, .fvar u, _ => by
      dsimp only [closeOne]; split
      · next h => subst h; simp [openQ]
      · simp [openQ]
  | k, .bvar m, h => by
      have hm : m < k := of_decide_eq_true h
      have hne : m ≠ k := by omega
      simp [closeOne, openQ, hne]
  | k, .neg φ, h => congrArg QForm.neg (openQ_closeOne v k φ h)
  | k, .and φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.and (openQ_closeOne v k φ h.1) (openQ_closeOne v k ψ h.2)
  | k, .or φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.or (openQ_closeOne v k φ h.1) (openQ_closeOne v k ψ h.2)
  | k, .imp φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.imp (openQ_closeOne v k φ h.1) (openQ_closeOne v k ψ h.2)
  | k, .ex body, h => congrArg QForm.ex (openQ_closeOne v (k + 1) body h)
  | k, .all body, h => congrArg QForm.all (openQ_closeOne v (k + 1) body h)

/-- `closeOne k v φ` removes every free occurrence of `v` and does not introduce new free vars. -/
theorem usesVarQ_closeOne (q v : Nat) :
    ∀ (k : Nat) (φ : QForm),
      usesVarQ q (closeOne k v φ) = (if q = v then false else usesVarQ q φ)
  | _, .bot | _, .top | _, .bvar _ => by split <;> rfl
  | k, .fvar u => by
      by_cases huv : u = v <;> by_cases hqv : q = v <;>
        simp [closeOne, usesVarQ, huv, hqv, Ne.symm]
  | k, .neg φ | k, .ex φ | k, .all φ => usesVarQ_closeOne q v _ φ
  | k, .and φ ψ | k, .or φ ψ | k, .imp φ ψ => by
      simp only [closeOne, usesVarQ, usesVarQ_closeOne q v k φ, usesVarQ_closeOne q v k ψ]
      split <;> rfl

/-- `closeOne` preserves `lcQ` shifted up by `1` and `IsPiQ (i + 1)` / `IsSigmaQ (i + 1)`. -/
theorem lcQ_closeOne (v : Nat) :
    ∀ (k : Nat) (φ : QForm), lcQ k φ = true → lcQ (k + 1) (closeOne k v φ) = true
  | _, .bot, _ | _, .top, _ => rfl
  | k, .fvar _, _ => by
      dsimp only [closeOne]; split
      · exact decide_eq_true (Nat.lt_succ_self k)
      · rfl
  | k, .bvar m, h => by
      have hm : m < k := of_decide_eq_true h
      dsimp only [closeOne, lcQ]; exact decide_eq_true (by omega)
  | k, .neg φ, h => lcQ_closeOne v k φ h
  | k, .and φ ψ, h | k, .or φ ψ, h | k, .imp φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      simp only [closeOne, lcQ, Bool.and_eq_true]
      exact ⟨lcQ_closeOne v k φ h.1, lcQ_closeOne v k ψ h.2⟩
  | k, .ex body, h | k, .all body, h => lcQ_closeOne v (k + 1) body h

private theorem hasRank_closeOne (v : Nat) :
    ∀ (i k : Nat) (φ : QForm),
      (hasSigmaRank (i + 1) φ = true → hasSigmaRank (i + 1) (closeOne k v φ) = true) ∧
      (hasPiRank (i + 1) φ = true → hasPiRank (i + 1) (closeOne k v φ) = true) := by
  have step : ∀ (i : Nat),
      (∀ k b, hasSigmaRank i (.ex b) = true → hasSigmaRank i (.ex (closeOne (k + 1) v b)) = true) →
      (∀ k b, hasPiRank i (.all b) = true → hasPiRank i (.all (closeOne (k + 1) v b)) = true) →
      ∀ k φ, (hasSigmaRank (i + 1) φ = true → hasSigmaRank (i + 1) (closeOne k v φ) = true) ∧
             (hasPiRank (i + 1) φ = true → hasPiRank (i + 1) (closeOne k v φ) = true) := by
    intro i hEx hAll k φ; induction φ generalizing k with
    | bot | top | bvar _ => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | fvar _ => dsimp only [closeOne]; split <;> exact ⟨fun _ => rfl, fun _ => rfl⟩
    | neg _ h => exact ⟨(h k).2, (h k).1⟩
    | and _ _ h1 h2 | or _ _ h1 h2 => exact ⟨andBool (h1 k).1 (h2 k).1, andBool (h1 k).2 (h2 k).2⟩
    | imp _ _ h1 h2 => exact ⟨andBool (h1 k).2 (h2 k).1, andBool (h1 k).1 (h2 k).2⟩
    | ex b h => exact ⟨(h (k + 1)).1, hEx k b⟩
    | all b h => exact ⟨hAll k b, (h (k + 1)).2⟩
  intro i; induction i with
  | zero => exact step 0 (fun _ _ h => Bool.noConfusion h) (fun _ _ h => Bool.noConfusion h)
  | succ i ih => exact step (i + 1) (fun k b => (ih (k + 1) b).1) (fun k b => (ih (k + 1) b).2)

/-- Universally close a list of free variables `vs` around `φ`. -/
def closeVars : List Nat → QForm → QForm
  | [], φ => φ
  | v :: vs, φ => .all (closeOne 0 v (closeVars vs φ))

/-- `closeVars vs φ` preserves `IsPiQ (i + 1)`. -/
theorem isPiQ_closeVars {i : Nat} {φ : QForm} (h : IsPiQ (i + 1) φ = true) :
    ∀ vs : List Nat, IsPiQ (i + 1) (closeVars vs φ) = true
  | [] => h
  | v :: vs => by
      have ih := isPiQ_closeVars h vs
      simp only [IsPiQ, Bool.and_eq_true] at ih ⊢
      exact ⟨(hasRank_closeOne v i 0 _).2 ih.1, lcQ_closeOne v 0 _ ih.2⟩

/-- Any variable `q ∈ vs` does not appear free in `closeVars vs φ`. -/
theorem usesVarQ_closeVars_of_mem {q : Nat} {φ : QForm} :
    ∀ {vs : List Nat}, q ∈ vs → usesVarQ q (closeVars vs φ) = false
  | v :: vs, hm => by
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp [closeVars, usesVarQ, usesVarQ_closeOne]
      · simp only [closeVars, usesVarQ, usesVarQ_closeOne]
        split <;> [rfl; exact usesVarQ_closeVars_of_mem hm']

/-- `closeVars (fvarsQ φ) φ` has zero free occurrences of any variable `q`. -/
theorem usesVarQ_closeVars_fvars (q : Nat) (φ : QForm) :
    usesVarQ q (closeVars (fvarsQ φ) φ) = false := by
  by_cases hmem : q ∈ fvarsQ φ
  · exact usesVarQ_closeVars_of_mem hmem
  · have hnf : usesVarQ q φ = false := by
      by_contra hc
      exact hmem (usesVarQ_imp_mem_fvarsQ φ (Bool.eq_true_of_not_eq_false hc))
    clear hmem
    suffices ∀ vs : List Nat, usesVarQ q φ = false → usesVarQ q (closeVars vs φ) = false from
      this (fvarsQ φ) hnf
    intro vs h0
    induction vs with
    | nil => exact h0
    | cons v vs ih =>
        simp only [closeVars, usesVarQ, usesVarQ_closeOne]
        split <;> [rfl; exact ih]

/-- Size of `closeVars vs φ` is `qSize φ + vs.length`. -/
theorem qSize_closeVars (vs : List Nat) (φ : QForm) :
    qSize (closeVars vs φ) = qSize φ + vs.length := by
  have h1 : ∀ k v ψ, qSize (closeOne k v ψ) = qSize ψ := by
    intro k v ψ
    induction ψ generalizing k with
    | bot | top | bvar _ => rfl
    | fvar _ => dsimp only [closeOne]; split <;> rfl
    | neg _ ih | ex _ ih | all _ ih => exact congrArg (· + 1) (ih _)
    | and _ _ ih1 ih2 | or _ _ ih1 ih2 | imp _ _ ih1 ih2 =>
        simp only [closeOne, qSize]; rw [ih1 k, ih2 k]
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [closeVars, qSize, h1, ih, List.length_cons]; omega

/-- Length of a formula list is bounded by its syntactic size `qListSize`. -/
theorem list_length_le_qListSize : ∀ fs : List QForm, fs.length ≤ qListSize fs
  | [] => Nat.le_refl 0
  | f :: rest => by
      have h1 := qSize_pos f; have h2 := list_length_le_qListSize rest
      simp only [List.length_cons, qListSize]; omega

/-- Number of collected free variables is bounded by `qSize`. -/
theorem fvarsQ_length_le : ∀ φ : QForm, (fvarsQ φ).length ≤ qSize φ
  | .bot | .top | .bvar _ => by simp only [fvarsQ, List.length_nil, qSize]; omega
  | .fvar _ => Nat.le_refl 1
  | .neg φ | .ex φ | .all φ => by
      have ih := fvarsQ_length_le φ; simp only [fvarsQ, qSize]; omega
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      have h1 := fvarsQ_length_le φ; have h2 := fvarsQ_length_le ψ
      simp only [fvarsQ, List.length_append, qSize]; omega

private theorem qSize_seqToForm_le_three (Γ Δ : List QForm) :
    qSize (seqToForm Γ Δ) ≤ 3 * seqSize Γ Δ := by
  have h1 := qSize_seqToForm Γ Δ
  have h2 := list_length_le_qListSize Γ
  have h3 := list_length_le_qListSize Δ
  simp only [seqSize] at h1 ⊢; omega

private theorem qSize_closeVars_seqToForm (Γ Δ : List QForm) :
    qSize (closeVars (fvarsQ (seqToForm Γ Δ)) (seqToForm Γ Δ)) ≤ 6 * seqSize Γ Δ := by
  rw [qSize_closeVars]
  have h1 := fvarsQ_length_le (seqToForm Γ Δ)
  have h2 := qSize_seqToForm_le_three Γ Δ
  omega

private theorem lcQ_closeVars {φ : QForm} (hlc : lcQ 0 φ = true) :
    ∀ vs : List Nat, lcQ 0 (closeVars vs φ) = true
  | [] => hlc
  | u :: us => lcQ_closeOne u 0 _ (lcQ_closeVars hlc us)

private abbrev CtxClosed (ctx : List QForm) : Prop :=
  ∀ c ∈ ctx, ∀ q, usesVarQ q c = false

private theorem wrapAllR_fresh {ctx : List QForm} (hClosed : CtxClosed ctx)
    (v : Nat) (φ : QForm) : freshForSeq v ctx [] (closeOne 0 v φ) = true := by
  simp only [freshForSeq, List.any_nil, Bool.not_false, Bool.and_true, Bool.and_eq_true,
    Bool.not_eq_true', List.any_eq_false]
  exact ⟨fun c hc => by rw [hClosed c hc v]; exact Bool.false_ne_true,
    by simp only [usesVarQ_closeOne, ↓reduceIte]⟩

private theorem openClose_eq {φ : QForm} (hlc : lcQ 0 φ = true) (v : Nat) (vs : List Nat) :
    [closeVars vs φ] = [openQ 0 (.fvar v) (closeOne 0 v (closeVars vs φ))] :=
  (congrArg (fun x => [x]) (openQ_closeOne v 0 _ (lcQ_closeVars hlc vs))).symm

private def gStarWrapAllR {i : Nat} (ctx : List QForm) (hClosed : CtxClosed ctx)
    {φ : QForm} (hlc : lcQ 0 φ = true) :
    ∀ vs : List Nat, GStarProof (i + 1) ctx [φ] → GStarProof (i + 1) ctx [closeVars vs φ]
  | [], d => d
  | v :: vs, d =>
      .allR (closeOne 0 v (closeVars vs φ)) v (wrapAllR_fresh hClosed v _)
        (gStarCastR (openClose_eq hlc v vs) (gStarWrapAllR ctx hClosed hlc vs d))

private theorem gStarWrapAllR_size {i : Nat} (ctx : List QForm) (hClosed : CtxClosed ctx)
    {φ : QForm} (hlc : lcQ 0 φ = true) :
    ∀ (vs : List Nat) (d : GStarProof (i + 1) ctx [φ]),
      gStarSize (gStarWrapAllR ctx hClosed hlc vs d) ≤
        gStarSize d + vs.length * (qListSize ctx + qSize φ + vs.length + 2) := by
  intro vs d; induction vs with
  | nil => simp only [gStarWrapAllR, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | cons v vs ih =>
      dsimp only [gStarWrapAllR]
      simp only [gStarSize, gStarSize_castR, seqSize, qListSize, qSize_closeVars]
      have h1 : qSize (closeOne 0 v (closeVars vs φ)) = qSize φ + vs.length := by
        have := qSize_closeVars (v :: vs) φ; simp only [closeVars, qSize, List.length_cons] at this; omega
      have hmono := Nat.mul_le_mul_left vs.length
        (by omega : qListSize ctx + qSize φ + vs.length + 2 ≤ qListSize ctx + qSize φ + (vs.length + 1) + 2)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private theorem openCloseL_eq {φ : QForm} (hlc : lcQ 0 φ = true) (v : Nat) (vs : List Nat) (Γ : List QForm) :
    closeVars vs φ :: Γ = openQ 0 (.fvar v) (closeOne 0 v (closeVars vs φ)) :: Γ :=
  (congrArg (· :: Γ) (openQ_closeOne v 0 _ (lcQ_closeVars hlc vs))).symm

private def gStarUnwrapAllL {i : Nat} {φ : QForm} (hlc : lcQ 0 φ = true) {Γ Δ : List QForm} :
    ∀ vs : List Nat, GStarProof (i + 1) (φ :: Γ) Δ → GStarProof (i + 1) (closeVars vs φ :: Γ) Δ
  | [], d => d
  | v :: vs, d =>
      .allL (closeOne 0 v (closeVars vs φ)) (.fvar v) rfl
        (gStarCastL (openCloseL_eq hlc v vs Γ) (gStarUnwrapAllL hlc vs d))

private theorem gStarUnwrapAllL_size {i : Nat} {φ : QForm} (hlc : lcQ 0 φ = true)
    {Γ Δ : List QForm} :
    ∀ (vs : List Nat) (d : GStarProof (i + 1) (φ :: Γ) Δ),
      gStarSize (gStarUnwrapAllL hlc vs d) ≤
        gStarSize d + vs.length * (qSize φ + vs.length + seqSize Γ Δ + 1) := by
  intro vs d; induction vs with
  | nil => simp only [gStarUnwrapAllL, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | cons v vs ih =>
      dsimp only [gStarUnwrapAllL]
      simp only [gStarSize, gStarSize_castL, seqSize, qListSize, qSize_closeVars]
      have h1 : qSize (closeOne 0 v (closeVars vs φ)) = qSize φ + vs.length := by
        have := qSize_closeVars (v :: vs) φ; simp only [closeVars, qSize, List.length_cons] at this; omega
      have hmono := Nat.mul_le_mul_left vs.length
        (by omega : qSize φ + vs.length + seqSize Γ Δ + 1 ≤ qSize φ + (vs.length + 1) + seqSize Γ Δ + 1)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, seqSize] at ih hmono ⊢; omega

private theorem gStarConjRList_ax_size {i : Nat} {Γ Δ : List QForm} :
    ∀ (fs : List QForm) (hL : ∀ f ∈ fs, f ∈ Γ),
      gStarSize (gStarConjRList (i := i) (Γ := Γ) (Δ := Δ) fs
        (fun f hf => .ax f (hL f hf) mem_cons_self)) ≤
      (fs.length + 1) * (2 * qListSize fs + 2 * seqSize Γ Δ + 2 * fs.length + 2) := by
  intro fs; induction fs with
  | nil =>
      intro _; simp only [gStarConjRList, gStarSize, seqSize, qListSize, qConj, qSize, List.length_nil,
        Nat.zero_add, Nat.one_mul]; omega
  | cons f rest ih =>
      intro hL; dsimp only [gStarConjRList]; simp only [gStarSize]
      have ih' := ih (fun g hg => hL g (mem_cons_of_mem _ hg))
      have hq := qSize_qConj (f :: rest)
      have hmono := Nat.mul_le_mul_left (rest.length + 1) (by simp only [qListSize, List.length_cons]; omega :
        2 * qListSize rest + 2 * seqSize Γ Δ + 2 * rest.length + 2 ≤
          2 * qListSize (f :: rest) + 2 * seqSize Γ Δ + 2 * (f :: rest).length + 2)
      simp only [seqSize, qListSize, List.length_cons, Nat.add_mul, Nat.one_mul] at hq ih' hmono ⊢; omega

private theorem gStarDisjLList_ax_size {i : Nat} {Γ Δ : List QForm} :
    ∀ (fs : List QForm) (hR : ∀ f ∈ fs, f ∈ Δ),
      gStarSize (gStarDisjLList (i := i) (Γ := Γ) (Δ := Δ) fs
        (fun f hf => .ax f mem_cons_self (hR f hf))) ≤
      (fs.length + 1) * (2 * qListSize fs + 2 * seqSize Γ Δ + 2 * fs.length + 2) := by
  intro fs; induction fs with
  | nil =>
      intro _; simp only [gStarDisjLList, gStarSize, seqSize, qListSize, qDisj, qSize, List.length_nil,
        Nat.zero_add, Nat.one_mul]; omega
  | cons f rest ih =>
      intro hR; dsimp only [gStarDisjLList]; simp only [gStarSize]
      have ih' := ih (fun g hg => hR g (mem_cons_of_mem _ hg))
      have hq := qSize_qDisj (f :: rest)
      have hmono := Nat.mul_le_mul_left (rest.length + 1) (by simp only [qListSize, List.length_cons]; omega :
        2 * qListSize rest + 2 * seqSize Γ Δ + 2 * rest.length + 2 ≤
          2 * qListSize (f :: rest) + 2 * seqSize Γ Δ + 2 * (f :: rest).length + 2)
      simp only [seqSize, qListSize, List.length_cons, Nat.add_mul, Nat.one_mul] at hq ih' hmono ⊢; omega

private theorem mul_sq_bound {a b c d x : Nat} (h1 : a ≤ c * x) (h2 : b ≤ d * x) :
    a * b ≤ (c * d) * (x * x) := by
  calc a * b ≤ (c * x) * (d * x) := Nat.mul_le_mul h1 h2
    _ = (c * d) * (x * x) := by
      rw [Nat.mul_assoc, ← Nat.mul_assoc x d x, Nat.mul_comm x d, Nat.mul_assoc d x x, ← Nat.mul_assoc]

private theorem mul_cube_bound {a b c d e f x : Nat}
    (h1 : a ≤ d * x) (h2 : b ≤ e * x) (h3 : c ≤ f * x) :
    a * b * c ≤ (d * e * f) * (x * (x * x)) := by
  calc a * b * c ≤ ((d * e) * (x * x)) * (f * x) := Nat.mul_le_mul (mul_sq_bound h1 h2) h3
    _ = (d * e * f) * (x * (x * x)) := by
      rw [Nat.mul_assoc (d * e), Nat.mul_comm (x * x) (f * x), Nat.mul_assoc f x (x * x), ← Nat.mul_assoc]

private def gStarUseSeqForm {i : Nat} (Γ Δ : List QForm) :
    GStarProof (i + 1) (seqToForm Γ Δ :: Γ) Δ :=
  .impL (qConj Γ) (qDisj Δ)
    (gStarConjRList Γ (fun f hf => .ax f hf mem_cons_self))
    (gStarDisjLList Δ (fun f hf => .ax f mem_cons_self hf))

private theorem ctxSplit (ctxForms : List QForm) (cf : QForm) (h : cf ∈ ctxForms) :
    ctxForms = ctxForms.take (ctxForms.idxOf cf) ++ cf :: ctxForms.drop (ctxForms.idxOf cf + 1) := by
  have hpos : ctxForms.idxOf cf < ctxForms.length := List.idxOf_lt_length_of_mem h
  conv_lhs => rw [← List.take_append_drop (ctxForms.idxOf cf) ctxForms]
  rw [List.drop_eq_getElem_cons hpos, List.getElem_idxOf hpos]

private theorem ctxEq1 (s1 ctxForms : List QForm) (cf : QForm) (h : cf ∈ ctxForms) :
    cf :: s1 ++ ctxForms = ([cf] ++ (s1 ++ ctxForms.take (ctxForms.idxOf cf))) ++
      cf :: ctxForms.drop (ctxForms.idxOf cf + 1) := by
  conv_lhs => rw [ctxSplit ctxForms cf h]
  simp only [List.nil_append, List.append_assoc, List.cons_append]

private theorem ctxEq2 (s1 ctxForms : List QForm) (cf : QForm) (h : cf ∈ ctxForms) :
    [] ++ (s1 ++ ctxForms.take (ctxForms.idxOf cf)) ++
      cf :: ctxForms.drop (ctxForms.idxOf cf + 1) = s1 ++ ctxForms := by
  conv_rhs => rw [ctxSplit ctxForms cf h]
  simp only [List.nil_append, List.append_assoc]

private theorem ctxPullEq (cf : QForm) (mid suf : List QForm) :
    ([cf] ++ [cf] ++ mid) ++ suf = cf :: cf :: (mid ++ suf) := by
  simp only [List.nil_append, List.cons_append]

private abbrev CtxMem (prev : List SeqPair) (ctx : List QForm) : Prop :=
  ∀ k < prev.length,
    let s := prev.getD k ([], [])
    closeVars (fvarsQ (seqToForm s.1 s.2)) (seqToForm s.1 s.2) ∈ ctx

private abbrev CtxLc (prev : List SeqPair) : Prop :=
  ∀ k < prev.length, let s := prev.getD k ([], []); lcQ 0 (seqToForm s.1 s.2) = true

private def gStarUseCtxAtProof {i : Nat} (ctxForms : List QForm) (idx : Nat)
    (prev : List SeqPair) (hidx : idx < prev.length)
    (hmem : CtxMem prev ctxForms) (hlc : CtxLc prev) :
    GStarProof (i + 1) ((prev.getD idx ([], [])).1 ++ ctxForms) (prev.getD idx ([], [])).2 :=
  let s := prev.getD idx ([], [])
  let sf := seqToForm s.1 s.2; let cf := closeVars (fvarsQ sf) sf
  let dBase : GStarProof (i + 1) (sf :: s.1 ++ ctxForms) s.2 :=
    .impL (qConj s.1) (qDisj s.2)
      (gStarConjRList s.1 (fun f hf => .ax f (List.mem_append_left _ hf) mem_cons_self))
      (gStarDisjLList s.2 (fun f hf => .ax f mem_cons_self hf))
  let dClose := gStarUnwrapAllL (hlc idx hidx) (fvarsQ sf) dBase
  let mid := s.1 ++ ctxForms.take (ctxForms.idxOf cf)
  let suf := ctxForms.drop (ctxForms.idxOf cf + 1)
  let dPull := gStarCastL (ctxPullEq cf mid suf)
    (gStarMoveLLeft [cf] cf mid (suf := suf) (gStarCastL (ctxEq1 s.1 ctxForms cf (hmem idx hidx)) dClose))
  gStarCastL (ctxEq2 s.1 ctxForms cf (hmem idx hidx))
    (gStarMoveLRight [] cf mid (suf := suf) (.contractL cf dPull))

private theorem unwrapSeq_size {i : Nat} {Γ Δ Γ' : List QForm} (B : Nat)
    (hlc : lcQ 0 (seqToForm Γ Δ) = true) (hL : ∀ f ∈ Γ, f ∈ Γ')
    (h1 : seqSize Γ Δ + 1 ≤ B) (h2 : seqSize Γ' Δ ≤ B) :
    gStarSize (gStarUnwrapAllL (i := i) hlc (fvarsQ (seqToForm Γ Δ)) (.impL (qConj Γ) (qDisj Δ)
      (gStarConjRList Γ (fun f hf => .ax f (hL f hf) mem_cons_self))
      (gStarDisjLList Δ (fun f hf => .ax f mem_cons_self hf)))) ≤ 60 * (B * B) := by
  simp only [seqSize] at h1
  have h1L := list_length_le_qListSize Γ; have h2L := list_length_le_qListSize Δ
  have hsf : qSize (seqToForm Γ Δ) ≤ 3 * B :=
    Nat.le_trans (qSize_seqToForm_le_three Γ Δ) (Nat.mul_le_mul_left 3 (by simp only [seqSize]; omega))
  have hfv : (fvarsQ (seqToForm Γ Δ)).length ≤ 3 * B := Nat.le_trans (fvarsQ_length_le _) hsf
  have hB2 := Nat.le_mul_of_pos_right B (by omega : 1 ≤ B)
  let d0 : GStarProof (i + 1) (seqToForm Γ Δ :: Γ') Δ := .impL (qConj Γ) (qDisj Δ)
    (gStarConjRList Γ (fun f hf => .ax f (hL f hf) mem_cons_self))
    (gStarDisjLList Δ (fun f hf => .ax f mem_cons_self hf))
  have hBaseSz : gStarSize d0 ≤ 32 * (B * B) := by
    have hL' := Nat.le_trans (gStarConjRList_ax_size (i := i + 1) (Γ := Γ') (Δ := Δ) Γ hL)
      (mul_sq_bound (c := 1) (d := 12) (x := B) (by omega) (by simp only [seqSize] at h2 ⊢; omega))
    have hR' := Nat.le_trans (gStarDisjLList_ax_size (i := i + 1) (Γ := Γ') (Δ := Δ) Δ (fun _ hf => hf))
      (mul_sq_bound (c := 1) (d := 12) (x := B) (by omega) (by simp only [seqSize] at h2 ⊢; omega))
    have hRoot : seqSize (seqToForm Γ Δ :: Γ') Δ ≤ 4 * B := by simp only [seqSize, qListSize] at h2 ⊢; omega
    dsimp only [d0, seqToForm] at hRoot ⊢; simp only [gStarSize]; omega
  have hu := gStarUnwrapAllL_size (i := i) hlc (fvarsQ (seqToForm Γ Δ)) d0
  have hU := Nat.le_trans hu (Nat.add_le_add hBaseSz
    (mul_sq_bound (c := 3) (d := 8) (x := B) hfv (by simp only [seqSize] at h2 ⊢; omega)))
  dsimp only [d0, seqToForm] at hU ⊢; omega

private theorem gStarUseCtxAt_size {i : Nat} (ctxForms : List QForm) (idx : Nat)
    (prev : List SeqPair) (hidx : idx < prev.length)
    (hmem : CtxMem prev ctxForms) (hlc : CtxLc prev) :
    let s := prev.getD idx ([], [])
    let M := seqSize s.1 s.2 + qListSize ctxForms + ctxForms.length + 2
    gStarSize (gStarUseCtxAtProof (i := i) ctxForms idx prev hidx hmem hlc) ≤ 80 * (M * M) := by
  set s := prev.getD idx ([], [])
  let sf := seqToForm s.1 s.2; let cf := closeVars (fvarsQ sf) sf
  let M := seqSize s.1 s.2 + qListSize ctxForms + ctxForms.length + 2
  have hM3 : 3 ≤ M := by simp only [M, seqSize]; omega
  have hM2 : M ≤ M * M := Nat.le_mul_of_pos_right M (by omega)
  have hs1L : s.1.length ≤ seqSize s.1 s.2 :=
    Nat.le_trans (list_length_le_qListSize s.1) (by simp only [seqSize]; omega)
  have hcfSz : qSize cf ≤ 6 * M := Nat.le_trans (qSize_closeVars_seqToForm s.1 s.2) (by simp only [M]; omega)
  have hCloseSz := unwrapSeq_size (i := i) M (hlc idx hidx) (fun _ => List.mem_append_left ctxForms)
    (by dsimp only [s, M]; omega) (by dsimp only [s, M]; simp only [seqSize, qListSize_append]; omega)
  have hTakeSz : qListSize (ctxForms.take (ctxForms.idxOf cf)) + qSize cf +
      qListSize (ctxForms.drop (ctxForms.idxOf cf + 1)) = qListSize ctxForms := by
    conv_rhs => rw [ctxSplit ctxForms cf (hmem idx hidx)]
    simp only [qListSize_append, qListSize]; omega
  let mid := s.1 ++ ctxForms.take (ctxForms.idxOf cf); let suf := ctxForms.drop (ctxForms.idxOf cf + 1)
  have hMidLen : mid.length ≤ 1 * M := by
    simp only [mid, List.length_append, List.length_take, Nat.one_mul, M, seqSize] at hs1L ⊢; omega
  let dClose := gStarUnwrapAllL (i := i) (Γ := s.1 ++ ctxForms) (hlc idx hidx) (fvarsQ sf)
    (.impL (qConj s.1) (qDisj s.2)
      (gStarConjRList s.1 (fun f hf => .ax f (List.mem_append_left _ hf) mem_cons_self))
      (gStarDisjLList s.2 (fun f hf => .ax f mem_cons_self hf)))
  let dPull := gStarCastL (ctxPullEq cf mid suf)
    (gStarMoveLLeft [cf] cf mid (suf := suf) (gStarCastL (ctxEq1 s.1 ctxForms cf (hmem idx hidx)) dClose))
  have hPullSz : gStarSize dPull ≤ 68 * (M * M) := by
    have h1 := Nat.le_trans (gStarMoveLLeft_size [cf] cf mid (suf := suf)
        (gStarCastL (ctxEq1 s.1 ctxForms cf (hmem idx hidx)) dClose))
      (Nat.add_le_add_left (mul_sq_bound (c := 1) (d := 8) (x := M) hMidLen (by
        simp only [mid, suf, M, seqSize, qListSize_append, qListSize] at hTakeSz hcfSz ⊢; omega)) _)
    simp only [dPull, dClose, sf, s, gStarSize_castL] at h1 hCloseSz ⊢; omega
  change gStarSize (gStarCastL (ctxEq2 s.1 ctxForms cf (hmem idx hidx))
    (gStarMoveLRight [] cf mid (suf := suf) (.contractL cf dPull))) ≤ 80 * (M * M)
  rw [gStarSize_castL]
  have hCon : seqSize (cf :: (mid ++ suf)) s.2 ≤ 8 * M := by
    simp only [mid, suf, seqSize, qListSize_append, qListSize, M] at hTakeSz ⊢; omega
  have h1 := Nat.le_trans (gStarMoveLRight_size [] cf mid (suf := suf) (.contractL cf dPull))
    (Nat.add_le_add_left (mul_sq_bound (c := 1) (d := 8) (x := M) hMidLen
      (by simp only [List.nil_append, seqSize, qListSize_append, qListSize] at hCon ⊢; omega)) _)
  have h8m : 8 * M ≤ 4 * (M * M) := by
    have := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right M hM3); rw [← Nat.mul_assoc] at this; omega
  simp only [gStarSize, List.nil_append] at h1 ⊢; omega

private theorem gDagLine_ctx_fresh {q : Nat} {ctxForms : List QForm}
    (hClosed : ∀ c ∈ ctxForms, ∀ v, usesVarQ v c = false)
    {Γ Δ : List QForm} {A : QForm} (hF : freshForSeq q Γ Δ A = true) :
    freshForSeq q (Γ ++ ctxForms) Δ A = true := by
  simp only [freshForSeq, List.any_append, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, List.any_eq_false] at hF ⊢
  exact ⟨⟨⟨hF.1.1, fun c hc => by rw [hClosed c hc q]; exact Bool.false_ne_true⟩, hF.1.2⟩, hF.2⟩

private def castSeq {i : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List QForm} (h₁ : Γ₁ = Γ₂) (h₂ : Δ₁ = Δ₂)
    (d : GStarProof i Γ₁ Δ₁) : GStarProof i Γ₂ Δ₂ := h₁ ▸ h₂ ▸ d
private def castApp {i : Nat} {ctx Γ₁ Γ₂ Δ₁ Δ₂ : List QForm} (h₁ : Γ₁ = Γ₂) (h₂ : Δ₁ = Δ₂)
    (d : GStarProof i (Γ₁ ++ ctx) Δ₁) : GStarProof i (Γ₂ ++ ctx) Δ₂ := h₁ ▸ h₂ ▸ d
@[simp] private theorem gStarSize_castSeq {i : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List QForm}
    (h₁ : Γ₁ = Γ₂) (h₂ : Δ₁ = Δ₂) (d : GStarProof i Γ₁ Δ₁) :
    gStarSize (castSeq h₁ h₂ d) = gStarSize d := by subst h₁; subst h₂; rfl
@[simp] private theorem gStarSize_castApp {i : Nat} {ctx Γ₁ Γ₂ Δ₁ Δ₂ : List QForm}
    (h₁ : Γ₁ = Γ₂) (h₂ : Δ₁ = Δ₂) (d : GStarProof i (Γ₁ ++ ctx) Δ₁) :
    gStarSize (castApp h₁ h₂ d) = gStarSize d := by subst h₁; subst h₂; rfl

private theorem gdl_u {s₁ s₂ g K : Nat} (hs : s₁ = s₂) (hg : g ≤ 8000 * K) :
    s₁ + g ≤ s₂ + 16000 * K :=
  hs ▸ Nat.add_le_add_left (Nat.le_trans hg (Nat.mul_le_mul_right K (by decide))) s₁
private theorem seqEq {a₁ a₂ b₁ b₂ : List QForm} (h₁ : a₁ = a₂) (h₂ : b₁ = b₂) :
    seqSize a₁ b₁ = seqSize a₂ b₂ := h₁ ▸ h₂ ▸ rfl
private theorem eq_app {ctxForms l₁ l₂ : List QForm} (h : l₁ = l₂) : l₁ ++ ctxForms = l₂ ++ ctxForms :=
  congrArg (· ++ ctxForms) h
private theorem gdl_ua {ctx l₁ l₂ r₁ r₂ : List QForm} {g K : Nat}
    (h₁ : l₁ = l₂) (h₂ : r₁ = r₂) (hg : g ≤ 8000 * K) :
    seqSize (l₁ ++ ctx) r₁ + g ≤ seqSize (l₂ ++ ctx) r₂ + 16000 * K :=
  gdl_u (seqEq (eq_app h₁) h₂) hg
private theorem gdl_ba {ctx l₁ l₂ r₁ r₂ : List QForm} {g₁ g₂ K : Nat}
    (h₁ : l₁ = l₂) (h₂ : r₁ = r₂) (h1 : g₁ ≤ 8000 * K) (h2 : g₂ ≤ 8000 * K) :
    seqSize (l₁ ++ ctx) r₁ + (g₁ + g₂) ≤ seqSize (l₂ ++ ctx) r₂ + 16000 * K :=
  h₁ ▸ h₂ ▸ Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add h1 h2)
    (Nat.le_trans (Nat.le_of_eq (Nat.add_mul 8000 8000 K).symm)
      (Nat.mul_le_mul_right K (by decide)))) _

private def gDagLineBody {i : Nat} (ctxForms : List QForm)
    (hClosed : ∀ c ∈ ctxForms, ∀ v, usesVarQ v c = false)
    {prev : List SeqPair}
    (hUse : ∀ idx, idx < prev.length →
      GStarProof (i + 1) ((prev.getD idx ([], [])).1 ++ ctxForms) (prev.getD idx ([], [])).2)
    (lhs rhs : List QForm) (rule : GDAGRule)
    (hv : (GDAGLine.mk lhs rhs rule).isValid (some i) prev = true) :
    GStarProof (i + 1) (lhs ++ ctxForms) rhs :=
  match rule, isValid_ruleSpec hv with
  | .ax A, p => .ax A (List.mem_append_left _ p.1) p.2
  | .botL, p => .botL (List.mem_append_left _ p)
  | .topR, p => .topR p
  | .weakenL idx A, p => castApp p.2.1.symm p.2.2.symm (.weakenL A (hUse idx p.1))
  | .weakenR idx A, p => castApp p.2.1.symm p.2.2.symm (.weakenR A (hUse idx p.1))
  | .contractL idx A, p => castApp p.2.1.symm p.2.2.2.symm (.contractL A (castApp p.2.2.1 rfl (hUse idx p.1)))
  | .contractR idx A, p => castApp p.2.2.1.symm p.2.1.symm (.contractR A (castApp rfl p.2.2.2 (hUse idx p.1)))
  | .exchangeL idx Γ₁ Γ₂ A B', p =>
      castSeq ((eq_app p.2.2.1).trans (List.append_assoc _ _ _)).symm p.2.2.2.symm
        (.exchangeL (Γ₁ := Γ₁) (Γ₂ := Γ₂ ++ ctxForms) A B'
          (castSeq ((eq_app p.2.1).trans (List.append_assoc _ _ _)) rfl (hUse idx p.1)))
  | .exchangeR idx _ _ A B', p => castApp p.2.1.symm p.2.2.2.symm (.exchangeR A B' (castApp rfl p.2.2.1 (hUse idx p.1)))
  | .negL idx A, p => castApp p.2.1.symm rfl (.negL A (castApp rfl p.2.2 (hUse idx p.1)))
  | .negR idx A, p => castApp rfl p.2.2.symm (.negR A (castApp p.2.1 rfl (hUse idx p.1)))
  | .andL idx A B', p => castApp p.2.1.symm p.2.2.2.symm (.andL A B' (castApp p.2.2.1 rfl (hUse idx p.1)))
  | .andR idx₁ idx₂ A B', p =>
      castApp rfl p.2.2.1.symm (.andR A B' (castApp p.2.2.2.1 p.2.2.2.2.1 (hUse idx₁ p.1))
        (castApp p.2.2.2.2.2.1 p.2.2.2.2.2.2 (hUse idx₂ p.2.1)))
  | .orL idx₁ idx₂ A B', p =>
      castApp p.2.2.1.symm rfl (.orL A B' (castApp p.2.2.2.1 p.2.2.2.2.1 (hUse idx₁ p.1))
        (castApp p.2.2.2.2.2.1 p.2.2.2.2.2.2 (hUse idx₂ p.2.1)))
  | .orR idx A B', p => castApp p.2.1.symm p.2.2.1.symm (.orR A B' (castApp rfl p.2.2.2 (hUse idx p.1)))
  | .impL idx₁ idx₂ A B', p =>
      castApp p.2.2.1.symm rfl (.impL A B' (castApp p.2.2.2.1 p.2.2.2.2.1 (hUse idx₁ p.1))
        (castApp p.2.2.2.2.2.1 p.2.2.2.2.2.2 (hUse idx₂ p.2.1)))
  | .impR idx A B', p => castApp rfl p.2.1.symm (.impR A B' (castApp p.2.2.1 p.2.2.2 (hUse idx p.1)))
  | .exR idx A B', p => castApp p.2.2.1.symm p.2.2.2.1.symm (.exR A B' p.2.1 (castApp rfl p.2.2.2.2 (hUse idx p.1)))
  | .exL idx A q, p =>
      castApp p.2.1.symm rfl
        (.exL A q (gDagLine_ctx_fresh hClosed p.2.2.1) (castApp p.2.2.2.1 p.2.2.2.2 (hUse idx p.1)))
  | .allL idx A B', p => castApp p.2.2.2.1.symm p.2.2.1.symm (.allL A B' p.2.1 (castApp p.2.2.2.2 rfl (hUse idx p.1)))
  | .allR idx A q, p =>
      castApp rfl p.2.1.symm
        (.allR A q (gDagLine_ctx_fresh hClosed p.2.2.1) (castApp p.2.2.2.1 p.2.2.2.2 (hUse idx p.1)))
  | .cut idx₁ idx₂ A, p =>
      .cut A (isSigmaQ_mono (Nat.le_succ i) A p.2.2.1)
        (castApp p.2.2.2.1 p.2.2.2.2.1 (hUse idx₁ p.1)) (castApp p.2.2.2.2.2.1 p.2.2.2.2.2.2 (hUse idx₂ p.2.1))

private theorem gDagLineBody_size {i M : Nat} (ctxForms : List QForm)
    (hClosed : ∀ c ∈ ctxForms, ∀ v, usesVarQ v c = false)
    {prev : List SeqPair}
    (hUse : ∀ idx, idx < prev.length →
      GStarProof (i + 1) ((prev.getD idx ([], [])).1 ++ ctxForms) (prev.getD idx ([], [])).2)
    (hM : ∀ idx (hidx : idx < prev.length), gStarSize (hUse idx hidx) ≤ 8000 * M)
    (lhs rhs : List QForm) (rule : GDAGRule)
    (hv : (GDAGLine.mk lhs rhs rule).isValid (some i) prev = true) :
    gStarSize (gDagLineBody ctxForms hClosed hUse lhs rhs rule hv) ≤
      seqSize (lhs ++ ctxForms) rhs + 16000 * M := by
  have p := isValid_ruleSpec hv
  cases rule <;> dsimp only [gDagLineBody] <;> simp only [gStarSize_castSeq, gStarSize_castApp, gStarSize] <;>
    try exact Nat.le_add_right _ _
  · exact gdl_ua p.2.1.symm p.2.2.symm (hM _ _)
  · exact gdl_ua p.2.1.symm p.2.2.symm (hM _ _)
  · exact gdl_ua p.2.1.symm p.2.2.2.symm (hM _ _)
  · exact gdl_ua p.2.2.1.symm p.2.1.symm (hM _ _)
  · exact gdl_u (seqEq ((eq_app p.2.2.1).trans (List.append_assoc _ _ _)).symm p.2.2.2.symm) (hM _ _)
  · exact gdl_ua p.2.1.symm p.2.2.2.symm (hM _ _)
  · exact gdl_ua p.2.1.symm rfl (hM _ _)
  · exact gdl_ua rfl p.2.2.symm (hM _ _)
  · exact gdl_ua p.2.1.symm p.2.2.2.symm (hM _ _)
  · exact gdl_ba rfl p.2.2.1.symm (hM _ _) (hM _ _)
  · exact gdl_ba p.2.2.1.symm rfl (hM _ _) (hM _ _)
  · exact gdl_ua p.2.1.symm p.2.2.1.symm (hM _ _)
  · exact gdl_ba p.2.2.1.symm rfl (hM _ _) (hM _ _)
  · exact gdl_ua rfl p.2.1.symm (hM _ _)
  · exact gdl_ua p.2.2.1.symm p.2.2.2.1.symm (hM _ _)
  · exact gdl_ua p.2.1.symm rfl (hM _ _)
  · exact gdl_ua p.2.2.2.1.symm p.2.2.1.symm (hM _ _)
  · exact gdl_ua rfl p.2.1.symm (hM _ _)
  · exact gdl_ba rfl rfl (hM _ _) (hM _ _)

private theorem lcQ_seqToForm_of_valid {i : Nat} {prev : List (List QForm × List QForm)}
    {ln : GDAGLine} (hv : ln.isValid (some i) prev = true) :
    lcQ 0 (seqToForm ln.lhs ln.rhs) = true := by
  simp only [GDAGLine.isValid, lineFormulasAllowed, Bool.and_eq_true] at hv
  exact (andMp (by simpa only [IsSigmaQ] using isSigmaQ_seqToForm hv.1.1 hv.1.2)).2

private def gDagLineToGStarProof {i : Nat} (prev : List SeqPair) (ctxForms : List QForm)
    (hClosed : CtxClosed ctxForms) (hmem : CtxMem prev ctxForms) (hlc : CtxLc prev)
    (ln : GDAGLine) (hv : ln.isValid (some i) prev = true) :
    GStarProof (i + 1) ctxForms
      [closeVars (fvarsQ (seqToForm ln.lhs ln.rhs)) (seqToForm ln.lhs ln.rhs)] :=
  let hUse : ∀ idx, idx < prev.length →
      GStarProof (i + 1) ((prev.getD idx ([], [])).1 ++ ctxForms) (prev.getD idx ([], [])).2 :=
    fun idx hidx => gStarUseCtxAtProof ctxForms idx prev hidx hmem hlc
  let hBody := gDagLineBody ctxForms hClosed hUse ln.lhs ln.rhs ln.rule hv
  let dPack := gStarPackDisjR ln.rhs (gStarCastR (List.append_nil ln.rhs).symm hBody)
  gStarWrapAllR ctxForms hClosed (lcQ_seqToForm_of_valid hv) (fvarsQ (seqToForm ln.lhs ln.rhs))
    (.impR (qConj ln.lhs) (qDisj ln.rhs) (gStarUnpackConjL ln.lhs dPack))

private theorem gDagLineToGStar_size {i : Nat} (B : Nat) (hB1 : 1 ≤ B)
    (prev : List SeqPair) (ctxForms : List QForm)
    (hClosed : CtxClosed ctxForms) (hmem : CtxMem prev ctxForms) (hlc : CtxLc prev)
    (hPrevB : ∀ k < prev.length, seqSize (prev.getD k ([], [])).1 (prev.getD k ([], [])).2 ≤ B)
    (hCtxSize : qListSize ctxForms ≤ 6 * B) (hCtxLen : ctxForms.length ≤ B)
    (ln : GDAGLine) (hv : ln.isValid (some i) prev = true) (hLnB : seqSize ln.lhs ln.rhs ≤ B) :
    gStarSize (gDagLineToGStarProof prev ctxForms hClosed hmem hlc ln hv) ≤ 17000 * (B * (B * B)) := by
  let hUse : ∀ idx, idx < prev.length →
      GStarProof (i + 1) ((prev.getD idx ([], [])).1 ++ ctxForms) (prev.getD idx ([], [])).2 :=
    fun idx hidx => gStarUseCtxAtProof ctxForms idx prev hidx hmem hlc
  have hUseSz : ∀ idx (hidx : idx < prev.length), gStarSize (hUse idx hidx) ≤ 8000 * (B * B) := by
    intro idx hidx
    have hM : seqSize (prev.getD idx ([], [])).1 (prev.getD idx ([], [])).2 +
        qListSize ctxForms + ctxForms.length + 2 ≤ 10 * B := by have := hPrevB idx hidx; omega
    exact Nat.le_trans (gStarUseCtxAt_size (i := i) ctxForms idx prev hidx hmem hlc)
      (Nat.le_trans (Nat.mul_le_mul_left 80 (mul_sq_bound (c := 10) (d := 10) (x := B) hM hM))
        (by rw [← Nat.mul_assoc]))
  let hBodyP := gDagLineBody ctxForms hClosed hUse ln.lhs ln.rhs ln.rule hv
  have hBodyB : gStarSize hBodyP ≤ seqSize (ln.lhs ++ ctxForms) ln.rhs + 16000 * (B * B) :=
    gDagLineBody_size ctxForms hClosed hUse hUseSz ln.lhs ln.rhs ln.rule hv
  let dPack := gStarPackDisjR ln.rhs (gStarCastR (List.append_nil ln.rhs).symm hBodyP)
  let dUnp := gStarUnpackConjL ln.lhs dPack
  let dImp : GStarProof (i + 1) ctxForms [seqToForm ln.lhs ln.rhs] := .impR (qConj ln.lhs) (qDisj ln.rhs) dUnp
  have hB2 := Nat.le_mul_of_pos_right B hB1; have hB3 := Nat.le_mul_of_pos_left (B * B) hB1
  have hlr := list_length_le_qListSize ln.rhs; have hll := list_length_le_qListSize ln.lhs
  have hqd := qSize_qDisj ln.rhs
  have hsf : qSize (seqToForm ln.lhs ln.rhs) ≤ 3 * B :=
    Nat.le_trans (qSize_seqToForm_le_three ln.lhs ln.rhs) (Nat.mul_le_mul_left 3 hLnB)
  have hfv : (fvarsQ (seqToForm ln.lhs ln.rhs)).length ≤ 3 * B :=
    Nat.le_trans (fvarsQ_length_le (seqToForm ln.lhs ln.rhs)) hsf
  have h1 : gStarSize dPack ≤ gStarSize hBodyP + 40 * (B * (B * B)) := by
    have hp := Nat.le_trans (gStarPackDisjR_size ln.rhs (gStarCastR (List.append_nil ln.rhs).symm hBodyP))
      (Nat.add_le_add_left (mul_cube_bound (d := 2) (e := 2) (f := 10) (x := B)
        (by simp only [seqSize] at hLnB ⊢; omega) (by simp only [seqSize] at hLnB ⊢; omega)
        (by simp only [seqSize, qListSize, qListSize_append] at hLnB ⊢; omega)) _)
    dsimp only [dPack]; rw [gStarSize_castR] at hp; omega
  have h2 : gStarSize dUnp ≤ gStarSize dPack + 56 * (B * (B * B)) := by
    have hu := Nat.le_trans (gStarUnpackConjL_size ln.lhs dPack)
      (Nat.add_le_add_left (mul_cube_bound (d := 2) (e := 2) (f := 14) (x := B)
        (by simp only [seqSize] at hLnB ⊢; omega) (by simp only [seqSize] at hLnB ⊢; omega)
        (by simp only [seqSize, qListSize] at hLnB ⊢; omega)) _)
    dsimp only [dUnp]; omega
  have h3 := Nat.le_trans (gStarWrapAllR_size ctxForms hClosed (lcQ_seqToForm_of_valid hv)
      (fvarsQ (seqToForm ln.lhs ln.rhs)) dImp)
    (Nat.add_le_add_left (mul_sq_bound (c := 3) (d := 14) (x := B) (by omega) (by omega)) _)
  have his : seqSize ctxForms [seqToForm ln.lhs ln.rhs] ≤ 10 * B := by simp only [seqSize, qListSize]; omega
  have hbs : seqSize (ln.lhs ++ ctxForms) ln.rhs ≤ 7 * B := by
    simp only [seqSize, qListSize_append] at hLnB ⊢; omega
  change gStarSize (gStarWrapAllR ctxForms hClosed (lcQ_seqToForm_of_valid hv)
    (fvarsQ (seqToForm ln.lhs ln.rhs)) dImp) ≤ _
  have himp : gStarSize dImp = seqSize ctxForms [seqToForm ln.lhs ln.rhs] + gStarSize dUnp := rfl
  omega

private theorem hv_nil_1 {b : Option Nat} {p : List SeqPair} {last : GDAGLine}
    (hv : gDagLinesValid b p [last] = true) : last.isValid b p = true := (andMp hv).1
private theorem hv_cons_1 {b : Option Nat} {p : List SeqPair} {ln : GDAGLine} {rest : List GDAGLine} {last : GDAGLine}
    (hv : gDagLinesValid b p ((ln :: rest) ++ [last]) = true) : ln.isValid b p = true := (andMp hv).1
private theorem hv_cons_2 {b : Option Nat} {p : List SeqPair} {ln : GDAGLine} {rest : List GDAGLine} {last : GDAGLine}
    (hv : gDagLinesValid b p ((ln :: rest) ++ [last]) = true) :
    gDagLinesValid b (p ++ [(ln.lhs, ln.rhs)]) (rest ++ [last]) = true := (andMp hv).2
private theorem ext_closed {ctxForms : List QForm} (cf : QForm) (hClosed : CtxClosed ctxForms)
    (hEq : ∀ v, usesVarQ v cf = false) : CtxClosed (cf :: ctxForms) := fun c hc v => by
  rcases List.mem_cons.mp hc with rfl | hc'; exact hEq v; exact hClosed c hc' v
private theorem ext_mem {ctxForms : List QForm} {prev : List SeqPair} {ln : GDAGLine}
    (hmem : CtxMem prev ctxForms) :
    CtxMem (prev ++ [(ln.lhs, ln.rhs)])
      (closeVars (fvarsQ (seqToForm ln.lhs ln.rhs)) (seqToForm ln.lhs ln.rhs) :: ctxForms) := by
  intro k hk; rw [getD_append_singleton _ _ _ hk]; split
  · exact mem_cons_of_mem _ (hmem k ‹_›)
  · exact mem_cons_self
private theorem ext_lc {i : Nat} {prev : List SeqPair} {ln : GDAGLine}
    (hlc : CtxLc prev) (hv : ln.isValid (some i) prev = true) : CtxLc (prev ++ [(ln.lhs, ln.rhs)]) := by
  intro k hk; rw [getD_append_singleton _ _ _ hk]; split
  · exact hlc k ‹_›
  · exact lcQ_seqToForm_of_valid hv
private def castCloseEq {i : Nat} {ctxForms l₁ l₂ r₁ r₂ : List QForm} (h1 : l₁ = l₂) (h2 : r₁ = r₂)
    (d : GStarProof (i + 1) ctxForms [closeVars (fvarsQ (seqToForm l₁ r₁)) (seqToForm l₁ r₁)]) :
    GStarProof (i + 1) ctxForms [closeVars (fvarsQ (seqToForm l₂ r₂)) (seqToForm l₂ r₂)] :=
  h1 ▸ h2 ▸ d
private theorem gStarSize_castClose {i : Nat} {ctxForms l₁ l₂ r₁ r₂ : List QForm} (h1 : l₁ = l₂) (h2 : r₁ = r₂)
    (d : GStarProof (i + 1) ctxForms [closeVars (fvarsQ (seqToForm l₁ r₁)) (seqToForm l₁ r₁)]) :
    gStarSize (castCloseEq h1 h2 d) = gStarSize d := by subst h1; subst h2; rfl
private theorem isSigmaQ_neg_close_of_valid {i : Nat} {prev : List SeqPair}
    {ln : GDAGLine} (hv : ln.isValid (some i) prev = true) :
    IsSigmaQ (i + 1) (.neg (closeVars (fvarsQ (seqToForm ln.lhs ln.rhs))
      (seqToForm ln.lhs ln.rhs))) = true := by
  simp only [GDAGLine.isValid, lineFormulasAllowed, Bool.and_eq_true, isSigmaQ_neg] at hv ⊢
  exact isPiQ_closeVars (isPiQ_seqToForm hv.1.1 hv.1.2) _

private def gDagLinesToGStarProof {i : Nat} {Γ Δ : List QForm}
    (last : GDAGLine) (hLast : last.lhs = Γ ∧ last.rhs = Δ) :
    ∀ (rest : List GDAGLine) (prev : List SeqPair) (ctxForms : List QForm),
      CtxClosed ctxForms → CtxMem prev ctxForms → CtxLc prev →
      gDagLinesValid (some i) prev (rest ++ [last]) = true →
      GStarProof (i + 1) ctxForms [closeVars (fvarsQ (seqToForm Γ Δ)) (seqToForm Γ Δ)]
  | [], prev, ctxForms, hClosed, hmem, hlc, hv =>
      castCloseEq hLast.1 hLast.2
        (gDagLineToGStarProof prev ctxForms hClosed hmem hlc last (hv_nil_1 hv))
  | ln :: rest, prev, ctxForms, hClosed, hmem, hlc, hv =>
      let cf := closeVars (fvarsQ (seqToForm ln.lhs ln.rhs)) (seqToForm ln.lhs ln.rhs)
      let hv1 := hv_cons_1 hv
      let dLn := gDagLineToGStarProof prev ctxForms hClosed hmem hlc ln hv1
      let dRest := gDagLinesToGStarProof last hLast rest (prev ++ [(ln.lhs, ln.rhs)]) (cf :: ctxForms)
        (ext_closed cf hClosed (fun w => usesVarQ_closeVars_fvars w _))
        (ext_mem hmem) (ext_lc hlc hv1) (hv_cons_2 hv)
      let goalF := closeVars (fvarsQ (seqToForm Γ Δ)) (seqToForm Γ Δ)
      .cut (.neg cf) (isSigmaQ_neg_close_of_valid hv1)
        (.negR cf dRest) (.negL cf (.exchangeR (Δ₁ := []) goalF cf (.weakenR goalF dLn)))

private theorem gDagLinesToGStar_size {i : Nat} {Γ Δ : List QForm} (B : Nat) (hB1 : 1 ≤ B)
    (last : GDAGLine) (hLast : last.lhs = Γ ∧ last.rhs = Δ) :
    ∀ (rest : List GDAGLine) (prev : List SeqPair) (ctxForms : List QForm)
      (hClosed : CtxClosed ctxForms) (hmem : CtxMem prev ctxForms) (hlc : CtxLc prev)
      (_hPrevB : ∀ k < prev.length, seqSize (prev.getD k ([], [])).1 (prev.getD k ([], [])).2 ≤ B)
      (_hCtxSize : qListSize ctxForms + 6 * gDagLinesSize rest + 6 * seqSize last.lhs last.rhs ≤ 6 * B)
      (_hCtxLen : ctxForms.length + rest.length + 1 ≤ B)
      (hv : gDagLinesValid (some i) prev (rest ++ [last]) = true),
      gStarSize (gDagLinesToGStarProof (i := i) last hLast rest prev ctxForms hClosed hmem hlc hv) ≤
        (rest.length + 1) * (17100 * (B * (B * B))) := by
  intro rest
  induction rest with
  | nil =>
      intro prev ctxForms hClosed hmem hlc hPrevB hCtxS hCtxL hv
      dsimp only [gDagLinesToGStarProof]
      rw [gStarSize_castClose]
      have hd := gDagLineToGStar_size B hB1 prev ctxForms hClosed hmem hlc hPrevB
        (by omega) (by omega) last (hv_nil_1 hv) (by omega)
      simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega
  | cons ln rest ih =>
      intro prev ctxForms hClosed hmem hlc hPrevB hCtxS hCtxL hv
      dsimp only [gDagLinesToGStarProof]
      have hv1 := hv_cons_1 hv
      have hLnB : seqSize ln.lhs ln.rhs ≤ B := by simp only [gDagLinesSize] at hCtxS; omega
      have hdLn := gDagLineToGStar_size B hB1 prev ctxForms hClosed hmem hlc hPrevB
        (by omega) (by omega) ln hv1 hLnB
      let cf := closeVars (fvarsQ (seqToForm ln.lhs ln.rhs)) (seqToForm ln.lhs ln.rhs)
      have hcfSz := qSize_closeVars_seqToForm ln.lhs ln.rhs
      have hdRest := ih (prev ++ [(ln.lhs, ln.rhs)]) (cf :: ctxForms)
        (ext_closed cf hClosed (fun w => usesVarQ_closeVars_fvars w _))
        (ext_mem hmem) (ext_lc hlc hv1)
        (fun k hk => by rw [getD_append_singleton _ _ _ hk]; split <;> [exact hPrevB k ‹_›; exact hLnB])
        (by simp only [cf, qListSize, gDagLinesSize] at hCtxS ⊢; omega)
        (by simp only [List.length_cons] at hCtxL ⊢; omega) (hv_cons_2 hv)
      simp only [gStarSize, seqSize, qListSize, qSize, List.nil_append, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      have hgoalSz : qSize (closeVars (fvarsQ (seqToForm Γ Δ)) (seqToForm Γ Δ)) ≤ 6 * B := by
        rw [← hLast.1, ← hLast.2]; have := qSize_closeVars_seqToForm last.lhs last.rhs; omega
      have hB2 := Nat.le_mul_of_pos_right B hB1
      have hB3 := Nat.le_mul_of_pos_left (B * B) hB1
      simp only [cf, Nat.add_mul, Nat.one_mul] at hcfSz hdRest ⊢; omega

private theorem gDag_last_eq {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) :
    (π.lines.getLast π.nonempty).lhs = Γ ∧ (π.lines.getLast π.nonempty).rhs = Δ := by
  have hlen : 0 < π.lines.length := List.length_pos_of_ne_nil π.nonempty
  have hget : π.lines.getD (π.lines.length - 1) ⟨[], [], .botL⟩ = π.lines.getLast π.nonempty := by
    simp only [List.getD_eq_getElem?_getD, List.getLast_eq_getElem]
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
  simpa only [hget] using π.last_eq

private theorem gDag_pref_valid {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) :
    gDagLinesValid (some i) [] (π.lines.dropLast ++ [π.lines.getLast π.nonempty]) = true := by
  have h := π.valid; rwa [← List.dropLast_append_getLast π.nonempty] at h

private theorem gDag_last_isValid {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) :
    (π.lines.getLast π.nonempty).isValid (some i)
      (π.lines.dropLast.map (fun l => (l.lhs, l.rhs))) = true := by
  have hv := gDag_pref_valid π
  suffices ∀ p l, gDagLinesValid (some i) p (l ++ [π.lines.getLast π.nonempty]) = true →
      (π.lines.getLast π.nonempty).isValid (some i) (p ++ l.map (fun x => (x.lhs, x.rhs))) = true by
    simpa only [List.nil_append] using this [] π.lines.dropLast hv
  intro p l; induction l generalizing p with
  | nil =>
      intro h; simp only [List.nil_append, gDagLinesValid, Bool.and_eq_true] at h
      simpa only [List.map_nil, List.append_nil] using h.1
  | cons x xs ih =>
      intro h; simp only [List.cons_append, gDagLinesValid, Bool.and_eq_true] at h
      simpa only [List.map_cons, List.append_assoc, List.singleton_append] using ih _ h.2

private theorem gDag_goal_sigma {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) :
    IsSigmaQ (i + 1) (.neg (closeVars (fvarsQ (seqToForm Γ Δ)) (seqToForm Γ Δ))) = true := by
  have hv := gDag_last_isValid π; have hl := gDag_last_eq π
  simp only [GDAGLine.isValid, lineFormulasAllowed, Bool.and_eq_true, isSigmaQ_neg] at hv ⊢
  rw [hl.1, hl.2] at hv; exact isPiQ_closeVars (isPiQ_seqToForm hv.1.1 hv.1.2) _

private theorem gDag_sf_lc {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) :
    lcQ 0 (seqToForm Γ Δ) = true := by
  have h := lcQ_seqToForm_of_valid (gDag_last_isValid π)
  have ⟨h1, h2⟩ := gDag_last_eq π
  simpa only [h1, h2] using h

private theorem closed_nil : CtxClosed [] := fun _ hc _ => absurd hc List.not_mem_nil
private theorem mem_empty {P : Nat → Prop} : ∀ k < ([] : List SeqPair).length, P k :=
  fun _ h => absurd h (Nat.not_lt_zero _)

private abbrev nxtGoal (Γ Δ : List QForm) : QForm := closeVars (fvarsQ (seqToForm Γ Δ)) (seqToForm Γ Δ)
private def nxtD1 {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) :
    GStarProof (i + 1) Γ (.neg (nxtGoal Γ Δ) :: Δ) :=
  .negR (nxtGoal Γ Δ) (gStarUnwrapAllL (gDag_sf_lc π) _ (gStarUseSeqForm Γ Δ))
private def nxtD2 {i : Nat} {Γ Δ : List QForm} (hC : GStarProof (i + 1) [] [nxtGoal Γ Δ]) :
    GStarProof (i + 1) (.neg (nxtGoal Γ Δ) :: Γ) Δ :=
  gStarCastR (List.append_nil Δ)
    (gStarWeakenRList Δ (.negL (nxtGoal Γ Δ) (gStarCastL (List.append_nil Γ) (gStarWeakenLList Γ hC))))

/-- Simulate any DAG `G_i` proof `π : GDAGProof i Γ Δ` as a tree-like `G_{i+1}^*` proof. -/
def gDagToNextGStar {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) : GStarProof (i + 1) Γ Δ :=
  let hClosed := gDagLinesToGStarProof (i := i) (π.lines.getLast π.nonempty) (gDag_last_eq π)
    π.lines.dropLast [] [] closed_nil mem_empty mem_empty (gDag_pref_valid π)
  .cut (.neg (nxtGoal Γ Δ)) (gDag_goal_sigma π) (nxtD1 π) (nxtD2 hClosed)

/-- **Polynomial Hierarchy Simulation (`G_i ≤_p G_{i+1}^*`, `[propext, Quot.sound]`):**
`gDagToNextGStar π` has tree-like size `≤ 17300 * (gDagSize π + 1) ^ 4`. -/
theorem gDag_to_next_gStar_size {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) :
    gStarSize (gDagToNextGStar π) ≤ 17300 * (gDagSize π + 1) ^ 4 := by
  let B := gDagSize π + 1
  have hB1 : 1 ≤ B := by simp only [B]; omega
  let pref := π.lines.dropLast; let last := π.lines.getLast π.nonempty
  have hApp : π.lines = pref ++ [last] := (List.dropLast_append_getLast π.nonempty).symm
  have hLastEq := gDag_last_eq π
  have hSzSplit : gDagLinesSize pref + seqSize last.lhs last.rhs = gDagSize π := by
    dsimp only [gDagSize]; rw [hApp, gDagLinesSize_append]; simp only [gDagLinesSize, Nat.add_zero]
  have hLenLe : ∀ ls : List GDAGLine, ls.length ≤ gDagLinesSize ls := fun ls => by
    induction ls with
    | nil => exact Nat.le_refl 0
    | cons _ _ ih => simp only [List.length_cons, gDagLinesSize, seqSize]; omega
  have hPrefLen : pref.length + 1 ≤ B := by
    have h1 := hLenLe π.lines
    have h2 : π.lines.length = pref.length + 1 := by rw [hApp, List.length_append, List.length_singleton]
    dsimp only [B, gDagSize]; omega
  have hv := gDag_pref_valid π
  have hClosedB := gDagLinesToGStar_size (i := i) B hB1 last hLastEq pref [] []
    closed_nil mem_empty mem_empty mem_empty
    (by simp only [qListSize, B]; omega) (by simp only [List.length_nil]; omega) hv
  let hClosed := gDagLinesToGStarProof (i := i) last hLastEq pref [] [] closed_nil mem_empty mem_empty hv
  have hSeqB : seqSize Γ Δ + 1 ≤ B :=
    Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.le_of_eq (seqEq hLastEq.1 hLastEq.2).symm)
      (by dsimp only [B, last] at *; omega))
  simp only [seqSize] at hSeqB
  have hΓL := list_length_le_qListSize Γ; have hΔL := list_length_le_qListSize Δ
  have hsfSz : qSize (seqToForm Γ Δ) ≤ 3 * B :=
    Nat.le_trans (qSize_seqToForm_le_three Γ Δ) (Nat.mul_le_mul_left 3 (by simp only [seqSize]; omega))
  have hfvL : (fvarsQ (seqToForm Γ Δ)).length ≤ 3 * B := Nat.le_trans (fvarsQ_length_le _) hsfSz
  have hgoalSz : qSize (nxtGoal Γ Δ) ≤ 6 * B :=
    Nat.le_trans (qSize_closeVars_seqToForm Γ Δ) (Nat.mul_le_mul_left 6 (by simp only [seqSize]; omega))
  have hB2 := Nat.le_mul_of_pos_right B hB1
  have h1Sz : gStarSize (nxtD1 π) ≤ 80 * (B * B) := by
    have hClose := unwrapSeq_size (i := i) B (gDag_sf_lc π) (fun _ hf => hf)
      (by simp only [seqSize]; omega) (by simp only [seqSize]; omega)
    simp only [nxtD1, gStarSize, seqSize, qListSize, qSize, gStarUseSeqForm] at hClose ⊢; omega
  have h2Sz : gStarSize (nxtD2 hClosed) ≤ gStarSize hClosed + 30 * (B * B) := by
    simp only [nxtD2, gStarSize_castR]
    have hwR := Nat.le_trans (gStarWeakenRList_size Δ
        (.negL (nxtGoal Γ Δ) (gStarCastL (List.append_nil Γ) (gStarWeakenLList Γ hClosed))))
      (Nat.add_le_add_left (mul_sq_bound (c := 1) (d := 10) (x := B)
        (by omega) (by simp only [nxtGoal, seqSize, qListSize, qSize] at hgoalSz ⊢; omega)) _)
    have hwL := Nat.le_trans (gStarWeakenLList_size Γ hClosed)
      (Nat.add_le_add_left (mul_sq_bound (c := 1) (d := 10) (x := B)
        (by omega) (by simp only [nxtGoal, seqSize, qListSize] at hgoalSz ⊢; omega)) _)
    simp only [nxtGoal, gStarSize, gStarSize_castL, seqSize, qListSize, qSize] at hwR hwL hgoalSz ⊢; omega
  have hClosedSz : gStarSize hClosed ≤ 17100 * (B * (B * (B * B))) :=
    Nat.le_trans hClosedB (Nat.le_trans (Nat.mul_le_mul_right _ hPrefLen)
      (by rw [← Nat.mul_assoc, Nat.mul_comm B 17100, Nat.mul_assoc]))
  have hB3 := Nat.le_mul_of_pos_left (B * B) hB1; have hB4 := Nat.le_mul_of_pos_left (B * (B * B)) hB1
  change gStarSize (.cut (.neg (nxtGoal Γ Δ)) (gDag_goal_sigma π) (nxtD1 π) (nxtD2 hClosed)) ≤ _
  simp only [B, Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc, gStarSize, seqSize] at *
  omega

end PNP.QuantifiedFregeG
