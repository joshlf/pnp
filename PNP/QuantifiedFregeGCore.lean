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
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.QuantifiedFregeG

open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing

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
      have h1 := h φ List.mem_cons_self
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [IsQFree, qConj, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `IsQFree` for finite disjunction `qDisj`. -/
theorem isQFree_qDisj {fs : List QForm} (h : ∀ φ ∈ fs, IsQFree φ = true) :
    IsQFree (qDisj fs) = true := by
  induction fs with
  | nil => rfl
  | cons φ rest ih =>
      have h1 := h φ List.mem_cons_self
      have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      simp only [IsQFree, qDisj, noQuant, lcQ, Bool.and_eq_true] at h1 h2 ⊢
      exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- Evaluation invariance for locally closed formulas under stack extension. -/
theorem evalQ_of_lcQ :
    ∀ (φ : QForm) (d : Nat) (β extra : List Bool) (ρ : Nat → Bool),
      d ≤ β.length → lcQ d φ = true → evalQ (β ++ extra) ρ φ = evalQ β ρ φ
  | .bot, _, _, _, _, _, _ => rfl
  | .top, _, _, _, _, _, _ => rfl
  | .fvar _, _, _, _, _, _, _ => rfl
  | .bvar k, d, β, extra, _, hd, h => by
      have hk : k < β.length := Nat.lt_of_lt_of_le (of_decide_eq_true h) hd
      simp only [evalQ, List.getD_eq_getElem?_getD, List.getElem?_append_left hk]
  | .neg φ, d, β, extra, ρ, hd, h =>
      congrArg Bool.not (evalQ_of_lcQ φ d β extra ρ hd h)
  | .and φ ψ, d, β, extra, ρ, hd, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ Bool.and (evalQ_of_lcQ φ d β extra ρ hd h.1)
        (evalQ_of_lcQ ψ d β extra ρ hd h.2)
  | .or φ ψ, d, β, extra, ρ, hd, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ Bool.or (evalQ_of_lcQ φ d β extra ρ hd h.1)
        (evalQ_of_lcQ ψ d β extra ρ hd h.2)
  | .imp φ ψ, d, β, extra, ρ, hd, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ (fun a b => !a || b) (evalQ_of_lcQ φ d β extra ρ hd h.1)
        (evalQ_of_lcQ ψ d β extra ρ hd h.2)
  | .ex body, d, β, extra, ρ, hd, h => by
      have hf := evalQ_of_lcQ body (d + 1) (false :: β) extra ρ (Nat.succ_le_succ hd) h
      have ht := evalQ_of_lcQ body (d + 1) (true :: β) extra ρ (Nat.succ_le_succ hd) h
      simpa only [evalQ, List.cons_append] using congrArg₂ Bool.or hf ht
  | .all body, d, β, extra, ρ, hd, h => by
      have hf := evalQ_of_lcQ body (d + 1) (false :: β) extra ρ (Nat.succ_le_succ hd) h
      have ht := evalQ_of_lcQ body (d + 1) (true :: β) extra ρ (Nat.succ_le_succ hd) h
      simpa only [evalQ, List.cons_append] using congrArg₂ Bool.and hf ht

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

@[simp] private theorem hasSigmaRank_zero (φ : QForm) : hasSigmaRank 0 φ = noQuant φ := rfl
@[simp] private theorem hasPiRank_zero (φ : QForm) : hasPiRank 0 φ = noQuant φ := rfl
@[simp] private theorem hasSigmaRank_succ_neg (i : Nat) (φ : QForm) :
    hasSigmaRank (i + 1) (.neg φ) = hasPiRank (i + 1) φ := rfl
@[simp] private theorem hasPiRank_succ_neg (i : Nat) (φ : QForm) :
    hasPiRank (i + 1) (.neg φ) = hasSigmaRank (i + 1) φ := rfl
@[simp] private theorem hasSigmaRank_succ_and (i : Nat) (φ ψ : QForm) :
    hasSigmaRank (i + 1) (.and φ ψ) = (hasSigmaRank (i + 1) φ && hasSigmaRank (i + 1) ψ) := rfl
@[simp] private theorem hasPiRank_succ_and (i : Nat) (φ ψ : QForm) :
    hasPiRank (i + 1) (.and φ ψ) = (hasPiRank (i + 1) φ && hasPiRank (i + 1) ψ) := rfl
@[simp] private theorem hasSigmaRank_succ_or (i : Nat) (φ ψ : QForm) :
    hasSigmaRank (i + 1) (.or φ ψ) = (hasSigmaRank (i + 1) φ && hasSigmaRank (i + 1) ψ) := rfl
@[simp] private theorem hasPiRank_succ_or (i : Nat) (φ ψ : QForm) :
    hasPiRank (i + 1) (.or φ ψ) = (hasPiRank (i + 1) φ && hasPiRank (i + 1) ψ) := rfl
@[simp] private theorem hasSigmaRank_succ_imp (i : Nat) (φ ψ : QForm) :
    hasSigmaRank (i + 1) (.imp φ ψ) = (hasPiRank (i + 1) φ && hasSigmaRank (i + 1) ψ) := rfl
@[simp] private theorem hasPiRank_succ_imp (i : Nat) (φ ψ : QForm) :
    hasPiRank (i + 1) (.imp φ ψ) = (hasSigmaRank (i + 1) φ && hasPiRank (i + 1) ψ) := rfl
@[simp] private theorem hasSigmaRank_succ_ex (i : Nat) (body : QForm) :
    hasSigmaRank (i + 1) (.ex body) = hasSigmaRank (i + 1) body := rfl
@[simp] private theorem hasPiRank_succ_ex (i : Nat) (body : QForm) :
    hasPiRank (i + 1) (.ex body) = hasSigmaRank i (.ex body) := rfl
@[simp] private theorem hasSigmaRank_succ_all (i : Nat) (body : QForm) :
    hasSigmaRank (i + 1) (.all body) = hasPiRank i (.all body) := rfl
@[simp] private theorem hasPiRank_succ_all (i : Nat) (body : QForm) :
    hasPiRank (i + 1) (.all body) = hasPiRank (i + 1) body := rfl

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
      let ih := hasStep_mono s₁ p₁ s₂ p₂ hs hp φ
      ⟨fun h => ih.2 h, fun h => ih.1 h⟩
  | .and φ ψ | .or φ ψ =>
      let ih1 := hasStep_mono s₁ p₁ s₂ p₂ hs hp φ
      let ih2 := hasStep_mono s₁ p₁ s₂ p₂ hs hp ψ
      ⟨fun h => by
        simp only [hasSigmaStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.1 h.1, ih2.1 h.2⟩,
       fun h => by
        simp only [hasPiStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.2 h.1, ih2.2 h.2⟩⟩
  | .imp φ ψ =>
      let ih1 := hasStep_mono s₁ p₁ s₂ p₂ hs hp φ
      let ih2 := hasStep_mono s₁ p₁ s₂ p₂ hs hp ψ
      ⟨fun h => by
        simp only [hasSigmaStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.2 h.1, ih2.1 h.2⟩,
       fun h => by
        simp only [hasPiStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.1 h.1, ih2.2 h.2⟩⟩
  | .ex body =>
      let ih := hasStep_mono s₁ p₁ s₂ p₂ hs hp body
      ⟨fun h => ih.1 h, fun h => hs (.ex body) h⟩
  | .all body =>
      let ih := hasStep_mono s₁ p₁ s₂ p₂ hs hp body
      ⟨fun h => hp (.all body) h, fun h => ih.2 h⟩

private theorem noQuant_to_hasStep_base :
    ∀ φ : QForm,
      (noQuant φ = true → hasSigmaStep noQuant noQuant φ = true) ∧
      (noQuant φ = true → hasPiStep noQuant noQuant φ = true)
  | .bot | .top | .fvar _ | .bvar _ => ⟨fun _ => rfl, fun _ => rfl⟩
  | .neg φ =>
      let ih := noQuant_to_hasStep_base φ
      ⟨fun h => ih.2 h, fun h => ih.1 h⟩
  | .and φ ψ | .or φ ψ =>
      let ih1 := noQuant_to_hasStep_base φ
      let ih2 := noQuant_to_hasStep_base ψ
      ⟨fun h => by
        simp only [noQuant, hasSigmaStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.1 h.1, ih2.1 h.2⟩,
       fun h => by
        simp only [noQuant, hasPiStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.2 h.1, ih2.2 h.2⟩⟩
  | .imp φ ψ =>
      let ih1 := noQuant_to_hasStep_base φ
      let ih2 := noQuant_to_hasStep_base ψ
      ⟨fun h => by
        simp only [noQuant, hasSigmaStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.2 h.1, ih2.1 h.2⟩,
       fun h => by
        simp only [noQuant, hasPiStep, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.1 h.1, ih2.2 h.2⟩⟩
  | .ex _ | .all _ => ⟨fun h => Bool.noConfusion h, fun h => Bool.noConfusion h⟩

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
      let ih := hasPi_to_hasSigma_succ (i + 1) φ; ⟨fun h => ih.2 h, fun h => ih.1 h⟩
  | i + 1, .and φ ψ | i + 1, .or φ ψ =>
      let ih1 := hasPi_to_hasSigma_succ (i + 1) φ; let ih2 := hasPi_to_hasSigma_succ (i + 1) ψ
      ⟨fun h => by
        simp only [hasPiRank_succ_and, hasPiRank_succ_or, hasSigmaRank_succ_and,
          hasSigmaRank_succ_or, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.1 h.1, ih2.1 h.2⟩,
       fun h => by
        simp only [hasPiRank_succ_and, hasPiRank_succ_or, hasSigmaRank_succ_and,
          hasSigmaRank_succ_or, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.2 h.1, ih2.2 h.2⟩⟩
  | i + 1, .imp φ ψ =>
      let ih1 := hasPi_to_hasSigma_succ (i + 1) φ; let ih2 := hasPi_to_hasSigma_succ (i + 1) ψ
      ⟨fun h => by
        simp only [hasPiRank_succ_imp, hasSigmaRank_succ_imp, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.2 h.1, ih2.1 h.2⟩,
       fun h => by
        simp only [hasPiRank_succ_imp, hasSigmaRank_succ_imp, Bool.and_eq_true] at h ⊢
        exact ⟨ih1.1 h.1, ih2.2 h.2⟩⟩
  | i + 1, .ex body =>
      ⟨fun h => (hasRank_step_aux (i + 1) (.ex body)).1 ((hasRank_step_aux i (.ex body)).1 h), fun h => h⟩
  | i + 1, .all body =>
      ⟨fun h => h, fun h => (hasRank_step_aux (i + 1) (.all body)).2 ((hasRank_step_aux i (.all body)).2 h)⟩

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
  simp only [IsSigmaQ, hasSigmaRank_succ_and, lcQ, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `IsSigmaQ (i + 1)` closure under disjunction. -/
theorem isSigmaQ_or_succ {i : Nat} {φ ψ : QForm}
    (h1 : IsSigmaQ (i + 1) φ = true) (h2 : IsSigmaQ (i + 1) ψ = true) :
    IsSigmaQ (i + 1) (.or φ ψ) = true := by
  simp only [IsSigmaQ, hasSigmaRank_succ_or, lcQ, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `IsSigmaQ (i + 1)` closure under implication `Π^q_{i+1} → Σ^q_{i+1}`. -/
theorem isSigmaQ_imp_succ {i : Nat} {φ ψ : QForm}
    (h1 : IsPiQ (i + 1) φ = true) (h2 : IsSigmaQ (i + 1) ψ = true) :
    IsSigmaQ (i + 1) (.imp φ ψ) = true := by
  simp only [IsSigmaQ, IsPiQ, hasSigmaRank_succ_imp, lcQ, Bool.and_eq_true] at h1 h2 ⊢
  exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩

/-- `IsPiQ (i + 1)` closure under implication `Σ^q_{i+1} → Π^q_{i+1}`. -/
theorem isPiQ_imp_succ {i : Nat} {φ ψ : QForm}
    (h1 : IsSigmaQ (i + 1) φ = true) (h2 : IsPiQ (i + 1) ψ = true) :
    IsPiQ (i + 1) (.imp φ ψ) = true := by
  simp only [IsSigmaQ, IsPiQ, hasPiRank_succ_imp, lcQ, Bool.and_eq_true] at h1 h2 ⊢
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
  | .and φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.and (openQ_id_of_lcQ hk B φ h.1) (openQ_id_of_lcQ hk B ψ h.2)
  | .or φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.or (openQ_id_of_lcQ hk B φ h.1) (openQ_id_of_lcQ hk B ψ h.2)
  | .imp φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ QForm.imp (openQ_id_of_lcQ hk B φ h.1) (openQ_id_of_lcQ hk B ψ h.2)
  | .ex body, h => congrArg QForm.ex (openQ_id_of_lcQ (Nat.succ_le_succ hk) B body h)
  | .all body, h => congrArg QForm.all (openQ_id_of_lcQ (Nat.succ_le_succ hk) B body h)

/-- Local closure preservation under `openQ`: if `lcQ (d + 1) φ` and `lcQ 0 B`, then `lcQ d (openQ d B φ)`. -/
theorem lcQ_openQ {B : QForm} (hB : lcQ 0 B = true) :
    ∀ (d : Nat) (φ : QForm), lcQ (d + 1) φ = true → lcQ d (openQ d B φ) = true
  | _, .bot, _ | _, .top, _ | _, .fvar _, _ => rfl
  | d, .bvar m, h => by
      have hm : m < d + 1 := of_decide_eq_true h
      dsimp only [openQ]
      by_cases heq : m = d
      · simp only [heq, ↓reduceIte]; exact lcQ_mono (Nat.zero_le d) B hB
      · simp only [heq, ↓reduceIte, lcQ]; exact decide_eq_true (by omega)
  | d, .neg φ, h => lcQ_openQ hB d φ h
  | d, .and φ ψ, h | d, .or φ ψ, h | d, .imp φ ψ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      simp only [openQ, lcQ, Bool.and_eq_true]
      exact ⟨lcQ_openQ hB d φ h.1, lcQ_openQ hB d ψ h.2⟩
  | d, .ex body, h | d, .all body, h => lcQ_openQ hB (d + 1) body h

/-- Opening preserves quantifier-free formulas when `B` is quantifier-free. -/
theorem noQuant_openQ {B : QForm} (hB : noQuant B = true) :
    ∀ (k : Nat) (φ : QForm), noQuant φ = true → noQuant (openQ k B φ) = true
  | _, .bot, _ | _, .top, _ | _, .fvar _, _ => rfl
  | k, .bvar m, _ => by dsimp only [openQ]; split <;> [exact hB; rfl]
  | k, .neg φ, h => noQuant_openQ hB k φ h
  | k, .and φ ψ, h | k, .or φ ψ, h | k, .imp φ ψ, h => by
      simp only [noQuant, Bool.and_eq_true] at h
      simp only [openQ, noQuant, Bool.and_eq_true]
      exact ⟨noQuant_openQ hB k φ h.1, noQuant_openQ hB k ψ h.2⟩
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
      | neg _ h => exact ⟨fun h1 => (h k).2 h1, fun h1 => (h k).1 h1⟩
      | and _ _ h1 h2 | or _ _ h1 h2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [openQ, hasSigmaRank_succ_and, hasSigmaRank_succ_or, Bool.and_eq_true] at h ⊢
            exact ⟨(h1 k).1 h.1, (h2 k).1 h.2⟩
          · simp only [openQ, hasPiRank_succ_and, hasPiRank_succ_or, Bool.and_eq_true] at h ⊢
            exact ⟨(h1 k).2 h.1, (h2 k).2 h.2⟩
      | imp _ _ h1 h2 =>
          refine ⟨fun h => ?_, fun h => ?_⟩
          · simp only [openQ, hasSigmaRank_succ_imp, Bool.and_eq_true] at h ⊢
            exact ⟨(h1 k).2 h.1, (h2 k).1 h.2⟩
          · simp only [openQ, hasPiRank_succ_imp, Bool.and_eq_true] at h ⊢
            exact ⟨(h1 k).1 h.1, (h2 k).2 h.2⟩
      | ex body h => exact ⟨fun h1 => (h (k + 1)).1 h1, fun h1 => (ih k (.ex body)).1 h1⟩
      | all body h => exact ⟨fun h1 => (ih k (.all body)).2 h1, fun h1 => (h (k + 1)).2 h1⟩

/-- Opening `.ex body` or `.all body` with `B : IsQFree` preserves `IsSigmaQ i` and `IsPiQ i`. -/
theorem isSigmaQ_openQ_ex {i : Nat} {A B : QForm} (hA : IsSigmaQ i (.ex A) = true)
    (hB : IsQFree B = true) : IsSigmaQ i (openQ 0 B A) = true := by
  cases i with
  | zero => exact Bool.noConfusion hA
  | succ i' =>
      simp only [IsSigmaQ, hasSigmaRank_succ_ex, lcQ, Bool.and_eq_true] at hA ⊢
      simp only [IsQFree, Bool.and_eq_true] at hB
      exact ⟨(hasRank_openQ hB.1 (i' + 1) 0 A).1 hA.1, lcQ_openQ hB.2 0 A hA.2⟩

/-- Opening `.all body` with `B : IsQFree` preserves `IsPiQ i`. -/
theorem isPiQ_openQ_all {i : Nat} {A B : QForm} (hA : IsPiQ i (.all A) = true)
    (hB : IsQFree B = true) : IsPiQ i (openQ 0 B A) = true := by
  cases i with
  | zero => exact Bool.noConfusion hA
  | succ i' =>
      simp only [IsPiQ, hasPiRank_succ_all, lcQ, Bool.and_eq_true] at hA ⊢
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
  | .and φ ψ, β, ρ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ Bool.and (evalQ_openQ hB φ β ρ h.1) (evalQ_openQ hB ψ β ρ h.2)
  | .or φ ψ, β, ρ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ Bool.or (evalQ_openQ hB φ β ρ h.1) (evalQ_openQ hB ψ β ρ h.2)
  | .imp φ ψ, β, ρ, h => by
      simp only [lcQ, Bool.and_eq_true] at h
      exact congrArg₂ (fun a b => !a || b) (evalQ_openQ hB φ β ρ h.1) (evalQ_openQ hB ψ β ρ h.2)
  | .ex body, β, ρ, h => by
      have hf := evalQ_openQ hB body (false :: β) ρ h
      have ht := evalQ_openQ hB body (true :: β) ρ h
      simpa only [openQ, evalQ, List.length_cons, List.cons_append] using congrArg₂ Bool.or hf ht
  | .all body, β, ρ, h => by
      have hf := evalQ_openQ hB body (false :: β) ρ h
      have ht := evalQ_openQ hB body (true :: β) ρ h
      simpa only [openQ, evalQ, List.length_cons, List.cons_append] using congrArg₂ Bool.and hf ht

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
  | .and φ ψ, β, ρ, h => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at h
      exact congrArg₂ Bool.and (evalQ_update_of_not_usesVarQ q b φ β ρ h.1)
        (evalQ_update_of_not_usesVarQ q b ψ β ρ h.2)
  | .or φ ψ, β, ρ, h => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at h
      exact congrArg₂ Bool.or (evalQ_update_of_not_usesVarQ q b φ β ρ h.1)
        (evalQ_update_of_not_usesVarQ q b ψ β ρ h.2)
  | .imp φ ψ, β, ρ, h => by
      simp only [usesVarQ, Bool.or_eq_false_iff] at h
      exact congrArg₂ (fun a c => !a || c) (evalQ_update_of_not_usesVarQ q b φ β ρ h.1)
        (evalQ_update_of_not_usesVarQ q b ψ β ρ h.2)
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
  cases d <;> simp only [gStarStepCount] <;> omega

/-- `gStarSize d` always bounds `seqSize Γ Δ` and `gStarStepCount d`. -/
theorem gStarSize_ge_seqSize {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ) :
    seqSize Γ Δ ≤ gStarSize d ∧ gStarStepCount d ≤ gStarSize d := by
  induction d with
  | ax _ _ _ | botL _ | topR _ =>
      refine ⟨Nat.le_add_right _ _, ?_⟩
      simp only [gStarStepCount, gStarSize, seqSize]; omega
  | weakenL _ d ih | weakenR _ d ih | contractL _ d ih | contractR _ d ih
  | exchangeL _ _ d ih | exchangeR _ _ d ih | negL _ d ih | negR _ d ih
  | andL _ _ d ih | orR _ _ d ih | impR _ _ d ih
  | exR _ _ _ d ih | exL _ _ _ d ih | allL _ _ _ d ih | allR _ _ _ d ih =>
      simp only [gStarSize, gStarStepCount, seqSize] at ih ⊢; exact ⟨by omega, by omega⟩
  | andR _ _ d₁ d₂ ih₁ ih₂ | orL _ _ d₁ d₂ ih₁ ih₂ | impL _ _ d₁ d₂ ih₁ ih₂
  | cut _ _ d₁ d₂ ih₁ ih₂ =>
      simp only [gStarSize, gStarStepCount, seqSize] at ih₁ ih₂ ⊢; exact ⟨by omega, by omega⟩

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
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
    · rcases List.mem_cons.mp h3 with rfl | h4
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4))

private theorem seqValid_negL {A : QForm} {Γ Δ : List QForm} (h : SeqValid Γ (A :: Δ)) :
    SeqValid (.neg A :: Γ) Δ := fun ρ hΓ => by
  have hAf : qEval ρ A = false := by
    simpa only [qEval, evalQ, Bool.not_eq_true'] using hΓ (.neg A) List.mem_cons_self
  obtain ⟨δ, hm, hv⟩ := h ρ (fun x hx => hΓ x (List.mem_cons_of_mem _ hx))
  rcases List.mem_cons.mp hm with rfl | hm'
  · rw [hAf] at hv; cases hv
  · exact ⟨δ, hm', hv⟩

private theorem seqValid_negR {A : QForm} {Γ Δ : List QForm} (h : SeqValid (A :: Γ) Δ) :
    SeqValid Γ (.neg A :: Δ) := fun ρ hΓ => by
  cases hA : qEval ρ A with
  | false => exact ⟨.neg A, List.mem_cons_self, by simp only [qEval, evalQ]; exact congrArg Bool.not hA⟩
  | true =>
      obtain ⟨δ, hm, hv⟩ := h ρ (forall_cons_of hA hΓ)
      exact ⟨δ, List.mem_cons_of_mem _ hm, hv⟩

private theorem seqValid_andL {A B : QForm} {Γ Δ : List QForm} (h : SeqValid (A :: B :: Γ) Δ) :
    SeqValid (.and A B :: Γ) Δ := fun ρ hΓ => by
  have hAB := hΓ (.and A B) List.mem_cons_self
  simp only [qEval, evalQ, Bool.and_eq_true] at hAB
  exact h ρ (forall_cons2_of hAB.1 hAB.2 (fun x hx => hΓ x (List.mem_cons_of_mem _ hx)))

private theorem seqValid_andR {A B : QForm} {Γ Δ : List QForm}
    (h₁ : SeqValid Γ (A :: Δ)) (h₂ : SeqValid Γ (B :: Δ)) : SeqValid Γ (.and A B :: Δ) := fun ρ hΓ => by
  obtain ⟨δ₁, hm₁, hv₁⟩ := h₁ ρ hΓ
  rcases List.mem_cons.mp hm₁ with hEq1 | hm₁'
  · rw [hEq1] at hv₁
    obtain ⟨δ₂, hm₂, hv₂⟩ := h₂ ρ hΓ
    rcases List.mem_cons.mp hm₂ with hEq2 | hm₂'
    · rw [hEq2] at hv₂
      exact ⟨.and A B, List.mem_cons_self, by simp only [qEval, evalQ, Bool.and_eq_true]; exact ⟨hv₁, hv₂⟩⟩
    · exact ⟨δ₂, List.mem_cons_of_mem _ hm₂', hv₂⟩
  · exact ⟨δ₁, List.mem_cons_of_mem _ hm₁', hv₁⟩

private theorem seqValid_orL {A B : QForm} {Γ Δ : List QForm}
    (h₁ : SeqValid (A :: Γ) Δ) (h₂ : SeqValid (B :: Γ) Δ) : SeqValid (.or A B :: Γ) Δ := fun ρ hΓ => by
  have hAB := hΓ (.or A B) List.mem_cons_self
  simp only [qEval, evalQ, Bool.or_eq_true] at hAB
  rcases hAB with hA | hB
  · exact h₁ ρ (forall_cons_of hA (fun x hx => hΓ x (List.mem_cons_of_mem _ hx)))
  · exact h₂ ρ (forall_cons_of hB (fun x hx => hΓ x (List.mem_cons_of_mem _ hx)))

private theorem seqValid_orR {A B : QForm} {Γ Δ : List QForm} (h : SeqValid Γ (A :: B :: Δ)) :
    SeqValid Γ (.or A B :: Δ) := fun ρ hΓ => by
  obtain ⟨δ, hm, hv⟩ := h ρ hΓ
  rcases List.mem_cons.mp hm with hEq1 | hm'
  · rw [hEq1] at hv
    exact ⟨.or A B, List.mem_cons_self, by simp only [qEval, evalQ, Bool.or_eq_true]; exact Or.inl hv⟩
  · rcases List.mem_cons.mp hm' with hEq2 | hm''
    · rw [hEq2] at hv
      exact ⟨.or A B, List.mem_cons_self, by simp only [qEval, evalQ, Bool.or_eq_true]; exact Or.inr hv⟩
    · exact ⟨δ, List.mem_cons_of_mem _ hm'', hv⟩

private theorem seqValid_impL {A B : QForm} {Γ Δ : List QForm}
    (h₁ : SeqValid Γ (A :: Δ)) (h₂ : SeqValid (B :: Γ) Δ) : SeqValid (.imp A B :: Γ) Δ := fun ρ hΓ => by
  have hAB := hΓ (.imp A B) List.mem_cons_self
  simp only [qEval, evalQ, Bool.or_eq_true, Bool.not_eq_true'] at hAB
  obtain ⟨δ₁, hm₁, hv₁⟩ := h₁ ρ (fun x hx => hΓ x (List.mem_cons_of_mem _ hx))
  rcases List.mem_cons.mp hm₁ with hEq | hm₁'
  · rw [hEq] at hv₁
    have hB : qEval ρ B = true := by
      dsimp only [qEval] at hv₁
      rcases hAB with hAf | hBt; rw [hv₁] at hAf; cases hAf; exact hBt
    exact h₂ ρ (forall_cons_of hB (fun x hx => hΓ x (List.mem_cons_of_mem _ hx)))
  · exact ⟨δ₁, hm₁', hv₁⟩

private theorem seqValid_impR {A B : QForm} {Γ Δ : List QForm} (h : SeqValid (A :: Γ) (B :: Δ)) :
    SeqValid Γ (.imp A B :: Δ) := fun ρ hΓ => by
  cases hA : qEval ρ A with
  | false =>
      exact ⟨.imp A B, List.mem_cons_self,
        by simp only [qEval, evalQ, Bool.or_eq_true, Bool.not_eq_true']; exact Or.inl hA⟩
  | true =>
      obtain ⟨δ, hm, hv⟩ := h ρ (forall_cons_of hA hΓ)
      rcases List.mem_cons.mp hm with hEq | hm'
      · rw [hEq] at hv
        exact ⟨.imp A B, List.mem_cons_self, by simp only [qEval, evalQ, Bool.or_eq_true]; exact Or.inr hv⟩
      · exact ⟨δ, List.mem_cons_of_mem _ hm', hv⟩

private theorem seqValid_exR {A B : QForm} {Γ Δ : List QForm} (hlcB : lcQ 0 B = true)
    (hlcA : lcQ 1 A = true) (h : SeqValid Γ (openQ 0 B A :: Δ)) :
    SeqValid Γ (.ex A :: Δ) := fun ρ hΓ => by
  obtain ⟨δ, hm, hv⟩ := h ρ hΓ
  rcases List.mem_cons.mp hm with rfl | hm'
  · rw [qEval_openQ hlcB hlcA ρ] at hv
    cases hb : qEval ρ B <;>
      (rw [hb] at hv; exact ⟨.ex A, List.mem_cons_self,
        by simp only [qEval, evalQ, hv, Bool.or_true, Bool.true_or]⟩)
  · exact ⟨δ, List.mem_cons_of_mem _ hm', hv⟩

private theorem seqValid_exL {A : QForm} {q : Nat} {Γ Δ : List QForm} (hlcA : lcQ 1 A = true)
    (hF : freshForSeq q Γ Δ A = true) (h : SeqValid (openQ 0 (.fvar q) A :: Γ) Δ) :
    SeqValid (.ex A :: Γ) Δ := fun ρ hΓ => by
  have hEx := hΓ (.ex A) List.mem_cons_self
  simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true'] at hF
  have hqΓ := all_not_usesVarQ_of_any_false hF.1.1
  have hqΔ := all_not_usesVarQ_of_any_false hF.1.2
  have hchoose : ∃ b : Bool, evalQ [b] ρ A = true := by
    simp only [qEval, evalQ, Bool.or_eq_true] at hEx
    rcases hEx with h0 | h1; exact ⟨false, h0⟩; exact ⟨true, h1⟩
  rcases hchoose with ⟨b, hb⟩
  let ρ' := updateEnv ρ q b
  have hΓ' : ∀ γ ∈ openQ 0 (.fvar q) A :: Γ, qEval ρ' γ = true :=
    forall_cons_of (by
      rw [qEval_openQ rfl hlcA ρ']; dsimp only [qEval, evalQ, ρ']; rw [updateEnv_self]
      simpa only [ρ', evalQ_update_of_not_usesVarQ q b A [b] ρ hF.2] using hb)
      (fun x hx => by
        simpa only [ρ', qEval, evalQ_update_of_not_usesVarQ q b x [] ρ (hqΓ x hx)] using
          hΓ x (List.mem_cons_of_mem _ hx))
  obtain ⟨δ, hm, hv⟩ := h ρ' hΓ'
  exact ⟨δ, hm, by simpa only [ρ', qEval, evalQ_update_of_not_usesVarQ q b δ [] ρ (hqΔ δ hm)] using hv⟩

private theorem seqValid_allL {A B : QForm} {Γ Δ : List QForm} (hlcB : lcQ 0 B = true)
    (hlcA : lcQ 1 A = true) (h : SeqValid (openQ 0 B A :: Γ) Δ) :
    SeqValid (.all A :: Γ) Δ := fun ρ hΓ => by
  have hAll := hΓ (.all A) List.mem_cons_self
  simp only [qEval, evalQ, Bool.and_eq_true] at hAll
  have hInst : qEval ρ (openQ 0 B A) = true := by
    rw [qEval_openQ hlcB hlcA ρ]; cases qEval ρ B <;> [exact hAll.1; exact hAll.2]
  exact h ρ (forall_cons_of hInst (fun x hx => hΓ x (List.mem_cons_of_mem _ hx)))

private theorem seqValid_allR {A : QForm} {q : Nat} {Γ Δ : List QForm} (hlcA : lcQ 1 A = true)
    (hF : freshForSeq q Γ Δ A = true) (h : SeqValid Γ (openQ 0 (.fvar q) A :: Δ)) :
    SeqValid Γ (.all A :: Δ) := fun ρ hΓ => by
  simp only [freshForSeq, Bool.and_eq_true, Bool.not_eq_true'] at hF
  have hqΓ := all_not_usesVarQ_of_any_false hF.1.1
  have hqΔ := all_not_usesVarQ_of_any_false hF.1.2
  have hbranch : ∀ b : Bool, (∃ δ ∈ Δ, qEval ρ δ = true) ∨ evalQ [b] ρ A = true := fun b => by
    let ρ' := updateEnv ρ q b
    obtain ⟨δ, hm, hv⟩ := h ρ' (fun γ hγ => by
      simpa only [ρ', qEval, evalQ_update_of_not_usesVarQ q b γ [] ρ (hqΓ γ hγ)] using hΓ γ hγ)
    rcases List.mem_cons.mp hm with rfl | hm'
    · right; rw [qEval_openQ rfl hlcA ρ'] at hv; dsimp only [qEval, evalQ, ρ'] at hv
      rw [updateEnv_self] at hv
      simpa only [ρ', evalQ_update_of_not_usesVarQ q b A [b] ρ hF.2] using hv
    · left; exact ⟨δ, hm', by
        simpa only [ρ', qEval, evalQ_update_of_not_usesVarQ q b δ [] ρ (hqΔ δ hm')] using hv⟩
  rcases hbranch false with ⟨δ, hm, hv⟩ | hf
  · exact ⟨δ, List.mem_cons_of_mem _ hm, hv⟩
  · rcases hbranch true with ⟨δ, hm, hv⟩ | ht
    · exact ⟨δ, List.mem_cons_of_mem _ hm, hv⟩
    · exact ⟨.all A, List.mem_cons_self, by simp only [qEval, evalQ, hf, ht, Bool.and_true]⟩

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
      (∀ γ ∈ Γ, lcQ 0 γ = true) → (∀ δ ∈ Δ, lcQ 0 δ = true) → SeqValid Γ Δ
  | _, _, .ax A hL hR, _, _ => fun ρ hΓ => ⟨A, hR, hΓ A hL⟩
  | _, _, .botL h, _, _ => fun ρ hΓ => by have hb := hΓ .bot h; cases hb
  | _, _, .topR h, _, _ => fun _ _ => ⟨.top, h, rfl⟩
  | _, _, .weakenL _ d, hL, hR => fun ρ hΓ =>
      gStarProof_sound d (fun _ h => hL _ (List.mem_cons_of_mem _ h)) hR ρ
        (fun _ h => hΓ _ (List.mem_cons_of_mem _ h))
  | _, _, .weakenR _ d, hL, hR => fun ρ hΓ => by
      obtain ⟨δ, hm, hv⟩ := gStarProof_sound d hL (fun _ h => hR _ (List.mem_cons_of_mem _ h)) ρ hΓ
      exact ⟨δ, List.mem_cons_of_mem _ hm, hv⟩
  | _, _, .contractL A d, hL, hR => fun ρ hΓ =>
      gStarProof_sound d (forall_cons_of (hL A List.mem_cons_self) hL) hR ρ
        (forall_cons_of (hΓ A List.mem_cons_self) hΓ)
  | _, _, .contractR A d, hL, hR => fun ρ hΓ => by
      obtain ⟨δ, hm, hv⟩ := gStarProof_sound d hL (forall_cons_of (hR A List.mem_cons_self) hR) ρ hΓ
      rcases List.mem_cons.mp hm with hEq | hm'
      · exact ⟨A, List.mem_cons_self, hEq ▸ hv⟩
      · exact ⟨δ, hm', hv⟩
  | _, _, .exchangeL _ _ d, hL, hR => fun ρ hΓ =>
      gStarProof_sound d (fun _ h => hL _ (mem_swap h)) hR ρ (fun _ h => hΓ _ (mem_swap h))
  | _, _, .exchangeR _ _ d, hL, hR => fun ρ hΓ => by
      obtain ⟨δ, hm, hv⟩ := gStarProof_sound d hL (fun _ h => hR _ (mem_swap h)) ρ hΓ
      exact ⟨δ, mem_swap hm, hv⟩
  | _, _, .negL A d, hL, hR =>
      seqValid_negL (gStarProof_sound d (fun _ h => hL _ (List.mem_cons_of_mem _ h))
        (forall_cons_of (hL (.neg A) List.mem_cons_self) hR))
  | _, _, .negR A d, hL, hR =>
      seqValid_negR (gStarProof_sound d (forall_cons_of (hR (.neg A) List.mem_cons_self) hL)
        (fun _ h => hR _ (List.mem_cons_of_mem _ h)))
  | _, _, .andL A B d, hL, hR => by
      have hlc := hL (.and A B) List.mem_cons_self; simp only [lcQ, Bool.and_eq_true] at hlc
      exact seqValid_andL (gStarProof_sound d
        (forall_cons2_of hlc.1 hlc.2 (fun _ h => hL _ (List.mem_cons_of_mem _ h))) hR)
  | _, _, .andR A B d₁ d₂, hL, hR => by
      have hlc := hR (.and A B) List.mem_cons_self; simp only [lcQ, Bool.and_eq_true] at hlc
      exact seqValid_andR
        (gStarProof_sound d₁ hL (forall_cons_of hlc.1 (fun _ h => hR _ (List.mem_cons_of_mem _ h))))
        (gStarProof_sound d₂ hL (forall_cons_of hlc.2 (fun _ h => hR _ (List.mem_cons_of_mem _ h))))
  | _, _, .orL A B d₁ d₂, hL, hR => by
      have hlc := hL (.or A B) List.mem_cons_self; simp only [lcQ, Bool.and_eq_true] at hlc
      exact seqValid_orL
        (gStarProof_sound d₁ (forall_cons_of hlc.1 (fun _ h => hL _ (List.mem_cons_of_mem _ h))) hR)
        (gStarProof_sound d₂ (forall_cons_of hlc.2 (fun _ h => hL _ (List.mem_cons_of_mem _ h))) hR)
  | _, _, .orR A B d, hL, hR => by
      have hlc := hR (.or A B) List.mem_cons_self; simp only [lcQ, Bool.and_eq_true] at hlc
      exact seqValid_orR (gStarProof_sound d hL
        (forall_cons2_of hlc.1 hlc.2 (fun _ h => hR _ (List.mem_cons_of_mem _ h))))
  | _, _, .impL A B d₁ d₂, hL, hR => by
      have hlc := hL (.imp A B) List.mem_cons_self; simp only [lcQ, Bool.and_eq_true] at hlc
      exact seqValid_impL
        (gStarProof_sound d₁ (fun _ h => hL _ (List.mem_cons_of_mem _ h)) (forall_cons_of hlc.1 hR))
        (gStarProof_sound d₂ (forall_cons_of hlc.2 (fun _ h => hL _ (List.mem_cons_of_mem _ h))) hR)
  | _, _, .impR A B d, hL, hR => by
      have hlc := hR (.imp A B) List.mem_cons_self; simp only [lcQ, Bool.and_eq_true] at hlc
      exact seqValid_impR (gStarProof_sound d (forall_cons_of hlc.1 hL)
        (forall_cons_of hlc.2 (fun _ h => hR _ (List.mem_cons_of_mem _ h))))
  | _, _, .exR A B hB d, hL, hR => by
      have hlcB : lcQ 0 B = true := (by simpa only [IsQFree, Bool.and_eq_true] using hB : _ ∧ _).2
      have hlcA : lcQ 1 A = true := hR (.ex A) List.mem_cons_self
      exact seqValid_exR hlcB hlcA (gStarProof_sound d hL
        (forall_cons_of (lcQ_openQ hlcB 0 A hlcA) (fun _ h => hR _ (List.mem_cons_of_mem _ h))))
  | _, _, .exL A q hF d, hL, hR => by
      have hlcA : lcQ 1 A = true := hL (.ex A) List.mem_cons_self
      exact seqValid_exL hlcA hF (gStarProof_sound d
        (forall_cons_of (lcQ_openQ rfl 0 A hlcA) (fun _ h => hL _ (List.mem_cons_of_mem _ h))) hR)
  | _, _, .allL A B hB d, hL, hR => by
      have hlcB : lcQ 0 B = true := (by simpa only [IsQFree, Bool.and_eq_true] using hB : _ ∧ _).2
      have hlcA : lcQ 1 A = true := hL (.all A) List.mem_cons_self
      exact seqValid_allL hlcB hlcA (gStarProof_sound d
        (forall_cons_of (lcQ_openQ hlcB 0 A hlcA) (fun _ h => hL _ (List.mem_cons_of_mem _ h))) hR)
  | _, _, .allR A q hF d, hL, hR => by
      have hlcA : lcQ 1 A = true := hR (.all A) List.mem_cons_self
      exact seqValid_allR hlcA hF (gStarProof_sound d hL
        (forall_cons_of (lcQ_openQ rfl 0 A hlcA) (fun _ h => hR _ (List.mem_cons_of_mem _ h))))
  | _, _, .cut A hSig d₁ d₂, hL, hR => by
      have hlcA : lcQ 0 A = true := (by simpa only [IsSigmaQ, Bool.and_eq_true] using hSig : _ ∧ _).2
      exact seqValid_cut (gStarProof_sound d₁ hL (forall_cons_of hlcA hR))
        (gStarProof_sound d₂ (forall_cons_of hlcA hL) hR)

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
      simp only [gStarWeakenLList, gStarSize, List.length_cons, seqSize, qListSize,
        qListSize_append, qListSize_listAppend] at ih ⊢
      have hmul : rest.length * (qListSize rest + (qListSize Γ + qListSize Δ + 1)) ≤
          rest.length * (qSize a + qListSize rest + (qListSize Γ + qListSize Δ + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hadd : qSize a + qListSize rest + (qListSize Γ + qListSize Δ + 1) +
          rest.length * (qSize a + qListSize rest + (qListSize Γ + qListSize Δ + 1)) =
          (rest.length + 1) * (qSize a + qListSize rest + (qListSize Γ + qListSize Δ + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega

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
      simp only [gStarWeakenRList, gStarSize, List.length_cons, seqSize, qListSize,
        qListSize_append, qListSize_listAppend] at ih ⊢
      have hmul : rest.length * (qListSize rest + (qListSize Γ + qListSize Δ + 1)) ≤
          rest.length * (qSize a + qListSize rest + (qListSize Γ + qListSize Δ + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have hadd : qSize a + qListSize rest + (qListSize Γ + qListSize Δ + 1) +
          rest.length * (qSize a + qListSize rest + (qListSize Γ + qListSize Δ + 1)) =
          (rest.length + 1) * (qSize a + qListSize rest + (qListSize Γ + qListSize Δ + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      omega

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
  | [], suf, _, d => gStarCastL (by simp) d
  | m :: rest, suf, _, d =>
      let d2 : GStarProof i ((pref ++ [m]) ++ A :: (rest ++ suf)) _ :=
        gStarCastL (by simp) (.exchangeL A m d)
      gStarCastL (by simp) (gStarMoveLRight (pref ++ [m]) A rest d2)

/-- Move formula `A` leftward across `mid` on the LHS using `exchangeL`. -/
def gStarMoveLLeft {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {suf Δ : List QForm} →
    GStarProof i ((pref ++ mid) ++ A :: suf) Δ →
    GStarProof i (pref ++ A :: (mid ++ suf)) Δ
  | [], _, _, d => gStarCastL (by simp) d
  | m :: rest, suf, _, d =>
      let d1 : GStarProof i ((pref ++ [m]) ++ rest ++ A :: suf) _ := gStarCastL (by simp) d
      let d3 : GStarProof i (pref ++ m :: A :: (rest ++ suf)) _ :=
        gStarCastL (by simp) (gStarMoveLLeft (pref ++ [m]) A rest d1)
      .exchangeL m A d3

/-- Move formula `A` rightward across `mid` on the RHS using `exchangeR`. -/
def gStarMoveRRight {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {Γ suf : List QForm} →
    GStarProof i Γ (pref ++ A :: (mid ++ suf)) →
    GStarProof i Γ ((pref ++ mid) ++ A :: suf)
  | [], _, _, d => gStarCastR (by simp) d
  | m :: rest, _, suf, d =>
      let d2 : GStarProof i _ ((pref ++ [m]) ++ A :: (rest ++ suf)) :=
        gStarCastR (by simp) (.exchangeR A m d)
      gStarCastR (by simp) (gStarMoveRRight (pref ++ [m]) A rest d2)

/-- Move formula `A` leftward across `mid` on the RHS using `exchangeR`. -/
def gStarMoveRLeft {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {Γ suf : List QForm} →
    GStarProof i Γ ((pref ++ mid) ++ A :: suf) →
    GStarProof i Γ (pref ++ A :: (mid ++ suf))
  | [], _, _, d => gStarCastR (by simp) d
  | m :: rest, _, suf, d =>
      let d1 : GStarProof i _ ((pref ++ [m]) ++ rest ++ A :: suf) := gStarCastR (by simp) d
      let d3 : GStarProof i _ (pref ++ m :: A :: (rest ++ suf)) :=
        gStarCastR (by simp) (gStarMoveRLeft (pref ++ [m]) A rest d1)
      .exchangeR m A d3

/-- Size bound for `gStarMoveLRight`. -/
theorem gStarMoveLRight_size {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {suf Δ : List QForm} →
    (d : GStarProof i (pref ++ A :: (mid ++ suf)) Δ) →
    gStarSize (gStarMoveLRight pref A mid d) ≤
      gStarSize d + mid.length * seqSize (pref ++ mid ++ [A] ++ suf) Δ
  | [], _, _, d => by simp [gStarMoveLRight]
  | m :: rest, suf, Δ, d => by
      have ih := gStarMoveLRight_size (pref ++ [m]) A rest (suf := suf) (Δ := Δ)
        (gStarCastL (by simp) (.exchangeL A m d))
      simp only [gStarMoveLRight, gStarSize_castL, gStarSize, List.length_cons,
        seqSize, qListSize_append, qListSize_listAppend, qListSize,
        Nat.add_zero, Nat.add_assoc, Nat.add_mul, Nat.one_mul] at ih ⊢; omega

/-- Size bound for `gStarMoveLLeft`. -/
theorem gStarMoveLLeft_size {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {suf Δ : List QForm} →
    (d : GStarProof i ((pref ++ mid) ++ A :: suf) Δ) →
    gStarSize (gStarMoveLLeft pref A mid d) ≤
      gStarSize d + mid.length * seqSize (pref ++ mid ++ [A] ++ suf) Δ
  | [], _, _, d => by simp [gStarMoveLLeft]
  | m :: rest, suf, Δ, d => by
      have ih := gStarMoveLLeft_size (pref ++ [m]) A rest (suf := suf) (Δ := Δ)
        (gStarCastL (by simp) d)
      simp only [gStarMoveLLeft, gStarSize_castL, gStarSize, List.length_cons,
        seqSize, qListSize_append, qListSize_listAppend, qListSize,
        Nat.add_zero, Nat.add_assoc, Nat.add_mul, Nat.one_mul] at ih ⊢; omega

/-- Size bound for `gStarMoveRRight`. -/
theorem gStarMoveRRight_size {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {Γ suf : List QForm} →
    (d : GStarProof i Γ (pref ++ A :: (mid ++ suf))) →
    gStarSize (gStarMoveRRight pref A mid d) ≤
      gStarSize d + mid.length * seqSize Γ (pref ++ mid ++ [A] ++ suf)
  | [], _, _, d => by simp [gStarMoveRRight]
  | m :: rest, Γ, suf, d => by
      have ih := gStarMoveRRight_size (pref ++ [m]) A rest (Γ := Γ) (suf := suf)
        (gStarCastR (by simp) (.exchangeR A m d))
      simp only [gStarMoveRRight, gStarSize_castR, gStarSize, List.length_cons,
        seqSize, qListSize_append, qListSize_listAppend, qListSize,
        Nat.add_zero, Nat.add_assoc, Nat.add_mul, Nat.one_mul] at ih ⊢; omega

/-- Size bound for `gStarMoveRLeft`. -/
theorem gStarMoveRLeft_size {i : Nat} (pref : List QForm) (A : QForm) :
    (mid : List QForm) → {Γ suf : List QForm} →
    (d : GStarProof i Γ ((pref ++ mid) ++ A :: suf)) →
    gStarSize (gStarMoveRLeft pref A mid d) ≤
      gStarSize d + mid.length * seqSize Γ (pref ++ mid ++ [A] ++ suf)
  | [], _, _, d => by simp [gStarMoveRLeft]
  | m :: rest, Γ, suf, d => by
      have ih := gStarMoveRLeft_size (pref ++ [m]) A rest (Γ := Γ) (suf := suf)
        (gStarCastR (by simp) d)
      simp only [gStarMoveRLeft, gStarSize_castR, gStarSize, List.length_cons,
        seqSize, qListSize_append, qListSize_listAppend, qListSize,
        Nat.add_zero, Nat.add_assoc, Nat.add_mul, Nat.one_mul] at ih ⊢; omega

/-- Derive `Γ ⊢ A :: Δ` from `Γ ⊢ Δ, A` (moving `A` from the end of `Δ` or vice versa). -/
def gStarId {i : Nat} (Γ Δ : List QForm) (A : QForm) : GStarProof i (A :: Γ) (A :: Δ) :=
  .ax A List.mem_cons_self List.mem_cons_self

/-- Derive `Γ ⊢ qConj Δ → qDisj Δ` helper: prove `Γ ⊢ qIff A A :: Δ` in `O(|A| + seqSize)` size. -/
def gStarIffRefl {i : Nat} (Γ Δ : List QForm) (A : QForm) : GStarProof i Γ (qIff A A :: Δ) :=
  .andR (.imp A A) (.imp A A) (.impR A A (.ax A List.mem_cons_self List.mem_cons_self))
    (.impR A A (.ax A List.mem_cons_self List.mem_cons_self))

/-- Derive `Γ ⊢ (A → (B → A)) :: Δ` (Hilbert K axiom) in `O(|A| + |B| + seqSize)` size. -/
def gStarAxK {i : Nat} (Γ Δ : List QForm) (A B : QForm) :
    GStarProof i Γ (.imp A (.imp B A) :: Δ) :=
  .impR A (.imp B A) (.impR B A (.ax A (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self))

/-- Derive `Γ ⊢ ((A → (B → C)) → ((A → B) → (A → C))) :: Δ` (Hilbert S axiom) in `O(seqSize)` size. -/
def gStarAxS {i : Nat} (Γ Δ : List QForm) (A B C : QForm) :
    GStarProof i Γ (.imp (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C)) :: Δ) :=
  let dBC : GStarProof i ((.imp B C) :: B :: A :: Γ) (C :: Δ) :=
    .impL B C (.ax B List.mem_cons_self List.mem_cons_self)
      (.ax C List.mem_cons_self List.mem_cons_self)
  let dABC : GStarProof i ((.imp A (.imp B C)) :: B :: A :: Γ) (C :: Δ) :=
    .impL A (.imp B C) (.ax A (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self) dBC
  let dBA : GStarProof i (B :: A :: (.imp A (.imp B C)) :: Γ) (C :: Δ) :=
    .exchangeL (Γ₁ := [B]) (.imp A (.imp B C)) A
      (.exchangeL (Γ₁ := []) (.imp A (.imp B C)) B dABC)
  let dAB : GStarProof i ((.imp A B) :: A :: (.imp A (.imp B C)) :: Γ) (C :: Δ) :=
    .impL A B (.ax A List.mem_cons_self List.mem_cons_self) dBA
  let d1 : GStarProof i (A :: (.imp A B) :: (.imp A (.imp B C)) :: Γ) (C :: Δ) :=
    .exchangeL (Γ₁ := []) (.imp A B) A dAB
  .impR (.imp A (.imp B C)) (.imp (.imp A B) (.imp A C))
    (.impR (.imp A B) (.imp A C) (.impR A C d1))

/-- Derive `Γ ⊢ (((A → ⊥) → ⊥) → A) :: Δ` (double-negation elimination) in `O(seqSize)` size. -/
def gStarAxDN {i : Nat} (Γ Δ : List QForm) (A : QForm) :
    GStarProof i Γ (.imp (.imp (.imp A .bot) .bot) A :: Δ) :=
  .impR (.imp (.imp A .bot) .bot) A
    (.impL (.imp A .bot) .bot
      (.impR A .bot (.ax A List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)))
      (.botL List.mem_cons_self))

/-- Convert a list implication `qDisj_to_list` from `Γ, qConj fs ⊢ Δ` to `Γ, f₁, ..., f_k ⊢ Δ` or
prove `Γ ⊢ qConj fs :: Δ` given proofs of `Γ ⊢ f :: Δ` for each `f ∈ fs`. -/
def gStarConjRList {i : Nat} {Γ Δ : List QForm} :
    (fs : List QForm) → ((f : QForm) → f ∈ fs → GStarProof i Γ (f :: Δ)) →
    GStarProof i Γ (qConj fs :: Δ)
  | [], _ => .topR List.mem_cons_self
  | f :: rest, h =>
      .andR f (qConj rest) (h f List.mem_cons_self)
        (gStarConjRList rest (fun g hg => h g (List.mem_cons_of_mem _ hg)))

/-- Unpack `qConj fs` on the LHS into individual formulas `fs ++ Γ`. -/
def gStarUnpackConjL {i : Nat} : (fs : List QForm) → {Γ Δ : List QForm} →
    GStarProof i (fs ++ Γ) Δ → GStarProof i (qConj fs :: Γ) Δ
  | [], _, _, d => .weakenL .top d
  | f :: rest, Γ, Δ, d =>
      let d1 : GStarProof i ([] ++ f :: (rest ++ Γ)) Δ := d
      let d2 : GStarProof i (rest ++ f :: Γ) Δ := gStarMoveLRight [] f rest d1
      let d3 : GStarProof i (qConj rest :: f :: Γ) Δ := gStarUnpackConjL rest d2
      let d4 : GStarProof i (f :: qConj rest :: Γ) Δ :=
        .exchangeL (Γ₁ := []) (qConj rest) f d3
      .andL f (qConj rest) d4

/-- Pack individual formulas `fs ++ Δ` on the RHS into `qDisj fs :: Δ`. -/
def gStarPackDisjR {i : Nat} : (fs : List QForm) → {Γ Δ : List QForm} →
    GStarProof i Γ (fs ++ Δ) → GStarProof i Γ (qDisj fs :: Δ)
  | [], _, _, d => .weakenR .bot d
  | f :: rest, Γ, Δ, d =>
      let d1 : GStarProof i Γ ([] ++ f :: (rest ++ Δ)) := d
      let d2 : GStarProof i Γ (rest ++ f :: Δ) := gStarMoveRRight [] f rest d1
      let d3 : GStarProof i Γ (qDisj rest :: f :: Δ) := gStarPackDisjR rest d2
      let d4 : GStarProof i Γ (f :: qDisj rest :: Δ) :=
        .exchangeR (Δ₁ := []) (qDisj rest) f d3
      .orR f (qDisj rest) d4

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
      gStarSize d + (fs.length + 1) * (fs.length + 1) * (qListSize fs + seqSize Γ Δ + 2)
  | [], _, _, d => by
      simp only [gStarUnpackConjL, gStarSize, seqSize, qConj, qListSize, qSize, qListSize_append,
        List.length_nil]; omega
  | f :: rest, Γ, Δ, d => by
      dsimp only [gStarUnpackConjL]
      set d2 := gStarMoveLRight [] f rest d
      have h2 := gStarMoveLRight_size [] f rest d
      have h3 := gStarUnpackConjL_size rest d2
      set B := qListSize (f :: rest) + seqSize Γ Δ + 2
      have hB2 : 2 ≤ B := by simp only [B]; omega
      have hs1 : seqSize (qConj (f :: rest) :: Γ) Δ ≤ B + rest.length := by
        dsimp only [qConj]
        simp only [B, seqSize, qListSize, qSize, qSize_qConj, List.length_cons]; omega
      have hs2 : seqSize (f :: qConj rest :: Γ) Δ ≤ B + rest.length := by
        simp only [B, seqSize, qListSize, qSize_qConj]; omega
      have hs3 : seqSize ([] ++ rest ++ [f] ++ Γ) Δ ≤ B := by
        simp only [B, List.nil_append, seqSize, qListSize_append, qListSize]; omega
      have h2' : gStarSize d2 ≤ gStarSize d + rest.length * B :=
        Nat.le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs3) _)
      have hle : qListSize rest + seqSize (f :: Γ) Δ + 2 ≤ B := by
        simp only [B, seqSize, qListSize]; omega
      have h3' : gStarSize (gStarUnpackConjL rest d2) ≤
          gStarSize d2 + (rest.length + 1) * (rest.length + 1) * B :=
        Nat.le_trans h3 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _)
      have hsq := sq_succ_mul rest.length B hB2
      simp only [gStarSize, List.length_cons]
      omega

/-- Size bound for `gStarPackDisjR`. -/
theorem gStarPackDisjR_size {i : Nat} :
    (fs : List QForm) → {Γ Δ : List QForm} → (d : GStarProof i Γ (fs ++ Δ)) →
    gStarSize (gStarPackDisjR fs d) ≤
      gStarSize d + (fs.length + 1) * (fs.length + 1) * (qListSize fs + seqSize Γ Δ + 2)
  | [], _, _, d => by
      simp only [gStarPackDisjR, gStarSize, seqSize, qDisj, qListSize, qSize, qListSize_append,
        List.length_nil]; omega
  | f :: rest, Γ, Δ, d => by
      dsimp only [gStarPackDisjR]
      set d2 := gStarMoveRRight [] f rest d
      have h2 := gStarMoveRRight_size [] f rest d
      have h3 := gStarPackDisjR_size rest d2
      set B := qListSize (f :: rest) + seqSize Γ Δ + 2
      have hB2 : 2 ≤ B := by simp only [B]; omega
      have hs1 : seqSize Γ (qDisj (f :: rest) :: Δ) ≤ B + rest.length := by
        dsimp only [qDisj]
        simp only [B, seqSize, qListSize, qSize, qSize_qDisj, List.length_cons]; omega
      have hs2 : seqSize Γ (f :: qDisj rest :: Δ) ≤ B + rest.length := by
        simp only [B, seqSize, qListSize, qSize_qDisj]; omega
      have hs3 : seqSize Γ ([] ++ rest ++ [f] ++ Δ) ≤ B := by
        simp only [B, List.nil_append, seqSize, qListSize_append, qListSize]; omega
      have h2' : gStarSize d2 ≤ gStarSize d + rest.length * B :=
        Nat.le_trans h2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hs3) _)
      have hle : qListSize rest + seqSize Γ (f :: Δ) + 2 ≤ B := by
        simp only [B, seqSize, qListSize]; omega
      have h3' : gStarSize (gStarPackDisjR rest d2) ≤
          gStarSize d2 + (rest.length + 1) * (rest.length + 1) * B :=
        Nat.le_trans h3 (Nat.add_le_add_left (Nat.mul_le_mul_left _ hle) _)
      have hsq := sq_succ_mul rest.length B hB2
      simp only [gStarSize, List.length_cons]
      omega

/-- Disjunctive elimination over a list `fs` on the LHS (`qDisj fs :: Γ ⊢ Δ`). -/
def gStarDisjLList {i : Nat} {Γ Δ : List QForm} :
    (fs : List QForm) → ((f : QForm) → f ∈ fs → GStarProof i (f :: Γ) Δ) →
    GStarProof i (qDisj fs :: Γ) Δ
  | [], _ => .botL List.mem_cons_self
  | f :: rest, h =>
      .orL f (qDisj rest) (h f List.mem_cons_self)
        (gStarDisjLList rest (fun g hg => h g (List.mem_cons_of_mem _ hg)))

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
      have hφ : IsSigmaQ (i + 1) φ = true ∧ IsPiQ (i + 1) φ = true := by
        have hsp : IsSigmaQ i φ = true ∨ IsPiQ i φ = true := by
          simpa only [Bool.or_eq_true] using h.1
        rcases hsp with hs | hp
        · exact ⟨isSigmaQ_mono (Nat.le_succ i) φ hs, isSigmaQ_to_isPiQ_succ φ hs⟩
        · exact ⟨isPiQ_to_isSigmaQ_succ φ hp, isPiQ_mono (Nat.le_succ i) φ hp⟩
      simp only [qConj, qDisj, IsSigmaQ, IsPiQ, hasSigmaRank_succ_and, hasPiRank_succ_and,
        hasSigmaRank_succ_or, hasPiRank_succ_or, lcQ, Bool.and_eq_true] at hφ hih ⊢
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

private theorem gDagLine_sound {bound : Option Nat} {prev : List (List QForm × List QForm)}
    {ln : GDAGLine} (hval : ln.isValid bound prev = true)
    (hprev : ∀ k < prev.length,
      (∀ γ ∈ (prev.getD k ([], [])).1, lcQ 0 γ = true) ∧
      (∀ δ ∈ (prev.getD k ([], [])).2, lcQ 0 δ = true) ∧
      SeqValid (prev.getD k ([], [])).1 (prev.getD k ([], [])).2) :
    (∀ γ ∈ ln.lhs, lcQ 0 γ = true) ∧ (∀ δ ∈ ln.rhs, lcQ 0 δ = true) ∧ SeqValid ln.lhs ln.rhs := by
  simp only [GDAGLine.isValid, Bool.and_eq_true] at hval
  have hlc := all_lcQ_of_lineFormulasAllowed hval.1
  refine ⟨hlc.1, hlc.2, ?_⟩
  have hr := hval.2
  cases hrule : ln.rule with
  | ax A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      exact fun ρ hΓ => ⟨A, hr.2, hΓ A hr.1⟩
  | botL =>
      rw [hrule] at hr
      exact fun ρ hΓ => by have hb := hΓ .bot (of_decide_eq_true hr); cases hb
  | topR =>
      rw [hrule] at hr; exact fun _ _ => ⟨.top, of_decide_eq_true hr, rfl⟩
  | weakenL idx A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hprev idx hr.1; rw [← hr.2.2] at hp
      exact fun ρ hΓ => hp.2.2 ρ (fun γ hγ => hΓ γ (by rw [hr.2.1]; exact List.mem_cons_of_mem _ hγ))
  | weakenR idx A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hprev idx hr.1; rw [← hr.2.1] at hp
      exact fun ρ hΓ => by
        obtain ⟨δ, hm, hv⟩ := hp.2.2 ρ hΓ
        exact ⟨δ, by rw [hr.2.2]; exact List.mem_cons_of_mem _ hm, hv⟩
  | contractL idx A =>
      rw [hrule] at hr; match hL : ln.lhs with
      | A' :: Γ =>
          rw [hL] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp := hprev idx hr.1; rw [hr.2.2.1, ← hr.2.2.2] at hp
          exact fun ρ hΓ => hp.2.2 ρ (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | hγ'
            · rw [← hr.2.1]; exact hΓ A' List.mem_cons_self
            · exact hΓ γ (by simpa only [hr.2.1] using hγ'))
      | [] => simp only [hL, Bool.and_false] at hr; exact Bool.noConfusion hr
  | contractR idx A =>
      rw [hrule] at hr; match hR : ln.rhs with
      | A' :: Δ =>
          rw [hR] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp := hprev idx hr.1; rw [← hr.2.2.1, hr.2.2.2] at hp
          exact fun ρ hΓ => by
            obtain ⟨δ, hm, hv⟩ := hp.2.2 ρ hΓ
            rcases List.mem_cons.mp hm with rfl | hm'
            · exact ⟨A', List.mem_cons_self, by simpa only [hr.2.1] using hv⟩
            · exact ⟨δ, by simpa only [hr.2.1] using hm', hv⟩
      | [] => simp only [hR, Bool.and_false] at hr; exact Bool.noConfusion hr
  | exchangeL idx Γ₁ Γ₂ A B =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hprev idx hr.1; rw [hr.2.1, ← hr.2.2.2] at hp
      exact fun ρ hΓ => hp.2.2 ρ (fun γ hγ => hΓ γ (by rw [hr.2.2.1]; exact mem_swap hγ))
  | exchangeR idx Δ₁ Δ₂ A B =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hprev idx hr.1; rw [← hr.2.1, hr.2.2.1] at hp
      exact fun ρ hΓ => by
        obtain ⟨δ, hm, hv⟩ := hp.2.2 ρ hΓ
        exact ⟨δ, by rw [hr.2.2.2]; exact mem_swap hm, hv⟩
  | negL idx A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hprev idx hr.1; rw [hr.2.2] at hp; rw [hr.2.1]; exact seqValid_negL hp.2.2
  | negR idx A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hprev idx hr.1; rw [hr.2.1] at hp; rw [hr.2.2]; exact seqValid_negR hp.2.2
  | andL idx A B =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hprev idx hr.1; rw [hr.2.2.1, ← hr.2.2.2] at hp; rw [hr.2.1]; exact seqValid_andL hp.2.2
  | andR idx₁ idx₂ A B =>
      rw [hrule] at hr; cases hR : ln.rhs with
      | nil => simp [hR] at hr
      | cons f Δ => cases f with
        | and A' B' =>
          rw [hR] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp1 := hprev idx₁ hr.1; have hp2 := hprev idx₂ hr.2.1
          rw [hr.2.2.1, hr.2.2.2.2.2.2.1] at hp1; rw [hr.2.2.2.1, hr.2.2.2.2.2.2.2] at hp2
          rw [hr.2.2.2.2.1, hr.2.2.2.2.2.1]; exact seqValid_andR hp1.2.2 hp2.2.2
        | _ => simp [hR] at hr
  | orL idx₁ idx₂ A B =>
      rw [hrule] at hr; cases hL : ln.lhs with
      | nil => simp [hL] at hr
      | cons f Γ => cases f with
        | or A' B' =>
          rw [hL] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp1 := hprev idx₁ hr.1; have hp2 := hprev idx₂ hr.2.1
          rw [hr.2.2.2.2.2.2.1, hr.2.2.1] at hp1; rw [hr.2.2.2.2.2.2.2, hr.2.2.2.1] at hp2
          rw [hr.2.2.2.2.1, hr.2.2.2.2.2.1]; exact seqValid_orL hp1.2.2 hp2.2.2
        | _ => simp [hL] at hr
  | orR idx A B =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp := hprev idx hr.1; rw [← hr.2.1, hr.2.2.2] at hp; rw [hr.2.2.1]; exact seqValid_orR hp.2.2
  | impL idx₁ idx₂ A B =>
      rw [hrule] at hr; cases hL : ln.lhs with
      | nil => simp [hL] at hr
      | cons f Γ => cases f with
        | imp A' B' =>
          rw [hL] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp1 := hprev idx₁ hr.1; have hp2 := hprev idx₂ hr.2.1
          rw [hr.2.2.2.2.1, hr.2.2.2.2.2.1] at hp1; rw [hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2] at hp2
          rw [hr.2.2.1, hr.2.2.2.1]; exact seqValid_impL hp1.2.2 hp2.2.2
        | _ => simp [hL] at hr
  | impR idx A B =>
      rw [hrule] at hr; cases hR : ln.rhs with
      | nil => simp [hR] at hr
      | cons f Δ => cases f with
        | imp A' B' =>
          rw [hR] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp := hprev idx hr.1; rw [hr.2.2.2.1, hr.2.2.2.2] at hp
          rw [hr.2.1, hr.2.2.1]; exact seqValid_impR hp.2.2
        | _ => simp [hR] at hr
  | exR idx A B =>
      rw [hrule] at hr; cases hR : ln.rhs with
      | nil => simp [hR] at hr
      | cons f Δ => cases f with
        | ex A' =>
          rw [hR] at hr hlc; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp := hprev idx hr.1; rw [← hr.2.2.1, hr.2.2.2.2] at hp
          have hlcEx : lcQ 1 A' = true := hlc.2 (.ex A') List.mem_cons_self
          have hlcB : lcQ 0 B = true := (by simpa only [IsQFree, Bool.and_eq_true] using hr.2.1 : _ ∧ _).2
          rw [hr.2.2.2.1] at hlcEx ⊢; exact seqValid_exR hlcB hlcEx hp.2.2
        | _ => simp [hR] at hr
  | exL idx A q =>
      rw [hrule] at hr; cases hL : ln.lhs with
      | nil => simp [hL] at hr
      | cons f Γ => cases f with
        | ex A' =>
          rw [hL] at hr hlc; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp := hprev idx hr.1; rw [hr.2.2.2.1, hr.2.2.2.2] at hp
          have hlcEx : lcQ 1 A' = true := hlc.1 (.ex A') List.mem_cons_self
          rw [hr.2.1] at hlcEx ⊢; exact seqValid_exL hlcEx hr.2.2.1 hp.2.2
        | _ => simp [hL] at hr
  | allL idx A B =>
      rw [hrule] at hr; cases hL : ln.lhs with
      | nil => simp [hL] at hr
      | cons f Γ => cases f with
        | all A' =>
          rw [hL] at hr hlc; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp := hprev idx hr.1; rw [hr.2.2.2.2, ← hr.2.2.1] at hp
          have hlcAll : lcQ 1 A' = true := hlc.1 (.all A') List.mem_cons_self
          have hlcB : lcQ 0 B = true := (by simpa only [IsQFree, Bool.and_eq_true] using hr.2.1 : _ ∧ _).2
          rw [hr.2.2.2.1] at hlcAll ⊢; exact seqValid_allL hlcB hlcAll hp.2.2
        | _ => simp [hL] at hr
  | allR idx A q =>
      rw [hrule] at hr; cases hR : ln.rhs with
      | nil => simp [hR] at hr
      | cons f Δ => cases f with
        | all A' =>
          rw [hR] at hr hlc; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
          have hp := hprev idx hr.1; rw [hr.2.2.2.1, hr.2.2.2.2] at hp
          have hlcAll : lcQ 1 A' = true := hlc.2 (.all A') List.mem_cons_self
          rw [hr.2.1] at hlcAll ⊢; exact seqValid_allR hlcAll hr.2.2.1 hp.2.2
        | _ => simp [hR] at hr
  | cut idx₁ idx₂ A =>
      rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
      have hp1 := hprev idx₁ hr.1; have hp2 := hprev idx₂ hr.2.1
      rw [hr.2.2.2.1, hr.2.2.2.2.1] at hp1; rw [hr.2.2.2.2.2.1, hr.2.2.2.2.2.2] at hp2
      exact seqValid_cut hp1.2.2 hp2.2.2

private theorem gDagLines_sound_inv (bound : Option Nat) :
    ∀ (lines : List GDAGLine) (prev : List (List QForm × List QForm)),
      gDagLinesValid bound prev lines = true →
      (∀ k < prev.length,
        (∀ γ ∈ (prev.getD k ([], [])).1, lcQ 0 γ = true) ∧
        (∀ δ ∈ (prev.getD k ([], [])).2, lcQ 0 δ = true) ∧
        SeqValid (prev.getD k ([], [])).1 (prev.getD k ([], [])).2) →
      ∀ k < lines.length,
        let ln := lines.getD k ⟨[], [], .botL⟩
        (∀ γ ∈ ln.lhs, lcQ 0 γ = true) ∧ (∀ δ ∈ ln.rhs, lcQ 0 δ = true) ∧ SeqValid ln.lhs ln.rhs
  | [], _, _, _, _, hk => False.elim (Nat.not_lt_zero _ hk)
  | ln :: rest, prev, hv, hp, k, hk => by
      simp only [gDagLinesValid, Bool.and_eq_true] at hv
      have hln := gDagLine_sound hv.1 hp
      have hp' : ∀ j < (prev ++ [(ln.lhs, ln.rhs)]).length,
          (∀ γ ∈ ((prev ++ [(ln.lhs, ln.rhs)]).getD j ([], [])).1, lcQ 0 γ = true) ∧
          (∀ δ ∈ ((prev ++ [(ln.lhs, ln.rhs)]).getD j ([], [])).2, lcQ 0 δ = true) ∧
          SeqValid ((prev ++ [(ln.lhs, ln.rhs)]).getD j ([], [])).1
            ((prev ++ [(ln.lhs, ln.rhs)]).getD j ([], [])).2 := by
        intro j hj
        rw [List.length_append, List.length_singleton] at hj
        by_cases hlt : j < prev.length
        · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
          exact hp j hlt
        · have heq : j = prev.length := by omega
          subst heq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hln
      cases k with
      | zero => exact hln
      | succ k' =>
          have hk' : k' < rest.length := by simp only [List.length_cons] at hk; omega
          exact gDagLines_sound_inv bound rest (prev ++ [(ln.lhs, ln.rhs)]) hv.2 hp' k' hk'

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
      intro h; exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  | succ i' =>
      simp only [isSigOrPi, IsSigmaQ, IsPiQ, hasSigmaRank_succ_and, hasPiRank_succ_and, lcQ,
        Bool.or_eq_true, Bool.and_eq_true]
      rintro (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
      · exact ⟨Or.inl ⟨h1, h3⟩, Or.inl ⟨h2, h4⟩⟩
      · exact ⟨Or.inr ⟨h1, h3⟩, Or.inr ⟨h2, h4⟩⟩

private theorem isSigOrPi_or_iff {i : Nat} (A B : QForm) :
    isSigOrPi i (.or A B) = true → isSigOrPi i A = true ∧ isSigOrPi i B = true := by
  cases i with
  | zero =>
      simp only [isSigOrPi_zero, IsQFree, noQuant, lcQ, Bool.and_eq_true]
      intro h; exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  | succ i' =>
      simp only [isSigOrPi, IsSigmaQ, IsPiQ, hasSigmaRank_succ_or, hasPiRank_succ_or, lcQ,
        Bool.or_eq_true, Bool.and_eq_true]
      rintro (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
      · exact ⟨Or.inl ⟨h1, h3⟩, Or.inl ⟨h2, h4⟩⟩
      · exact ⟨Or.inr ⟨h1, h3⟩, Or.inr ⟨h2, h4⟩⟩

private theorem isSigOrPi_imp_iff {i : Nat} (A B : QForm) :
    isSigOrPi i (.imp A B) = true → isSigOrPi i A = true ∧ isSigOrPi i B = true := by
  cases i with
  | zero =>
      simp only [isSigOrPi_zero, IsQFree, noQuant, lcQ, Bool.and_eq_true]
      intro h; exact ⟨⟨h.1.1, h.2.1⟩, ⟨h.1.2, h.2.2⟩⟩
  | succ i' =>
      simp only [isSigOrPi, IsSigmaQ, IsPiQ, hasSigmaRank_succ_imp, hasPiRank_succ_imp, lcQ,
        Bool.or_eq_true, Bool.and_eq_true]
      rintro (⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ | ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩)
      · exact ⟨Or.inr ⟨h1, h3⟩, Or.inl ⟨h2, h4⟩⟩
      · exact ⟨Or.inl ⟨h1, h3⟩, Or.inr ⟨h2, h4⟩⟩

private theorem isSigOrPi_openQ_ex {i : Nat} {A B : QForm}
    (hA : isSigOrPi i (.ex A) = true) (hB : IsQFree B = true) :
    isSigOrPi i (openQ 0 B A) = true := by
  cases i with
  | zero => simp [isSigOrPi, IsSigmaQ, IsPiQ, IsQFree, noQuant] at hA
  | succ i' =>
      simp only [isSigOrPi, Bool.or_eq_true] at hA ⊢
      rcases hA with hs | hp
      · exact Or.inl (isSigmaQ_openQ_ex hs hB)
      · cases i' with
        | zero => simp [IsPiQ, noQuant] at hp
        | succ i'' =>
            have hs' : IsSigmaQ (i'' + 1) (.ex A) = true := hp
            exact Or.inr (isSigmaQ_to_isPiQ_succ _ (isSigmaQ_openQ_ex hs' hB))

private theorem isSigOrPi_openQ_all {i : Nat} {A B : QForm}
    (hA : isSigOrPi i (.all A) = true) (hB : IsQFree B = true) :
    isSigOrPi i (openQ 0 B A) = true := by
  cases i with
  | zero => simp [isSigOrPi, IsSigmaQ, IsPiQ, IsQFree, noQuant] at hA
  | succ i' =>
      simp only [isSigOrPi, Bool.or_eq_true] at hA ⊢
      rcases hA with hs | hp
      · cases i' with
        | zero => simp [IsSigmaQ, noQuant] at hs
        | succ i'' =>
            have hp' : IsPiQ (i'' + 1) (.all A) = true := hs
            exact Or.inl (isPiQ_to_isSigmaQ_succ _ (isPiQ_openQ_all hp' hB))
      · exact Or.inr (isPiQ_openQ_all hp hB)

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

private theorem shiftRule_isValid (bound : Option Nat) (pref prev : List (List QForm × List QForm))
    (ln : GDAGLine) (hv : ln.isValid bound prev = true) :
    (shiftLineIndices pref.length ln).isValid bound (pref ++ prev) = true := by
  have hget : ∀ idx < prev.length,
      (pref ++ prev).getD (pref.length + idx) ([], []) = prev.getD idx ([], []) := by
    intro idx hidx
    simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left]
  have hlt : ∀ idx < prev.length, pref.length + idx < (pref ++ prev).length := by
    intro idx hidx; rw [List.length_append]; omega
  simp only [shiftLineIndices, GDAGLine.isValid, Bool.and_eq_true] at hv ⊢
  refine ⟨hv.1, ?_⟩
  have hr := hv.2
  cases hrule : ln.rule with
  | ax A | botL | topR => rw [hrule] at hr; exact hr
  | weakenL idx A | weakenR idx A | contractL idx A | contractR idx A
  | exchangeL idx _ _ _ _ | exchangeR idx _ _ _ _ | negL idx A | negR idx A
  | andL idx A B | orR idx A B | impR idx A B | exR idx A B | exL idx A _
  | allL idx A B | allR idx A _ =>
      rw [hrule] at hr
      have hi : idx < prev.length := by
        have h' := hr
        simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at h'
        exact h'.1
      simp only [shiftRuleIndices] at hr ⊢
      rw [hget idx hi]
      simp only [hlt idx hi, hi, decide_true, Bool.true_and] at hr ⊢
      exact hr
  | andR i₁ i₂ A B | orL i₁ i₂ A B | impL i₁ i₂ A B | cut i₁ i₂ A =>
      rw [hrule] at hr
      have h' := hr
      simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at h'
      have hi₁ : i₁ < prev.length := h'.1
      have hi₂ : i₂ < prev.length := h'.2.1
      simp only [shiftRuleIndices] at hr ⊢
      rw [hget i₁ hi₁, hget i₂ hi₂]
      simp only [hlt i₁ hi₁, hlt i₂ hi₂, hi₁, hi₂, decide_true, Bool.true_and, Bool.and_self] at hr ⊢
      exact hr

/-- Shifting a valid `GDAGLine` block by `pref.length` preserves validity after prefix `pref`. -/
theorem gDagLinesValid_shift_append (bound : Option Nat)
    (pref prev : List (List QForm × List QForm)) :
    ∀ lines : List GDAGLine, gDagLinesValid bound prev lines = true →
      gDagLinesValid bound (pref ++ prev) (lines.map (shiftLineIndices pref.length)) = true
  | [], _ => rfl
  | ln :: rest, hv => by
      simp only [gDagLinesValid, Bool.and_eq_true, List.map_cons] at hv ⊢
      refine ⟨shiftRule_isValid bound pref prev ln hv.1, ?_⟩
      have hih := gDagLinesValid_shift_append bound pref (prev ++ [(ln.lhs, ln.rhs)]) rest hv.2
      simpa only [List.append_assoc, shiftLineIndices] using hih

/-- `gDagLinesValid` distributes over list append. -/
theorem gDagLinesValid_append (bound : Option Nat)
    (prev : List (List QForm × List QForm)) (l₁ l₂ : List GDAGLine) :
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

/-- Append one unary rule line to a `GDAGProof i`. -/
def gDagAppendUnary {i : Nat} (lhs rhs : List QForm) (_hL : allSigOrPi i lhs = true)
    (_hR : allSigOrPi i rhs = true) {Γ Δ : List QForm} (p : GDAGProof i Γ Δ)
    (mkRule : Nat → GDAGRule)
    (hmk : ∀ idx, idx < p.lines.length →
      (p.lines.map (fun x => (x.lhs, x.rhs))).getD idx ([], []) = (Γ, Δ) →
      (GDAGLine.mk lhs rhs (mkRule idx)).isValid (some i)
        (p.lines.map (fun x => (x.lhs, x.rhs))) = true) :
    GDAGProof i lhs rhs :=
  { lines := p.lines ++ [⟨lhs, rhs, mkRule (p.lines.length - 1)⟩]
    valid := by
      let idx := p.lines.length - 1
      have hpos : 0 < p.lines.length := List.length_pos_of_ne_nil p.nonempty
      have hlt : idx < p.lines.length := by omega
      have hlast := p.last_eq
      have hs : (p.lines.map (fun x => (x.lhs, x.rhs))).getD idx ([], []) = (Γ, Δ) := by
        dsimp only at hlast
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hlt]
        have hget : p.lines[idx] = p.lines.getD idx ⟨[], [], .botL⟩ := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        simp only [Option.map_some, Option.getD_some]
        rw [hget]
        exact Prod.ext hlast.1 hlast.2
      rw [gDagLinesValid_append, p.valid, Bool.true_and]
      simp only [gDagLinesValid, Bool.and_true, List.nil_append]
      exact hmk idx hlt hs
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_eq := by
      dsimp only
      rw [List.getD_eq_getElem?_getD, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      exact ⟨rfl, rfl⟩ }

/-- Combine two `GDAGProof i` derivations with a binary rule line. -/
def gDagAppendBinary {i : Nat} (lhs rhs : List QForm) (_hL : allSigOrPi i lhs = true)
    (_hR : allSigOrPi i rhs = true) {Γ₁ Δ₁ Γ₂ Δ₂ : List QForm}
    (p₁ : GDAGProof i Γ₁ Δ₁) (p₂ : GDAGProof i Γ₂ Δ₂)
    (mkRule : Nat → Nat → GDAGRule)
    (hmk : ∀ idx₁ idx₂, idx₁ < p₁.lines.length → idx₂ < p₂.lines.length →
      (p₁.lines.map (fun x => (x.lhs, x.rhs)) ++
        (p₂.lines.map (shiftLineIndices p₁.lines.length)).map (fun x => (x.lhs, x.rhs))).getD
        idx₁ ([], []) = (Γ₁, Δ₁) →
      (p₁.lines.map (fun x => (x.lhs, x.rhs)) ++
        (p₂.lines.map (shiftLineIndices p₁.lines.length)).map (fun x => (x.lhs, x.rhs))).getD
        (p₁.lines.length + idx₂) ([], []) = (Γ₂, Δ₂) →
      (GDAGLine.mk lhs rhs (mkRule idx₁ (p₁.lines.length + idx₂))).isValid (some i)
        (p₁.lines.map (fun x => (x.lhs, x.rhs)) ++
          (p₂.lines.map (shiftLineIndices p₁.lines.length)).map (fun x => (x.lhs, x.rhs))) = true) :
    GDAGProof i lhs rhs :=
  { lines := p₁.lines ++ p₂.lines.map (shiftLineIndices p₁.lines.length) ++
      [⟨lhs, rhs, mkRule (p₁.lines.length - 1) (p₁.lines.length + (p₂.lines.length - 1))⟩]
    valid := by
      let off := p₁.lines.length
      let idx₁ := p₁.lines.length - 1
      let idx₂ := p₂.lines.length - 1
      have hp1 : 0 < p₁.lines.length := List.length_pos_of_ne_nil p₁.nonempty
      have hp2 : 0 < p₂.lines.length := List.length_pos_of_ne_nil p₂.nonempty
      have hlt1 : idx₁ < p₁.lines.length := by omega
      have hlt2 : idx₂ < p₂.lines.length := by omega
      let p₂' := p₂.lines.map (shiftLineIndices off)
      let prev₁ := p₁.lines.map (fun x => (x.lhs, x.rhs))
      let prev₂ := p₂'.map (fun x => (x.lhs, x.rhs))
      have hs1 : (prev₁ ++ prev₂).getD idx₁ ([], []) = (Γ₁, Δ₁) := by
        have hl := p₁.last_eq; dsimp only at hl
        have hlt' : idx₁ < prev₁.length := by simp only [prev₁, List.length_map]; exact hlt1
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt']
        simp only [prev₁, List.getElem?_map, List.getElem?_eq_getElem hlt1, Option.map_some,
          Option.getD_some]
        have hget : p₁.lines[idx₁] = p₁.lines.getD idx₁ ⟨[], [], .botL⟩ := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1, Option.getD_some]
        rw [hget]; exact Prod.ext hl.1 hl.2
      have hs2 : (prev₁ ++ prev₂).getD (off + idx₂) ([], []) = (Γ₂, Δ₂) := by
        have hl := p₂.last_eq; dsimp only at hl
        have hle : prev₁.length ≤ off + idx₂ := by simp only [prev₁, off, List.length_map]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hle]
        have hsub : off + idx₂ - prev₁.length = idx₂ := by simp only [prev₁, off, List.length_map]; omega
        rw [hsub]
        simp only [prev₂, p₂', List.getElem?_map, List.getElem?_eq_getElem hlt2,
          Option.map_some, Option.getD_some, shiftLineIndices]
        have hget : p₂.lines[idx₂] = p₂.lines.getD idx₂ ⟨[], [], .botL⟩ := by
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2, Option.getD_some]
        rw [hget]; exact Prod.ext hl.1 hl.2
      rw [List.append_assoc, gDagLinesValid_append, p₁.valid, Bool.true_and]
      have hsh := gDagLinesValid_shift_append (some i) prev₁ [] p₂.lines p₂.valid
      simp only [List.append_nil] at hsh
      rw [gDagLinesValid_append]
      have hmap : prev₁ = p₁.lines.map (fun x => (x.lhs, x.rhs)) := rfl
      have hlen : prev₁.length = off := List.length_map _
      rw [hlen] at hsh
      simp only [List.nil_append]
      rw [← hmap, hsh, Bool.true_and]
      simp only [gDagLinesValid, Bool.and_true, List.nil_append]
      have hmk' := hmk idx₁ idx₂ hlt1 hlt2 hs1 hs2
      simpa only [prev₁, prev₂, p₂', off, List.map_append] using hmk'
    nonempty := List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
    last_eq := by
      dsimp only
      rw [List.getD_eq_getElem?_getD, List.length_append, List.length_singleton,
        Nat.add_sub_cancel, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem?_cons_zero, Option.getD_some]
      exact ⟨rfl, rfl⟩ }

private def gStarToGDagAux {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ) :
    allSigOrPi i Γ = true → allSigOrPi i Δ = true → GDAGProof i Γ Δ :=
  match d with
  | .ax A hL hR => fun hΓ hΔ =>
      ⟨[⟨Γ, Δ, .ax A⟩], by simp [gDagLinesValid, GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, hL, hR],
       List.cons_ne_nil _ _, ⟨rfl, rfl⟩⟩
  | .botL h => fun hΓ hΔ =>
      ⟨[⟨Γ, Δ, .botL⟩], by simp [gDagLinesValid, GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, h],
       List.cons_ne_nil _ _, ⟨rfl, rfl⟩⟩
  | .topR h => fun hΓ hΔ =>
      ⟨[⟨Γ, Δ, .topR⟩], by simp [gDagLinesValid, GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, h],
       List.cons_ne_nil _ _, ⟨rfl, rfl⟩⟩
  | .weakenL (Γ := Γ') A d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΓ : _ ∧ _)
      exact gDagAppendUnary (A :: Γ') Δ hΓ hΔ (gStarToGDagAux d h.2 hΔ) (.weakenL · A) fun _ hlt hs => by
        simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
          List.length_map, hlt, hs, decide_true, Bool.and_self]
  | .weakenR (Δ := Δ') A d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΔ : _ ∧ _)
      exact gDagAppendUnary Γ (A :: Δ') hΓ hΔ (gStarToGDagAux d hΓ h.2) (.weakenR · A) fun _ hlt hs => by
        simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
          List.length_map, hlt, hs, decide_true, Bool.and_self]
  | .contractL (Γ := Γ') A d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΓ : _ ∧ _)
      exact gDagAppendUnary (A :: Γ') Δ hΓ hΔ (gStarToGDagAux d (by simp [allSigOrPi_cons, h.1, h.2]) hΔ)
        (.contractL · A) fun _ hlt hs => by
        simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
          List.length_map, hlt, hs, decide_true, Bool.and_self]
  | .contractR (Δ := Δ') A d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΔ : _ ∧ _)
      exact gDagAppendUnary Γ (A :: Δ') hΓ hΔ (gStarToGDagAux d hΓ (by simp [allSigOrPi_cons, h.1, h.2]))
        (.contractR · A) fun _ hlt hs => by
        simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
          List.length_map, hlt, hs, decide_true, Bool.and_self]
  | .exchangeL (Γ₁ := Γ₁) (Γ₂ := Γ₂) A B d => fun hΓ hΔ => by
      have hex : allSigOrPi i (Γ₁ ++ A :: B :: Γ₂) = true := by
        simp only [allSigOrPi_append, allSigOrPi_cons, Bool.and_eq_true] at hΓ ⊢
        exact ⟨hΓ.1, hΓ.2.2.1, hΓ.2.1, hΓ.2.2.2⟩
      exact gDagAppendUnary (Γ₁ ++ B :: A :: Γ₂) Δ hΓ hΔ (gStarToGDagAux d hex hΔ) (.exchangeL · Γ₁ Γ₂ A B)
        fun _ hlt hs => by
        simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
          List.length_map, hlt, hs, decide_true, Bool.and_self]
  | .exchangeR (Δ₁ := Δ₁) (Δ₂ := Δ₂) A B d => fun hΓ hΔ => by
      have hex : allSigOrPi i (Δ₁ ++ A :: B :: Δ₂) = true := by
        simp only [allSigOrPi_append, allSigOrPi_cons, Bool.and_eq_true] at hΔ ⊢
        exact ⟨hΔ.1, hΔ.2.2.1, hΔ.2.1, hΔ.2.2.2⟩
      exact gDagAppendUnary Γ (Δ₁ ++ B :: A :: Δ₂) hΓ hΔ (gStarToGDagAux d hΓ hex) (.exchangeR · Δ₁ Δ₂ A B)
        fun _ hlt hs => by
        simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
          List.length_map, hlt, hs, decide_true, Bool.and_self]
  | .negL (Γ := Γ') A d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, isSigOrPi_neg_iff, Bool.and_eq_true] using hΓ : _ ∧ _)
      exact gDagAppendUnary (.neg A :: Γ') Δ hΓ hΔ (gStarToGDagAux d h.2 (by simp [allSigOrPi_cons, h.1, hΔ]))
        (.negL · A) fun _ hlt hs => by
        simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
          List.length_map, hlt, hs, decide_true, Bool.and_self]
  | .negR (Δ := Δ') A d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, isSigOrPi_neg_iff, Bool.and_eq_true] using hΔ : _ ∧ _)
      exact gDagAppendUnary Γ (.neg A :: Δ') hΓ hΔ (gStarToGDagAux d (by simp [allSigOrPi_cons, h.1, hΓ]) h.2)
        (.negR · A) fun _ hlt hs => by
        simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
          List.length_map, hlt, hs, decide_true, Bool.and_self]
  | .andL (Γ := Γ') A B d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΓ : _ ∧ _)
      have hAB := isSigOrPi_and_iff A B h.1
      exact gDagAppendUnary (.and A B :: Γ') Δ hΓ hΔ
        (gStarToGDagAux d (by simp [allSigOrPi_cons, hAB.1, hAB.2, h.2]) hΔ) (.andL · A B) fun _ hlt hs => by
          simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, List.length_map, hlt, hs,
            decide_true, Bool.and_self, List.drop]
  | .andR (Δ := Δ') A B d₁ d₂ => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΔ : _ ∧ _)
      have hAB := isSigOrPi_and_iff A B h.1
      exact gDagAppendBinary Γ (.and A B :: Δ') hΓ hΔ
        (gStarToGDagAux d₁ hΓ (by simp [allSigOrPi_cons, hAB.1, h.2]))
        (gStarToGDagAux d₂ hΓ (by simp [allSigOrPi_cons, hAB.2, h.2])) (.andR · · A B)
        fun _ _ hi1 hi2 hs1 hs2 => by
          simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, List.length_append, List.length_map,
            hs1, hs2, decide_true, Bool.and_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by omega, by omega⟩
  | .orL (Γ := Γ') A B d₁ d₂ => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΓ : _ ∧ _)
      have hAB := isSigOrPi_or_iff A B h.1
      exact gDagAppendBinary (.or A B :: Γ') Δ hΓ hΔ (gStarToGDagAux d₁ (by simp [allSigOrPi_cons, hAB.1, h.2]) hΔ)
        (gStarToGDagAux d₂ (by simp [allSigOrPi_cons, hAB.2, h.2]) hΔ) (.orL · · A B) fun _ _ hi1 hi2 hs1 hs2 => by
          simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, List.length_append, List.length_map,
            hs1, hs2, decide_true, Bool.and_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by omega, by omega⟩
  | .orR (Δ := Δ') A B d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΔ : _ ∧ _)
      have hAB := isSigOrPi_or_iff A B h.1
      exact gDagAppendUnary Γ (.or A B :: Δ') hΓ hΔ
        (gStarToGDagAux d hΓ (by simp [allSigOrPi_cons, hAB.1, hAB.2, h.2])) (.orR · A B) fun _ hlt hs => by
          simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, List.length_map, hlt, hs,
            decide_true, Bool.and_self, List.drop]
  | .impL (Γ := Γ') A B d₁ d₂ => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΓ : _ ∧ _)
      have hAB := isSigOrPi_imp_iff A B h.1
      exact gDagAppendBinary (.imp A B :: Γ') Δ hΓ hΔ
        (gStarToGDagAux d₁ h.2 (by simp [allSigOrPi_cons, hAB.1, hΔ]))
        (gStarToGDagAux d₂ (by simp [allSigOrPi_cons, hAB.2, h.2]) hΔ) (.impL · · A B)
        fun _ _ hi1 hi2 hs1 hs2 => by
          simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, List.length_append, List.length_map,
            hs1, hs2, decide_true, Bool.and_true, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by omega, by omega⟩
  | .impR (Δ := Δ') A B d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΔ : _ ∧ _)
      have hAB := isSigOrPi_imp_iff A B h.1
      exact gDagAppendUnary Γ (.imp A B :: Δ') hΓ hΔ
        (gStarToGDagAux d (by simp [allSigOrPi_cons, hAB.1, hΓ]) (by simp [allSigOrPi_cons, hAB.2, h.2]))
        (.impR · A B) fun _ hlt hs => by
        simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ,
          List.length_map, hlt, hs, decide_true, Bool.and_self]
  | .exR (Δ := Δ') A B hB d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΔ : _ ∧ _)
      exact gDagAppendUnary Γ (.ex A :: Δ') hΓ hΔ
        (gStarToGDagAux d hΓ (by simp [allSigOrPi_cons, isSigOrPi_openQ_ex h.1 hB, h.2])) (.exR · A B)
        fun _ hlt hs => by
          simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, List.length_map, hlt, hs, hB,
            decide_true, Bool.and_self]
  | .exL (Γ := Γ') A q hF d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΓ : _ ∧ _)
      exact gDagAppendUnary (.ex A :: Γ') Δ hΓ hΔ
        (gStarToGDagAux d (by simp [allSigOrPi_cons, isSigOrPi_openQ_ex (B := .fvar q) h.1 rfl, h.2]) hΔ)
        (.exL · A q) fun _ hlt hs => by
          simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, List.length_map, hlt, hs, hF,
            decide_true, Bool.and_self]
  | .allL (Γ := Γ') A B hB d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΓ : _ ∧ _)
      exact gDagAppendUnary (.all A :: Γ') Δ hΓ hΔ
        (gStarToGDagAux d (by simp [allSigOrPi_cons, isSigOrPi_openQ_all h.1 hB, h.2]) hΔ) (.allL · A B)
        fun _ hlt hs => by
          simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, List.length_map, hlt, hs, hB,
            decide_true, Bool.and_self]
  | .allR (Δ := Δ') A q hF d => fun hΓ hΔ => by
      have h := (by simpa only [allSigOrPi_cons, Bool.and_eq_true] using hΔ : _ ∧ _)
      exact gDagAppendUnary Γ (.all A :: Δ') hΓ hΔ
        (gStarToGDagAux d hΓ (by simp [allSigOrPi_cons, isSigOrPi_openQ_all (B := .fvar q) h.1 rfl, h.2]))
        (.allR · A q) fun _ hlt hs => by
          simp only [GDAGLine.isValid, lineFormulasAllowed, hΓ, hΔ, List.length_map, hlt, hs, hF,
            decide_true, Bool.and_self]
  | .cut A hSig d₁ d₂ => fun hΓ hΔ => by
      have hA : isSigOrPi i A = true := by simp [isSigOrPi, hSig]
      exact gDagAppendBinary Γ Δ hΓ hΔ (gStarToGDagAux d₁ hΓ (by simp [allSigOrPi_cons, hA, hΔ]))
        (gStarToGDagAux d₂ (by simp [allSigOrPi_cons, hA, hΓ]) hΔ) (.cut · · A) fun _ _ hi1 hi2 hs1 hs2 => by
          simp only [GDAGLine.isValid, lineFormulasAllowed, cutFormulaAllowed, hΓ, hΔ, hSig,
            List.length_append, List.length_map, hs1, hs2, decide_true, Bool.and_true,
            Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by omega, by omega⟩

/-- Linear-size embedding `G_i^* ≤_p G_i` (`gStar_to_gDag`, `[propext, Quot.sound]`): every
tree-like `GStarProof i Γ Δ` whose root lies in `Σ^q_i ∪ Π^q_i` compiles directly into a DAG
`GDAGProof i Γ Δ` with exact step and size preservation (`gDagSize = gStarSize`). -/
def gStarToGDag {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ)
    (hΓ : allSigOrPi i Γ = true) (hΔ : allSigOrPi i Δ = true) : GDAGProof i Γ Δ :=
  gStarToGDagAux d hΓ hΔ

/-- Exact size and step-count equations for `gDagAppendUnary`. -/
theorem gDagAppendUnary_size {i : Nat} {lhs rhs Γ Δ : List QForm}
    {hL : allSigOrPi i lhs = true} {hR : allSigOrPi i rhs = true} {p : GDAGProof i Γ Δ}
    {mkRule : Nat → GDAGRule} {hmk} :
    gDagSize (gDagAppendUnary lhs rhs hL hR p mkRule hmk) = seqSize lhs rhs + gDagSize p ∧
    gDagStepCount (gDagAppendUnary lhs rhs hL hR p mkRule hmk) = gDagStepCount p + 1 := by
  refine ⟨?_, by simp only [gDagStepCount, gDagAppendUnary, List.length_append, List.length_singleton]⟩
  dsimp only [gDagSize, gDagAppendUnary]; rw [gDagLinesSize_append]
  simp only [gDagLinesSize, Nat.add_zero]; exact Nat.add_comm _ _

/-- Exact size and step-count equations for `gDagAppendBinary`. -/
theorem gDagAppendBinary_size {i : Nat} {lhs rhs Γ₁ Δ₁ Γ₂ Δ₂ : List QForm}
    {hL : allSigOrPi i lhs = true} {hR : allSigOrPi i rhs = true}
    {p₁ : GDAGProof i Γ₁ Δ₁} {p₂ : GDAGProof i Γ₂ Δ₂} {mkRule : Nat → Nat → GDAGRule} {hmk} :
    gDagSize (gDagAppendBinary lhs rhs hL hR p₁ p₂ mkRule hmk) =
      seqSize lhs rhs + gDagSize p₁ + gDagSize p₂ ∧
    gDagStepCount (gDagAppendBinary lhs rhs hL hR p₁ p₂ mkRule hmk) =
      gDagStepCount p₁ + gDagStepCount p₂ + 1 := by
  refine ⟨?_, by
    simp only [gDagStepCount, gDagAppendBinary, List.length_append, List.length_map,
      List.length_singleton, Nat.add_assoc]⟩
  dsimp only [gDagSize, gDagAppendBinary]; rw [gDagLinesSize_append, gDagLinesSize_append]
  simp only [gDagLinesSize, gDagLinesSize_map_shift]; omega

private theorem gStarToGDagAux_size {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ) :
    ∀ (hΓ : allSigOrPi i Γ = true) (hΔ : allSigOrPi i Δ = true),
      gDagSize (gStarToGDagAux d hΓ hΔ) = gStarSize d ∧
      gDagStepCount (gStarToGDagAux d hΓ hΔ) = gStarStepCount d := by
  induction d with
  | ax _ _ _ | botL _ | topR _ =>
      intro hΓ hΔ
      exact ⟨by simp only [gStarToGDagAux, gDagSize, gDagLinesSize, gStarSize], rfl⟩
  | weakenL _ _ ih | weakenR _ _ ih | contractL _ _ ih | contractR _ _ ih
  | exchangeL _ _ _ ih | exchangeR _ _ _ ih | negL _ _ ih | negR _ _ ih
  | andL _ _ _ ih | orR _ _ _ ih | impR _ _ _ ih | exR _ _ _ _ ih
  | exL _ _ _ _ ih | allL _ _ _ _ ih | allR _ _ _ _ ih =>
      intro hΓ hΔ
      simp only [gStarToGDagAux, gDagAppendUnary_size, gStarSize, gStarStepCount]
      exact ⟨by rw [(ih _ _).1], by rw [(ih _ _).2]⟩
  | andR _ _ _ _ ih₁ ih₂ | orL _ _ _ _ ih₁ ih₂ | impL _ _ _ _ ih₁ ih₂ | cut _ _ _ _ ih₁ ih₂ =>
      intro hΓ hΔ
      simp only [gStarToGDagAux, gDagAppendBinary_size, gStarSize, gStarStepCount]
      exact ⟨by rw [(ih₁ _ _).1, (ih₂ _ _).1]; omega, by rw [(ih₁ _ _).2, (ih₂ _ _).2]⟩

/-- Exact size preservation of `gStarToGDag` (`gDagSize (gStarToGDag d) = gStarSize d`). -/
theorem gStar_to_gDag_size {i : Nat} {Γ Δ : List QForm} (d : GStarProof i Γ Δ)
    (hΓ : allSigOrPi i Γ = true) (hΔ : allSigOrPi i Δ = true) :
    gDagSize (gStarToGDag d hΓ hΔ) = gStarSize d ∧
    gDagStepCount (gStarToGDag d hΓ hΔ) = gStarStepCount d :=
  gStarToGDagAux_size d hΓ hΔ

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
    (prev : List (List QForm × List QForm)) (ln : GDAGLine)
    (hv : ln.isValid bound₁ prev = true) : ln.isValid bound₂ prev = true := by
  rcases ln with ⟨lhs, rhs, rule⟩
  simp only [GDAGLine.isValid, Bool.and_eq_true] at hv ⊢
  rcases hv with ⟨hv1, hv2⟩
  refine ⟨hLine lhs rhs hv1, ?_⟩
  cases rule with
  | cut idx₁ idx₂ A =>
      simp only [Bool.and_eq_true, and_assoc] at hv2 ⊢; exact ⟨hv2.1, hv2.2.1, hCut A hv2.2.2.1, hv2.2.2.2⟩
  | ax _ | botL | topR | weakenL _ _ | weakenR _ _ | contractL _ _ | contractR _ _
  | exchangeL _ _ _ _ _ | exchangeR _ _ _ _ _ | negL _ _ | negR _ _ | andL _ _ _
  | andR _ _ _ _ | orL _ _ _ _ | orR _ _ _ | impL _ _ _ _ | impR _ _ _ | exR _ _ _
  | exL _ _ _ | allL _ _ _ | allR _ _ _ =>
      exact hv2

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
      subst this; exact List.mem_cons_self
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
    | neg _ h => exact ⟨fun h1 => (h k).2 h1, fun h1 => (h k).1 h1⟩
    | and _ _ h1 h2 | or _ _ h1 h2 =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · simp only [closeOne, hasSigmaRank_succ_and, hasSigmaRank_succ_or, Bool.and_eq_true] at h ⊢
          exact ⟨(h1 k).1 h.1, (h2 k).1 h.2⟩
        · simp only [closeOne, hasPiRank_succ_and, hasPiRank_succ_or, Bool.and_eq_true] at h ⊢
          exact ⟨(h1 k).2 h.1, (h2 k).2 h.2⟩
    | imp _ _ h1 h2 =>
        refine ⟨fun h => ?_, fun h => ?_⟩
        · simp only [closeOne, hasSigmaRank_succ_imp, Bool.and_eq_true] at h ⊢
          exact ⟨(h1 k).2 h.1, (h2 k).1 h.2⟩
        · simp only [closeOne, hasPiRank_succ_imp, Bool.and_eq_true] at h ⊢
          exact ⟨(h1 k).1 h.1, (h2 k).2 h.2⟩
    | ex b h => exact ⟨fun h1 => (h (k + 1)).1 h1, fun h1 => hEx k b h1⟩
    | all b h => exact ⟨fun h1 => hAll k b h1, fun h1 => (h (k + 1)).2 h1⟩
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

private def gStarWrapAllR {i : Nat} (ctx : List QForm)
    (hClosed : ∀ c ∈ ctx, ∀ q, usesVarQ q c = false)
    {φ : QForm} (hlc : lcQ 0 φ = true) :
    ∀ vs : List Nat, GStarProof (i + 1) ctx [φ] → GStarProof (i + 1) ctx [closeVars vs φ]
  | [], d => d
  | v :: vs, d => by
      have hF : freshForSeq v ctx [] (closeOne 0 v (closeVars vs φ)) = true := by
        simp only [freshForSeq, List.any_nil, Bool.not_false, Bool.and_true, Bool.and_eq_true,
          Bool.not_eq_true', List.any_eq_false]
        exact ⟨fun c hc => by rw [hClosed c hc v]; exact Bool.false_ne_true,
          by simp only [usesVarQ_closeOne, ↓reduceIte]⟩
      exact .allR (closeOne 0 v (closeVars vs φ)) v hF
        (gStarCastR (by rw [openQ_closeOne v 0 _ (lcQ_closeVars hlc vs)])
          (gStarWrapAllR ctx hClosed hlc vs d))

private theorem gStarWrapAllR_size {i : Nat} (ctx : List QForm)
    (hClosed : ∀ c ∈ ctx, ∀ q, usesVarQ q c = false)
    {φ : QForm} (hlc : lcQ 0 φ = true) :
    ∀ (vs : List Nat) (d : GStarProof (i + 1) ctx [φ]),
      gStarSize (gStarWrapAllR ctx hClosed hlc vs d) ≤
        gStarSize d + vs.length * (qListSize ctx + qSize φ + vs.length + 2)
  | [], _ => by simp only [gStarWrapAllR, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | v :: vs, d => by
      dsimp only [gStarWrapAllR]
      simp only [gStarSize, gStarSize_castR, seqSize, qListSize, qSize, qSize_closeVars]
      have ih := gStarWrapAllR_size ctx hClosed hlc vs d
      have h1 : qSize (closeOne 0 v (closeVars vs φ)) = qSize φ + vs.length := by
        have := qSize_closeVars (v :: vs) φ; simp only [closeVars, qSize, List.length_cons] at this; omega
      have hmono := Nat.mul_le_mul_left vs.length
        (by omega : qListSize ctx + qSize φ + vs.length + 2 ≤ qListSize ctx + qSize φ + (vs.length + 1) + 2)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega

private def gStarUnwrapAllL {i : Nat} {φ : QForm} (hlc : lcQ 0 φ = true) {Γ Δ : List QForm} :
    ∀ vs : List Nat, GStarProof (i + 1) (φ :: Γ) Δ → GStarProof (i + 1) (closeVars vs φ :: Γ) Δ
  | [], d => d
  | v :: vs, d =>
      .allL (closeOne 0 v (closeVars vs φ)) (.fvar v) rfl
        (gStarCastL (by rw [openQ_closeOne v 0 _ (lcQ_closeVars hlc vs)]) (gStarUnwrapAllL hlc vs d))

private theorem gStarUnwrapAllL_size {i : Nat} {φ : QForm} (hlc : lcQ 0 φ = true)
    {Γ Δ : List QForm} :
    ∀ (vs : List Nat) (d : GStarProof (i + 1) (φ :: Γ) Δ),
      gStarSize (gStarUnwrapAllL hlc vs d) ≤
        gStarSize d + vs.length * (qSize φ + vs.length + seqSize Γ Δ + 1)
  | [], _ => by simp only [gStarUnwrapAllL, List.length_nil, Nat.zero_mul, Nat.add_zero]; exact Nat.le_refl _
  | v :: vs, d => by
      dsimp only [gStarUnwrapAllL]
      simp only [gStarSize, gStarSize_castL, seqSize, qListSize, qSize, qSize_closeVars]
      have ih := gStarUnwrapAllL_size hlc vs d
      have h1 : qSize (closeOne 0 v (closeVars vs φ)) = qSize φ + vs.length := by
        have := qSize_closeVars (v :: vs) φ; simp only [closeVars, qSize, List.length_cons] at this; omega
      have hmono := Nat.mul_le_mul_left vs.length
        (by omega : qSize φ + vs.length + seqSize Γ Δ + 1 ≤ qSize φ + (vs.length + 1) + seqSize Γ Δ + 1)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul, seqSize] at ih hmono ⊢; omega

private theorem gStarConjRList_ax_size {i : Nat} {Γ Δ : List QForm} :
    ∀ (fs : List QForm) (hL : ∀ f ∈ fs, f ∈ Γ),
      gStarSize (gStarConjRList (i := i) (Γ := Γ) (Δ := Δ) fs
        (fun f hf => .ax f (hL f hf) List.mem_cons_self)) ≤
      (fs.length + 1) * (2 * qListSize fs + 2 * seqSize Γ Δ + 2 * fs.length + 2)
  | [], _ => by
      simp only [gStarConjRList, gStarSize, seqSize, qListSize, qConj, qSize, List.length_nil,
        Nat.zero_add, Nat.one_mul]; omega
  | f :: rest, hL => by
      dsimp only [gStarConjRList]; simp only [gStarSize]
      have ih := gStarConjRList_ax_size (i := i) (Γ := Γ) (Δ := Δ) rest
        (fun g hg => hL g (List.mem_cons_of_mem _ hg))
      have h1 : seqSize Γ (qConj (f :: rest) :: Δ) ≤ qListSize (f :: rest) + seqSize Γ Δ + rest.length + 2 := by
        have := qSize_qConj (f :: rest); simp only [seqSize, qListSize, List.length_cons] at this ⊢; omega
      have h2 : seqSize Γ (f :: Δ) ≤ qListSize (f :: rest) + seqSize Γ Δ := by
        simp only [seqSize, qListSize]; omega
      have hmono : (rest.length + 1) * (2 * qListSize rest + 2 * seqSize Γ Δ + 2 * rest.length + 2) ≤
          (rest.length + 1) * (2 * qListSize (f :: rest) + 2 * seqSize Γ Δ + 2 * (f :: rest).length + 2) :=
        Nat.mul_le_mul_left _ (by simp only [qListSize, List.length_cons]; omega)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at ih hmono ⊢; omega

private theorem gStarDisjLList_ax_size {i : Nat} {Γ Δ : List QForm} :
    ∀ (fs : List QForm) (hR : ∀ f ∈ fs, f ∈ Δ),
      gStarSize (gStarDisjLList (i := i) (Γ := Γ) (Δ := Δ) fs
        (fun f hf => .ax f List.mem_cons_self (hR f hf))) ≤
      (fs.length + 1) * (2 * qListSize fs + 2 * seqSize Γ Δ + 2 * fs.length + 2)
  | [], _ => by
      simp only [gStarDisjLList, gStarSize, seqSize, qListSize, qDisj, qSize, List.length_nil,
        Nat.zero_add, Nat.one_mul]; omega
  | f :: rest, hR => by
      dsimp only [gStarDisjLList]; simp only [gStarSize]
      have ih := gStarDisjLList_ax_size (i := i) (Γ := Γ) (Δ := Δ) rest
        (fun g hg => hR g (List.mem_cons_of_mem _ hg))
      have h1 : seqSize (qDisj (f :: rest) :: Γ) Δ ≤ qListSize (f :: rest) + seqSize Γ Δ + rest.length + 2 := by
        have := qSize_qDisj (f :: rest); simp only [seqSize, qListSize, List.length_cons] at this ⊢; omega
      have h2 : seqSize (f :: Γ) Δ ≤ qListSize (f :: rest) + seqSize Γ Δ := by
        simp only [seqSize, qListSize]; omega
      have hmono : (rest.length + 1) * (2 * qListSize rest + 2 * seqSize Γ Δ + 2 * rest.length + 2) ≤
          (rest.length + 1) * (2 * qListSize (f :: rest) + 2 * seqSize Γ Δ + 2 * (f :: rest).length + 2) :=
        Nat.mul_le_mul_left _ (by simp only [qListSize, List.length_cons]; omega)
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at ih hmono ⊢; omega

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
    (gStarConjRList Γ (fun f hf => .ax f hf List.mem_cons_self))
    (gStarDisjLList Δ (fun f hf => .ax f List.mem_cons_self hf))

private def gStarUseCtxAt {i : Nat} (ctxForms : List QForm) (idx : Nat)
    (prev : List (List QForm × List QForm)) (hidx : idx < prev.length)
    (hmem : ∀ k < prev.length,
      let s := prev.getD k ([], [])
      closeVars (fvarsQ (seqToForm s.1 s.2)) (seqToForm s.1 s.2) ∈ ctxForms)
    (hlc : ∀ k < prev.length,
      let s := prev.getD k ([], [])
      lcQ 0 (seqToForm s.1 s.2) = true) :
    { d : GStarProof (i + 1) ((prev.getD idx ([], [])).1 ++ ctxForms) (prev.getD idx ([], [])).2 //
      let s := prev.getD idx ([], [])
      let M := seqSize s.1 s.2 + qListSize ctxForms + ctxForms.length + 2
      gStarSize d ≤ 80 * (M * M) } := by
  set s := prev.getD idx ([], [])
  let sf := seqToForm s.1 s.2; let cf := closeVars (fvarsQ sf) sf
  let M := seqSize s.1 s.2 + qListSize ctxForms + ctxForms.length + 2
  have hM3 : 3 ≤ M := by simp only [M, seqSize]; omega
  have hM2 : M ≤ M * M := Nat.le_mul_of_pos_right M (by omega)
  have hs1Sz : qListSize s.1 ≤ seqSize s.1 s.2 := by simp only [seqSize]; omega
  have hs2Sz : qListSize s.2 ≤ seqSize s.1 s.2 := by simp only [seqSize]; omega
  have hs1L : s.1.length ≤ seqSize s.1 s.2 := Nat.le_trans (list_length_le_qListSize s.1) hs1Sz
  have hs2L : s.2.length ≤ seqSize s.1 s.2 := Nat.le_trans (list_length_le_qListSize s.2) hs2Sz
  have hsfSz : qSize sf ≤ 3 * M := Nat.le_trans (qSize_seqToForm_le_three s.1 s.2) (by simp only [M]; omega)
  have hfvL : (fvarsQ sf).length ≤ 3 * M := Nat.le_trans (fvarsQ_length_le sf) hsfSz
  have hcfSz : qSize cf ≤ 6 * M := Nat.le_trans (qSize_closeVars_seqToForm s.1 s.2) (by simp only [M]; omega)
  let dBase : GStarProof (i + 1) (sf :: s.1 ++ ctxForms) s.2 :=
    .impL (qConj s.1) (qDisj s.2)
      (gStarConjRList s.1 (fun f hf => .ax f (List.mem_append_left _ hf) List.mem_cons_self))
      (gStarDisjLList s.2 (fun f hf => .ax f List.mem_cons_self hf))
  have hseqM : seqSize (s.1 ++ ctxForms) s.2 ≤ M := by simp only [M, seqSize, qListSize_append]; omega
  have hBaseSz : gStarSize dBase ≤ 36 * (M * M) := by
    have hL := Nat.le_trans (gStarConjRList_ax_size (i := i + 1) (Γ := s.1 ++ ctxForms) (Δ := s.2) s.1
      (fun f hf => List.mem_append_left _ hf))
      (mul_sq_bound (c := 2) (d := 7) (x := M) (by omega) (by simp only [M] at hs1Sz hs1L hseqM ⊢; omega))
    have hR := Nat.le_trans (gStarDisjLList_ax_size (i := i + 1) (Γ := s.1 ++ ctxForms) (Δ := s.2) s.2
      (fun _ hf => hf))
      (mul_sq_bound (c := 2) (d := 7) (x := M) (by omega) (by simp only [M] at hs2Sz hs2L hseqM ⊢; omega))
    have hRoot : seqSize (sf :: s.1 ++ ctxForms) s.2 ≤ 4 * M := by
      simp only [seqSize, qListSize, qListSize_append] at hseqM ⊢; omega
    dsimp only [dBase, sf, seqToForm]; simp only [gStarSize] at hRoot ⊢
    dsimp only [sf, seqToForm] at hRoot; omega
  let dClose : GStarProof (i + 1) (cf :: s.1 ++ ctxForms) s.2 := gStarUnwrapAllL (hlc idx hidx) (fvarsQ sf) dBase
  have hCloseSz : gStarSize dClose ≤ 60 * (M * M) := by
    have h1 := gStarUnwrapAllL_size (hlc idx hidx) (fvarsQ sf) dBase
    have hMul := mul_sq_bound (c := 3) (d := 8) (x := M) hfvL
      (by omega : qSize sf + (fvarsQ sf).length + seqSize (s.1 ++ ctxForms) s.2 + 1 ≤ 8 * M)
    exact Nat.le_trans h1 (Nat.le_trans (Nat.add_le_add hBaseSz hMul) (by omega))
  let pos := ctxForms.idxOf cf
  have hpos : pos < ctxForms.length := List.idxOf_lt_length_of_mem (hmem idx hidx)
  have hsplit : ctxForms = ctxForms.take pos ++ cf :: ctxForms.drop (pos + 1) := by
    conv_lhs => rw [← List.take_append_drop pos ctxForms]
    rw [List.drop_eq_getElem_cons hpos, List.getElem_idxOf hpos]
  have hTakeSz : qListSize (ctxForms.take pos) + qSize cf + qListSize (ctxForms.drop (pos + 1)) =
      qListSize ctxForms := by
    conv_rhs => rw [hsplit]
    simp only [qListSize_append, qListSize]; omega
  let mid := s.1 ++ ctxForms.take pos; let suf := ctxForms.drop (pos + 1)
  have hMidLen : mid.length ≤ 1 * M := by
    simp only [mid, List.length_append, List.length_take, Nat.one_mul]; simp only [M] at hs1L ⊢; omega
  have hEq1 : cf :: s.1 ++ ctxForms = ([cf] ++ mid) ++ cf :: suf := by
    conv_lhs => rw [hsplit]
    simp [mid, suf, List.append_assoc]
  let dPull : GStarProof (i + 1) (cf :: cf :: (mid ++ suf)) s.2 :=
    gStarCastL (by simp only [List.singleton_append, List.append_assoc])
      (gStarMoveLLeft [cf] cf mid (suf := suf) (gStarCastL hEq1 dClose))
  have hPullSz : gStarSize dPull ≤ 68 * (M * M) := by
    simp only [dPull, gStarSize_castL]
    have h1 := gStarMoveLLeft_size [cf] cf mid (suf := suf) (gStarCastL hEq1 dClose)
    rw [gStarSize_castL] at h1
    have hMul := mul_sq_bound (c := 1) (d := 8) (x := M) hMidLen
      (by simp only [mid, suf, seqSize, qListSize_append, qListSize] at hTakeSz ⊢
          simp only [M, seqSize] at hcfSz ⊢; omega : seqSize ([cf] ++ mid ++ [cf] ++ suf) s.2 ≤ 8 * M)
    omega
  have hEq2 : [] ++ mid ++ cf :: suf = s.1 ++ ctxForms := by
    conv_rhs => rw [hsplit]
    simp [mid, suf, List.append_assoc]
  let dFin : GStarProof (i + 1) (s.1 ++ ctxForms) s.2 :=
    gStarCastL hEq2 (gStarMoveLRight [] cf mid (suf := suf) (.contractL cf dPull))
  refine ⟨dFin, ?_⟩
  simp only [dFin, gStarSize_castL]
  have h1 := gStarMoveLRight_size [] cf mid (suf := suf) (.contractL cf dPull)
  simp only [gStarSize, List.nil_append] at h1
  have hCon : seqSize (cf :: (mid ++ suf)) s.2 ≤ 8 * M := by
    simp only [mid, suf, seqSize, qListSize_append, qListSize] at hTakeSz ⊢; simp only [M, seqSize]; omega
  have hMul := mul_sq_bound (c := 1) (d := 8) (x := M) hMidLen
    (by simp only [mid, suf, List.nil_append, seqSize, qListSize_append, qListSize] at hTakeSz ⊢
        simp only [M, seqSize]; omega : seqSize ([] ++ mid ++ [cf] ++ suf) s.2 ≤ 8 * M)
  have h8m : 8 * M ≤ 4 * (M * M) := by
    have := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right M hM3); rw [← Nat.mul_assoc] at this; omega
  simp only [List.nil_append] at hMul; change _ ≤ 80 * (M * M); omega

private theorem gDagLine_ctx_fresh {q : Nat} {ctxForms : List QForm}
    (hClosed : ∀ c ∈ ctxForms, ∀ v, usesVarQ v c = false)
    {Γ Δ : List QForm} {A : QForm} (hF : freshForSeq q Γ Δ A = true) :
    freshForSeq q (Γ ++ ctxForms) Δ A = true := by
  simp only [freshForSeq, List.any_append, Bool.and_eq_true, Bool.not_eq_true',
    Bool.or_eq_false_iff, List.any_eq_false] at hF ⊢
  exact ⟨⟨⟨hF.1.1, fun c hc => by rw [hClosed c hc q]; exact Bool.false_ne_true⟩, hF.1.2⟩, hF.2⟩

private def gDagLineToGStar {i : Nat} (B : Nat) (hB1 : 1 ≤ B)
    (prev : List (List QForm × List QForm)) (ctxForms : List QForm)
    (hClosed : ∀ c ∈ ctxForms, ∀ v, usesVarQ v c = false)
    (hmem : ∀ k < prev.length,
      let s := prev.getD k ([], [])
      closeVars (fvarsQ (seqToForm s.1 s.2)) (seqToForm s.1 s.2) ∈ ctxForms)
    (hlc : ∀ k < prev.length,
      let s := prev.getD k ([], [])
      lcQ 0 (seqToForm s.1 s.2) = true)
    (hPrevB : ∀ k < prev.length, seqSize (prev.getD k ([], [])).1 (prev.getD k ([], [])).2 ≤ B)
    (hCtxSize : qListSize ctxForms ≤ 6 * B) (hCtxLen : ctxForms.length ≤ B)
    (ln : GDAGLine) (hv : ln.isValid (some i) prev = true) (hLnB : seqSize ln.lhs ln.rhs ≤ B) :
    { d : GStarProof (i + 1) ctxForms
        [closeVars (fvarsQ (seqToForm ln.lhs ln.rhs)) (seqToForm ln.lhs ln.rhs)] //
      gStarSize d ≤ 17000 * (B * (B * B)) } := by
  simp only [GDAGLine.isValid, Bool.and_eq_true] at hv
  have hAll := hv.1; simp only [lineFormulasAllowed, Bool.and_eq_true] at hAll
  have hsfSig := isSigmaQ_seqToForm hAll.1 hAll.2
  have hsfLc : lcQ 0 (seqToForm ln.lhs ln.rhs) = true :=
    (by simpa only [IsSigmaQ, Bool.and_eq_true] using hsfSig : _ ∧ _).2
  have hUse : ∀ (idx : Nat) (hidx : idx < prev.length),
      { d : GStarProof (i + 1) ((prev.getD idx ([], [])).1 ++ ctxForms) (prev.getD idx ([], [])).2 //
        gStarSize d ≤ 8000 * (B * B) } := fun idx hidx => by
    have hr := gStarUseCtxAt (i := i) ctxForms idx prev hidx hmem hlc
    refine ⟨hr.1, Nat.le_trans hr.2 ?_⟩
    have hM : seqSize (prev.getD idx ([], [])).1 (prev.getD idx ([], [])).2 +
        qListSize ctxForms + ctxForms.length + 2 ≤ 10 * B := by have := hPrevB idx hidx; omega
    have hsq := mul_sq_bound (c := 10) (d := 10) (x := B) hM hM
    exact Nat.le_trans (Nat.mul_le_mul_left 80 hsq) (by rw [← Nat.mul_assoc])
  have hBody : { d : GStarProof (i + 1) (ln.lhs ++ ctxForms) ln.rhs //
      gStarSize d ≤ seqSize (ln.lhs ++ ctxForms) ln.rhs + 16000 * (B * B) } := by
    have hr := hv.2
    cases hrule : ln.rule with
    | ax A =>
        rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
        exact ⟨.ax A (List.mem_append_left _ hr.1) hr.2, by simp only [gStarSize]; omega⟩
    | botL =>
        rw [hrule] at hr
        exact ⟨.botL (List.mem_append_left _ (of_decide_eq_true hr)), by simp only [gStarSize]; omega⟩
    | topR =>
        rw [hrule] at hr; exact ⟨.topR (of_decide_eq_true hr), by simp only [gStarSize]; omega⟩
    | weakenL idx A =>
        rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
        have hp := hUse idx hr.1; rw [hr.2.1, hr.2.2]
        exact ⟨.weakenL A hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
    | weakenR idx A =>
        rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
        have hp := hUse idx hr.1; rw [hr.2.1, hr.2.2]
        exact ⟨.weakenR A hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
    | contractL idx A =>
        rw [hrule] at hr; match hL : ln.lhs with
        | A' :: Γ =>
            rw [hL] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp := hUse idx hr.1; rw [hr.2.2.1] at hp; rw [hr.2.1, hr.2.2.2]
            exact ⟨.contractL A hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
        | [] => simp only [hL, Bool.and_false] at hr; exact Bool.noConfusion hr
    | contractR idx A =>
        rw [hrule] at hr; match hR : ln.rhs with
        | A' :: Δ =>
            rw [hR] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp := hUse idx hr.1; rw [hr.2.2.2] at hp; rw [hr.2.2.1, hr.2.1]
            exact ⟨.contractR A hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
        | [] => simp only [hR, Bool.and_false] at hr; exact Bool.noConfusion hr
    | exchangeL idx Γ₁ Γ₂ A B' =>
        rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
        have hp := hUse idx hr.1; rw [hr.2.1] at hp; rw [hr.2.2.1, hr.2.2.2]
        refine ⟨gStarCastL (Eq.symm (by simp only [List.append_assoc, List.cons_append]))
          (.exchangeL (Γ₁ := Γ₁) (Γ₂ := Γ₂ ++ ctxForms) A B'
            (gStarCastL (by simp only [List.append_assoc, List.cons_append]) hp.1)), ?_⟩
        simp only [gStarSize_castL, gStarSize]
        have hseq : seqSize (Γ₁ ++ B' :: A :: (Γ₂ ++ ctxForms)) (prev.getD idx ([], [])).2 =
            seqSize ((Γ₁ ++ B' :: A :: Γ₂) ++ ctxForms) (prev.getD idx ([], [])).2 := by
          simp only [List.append_assoc, List.cons_append]
        have := hp.2; omega
    | exchangeR idx Δ₁ Δ₂ A B' =>
        rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
        have hp := hUse idx hr.1; rw [hr.2.2.1] at hp; rw [hr.2.1, hr.2.2.2]
        exact ⟨.exchangeR A B' hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
    | negL idx A =>
        rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
        have hp := hUse idx hr.1; rw [hr.2.2] at hp; rw [hr.2.1]
        exact ⟨.negL A hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
    | negR idx A =>
        rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
        have hp := hUse idx hr.1; rw [hr.2.1] at hp; rw [hr.2.2]
        exact ⟨.negR A hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
    | andL idx A B' =>
        rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
        have hp := hUse idx hr.1; rw [hr.2.2.1] at hp; rw [hr.2.1, hr.2.2.2]
        exact ⟨.andL A B' hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
    | andR idx₁ idx₂ A B' =>
        rw [hrule] at hr; cases hR : ln.rhs with
        | nil => simp [hR] at hr
        | cons f Δ => cases f with
          | and A' B'' =>
            rw [hR] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp1 := hUse idx₁ hr.1; have hp2 := hUse idx₂ hr.2.1
            rw [hr.2.2.1, hr.2.2.2.2.2.2.1] at hp1; rw [hr.2.2.2.1, hr.2.2.2.2.2.2.2] at hp2
            rw [hr.2.2.2.2.1, hr.2.2.2.2.2.1]
            exact ⟨.andR A B' hp1.1 hp2.1, by simp only [gStarSize]; have := hp1.2; have := hp2.2; omega⟩
          | _ => simp [hR] at hr
    | orL idx₁ idx₂ A B' =>
        rw [hrule] at hr; cases hL : ln.lhs with
        | nil => simp [hL] at hr
        | cons f Γ => cases f with
          | or A' B'' =>
            rw [hL] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp1 := hUse idx₁ hr.1; have hp2 := hUse idx₂ hr.2.1
            rw [hr.2.2.2.2.2.2.1, hr.2.2.1] at hp1; rw [hr.2.2.2.2.2.2.2, hr.2.2.2.1] at hp2
            rw [hr.2.2.2.2.1, hr.2.2.2.2.2.1]
            exact ⟨.orL A B' hp1.1 hp2.1, by simp only [gStarSize]; have := hp1.2; have := hp2.2; omega⟩
          | _ => simp [hL] at hr
    | orR idx A B' =>
        rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
        have hp := hUse idx hr.1; rw [hr.2.2.2] at hp; rw [hr.2.1, hr.2.2.1]
        exact ⟨.orR A B' hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
    | impL idx₁ idx₂ A B' =>
        rw [hrule] at hr; cases hL : ln.lhs with
        | nil => simp [hL] at hr
        | cons f Γ => cases f with
          | imp A' B'' =>
            rw [hL] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp1 := hUse idx₁ hr.1; have hp2 := hUse idx₂ hr.2.1
            rw [hr.2.2.2.2.1, hr.2.2.2.2.2.1] at hp1; rw [hr.2.2.2.2.2.2.1, hr.2.2.2.2.2.2.2] at hp2
            rw [hr.2.2.1, hr.2.2.2.1]
            exact ⟨.impL A B' hp1.1 hp2.1, by simp only [gStarSize]; have := hp1.2; have := hp2.2; omega⟩
          | _ => simp [hL] at hr
    | impR idx A B' =>
        rw [hrule] at hr; cases hR : ln.rhs with
        | nil => simp [hR] at hr
        | cons f Δ => cases f with
          | imp A' B'' =>
            rw [hR] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp := hUse idx hr.1; rw [hr.2.2.2.1, hr.2.2.2.2] at hp; rw [hr.2.1, hr.2.2.1]
            exact ⟨.impR A B' hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
          | _ => simp [hR] at hr
    | exR idx A B' =>
        rw [hrule] at hr; cases hR : ln.rhs with
        | nil => simp [hR] at hr
        | cons f Δ => cases f with
          | ex A' =>
            rw [hR] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp := hUse idx hr.1; rw [hr.2.2.2.2] at hp; rw [hr.2.2.1, hr.2.2.2.1]
            exact ⟨.exR A B' hr.2.1 hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
          | _ => simp [hR] at hr
    | exL idx A q =>
        rw [hrule] at hr; cases hL : ln.lhs with
        | nil => simp [hL] at hr
        | cons f Γ => cases f with
          | ex A' =>
            rw [hL] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp := hUse idx hr.1; rw [hr.2.2.2.1, hr.2.2.2.2] at hp; rw [hr.2.1]
            exact ⟨.exL A q (gDagLine_ctx_fresh hClosed hr.2.2.1) hp.1,
              by simp only [gStarSize]; have := hp.2; omega⟩
          | _ => simp [hL] at hr
    | allL idx A B' =>
        rw [hrule] at hr; cases hL : ln.lhs with
        | nil => simp [hL] at hr
        | cons f Γ => cases f with
          | all A' =>
            rw [hL] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp := hUse idx hr.1; rw [hr.2.2.2.2] at hp; rw [hr.2.2.1, hr.2.2.2.1]
            exact ⟨.allL A B' hr.2.1 hp.1, by simp only [gStarSize]; have := hp.2; omega⟩
          | _ => simp [hL] at hr
    | allR idx A q =>
        rw [hrule] at hr; cases hR : ln.rhs with
        | nil => simp [hR] at hr
        | cons f Δ => cases f with
          | all A' =>
            rw [hR] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
            have hp := hUse idx hr.1; rw [hr.2.2.2.1, hr.2.2.2.2] at hp; rw [hr.2.1]
            exact ⟨.allR A q (gDagLine_ctx_fresh hClosed hr.2.2.1) hp.1,
              by simp only [gStarSize]; have := hp.2; omega⟩
          | _ => simp [hR] at hr
    | cut idx₁ idx₂ A =>
        rw [hrule] at hr; simp only [Bool.and_eq_true, and_assoc, decide_eq_true_eq] at hr
        have hp1 := hUse idx₁ hr.1; have hp2 := hUse idx₂ hr.2.1
        rw [hr.2.2.2.1, hr.2.2.2.2.1] at hp1; rw [hr.2.2.2.2.2.1, hr.2.2.2.2.2.2] at hp2
        exact ⟨.cut A (isSigmaQ_mono (Nat.le_succ i) A hr.2.2.1) hp1.1 hp2.1,
          by simp only [gStarSize]; have := hp1.2; have := hp2.2; omega⟩
  let dPack := gStarPackDisjR ln.rhs (gStarCastR (List.append_nil ln.rhs).symm hBody.1)
  let dUnp := gStarUnpackConjL ln.lhs dPack
  let dImp : GStarProof (i + 1) ctxForms [seqToForm ln.lhs ln.rhs] := .impR (qConj ln.lhs) (qDisj ln.rhs) dUnp
  let dFin := gStarWrapAllR ctxForms hClosed hsfLc (fvarsQ (seqToForm ln.lhs ln.rhs)) dImp
  refine ⟨dFin, ?_⟩
  have hB2 := Nat.le_mul_of_pos_right B hB1; have hB3 := Nat.le_mul_of_pos_left (B * B) hB1
  have h1 : gStarSize dPack ≤ gStarSize hBody.1 + 40 * (B * (B * B)) := by
    have hp := gStarPackDisjR_size ln.rhs (gStarCastR (List.append_nil ln.rhs).symm hBody.1)
    rw [gStarSize_castR] at hp; have := list_length_le_qListSize ln.rhs
    have hL1 : ln.rhs.length + 1 ≤ 2 * B := by simp only [seqSize] at hLnB; omega
    have hL2 : qListSize ln.rhs + seqSize (ln.lhs ++ ctxForms) [] + 2 ≤ 10 * B := by
      simp only [seqSize, qListSize, qListSize_append] at hLnB ⊢; omega
    have hmul := mul_cube_bound (d := 2) (e := 2) (f := 10) (x := B) hL1 hL1 hL2
    dsimp only [dPack]; omega
  have h2 : gStarSize dUnp ≤ gStarSize dPack + 56 * (B * (B * B)) := by
    have hu := gStarUnpackConjL_size ln.lhs dPack; have := list_length_le_qListSize ln.lhs
    have hL1 : ln.lhs.length + 1 ≤ 2 * B := by simp only [seqSize] at hLnB; omega
    have := qSize_qDisj ln.rhs; have := list_length_le_qListSize ln.rhs
    have hL2 : qListSize ln.lhs + seqSize ctxForms [qDisj ln.rhs] + 2 ≤ 14 * B := by
      simp only [seqSize, qListSize] at hLnB ⊢; omega
    have hmul := mul_cube_bound (d := 2) (e := 2) (f := 14) (x := B) hL1 hL1 hL2
    dsimp only [dUnp]; omega
  have h3 : gStarSize dFin ≤ gStarSize dImp + 42 * (B * B) := by
    have hw := gStarWrapAllR_size ctxForms hClosed hsfLc (fvarsQ (seqToForm ln.lhs ln.rhs)) dImp
    have hsf := qSize_seqToForm_le_three ln.lhs ln.rhs
    have hfv := fvarsQ_length_le (seqToForm ln.lhs ln.rhs)
    have hmul := mul_sq_bound (c := 3) (d := 14) (x := B)
      (by omega : (fvarsQ (seqToForm ln.lhs ln.rhs)).length ≤ 3 * B)
      (by omega : qListSize ctxForms + qSize (seqToForm ln.lhs ln.rhs) +
        (fvarsQ (seqToForm ln.lhs ln.rhs)).length + 2 ≤ 14 * B)
    dsimp only [dFin]; omega
  have hImpStep : gStarSize dImp = seqSize ctxForms [seqToForm ln.lhs ln.rhs] + gStarSize dUnp := rfl
  have hImpSeq : seqSize ctxForms [seqToForm ln.lhs ln.rhs] ≤ 10 * B := by
    have := qSize_seqToForm_le_three ln.lhs ln.rhs; simp only [seqSize, qListSize]; omega
  have hBodySeq : seqSize (ln.lhs ++ ctxForms) ln.rhs ≤ 7 * B := by
    simp only [seqSize, qListSize_append] at hLnB ⊢; omega
  have hBodyB := hBody.2; omega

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

private def gDagLinesToGStar {i : Nat} {Γ Δ : List QForm} (B : Nat) (hB1 : 1 ≤ B)
    (last : GDAGLine) (hLast : last.lhs = Γ ∧ last.rhs = Δ) :
    ∀ (rest : List GDAGLine) (prev : List (List QForm × List QForm)) (ctxForms : List QForm),
      (∀ c ∈ ctxForms, ∀ v, usesVarQ v c = false) →
      (∀ k < prev.length,
        let s := prev.getD k ([], [])
        closeVars (fvarsQ (seqToForm s.1 s.2)) (seqToForm s.1 s.2) ∈ ctxForms) →
      (∀ k < prev.length,
        let s := prev.getD k ([], [])
        lcQ 0 (seqToForm s.1 s.2) = true) →
      (∀ k < prev.length, seqSize (prev.getD k ([], [])).1 (prev.getD k ([], [])).2 ≤ B) →
      qListSize ctxForms + 6 * gDagLinesSize rest + 6 * seqSize last.lhs last.rhs ≤ 6 * B →
      ctxForms.length + rest.length + 1 ≤ B →
      gDagLinesValid (some i) prev (rest ++ [last]) = true →
      { d : GStarProof (i + 1) ctxForms [closeVars (fvarsQ (seqToForm Γ Δ)) (seqToForm Γ Δ)] //
        gStarSize d ≤ (rest.length + 1) * (17100 * (B * (B * B))) }
  | [], prev, ctxForms, hClosed, hmem, hlc, hPrevB, hCtxS, hCtxL, hv => by
      simp only [List.nil_append, gDagLinesValid, Bool.and_eq_true] at hv
      have d := gDagLineToGStar B hB1 prev ctxForms hClosed hmem hlc hPrevB (by omega) (by omega)
        last hv.1 (by omega)
      refine ⟨hLast.1 ▸ hLast.2 ▸ d.1, ?_⟩
      have hcast : ∀ {l₁ l₂ r₁ r₂ : List QForm} (h1 : l₁ = l₂) (h2 : r₁ = r₂)
          (p : GStarProof (i + 1) ctxForms [closeVars (fvarsQ (seqToForm l₁ r₁)) (seqToForm l₁ r₁)]),
          gStarSize (h1 ▸ h2 ▸ p) = gStarSize p := by intro _ _ _ _ h1 h2 _; cases h1; cases h2; rfl
      rw [hcast]
      have := d.2; simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega
  | ln :: rest, prev, ctxForms, hClosed, hmem, hlc, hPrevB, hCtxS, hCtxL, hv => by
      simp only [List.cons_append, gDagLinesValid, Bool.and_eq_true] at hv
      have hLnB : seqSize ln.lhs ln.rhs ≤ B := by simp only [gDagLinesSize] at hCtxS; omega
      have dLn := gDagLineToGStar B hB1 prev ctxForms hClosed hmem hlc hPrevB (by omega) (by omega) ln hv.1 hLnB
      have hlnVal := hv.1
      simp only [GDAGLine.isValid, lineFormulasAllowed, Bool.and_eq_true] at hlnVal
      have hsfPi := isPiQ_seqToForm hlnVal.1.1 hlnVal.1.2
      let cf := closeVars (fvarsQ (seqToForm ln.lhs ln.rhs)) (seqToForm ln.lhs ln.rhs)
      have hcfPi : IsPiQ (i + 1) cf = true := isPiQ_closeVars hsfPi _
      have hsfLc : lcQ 0 (seqToForm ln.lhs ln.rhs) = true :=
        (by simpa only [IsPiQ, Bool.and_eq_true] using hsfPi : _ ∧ _).2
      have hcfSz : qSize cf ≤ 6 * seqSize ln.lhs ln.rhs := qSize_closeVars_seqToForm ln.lhs ln.rhs
      have dRest := gDagLinesToGStar B hB1 last hLast rest (prev ++ [(ln.lhs, ln.rhs)]) (cf :: ctxForms)
        (fun c hc v => by
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact usesVarQ_closeVars_fvars v _
          · exact hClosed c hc' v)
        (fun k hk => by
          rw [getD_append_singleton _ _ _ hk]; split
          · exact List.mem_cons_of_mem _ (hmem k ‹_›)
          · exact List.mem_cons_self)
        (fun k hk => by rw [getD_append_singleton _ _ _ hk]; split <;> [exact hlc k ‹_›; exact hsfLc])
        (fun k hk => by rw [getD_append_singleton _ _ _ hk]; split <;> [exact hPrevB k ‹_›; exact hLnB])
        (by simp only [qListSize, gDagLinesSize] at hCtxS ⊢; omega)
        (by simp only [List.length_cons] at hCtxL ⊢; omega)
        hv.2
      let goalF := closeVars (fvarsQ (seqToForm Γ Δ)) (seqToForm Γ Δ)
      refine ⟨.cut (.neg cf) (by simpa only [isSigmaQ_neg] using hcfPi)
        (.negR cf dRest.1) (.negL cf (.exchangeR (Δ₁ := []) goalF cf (.weakenR goalF dLn.1))), ?_⟩
      simp only [gStarSize, seqSize, qListSize, qSize, List.nil_append, List.length_cons,
        Nat.add_mul, Nat.one_mul]
      have hgoalSz : qSize (closeVars (fvarsQ (seqToForm Γ Δ)) (seqToForm Γ Δ)) ≤ 6 * B := by
        rw [← hLast.1, ← hLast.2]; have := qSize_closeVars_seqToForm last.lhs last.rhs; omega
      have hB2 : B ≤ B * B := Nat.le_mul_of_pos_right B hB1
      have hB3 : B * B ≤ B * (B * B) := Nat.le_mul_of_pos_left (B * B) hB1
      have hdLn := dLn.2; have hdRest := dRest.2
      simp only [Nat.add_mul, Nat.one_mul] at hdRest; dsimp only [goalF]; omega

private def gDagToNextGStarSized {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) :
    { d : GStarProof (i + 1) Γ Δ // gStarSize d ≤ 17300 * (gDagSize π + 1) ^ 4 } := by
  let B := gDagSize π + 1
  have hB1 : 1 ≤ B := by simp only [B]; omega
  let pref := π.lines.dropLast; let last := π.lines.getLast π.nonempty
  have hApp : π.lines = pref ++ [last] := (List.dropLast_append_getLast π.nonempty).symm
  have hLastEq : last.lhs = Γ ∧ last.rhs = Δ := by
    have hlen : 0 < π.lines.length := List.length_pos_of_ne_nil π.nonempty
    have hget : π.lines.getD (π.lines.length - 1) ⟨[], [], .botL⟩ = last := by
      simp only [last, List.getD_eq_getElem?_getD, List.getLast_eq_getElem]
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    simpa only [hget] using π.last_eq
  have hSzSplit : gDagLinesSize pref + seqSize last.lhs last.rhs = gDagSize π := by
    dsimp only [gDagSize]; rw [hApp, gDagLinesSize_append]; simp only [gDagLinesSize, Nat.add_zero]
  have hLenLe : ∀ ls : List GDAGLine, ls.length ≤ gDagLinesSize ls := fun ls => by
    induction ls with
    | nil => exact Nat.le_refl 0
    | cons x xs ih => simp only [List.length_cons, gDagLinesSize, seqSize]; omega
  have hPrefLen : pref.length + 1 ≤ B := by
    have h1 := hLenLe π.lines
    have h2 : π.lines.length = pref.length + 1 := by rw [hApp, List.length_append, List.length_singleton]
    dsimp only [B, gDagSize]; omega
  have hv : gDagLinesValid (some i) [] (pref ++ [last]) = true := hApp ▸ π.valid
  have hClosed := gDagLinesToGStar (i := i) B hB1 last hLastEq pref [] []
    (fun _ hc _ => absurd hc List.not_mem_nil) (fun _ h => absurd h (Nat.not_lt_zero _))
    (fun _ h => absurd h (Nat.not_lt_zero _)) (fun _ h => absurd h (Nat.not_lt_zero _))
    (by simp only [qListSize, B]; omega) (by simp only [List.length_nil]; omega) hv
  have hlastVal : last.isValid (some i) (pref.map (fun l => (l.lhs, l.rhs))) = true := by
    suffices ∀ p l, gDagLinesValid (some i) p (l ++ [last]) = true →
        last.isValid (some i) (p ++ l.map (fun x => (x.lhs, x.rhs))) = true by
      simpa only [List.nil_append] using this [] pref hv
    intro p l; induction l generalizing p with
    | nil =>
        intro h; simp only [List.nil_append, gDagLinesValid, Bool.and_eq_true] at h
        simpa only [List.map_nil, List.append_nil] using h.1
    | cons x xs ih =>
        intro h; simp only [List.cons_append, gDagLinesValid, Bool.and_eq_true] at h
        simpa only [List.map_cons, List.append_assoc, List.singleton_append] using ih _ h.2
  simp only [GDAGLine.isValid, lineFormulasAllowed, Bool.and_eq_true] at hlastVal
  rw [hLastEq.1, hLastEq.2] at hlastVal
  have hsfPi := isPiQ_seqToForm hlastVal.1.1 hlastVal.1.2
  have hsfLc : lcQ 0 (seqToForm Γ Δ) = true := (by simpa only [IsPiQ, Bool.and_eq_true] using hsfPi : _ ∧ _).2
  let goalF := closeVars (fvarsQ (seqToForm Γ Δ)) (seqToForm Γ Δ)
  have hgoalPi : IsPiQ (i + 1) goalF = true := isPiQ_closeVars hsfPi _
  let d1 : GStarProof (i + 1) Γ (.neg goalF :: Δ) := .negR goalF (gStarUnwrapAllL hsfLc _ (gStarUseSeqForm Γ Δ))
  let d2 : GStarProof (i + 1) (.neg goalF :: Γ) Δ :=
    gStarCastR (List.append_nil Δ)
      (gStarWeakenRList Δ (.negL goalF (gStarCastL (List.append_nil Γ) (gStarWeakenLList Γ hClosed.1))))
  refine ⟨.cut (.neg goalF) (by simpa only [isSigmaQ_neg] using hgoalPi) d1 d2, ?_⟩
  have hSeqB : seqSize Γ Δ ≤ B := by rw [← hLastEq.1, ← hLastEq.2]; simp only [B]; omega
  have hΓL : Γ.length ≤ B := Nat.le_trans (list_length_le_qListSize Γ) (by simp only [seqSize] at hSeqB; omega)
  have hΔL : Δ.length ≤ B := Nat.le_trans (list_length_le_qListSize Δ) (by simp only [seqSize] at hSeqB; omega)
  have hsfSz : qSize (seqToForm Γ Δ) ≤ 3 * B := Nat.le_trans (qSize_seqToForm_le_three Γ Δ) (by omega)
  have hfvL : (fvarsQ (seqToForm Γ Δ)).length ≤ 3 * B := Nat.le_trans (fvarsQ_length_le _) hsfSz
  have hgoalSz : qSize goalF ≤ 6 * B := Nat.le_trans (qSize_closeVars_seqToForm Γ Δ) (by omega)
  have hB2 : B ≤ B * B := Nat.le_mul_of_pos_right B hB1
  have h1Sz : gStarSize d1 ≤ 80 * (B * B) := by
    have hL := Nat.le_trans (gStarConjRList_ax_size (i := i + 1) (Γ := Γ) (Δ := Δ) Γ (fun _ hf => hf))
      (mul_sq_bound (c := 2) (d := 8) (x := B) (by omega) (by simp only [seqSize] at hSeqB ⊢; omega))
    have hR := Nat.le_trans (gStarDisjLList_ax_size (i := i + 1) (Γ := Γ) (Δ := Δ) Δ (fun _ hf => hf))
      (mul_sq_bound (c := 2) (d := 8) (x := B) (by omega) (by simp only [seqSize] at hSeqB ⊢; omega))
    have hu := gStarUnwrapAllL_size (i := i) hsfLc (fvarsQ (seqToForm Γ Δ)) (gStarUseSeqForm (i := i) Γ Δ)
    have hMul2 := mul_sq_bound (c := 3) (d := 8) (x := B) hfvL (by omega :
      qSize (seqToForm Γ Δ) + (fvarsQ (seqToForm Γ Δ)).length + seqSize Γ Δ + 1 ≤ 8 * B)
    have hRoot1 : seqSize Γ (.neg goalF :: Δ) ≤ 8 * B := by
      simp only [seqSize, qListSize, qSize] at hSeqB ⊢; omega
    have hUse : gStarSize (gStarUseSeqForm (i := i) Γ Δ) ≤ 36 * (B * B) := by
      have hR2 : seqSize (seqToForm Γ Δ :: Γ) Δ ≤ 4 * B := by
        simp only [seqSize, qListSize] at hSeqB ⊢; omega
      dsimp only [gStarUseSeqForm, seqToForm] at hR2 ⊢; simp only [gStarSize]; omega
    exact Nat.le_trans (Nat.add_le_add hRoot1 (Nat.le_trans hu (Nat.add_le_add hUse hMul2))) (by omega)
  have h2Sz : gStarSize d2 ≤ gStarSize hClosed.1 + 30 * (B * B) := by
    simp only [d2, gStarSize_castR]
    have hwR := gStarWeakenRList_size Δ
      (.negL goalF (gStarCastL (List.append_nil Γ) (gStarWeakenLList Γ hClosed.1)))
    simp only [gStarSize, gStarSize_castL] at hwR
    have hwL := gStarWeakenLList_size Γ hClosed.1
    have hMulR := mul_sq_bound (c := 1) (d := 10) (x := B) (by omega : Δ.length ≤ 1 * B)
      (by simp only [seqSize, qListSize, qSize] at hSeqB ⊢; omega :
        qListSize Δ + seqSize (.neg goalF :: Γ) [] ≤ 10 * B)
    have hMulL := mul_sq_bound (c := 1) (d := 10) (x := B) (by omega : Γ.length ≤ 1 * B)
      (by simp only [seqSize, qListSize] at hSeqB ⊢; omega :
        qListSize Γ + seqSize [] [goalF] ≤ 10 * B)
    dsimp only [goalF] at hwL hMulL
    have hNeg : seqSize (.neg goalF :: Γ) [] ≤ 9 * B := by simp only [seqSize, qListSize, qSize] at hSeqB ⊢; omega
    omega
  have hClosedSz : gStarSize hClosed.1 ≤ 17100 * (B * (B * (B * B))) :=
    Nat.le_trans hClosed.2 (Nat.le_trans (Nat.mul_le_mul_right _ hPrefLen)
      (by rw [← Nat.mul_assoc, Nat.mul_comm B 17100, Nat.mul_assoc]))
  have hPow : (gDagSize π + 1) ^ 4 = B * (B * (B * B)) := by
    dsimp only [B]; simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
  have hB3 := Nat.le_mul_of_pos_left (B * B) hB1; have hB4 := Nat.le_mul_of_pos_left (B * (B * B)) hB1
  rw [hPow]; simp only [gStarSize]; omega

/-- Simulate any DAG `G_i` proof `π : GDAGProof i Γ Δ` as a tree-like `G_{i+1}^*` proof. -/
def gDagToNextGStar {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) : GStarProof (i + 1) Γ Δ :=
  (gDagToNextGStarSized π).1

/-- **Polynomial Hierarchy Simulation (`G_i ≤_p G_{i+1}^*`, `[propext, Quot.sound]`):**
`gDagToNextGStar π` has tree-like size `≤ 17300 * (gDagSize π + 1) ^ 4`. -/
theorem gDag_to_next_gStar_size {i : Nat} {Γ Δ : List QForm} (π : GDAGProof i Γ Δ) :
    gStarSize (gDagToNextGStar π) ≤ 17300 * (gDagSize π + 1) ^ 4 := (gDagToNextGStarSized π).2

end PNP.QuantifiedFregeG
