import PNP.BussS12WitnessingCore

/-!
# Gentzen–Buss Free-Cut Elimination Core: First-Order `S¹₂` Syntax, Calculi, and Classical Mix

This core module formalizes the syntax, de Bruijn substitution algebra, unrestricted classical
bounded (`FullS12Proof`) and first-order unbounded (`FOS12Proof`) sequent calculi, and
constructive Gentzen–Buss free-cut elimination for classical `S¹₂`. The companion module
`PNP.S12FreeCutElimination` builds on this core to prove intuitionistic `IS¹₂` free-cut
elimination, Parikh's (1971) Bounding Theorem, and unrestricted Buss (1986) `Σ₁ᵇ` witnessing,
`BinaryMachine` `FP`, and circuit-refuter extraction corollaries.

## Architecture

1. **Section 1 — De Bruijn Algebra, First-Order Formulas (`FOForm`), and Formula Rank:**
   - Proves renaming and simultaneous substitution coherence for `PV1Term false`, `BussForm`, and
     the first-order extension `FOForm` (extending `BussForm` with unbounded quantifiers `exU`
     and `allU`).
   - Defines logical complexity ranks (`bussFormRank`, `foFormRank`), boundedness and `Σ₁ᵇ`
     classifications (`IsBounded`, `IsFOSigma0b`, `IsFOSigma1b`, `IsParikhRight`), and proves
     substitution closure of `PV1EqAx` and `BussBasicAx`.
2. **Section 2 — Unrestricted Classical Calculi (`FullS12Proof`, `FOS12Proof`) and Bounded
   Derivations:**
   - Defines `BasicAxSpec` (any substitution-closed sharply bounded axiom family), the
     unrestricted bounded calculus `FullS12ProofAx` (`FullS12Proof := FullS12ProofAx BussBasicAx`),
     and the unrestricted first-order calculus `FOS12Proof Ax`.
   - Proves `s12_to_fullS12`, derives general equality substitution (`fullS12_eqSubst_any`) for
     arbitrary `BussForm`s without any `IsSigma1b` restriction, embeds `FullS12ProofAx` into
     `FOS12Proof Ax` (`fullS12_to_foS12`), and introduces the rank- and height-bounded calculus
     `BoundedFOS12Proof` separating anchored (`Σ₁ᵇ`) cuts from free cuts.
3. **Section 3 — Classical Gentzen–Buss Free-Cut Elimination (`FullS12Proof` & `FOS12Proof`):**
   - Proves height- and rank-preserving simultaneous substitution (`BoundedFOS12Proof.subst`) and
     variable renaming (`BoundedFOS12Proof.rename`), the classical Gentzen–Buss multicut / mix
     lemma (`boundedFOS12_mix`), cut-rank reduction (`boundedFOS12_reduce_rank`), full first-order
     free-cut elimination (`foS12_free_cut_elimination`), and extraction into `S12Proof`
     (`foS12_free_cut_elimination_to_s12` and
     `fullS12_free_cut_elimination : AllSigma1b Γ → AllSigma1b Δ → FullS12Proof Γ Δ → S12Proof Γ Δ`).

## Scope Notes

- All free-cut elimination results for `FullS12Proof` and `FOS12Proof BussBasicAx` use the exact
  `BussBasicAx` axiom family from `PNP.BussS12WitnessingCore` with no additional axioms.
- Every proof in this module is constructive over `[propext, Quot.sound]` without `Classical.choice`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12FreeCutElimination

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing

/-! ## Section 1: De Bruijn Algebra, First-Order Formulas (`FOForm`), and Formula Rank -/

/-- Renaming a `PV1Term` by the identity function leaves the term unchanged. -/
theorem pv1Term_rename_id {b : Bool} {ctx : Nat} :
    ∀ t : PV1Term b ctx, t.rename id = t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename]
      congr 1; funext j; exact pv1Term_rename_id (args j)

/-- Composition of two variable renamings on a `PV1Term`. -/
theorem pv1Term_rename_comp {b : Bool} {c₁ c₂ c₃ : Nat}
    (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    ∀ t : PV1Term b c₁, (t.rename r₁).rename r₂ = t.rename (fun i => r₂ (r₁ i))
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename]
      congr 1; funext j; exact pv1Term_rename_comp r₁ r₂ (args j)

/-- Substituting every variable by itself leaves a `PV1Term` unchanged. -/
theorem pv1Term_subst_var {b : Bool} {ctx : Nat} :
    ∀ t : PV1Term b ctx, t.subst PV1Term.var = t
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst]
      congr 1; funext j; exact pv1Term_subst_var (args j)

/-- Substitution by variable renaming equals renaming on a `PV1Term`. -/
theorem pv1Term_subst_of_rename {b : Bool} {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ t : PV1Term b c₁, t.subst (fun i => .var (r i)) = t.rename r
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst, PV1Term.rename]
      congr 1; funext j; exact pv1Term_subst_of_rename r (args j)

/-- Composing a renaming followed by a substitution on a `PV1Term`. -/
theorem pv1Term_subst_rename {b : Bool} {c₁ c₂ c₃ : Nat}
    (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term b c₃) :
    ∀ t : PV1Term b c₁, (t.rename r).subst σ = t.subst (fun i => σ (r i))
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.rename, PV1Term.subst]
      congr 1; funext j; exact pv1Term_subst_rename r σ (args j)

/-- Composing a substitution followed by a renaming on a `PV1Term`. -/
theorem pv1Term_rename_subst {b : Bool} {c₁ c₂ c₃ : Nat}
    (σ : Fin c₁ → PV1Term b c₂) (r : Fin c₂ → Fin c₃) :
    ∀ t : PV1Term b c₁, (t.subst σ).rename r = t.subst (fun i => (σ i).rename r)
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst, PV1Term.rename]
      congr 1; funext j; exact pv1Term_rename_subst σ r (args j)

/-- Composition of two simultaneous substitutions on a `PV1Term`. -/
theorem pv1Term_subst_comp {b : Bool} {c₁ c₂ c₃ : Nat}
    (σ₁ : Fin c₁ → PV1Term b c₂) (σ₂ : Fin c₂ → PV1Term b c₃) :
    ∀ t : PV1Term b c₁, (t.subst σ₁).subst σ₂ = t.subst (fun i => (σ₁ i).subst σ₂)
  | .var _ => rfl
  | .app f args => by
      simp only [PV1Term.subst]
      congr 1; funext j; exact pv1Term_subst_comp σ₁ σ₂ (args j)

/-- Shifting a `PV1Term` by `Fin.succ` and immediately substituting variable `0` recovers `t`. -/
theorem pv1Term_substOne_rename_succ {b : Bool} {ctx : Nat}
    (u t : PV1Term b ctx) : (t.rename Fin.succ).subst (substOne u) = t := by
  rw [pv1Term_subst_rename]
  exact pv1Term_subst_var t

/-- Commuting `Fin.succ` renaming with `liftSubst σ` on a `PV1Term`. -/
theorem pv1Term_subst_liftSubst_rename_succ {b : Bool} {c₁ c₂ : Nat}
    (σ : Fin c₁ → PV1Term b c₂) (t : PV1Term b c₁) :
    (t.rename Fin.succ).subst (liftSubst σ) = (t.subst σ).rename Fin.succ := by
  rw [pv1Term_subst_rename, pv1Term_rename_subst]
  rfl

private theorem liftRen_comp {c₁ c₂ c₃ : Nat} (r₁ : Fin c₁ → Fin c₂) (r₂ : Fin c₂ → Fin c₃) :
    (fun i => liftRen r₂ (liftRen r₁ i)) = liftRen (fun i => r₂ (r₁ i)) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem liftSubst_of_rename {b : Bool} {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    liftSubst (b := b) (fun i => .var (r i)) = (fun i => .var (liftRen r i)) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem liftSubst_comp {b : Bool} {c₁ c₂ c₃ : Nat}
    (σ₁ : Fin c₁ → PV1Term b c₂) (σ₂ : Fin c₂ → PV1Term b c₃) :
    (fun i => (liftSubst σ₁ i).subst (liftSubst σ₂)) =
      liftSubst (fun i => (σ₁ i).subst σ₂) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact pv1Term_subst_liftSubst_rename_succ σ₂ (σ₁ j)

private theorem liftSubst_substOne {b : Bool} {c₁ c₂ : Nat}
    (σ : Fin c₁ → PV1Term b c₂) (u : PV1Term b c₁) :
    (fun i => (substOne u i).subst σ) =
      (fun i => (liftSubst σ i).subst (substOne (u.subst σ))) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => exact (pv1Term_substOne_rename_succ (u.subst σ) (σ j)).symm

private theorem liftSubst_substZeroInPlace {b : Bool} {c₁ c₂ : Nat}
    (σ : Fin c₁ → PV1Term b c₂) (u : PV1Term b (c₁ + 1)) :
    (fun i => (substZeroInPlace u i).subst (liftSubst σ)) =
      (fun i => (liftSubst σ i).subst (substZeroInPlace (u.subst (liftSubst σ)))) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j =>
      change (σ j).rename Fin.succ = ((σ j).rename Fin.succ).subst _
      rw [pv1Term_subst_rename]
      exact (pv1Term_subst_of_rename Fin.succ (σ j)).symm

private theorem liftSubst_rename_comp {b : Bool} {c₁ c₂ c₃ : Nat}
    (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term b c₃) :
    (fun i => liftSubst σ (liftRen r i)) = liftSubst (fun i => σ (r i)) := by
  funext i; cases i using Fin.cases <;> rfl

private theorem liftSubst_var {b : Bool} {ctx : Nat} :
    liftSubst (b := b) (PV1Term.var : Fin ctx → PV1Term b ctx) = PV1Term.var := by
  funext i; cases i using Fin.cases <;> rfl

/-- Substituting into `zeroTerm` leaves it unchanged. -/
theorem zeroTerm_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂) :
    (zeroTerm (b := b)).subst σ = zeroTerm := by
  simp only [zeroTerm, PV1Term.subst]; congr 1; funext i; exact Fin.elim0 i

private theorem oneTerm_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂) :
    (oneTerm (b := b)).subst σ = oneTerm := by
  simp only [oneTerm, PV1Term.subst, zeroTerm_subst]

private theorem s0Term_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (t : PV1Term b c₁) : (s0Term t).subst σ = s0Term (t.subst σ) := rfl

private theorem s1Term_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (t : PV1Term b c₁) : (s1Term t).subst σ = s1Term (t.subst σ) := rfl

/-- Simultaneous substitution distributes through `halfTerm`. -/
theorem halfTerm_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (t : PV1Term b c₁) : (halfTerm t).subst σ = halfTerm (t.subst σ) := rfl

private theorem vec2_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (t₁ t₂ : PV1Term b c₁) :
    (fun j => (vec2 t₁ t₂ j).subst σ) = vec2 (t₁.subst σ) (t₂.subst σ) := by
  funext j; cases j using Fin.cases with
  | zero => rfl
  | succ j' =>
      have hj : j' = 0 := Subsingleton.elim j' 0
      subst hj; rfl

private theorem vec3_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (t₁ t₂ t₃ : PV1Term b c₁) :
    (fun j => (vec3 t₁ t₂ t₃ j).subst σ) = vec3 (t₁.subst σ) (t₂.subst σ) (t₃.subst σ) := by
  funext j; cases j using Fin.cases with
  | zero => rfl
  | succ j' =>
      cases j' using Fin.cases with
      | zero => rfl
      | succ j'' =>
          have hj : j'' = 0 := Subsingleton.elim j'' 0
          subst hj; rfl

private theorem finCases_subst {b : Bool} {k c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (x : PV1Term b c₁) (ys : Fin k → PV1Term b c₁) :
    (fun j : Fin (k + 1) => ((Fin.cases x ys : Fin (k + 1) → PV1Term b c₁) j).subst σ) =
      (fun j : Fin (k + 1) =>
        (Fin.cases (x.subst σ) (fun i => (ys i).subst σ) : Fin (k + 1) → PV1Term b c₂) j) := by
  funext j
  cases j using Fin.cases with
  | zero => rfl
  | succ i => rfl

private theorem condTerm_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (c t e : PV1Term b c₁) :
    (condTerm c t e).subst σ = condTerm (c.subst σ) (t.subst σ) (e.subst σ) := by
  simp only [condTerm, PV1Term.subst, vec3_subst]

private theorem minTerm_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (t₁ t₂ : PV1Term b c₁) :
    (minTerm t₁ t₂).subst σ = minTerm (t₁.subst σ) (t₂.subst σ) := by
  simp only [minTerm, condTerm_subst, PV1Term.subst, vec2_subst]

private theorem onesLenTerm_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    (t : PV1Term b c₁) : (onesLenTerm t).subst σ = onesLenTerm (t.subst σ) := rfl

/-- `PV1EqAx` is closed under arbitrary simultaneous term substitution. -/
theorem pv1EqAx_subst {b : Bool} {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term b c₂)
    {φ : PV1QFFormula b c₁} (h : PV1EqAx b c₁ φ) : PV1EqAx b c₂ (φ.subst σ) := by
  cases h with
  | zeroAx args =>
      simpa only [PV1QFFormula.subst, PV1Term.subst, zeroTerm_subst] using
        PV1EqAx.zeroAx (fun j => (args j).subst σ)
  | projAx i args =>
      simpa only [PV1QFFormula.subst, PV1Term.subst] using
        PV1EqAx.projAx i (fun j => (args j).subst σ)
  | halfS0 t => exact .halfS0 (t.subst σ)
  | halfS1 t => exact .halfS1 (t.subst σ)
  | condZero t e =>
      simpa only [PV1QFFormula.subst, condTerm_subst, zeroTerm_subst] using
        PV1EqAx.condZero (t.subst σ) (e.subst σ)
  | condNz c t e =>
      simpa only [PV1QFFormula.subst, condTerm_subst, zeroTerm_subst] using
        PV1EqAx.condNz (c.subst σ) (t.subst σ) (e.subst σ)
  | eqBTrue t₁ t₂ =>
      simpa only [PV1QFFormula.subst, PV1Term.subst, vec2_subst, oneTerm_subst] using
        PV1EqAx.eqBTrue (t₁.subst σ) (t₂.subst σ)
  | eqBFalse t₁ t₂ =>
      simpa only [PV1QFFormula.subst, PV1Term.subst, vec2_subst, zeroTerm_subst] using
        PV1EqAx.eqBFalse (t₁.subst σ) (t₂.subst σ)
  | leBTrue t₁ t₂ =>
      simpa only [PV1QFFormula.subst, PV1Term.subst, vec2_subst, oneTerm_subst] using
        PV1EqAx.leBTrue (t₁.subst σ) (t₂.subst σ)
  | leBFalse t₁ t₂ =>
      simpa only [PV1QFFormula.subst, PV1Term.subst, vec2_subst, zeroTerm_subst] using
        PV1EqAx.leBFalse (t₁.subst σ) (t₂.subst σ)
  | compAx g hs args =>
      simpa only [PV1QFFormula.subst, PV1Term.subst] using
        PV1EqAx.compAx g hs (fun j => (args j).subst σ)
  | lrnBase base step0 step1 bound ys =>
      simpa only [PV1QFFormula.subst, PV1Term.subst, finCases_subst, zeroTerm_subst] using
        PV1EqAx.lrnBase base step0 step1 bound (fun j => (ys j).subst σ)
  | lrnStepEven base step0 step1 bound x ys =>
      simpa only [PV1QFFormula.subst, PV1Term.subst, finCases_subst, minTerm_subst,
        zeroTerm_subst, s0Term_subst, halfTerm_subst] using
        PV1EqAx.lrnStepEven base step0 step1 bound (x.subst σ) (fun j => (ys j).subst σ)
  | lrnStepOdd base step0 step1 bound x ys =>
      simpa only [PV1QFFormula.subst, PV1Term.subst, finCases_subst, minTerm_subst,
        zeroTerm_subst, s0Term_subst, halfTerm_subst] using
        PV1EqAx.lrnStepOdd base step0 step1 bound (x.subst σ) (fun j => (ys j).subst σ)
  | oracleFDom hb a x =>
      simpa only [inLargeDom, PV1QFFormula.subst, PV1Term.subst, halfTerm_subst,
        onesLenTerm_subst, vec2_subst] using
        PV1EqAx.oracleFDom hb (a.subst σ) (x.subst σ)
  | oracleGDom hb a y =>
      simpa only [inSmallDom, PV1QFFormula.subst, PV1Term.subst,
        onesLenTerm_subst, vec2_subst] using
        PV1EqAx.oracleGDom hb (a.subst σ) (y.subst σ)

/-- `BussBasicAx` is closed under arbitrary simultaneous term substitution. -/
theorem bussBasicAx_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    {φ : BussForm c₁} (h : BussBasicAx c₁ φ) : BussBasicAx c₂ (φ.subst σ) := by
  cases h with
  | pv1Eq hq =>
      rw [← ofPV1QF_subst]
      exact .pv1Eq (pv1EqAx_subst σ hq)
  | leZero t =>
      simpa only [BussForm.subst, zeroTerm_subst] using BussBasicAx.leZero (t.subst σ)
  | leRefl t => exact .leRefl (t.subst σ)
  | leTrans t₁ t₂ t₃ => exact .leTrans (t₁.subst σ) (t₂.subst σ) (t₃.subst σ)
  | leAntisym t₁ t₂ => exact .leAntisym (t₁.subst σ) (t₂.subst σ)
  | leTotal t₁ t₂ => exact .leTotal (t₁.subst σ) (t₂.subst σ)
  | eqDec t₁ t₂ => exact .eqDec (t₁.subst σ) (t₂.subst σ)
  | leDec t₁ t₂ => exact .leDec (t₁.subst σ) (t₂.subst σ)
  | halfLe t => exact .halfLe (t.subst σ)
  | leS0 t => exact .leS0 (t.subst σ)
  | s0LeS1 t => exact .s0LeS1 (t.subst σ)
  | bitLenLeSelf t =>
      simpa only [BussForm.subst, bitLenTerm_subst] using BussBasicAx.bitLenLeSelf (t.subst σ)
  | bitLenZero =>
      simpa only [BussForm.subst, bitLenTerm_subst, zeroTerm_subst] using BussBasicAx.bitLenZero
  | bitLenMono t₁ t₂ =>
      simpa only [BussForm.subst, bitLenTerm_subst] using
        BussBasicAx.bitLenMono (t₁.subst σ) (t₂.subst σ)
  | binaryCases t =>
      simpa only [BussForm.subst, zeroTerm_subst, s0Term_subst, s1Term_subst, halfTerm_subst] using
        BussBasicAx.binaryCases (t.subst σ)

/-! ### De Bruijn Coherence for `BussForm` -/

/-- Substituting every variable by itself leaves a `BussForm` unchanged. -/
theorem bussForm_subst_var {ctx : Nat} : ∀ φ : BussForm ctx, φ.subst PV1Term.var = φ
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp only [BussForm.subst, pv1Term_subst_var]
  | .le t₁ t₂ => by simp only [BussForm.subst, pv1Term_subst_var]
  | .neg φ => congrArg BussForm.neg (bussForm_subst_var φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_var φ) (bussForm_subst_var ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_var φ) (bussForm_subst_var ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_var φ) (bussForm_subst_var ψ)
  | .exB t φ => by simp only [BussForm.subst, pv1Term_subst_var, liftSubst_var, bussForm_subst_var]
  | .allB t φ => by simp only [BussForm.subst, pv1Term_subst_var, liftSubst_var, bussForm_subst_var]
  | .exSharp t φ => by simp only [BussForm.subst, pv1Term_subst_var, liftSubst_var, bussForm_subst_var]
  | .allSharp t φ => by simp only [BussForm.subst, pv1Term_subst_var, liftSubst_var, bussForm_subst_var]

/-- Substitution by variable renaming equals `BussForm.rename`. -/
theorem bussForm_subst_of_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ φ : BussForm c₁, φ.subst (fun i => .var (r i)) = φ.rename r
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp only [BussForm.subst, BussForm.rename, pv1Term_subst_of_rename]
  | .le t₁ t₂ => by simp only [BussForm.subst, BussForm.rename, pv1Term_subst_of_rename]
  | .neg φ => congrArg BussForm.neg (bussForm_subst_of_rename r φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_of_rename r φ) (bussForm_subst_of_rename r ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_of_rename r φ) (bussForm_subst_of_rename r ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_of_rename r φ) (bussForm_subst_of_rename r ψ)
  | .exB t φ => by
      simp only [BussForm.subst, BussForm.rename, pv1Term_subst_of_rename, liftSubst_of_rename,
        bussForm_subst_of_rename]
  | .allB t φ => by
      simp only [BussForm.subst, BussForm.rename, pv1Term_subst_of_rename, liftSubst_of_rename,
        bussForm_subst_of_rename]
  | .exSharp t φ => by
      simp only [BussForm.subst, BussForm.rename, pv1Term_subst_of_rename, liftSubst_of_rename,
        bussForm_subst_of_rename]
  | .allSharp t φ => by
      simp only [BussForm.subst, BussForm.rename, pv1Term_subst_of_rename, liftSubst_of_rename,
        bussForm_subst_of_rename]

/-- Composition of a renaming followed by a substitution on a `BussForm`. -/
theorem bussForm_subst_rename {c₁ c₂ c₃ : Nat}
    (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term false c₃) :
    ∀ φ : BussForm c₁, (φ.rename r).subst σ = φ.subst (fun i => σ (r i))
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp only [BussForm.rename, BussForm.subst, pv1Term_subst_rename]
  | .le t₁ t₂ => by simp only [BussForm.rename, BussForm.subst, pv1Term_subst_rename]
  | .neg φ => congrArg BussForm.neg (bussForm_subst_rename r σ φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_rename r σ φ) (bussForm_subst_rename r σ ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_rename r σ φ) (bussForm_subst_rename r σ ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_rename r σ φ) (bussForm_subst_rename r σ ψ)
  | .exB t φ => by
      simp only [BussForm.rename, BussForm.subst, pv1Term_subst_rename, bussForm_subst_rename,
        liftSubst_rename_comp]
  | .allB t φ => by
      simp only [BussForm.rename, BussForm.subst, pv1Term_subst_rename, bussForm_subst_rename,
        liftSubst_rename_comp]
  | .exSharp t φ => by
      simp only [BussForm.rename, BussForm.subst, pv1Term_subst_rename, bussForm_subst_rename,
        liftSubst_rename_comp]
  | .allSharp t φ => by
      simp only [BussForm.rename, BussForm.subst, pv1Term_subst_rename, bussForm_subst_rename,
        liftSubst_rename_comp]

/-- Composition of two simultaneous substitutions on a `BussForm`. -/
theorem bussForm_subst_comp {c₁ c₂ c₃ : Nat}
    (σ₁ : Fin c₁ → PV1Term false c₂) (σ₂ : Fin c₂ → PV1Term false c₃) :
    ∀ φ : BussForm c₁, (φ.subst σ₁).subst σ₂ = φ.subst (fun i => (σ₁ i).subst σ₂)
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp only [BussForm.subst, pv1Term_subst_comp]
  | .le t₁ t₂ => by simp only [BussForm.subst, pv1Term_subst_comp]
  | .neg φ => congrArg BussForm.neg (bussForm_subst_comp σ₁ σ₂ φ)
  | .conj φ ψ => congrArg₂ BussForm.conj (bussForm_subst_comp σ₁ σ₂ φ) (bussForm_subst_comp σ₁ σ₂ ψ)
  | .disj φ ψ => congrArg₂ BussForm.disj (bussForm_subst_comp σ₁ σ₂ φ) (bussForm_subst_comp σ₁ σ₂ ψ)
  | .impl φ ψ => congrArg₂ BussForm.impl (bussForm_subst_comp σ₁ σ₂ φ) (bussForm_subst_comp σ₁ σ₂ ψ)
  | .exB t φ => by
      simp only [BussForm.subst, pv1Term_subst_comp, bussForm_subst_comp, liftSubst_comp]
  | .allB t φ => by
      simp only [BussForm.subst, pv1Term_subst_comp, bussForm_subst_comp, liftSubst_comp]
  | .exSharp t φ => by
      simp only [BussForm.subst, pv1Term_subst_comp, bussForm_subst_comp, liftSubst_comp]
  | .allSharp t φ => by
      simp only [BussForm.subst, pv1Term_subst_comp, bussForm_subst_comp, liftSubst_comp]

/-- Shifting a `BussForm` by `Fin.succ` and substituting variable `0` by `u` recovers `φ`. -/
theorem bussForm_substOne_rename_succ {ctx : Nat} (u : PV1Term false ctx) (φ : BussForm ctx) :
    (φ.rename Fin.succ).subst (substOne u) = φ := by
  rw [bussForm_subst_rename]
  exact bussForm_subst_var φ

/-- Commuting `Fin.succ` renaming with `liftSubst σ` on a `BussForm`. -/
theorem bussForm_subst_liftSubst_rename_succ {c₁ c₂ : Nat}
    (σ : Fin c₁ → PV1Term false c₂) (φ : BussForm c₁) :
    (φ.rename Fin.succ).subst (liftSubst σ) = (φ.subst σ).rename Fin.succ := by
  rw [bussForm_subst_rename, ← bussForm_subst_of_rename, bussForm_subst_comp]
  congr 1; funext i; exact (pv1Term_subst_of_rename Fin.succ (σ i)).symm

/-- Commuting `substOne` with an outer substitution `σ` on a `BussForm`. -/
theorem bussForm_subst_substOne {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (u : PV1Term false c₁) (φ : BussForm (c₁ + 1)) :
    (φ.subst (substOne u)).subst σ = (φ.subst (liftSubst σ)).subst (substOne (u.subst σ)) := by
  rw [bussForm_subst_comp, bussForm_subst_comp, liftSubst_substOne]

/-- Commuting `substZeroInPlace` with `liftSubst σ` on a `BussForm`. -/
theorem bussForm_subst_substZeroInPlace {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (u : PV1Term false (c₁ + 1)) (φ : BussForm (c₁ + 1)) :
    (φ.subst (substZeroInPlace u)).subst (liftSubst σ) =
      (φ.subst (liftSubst σ)).subst (substZeroInPlace (u.subst (liftSubst σ))) := by
  rw [bussForm_subst_comp, bussForm_subst_comp, liftSubst_substZeroInPlace]

/-- Logical complexity rank of a `BussForm` (atomic formulas have rank `0`; each propositional
connective or bounded quantifier strictly increases rank). -/
def bussFormRank : ∀ {ctx : Nat}, BussForm ctx → Nat
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => 0
  | _, .neg φ => bussFormRank φ + 1
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => max (bussFormRank φ) (bussFormRank ψ) + 1
  | _, .exB _ φ | _, .allB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => bussFormRank φ + 1

/-- `bussFormRank` is invariant under simultaneous term substitution. -/
@[simp] theorem bussFormRank_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (φ : BussForm c₁), bussFormRank (φ.subst σ) = bussFormRank φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, σ, .neg φ => congrArg Nat.succ (bussFormRank_subst σ φ)
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ | _, _, σ, .impl φ ψ =>
      congrArg Nat.succ (congrArg₂ max (bussFormRank_subst σ φ) (bussFormRank_subst σ ψ))
  | _, _, σ, .exB _ φ | _, _, σ, .allB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ =>
      congrArg Nat.succ (bussFormRank_subst (liftSubst σ) φ)

/-- `bussFormRank` is invariant under variable renaming. -/
@[simp] theorem bussFormRank_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : BussForm c₁) :
    bussFormRank (φ.rename r) = bussFormRank φ := by
  rw [← bussForm_subst_of_rename, bussFormRank_subst]

/-! ### First-Order Extension `FOForm` (Unbounded & Bounded Quantifiers over `PV₁` Terms) -/

/-- Full first-order arithmetic formulas over pure Cobham `PV₁` terms, extending `BussForm` with
unbounded existential (`exU`) and unbounded universal (`allU`) quantifiers. -/
inductive FOForm : Nat → Type
  | bot {ctx : Nat} : FOForm ctx
  | top {ctx : Nat} : FOForm ctx
  | eq {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : FOForm ctx
  | le {ctx : Nat} (t₁ t₂ : PV1Term false ctx) : FOForm ctx
  | neg {ctx : Nat} (φ : FOForm ctx) : FOForm ctx
  | conj {ctx : Nat} (φ ψ : FOForm ctx) : FOForm ctx
  | disj {ctx : Nat} (φ ψ : FOForm ctx) : FOForm ctx
  | impl {ctx : Nat} (φ ψ : FOForm ctx) : FOForm ctx
  | exB {ctx : Nat} (t : PV1Term false ctx) (φ : FOForm (ctx + 1)) : FOForm ctx
  | allB {ctx : Nat} (t : PV1Term false ctx) (φ : FOForm (ctx + 1)) : FOForm ctx
  | exSharp {ctx : Nat} (t : PV1Term false ctx) (φ : FOForm (ctx + 1)) : FOForm ctx
  | allSharp {ctx : Nat} (t : PV1Term false ctx) (φ : FOForm (ctx + 1)) : FOForm ctx
  | exU {ctx : Nat} (φ : FOForm (ctx + 1)) : FOForm ctx
  | allU {ctx : Nat} (φ : FOForm (ctx + 1)) : FOForm ctx

/-- Embed a bounded `BussForm ctx` faithfully into `FOForm ctx`. -/
def ofBussForm : ∀ {ctx : Nat}, BussForm ctx → FOForm ctx
  | _, .bot => .bot
  | _, .top => .top
  | _, .eq t₁ t₂ => .eq t₁ t₂
  | _, .le t₁ t₂ => .le t₁ t₂
  | _, .neg φ => .neg (ofBussForm φ)
  | _, .conj φ ψ => .conj (ofBussForm φ) (ofBussForm ψ)
  | _, .disj φ ψ => .disj (ofBussForm φ) (ofBussForm ψ)
  | _, .impl φ ψ => .impl (ofBussForm φ) (ofBussForm ψ)
  | _, .exB t φ => .exB t (ofBussForm φ)
  | _, .allB t φ => .allB t (ofBussForm φ)
  | _, .exSharp t φ => .exSharp t (ofBussForm φ)
  | _, .allSharp t φ => .allSharp t (ofBussForm φ)

/-- Project an `FOForm ctx` back to `BussForm ctx` (exact left inverse on bounded formulas;
unbounded quantifiers map to `.bot`). -/
def toBussForm : ∀ {ctx : Nat}, FOForm ctx → BussForm ctx
  | _, .bot => .bot
  | _, .top => .top
  | _, .eq t₁ t₂ => .eq t₁ t₂
  | _, .le t₁ t₂ => .le t₁ t₂
  | _, .neg φ => .neg (toBussForm φ)
  | _, .conj φ ψ => .conj (toBussForm φ) (toBussForm ψ)
  | _, .disj φ ψ => .disj (toBussForm φ) (toBussForm ψ)
  | _, .impl φ ψ => .impl (toBussForm φ) (toBussForm ψ)
  | _, .exB t φ => .exB t (toBussForm φ)
  | _, .allB t φ => .allB t (toBussForm φ)
  | _, .exSharp t φ => .exSharp t (toBussForm φ)
  | _, .allSharp t φ => .allSharp t (toBussForm φ)
  | _, .exU _ | _, .allU _ => .bot

/-- Rename free variables in an `FOForm`. -/
def FOForm.rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) : FOForm c₁ → FOForm c₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.rename r) (t₂.rename r)
  | .le t₁ t₂ => .le (t₁.rename r) (t₂.rename r)
  | .neg φ => .neg (φ.rename r)
  | .conj φ ψ => .conj (φ.rename r) (ψ.rename r)
  | .disj φ ψ => .disj (φ.rename r) (ψ.rename r)
  | .impl φ ψ => .impl (φ.rename r) (ψ.rename r)
  | .exB t φ => .exB (t.rename r) (φ.rename (liftRen r))
  | .allB t φ => .allB (t.rename r) (φ.rename (liftRen r))
  | .exSharp t φ => .exSharp (t.rename r) (φ.rename (liftRen r))
  | .allSharp t φ => .allSharp (t.rename r) (φ.rename (liftRen r))
  | .exU φ => .exU (φ.rename (liftRen r))
  | .allU φ => .allU (φ.rename (liftRen r))

/-- Simultaneous term substitution on an `FOForm`. -/
def FOForm.subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) : FOForm c₁ → FOForm c₂
  | .bot => .bot
  | .top => .top
  | .eq t₁ t₂ => .eq (t₁.subst σ) (t₂.subst σ)
  | .le t₁ t₂ => .le (t₁.subst σ) (t₂.subst σ)
  | .neg φ => .neg (φ.subst σ)
  | .conj φ ψ => .conj (φ.subst σ) (ψ.subst σ)
  | .disj φ ψ => .disj (φ.subst σ) (ψ.subst σ)
  | .impl φ ψ => .impl (φ.subst σ) (ψ.subst σ)
  | .exB t φ => .exB (t.subst σ) (φ.subst (liftSubst σ))
  | .allB t φ => .allB (t.subst σ) (φ.subst (liftSubst σ))
  | .exSharp t φ => .exSharp (t.subst σ) (φ.subst (liftSubst σ))
  | .allSharp t φ => .allSharp (t.subst σ) (φ.subst (liftSubst σ))
  | .exU φ => .exU (φ.subst (liftSubst σ))
  | .allU φ => .allU (φ.subst (liftSubst σ))

/-- Standard-model satisfaction of an `FOForm ctx` in environment `ρ : Fin ctx → Nat`. -/
def FOSat : ∀ {ctx : Nat}, (Fin ctx → Nat) → FOForm ctx → Prop
  | _, _, .bot => False
  | _, _, .top => True
  | _, ρ, .eq t₁ t₂ => evalTermPure ρ t₁ = evalTermPure ρ t₂
  | _, ρ, .le t₁ t₂ => evalTermPure ρ t₁ ≤ evalTermPure ρ t₂
  | _, ρ, .neg φ => ¬ FOSat ρ φ
  | _, ρ, .conj φ ψ => FOSat ρ φ ∧ FOSat ρ ψ
  | _, ρ, .disj φ ψ => FOSat ρ φ ∨ FOSat ρ ψ
  | _, ρ, .impl φ ψ => FOSat ρ φ → FOSat ρ ψ
  | _, ρ, .exB t φ => ∃ y : Nat, y ≤ evalTermPure ρ t ∧ FOSat (consEnv y ρ) φ
  | _, ρ, .allB t φ => ∀ y : Nat, y ≤ evalTermPure ρ t → FOSat (consEnv y ρ) φ
  | _, ρ, .exSharp t φ => ∃ y : Nat, y ≤ bitLen (evalTermPure ρ t) ∧ FOSat (consEnv y ρ) φ
  | _, ρ, .allSharp t φ => ∀ y : Nat, y ≤ bitLen (evalTermPure ρ t) → FOSat (consEnv y ρ) φ
  | _, ρ, .exU φ => ∃ y : Nat, FOSat (consEnv y ρ) φ
  | _, ρ, .allU φ => ∀ y : Nat, FOSat (consEnv y ρ) φ

/-- Boundedness predicate on `FOForm`: true iff the formula contains no unbounded quantifiers. -/
def IsBounded : ∀ {ctx : Nat}, FOForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsBounded φ
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => IsBounded φ && IsBounded ψ
  | _, .exB _ φ | _, .allB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => IsBounded φ
  | _, .exU _ | _, .allU _ => false

/-- Sharply bounded (`Σ₀ᵇ`) predicate on `FOForm`. -/
def IsFOSigma0b : ∀ {ctx : Nat}, FOForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsFOSigma0b φ
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => IsFOSigma0b φ && IsFOSigma0b ψ
  | _, .exSharp _ φ | _, .allSharp _ φ => IsFOSigma0b φ
  | _, .exB _ _ | _, .allB _ _ | _, .exU _ | _, .allU _ => false

/-- Buss `Σ₁ᵇ` predicate on `FOForm` (bounded, closed under `Σ₀ᵇ`, `∧`, `∨`, `Σ₀ᵇ → Σ₁ᵇ`,
`∃y ≤ t`, `∃y ≤ |t|`, and `∀y ≤ |t|`; rejects `allB`, `exU`, `allU`). -/
def IsFOSigma1b : ∀ {ctx : Nat}, FOForm ctx → Bool
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => true
  | _, .neg φ => IsFOSigma0b φ
  | _, .conj φ ψ | _, .disj φ ψ => IsFOSigma1b φ && IsFOSigma1b ψ
  | _, .impl φ ψ => IsFOSigma0b φ && IsFOSigma1b ψ
  | _, .exB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => IsFOSigma1b φ
  | _, .allB _ _ | _, .exU _ | _, .allU _ => false

/-- Logical complexity rank of an `FOForm` (atomic formulas have rank `0`; every propositional
connective and bounded or unbounded quantifier strictly increases rank). -/
def foFormRank : ∀ {ctx : Nat}, FOForm ctx → Nat
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => 0
  | _, .neg φ => foFormRank φ + 1
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => max (foFormRank φ) (foFormRank ψ) + 1
  | _, .exB _ φ | _, .allB _ φ | _, .exSharp _ φ | _, .allSharp _ φ
  | _, .exU φ | _, .allU φ => foFormRank φ + 1

/-- Every formula in an `FOForm` list belongs to `Σ₁ᵇ`. -/
def AllFOSigma1b {ctx : Nat} (Γ : List (FOForm ctx)) : Prop :=
  ∀ φ ∈ Γ, IsFOSigma1b φ = true

/-- Every formula in an `FOForm` list is bounded (contains no `exU` or `allU`). -/
def AllBounded {ctx : Nat} (Γ : List (FOForm ctx)) : Prop :=
  ∀ φ ∈ Γ, IsBounded φ = true

/-- Parikh succedent predicate: true iff `φ` is either bounded or an unbounded existential `∃y, ψ`
whose matrix `ψ` is bounded. -/
def IsParikhRight {ctx : Nat} : FOForm ctx → Bool
  | .exU ψ => IsBounded ψ
  | φ => IsBounded φ

/-- Every formula in a succedent list satisfies `IsParikhRight`. -/
def AllParikhRight {ctx : Nat} (Δ : List (FOForm ctx)) : Prop :=
  ∀ δ ∈ Δ, IsParikhRight δ = true

/-- Every `IsFOSigma0b` formula is `IsFOSigma1b`. -/
theorem isFOSigma1b_of_isFOSigma0b {ctx : Nat} {φ : FOForm ctx} :
    IsFOSigma0b φ = true → IsFOSigma1b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ => intro h; exact h
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h; simp only [IsFOSigma0b, Bool.and_eq_true] at h
      simp only [IsFOSigma1b, Bool.and_eq_true]; exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h; simp only [IsFOSigma0b, Bool.and_eq_true] at h
      simp only [IsFOSigma1b, Bool.and_eq_true]; exact ⟨h.1, ih2 h.2⟩
  | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | exB _ _ _ | allB _ _ _ | exU _ _ | allU _ _ => intro h; cases h

/-- Every `IsFOSigma0b` formula is bounded (`IsBounded`). -/
theorem isBounded_of_isFOSigma0b {ctx : Nat} {φ : FOForm ctx} :
    IsFOSigma0b φ = true → IsBounded φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ ih | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 | impl _ _ ih1 ih2 =>
      intro h; simp only [IsFOSigma0b, Bool.and_eq_true] at h
      simp only [IsBounded, Bool.and_eq_true]; exact ⟨ih1 h.1, ih2 h.2⟩
  | exB _ _ _ | allB _ _ _ | exU _ _ | allU _ _ => intro h; cases h

/-- Every `IsFOSigma1b` formula is bounded (`IsBounded`). -/
theorem isBounded_of_isFOSigma1b {ctx : Nat} {φ : FOForm ctx} :
    IsFOSigma1b φ = true → IsBounded φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ => exact isBounded_of_isFOSigma0b
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h; simp only [IsFOSigma1b, Bool.and_eq_true] at h
      simp only [IsBounded, Bool.and_eq_true]; exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h; simp only [IsFOSigma1b, Bool.and_eq_true] at h
      simp only [IsBounded, Bool.and_eq_true]; exact ⟨isBounded_of_isFOSigma0b h.1, ih2 h.2⟩
  | exB _ _ ih | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | allB _ _ _ | exU _ _ | allU _ _ => intro h; cases h

/-- Every bounded formula satisfies `IsParikhRight`. -/
theorem isParikhRight_of_isBounded {ctx : Nat} {φ : FOForm ctx}
    (h : IsBounded φ = true) : IsParikhRight φ = true := by
  cases φ with
  | exU _ => cases h
  | _ => exact h

/-- `toBussForm` is a left inverse to `ofBussForm`. -/
@[simp] theorem toBussForm_ofBussForm : ∀ {ctx : Nat} (φ : BussForm ctx),
    toBussForm (ofBussForm φ) = φ
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => rfl
  | _, .neg φ => congrArg BussForm.neg (toBussForm_ofBussForm φ)
  | _, .conj φ ψ => congrArg₂ BussForm.conj (toBussForm_ofBussForm φ) (toBussForm_ofBussForm ψ)
  | _, .disj φ ψ => congrArg₂ BussForm.disj (toBussForm_ofBussForm φ) (toBussForm_ofBussForm ψ)
  | _, .impl φ ψ => congrArg₂ BussForm.impl (toBussForm_ofBussForm φ) (toBussForm_ofBussForm ψ)
  | _, .exB t φ => congrArg (BussForm.exB t) (toBussForm_ofBussForm φ)
  | _, .allB t φ => congrArg (BussForm.allB t) (toBussForm_ofBussForm φ)
  | _, .exSharp t φ => congrArg (BussForm.exSharp t) (toBussForm_ofBussForm φ)
  | _, .allSharp t φ => congrArg (BussForm.allSharp t) (toBussForm_ofBussForm φ)

/-- `ofBussForm` is a right inverse to `toBussForm` on every bounded `FOForm`. -/
theorem ofBussForm_toBussForm {ctx : Nat} : ∀ {φ : FOForm ctx},
    IsBounded φ = true → ofBussForm (toBussForm φ) = φ
  | .bot, _ | .top, _ | .eq _ _, _ | .le _ _, _ => rfl
  | .neg φ, h => congrArg FOForm.neg (ofBussForm_toBussForm h)
  | .conj φ ψ, h => by
      simp only [IsBounded, Bool.and_eq_true] at h
      exact congrArg₂ FOForm.conj (ofBussForm_toBussForm h.1) (ofBussForm_toBussForm h.2)
  | .disj φ ψ, h => by
      simp only [IsBounded, Bool.and_eq_true] at h
      exact congrArg₂ FOForm.disj (ofBussForm_toBussForm h.1) (ofBussForm_toBussForm h.2)
  | .impl φ ψ, h => by
      simp only [IsBounded, Bool.and_eq_true] at h
      exact congrArg₂ FOForm.impl (ofBussForm_toBussForm h.1) (ofBussForm_toBussForm h.2)
  | .exB t φ, h => congrArg (FOForm.exB t) (ofBussForm_toBussForm h)
  | .allB t φ, h => congrArg (FOForm.allB t) (ofBussForm_toBussForm h)
  | .exSharp t φ, h => congrArg (FOForm.exSharp t) (ofBussForm_toBussForm h)
  | .allSharp t φ, h => congrArg (FOForm.allSharp t) (ofBussForm_toBussForm h)
  | .exU _, h | .allU _, h => by cases h

/-- Every embedded `BussForm` is bounded. -/
@[simp] theorem isBounded_ofBussForm : ∀ {ctx : Nat} (φ : BussForm ctx),
    IsBounded (ofBussForm φ) = true
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ => rfl
  | _, .neg φ | _, .exB _ φ | _, .allB _ φ | _, .exSharp _ φ | _, .allSharp _ φ =>
      isBounded_ofBussForm φ
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ => by
      simp only [ofBussForm, IsBounded, isBounded_ofBussForm, Bool.and_self]

/-- `ofBussForm` preserves `IsSigma0b`. -/
@[simp] theorem isFOSigma0b_ofBussForm : ∀ {ctx : Nat} (φ : BussForm ctx),
    IsFOSigma0b (ofBussForm φ) = IsSigma0b φ
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .exB _ _ | _, .allB _ _ => rfl
  | _, .neg φ | _, .exSharp _ φ | _, .allSharp _ φ => isFOSigma0b_ofBussForm φ
  | _, .conj φ ψ | _, .disj φ ψ | _, .impl φ ψ =>
      congrArg₂ Bool.and (isFOSigma0b_ofBussForm φ) (isFOSigma0b_ofBussForm ψ)

/-- `ofBussForm` preserves `IsSigma1b`. -/
@[simp] theorem isFOSigma1b_ofBussForm : ∀ {ctx : Nat} (φ : BussForm ctx),
    IsFOSigma1b (ofBussForm φ) = IsSigma1b φ
  | _, .bot | _, .top | _, .eq _ _ | _, .le _ _ | _, .allB _ _ => rfl
  | _, .neg φ => isFOSigma0b_ofBussForm φ
  | _, .conj φ ψ | _, .disj φ ψ =>
      congrArg₂ Bool.and (isFOSigma1b_ofBussForm φ) (isFOSigma1b_ofBussForm ψ)
  | _, .impl φ ψ =>
      congrArg₂ Bool.and (isFOSigma0b_ofBussForm φ) (isFOSigma1b_ofBussForm ψ)
  | _, .exB _ φ | _, .exSharp _ φ | _, .allSharp _ φ => isFOSigma1b_ofBussForm φ

/-- `toBussForm` preserves `IsFOSigma0b` on `Σ₀ᵇ` formulas. -/
theorem isSigma0b_toBussForm {ctx : Nat} {φ : FOForm ctx} (h : IsFOSigma0b φ = true) :
    IsSigma0b (toBussForm φ) = true := by
  rw [← isFOSigma0b_ofBussForm, ofBussForm_toBussForm (isBounded_of_isFOSigma0b h)]
  exact h

/-- `toBussForm` preserves `IsFOSigma1b` on `Σ₁ᵇ` formulas. -/
theorem isSigma1b_toBussForm {ctx : Nat} {φ : FOForm ctx} (h : IsFOSigma1b φ = true) :
    IsSigma1b (toBussForm φ) = true := by
  rw [← isFOSigma1b_ofBussForm, ofBussForm_toBussForm (isBounded_of_isFOSigma1b h)]
  exact h

/-- `ofBussForm` commutes with variable renaming. -/
theorem ofBussForm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ φ : BussForm c₁, ofBussForm (φ.rename r) = (ofBussForm φ).rename r
  | .bot | .top | .eq _ _ | .le _ _ => rfl
  | .neg φ => congrArg FOForm.neg (ofBussForm_rename r φ)
  | .conj φ ψ => congrArg₂ FOForm.conj (ofBussForm_rename r φ) (ofBussForm_rename r ψ)
  | .disj φ ψ => congrArg₂ FOForm.disj (ofBussForm_rename r φ) (ofBussForm_rename r ψ)
  | .impl φ ψ => congrArg₂ FOForm.impl (ofBussForm_rename r φ) (ofBussForm_rename r ψ)
  | .exB t φ => congrArg (FOForm.exB (t.rename r)) (ofBussForm_rename (liftRen r) φ)
  | .allB t φ => congrArg (FOForm.allB (t.rename r)) (ofBussForm_rename (liftRen r) φ)
  | .exSharp t φ => congrArg (FOForm.exSharp (t.rename r)) (ofBussForm_rename (liftRen r) φ)
  | .allSharp t φ => congrArg (FOForm.allSharp (t.rename r)) (ofBussForm_rename (liftRen r) φ)

/-- `ofBussForm` commutes with simultaneous term substitution. -/
theorem ofBussForm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) :
    ∀ φ : BussForm c₁, ofBussForm (φ.subst σ) = (ofBussForm φ).subst σ
  | .bot | .top | .eq _ _ | .le _ _ => rfl
  | .neg φ => congrArg FOForm.neg (ofBussForm_subst σ φ)
  | .conj φ ψ => congrArg₂ FOForm.conj (ofBussForm_subst σ φ) (ofBussForm_subst σ ψ)
  | .disj φ ψ => congrArg₂ FOForm.disj (ofBussForm_subst σ φ) (ofBussForm_subst σ ψ)
  | .impl φ ψ => congrArg₂ FOForm.impl (ofBussForm_subst σ φ) (ofBussForm_subst σ ψ)
  | .exB t φ => congrArg (FOForm.exB (t.subst σ)) (ofBussForm_subst (liftSubst σ) φ)
  | .allB t φ => congrArg (FOForm.allB (t.subst σ)) (ofBussForm_subst (liftSubst σ) φ)
  | .exSharp t φ => congrArg (FOForm.exSharp (t.subst σ)) (ofBussForm_subst (liftSubst σ) φ)
  | .allSharp t φ => congrArg (FOForm.allSharp (t.subst σ)) (ofBussForm_subst (liftSubst σ) φ)

/-- `toBussForm` commutes with variable renaming on bounded `FOForm`s. -/
theorem toBussForm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) {φ : FOForm c₁}
    (hb : IsBounded φ = true) : toBussForm (φ.rename r) = (toBussForm φ).rename r := by
  have h1 := ofBussForm_toBussForm hb
  conv_lhs => rw [← h1, ← ofBussForm_rename, toBussForm_ofBussForm]

/-- `toBussForm` commutes with term substitution on bounded `FOForm`s. -/
theorem toBussForm_subst {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) {φ : FOForm c₁}
    (hb : IsBounded φ = true) : toBussForm (φ.subst σ) = (toBussForm φ).subst σ := by
  have h1 := ofBussForm_toBussForm hb
  conv_lhs => rw [← h1, ← ofBussForm_subst, toBussForm_ofBussForm]

/-- `FOSat` agrees with `Sat` on every embedded `BussForm`. -/
theorem foSat_ofBussForm {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ φ : BussForm ctx, FOSat ρ (ofBussForm φ) ↔ Sat ρ φ
  | .bot | .top | .eq _ _ | .le _ _ => Iff.rfl
  | .neg φ => not_congr (foSat_ofBussForm ρ φ)
  | .conj φ ψ => and_congr (foSat_ofBussForm ρ φ) (foSat_ofBussForm ρ ψ)
  | .disj φ ψ => or_congr (foSat_ofBussForm ρ φ) (foSat_ofBussForm ρ ψ)
  | .impl φ ψ => imp_congr (foSat_ofBussForm ρ φ) (foSat_ofBussForm ρ ψ)
  | .exB _ φ => exists_congr fun y => and_congr Iff.rfl (foSat_ofBussForm (consEnv y ρ) φ)
  | .allB _ φ => forall_congr' fun y => imp_congr Iff.rfl (foSat_ofBussForm (consEnv y ρ) φ)
  | .exSharp _ φ => exists_congr fun y => and_congr Iff.rfl (foSat_ofBussForm (consEnv y ρ) φ)
  | .allSharp _ φ => forall_congr' fun y => imp_congr Iff.rfl (foSat_ofBussForm (consEnv y ρ) φ)

/-! ### De Bruijn Coherence and Rank/Classification Invariance for `FOForm` -/

/-- Substituting every variable by itself leaves an `FOForm` unchanged. -/
theorem foForm_subst_var {ctx : Nat} : ∀ φ : FOForm ctx, φ.subst PV1Term.var = φ
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp only [FOForm.subst, pv1Term_subst_var]
  | .le t₁ t₂ => by simp only [FOForm.subst, pv1Term_subst_var]
  | .neg φ => congrArg FOForm.neg (foForm_subst_var φ)
  | .conj φ ψ => congrArg₂ FOForm.conj (foForm_subst_var φ) (foForm_subst_var ψ)
  | .disj φ ψ => congrArg₂ FOForm.disj (foForm_subst_var φ) (foForm_subst_var ψ)
  | .impl φ ψ => congrArg₂ FOForm.impl (foForm_subst_var φ) (foForm_subst_var ψ)
  | .exB t φ => by simp only [FOForm.subst, pv1Term_subst_var, liftSubst_var, foForm_subst_var]
  | .allB t φ => by simp only [FOForm.subst, pv1Term_subst_var, liftSubst_var, foForm_subst_var]
  | .exSharp t φ => by simp only [FOForm.subst, pv1Term_subst_var, liftSubst_var, foForm_subst_var]
  | .allSharp t φ => by simp only [FOForm.subst, pv1Term_subst_var, liftSubst_var, foForm_subst_var]
  | .exU φ => by simp only [FOForm.subst, liftSubst_var, foForm_subst_var]
  | .allU φ => by simp only [FOForm.subst, liftSubst_var, foForm_subst_var]

/-- Substitution by variable renaming equals `FOForm.rename`. -/
theorem foForm_subst_of_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) :
    ∀ φ : FOForm c₁, φ.subst (fun i => .var (r i)) = φ.rename r
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp only [FOForm.subst, FOForm.rename, pv1Term_subst_of_rename]
  | .le t₁ t₂ => by simp only [FOForm.subst, FOForm.rename, pv1Term_subst_of_rename]
  | .neg φ => congrArg FOForm.neg (foForm_subst_of_rename r φ)
  | .conj φ ψ => congrArg₂ FOForm.conj (foForm_subst_of_rename r φ) (foForm_subst_of_rename r ψ)
  | .disj φ ψ => congrArg₂ FOForm.disj (foForm_subst_of_rename r φ) (foForm_subst_of_rename r ψ)
  | .impl φ ψ => congrArg₂ FOForm.impl (foForm_subst_of_rename r φ) (foForm_subst_of_rename r ψ)
  | .exB t φ => by
      simp only [FOForm.subst, FOForm.rename, pv1Term_subst_of_rename, liftSubst_of_rename,
        foForm_subst_of_rename]
  | .allB t φ => by
      simp only [FOForm.subst, FOForm.rename, pv1Term_subst_of_rename, liftSubst_of_rename,
        foForm_subst_of_rename]
  | .exSharp t φ => by
      simp only [FOForm.subst, FOForm.rename, pv1Term_subst_of_rename, liftSubst_of_rename,
        foForm_subst_of_rename]
  | .allSharp t φ => by
      simp only [FOForm.subst, FOForm.rename, pv1Term_subst_of_rename, liftSubst_of_rename,
        foForm_subst_of_rename]
  | .exU φ => by
      simp only [FOForm.subst, FOForm.rename, liftSubst_of_rename, foForm_subst_of_rename]
  | .allU φ => by
      simp only [FOForm.subst, FOForm.rename, liftSubst_of_rename, foForm_subst_of_rename]

/-- Composing a renaming followed by a substitution on an `FOForm`. -/
theorem foForm_subst_rename {c₁ c₂ c₃ : Nat}
    (r : Fin c₁ → Fin c₂) (σ : Fin c₂ → PV1Term false c₃) :
    ∀ φ : FOForm c₁, (φ.rename r).subst σ = φ.subst (fun i => σ (r i))
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp only [FOForm.rename, FOForm.subst, pv1Term_subst_rename]
  | .le t₁ t₂ => by simp only [FOForm.rename, FOForm.subst, pv1Term_subst_rename]
  | .neg φ => congrArg FOForm.neg (foForm_subst_rename r σ φ)
  | .conj φ ψ => congrArg₂ FOForm.conj (foForm_subst_rename r σ φ) (foForm_subst_rename r σ ψ)
  | .disj φ ψ => congrArg₂ FOForm.disj (foForm_subst_rename r σ φ) (foForm_subst_rename r σ ψ)
  | .impl φ ψ => congrArg₂ FOForm.impl (foForm_subst_rename r σ φ) (foForm_subst_rename r σ ψ)
  | .exB t φ => by
      simp only [FOForm.rename, FOForm.subst, pv1Term_subst_rename, foForm_subst_rename,
        liftSubst_rename_comp]
  | .allB t φ => by
      simp only [FOForm.rename, FOForm.subst, pv1Term_subst_rename, foForm_subst_rename,
        liftSubst_rename_comp]
  | .exSharp t φ => by
      simp only [FOForm.rename, FOForm.subst, pv1Term_subst_rename, foForm_subst_rename,
        liftSubst_rename_comp]
  | .allSharp t φ => by
      simp only [FOForm.rename, FOForm.subst, pv1Term_subst_rename, foForm_subst_rename,
        liftSubst_rename_comp]
  | .exU φ => by
      simp only [FOForm.rename, FOForm.subst, foForm_subst_rename, liftSubst_rename_comp]
  | .allU φ => by
      simp only [FOForm.rename, FOForm.subst, foForm_subst_rename, liftSubst_rename_comp]

/-- Composition of two simultaneous substitutions on an `FOForm`. -/
theorem foForm_subst_comp {c₁ c₂ c₃ : Nat}
    (σ₁ : Fin c₁ → PV1Term false c₂) (σ₂ : Fin c₂ → PV1Term false c₃) :
    ∀ φ : FOForm c₁, (φ.subst σ₁).subst σ₂ = φ.subst (fun i => (σ₁ i).subst σ₂)
  | .bot | .top => rfl
  | .eq t₁ t₂ => by simp only [FOForm.subst, pv1Term_subst_comp]
  | .le t₁ t₂ => by simp only [FOForm.subst, pv1Term_subst_comp]
  | .neg φ => congrArg FOForm.neg (foForm_subst_comp σ₁ σ₂ φ)
  | .conj φ ψ => congrArg₂ FOForm.conj (foForm_subst_comp σ₁ σ₂ φ) (foForm_subst_comp σ₁ σ₂ ψ)
  | .disj φ ψ => congrArg₂ FOForm.disj (foForm_subst_comp σ₁ σ₂ φ) (foForm_subst_comp σ₁ σ₂ ψ)
  | .impl φ ψ => congrArg₂ FOForm.impl (foForm_subst_comp σ₁ σ₂ φ) (foForm_subst_comp σ₁ σ₂ ψ)
  | .exB t φ => by
      simp only [FOForm.subst, pv1Term_subst_comp, foForm_subst_comp, liftSubst_comp]
  | .allB t φ => by
      simp only [FOForm.subst, pv1Term_subst_comp, foForm_subst_comp, liftSubst_comp]
  | .exSharp t φ => by
      simp only [FOForm.subst, pv1Term_subst_comp, foForm_subst_comp, liftSubst_comp]
  | .allSharp t φ => by
      simp only [FOForm.subst, pv1Term_subst_comp, foForm_subst_comp, liftSubst_comp]
  | .exU φ => by simp only [FOForm.subst, foForm_subst_comp, liftSubst_comp]
  | .allU φ => by simp only [FOForm.subst, foForm_subst_comp, liftSubst_comp]

/-- Shifting an `FOForm` by `Fin.succ` and substituting variable `0` by `u` recovers `φ`. -/
theorem foForm_substOne_rename_succ {ctx : Nat} (u : PV1Term false ctx) (φ : FOForm ctx) :
    (φ.rename Fin.succ).subst (substOne u) = φ := by
  rw [foForm_subst_rename]
  exact foForm_subst_var φ

/-- Commuting `Fin.succ` renaming with `liftSubst σ` on an `FOForm`. -/
theorem foForm_subst_liftSubst_rename_succ {c₁ c₂ : Nat}
    (σ : Fin c₁ → PV1Term false c₂) (φ : FOForm c₁) :
    (φ.rename Fin.succ).subst (liftSubst σ) = (φ.subst σ).rename Fin.succ := by
  rw [foForm_subst_rename, ← foForm_subst_of_rename, foForm_subst_comp]
  congr 1; funext i; exact (pv1Term_subst_of_rename Fin.succ (σ i)).symm

/-- Commuting `substOne` with an outer substitution `σ` on an `FOForm`. -/
theorem foForm_subst_substOne {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (u : PV1Term false c₁) (φ : FOForm (c₁ + 1)) :
    (φ.subst (substOne u)).subst σ = (φ.subst (liftSubst σ)).subst (substOne (u.subst σ)) := by
  rw [foForm_subst_comp, foForm_subst_comp, liftSubst_substOne]

/-- Commuting `substZeroInPlace` with `liftSubst σ` on an `FOForm`. -/
theorem foForm_subst_substZeroInPlace {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (u : PV1Term false (c₁ + 1)) (φ : FOForm (c₁ + 1)) :
    (φ.subst (substZeroInPlace u)).subst (liftSubst σ) =
      (φ.subst (liftSubst σ)).subst (substZeroInPlace (u.subst (liftSubst σ))) := by
  rw [foForm_subst_comp, foForm_subst_comp, liftSubst_substZeroInPlace]

/-- `IsFOSigma0b` is invariant under simultaneous term substitution. -/
@[simp] theorem isFOSigma0b_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (φ : FOForm c₁), IsFOSigma0b (φ.subst σ) = IsFOSigma0b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ | _, _, _, .allB _ _ | _, _, _, .exU _ | _, _, _, .allU _ => rfl
  | _, _, σ, .neg φ => isFOSigma0b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isFOSigma0b_subst σ φ) (isFOSigma0b_subst σ ψ)
  | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ => isFOSigma0b_subst (liftSubst σ) φ

/-- `IsFOSigma1b` is invariant under simultaneous term substitution. -/
@[simp] theorem isFOSigma1b_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (φ : FOForm c₁), IsFOSigma1b (φ.subst σ) = IsFOSigma1b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .allB _ _ | _, _, _, .exU _ | _, _, _, .allU _ => rfl
  | _, _, σ, .neg φ => isFOSigma0b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ =>
      congrArg₂ Bool.and (isFOSigma1b_subst σ φ) (isFOSigma1b_subst σ ψ)
  | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isFOSigma0b_subst σ φ) (isFOSigma1b_subst σ ψ)
  | _, _, σ, .exB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ =>
      isFOSigma1b_subst (liftSubst σ) φ

/-- `IsFOSigma1b` is invariant under variable renaming. -/
@[simp] theorem isFOSigma1b_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : FOForm c₁) :
    IsFOSigma1b (φ.rename r) = IsFOSigma1b φ := by
  rw [← foForm_subst_of_rename, isFOSigma1b_subst]

/-- `IsBounded` is invariant under simultaneous term substitution. -/
@[simp] theorem isBounded_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (φ : FOForm c₁), IsBounded (φ.subst σ) = IsBounded φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exU _ | _, _, _, .allU _ => rfl
  | _, _, σ, .neg φ => isBounded_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isBounded_subst σ φ) (isBounded_subst σ ψ)
  | _, _, σ, .exB _ φ | _, _, σ, .allB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ =>
      isBounded_subst (liftSubst σ) φ

/-- `IsBounded` is invariant under variable renaming. -/
@[simp] theorem isBounded_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : FOForm c₁) :
    IsBounded (φ.rename r) = IsBounded φ := by
  rw [← foForm_subst_of_rename, isBounded_subst]

/-- `IsParikhRight` is invariant under variable renaming. -/
@[simp] theorem isParikhRight_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : FOForm c₁) :
    IsParikhRight (φ.rename r) = IsParikhRight φ := by
  cases φ with
  | exU ψ => exact isBounded_rename (liftRen r) ψ
  | allU _ => rfl
  | bot | top | eq _ _ | le _ _ => rfl
  | neg ψ => exact isBounded_rename r ψ
  | conj ψ₁ ψ₂ | disj ψ₁ ψ₂ | impl ψ₁ ψ₂ =>
      simp only [FOForm.rename, IsParikhRight, IsBounded, isBounded_rename]
  | exB _ ψ | allB _ ψ | exSharp _ ψ | allSharp _ ψ =>
      exact isBounded_rename (liftRen r) ψ

/-- `foFormRank` is invariant under simultaneous term substitution. -/
@[simp] theorem foFormRank_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂)
    (φ : FOForm c₁), foFormRank (φ.subst σ) = foFormRank φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, σ, .neg φ => congrArg Nat.succ (foFormRank_subst σ φ)
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ | _, _, σ, .impl φ ψ =>
      congrArg Nat.succ (congrArg₂ max (foFormRank_subst σ φ) (foFormRank_subst σ ψ))
  | _, _, σ, .exB _ φ | _, _, σ, .allB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ
  | _, _, σ, .exU φ | _, _, σ, .allU φ =>
      congrArg Nat.succ (foFormRank_subst (liftSubst σ) φ)

/-- `foFormRank` is invariant under variable renaming. -/
@[simp] theorem foFormRank_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : FOForm c₁) :
    foFormRank (φ.rename r) = foFormRank φ := by
  rw [← foForm_subst_of_rename, foFormRank_subst]

/-! ## Section 2: Unrestricted Sequent Calculi and Free-Cut / Anchored Classification -/

/-- Specification of a substitution-closed sharply bounded (`Σ₀ᵇ`) non-logical axiom family
suitable for Gentzen–Buss free-cut elimination. -/
structure BasicAxSpec (Ax : ∀ ctx : Nat, BussForm ctx → Prop) : Prop where
  -- Every axiom formula is sharply bounded (`Σ₀ᵇ`), hence anchored (`Σ₁ᵇ`).
  isSigma0b : ∀ {ctx : Nat} {φ : BussForm ctx}, Ax ctx φ → IsSigma0b φ = true
  -- The axiom family is closed under simultaneous term substitution.
  subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) {φ : BussForm c₁},
    Ax c₁ φ → Ax c₂ (φ.subst σ)

/-- The exact upstream `BussBasicAx` family satisfies `BasicAxSpec`. -/
theorem bussBasicAxSpec : BasicAxSpec BussBasicAx where
  isSigma0b := bussBasicAx_isSigma0b
  subst := bussBasicAx_subst

/-- Unrestricted classical sequent calculus (`LKB`) over `BussForm` parameterized by a non-logical
axiom family `Ax`, with `Σ₁ᵇ`-`PIND`, bounded universal quantification `allB`, unrestricted logical
rules, and completely unrestricted `cut` on arbitrary bounded formulas of any quantifier rank. -/
inductive FullS12ProofAx (Ax : ∀ ctx : Nat, BussForm ctx → Prop) :
    ∀ {ctx : Nat}, List (BussForm ctx) → List (BussForm ctx) → Prop
  | ax {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      φ ∈ Γ → φ ∈ Δ → FullS12ProofAx Ax Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      Ax ctx φ → φ ∈ Δ → FullS12ProofAx Ax Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .bot ∈ Γ → FullS12ProofAx Ax Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (BussForm ctx)} :
      .top ∈ Δ → FullS12ProofAx Ax Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (BussForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      FullS12ProofAx Ax Γ₁ Δ₁ → FullS12ProofAx Ax Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (BussForm ctx)} (t : PV1Term false ctx) :
      .eq t t ∈ Δ → FullS12ProofAx Ax Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (BussForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : BussForm (ctx + 1)) :
      IsSigma1b φ = true →
      FullS12ProofAx Ax (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ)
        (φ.subst (substOne t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      FullS12ProofAx Ax Γ (φ :: Δ) → FullS12ProofAx Ax (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ : BussForm ctx} :
      FullS12ProofAx Ax (φ :: Γ) Δ → FullS12ProofAx Ax Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      FullS12ProofAx Ax (φ :: ψ :: Γ) Δ → FullS12ProofAx Ax (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      FullS12ProofAx Ax Γ (φ :: Δ) → FullS12ProofAx Ax Γ (ψ :: Δ) →
      FullS12ProofAx Ax Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      FullS12ProofAx Ax (φ :: Γ) Δ → FullS12ProofAx Ax (ψ :: Γ) Δ →
      FullS12ProofAx Ax (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      FullS12ProofAx Ax Γ (φ :: ψ :: Δ) → FullS12ProofAx Ax Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      FullS12ProofAx Ax Γ (φ :: Δ) → FullS12ProofAx Ax (ψ :: Γ) Δ →
      FullS12ProofAx Ax (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {φ ψ : BussForm ctx} :
      FullS12ProofAx Ax (φ :: Γ) (ψ :: Δ) → FullS12ProofAx Ax Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (BussForm ctx)} (A : BussForm ctx) :
      FullS12ProofAx Ax Γ (A :: Δ) → FullS12ProofAx Ax (A :: Γ) Δ →
      FullS12ProofAx Ax Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      FullS12ProofAx Ax (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      FullS12ProofAx Ax (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      FullS12ProofAx Ax Γ (.le u t :: Δ) → FullS12ProofAx Ax Γ (φ.subst (substOne u) :: Δ) →
      FullS12ProofAx Ax Γ (.exB t φ :: Δ)
  | allBL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      FullS12ProofAx Ax Γ (.le u t :: Δ) → FullS12ProofAx Ax (φ.subst (substOne u) :: Γ) Δ →
      FullS12ProofAx Ax (.allB t φ :: Γ) Δ
  | allBR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      FullS12ProofAx Ax (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      FullS12ProofAx Ax Γ (.allB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      FullS12ProofAx Ax
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      FullS12ProofAx Ax (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      FullS12ProofAx Ax Γ (.le u (bitLenTerm t) :: Δ) →
      FullS12ProofAx Ax Γ (φ.subst (substOne u) :: Δ) →
      FullS12ProofAx Ax Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} (u : PV1Term false ctx) :
      FullS12ProofAx Ax Γ (.le u (bitLenTerm t) :: Δ) →
      FullS12ProofAx Ax (φ.subst (substOne u) :: Γ) Δ →
      FullS12ProofAx Ax (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (BussForm ctx)} {t : PV1Term false ctx}
      {φ : BussForm (ctx + 1)} :
      FullS12ProofAx Ax
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      FullS12ProofAx Ax Γ (.allSharp t φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (BussForm ctx)}
      (φ : BussForm (ctx + 1)) (t : PV1Term false ctx) :
      IsSigma1b φ = true →
      FullS12ProofAx Ax Γ (φ.subst (substOne zeroTerm) :: Δ) →
      FullS12ProofAx Ax
        (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      FullS12ProofAx Ax Γ (φ.subst (substOne t) :: Δ)

/-- Unrestricted classical Buss `S¹₂` (`LKB`) over the exact `BussBasicAx` axioms with arbitrary
bounded-formula cuts. -/
abbrev FullS12Proof {ctx : Nat} (Γ Δ : List (BussForm ctx)) : Prop :=
  FullS12ProofAx BussBasicAx Γ Δ

/-- Every free-cut-free `S12Proof` embeds directly into `FullS12Proof`. -/
theorem s12_to_fullS12 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : S12Proof Γ Δ) : FullS12Proof Γ Δ := by
  induction π with
  | ax h1 h2 _ => exact .ax h1 h2
  | basicAx hax hm => exact .basicAx hax hm
  | botL h => exact .botL h
  | topR h => exact .topR h
  | weaken hΓ hΔ _ _ ih => exact .weaken hΓ hΔ ih
  | eqRefl t h => exact .eqRefl t h
  | eqSubst t₁ t₂ φ hφ => exact .eqSubst t₁ t₂ φ hφ
  | negL _ _ ih => exact .negL ih
  | negR _ _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL _ _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ _ ih => exact .implR ih
  | cut A _ _ _ ih1 ih2 => exact .cut A ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u _ _ _ ih1 ih2 => exact .exBR u ih1 ih2
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u _ _ _ ih1 ih2 => exact .exSharpR u ih1 ih2
  | allSharpL u _ _ _ ih1 ih2 => exact .allSharpL u ih1 ih2
  | allSharpR _ _ _ ih => exact .allSharpR ih
  | pind φ t hφ _ _ _ ih1 ih2 => exact .pind φ t hφ ih1 ih2

local macro "solve_mem_cons" h:ident : tactic =>
  `(tactic| (
    simp only [List.mem_cons, List.not_mem_nil, or_false] at $h ⊢
    revert $h; intro h0
    all_goals repeat (first
      | exact rfl
      | exact Or.inl rfl
      | exact Or.inr rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr rfl))
      | exact h0
      | exact Or.inl h0
      | exact Or.inr h0
      | exact Or.inr (Or.inl h0)
      | exact Or.inr (Or.inr h0)
      | (rcases h0 with rfl | h0)
      | subst_vars)))

/-- Symmetry of equality is derivable in `FullS12ProofAx` from `eqRefl` and atomic `eqSubst`. -/
theorem fullS12_eqSymm {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat}
    (t₁ t₂ : PV1Term false ctx) :
    FullS12ProofAx Ax [.eq t₁ t₂] [.eq t₂ t₁] := by
  let ψ : BussForm (ctx + 1) := .eq (.var 0) (t₁.rename Fin.succ)
  have hsub1 : ψ.subst (substOne t₁) = .eq t₁ t₁ := by
    simp only [ψ, BussForm.subst, PV1Term.subst, substOne, pv1Term_substOne_rename_succ]
    rfl
  have hsub2 : ψ.subst (substOne t₂) = .eq t₂ t₁ := by
    simp only [ψ, BussForm.subst, PV1Term.subst, substOne, pv1Term_substOne_rename_succ]
    rfl
  have hEq : FullS12ProofAx Ax [.eq t₁ t₂, .eq t₁ t₁] [.eq t₂ t₁] := by
    rw [← hsub1, ← hsub2]
    exact FullS12ProofAx.eqSubst t₁ t₂ ψ rfl
  exact .cut (.eq t₁ t₁) (.eqRefl t₁ List.mem_cons_self)
    (.weaken (fun γ hγ => by
      solve_mem_cons hγ)
      (fun δ hδ => hδ) hEq)

private def swap01 (ctx : Nat) : Fin (ctx + 2) → Fin (ctx + 2) :=
  Fin.cases 1 (Fin.cases 0 (fun i => i.succ.succ))

private theorem bussForm_subst_swap01 {ctx : Nat} (φ : BussForm (ctx + 2))
    (t : PV1Term false ctx) :
    (φ.rename (swap01 ctx)).subst (substOne (t.rename Fin.succ)) =
      φ.subst (liftSubst (substOne t)) := by
  rw [bussForm_subst_rename]
  congr 1; funext i; cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases <;> rfl

private theorem bussForm_substOne_var0_liftRen_succ {ctx : Nat} (φ : BussForm (ctx + 1)) :
    (φ.rename (liftRen Fin.succ)).subst (substOne (.var 0)) = φ := by
  rw [bussForm_subst_rename]
  have hid : (fun i : Fin (ctx + 1) => substOne (b := false) (.var 0) (liftRen Fin.succ i)) =
      PV1Term.var := by
    funext i; cases i using Fin.cases <;> rfl
  rw [hid, bussForm_subst_var]

private theorem fullS12_eqSubst_atomic {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    (ψ : BussForm (c + 1)) (hψ : IsSigma1b ψ = true) (s₁ s₂ : PV1Term false c) :
    FullS12ProofAx Ax [.eq s₁ s₂, ψ.subst (substOne s₁)] [ψ.subst (substOne s₂)] ∧
    FullS12ProofAx Ax [.eq s₁ s₂, ψ.subst (substOne s₂)] [ψ.subst (substOne s₁)] := by
  refine ⟨.eqSubst s₁ s₂ ψ hψ, ?_⟩
  have h1 : FullS12ProofAx Ax [.eq s₁ s₂, ψ.subst (substOne s₂)]
      [.eq s₂ s₁, ψ.subst (substOne s₁)] :=
    .weaken (fun γ hγ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ ⊢; exact Or.inl hγ)
      (fun δ hδ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ ⊢; exact Or.inl hδ)
      (fullS12_eqSymm s₁ s₂)
  have h2 : FullS12ProofAx Ax [.eq s₂ s₁, ψ.subst (substOne s₂)] [ψ.subst (substOne s₁)] :=
    .eqSubst s₂ s₁ ψ hψ
  exact .cut (.eq s₂ s₁) h1
    (.weaken (fun γ hγ => by solve_mem_cons hγ)
      (fun δ hδ => hδ) h2)

private theorem fullS12_eqSubst_neg_step {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    {s₁ s₂ : PV1Term false c} {a b : BussForm c}
    (hba : FullS12ProofAx Ax [.eq s₁ s₂, b] [a]) :
    FullS12ProofAx Ax [.eq s₁ s₂, .neg a] [.neg b] :=
  .negR (.weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ)
    (FullS12ProofAx.negL (Γ := [.eq s₁ s₂, b]) (Δ := []) hba))

private theorem fullS12_eqSubst_conj_step {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    {s₁ s₂ : PV1Term false c} {a₁ a₂ b₁ b₂ : BussForm c}
    (ha : FullS12ProofAx Ax [.eq s₁ s₂, a₁] [b₁])
    (hb : FullS12ProofAx Ax [.eq s₁ s₂, a₂] [b₂]) :
    FullS12ProofAx Ax [.eq s₁ s₂, .conj a₁ a₂] [.conj b₁ b₂] :=
  .weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ)
    (FullS12ProofAx.conjL (Γ := [.eq s₁ s₂]) (Δ := [.conj b₁ b₂])
      (.conjR
        (.weaken (fun γ hγ => by solve_mem_cons hγ)
          (fun δ hδ => hδ) ha)
        (.weaken (fun γ hγ => by solve_mem_cons hγ)
          (fun δ hδ => hδ) hb)))

private theorem fullS12_eqSubst_disj_step {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    {s₁ s₂ : PV1Term false c} {a₁ a₂ b₁ b₂ : BussForm c}
    (ha : FullS12ProofAx Ax [.eq s₁ s₂, a₁] [b₁])
    (hb : FullS12ProofAx Ax [.eq s₁ s₂, a₂] [b₂]) :
    FullS12ProofAx Ax [.eq s₁ s₂, .disj a₁ a₂] [.disj b₁ b₂] :=
  .weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ)
    (FullS12ProofAx.disjL (Γ := [.eq s₁ s₂]) (Δ := [.disj b₁ b₂])
      (.disjR (.weaken
        (fun γ hγ => by solve_mem_cons hγ)
        (fun δ hδ => by solve_mem_cons hδ) ha))
      (.disjR (.weaken
        (fun γ hγ => by solve_mem_cons hγ)
        (fun δ hδ => by solve_mem_cons hδ) hb)))

private theorem fullS12_eqSubst_impl_step {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    {s₁ s₂ : PV1Term false c} {a₁ a₂ b₁ b₂ : BussForm c}
    (h1 : FullS12ProofAx Ax [.eq s₁ s₂, b₁] [a₁])
    (h2 : FullS12ProofAx Ax [.eq s₁ s₂, a₂] [b₂]) :
    FullS12ProofAx Ax [.eq s₁ s₂, .impl a₁ a₂] [.impl b₁ b₂] :=
  .implR (.weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ)
    (FullS12ProofAx.implL (Γ := [.eq s₁ s₂, b₁]) (Δ := [b₂])
      (.weaken (fun γ hγ => hγ)
        (fun δ hδ => by solve_mem_cons hδ) h1)
      (.weaken (fun γ hγ => by solve_mem_cons hγ)
        (fun δ hδ => hδ) h2)))

private theorem fullS12_eqSubst_exB_step {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    {s₁ s₂ b₁ b₂ : PV1Term false c} {f₁ f₂ : BussForm (c + 1)}
    (hl : FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ),
      .le (.var 0) (b₁.rename Fin.succ)] [.le (.var 0) (b₂.rename Fin.succ)])
    (hb : FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ), f₁] [f₂]) :
    FullS12ProofAx Ax [.eq s₁ s₂, .exB b₁ f₁] [.exB b₂ f₂] := by
  refine .weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ)
    (FullS12ProofAx.exBL (Γ := [.eq s₁ s₂]) (Δ := [.exB b₂ f₂]) ?_)
  simp only [List.map_cons, List.map_nil, BussForm.rename]
  refine .exBR (.var 0)
    (.weaken (fun γ hγ => by solve_mem_cons hγ)
      (fun δ hδ => hδ) hl) ?_
  rw [bussForm_substOne_var0_liftRen_succ]
  exact .weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ) hb

private theorem fullS12_eqSubst_allB_step {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    {s₁ s₂ b₁ b₂ : PV1Term false c} {f₁ f₂ : BussForm (c + 1)}
    (hl : FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ),
      .le (.var 0) (b₂.rename Fin.succ)] [.le (.var 0) (b₁.rename Fin.succ)])
    (hb : FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ), f₁] [f₂]) :
    FullS12ProofAx Ax [.eq s₁ s₂, .allB b₁ f₁] [.allB b₂ f₂] := by
  refine .allBR ?_
  simp only [List.map_cons, List.map_nil, BussForm.rename]
  refine .weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ)
    (FullS12ProofAx.allBL (.var 0)
      (Γ := [.le (.var 0) (b₂.rename Fin.succ), .eq (s₁.rename Fin.succ) (s₂.rename Fin.succ)])
      (Δ := [f₂])
      (.weaken (fun γ hγ => by solve_mem_cons hγ)
        (fun δ hδ => by solve_mem_cons hδ) hl) ?_)
  rw [bussForm_substOne_var0_liftRen_succ]
  exact .weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ) hb

private theorem fullS12_eqSubst_exSharp_step {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    {s₁ s₂ b₁ b₂ : PV1Term false c} {f₁ f₂ : BussForm (c + 1)}
    (hl : FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ),
      .le (.var 0) (bitLenTerm (b₁.rename Fin.succ))]
      [.le (.var 0) (bitLenTerm (b₂.rename Fin.succ))])
    (hb : FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ), f₁] [f₂]) :
    FullS12ProofAx Ax [.eq s₁ s₂, .exSharp b₁ f₁] [.exSharp b₂ f₂] := by
  refine .weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ)
    (FullS12ProofAx.exSharpL (Γ := [.eq s₁ s₂]) (Δ := [.exSharp b₂ f₂]) ?_)
  simp only [List.map_cons, List.map_nil, BussForm.rename]
  refine .exSharpR (.var 0)
    (.weaken (fun γ hγ => by solve_mem_cons hγ)
      (fun δ hδ => hδ) hl) ?_
  rw [bussForm_substOne_var0_liftRen_succ]
  exact .weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ) hb

private theorem fullS12_eqSubst_allSharp_step {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    {s₁ s₂ b₁ b₂ : PV1Term false c} {f₁ f₂ : BussForm (c + 1)}
    (hl : FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ),
      .le (.var 0) (bitLenTerm (b₂.rename Fin.succ))]
      [.le (.var 0) (bitLenTerm (b₁.rename Fin.succ))])
    (hb : FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ), f₁] [f₂]) :
    FullS12ProofAx Ax [.eq s₁ s₂, .allSharp b₁ f₁] [.allSharp b₂ f₂] := by
  refine .allSharpR ?_
  simp only [List.map_cons, List.map_nil, BussForm.rename]
  refine .weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ)
    (FullS12ProofAx.allSharpL (.var 0)
      (Γ := [.le (.var 0) (bitLenTerm (b₂.rename Fin.succ)),
        .eq (s₁.rename Fin.succ) (s₂.rename Fin.succ)])
      (Δ := [f₂])
      (.weaken (fun γ hγ => by solve_mem_cons hγ)
        (fun δ hδ => by solve_mem_cons hδ) hl) ?_)
  rw [bussForm_substOne_var0_liftRen_succ]
  exact .weaken
    (fun γ hγ => by solve_mem_cons hγ)
    (fun δ hδ => hδ) hb

private theorem fullS12_eqSubst_leBound {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    (bnd : PV1Term false (c + 1)) (s₁ s₂ : PV1Term false c) :
    FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ),
      .le (.var 0) ((bnd.subst (substOne s₁)).rename Fin.succ)]
      [.le (.var 0) ((bnd.subst (substOne s₂)).rename Fin.succ)] ∧
    FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ),
      .le (.var 0) ((bnd.subst (substOne s₂)).rename Fin.succ)]
      [.le (.var 0) ((bnd.subst (substOne s₁)).rename Fin.succ)] := by
  have hle := fullS12_eqSubst_atomic (Ax := Ax)
    (.le (.var 1) (bnd.rename (liftRen Fin.succ))) rfl
    (s₁.rename Fin.succ) (s₂.rename Fin.succ)
  have hleEq : ∀ t : PV1Term false c,
      (BussForm.le (.var 1) (bnd.rename (liftRen Fin.succ))).subst
        (substOne (t.rename Fin.succ)) =
        .le (.var 0) ((bnd.subst (substOne t)).rename Fin.succ) := fun t => by
    simp only [BussForm.subst, PV1Term.subst, substOne, pv1Term_subst_rename,
      pv1Term_rename_subst]
    congr 1; congr 1; funext i; cases i using Fin.cases <;> rfl
  rwa [hleEq s₁, hleEq s₂] at hle

private theorem fullS12_eqSubst_leSharpBound {Ax : ∀ ctx, BussForm ctx → Prop} {c : Nat}
    (bnd : PV1Term false (c + 1)) (s₁ s₂ : PV1Term false c) :
    FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ),
      .le (.var 0) (bitLenTerm ((bnd.subst (substOne s₁)).rename Fin.succ))]
      [.le (.var 0) (bitLenTerm ((bnd.subst (substOne s₂)).rename Fin.succ))] ∧
    FullS12ProofAx Ax [.eq (s₁.rename Fin.succ) (s₂.rename Fin.succ),
      .le (.var 0) (bitLenTerm ((bnd.subst (substOne s₂)).rename Fin.succ))]
      [.le (.var 0) (bitLenTerm ((bnd.subst (substOne s₁)).rename Fin.succ))] := by
  have hle := fullS12_eqSubst_atomic (Ax := Ax)
    (.le (.var 1) (bitLenTerm (bnd.rename (liftRen Fin.succ)))) rfl
    (s₁.rename Fin.succ) (s₂.rename Fin.succ)
  have hleEq : ∀ t : PV1Term false c,
      (BussForm.le (.var 1) (bitLenTerm (bnd.rename (liftRen Fin.succ)))).subst
        (substOne (t.rename Fin.succ)) =
        .le (.var 0) (bitLenTerm ((bnd.subst (substOne t)).rename Fin.succ)) := fun t => by
    simp only [BussForm.subst, PV1Term.subst, substOne, bitLenTerm_subst,
      pv1Term_subst_rename, pv1Term_rename_subst]
    congr 1; congr 1; congr 1; funext i; cases i using Fin.cases <;> rfl
  rwa [hleEq s₁, hleEq s₂] at hle

/-- General equality substitution for arbitrary formulas `φ : BussForm (ctx + 1)` (without any
`IsSigma1b` restriction!) is a derived rule of `FullS12ProofAx`. -/
theorem fullS12_eqSubst_any {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat}
    (φ : BussForm (ctx + 1)) (t₁ t₂ : PV1Term false ctx) :
    FullS12ProofAx Ax [.eq t₁ t₂, φ.subst (substOne t₁)] [φ.subst (substOne t₂)] ∧
    FullS12ProofAx Ax [.eq t₁ t₂, φ.subst (substOne t₂)] [φ.subst (substOne t₁)] := by
  suffices hgen : ∀ (n : Nat) {c : Nat} (ψ : BussForm (c + 1)) (s₁ s₂ : PV1Term false c),
      bussFormRank ψ ≤ n →
      FullS12ProofAx Ax [.eq s₁ s₂, ψ.subst (substOne s₁)] [ψ.subst (substOne s₂)] ∧
      FullS12ProofAx Ax [.eq s₁ s₂, ψ.subst (substOne s₂)] [ψ.subst (substOne s₁)] from
    hgen (bussFormRank φ) φ t₁ t₂ (Nat.le_refl _)
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro c ψ s₁ s₂ hr
      cases ψ with
      | bot => exact fullS12_eqSubst_atomic .bot rfl s₁ s₂
      | top => exact fullS12_eqSubst_atomic .top rfl s₁ s₂
      | eq u₁ u₂ => exact fullS12_eqSubst_atomic (.eq u₁ u₂) rfl s₁ s₂
      | le u₁ u₂ => exact fullS12_eqSubst_atomic (.le u₁ u₂) rfl s₁ s₂
      | neg χ =>
          obtain ⟨h12, h21⟩ := ih (bussFormRank χ) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
            χ s₁ s₂ (Nat.le_refl _)
          exact ⟨fullS12_eqSubst_neg_step h21, fullS12_eqSubst_neg_step h12⟩
      | conj χ₁ χ₂ =>
          have h1 := Nat.lt_of_le_of_lt (Nat.le_max_left (bussFormRank χ₁) (bussFormRank χ₂))
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
          have h2 := Nat.lt_of_le_of_lt (Nat.le_max_right (bussFormRank χ₁) (bussFormRank χ₂))
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
          obtain ⟨hφ1, hφ2⟩ := ih _ h1 χ₁ s₁ s₂ (Nat.le_refl _)
          obtain ⟨hψ1, hψ2⟩ := ih _ h2 χ₂ s₁ s₂ (Nat.le_refl _)
          exact ⟨fullS12_eqSubst_conj_step hφ1 hψ1, fullS12_eqSubst_conj_step hφ2 hψ2⟩
      | disj χ₁ χ₂ =>
          have h1 := Nat.lt_of_le_of_lt (Nat.le_max_left (bussFormRank χ₁) (bussFormRank χ₂))
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
          have h2 := Nat.lt_of_le_of_lt (Nat.le_max_right (bussFormRank χ₁) (bussFormRank χ₂))
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
          obtain ⟨hφ1, hφ2⟩ := ih _ h1 χ₁ s₁ s₂ (Nat.le_refl _)
          obtain ⟨hψ1, hψ2⟩ := ih _ h2 χ₂ s₁ s₂ (Nat.le_refl _)
          exact ⟨fullS12_eqSubst_disj_step hφ1 hψ1, fullS12_eqSubst_disj_step hφ2 hψ2⟩
      | impl χ₁ χ₂ =>
          have h1 := Nat.lt_of_le_of_lt (Nat.le_max_left (bussFormRank χ₁) (bussFormRank χ₂))
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
          have h2 := Nat.lt_of_le_of_lt (Nat.le_max_right (bussFormRank χ₁) (bussFormRank χ₂))
            (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
          obtain ⟨hφ1, hφ2⟩ := ih _ h1 χ₁ s₁ s₂ (Nat.le_refl _)
          obtain ⟨hψ1, hψ2⟩ := ih _ h2 χ₂ s₁ s₂ (Nat.le_refl _)
          exact ⟨fullS12_eqSubst_impl_step hφ2 hψ1, fullS12_eqSubst_impl_step hφ1 hψ2⟩
      | exB bnd χ =>
          have hbody := ih (bussFormRank χ) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
            (χ.rename (swap01 c)) (s₁.rename Fin.succ) (s₂.rename Fin.succ)
            (by rw [bussFormRank_rename])
          rw [bussForm_subst_swap01, bussForm_subst_swap01] at hbody
          have hle := fullS12_eqSubst_leBound (Ax := Ax) bnd s₁ s₂
          exact ⟨fullS12_eqSubst_exB_step hle.1 hbody.1, fullS12_eqSubst_exB_step hle.2 hbody.2⟩
      | allB bnd χ =>
          have hbody := ih (bussFormRank χ) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
            (χ.rename (swap01 c)) (s₁.rename Fin.succ) (s₂.rename Fin.succ)
            (by rw [bussFormRank_rename])
          rw [bussForm_subst_swap01, bussForm_subst_swap01] at hbody
          have hle := fullS12_eqSubst_leBound (Ax := Ax) bnd s₁ s₂
          exact ⟨fullS12_eqSubst_allB_step hle.2 hbody.1, fullS12_eqSubst_allB_step hle.1 hbody.2⟩
      | exSharp bnd χ =>
          have hbody := ih (bussFormRank χ) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
            (χ.rename (swap01 c)) (s₁.rename Fin.succ) (s₂.rename Fin.succ)
            (by rw [bussFormRank_rename])
          rw [bussForm_subst_swap01, bussForm_subst_swap01] at hbody
          have hle := fullS12_eqSubst_leSharpBound (Ax := Ax) bnd s₁ s₂
          exact ⟨fullS12_eqSubst_exSharp_step hle.1 hbody.1,
            fullS12_eqSubst_exSharp_step hle.2 hbody.2⟩
      | allSharp bnd χ =>
          have hbody := ih (bussFormRank χ) (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hr)
            (χ.rename (swap01 c)) (s₁.rename Fin.succ) (s₂.rename Fin.succ)
            (by rw [bussFormRank_rename])
          rw [bussForm_subst_swap01, bussForm_subst_swap01] at hbody
          have hle := fullS12_eqSubst_leSharpBound (Ax := Ax) bnd s₁ s₂
          exact ⟨fullS12_eqSubst_allSharp_step hle.2 hbody.1,
            fullS12_eqSubst_allSharp_step hle.1 hbody.2⟩

/-- Full first-order sequent calculus (`LKB`) over `FOForm` parameterized by an axiom family `Ax`,
with `Σ₁ᵇ`-`PIND`, both bounded and unbounded quantifiers (`exU`, `allU`), and completely
unrestricted first-order `cut`. -/
inductive FOS12Proof (Ax : ∀ ctx : Nat, BussForm ctx → Prop) :
    ∀ {ctx : Nat}, List (FOForm ctx) → List (FOForm ctx) → Prop
  | ax {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm ctx} :
      φ ∈ Γ → φ ∈ Δ → FOS12Proof Ax Γ Δ
  | basicAx {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : BussForm ctx} :
      Ax ctx φ → ofBussForm φ ∈ Δ → FOS12Proof Ax Γ Δ
  | botL {ctx : Nat} {Γ Δ : List (FOForm ctx)} :
      .bot ∈ Γ → FOS12Proof Ax Γ Δ
  | topR {ctx : Nat} {Γ Δ : List (FOForm ctx)} :
      .top ∈ Δ → FOS12Proof Ax Γ Δ
  | weaken {ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (FOForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      FOS12Proof Ax Γ₁ Δ₁ → FOS12Proof Ax Γ₂ Δ₂
  | eqRefl {ctx : Nat} {Γ Δ : List (FOForm ctx)} (t : PV1Term false ctx) :
      .eq t t ∈ Δ → FOS12Proof Ax Γ Δ
  | eqSubst {ctx : Nat} {Γ Δ : List (FOForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : FOForm (ctx + 1)) :
      IsFOSigma1b φ = true →
      FOS12Proof Ax (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ) (φ.subst (substOne t₂) :: Δ)
  | negL {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm ctx} :
      FOS12Proof Ax Γ (φ :: Δ) → FOS12Proof Ax (.neg φ :: Γ) Δ
  | negR {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm ctx} :
      FOS12Proof Ax (φ :: Γ) Δ → FOS12Proof Ax Γ (.neg φ :: Δ)
  | conjL {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      FOS12Proof Ax (φ :: ψ :: Γ) Δ → FOS12Proof Ax (.conj φ ψ :: Γ) Δ
  | conjR {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      FOS12Proof Ax Γ (φ :: Δ) → FOS12Proof Ax Γ (ψ :: Δ) →
      FOS12Proof Ax Γ (.conj φ ψ :: Δ)
  | disjL {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      FOS12Proof Ax (φ :: Γ) Δ → FOS12Proof Ax (ψ :: Γ) Δ →
      FOS12Proof Ax (.disj φ ψ :: Γ) Δ
  | disjR {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      FOS12Proof Ax Γ (φ :: ψ :: Δ) → FOS12Proof Ax Γ (.disj φ ψ :: Δ)
  | implL {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      FOS12Proof Ax Γ (φ :: Δ) → FOS12Proof Ax (ψ :: Γ) Δ →
      FOS12Proof Ax (.impl φ ψ :: Γ) Δ
  | implR {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      FOS12Proof Ax (φ :: Γ) (ψ :: Δ) → FOS12Proof Ax Γ (.impl φ ψ :: Δ)
  | cut {ctx : Nat} {Γ Δ : List (FOForm ctx)} (A : FOForm ctx) :
      FOS12Proof Ax Γ (A :: Δ) → FOS12Proof Ax (A :: Γ) Δ → FOS12Proof Ax Γ Δ
  | exBL {ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} :
      FOS12Proof Ax (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      FOS12Proof Ax (.exB t φ :: Γ) Δ
  | exBR {ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} (u : PV1Term false ctx) :
      FOS12Proof Ax Γ (.le u t :: Δ) → FOS12Proof Ax Γ (φ.subst (substOne u) :: Δ) →
      FOS12Proof Ax Γ (.exB t φ :: Δ)
  | allBL {ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} (u : PV1Term false ctx) :
      FOS12Proof Ax Γ (.le u t :: Δ) → FOS12Proof Ax (φ.subst (substOne u) :: Γ) Δ →
      FOS12Proof Ax (.allB t φ :: Γ) Δ
  | allBR {ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} :
      FOS12Proof Ax (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      FOS12Proof Ax Γ (.allB t φ :: Δ)
  | exSharpL {ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} :
      FOS12Proof Ax
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      FOS12Proof Ax (.exSharp t φ :: Γ) Δ
  | exSharpR {ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} (u : PV1Term false ctx) :
      FOS12Proof Ax Γ (.le u (bitLenTerm t) :: Δ) →
      FOS12Proof Ax Γ (φ.subst (substOne u) :: Δ) →
      FOS12Proof Ax Γ (.exSharp t φ :: Δ)
  | allSharpL {ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} (u : PV1Term false ctx) :
      FOS12Proof Ax Γ (.le u (bitLenTerm t) :: Δ) →
      FOS12Proof Ax (φ.subst (substOne u) :: Γ) Δ →
      FOS12Proof Ax (.allSharp t φ :: Γ) Δ
  | allSharpR {ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} :
      FOS12Proof Ax
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      FOS12Proof Ax Γ (.allSharp t φ :: Δ)
  | exUL {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm (ctx + 1)} :
      FOS12Proof Ax (φ :: Γ.map (·.rename Fin.succ)) (Δ.map (·.rename Fin.succ)) →
      FOS12Proof Ax (.exU φ :: Γ) Δ
  | exUR {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm (ctx + 1)}
      (u : PV1Term false ctx) :
      FOS12Proof Ax Γ (φ.subst (substOne u) :: Δ) → FOS12Proof Ax Γ (.exU φ :: Δ)
  | allUL {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm (ctx + 1)}
      (u : PV1Term false ctx) :
      FOS12Proof Ax (φ.subst (substOne u) :: Γ) Δ → FOS12Proof Ax (.allU φ :: Γ) Δ
  | allUR {ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm (ctx + 1)} :
      FOS12Proof Ax (Γ.map (·.rename Fin.succ)) (φ :: Δ.map (·.rename Fin.succ)) →
      FOS12Proof Ax Γ (.allU φ :: Δ)
  | pind {ctx : Nat} {Γ Δ : List (FOForm ctx)}
      (φ : FOForm (ctx + 1)) (t : PV1Term false ctx) :
      IsFOSigma1b φ = true →
      FOS12Proof Ax Γ (φ.subst (substOne zeroTerm) :: Δ) →
      FOS12Proof Ax
        (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      FOS12Proof Ax Γ (φ.subst (substOne t) :: Δ)

private theorem map_ofBussForm_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (l : List (BussForm c₁)) :
    (l.map (·.rename r)).map ofBussForm = (l.map ofBussForm).map (·.rename r) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro φ _
  exact ofBussForm_rename r φ

/-- Every bounded `FullS12ProofAx Ax` derivation embeds directly into first-order `FOS12Proof Ax`. -/
theorem fullS12_to_foS12 {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat}
    {Γ Δ : List (BussForm ctx)} (π : FullS12ProofAx Ax Γ Δ) :
    FOS12Proof Ax (Γ.map ofBussForm) (Δ.map ofBussForm) := by
  induction π with
  | ax h1 h2 => exact .ax (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
  | basicAx hax hm => exact .basicAx hax (List.mem_map_of_mem hm)
  | botL h => exact .botL (by simpa [ofBussForm] using List.mem_map_of_mem (f := ofBussForm) h)
  | topR h => exact .topR (by simpa [ofBussForm] using List.mem_map_of_mem (f := ofBussForm) h)
  | weaken hΓ hΔ _ ih =>
      exact .weaken
        (fun γ hγ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hγ; heq ▸ List.mem_map_of_mem (hΓ φ hφ))
        (fun δ hδ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hδ; heq ▸ List.mem_map_of_mem (hΔ φ hφ))
        ih
  | eqRefl t h =>
      exact .eqRefl t (by simpa [ofBussForm] using List.mem_map_of_mem (f := ofBussForm) h)
  | eqSubst t₁ t₂ φ hφ =>
      simpa only [List.map_cons, ofBussForm, ofBussForm_subst] using
        FOS12Proof.eqSubst (Ax := Ax) t₁ t₂ (ofBussForm φ) (by rwa [isFOSigma1b_ofBussForm])
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ ih => exact .implR ih
  | cut A _ _ ih1 ih2 => exact .cut (ofBussForm A) ih1 ih2
  | exBL _ ih =>
      simp only [List.map_cons, ofBussForm, map_ofBussForm_rename] at ih ⊢
      exact .exBL ih
  | exBR u _ _ ih1 ih2 =>
      simp only [List.map_cons, ofBussForm, ofBussForm_subst] at ih1 ih2 ⊢
      exact .exBR u ih1 ih2
  | allBL u _ _ ih1 ih2 =>
      simp only [List.map_cons, ofBussForm, ofBussForm_subst] at ih1 ih2 ⊢
      exact .allBL u ih1 ih2
  | allBR _ ih =>
      simp only [List.map_cons, ofBussForm, map_ofBussForm_rename] at ih ⊢
      exact .allBR ih
  | exSharpL _ ih =>
      simp only [List.map_cons, ofBussForm, map_ofBussForm_rename] at ih ⊢
      exact .exSharpL ih
  | exSharpR u _ _ ih1 ih2 =>
      simp only [List.map_cons, ofBussForm, ofBussForm_subst] at ih1 ih2 ⊢
      exact .exSharpR u ih1 ih2
  | allSharpL u _ _ ih1 ih2 =>
      simp only [List.map_cons, ofBussForm, ofBussForm_subst] at ih1 ih2 ⊢
      exact .allSharpL u ih1 ih2
  | allSharpR _ ih =>
      simp only [List.map_cons, ofBussForm, map_ofBussForm_rename] at ih ⊢
      exact .allSharpR ih
  | pind φ t hφ _ _ ih1 ih2 =>
      simp only [List.map_cons, ofBussForm_subst, map_ofBussForm_rename] at ih1 ih2 ⊢
      exact .pind (ofBussForm φ) t (by rwa [isFOSigma1b_ofBussForm]) ih1 ih2

/-- Anchored formula predicate for Gentzen–Buss free-cut elimination: every principal formula of
`Ax` (`Σ₀ᵇ`), `eqRefl`, `eqSubst`, `botL`, `topR`, and `Σ₁ᵇ`-`PIND` satisfies `IsFOSigma1b`. -/
def AnchoredFOForm {ctx : Nat} (A : FOForm ctx) : Bool :=
  IsFOSigma1b A

/-- Free-cut predicate: a cut on `A` is free when `A` is not anchored (`IsFOSigma1b A = false`). -/
def IsFreeCutFO {ctx : Nat} (A : FOForm ctx) : Bool :=
  !IsFOSigma1b A

/-- Rank- and height-bounded first-order `S¹₂` derivations: every cut formula `A` is either
anchored (`IsFOSigma1b A = true`) or has `foFormRank A < r`; `h` bounds the derivation height.
At `r = 0`, every cut is anchored (free-cut-free). -/
inductive BoundedFOS12Proof (Ax : ∀ ctx : Nat, BussForm ctx → Prop) :
    Nat → Nat → ∀ {ctx : Nat}, List (FOForm ctx) → List (FOForm ctx) → Prop
  | ax {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm ctx} :
      φ ∈ Γ → φ ∈ Δ → BoundedFOS12Proof Ax r h Γ Δ
  | basicAx {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : BussForm ctx} :
      Ax ctx φ → ofBussForm φ ∈ Δ → BoundedFOS12Proof Ax r h Γ Δ
  | botL {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} :
      .bot ∈ Γ → BoundedFOS12Proof Ax r h Γ Δ
  | topR {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} :
      .top ∈ Δ → BoundedFOS12Proof Ax r h Γ Δ
  | weaken {r h ctx : Nat} {Γ₁ Γ₂ Δ₁ Δ₂ : List (FOForm ctx)} :
      (∀ γ ∈ Γ₁, γ ∈ Γ₂) → (∀ δ ∈ Δ₁, δ ∈ Δ₂) →
      BoundedFOS12Proof Ax r h Γ₁ Δ₁ → BoundedFOS12Proof Ax r (h + 1) Γ₂ Δ₂
  | eqRefl {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} (t : PV1Term false ctx) :
      .eq t t ∈ Δ → BoundedFOS12Proof Ax r h Γ Δ
  | eqSubst {r h ctx : Nat} {Γ Δ : List (FOForm ctx)}
      (t₁ t₂ : PV1Term false ctx) (φ : FOForm (ctx + 1)) :
      IsFOSigma1b φ = true →
      BoundedFOS12Proof Ax r h (.eq t₁ t₂ :: φ.subst (substOne t₁) :: Γ)
        (φ.subst (substOne t₂) :: Δ)
  | negL {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm ctx} :
      BoundedFOS12Proof Ax r h Γ (φ :: Δ) → BoundedFOS12Proof Ax r (h + 1) (.neg φ :: Γ) Δ
  | negR {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm ctx} :
      BoundedFOS12Proof Ax r h (φ :: Γ) Δ → BoundedFOS12Proof Ax r (h + 1) Γ (.neg φ :: Δ)
  | conjL {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      BoundedFOS12Proof Ax r h (φ :: ψ :: Γ) Δ →
      BoundedFOS12Proof Ax r (h + 1) (.conj φ ψ :: Γ) Δ
  | conjR {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      BoundedFOS12Proof Ax r h Γ (φ :: Δ) → BoundedFOS12Proof Ax r h Γ (ψ :: Δ) →
      BoundedFOS12Proof Ax r (h + 1) Γ (.conj φ ψ :: Δ)
  | disjL {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      BoundedFOS12Proof Ax r h (φ :: Γ) Δ → BoundedFOS12Proof Ax r h (ψ :: Γ) Δ →
      BoundedFOS12Proof Ax r (h + 1) (.disj φ ψ :: Γ) Δ
  | disjR {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      BoundedFOS12Proof Ax r h Γ (φ :: ψ :: Δ) →
      BoundedFOS12Proof Ax r (h + 1) Γ (.disj φ ψ :: Δ)
  | implL {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      BoundedFOS12Proof Ax r h Γ (φ :: Δ) → BoundedFOS12Proof Ax r h (ψ :: Γ) Δ →
      BoundedFOS12Proof Ax r (h + 1) (.impl φ ψ :: Γ) Δ
  | implR {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx} :
      BoundedFOS12Proof Ax r h (φ :: Γ) (ψ :: Δ) →
      BoundedFOS12Proof Ax r (h + 1) Γ (.impl φ ψ :: Δ)
  | cut {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} (A : FOForm ctx) :
      (IsFOSigma1b A = true ∨ foFormRank A < r) →
      BoundedFOS12Proof Ax r h Γ (A :: Δ) → BoundedFOS12Proof Ax r h (A :: Γ) Δ →
      BoundedFOS12Proof Ax r (h + 1) Γ Δ
  | exBL {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} :
      BoundedFOS12Proof Ax r h
        (.le (.var 0) (t.rename Fin.succ) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      BoundedFOS12Proof Ax r (h + 1) (.exB t φ :: Γ) Δ
  | exBR {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} (u : PV1Term false ctx) :
      BoundedFOS12Proof Ax r h Γ (.le u t :: Δ) →
      BoundedFOS12Proof Ax r h Γ (φ.subst (substOne u) :: Δ) →
      BoundedFOS12Proof Ax r (h + 1) Γ (.exB t φ :: Δ)
  | allBL {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} (u : PV1Term false ctx) :
      BoundedFOS12Proof Ax r h Γ (.le u t :: Δ) →
      BoundedFOS12Proof Ax r h (φ.subst (substOne u) :: Γ) Δ →
      BoundedFOS12Proof Ax r (h + 1) (.allB t φ :: Γ) Δ
  | allBR {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} :
      BoundedFOS12Proof Ax r h
        (.le (.var 0) (t.rename Fin.succ) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      BoundedFOS12Proof Ax r (h + 1) Γ (.allB t φ :: Δ)
  | exSharpL {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} :
      BoundedFOS12Proof Ax r h
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: φ :: Γ.map (·.rename Fin.succ))
        (Δ.map (·.rename Fin.succ)) →
      BoundedFOS12Proof Ax r (h + 1) (.exSharp t φ :: Γ) Δ
  | exSharpR {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} (u : PV1Term false ctx) :
      BoundedFOS12Proof Ax r h Γ (.le u (bitLenTerm t) :: Δ) →
      BoundedFOS12Proof Ax r h Γ (φ.subst (substOne u) :: Δ) →
      BoundedFOS12Proof Ax r (h + 1) Γ (.exSharp t φ :: Δ)
  | allSharpL {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} (u : PV1Term false ctx) :
      BoundedFOS12Proof Ax r h Γ (.le u (bitLenTerm t) :: Δ) →
      BoundedFOS12Proof Ax r h (φ.subst (substOne u) :: Γ) Δ →
      BoundedFOS12Proof Ax r (h + 1) (.allSharp t φ :: Γ) Δ
  | allSharpR {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx}
      {φ : FOForm (ctx + 1)} :
      BoundedFOS12Proof Ax r h
        (.le (.var 0) (bitLenTerm (t.rename Fin.succ)) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      BoundedFOS12Proof Ax r (h + 1) Γ (.allSharp t φ :: Δ)
  | exUL {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm (ctx + 1)} :
      BoundedFOS12Proof Ax r h (φ :: Γ.map (·.rename Fin.succ)) (Δ.map (·.rename Fin.succ)) →
      BoundedFOS12Proof Ax r (h + 1) (.exU φ :: Γ) Δ
  | exUR {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm (ctx + 1)}
      (u : PV1Term false ctx) :
      BoundedFOS12Proof Ax r h Γ (φ.subst (substOne u) :: Δ) →
      BoundedFOS12Proof Ax r (h + 1) Γ (.exU φ :: Δ)
  | allUL {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm (ctx + 1)}
      (u : PV1Term false ctx) :
      BoundedFOS12Proof Ax r h (φ.subst (substOne u) :: Γ) Δ →
      BoundedFOS12Proof Ax r (h + 1) (.allU φ :: Γ) Δ
  | allUR {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} {φ : FOForm (ctx + 1)} :
      BoundedFOS12Proof Ax r h (Γ.map (·.rename Fin.succ)) (φ :: Δ.map (·.rename Fin.succ)) →
      BoundedFOS12Proof Ax r (h + 1) Γ (.allU φ :: Δ)
  | pind {r h ctx : Nat} {Γ Δ : List (FOForm ctx)}
      (φ : FOForm (ctx + 1)) (t : PV1Term false ctx) :
      IsFOSigma1b φ = true →
      BoundedFOS12Proof Ax r h Γ (φ.subst (substOne zeroTerm) :: Δ) →
      BoundedFOS12Proof Ax r h
        (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
        (φ :: Δ.map (·.rename Fin.succ)) →
      BoundedFOS12Proof Ax r (h + 1) Γ (φ.subst (substOne t) :: Δ)

/-! ## Section 3: Classical Gentzen–Buss Free-Cut Elimination (`FullS12Proof` & `FOS12Proof`) -/

/-- Single-step height lift `h → h + 1` for `BoundedFOS12Proof`. -/
private theorem BoundedFOS12Proof.succ_height {Ax : ∀ ctx, BussForm ctx → Prop} {r h ctx : Nat}
    {Γ Δ : List (FOForm ctx)} (π : BoundedFOS12Proof Ax r h Γ Δ) :
    BoundedFOS12Proof Ax r (h + 1) Γ Δ :=
  .weaken (fun _ h => h) (fun _ h => h) π

/-- Height monotonicity for `BoundedFOS12Proof`: any derivation of height `h` is also valid at any
height `h' ≥ h`. -/
theorem BoundedFOS12Proof.mono_height {Ax : ∀ ctx, BussForm ctx → Prop} {r h h' ctx : Nat}
    {Γ Δ : List (FOForm ctx)} (hle : h ≤ h') (π : BoundedFOS12Proof Ax r h Γ Δ) :
    BoundedFOS12Proof Ax r h' Γ Δ := by
  induction hle with
  | refl => exact π
  | step _ ih => exact ih.succ_height

/-- Rank monotonicity for `BoundedFOS12Proof`: raising the free-cut rank bound `r ≤ r'` preserves
derivability at the same height. -/
theorem BoundedFOS12Proof.mono_rank {Ax : ∀ ctx, BussForm ctx → Prop} {r r' h ctx : Nat}
    {Γ Δ : List (FOForm ctx)} (hle : r ≤ r') (π : BoundedFOS12Proof Ax r h Γ Δ) :
    BoundedFOS12Proof Ax r' h Γ Δ := by
  induction π with
  | ax h1 h2 => exact .ax h1 h2
  | basicAx hax hm => exact .basicAx hax hm
  | botL h => exact .botL h
  | topR h => exact .topR h
  | weaken hΓ hΔ _ ih => exact .weaken hΓ hΔ ih
  | eqRefl t h => exact .eqRefl t h
  | eqSubst t₁ t₂ φ hφ => exact .eqSubst t₁ t₂ φ hφ
  | negL _ ih => exact .negL ih
  | negR _ ih => exact .negR ih
  | conjL _ ih => exact .conjL ih
  | conjR _ _ ih1 ih2 => exact .conjR ih1 ih2
  | disjL _ _ ih1 ih2 => exact .disjL ih1 ih2
  | disjR _ ih => exact .disjR ih
  | implL _ _ ih1 ih2 => exact .implL ih1 ih2
  | implR _ ih => exact .implR ih
  | cut A hA _ _ ih1 ih2 =>
      exact .cut A (hA.elim Or.inl (fun hlt => Or.inr (Nat.lt_of_lt_of_le hlt hle))) ih1 ih2
  | exBL _ ih => exact .exBL ih
  | exBR u _ _ ih1 ih2 => exact .exBR u ih1 ih2
  | allBL u _ _ ih1 ih2 => exact .allBL u ih1 ih2
  | allBR _ ih => exact .allBR ih
  | exSharpL _ ih => exact .exSharpL ih
  | exSharpR u _ _ ih1 ih2 => exact .exSharpR u ih1 ih2
  | allSharpL u _ _ ih1 ih2 => exact .allSharpL u ih1 ih2
  | allSharpR _ ih => exact .allSharpR ih
  | exUL _ ih => exact .exUL ih
  | exUR u _ ih => exact .exUR u ih
  | allUL u _ ih => exact .allUL u ih
  | allUR _ ih => exact .allUR ih
  | pind φ t hφ _ _ ih1 ih2 => exact .pind φ t hφ ih1 ih2

/-- Every unrestricted `FOS12Proof Ax Γ Δ` admits finite free-cut rank and height bounds. -/
theorem foS12_to_bounded {Ax : ∀ ctx, BussForm ctx → Prop} {ctx : Nat}
    {Γ Δ : List (FOForm ctx)} (π : FOS12Proof Ax Γ Δ) :
    ∃ r h, BoundedFOS12Proof Ax r h Γ Δ := by
  induction π with
  | ax h1 h2 => exact ⟨0, 0, .ax h1 h2⟩
  | basicAx hax hm => exact ⟨0, 0, .basicAx hax hm⟩
  | botL h => exact ⟨0, 0, .botL h⟩
  | topR h => exact ⟨0, 0, .topR h⟩
  | eqRefl t h => exact ⟨0, 0, .eqRefl t h⟩
  | eqSubst t₁ t₂ φ hφ => exact ⟨0, 0, .eqSubst t₁ t₂ φ hφ⟩
  | weaken hΓ hΔ _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .weaken hΓ hΔ d⟩
  | negL _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .negL d⟩
  | negR _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .negR d⟩
  | conjL _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .conjL d⟩
  | conjR _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .conjR
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | disjL _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .disjL
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | disjR _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .disjR d⟩
  | implL _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .implL
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | implR _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .implR d⟩
  | cut A _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      let r := max (max r₁ r₂) (foFormRank A + 1)
      exact ⟨r, max h₁ h₂ + 1, .cut A (Or.inr (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)))
        ((d₁.mono_rank (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))).mono_height
          (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))).mono_height
          (Nat.le_max_right _ _))⟩
  | exBL _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .exBL d⟩
  | exBR u _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .exBR u
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | allBL u _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .allBL u
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | allBR _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .allBR d⟩
  | exSharpL _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .exSharpL d⟩
  | exSharpR u _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .exSharpR u
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | allSharpL u _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .allSharpL u
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩
  | allSharpR _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .allSharpR d⟩
  | exUL _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .exUL d⟩
  | exUR u _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .exUR u d⟩
  | allUL u _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .allUL u d⟩
  | allUR _ ih => obtain ⟨r, h, d⟩ := ih; exact ⟨r, h + 1, .allUR d⟩
  | pind φ t hφ _ _ ih1 ih2 =>
      obtain ⟨r₁, h₁, d₁⟩ := ih1; obtain ⟨r₂, h₂, d₂⟩ := ih2
      exact ⟨max r₁ r₂, max h₁ h₂ + 1, .pind φ t hφ
        ((d₁.mono_rank (Nat.le_max_left _ _)).mono_height (Nat.le_max_left _ _))
        ((d₂.mono_rank (Nat.le_max_right _ _)).mono_height (Nat.le_max_right _ _))⟩

private theorem map_foForm_subst_lift_rename {c₁ c₂ : Nat}
    (σ : Fin c₁ → PV1Term false c₂) (l : List (FOForm c₁)) :
    (l.map (·.rename Fin.succ)).map (·.subst (liftSubst σ)) =
      (l.map (·.subst σ)).map (·.rename Fin.succ) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro φ _
  exact foForm_subst_liftSubst_rename_succ σ φ

/-- Height- and rank-preserving simultaneous term substitution on `BoundedFOS12Proof`. -/
theorem BoundedFOS12Proof.subst {Ax : ∀ ctx, BussForm ctx → Prop} (hAx : BasicAxSpec Ax)
    {r h c₁ c₂ : Nat} (σ : Fin c₁ → PV1Term false c₂) {Γ Δ : List (FOForm c₁)}
    (π : BoundedFOS12Proof Ax r h Γ Δ) :
    BoundedFOS12Proof Ax r h (Γ.map (·.subst σ)) (Δ.map (·.subst σ)) := by
  induction π generalizing c₂ with
  | ax h1 h2 => exact .ax (List.mem_map_of_mem h1) (List.mem_map_of_mem h2)
  | basicAx hax hm =>
      exact .basicAx (hAx.subst σ hax)
        (by rw [ofBussForm_subst]; exact List.mem_map_of_mem hm)
  | botL h =>
      exact .botL (by simpa [FOForm.subst] using List.mem_map_of_mem (f := (·.subst σ)) h)
  | topR h =>
      exact .topR (by simpa [FOForm.subst] using List.mem_map_of_mem (f := (·.subst σ)) h)
  | weaken hΓ hΔ _ ih =>
      exact .weaken
        (fun γ hγ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hγ; heq ▸ List.mem_map_of_mem (hΓ φ hφ))
        (fun δ hδ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hδ; heq ▸ List.mem_map_of_mem (hΔ φ hφ))
        (ih σ)
  | eqRefl t h =>
      exact .eqRefl (t.subst σ)
        (by simpa [FOForm.subst] using List.mem_map_of_mem (f := (·.subst σ)) h)
  | eqSubst t₁ t₂ φ hφ =>
      simp only [List.map_cons, FOForm.subst, foForm_subst_substOne]
      exact .eqSubst (t₁.subst σ) (t₂.subst σ) (φ.subst (liftSubst σ))
        (by rwa [isFOSigma1b_subst])
  | negL _ ih => exact .negL (ih σ)
  | negR _ ih => exact .negR (ih σ)
  | conjL _ ih => exact .conjL (ih σ)
  | conjR _ _ ih1 ih2 => exact .conjR (ih1 σ) (ih2 σ)
  | disjL _ _ ih1 ih2 => exact .disjL (ih1 σ) (ih2 σ)
  | disjR _ ih => exact .disjR (ih σ)
  | implL _ _ ih1 ih2 => exact .implL (ih1 σ) (ih2 σ)
  | implR _ ih => exact .implR (ih σ)
  | cut A hA _ _ ih1 ih2 =>
      exact .cut (A.subst σ) (by simpa only [isFOSigma1b_subst, foFormRank_subst] using hA)
        (ih1 σ) (ih2 σ)
  | exBL _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, FOForm.subst, PV1Term.subst, liftSubst,
        pv1Term_subst_liftSubst_rename_succ, map_foForm_subst_lift_rename] at hsub ⊢
      exact .exBL hsub
  | exBR u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, FOForm.subst, foForm_subst_substOne] at h1 h2 ⊢
      exact .exBR (u.subst σ) h1 h2
  | allBL u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, FOForm.subst, foForm_subst_substOne] at h1 h2 ⊢
      exact .allBL (u.subst σ) h1 h2
  | allBR _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, FOForm.subst, PV1Term.subst, liftSubst,
        pv1Term_subst_liftSubst_rename_succ, map_foForm_subst_lift_rename] at hsub ⊢
      exact .allBR hsub
  | exSharpL _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, FOForm.subst, PV1Term.subst, liftSubst, bitLenTerm_subst,
        pv1Term_subst_liftSubst_rename_succ, map_foForm_subst_lift_rename] at hsub ⊢
      exact .exSharpL hsub
  | exSharpR u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, FOForm.subst, bitLenTerm_subst, foForm_subst_substOne] at h1 h2 ⊢
      exact .exSharpR (u.subst σ) h1 h2
  | allSharpL u _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 σ
      simp only [List.map_cons, FOForm.subst, bitLenTerm_subst, foForm_subst_substOne] at h1 h2 ⊢
      exact .allSharpL (u.subst σ) h1 h2
  | allSharpR _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, FOForm.subst, PV1Term.subst, liftSubst, bitLenTerm_subst,
        pv1Term_subst_liftSubst_rename_succ, map_foForm_subst_lift_rename] at hsub ⊢
      exact .allSharpR hsub
  | exUL _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, FOForm.subst, map_foForm_subst_lift_rename] at hsub ⊢
      exact .exUL hsub
  | exUR u _ ih =>
      have h1 := ih σ
      simp only [List.map_cons, FOForm.subst, foForm_subst_substOne] at h1 ⊢
      exact .exUR (u.subst σ) h1
  | allUL u _ ih =>
      have h1 := ih σ
      simp only [List.map_cons, FOForm.subst, foForm_subst_substOne] at h1 ⊢
      exact .allUL (u.subst σ) h1
  | allUR _ ih =>
      have hsub := ih (liftSubst σ)
      simp only [List.map_cons, FOForm.subst, map_foForm_subst_lift_rename] at hsub ⊢
      exact .allUR hsub
  | pind φ t hφ _ _ ih1 ih2 =>
      have h1 := ih1 σ; have h2 := ih2 (liftSubst σ)
      simp only [List.map_cons, foForm_subst_substOne, zeroTerm_subst] at h1 ⊢
      simp only [List.map_cons, foForm_subst_substZeroInPlace, halfTerm_subst,
        PV1Term.subst, liftSubst, map_foForm_subst_lift_rename] at h2
      exact .pind (φ.subst (liftSubst σ)) (t.subst σ) (by rwa [isFOSigma1b_subst]) h1 h2

/-- Height- and rank-preserving variable renaming on `BoundedFOS12Proof`. -/
theorem BoundedFOS12Proof.rename {Ax : ∀ ctx, BussForm ctx → Prop} (hAx : BasicAxSpec Ax)
    {r h c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂) {Γ Δ : List (FOForm c₁)}
    (π : BoundedFOS12Proof Ax r h Γ Δ) :
    BoundedFOS12Proof Ax r h (Γ.map (·.rename ren)) (Δ.map (·.rename ren)) := by
  have h1 := π.subst hAx (fun i => .var (ren i))
  simpa only [foForm_subst_of_rename] using h1

/-- Existential height wrapper for `BoundedFOS12Proof Ax r`: `Γ ⇒ Δ` is derivable with all free
cuts of rank `< r`. -/
def HasFOS12Bound (Ax : ∀ ctx, BussForm ctx → Prop) (r : Nat) {ctx : Nat}
    (Γ Δ : List (FOForm ctx)) : Prop :=
  ∃ h, BoundedFOS12Proof Ax r h Γ Δ

private theorem HasFOS12Bound.weaken {Ax : ∀ ctx, BussForm ctx → Prop} {r ctx : Nat}
    {Γ₁ Γ₂ Δ₁ Δ₂ : List (FOForm ctx)}
    (hΓ : ∀ γ ∈ Γ₁, γ ∈ Γ₂) (hΔ : ∀ δ ∈ Δ₁, δ ∈ Δ₂)
    (d : HasFOS12Bound Ax r Γ₁ Δ₁) : HasFOS12Bound Ax r Γ₂ Δ₂ := by
  obtain ⟨h, p⟩ := d; exact ⟨h + 1, .weaken hΓ hΔ p⟩

private theorem HasFOS12Bound.cut {Ax : ∀ ctx, BussForm ctx → Prop} {r ctx : Nat}
    {Γ Δ : List (FOForm ctx)} (A : FOForm ctx)
    (hA : IsFOSigma1b A = true ∨ foFormRank A < r)
    (d₁ : HasFOS12Bound Ax r Γ (A :: Δ)) (d₂ : HasFOS12Bound Ax r (A :: Γ) Δ) :
    HasFOS12Bound Ax r Γ Δ := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .cut A hA (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasFOS12Bound.conjR {Ax : ∀ ctx, BussForm ctx → Prop} {r ctx : Nat}
    {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx}
    (d₁ : HasFOS12Bound Ax r Γ (φ :: Δ)) (d₂ : HasFOS12Bound Ax r Γ (ψ :: Δ)) :
    HasFOS12Bound Ax r Γ (.conj φ ψ :: Δ) := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .conjR (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasFOS12Bound.disjL {Ax : ∀ ctx, BussForm ctx → Prop} {r ctx : Nat}
    {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx}
    (d₁ : HasFOS12Bound Ax r (φ :: Γ) Δ) (d₂ : HasFOS12Bound Ax r (ψ :: Γ) Δ) :
    HasFOS12Bound Ax r (.disj φ ψ :: Γ) Δ := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .disjL (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasFOS12Bound.implL {Ax : ∀ ctx, BussForm ctx → Prop} {r ctx : Nat}
    {Γ Δ : List (FOForm ctx)} {φ ψ : FOForm ctx}
    (d₁ : HasFOS12Bound Ax r Γ (φ :: Δ)) (d₂ : HasFOS12Bound Ax r (ψ :: Γ) Δ) :
    HasFOS12Bound Ax r (.impl φ ψ :: Γ) Δ := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .implL (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasFOS12Bound.exBR {Ax : ∀ ctx, BussForm ctx → Prop} {r ctx : Nat}
    {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx} {φ : FOForm (ctx + 1)}
    (u : PV1Term false ctx) (d₁ : HasFOS12Bound Ax r Γ (.le u t :: Δ))
    (d₂ : HasFOS12Bound Ax r Γ (φ.subst (substOne u) :: Δ)) :
    HasFOS12Bound Ax r Γ (.exB t φ :: Δ) := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .exBR u (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasFOS12Bound.allBL {Ax : ∀ ctx, BussForm ctx → Prop} {r ctx : Nat}
    {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx} {φ : FOForm (ctx + 1)}
    (u : PV1Term false ctx) (d₁ : HasFOS12Bound Ax r Γ (.le u t :: Δ))
    (d₂ : HasFOS12Bound Ax r (φ.subst (substOne u) :: Γ) Δ) :
    HasFOS12Bound Ax r (.allB t φ :: Γ) Δ := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .allBL u (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasFOS12Bound.exSharpR {Ax : ∀ ctx, BussForm ctx → Prop} {r ctx : Nat}
    {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx} {φ : FOForm (ctx + 1)}
    (u : PV1Term false ctx) (d₁ : HasFOS12Bound Ax r Γ (.le u (bitLenTerm t) :: Δ))
    (d₂ : HasFOS12Bound Ax r Γ (φ.subst (substOne u) :: Δ)) :
    HasFOS12Bound Ax r Γ (.exSharp t φ :: Δ) := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .exSharpR u (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasFOS12Bound.allSharpL {Ax : ∀ ctx, BussForm ctx → Prop} {r ctx : Nat}
    {Γ Δ : List (FOForm ctx)} {t : PV1Term false ctx} {φ : FOForm (ctx + 1)}
    (u : PV1Term false ctx) (d₁ : HasFOS12Bound Ax r Γ (.le u (bitLenTerm t) :: Δ))
    (d₂ : HasFOS12Bound Ax r (φ.subst (substOne u) :: Γ) Δ) :
    HasFOS12Bound Ax r (.allSharp t φ :: Γ) Δ := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .allSharpL u (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem HasFOS12Bound.pind {Ax : ∀ ctx, BussForm ctx → Prop} {r ctx : Nat}
    {Γ Δ : List (FOForm ctx)} (φ : FOForm (ctx + 1)) (t : PV1Term false ctx)
    (hφ : IsFOSigma1b φ = true)
    (d₁ : HasFOS12Bound Ax r Γ (φ.subst (substOne zeroTerm) :: Δ))
    (d₂ : HasFOS12Bound Ax r
      (φ.subst (substZeroInPlace (halfTerm (.var 0))) :: Γ.map (·.rename Fin.succ))
      (φ :: Δ.map (·.rename Fin.succ))) :
    HasFOS12Bound Ax r Γ (φ.subst (substOne t) :: Δ) := by
  obtain ⟨h₁, p₁⟩ := d₁; obtain ⟨h₂, p₂⟩ := d₂
  exact ⟨max h₁ h₂ + 1, .pind φ t hφ (p₁.mono_height (Nat.le_max_left _ _))
    (p₂.mono_height (Nat.le_max_right _ _))⟩

private theorem map_foForm_substOne_rename_succ {ctx : Nat} (u : PV1Term false ctx)
    (l : List (FOForm ctx)) :
    (l.map (·.rename Fin.succ)).map (·.subst (substOne u)) = l := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp only [List.map_cons, foForm_substOne_rename_succ, ih]

/-- Reduced right-introduction data for a principal free cut formula `A`, after eliminating all
side occurrences of `A` from the left derivation's premise(s). -/
private def RightIntroReduced (Ax : ∀ ctx, BussForm ctx → Prop) (r : Nat) {ctx : Nat}
    (Γ' Δ' : List (FOForm ctx)) : FOForm ctx → Prop
  | .bot | .top | .eq _ _ | .le _ _ => False
  | .neg φ => HasFOS12Bound Ax r (φ :: Γ') Δ'
  | .conj φ ψ => HasFOS12Bound Ax r Γ' (φ :: Δ') ∧ HasFOS12Bound Ax r Γ' (ψ :: Δ')
  | .disj φ ψ => HasFOS12Bound Ax r Γ' (φ :: ψ :: Δ')
  | .impl φ ψ => HasFOS12Bound Ax r (φ :: Γ') (ψ :: Δ')
  | .exB t φ => ∃ u : PV1Term false ctx,
      HasFOS12Bound Ax r Γ' (.le u t :: Δ') ∧ HasFOS12Bound Ax r Γ' (φ.subst (substOne u) :: Δ')
  | .allB t φ => ∀ u : PV1Term false ctx,
      HasFOS12Bound Ax r (.le u t :: Γ') (φ.subst (substOne u) :: Δ')
  | .exSharp t φ => ∃ u : PV1Term false ctx,
      HasFOS12Bound Ax r Γ' (.le u (bitLenTerm t) :: Δ') ∧
        HasFOS12Bound Ax r Γ' (φ.subst (substOne u) :: Δ')
  | .allSharp t φ => ∀ u : PV1Term false ctx,
      HasFOS12Bound Ax r (.le u (bitLenTerm t) :: Γ') (φ.subst (substOne u) :: Δ')
  | .exU φ => ∃ u : PV1Term false ctx, HasFOS12Bound Ax r Γ' (φ.subst (substOne u) :: Δ')
  | .allU φ => ∀ u : PV1Term false ctx, HasFOS12Bound Ax r Γ' (φ.subst (substOne u) :: Δ')

private abbrev MixIH (Ax : ∀ ctx, BussForm ctx → Prop) (r s : Nat) : Prop :=
  ∀ {c h₁' h₂' : Nat} {B : FOForm c},
    h₁' + h₂' < s → IsFOSigma1b B = false → foFormRank B = r →
    ∀ {G₁ D₁ G₂ D₂ G' D' : List (FOForm c)},
      BoundedFOS12Proof Ax r h₁' G₁ D₁ → BoundedFOS12Proof Ax r h₂' G₂ D₂ →
      (∀ γ ∈ G₁, γ ∈ G') → (∀ γ ∈ G₂, γ = B ∨ γ ∈ G') →
      (∀ δ ∈ D₁, δ = B ∨ δ ∈ D') → (∀ δ ∈ D₂, δ ∈ D') →
      HasFOS12Bound Ax r G' D'

private theorem mem_rename_of_mem {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂) {l₁ l₂ : List (FOForm c₁)}
    (h : ∀ x ∈ l₁, x ∈ l₂) : ∀ y ∈ l₁.map (·.rename ren), y ∈ l₂.map (·.rename ren) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact List.mem_map_of_mem (h x hx)

private theorem mem_rename_or_eq {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂) {A : FOForm c₁}
    {l₁ l₂ : List (FOForm c₁)} (h : ∀ x ∈ l₁, x = A ∨ x ∈ l₂) :
    ∀ y ∈ l₁.map (·.rename ren), y = A.rename ren ∨ y ∈ l₂.map (·.rename ren) := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  rcases h x hx with rfl | hmem
  · exact Or.inl rfl
  · exact Or.inr (List.mem_map_of_mem hmem)

private theorem lt_add_succ_r (a b : Nat) : a + b < a + (b + 1) :=
  Nat.add_lt_add_left (Nat.lt_succ_self b) a

private theorem lt_add_succ_l (a b : Nat) : a + b < (a + 1) + b :=
  Nat.add_lt_add_right (Nat.lt_succ_self a) b

/-- Right-side permutation and principal-principal reduction for classical Gentzen–Buss mix. -/
private theorem boundedFOS12_mix_right {Ax : ∀ ctx, BussForm ctx → Prop} (hAx : BasicAxSpec Ax)
    {r h₁ h₂ ctx : Nat} {A : FOForm ctx}
    (hA : IsFOSigma1b A = false) (hRank : foFormRank A = r)
    {Γ₁ Δ₁ Γ₂ Δ₂ Γ' Δ' : List (FOForm ctx)}
    (p₁ : BoundedFOS12Proof Ax r h₁ Γ₁ Δ₁) (p₂ : BoundedFOS12Proof Ax r h₂ Γ₂ Δ₂)
    (hΓ₁ : ∀ γ ∈ Γ₁, γ ∈ Γ') (hΓ₂ : ∀ γ ∈ Γ₂, γ = A ∨ γ ∈ Γ')
    (hΔ₁ : ∀ δ ∈ Δ₁, δ = A ∨ δ ∈ Δ') (hΔ₂ : ∀ δ ∈ Δ₂, δ ∈ Δ')
    (hIH : MixIH Ax r (h₁ + h₂))
    (hRight : RightIntroReduced Ax r Γ' Δ' A) :
    HasFOS12Bound Ax r Γ' Δ' := by
  cases p₂ with
  | ax hφΓ₂ hφΔ₂ =>
      rcases hΓ₂ _ hφΓ₂ with rfl | hmem
      · exact ⟨h₁ + 1, .weaken hΓ₁ (fun δ hδ => (hΔ₁ δ hδ).elim (fun h => h ▸ hΔ₂ _ hφΔ₂) id) p₁⟩
      · exact ⟨0, .ax hmem (hΔ₂ _ hφΔ₂)⟩
  | basicAx hax hm => exact ⟨0, .basicAx hax (hΔ₂ _ hm)⟩
  | botL hbot =>
      rcases hΓ₂ _ hbot with hEq | hmem
      · rw [← hEq] at hA; cases hA
      · exact ⟨0, .botL hmem⟩
  | topR htop => exact ⟨0, .topR (hΔ₂ _ htop)⟩
  | eqRefl t heq => exact ⟨0, .eqRefl t (hΔ₂ _ heq)⟩
  | eqSubst t₁ t₂ φ hφ =>
      have h1 : .eq t₁ t₂ ∈ Γ' := by
        rcases hΓ₂ _ List.mem_cons_self with hEq | hm
        · rw [← hEq] at hA; cases hA
        · exact hm
      have h2 : φ.subst (substOne t₁) ∈ Γ' := by
        rcases hΓ₂ _ (List.mem_cons_of_mem _ List.mem_cons_self) with hEq | hm
        · rw [← hEq, isFOSigma1b_subst] at hA; rw [hφ] at hA; cases hA
        · exact hm
      have h3 : φ.subst (substOne t₂) ∈ Δ' := hΔ₂ _ List.mem_cons_self
      exact ⟨1, .weaken
        (fun γ hγ => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
          rcases hγ with rfl | rfl <;> assumption)
        (fun δ hδ => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ; exact hδ ▸ h3)
        (.eqSubst (Γ := []) (Δ := []) t₁ t₂ φ hφ)⟩
  | weaken hSubΓ hSubΔ d₂ =>
      exact hIH (lt_add_succ_r _ _) hA hRank p₁ d₂ hΓ₁ (fun γ hγ => hΓ₂ γ (hSubΓ γ hγ)) hΔ₁
        (fun δ hδ => hΔ₂ δ (hSubΔ δ hδ))
  | cut B hB d₂a d₂b =>
      have ha := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂a hΓ₁ hΓ₂
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ m)))
      have hb := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂b
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        hΔ₁ hΔ₂
      exact ha.cut B hB hb
  | negR d₂ =>
      have hm := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        hΔ₁ (fun δ hδ => hΔ₂ δ (List.mem_cons_of_mem _ hδ))
      obtain ⟨h, p⟩ := hm
      exact ⟨h + 2, .weaken (fun _ h => h)
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΔ₂ _ List.mem_cons_self) id) (.negR p)⟩
  | conjR d₂a d₂b =>
      have ha := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂a hΓ₁ hΓ₂
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ (List.mem_cons_of_mem _ m))))
      have hb := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂b hΓ₁ hΓ₂
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ (List.mem_cons_of_mem _ m))))
      exact (ha.conjR hb).weaken (fun _ h => h)
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΔ₂ _ List.mem_cons_self) id)
  | disjR d₂ =>
      have hm := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂ hΓ₁ hΓ₂
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))))
        (fun δ hδ => by
          rcases List.mem_cons.mp hδ with rfl | m1
          · exact List.mem_cons_self
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ₂ _ (List.mem_cons_of_mem _ m2))))
      obtain ⟨h, p⟩ := hm
      exact ⟨h + 2, .weaken (fun _ h => h)
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΔ₂ _ List.mem_cons_self) id) (.disjR p)⟩
  | implR d₂ =>
      have hm := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ (List.mem_cons_of_mem _ m))))
      obtain ⟨h, p⟩ := hm
      exact ⟨h + 2, .weaken (fun _ h => h)
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΔ₂ _ List.mem_cons_self) id) (.implR p)⟩
  | exBR u d₂a d₂b =>
      have ha := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂a hΓ₁ hΓ₂
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ (List.mem_cons_of_mem _ m))))
      have hb := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂b hΓ₁ hΓ₂
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ (List.mem_cons_of_mem _ m))))
      exact (ha.exBR u hb).weaken (fun _ h => h)
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΔ₂ _ List.mem_cons_self) id)
  | allBR d₂ =>
      have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
      have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
      have hm := hIH (lt_add_succ_r _ _) hA' hR' (p₁.rename hAx Fin.succ) d₂
        (fun γ hγ => List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (mem_rename_or_eq Fin.succ hΓ₂ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        (fun δ hδ => (mem_rename_or_eq Fin.succ hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _
            (mem_rename_of_mem Fin.succ (fun x hx => hΔ₂ x (List.mem_cons_of_mem _ hx)) _ m)))
      obtain ⟨h, p⟩ := hm
      exact ⟨h + 2, .weaken (fun _ h => h)
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΔ₂ _ List.mem_cons_self) id) (.allBR p)⟩
  | exSharpR u d₂a d₂b =>
      have ha := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂a hΓ₁ hΓ₂
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ (List.mem_cons_of_mem _ m))))
      have hb := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂b hΓ₁ hΓ₂
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ (List.mem_cons_of_mem _ m))))
      exact (ha.exSharpR u hb).weaken (fun _ h => h)
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΔ₂ _ List.mem_cons_self) id)
  | allSharpR d₂ =>
      have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
      have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
      have hm := hIH (lt_add_succ_r _ _) hA' hR' (p₁.rename hAx Fin.succ) d₂
        (fun γ hγ => List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (mem_rename_or_eq Fin.succ hΓ₂ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        (fun δ hδ => (mem_rename_or_eq Fin.succ hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _
            (mem_rename_of_mem Fin.succ (fun x hx => hΔ₂ x (List.mem_cons_of_mem _ hx)) _ m)))
      obtain ⟨h, p⟩ := hm
      exact ⟨h + 2, .weaken (fun _ h => h)
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΔ₂ _ List.mem_cons_self) id) (.allSharpR p)⟩
  | exUR u d₂ =>
      have hm := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂ hΓ₁ hΓ₂
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ (List.mem_cons_of_mem _ m))))
      obtain ⟨h, p⟩ := hm
      exact ⟨h + 2, .weaken (fun _ h => h)
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΔ₂ _ List.mem_cons_self) id) (.exUR u p)⟩
  | allUR d₂ =>
      have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
      have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
      have hm := hIH (lt_add_succ_r _ _) hA' hR' (p₁.rename hAx Fin.succ) d₂
        (mem_rename_of_mem Fin.succ hΓ₁) (mem_rename_or_eq Fin.succ hΓ₂)
        (fun δ hδ => (mem_rename_or_eq Fin.succ hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _
            (mem_rename_of_mem Fin.succ (fun x hx => hΔ₂ x (List.mem_cons_of_mem _ hx)) _ m)))
      obtain ⟨h, p⟩ := hm
      exact ⟨h + 2, .weaken (fun _ h => h)
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΔ₂ _ List.mem_cons_self) id) (.allUR p)⟩
  | pind φ t hφ d₂Base d₂Step =>
      have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
      have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
      have hBase := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂Base hΓ₁ hΓ₂
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ (List.mem_cons_of_mem _ m))))
      have hStep := hIH (lt_add_succ_r _ _) hA' hR' (p₁.rename hAx Fin.succ) d₂Step
        (fun γ hγ => List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (mem_rename_or_eq Fin.succ hΓ₂ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        (fun δ hδ => (mem_rename_or_eq Fin.succ hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _
            (mem_rename_of_mem Fin.succ (fun x hx => hΔ₂ x (List.mem_cons_of_mem _ hx)) _ m)))
      exact (hBase.pind φ t hφ hStep).weaken (fun _ h => h)
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hΔ₂ _ List.mem_cons_self) id)
  | @negL _ _ Γ₂' _ φ d₂ =>
      have hm := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂ hΓ₁ (fun γ hγ => hΓ₂ γ (List.mem_cons_of_mem _ hγ))
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ m)))
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt : foFormRank φ < r := by rw [← hRank]; exact Nat.lt_succ_self _
        exact hm.cut φ (Or.inr hlt) hRight
      · obtain ⟨h, p⟩ := hm
        exact ⟨h + 2, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (fun _ h => h) (.negL p)⟩
  | @conjL _ _ Γ₂' _ φ ψ d₂ =>
      have hm := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂
        (fun γ hγ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ₁ γ hγ)))
        (fun γ hγ => by
          rcases List.mem_cons.mp hγ with rfl | m1
          · exact Or.inr List.mem_cons_self
          · rcases List.mem_cons.mp m1 with rfl | m2
            · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact (hΓ₂ _ (List.mem_cons_of_mem _ m2)).elim Or.inl
                (fun x => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))))
        hΔ₁ hΔ₂
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt1 : foFormRank φ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_succ_self _)
        have hlt2 : foFormRank ψ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_succ_self _)
        obtain ⟨dφ, dψ⟩ := hRight
        have dψW : HasFOS12Bound Ax r (φ :: Γ') (ψ :: Δ') :=
          dψ.weaken (fun γ hγ => List.mem_cons_of_mem φ hγ) (fun _ h => h)
        have hmSwap : HasFOS12Bound Ax r (ψ :: φ :: Γ') Δ' := hm.weaken
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | m1
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2))
          (fun _ h => h)
        exact dφ.cut φ (Or.inr hlt1) (dψW.cut ψ (Or.inr hlt2) hmSwap)
      · obtain ⟨h, p⟩ := hm
        exact ⟨h + 2, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (fun _ h => h) (.conjL p)⟩
  | @disjL _ _ Γ₂' _ φ ψ d₂a d₂b =>
      have ha := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂a
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        hΔ₁ hΔ₂
      have hb := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂b
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        hΔ₁ hΔ₂
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt1 : foFormRank φ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_succ_self _)
        have hlt2 : foFormRank ψ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_succ_self _)
        have haW : HasFOS12Bound Ax r (φ :: Γ') (ψ :: Δ') :=
          ha.weaken (fun _ h => h) (fun δ hδ => List.mem_cons_of_mem ψ hδ)
        exact (hRight.cut φ (Or.inr hlt1) haW).cut ψ (Or.inr hlt2) hb
      · exact (ha.disjL hb).weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (fun _ h => h)
  | @implL _ _ Γ₂' _ φ ψ d₂a d₂b =>
      have ha := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂a hΓ₁ (fun γ hγ => hΓ₂ γ (List.mem_cons_of_mem _ hγ))
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ m)))
      have hb := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂b
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        hΔ₁ hΔ₂
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt1 : foFormRank φ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_left _ _) (Nat.lt_succ_self _)
        have hlt2 : foFormRank ψ < r := by
          rw [← hRank]; exact Nat.lt_of_le_of_lt (Nat.le_max_right _ _) (Nat.lt_succ_self _)
        have haW : HasFOS12Bound Ax r Γ' (φ :: ψ :: Δ') := ha.weaken (fun _ h => h)
          (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
            (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
        exact (haW.cut φ (Or.inr hlt1) hRight).cut ψ (Or.inr hlt2) hb
      · exact (ha.implL hb).weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (fun _ h => h)
  | @exBL _ _ Γ₂' _ t φ d₂ =>
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        obtain ⟨u, dLe, dPhi⟩ := hRight
        have d₂Sub := d₂.subst hAx (substOne u)
        simp only [List.map_cons, FOForm.subst, PV1Term.subst, substOne,
          pv1Term_substOne_rename_succ, map_foForm_substOne_rename_succ] at d₂Sub
        have hBody := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂Sub
          (fun γ hγ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ₁ γ hγ)))
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | m1
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact (hΓ₂ _ (List.mem_cons_of_mem _ m2)).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))))
          hΔ₁ hΔ₂
        have hlt : foFormRank (φ.subst (substOne u)) < r := by
          rw [foFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        have dLeW : HasFOS12Bound Ax r (φ.subst (substOne u) :: Γ') (.le u t :: Δ') :=
          dLe.weaken (fun γ hγ => List.mem_cons_of_mem _ hγ) (fun _ h => h)
        have hBodySwap : HasFOS12Bound Ax r (.le u t :: φ.subst (substOne u) :: Γ') Δ' := hBody.weaken
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | m1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m2))
          (fun _ h => h)
        exact dPhi.cut _ (Or.inr hlt) (dLeW.cut (.le u t) (Or.inl rfl) hBodySwap)
      · have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
        have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
        have hm := hIH (lt_add_succ_r _ _) hA' hR' (p₁.rename hAx Fin.succ) d₂
          (fun γ hγ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΓ₁ γ hγ)))
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | m1
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact (mem_rename_or_eq Fin.succ (fun x hx => hΓ₂ x (List.mem_cons_of_mem _ hx)) _ m2).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))))
          (mem_rename_or_eq Fin.succ hΔ₁) (mem_rename_of_mem Fin.succ hΔ₂)
        obtain ⟨h, p⟩ := hm
        exact ⟨h + 2, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (fun _ h => h) (.exBL p)⟩
  | @allBL _ _ Γ₂' _ t φ u d₂a d₂b =>
      have ha := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂a hΓ₁ (fun γ hγ => hΓ₂ γ (List.mem_cons_of_mem _ hγ))
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ m)))
      have hb := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂b
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        hΔ₁ hΔ₂
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt : foFormRank (φ.subst (substOne u)) < r := by
          rw [foFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        have dBody := hRight u
        have haW : HasFOS12Bound Ax r Γ' (.le u t :: φ.subst (substOne u) :: Δ') :=
          ha.weaken (fun _ h => h)
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
        exact (haW.cut (.le u t) (Or.inl rfl) dBody).cut _ (Or.inr hlt) hb
      · exact (ha.allBL u hb).weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (fun _ h => h)
  | @exSharpL _ _ Γ₂' _ t φ d₂ =>
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        obtain ⟨u, dLe, dPhi⟩ := hRight
        have d₂Sub := d₂.subst hAx (substOne u)
        simp only [List.map_cons, FOForm.subst, PV1Term.subst, substOne, bitLenTerm_subst,
          pv1Term_substOne_rename_succ, map_foForm_substOne_rename_succ] at d₂Sub
        have hBody := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂Sub
          (fun γ hγ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ₁ γ hγ)))
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | m1
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact (hΓ₂ _ (List.mem_cons_of_mem _ m2)).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))))
          hΔ₁ hΔ₂
        have hlt : foFormRank (φ.subst (substOne u)) < r := by
          rw [foFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        have dLeW : HasFOS12Bound Ax r (φ.subst (substOne u) :: Γ') (.le u (bitLenTerm t) :: Δ') :=
          dLe.weaken (fun γ hγ => List.mem_cons_of_mem _ hγ) (fun _ h => h)
        exact dPhi.cut _ (Or.inr hlt) (dLeW.cut (.le u (bitLenTerm t)) (Or.inl rfl) hBody)
      · have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
        have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
        have hm := hIH (lt_add_succ_r _ _) hA' hR' (p₁.rename hAx Fin.succ) d₂
          (fun γ hγ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΓ₁ γ hγ)))
          (fun γ hγ => by
            rcases List.mem_cons.mp hγ with rfl | m1
            · exact Or.inr List.mem_cons_self
            · rcases List.mem_cons.mp m1 with rfl | m2
              · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact (mem_rename_or_eq Fin.succ (fun x hx => hΓ₂ x (List.mem_cons_of_mem _ hx)) _ m2).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))))
          (mem_rename_or_eq Fin.succ hΔ₁) (mem_rename_of_mem Fin.succ hΔ₂)
        obtain ⟨h, p⟩ := hm
        exact ⟨h + 2, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (fun _ h => h) (.exSharpL p)⟩
  | @allSharpL _ _ Γ₂' _ t φ u d₂a d₂b =>
      have ha := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂a hΓ₁ (fun γ hγ => hΓ₂ γ (List.mem_cons_of_mem _ hγ))
        (fun δ hδ => (hΔ₁ δ hδ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
          (fun m => List.mem_cons_of_mem _ (hΔ₂ _ m)))
      have hb := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂b
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        hΔ₁ hΔ₂
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt : foFormRank (φ.subst (substOne u)) < r := by
          rw [foFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        have dBody := hRight u
        have haW : HasFOS12Bound Ax r Γ' (.le u (bitLenTerm t) :: φ.subst (substOne u) :: Δ') :=
          ha.weaken (fun _ h => h)
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
        exact (haW.cut (.le u (bitLenTerm t)) (Or.inl rfl) dBody).cut _ (Or.inr hlt) hb
      · exact (ha.allSharpL u hb).weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (fun _ h => h)
  | @exUL _ _ Γ₂' _ φ d₂ =>
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        obtain ⟨u, dPhi⟩ := hRight
        have d₂Sub := d₂.subst hAx (substOne u)
        simp only [List.map_cons, map_foForm_substOne_rename_succ] at d₂Sub
        have hBody := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂Sub
          (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
            (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
          hΔ₁ hΔ₂
        have hlt : foFormRank (φ.subst (substOne u)) < r := by
          rw [foFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        exact dPhi.cut _ (Or.inr hlt) hBody
      · have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
        have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
        have hm := hIH (lt_add_succ_r _ _) hA' hR' (p₁.rename hAx Fin.succ) d₂
          (fun γ hγ => List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΓ₁ γ hγ))
          (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
            (fun m => (mem_rename_or_eq Fin.succ (fun x hx => hΓ₂ x (List.mem_cons_of_mem _ hx)) _ m).elim Or.inl
              (fun x => Or.inr (List.mem_cons_of_mem _ x))))
          (mem_rename_or_eq Fin.succ hΔ₁) (mem_rename_of_mem Fin.succ hΔ₂)
        obtain ⟨h, p⟩ := hm
        exact ⟨h + 2, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (fun _ h => h) (.exUL p)⟩
  | @allUL _ _ Γ₂' _ φ u d₂ =>
      have hm := hIH (lt_add_succ_r _ _) hA hRank p₁ d₂
        (fun γ hγ => List.mem_cons_of_mem _ (hΓ₁ γ hγ))
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
          (fun m => (hΓ₂ _ (List.mem_cons_of_mem _ m)).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
        hΔ₁ hΔ₂
      rcases hΓ₂ _ List.mem_cons_self with hEq | hmem
      · subst hEq
        have hlt : foFormRank (φ.subst (substOne u)) < r := by
          rw [foFormRank_subst, ← hRank]; exact Nat.lt_succ_self _
        exact (hRight u).cut _ (Or.inr hlt) hm
      · obtain ⟨h, p⟩ := hm
        exact ⟨h + 2, .weaken (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hmem) id)
          (fun _ h => h) (.allUL u p)⟩

/-- **Classical Gentzen–Buss Mix (Multicut) Reduction Lemma:**
Given `BoundedFOS12Proof Ax r h₁ Γ₁ Δ₁` and `BoundedFOS12Proof Ax r h₂ Γ₂ Δ₂` and a free cut
formula `A` (`IsFOSigma1b A = false`, `foFormRank A = r`), eliminates all occurrences of `A` from
`Δ₁` and `Γ₂` using only anchored cuts or free cuts of strictly smaller rank `< r`. -/
theorem boundedFOS12_mix {Ax : ∀ ctx, BussForm ctx → Prop} (hAx : BasicAxSpec Ax) {r : Nat} :
    ∀ (s : Nat) {ctx h₁ h₂ : Nat} {A : FOForm ctx},
      h₁ + h₂ = s → IsFOSigma1b A = false → foFormRank A = r →
      ∀ {Γ₁ Δ₁ Γ₂ Δ₂ Γ' Δ' : List (FOForm ctx)},
        BoundedFOS12Proof Ax r h₁ Γ₁ Δ₁ → BoundedFOS12Proof Ax r h₂ Γ₂ Δ₂ →
        (∀ γ ∈ Γ₁, γ ∈ Γ') → (∀ γ ∈ Γ₂, γ = A ∨ γ ∈ Γ') →
        (∀ δ ∈ Δ₁, δ = A ∨ δ ∈ Δ') → (∀ δ ∈ Δ₂, δ ∈ Δ') →
        HasFOS12Bound Ax r Γ' Δ' := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
      intro ctx h₁ h₂ A hs hA hRank Γ₁ Δ₁ Γ₂ Δ₂ Γ' Δ' p₁ p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂
      have hIH : MixIH Ax r (h₁ + h₂) :=
        fun {_ h₁' h₂' _} hlt hB hRB {_ _ _ _ _ _} d₁ d₂ g1 g2 e1 e2 =>
          ih (h₁' + h₂') (hs ▸ hlt) rfl hB hRB d₁ d₂ g1 g2 e1 e2
      cases p₁ with
      | ax hφΓ₁ hφΔ₁ =>
          rcases hΔ₁ _ hφΔ₁ with rfl | hmem
          · exact ⟨h₂ + 1, .weaken (fun γ hγ => (hΓ₂ γ hγ).elim (fun h => h ▸ hΓ₁ _ hφΓ₁) id) hΔ₂ p₂⟩
          · exact ⟨0, .ax (hΓ₁ _ hφΓ₁) hmem⟩
      | basicAx hax hm =>
          rcases hΔ₁ _ hm with hEq | hmem
          · have h1 := isSigma1b_of_isSigma0b (hAx.isSigma0b hax)
            rw [← hEq, isFOSigma1b_ofBussForm, h1] at hA; cases hA
          · exact ⟨0, .basicAx hax hmem⟩
      | botL hbot => exact ⟨0, .botL (hΓ₁ _ hbot)⟩
      | topR htop =>
          rcases hΔ₁ _ htop with hEq | hmem
          · rw [← hEq] at hA; cases hA
          · exact ⟨0, .topR hmem⟩
      | eqRefl t heq =>
          rcases hΔ₁ _ heq with hEq | hmem
          · rw [← hEq] at hA; cases hA
          · exact ⟨0, .eqRefl t hmem⟩
      | eqSubst t₁ t₂ φ hφ =>
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · rw [← hEq, isFOSigma1b_subst, hφ] at hA; cases hA
          · exact ⟨1, .weaken
              (fun γ hγ => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hγ
                rcases hγ with rfl | rfl
                · exact hΓ₁ _ List.mem_cons_self
                · exact hΓ₁ _ (List.mem_cons_of_mem _ List.mem_cons_self))
              (fun δ hδ => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hδ; exact hδ ▸ hmem)
              (.eqSubst (Γ := []) (Δ := []) t₁ t₂ φ hφ)⟩
      | weaken hSubΓ hSubΔ d₁ =>
          exact hIH (lt_add_succ_l _ _) hA hRank d₁ p₂
            (fun γ hγ => hΓ₁ γ (hSubΓ γ hγ)) hΓ₂ (fun δ hδ => hΔ₁ δ (hSubΔ δ hδ)) hΔ₂
      | cut B hB d₁a d₁b =>
          have ha := hIH (lt_add_succ_l _ _) hA hRank d₁a p₂ hΓ₁ hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          have hb := hIH (lt_add_succ_l _ _) hA hRank d₁b p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ m)))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
            hΔ₁ hΔ₂
          exact ha.cut B hB hb
      | negL d₁ =>
          have hm := hIH (lt_add_succ_l _ _) hA hRank d₁ p₂
            (fun γ hγ => hΓ₁ γ (List.mem_cons_of_mem _ hγ)) hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          obtain ⟨h, p⟩ := hm
          exact ⟨h + 2, .weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (fun _ h => h) (.negL p)⟩
      | conjL d₁ =>
          have hm := hIH (lt_add_succ_l _ _) hA hRank d₁ p₂
            (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | m1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m2))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl
              (fun m => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))))
            hΔ₁ hΔ₂
          obtain ⟨h, p⟩ := hm
          exact ⟨h + 2, .weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (fun _ h => h) (.conjL p)⟩
      | disjL d₁a d₁b =>
          have ha := hIH (lt_add_succ_l _ _) hA hRank d₁a p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
            hΔ₁ hΔ₂
          have hb := hIH (lt_add_succ_l _ _) hA hRank d₁b p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
            hΔ₁ hΔ₂
          exact (ha.disjL hb).weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (fun _ h => h)
      | implL d₁a d₁b =>
          have ha := hIH (lt_add_succ_l _ _) hA hRank d₁a p₂
            (fun γ hγ => hΓ₁ γ (List.mem_cons_of_mem _ hγ)) hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          have hb := hIH (lt_add_succ_l _ _) hA hRank d₁b p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
            hΔ₁ hΔ₂
          exact (ha.implL hb).weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (fun _ h => h)
      | exBL d₁ =>
          have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
          have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
          have hm := hIH (lt_add_succ_l _ _) hA' hR' d₁ (p₂.rename hAx Fin.succ)
            (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | m1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (mem_rename_of_mem Fin.succ (fun x hx => hΓ₁ x (List.mem_cons_of_mem _ hx)) _ m2)))
            (fun γ hγ => (mem_rename_or_eq Fin.succ hΓ₂ γ hγ).elim Or.inl
              (fun m => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))))
            (mem_rename_or_eq Fin.succ hΔ₁) (mem_rename_of_mem Fin.succ hΔ₂)
          obtain ⟨h, p⟩ := hm
          exact ⟨h + 2, .weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (fun _ h => h) (.exBL p)⟩
      | allBL u d₁a d₁b =>
          have ha := hIH (lt_add_succ_l _ _) hA hRank d₁a p₂
            (fun γ hγ => hΓ₁ γ (List.mem_cons_of_mem _ hγ)) hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          have hb := hIH (lt_add_succ_l _ _) hA hRank d₁b p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
            hΔ₁ hΔ₂
          exact (ha.allBL u hb).weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (fun _ h => h)
      | exSharpL d₁ =>
          have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
          have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
          have hm := hIH (lt_add_succ_l _ _) hA' hR' d₁ (p₂.rename hAx Fin.succ)
            (fun γ hγ => by
              rcases List.mem_cons.mp hγ with rfl | m1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact List.mem_cons_of_mem _ List.mem_cons_self
                · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                    (mem_rename_of_mem Fin.succ (fun x hx => hΓ₁ x (List.mem_cons_of_mem _ hx)) _ m2)))
            (fun γ hγ => (mem_rename_or_eq Fin.succ hΓ₂ γ hγ).elim Or.inl
              (fun m => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))))
            (mem_rename_or_eq Fin.succ hΔ₁) (mem_rename_of_mem Fin.succ hΔ₂)
          obtain ⟨h, p⟩ := hm
          exact ⟨h + 2, .weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (fun _ h => h) (.exSharpL p)⟩
      | allSharpL u d₁a d₁b =>
          have ha := hIH (lt_add_succ_l _ _) hA hRank d₁a p₂
            (fun γ hγ => hΓ₁ γ (List.mem_cons_of_mem _ hγ)) hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ m).elim Or.inl (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          have hb := hIH (lt_add_succ_l _ _) hA hRank d₁b p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
            hΔ₁ hΔ₂
          exact (ha.allSharpL u hb).weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (fun _ h => h)
      | exUL d₁ =>
          have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
          have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
          have hm := hIH (lt_add_succ_l _ _) hA' hR' d₁ (p₂.rename hAx Fin.succ)
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _
                (mem_rename_of_mem Fin.succ (fun x hx => hΓ₁ x (List.mem_cons_of_mem _ hx)) _ m)))
            (fun γ hγ => (mem_rename_or_eq Fin.succ hΓ₂ γ hγ).elim Or.inl
              (fun m => Or.inr (List.mem_cons_of_mem _ m)))
            (mem_rename_or_eq Fin.succ hΔ₁) (mem_rename_of_mem Fin.succ hΔ₂)
          obtain ⟨h, p⟩ := hm
          exact ⟨h + 2, .weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (fun _ h => h) (.exUL p)⟩
      | allUL u d₁ =>
          have hm := hIH (lt_add_succ_l _ _) hA hRank d₁ p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ (List.mem_cons_of_mem _ m))))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
            hΔ₁ hΔ₂
          obtain ⟨h, p⟩ := hm
          exact ⟨h + 2, .weaken
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hΓ₁ _ List.mem_cons_self) id)
            (fun _ h => h) (.allUL u p)⟩
      | pind φ t hφ d₁Base d₁Step =>
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · rw [← hEq, isFOSigma1b_subst, hφ] at hA; cases hA
          · have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
            have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
            have hBase := hIH (lt_add_succ_l _ _) hA hRank d₁Base p₂ hΓ₁ hΓ₂
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
                (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ x))))
              (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
            have hStep := hIH (lt_add_succ_l _ _) hA' hR' d₁Step (p₂.rename hAx Fin.succ)
              (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
                (fun m => List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΓ₁ _ m)))
              (fun γ hγ => (mem_rename_or_eq Fin.succ hΓ₂ γ hγ).elim Or.inl
                (fun m => Or.inr (List.mem_cons_of_mem _ m)))
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
                (fun m =>
                  (mem_rename_or_eq Fin.succ (fun x hx => hΔ₁ x (List.mem_cons_of_mem _ hx)) _ m).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ x))))
              (fun δ hδ => List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΔ₂ δ hδ))
            exact (hBase.pind φ t hφ hStep).weaken (fun _ h => h)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hmem) id)
      | negR d₁ =>
          have hm := hIH (lt_add_succ_l _ _) hA hRank d₁ p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ m)))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
            (fun δ hδ => hΔ₁ δ (List.mem_cons_of_mem _ hδ)) hΔ₂
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · subst hEq
            exact boundedFOS12_mix_right hAx hA hRank (.negR d₁) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH hm
          · obtain ⟨h, p⟩ := hm
            exact ⟨h + 2, .weaken (fun _ h => h)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hmem) id) (.negR p)⟩
      | conjR d₁a d₁b =>
          have ha := hIH (lt_add_succ_l _ _) hA hRank d₁a p₂ hΓ₁ hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          have hb := hIH (lt_add_succ_l _ _) hA hRank d₁b p₂ hΓ₁ hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · subst hEq
            exact boundedFOS12_mix_right hAx hA hRank (.conjR d₁a d₁b) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH
              ⟨ha, hb⟩
          · exact (ha.conjR hb).weaken (fun _ h => h)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hmem) id)
      | disjR d₁ =>
          have hm := hIH (lt_add_succ_l _ _) hA hRank d₁ p₂ hΓ₁ hΓ₂
            (fun δ hδ => by
              rcases List.mem_cons.mp hδ with rfl | m1
              · exact Or.inr List.mem_cons_self
              · rcases List.mem_cons.mp m1 with rfl | m2
                · exact Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)
                · exact (hΔ₁ _ (List.mem_cons_of_mem _ m2)).elim Or.inl
                    (fun x => Or.inr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hΔ₂ δ hδ)))
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · subst hEq
            exact boundedFOS12_mix_right hAx hA hRank (.disjR d₁) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH hm
          · obtain ⟨h, p⟩ := hm
            exact ⟨h + 2, .weaken (fun _ h => h)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hmem) id) (.disjR p)⟩
      | implR d₁ =>
          have hm := hIH (lt_add_succ_l _ _) hA hRank d₁ p₂
            (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
              (fun m => List.mem_cons_of_mem _ (hΓ₁ _ m)))
            (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · subst hEq
            exact boundedFOS12_mix_right hAx hA hRank (.implR d₁) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH hm
          · obtain ⟨h, p⟩ := hm
            exact ⟨h + 2, .weaken (fun _ h => h)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hmem) id) (.implR p)⟩
      | exBR u d₁a d₁b =>
          have ha := hIH (lt_add_succ_l _ _) hA hRank d₁a p₂ hΓ₁ hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          have hb := hIH (lt_add_succ_l _ _) hA hRank d₁b p₂ hΓ₁ hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · subst hEq
            exact boundedFOS12_mix_right hAx hA hRank (.exBR u d₁a d₁b) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH
              ⟨u, ha, hb⟩
          · exact (ha.exBR u hb).weaken (fun _ h => h)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hmem) id)
      | allBR d₁ =>
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · subst hEq
            refine boundedFOS12_mix_right hAx hA hRank (.allBR d₁) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH (fun u => ?_)
            have d₁Sub := d₁.subst hAx (substOne u)
            simp only [List.map_cons, FOForm.subst, PV1Term.subst, substOne,
              pv1Term_substOne_rename_succ, map_foForm_substOne_rename_succ] at d₁Sub
            exact hIH (lt_add_succ_l _ _) hA hRank d₁Sub p₂
              (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
                (fun m => List.mem_cons_of_mem _ (hΓ₁ _ m)))
              (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
                (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ x))))
              (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          · have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
            have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
            have hm := hIH (lt_add_succ_l _ _) hA' hR' d₁ (p₂.rename hAx Fin.succ)
              (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
                (fun m => List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΓ₁ _ m)))
              (fun γ hγ => (mem_rename_or_eq Fin.succ hΓ₂ γ hγ).elim Or.inl
                (fun m => Or.inr (List.mem_cons_of_mem _ m)))
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
                (fun m =>
                  (mem_rename_or_eq Fin.succ (fun x hx => hΔ₁ x (List.mem_cons_of_mem _ hx)) _ m).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ x))))
              (fun δ hδ => List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΔ₂ δ hδ))
            obtain ⟨h, p⟩ := hm
            exact ⟨h + 2, .weaken (fun _ h => h)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hmem) id) (.allBR p)⟩
      | exSharpR u d₁a d₁b =>
          have ha := hIH (lt_add_succ_l _ _) hA hRank d₁a p₂ hΓ₁ hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          have hb := hIH (lt_add_succ_l _ _) hA hRank d₁b p₂ hΓ₁ hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · subst hEq
            exact boundedFOS12_mix_right hAx hA hRank (.exSharpR u d₁a d₁b) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH
              ⟨u, ha, hb⟩
          · exact (ha.exSharpR u hb).weaken (fun _ h => h)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hmem) id)
      | allSharpR d₁ =>
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · subst hEq
            refine boundedFOS12_mix_right hAx hA hRank (.allSharpR d₁) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH (fun u => ?_)
            have d₁Sub := d₁.subst hAx (substOne u)
            simp only [List.map_cons, FOForm.subst, PV1Term.subst, substOne, bitLenTerm_subst,
              pv1Term_substOne_rename_succ, map_foForm_substOne_rename_succ] at d₁Sub
            exact hIH (lt_add_succ_l _ _) hA hRank d₁Sub p₂
              (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
                (fun m => List.mem_cons_of_mem _ (hΓ₁ _ m)))
              (fun γ hγ => (hΓ₂ γ hγ).elim Or.inl (fun m => Or.inr (List.mem_cons_of_mem _ m)))
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
                (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ x))))
              (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          · have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
            have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
            have hm := hIH (lt_add_succ_l _ _) hA' hR' d₁ (p₂.rename hAx Fin.succ)
              (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => List.mem_cons.mpr (Or.inl e))
                (fun m => List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΓ₁ _ m)))
              (fun γ hγ => (mem_rename_or_eq Fin.succ hΓ₂ γ hγ).elim Or.inl
                (fun m => Or.inr (List.mem_cons_of_mem _ m)))
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
                (fun m =>
                  (mem_rename_or_eq Fin.succ (fun x hx => hΔ₁ x (List.mem_cons_of_mem _ hx)) _ m).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ x))))
              (fun δ hδ => List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΔ₂ δ hδ))
            obtain ⟨h, p⟩ := hm
            exact ⟨h + 2, .weaken (fun _ h => h)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hmem) id) (.allSharpR p)⟩
      | exUR u d₁ =>
          have hm := hIH (lt_add_succ_l _ _) hA hRank d₁ p₂ hΓ₁ hΓ₂
            (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
              (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                (fun x => Or.inr (List.mem_cons_of_mem _ x))))
            (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · subst hEq
            exact boundedFOS12_mix_right hAx hA hRank (.exUR u d₁) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH ⟨u, hm⟩
          · obtain ⟨h, p⟩ := hm
            exact ⟨h + 2, .weaken (fun _ h => h)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hmem) id) (.exUR u p)⟩
      | allUR d₁ =>
          rcases hΔ₁ _ List.mem_cons_self with hEq | hmem
          · subst hEq
            refine boundedFOS12_mix_right hAx hA hRank (.allUR d₁) p₂ hΓ₁ hΓ₂ hΔ₁ hΔ₂ hIH (fun u => ?_)
            have d₁Sub := d₁.subst hAx (substOne u)
            simp only [List.map_cons, map_foForm_substOne_rename_succ] at d₁Sub
            exact hIH (lt_add_succ_l _ _) hA hRank d₁Sub p₂ hΓ₁ hΓ₂
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
                (fun m => (hΔ₁ _ (List.mem_cons_of_mem _ m)).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ x))))
              (fun δ hδ => List.mem_cons_of_mem _ (hΔ₂ δ hδ))
          · have hA' : IsFOSigma1b (A.rename Fin.succ) = false := by rwa [isFOSigma1b_rename]
            have hR' : foFormRank (A.rename Fin.succ) = r := by rwa [foFormRank_rename]
            have hm := hIH (lt_add_succ_l _ _) hA' hR' d₁ (p₂.rename hAx Fin.succ)
              (mem_rename_of_mem Fin.succ hΓ₁) (mem_rename_or_eq Fin.succ hΓ₂)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => Or.inr (List.mem_cons.mpr (Or.inl e)))
                (fun m =>
                  (mem_rename_or_eq Fin.succ (fun x hx => hΔ₁ x (List.mem_cons_of_mem _ hx)) _ m).elim Or.inl
                  (fun x => Or.inr (List.mem_cons_of_mem _ x))))
              (fun δ hδ => List.mem_cons_of_mem _ (mem_rename_of_mem Fin.succ hΔ₂ δ hδ))
            obtain ⟨h, p⟩ := hm
            exact ⟨h + 2, .weaken (fun _ h => h)
              (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hmem) id) (.allUR p)⟩

/-- Free-cut rank reduction step: reduces the strict upper bound on free-cut rank from `r + 1` to
`r` across an entire derivation. -/
theorem boundedFOS12_reduce_rank {Ax : ∀ ctx, BussForm ctx → Prop} (hAx : BasicAxSpec Ax)
    {r h ctx : Nat} {Γ Δ : List (FOForm ctx)} (π : BoundedFOS12Proof Ax (r + 1) h Γ Δ) :
    HasFOS12Bound Ax r Γ Δ := by
  induction π with
  | ax h1 h2 => exact ⟨0, .ax h1 h2⟩
  | basicAx hax hm => exact ⟨0, .basicAx hax hm⟩
  | botL h => exact ⟨0, .botL h⟩
  | topR h => exact ⟨0, .topR h⟩
  | weaken hΓ hΔ _ ih => exact ih.weaken hΓ hΔ
  | eqRefl t h => exact ⟨0, .eqRefl t h⟩
  | eqSubst t₁ t₂ φ hφ => exact ⟨0, .eqSubst t₁ t₂ φ hφ⟩
  | negL _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .negL p⟩
  | negR _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .negR p⟩
  | conjL _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .conjL p⟩
  | conjR _ _ ih1 ih2 => exact ih1.conjR ih2
  | disjL _ _ ih1 ih2 => exact ih1.disjL ih2
  | disjR _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .disjR p⟩
  | implL _ _ ih1 ih2 => exact ih1.implL ih2
  | implR _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .implR p⟩
  | cut A hA _ _ ih1 ih2 =>
      cases hS1 : IsFOSigma1b A with
      | true => exact ih1.cut A (Or.inl hS1) ih2
      | false =>
          rcases hA with hBad | hLt
          · rw [hS1] at hBad; cases hBad
          · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hLt) with hSmaller | hEq
            · exact ih1.cut A (Or.inr hSmaller) ih2
            · obtain ⟨h₁, d₁⟩ := ih1; obtain ⟨h₂, d₂⟩ := ih2
              exact boundedFOS12_mix hAx (h₁ + h₂) rfl hS1 hEq d₁ d₂
                (fun _ h => h)
                (fun γ hγ => (List.mem_cons.mp hγ).elim Or.inl Or.inr)
                (fun δ hδ => (List.mem_cons.mp hδ).elim Or.inl Or.inr)
                (fun _ h => h)
  | exBL _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .exBL p⟩
  | exBR u _ _ ih1 ih2 => exact ih1.exBR u ih2
  | allBL u _ _ ih1 ih2 => exact ih1.allBL u ih2
  | allBR _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .allBR p⟩
  | exSharpL _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .exSharpL p⟩
  | exSharpR u _ _ ih1 ih2 => exact ih1.exSharpR u ih2
  | allSharpL u _ _ ih1 ih2 => exact ih1.allSharpL u ih2
  | allSharpR _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .allSharpR p⟩
  | exUL _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .exUL p⟩
  | exUR u _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .exUR u p⟩
  | allUL u _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .allUL u p⟩
  | allUR _ ih => obtain ⟨h', p⟩ := ih; exact ⟨h' + 1, .allUR p⟩
  | pind φ t hφ _ _ ih1 ih2 => exact ih1.pind φ t hφ ih2

/-- **Gentzen–Buss Free-Cut Elimination for Full First-Order `S¹₂` (`FOS12Proof Ax`):**
Every unrestricted first-order derivation with arbitrary unbounded and higher-rank cuts reduces to
a free-cut-free derivation (`r = 0`, where every remaining cut formula satisfies `IsFOSigma1b`). -/
theorem foS12_free_cut_elimination {Ax : ∀ ctx, BussForm ctx → Prop} (hAx : BasicAxSpec Ax)
    {ctx : Nat} {Γ Δ : List (FOForm ctx)} (π : FOS12Proof Ax Γ Δ) :
    ∃ h, BoundedFOS12Proof Ax 0 h Γ Δ := by
  obtain ⟨r, h, d⟩ := foS12_to_bounded π
  induction r generalizing h with
  | zero => exact ⟨h, d⟩
  | succ r ih =>
      obtain ⟨h', d'⟩ := boundedFOS12_reduce_rank hAx d
      exact ih h' d'

/-- Mapping `toBussForm` commutes with variable renaming on lists of bounded formulas. -/
theorem map_toBussForm_rename {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂)
    {l : List (FOForm c₁)} (hb : AllBounded l) :
    (l.map (·.rename ren)).map toBussForm = (l.map toBussForm).map (·.rename ren) := by
  rw [List.map_map, List.map_map]
  apply List.map_congr_left
  intro φ hφ
  exact toBussForm_rename ren (hb φ hφ)

private theorem allSigma1b_map_toBussForm {ctx : Nat} {l : List (FOForm ctx)}
    (h : AllFOSigma1b l) : AllSigma1b (l.map toBussForm) := by
  intro φ hφ
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
  exact isSigma1b_toBussForm (h ψ hψ)

private theorem allFOSigma1b_map_rename {c₁ c₂ : Nat} (ren : Fin c₁ → Fin c₂)
    {l : List (FOForm c₁)} (h : AllFOSigma1b l) : AllFOSigma1b (l.map (·.rename ren)) := by
  intro φ hφ
  obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ
  rw [isFOSigma1b_rename]; exact h ψ hψ

/-- Any free-cut-free `BoundedFOS12Proof BussBasicAx 0 h Γ Δ` of a `Σ₁ᵇ` sequent compiles directly
into `S12Proof` from `PNP.BussS12WitnessingCore`. -/
theorem boundedFOS12_freeCutFree_to_s12 {h ctx : Nat} {Γ Δ : List (FOForm ctx)}
    (hΓ : AllFOSigma1b Γ) (hΔ : AllFOSigma1b Δ)
    (π : BoundedFOS12Proof BussBasicAx 0 h Γ Δ) :
    S12Proof (Γ.map toBussForm) (Δ.map toBussForm) := by
  induction π with
  | ax h1 h2 =>
      exact .ax (List.mem_map_of_mem h1) (List.mem_map_of_mem h2) (isSigma1b_toBussForm (hΓ _ h1))
  | basicAx hax hm =>
      exact .basicAx hax (by simpa only [toBussForm_ofBussForm] using List.mem_map_of_mem (f := toBussForm) hm)
  | botL h => exact .botL (by simpa [toBussForm] using List.mem_map_of_mem (f := toBussForm) h)
  | topR h => exact .topR (by simpa [toBussForm] using List.mem_map_of_mem (f := toBussForm) h)
  | weaken hSubΓ hSubΔ _ ih =>
      have hΓ₁ : AllFOSigma1b _ := fun γ hγ => hΓ γ (hSubΓ γ hγ)
      have hΔ₁ : AllFOSigma1b _ := fun δ hδ => hΔ δ (hSubΔ δ hδ)
      exact .weaken
        (fun γ hγ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hγ; heq ▸ List.mem_map_of_mem (hSubΓ φ hφ))
        (fun δ hδ => let ⟨φ, hφ, heq⟩ := List.mem_map.mp hδ; heq ▸ List.mem_map_of_mem (hSubΔ φ hφ))
        (allSigma1b_map_toBussForm hΔ₁) (ih hΓ₁ hΔ₁)
  | eqRefl t h => exact .eqRefl t (by simpa [toBussForm] using List.mem_map_of_mem (f := toBussForm) h)
  | eqSubst t₁ t₂ φ hφ =>
      have hb := isBounded_of_isFOSigma1b hφ
      simp only [List.map_cons, toBussForm, toBussForm_subst _ hb]
      exact .eqSubst t₁ t₂ (toBussForm φ) (isSigma1b_toBussForm hφ)
  | negL _ ih =>
      have h0 : IsFOSigma0b _ = true := hΓ _ List.mem_cons_self
      exact .negL (isSigma0b_toBussForm h0)
        (ih (fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ))
          (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ isFOSigma1b_of_isFOSigma0b h0) (hΔ _)))
  | negR _ ih =>
      have h0 : IsFOSigma0b _ = true := hΔ _ List.mem_cons_self
      exact .negR (isSigma0b_toBussForm h0)
        (ih (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ isFOSigma1b_of_isFOSigma0b h0) (hΓ _))
          (fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)))
  | conjL _ ih =>
      have hc := hΓ _ List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at hc
      exact .conjL (ih (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · exact hc.1
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hc.2
          · exact hΓ _ (List.mem_cons_of_mem _ m2)) hΔ)
  | conjR _ _ ih1 ih2 =>
      have hc := hΔ _ List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at hc
      have hΔ' : AllFOSigma1b _ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      exact .conjR (allSigma1b_map_toBussForm hΔ')
        (ih1 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hc.1) (hΔ' _)))
        (ih2 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hc.2) (hΔ' _)))
  | disjL _ _ ih1 ih2 =>
      have hd := hΓ _ List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at hd
      have hΓ' : AllFOSigma1b _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      exact .disjL (isSigma1b_toBussForm hd.1) (isSigma1b_toBussForm hd.2)
        (ih1 (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hd.1) (hΓ' _)) hΔ)
        (ih2 (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hd.2) (hΓ' _)) hΔ)
  | disjR _ ih =>
      have hd := hΔ _ List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at hd
      exact .disjR (ih hΓ (fun δ hδ => by
        rcases List.mem_cons.mp hδ with rfl | m1
        · exact hd.1
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hd.2
          · exact hΔ _ (List.mem_cons_of_mem _ m2)))
  | implL _ _ ih1 ih2 =>
      have hi := hΓ _ List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at hi
      have hΓ' : AllFOSigma1b _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      exact .implL (isSigma0b_toBussForm hi.1)
        (ih1 hΓ' (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ isFOSigma1b_of_isFOSigma0b hi.1) (hΔ _)))
        (ih2 (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hi.2) (hΓ' _)) hΔ)
  | implR _ ih =>
      have hi := hΔ _ List.mem_cons_self
      simp only [IsFOSigma1b, Bool.and_eq_true] at hi
      exact .implR (isSigma0b_toBussForm hi.1)
        (ih (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ isFOSigma1b_of_isFOSigma0b hi.1) (hΓ _))
          (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hi.2) (fun m => hΔ _ (List.mem_cons_of_mem _ m))))
  | cut A hA _ _ ih1 ih2 =>
      have hS1 : IsFOSigma1b A = true := hA.elim id (fun hlt => absurd hlt (Nat.not_lt_zero _))
      exact .cut (toBussForm A) (isSigma1b_toBussForm hS1)
        (ih1 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hS1) (hΔ _)))
        (ih2 (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ hS1) (hΓ _)) hΔ)
  | exBL _ ih =>
      have hφ : IsFOSigma1b _ = true := hΓ _ List.mem_cons_self
      have hΓ' : AllFOSigma1b _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hres := ih (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · rfl
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hφ
          · exact allFOSigma1b_map_rename Fin.succ hΓ' _ m2)
        (allFOSigma1b_map_rename Fin.succ hΔ)
      simp only [List.map_cons, toBussForm,
        map_toBussForm_rename Fin.succ (fun x hx => isBounded_of_isFOSigma1b (hΓ' x hx)),
        map_toBussForm_rename Fin.succ (fun x hx => isBounded_of_isFOSigma1b (hΔ x hx))] at hres
      exact .exBL hres
  | @exBR _ _ _ _ _ φ u _ _ ih1 ih2 =>
      have hφ : IsFOSigma1b φ = true := hΔ _ List.mem_cons_self
      have hΔ' : AllFOSigma1b _ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      have h1 := ih1 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ rfl) (hΔ' _))
      have h2 := ih2 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ by rw [isFOSigma1b_subst]; exact hφ) (hΔ' _))
      simp only [List.map_cons, toBussForm] at h1 h2
      rw [toBussForm_subst _ (isBounded_of_isFOSigma1b hφ)] at h2
      exact .exBR u (allSigma1b_map_toBussForm hΔ') h1 h2
  | allBL _ _ _ _ _ => cases hΓ _ List.mem_cons_self
  | allBR _ _ => cases hΔ _ List.mem_cons_self
  | exSharpL _ ih =>
      have hφ : IsFOSigma1b _ = true := hΓ _ List.mem_cons_self
      have hΓ' : AllFOSigma1b _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have hres := ih (fun γ hγ => by
        rcases List.mem_cons.mp hγ with rfl | m1
        · rfl
        · rcases List.mem_cons.mp m1 with rfl | m2
          · exact hφ
          · exact allFOSigma1b_map_rename Fin.succ hΓ' _ m2)
        (allFOSigma1b_map_rename Fin.succ hΔ)
      simp only [List.map_cons, toBussForm,
        map_toBussForm_rename Fin.succ (fun x hx => isBounded_of_isFOSigma1b (hΓ' x hx)),
        map_toBussForm_rename Fin.succ (fun x hx => isBounded_of_isFOSigma1b (hΔ x hx))] at hres
      exact .exSharpL hres
  | @exSharpR _ _ _ _ _ φ u _ _ ih1 ih2 =>
      have hφ : IsFOSigma1b φ = true := hΔ _ List.mem_cons_self
      have hΔ' : AllFOSigma1b _ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      have h1 := ih1 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ rfl) (hΔ' _))
      have h2 := ih2 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ by rw [isFOSigma1b_subst]; exact hφ) (hΔ' _))
      simp only [List.map_cons, toBussForm] at h1 h2
      rw [toBussForm_subst _ (isBounded_of_isFOSigma1b hφ)] at h2
      exact .exSharpR u (allSigma1b_map_toBussForm hΔ') h1 h2
  | @allSharpL _ _ _ _ _ φ u _ _ ih1 ih2 =>
      have hφ : IsFOSigma1b φ = true := hΓ _ List.mem_cons_self
      have hΓ' : AllFOSigma1b _ := fun γ hγ => hΓ γ (List.mem_cons_of_mem _ hγ)
      have h1 := ih1 hΓ' (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ rfl) (hΔ _))
      have h2 := ih2 (fun γ hγ => (List.mem_cons.mp hγ).elim
        (fun e => e ▸ by rw [isFOSigma1b_subst]; exact hφ) (hΓ' _)) hΔ
      simp only [List.map_cons, toBussForm] at h1 h2
      rw [toBussForm_subst _ (isBounded_of_isFOSigma1b hφ)] at h2
      exact .allSharpL u (allSigma1b_map_toBussForm hΔ) h1 h2
  | allSharpR _ ih =>
      have hφ : IsFOSigma1b _ = true := hΔ _ List.mem_cons_self
      have hΔ' : AllFOSigma1b _ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      have hres := ih
        (fun γ hγ => (List.mem_cons.mp hγ).elim (fun e => e ▸ rfl)
          (allFOSigma1b_map_rename Fin.succ hΓ _))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hφ)
          (allFOSigma1b_map_rename Fin.succ hΔ' _))
      simp only [List.map_cons, toBussForm,
        map_toBussForm_rename Fin.succ (fun x hx => isBounded_of_isFOSigma1b (hΓ x hx)),
        map_toBussForm_rename Fin.succ (fun x hx => isBounded_of_isFOSigma1b (hΔ' x hx))] at hres
      exact .allSharpR (isSigma1b_toBussForm hφ) (allSigma1b_map_toBussForm hΔ') hres
  | exUL _ _ => cases hΓ _ List.mem_cons_self
  | exUR _ _ _ => cases hΔ _ List.mem_cons_self
  | allUL _ _ _ => cases hΓ _ List.mem_cons_self
  | allUR _ _ => cases hΔ _ List.mem_cons_self
  | pind φ t hφ _ _ ih1 ih2 =>
      have hΔ' : AllFOSigma1b _ := fun δ hδ => hΔ δ (List.mem_cons_of_mem _ hδ)
      have hb := isBounded_of_isFOSigma1b hφ
      have h1 := ih1 hΓ (fun δ hδ => (List.mem_cons.mp hδ).elim
        (fun e => e ▸ by rw [isFOSigma1b_subst]; exact hφ) (hΔ' _))
      have h2 := ih2
        (fun γ hγ => (List.mem_cons.mp hγ).elim
          (fun e => e ▸ by rw [isFOSigma1b_subst]; exact hφ)
          (allFOSigma1b_map_rename Fin.succ hΓ _))
        (fun δ hδ => (List.mem_cons.mp hδ).elim (fun e => e ▸ hφ)
          (allFOSigma1b_map_rename Fin.succ hΔ' _))
      simp only [List.map_cons, toBussForm_subst _ hb,
        map_toBussForm_rename Fin.succ (fun x hx => isBounded_of_isFOSigma1b (hΓ x hx)),
        map_toBussForm_rename Fin.succ (fun x hx => isBounded_of_isFOSigma1b (hΔ' x hx))] at h1 h2 ⊢
      exact .pind (toBussForm φ) t (isSigma1b_toBussForm hφ) (allSigma1b_map_toBussForm hΔ') h1 h2

/-- Mapping `ofBussForm` followed by `toBussForm` over a list recovers the original list. -/
theorem map_toBussForm_ofBussForm {ctx : Nat} (l : List (BussForm ctx)) :
    (l.map ofBussForm).map toBussForm = l := by
  induction l with
  | nil => rfl
  | cons φ l ih => simp only [List.map_cons, toBussForm_ofBussForm, ih]

/-- **Full First-Order `S¹₂` Free-Cut Elimination into `S12Proof`:**
Every unrestricted first-order `FOS12Proof BussBasicAx` of a `Σ₁ᵇ` sequent (even using arbitrary
unbounded first-order cuts `∀y, ∃y, ...`) reduces to a free-cut-free `S12Proof`. -/
theorem foS12_free_cut_elimination_to_s12 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ)
    (π : FOS12Proof BussBasicAx (Γ.map ofBussForm) (Δ.map ofBussForm)) :
    S12Proof Γ Δ := by
  obtain ⟨_, d⟩ := foS12_free_cut_elimination bussBasicAxSpec π
  have hΓ' : AllFOSigma1b (Γ.map ofBussForm) := fun φ hφ => by
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ; rw [isFOSigma1b_ofBussForm]; exact hΓ ψ hψ
  have hΔ' : AllFOSigma1b (Δ.map ofBussForm) := fun φ hφ => by
    obtain ⟨ψ, hψ, rfl⟩ := List.mem_map.mp hφ; rw [isFOSigma1b_ofBussForm]; exact hΔ ψ hψ
  have hs := boundedFOS12_freeCutFree_to_s12 hΓ' hΔ' d
  rwa [map_toBussForm_ofBussForm, map_toBussForm_ofBussForm] at hs

/-- **Gentzen–Buss Free-Cut Elimination for Classical `S¹₂` (`FullS12Proof → S12Proof`):**
Every unrestricted `FullS12Proof Γ Δ` of a `Σ₁ᵇ` sequent (allowing arbitrary cuts on non-`Σ₁ᵇ`
bounded formulas of any quantifier rank) reduces constructively to `S12Proof Γ Δ`. -/
theorem fullS12_free_cut_elimination {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (hΓ : AllSigma1b Γ) (hΔ : AllSigma1b Δ) (π : FullS12Proof Γ Δ) :
    S12Proof Γ Δ :=
  foS12_free_cut_elimination_to_s12 hΓ hΔ (fullS12_to_foS12 π)

end PNP.S12FreeCutElimination
