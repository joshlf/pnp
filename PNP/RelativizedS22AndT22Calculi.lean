/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.T22WitnessingCPLS
import PNP.RelativizedT12PLSWitnessing

/-!
# Relativized `S²₂(α)` & `T²₂(α)` Sequent Calculi, Inclusions, & `T²₂(α) ⊢ CPLS(α)`

Formalizes the relativized second-level bounded-arithmetic sequent calculi `RelS22AlphaProof`
(`Σ₂ᵇ(α)-PIND`) and `RelT22AlphaProof` (`Σ₂ᵇ(α)-IND`), constructive syntactic inclusions
`S¹₂(α) ⊆ T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)`, and formal `T²₂(α)` / `S²₂(α)` derivations of relativized
Colored Polynomial Local Search (`CPLS(α)` and `LogCPLS(α)`):

1. **Section 1A — Choice-Free Bounded Formula Evaluation & Syntactic Hierarchy Lemmas:**
   - Computable Boolean evaluation `relEvalFormBool` for arbitrary `RelBussForm` formulas across all
     total oracles `α : Oracle`, yielding `decidableRelSat` and `decidableAnySat` without choice.
   - Quantifier-free open arithmetic identities `RelArithAx` (`relAddTerm`, `relMinTerm`,
     `relHalvePowTerm`) and choice-free soundness `relArithAx_sound`.
2. **Section 1B — Relativized `S²₂(α)` & `T²₂(α)` Sequent Calculi and Soundness:**
   - Free-cut-free Gentzen `LKB(α)` sequent calculus `RelHighProof` (`RelS22AlphaProof` and
     `RelT22AlphaProof`) with `100%` choice-free standard-model soundness `relHighProof_sound`.
3. **Section 1C — Syntactic Inclusions `S¹₂(α) ⊆ T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)`:**
   - Term substitution `relHighProof_subst`, De Morgan dual `relDualNeg`, excluded middle
     `relHigh_lem`, and dual contradiction `relHigh_dualContra`.
   - `t12Alpha_to_s22Alpha` (simulating linear `Σ₁ᵇ(α)-IND` via `Σ₂ᵇ(α)-PIND` binary interval
     halving `relHalvingPred`) and `s22Alpha_to_t22Alpha` (simulating `Σ₂ᵇ(α)-PIND` via linear
     `Σ₂ᵇ(α)-IND` over binary prefix shifts `relPrefixTerm`).
4. **Section 1D — Relativized `CPLS(α)` & `LogCPLS(α)`, `T²₂(α) ⊢ CPLS(α)`, & `S²₂(α) ⊢ LogCPLS(α)`:**
   - Canonical three-tag relativized Colored Polynomial Local Search `relCplsForm` (`CPLS(α, N)`)
     and logarithmic-depth `relLogCplsForm` (`LogCPLS(α, N)`), proving
     **`t22_proves_relativized_cpls`** and **`s22_proves_relativized_logCpls`**.

## Credits & References

- `cslib-frontier` (`Computability/Complexity/Classes/TFNP/*`) for reference `TFNP` conventions.
- J. Krajíček, A. Skelley, and N. Thapen, *NP search problems in low fragments of bounded
  arithmetic*, Journal of Symbolic Logic 72(2), 649–672 (2007).
- P. Pudlák, *Consistency and games — in search of new combinatorial principles*, Logic Colloquium
  (2004); S. R. Buss and A. S. Johnson, *Propositional proofs and reductions between NP search
  problems*, Ann. Pure Appl. Logic 163(9), 1163–1182 (2012).
- S. R. Buss, *Axiomatizations and conservation results for fragments of bounded arithmetic*,
  Contemporary Mathematics 106, 57–84 (1990).
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RelativizedS22AndT22Calculi

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing hiding evalTermPure
  pairNat fstNat sndNat fstNat_pairNat sndNat_pairNat bitLen_le_self
open PNP.BoundedArithmeticCollapseCore hiding isSigma2b_of_isSigma1b isSigma2b_of_isSigma0b
  isSigma2b_of_isPi1b
open PNP.BoundedArithHierarchyCore
open PNP.BoundedArithHierarchyConservativity
open PNP.ColoredPLSAndT22Core
open PNP.T22WitnessingCPLS
open PNP.RelativizedBoundedArithmetic
open PNP.RelativizedT12PLSWitnessing

/-! ## Section 1: Relativized `S²₂(α)` & `T²₂(α)` Calculi, Inclusions, & `T²₂(α) ⊢ CPLS(α)` -/

/-! ### Section 1A: Choice-Free Bounded Formula Evaluation & Syntactic Hierarchy Lemmas -/

/-- Choice-free computable Boolean evaluation of arbitrary `RelBussForm` formulas under `(α, ρ)`. -/
def relEvalFormBool (α : Oracle) : ∀ {ctx : Nat}, (Fin ctx → Nat) → RelBussForm ctx → Bool
  | _, _, .bot => false
  | _, _, .top => true
  | _, ρ, .eq t₁ t₂ => decide (evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂)
  | _, ρ, .le t₁ t₂ => decide (evalRelTerm α ρ t₁ ≤ evalRelTerm α ρ t₂)
  | _, ρ, .neg φ => !(relEvalFormBool α ρ φ)
  | _, ρ, .conj φ ψ => relEvalFormBool α ρ φ && relEvalFormBool α ρ ψ
  | _, ρ, .disj φ ψ => relEvalFormBool α ρ φ || relEvalFormBool α ρ ψ
  | _, ρ, .impl φ ψ => !(relEvalFormBool α ρ φ) || relEvalFormBool α ρ ψ
  | _, ρ, .exB t φ =>
      (List.range (evalRelTerm α ρ t + 1)).any (fun y => relEvalFormBool α (consEnv y ρ) φ)
  | _, ρ, .allB t φ =>
      (List.range (evalRelTerm α ρ t + 1)).all (fun y => relEvalFormBool α (consEnv y ρ) φ)
  | _, ρ, .exSharp t φ =>
      (List.range (bitLen (evalRelTerm α ρ t) + 1)).any (fun y => relEvalFormBool α (consEnv y ρ) φ)
  | _, ρ, .allSharp t φ =>
      (List.range (bitLen (evalRelTerm α ρ t) + 1)).all (fun y => relEvalFormBool α (consEnv y ρ) φ)

/-- Exact equivalence between `relEvalFormBool α ρ φ = true` and `RelSat α ρ φ` (`100%` choice-free). -/
theorem relEvalFormBool_iff_relSat (α : Oracle) :
    ∀ {ctx : Nat} (ρ : Fin ctx → Nat) (φ : RelBussForm ctx),
      relEvalFormBool α ρ φ = true ↔ RelSat α ρ φ
  | _, _, .bot => ⟨fun h => Bool.false_ne_true h, False.elim⟩
  | _, _, .top => ⟨fun _ => trivial, fun _ => rfl⟩
  | _, ρ, .eq t₁ t₂ => decide_eq_true_iff
  | _, ρ, .le t₁ t₂ => decide_eq_true_iff
  | _, ρ, .neg φ => by
      simp only [relEvalFormBool, RelSat, Bool.not_eq_true']
      have ih := relEvalFormBool_iff_relSat α ρ φ
      cases hb : relEvalFormBool α ρ φ
      · exact ⟨fun _ hsat => Bool.false_ne_true (hb ▸ ih.mpr hsat), fun _ => rfl⟩
      · exact ⟨fun h => Bool.noConfusion h, fun hn => False.elim (hn (ih.mp hb))⟩
  | _, ρ, .conj φ ψ => by
      simp only [relEvalFormBool, RelSat, Bool.and_eq_true,
        relEvalFormBool_iff_relSat α ρ φ, relEvalFormBool_iff_relSat α ρ ψ]
  | _, ρ, .disj φ ψ => by
      simp only [relEvalFormBool, RelSat, Bool.or_eq_true,
        relEvalFormBool_iff_relSat α ρ φ, relEvalFormBool_iff_relSat α ρ ψ]
  | _, ρ, .impl φ ψ => by
      simp only [relEvalFormBool, RelSat, Bool.or_eq_true, Bool.not_eq_true']
      have ih1 := relEvalFormBool_iff_relSat α ρ φ
      have ih2 := relEvalFormBool_iff_relSat α ρ ψ
      cases hb1 : relEvalFormBool α ρ φ
      · exact ⟨fun _ h1 => False.elim (Bool.false_ne_true (hb1 ▸ ih1.mpr h1)), fun _ => Or.inl rfl⟩
      · simp only [Bool.true_eq_false, false_or]
        exact ⟨fun h2 _ => ih2.mp h2, fun himp => ih2.mpr (himp (ih1.mp hb1))⟩
  | _, ρ, .exB t φ => by
      simp only [relEvalFormBool, RelSat, List.any_eq_true, List.mem_range]
      exact ⟨fun ⟨y, hy, h⟩ => ⟨y, Nat.lt_succ_iff.mp hy, (relEvalFormBool_iff_relSat α _ φ).mp h⟩,
        fun ⟨y, hy, h⟩ => ⟨y, Nat.lt_succ_iff.mpr hy, (relEvalFormBool_iff_relSat α _ φ).mpr h⟩⟩
  | _, ρ, .allB t φ => by
      simp only [relEvalFormBool, RelSat, List.all_eq_true, List.mem_range]
      exact ⟨fun h y hy => (relEvalFormBool_iff_relSat α _ φ).mp (h y (Nat.lt_succ_iff.mpr hy)),
        fun h y hy => (relEvalFormBool_iff_relSat α _ φ).mpr (h y (Nat.lt_succ_iff.mp hy))⟩
  | _, ρ, .exSharp t φ => by
      simp only [relEvalFormBool, RelSat, List.any_eq_true, List.mem_range]
      exact ⟨fun ⟨y, hy, h⟩ => ⟨y, Nat.lt_succ_iff.mp hy, (relEvalFormBool_iff_relSat α _ φ).mp h⟩,
        fun ⟨y, hy, h⟩ => ⟨y, Nat.lt_succ_iff.mpr hy, (relEvalFormBool_iff_relSat α _ φ).mpr h⟩⟩
  | _, ρ, .allSharp t φ => by
      simp only [relEvalFormBool, RelSat, List.all_eq_true, List.mem_range]
      exact ⟨fun h y hy => (relEvalFormBool_iff_relSat α _ φ).mp (h y (Nat.lt_succ_iff.mpr hy)),
        fun h y hy => (relEvalFormBool_iff_relSat α _ φ).mpr (h y (Nat.lt_succ_iff.mp hy))⟩

/-- Constructive decidability of `RelSat α ρ φ` across all `RelBussForm` formulas. -/
def decidableRelSat (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) (φ : RelBussForm ctx) :
    Decidable (RelSat α ρ φ) :=
  decidable_of_iff (relEvalFormBool α ρ φ = true) (relEvalFormBool_iff_relSat α ρ φ)

/-- Constructive decidability of `AnySat α ρ Δ` across all finite sequent lists `Δ`. -/
def decidableAnySat (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    (Δ : List (RelBussForm ctx)) → Decidable (AnySat α ρ Δ)
  | [] => isFalse (fun ⟨_, hm, _⟩ => List.not_mem_nil hm)
  | d :: ds =>
      match decidableRelSat α ρ d with
      | isTrue hd => isTrue ⟨d, List.mem_cons_self, hd⟩
      | isFalse hnd =>
          match decidableAnySat α ρ ds with
          | isTrue hds => isTrue (let ⟨x, hm, hx⟩ := hds; ⟨x, .tail _ hm, hx⟩)
          | isFalse hnds => isFalse (fun ⟨x, hm, hx⟩ => by
              rcases List.mem_cons.mp hm with rfl | hm'
              · exact hnd hx
              · exact hnds ⟨x, hm', hx⟩)

/-- Every `Σ₁ᵇ(α)` formula lies in `Σ₂ᵇ(α)`. -/
theorem isRelSigma2b_of_isRelSigma1b {ctx : Nat} {φ : RelBussForm ctx} :
    IsRelSigma1b φ = true → IsRelSigma2b φ = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ => exact isRelPi1b_of_isRelSigma0b
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h
      simp only [IsRelSigma1b, Bool.and_eq_true] at h
      simp only [IsRelSigma2b, Bool.and_eq_true]
      exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h
      simp only [IsRelSigma1b, Bool.and_eq_true] at h
      simp only [IsRelSigma2b, Bool.and_eq_true]
      exact ⟨isRelPi1b_of_isRelSigma0b h.1, ih2 h.2⟩
  | exB _ _ ih | exSharp _ _ ih | allSharp _ _ ih => exact ih
  | allB _ _ _ => intro h; cases h

/-- Every `Σ₀ᵇ(α)` formula lies in `Σ₂ᵇ(α)`. -/
theorem isRelSigma2b_of_isRelSigma0b {ctx : Nat} {φ : RelBussForm ctx}
    (h : IsRelSigma0b φ = true) : IsRelSigma2b φ = true :=
  isRelSigma2b_of_isRelSigma1b (isRelSigma1b_of_isRelSigma0b h)

/-- `IsRelPi1b` is invariant under variable renaming. -/
@[simp] theorem isRelPi1b_rename : ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : RelBussForm c₁),
    IsRelPi1b (φ.rename r) = IsRelPi1b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ => rfl
  | _, _, r, .neg φ => isRelSigma1b_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ =>
      congrArg₂ Bool.and (isRelPi1b_rename r φ) (isRelPi1b_rename r ψ)
  | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isRelSigma1b_rename r φ) (isRelPi1b_rename r ψ)
  | _, _, r, .allB _ φ | _, _, r, .exSharp _ φ | _, _, r, .allSharp _ φ =>
      isRelPi1b_rename (liftRen r) φ

/-- `IsRelPi1b` is invariant under simultaneous term substitution. -/
@[simp] theorem isRelPi1b_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) (φ : RelBussForm c₁),
    IsRelPi1b (φ.subst σ) = IsRelPi1b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .exB _ _ => rfl
  | _, _, σ, .neg φ => isRelSigma1b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ =>
      congrArg₂ Bool.and (isRelPi1b_subst σ φ) (isRelPi1b_subst σ ψ)
  | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isRelSigma1b_subst σ φ) (isRelPi1b_subst σ ψ)
  | _, _, σ, .allB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ =>
      isRelPi1b_subst (liftRelSubst σ) φ

/-- `IsRelSigma2b` is invariant under variable renaming. -/
@[simp] theorem isRelSigma2b_rename : ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : RelBussForm c₁),
    IsRelSigma2b (φ.rename r) = IsRelSigma2b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, r, .neg φ => isRelPi1b_rename r φ
  | _, _, r, .conj φ ψ | _, _, r, .disj φ ψ =>
      congrArg₂ Bool.and (isRelSigma2b_rename r φ) (isRelSigma2b_rename r ψ)
  | _, _, r, .impl φ ψ =>
      congrArg₂ Bool.and (isRelPi1b_rename r φ) (isRelSigma2b_rename r ψ)
  | _, _, r, .exB _ φ | _, _, r, .exSharp _ φ | _, _, r, .allSharp _ φ =>
      isRelSigma2b_rename (liftRen r) φ
  | _, _, r, .allB _ φ => isRelPi1b_rename (liftRen r) φ

/-- `IsRelSigma2b` is invariant under simultaneous term substitution. -/
@[simp] theorem isRelSigma2b_subst : ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) (φ : RelBussForm c₁),
    IsRelSigma2b (φ.subst σ) = IsRelSigma2b φ
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _ => rfl
  | _, _, σ, .neg φ => isRelPi1b_subst σ φ
  | _, _, σ, .conj φ ψ | _, _, σ, .disj φ ψ =>
      congrArg₂ Bool.and (isRelSigma2b_subst σ φ) (isRelSigma2b_subst σ ψ)
  | _, _, σ, .impl φ ψ =>
      congrArg₂ Bool.and (isRelPi1b_subst σ φ) (isRelSigma2b_subst σ ψ)
  | _, _, σ, .exB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ =>
      isRelSigma2b_subst (liftRelSubst σ) φ
  | _, _, σ, .allB _ φ => isRelPi1b_subst (liftRelSubst σ) φ

/-- Pure-lifted binary addition term `relAddTerm a b` over `RelPV1Term ctx`. -/
def relAddTerm {ctx : Nat} (a b : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel addFunc) (relVec2 a b)

/-- Pure-lifted binary minimum term `relMinTerm a b` over `RelPV1Term ctx`. -/
def relMinTerm {ctx : Nat} (a b : RelPV1Term ctx) : RelPV1Term ctx :=
  .app .cond (relVec3 (.app .leB (relVec2 a b)) a b)

/-- Pure-lifted interval-halving power `relHalvePowTerm t d` (`= 2^(|t| - |d|)`) over `RelPV1Term ctx`. -/
def relHalvePowTerm {ctx : Nat} (t d : RelPV1Term ctx) : RelPV1Term ctx :=
  .app (liftPureToRel halvePowFunc) (relVec2 t d)

/-- Evaluation of `relAddTerm`. -/
@[simp] theorem evalRelTerm_relAdd (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a b : RelPV1Term ctx) :
    evalRelTerm α ρ (relAddTerm a b) = evalRelTerm α ρ a + evalRelTerm α ρ b := by
  simp only [relAddTerm, evalRelTerm, evalRelPV1_liftPure]
  have harg : (fun j => evalRelTerm α ρ (relVec2 a b j)) =
      vec2 (evalRelTerm α ρ a) (evalRelTerm α ρ b) := funext fun j => by
    dsimp only [relVec2, vec2]; split_ifs <;> rfl
  rw [harg, evalPV1Pure_addFunc]; rfl

/-- Evaluation of `relMinTerm`. -/
@[simp] theorem evalRelTerm_relMin (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (a b : RelPV1Term ctx) :
    evalRelTerm α ρ (relMinTerm a b) = Nat.min (evalRelTerm α ρ a) (evalRelTerm α ρ b) := by
  simp only [relMinTerm, evalRelTerm, evalRelPV1_cond, evalRelPV1_leB, relVec3, relVec2,
    vec3_zero, vec3_one, vec3_two, vec2_zero, vec2_one]
  by_cases h : evalRelTerm α ρ a ≤ evalRelTerm α ρ b
  · simp [h, Nat.min_eq_left h]
  · simp [h, Nat.min_eq_right (Nat.le_of_not_le h)]

/-- Evaluation of `relHalvePowTerm`. -/
@[simp] theorem evalRelTerm_relHalvePow (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat)
    (t d : RelPV1Term ctx) :
    evalRelTerm α ρ (relHalvePowTerm t d) =
      2 ^ (bitLen (evalRelTerm α ρ t) - bitLen (evalRelTerm α ρ d)) := by
  simp only [relHalvePowTerm, evalRelTerm, evalRelPV1_liftPure]
  have harg : (fun j => evalRelTerm α ρ (relVec2 t d j)) =
      vec2 (evalRelTerm α ρ t) (evalRelTerm α ρ d) := funext fun j => by
    dsimp only [relVec2, vec2]; split_ifs <;> rfl
  rw [harg, evalPV1Pure_halvePowFunc]; rfl

/-- Quantifier-free open arithmetic identities `RelArithAx` for `relAddTerm`, `relMinTerm`, and
`relHalvePowTerm`, mirroring `BoundedArithmeticCollapseCore.ArithBasicAx`. -/
inductive RelArithAx : (ctx : Nat) → RelBussForm ctx → Prop
  | subst {ctx₀ ctx : Nat} (σ : Fin ctx₀ → RelPV1Term ctx) {φ : RelBussForm ctx₀} :
      RelArithAx ctx₀ φ → RelArithAx ctx (φ.subst σ)
  | addZeroLeft {ctx : Nat} (t : RelPV1Term ctx) :
      RelArithAx ctx (.eq (relAddTerm relZeroTerm t) t)
  | addOneSucc {ctx : Nat} (t : RelPV1Term ctx) :
      RelArithAx ctx (.eq (relAddTerm t relOneTerm) (relSuccTerm t))
  | addAssoc {ctx : Nat} (a b c : RelPV1Term ctx) :
      RelArithAx ctx (.eq (relAddTerm (relAddTerm a b) c) (relAddTerm a (relAddTerm b c)))
  | addS0Self {ctx : Nat} (a : RelPV1Term ctx) :
      RelArithAx ctx (.eq (relAddTerm a a) (relS0Term a))
  | minEqLeft {ctx : Nat} (a b : RelPV1Term ctx) :
      RelArithAx ctx (.impl (.le a b) (.eq (relMinTerm a b) a))
  | minEqRight {ctx : Nat} (a b : RelPV1Term ctx) :
      RelArithAx ctx (.impl (.le b a) (.eq (relMinTerm a b) b))
  | ltSucc {ctx : Nat} (a b : RelPV1Term ctx) :
      RelArithAx ctx (.disj (.le a b) (.le (relSuccTerm b) a))
  | halvePowZero {ctx : Nat} (t : RelPV1Term ctx) :
      RelArithAx ctx (.le (relSuccTerm t) (relHalvePowTerm t relZeroTerm))
  | halvePowSelf {ctx : Nat} (t : RelPV1Term ctx) :
      RelArithAx ctx (.eq (relHalvePowTerm t t) relOneTerm)
  | halvePowStep {ctx : Nat} (t d : RelPV1Term ctx) :
      RelArithAx ctx (.impl (.le relOneTerm d)
        (.disj (.conj (.eq (relHalvePowTerm t (relHalfTerm d)) relOneTerm)
                      (.eq (relHalvePowTerm t d) relOneTerm))
               (.eq (relHalvePowTerm t (relHalfTerm d)) (relS0Term (relHalvePowTerm t d)))))

/-- Every `RelArithAx` identity is quantifier-free (`IsRelOpen = true`). -/
theorem relArithAx_isRelOpen {ctx : Nat} {φ : RelBussForm ctx} (h : RelArithAx ctx φ) :
    IsRelOpen φ = true := by
  induction h with
  | subst σ _ ih => rw [isRelOpen_subst]; exact ih
  | _ => rfl

/-- Standard-model soundness of `RelArithAx` across all oracles `α : Oracle` (`100%` choice-free). -/
theorem relArithAx_sound (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) {φ : RelBussForm ctx}
    (h : RelArithAx ctx φ) : RelSat α ρ φ := by
  induction h with
  | subst σ _ ih => exact (relSat_subst α σ ρ _).mpr (ih _)
  | addZeroLeft t => simp [RelSat]
  | addOneSucc t => simp [RelSat]
  | addAssoc a b c => simp [RelSat, Nat.add_assoc]
  | addS0Self a => simp only [RelSat, evalRelTerm_relAdd, evalRelTerm_s0]; omega
  | minEqLeft a b => simp only [RelSat, evalRelTerm_relMin]; exact Nat.min_eq_left
  | minEqRight a b => simp only [RelSat, evalRelTerm_relMin]; exact Nat.min_eq_right
  | ltSucc a b => simp only [RelSat, evalRelTerm_succ]; omega
  | halvePowZero t =>
      simp only [RelSat, evalRelTerm_succ, evalRelTerm_relHalvePow, evalRelTerm_zero,
        bitLen_zero, Nat.sub_zero]
      exact lt_two_pow_bitLen _
  | halvePowSelf t => simp [RelSat]
  | halvePowStep t d =>
      simp only [RelSat, evalRelTerm_one, evalRelTerm_relHalvePow, evalRelTerm_half,
        evalRelTerm_s0]
      intro hd1
      have hbit : bitLen (evalRelTerm α ρ d) = bitLen (evalRelTerm α ρ d / 2) + 1 :=
        bitLen_pos (by omega)
      rcases Nat.lt_or_ge (bitLen (evalRelTerm α ρ d / 2)) (bitLen (evalRelTerm α ρ t)) with hlt | hge
      · right
        have hsub : bitLen (evalRelTerm α ρ t) - bitLen (evalRelTerm α ρ d / 2) =
            (bitLen (evalRelTerm α ρ t) - bitLen (evalRelTerm α ρ d)) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
      · left
        rw [show bitLen (evalRelTerm α ρ t) - bitLen (evalRelTerm α ρ d / 2) = 0 by omega,
          show bitLen (evalRelTerm α ρ t) - bitLen (evalRelTerm α ρ d) = 0 by omega, Nat.pow_zero]
        exact ⟨rfl, rfl⟩

/-! ### Section 1B: Relativized `S²₂(α)` & `T²₂(α)` Sequent Calculi and Soundness -/

/-- System selector for second-level relativized bounded arithmetic: `S²₂(α)` vs. `T²₂(α)`. -/
inductive RelHighSys : Type
  | s22
  | t22
  deriving DecidableEq

/-- Relativized free-cut-free Gentzen `LKB(α)` sequent proof calculus for `S²₂(α)` (`Σ₂ᵇ(α)-PIND`)
and `T²₂(α)` (`Σ₂ᵇ(α)-IND`). -/
inductive RelHighProof : RelHighSys → (ctx : Nat) → List (RelBussForm ctx) → List (RelBussForm ctx) → Type
  | ax {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx)
      (hΓ : φ ∈ Γ) (hΔ : φ ∈ Δ) : RelHighProof sys ctx Γ Δ
  | botL {sys ctx} (Γ Δ : List (RelBussForm ctx)) : RelHighProof sys ctx (.bot :: Γ) Δ
  | topR {sys ctx} (Γ Δ : List (RelBussForm ctx)) : RelHighProof sys ctx Γ (.top :: Δ)
  | basicAx {sys ctx} (Γ Δ : List (RelBussForm ctx)) {φ : RelBussForm ctx}
      (hb : RelBasicAx ctx φ) : RelHighProof sys ctx Γ (φ :: Δ)
  | arithAx {sys ctx} (Γ Δ : List (RelBussForm ctx)) {φ : RelBussForm ctx}
      (ha : RelArithAx ctx φ) : RelHighProof sys ctx Γ (φ :: Δ)
  | weakenL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelHighProof sys ctx Γ Δ → RelHighProof sys ctx (φ :: Γ) Δ
  | weakenR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelHighProof sys ctx Γ Δ → RelHighProof sys ctx Γ (φ :: Δ)
  | exchangeL {sys ctx} {Γ Γ' : List (RelBussForm ctx)} (Δ : List (RelBussForm ctx))
      (hp : Γ.Perm Γ') : RelHighProof sys ctx Γ Δ → RelHighProof sys ctx Γ' Δ
  | exchangeR {sys ctx} (Γ : List (RelBussForm ctx)) {Δ Δ' : List (RelBussForm ctx)}
      (hp : Δ.Perm Δ') : RelHighProof sys ctx Γ Δ → RelHighProof sys ctx Γ Δ'
  | contractL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelHighProof sys ctx (φ :: φ :: Γ) Δ → RelHighProof sys ctx (φ :: Γ) Δ
  | contractR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx) :
      RelHighProof sys ctx Γ (φ :: φ :: Δ) → RelHighProof sys ctx Γ (φ :: Δ)
  | negL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx)
      (hok : IsRelSigma1b φ = true ∨ IsRelPi1b φ = true) :
      RelHighProof sys ctx Γ (φ :: Δ) → RelHighProof sys ctx (.neg φ :: Γ) Δ
  | negR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm ctx)
      (hok : IsRelSigma1b φ = true ∨ IsRelPi1b φ = true) :
      RelHighProof sys ctx (φ :: Γ) Δ → RelHighProof sys ctx Γ (.neg φ :: Δ)
  | conjL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelHighProof sys ctx (φ :: ψ :: Γ) Δ → RelHighProof sys ctx (.conj φ ψ :: Γ) Δ
  | conjR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelHighProof sys ctx Γ (φ :: Δ) → RelHighProof sys ctx Γ (ψ :: Δ) →
      RelHighProof sys ctx Γ (.conj φ ψ :: Δ)
  | disjL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelHighProof sys ctx (φ :: Γ) Δ → RelHighProof sys ctx (ψ :: Γ) Δ →
      RelHighProof sys ctx (.disj φ ψ :: Γ) Δ
  | disjR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx) :
      RelHighProof sys ctx Γ (φ :: ψ :: Δ) → RelHighProof sys ctx Γ (.disj φ ψ :: Δ)
  | implL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx)
      (hok : IsRelSigma1b φ = true ∨ IsRelPi1b φ = true) :
      RelHighProof sys ctx Γ (φ :: Δ) → RelHighProof sys ctx (ψ :: Γ) Δ →
      RelHighProof sys ctx (.impl φ ψ :: Γ) Δ
  | implR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx)
      (hok : IsRelSigma1b φ = true ∨ IsRelPi1b φ = true) :
      RelHighProof sys ctx (φ :: Γ) (ψ :: Δ) → RelHighProof sys ctx Γ (.impl φ ψ :: Δ)
  | eqSubst {sys ctx} (t₁ t₂ : RelPV1Term ctx) (φ : RelBussForm (ctx + 1))
      (hok : IsRelSigma2b φ = true) :
      RelHighProof sys ctx [.eq t₁ t₂, φ.subst (relSubstOne t₁)] [φ.subst (relSubstOne t₂)]
  | cut {sys ctx} (Γ Δ : List (RelBussForm ctx)) (χ : RelBussForm ctx)
      (hok : IsRelSigma2b χ = true) :
      RelHighProof sys ctx Γ (χ :: Δ) → RelHighProof sys ctx (χ :: Γ) Δ → RelHighProof sys ctx Γ Δ
  | pindSigma2b {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm (ctx + 1))
      (hsys : sys = .s22) (hφ : IsRelSigma2b φ = true) (t : RelPV1Term ctx) :
      RelHighProof sys ctx Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) →
      RelHighProof sys (ctx + 1)
        ((.le relOneTerm (.var 0)) :: (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))) ::
          Γ.map weakenRelForm)
        (φ :: Δ.map weakenRelForm) →
      RelHighProof sys ctx Γ (φ.subst (relSubstOne t) :: Δ)
  | indSigma2b {sys ctx} (Γ Δ : List (RelBussForm ctx)) (φ : RelBussForm (ctx + 1))
      (hsys : sys = .t22) (hφ : IsRelSigma2b φ = true) (t : RelPV1Term ctx) :
      RelHighProof sys ctx Γ (φ.subst (relSubstOne relZeroTerm) :: Δ) →
      RelHighProof sys (ctx + 1) (φ :: Γ.map weakenRelForm)
        (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map weakenRelForm) →
      RelHighProof sys ctx Γ (φ.subst (relSubstOne t) :: Δ)
  | exBL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) :
      RelHighProof sys (ctx + 1)
        ((.le (.var 0) (weakenRelTerm t)) :: φ :: Γ.map weakenRelForm) (Δ.map weakenRelForm) →
      RelHighProof sys ctx (.exB t φ :: Γ) Δ
  | exBR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t u : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) :
      RelHighProof sys ctx Γ (.le u t :: Δ) →
      RelHighProof sys ctx Γ (φ.subst (relSubstOne u) :: Δ) →
      RelHighProof sys ctx Γ (.exB t φ :: Δ)
  | allBL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t u : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) (hπ : IsRelPi1b φ = true) :
      RelHighProof sys ctx Γ (.le u t :: Δ) →
      RelHighProof sys ctx (φ.subst (relSubstOne u) :: Γ) Δ →
      RelHighProof sys ctx (.allB t φ :: Γ) Δ
  | allBR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) :
      RelHighProof sys (ctx + 1)
        ((.le (.var 0) (weakenRelTerm t)) :: Γ.map weakenRelForm) (φ :: Δ.map weakenRelForm) →
      RelHighProof sys ctx Γ (.allB t φ :: Δ)
  | exSharpL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) :
      RelHighProof sys (ctx + 1)
        ((.le (.var 0) (relBitLenTerm (weakenRelTerm t))) :: φ :: Γ.map weakenRelForm)
        (Δ.map weakenRelForm) →
      RelHighProof sys ctx (.exSharp t φ :: Γ) Δ
  | exSharpR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t u : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) :
      RelHighProof sys ctx Γ (.le u (relBitLenTerm t) :: Δ) →
      RelHighProof sys ctx Γ (φ.subst (relSubstOne u) :: Δ) →
      RelHighProof sys ctx Γ (.exSharp t φ :: Δ)
  | allSharpL {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t u : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) :
      RelHighProof sys ctx Γ (.le u (relBitLenTerm t) :: Δ) →
      RelHighProof sys ctx (φ.subst (relSubstOne u) :: Γ) Δ →
      RelHighProof sys ctx (.allSharp t φ :: Γ) Δ
  | allSharpR {sys ctx} (Γ Δ : List (RelBussForm ctx)) (t : RelPV1Term ctx)
      (φ : RelBussForm (ctx + 1)) :
      RelHighProof sys (ctx + 1)
        ((.le (.var 0) (relBitLenTerm (weakenRelTerm t))) :: Γ.map weakenRelForm)
        (φ :: Δ.map weakenRelForm) →
      RelHighProof sys ctx Γ (.allSharp t φ :: Δ)

/-- Relativized `S²₂(α)` sequent proof (`Σ₂ᵇ(α)-PIND`). -/
abbrev RelS22AlphaProof (ctx : Nat) (Γ Δ : List (RelBussForm ctx)) : Type :=
  RelHighProof .s22 ctx Γ Δ

/-- Relativized `T²₂(α)` sequent proof (`Σ₂ᵇ(α)-IND`). -/
abbrev RelT22AlphaProof (ctx : Nat) (Γ Δ : List (RelBussForm ctx)) : Type :=
  RelHighProof .t22 ctx Γ Δ

/-- Choice-free standard-model soundness of `RelHighProof` (`RelS22AlphaProof` and `RelT22AlphaProof`)
across all total oracles `α : Oracle`. -/
theorem relHighProof_sound (α : Oracle) {sys : RelHighSys} {ctx : Nat}
    {Γ Δ : List (RelBussForm ctx)} (π : RelHighProof sys ctx Γ Δ) :
    ∀ (ρ : Fin ctx → Nat), AllSat α ρ Γ → AnySat α ρ Δ := by
  induction π with
  | ax _ _ φ hΓ hΔ => exact fun ρ h => ⟨φ, hΔ, h φ hΓ⟩
  | botL _ _ => exact fun ρ h => False.elim (h .bot List.mem_cons_self)
  | topR _ _ => exact fun _ _ => ⟨.top, List.mem_cons_self, trivial⟩
  | basicAx _ _ hb =>
      exact fun ρ _ => ⟨_, List.mem_cons_self,
        (relEvalSigma0b_iff_relSat α ρ (relBasicAx_isRelSigma0b hb)).mp (relBasicAx_sound α ρ hb)⟩
  | arithAx _ _ ha => exact fun ρ _ => ⟨_, List.mem_cons_self, relArithAx_sound α ρ ha⟩
  | weakenL _ _ _ _ ih => exact fun ρ hΓ => ih ρ (fun ψ hm => hΓ ψ (.tail _ hm))
  | weakenR _ _ _ _ ih =>
      exact fun ρ hΓ => let ⟨ψ, hm, hs⟩ := ih ρ hΓ; ⟨ψ, .tail _ hm, hs⟩
  | exchangeL _ hp _ ih =>
      exact fun ρ hΓ => ih ρ (fun ψ hm => hΓ ψ (hp.mem_iff.mp hm))
  | exchangeR _ hp _ ih =>
      exact fun ρ hΓ => let ⟨ψ, hm, hs⟩ := ih ρ hΓ; ⟨ψ, hp.mem_iff.mp hm, hs⟩
  | contractL _ _ _ _ ih =>
      exact fun ρ hΓ => ih ρ (fun ψ hm => by
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hΓ ψ List.mem_cons_self
        · exact hΓ ψ hm')
  | contractR _ _ _ _ ih =>
      intro ρ hΓ
      rcases ih ρ hΓ with ⟨ψ, hm, hs⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ⟨ψ, List.mem_cons_self, hs⟩
      · exact ⟨ψ, hm', hs⟩
  | negL _ _ φ _ _ ih =>
      intro ρ hΓ
      rcases ih ρ (fun ψ hm => hΓ ψ (.tail _ hm)) with ⟨ψ, hm, hs⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact False.elim (hΓ (.neg ψ) List.mem_cons_self hs)
      · exact ⟨ψ, hm', hs⟩
  | negR _ _ φ _ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em (RelSat α ρ φ) (decidableRelSat α ρ φ) with hs | hns
      · exact let ⟨ψ, hm, hψ⟩ := ih ρ (fun χ hm' => by
          rcases List.mem_cons.mp hm' with rfl | hm''
          · exact hs
          · exact hΓ χ hm'')
        ⟨ψ, .tail _ hm, hψ⟩
      · exact ⟨.neg φ, List.mem_cons_self, hns⟩
  | conjL _ _ φ ψ _ ih =>
      exact fun ρ hΓ =>
        let hc := hΓ (.conj φ ψ) List.mem_cons_self
        ih ρ (fun χ hm => by
          rcases List.mem_cons.mp hm with rfl | hm1
          · exact hc.1
          · rcases List.mem_cons.mp hm1 with rfl | hm2
            · exact hc.2
            · exact hΓ χ (.tail _ hm2))
  | conjR _ _ φ ψ _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases ih₁ ρ hΓ with ⟨χ₁, hm₁, hs₁⟩
      rcases List.mem_cons.mp hm₁ with rfl | hm₁'
      · rcases ih₂ ρ hΓ with ⟨χ₂, hm₂, hs₂⟩
        rcases List.mem_cons.mp hm₂ with rfl | hm₂'
        · exact ⟨.conj χ₁ χ₂, List.mem_cons_self, ⟨hs₁, hs₂⟩⟩
        · exact ⟨χ₂, .tail _ hm₂', hs₂⟩
      · exact ⟨χ₁, .tail _ hm₁', hs₁⟩
  | disjL _ _ φ ψ _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases hΓ (.disj φ ψ) List.mem_cons_self with hφ | hψ
      · exact ih₁ ρ (fun χ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hφ
          · exact hΓ χ (.tail _ hm'))
      · exact ih₂ ρ (fun χ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hψ
          · exact hΓ χ (.tail _ hm'))
  | disjR _ _ φ ψ _ ih =>
      intro ρ hΓ
      rcases ih ρ hΓ with ⟨χ, hm, hs⟩
      rcases List.mem_cons.mp hm with rfl | hm1
      · exact ⟨.disj χ ψ, List.mem_cons_self, Or.inl hs⟩
      · rcases List.mem_cons.mp hm1 with rfl | hm2
        · exact ⟨.disj φ χ, List.mem_cons_self, Or.inr hs⟩
        · exact ⟨χ, .tail _ hm2, hs⟩
  | implL _ _ φ ψ _ _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases ih₁ ρ (fun χ hm => hΓ χ (.tail _ hm)) with ⟨χ, hm, hs⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hψ := hΓ (.impl χ ψ) List.mem_cons_self hs
        exact ih₂ ρ (fun ξ hm₂ => by
          rcases List.mem_cons.mp hm₂ with rfl | hm₂'
          · exact hψ
          · exact hΓ ξ (.tail _ hm₂'))
      · exact ⟨χ, hm', hs⟩
  | implR _ _ φ ψ _ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em (RelSat α ρ φ) (decidableRelSat α ρ φ) with hs | hns
      · rcases ih ρ (fun χ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact hs
          · exact hΓ χ hm') with ⟨χ, hm, hχ⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨.impl φ χ, List.mem_cons_self, fun _ => hχ⟩
        · exact ⟨χ, .tail _ hm', hχ⟩
      · exact ⟨.impl φ ψ, List.mem_cons_self, fun hf => False.elim (hns hf)⟩
  | eqSubst t₁ t₂ φ _ =>
      intro ρ hΓ
      have heq : evalRelTerm α ρ t₁ = evalRelTerm α ρ t₂ := hΓ (.eq t₁ t₂) List.mem_cons_self
      have h1 := (relSat_substOne α ρ t₁ φ).mp
        (hΓ (φ.subst (relSubstOne t₁)) (.tail _ List.mem_cons_self))
      rw [heq] at h1
      exact ⟨φ.subst (relSubstOne t₂), List.mem_cons_self, (relSat_substOne α ρ t₂ φ).mpr h1⟩
  | cut _ _ χ _ _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases ih₁ ρ hΓ with ⟨ξ, hm, hs⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact ih₂ ρ (fun ζ hm₂ => by
          rcases List.mem_cons.mp hm₂ with rfl | hm₂'
          · exact hs
          · exact hΓ ζ hm₂')
      · exact ⟨ξ, hm', hs⟩
  | pindSigma2b Γ Δ φ _ _ t _ _ ih₀ ihs =>
      intro ρ hΓ
      rcases @Decidable.em (AnySat α ρ Δ) (decidableAnySat α ρ Δ) with hΔ | hnΔ
      · exact let ⟨δ, hδ, hs⟩ := hΔ; ⟨δ, .tail _ hδ, hs⟩
      · have hbase : RelSat α (consEnv 0 ρ) φ := by
          rcases ih₀ ρ hΓ with ⟨ξ, hm, hξ⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact (relSat_substOne α ρ relZeroTerm φ).mp hξ
          · exact False.elim (hnΔ ⟨ξ, hm', hξ⟩)
        have hgen : ∀ v : Nat, RelSat α (consEnv v ρ) φ := fun v => by
          induction v using Nat.strongRecOn with
          | ind v ih =>
              cases v with
              | zero => exact hbase
              | succ m =>
                  have hhalf : RelSat α (consEnv (m + 1) ρ)
                      (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))) :=
                    (relSat_substZeroInPlace α (m + 1) ρ (relHalfTerm (.var 0)) φ).mpr
                      (ih ((m + 1) / 2) (by omega))
                  rcases ihs (consEnv (m + 1) ρ) (fun χ hm => by
                    rcases List.mem_cons.mp hm with rfl | hm1
                    · change 1 ≤ m + 1; omega
                    · rcases List.mem_cons.mp hm1 with rfl | hm2
                      · exact hhalf
                      · rcases List.mem_map.mp hm2 with ⟨γ, hγ, rfl⟩
                        exact (relSat_weaken α (m + 1) ρ γ).mpr (hΓ γ hγ)) with ⟨ξ, hm, hξ⟩
                  rcases List.mem_cons.mp hm with rfl | hm'
                  · exact hξ
                  · rcases List.mem_map.mp hm' with ⟨δ, hδ, rfl⟩
                    exact False.elim (hnΔ ⟨δ, hδ, (relSat_weaken α (m + 1) ρ δ).mp hξ⟩)
        exact ⟨φ.subst (relSubstOne t), List.mem_cons_self,
          (relSat_substOne α ρ t φ).mpr (hgen (evalRelTerm α ρ t))⟩
  | indSigma2b Γ Δ φ _ _ t _ _ ih₀ ihs =>
      intro ρ hΓ
      rcases @Decidable.em (AnySat α ρ Δ) (decidableAnySat α ρ Δ) with hΔ | hnΔ
      · exact let ⟨δ, hδ, hs⟩ := hΔ; ⟨δ, .tail _ hδ, hs⟩
      · have hbase : RelSat α (consEnv 0 ρ) φ := by
          rcases ih₀ ρ hΓ with ⟨ξ, hm, hξ⟩
          rcases List.mem_cons.mp hm with rfl | hm'
          · exact (relSat_substOne α ρ relZeroTerm φ).mp hξ
          · exact False.elim (hnΔ ⟨ξ, hm', hξ⟩)
        have hgen : ∀ v : Nat, RelSat α (consEnv v ρ) φ := by
          intro v; induction v with
          | zero => exact hbase
          | succ k ih =>
              rcases ihs (consEnv k ρ) (fun χ hm => by
                rcases List.mem_cons.mp hm with rfl | hm'
                · exact ih
                · rcases List.mem_map.mp hm' with ⟨γ, hγ, rfl⟩
                  exact (relSat_weaken α k ρ γ).mpr (hΓ γ hγ)) with ⟨ξ, hm, hξ⟩
              rcases List.mem_cons.mp hm with rfl | hm'
              · have hsuc := (relSat_substZeroInPlace α k ρ (relSuccTerm (.var 0)) φ).mp hξ
                simpa only [evalRelTerm_succ, evalRelTerm, consEnv_zero] using hsuc
              · rcases List.mem_map.mp hm' with ⟨δ, hδ, rfl⟩
                exact False.elim (hnΔ ⟨δ, hδ, (relSat_weaken α k ρ δ).mp hξ⟩)
        exact ⟨φ.subst (relSubstOne t), List.mem_cons_self,
          (relSat_substOne α ρ t φ).mpr (hgen (evalRelTerm α ρ t))⟩
  | exBL _ _ t φ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hφy⟩ := hΓ (.exB t φ) List.mem_cons_self
      rcases ih (consEnv y ρ) (fun χ hm => by
        rcases List.mem_cons.mp hm with rfl | hm1
        · change y ≤ evalRelTerm α (consEnv y ρ) (weakenRelTerm t)
          rwa [weakenRelTerm, evalRelTerm_weaken]
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact hφy
          · rcases List.mem_map.mp hm2 with ⟨γ, hγ, rfl⟩
            exact (relSat_weaken α y ρ γ).mpr (hΓ γ (.tail _ hγ))) with ⟨ξ, hm, hξ⟩
      rcases List.mem_map.mp hm with ⟨δ, hδ, rfl⟩
      exact ⟨δ, hδ, (relSat_weaken α y ρ δ).mp hξ⟩
  | exBR _ _ t u φ _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases ih₁ ρ hΓ with ⟨ξ₁, hm₁, hs₁⟩
      rcases List.mem_cons.mp hm₁ with rfl | hm₁'
      · rcases ih₂ ρ hΓ with ⟨ξ₂, hm₂, hs₂⟩
        rcases List.mem_cons.mp hm₂ with rfl | hm₂'
        · exact ⟨.exB t φ, List.mem_cons_self,
            ⟨evalRelTerm α ρ u, hs₁, (relSat_substOne α ρ u φ).mp hs₂⟩⟩
        · exact ⟨ξ₂, .tail _ hm₂', hs₂⟩
      · exact ⟨ξ₁, .tail _ hm₁', hs₁⟩
  | allBL _ _ t u φ _ _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases ih₁ ρ (fun χ hm => hΓ χ (.tail _ hm)) with ⟨ξ, hm, hs⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hall := hΓ (.allB t φ) List.mem_cons_self (evalRelTerm α ρ u) hs
        exact ih₂ ρ (fun χ hm₂ => by
          rcases List.mem_cons.mp hm₂ with rfl | hm₂'
          · exact (relSat_substOne α ρ u φ).mpr hall
          · exact hΓ χ (.tail _ hm₂'))
      · exact ⟨ξ, hm', hs⟩
  | allBR _ Δ t φ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em (AnySat α ρ Δ) (decidableAnySat α ρ Δ) with hΔ | hnΔ
      · exact let ⟨δ, hδ, hs⟩ := hΔ; ⟨δ, .tail _ hδ, hs⟩
      · refine ⟨.allB t φ, List.mem_cons_self, fun y hy => ?_⟩
        rcases ih (consEnv y ρ) (fun χ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · change y ≤ evalRelTerm α (consEnv y ρ) (weakenRelTerm t)
            rwa [weakenRelTerm, evalRelTerm_weaken]
          · rcases List.mem_map.mp hm' with ⟨γ, hγ, rfl⟩
            exact (relSat_weaken α y ρ γ).mpr (hΓ γ hγ)) with ⟨ξ, hm, hξ⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hξ
        · rcases List.mem_map.mp hm' with ⟨δ, hδ, rfl⟩
          exact False.elim (hnΔ ⟨δ, hδ, (relSat_weaken α y ρ δ).mp hξ⟩)
  | exSharpL _ _ t φ _ ih =>
      intro ρ hΓ
      obtain ⟨y, hy, hφy⟩ := hΓ (.exSharp t φ) List.mem_cons_self
      rcases ih (consEnv y ρ) (fun χ hm => by
        rcases List.mem_cons.mp hm with rfl | hm1
        · change y ≤ evalRelTerm α (consEnv y ρ) (relBitLenTerm (weakenRelTerm t))
          rwa [evalRelTerm_bitLen, weakenRelTerm, evalRelTerm_weaken]
        · rcases List.mem_cons.mp hm1 with rfl | hm2
          · exact hφy
          · rcases List.mem_map.mp hm2 with ⟨γ, hγ, rfl⟩
            exact (relSat_weaken α y ρ γ).mpr (hΓ γ (.tail _ hγ))) with ⟨ξ, hm, hξ⟩
      rcases List.mem_map.mp hm with ⟨δ, hδ, rfl⟩
      exact ⟨δ, hδ, (relSat_weaken α y ρ δ).mp hξ⟩
  | exSharpR _ _ t u φ _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases ih₁ ρ hΓ with ⟨ξ₁, hm₁, hs₁⟩
      rcases List.mem_cons.mp hm₁ with rfl | hm₁'
      · rcases ih₂ ρ hΓ with ⟨ξ₂, hm₂, hs₂⟩
        rcases List.mem_cons.mp hm₂ with rfl | hm₂'
        · exact ⟨.exSharp t φ, List.mem_cons_self,
            ⟨evalRelTerm α ρ u,
              by simpa [RelSat, evalRelTerm_bitLen] using hs₁,
              (relSat_substOne α ρ u φ).mp hs₂⟩⟩
        · exact ⟨ξ₂, .tail _ hm₂', hs₂⟩
      · exact ⟨ξ₁, .tail _ hm₁', hs₁⟩
  | allSharpL _ _ t u φ _ _ ih₁ ih₂ =>
      intro ρ hΓ
      rcases ih₁ ρ (fun χ hm => hΓ χ (.tail _ hm)) with ⟨ξ, hm, hs⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · have hall := hΓ (.allSharp t φ) List.mem_cons_self (evalRelTerm α ρ u)
          (by simpa [RelSat, evalRelTerm_bitLen] using hs)
        exact ih₂ ρ (fun χ hm₂ => by
          rcases List.mem_cons.mp hm₂ with rfl | hm₂'
          · exact (relSat_substOne α ρ u φ).mpr hall
          · exact hΓ χ (.tail _ hm₂'))
      · exact ⟨ξ, hm', hs⟩
  | allSharpR _ Δ t φ _ ih =>
      intro ρ hΓ
      rcases @Decidable.em (AnySat α ρ Δ) (decidableAnySat α ρ Δ) with hΔ | hnΔ
      · exact let ⟨δ, hδ, hs⟩ := hΔ; ⟨δ, .tail _ hδ, hs⟩
      · refine ⟨.allSharp t φ, List.mem_cons_self, fun y hy => ?_⟩
        rcases ih (consEnv y ρ) (fun χ hm => by
          rcases List.mem_cons.mp hm with rfl | hm'
          · change y ≤ evalRelTerm α (consEnv y ρ) (relBitLenTerm (weakenRelTerm t))
            rwa [evalRelTerm_bitLen, weakenRelTerm, evalRelTerm_weaken]
          · rcases List.mem_map.mp hm' with ⟨γ, hγ, rfl⟩
            exact (relSat_weaken α y ρ γ).mpr (hΓ γ hγ)) with ⟨ξ, hm, hξ⟩
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact hξ
        · rcases List.mem_map.mp hm' with ⟨δ, hδ, rfl⟩
          exact False.elim (hnΔ ⟨δ, hδ, (relSat_weaken α y ρ δ).mp hξ⟩)

/-! ### Section 1C: Syntactic Inclusions `S¹₂(α) ⊆ T¹₂(α) ⊆ S²₂(α) ⊆ T²₂(α)` -/

private theorem relPV1Term_rename_rename_loc {a b c : Nat} (r₁ : Fin a → Fin b) (r₂ : Fin b → Fin c) :
    ∀ t : RelPV1Term a, (t.rename r₁).rename r₂ = t.rename (r₂ ∘ r₁)
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelPV1Term.rename]; congr 1; funext j; exact relPV1Term_rename_rename_loc r₁ r₂ _

private theorem relPV1Term_rename_subst_loc {a b c d : Nat} (r : Fin a → Fin b) (r' : Fin c → Fin d)
    (τ₁ : Fin a → RelPV1Term c) (τ₂ : Fin b → RelPV1Term d)
    (h : ∀ i, τ₂ (r i) = (τ₁ i).rename r') :
    ∀ t : RelPV1Term a, (t.rename r).subst τ₂ = (t.subst τ₁).rename r'
  | .var i => h i
  | .app _ _ => by
      simp only [RelPV1Term.rename, RelPV1Term.subst]
      congr 1; funext j; exact relPV1Term_rename_subst_loc r r' τ₁ τ₂ h _

private theorem relBussForm_rename_subst_loc {a b c d : Nat} (r : Fin a → Fin b) (r' : Fin c → Fin d)
    (τ₁ : Fin a → RelPV1Term c) (τ₂ : Fin b → RelPV1Term d)
    (h : ∀ i, τ₂ (r i) = (τ₁ i).rename r') :
    ∀ φ : RelBussForm a, (φ.rename r).subst τ₂ = (φ.subst τ₁).rename r'
  | .bot | .top => rfl
  | .eq _ _ | .le _ _ => by
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_rename_subst_loc r r' τ₁ τ₂ h]
  | .neg φ => congrArg RelBussForm.neg (relBussForm_rename_subst_loc r r' τ₁ τ₂ h φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj
      (relBussForm_rename_subst_loc r r' τ₁ τ₂ h φ) (relBussForm_rename_subst_loc r r' τ₁ τ₂ h ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj
      (relBussForm_rename_subst_loc r r' τ₁ τ₂ h φ) (relBussForm_rename_subst_loc r r' τ₁ τ₂ h ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl
      (relBussForm_rename_subst_loc r r' τ₁ τ₂ h φ) (relBussForm_rename_subst_loc r r' τ₁ τ₂ h ψ)
  | .exB _ _ | .allB _ _ | .exSharp _ _ | .allSharp _ _ => by
      have hlift : ∀ i : Fin (a + 1),
          liftRelSubst τ₂ (liftRen r i) = (liftRelSubst τ₁ i).rename (liftRen r') := by
        intro i; cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            simp only [liftRen, liftRelSubst, Fin.cases_succ, h j, relPV1Term_rename_rename_loc]
            rfl
      simp only [RelBussForm.rename, RelBussForm.subst, relPV1Term_rename_subst_loc r r' τ₁ τ₂ h,
        relBussForm_rename_subst_loc (liftRen r) (liftRen r') (liftRelSubst τ₁) (liftRelSubst τ₂)
          hlift]

private theorem relPV1Term_subst_subst_loc {a b c : Nat}
    (σ₁ : Fin a → RelPV1Term b) (σ₂ : Fin b → RelPV1Term c) :
    ∀ t : RelPV1Term a, (t.subst σ₁).subst σ₂ = t.subst (fun i => (σ₁ i).subst σ₂)
  | .var _ => rfl
  | .app _ _ => by
      simp only [RelPV1Term.subst]; congr 1; funext j; exact relPV1Term_subst_subst_loc σ₁ σ₂ _

private theorem relBussForm_subst_subst_loc {a b c : Nat}
    (σ₁ : Fin a → RelPV1Term b) (σ₂ : Fin b → RelPV1Term c) :
    ∀ φ : RelBussForm a, (φ.subst σ₁).subst σ₂ = φ.subst (fun i => (σ₁ i).subst σ₂)
  | .bot | .top => rfl
  | .eq _ _ | .le _ _ => by simp only [RelBussForm.subst, relPV1Term_subst_subst_loc]
  | .neg φ => congrArg RelBussForm.neg (relBussForm_subst_subst_loc σ₁ σ₂ φ)
  | .conj φ ψ => congrArg₂ RelBussForm.conj
      (relBussForm_subst_subst_loc σ₁ σ₂ φ) (relBussForm_subst_subst_loc σ₁ σ₂ ψ)
  | .disj φ ψ => congrArg₂ RelBussForm.disj
      (relBussForm_subst_subst_loc σ₁ σ₂ φ) (relBussForm_subst_subst_loc σ₁ σ₂ ψ)
  | .impl φ ψ => congrArg₂ RelBussForm.impl
      (relBussForm_subst_subst_loc σ₁ σ₂ φ) (relBussForm_subst_subst_loc σ₁ σ₂ ψ)
  | .exB _ _ | .allB _ _ | .exSharp _ _ | .allSharp _ _ => by
      have hlift : (fun i => (liftRelSubst σ₁ i).subst (liftRelSubst σ₂)) =
          liftRelSubst (fun i => (σ₁ i).subst σ₂) := by
        funext i; cases i using Fin.cases with
        | zero => rfl
        | succ j =>
            simp only [liftRelSubst, Fin.cases_succ]
            exact relPV1Term_rename_subst_loc Fin.succ Fin.succ σ₂ (liftRelSubst σ₂)
              (fun _ => rfl) (σ₁ j)
      simp only [RelBussForm.subst, relPV1Term_subst_subst_loc, relBussForm_subst_subst_loc, hlift]

private theorem relPV1Term_rename_id_loc {ctx : Nat} : ∀ t : RelPV1Term ctx, t.rename id = t
  | .var _ => rfl
  | .app _ _ => by simp only [RelPV1Term.rename]; congr 1; funext j; exact relPV1Term_rename_id_loc _

private theorem relPV1Term_subst_id_loc {ctx : Nat} :
    ∀ t : RelPV1Term ctx, t.subst RelPV1Term.var = t
  | .var _ => rfl
  | .app _ _ => by simp only [RelPV1Term.subst]; congr 1; funext j; exact relPV1Term_subst_id_loc _

private theorem liftRen_id_loc {ctx : Nat} : (liftRen (id : Fin ctx → Fin ctx)) = id := by
  funext i; cases i using Fin.cases <;> rfl

private theorem relBussForm_rename_id_loc : ∀ {ctx : Nat} (φ : RelBussForm ctx), φ.rename id = φ
  | _, .bot | _, .top => rfl
  | _, .eq _ _ | _, .le _ _ => by simp only [RelBussForm.rename, relPV1Term_rename_id_loc]
  | _, .neg φ => congrArg RelBussForm.neg (relBussForm_rename_id_loc φ)
  | _, .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_rename_id_loc φ) (relBussForm_rename_id_loc ψ)
  | _, .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_rename_id_loc φ) (relBussForm_rename_id_loc ψ)
  | _, .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_rename_id_loc φ) (relBussForm_rename_id_loc ψ)
  | _, .exB t φ =>
      congrArg₂ RelBussForm.exB (relPV1Term_rename_id_loc t)
        (by rw [liftRen_id_loc]; exact relBussForm_rename_id_loc φ)
  | _, .allB t φ =>
      congrArg₂ RelBussForm.allB (relPV1Term_rename_id_loc t)
        (by rw [liftRen_id_loc]; exact relBussForm_rename_id_loc φ)
  | _, .exSharp t φ =>
      congrArg₂ RelBussForm.exSharp (relPV1Term_rename_id_loc t)
        (by rw [liftRen_id_loc]; exact relBussForm_rename_id_loc φ)
  | _, .allSharp t φ =>
      congrArg₂ RelBussForm.allSharp (relPV1Term_rename_id_loc t)
        (by rw [liftRen_id_loc]; exact relBussForm_rename_id_loc φ)

private theorem relBussForm_subst_id_loc :
    ∀ {ctx : Nat} (φ : RelBussForm ctx), φ.subst RelPV1Term.var = φ
  | _, .bot | _, .top => rfl
  | _, .eq _ _ | _, .le _ _ => by simp only [RelBussForm.subst, relPV1Term_subst_id_loc]
  | _, .neg φ => congrArg RelBussForm.neg (relBussForm_subst_id_loc φ)
  | _, .conj φ ψ => congrArg₂ RelBussForm.conj (relBussForm_subst_id_loc φ) (relBussForm_subst_id_loc ψ)
  | _, .disj φ ψ => congrArg₂ RelBussForm.disj (relBussForm_subst_id_loc φ) (relBussForm_subst_id_loc ψ)
  | _, .impl φ ψ => congrArg₂ RelBussForm.impl (relBussForm_subst_id_loc φ) (relBussForm_subst_id_loc ψ)
  | ctx, .exB _ φ | ctx, .allB _ φ | ctx, .exSharp _ φ | ctx, .allSharp _ φ => by
      have hlift : liftRelSubst (ctx₁ := ctx) (ctx₂ := ctx) RelPV1Term.var = RelPV1Term.var := by
        funext i; cases i using Fin.cases <;> rfl
      simp only [RelBussForm.subst, relPV1Term_subst_id_loc, hlift, relBussForm_subst_id_loc]

private theorem relSubstOne_weakenRelTerm_loc {ctx : Nat} (t u : RelPV1Term ctx) :
    (weakenRelTerm t).subst (relSubstOne u) = t := by
  simpa only [weakenRelTerm, relPV1Term_rename_id_loc, relPV1Term_subst_id_loc] using
    (relPV1Term_rename_subst_loc Fin.succ id RelPV1Term.var (relSubstOne u) (fun _ => rfl) t)

private theorem relSubstZeroInPlace_weakenRelTerm_loc {ctx : Nat} (t : RelPV1Term ctx)
    (u : RelPV1Term (ctx + 1)) :
    (weakenRelTerm t).subst (relSubstZeroInPlace u) = weakenRelTerm t := by
  simpa only [weakenRelTerm, relPV1Term_subst_id_loc] using
    (relPV1Term_rename_subst_loc Fin.succ Fin.succ RelPV1Term.var (relSubstZeroInPlace u)
      (fun _ => rfl) t)

private theorem relPV1Term_weaken_subst_loc {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (t : RelPV1Term ctx₁) :
    (weakenRelTerm t).subst (liftRelSubst σ) = weakenRelTerm (t.subst σ) :=
  relPV1Term_rename_subst_loc Fin.succ Fin.succ σ (liftRelSubst σ) (fun _ => rfl) t

private theorem map_weakenRelForm_subst_loc {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (Γ : List (RelBussForm ctx₁)) :
    (Γ.map weakenRelForm).map (RelBussForm.subst (liftRelSubst σ)) =
      (Γ.map (RelBussForm.subst σ)).map weakenRelForm := by
  rw [List.map_map, List.map_map]; congr 1; funext φ; exact relBussForm_weaken_subst σ φ

private theorem relVec2_subst_loc {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) :
    (fun j => (relVec2 a b j).subst σ) = relVec2 (a.subst σ) (b.subst σ) :=
  funext fun j => by dsimp only [relVec2, vec2]; split_ifs <;> rfl

private theorem relVec3_subst_loc {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b c : RelPV1Term ctx₁) :
    (fun j => (relVec3 a b c j).subst σ) = relVec3 (a.subst σ) (b.subst σ) (c.subst σ) :=
  funext fun j => by dsimp only [relVec3, vec3]; split_ifs <;> rfl

private theorem relShrTerm_subst_loc {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) :
    (relShrTerm a b).subst σ = relShrTerm (a.subst σ) (b.subst σ) :=
  congrArg (RelPV1Term.app (liftPureToRel shrFunc)) (relVec2_subst_loc σ a b)

private theorem relBitLenTerm_subst_loc {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a : RelPV1Term ctx₁) :
    (relBitLenTerm a).subst σ = relBitLenTerm (a.subst σ) := rfl

private theorem relHalfTerm_subst_loc {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a : RelPV1Term ctx₁) :
    (relHalfTerm a).subst σ = relHalfTerm (a.subst σ) := rfl

private theorem relSuccTerm_subst_loc {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a : RelPV1Term ctx₁) :
    (relSuccTerm a).subst σ = relSuccTerm (a.subst σ) := rfl

private theorem relAddTerm_subst_loc {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) :
    (relAddTerm a b).subst σ = relAddTerm (a.subst σ) (b.subst σ) :=
  congrArg (RelPV1Term.app (liftPureToRel addFunc)) (relVec2_subst_loc σ a b)

private theorem relMinTerm_subst_loc {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) :
    (relMinTerm a b).subst σ = relMinTerm (a.subst σ) (b.subst σ) := by
  simp only [relMinTerm, RelPV1Term.subst]
  congr 1; funext j; dsimp only [relVec3, vec3]; split_ifs with h0 h1
  · simp only [RelPV1Term.subst]; congr 1; exact relVec2_subst_loc σ a b
  · rfl
  · rfl

private theorem relHalvePowTerm_subst_loc {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    (a b : RelPV1Term ctx₁) :
    (relHalvePowTerm a b).subst σ = relHalvePowTerm (a.subst σ) (b.subst σ) :=
  congrArg (RelPV1Term.app (liftPureToRel halvePowFunc)) (relVec2_subst_loc σ a b)

private theorem sigOrPi_subst {ctx₁ ctx₂ : Nat} (σ : Fin ctx₁ → RelPV1Term ctx₂)
    {φ : RelBussForm ctx₁} (h : IsRelSigma1b φ = true ∨ IsRelPi1b φ = true) :
    IsRelSigma1b (φ.subst σ) = true ∨ IsRelPi1b (φ.subst σ) = true := by
  rcases h with h1 | h2
  · exact Or.inl (by rw [isRelSigma1b_subst]; exact h1)
  · exact Or.inr (by rw [isRelPi1b_subst]; exact h2)

/-- Simultaneous term substitution admissibility across `RelHighProof`. -/
def relHighProof_subst : ∀ {sys : RelHighSys} {ctx₁ ctx₂ : Nat}
    (σ : Fin ctx₁ → RelPV1Term ctx₂) {Γ Δ : List (RelBussForm ctx₁)},
    RelHighProof sys ctx₁ Γ Δ →
      RelHighProof sys ctx₂ (Γ.map (RelBussForm.subst σ)) (Δ.map (RelBussForm.subst σ))
  | _, _, _, σ, _, _, .ax _ _ φ hΓ hΔ =>
      .ax _ _ (φ.subst σ) (List.mem_map_of_mem hΓ) (List.mem_map_of_mem hΔ)
  | _, _, _, _, _, _, .botL _ _ => .botL _ _
  | _, _, _, _, _, _, .topR _ _ => .topR _ _
  | _, _, _, σ, _, _, .basicAx _ _ hb => .basicAx _ _ (.subst σ hb)
  | _, _, _, σ, _, _, .arithAx _ _ ha => .arithAx _ _ (.subst σ ha)
  | _, _, _, σ, _, _, .weakenL _ _ _ h => .weakenL _ _ _ (relHighProof_subst σ h)
  | _, _, _, σ, _, _, .weakenR _ _ _ h => .weakenR _ _ _ (relHighProof_subst σ h)
  | _, _, _, σ, _, _, .exchangeL _ hp h => .exchangeL _ (hp.map _) (relHighProof_subst σ h)
  | _, _, _, σ, _, _, .exchangeR _ hp h => .exchangeR _ (hp.map _) (relHighProof_subst σ h)
  | _, _, _, σ, _, _, .contractL _ _ _ h => .contractL _ _ _ (relHighProof_subst σ h)
  | _, _, _, σ, _, _, .contractR _ _ _ h => .contractR _ _ _ (relHighProof_subst σ h)
  | _, _, _, σ, _, _, .negL _ _ _ hok h =>
      .negL _ _ _ (sigOrPi_subst σ hok) (relHighProof_subst σ h)
  | _, _, _, σ, _, _, .negR _ _ _ hok h =>
      .negR _ _ _ (sigOrPi_subst σ hok) (relHighProof_subst σ h)
  | _, _, _, σ, _, _, .conjL _ _ _ _ h => .conjL _ _ _ _ (relHighProof_subst σ h)
  | _, _, _, σ, _, _, .conjR _ _ _ _ h₁ h₂ =>
      .conjR _ _ _ _ (relHighProof_subst σ h₁) (relHighProof_subst σ h₂)
  | _, _, _, σ, _, _, .disjL _ _ _ _ h₁ h₂ =>
      .disjL _ _ _ _ (relHighProof_subst σ h₁) (relHighProof_subst σ h₂)
  | _, _, _, σ, _, _, .disjR _ _ _ _ h => .disjR _ _ _ _ (relHighProof_subst σ h)
  | _, _, _, σ, _, _, .implL _ _ _ _ hok h₁ h₂ =>
      .implL _ _ _ _ (sigOrPi_subst σ hok) (relHighProof_subst σ h₁) (relHighProof_subst σ h₂)
  | _, _, _, σ, _, _, .implR _ _ _ _ hok h =>
      .implR _ _ _ _ (sigOrPi_subst σ hok) (relHighProof_subst σ h)
  | _, _, _, σ, _, _, .eqSubst t₁ t₂ φ hok => by
      simp only [List.map_cons, List.map_nil, RelBussForm.subst, relBussForm_substOne_subst]
      exact .eqSubst _ _ _ (by rw [isRelSigma2b_subst]; exact hok)
  | _, _, _, σ, _, _, .cut _ _ _ hok h₁ h₂ =>
      .cut _ _ _ (by rw [isRelSigma2b_subst]; exact hok)
        (relHighProof_subst σ h₁) (relHighProof_subst σ h₂)
  | _, _, _, σ, _, _, .pindSigma2b _ _ φ hsys hφ t h0 hs => by
      have hs' := relHighProof_subst (liftRelSubst σ) hs
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst,
        Fin.cases_zero, relBussForm_substZeroInPlace_subst, map_weakenRelForm_subst_loc,
        relHalfTerm_subst, relOneTerm_subst] at hs'
      have h0' := relHighProof_subst σ h0
      simp only [List.map_cons, relBussForm_substOne_subst, relZeroTerm_subst] at h0'
      rw [List.map_cons, relBussForm_substOne_subst]
      exact .pindSigma2b _ _ _ hsys (by rw [isRelSigma2b_subst]; exact hφ) (t.subst σ) h0' hs'
  | _, _, _, σ, _, _, .indSigma2b _ _ φ hsys hφ t h0 hs => by
      have hs' := relHighProof_subst (liftRelSubst σ) hs
      simp only [List.map_cons, relBussForm_substZeroInPlace_subst, RelPV1Term.subst, liftRelSubst,
        Fin.cases_zero, map_weakenRelForm_subst_loc, relSuccTerm_subst] at hs'
      have h0' := relHighProof_subst σ h0
      simp only [List.map_cons, relBussForm_substOne_subst, relZeroTerm_subst] at h0'
      rw [List.map_cons, relBussForm_substOne_subst]
      exact .indSigma2b _ _ _ hsys (by rw [isRelSigma2b_subst]; exact hφ) (t.subst σ) h0' hs'
  | _, _, _, σ, _, _, .exBL _ _ t φ h => by
      have h' := relHighProof_subst (liftRelSubst σ) h
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        relPV1Term_weaken_subst_loc, map_weakenRelForm_subst_loc] at h'
      exact .exBL _ _ (t.subst σ) (φ.subst (liftRelSubst σ)) h'
  | _, _, _, σ, _, _, .exBR _ _ t u φ hle hφ => by
      have hle' := relHighProof_subst σ hle; have hφ' := relHighProof_subst σ hφ
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst] at hle' hφ'
      exact .exBR _ _ (t.subst σ) (u.subst σ) (φ.subst (liftRelSubst σ)) hle' hφ'
  | _, _, _, σ, _, _, .allBL _ _ t u φ hπ hle hφ => by
      have hle' := relHighProof_subst σ hle; have hφ' := relHighProof_subst σ hφ
      simp only [List.map_cons, RelBussForm.subst, relBussForm_substOne_subst] at hle' hφ'
      exact .allBL _ _ (t.subst σ) (u.subst σ) (φ.subst (liftRelSubst σ))
        (by rw [isRelPi1b_subst]; exact hπ) hle' hφ'
  | _, _, _, σ, _, _, .allBR _ _ t φ h => by
      have h' := relHighProof_subst (liftRelSubst σ) h
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        relPV1Term_weaken_subst_loc, map_weakenRelForm_subst_loc] at h'
      exact .allBR _ _ (t.subst σ) (φ.subst (liftRelSubst σ)) h'
  | _, _, _, σ, _, _, .exSharpL _ _ t φ h => by
      have h' := relHighProof_subst (liftRelSubst σ) h
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        relBitLenTerm_subst_loc, relPV1Term_weaken_subst_loc, map_weakenRelForm_subst_loc] at h'
      exact .exSharpL _ _ (t.subst σ) (φ.subst (liftRelSubst σ)) h'
  | _, _, _, σ, _, _, .exSharpR _ _ t u φ hle hφ => by
      have hle' := relHighProof_subst σ hle; have hφ' := relHighProof_subst σ hφ
      simp only [List.map_cons, RelBussForm.subst, relBitLenTerm_subst_loc,
        relBussForm_substOne_subst] at hle' hφ'
      exact .exSharpR _ _ (t.subst σ) (u.subst σ) (φ.subst (liftRelSubst σ)) hle' hφ'
  | _, _, _, σ, _, _, .allSharpL _ _ t u φ hle hφ => by
      have hle' := relHighProof_subst σ hle; have hφ' := relHighProof_subst σ hφ
      simp only [List.map_cons, RelBussForm.subst, relBitLenTerm_subst_loc,
        relBussForm_substOne_subst] at hle' hφ'
      exact .allSharpL _ _ (t.subst σ) (u.subst σ) (φ.subst (liftRelSubst σ)) hle' hφ'
  | _, _, _, σ, _, _, .allSharpR _ _ t φ h => by
      have h' := relHighProof_subst (liftRelSubst σ) h
      simp only [List.map_cons, RelBussForm.subst, RelPV1Term.subst, liftRelSubst, Fin.cases_zero,
        relBitLenTerm_subst_loc, relPV1Term_weaken_subst_loc, map_weakenRelForm_subst_loc] at h'
      exact .allSharpR _ _ (t.subst σ) (φ.subst (liftRelSubst σ)) h'

private def relHighWeakenLList {sys : RelHighSys} :
    ∀ {ctx : Nat} (Λ Γ Δ : List (RelBussForm ctx)),
      RelHighProof sys ctx Γ Δ → RelHighProof sys ctx (Λ ++ Γ) Δ
  | _, [], _, _, h => h
  | _, φ :: Λ, Γ, Δ, h => .weakenL (Λ ++ Γ) Δ φ (relHighWeakenLList Λ Γ Δ h)

private def relHighWeakenRList {sys : RelHighSys} :
    ∀ {ctx : Nat} (Γ Λ Δ : List (RelBussForm ctx)),
      RelHighProof sys ctx Γ Δ → RelHighProof sys ctx Γ (Λ ++ Δ)
  | _, _, [], _, h => h
  | _, Γ, φ :: Λ, Δ, h => .weakenR Γ (Λ ++ Δ) φ (relHighWeakenRList Γ Λ Δ h)

private def memSplit {α : Type} [DecidableEq α] (a : α) :
    ∀ (xs : List α), a ∈ xs → { p : List α × List α // xs = p.1 ++ a :: p.2 }
  | [], h => False.elim (List.not_mem_nil h)
  | x :: xs, h =>
      if heq : a = x then ⟨([], xs), by subst heq; rfl⟩
      else
        let ⟨(l₁, l₂), hsp⟩ := memSplit a xs
          (by
            rcases List.mem_cons.mp h with rfl | h'
            · exact False.elim (heq rfl)
            · exact h')
        ⟨(x :: l₁, l₂), by rw [hsp]; rfl⟩

private def memContractL {sys : RelHighSys} {ctx : Nat} (a : RelBussForm ctx)
    (Γ Δ : List (RelBussForm ctx)) (ha : a ∈ Γ)
    (π : RelHighProof sys ctx (a :: Γ) Δ) : RelHighProof sys ctx Γ Δ :=
  let ⟨(l₁, l₂), hsp⟩ := memSplit a Γ ha
  have hp1 : (a :: Γ).Perm (a :: a :: (l₁ ++ l₂)) := by
    rw [hsp]; exact List.Perm.cons a List.perm_middle
  have hp2 : (a :: (l₁ ++ l₂)).Perm Γ := by
    rw [hsp]; exact List.perm_middle.symm
  .exchangeL Δ hp2 (.contractL (l₁ ++ l₂) Δ a (.exchangeL Δ hp1 π))

private def memContractR {sys : RelHighSys} {ctx : Nat} (a : RelBussForm ctx)
    (Γ Δ : List (RelBussForm ctx)) (ha : a ∈ Δ)
    (π : RelHighProof sys ctx Γ (a :: Δ)) : RelHighProof sys ctx Γ Δ :=
  let ⟨(l₁, l₂), hsp⟩ := memSplit a Δ ha
  have hp1 : (a :: Δ).Perm (a :: a :: (l₁ ++ l₂)) := by
    rw [hsp]; exact List.Perm.cons a List.perm_middle
  have hp2 : (a :: (l₁ ++ l₂)).Perm Δ := by
    rw [hsp]; exact List.perm_middle.symm
  .exchangeR Γ hp2 (.contractR Γ (l₁ ++ l₂) a (.exchangeR Γ hp1 π))

private def contractPrefixL {sys : RelHighSys} {ctx : Nat} :
    ∀ (Λ Γ Δ : List (RelBussForm ctx)), (∀ γ ∈ Λ, γ ∈ Γ) →
      RelHighProof sys ctx (Λ ++ Γ) Δ → RelHighProof sys ctx Γ Δ
  | [], _, _, _, π => π
  | a :: Λ, Γ, Δ, hsub, π =>
      have π1 : RelHighProof sys ctx (Λ ++ a :: Γ) Δ :=
        .exchangeL Δ List.perm_middle.symm π
      have π2 : RelHighProof sys ctx (a :: Γ) Δ :=
        contractPrefixL Λ (a :: Γ) Δ (fun x hx => .tail _ (hsub x (.tail _ hx))) π1
      memContractL a Γ Δ (hsub a List.mem_cons_self) π2

private def contractPrefixR {sys : RelHighSys} {ctx : Nat} :
    ∀ (Γ Λ Δ : List (RelBussForm ctx)), (∀ δ ∈ Λ, δ ∈ Δ) →
      RelHighProof sys ctx Γ (Λ ++ Δ) → RelHighProof sys ctx Γ Δ
  | _, [], _, _, π => π
  | Γ, a :: Λ, Δ, hsub, π =>
      have π1 : RelHighProof sys ctx Γ (Λ ++ a :: Δ) :=
        .exchangeR Γ List.perm_middle.symm π
      have π2 : RelHighProof sys ctx Γ (a :: Δ) :=
        contractPrefixR Γ Λ (a :: Δ) (fun x hx => .tail _ (hsub x (.tail _ hx))) π1
      memContractR a Γ Δ (hsub a List.mem_cons_self) π2

private def relHighWeakenSub {sys : RelHighSys} {ctx : Nat}
    {Γ₁ Γ₂ Δ₁ Δ₂ : List (RelBussForm ctx)}
    (hΓ : ∀ γ ∈ Γ₁, γ ∈ Γ₂) (hΔ : ∀ δ ∈ Δ₁, δ ∈ Δ₂)
    (π : RelHighProof sys ctx Γ₁ Δ₁) : RelHighProof sys ctx Γ₂ Δ₂ :=
  have πL : RelHighProof sys ctx Γ₂ Δ₁ :=
    contractPrefixL Γ₁ Γ₂ Δ₁ hΓ
      (.exchangeL Δ₁ List.perm_append_comm (relHighWeakenLList Γ₂ Γ₁ Δ₁ π))
  contractPrefixR Γ₂ Δ₁ Δ₂ hΔ
    (.exchangeR Γ₂ List.perm_append_comm (relHighWeakenRList Γ₂ Δ₂ Δ₁ πL))

private def relHighEqSubstSucc {sys : RelHighSys} {ctx : Nat}
    (Γ Δ : List (RelBussForm ctx)) (t₁ t₂ : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) (hσ : IsRelSigma2b φ = true)
    (heq : RelHighProof sys ctx Γ (.eq t₁ t₂ :: Δ))
    (hφ : RelHighProof sys ctx Γ (φ.subst (relSubstOne t₁) :: Δ)) :
    RelHighProof sys ctx Γ (φ.subst (relSubstOne t₂) :: Δ) :=
  have hwφ : IsRelSigma2b (φ.subst (relSubstOne t₁)) = true := by
    rw [isRelSigma2b_subst]; exact hσ
  have heqs : RelHighProof sys ctx (.eq t₁ t₂ :: φ.subst (relSubstOne t₁) :: Γ)
      (φ.subst (relSubstOne t₂) :: Δ) :=
    relHighWeakenSub
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact .tail _ List.mem_cons_self
          · cases hx2)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_self
        · cases hx1)
      (.eqSubst t₁ t₂ φ hσ)
  .cut Γ (φ.subst (relSubstOne t₂) :: Δ) (.eq t₁ t₂) rfl
    (.exchangeR _ (List.Perm.swap _ _ Δ) (.weakenR _ _ _ heq))
    (.cut (.eq t₁ t₂ :: Γ) (φ.subst (relSubstOne t₂) :: Δ) (φ.subst (relSubstOne t₁)) hwφ
      (.exchangeR _ (List.Perm.swap _ _ Δ) (.weakenR _ _ _ (.weakenL _ _ _ hφ)))
      (.exchangeL _ (List.Perm.swap _ _ Γ) heqs))

private def relHighEqSym {sys : RelHighSys} {ctx : Nat} (Γ Δ : List (RelBussForm ctx))
    (t₁ t₂ : RelPV1Term ctx) (heq : RelHighProof sys ctx Γ (.eq t₁ t₂ :: Δ)) :
    RelHighProof sys ctx Γ (.eq t₂ t₁ :: Δ) :=
  let φ : RelBussForm (ctx + 1) := .eq (.var 0) (weakenRelTerm t₁)
  have h1 : φ.subst (relSubstOne t₁) = .eq t₁ t₁ := by
    simp only [φ, RelBussForm.subst, relSubstOne_weakenRelTerm_loc]; rfl
  have h2 : φ.subst (relSubstOne t₂) = .eq t₂ t₁ := by
    simp only [φ, RelBussForm.subst, relSubstOne_weakenRelTerm_loc]; rfl
  by
    rw [← h2]
    exact relHighEqSubstSucc Γ Δ t₁ t₂ φ rfl heq (by rw [h1]; exact .basicAx Γ Δ (.eqRefl t₁))

private def relHighEqTrans {sys : RelHighSys} {ctx : Nat} (Γ Δ : List (RelBussForm ctx))
    (t₁ t₂ t₃ : RelPV1Term ctx)
    (h12 : RelHighProof sys ctx Γ (.eq t₁ t₂ :: Δ))
    (h23 : RelHighProof sys ctx Γ (.eq t₂ t₃ :: Δ)) :
    RelHighProof sys ctx Γ (.eq t₁ t₃ :: Δ) :=
  let φ : RelBussForm (ctx + 1) := .eq (weakenRelTerm t₁) (.var 0)
  have h1 : φ.subst (relSubstOne t₂) = .eq t₁ t₂ := by
    simp only [φ, RelBussForm.subst, relSubstOne_weakenRelTerm_loc]; rfl
  have h2 : φ.subst (relSubstOne t₃) = .eq t₁ t₃ := by
    simp only [φ, RelBussForm.subst, relSubstOne_weakenRelTerm_loc]; rfl
  by rw [← h2]; exact relHighEqSubstSucc Γ Δ t₂ t₃ φ rfl h23 (by rw [h1]; exact h12)

private def relHighModusPonens {sys : RelHighSys} {ctx : Nat}
    (Γ Δ : List (RelBussForm ctx)) (φ ψ : RelBussForm ctx)
    (hφ : IsRelPi1b φ = true) (hφ_ok : IsRelSigma1b φ = true ∨ IsRelPi1b φ = true)
    (hψ : IsRelSigma2b ψ = true)
    (ha : RelHighProof sys ctx Γ (φ :: Δ)) (hi : RelHighProof sys ctx Γ (.impl φ ψ :: Δ)) :
    RelHighProof sys ctx Γ (ψ :: Δ) :=
  .cut Γ (ψ :: Δ) (.impl φ ψ) (Bool.and_eq_true _ _ |>.mpr ⟨hφ, hψ⟩)
    (.exchangeR _ (List.Perm.swap _ _ Δ) (.weakenR _ _ ψ hi))
    (.implL Γ (ψ :: Δ) φ ψ hφ_ok
      (.exchangeR _ (List.Perm.swap _ _ Δ) (.weakenR _ _ ψ ha))
      (.ax (ψ :: Γ) (ψ :: Δ) ψ List.mem_cons_self List.mem_cons_self))

/-- Syntactic De Morgan dualization `relDualNeg` mapping every `Σ₁ᵇ(α)` formula to a `Π₁ᵇ(α)`
(and hence `Σ₂ᵇ(α)`) formula semantically equivalent to its negation. -/
def relDualNeg : ∀ {ctx : Nat}, RelBussForm ctx → RelBussForm ctx
  | _, .bot => .top
  | _, .top => .bot
  | _, .eq t₁ t₂ => .neg (.eq t₁ t₂)
  | _, .le t₁ t₂ => .neg (.le t₁ t₂)
  | _, .neg φ => φ
  | _, .conj φ ψ => .disj (relDualNeg φ) (relDualNeg ψ)
  | _, .disj φ ψ => .conj (relDualNeg φ) (relDualNeg ψ)
  | _, .impl φ ψ => .conj φ (relDualNeg ψ)
  | _, .exB t φ => .allB t (relDualNeg φ)
  | _, .allB t φ => .neg (.allB t φ)
  | _, .exSharp t φ => .allSharp t (relDualNeg φ)
  | _, .allSharp t φ => .exSharp t (relDualNeg φ)

@[simp] private theorem relDualNeg_rename :
    ∀ {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂) (φ : RelBussForm c₁),
      (relDualNeg φ).rename r = relDualNeg (φ.rename r)
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .neg _ | _, _, _, .allB _ _ => rfl
  | _, _, r, .conj φ ψ => by
      simp only [relDualNeg, RelBussForm.rename, relDualNeg_rename r φ, relDualNeg_rename r ψ]
  | _, _, r, .disj φ ψ => by
      simp only [relDualNeg, RelBussForm.rename, relDualNeg_rename r φ, relDualNeg_rename r ψ]
  | _, _, r, .impl φ ψ => by simp only [relDualNeg, RelBussForm.rename, relDualNeg_rename r ψ]
  | _, _, r, .exB _ φ | _, _, r, .exSharp _ φ | _, _, r, .allSharp _ φ => by
      simp only [relDualNeg, RelBussForm.rename, relDualNeg_rename (liftRen r) φ]

@[simp] private theorem relDualNeg_subst :
    ∀ {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂) (φ : RelBussForm c₁),
      (relDualNeg φ).subst σ = relDualNeg (φ.subst σ)
  | _, _, _, .bot | _, _, _, .top | _, _, _, .eq _ _ | _, _, _, .le _ _
  | _, _, _, .neg _ | _, _, _, .allB _ _ => rfl
  | _, _, σ, .conj φ ψ => by
      simp only [relDualNeg, RelBussForm.subst, relDualNeg_subst σ φ, relDualNeg_subst σ ψ]
  | _, _, σ, .disj φ ψ => by
      simp only [relDualNeg, RelBussForm.subst, relDualNeg_subst σ φ, relDualNeg_subst σ ψ]
  | _, _, σ, .impl φ ψ => by simp only [relDualNeg, RelBussForm.subst, relDualNeg_subst σ ψ]
  | _, _, σ, .exB _ φ | _, _, σ, .exSharp _ φ | _, _, σ, .allSharp _ φ => by
      simp only [relDualNeg, RelBussForm.subst, relDualNeg_subst (liftRelSubst σ) φ]

private theorem isRelPi1b_relDualNeg {ctx : Nat} {φ : RelBussForm ctx} :
    IsRelSigma1b φ = true → IsRelPi1b (relDualNeg φ) = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ => exact isRelPi1b_of_isRelSigma0b
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h; simp only [IsRelSigma1b, Bool.and_eq_true] at h
      simp only [relDualNeg, IsRelPi1b, Bool.and_eq_true]; exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h; simp only [IsRelSigma1b, Bool.and_eq_true] at h
      simp only [relDualNeg, IsRelPi1b, Bool.and_eq_true]
      exact ⟨isRelPi1b_of_isRelSigma0b h.1, ih2 h.2⟩
  | exB _ _ ih | exSharp _ _ ih | allSharp _ _ ih =>
      intro h; simp only [relDualNeg, IsRelPi1b]; exact ih h
  | allB _ _ _ => intro h; cases h

private theorem isRelSigma2b_relDualNeg {ctx : Nat} {φ : RelBussForm ctx} :
    IsRelSigma1b φ = true → IsRelSigma2b (relDualNeg φ) = true := by
  induction φ with
  | bot | top | eq _ _ | le _ _ => intro _; rfl
  | neg _ _ => exact isRelSigma2b_of_isRelSigma0b
  | conj _ _ ih1 ih2 | disj _ _ ih1 ih2 =>
      intro h; simp only [IsRelSigma1b, Bool.and_eq_true] at h
      simp only [relDualNeg, IsRelSigma2b, Bool.and_eq_true]; exact ⟨ih1 h.1, ih2 h.2⟩
  | impl _ _ _ ih2 =>
      intro h; simp only [IsRelSigma1b, Bool.and_eq_true] at h
      simp only [relDualNeg, IsRelSigma2b, Bool.and_eq_true]
      exact ⟨isRelSigma2b_of_isRelSigma0b h.1, ih2 h.2⟩
  | exB _ _ ih =>
      intro h; simp only [relDualNeg, IsRelSigma2b]; exact isRelPi1b_relDualNeg h
  | exSharp _ _ ih | allSharp _ _ ih =>
      intro h; simp only [relDualNeg, IsRelSigma2b]; exact ih h
  | allB _ _ _ => intro h; cases h

private def relHigh_lem {sys : RelHighSys} :
    ∀ {ctx : Nat} (φ : RelBussForm ctx) (_ : IsRelSigma1b φ = true)
      (Γ Δ : List (RelBussForm ctx)),
      RelHighProof sys ctx Γ (φ :: relDualNeg φ :: Δ)
  | _, .bot, _, Γ, Δ => .weakenR Γ _ .bot (.topR Γ Δ)
  | _, .top, _, Γ, Δ => .topR Γ _
  | _, .eq t₁ t₂, _, Γ, Δ =>
      .exchangeR Γ (List.Perm.swap _ _ Δ)
        (.negR Γ (.eq t₁ t₂ :: Δ) (.eq t₁ t₂) (Or.inl rfl)
          (.ax _ _ _ List.mem_cons_self List.mem_cons_self))
  | _, .le t₁ t₂, _, Γ, Δ =>
      .exchangeR Γ (List.Perm.swap _ _ Δ)
        (.negR Γ (.le t₁ t₂ :: Δ) (.le t₁ t₂) (Or.inl rfl)
          (.ax _ _ _ List.mem_cons_self List.mem_cons_self))
  | _, .neg ψ, hφ, Γ, Δ =>
      .negR Γ (ψ :: Δ) ψ (Or.inl (isRelSigma1b_of_isRelSigma0b hφ))
        (.ax _ _ _ List.mem_cons_self List.mem_cons_self)
  | _, .conj φ ψ, h, Γ, Δ =>
      have hc := Bool.and_eq_true _ _ |>.mp h
      .conjR Γ _ φ ψ
        (.exchangeR Γ (List.Perm.swap _ _ Δ) (.disjR Γ _ (relDualNeg φ) (relDualNeg ψ)
          (relHighWeakenSub (fun _ hm => hm)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact .tail _ (.tail _ List.mem_cons_self)
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_self
                · exact .tail _ (.tail _ (.tail _ hx2)))
            (relHigh_lem (sys := sys) φ hc.1 Γ Δ))))
        (.exchangeR Γ (List.Perm.swap _ _ Δ) (.disjR Γ _ (relDualNeg φ) (relDualNeg ψ)
          (relHighWeakenSub (fun _ hm => hm)
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact .tail _ (.tail _ List.mem_cons_self)
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact .tail _ List.mem_cons_self
                · exact .tail _ (.tail _ (.tail _ hx2)))
            (relHigh_lem (sys := sys) ψ hc.2 Γ Δ))))
  | _, .disj φ ψ, h, Γ, Δ =>
      have hc := Bool.and_eq_true _ _ |>.mp h
      .exchangeR Γ (List.Perm.swap _ _ Δ)
        (.conjR Γ (.disj φ ψ :: Δ) (relDualNeg φ) (relDualNeg ψ)
          (.exchangeR Γ (List.Perm.swap _ _ Δ) (.disjR Γ _ φ ψ
            (relHighWeakenSub (fun _ hm => hm)
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx1
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp hx1 with rfl | hx2
                  · exact .tail _ (.tail _ List.mem_cons_self)
                  · exact .tail _ (.tail _ (.tail _ hx2)))
              (relHigh_lem (sys := sys) φ hc.1 Γ Δ))))
          (.exchangeR Γ (List.Perm.swap _ _ Δ) (.disjR Γ _ φ ψ
            (relHighWeakenSub (fun _ hm => hm)
              (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx1
                · exact .tail _ List.mem_cons_self
                · rcases List.mem_cons.mp hx1 with rfl | hx2
                  · exact .tail _ (.tail _ List.mem_cons_self)
                  · exact .tail _ (.tail _ (.tail _ hx2)))
              (relHigh_lem (sys := sys) ψ hc.2 Γ Δ)))))
  | _, .impl φ ψ, h, Γ, Δ =>
      have hc := Bool.and_eq_true _ _ |>.mp h
      .implR Γ (.conj φ (relDualNeg ψ) :: Δ) φ ψ
        (Or.inl (isRelSigma1b_of_isRelSigma0b hc.1))
        (.exchangeR _ (List.Perm.swap _ _ Δ)
          (.conjR (φ :: Γ) (ψ :: Δ) φ (relDualNeg ψ)
            (.ax _ _ _ List.mem_cons_self List.mem_cons_self)
            (.exchangeR _ (List.Perm.swap _ _ Δ) (relHigh_lem (sys := sys) ψ hc.2 (φ :: Γ) Δ))))
  | _, .exB t φ, h, Γ, Δ => by
      refine .exchangeR Γ (List.Perm.swap _ _ Δ)
        (.allBR Γ (.exB t φ :: Δ) t (relDualNeg φ) ?_)
      have hbody := relHigh_lem (sys := sys) φ h
        (.le (.var 0) (weakenRelTerm t) :: Γ.map weakenRelForm) (Δ.map weakenRelForm)
      have hex : RelHighProof sys _ (.le (.var 0) (weakenRelTerm t) :: Γ.map weakenRelForm)
          (weakenRelForm (.exB t φ) :: relDualNeg φ :: Δ.map weakenRelForm) := by
        have hsub : (φ.rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) = φ := by
          have hs := relBussForm_rename_subst_loc (liftRen Fin.succ) id RelPV1Term.var
            (relSubstOne (.var 0)) (fun i => by cases i using Fin.cases <;> rfl) φ
          simpa only [relBussForm_rename_id_loc, relBussForm_subst_id_loc] using hs
        change RelHighProof sys _ _
          (.exB (weakenRelTerm t) (φ.rename (liftRen Fin.succ)) :: relDualNeg φ :: _)
        exact .exBR _ _ (weakenRelTerm t) (.var 0) (φ.rename (liftRen Fin.succ))
          (.ax _ _ _ List.mem_cons_self List.mem_cons_self)
          (by rw [hsub]; exact hbody)
      exact .exchangeR _ (List.Perm.swap _ _ _) hex
  | _, .exSharp t φ, h, Γ, Δ => by
      refine .exchangeR Γ (List.Perm.swap _ _ Δ)
        (.allSharpR Γ (.exSharp t φ :: Δ) t (relDualNeg φ) ?_)
      have hbody := relHigh_lem (sys := sys) φ h
        (.le (.var 0) (relBitLenTerm (weakenRelTerm t)) :: Γ.map weakenRelForm)
        (Δ.map weakenRelForm)
      have hex : RelHighProof sys _
          (.le (.var 0) (relBitLenTerm (weakenRelTerm t)) :: Γ.map weakenRelForm)
          (weakenRelForm (.exSharp t φ) :: relDualNeg φ :: Δ.map weakenRelForm) := by
        have hsub : (φ.rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) = φ := by
          have hs := relBussForm_rename_subst_loc (liftRen Fin.succ) id RelPV1Term.var
            (relSubstOne (.var 0)) (fun i => by cases i using Fin.cases <;> rfl) φ
          simpa only [relBussForm_rename_id_loc, relBussForm_subst_id_loc] using hs
        change RelHighProof sys _ _
          (.exSharp (weakenRelTerm t) (φ.rename (liftRen Fin.succ)) :: relDualNeg φ :: _)
        exact .exSharpR _ _ (weakenRelTerm t) (.var 0) (φ.rename (liftRen Fin.succ))
          (.ax _ _ _ List.mem_cons_self List.mem_cons_self)
          (by rw [hsub]; exact hbody)
      exact .exchangeR _ (List.Perm.swap _ _ _) hex
  | _, .allSharp t φ, h, Γ, Δ => by
      refine .allSharpR Γ (.exSharp t (relDualNeg φ) :: Δ) t φ ?_
      have hbody := relHigh_lem (sys := sys) φ h
        (.le (.var 0) (relBitLenTerm (weakenRelTerm t)) :: Γ.map weakenRelForm)
        (Δ.map weakenRelForm)
      have hex : RelHighProof sys _
          (.le (.var 0) (relBitLenTerm (weakenRelTerm t)) :: Γ.map weakenRelForm)
          (weakenRelForm (.exSharp t (relDualNeg φ)) :: φ :: Δ.map weakenRelForm) := by
        have hsub : ((relDualNeg φ).rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) =
            relDualNeg φ := by
          have hs := relBussForm_rename_subst_loc (liftRen Fin.succ) id RelPV1Term.var
            (relSubstOne (.var 0)) (fun i => by cases i using Fin.cases <;> rfl) (relDualNeg φ)
          simpa only [relBussForm_rename_id_loc, relBussForm_subst_id_loc] using hs
        change RelHighProof sys _ _
          (.exSharp (weakenRelTerm t) ((relDualNeg φ).rename (liftRen Fin.succ)) :: φ :: _)
        exact .exSharpR _ _ (weakenRelTerm t) (.var 0) ((relDualNeg φ).rename (liftRen Fin.succ))
          (.ax _ _ _ List.mem_cons_self List.mem_cons_self)
          (by rw [hsub]; exact .exchangeR _ (List.Perm.swap _ _ _) hbody)
      exact .exchangeR _ (List.Perm.swap _ _ _) hex
  | _, .allB _ _, h, _, _ => False.elim (Bool.false_ne_true h)

private def relHigh_dualContra {sys : RelHighSys} :
    ∀ {ctx : Nat} (φ : RelBussForm ctx) (_ : IsRelSigma1b φ = true)
      (Γ Δ : List (RelBussForm ctx)),
      RelHighProof sys ctx (φ :: relDualNeg φ :: Γ) Δ
  | _, .bot, _, _, Δ => .botL _ Δ
  | _, .top, _, Γ, Δ => .exchangeL Δ (List.Perm.swap _ _ Γ) (.botL _ Δ)
  | _, .eq t₁ t₂, _, Γ, Δ =>
      .exchangeL Δ (List.Perm.swap _ _ Γ)
        (.negL (.eq t₁ t₂ :: Γ) Δ (.eq t₁ t₂) (Or.inl rfl)
          (.ax _ _ _ List.mem_cons_self List.mem_cons_self))
  | _, .le t₁ t₂, _, Γ, Δ =>
      .exchangeL Δ (List.Perm.swap _ _ Γ)
        (.negL (.le t₁ t₂ :: Γ) Δ (.le t₁ t₂) (Or.inl rfl)
          (.ax _ _ _ List.mem_cons_self List.mem_cons_self))
  | _, .neg ψ, hφ, Γ, Δ =>
      .negL (ψ :: Γ) Δ ψ (Or.inl (isRelSigma1b_of_isRelSigma0b hφ))
        (.ax _ _ _ List.mem_cons_self List.mem_cons_self)
  | _, .conj φ ψ, h, Γ, Δ =>
      have hc := Bool.and_eq_true _ _ |>.mp h
      .conjL _ Δ φ ψ
        (relHighWeakenSub
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact .tail _ (.tail _ List.mem_cons_self)
            · rcases List.mem_cons.mp hx1 with rfl | hx2
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hx2 with rfl | hx3
                · exact .tail _ List.mem_cons_self
                · exact .tail _ (.tail _ (.tail _ hx3)))
          (fun _ hm => hm)
          (.disjL (φ :: ψ :: Γ) Δ (relDualNeg φ) (relDualNeg ψ)
            (relHighWeakenSub (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact .tail _ List.mem_cons_self
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_self
                · exact .tail _ (.tail _ (.tail _ hx2)))
              (fun _ hm => hm) (relHigh_dualContra (sys := sys) φ hc.1 Γ Δ))
            (relHighWeakenSub (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact .tail _ (.tail _ List.mem_cons_self)
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_self
                · exact .tail _ (.tail _ (.tail _ hx2)))
              (fun _ hm => hm) (relHigh_dualContra (sys := sys) ψ hc.2 Γ Δ))))
  | _, .disj φ ψ, h, Γ, Δ =>
      have hc := Bool.and_eq_true _ _ |>.mp h
      .exchangeL Δ (List.Perm.swap _ _ Γ)
        (.conjL (.disj φ ψ :: Γ) Δ (relDualNeg φ) (relDualNeg ψ)
          (relHighWeakenSub
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact .tail _ (.tail _ List.mem_cons_self)
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp hx2 with rfl | hx3
                  · exact .tail _ List.mem_cons_self
                  · exact .tail _ (.tail _ (.tail _ hx3)))
            (fun _ hm => hm)
            (.disjL (relDualNeg φ :: relDualNeg ψ :: Γ) Δ φ ψ
              (relHighWeakenSub (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx1
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp hx1 with rfl | hx2
                  · exact .tail _ List.mem_cons_self
                  · exact .tail _ (.tail _ (.tail _ hx2)))
                (fun _ hm => hm) (relHigh_dualContra (sys := sys) φ hc.1 Γ Δ))
              (relHighWeakenSub (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx1
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp hx1 with rfl | hx2
                  · exact .tail _ (.tail _ List.mem_cons_self)
                  · exact .tail _ (.tail _ (.tail _ hx2)))
                (fun _ hm => hm) (relHigh_dualContra (sys := sys) ψ hc.2 Γ Δ)))))
  | _, .impl φ ψ, h, Γ, Δ =>
      have hc := Bool.and_eq_true _ _ |>.mp h
      .exchangeL Δ (List.Perm.swap _ _ Γ)
        (.conjL (.impl φ ψ :: Γ) Δ φ (relDualNeg ψ)
          (relHighWeakenSub
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact .tail _ (.tail _ List.mem_cons_self)
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp hx2 with rfl | hx3
                  · exact .tail _ List.mem_cons_self
                  · exact .tail _ (.tail _ (.tail _ hx3)))
            (fun _ hm => hm)
            (.implL (φ :: relDualNeg ψ :: Γ) Δ φ ψ
              (Or.inl (isRelSigma1b_of_isRelSigma0b hc.1))
              (.ax _ _ _ List.mem_cons_self List.mem_cons_self)
              (relHighWeakenSub (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx1
                · exact List.mem_cons_self
                · rcases List.mem_cons.mp hx1 with rfl | hx2
                  · exact .tail _ (.tail _ List.mem_cons_self)
                  · exact .tail _ (.tail _ (.tail _ hx2)))
                (fun _ hm => hm) (relHigh_dualContra (sys := sys) ψ hc.2 Γ Δ)))))
  | _, .exB t φ, h, Γ, Δ => by
      refine .exBL (relDualNeg (.exB t φ) :: Γ) Δ t φ ?_
      have hsub : ((relDualNeg φ).rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) =
          relDualNeg φ := by
        have hs := relBussForm_rename_subst_loc (liftRen Fin.succ) id RelPV1Term.var
          (relSubstOne (.var 0)) (fun i => by cases i using Fin.cases <;> rfl) (relDualNeg φ)
        simpa only [relBussForm_rename_id_loc, relBussForm_subst_id_loc] using hs
      have hall : RelHighProof sys _
          (.allB (weakenRelTerm t) ((relDualNeg φ).rename (liftRen Fin.succ)) ::
            .le (.var 0) (weakenRelTerm t) :: φ :: Γ.map weakenRelForm)
          (Δ.map weakenRelForm) :=
        .allBL _ _ (weakenRelTerm t) (.var 0) ((relDualNeg φ).rename (liftRen Fin.succ))
          (by rw [isRelPi1b_rename]; exact isRelPi1b_relDualNeg h)
          (.ax _ _ _ List.mem_cons_self List.mem_cons_self)
          (by
            rw [hsub]
            exact relHighWeakenSub (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact .tail _ (.tail _ List.mem_cons_self)
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_self
                · exact .tail _ (.tail _ (.tail _ hx2)))
              (fun _ hm => hm) (relHigh_dualContra φ h (Γ.map weakenRelForm) (Δ.map weakenRelForm)))
      exact relHighWeakenSub
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact .tail _ (.tail _ List.mem_cons_self)
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hx2 with rfl | hx3
              · exact .tail _ List.mem_cons_self
              · exact .tail _ (.tail _ (.tail _ hx3)))
        (fun _ hm => hm) hall
  | _, .exSharp t φ, h, Γ, Δ => by
      refine .exSharpL (relDualNeg (.exSharp t φ) :: Γ) Δ t φ ?_
      have hsub : ((relDualNeg φ).rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) =
          relDualNeg φ := by
        have hs := relBussForm_rename_subst_loc (liftRen Fin.succ) id RelPV1Term.var
          (relSubstOne (.var 0)) (fun i => by cases i using Fin.cases <;> rfl) (relDualNeg φ)
        simpa only [relBussForm_rename_id_loc, relBussForm_subst_id_loc] using hs
      have hall : RelHighProof sys _
          (.allSharp (weakenRelTerm t) ((relDualNeg φ).rename (liftRen Fin.succ)) ::
            .le (.var 0) (relBitLenTerm (weakenRelTerm t)) :: φ :: Γ.map weakenRelForm)
          (Δ.map weakenRelForm) :=
        .allSharpL _ _ (weakenRelTerm t) (.var 0) ((relDualNeg φ).rename (liftRen Fin.succ))
          (.ax _ _ _ List.mem_cons_self List.mem_cons_self)
          (by
            rw [hsub]
            exact relHighWeakenSub (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact .tail _ (.tail _ List.mem_cons_self)
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_self
                · exact .tail _ (.tail _ (.tail _ hx2)))
              (fun _ hm => hm) (relHigh_dualContra φ h (Γ.map weakenRelForm) (Δ.map weakenRelForm)))
      exact relHighWeakenSub
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact .tail _ (.tail _ List.mem_cons_self)
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hx2 with rfl | hx3
              · exact .tail _ List.mem_cons_self
              · exact .tail _ (.tail _ (.tail _ hx3)))
        (fun _ hm => hm) hall
  | _, .allSharp t φ, h, Γ, Δ => by
      refine .exchangeL Δ (List.Perm.swap _ _ Γ)
        (.exSharpL (.allSharp t φ :: Γ) Δ t (relDualNeg φ) ?_)
      have hsub : (φ.rename (liftRen Fin.succ)).subst (relSubstOne (.var 0)) = φ := by
        have hs := relBussForm_rename_subst_loc (liftRen Fin.succ) id RelPV1Term.var
          (relSubstOne (.var 0)) (fun i => by cases i using Fin.cases <;> rfl) φ
        simpa only [relBussForm_rename_id_loc, relBussForm_subst_id_loc] using hs
      have hall : RelHighProof sys _
          (.allSharp (weakenRelTerm t) (φ.rename (liftRen Fin.succ)) ::
            .le (.var 0) (relBitLenTerm (weakenRelTerm t)) :: relDualNeg φ :: Γ.map weakenRelForm)
          (Δ.map weakenRelForm) :=
        .allSharpL _ _ (weakenRelTerm t) (.var 0) (φ.rename (liftRen Fin.succ))
          (.ax _ _ _ List.mem_cons_self List.mem_cons_self)
          (by
            rw [hsub]
            exact relHighWeakenSub (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact List.mem_cons_self
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact .tail _ (.tail _ List.mem_cons_self)
                · exact .tail _ (.tail _ (.tail _ hx2)))
              (fun _ hm => hm) (relHigh_dualContra φ h (Γ.map weakenRelForm) (Δ.map weakenRelForm)))
      exact relHighWeakenSub
        (fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact .tail _ (.tail _ List.mem_cons_self)
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hx2 with rfl | hx3
              · exact .tail _ List.mem_cons_self
              · exact .tail _ (.tail _ (.tail _ hx3)))
        (fun _ hm => hm) hall
  | _, .allB _ _, h, _, _ => False.elim (Bool.false_ne_true h)

private def relHighLeTrans {sys : RelHighSys} {ctx : Nat}
    (Γ Δ : List (RelBussForm ctx)) (a b c : RelPV1Term ctx)
    (h1 : RelHighProof sys ctx Γ (.le a b :: Δ))
    (h2 : RelHighProof sys ctx Γ (.le b c :: Δ)) :
    RelHighProof sys ctx Γ (.le a c :: Δ) :=
  relHighModusPonens Γ Δ (.conj (.le a b) (.le b c)) (.le a c) rfl (Or.inl rfl) rfl
    (.conjR Γ Δ _ _ h1 h2) (.basicAx Γ Δ (.leTrans a b c))

private def relHighAddCongrR {sys : RelHighSys} {ctx : Nat}
    (Γ Δ : List (RelBussForm ctx)) (a b c : RelPV1Term ctx)
    (hbc : RelHighProof sys ctx Γ (.eq b c :: Δ)) :
    RelHighProof sys ctx Γ (.eq (relAddTerm a b) (relAddTerm a c) :: Δ) :=
  let ψ : RelBussForm (ctx + 1) := .eq (relAddTerm (weakenRelTerm a) (weakenRelTerm b))
    (relAddTerm (weakenRelTerm a) (.var 0))
  have h1 : ψ.subst (relSubstOne b) = .eq (relAddTerm a b) (relAddTerm a b) := by
    simp only [ψ, RelBussForm.subst, relAddTerm_subst_loc, relSubstOne_weakenRelTerm_loc]; rfl
  have h2 : ψ.subst (relSubstOne c) = .eq (relAddTerm a b) (relAddTerm a c) := by
    simp only [ψ, RelBussForm.subst, relAddTerm_subst_loc, relSubstOne_weakenRelTerm_loc]; rfl
  by rw [← h2]; exact relHighEqSubstSucc Γ Δ b c ψ rfl hbc (by rw [h1]; exact .basicAx Γ Δ (.eqRefl _))

private def relHighAddCongrL {sys : RelHighSys} {ctx : Nat}
    (Γ Δ : List (RelBussForm ctx)) (a b c : RelPV1Term ctx)
    (hab : RelHighProof sys ctx Γ (.eq a b :: Δ)) :
    RelHighProof sys ctx Γ (.eq (relAddTerm a c) (relAddTerm b c) :: Δ) :=
  let ψ : RelBussForm (ctx + 1) := .eq (relAddTerm (weakenRelTerm a) (weakenRelTerm c))
    (relAddTerm (.var 0) (weakenRelTerm c))
  have h1 : ψ.subst (relSubstOne a) = .eq (relAddTerm a c) (relAddTerm a c) := by
    simp only [ψ, RelBussForm.subst, relAddTerm_subst_loc, relSubstOne_weakenRelTerm_loc]; rfl
  have h2 : ψ.subst (relSubstOne b) = .eq (relAddTerm a c) (relAddTerm b c) := by
    simp only [ψ, RelBussForm.subst, relAddTerm_subst_loc, relSubstOne_weakenRelTerm_loc]; rfl
  by rw [← h2]; exact relHighEqSubstSucc Γ Δ a b ψ rfl hab (by rw [h1]; exact .basicAx Γ Δ (.eqRefl _))

private def relHighMinCongrR {sys : RelHighSys} {ctx : Nat}
    (Γ Δ : List (RelBussForm ctx)) (t a b : RelPV1Term ctx)
    (hab : RelHighProof sys ctx Γ (.eq a b :: Δ)) :
    RelHighProof sys ctx Γ (.eq (relMinTerm t a) (relMinTerm t b) :: Δ) :=
  let ψ : RelBussForm (ctx + 1) := .eq (relMinTerm (weakenRelTerm t) (weakenRelTerm a))
    (relMinTerm (weakenRelTerm t) (.var 0))
  have h1 : ψ.subst (relSubstOne a) = .eq (relMinTerm t a) (relMinTerm t a) := by
    simp only [ψ, RelBussForm.subst, relMinTerm_subst_loc, relSubstOne_weakenRelTerm_loc]; rfl
  have h2 : ψ.subst (relSubstOne b) = .eq (relMinTerm t a) (relMinTerm t b) := by
    simp only [ψ, RelBussForm.subst, relMinTerm_subst_loc, relSubstOne_weakenRelTerm_loc]; rfl
  by rw [← h2]; exact relHighEqSubstSucc Γ Δ a b ψ rfl hab (by rw [h1]; exact .basicAx Γ Δ (.eqRefl _))

private def relHalvingBody {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
    RelBussForm (ctx + 2) :=
  let t2 : RelPV1Term (ctx + 2) := weakenRelTerm (weakenRelTerm t)
  let u : RelPV1Term (ctx + 2) := relMinTerm t2 (relAddTerm (.var 0) (relHalvePowTerm t2 (.var 1)))
  let φB : RelBussForm (ctx + 2) := φ.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ))
  let φU : RelBussForm (ctx + 2) := φ.subst (Fin.cases u (fun i => .var i.succ.succ))
  .conj φB (relDualNeg φU)

private def relHalvingPred {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) :
    RelBussForm (ctx + 1) :=
  .exB (weakenRelTerm t) (relHalvingBody t φ)

private theorem isRelSigma2b_relHalvingPred {ctx : Nat} (t : RelPV1Term ctx)
    {φ : RelBussForm (ctx + 1)} (hφ : IsRelSigma1b φ = true) :
    IsRelSigma2b (relHalvingPred t φ) = true := by
  simp only [relHalvingPred, relHalvingBody, IsRelSigma2b, Bool.and_eq_true, isRelSigma2b_subst]
  exact ⟨isRelSigma2b_of_isRelSigma1b hφ,
    isRelSigma2b_relDualNeg (by rw [isRelSigma1b_subst]; exact hφ)⟩

private theorem relHalvingPred_substOne {ctx : Nat} (t d : RelPV1Term ctx)
    (φ : RelBussForm (ctx + 1)) :
    (relHalvingPred t φ).subst (relSubstOne d) =
      .exB t (.conj φ (relDualNeg (φ.subst (relSubstZeroInPlace
        (relMinTerm (weakenRelTerm t)
          (relAddTerm (.var 0) (relHalvePowTerm (weakenRelTerm t) (weakenRelTerm d)))))))) := by
  simp only [relHalvingPred, relHalvingBody, RelBussForm.subst, relSubstOne_weakenRelTerm_loc,
    relDualNeg_subst, relBussForm_subst_subst_loc]
  congr 2
  · have hid : (fun i : Fin (ctx + 1) =>
        (@Fin.cases ctx (fun _ => RelPV1Term (ctx + 2)) (.var 0)
          (fun j => .var j.succ.succ) i).subst
          (liftRelSubst (relSubstOne d))) = RelPV1Term.var := by
      funext i; cases i using Fin.cases <;> rfl
    rw [hid, relBussForm_subst_id_loc]
  · congr 2; funext i; cases i using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, relMinTerm_subst_loc, relAddTerm_subst_loc,
          relHalvePowTerm_subst_loc, RelPV1Term.subst, liftRelSubst, relSubstOne,
          Fin.cases_succ, relPV1Term_weaken_subst_loc, relSubstOne_weakenRelTerm_loc]
        rfl
    | succ _ => rfl

private theorem relHalvingPred_substZeroInPlace {ctx : Nat} (t : RelPV1Term ctx)
    (d : RelPV1Term (ctx + 1)) (φ : RelBussForm (ctx + 1)) :
    (relHalvingPred t φ).subst (relSubstZeroInPlace d) =
      .exB (weakenRelTerm t) (.conj
        (φ.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ)))
        (relDualNeg (φ.subst (Fin.cases
          (relMinTerm (weakenRelTerm (weakenRelTerm t))
            (relAddTerm (.var 0)
              (relHalvePowTerm (weakenRelTerm (weakenRelTerm t)) (weakenRelTerm d))))
          (fun i => .var i.succ.succ))))) := by
  simp only [relHalvingPred, relHalvingBody, RelBussForm.subst,
    relSubstZeroInPlace_weakenRelTerm_loc, relDualNeg_subst, relBussForm_subst_subst_loc]
  congr 2
  · congr 1; funext i; cases i using Fin.cases <;> rfl
  · congr 2; funext i; cases i using Fin.cases with
    | zero =>
        simp only [Fin.cases_zero, relMinTerm_subst_loc, relAddTerm_subst_loc,
          relHalvePowTerm_subst_loc, RelPV1Term.subst, liftRelSubst, relSubstZeroInPlace,
          Fin.cases_succ]
        have ht2 : (weakenRelTerm (weakenRelTerm t)).subst
            (liftRelSubst (relSubstZeroInPlace d)) = weakenRelTerm (weakenRelTerm t) := by
          rw [relPV1Term_weaken_subst_loc, relSubstZeroInPlace_weakenRelTerm_loc]
        rw [ht2]; rfl
    | succ _ => rfl

private def relT12Ind_in_s22 {ctx : Nat} (Γ Δ : List (RelBussForm ctx))
    (φ : RelBussForm (ctx + 1)) (hφ : IsRelSigma1b φ = true) (t : RelPV1Term ctx)
    (ih₀ : RelS22AlphaProof ctx Γ (φ.subst (relSubstOne relZeroTerm) :: Δ))
    (ihs : RelS22AlphaProof (ctx + 1) (φ :: Γ.map weakenRelForm)
      (φ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) :: Δ.map weakenRelForm)) :
    RelS22AlphaProof ctx Γ (φ.subst (relSubstOne t) :: Δ) := by
  let φt := φ.subst (relSubstOne t)
  have hφt1 : IsRelSigma1b φt = true := by rw [isRelSigma1b_subst]; exact hφ
  let θ := relHalvingPred t φ
  have hθ2 : IsRelSigma2b θ = true := isRelSigma2b_relHalvingPred t hφ
  let Γ' := relDualNeg φt :: Γ
  have hMain : RelS22AlphaProof ctx Γ' Δ := by
    refine .cut Γ' Δ (θ.subst (relSubstOne t)) (by rw [isRelSigma2b_subst]; exact hθ2) ?_ ?_
    · refine .pindSigma2b Γ' Δ θ rfl hθ2 t ?_ ?_
      · -- Base `Γ' ⊢ θ[0], Δ`
        rw [relHalvingPred_substOne]
        refine .exBR Γ' Δ t relZeroTerm _ (.basicAx Γ' Δ (.leZero t)) (.conjR Γ' Δ _ _ ?_ ?_)
        · exact .weakenL Γ _ _ ih₀
        · let H0 := relHalvePowTerm t relZeroTerm
          let u0 := relMinTerm t (relAddTerm relZeroTerm H0)
          have hsub : (relDualNeg (φ.subst (relSubstZeroInPlace
              (relMinTerm (weakenRelTerm t)
                (relAddTerm (.var 0) (relHalvePowTerm (weakenRelTerm t)
                  (weakenRelTerm relZeroTerm))))))).subst (relSubstOne relZeroTerm) =
              (relDualNeg φ).subst (relSubstOne u0) := by
            rw [relDualNeg_subst, relDualNeg_subst, relBussForm_subst_subst_loc]
            congr 2; funext i; cases i using Fin.cases with
            | zero =>
                simp only [relSubstZeroInPlace, Fin.cases_zero, relMinTerm_subst_loc,
                  relAddTerm_subst_loc, relHalvePowTerm_subst_loc, RelPV1Term.subst, relSubstOne,
                  relZeroTerm_subst, relSubstOne_weakenRelTerm_loc]
                rfl
            | succ _ => rfl
          rw [hsub]
          have h0eq : RelS22AlphaProof ctx Γ' (.eq (relAddTerm relZeroTerm H0) H0 :: Δ) :=
            .arithAx Γ' Δ (.addZeroLeft H0)
          have hle1 : RelS22AlphaProof ctx Γ' (.le t H0 :: Δ) :=
            relHighLeTrans Γ' Δ t (relSuccTerm t) H0
              (relHighModusPonens Γ' Δ (.le t t) (.le t (relSuccTerm t)) rfl (Or.inl rfl) rfl
                (.basicAx Γ' Δ (.leRefl t)) (.basicAx Γ' Δ (.leOfLePredSucc t t)))
              (.arithAx Γ' Δ (.halvePowZero t))
          have hle2 : RelS22AlphaProof ctx Γ' (.le t (relAddTerm relZeroTerm H0) :: Δ) := by
            let ψ : RelBussForm (ctx + 1) := .le (weakenRelTerm t) (.var 0)
            have hp1 : ψ.subst (relSubstOne H0) = .le t H0 := by
              simp only [ψ, RelBussForm.subst, relSubstOne_weakenRelTerm_loc]; rfl
            have hp2 : ψ.subst (relSubstOne (relAddTerm relZeroTerm H0)) =
                .le t (relAddTerm relZeroTerm H0) := by
              simp only [ψ, RelBussForm.subst, relSubstOne_weakenRelTerm_loc]; rfl
            rw [← hp2]
            exact relHighEqSubstSucc Γ' Δ H0 (relAddTerm relZeroTerm H0) ψ rfl
              (relHighEqSym Γ' Δ _ _ h0eq) (by rw [hp1]; exact hle1)
          have hu0 : RelS22AlphaProof ctx Γ' (.eq t u0 :: Δ) :=
            relHighEqSym Γ' Δ u0 t
              (relHighModusPonens Γ' Δ (.le t (relAddTerm relZeroTerm H0)) (.eq u0 t) rfl
                (Or.inl rfl) rfl hle2 (.arithAx Γ' Δ (.minEqLeft t _)))
          have ht_in : RelS22AlphaProof ctx Γ' ((relDualNeg φ).subst (relSubstOne t) :: Δ) := by
            rw [relDualNeg_subst]; exact .ax Γ' _ _ List.mem_cons_self List.mem_cons_self
          exact relHighEqSubstSucc Γ' Δ t u0 (relDualNeg φ) (isRelSigma2b_relDualNeg hφ) hu0 ht_in
      · -- PIND step `.le 1 d :: θ[half d] :: Γ'↑ ⊢ θ[d], Δ↑`
        rw [relHalvingPred_substZeroInPlace]
        let Γ1 := (.le relOneTerm (.var 0)) :: (Γ'.map weakenRelForm)
        let Δ1 := θ :: Δ.map weakenRelForm
        refine .exchangeL Δ1 (List.Perm.swap _ _ _) (.exBL Γ1 Δ1 (weakenRelTerm t) _ ?_)
        refine .exchangeL (Δ1.map weakenRelForm) (List.Perm.swap _ _ _)
          (.conjL _ (Δ1.map weakenRelForm) _ _
            (.exchangeL _ (List.Perm.cons _ (List.Perm.swap _ _ _))
              (.exchangeL _ (List.Perm.swap _ _ _) ?_)))
        -- Context `ctx + 2`: `var 0 = b`, `var 1 = d`, tail `= ρ`
        let t2 : RelPV1Term (ctx + 2) := weakenRelTerm (weakenRelTerm t)
        let d2 : RelPV1Term (ctx + 2) := .var 1
        let b2 : RelPV1Term (ctx + 2) := .var 0
        let Hhalf := relHalvePowTerm t2 (relHalfTerm d2)
        let Hcur := relHalvePowTerm t2 d2
        let nextHalf := relMinTerm t2 (relAddTerm b2 Hhalf)
        let nextCur := relMinTerm t2 (relAddTerm b2 Hcur)
        let sh2 : RelPV1Term (ctx + 2) → Fin (ctx + 1) → RelPV1Term (ctx + 2) :=
          fun u => Fin.cases u (fun i => .var i.succ.succ)
        let φAt : RelPV1Term (ctx + 2) → RelBussForm (ctx + 2) := fun u => φ.subst (sh2 u)
        have hφAt1 : ∀ u, IsRelSigma1b (φAt u) = true := fun u => by
          simp only [φAt, isRelSigma1b_subst]; exact hφ
        let Γ2 := (.le b2 t2) :: φAt b2 :: relDualNeg (φAt nextHalf) ::
          (.le relOneTerm d2) :: (Γ'.map weakenRelForm).map weakenRelForm
        let Δ2 := (Δ.map weakenRelForm).map weakenRelForm
        let φLift3 : RelBussForm (ctx + 3) :=
          φ.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ.succ))
        have hφLift2 : IsRelSigma2b φLift3 = true := by
          simp only [φLift3, isRelSigma2b_subst]; exact isRelSigma2b_of_isRelSigma1b hφ
        have hφLiftD : IsRelSigma2b (relDualNeg φLift3) = true :=
          isRelSigma2b_relDualNeg (by simp only [φLift3, isRelSigma1b_subst]; exact hφ)
        have hφAt_sub : ∀ u : RelPV1Term (ctx + 2), φLift3.subst (relSubstOne u) = φAt u := fun u => by
          simp only [φLift3, φAt, sh2, relBussForm_subst_subst_loc]
          congr 1; funext i; cases i using Fin.cases <;> rfl
        have hφAtD_sub : ∀ u : RelPV1Term (ctx + 2),
            (relDualNeg φLift3).subst (relSubstOne u) = relDualNeg (φAt u) := fun u => by
          rw [relDualNeg_subst, hφAt_sub]
        have hBody_sub : ∀ w : RelPV1Term (ctx + 2),
            ((relHalvingBody t φ).rename (liftRen Fin.succ)).subst (relSubstOne w) =
              .conj (φAt w) (relDualNeg (φAt (relMinTerm t2 (relAddTerm w Hcur)))) := fun w => by
          have hs := relBussForm_rename_subst_loc (liftRen Fin.succ) id
            (Fin.cases w (Fin.cases d2 (fun i => .var i.succ.succ))) (relSubstOne w)
            (fun i => by
              cases i using Fin.cases with
              | zero => exact (relPV1Term_rename_id_loc w).symm
              | succ q => cases q using Fin.cases <;> rfl) (relHalvingBody t φ)
          rw [relBussForm_rename_id_loc] at hs
          rw [hs]
          simp only [relHalvingBody, RelBussForm.subst, relDualNeg_subst, relBussForm_subst_subst_loc]
          congr 2
          · funext i
            cases i using Fin.cases <;> rfl
          · congr 2
            funext i
            cases i using Fin.cases with
            | zero =>
                simp only [Fin.cases_zero, relMinTerm_subst_loc, relAddTerm_subst_loc,
                  relHalvePowTerm_subst_loc, RelPV1Term.subst]
                have ht2s : (weakenRelTerm (weakenRelTerm t)).subst
                    (Fin.cases w (Fin.cases d2 (fun j => .var j.succ.succ))) = t2 := by
                  simp only [weakenRelTerm, relPV1Term_rename_rename_loc]
                  have hs := relPV1Term_rename_subst_loc (Fin.succ ∘ Fin.succ)
                    (Fin.succ ∘ Fin.succ) RelPV1Term.var
                    (Fin.cases w (Fin.cases d2 (fun j => .var j.succ.succ)))
                    (fun _ => rfl) t
                  simpa only [t2, weakenRelTerm, relPV1Term_rename_rename_loc,
                    relPV1Term_subst_id_loc] using hs
                rw [ht2s]
                rfl
            | succ _ => rfl
        have introTheta : ∀ {Γ0 : List (RelBussForm (ctx + 2))} (w : RelPV1Term (ctx + 2)),
            RelS22AlphaProof (ctx + 2) Γ0 (.le w t2 :: Δ2) →
            RelS22AlphaProof (ctx + 2) Γ0 (φAt w :: Δ2) →
            RelS22AlphaProof (ctx + 2) Γ0
              (relDualNeg (φAt (relMinTerm t2 (relAddTerm w Hcur))) :: Δ2) →
            RelS22AlphaProof (ctx + 2) Γ0 (weakenRelForm θ :: Δ2) :=
          fun {Γ0} w hle hw hdn => by
            change RelS22AlphaProof (ctx + 2) Γ0
              (.exB t2 ((relHalvingBody t φ).rename (liftRen Fin.succ)) :: Δ2)
            exact .exBR Γ0 Δ2 t2 w _ hle (by rw [hBody_sub]; exact .conjR Γ0 Δ2 _ _ hw hdn)
        refine relHighWeakenSub (Γ₁ := Γ2) (Δ₁ := weakenRelForm θ :: Δ2)
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hx1 with rfl | hx2
              · exact .tail _ List.mem_cons_self
              · rcases List.mem_cons.mp hx2 with rfl | hx3
                · exact .tail _ (.tail _ List.mem_cons_self)
                · rcases List.mem_cons.mp hx3 with rfl | hx4
                  · have hm : weakenRelForm (.le relOneTerm (.var 0)) ∈ Γ1.map weakenRelForm :=
                      List.mem_map_of_mem List.mem_cons_self
                    simp only [weakenRelForm, RelBussForm.rename, relOneTerm_rename] at hm
                    exact .tail _ (.tail _ (.tail _ hm))
                  · exact .tail _ (.tail _ (.tail _ (.tail _ hx4))))
          (fun x hx => by simpa [Δ1, Δ2] using hx) ?_
        let stepDisj := RelBussForm.disj (.conj (.eq Hhalf relOneTerm) (.eq Hcur relOneTerm))
          (.eq Hhalf (relS0Term Hcur))
        refine .cut Γ2 (weakenRelForm θ :: Δ2) stepDisj rfl
          (relHighModusPonens Γ2 (weakenRelForm θ :: Δ2) (.le relOneTerm d2) stepDisj rfl
            (Or.inl rfl) rfl
            (.ax Γ2 _ _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))) List.mem_cons_self)
            (.arithAx Γ2 _ (.halvePowStep t2 d2)))
          (.disjL Γ2 (weakenRelForm θ :: Δ2) _ _ ?_ ?_)
        · -- Subcase `Hhalf = 1 ∧ Hcur = 1`
          refine .conjL _ _ _ _ ?_
          let Γa := .eq Hhalf relOneTerm :: .eq Hcur relOneTerm :: Γ2
          have hHeq : RelS22AlphaProof (ctx + 2) Γa (.eq Hhalf Hcur :: Δ2) :=
            relHighEqTrans Γa Δ2 Hhalf relOneTerm Hcur
              (.ax Γa _ _ List.mem_cons_self List.mem_cons_self)
              (relHighEqSym Γa Δ2 _ _ (.ax Γa _ _ (.tail _ List.mem_cons_self) List.mem_cons_self))
          have hNeq : RelS22AlphaProof (ctx + 2) Γa (.eq nextHalf nextCur :: Δ2) :=
            relHighMinCongrR Γa Δ2 t2 _ _ (relHighAddCongrR Γa Δ2 b2 Hhalf Hcur hHeq)
          exact introTheta b2
            (.ax Γa _ _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
            (.ax Γa _ _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))) List.mem_cons_self)
            (by
              rw [← hφAtD_sub nextCur]
              exact relHighEqSubstSucc Γa Δ2 nextHalf nextCur (relDualNeg φLift3) hφLiftD hNeq
                (by
                  rw [hφAtD_sub]
                  exact .ax Γa _ _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))))
                    List.mem_cons_self))
        · -- Subcase `Hhalf = s0 Hcur`: split on `φAt nextCur ∨ relDualNeg (φAt nextCur)`
          let Γb := .eq Hhalf (relS0Term Hcur) :: Γ2
          let midF := φAt nextCur
          have hmid1 : IsRelSigma1b midF = true := hφAt1 nextCur
          have hmidDisj2 : IsRelSigma2b (.disj midF (relDualNeg midF)) = true :=
            Bool.and_eq_true _ _ |>.mpr ⟨isRelSigma2b_of_isRelSigma1b hmid1, isRelSigma2b_relDualNeg hmid1⟩
          refine .cut Γb (weakenRelForm θ :: Δ2) (.disj midF (relDualNeg midF)) hmidDisj2
            (.disjR Γb _ midF (relDualNeg midF) (relHigh_lem midF hmid1 Γb _))
            (.disjL Γb (weakenRelForm θ :: Δ2) midF (relDualNeg midF) ?_ ?_)
          · -- `φAt nextCur` holds: split on `t2 ≤ b2 + Hcur ∨ b2 + Hcur ≤ t2`
            let Γc := midF :: Γb
            refine .cut Γc (weakenRelForm θ :: Δ2)
              (.disj (.le t2 (relAddTerm b2 Hcur)) (.le (relAddTerm b2 Hcur) t2)) rfl
              (.basicAx Γc _ (.leTotal t2 (relAddTerm b2 Hcur)))
              (.disjL Γc (weakenRelForm θ :: Δ2) _ _ ?_ ?_)
            · -- `t2 ≤ b2 + Hcur`: `nextCur = t2`, contradicting `relDualNeg (φAt t2)`
              let Γd := .le t2 (relAddTerm b2 Hcur) :: Γc
              have hmt : RelS22AlphaProof (ctx + 2) Γd (.eq nextCur t2 :: Δ2) :=
                relHighModusPonens Γd Δ2 (.le t2 (relAddTerm b2 Hcur)) (.eq nextCur t2)
                  rfl (Or.inl rfl) rfl
                  (.ax Γd _ _ List.mem_cons_self List.mem_cons_self)
                  (.arithAx Γd Δ2 (.minEqLeft t2 (relAddTerm b2 Hcur)))
              have hφt2 : RelS22AlphaProof (ctx + 2) Γd (φAt t2 :: Δ2) := by
                rw [← hφAt_sub t2]
                exact relHighEqSubstSucc Γd Δ2 nextCur t2 φLift3 hφLift2 hmt
                  (by rw [hφAt_sub]; exact .ax Γd _ _ (.tail _ List.mem_cons_self) List.mem_cons_self)
              have hφt2_eq : weakenRelForm (weakenRelForm (relDualNeg φt)) = relDualNeg (φAt t2) := by
                simp only [weakenRelForm, relDualNeg_rename, φt, φAt, sh2, t2]
                congr 1
                have hs1 := relBussForm_rename_subst_loc id Fin.succ (relSubstOne t)
                  (Fin.cases (weakenRelTerm t) (fun i => .var i.succ))
                  (fun i => by cases i using Fin.cases <;> rfl) φ
                rw [relBussForm_rename_id_loc] at hs1
                rw [← hs1]
                have hs2 := relBussForm_rename_subst_loc id Fin.succ
                  (Fin.cases (weakenRelTerm t) (fun i => .var i.succ))
                  (Fin.cases (weakenRelTerm (weakenRelTerm t)) (fun i => .var i.succ.succ))
                  (fun i => by cases i using Fin.cases <;> rfl) φ
                rw [relBussForm_rename_id_loc] at hs2
                exact hs2.symm
              have hmemD : relDualNeg (φAt t2) ∈ Γd := by
                rw [← hφt2_eq]
                exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _
                  (List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self))))))))
              exact .weakenR Γd Δ2 (weakenRelForm θ)
                (.cut Γd Δ2 (φAt t2) (isRelSigma2b_of_isRelSigma1b (hφAt1 t2)) hφt2
                  (relHighWeakenSub (fun x hx => by
                    rcases List.mem_cons.mp hx with rfl | hx1
                    · exact List.mem_cons_self
                    · rcases List.mem_cons.mp hx1 with rfl | hx2
                      · exact .tail _ hmemD
                      · exact .tail _ hx2)
                    (fun _ hm => hm) (relHigh_dualContra (φAt t2) (hφAt1 t2) Γd Δ2)))
            · -- `b2 + Hcur ≤ t2`: witness `w := nextCur`
              let Γe := .le (relAddTerm b2 Hcur) t2 :: Γc
              have hm_eq : RelS22AlphaProof (ctx + 2) Γe (.eq nextCur (relAddTerm b2 Hcur) :: Δ2) :=
                relHighModusPonens Γe Δ2 (.le (relAddTerm b2 Hcur) t2)
                  (.eq nextCur (relAddTerm b2 Hcur)) rfl (Or.inl rfl) rfl
                  (.ax Γe _ _ List.mem_cons_self List.mem_cons_self)
                  (.arithAx Γe Δ2 (.minEqRight t2 (relAddTerm b2 Hcur)))
              have hm_le : RelS22AlphaProof (ctx + 2) Γe (.le nextCur t2 :: Δ2) := by
                let ψ : RelBussForm (ctx + 3) := .le (.var 0) (weakenRelTerm t2)
                have hp1 : ψ.subst (relSubstOne (relAddTerm b2 Hcur)) =
                    .le (relAddTerm b2 Hcur) t2 := by
                  simp only [ψ, RelBussForm.subst, relSubstOne_weakenRelTerm_loc]; rfl
                have hp2 : ψ.subst (relSubstOne nextCur) = .le nextCur t2 := by
                  simp only [ψ, RelBussForm.subst, relSubstOne_weakenRelTerm_loc]; rfl
                rw [← hp2]
                exact relHighEqSubstSucc Γe Δ2 (relAddTerm b2 Hcur) nextCur ψ rfl
                  (relHighEqSym Γe Δ2 _ _ hm_eq)
                  (by rw [hp1]; exact .ax Γe _ _ List.mem_cons_self List.mem_cons_self)
              have hsum : RelS22AlphaProof (ctx + 2) Γe
                  (.eq (relAddTerm nextCur Hcur) (relAddTerm b2 Hhalf) :: Δ2) :=
                relHighEqTrans Γe Δ2 _ (relAddTerm (relAddTerm b2 Hcur) Hcur) _
                  (relHighAddCongrL Γe Δ2 nextCur (relAddTerm b2 Hcur) Hcur hm_eq)
                  (relHighEqTrans Γe Δ2 _ (relAddTerm b2 (relAddTerm Hcur Hcur)) _
                    (.arithAx Γe Δ2 (.addAssoc b2 Hcur Hcur))
                    (relHighEqTrans Γe Δ2 _ (relAddTerm b2 (relS0Term Hcur)) _
                      (relHighAddCongrR Γe Δ2 b2 _ _ (.arithAx Γe Δ2 (.addS0Self Hcur)))
                      (relHighAddCongrR Γe Δ2 b2 _ _
                        (relHighEqSym Γe Δ2 _ _
                          (.ax Γe _ _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)))))
              have hmin_eq : RelS22AlphaProof (ctx + 2) Γe
                  (.eq nextHalf (relMinTerm t2 (relAddTerm nextCur Hcur)) :: Δ2) :=
                relHighEqSym Γe Δ2 _ _ (relHighMinCongrR Γe Δ2 t2 _ _ hsum)
              exact introTheta nextCur hm_le
                (.ax Γe _ _ (.tail _ List.mem_cons_self) List.mem_cons_self)
                (by
                  rw [← hφAtD_sub (relMinTerm t2 (relAddTerm nextCur Hcur))]
                  exact relHighEqSubstSucc Γe Δ2 nextHalf _ (relDualNeg φLift3) hφLiftD hmin_eq
                    (by
                      rw [hφAtD_sub]
                      exact .ax Γe _ _
                        (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ List.mem_cons_self)))))
                        List.mem_cons_self))
          · -- `relDualNeg (φAt nextCur)` holds: witness `w := b2`
            let Γf := relDualNeg midF :: Γb
            exact introTheta b2
              (.ax Γf _ _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
              (.ax Γf _ _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))) List.mem_cons_self)
              (.ax Γf _ _ List.mem_cons_self List.mem_cons_self)
    · -- Right side of `cut θ[t]`: `θ[t] :: Γ' ⊢ Δ`
      rw [relHalvingPred_substOne]
      refine .exBL Γ' Δ t _ ?_
      refine .exchangeL (Δ.map weakenRelForm) (List.Perm.swap _ _ _)
        (.conjL _ (Δ.map weakenRelForm) _ _
          (.exchangeL _ (List.Perm.cons _ (List.Perm.swap _ _ _))
            (.exchangeL _ (List.Perm.swap _ _ _) ?_)))
      let t1 : RelPV1Term (ctx + 1) := weakenRelTerm t
      let b1 : RelPV1Term (ctx + 1) := .var 0
      let u1 : RelPV1Term (ctx + 1) := relMinTerm t1 (relAddTerm b1 (relHalvePowTerm t1 t1))
      let Δ1 := Δ.map weakenRelForm
      let Γb := .le b1 t1 :: φ :: relDualNeg (φ.subst (relSubstZeroInPlace u1)) ::
        (Γ'.map weakenRelForm)
      let φLift2 : RelBussForm (ctx + 2) :=
        φ.subst (Fin.cases (.var 0) (fun i => .var i.succ.succ))
      have hφL2 : IsRelSigma2b φLift2 = true := by
        simp only [φLift2, isRelSigma2b_subst]; exact isRelSigma2b_of_isRelSigma1b hφ
      have hφLD : IsRelSigma2b (relDualNeg φLift2) = true :=
        isRelSigma2b_relDualNeg (by simp only [φLift2, isRelSigma1b_subst]; exact hφ)
      have hLsub : ∀ w : RelPV1Term (ctx + 1),
          φLift2.subst (relSubstOne w) = φ.subst (relSubstZeroInPlace w) := fun w => by
        simp only [φLift2, relBussForm_subst_subst_loc]; congr 1; funext i
        cases i using Fin.cases <;> rfl
      refine .cut Γb Δ1 (.disj (.le t1 b1) (.le (relSuccTerm b1) t1)) rfl
        (.arithAx Γb Δ1 (.ltSucc t1 b1))
        (.disjL Γb Δ1 _ _ ?_ ?_)
      · -- `t1 ≤ b1`: `b1 = t1`, contradicting `weakenRelForm (relDualNeg φt)`
        let Γc := .le t1 b1 :: Γb
        have hbt : RelS22AlphaProof (ctx + 1) Γc (.eq b1 t1 :: Δ1) :=
          relHighModusPonens Γc Δ1 (.conj (.le b1 t1) (.le t1 b1)) (.eq b1 t1) rfl (Or.inl rfl) rfl
            (.conjR Γc Δ1 _ _
              (.ax Γc _ _ (.tail _ List.mem_cons_self) List.mem_cons_self)
              (.ax Γc _ _ List.mem_cons_self List.mem_cons_self))
            (.basicAx Γc Δ1 (.leAntisym b1 t1))
        have hφ0 : φ.subst (relSubstZeroInPlace b1) = φ := by
          have hid : relSubstZeroInPlace b1 = RelPV1Term.var := by
            funext i; cases i using Fin.cases <;> rfl
          rw [hid, relBussForm_subst_id_loc]
        have hφt1_eq : weakenRelForm φt = φ.subst (relSubstZeroInPlace t1) := by
          have hs := relBussForm_rename_subst_loc id Fin.succ (relSubstOne t)
            (relSubstZeroInPlace t1) (fun i => by cases i using Fin.cases <;> rfl) φ
          simpa only [weakenRelForm, relBussForm_rename_id_loc] using hs.symm
        have hφ_t1 : RelS22AlphaProof (ctx + 1) Γc (weakenRelForm φt :: Δ1) := by
          rw [hφt1_eq, ← hLsub t1]
          exact relHighEqSubstSucc Γc Δ1 b1 t1 φLift2 hφL2 hbt
            (by
              rw [hLsub, hφ0]
              exact .ax Γc _ _ (.tail _ (.tail _ List.mem_cons_self)) List.mem_cons_self)
        have hmemD : relDualNeg (weakenRelForm φt) ∈ Γc := by
          dsimp only [weakenRelForm]
          rw [← relDualNeg_rename Fin.succ φt]
          exact .tail _ (.tail _ (.tail _ (.tail _ (List.mem_map_of_mem List.mem_cons_self))))
        exact .cut Γc Δ1 (weakenRelForm φt)
          (by rw [weakenRelForm, isRelSigma2b_rename]; exact isRelSigma2b_of_isRelSigma1b hφt1)
          hφ_t1
          (relHighWeakenSub (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact List.mem_cons_self
            · rcases List.mem_cons.mp hx1 with rfl | hx2
              · exact .tail _ hmemD
              · exact .tail _ hx2)
            (fun _ hm => hm)
            (relHigh_dualContra (weakenRelForm φt)
              (by rw [weakenRelForm, isRelSigma1b_rename]; exact hφt1) Γc Δ1))
      · -- `succ b1 ≤ t1`: `u1 = succ b1`, contradicting `ihs`
        let Γd := .le (relSuccTerm b1) t1 :: Γb
        have haddS : RelS22AlphaProof (ctx + 1) Γd
            (.eq (relAddTerm b1 (relHalvePowTerm t1 t1)) (relSuccTerm b1) :: Δ1) :=
          relHighEqTrans Γd Δ1 _ (relAddTerm b1 relOneTerm) _
            (relHighAddCongrR Γd Δ1 b1 _ _ (.arithAx Γd Δ1 (.halvePowSelf t1)))
            (.arithAx Γd Δ1 (.addOneSucc b1))
        have hleS : RelS22AlphaProof (ctx + 1) Γd
            (.le (relAddTerm b1 (relHalvePowTerm t1 t1)) t1 :: Δ1) := by
          let ψ : RelBussForm (ctx + 2) := .le (.var 0) (weakenRelTerm t1)
          have hp1 : ψ.subst (relSubstOne (relSuccTerm b1)) = .le (relSuccTerm b1) t1 := by
            simp only [ψ, RelBussForm.subst, relSubstOne_weakenRelTerm_loc]; rfl
          have hp2 : ψ.subst (relSubstOne (relAddTerm b1 (relHalvePowTerm t1 t1))) =
              .le (relAddTerm b1 (relHalvePowTerm t1 t1)) t1 := by
            simp only [ψ, RelBussForm.subst, relSubstOne_weakenRelTerm_loc]; rfl
          rw [← hp2]
          exact relHighEqSubstSucc Γd Δ1 (relSuccTerm b1) _ ψ rfl
            (relHighEqSym Γd Δ1 _ _ haddS)
            (by rw [hp1]; exact .ax Γd _ _ List.mem_cons_self List.mem_cons_self)
        have hu1_eq : RelS22AlphaProof (ctx + 1) Γd (.eq u1 (relSuccTerm b1) :: Δ1) :=
          relHighEqTrans Γd Δ1 u1 (relAddTerm b1 (relHalvePowTerm t1 t1)) (relSuccTerm b1)
            (relHighModusPonens Γd Δ1 _ _ rfl (Or.inl rfl) rfl hleS
              (.arithAx Γd Δ1 (.minEqRight t1 _)))
            haddS
        have hdn_succ : RelS22AlphaProof (ctx + 1) Γd
            (relDualNeg (φ.subst (relSubstZeroInPlace (relSuccTerm b1))) :: Δ1) := by
          rw [← hLsub (relSuccTerm b1), ← relDualNeg_subst]
          exact relHighEqSubstSucc Γd Δ1 u1 (relSuccTerm b1) (relDualNeg φLift2) hφLD hu1_eq
            (by
              rw [relDualNeg_subst, hLsub]
              exact .ax Γd _ _ (.tail _ (.tail _ (.tail _ List.mem_cons_self))) List.mem_cons_self)
        have hstep_w : RelS22AlphaProof (ctx + 1) Γd
            (φ.subst (relSubstZeroInPlace (relSuccTerm b1)) :: Δ1) :=
          relHighWeakenSub (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx1
            · exact .tail _ (.tail _ List.mem_cons_self)
            · exact .tail _ (.tail _ (.tail _ (.tail _ (.tail _ hx1)))))
            (fun _ hm => hm) ihs
        let φS := φ.subst (relSubstZeroInPlace (relSuccTerm b1))
        have hφS1 : IsRelSigma1b φS = true := by simp only [φS, isRelSigma1b_subst]; exact hφ
        exact .cut Γd Δ1 φS (isRelSigma2b_of_isRelSigma1b hφS1) hstep_w
          (.cut (φS :: Γd) Δ1 (relDualNeg φS) (isRelSigma2b_relDualNeg hφS1)
            (.weakenL Γd (relDualNeg φS :: Δ1) φS hdn_succ)
            (relHighWeakenSub (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx1
              · exact .tail _ List.mem_cons_self
              · rcases List.mem_cons.mp hx1 with rfl | hx2
                · exact List.mem_cons_self
                · exact .tail _ (.tail _ hx2))
              (fun _ hm => hm) (relHigh_dualContra φS hφS1 Γd Δ1)))
  exact .cut Γ (φt :: Δ) (relDualNeg φt) (isRelSigma2b_relDualNeg hφt1)
    (.exchangeR Γ (List.Perm.swap _ _ Δ) (relHigh_lem (sys := .s22) φt hφt1 Γ Δ))
    (.weakenR _ Δ φt hMain)

/-- **Relativized Buss Binary-Search Inclusion (`t12Alpha_to_s22Alpha`):**
Every `T12AlphaProof ctx Γ Δ` embeds constructively into `RelS22AlphaProof ctx Γ Δ` (`T¹₂(α) ⊆ S²₂(α)`),
simulating linear `Σ₁ᵇ(α)-IND` via `Σ₂ᵇ(α)-PIND` on the interval-halving predicate `relHalvingPred`. -/
def t12Alpha_to_s22Alpha : ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    T12AlphaProof ctx Γ Δ → RelS22AlphaProof ctx Γ Δ
  | _, _, _, .ax Γ Δ φ _ _ hΓ hΔ => .ax Γ Δ φ hΓ hΔ
  | _, _, _, .botL Γ Δ _ => .botL Γ Δ
  | _, _, _, .topR Γ Δ _ => .topR Γ Δ
  | _, _, _, .basicAx Γ Δ hb _ => .basicAx Γ Δ hb
  | _, _, _, .weakenL Γ Δ φ _ h => .weakenL Γ Δ φ (t12Alpha_to_s22Alpha h)
  | _, _, _, .weakenR Γ Δ φ _ h => .weakenR Γ Δ φ (t12Alpha_to_s22Alpha h)
  | _, _, _, .exchangeL Δ hp h => .exchangeL Δ hp (t12Alpha_to_s22Alpha h)
  | _, _, _, .exchangeR Γ hp h => .exchangeR Γ hp (t12Alpha_to_s22Alpha h)
  | _, _, _, .contractL Γ Δ φ h => .contractL Γ Δ φ (t12Alpha_to_s22Alpha h)
  | _, _, _, .contractR Γ Δ φ h => .contractR Γ Δ φ (t12Alpha_to_s22Alpha h)
  | _, _, _, .negL Γ Δ φ h0 h =>
      .negL Γ Δ φ (Or.inl (isRelSigma1b_of_isRelSigma0b h0)) (t12Alpha_to_s22Alpha h)
  | _, _, _, .negR Γ Δ φ h0 h =>
      .negR Γ Δ φ (Or.inl (isRelSigma1b_of_isRelSigma0b h0)) (t12Alpha_to_s22Alpha h)
  | _, _, _, .conjL Γ Δ φ ψ h => .conjL Γ Δ φ ψ (t12Alpha_to_s22Alpha h)
  | _, _, _, .conjR Γ Δ φ ψ _ h₁ h₂ =>
      .conjR Γ Δ φ ψ (t12Alpha_to_s22Alpha h₁) (t12Alpha_to_s22Alpha h₂)
  | _, _, _, .disjL Γ Δ φ ψ _ h₁ h₂ =>
      .disjL Γ Δ φ ψ (t12Alpha_to_s22Alpha h₁) (t12Alpha_to_s22Alpha h₂)
  | _, _, _, .disjR Γ Δ φ ψ _ h => .disjR Γ Δ φ ψ (t12Alpha_to_s22Alpha h)
  | _, _, _, .implL Γ Δ φ ψ h0 h₁ h₂ =>
      .implL Γ Δ φ ψ (Or.inl (isRelSigma1b_of_isRelSigma0b h0))
        (t12Alpha_to_s22Alpha h₁) (t12Alpha_to_s22Alpha h₂)
  | _, _, _, .implR Γ Δ φ ψ h0 h =>
      .implR Γ Δ φ ψ (Or.inl (isRelSigma1b_of_isRelSigma0b h0)) (t12Alpha_to_s22Alpha h)
  | _, _, _, .eqSubst t₁ t₂ φ h1 => .eqSubst t₁ t₂ φ (isRelSigma2b_of_isRelSigma1b h1)
  | _, _, _, .cut Γ Δ χ h1 h₁ h₂ =>
      .cut Γ Δ χ (isRelSigma2b_of_isRelSigma1b h1)
        (t12Alpha_to_s22Alpha h₁) (t12Alpha_to_s22Alpha h₂)
  | _, _, _, .pind _ _ _ hok _ _ _ => False.elim hok
  | _, _, _, .ind Γ Δ φ hok t h₀ hs =>
      relT12Ind_in_s22 Γ Δ φ hok.2 t (t12Alpha_to_s22Alpha h₀) (t12Alpha_to_s22Alpha hs)
  | _, _, _, .exBL Γ Δ t φ _ h => .exBL Γ Δ t φ (t12Alpha_to_s22Alpha h)
  | _, _, _, .exBR Γ Δ t u φ _ h₁ h₂ =>
      .exBR Γ Δ t u φ (t12Alpha_to_s22Alpha h₁) (t12Alpha_to_s22Alpha h₂)
  | _, _, _, .allBR Γ Δ t φ _ h =>
      .allBR Γ Δ t φ (t12Alpha_to_s22Alpha h)
  | _, _, _, .exSharpL Γ Δ t φ _ h => .exSharpL Γ Δ t φ (t12Alpha_to_s22Alpha h)
  | _, _, _, .exSharpR Γ Δ t u φ _ h₁ h₂ =>
      .exSharpR Γ Δ t u φ (t12Alpha_to_s22Alpha h₁) (t12Alpha_to_s22Alpha h₂)
  | _, _, _, .allSharpL Γ Δ t u φ _ h₁ h₂ =>
      .allSharpL Γ Δ t u φ (t12Alpha_to_s22Alpha h₁) (t12Alpha_to_s22Alpha h₂)
  | _, _, _, .allSharpR Γ Δ t φ _ h => .allSharpR Γ Δ t φ (t12Alpha_to_s22Alpha h)

/-- **Inclusion `S²₂(α) ⊆ T²₂(α)` (`s22Alpha_to_t22Alpha`):**
Every `RelS22AlphaProof ctx Γ Δ` embeds constructively into `RelT22AlphaProof ctx Γ Δ` by
simulating `Σ₂ᵇ(α)-PIND` with linear `Σ₂ᵇ(α)-IND` over binary prefix shifts `relPrefixTerm`. -/
def s22Alpha_to_t22Alpha : ∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
    RelS22AlphaProof ctx Γ Δ → RelT22AlphaProof ctx Γ Δ
  | _, _, _, .ax Γ Δ φ hΓ hΔ => .ax Γ Δ φ hΓ hΔ
  | _, _, _, .botL Γ Δ => .botL Γ Δ
  | _, _, _, .topR Γ Δ => .topR Γ Δ
  | _, _, _, .basicAx Γ Δ hb => .basicAx Γ Δ hb
  | _, _, _, .arithAx Γ Δ ha => .arithAx Γ Δ ha
  | _, _, _, .weakenL Γ Δ φ h => .weakenL Γ Δ φ (s22Alpha_to_t22Alpha h)
  | _, _, _, .weakenR Γ Δ φ h => .weakenR Γ Δ φ (s22Alpha_to_t22Alpha h)
  | _, _, _, .exchangeL Δ hp h => .exchangeL Δ hp (s22Alpha_to_t22Alpha h)
  | _, _, _, .exchangeR Γ hp h => .exchangeR Γ hp (s22Alpha_to_t22Alpha h)
  | _, _, _, .contractL Γ Δ φ h => .contractL Γ Δ φ (s22Alpha_to_t22Alpha h)
  | _, _, _, .contractR Γ Δ φ h => .contractR Γ Δ φ (s22Alpha_to_t22Alpha h)
  | _, _, _, .negL Γ Δ φ hok h => .negL Γ Δ φ hok (s22Alpha_to_t22Alpha h)
  | _, _, _, .negR Γ Δ φ hok h => .negR Γ Δ φ hok (s22Alpha_to_t22Alpha h)
  | _, _, _, .conjL Γ Δ φ ψ h => .conjL Γ Δ φ ψ (s22Alpha_to_t22Alpha h)
  | _, _, _, .conjR Γ Δ φ ψ h₁ h₂ =>
      .conjR Γ Δ φ ψ (s22Alpha_to_t22Alpha h₁) (s22Alpha_to_t22Alpha h₂)
  | _, _, _, .disjL Γ Δ φ ψ h₁ h₂ =>
      .disjL Γ Δ φ ψ (s22Alpha_to_t22Alpha h₁) (s22Alpha_to_t22Alpha h₂)
  | _, _, _, .disjR Γ Δ φ ψ h => .disjR Γ Δ φ ψ (s22Alpha_to_t22Alpha h)
  | _, _, _, .implL Γ Δ φ ψ hok h₁ h₂ =>
      .implL Γ Δ φ ψ hok (s22Alpha_to_t22Alpha h₁) (s22Alpha_to_t22Alpha h₂)
  | _, _, _, .implR Γ Δ φ ψ hok h => .implR Γ Δ φ ψ hok (s22Alpha_to_t22Alpha h)
  | _, _, _, .eqSubst t₁ t₂ φ hok => .eqSubst t₁ t₂ φ hok
  | _, _, _, .cut Γ Δ χ hok h₁ h₂ =>
      .cut Γ Δ χ hok (s22Alpha_to_t22Alpha h₁) (s22Alpha_to_t22Alpha h₂)
  | _, _, _, .indSigma2b _ _ _ hsys _ _ _ _ => False.elim (by cases hsys)
  | _, _, _, .exBL Γ Δ t φ h => .exBL Γ Δ t φ (s22Alpha_to_t22Alpha h)
  | _, _, _, .exBR Γ Δ t u φ h₁ h₂ =>
      .exBR Γ Δ t u φ (s22Alpha_to_t22Alpha h₁) (s22Alpha_to_t22Alpha h₂)
  | _, _, _, .allBL Γ Δ t u φ hπ h₁ h₂ =>
      .allBL Γ Δ t u φ hπ (s22Alpha_to_t22Alpha h₁) (s22Alpha_to_t22Alpha h₂)
  | _, _, _, .allBR Γ Δ t φ h => .allBR Γ Δ t φ (s22Alpha_to_t22Alpha h)
  | _, _, _, .exSharpL Γ Δ t φ h => .exSharpL Γ Δ t φ (s22Alpha_to_t22Alpha h)
  | _, _, _, .exSharpR Γ Δ t u φ h₁ h₂ =>
      .exSharpR Γ Δ t u φ (s22Alpha_to_t22Alpha h₁) (s22Alpha_to_t22Alpha h₂)
  | _, _, _, .allSharpL Γ Δ t u φ h₁ h₂ =>
      .allSharpL Γ Δ t u φ (s22Alpha_to_t22Alpha h₁) (s22Alpha_to_t22Alpha h₂)
  | _, _, _, .allSharpR Γ Δ t φ h => .allSharpR Γ Δ t φ (s22Alpha_to_t22Alpha h)
  | ctx, _, _, .pindSigma2b Γ Δ φ _ hσ t h0 hs => by
      let h0T := s22Alpha_to_t22Alpha h0
      let hsT := s22Alpha_to_t22Alpha hs
      let t' : RelPV1Term (ctx + 1) := weakenRelTerm t
      let pref : RelPV1Term (ctx + 1) := relPrefixTerm t' (.var 0)
      let ψ : RelBussForm (ctx + 1) :=
        .impl (.le (.var 0) (relBitLenTerm t')) (φ.subst (relSubstZeroInPlace pref))
      have hψσ : IsRelSigma2b ψ = true := by
        rw [IsRelSigma2b, Bool.and_eq_true, isRelSigma2b_subst]; exact ⟨rfl, hσ⟩
      have hprefSub : ∀ u : RelPV1Term ctx,
          (φ.subst (relSubstZeroInPlace pref)).subst (relSubstOne u) =
            φ.subst (relSubstOne (relPrefixTerm t u)) := fun u => by
        rw [relBussForm_subst_subst_loc]; congr 1; funext i; cases i using Fin.cases with
        | zero =>
            simp only [relSubstZeroInPlace, Fin.cases_zero, pref, relPrefixTerm, t',
              RelPV1Term.subst, relShrTerm_subst_loc, relBitLenTerm_subst_loc,
              relSubstOne_weakenRelTerm_loc]
            rfl
        | succ _ => rfl
      have hprefStep : ∀ u : RelPV1Term (ctx + 1),
          (φ.subst (relSubstZeroInPlace pref)).subst (relSubstZeroInPlace u) =
            φ.subst (relSubstZeroInPlace (relPrefixTerm t' u)) := fun u => by
        rw [relBussForm_subst_subst_loc]; congr 1; funext i; cases i using Fin.cases with
        | zero =>
            simp only [relSubstZeroInPlace, Fin.cases_zero, pref, relPrefixTerm, t',
              RelPV1Term.subst, relShrTerm_subst_loc, relBitLenTerm_subst_loc,
              relSubstZeroInPlace_weakenRelTerm_loc]
        | succ _ => rfl
      have hbasePref : RelT22AlphaProof ctx Γ (.eq relZeroTerm (relPrefixTerm t relZeroTerm) :: Δ) := by
        have hbl : RelT22AlphaProof ctx Γ
            (.eq (relPrefixTerm t relZeroTerm) (relShrTerm t (relBitLenTerm t)) :: Δ) := by
          let φ₁ : RelBussForm (ctx + 1) :=
            .eq (relPrefixTerm (weakenRelTerm t) relZeroTerm)
              (relShrTerm (weakenRelTerm t) (relBitLenTerm (.var 0)))
          have hφ₁ : ∀ u : RelPV1Term ctx, φ₁.subst (relSubstOne u) =
              .eq (relPrefixTerm t relZeroTerm) (relShrTerm t (relBitLenTerm u)) := fun u => by
            simp only [φ₁, RelBussForm.subst, relPrefixTerm, relShrTerm_subst_loc,
              relBitLenTerm_subst_loc, relZeroTerm_subst, relSubstOne_weakenRelTerm_loc]; rfl
          rw [← hφ₁ t]
          exact relHighEqSubstSucc Γ Δ _ _ φ₁ rfl (.basicAx Γ Δ (.shrZero t))
            (by rw [hφ₁]; exact .basicAx Γ Δ (.eqRefl (relPrefixTerm t relZeroTerm)))
        let φ₂ : RelBussForm (ctx + 1) := .eq (relPrefixTerm (weakenRelTerm t) relZeroTerm) (.var 0)
        have hφ₂ : ∀ u : RelPV1Term ctx, φ₂.subst (relSubstOne u) =
            .eq (relPrefixTerm t relZeroTerm) u := fun u => by
          simp only [φ₂, RelBussForm.subst, relPrefixTerm, relShrTerm_subst_loc,
            relBitLenTerm_subst_loc, relZeroTerm_subst, relSubstOne_weakenRelTerm_loc]; rfl
        exact relHighEqSym Γ Δ _ _ (by
          rw [← hφ₂ relZeroTerm]
          exact relHighEqSubstSucc Γ Δ _ _ φ₂ rfl (.basicAx Γ Δ (.shrBitLen t))
            (by rw [hφ₂]; exact hbl))
      have htEqPref : RelT22AlphaProof ctx Γ (.eq (relPrefixTerm t (relBitLenTerm t)) t :: Δ) := by
        let pT := relPrefixTerm t (relBitLenTerm t)
        let φ₁ : RelBussForm (ctx + 1) :=
          .eq (relPrefixTerm (weakenRelTerm t) (relBitLenTerm (weakenRelTerm t)))
            (relShrTerm (weakenRelTerm t) (relBitLenTerm (.var 0)))
        have hφ₁ : ∀ u : RelPV1Term ctx, φ₁.subst (relSubstOne u) =
            .eq pT (relShrTerm t (relBitLenTerm u)) := fun u => by
          simp only [φ₁, pT, RelBussForm.subst, relPrefixTerm, relShrTerm_subst_loc,
            relBitLenTerm_subst_loc, relSubstOne_weakenRelTerm_loc]; rfl
        have h1 : RelT22AlphaProof ctx Γ (.eq pT (relShrTerm t (relBitLenTerm relZeroTerm)) :: Δ) := by
          rw [← hφ₁ relZeroTerm]
          exact relHighEqSubstSucc Γ Δ _ _ φ₁ rfl (.basicAx Γ Δ (.shrBitLen t))
            (by rw [hφ₁]; exact .basicAx Γ Δ (.eqRefl pT))
        let φ₂ : RelBussForm (ctx + 1) :=
          .eq (relPrefixTerm (weakenRelTerm t) (relBitLenTerm (weakenRelTerm t)))
            (relShrTerm (weakenRelTerm t) (.var 0))
        have hφ₂ : ∀ u : RelPV1Term ctx, φ₂.subst (relSubstOne u) =
            .eq pT (relShrTerm t u) := fun u => by
          simp only [φ₂, pT, RelBussForm.subst, relPrefixTerm, relShrTerm_subst_loc,
            relBitLenTerm_subst_loc, relSubstOne_weakenRelTerm_loc]; rfl
        have h2 : RelT22AlphaProof ctx Γ (.eq pT (relShrTerm t relZeroTerm) :: Δ) := by
          rw [← hφ₂ relZeroTerm]
          exact relHighEqSubstSucc Γ Δ _ _ φ₂ rfl (.basicAx Γ Δ .bitLenZero) (by rw [hφ₂]; exact h1)
        let φ₃ : RelBussForm (ctx + 1) :=
          .eq (relPrefixTerm (weakenRelTerm t) (relBitLenTerm (weakenRelTerm t))) (.var 0)
        have hφ₃ : ∀ u : RelPV1Term ctx, φ₃.subst (relSubstOne u) = .eq pT u := fun u => by
          simp only [φ₃, pT, RelBussForm.subst, relPrefixTerm, relShrTerm_subst_loc,
            relBitLenTerm_subst_loc, relSubstOne_weakenRelTerm_loc]; rfl
        rw [← hφ₃ t]
        exact relHighEqSubstSucc Γ Δ _ _ φ₃ rfl (.basicAx Γ Δ (.shrZero t)) (by rw [hφ₃]; exact h2)
      have hψsub : ∀ u : RelPV1Term ctx, ψ.subst (relSubstOne u) =
          .impl (.le u (relBitLenTerm t)) (φ.subst (relSubstOne (relPrefixTerm t u))) := fun u => by
        simp only [ψ, RelBussForm.subst, RelPV1Term.subst, relSubstOne, Fin.cases_zero,
          relBitLenTerm_subst_loc, t', relSubstOne_weakenRelTerm_loc, hprefSub]
      have hind := RelHighProof.indSigma2b Γ Δ ψ rfl hψσ (relBitLenTerm t)
        (by
          rw [hψsub]
          exact .implR Γ Δ _ _ (Or.inl rfl) (.weakenL _ _ _
            (relHighEqSubstSucc Γ Δ _ _ φ hσ hbasePref h0T)))
        (by
          let k : RelPV1Term (ctx + 1) := .var 0
          let v : RelPV1Term (ctx + 1) := relPrefixTerm t' (relSuccTerm k)
          let Γw := Γ.map weakenRelForm; let Δw := Δ.map weakenRelForm
          let H₁ := RelBussForm.le (relSuccTerm k) (relBitLenTerm t')
          let Γs := H₁ :: ψ :: Γw
          have hsub : ψ.subst (relSubstZeroInPlace (relSuccTerm (.var 0))) =
              .impl H₁ (φ.subst (relSubstZeroInPlace v)) := by
            simp only [ψ, H₁, RelBussForm.subst, RelPV1Term.subst, relSubstZeroInPlace,
              Fin.cases_zero, relBitLenTerm_subst_loc, t', relSubstZeroInPlace_weakenRelTerm_loc,
              hprefStep]
            rfl
          rw [hsub]
          refine .implR (ψ :: Γw) Δw H₁ (φ.subst (relSubstZeroInPlace v)) (Or.inl rfl) ?_
          have hkLt : RelT22AlphaProof (ctx + 1) Γs (H₁ :: Δw) :=
            .ax Γs _ H₁ List.mem_cons_self List.mem_cons_self
          have hkLe : RelT22AlphaProof (ctx + 1) Γs (.le k (relBitLenTerm t') :: Δw) :=
            .cut Γs (.le k (relBitLenTerm t') :: Δw)
              (.conj (.le k (relBitLenTerm t')) (.neg (.eq k (relBitLenTerm t')))) rfl
              (relHighModusPonens Γs (.le k (relBitLenTerm t') :: Δw) _ _ rfl (Or.inl rfl) rfl
                (.exchangeR _ (List.Perm.swap _ _ Δw) (.weakenR _ _ _ hkLt))
                (.basicAx Γs _ (.succLeToLt k (relBitLenTerm t'))))
              (.conjL Γs _ _ _ (.ax _ _ _ List.mem_cons_self List.mem_cons_self))
          have hφ_pref : RelT22AlphaProof (ctx + 1) Γs (φ.subst (relSubstZeroInPlace pref) :: Δw) :=
            relHighModusPonens Γs Δw (.le k (relBitLenTerm t'))
              (φ.subst (relSubstZeroInPlace pref)) rfl (Or.inl rfl)
              (by rw [isRelSigma2b_subst]; exact hσ) hkLe
              (.ax Γs _ ψ (.tail _ List.mem_cons_self) List.mem_cons_self)
          have hvPos : RelT22AlphaProof (ctx + 1) Γs (.le relOneTerm v :: Δw) :=
            relHighModusPonens Γs Δw _ _ rfl (Or.inl rfl) rfl hkLt
              (.basicAx Γs Δw (.shrPrefixPos t' k))
          have hvHalf : RelT22AlphaProof (ctx + 1) Γs (.eq pref (relHalfTerm v) :: Δw) :=
            relHighEqSym Γs Δw _ _ (relHighModusPonens Γs Δw _ _ rfl (Or.inl rfl) rfl hkLt
              (.basicAx Γs Δw (.shrHalfStep t' k)))
          have hφ_lift : ∀ u : RelPV1Term (ctx + 1),
              (φ.rename (liftRen Fin.succ)).subst (relSubstOne u) = φ.subst (relSubstZeroInPlace u) :=
            fun u => (relBussForm_rename_subst_loc (liftRen Fin.succ) id (relSubstZeroInPlace u)
              (relSubstOne u)
              (fun i => by
                cases i using Fin.cases with
                | zero => exact (relPV1Term_rename_id_loc u).symm
                | succ _ => rfl) φ).trans (relBussForm_rename_id_loc _)
          have hφ_half : RelT22AlphaProof (ctx + 1) Γs
              (φ.subst (relSubstZeroInPlace (relHalfTerm v)) :: Δw) := by
            rw [← hφ_lift (relHalfTerm v)]
            exact relHighEqSubstSucc Γs Δw pref (relHalfTerm v) (φ.rename (liftRen Fin.succ))
              (by rw [isRelSigma2b_rename]; exact hσ) hvHalf (by rw [hφ_lift pref]; exact hφ_pref)
          have hsSubst := relHighProof_subst (relSubstZeroInPlace v) hsT
          have hs_eq1 : (φ.subst (relSubstZeroInPlace (relHalfTerm (.var 0)))).subst
              (relSubstZeroInPlace v) = φ.subst (relSubstZeroInPlace (relHalfTerm v)) := by
            rw [relBussForm_subst_subst_loc]; congr 1; funext i; cases i using Fin.cases <;> rfl
          have hs_eq2 : (Γ.map weakenRelForm).map (RelBussForm.subst (relSubstZeroInPlace v)) = Γw := by
            rw [List.map_map]; congr 1; funext x; exact weakenRelForm_substZeroInPlace v x
          have hs_eq3 : (Δ.map weakenRelForm).map (RelBussForm.subst (relSubstZeroInPlace v)) = Δw := by
            rw [List.map_map]; congr 1; funext x; exact weakenRelForm_substZeroInPlace v x
          simp only [List.map_cons, RelBussForm.subst, relOneTerm_subst, RelPV1Term.subst,
            relSubstZeroInPlace, Fin.cases_zero, hs_eq1, hs_eq2, hs_eq3] at hsSubst
          exact .cut Γs (φ.subst (relSubstZeroInPlace v) :: Δw) (.le relOneTerm v) rfl
            (.exchangeR _ (List.Perm.swap _ _ Δw) (.weakenR _ _ _ hvPos))
            (.cut (.le relOneTerm v :: Γs) (φ.subst (relSubstZeroInPlace v) :: Δw)
              (φ.subst (relSubstZeroInPlace (relHalfTerm v)))
              (by rw [isRelSigma2b_subst]; exact hσ)
              (.weakenL _ _ (.le relOneTerm v)
                (.exchangeR _ (List.Perm.swap _ _ Δw) (.weakenR _ _ _ hφ_half)))
              (relHighWeakenSub (fun x hx => by
                rcases List.mem_cons.mp hx with rfl | hx1
                · exact .tail _ List.mem_cons_self
                · rcases List.mem_cons.mp hx1 with rfl | hx2
                  · exact List.mem_cons_self
                  · exact .tail _ (.tail _ (.tail _ (.tail _ hx2))))
                (fun _ hm => hm) hsSubst)))
      have hmid := relHighModusPonens Γ Δ _
        (φ.subst (relSubstOne (relPrefixTerm t (relBitLenTerm t)))) rfl (Or.inl rfl)
        (by rw [isRelSigma2b_subst]; exact hσ)
        (.basicAx Γ Δ (.leRefl (relBitLenTerm t))) (by rw [← hψsub]; exact hind)
      exact relHighEqSubstSucc Γ Δ _ _ φ hσ htEqPref hmid

/-- Embedding `S¹₂(α)` directly into `S²₂(α)` via `s12Alpha_to_t12Alpha` and `t12Alpha_to_s22Alpha`. -/
def s12Alpha_to_s22Alpha {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (π : S12AlphaProof ctx Γ Δ) : RelS22AlphaProof ctx Γ Δ :=
  t12Alpha_to_s22Alpha (s12Alpha_to_t12Alpha π)

/-! ### Section 1D: Relativized `CPLS(α)` & `LogCPLS(α)`, `T²₂(α) ⊢ CPLS(α)`, & `S²₂(α) ⊢ LogCPLS(α)` -/

/-- Relativized step pointer `f^α(i, x) = min(α(pair 0 (pair i x)), tB)` in context `ctx`. -/
def relCplsStep {ctx : Nat} (tB ti tx : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm tB (relPairTerm relZeroTerm (relPairTerm ti tx))

/-- Relativized color bit `G^α(i, x, y) = min(α(pair 1 (pair i (pair x y))), 1)` in context `ctx`. -/
def relCplsColorBit {ctx : Nat} (ti tx ty : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm relOneTerm (relPairTerm relOneTerm (relPairTerm ti (relPairTerm tx ty)))

/-- Relativized bottom color assignment `u^α(x) = min(α(pair 2 x), tC)` in context `ctx`. -/
def relCplsBotCol {ctx : Nat} (tC tx : RelPV1Term ctx) : RelPV1Term ctx :=
  relOracleTerm tC (relPairTerm (relS0Term relOneTerm) tx)

/-- Root-color clause `∃ y ≤ tC, G^α(0, 0, y) = 1` of relativized `CPLS(α)`. -/
def relCplsRootClause {ctx : Nat} (tC : RelPV1Term ctx) : RelBussForm ctx :=
  .exB tC (.eq (relCplsColorBit relZeroTerm relZeroTerm (.var 0)) relOneTerm)

/-- Color-drop clause `∃ i ≤ tA, ∃ x ≤ tB, ∃ y ≤ tC, succ i ≤ tA ∧ G^α(succ i, f^α(i, x), y) = 1 ∧ G^α(i, x, y) = 0`. -/
def relCplsDropClause {ctx : Nat} (tA tB tC : RelPV1Term ctx) : RelBussForm ctx :=
  .exB tA (.exB (weakenRelTerm tB) (.exB (weakenRelTerm (weakenRelTerm tC))
    (.conj (.le (relSuccTerm (.var 2)) (weakenRelTerm (weakenRelTerm (weakenRelTerm tA))))
      (.conj
        (.eq (relCplsColorBit (relSuccTerm (.var 2))
          (relCplsStep (weakenRelTerm (weakenRelTerm (weakenRelTerm tB))) (.var 2) (.var 1))
          (.var 0)) relOneTerm)
        (.eq (relCplsColorBit (.var 2) (.var 1) (.var 0)) relZeroTerm)))))

/-- Bottom-uncolored clause `∃ x ≤ tB, G^α(tA, x, u^α(x)) = 0` of relativized `CPLS(α)`. -/
def relCplsBotClause {ctx : Nat} (tA tB tC : RelPV1Term ctx) : RelBussForm ctx :=
  .exB tB (.eq (relCplsColorBit (weakenRelTerm tA) (.var 0)
    (relCplsBotCol (weakenRelTerm tC) (.var 0))) relZeroTerm)

/-- Parameterized relativized `CPLS(tA, tB, tC)` disjunction in context `ctx`. -/
def relCplsPrinciple {ctx : Nat} (tA tB tC : RelPV1Term ctx) : RelBussForm ctx :=
  .disj (relCplsRootClause tC) (.disj (relCplsDropClause tA tB tC) (relCplsBotClause tA tB tC))

/-- Canonical relativized Krajíček–Skelley–Thapen `CPLS(α, N)` formula (`a = b = c = N`, `var 0 = N`). -/
def relCplsForm : RelBussForm 1 :=
  relCplsPrinciple (.var 0) (.var 0) (.var 0)

/-- Logarithmic-depth relativized `LogCPLS(α, N)` formula (`a = |N|, b = N, c = N`, `var 0 = N`). -/
def relLogCplsForm : RelBussForm 1 :=
  relCplsPrinciple (relBitLenTerm (.var 0)) (.var 0) (.var 0)

/-- Both `relCplsForm` and `relLogCplsForm` are `Σ₁ᵇ(α)` (`IsRelSigma1b = true`). -/
theorem relCpls_and_logCpls_isRelSigma1b :
    IsRelSigma1b relCplsForm = true ∧ IsRelSigma1b relLogCplsForm = true := ⟨rfl, rfl⟩

/-- Semantic `CPLS(α, N)` solution predicate decoded from witness `w` (`RelWitnessSat α (fun _ => N) relCplsForm w`). -/
def RelCplsSolution (α : Oracle) (N w : Nat) : Prop :=
  RelWitnessSat α (fun _ => N) relCplsForm w

private def relHighOracleBitCases {sys : RelHighSys} {ctx : Nat}
    (Γ Δ : List (RelBussForm ctx)) (x : RelPV1Term ctx) :
    RelHighProof sys ctx Γ
      (.disj (.eq (relOracleTerm relOneTerm x) relZeroTerm)
        (.eq (relOracleTerm relOneTerm x) relOneTerm) :: Δ) := by
  have hs := t12Alpha_to_s22Alpha (sepOracleBitCases (Or.inr rfl) Γ Δ x)
  cases sys with
  | s22 => exact hs
  | t22 => exact s22Alpha_to_t22Alpha hs

private theorem relCplsColorBit_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (ti tx ty : RelPV1Term c₁) :
    (relCplsColorBit ti tx ty).subst σ = relCplsColorBit (ti.subst σ) (tx.subst σ) (ty.subst σ) := by
  simp only [relCplsColorBit, relOracleTerm_subst, relPairTerm_subst, relOneTerm_subst]

private theorem relCplsColorBit_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (ti tx ty : RelPV1Term c₁) :
    (relCplsColorBit ti tx ty).rename r = relCplsColorBit (ti.rename r) (tx.rename r) (ty.rename r) := by
  simp only [relCplsColorBit, relOracleTerm_rename, relPairTerm_rename, relOneTerm_rename]

private theorem relCplsStep_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (tB ti tx : RelPV1Term c₁) :
    (relCplsStep tB ti tx).subst σ = relCplsStep (tB.subst σ) (ti.subst σ) (tx.subst σ) := by
  simp only [relCplsStep, relOracleTerm_subst, relPairTerm_subst, relZeroTerm_subst]

private theorem relCplsStep_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (tB ti tx : RelPV1Term c₁) :
    (relCplsStep tB ti tx).rename r = relCplsStep (tB.rename r) (ti.rename r) (tx.rename r) := by
  simp only [relCplsStep, relOracleTerm_rename, relPairTerm_rename, relZeroTerm_rename]

private theorem relCplsBotCol_subst {c₁ c₂ : Nat} (σ : Fin c₁ → RelPV1Term c₂)
    (tC tx : RelPV1Term c₁) :
    (relCplsBotCol tC tx).subst σ = relCplsBotCol (tC.subst σ) (tx.subst σ) := by
  simp only [relCplsBotCol, relOracleTerm_subst, relPairTerm_subst, relS0Term, RelPV1Term.subst,
    relOneTerm_subst]

private theorem relCplsBotCol_rename {c₁ c₂ : Nat} (r : Fin c₁ → Fin c₂)
    (tC tx : RelPV1Term c₁) :
    (relCplsBotCol tC tx).rename r = relCplsBotCol (tC.rename r) (tx.rename r) := by
  simp only [relCplsBotCol, relOracleTerm_rename, relPairTerm_rename, relS0Term, RelPV1Term.rename,
    relOneTerm_rename]

private theorem weaken_relCplsPrinciple {ctx : Nat} (tA tB tC : RelPV1Term ctx) :
    weakenRelForm (relCplsPrinciple tA tB tC) =
      relCplsPrinciple (weakenRelTerm tA) (weakenRelTerm tB) (weakenRelTerm tC) := by
  have hw1 : ∀ u : RelPV1Term ctx,
      (weakenRelTerm u).rename (liftRen Fin.succ) = weakenRelTerm (weakenRelTerm u) := fun u => by
    simp only [weakenRelTerm, relPV1Term_rename_rename_loc]; rfl
  have hw2 : ∀ u : RelPV1Term ctx,
      (weakenRelTerm (weakenRelTerm u)).rename (liftRen (liftRen Fin.succ)) =
        weakenRelTerm (weakenRelTerm (weakenRelTerm u)) := fun u => by
    simp only [weakenRelTerm, relPV1Term_rename_rename_loc]; rfl
  have hw3 : ∀ u : RelPV1Term ctx,
      (weakenRelTerm (weakenRelTerm (weakenRelTerm u))).rename
        (liftRen (liftRen (liftRen Fin.succ))) =
        weakenRelTerm (weakenRelTerm (weakenRelTerm (weakenRelTerm u))) := fun u => by
    simp only [weakenRelTerm, relPV1Term_rename_rename_loc]; rfl
  simp only [weakenRelForm, relCplsPrinciple, relCplsRootClause, relCplsDropClause, relCplsBotClause,
    RelBussForm.rename, relCplsColorBit_rename, relCplsStep_rename, relCplsBotCol_rename,
    relZeroTerm_rename, relOneTerm_rename, relSuccTerm_rename, hw1, hw2, hw3]
  rfl

private def cplsPhi {ctx : Nat} (tB tC : RelPV1Term ctx) : RelBussForm (ctx + 1) :=
  .exB (weakenRelTerm tB)
    (.allB (weakenRelTerm (weakenRelTerm tC))
      (.eq (relCplsColorBit (.var 2) (.var 1) (.var 0)) relZeroTerm))

private def cplsInv {ctx : Nat} (tA tB tC : RelPV1Term ctx) : RelBussForm (ctx + 1) :=
  .impl (.le (.var 0) (weakenRelTerm tA)) (cplsPhi tB tC)

private theorem isRelSigma2b_cplsInv {ctx : Nat} (tA tB tC : RelPV1Term ctx) :
    IsRelSigma2b (cplsInv tA tB tC) = true := rfl

@[simp] private theorem finCases_one_loc {n : Nat} {α : Sort _} (a : α) (f : Fin (n + 1) → α) :
    (Fin.cases a f : Fin (n + 2) → α) 1 = f 0 := rfl

@[simp] private theorem finCases_two_loc {n : Nat} {α : Sort _} (a : α) (f : Fin (n + 2) → α) :
    (Fin.cases a f : Fin (n + 3) → α) 2 = f 1 := rfl

@[simp] private theorem finCases_three_loc {n : Nat} {α : Sort _} (a : α) (f : Fin (n + 3) → α) :
    (Fin.cases a f : Fin (n + 4) → α) 3 = f 2 := rfl

private theorem cplsInv_substOne {ctx : Nat} (tA tB tC u : RelPV1Term ctx) :
    (cplsInv tA tB tC).subst (relSubstOne u) =
      .impl (.le u tA)
        (.exB tB (.allB (weakenRelTerm tC)
          (.eq (relCplsColorBit (weakenRelTerm (weakenRelTerm u)) (.var 1) (.var 0)) relZeroTerm))) := by
  have hu2 : (u.rename Fin.succ).rename Fin.succ = weakenRelTerm (weakenRelTerm u) := rfl
  have htC : (weakenRelTerm (weakenRelTerm tC)).subst (liftRelSubst (relSubstOne u)) =
      weakenRelTerm tC := by
    rw [relPV1Term_weaken_subst_loc, relSubstOne_weakenRelTerm_loc]
  simp only [cplsInv, cplsPhi, RelBussForm.subst, relSubstOne_weakenRelTerm_loc, htC,
    relCplsColorBit_subst, relZeroTerm_subst, RelPV1Term.subst, liftRelSubst, relSubstOne,
    Fin.cases_zero, Fin.cases_succ, finCases_one_loc, finCases_two_loc, hu2]
  rfl

private theorem cplsInv_substZeroInPlace {ctx : Nat} (tA tB tC : RelPV1Term ctx)
    (u : RelPV1Term (ctx + 1)) :
    (cplsInv tA tB tC).subst (relSubstZeroInPlace u) =
      .impl (.le u (weakenRelTerm tA))
        (.exB (weakenRelTerm tB) (.allB (weakenRelTerm (weakenRelTerm tC))
          (.eq (relCplsColorBit (weakenRelTerm (weakenRelTerm u)) (.var 1) (.var 0)) relZeroTerm))) := by
  have hu2 : (u.rename Fin.succ).rename Fin.succ = weakenRelTerm (weakenRelTerm u) := rfl
  have htC : (weakenRelTerm (weakenRelTerm tC)).subst (liftRelSubst (relSubstZeroInPlace u)) =
      weakenRelTerm (weakenRelTerm tC) := by
    rw [relPV1Term_weaken_subst_loc, relSubstZeroInPlace_weakenRelTerm_loc]
  simp only [cplsInv, cplsPhi, RelBussForm.subst, relSubstZeroInPlace_weakenRelTerm_loc, htC,
    relCplsColorBit_subst, relZeroTerm_subst, RelPV1Term.subst, liftRelSubst, relSubstZeroInPlace,
    Fin.cases_zero, Fin.cases_succ, finCases_one_loc, finCases_two_loc, hu2]
  rfl

private def relHighDisjRLeft {sys : RelHighSys} {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    {φ ψ : RelBussForm ctx} (p : RelHighProof sys ctx Γ (φ :: Δ)) :
    RelHighProof sys ctx Γ (.disj φ ψ :: Δ) :=
  .disjR Γ Δ φ ψ (.exchangeR Γ (List.Perm.swap φ ψ Δ) (.weakenR Γ (φ :: Δ) ψ p))

private def relHighDisjRRight {sys : RelHighSys} {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    {φ ψ : RelBussForm ctx} (p : RelHighProof sys ctx Γ (ψ :: Δ)) :
    RelHighProof sys ctx Γ (.disj φ ψ :: Δ) :=
  .disjR Γ Δ φ ψ (.weakenR Γ (ψ :: Δ) φ p)

private def cplsInv_base {sys : RelHighSys} {ctx : Nat} (tA tB tC : RelPV1Term ctx) :
    RelHighProof sys ctx []
      [(cplsInv tA tB tC).subst (relSubstOne relZeroTerm), relCplsPrinciple tA tB tC] := by
  rw [cplsInv_substOne]
  refine .implR [] [relCplsPrinciple tA tB tC] (.le relZeroTerm tA) _ (Or.inl rfl) ?_
  refine .exBR _ _ tB relZeroTerm _ (.basicAx _ _ (.leZero tB)) ?_
  have hz2 : weakenRelTerm (weakenRelTerm (relZeroTerm : RelPV1Term ctx)) = relZeroTerm := by
    simp only [weakenRelTerm, relZeroTerm_rename]
  have hsub : (RelBussForm.allB (weakenRelTerm tC)
      (.eq (relCplsColorBit (weakenRelTerm (weakenRelTerm relZeroTerm)) (.var 1) (.var 0))
        relZeroTerm)).subst (relSubstOne relZeroTerm) =
      .allB tC (.eq (relCplsColorBit relZeroTerm relZeroTerm (.var 0)) relZeroTerm) := by
    rw [hz2]
    simp only [RelBussForm.subst, relSubstOne_weakenRelTerm_loc, relCplsColorBit_subst,
      relZeroTerm_subst, relZeroTerm_rename, RelPV1Term.subst, liftRelSubst, relSubstOne,
      Fin.cases_zero, finCases_one_loc]
  rw [hsub]
  refine .allBR _ _ tC _ ?_
  have hPmap : [relCplsPrinciple tA tB tC].map weakenRelForm =
      [relCplsPrinciple (weakenRelTerm tA) (weakenRelTerm tB) (weakenRelTerm tC)] := by
    rw [List.map_cons, List.map_nil, weaken_relCplsPrinciple]
  rw [hPmap]
  let y : RelPV1Term (ctx + 1) := .var 0
  let bit := relCplsColorBit relZeroTerm relZeroTerm y
  let Γ1 : List (RelBussForm (ctx + 1)) := [.le y (weakenRelTerm tC), weakenRelForm (.le relZeroTerm tA)]
  let P1 := relCplsPrinciple (weakenRelTerm tA) (weakenRelTerm tB) (weakenRelTerm tC)
  refine .cut Γ1 [.eq bit relZeroTerm, P1] (.disj (.eq bit relZeroTerm) (.eq bit relOneTerm)) rfl
    (relHighOracleBitCases Γ1 _ _)
    (.disjL Γ1 [.eq bit relZeroTerm, P1] _ _
      (.ax _ _ _ List.mem_cons_self List.mem_cons_self) ?_)
  refine .weakenR _ _ _ (relHighDisjRLeft ?_)
  refine .exBR _ [] (weakenRelTerm tC) y _
    (.ax _ _ _ (.tail _ List.mem_cons_self) List.mem_cons_self) ?_
  have hroot : (RelBussForm.eq (relCplsColorBit relZeroTerm relZeroTerm (.var 0)) relOneTerm).subst
      (relSubstOne y) = .eq bit relOneTerm := by
    simp only [RelBussForm.subst, relCplsColorBit_subst, relZeroTerm_subst, relOneTerm_subst]
    rfl
  rw [hroot]
  exact .ax _ _ _ List.mem_cons_self List.mem_cons_self

private def cplsInv_step {sys : RelHighSys} {ctx : Nat} (tA tB tC : RelPV1Term ctx) :
    RelHighProof sys (ctx + 1) [cplsInv tA tB tC]
      [(cplsInv tA tB tC).subst (relSubstZeroInPlace (relSuccTerm (.var 0))),
       weakenRelForm (relCplsPrinciple tA tB tC)] := by
  rw [cplsInv_substZeroInPlace, weaken_relCplsPrinciple]
  let i1 : RelPV1Term (ctx + 1) := .var 0
  let A1 := weakenRelTerm tA
  let B1 := weakenRelTerm tB
  let C1 := weakenRelTerm tC
  let P1 := relCplsPrinciple A1 B1 C1
  refine .implR [cplsInv tA tB tC] [P1] (.le (relSuccTerm i1) A1) _ (Or.inl rfl) ?_
  let Γ1 := [.le (relSuccTerm i1) A1, cplsInv tA tB tC]
  have hiLe : RelHighProof sys (ctx + 1) Γ1 [.le i1 A1, P1] :=
    .cut Γ1 [.le i1 A1, P1] (.conj (.le i1 A1) (.neg (.eq i1 A1))) rfl
      (relHighModusPonens Γ1 [.le i1 A1, P1] (.le (relSuccTerm i1) A1) _ rfl (Or.inl rfl) rfl
        (.ax Γ1 _ _ List.mem_cons_self List.mem_cons_self)
        (.basicAx Γ1 _ (.succLeToLt i1 A1)))
      (.conjL Γ1 _ _ _ (.ax _ _ _ List.mem_cons_self List.mem_cons_self))
  have hPhi : RelHighProof sys (ctx + 1) Γ1 [cplsPhi tB tC, P1] :=
    relHighModusPonens Γ1 [P1] (.le i1 A1) (cplsPhi tB tC) rfl (Or.inl rfl) rfl hiLe
      (.ax Γ1 _ _ (.tail _ List.mem_cons_self) List.mem_cons_self)
  let Goal1 := RelBussForm.exB B1 (.allB (weakenRelTerm C1)
    (.eq (relCplsColorBit (weakenRelTerm (weakenRelTerm (relSuccTerm i1))) (.var 1) (.var 0))
      relZeroTerm))
  refine .cut Γ1 [Goal1, P1] (cplsPhi tB tC) rfl
    (relHighWeakenSub (fun _ hm => hm)
      (fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx1
        · exact List.mem_cons_self
        · rcases List.mem_cons.mp hx1 with rfl | hx2
          · exact .tail _ (.tail _ List.mem_cons_self)
          · cases hx2) hPhi) ?_
  dsimp only [cplsPhi]
  refine .exBL Γ1 [Goal1, P1] B1 _ ?_
  -- Context `ctx + 2`: `var 0 = x`, `var 1 = i`, tail `= ρ`
  let x2 : RelPV1Term (ctx + 2) := .var 0
  let i2 : RelPV1Term (ctx + 2) := .var 1
  let A2 := weakenRelTerm A1
  let B2 := weakenRelTerm B1
  let C2 := weakenRelTerm C1
  let P2 := relCplsPrinciple A2 B2 C2
  let fStep := relCplsStep B2 i2 x2
  have hmap : [Goal1, P1].map weakenRelForm =
      [.exB B2 (.allB (weakenRelTerm C2)
        (.eq (relCplsColorBit (relSuccTerm (.var 3)) (.var 1) (.var 0)) relZeroTerm)), P2] := by
    have hwC : (weakenRelTerm C1).rename (liftRen Fin.succ) = weakenRelTerm C2 := by
      simp only [C1, C2, weakenRelTerm, relPV1Term_rename_rename_loc]
      rfl
    have hwI : (weakenRelTerm (weakenRelTerm (relSuccTerm i1))).rename
        (liftRen (liftRen Fin.succ)) = relSuccTerm (.var 3) := by
      simp only [i1, weakenRelTerm, relPV1Term_rename_rename_loc, relSuccTerm_rename,
        RelPV1Term.rename, Function.comp_apply, liftRen]
      rfl
    have hwV1 : (RelPV1Term.var 1 : RelPV1Term (ctx + 3)).rename
        (liftRen (liftRen Fin.succ)) = .var 1 := rfl
    have hwV0 : (RelPV1Term.var 0 : RelPV1Term (ctx + 3)).rename
        (liftRen (liftRen Fin.succ)) = .var 0 := rfl
    rw [List.map_cons, List.map_cons, List.map_nil]
    dsimp only [P1, P2]
    rw [weaken_relCplsPrinciple]
    simp only [Goal1, weakenRelForm, RelBussForm.rename, relCplsColorBit_rename,
      relZeroTerm_rename, hwC, hwI, hwV1, hwV0]
    rfl
  rw [hmap]
  refine .exBR _ [P2] B2 fStep _ (.basicAx _ _ (.oracleLeBound B2 _)) ?_
  have hsubF : (RelBussForm.allB (weakenRelTerm C2)
      (.eq (relCplsColorBit (relSuccTerm (.var 3)) (.var 1) (.var 0)) relZeroTerm)).subst
      (relSubstOne fStep) =
      .allB C2 (.eq (relCplsColorBit (relSuccTerm (.var 2)) (weakenRelTerm fStep) (.var 0))
        relZeroTerm) := by
    simp only [RelBussForm.subst, relSubstOne_weakenRelTerm_loc, relCplsColorBit_subst,
      relSuccTerm_subst, relZeroTerm_subst, RelPV1Term.subst, liftRelSubst, relSubstOne,
      Fin.cases_zero, finCases_one_loc, finCases_two_loc, finCases_three_loc]
    rfl
  rw [hsubF]
  refine .allBR _ [P2] C2 _ ?_
  -- Context `ctx + 3`: `var 0 = y`, `var 1 = x`, `var 2 = i`
  have hP2map : [P2].map weakenRelForm =
      [relCplsPrinciple (weakenRelTerm A2) (weakenRelTerm B2) (weakenRelTerm C2)] := by
    rw [List.map_cons, List.map_nil, weaken_relCplsPrinciple]
  rw [hP2map]
  let y3 : RelPV1Term (ctx + 3) := .var 0
  let x3 : RelPV1Term (ctx + 3) := .var 1
  let i3 : RelPV1Term (ctx + 3) := .var 2
  let A3 := weakenRelTerm A2
  let B3 := weakenRelTerm B2
  let C3 := weakenRelTerm C2
  let P3 := relCplsPrinciple A3 B3 C3
  let nextX := relCplsStep B3 i3 x3
  have hfW : weakenRelTerm fStep = nextX := by
    simp only [fStep, nextX, weakenRelTerm, relCplsStep_rename]
    rfl
  rw [hfW]
  let bitNext := relCplsColorBit (relSuccTerm i3) nextX y3
  let bitCur := relCplsColorBit i3 x3 y3
  -- Instantiate `∀ y ≤ C3, G(i3, x3, y) = 0` from `Γ` at `y3`
  let allHyp : RelBussForm (ctx + 3) :=
    .allB C3 (.eq (relCplsColorBit (.var 3) (.var 2) (.var 0)) relZeroTerm)
  have hallEq : weakenRelForm (RelBussForm.allB (weakenRelTerm (weakenRelTerm tC))
      (.eq (relCplsColorBit (.var 2) (.var 1) (.var 0)) relZeroTerm)) = allHyp := by
    have hC3 : (weakenRelTerm (weakenRelTerm tC)).rename Fin.succ = C3 := rfl
    simp only [weakenRelForm, allHyp, RelBussForm.rename, relCplsColorBit_rename,
      relZeroTerm_rename, hC3]
    rfl
  let Γ3 := (.le y3 C3) ::
    ((.le x2 B2 :: .allB (weakenRelTerm (weakenRelTerm tC))
      (.eq (relCplsColorBit (.var 2) (.var 1) (.var 0)) relZeroTerm) ::
      Γ1.map weakenRelForm).map weakenRelForm)
  have hcurSub : (RelBussForm.eq (relCplsColorBit (.var 3) (.var 2) (.var 0)) relZeroTerm).subst
      (relSubstOne y3) = .eq bitCur relZeroTerm := by
    simp only [RelBussForm.subst, relCplsColorBit_subst, relZeroTerm_subst, RelPV1Term.subst,
      relSubstOne, Fin.cases_zero, finCases_two_loc, finCases_three_loc]
    rfl
  have hAllElim : RelHighProof sys (ctx + 3) (.eq bitCur relZeroTerm :: Γ3)
      [.eq bitNext relZeroTerm, P3] := by
    let Γ4 := .eq bitCur relZeroTerm :: Γ3
    refine .cut Γ4 [.eq bitNext relZeroTerm, P3]
      (.disj (.eq bitNext relZeroTerm) (.eq bitNext relOneTerm)) rfl
      (relHighOracleBitCases Γ4 _ _)
      (.disjL Γ4 [.eq bitNext relZeroTerm, P3] _ _
        (.ax _ _ _ List.mem_cons_self List.mem_cons_self) ?_)
    -- Produce `relCplsDropClause A3 B3 C3` inside `P3`
    let Γ5 := .eq bitNext relOneTerm :: Γ4
    refine .weakenR _ _ _ (relHighDisjRRight (relHighDisjRLeft ?_))
    -- Prove `relCplsDropClause A3 B3 C3` with witnesses `i3, x3, y3`
    have hleI : .le (relSuccTerm i3) A3 ∈ Γ5 := by
      have hm : weakenRelForm (weakenRelForm (.le (relSuccTerm i1) A1)) ∈ Γ5 :=
        .tail _ (.tail _ (.tail _ (.tail _ (.tail _
          (List.mem_map_of_mem (List.mem_map_of_mem List.mem_cons_self))))))
      have hEq : weakenRelForm (weakenRelForm (.le (relSuccTerm i1) A1)) =
          .le (relSuccTerm i3) A3 := by
        simp only [weakenRelForm, RelBussForm.rename, relSuccTerm_rename, i1, i3, A2, A3]
        rfl
      rwa [hEq] at hm
    have hiLeA3 : RelHighProof sys (ctx + 3) Γ5 [.le i3 A3] :=
      .cut Γ5 [.le i3 A3] (.conj (.le i3 A3) (.neg (.eq i3 A3))) rfl
        (relHighModusPonens Γ5 [.le i3 A3] (.le (relSuccTerm i3) A3) _ rfl (Or.inl rfl) rfl
          (.ax Γ5 _ _ hleI List.mem_cons_self) (.basicAx Γ5 _ (.succLeToLt i3 A3)))
        (.conjL Γ5 _ _ _ (.ax _ _ _ List.mem_cons_self List.mem_cons_self))
    have hxLeB3 : .le x3 B3 ∈ Γ5 := by
      have hm : weakenRelForm (.le x2 B2) ∈ Γ5 :=
        .tail _ (.tail _ (.tail _ List.mem_cons_self))
      have hEq : weakenRelForm (.le x2 B2) = .le x3 B3 := by
        simp only [weakenRelForm, RelBussForm.rename, x2, x3, B3]
        rfl
      rwa [hEq] at hm
    have hyLeC3 : .le y3 C3 ∈ Γ5 := .tail _ (.tail _ List.mem_cons_self)
    refine .exBR Γ5 [] A3 i3 _ hiLeA3 ?_
    have hsub1 : (RelBussForm.exB (weakenRelTerm B3) (.exB (weakenRelTerm (weakenRelTerm C3))
        (.conj (.le (relSuccTerm (.var 2)) (weakenRelTerm (weakenRelTerm (weakenRelTerm A3))))
          (.conj (.eq (relCplsColorBit (relSuccTerm (.var 2))
              (relCplsStep (weakenRelTerm (weakenRelTerm (weakenRelTerm B3))) (.var 2) (.var 1))
              (.var 0)) relOneTerm)
            (.eq (relCplsColorBit (.var 2) (.var 1) (.var 0)) relZeroTerm))))).subst
        (relSubstOne i3) =
        .exB B3 (.exB (weakenRelTerm C3)
          (.conj (.le (relSuccTerm (weakenRelTerm (weakenRelTerm i3)))
              (weakenRelTerm (weakenRelTerm A3)))
            (.conj (.eq (relCplsColorBit (relSuccTerm (weakenRelTerm (weakenRelTerm i3)))
                (relCplsStep (weakenRelTerm (weakenRelTerm B3))
                  (weakenRelTerm (weakenRelTerm i3)) (.var 1)) (.var 0)) relOneTerm)
              (.eq (relCplsColorBit (weakenRelTerm (weakenRelTerm i3)) (.var 1) (.var 0))
                relZeroTerm)))) := by
      have hC : (weakenRelTerm (weakenRelTerm C3)).subst (liftRelSubst (relSubstOne i3)) =
          weakenRelTerm C3 := by rw [relPV1Term_weaken_subst_loc, relSubstOne_weakenRelTerm_loc]
      have hA : (weakenRelTerm (weakenRelTerm (weakenRelTerm A3))).subst
          (liftRelSubst (liftRelSubst (relSubstOne i3))) = weakenRelTerm (weakenRelTerm A3) := by
        rw [relPV1Term_weaken_subst_loc, relPV1Term_weaken_subst_loc, relSubstOne_weakenRelTerm_loc]
      have hB : (weakenRelTerm (weakenRelTerm (weakenRelTerm B3))).subst
          (liftRelSubst (liftRelSubst (relSubstOne i3))) = weakenRelTerm (weakenRelTerm B3) := by
        rw [relPV1Term_weaken_subst_loc, relPV1Term_weaken_subst_loc, relSubstOne_weakenRelTerm_loc]
      simp only [RelBussForm.subst, relSubstOne_weakenRelTerm_loc, hC, hA, hB,
        relSuccTerm_subst, relCplsColorBit_subst, relCplsStep_subst, relOneTerm_subst,
        relZeroTerm_subst]
      rfl
    rw [hsub1]
    refine .exBR Γ5 [] B3 x3 _ (.ax Γ5 _ _ hxLeB3 List.mem_cons_self) ?_
    have hsub2 : (RelBussForm.exB (weakenRelTerm C3)
        (.conj (.le (relSuccTerm (weakenRelTerm (weakenRelTerm i3)))
            (weakenRelTerm (weakenRelTerm A3)))
          (.conj (.eq (relCplsColorBit (relSuccTerm (weakenRelTerm (weakenRelTerm i3)))
              (relCplsStep (weakenRelTerm (weakenRelTerm B3))
                (weakenRelTerm (weakenRelTerm i3)) (.var 1)) (.var 0)) relOneTerm)
            (.eq (relCplsColorBit (weakenRelTerm (weakenRelTerm i3)) (.var 1) (.var 0))
              relZeroTerm)))).subst (relSubstOne x3) =
        .exB C3 (.conj (.le (relSuccTerm (weakenRelTerm i3)) (weakenRelTerm A3))
          (.conj (.eq (relCplsColorBit (relSuccTerm (weakenRelTerm i3))
              (relCplsStep (weakenRelTerm B3) (weakenRelTerm i3) (weakenRelTerm x3)) (.var 0))
              relOneTerm)
            (.eq (relCplsColorBit (weakenRelTerm i3) (weakenRelTerm x3) (.var 0)) relZeroTerm))) := by
      have hA : (weakenRelTerm (weakenRelTerm A3)).subst (liftRelSubst (relSubstOne x3)) =
          weakenRelTerm A3 := by rw [relPV1Term_weaken_subst_loc, relSubstOne_weakenRelTerm_loc]
      have hB : (weakenRelTerm (weakenRelTerm B3)).subst (liftRelSubst (relSubstOne x3)) =
          weakenRelTerm B3 := by rw [relPV1Term_weaken_subst_loc, relSubstOne_weakenRelTerm_loc]
      have hi : (weakenRelTerm (weakenRelTerm i3)).subst (liftRelSubst (relSubstOne x3)) =
          weakenRelTerm i3 := by rw [relPV1Term_weaken_subst_loc, relSubstOne_weakenRelTerm_loc]
      simp only [RelBussForm.subst, relSubstOne_weakenRelTerm_loc, hA, hB, hi,
        relSuccTerm_subst, relCplsColorBit_subst, relCplsStep_subst, relOneTerm_subst,
        relZeroTerm_subst]
      rfl
    rw [hsub2]
    refine .exBR Γ5 [] C3 y3 _ (.ax Γ5 _ _ hyLeC3 List.mem_cons_self) ?_
    have hsub3 : (RelBussForm.conj (.le (relSuccTerm (weakenRelTerm i3)) (weakenRelTerm A3))
        (.conj (.eq (relCplsColorBit (relSuccTerm (weakenRelTerm i3))
            (relCplsStep (weakenRelTerm B3) (weakenRelTerm i3) (weakenRelTerm x3)) (.var 0))
            relOneTerm)
          (.eq (relCplsColorBit (weakenRelTerm i3) (weakenRelTerm x3) (.var 0))
            relZeroTerm))).subst (relSubstOne y3) =
        .conj (.le (relSuccTerm i3) A3)
          (.conj (.eq bitNext relOneTerm) (.eq bitCur relZeroTerm)) := by
      simp only [RelBussForm.subst, relSubstOne_weakenRelTerm_loc, relSuccTerm_subst,
        relCplsColorBit_subst, relCplsStep_subst, relOneTerm_subst, relZeroTerm_subst]; rfl
    rw [hsub3]
    exact .conjR Γ5 [] _ _ (.ax Γ5 _ _ hleI List.mem_cons_self)
      (.conjR Γ5 [] _ _
        (.ax Γ5 _ _ List.mem_cons_self List.mem_cons_self)
        (.ax Γ5 _ _ (.tail _ List.mem_cons_self) List.mem_cons_self))
  have hallMem : allHyp ∈ Γ3 := by
    rw [← hallEq]; exact .tail _ (.tail _ List.mem_cons_self)
  exact relHighWeakenSub (Γ₁ := allHyp :: Γ3)
    (fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact hallMem
      · exact hx1)
    (fun _ hm => hm)
    (.allBL Γ3 [.eq bitNext relZeroTerm, P3] C3 y3 _ rfl
      (.ax Γ3 _ _ List.mem_cons_self List.mem_cons_self)
      (by rw [hcurSub]; exact hAllElim))

private def cplsInv_finish {sys : RelHighSys} {ctx : Nat} (tA tB tC : RelPV1Term ctx) :
    RelHighProof sys ctx [(cplsInv tA tB tC).subst (relSubstOne tA)]
      [relCplsPrinciple tA tB tC] := by
  rw [cplsInv_substOne]
  let P0 := relCplsPrinciple tA tB tC
  let phiA := RelBussForm.exB tB (.allB (weakenRelTerm tC)
    (.eq (relCplsColorBit (weakenRelTerm (weakenRelTerm tA)) (.var 1) (.var 0)) relZeroTerm))
  refine .implL [] [P0] (.le tA tA) phiA (Or.inl rfl) (.basicAx [] _ (.leRefl tA)) ?_
  refine .exBL [] [P0] tB _ ?_
  rw [List.map_cons, List.map_nil, weaken_relCplsPrinciple]
  let x1 : RelPV1Term (ctx + 1) := .var 0
  let A1 := weakenRelTerm tA; let B1 := weakenRelTerm tB; let C1 := weakenRelTerm tC
  let P1 := relCplsPrinciple A1 B1 C1
  let ux := relCplsBotCol C1 x1
  have hsub : (RelBussForm.eq (relCplsColorBit (weakenRelTerm A1) (.var 1) (.var 0))
      relZeroTerm).subst (relSubstOne ux) = .eq (relCplsColorBit A1 x1 ux) relZeroTerm := by
    simp only [RelBussForm.subst, relCplsColorBit_subst, relZeroTerm_subst,
      relSubstOne_weakenRelTerm_loc]
    rfl
  refine .exchangeL [P1] (List.Perm.swap _ _ [])
    (.allBL [.le x1 B1] [P1] C1 ux _ rfl (.basicAx _ _ (.oracleLeBound C1 _)) ?_)
  rw [hsub]
  dsimp only [P1, relCplsPrinciple]
  refine relHighDisjRRight (relHighDisjRRight ?_)
  refine .exBR _ [] B1 x1 _
    (.ax _ _ _ (.tail _ List.mem_cons_self) List.mem_cons_self) ?_
  have hbot : (RelBussForm.eq (relCplsColorBit (weakenRelTerm A1) (.var 0)
      (relCplsBotCol (weakenRelTerm C1) (.var 0))) relZeroTerm).subst (relSubstOne x1) =
      .eq (relCplsColorBit A1 x1 ux) relZeroTerm := by
    simp only [RelBussForm.subst, relCplsColorBit_subst, relCplsBotCol_subst, relZeroTerm_subst,
      relSubstOne_weakenRelTerm_loc]
    rfl
  rw [hbot]
  exact .ax _ _ _ List.mem_cons_self List.mem_cons_self

/-- **Theorem (`t22_proves_relativized_cpls`):**
Relativized `T²₂(α)` (`Σ₂ᵇ(α)-IND`) proves the canonical relativized Krajíček–Skelley–Thapen
`CPLS(α, N)` totality sentence `relCplsForm`. -/
theorem t22_proves_relativized_cpls : Nonempty (RelT22AlphaProof 1 [] [relCplsForm]) := by
  let v0 : RelPV1Term 1 := .var 0
  let inv := cplsInv v0 v0 v0
  have hind : RelT22AlphaProof 1 [] [inv.subst (relSubstOne v0), relCplsForm] :=
    .indSigma2b [] [relCplsForm] inv rfl (isRelSigma2b_cplsInv _ _ _) v0
      (cplsInv_base v0 v0 v0)
      (cplsInv_step v0 v0 v0)
  exact ⟨.cut [] [relCplsForm] (inv.subst (relSubstOne v0))
    (by rw [isRelSigma2b_subst]; exact isRelSigma2b_cplsInv _ _ _)
    hind (cplsInv_finish v0 v0 v0)⟩

/-- **Theorem (`s22_proves_relativized_logCpls`):**
Relativized `S²₂(α)` (`Σ₂ᵇ(α)-PIND`) proves the logarithmic-depth `LogCPLS(α, N)` totality sentence
`relLogCplsForm` (`a = |N|, b = N, c = N`). -/
theorem s22_proves_relativized_logCpls : Nonempty (RelS22AlphaProof 1 [] [relLogCplsForm]) := by
  let v0 : RelPV1Term 1 := .var 0
  let tA : RelPV1Term 1 := relBitLenTerm v0
  let inv := cplsInv tA v0 v0
  let θ : RelBussForm 2 := inv.subst (relSubstZeroInPlace (relBitLenTerm (.var 0)))
  have hθ : IsRelSigma2b θ = true := by rw [isRelSigma2b_subst]; exact isRelSigma2b_cplsInv _ _ _
  have hθsub : ∀ u : RelPV1Term 1, θ.subst (relSubstOne u) =
      inv.subst (relSubstOne (relBitLenTerm u)) := fun u => by
    simp only [θ, relBussForm_subst_subst_loc]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  have hθstep : ∀ u : RelPV1Term 2, θ.subst (relSubstZeroInPlace u) =
      inv.subst (relSubstZeroInPlace (relBitLenTerm u)) := fun u => by
    simp only [θ, relBussForm_subst_subst_loc]
    congr 1
    funext i
    cases i using Fin.cases <;> rfl
  have hpind : RelS22AlphaProof 1 [] [θ.subst (relSubstOne v0), relLogCplsForm] := by
    refine .pindSigma2b [] [relLogCplsForm] θ rfl hθ v0 ?_ ?_
    · rw [hθsub]
      exact relHighEqSubstSucc [] [relLogCplsForm] relZeroTerm (relBitLenTerm relZeroTerm) inv
        (isRelSigma2b_cplsInv _ _ _)
        (relHighEqSym [] [relLogCplsForm] _ _ (.basicAx [] _ .bitLenZero))
        (cplsInv_base tA v0 v0)
    · rw [hθstep]
      let m : RelPV1Term 2 := .var 0
      let k : RelPV1Term 2 := relBitLenTerm (relHalfTerm m)
      let Γm : List (RelBussForm 2) := [.le relOneTerm m, inv.subst (relSubstZeroInPlace k)]
      let Δm : List (RelBussForm 2) := [weakenRelForm relLogCplsForm]
      have hStepSub : RelS22AlphaProof 2 [inv.subst (relSubstZeroInPlace k)]
          [(inv.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))).subst (relSubstZeroInPlace k),
           (weakenRelForm relLogCplsForm).subst (relSubstZeroInPlace k)] :=
        relHighProof_subst (relSubstZeroInPlace k) (cplsInv_step (sys := .s22) tA v0 v0)
      have h1 : ((inv.subst (relSubstZeroInPlace (relSuccTerm (.var 0)))).subst
          (relSubstZeroInPlace k)) = inv.subst (relSubstZeroInPlace (relSuccTerm k)) := by
        rw [relBussForm_subst_subst_loc]
        congr 1
        funext i
        cases i using Fin.cases <;> rfl
      have h2 : (weakenRelForm relLogCplsForm).subst (relSubstZeroInPlace k) =
          weakenRelForm relLogCplsForm := weakenRelForm_substZeroInPlace k relLogCplsForm
      rw [h1, h2] at hStepSub
      have hSuccEq : RelS22AlphaProof 2 Γm (.eq (relSuccTerm k) (relBitLenTerm m) :: Δm) :=
        relHighModusPonens Γm Δm (.le relOneTerm m) _ rfl (Or.inl rfl) rfl
          (.ax Γm _ _ List.mem_cons_self List.mem_cons_self)
          (.basicAx Γm Δm (.bitLenHalfSucc m))
      have hLift : ∀ w : RelPV1Term 2,
          (inv.rename (liftRen Fin.succ)).subst (relSubstOne w) = inv.subst (relSubstZeroInPlace w) :=
        fun w => (relBussForm_rename_subst_loc (liftRen Fin.succ) id (relSubstZeroInPlace w)
          (relSubstOne w)
          (fun i => by
            cases i using Fin.cases with
            | zero => exact (relPV1Term_rename_id_loc w).symm
            | succ _ => rfl) inv).trans (relBussForm_rename_id_loc _)
      change RelS22AlphaProof 2 Γm (inv.subst (relSubstZeroInPlace (relBitLenTerm m)) :: Δm)
      rw [← hLift (relBitLenTerm m)]
      exact relHighEqSubstSucc Γm Δm (relSuccTerm k) (relBitLenTerm m)
        (inv.rename (liftRen Fin.succ)) (by rw [isRelSigma2b_rename]; rfl) hSuccEq
        (by rw [hLift]; exact .weakenL _ _ _ hStepSub)
  rw [hθsub] at hpind
  exact ⟨.cut [] [relLogCplsForm] (inv.subst (relSubstOne tA))
    (by rw [isRelSigma2b_subst]; exact isRelSigma2b_cplsInv _ _ _)
    hpind (cplsInv_finish tA (.var 0) (.var 0))⟩

end PNP.RelativizedS22AndT22Calculi
