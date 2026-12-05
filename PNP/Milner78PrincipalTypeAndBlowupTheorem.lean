/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Milner78AlgorithmWAndUnifyCore

/-!
# Damas–Milner Principal Type Theorem, Decidability, `2^{2^k}` Blowup, and STLC Sharpness

This module establishes the flagship theorems of Hindley–Milner type inference building on
`PNP.Milner78TypeSystemAndSubstCore` and `PNP.Milner78AlgorithmWAndUnifyCore`:

1. **Flagship Theorem 1 — Damas–Milner Principal Type Theorem & Decidability of ML Typability
   (`milner78_principal_type_and_decidability`):**
   - Every typable closed Core ML expression admits a principal type scheme `σ` (such that
     `[] ⊢ e : τ ↔ σ ⊑ τ`), computed directly by `algoW 0 [] e`, and unique up to generic-instance
     equivalence `SchemeEquiv` (α-renaming of bound generic variables).
   - Closed Hindley–Milner typability (`∃ τ, HMHasType [] e τ`) is decidable via `hmTypableClosed`,
     with a constructive `Decidable` instance (`instDecidableHMTypableClosed`).
2. **Flagship Theorem 2 — Doubly-Exponential Principal Type-Size Blowup
   (`milner78_let_polymorphism_doubly_exp_type_size`):**
   - Constructs the linear-size `O(k)` nested-`let` Core ML family `letBlowup k`
     (`let f₀ = λ x. (x, x) in let f₁ = λ x. f₀ (f₀ x) in ... in f_k`), proving:
     - Exact linear syntactic AST size `exprSize (letBlowup k) = 7 * k + 6`.
     - Typability and principal type computation via `algoW 0 [] (letBlowup k)`.
     - Universal doubly-exponential type-size lower bound: EVERY valid type `τ` of `letBlowup k`
       satisfies `∃ α, τ = α → iterPair k α`, hence `2 ^ (2 ^ k) ≤ monoSize τ` (Mairson 1990;
       Kfoury–Tiuryn–Urzyczyn 1990).
3. **Sharpness Contrast — STLC vs. `let`-Polymorphism (`hm_strictly_more_expressive_than_stlc`)
   and Kernel-Verified `rfl` Traces (`milner78_algoW_kernel_traces`):**
   - Defines monomorphic simply-typed λ-calculus (`STLCHasType`), proves every STLC-typable
     program embeds into Hindley–Milner (`stlc_embeds_in_hm`), proves `let id = λ x. x in
     (id true, id 0)` is typable in HM yet untypable in STLC, proves `(λ id. (id true, id 0))
     (λ x. x)` and `λ x. x x` are untypable even in HM, and verifies concrete `algoW` traces on
     `id`, `K`, `S`, `let id`, `λ id`, `λ x. x x`, and `letBlowup 0..2` purely by kernel `rfl`.
-/

namespace PNP.Milner78PrincipalTypeAndBlowupTheorem

open PNP.Milner78TypeSystemAndSubstCore
open PNP.Milner78AlgorithmWAndUnifyCore

/-! ## Section 1: Flagship Theorem 1 — Principal Type Schemes and Decidability -/

/-- Two type schemes are equivalent up to generic-variable renaming (`α`-equivalence of schemes)
when they have the exact same set of generic instances. -/
def SchemeEquiv (σ₁ σ₂ : TypeScheme) : Prop :=
  SchemeMoreGeneral σ₁ σ₂ ∧ SchemeMoreGeneral σ₂ σ₁

/-- Reflexivity of `SchemeEquiv`. -/
theorem schemeEquiv_refl (σ : TypeScheme) : SchemeEquiv σ σ :=
  ⟨schemeMoreGeneral_refl σ, schemeMoreGeneral_refl σ⟩

/-- Symmetry of `SchemeEquiv`. -/
theorem schemeEquiv_symm {σ₁ σ₂ : TypeScheme} (h : SchemeEquiv σ₁ σ₂) : SchemeEquiv σ₂ σ₁ :=
  ⟨h.2, h.1⟩

/-- Transitivity of `SchemeEquiv`. -/
theorem schemeEquiv_trans {σ₁ σ₂ σ₃ : TypeScheme}
    (h₁₂ : SchemeEquiv σ₁ σ₂) (h₂₃ : SchemeEquiv σ₂ σ₃) : SchemeEquiv σ₁ σ₃ :=
  ⟨schemeMoreGeneral_trans h₁₂.1 h₂₃.1, schemeMoreGeneral_trans h₂₃.2 h₁₂.2⟩

/-- `σ` is a principal type scheme of closed expression `e` when the valid closed types of `e`
are precisely the generic instances of `σ`. -/
def IsPrincipalSchemeClosed (e : Expr) (σ : TypeScheme) : Prop :=
  ∀ τ : MonoType, HMHasType [] e τ ↔ IsGenericInstance σ τ

/-- Principal type scheme computed by Algorithm `W` on a closed expression `e`. -/
def algoWPrincipalScheme (e : Expr) : Option TypeScheme :=
  (algoW 0 [] e).map (fun r => gen [] r.2.1)

/-- Computable Boolean decider for closed Hindley–Milner typability. -/
def hmTypableClosed (e : Expr) : Bool :=
  (algoW 0 [] e).isSome

/-- Computable Boolean decider for Hindley–Milner typability under a general environment `Γ`. -/
def hmTypableEnv (Γ : TypeEnv) (e : Expr) : Bool :=
  (algoW (listMax (ftvEnv Γ) + 1) Γ e).isSome

/-- In an environment with no free type variables (`ftvEnv Γ = []`), every substitution instance
`applySubst S τ` is a generic instance of `gen Γ τ`. -/
theorem isGenericInstance_gen_of_ftvEnv_nil {Γ : TypeEnv} (hΓ : ftvEnv Γ = [])
    (S : TSubst) (τ : MonoType) :
    IsGenericInstance (gen Γ τ) (applySubst S τ) := by
  let vs := genVars Γ τ
  let ts : ℕ → MonoType := fun i =>
    match vs[i]? with
    | some v => S v
    | none => .tVar 0
  refine ⟨ts, ?_⟩
  rw [gen, instBody_abstractVars_eq_applySubst]
  apply applySubst_eq_of_eq_on_ftv
  intro v hv
  have hv_mem : v ∈ vs := mem_genVars.mpr ⟨hv, by simp [hΓ]⟩
  rcases mem_iff_exists_listIdxOf.mp hv_mem with ⟨i, hi⟩
  have hget := (listIdxOf_eq_some hi).2.2
  change (match listIdxOf v vs with | some i => ts i | none => MonoType.tVar v) = S v
  simp only [hi, ts, hget]

/-- Any successful closed run `algoW 0 [] e = some (S, τ, n')` yields a principal type scheme
`gen [] τ` for `e`. -/
theorem algoW_yields_principal_scheme_closed {e : Expr} {S : TSubst} {τ : MonoType} {n' : ℕ}
    (hW : algoW 0 [] e = some (S, τ, n')) : IsPrincipalSchemeClosed e (gen [] τ) := by
  intro τ₀
  constructor
  · intro ht
    have hWF : WFEnv [] := fun _ hp => nomatch hp
    have hBd : BoundedEnv 0 [] := fun _ hv => by simp [ftvEnv] at hv
    have ht' : HMHasType (applyEnv idSubst []) e τ₀ := by simpa using ht
    rcases milner78_algoW_complete_principal hWF hBd ht' with ⟨S₁, τ₁, n₁, hW₁, R, _, hRτ⟩
    rw [hW] at hW₁
    simp only [Option.some.injEq, Prod.mk.injEq] at hW₁
    rcases hW₁ with ⟨_, rfl, _⟩
    rw [← hRτ]
    exact isGenericInstance_gen_of_ftvEnv_nil rfl R τ
  · intro hinst
    have ht : HMHasType [] e τ := by
      have hs := milner78_algoW_sound hW
      simpa [applyEnv] using hs
    exact hmHasType_of_gen_nil_instance ht hinst

/-- Uniqueness of principal type schemes up to `SchemeEquiv`. -/
theorem principal_scheme_closed_unique {e : Expr} {σ₁ σ₂ : TypeScheme}
    (h₁ : IsPrincipalSchemeClosed e σ₁) (h₂ : IsPrincipalSchemeClosed e σ₂) :
    SchemeEquiv σ₁ σ₂ :=
  ⟨fun τ h => (h₁ τ).mp ((h₂ τ).mpr h), fun τ h => (h₂ τ).mp ((h₁ τ).mpr h)⟩

/-- Exact correctness of `hmTypableClosed`: `e` is closed-typable in Hindley–Milner iff
`hmTypableClosed e = true`. -/
theorem hmTypableClosed_iff (e : Expr) :
    (∃ τ, HMHasType [] e τ) ↔ hmTypableClosed e = true := by
  constructor
  · rintro ⟨τ, ht⟩
    have hWF : WFEnv [] := fun _ hp => nomatch hp
    have hBd : BoundedEnv 0 [] := fun _ hv => by simp [ftvEnv] at hv
    have ht' : HMHasType (applyEnv idSubst []) e τ := by simpa using ht
    rcases milner78_algoW_complete_principal hWF hBd ht' with ⟨S, τ₁, n₁, hW, _⟩
    simp [hmTypableClosed, hW]
  · intro htrue
    simp only [hmTypableClosed, Option.isSome_iff_exists] at htrue
    rcases htrue with ⟨⟨S, τ, n'⟩, hW⟩
    have ht := milner78_algoW_sound hW
    exact ⟨τ, by simpa [applyEnv] using ht⟩

/-- Constructive `Decidable` instance for closed Hindley–Milner typability. -/
def instDecidableHMTypableClosed (e : Expr) : Decidable (∃ τ, HMHasType [] e τ) :=
  decidable_of_iff (hmTypableClosed e = true) (hmTypableClosed_iff e).symm

/-- Exact correctness of `hmTypableEnv` for any well-formed typing environment `Γ`. -/
theorem hmTypableEnv_iff {Γ : TypeEnv} (hWF : WFEnv Γ) (e : Expr) :
    (∃ S₀ τ₀, HMHasType (applyEnv S₀ Γ) e τ₀) ↔ hmTypableEnv Γ e = true := by
  have hBd : BoundedEnv (listMax (ftvEnv Γ) + 1) Γ := fun v hv =>
    Nat.lt_succ_of_le (le_listMax_of_mem hv)
  constructor
  · rintro ⟨S₀, τ₀, ht⟩
    rcases milner78_algoW_complete_principal hWF hBd ht with ⟨S, τ, n', hW, _⟩
    simp [hmTypableEnv, hW]
  · intro htrue
    simp only [hmTypableEnv, Option.isSome_iff_exists] at htrue
    rcases htrue with ⟨⟨S, τ, n'⟩, hW⟩
    exact ⟨S, τ, milner78_algoW_sound hW⟩

/-- **Flagship Theorem 1 (Damas–Milner Principal Type Theorem & Decidability of ML Typability):**
1. Closed Hindley–Milner typability is decidable via `hmTypableClosed`.
2. Every typable closed expression `e` admits a principal type scheme `σ` computed directly by
   `algoWPrincipalScheme e = some σ`, unique up to generic-instance equivalence `SchemeEquiv`.
3. Under any well-formed environment `Γ`, existential typability `∃ S₀ τ₀, applyEnv S₀ Γ ⊢ e : τ₀`
   is decided by `hmTypableEnv Γ e`. -/
theorem milner78_principal_type_and_decidability :
    (∀ e : Expr, (∃ τ, HMHasType [] e τ) ↔ hmTypableClosed e = true) ∧
    (∀ e : Expr, (∃ τ, HMHasType [] e τ) →
      ∃ σ : TypeScheme,
        algoWPrincipalScheme e = some σ ∧
        IsPrincipalSchemeClosed e σ ∧
        ∀ σ', IsPrincipalSchemeClosed e σ' → SchemeEquiv σ σ') ∧
    (∀ Γ : TypeEnv, WFEnv Γ → ∀ e : Expr,
      (∃ S₀ τ₀, HMHasType (applyEnv S₀ Γ) e τ₀) ↔ hmTypableEnv Γ e = true) := by
  refine ⟨hmTypableClosed_iff, ?_, fun Γ hWF e => hmTypableEnv_iff hWF e⟩
  intro e htyp
  have htrue := (hmTypableClosed_iff e).mp htyp
  simp only [hmTypableClosed, Option.isSome_iff_exists] at htrue
  rcases htrue with ⟨⟨S, τ, n'⟩, hW⟩
  have hprin := algoW_yields_principal_scheme_closed hW
  exact ⟨gen [] τ, by simp [algoWPrincipalScheme, hW], hprin,
    fun σ' hσ' => principal_scheme_closed_unique hprin hσ'⟩

/-! ## Section 2: Flagship Theorem 2 — Doubly-Exponential `2^{2^k}` Principal Type-Size Blowup -/

/-- Iterated self-pairing type constructor:
- `iterPair 0 τ = τ × τ` (`2 = 2^{2^0}` copies of `τ`),
- `iterPair (k + 1) τ = iterPair k (iterPair k τ)` (`2^{2^{k+1}}` copies of `τ`). -/
def iterPair : ℕ → MonoType → MonoType
  | 0, τ => .tProd τ τ
  | k + 1, τ => iterPair k (iterPair k τ)

/-- Exact leaf-count formula: `iterPair k τ` replicates the leaves of `τ` by `2 ^ (2 ^ k)`. -/
theorem monoLeaves_iterPair :
    ∀ (k : ℕ) (τ : MonoType), monoLeaves (iterPair k τ) = 2 ^ (2 ^ k) * monoLeaves τ
  | 0, τ => by
    simp only [iterPair, monoLeaves, Nat.pow_zero, Nat.pow_one]
    omega
  | k + 1, τ => by
    simp only [iterPair]
    rw [monoLeaves_iterPair k (iterPair k τ), monoLeaves_iterPair k τ, ← Nat.mul_assoc,
      ← Nat.pow_add]
    have hexp : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by rw [Nat.pow_succ]; omega
    rw [hexp]

/-- Every `iterPair k τ` has node size at least `2 ^ (2 ^ k)`. -/
theorem pow_two_pow_le_monoSize_iterPair (k : ℕ) (τ : MonoType) :
    2 ^ (2 ^ k) ≤ monoSize (iterPair k τ) := by
  have h1 : 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ k) * monoLeaves τ :=
    Nat.le_mul_of_pos_right _ (monoLeaves_pos τ)
  rw [← monoLeaves_iterPair k τ] at h1
  exact Nat.le_trans h1 (monoLeaves_le_monoSize _)

/-- Substitution commutes structurally with `iterPair k`. -/
theorem applySubst_iterPair (S : TSubst) :
    ∀ (k : ℕ) (τ : MonoType), applySubst S (iterPair k τ) = iterPair k (applySubst S τ)
  | 0, _ => rfl
  | k + 1, τ => by
    simp only [iterPair]
    rw [applySubst_iterPair S k (iterPair k τ), applySubst_iterPair S k τ]

/-- Inner chain of `r` nested `let`-bindings starting at index `i`:
`let f_{i+2} = λ x. f_{i+1} (f_{i+1} x) in ... in f_{i+r+1}`. -/
def letBlowupFrom (i : ℕ) : ℕ → Expr
  | 0 => .var (i + 1)
  | r + 1 =>
    .letIn (i + 2)
      (.lam 0 (.app (.var (i + 1)) (.app (.var (i + 1)) (.var 0))))
      (letBlowupFrom (i + 1) r)

/-- Linear-size `O(k)` nested-`let` Core ML expression family (Mairson 1990 / KTU 1990):
`let f₁ = λ x. (x, x) in let f₂ = λ x. f₁ (f₁ x) in ... in let f_{k+1} = λ x. f_k (f_k x) in f_{k+1}`. -/
def letBlowup (k : ℕ) : Expr :=
  .letIn 1 (.lam 0 (.pair (.var 0) (.var 0))) (letBlowupFrom 0 k)

/-- Exact AST size of `letBlowupFrom i r` is `7 * r + 1`. -/
theorem exprSize_letBlowupFrom : ∀ (i r : ℕ), exprSize (letBlowupFrom i r) = 7 * r + 1
  | _, 0 => rfl
  | i, r + 1 => by
    simp only [letBlowupFrom, exprSize, exprSize_letBlowupFrom (i + 1) r]
    omega

/-- Exact linear AST size of `letBlowup k` is `7 * k + 6`. -/
theorem exprSize_letBlowup (k : ℕ) : exprSize (letBlowup k) = 7 * k + 6 := by
  simp only [letBlowup, exprSize, exprSize_letBlowupFrom 0 k]
  omega

/-- Inductive typability of `letBlowupFrom i r` whenever `Γ` has no free type variables and
binds `i + 1` to a polymorphic scheme admitting every `.tArr α (iterPair i α)`. -/
theorem letBlowupFrom_hasType :
    ∀ (r i : ℕ) (Γ : TypeEnv) (σ : TypeScheme),
      ftvEnv Γ = [] →
      lookupEnv Γ (i + 1) = some σ →
      (∀ α : MonoType, IsGenericInstance σ (.tArr α (iterPair i α))) →
      HMHasType Γ (letBlowupFrom i r) (.tArr (.tVar 0) (iterPair (i + r) (.tVar 0)))
  | 0, i, Γ, σ, _, hlook, hinst => by
    simpa [letBlowupFrom] using HMHasType.var hlook (hinst (.tVar 0))
  | r + 1, i, Γ, σ, hΓnil, hlook, hinst => by
    simp only [letBlowupFrom]
    have hstep_ty :
        HMHasType Γ (.lam 0 (.app (.var (i + 1)) (.app (.var (i + 1)) (.var 0))))
          (.tArr (.tVar 0) (iterPair (i + 1) (.tVar 0))) := by
      apply HMHasType.lam
      have hne : (0 : VarName) ≠ i + 1 := Nat.zero_ne_add_one i
      have hlook' : lookupEnv ((0, monoToScheme (.tVar 0)) :: Γ) (i + 1) = some σ := by
        rw [lookupEnv_cons_ne hne]; exact hlook
      have hx : HMHasType ((0, monoToScheme (.tVar 0)) :: Γ) (.var 0) (.tVar 0) :=
        HMHasType.var (lookupEnv_cons_self 0 _ _) (isGenericInstance_monoToScheme_iff.mpr rfl)
      have hf1 : HMHasType ((0, monoToScheme (.tVar 0)) :: Γ) (.var (i + 1))
          (.tArr (.tVar 0) (iterPair i (.tVar 0))) :=
        HMHasType.var hlook' (hinst (.tVar 0))
      have hf2 : HMHasType ((0, monoToScheme (.tVar 0)) :: Γ) (.var (i + 1))
          (.tArr (iterPair i (.tVar 0)) (iterPair i (iterPair i (.tVar 0)))) :=
        HMHasType.var hlook' (hinst (iterPair i (.tVar 0)))
      exact HMHasType.app hf2 (HMHasType.app hf1 hx)
    apply HMHasType.letIn hstep_ty
    let σ' := gen Γ (.tArr (.tVar 0) (iterPair (i + 1) (.tVar 0)))
    have hΓ'nil : ftvEnv ((i + 2, σ') :: Γ) = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro v hv
      change v ∈ ftvScheme σ' ++ ftvEnv Γ at hv
      rw [List.mem_append] at hv
      rcases hv with hv₁ | hv₂
      · have h := ftvScheme_gen_subset Γ _ hv₁
        rw [hΓnil] at h; cases h
      · rw [hΓnil] at hv₂; cases hv₂
    have hinst' : ∀ α : MonoType, IsGenericInstance σ' (.tArr α (iterPair (i + 1) α)) := by
      intro α
      have h := isGenericInstance_gen_of_ftvEnv_nil hΓnil (singleSubst 0 α)
        (.tArr (.tVar 0) (iterPair (i + 1) (.tVar 0)))
      simpa [σ', applySubst, singleSubst, applySubst_iterPair] using h
    have hrec := letBlowupFrom_hasType r (i + 1) ((i + 2, σ') :: Γ) σ' hΓ'nil
      (lookupEnv_cons_self (i + 2) σ' Γ) hinst'
    have hidx : i + 1 + r = i + (r + 1) := by omega
    rw [hidx] at hrec
    exact hrec

/-- Every `letBlowup k` is closed-typable with monotype `α₀ → iterPair k α₀`. -/
theorem letBlowup_hasType (k : ℕ) :
    HMHasType [] (letBlowup k) (.tArr (.tVar 0) (iterPair k (.tVar 0))) := by
  simp only [letBlowup]
  have hbase : HMHasType [] (.lam 0 (.pair (.var 0) (.var 0)))
      (.tArr (.tVar 0) (iterPair 0 (.tVar 0))) := by
    apply HMHasType.lam
    have hx : HMHasType [(0, monoToScheme (.tVar 0))] (.var 0) (.tVar 0) :=
      HMHasType.var (lookupEnv_cons_self 0 _ _) (isGenericInstance_monoToScheme_iff.mpr rfl)
    exact HMHasType.pair hx hx
  apply HMHasType.letIn hbase
  let σ₀ := gen [] (.tArr (.tVar 0) (iterPair 0 (.tVar 0)))
  have hΓ₀nil : ftvEnv [(1, σ₀)] = [] := by
    rw [List.eq_nil_iff_forall_not_mem]
    intro v hv
    simp only [ftvEnv, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hv
    have h := ftvScheme_gen_subset [] _ hv
    simp [ftvEnv] at h
  have hinst₀ : ∀ α : MonoType, IsGenericInstance σ₀ (.tArr α (iterPair 0 α)) := by
    intro α
    have h := isGenericInstance_gen_of_ftvEnv_nil (Γ := []) rfl (singleSubst 0 α)
      (.tArr (.tVar 0) (iterPair 0 (.tVar 0)))
    simpa [σ₀, applySubst, singleSubst, applySubst_iterPair] using h
  simpa using letBlowupFrom_hasType k 0 [(1, σ₀)] σ₀ hΓ₀nil
    (lookupEnv_cons_self 1 σ₀ []) hinst₀

/-- Inversion invariant for `letBlowupFrom`: if every generic instance of `Γ (i + 1)` has the
form `α → iterPair i α`, then every valid typing of `letBlowupFrom i r` under `Γ` has the form
`α → iterPair (i + r) α`. -/
theorem letBlowupFrom_all_types_form :
    ∀ (r i : ℕ) (Γ : TypeEnv) (σ : TypeScheme) (τ : MonoType),
      lookupEnv Γ (i + 1) = some σ →
      (∀ τ', IsGenericInstance σ τ' → ∃ α, τ' = .tArr α (iterPair i α)) →
      HMHasType Γ (letBlowupFrom i r) τ →
      ∃ α, τ = .tArr α (iterPair (i + r) α)
  | 0, i, Γ, σ, τ, hlook, hform, ht => by
    simp only [letBlowupFrom] at ht
    cases ht with
    | var hl hi =>
      rw [hlook, Option.some.injEq] at hl
      subst hl
      simpa using hform τ hi
  | r + 1, i, Γ, σ, τ, hlook, hform, ht => by
    simp only [letBlowupFrom] at ht
    cases ht with
    | letIn h₁ h₂ =>
      -- Invert `h₁ : Γ ⊢ λ 0. f_{i+1} (f_{i+1} 0) : τ₁`.
      cases h₁ with
      | @lam _ _ _ α₀ γ₀ hbody =>
        cases hbody with
        | @app _ _ _ β₀ _ hf2 happ1 =>
          cases happ1 with
          | @app _ _ _ δ₀ _ hf1 hx =>
            have hne : (0 : VarName) ≠ i + 1 := Nat.zero_ne_add_one i
            have hlook' : lookupEnv ((0, monoToScheme α₀) :: Γ) (i + 1) = some σ := by
              rw [lookupEnv_cons_ne hne]; exact hlook
            cases hx with
            | var hlx hix =>
              simp only [lookupEnv_cons_self, Option.some.injEq] at hlx
              subst hlx
              have hδα : α₀ = δ₀ := isGenericInstance_monoToScheme_iff.mp hix
              subst hδα
              cases hf1 with
              | var hlf1 hif1 =>
                rw [hlook', Option.some.injEq] at hlf1
                subst hlf1
                rcases hform _ hif1 with ⟨α₁, hEq1⟩
                simp only [MonoType.tArr.injEq] at hEq1
                rcases hEq1 with ⟨hα₁, rfl⟩
                subst hα₁
                cases hf2 with
                | var hlf2 hif2 =>
                  rw [hlook', Option.some.injEq] at hlf2
                  subst hlf2
                  rcases hform _ hif2 with ⟨α₂, hEq2⟩
                  simp only [MonoType.tArr.injEq] at hEq2
                  rcases hEq2 with ⟨hα₂, rfl⟩
                  rw [← hα₂] at h₂
                  -- Now `τ₁ = .tArr α₀ (iterPair (i + 1) α₀)`.
                  -- Every generic instance of `gen Γ τ₁` preserves the `iterPair (i + 1)` shape.
                  have hform' : ∀ τ',
                      IsGenericInstance (gen Γ (.tArr α₀ (iterPair i (iterPair i α₀)))) τ' →
                      ∃ α, τ' = .tArr α (iterPair (i + 1) α) := by
                    intro τ' ⟨ts, hts⟩
                    rw [← hts, gen, instBody_abstractVars_eq_applySubst]
                    exact ⟨_, by simp only [applySubst, iterPair, applySubst_iterPair]; rfl⟩
                  have hrec := letBlowupFrom_all_types_form r (i + 1)
                    ((i + 2, gen Γ (.tArr α₀ (iterPair i (iterPair i α₀)))) :: Γ)
                    (gen Γ (.tArr α₀ (iterPair i (iterPair i α₀)))) τ
                    (lookupEnv_cons_self (i + 2) _ Γ) hform' h₂
                  have hidx : i + 1 + r = i + (r + 1) := by omega
                  rw [hidx] at hrec
                  exact hrec

/-- Every valid closed Hindley–Milner type of `letBlowup k` has the exact form
`α → iterPair k α` for some monotype `α`. -/
theorem letBlowup_all_types_form (k : ℕ) {τ : MonoType} (ht : HMHasType [] (letBlowup k) τ) :
    ∃ α : MonoType, τ = .tArr α (iterPair k α) := by
  simp only [letBlowup] at ht
  cases ht with
  | letIn h₁ h₂ =>
    cases h₁ with
    | @lam _ _ _ α₀ γ₀ hbody =>
      cases hbody with
      | pair hx₁ hx₂ =>
        cases hx₁ with
        | var hl₁ hi₁ =>
          simp only [lookupEnv_cons_self, Option.some.injEq] at hl₁
          subst hl₁
          have h1 := isGenericInstance_monoToScheme_iff.mp hi₁
          subst h1
          cases hx₂ with
          | var hl₂ hi₂ =>
            simp only [lookupEnv_cons_self, Option.some.injEq] at hl₂
            subst hl₂
            have h2 := isGenericInstance_monoToScheme_iff.mp hi₂
            subst h2
            have hform₀ : ∀ τ',
                IsGenericInstance (gen [] (.tArr α₀ (.tProd α₀ α₀))) τ' →
                ∃ α, τ' = .tArr α (iterPair 0 α) := by
              intro τ' ⟨ts, hts⟩
              rw [← hts, gen, instBody_abstractVars_eq_applySubst]
              exact ⟨applySubst _ α₀, rfl⟩
            simpa using letBlowupFrom_all_types_form k 0
              [(1, gen [] (.tArr α₀ (.tProd α₀ α₀)))]
              (gen [] (.tArr α₀ (.tProd α₀ α₀))) τ
              (lookupEnv_cons_self 1 _ []) hform₀ h₂

/-- **Flagship Theorem 2 (Doubly-Exponential Principal Type-Size Blowup — Mairson 1990 /
Kfoury–Tiuryn–Urzyczyn 1990 Sharpness):**
For every `k : ℕ`, the closed Core ML expression `letBlowup k` has:
1. **Linear syntactic AST size:** `exprSize (letBlowup k) = 7 * k + 6`.
2. **Principal type computed by Algorithm `W`:** `algoW 0 [] (letBlowup k) = some (S, τ, n')`
   where `gen [] τ` is the principal type scheme and `2 ^ (2 ^ k) ≤ monoSize τ`.
3. **Universal lower bound:** EVERY valid closed type `τ` of `letBlowup k` has
   `2 ^ (2 ^ k) ≤ monoSize τ`. -/
theorem milner78_let_polymorphism_doubly_exp_type_size (k : ℕ) :
    exprSize (letBlowup k) = 7 * k + 6 ∧
    (∃ S τ n',
      algoW 0 [] (letBlowup k) = some (S, τ, n') ∧
      IsPrincipalSchemeClosed (letBlowup k) (gen [] τ) ∧
      2 ^ (2 ^ k) ≤ monoSize τ) ∧
    (∀ τ : MonoType, HMHasType [] (letBlowup k) τ → 2 ^ (2 ^ k) ≤ monoSize τ) := by
  have hall : ∀ τ : MonoType, HMHasType [] (letBlowup k) τ → 2 ^ (2 ^ k) ≤ monoSize τ := by
    intro τ ht
    rcases letBlowup_all_types_form k ht with ⟨α, rfl⟩
    have h := pow_two_pow_le_monoSize_iterPair k α
    simp only [monoSize]
    omega
  have htyp : ∃ τ, HMHasType [] (letBlowup k) τ := ⟨_, letBlowup_hasType k⟩
  have htrue := (hmTypableClosed_iff (letBlowup k)).mp htyp
  simp only [hmTypableClosed, Option.isSome_iff_exists] at htrue
  rcases htrue with ⟨⟨S, τ, n'⟩, hW⟩
  have hsound : HMHasType [] (letBlowup k) τ := by
    have hs := milner78_algoW_sound hW
    simpa [applyEnv] using hs
  exact ⟨exprSize_letBlowup k,
    ⟨S, τ, n', hW, algoW_yields_principal_scheme_closed hW, hall τ hsound⟩,
    hall⟩

/-! ## Section 3: Sharpness Contrast (STLC vs. `let`-Polymorphism) & Kernel-Verified Traces -/

/-- Monomorphic typing environment for the simply-typed `λ`-calculus (`STLC`). -/
abbrev MonoEnv := List (VarName × MonoType)

/-- Looks up a term variable in a monomorphic `STLC` environment. -/
def lookupMonoEnv (Γ : MonoEnv) (x : VarName) : Option MonoType :=
  match Γ with
  | [] => none
  | (y, τ) :: rest => if y == x then some τ else lookupMonoEnv rest x

/-- Monomorphic simply-typed `λ`-calculus typing judgment (`STLCHasType`): variables receive a
single fixed monotype and `let`-bindings do not generalize. -/
inductive STLCHasType : MonoEnv → Expr → MonoType → Prop where
  | var {Γ : MonoEnv} {x : VarName} {τ : MonoType}
      (hlook : lookupMonoEnv Γ x = some τ) :
      STLCHasType Γ (.var x) τ
  | litBool {Γ : MonoEnv} (b : Bool) :
      STLCHasType Γ (.litBool b) (.tBase .bool)
  | litInt {Γ : MonoEnv} (n : Int) :
      STLCHasType Γ (.litInt n) (.tBase .int)
  | lam {Γ : MonoEnv} {x : VarName} {body : Expr} {τ₁ τ₂ : MonoType}
      (hbody : STLCHasType ((x, τ₁) :: Γ) body τ₂) :
      STLCHasType Γ (.lam x body) (.tArr τ₁ τ₂)
  | app {Γ : MonoEnv} {e₁ e₂ : Expr} {τ₁ τ₂ : MonoType}
      (hfun : STLCHasType Γ e₁ (.tArr τ₁ τ₂))
      (harg : STLCHasType Γ e₂ τ₁) :
      STLCHasType Γ (.app e₁ e₂) τ₂
  | letIn {Γ : MonoEnv} {x : VarName} {e₁ e₂ : Expr} {τ₁ τ₂ : MonoType}
      (h₁ : STLCHasType Γ e₁ τ₁)
      (h₂ : STLCHasType ((x, τ₁) :: Γ) e₂ τ₂) :
      STLCHasType Γ (.letIn x e₁ e₂) τ₂
  | pair {Γ : MonoEnv} {e₁ e₂ : Expr} {τ₁ τ₂ : MonoType}
      (h₁ : STLCHasType Γ e₁ τ₁)
      (h₂ : STLCHasType Γ e₂ τ₂) :
      STLCHasType Γ (.pair e₁ e₂) (.tProd τ₁ τ₂)
  | fst {Γ : MonoEnv} {e : Expr} {τ₁ τ₂ : MonoType}
      (h : STLCHasType Γ e (.tProd τ₁ τ₂)) :
      STLCHasType Γ (.fst e) τ₁
  | snd {Γ : MonoEnv} {e : Expr} {τ₁ τ₂ : MonoType}
      (h : STLCHasType Γ e (.tProd τ₁ τ₂)) :
      STLCHasType Γ (.snd e) τ₂

/-- Embeds a monomorphic `STLC` environment into a Hindley–Milner `TypeEnv`. -/
def embedMonoEnv (Γ : MonoEnv) : TypeEnv :=
  Γ.map (fun p => (p.1, monoToScheme p.2))

/-- `lookupEnv` on `embedMonoEnv Γ` mirrors `lookupMonoEnv Γ`. -/
theorem lookupEnv_embedMonoEnv (Γ : MonoEnv) (x : VarName) :
    lookupEnv (embedMonoEnv Γ) x = (lookupMonoEnv Γ x).map monoToScheme := by
  induction Γ with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨y, τ⟩
    simp only [embedMonoEnv, List.map_cons, lookupEnv, lookupMonoEnv]
    by_cases hyx : (y == x) = true
    · simp [hyx]
    · simp only [Bool.not_eq_true] at hyx
      simp only [hyx, Bool.false_eq_true, ↓reduceIte]
      exact ih

/-- Every `STLC` typing derivation embeds into Hindley–Milner typing. -/
theorem stlc_embeds_in_hm {Γ : MonoEnv} {e : Expr} {τ : MonoType}
    (h : STLCHasType Γ e τ) : HMHasType (embedMonoEnv Γ) e τ := by
  induction h with
  | @var Γ' x' τ' hlook =>
    have hlook' : lookupEnv (embedMonoEnv Γ') x' = some (monoToScheme τ') := by
      rw [lookupEnv_embedMonoEnv, hlook]; rfl
    exact HMHasType.var hlook' (isGenericInstance_monoToScheme_iff.mpr rfl)
  | litBool b => exact HMHasType.litBool b
  | litInt n => exact HMHasType.litInt n
  | lam _ ih => exact HMHasType.lam ih
  | app _ _ ih₁ ih₂ => exact HMHasType.app ih₁ ih₂
  | letIn _ _ ih₁ ih₂ =>
    rename_i Γ' x e₁ e₂ τ₁ τ₂ _ _
    apply HMHasType.letIn ih₁
    have hmore : SchemeMoreGeneral (gen (embedMonoEnv Γ') τ₁) (monoToScheme τ₁) := by
      intro τ' hinst
      rw [← isGenericInstance_monoToScheme_iff.mp hinst]
      exact isGenericInstance_gen_self (embedMonoEnv Γ') τ₁
    refine hmHasType_env_more_general ih₂
      (envMoreGeneral_cons ⟨fun _ _ hl => ⟨_, hl, schemeMoreGeneral_refl _⟩, fun _ hv => hv⟩
        hmore ?_)
    intro v hv
    exact Or.inr (ftvScheme_gen_subset (embedMonoEnv Γ') τ₁ hv)
  | pair _ _ ih₁ ih₂ => exact HMHasType.pair ih₁ ih₂
  | fst _ ih => exact HMHasType.fst ih
  | snd _ ih => exact HMHasType.snd ih

/-- Polymorphic `let`-bound identity reused at `bool` and `int`:
`let id = λ x. x in (id true, id 0)`. -/
def letIdPolyExpr : Expr :=
  .letIn 1 (.lam 0 (.var 0))
    (.pair (.app (.var 1) (.litBool true)) (.app (.var 1) (.litInt 0)))

/-- Monomorphic `λ`-bound identity reused at `bool` and `int`:
`(λ id. (id true, id 0)) (λ x. x)`. -/
def lamIdMonoExpr : Expr :=
  .app (.lam 1 (.pair (.app (.var 1) (.litBool true)) (.app (.var 1) (.litInt 0))))
    (.lam 0 (.var 0))

/-- Self-application `λ x. x x` (rejected by occurs-check in both STLC and HM). -/
def selfAppExpr : Expr :=
  .lam 0 (.app (.var 0) (.var 0))

/-- Polymorphic identity combinator `λ x. x`. -/
def idExpr : Expr := .lam 0 (.var 0)

/-- Constant combinator `K = λ x. λ y. x`. -/
def kCombExpr : Expr := .lam 0 (.lam 1 (.var 0))

/-- Substitution combinator `S = λ f. λ g. λ x. (f x) (g x)`. -/
def sCombExpr : Expr :=
  .lam 0 (.lam 1 (.lam 2 (.app (.app (.var 0) (.var 2)) (.app (.var 1) (.var 2)))))

/-- `letIdPolyExpr` is well-typed in Hindley–Milner with type `bool × int`. -/
theorem letIdPolyExpr_hm_typable :
    HMHasType [] letIdPolyExpr (.tProd (.tBase .bool) (.tBase .int)) := by
  have hW : (algoW 0 [] letIdPolyExpr).map (fun r => r.2.1) =
      some (.tProd (.tBase .bool) (.tBase .int)) := rfl
  cases h : algoW 0 [] letIdPolyExpr with
  | none => simp [h] at hW
  | some r =>
    rcases r with ⟨S, τ, n'⟩
    simp only [h, Option.map_some, Option.some.injEq] at hW
    subst hW
    have hs := milner78_algoW_sound h
    simpa [applyEnv] using hs

/-- `letIdPolyExpr` is untypable in monomorphic `STLC` (`let` does not generalize). -/
theorem letIdPolyExpr_not_stlc_typable : ¬ ∃ τ, STLCHasType [] letIdPolyExpr τ := by
  rintro ⟨τ, ht⟩
  cases ht with
  | letIn _ h₂ =>
    cases h₂ with
    | pair hp₁ hp₂ =>
      cases hp₁ with
      | app hf₁ ha₁ =>
        cases ha₁
        cases hf₁ with
        | var hl₁ =>
          simp only [lookupMonoEnv, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl₁
          cases hp₂ with
          | app hf₂ ha₂ =>
            cases ha₂
            cases hf₂ with
            | var hl₂ =>
              simp only [lookupMonoEnv, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hl₂
              rw [hl₁] at hl₂
              cases hl₂

/-- `lamIdMonoExpr` is untypable in Hindley–Milner (and hence in `STLC`), demonstrating that
`λ`-parameters remain monomorphic in Milner's type system. -/
theorem lamIdMonoExpr_not_hm_typable : ¬ ∃ τ, HMHasType [] lamIdMonoExpr τ := by
  rintro ⟨τ, ht⟩
  cases ht with
  | app hfun _ =>
    cases hfun with
    | lam hbody =>
      cases hbody with
      | pair hp₁ hp₂ =>
        cases hp₁ with
        | app hf₁ ha₁ =>
          cases ha₁
          cases hf₁ with
          | var hl₁ hi₁ =>
            simp only [lookupEnv_cons_self, Option.some.injEq] at hl₁
            subst hl₁
            have h1 := isGenericInstance_monoToScheme_iff.mp hi₁
            cases hp₂ with
            | app hf₂ ha₂ =>
              cases ha₂
              cases hf₂ with
              | var hl₂ hi₂ =>
                simp only [lookupEnv_cons_self, Option.some.injEq] at hl₂
                subst hl₂
                have h2 := isGenericInstance_monoToScheme_iff.mp hi₂
                rw [h1] at h2
                cases h2

/-- Self-application `λ x. x x` is untypable in Hindley–Milner because no finite monotype
satisfies `α = α → β` (the semantic counterpart of Robinson's occurs-check). -/
theorem selfAppExpr_not_hm_typable : ¬ ∃ τ, HMHasType [] selfAppExpr τ := by
  rintro ⟨τ, ht⟩
  cases ht with
  | lam hbody =>
    cases hbody with
    | app hf ha =>
      cases hf with
      | var hlf hif =>
        simp only [lookupEnv_cons_self, Option.some.injEq] at hlf
        subst hlf
        have h1 := isGenericInstance_monoToScheme_iff.mp hif
        cases ha with
        | var hla hia =>
          simp only [lookupEnv_cons_self, Option.some.injEq] at hla
          subst hla
          have h2 := isGenericInstance_monoToScheme_iff.mp hia
          rw [h2] at h1
          have hsz := congrArg monoSize h1
          simp only [monoSize] at hsz
          omega

/-- **Sharpness Contrast (`hm_strictly_more_expressive_than_stlc`):**
Hindley–Milner strictly extends monomorphic `STLC`: every `STLC`-typable closed expression is
`HM`-typable, `letIdPolyExpr` is `HM`-typable yet untypable in `STLC`, while `lamIdMonoExpr`
and `selfAppExpr` remain untypable in both systems. -/
theorem hm_strictly_more_expressive_than_stlc :
    (∀ e τ, STLCHasType [] e τ → HMHasType [] e τ) ∧
    HMHasType [] letIdPolyExpr (.tProd (.tBase .bool) (.tBase .int)) ∧
    (¬ ∃ τ, STLCHasType [] letIdPolyExpr τ) ∧
    (¬ ∃ τ, STLCHasType [] lamIdMonoExpr τ) ∧
    (¬ ∃ τ, HMHasType [] lamIdMonoExpr τ) ∧
    (¬ ∃ τ, HMHasType [] selfAppExpr τ) :=
  ⟨fun _ _ h => stlc_embeds_in_hm h,
    letIdPolyExpr_hm_typable,
    letIdPolyExpr_not_stlc_typable,
    fun ⟨τ, h⟩ => lamIdMonoExpr_not_hm_typable ⟨τ, stlc_embeds_in_hm h⟩,
    lamIdMonoExpr_not_hm_typable,
    selfAppExpr_not_hm_typable⟩

/-- Extracts the inferred monotype from `algoW 0 [] e`. -/
def inferClosedType (e : Expr) : Option MonoType :=
  (algoW 0 [] e).map (fun r => r.2.1)

/-- Kernel-verified `rfl` traces of Algorithm `W` on `id`, `K`, `S`, polymorphic `let id`,
monomorphic `λ id`, occurs-check rejection of `λ x. x x`, and doubly-exponential `letBlowup`
sizes for `k = 0, 1, 2`. -/
theorem milner78_algoW_kernel_traces :
    inferClosedType idExpr = some (.tArr (.tVar 0) (.tVar 0)) ∧
    inferClosedType kCombExpr = some (.tArr (.tVar 0) (.tArr (.tVar 1) (.tVar 0))) ∧
    inferClosedType sCombExpr =
      some (.tArr (.tArr (.tVar 2) (.tArr (.tVar 4) (.tVar 5)))
        (.tArr (.tArr (.tVar 2) (.tVar 4)) (.tArr (.tVar 2) (.tVar 5)))) ∧
    inferClosedType letIdPolyExpr = some (.tProd (.tBase .bool) (.tBase .int)) ∧
    inferClosedType lamIdMonoExpr = none ∧
    inferClosedType selfAppExpr = none ∧
    (inferClosedType (letBlowup 0)).map monoSize = some 5 ∧
    (inferClosedType (letBlowup 1)).map monoSize = some 9 ∧
    (inferClosedType (letBlowup 2)).map monoSize = some 33 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end PNP.Milner78PrincipalTypeAndBlowupTheorem
