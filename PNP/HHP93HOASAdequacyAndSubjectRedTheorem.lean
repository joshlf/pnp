/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HHP93CanonicalFormsAndDecideCore

/-!
# Higher-Order Abstract Syntax (`HOAS`) Adequacy & Canonical-Form Sharpness
(`PNP.HHP93HOASAdequacyAndSubjectRedTheorem`)

This module mechanizes **Flagship Theorem 3** of Harper, Honsell, and Plotkin (1993,
*A framework for defining logics*, *Journal of the ACM* **40**(1):143–184,
`doi:10.1145/138027.138060`): the bijective, compositional **Adequacy of Higher-Order
Abstract Syntax (`HOAS`)** encodings in Canonical `LF`, together with the **Sharpness
Theorem** showing that raw non-canonical `λΠ` breaks bijectivity by admitting infinitely
many distinct `β`-equivalent proof terms for the same object derivation.

## Main Components

1. **Encoding 1 — Implicational Natural Deduction (`IPC_→`) in Canonical `LF`:**
   - Concrete Canonical `LF` signature `sigIPC` declaring `o : Type`, `nd : o → Type`,
     `imp : o → o → o`, `impI : ΠA B : o. (nd A → nd B) → nd (imp A B)`,
     `impE : ΠA B : o. nd (imp A B) → nd A → nd B`, and atomic propositions `prop n : o`.
   - Object-level formulas `IpcForm` and natural-deduction derivations `ND Γ φ` with
     capture-avoiding proof substitution (`ndSubst`).
   - Explicit compositional bijections `encForm`/`decForm` and `encDeriv`/`decDeriv`,
     proved sound and mutually inverse (**Formula Adequacy `hhp93_ipc_formula_adequacy`**
     and **Proof Adequacy `hhp93_ipc_proof_adequacy`**), with object-level proof
     substitution implemented directly by `LF` hereditary substitution (`encDeriv_ndSubst`).
2. **Encoding 2 — Untyped `λ`-Calculus `HOAS` Encoding in Canonical `LF`:**
   - Concrete Canonical `LF` signature `sigLam` declaring `exp : Type`,
     `lam : (exp → exp) → exp`, and `app : exp → exp → exp`.
   - Open de Bruijn `λ`-terms `LamTerm n` in `n` free variables, explicit bijection
     `encLam`/`decLam` with canonical `LF` terms of type `exp` in context
     `x₁ : exp, ..., xₙ : exp` (**`hhp93_lam_adequacy`**), commuting with capture-avoiding
     substitution via `LF` hereditary substitution (`encLam_subst0`).
3. **Sharpness — Necessity of Canonical Forms (`hhp93_noncanonical_breaks_bijection`):**
   - Full raw `λΠ` signature `sigIPCRaw` proved valid (`validSig_sigIPCRaw`).
   - An infinite family `rawRedexProof k` of pairwise distinct well-typed `λΠ` terms of type
     `nd (imp p₀ p₀)` (including the `β`-redex `(λy. y) (impI p₀ p₀ (λx. x))` vs. its
     canonical normal form `impI p₀ p₀ (λx. x)`), all `β`-reducing to the same normal form,
     proving why canonical (`β`-normal, `η`-long) forms are essential for 1-to-1 `HOAS`
     adequacy.
4. **Kernel-Verified `rfl` / `decide` Witnesses:**
   - Executable `checkCanObj` certifications of `IPC_→` encodings of `I : p₀ → p₀`,
     `K : p₀ → p₁ → p₀`, and Hilbert `S : (p₀ → p₁ → p₂) → (p₀ → p₁) → p₀ → p₂`, rejection
     of an unprovable claim `p₀ → p₁`, and `HOAS` `λ`-calculus witnesses.

## Prior Art Credit

`HOAS` adequacy for natural deduction and the untyped `λ`-calculus in `LF` was introduced by
Harper, Honsell, and Plotkin (1987, 1993) and formulated cleanly via canonical forms and
hereditary substitution by Watkins, Cervesato, Pfenning, and Walker (2002) and Harper and
Licata (2007), realized in Twelf and Beluga, with prior mechanizations in Coq, Agda,
Abella, and Lean.
-/

namespace PNP.HHP93HOASAdequacyAndSubjectRedTheorem

open PNP.HHP93DependentLambdaPiCore
open PNP.HHP93CanonicalFormsAndDecideCore

/-! ### 1. Canonical `LF` Signature `Σ_IPC` for Implicational Natural Deduction (`IPC_→`) -/

/-- Canonical `LF` base type `o` classifying `IPC_→` formulas. -/
def oFam : CanFam := .base (.constF 0)

/-- Canonical `LF` dependent type family `nd t` classifying natural-deduction proofs of `t`. -/
def ndFam (t : CanObj) : CanFam := .base (.appF (.constF 1) t)

/-- Canonical `LF` object constructor `imp t₁ t₂`. -/
def impObj (t₁ t₂ : CanObj) : CanObj :=
  .atom (.app (.app (.constO 0) t₁) t₂)

/-- Canonical type of `imp : o → o → o`. -/
def tyImp : CanFam := .piF oFam (.piF oFam oFam)

/-- Canonical type of `impI : ΠA B : o. (nd A → nd B) → nd (imp A B)`. -/
def tyImpI : CanFam :=
  .piF oFam
    (.piF oFam
      (.piF (.piF (ndFam (.atom (.var 1))) (ndFam (.atom (.var 1))))
        (ndFam (impObj (.atom (.var 2)) (.atom (.var 1))))))

/-- Canonical type of `impE : ΠA B : o. nd (imp A B) → nd A → nd B`. -/
def tyImpE : CanFam :=
  .piF oFam
    (.piF oFam
      (.piF (ndFam (impObj (.atom (.var 1)) (.atom (.var 0))))
        (.piF (ndFam (.atom (.var 2)))
          (ndFam (.atom (.var 2))))))

/-- Concrete Canonical `LF` signature `Σ_IPC` for implicational natural deduction `IPC_→`:
- Family constants: `0 ↦ o : Type`, `1 ↦ nd : o → Type`.
- Object constants: `0 ↦ imp`, `1 ↦ impI`, `2 ↦ impE`, `3 + n ↦ p_n : o`. -/
def sigIPC : CanSig where
  famKind
    | 0 => some .type
    | 1 => some (.piK oFam .type)
    | _ => none
  objType
    | 0 => some tyImp
    | 1 => some tyImpI
    | 2 => some tyImpE
    | _ + 3 => some oFam

/-- Every declared constant in `sigIPC` passes the verified Canonical `LF` kind/type checker
in the empty context. -/
theorem sigIPC_valid :
    checkCanKind sigIPC [] .type = true ∧
    checkCanKind sigIPC [] (.piK oFam .type) = true ∧
    checkCanFam sigIPC [] tyImp = true ∧
    checkCanFam sigIPC [] tyImpI = true ∧
    checkCanFam sigIPC [] tyImpE = true ∧
    checkCanFam sigIPC [] oFam = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 2. Object Language `IPC_→`: Formulas, Natural Deduction, and Substitution -/

/-- Object-level formulas of implicational propositional logic `IPC_→`. -/
inductive IpcForm : Type where
  -- Atomic proposition `p_n`.
  | atom (n : Nat) : IpcForm
  -- Implication `φ → ψ`.
  | imp (φ ψ : IpcForm) : IpcForm
  deriving DecidableEq, Repr

/-- Object-level natural-deduction derivations `ND Γ φ` for `IPC_→`, indexed by a de Bruijn
list of assumption formulas `Γ`. -/
inductive ND : List IpcForm → IpcForm → Type where
  -- Hypothesis rule: use assumption `k` from context `Γ`.
  | hyp {Γ : List IpcForm} {φ : IpcForm} (k : Nat) (hk : Γ[k]? = some φ) : ND Γ φ
  -- Implication introduction: discharge assumption `φ` to prove `φ → ψ`.
  | impI {Γ : List IpcForm} {φ ψ : IpcForm} (d : ND (φ :: Γ) ψ) : ND Γ (.imp φ ψ)
  -- Implication elimination (modus ponens).
  | impE {Γ : List IpcForm} {φ ψ : IpcForm}
      (d₁ : ND Γ (.imp φ ψ)) (d₂ : ND Γ φ) : ND Γ ψ

/-- Context renaming for object-level `IPC_→` natural-deduction derivations. -/
def ndRename {Γ Δ : List IpcForm} (ρ : Nat → Nat)
    (hρ : ∀ k φ, Γ[k]? = some φ → Δ[ρ k]? = some φ) :
    {φ : IpcForm} → ND Γ φ → ND Δ φ
  | _, .hyp k hk => .hyp (ρ k) (hρ k _ hk)
  | _, .impI d =>
      .impI (ndRename (liftRen ρ) (fun k χ hk => by
        cases k with
        | zero => exact hk
        | succ j => exact hρ j χ hk) d)
  | _, .impE d₁ d₂ => .impE (ndRename ρ hρ d₁) (ndRename ρ hρ d₂)

/-- Single-hypothesis weakening on `IPC_→` derivations (`Γ ⊢ φ` to `χ :: Γ ⊢ φ`). -/
def ndShift {Γ : List IpcForm} {χ φ : IpcForm} (d : ND Γ φ) : ND (χ :: Γ) φ :=
  ndRename Nat.succ (fun _ _ h => h) d

/-- Insert a formula `ψ` at position `k` of a context list `Γ` (used to state substitution
at arbitrary binder depth `k`). -/
def insertCtx : Nat → IpcForm → List IpcForm → List IpcForm
  | 0, ψ, Γ => ψ :: Γ
  | _ + 1, ψ, [] => [ψ]
  | k + 1, ψ, χ :: Γ => χ :: insertCtx k ψ Γ

/-- Lookup at an index `< k` inside `insertCtx k ψ Γ` reads directly from `Γ`. -/
theorem insertCtx_getElem?_lt {k j : Nat} {ψ : IpcForm} {Γ : List IpcForm}
    (hlt : j < k) (hle : k ≤ Γ.length) :
    (insertCtx k ψ Γ)[j]? = Γ[j]? := by
  induction k generalizing j Γ with
  | zero => exact absurd hlt (Nat.not_lt_zero _)
  | succ k ih =>
      cases Γ with
      | nil => simp at hle
      | cons χ Γ =>
          cases j with
          | zero => rfl
          | succ j =>
              simp only [insertCtx, List.getElem?_cons_succ]
              exact ih (Nat.lt_of_succ_lt_succ hlt) (Nat.le_of_succ_le_succ hle)

/-- Lookup at index `k` inside `insertCtx k ψ Γ` returns `some ψ`. -/
theorem insertCtx_getElem?_eq {k : Nat} {ψ : IpcForm} {Γ : List IpcForm}
    (hle : k ≤ Γ.length) :
    (insertCtx k ψ Γ)[k]? = some ψ := by
  induction k generalizing Γ with
  | zero => rfl
  | succ k ih =>
      cases Γ with
      | nil => simp at hle
      | cons χ Γ =>
          simp only [insertCtx, List.getElem?_cons_succ]
          exact ih (Nat.le_of_succ_le_succ hle)

/-- Lookup at an index `> k` inside `insertCtx k ψ Γ` shifts down by `1` in `Γ`. -/
theorem insertCtx_getElem?_gt {k j : Nat} {ψ : IpcForm} {Γ : List IpcForm}
    (hgt : k < j) (hle : k ≤ Γ.length) :
    (insertCtx k ψ Γ)[j]? = Γ[j - 1]? := by
  induction k generalizing j Γ with
  | zero =>
      cases j with
      | zero => exact absurd hgt (Nat.lt_irrefl _)
      | succ j => rfl
  | succ k ih =>
      cases Γ with
      | nil => simp at hle
      | cons χ Γ =>
          cases j with
          | zero => exact absurd hgt (Nat.not_lt_zero _)
          | succ j =>
              have hlt' : k < j := Nat.lt_of_succ_lt_succ hgt
              have hjpos : 1 ≤ j := by omega
              simp only [insertCtx, List.getElem?_cons_succ]
              rw [ih hlt' (Nat.le_of_succ_le_succ hle)]
              have hsub : j + 1 - 1 = (j - 1) + 1 := by omega
              rw [hsub, List.getElem?_cons_succ]

/-- Structurally recursive helper for `ndSubstAt`, keeping the derivation's context index
free so Lean infers direct structural recursion on `d`. -/
def ndSubstAtAux {Δ : List IpcForm} {φ : IpcForm} :
    ND Δ φ → ∀ {Γ : List IpcForm} {ψ : IpcForm} (k : Nat),
      k ≤ Γ.length → Δ = insertCtx k ψ Γ → ND Γ ψ → ND Γ φ
  | .hyp j hj, Γ, ψ, k, hle, hΔ, e =>
      if hlt : j < k then
        .hyp j (by rw [hΔ, insertCtx_getElem?_lt hlt hle] at hj; exact hj)
      else if heq : j = k then
        by
          subst heq
          rw [hΔ, insertCtx_getElem?_eq hle] at hj
          injection hj with hφ
          subst hφ
          exact e
      else
        .hyp (j - 1) (by
          have hgt : k < j := by omega
          rw [hΔ, insertCtx_getElem?_gt hgt hle] at hj
          exact hj)
  | .impI d, _, _, k, hle, hΔ, e =>
      .impI (ndSubstAtAux d (k + 1) (by simpa [List.length_cons] using Nat.succ_le_succ hle)
        (by rw [hΔ]; rfl) (ndShift e))
  | .impE d₁ d₂, _, _, k, hle, hΔ, e =>
      .impE (ndSubstAtAux d₁ k hle hΔ e) (ndSubstAtAux d₂ k hle hΔ e)

/-- Simultaneous object-level substitution of an `IPC_→` derivation `e : ND Γ ψ` into
assumption `k` of a derivation `d : ND (insertCtx k ψ Γ) φ`. -/
def ndSubstAt {Γ : List IpcForm} {ψ : IpcForm} (k : Nat) (hle : k ≤ Γ.length)
    (e : ND Γ ψ) {φ : IpcForm} (d : ND (insertCtx k ψ Γ) φ) : ND Γ φ :=
  ndSubstAtAux d k hle rfl e

/-- Object-level proof substitution (cut): substituting `e : ND Γ ψ` for hypothesis `0` in
`d : ND (ψ :: Γ) φ` yields `ND Γ φ`. -/
def ndSubst {Γ : List IpcForm} {ψ φ : IpcForm} (d : ND (ψ :: Γ) φ) (e : ND Γ ψ) : ND Γ φ :=
  ndSubstAt 0 (Nat.zero_le _) e d

/-! ### 3. `IPC_→` Formula and Derivation `HOAS` Encodings -/

/-- Encode an object-level `IPC_→` formula as a Canonical `LF` object of type `o`. -/
def encForm : IpcForm → CanObj
  | .atom n => .atom (.constO (n + 3))
  | .imp φ ψ => impObj (encForm φ) (encForm ψ)

/-- Encode an object-level context `Γ : List IpcForm` as the Canonical `LF` context
`nd ⌈ψ₀⌉, ..., nd ⌈ψ_{m-1}⌉`. -/
def encCtx (Γ : List IpcForm) : CanCtx :=
  Γ.map (fun φ => ndFam (encForm φ))

/-- Encode an object-level `IPC_→` natural-deduction derivation as a Canonical `LF` object of
type `nd ⌈φ⌉`. -/
def encDeriv : {Γ : List IpcForm} → {φ : IpcForm} → ND Γ φ → CanObj
  | _, _, .hyp k _ => .atom (.var k)
  | _, _, .impI (φ := φ) (ψ := ψ) d =>
      .atom (.app (.app (.app (.constO 1) (encForm φ)) (encForm ψ)) (.lam (encDeriv d)))
  | _, _, .impE (φ := φ) (ψ := ψ) d₁ d₂ =>
      .atom (.app (.app (.app (.app (.constO 2) (encForm φ)) (encForm ψ))
        (encDeriv d₁)) (encDeriv d₂))

/-- Decode a Canonical `LF` object of type `o` back to an `IPC_→` formula. -/
def decForm : CanObj → Option IpcForm
  | .atom (.constO (n + 3)) => some (.atom n)
  | .atom (.app (.app (.constO 0) M₁) M₂) =>
      match decForm M₁, decForm M₂ with
      | some φ, some ψ => some (.imp φ ψ)
      | _, _ => none
  | _ => none

/-- Every encoded `IPC_→` formula is closed (`0`-scoped). -/
theorem scoped_encForm : ∀ φ : IpcForm, ScopedCanObj 0 (encForm φ)
  | .atom _ => trivial
  | .imp φ ψ => ⟨⟨trivial, scoped_encForm φ⟩, scoped_encForm ψ⟩

mutual
  /-- Monotonicity of `ScopedCanObj` in the binder depth. -/
  theorem scopedCanObj_mono {m n : Nat} (h : m ≤ n) :
      ∀ {M : CanObj}, ScopedCanObj m M → ScopedCanObj n M
    | .lam _, hb => scopedCanObj_mono (Nat.succ_le_succ h) hb
    | .atom _, hr => scopedAtomObj_mono h hr

  /-- Monotonicity of `ScopedAtomObj` in the binder depth. -/
  theorem scopedAtomObj_mono {m n : Nat} (h : m ≤ n) :
      ∀ {R : AtomObj}, ScopedAtomObj m R → ScopedAtomObj n R
    | .var _, hk => Nat.lt_of_lt_of_le hk h
    | .constO _, _ => trivial
    | .app _ _, ⟨hfn, harg⟩ => ⟨scopedAtomObj_mono h hfn, scopedCanObj_mono h harg⟩
end

/-- Encoded `IPC_→` formulas are invariant under every renaming. -/
theorem renCanObj_encForm (ρ : Ren) (φ : IpcForm) : renCanObj ρ (encForm φ) = encForm φ :=
  renCanObj_of_scoped_zero (scoped_encForm φ) ρ

/-- Encoded `IPC_→` formulas are invariant under every hereditary substitution. -/
theorem hsubstCan_encForm (α : SimpleTy) (N₀ : CanObj) (k : Nat) (φ : IpcForm) :
    hsubstCan α N₀ k (encForm φ) = some (encForm φ) :=
  hsubstCan_of_scoped (scopedCanObj_mono (Nat.zero_le k) (scoped_encForm φ))

/-- `ndFam (encForm φ)` is invariant under every renaming. -/
theorem renCanFam_nd_encForm (ρ : Ren) (φ : IpcForm) :
    renCanFam ρ (ndFam (encForm φ)) = ndFam (encForm φ) := by
  simp only [ndFam, renCanFam, renAtomFam, renCanObj_encForm]

/-- Context lookup in `encCtx Γ` corresponds directly to list lookup in `Γ`. -/
theorem canCtxLookup_encCtx (Γ : List IpcForm) (k : Nat) :
    canCtxLookup (encCtx Γ) k = (Γ[k]?).map (fun φ => ndFam (encForm φ)) := by
  induction Γ generalizing k with
  | nil => rfl
  | cons χ Γ ih =>
      cases k with
      | zero =>
          simp only [encCtx, List.map_cons, canCtxLookup, List.getElem?_cons_zero,
            Option.map_some]
          exact congrArg some (renCanFam_nd_encForm Nat.succ χ)
      | succ j =>
          simp only [encCtx, List.map_cons, canCtxLookup, List.getElem?_cons_succ]
          change Option.map shiftCanFam (canCtxLookup (encCtx Γ) j) = _
          rw [ih j]
          cases h : Γ[j]? with
          | none => rfl
          | some φ =>
              simp only [Option.map_some]
              exact congrArg some (renCanFam_nd_encForm Nat.succ φ)

/-- Left inverse for `IPC_→` formula encoding: `decForm (encForm φ) = some φ`. -/
theorem decForm_encForm : ∀ φ : IpcForm, decForm (encForm φ) = some φ
  | .atom _ => rfl
  | .imp φ ψ => by
      simp only [encForm, impObj, decForm, decForm_encForm φ, decForm_encForm ψ]

/-- Injectivity of `IPC_→` formula encoding. -/
theorem encForm_injective {φ ψ : IpcForm} (h : encForm φ = encForm ψ) : φ = ψ := by
  have h1 := congrArg decForm h
  rw [decForm_encForm, decForm_encForm] at h1
  injection h1

/-- Hereditary substitution computation for the first argument of `impI`. -/
theorem hsubst_tyImpI_1 (φ : IpcForm) :
    hsubstCanFam .base (encForm φ) 0
      (.piF oFam
        (.piF (.piF (ndFam (.atom (.var 1))) (ndFam (.atom (.var 1))))
          (ndFam (impObj (.atom (.var 2)) (.atom (.var 1)))))) =
    some (.piF oFam
      (.piF (.piF (ndFam (encForm φ)) (ndFam (.atom (.var 1))))
        (ndFam (impObj (encForm φ) (.atom (.var 1)))))) := by
  simp only [hsubstCanFam, hsubstAtomFam, oFam, ndFam, impObj, hsubstCan, hsubstAtom,
    Option.map_some, renCanObj_encForm]
  rfl

/-- Hereditary substitution computation for the second argument of `impI`. -/
theorem hsubst_tyImpI_2 (φ ψ : IpcForm) :
    hsubstCanFam .base (encForm ψ) 0
      (.piF (.piF (ndFam (encForm φ)) (ndFam (.atom (.var 1))))
        (ndFam (impObj (encForm φ) (.atom (.var 1))))) =
    some (.piF (.piF (ndFam (encForm φ)) (ndFam (encForm ψ)))
      (ndFam (impObj (encForm φ) (encForm ψ)))) := by
  simp only [hsubstCanFam, hsubstAtomFam, ndFam, impObj, hsubstCan, hsubstAtom,
    hsubstCan_encForm, Option.map_some, renCanObj_encForm]
  rfl

/-- Hereditary substitution computation for the third argument of `impI`. -/
theorem hsubst_tyImpI_3 (φ ψ : IpcForm) (N : CanObj) :
    hsubstCanFam (.arr .base .base) N 0 (ndFam (impObj (encForm φ) (encForm ψ))) =
    some (ndFam (impObj (encForm φ) (encForm ψ))) := by
  simp only [hsubstCanFam, hsubstAtomFam, ndFam, impObj, hsubstCan, hsubstAtom,
    hsubstCan_encForm, Option.map_some]

/-- Hereditary substitution computation for the first argument of `impE`. -/
theorem hsubst_tyImpE_1 (φ : IpcForm) :
    hsubstCanFam .base (encForm φ) 0
      (.piF oFam
        (.piF (ndFam (impObj (.atom (.var 1)) (.atom (.var 0))))
          (.piF (ndFam (.atom (.var 2)))
            (ndFam (.atom (.var 2)))))) =
    some (.piF oFam
      (.piF (ndFam (impObj (encForm φ) (.atom (.var 0))))
        (.piF (ndFam (encForm φ))
          (ndFam (.atom (.var 2)))))) := by
  simp only [hsubstCanFam, hsubstAtomFam, oFam, ndFam, impObj, hsubstCan, hsubstAtom,
    Option.map_some, renCanObj_encForm]
  rfl

/-- Hereditary substitution computation for the second argument of `impE`. -/
theorem hsubst_tyImpE_2 (φ ψ : IpcForm) :
    hsubstCanFam .base (encForm ψ) 0
      (.piF (ndFam (impObj (encForm φ) (.atom (.var 0))))
        (.piF (ndFam (encForm φ))
          (ndFam (.atom (.var 2))))) =
    some (.piF (ndFam (impObj (encForm φ) (encForm ψ)))
      (.piF (ndFam (encForm φ))
        (ndFam (encForm ψ)))) := by
  simp only [hsubstCanFam, hsubstAtomFam, ndFam, impObj, hsubstCan, hsubstAtom,
    hsubstCan_encForm, Option.map_some, renCanObj_encForm]
  rfl

/-- Hereditary substitution computation for the third argument of `impE`. -/
theorem hsubst_tyImpE_3 (φ ψ : IpcForm) (N : CanObj) :
    hsubstCanFam .base N 0 (.piF (ndFam (encForm φ)) (ndFam (encForm ψ))) =
    some (.piF (ndFam (encForm φ)) (ndFam (encForm ψ))) := by
  simp only [hsubstCanFam, hsubstAtomFam, ndFam, hsubstCan_encForm, Option.map_some]

/-- Hereditary substitution computation for the fourth argument of `impE`. -/
theorem hsubst_tyImpE_4 (ψ : IpcForm) (N : CanObj) :
    hsubstCanFam .base N 0 (ndFam (encForm ψ)) = some (ndFam (encForm ψ)) := by
  simp only [hsubstCanFam, hsubstAtomFam, ndFam, hsubstCan_encForm, Option.map_some]

/-- **Soundness of `IPC_→` formula encoding:** every `IpcForm` encodes to a well-typed
canonical `LF` object of type `o`. -/
theorem encForm_check (Γ : List IpcForm) :
    ∀ φ : IpcForm, CanCheck sigIPC (encCtx Γ) (encForm φ) oFam
  | .atom n => .atom (.constO rfl)
  | .imp φ ψ => by
      have h0 : CanSynth sigIPC (encCtx Γ) (.constO 0) tyImp := .constO rfl
      have h1 : CanSynth sigIPC (encCtx Γ) (.app (.constO 0) (encForm φ)) (.piF oFam oFam) :=
        .app h0 (encForm_check Γ φ) rfl
      have h2 : CanSynth sigIPC (encCtx Γ) (.app (.app (.constO 0) (encForm φ)) (encForm ψ)) oFam :=
        .app h1 (encForm_check Γ ψ) rfl
      exact .atom h2

/-- **Soundness of `IPC_→` proof encoding:** every object-level natural-deduction proof
`d : ND Γ φ` encodes to a well-typed canonical `LF` object of type `nd ⌈φ⌉`. -/
theorem encDeriv_check :
    ∀ {Γ : List IpcForm} {φ : IpcForm} (d : ND Γ φ),
      CanCheck sigIPC (encCtx Γ) (encDeriv d) (ndFam (encForm φ))
  | Γ, φ, .hyp k hk => by
      apply CanCheck.atom
      apply CanSynth.var
      rw [canCtxLookup_encCtx, hk]
      rfl
  | Γ, _, .impI (φ := φ) (ψ := ψ) d => by
      have h0 : CanSynth sigIPC (encCtx Γ) (.constO 1) tyImpI := .constO rfl
      have h1 := CanSynth.app h0 (encForm_check Γ φ) (hsubst_tyImpI_1 φ)
      have h2 := CanSynth.app h1 (encForm_check Γ ψ) (hsubst_tyImpI_2 φ ψ)
      have hd : CanCheck sigIPC (ndFam (encForm φ) :: encCtx Γ) (encDeriv d) (ndFam (encForm ψ)) :=
        encDeriv_check d
      have h3 := CanSynth.app h2 (.lam hd) (hsubst_tyImpI_3 φ ψ (.lam (encDeriv d)))
      exact .atom h3
  | Γ, _, .impE (φ := φ) (ψ := ψ) d₁ d₂ => by
      have h0 : CanSynth sigIPC (encCtx Γ) (.constO 2) tyImpE := .constO rfl
      have h1 := CanSynth.app h0 (encForm_check Γ φ) (hsubst_tyImpE_1 φ)
      have h2 := CanSynth.app h1 (encForm_check Γ ψ) (hsubst_tyImpE_2 φ ψ)
      have h3 := CanSynth.app h2 (encDeriv_check d₁) (hsubst_tyImpE_3 φ ψ (encDeriv d₁))
      have h4 := CanSynth.app h3 (encDeriv_check d₂) (hsubst_tyImpE_4 ψ (encDeriv d₂))
      exact .atom h4

/-! ### 4. Complete Canonical Inversion & Bijective Adequacy for `IPC_→` -/

/-- Exact syntactic classification of every atomic `LF` object synthesizable in `sigIPC`
under an encoded hypothesis context `encCtx Γ`. -/
inductive IpcSynthShape (Γ : List IpcForm) : AtomObj → CanFam → Type where
  -- Complete formula `encForm φ : o`.
  | form (φ : IpcForm) {R : AtomObj} (hR : .atom R = encForm φ) :
      IpcSynthShape Γ R oFam
  -- Complete proof derivation `encDeriv d : nd ⌈φ⌉`.
  | proof {φ : IpcForm} (d : ND Γ φ) {R : AtomObj} (hR : .atom R = encDeriv d) :
      IpcSynthShape Γ R (ndFam (encForm φ))
  -- Unapplied `imp : o → o → o`.
  | imp0 : IpcSynthShape Γ (.constO 0) tyImp
  -- Partially applied `imp ⌈φ⌉ : o → o`.
  | imp1 (φ : IpcForm) : IpcSynthShape Γ (.app (.constO 0) (encForm φ)) (.piF oFam oFam)
  -- Unapplied `impI`.
  | impI0 : IpcSynthShape Γ (.constO 1) tyImpI
  -- `impI ⌈φ⌉`.
  | impI1 (φ : IpcForm) :
      IpcSynthShape Γ (.app (.constO 1) (encForm φ))
        (.piF oFam
          (.piF (.piF (ndFam (encForm φ)) (ndFam (.atom (.var 1))))
            (ndFam (impObj (encForm φ) (.atom (.var 1))))))
  -- `impI ⌈φ⌉ ⌈ψ⌉`.
  | impI2 (φ ψ : IpcForm) :
      IpcSynthShape Γ (.app (.app (.constO 1) (encForm φ)) (encForm ψ))
        (.piF (.piF (ndFam (encForm φ)) (ndFam (encForm ψ)))
          (ndFam (impObj (encForm φ) (encForm ψ))))
  -- Unapplied `impE`.
  | impE0 : IpcSynthShape Γ (.constO 2) tyImpE
  -- `impE ⌈φ⌉`.
  | impE1 (φ : IpcForm) :
      IpcSynthShape Γ (.app (.constO 2) (encForm φ))
        (.piF oFam
          (.piF (ndFam (impObj (encForm φ) (.atom (.var 0))))
            (.piF (ndFam (encForm φ))
              (ndFam (.atom (.var 2))))))
  -- `impE ⌈φ⌉ ⌈ψ⌉`.
  | impE2 (φ ψ : IpcForm) :
      IpcSynthShape Γ (.app (.app (.constO 2) (encForm φ)) (encForm ψ))
        (.piF (ndFam (impObj (encForm φ) (encForm ψ)))
          (.piF (ndFam (encForm φ))
            (ndFam (encForm ψ))))
  -- `impE ⌈φ⌉ ⌈ψ⌉ d₁`.
  | impE3 (φ ψ : IpcForm) (d₁ : ND Γ (.imp φ ψ)) :
      IpcSynthShape Γ (.app (.app (.app (.constO 2) (encForm φ)) (encForm ψ)) (encDeriv d₁))
        (.piF (ndFam (encForm φ)) (ndFam (encForm ψ)))

/-- Extract an `IpcForm` from an `IpcSynthShape` whose synthesized type is `oFam`. -/
def ipcSynthShape_o {Γ : List IpcForm} {R : AtomObj} (s : IpcSynthShape Γ R oFam) :
    Σ' φ : IpcForm, CanObj.atom R = encForm φ :=
  match s with
  | .form φ hR => ⟨φ, hR⟩

private def ipcSynthShape_nd_aux {Γ : List IpcForm} {φ : IpcForm} {R : AtomObj}
    {A : CanFam} (s : IpcSynthShape Γ R A) (hA : A = ndFam (encForm φ)) :
    Σ' d : ND Γ φ, CanObj.atom R = encDeriv d :=
  match s with
  | .proof d hR => by
      simp only [ndFam] at hA
      injection hA with hP
      injection hP with _ hEnc
      have hψφ := encForm_injective hEnc
      subst hψφ
      exact ⟨d, hR⟩
  | .form _ _ => by cases hA
  | .imp0 => by cases hA
  | .imp1 _ => by cases hA
  | .impI0 => by cases hA
  | .impI1 _ => by cases hA
  | .impI2 _ _ => by cases hA
  | .impE0 => by cases hA
  | .impE1 _ => by cases hA
  | .impE2 _ _ => by cases hA
  | .impE3 _ _ _ => by cases hA

/-- Extract an `ND Γ φ` from an `IpcSynthShape` whose synthesized type is `ndFam (encForm φ)`. -/
def ipcSynthShape_nd {Γ : List IpcForm} {φ : IpcForm} {R : AtomObj}
    (s : IpcSynthShape Γ R (ndFam (encForm φ))) :
    Σ' d : ND Γ φ, CanObj.atom R = encDeriv d :=
  ipcSynthShape_nd_aux s rfl

/-- Constructive spine classifier for `sigIPC`: given any atomic object `R` synthesizing `A`
in `encCtx Γ`, computes its exact `IpcSynthShape` by structural recursion on `R`. -/
def classifyIpcSynth :
    ∀ (Γ : List IpcForm) (R : AtomObj) (A : CanFam),
      synthAtomObj sigIPC (encCtx Γ) R = some A → IpcSynthShape Γ R A
  | Γ, .var k, A, h => by
      simp only [synthAtomObj, canCtxLookup_encCtx] at h
      cases hlook : Γ[k]? with
      | none => simp [hlook] at h
      | some φ =>
          simp only [hlook, Option.map_some, Option.some.injEq] at h
          subst h
          exact .proof (.hyp k hlook) rfl
  | Γ, .constO c, A, h => by
      match c with
      | 0 =>
          simp only [synthAtomObj, sigIPC, Option.some.injEq] at h
          subst h
          exact .imp0
      | 1 =>
          simp only [synthAtomObj, sigIPC, Option.some.injEq] at h
          subst h
          exact .impI0
      | 2 =>
          simp only [synthAtomObj, sigIPC, Option.some.injEq] at h
          subst h
          exact .impE0
      | n + 3 =>
          simp only [synthAtomObj, sigIPC, Option.some.injEq] at h
          subst h
          exact .form (.atom n) rfl
  | Γ, .app R N, C, h => by
      simp only [synthAtomObj] at h
      cases hR : synthAtomObj sigIPC (encCtx Γ) R with
      | none => simp [hR] at h
      | some T =>
          have sR := classifyIpcSynth Γ R T hR
          cases sR with
          | form _ _ => simp [hR, oFam] at h
          | proof _ _ => simp [hR, ndFam] at h
          | imp0 =>
              simp only [hR, tyImp] at h
              split at h
              · rename_i hN
                cases N with
                | lam _ => simp [checkCanObj, oFam] at hN
                | atom Rn =>
                    simp only [checkCanObj, oFam, beq_iff_eq] at hN
                    have ⟨φ, hφ⟩ := ipcSynthShape_o (classifyIpcSynth Γ Rn oFam hN)
                    rw [hφ]
                    simp only [eraseCanFam, hsubstCanFam, hsubstAtomFam, oFam,
                      Option.map_some, Option.some.injEq] at h
                    subst h
                    exact .imp1 φ
              · cases h
          | imp1 φ =>
              simp only [hR] at h
              split at h
              · rename_i hN
                cases N with
                | lam _ => simp [checkCanObj, oFam] at hN
                | atom Rn =>
                    simp only [checkCanObj, oFam, beq_iff_eq] at hN
                    have ⟨ψ, hψ⟩ := ipcSynthShape_o (classifyIpcSynth Γ Rn oFam hN)
                    simp only [eraseCanFam, hsubstCanFam, hsubstAtomFam, oFam,
                      Option.map_some, Option.some.injEq] at h
                    subst h
                    exact .form (.imp φ ψ) (by rw [hψ]; rfl)
              · cases h
          | impI0 =>
              simp only [hR, tyImpI] at h
              split at h
              · rename_i hN
                cases N with
                | lam _ => simp [checkCanObj, oFam] at hN
                | atom Rn =>
                    simp only [checkCanObj, oFam, beq_iff_eq] at hN
                    have ⟨φ, hφ⟩ := ipcSynthShape_o (classifyIpcSynth Γ Rn oFam hN)
                    rw [hφ] at h ⊢
                    change hsubstCanFam .base (encForm φ) 0 _ = some C at h
                    rw [hsubst_tyImpI_1 φ] at h
                    injection h with hC
                    subst hC
                    exact .impI1 φ
              · cases h
          | impI1 φ =>
              simp only [hR] at h
              split at h
              · rename_i hN
                cases N with
                | lam _ => simp [checkCanObj, oFam] at hN
                | atom Rn =>
                    simp only [checkCanObj, oFam, beq_iff_eq] at hN
                    have ⟨ψ, hψ⟩ := ipcSynthShape_o (classifyIpcSynth Γ Rn oFam hN)
                    rw [hψ] at h ⊢
                    change hsubstCanFam .base (encForm ψ) 0 _ = some C at h
                    rw [hsubst_tyImpI_2 φ ψ] at h
                    injection h with hC
                    subst hC
                    exact .impI2 φ ψ
              · cases h
          | impI2 φ ψ =>
              simp only [hR] at h
              split at h
              · rename_i hN
                cases N with
                | atom _ => simp [checkCanObj] at hN
                | lam body =>
                    cases body with
                    | lam _ => simp [checkCanObj, ndFam] at hN
                    | atom Rb =>
                        simp only [checkCanObj, ndFam, beq_iff_eq] at hN
                        have hN' : synthAtomObj sigIPC (encCtx (φ :: Γ)) Rb =
                            some (ndFam (encForm ψ)) := hN
                        have ⟨d, hd⟩ := ipcSynthShape_nd (classifyIpcSynth (φ :: Γ) Rb _ hN')
                        change hsubstCanFam (.arr .base .base) (.lam (.atom Rb)) 0 _ = some C at h
                        rw [hsubst_tyImpI_3 φ ψ (.lam (.atom Rb))] at h
                        injection h with hC
                        subst hC
                        exact .proof (.impI d) (by rw [hd]; rfl)
              · cases h
          | impE0 =>
              simp only [hR, tyImpE] at h
              split at h
              · rename_i hN
                cases N with
                | lam _ => simp [checkCanObj, oFam] at hN
                | atom Rn =>
                    simp only [checkCanObj, oFam, beq_iff_eq] at hN
                    have ⟨φ, hφ⟩ := ipcSynthShape_o (classifyIpcSynth Γ Rn oFam hN)
                    rw [hφ] at h ⊢
                    change hsubstCanFam .base (encForm φ) 0 _ = some C at h
                    rw [hsubst_tyImpE_1 φ] at h
                    injection h with hC
                    subst hC
                    exact .impE1 φ
              · cases h
          | impE1 φ =>
              simp only [hR] at h
              split at h
              · rename_i hN
                cases N with
                | lam _ => simp [checkCanObj, oFam] at hN
                | atom Rn =>
                    simp only [checkCanObj, oFam, beq_iff_eq] at hN
                    have ⟨ψ, hψ⟩ := ipcSynthShape_o (classifyIpcSynth Γ Rn oFam hN)
                    rw [hψ] at h ⊢
                    change hsubstCanFam .base (encForm ψ) 0 _ = some C at h
                    rw [hsubst_tyImpE_2 φ ψ] at h
                    injection h with hC
                    subst hC
                    exact .impE2 φ ψ
              · cases h
          | impE2 φ ψ =>
              simp only [hR] at h
              split at h
              · rename_i hN
                cases N with
                | lam _ => simp [checkCanObj, ndFam] at hN
                | atom Rn =>
                    simp only [checkCanObj, ndFam, beq_iff_eq] at hN
                    have hN' : synthAtomObj sigIPC (encCtx Γ) Rn =
                        some (ndFam (encForm (.imp φ ψ))) := hN
                    have ⟨d₁, hd₁⟩ := ipcSynthShape_nd (classifyIpcSynth Γ Rn _ hN')
                    rw [hd₁] at h ⊢
                    change hsubstCanFam .base (encDeriv d₁) 0 _ = some C at h
                    rw [hsubst_tyImpE_3 φ ψ (encDeriv d₁)] at h
                    injection h with hC
                    subst hC
                    exact .impE3 φ ψ d₁
              · cases h
          | impE3 φ ψ d₁ =>
              simp only [hR] at h
              split at h
              · rename_i hN
                cases N with
                | lam _ => simp [checkCanObj, ndFam] at hN
                | atom Rn =>
                    simp only [checkCanObj, ndFam, beq_iff_eq] at hN
                    have ⟨d₂, hd₂⟩ := ipcSynthShape_nd (classifyIpcSynth Γ Rn _ hN)
                    change hsubstCanFam .base (.atom Rn) 0 _ = some C at h
                    rw [hsubst_tyImpE_4 ψ (.atom Rn)] at h
                    injection h with hC
                    subst hC
                    exact .proof (.impE d₁ d₂) (by rw [hd₂]; rfl)
              · cases h
termination_by _ R _ _ => atomObjSize R
decreasing_by
  all_goals (subst_vars; simp only [atomObjSize, canObjSize]; omega)

/-- Decode a Canonical `LF` object into an `IPC_→` natural-deduction derivation `ND Γ φ`
whenever it checks at type `nd ⌈φ⌉` in `encCtx Γ`. -/
def decDeriv (Γ : List IpcForm) (φ : IpcForm) : CanObj → Option (ND Γ φ)
  | .atom (.var k) =>
      match h : Γ[k]? with
      | some ψ =>
          if hEq : ψ = φ then
            some (.hyp k (by rw [h, hEq]))
          else none
      | none => none
  | .atom (.app (.app (.app (.constO 1) M_A) M_B) (.lam body)) =>
      match φ with
      | .imp φ₁ φ₂ =>
          if M_A == encForm φ₁ && M_B == encForm φ₂ then
            match decDeriv (φ₁ :: Γ) φ₂ body with
            | some d => some (.impI d)
            | none => none
          else none
      | .atom _ => none
  | .atom (.app (.app (.app (.app (.constO 2) M_A) M_B) M₁) M₂) =>
      match decForm M_A, decForm M_B with
      | some φ₁, some φ₂ =>
          if hEq : φ₂ = φ then
            match decDeriv Γ (.imp φ₁ φ₂) M₁, decDeriv Γ φ₁ M₂ with
            | some d₁, some d₂ => some (hEq ▸ .impE d₁ d₂)
            | _, _ => none
          else none
      | _, _ => none
  | _ => none

/-- Left inverse for `IPC_→` derivation encoding: `decDeriv Γ φ (encDeriv d) = some d`. -/
theorem decDeriv_encDeriv :
    ∀ {Γ : List IpcForm} {φ : IpcForm} (d : ND Γ φ),
      decDeriv Γ φ (encDeriv d) = some d
  | Γ, φ, .hyp k hk => by
      simp only [encDeriv, decDeriv]
      split
      · rename_i ψ h
        rw [hk] at h
        injection h with hEq
        subst hEq
        simp only [↓reduceDIte]
      · rename_i h
        rw [hk] at h
        cases h
  | Γ, _, .impI (φ := φ) (ψ := ψ) d => by
      simp only [encDeriv, decDeriv, beq_self_eq_true, Bool.and_self, ↓reduceIte,
        decDeriv_encDeriv d]
  | Γ, _, .impE (φ := φ) (ψ := ψ) d₁ d₂ => by
      simp only [encDeriv, decDeriv, decForm_encForm, ↓reduceDIte,
        decDeriv_encDeriv d₁, decDeriv_encDeriv d₂]

/-- Right inverse for `IPC_→` formula encoding: every canonical `LF` term of type `o` in
`encCtx Γ` decodes to a unique `IpcForm` whose encoding recovers it. -/
theorem encForm_decForm (Γ : List IpcForm) (M : CanObj)
    (hM : CanCheck sigIPC (encCtx Γ) M oFam) :
    ∃ φ : IpcForm, decForm M = some φ ∧ encForm φ = M := by
  have hchk := (checkCanObj_iff_canCheck sigIPC (encCtx Γ) M oFam).mpr hM
  cases M with
  | lam _ => simp [checkCanObj, oFam] at hchk
  | atom R =>
      simp only [checkCanObj, oFam, beq_iff_eq] at hchk
      have ⟨φ, hφ⟩ := ipcSynthShape_o (classifyIpcSynth Γ R oFam hchk)
      exact ⟨φ, by rw [hφ, decForm_encForm], hφ.symm⟩

/-- Right inverse for `IPC_→` derivation encoding: every canonical `LF` term of type
`nd ⌈φ⌉` in `encCtx Γ` decodes to a unique `ND Γ φ` whose encoding recovers it. -/
theorem encDeriv_decDeriv (Γ : List IpcForm) (φ : IpcForm) (M : CanObj)
    (hM : CanCheck sigIPC (encCtx Γ) M (ndFam (encForm φ))) :
    ∃ d : ND Γ φ, decDeriv Γ φ M = some d ∧ encDeriv d = M := by
  have hchk := (checkCanObj_iff_canCheck sigIPC (encCtx Γ) M (ndFam (encForm φ))).mpr hM
  cases M with
  | lam _ => simp [checkCanObj, ndFam] at hchk
  | atom R =>
      simp only [checkCanObj, ndFam, beq_iff_eq] at hchk
      have ⟨d, hd⟩ := ipcSynthShape_nd (classifyIpcSynth Γ R (ndFam (encForm φ)) hchk)
      exact ⟨d, by rw [hd, decDeriv_encDeriv], hd.symm⟩

/-- Renaming commutes with `encDeriv`. -/
theorem encDeriv_ndRename {Γ Δ : List IpcForm} (ρ : Ren)
    (hρ : ∀ k φ, Γ[k]? = some φ → Δ[ρ k]? = some φ) :
    ∀ {φ : IpcForm} (d : ND Γ φ),
      encDeriv (ndRename ρ hρ d) = renCanObj ρ (encDeriv d)
  | _, .hyp _ _ => rfl
  | _, .impI (φ := φ) (ψ := ψ) d => by
      simp only [ndRename, encDeriv, renCanObj, renAtomObj, renCanObj_encForm]
      rw [encDeriv_ndRename (liftRen ρ) _ d]
  | _, .impE (φ := φ) (ψ := ψ) d₁ d₂ => by
      simp only [ndRename, encDeriv, renCanObj, renAtomObj, renCanObj_encForm]
      rw [encDeriv_ndRename ρ hρ d₁, encDeriv_ndRename ρ hρ d₂]

/-- Weakening commutes with `encDeriv`. -/
theorem encDeriv_ndShift {Γ : List IpcForm} {χ φ : IpcForm} (d : ND Γ φ) :
    encDeriv (ndShift (χ := χ) d) = shiftCanObj (encDeriv d) :=
  encDeriv_ndRename Nat.succ _ d

/-- Structurally recursive helper for `encDeriv_ndSubstAt`. -/
theorem encDeriv_ndSubstAtAux {Δ : List IpcForm} {φ : IpcForm} :
    ∀ (d : ND Δ φ) {Γ : List IpcForm} {ψ : IpcForm} (k : Nat) (hle : k ≤ Γ.length)
      (hΔ : Δ = insertCtx k ψ Γ) (e : ND Γ ψ),
      hsubstCan .base (encDeriv e) k (encDeriv d) = some (encDeriv (ndSubstAtAux d k hle hΔ e))
  | .hyp j hj, Γ, ψ, k, hle, hΔ, e => by
      simp only [encDeriv, hsubstCan, hsubstAtom, ndSubstAtAux]
      by_cases hlt : j < k
      · simp [hlt, encDeriv]
      · by_cases heq : j = k
        · subst heq
          have hj' := hj
          rw [hΔ, insertCtx_getElem?_eq hle] at hj'
          injection hj' with hφ
          subst hφ
          simp [hlt]
        · have hne : (j == k) = false := beq_false_of_ne heq
          simp [hlt, heq, hne, encDeriv]
  | .impI (φ := φ₁) (ψ := φ₂) d, _, _, k, hle, hΔ, e => by
      simp only [encDeriv, ndSubstAtAux]
      rw [hsubstCan, hsubstAtom, hsubstAtom, hsubstAtom, hsubstAtom,
        hsubstCan_encForm, hsubstCan_encForm]
      simp only []
      rw [hsubstCan, ← encDeriv_ndShift (χ := φ₁) e,
        encDeriv_ndSubstAtAux d (k + 1)
          (by simpa [List.length_cons] using Nat.succ_le_succ hle)
          (by rw [hΔ]; rfl) (ndShift e)]
  | .impE (φ := φ₁) (ψ := φ₂) d₁ d₂, _, _, k, hle, hΔ, e => by
      simp only [encDeriv, ndSubstAtAux]
      rw [hsubstCan, hsubstAtom, hsubstAtom, hsubstAtom, hsubstAtom, hsubstAtom,
        hsubstCan_encForm, hsubstCan_encForm,
        encDeriv_ndSubstAtAux d₁ k hle hΔ e, encDeriv_ndSubstAtAux d₂ k hle hΔ e]

/-- **HOAS Substitution Commutation at Arbitrary Depth (`encDeriv_ndSubstAt`):**
Hereditary substitution in Canonical `LF` implements object-level proof substitution
(`ndSubstAt`) on the nose. -/
theorem encDeriv_ndSubstAt {Γ : List IpcForm} {ψ : IpcForm} (k : Nat) (hle : k ≤ Γ.length)
    (e : ND Γ ψ) {φ : IpcForm} (d : ND (insertCtx k ψ Γ) φ) :
    hsubstCan .base (encDeriv e) k (encDeriv d) = some (encDeriv (ndSubstAt k hle e d)) :=
  encDeriv_ndSubstAtAux d k hle rfl e

/-- **HOAS Substitution Commutation (`encDeriv_ndSubst`):**
Substituting `e : ND Γ ψ` into `d : ND (ψ :: Γ) φ` commutes with `HOAS` encoding via
Canonical `LF` hereditary substitution. -/
theorem encDeriv_ndSubst {Γ : List IpcForm} {ψ φ : IpcForm}
    (d : ND (ψ :: Γ) φ) (e : ND Γ ψ) :
    hsubstCan .base (encDeriv e) 0 (encDeriv d) = some (encDeriv (ndSubst d e)) :=
  encDeriv_ndSubstAt 0 (Nat.zero_le _) e d

/-- **Flagship Theorem 3a — Formula Adequacy for `IPC_→` (`hhp93_ipc_formula_adequacy`):**
`encForm` and `decForm` form a sound bijection between `IPC_→` formulas and canonical `LF`
terms of type `o` in any hypothesis context `encCtx Γ`. -/
theorem hhp93_ipc_formula_adequacy (Γ : List IpcForm) :
    (∀ φ : IpcForm, CanCheck sigIPC (encCtx Γ) (encForm φ) oFam) ∧
    (∀ φ : IpcForm, decForm (encForm φ) = some φ) ∧
    (∀ M : CanObj, CanCheck sigIPC (encCtx Γ) M oFam →
      ∃ φ : IpcForm, decForm M = some φ ∧ encForm φ = M) :=
  ⟨encForm_check Γ, decForm_encForm, encForm_decForm Γ⟩

/-- **Flagship Theorem 3b — Compositional Proof Adequacy for `IPC_→`
(`hhp93_ipc_proof_adequacy`):**
`encDeriv` and `decDeriv` form a sound, compositional bijection between object-level
natural-deduction proofs `ND Γ φ` and canonical `LF` terms of type `nd ⌈φ⌉` in `encCtx Γ`,
commuting with proof substitution via `LF` hereditary substitution. -/
theorem hhp93_ipc_proof_adequacy :
    (∀ {Γ : List IpcForm} {φ : IpcForm} (d : ND Γ φ),
      CanCheck sigIPC (encCtx Γ) (encDeriv d) (ndFam (encForm φ))) ∧
    (∀ {Γ : List IpcForm} {φ : IpcForm} (d : ND Γ φ),
      decDeriv Γ φ (encDeriv d) = some d) ∧
    (∀ (Γ : List IpcForm) (φ : IpcForm) (M : CanObj),
      CanCheck sigIPC (encCtx Γ) M (ndFam (encForm φ)) →
      ∃ d : ND Γ φ, decDeriv Γ φ M = some d ∧ encDeriv d = M) ∧
    (∀ {Γ : List IpcForm} {ψ φ : IpcForm} (d : ND (ψ :: Γ) φ) (e : ND Γ ψ),
      hsubstCan .base (encDeriv e) 0 (encDeriv d) = some (encDeriv (ndSubst d e))) :=
  ⟨fun d => encDeriv_check d,
   fun d => decDeriv_encDeriv d,
   encDeriv_decDeriv,
   fun d e => encDeriv_ndSubst d e⟩

/-! ### 5. Encoding 2 — Untyped `λ`-Calculus `HOAS` Adequacy in Canonical `LF` -/

/-- Canonical `LF` base type `exp` classifying untyped `λ`-calculus expressions. -/
def expFam : CanFam := .base (.constF 0)

/-- Canonical type of `lam : (exp → exp) → exp`. -/
def tyLam : CanFam := .piF (.piF expFam expFam) expFam

/-- Canonical type of `app : exp → exp → exp`. -/
def tyApp : CanFam := .piF expFam (.piF expFam expFam)

/-- Concrete Canonical `LF` signature `Σ_λ` for the untyped `λ`-calculus:
- Family constant: `0 ↦ exp : Type`.
- Object constants: `0 ↦ lam : (exp → exp) → exp`, `1 ↦ app : exp → exp → exp`. -/
def sigLam : CanSig where
  famKind
    | 0 => some .type
    | _ => none
  objType
    | 0 => some tyLam
    | 1 => some tyApp
    | _ => none

/-- `sigLam` passes the verified Canonical `LF` kind/type checker. -/
theorem sigLam_valid :
    checkCanKind sigLam [] .type = true ∧
    checkCanFam sigLam [] tyLam = true ∧
    checkCanFam sigLam [] tyApp = true :=
  ⟨rfl, rfl, rfl⟩

/-- Open de Bruijn untyped `λ`-calculus terms with `n` free variables. -/
inductive LamTerm : Nat → Type where
  -- Free or bound variable `k < n`.
  | var {n : Nat} (k : Fin n) : LamTerm n
  -- `λ`-abstraction binding one fresh variable.
  | lam {n : Nat} (body : LamTerm (n + 1)) : LamTerm n
  -- Application `fn arg`.
  | app {n : Nat} (fn arg : LamTerm n) : LamTerm n
  deriving DecidableEq, Repr

/-- Canonical `LF` context `x₁ : exp, ..., xₙ : exp` of `n` expression variables. -/
def expCtx (n : Nat) : CanCtx := List.replicate n expFam

/-- Context lookup in `expCtx n` succeeds with `expFam` iff `k < n`. -/
theorem canCtxLookup_expCtx (n k : Nat) :
    canCtxLookup (expCtx n) k = if k < n then some expFam else none := by
  induction n generalizing k with
  | zero =>
      simp only [expCtx, List.replicate_zero, canCtxLookup, Nat.not_lt_zero, ↓reduceIte]
  | succ n ih =>
      cases k with
      | zero =>
          simp only [expCtx, List.replicate_succ, canCtxLookup, Nat.zero_lt_succ, ↓reduceIte]
          rfl
      | succ j =>
          simp only [expCtx, List.replicate_succ, canCtxLookup]
          change Option.map shiftCanFam (canCtxLookup (expCtx n) j) = _
          rw [ih j]
          by_cases hlt : j < n
          · have hlt' : j + 1 < n + 1 := Nat.succ_lt_succ hlt
            simp only [hlt, hlt', ↓reduceIte, Option.map_some]
            rfl
          · have hlt' : ¬ (j + 1 < n + 1) := by omega
            simp only [hlt, hlt', ↓reduceIte, Option.map_none]

/-- Encode an open de Bruijn `λ`-term as a Canonical `LF` object of type `exp`. -/
def encLam : {n : Nat} → LamTerm n → CanObj
  | _, .var k => .atom (.var k.val)
  | _, .lam body => .atom (.app (.constO 0) (.lam (encLam body)))
  | _, .app fn arg => .atom (.app (.app (.constO 1) (encLam fn)) (encLam arg))

/-- Decode a Canonical `LF` object of type `exp` in `n` free variables back to `LamTerm n`. -/
def decLam (n : Nat) : CanObj → Option (LamTerm n)
  | .atom (.var k) =>
      if h : k < n then some (.var ⟨k, h⟩) else none
  | .atom (.app (.constO 0) (.lam body)) =>
      match decLam (n + 1) body with
      | some t => some (.lam t)
      | none => none
  | .atom (.app (.app (.constO 1) fn) arg) =>
      match decLam n fn, decLam n arg with
      | some f, some a => some (.app f a)
      | _, _ => none
  | _ => none

/-- Lift a scoped renaming `Fin m → Fin n` under one binder. -/
def liftFinRen {m n : Nat} (ρ : Fin m → Fin n) : Fin (m + 1) → Fin (n + 1)
  | ⟨0, _⟩ => ⟨0, Nat.zero_lt_succ _⟩
  | ⟨k + 1, hk⟩ => ⟨(ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).val + 1,
      Nat.succ_lt_succ (ρ ⟨k, Nat.lt_of_succ_lt_succ hk⟩).isLt⟩

/-- Rename free variables in an open `λ`-term. -/
def lamRename {m n : Nat} (ρ : Fin m → Fin n) : LamTerm m → LamTerm n
  | .var k => .var (ρ k)
  | .lam body => .lam (lamRename (liftFinRen ρ) body)
  | .app fn arg => .app (lamRename ρ fn) (lamRename ρ arg)

/-- Shift all free variables of a `λ`-term up by `1`. -/
def lamShift {n : Nat} : LamTerm n → LamTerm (n + 1) :=
  lamRename (fun k => ⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩)

/-- Capture-avoiding substitution of `s : LamTerm n` for variable `k ≤ n` in `t : LamTerm (n + 1)`. -/
def lamSubstAt {n : Nat} (k : Nat) (hle : k ≤ n) (s : LamTerm n) :
    LamTerm (n + 1) → LamTerm n
  | .var j =>
      if hlt : j.val < k then
        .var ⟨j.val, by omega⟩
      else if heq : j.val = k then
        s
      else
        .var ⟨j.val - 1, by omega⟩
  | .lam body =>
      .lam (lamSubstAt (k + 1) (Nat.succ_le_succ hle) (lamShift s) body)
  | .app fn arg =>
      .app (lamSubstAt k hle s fn) (lamSubstAt k hle s arg)

/-- Single-variable capture-avoiding substitution `t[s/0]` on open `λ`-terms. -/
def lamSubst0 {n : Nat} (t : LamTerm (n + 1)) (s : LamTerm n) : LamTerm n :=
  lamSubstAt 0 (Nat.zero_le _) s t

/-- Soundness of untyped `λ`-calculus `HOAS` encoding. -/
theorem encLam_check :
    ∀ {n : Nat} (t : LamTerm n), CanCheck sigLam (expCtx n) (encLam t) expFam
  | n, .var k => by
      apply CanCheck.atom
      apply CanSynth.var
      rw [canCtxLookup_expCtx]
      simp [k.isLt, expFam]
  | n, .lam body => by
      have h0 : CanSynth sigLam (expCtx n) (.constO 0) tyLam := .constO rfl
      have hb : CanCheck sigLam (expFam :: expCtx n) (encLam body) expFam :=
        encLam_check body
      exact .atom (.app h0 (.lam hb) rfl)
  | n, .app fn arg => by
      have h0 : CanSynth sigLam (expCtx n) (.constO 1) tyApp := .constO rfl
      have h1 : CanSynth sigLam (expCtx n) (.app (.constO 1) (encLam fn)) (.piF expFam expFam) :=
        .app h0 (encLam_check fn) rfl
      exact .atom (.app h1 (encLam_check arg) rfl)

/-- Left inverse for untyped `λ`-calculus `HOAS` encoding. -/
theorem decLam_encLam :
    ∀ {n : Nat} (t : LamTerm n), decLam n (encLam t) = some t
  | n, .var k => by
      simp only [encLam, decLam, k.isLt, ↓reduceDIte]
  | n, .lam body => by
      simp only [encLam, decLam, decLam_encLam body]
  | n, .app fn arg => by
      simp only [encLam, decLam, decLam_encLam fn, decLam_encLam arg]

/-- Exact syntactic classification of every atomic `LF` object synthesizable in `sigLam`
under context `expCtx n`. -/
inductive LamSynthShape (n : Nat) : AtomObj → CanFam → Type where
  -- Complete encoded `λ`-term `encLam t : exp`.
  | term (t : LamTerm n) {R : AtomObj} (hR : .atom R = encLam t) :
      LamSynthShape n R expFam
  -- Unapplied `lam : (exp → exp) → exp`.
  | lam0 : LamSynthShape n (.constO 0) tyLam
  -- Unapplied `app : exp → exp → exp`.
  | app0 : LamSynthShape n (.constO 1) tyApp
  -- Partially applied `app ⌈fn⌉ : exp → exp`.
  | app1 (fn : LamTerm n) : LamSynthShape n (.app (.constO 1) (encLam fn)) (.piF expFam expFam)

/-- Extract `LamTerm n` from a `LamSynthShape` synthesizing `expFam`. -/
def lamSynthShape_exp {n : Nat} {R : AtomObj} (s : LamSynthShape n R expFam) :
    Σ' t : LamTerm n, CanObj.atom R = encLam t :=
  match s with
  | .term t hR => ⟨t, hR⟩

/-- Constructive spine classifier for `sigLam`. -/
def classifyLamSynth :
    ∀ (n : Nat) (R : AtomObj) (A : CanFam),
      synthAtomObj sigLam (expCtx n) R = some A → LamSynthShape n R A
  | n, .var k, A, h => by
      simp only [synthAtomObj, canCtxLookup_expCtx] at h
      split at h
      · rename_i hlt
        injection h with hEq
        subst hEq
        exact .term (.var ⟨k, hlt⟩) rfl
      · cases h
  | n, .constO c, A, h => by
      match c with
      | 0 =>
          simp only [synthAtomObj, sigLam, Option.some.injEq] at h
          subst h
          exact .lam0
      | 1 =>
          simp only [synthAtomObj, sigLam, Option.some.injEq] at h
          subst h
          exact .app0
      | _ + 2 => simp [synthAtomObj, sigLam] at h
  | n, .app R N, C, h => by
      simp only [synthAtomObj] at h
      cases hR : synthAtomObj sigLam (expCtx n) R with
      | none => simp [hR] at h
      | some T =>
          have sR := classifyLamSynth n R T hR
          cases sR with
          | term _ _ => simp [hR, expFam] at h
          | lam0 =>
              simp only [hR, tyLam] at h
              split at h
              · rename_i hN
                cases N with
                | atom _ => simp [checkCanObj] at hN
                | lam body =>
                    cases body with
                    | lam _ => simp [checkCanObj, expFam] at hN
                    | atom Rb =>
                        simp only [checkCanObj, expFam, beq_iff_eq] at hN
                        have hN' : synthAtomObj sigLam (expCtx (n + 1)) Rb = some expFam := hN
                        have ⟨t, ht⟩ := lamSynthShape_exp (classifyLamSynth (n + 1) Rb expFam hN')
                        simp only [eraseCanFam, hsubstCanFam, hsubstAtomFam, expFam,
                          Option.map_some, Option.some.injEq] at h
                        subst h
                        exact .term (.lam t) (by rw [ht]; rfl)
              · cases h
          | app0 =>
              simp only [hR, tyApp] at h
              split at h
              · rename_i hN
                cases N with
                | lam _ => simp [checkCanObj, expFam] at hN
                | atom Rn =>
                    simp only [checkCanObj, expFam, beq_iff_eq] at hN
                    have ⟨f, hf⟩ := lamSynthShape_exp (classifyLamSynth n Rn expFam hN)
                    rw [hf]
                    simp only [eraseCanFam, hsubstCanFam, hsubstAtomFam, expFam,
                      Option.map_some, Option.some.injEq] at h
                    subst h
                    exact .app1 f
              · cases h
          | app1 f =>
              simp only [hR] at h
              split at h
              · rename_i hN
                cases N with
                | lam _ => simp [checkCanObj, expFam] at hN
                | atom Rn =>
                    simp only [checkCanObj, expFam, beq_iff_eq] at hN
                    have ⟨a, ha⟩ := lamSynthShape_exp (classifyLamSynth n Rn expFam hN)
                    simp only [eraseCanFam, hsubstCanFam, hsubstAtomFam, expFam,
                      Option.map_some, Option.some.injEq] at h
                    subst h
                    exact .term (.app f a) (by rw [ha]; rfl)
              · cases h
termination_by _ R _ _ => atomObjSize R
decreasing_by
  all_goals (subst_vars; simp only [atomObjSize, canObjSize]; omega)

/-- Right inverse for untyped `λ`-calculus `HOAS` encoding. -/
theorem encLam_decLam (n : Nat) (M : CanObj)
    (hM : CanCheck sigLam (expCtx n) M expFam) :
    ∃ t : LamTerm n, decLam n M = some t ∧ encLam t = M := by
  have hchk := (checkCanObj_iff_canCheck sigLam (expCtx n) M expFam).mpr hM
  cases M with
  | lam _ => simp [checkCanObj, expFam] at hchk
  | atom R =>
      simp only [checkCanObj, expFam, beq_iff_eq] at hchk
      have ⟨t, ht⟩ := lamSynthShape_exp (classifyLamSynth n R expFam hchk)
      exact ⟨t, by rw [ht, decLam_encLam], ht.symm⟩

/-- Renaming commutes with `encLam`. -/
theorem encLam_lamRename {m n : Nat} (ρ : Fin m → Fin n) (ρ' : Ren)
    (hρ : ∀ k : Fin m, ρ' k.val = (ρ k).val) :
    ∀ t : LamTerm m, encLam (lamRename ρ t) = renCanObj ρ' (encLam t)
  | .var k => by
      simp only [lamRename, encLam, renCanObj, renAtomObj, hρ k]
  | .lam body => by
      simp only [lamRename, encLam, renCanObj, renAtomObj]
      rw [encLam_lamRename (liftFinRen ρ) (liftRen ρ')]
      intro k
      rcases k with ⟨v, hv⟩
      cases v with
      | zero => rfl
      | succ j => exact congrArg Nat.succ (hρ ⟨j, Nat.lt_of_succ_lt_succ hv⟩)
  | .app fn arg => by
      simp only [lamRename, encLam, renCanObj, renAtomObj,
        encLam_lamRename ρ ρ' hρ fn, encLam_lamRename ρ ρ' hρ arg]

/-- Shifting commutes with `encLam`. -/
theorem encLam_lamShift {n : Nat} (t : LamTerm n) :
    encLam (lamShift t) = shiftCanObj (encLam t) :=
  encLam_lamRename _ Nat.succ (fun _ => rfl) t

/-- **HOAS Substitution Commutation for Untyped `λ`-Calculus (`encLam_substAt`):**
Canonical `LF` hereditary substitution implements capture-avoiding `λ`-calculus substitution
at arbitrary binder depth `k`. -/
theorem encLam_substAt {n : Nat} (k : Nat) (hle : k ≤ n) (s : LamTerm n) :
    ∀ t : LamTerm (n + 1),
      hsubstCan .base (encLam s) k (encLam t) = some (encLam (lamSubstAt k hle s t))
  | .var j => by
      simp only [encLam, hsubstCan, hsubstAtom, lamSubstAt]
      by_cases hlt : j.val < k
      · simp [hlt, encLam]
      · by_cases heq : j.val = k
        · simp [heq]
        · have hne : (j.val == k) = false := beq_false_of_ne heq
          simp [hlt, heq, hne, encLam]
  | .lam body => by
      simp only [encLam, lamSubstAt]
      rw [hsubstCan, hsubstAtom, hsubstAtom, hsubstCan, ← encLam_lamShift s,
        encLam_substAt (k + 1) (Nat.succ_le_succ hle) (lamShift s) body]
  | .app fn arg => by
      simp only [encLam, lamSubstAt]
      rw [hsubstCan, hsubstAtom, hsubstAtom, hsubstAtom,
        encLam_substAt k hle s fn, encLam_substAt k hle s arg]

/-- Single-variable `HOAS` substitution commutation for the untyped `λ`-calculus. -/
theorem encLam_subst0 {n : Nat} (t : LamTerm (n + 1)) (s : LamTerm n) :
    hsubstCan .base (encLam s) 0 (encLam t) = some (encLam (lamSubst0 t s)) :=
  encLam_substAt 0 (Nat.zero_le _) s t

/-- **Flagship Theorem 3c — Bijective Compositional Adequacy for Untyped `λ`-Calculus
(`hhp93_lam_adequacy`):**
`encLam` and `decLam` form a sound, compositional bijection between open de Bruijn
`λ`-terms in `n` free variables and canonical `LF` terms of type `exp` in context
`x₁ : exp, ..., xₙ : exp`, commuting with capture-avoiding substitution via hereditary
substitution. -/
theorem hhp93_lam_adequacy :
    (∀ (n : Nat) (t : LamTerm n), CanCheck sigLam (expCtx n) (encLam t) expFam) ∧
    (∀ (n : Nat) (t : LamTerm n), decLam n (encLam t) = some t) ∧
    (∀ (n : Nat) (M : CanObj), CanCheck sigLam (expCtx n) M expFam →
      ∃ t : LamTerm n, decLam n M = some t ∧ encLam t = M) ∧
    (∀ (n : Nat) (t : LamTerm (n + 1)) (s : LamTerm n),
      hsubstCan .base (encLam s) 0 (encLam t) = some (encLam (lamSubst0 t s))) :=
  ⟨fun _ t => encLam_check t,
   fun _ t => decLam_encLam t,
   encLam_decLam,
   fun _ t s => encLam_subst0 t s⟩

/-! ### 6. Sharpness: Necessity of Canonical Forms for Bijective Adequacy -/

/-- Raw `λΠ` base family `o`. -/
def rawO : Fam := .constF 0

/-- Raw `λΠ` family application `nd M`. -/
def rawNd (M : Obj) : Fam := .appF (.constF 1) M

/-- Raw `λΠ` implication object `imp M N`. -/
def rawImp (M N : Obj) : Obj := .app (.app (.constO 0) M) N

/-- Raw `λΠ` atomic proposition `p₀`. -/
def rawP0 : Obj := .constO 3

/-- Raw `λΠ` type of `imp : o → o → o`. -/
def rawTyImp : Fam := .piF rawO (.piF rawO rawO)

/-- Raw `λΠ` type of `impI : ΠA B : o. (nd A → nd B) → nd (imp A B)`. -/
def rawTyImpI : Fam :=
  .piF rawO
    (.piF rawO
      (.piF (.piF (rawNd (.var 1)) (rawNd (.var 1)))
        (rawNd (rawImp (.var 2) (.var 1)))))

/-- Raw `λΠ` type of `impE : ΠA B : o. nd (imp A B) → nd A → nd B`. -/
def rawTyImpE : Fam :=
  .piF rawO
    (.piF rawO
      (.piF (rawNd (rawImp (.var 1) (.var 0)))
        (.piF (rawNd (.var 2))
          (rawNd (.var 2)))))

/-- Full raw `λΠ` signature `Σ_IPC` for implicational natural deduction. -/
def sigIPCRaw : Sig where
  famKind
    | 0 => some .type
    | 1 => some (.piK rawO .type)
    | _ => none
  objType
    | 0 => some rawTyImp
    | 1 => some rawTyImpI
    | 2 => some rawTyImpE
    | _ + 3 => some rawO

/-- Helper: `rawO : Type` in any valid context of `sigIPCRaw`. -/
theorem hasKind_rawO {Γ : Ctx} (hΓ : ValidCtx sigIPCRaw Γ) :
    HasKind sigIPCRaw Γ rawO .type :=
  .constF hΓ rfl

/-- Helper: `rawNd M : Type` whenever `M : o` in `sigIPCRaw`. -/
theorem hasKind_rawNd {Γ : Ctx} {M : Obj} (hM : HasType sigIPCRaw Γ M rawO) :
    HasKind sigIPCRaw Γ (rawNd M) .type :=
  HasKind.appF (K := .type) (.constF (validCtx_of_hasType hM) rfl) hM

/-- Helper: `rawImp M N : o` whenever `M : o` and `N : o` in `sigIPCRaw`. -/
theorem hasType_rawImp {Γ : Ctx} {M N : Obj}
    (hM : HasType sigIPCRaw Γ M rawO) (hN : HasType sigIPCRaw Γ N rawO) :
    HasType sigIPCRaw Γ (rawImp M N) rawO := by
  have h0 : HasType sigIPCRaw Γ (.constO 0) rawTyImp := .constO (validCtx_of_hasType hM) rfl
  have h1 : HasType sigIPCRaw Γ (.app (.constO 0) M) (.piF rawO rawO) := .app h0 hM
  exact .app h1 hN

/-- The raw `λΠ` signature `sigIPCRaw` is a valid `LF` signature (`ValidSig sigIPCRaw`). -/
theorem validSig_sigIPCRaw : ValidSig sigIPCRaw where
  famKind_valid := by
    intro a K ha
    match a with
    | 0 =>
        simp only [sigIPCRaw, Option.some.injEq] at ha
        subst ha
        exact .type .nil
    | 1 =>
        simp only [sigIPCRaw, Option.some.injEq] at ha
        subst ha
        have hO : HasKind sigIPCRaw [] rawO .type := hasKind_rawO .nil
        exact .piK hO (.type (.cons .nil hO))
    | _ + 2 => cases ha
  objType_valid := by
    intro c A hc
    have hO0 : HasKind sigIPCRaw [] rawO .type := hasKind_rawO .nil
    have hΓ1 : ValidCtx sigIPCRaw [rawO] := .cons .nil hO0
    have hO1 : HasKind sigIPCRaw [rawO] rawO .type := hasKind_rawO hΓ1
    have hΓ2 : ValidCtx sigIPCRaw [rawO, rawO] := .cons hΓ1 hO1
    have hO2 : HasKind sigIPCRaw [rawO, rawO] rawO .type := hasKind_rawO hΓ2
    match c with
    | 0 =>
        simp only [sigIPCRaw, Option.some.injEq] at hc
        subst hc
        exact .piF hO0 (.piF hO1 hO2)
    | 1 =>
        simp only [sigIPCRaw, Option.some.injEq] at hc
        subst hc
        have hNdA2 : HasKind sigIPCRaw [rawO, rawO] (rawNd (.var 1)) .type :=
          hasKind_rawNd (.var hΓ2 rfl)
        have hΓ3 : ValidCtx sigIPCRaw (rawNd (.var 1) :: [rawO, rawO]) := .cons hΓ2 hNdA2
        have hNdB3 : HasKind sigIPCRaw (rawNd (.var 1) :: [rawO, rawO]) (rawNd (.var 1)) .type :=
          hasKind_rawNd (.var hΓ3 rfl)
        have hArr : HasKind sigIPCRaw [rawO, rawO]
            (.piF (rawNd (.var 1)) (rawNd (.var 1))) .type := .piF hNdA2 hNdB3
        have hΓ3' : ValidCtx sigIPCRaw
            (.piF (rawNd (.var 1)) (rawNd (.var 1)) :: [rawO, rawO]) := .cons hΓ2 hArr
        have hImp3 : HasType sigIPCRaw
            (.piF (rawNd (.var 1)) (rawNd (.var 1)) :: [rawO, rawO])
            (rawImp (.var 2) (.var 1)) rawO :=
          hasType_rawImp (.var hΓ3' rfl) (.var hΓ3' rfl)
        exact .piF hO0 (.piF hO1 (.piF hArr (hasKind_rawNd hImp3)))
    | 2 =>
        simp only [sigIPCRaw, Option.some.injEq] at hc
        subst hc
        have hImp2 : HasType sigIPCRaw [rawO, rawO] (rawImp (.var 1) (.var 0)) rawO :=
          hasType_rawImp (.var hΓ2 rfl) (.var hΓ2 rfl)
        have hNdImp2 : HasKind sigIPCRaw [rawO, rawO] (rawNd (rawImp (.var 1) (.var 0))) .type :=
          hasKind_rawNd hImp2
        have hΓ3 : ValidCtx sigIPCRaw (rawNd (rawImp (.var 1) (.var 0)) :: [rawO, rawO]) :=
          .cons hΓ2 hNdImp2
        have hNdA3 : HasKind sigIPCRaw (rawNd (rawImp (.var 1) (.var 0)) :: [rawO, rawO])
            (rawNd (.var 2)) .type :=
          hasKind_rawNd (.var hΓ3 rfl)
        have hΓ4 : ValidCtx sigIPCRaw
            (rawNd (.var 2) :: rawNd (rawImp (.var 1) (.var 0)) :: [rawO, rawO]) :=
          .cons hΓ3 hNdA3
        have hNdB4 : HasKind sigIPCRaw
            (rawNd (.var 2) :: rawNd (rawImp (.var 1) (.var 0)) :: [rawO, rawO])
            (rawNd (.var 2)) .type :=
          hasKind_rawNd (.var hΓ4 rfl)
        exact .piF hO0 (.piF hO1 (.piF hNdImp2 (.piF hNdA3 hNdB4)))
    | _ + 3 =>
        simp only [sigIPCRaw, Option.some.injEq] at hc
        subst hc
        exact hO0

/-- Raw `λΠ` canonical normal form of the identity proof `impI p₀ p₀ (λx : nd p₀. x)` of
type `nd (imp p₀ p₀)`. -/
def rawIdProof : Obj :=
  .app (.app (.app (.constO 1) rawP0) rawP0) (.lam (rawNd rawP0) (.var 0))

/-- Raw `λΠ` target type `nd (imp p₀ p₀)`. -/
def rawIdType : Fam := rawNd (rawImp rawP0 rawP0)

/-- Infinite family of raw `λΠ` terms wrapping `rawIdProof` in `k` identity `β`-redexes
`(λy : nd (imp p₀ p₀). y)^k rawIdProof`. -/
def rawRedexProof : Nat → Obj
  | 0 => rawIdProof
  | k + 1 => .app (.lam rawIdType (.var 0)) (rawRedexProof k)

/-- `rawIdProof` is well-typed at `nd (imp p₀ p₀)` in `sigIPCRaw`. -/
theorem hasType_rawIdProof : HasType sigIPCRaw [] rawIdProof rawIdType := by
  have hp0 : HasType sigIPCRaw [] rawP0 rawO := .constO .nil rfl
  have h0 : HasType sigIPCRaw [] (.constO 1) rawTyImpI := .constO .nil rfl
  have h1 := HasType.app h0 hp0
  have h2 := HasType.app h1 hp0
  have hNdP0 : HasKind sigIPCRaw [] (rawNd rawP0) .type := hasKind_rawNd hp0
  have hIdLam : HasType sigIPCRaw [] (.lam (rawNd rawP0) (.var 0))
      (.piF (rawNd rawP0) (rawNd rawP0)) :=
    .lam hNdP0 (.var (.cons .nil hNdP0) rfl)
  exact .app h2 hIdLam

/-- Every `rawRedexProof k` is well-typed at the same type `nd (imp p₀ p₀)` in `sigIPCRaw`. -/
theorem hasType_rawRedexProof : ∀ k : Nat, HasType sigIPCRaw [] (rawRedexProof k) rawIdType
  | 0 => hasType_rawIdProof
  | k + 1 => by
      have ih := hasType_rawRedexProof k
      have hTy : HasKind sigIPCRaw [] rawIdType .type := hhp93_type_valid validSig_sigIPCRaw ih
      have hId : HasType sigIPCRaw [] (.lam rawIdType (.var 0)) (.piF rawIdType rawIdType) :=
        .lam hTy (.var (.cons .nil hTy) rfl)
      have hApp := HasType.app hId ih
      have hSub : substFam0 rawIdType (rawRedexProof k) = rawIdType := by
        exact substFam_of_scoped_zero (scopedFam_of_hasKind hTy) _
      rwa [hSub] at hApp

/-- Every `rawRedexProof k` `β`-reduces in `k` steps to `rawIdProof`. -/
theorem rawRedexProof_steps : ∀ k : Nat, ObjSteps (rawRedexProof k) rawIdProof
  | 0 => .refl
  | k + 1 => by
      have h1 : ObjStep (rawRedexProof (k + 1)) (rawRedexProof k) :=
        .beta rawIdType (.var 0) (rawRedexProof k)
      exact .trans (.single h1) (rawRedexProof_steps k)

/-- Structural depth of `rawRedexProof k` is strictly monotone, proving all `rawRedexProof k`
are pairwise syntactically distinct. -/
theorem rawRedexProof_injective : ∀ {k₁ k₂ : Nat}, rawRedexProof k₁ = rawRedexProof k₂ → k₁ = k₂
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by
      simp only [rawRedexProof, rawIdProof] at h
      cases h
  | _ + 1, 0, h => by
      simp only [rawRedexProof, rawIdProof] at h
      cases h
  | k₁ + 1, k₂ + 1, h => by
      simp only [rawRedexProof] at h
      injection h with _ hRest
      exact congrArg Nat.succ (rawRedexProof_injective hRest)

/-- `rawIdProof` is `β`-normal, whereas `rawRedexProof 1` is NOT `β`-normal. -/
theorem rawIdProof_isBetaNormal : IsBetaNormalObj rawIdProof := by
  intro M' hstep
  cases hstep with
  | appL _ h1 =>
      cases h1 with
      | appL _ h2 =>
          cases h2 with
          | appL _ h3 => cases h3
          | appR _ h3 => cases h3
      | appR _ h2 => cases h2
  | appR _ h1 =>
      cases h1 with
      | lamTy _ h2 =>
          cases h2 with
          | appFL _ h3 => cases h3
          | appFR _ h3 => cases h3
      | lamBody _ h2 => cases h2

/-- **Sharpness Theorem — Necessity of Canonical Forms for Adequacy
(`hhp93_noncanonical_breaks_bijection`):**
In raw `λΠ`, there are infinitely many syntactically distinct well-typed terms
`rawRedexProof k` of type `nd (imp p₀ p₀)` — in particular the `β`-redex
`(λy. y) rawIdProof ≠ rawIdProof` — that all `β`-reduce to the same canonical normal form
`rawIdProof` and represent the same object derivation. By contrast, in Canonical `LF`
(Theorem `hhp93_ipc_proof_adequacy`), canonical forms stand in strict 1-to-1 bijection with
object derivations. -/
theorem hhp93_noncanonical_breaks_bijection :
    ValidSig sigIPCRaw ∧
    HasType sigIPCRaw [] rawIdProof rawIdType ∧
    HasType sigIPCRaw [] (rawRedexProof 1) rawIdType ∧
    rawRedexProof 1 ≠ rawIdProof ∧
    ObjStep (rawRedexProof 1) rawIdProof ∧
    ObjConv (rawRedexProof 1) rawIdProof ∧
    IsBetaNormalObj rawIdProof ∧
    ¬ IsBetaNormalObj (rawRedexProof 1) ∧
    (∀ k : Nat, HasType sigIPCRaw [] (rawRedexProof k) rawIdType ∧
      ObjSteps (rawRedexProof k) rawIdProof) ∧
    (∀ k₁ k₂ : Nat, k₁ ≠ k₂ → rawRedexProof k₁ ≠ rawRedexProof k₂) := by
  refine ⟨validSig_sigIPCRaw, hasType_rawIdProof, hasType_rawRedexProof 1, ?_, ?_, ?_,
    rawIdProof_isBetaNormal, ?_, fun k => ⟨hasType_rawRedexProof k, rawRedexProof_steps k⟩,
    fun k₁ k₂ hne heq => hne (rawRedexProof_injective heq)⟩
  · intro h
    exact Nat.succ_ne_zero 0 (rawRedexProof_injective h)
  · exact .beta rawIdType (.var 0) rawIdProof
  · exact .rel _ _ (.beta rawIdType (.var 0) rawIdProof)
  · intro hnorm
    exact hnorm rawIdProof (.beta rawIdType (.var 0) rawIdProof)

/-! ### 7. Kernel-Verified `rfl` / `decide` Concrete Witnesses -/

/-- Atomic proposition `p₀`. -/
def propA : IpcForm := .atom 0

/-- Atomic proposition `p₁`. -/
def propB : IpcForm := .atom 1

/-- Atomic proposition `p₂`. -/
def propC : IpcForm := .atom 2

/-- Identity tautology `p₀ → p₀` (combinator `I`). -/
def formI : IpcForm := .imp propA propA

/-- Constant tautology `p₀ → p₁ → p₀` (combinator `K`). -/
def formK : IpcForm := .imp propA (.imp propB propA)

/-- Hilbert `S` tautology `(p₀ → p₁ → p₂) → (p₀ → p₁) → p₀ → p₂`. -/
def formS : IpcForm :=
  .imp (.imp propA (.imp propB propC)) (.imp (.imp propA propB) (.imp propA propC))

/-- Unprovable formula `p₀ → p₁`. -/
def formBad : IpcForm := .imp propA propB

/-- Object-level `IPC_→` derivation of `I : p₀ → p₀`. -/
def ndWitnessI : ND [] formI :=
  .impI (.hyp 0 rfl)

/-- Object-level `IPC_→` derivation of `K : p₀ → p₁ → p₀`. -/
def ndWitnessK : ND [] formK :=
  .impI (.impI (.hyp 1 rfl))

/-- Object-level `IPC_→` derivation of Hilbert `S : (p₀ → p₁ → p₂) → (p₀ → p₁) → p₀ → p₂`. -/
def ndWitnessS : ND [] formS :=
  .impI (.impI (.impI
    (.impE (.impE (.hyp 2 rfl) (.hyp 0 rfl))
           (.impE (.hyp 1 rfl) (.hyp 0 rfl)))))

/-- Canonical `LF` encoding of the identity proof `I`. -/
def witnessI : CanObj := encDeriv ndWitnessI

/-- Canonical `LF` encoding of the constant proof `K`. -/
def witnessK : CanObj := encDeriv ndWitnessK

/-- Canonical `LF` encoding of the Hilbert `S` proof. -/
def witnessS : CanObj := encDeriv ndWitnessS

/-- Untyped `λ`-calculus identity `λx. x`. -/
def lamId : LamTerm 0 := .lam (.var ⟨0, Nat.zero_lt_one⟩)

/-- Untyped `λ`-calculus self-application combinator `λx. x x`. -/
def lamSelfApp : LamTerm 0 :=
  .lam (.app (.var ⟨0, Nat.zero_lt_one⟩) (.var ⟨0, Nat.zero_lt_one⟩))

/-- Untyped `λ`-calculus `Ω = (λx. x x) (λx. x x)`. -/
def lamOmega : LamTerm 0 := .app lamSelfApp lamSelfApp

/-- Open `λ`-term `x₀ x₀` in 1 free variable (for testing `HOAS` substitution commutation). -/
def lamOpenDup : LamTerm 1 :=
  .app (.var ⟨0, Nat.zero_lt_one⟩) (.var ⟨0, Nat.zero_lt_one⟩)

/-- **Kernel-Verified Concrete Witnesses (`hhp93_concrete_decide_witnesses`):**
Directly certifies by kernel reduction (`rfl` / `decide`) that `checkCanObj` accepts the
Canonical `LF` encodings of `I`, `K`, and Hilbert `S`, rejects `witnessI` at the unprovable
type `p₀ → p₁`, accepts `HOAS` encodings of `λx. x` and `Ω`, and computes `HOAS` hereditary
substitution on `(x₀ x₀)[(λx. x)/x₀] = (λx. x) (λx. x)`. -/
theorem hhp93_concrete_decide_witnesses :
    checkCanObj sigIPC [] witnessI (ndFam (encForm formI)) = true ∧
    checkCanObj sigIPC [] witnessK (ndFam (encForm formK)) = true ∧
    checkCanObj sigIPC [] witnessS (ndFam (encForm formS)) = true ∧
    checkCanObj sigIPC [] witnessI (ndFam (encForm formBad)) = false ∧
    checkCanObj sigLam [] (encLam lamId) expFam = true ∧
    checkCanObj sigLam [] (encLam lamOmega) expFam = true ∧
    hsubstCan .base (encLam lamId) 0 (encLam lamOpenDup) =
      some (encLam (.app lamId lamId)) := by
  refine ⟨?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · exact (checkCanObj_iff_canCheck sigIPC [] witnessI (ndFam (encForm formI))).mpr
      (encDeriv_check ndWitnessI)
  · exact (checkCanObj_iff_canCheck sigIPC [] witnessK (ndFam (encForm formK))).mpr
      (encDeriv_check ndWitnessK)
  · exact (checkCanObj_iff_canCheck sigIPC [] witnessS (ndFam (encForm formS))).mpr
      (encDeriv_check ndWitnessS)
  · have hI : synthAtomObj sigIPC [] (.app (.app (.app (.constO 1) (encForm propA)) (encForm propA))
        (.lam (.atom (.var 0)))) = some (ndFam (encForm formI)) := by
      have hchk := (checkCanObj_iff_canCheck sigIPC [] witnessI (ndFam (encForm formI))).mpr
        (encDeriv_check ndWitnessI)
      simpa [witnessI, encDeriv, ndWitnessI, checkCanObj, ndFam] using hchk
    simp only [witnessI, encDeriv, ndWitnessI, checkCanObj, ndFam] at hI ⊢
    rw [hI]
    decide
  · rw [encLam_subst0]
    simp [lamSubst0, lamSubstAt, lamOpenDup]

end PNP.HHP93HOASAdequacyAndSubjectRedTheorem
