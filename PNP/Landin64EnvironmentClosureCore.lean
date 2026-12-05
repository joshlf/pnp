/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Landin64SECDMachineCore

/-!
# Landin (1964) Environment & Lexical Closure Semantics: Equivalence with CBV Substitution

This module establishes **Flagship Theorem 1 (Lexical Closure Soundness — Environment vs.
Substitution Equivalence)** for P. J. Landin's applicative-expression evaluation model
(*"The Mechanical Evaluation of Expressions"*, *The Computer Journal* **6**(4):308–320,
January 1964, `doi:10.1093/comjnl/6.4.308`), connecting environment-based lexical closure
evaluation to Plotkin's (1975) call-by-value substitution semantics `λ_v`.

## Contents

1. **Source-Level Lexical Closure Values (`SVal`, `SEnv`) & Closedness:**
   - Semantic values `SVal` (`sNat n`, `sClos body env`, `sRecClos body env`) independent of
     bytecode compilation strategy (`compile` vs. `compileTail`), with structural `DecidableEq`
     and mutual closedness predicates `SVal.Closed` / `SEnv.Closed`.
2. **Closed-Value Simultaneous Substitution (`substEnvFrom`, `substEnv`, `subst0`, `subst2`):**
   - Capture-free simultaneous substitution of closed syntactic values into de Bruijn `AE` terms,
     with the key composition identity `substEnvFrom_append`:
     `substEnvFrom d ρ₁ (substEnvFrom (d + ρ₁.length) ρ₂ e) = substEnvFrom d (ρ₁ ++ ρ₂) e`
     whenever every entry of `ρ₂` is closed.
3. **Closure Unfolding / Realization (`unfoldVal`, `unfoldEnv`):**
   - Maps every semantic lexical closure `v : SVal` to its closed syntactic realization
     `unfoldVal v : AE` by substituting the unfolded lexical environment under the closure's
     binder(s), preserving closedness (`unfoldVal_closed`) and syntactic value status
     (`unfoldVal_isSubstVal`).
4. **Environment Big-Step (`EvalEnv`) & Substitution Big-Step (`EvalSubst`) Semantics:**
   - Deterministic call-by-value big-step operational semantics both with explicit lexical
     environments (`EvalEnv`, `evalEnv_det`, `evalEnv_closed`) and with substitution
     (`EvalSubst`, `evalSubst_det`, `evalSubst_closed`).
5. **Flagship Theorem 1 (`landin64_env_subst_iff`, `landin64_flagship_env_closure_equivalence`):**
   - Exact bidirectional equivalence for every closed `AE` term `e`:
     `(∃ v, EvalEnv [] e v ∧ unfoldVal v = u) ↔ EvalSubst e u`,
     specializing on natural numbers to `EvalEnv [] e (.sNat n) ↔ EvalSubst e (.nat n)`.
   - Static/lexical scope invariance (`lexical_closure_captures_def_env`) plus explicit
     separation against dynamic scoping on both de Bruijn `AE` (`EvalDynEnv`) and named-variable
     `NamedAE` (`EvalNamedLex` vs. `EvalNamedDyn`) via
     `let x = 1 in let f = λ y. x + y in let x = 10 in f 5` (`6` vs. `15`, `6 ≠ 15`).

## Prior Art Credit

- Environment-based lexical closures originate in P. J. Landin (1964), *"The Mechanical Evaluation
  of Expressions"*, `doi:10.1093/comjnl/6.4.308`. Call-by-value substitution semantics (`λ_v`) was
  codified by G. D. Plotkin (1975), *"Call-by-name, call-by-value and the λ-calculus"*. Closure
  realization and environment-vs.-substitution equivalence have extensive mechanizations across
  Coq, Isabelle/HOL, and Lean (e.g. Leroy's CompCert/ZINC lineage, Danvy's functional
  correspondence, and Coq/Isabelle SECD developments).
-/

namespace PNP.Landin64EnvironmentClosureCore

open PNP.Landin64SECDMachineCore

/-! ## Section 1: Semantic Lexical Closures (`SVal`, `SEnv`) and Closedness -/

/-- Source-level semantic values for call-by-value environment evaluation:
natural numbers, lexical closures `sClos body env` pairing an `AE` body with its definition-time
lexical environment, and recursive lexical closures `sRecClos body env`. -/
inductive SVal : Type where
  -- Natural-number semantic value.
  | sNat (n : Nat) : SVal
  -- Non-recursive lexical closure `(body, env)`.
  | sClos (body : AE) (env : List SVal) : SVal
  -- Recursive lexical closure `(body, env)` for `fix` expressions.
  | sRecClos (body : AE) (env : List SVal) : SVal

/-- Semantic lexical environment mapping de Bruijn indices to `SVal` entries. -/
abbrev SEnv := List SVal

mutual
  /-- Structural Boolean equality on semantic values `SVal`. -/
  def SVal.beq : SVal → SVal → Bool
    | .sNat n₁, .sNat n₂ => n₁ == n₂
    | .sClos b₁ e₁, .sClos b₂ e₂ => (b₁ == b₂) && svalListBeq e₁ e₂
    | .sRecClos b₁ e₁, .sRecClos b₂ e₂ => (b₁ == b₂) && svalListBeq e₁ e₂
    | _, _ => false

  /-- Structural Boolean equality on semantic environments `List SVal`. -/
  def svalListBeq : List SVal → List SVal → Bool
    | [], [] => true
    | v₁ :: vs₁, v₂ :: vs₂ => SVal.beq v₁ v₂ && svalListBeq vs₁ vs₂
    | _, _ => false
end

mutual
  /-- Correctness of `SVal.beq` with respect to propositional equality. -/
  theorem SVal.beq_iff_eq : ∀ v₁ v₂ : SVal, SVal.beq v₁ v₂ = true ↔ v₁ = v₂
    | .sNat n₁, .sNat n₂ => by simp [SVal.beq]
    | .sNat _, .sClos _ _ => by simp [SVal.beq]
    | .sNat _, .sRecClos _ _ => by simp [SVal.beq]
    | .sClos _ _, .sNat _ => by simp [SVal.beq]
    | .sClos b₁ e₁, .sClos b₂ e₂ => by
        simp only [SVal.beq, Bool.and_eq_true, beq_iff_eq, SVal.sClos.injEq]
        exact and_congr_right (fun _ => svalListBeq_iff_eq e₁ e₂)
    | .sClos _ _, .sRecClos _ _ => by simp [SVal.beq]
    | .sRecClos _ _, .sNat _ => by simp [SVal.beq]
    | .sRecClos _ _, .sClos _ _ => by simp [SVal.beq]
    | .sRecClos b₁ e₁, .sRecClos b₂ e₂ => by
        simp only [SVal.beq, Bool.and_eq_true, beq_iff_eq, SVal.sRecClos.injEq]
        exact and_congr_right (fun _ => svalListBeq_iff_eq e₁ e₂)

  /-- Correctness of `svalListBeq` with respect to list equality. -/
  theorem svalListBeq_iff_eq : ∀ e₁ e₂ : List SVal, svalListBeq e₁ e₂ = true ↔ e₁ = e₂
    | [], [] => by simp [svalListBeq]
    | [], _ :: _ => by simp [svalListBeq]
    | _ :: _, [] => by simp [svalListBeq]
    | v₁ :: vs₁, v₂ :: vs₂ => by
        simp only [svalListBeq, Bool.and_eq_true, List.cons.injEq]
        exact and_congr (SVal.beq_iff_eq v₁ v₂) (svalListBeq_iff_eq vs₁ vs₂)
end

/-- Decidable equality instance on `SVal` certified by `SVal.beq_iff_eq`. -/
instance : DecidableEq SVal := fun v₁ v₂ =>
  if h : SVal.beq v₁ v₂ = true then
    isTrue ((SVal.beq_iff_eq v₁ v₂).mp h)
  else
    isFalse (fun heq => h ((SVal.beq_iff_eq v₁ v₂).mpr heq))

mutual
  /-- Closedness invariant on semantic values: every closure body is well-scoped under its
  captured lexical environment plus its binder(s), and every captured environment entry is
  recursively closed. -/
  def SVal.Closed : SVal → Prop
    | .sNat _ => True
    | .sClos body env => body.WellScoped (env.length + 1) ∧ SEnv.Closed env
    | .sRecClos body env => body.WellScoped (env.length + 2) ∧ SEnv.Closed env

  /-- Closedness invariant on semantic environments: every entry is closed. -/
  def SEnv.Closed : List SVal → Prop
    | [] => True
    | v :: vs => v.Closed ∧ SEnv.Closed vs
end

/-- Every entry looked up in a closed semantic environment is closed. -/
theorem SEnv.Closed.getElem?_closed {E : SEnv} (hE : SEnv.Closed E) {k : Nat} {v : SVal}
    (hl : E[k]? = some v) : v.Closed := by
  induction E generalizing k with
  | nil => simp at hl
  | cons w ws ih =>
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hl
          subst hl
          exact hE.1
      | succ k' =>
          simp only [List.getElem?_cons_succ] at hl
          exact ih hE.2 hl

/-! ## Section 2: Capture-Free Simultaneous Substitution of Closed Values -/

/-- Simultaneous substitution of a list `ρ` of closed `AE` values starting at de Bruijn depth `d`:
variables `< d` are bound locally and left untouched; variables `k ≥ d` with `ρ[k - d]? = some u`
are replaced by `u` (no shifting needed when every `u ∈ ρ` is closed). -/
def substEnvFrom (d : Nat) (ρ : List AE) : AE → AE
  | .var k =>
      if k < d then .var k
      else
        match ρ[k - d]? with
        | some u => u
        | none => .var k
  | .nat n => .nat n
  | .add e₁ e₂ => .add (substEnvFrom d ρ e₁) (substEnvFrom d ρ e₂)
  | .sub e₁ e₂ => .sub (substEnvFrom d ρ e₁) (substEnvFrom d ρ e₂)
  | .ifZero c t f =>
      .ifZero (substEnvFrom d ρ c) (substEnvFrom d ρ t) (substEnvFrom d ρ f)
  | .lam body => .lam (substEnvFrom (d + 1) ρ body)
  | .app fn arg => .app (substEnvFrom d ρ fn) (substEnvFrom d ρ arg)
  | .letIn rhs body => .letIn (substEnvFrom d ρ rhs) (substEnvFrom (d + 1) ρ body)
  | .fix body => .fix (substEnvFrom (d + 2) ρ body)

/-- Top-level simultaneous substitution of environment `ρ` starting at index `0`. -/
def substEnv (ρ : List AE) (e : AE) : AE :=
  substEnvFrom 0 ρ e

/-- Single closed-value substitution for de Bruijn index `0`. -/
def subst0 (v : AE) (e : AE) : AE :=
  substEnvFrom 0 [v] e

/-- Simultaneous closed-value substitution for de Bruijn indices `0` (argument) and `1`
(recursive self-reference in `fix`). -/
def subst2 (v₀ v₁ : AE) (e : AE) : AE :=
  substEnvFrom 0 [v₀, v₁] e

/-- Substituting an empty environment leaves every expression unchanged. -/
theorem substEnvFrom_nil (d : Nat) (e : AE) : substEnvFrom d [] e = e := by
  induction e generalizing d with
  | var k =>
      simp only [substEnvFrom, List.getElem?_nil]
      split <;> rfl
  | nat _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [substEnvFrom, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ => simp [substEnvFrom, ih₁, ih₂]
  | ifZero c t f ihc iht ihf => simp [substEnvFrom, ihc, iht, ihf]
  | lam body ih => simp [substEnvFrom, ih]
  | app fn arg ihf iha => simp [substEnvFrom, ihf, iha]
  | letIn rhs body ihr ihb => simp [substEnvFrom, ihr, ihb]
  | fix body ih => simp [substEnvFrom, ih]

/-- Top-level `substEnv []` is the identity function on `AE`. -/
theorem substEnv_nil (e : AE) : substEnv [] e = e :=
  substEnvFrom_nil 0 e

/-- A term already well-scoped at depth `d` is fixed by `substEnvFrom d ρ`. -/
theorem substEnvFrom_wellScoped_eq {d : Nat} {e : AE} (hws : e.WellScoped d) (ρ : List AE) :
    substEnvFrom d ρ e = e := by
  induction e generalizing d with
  | var k =>
      simp only [AE.WellScoped] at hws
      simp [substEnvFrom, hws]
  | nat _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [substEnvFrom, ih₁ hws.1, ih₂ hws.2]
  | sub e₁ e₂ ih₁ ih₂ => simp [substEnvFrom, ih₁ hws.1, ih₂ hws.2]
  | ifZero c t f ihc iht ihf => simp [substEnvFrom, ihc hws.1, iht hws.2.1, ihf hws.2.2]
  | lam body ih => simp [substEnvFrom, ih hws]
  | app fn arg ihf iha => simp [substEnvFrom, ihf hws.1, iha hws.2]
  | letIn rhs body ihr ihb => simp [substEnvFrom, ihr hws.1, ihb hws.2]
  | fix body ih => simp [substEnvFrom, ih hws]

/-- Closed terms are invariant under `substEnvFrom d ρ` for any depth `d` and environment `ρ`. -/
theorem substEnvFrom_closed {e : AE} (hc : e.Closed) (d : Nat) (ρ : List AE) :
    substEnvFrom d ρ e = e :=
  substEnvFrom_wellScoped_eq (hc.mono (Nat.zero_le d)) ρ

/-- Substituting a closed-value environment `ρ` reduces scope depth from `d + ρ.length` to `d`. -/
theorem substEnvFrom_wellScoped {d : Nat} {ρ : List AE} (hρ : ∀ u ∈ ρ, u.Closed)
    {e : AE} (hws : e.WellScoped (d + ρ.length)) :
    (substEnvFrom d ρ e).WellScoped d := by
  induction e generalizing d with
  | var k =>
      simp only [AE.WellScoped] at hws
      simp only [substEnvFrom]
      by_cases hlt : k < d
      · simp [hlt, AE.WellScoped]
      · simp only [hlt, ↓reduceIte]
        have hidx : k - d < ρ.length := by omega
        have hget : ρ[k - d]? = some ρ[k - d] := List.getElem?_eq_getElem hidx
        rw [hget]
        have hmem : ρ[k - d] ∈ ρ := List.getElem_mem hidx
        exact (hρ _ hmem).mono (Nat.zero_le d)
  | nat _ => trivial
  | add e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ hws.1, ih₂ hws.2⟩
  | sub e₁ e₂ ih₁ ih₂ => exact ⟨ih₁ hws.1, ih₂ hws.2⟩
  | ifZero c t f ihc iht ihf => exact ⟨ihc hws.1, iht hws.2.1, ihf hws.2.2⟩
  | lam body ih =>
      simp only [substEnvFrom, AE.WellScoped]
      have hws' : body.WellScoped ((d + 1) + ρ.length) := by
        have heq : (d + 1) + ρ.length = (d + ρ.length) + 1 := by omega
        rw [heq]
        exact hws
      exact ih hws'
  | app fn arg ihf iha => exact ⟨ihf hws.1, iha hws.2⟩
  | letIn rhs body ihr ihb =>
      simp only [substEnvFrom, AE.WellScoped]
      refine ⟨ihr hws.1, ?_⟩
      have hws' : body.WellScoped ((d + 1) + ρ.length) := by
        have heq : (d + 1) + ρ.length = (d + ρ.length) + 1 := by omega
        rw [heq]
        exact hws.2
      exact ihb hws'
  | fix body ih =>
      simp only [substEnvFrom, AE.WellScoped]
      have hws' : body.WellScoped ((d + 2) + ρ.length) := by
        have heq : (d + 2) + ρ.length = (d + ρ.length) + 2 := by omega
        rw [heq]
        exact hws
      exact ih hws'

/-- Composition law for closed-value environment substitution: substituting `ρ₂` above depth
`d + ρ₁.length` and then `ρ₁` at depth `d` equals simultaneous substitution of `ρ₁ ++ ρ₂` at
depth `d`, provided every entry of `ρ₂` is closed. -/
theorem substEnvFrom_append {ρ₁ ρ₂ : List AE} (hρ₂ : ∀ u ∈ ρ₂, u.Closed) (d : Nat) (e : AE) :
    substEnvFrom d ρ₁ (substEnvFrom (d + ρ₁.length) ρ₂ e) =
      substEnvFrom d (ρ₁ ++ ρ₂) e := by
  induction e generalizing d with
  | var k =>
      simp only [substEnvFrom]
      by_cases hlt1 : k < d
      · have hlt2 : k < d + ρ₁.length := by omega
        simp [hlt1, hlt2, substEnvFrom]
      · by_cases hlt2 : k < d + ρ₁.length
        · have hsub : k - d < ρ₁.length := by omega
          simp only [hlt2, ↓reduceIte, substEnvFrom, hlt1]
          rw [List.getElem?_append_left hsub]
        · simp only [hlt2, ↓reduceIte, hlt1]
          have hge : ρ₁.length ≤ k - d := by omega
          have hidx : k - d - ρ₁.length = k - (d + ρ₁.length) := by omega
          rw [List.getElem?_append_right hge, hidx]
          cases hget : ρ₂[k - (d + ρ₁.length)]? with
          | none =>
              have hnone : ρ₁[k - d]? = none := List.getElem?_eq_none hge
              simp [substEnvFrom, hlt1, hnone]
          | some u =>
              have hmem : u ∈ ρ₂ := List.mem_of_getElem? hget
              exact substEnvFrom_closed (hρ₂ u hmem) d ρ₁
  | nat _ => rfl
  | add e₁ e₂ ih₁ ih₂ => simp [substEnvFrom, ih₁, ih₂]
  | sub e₁ e₂ ih₁ ih₂ => simp [substEnvFrom, ih₁, ih₂]
  | ifZero c t f ihc iht ihf => simp [substEnvFrom, ihc, iht, ihf]
  | lam body ih =>
      simp only [substEnvFrom]
      have heq : (d + ρ₁.length) + 1 = (d + 1) + ρ₁.length := by omega
      rw [heq, ih (d + 1)]
  | app fn arg ihf iha => simp [substEnvFrom, ihf, iha]
  | letIn rhs body ihr ihb =>
      simp only [substEnvFrom]
      have heq : (d + ρ₁.length) + 1 = (d + 1) + ρ₁.length := by omega
      rw [ihr d, heq, ihb (d + 1)]
  | fix body ih =>
      simp only [substEnvFrom]
      have heq : (d + ρ₁.length) + 2 = (d + 2) + ρ₁.length := by omega
      rw [heq, ih (d + 2)]

/-- Specialization of `substEnvFrom_append` for single-argument `β`-application of a closure. -/
theorem subst0_substEnvFrom_one {v : AE} {ρ : List AE} (hρ : ∀ u ∈ ρ, u.Closed) (e : AE) :
    subst0 v (substEnvFrom 1 ρ e) = substEnv (v :: ρ) e := by
  simpa [subst0, substEnv] using substEnvFrom_append (ρ₁ := [v]) (ρ₂ := ρ) hρ 0 e

/-- Specialization of `substEnvFrom_append` for recursive `fix`-closure application. -/
theorem subst2_substEnvFrom_two {v₀ v₁ : AE} {ρ : List AE} (hρ : ∀ u ∈ ρ, u.Closed) (e : AE) :
    subst2 v₀ v₁ (substEnvFrom 2 ρ e) = substEnv (v₀ :: v₁ :: ρ) e := by
  simpa [subst2, substEnv] using substEnvFrom_append (ρ₁ := [v₀, v₁]) (ρ₂ := ρ) hρ 0 e

/-! ## Section 3: Closure Unfolding / Realization (`unfoldVal`) -/

mutual
  /-- Unfold a lexical semantic value `SVal` into its closed syntactic `AE` value by substituting
  its captured lexical environment into the closure body. -/
  def unfoldVal : SVal → AE
    | .sNat n => .nat n
    | .sClos body env => .lam (substEnvFrom 1 (unfoldEnv env) body)
    | .sRecClos body env => .fix (substEnvFrom 2 (unfoldEnv env) body)

  /-- Unfold every value in a semantic environment `SEnv` to a list of `AE` values. -/
  def unfoldEnv : SEnv → List AE
    | [] => []
    | v :: vs => unfoldVal v :: unfoldEnv vs
end

/-- `unfoldEnv` agrees extensionally with `List.map unfoldVal`. -/
theorem unfoldEnv_eq_map (E : SEnv) : unfoldEnv E = E.map unfoldVal := by
  induction E with
  | nil => rfl
  | cons v vs ih => simp [unfoldEnv, ih]

/-- `unfoldEnv` preserves environment length. -/
theorem unfoldEnv_length (E : SEnv) : (unfoldEnv E).length = E.length := by
  rw [unfoldEnv_eq_map, List.length_map]

/-- Indexing into `unfoldEnv E` maps `unfoldVal` over `E[k]?`. -/
theorem unfoldEnv_getElem? (E : SEnv) (k : Nat) :
    (unfoldEnv E)[k]? = (E[k]?).map unfoldVal := by
  rw [unfoldEnv_eq_map, List.getElem?_map]

/-- Predicate characterizing syntactic call-by-value results in `AE`: natural literals,
`λ`-abstractions, and `fix`-abstractions. -/
def IsSubstVal : AE → Prop
  | .nat _ => True
  | .lam _ => True
  | .fix _ => True
  | _ => False

/-- Unfolding any semantic value `SVal` always produces a syntactic CBV value. -/
theorem unfoldVal_isSubstVal (v : SVal) : IsSubstVal (unfoldVal v) := by
  cases v <;> trivial

mutual
  /-- Unfolding a closed semantic value produces a closed `AE` term. -/
  theorem unfoldVal_closed : ∀ {v : SVal}, v.Closed → (unfoldVal v).Closed
    | .sNat _, _ => trivial
    | .sClos body env, h => by
        simp only [SVal.Closed] at h
        simp only [unfoldVal, AE.Closed, AE.WellScoped]
        have hlen : 1 + (unfoldEnv env).length = env.length + 1 := by
          rw [unfoldEnv_length]; omega
        exact substEnvFrom_wellScoped (unfoldEnv_closed h.2) (hlen ▸ h.1)
    | .sRecClos body env, h => by
        simp only [SVal.Closed] at h
        simp only [unfoldVal, AE.Closed, AE.WellScoped]
        have hlen : 2 + (unfoldEnv env).length = env.length + 2 := by
          rw [unfoldEnv_length]; omega
        exact substEnvFrom_wellScoped (unfoldEnv_closed h.2) (hlen ▸ h.1)

  /-- Unfolding a closed semantic environment yields a list of closed `AE` terms. -/
  theorem unfoldEnv_closed : ∀ {E : SEnv}, SEnv.Closed E → ∀ u ∈ unfoldEnv E, u.Closed
    | [], _, _, hu => by cases hu
    | v :: vs, h, u, hu => by
        simp only [unfoldEnv, List.mem_cons] at hu
        cases hu with
        | inl heq =>
            subst heq
            exact unfoldVal_closed h.1
        | inr hmem =>
            exact unfoldEnv_closed h.2 u hmem
end

/-! ## Section 4: Environment Big-Step Semantics (`EvalEnv`) -/

/-- Call-by-value big-step operational semantics `EvalEnv E e v` with explicit lexical
environments and closures (Landin 1964). -/
inductive EvalEnv : SEnv → AE → SVal → Prop where
  -- Lexical variable lookup in the current environment `E`.
  | var {E : SEnv} {k : Nat} {v : SVal} :
      E[k]? = some v → EvalEnv E (.var k) v
  -- Natural-number literal evaluation.
  | nat (E : SEnv) (n : Nat) :
      EvalEnv E (.nat n) (.sNat n)
  -- Call-by-value left-to-right addition.
  | add {E : SEnv} {e₁ e₂ : AE} {n₁ n₂ : Nat} :
      EvalEnv E e₁ (.sNat n₁) →
      EvalEnv E e₂ (.sNat n₂) →
      EvalEnv E (.add e₁ e₂) (.sNat (n₁ + n₂))
  -- Call-by-value left-to-right truncating subtraction.
  | sub {E : SEnv} {e₁ e₂ : AE} {n₁ n₂ : Nat} :
      EvalEnv E e₁ (.sNat n₁) →
      EvalEnv E e₂ (.sNat n₂) →
      EvalEnv E (.sub e₁ e₂) (.sNat (n₁ - n₂))
  -- Zero branch of `ifZero`.
  | ifZero_true {E : SEnv} {c t f : AE} {v : SVal} :
      EvalEnv E c (.sNat 0) →
      EvalEnv E t v →
      EvalEnv E (.ifZero c t f) v
  -- Non-zero branch of `ifZero`.
  | ifZero_false {E : SEnv} {c t f : AE} {n : Nat} {v : SVal} :
      EvalEnv E c (.sNat (n + 1)) →
      EvalEnv E f v →
      EvalEnv E (.ifZero c t f) v
  -- Lexical closure construction capturing definition-time environment `E`.
  | lam (E : SEnv) (body : AE) :
      EvalEnv E (.lam body) (.sClos body E)
  -- Recursive lexical closure construction capturing definition-time environment `E`.
  | fix (E : SEnv) (body : AE) :
      EvalEnv E (.fix body) (.sRecClos body E)
  -- Application of a lexical closure: evaluate `body` in `va :: E'` (NOT call-site `E`!).
  | app_clos {E E' : SEnv} {fn arg body : AE} {va vr : SVal} :
      EvalEnv E fn (.sClos body E') →
      EvalEnv E arg va →
      EvalEnv (va :: E') body vr →
      EvalEnv E (.app fn arg) vr
  -- Application of a recursive closure: bind argument at `0` and self-closure at `1`.
  | app_rec {E E' : SEnv} {fn arg body : AE} {va vr : SVal} :
      EvalEnv E fn (.sRecClos body E') →
      EvalEnv E arg va →
      EvalEnv (va :: .sRecClos body E' :: E') body vr →
      EvalEnv E (.app fn arg) vr
  -- Call-by-value `let`-binding extending `E` with the evaluated `rhs`.
  | letIn {E : SEnv} {rhs body : AE} {vrhs vr : SVal} :
      EvalEnv E rhs vrhs →
      EvalEnv (vrhs :: E) body vr →
      EvalEnv E (.letIn rhs body) vr

/-- **Determinism of `EvalEnv`:** environment-based CBV evaluation produces at most one value. -/
theorem evalEnv_det {E : SEnv} {e : AE} {v₁ v₂ : SVal}
    (h₁ : EvalEnv E e v₁) (h₂ : EvalEnv E e v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | var hl₁ =>
      cases h₂ with
      | var hl₂ =>
          rw [hl₁] at hl₂
          exact Option.some.inj hl₂
  | nat _ _ =>
      cases h₂
      rfl
  | add _ _ ih₁ ih₂ =>
      cases h₂ with
      | add h₂₁ h₂₂ =>
          have heq₁ := ih₁ h₂₁
          have heq₂ := ih₂ h₂₂
          cases heq₁
          cases heq₂
          rfl
  | sub _ _ ih₁ ih₂ =>
      cases h₂ with
      | sub h₂₁ h₂₂ =>
          have heq₁ := ih₁ h₂₁
          have heq₂ := ih₂ h₂₂
          cases heq₁
          cases heq₂
          rfl
  | ifZero_true _ _ ihc iht =>
      cases h₂ with
      | ifZero_true _ ht₂ => exact iht ht₂
      | ifZero_false hc₂ _ =>
          have hcontra := ihc hc₂
          cases hcontra
  | ifZero_false _ _ ihc ihf =>
      cases h₂ with
      | ifZero_true hc₂ _ =>
          have hcontra := ihc hc₂
          cases hcontra
      | ifZero_false _ hf₂ => exact ihf hf₂
  | lam _ _ =>
      cases h₂
      rfl
  | fix _ _ =>
      cases h₂
      rfl
  | app_clos _ _ _ ihf iha ihb =>
      cases h₂ with
      | app_clos hf₂ ha₂ hb₂ =>
          have heqf := ihf hf₂
          have heqa := iha ha₂
          cases heqf
          cases heqa
          exact ihb hb₂
      | app_rec hf₂ _ _ =>
          have hcontra := ihf hf₂
          cases hcontra
  | app_rec _ _ _ ihf iha ihb =>
      cases h₂ with
      | app_clos hf₂ _ _ =>
          have hcontra := ihf hf₂
          cases hcontra
      | app_rec hf₂ ha₂ hb₂ =>
          have heqf := ihf hf₂
          have heqa := iha ha₂
          cases heqf
          cases heqa
          exact ihb hb₂
  | letIn _ _ ihr ihb =>
      cases h₂ with
      | letIn hr₂ hb₂ =>
          have heqr := ihr hr₂
          cases heqr
          exact ihb hb₂

/-- `EvalEnv` preserves closedness: evaluating a well-scoped term in a closed environment
always yields a closed semantic value. -/
theorem evalEnv_closed {E : SEnv} {e : AE} {v : SVal}
    (hE : SEnv.Closed E) (hws : e.WellScoped E.length) (heval : EvalEnv E e v) : v.Closed := by
  induction heval with
  | var hl => exact SEnv.Closed.getElem?_closed hE hl
  | nat _ _ => trivial
  | add _ _ _ _ => trivial
  | sub _ _ _ _ => trivial
  | ifZero_true _ _ _ iht => exact iht hE hws.2.1
  | ifZero_false _ _ _ ihf => exact ihf hE hws.2.2
  | lam _ _ => exact ⟨hws, hE⟩
  | fix _ _ => exact ⟨hws, hE⟩
  | app_clos _ _ _ ihf iha ihb =>
      have hclos := ihf hE hws.1
      have hva := iha hE hws.2
      exact ihb ⟨hva, hclos.2⟩ hclos.1
  | app_rec _ _ _ ihf iha ihb =>
      have hrec := ihf hE hws.1
      have hva := iha hE hws.2
      exact ihb ⟨hva, hrec, hrec.2⟩ hrec.1
  | letIn _ _ ihr ihb =>
      have hvrhs := ihr hE hws.1
      exact ihb ⟨hvrhs, hE⟩ hws.2

/-! ## Section 5: Substitution-Based CBV Big-Step Semantics (`EvalSubst`) -/

/-- Substitution-based call-by-value big-step operational semantics `EvalSubst e v`
(Plotkin 1975 `λ_v` extended with natural arithmetic, `ifZero`, `letIn`, and `fix`). -/
inductive EvalSubst : AE → AE → Prop where
  -- Natural-number literals are values.
  | nat (n : Nat) : EvalSubst (.nat n) (.nat n)
  -- `λ`-abstractions are values.
  | lam (body : AE) : EvalSubst (.lam body) (.lam body)
  -- `fix`-abstractions are values.
  | fix (body : AE) : EvalSubst (.fix body) (.fix body)
  -- Addition of evaluated natural numbers.
  | add {e₁ e₂ : AE} {n₁ n₂ : Nat} :
      EvalSubst e₁ (.nat n₁) →
      EvalSubst e₂ (.nat n₂) →
      EvalSubst (.add e₁ e₂) (.nat (n₁ + n₂))
  -- Truncating subtraction of evaluated natural numbers.
  | sub {e₁ e₂ : AE} {n₁ n₂ : Nat} :
      EvalSubst e₁ (.nat n₁) →
      EvalSubst e₂ (.nat n₂) →
      EvalSubst (.sub e₁ e₂) (.nat (n₁ - n₂))
  -- Zero branch of `ifZero`.
  | ifZero_true {c t f v : AE} :
      EvalSubst c (.nat 0) →
      EvalSubst t v →
      EvalSubst (.ifZero c t f) v
  -- Non-zero branch of `ifZero`.
  | ifZero_false {c t f v : AE} {n : Nat} :
      EvalSubst c (.nat (n + 1)) →
      EvalSubst f v →
      EvalSubst (.ifZero c t f) v
  -- Call-by-value `β`-application substituting argument value `va` into `body`.
  | app_lam {fn arg body va vr : AE} :
      EvalSubst fn (.lam body) →
      EvalSubst arg va →
      EvalSubst (subst0 va body) vr →
      EvalSubst (.app fn arg) vr
  -- Call-by-value recursive application substituting argument `va` at `0` and `fix body` at `1`.
  | app_fix {fn arg body va vr : AE} :
      EvalSubst fn (.fix body) →
      EvalSubst arg va →
      EvalSubst (subst2 va (.fix body) body) vr →
      EvalSubst (.app fn arg) vr
  -- Call-by-value `let`-binding substituting evaluated `vrhs` into `body`.
  | letIn {rhs body vrhs vr : AE} :
      EvalSubst rhs vrhs →
      EvalSubst (subst0 vrhs body) vr →
      EvalSubst (.letIn rhs body) vr

/-- Every syntactic CBV value evaluates to itself under `EvalSubst`. -/
theorem evalSubst_of_isSubstVal {v : AE} (hv : IsSubstVal v) : EvalSubst v v := by
  cases v with
  | nat n => exact .nat n
  | lam b => exact .lam b
  | fix b => exact .fix b
  | var _ | add _ _ | sub _ _ | ifZero _ _ _ | app _ _ | letIn _ _ => cases hv

/-- A syntactic CBV value can only evaluate to itself under `EvalSubst`. -/
theorem evalSubst_isSubstVal_eq {v u : AE} (hv : IsSubstVal v) (h : EvalSubst v u) : u = v := by
  cases v with
  | nat _ => cases h; rfl
  | lam _ => cases h; rfl
  | fix _ => cases h; rfl
  | var _ | add _ _ | sub _ _ | ifZero _ _ _ | app _ _ | letIn _ _ => cases hv

/-- Every result produced by `EvalSubst` is a syntactic CBV value. -/
theorem evalSubst_produces_val {e v : AE} (h : EvalSubst e v) : IsSubstVal v := by
  induction h with
  | nat _ => trivial
  | lam _ => trivial
  | fix _ => trivial
  | add _ _ _ _ => trivial
  | sub _ _ _ _ => trivial
  | ifZero_true _ _ _ iht => exact iht
  | ifZero_false _ _ _ ihf => exact ihf
  | app_lam _ _ _ _ _ ihb => exact ihb
  | app_fix _ _ _ _ _ ihb => exact ihb
  | letIn _ _ _ ihb => exact ihb

/-- **Determinism of `EvalSubst`:** substitution-based CBV evaluation produces at most one value. -/
theorem evalSubst_det {e v₁ v₂ : AE}
    (h₁ : EvalSubst e v₁) (h₂ : EvalSubst e v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | nat _ => cases h₂; rfl
  | lam _ => cases h₂; rfl
  | fix _ => cases h₂; rfl
  | add _ _ ih₁ ih₂ =>
      cases h₂ with
      | add h₂₁ h₂₂ =>
          have heq₁ := ih₁ h₂₁
          have heq₂ := ih₂ h₂₂
          cases heq₁
          cases heq₂
          rfl
  | sub _ _ ih₁ ih₂ =>
      cases h₂ with
      | sub h₂₁ h₂₂ =>
          have heq₁ := ih₁ h₂₁
          have heq₂ := ih₂ h₂₂
          cases heq₁
          cases heq₂
          rfl
  | ifZero_true _ _ ihc iht =>
      cases h₂ with
      | ifZero_true _ ht₂ => exact iht ht₂
      | ifZero_false hc₂ _ =>
          have hcontra := ihc hc₂
          cases hcontra
  | ifZero_false _ _ ihc ihf =>
      cases h₂ with
      | ifZero_true hc₂ _ =>
          have hcontra := ihc hc₂
          cases hcontra
      | ifZero_false _ hf₂ => exact ihf hf₂
  | app_lam _ _ _ ihf iha ihb =>
      cases h₂ with
      | app_lam hf₂ ha₂ hb₂ =>
          have heqf := ihf hf₂
          have heqa := iha ha₂
          cases heqf
          cases heqa
          exact ihb hb₂
      | app_fix hf₂ _ _ =>
          have hcontra := ihf hf₂
          cases hcontra
  | app_fix _ _ _ ihf iha ihb =>
      cases h₂ with
      | app_lam hf₂ _ _ =>
          have hcontra := ihf hf₂
          cases hcontra
      | app_fix hf₂ ha₂ hb₂ =>
          have heqf := ihf hf₂
          have heqa := iha ha₂
          cases heqf
          cases heqa
          exact ihb hb₂
  | letIn _ _ ihr ihb =>
      cases h₂ with
      | letIn hr₂ hb₂ =>
          have heqr := ihr hr₂
          cases heqr
          exact ihb hb₂

/-- `EvalSubst` preserves closedness: evaluating a closed `AE` term yields a closed value. -/
theorem evalSubst_closed {e v : AE} (hc : e.Closed) (h : EvalSubst e v) : v.Closed := by
  induction h with
  | nat _ => trivial
  | lam _ => exact hc
  | fix _ => exact hc
  | add _ _ _ _ => trivial
  | sub _ _ _ _ => trivial
  | ifZero_true _ _ _ iht => exact iht hc.2.1
  | ifZero_false _ _ _ ihf => exact ihf hc.2.2
  | @app_lam fn arg body va vr _ _ _ ihf iha ihb =>
      have hlam : (AE.lam body).Closed := ihf hc.1
      have hva : va.Closed := iha hc.2
      have hbody : (subst0 va body).Closed :=
        substEnvFrom_wellScoped (d := 0) (ρ := [va])
          (fun u hu => by simp at hu; subst hu; exact hva)
          (by simpa [AE.Closed, AE.WellScoped] using hlam)
      exact ihb hbody
  | @app_fix fn arg body va vr _ _ _ ihf iha ihb =>
      have hfix : (AE.fix body).Closed := ihf hc.1
      have hva : va.Closed := iha hc.2
      have hbody : (subst2 va (.fix body) body).Closed :=
        substEnvFrom_wellScoped (d := 0) (ρ := [va, .fix body])
          (fun u hu => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
            rcases hu with rfl | rfl
            · exact hva
            · exact hfix)
          (by simpa [AE.Closed, AE.WellScoped] using hfix)
      exact ihb hbody
  | @letIn rhs body vrhs vr _ _ ihr ihb =>
      have hvrhs : vrhs.Closed := ihr hc.1
      have hbody : (subst0 vrhs body).Closed :=
        substEnvFrom_wellScoped (d := 0) (ρ := [vrhs])
          (fun u hu => by simp at hu; subst hu; exact hvrhs)
          (by simpa [AE.Closed, AE.WellScoped] using hc.2)
      exact ihb hbody

/-! ## Section 6: Flagship Theorem 1 — Environment vs. Substitution CBV Equivalence -/

/-- **Forward Soundness (Generalized):** any `EvalEnv E e v` derivation in a closed lexical
environment `E` for a well-scoped expression `e` unfolds to a valid substitution derivation
`EvalSubst (substEnv (unfoldEnv E) e) (unfoldVal v)`. -/
theorem evalEnv_to_evalSubst_gen {E : SEnv} {e : AE} {v : SVal}
    (hE : SEnv.Closed E) (hws : e.WellScoped E.length) (heval : EvalEnv E e v) :
    EvalSubst (substEnv (unfoldEnv E) e) (unfoldVal v) := by
  induction heval with
  | @var E k v hl =>
      have hget : (unfoldEnv E)[k]? = some (unfoldVal v) := by
        rw [unfoldEnv_getElem?, hl]; rfl
      simp only [substEnv, substEnvFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hget]
      exact evalSubst_of_isSubstVal (unfoldVal_isSubstVal v)
  | nat _ n =>
      exact .nat n
  | add _ _ ih₁ ih₂ =>
      exact .add (ih₁ hE hws.1) (ih₂ hE hws.2)
  | sub _ _ ih₁ ih₂ =>
      exact .sub (ih₁ hE hws.1) (ih₂ hE hws.2)
  | ifZero_true _ _ ihc iht =>
      exact .ifZero_true (ihc hE hws.1) (iht hE hws.2.1)
  | ifZero_false _ _ ihc ihf =>
      exact .ifZero_false (ihc hE hws.1) (ihf hE hws.2.2)
  | lam _ body =>
      exact .lam (substEnvFrom 1 (unfoldEnv _) body)
  | fix _ body =>
      exact .fix (substEnvFrom 2 (unfoldEnv _) body)
  | @app_clos E E' fn arg body va vr hfn harg _ ihf iha ihb =>
      have hclos : (SVal.sClos body E').Closed := evalEnv_closed hE hws.1 hfn
      have hva : va.Closed := evalEnv_closed hE hws.2 harg
      have hsf := ihf hE hws.1
      have hsa := iha hE hws.2
      have hsb := ihb ⟨hva, hclos.2⟩ hclos.1
      simp only [unfoldEnv] at hsb
      have hsub := subst0_substEnvFrom_one (v := unfoldVal va) (ρ := unfoldEnv E')
        (unfoldEnv_closed hclos.2) body
      rw [← hsub] at hsb
      exact .app_lam hsf hsa hsb
  | @app_rec E E' fn arg body va vr hfn harg _ ihf iha ihb =>
      have hrec : (SVal.sRecClos body E').Closed := evalEnv_closed hE hws.1 hfn
      have hva : va.Closed := evalEnv_closed hE hws.2 harg
      have hsf := ihf hE hws.1
      have hsa := iha hE hws.2
      have hsb := ihb ⟨hva, hrec, hrec.2⟩ hrec.1
      simp only [unfoldEnv] at hsb
      have hsub := subst2_substEnvFrom_two
        (v₀ := unfoldVal va) (v₁ := unfoldVal (.sRecClos body E'))
        (ρ := unfoldEnv E') (unfoldEnv_closed hrec.2) body
      rw [← hsub] at hsb
      exact .app_fix hsf hsa hsb
  | @letIn E rhs body vrhs vr hrhs _ ihr ihb =>
      have hvrhs : vrhs.Closed := evalEnv_closed hE hws.1 hrhs
      have hsr := ihr hE hws.1
      have hsb := ihb ⟨hvrhs, hE⟩ hws.2
      simp only [unfoldEnv] at hsb
      have hsub := subst0_substEnvFrom_one (v := unfoldVal vrhs) (ρ := unfoldEnv E)
        (unfoldEnv_closed hE) body
      rw [← hsub] at hsb
      exact .letIn hsr hsb

/-- **Backward Completeness (Generalized):** any substitution derivation
`EvalSubst (substEnv (unfoldEnv E) e) u` for a well-scoped `e` in a closed environment `E`
lifts to an exact environment derivation `EvalEnv E e v` whose unfolding equals `u`. -/
theorem evalSubst_to_evalEnv_gen {t u : AE} (hs : EvalSubst t u) :
    ∀ {E : SEnv} {e : AE},
      SEnv.Closed E → e.WellScoped E.length → substEnv (unfoldEnv E) e = t →
      ∃ v : SVal, EvalEnv E e v ∧ unfoldVal v = u := by
  induction hs with
  | nat n =>
      intro E e hE hws hteq
      cases e with
      | var k =>
          have hk : k < E.length := hws
          have hget : E[k]? = some E[k] := List.getElem?_eq_getElem hk
          have hgetU : (unfoldEnv E)[k]? = some (unfoldVal E[k]) := by
            rw [unfoldEnv_getElem?, hget]; rfl
          simp only [substEnv, substEnvFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetU]
            at hteq
          exact ⟨E[k], .var hget, hteq⟩
      | nat m =>
          simp only [substEnv, substEnvFrom, AE.nat.injEq] at hteq
          subst hteq
          exact ⟨.sNat m, .nat E m, rfl⟩
      | add _ _ | sub _ _ | ifZero _ _ _ | lam _ | app _ _ | letIn _ _ | fix _ =>
          simp [substEnv, substEnvFrom] at hteq
  | lam bodyU =>
      intro E e hE hws hteq
      cases e with
      | var k =>
          have hk : k < E.length := hws
          have hget : E[k]? = some E[k] := List.getElem?_eq_getElem hk
          have hgetU : (unfoldEnv E)[k]? = some (unfoldVal E[k]) := by
            rw [unfoldEnv_getElem?, hget]; rfl
          simp only [substEnv, substEnvFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetU]
            at hteq
          exact ⟨E[k], .var hget, hteq⟩
      | lam body =>
          simp only [substEnv, substEnvFrom] at hteq
          exact ⟨.sClos body E, .lam E body, hteq⟩
      | nat _ | add _ _ | sub _ _ | ifZero _ _ _ | app _ _ | letIn _ _ | fix _ =>
          simp [substEnv, substEnvFrom] at hteq
  | fix bodyU =>
      intro E e hE hws hteq
      cases e with
      | var k =>
          have hk : k < E.length := hws
          have hget : E[k]? = some E[k] := List.getElem?_eq_getElem hk
          have hgetU : (unfoldEnv E)[k]? = some (unfoldVal E[k]) := by
            rw [unfoldEnv_getElem?, hget]; rfl
          simp only [substEnv, substEnvFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetU]
            at hteq
          exact ⟨E[k], .var hget, hteq⟩
      | fix body =>
          simp only [substEnv, substEnvFrom] at hteq
          exact ⟨.sRecClos body E, .fix E body, hteq⟩
      | nat _ | add _ _ | sub _ _ | ifZero _ _ _ | lam _ | app _ _ | letIn _ _ =>
          simp [substEnv, substEnvFrom] at hteq
  | add _ _ ih₁ ih₂ =>
      intro E e hE hws hteq
      cases e with
      | var k =>
          have hk : k < E.length := hws
          have hget : E[k]? = some E[k] := List.getElem?_eq_getElem hk
          have hgetU : (unfoldEnv E)[k]? = some (unfoldVal E[k]) := by
            rw [unfoldEnv_getElem?, hget]; rfl
          simp only [substEnv, substEnvFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetU]
            at hteq
          have hv := unfoldVal_isSubstVal E[k]
          rw [hteq] at hv
          cases hv
      | add e₁ e₂ =>
          simp only [substEnv, substEnvFrom, AE.add.injEq] at hteq
          rcases ih₁ hE hws.1 hteq.1 with ⟨v₁, hv₁, hu₁⟩
          rcases ih₂ hE hws.2 hteq.2 with ⟨v₂, hv₂, hu₂⟩
          cases v₁ with
          | sNat m₁ =>
              cases v₂ with
              | sNat m₂ =>
                  simp only [unfoldVal, AE.nat.injEq] at hu₁ hu₂
                  subst hu₁; subst hu₂
                  exact ⟨.sNat (m₁ + m₂), .add hv₁ hv₂, rfl⟩
              | sClos _ _ | sRecClos _ _ => simp [unfoldVal] at hu₂
          | sClos _ _ | sRecClos _ _ => simp [unfoldVal] at hu₁
      | nat _ | sub _ _ | ifZero _ _ _ | lam _ | app _ _ | letIn _ _ | fix _ =>
          simp [substEnv, substEnvFrom] at hteq
  | sub _ _ ih₁ ih₂ =>
      intro E e hE hws hteq
      cases e with
      | var k =>
          have hk : k < E.length := hws
          have hget : E[k]? = some E[k] := List.getElem?_eq_getElem hk
          have hgetU : (unfoldEnv E)[k]? = some (unfoldVal E[k]) := by
            rw [unfoldEnv_getElem?, hget]; rfl
          simp only [substEnv, substEnvFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetU]
            at hteq
          have hv := unfoldVal_isSubstVal E[k]
          rw [hteq] at hv
          cases hv
      | sub e₁ e₂ =>
          simp only [substEnv, substEnvFrom, AE.sub.injEq] at hteq
          rcases ih₁ hE hws.1 hteq.1 with ⟨v₁, hv₁, hu₁⟩
          rcases ih₂ hE hws.2 hteq.2 with ⟨v₂, hv₂, hu₂⟩
          cases v₁ with
          | sNat m₁ =>
              cases v₂ with
              | sNat m₂ =>
                  simp only [unfoldVal, AE.nat.injEq] at hu₁ hu₂
                  subst hu₁; subst hu₂
                  exact ⟨.sNat (m₁ - m₂), .sub hv₁ hv₂, rfl⟩
              | sClos _ _ | sRecClos _ _ => simp [unfoldVal] at hu₂
          | sClos _ _ | sRecClos _ _ => simp [unfoldVal] at hu₁
      | nat _ | add _ _ | ifZero _ _ _ | lam _ | app _ _ | letIn _ _ | fix _ =>
          simp [substEnv, substEnvFrom] at hteq
  | ifZero_true _ _ ihc iht =>
      intro E e hE hws hteq
      cases e with
      | var k =>
          have hk : k < E.length := hws
          have hget : E[k]? = some E[k] := List.getElem?_eq_getElem hk
          have hgetU : (unfoldEnv E)[k]? = some (unfoldVal E[k]) := by
            rw [unfoldEnv_getElem?, hget]; rfl
          simp only [substEnv, substEnvFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetU]
            at hteq
          have hv := unfoldVal_isSubstVal E[k]
          rw [hteq] at hv
          cases hv
      | ifZero c t f =>
          simp only [substEnv, substEnvFrom, AE.ifZero.injEq] at hteq
          rcases ihc hE hws.1 hteq.1 with ⟨vc, hvc, huc⟩
          cases vc with
          | sNat m =>
              simp only [unfoldVal, AE.nat.injEq] at huc
              subst huc
              rcases iht hE hws.2.1 hteq.2.1 with ⟨vt, hvt, hut⟩
              exact ⟨vt, .ifZero_true hvc hvt, hut⟩
          | sClos _ _ | sRecClos _ _ => simp [unfoldVal] at huc
      | nat _ | add _ _ | sub _ _ | lam _ | app _ _ | letIn _ _ | fix _ =>
          simp [substEnv, substEnvFrom] at hteq
  | ifZero_false _ _ ihc ihf =>
      intro E e hE hws hteq
      cases e with
      | var k =>
          have hk : k < E.length := hws
          have hget : E[k]? = some E[k] := List.getElem?_eq_getElem hk
          have hgetU : (unfoldEnv E)[k]? = some (unfoldVal E[k]) := by
            rw [unfoldEnv_getElem?, hget]; rfl
          simp only [substEnv, substEnvFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetU]
            at hteq
          have hv := unfoldVal_isSubstVal E[k]
          rw [hteq] at hv
          cases hv
      | ifZero c t f =>
          simp only [substEnv, substEnvFrom, AE.ifZero.injEq] at hteq
          rcases ihc hE hws.1 hteq.1 with ⟨vc, hvc, huc⟩
          cases vc with
          | sNat m =>
              simp only [unfoldVal, AE.nat.injEq] at huc
              subst huc
              rcases ihf hE hws.2.2 hteq.2.2 with ⟨vf, hvf, huf⟩
              exact ⟨vf, .ifZero_false hvc hvf, huf⟩
          | sClos _ _ | sRecClos _ _ => simp [unfoldVal] at huc
      | nat _ | add _ _ | sub _ _ | lam _ | app _ _ | letIn _ _ | fix _ =>
          simp [substEnv, substEnvFrom] at hteq
  | @app_lam _ _ bodyS vaS _ _ _ _ ihf iha ihb =>
      intro E e hE hws hteq
      cases e with
      | var k =>
          have hk : k < E.length := hws
          have hget : E[k]? = some E[k] := List.getElem?_eq_getElem hk
          have hgetU : (unfoldEnv E)[k]? = some (unfoldVal E[k]) := by
            rw [unfoldEnv_getElem?, hget]; rfl
          simp only [substEnv, substEnvFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetU]
            at hteq
          have hv := unfoldVal_isSubstVal E[k]
          rw [hteq] at hv
          cases hv
      | app fn arg =>
          simp only [substEnv, substEnvFrom, AE.app.injEq] at hteq
          rcases ihf hE hws.1 hteq.1 with ⟨vf, hvf, huf⟩
          rcases iha hE hws.2 hteq.2 with ⟨va, hva, hua⟩
          cases vf with
          | sClos body E' =>
              have hclos : (SVal.sClos body E').Closed := evalEnv_closed hE hws.1 hvf
              have hvaC : va.Closed := evalEnv_closed hE hws.2 hva
              simp only [unfoldVal, AE.lam.injEq] at huf
              have hsubEq : substEnv (unfoldEnv (va :: E')) body = subst0 vaS bodyS := by
                simp only [unfoldEnv]
                rw [← hua, ← huf]
                exact (subst0_substEnvFrom_one (unfoldEnv_closed hclos.2) body).symm
              rcases ihb (E := va :: E') ⟨hvaC, hclos.2⟩ hclos.1 hsubEq with ⟨vr, hvr, hur⟩
              exact ⟨vr, .app_clos hvf hva hvr, hur⟩
          | sNat _ | sRecClos _ _ => simp [unfoldVal] at huf
      | nat _ | add _ _ | sub _ _ | ifZero _ _ _ | lam _ | letIn _ _ | fix _ =>
          simp [substEnv, substEnvFrom] at hteq
  | @app_fix _ _ bodyS vaS _ _ _ _ ihf iha ihb =>
      intro E e hE hws hteq
      cases e with
      | var k =>
          have hk : k < E.length := hws
          have hget : E[k]? = some E[k] := List.getElem?_eq_getElem hk
          have hgetU : (unfoldEnv E)[k]? = some (unfoldVal E[k]) := by
            rw [unfoldEnv_getElem?, hget]; rfl
          simp only [substEnv, substEnvFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetU]
            at hteq
          have hv := unfoldVal_isSubstVal E[k]
          rw [hteq] at hv
          cases hv
      | app fn arg =>
          simp only [substEnv, substEnvFrom, AE.app.injEq] at hteq
          rcases ihf hE hws.1 hteq.1 with ⟨vf, hvf, huf⟩
          rcases iha hE hws.2 hteq.2 with ⟨va, hva, hua⟩
          cases vf with
          | sRecClos body E' =>
              have hrec : (SVal.sRecClos body E').Closed := evalEnv_closed hE hws.1 hvf
              have hvaC : va.Closed := evalEnv_closed hE hws.2 hva
              have hufRaw : unfoldVal (.sRecClos body E') = AE.fix bodyS := huf
              simp only [unfoldVal, AE.fix.injEq] at huf
              have hsubEq :
                  substEnv (unfoldEnv (va :: .sRecClos body E' :: E')) body =
                    subst2 vaS (AE.fix bodyS) bodyS := by
                simp only [unfoldEnv]
                rw [← hua, ← hufRaw, ← huf]
                exact (subst2_substEnvFrom_two (unfoldEnv_closed hrec.2) body).symm
              rcases ihb (E := va :: .sRecClos body E' :: E') ⟨hvaC, hrec, hrec.2⟩ hrec.1 hsubEq
                with ⟨vr, hvr, hur⟩
              exact ⟨vr, .app_rec hvf hva hvr, hur⟩
          | sNat _ | sClos _ _ => simp [unfoldVal] at huf
      | nat _ | add _ _ | sub _ _ | ifZero _ _ _ | lam _ | letIn _ _ | fix _ =>
          simp [substEnv, substEnvFrom] at hteq
  | @letIn _ bodyS vrhsS _ _ _ ihr ihb =>
      intro E e hE hws hteq
      cases e with
      | var k =>
          have hk : k < E.length := hws
          have hget : E[k]? = some E[k] := List.getElem?_eq_getElem hk
          have hgetU : (unfoldEnv E)[k]? = some (unfoldVal E[k]) := by
            rw [unfoldEnv_getElem?, hget]; rfl
          simp only [substEnv, substEnvFrom, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, hgetU]
            at hteq
          have hv := unfoldVal_isSubstVal E[k]
          rw [hteq] at hv
          cases hv
      | letIn rhs body =>
          simp only [substEnv, substEnvFrom, AE.letIn.injEq] at hteq
          rcases ihr hE hws.1 hteq.1 with ⟨vrhs, hvrhs, hurhs⟩
          have hvrhsC : vrhs.Closed := evalEnv_closed hE hws.1 hvrhs
          have hsubEq : substEnv (unfoldEnv (vrhs :: E)) body = subst0 vrhsS bodyS := by
            simp only [unfoldEnv]
            rw [← hurhs, ← hteq.2]
            exact (subst0_substEnvFrom_one (unfoldEnv_closed hE) body).symm
          rcases ihb (E := vrhs :: E) ⟨hvrhsC, hE⟩ hws.2 hsubEq with ⟨vr, hvr, hur⟩
          exact ⟨vr, .letIn hvrhs hvr, hur⟩
      | nat _ | add _ _ | sub _ _ | ifZero _ _ _ | lam _ | app _ _ | fix _ =>
          simp [substEnv, substEnvFrom] at hteq

/-- **Forward Lexical Closure Soundness (Closed Programs):**
evaluating a closed `AE` term in the empty environment yields a closure whose unfolding is the
exact call-by-value substitution result. -/
theorem evalEnv_to_evalSubst {e : AE} {v : SVal} (hc : e.Closed) (h : EvalEnv [] e v) :
    EvalSubst e (unfoldVal v) := by
  have hs := evalEnv_to_evalSubst_gen (E := []) trivial hc h
  simpa [unfoldEnv, substEnv_nil] using hs

/-- **Backward Lexical Closure Completeness (Closed Programs):**
every call-by-value substitution evaluation of a closed `AE` term is realized by an environment
evaluation producing a lexical closure unfolding to the exact same result. -/
theorem evalSubst_to_evalEnv {e u : AE} (hc : e.Closed) (h : EvalSubst e u) :
    ∃ v : SVal, EvalEnv [] e v ∧ unfoldVal v = u :=
  evalSubst_to_evalEnv_gen h trivial hc (substEnv_nil e)

/-- **Bidirectional Environment vs. Substitution Equivalence (Full Values):**
for every closed `AE` term `e` and target syntactic value `u`, `EvalSubst e u` holds if and only
if `e` evaluates under Landin's lexical-environment semantics to a value `v` unfolding to `u`. -/
theorem landin64_env_subst_iff {e : AE} (hc : e.Closed) (u : AE) :
    (∃ v : SVal, EvalEnv [] e v ∧ unfoldVal v = u) ↔ EvalSubst e u := by
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact evalEnv_to_evalSubst hc hv
  · exact evalSubst_to_evalEnv hc

/-- **Bidirectional Environment vs. Substitution Equivalence (Natural Numbers):**
on ground natural-number outcomes, Landin's lexical environment semantics and Plotkin's
substitution CBV semantics agree literally. -/
theorem landin64_env_subst_nat_iff {e : AE} (hc : e.Closed) (n : Nat) :
    EvalEnv [] e (.sNat n) ↔ EvalSubst e (.nat n) := by
  constructor
  · intro h
    exact evalEnv_to_evalSubst hc h
  · intro h
    rcases evalSubst_to_evalEnv hc h with ⟨v, hv, hu⟩
    cases v with
    | sNat m =>
        simp only [unfoldVal, AE.nat.injEq] at hu
        subst hu
        exact hv
    | sClos _ _ | sRecClos _ _ => simp [unfoldVal] at hu

/-- **Unique Closure Realization:** every terminating substitution evaluation of a closed `AE`
term corresponds to a unique lexical semantic value `v : SVal`. -/
theorem landin64_env_subst_unique_closure {e u : AE} (hc : e.Closed) (h : EvalSubst e u) :
    ∃ v : SVal, (EvalEnv [] e v ∧ unfoldVal v = u) ∧
      ∀ v' : SVal, EvalEnv [] e v' → v' = v := by
  rcases evalSubst_to_evalEnv hc h with ⟨v, hv, hu⟩
  exact ⟨v, ⟨hv, hu⟩, fun v' hv' => evalEnv_det hv' hv⟩

/-! ## Section 7: Lexical Scope Invariance & Static vs. Dynamic Scope Separation -/

/-- **Static / Lexical Scope Preservation Theorem:**
when a lexical closure `sClos body E_def` is invoked from an arbitrary call-site environment
`E_call` on an argument evaluating to `va`, the call outcome depends *exclusively* on the
definition-time environment `E_def` (extended by `va`) and is completely invariant to `E_call`. -/
theorem lexical_closure_captures_def_env {E_call E_def : SEnv} {fn arg body : AE}
    {va vr : SVal}
    (hfn : EvalEnv E_call fn (.sClos body E_def))
    (harg : EvalEnv E_call arg va) :
    EvalEnv E_call (.app fn arg) vr ↔ EvalEnv (va :: E_def) body vr := by
  constructor
  · intro happ
    cases happ with
    | app_clos hfn' harg' hbody =>
        have h1 := evalEnv_det hfn hfn'
        have h2 := evalEnv_det harg harg'
        cases h1
        cases h2
        exact hbody
    | app_rec hfn' _ _ =>
        have hcontra := evalEnv_det hfn hfn'
        cases hcontra
  · intro hbody
    exact .app_clos hfn harg hbody

/-- Runtime values for a **dynamic-scope** evaluator on `AE`: function values do *not* capture
their definition-time lexical environment. -/
inductive DVal : Type where
  -- Natural-number dynamic value.
  | dNat (n : Nat) : DVal
  -- Unclosed function value storing only its body (no captured environment).
  | dFun (body : AE) : DVal
  -- Unclosed recursive function value storing only its body.
  | dRecFun (body : AE) : DVal
  deriving DecidableEq

/-- Dynamic-scope environment big-step semantics `EvalDynEnv E e v` on `AE`: function bodies
evaluate in the **call-site** environment `E` rather than a captured lexical environment. -/
inductive EvalDynEnv : List DVal → AE → DVal → Prop where
  -- Variable lookup in the active dynamic environment `E`.
  | var {E : List DVal} {k : Nat} {v : DVal} :
      E[k]? = some v → EvalDynEnv E (.var k) v
  -- Natural-number literal.
  | nat (E : List DVal) (n : Nat) :
      EvalDynEnv E (.nat n) (.dNat n)
  -- Dynamic-scope addition.
  | add {E : List DVal} {e₁ e₂ : AE} {n₁ n₂ : Nat} :
      EvalDynEnv E e₁ (.dNat n₁) →
      EvalDynEnv E e₂ (.dNat n₂) →
      EvalDynEnv E (.add e₁ e₂) (.dNat (n₁ + n₂))
  -- Dynamic-scope subtraction.
  | sub {E : List DVal} {e₁ e₂ : AE} {n₁ n₂ : Nat} :
      EvalDynEnv E e₁ (.dNat n₁) →
      EvalDynEnv E e₂ (.dNat n₂) →
      EvalDynEnv E (.sub e₁ e₂) (.dNat (n₁ - n₂))
  -- Zero branch of `ifZero`.
  | ifZero_true {E : List DVal} {c t f : AE} {v : DVal} :
      EvalDynEnv E c (.dNat 0) →
      EvalDynEnv E t v →
      EvalDynEnv E (.ifZero c t f) v
  -- Non-zero branch of `ifZero`.
  | ifZero_false {E : List DVal} {c t f : AE} {n : Nat} {v : DVal} :
      EvalDynEnv E c (.dNat (n + 1)) →
      EvalDynEnv E f v →
      EvalDynEnv E (.ifZero c t f) v
  -- Function abstraction discards the definition-time environment!
  | lam (E : List DVal) (body : AE) :
      EvalDynEnv E (.lam body) (.dFun body)
  -- Recursive function abstraction discards the definition-time environment!
  | fix (E : List DVal) (body : AE) :
      EvalDynEnv E (.fix body) (.dRecFun body)
  -- Dynamic-scope call evaluates `body` in the call-site environment `va :: E`!
  | app_fun {E : List DVal} {fn arg body : AE} {va vr : DVal} :
      EvalDynEnv E fn (.dFun body) →
      EvalDynEnv E arg va →
      EvalDynEnv (va :: E) body vr →
      EvalDynEnv E (.app fn arg) vr
  -- Dynamic-scope recursive call evaluates `body` in `va :: dRecFun body :: E`.
  | app_rec {E : List DVal} {fn arg body : AE} {va vr : DVal} :
      EvalDynEnv E fn (.dRecFun body) →
      EvalDynEnv E arg va →
      EvalDynEnv (va :: .dRecFun body :: E) body vr →
      EvalDynEnv E (.app fn arg) vr
  -- Dynamic-scope `let`-binding.
  | letIn {E : List DVal} {rhs body : AE} {vrhs vr : DVal} :
      EvalDynEnv E rhs vrhs →
      EvalDynEnv (vrhs :: E) body vr →
      EvalDynEnv E (.letIn rhs body) vr

/-- Determinism of dynamic-scope `EvalDynEnv`. -/
theorem evalDynEnv_det {E : List DVal} {e : AE} {v₁ v₂ : DVal}
    (h₁ : EvalDynEnv E e v₁) (h₂ : EvalDynEnv E e v₂) : v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | var hl₁ =>
      cases h₂ with
      | var hl₂ => rw [hl₁] at hl₂; exact Option.some.inj hl₂
  | nat _ _ => cases h₂; rfl
  | add _ _ ih₁ ih₂ =>
      cases h₂ with
      | add h₂₁ h₂₂ => cases ih₁ h₂₁; cases ih₂ h₂₂; rfl
  | sub _ _ ih₁ ih₂ =>
      cases h₂ with
      | sub h₂₁ h₂₂ => cases ih₁ h₂₁; cases ih₂ h₂₂; rfl
  | ifZero_true _ _ ihc iht =>
      cases h₂ with
      | ifZero_true _ ht₂ => exact iht ht₂
      | ifZero_false hc₂ _ => cases ihc hc₂
  | ifZero_false _ _ ihc ihf =>
      cases h₂ with
      | ifZero_true hc₂ _ => cases ihc hc₂
      | ifZero_false _ hf₂ => exact ihf hf₂
  | lam _ _ => cases h₂; rfl
  | fix _ _ => cases h₂; rfl
  | app_fun _ _ _ ihf iha ihb =>
      cases h₂ with
      | app_fun hf₂ ha₂ hb₂ => cases ihf hf₂; cases iha ha₂; exact ihb hb₂
      | app_rec hf₂ _ _ => cases ihf hf₂
  | app_rec _ _ _ ihf iha ihb =>
      cases h₂ with
      | app_fun hf₂ _ _ => cases ihf hf₂
      | app_rec hf₂ ha₂ hb₂ => cases ihf hf₂; cases iha ha₂; exact ihb hb₂
  | letIn _ _ ihr ihb =>
      cases h₂ with
      | letIn hr₂ hb₂ => cases ihr hr₂; exact ihb hb₂

/-- Explicit named-variable applicative expressions (`NamedAE`) demonstrating authentic
identifier shadowing (`let x = 1 in let f = λ y. x + y in let x = 10 in f 5`) under named
lexical vs. named dynamic scoping. -/
inductive NamedAE : Type where
  -- Named variable identifier.
  | nvar (x : String) : NamedAE
  -- Natural-number literal.
  | nnat (n : Nat) : NamedAE
  -- Addition of named expressions.
  | nadd (e₁ e₂ : NamedAE) : NamedAE
  -- Named `λ`-abstraction.
  | nlam (param : String) (body : NamedAE) : NamedAE
  -- Function application.
  | napp (fn arg : NamedAE) : NamedAE
  -- Named call-by-value `let`-binding.
  | nlet (name : String) (rhs body : NamedAE) : NamedAE
  deriving DecidableEq

/-- Lookup of the most recent binding for identifier `x` in an association-list environment. -/
def assocLookup {α : Type} (x : String) : List (String × α) → Option α
  | [] => none
  | (y, v) :: rest => if x == y then some v else assocLookup x rest

/-- Lexical values for `NamedAE` capturing the definition-time association environment. -/
inductive NamedLexVal : Type where
  -- Natural number.
  | nlNat (n : Nat) : NamedLexVal
  -- Lexical closure `(param, body, env)`.
  | nlClos (param : String) (body : NamedAE) (env : List (String × NamedLexVal)) : NamedLexVal

/-- Dynamic values for `NamedAE` storing only `(param, body)` without any captured environment. -/
inductive NamedDynVal : Type where
  -- Natural number.
  | ndNat (n : Nat) : NamedDynVal
  -- Unclosed dynamic function `(param, body)`.
  | ndFun (param : String) (body : NamedAE) : NamedDynVal
  deriving DecidableEq

/-- Named-variable lexical (static) scope big-step semantics `EvalNamedLex`. -/
inductive EvalNamedLex : List (String × NamedLexVal) → NamedAE → NamedLexVal → Prop where
  -- Lookup `x` in lexical environment `E`.
  | nvar {E : List (String × NamedLexVal)} {x : String} {v : NamedLexVal} :
      assocLookup x E = some v → EvalNamedLex E (.nvar x) v
  -- Natural literal.
  | nnat (E : List (String × NamedLexVal)) (n : Nat) :
      EvalNamedLex E (.nnat n) (.nlNat n)
  -- Addition.
  | nadd {E : List (String × NamedLexVal)} {e₁ e₂ : NamedAE} {n₁ n₂ : Nat} :
      EvalNamedLex E e₁ (.nlNat n₁) →
      EvalNamedLex E e₂ (.nlNat n₂) →
      EvalNamedLex E (.nadd e₁ e₂) (.nlNat (n₁ + n₂))
  -- Lexical closure captures `E`.
  | nlam (E : List (String × NamedLexVal)) (p : String) (body : NamedAE) :
      EvalNamedLex E (.nlam p body) (.nlClos p body E)
  -- Application evaluates `body` in `(p, va) :: E_def`.
  | napp {E E' : List (String × NamedLexVal)} {fn arg body : NamedAE} {p : String}
      {va vr : NamedLexVal} :
      EvalNamedLex E fn (.nlClos p body E') →
      EvalNamedLex E arg va →
      EvalNamedLex ((p, va) :: E') body vr →
      EvalNamedLex E (.napp fn arg) vr
  -- Named `let`-binding.
  | nlet {E : List (String × NamedLexVal)} {x : String} {rhs body : NamedAE}
      {vrhs vr : NamedLexVal} :
      EvalNamedLex E rhs vrhs →
      EvalNamedLex ((x, vrhs) :: E) body vr →
      EvalNamedLex E (.nlet x rhs body) vr

/-- Named-variable dynamic scope big-step semantics `EvalNamedDyn`. -/
inductive EvalNamedDyn : List (String × NamedDynVal) → NamedAE → NamedDynVal → Prop where
  -- Lookup `x` in dynamic call-stack environment `E`.
  | nvar {E : List (String × NamedDynVal)} {x : String} {v : NamedDynVal} :
      assocLookup x E = some v → EvalNamedDyn E (.nvar x) v
  -- Natural literal.
  | nnat (E : List (String × NamedDynVal)) (n : Nat) :
      EvalNamedDyn E (.nnat n) (.ndNat n)
  -- Addition.
  | nadd {E : List (String × NamedDynVal)} {e₁ e₂ : NamedAE} {n₁ n₂ : Nat} :
      EvalNamedDyn E e₁ (.ndNat n₁) →
      EvalNamedDyn E e₂ (.ndNat n₂) →
      EvalNamedDyn E (.nadd e₁ e₂) (.ndNat (n₁ + n₂))
  -- Function abstraction captures NO environment.
  | nlam (E : List (String × NamedDynVal)) (p : String) (body : NamedAE) :
      EvalNamedDyn E (.nlam p body) (.ndFun p body)
  -- Application evaluates `body` in the call-site environment `(p, va) :: E`.
  | napp {E : List (String × NamedDynVal)} {fn arg body : NamedAE} {p : String}
      {va vr : NamedDynVal} :
      EvalNamedDyn E fn (.ndFun p body) →
      EvalNamedDyn E arg va →
      EvalNamedDyn ((p, va) :: E) body vr →
      EvalNamedDyn E (.napp fn arg) vr
  -- Named `let`-binding.
  | nlet {E : List (String × NamedDynVal)} {x : String} {rhs body : NamedAE}
      {vrhs vr : NamedDynVal} :
      EvalNamedDyn E rhs vrhs →
      EvalNamedDyn ((x, vrhs) :: E) body vr →
      EvalNamedDyn E (.nlet x rhs body) vr

/-- Determinism of named lexical evaluation `EvalNamedLex`. -/
theorem evalNamedLex_det {E : List (String × NamedLexVal)} {e : NamedAE}
    {v₁ v₂ : NamedLexVal} (h₁ : EvalNamedLex E e v₁) (h₂ : EvalNamedLex E e v₂) :
    v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | nvar hl₁ => cases h₂ with | nvar hl₂ => rw [hl₁] at hl₂; exact Option.some.inj hl₂
  | nnat _ _ => cases h₂; rfl
  | nadd _ _ ih₁ ih₂ => cases h₂ with | nadd h₂₁ h₂₂ => cases ih₁ h₂₁; cases ih₂ h₂₂; rfl
  | nlam _ _ _ => cases h₂; rfl
  | napp _ _ _ ihf iha ihb =>
      cases h₂ with
      | napp hf₂ ha₂ hb₂ => cases ihf hf₂; cases iha ha₂; exact ihb hb₂
  | nlet _ _ ihr ihb =>
      cases h₂ with
      | nlet hr₂ hb₂ => cases ihr hr₂; exact ihb hb₂

/-- Determinism of named dynamic evaluation `EvalNamedDyn`. -/
theorem evalNamedDyn_det {E : List (String × NamedDynVal)} {e : NamedAE}
    {v₁ v₂ : NamedDynVal} (h₁ : EvalNamedDyn E e v₁) (h₂ : EvalNamedDyn E e v₂) :
    v₁ = v₂ := by
  induction h₁ generalizing v₂ with
  | nvar hl₁ => cases h₂ with | nvar hl₂ => rw [hl₁] at hl₂; exact Option.some.inj hl₂
  | nnat _ _ => cases h₂; rfl
  | nadd _ _ ih₁ ih₂ => cases h₂ with | nadd h₂₁ h₂₂ => cases ih₁ h₂₁; cases ih₂ h₂₂; rfl
  | nlam _ _ _ => cases h₂; rfl
  | napp _ _ _ ihf iha ihb =>
      cases h₂ with
      | napp hf₂ ha₂ hb₂ => cases ihf hf₂; cases iha ha₂; exact ihb hb₂
  | nlet _ _ ihr ihb =>
      cases h₂ with
      | nlet hr₂ hb₂ => cases ihr hr₂; exact ihb hb₂

/-- Canonical closed de Bruijn `AE` witness separating lexical and dynamic scoping:
`let x = 1 in let f = (λ y. x + y) in let x = 10 in f 5`. -/
def scopeSepAE : AE :=
  .letIn (.nat 1)
    (.letIn (.lam (.add (.var 1) (.var 0)))
      (.letIn (.nat 10)
        (.app (.var 1) (.nat 5))))

/-- Canonical closed named-variable witness separating lexical and dynamic scoping:
`let x = 1 in let f = (λ y. x + y) in let x = 10 in f 5`. -/
def scopeSepNamed : NamedAE :=
  .nlet "x" (.nnat 1)
    (.nlet "f" (.nlam "y" (.nadd (.nvar "x") (.nvar "y")))
      (.nlet "x" (.nnat 10)
        (.napp (.nvar "f") (.nnat 5))))

/-- `scopeSepAE` is strictly closed (`WellScoped 0`). -/
theorem scopeSepAE_closed : scopeSepAE.Closed := by
  simp [scopeSepAE, AE.Closed, AE.WellScoped]

/-- Under Landin's lexical environment semantics, `scopeSepAE` evaluates to `6`. -/
theorem scopeSepAE_evalEnv : EvalEnv [] scopeSepAE (.sNat 6) := by
  refine .letIn (.nat [] 1) ?_
  refine .letIn (.lam [.sNat 1] (.add (.var 1) (.var 0))) ?_
  refine .letIn (.nat [.sClos (.add (.var 1) (.var 0)) [.sNat 1], .sNat 1] 10) ?_
  refine .app_clos (.var (k := 1) rfl) (.nat _ 5) ?_
  exact .add (n₁ := 1) (n₂ := 5) (.var (k := 1) rfl) (.var (k := 0) rfl)

/-- Under substitution-based CBV semantics, `scopeSepAE` likewise evaluates to `6`. -/
theorem scopeSepAE_evalSubst : EvalSubst scopeSepAE (.nat 6) :=
  evalEnv_to_evalSubst scopeSepAE_closed scopeSepAE_evalEnv

/-- Under dynamic-scope evaluation on `AE`, `scopeSepAE` evaluates to `15` (capturing `x = 10`). -/
theorem scopeSepAE_evalDynEnv : EvalDynEnv [] scopeSepAE (.dNat 15) := by
  refine .letIn (.nat [] 1) ?_
  refine .letIn (.lam [.dNat 1] (.add (.var 1) (.var 0))) ?_
  refine .letIn (.nat [.dFun (.add (.var 1) (.var 0)), .dNat 1] 10) ?_
  refine .app_fun (.var (k := 1) rfl) (.nat _ 5) ?_
  exact .add (n₁ := 10) (n₂ := 5) (.var (k := 1) rfl) (.var (k := 0) rfl)

/-- Under named-variable lexical semantics, `scopeSepNamed` evaluates to `6`. -/
theorem scopeSepNamed_evalLex : EvalNamedLex [] scopeSepNamed (.nlNat 6) := by
  refine .nlet (.nnat [] 1) ?_
  refine .nlet (.nlam _ "y" (.nadd (.nvar "x") (.nvar "y"))) ?_
  refine .nlet (.nnat _ 10) ?_
  refine .napp (.nvar (x := "f") rfl) (.nnat _ 5) ?_
  exact .nadd (n₁ := 1) (n₂ := 5) (.nvar (x := "x") rfl) (.nvar (x := "y") rfl)

/-- Under named-variable dynamic semantics, `scopeSepNamed` evaluates to `15`. -/
theorem scopeSepNamed_evalDyn : EvalNamedDyn [] scopeSepNamed (.ndNat 15) := by
  refine .nlet (.nnat [] 1) ?_
  refine .nlet (.nlam _ "y" (.nadd (.nvar "x") (.nvar "y"))) ?_
  refine .nlet (.nnat _ 10) ?_
  refine .napp (.nvar (x := "f") rfl) (.nnat _ 5) ?_
  exact .nadd (n₁ := 10) (n₂ := 5) (.nvar (x := "x") rfl) (.nvar (x := "y") rfl)

/-- **Flagship Theorem 1 (Lexical Closure Soundness — Environment vs. Substitution Equivalence):**
Unites:
1. Strict determinism of both `EvalEnv` and `EvalSubst`,
2. Static lexical-binding invariance (`lexical_closure_captures_def_env`),
3. Full bidirectional equivalence between Landin's lexical environment semantics and Plotkin's
   substitution CBV semantics on all closed `AE` expressions (both arbitrary unfolded values and
   exact natural numbers), and
4. Explicit separation from dynamic scoping on `let x = 1 in let f = λ y. x + y in let x = 10 in
   f 5` (`6` vs. `15`, `6 ≠ 15`) in both de Bruijn `AE` and named `NamedAE`. -/
theorem landin64_flagship_env_closure_equivalence :
    (∀ {E : SEnv} {e : AE} {v₁ v₂ : SVal}, EvalEnv E e v₁ → EvalEnv E e v₂ → v₁ = v₂) ∧
    (∀ {e v₁ v₂ : AE}, EvalSubst e v₁ → EvalSubst e v₂ → v₁ = v₂) ∧
    (∀ {E_call E_def : SEnv} {fn arg body : AE} {va vr : SVal},
      EvalEnv E_call fn (.sClos body E_def) →
      EvalEnv E_call arg va →
      (EvalEnv E_call (.app fn arg) vr ↔ EvalEnv (va :: E_def) body vr)) ∧
    (∀ {e : AE}, e.Closed → ∀ u : AE,
      (∃ v : SVal, EvalEnv [] e v ∧ unfoldVal v = u) ↔ EvalSubst e u) ∧
    (∀ {e : AE}, e.Closed → ∀ n : Nat,
      EvalEnv [] e (.sNat n) ↔ EvalSubst e (.nat n)) ∧
    (EvalEnv [] scopeSepAE (.sNat 6) ∧
      EvalSubst scopeSepAE (.nat 6) ∧
      EvalDynEnv [] scopeSepAE (.dNat 15) ∧
      EvalNamedLex [] scopeSepNamed (.nlNat 6) ∧
      EvalNamedDyn [] scopeSepNamed (.ndNat 15) ∧
      (6 : Nat) ≠ 15) :=
  ⟨fun h₁ h₂ => evalEnv_det h₁ h₂,
   fun h₁ h₂ => evalSubst_det h₁ h₂,
   fun hfn harg => lexical_closure_captures_def_env hfn harg,
   fun hc u => landin64_env_subst_iff hc u,
   fun hc n => landin64_env_subst_nat_iff hc n,
   ⟨scopeSepAE_evalEnv, scopeSepAE_evalSubst, scopeSepAE_evalDynEnv,
    scopeSepNamed_evalLex, scopeSepNamed_evalDyn, by decide⟩⟩

end PNP.Landin64EnvironmentClosureCore
