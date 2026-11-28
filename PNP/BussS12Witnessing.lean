import PNP.BussS12WitnessingCore
import PNP.HeytingFPBinaryBridge
import PNP.AvoidAndIntuitionisticBounds

/-!
# Buss `S¹₂` / `IS¹₂` Witnessing Theorem, Physical `BinaryMachine` `FP`, and Circuit Refuters

This module completes the mechanization of Samuel Buss's (1986) `Σ₁ᵇ` Witnessing Theorem for
classical `S¹₂` and intuitionistic `IS¹₂` over Cook's Cobham `PV₁` algebra, compiles pure `PV₁`
functions into physical clocked 3-symbol `BinaryMachine` transducers (`PNP.HeytingFPBinaryBridge`),
and discharges the polynomial-time refuter extraction hypothesis of
`PNP.AvoidAndIntuitionisticBounds.IS12CircuitBoundWitness` directly from syntactic `IS¹₂` / `S¹₂`
derivations.

## Architecture

1. **Section 1 — Buss's Main `Σ₁ᵇ` Witnessing Theorem (`S¹₂` & `IS¹₂` → Syntactic `PV₁`):**
   - Defines context witness predicates `witnessAll` / `witnessAny`, `PV₁` verifiers
     (`witnessAnyCheckFunc`), polynomial witness trimmers (`trimAnyFunc`), and structural
     context projection/injection lemmas for sequent weakening, contraction, and exchange.
   - Proves `s12_sigma1b_witnessing_pv1` by structural induction over all 23 rules of `S12Proof`,
     handling sharply bounded universal introduction (`allSharpR`) via fixed-width sequences and
     `Σ₁ᵇ`-`PIND` via Cobham `lrn` recursion guarded by `trimWitnessFunc` / `trimAnyFunc`.
   - Derives `is12_sigma1b_witnessing_pv1`, `s12_witnessing_extracts_pv1`,
     `is12_witnessing_extracts_pv1`, and `s12_forall_sigma1b_conservative_over_pv1`.
2. **Section 2 — Compilation of Pure `PV₁` into Clocked `BinaryMachine` `FP` (`BMPolyTimeFn`):**
   - Compiles every `f : PV1Func false k` into `CorePolyTimeFn` (`pv1Func_to_corePolyTimeFn`) and
     thence via `PNP.HeytingFPBinaryBridge.coreWordExpr_to_bm_polyTimeFn` into a physical clocked
     `BinaryMachine` transducer (`pv1_to_bmPolyTimeFn`, `pv1_unary_to_bmPolyTimeFn`,
     `pv1_wordNZ_to_bmPolyTimeFn`), yielding `s12_witnessing_extracts_bm_fp` and
     `is12_witnessing_extracts_bm_fp`.
3. **Section 3 — Syntactic `IS¹₂` / `S¹₂` Discharge of Circuit Lower-Bound Refuters:**
   - Proves `is12_circuit_lower_bound_extracts_bm_refuter` and
     `s12_circuit_lower_bound_extracts_bm_refuter`: any syntactic `IS¹₂` or `S¹₂` proof of a
     bounded `∀C ∃x` circuit lower bound constructively yields a physical `BMPolyTimeFn` refuter,
     an `AvoidAndIntuitionisticBounds.IS12CircuitBoundWitness`, `InBMFP (circuitRefuteSearch L S)`,
     and `InFP (circuitRefuteSearch L S)` without assuming polynomial-time extraction as a field.
4. **Section 4 — Non-Vacuous End-to-End Instantiations and Unified Synthesis.**

## Scope Notes

- `S12Proof` and `IS12Proof` (defined in `PNP.BussS12WitnessingCore`) formalize free-cut-free
  (`Σ₁ᵇ`-cut, `Σ₁ᵇ`-`PIND`) derivations directly; Gentzen free-cut elimination from arbitrary
  unbounded-formula cuts to `Σ₁ᵇ`-cuts is assumed as the normal-form presentation of the calculus.
- Witnessing extraction theorems (`s12_witnessing_extracts_pv1`, `s12_forall_sigma1b_conservative_over_pv1`)
  establish standard-model soundness of the extracted syntactic `PV₁` terms (`∀ ρ, Sat ...`),
  rather than formalizing internal `PV₁`-provability of the witnessing equations inside `PV1SeqProof`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BussS12Witnessing

open PNP.PV1BoundedArithmetic
open PNP.HeytingRefutationLattice
open PNP.HeytingFPBinaryBridge
open PNP.ConstructiveKarpLipton hiding Word
open PNP.AvoidAndIntuitionisticBounds hiding Word
open PNP.WindowCollapseAndMetaComplexity hiding Word

/-- Binary word alias shared with `PNP.HeytingRefutationLattice` and `PNP.HeytingFPBinaryBridge`. -/
abbrev Word := HeytingRefutationLattice.Word

/-! ## Section 1: Buss's Main `Σ₁ᵇ` Witnessing Theorem (`S¹₂` & `IS¹₂` → `PV₁`) -/

/-- Conjunctive witnessing predicate for an antecedent context `Γ : List (BussForm ctx)`:
`w` is a right-nested `pairNat` tuple witnessing every formula in `Γ`. -/
def witnessAll {ctx : Nat} (ρ : Fin ctx → Nat) : Nat → List (BussForm ctx) → Bool
  | _, [] => true
  | w, φ :: Γ => witnessBool ρ (fstNat w) φ && witnessAll ρ (sndNat w) Γ

/-- Disjunctive witnessing predicate for a succedent context `Δ : List (BussForm ctx)`:
`w` is a right-nested `pairNat` tuple witnessing at least one formula in `Δ`. -/
def witnessAny {ctx : Nat} (ρ : Fin ctx → Nat) : Nat → List (BussForm ctx) → Bool
  | _, [] => false
  | w, φ :: Δ => witnessBool ρ (fstNat w) φ || witnessAny ρ (sndNat w) Δ

/-- `witnessAll` commutes with renaming every formula in `Γ`. -/
theorem witnessAll_map_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat)
    (w : Nat) (Γ : List (BussForm ctx₁)) :
    witnessAll ρ w (Γ.map (·.rename r)) = witnessAll (fun i => ρ (r i)) w Γ := by
  induction Γ generalizing w with
  | nil => rfl
  | cons φ Γ ih =>
      simp only [List.map_cons, witnessAll, witnessBool_rename, ih]

/-- `witnessAny` commutes with renaming every formula in `Δ`. -/
theorem witnessAny_map_rename {ctx₁ ctx₂ : Nat} (r : Fin ctx₁ → Fin ctx₂) (ρ : Fin ctx₂ → Nat)
    (w : Nat) (Δ : List (BussForm ctx₁)) :
    witnessAny ρ w (Δ.map (·.rename r)) = witnessAny (fun i => ρ (r i)) w Δ := by
  induction Δ generalizing w with
  | nil => rfl
  | cons φ Δ ih =>
      simp only [List.map_cons, witnessAny, witnessBool_rename, ih]

/-- Compile `witnessAny ρ w Δ` into a `0/1`-valued `PV1Func false (ctx + 1)` decider. -/
def witnessAnyCheckFunc {ctx : Nat} : List (BussForm ctx) → PV1Func false (ctx + 1)
  | [] => .zero (ctx + 1)
  | φ :: Δ =>
      orBoolFn
        (.comp (witnessCheckFunc φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))

/-- `witnessAnyCheckFunc Δ` computes `if witnessAny ρ w Δ then 1 else 0` when `AllSigma1b Δ`. -/
theorem evalPV1Pure_witnessAnyCheckFunc {ctx : Nat} (Δ : List (BussForm ctx)) :
    AllSigma1b Δ → ∀ (ρ : Fin ctx → Nat) (w : Nat),
      evalPV1Pure (witnessAnyCheckFunc Δ) (consEnv w ρ) = if witnessAny ρ w Δ then 1 else 0 := by
  induction Δ with
  | nil => intro _ _ _; rfl
  | cons φ Δ ih =>
      intro hS1 ρ w
      have hφ : IsSigma1b φ = true := hS1 φ List.mem_cons_self
      have hΔ : AllSigma1b Δ := fun δ hδ => hS1 δ (List.mem_cons_of_mem _ hδ)
      apply evalPV1Pure_orBoolFn
      · rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_fstFn]
        exact evalPV1Pure_witnessCheckFunc φ hφ ρ (fstNat w)
      · rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
        exact ih hΔ ρ (sndNat w)

/-- Polynomial bit-length envelope for a trimmed disjunctive witness of succedent `Δ`. -/
def witAnyBoundPoly {ctx : Nat} : List (BussForm ctx) → PolyBound
  | [] => PolyBound.const 0
  | φ :: Δ =>
      let m := (witBoundPoly φ).max (witAnyBoundPoly Δ)
      (m.add m).add (PolyBound.const 1)

/-- Trimmer `trimAnyFunc Δ : PV1Func false (ctx + 1)` preserving `witnessAny ρ · Δ` while enforcing
the `w`-independent polynomial bit-length envelope `(witAnyBoundPoly Δ).eval (maxBitLen ρ)`. -/
def trimAnyFunc {ctx : Nat} : List (BussForm ctx) → PV1Func false (ctx + 1)
  | [] => .zero (ctx + 1)
  | φ :: Δ =>
      pairFn
        (.comp (trimWitnessFunc φ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ)))
        (.comp (trimAnyFunc Δ) (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))

/-- Trimming a disjunctive witness preserves validity and obeys `witAnyBoundPoly Δ`. -/
theorem trimAnyFunc_spec {ctx : Nat} (Δ : List (BussForm ctx)) :
    ∀ (ρ : Fin ctx → Nat) (w : Nat),
      bitLen (evalPV1Pure (trimAnyFunc Δ) (consEnv w ρ)) ≤ (witAnyBoundPoly Δ).eval (maxBitLen ρ) ∧
      (witnessAny ρ w Δ = true →
        witnessAny ρ (evalPV1Pure (trimAnyFunc Δ) (consEnv w ρ)) Δ = true) := by
  induction Δ with
  | nil =>
      intro ρ w
      simp only [trimAnyFunc, evalPV1Pure_zero, bitLen_zero, witAnyBoundPoly, PolyBound.eval_const]
      exact ⟨Nat.zero_le _, fun h => h⟩
  | cons φ Δ ih =>
      intro ρ w
      have heval : evalPV1Pure (trimAnyFunc (φ :: Δ)) (consEnv w ρ) =
          pairNat (evalPV1Pure (trimWitnessFunc φ) (consEnv (fstNat w) ρ))
            (evalPV1Pure (trimAnyFunc Δ) (consEnv (sndNat w) ρ)) := by
        simp only [trimAnyFunc, evalPV1Pure_pairFn, evalPV1Pure_comp_cons_succ,
          evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
      rw [heval]
      have h1 := trimWitnessFunc_spec φ ρ (fstNat w)
      have h2 := ih ρ (sndNat w)
      refine ⟨pair_bitLen_poly_bound h1.1 h2.1, ?_⟩
      intro hw
      simp only [witnessAny, fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true] at hw ⊢
      rcases hw with h | h
      · exact Or.inl (h1.2 h)
      · exact Or.inr (h2.2 h)

/-- Extract a single member witness from a `witnessAll` tuple in `PV₁` (`∃` form for `Prop` membership). -/
private theorem exists_extractMemFunc {ctx : Nat} {Γ : List (BussForm ctx)} {φ : BussForm ctx}
    (h : φ ∈ Γ) :
    ∃ f : PV1Func false 1, ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ = true → witnessBool ρ (evalPV1Pure f (fun _ => w)) φ = true := by
  induction Γ with
  | nil => cases h
  | cons ψ Γ ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · refine ⟨fstFn (.proj 0), fun ρ w hw => ?_⟩
        simp only [witnessAll, Bool.and_eq_true] at hw
        simpa only [evalPV1Pure_fstFn, evalPV1Pure_proj] using hw.1
      · obtain ⟨f, hf⟩ := ih hmem
        refine ⟨.comp f (fun _ => sndFn (.proj 0)), fun ρ w hw => ?_⟩
        simp only [witnessAll, Bool.and_eq_true] at hw
        simpa only [evalPV1Pure_comp, evalPV1Pure_sndFn, evalPV1Pure_proj] using hf ρ (sndNat w) hw.2

/-- Project a `witnessAll` tuple for `Γ₂` into a `witnessAll` tuple for `Γ₁` when `Γ₁ ⊆ Γ₂`. -/
private theorem exists_projAllFunc {ctx : Nat} {Γ₁ Γ₂ : List (BussForm ctx)}
    (h : ∀ γ ∈ Γ₁, γ ∈ Γ₂) :
    ∃ f : PV1Func false 1, ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ₂ = true → witnessAll ρ (evalPV1Pure f (fun _ => w)) Γ₁ = true := by
  induction Γ₁ with
  | nil => exact ⟨.zero 1, fun _ _ _ => rfl⟩
  | cons γ Γ₁ ih =>
      obtain ⟨fHead, hfHead⟩ := exists_extractMemFunc (h γ List.mem_cons_self)
      obtain ⟨fTail, hfTail⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      refine ⟨pairFn fHead fTail, fun ρ w hw => ?_⟩
      simp only [evalPV1Pure_pairFn, witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
      exact ⟨hfHead ρ w hw, hfTail ρ w hw⟩

/-- Inject a single witness for `φ ∈ Δ` into a `witnessAny` tuple for `Δ` in `PV₁`. -/
private theorem exists_injectMemFunc {ctx : Nat} {Δ : List (BussForm ctx)} {φ : BussForm ctx}
    (h : φ ∈ Δ) :
    ∃ f : PV1Func false 1, ∀ (ρ : Fin ctx → Nat) (v : Nat),
      witnessBool ρ v φ = true → witnessAny ρ (evalPV1Pure f (fun _ => v)) Δ = true := by
  induction Δ with
  | nil => cases h
  | cons ψ Δ ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · refine ⟨pairFn (.proj 0) (.zero 1), fun ρ v hv => ?_⟩
        simp only [evalPV1Pure_pairFn, evalPV1Pure_proj, evalPV1Pure_zero, witnessAny,
          fstNat_pairNat, Bool.or_eq_true]
        exact Or.inl hv
      · obtain ⟨f, hf⟩ := ih hmem
        refine ⟨pairFn (.zero 1) f, fun ρ v hv => ?_⟩
        simp only [evalPV1Pure_pairFn, evalPV1Pure_zero, witnessAny, sndNat_pairNat, Bool.or_eq_true]
        exact Or.inr (hf ρ v hv)

/-- Map a `witnessAny` tuple for `Δ₁` into a `witnessAny` tuple for `Δ₂` when `Δ₁ ⊆ Δ₂` and
`AllSigma1b Δ₁`. -/
private theorem exists_injAnyFunc {ctx : Nat} {Δ₁ Δ₂ : List (BussForm ctx)}
    (h : ∀ δ ∈ Δ₁, δ ∈ Δ₂) (hS1 : AllSigma1b Δ₁) :
    ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAny ρ w Δ₁ = true → witnessAny ρ (evalPV1Pure f (consEnv w ρ)) Δ₂ = true := by
  induction Δ₁ with
  | nil => exact ⟨.zero (ctx + 1), fun _ _ hw => by cases hw⟩
  | cons δ Δ₁ ih =>
      have hδ : IsSigma1b δ = true := hS1 δ List.mem_cons_self
      have hΔ₁ : AllSigma1b Δ₁ := fun x hx => hS1 x (List.mem_cons_of_mem _ hx)
      obtain ⟨fInj, hfInj⟩ := exists_injectMemFunc (h δ List.mem_cons_self)
      obtain ⟨fRest, hfRest⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) hΔ₁
      let chk : PV1Func false (ctx + 1) :=
        .comp (witnessCheckFunc δ) (Fin.cases (fstFn (.proj 0)) (fun i => .proj i.succ))
      let tBr : PV1Func false (ctx + 1) := .comp fInj (fun _ => fstFn (.proj 0))
      let eBr : PV1Func false (ctx + 1) :=
        .comp fRest (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteFn chk tBr eBr, fun ρ w hw => ?_⟩
      simp only [witnessAny, Bool.or_eq_true] at hw
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) = if witnessBool ρ (fstNat w) δ then 1 else 0 := by
        dsimp only [chk]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_fstFn]
        exact evalPV1Pure_witnessCheckFunc δ hδ ρ (fstNat w)
      rw [hchk]
      cases hb : witnessBool ρ (fstNat w) δ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          dsimp only [tBr]
          rw [evalPV1Pure_comp]
          have harg : (fun _ : Fin 1 => evalPV1Pure (fstFn (.proj 0)) (consEnv w ρ)) =
              (fun _ => fstNat w) := by funext _; simp [evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv]
          rw [harg]
          exact hfInj ρ (fstNat w) hb
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [eBr]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
          rcases hw with h1 | h2
          · rw [hb] at h1; cases h1
          · exact hfRest ρ (sndNat w) h2

private theorem consEnv_substOne {ctx : Nat} (ρ : Fin ctx → Nat) (t : PV1Term false ctx) :
    (fun i : Fin (ctx + 1) => evalTermPure ρ (substOne t i)) = consEnv (evalTermPure ρ t) ρ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private theorem consEnv_substZeroInPlace {ctx : Nat} (ρ : Fin ctx → Nat) (a : Nat)
    (u : PV1Term false (ctx + 1)) :
    (fun i : Fin (ctx + 1) => evalTermPure (consEnv a ρ) (substZeroInPlace u i)) =
      consEnv (evalTermPure (consEnv a ρ) u) ρ := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => rfl

private theorem evalTermPure_halfVar0 {ctx : Nat} (ρ : Fin ctx → Nat) (a : Nat) :
    evalTermPure (consEnv a ρ) (halfTerm (.var 0)) = a / 2 := rfl

private theorem evalTermPure_zeroTerm {ctx : Nat} (ρ : Fin ctx → Nat) :
    evalTermPure ρ zeroTerm = 0 := rfl

/-- **Buss's (1986) Main `Σ₁ᵇ` Witnessing Theorem for Classical `S¹₂` (`PV₁` Form):**
Every `S12Proof Γ Δ` yields an explicit pure Cobham `PV₁` function `f : PV1Func false (ctx + 1)`
that transforms any conjunctive witness `w` for `Γ` (under assignment `ρ`) into a disjunctive
witness `f(w, ρ)` for `Δ`. -/
theorem s12_sigma1b_witnessing_pv1 {ctx : Nat} {Γ Δ : List (BussForm ctx)}
    (π : S12Proof Γ Δ) :
    ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ = true → witnessAny ρ (evalPV1Pure f (consEnv w ρ)) Δ = true := by
  induction π with
  | ax h1 h2 _ =>
      obtain ⟨fExt, hfExt⟩ := exists_extractMemFunc h1
      obtain ⟨fInj, hfInj⟩ := exists_injectMemFunc h2
      refine ⟨.comp fInj (fun _ => .comp fExt (fun _ => .proj 0)), fun ρ w hw => ?_⟩
      simp only [evalPV1Pure_comp, evalPV1Pure_proj, consEnv_zero]
      exact hfInj ρ _ (hfExt ρ w hw)
  | @basicAx ctx' Γ Δ φ hax hmem =>
      obtain ⟨fInj, hfInj⟩ := exists_injectMemFunc hmem
      refine ⟨.comp fInj (fun _ => .comp (sigma0bWitnessFunc φ) (fun i => .proj i.succ)),
        fun ρ w _ => ?_⟩
      simp only [evalPV1Pure_comp, evalPV1Pure_proj, consEnv_succ]
      exact hfInj ρ _ (witnessBool_sigma0bWitnessFunc φ (bussBasicAx_isSigma0b hax) ρ
        (bussBasicAx_sound ρ hax))
  | botL h =>
      obtain ⟨fExt, hfExt⟩ := exists_extractMemFunc h
      refine ⟨.zero _, fun ρ w hw => ?_⟩
      have hb := hfExt ρ w hw
      cases hb
  | topR h =>
      obtain ⟨fInj, hfInj⟩ := exists_injectMemFunc h
      refine ⟨.comp fInj (fun _ => .zero _), fun ρ w _ => ?_⟩
      exact hfInj ρ 0 rfl
  | weaken hΓ hΔ hS1 _ ih =>
      obtain ⟨f, hf⟩ := ih
      obtain ⟨fProj, hfProj⟩ := exists_projAllFunc hΓ
      obtain ⟨fInj, hfInj⟩ := exists_injAnyFunc hΔ hS1
      let fSub : PV1Func false _ :=
        .comp f (Fin.cases (.comp fProj (fun _ => .proj 0)) (fun i => .proj i.succ))
      refine ⟨.comp fInj (Fin.cases fSub (fun i => .proj i.succ)), fun ρ w hw => ?_⟩
      rw [evalPV1Pure_comp_cons_succ]
      apply hfInj ρ
      dsimp only [fSub]
      rw [evalPV1Pure_comp_cons_succ]
      exact hf ρ _ (hfProj ρ w hw)
  | eqRefl t h =>
      obtain ⟨fInj, hfInj⟩ := exists_injectMemFunc h
      refine ⟨.comp fInj (fun _ => .zero _), fun ρ w _ => ?_⟩
      exact hfInj ρ 0 (decide_eq_true rfl)
  | eqSubst t₁ t₂ φ _ =>
      refine ⟨pairFn (fstFn (sndFn (.proj 0))) (.zero _), fun ρ w hw => ?_⟩
      simp only [witnessAll, Bool.and_eq_true] at hw
      have heq : evalTermPure ρ t₁ = evalTermPure ρ t₂ := of_decide_eq_true hw.1
      have hsub := hw.2.1
      rw [witnessBool_subst, consEnv_substOne, heq] at hsub
      simp only [evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj,
        consEnv_zero, witnessAny, fstNat_pairNat, Bool.or_eq_true]
      left
      rw [witnessBool_subst, consEnv_substOne]
      exact hsub
  | @negL ctx' Γ Δ φ h0 _ ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨sndFn (.comp f (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ))),
        fun ρ w hw => ?_⟩
      simp only [witnessAll, Bool.and_eq_true] at hw
      have hneg : evalSigma0b ρ φ = false := by
        simpa only [witnessBool, Bool.not_eq_true'] using hw.1
      have hres := hf ρ (sndNat w) hw.2
      simp only [witnessAny, Bool.or_eq_true] at hres
      rw [evalPV1Pure_sndFn, evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
      rcases hres with hφ | hΔ
      · have hsat := witnessBool_implies_sat ρ _ (isSigma1b_of_isSigma0b h0) hφ
        have ht := (evalSigma0b_iff_sat ρ h0).mpr hsat
        rw [hneg] at ht; cases ht
      · exact hΔ
  | @negR ctx' Γ Δ φ h0 _ ih =>
      obtain ⟨f, hf⟩ := ih
      let chk : PV1Func false (ctx' + 1) := .comp (sigma0bFunc φ) (fun i => .proj i.succ)
      let wφ : PV1Func false (ctx' + 1) := .comp (sigma0bWitnessFunc φ) (fun i => .proj i.succ)
      let fCall : PV1Func false (ctx' + 1) :=
        .comp f (Fin.cases (pairFn wφ (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteFn chk (pairFn (.zero _) fCall) (pairFn (.zero _) (.zero _)), fun ρ w hw => ?_⟩
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) = if evalSigma0b ρ φ then 1 else 0 :=
        evalPV1Pure_sigma0bFunc φ h0 ρ
      rw [hchk]
      cases hb : evalSigma0b ρ φ with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_pairFn, witnessAny,
            fstNat_pairNat, witnessBool, hb, Bool.not_false, Bool.true_or]
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, witnessAny,
            sndNat_pairNat, Bool.or_eq_true]
          right
          dsimp only [fCall]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn]
          apply hf ρ
          simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          exact ⟨witnessBool_sigma0bWitnessFunc φ h0 ρ hb, hw⟩
  | @conjL ctx' _ _ _ _ _ ih =>
      obtain ⟨f, hf⟩ := ih
      let wNew : PV1Func false (ctx' + 1) :=
        pairFn (fstFn (fstFn (.proj 0))) (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0)))
      refine ⟨.comp f (Fin.cases wNew (fun i => .proj i.succ)), fun ρ w hw => ?_⟩
      simp only [witnessAll, witnessBool, Bool.and_eq_true] at hw
      rw [evalPV1Pure_comp_cons_succ]
      apply hf ρ
      simp only [wNew, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn, evalPV1Pure_proj,
        consEnv_zero, witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
      exact ⟨hw.1.1, hw.1.2, hw.2⟩
  | @conjR ctx' Γ Δ φ ψ hΔ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      let chk1 : PV1Func false (ctx' + 1) :=
        .comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn f1) (fun i => .proj i.succ))
      let chk2 : PV1Func false (ctx' + 1) :=
        .comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn f2) (fun i => .proj i.succ))
      let outBoth : PV1Func false (ctx' + 1) := pairFn (pairFn (fstFn f1) (fstFn f2)) (.zero _)
      refine ⟨iteFn chk1 (pairFn (.zero _) (sndFn f1))
        (iteFn chk2 (pairFn (.zero _) (sndFn f2)) outBoth), fun ρ w hw => ?_⟩
      have hr1 := hf1 ρ w hw
      have hr2 := hf2 ρ w hw
      simp only [witnessAny, Bool.or_eq_true] at hr1 hr2
      rw [evalPV1Pure_iteFn]
      have hc1 : evalPV1Pure chk1 (consEnv w ρ) =
          if witnessAny ρ (sndNat (evalPV1Pure f1 (consEnv w ρ))) Δ then 1 else 0 := by
        dsimp only [chk1]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
        exact evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ _
      rw [hc1]
      cases h1Δ : witnessAny ρ (sndNat (evalPV1Pure f1 (consEnv w ρ))) Δ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, evalPV1Pure_sndFn,
            witnessAny, sndNat_pairNat, Bool.or_eq_true]
          exact Or.inr h1Δ
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_iteFn]
          have hc2 : evalPV1Pure chk2 (consEnv w ρ) =
              if witnessAny ρ (sndNat (evalPV1Pure f2 (consEnv w ρ))) Δ then 1 else 0 := by
            dsimp only [chk2]
            rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
            exact evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ _
          rw [hc2]
          cases h2Δ : witnessAny ρ (sndNat (evalPV1Pure f2 (consEnv w ρ))) Δ with
          | true =>
              simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, evalPV1Pure_sndFn,
                witnessAny, sndNat_pairNat, Bool.or_eq_true]
              exact Or.inr h2Δ
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, outBoth, evalPV1Pure_pairFn,
                evalPV1Pure_fstFn, witnessAny, witnessBool, fstNat_pairNat, sndNat_pairNat,
                Bool.or_eq_true, Bool.and_eq_true]
              left
              rcases hr1 with hφ | hbad
              · rcases hr2 with hψ | hbad2
                · exact ⟨hφ, hψ⟩
                · rw [h2Δ] at hbad2; cases hbad2
              · rw [h1Δ] at hbad; cases hbad
  | @disjL ctx' Γ Δ φ ψ hφ _ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      let chk : PV1Func false (ctx' + 1) :=
        .comp (witnessCheckFunc φ) (Fin.cases (fstFn (fstFn (.proj 0))) (fun i => .proj i.succ))
      let b1 : PV1Func false (ctx' + 1) :=
        .comp f1 (Fin.cases (pairFn (fstFn (fstFn (.proj 0))) (sndFn (.proj 0)))
          (fun i => .proj i.succ))
      let b2 : PV1Func false (ctx' + 1) :=
        .comp f2 (Fin.cases (pairFn (sndFn (fstFn (.proj 0))) (sndFn (.proj 0)))
          (fun i => .proj i.succ))
      refine ⟨iteFn chk b1 b2, fun ρ w hw => ?_⟩
      simp only [witnessAll, witnessBool, Bool.and_eq_true, Bool.or_eq_true] at hw
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) =
          if witnessBool ρ (fstNat (fstNat w)) φ then 1 else 0 := by
        dsimp only [chk]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_fstFn, evalPV1Pure_fstFn]
        exact evalPV1Pure_witnessCheckFunc φ hφ ρ _
      rw [hchk]
      cases hb : witnessBool ρ (fstNat (fstNat w)) φ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          dsimp only [b1]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_fstFn,
            evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
          apply hf1 ρ
          simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          exact ⟨hb, hw.2⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [b2]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn, evalPV1Pure_sndFn, evalPV1Pure_fstFn,
            evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv_zero]
          apply hf2 ρ
          simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          rcases hw.1 with hbad | hψ
          · rw [hb] at hbad; cases hbad
          · exact ⟨hψ, hw.2⟩
  | disjR _ ih =>
      obtain ⟨f, hf⟩ := ih
      refine ⟨pairFn (pairFn (fstFn f) (fstFn (sndFn f))) (sndFn (sndFn f)), fun ρ w hw => ?_⟩
      have hr := hf ρ w hw
      simp only [witnessAny, Bool.or_eq_true] at hr
      simp only [evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn, witnessAny, witnessBool,
        fstNat_pairNat, sndNat_pairNat, Bool.or_eq_true]
      rcases hr with hφ | (hψ | hΔ)
      · exact Or.inl (Or.inl hφ)
      · exact Or.inl (Or.inr hψ)
      · exact Or.inr hΔ
  | @implL ctx' Γ Δ φ ψ h0 _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      let chk : PV1Func false (ctx' + 1) := .comp (sigma0bFunc φ) (fun i => .proj i.succ)
      let bTrue : PV1Func false (ctx' + 1) :=
        .comp f2 (Fin.cases (pairFn (fstFn (.proj 0)) (sndFn (.proj 0)))
          (fun i => .proj i.succ))
      let bFalse : PV1Func false (ctx' + 1) :=
        sndFn (.comp f1 (Fin.cases (sndFn (.proj 0)) (fun i => .proj i.succ)))
      refine ⟨iteFn chk bTrue bFalse, fun ρ w hw => ?_⟩
      simp only [witnessAll, witnessBool, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hw
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) = if evalSigma0b ρ φ then 1 else 0 :=
        evalPV1Pure_sigma0bFunc φ h0 ρ
      rw [hchk]
      cases hb : evalSigma0b ρ φ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          dsimp only [bTrue]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_sndFn,
            evalPV1Pure_proj, consEnv_zero]
          apply hf2 ρ
          simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          rcases hw.1 with hbad | hψ
          · rw [hb] at hbad; cases hbad
          · exact ⟨hψ, hw.2⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [bFalse]
          rw [evalPV1Pure_sndFn, evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
          have hr1 := hf1 ρ (sndNat w) hw.2
          simp only [witnessAny, Bool.or_eq_true] at hr1
          rcases hr1 with hφ | hΔ
          · have hsat := witnessBool_implies_sat ρ _ (isSigma1b_of_isSigma0b h0) hφ
            have ht := (evalSigma0b_iff_sat ρ h0).mpr hsat
            rw [hb] at ht; cases ht
          · exact hΔ
  | @implR ctx' Γ Δ φ ψ h0 _ ih =>
      obtain ⟨f, hf⟩ := ih
      let chk : PV1Func false (ctx' + 1) := .comp (sigma0bFunc φ) (fun i => .proj i.succ)
      let wφ : PV1Func false (ctx' + 1) := .comp (sigma0bWitnessFunc φ) (fun i => .proj i.succ)
      let fCall : PV1Func false (ctx' + 1) :=
        .comp f (Fin.cases (pairFn wφ (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteFn chk fCall (pairFn (.zero _) (.zero _)), fun ρ w hw => ?_⟩
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) = if evalSigma0b ρ φ then 1 else 0 :=
        evalPV1Pure_sigma0bFunc φ h0 ρ
      rw [hchk]
      cases hb : evalSigma0b ρ φ with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_pairFn, witnessAny,
            fstNat_pairNat, witnessBool, hb, Bool.not_false, Bool.true_or]
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          dsimp only [fCall]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn]
          have hr := hf ρ (pairNat (evalPV1Pure (sigma0bWitnessFunc φ) ρ) w) (by
            simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
            exact ⟨witnessBool_sigma0bWitnessFunc φ h0 ρ hb, hw⟩)
          simp only [witnessAny, Bool.or_eq_true] at hr ⊢
          rcases hr with hψ | hΔ
          · left; simp only [witnessBool, Bool.or_eq_true]; exact Or.inr hψ
          · exact Or.inr hΔ
  | @cut ctx' Γ Δ A hA _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      let chk : PV1Func false (ctx' + 1) :=
        .comp (witnessCheckFunc A) (Fin.cases (fstFn f1) (fun i => .proj i.succ))
      let bA : PV1Func false (ctx' + 1) :=
        .comp f2 (Fin.cases (pairFn (fstFn f1) (.proj 0)) (fun i => .proj i.succ))
      refine ⟨iteFn chk bA (sndFn f1), fun ρ w hw => ?_⟩
      have hr1 := hf1 ρ w hw
      simp only [witnessAny, Bool.or_eq_true] at hr1
      rw [evalPV1Pure_iteFn]
      have hchk : evalPV1Pure chk (consEnv w ρ) =
          if witnessBool ρ (fstNat (evalPV1Pure f1 (consEnv w ρ))) A then 1 else 0 := by
        dsimp only [chk]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_fstFn]
        exact evalPV1Pure_witnessCheckFunc A hA ρ _
      rw [hchk]
      cases hb : witnessBool ρ (fstNat (evalPV1Pure f1 (consEnv w ρ))) A with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero]
          dsimp only [bA]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn, evalPV1Pure_fstFn,
            evalPV1Pure_proj, consEnv_zero]
          apply hf2 ρ
          simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          exact ⟨hb, hw⟩
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_sndFn]
          rcases hr1 with hbad | hΔ
          · rw [hb] at hbad; cases hbad
          · exact hΔ
  | @exBL ctx' Γ Δ t φ _ ih =>
      obtain ⟨f, hf⟩ := ih
      let yFn : PV1Func false (ctx' + 1) := fstFn (fstFn (.proj 0))
      let vFn : PV1Func false (ctx' + 1) := sndFn (fstFn (.proj 0))
      let wNew : PV1Func false (ctx' + 1) := pairFn (.zero _) (pairFn vFn (sndFn (.proj 0)))
      refine ⟨.comp f (Fin.cases wNew (Fin.cases yFn (fun i => .proj i.succ))), fun ρ w hw => ?_⟩
      simp only [witnessAll, witnessBool, Bool.and_eq_true, decide_eq_true_eq] at hw
      rw [evalPV1Pure_comp_cons']
      have harg : consEnv (evalPV1Pure wNew (consEnv w ρ))
          (fun i => evalPV1Pure (Fin.cases yFn (fun j => .proj j.succ) i) (consEnv w ρ)) =
          consEnv (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w)))
            (consEnv (fstNat (fstNat w)) ρ) := by
        congr 1
        · simp [wNew, vFn, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_sndFn,
            evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv]
        · funext i; cases i using Fin.cases with
          | zero => simp [yFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv]
          | succ j => rfl
      rw [harg]
      have hres := hf (consEnv (fstNat (fstNat w)) ρ)
        (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w))) (by
          simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true,
            witnessAll_map_rename]
          refine ⟨?_, hw.1.2, hw.2⟩
          simp only [witnessBool, decide_eq_true_eq]
          change fstNat (fstNat w) ≤ evalTerm defaultOracleFamily (consEnv (fstNat (fstNat w)) ρ)
            (t.rename Fin.succ)
          rw [evalTerm_rename]
          exact hw.1.1)
      simp only [witnessAny_map_rename] at hres
      exact hres
  | @exBR ctx' Γ Δ t φ u hΔ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      let chk1 : PV1Func false (ctx' + 1) :=
        .comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn f1) (fun i => .proj i.succ))
      let chk2 : PV1Func false (ctx' + 1) :=
        .comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn f2) (fun i => .proj i.succ))
      let uLift : PV1Func false (ctx' + 1) := .comp u.toFunc (fun i => .proj i.succ)
      let outEx : PV1Func false (ctx' + 1) := pairFn (pairFn uLift (fstFn f2)) (.zero _)
      refine ⟨iteFn chk1 (pairFn (.zero _) (sndFn f1))
        (iteFn chk2 (pairFn (.zero _) (sndFn f2)) outEx), fun ρ w hw => ?_⟩
      have hr1 := hf1 ρ w hw
      have hr2 := hf2 ρ w hw
      simp only [witnessAny, Bool.or_eq_true] at hr1 hr2
      rw [evalPV1Pure_iteFn]
      have hc1 : evalPV1Pure chk1 (consEnv w ρ) =
          if witnessAny ρ (sndNat (evalPV1Pure f1 (consEnv w ρ))) Δ then 1 else 0 := by
        dsimp only [chk1]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
        exact evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ _
      rw [hc1]
      cases h1Δ : witnessAny ρ (sndNat (evalPV1Pure f1 (consEnv w ρ))) Δ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, evalPV1Pure_sndFn,
            witnessAny, sndNat_pairNat, Bool.or_eq_true]
          exact Or.inr h1Δ
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_iteFn]
          have hc2 : evalPV1Pure chk2 (consEnv w ρ) =
              if witnessAny ρ (sndNat (evalPV1Pure f2 (consEnv w ρ))) Δ then 1 else 0 := by
            dsimp only [chk2]
            rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
            exact evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ _
          rw [hc2]
          cases h2Δ : witnessAny ρ (sndNat (evalPV1Pure f2 (consEnv w ρ))) Δ with
          | true =>
              simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, evalPV1Pure_sndFn,
                witnessAny, sndNat_pairNat, Bool.or_eq_true]
              exact Or.inr h2Δ
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, outEx, evalPV1Pure_pairFn,
                evalPV1Pure_fstFn, witnessAny, witnessBool, fstNat_pairNat, sndNat_pairNat,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              have hu : evalPV1Pure uLift (consEnv w ρ) = evalTermPure ρ u :=
                evalPV1Pure_termToFunc ρ u
              rw [hu]
              left
              rcases hr1 with hle | hbad
              · rcases hr2 with hφ | hbad2
                · rw [witnessBool_subst, consEnv_substOne] at hφ
                  exact ⟨of_decide_eq_true hle, hφ⟩
                · rw [h2Δ] at hbad2; cases hbad2
              · rw [h1Δ] at hbad; cases hbad
  | @exSharpL ctx' Γ Δ t φ _ ih =>
      obtain ⟨f, hf⟩ := ih
      let yFn : PV1Func false (ctx' + 1) := fstFn (fstFn (.proj 0))
      let vFn : PV1Func false (ctx' + 1) := sndFn (fstFn (.proj 0))
      let wNew : PV1Func false (ctx' + 1) := pairFn (.zero _) (pairFn vFn (sndFn (.proj 0)))
      refine ⟨.comp f (Fin.cases wNew (Fin.cases yFn (fun i => .proj i.succ))), fun ρ w hw => ?_⟩
      simp only [witnessAll, witnessBool, Bool.and_eq_true, decide_eq_true_eq] at hw
      rw [evalPV1Pure_comp_cons']
      have harg : consEnv (evalPV1Pure wNew (consEnv w ρ))
          (fun i => evalPV1Pure (Fin.cases yFn (fun j => .proj j.succ) i) (consEnv w ρ)) =
          consEnv (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w)))
            (consEnv (fstNat (fstNat w)) ρ) := by
        congr 1
        · simp [wNew, vFn, evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_sndFn,
            evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv]
        · funext i; cases i using Fin.cases with
          | zero => simp [yFn, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv]
          | succ j => rfl
      rw [harg]
      have hres := hf (consEnv (fstNat (fstNat w)) ρ)
        (pairNat 0 (pairNat (sndNat (fstNat w)) (sndNat w))) (by
          simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true,
            witnessAll_map_rename]
          refine ⟨?_, hw.1.2, hw.2⟩
          simp only [witnessBool, evalTermPure_bitLenTerm, decide_eq_true_eq]
          change fstNat (fstNat w) ≤ bitLen (evalTerm defaultOracleFamily
            (consEnv (fstNat (fstNat w)) ρ) (t.rename Fin.succ))
          rw [evalTerm_rename]
          exact hw.1.1)
      simp only [witnessAny_map_rename] at hres
      exact hres
  | @exSharpR ctx' Γ Δ t φ u hΔ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      let chk1 : PV1Func false (ctx' + 1) :=
        .comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn f1) (fun i => .proj i.succ))
      let chk2 : PV1Func false (ctx' + 1) :=
        .comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn f2) (fun i => .proj i.succ))
      let uLift : PV1Func false (ctx' + 1) := .comp u.toFunc (fun i => .proj i.succ)
      let outEx : PV1Func false (ctx' + 1) := pairFn (pairFn uLift (fstFn f2)) (.zero _)
      refine ⟨iteFn chk1 (pairFn (.zero _) (sndFn f1))
        (iteFn chk2 (pairFn (.zero _) (sndFn f2)) outEx), fun ρ w hw => ?_⟩
      have hr1 := hf1 ρ w hw
      have hr2 := hf2 ρ w hw
      simp only [witnessAny, Bool.or_eq_true] at hr1 hr2
      rw [evalPV1Pure_iteFn]
      have hc1 : evalPV1Pure chk1 (consEnv w ρ) =
          if witnessAny ρ (sndNat (evalPV1Pure f1 (consEnv w ρ))) Δ then 1 else 0 := by
        dsimp only [chk1]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
        exact evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ _
      rw [hc1]
      cases h1Δ : witnessAny ρ (sndNat (evalPV1Pure f1 (consEnv w ρ))) Δ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, evalPV1Pure_sndFn,
            witnessAny, sndNat_pairNat, Bool.or_eq_true]
          exact Or.inr h1Δ
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_iteFn]
          have hc2 : evalPV1Pure chk2 (consEnv w ρ) =
              if witnessAny ρ (sndNat (evalPV1Pure f2 (consEnv w ρ))) Δ then 1 else 0 := by
            dsimp only [chk2]
            rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]
            exact evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ _
          rw [hc2]
          cases h2Δ : witnessAny ρ (sndNat (evalPV1Pure f2 (consEnv w ρ))) Δ with
          | true =>
              simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, evalPV1Pure_sndFn,
                witnessAny, sndNat_pairNat, Bool.or_eq_true]
              exact Or.inr h2Δ
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, outEx, evalPV1Pure_pairFn,
                evalPV1Pure_fstFn, witnessAny, witnessBool, fstNat_pairNat, sndNat_pairNat,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
              have hu : evalPV1Pure uLift (consEnv w ρ) = evalTermPure ρ u :=
                evalPV1Pure_termToFunc ρ u
              rw [hu]
              left
              rcases hr1 with hle | hbad
              · rcases hr2 with hφ | hbad2
                · rw [witnessBool_subst, consEnv_substOne] at hφ
                  have hle' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
                    simpa only [witnessBool, evalTermPure_bitLenTerm, decide_eq_true_eq] using hle
                  exact ⟨hle', hφ⟩
                · rw [h2Δ] at hbad2; cases hbad2
              · rw [h1Δ] at hbad; cases hbad
  | @allSharpL ctx' Γ Δ t φ u hΔ _ _ ih1 ih2 =>
      obtain ⟨f1, hf1⟩ := ih1
      obtain ⟨f2, hf2⟩ := ih2
      let wTail : PV1Func false (ctx' + 1) := sndFn (.proj 0)
      let f1Call : PV1Func false (ctx' + 1) := .comp f1 (Fin.cases wTail (fun i => .proj i.succ))
      let chk1 : PV1Func false (ctx' + 1) :=
        .comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn f1Call) (fun i => .proj i.succ))
      let uLift : PV1Func false (ctx' + 1) := .comp u.toFunc (fun i => .proj i.succ)
      let wInst : PV1Func false (ctx' + 1) := .comp seqGetPV1Func (vec2 (fstFn (.proj 0)) uLift)
      let f2Call : PV1Func false (ctx' + 1) :=
        .comp f2 (Fin.cases (pairFn wInst wTail) (fun i => .proj i.succ))
      refine ⟨iteFn chk1 (sndFn f1Call) f2Call, fun ρ w hw => ?_⟩
      simp only [witnessAll, witnessBool, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hw
      have hr1 := hf1 ρ (sndNat w) hw.2
      simp only [witnessAny, Bool.or_eq_true] at hr1
      rw [evalPV1Pure_iteFn]
      have hf1eq : evalPV1Pure f1Call (consEnv w ρ) = evalPV1Pure f1 (consEnv (sndNat w) ρ) := by
        dsimp only [f1Call, wTail]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn]; rfl
      have hc1 : evalPV1Pure chk1 (consEnv w ρ) =
          if witnessAny ρ (sndNat (evalPV1Pure f1 (consEnv (sndNat w) ρ))) Δ then 1 else 0 := by
        dsimp only [chk1]
        rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_sndFn, hf1eq]
        exact evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ _
      rw [hc1]
      cases h1Δ : witnessAny ρ (sndNat (evalPV1Pure f1 (consEnv (sndNat w) ρ))) Δ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_sndFn, hf1eq]
          exact h1Δ
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          dsimp only [f2Call]
          rw [evalPV1Pure_comp_cons_succ, evalPV1Pure_pairFn]
          apply hf2 ρ
          simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true]
          rcases hr1 with hle | hbad
          · have hle' : evalTermPure ρ u ≤ bitLen (evalTermPure ρ t) := by
              simpa only [witnessBool, evalTermPure_bitLenTerm, decide_eq_true_eq] using hle
            have hwInst : evalPV1Pure wInst (consEnv w ρ) = seqGetNat (fstNat w) (evalTermPure ρ u) := by
              dsimp only [wInst, uLift]
              rw [evalPV1Pure_comp, evalPV1Pure_seqGetPV1Func]
              simp only [vec2_zero, vec2_one, evalPV1Pure_fstFn, evalPV1Pure_proj, consEnv_zero]
              exact congrArg (seqGetNat (fstNat w)) (evalPV1Pure_termToFunc ρ u)
            have hwTail : evalPV1Pure wTail (consEnv w ρ) = sndNat w :=
              evalPV1Pure_sndFn (.proj 0) (consEnv w ρ)
            rw [hwInst, hwTail, witnessBool_subst, consEnv_substOne]
            exact ⟨hw.1 (evalTermPure ρ u) (by omega), hw.2⟩
          · rw [h1Δ] at hbad; cases hbad
  | @allSharpR ctx' Γ Δ t φ _ hΔ _ ih =>
      obtain ⟨f, hf⟩ := ih
      -- Call `f` at `(pair 0 w, y, ρ)` given inputs `(y, w, ρ) : Fin (ctx' + 2) → Nat`.
      let fAtY : PV1Func false (ctx' + 2) :=
        .comp f (Fin.cases (pairFn (.zero _) (.proj 1))
          (Fin.cases (.proj 0) (fun i => .proj i.succ.succ)))
      let entryFn : PV1Func false (ctx' + 2) := fstFn fAtY
      let deltaAtY : PV1Func false (ctx' + 2) := sndFn fAtY
      let chkDeltaY : PV1Func false (ctx' + 2) :=
        .comp (witnessAnyCheckFunc Δ) (Fin.cases deltaAtY (fun i => .proj i.succ.succ))
      -- Scan `y ∈ {0, ..., |t ρ|}` for any index witnessing `Δ`.
      let scanStep : PV1Func false (ctx' + 3) :=
        let yCur : PV1Func false (ctx' + 3) := .comp bitLenFunc (fun _ => .proj 0)
        iteFn (.comp chkDeltaY (Fin.cases yCur (Fin.cases (.proj 2) (fun i => .proj i.succ.succ.succ))))
          yCur (.proj 1)
      let lenTerm : PV1Func false (ctx' + 1) := .comp t.toFunc (fun i => .proj i.succ)
      let yFound : PV1Func false (ctx' + 1) :=
        .comp (.lrn (.zero (ctx' + 1)) scanStep scanStep (.proj 0))
          (Fin.cases lenTerm (fun i => .proj i))
      let chkFound : PV1Func false (ctx' + 1) :=
        .comp chkDeltaY (Fin.cases yFound (fun i => .proj i))
      let deltaFound : PV1Func false (ctx' + 1) :=
        .comp deltaAtY (Fin.cases yFound (fun i => .proj i))
      let wPoly := (lenPoly entryFn).comp ((lenPoly lenTerm).max PolyBound.id)
      let seqFn : PV1Func false (ctx' + 1) :=
        buildSeqPV1Func lenTerm (polyBoundFunc (b := false) (ctx' + 1) wPoly) entryFn
      refine ⟨iteFn chkFound (pairFn (.zero _) deltaFound) (pairFn seqFn (.zero _)),
        fun ρ w hw => ?_⟩
      have hfAtY_eq : ∀ y : Nat, evalPV1Pure fAtY (consEnv y (consEnv w ρ)) =
          evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)) := fun y => by
        dsimp only [fAtY]
        rw [evalPV1Pure_comp_cons']
        congr 1; congr 1
        · simp only [evalPV1Pure_pairFn, evalPV1Pure_zero, evalPV1Pure_proj]; rfl
        · funext i; cases i using Fin.cases <;> rfl
      have hchkY_eq : ∀ y : Nat, evalPV1Pure chkDeltaY (consEnv y (consEnv w ρ)) =
          if witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)))) Δ
          then 1 else 0 := fun y => by
        dsimp only [chkDeltaY, deltaAtY]
        rw [evalPV1Pure_comp_cons']
        have harg : consEnv (evalPV1Pure (sndFn fAtY) (consEnv y (consEnv w ρ)))
            (fun i => evalPV1Pure (.proj i.succ.succ) (consEnv y (consEnv w ρ))) =
            consEnv (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)))) ρ := by
          congr 1; rw [evalPV1Pure_sndFn, hfAtY_eq]
        rw [harg]
        exact evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ _
      have hfSpec : ∀ y : Nat, y ≤ bitLen (evalTermPure ρ t) →
          witnessBool (consEnv y ρ)
              (fstNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)))) φ = true ∨
            witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)))) Δ = true := by
        intro y hy
        have hres := hf (consEnv y ρ) (pairNat 0 w) (by
          simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true,
            witnessAll_map_rename]
          refine ⟨?_, hw⟩
          simp only [witnessBool, evalTermPure_bitLenTerm, decide_eq_true_eq]
          change y ≤ bitLen (evalTerm defaultOracleFamily (consEnv y ρ) (t.rename Fin.succ))
          rw [evalTerm_rename]
          exact hy)
        simp only [witnessAny, witnessAny_map_rename, Bool.or_eq_true] at hres
        exact hres
      have hscan : ∀ cur : Nat,
          let y := evalPV1Pure (.lrn (.zero (ctx' + 1)) scanStep scanStep (.proj 0))
            (consEnv cur (consEnv w ρ))
          y ≤ bitLen cur ∧
          ((∃ z, z ≤ bitLen cur ∧
              witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv z ρ)))) Δ = true) →
            witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv y ρ)))) Δ = true) := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind c ihc =>
            cases c with
            | zero =>
                dsimp only
                rw [evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN, bitLen_zero]
                refine ⟨Nat.le_refl 0, ?_⟩
                rintro ⟨z, hz, hok⟩
                have hz0 : z = 0 := by omega
                subst hz0; exact hok
            | succ m =>
                dsimp only
                have hprev := ihc ((m + 1) / 2) (by omega)
                have hbit : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 := bitLen_pos (Nat.succ_ne_zero m)
                rw [evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN]
                simp only [ite_self]
                set prev := evalLRN (evalPV1Pure (.zero (ctx' + 1)) (consEnv w ρ))
                  (fun cur prev => evalPV1Pure scanStep (consEnv cur (consEnv prev (consEnv w ρ))))
                  (fun cur prev => evalPV1Pure scanStep (consEnv cur (consEnv prev (consEnv w ρ))))
                  (fun cur => evalPV1Pure (.proj 0) (consEnv cur (consEnv w ρ))) ((m + 1) / 2)
                have hprevEq : prev = evalPV1Pure (.lrn (.zero (ctx' + 1)) scanStep scanStep (.proj 0))
                    (consEnv ((m + 1) / 2) (consEnv w ρ)) := rfl
                have hstepEq : evalPV1Pure scanStep (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                    if witnessAny ρ
                        (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv (bitLen (m + 1)) ρ)))) Δ
                    then bitLen (m + 1) else prev := by
                  dsimp only [scanStep]
                  rw [evalPV1Pure_iteFn, evalPV1Pure_comp_cons']
                  have harg : consEnv (evalPV1Pure (.comp bitLenFunc (fun _ => .proj 0))
                      (consEnv (m + 1) (consEnv prev (consEnv w ρ))))
                      (fun i => evalPV1Pure (Fin.cases (.proj 2) (fun j => .proj j.succ.succ.succ) i)
                        (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) =
                      consEnv (bitLen (m + 1)) (consEnv w ρ) := by
                    congr 1
                    · exact evalPV1Pure_bitLenFunc (fun _ => m + 1)
                    · funext i; cases i using Fin.cases <;> rfl
                  rw [harg, hchkY_eq]
                  cases witnessAny ρ
                      (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv (bitLen (m + 1)) ρ)))) Δ with
                  | true =>
                      simp only [↓reduceIte, Nat.one_ne_zero]
                      exact evalPV1Pure_bitLenFunc (fun _ => m + 1)
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rfl
                change min (evalPV1Pure scanStep (consEnv (m + 1) (consEnv prev (consEnv w ρ))))
                    (m + 1) ≤ bitLen (m + 1) ∧
                  ((∃ z, z ≤ bitLen (m + 1) ∧ witnessAny ρ
                      (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv z ρ)))) Δ = true) →
                    witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w)
                      (consEnv (min (evalPV1Pure scanStep
                        (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) (m + 1)) ρ)))) Δ = true)
                rw [hstepEq]
                cases hcur : witnessAny ρ
                    (sndNat (evalPV1Pure f (consEnv (pairNat 0 w) (consEnv (bitLen (m + 1)) ρ)))) Δ with
                | true =>
                    simp only [↓reduceIte]
                    rw [Nat.min_eq_left (bitLen_le_self (m + 1))]
                    exact ⟨Nat.le_refl _, fun _ => hcur⟩
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hle : prev ≤ m + 1 := Nat.le_trans hprev.1
                      (Nat.le_trans (by omega : bitLen ((m + 1) / 2) ≤ bitLen (m + 1))
                        (bitLen_le_self (m + 1)))
                    rw [Nat.min_eq_left hle]
                    refine ⟨by omega, ?_⟩
                    rintro ⟨z, hz, hok⟩
                    rcases Decidable.em (z = bitLen (m + 1)) with hzeq | hzeq
                    · subst hzeq; rw [hcur] at hok; cases hok
                    · exact hprev.2 ⟨z, by omega, hok⟩
      have hlenEq : evalPV1Pure lenTerm (consEnv w ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc ρ t
      have hyFoundEq : evalPV1Pure yFound (consEnv w ρ) =
          evalPV1Pure (.lrn (.zero (ctx' + 1)) scanStep scanStep (.proj 0))
            (consEnv (evalTermPure ρ t) (consEnv w ρ)) := by
        dsimp only [yFound]
        rw [evalPV1Pure_comp_cons_proj, hlenEq]
      have hscanT := hscan (evalTermPure ρ t)
      rw [evalPV1Pure_iteFn]
      have hchkF : evalPV1Pure chkFound (consEnv w ρ) =
          if witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w)
            (consEnv (evalPV1Pure yFound (consEnv w ρ)) ρ)))) Δ then 1 else 0 := by
        dsimp only [chkFound]
        rw [evalPV1Pure_comp_cons_proj, hchkY_eq]
      rw [hchkF]
      cases hhit : witnessAny ρ (sndNat (evalPV1Pure f (consEnv (pairNat 0 w)
          (consEnv (evalPV1Pure yFound (consEnv w ρ)) ρ)))) Δ with
      | true =>
          simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_pairFn, witnessAny,
            sndNat_pairNat, Bool.or_eq_true]
          right
          dsimp only [deltaFound, deltaAtY]
          rw [evalPV1Pure_comp_cons_proj, evalPV1Pure_sndFn, hfAtY_eq]
          exact hhit
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, evalPV1Pure_pairFn, witnessAny,
            fstNat_pairNat, witnessBool, Bool.or_eq_true, List.all_eq_true, List.mem_range]
          left
          intro y hy
          have hyLe : y ≤ bitLen (evalTermPure ρ t) := by omega
          have hfit : bitLen (evalPV1Pure entryFn (consEnv y (consEnv w ρ))) ≤
              bitLen (evalPV1Pure (polyBoundFunc (b := false) (ctx' + 1) wPoly) (consEnv w ρ)) := by
            apply bitLen_mono
            apply le_evalPV1_polyBoundFunc_of_bitLen
            refine Nat.le_trans (pv1_poly_bitLen entryFn (consEnv y (consEnv w ρ))) ?_
            have hmb : maxBitLen (consEnv y (consEnv w ρ)) ≤
                ((lenPoly lenTerm).max PolyBound.id).eval (maxBitLen (consEnv w ρ)) := by
              rw [maxBitLen_consEnv]
              apply Nat.max_le.mpr
              constructor
              · have h1 : bitLen y ≤ bitLen (evalPV1Pure lenTerm (consEnv w ρ)) := by
                  rw [hlenEq]; exact Nat.le_trans (bitLen_le_self y) hyLe
                exact Nat.le_trans (Nat.le_trans h1 (pv1_poly_bitLen lenTerm (consEnv w ρ)))
                  (PolyBound.le_eval_max_left _ _ _)
              · exact Nat.le_trans (by rw [PolyBound.eval_id]; exact Nat.le_succ _)
                  (PolyBound.le_eval_max_right _ _ _)
            exact Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_comp _ _ _)
          dsimp only [seqFn]
          rw [seqGetNat_buildSeqPV1Func _ _ _ (consEnv w ρ) y (by rw [hlenEq]; exact hyLe) hfit]
          dsimp only [entryFn]
          rw [evalPV1Pure_fstFn, hfAtY_eq]
          rcases hfSpec y hyLe with hφ | hΔbad
          · exact hφ
          · have hfound := hscanT.2 ⟨y, hyLe, hΔbad⟩
            rw [← hyFoundEq, hhit] at hfound
            cases hfound
  | @pind ctx' Γ Δ φ t _ hΔ _ _ ihBase ihStep =>
      obtain ⟨fBase, hfBase⟩ := ihBase
      obtain ⟨fStep, hfStep⟩ := ihStep
      -- State at each `cur` is a trimmed pair `(w_φ, w_Δ)` for `φ(cur) :: Δ`.
      let pState : PolyBound :=
        let m := (witBoundPoly φ).max (witAnyBoundPoly Δ)
        (m.add m).add (PolyBound.const 1)
      let baseTrim : PV1Func false (ctx' + 1) :=
        pairFn
          (.comp (trimWitnessFunc φ)
            (Fin.cases (fstFn fBase) (Fin.cases (.zero (ctx' + 1)) (fun i => .proj i.succ))))
          (.comp (trimAnyFunc Δ) (Fin.cases (sndFn fBase) (fun i => .proj i.succ)))
      let chkPrevΔ : PV1Func false (ctx' + 3) :=
        .comp (witnessAnyCheckFunc Δ) (Fin.cases (sndFn (.proj 1)) (fun i => .proj i.succ.succ.succ))
      let rStep : PV1Func false (ctx' + 3) :=
        .comp fStep (Fin.cases (pairFn (fstFn (.proj 1)) (.proj 2))
          (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ)))
      let stepTrim : PV1Func false (ctx' + 3) :=
        pairFn
          (.comp (trimWitnessFunc φ)
            (Fin.cases (fstFn rStep) (Fin.cases (.proj 0) (fun i => .proj i.succ.succ.succ))))
          (.comp (trimAnyFunc Δ) (Fin.cases (sndFn rStep) (fun i => .proj i.succ.succ.succ)))
      let stepFn : PV1Func false (ctx' + 3) :=
        iteFn chkPrevΔ (.proj 1) stepTrim
      let loopFn : PV1Func false (ctx' + 2) :=
        .lrn baseTrim stepFn stepFn (polyBoundFunc (b := false) (ctx' + 2) pState)
      let lenTerm : PV1Func false (ctx' + 1) := .comp t.toFunc (fun i => .proj i.succ)
      refine ⟨.comp loopFn (Fin.cases lenTerm (fun i => .proj i)), fun ρ w hw => ?_⟩
      have hinv : ∀ cur : Nat,
          let st := evalPV1Pure loopFn (consEnv cur (consEnv w ρ))
          bitLen st ≤ pState.eval (maxBitLen (consEnv cur ρ)) ∧
          (witnessBool (consEnv cur ρ) (fstNat st) φ = true ∨
            witnessAny ρ (sndNat st) Δ = true) := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind c ihc =>
            cases c with
            | zero =>
                dsimp only
                rw [evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN]
                have hbaseEq : evalPV1Pure baseTrim (consEnv w ρ) =
                    pairNat
                      (evalPV1Pure (trimWitnessFunc φ)
                        (consEnv (fstNat (evalPV1Pure fBase (consEnv w ρ))) (consEnv 0 ρ)))
                      (evalPV1Pure (trimAnyFunc Δ)
                        (consEnv (sndNat (evalPV1Pure fBase (consEnv w ρ))) ρ)) := by
                  dsimp only [baseTrim]
                  rw [evalPV1Pure_pairFn, evalPV1Pure_comp_cons', evalPV1Pure_comp_cons_succ,
                    evalPV1Pure_sndFn]
                  congr 1; congr 1; congr 1
                  · exact evalPV1Pure_fstFn _ _
                  · funext i; cases i using Fin.cases <;> rfl
                rw [hbaseEq]
                have h1 := trimWitnessFunc_spec φ (consEnv 0 ρ)
                  (fstNat (evalPV1Pure fBase (consEnv w ρ)))
                have h2 := trimAnyFunc_spec Δ ρ (sndNat (evalPV1Pure fBase (consEnv w ρ)))
                have h2' : bitLen (evalPV1Pure (trimAnyFunc Δ)
                    (consEnv (sndNat (evalPV1Pure fBase (consEnv w ρ))) ρ)) ≤
                    (witAnyBoundPoly Δ).eval (maxBitLen (consEnv 0 ρ)) :=
                  Nat.le_trans h2.1 (PolyBound.eval_mono _ (by
                    rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _))
                refine ⟨pair_bitLen_poly_bound h1.1 h2', ?_⟩
                have hr0 := hfBase ρ w hw
                simp only [witnessAny, Bool.or_eq_true] at hr0
                simp only [fstNat_pairNat, sndNat_pairNat]
                rcases hr0 with hφ0 | hΔ0
                · rw [witnessBool_subst, consEnv_substOne, evalTermPure_zeroTerm] at hφ0
                  exact Or.inl (h1.2 hφ0)
                · exact Or.inr (h2.2 hΔ0)
            | succ m =>
                dsimp only
                have hprev := ihc ((m + 1) / 2) (by omega)
                rw [evalPV1Pure_lrn, consEnv_zero, tailEnv_consEnv, evalLRN]
                simp only [ite_self]
                set prev := evalLRN (evalPV1Pure baseTrim (consEnv w ρ))
                  (fun cur prev => evalPV1Pure stepFn (consEnv cur (consEnv prev (consEnv w ρ))))
                  (fun cur prev => evalPV1Pure stepFn (consEnv cur (consEnv prev (consEnv w ρ))))
                  (fun cur => evalPV1Pure (polyBoundFunc (b := false) (ctx' + 2) pState)
                    (consEnv cur (consEnv w ρ))) ((m + 1) / 2)
                have hprevEq : evalPV1Pure loopFn (consEnv ((m + 1) / 2) (consEnv w ρ)) = prev := rfl
                rw [hprevEq] at hprev
                have hmb_grow : maxBitLen (consEnv ((m + 1) / 2) ρ) ≤
                    maxBitLen (consEnv (m + 1) ρ) := by
                  rw [maxBitLen_consEnv, maxBitLen_consEnv]
                  have hle := bitLen_mono (Nat.div_le_self (m + 1) 2)
                  exact Nat.max_le.mpr ⟨Nat.le_trans hle (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
                have hmb_rho : maxBitLen ρ ≤ maxBitLen (consEnv (m + 1) ρ) := by
                  rw [maxBitLen_consEnv]; exact Nat.le_max_right _ _
                have hmb_full : maxBitLen (consEnv (m + 1) ρ) ≤
                    maxBitLen (consEnv (m + 1) (consEnv w ρ)) := by
                  rw [maxBitLen_consEnv, maxBitLen_consEnv, maxBitLen_consEnv]
                  exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
                    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
                have hchkEq : evalPV1Pure chkPrevΔ (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                    if witnessAny ρ (sndNat prev) Δ then 1 else 0 := by
                  dsimp only [chkPrevΔ]
                  rw [evalPV1Pure_comp_cons']
                  have harg : consEnv (evalPV1Pure (sndFn (.proj 1))
                      (consEnv (m + 1) (consEnv prev (consEnv w ρ))))
                      (fun i => evalPV1Pure (.proj i.succ.succ.succ)
                        (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) = consEnv (sndNat prev) ρ := by
                    congr 1; simp [evalPV1Pure_sndFn, evalPV1Pure_proj, consEnv]; rfl
                  rw [harg]
                  exact evalPV1Pure_witnessAnyCheckFunc Δ hΔ ρ (sndNat prev)
                have hstepProp :
                    let next := evalPV1Pure stepFn (consEnv (m + 1) (consEnv prev (consEnv w ρ)))
                    bitLen next ≤ pState.eval (maxBitLen (consEnv (m + 1) ρ)) ∧
                    (witnessBool (consEnv (m + 1) ρ) (fstNat next) φ = true ∨
                      witnessAny ρ (sndNat next) Δ = true) := by
                  dsimp only [stepFn]
                  rw [evalPV1Pure_iteFn, hchkEq]
                  cases hΔp : witnessAny ρ (sndNat prev) Δ with
                  | true =>
                      simp only [↓reduceIte, Nat.one_ne_zero, evalPV1Pure_proj]
                      have hp_eq : (consEnv (m + 1) (consEnv prev (consEnv w ρ))) 1 = prev := rfl
                      rw [hp_eq]
                      exact ⟨Nat.le_trans hprev.1 (PolyBound.eval_mono _ hmb_grow), Or.inr hΔp⟩
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hrStepEq : evalPV1Pure rStep (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                          evalPV1Pure fStep (consEnv (pairNat (fstNat prev) w) (consEnv (m + 1) ρ)) := by
                        dsimp only [rStep]
                        rw [evalPV1Pure_comp_cons']
                        congr 1; congr 1
                        · simp only [evalPV1Pure_pairFn, evalPV1Pure_fstFn, evalPV1Pure_proj]; rfl
                        · funext i; cases i using Fin.cases <;> rfl
                      have htrimEq : evalPV1Pure stepTrim (consEnv (m + 1) (consEnv prev (consEnv w ρ))) =
                          pairNat
                            (evalPV1Pure (trimWitnessFunc φ)
                              (consEnv (fstNat (evalPV1Pure fStep
                                (consEnv (pairNat (fstNat prev) w) (consEnv (m + 1) ρ))))
                                (consEnv (m + 1) ρ)))
                            (evalPV1Pure (trimAnyFunc Δ)
                              (consEnv (sndNat (evalPV1Pure fStep
                                (consEnv (pairNat (fstNat prev) w) (consEnv (m + 1) ρ)))) ρ)) := by
                        dsimp only [stepTrim]
                        rw [evalPV1Pure_pairFn, evalPV1Pure_comp_cons', evalPV1Pure_comp_cons']
                        congr 1
                        · congr 1; congr 1
                          · rw [evalPV1Pure_fstFn, hrStepEq]
                          · funext i; cases i using Fin.cases <;> rfl
                        · congr 1; congr 1
                          · rw [evalPV1Pure_sndFn, hrStepEq]
                      rw [htrimEq]
                      have h1 := trimWitnessFunc_spec φ (consEnv (m + 1) ρ)
                        (fstNat (evalPV1Pure fStep (consEnv (pairNat (fstNat prev) w) (consEnv (m + 1) ρ))))
                      have h2 := trimAnyFunc_spec Δ ρ
                        (sndNat (evalPV1Pure fStep (consEnv (pairNat (fstNat prev) w) (consEnv (m + 1) ρ))))
                      have h2' : bitLen (evalPV1Pure (trimAnyFunc Δ)
                          (consEnv (sndNat (evalPV1Pure fStep
                            (consEnv (pairNat (fstNat prev) w) (consEnv (m + 1) ρ)))) ρ)) ≤
                          (witAnyBoundPoly Δ).eval (maxBitLen (consEnv (m + 1) ρ)) :=
                        Nat.le_trans h2.1 (PolyBound.eval_mono _ hmb_rho)
                      refine ⟨pair_bitLen_poly_bound h1.1 h2', ?_⟩
                      have hφPrev : witnessBool (consEnv ((m + 1) / 2) ρ) (fstNat prev) φ = true := by
                        rcases hprev.2 with hok | hbad
                        · exact hok
                        · rw [hΔp] at hbad; cases hbad
                      have hres := hfStep (consEnv (m + 1) ρ) (pairNat (fstNat prev) w) (by
                        simp only [witnessAll, fstNat_pairNat, sndNat_pairNat, Bool.and_eq_true,
                          witnessAll_map_rename]
                        refine ⟨?_, hw⟩
                        rw [witnessBool_subst, consEnv_substZeroInPlace, evalTermPure_halfVar0]
                        exact hφPrev)
                      simp only [witnessAny, witnessAny_map_rename, Bool.or_eq_true] at hres
                      simp only [fstNat_pairNat, sndNat_pairNat]
                      rcases hres with hφNext | hΔNext
                      · exact Or.inl (h1.2 hφNext)
                      · exact Or.inr (h2.2 hΔNext)
                have hbd_le : evalPV1Pure stepFn (consEnv (m + 1) (consEnv prev (consEnv w ρ))) ≤
                    evalPV1Pure (polyBoundFunc (b := false) (ctx' + 2) pState)
                      (consEnv (m + 1) (consEnv w ρ)) := by
                  apply le_evalPV1_polyBoundFunc_of_bitLen
                  exact Nat.le_trans hstepProp.1 (PolyBound.eval_mono _ hmb_full)
                change bitLen (min (evalPV1Pure stepFn
                    (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) _) ≤ _ ∧
                  (witnessBool (consEnv (m + 1) ρ) (fstNat (min (evalPV1Pure stepFn
                    (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) _)) φ = true ∨
                  witnessAny ρ (sndNat (min (evalPV1Pure stepFn
                    (consEnv (m + 1) (consEnv prev (consEnv w ρ)))) _)) Δ = true)
                rw [Nat.min_eq_left hbd_le]
                exact hstepProp
      have hlenEq : evalPV1Pure lenTerm (consEnv w ρ) = evalTermPure ρ t := evalPV1Pure_termToFunc ρ t
      rw [evalPV1Pure_comp_cons_proj, hlenEq]
      have hfin := (hinv (evalTermPure ρ t)).2
      simp only [witnessAny, Bool.or_eq_true]
      rcases hfin with hφt | hΔt
      · left; rw [witnessBool_subst, consEnv_substOne]; exact hφt
      · exact Or.inr hΔt

/-- **Buss's (1986) Main `Σ₁ᵇ` Witnessing Theorem for Intuitionistic `IS¹₂` (`PV₁` Form):**
Every `IS12Proof Γ C` yields an explicit pure Cobham `PV₁` function `f : PV1Func false (ctx + 1)`
transforming any conjunctive witness `w` for `Γ` into a witness `f(w, ρ)` for `C`. -/
theorem is12_sigma1b_witnessing_pv1 {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx}
    (π : IS12Proof Γ C) :
    ∃ f : PV1Func false (ctx + 1), ∀ (ρ : Fin ctx → Nat) (w : Nat),
      witnessAll ρ w Γ = true → witnessBool ρ (evalPV1Pure f (consEnv w ρ)) C = true := by
  obtain ⟨f, hf⟩ := s12_sigma1b_witnessing_pv1 (is12_to_s12 π)
  refine ⟨fstFn f, fun ρ w hw => ?_⟩
  have hres := hf ρ w hw
  simp only [witnessAny, Bool.or_false] at hres
  simpa only [evalPV1Pure_fstFn] using hres

/-- **Syntactic `PV₁` Term Witness Extraction for Classical `S¹₂` (`∀Σ₁ᵇ`):**
Every `S¹₂`-provable bounded existential sentence `∃y ≤ t(x), φ(y, x)` (`φ ∈ Σ₁ᵇ`) yields an
explicit syntactic `PV₁` term `f : PV1Term false ctx` such that
`∀ ρ, evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ`. -/
theorem s12_witnessing_extracts_pv1 {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (hφ : IsSigma1b φ = true) (π : S12Proof [] [.exB t φ]) :
    ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
      evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ := by
  obtain ⟨g, hg⟩ := s12_sigma1b_witnessing_pv1 π
  let fFunc : PV1Func false ctx :=
    fstFn (fstFn (.comp g (Fin.cases (.zero ctx) (fun i => .proj i))))
  refine ⟨.app fFunc (fun i => .var i), fun ρ => ?_⟩
  have hres := hg ρ 0 rfl
  simp only [witnessAny, Bool.or_false, witnessBool, Bool.and_eq_true, decide_eq_true_eq] at hres
  have hfEval : evalTermPure ρ (.app fFunc (fun i => .var i)) =
      fstNat (fstNat (evalPV1Pure g (consEnv 0 ρ))) := by
    change evalPV1Pure fFunc ρ = _
    dsimp only [fFunc]
    rw [evalPV1Pure_fstFn, evalPV1Pure_fstFn, evalPV1Pure_comp_cons_proj, evalPV1Pure_zero]
  rw [hfEval]
  exact ⟨hres.1, witnessBool_implies_sat (consEnv _ ρ) _ hφ hres.2⟩

/-- **Syntactic `PV₁` Term Witness Extraction for Intuitionistic `IS¹₂` (`∀Σ₁ᵇ`):**
Every `IS¹₂`-provable bounded existential sentence `∃y ≤ t(x), φ(y, x)` (`φ ∈ Σ₁ᵇ`) yields an
explicit syntactic `PV₁` witness term `f : PV1Term false ctx`. -/
theorem is12_witnessing_extracts_pv1 {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)}
    (hφ : IsSigma1b φ = true) (π : IS12Proof [] (.exB t φ)) :
    ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
      evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ :=
  s12_witnessing_extracts_pv1 hφ (is12_to_s12 π)

/-- **`∀Σ₁ᵇ` Conservativity of `S¹₂` (and `IS¹₂`) over `PV₁`:**
1. Every `S¹₂`-provable `∃y ≤ t(x), φ(y, x)` (`φ ∈ Σ₁ᵇ`) is witnessed by a syntactic `PV₁` term;
2. Every `IS¹₂` derivation embeds into `S¹₂` and extracts the same `PV₁` witness term;
3. Every quantifier-free `PV₁` + `PIND` derivation (`PV1SeqProof`) embeds faithfully into `S¹₂`. -/
theorem s12_forall_sigma1b_conservative_over_pv1 :
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      IsSigma1b φ = true → S12Proof [] [.exB t φ] →
        ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
          evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ) ∧
    (∀ {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx},
      IS12Proof Γ C → S12Proof Γ [C]) ∧
    (∀ {ctx : Nat} {Γ Δ : List (PV1QFFormula false ctx)},
      PV1SeqProof false Γ Δ .bot → S12Proof (Γ.map ofPV1QF) (Δ.map ofPV1QF)) :=
  ⟨fun hφ π => s12_witnessing_extracts_pv1 hφ π,
   fun π => is12_to_s12 π,
   fun π => pv1_qf_embeds_into_s12 π⟩

/-! ## Section 2: Compilation of Pure `PV₁` into Physical Clocked `BinaryMachine` `FP` -/

/-- Exact length of `natToBits n` equals `bitLen n`. -/
theorem natToBits_length (n : Nat) : (natToBits n).length = bitLen n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => rw [natToBits, bitLen_zero]; rfl
      | succ m =>
          rw [natToBits, List.length_cons, ih ((m + 1) / 2) (by omega),
            bitLen_pos (Nat.succ_ne_zero m)]

/-- `natToBits (2 * n)` is `[]` for `n = 0` and `false :: natToBits n` otherwise. -/
theorem natToBits_s0 (n : Nat) :
    natToBits (2 * n) = if n = 0 then [] else false :: natToBits n := by
  cases n with
  | zero => rw [Nat.mul_zero, natToBits]; rfl
  | succ m =>
      have hne : m + 1 ≠ 0 := Nat.succ_ne_zero m
      simp only [hne, ↓reduceIte]
      have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [h2, natToBits]
      have hmod : ((2 * m + 1) + 1) % 2 = 0 := by omega
      have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
      rw [hdiv, hmod]; rfl

/-- `natToBits (2 * n + 1)` is `true :: natToBits n`. -/
theorem natToBits_s1 (n : Nat) : natToBits (2 * n + 1) = true :: natToBits n := by
  rw [natToBits]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  rw [hmod, hdiv]; rfl

/-- `natToBits (n / 2)` is `(natToBits n).tail`. -/
theorem natToBits_half (n : Nat) : natToBits (n / 2) = (natToBits n).tail := by
  cases n with
  | zero => rw [Nat.zero_div, natToBits]; rfl
  | succ m => rw [natToBits]; rfl

/-- `natToBits (2 ^ k)` is `List.replicate k false ++ [true]`. -/
theorem natToBits_two_pow (k : Nat) :
    natToBits (2 ^ k) = List.replicate k false ++ [true] := by
  induction k with
  | zero => rw [Nat.pow_zero, natToBits_s1 0, natToBits]; rfl
  | succ k ih =>
      rw [Nat.pow_succ, Nat.mul_comm, natToBits_s0,
        ite_eq_right_iff.mpr (fun h => absurd h (Nat.ne_of_gt (Nat.two_pow_pos k))), ih]
      rfl

/-- `natToBits (smash a b)` is `List.replicate (bitLen a * bitLen b) false ++ [true]`. -/
theorem natToBits_smash (a b : Nat) :
    natToBits (smash a b) = List.replicate (bitLen a * bitLen b) false ++ [true] :=
  natToBits_two_pow (bitLen a * bitLen b)

/-- `natToBits n` is empty iff `n = 0`. -/
theorem natToBits_isEmpty (n : Nat) : (natToBits n).isEmpty = decide (n = 0) := by
  cases n with
  | zero => rw [natToBits]; rfl
  | succ m => rw [natToBits]; rfl

/-- `bitsToNat w` has bit-length at most `w.length`. -/
theorem bitLen_bitsToNat_le (w : Word) : bitLen (bitsToNat w) ≤ w.length := by
  induction w with
  | nil => rw [bitsToNat, bitLen_zero]; exact Nat.le_refl 0
  | cons b bs ih =>
      rw [bitsToNat, List.length_cons]
      cases b with
      | true =>
          simp only [↓reduceIte, Nat.add_comm 1]
          rw [bitLen_s1]; omega
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          have h := bitLen_s0_le (bitsToNat bs)
          omega

private theorem pairWord_length_le (a b : Word) :
    (pairWord a b).length ≤ 2 * a.length + b.length + 2 := by
  rw [pairWord_length]; omega

private theorem core_headBit_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

private theorem core_headBit_bool_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => [(f x).headD false]) :=
  (core_ite (core_isNil_of hf) (core_const [false]) (core_headBit_of hf)).of_eq fun x => by
    cases f x <;> rfl

private theorem list_foldl_const_step {α : Type*} (step : α → α) (acc : α) (xs : List Bool) :
    xs.foldl (fun a _ => step a) acc = step^[xs.length] acc := by
  induction xs generalizing acc with
  | nil => rfl
  | cons _ xs ih =>
      simp only [List.foldl_cons, List.length_cons, Function.iterate_succ_apply]
      exact ih (step acc)

private theorem rev_step_iter : ∀ (n : Nat) (rem out : Word), rem.length ≤ n →
    (fun acc => if (fstWord acc).isEmpty then acc
      else pairWord (fstWord acc).tail ((fstWord acc).headD false :: sndWord acc))^[n]
      (pairWord rem out) = pairWord [] (rem.reverse ++ out)
  | 0, rem, out, hle => by
      cases rem with
      | nil => rfl
      | cons _ _ => simp at hle
  | n + 1, rem, out, hle => by
      rw [Function.iterate_succ_apply]
      cases rem with
      | nil =>
          simp only [fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
          exact rev_step_iter n [] out (Nat.zero_le _)
      | cons b bs =>
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.tail_cons, List.headD_cons]
          rw [rev_step_iter n bs (b :: out) (by simp at hle; omega), List.reverse_cons,
            List.append_assoc, List.singleton_append]

/-- Little-endian word reversal is in `CorePolyTimeFn`. -/
theorem core_rev : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    if (fstWord acc).isEmpty then acc
    else pairWord (fstWord acc).tail ((fstWord acc).headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc))
        (core_iteBool (core_headBit_bool_of (core_fst_of hacc))
          (core_consBit_of (core_snd_of hacc) true)
          (core_consBit_of (core_snd_of hacc) false)))).of_eq fun p => by
      dsimp only [step]
      cases h : fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b bs => cases b <;> simp [h]
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length)
    3 1
    (fun u => ⟨u, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hlen⟩ => by
      subst hacc_eq
      refine ⟨?_, ?_⟩
      · have hp := pairWord_length_le rem out
        simp only [Nat.pow_one]; omega
      · dsimp only [step]
        cases rem with
        | nil => exact ⟨[], out, by simp, hlen⟩
        | cons b bs =>
            refine ⟨bs, b :: out, by simp, ?_⟩
            simp only [List.length_cons] at hlen ⊢; omega)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [list_foldl_const_step, rev_step_iter u.length u [] (Nat.le_refl _), sndWord_pairWord,
      List.append_nil]

private theorem dropLast_eq_reverse_tail_reverse (w : Word) :
    w.dropLast = w.reverse.tail.reverse := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases bs with
      | nil => rfl
      | cons c cs =>
          have hne : (c :: cs).reverse ≠ [] := by simp
          rw [List.dropLast_cons_of_ne_nil (List.cons_ne_nil c cs), ih]
          conv_rhs =>
            rw [List.reverse_cons, List.tail_append_of_ne_nil hne, List.reverse_append,
              List.reverse_singleton, List.singleton_append]

/-- Dropping the last bit of a word (`Word.dropLast`) is in `CorePolyTimeFn`. -/
theorem core_dropLast : CorePolyTimeFn (fun x : Word => x.dropLast) :=
  (core_comp core_rev (core_comp core_tailW core_rev)).of_eq fun w =>
    (dropLast_eq_reverse_tail_reverse w).symm

private theorem canonStep_iter : ∀ (n : Nat) (rem out : Word), rem.length ≤ n →
    (fun acc => if (fstWord acc).isEmpty then acc
      else
        let b := (fstWord acc).headD false
        let o := sndWord acc
        pairWord (fstWord acc).tail (if o.isEmpty && !b then [] else b :: o))^[n]
      (pairWord rem out) =
      pairWord [] (rem.foldl (fun o b => if o.isEmpty && !b then [] else b :: o) out)
  | 0, rem, out, hle => by
      cases rem with
      | nil => rfl
      | cons _ _ => simp at hle
  | n + 1, rem, out, hle => by
      rw [Function.iterate_succ_apply]
      cases rem with
      | nil =>
          simp only [fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
          exact canonStep_iter n [] out (Nat.zero_le _)
      | cons b bs =>
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.tail_cons, List.headD_cons, List.foldl_cons]
          exact canonStep_iter n bs (if out.isEmpty && !b then [] else b :: out) (by simp at hle; omega)

private theorem foldl_canon_reverse (w : Word) :
    w.reverse.foldl (fun o b => if o.isEmpty && !b then [] else b :: o) [] =
      natToBits (bitsToNat w) := by
  induction w with
  | nil => rw [bitsToNat, natToBits]; rfl
  | cons b bs ih =>
      rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, bitsToNat]
      cases b with
      | true =>
          simp only [Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
            Nat.add_comm 1, natToBits_s1]
      | false =>
          simp only [Bool.not_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
            natToBits_s0, natToBits_isEmpty]
          by_cases h : bitsToNat bs = 0 <;> simp [h]

/-- Canonicalizing a little-endian bit vector (`w ↦ natToBits (bitsToNat w)`) is in `CorePolyTimeFn`. -/
theorem core_canonBits : CorePolyTimeFn (fun w : Word => natToBits (bitsToNat w)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    if (fstWord acc).isEmpty then acc
    else
      let b := (fstWord acc).headD false
      let o := sndWord acc
      pairWord (fstWord acc).tail (if o.isEmpty && !b then [] else b :: o)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc))
        (core_iteBool (core_headBit_bool_of (core_fst_of hacc))
          (core_consBit_of (core_snd_of hacc) true)
          (core_ite (core_isNil_of (core_snd_of hacc)) (core_const [])
            (core_consBit_of (core_snd_of hacc) false))))).of_eq fun p => by
      dsimp only [step]
      cases h : fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b bs =>
          cases b with
          | true => simp [h]
          | false => cases ho : sndWord (fstWord (sndWord p)) <;> simp [h, ho]
  have hloop := core_loopBits_bounded core_id (core_pair core_rev (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length ≤ u.length)
    3 1
    (fun u => ⟨u.reverse, [], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hlen⟩ => by
      subst hacc_eq
      refine ⟨?_, ?_⟩
      · have hp := pairWord_length_le rem out
        simp only [Nat.pow_one]; omega
      · dsimp only [step]
        cases rem with
        | nil => exact ⟨[], out, by simp, hlen⟩
        | cons b bs =>
            refine ⟨bs, if out.isEmpty && !b then [] else b :: out, by simp, ?_⟩
            cases hdrop : (out.isEmpty && !b) with
            | true =>
                simp only [↓reduceIte, List.length_nil]
                simp only [List.length_cons] at hlen; omega
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
                simp only [List.length_cons] at hlen; omega)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [list_foldl_const_step, canonStep_iter u.length u.reverse [] (by simp),
      sndWord_pairWord, foldl_canon_reverse]

private theorem leStep_iter : ∀ (n : Nat) (a b : Word) (cur : Bool), a.length + b.length ≤ n →
    (fun acc =>
      let ra := fstWord (fstWord acc)
      let rb := sndWord (fstWord acc)
      if ra.isEmpty && rb.isEmpty then acc
      else
        let ba := ra.headD false
        let bb := rb.headD false
        let c := (sndWord acc).headD false
        pairWord (pairWord ra.tail rb.tail) [if ba == bb then c else !ba])^[n]
      (pairWord (pairWord a b) [cur]) =
      pairWord (pairWord [] [])
        [decide (bitsToNat a < bitsToNat b ∨ (bitsToNat a = bitsToNat b ∧ cur = true))]
  | 0, a, b, cur, hle => by
      cases a with
      | nil =>
          cases b with
          | nil => cases cur <;> rfl
          | cons _ _ => simp at hle
      | cons _ _ => simp at hle
  | n + 1, a, b, cur, hle => by
      rw [Function.iterate_succ_apply]
      cases a with
      | nil =>
          cases b with
          | nil => exact leStep_iter n [] [] cur (Nat.zero_le _)
          | cons bb bs =>
              simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_nil, List.isEmpty_cons,
                Bool.and_false, Bool.false_eq_true, ↓reduceIte, List.headD_nil, List.headD_cons,
                List.tail_nil, List.tail_cons]
              rw [leStep_iter n [] bs (if false == bb then cur else !false) (by simp at hle ⊢; omega)]
              congr 1; congr 1
              rw [bitsToNat, bitsToNat, decide_eq_decide]
              cases bb <;> cases cur <;> simp <;> omega
      | cons ba as =>
          cases b with
          | nil =>
              simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, List.isEmpty_nil,
                Bool.false_and, Bool.false_eq_true, ↓reduceIte, List.headD_nil, List.headD_cons,
                List.tail_nil, List.tail_cons]
              rw [leStep_iter n as [] (if ba == false then cur else !ba) (by simp at hle ⊢; omega)]
              congr 1; congr 1
              rw [bitsToNat, bitsToNat, decide_eq_decide]
              cases ba <;> cases cur <;> simp
          | cons bb bs =>
              simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_and,
                Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
              rw [leStep_iter n as bs (if ba == bb then cur else !ba) (by simp at hle ⊢; omega)]
              congr 1; congr 1
              rw [bitsToNat, bitsToNat, decide_eq_decide]
              cases ba <;> cases bb <;> cases cur <;> simp <;> omega

/-- Little-endian numeric comparison `bitsToNat (f u) ≤ bitsToNat (g u)` is in `CorePolyTimeFn`. -/
theorem core_leBits {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => [decide (bitsToNat (f u) ≤ bitsToNat (g u))]) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let ra := fstWord (fstWord acc)
    let rb := sndWord (fstWord acc)
    if ra.isEmpty && rb.isEmpty then acc
    else
      let ba := ra.headD false
      let bb := rb.headD false
      let c := (sndWord acc).headD false
      pairWord (pairWord ra.tail rb.tail) [if ba == bb then c else !ba]
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hra : CorePolyTimeFn (fun p : Word => fstWord (fstWord (fstWord (sndWord p)))) :=
    core_fst_of (core_fst_of hacc)
  have hrb : CorePolyTimeFn (fun p : Word => sndWord (fstWord (fstWord (sndWord p)))) :=
    core_snd_of (core_fst_of hacc)
  have hcur : CorePolyTimeFn (fun p : Word => [(sndWord (fstWord (sndWord p))).headD false]) :=
    core_headBit_bool_of (core_snd_of hacc)
  have hba : CorePolyTimeFn (fun p : Word => [(fstWord (fstWord (fstWord (sndWord p)))).headD false]) :=
    core_headBit_bool_of hra
  have hbb : CorePolyTimeFn (fun p : Word => [(sndWord (fstWord (fstWord (sndWord p)))).headD false]) :=
    core_headBit_bool_of hrb
  have hnewBit : CorePolyTimeFn (fun p : Word =>
      [if (fstWord (fstWord (fstWord (sndWord p)))).headD false ==
          (sndWord (fstWord (fstWord (sndWord p)))).headD false
       then (sndWord (fstWord (sndWord p))).headD false
       else !((fstWord (fstWord (fstWord (sndWord p)))).headD false)]) :=
    (core_iteBool hba
      (core_iteBool hbb hcur (core_const [false]))
      (core_iteBool hbb (core_const [true]) hcur)).of_eq fun p => by
      cases (fstWord (fstWord (fstWord (sndWord p)))).headD false <;>
        cases (sndWord (fstWord (fstWord (sndWord p)))).headD false <;> rfl
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hra)
      (core_ite (core_isNil_of hrb) hacc
        (core_pair (core_pair (core_tailW_of hra) (core_tailW_of hrb)) hnewBit))
      (core_pair (core_pair (core_tailW_of hra) (core_tailW_of hrb)) hnewBit)).of_eq fun p => by
      dsimp only [step]
      cases h1 : fstWord (fstWord (fstWord (sndWord p))) <;>
        cases h2 : sndWord (fstWord (fstWord (sndWord p))) <;> simp [h1, h2]
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  have hf' : CorePolyTimeFn f := ⟨wf⟩
  have hg' : CorePolyTimeFn g := ⟨wg⟩
  let degM := max wf.deg wg.deg
  let cM := 6 * (wf.coeff + wg.coeff) + 12
  have hloop := core_loopBits_bounded (core_append hf' hg')
    (core_pair (core_pair hf' hg') (core_const [true])) hstep
    (fun u acc => ∃ ra rb c, acc = pairWord (pairWord ra rb) [c] ∧
      ra.length + rb.length ≤ (f u).length + (g u).length)
    cM degM
    (fun u => ⟨f u, g u, true, rfl, Nat.le_refl _⟩)
    (fun u _ acc ⟨ra, rb, c, hacc_eq, hlen⟩ => by
      subst hacc_eq
      refine ⟨?_, ?_⟩
      · have hfLen : (f u).length ≤ wf.coeff * (u.length + 1) ^ degM :=
          Nat.le_trans (wf.len_le u)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)))
        have hgLen : (g u).length ≤ wg.coeff * (u.length + 1) ^ degM :=
          Nat.le_trans (wg.len_le u)
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right _ _)))
        have hp1 := pairWord_length_le (pairWord ra rb) [c]
        have hp2 := pairWord_length_le ra rb
        have hpow1 : 1 ≤ (u.length + 1) ^ degM := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hmul : (wf.coeff + wg.coeff) * (u.length + 1) ^ degM =
            wf.coeff * (u.length + 1) ^ degM + wg.coeff * (u.length + 1) ^ degM := Nat.add_mul _ _ _
        have hcm : cM * (u.length + 1) ^ degM =
            6 * ((wf.coeff + wg.coeff) * (u.length + 1) ^ degM) + 12 * (u.length + 1) ^ degM := by
          dsimp only [cM]; rw [Nat.add_mul, Nat.mul_assoc]
        simp only [List.length_singleton] at hp1
        omega
      · dsimp only [step]
        cases ra with
        | nil =>
            cases rb with
            | nil => exact ⟨[], [], c, by simp, hlen⟩
            | cons bb bs =>
                refine ⟨[], bs, if false == bb then c else !false, by simp, ?_⟩
                simp only [List.length_nil, List.length_cons] at hlen ⊢; omega
        | cons ba as =>
            cases rb with
            | nil =>
                refine ⟨as, [], if ba == false then c else !ba, by simp, ?_⟩
                simp only [List.length_nil, List.length_cons] at hlen ⊢; omega
            | cons bb bs =>
                refine ⟨as, bs, if ba == bb then c else !ba, by simp, ?_⟩
                simp only [List.length_cons] at hlen ⊢; omega)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [list_foldl_const_step, List.length_append,
      leStep_iter ((f u).length + (g u).length) (f u) (g u) true (Nat.le_refl _), sndWord_pairWord]
    congr 1; simp only [and_true, decide_eq_decide]; omega

/-- Pointwise numeric minimum on little-endian binary words in `CorePolyTimeFn`. -/
theorem core_minNatBits {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => if bitsToNat (f u) ≤ bitsToNat (g u) then f u else g u) :=
  (core_iteBool (core_leBits hf hg) hf hg).of_eq fun u => by
    by_cases h : bitsToNat (f u) ≤ bitsToNat (g u) <;> simp [h]

private theorem flipToFalse_iter : ∀ (n : Nat) (rem out : Word), rem.length ≤ n →
    (fun acc => if (fstWord acc).isEmpty then acc
      else pairWord (fstWord acc).tail (false :: sndWord acc))^[n] (pairWord rem out) =
      pairWord [] (List.replicate rem.length false ++ out)
  | 0, rem, out, hle => by
      cases rem with
      | nil => rfl
      | cons _ _ => simp at hle
  | n + 1, rem, out, hle => by
      rw [Function.iterate_succ_apply]
      cases rem with
      | nil =>
          simp only [fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
          exact flipToFalse_iter n [] out (Nat.zero_le _)
      | cons _ bs =>
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.tail_cons, List.length_cons]
          rw [flipToFalse_iter n bs (false :: out) (by simp at hle; omega),
            List.replicate_succ', List.append_assoc, List.singleton_append]

/-- Binary smash `List.replicate ((f u).length * (g u).length) false ++ [true]` in `CorePolyTimeFn`. -/
theorem core_smashBits {f g : Word → Word} (hf : CorePolyTimeFn f) (hg : CorePolyTimeFn g) :
    CorePolyTimeFn (fun u => List.replicate ((f u).length * (g u).length) false ++ [true]) := by
  have hun := core_unaryLenMul hf hg
  rcases hun with ⟨wun⟩
  have hun' : CorePolyTimeFn (fun u => List.replicate ((f u).length * (g u).length) true) := ⟨wun⟩
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    if (fstWord acc).isEmpty then acc
    else pairWord (fstWord acc).tail (false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn
      (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc)) (core_consBit_of (core_snd_of hacc) false))).of_eq
      fun p => by
        dsimp only [step]
        cases h : fstWord (fstWord (sndWord p)) <;> simp [h]
  have hloop := core_loopBits_bounded hun' (core_pair hun' (core_const [true])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧
      rem.length + out.length ≤ (f u).length * (g u).length + 1)
    (2 * wun.coeff + 5) wun.deg
    (fun u => ⟨List.replicate ((f u).length * (g u).length) true, [true], rfl, by simp⟩)
    (fun u _ acc ⟨rem, out, hacc_eq, hlen⟩ => by
      subst hacc_eq
      refine ⟨?_, ?_⟩
      · have hprod : (f u).length * (g u).length ≤ wun.coeff * (u.length + 1) ^ wun.deg := by
          have := wun.len_le u; simpa only [List.length_replicate] using this
        have hp := pairWord_length_le rem out
        have hpow1 : 1 ≤ (u.length + 1) ^ wun.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hcm : (2 * wun.coeff + 5) * (u.length + 1) ^ wun.deg =
            2 * (wun.coeff * (u.length + 1) ^ wun.deg) + 5 * (u.length + 1) ^ wun.deg := by
          rw [Nat.add_mul, Nat.mul_assoc]
        omega
      · dsimp only [step]
        cases rem with
        | nil => exact ⟨[], out, by simp, hlen⟩
        | cons _ bs =>
            refine ⟨bs, false :: out, by simp, ?_⟩
            simp only [List.length_cons] at hlen ⊢; omega)
  exact (core_snd_of hloop).of_eq fun u => by
    rw [list_foldl_const_step, List.length_replicate,
      flipToFalse_iter ((f u).length * (g u).length)
        (List.replicate ((f u).length * (g u).length) true) [true] (by simp),
      sndWord_pairWord, List.length_replicate]

/-- Encode a `k`-tuple of natural numbers as a right-nested `pairWord` of canonical `natToBits` words. -/
def encVec : ∀ {k : Nat}, (Fin k → Nat) → Word
  | 0, _ => []
  | _ + 1, xs => pairWord (natToBits (xs 0)) (encVec (tailEnv xs))

/-- Decode a right-nested `pairWord` into a `k`-tuple of natural numbers via `bitsToNat`. -/
def decVec : ∀ {k : Nat}, Word → (Fin k → Nat)
  | 0, _ => fun i => i.elim0
  | _ + 1, w => consEnv (bitsToNat (fstWord w)) (decVec (sndWord w))

/-- `decVec` is a left inverse to `encVec` on every `k`-tuple. -/
theorem decVec_encVec : ∀ {k : Nat} (xs : Fin k → Nat), decVec (encVec xs) = xs
  | 0, xs => by funext i; exact i.elim0
  | _ + 1, xs => by
      funext i
      cases i using Fin.cases with
      | zero =>
          simp only [encVec, decVec, consEnv_zero, fstWord_pairWord, bitsToNat_natToBits]
      | succ j =>
          simp only [encVec, decVec, consEnv_succ, sndWord_pairWord]
          exact congrFun (decVec_encVec (tailEnv xs)) j

/-- Every entry of `decVec w` has bit-length bounded by `w.length`, so `maxBitLen (decVec w) ≤ w.length`. -/
theorem maxBitLen_decVec_le : ∀ {k : Nat} (w : Word), maxBitLen (decVec (k := k) w) ≤ w.length
  | 0, _ => Nat.zero_le _
  | k + 1, w => by
      simp only [decVec, maxBitLen_consEnv]
      apply Nat.max_le.mpr
      exact ⟨Nat.le_trans (bitLen_bitsToNat_le _) (fstWord_length_le w),
        Nat.le_trans (maxBitLen_decVec_le (k := k) (sndWord w)) (sndWord_length_le w)⟩

private theorem core_projVec : ∀ {k : Nat} (i : Fin k),
    CorePolyTimeFn (fun w : Word => natToBits (decVec (k := k) w i))
  | _ + 1, i => by
      cases i using Fin.cases with
      | zero =>
          exact (core_comp core_canonBits core_fst).of_eq fun _ => rfl
      | succ j =>
          exact (core_comp (core_projVec j) core_snd).of_eq fun _ => rfl

private theorem core_encVecList : ∀ {m : Nat} (gs : Fin m → Word → Word),
    (∀ j : Fin m, CorePolyTimeFn (gs j)) →
    CorePolyTimeFn (fun w : Word => encVec (fun j : Fin m => bitsToNat (gs j w)))
  | 0, _, _ => core_const []
  | _ + 1, gs, hgs =>
      (core_pair (core_comp core_canonBits (hgs 0))
        (core_encVecList (fun j => gs j.succ) (fun j => hgs j.succ))).of_eq fun w => by
        simp only [encVec, tailEnv]; rfl

private theorem evalLRN_step_from_bits (base : Nat) (s0 s1 : Nat → Nat → Nat) (bdFn : Nat → Nat) :
    ∀ (bits : List Bool) (cur val : Nat),
      (bits.isEmpty = false → bits.headD false = true ∨ 0 < cur) →
      val = evalLRN base s0 s1 bdFn cur →
      (bits.foldl (fun p b =>
        let c' := 2 * p.1 + if b then 1 else 0
        let raw := if b then s1 c' p.2 else s0 c' p.2
        (c', min raw (bdFn c'))) (cur, val)) =
      (bits.foldl (fun c b => 2 * c + if b then 1 else 0) cur,
       evalLRN base s0 s1 bdFn (bits.foldl (fun c b => 2 * c + if b then 1 else 0) cur)) := by
  intro bits
  induction bits with
  | nil => intro cur val _ hval; simp [hval]
  | cons b bs ih =>
      intro cur val hpos hval
      simp only [List.foldl_cons]
      have hc'_pos : 0 < 2 * cur + if b then 1 else 0 := by
        have hp := hpos rfl
        cases b with
        | true => simp only [↓reduceIte]; omega
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            rcases hp with hbad | hcur
            · cases hbad
            · omega
      have hnextVal : min (if b then s1 (2 * cur + if b then 1 else 0) val
          else s0 (2 * cur + if b then 1 else 0) val) (bdFn (2 * cur + if b then 1 else 0)) =
          evalLRN base s0 s1 bdFn (2 * cur + if b then 1 else 0) := by
        set c' := 2 * cur + if b then 1 else 0
        cases hc' : c' with
        | zero => omega
        | succ m =>
            rw [evalLRN]
            have hdiv : (m + 1) / 2 = cur := by cases b <;> simp [c'] at hc' <;> omega
            have hmod : (m + 1) % 2 = if b then 1 else 0 := by cases b <;> simp [c'] at hc' ⊢ <;> omega
            rw [hdiv, ← hval]
            cases b with
            | true =>
                simp only [↓reduceIte] at hmod ⊢
                have hne : (m + 1) % 2 ≠ 0 := by omega
                simp only [hne, ↓reduceIte]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at hmod ⊢
                simp only [hmod, ↓reduceIte]
      exact ih (2 * cur + if b then 1 else 0) _ (fun _ => Or.inr hc'_pos) hnextVal

private theorem foldl_msb_natToBits (n : Nat) :
    (natToBits n).reverse.foldl (fun c b => 2 * c + if b then 1 else 0) 0 = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => rw [natToBits]; rfl
      | succ m =>
          rw [natToBits, List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
            ih ((m + 1) / 2) (by omega)]
          by_cases hm : (m + 1) % 2 = 1 <;> simp [hm] <;> omega

private theorem natToBits_reverse_head_true {n : Nat} (hn : n ≠ 0) :
    ((natToBits n).reverse).headD false = true := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => exact absurd rfl hn
      | succ m =>
          rw [natToBits, List.reverse_cons]
          by_cases hdiv : (m + 1) / 2 = 0
          · have hm0 : m = 0 := by omega
            subst hm0
            rw [show (0 + 1) / 2 = 0 by omega, natToBits]
            rfl
          · have hne : (natToBits ((m + 1) / 2)).reverse ≠ [] := by
              intro hemp
              have hlen := congrArg List.length hemp
              simp only [List.length_reverse, natToBits_length, List.length_nil] at hlen
              have hpos := bitLen_pos hdiv
              omega
            cases hr : (natToBits ((m + 1) / 2)).reverse with
            | nil => exact absurd hr hne
            | cons b bs =>
                have hh := ih ((m + 1) / 2) (by omega) hdiv
                rw [hr] at hh
                simpa only [List.cons_append, List.headD_cons] using hh

private theorem lrnStep_iter (s0Fn s1Fn bdFn : Word → Word) (tailU : Word)
    (h0Eq : ∀ c p, s0Fn (pairWord (natToBits c) (pairWord (natToBits p) tailU)) =
      natToBits (bitsToNat (s0Fn (pairWord (natToBits c) (pairWord (natToBits p) tailU)))))
    (h1Eq : ∀ c p, s1Fn (pairWord (natToBits c) (pairWord (natToBits p) tailU)) =
      natToBits (bitsToNat (s1Fn (pairWord (natToBits c) (pairWord (natToBits p) tailU)))))
    (hbdEq : ∀ c, bdFn (pairWord (natToBits c) tailU) =
      natToBits (bitsToNat (bdFn (pairWord (natToBits c) tailU)))) :
    ∀ (n : Nat) (rem : Word) (cur val : Nat),
      rem.length ≤ n →
      (fun acc =>
        let r := fstWord acc
        if r.isEmpty then acc
        else
          let bit := r.headD false
          let cw := fstWord (sndWord acc)
          let vw := sndWord (sndWord acc)
          let nextC := if bit then true :: cw else if cw.isEmpty then [] else false :: cw
          let raw := if bit then s1Fn (pairWord nextC (pairWord vw tailU))
                     else s0Fn (pairWord nextC (pairWord vw tailU))
          let bd := bdFn (pairWord nextC tailU)
          let nextV := if bitsToNat raw ≤ bitsToNat bd then raw else bd
          pairWord r.tail (pairWord nextC nextV))^[n]
        (pairWord rem (pairWord (natToBits cur) (natToBits val))) =
      let res := rem.foldl (fun p b =>
        let c' := 2 * p.1 + if b then 1 else 0
        let raw := if b then bitsToNat (s1Fn (pairWord (natToBits c') (pairWord (natToBits p.2) tailU)))
                   else bitsToNat (s0Fn (pairWord (natToBits c') (pairWord (natToBits p.2) tailU)))
        (c', min raw (bitsToNat (bdFn (pairWord (natToBits c') tailU))))) (cur, val)
      pairWord [] (pairWord (natToBits res.1) (natToBits res.2))
  | 0, rem, cur, val, hle => by
      cases rem with
      | nil => rfl
      | cons _ _ => simp at hle
  | n + 1, rem, cur, val, hle => by
      rw [Function.iterate_succ_apply]
      cases rem with
      | nil =>
          simp only [fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
          exact lrnStep_iter s0Fn s1Fn bdFn tailU h0Eq h1Eq hbdEq n [] cur val (Nat.zero_le _)
      | cons bit bs =>
          simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons, Bool.false_eq_true,
            ↓reduceIte, List.headD_cons, List.tail_cons, List.foldl_cons]
          have hnextC : (if bit then true :: natToBits cur
              else if (natToBits cur).isEmpty then [] else false :: natToBits cur) =
              natToBits (2 * cur + if bit then 1 else 0) := by
            cases bit with
            | true => simp [natToBits_s1]
            | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, natToBits_s0,
                  natToBits_isEmpty]
                by_cases h : cur = 0 <;> simp [h]
          rw [hnextC]
          set c' := 2 * cur + if bit then 1 else 0
          set rawW := if bit then s1Fn (pairWord (natToBits c') (pairWord (natToBits val) tailU))
            else s0Fn (pairWord (natToBits c') (pairWord (natToBits val) tailU))
          set bdW := bdFn (pairWord (natToBits c') tailU)
          have hrawCanon : rawW = natToBits (bitsToNat rawW) := by
            dsimp only [rawW]; cases bit with
            | true => exact h1Eq c' val
            | false => exact h0Eq c' val
          have hbdCanon : bdW = natToBits (bitsToNat bdW) := hbdEq c'
          have hminEq : (if bitsToNat rawW ≤ bitsToNat bdW then rawW else bdW) =
              natToBits (min (bitsToNat rawW) (bitsToNat bdW)) := by
            by_cases hle' : bitsToNat rawW ≤ bitsToNat bdW
            · simp only [hle', ↓reduceIte, Nat.min_eq_left hle']; exact hrawCanon
            · simp only [hle', ↓reduceIte, Nat.min_eq_right (by omega : bitsToNat bdW ≤ bitsToNat rawW)]
              exact hbdCanon
          rw [hminEq]
          have hrawVal : bitsToNat rawW =
              if bit then bitsToNat (s1Fn (pairWord (natToBits c') (pairWord (natToBits val) tailU)))
              else bitsToNat (s0Fn (pairWord (natToBits c') (pairWord (natToBits val) tailU))) := by
            dsimp only [rawW]; cases bit <;> rfl
          rw [hrawVal]
          exact lrnStep_iter s0Fn s1Fn bdFn tailU h0Eq h1Eq hbdEq n bs c'
            (min (if bit then bitsToNat (s1Fn (pairWord (natToBits c') (pairWord (natToBits val) tailU)))
                  else bitsToNat (s0Fn (pairWord (natToBits c') (pairWord (natToBits val) tailU))))
              (bitsToNat (bdFn (pairWord (natToBits c') tailU)))) (by simp at hle; omega)

/-- **Pure Cobham `PV₁` → `CorePolyTimeFn` Compilation:**
Every pure Cobham `PV₁` function `f : PV1Func false k` compiles into a pure `WordExpr`
polynomial-time transducer (`CorePolyTimeFn`) computing `w ↦ natToBits (evalPV1Pure f (decVec w))`. -/
theorem pv1Func_to_corePolyTimeFn : ∀ {k : Nat} (f : PV1Func false k),
    CorePolyTimeFn (fun w : Word => natToBits (evalPV1Pure f (decVec (k := k) w)))
  | _, .zero _ => (core_const []).of_eq fun _ => by simp [evalPV1Pure_zero, natToBits]
  | _, .proj i => (core_projVec i).of_eq fun _ => rfl
  | _, .s0 =>
      let h0 := core_projVec (k := 1) 0
      (core_ite (core_isNil_of h0) (core_const []) (core_consBit_of h0 false)).of_eq fun w => by
        simp only [evalPV1Pure_s0, natToBits_s0, natToBits_isEmpty]
        by_cases h : decVec (k := 1) w 0 = 0 <;> simp [h]
  | _, .s1 =>
      (core_consBit_of (core_projVec (k := 1) 0) true).of_eq fun w => by
        simp only [evalPV1Pure_s1, natToBits_s1]
  | _, .half =>
      (core_tailW_of (core_projVec (k := 1) 0)).of_eq fun w => by
        simp only [evalPV1Pure_half, natToBits_half]
  | _, .smash =>
      (core_smashBits (core_projVec (k := 2) 0) (core_projVec (k := 2) 1)).of_eq fun w => by
        simp only [evalPV1Pure_smash, natToBits_smash, natToBits_length]
  | _, .cond =>
      let h0 := core_projVec (k := 3) 0
      let h1 := core_projVec (k := 3) 1
      let h2 := core_projVec (k := 3) 2
      (core_ite (core_isNil_of h0) h2 h1).of_eq fun w => by
        simp only [evalPV1Pure_cond, natToBits_isEmpty]
        by_cases h : decVec (k := 3) w 0 = 0 <;> simp [h]
  | _, .eqB =>
      let h0 := core_projVec (k := 2) 0
      let h1 := core_projVec (k := 2) 1
      (core_ite (core_eq h0 h1) (core_const [true]) (core_const [])).of_eq fun w => by
        simp only [evalPV1Pure_eqB]
        by_cases h : decVec (k := 2) w 0 = decVec (k := 2) w 1
        · simp only [h, ↓reduceIte, BEq.rfl, natToBits_s1 0, natToBits]; rfl
        · have hne : natToBits (decVec (k := 2) w 0) ≠ natToBits (decVec (k := 2) w 1) := fun heq =>
            h (by simpa only [bitsToNat_natToBits] using congrArg bitsToNat heq)
          simp [h, hne, natToBits]
  | _, .leB =>
      let h0 := core_projVec (k := 2) 0
      let h1 := core_projVec (k := 2) 1
      (core_iteBool (core_leBits h0 h1) (core_const [true]) (core_const [])).of_eq fun w => by
        simp only [evalPV1Pure_leB, bitsToNat_natToBits]
        by_cases h : decVec (k := 2) w 0 ≤ decVec (k := 2) w 1
        · simp [h, natToBits_s1 0, natToBits]
        · simp [h, natToBits]
  | _, .comp f gs =>
      let ihf := pv1Func_to_corePolyTimeFn f
      let ihgs : ∀ j, CorePolyTimeFn (fun w => natToBits (evalPV1Pure (gs j) (decVec w))) :=
        fun j => pv1Func_to_corePolyTimeFn (gs j)
      let hvec := core_encVecList (fun j w => natToBits (evalPV1Pure (gs j) (decVec w))) ihgs
      (core_comp ihf hvec).of_eq fun w => by
        simp only [evalPV1Pure_comp, bitsToNat_natToBits, decVec_encVec]
  | k + 1, .lrn g h0 h1 b => by
      have ihg := pv1Func_to_corePolyTimeFn g
      have ihh0 := pv1Func_to_corePolyTimeFn h0
      have ihh1 := pv1Func_to_corePolyTimeFn h1
      have ihb := pv1Func_to_corePolyTimeFn b
      let s0Fn : Word → Word := fun w => natToBits (evalPV1Pure h0 (decVec w))
      let s1Fn : Word → Word := fun w => natToBits (evalPV1Pure h1 (decVec w))
      let bdFn : Word → Word := fun w => natToBits (evalPV1Pure b (decVec w))
      let step : Bool → Word → Word → Word := fun _ acc u =>
        let r := fstWord acc
        if r.isEmpty then acc
        else
          let bit := r.headD false
          let cw := fstWord (sndWord acc)
          let vw := sndWord (sndWord acc)
          let nextC := if bit then true :: cw else if cw.isEmpty then [] else false :: cw
          let tailU := sndWord u
          let raw := if bit then s1Fn (pairWord nextC (pairWord vw tailU))
                     else s0Fn (pairWord nextC (pairWord vw tailU))
          let bd := bdFn (pairWord nextC tailU)
          let nextV := if bitsToNat raw ≤ bitsToNat bd then raw else bd
          pairWord r.tail (pairWord nextC nextV)
      have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
      have hu : CorePolyTimeFn (fun p : Word => sndWord (sndWord p)) := core_snd_of core_snd
      have hr : CorePolyTimeFn (fun p : Word => fstWord (fstWord (sndWord p))) := core_fst_of hacc
      have hcw : CorePolyTimeFn (fun p : Word => fstWord (sndWord (fstWord (sndWord p)))) :=
        core_fst_of (core_snd_of hacc)
      have hvw : CorePolyTimeFn (fun p : Word => sndWord (sndWord (fstWord (sndWord p)))) :=
        core_snd_of (core_snd_of hacc)
      have hbit : CorePolyTimeFn (fun p : Word => [(fstWord (fstWord (sndWord p))).headD false]) :=
        core_headBit_bool_of hr
      have hnextC : CorePolyTimeFn (fun p : Word =>
          if (fstWord (fstWord (sndWord p))).headD false then
            true :: fstWord (sndWord (fstWord (sndWord p)))
          else if (fstWord (sndWord (fstWord (sndWord p)))).isEmpty then []
          else false :: fstWord (sndWord (fstWord (sndWord p)))) :=
        core_iteBool hbit (core_consBit_of hcw true)
          (core_iteBool (core_isNil_of hcw) (core_const []) (core_consBit_of hcw false))
      have htailU : CorePolyTimeFn (fun p : Word => sndWord (sndWord (sndWord p))) := core_snd_of hu
      have hargH : CorePolyTimeFn (fun p : Word =>
          pairWord (if (fstWord (fstWord (sndWord p))).headD false then
              true :: fstWord (sndWord (fstWord (sndWord p)))
            else if (fstWord (sndWord (fstWord (sndWord p)))).isEmpty then []
            else false :: fstWord (sndWord (fstWord (sndWord p))))
            (pairWord (sndWord (sndWord (fstWord (sndWord p)))) (sndWord (sndWord (sndWord p))))) :=
        core_pair hnextC (core_pair hvw htailU)
      have hraw : CorePolyTimeFn (fun p : Word =>
          if (fstWord (fstWord (sndWord p))).headD false then s1Fn (pairWord
            (if (fstWord (fstWord (sndWord p))).headD false then
              true :: fstWord (sndWord (fstWord (sndWord p)))
            else if (fstWord (sndWord (fstWord (sndWord p)))).isEmpty then []
            else false :: fstWord (sndWord (fstWord (sndWord p))))
            (pairWord (sndWord (sndWord (fstWord (sndWord p)))) (sndWord (sndWord (sndWord p)))))
          else s0Fn (pairWord
            (if (fstWord (fstWord (sndWord p))).headD false then
              true :: fstWord (sndWord (fstWord (sndWord p)))
            else if (fstWord (sndWord (fstWord (sndWord p)))).isEmpty then []
            else false :: fstWord (sndWord (fstWord (sndWord p))))
            (pairWord (sndWord (sndWord (fstWord (sndWord p)))) (sndWord (sndWord (sndWord p)))))) :=
        core_iteBool hbit (core_comp ihh1 hargH) (core_comp ihh0 hargH)
      have hbd : CorePolyTimeFn (fun p : Word =>
          bdFn (pairWord (if (fstWord (fstWord (sndWord p))).headD false then
              true :: fstWord (sndWord (fstWord (sndWord p)))
            else if (fstWord (sndWord (fstWord (sndWord p)))).isEmpty then []
            else false :: fstWord (sndWord (fstWord (sndWord p))))
            (sndWord (sndWord (sndWord p))))) :=
        core_comp ihb (core_pair hnextC htailU)
      have hnextV := core_minNatBits hraw hbd
      have hstep : CorePolyTimeFn
          (fun p => step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
        (core_ite (core_isNil_of hr) hacc (core_pair (core_tailW_of hr) (core_pair hnextC hnextV))).of_eq
          fun p => by
            dsimp only [step]
            cases h : fstWord (fstWord (sndWord p)) <;> simp [h]
      let pVal : PolyBound := (lenPoly g).max (lenPoly b)
      let degB := max pVal.deg 1
      let cB := 4 + pVal.coeff + 6
      have hxs : CorePolyTimeFn (fun u : Word => (natToBits (bitsToNat (fstWord u))).reverse) :=
        core_comp core_rev (core_comp core_canonBits core_fst)
      have hinit : CorePolyTimeFn (fun u : Word =>
          pairWord (natToBits (bitsToNat (fstWord u))).reverse
            (pairWord [] (natToBits (evalPV1Pure g (decVec (sndWord u)))))) :=
        core_pair hxs (core_pair (core_const []) (core_comp ihg core_snd))
      let invP : Word → Word → Prop := fun u acc =>
        ∃ rem cw vw, acc = pairWord rem (pairWord cw vw) ∧
          rem.length + cw.length ≤ u.length ∧ vw.length ≤ pVal.eval u.length
      have hP0 : ∀ u : Word, invP u
          (pairWord (natToBits (bitsToNat (fstWord u))).reverse
            (pairWord [] (natToBits (evalPV1Pure g (decVec (sndWord u)))))) := by
        intro u
        refine ⟨(natToBits (bitsToNat (fstWord u))).reverse, [],
          natToBits (evalPV1Pure g (decVec (sndWord u))), rfl, ?_, ?_⟩
        · rw [List.length_nil, Nat.add_zero, List.length_reverse, natToBits_length]
          exact Nat.le_trans (bitLen_bitsToNat_le _) (fstWord_length_le u)
        · rw [natToBits_length]
          have hmb : maxBitLen (decVec (k := k) (sndWord u)) ≤ u.length :=
            Nat.le_trans (maxBitLen_decVec_le _) (sndWord_length_le u)
          exact Nat.le_trans (pv1_poly_bitLen g _)
            (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_max_left _ _ _))
      have hPstep : ∀ u b acc, invP u acc →
          acc.length ≤ cB * (u.length + 1) ^ degB ∧ invP u (step b acc u) := by
        rintro u _ acc ⟨rem, cw, vw, hacc_eq, hrc, hvw_len⟩
        subst hacc_eq
        refine ⟨?_, ?_⟩
        · have hp1 := pairWord_length_le rem (pairWord cw vw)
          have hp2 := pairWord_length_le cw vw
          have hpow : (u.length + 1) ^ pVal.deg ≤ (u.length + 1) ^ degB :=
            Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_left _ _)
          have hu1 : u.length ≤ (u.length + 1) ^ degB := by
            have h1 : (u.length + 1) ^ 1 ≤ (u.length + 1) ^ degB :=
              Nat.pow_le_pow_right (Nat.succ_pos u.length) (Nat.le_max_right pVal.deg 1)
            rw [Nat.pow_one] at h1; omega
          have hpow1 : 1 ≤ (u.length + 1) ^ degB := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hvB : vw.length ≤ pVal.coeff * (u.length + 1) ^ degB :=
            Nat.le_trans hvw_len (Nat.mul_le_mul_left _ hpow)
          have hcm : cB * (u.length + 1) ^ degB =
              4 * (u.length + 1) ^ degB + pVal.coeff * (u.length + 1) ^ degB +
                6 * (u.length + 1) ^ degB := by
            dsimp only [cB]; rw [Nat.add_mul, Nat.add_mul]
          omega
        · dsimp only [step]
          cases rem with
          | nil => exact ⟨[], cw, vw, by simp, hrc, hvw_len⟩
          | cons bit bs =>
              simp only [fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
              set nextC := if bit then true :: cw else if cw.isEmpty then [] else false :: cw
              set raw := if bit then s1Fn (pairWord nextC (pairWord vw (sndWord u)))
                else s0Fn (pairWord nextC (pairWord vw (sndWord u)))
              set bd := bdFn (pairWord nextC (sndWord u))
              set nextV := if bitsToNat raw ≤ bitsToNat bd then raw else bd
              refine ⟨bs, nextC, nextV, rfl, ?_, ?_⟩
              · have hnc : nextC.length ≤ cw.length + 1 := by
                  dsimp only [nextC]
                  cases bit <;> cases cw <;> simp
                simp only [List.length_cons] at hrc; omega
              · have hraw_len : raw.length = bitLen (bitsToNat raw) := by
                  dsimp only [raw, s0Fn, s1Fn]
                  cases bit <;> simp [bitsToNat_natToBits, natToBits_length]
                have hbd_len : bd.length = bitLen (bitsToNat bd) := by
                  dsimp only [bd, bdFn]; simp [bitsToNat_natToBits, natToBits_length]
                have hnv_le : nextV.length ≤ bd.length := by
                  dsimp only [nextV]
                  by_cases hle : bitsToNat raw ≤ bitsToNat bd
                  · simp only [hle, ↓reduceIte, hraw_len, hbd_len]; exact bitLen_mono hle
                  · simp only [hle, ↓reduceIte, Nat.le_refl]
                have hbd_bound : bd.length ≤ pVal.eval u.length := by
                  dsimp only [bd, bdFn]
                  rw [natToBits_length]
                  have hmb : maxBitLen (decVec (k := k + 1) (pairWord nextC (sndWord u))) ≤ u.length := by
                    simp only [decVec, fstWord_pairWord, sndWord_pairWord, maxBitLen_consEnv]
                    apply Nat.max_le.mpr
                    have hnc : nextC.length ≤ u.length := by
                      dsimp only [nextC]
                      simp only [List.length_cons] at hrc
                      cases bit <;> cases cw <;> simp at hrc ⊢ <;> omega
                    exact ⟨Nat.le_trans (bitLen_bitsToNat_le _) hnc,
                      Nat.le_trans (maxBitLen_decVec_le _) (sndWord_length_le u)⟩
                  exact Nat.le_trans (pv1_poly_bitLen b _)
                    (Nat.le_trans (PolyBound.eval_mono _ hmb) (PolyBound.le_eval_max_right _ _ _))
                exact Nat.le_trans hnv_le hbd_bound
      have hloop := core_loopBits_bounded hxs hinit hstep invP cB degB hP0 hPstep
      exact (core_snd_of (core_snd_of hloop)).of_eq fun u => by
        rw [list_foldl_const_step]
        have h0Eq : ∀ c p, s0Fn (pairWord (natToBits c) (pairWord (natToBits p) (sndWord u))) =
            natToBits (bitsToNat (s0Fn (pairWord (natToBits c) (pairWord (natToBits p) (sndWord u))))) :=
          fun c p => by simp [s0Fn, bitsToNat_natToBits]
        have h1Eq : ∀ c p, s1Fn (pairWord (natToBits c) (pairWord (natToBits p) (sndWord u))) =
            natToBits (bitsToNat (s1Fn (pairWord (natToBits c) (pairWord (natToBits p) (sndWord u))))) :=
          fun c p => by simp [s1Fn, bitsToNat_natToBits]
        have hbdEq : ∀ c, bdFn (pairWord (natToBits c) (sndWord u)) =
            natToBits (bitsToNat (bdFn (pairWord (natToBits c) (sndWord u)))) :=
          fun c => by simp [bdFn, bitsToNat_natToBits]
        have hiter := lrnStep_iter s0Fn s1Fn bdFn
          (sndWord u) h0Eq h1Eq hbdEq
          (natToBits (bitsToNat (fstWord u))).reverse.length
          (natToBits (bitsToNat (fstWord u))).reverse
          0 (evalPV1Pure g (decVec (k := k) (sndWord u))) (Nat.le_refl _)
        have hnat0 : natToBits 0 = [] := by rw [natToBits]
        rw [hnat0] at hiter
        rw [hiter, sndWord_pairWord, sndWord_pairWord]
        set xs := decVec (k := k + 1) u
        have hxs0 : xs 0 = bitsToNat (fstWord u) := rfl
        have hxsT : tailEnv xs = decVec (k := k) (sndWord u) := by
          funext i; rfl
        rw [evalPV1Pure_lrn, hxs0, hxsT]
        have hfold := evalLRN_step_from_bits
          (evalPV1Pure g (decVec (k := k) (sndWord u)))
          (fun c p => evalPV1Pure h0 (consEnv c (consEnv p (decVec (k := k) (sndWord u)))))
          (fun c p => evalPV1Pure h1 (consEnv c (consEnv p (decVec (k := k) (sndWord u)))))
          (fun c => evalPV1Pure b (consEnv c (decVec (k := k) (sndWord u))))
          (natToBits (bitsToNat (fstWord u))).reverse 0 (evalPV1Pure g (decVec (k := k) (sndWord u)))
          (fun hne => by
            left
            have hnz : bitsToNat (fstWord u) ≠ 0 := by
              intro hz; rw [hz, natToBits] at hne; cases hne
            exact natToBits_reverse_head_true hnz)
          (by rw [evalLRN])
        have heqStep : (fun (p : Nat × Nat) (bit : Bool) =>
            let c' := 2 * p.1 + if bit then 1 else 0
            let raw :=
              if bit then bitsToNat (s1Fn (pairWord (natToBits c') (pairWord (natToBits p.2) (sndWord u))))
              else bitsToNat (s0Fn (pairWord (natToBits c') (pairWord (natToBits p.2) (sndWord u))))
            (c', min raw (bitsToNat (bdFn (pairWord (natToBits c') (sndWord u)))))) =
            (fun (p : Nat × Nat) (bit : Bool) =>
            let c' := 2 * p.1 + if bit then 1 else 0
            let raw :=
              if bit then evalPV1Pure h1 (consEnv c' (consEnv p.2 (decVec (k := k) (sndWord u))))
              else evalPV1Pure h0 (consEnv c' (consEnv p.2 (decVec (k := k) (sndWord u))))
            (c', min raw (evalPV1Pure b (consEnv c' (decVec (k := k) (sndWord u)))))) := by
          funext p bit
          dsimp only [s0Fn, s1Fn, bdFn]
          simp only [bitsToNat_natToBits, decVec, fstWord_pairWord, sndWord_pairWord]
        rw [heqStep, hfold, foldl_msb_natToBits]

/-- **Pure Cobham `PV₁` → Physical Clocked `BinaryMachine` `FP` (`BMPolyTimeFn`):**
Every pure `PV₁` function `f : PV1Func false k` is computed in polynomial time by a physical
clocked 3-symbol `BinaryMachine` transducer. -/
theorem pv1_to_bmPolyTimeFn {k : Nat} (f : PV1Func false k) :
    BMPolyTimeFn (fun w : Word => natToBits (evalPV1Pure f (decVec (k := k) w))) :=
  coreWordExpr_to_bm_polyTimeFn (pv1Func_to_corePolyTimeFn f)

/-- Unary `PV₁` function compilation to physical clocked `BinaryMachine` `FP` (`natToBits` coding). -/
theorem pv1_unary_to_bmPolyTimeFn (f : PV1Func false 1) :
    BMPolyTimeFn (fun w : Word => natToBits (evalPV1Pure f (fun _ => bitsToNat w))) := by
  have hcore : CorePolyTimeFn (fun w : Word => natToBits (evalPV1Pure f (fun _ => bitsToNat w))) :=
    (core_comp (pv1Func_to_corePolyTimeFn f) (core_pair core_id (core_const []))).of_eq fun w => by
      congr 1; congr 1; funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; simp [decVec, consEnv, fstWord_pairWord]
  exact coreWordExpr_to_bm_polyTimeFn hcore

/-- Unary `PV₁` function compilation to `CorePolyTimeFn` under trailing-zero-preserving
`encodeWordNZ` / `decodeWordNZ` word coding. -/
theorem pv1_wordNZ_to_corePolyTimeFn (f : PV1Func false 1) :
    CorePolyTimeFn (fun w : Word => decodeWordNZ (evalPV1Pure f (fun _ => encodeWordNZ w))) := by
  have h1 : CorePolyTimeFn (fun w : Word => natToBits (evalPV1Pure f (fun _ => encodeWordNZ w))) :=
    (core_comp (pv1Func_to_corePolyTimeFn f)
      (core_pair (core_append core_id (core_const [true])) (core_const []))).of_eq fun w => by
      congr 1; congr 1; funext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi; simp [decVec, consEnv, fstWord_pairWord, encodeWordNZ]
  exact (core_comp core_dropLast h1).of_eq fun _ => rfl

/-- Unary `PV₁` function compilation to physical clocked `BinaryMachine` `FP` under
trailing-zero-preserving `encodeWordNZ` / `decodeWordNZ` word coding. -/
theorem pv1_wordNZ_to_bmPolyTimeFn (f : PV1Func false 1) :
    BMPolyTimeFn (fun w : Word => decodeWordNZ (evalPV1Pure f (fun _ => encodeWordNZ w))) :=
  coreWordExpr_to_bm_polyTimeFn (pv1_wordNZ_to_corePolyTimeFn f)

/-- **Buss `S¹₂` Witnessing → Physical Clocked `BinaryMachine` `FP`:**
Every `S¹₂`-provable unary `∀x ∃y ≤ t(x), φ(y, x)` (`φ ∈ Σ₁ᵇ`) yields a genuine polynomial-time
clocked `BinaryMachine` transducer `g : Word → Word` (`BMPolyTimeFn g`) computing witnesses `y`
from binary encodings `natToBits x`. -/
theorem s12_witnessing_extracts_bm_fp {t : PV1Term false 1} {φ : BussForm 2}
    (hφ : IsSigma1b φ = true) (π : S12Proof [] [.exB t φ]) :
    ∃ g : Word → Word, BMPolyTimeFn g ∧
      ∀ x : Nat,
        let y := bitsToNat (g (natToBits x))
        y ≤ evalTermPure (fun _ => x) t ∧ Sat (consEnv y (fun _ => x)) φ := by
  obtain ⟨fTerm, hfTerm⟩ := s12_witnessing_extracts_pv1 hφ π
  refine ⟨fun w => natToBits (evalPV1Pure fTerm.toFunc (fun _ => bitsToNat w)),
    pv1_unary_to_bmPolyTimeFn fTerm.toFunc, fun x => ?_⟩
  simp only [bitsToNat_natToBits, evalPV1Pure_termToFunc]
  exact hfTerm (fun _ => x)

/-- **Buss `IS¹₂` Witnessing → Physical Clocked `BinaryMachine` `FP`:**
Every `IS¹₂`-provable unary `∀x ∃y ≤ t(x), φ(y, x)` (`φ ∈ Σ₁ᵇ`) yields a physical clocked
`BinaryMachine` transducer `g : Word → Word` (`BMPolyTimeFn g`). -/
theorem is12_witnessing_extracts_bm_fp {t : PV1Term false 1} {φ : BussForm 2}
    (hφ : IsSigma1b φ = true) (π : IS12Proof [] (.exB t φ)) :
    ∃ g : Word → Word, BMPolyTimeFn g ∧
      ∀ x : Nat,
        let y := bitsToNat (g (natToBits x))
        y ≤ evalTermPure (fun _ => x) t ∧ Sat (consEnv y (fun _ => x)) φ :=
  s12_witnessing_extracts_bm_fp hφ (is12_to_s12 π)

/-! ## Section 3: Syntactic `IS¹₂` / `S¹₂` Discharge of Circuit Lower-Bound Refuters -/

/-- **Syntactic `S¹₂` Circuit Lower-Bound Proof → Physical `BinaryMachine` Refuter &
`IS12CircuitBoundWitness`:**
Given any syntactic `S12Proof [] [.exB bound φ]` (`φ ∈ Σ₁ᵇ`) whose matrix `φ(y, u)` soundly
expresses `circuitRefuteSearch L S` under `encodeWordNZ` / `decodeWordNZ`, Buss witnessing and
`PV₁ → BinaryMachine` compilation constructively extract:
1. a concrete polynomial-time physical clocked `BinaryMachine` refuter `refuter : Word → Word`,
2. `InBMFP (circuitRefuteSearch L S)` and `InFP (circuitRefuteSearch L S)`, and
3. an `AvoidAndIntuitionisticBounds.IS12CircuitBoundWitness L S` without assuming `PolyTimeFn`
   extraction as an unproved hypothesis field. -/
theorem s12_circuit_lower_bound_extracts_bm_refuter
    (L : Word → Bool) (S : Nat → Nat)
    {bound : PV1Term false 1} {φ : BussForm 2} (hφ : IsSigma1b φ = true)
    (hSound : ∀ (u : Word) (y : Nat),
      Sat (consEnv y (fun _ => encodeWordNZ u)) φ →
      (circuitRefuteSearch L S).rel u (decodeWordNZ y))
    (π : S12Proof [] [.exB bound φ]) :
    ∃ refuter : Word → Word,
      BMPolyTimeFn refuter ∧
      PolyTimeFn refuter ∧
      InBMFP (circuitRefuteSearch L S) ∧
      InFP (circuitRefuteSearch L S) ∧
      Nonempty (IS12CircuitBoundWitness L S) ∧
      (∀ {n : Nat} {C : OracleCircuit.Circuit},
        C.WellFormed → C.varCount = n → (OracleCircuit.encode C).length ≤ S n →
        let x := refuter (pairWord (List.replicate n true) (OracleCircuit.encode C))
        x.length = n ∧ evalPure C x ≠ L x) := by
  obtain ⟨fTerm, hfTerm⟩ := s12_witnessing_extracts_pv1 hφ π
  let refuter : Word → Word :=
    fun u => decodeWordNZ (evalPV1Pure fTerm.toFunc (fun _ => encodeWordNZ u))
  have hCore : CorePolyTimeFn refuter := pv1_wordNZ_to_corePolyTimeFn fTerm.toFunc
  have hBM : BMPolyTimeFn refuter := coreWordExpr_to_bm_polyTimeFn hCore
  have hPoly : PolyTimeFn refuter := hCore.toPolyTimeFn
  have hRel : ∀ u : Word, (circuitRefuteSearch L S).rel u (refuter u) := fun u => by
    have hsat := (hfTerm (fun _ => encodeWordNZ u)).2
    have heq : evalTermPure (fun _ => encodeWordNZ u) fTerm =
        evalPV1Pure fTerm.toFunc (fun _ => encodeWordNZ u) :=
      (evalPV1Pure_termToFunc _ fTerm).symm
    rw [heq] at hsat
    exact hSound u _ hsat
  have hSpec : ∀ {n : Nat} {C : OracleCircuit.Circuit},
      C.WellFormed → C.varCount = n → (OracleCircuit.encode C).length ≤ S n →
      let x := refuter (pairWord (List.replicate n true) (OracleCircuit.encode C))
      x.length = n ∧ evalPure C x ≠ L x := fun hwf hvar hsize =>
    (circuitRefuteSearch_spec L S hwf hvar hsize _).mp (hRel _)
  exact ⟨refuter, hBM, hPoly, ⟨refuter, hBM, hRel⟩, ⟨refuter, hPoly, hRel⟩,
    ⟨⟨refuter, hPoly, hSpec⟩⟩, hSpec⟩

/-- **Syntactic `IS¹₂` Circuit Lower-Bound Proof → Physical `BinaryMachine` Refuter &
`IS12CircuitBoundWitness`:**
Discharges `AvoidAndIntuitionisticBounds.IS12CircuitBoundWitness` directly from a syntactic
intuitionistic `IS12Proof [] (.exB bound φ)` without assuming polynomial-time extraction. -/
theorem is12_circuit_lower_bound_extracts_bm_refuter
    (L : Word → Bool) (S : Nat → Nat)
    {bound : PV1Term false 1} {φ : BussForm 2} (hφ : IsSigma1b φ = true)
    (hSound : ∀ (u : Word) (y : Nat),
      Sat (consEnv y (fun _ => encodeWordNZ u)) φ →
      (circuitRefuteSearch L S).rel u (decodeWordNZ y))
    (π : IS12Proof [] (.exB bound φ)) :
    ∃ refuter : Word → Word,
      BMPolyTimeFn refuter ∧
      PolyTimeFn refuter ∧
      InBMFP (circuitRefuteSearch L S) ∧
      InFP (circuitRefuteSearch L S) ∧
      Nonempty (IS12CircuitBoundWitness L S) ∧
      (∀ {n : Nat} {C : OracleCircuit.Circuit},
        C.WellFormed → C.varCount = n → (OracleCircuit.encode C).length ≤ S n →
        let x := refuter (pairWord (List.replicate n true) (OracleCircuit.encode C))
        x.length = n ∧ evalPure C x ≠ L x) :=
  s12_circuit_lower_bound_extracts_bm_refuter L S hφ hSound (is12_to_s12 π)

/-- **Syntactic `IS¹₂` Superpolynomial `SAT` Lower Bound → White-Box Uniform `SAT` Refuter & `SAT ∉ P`:**
Combines `is12_circuit_lower_bound_extracts_bm_refuter` with
`AvoidAndIntuitionisticBounds.constructive_bound_collapses_to_avoid_and_sat_refuter`: any
syntactic `IS¹₂` proof of a superpolynomial circuit lower bound for `SAT` constructively extracts
a physical `BinaryMachine` circuit refuter, yields `¬ SATCertificate.InP SATCertificate.satWord`,
and produces white-box polynomial-time refuters against every uniform `P`-time `SAT` candidate. -/
theorem is12_sat_circuit_bound_collapses_to_uniform_sat_refuter
    {S : Nat → Nat} {bound : PV1Term false 1} {φ : BussForm 2}
    (hφ : IsSigma1b φ = true)
    (hSound : ∀ (u : Word) (y : Nat),
      Sat (consEnv y (fun _ => encodeWordNZ u)) φ →
      (satCircuitRefuteSearch S).rel u (decodeWordNZ y))
    (hS_superpoly : ∀ c₀ k₀ : Nat, ∃ n₀ : Nat, ∀ n : Nat, n₀ ≤ n → c₀ * (n + 1) ^ k₀ ≤ S n)
    (π : IS12Proof [] (.exB bound φ)) :
    InBMFP (satCircuitRefuteSearch S) ∧
    ¬ SATCertificate.InP SATCertificate.satWord ∧
    (∀ M : Word → Bool, SATCertificate.InP M →
      ∃ (c₀ k₀ n₀ : Nat) (f : Word → Word), PolyTimeFn f ∧
        ∀ n : Nat, n₀ ≤ n → ∃ C : OracleCircuit.Circuit,
          C.WellFormed ∧ C.varCount = n ∧ (OracleCircuit.encode C).length ≤ c₀ * (n + 1) ^ k₀ ∧
          (∀ z : Word, z.length = n → evalPure C z = M z) ∧
          let x := f (pairWord (List.replicate n true) (OracleCircuit.encode C))
          x.length = n ∧ M x ≠ SATCertificate.satWord x) := by
  obtain ⟨_, _, _, hBMFP, hFP, _, _⟩ :=
    is12_circuit_lower_bound_extracts_bm_refuter SATCertificate.satWord S hφ hSound π
  have hCol := constructive_bound_collapses_to_avoid_and_sat_refuter hFP hS_superpoly
  exact ⟨hBMFP, hCol.2.1, hCol.1⟩

/-! ## Section 4: Concrete Non-Vacuous `IS¹₂` / `S¹₂` Derivations and Unified Synthesis -/

/-- Non-vacuous concrete `IS¹₂` derivation exercising `Σ₁ᵇ`-`PIND` (`∀ x, ∃ y ≤ x, y = x`):
proves `∃ y ≤ x, y = x` via `IS12Proof.pind` on the induction formula `∃ y ≤ a, y = a`. -/
theorem concrete_is12_pind_self_witness :
    IS12Proof ([] : List (BussForm 1)) (.exB (.var 0) (.eq (.var 0) (.var 1))) := by
  let φ : BussForm 2 := .exB (.var 0) (.eq (.var 0) (.var 1))
  have hsubt : φ.subst (substOne (.var 0)) = .exB (.var 0) (.eq (.var 0) (.var 1)) := by
    simp only [φ, BussForm.subst, PV1Term.subst, substOne, liftSubst]
    rfl
  rw [← hsubt]
  refine IS12Proof.pind φ (.var 0) rfl ?_ ?_
  · have hsub0 : φ.subst (substOne zeroTerm) = .exB zeroTerm (.eq (.var 0) zeroTerm) := by
      simp only [φ, BussForm.subst, PV1Term.subst, substOne, liftSubst, zeroTerm]
      congr 1; congr 1
      change PV1Term.rename Fin.succ (PV1Term.app (.zero 0) Fin.elim0) = _
      simp only [PV1Term.rename]; congr 1; funext i; exact i.elim0
    rw [hsub0]
    have hEq0 : (BussForm.eq (.var 0) zeroTerm : BussForm 2).subst (substOne zeroTerm) =
        .eq zeroTerm zeroTerm := by
      simp only [BussForm.subst, PV1Term.subst, substOne, zeroTerm]
      congr 1; congr 1; funext i; exact i.elim0
    exact .exBR zeroTerm (.basicAx (.leRefl zeroTerm)) (hEq0 ▸ .eqRefl zeroTerm)
  · have hEqA : (BussForm.eq (.var 0) (.var 1) : BussForm 3).subst
        (substOne (PV1Term.var (b := false) (ctx := 2) 0)) = .eq (.var 0) (.var 0) := by
      simp only [BussForm.subst, PV1Term.subst, substOne]; rfl
    exact .exBR (PV1Term.var (b := false) (ctx := 2) 0) (.basicAx (.leRefl (.var 0)))
      (hEqA ▸ .eqRefl (.var 0))

/-- Non-vacuous concrete `IS¹₂` derivation exercising sharply bounded universal introduction
(`allSharpR`): proves `∀ y ≤ |x|, ∃ z ≤ x, z = y` in `IS¹₂`. -/
theorem concrete_is12_allSharp_witness :
    IS12Proof ([] : List (BussForm 1))
      (.allSharp (.var 0) (.exB (.var 1) (.eq (.var 0) (.var 1)))) := by
  refine IS12Proof.allSharpR rfl ?_
  let v0 : PV1Term false 2 := .var 0
  let v1 : PV1Term false 2 := .var 1
  have hren : (PV1Term.var (b := false) (ctx := 1) 0).rename Fin.succ = v1 := rfl
  rw [hren]
  have h1 : IS12Proof [.le v0 (bitLenTerm v1)] (.le v0 (bitLenTerm v1)) :=
    .ax List.mem_cons_self rfl
  have h2 : IS12Proof [.le v0 (bitLenTerm v1)] (.le (bitLenTerm v1) v1) :=
    .basicAx (.bitLenLeSelf v1)
  have hconj : IS12Proof [.le v0 (bitLenTerm v1)]
      (.conj (.le v0 (bitLenTerm v1)) (.le (bitLenTerm v1) v1)) := .conjR h1 h2
  have htr : IS12Proof [.le v0 (bitLenTerm v1)]
      (.impl (.conj (.le v0 (bitLenTerm v1)) (.le (bitLenTerm v1) v1)) (.le v0 v1)) :=
    .basicAx (.leTrans v0 (bitLenTerm v1) v1)
  have hle : IS12Proof [.le v0 (bitLenTerm v1)] (.le v0 v1) :=
    .cut _ rfl rfl htr (.implL rfl rfl hconj (.ax List.mem_cons_self rfl))
  have hEqY : (BussForm.eq (.var 0) (.var 1) : BussForm 3).subst (substOne v0) = .eq v0 v0 := by
    simp only [BussForm.subst, PV1Term.subst, substOne, v0]; rfl
  exact .exBR v0 hle (hEqY ▸ .eqRefl v0)

/-- Unified synthesis theorem for Buss's (1986) `S¹₂` / `IS¹₂` bounded arithmetic witnessing,
`∀Σ₁ᵇ`-conservativity over Cobham `PV₁`, physical clocked `BinaryMachine` `FP` compilation,
syntactic `IS¹₂` circuit-bound refuter extraction, and non-vacuous concrete `IS¹₂` derivations. -/
theorem buss_s12_witnessing_synthesis :
    -- (1) Full `S¹₂` and `IS¹₂` `Σ₁ᵇ` Witnessing Theorems extracting pure `PV₁` terms
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      IsSigma1b φ = true → S12Proof [] [.exB t φ] →
        ∃ f : PV1Term false ctx, ∀ ρ : Fin ctx → Nat,
          evalTermPure ρ f ≤ evalTermPure ρ t ∧ Sat (consEnv (evalTermPure ρ f) ρ) φ) ∧
    -- (2) `IS¹₂ ⊆ S¹₂` and `PV₁ ⊆ S¹₂` syntactic embeddings
    ((∀ {ctx : Nat} {Γ : List (BussForm ctx)} {C : BussForm ctx},
        IS12Proof Γ C → S12Proof Γ [C]) ∧
     (∀ {ctx : Nat} {Γ Δ : List (PV1QFFormula false ctx)},
        PV1SeqProof false Γ Δ .bot → S12Proof (Γ.map ofPV1QF) (Δ.map ofPV1QF))) ∧
    -- (3) Physical clocked `BinaryMachine` `FP` witness extraction for `S¹₂` / `IS¹₂`
    (∀ {t : PV1Term false 1} {φ : BussForm 2},
      IsSigma1b φ = true → S12Proof [] [.exB t φ] →
        ∃ g : Word → Word, BMPolyTimeFn g ∧
          ∀ x : Nat,
            let y := bitsToNat (g (natToBits x))
            y ≤ evalTermPure (fun _ => x) t ∧ Sat (consEnv y (fun _ => x)) φ) ∧
    -- (4) Syntactic `IS¹₂` discharge of `IS12CircuitBoundWitness` & physical `BinaryMachine` refuters
    (∀ (L : Word → Bool) (S : Nat → Nat) {bound : PV1Term false 1} {φ : BussForm 2},
      IsSigma1b φ = true →
      (∀ (u : Word) (y : Nat),
        Sat (consEnv y (fun _ => encodeWordNZ u)) φ →
        (circuitRefuteSearch L S).rel u (decodeWordNZ y)) →
      IS12Proof [] (.exB bound φ) →
      InBMFP (circuitRefuteSearch L S) ∧ InFP (circuitRefuteSearch L S) ∧
        Nonempty (IS12CircuitBoundWitness L S)) ∧
    -- (5) Non-vacuous `IS¹₂` derivations exercising `PIND` and `allSharpR`
    (IS12Proof ([] : List (BussForm 1)) (.exB (.var 0) (.eq (.var 0) (.var 1))) ∧
     IS12Proof ([] : List (BussForm 1))
       (.allSharp (.var 0) (.exB (.var 1) (.eq (.var 0) (.var 1))))) :=
  ⟨fun hφ π => s12_witnessing_extracts_pv1 hφ π,
   ⟨fun π => is12_to_s12 π, fun π => pv1_qf_embeds_into_s12 π⟩,
   fun hφ π => s12_witnessing_extracts_bm_fp hφ π,
   fun L S _ _ hφ hSound π => by
     obtain ⟨_, _, _, hBM, hFP, hWit, _⟩ :=
       is12_circuit_lower_bound_extracts_bm_refuter L S hφ hSound π
     exact ⟨hBM, hFP, hWit⟩,
   ⟨concrete_is12_pind_self_witness, concrete_is12_allSharp_witness⟩⟩

end PNP.BussS12Witnessing
