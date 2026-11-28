/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekRandomForcingCore
import PNP.RelativizedBoundedArithmeticSeparations

/-!
# Krajíček Random-Variable Forcing Models: Independence, `WPHP`/`dWPHP` & Ultrafilter Quotients

This module builds the concrete Boolean-valued random-variable forcing models, quantitative
decision-tree bounds, ultrafilter quotient structures, and bounded-arithmetic independence results
of Jan Krajíček's *Forcing with Random Variables and Proof Complexity* (Cambridge University Press,
2011, Chapters 1–5) on top of `PNP.KrajicekRandomForcingCore` and the relativized bounded
arithmetic hierarchy (`PNP.RelativizedBoundedArithmetic*`, `PNP.PV1BoundedArithmetic`).

## Architecture

1. **Section 1 — Relativized `K(F)` Families, Soundness & Theorem 3 (`kf_countermodel_implies_pv1_s12_unprovable`):**
   - Extends `SampleSpaceSeq` to oracle-indexed sample spaces `RelSampleSpaceSeq` and defines
     `RelRVFamily Ω` (random-variable families closed under all relativized `RelPV1Func`
     operations).
   - Proves zero-error forcing soundness (`krajicek_rel_pv1_forcing_soundness`) and `S¹₂(α)`
     forcing witnessing (`krajicek_rel_s12_forcing_witnessing`), yielding **Theorem 3**
     (`kf_countermodel_implies_unprovable`, `kf_countermodel_implies_pv1_s12_unprovable`): any
     `K(F)` countermodel refuting every candidate witness `β ∈ F` on a non-negligible fraction of
     `Ω_n` unconditionally implies unprovability in both `PV₁(α)` and `S¹₂(α)`.
2. **Section 2 — Decision-Tree Compilation & Exact Finite-Table Extension Counting Engine:**
   - Compiles every `f : RelPV1Func k` into an explicit `OracleDTree Nat` (`compileRelPV1Tree`)
     with exact semantic agreement and uniform depth bounded by `(relQueryPoly f).eval (maxBitLen xs)`.
   - Establishes the base-`M` table bijection `decodeTable : Fin (M ^ D) → (Fin D → Fin M)` and
     exact counting equivalence `countFin_decodeTable`, together with partial-assignment extension
     counting `countExt`.
   - Proves three quantitative bounds from this single engine:
     * **Birthday Collision Bound (`oracleDTree_birthday_collision_bound`):** probability
       `≤ (d^2 + 1) / M` of outputting a collision of a uniform random function `Fin D → Fin M`;
     * **Preimage Hitting Bound (`oracleDTree_preimage_bound`):** probability `≤ (d + 1) / M` of
       finding a preimage of a target `b : Fin M`;
     * **Dual WPHP Non-Range Failure Bound (`oracleDTree_dwphp_failure_bound`):** for uniform
       `g : Fin D → Fin (2 * D)` and `2 * d ≤ D`, probability `≤ 4 / 5` of outputting a point
       outside `range(g)` (i.e., failure fraction `≥ 1 / 5`).
3. **Section 3 — Concrete `F_polyQuery` Models & `K(F_q) ⊨ PV₁(α) + S¹₂(α)` vs. `WPHP`/`PHP`/`dWPHP`:**
   - Constructs `tableSampleSpace` and the constructive (`Classical.choice`-free) `RelPV1Func`-closed
     family `F_polyQuery`.
   - Proves `kf_random_oracle_fails_wphp`, `kf_s12Alpha_unprovable_wphp`,
     `kf_random_oracle_fails_php`, `kf_s12Alpha_unprovable_php`,
     `kf_random_oracle_fails_dwphp_preimage`, `kf_s12Alpha_unprovable_dwphp_preimage`, and
     `kf_random_oracle_fails_dwphp`.
4. **Section 4 — Student–Teacher Forcing, Ultrafilter Quotient `K(F)/U`, Łoś's Theorem & Synthesis:**
   - Connects `K(F)` forcing to KPT student–teacher witnessing (`krajicek_rel_kpt_student_teacher_forcing`).
   - Proves unconditional existence of a co-negligible ultrafilter (`exists_kf_ultrafilter`) via a
     self-contained Lewin–Zorn proof, constructs the 2-valued first-order quotient structure
     `RelUltrafilterQuotient F U` (`K(F)/U`), proves **Łoś's Theorem**
     (`los_theorem_for_kf_ultrafilter`) for open and `Σ₀ᵇ(α)` formulas (using `relFindExSharpFn`),
     and exhibits the concrete 2-valued non-standard model `K(F_wphp)/U ⊨ PV₁(α) + S¹₂(α) + ¬ WPHP(α)`
     (`kf_ultrafilter_nonstandard_model_wphp`).
   - Bundles the entire forcing development together with the `APX₁(α) ⊊ APC₁(α)` and relativized
     bounded-arithmetic bridges into `krajicek_random_forcing_synthesis`.
-/

namespace PNP.KrajicekRandomForcing

open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.RelativizedBoundedArithmetic

/-! ## Section 1: Relativized `K(F)` Families, Soundness & Theorem 3 -/

/-- A sequence of nonempty finite sample spaces `Ω_n = Fin (size n)` where each sample point `ω`
determines a total natural-number oracle `oracleAt n ω : Oracle`. -/
structure RelSampleSpaceSeq extends SampleSpaceSeq where
  -- Oracle realized at stage `n` and sample point `ω ∈ Ω_n`.
  oracleAt : (n : Nat) → Fin (size n) → Oracle

/-- A relativized Krajíček random-variable family `F` over `Ω : RelSampleSpaceSeq`, closed under
pointwise application of every `RelPV1Func k` evaluated against `Ω.oracleAt n ω`. -/
structure RelRVFamily (Ω : RelSampleSpaceSeq) where
  -- Membership predicate `α ∈ F`.
  mem : RV Ω.toSampleSpaceSeq → Prop
  -- Closure under pointwise evaluation of every relativized `PV₁(α)` function.
  relPV1_closed : ∀ {k : Nat} (f : RelPV1Func k) (αs : Fin k → RV Ω.toSampleSpaceSeq),
    (∀ i : Fin k, mem (αs i)) →
    mem (fun n ω => evalRelPV1 (Ω.oracleAt n ω) f (fun i => αs i n ω))

/-- Every `RelRVFamily Ω` restricts to a pure `RVFamily Ω.toSampleSpaceSeq`. -/
def RelRVFamily.toPureRVFamily {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω) :
    RVFamily Ω.toSampleSpaceSeq where
  mem := F.mem
  pv1_closed := by
    intro k f αs hαs
    have h := F.relPV1_closed (liftPureToRel f) αs hαs
    have heq :
        (fun n ω => evalRelPV1 (Ω.oracleAt n ω) (liftPureToRel f) (fun i => αs i n ω)) =
        (fun n ω => evalPV1Pure f (fun i => αs i n ω)) := by
      funext n ω
      exact congrArg Prod.fst (evalRelPV1WithQueries_liftPure (Ω.oracleAt n ω) f _)
    rwa [heq] at h

/-- Membership of a context environment `ρ : Fin ctx → RV` in a `RelRVFamily`. -/
def RelEnvIn {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω) {ctx : Nat}
    (ρ : Fin ctx → RV Ω.toSampleSpaceSeq) : Prop :=
  ∀ i : Fin ctx, F.mem (ρ i)

/-- Prepending a member preserves `RelEnvIn`. -/
theorem relEnvIn_consRV {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω} {ctx : Nat}
    {α : RV Ω.toSampleSpaceSeq} {ρ : Fin ctx → RV Ω.toSampleSpaceSeq}
    (hα : F.mem α) (hρ : RelEnvIn F ρ) :
    RelEnvIn F (consRV α ρ) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hα
  | succ j => exact hρ j

/-- Every `RelRVFamily` contains every constant random variable. -/
theorem RelRVFamily.const_mem {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω) (c : Nat) :
    F.mem (constRV Ω.toSampleSpaceSeq c) :=
  F.toPureRVFamily.const_mem c

/-- Pointwise evaluation of a `RelPV1Term ctx` over a `RelSampleSpaceSeq`. -/
def evalRelTermRV {Ω : RelSampleSpaceSeq} {ctx : Nat}
    (ρ : Fin ctx → RV Ω.toSampleSpaceSeq) (t : RelPV1Term ctx) : RV Ω.toSampleSpaceSeq :=
  fun n ω => evalRelTerm (Ω.oracleAt n ω) (fun i => ρ i n ω) t

/-- Every `RelRVFamily` is closed under evaluating arbitrary `RelPV1Term ctx` terms. -/
theorem RelRVFamily.term_closed {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω) {ctx : Nat}
    {ρ : Fin ctx → RV Ω.toSampleSpaceSeq} (hρ : RelEnvIn F ρ) (t : RelPV1Term ctx) :
    F.mem (evalRelTermRV ρ t) := by
  have h := F.relPV1_closed t.toFunc ρ hρ
  have heq : (fun n ω => evalRelPV1 (Ω.oracleAt n ω) t.toFunc (fun i => ρ i n ω)) =
      evalRelTermRV ρ t := by
    funext n ω
    exact evalRelPV1_termToFunc (Ω.oracleAt n ω) (fun i => ρ i n ω) t
  rwa [heq] at h

/-- Pointwise Boolean-valued truth assignment `⟦φ(ρ)⟧ : Event Ω` for a `Σ₀ᵇ(α)` `RelBussForm`. -/
def relBvEval {Ω : RelSampleSpaceSeq} {ctx : Nat} (φ : RelBussForm ctx)
    (ρ : Fin ctx → RV Ω.toSampleSpaceSeq) : Event Ω.toSampleSpaceSeq :=
  fun n ω => relEvalSigma0b (Ω.oracleAt n ω) (fun i => ρ i n ω) φ

/-- Relativized `K(F)`-forcing of a `Σ₀ᵇ(α)` formula: `⟦φ(ρ)⟧ = 1` in `ℬ_F`. -/
def RelForcesSigma0b {Ω : RelSampleSpaceSeq} (_F : RelRVFamily Ω) {ctx : Nat}
    (φ : RelBussForm ctx) (ρ : Fin ctx → RV Ω.toSampleSpaceSeq) : Prop :=
  Negligible (Event.compl (relBvEval φ ρ))

/-- Relativized bounded existential forcing in `K(F)` for a `Σ₀ᵇ(α)` body `φ`: there exists
`β ∈ F` such that `β ≤ t(ρ) ∧ φ(β, ρ)` fails only on a negligible set. -/
def RelForcesBoundedExists {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω) {ctx : Nat}
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (ρ : Fin ctx → RV Ω.toSampleSpaceSeq) :
    Prop :=
  ∃ β : RV Ω.toSampleSpaceSeq, F.mem β ∧
    Negligible (fun n ω =>
      !(decide (β n ω ≤ evalRelTermRV ρ t n ω) && relBvEval φ (consRV β ρ) n ω))

/-- Relativized bounded existential forcing in `K(F)` for an arbitrary `RelBussForm` body `φ`. -/
def RelForcesSat {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω) {ctx : Nat}
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (ρ : Fin ctx → RV Ω.toSampleSpaceSeq) :
    Prop :=
  ∃ β : RV Ω.toSampleSpaceSeq, F.mem β ∧
    ∃ E : Event Ω.toSampleSpaceSeq, Negligible E ∧
      ∀ (n : Nat) (ω : Fin (Ω.size n)), E n ω = false →
        β n ω ≤ evalRelTermRV ρ t n ω ∧
        RelSat (Ω.oracleAt n ω) (consEnv (β n ω) (fun i => ρ i n ω)) φ

/-- Disjunction of a finite list of `RelBussForm ctx` formulas. -/
def relBigDisj {ctx : Nat} : List (RelBussForm ctx) → RelBussForm ctx
  | [] => .bot
  | φ :: Δ => .disj φ (relBigDisj Δ)

/-- `relBigDisj Δ` is `Σ₀ᵇ(α)` whenever every formula in `Δ` is `Σ₀ᵇ(α)`. -/
theorem isRelSigma0b_relBigDisj {ctx : Nat} :
    ∀ (Δ : List (RelBussForm ctx)), AllRelSigma0b Δ → IsRelSigma0b (relBigDisj Δ) = true
  | [], _ => rfl
  | φ :: Δ, hAll => by
      simp only [relBigDisj, IsRelSigma0b, Bool.and_eq_true]
      exact ⟨hAll φ List.mem_cons_self,
        isRelSigma0b_relBigDisj Δ (fun δ hδ => hAll δ (List.mem_cons_of_mem _ hδ))⟩

/-- `RelSat` of `relBigDisj Δ` is equivalent to `AnySat`. -/
theorem relSat_relBigDisj_iff (α : Oracle) {ctx : Nat} (ρ : Fin ctx → Nat) :
    ∀ (Δ : List (RelBussForm ctx)),
      RelSat α ρ (relBigDisj Δ) ↔ AnySat α ρ Δ
  | [] => by simp [relBigDisj, RelSat]
  | φ :: Δ => by
      simp only [relBigDisj, RelSat, relSat_relBigDisj_iff α ρ Δ]
      constructor
      · rintro (h | ⟨δ, hδ, h⟩)
        · exact ⟨φ, List.mem_cons_self, h⟩
        · exact ⟨δ, List.mem_cons_of_mem _ hδ, h⟩
      · rintro ⟨δ, hδ, h⟩
        rcases List.mem_cons.mp hδ with rfl | ht
        · exact Or.inl h
        · exact Or.inr ⟨δ, ht, h⟩

private theorem list_not_all_true_rel {α : Type} (p : α → Bool) :
    ∀ (xs : List α), (¬ ∀ x ∈ xs, p x = true) → ∃ x ∈ xs, p x = false
  | [], h => False.elim (h (fun _ hx => nomatch hx))
  | a :: as, h => by
      cases ha : p a with
      | false => exact ⟨a, List.mem_cons_self, ha⟩
      | true =>
          have hnot : ¬ ∀ x ∈ as, p x = true := fun has =>
            h fun x hx => by
              rcases List.mem_cons.mp hx with rfl | ht
              · exact ha
              · exact has x ht
          obtain ⟨x, hx, hf⟩ := list_not_all_true_rel p as hnot
          exact ⟨x, List.mem_cons_of_mem _ hx, hf⟩

/-- **Relativized `K(F)` Soundness for `PV₁(α)` & `S¹₂(α)` (`krajicek_rel_pv1_forcing_soundness`):**
Every `RelProof sys ctx Γ Δ` (for any `sys ∈ {pv1Open, pv1Seq, s12, t12}`) over `Σ₀ᵇ(α)` sequents
is forced in every `RelRVFamily Ω` with zero pointwise error. -/
theorem krajicek_rel_pv1_forcing_soundness {sys : RelProofSys} {Ω : RelSampleSpaceSeq}
    (F : RelRVFamily Ω) {ctx : Nat} {Γ Δ : List (RelBussForm ctx)}
    (hΓ0 : AllRelSigma0b Γ) (hΔ0 : AllRelSigma0b Δ)
    (π : RelProof sys ctx Γ Δ) (ρ : Fin ctx → RV Ω.toSampleSpaceSeq)
    (hΓ : ∀ γ ∈ Γ, RelForcesSigma0b F γ ρ) :
    RelForcesSigma0b F (relBigDisj Δ) ρ := by
  have hpt : ∀ (n : Nat) (ω : Fin (Ω.size n)),
      (∀ γ ∈ Γ, relBvEval γ ρ n ω = true) →
      relBvEval (relBigDisj Δ) ρ n ω = true := by
    intro n ω hG
    have hAllSat : AllSat (Ω.oracleAt n ω) (fun i => ρ i n ω) Γ := fun γ hγ =>
      (relEvalSigma0b_iff_relSat (Ω.oracleAt n ω) (fun i => ρ i n ω) (hΓ0 γ hγ)).mp (hG γ hγ)
    have hAnySat := relProof_sound (Ω.oracleAt n ω) π (fun i => ρ i n ω) hAllSat
    have hDisjSat := (relSat_relBigDisj_iff (Ω.oracleAt n ω) (fun i => ρ i n ω) Δ).mpr hAnySat
    exact (relEvalSigma0b_iff_relSat (Ω.oracleAt n ω) (fun i => ρ i n ω)
      (isRelSigma0b_relBigDisj Δ hΔ0)).mpr hDisjSat
  refine negligible_subset ?_
    (negligible_bigUnion (Γ.map (fun γ => Event.compl (relBvEval γ ρ))) ?_)
  · intro n ω hfail
    simp only [Event.compl, Bool.not_eq_true'] at hfail
    simp only [Event.bigUnion, List.any_eq_true, List.mem_map]
    by_cases hall : ∀ γ ∈ Γ, relBvEval γ ρ n ω = true
    · have hok := hpt n ω hall; rw [hok] at hfail; cases hfail
    · obtain ⟨γ, hγ, hf⟩ := list_not_all_true_rel (fun γ => relBvEval γ ρ n ω) Γ hall
      exact ⟨Event.compl (relBvEval γ ρ), ⟨γ, hγ, rfl⟩, by simp [Event.compl, hf]⟩
  · intro E hE
    rcases List.mem_map.mp hE with ⟨γ, hγ, rfl⟩
    exact hΓ γ hγ

/-- **Relativized `S¹₂(α)` Witnessing in `K(F)` (`krajicek_rel_s12_forcing_witnessing`):**
Every `S12AlphaProof ctx [] [.exB t φ]` (`φ ∈ Σ₁ᵇ(α)`) yields a `RelPV1Func`-generated witness
`β ∈ F` forcing `β ≤ t ∧ φ(β, ρ)` with zero error (`Pr = 1`). -/
theorem krajicek_rel_s12_forcing_witnessing {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω)
    {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (hφ : IsRelSigma1b φ = true)
    (π : S12AlphaProof ctx [] [.exB t φ]) {ρ : Fin ctx → RV Ω.toSampleSpaceSeq}
    (hρ : RelEnvIn F ρ) :
    ∃ β : RV Ω.toSampleSpaceSeq, F.mem β ∧
      (∀ (n : Nat) (ω : Fin (Ω.size n)),
        β n ω ≤ evalRelTermRV ρ t n ω ∧
        RelSat (Ω.oracleAt n ω) (consEnv (β n ω) (fun i => ρ i n ω)) φ) ∧
      RelForcesSat F t φ ρ ∧
      (IsRelSigma0b φ = true → RelForcesBoundedExists F t φ ρ) := by
  rcases s12Alpha_sigma1b_witnessing_relPV1 t φ hφ π with ⟨w, hw, _⟩
  let β : RV Ω.toSampleSpaceSeq := fun n ω => evalRelPV1 (Ω.oracleAt n ω) w (fun i => ρ i n ω)
  have hβ : F.mem β := F.relPV1_closed w ρ hρ
  have hpt : ∀ (n : Nat) (ω : Fin (Ω.size n)),
      β n ω ≤ evalRelTermRV ρ t n ω ∧
      RelSat (Ω.oracleAt n ω) (consEnv (β n ω) (fun i => ρ i n ω)) φ :=
    fun n ω => hw (Ω.oracleAt n ω) (fun i => ρ i n ω)
  refine ⟨β, hβ, hpt,
    ⟨β, hβ, Event.bot Ω.toSampleSpaceSeq, negligible_false Ω.toSampleSpaceSeq,
      fun n ω _ => hpt n ω⟩,
    fun h0 => ?_⟩
  refine ⟨β, hβ, ?_⟩
  have hbot : (fun n ω =>
      !(decide (β n ω ≤ evalRelTermRV ρ t n ω) && relBvEval φ (consRV β ρ) n ω)) =
      Event.bot Ω.toSampleSpaceSeq := by
    funext n ω
    have ⟨hle, hsat⟩ := hpt n ω
    have hsb : relBvEval φ (consRV β ρ) n ω = true := by
      dsimp only [relBvEval]
      rw [consRV_eval_eq]
      exact (relEvalSigma0b_iff_relSat (Ω.oracleAt n ω)
        (consEnv (β n ω) (fun i => ρ i n ω)) h0).mpr hsat
    simp [Event.bot, hle, hsb]
  rw [hbot]; exact negligible_false Ω.toSampleSpaceSeq

/-- **Theorem 3A (`kf_countermodel_implies_unprovable`):**
Krajíček's `K(F)` model-theoretic independence criterion for relativized bounded arithmetic: if
there exists a `RelRVFamily` `F` over `Ω` and environment `ρ ∈ F` such that EVERY candidate witness
`β ∈ F` fails to witness `∃y ≤ t(ρ), φ(y, ρ)` on a non-negligible fraction of `Ω_n`, then
`∃y ≤ t(x), φ(y, x)` is unprovable in `PV₁(α)` (`PV1AlphaProof`, `PV1AlphaSeqProof`) and `S¹₂(α)`
(`S12AlphaProof`). -/
theorem kf_countermodel_implies_unprovable {ctx : Nat}
    (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)) (hφ : IsRelSigma0b φ = true)
    (hcounter : ∃ (Ω : RelSampleSpaceSeq) (F : RelRVFamily Ω)
      (ρ : Fin ctx → RV Ω.toSampleSpaceSeq),
      RelEnvIn F ρ ∧ ¬ RelForcesBoundedExists F t φ ρ) :
    (¬ Nonempty (PV1AlphaProof ctx [] [.exB t φ])) ∧
    (¬ Nonempty (PV1AlphaSeqProof ctx [] [.exB t φ])) ∧
    (¬ Nonempty (S12AlphaProof ctx [] [.exB t φ])) := by
  rcases hcounter with ⟨Ω, F, ρ, hρ, hfail⟩
  have hs12 : ¬ Nonempty (S12AlphaProof ctx [] [.exB t φ]) := by
    rintro ⟨π⟩
    obtain ⟨_, _, _, _, hbe⟩ :=
      krajicek_rel_s12_forcing_witnessing F t φ (isRelSigma1b_of_isRelSigma0b hφ) π hρ
    exact hfail (hbe hφ)
  have hpv1Seq : ¬ Nonempty (PV1AlphaSeqProof ctx [] [.exB t φ]) := by
    rintro ⟨π⟩
    exact hs12 ⟨pv1AlphaSeq_to_s12Alpha π⟩
  have hpv1Open : ¬ Nonempty (PV1AlphaProof ctx [] [.exB t φ]) := by
    rintro ⟨π⟩
    exact hpv1Seq ⟨pv1Alpha_to_pv1AlphaSeq π⟩
  exact ⟨hpv1Open, hpv1Seq, hs12⟩

/-- **Theorem 3B (`kf_countermodel_implies_pv1_s12_unprovable`):**
Combined pure and relativized `K(F)` model-theoretic independence criterion covering both
unrelativized (`S¹₂`, `IS¹₂`) and relativized (`PV₁(α)`, `S¹₂(α)`) bounded arithmetic. -/
theorem kf_countermodel_implies_pv1_s12_unprovable :
    (∀ {ctx : Nat} {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      IsSigma0b φ = true →
      (∃ (Ω : SampleSpaceSeq) (F : RVFamily Ω) (ρ : Fin ctx → RV Ω),
        EnvIn F ρ ∧ ¬ ForcesBoundedExists F t φ ρ) →
      ¬ S12Proof [] [.exB t φ] ∧ ¬ IS12Proof [] (.exB t φ)) ∧
    (∀ {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)),
      IsRelSigma0b φ = true →
      (∃ (Ω : RelSampleSpaceSeq) (F : RelRVFamily Ω) (ρ : Fin ctx → RV Ω.toSampleSpaceSeq),
        RelEnvIn F ρ ∧ ¬ RelForcesBoundedExists F t φ ρ) →
      ¬ Nonempty (PV1AlphaProof ctx [] [.exB t φ]) ∧
      ¬ Nonempty (PV1AlphaSeqProof ctx [] [.exB t φ]) ∧
      ¬ Nonempty (S12AlphaProof ctx [] [.exB t φ])) :=
  ⟨fun hφ hc => kf_pure_countermodel_implies_unprovable hφ hc,
   fun t φ hφ hc => kf_countermodel_implies_unprovable t φ hφ hc⟩

/-! ## Section 2: Decision-Tree Compilation & Exact Finite-Table Extension Counting Engine -/

/-- Adaptive oracle decision tree querying natural-number points `q : Nat` and branching on the
oracle answer `ans : Nat`. -/
inductive OracleDTree (α : Type) : Type
  | leaf (v : α) : OracleDTree α
  | query (q : Nat) (k : Nat → OracleDTree α) : OracleDTree α

/-- Execute an `OracleDTree` against an oracle `α : Oracle`. -/
def OracleDTree.run {α : Type} (orac : Oracle) : OracleDTree α → α
  | .leaf v => v
  | .query q k => (k (orac q)).run orac

/-- Monadic bind on `OracleDTree`. -/
def OracleDTree.bind {α β : Type} : OracleDTree α → (α → OracleDTree β) → OracleDTree β
  | .leaf v, f => f v
  | .query q k, f => .query q (fun ans => (k ans).bind f)

/-- Every leaf value of an `OracleDTree` satisfies predicate `P`. -/
def OracleDTree.AllLeaves {α : Type} (P : α → Prop) : OracleDTree α → Prop
  | .leaf v => P v
  | .query _ k => ∀ ans : Nat, (k ans).AllLeaves P

/-- Every root-to-leaf path in an `OracleDTree` makes at most `d` oracle queries. -/
def OracleDTree.DepthLe {α : Type} (d : Nat) : OracleDTree α → Prop
  | .leaf _ => True
  | .query _ k =>
      match d with
      | 0 => False
      | d' + 1 => ∀ ans : Nat, (k ans).DepthLe d'

/-- Every `OracleDTree` trivially satisfies `AllLeaves (fun _ => True)`. -/
theorem OracleDTree.allLeaves_true {α : Type} :
    ∀ t : OracleDTree α, t.AllLeaves (fun _ => True)
  | .leaf _ => trivial
  | .query _ _ => fun _ => allLeaves_true _

/-- Every leaf satisfies `DepthLe d` for any budget `d`. -/
theorem OracleDTree.depthLe_leaf {α : Type} (d : Nat) (v : α) :
    (OracleDTree.leaf v).DepthLe d := by
  simp [OracleDTree.DepthLe]

/-- Execution of `bind` composes executions. -/
theorem OracleDTree.run_bind {α β : Type} (orac : Oracle) (f : α → OracleDTree β) :
    ∀ t : OracleDTree α, (t.bind f).run orac = (f (t.run orac)).run orac
  | .leaf _ => rfl
  | .query q k => run_bind orac f (k (orac q))

/-- Monotonicity of `DepthLe` in the depth budget `d`. -/
theorem OracleDTree.depthLe_mono {α : Type} :
    ∀ {d₁ d₂ : Nat} {t : OracleDTree α}, d₁ ≤ d₂ → t.DepthLe d₁ → t.DepthLe d₂
  | _, d₂, .leaf v, _, _ => depthLe_leaf d₂ v
  | 0, _, .query _ _, _, h => False.elim h
  | d₁ + 1, 0, .query _ _, hle, _ => by omega
  | d₁ + 1, d₂ + 1, .query _ k, hle, h =>
      fun ans => depthLe_mono (by omega) (h ans)

/-- Monotonicity of `AllLeaves` in the predicate. -/
theorem OracleDTree.allLeaves_mono {α : Type} {P Q : α → Prop} (hPQ : ∀ v, P v → Q v) :
    ∀ {t : OracleDTree α}, t.AllLeaves P → t.AllLeaves Q
  | .leaf v, h => hPQ v h
  | .query _ _, h => fun ans => allLeaves_mono hPQ (h ans)

/-- `AllLeaves` through `bind`. -/
theorem OracleDTree.allLeaves_bind {α β : Type} {P : α → Prop} {Q : β → Prop}
    {f : α → OracleDTree β} (hf : ∀ v, P v → (f v).AllLeaves Q) :
    ∀ {t : OracleDTree α}, t.AllLeaves P → (t.bind f).AllLeaves Q
  | .leaf v, h => hf v h
  | .query _ _, h => fun ans => allLeaves_bind hf (h ans)

/-- `DepthLe` through `bind` when leaf values satisfy `P`. -/
theorem OracleDTree.depthLe_bind {α β : Type} {P : α → Prop} {d₁ d₂ : Nat}
    {f : α → OracleDTree β} (hf : ∀ v, P v → (f v).DepthLe d₂) :
    ∀ {t : OracleDTree α}, t.AllLeaves P → t.DepthLe d₁ → (t.bind f).DepthLe (d₁ + d₂)
  | .leaf v, hP, _ => depthLe_mono (Nat.le_add_left d₂ d₁) (hf v hP)
  | .query _ k, hP, hD => by
      cases d₁ with
      | zero => exact False.elim hD
      | succ d₁' =>
          rw [Nat.succ_add]
          intro ans
          exact depthLe_bind hf (hP ans) (hD ans)

/-- Sequence `m` `OracleDTree Nat`s into a single `OracleDTree (Fin m → Nat)`. -/
def seqOracleDTrees : ∀ {m : Nat}, (Fin m → OracleDTree Nat) → OracleDTree (Fin m → Nat)
  | 0, _ => .leaf Fin.elim0
  | _ + 1, ts =>
      (ts 0).bind fun v =>
        (seqOracleDTrees (fun i => ts i.succ)).bind fun vs => .leaf (consEnv v vs)

/-- Running `seqOracleDTrees` evaluates each component tree. -/
theorem seqOracleDTrees_run (orac : Oracle) :
    ∀ {m : Nat} (ts : Fin m → OracleDTree Nat),
      (seqOracleDTrees ts).run orac = fun i => (ts i).run orac
  | 0, _ => by funext i; exact Fin.elim0 i
  | _ + 1, ts => by
      simp only [seqOracleDTrees, OracleDTree.run_bind, OracleDTree.run]
      rw [seqOracleDTrees_run orac (fun i => ts i.succ)]
      funext i
      cases i using Fin.cases <;> rfl

/-- `AllLeaves` for `seqOracleDTrees`. -/
theorem seqOracleDTrees_allLeaves :
    ∀ {m : Nat} (ts : Fin m → OracleDTree Nat) (B : Nat),
      (∀ j : Fin m, (ts j).AllLeaves (fun v => bitLen v ≤ B)) →
      (seqOracleDTrees ts).AllLeaves (fun vs => maxBitLen vs ≤ B)
  | 0, _, _, _ => by simp [seqOracleDTrees, OracleDTree.AllLeaves, maxBitLen]
  | _ + 1, ts, B, h => by
      refine OracleDTree.allLeaves_bind (fun v hv => ?_) (h 0)
      refine OracleDTree.allLeaves_bind (fun vs hvs => ?_)
        (seqOracleDTrees_allLeaves (fun i => ts i.succ) B (fun i => h i.succ))
      exact maxBitLen_le (fun j => by
        cases j using Fin.cases with
        | zero => exact hv
        | succ i => exact Nat.le_trans (bitLen_le_maxBitLen vs i) hvs)

/-- `DepthLe` for `seqOracleDTrees` sums the individual depth budgets. -/
theorem seqOracleDTrees_depthLe :
    ∀ {m : Nat} (ts : Fin m → OracleDTree Nat) (ds : Fin m → Nat),
      (∀ j : Fin m, (ts j).DepthLe (ds j)) →
      (seqOracleDTrees ts).DepthLe (sumFin ds)
  | 0, _, _, _ => trivial
  | _ + 1, ts, ds, h => by
      simp only [seqOracleDTrees, sumFin]
      refine OracleDTree.depthLe_bind (P := fun _ => True)
        (fun v _ => ?_) (OracleDTree.allLeaves_true (ts 0)) (h 0)
      have htail := seqOracleDTrees_depthLe (fun i => ts i.succ) (fun i => ds i.succ)
        (fun i => h i.succ)
      have h0 : sumFin (fun i => ds i.succ) + 0 = sumFin (fun i => ds i.succ) := Nat.add_zero _
      rw [← h0]
      exact OracleDTree.depthLe_bind (P := fun _ => True)
        (fun _ _ => OracleDTree.depthLe_leaf 0 _)
        (OracleDTree.allLeaves_true _) htail

/-- Compile limited recursion on notation (`lrn`) into an `OracleDTree Nat`. -/
def compileRelLRNTree (baseTree : OracleDTree Nat)
    (step0Tree step1Tree : Nat → Nat → OracleDTree Nat)
    (boundTree : Nat → OracleDTree Nat) : Nat → OracleDTree Nat
  | 0 => baseTree
  | m + 1 =>
      let cur := m + 1
      (compileRelLRNTree baseTree step0Tree step1Tree boundTree (cur / 2)).bind fun prev =>
        (if cur % 2 = 0 then step0Tree cur prev else step1Tree cur prev).bind fun sv =>
          (boundTree cur).bind fun bv => .leaf (Nat.min sv bv)
termination_by x => x
decreasing_by omega

/-- Compile any relativized `PV₁(α)` function `f : RelPV1Func k` at fixed input vector `xs` into
an exact `OracleDTree Nat`. -/
def compileRelPV1Tree : ∀ {k : Nat}, RelPV1Func k → (Fin k → Nat) → OracleDTree Nat
  | _, .zero _, _ => .leaf 0
  | _, .proj i, xs => .leaf (xs i)
  | _, .s0, xs => .leaf (2 * xs 0)
  | _, .s1, xs => .leaf (2 * xs 0 + 1)
  | _, .half, xs => .leaf (xs 0 / 2)
  | _, .smash, xs => .leaf (smash (xs 0) (xs 1))
  | _, .cond, xs => .leaf (if xs 0 = 0 then xs 2 else xs 1)
  | _, .eqB, xs => .leaf (if xs 0 = xs 1 then 1 else 0)
  | _, .leB, xs => .leaf (if xs 0 ≤ xs 1 then 1 else 0)
  | _, .oracle, xs => .query (xs 1) (fun ans => .leaf (Nat.min ans (xs 0)))
  | _, .comp g hs, xs =>
      (seqOracleDTrees (fun j => compileRelPV1Tree (hs j) xs)).bind (compileRelPV1Tree g)
  | _, .lrn base step0 step1 bound, xs =>
      let rest := tailEnv xs
      compileRelLRNTree
        (compileRelPV1Tree base rest)
        (fun cur prev => compileRelPV1Tree step0 (consEnv cur (consEnv prev rest)))
        (fun cur prev => compileRelPV1Tree step1 (consEnv cur (consEnv prev rest)))
        (fun cur => compileRelPV1Tree bound (consEnv cur rest))
        (xs 0)

/-- Exact semantic agreement: running `compileRelPV1Tree f xs` on any oracle `α` equals
`evalRelPV1 α f xs`. -/
theorem compileRelPV1Tree_run (α : Oracle) :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat),
      (compileRelPV1Tree f xs).run α = evalRelPV1 α f xs
  | _, .zero _, _ | _, .proj _, _ | _, .s0, _ | _, .s1, _ | _, .half, _
  | _, .smash, _ | _, .cond, _ | _, .eqB, _ | _, .leB, _ | _, .oracle, _ => rfl
  | _, .comp g hs, xs => by
      simp only [compileRelPV1Tree, OracleDTree.run_bind, seqOracleDTrees_run, evalRelPV1_comp]
      rw [compileRelPV1Tree_run α g]
      congr 1; funext j; exact compileRelPV1Tree_run α (hs j) xs
  | _, .lrn base step0 step1 bound, xs => by
      rw [compileRelPV1Tree, evalRelPV1_lrn]
      let rest := tailEnv xs
      have hgen : ∀ cur : Nat,
          (compileRelLRNTree
            (compileRelPV1Tree base rest)
            (fun c p => compileRelPV1Tree step0 (consEnv c (consEnv p rest)))
            (fun c p => compileRelPV1Tree step1 (consEnv c (consEnv p rest)))
            (fun c => compileRelPV1Tree bound (consEnv c rest)) cur).run α =
          evalLRN (evalRelPV1 α base rest)
            (fun c p => evalRelPV1 α step0 (consEnv c (consEnv p rest)))
            (fun c p => evalRelPV1 α step1 (consEnv c (consEnv p rest)))
            (fun c => evalRelPV1 α bound (consEnv c rest)) cur := by
        intro cur
        induction cur using Nat.strongRecOn with
        | ind cur ih =>
            cases cur with
            | zero =>
                rw [compileRelLRNTree, evalLRN]
                exact compileRelPV1Tree_run α base rest
            | succ m =>
                rw [compileRelLRNTree, evalLRN]
                simp only [OracleDTree.run_bind, OracleDTree.run]
                rw [ih ((m + 1) / 2) (by omega), compileRelPV1Tree_run α bound]
                split_ifs with hmod
                · rw [compileRelPV1Tree_run α step0]
                · rw [compileRelPV1Tree_run α step1]
      exact hgen (xs 0)

private theorem sumFin_le_sumPolyFin :
    ∀ {m : Nat} (ps : Fin m → PolyBound) (M : Nat),
      sumFin (fun j => (ps j).eval M) ≤ (sumPolyFin ps).eval M
  | 0, _, _ => Nat.zero_le _
  | _ + 1, ps, M => by
      simp only [sumFin, sumPolyFin]
      have ih := sumFin_le_sumPolyFin (fun j => ps j.succ) M
      exact Nat.le_trans (Nat.add_le_add_left ih _) (PolyBound.le_eval_add _ _ M)

private theorem relLRN_depth_helper (Dbase Dstep Dbd : Nat) (x : Nat) :
    ∀ (baseTree : OracleDTree Nat)
      (step0Tree step1Tree : Nat → Nat → OracleDTree Nat)
      (boundTree : Nat → OracleDTree Nat) (B : Nat),
      baseTree.AllLeaves (fun v => bitLen v ≤ B) →
      baseTree.DepthLe Dbase →
      (∀ c p, bitLen c ≤ bitLen x → bitLen p ≤ B →
        (step0Tree c p).DepthLe Dstep ∧ (step1Tree c p).DepthLe Dstep) →
      (∀ c, bitLen c ≤ bitLen x →
        (boundTree c).AllLeaves (fun v => bitLen v ≤ B) ∧ (boundTree c).DepthLe Dbd) →
      (compileRelLRNTree baseTree step0Tree step1Tree boundTree x).AllLeaves (fun v => bitLen v ≤ B) ∧
      (compileRelLRNTree baseTree step0Tree step1Tree boundTree x).DepthLe
        (Dbase + bitLen x * (Dstep + Dbd)) := by
  intro baseTree step0Tree step1Tree boundTree B hBaseL hBaseD hStepD hBd
  induction x using Nat.strongRecOn with
  | ind cur ih =>
      cases cur with
      | zero =>
          simp only [compileRelLRNTree, bitLen_zero, Nat.zero_mul, Nat.add_zero]
          exact ⟨hBaseL, hBaseD⟩
      | succ m =>
          have hbl : bitLen (m + 1) = bitLen ((m + 1) / 2) + 1 :=
            bitLen_pos (Nat.succ_ne_zero m)
          have hprev := ih ((m + 1) / 2) (by omega)
            (fun c p hc hp => hStepD c p (by omega) hp)
            (fun c hc => hBd c (by omega))
          have hbdCur := hBd (m + 1) (Nat.le_refl _)
          rw [compileRelLRNTree]
          constructor
          · refine OracleDTree.allLeaves_bind (fun prev _ => ?_) hprev.1
            refine OracleDTree.allLeaves_bind (fun sv _ => ?_) (OracleDTree.allLeaves_true _)
            refine OracleDTree.allLeaves_bind (fun bv hbv => ?_) hbdCur.1
            exact Nat.le_trans (bitLen_min_le_right sv bv) hbv
          · have hdepthSum :
                (Dbase + bitLen ((m + 1) / 2) * (Dstep + Dbd)) + (Dstep + (Dbd + 0)) =
                Dbase + bitLen (m + 1) * (Dstep + Dbd) := by
              rw [hbl, Nat.add_mul, Nat.one_mul, Nat.add_zero]; omega
            rw [← hdepthSum]
            refine OracleDTree.depthLe_bind (fun prev hprevB => ?_) hprev.1 hprev.2
            have hstD : (if (m + 1) % 2 = 0 then step0Tree (m + 1) prev
                else step1Tree (m + 1) prev).DepthLe Dstep := by
              have ⟨h0, h1⟩ := hStepD (m + 1) prev (Nat.le_refl _) hprevB
              split_ifs <;> assumption
            refine OracleDTree.depthLe_bind (fun sv _ => ?_) (OracleDTree.allLeaves_true _) hstD
            exact OracleDTree.depthLe_bind (fun _ _ => OracleDTree.depthLe_leaf 0 _) hbdCur.1 hbdCur.2

/-- Polynomial leaf bit-length and query-depth specification for `compileRelPV1Tree`:
every path makes at most `(relQueryPoly f).eval (maxBitLen xs)` queries and produces a leaf of
bit-length at most `(relLenPoly f).eval (maxBitLen xs)`. -/
theorem compileRelPV1Tree_spec :
    ∀ {k : Nat} (f : RelPV1Func k) (xs : Fin k → Nat),
      (compileRelPV1Tree f xs).AllLeaves (fun v => bitLen v ≤ (relLenPoly f).eval (maxBitLen xs)) ∧
      (compileRelPV1Tree f xs).DepthLe ((relQueryPoly f).eval (maxBitLen xs))
  | _, .zero _, xs =>
      ⟨by simp [compileRelPV1Tree, OracleDTree.AllLeaves, relLenPoly, bitLen_zero], trivial⟩
  | _, .proj i, xs =>
      ⟨by
        simp only [compileRelPV1Tree, OracleDTree.AllLeaves, relLenPoly, PolyBound.eval_id]
        exact Nat.le_trans (bitLen_le_maxBitLen xs i) (Nat.le_succ _), trivial⟩
  | _, .s0, xs =>
      ⟨by
        simp only [compileRelPV1Tree, OracleDTree.AllLeaves, relLenPoly, PolyBound.eval_id]
        exact Nat.le_trans (bitLen_s0_le _) (Nat.add_le_add_right (bitLen_le_maxBitLen xs 0) 1),
       trivial⟩
  | _, .s1, xs =>
      ⟨by
        simp only [compileRelPV1Tree, OracleDTree.AllLeaves, relLenPoly, PolyBound.eval_id]
        have h1 := relPV1_poly_bitLen (fun _ => 0) .s1 xs
        simpa [evalRelPV1_s1, relLenPoly, PolyBound.eval_id] using h1, trivial⟩
  | _, .half, xs =>
      ⟨by
        simp only [compileRelPV1Tree, OracleDTree.AllLeaves, relLenPoly, PolyBound.eval_id,
          bitLen_div_two]
        have := bitLen_le_maxBitLen xs 0; omega, trivial⟩
  | _, .smash, xs =>
      ⟨by
        have h1 := relPV1_poly_bitLen (fun _ => 0) .smash xs
        simpa [compileRelPV1Tree, OracleDTree.AllLeaves, evalRelPV1_smash] using h1, trivial⟩
  | _, .cond, xs =>
      ⟨by
        have h1 := relPV1_poly_bitLen (fun _ => 0) .cond xs
        simpa [compileRelPV1Tree, OracleDTree.AllLeaves, evalRelPV1_cond] using h1, trivial⟩
  | _, .eqB, xs =>
      ⟨by
        have h1 := relPV1_poly_bitLen (fun _ => 0) .eqB xs
        simpa [compileRelPV1Tree, OracleDTree.AllLeaves, evalRelPV1_eqB] using h1, trivial⟩
  | _, .leB, xs =>
      ⟨by
        have h1 := relPV1_poly_bitLen (fun _ => 0) .leB xs
        simpa [compileRelPV1Tree, OracleDTree.AllLeaves, evalRelPV1_leB] using h1, trivial⟩
  | _, .oracle, xs => by
      constructor
      · intro ans
        simp only [OracleDTree.AllLeaves, relLenPoly, PolyBound.eval_id]
        exact Nat.le_trans (bitLen_min_le_right ans (xs 0))
          (Nat.le_trans (bitLen_le_maxBitLen xs 0) (Nat.le_succ _))
      · simp only [compileRelPV1Tree, relQueryPoly, PolyBound.eval_const]
        intro _; trivial
  | _, .comp g hs, xs => by
      let M := maxBitLen xs
      let B := (maxPolyFin (fun j => relLenPoly (hs j))).eval M
      have hseqL : (seqOracleDTrees (fun j => compileRelPV1Tree (hs j) xs)).AllLeaves
          (fun vs => maxBitLen vs ≤ B) := by
        apply seqOracleDTrees_allLeaves
        intro j
        exact OracleDTree.allLeaves_mono
          (fun v hv => Nat.le_trans hv (le_eval_maxPolyFin (fun r => relLenPoly (hs r)) j M))
          (compileRelPV1Tree_spec (hs j) xs).1
      have hseqD : (seqOracleDTrees (fun j => compileRelPV1Tree (hs j) xs)).DepthLe
          (sumFin (fun j => (relQueryPoly (hs j)).eval M)) :=
        seqOracleDTrees_depthLe _ _ (fun j => (compileRelPV1Tree_spec (hs j) xs).2)
      constructor
      · refine OracleDTree.allLeaves_bind (fun vs hvs => ?_) hseqL
        exact OracleDTree.allLeaves_mono (fun v hv => by
          calc bitLen v ≤ (relLenPoly g).eval (maxBitLen vs) := hv
            _ ≤ (relLenPoly g).eval B := (relLenPoly g).eval_mono hvs
            _ ≤ ((relLenPoly g).comp (maxPolyFin (fun j => relLenPoly (hs j)))).eval M :=
                PolyBound.le_eval_comp _ _ M)
          (compileRelPV1Tree_spec g vs).1
      · have htot :
            sumFin (fun j => (relQueryPoly (hs j)).eval M) + (relQueryPoly g).eval B ≤
              (relQueryPoly (.comp g hs)).eval M := by
          simp only [relQueryPoly]
          have h1 := sumFin_le_sumPolyFin (fun j => relQueryPoly (hs j)) M
          have h2 := PolyBound.le_eval_comp (relQueryPoly g)
            (maxPolyFin (fun j => relLenPoly (hs j))) M
          exact Nat.le_trans (Nat.add_le_add h1 h2) (PolyBound.le_eval_add _ _ M)
        refine OracleDTree.depthLe_mono htot ?_
        refine OracleDTree.depthLe_bind (fun vs hvs => ?_) hseqL hseqD
        exact OracleDTree.depthLe_mono ((relQueryPoly g).eval_mono hvs)
          (compileRelPV1Tree_spec g vs).2
  | _, .lrn base step0 step1 bound, xs => by
      let M := maxBitLen xs
      let rest := tailEnv xs
      have hrest : maxBitLen rest ≤ M := maxBitLen_tailEnv_le xs
      let B := ((relLenPoly base).max (relLenPoly bound)).eval M
      let prevLen := PolyBound.id.max ((relLenPoly base).max (relLenPoly bound))
      let perBit := (((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).add
        (relQueryPoly bound)
      have hBaseSpec := compileRelPV1Tree_spec base rest
      have hBaseL : (compileRelPV1Tree base rest).AllLeaves (fun v => bitLen v ≤ B) :=
        OracleDTree.allLeaves_mono (fun v hv =>
          Nat.le_trans hv (Nat.le_trans ((relLenPoly base).eval_mono hrest)
            (PolyBound.le_eval_max_left _ _ M))) hBaseSpec.1
      have hBaseD : (compileRelPV1Tree base rest).DepthLe ((relQueryPoly base).eval M) :=
        OracleDTree.depthLe_mono ((relQueryPoly base).eval_mono hrest) hBaseSpec.2
      have hStepD : ∀ c p, bitLen c ≤ bitLen (xs 0) → bitLen p ≤ B →
          (compileRelPV1Tree step0 (consEnv c (consEnv p rest))).DepthLe
            ((((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).eval M) ∧
          (compileRelPV1Tree step1 (consEnv c (consEnv p rest))).DepthLe
            ((((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).eval M) := by
        intro c p hc hp
        have hMcp : maxBitLen (consEnv c (consEnv p rest)) ≤ prevLen.eval M := by
          apply maxBitLen_le; intro i
          cases i using Fin.cases with
          | zero =>
              have h1 : bitLen c ≤ M := Nat.le_trans hc (bitLen_le_maxBitLen xs 0)
              have h2 : M ≤ PolyBound.id.eval M := by simp [PolyBound.eval_id]
              exact Nat.le_trans h1 (Nat.le_trans h2 (PolyBound.le_eval_max_left _ _ M))
          | succ j =>
              cases j using Fin.cases with
              | zero => exact Nat.le_trans hp (PolyBound.le_eval_max_right _ _ M)
              | succ r =>
                  have h1 : bitLen (rest r) ≤ M := Nat.le_trans (bitLen_le_maxBitLen rest r) hrest
                  have h2 : M ≤ PolyBound.id.eval M := by simp [PolyBound.eval_id]
                  exact Nat.le_trans h1 (Nat.le_trans h2 (PolyBound.le_eval_max_left _ _ M))
        constructor
        · refine OracleDTree.depthLe_mono ?_ (compileRelPV1Tree_spec step0 _).2
          calc (relQueryPoly step0).eval (maxBitLen (consEnv c (consEnv p rest)))
              ≤ (relQueryPoly step0).eval (prevLen.eval M) := (relQueryPoly step0).eval_mono hMcp
            _ ≤ ((relQueryPoly step0).max (relQueryPoly step1)).eval (prevLen.eval M) :=
                PolyBound.le_eval_max_left _ _ _
            _ ≤ (((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).eval M :=
                PolyBound.le_eval_comp _ _ M
        · refine OracleDTree.depthLe_mono ?_ (compileRelPV1Tree_spec step1 _).2
          calc (relQueryPoly step1).eval (maxBitLen (consEnv c (consEnv p rest)))
              ≤ (relQueryPoly step1).eval (prevLen.eval M) := (relQueryPoly step1).eval_mono hMcp
            _ ≤ ((relQueryPoly step0).max (relQueryPoly step1)).eval (prevLen.eval M) :=
                PolyBound.le_eval_max_right _ _ _
            _ ≤ (((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).eval M :=
                PolyBound.le_eval_comp _ _ M
      have hBd : ∀ c, bitLen c ≤ bitLen (xs 0) →
          (compileRelPV1Tree bound (consEnv c rest)).AllLeaves (fun v => bitLen v ≤ B) ∧
          (compileRelPV1Tree bound (consEnv c rest)).DepthLe ((relQueryPoly bound).eval M) := by
        intro c hc
        have hMc : maxBitLen (consEnv c rest) ≤ M := by
          apply maxBitLen_le; intro i
          cases i using Fin.cases with
          | zero => exact Nat.le_trans hc (bitLen_le_maxBitLen xs 0)
          | succ r => exact Nat.le_trans (bitLen_le_maxBitLen rest r) hrest
        have hsp := compileRelPV1Tree_spec bound (consEnv c rest)
        exact ⟨OracleDTree.allLeaves_mono (fun v hv =>
          Nat.le_trans hv (Nat.le_trans ((relLenPoly bound).eval_mono hMc)
            (PolyBound.le_eval_max_right _ _ M))) hsp.1,
          OracleDTree.depthLe_mono ((relQueryPoly bound).eval_mono hMc) hsp.2⟩
      have hres := relLRN_depth_helper _ _ _ (xs 0) _ _ _ _ B hBaseL hBaseD hStepD hBd
      refine ⟨hres.1, OracleDTree.depthLe_mono ?_ hres.2⟩
      have hxs0 : bitLen (xs 0) ≤ PolyBound.id.eval M := by
        have h1 := bitLen_le_maxBitLen xs 0
        simp only [PolyBound.eval_id]; omega
      have hper : (((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).eval M +
          (relQueryPoly bound).eval M ≤ perBit.eval M :=
        PolyBound.le_eval_add _ _ M
      have hmul : bitLen (xs 0) *
          ((((relQueryPoly step0).max (relQueryPoly step1)).comp prevLen).eval M +
            (relQueryPoly bound).eval M) ≤ (PolyBound.id.mul perBit).eval M := by
        rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hxs0 hper
      exact Nat.le_trans (Nat.add_le_add_left hmul _) (PolyBound.le_eval_add _ _ M)

/-! ### Section 2B: Exact Base-`M` Table Bijection & Partial-Assignment Extension Counting -/

/-- Additive split of `countFin` over `Fin (a + b)`. -/
theorem countFin_add :
    ∀ (a b : Nat) (q : Fin (a + b) → Bool),
      countFin q =
        countFin (fun i : Fin a => q ⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩) +
        countFin (fun j : Fin b => q ⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩)
  | 0, b, q => by
      simp only [countFin, Nat.zero_add]
      have hgen : ∀ {m₁ m₂ : Nat} (heq : m₁ = m₂) (f : Fin m₁ → Bool),
          countFin f = countFin (fun i : Fin m₂ => f ⟨i.val, heq ▸ i.isLt⟩) := by
        intro _ _ heq _; subst heq; rfl
      exact hgen (Nat.zero_add b) q
  | a + 1, b, q => by
      have hshift : a + 1 + b = (a + b) + 1 := by omega
      let q' : Fin ((a + b) + 1) → Bool := fun i => q ⟨i.val, by omega⟩
      have hq : countFin q = countFin q' := by
        have hgen : ∀ {m₁ m₂ : Nat} (heq : m₁ = m₂) (f : Fin m₁ → Bool),
            countFin f = countFin (fun i : Fin m₂ => f ⟨i.val, heq ▸ i.isLt⟩) := by
          intro m₁ m₂ heq f; subst heq; rfl
        exact hgen hshift q
      rw [hq]
      simp only [countFin, q']
      have ih := countFin_add a b (fun i : Fin (a + b) => q ⟨i.val + 1, by omega⟩)
      have h2 : countFin (fun i : Fin (a + b) => q ⟨i.succ.val, by omega⟩) =
          countFin (fun i : Fin (a + b) => q ⟨i.val + 1, by omega⟩) :=
        countFin_eq_of_ext (fun _ => rfl)
      rw [h2, ih]
      have hleft :
          countFin (fun i : Fin a =>
            q ⟨(⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right a b)⟩ : Fin (a + b)).val + 1,
               by omega⟩) =
          countFin (fun i : Fin a => q ⟨i.succ.val, by omega⟩) :=
        countFin_eq_of_ext (fun _ => rfl)
      have hright :
          countFin (fun j : Fin b =>
            q ⟨(⟨a + j.val, Nat.add_lt_add_left j.isLt a⟩ : Fin (a + b)).val + 1, by omega⟩) =
          countFin (fun j : Fin b => q ⟨a + 1 + j.val, by omega⟩) :=
        countFin_eq_of_ext (fun j => by
          congr 1; exact Fin.ext (by change a + j.val + 1 = a + 1 + j.val; omega))
      rw [hleft, hright]
      exact (Nat.add_assoc _ _ _).symm

/-- Multiplicative split of `countFin` over `Fin (a * b)`. -/
theorem countFin_mul :
    ∀ (a b : Nat) (q : Fin (a * b) → Bool),
      countFin q =
        sumFin (fun i : Fin a =>
          countFin (fun j : Fin b =>
            q ⟨i.val * b + j.val, by
              have h1 : (i.val + 1) * b ≤ a * b := Nat.mul_le_mul_right b i.isLt
              rw [Nat.add_mul, Nat.one_mul] at h1; omega⟩))
  | 0, b, q => by
      have h0 : 0 * b = 0 := Nat.zero_mul b
      have hgen : ∀ {m : Nat} (hm : m = 0) (f : Fin m → Bool), countFin f = 0 := by
        intro m hm f; subst hm; rfl
      rw [hgen h0 q]; rfl
  | a + 1, b, q => by
      have heq : (a + 1) * b = b + a * b := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
      have hcast : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (f : Fin m₁ → Bool),
          countFin f = countFin (fun i : Fin m₂ => f ⟨i.val, h ▸ i.isLt⟩) := by
        intro m₁ m₂ h f; subst h; rfl
      rw [hcast heq q, countFin_add b (a * b)]
      simp only [sumFin]
      have ih := countFin_mul a b (fun k : Fin (a * b) => q ⟨b + k.val, by omega⟩)
      rw [ih]
      congr 1
      · exact countFin_eq_of_ext (fun j => by congr 1; apply Fin.ext; simp)
      · exact sumFin_eq_of_ext (fun i => countFin_eq_of_ext (fun j => by
          congr 1; apply Fin.ext
          change b + (i.val * b + j.val) = (i.val + 1) * b + j.val
          rw [Nat.add_mul, Nat.one_mul]; omega))

/-- Decode an index `ω : Fin (M ^ D)` in base `M` into a total function `Fin D → Fin M`. -/
def decodeTable : ∀ {D M : Nat}, (hM : 0 < M) → Fin (M ^ D) → (Fin D → Fin M)
  | 0, _, _, _ => Fin.elim0
  | D + 1, M, hM, ω =>
      let powPos : 0 < M ^ D := Nat.pow_pos hM
      let head : Fin M := ⟨ω.val / M ^ D, by
        have hlt : ω.val < M ^ D * M := by simpa [Nat.pow_succ] using ω.isLt
        exact (Nat.div_lt_iff_lt_mul powPos).mpr (by rw [Nat.mul_comm]; exact hlt)⟩
      let tail : Fin (M ^ D) := ⟨ω.val % M ^ D, Nat.mod_lt ω.val powPos⟩
      Fin.cases head (decodeTable hM tail)

/-- Recursive exact count of total tables `f : Fin D → Fin M` satisfying predicate `P`. -/
def countTable : ∀ {D M : Nat}, ((Fin D → Fin M) → Bool) → Nat
  | 0, _, P => if P Fin.elim0 then 1 else 0
  | _ + 1, M, P =>
      sumFin (fun y : Fin M => countTable (fun f => P (Fin.cases y f)))

/-- Exact equivalence between uniform counting on `Fin (M ^ D)` via `decodeTable` and `countTable`. -/
theorem countFin_decodeTable :
    ∀ {D M : Nat} (hM : 0 < M) (P : (Fin D → Fin M) → Bool),
      countFin (fun ω : Fin (M ^ D) => P (decodeTable hM ω)) = countTable P
  | 0, M, hM, P => by
      simp only [Nat.pow_zero, countFin, countTable, Nat.add_zero]
      rfl
  | D + 1, M, hM, P => by
      have heq : M ^ (D + 1) = M * M ^ D := by rw [Nat.pow_succ, Nat.mul_comm]
      have hcast : ∀ {m₁ m₂ : Nat} (h : m₁ = m₂) (f : Fin m₁ → Bool),
          countFin f = countFin (fun i : Fin m₂ => f ⟨i.val, h ▸ i.isLt⟩) := by
        intro m₁ m₂ h f; subst h; rfl
      rw [hcast heq, countFin_mul M (M ^ D)]
      simp only [countTable]
      apply sumFin_eq_of_ext; intro y
      rw [← countFin_decodeTable hM (fun f => P (Fin.cases y f))]
      apply countFin_eq_of_ext; intro j
      congr 1
      dsimp only [decodeTable]
      have hpowPos : 0 < M ^ D := Nat.pow_pos hM
      have hdiv : (y.val * M ^ D + j.val) / M ^ D = y.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hpowPos, Nat.div_eq_of_lt j.isLt, Nat.add_zero]
      have hmod : (y.val * M ^ D + j.val) % M ^ D = j.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      have hhead : (⟨(y.val * M ^ D + j.val) / M ^ D, by
          have h1 : (y.val + 1) * M ^ D ≤ M * M ^ D := Nat.mul_le_mul_right _ y.isLt
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hlt : y.val * M ^ D + j.val < M * M ^ D := Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) h1
          exact (Nat.div_lt_iff_lt_mul hpowPos).mpr hlt⟩ : Fin M) = y :=
        Fin.ext hdiv
      have htail : (⟨(y.val * M ^ D + j.val) % M ^ D, Nat.mod_lt _ hpowPos⟩ : Fin (M ^ D)) = j :=
        Fin.ext hmod
      rw [hhead, htail]

/-- Convert a finite function `f : Fin D → Fin M` into a total `Oracle` (`0` outside `D`). -/
def tableOracle (D M : Nat) (f : Fin D → Fin M) : Oracle :=
  fun q => if h : q < D then (f ⟨q, h⟩).val else 0

/-- A partial table fixing a subset of coordinates `Fin D` to values in `Fin M`. -/
abbrev PartialTable (D M : Nat) : Type := Fin D → Option (Fin M)

/-- The empty partial table (all coordinates unset). -/
def emptyPartial (D M : Nat) : PartialTable D M := fun _ => none

/-- Update coordinate `x` of partial table `σ` to `some y`. -/
def updatePartial {D M : Nat} (σ : PartialTable D M) (x : Fin D) (y : Fin M) :
    PartialTable D M :=
  fun i => if i = x then some y else σ i

/-- Boolean test checking whether total table `f` agrees with partial table `σ` on all set points. -/
def agreesPartial : ∀ {D M : Nat}, PartialTable D M → (Fin D → Fin M) → Bool
  | 0, _, _, _ => true
  | _ + 1, _, σ, f =>
      (match σ 0 with | none => true | some y => decide (f 0 = y)) &&
      agreesPartial (fun i => σ i.succ) (fun i => f i.succ)

/-- `agreesPartial σ f = true` iff `∀ i y, σ i = some y → f i = y`. -/
theorem agreesPartial_iff :
    ∀ {D M : Nat} (σ : PartialTable D M) (f : Fin D → Fin M),
      agreesPartial σ f = true ↔ ∀ i y, σ i = some y → f i = y
  | 0, _, _, _ => ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | _ + 1, _, σ, f => by
      simp only [agreesPartial, Bool.and_eq_true, agreesPartial_iff]
      constructor
      · rintro ⟨h0, hrest⟩ i y hi
        cases i using Fin.cases with
        | zero =>
            rw [hi] at h0; exact decide_eq_true_eq.mp h0
        | succ j => exact hrest j y hi
      · intro hall
        constructor
        · cases h0 : σ 0 with
          | none => rfl
          | some y => exact decide_eq_true (hall 0 y h0)
        · exact fun j y hj => hall j.succ y hj

/-- Number of unset (`none`) coordinates in partial table `σ`. -/
def unsetCount : ∀ {D M : Nat}, PartialTable D M → Nat
  | 0, _, _ => 0
  | _ + 1, _, σ => (match σ 0 with | none => 1 | some _ => 0) + unsetCount (fun i => σ i.succ)

/-- Number of set (`some`) coordinates in partial table `σ`. -/
def setCount : ∀ {D M : Nat}, PartialTable D M → Nat
  | 0, _, _ => 0
  | _ + 1, _, σ => (match σ 0 with | none => 0 | some _ => 1) + setCount (fun i => σ i.succ)

/-- Exact partition identity `setCount σ + unsetCount σ = D`. -/
theorem setCount_add_unsetCount :
    ∀ {D M : Nat} (σ : PartialTable D M), setCount σ + unsetCount σ = D
  | 0, _, _ => rfl
  | _ + 1, _, σ => by
      have ih := setCount_add_unsetCount (fun i => σ i.succ)
      simp only [setCount, unsetCount]
      cases σ 0 <;> simp <;> omega

/-- Updating an unset coordinate decreases `unsetCount` by `1`. -/
theorem unsetCount_update :
    ∀ {D M : Nat} (σ : PartialTable D M) (x : Fin D) (y : Fin M),
      σ x = none → unsetCount (updatePartial σ x y) + 1 = unsetCount σ
  | 0, _, _, x, _, _ => Fin.elim0 x
  | D + 1, _, σ, x, y, hx => by
      cases x using Fin.cases with
      | zero =>
          simp only [unsetCount, updatePartial, ↓reduceIte, hx]
          have heq : (fun i : Fin D => if i.succ = (0 : Fin (D + 1)) then some y else σ i.succ) =
              (fun i : Fin D => σ i.succ) := by
            funext i; simp [Fin.succ_ne_zero]
          rw [heq]; omega
      | succ x' =>
          simp only [unsetCount, updatePartial, (Fin.succ_ne_zero x').symm, ↓reduceIte]
          have hsub : (fun i : Fin D => if i.succ = x'.succ then some y else σ i.succ) =
              updatePartial (fun i => σ i.succ) x' y := by
            funext i
            by_cases h : i = x'
            · subst h; simp [updatePartial]
            · have hne : i.succ ≠ x'.succ := fun he => h (Fin.succ_injective _ he)
              simp [updatePartial, h, hne]
          rw [hsub]
          have ih := unsetCount_update (fun i => σ i.succ) x' y hx
          omega

/-- Updating an unset coordinate increases `setCount` by `1`. -/
theorem setCount_update {D M : Nat} (σ : PartialTable D M) (x : Fin D) (y : Fin M)
    (hx : σ x = none) :
    setCount (updatePartial σ x y) = setCount σ + 1 := by
  have h1 := setCount_add_unsetCount σ
  have h2 := setCount_add_unsetCount (updatePartial σ x y)
  have h3 := unsetCount_update σ x y hx
  omega

/-- Partial injectivity: no two distinct set coordinates map to the same value in `Fin M`. -/
def PartialInj {D M : Nat} (σ : PartialTable D M) : Prop :=
  ∀ a b : Fin D, ∀ y : Fin M, σ a = some y → σ b = some y → a = b

/-- Boolean predicate testing whether `y : Fin M` already appears in the range of `σ`. -/
def inPartialRange : ∀ {D M : Nat}, PartialTable D M → Fin M → Bool
  | 0, _, _, _ => false
  | _ + 1, _, σ, y =>
      (match σ 0 with | none => false | some z => decide (z = y)) ||
      inPartialRange (fun i => σ i.succ) y

/-- `inPartialRange σ y = true` iff `∃ a, σ a = some y`. -/
theorem inPartialRange_iff :
    ∀ {D M : Nat} (σ : PartialTable D M) (y : Fin M),
      inPartialRange σ y = true ↔ ∃ a : Fin D, σ a = some y
  | 0, _, _, _ => ⟨fun h => (nomatch h), fun ⟨a, _⟩ => Fin.elim0 a⟩
  | _ + 1, _, σ, y => by
      simp only [inPartialRange, Bool.or_eq_true, inPartialRange_iff]
      constructor
      · rintro (h0 | ⟨j, hj⟩)
        · cases hs : σ 0 with
          | none => rw [hs] at h0; cases h0
          | some z =>
              rw [hs] at h0
              have hz : z = y := decide_eq_true_eq.mp h0
              exact ⟨0, by rw [hs, hz]⟩
        · exact ⟨j.succ, hj⟩
      · rintro ⟨a, ha⟩
        cases a using Fin.cases with
        | zero => left; rw [ha]; exact decide_eq_true rfl
        | succ j => right; exact ⟨j, ha⟩

/-- At most `setCount σ` values in `Fin M` lie in `inPartialRange σ`. -/
theorem countFin_inPartialRange_le :
    ∀ {D M : Nat} (σ : PartialTable D M),
      countFin (fun y : Fin M => inPartialRange σ y) ≤ setCount σ
  | 0, M, _ => by simp [inPartialRange, setCount]
  | _ + 1, M, σ => by
      have ih := countFin_inPartialRange_le (fun i => σ i.succ)
      simp only [setCount]
      cases hs : σ 0 with
      | none =>
          have heq : (fun y : Fin M => inPartialRange σ y) =
              (fun y : Fin M => inPartialRange (fun i => σ i.succ) y) := by
            funext y; simp [inPartialRange, hs]
          rw [heq]; omega
      | some z =>
          have hle : countFin (fun y : Fin M => inPartialRange σ y) ≤
              countFin (fun y : Fin M => decide (z = y)) +
              countFin (fun y : Fin M => inPartialRange (fun i => σ i.succ) y) := by
            have heq : (fun y : Fin M => inPartialRange σ y) =
                (fun y : Fin M => decide (z = y) || inPartialRange (fun i => σ i.succ) y) := by
              funext y; simp [inPartialRange, hs]
            rw [heq]; exact countFin_union_le _ _
          have h1 : countFin (fun y : Fin M => decide (z = y)) = 1 := by
            rw [← sumFin_indicator_eq_countFin]
            have hite : (fun y : Fin M => if decide (z = y) = true then 1 else 0) =
                (fun y : Fin M => if y = z then 1 else 0) := by
              funext y
              by_cases h : y = z
              · subst h; simp
              · have h' : z ≠ y := fun he => h he.symm
                simp [h, h']
            rw [hite, sumFin_ite_eq]
          dsimp only
          omega

/-- Exact count of total tables `f : Fin D → Fin M` extending `σ` and satisfying `P`. -/
def countExt (D M : Nat) (σ : PartialTable D M) (P : (Fin D → Fin M) → Bool) : Nat :=
  countTable (fun f => agreesPartial σ f && P f)

/-- Extensionality of `countExt` on tables agreeing with `σ`. -/
theorem countExt_eq_of_agrees {D M : Nat} (σ : PartialTable D M)
    {P Q : (Fin D → Fin M) → Bool}
    (h : ∀ f, agreesPartial σ f = true → P f = Q f) :
    countExt D M σ P = countExt D M σ Q := by
  have hgen : ∀ {D' : Nat} {A B : (Fin D' → Fin M) → Bool},
      (∀ f, A f = B f) → countTable A = countTable B := by
    intro D'
    induction D' with
    | zero => intro A B hAB; simp [countTable, hAB Fin.elim0]
    | succ d ih =>
        intro A B hAB
        simp only [countTable]
        exact sumFin_eq_of_ext (fun y => ih (fun f => hAB (Fin.cases y f)))
  apply hgen; intro f
  cases ha : agreesPartial σ f with
  | false => rfl
  | true => simp [h f ha]

/-- Monotonicity of `countExt`. -/
theorem countExt_mono {D M : Nat} (σ : PartialTable D M)
    {P Q : (Fin D → Fin M) → Bool}
    (h : ∀ f, agreesPartial σ f = true → P f = true → Q f = true) :
    countExt D M σ P ≤ countExt D M σ Q := by
  have hgen : ∀ {D' : Nat} {A B : (Fin D' → Fin M) → Bool},
      (∀ f, A f = true → B f = true) → countTable A ≤ countTable B := by
    intro D'
    induction D' with
    | zero =>
        intro A B hAB; simp only [countTable]
        by_cases hA : A Fin.elim0 = true
        · simp [hA, hAB Fin.elim0 hA]
        · simp [hA]
    | succ d ih =>
        intro A B hAB
        simp only [countTable]
        exact sumFin_mono (fun y => ih (fun f hf => hAB (Fin.cases y f) hf))
  apply hgen; intro f hf
  simp only [Bool.and_eq_true] at hf ⊢
  exact ⟨hf.1, h f hf.1 hf.2⟩

/-- `countExt` of identically `false` predicate is `0`. -/
theorem countExt_false (D M : Nat) (σ : PartialTable D M) :
    countExt D M σ (fun _ => false) = 0 := by
  have hgen : ∀ (D' : Nat), countTable (D := D') (M := M) (fun _ => false) = 0 := by
    intro D'
    induction D' with
    | zero => rfl
    | succ d ih => simp [countTable, ih, sumFin_const]
  have heq : (fun f : Fin D → Fin M => agreesPartial σ f && false) = (fun _ => false) := by
    funext f; simp
  unfold countExt; rw [heq]; exact hgen D

/-- Exact count of all total extensions of `σ`: `countExt D M σ (fun _ => true) = M ^ unsetCount σ`. -/
theorem countExt_true :
    ∀ (D M : Nat) (σ : PartialTable D M),
      countExt D M σ (fun _ => true) = M ^ unsetCount σ
  | 0, _, _ => rfl
  | D + 1, M, σ => by
      simp only [countExt, countTable, agreesPartial, Bool.and_true, unsetCount, Fin.cases_zero,
        Fin.cases_succ]
      cases h0 : σ 0 with
      | none =>
          simp only [Bool.true_and]
          have hstep : ∀ y : Fin M,
              countTable (fun f : Fin D → Fin M => agreesPartial (fun i => σ i.succ) f) =
                M ^ unsetCount (fun i => σ i.succ) := by
            intro y
            have := countExt_true D M (fun i => σ i.succ)
            simpa [countExt, Bool.and_true] using this
          rw [sumFin_eq_of_ext hstep, sumFin_const, Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
      | some z =>
          simp only [Nat.zero_add]
          trans (sumFin (fun y : Fin M => if y = z then M ^ unsetCount (fun i => σ i.succ) else 0))
          · apply sumFin_eq_of_ext; intro y
            by_cases hyz : y = z
            · subst hyz
              simp only [decide_true, Bool.true_and, ↓reduceIte]
              have := countExt_true D M (fun i => σ i.succ)
              simpa [countExt, Bool.and_true] using this
            · simp only [hyz, ↓reduceIte, decide_false, Bool.false_and]
              have := countExt_false D M (fun i => σ i.succ)
              simpa [countExt, Bool.and_false] using this
          · exact sumFin_ite_eq z _

/-- Splitting `countExt` over an unset coordinate `x : Fin D`. -/
theorem countExt_split :
    ∀ (D M : Nat) (σ : PartialTable D M) (x : Fin D) (P : (Fin D → Fin M) → Bool),
      σ x = none →
      countExt D M σ P = sumFin (fun y : Fin M => countExt D M (updatePartial σ x y) P)
  | 0, _, _, x, _, _ => Fin.elim0 x
  | D + 1, M, σ, x, P, hx => by
      cases x using Fin.cases with
      | zero =>
          simp only [countExt, countTable]
          apply sumFin_eq_of_ext; intro y
          have h0 : σ 0 = none := hx
          have h1 : ∀ y' : Fin M,
              countTable (fun f : Fin D → Fin M =>
                agreesPartial (updatePartial σ 0 y) (Fin.cases y' f) && P (Fin.cases y' f)) =
                if y' = y then
                  countTable (fun f : Fin D → Fin M =>
                    agreesPartial (fun i => σ i.succ) f && P (Fin.cases y f))
                else 0 := by
            intro y'
            by_cases hy : y' = y
            · subst hy
              simp only [↓reduceIte]
              have heq : (fun f : Fin D → Fin M =>
                  agreesPartial (updatePartial σ 0 y') (Fin.cases y' f) && P (Fin.cases y' f)) =
                  (fun f : Fin D → Fin M =>
                    agreesPartial (fun i => σ i.succ) f && P (Fin.cases y' f)) := by
                funext f
                have ha : agreesPartial (updatePartial σ 0 y') (Fin.cases y' f) =
                    agreesPartial (fun i => σ i.succ) f := by
                  simp only [agreesPartial, updatePartial, ↓reduceIte, Fin.cases_zero,
                    Fin.cases_succ, decide_true, Bool.true_and]
                  exact congrArg (fun τ => agreesPartial τ f)
                    (funext fun i => by simp [Fin.succ_ne_zero])
                rw [ha]
              rw [heq]
            · simp only [hy, ↓reduceIte]
              have hzero : (fun f : Fin D → Fin M =>
                  agreesPartial (updatePartial σ 0 y) (Fin.cases y' f) && P (Fin.cases y' f)) =
                  (fun _ => false) := by
                funext f
                simp [agreesPartial, updatePartial, hy]
              rw [hzero]
              simpa [countExt, Bool.and_false] using countExt_false D M (fun i => σ i.succ)
          rw [sumFin_eq_of_ext h1, sumFin_ite_eq]
          have hsame : (fun f : Fin D → Fin M =>
              agreesPartial σ (Fin.cases y f) && P (Fin.cases y f)) =
              (fun f : Fin D → Fin M =>
                agreesPartial (fun i => σ i.succ) f && P (Fin.cases y f)) := by
            funext f; simp [agreesPartial, h0]
          rw [hsame]
      | succ x' =>
          simp only [countExt, countTable]
          have hswap : ∀ (a b : Nat) (F : Fin a → Fin b → Nat),
              sumFin (fun i => sumFin (fun j => F i j)) =
              sumFin (fun j => sumFin (fun i => F i j)) := by
            intro a
            induction a with
            | zero =>
                intro b F; simp only [sumFin]
                rw [sumFin_const, Nat.mul_zero]
            | succ a ih =>
                intro b F
                simp only [sumFin, ih b (fun i j => F i.succ j), ← sumFin_add]
          rw [hswap M M]
          apply sumFin_eq_of_ext; intro y0
          have hhead : (updatePartial σ x'.succ) = fun y => updatePartial σ x'.succ y := rfl
          cases hs0 : σ 0 with
          | none =>
              have hleft : countTable (fun f : Fin D → Fin M =>
                  agreesPartial σ (Fin.cases y0 f) && P (Fin.cases y0 f)) =
                  countExt D M (fun i => σ i.succ) (fun f => P (Fin.cases y0 f)) := by
                simp [countExt, agreesPartial, hs0]
              rw [hleft, countExt_split D M (fun i => σ i.succ) x' (fun f => P (Fin.cases y0 f)) hx]
              apply sumFin_eq_of_ext; intro y
              simp only [countExt]
              congr 1; funext f
              have ha : agreesPartial (updatePartial σ x'.succ y) (Fin.cases y0 f) =
                  agreesPartial (updatePartial (fun i => σ i.succ) x' y) f := by
                simp only [agreesPartial, updatePartial, (Fin.succ_ne_zero x').symm, ↓reduceIte,
                  hs0, Bool.true_and, Fin.cases_succ]
                congr 1; funext i
                by_cases hi : i = x'
                · subst hi; simp [updatePartial]
                · have hne : i.succ ≠ x'.succ := fun he => hi (Fin.succ_injective _ he)
                  simp [updatePartial, hi, hne]
              rw [ha]
          | some z =>
              by_cases hyz : y0 = z
              · subst hyz
                have hleft : countTable (fun f : Fin D → Fin M =>
                    agreesPartial σ (Fin.cases y0 f) && P (Fin.cases y0 f)) =
                    countExt D M (fun i => σ i.succ) (fun f => P (Fin.cases y0 f)) := by
                  simp [countExt, agreesPartial, hs0]
                rw [hleft, countExt_split D M (fun i => σ i.succ) x' (fun f => P (Fin.cases y0 f)) hx]
                apply sumFin_eq_of_ext; intro y
                simp only [countExt]
                congr 1; funext f
                have ha : agreesPartial (updatePartial σ x'.succ y) (Fin.cases y0 f) =
                    agreesPartial (updatePartial (fun i => σ i.succ) x' y) f := by
                  simp only [agreesPartial, updatePartial, (Fin.succ_ne_zero x').symm, ↓reduceIte,
                    hs0, Fin.cases_zero, Fin.cases_succ, decide_true, Bool.true_and]
                  congr 1; funext i
                  by_cases hi : i = x'
                  · subst hi; simp [updatePartial]
                  · have hne : i.succ ≠ x'.succ := fun he => hi (Fin.succ_injective _ he)
                    simp [updatePartial, hi, hne]
                rw [ha]
              · have h0L : countTable (fun f : Fin D → Fin M =>
                    agreesPartial σ (Fin.cases y0 f) && P (Fin.cases y0 f)) = 0 := by
                  have hff : (fun f : Fin D → Fin M =>
                      agreesPartial σ (Fin.cases y0 f) && P (Fin.cases y0 f)) = (fun _ => false) := by
                    funext f; simp [agreesPartial, hs0, hyz]
                  rw [hff]
                  simpa [countExt, Bool.and_false] using countExt_false D M (fun i => σ i.succ)
                have h0R : ∀ y : Fin M, countTable (fun f : Fin D → Fin M =>
                    agreesPartial (updatePartial σ x'.succ y) (Fin.cases y0 f) &&
                      P (Fin.cases y0 f)) = 0 := by
                  intro y
                  have hff : (fun f : Fin D → Fin M =>
                      agreesPartial (updatePartial σ x'.succ y) (Fin.cases y0 f) &&
                        P (Fin.cases y0 f)) = (fun _ => false) := by
                    funext f
                    simp [agreesPartial, updatePartial, (Fin.succ_ne_zero x').symm, hs0, hyz]
                  rw [hff]
                  simpa [countExt, Bool.and_false] using countExt_false D M (fun i => σ i.succ)
                rw [h0L, sumFin_eq_of_ext h0R, sumFin_const, Nat.mul_zero]

/-- **Leaf Preimage Bound (`countExt_preimage_le`):**
If `σ x₀` is unset (or differs from `b`), then at most `1 / M` of extensions of `σ` satisfy
`f x₀ = b`. -/
theorem countExt_preimage_le {D M : Nat} (σ : PartialTable D M) (x₀ : Fin D) (b : Fin M)
    (hmiss : σ x₀ ≠ some b) :
    countExt D M σ (fun f => decide (f x₀ = b)) * M ≤ countExt D M σ (fun _ => true) := by
  cases hx : σ x₀ with
  | some y =>
      have hne : y ≠ b := fun h => hmiss (by rw [hx, h])
      have h0 : countExt D M σ (fun f => decide (f x₀ = b)) = 0 := by
        rw [countExt_eq_of_agrees σ (Q := fun _ => false) (fun f hf => by
          have hfx := (agreesPartial_iff σ f).mp hf x₀ y hx
          simp [hfx, hne])]
        exact countExt_false D M σ
      rw [h0, Nat.zero_mul]; exact Nat.zero_le _
  | none =>
      rw [countExt_split D M σ x₀ _ hx]
      have hterm : ∀ y : Fin M,
          countExt D M (updatePartial σ x₀ y) (fun f => decide (f x₀ = b)) =
            if y = b then M ^ unsetCount (updatePartial σ x₀ b) else 0 := by
        intro y
        by_cases hyb : y = b
        · subst hyb
          simp only [↓reduceIte]
          rw [countExt_eq_of_agrees _ (Q := fun _ => true) (fun f hf => by
            have hfx := (agreesPartial_iff _ f).mp hf x₀ y (by simp [updatePartial])
            simp [hfx])]
          exact countExt_true D M _
        · simp only [hyb, ↓reduceIte]
          rw [countExt_eq_of_agrees _ (Q := fun _ => false) (fun f hf => by
            have hfx := (agreesPartial_iff _ f).mp hf x₀ y (by simp [updatePartial])
            simp [hfx, hyb])]
          exact countExt_false D M _
      rw [sumFin_eq_of_ext hterm, sumFin_ite_eq, countExt_true,
        ← unsetCount_update σ x₀ b hx, Nat.pow_succ]

/-- **Leaf Collision Bound (`countExt_collision_le`):**
For any partially injective `σ` and distinct indices `i ≠ j`, at most `1 / M` of extensions of `σ`
satisfy `f i = f j`. -/
theorem countExt_collision_le {D M : Nat} (σ : PartialTable D M) (hinj : PartialInj σ)
    (i j : Fin D) (hne : i ≠ j) :
    countExt D M σ (fun f => decide (f i = f j)) * M ≤ countExt D M σ (fun _ => true) := by
  cases hj : σ j with
  | some yj =>
      have hmiss : σ i ≠ some yj := fun hi => hne (hinj i j yj hi hj)
      rw [countExt_eq_of_agrees σ (Q := fun f => decide (f i = yj)) (fun f hf => by
        have hfj := (agreesPartial_iff σ f).mp hf j yj hj
        rw [hfj])]
      exact countExt_preimage_le σ i yj hmiss
  | none =>
      cases hi : σ i with
      | some yi =>
          have hmiss : σ j ≠ some yi := by rw [hj]; simp
          rw [countExt_eq_of_agrees σ (Q := fun f => decide (f j = yi)) (fun f hf => by
            have hfi := (agreesPartial_iff σ f).mp hf i yi hi
            simp only [hfi, eq_comm])]
          exact countExt_preimage_le σ j yi hmiss
      | none =>
          rw [countExt_split D M σ i _ hi, sumFin_mul]
          have hle : ∀ yi : Fin M,
              countExt D M (updatePartial σ i yi) (fun f => decide (f i = f j)) * M ≤
                countExt D M (updatePartial σ i yi) (fun _ => true) := by
            intro yi
            have hmiss : updatePartial σ i yi j ≠ some yi := by
              simp [updatePartial, hne.symm, hj]
            rw [countExt_eq_of_agrees _ (Q := fun f => decide (f j = yi)) (fun f hf => by
              have hfi := (agreesPartial_iff _ f).mp hf i yi (by simp [updatePartial])
              simp only [hfi, eq_comm])]
            exact countExt_preimage_le _ j yi hmiss
          calc sumFin (fun yi =>
                  countExt D M (updatePartial σ i yi) (fun f => decide (f i = f j)) * M)
              ≤ sumFin (fun yi => countExt D M (updatePartial σ i yi) (fun _ => true)) :=
                sumFin_mono hle
            _ = countExt D M σ (fun _ => true) :=
                (countExt_split D M σ i (fun _ => true) hi).symm

/-- Boolean predicate checking whether a candidate pair `(a, b)` is a valid collision of `f`. -/
def isTableCollision (D M : Nat) (f : Fin D → Fin M) (p : Nat × Nat) : Bool :=
  if h1 : p.1 < D then
    if h2 : p.2 < D then
      decide (p.1 ≠ p.2) && decide (f ⟨p.1, h1⟩ = f ⟨p.2, h2⟩)
    else false
  else false

private theorem setCount_emptyPartial : ∀ D M : Nat, setCount (emptyPartial D M) = 0
  | 0, _ => rfl
  | d + 1, M => by simp [setCount, emptyPartial]; exact setCount_emptyPartial d M

private theorem countExt_emptyPartial (D M : Nat) (P : (Fin D → Fin M) → Bool) :
    countExt D M (emptyPartial D M) P = countTable P := by
  unfold countExt
  have hempty : ∀ f : Fin D → Fin M, agreesPartial (emptyPartial D M) f = true := fun f =>
    (agreesPartial_iff _ f).mpr (fun _ _ h => by cases h)
  have hf : (fun f : Fin D → Fin M => agreesPartial (emptyPartial D M) f && P f) = P := by
    funext f; rw [hempty f, Bool.true_and]
  rw [hf]

private theorem unsetCount_emptyPartial (D M : Nat) : unsetCount (emptyPartial D M) = D := by
  have h1 := setCount_add_unsetCount (emptyPartial D M)
  have h2 := setCount_emptyPartial D M
  omega

private def birthdayBoundNum (k d : Nat) : Nat := (k + d) * d + 1

private theorem birthdayBoundNum_step (k d : Nat) :
    k + birthdayBoundNum (k + 1) d ≤ birthdayBoundNum k (d + 1) := by
  unfold birthdayBoundNum
  have h1 : (k + (d + 1)) * (d + 1) = (k + d + 1) * d + (k + d + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_assoc]
  have h2 : (k + 1 + d) * d = (k + d + 1) * d := by congr 1; omega
  omega

private theorem oracleDTree_birthday_aux (D M : Nat) (decodePair : Nat → Nat × Nat) :
    ∀ (d : Nat) (T : OracleDTree Nat) (σ : PartialTable D M),
      T.DepthLe d → PartialInj σ →
      countExt D M σ (fun f => isTableCollision D M f (decodePair (T.run (tableOracle D M f)))) * M ≤
        birthdayBoundNum (setCount σ) d * countExt D M σ (fun _ => true)
  | d, .leaf v, σ, _, hinj => by
      let p := decodePair v
      dsimp only [OracleDTree.run]
      by_cases h1 : p.1 < D
      · by_cases h2 : p.2 < D
        · by_cases hne : p.1 ≠ p.2
          · have hfinNe : (⟨p.1, h1⟩ : Fin D) ≠ ⟨p.2, h2⟩ := fun h => hne (congrArg Fin.val h)
            have heq : (fun f : Fin D → Fin M => isTableCollision D M f p) =
                (fun f => decide (f ⟨p.1, h1⟩ = f ⟨p.2, h2⟩)) := by
              funext f; simp [isTableCollision, h1, h2, hne]
            rw [heq]
            have hleaf := countExt_collision_le σ hinj ⟨p.1, h1⟩ ⟨p.2, h2⟩ hfinNe
            have h1le : 1 ≤ birthdayBoundNum (setCount σ) d := by unfold birthdayBoundNum; omega
            calc countExt D M σ (fun f => decide (f ⟨p.1, h1⟩ = f ⟨p.2, h2⟩)) * M
                ≤ 1 * countExt D M σ (fun _ => true) := by simpa using hleaf
              _ ≤ birthdayBoundNum (setCount σ) d * countExt D M σ (fun _ => true) :=
                  Nat.mul_le_mul_right _ h1le
          · have h0 : (fun f : Fin D → Fin M => isTableCollision D M f p) = (fun _ => false) := by
              funext f; simp [isTableCollision, h1, h2, hne]
            rw [h0, countExt_false, Nat.zero_mul]; exact Nat.zero_le _
        · have h0 : (fun f : Fin D → Fin M => isTableCollision D M f p) = (fun _ => false) := by
            funext f; simp [isTableCollision, h1, h2]
          rw [h0, countExt_false, Nat.zero_mul]; exact Nat.zero_le _
      · have h0 : (fun f : Fin D → Fin M => isTableCollision D M f p) = (fun _ => false) := by
          funext f; simp [isTableCollision, h1]
        rw [h0, countExt_false, Nat.zero_mul]; exact Nat.zero_le _
  | 0, .query _ _, _, hD, _ => False.elim hD
  | d + 1, .query q k, σ, hD, hinj => by
      have hmono : birthdayBoundNum (setCount σ) d ≤ birthdayBoundNum (setCount σ) (d + 1) := by
        have hstep := birthdayBoundNum_step (setCount σ) d
        have h1 : birthdayBoundNum (setCount σ) d ≤ birthdayBoundNum (setCount σ + 1) d := by
          unfold birthdayBoundNum; exact Nat.add_le_add_right (Nat.mul_le_mul_right d (by omega)) 1
        omega
      by_cases hq : q < D
      · let x : Fin D := ⟨q, hq⟩
        cases hsx : σ x with
        | some y =>
            have heq : countExt D M σ
                (fun f => isTableCollision D M f (decodePair ((OracleDTree.query q k).run (tableOracle D M f)))) =
                countExt D M σ
                  (fun f => isTableCollision D M f (decodePair ((k y.val).run (tableOracle D M f)))) := by
              apply countExt_eq_of_agrees σ; intro f hf
              have hfx := (agreesPartial_iff σ f).mp hf x y hsx
              simp only [OracleDTree.run, tableOracle, hq, ↓reduceDIte]
              change isTableCollision D M f (decodePair ((k (f x).val).run (tableOracle D M f))) = _
              rw [hfx]
            rw [heq]
            exact Nat.le_trans
              (oracleDTree_birthday_aux D M decodePair d (k y.val) σ (hD y.val) hinj)
              (Nat.mul_le_mul_right _ hmono)
        | none =>
            rw [countExt_split D M σ x _ hsx, sumFin_mul,
              sumFin_split_bool (fun y : Fin M => inPartialRange σ y)]
            have hpow_eq : ∀ y : Fin M,
                countExt D M (updatePartial σ x y) (fun _ => true) * M =
                  countExt D M σ (fun _ => true) := by
              intro y
              rw [countExt_true, countExt_true, ← unsetCount_update σ x y hsx, Nat.pow_succ]
            -- Part 1: branches `y ∈ range(σ)` (at most `setCount σ` branches).
            have hpart1 :
                sumFin (fun y : Fin M =>
                  if inPartialRange σ y then
                    countExt D M (updatePartial σ x y)
                      (fun f => isTableCollision D M f
                        (decodePair ((OracleDTree.query q k).run (tableOracle D M f)))) * M
                  else 0) ≤
                  setCount σ * countExt D M σ (fun _ => true) := by
              calc sumFin (fun y : Fin M =>
                    if inPartialRange σ y then
                      countExt D M (updatePartial σ x y)
                        (fun f => isTableCollision D M f
                          (decodePair ((OracleDTree.query q k).run (tableOracle D M f)))) * M
                    else 0)
                  ≤ sumFin (fun y : Fin M =>
                      if inPartialRange σ y then countExt D M σ (fun _ => true) else 0) := by
                    apply sumFin_mono; intro y
                    split_ifs
                    · rw [← hpow_eq y]
                      exact Nat.mul_le_mul_right M (countExt_mono _ (fun _ _ _ => rfl))
                    · exact Nat.le_refl 0
                _ = countFin (fun y : Fin M => inPartialRange σ y) *
                      countExt D M σ (fun _ => true) := by
                    rw [← sumFin_indicator_eq_countFin, sumFin_mul]
                    apply sumFin_eq_of_ext; intro y
                    split_ifs <;> simp
                _ ≤ setCount σ * countExt D M σ (fun _ => true) :=
                    Nat.mul_le_mul_right _ (countFin_inPartialRange_le σ)
            -- Part 2: branches `y ∉ range(σ)` (partial injectivity preserved!).
            have hpart2 :
                sumFin (fun y : Fin M =>
                  if !(inPartialRange σ y) then
                    countExt D M (updatePartial σ x y)
                      (fun f => isTableCollision D M f
                        (decodePair ((OracleDTree.query q k).run (tableOracle D M f)))) * M
                  else 0) ≤
                  birthdayBoundNum (setCount σ + 1) d * countExt D M σ (fun _ => true) := by
              calc sumFin (fun y : Fin M =>
                    if !(inPartialRange σ y) then
                      countExt D M (updatePartial σ x y)
                        (fun f => isTableCollision D M f
                          (decodePair ((OracleDTree.query q k).run (tableOracle D M f)))) * M
                    else 0)
                  ≤ sumFin (fun y : Fin M =>
                      birthdayBoundNum (setCount σ + 1) d *
                        countExt D M (updatePartial σ x y) (fun _ => true)) := by
                    apply sumFin_mono; intro y
                    by_cases hy : inPartialRange σ y = true
                    · simp [hy]
                    · have hyf : inPartialRange σ y = false := Bool.eq_false_iff.mpr hy
                      simp only [hyf, Bool.not_false, ↓reduceIte]
                      have hinj' : PartialInj (updatePartial σ x y) := by
                        intro a b z ha hb
                        by_cases hax : a = x <;> by_cases hbx : b = x
                        · rw [hax, hbx]
                        · subst hax
                          simp only [updatePartial, ↓reduceIte, hbx] at ha hb
                          have hzy : y = z := Option.some.inj ha
                          subst hzy
                          exact False.elim (hy ((inPartialRange_iff σ y).mpr ⟨b, hb⟩))
                        · subst hbx
                          simp only [updatePartial, ↓reduceIte, hax] at ha hb
                          have hzy : y = z := Option.some.inj hb
                          subst hzy
                          exact False.elim (hy ((inPartialRange_iff σ y).mpr ⟨a, ha⟩))
                        · simp only [updatePartial, hax, hbx, ↓reduceIte] at ha hb
                          exact hinj a b z ha hb
                      have hstepEq :
                          countExt D M (updatePartial σ x y)
                            (fun f => isTableCollision D M f
                              (decodePair ((OracleDTree.query q k).run (tableOracle D M f)))) =
                          countExt D M (updatePartial σ x y)
                            (fun f => isTableCollision D M f
                              (decodePair ((k y.val).run (tableOracle D M f)))) := by
                        apply countExt_eq_of_agrees; intro f hf
                        have hfx := (agreesPartial_iff _ f).mp hf x y (by simp [updatePartial])
                        simp only [OracleDTree.run, tableOracle, hq, ↓reduceDIte]
                        change isTableCollision D M f
                          (decodePair ((k (f x).val).run (tableOracle D M f))) = _
                        rw [hfx]
                      rw [hstepEq]
                      have hih := oracleDTree_birthday_aux D M decodePair d (k y.val)
                        (updatePartial σ x y) (hD y.val) hinj'
                      rwa [setCount_update σ x y hsx] at hih
                _ = birthdayBoundNum (setCount σ + 1) d *
                      sumFin (fun y : Fin M => countExt D M (updatePartial σ x y) (fun _ => true)) :=
                    (mul_sumFin _ _).symm
                _ = birthdayBoundNum (setCount σ + 1) d * countExt D M σ (fun _ => true) := by
                    rw [← countExt_split D M σ x (fun _ => true) hsx]
            calc sumFin _ + sumFin _
                ≤ setCount σ * countExt D M σ (fun _ => true) +
                    birthdayBoundNum (setCount σ + 1) d * countExt D M σ (fun _ => true) :=
                  Nat.add_le_add hpart1 hpart2
              _ = (setCount σ + birthdayBoundNum (setCount σ + 1) d) *
                    countExt D M σ (fun _ => true) := (Nat.add_mul _ _ _).symm
              _ ≤ birthdayBoundNum (setCount σ) (d + 1) * countExt D M σ (fun _ => true) :=
                  Nat.mul_le_mul_right _ (birthdayBoundNum_step (setCount σ) d)
      · have heq : countExt D M σ
            (fun f => isTableCollision D M f (decodePair ((OracleDTree.query q k).run (tableOracle D M f)))) =
            countExt D M σ
              (fun f => isTableCollision D M f (decodePair ((k 0).run (tableOracle D M f)))) := by
          apply countExt_eq_of_agrees σ; intro f _
          simp only [OracleDTree.run, tableOracle, hq, ↓reduceDIte]
        rw [heq]
        exact Nat.le_trans
          (oracleDTree_birthday_aux D M decodePair d (k 0) σ (hD 0) hinj)
          (Nat.mul_le_mul_right _ hmono)

/-- **Birthday Collision Bound for `OracleDTree` (`oracleDTree_birthday_collision_bound`):**
Over all uniform functions `f : Fin D → Fin M`, any depth-`d` adaptive query tree finds a valid
collision of `f` on at most `(d * d + 1) / M` fraction of tables. -/
theorem oracleDTree_birthday_collision_bound (D M d : Nat) (decodePair : Nat → Nat × Nat)
    (T : OracleDTree Nat) (hD : T.DepthLe d) :
    countTable (fun f : Fin D → Fin M => isTableCollision D M f (decodePair (T.run (tableOracle D M f)))) * M ≤
      (d * d + 1) * M ^ D := by
  have hinj0 : PartialInj (emptyPartial D M) := fun _ _ _ h => by cases h
  have haux := oracleDTree_birthday_aux D M decodePair d T (emptyPartial D M) hD hinj0
  rw [setCount_emptyPartial, countExt_true, unsetCount_emptyPartial, countExt_emptyPartial] at haux
  simpa [birthdayBoundNum] using haux

/-- Boolean predicate testing whether `x : Nat` is a valid preimage of target `b : Fin M` under `f`. -/
def isTablePreimage (D M : Nat) (b : Fin M) (f : Fin D → Fin M) (x : Nat) : Bool :=
  if h : x < D then decide (f ⟨x, h⟩ = b) else false

private theorem oracleDTree_preimage_aux (D M : Nat) (b : Fin M) :
    ∀ (d : Nat) (T : OracleDTree Nat) (σ : PartialTable D M),
      T.DepthLe d → (∀ a : Fin D, σ a ≠ some b) →
      countExt D M σ (fun f => isTablePreimage D M b f (T.run (tableOracle D M f))) * M ≤
        (d + 1) * countExt D M σ (fun _ => true)
  | d, .leaf v, σ, _, hmiss => by
      dsimp only [OracleDTree.run]
      by_cases hv : v < D
      · have heq : (fun f : Fin D → Fin M => isTablePreimage D M b f v) =
            (fun f => decide (f ⟨v, hv⟩ = b)) := by
          funext f; simp [isTablePreimage, hv]
        rw [heq]
        calc countExt D M σ (fun f => decide (f ⟨v, hv⟩ = b)) * M
            ≤ 1 * countExt D M σ (fun _ => true) := by
              simpa using countExt_preimage_le σ ⟨v, hv⟩ b (hmiss ⟨v, hv⟩)
          _ ≤ (d + 1) * countExt D M σ (fun _ => true) :=
              Nat.mul_le_mul_right _ (by omega)
      · have h0 : (fun f : Fin D → Fin M => isTablePreimage D M b f v) = (fun _ => false) := by
          funext f; simp [isTablePreimage, hv]
        rw [h0, countExt_false, Nat.zero_mul]; exact Nat.zero_le _
  | 0, .query _ _, _, hD, _ => False.elim hD
  | d + 1, .query q k, σ, hD, hmiss => by
      by_cases hq : q < D
      · let x : Fin D := ⟨q, hq⟩
        cases hsx : σ x with
        | some y =>
            have heq : countExt D M σ
                (fun f => isTablePreimage D M b f ((OracleDTree.query q k).run (tableOracle D M f))) =
                countExt D M σ
                  (fun f => isTablePreimage D M b f ((k y.val).run (tableOracle D M f))) := by
              apply countExt_eq_of_agrees σ; intro f hf
              have hfx := (agreesPartial_iff σ f).mp hf x y hsx
              simp only [OracleDTree.run, tableOracle, hq, ↓reduceDIte]
              change isTablePreimage D M b f ((k (f x).val).run (tableOracle D M f)) = _
              rw [hfx]
            rw [heq]
            exact Nat.le_trans
              (oracleDTree_preimage_aux D M b d (k y.val) σ (hD y.val) hmiss)
              (Nat.mul_le_mul_right _ (by omega))
        | none =>
            rw [countExt_split D M σ x _ hsx, sumFin_mul,
              sumFin_split_bool (fun y : Fin M => decide (y = b))]
            have hpow_eq : ∀ y : Fin M,
                countExt D M (updatePartial σ x y) (fun _ => true) * M =
                  countExt D M σ (fun _ => true) := by
              intro y
              rw [countExt_true, countExt_true, ← unsetCount_update σ x y hsx, Nat.pow_succ]
            have hpart1 :
                sumFin (fun y : Fin M =>
                  if decide (y = b) then
                    countExt D M (updatePartial σ x y)
                      (fun f => isTablePreimage D M b f
                        ((OracleDTree.query q k).run (tableOracle D M f))) * M
                  else 0) ≤
                  1 * countExt D M σ (fun _ => true) := by
              calc sumFin _
                  ≤ sumFin (fun y : Fin M =>
                      if y = b then countExt D M σ (fun _ => true) else 0) := by
                    apply sumFin_mono; intro y
                    by_cases hyb : y = b
                    · simp only [hyb, decide_true, ↓reduceIte]
                      rw [← hpow_eq b]
                      exact Nat.mul_le_mul_right M (countExt_mono _ (fun _ _ _ => rfl))
                    · simp [hyb]
                _ = countExt D M σ (fun _ => true) := sumFin_ite_eq b _
                _ = 1 * countExt D M σ (fun _ => true) := (Nat.one_mul _).symm
            have hpart2 :
                sumFin (fun y : Fin M =>
                  if !(decide (y = b)) then
                    countExt D M (updatePartial σ x y)
                      (fun f => isTablePreimage D M b f
                        ((OracleDTree.query q k).run (tableOracle D M f))) * M
                  else 0) ≤
                  (d + 1) * countExt D M σ (fun _ => true) := by
              calc sumFin _
                  ≤ sumFin (fun y : Fin M =>
                      (d + 1) * countExt D M (updatePartial σ x y) (fun _ => true)) := by
                    apply sumFin_mono; intro y
                    by_cases hyb : y = b
                    · simp [hyb]
                    · simp only [decide_eq_false hyb, Bool.not_false, ↓reduceIte]
                      have hmiss' : ∀ a : Fin D, updatePartial σ x y a ≠ some b := by
                        intro a
                        by_cases hax : a = x
                        · subst hax; simp [updatePartial, hyb]
                        · simp [updatePartial, hax, hmiss a]
                      have hstepEq :
                          countExt D M (updatePartial σ x y)
                            (fun f => isTablePreimage D M b f
                              ((OracleDTree.query q k).run (tableOracle D M f))) =
                          countExt D M (updatePartial σ x y)
                            (fun f => isTablePreimage D M b f
                              ((k y.val).run (tableOracle D M f))) := by
                        apply countExt_eq_of_agrees; intro f hf
                        have hfx := (agreesPartial_iff _ f).mp hf x y (by simp [updatePartial])
                        simp only [OracleDTree.run, tableOracle, hq, ↓reduceDIte]
                        change isTablePreimage D M b f ((k (f x).val).run (tableOracle D M f)) = _
                        rw [hfx]
                      rw [hstepEq]
                      exact oracleDTree_preimage_aux D M b d (k y.val)
                        (updatePartial σ x y) (hD y.val) hmiss'
                _ = (d + 1) * sumFin (fun y : Fin M =>
                      countExt D M (updatePartial σ x y) (fun _ => true)) :=
                    (mul_sumFin _ _).symm
                _ = (d + 1) * countExt D M σ (fun _ => true) := by
                    rw [← countExt_split D M σ x (fun _ => true) hsx]
            calc sumFin _ + sumFin _
                ≤ 1 * countExt D M σ (fun _ => true) + (d + 1) * countExt D M σ (fun _ => true) :=
                  Nat.add_le_add hpart1 hpart2
              _ = (d + 1 + 1) * countExt D M σ (fun _ => true) := by
                  rw [← Nat.add_mul, Nat.add_comm 1 (d + 1)]
      · have heq : countExt D M σ
            (fun f => isTablePreimage D M b f ((OracleDTree.query q k).run (tableOracle D M f))) =
            countExt D M σ
              (fun f => isTablePreimage D M b f ((k 0).run (tableOracle D M f))) := by
          apply countExt_eq_of_agrees σ; intro f _
          simp only [OracleDTree.run, tableOracle, hq, ↓reduceDIte]
        rw [heq]
        exact Nat.le_trans
          (oracleDTree_preimage_aux D M b d (k 0) σ (hD 0) hmiss)
          (Nat.mul_le_mul_right _ (by omega))

/-- **Preimage Hitting Bound for `OracleDTree` (`oracleDTree_preimage_bound`):**
Over all uniform functions `f : Fin D → Fin M`, any depth-`d` adaptive query tree outputs a
preimage of target `b : Fin M` on at most `(d + 1) / M` fraction of tables. -/
theorem oracleDTree_preimage_bound (D M d : Nat) (b : Fin M) (T : OracleDTree Nat)
    (hD : T.DepthLe d) :
    countTable (fun f : Fin D → Fin M => isTablePreimage D M b f (T.run (tableOracle D M f))) * M ≤
      (d + 1) * M ^ D := by
  have haux := oracleDTree_preimage_aux D M b d T (emptyPartial D M) hD (fun _ h => by cases h)
  rwa [countExt_true, unsetCount_emptyPartial, countExt_emptyPartial] at haux

/-- Boolean test checking whether `y : Nat` lies in `[0, M)` and avoids the entire range of `f`. -/
def isNonRangeWitness : ∀ {D M : Nat}, (Fin D → Fin M) → Nat → Bool
  | 0, M, _, y => decide (y < M)
  | _ + 1, _, f, y => decide ((f 0).val ≠ y) && isNonRangeWitness (fun i => f i.succ) y

/-- `isNonRangeWitness f y = true` iff `y < M ∧ ∀ x : Fin D, (f x).val ≠ y`. -/
theorem isNonRangeWitness_iff :
    ∀ {D M : Nat} (f : Fin D → Fin M) (y : Nat),
      isNonRangeWitness f y = true ↔ y < M ∧ ∀ x : Fin D, (f x).val ≠ y
  | 0, M, _, y => by
      simp only [isNonRangeWitness, decide_eq_true_eq]
      exact ⟨fun h => ⟨h, fun x => Fin.elim0 x⟩, fun h => h.1⟩
  | _ + 1, M, f, y => by
      simp only [isNonRangeWitness, Bool.and_eq_true, decide_eq_true_eq, isNonRangeWitness_iff]
      constructor
      · rintro ⟨h0, hlt, hrest⟩
        refine ⟨hlt, fun x => ?_⟩
        cases x using Fin.cases with
        | zero => exact h0
        | succ j => exact hrest j
      · rintro ⟨hlt, hall⟩
        exact ⟨hall 0, hlt, fun j => hall j.succ⟩

/-- Exact Bernoulli lower bound `(m + k) * m ^ k ≤ m * (m + 1) ^ k` in pure `Nat` arithmetic. -/
theorem nat_bernoulli_pow_le (m : Nat) :
    ∀ k : Nat, (m + k) * m ^ k ≤ m * (m + 1) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := nat_bernoulli_pow_le m k
      calc (m + (k + 1)) * m ^ (k + 1)
          = (m + k + 1) * (m ^ k * m) := by rw [Nat.pow_succ, Nat.add_assoc]
        _ = ((m + k + 1) * m) * m ^ k := by rw [Nat.mul_comm (m ^ k) m, ← Nat.mul_assoc]
        _ = (m * (m + k) + m) * m ^ k := by rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (m + k) m]
        _ ≤ (m * (m + k) + (m + k)) * m ^ k := Nat.mul_le_mul_right _ (by omega)
        _ = (m + 1) * ((m + k) * m ^ k) := by
            rw [Nat.add_mul m 1, Nat.one_mul, ← Nat.mul_assoc, Nat.add_mul]
        _ ≤ (m + 1) * (m * (m + 1) ^ k) := Nat.mul_le_mul_left _ ih
        _ = m * (m + 1) ^ (k + 1) := by rw [Nat.pow_succ, Nat.mul_left_comm, Nat.mul_comm (m + 1)]

/-- Exact count of extensions of `σ` avoiding a fixed target `y < M` is at most `(M - 1) ^ unsetCount σ`. -/
theorem countExt_nonRange_le :
    ∀ (D M : Nat) (σ : PartialTable D M) (y : Nat),
      0 < M →
      countExt D M σ (fun f => isNonRangeWitness f y) ≤ (M - 1) ^ unsetCount σ
  | 0, M, _, y, _ => by
      simp only [countExt, countTable, agreesPartial, Bool.true_and, unsetCount, Nat.pow_zero]
      split_ifs <;> omega
  | D + 1, M, σ, y, hM => by
      by_cases hyM : y < M
      · simp only [countExt, countTable, agreesPartial, isNonRangeWitness, unsetCount]
        cases h0 : σ 0 with
        | none =>
            simp only [Bool.true_and]
            have hterm : ∀ z : Fin M,
                countTable (fun f : Fin D → Fin M =>
                  agreesPartial (fun i => σ i.succ) f &&
                    (decide (z.val ≠ y) && isNonRangeWitness f y)) ≤
                  if z.val = y then 0 else (M - 1) ^ unsetCount (fun i => σ i.succ) := by
              intro z
              by_cases hzy : z.val = y
              · simp only [hzy, ne_eq, not_true_eq_false, decide_false, Bool.false_and,
                  Bool.and_false, ↓reduceIte]
                simpa [countExt, Bool.and_false] using countExt_false D M (fun i => σ i.succ)
              · simp only [hzy, ne_eq, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte]
                exact countExt_nonRange_le D M (fun i => σ i.succ) y hM
            have hsum : sumFin (fun z : Fin M =>
                if z.val = y then 0 else (M - 1) ^ unsetCount (fun i => σ i.succ)) ≤
                (M - 1) ^ (1 + unsetCount (fun i => σ i.succ)) := by
              let yF : Fin M := ⟨y, hyM⟩
              have hsplit := sumFin_split_bool (fun z : Fin M => decide (z = yF))
                (fun _ => (M - 1) ^ unsetCount (fun i => σ i.succ))
              have htot : sumFin (fun _ : Fin M => (M - 1) ^ unsetCount (fun i => σ i.succ)) =
                  M * (M - 1) ^ unsetCount (fun i => σ i.succ) := sumFin_const M _
              have hone : sumFin (fun z : Fin M =>
                  if decide (z = yF) then (M - 1) ^ unsetCount (fun i => σ i.succ) else 0) =
                  (M - 1) ^ unsetCount (fun i => σ i.succ) := by
                have heq : (fun z : Fin M =>
                    if decide (z = yF) = true then (M - 1) ^ unsetCount (fun i => σ i.succ) else 0) =
                    (fun z : Fin M => if z = yF then (M - 1) ^ unsetCount (fun i => σ i.succ) else 0) := by
                  funext z; by_cases h : z = yF <;> simp [h]
                rw [heq, sumFin_ite_eq]
              have hrem : sumFin (fun z : Fin M =>
                  if z.val = y then 0 else (M - 1) ^ unsetCount (fun i => σ i.succ)) =
                  sumFin (fun z : Fin M =>
                    if !(decide (z = yF)) then (M - 1) ^ unsetCount (fun i => σ i.succ) else 0) := by
                apply sumFin_eq_of_ext; intro z
                by_cases h : z = yF
                · subst h; simp [yF]
                · have hv : z.val ≠ y := fun he => h (Fin.ext he)
                  simp [h, hv]
              rw [hrem]
              have hsub : (M - 1) * (M - 1) ^ unsetCount (fun i => σ i.succ) =
                  (M - 1) ^ (1 + unsetCount (fun i => σ i.succ)) := by
                rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
              have hmul : M * (M - 1) ^ unsetCount (fun i => σ i.succ) =
                  (M - 1) ^ unsetCount (fun i => σ i.succ) +
                  (M - 1) * (M - 1) ^ unsetCount (fun i => σ i.succ) := by
                have hM1 : ∀ a : Nat, M * a = a + (M - 1) * a := by
                  intro a
                  have hm : M = 1 + (M - 1) := by omega
                  conv_lhs => rw [hm]
                  rw [Nat.add_mul, Nat.one_mul]
                exact hM1 _
              omega
            exact Nat.le_trans (sumFin_mono hterm) hsum
        | some z₀ =>
            simp only [Nat.zero_add]
            have hterm : ∀ z : Fin M,
                countTable (fun f : Fin D → Fin M =>
                  (decide (z = z₀) && agreesPartial (fun i => σ i.succ) f) &&
                    (decide (z.val ≠ y) && isNonRangeWitness f y)) ≤
                  if z = z₀ then (M - 1) ^ unsetCount (fun i => σ i.succ) else 0 := by
              intro z
              by_cases hz : z = z₀
              · subst hz
                simp only [decide_true, Bool.true_and, ↓reduceIte]
                exact Nat.le_trans
                  (countExt_mono (fun i => σ i.succ)
                    (P := fun f => decide (z.val ≠ y) && isNonRangeWitness f y)
                    (Q := fun f => isNonRangeWitness f y)
                    (fun _ _ h => (Bool.and_eq_true _ _).mp h |>.2))
                  (countExt_nonRange_le D M (fun i => σ i.succ) y hM)
              · simp only [hz, ↓reduceIte, decide_false, Bool.false_and]
                simpa [countExt, Bool.and_false] using countExt_false D M (fun i => σ i.succ)
            exact Nat.le_trans (sumFin_mono hterm) (by rw [sumFin_ite_eq])
      · have h0 : countExt (D + 1) M σ (fun f => isNonRangeWitness f y) = 0 := by
          rw [countExt_eq_of_agrees σ (Q := fun _ => false) (fun f _ => by
            cases hnr : isNonRangeWitness f y with
            | false => rfl
            | true => exact False.elim (hyM ((isNonRangeWitness_iff f y).mp hnr).1))]
          exact countExt_false (D + 1) M σ
        rw [h0]; exact Nat.zero_le _

/-- **Dual WPHP Non-Range Constant-Fraction Failure Bound (`oracleDTree_dwphp_failure_bound`):**
For `M = 2 * D`, `0 < D`, and ANY adaptive query tree `T` of depth `d` with `2 * d ≤ D`, at most
`4 / 5` of all uniform functions `g : Fin D → Fin (2 * D)` satisfy `isNonRangeWitness g (T.run g)`.
Equivalently, `T` fails to witness `dWPHP(g)` on at least `1 / 5` of `Ω_n`! -/
theorem oracleDTree_dwphp_failure_bound (D d : Nat) (hDpos : 0 < D) (hbud : 2 * d ≤ D)
    (T : OracleDTree Nat) (hDepth : T.DepthLe d) :
    5 * countTable (fun f : Fin D → Fin (2 * D) =>
      isNonRangeWitness f (T.run (tableOracle D (2 * D) f))) ≤
      4 * (2 * D) ^ D := by
  have hleaf : ∀ (σ : PartialTable D (2 * D)) (y : Nat),
      D ≤ 2 * unsetCount σ →
      5 * countExt D (2 * D) σ (fun f => isNonRangeWitness f y) ≤
        4 * countExt D (2 * D) σ (fun _ => true) := by
    intro σ y hunset
    by_cases hy : y < 2 * D
    · have hle := countExt_nonRange_le D (2 * D) σ y (by omega)
      rw [countExt_true]
      let m := 2 * D - 1
      have hmpos : 0 < m := by omega
      have hM : 2 * D = m + 1 := by omega
      have hbern := nat_bernoulli_pow_le m (unsetCount σ)
      have h4k : 4 * unsetCount σ ≥ m := by omega
      have h5m : 5 * m ≤ 4 * (m + unsetCount σ) := by omega
      have hmul : 5 * m * m ^ unsetCount σ ≤ 4 * m * (m + 1) ^ unsetCount σ := by
        calc 5 * m * m ^ unsetCount σ
            ≤ 4 * (m + unsetCount σ) * m ^ unsetCount σ := Nat.mul_le_mul_right _ h5m
          _ = 4 * ((m + unsetCount σ) * m ^ unsetCount σ) := Nat.mul_assoc _ _ _
          _ ≤ 4 * (m * (m + 1) ^ unsetCount σ) := Nat.mul_le_mul_left 4 hbern
          _ = 4 * m * (m + 1) ^ unsetCount σ := (Nat.mul_assoc _ _ _).symm
      have h54 : 5 * m ^ unsetCount σ ≤ 4 * (m + 1) ^ unsetCount σ := by
        have h' : m * (5 * m ^ unsetCount σ) ≤ m * (4 * (m + 1) ^ unsetCount σ) := by
          rw [← Nat.mul_assoc, Nat.mul_comm m 5, ← Nat.mul_assoc, Nat.mul_comm m 4]
          exact hmul
        exact Nat.le_of_mul_le_mul_left h' hmpos
      have hpowEq : (m + 1) ^ unsetCount σ = (2 * D) ^ unsetCount σ := by rw [← hM]
      rw [← hpowEq]
      exact Nat.le_trans (Nat.mul_le_mul_left 5 hle) h54
    · have h0 : countExt D (2 * D) σ (fun f => isNonRangeWitness f y) = 0 := by
        rw [countExt_eq_of_agrees σ (Q := fun _ => false) (fun f _ => by
          cases hnr : isNonRangeWitness f y with
          | false => rfl
          | true => exact False.elim (hy ((isNonRangeWitness_iff f y).mp hnr).1))]
        exact countExt_false D (2 * D) σ
      rw [h0, Nat.mul_zero]; exact Nat.zero_le _
  have htree : ∀ (d' : Nat) (T' : OracleDTree Nat) (σ : PartialTable D (2 * D)),
      T'.DepthLe d' → D + 2 * d' ≤ 2 * unsetCount σ →
      5 * countExt D (2 * D) σ
        (fun f => isNonRangeWitness f (T'.run (tableOracle D (2 * D) f))) ≤
        4 * countExt D (2 * D) σ (fun _ => true) := by
    intro d'
    induction d' with
    | zero =>
        intro T' σ hTd hun
        cases T' with
        | leaf v => exact hleaf σ v (by omega)
        | query _ _ => exact False.elim hTd
    | succ d' ih =>
        intro T' σ hTd hun
        cases T' with
        | leaf v => exact hleaf σ v (by omega)
        | query q k =>
            by_cases hq : q < D
            · let x : Fin D := ⟨q, hq⟩
              cases hsx : σ x with
              | some y =>
                  have heq : countExt D (2 * D) σ
                      (fun f => isNonRangeWitness f
                        ((OracleDTree.query q k).run (tableOracle D (2 * D) f))) =
                      countExt D (2 * D) σ
                        (fun f => isNonRangeWitness f ((k y.val).run (tableOracle D (2 * D) f))) := by
                    apply countExt_eq_of_agrees σ; intro f hf
                    have hfx := (agreesPartial_iff σ f).mp hf x y hsx
                    simp only [OracleDTree.run, tableOracle, hq, ↓reduceDIte]
                    change isNonRangeWitness f ((k (f x).val).run (tableOracle D (2 * D) f)) = _
                    rw [hfx]
                  rw [heq]
                  exact ih (k y.val) σ (hTd y.val) (by omega)
              | none =>
                  rw [countExt_split D (2 * D) σ x _ hsx, mul_sumFin]
                  calc sumFin (fun y : Fin (2 * D) =>
                        5 * countExt D (2 * D) (updatePartial σ x y)
                          (fun f => isNonRangeWitness f
                            ((OracleDTree.query q k).run (tableOracle D (2 * D) f))))
                      ≤ sumFin (fun y : Fin (2 * D) =>
                          4 * countExt D (2 * D) (updatePartial σ x y) (fun _ => true)) := by
                        apply sumFin_mono; intro y
                        have hstepEq : countExt D (2 * D) (updatePartial σ x y)
                            (fun f => isNonRangeWitness f
                              ((OracleDTree.query q k).run (tableOracle D (2 * D) f))) =
                            countExt D (2 * D) (updatePartial σ x y)
                              (fun f => isNonRangeWitness f
                                ((k y.val).run (tableOracle D (2 * D) f))) := by
                          apply countExt_eq_of_agrees; intro f hf
                          have hfx := (agreesPartial_iff _ f).mp hf x y (by simp [updatePartial])
                          simp only [OracleDTree.run, tableOracle, hq, ↓reduceDIte]
                          change isNonRangeWitness f ((k (f x).val).run (tableOracle D (2 * D) f)) = _
                          rw [hfx]
                        rw [hstepEq]
                        have hun' := unsetCount_update σ x y hsx
                        exact ih (k y.val) (updatePartial σ x y) (hTd y.val) (by omega)
                    _ = 4 * sumFin (fun y : Fin (2 * D) =>
                          countExt D (2 * D) (updatePartial σ x y) (fun _ => true)) :=
                        (mul_sumFin 4 _).symm
                    _ = 4 * countExt D (2 * D) σ (fun _ => true) := by
                        rw [← countExt_split D (2 * D) σ x (fun _ => true) hsx]
            · have heq : countExt D (2 * D) σ
                  (fun f => isNonRangeWitness f
                    ((OracleDTree.query q k).run (tableOracle D (2 * D) f))) =
                  countExt D (2 * D) σ
                    (fun f => isNonRangeWitness f ((k 0).run (tableOracle D (2 * D) f))) := by
                apply countExt_eq_of_agrees σ; intro f _
                simp only [OracleDTree.run, tableOracle, hq, ↓reduceDIte]
              rw [heq]
              exact ih (k 0) σ (hTd 0) (by omega)
  have hres := htree d T (emptyPartial D (2 * D)) hDepth
    (by rw [unsetCount_emptyPartial]; omega)
  rwa [countExt_true, unsetCount_emptyPartial, countExt_emptyPartial] at hres

/-! ## Section 3: Concrete `F_polyQuery` Models & `WPHP`, `PHP`, `dWPHP` Forcing Independence -/

/-- Constructive finite choice over `Fin k` (zero `Classical.choice` required!). -/
private theorem fin_choice {α : Type} :
    ∀ {k : Nat} {P : Fin k → α → Prop},
      (∀ i : Fin k, ∃ a : α, P i a) → ∃ f : Fin k → α, ∀ i : Fin k, P i (f i)
  | 0, _, _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩
  | _ + 1, _, h => by
      obtain ⟨a0, ha0⟩ := h 0
      obtain ⟨ftail, htail⟩ := fin_choice (fun j => h j.succ)
      refine ⟨Fin.cases a0 ftail, fun i => ?_⟩
      cases i using Fin.cases with
      | zero => exact ha0
      | succ j => exact htail j

/-- Concrete uniform random-function sample space `Ω_n = (Fin (D n) → Fin (M n))` of cardinality
`(M n) ^ (D n)`, with each sample point `ω` decoded to `tableOracle (D n) (M n) (decodeTable ω)`. -/
def tableSampleSpace (D M : Nat → Nat) (hM : ∀ n, 0 < M n) : RelSampleSpaceSeq where
  size := fun n => (M n) ^ (D n)
  size_pos := fun n => Nat.pow_pos (hM n)
  oracleAt := fun n ω => tableOracle (D n) (M n) (decodeTable (hM n) ω)

/-- The `PV₁(α)`-closed random-variable family `F_polyQuery Ω paramRV` consisting of all random
variables computable by a single unary `RelPV1Func 1` on input `paramRV` and oracle `Ω.oracleAt`. -/
def F_polyQuery (Ω : RelSampleSpaceSeq) (paramRV : RV Ω.toSampleSpaceSeq) : RelRVFamily Ω where
  mem := fun α => ∃ f : RelPV1Func 1, ∀ n ω, α n ω = evalRelPV1 (Ω.oracleAt n ω) f (fun _ => paramRV n ω)
  relPV1_closed := by
    intro k g αs hαs
    obtain ⟨hs, hhs⟩ := fin_choice hαs
    refine ⟨.comp g hs, fun n ω => ?_⟩
    dsimp only
    rw [evalRelPV1_comp]
    congr 1; funext j
    exact hhs j n ω

/-- The parameter random variable `paramRV` belongs to `F_polyQuery Ω paramRV`. -/
theorem paramRV_mem_F_polyQuery (Ω : RelSampleSpaceSeq) (paramRV : RV Ω.toSampleSpaceSeq) :
    (F_polyQuery Ω paramRV).mem paramRV :=
  ⟨.proj 0, fun _ _ => rfl⟩

/-- Uniform random-function sample space `Ω_wphp(n)` of maps `Fin (2 * 2^(n+1) + 1) → Fin (2^(n+1))`. -/
def wphpSampleSpace : RelSampleSpaceSeq :=
  tableSampleSpace (fun n => 2 * 2 ^ (n + 1) + 1) (fun n => 2 ^ (n + 1))
    (fun n => Nat.two_pow_pos (n + 1))

/-- Stage parameter `N_n = 2 ^ (n + 1)` for `wphpSampleSpace`. -/
def wphpParamRV : RV wphpSampleSpace.toSampleSpaceSeq :=
  fun n _ => 2 ^ (n + 1)

/-- The `poly(n)`-query random-variable family `F_wphp` over `wphpSampleSpace`. -/
def F_wphp : RelRVFamily wphpSampleSpace := F_polyQuery wphpSampleSpace wphpParamRV

private theorem bitLen_two_pow_succ (k : Nat) : bitLen (2 ^ k) = k + 1 := by
  induction k with
  | zero => rw [Nat.pow_zero, bitLen_pos (by omega)]; simp [bitLen_zero]
  | succ k ih =>
      have hne : 2 ^ (k + 1) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos (k + 1))
      rw [bitLen_pos hne, Nat.pow_succ, Nat.mul_div_cancel _ (by omega), ih]

private theorem maxBitLen_singleton (v : Nat) : maxBitLen (fun _ : Fin 1 => v) = bitLen v := by
  simp [maxBitLen]

/-- Helper evaluating `wphpBody` on any total map `f : Fin (2 * M + 1) → Fin M` (`M ≥ 1`):
`wphpBody` holds at `(p, M)` iff the decoded pair `(maxRowGet0, maxRowGet1)` is a collision of `f`. -/
private theorem relEval_wphpBody_implies_collision (M : Nat) (hM : 0 < M)
    (f : Fin (2 * M + 1) → Fin M) (p : Nat) :
    relEvalSigma0b (tableOracle (2 * M + 1) M f) (consEnv p (fun _ : Fin 1 => M)) wphpBody = true →
    isTableCollision (2 * M + 1) M f
      (evalRelTerm (tableOracle (2 * M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
         (maxRowGet0 (relS0Term (.var 1)) (.var 0)),
       evalRelTerm (tableOracle (2 * M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
         (maxRowGet1 (relS0Term (.var 1)) (.var 0))) = true := by
  intro hsat
  have hrel := (relEvalSigma0b_iff_relSat (tableOracle (2 * M + 1) M f)
    (consEnv p (fun _ : Fin 1 => M)) (by rfl : IsRelSigma0b wphpBody = true)).mp hsat
  simp only [wphpBody, RelSat] at hrel
  set i := evalRelTerm (tableOracle (2 * M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
    (maxRowGet0 (relS0Term (.var 1)) (.var 0))
  set j := evalRelTerm (tableOracle (2 * M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
    (maxRowGet1 (relS0Term (.var 1)) (.var 0))
  have hM0 : ¬ (M = 0) := Nat.ne_of_gt hM
  rcases hrel with hzero | (⟨hi, hfi⟩ | ⟨hi, hj, hne, hfeq⟩)
  · exact False.elim (hM0 hzero)
  · have hiLt : i < 2 * M + 1 := by
      have h2M : evalRelTerm (tableOracle (2 * M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
          (relS0Term (.var 1)) = 2 * M := rfl
      rw [h2M] at hi; omega
    have hltM : evalRelTerm (tableOracle (2 * M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
        (relOracleTerm (.var 1) (maxRowGet0 (relS0Term (.var 1)) (.var 0))) < M := by
      change Nat.min (tableOracle (2 * M + 1) M f i) M < M
      simp only [tableOracle, hiLt, ↓reduceDIte]
      exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (f ⟨i, hiLt⟩).isLt
    change evalRelTerm (tableOracle (2 * M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
        (relOracleTerm (.var 1) (maxRowGet0 (relS0Term (.var 1)) (.var 0))) = M at hfi
    omega
  · have h2M : evalRelTerm (tableOracle (2 * M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
        (relS0Term (.var 1)) = 2 * M := rfl
    rw [h2M] at hi hj
    have hiLt : i < 2 * M + 1 := by omega
    have hjLt : j < 2 * M + 1 := by omega
    have hfi : evalRelTerm (tableOracle (2 * M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
        (relOracleTerm (.var 1) (maxRowGet0 (relS0Term (.var 1)) (.var 0))) =
        (f ⟨i, hiLt⟩).val := by
      change Nat.min (tableOracle (2 * M + 1) M f i) M = (f ⟨i, hiLt⟩).val
      simp only [tableOracle, hiLt, ↓reduceDIte]
      exact Nat.min_eq_left (Nat.le_of_lt (f ⟨i, hiLt⟩).isLt)
    have hfj : evalRelTerm (tableOracle (2 * M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
        (relOracleTerm (.var 1) (maxRowGet1 (relS0Term (.var 1)) (.var 0))) =
        (f ⟨j, hjLt⟩).val := by
      change Nat.min (tableOracle (2 * M + 1) M f j) M = (f ⟨j, hjLt⟩).val
      simp only [tableOracle, hjLt, ↓reduceDIte]
      exact Nat.min_eq_left (Nat.le_of_lt (f ⟨j, hjLt⟩).isLt)
    have hfValEq : (f ⟨i, hiLt⟩).val = (f ⟨j, hjLt⟩).val := by
      rw [← hfi, ← hfj]; exact hfeq
    simp only [isTableCollision, hiLt, hjLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hne, Fin.ext hfValEq⟩

/-- Pure decoder extracting `(maxRowGet0 (2*M) p, maxRowGet1 (2*M) p)` independently of the oracle. -/
private def decodeRowPair (N : Nat) (p : Nat) : Nat × Nat :=
  (evalRelTerm (fun _ => 0) (consEnv p (fun _ : Fin 1 => N)) (maxRowGet0 (.var 1) (.var 0)),
   evalRelTerm (fun _ => 0) (consEnv p (fun _ : Fin 1 => N)) (maxRowGet1 (.var 1) (.var 0)))

private theorem maxRowGet0_oracle_irrel (α₁ α₂ : Oracle) (N p : Nat) :
    evalRelTerm α₁ (consEnv p (fun _ : Fin 1 => N)) (maxRowGet0 (.var 1) (.var 0)) =
    evalRelTerm α₂ (consEnv p (fun _ : Fin 1 => N)) (maxRowGet0 (.var 1) (.var 0)) := by
  simp only [maxRowGet0, evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_one,
    evalRelTerm_zero, evalRelTerm]

private theorem maxRowGet1_oracle_irrel (α₁ α₂ : Oracle) (N p : Nat) :
    evalRelTerm α₁ (consEnv p (fun _ : Fin 1 => N)) (maxRowGet1 (.var 1) (.var 0)) =
    evalRelTerm α₂ (consEnv p (fun _ : Fin 1 => N)) (maxRowGet1 (.var 1) (.var 0)) := by
  simp only [maxRowGet1, evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_one, evalRelTerm]

/-- **Quantitative Forcing Failure of `WPHP(α)` in `K(F_wphp)` (`kf_random_oracle_fails_wphp`):**
For EVERY `poly(n)`-query random variable `β ∈ F_wphp`, the probability over uniform
`ω ∈ wphpSampleSpace_n` that `β(ω)` outputs a valid `WPHP` collision of `ω` is at most
`poly(n) / 2^(n + 1)` — hence **NEGLIGIBLE** (`⟦WPHP(β, α)⟧ = 0` in `ℬ_F`), and therefore
`K(F_wphp) ⊭ WPHP(α)`. -/
theorem kf_random_oracle_fails_wphp :
    (∀ β : RV wphpSampleSpace.toSampleSpaceSeq, F_wphp.mem β →
      (∃ p : PolyBound, ∀ n : Nat,
        errorCount (relBvEval wphpBody (consRV β (fun _ => wphpParamRV))) n * 2 ^ n ≤
          wphpSampleSpace.size n * p.eval n) ∧
      Negligible (relBvEval wphpBody (consRV β (fun _ => wphpParamRV)))) ∧
    ¬ RelForcesBoundedExists F_wphp (maxRowBound (relS0Term (.var 0))) wphpBody
        (fun _ => wphpParamRV) := by
  have hClean : ∀ β : RV wphpSampleSpace.toSampleSpaceSeq, F_wphp.mem β →
      (∃ p : PolyBound, ∀ n : Nat,
        errorCount (relBvEval wphpBody (consRV β (fun _ => wphpParamRV))) n * 2 ^ n ≤
          wphpSampleSpace.size n * p.eval n) ∧
      Negligible (relBvEval wphpBody (consRV β (fun _ => wphpParamRV))) := by
    intro β hβ
    rcases hβ with ⟨f, hf⟩
    let qShift : PolyBound := (relQueryPoly f).comp ⟨2, 1, by omega⟩
    let qSq : PolyBound := (qShift.mul qShift).add (PolyBound.const 1)
    have hbound : ∀ n : Nat,
        errorCount (relBvEval wphpBody (consRV β (fun _ => wphpParamRV))) n * 2 ^ n ≤
          wphpSampleSpace.size n * qSq.eval n := by
      intro n
      let M := 2 ^ (n + 1)
      let D := 2 * M + 1
      let d := (relQueryPoly f).eval (maxBitLen (fun _ : Fin 1 => M))
      let T := compileRelPV1Tree f (fun _ => M)
      have hspec := compileRelPV1Tree_spec f (fun _ => M)
      have hMbl : maxBitLen (fun _ : Fin 1 => M) = n + 2 := by
        rw [maxBitLen_singleton]; exact bitLen_two_pow_succ (n + 1)
      have hdLe : d ≤ qShift.eval n := by
        dsimp only [d, qShift]; rw [hMbl]
        have hlin : n + 2 ≤ (⟨2, 1, by omega⟩ : PolyBound).eval n := by
          simp [PolyBound.eval]; omega
        exact Nat.le_trans ((relQueryPoly f).eval_mono hlin) (PolyBound.le_eval_comp _ _ n)
      have hdSq : d * d + 1 ≤ qSq.eval n := by
        have h1 : d * d ≤ (qShift.mul qShift).eval n := by
          rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hdLe hdLe
        have h2 : 1 ≤ (PolyBound.const 1).eval n := PolyBound.eval_pos _ _
        exact Nat.le_trans (Nat.add_le_add h1 h2) (PolyBound.le_eval_add _ _ n)
      have hcount :
          errorCount (relBvEval wphpBody (consRV β (fun _ => wphpParamRV))) n ≤
            countTable (fun tbl : Fin D → Fin M =>
              isTableCollision D M tbl (decodeRowPair (2 * M) (T.run (tableOracle D M tbl)))) := by
        rw [← countFin_decodeTable (Nat.two_pow_pos (n + 1))]
        apply countFin_mono; intro ω hω
        dsimp only [relBvEval] at hω
        rw [consRV_eval_eq] at hω
        have hβω : β n ω = T.run (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω)) := by
          rw [hf n ω, ← compileRelPV1Tree_run]
          rfl
        have hcol := relEval_wphpBody_implies_collision M (Nat.two_pow_pos (n + 1))
          (decodeTable (Nat.two_pow_pos (n + 1)) ω) (β n ω) hω
        have hirrel :
            (evalRelTerm (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω))
               (consEnv (β n ω) (fun _ : Fin 1 => M)) (maxRowGet0 (relS0Term (.var 1)) (.var 0)),
             evalRelTerm (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω))
               (consEnv (β n ω) (fun _ : Fin 1 => M)) (maxRowGet1 (relS0Term (.var 1)) (.var 0))) =
            decodeRowPair (2 * M) (T.run (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω))) := by
          rw [hβω]; dsimp only [decodeRowPair]
          have h0 : evalRelTerm (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω))
              (consEnv (T.run (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω)))
                (fun _ : Fin 1 => M))
              (maxRowGet0 (relS0Term (.var 1)) (.var 0)) =
              evalRelTerm (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω))
                (consEnv (T.run (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω)))
                  (fun _ : Fin 1 => 2 * M))
                (maxRowGet0 (.var 1) (.var 0)) := by
            simp only [maxRowGet0, evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_one,
              evalRelTerm_zero, evalRelTerm_s0, evalRelTerm]
            rfl
          have h1 : evalRelTerm (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω))
              (consEnv (T.run (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω)))
                (fun _ : Fin 1 => M))
              (maxRowGet1 (relS0Term (.var 1)) (.var 0)) =
              evalRelTerm (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω))
                (consEnv (T.run (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω)))
                  (fun _ : Fin 1 => 2 * M))
                (maxRowGet1 (.var 1) (.var 0)) := by
            simp only [maxRowGet1, evalRelTerm_seqGet, evalRelTerm_pair, evalRelTerm_one,
              evalRelTerm_s0, evalRelTerm]
            rfl
          rw [h0, h1, maxRowGet0_oracle_irrel _ (fun _ => 0), maxRowGet1_oracle_irrel _ (fun _ => 0)]
        rwa [hirrel] at hcol
      have hbday := oracleDTree_birthday_collision_bound D M d (decodeRowPair (2 * M)) T hspec.2
      have hpow2 : 2 ^ n ≤ M := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
      calc errorCount (relBvEval wphpBody (consRV β (fun _ => wphpParamRV))) n * 2 ^ n
          ≤ errorCount (relBvEval wphpBody (consRV β (fun _ => wphpParamRV))) n * M :=
            Nat.mul_le_mul_left _ hpow2
        _ ≤ countTable (fun tbl : Fin D → Fin M =>
              isTableCollision D M tbl (decodeRowPair (2 * M) (T.run (tableOracle D M tbl)))) * M :=
            Nat.mul_le_mul_right M hcount
        _ ≤ (d * d + 1) * M ^ D := hbday
        _ = wphpSampleSpace.size n * (d * d + 1) := Nat.mul_comm _ _
        _ ≤ wphpSampleSpace.size n * qSq.eval n := Nat.mul_le_mul_left _ hdSq
    exact ⟨⟨qSq, hbound⟩, negligible_of_poly_over_exp qSq 0 (fun n _ => hbound n)⟩
  refine ⟨hClean, ?_⟩
  rintro ⟨β, hβ, hfailNeg⟩
  have hHitNeg : Negligible (relBvEval wphpBody (consRV β (fun _ => wphpParamRV))) :=
    (hClean β hβ).2
  have hTop : Negligible (Event.top wphpSampleSpace.toSampleSpaceSeq) := by
    refine negligible_subset (fun n ω _ => ?_) (negligible_union hHitNeg hfailNeg)
    simp only [Event.union, Bool.or_eq_true]
    cases hb : relBvEval wphpBody (consRV β (fun _ => wphpParamRV)) n ω with
    | true => exact Or.inl rfl
    | false => exact Or.inr (by simp)
  exact not_negligible_true wphpSampleSpace.toSampleSpaceSeq hTop

/-- **Random-Variable Forcing Unprovability of `WPHP(α)` (`kf_s12Alpha_unprovable_wphp`):**
Combining `kf_random_oracle_fails_wphp` with Theorem 3 (`kf_countermodel_implies_unprovable`)
yields a direct Boolean-valued forcing proof that `PV₁(α)` and `S¹₂(α)` cannot prove `WPHP(α)`. -/
theorem kf_s12Alpha_unprovable_wphp :
    (¬ Nonempty (PV1AlphaProof 1 [] [wphpForm])) ∧
    (¬ Nonempty (PV1AlphaSeqProof 1 [] [wphpForm])) ∧
    (¬ Nonempty (S12AlphaProof 1 [] [wphpForm])) :=
  kf_countermodel_implies_unprovable (maxRowBound (relS0Term (.var 0))) wphpBody rfl
    ⟨wphpSampleSpace, F_wphp, fun _ => wphpParamRV,
      fun _ => paramRV_mem_F_polyQuery _ _, kf_random_oracle_fails_wphp.2⟩

/-- Uniform random-function sample space `Ω_php(n)` of maps `Fin (2^(n+1) + 1) → Fin (2^(n+1))`. -/
def phpSampleSpace : RelSampleSpaceSeq :=
  tableSampleSpace (fun n => 2 ^ (n + 1) + 1) (fun n => 2 ^ (n + 1))
    (fun n => Nat.two_pow_pos (n + 1))

/-- Stage parameter `N_n = 2 ^ (n + 1)` for `phpSampleSpace`. -/
def phpParamRV : RV phpSampleSpace.toSampleSpaceSeq :=
  fun n _ => 2 ^ (n + 1)

/-- The `poly(n)`-query random-variable family `F_php` over `phpSampleSpace`. -/
def F_php : RelRVFamily phpSampleSpace := F_polyQuery phpSampleSpace phpParamRV

private theorem relEval_phpBody_implies_collision (M : Nat) (hM : 0 < M)
    (f : Fin (M + 1) → Fin M) (p : Nat) :
    relEvalSigma0b (tableOracle (M + 1) M f) (consEnv p (fun _ : Fin 1 => M)) phpBody = true →
    isTableCollision (M + 1) M f (decodeRowPair M p) = true := by
  intro hsat
  have hrel := (relEvalSigma0b_iff_relSat (tableOracle (M + 1) M f)
    (consEnv p (fun _ : Fin 1 => M)) (by rfl : IsRelSigma0b phpBody = true)).mp hsat
  simp only [phpBody, RelSat] at hrel
  set i := evalRelTerm (tableOracle (M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
    (maxRowGet0 (.var 1) (.var 0))
  set j := evalRelTerm (tableOracle (M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
    (maxRowGet1 (.var 1) (.var 0))
  have hiEq : i = (decodeRowPair M p).1 := maxRowGet0_oracle_irrel _ (fun _ => 0) M p
  have hjEq : j = (decodeRowPair M p).2 := maxRowGet1_oracle_irrel _ (fun _ => 0) M p
  rcases hrel with hzero | (⟨hi, hfi⟩ | ⟨hi, hj, hne, hfeq⟩)
  · exact False.elim ((Nat.ne_of_gt hM) hzero)
  · have hiLt : i < M + 1 := by change i ≤ M at hi; omega
    have hltM : evalRelTerm (tableOracle (M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
        (relOracleTerm (.var 1) (maxRowGet0 (.var 1) (.var 0))) < M := by
      change Nat.min (tableOracle (M + 1) M f i) M < M
      simp only [tableOracle, hiLt, ↓reduceDIte]
      exact Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (f ⟨i, hiLt⟩).isLt
    change evalRelTerm (tableOracle (M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
        (relOracleTerm (.var 1) (maxRowGet0 (.var 1) (.var 0))) = M at hfi
    omega
  · have hiLt : i < M + 1 := by change i ≤ M at hi; omega
    have hjLt : j < M + 1 := by change j ≤ M at hj; omega
    have hfi : evalRelTerm (tableOracle (M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
        (relOracleTerm (.var 1) (maxRowGet0 (.var 1) (.var 0))) = (f ⟨i, hiLt⟩).val := by
      change Nat.min (tableOracle (M + 1) M f i) M = (f ⟨i, hiLt⟩).val
      simp only [tableOracle, hiLt, ↓reduceDIte]
      exact Nat.min_eq_left (Nat.le_of_lt (f ⟨i, hiLt⟩).isLt)
    have hfj : evalRelTerm (tableOracle (M + 1) M f) (consEnv p (fun _ : Fin 1 => M))
        (relOracleTerm (.var 1) (maxRowGet1 (.var 1) (.var 0))) = (f ⟨j, hjLt⟩).val := by
      change Nat.min (tableOracle (M + 1) M f j) M = (f ⟨j, hjLt⟩).val
      simp only [tableOracle, hjLt, ↓reduceDIte]
      exact Nat.min_eq_left (Nat.le_of_lt (f ⟨j, hjLt⟩).isLt)
    have hfValEq : (f ⟨i, hiLt⟩).val = (f ⟨j, hjLt⟩).val := by rw [← hfi, ← hfj]; exact hfeq
    have hpair : decodeRowPair M p = (i, j) := Prod.ext hiEq.symm hjEq.symm
    rw [hpair]
    simp only [isTableCollision, hiLt, hjLt, ↓reduceDIte, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hne, Fin.ext hfValEq⟩

/-- **Quantitative Forcing Failure of `PHP(α)` in `K(F_php)` (`kf_random_oracle_fails_php`):**
For every `β ∈ F_php`, the collision probability over uniform `ω ∈ phpSampleSpace_n` is at most
`poly(n) / 2^n` (negligible), so `K(F_php) ⊭ PHP(α)`. -/
theorem kf_random_oracle_fails_php :
    (∀ β : RV phpSampleSpace.toSampleSpaceSeq, F_php.mem β →
      Negligible (relBvEval phpBody (consRV β (fun _ => phpParamRV)))) ∧
    ¬ RelForcesBoundedExists F_php (maxRowBound (.var 0)) phpBody (fun _ => phpParamRV) := by
  have hEach : ∀ β : RV phpSampleSpace.toSampleSpaceSeq, F_php.mem β →
      Negligible (relBvEval phpBody (consRV β (fun _ => phpParamRV))) := by
    intro β hβ
    rcases hβ with ⟨f, hf⟩
    let qShift : PolyBound := (relQueryPoly f).comp ⟨2, 1, by omega⟩
    let qSq : PolyBound := (qShift.mul qShift).add (PolyBound.const 1)
    refine negligible_of_poly_over_exp qSq 0 (fun n _ => ?_)
    let M := 2 ^ (n + 1)
    let D := M + 1
    let d := (relQueryPoly f).eval (maxBitLen (fun _ : Fin 1 => M))
    let T := compileRelPV1Tree f (fun _ => M)
    have hspec := compileRelPV1Tree_spec f (fun _ => M)
    have hMbl : maxBitLen (fun _ : Fin 1 => M) = n + 2 := by
      rw [maxBitLen_singleton]; exact bitLen_two_pow_succ (n + 1)
    have hdLe : d ≤ qShift.eval n := by
      dsimp only [d, qShift]; rw [hMbl]
      have hlin : n + 2 ≤ (⟨2, 1, by omega⟩ : PolyBound).eval n := by simp [PolyBound.eval]; omega
      exact Nat.le_trans ((relQueryPoly f).eval_mono hlin) (PolyBound.le_eval_comp _ _ n)
    have hdSq : d * d + 1 ≤ qSq.eval n := by
      have h1 : d * d ≤ (qShift.mul qShift).eval n := by
        rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hdLe hdLe
      have h2 : 1 ≤ (PolyBound.const 1).eval n := PolyBound.eval_pos _ _
      exact Nat.le_trans (Nat.add_le_add h1 h2) (PolyBound.le_eval_add _ _ n)
    have hcount :
        errorCount (relBvEval phpBody (consRV β (fun _ => phpParamRV))) n ≤
          countTable (fun tbl : Fin D → Fin M =>
            isTableCollision D M tbl (decodeRowPair M (T.run (tableOracle D M tbl)))) := by
      rw [← countFin_decodeTable (Nat.two_pow_pos (n + 1))]
      apply countFin_mono; intro ω hω
      dsimp only [relBvEval] at hω; rw [consRV_eval_eq] at hω
      have hβω : β n ω = T.run (tableOracle D M (decodeTable (Nat.two_pow_pos (n + 1)) ω)) := by
        rw [hf n ω, ← compileRelPV1Tree_run]; rfl
      have hcol := relEval_phpBody_implies_collision M (Nat.two_pow_pos (n + 1))
        (decodeTable (Nat.two_pow_pos (n + 1)) ω) (β n ω) hω
      rwa [hβω] at hcol
    have hbday := oracleDTree_birthday_collision_bound D M d (decodeRowPair M) T hspec.2
    have hpow2 : 2 ^ n ≤ M := Nat.pow_le_pow_right (by omega) (Nat.le_succ n)
    calc errorCount (relBvEval phpBody (consRV β (fun _ => phpParamRV))) n * 2 ^ n
        ≤ errorCount (relBvEval phpBody (consRV β (fun _ => phpParamRV))) n * M :=
          Nat.mul_le_mul_left _ hpow2
      _ ≤ countTable (fun tbl : Fin D → Fin M =>
            isTableCollision D M tbl (decodeRowPair M (T.run (tableOracle D M tbl)))) * M :=
          Nat.mul_le_mul_right M hcount
      _ ≤ (d * d + 1) * M ^ D := hbday
      _ = phpSampleSpace.size n * (d * d + 1) := Nat.mul_comm _ _
      _ ≤ phpSampleSpace.size n * qSq.eval n := Nat.mul_le_mul_left _ hdSq
  refine ⟨hEach, ?_⟩
  rintro ⟨β, hβ, hfailNeg⟩
  have hTop : Negligible (Event.top phpSampleSpace.toSampleSpaceSeq) := by
    refine negligible_subset (fun n ω _ => ?_) (negligible_union (hEach β hβ) hfailNeg)
    simp only [Event.union, Bool.or_eq_true]
    cases hb : relBvEval phpBody (consRV β (fun _ => phpParamRV)) n ω with
    | true => exact Or.inl rfl
    | false => exact Or.inr (by simp)
  exact not_negligible_true phpSampleSpace.toSampleSpaceSeq hTop

/-- **Random-Variable Forcing Unprovability of `PHP(α)` (`kf_s12Alpha_unprovable_php`):**
Direct Boolean-valued forcing proof that `PV₁(α)` and `S¹₂(α)` cannot prove `PHP(α)`. -/
theorem kf_s12Alpha_unprovable_php :
    (¬ Nonempty (PV1AlphaProof 1 [] [phpForm])) ∧
    (¬ Nonempty (PV1AlphaSeqProof 1 [] [phpForm])) ∧
    (¬ Nonempty (S12AlphaProof 1 [] [phpForm])) :=
  kf_countermodel_implies_unprovable (maxRowBound (.var 0)) phpBody rfl
    ⟨phpSampleSpace, F_php, fun _ => phpParamRV,
      fun _ => paramRV_mem_F_polyQuery _ _, kf_random_oracle_fails_php.2⟩

/-- Uniform random-generator sample space `Ω_dwphp(n)` of maps
`Fin (2^(n+2)) → Fin (2 * 2^(n+2))` (`N → 2 * N`). -/
def dwphpSampleSpace : RelSampleSpaceSeq :=
  tableSampleSpace (fun n => 2 ^ (n + 2)) (fun n => 2 * 2 ^ (n + 2))
    (fun n => by have := Nat.two_pow_pos (n + 2); omega)

/-- Stage parameter `N_n = 2 ^ (n + 2)` for `dwphpSampleSpace`. -/
def dwphpParamRV : RV dwphpSampleSpace.toSampleSpaceSeq :=
  fun n _ => 2 ^ (n + 2)

/-- The `poly(n)`-query random-variable family `F_dwphp` over `dwphpSampleSpace`. -/
def F_dwphp : RelRVFamily dwphpSampleSpace := F_polyQuery dwphpSampleSpace dwphpParamRV

/-- Syntactic `Σ₀ᵇ(α)` body asserting `x < N ∧ min (α x) (2 * N) = 0` (preimage of target `0`). -/
def dwphpPreimageBody : RelBussForm 2 :=
  let tN : RelPV1Term 2 := .var 1
  let x : RelPV1Term 2 := .var 0
  .conj (.le (relSuccTerm x) tN) (.eq (relOracleTerm (relS0Term tN) x) relZeroTerm)

/-- Syntactic `∀Σ₁ᵇ(α)` surjectivity/preimage search schema `∃ x ≤ N, x < N ∧ α(x) = 0`. -/
def dwphpPreimageForm : RelBussForm 1 :=
  .exB (.var 0) dwphpPreimageBody

/-- Syntactic `Σ₀ᵇ(α)` body of Dual WPHP (`var 0 = x`, `var 1 = y`, `var 2 = N`):
`y < 2*N ∧ (x < N → min (α x) (2*N) ≠ y)`. -/
def dwphpNonRangeBody : RelBussForm 3 :=
  let tN : RelPV1Term 3 := .var 2
  let y : RelPV1Term 3 := .var 1
  let x : RelPV1Term 3 := .var 0
  .conj (.le (relSuccTerm y) (relS0Term tN))
    (.impl (.le (relSuccTerm x) tN) (.neg (.eq (relOracleTerm (relS0Term tN) x) y)))

/-- Syntactic `∀Σ₂ᵇ(α)` Dual Weak Pigeonhole Principle `dWPHP(α, N)`:
`∃ y ≤ 2*N, ∀ x ≤ N, y < 2*N ∧ (x < N → α(x) ≠ y)`. -/
def dwphpForm : RelBussForm 1 :=
  .exB (relS0Term (.var 0)) (.allB (weakenRelTerm (.var 0)) dwphpNonRangeBody)

/-- **Quantitative Preimage-Search Forcing Failure (`kf_random_oracle_fails_dwphp_preimage`):**
For every `β ∈ F_dwphp`, the probability over uniform `g : Fin N → Fin (2*N)` that `β(g)` outputs
a preimage `x < N` with `g(x) = 0` is at most `poly(n) / 2^n` (negligible), so
`K(F_dwphp) ⊭ dwphpPreimageForm`. -/
theorem kf_random_oracle_fails_dwphp_preimage :
    (∀ β : RV dwphpSampleSpace.toSampleSpaceSeq, F_dwphp.mem β →
      (∃ p : PolyBound, ∀ n : Nat,
        errorCount (relBvEval dwphpPreimageBody (consRV β (fun _ => dwphpParamRV))) n * 2 ^ n ≤
          dwphpSampleSpace.size n * p.eval n) ∧
      Negligible (relBvEval dwphpPreimageBody (consRV β (fun _ => dwphpParamRV)))) ∧
    ¬ RelForcesBoundedExists F_dwphp (.var 0) dwphpPreimageBody (fun _ => dwphpParamRV) := by
  have hEach : ∀ β : RV dwphpSampleSpace.toSampleSpaceSeq, F_dwphp.mem β →
      (∃ p : PolyBound, ∀ n : Nat,
        errorCount (relBvEval dwphpPreimageBody (consRV β (fun _ => dwphpParamRV))) n * 2 ^ n ≤
          dwphpSampleSpace.size n * p.eval n) ∧
      Negligible (relBvEval dwphpPreimageBody (consRV β (fun _ => dwphpParamRV))) := by
    intro β hβ
    rcases hβ with ⟨f, hf⟩
    let qShift : PolyBound := (relQueryPoly f).comp ⟨3, 1, by omega⟩
    let qPlus : PolyBound := qShift.add (PolyBound.const 1)
    have hbound : ∀ n : Nat,
        errorCount (relBvEval dwphpPreimageBody (consRV β (fun _ => dwphpParamRV))) n * 2 ^ n ≤
          dwphpSampleSpace.size n * qPlus.eval n := by
      intro n
      let N := 2 ^ (n + 2)
      let M := 2 * N
      have hMpos : 0 < M := by have := Nat.two_pow_pos (n + 2); omega
      let b0 : Fin M := ⟨0, hMpos⟩
      let d := (relQueryPoly f).eval (maxBitLen (fun _ : Fin 1 => N))
      let T := compileRelPV1Tree f (fun _ => N)
      have hspec := compileRelPV1Tree_spec f (fun _ => N)
      have hNbl : maxBitLen (fun _ : Fin 1 => N) = n + 3 := by
        rw [maxBitLen_singleton]; exact bitLen_two_pow_succ (n + 2)
      have hdLe : d + 1 ≤ qPlus.eval n := by
        have hlin : n + 3 ≤ (⟨3, 1, by omega⟩ : PolyBound).eval n := by simp [PolyBound.eval]; omega
        have h1 : d ≤ qShift.eval n := by
          dsimp only [d, qShift]; rw [hNbl]
          exact Nat.le_trans ((relQueryPoly f).eval_mono hlin) (PolyBound.le_eval_comp _ _ n)
        have h2 : 1 ≤ (PolyBound.const 1).eval n := PolyBound.eval_pos _ _
        exact Nat.le_trans (Nat.add_le_add h1 h2) (PolyBound.le_eval_add _ _ n)
      have hcount :
          errorCount (relBvEval dwphpPreimageBody (consRV β (fun _ => dwphpParamRV))) n ≤
            countTable (fun tbl : Fin N → Fin M =>
              isTablePreimage N M b0 tbl (T.run (tableOracle N M tbl))) := by
        rw [← countFin_decodeTable hMpos]
        apply countFin_mono; intro ω hω
        dsimp only [relBvEval] at hω; rw [consRV_eval_eq] at hω
        have hsat := (relEvalSigma0b_iff_relSat (dwphpSampleSpace.oracleAt n ω)
          (consEnv (β n ω) (fun _ => N)) (by rfl : IsRelSigma0b dwphpPreimageBody = true)).mp hω
        simp only [dwphpPreimageBody, RelSat] at hsat
        have hxLt : β n ω < N := by
          have h1 := hsat.1
          simp only [evalRelTerm_succ, evalRelTerm] at h1
          have h0c : consEnv (β n ω) (fun _ : Fin 1 => N) 0 = β n ω := rfl
          have h1c : consEnv (β n ω) (fun _ : Fin 1 => N) 1 = N := rfl
          rw [h0c, h1c] at h1
          omega
        have hβω : β n ω = T.run (tableOracle N M (decodeTable hMpos ω)) := by
          rw [hf n ω, ← compileRelPV1Tree_run]; rfl
        have hval0 : (decodeTable hMpos ω ⟨β n ω, hxLt⟩).val = 0 := by
          have h2 := hsat.2
          change Nat.min (tableOracle N M (decodeTable hMpos ω) (β n ω)) (2 * N) = 0 at h2
          simp only [tableOracle, hxLt, ↓reduceDIte] at h2
          have hlt2N : (decodeTable hMpos ω ⟨β n ω, hxLt⟩).val < 2 * N :=
            (decodeTable hMpos ω ⟨β n ω, hxLt⟩).isLt
          have hmin : Nat.min (decodeTable hMpos ω ⟨β n ω, hxLt⟩).val (2 * N) =
              (decodeTable hMpos ω ⟨β n ω, hxLt⟩).val := Nat.min_eq_left (Nat.le_of_lt hlt2N)
          omega
        rw [← hβω]
        simp only [isTablePreimage, hxLt, ↓reduceDIte, decide_eq_true_eq]
        exact Fin.ext hval0
      have hpre := oracleDTree_preimage_bound N M d b0 T hspec.2
      have hpow2 : 2 ^ n ≤ M := by
        have h1 : 2 ^ n ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      calc errorCount (relBvEval dwphpPreimageBody (consRV β (fun _ => dwphpParamRV))) n * 2 ^ n
          ≤ errorCount (relBvEval dwphpPreimageBody (consRV β (fun _ => dwphpParamRV))) n * M :=
            Nat.mul_le_mul_left _ hpow2
        _ ≤ countTable (fun tbl : Fin N → Fin M =>
              isTablePreimage N M b0 tbl (T.run (tableOracle N M tbl))) * M :=
            Nat.mul_le_mul_right M hcount
        _ ≤ (d + 1) * M ^ N := hpre
        _ = dwphpSampleSpace.size n * (d + 1) := Nat.mul_comm _ _
        _ ≤ dwphpSampleSpace.size n * qPlus.eval n := Nat.mul_le_mul_left _ hdLe
    exact ⟨⟨qPlus, hbound⟩, negligible_of_poly_over_exp qPlus 0 (fun n _ => hbound n)⟩
  refine ⟨hEach, ?_⟩
  rintro ⟨β, hβ, hfailNeg⟩
  have hTop : Negligible (Event.top dwphpSampleSpace.toSampleSpaceSeq) := by
    refine negligible_subset (fun n ω _ => ?_) (negligible_union (hEach β hβ).2 hfailNeg)
    simp only [Event.union, Bool.or_eq_true]
    cases hb : relBvEval dwphpPreimageBody (consRV β (fun _ => dwphpParamRV)) n ω with
    | true => exact Or.inl rfl
    | false => exact Or.inr (by simp)
  exact not_negligible_true dwphpSampleSpace.toSampleSpaceSeq hTop

/-- **Random-Variable Forcing Unprovability of Surjectivity / Preimage Search
(`kf_s12Alpha_unprovable_dwphp_preimage`):**
`PV₁(α)` and `S¹₂(α)` cannot prove `dwphpPreimageForm`. -/
theorem kf_s12Alpha_unprovable_dwphp_preimage :
    (¬ Nonempty (PV1AlphaProof 1 [] [dwphpPreimageForm])) ∧
    (¬ Nonempty (PV1AlphaSeqProof 1 [] [dwphpPreimageForm])) ∧
    (¬ Nonempty (S12AlphaProof 1 [] [dwphpPreimageForm])) :=
  kf_countermodel_implies_unprovable (.var 0) dwphpPreimageBody rfl
    ⟨dwphpSampleSpace, F_dwphp, fun _ => dwphpParamRV,
      fun _ => paramRV_mem_F_polyQuery _ _, kf_random_oracle_fails_dwphp_preimage.2⟩

/-- Event on `dwphpSampleSpace` asserting that `β(ω)` outputs a valid Dual WPHP non-range witness
`y < 2*N` avoiding the entire image of `ω : Fin N → Fin (2*N)`. -/
def dwphpWitnessEvent (β : RV dwphpSampleSpace.toSampleSpaceSeq) :
    Event dwphpSampleSpace.toSampleSpaceSeq :=
  fun n ω =>
    isNonRangeWitness
      (decodeTable (D := 2 ^ (n + 2)) (M := 2 * 2 ^ (n + 2))
        (by have := Nat.two_pow_pos (n + 2); omega) ω)
      (β n ω)

/-- **Quantitative Forcing Failure of Dual WPHP (`kf_random_oracle_fails_dwphp`):**
For EVERY `β ∈ F_dwphp`, for all sufficiently large stages `n`, `β` succeeds in witnessing
`dWPHP(α)` (`y < 2*N ∧ ∀ x < N, α(x) ≠ y`) on at most `4 / 5` of `Ω_n`, so its failure event
has probability at least `1 / 5` and is therefore **NON-NEGLIGIBLE** (`¬ CoNegligible`).
Hence no `β ∈ F_dwphp` forces `dWPHP(α)` in `K(F_dwphp)`! -/
theorem kf_random_oracle_fails_dwphp :
    ∀ β : RV dwphpSampleSpace.toSampleSpaceSeq, F_dwphp.mem β →
      (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n →
        5 * errorCount (dwphpWitnessEvent β) n ≤ 4 * dwphpSampleSpace.size n) ∧
      ¬ CoNegligible (dwphpWitnessEvent β) := by
  intro β hβ
  rcases hβ with ⟨f, hf⟩
  let qShift : PolyBound := (relQueryPoly f).comp ⟨3, 1, by omega⟩
  let q2 : PolyBound := qShift.mul (PolyBound.const 2)
  obtain ⟨N₀, hN₀⟩ := poly_le_two_pow_eventually q2
  have hfourFifths : ∀ n : Nat, N₀ ≤ n →
      5 * errorCount (dwphpWitnessEvent β) n ≤ 4 * dwphpSampleSpace.size n := by
    intro n hn
    let N := 2 ^ (n + 2)
    have hMpos : 0 < 2 * N := by have := Nat.two_pow_pos (n + 2); omega
    let d := (relQueryPoly f).eval (maxBitLen (fun _ : Fin 1 => N))
    let T := compileRelPV1Tree f (fun _ => N)
    have hspec := compileRelPV1Tree_spec f (fun _ => N)
    have hNbl : maxBitLen (fun _ : Fin 1 => N) = n + 3 := by
      rw [maxBitLen_singleton]; exact bitLen_two_pow_succ (n + 2)
    have hbud : 2 * d ≤ N := by
      have hlin : n + 3 ≤ (⟨3, 1, by omega⟩ : PolyBound).eval n := by simp [PolyBound.eval]; omega
      have hd1 : d ≤ qShift.eval n := by
        dsimp only [d, qShift]; rw [hNbl]
        exact Nat.le_trans ((relQueryPoly f).eval_mono hlin) (PolyBound.le_eval_comp _ _ n)
      have h2d : 2 * d ≤ q2.eval n := by
        dsimp only [q2]; rw [PolyBound.eval_mul]
        have hc2 : 2 ≤ (PolyBound.const 2).eval n := by simp [PolyBound.eval_const]
        calc 2 * d = d * 2 := Nat.mul_comm 2 d
          _ ≤ qShift.eval n * (PolyBound.const 2).eval n := Nat.mul_le_mul hd1 hc2
      have hpow : 2 ^ n ≤ N := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.le_trans h2d (Nat.le_trans (hN₀ n hn) hpow)
    have hcnt : errorCount (dwphpWitnessEvent β) n =
        countTable (fun tbl : Fin N → Fin (2 * N) =>
          isNonRangeWitness tbl (T.run (tableOracle N (2 * N) tbl))) := by
      rw [← countFin_decodeTable hMpos]
      apply countFin_eq_of_ext; intro ω
      dsimp only [dwphpWitnessEvent]
      have hβω : β n ω = T.run (tableOracle N (2 * N) (decodeTable hMpos ω)) := by
        rw [hf n ω, ← compileRelPV1Tree_run]; rfl
      rw [hβω]
    rw [hcnt]
    exact oracleDTree_dwphp_failure_bound N d (Nat.two_pow_pos (n + 2)) hbud T hspec.2
  refine ⟨⟨N₀, hfourFifths⟩, fun hCoNeg => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hCoNeg 3
  let n := Nat.max N₀ N₁
  have h1 := hfourFifths n (Nat.le_max_left _ _)
  have h2 := hN₁ n (Nat.le_max_right _ _)
  have hcompl := countFin_compl (dwphpWitnessEvent β n)
  have hszPos := dwphpSampleSpace.size_pos n
  -- `errorCount (compl E) n = size n - errorCount E n ≥ size n / 5`, yet `errorCount (compl E) n * 8 ≤ size n`.
  have h8 : 8 ≤ (n + 2) ^ 3 := by
    have : 2 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hfail8 : errorCount (Event.compl (dwphpWitnessEvent β)) n * 8 ≤ dwphpSampleSpace.size n :=
    Nat.le_trans (Nat.mul_le_mul_left _ h8) h2
  have hcompEq : errorCount (Event.compl (dwphpWitnessEvent β)) n +
      errorCount (dwphpWitnessEvent β) n = dwphpSampleSpace.size n := hcompl
  omega

/-! ## Section 4: Student–Teacher Forcing, Ultrafilter Quotient `K(F)/U`, Łoś's Theorem & Synthesis -/

/-- **Krajíček Student–Teacher Forcing in `K(F)` (`krajicek_rel_kpt_student_teacher_forcing`):**
Every `PV1AlphaSeqProof` (and `PV1AlphaProof`) of a `∀Σ₂ᵇ(α)` formula `∃y ≤ t, ∀z ≤ s, φ(x, y, z)`
yields a finite list `ws` of `RelPV1Func` student moves such that at EVERY sample point `(n, ω)` in
every `RelRVFamily Ω`, `KPTListWins` holds with zero error and every student response stays in `F`. -/
theorem krajicek_rel_kpt_student_teacher_forcing {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω)
    {ctx : Nat} (t : RelPV1Term ctx) (s : RelPV1Term (ctx + 1)) (φ : RelBussForm (ctx + 2))
    (hφ0 : IsRelSigma0b φ = true) (π : PV1AlphaSeqProof ctx [] [.exB t (.allB s φ)])
    {ρ : Fin ctx → RV Ω.toSampleSpaceSeq} (hρ : RelEnvIn F ρ) :
    ∃ ws : List (RelPV1Func (ctx + 1)),
      (∀ w ∈ ws, ∀ hRV : RV Ω.toSampleSpaceSeq, F.mem hRV →
        F.mem (fun n ω => evalRelPV1 (Ω.oracleAt n ω) w (consEnv (hRV n ω) (fun i => ρ i n ω)))) ∧
      (∀ (n : Nat) (ω : Fin (Ω.size n)),
        KPTListWins (Ω.oracleAt n ω) (fun i => ρ i n ω) t s φ ws []) := by
  rcases pv1Alpha_kpt_witnessing_seq t s φ hφ0 π with ⟨ws, hws⟩
  refine ⟨ws, fun w _ hRV hhRV => ?_, fun n ω => hws (Ω.oracleAt n ω) (fun i => ρ i n ω)⟩
  have hcl := F.relPV1_closed w (consRV hRV ρ) (relEnvIn_consRV hhRV hρ)
  have heq : (fun n ω => evalRelPV1 (Ω.oracleAt n ω) w (fun i => consRV hRV ρ i n ω)) =
      (fun n ω => evalRelPV1 (Ω.oracleAt n ω) w (consEnv (hRV n ω) (fun i => ρ i n ω))) := by
    funext n ω; rw [consRV_eval_eq]
  rwa [heq] at hcl

/-! ### Section 4A: Non-Principal Co-Negligible Ultrafilter Existence (Self-Contained Lewin–Zorn) -/

/-- A proper filter on `Event Ω` extending `CoNegligible`. -/
structure KFProperFilter (Ω : SampleSpaceSeq) where
  -- Filter membership `E ∈ G`.
  mem : Event Ω → Prop
  -- Top belongs to `G`.
  top_mem : mem (Event.top Ω)
  -- Bottom does not belong to `G` (properness).
  bot_not_mem : ¬ mem (Event.bot Ω)
  -- Closure under binary intersection.
  inter_mem : ∀ {E₁ E₂ : Event Ω}, mem E₁ → mem E₂ → mem (Event.inter E₁ E₂)
  -- Upward closure under pointwise inclusion.
  superset_mem : ∀ {E₁ E₂ : Event Ω}, Event.sub E₁ E₂ → mem E₁ → mem E₂
  -- Contains every co-negligible event.
  extends_coNegligible : ∀ {E : Event Ω}, CoNegligible E → mem E

/-- An ultrafilter on `Event Ω` extending the co-negligible filter `CoNegligible`. -/
structure KFUltFilter (Ω : SampleSpaceSeq) extends KFProperFilter Ω where
  -- Ultrafilter maximality: every event or its complement belongs to `U`.
  ultra : ∀ E : Event Ω, mem E ∨ mem (Event.compl E)

/-- Extensionality for `KFProperFilter`. -/
theorem KFProperFilter.ext {Ω : SampleSpaceSeq} {G₁ G₂ : KFProperFilter Ω}
    (h : ∀ E, G₁.mem E ↔ G₂.mem E) : G₁ = G₂ := by
  cases G₁; cases G₂
  have hm : _ = _ := funext fun E => propext (h E)
  subst hm; rfl

/-- The base co-negligible proper filter on `Event Ω`. -/
def coNegligibleFilter (Ω : SampleSpaceSeq) : KFProperFilter Ω where
  mem := CoNegligible
  top_mem := coNegligible_top Ω
  bot_not_mem := not_coNegligible_bot Ω
  inter_mem := coNegligible_inter
  superset_mem := coNegligible_superset
  extends_coNegligible := fun h => h

private def fltLe {Ω : SampleSpaceSeq} (G₁ G₂ : KFProperFilter Ω) : Prop :=
  ∀ E, G₁.mem E → G₂.mem E

private def fltLt {Ω : SampleSpaceSeq} (G₁ G₂ : KFProperFilter Ω) : Prop :=
  fltLe G₁ G₂ ∧ G₁ ≠ G₂

private def IsChain {Ω : SampleSpaceSeq} (C : KFProperFilter Ω → Prop) : Prop :=
  ∀ G₁ G₂, C G₁ → C G₂ → fltLe G₁ G₂ ∨ fltLe G₂ G₁

open Classical in
private noncomputable def chainUB {Ω : SampleSpaceSeq} (C : KFProperFilter Ω → Prop)
    (hC : IsChain C) : KFProperFilter Ω :=
  if hne : ∃ G, C G then
    { mem := fun E => ∃ G, C G ∧ G.mem E
      top_mem := let ⟨G, hG⟩ := hne; ⟨G, hG, G.top_mem⟩
      bot_not_mem := fun ⟨G, _, hbot⟩ => G.bot_not_mem hbot
      inter_mem := fun ⟨G₁, h1, hm1⟩ ⟨G₂, h2, hm2⟩ =>
        match hC G₁ G₂ h1 h2 with
        | Or.inl hle => ⟨G₂, h2, G₂.inter_mem (hle _ hm1) hm2⟩
        | Or.inr hle => ⟨G₁, h1, G₁.inter_mem hm1 (hle _ hm2)⟩
      superset_mem := fun hsub ⟨G, hG, hm⟩ => ⟨G, hG, G.superset_mem hsub hm⟩
      extends_coNegligible := fun hc =>
        let ⟨G, hG⟩ := hne; ⟨G, hG, G.extends_coNegligible hc⟩ }
  else
    coNegligibleFilter Ω

private theorem le_chainUB {Ω : SampleSpaceSeq} {C : KFProperFilter Ω → Prop}
    (hC : IsChain C) {G : KFProperFilter Ω} (hG : C G) :
    fltLe G (chainUB C hC) := by
  intro E hE
  have hne : ∃ G', C G' := ⟨G, hG⟩
  simp only [chainUB, hne, ↓reduceDIte]
  exact ⟨G, hG, hE⟩

private theorem fltLe_antisymm {Ω : SampleSpaceSeq} {G₁ G₂ : KFProperFilter Ω}
    (h12 : fltLe G₁ G₂) (h21 : fltLe G₂ G₁) : G₁ = G₂ :=
  KFProperFilter.ext fun E => ⟨h12 E, h21 E⟩

private theorem fltLe_trans {Ω : SampleSpaceSeq} {G₁ G₂ G₃ : KFProperFilter Ω}
    (h12 : fltLe G₁ G₂) (h23 : fltLe G₂ G₃) : fltLe G₁ G₃ :=
  fun E h => h23 E (h12 E h)

open Classical in
/-- Self-contained Lewin (1991) Zorn proof establishing existence of a maximal proper filter
extending `CoNegligible`. -/
private theorem exists_maximal_proper_filter (Ω : SampleSpaceSeq) :
    ∃ U : KFProperFilter Ω, ∀ G : KFProperFilter Ω, fltLe U G → G = U := by
  apply Classical.byContradiction
  intro hNoMax
  have hStrict : ∀ G : KFProperFilter Ω, ∃ G' : KFProperFilter Ω, fltLt G G' := by
    intro G
    apply Classical.byContradiction; intro hNone
    apply hNoMax
    refine ⟨G, fun G' hle => ?_⟩
    apply Classical.byContradiction; intro hne
    exact hNone ⟨G', hle, fun h => hne h.symm⟩
  let step : KFProperFilter Ω → KFProperFilter Ω := fun G => Classical.choose (hStrict G)
  have hstep : ∀ G, fltLt G (step G) := fun G => Classical.choose_spec (hStrict G)
  let nextOf : (KFProperFilter Ω → Prop) → KFProperFilter Ω :=
    fun C => if hC : IsChain C then step (chainUB C hC) else coNegligibleFilter Ω
  have hnext_gt : ∀ (C : KFProperFilter Ω → Prop) (hC : IsChain C) (G : KFProperFilter Ω),
      C G → fltLt G (nextOf C) := by
    intro C hC G hG
    simp only [nextOf, hC, ↓reduceDIte]
    have hle := le_chainUB hC hG
    have hs := hstep (chainUB C hC)
    exact ⟨fltLe_trans hle hs.1, fun heq =>
      hs.2 (fltLe_antisymm hs.1 (by rw [← heq]; exact hle))⟩
  -- A subset `A` is a Lewin good well-ordered chain if every nonempty subset has a `<`-least
  -- element and every `x ∈ A` satisfies `x = nextOf {y ∈ A | y < x}`.
  let Good (A : KFProperFilter Ω → Prop) : Prop :=
    (∀ S : KFProperFilter Ω → Prop, (∀ x, S x → A x) → (∃ x, S x) →
      ∃ m, S m ∧ ∀ y, S y → fltLe m y) ∧
    (∀ x, A x → x = nextOf (fun y => A y ∧ fltLt y x))
  have hGood_chain : ∀ {A}, Good A → IsChain A := by
    intro A hA G₁ G₂ h1 h2
    obtain ⟨m, hm, hleast⟩ := hA.1 (fun x => x = G₁ ∨ x = G₂)
      (fun x hx => by rcases hx with rfl | rfl <;> assumption) ⟨G₁, Or.inl rfl⟩
    rcases hm with rfl | rfl
    · exact Or.inl (hleast G₂ (Or.inr rfl))
    · exact Or.inr (hleast G₁ (Or.inl rfl))
  -- Any two good sets are comparable as initial segments.
  have hGood_seg : ∀ {A B}, Good A → Good B →
      (∀ x, A x → B x ∧ ∀ y, fltLt y x → (A y ↔ B y)) ∨
      (∀ x, B x → A x ∧ ∀ y, fltLt y x → (B y ↔ A y)) := by
    intro A B hA hB
    let I : KFProperFilter Ω → Prop := fun x => A x ∧ B x ∧ ∀ y, fltLt y x → (A y ↔ B y)
    by_cases hAsub : ∀ x, A x → I x
    · exact Or.inl (fun x hx => ⟨(hAsub x hx).2.1, (hAsub x hx).2.2⟩)
    · by_cases hBsub : ∀ x, B x → I x
      · exact Or.inr (fun x hx =>
          ⟨(hBsub x hx).1, fun y hy => ((hBsub x hx).2.2 y hy).symm⟩)
      · exfalso
        have hAne : ∃ x, A x ∧ ¬ I x := by
          apply Classical.byContradiction; intro h
          exact hAsub fun x hx => Classical.byContradiction fun hni => h ⟨x, hx, hni⟩
        have hBne : ∃ x, B x ∧ ¬ I x := by
          apply Classical.byContradiction; intro h
          exact hBsub fun x hx => Classical.byContradiction fun hni => h ⟨x, hx, hni⟩
        obtain ⟨a, ⟨haA, haNI⟩, haMin⟩ := hA.1 (fun x => A x ∧ ¬ I x) (fun _ h => h.1) hAne
        obtain ⟨b, ⟨hbB, hbNI⟩, hbMin⟩ := hB.1 (fun x => B x ∧ ¬ I x) (fun _ h => h.1) hBne
        have hPredA : ∀ y, A y ∧ fltLt y a ↔ I y := by
          intro y
          constructor
          · rintro ⟨hyA, hylt⟩
            apply Classical.byContradiction; intro hni
            have hle := haMin y ⟨hyA, hni⟩
            exact hylt.2 (fltLe_antisymm hylt.1 hle)
          · intro hyI
            have hle : fltLe y a := by
              rcases hGood_chain hA y a hyI.1 haA with h1 | h2
              · exact h1
              · exfalso; apply haNI
                by_cases heq : y = a
                · subst heq; exact hyI
                · exact ⟨haA, (hyI.2.2 a ⟨h2, fun h => heq h.symm⟩).mp haA,
                    fun z hz => hyI.2.2 z ⟨fltLe_trans hz.1 h2, fun hza => by
                      have := fltLe_antisymm hz.1 (fltLe_trans h2 (by rw [hza]; exact fun _ h => h))
                      exact hz.2 this⟩⟩
            exact ⟨hyI.1, hle, fun heq => haNI (heq ▸ hyI)⟩
        have hPredB : ∀ y, B y ∧ fltLt y b ↔ I y := by
          intro y
          constructor
          · rintro ⟨hyB, hylt⟩
            apply Classical.byContradiction; intro hni
            have hle := hbMin y ⟨hyB, hni⟩
            exact hylt.2 (fltLe_antisymm hylt.1 hle)
          · intro hyI
            have hle : fltLe y b := by
              rcases hGood_chain hB y b hyI.2.1 hbB with h1 | h2
              · exact h1
              · exfalso; apply hbNI
                by_cases heq : y = b
                · subst heq; exact hyI
                · exact ⟨(hyI.2.2 b ⟨h2, fun h => heq h.symm⟩).mpr hbB, hbB,
                    fun z hz => hyI.2.2 z ⟨fltLe_trans hz.1 h2, fun hzb => by
                      have := fltLe_antisymm hz.1 (fltLe_trans h2 (by rw [hzb]; exact fun _ h => h))
                      exact hz.2 this⟩⟩
            exact ⟨hyI.2.1, hle, fun heq => hbNI (heq ▸ hyI)⟩
        have heqA : (fun y => A y ∧ fltLt y a) = I := funext fun y => propext (hPredA y)
        have heqB : (fun y => B y ∧ fltLt y b) = I := funext fun y => propext (hPredB y)
        have hab : a = b := by rw [hA.2 a haA, hB.2 b hbB, heqA, heqB]
        subst hab
        apply haNI
        exact ⟨haA, hbB, fun y hy => ⟨fun hyA => ((hPredB y).mpr ((hPredA y).mp ⟨hyA, hy⟩)).1,
          fun hyB => ((hPredA y).mpr ((hPredB y).mp ⟨hyB, hy⟩)).1⟩⟩
  -- Union `U` of all good sets is itself good.
  let U : KFProperFilter Ω → Prop := fun x => ∃ A, Good A ∧ A x
  have hU_init : ∀ {A x}, Good A → A x → ∀ y, fltLt y x → (U y ↔ A y) := by
    intro A x hA hxA y hyx
    constructor
    · rintro ⟨B, hB, hyB⟩
      rcases hGood_seg hA hB with hAB | hBA
      · exact ((hAB x hxA).2 y hyx).mpr hyB
      · exact (hBA y hyB).1
    · intro hyA; exact ⟨A, hA, hyA⟩
  have hU_good : Good U := by
    constructor
    · intro S hSU ⟨x₀, hx₀S⟩
      obtain ⟨A, hA, hx₀A⟩ := hSU x₀ hx₀S
      obtain ⟨m, ⟨hmS, hmA⟩, hmMin⟩ := hA.1 (fun x => S x ∧ A x) (fun _ h => h.2) ⟨x₀, hx₀S, hx₀A⟩
      refine ⟨m, hmS, fun y hyS => ?_⟩
      obtain ⟨B, hB, hyB⟩ := hSU y hyS
      rcases hGood_seg hA hB with hAB | hBA
      · rcases hGood_chain hB m y (hAB m hmA).1 hyB with hmy | hym
        · exact hmy
        · by_cases heq : y = m
          · subst heq; exact fun _ h => h
          · exact hmMin y ⟨hyS, ((hAB m hmA).2 y ⟨hym, heq⟩).mpr hyB⟩
      · exact hmMin y ⟨hyS, (hBA y hyB).1⟩
    · intro x ⟨A, hA, hxA⟩
      have heq : (fun y => U y ∧ fltLt y x) = (fun y => A y ∧ fltLt y x) :=
        funext fun y => propext ⟨fun ⟨hyU, hyx⟩ => ⟨(hU_init hA hxA y hyx).mp hyU, hyx⟩,
          fun ⟨hyA, hyx⟩ => ⟨(hU_init hA hxA y hyx).mpr hyA, hyx⟩⟩
      rw [heq]; exact hA.2 x hxA
  -- Extending `U` by `u := nextOf U` produces a larger good set, contradiction!
  have hU_chain : IsChain U := hGood_chain hU_good
  let u := nextOf U
  have hu_gt : ∀ y, U y → fltLt y u := fun y hy => hnext_gt U hU_chain y hy
  let U' : KFProperFilter Ω → Prop := fun x => U x ∨ x = u
  have hU'_good : Good U' := by
    constructor
    · intro S hSU' ⟨x₀, hx₀S⟩
      by_cases hUhit : ∃ x, S x ∧ U x
      · obtain ⟨m, ⟨hmS, hmU⟩, hmMin⟩ := hU_good.1 (fun x => S x ∧ U x) (fun _ h => h.2) hUhit
        refine ⟨m, hmS, fun y hyS => ?_⟩
        rcases hSU' y hyS with hyU | rfl
        · exact hmMin y ⟨hyS, hyU⟩
        · exact (hu_gt m hmU).1
      · refine ⟨u, ?_, fun y hyS => ?_⟩
        · rcases hSU' x₀ hx₀S with hxU | rfl
          · exact False.elim (hUhit ⟨x₀, hx₀S, hxU⟩)
          · exact hx₀S
        · rcases hSU' y hyS with hyU | rfl
          · exact False.elim (hUhit ⟨y, hyS, hyU⟩)
          · exact fun _ h => h
    · intro x hx
      rcases hx with hxU | rfl
      · have heq : (fun y => U' y ∧ fltLt y x) = (fun y => U y ∧ fltLt y x) := by
          funext y; apply propext; constructor
          · rintro ⟨hyU | rfl, hyx⟩
            · exact ⟨hyU, hyx⟩
            · have hxu := hu_gt x hxU
              exact False.elim (hxu.2 (fltLe_antisymm hxu.1 hyx.1))
          · rintro ⟨hyU, hyx⟩; exact ⟨Or.inl hyU, hyx⟩
        rw [heq]; exact hU_good.2 x hxU
      · have heq : (fun y => U' y ∧ fltLt y u) = U := by
          funext y; apply propext; constructor
          · rintro ⟨hyU | rfl, hyu⟩
            · exact hyU
            · exact False.elim (hyu.2 rfl)
          · intro hyU; exact ⟨Or.inl hyU, hu_gt y hyU⟩
        rw [heq]
  have hu_in_U : U u := ⟨U', hU'_good, Or.inr rfl⟩
  exact (hu_gt u hu_in_U).2 rfl

/-- **Unconditional Existence of a Co-Negligible Ultrafilter (`exists_kf_ultrafilter`):**
For every nonempty finite sample-space sequence `Ω`, there exists an ultrafilter `U : KFUltFilter Ω`
extending the co-negligible filter `CoNegligible`. -/
theorem exists_kf_ultrafilter (Ω : SampleSpaceSeq) : Nonempty (KFUltFilter Ω) := by
  obtain ⟨U, hMax⟩ := exists_maximal_proper_filter Ω
  refine ⟨{ toKFProperFilter := U, ultra := fun E => ?_ }⟩
  by_cases hE : U.mem E
  · exact Or.inl hE
  · right
    -- If `E ∉ U`, then extending `U` by `E` cannot be a proper filter, hence `∃ B ∈ U, B ∩ E = ⊥`,
    -- so `B ⊆ Eᶜ`, whence `Eᶜ ∈ U`.
    by_cases hcons : ∃ B : Event Ω, U.mem B ∧ Event.sub (Event.inter B E) (Event.bot Ω)
    · rcases hcons with ⟨B, hBU, hsub⟩
      refine U.superset_mem (fun n ω hB => ?_) hBU
      cases hEn : E n ω with
      | false => simp [Event.compl, hEn]
      | true =>
          have hbot := hsub n ω (by simp [Event.inter, hB, hEn])
          cases hbot
    · exfalso
      let Uplus' : KFProperFilter Ω :=
        { mem := fun A => ∃ B : Event Ω, U.mem B ∧ Event.sub (Event.inter B E) A
          top_mem := ⟨Event.top Ω, U.top_mem, fun _ _ _ => rfl⟩
          bot_not_mem := hcons
          inter_mem := fun ⟨B₁, h1, hs1⟩ ⟨B₂, h2, hs2⟩ =>
            ⟨Event.inter B₁ B₂, U.inter_mem h1 h2, fun n ω h => by
              simp only [Event.inter, Bool.and_eq_true] at h ⊢
              exact ⟨hs1 n ω (by simp [Event.inter, h.1.1, h.2]),
                hs2 n ω (by simp [Event.inter, h.1.2, h.2])⟩⟩
          superset_mem := fun hsub ⟨B, hB, hs⟩ => ⟨B, hB, fun n ω h => hsub n ω (hs n ω h)⟩
          extends_coNegligible := fun {A} hc =>
            ⟨A, U.extends_coNegligible hc, fun _ _ h => (Bool.and_eq_true _ _).mp h |>.1⟩ }
      have hle : fltLe U Uplus' := fun A hA =>
        ⟨A, hA, fun _ _ h => (Bool.and_eq_true _ _).mp h |>.1⟩
      have heq : Uplus' = U := hMax Uplus' hle
      have hEin : Uplus'.mem E := ⟨Event.top Ω, U.top_mem, fun _ _ h => (Bool.and_eq_true _ _).mp h |>.2⟩
      rw [heq] at hEin
      exact hE hEin

/-- Ultrafilter prime property for negation: `Eᶜ ∈ U ↔ E ∉ U`. -/
theorem KFUltFilter.compl_mem_iff {Ω : SampleSpaceSeq} (U : KFUltFilter Ω) (E : Event Ω) :
    U.mem (Event.compl E) ↔ ¬ U.mem E := by
  constructor
  · intro hc hE
    have hbot : Event.inter E (Event.compl E) = Event.bot Ω := by
      funext n ω; simp [Event.inter, Event.compl, Event.bot]
    have hm := U.inter_mem hE hc
    rw [hbot] at hm; exact U.bot_not_mem hm
  · intro hnot
    rcases U.ultra E with hE | hc
    · exact False.elim (hnot hE)
    · exact hc

/-- Ultrafilter prime property for union: `E₁ ∪ E₂ ∈ U ↔ E₁ ∈ U ∨ E₂ ∈ U`. -/
theorem KFUltFilter.union_mem_iff {Ω : SampleSpaceSeq} (U : KFUltFilter Ω) (E₁ E₂ : Event Ω) :
    U.mem (Event.union E₁ E₂) ↔ U.mem E₁ ∨ U.mem E₂ := by
  constructor
  · intro hu
    by_cases h1 : U.mem E₁
    · exact Or.inl h1
    · right
      have hc1 : U.mem (Event.compl E₁) := (U.compl_mem_iff E₁).mpr h1
      refine U.superset_mem (fun n ω h => ?_) (U.inter_mem hu hc1)
      simp only [Event.inter, Event.union, Event.compl, Bool.and_eq_true, Bool.or_eq_true,
        Bool.not_eq_true'] at h
      rcases h with ⟨h1t | h2t, h1f⟩
      · rw [h1t] at h1f; cases h1f
      · exact h2t
  · rintro (h1 | h2)
    · exact U.superset_mem (fun _ _ h => by simp [Event.union, h]) h1
    · exact U.superset_mem (fun _ _ h => by simp [Event.union, h]) h2

/-- Ultrafilter prime property for intersection: `E₁ ∩ E₂ ∈ U ↔ E₁ ∈ U ∧ E₂ ∈ U`. -/
theorem KFUltFilter.inter_mem_iff {Ω : SampleSpaceSeq} (U : KFUltFilter Ω) (E₁ E₂ : Event Ω) :
    U.mem (Event.inter E₁ E₂) ↔ U.mem E₁ ∧ U.mem E₂ :=
  ⟨fun h => ⟨U.superset_mem (fun _ _ hx => (Bool.and_eq_true _ _).mp hx |>.1) h,
    U.superset_mem (fun _ _ hx => (Bool.and_eq_true _ _).mp hx |>.2) h⟩,
   fun ⟨h1, h2⟩ => U.inter_mem h1 h2⟩

/-- Ultrafilter prime property for implication: `(E₁ → E₂) ∈ U ↔ (E₁ ∈ U → E₂ ∈ U)`. -/
theorem KFUltFilter.imp_mem_iff {Ω : SampleSpaceSeq} (U : KFUltFilter Ω) (E₁ E₂ : Event Ω) :
    U.mem (Event.imp E₁ E₂) ↔ (U.mem E₁ → U.mem E₂) := by
  have heq : Event.imp E₁ E₂ = Event.union (Event.compl E₁) E₂ := rfl
  rw [heq, U.union_mem_iff, U.compl_mem_iff]
  constructor
  · rintro (hnot | h2) h1
    · exact False.elim (hnot h1)
    · exact h2
  · intro himp
    by_cases h1 : U.mem E₁
    · exact Or.inr (himp h1)
    · exact Or.inl h1

/-! ### Section 4B: The Ultrafilter Quotient Structure `K(F)/U` & Łoś's Theorem -/

/-- Element subtype `{ α : RV Ω // F.mem α }` of a relativized random-variable family `F`. -/
abbrev RelRVMem {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω) : Type :=
  { α : RV Ω.toSampleSpaceSeq // F.mem α }

/-- Equivalence of random variables modulo ultrafilter `U`: `α ~_U β ↔ {ω | α(ω) = β(ω)} ∈ U`. -/
def RVEquivU {Ω : SampleSpaceSeq} (U : KFUltFilter Ω) (α β : RV Ω) : Prop :=
  U.mem (fun n ω => decide (α n ω = β n ω))

/-- Reflexivity of `RVEquivU`. -/
theorem rvEquivU_refl {Ω : SampleSpaceSeq} (U : KFUltFilter Ω) (α : RV Ω) :
    RVEquivU U α α := by
  have htop : (fun n ω => decide (α n ω = α n ω)) = Event.top Ω := by
    funext n ω; simp [Event.top]
  unfold RVEquivU; rw [htop]; exact U.top_mem

/-- Symmetry of `RVEquivU`. -/
theorem rvEquivU_symm {Ω : SampleSpaceSeq} (U : KFUltFilter Ω) {α β : RV Ω}
    (h : RVEquivU U α β) : RVEquivU U β α := by
  refine U.superset_mem (fun n ω heq => ?_) h
  exact decide_eq_true (decide_eq_true_eq.mp heq).symm

/-- Transitivity of `RVEquivU`. -/
theorem rvEquivU_trans {Ω : SampleSpaceSeq} (U : KFUltFilter Ω) {α β γ : RV Ω}
    (h₁ : RVEquivU U α β) (h₂ : RVEquivU U β γ) : RVEquivU U α γ := by
  refine U.superset_mem (fun n ω h => ?_) (U.inter_mem h₁ h₂)
  simp only [Event.inter, Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact h.1.trans h.2

/-- Ultrafilter congruence for any `k`-ary `RelPV1Func` on `K(F)/U`. -/
theorem rvEquivU_relPV1_congr {Ω : RelSampleSpaceSeq} (U : KFUltFilter Ω.toSampleSpaceSeq)
    {k : Nat} (f : RelPV1Func k) (αs βs : Fin k → RV Ω.toSampleSpaceSeq)
    (h : ∀ i : Fin k, RVEquivU U (αs i) (βs i)) :
    RVEquivU U
      (fun n ω => evalRelPV1 (Ω.oracleAt n ω) f (fun i => αs i n ω))
      (fun n ω => evalRelPV1 (Ω.oracleAt n ω) f (fun i => βs i n ω)) := by
  have hAll : ∀ {m : Nat} (a b : Fin m → RV Ω.toSampleSpaceSeq),
      (∀ i : Fin m, RVEquivU U (a i) (b i)) →
      U.mem (fun n ω => (List.finRange m).all (fun i => decide (a i n ω = b i n ω))) := by
    intro m a b hab
    let Es : List (Event Ω.toSampleSpaceSeq) :=
      (List.finRange m).map (fun i => fun n ω => decide (a i n ω = b i n ω))
    have hEs : U.mem (Event.bigInter Es) := by
      have hgen : ∀ (ls : List (Event Ω.toSampleSpaceSeq)),
          (∀ E ∈ ls, U.mem E) → U.mem (Event.bigInter ls) := by
        intro ls
        induction ls with
        | nil => intro _; exact U.top_mem
        | cons E Es' ih =>
            intro hls
            have hE := hls E List.mem_cons_self
            have hR := ih (fun E' h' => hls E' (List.mem_cons_of_mem _ h'))
            have heq : Event.bigInter (E :: Es') = Event.inter E (Event.bigInter Es') := by
              funext n ω; simp [Event.bigInter, Event.inter]
            rw [heq]; exact U.inter_mem hE hR
      refine hgen Es (fun E hE => ?_)
      rcases List.mem_map.mp hE with ⟨i, _, rfl⟩
      exact hab i
    refine U.superset_mem (fun n ω h => ?_) hEs
    simp only [Event.bigInter, Es, List.all_map] at h
    exact h
  refine U.superset_mem (fun n ω h => ?_) (hAll αs βs h)
  have hvec : (fun i => αs i n ω) = (fun i => βs i n ω) := by
    funext i
    have hi := List.all_eq_true.mp h i (List.mem_finRange i)
    exact decide_eq_true_eq.mp hi
  exact decide_eq_true (congrArg (evalRelPV1 (Ω.oracleAt n ω) f) hvec)

/-- Quotient relation on `RelRVMem F` induced by ultrafilter `U`. -/
def RelRVMemEquiv {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    (U : KFUltFilter Ω.toSampleSpaceSeq) (x y : RelRVMem F) : Prop :=
  RVEquivU U x.1 y.1

/-- **The Ultrafilter Quotient Structure `K(F)/U` (`UltrafilterQuotient`):**
A genuine 2-valued first-order structure obtained by quotienting `K(F)` by any ultrafilter `U`
extending the co-negligible filter. -/
abbrev UltrafilterQuotient {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω)
    (U : KFUltFilter Ω.toSampleSpaceSeq) : Type :=
  Quot (RelRVMemEquiv (F := F) U)

/-- Canonical projection `[α]_U ∈ K(F)/U` of a member `α ∈ F`. -/
def UltrafilterQuotient.mk {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    (U : KFUltFilter Ω.toSampleSpaceSeq) (α : RV Ω.toSampleSpaceSeq) (hα : F.mem α) :
    UltrafilterQuotient F U :=
  Quot.mk (RelRVMemEquiv (F := F) U) ⟨α, hα⟩

/-- Exact equality characterization in `K(F)/U`: `[α]_U = [β]_U ↔ RVEquivU U α β`. -/
theorem UltrafilterQuotient.mk_eq_iff {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    (U : KFUltFilter Ω.toSampleSpaceSeq) (α β : RV Ω.toSampleSpaceSeq)
    (hα : F.mem α) (hβ : F.mem β) :
    UltrafilterQuotient.mk U α hα = UltrafilterQuotient.mk U β hβ ↔ RVEquivU U α β := by
  let S : Setoid (RelRVMem F) :=
    ⟨RelRVMemEquiv (F := F) U,
      ⟨fun x => rvEquivU_refl U x.1,
       fun h => rvEquivU_symm U h,
       fun h1 h2 => rvEquivU_trans U h1 h2⟩⟩
  constructor
  · intro h; exact @Quotient.exact _ S ⟨α, hα⟩ ⟨β, hβ⟩ h
  · exact fun h => Quot.sound h

/-- Choose a representative `RV ∈ F` for each equivalence class `q ∈ K(F)/U`. -/
noncomputable def UltrafilterQuotient.rep {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    {U : KFUltFilter Ω.toSampleSpaceSeq} (q : UltrafilterQuotient F U) : RelRVMem F :=
  Classical.choose (Quot.exists_rep q)

/-- `mk (rep q) = q`. -/
theorem UltrafilterQuotient.mk_rep {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    {U : KFUltFilter Ω.toSampleSpaceSeq} (q : UltrafilterQuotient F U) :
    UltrafilterQuotient.mk U (q.rep).1 (q.rep).2 = q :=
  Classical.choose_spec (Quot.exists_rep q)

/-- Order relation `x ≤_U y` on `K(F)/U`. -/
def UltrafilterQuotient.le {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    (U : KFUltFilter Ω.toSampleSpaceSeq) :
    UltrafilterQuotient F U → UltrafilterQuotient F U → Prop :=
  Quot.lift₂ (fun x y => U.mem (fun n ω => decide (x.1 n ω ≤ y.1 n ω)))
    (fun a b₁ b₂ h => propext ⟨fun h1 => U.superset_mem (fun n ω hi => by
        simp only [Event.inter, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢; omega) (U.inter_mem h1 h),
      fun h2 => U.superset_mem (fun n ω hi => by
        simp only [Event.inter, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢; omega) (U.inter_mem h2 h)⟩)
    (fun a₁ a₂ b h => propext ⟨fun h1 => U.superset_mem (fun n ω hi => by
        simp only [Event.inter, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢; omega) (U.inter_mem h1 h),
      fun h2 => U.superset_mem (fun n ω hi => by
        simp only [Event.inter, Bool.and_eq_true, decide_eq_true_eq] at hi ⊢; omega) (U.inter_mem h2 h)⟩)

/-- Lifted `RelPV1Term` evaluation on `K(F)/U` (well-defined modulo `RVEquivU`). -/
noncomputable def evalTermUQ {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    (U : KFUltFilter Ω.toSampleSpaceSeq) {ctx : Nat}
    (ρ : Fin ctx → UltrafilterQuotient F U) (t : RelPV1Term ctx) :
    UltrafilterQuotient F U :=
  UltrafilterQuotient.mk U (evalRelTermRV (fun i => (ρ i).rep.1) t)
    (F.term_closed (fun i => (ρ i).rep.2) t)

/-- `evalTermUQ` is invariant under replacing representatives by `U`-equivalent random variables. -/
theorem evalTermUQ_mk {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    (U : KFUltFilter Ω.toSampleSpaceSeq) {ctx : Nat}
    (ρ_rv : Fin ctx → RV Ω.toSampleSpaceSeq) (hρ : RelEnvIn F ρ_rv) (t : RelPV1Term ctx) :
    evalTermUQ U (fun i => UltrafilterQuotient.mk U (ρ_rv i) (hρ i)) t =
      UltrafilterQuotient.mk U (evalRelTermRV ρ_rv t) (F.term_closed hρ t) := by
  dsimp only [evalTermUQ]
  rw [UltrafilterQuotient.mk_eq_iff]
  have hrep : ∀ i : Fin ctx,
      RVEquivU U ((UltrafilterQuotient.mk U (ρ_rv i) (hρ i)).rep.1) (ρ_rv i) := fun i =>
    (UltrafilterQuotient.mk_eq_iff U _ _ _ _).mp (UltrafilterQuotient.mk_rep _)
  have hcongr := rvEquivU_relPV1_congr U t.toFunc
    (fun i => (UltrafilterQuotient.mk U (ρ_rv i) (hρ i)).rep.1) ρ_rv hrep
  have heq1 : (fun n ω => evalRelPV1 (Ω.oracleAt n ω) t.toFunc
      (fun i => (UltrafilterQuotient.mk U (ρ_rv i) (hρ i)).rep.1 n ω)) =
      evalRelTermRV (fun i => (UltrafilterQuotient.mk U (ρ_rv i) (hρ i)).rep.1) t := by
    funext n ω; exact evalRelPV1_termToFunc _ _ t
  have heq2 : (fun n ω => evalRelPV1 (Ω.oracleAt n ω) t.toFunc (fun i => ρ_rv i n ω)) =
      evalRelTermRV ρ_rv t := by
    funext n ω; exact evalRelPV1_termToFunc _ _ t
  rwa [heq1, heq2] at hcongr

/-- Lifted bit-length `|x|_U` on `K(F)/U`. -/
noncomputable def bitLenUQ {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    (U : KFUltFilter Ω.toSampleSpaceSeq) (x : UltrafilterQuotient F U) :
    UltrafilterQuotient F U :=
  evalTermUQ U (fun _ : Fin 1 => x) (relBitLenTerm (.var 0))

/-- Standard 2-valued first-order Tarski satisfaction `K(F)/U ⊨ φ[ρ]` for every `RelBussForm`. -/
noncomputable def UQSat {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    (U : KFUltFilter Ω.toSampleSpaceSeq) :
    ∀ {ctx : Nat}, (Fin ctx → UltrafilterQuotient F U) → RelBussForm ctx → Prop
  | _, _, .bot => False
  | _, _, .top => True
  | _, ρ, .eq t₁ t₂ => evalTermUQ U ρ t₁ = evalTermUQ U ρ t₂
  | _, ρ, .le t₁ t₂ => UltrafilterQuotient.le U (evalTermUQ U ρ t₁) (evalTermUQ U ρ t₂)
  | _, ρ, .neg φ => ¬ UQSat U ρ φ
  | _, ρ, .conj φ ψ => UQSat U ρ φ ∧ UQSat U ρ ψ
  | _, ρ, .disj φ ψ => UQSat U ρ φ ∨ UQSat U ρ ψ
  | _, ρ, .impl φ ψ => UQSat U ρ φ → UQSat U ρ ψ
  | _, ρ, .exB t φ =>
      ∃ y : UltrafilterQuotient F U,
        UltrafilterQuotient.le U y (evalTermUQ U ρ t) ∧ UQSat U (Fin.cases y ρ) φ
  | _, ρ, .allB t φ =>
      ∀ y : UltrafilterQuotient F U,
        UltrafilterQuotient.le U y (evalTermUQ U ρ t) → UQSat U (Fin.cases y ρ) φ
  | _, ρ, .exSharp t φ =>
      ∃ y : UltrafilterQuotient F U,
        UltrafilterQuotient.le U y (bitLenUQ U (evalTermUQ U ρ t)) ∧ UQSat U (Fin.cases y ρ) φ
  | _, ρ, .allSharp t φ =>
      ∀ y : UltrafilterQuotient F U,
        UltrafilterQuotient.le U y (bitLenUQ U (evalTermUQ U ρ t)) → UQSat U (Fin.cases y ρ) φ

private theorem relRVFamily_bitLen_closed {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω)
    {α : RV Ω.toSampleSpaceSeq} (hα : F.mem α) :
    F.mem (fun n ω => bitLen (α n ω)) := by
  have h := F.term_closed (fun _ : Fin 1 => hα) (relBitLenTerm (.var 0))
  have heq : evalRelTermRV (fun _ : Fin 1 => α) (relBitLenTerm (.var 0)) =
      (fun n ω => bitLen (α n ω)) := by
    funext n ω
    simp [evalRelTermRV, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_bitLenFunc]
  rwa [heq] at h

private theorem bitLenUQ_mk {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    (U : KFUltFilter Ω.toSampleSpaceSeq) (α : RV Ω.toSampleSpaceSeq) (hα : F.mem α) :
    bitLenUQ U (UltrafilterQuotient.mk U α hα) =
      UltrafilterQuotient.mk U (fun n ω => bitLen (α n ω)) (relRVFamily_bitLen_closed F hα) := by
  unfold bitLenUQ
  rw [evalTermUQ_mk U (fun _ : Fin 1 => α) (fun _ => hα) (relBitLenTerm (.var 0))]
  rw [UltrafilterQuotient.mk_eq_iff]
  have heq : evalRelTermRV (fun _ : Fin 1 => α) (relBitLenTerm (.var 0)) =
      (fun n ω => bitLen (α n ω)) := by
    funext n ω
    simp [evalRelTermRV, relBitLenTerm, evalRelTerm, evalRelPV1_liftPure, evalPV1Pure_bitLenFunc]
  rw [heq]; exact rvEquivU_refl U _

private theorem fin_cases_consRV_mk {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    (U : KFUltFilter Ω.toSampleSpaceSeq) {ctx : Nat}
    {α : RV Ω.toSampleSpaceSeq} (hα : F.mem α)
    {ρ_rv : Fin ctx → RV Ω.toSampleSpaceSeq} (hρ : RelEnvIn F ρ_rv) :
    Fin.cases (UltrafilterQuotient.mk U α hα)
      (fun i => UltrafilterQuotient.mk U (ρ_rv i) (hρ i)) =
    (fun i => UltrafilterQuotient.mk U (consRV α ρ_rv i) (relEnvIn_consRV hα hρ i)) := by
  funext i; cases i using Fin.cases <;> rfl

/-- **Łoś's Theorem for `K(F)/U` (`los_theorem_for_kf_ultrafilter`):**
For every `Σ₀ᵇ(α)` formula `φ : RelBussForm ctx` (including all quantifier-free formulas and all
sharply bounded quantifiers `∃y ≤ |t|`, `∀y ≤ |t|`) and every environment `ρ_rv ∈ F`,
2-valued first-order satisfaction in the ultrafilter quotient `K(F)/U` coincides with ultrafilter
membership of its Boolean-valued truth event:
`UQSat U (fun i => [ρ_rv i]_U) φ ↔ U.mem (relBvEval φ ρ_rv)`!
Moreover, every `S¹₂(α)`-provable `∀Σ₁ᵇ(α)` formula holds in `K(F)/U`. -/
theorem los_theorem_for_kf_ultrafilter {Ω : RelSampleSpaceSeq} {F : RelRVFamily Ω}
    (U : KFUltFilter Ω.toSampleSpaceSeq) :
    ∀ {ctx : Nat} (φ : RelBussForm ctx), IsRelSigma0b φ = true →
      ∀ (ρ_rv : Fin ctx → RV Ω.toSampleSpaceSeq) (hρ : RelEnvIn F ρ_rv),
        UQSat U (fun i => UltrafilterQuotient.mk U (ρ_rv i) (hρ i)) φ ↔
          U.mem (relBvEval φ ρ_rv)
  | _, .bot, _, _, _ => ⟨False.elim, U.bot_not_mem⟩
  | _, .top, _, _, _ => ⟨fun _ => U.top_mem, fun _ => trivial⟩
  | _, .eq t₁ t₂, _, ρ_rv, hρ => by
      simp only [UQSat, evalTermUQ_mk, UltrafilterQuotient.mk_eq_iff, RVEquivU, evalRelTermRV]
      rfl
  | _, .le t₁ t₂, _, ρ_rv, hρ => by
      simp only [UQSat, evalTermUQ_mk]
      rfl
  | _, .neg φ, h0, ρ_rv, hρ => by
      simp only [UQSat]
      rw [los_theorem_for_kf_ultrafilter U φ h0 ρ_rv hρ]
      exact (U.compl_mem_iff (relBvEval φ ρ_rv)).symm
  | _, .conj φ ψ, h0, ρ_rv, hρ => by
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h0
      simp only [UQSat]
      rw [los_theorem_for_kf_ultrafilter U φ h1 ρ_rv hρ,
        los_theorem_for_kf_ultrafilter U ψ h2 ρ_rv hρ]
      exact (U.inter_mem_iff (relBvEval φ ρ_rv) (relBvEval ψ ρ_rv)).symm
  | _, .disj φ ψ, h0, ρ_rv, hρ => by
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h0
      simp only [UQSat]
      rw [los_theorem_for_kf_ultrafilter U φ h1 ρ_rv hρ,
        los_theorem_for_kf_ultrafilter U ψ h2 ρ_rv hρ]
      exact (U.union_mem_iff (relBvEval φ ρ_rv) (relBvEval ψ ρ_rv)).symm
  | _, .impl φ ψ, h0, ρ_rv, hρ => by
      have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h0
      simp only [UQSat]
      rw [los_theorem_for_kf_ultrafilter U φ h1 ρ_rv hρ,
        los_theorem_for_kf_ultrafilter U ψ h2 ρ_rv hρ]
      exact (U.imp_mem_iff (relBvEval φ ρ_rv) (relBvEval ψ ρ_rv)).symm
  | _, .exSharp t φ, h0, ρ_rv, hρ => by
      have hφ0 : IsRelSigma0b φ = true := h0
      simp only [UQSat, evalTermUQ_mk, bitLenUQ_mk]
      constructor
      · rintro ⟨y, hyle, hsat⟩
        rw [← UltrafilterQuotient.mk_rep y] at hyle hsat
        rw [fin_cases_consRV_mk U y.rep.2 hρ,
          los_theorem_for_kf_ultrafilter U φ hφ0 (consRV y.rep.1 ρ_rv)
            (relEnvIn_consRV y.rep.2 hρ)] at hsat
        refine U.superset_mem (fun n ω hi => ?_) (U.inter_mem hyle hsat)
        simp only [Event.inter, Bool.and_eq_true, decide_eq_true_eq] at hi
        have hsatPt : RelSat (Ω.oracleAt n ω) (consEnv (y.rep.1 n ω) (fun i => ρ_rv i n ω)) φ := by
          have h1 := hi.2
          dsimp only [relBvEval] at h1; rw [consRV_eval_eq] at h1
          exact (relEvalSigma0b_iff_relSat _ _ hφ0).mp h1
        have hexPt : RelSat (Ω.oracleAt n ω) (fun i => ρ_rv i n ω) (.exSharp t φ) :=
          ⟨y.rep.1 n ω, hi.1, hsatPt⟩
        exact (relEvalSigma0b_iff_relSat _ _ h0).mpr hexPt
      · intro hUmem
        -- Constructive Skolem witness `β ∈ F` via `relFindExSharpFn`!
        let witFn := relFindExSharpFn t.toFunc (relSigma0bFunc φ)
        let β : RV Ω.toSampleSpaceSeq :=
          fun n ω => evalRelPV1 (Ω.oracleAt n ω) witFn (fun i => ρ_rv i n ω)
        have hβ : F.mem β := F.relPV1_closed witFn ρ_rv hρ
        refine ⟨UltrafilterQuotient.mk U β hβ, ?_, ?_⟩
        · have hleAll : (fun n ω => decide (β n ω ≤ bitLen (evalRelTermRV ρ_rv t n ω))) =
              Event.top Ω.toSampleSpaceSeq := by
            funext n ω
            have hsp := (evalRelPV1_relFindExSharpFn (Ω.oracleAt n ω) t.toFunc
              (relSigma0bFunc φ) (fun i => ρ_rv i n ω)).1
            rw [evalRelPV1_termToFunc] at hsp
            exact decide_eq_true hsp
          change U.mem (fun n ω => decide (β n ω ≤ bitLen (evalRelTermRV ρ_rv t n ω)))
          rw [hleAll]; exact U.top_mem
        · rw [fin_cases_consRV_mk U hβ hρ,
            los_theorem_for_kf_ultrafilter U φ hφ0 (consRV β ρ_rv) (relEnvIn_consRV hβ hρ)]
          refine U.superset_mem (fun n ω hE => ?_) hUmem
          have hexSat : RelSat (Ω.oracleAt n ω) (fun i => ρ_rv i n ω) (.exSharp t φ) :=
            (relEvalSigma0b_iff_relSat _ _ h0).mp hE
          rcases hexSat with ⟨y₀, hy₀le, hy₀sat⟩
          have hne0 : evalRelPV1 (Ω.oracleAt n ω) (relSigma0bFunc φ)
              (consEnv y₀ (fun i => ρ_rv i n ω)) ≠ 0 := by
            have h1 := (evalRelPV1_relSigma0bFunc (Ω.oracleAt n ω) _ φ hφ0).2.mpr hy₀sat
            omega
          have hsp := (evalRelPV1_relFindExSharpFn (Ω.oracleAt n ω) t.toFunc
            (relSigma0bFunc φ) (fun i => ρ_rv i n ω)).2
            ⟨y₀, by rw [evalRelPV1_termToFunc]; exact hy₀le, hne0⟩
          have hbd := evalRelPV1_relSigma0bFunc (Ω.oracleAt n ω)
            (consEnv (β n ω) (fun i => ρ_rv i n ω)) φ hφ0
          have hval1 : evalRelPV1 (Ω.oracleAt n ω) (relSigma0bFunc φ)
              (consEnv (β n ω) (fun i => ρ_rv i n ω)) = 1 := by
            have hle1 := hbd.1
            dsimp only [β, witFn] at hle1 ⊢
            omega
          have hsatβ : RelSat (Ω.oracleAt n ω) (consEnv (β n ω) (fun i => ρ_rv i n ω)) φ :=
            hbd.2.mp hval1
          dsimp only [relBvEval]; rw [consRV_eval_eq]
          exact (relEvalSigma0b_iff_relSat _ _ hφ0).mpr hsatβ
  | _, .allSharp t φ, h0, ρ_rv, hρ => by
      have hφ0 : IsRelSigma0b φ = true := h0
      simp only [UQSat, evalTermUQ_mk, bitLenUQ_mk]
      constructor
      · intro hall
        apply Classical.byContradiction; intro hnot
        have hcomp : U.mem (Event.compl (relBvEval (.allSharp t φ) ρ_rv)) :=
          (U.compl_mem_iff _).mpr hnot
        -- Constructive counterexample `β ∈ F` via `relFindExSharpFn t (relNotBoolFn (relSigma0bFunc φ))`!
        let ctrFn := relFindExSharpFn t.toFunc (relNotBoolFn (relSigma0bFunc φ))
        let β : RV Ω.toSampleSpaceSeq :=
          fun n ω => evalRelPV1 (Ω.oracleAt n ω) ctrFn (fun i => ρ_rv i n ω)
        have hβ : F.mem β := F.relPV1_closed ctrFn ρ_rv hρ
        have hleAll : UltrafilterQuotient.le U (UltrafilterQuotient.mk U β hβ)
            (UltrafilterQuotient.mk U (fun n ω => bitLen (evalRelTermRV ρ_rv t n ω))
              (relRVFamily_bitLen_closed F (F.term_closed hρ t))) := by
          have htop : (fun n ω => decide (β n ω ≤ bitLen (evalRelTermRV ρ_rv t n ω))) =
              Event.top Ω.toSampleSpaceSeq := by
            funext n ω
            have hsp := (evalRelPV1_relFindExSharpFn (Ω.oracleAt n ω) t.toFunc
              (relNotBoolFn (relSigma0bFunc φ)) (fun i => ρ_rv i n ω)).1
            rw [evalRelPV1_termToFunc] at hsp
            exact decide_eq_true hsp
          change U.mem (fun n ω => decide (β n ω ≤ bitLen (evalRelTermRV ρ_rv t n ω)))
          rw [htop]; exact U.top_mem
        have hsat := hall (UltrafilterQuotient.mk U β hβ) hleAll
        rw [fin_cases_consRV_mk U hβ hρ,
          los_theorem_for_kf_ultrafilter U φ hφ0 (consRV β ρ_rv) (relEnvIn_consRV hβ hρ)] at hsat
        have hfail : U.mem (Event.compl (relBvEval φ (consRV β ρ_rv))) := by
          refine U.superset_mem (fun n ω hE => ?_) hcomp
          simp only [Event.compl, Bool.not_eq_true'] at hE ⊢
          have hnsat : ¬ RelSat (Ω.oracleAt n ω) (fun i => ρ_rv i n ω) (.allSharp t φ) := by
            intro hs
            have ht := (relEvalSigma0b_iff_relSat _ _ h0).mpr hs
            change relEvalSigma0b (Ω.oracleAt n ω) (fun i => ρ_rv i n ω) (.allSharp t φ) = false at hE
            rw [ht] at hE; cases hE
          have hexCtr : ∃ y₀ ≤ bitLen (evalRelTerm (Ω.oracleAt n ω) (fun i => ρ_rv i n ω) t),
              ¬ RelSat (Ω.oracleAt n ω) (consEnv y₀ (fun i => ρ_rv i n ω)) φ := by
            apply Classical.byContradiction; intro hnone
            exact hnsat fun y₀ hy₀ =>
              Classical.byContradiction fun hnf => hnone ⟨y₀, hy₀, hnf⟩
          rcases hexCtr with ⟨y₀, hy₀le, hy₀nsat⟩
          have hne0 : evalRelPV1 (Ω.oracleAt n ω) (relNotBoolFn (relSigma0bFunc φ))
              (consEnv y₀ (fun i => ρ_rv i n ω)) ≠ 0 := by
            have hbd := evalRelPV1_relSigma0bFunc (Ω.oracleAt n ω)
              (consEnv y₀ (fun i => ρ_rv i n ω)) φ hφ0
            have hz : evalRelPV1 (Ω.oracleAt n ω) (relSigma0bFunc φ)
                (consEnv y₀ (fun i => ρ_rv i n ω)) = 0 := by
              have hle := hbd.1
              have hne1 : evalRelPV1 (Ω.oracleAt n ω) (relSigma0bFunc φ)
                  (consEnv y₀ (fun i => ρ_rv i n ω)) ≠ 1 := fun h1 => hy₀nsat (hbd.2.mp h1)
              omega
            rw [evalRelPV1_relNotBoolFn _ _ _ (b := false) hz]; decide
          have hsp := (evalRelPV1_relFindExSharpFn (Ω.oracleAt n ω) t.toFunc
            (relNotBoolFn (relSigma0bFunc φ)) (fun i => ρ_rv i n ω)).2
            ⟨y₀, by rw [evalRelPV1_termToFunc]; exact hy₀le, hne0⟩
          have hnot0 : evalRelPV1 (Ω.oracleAt n ω) (relSigma0bFunc φ)
              (consEnv (β n ω) (fun i => ρ_rv i n ω)) = 0 := by
            have hbdβ := evalRelPV1_relSigma0bFunc (Ω.oracleAt n ω)
              (consEnv (β n ω) (fun i => ρ_rv i n ω)) φ hφ0
            by_cases h1 : evalRelPV1 (Ω.oracleAt n ω) (relSigma0bFunc φ)
                (consEnv (β n ω) (fun i => ρ_rv i n ω)) = 1
            · have hzero := evalRelPV1_relNotBoolFn (Ω.oracleAt n ω) (relSigma0bFunc φ)
                (consEnv (β n ω) (fun i => ρ_rv i n ω)) (b := true) h1
              dsimp only [β, ctrFn] at hzero
              exact False.elim (hsp hzero)
            · have hle := hbdβ.1; omega
          have hnsatβ : ¬ RelSat (Ω.oracleAt n ω) (consEnv (β n ω) (fun i => ρ_rv i n ω)) φ :=
            fun hs => by
              have h1 := (evalRelPV1_relSigma0bFunc (Ω.oracleAt n ω) _ φ hφ0).2.mpr hs
              omega
          cases hval : relBvEval φ (consRV β ρ_rv) n ω with
          | false => rfl
          | true =>
              dsimp only [relBvEval] at hval; rw [consRV_eval_eq] at hval
              exact False.elim (hnsatβ ((relEvalSigma0b_iff_relSat _ _ hφ0).mp hval))
        exact ((U.compl_mem_iff _).mp hfail) hsat
      · intro hUmem y hyle
        rw [← UltrafilterQuotient.mk_rep y] at hyle ⊢
        rw [fin_cases_consRV_mk U y.rep.2 hρ,
          los_theorem_for_kf_ultrafilter U φ hφ0 (consRV y.rep.1 ρ_rv)
            (relEnvIn_consRV y.rep.2 hρ)]
        refine U.superset_mem (fun n ω hi => ?_) (U.inter_mem hyle hUmem)
        simp only [Event.inter, Bool.and_eq_true, decide_eq_true_eq] at hi
        have hallPt : RelSat (Ω.oracleAt n ω) (fun i => ρ_rv i n ω) (.allSharp t φ) :=
          (relEvalSigma0b_iff_relSat _ _ h0).mp hi.2
        have hsatY := hallPt (y.rep.1 n ω) hi.1
        dsimp only [relBvEval]; rw [consRV_eval_eq]
        exact (relEvalSigma0b_iff_relSat _ _ hφ0).mpr hsatY
  | _, .exB _ _, h0, _, _ => by simp [IsRelSigma0b] at h0
  | _, .allB _ _, h0, _, _ => by simp [IsRelSigma0b] at h0

/-- **Soundness of `K(F)/U` for `PV₁(α)` and `S¹₂(α)` (`kf_ultrafilter_models_s12Alpha`):**
In ANY ultrafilter quotient `K(F)/U`, every `S¹₂(α)`-provable `∀Σ₁ᵇ(α)` sentence
`∃y ≤ t(x), φ(y, x)` (`φ ∈ Σ₀ᵇ(α)`) AND every `S¹₂(α)`-provable `Σ₀ᵇ(α)` sequent holds in the
2-valued first-order structure `K(F)/U`. -/
theorem kf_ultrafilter_models_s12Alpha {Ω : RelSampleSpaceSeq} (F : RelRVFamily Ω)
    (U : KFUltFilter Ω.toSampleSpaceSeq) :
    (∀ {ctx : Nat} {Γ Δ : List (RelBussForm ctx)},
      AllRelSigma0b Γ → AllRelSigma0b Δ → S12AlphaProof ctx Γ Δ →
      ∀ (ρ : Fin ctx → UltrafilterQuotient F U),
        (∀ γ ∈ Γ, UQSat U ρ γ) → ∃ δ ∈ Δ, UQSat U ρ δ) ∧
    (∀ {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)),
      IsRelSigma0b φ = true → S12AlphaProof ctx [] [.exB t φ] →
      ∀ (ρ : Fin ctx → UltrafilterQuotient F U), UQSat U ρ (.exB t φ)) := by
  constructor
  · intro ctx Γ Δ hΓ0 hΔ0 π ρ hΓ
    let ρ_rv : Fin ctx → RV Ω.toSampleSpaceSeq := fun i => (ρ i).rep.1
    have hρ : RelEnvIn F ρ_rv := fun i => (ρ i).rep.2
    have hρEq : ρ = (fun i => UltrafilterQuotient.mk U (ρ_rv i) (hρ i)) := by
      funext i; exact (UltrafilterQuotient.mk_rep (ρ i)).symm
    rw [hρEq] at hΓ ⊢
    have hGmem : ∀ γ ∈ Γ, U.mem (relBvEval γ ρ_rv) := fun γ hγ =>
      (los_theorem_for_kf_ultrafilter U γ (hΓ0 γ hγ) ρ_rv hρ).mp (hΓ γ hγ)
    have hAllG : U.mem (Event.bigInter (Γ.map (fun γ => relBvEval γ ρ_rv))) := by
      have hgen : ∀ (ls : List (Event Ω.toSampleSpaceSeq)),
          (∀ E ∈ ls, U.mem E) → U.mem (Event.bigInter ls) := by
        intro ls; induction ls with
        | nil => intro _; exact U.top_mem
        | cons E Es ih =>
            intro hls
            have heq : Event.bigInter (E :: Es) = Event.inter E (Event.bigInter Es) := by
              funext n ω; simp [Event.bigInter, Event.inter]
            rw [heq]
            exact U.inter_mem (hls E List.mem_cons_self)
              (ih (fun E' h' => hls E' (List.mem_cons_of_mem _ h')))
      refine hgen _ (fun E hE => ?_)
      rcases List.mem_map.mp hE with ⟨γ, hγ, rfl⟩
      exact hGmem γ hγ
    have hDisjMem : U.mem (relBvEval (relBigDisj Δ) ρ_rv) := by
      refine U.superset_mem (fun n ω hE => ?_) hAllG
      have hAllSat : AllSat (Ω.oracleAt n ω) (fun i => ρ_rv i n ω) Γ := fun γ hγ => by
        have htrue := List.all_eq_true.mp hE (relBvEval γ ρ_rv) (List.mem_map.mpr ⟨γ, hγ, rfl⟩)
        exact (relEvalSigma0b_iff_relSat _ _ (hΓ0 γ hγ)).mp htrue
      have hAnySat := relProof_sound (Ω.oracleAt n ω) π (fun i => ρ_rv i n ω) hAllSat
      have hDisjSat := (relSat_relBigDisj_iff (Ω.oracleAt n ω) (fun i => ρ_rv i n ω) Δ).mpr hAnySat
      exact (relEvalSigma0b_iff_relSat _ _ (isRelSigma0b_relBigDisj Δ hΔ0)).mpr hDisjSat
    have hDisjSat := (los_theorem_for_kf_ultrafilter U (relBigDisj Δ)
      (isRelSigma0b_relBigDisj Δ hΔ0) ρ_rv hρ).mpr hDisjMem
    clear hDisjMem hAllG hGmem hΓ hΓ0 π
    induction Δ with
    | nil => exact False.elim hDisjSat
    | cons d ds ih =>
        have hds0 : AllRelSigma0b ds := fun δ hδ => hΔ0 δ (List.mem_cons_of_mem _ hδ)
        rcases hDisjSat with hd | hds
        · exact ⟨d, List.mem_cons_self, hd⟩
        · obtain ⟨δ, hδ, hsat⟩ := ih hds0 hds
          exact ⟨δ, List.mem_cons_of_mem _ hδ, hsat⟩
  · intro ctx t φ h0 π ρ
    let ρ_rv : Fin ctx → RV Ω.toSampleSpaceSeq := fun i => (ρ i).rep.1
    have hρ : RelEnvIn F ρ_rv := fun i => (ρ i).rep.2
    have hρEq : ρ = (fun i => UltrafilterQuotient.mk U (ρ_rv i) (hρ i)) := by
      funext i; exact (UltrafilterQuotient.mk_rep (ρ i)).symm
    rw [hρEq]
    obtain ⟨β, hβ, hpt, _, _⟩ :=
      krajicek_rel_s12_forcing_witnessing F t φ (isRelSigma1b_of_isRelSigma0b h0) π hρ
    refine ⟨UltrafilterQuotient.mk U β hβ, ?_, ?_⟩
    · rw [evalTermUQ_mk]
      have htop : (fun n ω => decide (β n ω ≤ evalRelTermRV ρ_rv t n ω)) =
          Event.top Ω.toSampleSpaceSeq := by
        funext n ω; exact decide_eq_true (hpt n ω).1
      change U.mem (fun n ω => decide (β n ω ≤ evalRelTermRV ρ_rv t n ω))
      rw [htop]; exact U.top_mem
    · rw [fin_cases_consRV_mk U hβ hρ,
        los_theorem_for_kf_ultrafilter U φ h0 (consRV β ρ_rv) (relEnvIn_consRV hβ hρ)]
      have htop : relBvEval φ (consRV β ρ_rv) = Event.top Ω.toSampleSpaceSeq := by
        funext n ω
        dsimp only [relBvEval]; rw [consRV_eval_eq]
        exact (relEvalSigma0b_iff_relSat _ _ h0).mpr (hpt n ω).2
      rw [htop]; exact U.top_mem

/-- **Genuine 2-Valued First-Order Non-Standard Model `K(F_wphp)/U ⊨ PV₁(α) + S¹₂(α) + ¬ WPHP(α)`
(`kf_ultrafilter_nonstandard_model_wphp`):**
There exists a co-negligible ultrafilter `U` on `wphpSampleSpace` such that the 2-valued structure
`K(F_wphp)/U` satisfies every `S¹₂(α)`-provable `Σ₀ᵇ(α)` sequent and every `S¹₂(α)`-provable
`∀Σ₁ᵇ(α)` sentence, yet refutes `wphpForm` at the non-standard element `[wphpParamRV]_U`! -/
theorem kf_ultrafilter_nonstandard_model_wphp :
    ∃ U : KFUltFilter wphpSampleSpace.toSampleSpaceSeq,
      (∀ {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)),
        IsRelSigma0b φ = true → S12AlphaProof ctx [] [.exB t φ] →
        ∀ (ρ : Fin ctx → UltrafilterQuotient F_wphp U), UQSat U ρ (.exB t φ)) ∧
      ¬ UQSat U (fun _ : Fin 1 =>
          UltrafilterQuotient.mk U wphpParamRV (paramRV_mem_F_polyQuery _ _)) wphpForm := by
  obtain ⟨U⟩ := exists_kf_ultrafilter wphpSampleSpace.toSampleSpaceSeq
  refine ⟨U, (kf_ultrafilter_models_s12Alpha F_wphp U).2, ?_⟩
  rintro ⟨y, _, hsat⟩
  rw [← UltrafilterQuotient.mk_rep y] at hsat
  rw [fin_cases_consRV_mk U y.rep.2 (fun _ : Fin 1 => paramRV_mem_F_polyQuery _ _),
    los_theorem_for_kf_ultrafilter U wphpBody rfl
      (consRV y.rep.1 (fun _ => wphpParamRV))
      (relEnvIn_consRV y.rep.2 (fun _ => paramRV_mem_F_polyQuery _ _))] at hsat
  have hNeg : Negligible (relBvEval wphpBody (consRV y.rep.1 (fun _ => wphpParamRV))) :=
    (kf_random_oracle_fails_wphp.1 y.rep.1 y.rep.2).2
  have hCoNeg : CoNegligible (Event.compl (relBvEval wphpBody (consRV y.rep.1 (fun _ => wphpParamRV)))) := by
    unfold CoNegligible
    have heq : Event.compl (Event.compl (relBvEval wphpBody (consRV y.rep.1 (fun _ => wphpParamRV)))) =
        relBvEval wphpBody (consRV y.rep.1 (fun _ => wphpParamRV)) := by
      funext n ω; simp [Event.compl]
    rw [heq]; exact hNeg
  have hComplMem : U.mem (Event.compl (relBvEval wphpBody (consRV y.rep.1 (fun _ => wphpParamRV)))) :=
    U.extends_coNegligible hCoNeg
  exact ((U.compl_mem_iff _).mp hComplMem) hsat

/-! ### Section 4C: Grand Synthesis (`krajicek_random_forcing_synthesis`) -/

/-- **Krajíček (2011) Forcing with Random Variables — Grand Synthesis (`krajicek_random_forcing_synthesis`):**
Unites the entire Boolean-valued random-variable forcing framework and its bridges to
`PNP.PV1BoundedArithmetic` (`APX₁ ⊊ APC₁`) and `PNP.RelativizedBoundedArithmetic`:
1. Nontrivial Quotient Boolean Algebra `ℬ_F` (`QuotEvent.bot_ne_top`) with finite-intersection
   property (`coNegligible_fip`);
2. Zero-error `PV₁` forcing soundness (`krajicek_pv1_forcing_soundness`) and `S¹₂` witnessing in
   `K(F)` (`krajicek_s12_forcing_witnessing`);
3. Model-theoretic `K(F)` countermodel independence criterion
   (`kf_countermodel_implies_pv1_s12_unprovable`);
4. Concrete quantitative `F_polyQuery` forcing failures for `WPHP(α)`, `PHP(α)`, surjectivity
   preimage search, and Dual WPHP `dWPHP(α)` (`kf_random_oracle_fails_wphp`,
   `kf_random_oracle_fails_php`, `kf_random_oracle_fails_dwphp_preimage`,
   `kf_random_oracle_fails_dwphp`), yielding Boolean-valued forcing unprovability
   `S¹₂(α) ⊬ {WPHP(α), PHP(α), dwphpPreimageForm}`;
5. Unconditional ultrafilter quotient `K(F)/U`, Łoś's theorem for `Σ₀ᵇ(α)`
   (`los_theorem_for_kf_ultrafilter`), and genuine 2-valued non-standard model
   `K(F_wphp)/U ⊨ PV₁(α) + S¹₂(α) + ¬ WPHP(α)` (`kf_ultrafilter_nonstandard_model_wphp`);
6. Direct bridge to `PNP.PV1BoundedArithmetic` (`PV₁(α) ⊬ rwPHP(α)`, `APX₁(α) ⊆ APC₁(α)`,
   `APC₁(α) ⊢ rwPHP(α)`, `APX₁(α) ⊬ rwPHP(α)`). -/
theorem krajicek_random_forcing_synthesis :
    (∀ Ω : SampleSpaceSeq, QuotEvent.bot Ω ≠ QuotEvent.top Ω) ∧
    (∀ {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
      {Γ Δ : List (PV1QFFormula false ctx)},
      PV1SeqProof false Γ Δ .bot → ∀ ρ : Fin ctx → RV Ω,
        (∀ γ ∈ Γ, ForcesQF F γ ρ) → ForcesQF F (bigDisjQF Δ) ρ) ∧
    (∀ {Ω : SampleSpaceSeq} (F : RVFamily Ω) {ctx : Nat}
      {t : PV1Term false ctx} {φ : BussForm (ctx + 1)},
      IsSigma1b φ = true → S12Proof [] [.exB t φ] →
      ∀ {ρ : Fin ctx → RV Ω}, EnvIn F ρ → ForcesSat F t φ ρ) ∧
    (¬ Nonempty (S12AlphaProof 1 [] [wphpForm]) ∧
     ¬ Nonempty (S12AlphaProof 1 [] [phpForm]) ∧
     ¬ Nonempty (S12AlphaProof 1 [] [dwphpPreimageForm])) ∧
    (∀ β : RV dwphpSampleSpace.toSampleSpaceSeq, F_dwphp.mem β →
      ¬ CoNegligible (dwphpWitnessEvent β)) ∧
    (∃ U : KFUltFilter wphpSampleSpace.toSampleSpaceSeq,
      (∀ {ctx : Nat} (t : RelPV1Term ctx) (φ : RelBussForm (ctx + 1)),
        IsRelSigma0b φ = true → S12AlphaProof ctx [] [.exB t φ] →
        ∀ (ρ : Fin ctx → UltrafilterQuotient F_wphp U), UQSat U ρ (.exB t φ)) ∧
      ¬ UQSat U (fun _ : Fin 1 =>
          UltrafilterQuotient.mk U wphpParamRV (paramRV_mem_F_polyQuery _ _)) wphpForm) ∧
    (¬ PV1SeqProof true [] [] pv1RwphpBody ∧
     PV1APC1Proof [] [] pv1RwphpBody ∧
     ¬ PV1APX1Proof [] [] pv1RwphpBody) :=
  ⟨QuotEvent.bot_ne_top,
   fun {_} F {_ _ _} π ρ hΓ => krajicek_pv1_forcing_soundness F π ρ hΓ,
   fun {_} F {_ _ _} hφ π {_} hρ => by
     obtain ⟨_, _, _, hsat, _⟩ := krajicek_s12_forcing_witnessing F hφ π hρ
     exact hsat,
   ⟨kf_s12Alpha_unprovable_wphp.2.2,
    kf_s12Alpha_unprovable_php.2.2,
    kf_s12Alpha_unprovable_dwphp_preimage.2.2⟩,
   fun β hβ => (kf_random_oracle_fails_dwphp β hβ).2,
   kf_ultrafilter_nonstandard_model_wphp,
   ⟨pv1_unprovable_rwphp, pv1_apc1_proves_rwphp, pv1_apx1_unprovable_rwphp⟩⟩

end PNP.KrajicekRandomForcing
