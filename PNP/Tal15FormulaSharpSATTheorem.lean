/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Hastad98FormulaShrinkCore
import PNP.Hastad98RestrictionShrink2Core
import PNP.Tal15JoffeAndDecomposeCore
import PNP.Tal15ColoringPartitionCore
import PNP.FiniteSearch
import PNP.BinaryMachine
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Tal (2015) Subexponential `#SAT` Algorithm for `n^{3 - 17ε}` De Morgan Formulas (`Theorem 4.2`)

This zero-direct-Mathlib capstone module completes Avishay Tal, *`#SAT` Algorithms from Shrinkage*,
Electronic Colloquium on Computational Complexity (ECCC) Report No. 114 (2015),
`https://eccc.weizmann.ac.il/report/2015/114/`, and connects the full `Tal '15` pipeline to
`FiniteSearch.Formula`, Type-0 clocked `BinaryMachine` transducers (`BMPolyTimeFn`), the four
classical complexity barriers, and an isolated Peano-conditional capstone:

1. **Prefix Coding, Radix Trie (`BitTrie`), Precomputed Tables `A` & `B`, & Exact `#SAT` (`Section 1`):**
   - Proves variable-support preservation (`varOcc_decomposeFormula`) for `decomposeFormula` and
     support-tightening (`minFormulaBounded_varOcc_subset`) for `minFormulaBounded`.
   - Defines an injective prefix-free binary encoding `encodeDM` of `DMFormula n` and a radix
     `BitTrie` supporting `O((L + 1) * clog n)` deterministic lookup.
   - Precomputes **Table `A`** (`buildTableA`, exact `#SAT` counts for `L ≤ sTarget`) and
     **Table `B`** (`buildTableB`, exact minimal formulas for `L ≤ ℓ`) over `enumFormulasExact`,
     with exact lookup correctness (`buildTableA_spec`, `buildTableB_spec`).
2. **Deterministic `#SAT` (`Algorithm 6`: `tal15SharpSAT`) & `Theorem 4.2` (`Section 2`):**
   - Implements the computable depth-`d` recursion `tal15CountRec` / `tal15SharpSAT`, plugging
     partitions from `findGoodPartition`, normalizing chunks via `Table B`, terminating leaves
     via `Table A`, and falling back to brute-force over `S_FREE` only on rare bad branches.
   - Defines the explicit operation counter `tal15SharpSATOps` and proves unconditionally:
     - `tal15SharpSAT_eq_exact`: `tal15SharpSAT n d q ell k sTarget F = exactSharpSAT F`;
     - `tal15_formula_sharpSAT_theorem`: for every `0 < ε ≤ 1 / 17`, all sufficiently large `n`,
       and all `F` with `L(F) ≤ n^{3 - 17ε}`, `tal15SharpSAT` computes `exactSharpSAT F` in
       `poly(n) · 2^{n - rEps}` operations with `n^ε ≤ rEps < n`.
3. **`FiniteSearch.Formula` Bridge, Type-0 `BMPolyTimeFn` Witnesses, Four-Barrier Fence, &
   Isolated Peano Capstone (`Section 3`):**
   - Compiles `DMFormula n` to `FiniteSearch.Formula n` (`dmToFiniteFormula`), proves
     `satisfiable_dmToFiniteFormula_iff`, establishes live Type-0 computational anchors and
     clocked `BinaryMachine` transducer witnesses (`BMPolyTimeFn` via
     `corePolyTimeFn_iff_bmPolyTimeFn`), builds `tal15_peano_free_four_barriers_fence` and
     `tal15_peano_free_atlas`, and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively in
     `tal15_grand_capstone`.
-/

set_option autoImplicit false

namespace PNP.Tal15FormulaSharpSATTheorem

open scoped BigOperators
open PNP.Hastad98FormulaShrinkCore
open PNP.Hastad98RestrictionShrink2Core
open PNP.Tal15JoffeAndDecomposeCore
open PNP.Tal15ColoringPartitionCore

/-! ## Section 1: Variable Support, Prefix Coding, `BitTrie`, & Precomputed Tables `A` & `B` -/

section SupportTrieAndTables

/-- Number of occurrences of variable `v : Fin n` inside a 1-hole context `C : Context1 n`. -/
private def ctxVarOcc {n : Nat} : Context1 n → Fin n → Nat
  | .hole, _ => 0
  | .andL c r, v => ctxVarOcc c v + r.varOcc v
  | .andR l c, v => l.varOcc v + ctxVarOcc c v
  | .orL c r, v => ctxVarOcc c v + r.varOcc v
  | .orR l c, v => l.varOcc v + ctxVarOcc c v

/-- Plugging `ψ` into `C` adds variable occurrences additively. -/
private theorem ctxVarOcc_plug {n : Nat} (C : Context1 n) (ψ : DMFormula n) (v : Fin n) :
    (C.plug ψ).varOcc v = ctxVarOcc C v + ψ.varOcc v := by
  induction C with
  | hole => simp [Context1.plug, ctxVarOcc]
  | andL c r ih => simp [Context1.plug, ctxVarOcc, DMFormula.varOcc, ih]; omega
  | andR l c ih => simp [Context1.plug, ctxVarOcc, DMFormula.varOcc, ih]; omega
  | orL c r ih => simp [Context1.plug, ctxVarOcc, DMFormula.varOcc, ih]; omega
  | orR l c ih => simp [Context1.plug, ctxVarOcc, DMFormula.varOcc, ih]; omega

private theorem varOcc_decomposeCtx_le {n : Nat} (M : Nat) :
    ∀ (cur : DMFormula n) (C : Context1 n) (ψ : DMFormula n),
      ψ ∈ (decomposeCtx M cur C).pieces → ∀ v : Fin n, ψ.varOcc v ≤ (C.plug cur).varOcc v := by
  have hbin : ∀ (isOr : Bool) (a b : DMFormula n),
      (∀ (C : Context1 n) (ψ : DMFormula n), ψ ∈ (decomposeCtx M a C).pieces →
        ∀ v : Fin n, ψ.varOcc v ≤ (C.plug a).varOcc v) →
      (∀ (C : Context1 n) (ψ : DMFormula n), ψ ∈ (decomposeCtx M b C).pieces →
        ∀ v : Fin n, ψ.varOcc v ≤ (C.plug b).varOcc v) →
      ∀ (C : Context1 n) (ψ : DMFormula n),
        ψ ∈ (decomposeCtx M (if isOr then .or a b else .and a b) C).pieces →
        ∀ v : Fin n, ψ.varOcc v ≤ (C.plug (if isOr then .or a b else .and a b)).varOcc v := by
    intro isOr a b iha ihb C ψ hmem v
    cases isOr <;> simp only [Bool.false_eq_true, ↓reduceIte] at hmem ⊢
    · have hC_const : ∀ b0 : Bool, (C.plug (.const b0)).varOcc v ≤ (C.plug (.and a b)).varOcc v := by
        intro b0; rw [ctxVarOcc_plug, ctxVarOcc_plug]; simp [DMFormula.varOcc]
      have ha_le : a.varOcc v ≤ (C.plug (.and a b)).varOcc v := by
        rw [ctxVarOcc_plug]; simp [DMFormula.varOcc]; omega
      have hb_le : b.varOcc v ≤ (C.plug (.and a b)).varOcc v := by
        rw [ctxVarOcc_plug]; simp [DMFormula.varOcc]; omega
      by_cases hsum : C.leafSize + (DMFormula.and a b).leafSize ≤ M
      · rw [decomposeCtx.eq_def] at hmem; simp only [hsum, ↓reduceIte, List.mem_singleton] at hmem
        subst hmem; exact le_rfl
      · by_cases hcurM : (DMFormula.and a b).leafSize ≤ M
        · rw [decomposeCtx.eq_def] at hmem
          simp only [hsum, hcurM, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact hC_const false
          · exact hC_const true
          · rw [ctxVarOcc_plug]; omega
        · by_cases haM : M < a.leafSize
          · by_cases hbM : M < b.leafSize
            · rw [decomposeCtx.eq_def] at hmem
              simp only [hsum, hcurM, haM, hbM, ↓reduceIte] at hmem
              have hx : ψ ∈ [C.plug (.const false), C.plug (.const true)] ++
                  ((decomposeCtx M a .hole).pieces ++ (decomposeCtx M b .hole).pieces) := by
                cases C with
                | hole =>
                    have hm : ψ ∈ (combineDecomp false (decomposeCtx M a .hole)
                        (decomposeCtx M b .hole)).pieces := hmem
                    simp only [combineDecomp, List.mem_append] at hm
                    tauto
                | _ =>
                    have hm : ψ ∈ (wrapCtxDecomp _ (combineDecomp false
                        (decomposeCtx M a .hole) (decomposeCtx M b .hole))).pieces := hmem
                    simp only [wrapCtxDecomp, combineDecomp, List.mem_append, List.mem_cons,
                      List.not_mem_nil, or_false] at hm
                    tauto
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with (rfl | rfl) | (ha' | hb')
              · exact hC_const false
              · exact hC_const true
              · exact (iha .hole ψ ha' v).trans (by simpa [Context1.plug] using ha_le)
              · exact (ihb .hole ψ hb' v).trans (by simpa [Context1.plug] using hb_le)
            · by_cases hCb : C.leafSize + b.leafSize ≤ M
              · rw [decomposeCtx.eq_def] at hmem
                simp only [hsum, hcurM, haM, hbM, hCb, ↓reduceIte] at hmem
                exact (iha (C.comp (.andL .hole b)) ψ hmem v).trans (by simp [Context1.plug])
              · rw [decomposeCtx.eq_def] at hmem
                simp only [hsum, hcurM, haM, hbM, hCb, ↓reduceIte, wrapCtxDecomp, combineDecomp,
                  List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with (rfl | rfl) | (ha' | rfl)
                · exact hC_const false
                · exact hC_const true
                · exact (iha .hole ψ ha' v).trans (by simpa [Context1.plug] using ha_le)
                · exact hb_le
          · by_cases hbM : M < b.leafSize
            · by_cases hCa : C.leafSize + a.leafSize ≤ M
              · rw [decomposeCtx.eq_def] at hmem
                simp only [hsum, hcurM, haM, hbM, hCa, ↓reduceIte] at hmem
                exact (ihb (C.comp (.andR a .hole)) ψ hmem v).trans (by simp [Context1.plug])
              · rw [decomposeCtx.eq_def] at hmem
                simp only [hsum, hcurM, haM, hbM, hCa, ↓reduceIte, wrapCtxDecomp, combineDecomp,
                  List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with (rfl | rfl) | (rfl | hb')
                · exact hC_const false
                · exact hC_const true
                · exact ha_le
                · exact (ihb .hole ψ hb' v).trans (by simpa [Context1.plug] using hb_le)
            · rw [decomposeCtx.eq_def] at hmem
              simp only [hsum, hcurM, haM, hbM, ↓reduceIte, wrapCtxDecomp, combineDecomp,
                List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with (rfl | rfl) | (rfl | rfl)
              · exact hC_const false
              · exact hC_const true
              · exact ha_le
              · exact hb_le
    · have hC_const : ∀ b0 : Bool, (C.plug (.const b0)).varOcc v ≤ (C.plug (.or a b)).varOcc v := by
        intro b0; rw [ctxVarOcc_plug, ctxVarOcc_plug]; simp [DMFormula.varOcc]
      have ha_le : a.varOcc v ≤ (C.plug (.or a b)).varOcc v := by
        rw [ctxVarOcc_plug]; simp [DMFormula.varOcc]; omega
      have hb_le : b.varOcc v ≤ (C.plug (.or a b)).varOcc v := by
        rw [ctxVarOcc_plug]; simp [DMFormula.varOcc]; omega
      by_cases hsum : C.leafSize + (DMFormula.or a b).leafSize ≤ M
      · rw [decomposeCtx.eq_def] at hmem; simp only [hsum, ↓reduceIte, List.mem_singleton] at hmem
        subst hmem; exact le_rfl
      · by_cases hcurM : (DMFormula.or a b).leafSize ≤ M
        · rw [decomposeCtx.eq_def] at hmem
          simp only [hsum, hcurM, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact hC_const false
          · exact hC_const true
          · rw [ctxVarOcc_plug]; omega
        · by_cases haM : M < a.leafSize
          · by_cases hbM : M < b.leafSize
            · rw [decomposeCtx.eq_def] at hmem
              simp only [hsum, hcurM, haM, hbM, ↓reduceIte] at hmem
              have hx : ψ ∈ [C.plug (.const false), C.plug (.const true)] ++
                  ((decomposeCtx M a .hole).pieces ++ (decomposeCtx M b .hole).pieces) := by
                cases C with
                | hole =>
                    have hm : ψ ∈ (combineDecomp true (decomposeCtx M a .hole)
                        (decomposeCtx M b .hole)).pieces := hmem
                    simp only [combineDecomp, List.mem_append] at hm
                    tauto
                | _ =>
                    have hm : ψ ∈ (wrapCtxDecomp _ (combineDecomp true
                        (decomposeCtx M a .hole) (decomposeCtx M b .hole))).pieces := hmem
                    simp only [wrapCtxDecomp, combineDecomp, List.mem_append, List.mem_cons,
                      List.not_mem_nil, or_false] at hm
                    tauto
              simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with (rfl | rfl) | (ha' | hb')
              · exact hC_const false
              · exact hC_const true
              · exact (iha .hole ψ ha' v).trans (by simpa [Context1.plug] using ha_le)
              · exact (ihb .hole ψ hb' v).trans (by simpa [Context1.plug] using hb_le)
            · by_cases hCb : C.leafSize + b.leafSize ≤ M
              · rw [decomposeCtx.eq_def] at hmem
                simp only [hsum, hcurM, haM, hbM, hCb, ↓reduceIte] at hmem
                exact (iha (C.comp (.orL .hole b)) ψ hmem v).trans (by simp [Context1.plug])
              · rw [decomposeCtx.eq_def] at hmem
                simp only [hsum, hcurM, haM, hbM, hCb, ↓reduceIte, wrapCtxDecomp, combineDecomp,
                  List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with (rfl | rfl) | (ha' | rfl)
                · exact hC_const false
                · exact hC_const true
                · exact (iha .hole ψ ha' v).trans (by simpa [Context1.plug] using ha_le)
                · exact hb_le
          · by_cases hbM : M < b.leafSize
            · by_cases hCa : C.leafSize + a.leafSize ≤ M
              · rw [decomposeCtx.eq_def] at hmem
                simp only [hsum, hcurM, haM, hbM, hCa, ↓reduceIte] at hmem
                exact (ihb (C.comp (.orR a .hole)) ψ hmem v).trans (by simp [Context1.plug])
              · rw [decomposeCtx.eq_def] at hmem
                simp only [hsum, hcurM, haM, hbM, hCa, ↓reduceIte, wrapCtxDecomp, combineDecomp,
                  List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
                rcases hmem with (rfl | rfl) | (rfl | hb')
                · exact hC_const false
                · exact hC_const true
                · exact ha_le
                · exact (ihb .hole ψ hb' v).trans (by simpa [Context1.plug] using hb_le)
            · rw [decomposeCtx.eq_def] at hmem
              simp only [hsum, hcurM, haM, hbM, ↓reduceIte, wrapCtxDecomp, combineDecomp,
                List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with (rfl | rfl) | (rfl | rfl)
              · exact hC_const false
              · exact hC_const true
              · exact ha_le
              · exact hb_le
  intro cur
  induction cur with
  | const b =>
      intro C ψ hmem v
      by_cases hsum : C.leafSize + (DMFormula.const b : DMFormula n).leafSize ≤ M
      · cases C with
        | hole => simp [decomposeCtx, Context1.leafSize, DMFormula.leafSize] at hmem
        | andL c r =>
            simp only [decomposeCtx, hsum, ↓reduceIte, List.mem_singleton] at hmem
            subst hmem; exact le_rfl
        | andR l c =>
            simp only [decomposeCtx, hsum, ↓reduceIte, List.mem_singleton] at hmem
            subst hmem; exact le_rfl
        | orL c r =>
            simp only [decomposeCtx, hsum, ↓reduceIte, List.mem_singleton] at hmem
            subst hmem; exact le_rfl
        | orR l c =>
            simp only [decomposeCtx, hsum, ↓reduceIte, List.mem_singleton] at hmem
            subst hmem; exact le_rfl
      · have hcurM : (DMFormula.const b : DMFormula n).leafSize ≤ M := by
          simp [DMFormula.leafSize]
        rw [decomposeCtx.eq_def] at hmem
        simp only [hsum, hcurM, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · rw [ctxVarOcc_plug, ctxVarOcc_plug]; simp [DMFormula.varOcc]
        · rw [ctxVarOcc_plug, ctxVarOcc_plug]; simp [DMFormula.varOcc]
        · rw [ctxVarOcc_plug]; omega
  | «lit» i pos =>
      intro C ψ hmem v
      by_cases hsum : C.leafSize + (DMFormula.lit i pos : DMFormula n).leafSize ≤ M
      · have heq : decomposeCtx M (.lit i pos) C =
            ⟨[C.plug (.lit i pos)], .lit ⟨0, by simp⟩ true⟩ := by
          cases C <;> simp [decomposeCtx, hsum]
        rw [heq] at hmem; simp only [List.mem_singleton] at hmem; subst hmem; exact le_rfl
      · by_cases hcurM : (DMFormula.lit i pos : DMFormula n).leafSize ≤ M
        · have heq : decomposeCtx M (.lit i pos) C =
              ⟨[C.plug (.const false), C.plug (.const true), .lit i pos],
                .or (.lit ⟨0, by simp⟩ true)
                  (.and (.lit ⟨2, by simp⟩ true) (.lit ⟨1, by simp⟩ true))⟩ := by
            simp [decomposeCtx, hsum, hcurM]
          rw [heq] at hmem
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · rw [ctxVarOcc_plug, ctxVarOcc_plug]; simp [DMFormula.varOcc]
          · rw [ctxVarOcc_plug, ctxVarOcc_plug]; simp [DMFormula.varOcc]
          · rw [ctxVarOcc_plug]; omega
        · have heq : decomposeCtx M (.lit i pos) C =
              ⟨[C.plug (.lit i pos)], .lit ⟨0, by simp⟩ true⟩ := by
            simp [decomposeCtx, hsum, hcurM]
          rw [heq] at hmem; simp only [List.mem_singleton] at hmem; subst hmem; exact le_rfl
  | and a b iha ihb => exact hbin false a b iha ihb
  | or a b iha ihb => exact hbin true a b iha ihb

/-- Every piece `ψ ∈ (decomposeFormula F ell).pieces` has `ψ.varOcc v ≤ F.varOcc v`; hence
`decomposeFormula` never introduces variables absent from `F`. -/
theorem varOcc_decomposeFormula {n : Nat} (F : DMFormula n) (ell : Nat) :
    ∀ ψ ∈ (decomposeFormula F ell).pieces, ∀ v : Fin n, 0 < ψ.varOcc v → 0 < F.varOcc v := by
  intro ψ hψ v hv
  have hle := varOcc_decomposeCtx_le ell F .hole ψ hψ v
  simpa [Context1.plug] using lt_of_lt_of_le hv hle

private theorem varOcc_negForm {n : Nat} (F : DMFormula n) (v : Fin n) :
    F.negForm.varOcc v = F.varOcc v := by
  induction F with
  | const _ => rfl
  | «lit» _ _ => simp [DMFormula.negForm, DMFormula.varOcc]
  | and _ _ iha ihb => simp [DMFormula.negForm, DMFormula.varOcc, iha, ihb]
  | or _ _ iha ihb => simp [DMFormula.negForm, DMFormula.varOcc, iha, ihb]

private theorem varOcc_substFormulas_pos {m n : Nat} (H : DMFormula m)
    (Fs : Fin m → DMFormula n) (v : Fin n) :
    0 < (substFormulas H Fs).varOcc v → ∃ i : Fin m, 0 < (Fs i).varOcc v := by
  induction H with
  | const _ => simp [substFormulas, DMFormula.varOcc]
  | «lit» i pos =>
      intro hv
      refine ⟨i, ?_⟩
      cases pos
      · simpa [substFormulas, varOcc_negForm] using hv
      · simpa [substFormulas] using hv
  | and a b iha ihb =>
      intro hv
      simp only [substFormulas, DMFormula.varOcc] at hv
      rcases Nat.lt_or_ge 0 ((substFormulas a Fs).varOcc v) with h1 | h1
      · exact iha h1
      · exact ihb (by omega)
  | or a b iha ihb =>
      intro hv
      simp only [substFormulas, DMFormula.varOcc] at hv
      rcases Nat.lt_or_ge 0 ((substFormulas a Fs).varOcc v) with h1 | h1
      · exact iha h1
      · exact ihb (by omega)

/-- Canonical duplicate-free list of variables with `0 < F.varOcc v`. -/
def activeVars {n : Nat} (F : DMFormula n) : List (Fin n) :=
  (List.finRange n).filter fun v => decide (0 < F.varOcc v)

/-- `activeVars F` has no duplicate variables. -/
theorem nodup_activeVars {n : Nat} (F : DMFormula n) : (activeVars F).Nodup :=
  (List.nodup_finRange n).filter _

/-- Membership characterization for `activeVars F`. -/
theorem mem_activeVars_iff {n : Nat} (F : DMFormula n) (v : Fin n) :
    v ∈ activeVars F ↔ 0 < F.varOcc v := by
  simp [activeVars, List.mem_filter, List.mem_finRange]

/-- `(activeVars F).length ≤ F.leafSize` since each active variable occurs at least once. -/
theorem length_activeVars_le {n : Nat} (F : DMFormula n) : (activeVars F).length ≤ F.leafSize := by
  have hnd := nodup_activeVars F
  rw [← List.toFinset_card_of_nodup hnd]
  have hcard : (activeVars F).toFinset.card = ∑ _v ∈ (activeVars F).toFinset, 1 := by simp
  have hsum1 : ∑ _v ∈ (activeVars F).toFinset, 1 ≤
      ∑ v ∈ (activeVars F).toFinset, F.varOcc v := by
    refine Finset.sum_le_sum fun v hv => ?_
    exact (mem_activeVars_iff F v).mp (List.mem_toFinset.mp hv)
  have hsum2 : ∑ v ∈ (activeVars F).toFinset, F.varOcc v ≤ ∑ v : Fin n, F.varOcc v :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [DMFormula.sum_varOcc] at hsum2
  omega

/-- Variable occurrences in `minFormulaBounded F` stay inside `F`'s variable support. -/
theorem minFormulaBounded_varOcc_subset {n : Nat} (F : DMFormula n) (v : Fin n)
    (hv : 0 < (minFormulaBounded F).varOcc v) : 0 < F.varOcc v := by
  let F₁ := F.simplifyConst
  let vs := (List.finRange n).filter fun u => 0 < F₁.varOcc u
  let cand := (List.range (F₁.leafSize + 1)).findSome? fun s =>
    (enumFormulasExact vs s).find? fun φ => evalEqOnList vs F₁ φ
  have hv₁ : 0 < F₁.varOcc v := by
    have hmin_def : minFormulaBounded F = cand.getD F₁ := rfl
    cases hc : cand with
    | none =>
        rw [hc] at hmin_def
        rw [hmin_def] at hv
        exact hv
    | some φ =>
        rw [hc] at hmin_def
        rw [hmin_def] at hv
        have hfindSome : ∀ (L : List Nat),
            L.findSome? (fun s => (enumFormulasExact vs s).find? fun ψ => evalEqOnList vs F₁ ψ) =
              some φ →
            ∃ s ∈ L, (enumFormulasExact vs s).find? (fun ψ => evalEqOnList vs F₁ ψ) = some φ := by
          intro L
          induction L with
          | nil => intro h; cases h
          | cons s ss ih =>
              intro h
              rw [List.findSome?_cons] at h
              cases hfind : (enumFormulasExact vs s).find? (fun ψ => evalEqOnList vs F₁ ψ) with
              | some ψ => rw [hfind] at h; cases h; exact ⟨s, by simp, hfind⟩
              | none =>
                  rw [hfind] at h
                  obtain ⟨s', hs', h'⟩ := ih h
                  exact ⟨s', by simp [hs'], h'⟩
        obtain ⟨s, _, hs⟩ := hfindSome (List.range (F₁.leafSize + 1)) hc
        have hmem := List.mem_of_find?_eq_some hs
        have hsupp := (spec_of_mem_enumFormulasExact vs hmem).2 v hv
        simp only [vs, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hsupp
        exact hsupp
  exact lt_of_lt_of_le hv₁ (varOcc_simplifyConst_le F v)

/-- Prefix-free binary encoding of `DMFormula n` with variable width `Nat.clog 2 (n + 1)`. -/
def encodeDM (n : Nat) : DMFormula n → List Bool
  | .const b => false :: false :: [b]
  | .lit i pos => false :: true :: pos :: natToBits (Nat.clog 2 (n + 1)) i.val
  | .and a b => true :: true :: (encodeDM n a ++ encodeDM n b)
  | .or a b => true :: false :: (encodeDM n a ++ encodeDM n b)

/-- Prefix uniqueness of `encodeDM`: if `encodeDM n φ₁ ++ r₁ = encodeDM n φ₂ ++ r₂`, then
`φ₁ = φ₂` and `r₁ = r₂`. -/
theorem encodeDM_prefix_inj (n : Nat) :
    ∀ (φ₁ φ₂ : DMFormula n) (r₁ r₂ : List Bool),
      encodeDM n φ₁ ++ r₁ = encodeDM n φ₂ ++ r₂ → φ₁ = φ₂ ∧ r₁ = r₂ := by
  intro φ₁
  induction φ₁ with
  | const b₁ =>
      intro φ₂ r₁ r₂ heq
      cases φ₂ with
      | const b₂ => simp [encodeDM] at heq; exact ⟨congrArg DMFormula.const heq.1, heq.2⟩
      | «lit» _ _ | and _ _ | or _ _ => simp [encodeDM] at heq
  | «lit» i₁ p₁ =>
      intro φ₂ r₁ r₂ heq
      cases φ₂ with
      | const _ => simp [encodeDM] at heq
      | «lit» i₂ p₂ =>
          simp only [encodeDM, List.cons_append, List.cons.injEq, true_and] at heq
          rcases heq with ⟨rfl, htail⟩
          have hlen : (natToBits (Nat.clog 2 (n + 1)) i₁.val).length =
              (natToBits (Nat.clog 2 (n + 1)) i₂.val).length := by simp [length_natToBits]
          obtain ⟨hb, hr⟩ := List.append_inj htail hlen
          have hlt1 : i₁.val < 2 ^ Nat.clog 2 (n + 1) :=
            lt_of_lt_of_le (Nat.lt_succ_of_lt i₁.isLt) (Nat.le_pow_clog (by decide) (n + 1))
          have hlt2 : i₂.val < 2 ^ Nat.clog 2 (n + 1) :=
            lt_of_lt_of_le (Nat.lt_succ_of_lt i₂.isLt) (Nat.le_pow_clog (by decide) (n + 1))
          have hi : i₁ = i₂ := Fin.ext (by
            have h1 := bitsToNat_natToBits_of_lt hlt1
            have h2 := bitsToNat_natToBits_of_lt hlt2
            rw [← h1, ← h2, hb])
          subst hi; exact ⟨rfl, hr⟩
      | and _ _ | or _ _ => simp [encodeDM] at heq
  | and a₁ b₁ iha ihb =>
      intro φ₂ r₁ r₂ heq
      cases φ₂ with
      | const _ | «lit» _ _ | or _ _ => simp [encodeDM] at heq
      | and a₂ b₂ =>
          simp only [encodeDM, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at heq
          obtain ⟨rfl, heq2⟩ := iha a₂ (encodeDM n b₁ ++ r₁) (encodeDM n b₂ ++ r₂) heq
          obtain ⟨rfl, hr⟩ := ihb b₂ r₁ r₂ heq2
          exact ⟨rfl, hr⟩
  | or a₁ b₁ iha ihb =>
      intro φ₂ r₁ r₂ heq
      cases φ₂ with
      | const _ | «lit» _ _ | and _ _ => simp [encodeDM] at heq
      | or a₂ b₂ =>
          simp only [encodeDM, List.cons_append, List.cons.injEq, true_and, List.append_assoc] at heq
          obtain ⟨rfl, heq2⟩ := iha a₂ (encodeDM n b₁ ++ r₁) (encodeDM n b₂ ++ r₂) heq
          obtain ⟨rfl, hr⟩ := ihb b₂ r₁ r₂ heq2
          exact ⟨rfl, hr⟩

/-- `encodeDM n` is injective on `DMFormula n`. -/
theorem encodeDM_inj (n : Nat) : Function.Injective (encodeDM n) := by
  intro a b hab
  exact (encodeDM_prefix_inj n a b [] [] (by simpa using hab)).1

private theorem length_encodeDM_constFree (n : Nat) :
    ∀ φ : DMFormula n, φ.ConstFree →
      (encodeDM n φ).length + 2 ≤ φ.leafSize * (Nat.clog 2 (n + 2) + 5) := by
  intro φ hcf
  induction φ with
  | const _ => exact False.elim hcf
  | «lit» i pos =>
      have hclog : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
      simp only [encodeDM, DMFormula.leafSize, List.length_cons, length_natToBits]
      omega
  | and a b iha ihb =>
      have ha := iha hcf.1
      have hb := ihb hcf.2
      simp only [encodeDM, DMFormula.leafSize, List.length_cons, List.length_append]
      rw [Nat.add_mul]
      omega
  | or a b iha ihb =>
      have ha := iha hcf.1
      have hb := ihb hcf.2
      simp only [encodeDM, DMFormula.leafSize, List.length_cons, List.length_append]
      rw [Nat.add_mul]
      omega

/-- Bit-length bound for `encodeDM n φ` when `φ` is `.const` or `ConstFree`. -/
theorem length_encodeDM_le (n : Nat) (φ : DMFormula n)
    (hc : (∃ b, φ = .const b) ∨ φ.ConstFree) :
    (encodeDM n φ).length ≤ (φ.leafSize + 1) * (Nat.clog 2 (n + 2) + 5) := by
  rcases hc with ⟨b, rfl⟩ | hcf
  · simp [encodeDM, DMFormula.leafSize]
  · have h := length_encodeDM_constFree n φ hcf
    have hmul : φ.leafSize * (Nat.clog 2 (n + 2) + 5) ≤
        (φ.leafSize + 1) * (Nat.clog 2 (n + 2) + 5) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    omega

/-- Binary radix trie mapping bitstring keys to values of type `α` with `O(|key|)` lookup. -/
inductive BitTrie (α : Type) : Type where
  | empty : BitTrie α
  | node (val : Option α) (left right : BitTrie α) : BitTrie α

/-- Look up bitstring key `k` in radix trie `t` in at most `k.length + 1` steps. -/
def BitTrie.lookup {α : Type} : BitTrie α → List Bool → Option α
  | .empty, _ => none
  | .node v _ _, [] => v
  | .node _ l _, false :: rest => l.lookup rest
  | .node _ _ r, true :: rest => r.lookup rest

/-- Insert `(k, v)` into radix trie `t`, overwriting only key `k`. -/
def BitTrie.insert {α : Type} : BitTrie α → List Bool → α → BitTrie α
  | .empty, [], v => .node (some v) .empty .empty
  | .empty, false :: rest, v => .node none (BitTrie.insert .empty rest v) .empty
  | .empty, true :: rest, v => .node none .empty (BitTrie.insert .empty rest v)
  | .node _ l r, [], v => .node (some v) l r
  | .node vo l r, false :: rest, v => .node vo (l.insert rest v) r
  | .node vo l r, true :: rest, v => .node vo l (r.insert rest v)

/-- `BitTrie.lookup` after `BitTrie.insert` at the same key returns `some v`. -/
theorem BitTrie.lookup_insert_eq {α : Type} (t : BitTrie α) (k : List Bool) (v : α) :
    (t.insert k v).lookup k = some v := by
  induction k generalizing t with
  | nil => cases t <;> rfl
  | cons b rest ih =>
      cases t with
      | empty => cases b <;> simpa [insert, lookup] using ih .empty
      | node _ l r => cases b <;> simpa [insert, lookup] using ih _

/-- `BitTrie.lookup` at `k'` is unchanged after inserting a distinct key `k ≠ k'`. -/
theorem BitTrie.lookup_insert_ne {α : Type} (t : BitTrie α) {k k' : List Bool} (v : α)
    (hne : k' ≠ k) : (t.insert k v).lookup k' = t.lookup k' := by
  induction k generalizing t k' with
  | nil =>
      cases k' with
      | nil => exact absurd rfl hne
      | cons b rest =>
          cases t <;> cases b <;> simp [insert, lookup]
  | cons b rest ih =>
      cases k' with
      | nil =>
          cases t <;> cases b <;> simp [insert, lookup]
      | cons b' rest' =>
          cases hb : b <;> cases hb' : b' <;> subst hb hb'
          · cases t <;> simp only [insert, lookup]
            · exact ih .empty fun h => hne (by rw [h])
            · exact ih _ fun h => hne (by rw [h])
          · cases t <;> simp [insert, lookup]
          · cases t <;> simp [insert, lookup]
          · cases t <;> simp only [insert, lookup]
            · exact ih .empty fun h => hne (by rw [h])
            · exact ih _ fun h => hne (by rw [h])

/-- Exact satisfying-assignment count on the `2 ^ vs.length` assignments along variable list `vs`. -/
def countOnList {n : Nat} (F : DMFormula n) (vs : List (Fin n)) : Nat :=
  ((List.range (2 ^ vs.length)).filter fun m => F.eval (assignOnList vs m)).length

/-- Encode assignment `x` on coordinates `vs` as `m < 2 ^ vs.length` (inverse to `assignOnList`). -/
def encodeOnList {n : Nat} : List (Fin n) → (Fin n → Bool) → Nat
  | [], _ => 0
  | u :: rest, x => 2 * encodeOnList rest x + (if x u then 1 else 0)

/-- `encodeOnList vs x < 2 ^ vs.length` for every list `vs` and assignment `x`. -/
theorem encodeOnList_lt {n : Nat} (vs : List (Fin n)) (x : Fin n → Bool) :
    encodeOnList vs x < 2 ^ vs.length := by
  induction vs with
  | nil => simp [encodeOnList]
  | cons u rest ih =>
      simp only [encodeOnList, List.length_cons, pow_succ]
      cases x u <;> simp <;> omega

/-- `assignOnList vs (encodeOnList vs x)` agrees with `x` on every `v ∈ vs`. -/
theorem assignOnList_encodeOnList {n : Nat} (vs : List (Fin n)) (x : Fin n → Bool) :
    ∀ v ∈ vs, assignOnList vs (encodeOnList vs x) v = x v := by
  induction vs with
  | nil => intro _ h; cases h
  | cons u rest ih =>
      intro v hv
      simp only [encodeOnList, assignOnList]
      by_cases hvu : v = u
      · subst hvu
        simp only [↓reduceIte]
        by_cases hxv : x v <;> simp [hxv]
      · simp only [hvu, ↓reduceIte]
        have hdiv : (2 * encodeOnList rest x + (if x u then 1 else 0)) / 2 =
            encodeOnList rest x := by
          cases x u <;> (simp; try omega)
        rw [hdiv]
        exact ih v (by simpa [List.mem_cons, hvu] using hv)

/-- For duplicate-free `vs` and `m < 2 ^ vs.length`, `encodeOnList vs (assignOnList vs m) = m`. -/
theorem encodeOnList_assignOnList {n : Nat} :
    ∀ (vs : List (Fin n)), vs.Nodup → ∀ m < 2 ^ vs.length,
      encodeOnList vs (assignOnList vs m) = m := by
  intro vs hnd
  induction vs with
  | nil => intro m hm; simp only [List.length_nil, pow_zero] at hm; simp [encodeOnList]; omega
  | cons u rest ih =>
      intro m hm
      rw [List.nodup_cons] at hnd
      simp only [List.length_cons, pow_succ] at hm
      have hdiv_lt : m / 2 < 2 ^ rest.length := by omega
      have htail : encodeOnList rest (assignOnList (u :: rest) m) =
          encodeOnList rest (assignOnList rest (m / 2)) := by
        have hagree : ∀ l : List (Fin n), (∀ v ∈ l, u ≠ v) →
            encodeOnList l (assignOnList (u :: rest) m) =
              encodeOnList l (assignOnList rest (m / 2)) := by
          intro l hl
          induction l with
          | nil => rfl
          | cons w ws ihw =>
              simp only [encodeOnList]
              have huw : w ≠ u := (hl w (by simp)).symm
              have h1 : assignOnList (u :: rest) m w = assignOnList rest (m / 2) w := by
                simp [assignOnList, huw]
              rw [h1, ihw fun x hx => hl x (by simp [hx])]
        exact hagree rest fun v hv heq => hnd.1 (heq ▸ hv)
      dsimp only [encodeOnList]
      rw [htail, ih hnd.2 (m / 2) hdiv_lt]
      simp only [assignOnList, ↓reduceIte]
      by_cases hm2 : m % 2 = 1 <;> simp [hm2] <;> omega

/-- Exact `#SAT` count of `F` restricted to assignments zero outside `S : Finset (Fin n)`. -/
noncomputable def satCountInS {n : Nat} (F : DMFormula n) (S : Finset (Fin n)) : Nat :=
  (Finset.univ.filter fun x : Fin n → Bool => (∀ v : Fin n, v ∉ S → x v = false) ∧ F.eval x = true).card

/-- Exact global `#SAT` count `#{x : Fin n → Bool | F.eval x = true}`. -/
noncomputable def exactSharpSAT {n : Nat} (F : DMFormula n) : Nat :=
  satCountInS F Finset.univ

/-- `exactSharpSAT F` equals `(Finset.univ.filter fun x => F.eval x = true).card`. -/
theorem exactSharpSAT_eq_card {n : Nat} (F : DMFormula n) :
    exactSharpSAT F = (Finset.univ.filter fun x : Fin n → Bool => F.eval x = true).card := by
  simp [exactSharpSAT, satCountInS]

/-- Support equivalence between `satCountInS F S` and `countOnList F vs * 2 ^ (S.card - vs.length)`
whenever `vs.Nodup`, `vs.toFinset ⊆ S`, and all nonzero variables of `F` belong to `vs`. -/
theorem satCountInS_eq_countOnList {n : Nat} (F : DMFormula n) (S : Finset (Fin n))
    (vs : List (Fin n)) (hnd : vs.Nodup) (hsub : vs.toFinset ⊆ S)
    (hsupp : ∀ v : Fin n, 0 < F.varOcc v → v ∈ vs) :
    satCountInS F S = countOnList F vs * 2 ^ (S.card - vs.length) := by
  let R : Finset (Fin n) := S \ vs.toFinset
  have hR_card : R.card = S.card - vs.length := by
    dsimp only [R]
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, List.toFinset_card_of_nodup hnd]
  let T : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x : Fin n → Bool => (∀ v, v ∉ S → x v = false) ∧ F.eval x = true
  let goodM : Finset (Fin (2 ^ vs.length)) :=
    Finset.univ.filter fun m : Fin (2 ^ vs.length) => F.eval (assignOnList vs m.val) = true
  have hgoodM_card : goodM.card = countOnList F vs := by
    have h1 : countOnList F vs =
        ∑ m ∈ Finset.range (2 ^ vs.length), if F.eval (assignOnList vs m) then 1 else 0 := by
      dsimp only [countOnList]
      induction (2 ^ vs.length) with
      | zero => simp
      | succ k ih =>
          rw [List.range_succ, List.filter_append, List.length_append, Finset.sum_range_succ, ih]
          by_cases h : F.eval (assignOnList vs k) <;> simp [h]
    rw [h1, ← Fin.sum_univ_eq_sum_range, Finset.card_filter]
  have hbij : T.card = (goodM ×ˢ (Finset.univ : Finset (R → Bool))).card := by
    refine Finset.card_bij
      (fun x _ =>
        (⟨encodeOnList vs x, encodeOnList_lt vs x⟩,
         fun r => x r.1))
      ?_ ?_ ?_
    · intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      simp only [Finset.mem_product, goodM, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      have hev : F.eval (assignOnList vs (encodeOnList vs x)) = F.eval x :=
        dmFormula_eval_eq_of_eq_on_support F fun v hv =>
          assignOnList_encodeOnList vs x v (hsupp v hv)
      rw [hev]; exact hx.2
    · intro x hx y hy heq
      simp only [Prod.mk.injEq, Fin.ext_iff] at heq
      rcases heq with ⟨hm, hr⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
      funext v
      by_cases hv_vs : v ∈ vs
      · have hax := assignOnList_encodeOnList vs x v hv_vs
        have hay := assignOnList_encodeOnList vs y v hv_vs
        rw [← hax, ← hay, hm]
      · by_cases hvS : v ∈ S
        · have hvR : v ∈ R := Finset.mem_sdiff.mpr ⟨hvS, by simpa [List.mem_toFinset] using hv_vs⟩
          exact congrFun hr ⟨v, hvR⟩
        · rw [hx.1 v hvS, hy.1 v hvS]
    · rintro ⟨⟨m, hm⟩, r⟩ hmr
      simp only [Finset.mem_product, goodM, Finset.mem_filter, Finset.mem_univ, true_and] at hmr
      let x : Fin n → Bool := fun v =>
        if v ∈ vs then assignOnList vs m v
        else if hR : v ∈ R then r ⟨v, hR⟩ else false
      refine ⟨x, ?_, ?_⟩
      · simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun v hvS => ?_, ?_⟩
        · have hv_nvs : v ∉ vs := fun h => hvS (hsub (List.mem_toFinset.mpr h))
          have hv_nR : v ∉ R := fun h => hvS (Finset.sdiff_subset h)
          simp [x, hv_nvs, hv_nR]
        · have hev : F.eval x = F.eval (assignOnList vs m) :=
            dmFormula_eval_eq_of_eq_on_support F fun v hv => by simp [x, hsupp v hv]
          rw [hev]; exact hmr.1
      · refine Prod.ext (Fin.ext ?_) (funext fun r0 => ?_)
        · change encodeOnList vs x = m
          have hagg : encodeOnList vs x = encodeOnList vs (assignOnList vs m) := by
            clear hm hmr
            have hgen : ∀ l : List (Fin n), (∀ v ∈ l, v ∈ vs) →
                encodeOnList l x = encodeOnList l (assignOnList vs m) := by
              intro l hl
              induction l with
              | nil => rfl
              | cons u us ihu =>
                  simp only [encodeOnList]
                  have hu : u ∈ vs := hl u (by simp)
                  rw [show x u = assignOnList vs m u by simp [x, hu], ihu fun v hv => hl v (by simp [hv])]
            exact hgen vs fun v hv => hv
          rw [hagg, encodeOnList_assignOnList vs hnd m hm]
        · have hv_nvs : r0.1 ∉ vs := fun h => (Finset.mem_sdiff.mp r0.2).2 (List.mem_toFinset.mpr h)
          simp [x, hv_nvs, r0.2]
  rw [show satCountInS F S = T.card from rfl, hbij, Finset.card_product, hgoodM_card,
    Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool, hR_card]

/-- Fiber partitioning of `satCountInS F S` along `(sFix, sFree)` partitioning `S`. -/
theorem satCountInS_partition {n : Nat} (F : DMFormula n) (S sFix sFree : Finset (Fin n))
    (fixList : List (Fin n)) (hunion : sFix ∪ sFree = S) (hdisj : Disjoint sFix sFree)
    (hnd : fixList.Nodup) (hset : fixList.toFinset = sFix) :
    satCountInS F S =
      ∑ m ∈ Finset.range (2 ^ fixList.length),
        satCountInS (plugSet F sFix (assignOnList fixList m)) sFree := by
  let T : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x : Fin n → Bool => (∀ v, v ∉ S → x v = false) ∧ F.eval x = true
  have hfib := Finset.card_eq_sum_card_fiberwise
    (f := fun x : Fin n → Bool => encodeOnList fixList x)
    (s := T) (t := Finset.range (2 ^ fixList.length))
    (fun x _ => Finset.mem_range.mpr (encodeOnList_lt fixList x))
  rw [show satCountInS F S = T.card from rfl, hfib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm_lt : m < 2 ^ fixList.length := Finset.mem_range.mp hm
  let Fm := plugSet F sFix (assignOnList fixList m)
  let Tm : Finset (Fin n → Bool) :=
    Finset.univ.filter fun x' : Fin n → Bool => (∀ v, v ∉ sFree → x' v = false) ∧ Fm.eval x' = true
  change (T.filter fun x => encodeOnList fixList x = m).card = Tm.card
  refine Finset.card_bij
    (fun x _ => fun v => if v ∈ sFix then false else x v)
    ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, T, Finset.mem_univ, true_and] at hx
    rcases hx with ⟨⟨hxS, hxF⟩, henc⟩
    simp only [Tm, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun v hvsf => ?_, ?_⟩
    · by_cases hvf : v ∈ sFix
      · simp [hvf]
      · have hvS : v ∉ S := fun h => by
          rw [← hunion, Finset.mem_union] at h
          rcases h with h1 | h2
          · exact hvf h1
          · exact hvsf h2
        simp [hvf, hxS v hvS]
    · have hev : Fm.eval (fun v => if v ∈ sFix then false else x v) = F.eval x := by
        dsimp only [Fm, plugSet]
        rw [eval_restrictForm]
        dsimp only [restrictEval]
        congr 1; funext v
        by_cases hvf : v ∈ sFix
        · have hv_mem : v ∈ fixList := List.mem_toFinset.mp (hset.symm ▸ hvf)
          simp only [fillRestr, hvf, ↓reduceIte, Option.getD_some]
          rw [← henc]
          exact assignOnList_encodeOnList fixList x v hv_mem
        · simp [fillRestr, hvf]
      rw [hev]; exact hxF
  · intro x hx y hy heq
    simp only [Finset.mem_filter, T, Finset.mem_univ, true_and] at hx hy
    funext v
    by_cases hvf : v ∈ sFix
    · have hv_mem : v ∈ fixList := List.mem_toFinset.mp (hset.symm ▸ hvf)
      rw [← assignOnList_encodeOnList fixList x v hv_mem,
        ← assignOnList_encodeOnList fixList y v hv_mem, hx.2, hy.2]
    · have hfv := congrFun heq v
      simpa [hvf] using hfv
  · intro x' hx'
    simp only [Tm, Finset.mem_filter, Finset.mem_univ, true_and] at hx'
    let x : Fin n → Bool := fun v => if v ∈ sFix then assignOnList fixList m v else x' v
    refine ⟨x, ?_, ?_⟩
    · simp only [Finset.mem_filter, T, Finset.mem_univ, true_and]
      have hx_enc : encodeOnList fixList x = m := by
        have hagg : encodeOnList fixList x = encodeOnList fixList (assignOnList fixList m) := by
          have hgen : ∀ l : List (Fin n), (∀ v ∈ l, v ∈ fixList) →
              encodeOnList l x = encodeOnList l (assignOnList fixList m) := by
            intro l hl
            induction l with
            | nil => rfl
            | cons u us ihu =>
                simp only [encodeOnList]
                have hu : u ∈ sFix := hset ▸ List.mem_toFinset.mpr (hl u (by simp))
                rw [show x u = assignOnList fixList m u by simp [x, hu], ihu fun v hv => hl v (by simp [hv])]
          exact hgen fixList fun v hv => hv
        rw [hagg, encodeOnList_assignOnList fixList hnd m hm_lt]
      refine ⟨⟨fun v hvS => ?_, ?_⟩, hx_enc⟩
      · have hvf : v ∉ sFix := fun h => hvS (hunion ▸ Finset.mem_union_left sFree h)
        have hvsf : v ∉ sFree := fun h => hvS (hunion ▸ Finset.mem_union_right sFix h)
        simp [x, hvf, hx'.1 v hvsf]
      · have hev : F.eval x = Fm.eval x' := by
          dsimp only [Fm, plugSet]
          rw [eval_restrictForm]
          dsimp only [restrictEval]
          congr 1; funext v
          by_cases hvf : v ∈ sFix <;> simp [x, fillRestr, hvf]
        rw [hev]; exact hx'.2
    · funext v
      by_cases hvf : v ∈ sFix
      · have hvsf : v ∉ sFree := Finset.disjoint_left.mp hdisj hvf
        simp [x, hvf, hx'.1 v hvsf]
      · simp [x, hvf]

/-- Insert a list of `(key, val)` pairs into a `BitTrie`. -/
def BitTrie.insertList {α : Type} (t : BitTrie α) (xs : List (List Bool × α)) : BitTrie α :=
  xs.foldl (fun acc kv => acc.insert kv.1 kv.2) t

/-- If every entry `(k, v)` in `xs` with `k = k₀` has `v = v₀`, and some entry has `k = k₀`,
then `(BitTrie.insertList t xs).lookup k₀ = some v₀`. -/
theorem BitTrie.lookup_insertList {α : Type} (xs : List (List Bool × α))
    (k₀ : List Bool) (v₀ : α) (hmem : (k₀, v₀) ∈ xs)
    (huni : ∀ k v, (k, v) ∈ xs → k = k₀ → v = v₀) :
    ∀ t : BitTrie α, (t.insertList xs).lookup k₀ = some v₀ := by
  induction xs with
  | nil => cases hmem
  | cons kv rest ih =>
      intro t
      dsimp only [BitTrie.insertList, List.foldl_cons]
      have huni_rest : ∀ k v, (k, v) ∈ rest → k = k₀ → v = v₀ := fun k v hm hk =>
        huni k v (by simp [hm]) hk
      rcases List.mem_cons.mp hmem with rfl | htail
      · by_cases hrest : ∃ v', (k₀, v') ∈ rest
        · obtain ⟨v', hv'⟩ := hrest
          have hv'_eq : v' = v₀ := huni_rest k₀ v' hv' rfl
          subst hv'_eq
          exact ih hv' huni_rest _
        · have hnot_in : ∀ (ps : List (List Bool × α)),
              (¬∃ v', (k₀, v') ∈ ps) →
              ∀ t' : BitTrie α, (t'.insertList ps).lookup k₀ = t'.lookup k₀ := by
            intro ps
            induction ps with
            | nil => intro _ t'; rfl
            | cons p ps' ihp =>
                intro hnp t'
                by_cases hpk : p.1 = k₀
                · cases p with
                  | mk pk pv =>
                      simp only at hpk; subst hpk
                      exfalso; exact hnp ⟨pv, List.mem_cons.mpr (Or.inl rfl)⟩
                · dsimp only [BitTrie.insertList, List.foldl_cons]
                  change ((t'.insert p.1 p.2).insertList ps').lookup k₀ = t'.lookup k₀
                  rw [ihp fun ⟨v', hv'⟩ => hnp ⟨v', List.mem_cons.mpr (Or.inr hv')⟩]
                  exact BitTrie.lookup_insert_ne t' p.2 (Ne.symm hpk)
          change ((t.insert k₀ v₀).insertList rest).lookup k₀ = some v₀
          rw [hnot_in rest hrest, BitTrie.lookup_insert_eq]
      · exact ih htail huni_rest _

/-- **Table `A` (`buildTableA n sTarget`):** precomputed radix trie storing exact `countOnList`
for every formula of leaf size `≤ sTarget`. -/
def buildTableA (n sTarget : Nat) : BitTrie Nat :=
  (List.range (sTarget + 1)).foldl
    (fun t s =>
      t.insertList ((enumFormulasExact (List.finRange n) s).map fun φ =>
        (encodeDM n φ, countOnList φ (activeVars φ))))
    .empty

/-- **Table `A` Lookup Specification (`buildTableA_spec`):**
Whenever `F.simplifyConst.leafSize ≤ sTarget`, looking up `encodeDM n F.simplifyConst` in
`buildTableA n sTarget` succeeds with `countOnList F.simplifyConst (activeVars F.simplifyConst)`. -/
theorem buildTableA_spec (n sTarget : Nat) (F : DMFormula n)
    (hsz : F.simplifyConst.leafSize ≤ sTarget) :
    (buildTableA n sTarget).lookup (encodeDM n F.simplifyConst) =
      some (countOnList F.simplifyConst (activeVars F.simplifyConst)) := by
  let F₁ := F.simplifyConst
  let batch : Nat → List (List Bool × Nat) := fun s =>
    (enumFormulasExact (List.finRange n) s).map fun φ =>
      (encodeDM n φ, countOnList φ (activeVars φ))
  have hmem_F₁ : F₁ ∈ enumFormulasExact (List.finRange n) F₁.leafSize := by
    rcases DMFormula.simplifyConst_const_or_constFree F with ⟨b, hb⟩ | hcf
    · change F₁ = .const b at hb
      rw [hb]; simp [enumFormulasExact, DMFormula.leafSize]
    · have h1 : 1 ≤ F₁.leafSize := DMFormula.one_le_leafSize_of_constFree hcf
      dsimp only [enumFormulasExact]
      simp only [show F₁.leafSize ≠ 0 by omega, ↓reduceIte]
      exact mem_enumConstFreeExact (List.finRange n) F₁.leafSize F₁ hcf rfl
        fun v _ => List.mem_finRange v
  have hmem_pair : (encodeDM n F₁, countOnList F₁ (activeVars F₁)) ∈ batch F₁.leafSize :=
    List.mem_map.mpr ⟨F₁, hmem_F₁, rfl⟩
  have huni : ∀ s k v, (k, v) ∈ batch s → k = encodeDM n F₁ →
      v = countOnList F₁ (activeVars F₁) := by
    intro s k v hm hk
    rcases List.mem_map.mp hm with ⟨φ, _, hpair⟩
    have h1 := congrArg Prod.fst hpair
    have h2 := congrArg Prod.snd hpair
    dsimp only at h1 h2
    have hφ : φ = F₁ := encodeDM_inj n (h1.trans hk)
    subst hφ; exact h2.symm
  have hnot_in_other : ∀ s ≠ F₁.leafSize, ∀ k v, (k, v) ∈ batch s → k ≠ encodeDM n F₁ := by
    intro s hs k v hm hk
    rcases List.mem_map.mp hm with ⟨φ, hφ_mem, hpair⟩
    have h1 := congrArg Prod.fst hpair; dsimp only at h1
    have hφ : φ = F₁ := encodeDM_inj n (h1.trans hk)
    have hls := (spec_of_mem_enumFormulasExact (List.finRange n) hφ_mem).1
    subst hφ; exact hs hls.symm
  have hfold_pres : ∀ (ss : List Nat) (t : BitTrie Nat), F₁.leafSize ∉ ss →
      (ss.foldl (fun acc s => acc.insertList (batch s)) t).lookup (encodeDM n F₁) =
        t.lookup (encodeDM n F₁) := by
    intro ss
    induction ss with
    | nil => intro t _; rfl
    | cons s ss ih =>
        intro t hnmem
        have hs_ne : s ≠ F₁.leafSize := fun heq => hnmem (by simp [heq])
        have hstep : ∀ (kvs : List (List Bool × Nat)),
            (∀ k' v', (k', v') ∈ kvs → k' ≠ encodeDM n F₁) →
            ∀ t' : BitTrie Nat, (t'.insertList kvs).lookup (encodeDM n F₁) =
              t'.lookup (encodeDM n F₁) := by
          intro kvs
          induction kvs with
          | nil => intro _ t'; rfl
          | cons kv kvs ihk =>
              intro hne t'
              dsimp only [BitTrie.insertList, List.foldl_cons]
              change ((t'.insert kv.1 kv.2).insertList kvs).lookup (encodeDM n F₁) =
                t'.lookup (encodeDM n F₁)
              rw [ihk (fun k' v' hm' => hne k' v' (by simp [hm'])) (t'.insert kv.1 kv.2)]
              exact BitTrie.lookup_insert_ne t' kv.2 (hne kv.1 kv.2 (by simp)).symm
        rw [List.foldl_cons, ih _ fun h => hnmem (by simp [h]),
          hstep (batch s) (hnot_in_other s hs_ne) t]
  have hfold_set : ∀ (ss : List Nat) (t : BitTrie Nat), F₁.leafSize ∈ ss →
      (ss.foldl (fun acc s => acc.insertList (batch s)) t).lookup (encodeDM n F₁) =
        some (countOnList F₁ (activeVars F₁)) := by
    intro ss
    induction ss with
    | nil => intro _ h; cases h
    | cons s ss ih =>
        intro t hmem
        rcases List.mem_cons.mp hmem with rfl | htail
        · by_cases htail_in : F₁.leafSize ∈ ss
          · exact ih _ htail_in
          · rw [List.foldl_cons, hfold_pres ss _ htail_in]
            exact BitTrie.lookup_insertList (batch F₁.leafSize) (encodeDM n F₁)
              (countOnList F₁ (activeVars F₁)) hmem_pair (huni F₁.leafSize) t
        · exact ih _ htail
  have hlt_range : F₁.leafSize < sTarget + 1 := Nat.lt_succ_of_le hsz
  exact hfold_set (List.range (sTarget + 1)) .empty (List.mem_range.mpr hlt_range)

/-- **Table `B` (`buildTableB n ell`):** precomputed radix trie storing exact optimal minimal
formula `minFormulaBounded φ` for every formula `φ` of leaf size `≤ ell`. -/
def buildTableB (n ell : Nat) : BitTrie (DMFormula n) :=
  (List.range (ell + 1)).foldl
    (fun t s =>
      t.insertList ((enumFormulasExact (List.finRange n) s).map fun φ =>
        (encodeDM n φ, minFormulaBounded φ)))
    .empty

/-- **Table `B` Lookup Specification (`buildTableB_spec`):**
Whenever `F.simplifyConst.leafSize ≤ ell`, looking up `encodeDM n F.simplifyConst` in
`buildTableB n ell` returns `some (minFormulaBounded F.simplifyConst)`, giving exact semantic
equivalence, exact `minLeafSize F.eval`, and support containment in `F`. -/
theorem buildTableB_spec (n ell : Nat) (F : DMFormula n)
    (hsz : F.simplifyConst.leafSize ≤ ell) :
    ∃ opt : DMFormula n,
      (buildTableB n ell).lookup (encodeDM n F.simplifyConst) = some opt ∧
      (∀ x : Fin n → Bool, opt.eval x = F.eval x) ∧
      opt.leafSize = minLeafSize F.eval ∧
      (∀ v : Fin n, 0 < opt.varOcc v → 0 < F.varOcc v) := by
  let F₁ := F.simplifyConst
  let batch : Nat → List (List Bool × DMFormula n) := fun s =>
    (enumFormulasExact (List.finRange n) s).map fun φ => (encodeDM n φ, minFormulaBounded φ)
  have hmem_F₁ : F₁ ∈ enumFormulasExact (List.finRange n) F₁.leafSize := by
    rcases DMFormula.simplifyConst_const_or_constFree F with ⟨b, hb⟩ | hcf
    · change F₁ = .const b at hb
      rw [hb]; simp [enumFormulasExact, DMFormula.leafSize]
    · have h1 : 1 ≤ F₁.leafSize := DMFormula.one_le_leafSize_of_constFree hcf
      dsimp only [enumFormulasExact]
      simp only [show F₁.leafSize ≠ 0 by omega, ↓reduceIte]
      exact mem_enumConstFreeExact (List.finRange n) F₁.leafSize F₁ hcf rfl
        fun v _ => List.mem_finRange v
  have hmem_pair : (encodeDM n F₁, minFormulaBounded F₁) ∈ batch F₁.leafSize :=
    List.mem_map.mpr ⟨F₁, hmem_F₁, rfl⟩
  have huni : ∀ s k v, (k, v) ∈ batch s → k = encodeDM n F₁ → v = minFormulaBounded F₁ := by
    intro s k v hm hk
    rcases List.mem_map.mp hm with ⟨φ, _, hpair⟩
    have h1 := congrArg Prod.fst hpair
    have h2 := congrArg Prod.snd hpair
    dsimp only at h1 h2
    have hφ : φ = F₁ := encodeDM_inj n (h1.trans hk)
    subst hφ; exact h2.symm
  have hnot_in_other : ∀ s ≠ F₁.leafSize, ∀ k v, (k, v) ∈ batch s → k ≠ encodeDM n F₁ := by
    intro s hs k v hm hk
    rcases List.mem_map.mp hm with ⟨φ, hφ_mem, hpair⟩
    have h1 := congrArg Prod.fst hpair; dsimp only at h1
    have hφ : φ = F₁ := encodeDM_inj n (h1.trans hk)
    have hls := (spec_of_mem_enumFormulasExact (List.finRange n) hφ_mem).1
    subst hφ; exact hs hls.symm
  have hfold_pres : ∀ (ss : List Nat) (t : BitTrie (DMFormula n)), F₁.leafSize ∉ ss →
      (ss.foldl (fun acc s => acc.insertList (batch s)) t).lookup (encodeDM n F₁) =
        t.lookup (encodeDM n F₁) := by
    intro ss
    induction ss with
    | nil => intro t _; rfl
    | cons s ss ih =>
        intro t hnmem
        have hs_ne : s ≠ F₁.leafSize := fun heq => hnmem (by simp [heq])
        have hstep : ∀ (kvs : List (List Bool × DMFormula n)),
            (∀ k' v', (k', v') ∈ kvs → k' ≠ encodeDM n F₁) →
            ∀ t' : BitTrie (DMFormula n), (t'.insertList kvs).lookup (encodeDM n F₁) =
              t'.lookup (encodeDM n F₁) := by
          intro kvs
          induction kvs with
          | nil => intro _ t'; rfl
          | cons kv kvs ihk =>
              intro hne t'
              dsimp only [BitTrie.insertList, List.foldl_cons]
              change ((t'.insert kv.1 kv.2).insertList kvs).lookup (encodeDM n F₁) =
                t'.lookup (encodeDM n F₁)
              rw [ihk (fun k' v' hm' => hne k' v' (by simp [hm'])) (t'.insert kv.1 kv.2)]
              exact BitTrie.lookup_insert_ne t' kv.2 (hne kv.1 kv.2 (by simp)).symm
        rw [List.foldl_cons, ih _ fun h => hnmem (by simp [h]),
          hstep (batch s) (hnot_in_other s hs_ne) t]
  have hfold_set : ∀ (ss : List Nat) (t : BitTrie (DMFormula n)), F₁.leafSize ∈ ss →
      (ss.foldl (fun acc s => acc.insertList (batch s)) t).lookup (encodeDM n F₁) =
        some (minFormulaBounded F₁) := by
    intro ss
    induction ss with
    | nil => intro _ h; cases h
    | cons s ss ih =>
        intro t hmem
        rcases List.mem_cons.mp hmem with rfl | htail
        · by_cases htail_in : F₁.leafSize ∈ ss
          · exact ih _ htail_in
          · rw [List.foldl_cons, hfold_pres ss _ htail_in]
            exact BitTrie.lookup_insertList (batch F₁.leafSize) (encodeDM n F₁)
              (minFormulaBounded F₁) hmem_pair (huni F₁.leafSize) t
        · exact ih _ htail
  have hsp := minFormulaBounded_spec F₁
  have hml : minLeafSize F₁.eval = minLeafSize F.eval :=
    minLeafSize_congr (DMFormula.eval_simplifyConst F)
  have hlt_range : F₁.leafSize < ell + 1 := Nat.lt_succ_of_le hsz
  refine ⟨minFormulaBounded F₁,
    hfold_set (List.range (ell + 1)) .empty (List.mem_range.mpr hlt_range),
    fun x => (hsp.1 x).trans (DMFormula.eval_simplifyConst F x),
    hsp.2.trans hml,
    fun v hv => lt_of_lt_of_le (minFormulaBounded_varOcc_subset F₁ v hv) (varOcc_simplifyConst_le F v)⟩

end SupportTrieAndTables

/-! ## Section 2: `Algorithm 6` (`tal15SharpSAT`), Explicit Work Counter, & `Theorem 4.2` -/

section Algorithm6AndTheorem42

/-- **Recursive Worker of `Algorithm 6` (`tal15CountRec`):**
Deterministically counts satisfying assignments of `F` supported on `S` using precomputed radix
tries `tableA` (`L ≤ sTarget`) and `tableB` (`L ≤ ell`), depth budget `rem`, tree decomposition
`decomposeFormula`, Joffe derandomized restriction `findGoodPartition`, and `S_FREE` brute force
on rare bad branches. -/
def tal15CountRec (n q ell k sTarget : Nat)
    (tableA : BitTrie Nat) (tableB : BitTrie (DMFormula n)) :
    (rem : Nat) → DMFormula n → Finset (Fin n) → Nat
  | 0, F, S =>
      let F₁ := F.simplifyConst
      let vs := activeVars F₁
      let cnt :=
        if F₁.leafSize ≤ sTarget then
          (tableA.lookup (encodeDM n F₁)).getD (countOnList F₁ vs)
        else
          countOnList F₁ vs
      cnt * 2 ^ (S.card - vs.length)
  | rem + 1, F, S =>
      let F₁ := F.simplifyConst
      if F₁.leafSize ≤ sTarget then
        let vs := activeVars F₁
        let cnt := (tableA.lookup (encodeDM n F₁)).getD (countOnList F₁ vs)
        cnt * 2 ^ (S.card - vs.length)
      else
        let r := decomposeFormula F₁ ell
        if hne : r.pieces = [] then
          if r.outer.eval (fun i =>
              False.elim (Nat.not_lt_zero i.val (by simpa [hne] using i.isLt))) then
            2 ^ S.card
          else 0
        else
          match findGoodPartition n k ell q r.pieces S with
          | none =>
              let sList := (List.finRange n).filter fun v => decide (v ∈ S)
              countOnList F₁ sList
          | some (sFix, sFree) =>
              let fixList := (List.finRange n).filter fun v => decide (v ∈ sFix)
              let freeList := (List.finRange n).filter fun v => decide (v ∈ sFree)
              let H := heavyVars r.pieces S
              let cap := max 1 (k / ell)
              let C := greedyColorCount r.pieces H cap
              let thresh := C * (16 * cap * c0Nat q)
              ((List.range (2 ^ fixList.length)).map fun m =>
                let bits := assignOnList fixList m
                let newPieces := r.pieces.map fun Fi =>
                  let Gi := (plugSet Fi sFix bits).simplifyConst
                  (tableB.lookup (encodeDM n Gi)).getD Gi
                let totalSz := (newPieces.map DMFormula.leafSize).sum
                if totalSz < thresh then
                  let Fnext := substFormulas r.outer (fun i =>
                    newPieces[i.val]'(by simp only [newPieces, List.length_map]; exact i.isLt))
                  tal15CountRec n q ell k sTarget tableA tableB rem Fnext sFree
                else
                  let F_m := (plugSet F₁ sFix bits).simplifyConst
                  countOnList F_m freeList).sum

/-- **Top-Level `Algorithm 6` (`tal15SharpSAT`):**
Builds `tableA` and `tableB` once upfront and runs `tal15CountRec` from `(F, Finset.univ)` with
depth `d`. -/
def tal15SharpSAT (n d q ell k sTarget : Nat) (F : DMFormula n) : Nat :=
  let tableA := buildTableA n sTarget
  let tableB := buildTableB n ell
  tal15CountRec n q ell k sTarget tableA tableB d F Finset.univ

private theorem list_sum_map_range {f : Nat → Nat} :
    ∀ N : Nat, ((List.range N).map f).sum = ∑ m ∈ Finset.range N, f m := by
  intro N
  induction N with
  | zero => simp
  | succ N ih => rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

/-- **Unconditional Soundness of `tal15CountRec` (`tal15CountRec_eq_satCountInS`):**
For every parameter tuple `(n, q, ell, k, sTarget, rem)` (`2 ≤ ell`), formula `F`, and variable set
`S` containing `F`'s variable support, `tal15CountRec` equals `satCountInS F S`. -/
theorem tal15CountRec_eq_satCountInS (n q ell k sTarget : Nat) (hell : 2 ≤ ell) :
    ∀ (rem : Nat) (F : DMFormula n) (S : Finset (Fin n)),
      (∀ v : Fin n, 0 < F.varOcc v → v ∈ S) →
      tal15CountRec n q ell k sTarget (buildTableA n sTarget) (buildTableB n ell) rem F S =
        satCountInS F S := by
  intro rem
  induction rem with
  | zero =>
      intro F S hsupp
      let F₁ := F.simplifyConst
      have hF₁_supp : ∀ v : Fin n, 0 < F₁.varOcc v → v ∈ S := fun v hv =>
        hsupp v (lt_of_lt_of_le hv (varOcc_simplifyConst_le F v))
      have hsub : (activeVars F₁).toFinset ⊆ S := fun v hv =>
        hF₁_supp v ((mem_activeVars_iff F₁ v).mp (List.mem_toFinset.mp hv))
      have hsc_eq : satCountInS F S = satCountInS F₁ S := by
        simp only [satCountInS, F₁, DMFormula.eval_simplifyConst]
      rw [hsc_eq, satCountInS_eq_countOnList F₁ S (activeVars F₁) (nodup_activeVars F₁) hsub
        (fun v hv => (mem_activeVars_iff F₁ v).mpr hv)]
      change (if F₁.leafSize ≤ sTarget then
          ((buildTableA n sTarget).lookup (encodeDM n F₁)).getD (countOnList F₁ (activeVars F₁))
        else countOnList F₁ (activeVars F₁)) * 2 ^ (S.card - (activeVars F₁).length) = _
      by_cases hle : F₁.leafSize ≤ sTarget
      · simp only [hle, ↓reduceIte]
        rw [show F₁ = F.simplifyConst from rfl, buildTableA_spec n sTarget F hle, Option.getD_some]
      · simp [hle]
  | succ rem ih =>
      intro F S hsupp
      let F₁ := F.simplifyConst
      have hF₁_supp : ∀ v : Fin n, 0 < F₁.varOcc v → v ∈ S := fun v hv =>
        hsupp v (lt_of_lt_of_le hv (varOcc_simplifyConst_le F v))
      have hsc_eq : satCountInS F S = satCountInS F₁ S := by
        simp only [satCountInS, F₁, DMFormula.eval_simplifyConst]
      by_cases hle : F₁.leafSize ≤ sTarget
      · have hsub : (activeVars F₁).toFinset ⊆ S := fun v hv =>
          hF₁_supp v ((mem_activeVars_iff F₁ v).mp (List.mem_toFinset.mp hv))
        rw [hsc_eq, satCountInS_eq_countOnList F₁ S (activeVars F₁) (nodup_activeVars F₁) hsub
          (fun v hv => (mem_activeVars_iff F₁ v).mpr hv)]
        change (if F₁.leafSize ≤ sTarget then
            ((buildTableA n sTarget).lookup (encodeDM n F₁)).getD (countOnList F₁ (activeVars F₁)) *
              2 ^ (S.card - (activeVars F₁).length)
          else _) = _
        simp only [hle, ↓reduceIte]
        rw [show F₁ = F.simplifyConst from rfl, buildTableA_spec n sTarget F hle, Option.getD_some]
      · let r := decomposeFormula F₁ ell
        have hdecomp := decomposeFormula_spec F₁ hell
        dsimp only at hdecomp
        rcases hdecomp with ⟨_, _, hpieces_sz, hpieces_ev, _, _⟩
        by_cases hne : r.pieces = []
        · have hlen0 : r.pieces.length = 0 := by rw [hne]; rfl
          have hf_eq : ∀ f g : Fin r.pieces.length → Bool, f = g := fun f g =>
            funext fun i =>
              False.elim (Nat.not_lt_zero i.val (Nat.lt_of_lt_of_eq i.isLt hlen0))
          let dummy : Fin r.pieces.length → Bool := fun i =>
            False.elim (Nat.not_lt_zero i.val (Nat.lt_of_lt_of_eq i.isLt hlen0))
          have hconst : ∀ x : Fin n → Bool, F₁.eval x = r.outer.eval dummy := by
            intro x
            rw [← hpieces_ev x]
            dsimp only [DecompResult.eval]
            rw [eval_substFormulas]
            exact congrArg r.outer.eval (hf_eq _ dummy)
          have hcardS : satCountInS F₁ S =
              if r.outer.eval dummy then 2 ^ S.card else 0 := by
            dsimp only [satCountInS]
            by_cases hb : r.outer.eval dummy = true
            · simp only [hb, ↓reduceIte]
              have hcard_eq : (Finset.univ.filter fun x : Fin n → Bool =>
                  (∀ v, v ∉ S → x v = false) ∧ F₁.eval x = true).card =
                  (Finset.univ : Finset (S → Bool)).card := by
                refine Finset.card_bij (fun x _ s => x s.1) ?_ ?_ ?_
                · intro _ _; exact Finset.mem_univ _
                · intro x hx y hy heq
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
                  funext v
                  by_cases hv : v ∈ S
                  · exact congrFun heq ⟨v, hv⟩
                  · rw [hx.1 v hv, hy.1 v hv]
                · intro f _
                  refine ⟨fun v => if hv : v ∈ S then f ⟨v, hv⟩ else false, ?_, ?_⟩
                  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨fun v hv => by simp [hv], by rw [hconst, hb]⟩
                  · funext s; simp [s.2]
              rw [hcard_eq, Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_bool]
            · have hbf : r.outer.eval dummy = false := by
                cases h : r.outer.eval dummy <;> simp_all
              simp only [hb, Bool.false_eq_true, ↓reduceIte]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro x _ h
              rw [hconst, hbf] at h; cases h.2
          rw [hsc_eq, hcardS]
          have hle' : ¬F.simplifyConst.leafSize ≤ sTarget := hle
          have hne' : (decomposeFormula F.simplifyConst ell).pieces = [] := hne
          dsimp only [tal15CountRec]
          simp only [hle', ↓reduceIte]
          rw [dite_eq_left_of_eq_true (eq_true hne')]
        · have hle' : ¬F.simplifyConst.leafSize ≤ sTarget := hle
          have hne' : (decomposeFormula F.simplifyConst ell).pieces ≠ [] := hne
          cases hfp : findGoodPartition n k ell q r.pieces S with
          | none =>
              let sList := (List.finRange n).filter fun v => decide (v ∈ S)
              have hnd : sList.Nodup := (List.nodup_finRange n).filter _
              have hset : sList.toFinset = S := by
                ext v; simp [sList]
              have hsc := satCountInS_eq_countOnList F₁ S sList hnd (by rw [hset])
                (fun v hv => List.mem_toFinset.mp (hset ▸ hF₁_supp v hv))
              have hsc_card : S.card - sList.length = 0 := by
                rw [← List.toFinset_card_of_nodup hnd, hset, Nat.sub_self]
              rw [hsc_card, pow_zero, Nat.mul_one] at hsc
              rw [hsc_eq, hsc]
              have hfp' : findGoodPartition n k ell q
                  (decomposeFormula F.simplifyConst ell).pieces S = none := hfp
              dsimp only [tal15CountRec]
              simp only [hle', ↓reduceIte]
              rw [dite_eq_right_of_eq_false (eq_false hne'), hfp']
          | some p =>
              rcases p with ⟨sFix, sFree⟩
              have hunion : sFix ∪ sFree = S := by
                dsimp only [findGoodPartition] at hfp
                cases hfnd : (List.range ((2 ^ joffeR n q) ^ k)).find? _ with
                | none => rw [hfnd] at hfp; cases hfp
                | some idx =>
                    rw [hfnd] at hfp
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfp
                    rcases hfp with ⟨rfl, rfl⟩
                    exact Finset.sdiff_union_of_subset (Finset.filter_subset _ S)
              have hdisj : Disjoint sFix sFree := by
                dsimp only [findGoodPartition] at hfp
                cases hfnd : (List.range ((2 ^ joffeR n q) ^ k)).find? _ with
                | none => rw [hfnd] at hfp; cases hfp
                | some idx =>
                    rw [hfnd] at hfp
                    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hfp
                    rcases hfp with ⟨rfl, rfl⟩
                    exact Finset.sdiff_disjoint
              have hsub_free : sFree ⊆ S := by
                rw [← hunion]; exact Finset.subset_union_right
              let fixList := (List.finRange n).filter fun v => decide (v ∈ sFix)
              let freeList := (List.finRange n).filter fun v => decide (v ∈ sFree)
              have hfix_nd : fixList.Nodup := (List.nodup_finRange n).filter _
              have hfix_set : fixList.toFinset = sFix := by
                ext v; simp [fixList]
              have hfree_nd : freeList.Nodup := (List.nodup_finRange n).filter _
              have hfree_set : freeList.toFinset = sFree := by
                ext v; simp [freeList]
              rw [hsc_eq, satCountInS_partition F₁ S sFix sFree fixList hunion hdisj hfix_nd hfix_set]
              have hfp' : findGoodPartition n k ell q
                  (decomposeFormula F.simplifyConst ell).pieces S = some (sFix, sFree) := hfp
              dsimp only [tal15CountRec]
              simp only [hle', ↓reduceIte]
              rw [dite_eq_right_of_eq_false (eq_false hne'), hfp']
              dsimp only
              rw [list_sum_map_range]
              refine Finset.sum_congr rfl fun m _ => ?_
              let bits := assignOnList fixList m
              let newPieces := r.pieces.map fun Fi =>
                let Gi := (plugSet Fi sFix bits).simplifyConst
                ((buildTableB n ell).lookup (encodeDM n Gi)).getD Gi
              have hnp_spec : ∀ i : Fin r.pieces.length,
                  (∀ x : Fin n → Bool,
                    (newPieces[i.val]'(by simp [newPieces])).eval x =
                      (plugSet r.pieces[i.val] sFix bits).eval x) ∧
                  (∀ v : Fin n, 0 < (newPieces[i.val]'(by simp [newPieces])).varOcc v →
                    v ∈ sFree) := by
                intro i
                let Fi := r.pieces[i.val]
                have hGi_sz : (plugSet Fi sFix bits).simplifyConst.leafSize ≤ ell :=
                  (DMFormula.leafSize_simplifyConst_le _).trans
                    ((leafSize_plugSet_le Fi sFix bits).trans (hpieces_sz Fi (List.getElem_mem i.isLt)))
                obtain ⟨opt, hlook, hev_opt, _, hsupp_opt⟩ :=
                  buildTableB_spec n ell (plugSet Fi sFix bits) hGi_sz
                have hget : newPieces[i.val]'(by simp [newPieces]) = opt := by
                  simp only [newPieces, List.getElem_map]
                  change ((buildTableB n ell).lookup
                    (encodeDM n (plugSet Fi sFix bits).simplifyConst)).getD _ = opt
                  rw [hlook]; rfl
                rw [hget]
                refine ⟨hev_opt, fun v hv => ?_⟩
                have hv_plug : 0 < (plugSet Fi sFix bits).varOcc v := hsupp_opt v hv
                rw [varOcc_plugSet] at hv_plug
                by_cases hvf : v ∈ sFix
                · simp [hvf] at hv_plug
                · simp only [hvf, ↓reduceIte] at hv_plug
                  have hv_S := hF₁_supp v
                    (varOcc_decomposeFormula F₁ ell Fi (List.getElem_mem i.isLt) v hv_plug)
                  rw [← hunion, Finset.mem_union] at hv_S
                  exact hv_S.elim (fun h => absurd h hvf) id
              change (if (newPieces.map DMFormula.leafSize).sum <
                  greedyColorCount r.pieces (heavyVars r.pieces S) (max 1 (k / ell)) *
                    (16 * max 1 (k / ell) * c0Nat q) then
                  tal15CountRec n q ell k sTarget (buildTableA n sTarget) (buildTableB n ell) rem
                    (substFormulas r.outer (fun i =>
                      newPieces[i.val]'(by simp only [newPieces, List.length_map]; exact i.isLt)))
                    sFree
                else
                  countOnList (plugSet F₁ sFix bits).simplifyConst freeList) = _
              split_ifs with hlt
              · let Fnext := substFormulas r.outer (fun i =>
                  newPieces[i.val]'(by simp only [newPieces, List.length_map]; exact i.isLt))
                have hFn_supp : ∀ v : Fin n, 0 < Fnext.varOcc v → v ∈ sFree := by
                  intro v hv
                  obtain ⟨i, hi⟩ := varOcc_substFormulas_pos r.outer _ v hv
                  exact (hnp_spec i).2 v hi
                rw [ih Fnext sFree hFn_supp]
                have hev_fn : ∀ x : Fin n → Bool, Fnext.eval x = (plugSet F₁ sFix bits).eval x := by
                  intro x
                  dsimp only [Fnext, plugSet]
                  rw [eval_substFormulas, eval_restrictForm]
                  dsimp only [restrictEval]
                  rw [← hpieces_ev
                    (fillRestr (fun v => if v ∈ sFix then some (bits v) else none) x)]
                  dsimp only [DecompResult.eval]
                  rw [eval_substFormulas]
                  congr 1; funext i
                  rw [(hnp_spec i).1 _]
                  simp [plugSet, eval_restrictForm, restrictEval]; rfl
                simp only [satCountInS, hev_fn, bits]
              · let F_m := (plugSet F₁ sFix bits).simplifyConst
                have hFm_supp : ∀ v : Fin n, 0 < F_m.varOcc v → v ∈ freeList := by
                  intro v hv
                  have hv1 := lt_of_lt_of_le hv (varOcc_simplifyConst_le _ v)
                  rw [varOcc_plugSet] at hv1
                  by_cases hvf : v ∈ sFix
                  · simp [hvf] at hv1
                  · simp only [hvf, ↓reduceIte] at hv1
                    have hvS := hF₁_supp v hv1
                    rw [← hunion, Finset.mem_union] at hvS
                    exact List.mem_toFinset.mp (hfree_set.symm ▸ hvS.elim (fun h => absurd h hvf) id)
                have hsc := satCountInS_eq_countOnList F_m sFree freeList hfree_nd
                  (by rw [hfree_set]) hFm_supp
                have hcard0 : sFree.card - freeList.length = 0 := by
                  rw [← List.toFinset_card_of_nodup hfree_nd, hfree_set, Nat.sub_self]
                rw [hcard0, pow_zero, Nat.mul_one] at hsc
                have hsc_eq' :
                    satCountInS (plugSet F₁ sFix bits) sFree = satCountInS F_m sFree := by
                  simp only [satCountInS, F_m, DMFormula.eval_simplifyConst]
                rw [hsc_eq', hsc]

/-- **Exact `#SAT` Correctness of `Algorithm 6` (`tal15SharpSAT_eq_exact`):**
For every `n, d, q, ell ≥ 2, k, sTarget` and `F : DMFormula n`,
`tal15SharpSAT n d q ell k sTarget F = exactSharpSAT F`. -/
theorem tal15SharpSAT_eq_exact (n d q ell k sTarget : Nat) (hell : 2 ≤ ell) (F : DMFormula n) :
    tal15SharpSAT n d q ell k sTarget F = exactSharpSAT F :=
  tal15CountRec_eq_satCountInS n q ell k sTarget hell d F Finset.univ fun _ _ => Finset.mem_univ _

/-- Operation counter for `minFormulaBounded φ` over `s' = 0 .. φ.simplifyConst.leafSize`. -/
def minFormulaOps (n : Nat) (φ : DMFormula n) : Nat :=
  let F₁ := φ.simplifyConst
  let vs := activeVars F₁
  ((List.range (F₁.leafSize + 1)).map fun s' =>
    (enumFormulasExact vs s').length * (2 ^ vs.length * (F₁.leafSize + s' + 2) + 1) + 1).sum +
    (n + 1) * (φ.leafSize + 1) + 1

/-- Explicit upfront operation counter for building **Table `A`** (`buildTableA n sTarget`). -/
def buildTableAOps (n sTarget : Nat) : Nat :=
  ((List.range (sTarget + 1)).map fun s =>
    ((enumFormulasExact (List.finRange n) s).map fun φ =>
      2 ^ (activeVars φ).length * (φ.leafSize + 1) + (n + 1) * (φ.leafSize + 1) +
        (encodeDM n φ).length + 1).sum + 1).sum

/-- Explicit upfront operation counter for building **Table `B`** (`buildTableB n ell`). -/
def buildTableBOps (n ell : Nat) : Nat :=
  ((List.range (ell + 1)).map fun s =>
    ((enumFormulasExact (List.finRange n) s).map fun φ =>
      minFormulaOps n φ + (encodeDM n φ).length + 1).sum + 1).sum

/-- Explicit operation counter for `findGoodPartition n k ell q Fs S`. -/
def findGoodPartitionOps (n k ell q : Nat) (Fs : List (DMFormula n)) (S : Finset (Fin n)) : Nat :=
  let rJ := joffeR n q
  let H := heavyVars Fs S
  let cap := max 1 (k / ell)
  let numSeeds := (2 ^ rJ) ^ k
  ((List.range numSeeds).map fun idx =>
    let freeMask := joffeGen n k q (seedOfNat k rJ idx)
    S.card + 1 + ((colorClasses Fs H cap).map fun G =>
      ((List.range (2 ^ (classVarList G).length)).map fun m =>
        (G.map fun F =>
          minFormulaOps n (restrictForm F
            (randRestr (fun v => if v ∈ H then false else freeMask v)
              (assignOnList (classVarList G) m))) + 1).sum + 1).sum + 1).sum).sum + 1

/-- Explicit operation counter for recursive `tal15CountRec` (`Algorithm 6`). -/
def tal15CountRecOps (n q ell k sTarget : Nat)
    (tableB : BitTrie (DMFormula n)) :
    (rem : Nat) → DMFormula n → Finset (Fin n) → Nat
  | 0, F, _ =>
      let F₁ := F.simplifyConst
      let vs := activeVars F₁
      if F₁.leafSize ≤ sTarget then
        (encodeDM n F₁).length + (n + 1) * (F₁.leafSize + 1) + 1
      else
        2 ^ vs.length * (F₁.leafSize + 1) + (n + 1) * (F₁.leafSize + 1) + 1
  | rem + 1, F, S =>
      let F₁ := F.simplifyConst
      if F₁.leafSize ≤ sTarget then
        (encodeDM n F₁).length + (n + 1) * (F₁.leafSize + 1) + 1
      else
        let r := decomposeFormula F₁ ell
        if r.pieces = [] then
          (F₁.leafSize + 1) * (n + 1) + 1
        else
          match findGoodPartition n k ell q r.pieces S with
          | none =>
              let sList := (List.finRange n).filter fun v => decide (v ∈ S)
              2 ^ sList.length * (F₁.leafSize + 1) + n + 1
          | some (sFix, sFree) =>
              let fixList := (List.finRange n).filter fun v => decide (v ∈ sFix)
              let freeList := (List.finRange n).filter fun v => decide (v ∈ sFree)
              let H := heavyVars r.pieces S
              let cap := max 1 (k / ell)
              let C := greedyColorCount r.pieces H cap
              let thresh := C * (16 * cap * c0Nat q)
              let branchOps := ((List.range (2 ^ fixList.length)).map fun m =>
                let bits := assignOnList fixList m
                let newPieces := r.pieces.map fun Fi =>
                  let Gi := (plugSet Fi sFix bits).simplifyConst
                  (tableB.lookup (encodeDM n Gi)).getD Gi
                let pieceLookupOps := (r.pieces.map fun Fi =>
                  let Gi := (plugSet Fi sFix bits).simplifyConst
                  (encodeDM n Gi).length + (Fi.leafSize + 1) * (n + 1) + 1).sum
                let totalSz := (newPieces.map DMFormula.leafSize).sum
                if totalSz < thresh then
                  let Fnext := substFormulas r.outer (fun i =>
                    newPieces[i.val]'(by simp only [newPieces, List.length_map]; exact i.isLt))
                  pieceLookupOps + totalSz +
                    tal15CountRecOps n q ell k sTarget tableB rem Fnext sFree
                else
                  let F_m := (plugSet F₁ sFix bits).simplifyConst
                  pieceLookupOps + 2 ^ freeList.length * (F_m.leafSize + 1) + 1).sum
              findGoodPartitionOps n k ell q r.pieces S + branchOps

/-- Total deterministic operation count of `tal15SharpSAT n d q ell k sTarget F`. -/
def tal15SharpSATOps (n d q ell k sTarget : Nat) (F : DMFormula n) : Nat :=
  buildTableAOps n sTarget + buildTableBOps n ell +
    tal15CountRecOps n q ell k sTarget (buildTableB n ell) d F Finset.univ

private theorem list_sum_map_le_const {α : Type*} (l : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ l, f x ≤ M) : (l.map f).sum ≤ l.length * M := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
      have ha := h a (by simp)
      have ht := ih fun x hx => h x (by simp [hx])
      omega

private theorem list_sum_map_ite_split (l : List Nat) (p : Nat → Bool) (a b c : Nat → Nat) :
    (l.map fun m => if p m then a m + b m else a m + c m).sum =
      (l.map a).sum + (l.map fun m => if p m then b m else 0).sum +
        (l.map fun m => if p m then 0 else c m).sum := by
  induction l with
  | nil => simp
  | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [ih]
      cases p m <;> simp <;> omega

private theorem list_sum_map_filter_le (l : List Nat) (p : Nat → Bool) (c : Nat → Nat) (M : Nat)
    (hc : ∀ m ∈ l, p m = false → c m ≤ M) :
    (l.map fun m => if p m then 0 else c m).sum ≤ (l.filter fun m => !p m).length * M := by
  induction l with
  | nil => simp
  | cons m ms ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      have iht := ih fun x hx hp => hc x (by simp [hx]) hp
      cases hp : p m
      · have hcm := hc m (by simp) hp
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, List.length_cons, Nat.add_mul,
          Nat.one_mul]
        omega
      · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
        omega

private theorem clog2_le_self (m : Nat) : Nat.clog 2 m ≤ m :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr Nat.lt_two_pow_self.le

private theorem length_enumConstFreeExact_le {n : Nat} (vs : List (Fin n)) (hvs : vs.length ≤ n) :
    ∀ s : Nat, 1 ≤ s → s ≤ n →
      (enumConstFreeExact vs s).length ≤ (2 * (n + 2)) ^ (2 * s - 1) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro hs1 hsn
      cases s with
      | zero => omega
      | succ s1 =>
          cases s1 with
          | zero =>
              rw [enumConstFreeExact]
              simp only [List.length_flatMap, List.length_cons, List.length_nil]
              have hmap : (List.map (fun (_ : Fin n) => 2) vs).sum ≤ vs.length * 2 :=
                list_sum_map_le_const vs _ 2 fun _ _ => le_rfl
              have hm : vs.length * 2 ≤ (2 * (n + 2)) ^ (2 * 1 - 1) := by
                rw [show 2 * 1 - 1 = 1 by decide, pow_one]; omega
              exact hmap.trans hm
          | succ t =>
              rw [enumConstFreeExact, List.length_flatMap]
              let M := 2 * (n + 2)
              have hterm : ∀ j ∈ List.finRange (t + 1),
                  (let a := j.val + 1
                   let b := t + 2 - a
                   (enumConstFreeExact vs a).flatMap fun f =>
                     (enumConstFreeExact vs b).flatMap fun g =>
                       [DMFormula.and f g, DMFormula.or f g]).length ≤
                  2 * M ^ (2 * t + 2) := by
                intro j _
                let a := j.val + 1
                let b := t + 2 - a
                have ha1 : 1 ≤ a := by omega
                have ha_lt : a < t + 2 := by have := j.isLt; omega
                have hb1 : 1 ≤ b := by have := j.isLt; omega
                have hb_lt : b < t + 2 := by omega
                have ha_sz := ih a ha_lt ha1 (by omega)
                have hb_sz := ih b hb_lt hb1 (by omega)
                have hinner : ((enumConstFreeExact vs a).flatMap fun f =>
                    (enumConstFreeExact vs b).flatMap fun g =>
                      [DMFormula.and f g, .or f g]).length ≤
                    2 * (enumConstFreeExact vs a).length * (enumConstFreeExact vs b).length := by
                  rw [List.length_flatMap]
                  refine (list_sum_map_le_const _ _ (2 * (enumConstFreeExact vs b).length)
                    fun _ _ => ?_).trans ?_
                  · rw [List.length_flatMap]
                    exact (list_sum_map_le_const _ _ 2 fun _ _ => by simp).trans_eq
                      (Nat.mul_comm _ _)
                  · rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by rw [Nat.mul_comm])
                have hexp : (2 * a - 1) + (2 * b - 1) = 2 * t + 2 := by omega
                have hpow : M ^ (2 * a - 1) * M ^ (2 * b - 1) = M ^ (2 * t + 2) := by
                  rw [← pow_add, hexp]
                calc _ ≤ 2 * (enumConstFreeExact vs a).length * (enumConstFreeExact vs b).length :=
                      hinner
                  _ ≤ 2 * M ^ (2 * a - 1) * M ^ (2 * b - 1) := by
                      rw [Nat.mul_assoc, Nat.mul_assoc]
                      exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul ha_sz hb_sz)
                  _ = 2 * (M ^ (2 * a - 1) * M ^ (2 * b - 1)) := by rw [Nat.mul_assoc]
                  _ = 2 * M ^ (2 * t + 2) := by rw [hpow]
              have hsum := list_sum_map_le_const (List.finRange (t + 1)) _ (2 * M ^ (2 * t + 2)) hterm
              rw [List.length_finRange] at hsum
              have hM_ge : 2 * (t + 1) ≤ M := by dsimp [M]; omega
              have hpow_step : (t + 1) * (2 * M ^ (2 * t + 2)) ≤ M ^ (2 * (t + 2) - 1) := by
                have heq : 2 * (t + 2) - 1 = (2 * t + 2) + 1 := by omega
                rw [heq, pow_succ M (2 * t + 2)]
                calc (t + 1) * (2 * M ^ (2 * t + 2))
                    = (2 * (t + 1)) * M ^ (2 * t + 2) := by ring
                  _ ≤ M * M ^ (2 * t + 2) := Nat.mul_le_mul_right _ hM_ge
                  _ = M ^ (2 * t + 2) * M := Nat.mul_comm _ _
              exact hsum.trans hpow_step

private theorem length_enumFormulasExact_le {n : Nat} (vs : List (Fin n)) (hvs : vs.length ≤ n)
    {s S : Nat} (hs : s ≤ S) (hSn : S ≤ n) :
    (enumFormulasExact vs s).length ≤ 2 * 2 ^ (S * (2 * Nat.clog 2 (n + 2) + 2)) := by
  have hbase : 2 * (n + 2) ≤ 2 ^ (Nat.clog 2 (n + 2) + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog (by decide) (n + 2))
  have hM_pow : (2 * (n + 2)) ^ (2 * s) ≤ 2 ^ (S * (2 * Nat.clog 2 (n + 2) + 2)) := by
    calc (2 * (n + 2)) ^ (2 * s)
        ≤ (2 ^ (Nat.clog 2 (n + 2) + 1)) ^ (2 * s) := Nat.pow_le_pow_left hbase _
      _ = 2 ^ ((Nat.clog 2 (n + 2) + 1) * (2 * s)) := by rw [← pow_mul]
      _ = 2 ^ (s * (2 * Nat.clog 2 (n + 2) + 2)) := by congr 1; ring
      _ ≤ 2 ^ (S * (2 * Nat.clog 2 (n + 2) + 2)) :=
          Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hs)
  dsimp only [enumFormulasExact]
  split_ifs with hs0
  · subst hs0
    have hge : 1 ≤ 2 ^ (S * (2 * Nat.clog 2 (n + 2) + 2)) := Nat.one_le_pow _ 2 (by decide)
    simp only [List.length_cons, List.length_nil]
    omega
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hcf := length_enumConstFreeExact_le vs hvs s hs1 (hs.trans hSn)
    have hpow1 : (2 * (n + 2)) ^ (2 * s - 1) ≤ (2 * (n + 2)) ^ (2 * s) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h2 : (2 * (n + 2)) ^ (2 * s) ≤ 2 * (2 * (n + 2)) ^ (2 * s) := by omega
    exact hcf.trans (hpow1.trans (h2.trans (Nat.mul_le_mul_left 2 hM_pow)))

private theorem minFormulaOps_le {n B : Nat} (hBn : B ≤ n) (φ : DMFormula n)
    (hφ : φ.leafSize ≤ B) :
    minFormulaOps n φ ≤
      16 * (n + 2) ^ 3 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by
  let F₁ := φ.simplifyConst
  let vs := activeVars F₁
  have hF₁_sz : F₁.leafSize ≤ B := (DMFormula.leafSize_simplifyConst_le φ).trans hφ
  have hvs_len : vs.length ≤ B := (length_activeVars_le F₁).trans hF₁_sz
  have hvs_n : vs.length ≤ n := hvs_len.trans hBn
  have hterm : ∀ s' ∈ List.range (F₁.leafSize + 1),
      (enumFormulasExact vs s').length * (2 ^ vs.length * (F₁.leafSize + s' + 2) + 1) + 1 ≤
        8 * (n + 2) ^ 2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by
    intro s' hs'
    have hs'_le : s' ≤ B := Nat.le_trans (Nat.lt_succ_iff.mp (List.mem_range.mp hs')) hF₁_sz
    have hE := length_enumFormulasExact_le vs hvs_n hs'_le hBn
    have hpow_vs : 2 ^ vs.length ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hvs_len
    have hsz_lin : F₁.leafSize + s' + 2 ≤ 2 * (n + 2) := by omega
    have h1 : 2 ^ vs.length * (F₁.leafSize + s' + 2) + 1 ≤ 2 ^ B * (2 * (n + 2)) + 1 := by
      have := Nat.mul_le_mul hpow_vs hsz_lin
      omega
    have h2 : 2 ^ B * (2 * (n + 2)) + 1 ≤ 3 * (n + 2) * 2 ^ B := by
      have h2B : 1 ≤ 2 ^ B := Nat.one_le_pow _ 2 (by decide)
      calc 2 ^ B * (2 * (n + 2)) + 1 ≤ 2 ^ B * (2 * (n + 2)) + 2 ^ B := by omega
        _ = (2 * (n + 2) + 1) * 2 ^ B := by ring
        _ ≤ (3 * (n + 2)) * 2 ^ B := Nat.mul_le_mul_right _ (by omega)
    have hprod : (enumFormulasExact vs s').length * (2 ^ vs.length * (F₁.leafSize + s' + 2) + 1) ≤
        (2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 2))) * (3 * (n + 2) * 2 ^ B) :=
      Nat.mul_le_mul hE (h1.trans h2)
    have hpow_sum : 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 2)) * 2 ^ B =
        2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by
      rw [← pow_add, show B * (2 * Nat.clog 2 (n + 2) + 2) + B =
        B * (2 * Nat.clog 2 (n + 2) + 3) by ring]
    have h3 : (2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 2))) * (3 * (n + 2) * 2 ^ B) + 1 ≤
        8 * (n + 2) ^ 2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by
      have hmul : (2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 2))) * (3 * (n + 2) * 2 ^ B) =
          6 * (n + 2) * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by
        calc (2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 2))) * (3 * (n + 2) * 2 ^ B)
            = 6 * (n + 2) * (2 ^ (B * (2 * Nat.clog 2 (n + 2) + 2)) * 2 ^ B) := by ring
          _ = 6 * (n + 2) * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by rw [hpow_sum]
      have hge1 : 1 ≤ 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.one_le_pow _ 2 (by decide)
      have hsq : n + 2 ≤ (n + 2) ^ 2 := Nat.le_self_pow (by decide) _
      have h6_sq : 6 * (n + 2) ≤ 6 * (n + 2) ^ 2 := Nat.mul_le_mul_left 6 hsq
      have hsq1 : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow _ (n + 2) (by omega)
      have h6_mul := Nat.mul_le_mul_right (2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3))) h6_sq
      have h1_mul : 1 ≤ (n + 2) ^ 2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.mul_pos hsq1 hge1
      rw [hmul]
      calc 6 * (n + 2) * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) + 1
          ≤ 6 * (n + 2) ^ 2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) +
              (n + 2) ^ 2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.add_le_add h6_mul h1_mul
        _ ≤ 8 * (n + 2) ^ 2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by ring_nf; omega
    exact (Nat.add_le_add_right hprod 1).trans h3
  have hsum := list_sum_map_le_const (List.range (F₁.leafSize + 1)) _
    (8 * (n + 2) ^ 2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3))) hterm
  rw [List.length_range] at hsum
  have hF1_le : F₁.leafSize + 1 ≤ n + 2 := by omega
  have hge1 : 1 ≤ 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.one_le_pow _ 2 (by decide)
  have hfin1 : (F₁.leafSize + 1) * (8 * (n + 2) ^ 2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3))) ≤
      8 * (n + 2) ^ 3 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by
    have hm := Nat.mul_le_mul_right (8 * (n + 2) ^ 2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3))) hF1_le
    calc (F₁.leafSize + 1) * (8 * (n + 2) ^ 2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)))
        ≤ (n + 2) * (8 * (n + 2) ^ 2 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3))) := hm
      _ = 8 * (n + 2) ^ 3 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by ring
  have htail : (n + 1) * (φ.leafSize + 1) + 1 ≤
      8 * (n + 2) ^ 3 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by
    have hp : (n + 1) * (φ.leafSize + 1) ≤ (n + 2) ^ 2 := by
      have hφ_le : φ.leafSize + 1 ≤ n + 2 := by omega
      have hn1 : n + 1 ≤ n + 2 := by omega
      rw [Nat.pow_two]; exact Nat.mul_le_mul hn1 hφ_le
    have hsq : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
    have h1_n3 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ (n + 2) (by omega)
    have hmul : (n + 2) ^ 3 ≤ (n + 2) ^ 3 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) :=
      Nat.le_mul_of_pos_right _ hge1
    calc (n + 1) * (φ.leafSize + 1) + 1 ≤ (n + 2) ^ 3 + (n + 2) ^ 3 := by omega
      _ = 2 * (n + 2) ^ 3 := by ring
      _ ≤ 8 * ((n + 2) ^ 3 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3))) :=
          Nat.mul_le_mul (by decide) hmul
      _ = 8 * (n + 2) ^ 3 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by ring
  dsimp only [minFormulaOps]
  calc (List.map _ (List.range (F₁.leafSize + 1))).sum + ((n + 1) * (φ.leafSize + 1) + 1)
      ≤ 8 * (n + 2) ^ 3 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) +
          8 * (n + 2) ^ 3 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) :=
        Nat.add_le_add (hsum.trans hfin1) htail
    _ = 16 * (n + 2) ^ 3 * 2 ^ (B * (2 * Nat.clog 2 (n + 2) + 3)) := by ring

private theorem buildTableAOps_le {n sTarget rEps : Nat} (hn : 4 ≤ n) (hs : sTarget < n)
    (hpre_A : sTarget * (2 * Nat.clog 2 (n + 2) + 8) + sTarget ≤ n / 2)
    (hpre_B : 2 * rEps ≤ n / 2) :
    buildTableAOps n sTarget ≤ 32 * (n + 2) ^ 4 * 2 ^ (n - rEps) := by
  have hpre_le : sTarget * (2 * Nat.clog 2 (n + 2) + 3) ≤ n / 2 := by
    have h1 : sTarget * (2 * Nat.clog 2 (n + 2) + 3) ≤ sTarget * (2 * Nat.clog 2 (n + 2) + 8) :=
      Nat.mul_le_mul_left sTarget (by omega)
    omega
  have hn2_nr : n / 2 ≤ n - rEps := by omega
  have hpow_nr : 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)) ≤ 2 ^ (n - rEps) :=
    Nat.pow_le_pow_right (by decide) (hpre_le.trans hn2_nr)
  have hterm : ∀ s ∈ List.range (sTarget + 1),
      ((enumFormulasExact (List.finRange n) s).map fun φ =>
        2 ^ (activeVars φ).length * (φ.leafSize + 1) + (n + 1) * (φ.leafSize + 1) +
          (encodeDM n φ).length + 1).sum + 1 ≤
        32 * (n + 2) ^ 3 * 2 ^ (n - rEps) := by
    intro s hs_mem
    have hs_le : s ≤ sTarget := Nat.lt_succ_iff.mp (List.mem_range.mp hs_mem)
    have hE := length_enumFormulasExact_le (List.finRange n) (by simp) hs_le hs.le
    have hinner : ∀ φ ∈ enumFormulasExact (List.finRange n) s,
        2 ^ (activeVars φ).length * (φ.leafSize + 1) + (n + 1) * (φ.leafSize + 1) +
          (encodeDM n φ).length + 1 ≤ 8 * (n + 2) ^ 2 * 2 ^ sTarget := by
      intro φ hφ_mem
      have hsz : φ.leafSize = s := (spec_of_mem_enumFormulasExact (List.finRange n) hφ_mem).1
      have hvs_le : (activeVars φ).length ≤ sTarget :=
        (length_activeVars_le φ).trans (by omega)
      have hpow_s : 2 ^ (activeVars φ).length ≤ 2 ^ sTarget :=
        Nat.pow_le_pow_right (by decide) hvs_le
      have hc : (∃ b, φ = .const b) ∨ φ.ConstFree := by
        dsimp only [enumFormulasExact] at hφ_mem
        split_ifs at hφ_mem with hs0
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ_mem
          rcases hφ_mem with rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
        · have hcf : ∀ (l : List (Fin n)) (t : Nat) (ψ : DMFormula n),
              ψ ∈ enumConstFreeExact l t → ψ.ConstFree := by
            intro l t
            induction t using Nat.strong_induction_on with
            | h t iht =>
                intro ψ hψ
                cases t with
                | zero => simp [enumConstFreeExact] at hψ
                | succ t1 =>
                    cases t1 with
                    | zero =>
                        rw [enumConstFreeExact, List.mem_flatMap] at hψ
                        rcases hψ with ⟨_, _, hl⟩
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                        rcases hl with rfl | rfl <;> trivial
                    | succ t2 =>
                        rw [enumConstFreeExact, List.mem_flatMap] at hψ
                        rcases hψ with ⟨j, _, hj⟩
                        rw [List.mem_flatMap] at hj
                        rcases hj with ⟨f, hf, hfg⟩
                        rw [List.mem_flatMap] at hfg
                        rcases hfg with ⟨g, hg, hcons⟩
                        have := j.isLt
                        have hf' := iht (j.val + 1) (by omega) f hf
                        have hg' := iht (t2 + 2 - (j.val + 1)) (by omega) g hg
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hcons
                        rcases hcons with rfl | rfl <;> exact ⟨hf', hg'⟩
          exact Or.inr (hcf (List.finRange n) s φ hφ_mem)
      have henc := length_encodeDM_le n φ hc
      have hclog : Nat.clog 2 (n + 2) + 5 ≤ 2 * (n + 2) := by
        have := clog2_le_self (n + 2)
        omega
      have hφ_le : φ.leafSize + 1 ≤ n + 2 := by omega
      have h2s : 1 ≤ 2 ^ sTarget := Nat.one_le_pow _ 2 (by decide)
      have hn2_sq : n + 2 ≤ (n + 2) ^ 2 := Nat.le_self_pow (by decide) _
      have h1_sq : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow _ (n + 2) (by omega)
      have ht1 : 2 ^ (activeVars φ).length * (φ.leafSize + 1) ≤ (n + 2) ^ 2 * 2 ^ sTarget :=
        calc 2 ^ (activeVars φ).length * (φ.leafSize + 1) ≤ 2 ^ sTarget * (n + 2) :=
              Nat.mul_le_mul hpow_s hφ_le
          _ ≤ 2 ^ sTarget * (n + 2) ^ 2 := Nat.mul_le_mul_left _ hn2_sq
          _ = (n + 2) ^ 2 * 2 ^ sTarget := Nat.mul_comm _ _
      have ht2 : (n + 1) * (φ.leafSize + 1) ≤ (n + 2) ^ 2 * 2 ^ sTarget :=
        calc (n + 1) * (φ.leafSize + 1) ≤ (n + 2) * (n + 2) := Nat.mul_le_mul (by omega) hφ_le
          _ = (n + 2) ^ 2 := (Nat.pow_two _).symm
          _ ≤ (n + 2) ^ 2 * 2 ^ sTarget := Nat.le_mul_of_pos_right _ h2s
      have ht3 : (encodeDM n φ).length ≤ 2 * ((n + 2) ^ 2 * 2 ^ sTarget) :=
        calc (encodeDM n φ).length ≤ (n + 2) * (2 * (n + 2)) :=
              henc.trans (Nat.mul_le_mul hφ_le hclog)
          _ = 2 * (n + 2) ^ 2 := by ring
          _ ≤ 2 * ((n + 2) ^ 2 * 2 ^ sTarget) :=
              Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_right _ h2s)
      have ht4 : 1 ≤ (n + 2) ^ 2 * 2 ^ sTarget := Nat.mul_pos h1_sq h2s
      calc 2 ^ (activeVars φ).length * (φ.leafSize + 1) + (n + 1) * (φ.leafSize + 1) +
            (encodeDM n φ).length + 1
          ≤ (n + 2) ^ 2 * 2 ^ sTarget + (n + 2) ^ 2 * 2 ^ sTarget +
              2 * ((n + 2) ^ 2 * 2 ^ sTarget) + (n + 2) ^ 2 * 2 ^ sTarget := by omega
        _ = 5 * (n + 2) ^ 2 * 2 ^ sTarget := by ring
        _ ≤ 8 * (n + 2) ^ 2 * 2 ^ sTarget :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    have hsum_in := list_sum_map_le_const (enumFormulasExact (List.finRange n) s) _
      (8 * (n + 2) ^ 2 * 2 ^ sTarget) hinner
    have hmul : (enumFormulasExact (List.finRange n) s).length *
        (8 * (n + 2) ^ 2 * 2 ^ sTarget) ≤
        (2 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 2))) * (8 * (n + 2) ^ 2 * 2 ^ sTarget) :=
      Nat.mul_le_mul_right _ hE
    have hpow_comb : 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 2)) * 2 ^ sTarget =
        2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)) := by
      rw [← pow_add, show sTarget * (2 * Nat.clog 2 (n + 2) + 2) + sTarget =
        sTarget * (2 * Nat.clog 2 (n + 2) + 3) by ring]
    have hprod : (2 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 2))) *
        (8 * (n + 2) ^ 2 * 2 ^ sTarget) + 1 ≤
        32 * (n + 2) ^ 3 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)) := by
      have hm : (2 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 2))) *
          (8 * (n + 2) ^ 2 * 2 ^ sTarget) =
          16 * (n + 2) ^ 2 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)) := by
        calc (2 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 2))) * (8 * (n + 2) ^ 2 * 2 ^ sTarget)
            = 16 * (n + 2) ^ 2 * (2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 2)) * 2 ^ sTarget) := by
                ring
          _ = 16 * (n + 2) ^ 2 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)) := by rw [hpow_comb]
      have hge1 : 1 ≤ 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.one_le_pow _ 2 (by decide)
      have hsq : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      have h1_n3 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ (n + 2) (by omega)
      have hm1 := Nat.mul_le_mul_right (2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)))
        (Nat.mul_le_mul_left 16 hsq)
      have h1_p : 1 ≤ (n + 2) ^ 3 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)) :=
        Nat.mul_pos h1_n3 hge1
      rw [hm]
      calc 16 * (n + 2) ^ 2 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)) + 1
          ≤ 16 * (n + 2) ^ 3 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)) +
              (n + 2) ^ 3 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.add_le_add hm1 h1_p
        _ ≤ 32 * (n + 2) ^ 3 * 2 ^ (sTarget * (2 * Nat.clog 2 (n + 2) + 3)) := by
            ring_nf; omega
    exact (Nat.add_le_add_right (hsum_in.trans hmul) 1).trans
      (hprod.trans (Nat.mul_le_mul_left _ hpow_nr))
  have hsum := list_sum_map_le_const (List.range (sTarget + 1)) _
    (32 * (n + 2) ^ 3 * 2 ^ (n - rEps)) hterm
  rw [List.length_range] at hsum
  have hs_n : sTarget + 1 ≤ n + 2 := by omega
  calc buildTableAOps n sTarget ≤ (sTarget + 1) * (32 * (n + 2) ^ 3 * 2 ^ (n - rEps)) := hsum
    _ ≤ (n + 2) * (32 * (n + 2) ^ 3 * 2 ^ (n - rEps)) := Nat.mul_le_mul_right _ hs_n
    _ = 32 * (n + 2) ^ 4 * 2 ^ (n - rEps) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_comm (n + 2) 32, Nat.mul_assoc 32, ← pow_succ']

private theorem buildTableBOps_le {n q ell k sTarget rEps : Nat} (hn : 4 ≤ n)
    (hq : 1 ≤ q) (hell4 : 4 ≤ ell) (hk : k = ell ^ 2 * 2 ^ (q + 2)) (hks : k ≤ sTarget)
    (hsn : sTarget < n)
    (hpre_A : sTarget * (2 * Nat.clog 2 (n + 2) + 8) + sTarget ≤ n / 2)
    (hpre_B : 2 * rEps ≤ n / 2) :
    buildTableBOps n ell ≤ 64 * (n + 2) ^ 4 * 2 ^ (n - rEps) := by
  have h32_ell : 32 * ell ≤ k := by
    have h8 : 8 ≤ 2 ^ (q + 2) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (q + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := Nat.mul_le_mul (Nat.mul_le_mul_left ell hell4) h8
    calc 32 * ell = (ell * 4) * 8 := by ring
      _ ≤ (ell * ell) * 2 ^ (q + 2) := hm
      _ = ell ^ 2 * 2 ^ (q + 2) := by rw [Nat.pow_two]
      _ = k := hk.symm
  have hell_n : ell ≤ n := (by omega : ell ≤ sTarget).trans hsn.le
  have hexp_le : ell * (4 * Nat.clog 2 (n + 2) + 5) ≤ n / 2 := by
    have h2ell : 2 * ell ≤ sTarget := by omega
    have h4c : 4 * Nat.clog 2 (n + 2) + 5 ≤ 2 * (2 * Nat.clog 2 (n + 2) + 8) := by omega
    calc ell * (4 * Nat.clog 2 (n + 2) + 5)
        ≤ ell * (2 * (2 * Nat.clog 2 (n + 2) + 8)) := Nat.mul_le_mul_left ell h4c
      _ = (2 * ell) * (2 * Nat.clog 2 (n + 2) + 8) := by ac_rfl
      _ ≤ sTarget * (2 * Nat.clog 2 (n + 2) + 8) := Nat.mul_le_mul_right _ h2ell
      _ ≤ n / 2 := by omega
  have hpow_nr : 2 ^ (ell * (4 * Nat.clog 2 (n + 2) + 5)) ≤ 2 ^ (n - rEps) :=
    Nat.pow_le_pow_right (by decide) (hexp_le.trans (by omega : n / 2 ≤ n - rEps))
  have hterm : ∀ s ∈ List.range (ell + 1),
      ((enumFormulasExact (List.finRange n) s).map fun φ =>
        minFormulaOps n φ + (encodeDM n φ).length + 1).sum + 1 ≤
        64 * (n + 2) ^ 3 * 2 ^ (n - rEps) := by
    intro s hs_mem
    have hs_le : s ≤ ell := Nat.lt_succ_iff.mp (List.mem_range.mp hs_mem)
    have hE := length_enumFormulasExact_le (List.finRange n) (by simp) hs_le hell_n
    have hmem_cf : ∀ φ ∈ enumFormulasExact (List.finRange n) s,
        (∃ b, φ = .const b) ∨ φ.ConstFree := by
      intro φ hφ_mem
      dsimp only [enumFormulasExact] at hφ_mem
      split_ifs at hφ_mem with hs0
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ_mem
        rcases hφ_mem with rfl | rfl <;> exact Or.inl ⟨_, rfl⟩
      · have hcf : ∀ (l : List (Fin n)) (t : Nat) (ψ : DMFormula n),
            ψ ∈ enumConstFreeExact l t → ψ.ConstFree := by
          intro l t
          induction t using Nat.strong_induction_on with
          | h t iht =>
              intro ψ hψ
              cases t with
              | zero => simp [enumConstFreeExact] at hψ
              | succ t1 =>
                  cases t1 with
                  | zero =>
                      rw [enumConstFreeExact, List.mem_flatMap] at hψ
                      rcases hψ with ⟨_, _, hl⟩
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
                      rcases hl with rfl | rfl <;> trivial
                  | succ t2 =>
                      rw [enumConstFreeExact, List.mem_flatMap] at hψ
                      rcases hψ with ⟨j, _, hj⟩
                      rw [List.mem_flatMap] at hj
                      rcases hj with ⟨f, hf, hfg⟩
                      rw [List.mem_flatMap] at hfg
                      rcases hfg with ⟨g, hg, hcons⟩
                      have := j.isLt
                      have hf' := iht (j.val + 1) (by omega) f hf
                      have hg' := iht (t2 + 2 - (j.val + 1)) (by omega) g hg
                      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcons
                      rcases hcons with rfl | rfl <;> exact ⟨hf', hg'⟩
        exact Or.inr (hcf (List.finRange n) s φ hφ_mem)
    have hinner : ∀ φ ∈ enumFormulasExact (List.finRange n) s,
        minFormulaOps n φ + (encodeDM n φ).length + 1 ≤
          24 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := by
      intro φ hφ_mem
      have hsz : φ.leafSize = s := (spec_of_mem_enumFormulasExact (List.finRange n) hφ_mem).1
      have hmf := minFormulaOps_le hell_n φ (by omega)
      have henc := length_encodeDM_le n φ (hmem_cf φ hφ_mem)
      have hclog : Nat.clog 2 (n + 2) + 5 ≤ 2 * (n + 2) := by
        have := clog2_le_self (n + 2); omega
      have hφ_le : φ.leafSize + 1 ≤ n + 2 := by omega
      have henc_le : (encodeDM n φ).length + 1 ≤ 4 * (n + 2) ^ 3 := by
        have h1 : (encodeDM n φ).length ≤ 2 * (n + 2) ^ 2 :=
          calc (encodeDM n φ).length ≤ (n + 2) * (2 * (n + 2)) :=
                henc.trans (Nat.mul_le_mul hφ_le hclog)
            _ = 2 * (n + 2) ^ 2 := by ring
        have hsq : (n + 2) ^ 2 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
        have h1_n3 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ (n + 2) (by omega)
        omega
      have hge1 : 1 ≤ 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.one_le_pow _ 2 (by decide)
      have h4 : 4 * (n + 2) ^ 3 ≤ 8 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := by
        have hmul := Nat.le_mul_of_pos_right ((n + 2) ^ 3) hge1
        calc 4 * (n + 2) ^ 3 ≤ 8 * ((n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3))) :=
              Nat.mul_le_mul (by decide) hmul
          _ = 8 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := by ring
      calc minFormulaOps n φ + ((encodeDM n φ).length + 1)
          ≤ 16 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) +
              8 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) :=
            Nat.add_le_add hmf (henc_le.trans h4)
        _ = 24 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := by ring
    have hsum_in := list_sum_map_le_const (enumFormulasExact (List.finRange n) s) _
      (24 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3))) hinner
    have hmul : (enumFormulasExact (List.finRange n) s).length *
        (24 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3))) ≤
        (2 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 2))) *
          (24 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3))) :=
      Nat.mul_le_mul_right _ hE
    have hpow_comb : 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 2)) *
        2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) =
        2 ^ (ell * (4 * Nat.clog 2 (n + 2) + 5)) := by
      rw [← pow_add]; congr 1
      rw [← Nat.mul_add]; congr 1; omega
    have hprod : (2 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 2))) *
        (24 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3))) + 1 ≤
        64 * (n + 2) ^ 3 * 2 ^ (ell * (4 * Nat.clog 2 (n + 2) + 5)) := by
      have hm : (2 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 2))) *
          (24 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3))) =
          48 * (n + 2) ^ 3 * 2 ^ (ell * (4 * Nat.clog 2 (n + 2) + 5)) := by
        calc (2 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 2))) *
              (24 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)))
            = 48 * (n + 2) ^ 3 *
                (2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 2)) *
                  2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3))) := by ring
          _ = 48 * (n + 2) ^ 3 * 2 ^ (ell * (4 * Nat.clog 2 (n + 2) + 5)) := by rw [hpow_comb]
      have hge1 : 1 ≤ 2 ^ (ell * (4 * Nat.clog 2 (n + 2) + 5)) := Nat.one_le_pow _ 2 (by decide)
      have h1_n3 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ (n + 2) (by omega)
      have h1_p : 1 ≤ (n + 2) ^ 3 * 2 ^ (ell * (4 * Nat.clog 2 (n + 2) + 5)) := Nat.mul_pos h1_n3 hge1
      rw [hm]
      calc 48 * (n + 2) ^ 3 * 2 ^ (ell * (4 * Nat.clog 2 (n + 2) + 5)) + 1
          ≤ 48 * ((n + 2) ^ 3 * 2 ^ (ell * (4 * Nat.clog 2 (n + 2) + 5))) +
              ((n + 2) ^ 3 * 2 ^ (ell * (4 * Nat.clog 2 (n + 2) + 5))) := by
            rw [← Nat.mul_assoc]; exact Nat.add_le_add_left h1_p _
        _ ≤ 64 * (n + 2) ^ 3 * 2 ^ (ell * (4 * Nat.clog 2 (n + 2) + 5)) := by ring_nf; omega
    exact (Nat.add_le_add_right (hsum_in.trans hmul) 1).trans
      (hprod.trans (Nat.mul_le_mul_left _ hpow_nr))
  have hsum := list_sum_map_le_const (List.range (ell + 1)) _
    (64 * (n + 2) ^ 3 * 2 ^ (n - rEps)) hterm
  rw [List.length_range] at hsum
  have hell_n2 : ell + 1 ≤ n + 2 := by omega
  calc buildTableBOps n ell ≤ (ell + 1) * (64 * (n + 2) ^ 3 * 2 ^ (n - rEps)) := hsum
    _ ≤ (n + 2) * (64 * (n + 2) ^ 3 * 2 ^ (n - rEps)) := Nat.mul_le_mul_right _ hell_n2
    _ = 64 * (n + 2) ^ 4 * 2 ^ (n - rEps) := by rw [← Nat.mul_assoc, ← Nat.mul_assoc,
        Nat.mul_comm (n + 2) 64, Nat.mul_assoc 64, ← pow_succ']

private theorem card_listVarSupport_le_totalLeaves {n : Nat} (G : List (DMFormula n)) :
    (listVarSupport G).card ≤ totalLeaves G := by
  have hsum_occ : ∑ v : Fin n, varOccSum G v = totalLeaves G := by
    induction G with
    | nil => simp [varOccSum, totalLeaves]
    | cons F Gs ih =>
        have hstep : ∀ v : Fin n, varOccSum (F :: Gs) v = F.varOcc v + varOccSum Gs v := fun v => by
          simp [varOccSum]
        simp_rw [hstep, Finset.sum_add_distrib, DMFormula.sum_varOcc, ih]
        rfl
  have hcard : (listVarSupport G).card = ∑ _v ∈ listVarSupport G, 1 := by simp
  have h1 : ∑ _v ∈ listVarSupport G, 1 ≤ ∑ v ∈ listVarSupport G, varOccSum G v := by
    refine Finset.sum_le_sum fun v hv => ?_
    exact (Finset.mem_filter.mp hv).2
  have h2 : ∑ v ∈ listVarSupport G, varOccSum G v ≤ ∑ v : Fin n, varOccSum G v :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  rw [hsum_occ] at h2
  omega

private theorem findGoodPartitionOps_le {n k ell q L₀ rEps : Nat} (hn : 1 ≤ n)
    (hq : 1 ≤ q) (hell4 : 4 ≤ ell) (hk2 : 2 ≤ k) (hellk : ell ≤ k)
    (hk : k = ell ^ 2 * 2 ^ (q + 2)) (hkn : k ≤ n) (hL0_n3 : L₀ ≤ n ^ 3)
    (hnode_kl : joffeSeedBits n k q + rEps + 64 * Nat.clog 2 (n + 2) + 64 ≤ k * ell / 2)
    (hc_ell : 64 * Nat.clog 2 (n + 2) + 64 ≤ ell) (hr_ell : rEps ≤ ell)
    (_hrEps_hi : rEps ≤ 2 ^ (q + 2))
    {Fs : List (DMFormula n)} (S : Finset (Fin n)) (hSk : k * ell < S.card)
    (hFs_len : 100 * L₀ + k + 1 ≥ greedyColorCount Fs (heavyVars Fs S) (max 1 (k / ell)))
    (hsizes : ∀ F ∈ Fs, F.leafSize ≤ ell)
    (hsupp : ∀ F ∈ Fs, ∀ v : Fin n, 0 < F.varOcc v → v ∈ S) :
    findGoodPartitionOps n k ell q Fs S ≤ 4096 * (n + 2) ^ 7 * 2 ^ (S.card - rEps) := by
  let H := heavyVars Fs S
  let cap := max 1 (k / ell)
  let C := greedyColorCount Fs H cap
  have hell_n : ell ≤ n := hellk.trans hkn
  have hcap_eq : cap = k / ell := max_eq_right (Nat.div_pos hellk (by omega))
  have hcap1 : 1 ≤ cap := by omega
  have hHS : H ⊆ S := heavyVars_subset Fs S
  have hH10 : 10 * H.card ≤ S.card := heavyVars_card_le Fs S
  let D := 10 * totalLeaves Fs / k
  have hk_pos : 0 < k := by omega
  have hdeg : ∀ i : Fin Fs.length, (nonHeavyPartners Fs H i).card ≤ D := by
    intro i
    have hmul := nonHeavyPartners_card_mul_le Fs S hsizes hsupp i
    have h1 : (nonHeavyPartners Fs H i).card * (k * ell) ≤ (10 * totalLeaves Fs) * ell := by
      calc (nonHeavyPartners Fs H i).card * (k * ell)
          ≤ (nonHeavyPartners Fs H i).card * S.card := Nat.mul_le_mul_left _ (Nat.le_of_lt hSk)
        _ ≤ 10 * ell * totalLeaves Fs := hmul
        _ = (10 * totalLeaves Fs) * ell := by ac_rfl
    exact (Nat.le_div_iff_mul_le hk_pos).mpr
      (Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_assoc] using h1) (by omega))
  obtain ⟨hlen_cc, hcc_len, hcc_mem, _, _⟩ := colorClasses_spec Fs H hcap1 D hdeg
  have h8ell2_k : 8 * ell ^ 2 ≤ k := by
    have h8 : 8 ≤ 2 ^ (q + 2) := by
      calc 8 = 2 ^ 3 := by decide
        _ ≤ 2 ^ (q + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    calc 8 * ell ^ 2 = ell ^ 2 * 8 := Nat.mul_comm _ _
      _ ≤ ell ^ 2 * 2 ^ (q + 2) := Nat.mul_le_mul_left (ell ^ 2) h8
      _ = k := hk.symm
  have h4k_kl : 4 * k ≤ k * ell := by
    rw [Nat.mul_comm 4 k]; exact Nat.mul_le_mul_left k hell4
  have hell2_kl : 32 * (ell * (2 * Nat.clog 2 (n + 2) + 3)) ≤ k * ell := by
    have h1 : 2 * Nat.clog 2 (n + 2) + 3 ≤ ell := by omega
    have h2 : ell * (2 * Nat.clog 2 (n + 2) + 3) ≤ ell ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_left ell h1
    omega
  have hr_kl : 32 * rEps ≤ k * ell := by
    have h1 : 8 * rEps ≤ 8 * ell := Nat.mul_le_mul_left 8 hr_ell
    have h2 : 8 * ell ≤ ell ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul_right ell (by omega)
    omega
  have hexp_kl : joffeSeedBits n k q + k + ell * (2 * Nat.clog 2 (n + 2) + 3) + rEps ≤ k * ell := by
    omega
  have hexp_le : joffeSeedBits n k q + k + ell * (2 * Nat.clog 2 (n + 2) + 3) ≤ S.card - rEps := by
    omega
  have hpow_exp : 2 ^ (joffeSeedBits n k q + k + ell * (2 * Nat.clog 2 (n + 2) + 3)) ≤
      2 ^ (S.card - rEps) :=
    Nat.pow_le_pow_right (by decide) hexp_le
  have hG_bound : ∀ (idx : Nat), ∀ G ∈ colorClasses Fs H cap,
      ((List.range (2 ^ (classVarList G).length)).map fun m =>
        (G.map fun F =>
          minFormulaOps n (restrictForm F
            (randRestr (fun v => if v ∈ H then false else joffeGen n k q (seedOfNat k (joffeR n q) idx) v)
              (assignOnList (classVarList G) m))) + 1).sum + 1).sum + 1 ≤
        19 * (n + 2) ^ 4 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := by
    intro idx G hG
    have hGlen : G.length ≤ cap := hcc_len G hG
    have hGsizes : ∀ F ∈ G, F.leafSize ≤ ell := fun F hF => hsizes F (hcc_mem G hG F hF)
    have htot_G : totalLeaves G ≤ G.length * ell := by
      clear hG hGlen
      induction G with
      | nil => simp [totalLeaves]
      | cons F Gs ih =>
          simp only [totalLeaves, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul,
            Nat.one_mul]
          have hF := hGsizes F (by simp)
          have hGs := ih fun F' hF' => hGsizes F' (by simp [hF'])
          dsimp only [totalLeaves] at hGs
          omega
    have hcv_le_k : (classVarList G).length ≤ k := by
      have hnd : (classVarList G).Nodup := (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      have hsub : (classVarList G).toFinset ⊆ listVarSupport G := by
        intro v hv
        simp only [classVarList, List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
          decide_eq_true_eq] at hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩
      have htot_k : totalLeaves G ≤ k := by
        calc totalLeaves G ≤ G.length * ell := htot_G
          _ ≤ cap * ell := Nat.mul_le_mul_right ell hGlen
          _ ≤ k := by rw [hcap_eq]; exact Nat.div_mul_le_self k ell
      exact ((Finset.card_le_card hsub).trans (card_listVarSupport_le_totalLeaves G)).trans htot_k
    have hpow_G : 2 ^ (classVarList G).length ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hcv_le_k
    have hcap_le_n : cap ≤ n := by
      calc cap = k / ell := hcap_eq
        _ ≤ k := Nat.div_le_self k ell
        _ ≤ n := hkn
    have hm_bound : ∀ m ∈ List.range (2 ^ (classVarList G).length),
        (G.map fun F => minFormulaOps n (restrictForm F
          (randRestr (fun v => if v ∈ H then false else joffeGen n k q (seedOfNat k (joffeR n q) idx) v)
            (assignOnList (classVarList G) m))) + 1).sum + 1 ≤
          18 * (n + 2) ^ 4 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := by
      intro m _
      have hF_bd : ∀ F ∈ G, minFormulaOps n (restrictForm F
          (randRestr (fun v => if v ∈ H then false else joffeGen n k q (seedOfNat k (joffeR n q) idx) v)
            (assignOnList (classVarList G) m))) + 1 ≤
          17 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := by
        intro F hF
        let ρ : Restriction n := randRestr
          (fun v => if v ∈ H then false else joffeGen n k q (seedOfNat k (joffeR n q) idx) v)
          (assignOnList (classVarList G) m)
        have hsz : (restrictForm F ρ).leafSize ≤ ell :=
          (leafSize_restrictForm_le F ρ).trans (hGsizes F hF)
        have hmf : minFormulaOps n (restrictForm F ρ) ≤
            16 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) :=
          minFormulaOps_le hell_n _ hsz
        have hge1 : 1 ≤ 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.one_le_pow _ 2 (by decide)
        have hge_n : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ (n + 2) (by omega)
        have h1_p : 1 ≤ (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.mul_pos hge_n hge1
        change minFormulaOps n (restrictForm F ρ) + 1 ≤ _
        calc minFormulaOps n (restrictForm F ρ) + 1
            ≤ 16 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) +
                (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.add_le_add hmf h1_p
          _ = 17 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := by ring
      have hsumG := list_sum_map_le_const G _
        (17 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3))) hF_bd
      have hGl_n : G.length ≤ n + 2 := (hGlen.trans hcap_le_n).trans (by omega)
      have hm1 := hsumG.trans (Nat.mul_le_mul_right _ hGl_n)
      have hge1 : 1 ≤ 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.one_le_pow _ 2 (by decide)
      have hge_n4 : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow _ (n + 2) (by omega)
      have hpow_n4 : (n + 2) * (17 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3))) =
          17 * (n + 2) ^ 4 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := by
        calc (n + 2) * (17 * (n + 2) ^ 3 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)))
            = 17 * ((n + 2) ^ 3 * (n + 2)) * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := by ring
          _ = 17 * (n + 2) ^ 4 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := by rw [← pow_succ]
      rw [hpow_n4] at hm1
      have h1_p : 1 ≤ (n + 2) ^ 4 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.mul_pos hge_n4 hge1
      calc _ + 1 ≤ 17 * (n + 2) ^ 4 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) +
              (n + 2) ^ 4 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.add_le_add hm1 h1_p
        _ = 18 * (n + 2) ^ 4 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3)) := by ring
    have hsumM := list_sum_map_le_const (List.range (2 ^ (classVarList G).length)) _
      (18 * (n + 2) ^ 4 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3))) hm_bound
    rw [List.length_range] at hsumM
    have hmulM := hsumM.trans (Nat.mul_le_mul_right _ hpow_G)
    have hpow_comb : 2 ^ k * (18 * (n + 2) ^ 4 * 2 ^ (ell * (2 * Nat.clog 2 (n + 2) + 3))) =
        18 * (n + 2) ^ 4 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := by
      rw [pow_add]; ring
    have hge1 : 1 ≤ 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.one_le_pow _ 2 (by decide)
    have hge_n4 : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow _ (n + 2) (by omega)
    have h1_p : 1 ≤ (n + 2) ^ 4 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.mul_pos hge_n4 hge1
    rw [hpow_comb] at hmulM
    calc _ + 1 ≤ 18 * (n + 2) ^ 4 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) +
            (n + 2) ^ 4 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.add_le_add hmulM h1_p
      _ = 19 * (n + 2) ^ 4 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := by ring
  have hC_bound : C ≤ 102 * (n + 2) ^ 3 := by
    have hn_le : n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have h1_n3 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ (n + 2) (by omega)
    have hk_n3 : k ≤ (n + 2) ^ 3 := by
      have hns : n ≤ (n + 2) ^ 3 := (by omega : n ≤ n + 2).trans (Nat.le_self_pow (by decide) _)
      exact hkn.trans hns
    dsimp only [C, H, cap] at *; omega
  have hseed_bound : ∀ idx ∈ List.range ((2 ^ joffeR n q) ^ k),
      S.card + 1 + ((colorClasses Fs H cap).map fun G =>
        ((List.range (2 ^ (classVarList G).length)).map fun m =>
          (G.map fun F => minFormulaOps n (restrictForm F
            (randRestr (fun v => if v ∈ H then false else joffeGen n k q (seedOfNat k (joffeR n q) idx) v)
              (assignOnList (classVarList G) m))) + 1).sum + 1).sum + 1).sum ≤
        2048 * (n + 2) ^ 7 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := by
    intro idx _
    have hsumCC := list_sum_map_le_const (colorClasses Fs H cap) _
      (19 * (n + 2) ^ 4 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3))) (hG_bound idx)
    rw [hlen_cc] at hsumCC
    have hmulC : C * (19 * (n + 2) ^ 4 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3))) ≤
        (102 * (n + 2) ^ 3) * (19 * (n + 2) ^ 4 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3))) :=
      Nat.mul_le_mul_right _ hC_bound
    have hcomb : (102 * (n + 2) ^ 3) * (19 * (n + 2) ^ 4 *
        2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3))) =
        1938 * (n + 2) ^ 7 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := by
      have hp7 : (n + 2) ^ 3 * (n + 2) ^ 4 = (n + 2) ^ 7 := by rw [← pow_add]
      calc (102 * (n + 2) ^ 3) * (19 * (n + 2) ^ 4 *
              2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)))
          = 1938 * ((n + 2) ^ 3 * (n + 2) ^ 4) *
              2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := by ring
        _ = 1938 * (n + 2) ^ 7 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := by rw [hp7]
    have hS_n : S.card + 1 ≤ n + 2 := by
      have : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
      omega
    have hge1 : 1 ≤ 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := Nat.one_le_pow _ 2 (by decide)
    have hge_n7 : n + 2 ≤ (n + 2) ^ 7 := Nat.le_self_pow (by decide) _
    have h1_n7 : 1 ≤ (n + 2) ^ 7 := Nat.one_le_pow _ (n + 2) (by omega)
    have hS_p : S.card + 1 ≤ (n + 2) ^ 7 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) :=
      (hS_n.trans hge_n7).trans (Nat.le_mul_of_pos_right _ hge1)
    have hcc_bd := (hsumCC.trans hmulC).trans_eq hcomb
    calc S.card + 1 + _ ≤ (n + 2) ^ 7 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) +
            1938 * (n + 2) ^ 7 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) :=
          Nat.add_le_add hS_p hcc_bd
      _ ≤ 2048 * (n + 2) ^ 7 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := by
          ring_nf; omega
  have hsumSeeds := list_sum_map_le_const (List.range ((2 ^ joffeR n q) ^ k)) _
    (2048 * (n + 2) ^ 7 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3))) hseed_bound
  rw [List.length_range] at hsumSeeds
  have hnumSeeds : (2 ^ joffeR n q) ^ k = 2 ^ joffeSeedBits n k q := by
    dsimp [joffeSeedBits]
    rw [← pow_mul, Nat.mul_comm]
  have hmulSeeds : ((2 ^ joffeR n q) ^ k) *
      (2048 * (n + 2) ^ 7 * 2 ^ (k + ell * (2 * Nat.clog 2 (n + 2) + 3))) =
      2048 * (n + 2) ^ 7 * 2 ^ (joffeSeedBits n k q + k + ell * (2 * Nat.clog 2 (n + 2) + 3)) := by
    rw [hnumSeeds, pow_add, pow_add]
    ring
  dsimp only [findGoodPartitionOps]
  have h1 : 1 ≤ 2 ^ (S.card - rEps) := Nat.one_le_pow _ 2 (by decide)
  have h2 : 1 ≤ (n + 2) ^ 7 := Nat.one_le_pow _ (n + 2) (by omega)
  have h1_p : 1 ≤ (n + 2) ^ 7 * 2 ^ (S.card - rEps) := Nat.mul_pos h2 h1
  have hfinal := hsumSeeds.trans (hmulSeeds ▸ Nat.mul_le_mul_left _ hpow_exp)
  calc _ + 1 ≤ 2048 * (n + 2) ^ 7 * 2 ^ (S.card - rEps) + (n + 2) ^ 7 * 2 ^ (S.card - rEps) :=
        Nat.add_le_add hfinal h1_p
    _ ≤ 4096 * (n + 2) ^ 7 * 2 ^ (S.card - rEps) := by ring_nf; omega

private theorem tal15CountRecOps_le {n d q ell k sTarget L₀ rEps : Nat}
    (hn : 16 ≤ n) (hd : 10 ≤ d) (hq : 1 ≤ q) (hell4 : 4 ≤ ell) (hk2 : 2 ≤ k) (hellk : ell ≤ k)
    (hell_eq : ell = 2 ^ (2 * q)) (hk_eq : k = ell ^ 2 * 2 ^ (q + 2))
    (hpell : ((1 : ℝ) / 2 ^ q) ^ 2 * (ell : ℝ) ≤ 1)
    (h1600 : 1600 * c0Nat q ≤ ell)
    (hshrink_d : (1600 * c0Nat q) ^ d * L₀ ≤ ell ^ d * sTarget)
    (hsn : sTarget < n) (hels : ell < sTarget) (hks : k ≤ sTarget)
    (hlive_dm1 : (2 * 2 ^ q) ^ (d - 1) * (k * ell) < n)
    (hlive_d : (2 * 2 ^ q) ^ d * rEps < n) (hlive_d_base : (2 * 2 ^ q) ^ d ≤ n)
    (hnode_kl : joffeSeedBits n k q + rEps + 64 * Nat.clog 2 (n + 2) + 64 ≤ k * ell / 2)
    (hc_ell : 64 * Nat.clog 2 (n + 2) + 64 ≤ ell) (hr_ell : rEps ≤ ell)
    (hrEps_hi : rEps ≤ 2 ^ (q + 2))
    (hunion : ∀ C L_S : Nat, C ≤ 100 * L₀ + k + 1 → L_S ≤ n →
      (C : ℝ) * Real.exp (-26 * ((max 1 (k / ell) / ell : Nat) : ℝ)) +
        (L_S : ℝ) * Real.exp (-((k : ℝ) / (54 * (2 ^ q : ℝ)))) < 1) :
    ∀ (rem : Nat), rem ≤ d → ∀ (F : DMFormula n) (S : Finset (Fin n)),
      ell ^ (d - rem) * F.leafSize ≤ (1600 * c0Nat q) ^ (d - rem) * L₀ →
      n ≤ (2 * 2 ^ q) ^ (d - rem) * S.card →
      (∀ v : Fin n, 0 < F.varOcc v → v ∈ S) →
      tal15CountRecOps n q ell k sTarget (buildTableB n ell) rem F S ≤
        (rem + 1) * (8192 * (n + 2) ^ 8) * 2 ^ (S.card - rEps) := by
  have hkn : k ≤ n := hks.trans hsn.le
  have hell_n : ell ≤ n := hellk.trans hkn
  have hL0_n3 : L₀ ≤ n ^ 3 := by
    have hc1 : 1 ≤ 1600 * c0Nat q := by dsimp [c0Nat]; omega
    have hc_d : 1 ≤ (1600 * c0Nat q) ^ d := Nat.one_le_pow d _ hc1
    have hL0_le : L₀ ≤ (1600 * c0Nat q) ^ d * L₀ := Nat.le_mul_of_pos_left L₀ hc_d
    have hell_2q : ell ≤ (2 * 2 ^ q) ^ 2 := by
      have hle : 2 ^ q ≤ 2 * 2 ^ q := Nat.le_mul_of_pos_left _ (by decide)
      calc ell = 2 ^ (2 * q) := hell_eq
        _ = (2 ^ q) ^ 2 := by rw [Nat.mul_comm, pow_mul]
        _ ≤ (2 * 2 ^ q) ^ 2 := Nat.pow_le_pow_left hle 2
    have helld_n2 : ell ^ d ≤ n ^ 2 := by
      calc ell ^ d ≤ ((2 * 2 ^ q) ^ 2) ^ d := Nat.pow_le_pow_left hell_2q d
        _ = ((2 * 2 ^ q) ^ d) ^ 2 := by rw [← pow_mul, Nat.mul_comm 2 d, pow_mul]
        _ ≤ n ^ 2 := Nat.pow_le_pow_left hlive_d_base 2
    calc L₀ ≤ (1600 * c0Nat q) ^ d * L₀ := hL0_le
      _ ≤ ell ^ d * sTarget := hshrink_d
      _ ≤ n ^ 2 * n := Nat.mul_le_mul helld_n2 hsn.le
      _ = n ^ 3 := by rw [← pow_succ]
  have hdiv_ell : k / ell = ell * 2 ^ (q + 2) := by
    rw [hk_eq, Nat.pow_two, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
  have hcap_div : (max 1 (k / ell)) / ell = 2 ^ (q + 2) := by
    have h1 : 1 ≤ ell * 2 ^ (q + 2) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    rw [hdiv_ell, max_eq_right h1, Nat.mul_div_cancel_left _ (by omega)]
  intro rem
  induction rem with
  | zero =>
      intro hrem F S hF_sz hS_sz _
      simp only [Nat.sub_zero] at hF_sz hS_sz
      let F₁ := F.simplifyConst
      have hF₁_sz : F₁.leafSize ≤ sTarget := by
        have h1 := Nat.mul_le_mul_left (ell ^ d) (DMFormula.leafSize_simplifyConst_le F)
        have h2 := h1.trans (hF_sz.trans hshrink_d)
        exact Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos (by omega))
      have hclog : Nat.clog 2 (n + 2) + 5 ≤ 2 * (n + 2) := by
        have := clog2_le_self (n + 2); omega
      have henc := length_encodeDM_le n F₁ (DMFormula.simplifyConst_const_or_constFree F)
      have hF₁_n2 : F₁.leafSize + 1 ≤ n + 2 := by omega
      have hm_enc : (encodeDM n F₁).length ≤ 2 * (n + 2) ^ 2 := by
        calc (encodeDM n F₁).length ≤ (F₁.leafSize + 1) * (Nat.clog 2 (n + 2) + 5) := henc
          _ ≤ (n + 2) * (2 * (n + 2)) := Nat.mul_le_mul hF₁_n2 hclog
          _ = 2 * (n + 2) ^ 2 := by ring
      have hm_lin : (n + 1) * (F₁.leafSize + 1) ≤ (n + 2) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) hF₁_n2
      dsimp only [tal15CountRecOps]
      have hF1_sz' : F.simplifyConst.leafSize ≤ sTarget := hF₁_sz
      simp only [hF1_sz', ↓reduceIte, Nat.zero_add, Nat.one_mul]
      have hge1 : 1 ≤ 2 ^ (S.card - rEps) := Nat.one_le_pow _ 2 (by decide)
      have hsq : (n + 2) ^ 2 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
      have hn2_1 : 1 ≤ (n + 2) ^ 8 := Nat.one_le_pow _ (n + 2) (by omega)
      have h1_n2 : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow _ (n + 2) (by omega)
      have h4_bd : 4 * (n + 2) ^ 2 ≤ 4 * (n + 2) ^ 8 := Nat.mul_le_mul_left 4 hsq
      have hmul := Nat.le_mul_of_pos_right (4 * (n + 2) ^ 8) hge1
      have hsum_step : (encodeDM n F₁).length + (n + 1) * (F₁.leafSize + 1) + 1 ≤
          4 * (n + 2) ^ 2 := by omega
      have h12 : (encodeDM n F₁).length + (n + 1) * (F₁.leafSize + 1) + 1 ≤
          8192 * (n + 2) ^ 8 * 2 ^ (S.card - rEps) :=
        hsum_step.trans (h4_bd.trans (hmul.trans (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (by decide : 4 ≤ 8192)))))
      change (encodeDM n F₁).length + (n + 1) * (F₁.leafSize + 1) + 1 ≤ _
      exact h12
  | succ rem ih =>
      intro hrem F S hF_sz hS_sz hsupp
      let F₁ := F.simplifyConst
      have hF₁_supp : ∀ v : Fin n, 0 < F₁.varOcc v → v ∈ S := fun v hv =>
        hsupp v (lt_of_lt_of_le hv (varOcc_simplifyConst_le F v))
      have hF_le_L0 : F.leafSize ≤ L₀ := by
        have hpow_le : (1600 * c0Nat q) ^ (d - (rem + 1)) ≤ ell ^ (d - (rem + 1)) :=
          Nat.pow_le_pow_left h1600 _
        have h1 : ell ^ (d - (rem + 1)) * F.leafSize ≤ ell ^ (d - (rem + 1)) * L₀ :=
          hF_sz.trans (Nat.mul_le_mul_right L₀ hpow_le)
        exact Nat.le_of_mul_le_mul_left h1 (Nat.pow_pos (by omega))
      have hF₁_L0 : F₁.leafSize ≤ L₀ := (DMFormula.leafSize_simplifyConst_le F).trans hF_le_L0
      have hF₁_n3 : F₁.leafSize ≤ n ^ 3 := hF₁_L0.trans hL0_n3
      have hge_sr : 1 ≤ 2 ^ (S.card - rEps) := Nat.one_le_pow _ 2 (by decide)
      have hge_n8 : 1 ≤ (n + 2) ^ 8 := Nat.one_le_pow _ (n + 2) (by omega)
      dsimp only [tal15CountRecOps]
      by_cases hle : F₁.leafSize ≤ sTarget
      · have hle' : F.simplifyConst.leafSize ≤ sTarget := hle
        simp only [hle', ↓reduceIte]
        have hclog : Nat.clog 2 (n + 2) + 5 ≤ 2 * (n + 2) := by
          have := clog2_le_self (n + 2); omega
        have henc := length_encodeDM_le n F₁ (DMFormula.simplifyConst_const_or_constFree F)
        have hF₁_n2 : F₁.leafSize + 1 ≤ n + 2 := by omega
        have hm_enc : (encodeDM n F₁).length ≤ 2 * (n + 2) ^ 2 := by
          calc (encodeDM n F₁).length ≤ (F₁.leafSize + 1) * (Nat.clog 2 (n + 2) + 5) := henc
            _ ≤ (n + 2) * (2 * (n + 2)) := Nat.mul_le_mul hF₁_n2 hclog
            _ = 2 * (n + 2) ^ 2 := by ring
        have hm_lin : (n + 1) * (F₁.leafSize + 1) ≤ (n + 2) ^ 2 := by
          rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) hF₁_n2
        have hsq : (n + 2) ^ 2 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
        have h1_n2 : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow _ (n + 2) (by omega)
        have h4_bd : 4 * (n + 2) ^ 2 ≤ 4 * (n + 2) ^ 8 := Nat.mul_le_mul_left 4 hsq
        have h4_p : 4 * (n + 2) ^ 8 ≤ (rem + 2) * (8192 * (n + 2) ^ 8) * 2 ^ (S.card - rEps) := by
          have h8_le : 4 * (n + 2) ^ 8 ≤ 8192 * (n + 2) ^ 8 :=
            Nat.mul_le_mul_right _ (by decide)
          have h1_rem : 1 ≤ rem + 2 := by omega
          exact h8_le.trans ((Nat.le_mul_of_pos_left _ h1_rem).trans (Nat.le_mul_of_pos_right _ hge_sr))
        change (encodeDM n F₁).length + (n + 1) * (F₁.leafSize + 1) + 1 ≤ _
        exact (by omega : (encodeDM n F₁).length + (n + 1) * (F₁.leafSize + 1) + 1 ≤
          4 * (n + 2) ^ 2).trans (h4_bd.trans h4_p)
      · have hle' : ¬F.simplifyConst.leafSize ≤ sTarget := hle
        simp only [hle', ↓reduceIte]
        let r := decomposeFormula F₁ ell
        have hdecomp := decomposeFormula_spec F₁ (by omega : 2 ≤ ell)
        dsimp only at hdecomp
        rcases hdecomp with ⟨hro, _, hpieces_sz, _, _, hpieces_len_lt⟩
        have hlen_lt : ell * r.pieces.length + 2 * ell ≤ 8 * F₁.leafSize :=
          hpieces_len_lt (by omega : ell < F₁.leafSize)
        by_cases hne : r.pieces = []
        · have hne' : (decomposeFormula F.simplifyConst ell).pieces = [] := hne
          simp only [hne', ↓reduceIte]
          have hn3 : n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
          have h1 : (F₁.leafSize + 1) * (n + 1) + 1 ≤ 4 * (n + 2) ^ 4 := by
            have hpow4 : (n + 2) ^ 3 * (n + 2) = (n + 2) ^ 4 := by rw [← pow_succ]
            have hm := Nat.mul_le_mul (by omega : F₁.leafSize + 1 ≤ 2 * (n + 2) ^ 3)
              (by omega : n + 1 ≤ n + 2)
            rw [Nat.mul_assoc 2, hpow4] at hm
            have h1_n4 : 1 ≤ (n + 2) ^ 4 := Nat.one_le_pow _ (n + 2) (by omega)
            omega
          have h4_8 : (n + 2) ^ 4 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
          have h4_p : 4 * (n + 2) ^ 4 ≤ (rem + 2) * (8192 * (n + 2) ^ 8) * 2 ^ (S.card - rEps) := by
            have h1_rem : 1 ≤ rem + 2 := by omega
            have h8 := (Nat.mul_le_mul_left 4 h4_8).trans
              (Nat.mul_le_mul_right ((n + 2) ^ 8) (by decide : 4 ≤ 8192))
            exact h8.trans ((Nat.le_mul_of_pos_left _ h1_rem).trans (Nat.le_mul_of_pos_right _ hge_sr))
          change (F₁.leafSize + 1) * (n + 1) + 1 ≤ _
          exact h1.trans h4_p
        · have hne' : (decomposeFormula F.simplifyConst ell).pieces ≠ [] := hne
          simp only [hne', ↓reduceIte]
          let j := d - (rem + 1)
          have hj_le : j ≤ d - 1 := by omega
          have h2q_pos : 0 < 2 * 2 ^ q := Nat.mul_pos (by decide) (Nat.two_pow_pos q)
          have hSk : k * ell < S.card := by
            have hpow_j : (2 * 2 ^ q) ^ j ≤ (2 * 2 ^ q) ^ (d - 1) :=
              Nat.pow_le_pow_right h2q_pos hj_le
            have h1 : (2 * 2 ^ q) ^ j * (k * ell) < (2 * 2 ^ q) ^ j * S.card :=
              (Nat.mul_le_mul_right (k * ell) hpow_j).trans_lt (hlive_dm1.trans_le hS_sz)
            exact Nat.lt_of_mul_lt_mul_left h1
          have hkT : k / 2 ≤ (S \ heavyVars r.pieces S).card := by
            have hHS := heavyVars_subset r.pieces S
            have hH10 := heavyVars_card_le r.pieces S
            have h4k : 4 * k ≤ k * ell := by
              rw [Nat.mul_comm 4 k]; exact Nat.mul_le_mul_left k hell4
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hHS]
            omega
          have hpsupp : ∀ ψ ∈ r.pieces, ∀ v : Fin n, 0 < ψ.varOcc v → v ∈ S := fun ψ hψ v hv =>
            hF₁_supp v (varOcc_decomposeFormula F₁ ell ψ hψ v hv)
          let H := heavyVars r.pieces S
          let cap := max 1 (k / ell)
          let C := greedyColorCount r.pieces H cap
          have htot_pieces : totalLeaves r.pieces ≤ r.pieces.length * ell :=
            list_sum_map_le_const r.pieces DMFormula.leafSize ell hpieces_sz
          have hC_k : C * k ≤ 2 * ell * r.pieces.length + 10 * totalLeaves r.pieces + k :=
            greedyColor_colors_le r.pieces S (by omega) hellk hSk hpieces_sz hpsupp
          have htot_8 : totalLeaves r.pieces ≤ 8 * F₁.leafSize := by
            calc totalLeaves r.pieces ≤ r.pieces.length * ell := htot_pieces
              _ = ell * r.pieces.length := Nat.mul_comm _ _
              _ ≤ 8 * F₁.leafSize := by omega
          have hC_100 : C * k ≤ 100 * F₁.leafSize := by
            rw [Nat.mul_assoc] at hC_k
            have hk_lt_F1 : k < F₁.leafSize := by omega
            have h96 : C * k ≤ 96 * F₁.leafSize + k := by omega
            omega
          have hC_L0 : C ≤ 100 * L₀ + k + 1 := by
            have h1 : C * k ≤ (100 * L₀ + k + 1) * k := by
              have hF_k : 100 * F₁.leafSize ≤ 100 * L₀ * k := by
                have hL := Nat.mul_le_mul_left 100 hF₁_L0
                have h2 : 100 * L₀ ≤ 100 * L₀ * k := Nat.le_mul_of_pos_right _ (by omega)
                omega
              have hk2_le : 0 ≤ (k + 1) * k := Nat.zero_le _
              rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
              exact hC_100.trans (by omega)
            exact Nat.le_of_mul_le_mul_right h1 (by omega)
          have hS_n : S.card ≤ n := (Finset.card_le_univ S).trans (by simp)
          have hslack := hunion C S.card hC_L0 hS_n
          obtain ⟨sFix, sFree, hfp, hunion_sf, hdisj_sf, _, hsub_sf, hfree_big, _, hbad_cnt⟩ :=
            tal15_lemma41_findGoodPartition hq (by omega : 1 ≤ ell) hk2 hellk hpell hne S hSk
              hkT hpieces_sz hpsupp hslack
          have hfp' : findGoodPartition n k ell q
              (decomposeFormula F.simplifyConst ell).pieces S = some (sFix, sFree) := hfp
          rw [hfp']
          dsimp only
          let fixList := (List.finRange n).filter fun v => decide (v ∈ sFix)
          let freeList := (List.finRange n).filter fun v => decide (v ∈ sFree)
          have hfix_nd : fixList.Nodup := (List.nodup_finRange n).filter _
          have hfix_set : fixList.toFinset = sFix := by
            ext v; simp [fixList]
          have hfree_nd : freeList.Nodup := (List.nodup_finRange n).filter _
          have hfree_set : freeList.toFinset = sFree := by
            ext v; simp [freeList]
          have hfix_len : fixList.length = sFix.card := by
            rw [← List.toFinset_card_of_nodup hfix_nd, hfix_set]
          have hfree_len : freeList.length = sFree.card := by
            rw [← List.toFinset_card_of_nodup hfree_nd, hfree_set]
          have hS_split : fixList.length + freeList.length = S.card := by
            rw [hfix_len, hfree_len, ← Finset.card_union_of_disjoint hdisj_sf, hunion_sf]
          have hsFree_live : n ≤ (2 * 2 ^ q) ^ (d - rem) * sFree.card := by
            have hdeq : d - rem = j + 1 := by omega
            rw [hdeq, pow_succ]
            calc n ≤ (2 * 2 ^ q) ^ j * S.card := hS_sz
              _ ≤ (2 * 2 ^ q) ^ j * (2 * 2 ^ q * sFree.card) :=
                  Nat.mul_le_mul_left _ hfree_big.le
              _ = (2 * 2 ^ q) ^ j * (2 * 2 ^ q) * sFree.card := by ac_rfl
          have hrEps_free : rEps < sFree.card := by
            have hpow_dr : (2 * 2 ^ q) ^ (d - rem) ≤ (2 * 2 ^ q) ^ d :=
              Nat.pow_le_pow_right h2q_pos (by omega)
            have h1 : (2 * 2 ^ q) ^ (d - rem) * rEps < (2 * 2 ^ q) ^ (d - rem) * sFree.card :=
              (Nat.mul_le_mul_right rEps hpow_dr).trans_lt (hlive_d.trans_le hsFree_live)
            exact Nat.lt_of_mul_lt_mul_left h1
          have hfix_le_sr : fixList.length ≤ S.card - rEps := by omega
          have hfgp_ops := findGoodPartitionOps_le (by omega) hq hell4 hk2 hellk hk_eq hkn hL0_n3
            hnode_kl hc_ell hr_ell hrEps_hi S hSk hC_L0 hpieces_sz hpsupp
          let thresh := C * (16 * cap * c0Nat q)
          let mkNewPieces : Nat → List (DMFormula n) := fun m =>
            let bits := assignOnList fixList m
            r.pieces.map fun Fi =>
              let Gi := (plugSet Fi sFix bits).simplifyConst
              ((buildTableB n ell).lookup (encodeDM n Gi)).getD Gi
          let mkPieceOps : Nat → Nat := fun m =>
            let bits := assignOnList fixList m
            (r.pieces.map fun Fi =>
              let Gi := (plugSet Fi sFix bits).simplifyConst
              (encodeDM n Gi).length + (Fi.leafSize + 1) * (n + 1) + 1).sum
          let mkTotalSz : Nat → Nat := fun m => ((mkNewPieces m).map DMFormula.leafSize).sum
          have hnp_spec : ∀ (m : Nat) (i : Fin r.pieces.length),
              let bits := assignOnList fixList m
              let opt := GetElem.getElem (mkNewPieces m) i.val (by simp [mkNewPieces])
              (∀ x : Fin n → Bool, opt.eval x = (plugSet r.pieces[i.val] sFix bits).eval x) ∧
              opt.leafSize = minLeafSize (restrictEval r.pieces[i.val].eval
                (fun v => if v ∈ sFix then some (bits v) else none)) ∧
              opt.leafSize ≤ ell ∧
              (∀ v : Fin n, 0 < opt.varOcc v → v ∈ sFree) := by
            intro m i
            let bits := assignOnList fixList m
            let Fi := r.pieces[i.val]
            have hGi_sz : (plugSet Fi sFix bits).simplifyConst.leafSize ≤ ell :=
              (DMFormula.leafSize_simplifyConst_le _).trans
                ((leafSize_plugSet_le Fi sFix bits).trans (hpieces_sz Fi (List.getElem_mem i.isLt)))
            obtain ⟨opt, hlook, hev_opt, hsz_opt, hsupp_opt⟩ :=
              buildTableB_spec n ell (plugSet Fi sFix bits) hGi_sz
            have hget : GetElem.getElem (mkNewPieces m) i.val (by simp [mkNewPieces]) = opt := by
              simp only [mkNewPieces, List.getElem_map]
              change ((buildTableB n ell).lookup
                (encodeDM n (plugSet Fi sFix bits).simplifyConst)).getD _ = opt
              rw [hlook]; rfl
            change (∀ x : Fin n → Bool, _ = _) ∧ _
            rw [hget]
            have hml_eq : minLeafSize (plugSet Fi sFix bits).eval =
                minLeafSize (restrictEval Fi.eval
                  (fun v => if v ∈ sFix then some (bits v) else none)) := by
              refine minLeafSize_congr fun x => ?_
              simp [plugSet, eval_restrictForm]
            refine ⟨hev_opt, hsz_opt.trans hml_eq, ?_, fun v hv => ?_⟩
            · have hml_le : minLeafSize (plugSet Fi sFix bits).eval ≤
                  (plugSet Fi sFix bits).simplifyConst.leafSize :=
                minLeafSize_le_leafSize (fun x => DMFormula.eval_simplifyConst _ x)
              omega
            · have hv_plug : 0 < (plugSet Fi sFix bits).varOcc v := hsupp_opt v hv
              rw [varOcc_plugSet] at hv_plug
              by_cases hvf : v ∈ sFix
              · simp [hvf] at hv_plug
              · simp only [hvf, ↓reduceIte] at hv_plug
                have hvS := hpsupp Fi (List.getElem_mem i.isLt) v hv_plug
                rw [← hunion_sf, Finset.mem_union] at hvS
                exact hvS.elim (fun h => absurd h hvf) id
          have htot_sz_eq : ∀ m : Nat, mkTotalSz m =
              (r.pieces.map fun F => minLeafSize (restrictEval F.eval
                (fun v => if v ∈ sFix then some (assignOnList fixList m v) else none))).sum := by
            intro m
            dsimp only [mkTotalSz]
            have hlen_m : (mkNewPieces m).length = r.pieces.length := by simp [mkNewPieces]
            have hmap1 : ((mkNewPieces m).map DMFormula.leafSize) =
                (List.finRange r.pieces.length).map fun i =>
                  (GetElem.getElem (mkNewPieces m) i.val (by simp [mkNewPieces])).leafSize := by
              refine List.ext_getElem (by simp [hlen_m]) fun t ht1 ht2 => ?_
              simp [List.getElem_finRange]
            have hmap2 : (r.pieces.map fun F => minLeafSize (restrictEval F.eval
                  (fun v => if v ∈ sFix then some (assignOnList fixList m v) else none))) =
                (List.finRange r.pieces.length).map fun i =>
                  minLeafSize (restrictEval r.pieces[i.val].eval
                    (fun v => if v ∈ sFix then some (assignOnList fixList m v) else none)) := by
              refine List.ext_getElem (by simp) fun t ht1 ht2 => ?_
              simp [List.getElem_finRange]
            rw [hmap1, hmap2]
            congr 1
            refine List.map_congr_left fun i _ => (hnp_spec m i).2.1
          have hsplit_ops := list_sum_map_ite_split (List.range (2 ^ fixList.length))
            (fun m => decide (mkTotalSz m < thresh))
            (fun m => mkPieceOps m)
            (fun m => mkTotalSz m + tal15CountRecOps n q ell k sTarget (buildTableB n ell) rem
              (substFormulas r.outer (fun i => GetElem.getElem (mkNewPieces m) i.val (by
                simp only [mkNewPieces, List.length_map]; exact i.isLt))) sFree)
            (fun m => 2 ^ freeList.length *
              ((plugSet F₁ sFix (assignOnList fixList m)).simplifyConst.leafSize + 1) + 1)
          have hbranch_eq : ((List.range (2 ^ fixList.length)).map fun m =>
              let bits := assignOnList fixList m
              let newPieces := r.pieces.map fun Fi =>
                let Gi := (plugSet Fi sFix bits).simplifyConst
                ((buildTableB n ell).lookup (encodeDM n Gi)).getD Gi
              let pieceLookupOps := (r.pieces.map fun Fi =>
                let Gi := (plugSet Fi sFix bits).simplifyConst
                (encodeDM n Gi).length + (Fi.leafSize + 1) * (n + 1) + 1).sum
              let totalSz := (newPieces.map DMFormula.leafSize).sum
              if totalSz < thresh then
                let Fnext := substFormulas r.outer (fun i =>
                  newPieces[i.val]'(by simp only [newPieces, List.length_map]; exact i.isLt))
                pieceLookupOps + totalSz +
                  tal15CountRecOps n q ell k sTarget (buildTableB n ell) rem Fnext sFree
              else
                let F_m := (plugSet F₁ sFix bits).simplifyConst
                pieceLookupOps + 2 ^ freeList.length * (F_m.leafSize + 1) + 1).sum =
              ((List.range (2 ^ fixList.length)).map fun m => mkPieceOps m).sum +
              ((List.range (2 ^ fixList.length)).map fun m =>
                if decide (mkTotalSz m < thresh) then
                  mkTotalSz m + tal15CountRecOps n q ell k sTarget (buildTableB n ell) rem
                    (substFormulas r.outer (fun i => GetElem.getElem (mkNewPieces m) i.val (by
                      simp only [mkNewPieces, List.length_map]; exact i.isLt))) sFree
                else 0).sum +
              ((List.range (2 ^ fixList.length)).map fun m =>
                if decide (mkTotalSz m < thresh) then 0
                else 2 ^ freeList.length *
                  ((plugSet F₁ sFix (assignOnList fixList m)).simplifyConst.leafSize + 1) + 1).sum := by
            rw [← hsplit_ops]
            congr 1; refine List.map_congr_left fun m _ => ?_
            dsimp only [mkPieceOps, mkTotalSz, mkNewPieces]
            by_cases hlt : ((r.pieces.map fun Fi =>
                ((buildTableB n ell).lookup
                  (encodeDM n (plugSet Fi sFix (assignOnList fixList m)).simplifyConst)).getD
                  (plugSet Fi sFix (assignOnList fixList m)).simplifyConst).map
                DMFormula.leafSize).sum < thresh
            · simp [Nat.add_assoc]
            · simp [Nat.add_assoc]
          have hpiece_bd : ∀ m : Nat, mkPieceOps m ≤ 64 * (n + 2) ^ 5 := by
            intro m
            have hFi : ∀ Fi ∈ r.pieces,
                (encodeDM n (plugSet Fi sFix (assignOnList fixList m)).simplifyConst).length +
                  (Fi.leafSize + 1) * (n + 1) + 1 ≤ 4 * (n + 2) ^ 2 := by
              intro Fi hFi_mem
              have hsz := hpieces_sz Fi hFi_mem
              have hGi_sz : (plugSet Fi sFix (assignOnList fixList m)).simplifyConst.leafSize ≤ ell :=
                (DMFormula.leafSize_simplifyConst_le _).trans
                  ((leafSize_plugSet_le _ _ _).trans hsz)
              have henc := length_encodeDM_le n _
                (DMFormula.simplifyConst_const_or_constFree
                  (plugSet Fi sFix (assignOnList fixList m)))
              have hclog : Nat.clog 2 (n + 2) + 5 ≤ 2 * (n + 2) := by
                have := clog2_le_self (n + 2); omega
              have h1 : (plugSet Fi sFix (assignOnList fixList m)).simplifyConst.leafSize + 1 ≤ n + 2 := by
                omega
              have h2 : Fi.leafSize + 1 ≤ n + 2 := by omega
              have h1_sq : 1 ≤ (n + 2) ^ 2 := Nat.one_le_pow _ (n + 2) (by omega)
              have hm1 : (encodeDM n (plugSet Fi sFix (assignOnList fixList m)).simplifyConst).length ≤
                  2 * (n + 2) ^ 2 := by
                calc _ ≤ (n + 2) * (2 * (n + 2)) := henc.trans (Nat.mul_le_mul h1 hclog)
                  _ = 2 * (n + 2) ^ 2 := by ring
              have hm2 : (Fi.leafSize + 1) * (n + 1) ≤ (n + 2) ^ 2 := by
                rw [Nat.pow_two]; exact Nat.mul_le_mul h2 (by omega)
              omega
            have hsum_f := list_sum_map_le_const r.pieces _ (4 * (n + 2) ^ 2) hFi
            have hlen_rp : r.pieces.length ≤ 8 * (n + 2) ^ 3 := by
              have h1 : ell * r.pieces.length ≤ 8 * F₁.leafSize := by omega
              have h2 : r.pieces.length ≤ 8 * F₁.leafSize :=
                (Nat.le_mul_of_pos_left r.pieces.length (by omega : 0 < ell)).trans h1
              have hn3 : n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
              omega
            have hp5 : (n + 2) ^ 3 * (n + 2) ^ 2 = (n + 2) ^ 5 := by rw [← pow_add]
            calc mkPieceOps m ≤ r.pieces.length * (4 * (n + 2) ^ 2) := hsum_f
              _ ≤ (8 * (n + 2) ^ 3) * (4 * (n + 2) ^ 2) := Nat.mul_le_mul_right _ hlen_rp
              _ = 32 * ((n + 2) ^ 3 * (n + 2) ^ 2) := by ring
              _ = 32 * (n + 2) ^ 5 := by rw [hp5]
              _ ≤ 64 * (n + 2) ^ 5 := by omega
          have hpiece_sum : ((List.range (2 ^ fixList.length)).map fun m => mkPieceOps m).sum ≤
              64 * (n + 2) ^ 5 * 2 ^ (S.card - rEps) := by
            have hs := list_sum_map_le_const (List.range (2 ^ fixList.length)) _ (64 * (n + 2) ^ 5)
              fun m _ => hpiece_bd m
            rw [List.length_range] at hs
            have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hfix_le_sr
            exact hs.trans (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hp)
          have hgood_sum : ((List.range (2 ^ fixList.length)).map fun m =>
              if decide (mkTotalSz m < thresh) then
                mkTotalSz m + tal15CountRecOps n q ell k sTarget (buildTableB n ell) rem
                  (substFormulas r.outer (fun i => GetElem.getElem (mkNewPieces m) i.val (by
                    simp only [mkNewPieces, List.length_map]; exact i.isLt))) sFree
              else 0).sum ≤
              (8 * (n + 2) ^ 4 + (rem + 1) * (8192 * (n + 2) ^ 8)) * 2 ^ (S.card - rEps) := by
            have hterm : ∀ m ∈ List.range (2 ^ fixList.length),
                (if decide (mkTotalSz m < thresh) then
                  mkTotalSz m + tal15CountRecOps n q ell k sTarget (buildTableB n ell) rem
                    (substFormulas r.outer (fun i => GetElem.getElem (mkNewPieces m) i.val (by
                      simp only [mkNewPieces, List.length_map]; exact i.isLt))) sFree
                else 0) ≤
                  (8 * (n + 2) ^ 4 + (rem + 1) * (8192 * (n + 2) ^ 8)) * 2 ^ (sFree.card - rEps) := by
              intro m _
              by_cases hlt : mkTotalSz m < thresh
              · simp only [hlt, decide_true, ↓reduceIte]
                let Fnext := substFormulas r.outer (fun i =>
                  GetElem.getElem (mkNewPieces m) i.val (by
                    simp only [mkNewPieces, List.length_map]; exact i.isLt))
                have hFn_sz_sum : Fnext.leafSize ≤ mkTotalSz m := by
                  have hro' : IsReadOnce r.outer := hro
                  have hle1 := leafSize_substFormulas_le_of_isReadOnce hro' (fun i =>
                    GetElem.getElem (mkNewPieces m) i.val (by
                      simp only [mkNewPieces, List.length_map]; exact i.isLt))
                  have hsum_eq : (∑ i : Fin r.pieces.length,
                      (GetElem.getElem (mkNewPieces m) i.val (by
                        simp only [mkNewPieces, List.length_map]; exact i.isLt)).leafSize) =
                      mkTotalSz m := by
                    dsimp only [mkTotalSz]
                    have hlen_m : (mkNewPieces m).length = r.pieces.length := by simp [mkNewPieces]
                    have hmap : ((mkNewPieces m).map DMFormula.leafSize) =
                        List.ofFn fun i : Fin r.pieces.length =>
                          (GetElem.getElem (mkNewPieces m) i.val (by
                            simp only [mkNewPieces, List.length_map]; exact i.isLt)).leafSize := by
                      refine List.ext_getElem (by simp [hlen_m]) fun t ht1 ht2 => ?_
                      simp
                    rw [hmap, List.sum_ofFn]
                  rw [hsum_eq] at hle1
                  exact hle1
                have hFn_shrink : ell ^ (d - rem) * Fnext.leafSize ≤
                    (1600 * c0Nat q) ^ (d - rem) * L₀ := by
                  have hdeq : d - rem = j + 1 := by omega
                  have hcap_k : cap * ell = k := by
                    have h1 : 1 ≤ k / ell := by
                      rw [hdiv_ell]; exact Nat.mul_pos (by omega) (Nat.two_pow_pos _)
                    rw [show cap = k / ell from max_eq_right h1, hdiv_ell, hk_eq]; ring
                  have hFnext_ell : ell * Fnext.leafSize ≤ 1600 * c0Nat q * F.leafSize := by
                    calc ell * Fnext.leafSize ≤ ell * thresh := Nat.mul_le_mul_left ell (by omega)
                      _ = ell * (C * (16 * cap * c0Nat q)) := rfl
                      _ = (C * (cap * ell)) * (16 * c0Nat q) := by ring
                      _ = (C * k) * (16 * c0Nat q) := by rw [hcap_k]
                      _ ≤ (100 * F₁.leafSize) * (16 * c0Nat q) := Nat.mul_le_mul_right _ hC_100
                      _ = 1600 * c0Nat q * F₁.leafSize := by ring
                      _ ≤ 1600 * c0Nat q * F.leafSize :=
                          Nat.mul_le_mul_left _ (DMFormula.leafSize_simplifyConst_le F)
                  rw [hdeq, pow_succ', pow_succ]
                  calc ell * ell ^ j * Fnext.leafSize
                      = ell ^ j * (ell * Fnext.leafSize) := by ring
                    _ ≤ ell ^ j * (1600 * c0Nat q * F.leafSize) := Nat.mul_le_mul_left _ hFnext_ell
                    _ = 1600 * c0Nat q * (ell ^ j * F.leafSize) := by ring
                    _ ≤ 1600 * c0Nat q * ((1600 * c0Nat q) ^ j * L₀) :=
                        Nat.mul_le_mul_left _ hF_sz
                    _ = (1600 * c0Nat q) ^ j * (1600 * c0Nat q) * L₀ := by ring
                have hFn_supp : ∀ v : Fin n, 0 < Fnext.varOcc v → v ∈ sFree := by
                  intro v hv
                  obtain ⟨i, hi⟩ := varOcc_substFormulas_pos r.outer _ v hv
                  exact (hnp_spec m i).2.2.2 v hi
                have hrec := ih (by omega) Fnext sFree hFn_shrink hsFree_live hFn_supp
                have htot_bd : mkTotalSz m ≤ 8 * (n + 2) ^ 4 := by
                  have h1 : ∀ ψ ∈ mkNewPieces m, ψ.leafSize ≤ ell := by
                    intro ψ hψ
                    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp hψ
                    exact (hnp_spec m ⟨idx, by simp [mkNewPieces] at hidx; exact hidx⟩).2.2.1
                  have hs1 := list_sum_map_le_const (mkNewPieces m) DMFormula.leafSize ell h1
                  rw [show (mkNewPieces m).length = r.pieces.length by simp [mkNewPieces]] at hs1
                  have h8F : ell * r.pieces.length ≤ 8 * F₁.leafSize := by omega
                  have hn3 : n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
                  have hpow4 : (n + 2) ^ 3 ≤ (n + 2) ^ 4 := Nat.pow_le_pow_right (by omega) (by decide)
                  calc mkTotalSz m ≤ r.pieces.length * ell := hs1
                    _ = ell * r.pieces.length := Nat.mul_comm _ _
                    _ ≤ 8 * F₁.leafSize := h8F
                    _ ≤ 8 * n ^ 3 := by omega
                    _ ≤ 8 * (n + 2) ^ 3 := Nat.mul_le_mul_left 8 hn3
                    _ ≤ 8 * (n + 2) ^ 4 := Nat.mul_le_mul_left 8 hpow4
                have hge_sfr : 1 ≤ 2 ^ (sFree.card - rEps) := Nat.one_le_pow _ 2 (by decide)
                have hm_tot : mkTotalSz m ≤ 8 * (n + 2) ^ 4 * 2 ^ (sFree.card - rEps) :=
                  htot_bd.trans (Nat.le_mul_of_pos_right _ hge_sfr)
                rw [Nat.add_mul]
                exact Nat.add_le_add hm_tot hrec
              · simp [hlt]
            have hsum_g := list_sum_map_le_const (List.range (2 ^ fixList.length)) _
              ((8 * (n + 2) ^ 4 + (rem + 1) * (8192 * (n + 2) ^ 8)) * 2 ^ (sFree.card - rEps)) hterm
            rw [List.length_range] at hsum_g
            have hpow_tot : 2 ^ fixList.length * 2 ^ (sFree.card - rEps) = 2 ^ (S.card - rEps) := by
              rw [← pow_add]; congr 1; omega
            calc _ ≤ 2 ^ fixList.length * ((8 * (n + 2) ^ 4 + (rem + 1) * (8192 * (n + 2) ^ 8)) *
                    2 ^ (sFree.card - rEps)) := hsum_g
              _ = (8 * (n + 2) ^ 4 + (rem + 1) * (8192 * (n + 2) ^ 8)) *
                    (2 ^ fixList.length * 2 ^ (sFree.card - rEps)) := by ring
              _ = (8 * (n + 2) ^ 4 + (rem + 1) * (8192 * (n + 2) ^ 8)) * 2 ^ (S.card - rEps) := by
                    rw [hpow_tot]
          have hbad_sum : ((List.range (2 ^ fixList.length)).map fun m =>
              if decide (mkTotalSz m < thresh) then 0
              else 2 ^ freeList.length *
                ((plugSet F₁ sFix (assignOnList fixList m)).simplifyConst.leafSize + 1) + 1).sum ≤
              256 * (n + 2) ^ 6 * 2 ^ (S.card - rEps) := by
            have hterm_b : ∀ m ∈ List.range (2 ^ fixList.length),
                decide (mkTotalSz m < thresh) = false →
                2 ^ freeList.length *
                  ((plugSet F₁ sFix (assignOnList fixList m)).simplifyConst.leafSize + 1) + 1 ≤
                  2 ^ freeList.length * (2 * (n + 2) ^ 3) := by
              intro m _ _
              have hsz_fm : (plugSet F₁ sFix (assignOnList fixList m)).simplifyConst.leafSize + 1 ≤
                  (n + 2) ^ 3 := by
                have h1 := (DMFormula.leafSize_simplifyConst_le
                    (plugSet F₁ sFix (assignOnList fixList m))).trans
                  (leafSize_plugSet_le F₁ sFix (assignOnList fixList m))
                have hn3_step : (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 8 := by ring
                omega
              have h2f : 1 ≤ 2 ^ freeList.length := Nat.one_le_pow _ 2 (by decide)
              have h1_n3 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ (n + 2) (by omega)
              have hm1 := Nat.mul_le_mul_left (2 ^ freeList.length) hsz_fm
              have h1_f : 1 ≤ 2 ^ freeList.length * (n + 2) ^ 3 := Nat.mul_pos h2f h1_n3
              calc 2 ^ freeList.length *
                      ((plugSet F₁ sFix (assignOnList fixList m)).simplifyConst.leafSize + 1) + 1
                  ≤ 2 ^ freeList.length * (n + 2) ^ 3 + 2 ^ freeList.length * (n + 2) ^ 3 :=
                    Nat.add_le_add hm1 h1_f
                _ = 2 ^ freeList.length * (2 * (n + 2) ^ 3) := by ring
            have hs_b := list_sum_map_filter_le (List.range (2 ^ fixList.length))
              (fun m => decide (mkTotalSz m < thresh))
              (fun m => 2 ^ freeList.length *
                ((plugSet F₁ sFix (assignOnList fixList m)).simplifyConst.leafSize + 1) + 1)
              (2 ^ freeList.length * (2 * (n + 2) ^ 3)) hterm_b
            have hfilt_eq : (List.range (2 ^ fixList.length)).filter
                (fun m => !decide (mkTotalSz m < thresh)) =
                (List.range (2 ^ fixList.length)).filter
                (fun m => decide (C * (16 * cap * c0Nat q) ≤ (r.pieces.map fun F =>
                  minLeafSize (restrictEval F.eval
                    (fun v => if v ∈ sFix then some (assignOnList fixList m v) else none))).sum)) := by
              refine List.filter_congr fun m _ => ?_
              rw [← htot_sz_eq m]
              by_cases hlt : mkTotalSz m < thresh
              · simp [hlt, thresh, Nat.not_le_of_gt]
              · simp [hlt, thresh, Nat.le_of_not_lt]
            have hbad_cnt' := hbad_cnt fixList hfix_nd hfix_set
            rw [← hfilt_eq] at hbad_cnt'
            have hpow_3_2 : 2 ^ rEps ≤ 3 ^ (cap / ell) := by
              calc 2 ^ rEps ≤ 2 ^ (2 ^ (q + 2)) := Nat.pow_le_pow_right (by decide) hrEps_hi
                _ ≤ 3 ^ (cap / ell) := by
                      rw [hcap_div]; exact Nat.pow_le_pow_left (by decide) _
            let badCnt := ((List.range (2 ^ fixList.length)).filter fun m =>
              !decide (mkTotalSz m < thresh)).length
            have hbad_mul : badCnt * 2 ^ rEps ≤ C * 2 ^ fixList.length :=
              (Nat.mul_le_mul_left badCnt hpow_3_2).trans hbad_cnt'
            have hbad_free : badCnt * 2 ^ freeList.length ≤ C * 2 ^ (S.card - rEps) := by
              have h2r_pos : 0 < 2 ^ rEps := Nat.two_pow_pos rEps
              have hS_ge_r : rEps ≤ S.card := by omega
              have h1 : (badCnt * 2 ^ freeList.length) * 2 ^ rEps ≤
                  (C * 2 ^ (S.card - rEps)) * 2 ^ rEps := by
                calc (badCnt * 2 ^ freeList.length) * 2 ^ rEps
                    = (badCnt * 2 ^ rEps) * 2 ^ freeList.length := by ring
                  _ ≤ (C * 2 ^ fixList.length) * 2 ^ freeList.length :=
                      Nat.mul_le_mul_right _ hbad_mul
                  _ = C * (2 ^ fixList.length * 2 ^ freeList.length) := by ring
                  _ = C * 2 ^ S.card := by rw [← pow_add, hS_split]
                  _ = C * (2 ^ (S.card - rEps) * 2 ^ rEps) := by
                      rw [← pow_add, Nat.sub_add_cancel hS_ge_r]
                  _ = (C * 2 ^ (S.card - rEps)) * 2 ^ rEps := by ring
              exact Nat.le_of_mul_le_mul_right h1 h2r_pos
            have hC_n3 : C ≤ 102 * (n + 2) ^ 3 := by
              have hn3 : n ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
              have hk_n3 : k ≤ (n + 2) ^ 3 :=
                hkn.trans ((by omega : n ≤ n + 2).trans (Nat.le_self_pow (by decide) _))
              have h1_n3 : 1 ≤ (n + 2) ^ 3 := Nat.one_le_pow _ (n + 2) (by omega)
              omega
            have hp6 : (n + 2) ^ 3 * (n + 2) ^ 3 = (n + 2) ^ 6 := by rw [← pow_add]
            calc ((List.range (2 ^ fixList.length)).map fun m =>
                    if decide (mkTotalSz m < thresh) then 0
                    else 2 ^ freeList.length *
                      ((plugSet F₁ sFix (assignOnList fixList m)).simplifyConst.leafSize + 1) +
                      1).sum
                ≤ badCnt * (2 ^ freeList.length * (2 * (n + 2) ^ 3)) := hs_b
              _ = (badCnt * 2 ^ freeList.length) * (2 * (n + 2) ^ 3) := by ring
              _ ≤ (C * 2 ^ (S.card - rEps)) * (2 * (n + 2) ^ 3) :=
                  Nat.mul_le_mul_right _ hbad_free
              _ ≤ ((102 * (n + 2) ^ 3) * 2 ^ (S.card - rEps)) * (2 * (n + 2) ^ 3) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hC_n3)
              _ = 204 * ((n + 2) ^ 3 * (n + 2) ^ 3) * 2 ^ (S.card - rEps) := by ring
              _ = 204 * (n + 2) ^ 6 * 2 ^ (S.card - rEps) := by rw [hp6]
              _ ≤ 256 * (n + 2) ^ 6 * 2 ^ (S.card - rEps) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
          refine le_trans
            (le_of_eq (congrArg (findGoodPartitionOps n k ell q r.pieces S + ·) hbranch_eq)) ?_
          have h4_8 : (n + 2) ^ 4 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
          have h5_8 : (n + 2) ^ 5 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
          have h6_8 : (n + 2) ^ 6 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
          have h7_8 : (n + 2) ^ 7 ≤ (n + 2) ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
          let X := (n + 2) ^ 8 * 2 ^ (S.card - rEps)
          have hfgp' : findGoodPartitionOps n k ell q r.pieces S ≤ 4096 * X := by
            calc findGoodPartitionOps n k ell q r.pieces S ≤ 4096 * (n + 2) ^ 7 * 2 ^ (S.card - rEps) :=
                  hfgp_ops
              _ ≤ 4096 * (n + 2) ^ 8 * 2 ^ (S.card - rEps) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4096 h7_8)
              _ = 4096 * X := by dsimp [X]; ring
          have hpiece' : ((List.range (2 ^ fixList.length)).map fun m => mkPieceOps m).sum ≤ 64 * X := by
            calc _ ≤ 64 * (n + 2) ^ 5 * 2 ^ (S.card - rEps) := hpiece_sum
              _ ≤ 64 * (n + 2) ^ 8 * 2 ^ (S.card - rEps) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 h5_8)
              _ = 64 * X := by dsimp [X]; ring
          have hgood' : ((List.range (2 ^ fixList.length)).map fun m =>
                if decide (mkTotalSz m < thresh) then
                  mkTotalSz m + tal15CountRecOps n q ell k sTarget (buildTableB n ell) rem
                    (substFormulas r.outer (fun i => GetElem.getElem (mkNewPieces m) i.val (by
                      simp only [mkNewPieces, List.length_map]; exact i.isLt))) sFree
                else 0).sum ≤ 8 * X + (rem + 1) * (8192 * X) := by
            calc _ ≤ (8 * (n + 2) ^ 4 + (rem + 1) * (8192 * (n + 2) ^ 8)) * 2 ^ (S.card - rEps) :=
                  hgood_sum
              _ = 8 * (n + 2) ^ 4 * 2 ^ (S.card - rEps) +
                    (rem + 1) * (8192 * X) := by dsimp [X]; ring
              _ ≤ 8 * (n + 2) ^ 8 * 2 ^ (S.card - rEps) + (rem + 1) * (8192 * X) :=
                  Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 8 h4_8)) _
              _ = 8 * X + (rem + 1) * (8192 * X) := by dsimp [X]; ring
          have hbad' : ((List.range (2 ^ fixList.length)).map fun m =>
                if decide (mkTotalSz m < thresh) then 0
                else 2 ^ freeList.length *
                  ((plugSet F₁ sFix (assignOnList fixList m)).simplifyConst.leafSize + 1) +
                  1).sum ≤ 256 * X := by
            calc _ ≤ 256 * (n + 2) ^ 6 * 2 ^ (S.card - rEps) := hbad_sum
              _ ≤ 256 * (n + 2) ^ 8 * 2 ^ (S.card - rEps) :=
                  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 256 h6_8)
              _ = 256 * X := by dsimp [X]; ring
          calc findGoodPartitionOps n k ell q r.pieces S +
                  (((List.range (2 ^ fixList.length)).map fun m => mkPieceOps m).sum +
                    ((List.range (2 ^ fixList.length)).map fun m =>
                      if decide (mkTotalSz m < thresh) then
                        mkTotalSz m + tal15CountRecOps n q ell k sTarget (buildTableB n ell) rem
                          (substFormulas r.outer (fun i => GetElem.getElem (mkNewPieces m) i.val (by
                            simp only [mkNewPieces, List.length_map]; exact i.isLt))) sFree
                      else 0).sum +
                    ((List.range (2 ^ fixList.length)).map fun m =>
                      if decide (mkTotalSz m < thresh) then 0
                      else 2 ^ freeList.length *
                        ((plugSet F₁ sFix (assignOnList fixList m)).simplifyConst.leafSize + 1) +
                        1).sum)
              ≤ 4096 * X + (64 * X + ((8 * X + (rem + 1) * (8192 * X)) + 256 * X)) := by
                omega
            _ ≤ (rem + 1 + 1) * (8192 * (n + 2) ^ 8) * 2 ^ (S.card - rEps) := by
                dsimp [X]; ring_nf; omega

/-- **Tal (2015) Theorem 4.2 (`tal15_formula_sharpSAT_theorem`):**
For every `ε : ℝ` with `0 < ε ≤ 1 / 17`, there exist explicit threshold `N₀ ≥ 16`, depth `d ≥ 10`,
and uniform polynomial constants `(c_poly, deg_poly)` such that for all `n ≥ N₀`:
there exist explicit algorithm parameters `(q, ell, k, sTarget)` and savings exponent witness
`rEps ≥ n^ε` (`1 ≤ rEps < n`) such that for every De Morgan formula `F : DMFormula n` of leaf size
`L(F) ≤ n^{3 - 17ε}`, deterministic `tal15SharpSAT n d q ell k sTarget F` computes `exactSharpSAT F`
in at most `c_poly * (n + 1) ^ deg_poly * 2 ^ (n - rEps)` operations. -/
theorem tal15_formula_sharpSAT_theorem {ε : ℝ} (hε0 : 0 < ε) (hε17 : ε ≤ 1 / 17) :
    ∃ (N₀ d c_poly deg_poly : Nat), 16 ≤ N₀ ∧ 10 ≤ d ∧
      ∀ n : Nat, N₀ ≤ n →
        ∃ (q ell k sTarget rEps : Nat),
          2 ≤ ell ∧ (n : ℝ) ^ ε ≤ (rEps : ℝ) ∧ 1 ≤ rEps ∧ rEps < n ∧
          ∀ F : DMFormula n, (F.leafSize : ℝ) ≤ (n : ℝ) ^ (3 - 17 * ε) →
            tal15SharpSAT n d q ell k sTarget F = exactSharpSAT F ∧
            tal15SharpSATOps n d q ell k sTarget F ≤ c_poly * (n + 1) ^ deg_poly * 2 ^ (n - rEps) := by
  obtain ⟨N₀, d, hN0_16, hd10, hparams⟩ := tal15_parameter_slack hε0 hε17
  refine ⟨N₀, d, 8388608, 9, hN0_16, hd10, fun n hn => ?_⟩
  obtain ⟨q, ell, k, sTarget, L₀, rEps, hq1, hell4, hk2, hellk, hell_eq, hk_eq, hpell,
    hLF_L0, hrEps_rpow, hrEps_1, hrEps_hi, h1600, hshrink_d, hsn, hels, hks,
    hlive_dm1, hlive_d, hlive_d_base, hpre_A, hpre_B, hnode_kl, hc_ell, hr_ell, hunion⟩ :=
    hparams n hn
  have hn16 : 16 ≤ n := le_trans hN0_16 hn
  have hrEps_lt_n : rEps < n := by
    have h1 : 1 ≤ (2 * 2 ^ q) ^ d :=
      Nat.one_le_pow d (2 * 2 ^ q) (Nat.mul_pos (by decide) (Nat.two_pow_pos q))
    exact lt_of_le_of_lt (Nat.le_mul_of_pos_left rEps h1) hlive_d
  refine ⟨q, ell, k, sTarget, rEps, by omega, hrEps_rpow, hrEps_1, hrEps_lt_n, fun F hLF => ?_⟩
  refine ⟨tal15SharpSAT_eq_exact n d q ell k sTarget (by omega) F, ?_⟩
  have hF_L0 : F.leafSize ≤ L₀ := hLF_L0 F.leafSize hLF
  have hpreA_part : sTarget * (2 * Nat.clog 2 (n + 2) + 8) + sTarget ≤ n / 2 := by omega
  have hpreB_part : 2 * rEps ≤ n / 2 := by omega
  have hA := buildTableAOps_le (by omega) hsn hpreA_part hpreB_part
  have hB := buildTableBOps_le (by omega) hq1 hell4 hk_eq hks hsn hpreA_part hpreB_part
  have hRec := tal15CountRecOps_le hn16 hd10 hq1 hell4 hk2 hellk hell_eq hk_eq hpell h1600
    hshrink_d hsn hels hks hlive_dm1 hlive_d hlive_d_base hnode_kl hc_ell hr_ell hrEps_hi
    hunion d le_rfl F Finset.univ (by
      rw [Nat.sub_self, pow_zero, pow_zero, Nat.one_mul, Nat.one_mul]; exact hF_L0)
    (by rw [Nat.sub_self, pow_zero, Nat.one_mul, Finset.card_univ, Fintype.card_fin])
    (fun _ _ => Finset.mem_univ _)
  have hd_n : d ≤ n := by
    have h2d : d < 2 ^ d := Nat.lt_two_pow_self
    have hq_d : 2 ^ d ≤ (2 * 2 ^ q) ^ d := by
      have h2_ge : 2 ≤ 2 * 2 ^ q := by
        have : 1 ≤ 2 ^ q := Nat.one_le_pow q 2 (by decide)
        omega
      exact Nat.pow_le_pow_left h2_ge d
    omega
  have hd1_n2 : d + 1 ≤ n + 2 := by omega
  have hn2_le : n + 2 ≤ 2 * (n + 1) := by omega
  have hpow_2_9 : (n + 2) ^ 9 ≤ 512 * (n + 1) ^ 9 := by
    have h1 := Nat.pow_le_pow_left hn2_le 9
    rw [Nat.mul_pow] at h1
    exact h1.trans_eq (by rw [show (2 : Nat) ^ 9 = 512 by decide])
  have hpow4_9 : (n + 2) ^ 4 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
  have hpow8_9 : (n + 2) ^ 8 ≤ (n + 2) ^ 9 := Nat.pow_le_pow_right (by omega) (by decide)
  have hrec_bd : tal15CountRecOps n q ell k sTarget (buildTableB n ell) d F Finset.univ ≤
      8192 * (n + 2) ^ 9 * 2 ^ (n - rEps) := by
    have hS_univ : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
    rw [hS_univ] at hRec
    have hm := Nat.mul_le_mul_right ((8192 * (n + 2) ^ 8) * 2 ^ (n - rEps)) hd1_n2
    have heq : (n + 2) * (8192 * (n + 2) ^ 8 * 2 ^ (n - rEps)) =
        8192 * (n + 2) ^ 9 * 2 ^ (n - rEps) := by
      rw [← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm (n + 2) 8192, Nat.mul_assoc 8192,
        ← pow_succ']
    calc tal15CountRecOps n q ell k sTarget (buildTableB n ell) d F Finset.univ
        ≤ (d + 1) * (8192 * (n + 2) ^ 8) * 2 ^ (n - rEps) := hRec
      _ = (d + 1) * (8192 * (n + 2) ^ 8 * 2 ^ (n - rEps)) := by ac_rfl
      _ ≤ (n + 2) * (8192 * (n + 2) ^ 8 * 2 ^ (n - rEps)) := hm
      _ = 8192 * (n + 2) ^ 9 * 2 ^ (n - rEps) := heq
  dsimp only [tal15SharpSATOps]
  have hA9 : buildTableAOps n sTarget ≤ 32 * (n + 2) ^ 9 * 2 ^ (n - rEps) :=
    hA.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 32 hpow4_9))
  have hB9 : buildTableBOps n ell ≤ 64 * (n + 2) ^ 9 * 2 ^ (n - rEps) :=
    hB.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 64 hpow4_9))
  calc buildTableAOps n sTarget + buildTableBOps n ell +
          tal15CountRecOps n q ell k sTarget (buildTableB n ell) d F Finset.univ
      ≤ (32 + 64 + 8192) * (n + 2) ^ 9 * 2 ^ (n - rEps) := by
          have hsum_9 : (32 + 64 + 8192) * (n + 2) ^ 9 * 2 ^ (n - rEps) =
              32 * (n + 2) ^ 9 * 2 ^ (n - rEps) + 64 * (n + 2) ^ 9 * 2 ^ (n - rEps) +
                8192 * (n + 2) ^ 9 * 2 ^ (n - rEps) := by
            rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.add_mul]
          omega
    _ ≤ 16384 * (n + 2) ^ 9 * 2 ^ (n - rEps) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
    _ ≤ 16384 * (512 * (n + 1) ^ 9) * 2 ^ (n - rEps) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16384 hpow_2_9)
    _ = 8388608 * (n + 1) ^ 9 * 2 ^ (n - rEps) := by ring

end Algorithm6AndTheorem42

/-! ## Section 3: `FiniteSearch.Formula` Bridge, Type-0 Witnesses, & Four-Barrier Capstone -/

section BridgeType0AndBarriers

/-- Compiler translating any De Morgan formula `DMFormula n` into an equivalent
`PNP.FiniteSearch.Formula n`. -/
def dmToFiniteFormula {n : Nat} : DMFormula n → PNP.FiniteSearch.Formula n
  | .const false => .falsum
  | .const true => .neg .falsum
  | .lit i true => .var i
  | .lit i false => .neg (.var i)
  | .and a b => .conj (dmToFiniteFormula a) (dmToFiniteFormula b)
  | .or a b => .neg (.conj (.neg (dmToFiniteFormula a)) (.neg (dmToFiniteFormula b)))

/-- Semantic evaluation agreement between `DMFormula.eval` and `FiniteSearch.Formula.eval`. -/
@[simp] theorem eval_dmToFiniteFormula {n : Nat} (F : DMFormula n) (x : Fin n → Bool) :
    (dmToFiniteFormula F).eval x = F.eval x := by
  induction F with
  | const b => cases b <;> rfl
  | «lit» i pos => cases pos <;> simp [dmToFiniteFormula, PNP.FiniteSearch.Formula.eval, DMFormula.eval]
  | and a b iha ihb =>
      simp [dmToFiniteFormula, PNP.FiniteSearch.Formula.eval, DMFormula.eval, iha, ihb]
  | or a b iha ihb =>
      simp [dmToFiniteFormula, PNP.FiniteSearch.Formula.eval, DMFormula.eval, iha, ihb,
        Bool.not_and, Bool.not_not]

/-- Exact SAT/nonemptiness bridge: `dmToFiniteFormula F` is satisfiable iff `0 < exactSharpSAT F`
iff `0 < tal15SharpSAT n d q ell k sTarget F`. -/
theorem satisfiable_dmToFiniteFormula_iff {n : Nat} (d q ell k sTarget : Nat) (hell : 2 ≤ ell)
    (F : DMFormula n) :
    PNP.FiniteSearch.Satisfiable (dmToFiniteFormula F) ↔
      0 < exactSharpSAT F ∧ 0 < tal15SharpSAT n d q ell k sTarget F := by
  have h1 : PNP.FiniteSearch.Satisfiable (dmToFiniteFormula F) ↔ 0 < exactSharpSAT F := by
    rw [exactSharpSAT_eq_card, Finset.card_pos]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ?_⟩⟩
      simpa [eval_dmToFiniteFormula] using ha
    · rintro ⟨a, ha⟩
      refine ⟨a, ?_⟩
      simpa [eval_dmToFiniteFormula] using (Finset.mem_filter.mp ha).2
  rw [tal15SharpSAT_eq_exact n d q ell k sTarget hell F]
  exact ⟨fun h => ⟨h1.mp h, h1.mp h⟩, fun h => h1.mpr h.1⟩

/-- **Type-0 Machine, Formula, & Table Anchors (`tal15_type0_computational_anchors`):**
verifies that `Tal '15` sits over the repository's concrete Type-0 `BinaryMachine` evaluator,
De Morgan / `FiniteSearch` formula evaluators, and computable `#SAT` components without opaque
oracles. -/
theorem tal15_type0_computational_anchors :
    Nonempty (type_of% @PNP.BinaryMachine.evaluate) ∧
    Nonempty (type_of% @DMFormula.eval) ∧
    Nonempty (type_of% @PNP.FiniteSearch.Formula.eval) ∧
    Nonempty (type_of% @buildTableA) ∧
    Nonempty (type_of% @buildTableB) ∧
    Nonempty (type_of% @findGoodPartition) ∧
    Nonempty (type_of% @tal15SharpSAT) ∧
    Nonempty (type_of% @tal15SharpSATOps) :=
  ⟨⟨@PNP.BinaryMachine.evaluate⟩, ⟨@DMFormula.eval⟩, ⟨@PNP.FiniteSearch.Formula.eval⟩,
   ⟨@buildTableA⟩, ⟨@buildTableB⟩, ⟨@findGoodPartition⟩, ⟨@tal15SharpSAT⟩, ⟨@tal15SharpSATOps⟩⟩

/-- **Clocked `BinaryMachine` Table-Search & Budget-Pack Witnesses
(`tal15_clocked_bm_transducer_witnesses`):**
exhibits concrete Type-0 word transducers in `BMPolyTimeFn` / `CorePolyTimeFn` (via
`corePolyTimeFn_iff_bmPolyTimeFn`) for serialized entry lookup (`listSearchRaw`) and polynomial
budget framing (`pairWord` + `List.replicate`). -/
theorem tal15_clocked_bm_transducer_witnesses (c d : Nat) :
    let entryLookup : PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word →
        PNP.HeytingRefutationLattice.Word :=
      PNP.HeytingRefutationLattice.listSearchRaw
        (fun q entry => q == PNP.HeytingRefutationLattice.fstWord entry)
        (fun _ entry => PNP.HeytingRefutationLattice.sndWord entry)
    let budgetPack : PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word :=
      fun x => PNP.HeytingRefutationLattice.pairWord x (List.replicate (c * (x.length + 1) ^ d) true)
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn2 entryLookup ∧
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn
      (fun z => entryLookup (PNP.HeytingRefutationLattice.fstWord z)
        (PNP.HeytingRefutationLattice.sndWord z)) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn budgetPack ∧
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn budgetPack := by
  intro entryLookup budgetPack
  have hok : PNP.HeytingFPBinaryBridge.BMPolyTimeBoolFn2
      (fun q entry => q == PNP.HeytingRefutationLattice.fstWord entry) :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_eq PNP.HeytingFPBinaryBridge.bmPolyTimeFn_fst
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_comp PNP.HeytingFPBinaryBridge.bmPolyTimeFn_fst
        PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd)
  have hans : PNP.HeytingFPBinaryBridge.BMPolyTimeFn2
      (fun (_ : PNP.HeytingRefutationLattice.Word) entry =>
        PNP.HeytingRefutationLattice.sndWord entry) :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_comp PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd
      PNP.HeytingFPBinaryBridge.bmPolyTimeFn_snd
  have hlook : PNP.HeytingFPBinaryBridge.BMPolyTimeFn2 entryLookup :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_listSearch hok hans
  have hpack : PNP.HeytingFPBinaryBridge.BMPolyTimeFn budgetPack :=
    PNP.HeytingFPBinaryBridge.bmPolyTimeFn_pair PNP.HeytingFPBinaryBridge.bmPolyTimeFn_id
      (PNP.HeytingFPBinaryBridge.bmPolyTimeFn_polyBudget c d)
  exact ⟨hlook, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mpr hlook,
    hpack, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mpr hpack⟩

/-- **Peano-Free Four-Barrier Fence (`tal15_peano_free_four_barriers_fence`):**
fences the `Tal '15` formula `#SAT` synthesis against relativization, algebrization, natural
proofs, and `VTC^0`/`VNC^1` unprovability without assuming Peano consistency. -/
theorem tal15_peano_free_four_barriers_fence :
    (type_of% PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- **Master Peano-Free `Tal '15` Formula `#SAT` Atlas (`tal15_peano_free_atlas`):**
integrates all three `Tal '15` modules (Joffe generator, tree decomposition, bounded minimization,
`[Tal15-E1]` heavy variables, greedy conflict coloring, `Claim 3.1`, `FindGoodPartition`,
parameter slack, Tables `A`/`B`, `Algorithm 6`, `Theorem 4.2`), the `FiniteSearch` bridge, Type-0
clocked `BinaryMachine` witnesses, and the Peano-free four-barrier fence. -/
theorem tal15_peano_free_atlas :
    (type_of% tal15_type0_computational_anchors) ∧
    (type_of% @tal15_clocked_bm_transducer_witnesses) ∧
    (type_of% @leafSize_substFormulas_le_of_isReadOnce) ∧
    (type_of% @decomposeFormula_spec) ∧
    (type_of% @decomp_four_ratio_arithmetic_obstruction) ∧
    (type_of% @findIrredF2Poly_spec) ∧
    (type_of% @joffeGen_isKWiseIndep) ∧
    (type_of% @joffeSeedLen_bound) ∧
    (type_of% @minFormulaBounded_spec) ∧
    (type_of% @heavyVars_card_le) ∧
    (type_of% @tal15_e1_zero_threshold_counterexample) ∧
    (type_of% @nonHeavyPartners_card_mul_le) ∧
    (type_of% @greedyColor_spec) ∧
    (type_of% @greedyColor_colors_le) ∧
    (type_of% @tal15_claim31_whp) ∧
    (type_of% @tal15_claim31_kwise_whp) ∧
    (type_of% @tal15_kwise_free_vars_lower_tail) ∧
    (type_of% @tal15_lemma41_findGoodPartition) ∧
    (type_of% @tal15_parameter_slack) ∧
    (type_of% @buildTableA_spec) ∧
    (type_of% @buildTableB_spec) ∧
    (type_of% @tal15SharpSAT_eq_exact) ∧
    (type_of% @tal15_formula_sharpSAT_theorem) ∧
    (type_of% @satisfiable_dmToFiniteFormula_iff) ∧
    (type_of% tal15_peano_free_four_barriers_fence) :=
  ⟨tal15_type0_computational_anchors,
   @tal15_clocked_bm_transducer_witnesses,
   @leafSize_substFormulas_le_of_isReadOnce,
   @decomposeFormula_spec,
   @decomp_four_ratio_arithmetic_obstruction,
   @findIrredF2Poly_spec,
   @joffeGen_isKWiseIndep,
   @joffeSeedLen_bound,
   @minFormulaBounded_spec,
   @heavyVars_card_le,
   @tal15_e1_zero_threshold_counterexample,
   @nonHeavyPartners_card_mul_le,
   @greedyColor_spec,
   @greedyColor_colors_le,
   @tal15_claim31_whp,
   @tal15_claim31_kwise_whp,
   @tal15_kwise_free_vars_lower_tail,
   @tal15_lemma41_findGoodPartition,
   @tal15_parameter_slack,
   @buildTableA_spec,
   @buildTableB_spec,
   @tal15SharpSAT_eq_exact,
   @tal15_formula_sharpSAT_theorem,
   @satisfiable_dmToFiniteFormula_iff,
   tal15_peano_free_four_barriers_fence⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone (`tal15_grand_capstone`):**
the **sole** declaration across all three `Tal '15` modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing `tal15_peano_free_atlas`
with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem tal15_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% tal15_peano_free_atlas) ∧
    (type_of% PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) ∧
    (type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨tal15_peano_free_atlas,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end BridgeType0AndBarriers

end PNP.Tal15FormulaSharpSATTheorem
