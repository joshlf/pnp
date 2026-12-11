/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Depth3FormulaDualityCore
import PNP.UniversalDepth2ApproxAndAC0pCorrelationCore
import PNP.GKW21VarietyDisperserAndIPBoundsTheorem
import PNP.FGT22Depth3AffineDisperserLBTheorem
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schuler Width-Reduced Coding, `Parity_n` Depth-3 Formula Bounds, & `Ω(s² / log s)` Separation

Formalizes Sections 4.2 and 6 of Shuichi Hirahara, *A Duality Between Depth-Three Formulas and
Approximation by Depth-Two* (`https://arxiv.org/abs/1705.03588`;
`https://eccc.weizmann.ac.il/report/2017/092/`):

1. **Isolated Satisfiability & `[PPZ97]` Bridge (`Section 1`):**
   - Bridges `PNP.IPZSparsificationCore` (`Lit`/`Clause`/`CNF`) directly to
     `PNP.GKW21VarietyDisperserAndIPBoundsTheorem.ppz97_satisfiability_coding_lemma` via `litToB2`.
2. **Width-Reduced Satisfiability Coding (`Theorem 22`, `[Hir17-E3]`, `Section 2`):**
   - Defines deterministic clause truncation `truncClause`, strips tautological clauses via
     `stripTautCNF` (`[Hir17-E3]` width preservation and `s = 0` empty-index handling), restricts
     unsatisfied wide clauses via `FGT22Depth3AffineDisperserLBTheorem.restrictCNF`, and proves
     `|isoSatCNF ϕ| ≤ 2 · 2^{n(s + 1)/(s + 2)}` for any CNF `ϕ` of size `≤ 2^s`.
3. **Bounded-Width & Unbounded Depth-3 `Parity_n` Formula Bounds (`Corollary 23`, `Theorem 24`,
   `[Hir17-E2]`, `Section 3`):**
   - Constructs the `[Hir17-E2]` non-square block partition (`b = ⌊√n⌋`, `m = ⌈n/b⌉`) for
     `Parity_n`, proves `Corollary 23`, and proves **`Theorem 24`**:
     `2^{2√n - 5} ≤ L_3(Parity_n) ≤ ⌈n/⌊√n⌋⌉ · 2^{⌊√n⌋ + ⌈n/⌊√n⌋⌉ - 2}` together with
     `2^{2⌊√n⌋} ≤ 32 · L_3(Parity_n)` for every `n ≥ 1`.
4. **Depth-3 Circuits vs. Depth-3 Formulas `Ω(s² / log s)` Separation & `FGT22` Contrast
   (`Section 4`):**
   - Formalizes shared-clause `Depth3Circuit n`, constructs balanced `O(n^{1/4} 2^{√n})`
     `Parity_n` circuits for all `n ≥ 16` via block width `k = b - ⌊(log₂ b)/2⌋`, proves the
     quantitative quadratic separation `s² ≤ 18432 · log₂(s) · L_3(Parity_n)`, and pairs it with
     `FGT22Depth3AffineDisperserLBTheorem.ppz_sigma3t_affineParity_lb`.
-/

namespace PNP.WidthReducedCodingAndParityFormulaLBTheorem

open PNP.IPZSparsificationCore
open PNP.Smol93HilbertDimensionCore
open PNP.Smol93ExactModAndMajDegreeCore
open PNP.Depth3FormulaDualityCore
open PNP.UniversalDepth2ApproxAndAC0pCorrelationCore
open PNP.GKW21VarietyDisperserAndIPBoundsTheorem
open PNP.GKW21B2CircuitRewiringCore
open PNP.FGT22Depth3AffineDisperserLBTheorem

/-! ## Section 1: Isolated Satisfying Assignments & `[PPZ97]` Coding Bridge -/

section IsoSatPPZBridge

/-- `Finset` of isolated satisfying assignments of `ϕ : CNF n`: assignments where `ϕ` holds and
flipping any single coordinate falsifies `ϕ`. -/
noncomputable def isoSatCNF {n : Nat} (ϕ : CNF n) : Finset (Cube n) := by
  classical
  exact Finset.univ.filter fun x =>
    cnfEval ϕ x = true ∧ ∀ i : Fin n, cnfEval ϕ (Function.update x i (!(x i))) = false

/-- Membership criterion for `isoSatCNF`. -/
theorem mem_isoSatCNF {n : Nat} {ϕ : CNF n} {x : Cube n} :
    x ∈ isoSatCNF ϕ ↔
      cnfEval ϕ x = true ∧ ∀ i : Fin n, cnfEval ϕ (Function.update x i (!(x i))) = false := by
  simp [isoSatCNF]

/-- Translate an `IPZ` literal `l : Lit n` (`val = true` iff positive) into `B2Literal`. -/
def litToB2 {n : Nat} (l : Lit n) : B2Literal :=
  ⟨l.var.val, !(l.val)⟩

/-- `litToB2` agrees with `Lit` satisfaction on `wordOfFin x`. -/
theorem litToB2_eval {n : Nat} (l : Lit n) (x : Cube n) :
    (litToB2 l).eval (wordOfFin x) = decide (x l.var = l.val) := by
  dsimp only [litToB2, B2Literal.eval]
  rw [lookup_wordOfFin x l.var]
  cases hx : x l.var <;> cases hv : l.val <;> rfl

/-- Translate `C : Clause n` into a `B2Clause` of length `C.card` with all variables `< n`. -/
noncomputable def clauseToB2 {n : Nat} (C : Clause n) : B2Clause :=
  C.toList.map litToB2

/-- Length of `clauseToB2 C` equals `C.card`. -/
theorem clauseToB2_length {n : Nat} (C : Clause n) : (clauseToB2 C).length = C.card := by
  simp [clauseToB2]

/-- Every literal in `clauseToB2 C` has variable `< n`. -/
theorem clauseToB2_vars_lt {n : Nat} (C : Clause n) :
    ∀ l ∈ clauseToB2 C, l.var < n := by
  intro b hb
  rcases List.mem_map.mp hb with ⟨l, _, rfl⟩
  exact l.var.isLt

/-- `clauseToB2 C` agrees semantically with `clauseEval C`. -/
theorem clauseToB2_eval {n : Nat} (C : Clause n) (x : Cube n) :
    (clauseToB2 C).eval (wordOfFin x) = clauseEval C x := by
  rw [Bool.eq_iff_iff]
  dsimp only [B2Clause.eval]
  rw [List.any_eq_true, clauseEval_eq_true_iff]
  constructor
  · rintro ⟨b, hb, hbev⟩
    rcases List.mem_map.mp hb with ⟨l, hl, rfl⟩
    rw [litToB2_eval, decide_eq_true_eq] at hbev
    exact ⟨l, Finset.mem_toList.mp hl, hbev⟩
  · rintro ⟨l, hl, hxl⟩
    refine ⟨litToB2 l, List.mem_map.mpr ⟨l, Finset.mem_toList.mpr hl, rfl⟩, ?_⟩
    rw [litToB2_eval, decide_eq_true_eq]
    exact hxl

/-- Translate `ϕ : CNF n` into a `B2CNF`. -/
noncomputable def cnfToB2 {n : Nat} (ϕ : CNF n) : B2CNF :=
  ϕ.toList.map clauseToB2

/-- `cnfToB2 ϕ` agrees semantically with `cnfEval ϕ`. -/
theorem cnfToB2_eval {n : Nat} (ϕ : CNF n) (x : Cube n) :
    (cnfToB2 ϕ).eval (wordOfFin x) = cnfEval ϕ x := by
  rw [Bool.eq_iff_iff]
  dsimp only [B2CNF.eval]
  rw [List.all_eq_true, cnfEval_eq_true_iff]
  constructor
  · intro h C hC
    have hmem : clauseToB2 C ∈ cnfToB2 ϕ :=
      List.mem_map.mpr ⟨C, Finset.mem_toList.mpr hC, rfl⟩
    have hcl : (clauseToB2 C).eval (wordOfFin x) = true := h _ hmem
    rw [clauseToB2_eval, clauseEval_eq_true_iff] at hcl
    exact hcl
  · intro h cl hcl
    rcases List.mem_map.mp hcl with ⟨C, hC, rfl⟩
    rw [clauseToB2_eval, clauseEval_eq_true_iff]
    exact h C (Finset.mem_toList.mp hC)

/-- Width bound on `ϕ` transfers directly to `CNFHasWidth (cnfToB2 ϕ) n k`. -/
theorem cnfToB2_hasWidth {n k : Nat} {ϕ : CNF n} (hw : ∀ C ∈ ϕ, C.card ≤ k) :
    CNFHasWidth (cnfToB2 ϕ) n k := by
  intro cl hcl
  rcases List.mem_map.mp hcl with ⟨C, hC, rfl⟩
  rw [clauseToB2_length]
  exact ⟨hw C (Finset.mem_toList.mp hC), clauseToB2_vars_lt C⟩

/-- `isoSatCNF ϕ` coincides identically with `isoSatSet (cnfToB2 ϕ) n`. -/
theorem isoSatCNF_eq_isoSatSet {n : Nat} (ϕ : CNF n) :
    isoSatCNF ϕ = isoSatSet (cnfToB2 ϕ) n := by
  ext x
  simp only [mem_isoSatCNF, isoSatSet, Finset.mem_filter, Finset.mem_univ, true_and,
    IsIsolatedSat, cnfToB2_eval, flipFin]

/-- **`[PPZ97]` Satisfiability Coding Lemma for `CNF n`:**
Every `k`-CNF `ϕ` (`k ≥ 1`) satisfies `|isoSatCNF ϕ| ^ k ≤ 2 ^ (n * (k - 1))`. -/
theorem ppz97_cnf_coding {n k : Nat} {ϕ : CNF n} (hk : 1 ≤ k) (hw : ∀ C ∈ ϕ, C.card ≤ k) :
    (isoSatCNF ϕ).card ^ k ≤ 2 ^ (n * (k - 1)) := by
  rw [isoSatCNF_eq_isoSatSet]
  exact ppz97_satisfiability_coding_lemma hk (cnfToB2_hasWidth hw)

end IsoSatPPZBridge

/-! ## Section 2: Width-Reduced Coding Lemma (`Theorem 22`, `[Hir17-E3]`) -/

section WidthReducedCoding

/-- Truncate a clause `C : Clause n` deterministically to at most `k` literals. -/
noncomputable def truncClause {n : Nat} (k : Nat) (C : Clause n) : Clause n :=
  (C.toList.take k).toFinset

/-- Every literal of `truncClause k C` belongs to `C`. -/
theorem truncClause_subset {n : Nat} (k : Nat) (C : Clause n) :
    truncClause k C ⊆ C := by
  intro l hl
  have hmem : l ∈ C.toList.take k := List.mem_toFinset.mp hl
  exact Finset.mem_toList.mp (List.mem_of_mem_take hmem)

/-- Exact cardinality `(truncClause k C).card = min k C.card`. -/
theorem truncClause_card {n : Nat} (k : Nat) (C : Clause n) :
    (truncClause k C).card = min k C.card := by
  dsimp only [truncClause]
  have hnd : (C.toList.take k).Nodup := C.nodup_toList.sublist (List.take_sublist _ _)
  rw [List.toFinset_card_of_nodup hnd, List.length_take, Finset.length_toList]

/-- If `C.card ≤ k`, then `truncClause k C = C`. -/
theorem truncClause_of_card_le {n k : Nat} {C : Clause n} (hle : C.card ≤ k) :
    truncClause k C = C := by
  apply Finset.eq_of_subset_of_card_le (truncClause_subset k C)
  rw [truncClause_card, min_eq_right hle]

/-- A non-tautological clause has all literals on distinct variables, so `|C.image Lit.var| = |C|`
and `|C| ≤ n`. -/
theorem nonTautClause_var_card {n : Nat} {C : Clause n} (hnt : IsNonTautClause C) :
    (C.image Lit.var).card = C.card ∧ C.card ≤ n := by
  have hinj : Set.InjOn Lit.var (C : Set (Lit n)) := by
    rintro ⟨i₁, b₁⟩ h₁ ⟨i₂, b₂⟩ h₂ (rfl : i₁ = i₂)
    by_cases hb : b₁ = b₂
    · subst hb; rfl
    · exfalso
      cases b₁ <;> cases b₂
      · exact hb rfl
      · exact hnt i₁ ⟨h₂, h₁⟩
      · exact hnt i₁ ⟨h₁, h₂⟩
      · exact hb rfl
  have heq : (C.image Lit.var).card = C.card := Finset.card_image_of_injOn hinj
  have hle : (C.image Lit.var).card ≤ n :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  exact ⟨heq, heq ▸ hle⟩

/-- Subset of a non-tautological clause is non-tautological. -/
theorem isNonTautClause_subset {n : Nat} {D C : Clause n} (hsub : D ⊆ C)
    (hnt : IsNonTautClause C) : IsNonTautClause D :=
  fun i ⟨hT, hF⟩ => hnt i ⟨hsub hT, hsub hF⟩

/-- Unique assignment fixing the variables of a non-tautological clause `D` so as to falsify `D`. -/
noncomputable def falsifyClause {n : Nat} (D : Clause n) : Cube n := by
  classical
  exact fun i => decide (⟨i, false⟩ ∈ D)

/-- Every `x : Cube n` falsifying a non-tautological clause `D` agrees with `falsifyClause D` on
every variable in `D.image Lit.var`. -/
theorem agree_falsifyClause_of_eval_false {n : Nat} {D : Clause n} (hnt : IsNonTautClause D)
    {x : Cube n} (hx : clauseEval D x = false) {i : Fin n} (hi : i ∈ D.image Lit.var) :
    x i = falsifyClause D i := by
  rcases Finset.mem_image.mp hi with ⟨⟨i', b⟩, hlD, rfl⟩
  have hnot : ¬ clauseHolds x D := by simpa [clauseEval] using hx
  have hneq : x i' ≠ b := fun h => hnot ⟨⟨i', b⟩, hlD, h⟩
  dsimp only [falsifyClause]
  cases b
  · have htrue : x i' = true := by cases hxi : x i' <;> simp_all
    simp [htrue, hlD]
  · have hfalse : x i' = false := by cases hxi : x i' <;> simp_all
    have hnotMem : ⟨i', false⟩ ∉ D := fun hF => hnt i' ⟨hlD, hF⟩
    simp [hfalse, hnotMem]

/-- Flipping coordinate `j : Fin m` after `mergeAssign I e ρ τ` equals updating `τ` at `j`. -/
private theorem mergeAssign_update {n m : Nat} (I : Finset (Fin n)) (e : Fin m ≃ {x // x ∈ I})
    (ρ : Cube n) (τ : Cube m) (j : Fin m) :
    mergeAssign I e ρ (Function.update τ j (!(τ j))) =
      Function.update (mergeAssign I e ρ τ) (e j).1 (!(mergeAssign I e ρ τ (e j).1)) := by
  funext i
  rw [mergeAssign_apply_equiv]
  by_cases hi : i ∈ I
  · rw [mergeAssign_mem e ρ _ hi]
    by_cases hij : i = (e j).1
    · subst hij
      rw [Equiv.symm_apply_apply, Function.update_self, Function.update_self]
    · have hjne : e.symm ⟨i, hi⟩ ≠ j := fun h => by
        apply hij
        have := congrArg e h
        rw [Equiv.apply_symm_apply] at this
        exact congrArg Subtype.val this
      rw [Function.update_of_ne hjne, Function.update_of_ne hij, mergeAssign_mem e ρ τ hi]
  · have hij : i ≠ (e j).1 := fun h => hi (h ▸ (e j).2)
    rw [mergeAssign_notMem e ρ _ hi, Function.update_of_ne hij, mergeAssign_notMem e ρ τ hi]

/-- Real exponent identity `(n : ℝ) * (s + 1) / (s + 2)` step when `s + 2 ≤ n`. -/
private theorem two_pow_step_cancel (n s : Nat) (hsn : s + 2 ≤ n) :
    (2 : ℝ) ^ (s : ℝ) * (2 : ℝ) ^ (((n - (s + 2) : Nat) : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) =
      (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) / 2 := by
  have hs0 : (s : ℝ) + 2 ≠ 0 := by positivity
  have hsub : ((n - (s + 2) : Nat) : ℝ) = (n : ℝ) - ((s : ℝ) + 2) := by
    rw [Nat.cast_sub hsn]
    push_cast; ring
  have hexp : (s : ℝ) + (((n - (s + 2) : Nat) : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) =
      (n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2) - 1 := by
    rw [hsub]
    field_simp [hs0]
    ring
  rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hexp, sub_eq_add_neg,
    Real.rpow_add (by norm_num), Real.rpow_neg_one]
  ring

/-- **`Hir17` Theorem 22 (Schuler–PPZ Width-Reduced Satisfiability Coding Lemma, `[Hir17-E3]`):**
For every `n : Nat`, `s : Nat`, and `ϕ : CNF n` with `ϕ.card ≤ 2 ^ s`,
`|isoSatCNF ϕ| ≤ 2 · 2 ^ (n * (s + 1) / (s + 2))`. Handles `s = 0` (`|ϕ| ≤ 1`), deduplicates
truncated clauses, and strips tautological clauses cleanly. -/
theorem hir17_theorem_22_width_reduced_coding :
    ∀ (n s : Nat) (ϕ : CNF n), ϕ.card ≤ 2 ^ s →
      ((isoSatCNF ϕ).card : ℝ) ≤ 2 * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      intro s ϕ hcard
      let ϕ' := stripTautCNF ϕ
      have hspec := stripTautCNF_spec ϕ
      have hϕ'_card : ϕ'.card ≤ 2 ^ s := hspec.1.trans hcard
      have hϕ'_nt : ∀ C ∈ ϕ', IsNonTautClause C := hspec.2.1
      have hiso_eq : isoSatCNF ϕ = isoSatCNF ϕ' := by
        ext x
        dsimp only [ϕ']
        simp only [mem_isoSatCNF, hspec.2.2]
      rw [hiso_eq]
      let k := s + 2
      let ϕtilde : CNF n := ϕ'.image (truncClause k)
      let T₀ := (isoSatCNF ϕ').filter fun x => cnfEval ϕtilde x = true
      let T₁ := (isoSatCNF ϕ').filter fun x => cnfEval ϕtilde x = false
      have hsplit : (isoSatCNF ϕ').card ≤ T₀.card + T₁.card := by
        calc
          (isoSatCNF ϕ').card ≤ (T₀ ∪ T₁).card := by
            refine Finset.card_le_card fun x hx => Finset.mem_union.mpr ?_
            cases hev : cnfEval ϕtilde x
            · exact Or.inr (Finset.mem_filter.mpr ⟨hx, hev⟩)
            · exact Or.inl (Finset.mem_filter.mpr ⟨hx, hev⟩)
          _ ≤ T₀.card + T₁.card := Finset.card_union_le T₀ T₁
      -- Part A (`T₀ ⊆ isoSatCNF ϕtilde`): PPZ97 on `k`-CNF `ϕtilde` gives `|T₀| ≤ 2^{n(s+1)/(s+2)}`.
      have hT₀_sub : T₀ ⊆ isoSatCNF ϕtilde := by
        intro x hx
        obtain ⟨hxIso, hxTilde⟩ := Finset.mem_filter.mp hx
        rw [mem_isoSatCNF] at hxIso ⊢
        refine ⟨hxTilde, fun i => ?_⟩
        have hfl := hxIso.2 i
        rw [← Bool.not_eq_true, cnfEval_eq_true_iff] at hfl
        dsimp only [cnfHolds] at hfl
        push Not at hfl
        obtain ⟨C, hC, hCfalse⟩ := hfl
        rw [← Bool.not_eq_true, cnfEval_eq_true_iff]
        intro htilde
        obtain ⟨l, hl, hfl⟩ := htilde (truncClause k C) (Finset.mem_image_of_mem _ hC)
        exact hCfalse ⟨l, truncClause_subset k C hl, hfl⟩
      have hT₀_pow : T₀.card ^ k ≤ 2 ^ (n * (s + 1)) := by
        have hw : ∀ D ∈ ϕtilde, D.card ≤ k := by
          intro D hD
          rcases Finset.mem_image.mp hD with ⟨C, _, rfl⟩
          rw [truncClause_card]
          exact min_le_left _ _
        have hppz := ppz97_cnf_coding (by omega : 1 ≤ k) hw
        have hksub : k - 1 = s + 1 := by omega
        rw [hksub] at hppz
        exact (Nat.pow_le_pow_left (Finset.card_le_card hT₀_sub) k).trans hppz
      have hT₀_real : (T₀.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) := by
        have hpowR : (T₀.card : ℝ) ^ k ≤ (2 : ℝ) ^ (n * (s + 1)) := by exact_mod_cast hT₀_pow
        have hk_pos : (0 : ℝ) < (k : ℝ) := by dsimp only [k]; positivity
        have h1 : ((T₀.card : ℝ) ^ k) ^ ((k : ℝ)⁻¹) = (T₀.card : ℝ) := by
          rw [← Real.rpow_natCast (T₀.card : ℝ) k, ← Real.rpow_mul (Nat.cast_nonneg _),
            mul_inv_cancel₀ hk_pos.ne', Real.rpow_one]
        have h2 : ((2 : ℝ) ^ (n * (s + 1))) ^ ((k : ℝ)⁻¹) =
            (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) := by
          rw [← Real.rpow_natCast (2 : ℝ), ← Real.rpow_mul (by norm_num)]
          congr 1
          dsimp only [k]
          push_cast; ring
        rw [← h1, ← h2]
        exact Real.rpow_le_rpow (by positivity) hpowR (inv_nonneg.mpr hk_pos.le)
      -- Part B (`T₁`): each `x ∈ T₁` falsifies some wide `truncClause k C` (`k ≤ C.card ≤ n`).
      let wideClauses := ϕ'.filter fun C => k ≤ C.card
      have hT₁_cover : T₁ ⊆ wideClauses.biUnion fun C =>
          T₁.filter fun x => clauseEval (truncClause k C) x = false := by
        intro x hx
        have hxF := (Finset.mem_filter.mp hx).2
        rw [← Bool.not_eq_true, cnfEval_eq_true_iff] at hxF
        dsimp only [cnfHolds] at hxF
        push Not at hxF
        obtain ⟨D, hD, hDfalse⟩ := hxF
        rcases Finset.mem_image.mp hD with ⟨C, hC, rfl⟩
        have hxIso := (Finset.mem_filter.mp hx).1
        have hxC : clauseEval C x = true := by
          have := (cnfEval_eq_true_iff ϕ' x).mp (mem_isoSatCNF.mp hxIso).1 C hC
          exact (clauseEval_eq_true_iff C x).mpr this
        have hk_le : k ≤ C.card := by
          by_contra hlt
          have hle : C.card ≤ k := by omega
          rw [truncClause_of_card_le hle] at hDfalse
          have : clauseHolds x C := (clauseEval_eq_true_iff C x).mp hxC
          exact hDfalse this
        refine Finset.mem_biUnion.mpr ⟨C, Finset.mem_filter.mpr ⟨hC, hk_le⟩,
          Finset.mem_filter.mpr ⟨hx, ?_⟩⟩
        simpa [clauseEval] using hDfalse
      have hT₁_branch : ∀ C ∈ wideClauses,
          ((T₁.filter fun x => clauseEval (truncClause k C) x = false).card : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) / (2 : ℝ) ^ (s : ℝ) := by
        intro C hCmem
        obtain ⟨hCϕ', hk_le⟩ := Finset.mem_filter.mp hCmem
        have hCnt : IsNonTautClause C := hϕ'_nt C hCϕ'
        have hCn : C.card ≤ n := (nonTautClause_var_card hCnt).2
        have hkn : k ≤ n := hk_le.trans hCn
        let D := truncClause k C
        have hDnt : IsNonTautClause D := isNonTautClause_subset (truncClause_subset k C) hCnt
        have hDcard : D.card = k := by rw [truncClause_card, min_eq_left hk_le]
        let V := D.image Lit.var
        have hVcard : V.card = k := (nonTautClause_var_card hDnt).1.trans hDcard
        let I := Vᶜ
        have hIcard : I.card = n - k := by
          rw [Finset.card_compl, Fintype.card_fin, hVcard]
        let e : Fin (n - k) ≃ {i : Fin n // i ∈ I} :=
          (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hIcard)).symm
        let ρ : Cube n := falsifyClause D
        let ϕres : CNF (n - k) := restrictCNF I e ρ ϕ'
        have hmap_sub : (T₁.filter fun x => clauseEval D x = false).card ≤
            (isoSatCNF ϕres).card := by
          refine Finset.card_le_card_of_injOn (fun x j => x (e j).1) ?_ ?_
          · intro x hx
            obtain ⟨hxT₁, hxD⟩ := Finset.mem_filter.mp hx
            have hxIso := (Finset.mem_filter.mp hxT₁).1
            obtain ⟨hxEv, hxFlip⟩ := mem_isoSatCNF.mp hxIso
            let τ : Cube (n - k) := fun j => x (e j).1
            have hmerge : mergeAssign I e ρ τ = x := by
              funext i
              by_cases hi : i ∈ I
              · rw [mergeAssign_mem e ρ τ hi]
                dsimp only [τ]
                exact congrArg x (congrArg Subtype.val (e.apply_symm_apply ⟨i, hi⟩))
              · rw [mergeAssign_notMem e ρ τ hi]
                have hiV : i ∈ V := by simpa [I] using hi
                exact (agree_falsifyClause_of_eval_false hDnt hxD hiV).symm
            rw [Finset.mem_coe, mem_isoSatCNF]
            refine ⟨?_, fun j => ?_⟩
            · rw [cnfEval_eq_true_iff, cnfHolds_restrictCNF, hmerge]
              exact (cnfEval_eq_true_iff ϕ' x).mp hxEv
            · rw [← Bool.not_eq_true, cnfEval_eq_true_iff, cnfHolds_restrictCNF,
                mergeAssign_update, hmerge]
              have hfl := hxFlip (e j).1
              rw [← Bool.not_eq_true, cnfEval_eq_true_iff] at hfl
              exact hfl
          · intro x₁ hx₁ x₂ hx₂ heq
            have hD1 : clauseEval D x₁ = false := (Finset.mem_filter.mp hx₁).2
            have hD2 : clauseEval D x₂ = false := (Finset.mem_filter.mp hx₂).2
            funext i
            by_cases hi : i ∈ I
            · have he := congrFun heq (e.symm ⟨i, hi⟩)
              simpa [Equiv.apply_symm_apply] using he
            · have hiV : i ∈ V := by simpa [I] using hi
              rw [agree_falsifyClause_of_eval_false hDnt hD1 hiV,
                agree_falsifyClause_of_eval_false hDnt hD2 hiV]
        have hlt_n : n - k < n := by dsimp only [k]; omega
        have hres_card : ϕres.card ≤ 2 ^ s :=
          (Finset.card_image_le.trans (Finset.card_filter_le _ _)).trans hϕ'_card
        have hrec := ih (n - k) hlt_n s ϕres hres_card
        have hstep := two_pow_step_cancel n s hkn
        have hcast : ((T₁.filter fun x => clauseEval D x = false).card : ℝ) ≤
            (isoSatCNF ϕres).card := by exact_mod_cast hmap_sub
        have h2s_pos : (0 : ℝ) < (2 : ℝ) ^ (s : ℝ) := by positivity
        have hmul : (2 : ℝ) ^ (s : ℝ) *
            ((T₁.filter fun x => clauseEval D x = false).card : ℝ) ≤
            (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) := by
          calc
            (2 : ℝ) ^ (s : ℝ) * ((T₁.filter fun x => clauseEval D x = false).card : ℝ)
                ≤ (2 : ℝ) ^ (s : ℝ) * (isoSatCNF ϕres).card :=
                  mul_le_mul_of_nonneg_left hcast h2s_pos.le
            _ ≤ (2 : ℝ) ^ (s : ℝ) *
                  (2 * (2 : ℝ) ^ (((n - k : Nat) : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2))) :=
                  mul_le_mul_of_nonneg_left hrec h2s_pos.le
            _ = 2 * ((2 : ℝ) ^ (s : ℝ) *
                  (2 : ℝ) ^ (((n - (s + 2) : Nat) : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2))) := by
                  ring
            _ = (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) := by
                  rw [hstep]; ring
        exact (le_div_iff₀ h2s_pos).mpr (by linarith)
      have hT₁_real : (T₁.card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) := by
        have hnat : T₁.card ≤ ∑ C ∈ wideClauses,
            (T₁.filter fun x => clauseEval (truncClause k C) x = false).card :=
          (Finset.card_le_card hT₁_cover).trans Finset.card_biUnion_le
        have hsumR : (T₁.card : ℝ) ≤ ∑ C ∈ wideClauses,
            ((T₁.filter fun x => clauseEval (truncClause k C) x = false).card : ℝ) := by
          exact_mod_cast hnat
        calc
          (T₁.card : ℝ) ≤ ∑ C ∈ wideClauses,
                ((T₁.filter fun x => clauseEval (truncClause k C) x = false).card : ℝ) := hsumR
          _ ≤ ∑ _C ∈ wideClauses,
                ((2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) / (2 : ℝ) ^ (s : ℝ)) :=
              Finset.sum_le_sum fun C hC => hT₁_branch C hC
          _ = (wideClauses.card : ℝ) *
                ((2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) / (2 : ℝ) ^ (s : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 : ℝ) ^ (s : ℝ) *
                ((2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) / (2 : ℝ) ^ (s : ℝ)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hw_le : wideClauses.card ≤ 2 ^ s :=
                (Finset.card_filter_le _ _).trans hϕ'_card
              have hwR : (wideClauses.card : ℝ) ≤ ((2 ^ s : Nat) : ℝ) := by exact_mod_cast hw_le
              simpa [← Real.rpow_natCast] using hwR
          _ = (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) := by
              have h2s0 : (2 : ℝ) ^ (s : ℝ) ≠ 0 := by positivity
              field_simp [h2s0]
      have hsplitR : ((isoSatCNF ϕ').card : ℝ) ≤ (T₀.card : ℝ) + (T₁.card : ℝ) := by
        exact_mod_cast hsplit
      linarith

end WidthReducedCoding

/-! ## Section 3: `Parity_n` Depth-3 Formula Bounds (`Corollary 23`, `Theorem 24`, `[Hir17-E2]`) -/

section ParityDepth3FormulaBounds

/-- Flipping coordinate `i : Fin n` negates `parityBool n x`. -/
theorem parityBool_update_not {n : Nat} (x : Cube n) (i : Fin n) :
    parityBool n (Function.update x i (!(x i))) = !(parityBool n x) := by
  have h1 : ∀ (xs : List (Fin n)) (b : Bool), i ∉ xs →
      xs.foldl (fun acc j => xor acc (Function.update x i (!(x i)) j)) b =
        xs.foldl (fun acc j => xor acc (x j)) b := by
    intro xs
    induction xs with
    | nil => intro b _; rfl
    | cons a as ih =>
        intro b hnot
        have hai : a ≠ i := fun h => hnot (h ▸ List.mem_cons_self)
        have hmem : i ∉ as := fun h => hnot (List.mem_cons_of_mem _ h)
        simp only [List.foldl_cons, Function.update_of_ne hai]
        exact ih _ hmem
  have h2 : ∀ (xs : List (Fin n)) (b : Bool), xs.Nodup → i ∈ xs →
      xs.foldl (fun acc j => xor acc (Function.update x i (!(x i)) j)) b =
        !(xs.foldl (fun acc j => xor acc (x j)) b) := by
    intro xs
    induction xs with
    | nil => intro _ _ h; nomatch h
    | cons a as ih =>
        intro b hnd hmem
        rw [List.nodup_cons] at hnd
        rw [List.mem_cons] at hmem
        simp only [List.foldl_cons]
        rcases hmem with rfl | hmem
        · have hflip : xor b (!(x i)) = !(xor b (x i)) := by cases b <;> cases x i <;> rfl
          have heq := h1 as (xor b (!(x i))) hnd.1
          have hfold_not : ∀ (ys : List (Fin n)) (c : Bool),
              ys.foldl (fun acc j => xor acc (x j)) (!c) =
                !(ys.foldl (fun acc j => xor acc (x j)) c) := by
            intro ys
            induction ys with
            | nil => intro c; rfl
            | cons y ys' ihy =>
                intro c
                simp only [List.foldl_cons]
                rw [show xor (!c) (x y) = !(xor c (x y)) by cases c <;> cases x y <;> rfl]
                exact ihy (xor c (x y))
          rw [Function.update_self, heq, hflip, hfold_not]
        · have hai : a ≠ i := fun h => hnd.1 (h ▸ hmem)
          rw [Function.update_of_ne hai]
          exact ih _ hnd.2 hmem
  rw [← parityFn_eq_parityBool, ← parityFn_eq_parityBool]
  exact h2 (List.finRange n) false (List.nodup_finRange n) (List.mem_finRange i)

/-- Every satisfying assignment of a one-sided CNF for `Parity_n` is isolated. -/
theorem card_satCNF_le_isoSat_of_parity_oneSided {n : Nat} {F : CNF n}
    (h1 : IsOneSidedCNF (parityBool n) F) :
    (Finset.univ.filter fun x : Cube n => cnfEval F x = true).card ≤ (isoSatCNF F).card := by
  refine Finset.card_le_card fun x hx => ?_
  have hFx : cnfEval F x = true := (Finset.mem_filter.mp hx).2
  refine mem_isoSatCNF.mpr ⟨hFx, fun i => ?_⟩
  rw [← Bool.not_eq_true]
  intro hfl
  have hpx := h1 x hFx
  have hpfl := h1 _ hfl
  rw [parityBool_update_not, hpx] at hpfl
  cases hpfl

/-- Sum over `Ψ.toFinset` is at most `d3Size Ψ`. -/
private theorem sum_toFinset_le_d3Size {n : Nat} (Ψ : Depth3Formula n) :
    ∑ F ∈ Ψ.toFinset, F.card ≤ d3Size Ψ := by
  induction Ψ with
  | nil => simp [d3Size]
  | cons F Fs ih =>
      classical
      dsimp only [d3Size] at ih ⊢
      simp only [List.toFinset_cons, List.map_cons, List.sum_cons]
      by_cases hmem : F ∈ Fs.toFinset
      · rw [Finset.insert_eq_of_mem hmem]
        exact ih.trans (Nat.le_add_left _ _)
      · rw [Finset.sum_insert hmem]
        exact Nat.add_le_add_left ih _

/-- Number of odd-parity assignments in `Cube n` (`n ≥ 1`) equals `2^(n - 1)`. -/
private theorem card_parityBool_true {n : Nat} (hn : 1 ≤ n) :
    (Finset.univ.filter fun x : Cube n => parityBool n x = true).card = 2 ^ (n - 1) := by
  let i0 : Fin n := ⟨0, hn⟩
  let A := Finset.univ.filter fun x : Cube n => parityBool n x = true
  let B := Finset.univ.filter fun x : Cube n => parityBool n x = false
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := (Finset.mem_filter.mp hxA).2
    have h2 := (Finset.mem_filter.mp hxB).2
    rw [h1] at h2; cases h2
  have hunion : A ∪ B = Finset.univ := by
    ext x
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    cases parityBool n x <;> simp
  have heq : A.card = B.card := by
    refine Finset.card_bij (fun x _ => Function.update x i0 (!(x i0))) ?_ ?_ ?_
    · intro x hx
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [parityBool_update_not, (Finset.mem_filter.mp hx).2]; rfl
    · intro x₁ _ x₂ _ h
      funext j
      by_cases hj : j = i0
      · subst hj
        have h0 := congrFun h i0
        simp only [Function.update_self] at h0
        cases h1 : x₁ i0 <;> cases h2 : x₂ i0 <;> simp_all
      · have hj' := congrFun h j
        simpa [Function.update_of_ne hj] using hj'
    · intro y hy
      refine ⟨Function.update y i0 (!(y i0)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [parityBool_update_not, (Finset.mem_filter.mp hy).2]; rfl
      · funext j
        by_cases hj : j = i0
        · subst hj; cases y i0 <;> simp
        · simp [Function.update_of_ne hj]
  have htot : A.card + B.card = 2 ^ n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  have h2pow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  rw [heq, h2pow] at htot
  change A.card = 2 ^ (n - 1)
  omega

/-- Subset-clause falsified iff `S ∩ {i | x i = true} = A`. -/
def subsetClause {n : Nat} (S A : Finset (Fin n)) : Clause n :=
  S.image fun i => ⟨i, !(decide (i ∈ A))⟩

/-- `subsetClause S A` holds on `x` iff `S.filter (fun i => x i = true) ≠ A`. -/
theorem clauseEval_subsetClause_iff {n : Nat} {S A : Finset (Fin n)} (hAS : A ⊆ S) (x : Cube n) :
    clauseEval (subsetClause S A) x = true ↔ S.filter (fun i => x i = true) ≠ A := by
  rw [clauseEval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hxl⟩ hEq
    rcases Finset.mem_image.mp hl with ⟨i, hiS, rfl⟩
    dsimp only at hxl
    by_cases hiA : i ∈ A
    · have hiF : i ∈ S.filter (fun j => x j = true) := hEq ▸ hiA
      have hxi : x i = true := (Finset.mem_filter.mp hiF).2
      simp [hiA, hxi] at hxl
    · have hiNotF : i ∉ S.filter (fun j => x j = true) := fun h => hiA (hEq ▸ h)
      have hxi : x i = false := by
        cases h : x i
        · rfl
        · exfalso; exact hiNotF (Finset.mem_filter.mpr ⟨hiS, h⟩)
      simp [hiA, hxi] at hxl
  · intro hne
    have hex : ∃ i ∈ S, decide (x i = true) ≠ decide (i ∈ A) := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hiS, hxi⟩
        have := hall i hiS
        simpa [hxi] using this.symm
      · intro hiA
        have hiS := hAS hiA
        refine ⟨hiS, ?_⟩
        have := hall i hiS
        simpa [hiA] using this
    obtain ⟨i, hiS, hdiff⟩ := hex
    refine ⟨⟨i, !(decide (i ∈ A))⟩, Finset.mem_image_of_mem _ hiS, ?_⟩
    cases hx : x i <;> cases ha : decide (i ∈ A) <;> simp_all

/-- Exact parity CNF on variable block `S : Finset (Fin n)` targeting `target : Bool`. -/
def partialParityCNF {n : Nat} (S : Finset (Fin n)) (target : Bool) : CNF n :=
  (S.powerset.filter fun A => decide (A.card % 2 = 1) = !target).image (subsetClause S)

/-- `partialParityCNF S target` accepts `x` iff `(S.filter (x · = true)).card` has parity
`target`. -/
theorem cnfEval_partialParityCNF_iff {n : Nat} (S : Finset (Fin n)) (target : Bool) (x : Cube n) :
    cnfEval (partialParityCNF S target) x = true ↔
      decide ((S.filter fun i => x i = true).card % 2 = 1) = target := by
  rw [cnfEval_eq_true_iff]
  constructor
  · intro h
    by_contra hne
    let A := S.filter fun i => x i = true
    have hAS : A ⊆ S := Finset.filter_subset _ _
    have hpar : decide (A.card % 2 = 1) = !target := by
      change decide (A.card % 2 = 1) ≠ target at hne
      cases hp : decide (A.card % 2 = 1) <;> cases ht : target <;> simp_all
    have hmem : subsetClause S A ∈ partialParityCNF S target :=
      Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hAS, hpar⟩)
    obtain ⟨l, hl, hxl⟩ := h _ hmem
    exact (clauseEval_subsetClause_iff hAS x).mp ((clauseEval_eq_true_iff _ _).mpr ⟨l, hl, hxl⟩) rfl
  · intro hpar C hC
    rcases Finset.mem_image.mp hC with ⟨A, hA, rfl⟩
    obtain ⟨hApow, hApar⟩ := Finset.mem_filter.mp hA
    have hAS := Finset.mem_powerset.mp hApow
    have hne : S.filter (fun i => x i = true) ≠ A := fun heq => by
      rw [heq, hApar] at hpar
      cases target <;> simp at hpar
    exact (clauseEval_eq_true_iff _ _).mp ((clauseEval_subsetClause_iff hAS x).mpr hne)

/-- If `S.Nonempty`, exactly half of `S.powerset` (`2^(S.card - 1)`) has parity `!target`,
so `(partialParityCNF S target).card ≤ 2^(S.card - 1)`. -/
theorem card_partialParityCNF_le {n : Nat} {S : Finset (Fin n)} (hSne : S.Nonempty)
    (target : Bool) : (partialParityCNF S target).card ≤ 2 ^ (S.card - 1) := by
  obtain ⟨i0, hi0⟩ := hSne
  let E := S.powerset.filter fun A => decide (A.card % 2 = 1) = !target
  let O := S.powerset.filter fun A => decide (A.card % 2 = 1) = target
  let tog : Finset (Fin n) → Finset (Fin n) := fun A =>
    if i0 ∈ A then A.erase i0 else insert i0 A
  have htog_mem : ∀ A ∈ S.powerset, tog A ∈ S.powerset := by
    intro A hA
    have hAS := Finset.mem_powerset.mp hA
    refine Finset.mem_powerset.mpr ?_
    dsimp only [tog]
    split_ifs
    · exact (Finset.erase_subset _ _).trans hAS
    · exact Finset.insert_subset_iff.mpr ⟨hi0, hAS⟩
  have htog_par : ∀ A, decide ((tog A).card % 2 = 1) = !(decide (A.card % 2 = 1)) := by
    intro A
    dsimp only [tog]
    split_ifs with hi
    · have h1 : (A.erase i0).card + 1 = A.card := Finset.card_erase_add_one hi
      have h2 : A.card = (A.erase i0).card + 1 := h1.symm
      rw [h2]
      rcases Nat.mod_two_eq_zero_or_one (A.erase i0).card with hm | hm <;>
        simp [Nat.add_mod, hm]
    · rw [Finset.card_insert_of_notMem hi]
      rcases Nat.mod_two_eq_zero_or_one A.card with hm | hm <;> simp [Nat.add_mod, hm]
  have htog_inv : ∀ A, tog (tog A) = A := by
    intro A
    dsimp only [tog]
    by_cases hi : i0 ∈ A
    · simp only [hi, ↓reduceIte, Finset.notMem_erase, Finset.insert_erase hi]
    · simp only [hi, ↓reduceIte, Finset.mem_insert_self, Finset.erase_insert hi]
  have hEO : E.card = O.card := by
    refine Finset.card_bij (fun A _ => tog A) ?_ ?_ ?_
    · intro A hA
      obtain ⟨hAp, hApar⟩ := Finset.mem_filter.mp hA
      refine Finset.mem_filter.mpr ⟨htog_mem A hAp, ?_⟩
      rw [htog_par, hApar]; cases target <;> rfl
    · intro A₁ _ A₂ _ h
      have := congrArg tog h
      simpa [htog_inv] using this
    · intro B hB
      obtain ⟨hBp, hBpar⟩ := Finset.mem_filter.mp hB
      refine ⟨tog B, Finset.mem_filter.mpr ⟨htog_mem B hBp, ?_⟩, htog_inv B⟩
      rw [htog_par, hBpar]
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_left]
    intro A hAE hAO
    have h1 := (Finset.mem_filter.mp hAE).2
    have h2 := (Finset.mem_filter.mp hAO).2
    rw [h1] at h2; cases target <;> cases h2
  have hunion : E ∪ O = S.powerset := by
    ext A
    simp only [E, O, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      cases hp : decide (A.card % 2 = 1) <;> cases ht : target <;> simp_all
  have htot : E.card + O.card = 2 ^ S.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_powerset]
  have h2pow : 2 ^ S.card = 2 * 2 ^ (S.card - 1) := by
    have hpos : 1 ≤ S.card := Finset.card_pos.mpr ⟨i0, hi0⟩
    conv_lhs => rw [show S.card = (S.card - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hE_eq : E.card = 2 ^ (S.card - 1) := by
    rw [hEO, h2pow] at htot
    omega
  exact Finset.card_image_le.trans_eq hE_eq

/-- Partition block `j : Fin m` of width `≤ b`: `{i : Fin n | j * b ≤ i < (j + 1) * b}`. -/
def parityBlock {n : Nat} (b m : Nat) (j : Fin m) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => j.val * b ≤ i.val ∧ i.val < (j.val + 1) * b

/-- Block `parityBlock b m j` is nonempty and has size `≤ b` whenever `1 ≤ b` and
`m = (n + b - 1) / b` with `1 ≤ n`. -/
theorem parityBlock_bounds {n b : Nat} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (j : Fin ((n + b - 1) / b)) :
    (parityBlock (n := n) b ((n + b - 1) / b) j).Nonempty ∧
    (parityBlock (n := n) b ((n + b - 1) / b) j).card ≤ b := by
  let m := (n + b - 1) / b
  have hm_ge : n ≤ m * b := by
    dsimp only [m]
    have hdiv := Nat.lt_mul_div_succ (n + b - 1) hb
    rw [Nat.mul_comm] at hdiv
    rw [Nat.add_mul, Nat.one_mul] at hdiv
    omega
  have hj_mul : j.val * b < n := by
    have hjm : j.val + 1 ≤ m := j.isLt
    have hm_sub : (m - 1) * b < n := by
      by_cases hm0 : m = 0
      · exfalso; have := j.isLt; omega
      · have hm_le : m * b ≤ n + b - 1 := by
          dsimp only [m]; rw [Nat.mul_comm]; exact Nat.mul_div_le (n + b - 1) b
        have hstep : (m - 1) * b + b = m * b := by
          rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
        rw [← hstep] at hm_le
        omega
    calc
      j.val * b ≤ (m - 1) * b := Nat.mul_le_mul_right b (by omega)
      _ < n := hm_sub
  refine ⟨⟨⟨j.val * b, hj_mul⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, ?_⟩⟩, ?_⟩
  · nlinarith [Nat.zero_le j.val]
  · let f : Fin n → Fin b := fun i =>
      if h : i.val - j.val * b < b then ⟨i.val - j.val * b, h⟩ else ⟨0, hb⟩
    have hfin : (parityBlock (n := n) b m j).card ≤ (Finset.univ : Finset (Fin b)).card := by
      refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
      intro i₁ hi₁ i₂ hi₂ heq
      obtain ⟨h1a, h1b⟩ := (Finset.mem_filter.mp hi₁).2
      obtain ⟨h2a, h2b⟩ := (Finset.mem_filter.mp hi₂).2
      have hb2 : (j.val + 1) * b = j.val * b + b := by rw [Nat.add_mul, Nat.one_mul]
      have hd1 : i₁.val - j.val * b < b := by omega
      have hd2 : i₂.val - j.val * b < b := by omega
      dsimp only [f] at heq
      simp only [hd1, ↓reduceDIte, hd2, Fin.ext_iff] at heq
      exact Fin.ext (by omega)
    exact hfin.trans (by simp)

/-- Every coordinate `i : Fin n` belongs to a unique `parityBlock b m j` when `m = (n + b - 1) / b`. -/
theorem mem_parityBlock_iff {n b : Nat} (hb : 1 ≤ b) (j : Fin ((n + b - 1) / b)) (i : Fin n) :
    i ∈ parityBlock b ((n + b - 1) / b) j ↔ i.val / b = j.val := by
  simp only [parityBlock, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact Nat.div_eq_of_lt_le h1 h2
  · intro heq
    rw [← heq]
    have hm1 := Nat.div_mul_le_self i.val b
    have hm2 := Nat.lt_mul_div_succ i.val hb
    rw [Nat.mul_comm] at hm2
    exact ⟨by linarith [Nat.mul_comm (i.val / b) b], by linarith [Nat.add_mul (i.val / b) 1 b]⟩

/-- Every `i : Fin n` has `i.val / b < (n + b - 1) / b` when `1 ≤ b`. -/
theorem div_lt_ceil_blocks {n b : Nat} (hb : 1 ≤ b) (i : Fin n) :
    i.val / b < (n + b - 1) / b := by
  have hi : i.val ≤ n - 1 := Nat.lt_iff_add_one_le.mp i.isLt |> fun h => by omega
  have h1 : i.val / b * b ≤ n - 1 := (Nat.div_mul_le_self i.val b).trans hi
  by_contra hge
  have hle : (n + b - 1) / b ≤ i.val / b := Nat.not_lt.mp hge
  have h2 := Nat.lt_mul_div_succ (n + b - 1) hb
  rw [Nat.mul_comm] at h2
  have h3 : (n + b - 1) / b * b + b ≤ i.val / b * b + b :=
    Nat.add_le_add_right (Nat.mul_le_mul_right b hle) b
  rw [Nat.add_mul, Nat.one_mul] at h2
  omega

/-- Parity of `T := Finset.univ.filter (x · = true)` equals XOR of block parities over `Fin m`. -/
theorem parityBool_eq_block_parity {n b : Nat} (_hn : 1 ≤ n) (hb : 1 ≤ b) (x : Cube n) :
    parityBool n x =
      parityBool ((n + b - 1) / b) fun j : Fin ((n + b - 1) / b) =>
        decide (((parityBlock b ((n + b - 1) / b) j).filter fun i => x i = true).card % 2 = 1) := by
  let m := (n + b - 1) / b
  let T := Finset.univ.filter fun i : Fin n => x i = true
  have hsum_card : T.card =
      ∑ j : Fin m, ((parityBlock b m j).filter fun i => x i = true).card := by
    have hbi : T = Finset.univ.biUnion fun j : Fin m =>
        (parityBlock b m j).filter fun i => x i = true := by
      ext i
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hx
        exact ⟨⟨i.val / b, div_lt_ceil_blocks hb i⟩, (mem_parityBlock_iff hb _ i).mpr rfl, hx⟩
      · rintro ⟨_, _, hx⟩
        exact hx
    rw [hbi, Finset.card_biUnion]
    intro j₁ _ j₂ _ hne
    refine Finset.disjoint_left.mpr fun i hi₁ hi₂ => ?_
    have h1 := (mem_parityBlock_iff hb j₁ i).mp (Finset.mem_filter.mp hi₁).1
    have h2 := (mem_parityBlock_iff hb j₂ i).mp (Finset.mem_filter.mp hi₂).1
    exact hne (Fin.ext (h1.symm.trans h2))
  have hmod_gen : ∀ (S : Finset (Fin m)) (c : Fin m → Nat),
      decide ((∑ j ∈ S, c j) % 2 = 1) =
        decide ((S.filter fun j => decide (c j % 2 = 1) = true).card % 2 = 1) := by
    intro S c
    induction S using Finset.induction_on with
    | empty => simp
    | @insert j S hj ih =>
        rw [Finset.sum_insert hj, Finset.filter_insert]
        by_cases hc : c j % 2 = 1
        · simp only [decide_eq_true hc, ↓reduceIte, Finset.card_insert_of_notMem
            (fun h => hj (Finset.mem_filter.mp h).1)]
          have hadd : (c j + ∑ k ∈ S, c k) % 2 = (1 + (∑ k ∈ S, c k) % 2) % 2 := by
            rw [Nat.add_mod, hc]
          have hcard : (1 + (S.filter fun k => decide (c k % 2 = 1) = true).card) % 2 =
              ((S.filter fun k => decide (c k % 2 = 1) = true).card + 1) % 2 := by omega
          rcases Nat.mod_two_eq_zero_or_one (∑ k ∈ S, c k) with hm | hm <;>
            rcases Nat.mod_two_eq_zero_or_one
              (S.filter fun k => decide (c k % 2 = 1) = true).card with hm2 | hm2 <;>
            simp_all [Nat.add_mod]
        · have h0 : c j % 2 = 0 := by omega
          simp only [decide_eq_false (by omega : c j % 2 ≠ 1), Bool.false_eq_true, ↓reduceIte]
          have hadd : (c j + ∑ k ∈ S, c k) % 2 = (∑ k ∈ S, c k) % 2 := by
            rw [Nat.add_mod, h0, Nat.zero_add, Nat.mod_mod]
          rw [hadd, ih]
  dsimp only [parityBool, hammingWeight]
  change decide (T.card % 2 = 1) = _
  rw [hsum_card, hmod_gen Finset.univ
    (fun j => ((parityBlock b m j).filter fun i => x i = true).card)]
  rfl

/-- Block-partitioned CNF for `Parity_n` with block size `b` and block-parity pattern `c`. -/
def blockParityCNF {n : Nat} (b m : Nat) (c : Fin m → Bool) : CNF n :=
  Finset.univ.biUnion fun j : Fin m => partialParityCNF (parityBlock b m j) (c j)

/-- Exact evaluation of `blockParityCNF`: `x` satisfies all block parities `c`. -/
theorem cnfEval_blockParityCNF_iff {n : Nat} (b m : Nat) (c : Fin m → Bool) (x : Cube n) :
    cnfEval (blockParityCNF b m c) x = true ↔
      ∀ j : Fin m,
        decide (((parityBlock b m j).filter fun i => x i = true).card % 2 = 1) = c j := by
  rw [cnfEval_eq_true_iff]
  constructor
  · intro h j
    rw [← cnfEval_partialParityCNF_iff, cnfEval_eq_true_iff]
    intro C hC
    exact h C (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hC⟩)
  · intro hall C hC
    rcases Finset.mem_biUnion.mp hC with ⟨j, _, hCj⟩
    exact (cnfEval_eq_true_iff _ _).mp
      ((cnfEval_partialParityCNF_iff _ _ x).mpr (hall j)) C hCj

/-- Clause count bound on `blockParityCNF b m c` for `m = (n + b - 1) / b`. -/
theorem card_blockParityCNF_le {n b : Nat} (hn : 1 ≤ n) (hb : 1 ≤ b)
    (c : Fin ((n + b - 1) / b) → Bool) :
    (blockParityCNF (n := n) b ((n + b - 1) / b) c).card ≤ ((n + b - 1) / b) * 2 ^ (b - 1) := by
  let m := (n + b - 1) / b
  calc
    (blockParityCNF b m c).card ≤
        ∑ j : Fin m, (partialParityCNF (parityBlock b m j) (c j)).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _j : Fin m, 2 ^ (b - 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        obtain ⟨hSne, hSle⟩ := parityBlock_bounds hn hb j
        exact (card_partialParityCNF_le hSne (c j)).trans
          (Nat.pow_le_pow_right (by decide) (by omega))
    _ = m * 2 ^ (b - 1) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- Explicit block-partitioned `Depth3Formula n` computing `parityBool n` (`[Hir17-E2]`). -/
noncomputable def parityBlockFormula (n b : Nat) : Depth3Formula n := by
  classical
  let m := (n + b - 1) / b
  exact ((Finset.univ.filter fun c : Fin m → Bool => parityBool m c = true).toList).map
    (blockParityCNF b m)

/-- `parityBlockFormula n b` computes `parityBool n` exactly whenever `1 ≤ n` and `1 ≤ b`. -/
theorem d3Eval_parityBlockFormula {n b : Nat} (hn : 1 ≤ n) (hb : 1 ≤ b) (x : Cube n) :
    d3Eval (parityBlockFormula n b) x = parityBool n x := by
  let m := (n + b - 1) / b
  let c_x : Fin m → Bool := fun j =>
    decide (((parityBlock b m j).filter fun i => x i = true).card % 2 = 1)
  have hp_eq : parityBool n x = parityBool m c_x := parityBool_eq_block_parity hn hb x
  rw [hp_eq]
  cases hpc : parityBool m c_x
  · rw [← Bool.not_eq_true]
    intro h
    rcases List.any_eq_true.mp h with ⟨F, hF, hFx⟩
    dsimp only [parityBlockFormula] at hF
    rcases List.mem_map.mp hF with ⟨c, hc, rfl⟩
    have hpc' : parityBool m c = true :=
      (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2
    have hcx : c_x = c := funext ((cnfEval_blockParityCNF_iff b m c x).mp hFx)
    rw [← hcx, hpc] at hpc'
    cases hpc'
  · refine List.any_eq_true.mpr ⟨blockParityCNF b m c_x, ?_, ?_⟩
    · dsimp only [parityBlockFormula]
      refine List.mem_map.mpr ⟨c_x, Finset.mem_toList.mpr ?_, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩
    · exact (cnfEval_blockParityCNF_iff b m c_x x).mpr fun _ => rfl

/-- Branch count, per-branch clause bound, and total size of `parityBlockFormula n b`. -/
theorem parityBlockFormula_bounds {n b : Nat} (hn : 1 ≤ n) (hb : 1 ≤ b) :
    let m := (n + b - 1) / b
    (parityBlockFormula n b).length = 2 ^ (m - 1) ∧
    (∀ F ∈ parityBlockFormula n b, F.card ≤ m * 2 ^ (b - 1)) ∧
    d3Size (parityBlockFormula n b) ≤ m * 2 ^ (b + m - 2) := by
  classical
  let m := (n + b - 1) / b
  have hm1 : 1 ≤ m := Nat.div_pos (by omega) hb
  have hlen : (parityBlockFormula n b).length = 2 ^ (m - 1) := by
    dsimp only [parityBlockFormula]
    rw [List.length_map, Finset.length_toList, card_parityBool_true hm1]
  have hbranch : ∀ F ∈ parityBlockFormula n b, F.card ≤ m * 2 ^ (b - 1) := by
    intro F hF
    dsimp only [parityBlockFormula] at hF
    rcases List.mem_map.mp hF with ⟨c, _, rfl⟩
    exact card_blockParityCNF_le hn hb c
  have hsum : d3Size (parityBlockFormula n b) ≤
      (parityBlockFormula n b).length * (m * 2 ^ (b - 1)) := by
    dsimp only [d3Size]
    have hle : ∀ x ∈ (parityBlockFormula n b).map Finset.card, x ≤ m * 2 ^ (b - 1) := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨F, hF, rfl⟩
      exact hbranch F hF
    have := List.sum_le_length_nsmul ((parityBlockFormula n b).map Finset.card) (m * 2 ^ (b - 1)) hle
    simpa [List.length_map, smul_eq_mul] using this
  have htot : d3Size (parityBlockFormula n b) ≤ m * 2 ^ (b + m - 2) := by
    refine hsum.trans ?_
    rw [hlen]
    have hexp : 2 ^ (m - 1) * (m * 2 ^ (b - 1)) = m * 2 ^ (b + m - 2) := by
      rw [mul_left_comm, ← Nat.pow_add]
      congr 2; omega
    exact le_of_eq hexp
  exact ⟨hlen, hbranch, htot⟩

/-- **`Hir17` Corollary 23 (Bounded-Width vs. Top-Fan-In Trade-Off for `Parity_n`):**
For every `n ≥ 1` and `k ≥ 1`:
1. Any `Depth3Formula n` computing `parityBool n` whose every CNF branch has `≤ 2 ^ (k - 1)`
   clauses requires top fan-in `Ψ.length ≥ 2 ^ (n / (k + 1) - 2)`.
2. Conversely, for any `1 ≤ k' ≤ n`, choosing block count `≤ k'` yields a `Depth3Formula n`
   computing `parityBool n` with `2 ^ (m - 1) ≤ 2 ^ (k' - 1)` branches, each having at most
   `m * 2 ^ (⌈n / k'⌉ - 1) ≤ k' * 2 ^ (⌈n / k'⌉ - 1)` clauses (`m = ⌈n / ⌈n / k'⌉⌉ ≤ k'`). -/
theorem hir17_corollary_23_width_bounded_parity_bounds {n : Nat} (hn : 1 ≤ n) :
    (∀ (k : Nat), 1 ≤ k → ∀ Ψ : Depth3Formula n,
      (∀ x, d3Eval Ψ x = parityBool n x) → (∀ F ∈ Ψ, F.card ≤ 2 ^ (k - 1)) →
      (2 : ℝ) ^ ((n : ℝ) / ((k : ℝ) + 1) - 2) ≤ (Ψ.length : ℝ)) ∧
    (∀ (k' : Nat), 1 ≤ k' → k' ≤ n →
      let b := (n + k' - 1) / k'
      let m := (n + b - 1) / b
      ∃ Ψ : Depth3Formula n, (∀ x, d3Eval Ψ x = parityBool n x) ∧
        m ≤ k' ∧ Ψ.length = 2 ^ (m - 1) ∧
        (∀ F ∈ Ψ, F.card ≤ k' * 2 ^ (b - 1))) := by
  constructor
  · intro k hk Ψ hΨev hΨw
    have hcover : (Finset.univ.filter fun x : Cube n => parityBool n x = true) ⊆
        Ψ.toFinset.biUnion fun F => Finset.univ.filter fun x : Cube n => cnfEval F x = true := by
      intro x hx
      have hpx := (Finset.mem_filter.mp hx).2
      rw [← hΨev x] at hpx
      rcases List.any_eq_true.mp hpx with ⟨F, hF, hFx⟩
      exact Finset.mem_biUnion.mpr ⟨F, List.mem_toFinset.mpr hF,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFx⟩⟩
    have hbound : (2 : ℝ) ^ ((n : ℝ) - 1) ≤
        (Ψ.length : ℝ) * (2 * (2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / ((k : ℝ) + 1))) := by
      have hnat : 2 ^ (n - 1) ≤ ∑ F ∈ Ψ.toFinset, (isoSatCNF F).card := by
        rw [← card_parityBool_true hn]
        refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
        refine Finset.sum_le_sum fun F hF => card_satCNF_le_isoSat_of_parity_oneSided fun x hx => ?_
        rw [← hΨev x]
        exact List.any_eq_true.mpr ⟨F, List.mem_toFinset.mp hF, hx⟩
      have hreal : (2 : ℝ) ^ ((n : ℝ) - 1) ≤ ∑ F ∈ Ψ.toFinset, ((isoSatCNF F).card : ℝ) := by
        have hcast : ((2 ^ (n - 1) : Nat) : ℝ) ≤
            ∑ F ∈ Ψ.toFinset, ((isoSatCNF F).card : ℝ) := by exact_mod_cast hnat
        rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (n - 1),
          Nat.cast_sub hn, Nat.cast_one] at hcast
      have hterm : ∀ F ∈ Ψ.toFinset, ((isoSatCNF F).card : ℝ) ≤
          2 * (2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / ((k : ℝ) + 1)) := by
        intro F hF
        have hFmem := List.mem_toFinset.mp hF
        have h22 := hir17_theorem_22_width_reduced_coding n (k - 1) F (hΨw F hFmem)
        have hsk : ((k - 1 : Nat) : ℝ) + 1 = (k : ℝ) := by rw [Nat.cast_sub hk]; push_cast; ring
        have hsk2 : ((k - 1 : Nat) : ℝ) + 2 = (k : ℝ) + 1 := by
          rw [Nat.cast_sub hk]; push_cast; ring
        rwa [hsk, hsk2] at h22
      calc
        (2 : ℝ) ^ ((n : ℝ) - 1) ≤ ∑ F ∈ Ψ.toFinset, ((isoSatCNF F).card : ℝ) := hreal
        _ ≤ ∑ _F ∈ Ψ.toFinset, (2 * (2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / ((k : ℝ) + 1))) :=
            Finset.sum_le_sum hterm
        _ = (Ψ.toFinset.card : ℝ) * (2 * (2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / ((k : ℝ) + 1))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (Ψ.length : ℝ) * (2 * (2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / ((k : ℝ) + 1))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast List.toFinset_card_le Ψ
    have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hsplit : (2 : ℝ) ^ ((n : ℝ) - 1) =
        (2 : ℝ) ^ ((n : ℝ) / ((k : ℝ) + 1) - 2) *
          (2 * (2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / ((k : ℝ) + 1))) := by
      have hexp : (n : ℝ) / ((k : ℝ) + 1) - 2 +
          (1 + (n : ℝ) * (k : ℝ) / ((k : ℝ) + 1)) = (n : ℝ) - 1 := by
        field_simp [hk0]; ring
      rw [show (2 : ℝ) * (2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / ((k : ℝ) + 1)) =
            (2 : ℝ) ^ (1 + (n : ℝ) * (k : ℝ) / ((k : ℝ) + 1)) by
          rw [Real.rpow_add (by norm_num), Real.rpow_one],
        ← Real.rpow_add (by norm_num), hexp]
    rw [hsplit] at hbound
    have hpos : (0 : ℝ) < 2 * (2 : ℝ) ^ ((n : ℝ) * (k : ℝ) / ((k : ℝ) + 1)) := by positivity
    exact (mul_le_mul_iff_left₀ hpos).mp hbound
  · intro k' hk' hk'n
    let b := (n + k' - 1) / k'
    let m := (n + b - 1) / b
    have hb1 : 1 ≤ b := Nat.div_pos (by omega) hk'
    have hbk' : n ≤ b * k' := by
      dsimp only [b]
      have hdiv := Nat.lt_mul_div_succ (n + k' - 1) hk'
      rw [Nat.mul_comm, Nat.add_mul, Nat.one_mul] at hdiv
      omega
    have hm_le : m ≤ k' := by
      dsimp only [m]
      refine Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul ?_)
      have hmul : n + b - 1 < (k' + 1) * b := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm k' b]
        omega
      rwa [Nat.mul_comm] at hmul
    refine ⟨parityBlockFormula n b, d3Eval_parityBlockFormula hn hb1, hm_le, ?_⟩
    obtain ⟨hlen, hbr, _⟩ := parityBlockFormula_bounds hn hb1
    refine ⟨hlen, fun F hF => (hbr F hF).trans (Nat.mul_le_mul_right _ hm_le)⟩

/-- Sharp AM-GM bound cleanly proved via `nlinarith`. -/
private theorem two_sqrt_le_add_div (n : Nat) (a : ℝ) (ha : 0 < a) :
    2 * Real.sqrt n ≤ a + (n : ℝ) / a := by
  have hsq : 0 ≤ (a - Real.sqrt n) ^ 2 := sq_nonneg _
  have hr2 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hmul : 2 * Real.sqrt n * a ≤ a * a + (n : ℝ) := by nlinarith [hsq, hr2]
  have hmul2 : 2 * Real.sqrt n * a ≤ (a + (n : ℝ) / a) * a := by
    rw [add_mul, div_mul_cancel₀ _ ha.ne']
    exact hmul
  exact le_of_mul_le_mul_right hmul2 ha

/-- Non-square `b = Nat.sqrt n`, `m = (n + b - 1) / b` satisfies `m ≤ b + 2` and
`b + m ≤ 2 * √n + 1` (`[Hir17-E2]`). -/
theorem nonsquare_block_bounds {n : Nat} (hn : 1 ≤ n) :
    let b := Nat.sqrt n
    let m := (n + b - 1) / b
    1 ≤ b ∧ 1 ≤ m ∧ m ≤ b + 2 ∧ (b : ℝ) + (m : ℝ) ≤ 2 * Real.sqrt n + 1 := by
  let b := Nat.sqrt n
  let m := (n + b - 1) / b
  have hb1 : 1 ≤ b := Nat.sqrt_pos.mpr hn
  have hm1 : 1 ≤ m := Nat.div_pos (by omega) hb1
  have hn_lt : n < (b + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hn_ge : b ^ 2 ≤ n := Nat.sqrt_le' n
  have hn_ub : n ≤ b * b + 2 * b := by rw [sq] at hn_lt; nlinarith
  have hm_le2 : m ≤ b + 2 := by
    dsimp only [m]
    have hlt : n + b - 1 < b * (b + 3) := by
      have : n + b - 1 ≤ b * b + 3 * b - 1 := by omega
      have h1 : 1 ≤ b * (b + 3) := by nlinarith
      have h2 : b * (b + 3) = b * b + 3 * b := by ring
      omega
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
  have hreal : (b : ℝ) + (m : ℝ) ≤ 2 * Real.sqrt n + 1 := by
    by_cases hmid : n ≤ b * (b + 1)
    · have hmid' : n ≤ b * b + b := by nlinarith [hmid]
      have hm_le1 : m ≤ b + 1 := by
        dsimp only [m]
        have hlt : n + b - 1 < b * (b + 2) := by
          have : n + b - 1 ≤ b * b + 2 * b - 1 := by omega
          have h1 : 1 ≤ b * (b + 2) := by nlinarith
          have h2 : b * (b + 2) = b * b + 2 * b := by ring
          omega
        exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
      have hbR : (b : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        exact_mod_cast hn_ge
      have hmR : (m : ℝ) ≤ (b : ℝ) + 1 := by exact_mod_cast hm_le1
      linarith
    · have hgt : b * (b + 1) < n := Nat.lt_of_not_ge hmid
      have h4 : (2 * (b : ℝ) + 1) ^ 2 < 4 * (n : ℝ) := by
        have hnat : (2 * b + 1) ^ 2 < 4 * n := by nlinarith
        exact_mod_cast hnat
      have hr : 2 * (b : ℝ) + 1 < 2 * Real.sqrt n := by
        have hsq : (2 * (b : ℝ) + 1) ^ 2 < (2 * Real.sqrt n) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith
        nlinarith [Real.sqrt_nonneg (n : ℝ), (Nat.cast_nonneg b : (0 : ℝ) ≤ b)]
      have hmR : (m : ℝ) ≤ (b : ℝ) + 2 := by exact_mod_cast hm_le2
      linarith
  exact ⟨hb1, hm1, hm_le2, hreal⟩

/-- **`Hir17` Theorem 24 (Tight Depth-3 Formula Bounds for `Parity_n`, `[Hir17-E2]`):**
For every `n ≥ 1`:
1. Lower bound: `2 ^ (2 * √n - 5) ≤ L_3(Parity_n)` and in integer form without negative shift
   `2 ^ (2 * ⌊√n⌋) ≤ 32 * L_3(Parity_n)`.
2. Upper bound (non-square block partition `b = ⌊√n⌋`, `m = ⌈n/b⌉`):
   `L_3(Parity_n) ≤ m * 2 ^ (b + m - 2)` and `(L_3(Parity_n) : ℝ) ≤ (√n + 2) * 2 ^ (2 * √n - 1)`. -/
theorem hir17_theorem_24_parity_l3_bounds {n : Nat} (hn : 1 ≤ n) :
    (2 : ℝ) ^ (2 * Real.sqrt n - 5) ≤ (L3 (parityBool n) : ℝ) ∧
    2 ^ (2 * Nat.sqrt n) ≤ 32 * L3 (parityBool n) ∧
    (let b := Nat.sqrt n; let m := (n + b - 1) / b
      L3 (parityBool n) ≤ m * 2 ^ (b + m - 2) ∧
      (L3 (parityBool n) : ℝ) ≤ (Real.sqrt n + 2) * (2 : ℝ) ^ (2 * Real.sqrt n - 1)) := by
  have hnc : IsNonConst (parityBool n) := by
    refine ⟨⟨fun _ => false, by simp [parityBool, hammingWeight]⟩,
      ⟨fun i => decide (i.val = 0), ?_⟩⟩
    have hhw : hammingWeight (fun i : Fin n => decide (i.val = 0)) = 1 := by
      dsimp only [hammingWeight]
      have hfilt : Finset.univ.filter (fun i : Fin n => decide (i.val = 0) = true) =
          {⟨0, hn⟩} := by
        ext i; simp [Fin.ext_iff]
      rw [hfilt, Finset.card_singleton]
    simp [parityBool, hhw]
  obtain ⟨Ψ₀, hΨ₀ev⟩ := exists_depth3_computing (parityBool n)
  have hneS : { k : Nat | ∃ Ψ : Depth3Formula n,
      (∀ _F ∈ Ψ, True) ∧ (∀ x, d3Eval Ψ x = parityBool n x) ∧ d3Size Ψ ≤ k }.Nonempty :=
    ⟨d3Size Ψ₀, Ψ₀, fun _ _ => trivial, hΨ₀ev, le_rfl⟩
  obtain ⟨Ψ, _, hΨev, hΨsz⟩ := Nat.sInf_mem hneS
  change d3Size Ψ ≤ L3 (parityBool n) at hΨsz
  -- Lower bound via per-CNF AM-GM!
  have hF_bound : ∀ F ∈ Ψ.toFinset, ((isoSatCNF F).card : ℝ) ≤
      16 * (F.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n) := by
    intro F hF
    have hFmem := List.mem_toFinset.mp hF
    have hF1 : IsOneSidedCNF (parityBool n) F := fun x hx => by
      rw [← hΨev x]
      exact List.any_eq_true.mpr ⟨F, hFmem, hx⟩
    have hFpos : 1 ≤ F.card := oneSidedCNF_nonempty_of_exists_false hnc.1 hF1
    let s := Nat.clog 2 F.card
    have hFs_le : F.card ≤ 2 ^ s := Nat.le_pow_clog (by decide) F.card
    have h2s_le : 2 ^ s ≤ 2 * F.card := by
      by_cases h1 : F.card = 1
      · have hs0 : s = 0 := by simp [s, h1]
        rw [hs0, h1]; decide
      · have hgt : 1 < F.card := by omega
        have hs1 : 1 ≤ s := by
          by_contra h0
          have hs0 : s = 0 := by omega
          have h2 : F.card ≤ 1 := by simpa [hs0] using hFs_le
          omega
        have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hgt
        change 2 ^ (s - 1) < F.card at hlt
        calc
          2 ^ s = 2 * 2 ^ (s - 1) := by
            conv_lhs => rw [show s = (s - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          _ ≤ 2 * F.card := Nat.mul_le_mul_left 2 hlt.le
    have h22 := hir17_theorem_22_width_reduced_coding n s F hFs_le
    have h1_ratio : (1 : ℝ) ≤ 2 * (F.card : ℝ) / (2 : ℝ) ^ (s : ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      have : ((2 ^ s : Nat) : ℝ) ≤ ((2 * F.card : Nat) : ℝ) := by exact_mod_cast h2s_le
      simpa [← Real.rpow_natCast] using this
    have hamgm := two_sqrt_le_add_div n ((s : ℝ) + 2) (by positivity)
    have hexp : (n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2) - (s : ℝ) ≤
        (n : ℝ) - 2 * Real.sqrt n + 2 := by
      have hdiv : (n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2) =
          (n : ℝ) - (n : ℝ) / ((s : ℝ) + 2) := by
        have hs0 : (s : ℝ) + 2 ≠ 0 := by positivity
        field_simp [hs0]; ring
      linarith
    calc
      ((isoSatCNF F).card : ℝ)
          ≤ (2 * (F.card : ℝ) / (2 : ℝ) ^ (s : ℝ)) *
              (2 * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2))) := by
            calc
              ((isoSatCNF F).card : ℝ) ≤ 1 * ((isoSatCNF F).card : ℝ) := by rw [one_mul]
              _ ≤ (2 * (F.card : ℝ) / (2 : ℝ) ^ (s : ℝ)) *
                    (2 * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2))) :=
                  mul_le_mul h1_ratio h22 (by positivity) (by positivity)
      _ = 4 * (F.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2) - (s : ℝ)) := by
            rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num)]
            ring
      _ ≤ 4 * (F.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n + 2) := by
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp) (by positivity)
      _ = 16 * (F.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n) := by
            rw [Real.rpow_add (by norm_num), show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num]
            ring
  have hcover : (Finset.univ.filter fun x : Cube n => parityBool n x = true) ⊆
      Ψ.toFinset.biUnion fun F => Finset.univ.filter fun x : Cube n => cnfEval F x = true := by
    intro x hx
    have hpx := (Finset.mem_filter.mp hx).2
    rw [← hΨev x] at hpx
    rcases List.any_eq_true.mp hpx with ⟨F, hF, hFx⟩
    exact Finset.mem_biUnion.mpr ⟨F, List.mem_toFinset.mpr hF,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hFx⟩⟩
  have hsum_sat : (2 : ℝ) ^ ((n : ℝ) - 1) ≤
      16 * (d3Size Ψ : ℝ) * (2 : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n) := by
    have hnat : 2 ^ (n - 1) ≤ ∑ F ∈ Ψ.toFinset, (isoSatCNF F).card := by
      rw [← card_parityBool_true hn]
      refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun F hF => card_satCNF_le_isoSat_of_parity_oneSided fun x hx => ?_
      rw [← hΨev x]
      exact List.any_eq_true.mpr ⟨F, List.mem_toFinset.mp hF, hx⟩
    have hreal : (2 : ℝ) ^ ((n : ℝ) - 1) ≤ ∑ F ∈ Ψ.toFinset, ((isoSatCNF F).card : ℝ) := by
      have hcast : ((2 ^ (n - 1) : Nat) : ℝ) ≤
          ∑ F ∈ Ψ.toFinset, ((isoSatCNF F).card : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (n - 1),
        Nat.cast_sub hn, Nat.cast_one] at hcast
    have hsum_sz : ∑ F ∈ Ψ.toFinset, (F.card : ℝ) ≤ (d3Size Ψ : ℝ) := by
      exact_mod_cast sum_toFinset_le_d3Size Ψ
    calc
      (2 : ℝ) ^ ((n : ℝ) - 1) ≤ ∑ F ∈ Ψ.toFinset, ((isoSatCNF F).card : ℝ) := hreal
      _ ≤ ∑ F ∈ Ψ.toFinset, (16 * (F.card : ℝ) * (2 : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n)) :=
          Finset.sum_le_sum hF_bound
      _ = 16 * (∑ F ∈ Ψ.toFinset, (F.card : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ ≤ 16 * (d3Size Ψ : ℝ) * (2 : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n) := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsum_sz (by norm_num)) (by positivity)
  have hlb_real : (2 : ℝ) ^ (2 * Real.sqrt n - 5) ≤ (L3 (parityBool n) : ℝ) := by
    have hsplit : (2 : ℝ) ^ ((n : ℝ) - 1) =
        16 * (2 : ℝ) ^ (2 * Real.sqrt n - 5) * (2 : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n) := by
      have h16 : (16 : ℝ) = (2 : ℝ) ^ (4 : ℝ) := by norm_num
      rw [h16, mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1; ring
    rw [hsplit] at hsum_sat
    have hpos : (0 : ℝ) < 16 * (2 : ℝ) ^ ((n : ℝ) - 2 * Real.sqrt n) := by positivity
    have hΨ_lb : (2 : ℝ) ^ (2 * Real.sqrt n - 5) ≤ (d3Size Ψ : ℝ) := by nlinarith
    exact hΨ_lb.trans (by exact_mod_cast hΨsz)
  have hlb_nat : 2 ^ (2 * Nat.sqrt n) ≤ 32 * L3 (parityBool n) := by
    have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast Nat.sqrt_le' n
    have hexp : (2 * (Nat.sqrt n : ℝ) - 5) ≤ 2 * Real.sqrt n - 5 := by linarith
    have hpow : (2 : ℝ) ^ (2 * (Nat.sqrt n : ℝ) - 5) ≤ (L3 (parityBool n) : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hlb_real
    have hmul : (2 : ℝ) ^ (2 * (Nat.sqrt n : ℝ)) ≤ 32 * (L3 (parityBool n) : ℝ) := by
      have h32 : (2 : ℝ) ^ (5 : ℝ) = 32 := by norm_num
      calc
        (2 : ℝ) ^ (2 * (Nat.sqrt n : ℝ)) =
            32 * (2 : ℝ) ^ (2 * (Nat.sqrt n : ℝ) - 5) := by
          rw [← h32, ← Real.rpow_add (by norm_num)]; congr 1; ring
        _ ≤ 32 * (L3 (parityBool n) : ℝ) := mul_le_mul_of_nonneg_left hpow (by norm_num)
    have hnat_cast : ((2 ^ (2 * Nat.sqrt n) : Nat) : ℝ) ≤
        ((32 * L3 (parityBool n) : Nat) : ℝ) := by
      simpa [← Real.rpow_natCast] using hmul
    exact_mod_cast hnat_cast
  -- Upper bound (`[Hir17-E2]`): non-square block partition!
  obtain ⟨hb1, hm1, hm_le2, hbm_real⟩ := nonsquare_block_bounds hn
  let b := Nat.sqrt n
  let m := (n + b - 1) / b
  obtain ⟨_, _, hsz_block⟩ := parityBlockFormula_bounds (n := n) (b := b) hn hb1
  have hub_nat : L3 (parityBool n) ≤ m * 2 ^ (b + m - 2) :=
    (L3_le_d3Size (d3Eval_parityBlockFormula hn hb1)).trans hsz_block
  have hub_real : (L3 (parityBool n) : ℝ) ≤
      (Real.sqrt n + 2) * (2 : ℝ) ^ (2 * Real.sqrt n - 1) := by
    have hcast : (L3 (parityBool n) : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ ((b + m - 2 : Nat) : ℝ) := by
      have h' : (L3 (parityBool n) : ℝ) ≤ ((m * 2 ^ (b + m - 2) : Nat) : ℝ) := by
        exact_mod_cast hub_nat
      simpa [← Real.rpow_natCast] using h'
    have hb_le_sqrt : (b : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast Nat.sqrt_le' n
    have hm_le_real : (m : ℝ) ≤ Real.sqrt n + 2 := by
      have hm2 : (m : ℝ) ≤ (b : ℝ) + 2 := by exact_mod_cast hm_le2
      linarith
    have hexp : ((b + m - 2 : Nat) : ℝ) ≤ 2 * Real.sqrt n - 1 := by
      have hge2 : 2 ≤ b + m := by dsimp only [b, m] at *; omega
      rw [Nat.cast_sub hge2, Nat.cast_add, Nat.cast_ofNat]
      linarith
    calc
      (L3 (parityBool n) : ℝ) ≤ (m : ℝ) * (2 : ℝ) ^ ((b + m - 2 : Nat) : ℝ) := hcast
      _ ≤ (Real.sqrt n + 2) * (2 : ℝ) ^ (2 * Real.sqrt n - 1) :=
          mul_le_mul hm_le_real (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp)
            (by positivity) (by positivity)
  exact ⟨hlb_real, hlb_nat, hub_nat, hub_real⟩

end ParityDepth3FormulaBounds

/-! ## Section 4: Depth-3 Circuits vs. Formulas `Ω(s² / log s)` Separation & `FGT22` Contrast -/

section Depth3CircuitVsFormula

/-- Shared-clause depth-3 circuit (`Σ₃`) over `Cube n`: a pool of shared `clauses` and a list
of AND-branches indexing into `clauses`. Size is `clauses.length + branches.length`. -/
structure Depth3Circuit (n : Nat) where
  -- Shared bottom OR-clauses.
  clauses : List (Clause n)
  -- Middle AND-branches indexing shared clauses.
  branches : List (List (Fin clauses.length))

/-- Boolean evaluation of a shared-clause `Depth3Circuit n` on `x : Cube n`. -/
noncomputable def Depth3Circuit.eval {n : Nat} (C : Depth3Circuit n) (x : Cube n) : Bool :=
  C.branches.any fun br => br.all fun idx => clauseEval (C.clauses.get idx) x

/-- Total gate+clause size `|C| = clauses.length + branches.length` of `Depth3Circuit n`. -/
def Depth3Circuit.size {n : Nat} (C : Depth3Circuit n) : Nat :=
  C.clauses.length + C.branches.length

/-- Extract the `CNF n` represented by a single AND-branch `br` of `C`. -/
noncomputable def Depth3Circuit.branchCNF {n : Nat} (C : Depth3Circuit n)
    (br : List (Fin C.clauses.length)) : CNF n :=
  (br.map fun idx => C.clauses.get idx).toFinset

/-- Branch cardinality is bounded by `C.clauses.length`. -/
theorem Depth3Circuit.branchCNF_card_le {n : Nat} (C : Depth3Circuit n)
    (br : List (Fin C.clauses.length)) :
    (C.branchCNF br).card ≤ C.clauses.length := by
  dsimp only [Depth3Circuit.branchCNF]
  let S : Finset (Fin C.clauses.length) := br.toFinset
  have hsub : (br.map fun idx => C.clauses.get idx).toFinset ⊆
      S.image (fun idx => C.clauses.get idx) := by
    intro cl hcl
    rcases List.mem_map.mp (List.mem_toFinset.mp hcl) with ⟨idx, hidx, rfl⟩
    exact Finset.mem_image_of_mem _ (List.mem_toFinset.mpr hidx)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by
    exact (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)))

/-- `C.eval x = true` iff some branch `br ∈ C.branches` satisfies `cnfEval (C.branchCNF br) x = true`. -/
theorem Depth3Circuit.eval_eq_true_iff {n : Nat} (C : Depth3Circuit n) (x : Cube n) :
    C.eval x = true ↔ ∃ br ∈ C.branches, cnfEval (C.branchCNF br) x = true := by
  dsimp only [Depth3Circuit.eval]
  rw [List.any_eq_true]
  constructor
  · rintro ⟨br, hbr, hball⟩
    refine ⟨br, hbr, (cnfEval_eq_true_iff _ _).mpr fun cl hcl => ?_⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hcl) with ⟨idx, hidx, rfl⟩
    exact (clauseEval_eq_true_iff _ _).mp (List.all_eq_true.mp hball idx hidx)
  · rintro ⟨br, hbr, hev⟩
    refine ⟨br, hbr, List.all_eq_true.mpr fun idx hidx => ?_⟩
    have hcl : C.clauses.get idx ∈ C.branchCNF br :=
      List.mem_toFinset.mpr (List.mem_map.mpr ⟨idx, hidx, rfl⟩)
    exact (clauseEval_eq_true_iff _ _).mpr ((cnfEval_eq_true_iff _ _).mp hev _ hcl)

/-- Depth-3 circuit lower bound for `Parity_n` (`n ≥ 1`):
`2 ^ (√n - 3) ≤ C.size` and `2 ^ ⌊√n⌋ ≤ 8 * C.size`. -/
theorem depth3Circuit_parity_lb {n : Nat} (hn : 1 ≤ n) (C : Depth3Circuit n)
    (hComp : ∀ x, C.eval x = parityBool n x) :
    (2 : ℝ) ^ (Real.sqrt n - 3) ≤ (C.size : ℝ) ∧ 2 ^ Nat.sqrt n ≤ 8 * C.size := by
  have h1 : 1 ≤ C.size := by
    have hev : C.eval (fun i => decide (i.val = 0)) = true := by
      rw [hComp]
      have hhw : hammingWeight (fun i : Fin n => decide (i.val = 0)) = 1 := by
        dsimp only [hammingWeight]
        have hfilt : Finset.univ.filter (fun i : Fin n => decide (i.val = 0) = true) =
            {⟨0, hn⟩} := by
          ext i; simp [Fin.ext_iff]
        rw [hfilt, Finset.card_singleton]
      simp [parityBool, hhw]
    obtain ⟨br, hbr, _⟩ := (C.eval_eq_true_iff _).mp hev
    have hbpos : 1 ≤ C.branches.length := List.length_pos_of_mem hbr
    dsimp only [Depth3Circuit.size]
    omega
  let s := Nat.clog 2 C.size
  have hCs_le : C.size ≤ 2 ^ s := Nat.le_pow_clog (by decide) C.size
  have h2s_le : 2 ^ s ≤ 2 * C.size := by
    by_cases hC1 : C.size = 1
    · have hs0 : s = 0 := by simp [s, hC1]
      rw [hs0, hC1]; decide
    · have hgt : 1 < C.size := by omega
      have hs1 : 1 ≤ s := by
        by_contra h0
        have hs0 : s = 0 := by omega
        have h2 : C.size ≤ 1 := by simpa [hs0] using hCs_le
        omega
      have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by decide) hgt
      calc
        2 ^ s = 2 * 2 ^ (s - 1) := by
          conv_lhs => rw [show s = (s - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        _ ≤ 2 * C.size := Nat.mul_le_mul_left 2 hlt.le
  have hbr_sat : ∀ br ∈ C.branches, ((isoSatCNF (C.branchCNF br)).card : ℝ) ≤
      2 * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) := by
    intro br _
    have hcl_le : (C.branchCNF br).card ≤ 2 ^ s :=
      (C.branchCNF_card_le br).trans (le_trans (by dsimp only [Depth3Circuit.size]; omega) hCs_le)
    exact hir17_theorem_22_width_reduced_coding n s (C.branchCNF br) hcl_le
  have hcover : (Finset.univ.filter fun x : Cube n => parityBool n x = true) ⊆
      C.branches.toFinset.biUnion fun br =>
        Finset.univ.filter fun x : Cube n => cnfEval (C.branchCNF br) x = true := by
    intro x hx
    have hpx := (Finset.mem_filter.mp hx).2
    rw [← hComp x] at hpx
    obtain ⟨br, hbr, hbx⟩ := (C.eval_eq_true_iff x).mp hpx
    exact Finset.mem_biUnion.mpr ⟨br, List.mem_toFinset.mpr hbr,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbx⟩⟩
  have htot : (2 : ℝ) ^ ((n : ℝ) - 1) ≤
      (C.size : ℝ) * (2 * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2))) := by
    have hnat : 2 ^ (n - 1) ≤ ∑ br ∈ C.branches.toFinset, (isoSatCNF (C.branchCNF br)).card := by
      rw [← card_parityBool_true hn]
      refine (Finset.card_le_card hcover).trans (Finset.card_biUnion_le.trans ?_)
      refine Finset.sum_le_sum fun br hbr =>
        card_satCNF_le_isoSat_of_parity_oneSided fun x hx => ?_
      rw [← hComp x]
      exact (C.eval_eq_true_iff x).mpr ⟨br, List.mem_toFinset.mp hbr, hx⟩
    have hreal : (2 : ℝ) ^ ((n : ℝ) - 1) ≤
        ∑ br ∈ C.branches.toFinset, ((isoSatCNF (C.branchCNF br)).card : ℝ) := by
      have hcast : ((2 ^ (n - 1) : Nat) : ℝ) ≤
          ∑ br ∈ C.branches.toFinset, ((isoSatCNF (C.branchCNF br)).card : ℝ) := by
        exact_mod_cast hnat
      rwa [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (n - 1),
        Nat.cast_sub hn, Nat.cast_one] at hcast
    have hbr_sz : (C.branches.toFinset.card : ℝ) ≤ (C.size : ℝ) := by
      exact_mod_cast (List.toFinset_card_le C.branches).trans
        (by dsimp only [Depth3Circuit.size]; omega)
    calc
      (2 : ℝ) ^ ((n : ℝ) - 1) ≤
            ∑ br ∈ C.branches.toFinset, ((isoSatCNF (C.branchCNF br)).card : ℝ) := hreal
      _ ≤ ∑ _br ∈ C.branches.toFinset,
            (2 * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2))) :=
          Finset.sum_le_sum fun br hbr => hbr_sat br (List.mem_toFinset.mp hbr)
      _ = (C.branches.toFinset.card : ℝ) *
            (2 * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (C.size : ℝ) * (2 * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2))) :=
          mul_le_mul_of_nonneg_right hbr_sz (by positivity)
  have h2sR : (2 : ℝ) ^ (s : ℝ) ≤ 2 * (C.size : ℝ) := by
    have : ((2 ^ s : Nat) : ℝ) ≤ ((2 * C.size : Nat) : ℝ) := by exact_mod_cast h2s_le
    simpa [← Real.rpow_natCast] using this
  have hmult : (2 : ℝ) ^ ((s : ℝ) + (n : ℝ) - 1) ≤
      (2 * (C.size : ℝ)) * ((C.size : ℝ) * (2 * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)))) := by
    have hsplit : (2 : ℝ) ^ ((s : ℝ) + ((n : ℝ) - 1)) =
        (2 : ℝ) ^ (s : ℝ) * (2 : ℝ) ^ ((n : ℝ) - 1) := Real.rpow_add (by norm_num) _ _
    rw [show (s : ℝ) + (n : ℝ) - 1 = (s : ℝ) + ((n : ℝ) - 1) by ring, hsplit]
    exact mul_le_mul h2sR htot (by positivity) (by positivity)
  have hamgm := two_sqrt_le_add_div n ((s : ℝ) + 2) (by positivity)
  have hsq_lb : (2 : ℝ) ^ (2 * Real.sqrt n - 5) ≤ (C.size : ℝ) ^ 2 := by
    have hs0 : (s : ℝ) + 2 ≠ 0 := by positivity
    have hexp : 2 * Real.sqrt n - 3 ≤ (s : ℝ) + (n : ℝ) - 1 - (n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2) := by
      have hdiv : (n : ℝ) - (n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2) =
          (n : ℝ) / ((s : ℝ) + 2) := by
        field_simp [hs0]; ring
      linarith
    have hstep : 4 * (C.size : ℝ) ^ 2 * (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) ≥
        (2 : ℝ) ^ ((s : ℝ) + (n : ℝ) - 1) := by linarith
    have hdiv : (2 : ℝ) ^ ((s : ℝ) + (n : ℝ) - 1 - (n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) ≤
        4 * (C.size : ℝ) ^ 2 := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num)]
      have hpos : (0 : ℝ) < (2 : ℝ) ^ ((n : ℝ) * ((s : ℝ) + 1) / ((s : ℝ) + 2)) := by positivity
      rw [mul_inv_le_iff₀ hpos]
      linarith
    have h2 : (2 : ℝ) ^ (2 * Real.sqrt n - 3) ≤ 4 * (C.size : ℝ) ^ 2 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hdiv
    have h4 : (2 : ℝ) ^ (2 * Real.sqrt n - 3) = 4 * (2 : ℝ) ^ (2 * Real.sqrt n - 5) := by
      have : (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
      rw [this, ← Real.rpow_add (by norm_num)]; congr 1; ring
    linarith
  have hreal_lb : (2 : ℝ) ^ (Real.sqrt n - 3) ≤ (C.size : ℝ) := by
    have hsq1 : ((2 : ℝ) ^ (Real.sqrt n - 3)) ^ 2 ≤ (C.size : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      have hexp : (Real.sqrt n - 3) * (2 : Nat) ≤ 2 * Real.sqrt n - 5 := by
        push_cast; linarith
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans hsq_lb
    nlinarith [sq_nonneg ((C.size : ℝ) - (2 : ℝ) ^ (Real.sqrt n - 3)),
      Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (Real.sqrt n - 3),
      (Nat.cast_nonneg C.size : (0 : ℝ) ≤ C.size)]
  have hnat_lb : 2 ^ Nat.sqrt n ≤ 8 * C.size := by
    have hsq : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
      rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      exact_mod_cast Nat.sqrt_le' n
    have h1 : (2 : ℝ) ^ ((Nat.sqrt n : ℝ) - 3) ≤ (C.size : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans hreal_lb
    have h2 : (2 : ℝ) ^ (Nat.sqrt n : ℝ) ≤ 8 * (C.size : ℝ) := by
      have h8 : (8 : ℝ) = (2 : ℝ) ^ (3 : ℝ) := by norm_num
      calc
        (2 : ℝ) ^ (Nat.sqrt n : ℝ) = 8 * (2 : ℝ) ^ ((Nat.sqrt n : ℝ) - 3) := by
          conv_rhs => rw [h8, ← Real.rpow_add (by norm_num)]
          congr 1; ring
        _ ≤ 8 * (C.size : ℝ) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    have hcast : ((2 ^ Nat.sqrt n : Nat) : ℝ) ≤ ((8 * C.size : Nat) : ℝ) := by
      simpa [← Real.rpow_natCast] using h2
    exact_mod_cast hcast
  exact ⟨hreal_lb, hnat_lb⟩

/-- Auxiliary arithmetic bound `r^2 + 3 * r ≤ 4 ^ r` for every `r : Nat`. -/
private theorem sq_add_three_mul_le_four_pow (r : Nat) : r * r + 3 * r ≤ 4 ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · decide
      · have hstep : (r + 1) * (r + 1) + 3 * (r + 1) ≤ 4 * (r * r + 3 * r) := by nlinarith
        calc
          (r + 1) * (r + 1) + 3 * (r + 1) ≤ 4 * (r * r + 3 * r) := hstep
          _ ≤ 4 * 4 ^ r := Nat.mul_le_mul_left 4 ih
          _ = 4 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

/-- Constructive balanced shared-clause depth-3 circuit for `Parity_n` (`n ≥ 16`) with block
width `k = b - ⌊(log₂ b)/2⌋`, sharing all `≤ 2^k` block-parity clauses across branches. -/
noncomputable def balancedParityCircuit (n : Nat) : Depth3Circuit n := by
  classical
  let b := Nat.sqrt n
  let r := Nat.log 2 b / 2
  let k := b - r
  let m := (n + k - 1) / k
  let pairs : List (Fin m × Bool) :=
    (List.finRange m).flatMap fun j => [(j, true), (j, false)]
  let clauses : List (Clause n) :=
    pairs.flatMap fun jb => (partialParityCNF (parityBlock k m jb.1) jb.2).toList
  -- Map each pair `(j, target)` to its sub-range of indices in `clauses`:
  -- Wait: simpler to construct branches via `clauses.findIdx?` / `List.finRange clauses.length`!
  let indexedFor (c : Fin m → Bool) : List (Fin clauses.length) :=
    (List.finRange clauses.length).filter fun idx =>
      ∃ j : Fin m, clauses.get idx ∈ partialParityCNF (parityBlock k m j) (c j)
  let branches : List (List (Fin clauses.length)) :=
    ((Finset.univ.filter fun c : Fin m → Bool => parityBool m c = true).toList).map indexedFor
  exact ⟨clauses, branches⟩

/-- Exact evaluation and `O(n^{1/4} 2^{√n})` size bound for `balancedParityCircuit n` (`n ≥ 16`). -/
theorem balancedParityCircuit_spec {n : Nat} (hn : 16 ≤ n) :
    (∀ x, (balancedParityCircuit n).eval x = parityBool n x) ∧
    ((balancedParityCircuit n).size : ℝ) ≤ 12 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ Real.sqrt n := by
  classical
  let b := Nat.sqrt n
  let r := Nat.log 2 b / 2
  let k := b - r
  let m := (n + k - 1) / k
  have hb4 : 4 ≤ b := Nat.le_sqrt.mpr hn
  have hpow2r : 4 ^ r ≤ b := by
    have h4 : 4 ^ r = 2 ^ (2 * r) := by
      rw [show (4 : Nat) = 2 ^ 2 by decide, ← Nat.pow_mul]
    rw [h4]
    exact (Nat.pow_le_pow_right (by decide) (by dsimp only [r]; omega)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hr_le_b : r ≤ b := by
    calc
      r ≤ r * r + 3 * r := by omega
      _ ≤ 4 ^ r := sq_add_three_mul_le_four_pow r
      _ ≤ b := hpow2r
  have hk1 : 1 ≤ k := by
    dsimp only [k]
    have : 2 * r ≤ b := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · omega
      · have h1 : 2 * r ≤ r * r + 3 * r := by nlinarith
        exact (h1.trans (sq_add_three_mul_le_four_pow r)).trans hpow2r
    omega
  have hn1 : 1 ≤ n := by omega
  have hm1 : 1 ≤ m := Nat.div_pos (by omega) hk1
  let pairs : List (Fin m × Bool) :=
    (List.finRange m).flatMap fun j => [(j, true), (j, false)]
  let clauses : List (Clause n) :=
    pairs.flatMap fun jb => (partialParityCNF (parityBlock k m jb.1) jb.2).toList
  have hmem_clauses : ∀ (j : Fin m) (tgt : Bool) (cl : Clause n),
      cl ∈ partialParityCNF (parityBlock k m j) tgt → cl ∈ clauses := by
    intro j tgt cl hcl
    dsimp only [clauses]
    refine List.mem_flatMap.mpr ⟨(j, tgt), ?_, Finset.mem_toList.mpr hcl⟩
    dsimp only [pairs]
    refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
    cases tgt <;> simp
  have heval_C : ∀ x, (balancedParityCircuit n).eval x = parityBool n x := by
    intro x
    let c_x : Fin m → Bool := fun j =>
      decide (((parityBlock k m j).filter fun i => x i = true).card % 2 = 1)
    have hp_eq : parityBool n x = parityBool m c_x := parityBool_eq_block_parity hn1 hk1 x
    rw [hp_eq]
    dsimp only [balancedParityCircuit]
    change ((((Finset.univ.filter fun c : Fin m → Bool => parityBool m c = true).toList).map
        fun c => (List.finRange clauses.length).filter fun idx =>
          ∃ j : Fin m, clauses.get idx ∈ partialParityCNF (parityBlock k m j) (c j)).any
        fun br => br.all fun idx => clauseEval (clauses.get idx) x) = parityBool m c_x
    cases hpc : parityBool m c_x
    · rw [← Bool.not_eq_true, List.any_eq_true]
      rintro ⟨br, hbr, hball⟩
      rcases List.mem_map.mp hbr with ⟨c, hc, rfl⟩
      have hpc' : parityBool m c = true :=
        (Finset.mem_filter.mp (Finset.mem_toList.mp hc)).2
      have hc_eq : c = c_x := by
        funext j
        apply Eq.symm
        dsimp only [c_x]
        rw [← cnfEval_partialParityCNF_iff (parityBlock k m j) (c j) x, cnfEval_eq_true_iff]
        intro cl hcl
        have hcl_mem : cl ∈ clauses := hmem_clauses j (c j) cl hcl
        obtain ⟨idx, hidx_eq⟩ := List.mem_iff_get.mp hcl_mem
        have hidx_filt : idx ∈ (List.finRange clauses.length).filter (fun i =>
            ∃ j' : Fin m, clauses.get i ∈ partialParityCNF (parityBlock k m j') (c j')) := by
          refine List.mem_filter.mpr ⟨List.mem_finRange idx, ?_⟩
          rw [decide_eq_true_eq]
          exact ⟨j, hidx_eq.symm ▸ hcl⟩
        have hcl_true := (clauseEval_eq_true_iff _ _).mp
          (List.all_eq_true.mp hball idx hidx_filt)
        change clauseHolds x (clauses.get idx) at hcl_true
        exact hidx_eq ▸ hcl_true
      rw [hc_eq, hpc] at hpc'
      cases hpc'
    · refine List.any_eq_true.mpr ⟨(List.finRange clauses.length).filter (fun idx =>
          ∃ j : Fin m, clauses.get idx ∈ partialParityCNF (parityBlock k m j) (c_x j)), ?_, ?_⟩
      · refine List.mem_map.mpr ⟨c_x, Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpc⟩), rfl⟩
      · refine List.all_eq_true.mpr fun idx hidx => ?_
        have hmem := (List.mem_filter.mp hidx).2
        rw [decide_eq_true_eq] at hmem
        obtain ⟨j, hj⟩ := hmem
        have hpar : cnfEval (partialParityCNF (parityBlock k m j) (c_x j)) x = true :=
          (cnfEval_partialParityCNF_iff (parityBlock k m j) (c_x j) x).mpr rfl
        exact (clauseEval_eq_true_iff _ _).mpr ((cnfEval_eq_true_iff _ _).mp hpar _ hj)
  -- Size bound!
  have hn_lt : n < (b + 1) ^ 2 := Nat.lt_succ_sqrt' n
  have hn_ub : n ≤ b * b + 2 * b := by rw [sq] at hn_lt; nlinarith
  have hm_ub : m ≤ b + r + 3 := by
    dsimp only [m]
    have h4r : r * r + 3 * r ≤ b := (sq_add_three_mul_le_four_pow r).trans hpow2r
    have hlt : n + k - 1 < k * (b + r + 4) := by
      have hnk1 : 1 ≤ n + k := by omega
      dsimp only [k] at hnk1 ⊢
      zify [hnk1, hr_le_b]
      nlinarith [hn_ub, h4r]
    exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul (by nlinarith))
  have hm_2b : m ≤ 2 * b := by
    refine hm_ub.trans ?_
    have hr3 : r + 3 ≤ b := by
      rcases Nat.eq_zero_or_pos r with hr0 | hrpos
      · omega
      · have h1 : r + 3 ≤ r * r + 3 * r := by nlinarith
        exact h1.trans ((sq_add_three_mul_le_four_pow r).trans hpow2r)
    omega
  have hb_lt_4r : b < 4 * 2 ^ (2 * r) := by
    have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
    have hexp : Nat.log 2 b + 1 ≤ 2 * r + 2 := by dsimp only [r]; omega
    calc
      b < 2 ^ (Nat.log 2 b + 1) := hlog
      _ ≤ 2 ^ (2 * r + 2) := Nat.pow_le_pow_right (by decide) hexp
      _ = 4 * 2 ^ (2 * r) := by
          rw [Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide, Nat.mul_comm]
  have hcl_len : clauses.length ≤ m * 2 ^ k := by
    have hpart_le : ∀ jb ∈ pairs,
        (partialParityCNF (parityBlock (n := n) k m jb.1) jb.2).toList.length ≤ 2 ^ (k - 1) := by
      intro ⟨j, tgt⟩ _
      rw [Finset.length_toList]
      obtain ⟨hSne, hSle⟩ := parityBlock_bounds hn1 hk1 j
      exact (card_partialParityCNF_le hSne tgt).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hflat_le : clauses.length ≤ pairs.length * 2 ^ (k - 1) := by
      suffices hgen : ∀ ps : List (Fin m × Bool),
          (∀ jb ∈ ps, (partialParityCNF (parityBlock (n := n) k m jb.1) jb.2).toList.length ≤
            2 ^ (k - 1)) →
          (ps.flatMap fun jb =>
            (partialParityCNF (parityBlock (n := n) k m jb.1) jb.2).toList).length ≤
            ps.length * 2 ^ (k - 1) from
        hgen pairs hpart_le
      intro ps hps
      induction ps with
      | nil => simp
      | cons p ps ih =>
          rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_one_mul]
          have h1 := hps p List.mem_cons_self
          have h2 := ih fun q hq => hps q (List.mem_cons_of_mem _ hq)
          omega
    have hpairs_len : pairs.length = 2 * m := by
      dsimp only [pairs]
      clear * -
      suffices ∀ xs : List (Fin m),
          (xs.flatMap fun j => [(j, true), (j, false)]).length = 2 * xs.length by
        simpa [List.length_finRange] using this (List.finRange m)
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih => simp [List.flatMap_cons, ih]; omega
    refine hflat_le.trans ?_
    rw [hpairs_len]
    have : 2 * m * 2 ^ (k - 1) = m * 2 ^ k := by
      conv_rhs => rw [show k = (k - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm (2 ^ (k - 1)) 2]
      ring
    exact le_of_eq this
  have hbr_len : ((balancedParityCircuit n).branches).length = 2 ^ (m - 1) := by
    dsimp only [balancedParityCircuit]
    rw [List.length_map, Finset.length_toList, card_parityBool_true hm1]
  have h2r_n14 : (2 : ℝ) ^ (r : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) := by
    have h4sq : (4 ^ r) ^ 2 ≤ n := (Nat.pow_le_pow_left hpow2r 2).trans (Nat.sqrt_le' n)
    have h4nR : ((2 : ℝ) ^ (r : ℝ)) ^ 4 ≤ (n : ℝ) := by
      have hcast : (((4 ^ r) ^ 2 : Nat) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h4sq
      have h4 : (((4 ^ r) ^ 2 : Nat) : ℝ) = ((2 : ℝ) ^ (r : ℝ)) ^ 4 := by
        rw [Nat.cast_pow, Nat.cast_pow, show ((4 : Nat) : ℝ) = (2 : ℝ) ^ (2 : Nat) by norm_num,
          ← pow_mul, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      exact h4 ▸ hcast
    have hpow := Real.rpow_le_rpow (by positivity) h4nR (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)] at hpow
    simpa using hpow
  have hb_sqrt : (2 : ℝ) ^ (b : ℝ) ≤ (2 : ℝ) ^ Real.sqrt n := by
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact_mod_cast Nat.sqrt_le' n
  have hcl_real : ((balancedParityCircuit n).clauses.length : ℝ) ≤
      8 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ Real.sqrt n := by
    have hcl_nat : (balancedParityCircuit n).clauses.length * 2 ^ r ≤
        8 * (2 ^ r) ^ 2 * 2 ^ b := by
      have h1 : clauses.length ≤ 2 * b * 2 ^ (b - r) :=
        hcl_len.trans (Nat.mul_le_mul_right _ hm_2b)
      have h2 : 2 * b * 2 ^ (b - r) * 2 ^ r = 2 * b * 2 ^ b := by
        rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hr_le_b]
      have h3 : 2 * b * 2 ^ b ≤ 8 * 2 ^ (2 * r) * 2 ^ b := by
        refine Nat.mul_le_mul_right _ ?_
        have := hb_lt_4r.le
        omega
      have h4 : 8 * 2 ^ (2 * r) * 2 ^ b = 8 * (2 ^ r) ^ 2 * 2 ^ b := by
        rw [Nat.mul_comm 2 r, Nat.pow_mul]
      change clauses.length * 2 ^ r ≤ _
      exact ((Nat.mul_le_mul_right (2 ^ r) h1).trans (h2 ▸ h3)).trans_eq h4
    have hclR : ((balancedParityCircuit n).clauses.length : ℝ) * (2 : ℝ) ^ (r : ℝ) ≤
        8 * ((2 : ℝ) ^ (r : ℝ)) ^ 2 * (2 : ℝ) ^ (b : ℝ) := by
      have hcast : (((balancedParityCircuit n).clauses.length * 2 ^ r : Nat) : ℝ) ≤
          ((8 * (2 ^ r) ^ 2 * 2 ^ b : Nat) : ℝ) := by exact_mod_cast hcl_nat
      simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast] using hcast
    have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ (r : ℝ) := by positivity
    have hdiv : ((balancedParityCircuit n).clauses.length : ℝ) ≤
        8 * (2 : ℝ) ^ (r : ℝ) * (2 : ℝ) ^ (b : ℝ) := by
      rw [← mul_le_mul_iff_right₀ h2r_pos]
      nlinarith [hclR]
    exact hdiv.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2r_n14 (by norm_num))
      hb_sqrt (by positivity) (by positivity))
  have hbr_real : ((balancedParityCircuit n).branches.length : ℝ) ≤
      4 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ Real.sqrt n := by
    have hbr_nat : ((balancedParityCircuit n).branches).length ≤ 4 * 2 ^ r * 2 ^ b := by
      rw [hbr_len]
      have hexp : m - 1 ≤ b + r + 2 := by omega
      calc
        2 ^ (m - 1) ≤ 2 ^ (b + r + 2) := Nat.pow_le_pow_right (by decide) hexp
        _ = 4 * 2 ^ r * 2 ^ b := by
            rw [Nat.pow_add, Nat.pow_add, show (2 : Nat) ^ 2 = 4 by decide]; ring
    have hbrR : ((balancedParityCircuit n).branches.length : ℝ) ≤
        4 * (2 : ℝ) ^ (r : ℝ) * (2 : ℝ) ^ (b : ℝ) := by
      have hcast : (((balancedParityCircuit n).branches.length : Nat) : ℝ) ≤
          ((4 * 2 ^ r * 2 ^ b : Nat) : ℝ) := by exact_mod_cast hbr_nat
      simpa [← Real.rpow_natCast] using hcast
    exact hbrR.trans (mul_le_mul (mul_le_mul_of_nonneg_left h2r_n14 (by norm_num))
      hb_sqrt (by positivity) (by positivity))
  refine ⟨heval_C, ?_⟩
  dsimp only [Depth3Circuit.size]
  push_cast
  linarith

/-- **Quadratic Depth-3 Circuit vs. Formula Separation (`Ω(s² / log s)`):**
For every `n ≥ 16`, the balanced `Depth3Circuit n` `C := balancedParityCircuit n` of size
`s := C.size` computes `parityBool n` and satisfies
`(s : ℝ) ^ 2 ≤ 18432 * Real.logb 2 (s : ℝ) * (L3 (parityBool n) : ℝ)`
(equivalently `L_3(Parity_n) ≥ Ω(s² / log s)`). -/
theorem hir17_depth3_circuit_vs_formula_separation {n : Nat} (hn : 16 ≤ n) :
    let C := balancedParityCircuit n
    (∀ x, C.eval x = parityBool n x) ∧
    (4 : ℝ) ≤ Real.sqrt n ∧
    (2 : ℝ) ≤ (C.size : ℝ) ∧
    ((C.size : ℝ) ^ 2 ≤
      18432 * Real.logb 2 (C.size : ℝ) * (L3 (parityBool n) : ℝ)) := by
  let C := balancedParityCircuit n
  obtain ⟨hCev, hCs_ub⟩ := balancedParityCircuit_spec hn
  obtain ⟨hCs_lb, _⟩ := depth3Circuit_parity_lb (by omega : 1 ≤ n) C hCev
  obtain ⟨hL3_lb, _, _⟩ := hir17_theorem_24_parity_l3_bounds (by omega : 1 ≤ n)
  have hsqrt4 : (4 : ℝ) ≤ Real.sqrt n := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    exact_mod_cast hn
  have hCs2 : (2 : ℝ) ≤ (C.size : ℝ) := by
    have h21 : (2 : ℝ) ^ (1 : ℝ) ≤ (2 : ℝ) ^ (Real.sqrt n - 3) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    rw [Real.rpow_one] at h21
    exact h21.trans hCs_lb
  have hlog_ge1 : 1 ≤ Real.logb 2 (C.size : ℝ) := by
    rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)), one_mul]
    exact Real.log_le_log (by norm_num) hCs2
  have hsqrt_le_log : Real.sqrt n ≤ 4 * Real.logb 2 (C.size : ℝ) := by
    have hlog_pow : Real.sqrt n - 3 ≤ Real.logb 2 (C.size : ℝ) := by
      have hrp : Real.logb 2 ((2 : ℝ) ^ (Real.sqrt n - 3)) = Real.sqrt n - 3 := by
        rw [Real.logb, Real.log_rpow (by norm_num), mul_div_cancel_right₀ _
          (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
      rw [← hrp]
      exact Real.logb_le_logb_of_le (by norm_num)
        (Real.rpow_pos_of_pos (by norm_num) _) hCs_lb
    linarith
  have hsq_bound : (C.size : ℝ) ^ 2 ≤ 144 * Real.sqrt n * (2 : ℝ) ^ (2 * Real.sqrt n) := by
    have hn14_sq : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt n := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (Nat.cast_nonneg _)]
      congr 1; norm_num
    have h2s_sq : ((2 : ℝ) ^ Real.sqrt n) ^ 2 = (2 : ℝ) ^ (2 * Real.sqrt n) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num)]
      congr 1; push_cast; ring
    calc
      (C.size : ℝ) ^ 2 ≤ (12 * (n : ℝ) ^ ((1 : ℝ) / 4) * (2 : ℝ) ^ Real.sqrt n) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hCs_ub 2
      _ = 144 * (((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2) * (((2 : ℝ) ^ Real.sqrt n) ^ 2) := by ring
      _ = 144 * Real.sqrt n * (2 : ℝ) ^ (2 * Real.sqrt n) := by rw [hn14_sq, h2s_sq]
  have h2sq_le_L3 : (2 : ℝ) ^ (2 * Real.sqrt n) ≤ 32 * (L3 (parityBool n) : ℝ) := by
    have h32 : (2 : ℝ) ^ (2 * Real.sqrt n) = 32 * (2 : ℝ) ^ (2 * Real.sqrt n - 5) := by
      have : (32 : ℝ) = (2 : ℝ) ^ (5 : ℝ) := by norm_num
      rw [this, ← Real.rpow_add (by norm_num)]; congr 1; ring
    rw [h32]
    exact mul_le_mul_of_nonneg_left hL3_lb (by norm_num)
  have hfinal : (C.size : ℝ) ^ 2 ≤
      18432 * Real.logb 2 (C.size : ℝ) * (L3 (parityBool n) : ℝ) := by
    calc
      (C.size : ℝ) ^ 2 ≤ 144 * Real.sqrt n * (2 : ℝ) ^ (2 * Real.sqrt n) := hsq_bound
      _ ≤ 144 * (4 * Real.logb 2 (C.size : ℝ)) * (32 * (L3 (parityBool n) : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsqrt_le_log (by norm_num))
            h2sq_le_L3 (by positivity) (by positivity)
      _ = 18432 * Real.logb 2 (C.size : ℝ) * (L3 (parityBool n) : ℝ) := by ring
  exact ⟨hCev, hsqrt4, hCs2, hfinal⟩

/-- Cross-paper `Depth-3 Parity` Synthesis (`Hir17` vs. `FGT22`): pairs `Hir17` unbounded-width
depth-3 formula (`2^{2√n - 5} ≤ L_3(Parity_n)`), balanced shared-clause depth-3 circuit
(`O(n^{1/4} 2^{√n})`, `Ω(s² / log s)` gap), and `FGT22` bounded-width `Σ₃^k`
(`2^{n/k} ≤ 2 · C.size` from `ppz_sigma3t_affineParity_lb`). -/
theorem hir17_vs_fgt22_depth3_contrast {n k : Nat} (hn : 16 ≤ n) (hk : 1 ≤ k)
    (C3 : Sigma3kCircuit n k) (hC3 : C3.Computes (affineParity n true)) :
    (2 : ℝ) ^ ((n : ℝ) / (k : ℝ)) ≤ 2 * (C3.size : ℝ) ∧
    (2 : ℝ) ^ (2 * Real.sqrt n - 5) ≤ (L3 (parityBool n) : ℝ) ∧
    ((balancedParityCircuit n).size : ℝ) ^ 2 ≤
      18432 * Real.logb 2 ((balancedParityCircuit n).size : ℝ) * (L3 (parityBool n) : ℝ) := by
  refine ⟨(ppz_sigma3t_affineParity_lb (by omega) hk true C3 hC3).2,
    (hir17_theorem_24_parity_l3_bounds (by omega)).1,
    (hir17_depth3_circuit_vs_formula_separation hn).2.2.2⟩

end Depth3CircuitVsFormula

end PNP.WidthReducedCodingAndParityFormulaLBTheorem
