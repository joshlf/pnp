/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PM23CutFreeSequentWidthAndDynSatCore
import PNP.BonacinaGalesiPHPAndGraphSpaceLB
import PNP.ResolutionWidthGameAndSAAtlas

/-!
# Disjunctive Products, Quadratic `W_R` vs `W_{LK⁻}` Gap, & All-Field `PCR` Monomial-Space Gap (Papamakarios §§7–8)

Formalizes Sections 7–8 of Theodoros Papamakarios, *"A Super-Polynomial Separation Between
Resolution and Cut-Free Sequent Calculus"* (*MFCS 2023*, LIPIcs Vol. 272, pp. 74:1–74:15,
`https://doi.org/10.4230/LIPIcs.MFCS.2023.74`):

1. **Disjunctive Products & Iterated Powers (`Section 1`):**
   - `disjProdCNF F G` (`F × G` over `Fin (n₁ + n₂)`) and `disjPowCNF F m` (`m`-fold disjoint power
     over `disjPowVars n₀ m` variables), with exact satisfiability, width, and length bounds.
   - **Lemma 7.1 (`[PM23-E3]`):** Additivity of `DynSatisfiable` (`pm23_lem7_1_dyn_sat_disjProd`) and
     exact `(k₁ + k₂) < W_{LK⁻}(F × G)` (`pm23_lem7_1_lk_width_disjProd`,
     `pm23_lem7_1_lk_width_disjPow`), plus `pm23_e3_disjProd_subadditivity_witness`.
   - **Lemma 7.2 (`[PM23-E4]`):** Disjoint-variable `DAGRes` simulation `pm23_lem7_2_dagRes_disjProd`
     (`width ≤ max (pf₁.width + cnfWidth G) pf₂.width`, `size ≤ G.length * pf₁.size + pf₂.size`) and
     iterated `pm23_lem7_2_dagRes_disjPow` (`width ≤ pf.width + (m - 1) * cnfWidth F`,
     `size ≤ m * F.length ^ (m - 1) * pf.size`).
2. **`W_R = O(n)` vs `W_{LK⁻} = Ω(n²)` Separation (`Theorem 7.1`, `Section 2`):**
   - `worst_case_dagRes_of_unsat`: constructive truth-tree `DAGRes` refutation (`width ≤ n`,
     `size ≤ 3 * 2 ^ n`).
   - `graphPHPCNF_validRowBlockSystem` & `graphPHPCNF_bsw_width_lb`: Ben-Sasson–Wigderson `Ω(n)`
     `DAGRes` width lower bound on `graphPHPCNF (explicitExpanderBipartiteGraph n)`.
   - `pm23_thm7_1_graphPHP_sep` & `pm23_thm7_1_absrw_sep`: quadratic gap on both `graphPHPCNF` `F₀^n`
     and literal `n²`-variable `f2LinearSystemCNF (explicitExpanderMat n) b` `F^n`.
3. **`k`-Extendibility (`Definition 8.1`), Product Closure (`Lemma 8.1`), & `Theorem 8.1` (`Section 3`):**
   - `AdmissibleFactor`, `KExtendible`, `pm23_lem8_1_kextendible_disjProd`, and direct Hall
     `2`-matching `PCR_F` monomial-space lower bound `pm23_thm8_1_kextendible_pcr_mspace_lb`
     (`(k + 3) / 4 < pcrMonomialSpace π`).
4. **Explicit Quadratic `W_R = O(n)` vs All-Field `MSpace_F = Ω(n²)` Gap (`Theorem 8.2`, `Section 4`):**
   - `m`-fold `BGTrackedConfig` product over `graphPHPCNF (explicitExpanderBipartiteGraph n)` with a
     custom `hstep_inv` directly invoking `BonacinaGalesiMatchingFamiliesCore.bg_tracked_locality_lemma`
     and Pigeonhole slice selection + `OM₀.extend`, yielding
     `(n * (4 * (n / 320000) - 1) + 7) / 8 < pcrMonomialSpace π` over **every** `[Field F]`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PM23DisjunctiveProductAndMSpaceGapCore

open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.IdealProofSystem PNP.PolynomialCalculusPHP
open PNP.DAGResolutionWidthSize
open PNP.AtseriasDalmauWidthDuality
open PNP.BlackboardProofSpaceCore
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.PCRShadowLocalityAndMatching
open PNP.BonacinaGalesiMatchingFamiliesCore
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BonacinaGalesiPHPAndGraphSpaceLB
open PNP.ABSRWGenerator
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.MonotoneCircuitFromResolutionLB PNP.ResolutionWidthGameAndSAAtlas
open PNP.PM23CutFreeSequentWidthAndDynSatCore

/-! ## Section 1: Disjunctive Product `F × G`, Iterated Power `F^m`, & Lemmas 7.1–7.2 -/

private theorem fin_castAdd_inj (n₁ n₂ : Nat) :
    Function.Injective (Fin.castAdd n₂ : Fin n₁ → Fin (n₁ + n₂)) :=
  fun _ _ h => Fin.ext (by simpa [Fin.castAdd] using congrArg Fin.val h)

private theorem fin_natAdd_inj (n₁ n₂ : Nat) :
    Function.Injective (Fin.natAdd n₁ : Fin n₂ → Fin (n₁ + n₂)) := fun _ _ h =>
  Fin.ext (by have := congrArg Fin.val h; simp [Fin.natAdd] at this; omega)

private theorem nodup_length_le_of_subset_pm {α : Type} (xs ys : List α)
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  classical
  have hsubF : xs.toFinset ⊆ ys.toFinset := fun x hx =>
    List.mem_toFinset.mpr (hsub x (List.mem_toFinset.mp hx))
  calc xs.length = xs.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ ys.toFinset.card := Finset.card_le_card hsubF
    _ ≤ ys.length := List.toFinset_card_le ys

private theorem clause_eval_append {n : Nat} (c₁ c₂ : Clause n) (a : Assignment n) :
    (c₁ ++ c₂).eval a = (c₁.eval a || c₂.eval a) := by
  induction c₁ with
  | nil => rfl
  | cons l ls ih => simp [Clause.eval, ih, Bool.or_assoc]

private theorem dagStepsValid_append_pm {n : Nat} {cnf : CNF n}
    {prev : List (Clause n)} {s₁ s₂ : List (DAGResStep n)} :
    dagStepsValid cnf prev (s₁ ++ s₂) =
      (dagStepsValid cnf prev s₁ &&
        dagStepsValid cnf (prev ++ s₁.map DAGResStep.clause) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid]
  | cons s ts ih =>
      simp only [List.cons_append, dagStepsValid, List.map_cons, ih, Bool.and_assoc]
      rw [List.append_assoc prev [s.clause], List.cons_append, List.nil_append]

private theorem foldl_max_le_iff_pm {α : Type} (f : α → Nat) (xs : List α) (init B : Nat) :
    xs.foldl (fun m x => max m (f x)) init ≤ B ↔ init ≤ B ∧ ∀ x ∈ xs, f x ≤ B := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, ih, max_le_iff, List.mem_cons]
      exact ⟨fun ⟨⟨hi, hx⟩, hall⟩ => ⟨hi, fun y hy => hy.elim (· ▸ hx) (hall y)⟩,
        fun ⟨hi, hall⟩ => ⟨⟨hi, hall x (Or.inl rfl)⟩, fun y hy => hall y (Or.inr hy)⟩⟩

private theorem dagStepsWidth_append_pm {n : Nat} (s₁ s₂ : List (DAGResStep n)) :
    dagStepsWidth (s₁ ++ s₂) = max (dagStepsWidth s₁) (dagStepsWidth s₂) := by
  apply Nat.le_antisymm
  · rw [dagStepsWidth, foldl_max_le_iff_pm]
    refine ⟨Nat.zero_le _, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with h1 | h2
    · exact le_trans (clauseWidth_le_dagStepsWidth h1) (Nat.le_max_left _ _)
    · exact le_trans (clauseWidth_le_dagStepsWidth h2) (Nat.le_max_right _ _)
  · exact Nat.max_le.mpr
      ⟨dagStepsWidth_le_of_all fun x hx => clauseWidth_le_dagStepsWidth (List.mem_append_left _ hx),
       dagStepsWidth_le_of_all fun x hx => clauseWidth_le_dagStepsWidth (List.mem_append_right _ hx)⟩

/-- Lift a literal from left factor `Fin n₁` into `Fin (n₁ + n₂)` via `Fin.castAdd n₂`. -/
def liftLitLeft {n₁ : Nat} (n₂ : Nat) (l : Lit n₁) : Lit (n₁ + n₂) :=
  ⟨l.var.castAdd n₂, l.sign⟩

/-- Lift a literal from right factor `Fin n₂` into `Fin (n₁ + n₂)` via `Fin.natAdd n₁`. -/
def liftLitRight (n₁ : Nat) {n₂ : Nat} (l : Lit n₂) : Lit (n₁ + n₂) :=
  ⟨l.var.natAdd n₁, l.sign⟩

/-- Lift a left-factor clause into `Fin (n₁ + n₂)`. -/
def liftClauseLeft {n₁ : Nat} (n₂ : Nat) (c : Clause n₁) : Clause (n₁ + n₂) :=
  c.map (liftLitLeft n₂)

/-- Lift a right-factor clause into `Fin (n₁ + n₂)`. -/
def liftClauseRight (n₁ : Nat) {n₂ : Nat} (c : Clause n₂) : Clause (n₁ + n₂) :=
  c.map (liftLitRight n₁)

/-- Disjunctive clause pairing `c₁` (on `Fin n₁`) and `c₂` (on `Fin n₂`). -/
def disjProdClause {n₁ n₂ : Nat} (c₁ : Clause n₁) (c₂ : Clause n₂) : Clause (n₁ + n₂) :=
  liftClauseLeft n₂ c₁ ++ liftClauseRight n₁ c₂

/-- Disjunctive product `F × G` over disjoint variable blocks `Fin n₁` and `Fin n₂`:
all pairwise disjunctions `C_i ∨ D_j` for `C_i ∈ F` and `D_j ∈ G`. -/
def disjProdCNF {n₁ n₂ : Nat} (F : CNF n₁) (G : CNF n₂) : CNF (n₁ + n₂) :=
  F.flatMap fun c₁ => G.map fun c₂ => disjProdClause c₁ c₂

/-- Membership characterization for `disjProdCNF F G`. -/
theorem mem_disjProdCNF_iff {n₁ n₂ : Nat} {F : CNF n₁} {G : CNF n₂}
    {c : Clause (n₁ + n₂)} :
    c ∈ disjProdCNF F G ↔ ∃ c₁ ∈ F, ∃ c₂ ∈ G, c = disjProdClause c₁ c₂ := by
  simp only [disjProdCNF, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨c₁, hc₁, c₂, hc₂, rfl⟩; exact ⟨c₁, hc₁, c₂, hc₂, rfl⟩
  · rintro ⟨c₁, hc₁, c₂, hc₂, rfl⟩; exact ⟨c₁, hc₁, c₂, hc₂, rfl⟩

/-- Exact clause count of `disjProdCNF F G`: `F.length * G.length`. -/
theorem disjProdCNF_length {n₁ n₂ : Nat} (F : CNF n₁) (G : CNF n₂) :
    (disjProdCNF F G).length = F.length * G.length := by
  dsimp only [disjProdCNF]
  induction F with
  | nil => simp
  | cons c cs ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, ih, List.length_cons,
        Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Restrict total assignment `a : Assignment (n₁ + n₂)` to its left block `Fin n₁`. -/
def leftAssign {n₁ n₂ : Nat} (a : Assignment (n₁ + n₂)) : Assignment n₁ :=
  fun i => a (i.castAdd n₂)

/-- Restrict total assignment `a : Assignment (n₁ + n₂)` to its right block `Fin n₂`. -/
def rightAssign {n₁ n₂ : Nat} (a : Assignment (n₁ + n₂)) : Assignment n₂ :=
  fun j => a (j.natAdd n₁)

/-- Join two total assignments `a₁ : Assignment n₁` and `a₂ : Assignment n₂` into
`Assignment (n₁ + n₂)`. -/
def joinAssign {n₁ n₂ : Nat} (a₁ : Assignment n₁) (a₂ : Assignment n₂) :
    Assignment (n₁ + n₂) :=
  fun v => if h : v.val < n₁ then a₁ ⟨v.val, h⟩ else a₂ ⟨v.val - n₁, by omega⟩

/-- Left projection of `joinAssign a₁ a₂` equals `a₁`. -/
@[simp] theorem leftAssign_joinAssign {n₁ n₂ : Nat} (a₁ : Assignment n₁) (a₂ : Assignment n₂) :
    leftAssign (joinAssign a₁ a₂) = a₁ := by
  funext i; dsimp only [leftAssign, joinAssign, Fin.castAdd]; simp [i.isLt]

/-- Right projection of `joinAssign a₁ a₂` equals `a₂`. -/
@[simp] theorem rightAssign_joinAssign {n₁ n₂ : Nat} (a₁ : Assignment n₁) (a₂ : Assignment n₂) :
    rightAssign (joinAssign a₁ a₂) = a₂ := by
  funext j; dsimp only [rightAssign, joinAssign, Fin.natAdd]
  have hnot : ¬ (n₁ + j.val < n₁) := by omega
  simp [hnot, Nat.add_sub_cancel_left]

/-- Evaluating `liftLitLeft n₂ l` under `a` equals evaluating `l` under `leftAssign a`. -/
@[simp] theorem eval_liftLitLeft {n₁ n₂ : Nat} (a : Assignment (n₁ + n₂)) (l : Lit n₁) :
    (liftLitLeft n₂ l).eval a = l.eval (leftAssign a) := rfl

/-- Evaluating `liftLitRight n₁ l` under `a` equals evaluating `l` under `rightAssign a`. -/
@[simp] theorem eval_liftLitRight {n₁ n₂ : Nat} (a : Assignment (n₁ + n₂)) (l : Lit n₂) :
    (liftLitRight n₁ l).eval a = l.eval (rightAssign a) := rfl

/-- Evaluating `liftClauseLeft n₂ c` under `a` equals evaluating `c` under `leftAssign a`. -/
@[simp] theorem eval_liftClauseLeft {n₁ n₂ : Nat} (a : Assignment (n₁ + n₂)) (c : Clause n₁) :
    (liftClauseLeft n₂ c).eval a = c.eval (leftAssign a) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [liftClauseLeft, List.map_cons, Clause.eval, List.any_cons, eval_liftLitLeft]
      exact congrArg (l.eval (leftAssign a) || ·) ih

/-- Evaluating `liftClauseRight n₁ c` under `a` equals evaluating `c` under `rightAssign a`. -/
@[simp] theorem eval_liftClauseRight {n₁ n₂ : Nat} (a : Assignment (n₁ + n₂)) (c : Clause n₂) :
    (liftClauseRight n₁ c).eval a = c.eval (rightAssign a) := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [liftClauseRight, List.map_cons, Clause.eval, List.any_cons, eval_liftLitRight]
      exact congrArg (l.eval (rightAssign a) || ·) ih

/-- Evaluating `disjProdClause c₁ c₂` under `a` equals `c₁.eval (leftAssign a) || c₂.eval (rightAssign a)`. -/
@[simp] theorem eval_disjProdClause {n₁ n₂ : Nat} (a : Assignment (n₁ + n₂))
    (c₁ : Clause n₁) (c₂ : Clause n₂) :
    (disjProdClause c₁ c₂).eval a = (c₁.eval (leftAssign a) || c₂.eval (rightAssign a)) := by
  simp only [disjProdClause, clause_eval_append, eval_liftClauseLeft, eval_liftClauseRight]

/-- Exact semantic equivalence `(disjProdCNF F G).eval a = (F.eval (leftAssign a) || G.eval (rightAssign a))`. -/
theorem disjProdCNF_eval {n₁ n₂ : Nat} (F : CNF n₁) (G : CNF n₂) (a : Assignment (n₁ + n₂)) :
    (disjProdCNF F G).eval a = (F.eval (leftAssign a) || G.eval (rightAssign a)) := by
  have sat_of_left : F.eval (leftAssign a) = true → (disjProdCNF F G).eval a = true := by
    intro hF; rw [CNF.eval_eq_true_iff]; intro c hc
    obtain ⟨c₁, hc₁, _, _, rfl⟩ := mem_disjProdCNF_iff.mp hc
    simp [(CNF.eval_eq_true_iff F _).mp hF c₁ hc₁]
  have sat_of_right : G.eval (rightAssign a) = true → (disjProdCNF F G).eval a = true := by
    intro hG; rw [CNF.eval_eq_true_iff]; intro c hc
    obtain ⟨_, _, c₂, hc₂, rfl⟩ := mem_disjProdCNF_iff.mp hc
    simp [(CNF.eval_eq_true_iff G _).mp hG c₂ hc₂]
  by_cases hF : F.eval (leftAssign a) = true
  · simp [hF, sat_of_left hF]
  · by_cases hG : G.eval (rightAssign a) = true
    · simp [hF, hG, sat_of_right hG]
    · simp only [Bool.eq_false_iff.mpr hF, Bool.eq_false_iff.mpr hG, Bool.false_or]
      cases hev : (disjProdCNF F G).eval a with
      | false => rfl
      | true =>
          have findF : ∀ {k} (H : CNF k) (ass : Assignment k), H.eval ass ≠ true →
              ∃ c ∈ H, c.eval ass = false := fun H ass hH => by
            by_contra hno; apply hH; rw [CNF.eval_eq_true_iff]; intro c hc
            cases hv : c.eval ass <;> [exact False.elim (hno ⟨c, hc, hv⟩); rfl]
          obtain ⟨c₁, hc₁, h1f⟩ := findF F (leftAssign a) hF
          obtain ⟨c₂, hc₂, h2f⟩ := findF G (rightAssign a) hG
          have ht := (CNF.eval_eq_true_iff _ a).mp hev _
            (mem_disjProdCNF_iff.mpr ⟨c₁, hc₁, c₂, hc₂, rfl⟩)
          simp [h1f, h2f] at ht

/-- Unsatisfiability equivalence: `disjProdCNF F G` is unsatisfiable iff both `F` and `G` are. -/
theorem disjProdCNF_unsat_iff {n₁ n₂ : Nat} (F : CNF n₁) (G : CNF n₂) :
    (disjProdCNF F G).Unsatisfiable ↔ F.Unsatisfiable ∧ G.Unsatisfiable := by
  constructor
  · intro hFG
    refine ⟨fun a₁ => ?_, fun a₂ => ?_⟩
    · have h := hFG (joinAssign a₁ (fun _ => false))
      rw [disjProdCNF_eval, leftAssign_joinAssign] at h
      cases hv : F.eval a₁ <;> [rfl; (rw [hv] at h; simp at h)]
    · have h := hFG (joinAssign (fun _ => false) a₂)
      rw [disjProdCNF_eval, rightAssign_joinAssign] at h
      cases hv : G.eval a₂ <;> [rfl; (rw [hv] at h; simp at h)]
  · rintro ⟨hF, hG⟩ a
    rw [disjProdCNF_eval, hF (leftAssign a), hG (rightAssign a)]; rfl

private theorem clauseWidth_liftClauseLeft {n₁ n₂ : Nat} (c : Clause n₁) :
    clauseWidth (liftClauseLeft n₂ c) ≤ clauseWidth c := by
  classical
  rw [← card_clauseSet_eq_clauseWidth, ← card_clauseSet_eq_clauseWidth]
  have him : clauseSet (liftClauseLeft n₂ c) = (clauseSet c).image (liftLitLeft n₂) := by
    ext l; simp [clauseSet, liftClauseLeft]
  rw [him]; exact Finset.card_image_le

private theorem clauseWidth_liftClauseRight {n₁ n₂ : Nat} (c : Clause n₂) :
    clauseWidth (liftClauseRight n₁ c) ≤ clauseWidth c := by
  classical
  rw [← card_clauseSet_eq_clauseWidth, ← card_clauseSet_eq_clauseWidth]
  have him : clauseSet (liftClauseRight n₁ c) = (clauseSet c).image (liftLitRight n₁) := by
    ext l; simp [clauseSet, liftClauseRight]
  rw [him]; exact Finset.card_image_le

/-- Width bound for `disjProdCNF F G`: `cnfWidth (disjProdCNF F G) ≤ cnfWidth F + cnfWidth G`. -/
theorem disjProdCNF_cnfWidth_le {n₁ n₂ : Nat} (F : CNF n₁) (G : CNF n₂) :
    cnfWidth (disjProdCNF F G) ≤ cnfWidth F + cnfWidth G := by
  refine cnfWidth_le_of_all fun c hc => ?_
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_disjProdCNF_iff.mp hc
  dsimp only [disjProdClause]
  have h1 := clauseWidth_append_le (liftClauseLeft n₂ c₁) (liftClauseRight n₁ c₂)
  have h2 := le_trans (clauseWidth_liftClauseLeft (n₂ := n₂) c₁) (clauseWidth_le_cnfWidth hc₁)
  have h3 := le_trans (clauseWidth_liftClauseRight (n₁ := n₁) c₂) (clauseWidth_le_cnfWidth hc₂)
  omega

/-- If neither `F` nor `G` contains the empty clause, then neither does `disjProdCNF F G`. -/
theorem nil_not_mem_disjProdCNF {n₁ n₂ : Nat} {F : CNF n₁} {G : CNF n₂}
    (hF : [] ∉ F) (_hG : [] ∉ G) : [] ∉ disjProdCNF F G := by
  intro hmem
  obtain ⟨c₁, hc₁, _, _, heq⟩ := mem_disjProdCNF_iff.mp hmem
  have hl := congrArg List.length heq
  simp only [List.length_nil, disjProdClause, liftClauseLeft, liftClauseRight,
    List.length_append, List.length_map] at hl
  have hc1_len : c₁.length = 0 := Nat.eq_zero_of_add_eq_zero_right hl.symm
  exact hF (List.eq_nil_of_length_eq_zero hc1_len ▸ hc₁)

/-- Variable count of `m`-fold disjunctive power `disjPowCNF F m`. -/
abbrev disjPowVars (n₀ : Nat) : Nat → Nat
  | 0 => 0
  | 1 => n₀
  | m + 2 => n₀ + disjPowVars n₀ (m + 1)

private theorem disjPowVars_eq_mul_aux (n₀ : Nat) : ∀ m : Nat, disjPowVars n₀ m = m * n₀
  | 0 => by simp [disjPowVars]
  | 1 => by simp [disjPowVars]
  | k + 2 => by
      have ih := disjPowVars_eq_mul_aux n₀ (k + 1)
      change n₀ + disjPowVars n₀ (k + 1) = (k + 2) * n₀
      rw [ih]; ring

/-- Explicit `disjPowVars n₀ m = m * n₀` identity. -/
theorem disjPowVars_eq_mul (n₀ m : Nat) : disjPowVars n₀ m = m * n₀ :=
  disjPowVars_eq_mul_aux n₀ m

/-- `m`-fold disjunctive power `F^m` over `disjPowVars n₀ m` disjoint variables. -/
def disjPowCNF {n₀ : Nat} (F : CNF n₀) : (m : Nat) → CNF (disjPowVars n₀ m)
  | 0 => [[]]
  | 1 => F
  | m + 2 => disjProdCNF F (disjPowCNF F (m + 1))

private theorem disjPowCNF_unsat_aux {n₀ : Nat} {F : CNF n₀} (hF : F.Unsatisfiable) :
    ∀ m : Nat, (disjPowCNF F m).Unsatisfiable
  | 0 => fun _ => by simp [disjPowCNF, CNF.eval, Clause.eval]
  | 1 => hF
  | k + 2 => (disjProdCNF_unsat_iff F _).mpr ⟨hF, disjPowCNF_unsat_aux hF (k + 1)⟩

/-- Unsatisfiability of `F` propagates to `disjPowCNF F m` for all `m`. -/
theorem disjPowCNF_unsat {n₀ m : Nat} {F : CNF n₀} (hF : F.Unsatisfiable) :
    (disjPowCNF F m).Unsatisfiable :=
  disjPowCNF_unsat_aux hF m

private theorem disjPowCNF_cnfWidth_le_aux {n₀ : Nat} (F : CNF n₀) :
    ∀ m : Nat, cnfWidth (disjPowCNF F m) ≤ m * cnfWidth F
  | 0 => cnfWidth_le_of_all fun _ hc => by
      simp only [disjPowCNF, List.mem_singleton] at hc; subst hc; rw [Nat.zero_mul]; exact Nat.zero_le _
  | 1 => by simp [disjPowCNF]
  | k + 2 => by
      have h := disjProdCNF_cnfWidth_le F (disjPowCNF F (k + 1))
      have ih := disjPowCNF_cnfWidth_le_aux F (k + 1)
      have h1 : (k + 2) * cnfWidth F = cnfWidth F + (k + 1) * cnfWidth F := by ring
      change cnfWidth (disjProdCNF F (disjPowCNF F (k + 1))) ≤ _
      omega

/-- Width bound for iterated disjunctive powers: `cnfWidth (disjPowCNF F m) ≤ m * cnfWidth F`. -/
theorem disjPowCNF_cnfWidth_le {n₀ m : Nat} (F : CNF n₀) :
    cnfWidth (disjPowCNF F m) ≤ m * cnfWidth F :=
  disjPowCNF_cnfWidth_le_aux F m

private theorem disjPowCNF_length_aux {n₀ : Nat} (F : CNF n₀) :
    ∀ m : Nat, 1 ≤ m → (disjPowCNF F m).length = F.length ^ m
  | 0, hm => by omega
  | 1, _ => by simp [disjPowCNF]
  | k + 2, _ => by
      change (disjProdCNF F (disjPowCNF F (k + 1))).length = F.length ^ (k + 2)
      rw [disjProdCNF_length, disjPowCNF_length_aux F (k + 1) (by omega), ← Nat.pow_succ']

/-- Exact clause count of `disjPowCNF F m`: `(disjPowCNF F m).length = F.length ^ m` for `m ≥ 1`. -/
theorem disjPowCNF_length {n₀ m : Nat} (hm : 1 ≤ m) (F : CNF n₀) :
    (disjPowCNF F m).length = F.length ^ m :=
  disjPowCNF_length_aux F m hm

private theorem nil_not_mem_disjPowCNF_aux {n₀ : Nat} {F : CNF n₀} (hF : [] ∉ F) :
    ∀ m : Nat, 1 ≤ m → [] ∉ disjPowCNF F m
  | 0, hm => by omega
  | 1, _ => hF
  | k + 2, _ => nil_not_mem_disjProdCNF hF (nil_not_mem_disjPowCNF_aux hF (k + 1) (by omega))

/-- `[] ∉ F` propagates to `disjPowCNF F m` for all `m ≥ 1`. -/
theorem nil_not_mem_disjPowCNF {n₀ m : Nat} {F : CNF n₀} (hm : 1 ≤ m) (hF : [] ∉ F) :
    [] ∉ disjPowCNF F m :=
  nil_not_mem_disjPowCNF_aux hF m hm

/-- Restrict partial assignment `α : PartialAssign (n₁ + n₂)` to left block `Fin n₁`. -/
def leftPA {n₁ n₂ : Nat} (α : PartialAssign (n₁ + n₂)) : PartialAssign n₁ :=
  fun i => α (i.castAdd n₂)

/-- Restrict partial assignment `α : PartialAssign (n₁ + n₂)` to right block `Fin n₂`. -/
def rightPA {n₁ n₂ : Nat} (α : PartialAssign (n₁ + n₂)) : PartialAssign n₂ :=
  fun j => α (j.natAdd n₁)

/-- Join partial assignments `α₁ : PartialAssign n₁` and `α₂ : PartialAssign n₂` on disjoint blocks. -/
def joinPA {n₁ n₂ : Nat} (α₁ : PartialAssign n₁) (α₂ : PartialAssign n₂) :
    PartialAssign (n₁ + n₂) :=
  fun v => if h : v.val < n₁ then α₁ ⟨v.val, h⟩ else α₂ ⟨v.val - n₁, by omega⟩

/-- Left projection of `joinPA α₁ α₂` equals `α₁`. -/
@[simp] theorem leftPA_joinPA {n₁ n₂ : Nat} (α₁ : PartialAssign n₁) (α₂ : PartialAssign n₂) :
    leftPA (joinPA α₁ α₂) = α₁ := by
  funext i; dsimp only [leftPA, joinPA, Fin.castAdd]; simp [i.isLt]

/-- Right projection of `joinPA α₁ α₂` equals `α₂`. -/
@[simp] theorem rightPA_joinPA {n₁ n₂ : Nat} (α₁ : PartialAssign n₁) (α₂ : PartialAssign n₂) :
    rightPA (joinPA α₁ α₂) = α₂ := by
  funext j; dsimp only [rightPA, joinPA, Fin.natAdd]
  have hnot : ¬ (n₁ + j.val < n₁) := by omega
  simp [hnot, Nat.add_sub_cancel_left]

private theorem paSub_leftPA {n₁ n₂ : Nat} {α' α : PartialAssign (n₁ + n₂)}
    (h : paSub α' α) : paSub (leftPA α') (leftPA α) :=
  fun i b hi => h (i.castAdd n₂) b hi

private theorem paSub_rightPA {n₁ n₂ : Nat} {α' α : PartialAssign (n₁ + n₂)}
    (h : paSub α' α) : paSub (rightPA α') (rightPA α) :=
  fun j b hj => h (j.natAdd n₁) b hj

private theorem paSub_joinPA {n₁ n₂ : Nat} {α₁ β₁ : PartialAssign n₁} {α₂ β₂ : PartialAssign n₂}
    (h₁ : paSub α₁ β₁) (h₂ : paSub α₂ β₂) : paSub (joinPA α₁ α₂) (joinPA β₁ β₂) := by
  intro v b hv; dsimp only [joinPA] at hv ⊢
  split_ifs at hv ⊢ with h
  · exact h₁ ⟨v.val, h⟩ b hv
  · exact h₂ ⟨v.val - n₁, by omega⟩ b hv

private theorem joinPA_left_right {n₁ n₂ : Nat} (α : PartialAssign (n₁ + n₂)) :
    joinPA (leftPA α) (rightPA α) = α := by
  funext v; dsimp only [joinPA, leftPA, rightPA]
  split_ifs with h
  · exact congrArg α (Fin.ext rfl)
  · exact congrArg α (Fin.ext (by simp; omega))

private theorem paCard_eq_left_add_right {n₁ n₂ : Nat} (α : PartialAssign (n₁ + n₂)) :
    paCard α = paCard (leftPA α) + paCard (rightPA α) := by
  classical
  let S := Finset.univ.filter fun v : Fin (n₁ + n₂) => (α v).isSome
  let SL := Finset.univ.filter fun i : Fin n₁ => (leftPA α i).isSome
  let SR := Finset.univ.filter fun j : Fin n₂ => (rightPA α j).isSome
  change S.card = SL.card + SR.card
  have him : S = SL.image (Fin.castAdd n₂) ∪ SR.image (Fin.natAdd n₁) := by
    ext v
    simp only [S, SL, SR, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    constructor
    · intro hv; by_cases hlt : v.val < n₁
      · refine Or.inl ⟨⟨v.val, hlt⟩, ?_, Fin.ext rfl⟩
        change (α (Fin.castAdd n₂ ⟨v.val, hlt⟩)).isSome = true
        rwa [show Fin.castAdd n₂ ⟨v.val, hlt⟩ = v from Fin.ext rfl]
      · refine Or.inr ⟨⟨v.val - n₁, by omega⟩, ?_, Fin.ext (by simp [Fin.natAdd]; omega)⟩
        change (α (Fin.natAdd n₁ ⟨v.val - n₁, by omega⟩)).isSome = true
        rwa [show Fin.natAdd n₁ ⟨v.val - n₁, by omega⟩ = v from Fin.ext (by simp [Fin.natAdd]; omega)]
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact hi
      · exact hj
  have hdisj : Disjoint (SL.image (Fin.castAdd n₂)) (SR.image (Fin.natAdd n₁)) := by
    rw [Finset.disjoint_left]; intro v h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
    have hv := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega
  rw [him, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fin_castAdd_inj n₁ n₂),
    Finset.card_image_of_injective _ (fin_natAdd_inj n₁ n₂)]

/-- **`Lemma 7.1` (Papamakarios §7, Dynamic Satisfiability Additivity, `[PM23-E3]`):**
If `F` is `k₁`-dynamically satisfiable and `G` is `k₂`-dynamically satisfiable over disjoint
variables, then `disjProdCNF F G` is `(k₁ + k₂)`-dynamically satisfiable. -/
theorem pm23_lem7_1_dyn_sat_disjProd {n₁ n₂ k₁ k₂ : Nat} {F : CNF n₁} {G : CNF n₂}
    (h₁ : Nonempty (DynSatisfiable n₁ k₁ F)) (h₂ : Nonempty (DynSatisfiable n₂ k₂ G)) :
    Nonempty (DynSatisfiable (n₁ + n₂) (k₁ + k₂) (disjProdCNF F G)) := by
  obtain ⟨ℋ₁⟩ := h₁; obtain ⟨ℋ₂⟩ := h₂
  refine ⟨{
    mem := fun α => ℋ₁.mem (leftPA α) ∧ ℋ₂.mem (rightPA α)
    nonempty := by
      obtain ⟨α₁, hα₁⟩ := ℋ₁.nonempty; obtain ⟨α₂, hα₂⟩ := ℋ₂.nonempty
      exact ⟨joinPA α₁ α₂, by simpa using hα₁, by simpa using hα₂⟩
    sub_closed := fun ⟨hm₁, hm₂⟩ hsub =>
      ⟨ℋ₁.sub_closed hm₁ (paSub_leftPA hsub), ℋ₂.sub_closed hm₂ (paSub_rightPA hsub)⟩
    extend := by
      intro α ⟨hm₁, hm₂⟩ hlt c hc
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_disjProdCNF_iff.mp hc
      rw [paCard_eq_left_add_right] at hlt
      by_cases hlt1 : paCard (leftPA α) < k₁
      · obtain ⟨α₁', hα₁', hsub₁, l, hl₁, hlval⟩ := ℋ₁.extend hm₁ hlt1 c₁ hc₁
        refine ⟨joinPA α₁' (rightPA α), ⟨by simpa using hα₁', by simpa using hm₂⟩, ?_,
          liftLitLeft n₂ l, List.mem_append_left _ (List.mem_map.mpr ⟨l, hl₁, rfl⟩), ?_⟩
        · conv_lhs => rw [← joinPA_left_right α]
          exact paSub_joinPA hsub₁ (paSub_refl _)
        · dsimp only [liftLitLeft, joinPA]; simp [l.var.isLt, hlval]
      · obtain ⟨α₂', hα₂', hsub₂, l, hl₂, hlval⟩ := ℋ₂.extend hm₂ (by omega) c₂ hc₂
        refine ⟨joinPA (leftPA α) α₂', ⟨by simpa using hm₁, by simpa using hα₂'⟩, ?_,
          liftLitRight n₁ l, List.mem_append_right _ (List.mem_map.mpr ⟨l, hl₂, rfl⟩), ?_⟩
        · conv_lhs => rw [← joinPA_left_right α]
          exact paSub_joinPA (paSub_refl _) hsub₂
        · dsimp only [liftLitRight, joinPA, Fin.natAdd]
          have hnot : ¬ (n₁ + l.var.val < n₁) := by omega
          simpa [hnot, Nat.add_sub_cancel_left] using hlval
  }⟩

/-- **`Lemma 7.1` (`W_{LK⁻}` Bound, `[PM23-E3]`):**
Whenever `(1 ≤ k₁ ∨ [] ∉ F)` and `(1 ≤ k₂ ∨ [] ∉ G)`, if `k₁ < W_{LK⁻}(F)` and `k₂ < W_{LK⁻}(G)`
then `(k₁ + k₂) < W_{LK⁻}(F × G)`, i.e. `W_{LK⁻}(F × G) ≥ W_{LK⁻}(F) + W_{LK⁻}(G) - 1`. -/
theorem pm23_lem7_1_lk_width_disjProd {n₁ n₂ k₁ k₂ : Nat} {F : CNF n₁} {G : CNF n₂}
    (hg₁ : 1 ≤ k₁ ∨ [] ∉ F) (hg₂ : 1 ≤ k₂ ∨ [] ∉ G)
    (hw₁ : ∀ pf₁ : LKMinusCNFProof F, k₁ < pf₁.width)
    (hw₂ : ∀ pf₂ : LKMinusCNFProof G, k₂ < pf₂.width) :
    ∀ π : LKMinusCNFProof (disjProdCNF F G), k₁ + k₂ < π.width := by
  have hd₁ := (pm23_thm6_1_dyn_sat_iff hg₁).mpr hw₁
  have hd₂ := (pm23_thm6_1_dyn_sat_iff hg₂).mpr hw₂
  have hg12 : 1 ≤ k₁ + k₂ ∨ [] ∉ disjProdCNF F G := by
    rcases hg₁ with hk₁ | hnF
    · left; omega
    · rcases hg₂ with hk₂ | hnG
      · left; omega
      · right; exact nil_not_mem_disjProdCNF hnF hnG
  exact (pm23_thm6_1_dyn_sat_iff hg12).mp (pm23_lem7_1_dyn_sat_disjProd hd₁ hd₂)

private theorem pm23_lem7_1_dynPow {n₀ k : Nat} {F : CNF n₀}
    (hd₀ : Nonempty (DynSatisfiable n₀ k F)) :
    ∀ m : Nat, 1 ≤ m → Nonempty (DynSatisfiable (disjPowVars n₀ m) (m * k) (disjPowCNF F m))
  | 0, hm => by omega
  | 1, _ => by simpa [disjPowCNF, disjPowVars] using hd₀
  | s + 2, _ => by
      have ih := pm23_lem7_1_dynPow hd₀ (s + 1) (by omega)
      have hadd : (s + 2) * k = k + (s + 1) * k := by ring
      rw [hadd]
      exact pm23_lem7_1_dyn_sat_disjProd hd₀ ih

/-- Iterated `Lemma 7.1` on `disjPowCNF F m` (`m ≥ 1`): if `k < W_{LK⁻}(F)` with `1 ≤ k ∨ [] ∉ F`,
then every `LK⁻` refutation of `disjPowCNF F m` has width strictly exceeding `m * k`. -/
theorem pm23_lem7_1_lk_width_disjPow {n₀ m k : Nat} {F : CNF n₀}
    (hm : 1 ≤ m) (hg : 1 ≤ k ∨ [] ∉ F)
    (hw : ∀ pf₀ : LKMinusCNFProof F, k < pf₀.width) :
    ∀ π : LKMinusCNFProof (disjPowCNF F m), m * k < π.width := by
  have hd₀ := (pm23_thm6_1_dyn_sat_iff hg).mpr hw
  have hgpow : 1 ≤ m * k ∨ [] ∉ disjPowCNF F m := by
    rcases hg with hk | hnF
    · left; exact Nat.le_trans hk (Nat.le_mul_of_pos_left k hm)
    · right; exact nil_not_mem_disjPowCNF hm hnF
  exact (pm23_thm6_1_dyn_sat_iff hgpow).mp (pm23_lem7_1_dynPow hd₀ m hm)

/-- Concrete `[PM23-E3]` witness distinguishing `(w₁ + 1) + (w₂ + 1) - 1 = w₁ + w₂ + 1` from
`w₁ + w₂ + 2`: for `F = [[x₀], [¬x₀]]` (`W_{LK⁻}(F) = 2`) and `G = [[x₁], [¬x₁]]` (`W_{LK⁻}(G) = 2`),
`disjProdCNF F G` has a 9-step `LK⁻` refutation of exact width `3 = 2 + 2 - 1 < 4`. -/
theorem pm23_e3_disjProd_subadditivity_witness :
    let F : CNF 1 := [[⟨0, true⟩], [⟨0, false⟩]]
    let G : CNF 1 := [[⟨0, true⟩], [⟨0, false⟩]]
    ∃ π : LKMinusCNFProof (disjProdCNF F G), π.width = 3 ∧
      (∀ pf₁ : LKMinusCNFProof F, 1 < pf₁.width) ∧
      (∀ pf₂ : LKMinusCNFProof G, 1 < pf₂.width) := by
  let F : CNF 1 := [[⟨0, true⟩], [⟨0, false⟩]]
  let G : CNF 1 := [[⟨0, true⟩], [⟨0, false⟩]]
  let x₀ : Lit 2 := ⟨0, true⟩; let nx₀ : Lit 2 := ⟨0, false⟩
  let x₁ : Lit 2 := ⟨1, true⟩; let nx₁ : Lit 2 := ⟨1, false⟩
  let steps : List (LKMinusCNFStep 2) :=
    [ .axiomTaut 0, .weaken 0 [nx₀, x₁, x₀], .axiomTaut 1, .weaken 2 [nx₁, x₁, x₀],
      .clauseDisj [nx₀, nx₁] [1, 3] [x₁, x₀], .clauseDisj [nx₀, x₁] [0, 4] [x₀],
      .weaken 4 [x₀, x₁], .clauseDisj [x₀, nx₁] [6, 2] [x₁],
      .clauseDisj [x₀, x₁] [5, 7] [] ]
  exact ⟨⟨steps, by decide, by decide, by decide⟩, by decide,
    fun pf₁ => lt_of_lt_of_le (by decide : 1 < 2) (pf₁.two_le_width_of_nil_not_mem (by decide)),
    fun pf₂ => lt_of_lt_of_le (by decide : 1 < 2) (pf₂.two_le_width_of_nil_not_mem (by decide))⟩

private def liftLeftDAGStep {n₁ : Nat} (n₂ off : Nat) (c₂ : Clause n₂) :
    DAGResStep n₁ → DAGResStep (n₁ + n₂)
  | .axiomClause c => .axiomClause (disjProdClause c c₂)
  | .weaken idx c => .weaken (off + idx) (disjProdClause c c₂)
  | .resolve v iL iR c => .resolve (v.castAdd n₂) (off + iL) (off + iR) (disjProdClause c c₂)

@[simp] private theorem liftLeftDAGStep_clause {n₁ : Nat} (n₂ off : Nat) (c₂ : Clause n₂)
    (s : DAGResStep n₁) :
    (liftLeftDAGStep n₂ off c₂ s).clause = disjProdClause s.clause c₂ := by cases s <;> rfl

private theorem liftLeftLit_mem_disjProdClause {n₁ n₂ : Nat} {l : Lit n₁} {c : Clause n₁}
    {c₂ : Clause n₂} (hl : l ∈ c) : liftLitLeft n₂ l ∈ disjProdClause c c₂ :=
  List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩)

private theorem liftLeftDAGStep_isValid {n₁ n₂ : Nat} {F : CNF n₁} {G : CNF n₂}
    (pref : List (Clause (n₁ + n₂))) (prev : List (Clause n₁)) (ext : List (Clause (n₁ + n₂)))
    (c₂ : Clause n₂) (hc₂ : c₂ ∈ G)
    (hext : ∀ i (hi : i < prev.length), ext[pref.length + i]? = some (disjProdClause prev[i] c₂))
    {s : DAGResStep n₁} (hs : s.isValid F prev = true) :
    (liftLeftDAGStep n₂ pref.length c₂ s).isValid (disjProdCNF F G) ext = true := by
  cases s with
  | axiomClause c =>
      exact decide_eq_true (mem_disjProdCNF_iff.mpr ⟨c, of_decide_eq_true hs, c₂, hc₂, rfl⟩)
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hs
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hs; cases hs
      · rw [hget] at hs
        have hlt := (List.getElem?_eq_some_iff.mp hget).1
        have he := hext idx hlt; rw [(List.getElem?_eq_some_iff.mp hget).2] at he
        dsimp only [liftLeftDAGStep, DAGResStep.isValid]; rw [he]
        refine List.all_eq_true.mpr fun x hx => decide_eq_true ?_
        rcases List.mem_append.mp hx with hL | hR
        · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hL
          exact liftLeftLit_mem_disjProdClause (of_decide_eq_true (List.all_eq_true.mp hs l hl))
        · exact List.mem_append_right _ hR
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hs
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hs; cases hs
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hs; cases hs
        · rw [hL, hR] at hs
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
          obtain ⟨⟨⟨hvT, hvF⟩, hsubL⟩, hsubR⟩ := hs
          have heL := hext iL (List.getElem?_eq_some_iff.mp hL).1
          have heR := hext iR (List.getElem?_eq_some_iff.mp hR).1
          rw [(List.getElem?_eq_some_iff.mp hL).2] at heL
          rw [(List.getElem?_eq_some_iff.mp hR).2] at heR
          dsimp only [liftLeftDAGStep, DAGResStep.isValid]; rw [heL, heR]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨liftLeftLit_mem_disjProdClause hvT, liftLeftLit_mem_disjProdClause hvF⟩,
            fun x hx => ?_⟩, fun x hx => ?_⟩
          · rcases List.mem_append.mp hx with h1 | h2
            · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h1
              exact (hsubL l hl).elim (fun h => Or.inl (congrArg (liftLitLeft n₂) h))
                (fun h => Or.inr (liftLeftLit_mem_disjProdClause h))
            · exact Or.inr (List.mem_append_right _ h2)
          · rcases List.mem_append.mp hx with h1 | h2
            · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h1
              exact (hsubR l hl).elim (fun h => Or.inl (congrArg (liftLitLeft n₂) h))
                (fun h => Or.inr (liftLeftLit_mem_disjProdClause h))
            · exact Or.inr (List.mem_append_right _ h2)

private theorem liftLeftDAGSteps_spec {n₁ n₂ : Nat} {F : CNF n₁} {G : CNF n₂}
    (pref : List (Clause (n₁ + n₂))) (c₂ : Clause n₂) (hc₂ : c₂ ∈ G)
    (pf₁ : DAGResProof F) :
    let ss := pf₁.steps.map (liftLeftDAGStep n₂ pref.length c₂)
    dagStepsValid (disjProdCNF F G) pref ss = true ∧
    ss.length = pf₁.steps.length ∧
    dagStepsWidth ss ≤ pf₁.width + clauseWidth c₂ ∧
    (∀ hne : ss ≠ [], (ss.getLast hne).clause = liftClauseRight n₁ c₂) := by
  have hgen : ∀ (steps : List (DAGResStep n₁)) (prev : List (Clause n₁))
      (ext : List (Clause (n₁ + n₂))),
      ext.length = pref.length + prev.length →
      (∀ i (hi : i < prev.length), ext[pref.length + i]? = some (disjProdClause prev[i] c₂)) →
      dagStepsValid F prev steps = true →
      dagStepsValid (disjProdCNF F G) ext (steps.map (liftLeftDAGStep n₂ pref.length c₂)) = true := by
    intro steps; induction steps with
    | nil => intro _ _ _ _ _; rfl
    | cons s ts ih =>
        intro prev ext hlen hext hv
        simp only [dagStepsValid, Bool.and_eq_true, List.map_cons] at hv ⊢
        refine ⟨liftLeftDAGStep_isValid pref prev ext c₂ hc₂ hext hv.1, ?_⟩
        rw [liftLeftDAGStep_clause]
        refine ih (prev ++ [s.clause]) (ext ++ [disjProdClause s.clause c₂])
          (by simp [hlen, Nat.add_assoc]) (fun i hi => ?_) hv.2
        rw [List.length_append, List.length_singleton] at hi
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
        · rw [List.getElem?_append_left (by omega), List.getElem_append_left hlt]; exact hext i hlt
        · subst heq; rw [← hlen]; simp
  refine ⟨hgen pf₁.steps [] pref (by simp) (fun _ hi => by cases hi) pf₁.valid,
    List.length_map _, dagStepsWidth_le_of_all fun s hs => ?_, fun hne => ?_⟩
  · obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs; rw [liftLeftDAGStep_clause]; dsimp only [disjProdClause]
    have h1 := clauseWidth_append_le (liftClauseLeft n₂ s₀.clause) (liftClauseRight n₁ c₂)
    have h2 : clauseWidth (liftClauseLeft n₂ s₀.clause) ≤ pf₁.width :=
      le_trans (clauseWidth_liftClauseLeft (n₂ := n₂) s₀.clause) (clauseWidth_le_dagStepsWidth hs₀)
    have h3 := clauseWidth_liftClauseRight (n₁ := n₁) c₂; omega
  · rw [List.getLast_map, liftLeftDAGStep_clause, pf₁.last_nil]; rfl

private def compileLeftOverG {n₁ n₂ : Nat} {F : CNF n₁} {G : CNF n₂} (pf₁ : DAGResProof F) :
    (cs : List (Clause n₂)) → (∀ c₂ ∈ cs, c₂ ∈ G) →
    { acc : List (DAGResStep (n₁ + n₂)) //
      dagStepsValid (disjProdCNF F G) [] acc = true ∧
      acc.length = cs.length * pf₁.steps.length ∧
      dagStepsWidth acc ≤ pf₁.width + cnfWidth G ∧
      ∀ c₂ ∈ cs, ∃ idx < acc.length,
        let cl := acc.map DAGResStep.clause
        cl[idx]? = some (liftClauseRight n₁ c₂) }
  | [], _ => ⟨[], rfl, by simp, Nat.zero_le _, fun _ h => by cases h⟩
  | c₂ :: cs, hcs => by
      have hc₂ : c₂ ∈ G := hcs c₂ List.mem_cons_self
      have tailRec := compileLeftOverG pf₁ cs fun c hc => hcs c (List.mem_cons_of_mem _ hc)
      let acc := tailRec.1; let pref := acc.map DAGResStep.clause
      have hsp := liftLeftDAGSteps_spec pref c₂ hc₂ pf₁
      let ss := pf₁.steps.map (liftLeftDAGStep n₂ pref.length c₂)
      refine ⟨acc ++ ss, ?_, ?_, ?_, fun c hc => ?_⟩
      · rw [dagStepsValid_append_pm, List.nil_append]
        exact (Bool.and_eq_true _ _).mpr ⟨tailRec.2.1, hsp.1⟩
      · rw [List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul, tailRec.2.2.1]
        have hsl : ss.length = pf₁.steps.length := List.length_map _; rw [hsl, Nat.add_comm]
      · rw [dagStepsWidth_append_pm]
        exact Nat.max_le.mpr ⟨tailRec.2.2.2.1, le_trans hsp.2.2.1
          (Nat.add_le_add_left (clauseWidth_le_cnfWidth hc₂) _)⟩
      · rcases List.mem_cons.mp hc with rfl | hmem
        · have hne : ss ≠ [] := fun h => pf₁.nonempty (List.eq_nil_of_map_eq_nil h)
          have hpos : 0 < ss.length := List.length_pos_of_ne_nil hne
          have hml : (acc.map DAGResStep.clause).length = acc.length := List.length_map _
          refine ⟨acc.length + (ss.length - 1), by rw [List.length_append]; omega, ?_⟩
          dsimp only
          rw [List.map_append, List.getElem?_append_right (hml ▸ Nat.le_add_right _ _), hml,
            Nat.add_sub_cancel_left, List.getElem?_map,
            List.getElem?_eq_getElem (Nat.sub_lt hpos Nat.one_pos), Option.map_some,
            ← List.getLast_eq_getElem hne]
          exact congrArg some (hsp.2.2.2 hne)
        · obtain ⟨j, hjlt, hget⟩ := tailRec.2.2.2.2 c hmem
          refine ⟨j, lt_of_lt_of_le hjlt (by rw [List.length_append]; exact Nat.le_add_right _ _), ?_⟩
          dsimp only at hget ⊢
          rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact hjlt)]
          exact hget

private noncomputable def liftRightDAGStep {n₁ n₂ : Nat} (_G : CNF n₂) (off : Nat)
    (findIdx : Clause n₂ → Nat) : DAGResStep n₂ → DAGResStep (n₁ + n₂)
  | .axiomClause c₂ => .weaken (findIdx c₂) (liftClauseRight n₁ c₂)
  | .weaken idx c => .weaken (off + idx) (liftClauseRight n₁ c)
  | .resolve v iL iR c => .resolve (v.natAdd n₁) (off + iL) (off + iR) (liftClauseRight n₁ c)

@[simp] private theorem liftRightDAGStep_clause {n₁ n₂ : Nat} (G : CNF n₂) (off : Nat)
    (findIdx : Clause n₂ → Nat) (s : DAGResStep n₂) :
    (liftRightDAGStep (n₁ := n₁) G off findIdx s).clause = liftClauseRight n₁ s.clause := by
  cases s <;> rfl

private theorem liftRightLit_mem {n₁ n₂ : Nat} {l : Lit n₂} {c : Clause n₂} (hl : l ∈ c) :
    liftLitRight n₁ l ∈ liftClauseRight n₁ c := List.mem_map.mpr ⟨l, hl, rfl⟩

private theorem liftRightDAGStep_isValid {n₁ n₂ : Nat} {F : CNF n₁} {G : CNF n₂}
    (off : Nat) (findIdx : Clause n₂ → Nat)
    (prev : List (Clause n₂)) (ext : List (Clause (n₁ + n₂)))
    (hcov : ∀ c₂ ∈ G, ext[findIdx c₂]? = some (liftClauseRight n₁ c₂))
    (hext : ∀ i (hi : i < prev.length), ext[off + i]? = some (liftClauseRight n₁ prev[i]))
    {s : DAGResStep n₂} (hs : s.isValid G prev = true) :
    (liftRightDAGStep G off findIdx s).isValid (disjProdCNF F G) ext = true := by
  cases s with
  | axiomClause c₂ =>
      dsimp only [liftRightDAGStep, DAGResStep.isValid]
      rw [hcov c₂ (of_decide_eq_true hs)]
      exact List.all_eq_true.mpr fun x hx => decide_eq_true hx
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hs
      rcases hget : prev[idx]? with _ | c₀
      · rw [hget] at hs; cases hs
      · rw [hget] at hs
        have he := hext idx (List.getElem?_eq_some_iff.mp hget).1
        rw [(List.getElem?_eq_some_iff.mp hget).2] at he
        dsimp only [liftRightDAGStep, DAGResStep.isValid]; rw [he]
        refine List.all_eq_true.mpr fun x hx => decide_eq_true ?_
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        exact liftRightLit_mem (of_decide_eq_true (List.all_eq_true.mp hs l hl))
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hs
      rcases hL : prev[iL]? with _ | cL
      · rw [hL] at hs; cases hs
      · rcases hR : prev[iR]? with _ | cR
        · rw [hL, hR] at hs; cases hs
        · rw [hL, hR] at hs
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hs
          obtain ⟨⟨⟨hvT, hvF⟩, hsubL⟩, hsubR⟩ := hs
          have heL := hext iL (List.getElem?_eq_some_iff.mp hL).1
          have heR := hext iR (List.getElem?_eq_some_iff.mp hR).1
          rw [(List.getElem?_eq_some_iff.mp hL).2] at heL
          rw [(List.getElem?_eq_some_iff.mp hR).2] at heR
          dsimp only [liftRightDAGStep, DAGResStep.isValid]; rw [heL, heR]
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          refine ⟨⟨⟨liftRightLit_mem hvT, liftRightLit_mem hvF⟩, fun x hx => ?_⟩, fun x hx => ?_⟩
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
            exact (hsubL l hl).elim (fun h => Or.inl (congrArg (liftLitRight n₁) h))
              (fun h => Or.inr (liftRightLit_mem h))
          · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
            exact (hsubR l hl).elim (fun h => Or.inl (congrArg (liftLitRight n₁) h))
              (fun h => Or.inr (liftRightLit_mem h))

/-- **`Lemma 7.2` (Papamakarios §7, Disjoint-Variable `DAGRes` Simulation, `[PM23-E4]`):**
Given `pf₁ : DAGResProof F` and `pf₂ : DAGResProof G` over disjoint variables, there exists
`π : DAGResProof (disjProdCNF F G)` of width at most `max (pf₁.width + cnfWidth G) pf₂.width`
and size at most `G.length * pf₁.size + pf₂.size`. -/
theorem pm23_lem7_2_dagRes_disjProd {n₁ n₂ : Nat} {F : CNF n₁} {G : CNF n₂}
    (pf₁ : DAGResProof F) (pf₂ : DAGResProof G) :
    ∃ π : DAGResProof (disjProdCNF F G),
      π.width ≤ max (pf₁.width + cnfWidth G) pf₂.width ∧
      π.size ≤ G.length * pf₁.size + pf₂.size := by
  classical
  obtain ⟨prefSteps, hprefV, hprefLen, hprefW, hprefCov⟩ := compileLeftOverG pf₁ G (fun _ hc => hc)
  let off := prefSteps.length
  let findIdx : Clause n₂ → Nat := fun c₂ => if h : c₂ ∈ G then Classical.choose (hprefCov c₂ h) else 0
  have hfind : ∀ c₂ ∈ G, findIdx c₂ < off := fun c₂ hc₂ => by
    dsimp only [findIdx]; simp only [hc₂, ↓reduceDIte]; exact (Classical.choose_spec (hprefCov c₂ hc₂)).1
  let prefCl := prefSteps.map DAGResStep.clause
  have hcov : ∀ c₂ ∈ G, prefCl[findIdx c₂]? = some (liftClauseRight n₁ c₂) := by
    intro c₂ hc₂; dsimp only [findIdx, prefCl]; simp only [hc₂, ↓reduceDIte]
    exact (Classical.choose_spec (hprefCov c₂ hc₂)).2
  let ss₂ := pf₂.steps.map (liftRightDAGStep (n₁ := n₁) G off findIdx)
  have hgen : ∀ (steps : List (DAGResStep n₂)) (prev : List (Clause n₂))
      (ext : List (Clause (n₁ + n₂))), ext.length = off + prev.length →
      (∀ c₂ ∈ G, ext[findIdx c₂]? = some (liftClauseRight n₁ c₂)) →
      (∀ i (hi : i < prev.length), ext[off + i]? = some (liftClauseRight n₁ prev[i])) →
      dagStepsValid G prev steps = true →
      dagStepsValid (disjProdCNF F G) ext (steps.map (liftRightDAGStep G off findIdx)) = true := by
    intro steps; induction steps with
    | nil => intro _ _ _ _ _ _; rfl
    | cons s ts ih =>
        intro prev ext hlen hcov' hext' hv
        simp only [dagStepsValid, Bool.and_eq_true, List.map_cons] at hv ⊢
        refine ⟨liftRightDAGStep_isValid off findIdx prev ext hcov' hext' hv.1, ?_⟩
        rw [liftRightDAGStep_clause]
        refine ih (prev ++ [s.clause]) (ext ++ [liftClauseRight n₁ s.clause])
          (by simp [hlen, Nat.add_assoc]) (fun c₂ hc₂ => ?_) (fun i hi => ?_) hv.2
        · rw [List.getElem?_append_left (by have := hfind c₂ hc₂; omega)]; exact hcov' c₂ hc₂
        · rw [List.length_append, List.length_singleton] at hi
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | heq
          · rw [List.getElem?_append_left (by omega), List.getElem_append_left hlt]; exact hext' i hlt
          · subst heq; rw [← hlen]; simp
  have hvAll : dagStepsValid (disjProdCNF F G) [] (prefSteps ++ ss₂) = true := by
    rw [dagStepsValid_append_pm, List.nil_append]
    exact (Bool.and_eq_true _ _).mpr ⟨hprefV, hgen pf₂.steps [] (prefSteps.map DAGResStep.clause)
      (by simp [off]) hcov (fun _ hi => by cases hi) pf₂.valid⟩
  have hss2_ne : ss₂ ≠ [] := fun h => pf₂.nonempty (List.eq_nil_of_map_eq_nil h)
  have hneAll : prefSteps ++ ss₂ ≠ [] := List.append_ne_nil_of_right_ne_nil prefSteps hss2_ne
  have hlastAll : ((prefSteps ++ ss₂).getLast hneAll).clause = [] := by
    rw [List.getLast_append_of_ne_nil _ hss2_ne]; dsimp only [ss₂]
    rw [List.getLast_map, liftRightDAGStep_clause, pf₂.last_nil]; rfl
  refine ⟨⟨prefSteps ++ ss₂, hvAll, hneAll, hlastAll⟩, ?_, ?_⟩
  · dsimp only [DAGResProof.width]; rw [dagStepsWidth_append_pm]
    refine Nat.max_le.mpr ⟨le_trans hprefW (Nat.le_max_left _ _),
      le_trans (dagStepsWidth_le_of_all fun s hs => ?_) (Nat.le_max_right _ _)⟩
    obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs; rw [liftRightDAGStep_clause]
    exact le_trans (clauseWidth_liftClauseRight s₀.clause) (clauseWidth_le_dagStepsWidth hs₀)
  · dsimp only [DAGResProof.size]; rw [List.length_append, hprefLen, List.length_map]

private theorem pm23_lem7_2_dagRes_disjPow_aux {n₀ : Nat} {F : CNF n₀}
    (hF_pos : 1 ≤ F.length) (pf : DAGResProof F) :
    ∀ m : Nat, 1 ≤ m →
      ∃ πm : DAGResProof (disjPowCNF F m),
        πm.width ≤ pf.width + (m - 1) * cnfWidth F ∧
        πm.size ≤ m * F.length ^ (m - 1) * pf.size
  | 0, hm => by omega
  | 1, _ => ⟨pf, by simp [disjPowCNF], by simp [disjPowCNF]⟩
  | k' + 2, _ => by
      obtain ⟨π_tail, hw_tail, hs_tail⟩ := pm23_lem7_2_dagRes_disjPow_aux hF_pos pf (k' + 1) (by omega)
      obtain ⟨πm, hwm, hsm⟩ := pm23_lem7_2_dagRes_disjProd pf π_tail
      refine ⟨πm, ?_, ?_⟩
      · have hcw : cnfWidth (disjPowCNF F (k' + 1)) ≤ (k' + 1) * cnfWidth F := disjPowCNF_cnfWidth_le F
        have hw1 : pf.width + cnfWidth (disjPowCNF F (k' + 1)) ≤ pf.width + (k' + 1) * cnfWidth F := by omega
        have hw2 : (k' + 1 - 1) * cnfWidth F ≤ (k' + 1) * cnfWidth F :=
          Nat.mul_le_mul_right _ (by omega)
        exact le_trans hwm (Nat.max_le.mpr ⟨hw1, le_trans hw_tail (Nat.add_le_add_left hw2 _)⟩)
      · have hlen := disjPowCNF_length (by omega : 1 ≤ k' + 1) F
        have hpow_le := Nat.pow_le_pow_right hF_pos (Nat.le_succ k')
        calc πm.size ≤ (disjPowCNF F (k' + 1)).length * pf.size + π_tail.size := hsm
          _ ≤ F.length ^ (k' + 1) * pf.size + (k' + 1) * F.length ^ k' * pf.size := by
                rw [hlen]; exact Nat.add_le_add_left hs_tail _
          _ ≤ F.length ^ (k' + 1) * pf.size + (k' + 1) * F.length ^ (k' + 1) * pf.size := by gcongr
          _ = (k' + 2) * F.length ^ (k' + 2 - 1) * pf.size := by
                have : k' + 2 - 1 = k' + 1 := rfl; rw [this]; ring

/-- Iterated `Lemma 7.2` on `disjPowCNF F m` (`m ≥ 1`):
from `pf : DAGResProof F`, constructs `πm : DAGResProof (disjPowCNF F m)` with
`πm.width ≤ pf.width + (m - 1) * cnfWidth F` and `πm.size ≤ m * F.length ^ (m - 1) * pf.size`. -/
theorem pm23_lem7_2_dagRes_disjPow {n₀ m : Nat} {F : CNF n₀} (hm : 1 ≤ m) (pf : DAGResProof F) :
    ∃ πm : DAGResProof (disjPowCNF F m),
      πm.width ≤ pf.width + (m - 1) * cnfWidth F ∧
      πm.size ≤ m * F.length ^ (m - 1) * pf.size := by
  have hF_pos : 1 ≤ F.length := by
    cases h : F with
    | nil => have hu := dagRes_sound pf (fun _ => false); rw [h] at hu; cases hu
    | cons _ _ => simp
  exact pm23_lem7_2_dagRes_disjPow_aux hF_pos pf m hm

/-- Concrete `[PM23-E4]` witness explaining the `W(G)` overhead in Lemma 7.2:
for `F = [[x₀], [¬x₀]]` and `G = [[x₁], [¬x₁]]`, `W_R(F) = 1` and `W_R(G) = 1`, yet every
`DAGRes` refutation of `disjProdCNF F G` must download a width-`2` axiom clause and hence has
width `≥ 2 = W_R(F) + W(G) > max (W_R F) (W_R G) = 1`. -/
theorem pm23_e4_dagRes_disjProd_width_witness :
    let F : CNF 1 := [[⟨0, true⟩], [⟨0, false⟩]]
    let G : CNF 1 := [[⟨0, true⟩], [⟨0, false⟩]]
    ∃ pf₁ : DAGResProof F, pf₁.width = 1 ∧
      ∀ π : DAGResProof (disjProdCNF F G), 2 ≤ π.width := by
  let F : CNF 1 := [[⟨0, true⟩], [⟨0, false⟩]]
  let G : CNF 1 := [[⟨0, true⟩], [⟨0, false⟩]]
  let pf₁ : DAGResProof F :=
    { steps := [.axiomClause [⟨0, true⟩], .axiomClause [⟨0, false⟩], .resolve 0 0 1 []]
      valid := by decide, nonempty := by decide, last_nil := by decide }
  refine ⟨pf₁, by decide, fun π => ?_⟩
  cases h : π.steps with
  | nil => exact False.elim (π.nonempty h)
  | cons s0 ts =>
      have hv0 := ((Bool.and_eq_true _ _).mp (by have := π.valid; rw [h, dagStepsValid] at this; exact this)).1
      have hw0 := clauseWidth_le_dagStepsWidth (h ▸ List.mem_cons_self)
      cases hs0 : s0 with
      | axiomClause c =>
          rw [hs0, DAGResStep.isValid, decide_eq_true_eq] at hv0; rw [hs0, DAGResStep.clause] at hw0
          obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_disjProdCNF_iff.mp hv0
          rcases List.mem_cons.mp hc₁ with rfl | hc1'
          · rcases List.mem_cons.mp hc₂ with rfl | hc2'
            · exact le_trans (by decide : 2 ≤ clauseWidth (disjProdClause _ _)) hw0
            · rcases List.mem_singleton.mp hc2' with rfl
              exact le_trans (by decide : 2 ≤ clauseWidth (disjProdClause _ _)) hw0
          · rcases List.mem_singleton.mp hc1' with rfl
            rcases List.mem_cons.mp hc₂ with rfl | hc2'
            · exact le_trans (by decide : 2 ≤ clauseWidth (disjProdClause _ _)) hw0
            · rcases List.mem_singleton.mp hc2' with rfl
              exact le_trans (by decide : 2 ≤ clauseWidth (disjProdClause _ _)) hw0
      | weaken _ _ => rw [hs0, DAGResStep.isValid] at hv0; simp at hv0
      | resolve _ _ _ _ => rw [hs0, DAGResStep.isValid] at hv0; simp at hv0

/-! ## Section 2: Truth-Tree `DAGRes` UB & Quadratic `W_R` vs `W_{LK⁻}` Separation (Theorem 7.1) -/

private def antiPrefix {n : Nat} (k : Nat) (hk : k ≤ n) (f : Fin k → Bool) : Clause n :=
  (List.finRange k).map fun i => ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩, !(f i)⟩

private theorem clauseWidth_antiPrefix {n k : Nat} (hk : k ≤ n) (f : Fin k → Bool) :
    clauseWidth (antiPrefix k hk f) ≤ k :=
  le_trans (clauseWidth_le_length _) (by simp [antiPrefix])

private theorem mem_antiPrefix_iff {n k : Nat} (hk : k ≤ n) (f : Fin k → Bool) (l : Lit n) :
    l ∈ antiPrefix k hk f ↔ ∃ h : l.var.val < k, l.sign = !(f ⟨l.var.val, h⟩) := by
  dsimp only [antiPrefix]; rw [List.mem_map]; constructor
  · rintro ⟨i, _, heq⟩
    have hv : l.var.val = i.val := by simpa using (congrArg (fun x : Lit n => x.var.val) heq).symm
    have hs : l.sign = !(f i) := by simpa using (congrArg Lit.sign heq).symm
    have hlt : l.var.val < k := hv ▸ i.isLt
    have hfe : f i = f ⟨l.var.val, hlt⟩ := congrArg f (Fin.ext hv.symm)
    exact ⟨hlt, hs.trans (congrArg Bool.not hfe)⟩
  · rintro ⟨hlt, hs⟩
    refine ⟨⟨l.var.val, hlt⟩, List.mem_finRange _, ?_⟩
    rcases l with ⟨⟨v, _⟩, s⟩; dsimp only at hs ⊢; simp only [Lit.mk.injEq, true_and]; exact hs.symm

private def extendBool {k : Nat} (f : Fin k → Bool) (b : Bool) : Fin (k + 1) → Bool :=
  fun i => if h : i.val < k then f ⟨i.val, h⟩ else b

private theorem extendBool_castSucc {k : Nat} (f : Fin k → Bool) (b : Bool) (i : Fin k) :
    extendBool f b ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ = f i := by dsimp only [extendBool]; simp [i.isLt]

private theorem extendBool_last {k : Nat} (f : Fin k → Bool) (b : Bool) :
    extendBool f b ⟨k, Nat.lt_succ_self k⟩ = b := by dsimp only [extendBool]; simp

private theorem antiPrefix_find_false {n k : Nat} (hk : k = n) (cnf : CNF n)
    (hunsat : cnf.Unsatisfiable) (f : Fin k → Bool) :
    let f' : Assignment n := fun i => f ⟨i.val, hk.symm ▸ i.isLt⟩
    let c := (cnf.find? fun cl => !(cl.eval f')).getD []
    c ∈ cnf ∧ ∀ l ∈ c, l ∈ antiPrefix k (le_of_eq hk) f := by
  intro f' c
  have hf : c ∈ cnf ∧ c.eval f' = false := by
    have hex : ∃ cl ∈ cnf, cl.eval f' = false := by
      by_contra hno
      have hT : cnf.eval f' = true := (CNF.eval_eq_true_iff _ _).mpr fun cl hcl => by
        cases hv : cl.eval f' <;> [exact False.elim (hno ⟨cl, hcl, hv⟩); rfl]
      have hF := hunsat f'; rw [hT] at hF; cases hF
    obtain ⟨cl, hcl, hclf⟩ := hex
    have hsome : (cnf.find? fun x => !(x.eval f')).isSome = true :=
      List.find?_isSome.mpr ⟨cl, hcl, by simp [hclf]⟩
    cases hf' : cnf.find? (fun x => !(x.eval f')) with
    | none => rw [hf'] at hsome; cases hsome
    | some c₀ =>
        have hce : c = c₀ := by dsimp only [c]; rw [hf']; rfl
        rw [hce]; exact ⟨List.mem_of_find?_eq_some hf', by simpa using List.find?_some hf'⟩
  refine ⟨hf.1, fun l hl => (mem_antiPrefix_iff (le_of_eq hk) f l).mpr ?_⟩
  have hlF : l.eval f' = false := by
    by_contra hnt
    have hlt : l.eval f' = true := Bool.eq_true_of_not_eq_false hnt
    have hct := (Clause.eval_eq_true_iff c f').mpr ⟨l, hl, hlt⟩
    rw [hf.2] at hct; cases hct
  refine ⟨hk.symm ▸ l.var.isLt, ?_⟩
  dsimp only [Lit.eval] at hlF
  cases hfv : f' l.var <;> cases hls : l.sign <;> simp [hfv, hls] at hlF ⊢ <;>
    simpa [f'] using hfv

private theorem antiPrefix_extend_sub {n k : Nat} (hk1 : k + 1 ≤ n) (f : Fin k → Bool) (b : Bool) :
    ∀ l ∈ antiPrefix (k + 1) hk1 (extendBool f b),
      l = ⟨⟨k, by omega⟩, !b⟩ ∨ l ∈ antiPrefix k (by omega) f := by
  intro l hl
  obtain ⟨hlt, hls⟩ := (mem_antiPrefix_iff hk1 (extendBool f b) l).mp hl
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hltk | heqk
  · right; rw [mem_antiPrefix_iff]
    exact ⟨hltk, hls.trans (by rw [extendBool_castSucc f b ⟨l.var.val, hltk⟩])⟩
  · left; rcases l with ⟨⟨vv, _⟩, ls⟩; dsimp only at heqk hls ⊢
    have hki : (⟨vv, hlt⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext heqk
    rw [hki, extendBool_last] at hls; subst heqk hls; rfl

private def truthTreeSteps {n : Nat} (cnf : CNF n) :
    (d k : Nat) → (Fin k → Bool) → Nat → List (DAGResStep n)
  | 0, k, f, prevLen =>
      if hk : k = n then
        let f' : Assignment n := fun i => f ⟨i.val, hk.symm ▸ i.isLt⟩
        let c := (cnf.find? fun cl => !(cl.eval f')).getD []
        [.axiomClause c, .weaken prevLen (antiPrefix k (le_of_eq hk) f)]
      else []
  | d + 1, k, f, prevLen =>
      if hkn : k < n then
        let L := truthTreeSteps cnf d (k + 1) (extendBool f false) prevLen
        let R := truthTreeSteps cnf d (k + 1) (extendBool f true) (prevLen + L.length)
        L ++ R ++ [.resolve ⟨k, hkn⟩ (prevLen + (L.length - 1))
          (prevLen + L.length + (R.length - 1)) (antiPrefix k (Nat.le_of_lt hkn) f)]
      else []

private theorem truthTreeSteps_spec {n : Nat} (cnf : CNF n) (hunsat : cnf.Unsatisfiable) :
    ∀ (d k : Nat) (hdk : d + k = n) (f : Fin k → Bool) (prev : List (Clause n)),
      let ss := truthTreeSteps cnf d k f prev.length
      ∃ hne : ss ≠ [],
        ss.length ≤ 3 * 2 ^ d - 1 ∧
        dagStepsWidth ss ≤ n ∧
        dagStepsValid cnf prev ss = true ∧
        (ss.getLast hne).clause = antiPrefix k (by omega) f := by
  intro d; induction d with
  | zero =>
      intro k hdk f prev
      have hk : k = n := by omega
      have hspec := antiPrefix_find_false hk cnf hunsat f
      let f' : Assignment n := fun i => f ⟨i.val, hk.symm ▸ i.isLt⟩
      let c := (cnf.find? fun cl => !(cl.eval f')).getD []
      have hss : truthTreeSteps cnf 0 k f prev.length =
          [.axiomClause c, .weaken prev.length (antiPrefix k (le_of_eq hk) f)] := by
        rw [truthTreeSteps]; split_ifs; rfl
      have hne : truthTreeSteps cnf 0 k f prev.length ≠ [] := by rw [hss]; simp
      refine ⟨hne, ?_, ?_, ?_, ?_⟩
      · rw [hss]; simp
      · rw [hss]; refine dagStepsWidth_le_of_all fun s hs => ?_
        have hcw_a : clauseWidth (antiPrefix k (le_of_eq hk) f) ≤ n :=
          le_trans (clauseWidth_antiPrefix (le_of_eq hk) f) (le_of_eq hk)
        have hcw_c : clauseWidth c ≤ n := le_trans (clauseWidth_subset_le hspec.2) hcw_a
        rcases List.mem_cons.mp hs with rfl | hs'
        · exact hcw_c
        · rw [List.mem_singleton.mp hs']; exact hcw_a
      · rw [hss]
        simp only [dagStepsValid, DAGResStep.isValid, DAGResStep.clause, Bool.and_true]
        rw [decide_eq_true hspec.1, Bool.true_and,
          List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_singleton]
        exact List.all_eq_true.mpr fun l hl => decide_eq_true (hspec.2 l hl)
      · simp only [hss, List.getLast_cons_cons, List.getLast_singleton]; rfl
  | succ d ih =>
      intro k hdk f prev
      have hkn : k < n := by omega
      let L := truthTreeSteps cnf d (k + 1) (extendBool f false) prev.length
      let R := truthTreeSteps cnf d (k + 1) (extendBool f true) (prev.length + L.length)
      let top : DAGResStep n := .resolve ⟨k, hkn⟩ (prev.length + (L.length - 1))
        (prev.length + L.length + (R.length - 1)) (antiPrefix k (Nat.le_of_lt hkn) f)
      have hss : truthTreeSteps cnf (d + 1) k f prev.length = L ++ R ++ [top] := by
        rw [truthTreeSteps]; split_ifs; rfl
      obtain ⟨hL_ne, hL_len, hL_w, hL_val, hL_last⟩ :=
        ih (k + 1) (by omega) (extendBool f false) prev
      have ihR := ih (k + 1) (by omega) (extendBool f true) (prev ++ L.map DAGResStep.clause)
      have hlen_pL : (prev ++ L.map DAGResStep.clause).length = prev.length + L.length := by simp
      rw [hlen_pL] at ihR
      obtain ⟨hR_ne, hR_len, hR_w, hR_val, hR_last⟩ := ihR
      have hne : truthTreeSteps cnf (d + 1) k f prev.length ≠ [] := by rw [hss]; simp
      refine ⟨hne, ?_, ?_, ?_, ?_⟩
      · rw [hss, List.length_append, List.length_append, List.length_singleton]
        have hL_len' : L.length ≤ 3 * 2 ^ d - 1 := hL_len
        have hR_len' : R.length ≤ 3 * 2 ^ d - 1 := hR_len
        have hpow_pos : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 Nat.two_pos
        have hpw : 3 * 2 ^ (d + 1) = 3 * 2 ^ d + 3 * 2 ^ d := by rw [Nat.pow_succ]; omega
        clear * - hL_len' hR_len' hpow_pos hpw; omega
      · rw [hss, dagStepsWidth_append_pm, dagStepsWidth_append_pm]
        refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨hL_w, hR_w⟩, dagStepsWidth_le_of_all fun s hs => ?_⟩
        rw [List.mem_singleton.mp hs]
        exact le_trans (clauseWidth_antiPrefix (Nat.le_of_lt hkn) f) (Nat.le_of_lt hkn)
      · let pAll := prev ++ L.map DAGResStep.clause ++ R.map DAGResStep.clause
        have hL_last' : pAll[prev.length + (L.length - 1)]? =
            some (antiPrefix (k + 1) (by omega) (extendBool f false)) := by
          have hpos := List.length_pos_of_ne_nil hL_ne; dsimp only [pAll]
          have hLl' : L.length - 1 < L.length := Nat.sub_lt hpos Nat.one_pos
          rw [List.append_assoc, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
            List.getElem?_append_left (by rw [List.length_map]; exact hLl'), List.getElem?_map,
            List.getElem?_eq_getElem hLl', Option.map_some, ← List.getLast_eq_getElem hL_ne]
          exact congrArg some hL_last
        have hR_last' : pAll[prev.length + L.length + (R.length - 1)]? =
            some (antiPrefix (k + 1) (by omega) (extendBool f true)) := by
          have hpos := List.length_pos_of_ne_nil hR_ne; dsimp only [pAll]
          have hRl' : R.length - 1 < R.length := Nat.sub_lt hpos Nat.one_pos
          rw [List.getElem?_append_right (by rw [List.length_append, List.length_map]; exact Nat.le_add_right _ _),
            List.length_append, List.length_map,
            Nat.add_sub_cancel_left (prev.length + L.length) _, List.getElem?_map,
            List.getElem?_eq_getElem hRl', Option.map_some, ← List.getLast_eq_getElem hR_ne]
          exact congrArg some hR_last
        have hvTop : top.isValid cnf pAll = true := by
          dsimp only [top, DAGResStep.isValid]; rw [hL_last', hR_last']
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
          exact ⟨⟨⟨(mem_antiPrefix_iff _ _ _).mpr ⟨Nat.lt_succ_self k, by simp [extendBool_last]⟩,
            (mem_antiPrefix_iff _ _ _).mpr ⟨Nat.lt_succ_self k, by simp [extendBool_last]⟩⟩,
            antiPrefix_extend_sub (by omega) f false⟩, antiPrefix_extend_sub (by omega) f true⟩
        rw [hss, dagStepsValid_append_pm, dagStepsValid_append_pm, List.map_append]
        refine (Bool.and_eq_true _ _).mpr ⟨(Bool.and_eq_true _ _).mpr ⟨hL_val, hR_val⟩, ?_⟩
        dsimp only [dagStepsValid]; rw [Bool.and_true, ← List.append_assoc]; exact hvTop
      · simp only [hss, List.getLast_append_singleton]; rfl

/-- Constructive truth-tree `DAGResProof` of any unsatisfiable `cnf : CNF n`, attaining
`width ≤ n` and `size ≤ 3 * 2 ^ n`. -/
theorem worst_case_dagRes_of_unsat {n : Nat} {cnf : CNF n} (hunsat : cnf.Unsatisfiable) :
    ∃ π : DAGResProof cnf, π.width ≤ n ∧ π.size ≤ 3 * 2 ^ n := by
  let f0 : Fin 0 → Bool := fun i => Fin.elim0 i
  obtain ⟨hne, hlen, hw, hval, hlast⟩ := truthTreeSteps_spec cnf hunsat n 0 (Nat.add_zero n) f0 []
  exact ⟨⟨truthTreeSteps cnf n 0 f0 0, hval, hne, hlast⟩,
    hw, Nat.le_trans hlen (Nat.sub_le _ 1)⟩

private theorem pairwiseNegClauses_eval_of_filter_le_one_pm {m : Nat} (a : Assignment m)
    {es : List (Fin m)} (hnd : es.Nodup) (hle : (es.filter a).length ≤ 1) :
    (pairwiseNegClauses es).eval a = true := by
  induction es with
  | nil => rfl
  | cons e₀ es ih =>
      obtain ⟨_, hnd'⟩ := List.nodup_cons.mp hnd
      have hle' : (es.filter a).length ≤ 1 := by
        simp only [List.filter_cons] at hle
        split_ifs at hle
        · rw [List.length_cons] at hle; omega
        · exact hle
      rw [CNF.eval_eq_true_iff]; intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp h1
        rw [Clause.eval_eq_true_iff]
        by_cases ha0 : a e₀ = true
        · have ha1 : a e₁ = false := by
            by_contra ht
            have ht' : a e₁ = true := Bool.eq_true_of_not_eq_false ht
            have hp1 : 1 ≤ (es.filter a).length :=
              List.length_pos_of_mem (List.mem_filter.mpr ⟨he₁, ht'⟩)
            simp only [List.filter_cons, ha0, ↓reduceIte, List.length_cons] at hle; omega
          exact ⟨⟨e₁, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, by simp [Lit.eval, ha1]⟩
        · exact ⟨⟨e₀, false⟩, List.mem_cons_self, by simp [Lit.eval, Bool.eq_false_iff.mpr ha0]⟩
      · exact (CNF.eval_eq_true_iff _ a).mp (ih hnd' hle') c h2

/-- Relational `ValidRowBlockSystem` witness for `graphPHPCNF G` (dropping the `onto` and
`func` axioms of `graphBijectivePHP_validRowBlockSystem` while reusing `GraphBijectiveValid`,
`graphBijective_local_sat`, and `graphBijective_unique_flip_repair`). -/
def graphPHPCNF_validRowBlockSystem {n r cExp : Nat}
    (G : BipartitePHPGraph (n + 1) n) (hspine : HasStaircaseSpine G)
    (hr : r ≤ n) (hexp : IsBoundaryExpander (bipartiteGraphMat G) r cExp) :
    ValidRowBlockSystem G.numEdges (n + 1) n (graphPHPCNF G) where
  Valid := GraphBijectiveValid G
  RowSat := fun i a => GraphPigeonMatched G i a
  mat := bipartiteGraphMat G
  r := r; cExp := cExp; blameDeg := 1; blameCols := fun e => [G.dst e]
  blameDeg_le := fun _ => Nat.le_refl 1; boundary_exp := hexp
  axiom_covered := fun cl hcl => by
    dsimp only [graphPHPCNF] at hcl
    rcases List.mem_append.mp hcl with htot | hinj
    · right; obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      refine ⟨i, fun a _ ha => ?_⟩
      have hmat : GraphPigeonMatched G i a := ha i List.mem_cons_self
      dsimp only [GraphPigeonMatched] at hmat
      cases hf : (G.pigeonEdges i).filter a with
      | nil => rw [hf, List.length_nil] at hmat; omega
      | cons e _ =>
          have he_mem := List.mem_filter.mp (by rw [hf]; exact List.mem_cons_self)
          exact List.any_eq_true.mpr
            ⟨⟨e, true⟩, List.mem_map.mpr ⟨e, he_mem.1, rfl⟩, by simpa [Lit.eval] using he_mem.2⟩
    · left; obtain ⟨j, _, hcl_j⟩ := List.mem_flatMap.mp hinj
      intro a hval _
      exact (CNF.eval_eq_true_iff _ a).mp
        (pairwiseNegClauses_eval_of_filter_le_one_pm a (G.holeEdges_nodup j) (le_of_eq (hval.1 j)))
        cl hcl_j
  local_sat := fun I hnd hlen => graphBijective_local_sat G hspine hr I hnd hlen
  unique_flip_repair := fun I j i₀ hi₀ hA0 huniq a hval ha_other =>
    graphBijective_unique_flip_repair G I j i₀ hi₀ hA0 huniq a hval ha_other

/-- Ben-Sasson–Wigderson `Ω(n)` `DAGRes` width lower bound on `graphPHPCNF (explicitExpanderBipartiteGraph n)`. -/
theorem graphPHPCNF_bsw_width_lb {n : Nat} (hn : 320000 ≤ n) :
    ∀ π : DAGResProof (graphPHPCNF (explicitExpanderBipartiteGraph n)),
      2 * ((n / 160000) / 2 + 1) ≤ π.width := by
  intro π
  let S := graphPHPCNF_validRowBlockSystem (explicitExpanderBipartiteGraph n)
    (explicitExpanderBipartiteGraph_spine n) (Nat.div_le_self n 160000)
    (explicitExpanderBipartiteGraph_boundary_expander hn).2
  have h := bsw_expander_width_lb S (show 2 ≤ n / 160000 by omega) π
  change 2 * ((n / 160000) / 2 + 1) ≤ 1 * π.width at h; omega

/-- Every clause in `pairwiseNegClauses es` has length `2`. -/
theorem pairwiseNegClauses_len_two {n : Nat} (es : List (Fin n)) {c : Clause n}
    (hc : c ∈ pairwiseNegClauses es) : c.length = 2 := by
  induction es with
  | nil => simp [pairwiseNegClauses] at hc
  | cons e₀ es ih =>
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
      · exact ih h2

/-- Empty clause `[]` never occurs in `graphPHPCNF (explicitExpanderBipartiteGraph n)` for `1 ≤ n`. -/
theorem nil_not_mem_explicitExpanderGraphPHPCNF {n : Nat} (hn : 1 ≤ n) :
    [] ∉ graphPHPCNF (explicitExpanderBipartiteGraph n) := by
  let G := explicitExpanderBipartiteGraph n; intro hmem
  rcases List.mem_append.mp hmem with htot | hinj
  · obtain ⟨i, _, heq⟩ := List.mem_map.mp htot
    have hadj : ∃ j : Fin n, G.adj i j = true := by
      by_cases hin : i.val < n
      · exact ⟨⟨i.val, hin⟩, (explicitExpanderBipartiteGraph_spine n ⟨i.val, hin⟩).1⟩
      · have hi_val : i.val = (n - 1) + 1 := by have := i.isLt; omega
        have hieq : (⟨(n - 1) + 1, by omega⟩ : Fin (n + 1)) = i := Fin.ext hi_val.symm
        have hsp := (explicitExpanderBipartiteGraph_spine n ⟨n - 1, by omega⟩).2
        rw [hieq] at hsp
        exact ⟨⟨n - 1, by omega⟩, hsp⟩
    obtain ⟨j, hj⟩ := hadj
    obtain ⟨idx, hlt, he⟩ := List.mem_iff_getElem.mp ((G.mem_edges_iff i j).mpr hj)
    have hne : G.pigeonEdges i ≠ [] :=
      List.ne_nil_of_mem ((G.mem_pigeonEdges_iff i ⟨idx, hlt⟩).mpr (congrArg Prod.fst he))
    exact hne (List.eq_nil_of_map_eq_nil heq)
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hinj
    have hlen := pairwiseNegClauses_len_two (G.holeEdges j) hj; cases hlen

/-- **`Theorem 7.1` on `graphPHPCNF` (`W_R = O(n)` vs `W_{LK⁻} = Ω(n²)`):**
For `n ≥ 1920000` (`F₀ := graphPHPCNF (explicitExpanderBipartiteGraph n)`, `F := disjPowCNF F₀ n`),
`F` is unsatisfiable with width `≤ 10 * n`, yet:
1. There exists a `DAGResProof F` of width `≤ 20 * (n + 1)` (`O(n)`).
2. Every `LKMinusCNFProof F` has width strictly greater than `n * (n / 160000 - 11)` (`Ω(n²)`). -/
theorem pm23_thm7_1_graphPHP_sep (n : Nat) (hn : 1920000 ≤ n) :
    let F₀ := graphPHPCNF (explicitExpanderBipartiteGraph n)
    let F := disjPowCNF F₀ n
    F.Unsatisfiable ∧ cnfWidth F ≤ 10 * n ∧
    (∃ πR : DAGResProof F, πR.width ≤ 20 * (n + 1)) ∧
    (∀ πLK : LKMinusCNFProof F, n * (n / 160000 - 11) < πLK.width) := by
  intro F₀ F; let G := explicitExpanderBipartiteGraph n; have hn32 : 320000 ≤ n := by omega
  have hdeg := explicitExpanderBipartiteGraph_maxDegree n
  have hF₀_uns := (graphPHPCNF_unsat G (Nat.lt_succ_self n)).1
  have hF₀_w : cnfWidth F₀ ≤ 10 := by
    have := (graphOntoPHPCNF_width_le hdeg).1; rwa [show max 10 2 = 10 by decide] at this
  have hnil₀ : [] ∉ F₀ := nil_not_mem_explicitExpanderGraphPHPCNF (by omega)
  have hLK₀ : ∀ π₀ : LKMinusCNFProof F₀, n / 160000 - 11 < π₀.width := fun π₀ => by
    obtain ⟨πR₀, hπR₀⟩ := res_width_sub_cnfWidth_add_one_le_lk_width hnil₀ hF₀_uns π₀
    have hbw := graphPHPCNF_bsw_width_lb hn32 πR₀; omega
  have hW_F : cnfWidth F ≤ 10 * n := by
    have h1 := disjPowCNF_cnfWidth_le (m := n) F₀
    have h2 : n * cnfWidth F₀ ≤ 10 * n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right n hF₀_w
    exact le_trans h1 h2
  refine ⟨disjPowCNF_unsat hF₀_uns, hW_F, ?_,
    pm23_lem7_1_lk_width_disjPow (by omega) (Or.inl (by omega)) hLK₀⟩
  obtain ⟨π₀, hw₀, _⟩ := worst_case_dagRes_of_unsat hF₀_uns
  obtain ⟨πR, hwR, _⟩ := pm23_lem7_2_dagRes_disjPow (by omega : 1 ≤ n) π₀
  have hnum : G.numEdges ≤ 10 * (n + 1) := by have := G.numEdges_le hdeg.1; rw [Nat.mul_comm] at this; exact this
  have hn10 : (n - 1) * cnfWidth F₀ ≤ 10 * n := by
    have h1 : (n - 1) * cnfWidth F₀ ≤ (n - 1) * 10 := Nat.mul_le_mul_left (n - 1) hF₀_w
    have h2 : (n - 1) * 10 ≤ n * 10 := Nat.mul_le_mul_right 10 (Nat.sub_le n 1)
    rw [Nat.mul_comm n 10] at h2; exact le_trans h1 h2
  have hw₀' : π₀.width ≤ G.numEdges := hw₀
  have hwR' : πR.width ≤ π₀.width + (n - 1) * cnfWidth F₀ := hwR
  exact ⟨πR, by clear * - hw₀' hnum hwR' hn10; omega⟩

/-- **`Theorem 7.1` on Literal `n²`-Variable `ABSRW` `Mod_2` (`n²` vars, `W_R = O(n)` vs `W_{LK⁻} = Ω(n²)`):**
For `n ≥ 6644` and an unsatisfiable `b : Fin (2 * n) → Bool`, let `F₀ := f2LinearSystemCNF (explicitExpanderMat n) b`
(`n` vars) and `F := disjPowCNF F₀ n` (`disjPowVars n n = n²` vars). Then:
1. `F` is unsatisfiable with `cnfWidth F ≤ 8 * n`.
2. There exists a `DAGResProof F` of width `≤ 9 * n` (`O(n)`).
3. Every `LKMinusCNFProof F` has width strictly greater than `n * (n / 604 - 10)` (`Ω(n²)`). -/
theorem pm23_thm7_1_absrw_sep (n : Nat) (hn : 6644 ≤ n)
    (b : Fin (2 * n) → Bool) (hU : (f2LinearSystemCNF (explicitExpanderMat n) b).Unsatisfiable) :
    let F₀ := f2LinearSystemCNF (explicitExpanderMat n) b
    let F := disjPowCNF F₀ n
    disjPowVars n n = n * n ∧ F.Unsatisfiable ∧ cnfWidth F ≤ 8 * n ∧
    (∃ πR : DAGResProof F, πR.width ≤ 9 * n) ∧
    (∀ πLK : LKMinusCNFProof F, n * (n / 604 - 10) < πLK.width) := by
  intro F₀ F; have hn48 : 4832 ≤ n := by omega
  have habs := absrw_expander_kConsistency_and_monotone_lb n hn48 b hU
  have hcw8 : cnfWidth F₀ ≤ 8 := habs.1
  have hR_lb : ∀ πR : DAGResProof F₀, 2 * ((n / 604) / 2 + 1) ≤ πR.width := fun πR => by
    by_contra hlt
    exact habs.2.2.2.1 ((hasNarrowWidthRefutation_iff_exists_width_le_of_cnfWidth_le (by omega)).mpr
      ⟨πR, Nat.le_pred_of_lt (Nat.lt_of_not_ge hlt)⟩)
  have hnil₀ : [] ∉ F₀ := fun hmem => by
    have hbw := hR_lb ⟨[.axiomClause []], by simp [dagStepsValid, DAGResStep.isValid, hmem],
      by simp, rfl⟩
    have hw0 : (⟨[.axiomClause []], by simp [dagStepsValid, DAGResStep.isValid, hmem],
      by simp, rfl⟩ : DAGResProof F₀).width = 0 := rfl
    omega
  have hLK₀ : ∀ π₀ : LKMinusCNFProof F₀, n / 604 - 10 < π₀.width := fun π₀ => by
    obtain ⟨πR₀, hπR₀⟩ := res_width_sub_cnfWidth_add_one_le_lk_width hnil₀ hU π₀
    have hbw := hR_lb πR₀; omega
  have hW_F : cnfWidth F ≤ 8 * n := by
    have h1 := disjPowCNF_cnfWidth_le (m := n) F₀
    have h2 : n * cnfWidth F₀ ≤ 8 * n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right n hcw8
    exact le_trans h1 h2
  refine ⟨disjPowVars_eq_mul n n, disjPowCNF_unsat hU, hW_F, ?_,
    pm23_lem7_1_lk_width_disjPow (by omega) (Or.inl (by omega)) hLK₀⟩
  obtain ⟨π₀, hw₀, _⟩ := worst_case_dagRes_of_unsat hU
  obtain ⟨πR, hwR, _⟩ := pm23_lem7_2_dagRes_disjPow (by omega : 1 ≤ n) π₀
  have hn8 : (n - 1) * cnfWidth F₀ ≤ 8 * n := by
    have h1 : (n - 1) * cnfWidth F₀ ≤ (n - 1) * 8 := Nat.mul_le_mul_left (n - 1) hcw8
    have h2 : (n - 1) * 8 ≤ n * 8 := Nat.mul_le_mul_right 8 (Nat.sub_le n 1)
    rw [Nat.mul_comm n 8] at h2; exact le_trans h1 h2
  have hw0' : π₀.width ≤ n := hw₀
  have hwR' : πR.width ≤ π₀.width + (n - 1) * cnfWidth F₀ := hwR
  exact ⟨πR, by clear * - hw0' hwR' hn8; omega⟩

/-! ## Section 3: `k`-Extendibility (`Def 8.1`), Product Closure (`Lem 8.1`), & `Thm 8.1` -/

/-- A single Bonacina–Galesi admissible factor `H_i` on variable domain `dom ⊆ Fin n`
(Papamakarios Definition 8.1): a nonempty set of assignments restricted to a nonempty variable
domain `dom` such that every variable `v ∈ dom` can be flipped inside `H_i`. -/
structure AdmissibleFactor (n : Nat) where
  dom : Finset (Fin n)
  dom_nonempty : dom.Nonempty
  mem : Assignment n → Prop
  local_mem : ∀ a₁ a₂, (∀ v ∈ dom, a₁ v = a₂ v) → mem a₁ → mem a₂
  nonempty : ∃ a, mem a
  flip_val : ∀ a, mem a → ∀ v ∈ dom, ∃ a', mem a' ∧ a' v = !(a v)

/-- Any variable `v ∈ H.dom` of an admissible factor `H` can take either Boolean value `b`. -/
theorem AdmissibleFactor.exists_with_val {n : Nat} (H : AdmissibleFactor n)
    {v : Fin n} (hv : v ∈ H.dom) (b : Bool) : ∃ a : Assignment n, H.mem a ∧ a v = b := by
  obtain ⟨a₀, ha₀⟩ := H.nonempty
  by_cases h : a₀ v = b
  · exact ⟨a₀, ha₀, h⟩
  · obtain ⟨a₁, ha₁, hf⟩ := H.flip_val a₀ ha₀ v hv
    refine ⟨a₁, ha₁, ?_⟩
    cases h0 : a₀ v <;> cases hb : b
    · exact absurd (h0.trans hb.symm) h
    · rw [h0] at hf; exact hf
    · rw [h0] at hf; exact hf
    · exact absurd (h0.trans hb.symm) h

/-- Lift an `AdmissibleFactor n₁` into `Fin (n₁ + n₂)` via `Fin.castAdd n₂`. -/
def liftFactorLeft {n₁ : Nat} (n₂ : Nat) (H : AdmissibleFactor n₁) :
    AdmissibleFactor (n₁ + n₂) where
  dom := H.dom.map ⟨Fin.castAdd n₂, fin_castAdd_inj n₁ n₂⟩
  dom_nonempty := let ⟨v, hv⟩ := H.dom_nonempty; ⟨v.castAdd n₂, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
  mem a := H.mem (leftAssign a)
  local_mem a₁ a₂ hag h :=
    H.local_mem (leftAssign a₁) (leftAssign a₂)
      (fun v hv => hag (v.castAdd n₂) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)) h
  nonempty := let ⟨a, ha⟩ := H.nonempty; ⟨joinAssign a (fun _ => false), by simpa using ha⟩
  flip_val a ha v hv := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨a', ha', hf⟩ := H.flip_val (leftAssign a) ha u hu
    refine ⟨joinAssign a' (rightAssign a), by simpa using ha', ?_⟩
    dsimp only [joinAssign, Fin.castAdd, leftAssign] at hf ⊢; simp [u.isLt, hf]

/-- Lift an `AdmissibleFactor n₂` into `Fin (n₁ + n₂)` via `Fin.natAdd n₁`. -/
def liftFactorRight (n₁ : Nat) {n₂ : Nat} (H : AdmissibleFactor n₂) :
    AdmissibleFactor (n₁ + n₂) where
  dom := H.dom.map ⟨Fin.natAdd n₁, fin_natAdd_inj n₁ n₂⟩
  dom_nonempty := let ⟨v, hv⟩ := H.dom_nonempty; ⟨v.natAdd n₁, Finset.mem_map.mpr ⟨v, hv, rfl⟩⟩
  mem a := H.mem (rightAssign a)
  local_mem a₁ a₂ hag h :=
    H.local_mem (rightAssign a₁) (rightAssign a₂)
      (fun v hv => hag (v.natAdd n₁) (Finset.mem_map.mpr ⟨v, hv, rfl⟩)) h
  nonempty := let ⟨a, ha⟩ := H.nonempty; ⟨joinAssign (fun _ => false) a, by simpa using ha⟩
  flip_val a ha v hv := by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨a', ha', hf⟩ := H.flip_val (rightAssign a) ha u hu
    refine ⟨joinAssign (leftAssign a) a', by simpa using ha', ?_⟩
    change (rightAssign (joinAssign (leftAssign a) a')) u = !((rightAssign a) u)
    rw [rightAssign_joinAssign]; exact hf

/-- **Definition 8.1 (`KExtendible`, Papamakarios §8):**
`cnf` is `k`-extendible iff there is a nonempty family `adm` of pairwise domain-disjoint
factor lists closed under subconfigurations `H' ⊑ H` such that whenever `∥H∥ < k` and `c ∈ cnf`,
there exists `H' ⊒ H` in `adm` forcing `c` satisfied on all assignments matching `H'`. -/
structure KExtendible (n k : Nat) (cnf : CNF n) where
  adm : List (AdmissibleFactor n) → Prop
  empty_adm : adm []
  disjoint_of_adm : ∀ {H}, adm H → H.Pairwise (fun A B => Disjoint A.dom B.dom)
  sub_closed : ∀ {H' H}, adm H → H'.Pairwise (fun A B => Disjoint A.dom B.dom) →
    (∀ A ∈ H', A ∈ H) → adm H'
  extend : ∀ {H}, adm H → H.length < k → ∀ c ∈ cnf,
    ∃ H', adm H' ∧ (∀ A ∈ H, A ∈ H') ∧
      ∀ a : Assignment n, (∀ A ∈ H', A.mem a) → c.eval a = true

private theorem disjoint_liftFactorLeft_liftFactorRight {n₁ n₂ : Nat}
    (A : AdmissibleFactor n₁) (B : AdmissibleFactor n₂) :
    Disjoint (liftFactorLeft n₂ A).dom (liftFactorRight n₁ B).dom := by
  rw [Finset.disjoint_left]; intro v h1 h2
  obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨j, _, heq⟩ := Finset.mem_map.mp h2
  simp only [Function.Embedding.coeFn_mk] at heq
  have hv := congrArg Fin.val heq; simp only [Fin.val_castAdd, Fin.val_natAdd] at hv; omega

private theorem pairwise_disjoint_liftLeft {n₁ n₂ : Nat} {H₁ : List (AdmissibleFactor n₁)}
    (hp : H₁.Pairwise (fun A B => Disjoint A.dom B.dom)) :
    (H₁.map (liftFactorLeft n₂)).Pairwise (fun A B => Disjoint A.dom B.dom) := by
  rw [List.pairwise_map]; refine hp.imp fun {A B} h => ?_; rw [Finset.disjoint_left]; intro v h1 h2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨j, hj, heq⟩ := Finset.mem_map.mp h2
  exact Finset.disjoint_left.mp h hi (fin_castAdd_inj n₁ n₂ heq.symm ▸ hj)

private theorem pairwise_disjoint_liftRight {n₁ n₂ : Nat} {H₂ : List (AdmissibleFactor n₂)}
    (hp : H₂.Pairwise (fun A B => Disjoint A.dom B.dom)) :
    (H₂.map (liftFactorRight n₁)).Pairwise (fun A B => Disjoint A.dom B.dom) := by
  rw [List.pairwise_map]; refine hp.imp fun {A B} h => ?_; rw [Finset.disjoint_left]; intro v h1 h2
  obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h1; obtain ⟨j, hj, heq⟩ := Finset.mem_map.mp h2
  exact Finset.disjoint_left.mp h hi (fin_natAdd_inj n₁ n₂ heq.symm ▸ hj)

private theorem nodup_of_pairwise_disjoint {n : Nat} {H : List (AdmissibleFactor n)}
    (hp : H.Pairwise (fun A B => Disjoint A.dom B.dom)) : H.Nodup := by
  induction H with
  | nil => exact List.nodup_nil
  | cons A ts ih =>
      obtain ⟨hA, hts⟩ := List.pairwise_cons.mp hp
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, ih hts⟩
      obtain ⟨v, hv⟩ := A.dom_nonempty; exact Finset.disjoint_left.mp (hA A hmem) hv hv

/-- **`Lemma 8.1` (Papamakarios §8, `k`-Extendibility Product Closure):**
If `F` is `k₁`-extendible and `G` is `k₂`-extendible over disjoint variables, then
`disjProdCNF F G` is `(k₁ + k₂)`-extendible. -/
theorem pm23_lem8_1_kextendible_disjProd {n₁ n₂ k₁ k₂ : Nat} {F : CNF n₁} {G : CNF n₂}
    (h₁ : Nonempty (KExtendible n₁ k₁ F)) (h₂ : Nonempty (KExtendible n₂ k₂ G)) :
    Nonempty (KExtendible (n₁ + n₂) (k₁ + k₂) (disjProdCNF F G)) := by
  classical
  obtain ⟨ℋ₁⟩ := h₁; obtain ⟨ℋ₂⟩ := h₂
  have mk_pw : ∀ {L₁ : List (AdmissibleFactor n₁)} {L₂ : List (AdmissibleFactor n₂)},
      L₁.Pairwise (fun A B => Disjoint A.dom B.dom) →
      L₂.Pairwise (fun A B => Disjoint A.dom B.dom) →
      (L₁.map (liftFactorLeft n₂) ++ L₂.map (liftFactorRight n₁)).Pairwise
        (fun A B => Disjoint A.dom B.dom) := fun hp1 hp2 => by
    rw [List.pairwise_append]
    refine ⟨pairwise_disjoint_liftLeft hp1, pairwise_disjoint_liftRight hp2, fun A hA B hB => ?_⟩
    obtain ⟨A₀, _, rfl⟩ := List.mem_map.mp hA; obtain ⟨B₀, _, rfl⟩ := List.mem_map.mp hB
    exact disjoint_liftFactorLeft_liftFactorRight A₀ B₀
  refine ⟨{
    adm := fun H => H.Pairwise (fun A B => Disjoint A.dom B.dom) ∧
      ∃ H₁ H₂, ℋ₁.adm H₁ ∧ ℋ₂.adm H₂ ∧
        ∀ A ∈ H, A ∈ H₁.map (liftFactorLeft n₂) ∨ A ∈ H₂.map (liftFactorRight n₁)
    empty_adm := ⟨List.Pairwise.nil, [], [], ℋ₁.empty_adm, ℋ₂.empty_adm, fun _ h => by cases h⟩
    disjoint_of_adm := fun h => h.1
    sub_closed := fun ⟨_, H₁, H₂, h1, h2, hcov⟩ hpw hsub =>
      ⟨hpw, H₁, H₂, h1, h2, fun A hA => hcov A (hsub A hA)⟩
    extend := by
      intro H ⟨_, H₁, H₂, h1, h2, hcov⟩ hlen c hc
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_disjProdCNF_iff.mp hc
      let H₁₀ := H₁.filter fun A => decide (liftFactorLeft n₂ A ∈ H)
      let H₂₀ := H₂.filter fun B => decide (liftFactorRight n₁ B ∈ H)
      have h1₀ := @ℋ₁.sub_closed H₁₀ H₁ h1 ((ℋ₁.disjoint_of_adm h1).filter _)
        fun _ hA => (List.mem_filter.mp hA).1
      have h2₀ := @ℋ₂.sub_closed H₂₀ H₂ h2 ((ℋ₂.disjoint_of_adm h2).filter _)
        fun _ hB => (List.mem_filter.mp hB).1
      have hpwAll := mk_pw (ℋ₁.disjoint_of_adm h1₀) (ℋ₂.disjoint_of_adm h2₀)
      have hsubH : ∀ A ∈ H₁₀.map (liftFactorLeft n₂) ++ H₂₀.map (liftFactorRight n₁), A ∈ H := by
        intro A hA; rcases List.mem_append.mp hA with hL | hR
        · obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hL; exact of_decide_eq_true (List.mem_filter.mp hA₀).2
        · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hR; exact of_decide_eq_true (List.mem_filter.mp hB₀).2
      have hsum_le : H₁₀.length + H₂₀.length ≤ H.length := by
        have hlen1 := nodup_length_le_of_subset_pm _ H (nodup_of_pairwise_disjoint hpwAll) hsubH
        rwa [List.length_append, List.length_map, List.length_map] at hlen1
      have hcov' : ∀ A ∈ H, A ∈ H₁₀.map (liftFactorLeft n₂) ∨ A ∈ H₂₀.map (liftFactorRight n₁) := by
        intro A hA; rcases hcov A hA with hL | hR
        · obtain ⟨A₀, hA₀, rfl⟩ := List.mem_map.mp hL
          exact Or.inl (List.mem_map.mpr ⟨A₀, List.mem_filter.mpr ⟨hA₀, decide_eq_true hA⟩, rfl⟩)
        · obtain ⟨B₀, hB₀, rfl⟩ := List.mem_map.mp hR
          exact Or.inr (List.mem_map.mpr ⟨B₀, List.mem_filter.mpr ⟨hB₀, decide_eq_true hA⟩, rfl⟩)
      by_cases hlt1 : H₁₀.length < k₁
      · obtain ⟨H₁', h1', hsub1, hc1sat⟩ := ℋ₁.extend h1₀ hlt1 c₁ hc₁
        refine ⟨H₁'.map (liftFactorLeft n₂) ++ H₂₀.map (liftFactorRight n₁),
          ⟨mk_pw (ℋ₁.disjoint_of_adm h1') (ℋ₂.disjoint_of_adm h2₀),
            H₁', H₂₀, h1', h2₀, fun _ hA => List.mem_append.mp hA⟩,
          fun A hA => (hcov' A hA).elim
            (fun hL => let ⟨A₀, hA₀, he⟩ := List.mem_map.mp hL
              List.mem_append_left _ (List.mem_map.mpr ⟨A₀, hsub1 A₀ hA₀, he⟩))
            (fun hR => List.mem_append_right _ hR),
          fun a ha => by
            have hc1 := hc1sat (leftAssign a) fun A₀ hA₀ =>
              ha (liftFactorLeft n₂ A₀) (List.mem_append_left _ (List.mem_map.mpr ⟨A₀, hA₀, rfl⟩))
            simp [eval_disjProdClause, hc1]⟩
      · obtain ⟨H₂', h2', hsub2, hc2sat⟩ := ℋ₂.extend h2₀ (by omega) c₂ hc₂
        refine ⟨H₁₀.map (liftFactorLeft n₂) ++ H₂'.map (liftFactorRight n₁),
          ⟨mk_pw (ℋ₁.disjoint_of_adm h1₀) (ℋ₂.disjoint_of_adm h2'),
            H₁₀, H₂', h1₀, h2', fun _ hA => List.mem_append.mp hA⟩,
          fun A hA => (hcov' A hA).elim
            (fun hL => List.mem_append_left _ hL)
            (fun hR => let ⟨B₀, hB₀, he⟩ := List.mem_map.mp hR
              List.mem_append_right _ (List.mem_map.mpr ⟨B₀, hsub2 B₀ hB₀, he⟩)),
          fun a ha => by
            have hc2 := hc2sat (rightAssign a) fun B₀ hB₀ =>
              ha (liftFactorRight n₁ B₀) (List.mem_append_right _ (List.mem_map.mpr ⟨B₀, hB₀, rfl⟩))
            simp [eval_disjProdClause, hc2]⟩
  }⟩

private inductive KBlock (n : Nat) where
  | single (H : AdmissibleFactor n)
  | merged (H₁ H₂ : AdmissibleFactor n) (hdisj : Disjoint H₁.dom H₂.dom)
      (w₁ w₂ : Fin (2 * n)) (hw₁ : twinVarBase w₁ ∈ H₁.dom) (hw₂ : twinVarBase w₂ ∈ H₂.dom)

private def KBlock.dom {n : Nat} : KBlock n → Finset (Fin n)
  | .single H => H.dom | .merged H₁ H₂ _ _ _ _ _ => H₁.dom ∪ H₂.dom

private def KBlock.factors {n : Nat} : KBlock n → List (AdmissibleFactor n)
  | .single H => [H] | .merged H₁ H₂ _ _ _ _ _ => [H₁, H₂]

private def KBlock.sat {n : Nat} : KBlock n → Assignment n → Prop
  | .single H, a => H.mem a
  | .merged H₁ H₂ _ w₁ w₂ _ _, a => H₁.mem a ∧ H₂.mem a ∧
      (a (twinVarBase w₁) = (litForTwinVar w₁).sign ∨ a (twinVarBase w₂) = (litForTwinVar w₂).sign)

private theorem KBlock.sat_of_agree {n : Nat} (B : KBlock n) {a₁ a₂ : Assignment n}
    (hag : ∀ v ∈ B.dom, a₁ v = a₂ v) (hs : B.sat a₁) : B.sat a₂ := by
  cases B with
  | single H => exact H.local_mem a₁ a₂ hag hs
  | merged H₁ H₂ _ w₁ w₂ hw₁ hw₂ =>
      refine ⟨H₁.local_mem a₁ a₂ (fun v hv => hag v (Finset.mem_union_left _ hv)) hs.1,
        H₂.local_mem a₁ a₂ (fun v hv => hag v (Finset.mem_union_right _ hv)) hs.2.1, ?_⟩
      exact hs.2.2.elim (fun h1 => Or.inl ((hag _ (Finset.mem_union_left _ hw₁)) ▸ h1))
        (fun h2 => Or.inr ((hag _ (Finset.mem_union_right _ hw₂)) ▸ h2))

private theorem KBlock.half_containing {n : Nat} (B : KBlock n) {v : Fin n} (hv : v ∈ B.dom) :
    ∃ H : AdmissibleFactor n,
      H ∈ B.factors ∧ H.dom ⊆ B.dom ∧ v ∈ H.dom ∧ ∀ a, B.sat a → H.mem a := by
  cases B with
  | single H => exact ⟨H, List.mem_cons_self, Finset.Subset.refl _, hv, fun _ h => h⟩
  | merged H₁ H₂ _ _ _ _ _ =>
      rcases Finset.mem_union.mp hv with h1 | h2
      · exact ⟨H₁, List.mem_cons_self, Finset.subset_union_left, h1, fun _ h => h.1⟩
      · exact ⟨H₂, List.mem_cons_of_mem _ List.mem_cons_self, Finset.subset_union_right, h2,
          fun _ h => h.2.1⟩

private theorem KBlock.satisfiable {n : Nat} (B : KBlock n) : ∃ a : Assignment n, B.sat a := by
  classical
  cases B with
  | single H => exact H.nonempty
  | merged H₁ H₂ hdisj _ w₂ _ hw₂ =>
      obtain ⟨a₁, ha₁⟩ := H₁.nonempty
      obtain ⟨a₂, ha₂, htw⟩ := H₂.exists_with_val hw₂ (litForTwinVar w₂).sign
      let a : Assignment n := fun v => if v ∈ H₁.dom then a₁ v else a₂ v
      exact ⟨a, H₁.local_mem a₁ a (fun v hv => by simp [a, hv]) ha₁,
        H₂.local_mem a₂ a (fun v hv => by simp [a, Finset.disjoint_right.mp hdisj hv]) ha₂,
        Or.inr (by simp [a, Finset.disjoint_right.mp hdisj hw₂, htw])⟩

private theorem KBlock.exists_sat_fixing {n : Nat} (B : KBlock n) {v : Fin n} (hv : v ∈ B.dom)
    (b : Bool) : ∃ a : Assignment n, B.sat a ∧ a v = b := by
  classical
  cases B with
  | single H => exact H.exists_with_val hv b
  | merged H₁ H₂ hdisj w₁ w₂ hw₁ hw₂ =>
      rcases Finset.mem_union.mp hv with hv1 | hv2
      · obtain ⟨a₁, ha₁, hv1eq⟩ := H₁.exists_with_val hv1 b
        obtain ⟨a₂, ha₂, htw⟩ := H₂.exists_with_val hw₂ (litForTwinVar w₂).sign
        let a : Assignment n := fun u => if u ∈ H₁.dom then a₁ u else a₂ u
        exact ⟨a, ⟨H₁.local_mem a₁ a (fun u hu => by simp [a, hu]) ha₁,
          H₂.local_mem a₂ a (fun u hu => by simp [a, Finset.disjoint_right.mp hdisj hu]) ha₂,
          Or.inr (by simp [a, Finset.disjoint_right.mp hdisj hw₂, htw])⟩, by simp [a, hv1, hv1eq]⟩
      · obtain ⟨a₁, ha₁, htw⟩ := H₁.exists_with_val hw₁ (litForTwinVar w₁).sign
        obtain ⟨a₂, ha₂, hv2eq⟩ := H₂.exists_with_val hv2 b
        let a : Assignment n := fun u => if u ∈ H₁.dom then a₁ u else a₂ u
        exact ⟨a, ⟨H₁.local_mem a₁ a (fun u hu => by simp [a, hu]) ha₁,
          H₂.local_mem a₂ a (fun u hu => by simp [a, Finset.disjoint_right.mp hdisj hu]) ha₂,
          Or.inl (by simp [a, hw₁, htw])⟩, by simp [a, Finset.disjoint_right.mp hdisj hv2, hv2eq]⟩

private structure KConfig {n k : Nat} {cnf : CNF n} (ℋ : KExtendible n k cnf) where
  blocks : List (KBlock n)
  disjoint : blocks.Pairwise (fun A B => Disjoint A.dom B.dom)
  adm : ℋ.adm (blocks.flatMap KBlock.factors)

private def KConfig.satisfies {n k : Nat} {cnf : CNF n} {ℋ : KExtendible n k cnf}
    (D : KConfig ℋ) (a : Assignment n) : Prop := ∀ B ∈ D.blocks, B.sat a

private def KConfig.implies {F : Type} [CommRing F] {n k : Nat} {cnf : CNF n}
    {ℋ : KExtendible n k cnf} (D : KConfig ℋ) (cfg : List (SparsePoly F (2 * n))) : Prop :=
  ∀ a : Assignment n, D.satisfies a → ∀ p ∈ cfg,
    SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F a) = 0

private theorem KConfig.satisfiable {n k : Nat} {cnf : CNF n} {ℋ : KExtendible n k cnf}
    (D : KConfig ℋ) : ∃ a : Assignment n, D.satisfies a := by
  classical
  have hidx_disj : ∀ (b₁ b₂ : Fin D.blocks.length) (v : Fin n),
      v ∈ (D.blocks[b₁]).dom → v ∈ (D.blocks[b₂]).dom → b₁ = b₂ := fun b₁ b₂ v hv₁ hv₂ => by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hlt
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp D.disjoint
        b₁.val b₂.val b₁.isLt b₂.isLt hlt) hv₁ hv₂
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp D.disjoint
        b₂.val b₁.val b₂.isLt b₁.isLt hlt) hv₂ hv₁
  let blkA : Fin D.blocks.length → Assignment n := fun bi => Classical.choose (D.blocks[bi]).satisfiable
  have hblkA : ∀ bi : Fin D.blocks.length, (D.blocks[bi]).sat (blkA bi) :=
    fun bi => Classical.choose_spec (D.blocks[bi]).satisfiable
  let a : Assignment n := fun v =>
    if hex : ∃ bi : Fin D.blocks.length, v ∈ (D.blocks[bi]).dom then blkA (Classical.choose hex) v else false
  refine ⟨a, fun B hB => ?_⟩
  obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hB; let bi : Fin D.blocks.length := ⟨idx, hlt⟩
  apply (D.blocks[bi]).sat_of_agree _ (hblkA bi); intro v hv
  have hex : ∃ bj : Fin D.blocks.length, v ∈ (D.blocks[bj]).dom := ⟨bi, hv⟩
  dsimp only [a]; simp only [hex, ↓reduceDIte]
  exact congrArg (fun k => blkA k v) (hidx_disj bi (Classical.choose hex) v hv (Classical.choose_spec hex))

private theorem kblock_factors_pairwise {n : Nat} {bs : List (KBlock n)}
    (hp : bs.Pairwise (fun A B => Disjoint A.dom B.dom)) :
    (bs.flatMap KBlock.factors).Pairwise (fun A B => Disjoint A.dom B.dom) := by
  induction bs with
  | nil => exact List.Pairwise.nil
  | cons B bs ih =>
      obtain ⟨hB, hbs⟩ := List.pairwise_cons.mp hp
      rw [List.flatMap_cons, List.pairwise_append]
      refine ⟨?_, ih hbs, fun A₁ hA₁ A₂ hA₂ => ?_⟩
      · cases B with
        | single H => exact List.pairwise_singleton _ H
        | merged H₁ H₂ hd _ _ _ _ =>
            exact List.pairwise_cons.mpr ⟨fun x hx => by rw [List.mem_singleton.mp hx]; exact hd,
              List.pairwise_singleton _ _⟩
      · obtain ⟨B₂, hB₂, hA₂B⟩ := List.mem_flatMap.mp hA₂
        have hsub1 : A₁.dom ⊆ B.dom := by
          cases B <;> simp only [KBlock.factors, KBlock.dom, List.mem_cons, List.mem_nil_iff, or_false] at hA₁ ⊢
          · subst hA₁; exact Finset.Subset.refl _
          · exact hA₁.elim (fun h => h ▸ Finset.subset_union_left) (fun h => h ▸ Finset.subset_union_right)
        have hsub2 : A₂.dom ⊆ B₂.dom := by
          cases B₂ <;> simp only [KBlock.factors, KBlock.dom, List.mem_cons, List.mem_nil_iff, or_false] at hA₂B ⊢
          · subst hA₂B; exact Finset.Subset.refl _
          · exact hA₂B.elim (fun h => h ▸ Finset.subset_union_left) (fun h => h ▸ Finset.subset_union_right)
        exact ((hB B₂ hB₂).mono_left hsub1).mono_right hsub2

private theorem kblock_max_subset_matching {n : Nat}
    (U : Finset (Fin (2 * n) →₀ Nat)) {m : Nat} (domOf : Fin m → Finset (Fin n)) :
    ∃ (U₁ : Finset (Fin (2 * n) →₀ Nat)) (M₁ : Finset (Fin m))
      (f₁ f₂ : { x // x ∈ U \ U₁ } → Fin m),
      U₁ ⊆ U ∧ M₁.card ≤ 2 * U₁.card ∧
      Function.Injective f₁ ∧ Function.Injective f₂ ∧ (∀ x y, f₁ x ≠ f₂ y) ∧
      (∀ e ∈ U₁, ∀ bi, (∃ w ∈ e.support, twinVarBase w ∈ domOf bi) → bi ∈ M₁) ∧
      ∀ e : { x // x ∈ U \ U₁ },
        (∃ w ∈ e.1.support, twinVarBase w ∈ domOf (f₁ e)) ∧ f₁ e ∉ M₁ ∧
        (∃ w ∈ e.1.support, twinVarBase w ∈ domOf (f₂ e)) ∧ f₂ e ∉ M₁ := by
  classical
  let nbr : (Fin (2 * n) →₀ Nat) → Finset (Fin m) := fun e =>
    Finset.univ.filter fun bi => ∃ w ∈ e.support, twinVarBase w ∈ domOf bi
  let score : Finset (Fin (2 * n) →₀ Nat) → Int := fun A =>
    2 * (A.card : Int) - ((A.biUnion nbr).card : Int)
  obtain ⟨U₁, hU₁_mem, hU₁_max⟩ := Finset.exists_max_image U.powerset score ⟨∅, Finset.empty_mem_powerset U⟩
  have hU₁_sub : U₁ ⊆ U := Finset.mem_powerset.mp hU₁_mem
  have hscore_ge0 : 0 ≤ score U₁ := by
    have h0 := hU₁_max ∅ (Finset.empty_mem_powerset U)
    dsimp only [score] at h0
    simp only [Finset.card_empty, Finset.biUnion_empty, Nat.cast_zero, mul_zero, sub_zero] at h0
    exact h0
  let M₁ := U₁.biUnion nbr; let U₂ := U \ U₁; let M₂ := Finset.univ \ M₁
  have hM₁_le : M₁.card ≤ 2 * U₁.card := by change 0 ≤ 2 * (U₁.card : Int) - (M₁.card : Int) at hscore_ge0; omega
  have hhall : ∀ A ⊆ U₂, 2 * A.card ≤ ((A.biUnion nbr) ∩ M₂).card := fun A hA => by
    have hA_sub : A ⊆ U := fun x hx => (Finset.mem_sdiff.mp (hA hx)).1
    have hdisj_AU : Disjoint U₁ A := Finset.disjoint_right.mpr fun x hx => (Finset.mem_sdiff.mp (hA hx)).2
    have hbi_union : (U₁ ∪ A).biUnion nbr = M₁ ∪ ((A.biUnion nbr) ∩ M₂) := by
      ext bi; simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_inter, M₁, M₂,
        Finset.mem_sdiff, Finset.mem_univ, true_and]; constructor
      · rintro ⟨e, he1 | he2, hbi⟩
        · exact Or.inl ⟨e, he1, hbi⟩
        · by_cases hm : ∃ e' ∈ U₁, bi ∈ nbr e' <;> [exact Or.inl hm; exact Or.inr ⟨⟨e, he2, hbi⟩, hm⟩]
      · rintro (⟨e, he, hbi⟩ | ⟨⟨e, he, hbi⟩, _⟩) <;> [exact ⟨e, Or.inl he, hbi⟩; exact ⟨e, Or.inr he, hbi⟩]
    have hdisj_M : Disjoint M₁ ((A.biUnion nbr) ∩ M₂) :=
      Finset.disjoint_right.mpr fun bi hbi => (Finset.mem_sdiff.mp (Finset.mem_inter.mp hbi).2).2
    have hmax := hU₁_max (U₁ ∪ A) (Finset.mem_powerset.mpr (Finset.union_subset hU₁_sub hA_sub))
    change 2 * ((U₁ ∪ A).card : Int) - (((U₁ ∪ A).biUnion nbr).card : Int) ≤
      2 * (U₁.card : Int) - (M₁.card : Int) at hmax
    rw [Finset.card_union_of_disjoint hdisj_AU, hbi_union, Finset.card_union_of_disjoint hdisj_M] at hmax
    push_cast at hmax; clear * - hmax; omega
  obtain ⟨f₁, f₂, hf₁_inj, hf₂_inj, hf_disj, hf_mem⟩ := exists_two_matching_on_finset U₂ M₂ nbr hhall
  refine ⟨U₁, M₁, f₁, f₂, hU₁_sub, hM₁_le, hf₁_inj, hf₂_inj, hf_disj,
    fun e he bi hw => Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩,
    fun e => ?_⟩
  have h1 := Finset.mem_inter.mp (hf_mem e).1; have h2 := Finset.mem_inter.mp (hf_mem e).2
  exact ⟨(Finset.mem_filter.mp h1.1).2, (Finset.mem_sdiff.mp h1.2).2,
    (Finset.mem_filter.mp h2.1).2, (Finset.mem_sdiff.mp h2.2).2⟩

private noncomputable def kblockMergeConfig {n k : Nat} {cnf : CNF n} {ℋ : KExtendible n k cnf}
    (D : KConfig ℋ) (U₁ : Finset (Fin (2 * n) →₀ Nat)) (M₁ : Finset (Fin D.blocks.length))
    (f₁ f₂ : { x // x ∈ U₁ } → Fin D.blocks.length)
    (hf₁_inj : Function.Injective f₁) (hf₂_inj : Function.Injective f₂)
    (hf_disj : ∀ x y, f₁ x ≠ f₂ y)
    (hf_nin : ∀ e, f₁ e ∉ M₁ ∧ f₂ e ∉ M₁)
    (newBlock : { x // x ∈ U₁ } → KBlock n)
    (H₁Of H₂Of : { x // x ∈ U₁ } → AdmissibleFactor n)
    (hnew : ∀ e, ∃ hd w₁ w₂ hw₁ hw₂, newBlock e = .merged (H₁Of e) (H₂Of e) hd w₁ w₂ hw₁ hw₂)
    (hH₁ : ∀ e, (H₁Of e) ∈ (D.blocks[f₁ e]).factors ∧ (H₁Of e).dom ⊆ (D.blocks[f₁ e]).dom)
    (hH₂ : ∀ e, (H₂Of e) ∈ (D.blocks[f₂ e]).factors ∧ (H₂Of e).dom ⊆ (D.blocks[f₂ e]).dom)
    (hD_idx_disj : ∀ (b₁ b₂ : Fin D.blocks.length) (v : Fin n),
      v ∈ (D.blocks[b₁]).dom → v ∈ (D.blocks[b₂]).dom → b₁ = b₂) :
    KConfig ℋ :=
  let keptBlocks := M₁.toList.map fun bi => D.blocks[bi]
  let addedBlocks := U₁.attach.toList.map newBlock
  have hdisj_all : (keptBlocks ++ addedBlocks).Pairwise (fun A B : KBlock n => Disjoint A.dom B.dom) := by
    rw [List.pairwise_append]; refine ⟨?_, ?_, ?_⟩
    · dsimp only [keptBlocks]; rw [List.pairwise_map]
      exact (Finset.nodup_toList M₁).imp_of_mem fun _ _ hne =>
        Finset.disjoint_left.mpr fun v hv1 hv2 => hne (hD_idx_disj _ _ v hv1 hv2)
    · dsimp only [addedBlocks]; rw [List.pairwise_map]
      refine (Finset.nodup_toList U₁.attach).imp_of_mem fun {e₁ e₂} _ _ hne => ?_
      obtain ⟨hd1, w11, w12, hw11, hw12, hb1⟩ := hnew e₁
      obtain ⟨hd2, w21, w22, hw21, hw22, hb2⟩ := hnew e₂
      rw [hb1, hb2, KBlock.dom, KBlock.dom, Finset.disjoint_left]
      intro v hv1 hv2
      rcases Finset.mem_union.mp hv1 with h1 | h1 <;> rcases Finset.mem_union.mp hv2 with h2 | h2
      · exact hne (hf₁_inj (hD_idx_disj (f₁ e₁) (f₁ e₂) v ((hH₁ e₁).2 h1) ((hH₁ e₂).2 h2)))
      · exact hf_disj e₁ e₂ (hD_idx_disj (f₁ e₁) (f₂ e₂) v ((hH₁ e₁).2 h1) ((hH₂ e₂).2 h2))
      · exact hf_disj e₂ e₁ (hD_idx_disj (f₁ e₂) (f₂ e₁) v ((hH₁ e₂).2 h2) ((hH₂ e₁).2 h1))
      · exact hne (hf₂_inj (hD_idx_disj (f₂ e₁) (f₂ e₂) v ((hH₂ e₁).2 h1) ((hH₂ e₂).2 h2)))
    · intro A hA B hB; obtain ⟨bi, hbi, rfl⟩ := List.mem_map.mp hA; obtain ⟨e, _, rfl⟩ := List.mem_map.mp hB
      have hbi_M₁ := Finset.mem_toList.mp hbi
      obtain ⟨hd, w₁, w₂, hw₁, hw₂, hb⟩ := hnew e
      rw [hb, KBlock.dom, Finset.disjoint_right]; intro v hvB hvA
      rcases Finset.mem_union.mp hvB with h1 | h2
      · exact (hf_nin e).1 (hD_idx_disj (f₁ e) bi v ((hH₁ e).2 h1) hvA ▸ hbi_M₁)
      · exact (hf_nin e).2 (hD_idx_disj (f₂ e) bi v ((hH₂ e).2 h2) hvA ▸ hbi_M₁)
  have hadm_all : ℋ.adm ((keptBlocks ++ addedBlocks).flatMap KBlock.factors) := by
    refine ℋ.sub_closed D.adm (kblock_factors_pairwise hdisj_all) fun A hA => ?_
    obtain ⟨B, hB, hAB⟩ := List.mem_flatMap.mp hA; rcases List.mem_append.mp hB with hk | ha
    · obtain ⟨bi, _, rfl⟩ := List.mem_map.mp hk
      exact List.mem_flatMap.mpr ⟨D.blocks[bi], List.getElem_mem bi.isLt, hAB⟩
    · obtain ⟨e, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨hd, w₁, w₂, hw₁, hw₂, hb⟩ := hnew e; rw [hb, KBlock.factors] at hAB
      rcases List.mem_cons.mp hAB with rfl | hAB'
      · exact List.mem_flatMap.mpr ⟨D.blocks[f₁ e], List.getElem_mem (f₁ e).isLt, (hH₁ e).1⟩
      · rw [List.mem_singleton.mp hAB']
        exact List.mem_flatMap.mpr ⟨D.blocks[f₂ e], List.getElem_mem (f₂ e).isLt, (hH₂ e).1⟩
  ⟨keptBlocks ++ addedBlocks, hdisj_all, hadm_all⟩

private theorem kblock_locality_lemma {F : Type} [Field F] {n k : Nat} {cnf : CNF n}
    {ℋ : KExtendible n k cnf} (D : KConfig ℋ) (cfg : List (SparsePoly F (2 * n)))
    (himp : D.implies cfg) :
    ∃ D' : KConfig ℋ, D'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg ∧ D'.implies cfg := by
  classical
  let U := cfgAllMonos cfg; have hU_le := card_cfgAllMonos_le_cfgPCRMonomialSpace cfg
  obtain ⟨U₁, M₁, f₁, f₂, hU₁_sub, hM₁_le, hf₁_inj, hf₂_inj, hf_disj, hM₁_cov, hf_prop⟩ :=
    kblock_max_subset_matching U (fun bi : Fin D.blocks.length => (D.blocks[bi]).dom)
  let U₂ := U \ U₁
  have hD_idx_disj : ∀ (b₁ b₂ : Fin D.blocks.length) (v : Fin n),
      v ∈ (D.blocks[b₁]).dom → v ∈ (D.blocks[b₂]).dom → b₁ = b₂ := fun b₁ b₂ v hv₁ hv₂ => by
    by_contra hne; rcases Nat.lt_or_gt_of_ne (fun hv => hne (Fin.ext hv)) with hlt | hlt
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp D.disjoint
        b₁.val b₂.val b₁.isLt b₂.isLt hlt) hv₁ hv₂
    · exact Finset.disjoint_left.mp (List.pairwise_iff_getElem.mp D.disjoint
        b₂.val b₁.val b₂.isLt b₁.isLt hlt) hv₂ hv₁
  let w₁Of : (e : { x // x ∈ U₂ }) → { w : Fin (2 * n) // w ∈ e.1.support } :=
    fun e => ⟨Classical.choose (hf_prop e).1, (Classical.choose_spec (hf_prop e).1).1⟩
  let w₂Of : (e : { x // x ∈ U₂ }) → { w : Fin (2 * n) // w ∈ e.1.support } :=
    fun e => ⟨Classical.choose (hf_prop e).2.2.1, (Classical.choose_spec (hf_prop e).2.2.1).1⟩
  have hw₁_in : ∀ e, twinVarBase (w₁Of e).1 ∈ (D.blocks[f₁ e]).dom :=
    fun e => (Classical.choose_spec (hf_prop e).1).2
  have hw₂_in : ∀ e, twinVarBase (w₂Of e).1 ∈ (D.blocks[f₂ e]).dom :=
    fun e => (Classical.choose_spec (hf_prop e).2.2.1).2
  let H₁Of : { x // x ∈ U₂ } → AdmissibleFactor n :=
    fun e => Classical.choose ((D.blocks[f₁ e]).half_containing (hw₁_in e))
  let H₂Of : { x // x ∈ U₂ } → AdmissibleFactor n :=
    fun e => Classical.choose ((D.blocks[f₂ e]).half_containing (hw₂_in e))
  have hH₁_spec := fun e => Classical.choose_spec ((D.blocks[f₁ e]).half_containing (hw₁_in e))
  have hH₂_spec := fun e => Classical.choose_spec ((D.blocks[f₂ e]).half_containing (hw₂_in e))
  let newBlock : { x // x ∈ U₂ } → KBlock n := fun e => .merged (H₁Of e) (H₂Of e)
    (Finset.disjoint_left.mpr fun v hv1 hv2 => hf_disj e e (hD_idx_disj (f₁ e) (f₂ e) v
      ((hH₁_spec e).2.1 hv1) ((hH₂_spec e).2.1 hv2)))
    (w₁Of e).1 (w₂Of e).1 (hH₁_spec e).2.2.1 (hH₂_spec e).2.2.1
  let D' : KConfig ℋ := kblockMergeConfig D U₂ M₁ f₁ f₂ hf₁_inj hf₂_inj hf_disj
    (fun e => ⟨(hf_prop e).2.1, (hf_prop e).2.2.2⟩) newBlock H₁Of H₂Of
    (fun e => ⟨_, (w₁Of e).1, (w₂Of e).1, (hH₁_spec e).2.2.1, (hH₂_spec e).2.2.1, rfl⟩)
    (fun e => ⟨(hH₁_spec e).1, (hH₁_spec e).2.1⟩) (fun e => ⟨(hH₂_spec e).1, (hH₂_spec e).2.1⟩)
    hD_idx_disj
  have hD'_len : D'.blocks.length ≤ 2 * cfgPCRMonomialSpace cfg := by
    have hlen : D'.blocks.length = M₁.card + U₂.card := by
      dsimp only [D', kblockMergeConfig]; simp [Finset.length_toList]
    have hU_sum : U₁.card + U₂.card = U.card := by
      have hcard := Finset.card_sdiff_add_card_inter U U₁
      rw [Finset.inter_eq_right.mpr hU₁_sub] at hcard; dsimp only [U₂]; clear * - hcard; omega
    calc D'.blocks.length = M₁.card + U₂.card := hlen
      _ ≤ 2 * U₁.card + U₂.card := Nat.add_le_add_right hM₁_le _
      _ ≤ 2 * U₁.card + 2 * U₂.card := Nat.add_le_add_left (Nat.le_mul_of_pos_left _ Nat.two_pos) _
      _ = 2 * (U₁.card + U₂.card) := by ring
      _ = 2 * U.card := by rw [hU_sum]
      _ ≤ 2 * cfgPCRMonomialSpace cfg := Nat.mul_le_mul_left 2 hU_le
  refine ⟨D', hD'_len, fun a hD'_sat p hp => ?_⟩
  have ha_M₁ : ∀ bi ∈ M₁, (D.blocks[bi]).sat a := fun bi hbi =>
    hD'_sat _ (List.mem_append_left _ (List.mem_map.mpr ⟨bi, Finset.mem_toList.mpr hbi, rfl⟩))
  have hblk_ex : ∀ bi : Fin D.blocks.length, ∃ w : Assignment n, (D.blocks[bi]).sat w ∧ (bi ∈ M₁ → w = a) ∧
      (∀ e, f₁ e = bi → a (twinVarBase (w₁Of e).1) = (litForTwinVar (w₁Of e).1).sign →
        w (twinVarBase (w₁Of e).1) = a (twinVarBase (w₁Of e).1)) ∧
      (∀ e, f₂ e = bi → a (twinVarBase (w₂Of e).1) = (litForTwinVar (w₂Of e).1).sign →
        w (twinVarBase (w₂Of e).1) = a (twinVarBase (w₂Of e).1)) := fun bi => by
    by_cases hbi_M₁ : bi ∈ M₁
    · exact ⟨a, ha_M₁ bi hbi_M₁, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
    · by_cases hf1 : ∃ e, f₁ e = bi
      · obtain ⟨e₀, he₀⟩ := hf1
        have hw1_bi : twinVarBase (w₁Of e₀).1 ∈ (D.blocks[bi]).dom := by
          rw [congrArg (fun idx => D.blocks[idx]) he₀.symm]; exact hw₁_in e₀
        obtain ⟨w, hwsat, hwfix⟩ := (D.blocks[bi]).exists_sat_fixing hw1_bi (a (twinVarBase (w₁Of e₀).1))
        refine ⟨w, hwsat, fun h => absurd h hbi_M₁,
          fun e he _ => by obtain rfl := hf₁_inj (he.trans he₀.symm); exact hwfix,
          fun e he _ => False.elim (hf_disj e₀ e (he₀.trans he.symm))⟩
      · by_cases hf2 : ∃ e, f₂ e = bi
        · obtain ⟨e₀, he₀⟩ := hf2
          have hw2_bi : twinVarBase (w₂Of e₀).1 ∈ (D.blocks[bi]).dom := by
            rw [congrArg (fun idx => D.blocks[idx]) he₀.symm]; exact hw₂_in e₀
          obtain ⟨w, hwsat, hwfix⟩ := (D.blocks[bi]).exists_sat_fixing hw2_bi (a (twinVarBase (w₂Of e₀).1))
          refine ⟨w, hwsat, fun h => absurd h hbi_M₁,
            fun e he _ => False.elim (hf1 ⟨e, he⟩),
            fun e he _ => by obtain rfl := hf₂_inj (he.trans he₀.symm); exact hwfix⟩
        · obtain ⟨w, hwsat⟩ := (D.blocks[bi]).satisfiable
          exact ⟨w, hwsat, fun h => absurd h hbi_M₁,
            fun e he _ => False.elim (hf1 ⟨e, he⟩), fun e he _ => False.elim (hf2 ⟨e, he⟩)⟩
  let blkA : Fin D.blocks.length → Assignment n := fun bi => Classical.choose (hblk_ex bi)
  have hblk_spec := fun bi => Classical.choose_spec (hblk_ex bi)
  let a' : Assignment n := fun v =>
    if hex : ∃ bi : Fin D.blocks.length, v ∈ (D.blocks[bi]).dom then blkA (Classical.choose hex) v else a v
  have ha'_blk : ∀ (bi : Fin D.blocks.length) (v : Fin n), v ∈ (D.blocks[bi]).dom → a' v = blkA bi v := by
    intro bi v hv; have hex : ∃ bj : Fin D.blocks.length, v ∈ (D.blocks[bj]).dom := ⟨bi, hv⟩
    dsimp only [a']; simp only [hex, ↓reduceDIte]
    exact congrArg (fun k => blkA k v) (hD_idx_disj (Classical.choose hex) bi v (Classical.choose_spec hex) hv)
  have hD_sat' : D.satisfies a' := fun B hB => by
    obtain ⟨idx, hlt, rfl⟩ := List.mem_iff_getElem.mp hB; let bi : Fin D.blocks.length := ⟨idx, hlt⟩
    exact (D.blocks[bi]).sat_of_agree (fun v hv => (ha'_blk bi v hv).symm) (hblk_spec bi).1
  have hp_zero := himp a' hD_sat' p hp; rw [eval_sparsePolyToMvPoly_eq_sum] at hp_zero ⊢; rw [← hp_zero]
  apply Finset.sum_congr rfl; intro e he; congr 1
  have heU : e ∈ U := mem_cfgAllMonos_iff.mpr ⟨p, hp, he⟩
  by_cases heU₁ : e ∈ U₁
  · apply eval_monomial_eq_of_agree_on_baseVars; intro v hv
    dsimp only [monoBaseVars] at hv; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hv
    by_cases hex : ∃ bi : Fin D.blocks.length, twinVarBase w ∈ (D.blocks[bi]).dom
    · obtain ⟨bi, hbi⟩ := hex
      have hbi_M₁ := hM₁_cov e heU₁ bi ⟨w, hw, hbi⟩
      rw [ha'_blk bi _ hbi]; dsimp only [blkA]; rw [(hblk_spec bi).2.1 hbi_M₁]
    · dsimp only [a']; exact (dite_eq_right_iff.mpr fun h => False.elim (hex h)).symm
  · let eSub : { x // x ∈ U₂ } := ⟨e, Finset.mem_sdiff.mpr ⟨heU, heU₁⟩⟩
    have hBe_in : newBlock eSub ∈ D'.blocks :=
      List.mem_append_right _ (List.mem_map.mpr ⟨eSub, Finset.mem_toList.mpr (Finset.mem_attach _ _), rfl⟩)
    rcases (hD'_sat _ hBe_in).2.2 with hk1 | hk2
    · have hk1' : (litForTwinVar (w₁Of eSub).1).eval a = true := by
        dsimp only [Lit.eval]; rw [litForTwinVar_var, hk1]; exact beq_self_eq_true _
      have hag : a' (twinVarBase (w₁Of eSub).1) = a (twinVarBase (w₁Of eSub).1) := by
        rw [ha'_blk (f₁ eSub) _ (hw₁_in eSub)]; dsimp only [blkA]; exact (hblk_spec (f₁ eSub)).2.2.1 eSub rfl hk1
      have hk1'' : (litForTwinVar (w₁Of eSub).1).eval a' = true := by
        dsimp only [Lit.eval]; rw [litForTwinVar_var, hag, hk1]; exact beq_self_eq_true _
      rw [eval_monomial_zero_of_mem_support e _ (w₁Of eSub).2 (pcrBoolAssign_eq_zero_of_litForTwinVar hk1'),
        eval_monomial_zero_of_mem_support e _ (w₁Of eSub).2 (pcrBoolAssign_eq_zero_of_litForTwinVar hk1'')]
    · have hk2' : (litForTwinVar (w₂Of eSub).1).eval a = true := by
        dsimp only [Lit.eval]; rw [litForTwinVar_var, hk2]; exact beq_self_eq_true _
      have hag : a' (twinVarBase (w₂Of eSub).1) = a (twinVarBase (w₂Of eSub).1) := by
        rw [ha'_blk (f₂ eSub) _ (hw₂_in eSub)]; dsimp only [blkA]; exact (hblk_spec (f₂ eSub)).2.2.2 eSub rfl hk2
      have hk2'' : (litForTwinVar (w₂Of eSub).1).eval a' = true := by
        dsimp only [Lit.eval]; rw [litForTwinVar_var, hag, hk2]; exact beq_self_eq_true _
      rw [eval_monomial_zero_of_mem_support e _ (w₂Of eSub).2 (pcrBoolAssign_eq_zero_of_litForTwinVar hk2'),
        eval_monomial_zero_of_mem_support e _ (w₂Of eSub).2 (pcrBoolAssign_eq_zero_of_litForTwinVar hk2'')]

private theorem pcrBoolAssign_sq_sub_pm {F : Type} [CommRing F] {n : Nat}
    (a : Assignment n) (v : Fin (2 * n)) :
    pcrBoolAssign F a v ^ 2 - pcrBoolAssign F a v = 0 := by dsimp only [pcrBoolAssign]; split_ifs <;> ring

private theorem mem_map_getD_of_lt_pm {α : Type} {xs : List α} {keep : List Nat} {d : α}
    (hlt : ∀ i ∈ keep, i < xs.length) {y : α} (hy : y ∈ keep.map fun i => xs.getD i d) : y ∈ xs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hy; have hiLt := hlt i hi
  rw [bbGetD_eq_getElem xs hiLt d]; exact List.getElem_mem hiLt

private theorem eval_pcrStep_append_basic {F : Type} [CommRing F] {n : Nat} {cnf : CNF n}
    (ev : Assignment n) (cfg : List (SparsePoly F (2 * n))) (st : PCRSpaceStep F n)
    (hbasic : st.Valid cnf cfg)
    (hcfg : ∀ p ∈ cfg, SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F ev) = 0)
    (hnonax : ∀ c p, st ≠ .axiomClause c p) (herase : ∀ keep, st ≠ .erase keep) :
    ∀ p ∈ st.next cfg, SparsePoly.evalHom (RingHom.id F) p (pcrBoolAssign F ev) = 0 := by
  have happ : ∀ pNew, st.next cfg = cfg ++ [pNew] →
      SparsePoly.evalHom (RingHom.id F) pNew (pcrBoolAssign F ev) = 0 →
      ∀ q ∈ st.next cfg, SparsePoly.evalHom (RingHom.id F) q (pcrBoolAssign F ev) = 0 := by
    intro pNew hnext hpNew q hq; rw [hnext] at hq
    rcases List.mem_append.mp hq with h1 | h2
    · exact hcfg q h1
    · rw [List.mem_singleton] at h2; subst h2; exact hpNew
  cases st with
  | zeroStep => exact happ [] rfl rfl
  | boolStep v p =>
      refine happ p rfl ?_
      rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hbasic]
      simp only [map_sub, map_pow, MvPolynomial.eval₂Hom_X']; exact pcrBoolAssign_sq_sub_pm ev v
  | twinStep v p =>
      refine happ p rfl ?_
      rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hbasic]
      simp only [map_sub, map_add, map_one, MvPolynomial.eval₂Hom_X']; exact pcrBoolAssign_twin ev v
  | linCombStep c₁ c₂ i j p =>
      refine happ p rfl ?_; obtain ⟨hi, hj, hp⟩ := hbasic
      rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp]
      simp only [map_add, map_mul, MvPolynomial.eval₂Hom_C, eval₂Hom_sparsePolyToMvPoly]
      rw [hcfg _ (List.getElem_mem hi), hcfg _ (List.getElem_mem hj), mul_zero, mul_zero, add_zero]
  | mulVarStep v i p =>
      refine happ p rfl ?_; obtain ⟨hi, hp⟩ := hbasic
      rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp]
      simp only [map_mul, MvPolynomial.eval₂Hom_X', eval₂Hom_sparsePolyToMvPoly]
      rw [hcfg _ (List.getElem_mem hi), mul_zero]
  | erase keep => exact False.elim (herase keep rfl)
  | axiomClause c p => exact False.elim (hnonax c p rfl)

/-- **`Theorem 8.1` (Bonacina–Galesi / Papamakarios §8):**
For EVERY field `[Field F]`, if `cnf` is `k`-extendible (`ℋ : KExtendible n k cnf`), then every
blackboard `PCRSpaceProof F cnf` requires monomial space strictly exceeding `(k + 3) / 4`. -/
theorem pm23_thm8_1_kextendible_pcr_mspace_lb {F : Type} [Field F] {n k : Nat} {cnf : CNF n}
    (ℋ : KExtendible n k cnf) (π : PCRSpaceProof F cnf) :
    (k + 3) / 4 < pcrMonomialSpace π := by
  classical
  have hge1 := one_le_pcrMonomialSpace π
  by_contra hle; have hs_le := Nat.le_of_not_lt hle; have hk_pos : 1 ≤ k := by omega
  have h4 : 4 * (pcrMonomialSpace π - 1) < k := by omega
  have hstep_inv : ∀ (cfg : List (SparsePoly F (2 * n))) (ss : List (PCRSpaceStep F n)) (D : KConfig ℋ),
      pcrSpaceValid cnf cfg ss →
      (∀ m ∈ pcrSpaceTrace cfg ss, cfgPCRMonomialSpace m ≤ pcrMonomialSpace π) →
      D.implies cfg → ∃ D' : KConfig ℋ, D'.implies (pcrSpaceRun cfg ss) := by
    intro cfg ss; induction ss generalizing cfg with
    | nil => intro D _ _ himp; exact ⟨D, himp⟩
    | cons st rest ih =>
        intro D hvalid htrace hDimp; rw [pcrSpaceValid] at hvalid
        have hnext_le : cfgPCRMonomialSpace (st.next cfg) ≤ pcrMonomialSpace π := by
          apply htrace; apply List.mem_cons_of_mem; clear htrace hvalid hDimp ih
          cases rest <;> simp [pcrSpaceTrace]
        have htrace_rest : ∀ m ∈ pcrSpaceTrace (st.next cfg) rest,
            cfgPCRMonomialSpace m ≤ pcrMonomialSpace π := fun m hm => htrace m (List.mem_cons_of_mem _ hm)
        by_cases hax : ∃ c p, st = .axiomClause c p
        · obtain ⟨c, p, rfl⟩ := hax; obtain ⟨hc_mem, hp_eq⟩ := hvalid.1
          obtain ⟨D₀, hD₀len, hD₀imp⟩ := kblock_locality_lemma D cfg hDimp
          change cfgPCRMonomialSpace (cfg ++ [p]) ≤ pcrMonomialSpace π at hnext_le
          by_cases hsat_c : ∀ a : Assignment n, D₀.satisfies a → c.eval a = true
          · refine ih (cfg ++ [p]) D₀ hvalid.2 htrace_rest fun a hsat q hq => ?_
            rcases List.mem_append.mp hq with h1 | h2
            · exact hD₀imp a hsat q h1
            · rw [List.mem_singleton] at h2; subst h2
              rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly, hsat_c a hsat]; rfl
          · have hp_card := card_pcrPolyMonomials_axiomClause c hp_eq
            have hcfg_add : cfgPCRMonomialSpace cfg + 1 = cfgPCRMonomialSpace (cfg ++ [p]) := by
              simp [cfgPCRMonomialSpace, hp_card]
            have hfac_len : (D₀.blocks.flatMap KBlock.factors).length ≤ 2 * D₀.blocks.length := by
              clear * -; induction D₀.blocks with
              | nil => simp
              | cons B bs ihb =>
                  have hB : B.factors.length ≤ 2 := by cases B <;> simp [KBlock.factors]
                  simp only [List.flatMap_cons, List.length_append, List.length_cons] at ihb ⊢; omega
            obtain ⟨H', hH'adm, hH'ext, hH'sat⟩ := ℋ.extend D₀.adm (by omega) c hc_mem
            let newList := H'.filter fun A => decide (A ∉ D₀.blocks.flatMap KBlock.factors)
            let newBlocks : List (KBlock n) := newList.map KBlock.single
            have hdisj_new : newBlocks.Pairwise (fun A B => Disjoint A.dom B.dom) := by
              dsimp only [newBlocks]; rw [List.pairwise_map]; exact ((ℋ.disjoint_of_adm hH'adm).filter _).imp fun h => h
            have hdisj_cross : ∀ B₁ ∈ D₀.blocks, ∀ B₂ ∈ newBlocks, Disjoint B₁.dom B₂.dom := by
              intro B₁ hB₁ B₂ hB₂; obtain ⟨A₂, hA₂, rfl⟩ := List.mem_map.mp hB₂
              obtain ⟨hA₂_H', hA₂_nin⟩ := List.mem_filter.mp hA₂
              have hA₂_nin' := of_decide_eq_true hA₂_nin
              rw [Finset.disjoint_left]; intro v hv1 hv2
              have ⟨A₁, hA₁_mem, hvA₁⟩ : ∃ A₁ ∈ D₀.blocks.flatMap KBlock.factors, v ∈ A₁.dom := by
                cases hB1eq : B₁ with
                | single H => exact ⟨H, List.mem_flatMap.mpr ⟨B₁, hB₁, by simp [hB1eq, KBlock.factors]⟩,
                    by simpa [hB1eq, KBlock.dom] using hv1⟩
                | merged H₁ H₂ _ _ _ _ _ =>
                    rw [hB1eq, KBlock.dom] at hv1
                    exact (Finset.mem_union.mp hv1).elim
                      (fun h => ⟨H₁, List.mem_flatMap.mpr ⟨B₁, hB₁, by simp [hB1eq, KBlock.factors]⟩, h⟩)
                      (fun h => ⟨H₂, List.mem_flatMap.mpr ⟨B₁, hB₁, by simp [hB1eq, KBlock.factors]⟩, h⟩)
              have hne : A₁ ≠ A₂ := fun heq => hA₂_nin' (heq ▸ hA₁_mem)
              have hdisj_of : ∀ {xs : List (AdmissibleFactor n)},
                  xs.Pairwise (fun X Y => Disjoint X.dom Y.dom) →
                  ∀ {X Y}, X ∈ xs → Y ∈ xs → X ≠ Y → Disjoint X.dom Y.dom := by
                intro xs; induction xs with
                | nil => intro _ _ _ h; cases h
                | cons x ys ihys =>
                    intro hp X Y hX hY hxy
                    obtain ⟨hx, hys⟩ := List.pairwise_cons.mp hp
                    rcases List.mem_cons.mp hX with rfl | hX' <;> rcases List.mem_cons.mp hY with rfl | hY'
                    · exact absurd rfl hxy
                    · exact hx Y hY'
                    · exact (hx X hX').symm
                    · exact ihys hys hX' hY' hxy
              exact Finset.disjoint_left.mp
                (hdisj_of (ℋ.disjoint_of_adm hH'adm) (hH'ext A₁ hA₁_mem) hA₂_H' hne) hvA₁ hv2
            have hdisj₁ : (D₀.blocks ++ newBlocks).Pairwise (fun A B => Disjoint A.dom B.dom) := by
              rw [List.pairwise_append]; exact ⟨D₀.disjoint, hdisj_new, hdisj_cross⟩
            have hadm₁ : ℋ.adm ((D₀.blocks ++ newBlocks).flatMap KBlock.factors) := by
              refine ℋ.sub_closed hH'adm (kblock_factors_pairwise hdisj₁) fun A hA => ?_
              rw [List.flatMap_append] at hA; rcases List.mem_append.mp hA with h0 | hn
              · exact hH'ext A h0
              · obtain ⟨B, hB, hAB⟩ := List.mem_flatMap.mp hn
                obtain ⟨A₂, hA₂, rfl⟩ := List.mem_map.mp hB
                simp only [KBlock.factors, List.mem_singleton] at hAB; subst hAB
                exact (List.mem_filter.mp hA₂).1
            refine ih (cfg ++ [p]) ⟨D₀.blocks ++ newBlocks, hdisj₁, hadm₁⟩ hvalid.2 htrace_rest fun a hsat q hq => ?_
            rcases List.mem_append.mp hq with h1 | h2
            · exact hD₀imp a (fun B hB => hsat B (List.mem_append_left _ hB)) q h1
            · rw [List.mem_singleton] at h2; subst h2
              have hallH' : ∀ A ∈ H', A.mem a := fun A hA => by
                by_cases hin : A ∈ D₀.blocks.flatMap KBlock.factors
                · obtain ⟨B, hB, hAB⟩ := List.mem_flatMap.mp hin
                  have hBsat := hsat B (List.mem_append_left _ hB)
                  cases hBeq : B with
                  | single H => rw [hBeq, KBlock.factors, List.mem_singleton] at hAB; subst hAB
                                exact by simpa [hBeq, KBlock.sat] using hBsat
                  | merged H₁ H₂ _ _ _ _ _ =>
                      rw [hBeq, KBlock.factors] at hAB; simp only [hBeq, KBlock.sat] at hBsat
                      rcases List.mem_cons.mp hAB with rfl | hAB'
                      · exact hBsat.1
                      · rw [List.mem_singleton.mp hAB']; exact hBsat.2.1
                · exact hsat _ (List.mem_append_right _ (List.mem_map.mpr
                    ⟨A, List.mem_filter.mpr ⟨hA, decide_eq_true hin⟩, rfl⟩))
              rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_eq,
                eval₂Hom_sparsePolyToMvPoly (RingHom.id F), eval_pcrClausePoly, hH'sat a hallH']; rfl
        · by_cases her : ∃ keep, st = .erase keep
          · obtain ⟨keep, rfl⟩ := her
            exact ih _ D hvalid.2 htrace_rest fun a hsat p hp =>
              hDimp a hsat p (mem_map_getD_of_lt_pm hvalid.1.2 hp)
          · exact ih (st.next cfg) D hvalid.2 htrace_rest fun a hsat q hq =>
              eval_pcrStep_append_basic a cfg st hvalid.1 (hDimp a hsat)
                (fun c p h => hax ⟨c, p, h⟩) (fun k h => her ⟨k, h⟩) q hq
  obtain ⟨D_end, hD_end_imp⟩ := hstep_inv [] π.steps ⟨[], List.Pairwise.nil, ℋ.empty_adm⟩
    π.valid (fun _ hm => cfgPCRMonomialSpace_le_pcrMonomialSpace π hm) (fun _ _ _ h => by cases h)
  obtain ⟨a_end, hsat_end⟩ := D_end.satisfiable
  obtain ⟨p_one, hp_mem, hp_one⟩ := π.derives_one
  have hev := hD_end_imp a_end hsat_end p_one hp_mem
  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F), hp_one, map_one] at hev
  exact one_ne_zero hev

/-! ## Section 4: Explicit `m`-Fold `BGTrackedConfig` Product & `Theorem 8.2` -/

private def prodCoord {L R : Nat} (G : BipartitePHPGraph L R) :
    (m : Nat) → Fin (disjPowVars G.numEdges m) → Fin m × Fin R
  | 0, e => Fin.elim0 e
  | 1, e => (0, G.dst e)
  | m + 2, e =>
      if h : e.val < G.numEdges then (0, G.dst ⟨e.val, h⟩)
      else let hlt_e : e.val < G.numEdges + disjPowVars G.numEdges (m + 1) := e.isLt
           let p := prodCoord G (m + 1) ⟨e.val - G.numEdges, by omega⟩
           (p.1.succ, p.2)

private def prodEvalWorld {L R : Nat} (G : BipartitePHPGraph L R) :
    (m : Nat) → (Fin m × Fin R → Option (Fin L)) → Assignment (disjPowVars G.numEdges m)
  | 0, _, e => Fin.elim0 e
  | 1, ω, e => decide (ω (0, G.dst e) = some (G.src e))
  | m + 2, ω, e =>
      if h : e.val < G.numEdges then decide (ω (0, G.dst ⟨e.val, h⟩) = some (G.src ⟨e.val, h⟩))
      else let hlt_e : e.val < G.numEdges + disjPowVars G.numEdges (m + 1) := e.isLt
           prodEvalWorld G (m + 1) (fun p => ω (p.1.succ, p.2)) ⟨e.val - G.numEdges, by omega⟩

private theorem prodEvalWorld_local {L R : Nat} (G : BipartitePHPGraph L R) :
    ∀ (m : Nat) (ω₁ ω₂ : Fin m × Fin R → Option (Fin L)) (e : Fin (disjPowVars G.numEdges m)),
      ω₁ (prodCoord G m e) = ω₂ (prodCoord G m e) → prodEvalWorld G m ω₁ e = prodEvalWorld G m ω₂ e
  | 0, _, _, e, _ => Fin.elim0 e
  | 1, ω₁, ω₂, e, h => by simp [prodEvalWorld, prodCoord] at h ⊢; rw [h]
  | m + 2, ω₁, ω₂, e, h => by
      dsimp only [prodEvalWorld, prodCoord] at h ⊢
      split_ifs at h ⊢
      · rw [h]
      · exact prodEvalWorld_local G (m + 1) (fun p => ω₁ (p.1.succ, p.2)) (fun p => ω₂ (p.1.succ, p.2)) _ h

private theorem prodExistsBoolWitness {L R : Nat} (G : BipartitePHPGraph L R) :
    ∀ (m : Nat) (e : Fin (disjPowVars G.numEdges m)) (b : Bool),
      ∃ val : Option (Fin L), ∀ ω : Fin m × Fin R → Option (Fin L),
        ω (prodCoord G m e) = val → prodEvalWorld G m ω e = b
  | 0, e, _ => Fin.elim0 e
  | 1, e, b => by
      cases b
      · exact ⟨none, fun ω hω => by
          change decide (ω (0, G.dst e) = some (G.src e)) = false
          change ω (0, G.dst e) = none at hω; rw [hω]; rfl⟩
      · exact ⟨some (G.src e), fun ω hω => by
          change decide (ω (0, G.dst e) = some (G.src e)) = true
          change ω (0, G.dst e) = some (G.src e) at hω; rw [hω]; simp⟩
  | m + 2, e, b => by
      by_cases hlt : e.val < G.numEdges
      · cases b
        · exact ⟨none, fun ω hω => by
            change (if h : e.val < G.numEdges then decide (ω (0, G.dst ⟨e.val, h⟩) = some (G.src ⟨e.val, h⟩))
              else _) = false
            change ω (if h : e.val < G.numEdges then (0, G.dst ⟨e.val, h⟩) else _) = none at hω
            simp only [hlt, ↓reduceDIte] at hω ⊢; rw [hω]; rfl⟩
        · exact ⟨some (G.src ⟨e.val, hlt⟩), fun ω hω => by
            change (if h : e.val < G.numEdges then decide (ω (0, G.dst ⟨e.val, h⟩) = some (G.src ⟨e.val, h⟩))
              else _) = true
            change ω (if h : e.val < G.numEdges then (0, G.dst ⟨e.val, h⟩) else _) =
              some (G.src ⟨e.val, hlt⟩) at hω
            simp only [hlt, ↓reduceDIte] at hω ⊢; rw [hω]; simp⟩
      · have hlt_e : e.val < G.numEdges + disjPowVars G.numEdges (m + 1) := e.isLt
        obtain ⟨val, hval⟩ := prodExistsBoolWitness G (m + 1) ⟨e.val - G.numEdges, by omega⟩ b
        refine ⟨val, fun ω hω => ?_⟩
        change (if h : e.val < G.numEdges then _ else
          prodEvalWorld G (m + 1) (fun p => ω (p.1.succ, p.2)) ⟨e.val - G.numEdges, _⟩) = b
        change ω (if h : e.val < G.numEdges then _ else
          let p := prodCoord G (m + 1) ⟨e.val - G.numEdges, _⟩; (p.1.succ, p.2)) = val at hω
        simp only [hlt, ↓reduceDIte] at hω ⊢
        exact hval (fun p => ω (p.1.succ, p.2)) hω

/-- Hole-indexed product coordinate space for `disjPowCNF (graphPHPCNF G) m`: coordinates are
`Fin m × Fin R` (`m` disjoint copies of the holes), each holding `Option (Fin L)`. -/
def prodBGCoordSpace {L R : Nat} (G : BipartitePHPGraph L R) (m : Nat) :
    BGCoordSpace (disjPowVars G.numEdges m) where
  ι := Fin m × Fin R
  Val := fun _ => Option (Fin L)
  defaultVal := fun _ => none
  coord := prodCoord G m
  evalWorld := prodEvalWorld G m
  evalWorld_local := prodEvalWorld_local G m
  exists_bool_witness := prodExistsBoolWitness G m

private theorem leftAssign_prodEvalWorld {L R : Nat} (G : BipartitePHPGraph L R) (m : Nat)
    (ω : Fin (m + 2) × Fin R → Option (Fin L)) :
    leftAssign (prodEvalWorld G (m + 2) ω) = fun e => decide (ω (0, G.dst e) = some (G.src e)) := by
  funext e; dsimp only [leftAssign, prodEvalWorld, Fin.castAdd]; simp [e.isLt]

private theorem rightAssign_prodEvalWorld {L R : Nat} (G : BipartitePHPGraph L R) (m : Nat)
    (ω : Fin (m + 2) × Fin R → Option (Fin L)) :
    rightAssign (prodEvalWorld G (m + 2) ω) = prodEvalWorld G (m + 1) (fun p => ω (p.1.succ, p.2)) := by
  funext e; dsimp only [rightAssign, prodEvalWorld, Fin.natAdd]
  have hnot : ¬ (G.numEdges + e.val < G.numEdges) := by omega
  simp only [hnot, ↓reduceDIte]; congr 1; exact Fin.ext (by simp)

private theorem leftAssign_prodEvalWorld_bg {L R : Nat} (G : BipartitePHPGraph L R) (m : Nat)
    (ω : BGWorld (prodBGCoordSpace G (m + 2))) :
    leftAssign ((prodBGCoordSpace G (m + 2)).evalWorld ω) =
      (prodBGCoordSpace G 1).evalWorld (fun p => (ω (0, p.2) : Option (Fin L))) := by
  funext e; dsimp only [prodBGCoordSpace, leftAssign, prodEvalWorld, Fin.castAdd]; simp [e.isLt]

private theorem rightAssign_prodEvalWorld_bg {L R : Nat} (G : BipartitePHPGraph L R) (m : Nat)
    (ω : BGWorld (prodBGCoordSpace G (m + 2))) :
    rightAssign ((prodBGCoordSpace G (m + 2)).evalWorld ω) =
      (prodBGCoordSpace G (m + 1)).evalWorld (fun p => ω (p.1.succ, p.2)) :=
  rightAssign_prodEvalWorld G m ω

private theorem prodBG_holeInj_sat {L R : Nat} (G : BipartitePHPGraph L R)
    (ω : Fin 1 × Fin R → Option (Fin L)) {c : Clause G.numEdges}
    (hc : c ∈ graphHoleInjClauses G) : c.eval (prodEvalWorld G 1 ω) = true := by
  have hsame : prodEvalWorld G 1 ω = fun e => decide (ω (0, G.dst e) = some (G.src e)) := rfl
  rw [hsame]; obtain ⟨j, _, hcj⟩ := List.mem_flatMap.mp hc
  have hpair : ∀ (es : List (Fin G.numEdges)), es.Nodup → (∀ e ∈ es, G.dst e = j) →
      ∀ d ∈ pairwiseNegClauses es, d.eval (fun e => decide (ω (0, G.dst e) = some (G.src e))) = true := by
    intro es; induction es with
    | nil => intro _ _ _ h; cases h
    | cons e₀ es ih =>
        intro hnd hdst d hd; obtain ⟨he₀_nin, hes_nd⟩ := List.nodup_cons.mp hnd
        rcases List.mem_append.mp hd with hhead | htail
        · obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp hhead
          have hne : e₀ ≠ e₁ := fun h => he₀_nin (h ▸ he₁)
          have hsrc_ne : G.src e₀ ≠ G.src e₁ := fun hs =>
            hne (G.src_dst_inj hs ((hdst e₀ List.mem_cons_self).trans (hdst e₁ (List.mem_cons_of_mem _ he₁)).symm))
          rw [Clause.eval_eq_true_iff]
          by_cases h0 : ω (0, j) = some (G.src e₀)
          · exact ⟨⟨e₁, false⟩, List.mem_cons_of_mem _ List.mem_cons_self, by
              dsimp only [Lit.eval]; rw [hdst e₁ (List.mem_cons_of_mem _ he₁), h0]; simp [hsrc_ne]⟩
          · exact ⟨⟨e₀, false⟩, List.mem_cons_self, by
              dsimp only [Lit.eval]; rw [hdst e₀ List.mem_cons_self]; simp [h0]⟩
        · exact ih hes_nd (fun e he => hdst e (List.mem_cons_of_mem _ he)) d htail
  exact hpair (G.holeEdges j) (G.holeEdges_nodup j) (fun e he => (G.mem_holeEdges_iff j e).mp he) c hcj

private def prodEncodePair (L m : Nat) (r : Fin m) (i : Fin L) : Fin (m * L) :=
  ⟨r.val * L + i.val, by have := r.isLt; have := i.isLt; nlinarith⟩

private def prodDecodePair (L : Nat) (hL : 0 < L) (m : Nat) (ci : Fin (m * L)) : Fin m × Fin L :=
  (⟨ci.val / L, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq ci.isLt (Nat.mul_comm m L))⟩,
   ⟨ci.val % L, Nat.mod_lt ci.val hL⟩)

private theorem prodDecode_encode {L m : Nat} (hL : 0 < L) (r : Fin m) (i : Fin L) :
    prodDecodePair L hL m (prodEncodePair L m r i) = (r, i) := by
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · dsimp only [prodDecodePair, prodEncodePair]
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt i.isLt, Nat.zero_add]
  · dsimp only [prodDecodePair, prodEncodePair]
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

private theorem prodEncode_decode {L m : Nat} (hL : 0 < L) (ci : Fin (m * L)) :
    prodEncodePair L m (prodDecodePair L hL m ci).1 (prodDecodePair L hL m ci).2 = ci := by
  dsimp only [prodDecodePair, prodEncodePair]; apply Fin.ext
  have hdm := Nat.div_add_mod ci.val L; rw [Nat.mul_comm L _] at hdm; exact hdm

private theorem prodEncode_inj {L m : Nat} (hL : 0 < L) :
    Function.Injective (fun p : Fin m × Fin L => prodEncodePair L m p.1 p.2) := fun p₁ p₂ h => by
  have hd := congrArg (prodDecodePair L hL m) h
  rwa [prodDecode_encode hL p₁.1 p₁.2, prodDecode_encode hL p₂.1 p₂.2] at hd

private def prodInc {L R : Nat} (hL : 0 < L) (G : BipartitePHPGraph L R) (m : Nat)
    (ci : Fin (m * L)) : Finset (Fin m × Fin R) :=
  let p := prodDecodePair L hL m ci
  (graphPigeonNbrs G p.2).image fun j => (p.1, j)

private def sliceEdges {L R : Nat} (hL : 0 < L) (m : Nat) (r : Fin m)
    (E : Finset (Fin (m * L) × (Fin m × Fin R))) : Finset (Fin L × Fin R) :=
  (E.filter fun e => e.2.1 = r).image fun e => ((prodDecodePair L hL m e.1).2, e.2.2)

private theorem mem_sliceEdges_iff {L R : Nat} (hL : 0 < L) (m : Nat) (r : Fin m)
    (E : Finset (Fin (m * L) × (Fin m × Fin R))) (i : Fin L) (j : Fin R)
    (hvalid : ∀ e ∈ E, (prodDecodePair L hL m e.1).1 = e.2.1) :
    (i, j) ∈ sliceEdges hL m r E ↔ (prodEncodePair L m r i, (r, j)) ∈ E := by
  classical
  dsimp only [sliceEdges]; rw [Finset.mem_image]; constructor
  · rintro ⟨⟨ci, ⟨r', j'⟩⟩, hmem, heq⟩; obtain ⟨hE, hr'⟩ := Finset.mem_filter.mp hmem
    dsimp only at hr' heq; subst hr'; have hci_r := hvalid (ci, (r', j')) hE; dsimp only at hci_r
    have hij := Prod.mk.inj heq
    have hci_eq : ci = prodEncodePair L m r' i := by
      have hd := prodEncode_decode hL ci; rw [hci_r, hij.1] at hd; exact hd.symm
    subst hci_eq; simpa [hij.2] using hE
  · intro hmem; refine ⟨(prodEncodePair L m r i, (r, j)), Finset.mem_filter.mpr ⟨hmem, rfl⟩, ?_⟩
    simp [prodDecode_encode]

private theorem card_sliceEdges_eq_filter {L R : Nat} (hL : 0 < L) (m : Nat) (r : Fin m)
    (E : Finset (Fin (m * L) × (Fin m × Fin R)))
    (hvalid : ∀ e ∈ E, (prodDecodePair L hL m e.1).1 = e.2.1) :
    (sliceEdges hL m r E).card = (E.filter fun e => e.2.1 = r).card := by
  dsimp only [sliceEdges]; refine Finset.card_image_of_injOn fun e₁ he₁ e₂ he₂ heq => ?_
  obtain ⟨hE₁, hr₁⟩ := Finset.mem_filter.mp he₁; obtain ⟨hE₂, hr₂⟩ := Finset.mem_filter.mp he₂
  have hp := Prod.mk.inj heq
  have hd1 := prodEncode_decode hL e₁.1; have hd2 := prodEncode_decode hL e₂.1
  rw [hvalid e₁ hE₁, hr₁] at hd1; rw [hvalid e₂ hE₂, hr₂] at hd2
  exact Prod.ext (by rw [← hd1, ← hd2, hp.1]) (Prod.ext (hr₁.trans hr₂.symm) hp.2)

private theorem sum_card_sliceEdges {L R : Nat} (hL : 0 < L) (m : Nat)
    (E : Finset (Fin (m * L) × (Fin m × Fin R)))
    (hvalid : ∀ e ∈ E, (prodDecodePair L hL m e.1).1 = e.2.1) :
    ∑ r : Fin m, (sliceEdges hL m r E).card = E.card := by
  classical
  have hsum : ∑ r : Fin m, (E.filter fun e => e.2.1 = r).card = E.card := by
    rw [← Finset.card_biUnion]
    · congr 1; ext e; simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨e.2.1, h, rfl⟩⟩
    · intro r₁ _ r₂ _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]; intro e h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  rw [← hsum]; exact Finset.sum_congr rfl fun r _ => card_sliceEdges_eq_filter hL m r E hvalid

private theorem disjPowGraphPHP_clause_cover {L R : Nat} (hL : 0 < L) (G : BipartitePHPGraph L R) :
    ∀ (m : Nat), 1 ≤ m → ∀ (c : Clause (disjPowVars G.numEdges m)),
      c ∈ disjPowCNF (graphPHPCNF G) m →
      (∀ ω : BGWorld (prodBGCoordSpace G m), c.eval ((prodBGCoordSpace G m).evalWorld ω) = true) ∨
      ∃ pis : Fin m → Fin L, ∀ (r : Fin m) (j : Fin R), j ∈ graphPigeonNbrs G (pis r) →
        ∀ ω : BGWorld (prodBGCoordSpace G m), ω (r, j) = some (pis r) →
          c.eval ((prodBGCoordSpace G m).evalWorld ω) = true
  | 0, hm, _, _ => by omega
  | 1, _, c, hc => by
      dsimp only [disjPowCNF, graphPHPCNF] at hc
      rcases List.mem_append.mp hc with htot | hinj
      · right; obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
        refine ⟨fun _ => i, fun r j hj ω hval => ?_⟩
        obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp
          ((G.mem_edges_iff i j).mpr ((mem_graphPigeonNbrs_iff G i j).mp hj))
        let e : Fin G.numEdges := ⟨idx, hlt⟩
        rw [Clause.eval_eq_true_iff]
        refine ⟨⟨e, true⟩, List.mem_map.mpr ⟨e, (G.mem_pigeonEdges_iff i e).mpr (congrArg Prod.fst heq), rfl⟩, ?_⟩
        have hr0 : r = 0 := Fin.ext (Nat.lt_one_iff.mp r.isLt)
        have hsrc : G.src e = i := congrArg Prod.fst heq
        have hdst : G.dst e = j := congrArg Prod.snd heq
        let ω₀ : Fin 1 × Fin R → Option (Fin L) := ω
        have hw_e : ((prodBGCoordSpace G 1).evalWorld ω) e = decide (ω₀ (0, G.dst e) = some (G.src e)) := rfl
        have hv0 : ω₀ (0, j) = some i := hr0 ▸ hval
        dsimp only [Lit.eval]; rw [hw_e, hdst, hsrc, hv0]; simp
      · left; intro ω; exact prodBG_holeInj_sat G ω hinj
  | k' + 2, _, c, hc => by
      change c ∈ disjProdCNF (graphPHPCNF G) (disjPowCNF (graphPHPCNF G) (k' + 1)) at hc
      obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := mem_disjProdCNF_iff.mp hc
      have ih2 := disjPowGraphPHP_clause_cover hL G (k' + 1) (by omega) c₂ hc₂
      rcases List.mem_append.mp hc₁ with htot | hinj
      · rcases ih2 with hall2 | ⟨pis2, hcov2⟩
        · left; intro ω
          change (disjProdClause c₁ c₂).eval ((prodBGCoordSpace G (k' + 2)).evalWorld ω) = true
          rw [eval_disjProdClause, rightAssign_prodEvalWorld_bg]
          simp [hall2 (fun p => ω (p.1.succ, p.2))]
        · right; obtain ⟨i₀, _, rfl⟩ := List.mem_map.mp htot
          let pis : Fin (k' + 2) → Fin L := Fin.cases i₀ pis2
          refine ⟨pis, fun r j hj ω hval => ?_⟩
          change (disjProdClause _ c₂).eval ((prodBGCoordSpace G (k' + 2)).evalWorld ω) = true
          rw [eval_disjProdClause, leftAssign_prodEvalWorld_bg, rightAssign_prodEvalWorld_bg]
          cases r using Fin.cases with
          | zero =>
              have hadj := (mem_graphPigeonNbrs_iff G i₀ j).mp (by simpa [pis] using hj)
              obtain ⟨idx, hlt, heq⟩ := List.mem_iff_getElem.mp ((G.mem_edges_iff i₀ j).mpr hadj)
              let e : Fin G.numEdges := ⟨idx, hlt⟩
              have hc1T : Clause.eval ((G.pigeonEdges i₀).map fun e => (⟨e, true⟩ : Lit G.numEdges))
                  ((prodBGCoordSpace G 1).evalWorld (fun p => (ω (0, p.2) : Option (Fin L)))) = true := by
                rw [Clause.eval_eq_true_iff]
                refine ⟨⟨e, true⟩, List.mem_map.mpr
                  ⟨e, (G.mem_pigeonEdges_iff i₀ e).mpr (congrArg Prod.fst heq), rfl⟩, ?_⟩
                have hsrc : G.src e = i₀ := congrArg Prod.fst heq
                have hdst : G.dst e = j := congrArg Prod.snd heq
                let ω₀ : Fin 1 × Fin R → Option (Fin L) := fun p => ω (0, p.2)
                have hw_e : ((prodBGCoordSpace G 1).evalWorld
                    (fun p => (ω (0, p.2) : Option (Fin L)))) e =
                    decide (ω₀ (0, G.dst e) = some (G.src e)) := rfl
                have hv0 : ω₀ (0, j) = some i₀ := by change ω (0, j) = some i₀; simpa [pis] using hval
                dsimp only [Lit.eval]; rw [hw_e, hdst, hsrc, hv0]; simp
              simp [hc1T]
          | succ r' =>
              let ω' : BGWorld (prodBGCoordSpace G (k' + 1)) :=
                fun p => (ω (p.1.succ, p.2) : Option (Fin L))
              have hv' : ω' (r', j) = some (pis2 r') := by
                change (ω (r'.succ, j) : Option (Fin L)) = some (pis2 r')
                simpa [pis] using hval
              have hc2T := hcov2 r' j (by simpa [pis] using hj) ω' hv'
              simp [hc2T, ω']
      · left; intro ω
        change (disjProdClause c₁ c₂).eval ((prodBGCoordSpace G (k' + 2)).evalWorld ω) = true
        rw [eval_disjProdClause, leftAssign_prodEvalWorld_bg]
        rw [show (prodBGCoordSpace G 1).evalWorld (fun p => (ω (0, p.2) : Option (Fin L))) =
            prodEvalWorld G 1 (fun p => ω (0, p.2)) from rfl]
        rw [prodBG_holeInj_sat G (fun p => ω (0, p.2)) hinj]; simp

private theorem sliceEdges_insert_two {L R : Nat} (hL : 0 < L) (m : Nat)
    (r r₀ : Fin m) (i₀ : Fin L) (v₁ v₂ : Fin R)
    (E : Finset (Fin (m * L) × (Fin m × Fin R)))
    (hvalid : ∀ e ∈ E, (prodDecodePair L hL m e.1).1 = e.2.1) :
    let ci₀ := prodEncodePair L m r₀ i₀
    sliceEdges hL m r (insert (ci₀, (r₀, v₂)) (insert (ci₀, (r₀, v₁)) E)) =
      if r = r₀ then insert (i₀, v₂) (insert (i₀, v₁) (sliceEdges hL m r E))
      else sliceEdges hL m r E := by
  intro ci₀
  have hval2 : ∀ e ∈ insert (ci₀, (r₀, v₂)) (insert (ci₀, (r₀, v₁)) E),
      (prodDecodePair L hL m e.1).1 = e.2.1 := fun e he => by
    rcases Finset.mem_insert.mp he with rfl | he1
    · exact congrArg Prod.fst (prodDecode_encode hL r₀ i₀)
    · rcases Finset.mem_insert.mp he1 with rfl | he0
      · exact congrArg Prod.fst (prodDecode_encode hL r₀ i₀)
      · exact hvalid e he0
  split_ifs with hr
  · subst hr; ext ⟨i', j'⟩
    rw [mem_sliceEdges_iff hL m r _ i' j' hval2]
    simp only [Finset.mem_insert, Prod.mk.injEq, mem_sliceEdges_iff hL m r E i' j' hvalid]; constructor
    · rintro (⟨h1, _, h3⟩ | ⟨h1, _, h3⟩ | hmem)
      · exact Or.inl ⟨congrArg Prod.snd (@prodEncode_inj L m hL (r, i') (r, i₀) h1), h3⟩
      · exact Or.inr (Or.inl ⟨congrArg Prod.snd (@prodEncode_inj L m hL (r, i') (r, i₀) h1), h3⟩)
      · exact Or.inr (Or.inr hmem)
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | hmem) <;> simp [ci₀, *]
  · ext ⟨i', j'⟩
    rw [mem_sliceEdges_iff hL m r _ i' j' hval2, mem_sliceEdges_iff hL m r E i' j' hvalid]
    simp only [Finset.mem_insert, Prod.mk.injEq]; constructor
    · rintro (⟨_, hr', _⟩ | ⟨_, hr', _⟩ | hmem)
      · exact False.elim (hr hr')
      · exact False.elim (hr hr')
      · exact hmem
    · exact fun hmem => Or.inr (Or.inr hmem)

/-- **`Theorem 8.2` (Papamakarios §8, Quadratic `W_R` vs All-Field `MSpace_F` Gap):**
For `n ≥ 1920000`, `G := explicitExpanderBipartiteGraph n`, `F₀ := graphPHPCNF G`, and
`F := disjPowCNF F₀ n` (`≤ 10 * n * (n + 1)` vars, `≤ 10 * n` clause width):
1. `F` admits a `DAGResProof F` of width `≤ 20 * (n + 1)` (`O(n)`).
2. Over **every** field `[Field F_fld]`, every blackboard `PCRSpaceProof F_fld F` requires monomial
   space strictly greater than `(n * (4 * (n / 320000) - 1) + 7) / 8` (`Ω(n²)`), proved via a
   custom `hstep_inv` directly calling `BonacinaGalesiMatchingFamiliesCore.bg_tracked_locality_lemma`
   and Pigeonhole slice selection on `OM₀.extend`. -/
theorem pm23_thm8_2_res_width_vs_pcr_mspace_gap (n : Nat) (hn : 1920000 ≤ n) :
    let G := explicitExpanderBipartiteGraph n
    let F₀ := graphPHPCNF G
    let F := disjPowCNF F₀ n
    F.Unsatisfiable ∧ (∃ πR : DAGResProof F, πR.width ≤ 20 * (n + 1)) ∧
    (∀ (F_fld : Type) [Field F_fld] (π : PCRSpaceProof F_fld F),
      (n * (4 * (n / 320000) - 1) + 7) / 8 < pcrMonomialSpace π) := by
  intro G F₀ F; have hn32 : 320000 ≤ n := by omega
  have hsep := pm23_thm7_1_graphPHP_sep n hn
  refine ⟨hsep.1, hsep.2.2.1, fun F_fld _ π => ?_⟩
  classical
  let s₀ := 4 * (n / 320000); have hs₀ : 4 ≤ s₀ := by dsimp only [s₀]; omega
  have hrat : IsRatBipartiteExpander (graphPigeonNbrs G) (2 * (n / 320000)) 2 4 1 := fun A hA =>
    vertexExpander_to_graphPigeonNbrs_ratExpander G (by omega)
      (explicitExpanderBipartiteGraph_boundary_expander hn32).1 A (by omega)
  obtain ⟨OM₀⟩ := bg_rat_expander_has_online_matching (graphPigeonNbrs G) (by decide : 1 ≤ 4) (by decide : 1 ≤ 1) hrat
  have hL : 0 < n + 1 := Nat.succ_pos n
  let S_prod := prodBGCoordSpace G n
  let incProd : Fin (n * (n + 1)) → Finset S_prod.ι := prodInc hL G n
  let prodOM_mem : Finset (Fin (n * (n + 1)) × S_prod.ι) → Prop := fun E =>
    (∀ e ∈ E, e.2 ∈ incProd e.1) ∧ ∀ r : Fin n, OM₀.mem (sliceEdges hL n r E)
  have hvalid_of_mem : ∀ {E}, prodOM_mem E → ∀ e ∈ E, (prodDecodePair (n + 1) hL n e.1).1 = e.2.1 :=
    fun hE e he => by
      have hi := hE.1 e he; dsimp only [incProd, prodInc] at hi
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hi; exact congrArg Prod.fst hj
  let prodOM : @BGOnlineMatching S_prod.ι S_prod.decEq_ι (n * (n + 1)) incProd 0 2 :=
    { mem := prodOM_mem
      valid_edge := fun hm he => hm.1 _ he
      deg_U := fun ci hm => by
        let p := prodDecodePair (n + 1) hL n ci
        refine le_trans (Finset.card_le_card_of_injOn
          (fun e => ((prodDecodePair (n + 1) hL n e.1).2, e.2.2)) ?_ ?_) (OM₀.deg_U p.2 (hm.2 p.1))
        · intro e he; obtain ⟨heL, hci⟩ := Finset.mem_filter.mp he
          have hve := hvalid_of_mem hm e heL
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
            ⟨heL, by rw [← hve, hci]⟩, rfl⟩, by simp [p, hci]⟩
        · intro e₁ he₁ e₂ he₂ heq; obtain ⟨_, hci₁⟩ := Finset.mem_filter.mp he₁
          obtain ⟨_, hci₂⟩ := Finset.mem_filter.mp he₂; have hp := Prod.mk.inj heq
          have h1 : e₁.1 = e₂.1 := hci₁.trans hci₂.symm
          have hr1 := hvalid_of_mem hm e₁ (Finset.mem_filter.mp he₁).1
          have hr2 := hvalid_of_mem hm e₂ (Finset.mem_filter.mp he₂).1
          exact Prod.ext h1 (Prod.ext (by rw [← hr1, ← hr2, h1]) hp.2)
      deg_V := fun v hm => by
        refine le_trans (Finset.card_le_card_of_injOn
          (fun e => ((prodDecodePair (n + 1) hL n e.1).2, e.2.2)) ?_ ?_) (OM₀.deg_V v.2 (hm.2 v.1))
        · intro e he; obtain ⟨heL, hv⟩ := Finset.mem_filter.mp he
          exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr
            ⟨heL, by rw [hv]⟩, rfl⟩, by simp [hv]⟩
        · intro e₁ he₁ e₂ he₂ heq; obtain ⟨heL₁, hv₁⟩ := Finset.mem_filter.mp he₁
          obtain ⟨heL₂, hv₂⟩ := Finset.mem_filter.mp he₂; have hp := Prod.mk.inj heq
          have hhd1 := prodEncode_decode hL e₁.1; have hhd2 := prodEncode_decode hL e₂.1
          rw [hvalid_of_mem hm e₁ heL₁, hv₁] at hhd1; rw [hvalid_of_mem hm e₂ heL₂, hv₂] at hhd2
          exact Prod.ext (by rw [← hhd1, ← hhd2, hp.1]) (hv₁.trans hv₂.symm)
      empty_mem := by
        refine ⟨fun _ h => False.elim (Finset.notMem_empty _ h), fun r => ?_⟩
        have hs0 : sliceEdges hL n r (∅ : Finset (Fin (n * (n + 1)) × S_prod.ι)) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun x hx => by
            obtain ⟨e, he, _⟩ := Finset.mem_image.mp hx
            exact Finset.notMem_empty e (Finset.mem_filter.mp he).1
        rw [hs0]; exact OM₀.empty_mem
      sub_closed := fun {L₁ L₂} hm hsub =>
        ⟨fun e he => hm.1 e (hsub he), fun r => OM₀.sub_closed (hm.2 r)
          (Finset.image_subset_image (Finset.filter_subset_filter _ hsub))⟩
      extend := fun _ hlt _ _ => False.elim (Nat.not_lt_zero _ hlt) }
  let cov : ∀ ci (j : S_prod.ι), j ∈ incProd ci → S_prod.Val j → Prop :=
    fun ci _ _ val => val = some (prodDecodePair (n + 1) hL n ci).2
  have hcov_ne : ∀ ci j hj, ∃ x : S_prod.Val j, cov ci j hj x :=
    fun ci _ _ => ⟨some (prodDecodePair (n + 1) hL n ci).2, rfl⟩
  have hge1 := one_le_pcrMonomialSpace π
  by_contra hle; have hs_le := Nat.le_of_not_lt hle
  have h8 : 8 * (pcrMonomialSpace π - 1) < n * (s₀ - 1) := by
    have hmul : 8 * pcrMonomialSpace π ≤ n * (s₀ - 1) + 7 := by dsimp only [s₀]; clear * - hs_le; omega
    have hs1 : 1 ≤ s₀ - 1 := by clear * - hs₀; omega
    have hpos : 1 ≤ n * (s₀ - 1) := Nat.mul_pos (by clear * - hn; omega) hs1
    clear * - hge1 hmul hpos; omega
  have hfold_edge_iff : ∀ (bs : List (BGTrackedBlock S_prod incProd))
      (ed : Fin (n * (n + 1)) × S_prod.ι),
      ed ∈ bs.foldr (fun B acc => B.edges ∪ acc) ∅ ↔ ∃ B ∈ bs, ed ∈ B.edges := fun bs ed => by
    induction bs with
    | nil => exact ⟨fun h => False.elim (Finset.notMem_empty _ h), fun ⟨_, h, _⟩ => by cases h⟩
    | cons B bs ihb =>
        rw [List.foldr_cons, Finset.mem_union, ihb]; constructor
        · rintro (h | ⟨B', hB', he'⟩)
          · exact ⟨B, List.mem_cons_self, h⟩
          · exact ⟨B', List.mem_cons_of_mem _ hB', he'⟩
        · rintro ⟨B', hB', he'⟩; rcases List.mem_cons.mp hB' with rfl | hB''
          · exact Or.inl he'
          · exact Or.inr ⟨B', hB'', he'⟩
  have hstep_inv : ∀ (cfg : List (SparsePoly F_fld (2 * disjPowVars G.numEdges n)))
      (ss : List (PCRSpaceStep F_fld (disjPowVars G.numEdges n)))
      (D : BGTrackedConfig S_prod incProd prodOM),
      pcrSpaceValid F cfg ss →
      (∀ m ∈ pcrSpaceTrace cfg ss, cfgPCRMonomialSpace m ≤ pcrMonomialSpace π) →
      D.implies cov cfg → ∃ D' : BGTrackedConfig S_prod incProd prodOM, D'.implies cov (pcrSpaceRun cfg ss) := by
    intro cfg ss; induction ss generalizing cfg with
    | nil => intro D _ _ himp; exact ⟨D, himp⟩
    | cons st rest ih =>
        intro D hvalid htrace hDimp; rw [pcrSpaceValid] at hvalid
        have hnext_le : cfgPCRMonomialSpace (st.next cfg) ≤ pcrMonomialSpace π := by
          apply htrace; apply List.mem_cons_of_mem; clear htrace hvalid hDimp ih
          cases rest <;> simp [pcrSpaceTrace]
        have htrace_rest : ∀ m ∈ pcrSpaceTrace (st.next cfg) rest,
            cfgPCRMonomialSpace m ≤ pcrMonomialSpace π := fun m hm => htrace m (List.mem_cons_of_mem _ hm)
        by_cases hax : ∃ c p, st = .axiomClause c p
        · obtain ⟨c, p, rfl⟩ := hax; obtain ⟨hc_mem, hp_eq⟩ := hvalid.1
          obtain ⟨D₀, hD₀len, hD₀imp⟩ := bg_tracked_locality_lemma cov hcov_ne D cfg hDimp
          change cfgPCRMonomialSpace (cfg ++ [p]) ≤ pcrMonomialSpace π at hnext_le
          by_cases hsat_c : ∀ ω : BGWorld S_prod, D₀.satisfies cov ω → c.eval (S_prod.evalWorld ω) = true
          · refine ih (cfg ++ [p]) D₀ hvalid.2 htrace_rest fun ω hsat q hq => ?_
            rcases List.mem_append.mp hq with h1 | h2
            · exact hD₀imp ω hsat q h1
            · rw [List.mem_singleton] at h2; subst h2
              rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F_fld), hp_eq,
                eval₂Hom_sparsePolyToMvPoly (RingHom.id F_fld), eval_pcrClausePoly, hsat_c ω hsat]; rfl
          · push Not at hsat_c; obtain ⟨ω₀, hω₀_sat, hω₀_false⟩ := hsat_c
            have hc_false := Bool.eq_false_iff.mpr hω₀_false
            rcases disjPowGraphPHP_clause_cover hL G n (by omega) c hc_mem with hall | ⟨pis, hcov_pis⟩
            · exact False.elim (hω₀_false (hall ω₀))
            · have hp_card := card_pcrPolyMonomials_axiomClause c hp_eq
              have hcfg_add : cfgPCRMonomialSpace cfg + 1 = cfgPCRMonomialSpace (cfg ++ [p]) := by
                simp [cfgPCRMonomialSpace, hp_card]
              have hD₀_edges_lt : D₀.edgeFinset.card < n * (s₀ - 1) := by
                have hce := D₀.card_edgeFinset_le
                clear * - hce hD₀len hcfg_add hnext_le h8; omega
              have hvalidD₀ := hvalid_of_mem D₀.in_matching
              have hsum_lt : (∑ r : Fin n, (sliceEdges hL n r D₀.edgeFinset).card) < ∑ _ : Fin n, (s₀ - 1) := by
                rw [sum_card_sliceEdges hL n D₀.edgeFinset hvalidD₀, Finset.sum_const, Finset.card_fin, smul_eq_mul]
                exact hD₀_edges_lt
              have hex_r₀ : ∃ r₀ : Fin n, (sliceEdges hL n r₀ D₀.edgeFinset).card < s₀ - 1 := by
                by_contra hno
                exact Nat.not_lt_of_ge (Finset.sum_le_sum fun r _ => by
                  by_contra hlt; exact hno ⟨r, Nat.lt_of_not_ge hlt⟩) hsum_lt
              obtain ⟨r₀, hr₀_lt⟩ := hex_r₀
              let ci₀ := prodEncodePair (n + 1) n r₀ (pis r₀)
              have hci₀_deg0 : (D₀.edgeFinset.filter (fun e => e.1 = ci₀)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro ⟨ci', j⟩ hed hcieq
                dsimp only at hcieq; subst ci'
                obtain ⟨B, hB, hedB⟩ := (hfold_edge_iff D₀.blocks (ci₀, j)).mp hed
                have hBsat := hω₀_sat B hB
                have checkHalf : ∀ H : BGHalfBlock S_prod incProd, H.ci = ci₀ → H.sat cov ω₀ → False := by
                  intro H hci_eq hHsat
                  have dec2 := congrArg Prod.snd (prodDecode_encode hL r₀ (pis r₀))
                  have checkEnd : ∀ {eEnd : S_prod.ι} (heEnd : eEnd ∈ incProd H.ci),
                      cov H.ci eEnd heEnd (ω₀ eEnd) → False := fun {eEnd} heEnd hcovEnd => by
                    have hpi : eEnd ∈ incProd ci₀ := hci_eq ▸ heEnd
                    dsimp only [incProd, prodInc] at hpi
                    rw [prodDecode_encode] at hpi
                    obtain ⟨jv, hjv, hjeq⟩ := Finset.mem_image.mp hpi
                    have he2 : eEnd = (r₀, jv) := Prod.ext (congrArg Prod.fst hjeq).symm (congrArg Prod.snd hjeq).symm
                    dsimp only [cov] at hcovEnd
                    change ω₀ eEnd = some (prodDecodePair (n + 1) hL n H.ci).2 at hcovEnd
                    rw [hci_eq, dec2, he2] at hcovEnd
                    exact Bool.false_ne_true (hc_false ▸ hcov_pis r₀ jv hjv ω₀ hcovEnd)
                  rcases hHsat with h1 | h2 <;> [exact checkEnd H.hc₁ h1; exact checkEnd H.hc₂ h2]
                cases hB_eq : B with
                | single H =>
                    rw [hB_eq, BGTrackedBlock.edges, BGHalfBlock.edges] at hedB
                    have hBs : (BGTrackedBlock.single H).sat cov ω₀ := hB_eq ▸ hBsat
                    rcases Finset.mem_insert.mp hedB with h1 | h2
                    · exact checkHalf H (congrArg Prod.fst h1).symm hBs
                    · exact checkHalf H (congrArg Prod.fst (Finset.mem_singleton.mp h2)).symm hBs
                | merged H₁ H₂ hdm m₁ m₂ hm₁ hm₂ P₁ P₂ hP₁ hP₂ =>
                    rw [hB_eq, BGTrackedBlock.edges] at hedB
                    have hBs : (BGTrackedBlock.merged H₁ H₂ hdm m₁ m₂ hm₁ hm₂ P₁ P₂ hP₁ hP₂).sat cov ω₀ :=
                      hB_eq ▸ hBsat
                    rcases Finset.mem_union.mp hedB with hed1 | hed2
                    · rw [BGHalfBlock.edges] at hed1
                      rcases Finset.mem_insert.mp hed1 with h1 | h2
                      · exact checkHalf H₁ (congrArg Prod.fst h1).symm hBs.1
                      · exact checkHalf H₁ (congrArg Prod.fst (Finset.mem_singleton.mp h2)).symm hBs.1
                    · rw [BGHalfBlock.edges] at hed2
                      rcases Finset.mem_insert.mp hed2 with h1 | h2
                      · exact checkHalf H₂ (congrArg Prod.fst h1).symm hBs.2.1
                      · exact checkHalf H₂ (congrArg Prod.fst (Finset.mem_singleton.mp h2)).symm hBs.2.1
              let Lr₀ := sliceEdges hL n r₀ D₀.edgeFinset
              have hr₀_lt' : Lr₀.card < s₀ - 1 := hr₀_lt
              have hr₀_deg0 : (Lr₀.filter (fun e => e.1 = pis r₀)).card = 0 := by
                rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro ⟨i', j'⟩ hed hi'
                dsimp only at hi'; subst i'
                have hedD := (mem_sliceEdges_iff hL n r₀ D₀.edgeFinset (pis r₀) j' hvalidD₀).mp hed
                exact (Finset.filter_eq_empty_iff.mp (Finset.card_eq_zero.mp hci₀_deg0)) hedD rfl
              have hLr₀_lt : Lr₀.card < 4 * (n / 320000) / 1 := by
                clear * - hr₀_lt'; dsimp only [s₀] at hr₀_lt'; omega
              have hdeg0' : (Lr₀.filter (fun e => e.1 = pis r₀)).card < 2 := by
                rw [hr₀_deg0]; decide
              obtain ⟨v₁, hv₁_in, hv₁_fr, hL₁_mem⟩ :=
                OM₀.extend (D₀.in_matching.2 r₀) hLr₀_lt (pis r₀) hdeg0'
              have hL₁_lt : (insert (pis r₀, v₁) Lr₀).card < 4 * (n / 320000) / 1 := by
                have hle_ins := Finset.card_insert_le (pis r₀, v₁) Lr₀
                clear * - hle_ins hLr₀_lt hr₀_lt'; dsimp only [s₀] at hr₀_lt'; omega
              have hr₀_deg1 : ((insert (pis r₀, v₁) Lr₀).filter (fun e => e.1 = pis r₀)).card < 2 := by
                calc ((insert (pis r₀, v₁) Lr₀).filter (fun e => e.1 = pis r₀)).card
                    ≤ (insert (pis r₀, v₁) (Lr₀.filter (fun e => e.1 = pis r₀))).card :=
                      Finset.card_le_card fun e he => by
                        rcases Finset.mem_filter.mp he with ⟨hm, heq⟩
                        rcases Finset.mem_insert.mp hm with rfl | hm'
                        · exact Finset.mem_insert_self _ _
                        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hm', heq⟩)
                  _ ≤ (Lr₀.filter (fun e => e.1 = pis r₀)).card + 1 := Finset.card_insert_le _ _
                  _ = 1 := by rw [hr₀_deg0]
                  _ < 2 := by decide
              obtain ⟨v₂, hv₂_in, hv₂_fr, hL₂_mem⟩ := OM₀.extend hL₁_mem hL₁_lt (pis r₀) hr₀_deg1
              have hv12 : v₁ ≠ v₂ := fun h => hv₂_fr (pis r₀, v₁) (Finset.mem_insert_self _ _) h
              have hv₁_Dfr : ∀ e ∈ D₀.edgeFinset, e.2 ≠ (r₀, v₁) := fun e he heq => by
                have hmemS : ((prodDecodePair (n + 1) hL n e.1).2, v₁) ∈ Lr₀ :=
                  Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, by rw [heq]⟩, by simp [heq]⟩
                exact hv₁_fr _ hmemS rfl
              have hv₂_Dfr : ∀ e ∈ D₀.edgeFinset, e.2 ≠ (r₀, v₂) := fun e he heq => by
                have hmemS : ((prodDecodePair (n + 1) hL n e.1).2, v₂) ∈ Lr₀ :=
                  Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨he, by rw [heq]⟩, by simp [heq]⟩
                exact hv₂_fr _ (Finset.mem_insert_of_mem hmemS) rfl
              let p₁ : S_prod.ι := (r₀, v₁); let p₂ : S_prod.ι := (r₀, v₂)
              have hj₁_in : p₁ ∈ incProd ci₀ := by
                dsimp only [incProd, prodInc, ci₀, p₁]; rw [prodDecode_encode]
                exact Finset.mem_image.mpr ⟨v₁, hv₁_in, rfl⟩
              have hj₂_in : p₂ ∈ incProd ci₀ := by
                dsimp only [incProd, prodInc, ci₀, p₂]; rw [prodDecode_encode]
                exact Finset.mem_image.mpr ⟨v₂, hv₂_in, rfl⟩
              let H_new : BGHalfBlock S_prod incProd :=
                { ci := ci₀, c₁ := p₁, c₂ := p₂, hc₁ := hj₁_in, hc₂ := hj₂_in,
                  hne := fun h => hv12 (congrArg Prod.snd h) }
              let B_new : BGTrackedBlock S_prod incProd := .single H_new
              have hdisj_new : ∀ B ∈ D₀.blocks, Disjoint B.coords B_new.coords := by
                intro B hB; rw [Finset.disjoint_right]; intro j hjNew hjB
                have ⟨ci', hci'_ed⟩ : ∃ ci', (ci', j) ∈ B.edges := by
                  cases B with
                  | single H =>
                      dsimp only [BGTrackedBlock.coords, BGHalfBlock.coords] at hjB
                      rcases Finset.mem_insert.mp hjB with rfl | h2
                      · exact ⟨H.ci, by
                          dsimp only [BGTrackedBlock.edges, BGHalfBlock.edges]
                          exact Finset.mem_insert_self _ _⟩
                      · rw [Finset.mem_singleton.mp h2]
                        exact ⟨H.ci, by
                          dsimp only [BGTrackedBlock.edges, BGHalfBlock.edges]
                          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
                  | merged H₁ H₂ _ _ _ _ _ _ _ _ _ =>
                      dsimp only [BGTrackedBlock.coords] at hjB
                      rcases Finset.mem_union.mp hjB with hj1 | hj2
                      · dsimp only [BGHalfBlock.coords] at hj1
                        rcases Finset.mem_insert.mp hj1 with rfl | h2
                        · exact ⟨H₁.ci, Finset.mem_union_left _ (by simp [BGHalfBlock.edges])⟩
                        · rw [Finset.mem_singleton.mp h2]
                          exact ⟨H₁.ci, Finset.mem_union_left _ (by simp [BGHalfBlock.edges])⟩
                      · dsimp only [BGHalfBlock.coords] at hj2
                        rcases Finset.mem_insert.mp hj2 with rfl | h2
                        · exact ⟨H₂.ci, Finset.mem_union_right _ (by simp [BGHalfBlock.edges])⟩
                        · rw [Finset.mem_singleton.mp h2]
                          exact ⟨H₂.ci, Finset.mem_union_right _ (by simp [BGHalfBlock.edges])⟩
                have hmem_D₀ := (hfold_edge_iff D₀.blocks (ci', j)).mpr ⟨B, hB, hci'_ed⟩
                dsimp only [B_new, H_new, BGTrackedBlock.coords, BGHalfBlock.coords] at hjNew
                rcases Finset.mem_insert.mp hjNew with rfl | hj2
                · exact hv₁_Dfr _ hmem_D₀ rfl
                · rw [Finset.mem_singleton.mp hj2] at hmem_D₀; exact hv₂_Dfr _ hmem_D₀ rfl
              have hfold_snoc :
                  ((D₀.blocks ++ [B_new]).foldr (fun B acc => B.edges ∪ acc) ∅) =
                  insert (ci₀, p₂) (insert (ci₀, p₁) D₀.edgeFinset) := by
                ext ed; dsimp only [BGTrackedConfig.edgeFinset]
                rw [hfold_edge_iff, Finset.mem_insert, Finset.mem_insert, hfold_edge_iff]
                constructor
                · rintro ⟨B, hB, hed⟩; rcases List.mem_append.mp hB with h1 | h2
                  · exact Or.inr (Or.inr ⟨B, h1, hed⟩)
                  · rw [List.mem_singleton.mp h2] at hed
                    dsimp only [B_new, H_new, BGTrackedBlock.edges, BGHalfBlock.edges] at hed
                    rcases Finset.mem_insert.mp hed with rfl | h2'
                    · exact Or.inr (Or.inl rfl)
                    · exact Or.inl (Finset.mem_singleton.mp h2')
                · rintro (rfl | rfl | ⟨B, hB, hed⟩)
                  · exact ⟨B_new, List.mem_append_right _ List.mem_cons_self, by
                      dsimp only [B_new, H_new, BGTrackedBlock.edges, BGHalfBlock.edges]
                      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
                  · exact ⟨B_new, List.mem_append_right _ List.mem_cons_self, by
                      dsimp only [B_new, H_new, BGTrackedBlock.edges, BGHalfBlock.edges]
                      exact Finset.mem_insert_self _ _⟩
                  · exact ⟨B, List.mem_append_left _ hB, hed⟩
              have hin_prod : prodOM.mem ((D₀.blocks ++ [B_new]).foldr (fun B acc => B.edges ∪ acc) ∅) := by
                refine ⟨fun e he => ?_, fun r => ?_⟩
                · rw [hfold_snoc] at he
                  rcases Finset.mem_insert.mp he with rfl | he1
                  · exact hj₂_in
                  · rcases Finset.mem_insert.mp he1 with rfl | he0 <;> [exact hj₁_in; exact D₀.in_matching.1 e he0]
                · let E₀ : Finset (Fin (n * (n + 1)) × (Fin n × Fin n)) := D₀.edgeFinset
                  have hmem_fin : ∀ ed : Fin (n * (n + 1)) × (Fin n × Fin n),
                      ed ∈ ((D₀.blocks ++ [B_new]).foldr (fun B acc => B.edges ∪ acc) ∅ :
                        Finset (Fin (n * (n + 1)) × (Fin n × Fin n))) ↔
                      ed ∈ insert (ci₀, (r₀, v₂)) (insert (ci₀, (r₀, v₁)) E₀) := fun ed => by
                    let edS : Fin (n * (n + 1)) × S_prod.ι := ed
                    change edS ∈ (D₀.blocks ++ [B_new]).foldr (fun B acc => B.edges ∪ acc) ∅ ↔ _
                    rw [hfold_snoc]
                    constructor <;> intro hx
                    · rcases Finset.mem_insert.mp hx with h | hx1
                      · rw [show ed = (ci₀, (r₀, v₂)) from h]; exact Finset.mem_insert_self _ _
                      · rcases Finset.mem_insert.mp hx1 with h | hx0
                        · rw [show ed = (ci₀, (r₀, v₁)) from h]
                          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx0)
                    · rcases Finset.mem_insert.mp hx with h | hx1
                      · rw [show edS = (ci₀, p₂) from h]; exact Finset.mem_insert_self _ _
                      · rcases Finset.mem_insert.mp hx1 with h | hx0
                        · rw [show edS = (ci₀, p₁) from h]
                          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
                        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx0)
                  let E₁ : Finset (Fin (n * (n + 1)) × (Fin n × Fin n)) :=
                    (D₀.blocks ++ [B_new]).foldr (fun B acc => B.edges ∪ acc) ∅
                  have hE₁ : E₁ = insert (ci₀, (r₀, v₂)) (insert (ci₀, (r₀, v₁)) E₀) :=
                    Finset.ext hmem_fin
                  change OM₀.mem (sliceEdges hL n r E₁)
                  rw [hE₁, sliceEdges_insert_two hL n r r₀ (pis r₀) v₁ v₂ E₀ hvalidD₀]
                  split_ifs with hr
                  · subst hr; exact hL₂_mem
                  · exact D₀.in_matching.2 r
              let D₁ : BGTrackedConfig S_prod incProd prodOM :=
                { blocks := D₀.blocks ++ [B_new]
                  disjoint_blocks := by
                    rw [List.pairwise_append]
                    refine ⟨D₀.disjoint_blocks, List.pairwise_singleton _ _, fun B hB B' hB' => ?_⟩
                    rw [List.mem_singleton] at hB'; subst hB'; exact hdisj_new B hB
                  in_matching := hin_prod }
              refine ih (cfg ++ [p]) D₁ hvalid.2 htrace_rest fun ω hsat q hq => ?_
              rcases List.mem_append.mp hq with h1 | h2
              · exact hD₀imp ω (fun B hB => hsat B (List.mem_append_left _ hB)) q h1
              · rw [List.mem_singleton] at h2; subst h2
                have hBnew := hsat B_new (List.mem_append_right _ List.mem_cons_self)
                have hdec := congrArg Prod.snd (prodDecode_encode hL r₀ (pis r₀))
                have hc_true : c.eval (S_prod.evalWorld ω) = true := by
                  rcases hBnew with h1 | h2
                  · dsimp only [cov] at h1; rw [hdec] at h1; exact hcov_pis r₀ v₁ hv₁_in ω h1
                  · dsimp only [cov] at h2; rw [hdec] at h2; exact hcov_pis r₀ v₂ hv₂_in ω h2
                rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F_fld), hp_eq,
                  eval₂Hom_sparsePolyToMvPoly (RingHom.id F_fld), eval_pcrClausePoly, hc_true]; rfl
        · by_cases her : ∃ keep, st = .erase keep
          · obtain ⟨keep, rfl⟩ := her
            obtain ⟨D', _, hD'imp⟩ := bg_tracked_locality_lemma cov hcov_ne D _ fun ω hsat p hp =>
              hDimp ω hsat p (mem_map_getD_of_lt_pm hvalid.1.2 hp)
            exact ih _ D' hvalid.2 htrace_rest hD'imp
          · exact ih (st.next cfg) D hvalid.2 htrace_rest fun ω hsat q hq =>
              eval_pcrStep_append_basic (S_prod.evalWorld ω) cfg st hvalid.1 (hDimp ω hsat)
                (fun c p h => hax ⟨c, p, h⟩) (fun k h => her ⟨k, h⟩) q hq
  let D_init : BGTrackedConfig S_prod incProd prodOM :=
    ⟨[], List.Pairwise.nil, by dsimp only [prodOM]; exact prodOM.empty_mem⟩
  obtain ⟨D_end, hD_end_imp⟩ := hstep_inv [] π.steps D_init π.valid
    (fun _ hm => cfgPCRMonomialSpace_le_pcrMonomialSpace π hm) (fun _ _ _ h => by cases h)
  obtain ⟨ω_end, hsat_end⟩ := D_end.satisfiable cov hcov_ne
  obtain ⟨p_one, hp_mem, hp_one⟩ := π.derives_one
  have hev := hD_end_imp ω_end hsat_end p_one hp_mem
  rw [← eval₂Hom_sparsePolyToMvPoly (RingHom.id F_fld), hp_one, map_one] at hev
  exact one_ne_zero hev

end PNP.PM23DisjunctiveProductAndMSpaceGapCore
