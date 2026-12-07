/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.BoundedDepthFregeAndInterpolation
import PNP.RegularResAndROBP
import PNP.SubResolutionHierarchyCore

/-!
# Memoized DPLL, Formula Caching, Component Caching, and Read-Once Branching Program Refutations

Formalizes the Beame–Impagliazzo–Pitassi–Segerlind (*CCC* 2003; *ACM Trans. Comput. Theory*
1(3), Article 9, 2010, `doi:10.1145/1714450.1714452`) and Darwiche (*J. ACM* 48(4):608–647,
2001) hierarchy of memoized DPLL proof systems and falsified-clause Read-Once Branching Program
(`FBDDRefutation`) refutations for unsatisfiable CNF formulas `F : CNF n`.

## Main Components

1. **Canonical Syntactic Residual Formulas (`canonCNF`, `canonRestrictCNF`):**
   - Total strict linear ordering `clauseLt` on `Clause n` yields a canonical sorted, deduplicated
     CNF normal form `canonCNF F` with extensional equality `canonCNF_eq_iff`: two canonical CNFs
     are equal iff they contain the exact same clauses.
   - `canonRestrictCNF F l := canonCNF (restrictedCNF F l)` computes the canonical syntactic
     residual CNF under literal assignment `l = true`, commuting across disjoint variables and
     eliminating `l.var` from all clauses.
2. **Syntactic Residual Formula Caching (`FormulaCacheProof`) & Component Caching
   (`CompCacheProof`):**
   - `FormulaCacheProof F` is a topologically ordered DAG of cached residual CNFs closed under
     empty-clause leaves (`[] ∈ F`), unit-clause simplification (`[l] ∈ F`), and variable
     branching (`v = false`, `v = true`), where identical canonical residual formulas share one
     cache entry (subsumption-free syntactic formula caching).
   - `CompCacheProof F` extends `FormulaCacheProof F` with connected-component splitting
     (`F = F₁ ⊔ F₂` on variable-disjoint clause subsets → certify unsatisfiability of `F₁`,
     matching `#SAT` / `Decision-DNNF` component caching).
3. **Active-Clause-Set & Subsumption-Aware Caching (`ActiveCacheProof`, `ActiveCompCacheProof`,
   `FullCacheProof`):**
   - Tracks active (unsatisfied) original clauses `U ⊆ F` together with unassigned variables
     `V ⊆ Fin n`, formalizing provenance-preserving exact clause-set caching (`ActiveCacheProof`),
     clause-set component caching (`ActiveCompCacheProof`), and subsumption-aware caching
     (`FullCacheProof`, allowing clause-subset weakening `U₁ ⊆ U`).
4. **Read-Once Branching Program Refutations (`FBDDRefutation`) & BIPS Equivalence Spine:**
   - `FBDDRefutation F` formalizes read-once decision-DAG refutations (no variable queried twice
     along any root-to-leaf path; every leaf labeled by a clause `c ∈ F` falsified by all paths
     reaching it), exact size-isomorphic to `SearchROBP F` and `RegularResProof F`.
   - Proves 100% choice-free semantic soundness, completeness, and the canonical simulation spine:
     - `TreeRes ≡_p DPLL_no_cache ≤_p FormulaCache ≤_p CompCache`,
     - `TreeRes ≤_p ActiveCache ≤_p ActiveCompCache ≤_p FullCache ≡_p FBDDRefutation ≡_p RegularRes`,
     - `OrderedRes ≡_p OBDD_search ≤_p FBDDRefutation`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.FormulaCachingAndFBDDCore

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP (PSimulates cnfSize)
open PNP.TC0Frege (PSimulates.refl PSimulates.trans)
open PNP.OptimalProofSystems (unSatWord)
open PNP.RegularResAndROBP
open PNP.SubResolutionHierarchyCore (VarOrder OrderedResProof orderedResSystem
  OrderedSearchROBP orderedRes_to_orderedSearchROBP orderedRes_searchROBP_equiv)

/-! ## Section 1: Canonical Sorted Residual CNFs and Component Disjointness -/

/-- Check whether variable `v` occurs in clause `c`. -/
def varInClause {n : Nat} (v : Fin n) (c : Clause n) : Bool :=
  c.any (fun l => decide (l.var = v))

/-- Check whether variable `v` occurs in at least one clause of `F`. -/
def varInCNF {n : Nat} (v : Fin n) (F : CNF n) : Bool :=
  F.any (varInClause v)

/-- `varInClause v c = true` iff some literal `l ∈ c` has `l.var = v`. -/
theorem varInClause_eq_true_iff {n : Nat} {v : Fin n} {c : Clause n} :
    varInClause v c = true ↔ ∃ l ∈ c, l.var = v := by
  simp only [varInClause, List.any_eq_true, decide_eq_true_eq]

/-- `varInCNF v F = true` iff some clause `c ∈ F` contains a literal on variable `v`. -/
theorem varInCNF_eq_true_iff {n : Nat} {v : Fin n} {F : CNF n} :
    varInCNF v F = true ↔ ∃ c ∈ F, ∃ l ∈ c, l.var = v := by
  simp only [varInCNF, List.any_eq_true, varInClause_eq_true_iff]

/-- Injective natural-number encoding of a literal `l : Lit n`. -/
def litCode {n : Nat} (l : Lit n) : Nat :=
  2 * l.var.val + if l.sign then 1 else 0

/-- `litCode` is injective on `Lit n`. -/
theorem litCode_inj {n : Nat} {l₁ l₂ : Lit n} (h : litCode l₁ = litCode l₂) : l₁ = l₂ := by
  rcases l₁ with ⟨⟨v₁, hv₁⟩, s₁⟩
  rcases l₂ with ⟨⟨v₂, hv₂⟩, s₂⟩
  dsimp only [litCode] at h
  cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
  · have : v₁ = v₂ := by omega
    subst this; rfl
  · omega
  · omega
  · have : v₁ = v₂ := by omega
    subst this; rfl

/-- Strict lexicographic ordering on `Clause n` induced by `litCode`. -/
def clauseLt {n : Nat} : Clause n → Clause n → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | l₁ :: c₁, l₂ :: c₂ =>
      if litCode l₁ < litCode l₂ then true
      else if litCode l₂ < litCode l₁ then false
      else clauseLt c₁ c₂

/-- Irreflexivity of `clauseLt`. -/
theorem clauseLt_irrefl {n : Nat} (c : Clause n) : clauseLt c c = false := by
  induction c with
  | nil => rfl
  | cons l cs ih =>
      simp only [clauseLt, Nat.lt_irrefl, ↓reduceIte, ih]

/-- Transitivity of `clauseLt`. -/
theorem clauseLt_trans {n : Nat} {a b c : Clause n}
    (hab : clauseLt a b = true) (hbc : clauseLt b c = true) :
    clauseLt a c = true := by
  induction a generalizing b c with
  | nil =>
      cases b with
      | nil => cases hab
      | cons _ _ =>
          cases c with
          | nil => cases hbc
          | cons _ _ => rfl
  | cons x xs ih =>
      cases b with
      | nil => cases hab
      | cons y ys =>
          cases c with
          | nil => cases hbc
          | cons z zs =>
              dsimp only [clauseLt] at hab hbc ⊢
              by_cases hxy : litCode x < litCode y
              · simp only [hxy, ↓reduceIte] at hab
                by_cases hyz : litCode y < litCode z
                · have hxz : litCode x < litCode z := Nat.lt_trans hxy hyz
                  simp only [hxz, ↓reduceIte]
                · simp only [hyz, ↓reduceIte] at hbc
                  by_cases hzy : litCode z < litCode y
                  · simp only [hzy, ↓reduceIte] at hbc; cases hbc
                  · have hxz : litCode x < litCode z := by omega
                    simp only [hxz, ↓reduceIte]
              · simp only [hxy, ↓reduceIte] at hab
                by_cases hyx : litCode y < litCode x
                · simp only [hyx, ↓reduceIte] at hab; cases hab
                · simp only [hyx, ↓reduceIte] at hab
                  have heqxy : litCode x = litCode y := by omega
                  rw [heqxy]
                  by_cases hyz : litCode y < litCode z
                  · simp only [hyz, ↓reduceIte]
                  · simp only [hyz, ↓reduceIte] at hbc ⊢
                    by_cases hzy : litCode z < litCode y
                    · simp only [hzy, ↓reduceIte] at hbc; cases hbc
                    · simp only [hzy, ↓reduceIte] at hbc ⊢
                      exact ih hab hbc

/-- Trichotomy of `clauseLt`: any two clauses satisfy `clauseLt a b`, `a = b`, or `clauseLt b a`. -/
theorem clauseLt_trichotomy {n : Nat} (a b : Clause n) :
    clauseLt a b = true ∨ a = b ∨ clauseLt b a = true := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil => exact Or.inr (Or.inl rfl)
      | cons _ _ => exact Or.inl rfl
  | cons x xs ih =>
      cases b with
      | nil => exact Or.inr (Or.inr rfl)
      | cons y ys =>
          by_cases hxy : litCode x < litCode y
          · exact Or.inl (by simp only [clauseLt, hxy, ↓reduceIte])
          · by_cases hyx : litCode y < litCode x
            · exact Or.inr (Or.inr (by simp only [clauseLt, hyx, ↓reduceIte]))
            · have hxeq : x = y := litCode_inj (by omega)
              subst hxeq
              rcases ih ys with h1 | rfl | h2
              · exact Or.inl (by simp only [clauseLt, Nat.lt_irrefl, ↓reduceIte, h1])
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (by simp only [clauseLt, Nat.lt_irrefl, ↓reduceIte, h2]))

/-- Insert a clause into a strictly `clauseLt`-sorted list, dropping duplicates. -/
def insertClauseSorted {n : Nat} (c : Clause n) : CNF n → CNF n
  | [] => [c]
  | d :: ds =>
      if clauseLt c d then c :: d :: ds
      else if c = d then d :: ds
      else d :: insertClauseSorted c ds

/-- Canonical sorted, deduplicated normal form of a CNF formula. -/
def canonCNF {n : Nat} : CNF n → CNF n :=
  List.foldr insertClauseSorted []

private theorem mem_insertClauseSorted {n : Nat} (c x : Clause n) (l : CNF n) :
    x ∈ insertClauseSorted c l ↔ x = c ∨ x ∈ l := by
  induction l with
  | nil => simp only [insertClauseSorted, List.mem_singleton, List.not_mem_nil, or_false]
  | cons d ds ih =>
      dsimp only [insertClauseSorted]
      split_ifs with h1 h2
      · simp only [List.mem_cons]
      · subst h2
        simp only [List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim Or.inl id⟩
      · simp only [List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | hm)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hm)
        · rintro (rfl | rfl | hm)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hm)

/-- Membership in `canonCNF F` coincides identically with membership in `F`. -/
theorem mem_canonCNF_iff {n : Nat} {F : CNF n} {c : Clause n} :
    c ∈ canonCNF F ↔ c ∈ F := by
  induction F with
  | nil => simp only [canonCNF, List.foldr_nil]
  | cons d ds ih =>
      simp only [canonCNF, List.foldr_cons, mem_insertClauseSorted, List.mem_cons]
      exact ⟨fun h => h.elim Or.inl (fun hm => Or.inr (ih.mp hm)),
        fun h => h.elim Or.inl (fun hm => Or.inr (ih.mpr hm))⟩

private theorem pairwise_insertClauseSorted {n : Nat} (c : Clause n) (l : CNF n)
    (hp : l.Pairwise (fun a b => clauseLt a b = true)) :
    (insertClauseSorted c l).Pairwise (fun a b => clauseLt a b = true) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons d ds ih =>
      obtain ⟨hd, hds⟩ := List.pairwise_cons.mp hp
      dsimp only [insertClauseSorted]
      split_ifs with h1 h2
      · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, hp⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact h1
        · exact clauseLt_trans h1 (hd y hy')
      · exact hp
      · have hdc : clauseLt d c = true := by
          rcases clauseLt_trichotomy c d with hc | heq | hd'
          · exfalso; exact h1 hc
          · exfalso; exact h2 heq
          · exact hd'
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih hds⟩
        rcases (mem_insertClauseSorted c y ds).mp hy with rfl | hy'
        · exact hdc
        · exact hd y hy'

/-- `canonCNF F` is strictly sorted under `clauseLt`. -/
theorem canonCNF_pairwise {n : Nat} (F : CNF n) :
    (canonCNF F).Pairwise (fun a b => clauseLt a b = true) := by
  induction F with
  | nil => exact List.Pairwise.nil
  | cons d ds ih => exact pairwise_insertClauseSorted d _ ih

private theorem eq_of_pairwise_same_mem {n : Nat} :
    ∀ {l₁ l₂ : CNF n},
      l₁.Pairwise (fun a b => clauseLt a b = true) →
      l₂.Pairwise (fun a b => clauseLt a b = true) →
      (∀ c, c ∈ l₁ ↔ c ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], d :: _, _, _, h => by
      exfalso; have := (h d).mpr List.mem_cons_self; cases this
  | c :: _, [], _, _, h => by
      exfalso; have := (h c).mp List.mem_cons_self; cases this
  | c :: cs, d :: ds, hp1, hp2, h => by
      obtain ⟨hc, hcs⟩ := List.pairwise_cons.mp hp1
      obtain ⟨hd, hds⟩ := List.pairwise_cons.mp hp2
      have hcd : c = d := by
        have hcm : c ∈ d :: ds := (h c).mp List.mem_cons_self
        have hdm : d ∈ c :: cs := (h d).mpr List.mem_cons_self
        rcases List.mem_cons.mp hcm with rfl | hcm'
        · rfl
        · rcases List.mem_cons.mp hdm with hEq | hdm'
          · exact hEq.symm
          · exfalso
            have h1 := hd c hcm'
            have h2 := hc d hdm'
            have hloop := clauseLt_trans h1 h2
            rw [clauseLt_irrefl] at hloop; cases hloop
      subst hcd
      have htail : ∀ x, x ∈ cs ↔ x ∈ ds := by
        intro x
        constructor
        · intro hx
          have hxm : x ∈ c :: ds := (h x).mp (List.mem_cons_of_mem c hx)
          rcases List.mem_cons.mp hxm with rfl | hx'
          · exfalso; have := hc x hx; rw [clauseLt_irrefl] at this; cases this
          · exact hx'
        · intro hx
          have hxm : x ∈ c :: cs := (h x).mpr (List.mem_cons_of_mem c hx)
          rcases List.mem_cons.mp hxm with rfl | hx'
          · exfalso; have := hd x hx; rw [clauseLt_irrefl] at this; cases this
          · exact hx'
      exact congrArg (c :: ·) (eq_of_pairwise_same_mem hcs hds htail)

/-- **Extensionality of Canonical CNFs:** `canonCNF F₁ = canonCNF F₂` iff `F₁` and `F₂` have the
exact same set of clauses. -/
theorem canonCNF_eq_iff {n : Nat} {F₁ F₂ : CNF n} :
    canonCNF F₁ = canonCNF F₂ ↔ ∀ c, c ∈ F₁ ↔ c ∈ F₂ := by
  constructor
  · intro heq c
    rw [← mem_canonCNF_iff (F := F₁), heq, mem_canonCNF_iff]
  · intro h
    refine eq_of_pairwise_same_mem (canonCNF_pairwise F₁) (canonCNF_pairwise F₂) fun c => ?_
    rw [mem_canonCNF_iff, mem_canonCNF_iff]
    exact h c

/-- Idempotence of `canonCNF`. -/
@[simp] theorem canonCNF_idem {n : Nat} (F : CNF n) :
    canonCNF (canonCNF F) = canonCNF F :=
  canonCNF_eq_iff.mpr fun _ => mem_canonCNF_iff

/-- Canonical syntactic residual CNF obtained by setting literal `l = true`. -/
def canonRestrictCNF {n : Nat} (F : CNF n) (l : Lit n) : CNF n :=
  canonCNF (restrictedCNF F l)

/-- Membership characterization for `canonRestrictCNF F l`. -/
theorem mem_canonRestrictCNF_iff {n : Nat} {F : CNF n} {l : Lit n} {c' : Clause n} :
    c' ∈ canonRestrictCNF F l ↔
      ∃ c ∈ F, l ∉ c ∧ c' = c.filter (fun x => decide (x ≠ negLit l)) := by
  rw [canonRestrictCNF, mem_canonCNF_iff, mem_restrictedCNF_iff]

/-- `canonRestrictCNF` respects `canonCNF` on its input. -/
@[simp] theorem canonRestrictCNF_canonCNF {n : Nat} (F : CNF n) (l : Lit n) :
    canonRestrictCNF (canonCNF F) l = canonRestrictCNF F l := by
  refine canonCNF_eq_iff.mpr fun c' => ?_
  simp only [mem_restrictedCNF_iff, mem_canonCNF_iff]

/-- `canonCNF F` has the exact same evaluation as `F` under every assignment. -/
theorem eval_canonCNF {n : Nat} (F : CNF n) (a : Assignment n) :
    CNF.eval (canonCNF F) a = CNF.eval F a := by
  cases h : CNF.eval F a with
  | true =>
      refine (CNF.eval_eq_true_iff _ a).mpr fun c hc => ?_
      exact (CNF.eval_eq_true_iff F a).mp h c (mem_canonCNF_iff.mp hc)
  | false =>
      cases h' : CNF.eval (canonCNF F) a with
      | false => rfl
      | true =>
          exfalso
          have hT : CNF.eval F a = true :=
            (CNF.eval_eq_true_iff F a).mpr fun c hc =>
              (CNF.eval_eq_true_iff _ a).mp h' c (mem_canonCNF_iff.mpr hc)
          rw [hT] at h; cases h

/-- If assignment `a` satisfies `F` and makes literal `l` true, then `a` satisfies
`canonRestrictCNF F l`. -/
theorem eval_canonRestrictCNF_of_true {n : Nat} {F : CNF n} {l : Lit n} {a : Assignment n}
    (hF : CNF.eval F a = true) (hl : l.eval a = true) :
    CNF.eval (canonRestrictCNF F l) a = true := by
  refine (CNF.eval_eq_true_iff _ a).mpr fun c' hc' => ?_
  obtain ⟨c, hc, _, rfl⟩ := mem_canonRestrictCNF_iff.mp hc'
  obtain ⟨x, hx_c, hx_eval⟩ :=
    (Clause.eval_eq_true_iff c a).mp ((CNF.eval_eq_true_iff F a).mp hF c hc)
  refine (Clause.eval_eq_true_iff _ a).mpr
    ⟨x, List.mem_filter.mpr ⟨hx_c, decide_eq_true ?_⟩, hx_eval⟩
  intro hneg
  rw [hneg] at hx_eval
  dsimp only [negLit, Lit.eval] at hx_eval hl
  cases hsign : l.sign <;> cases hval : a l.var <;>
    rw [hsign, hval] at hx_eval hl <;> simp at hx_eval hl

/-- Setting `l` eliminates variable `l.var` from `canonRestrictCNF F l`. -/
theorem varInCNF_canonRestrictCNF_self {n : Nat} (F : CNF n) (l : Lit n) :
    varInCNF l.var (canonRestrictCNF F l) = false := by
  cases h : varInCNF l.var (canonRestrictCNF F l) with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨c', hc', x, hx, hvar⟩ := varInCNF_eq_true_iff.mp h
      obtain ⟨c, _, hnl, rfl⟩ := mem_canonRestrictCNF_iff.mp hc'
      obtain ⟨hx_c, hne_dec⟩ := List.mem_filter.mp hx
      have hne : x ≠ negLit l := of_decide_eq_true hne_dec
      rcases x with ⟨vx, sx⟩; rcases l with ⟨vl, sl⟩
      dsimp only at hvar; subst hvar
      cases sx <;> cases sl
      · exact hnl hx_c
      · exact hne rfl
      · exact hne rfl
      · exact hnl hx_c

/-- Canonical residual CNF of `F` under a partial assignment `ρ`: delete clauses satisfied by `ρ`,
drop literals falsified by `ρ`, and canonicalize. -/
def residualUnderPartial {n : Nat} (F : CNF n) (ρ : PartialAssign n) : CNF n :=
  canonCNF ((F.filter (fun c => !(c.any (fun l => ρ l.var == some l.sign)))).map
    (fun c => c.filter (fun l => !(l.falsifiedBy ρ))))

/-- Membership characterization of `residualUnderPartial F ρ`. -/
theorem mem_residualUnderPartial_iff {n : Nat} {F : CNF n} {ρ : PartialAssign n} {c' : Clause n} :
    c' ∈ residualUnderPartial F ρ ↔
      ∃ c ∈ F, (∀ l ∈ c, ρ l.var ≠ some l.sign) ∧
        c' = c.filter (fun l => !(l.falsifiedBy ρ)) := by
  rw [residualUnderPartial, mem_canonCNF_iff, List.mem_map]
  constructor
  · rintro ⟨c, hcF, rfl⟩
    obtain ⟨hc, hns⟩ := List.mem_filter.mp hcF
    refine ⟨c, hc, fun l hl heq => ?_, rfl⟩
    have hany : c.any (fun l => ρ l.var == some l.sign) = true :=
      List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr heq⟩
    rw [hany] at hns; cases hns
  · rintro ⟨c, hc, hns, rfl⟩
    refine ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, rfl⟩
    cases hany : c.any (fun l => ρ l.var == some l.sign) with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp hany
        exact hns l hl (beq_iff_eq.mp hle)

/-- `residualUnderPartial F (emptyAssign n) = canonCNF F`. -/
theorem residualUnderPartial_empty {n : Nat} (F : CNF n) :
    residualUnderPartial F (emptyAssign n) = canonCNF F := by
  refine canonCNF_eq_iff.mpr fun c' => ?_
  rw [← mem_canonCNF_iff, ← residualUnderPartial, mem_residualUnderPartial_iff]
  constructor
  · rintro ⟨c, hc, _, rfl⟩
    have hfilt : c.filter (fun l => !(l.falsifiedBy (emptyAssign n))) = c :=
      List.filter_eq_self.mpr fun _ _ => rfl
    rwa [hfilt]
  · intro hc
    refine ⟨c', hc, (fun _ _ h => by cases h), ?_⟩
    exact (List.filter_eq_self.mpr fun _ _ => rfl).symm

/-- Restricting `residualUnderPartial F ρ` by an unassigned variable `v` equals
`residualUnderPartial F (assignSet ρ v b)`. -/
theorem canonRestrictCNF_residualUnderPartial {n : Nat} (F : CNF n) (ρ : PartialAssign n)
    (v : Fin n) (hnone : ρ v = none) (b : Bool) :
    canonRestrictCNF (residualUnderPartial F ρ) ⟨v, b⟩ =
      residualUnderPartial F (assignSet ρ v b) := by
  have hfilt : ∀ c : Clause n,
      (c.filter (fun l => !(l.falsifiedBy ρ))).filter (fun x => decide (x ≠ negLit ⟨v, b⟩)) =
        c.filter (fun l => !(l.falsifiedBy (assignSet ρ v b))) := by
    intro c
    rw [List.filter_filter]
    refine List.filter_congr fun l _ => ?_
    dsimp only [Lit.falsifiedBy, negLit]
    by_cases hv : l.var = v
    · rcases l with ⟨vl, sl⟩; dsimp only at hv; subst hv
      rw [hnone, assignSet_self]
      cases sl <;> cases b <;> simp
    · rw [assignSet_ne ρ hv]
      have hne : l ≠ ⟨v, !b⟩ := fun heq => hv (congrArg Lit.var heq)
      simp only [hne, ne_eq, not_false_eq_true, decide_true, Bool.true_and]
  refine canonCNF_eq_iff.mpr fun c' => ?_
  rw [← mem_canonCNF_iff, ← canonRestrictCNF, mem_canonRestrictCNF_iff]
  rw [← mem_canonCNF_iff, ← residualUnderPartial, mem_residualUnderPartial_iff]
  constructor
  · rintro ⟨c₁, hc₁, hnl, rfl⟩
    obtain ⟨c, hcF, hns, rfl⟩ := mem_residualUnderPartial_iff.mp hc₁
    refine ⟨c, hcF, fun l hl heq => ?_, hfilt c⟩
    by_cases hv : l.var = v
    · rw [hv, assignSet_self, Option.some.injEq] at heq
      have hleq : l = ⟨v, b⟩ := by cases l; simp only [Lit.mk.injEq]; exact ⟨hv, heq.symm⟩
      subst hleq
      refine hnl (List.mem_filter.mpr ⟨hl, ?_⟩)
      dsimp only [Lit.falsifiedBy]; rw [hnone]; rfl
    · rw [assignSet_ne ρ hv] at heq
      exact hns l hl heq
  · rintro ⟨c, hcF, hns, rfl⟩
    refine ⟨c.filter (fun l => !(l.falsifiedBy ρ)), ?_, ?_, (hfilt c).symm⟩
    · refine mem_residualUnderPartial_iff.mpr ⟨c, hcF, fun l hl heq => ?_, rfl⟩
      have hne : l.var ≠ v := fun hv => by rw [hv, hnone] at heq; cases heq
      exact hns l hl (by rw [assignSet_ne ρ hne]; exact heq)
    · intro hm
      obtain ⟨hl, _⟩ := List.mem_filter.mp hm
      exact hns ⟨v, b⟩ hl (by rw [assignSet_self])

/-- Decidable check that two CNFs `F₁` and `F₂` share no propositional variables. -/
def cnfsVarDisjoint {n : Nat} (F₁ F₂ : CNF n) : Bool :=
  F₁.all fun c₁ => c₁.all fun l₁ =>
    F₂.all fun c₂ => c₂.all fun l₂ => decide (l₁.var ≠ l₂.var)

/-- Relational characterization of `cnfsVarDisjoint F₁ F₂ = true`. -/
theorem cnfsVarDisjoint_iff {n : Nat} {F₁ F₂ : CNF n} :
    cnfsVarDisjoint F₁ F₂ = true ↔
      ∀ c₁ ∈ F₁, ∀ l₁ ∈ c₁, ∀ c₂ ∈ F₂, ∀ l₂ ∈ c₂, l₁.var ≠ l₂.var := by
  simp only [cnfsVarDisjoint, List.all_eq_true, decide_eq_true_eq]

/-- Decidable list-subset check for CNFs (`F₁ ⊆ F₂`). -/
def cnfSubsetBool {n : Nat} (F₁ F₂ : CNF n) : Bool :=
  F₁.all fun c => decide (c ∈ F₂)

/-- Relational characterization of `cnfSubsetBool F₁ F₂ = true`. -/
theorem cnfSubsetBool_iff {n : Nat} {F₁ F₂ : CNF n} :
    cnfSubsetBool F₁ F₂ = true ↔ ∀ c ∈ F₁, c ∈ F₂ := by
  simp only [cnfSubsetBool, List.all_eq_true, decide_eq_true_eq]

/-- Decidable check that `F = F₁ ⊔ F₂` is a variable-disjoint connected-component split of `F`. -/
def isCompSplit {n : Nat} (F F₁ F₂ : CNF n) : Bool :=
  cnfSubsetBool F₁ F && cnfSubsetBool F₂ F &&
  F.all (fun c => decide (c ∈ F₁) || decide (c ∈ F₂)) &&
  cnfsVarDisjoint F₁ F₂

/-- Soundness of connected-component splitting: if `isCompSplit F F₁ F₂ = true` and `a` satisfies
`F`, then `a` satisfies `F₁`. -/
theorem eval_of_isCompSplit {n : Nat} {F F₁ F₂ : CNF n} {a : Assignment n}
    (hs : isCompSplit F F₁ F₂ = true) (hF : CNF.eval F a = true) :
    CNF.eval F₁ a = true := by
  simp only [isCompSplit, Bool.and_eq_true, cnfSubsetBool_iff] at hs
  refine (CNF.eval_eq_true_iff F₁ a).mpr fun c hc => ?_
  exact (CNF.eval_eq_true_iff F a).mp hF c (hs.1.1.1 c hc)

/-! ## Section 2: Syntactic Residual Formula Caching (`FormulaCacheProof`) & Component Caching
(`CompCacheProof`) -/

/-- A node in a topologically ordered syntactic **Formula Caching (`FormulaCacheProof`)** DAG over
`n` variables. Each node carries its canonical residual CNF `formula : CNF n`; identical canonical
residual CNFs encountered along distinct search paths share a single cache entry. -/
inductive FCNode (n : Nat) where
  | emptyClause (F : CNF n)
  | unitProp (F : CNF n) (l : Lit n) (child : Nat)
  | branch (F : CNF n) (v : Fin n) (onFalse onTrue : Nat)
  deriving DecidableEq, Repr

/-- Residual CNF formula attached to a `FCNode`. -/
def FCNode.formula {n : Nat} : FCNode n → CNF n
  | .emptyClause F => F
  | .unitProp F _ _ => F
  | .branch F _ _ _ => F

/-- Local validity check for a single `FCNode` relative to the formulas `prev` of strictly earlier
DAG indices. Notice `branch` does not require `v` to be live only via `varInCNF`, permitting
branching on any variable `v : Fin n` (when `v` does not occur in `F`, both restrictions equal
`canonCNF F`; in standard read-once execution `varInCNF v F = true` ensures strict progress). -/
def fcNodeValid {n : Nat} (prev : List (CNF n)) : FCNode n → Bool
  | .emptyClause F => decide ([] ∈ F)
  | .unitProp F l child =>
      decide ([l] ∈ F) &&
      match prev[child]? with
      | some F' => decide (F' = canonRestrictCNF F l)
      | none => false
  | .branch F v iF iT =>
      match prev[iF]?, prev[iT]? with
      | some FF, some FT =>
          decide (FF = canonRestrictCNF F ⟨v, false⟩) &&
          decide (FT = canonRestrictCNF F ⟨v, true⟩)
      | _, _ => false

/-- Validate a topologically ordered list of `FCNode`s, accumulating their residual formulas. -/
def fcNodesValid {n : Nat} : List (CNF n) → List (FCNode n) → Bool
  | _, [] => true
  | prev, nd :: nds =>
      fcNodeValid prev nd && fcNodesValid (prev ++ [nd.formula]) nds

/-- Valid subsumption-free syntactic **Formula Caching Refutation (`FormulaCacheProof cnf`)**:
a non-empty topologically ordered DAG of `FCNode`s whose root (`nodes.getLast nonempty`) carries
`canonCNF cnf`. -/
structure FormulaCacheProof {n : Nat} (cnf : CNF n) where
  nodes : List (FCNode n)
  valid : fcNodesValid [] nodes = true
  nonempty : nodes ≠ []
  root_formula : (nodes.getLast nonempty).formula = canonCNF cnf

/-- Number of cached DAG nodes in a `FormulaCacheProof`. -/
def FormulaCacheProof.size {n : Nat} {cnf : CNF n} (P : FormulaCacheProof cnf) : Nat :=
  P.nodes.length

/-- Every `FormulaCacheProof` has size at least `1`. -/
theorem FormulaCacheProof.one_le_size {n : Nat} {cnf : CNF n} (P : FormulaCacheProof cnf) :
    1 ≤ P.size :=
  List.length_pos_of_ne_nil P.nonempty

/-- Append distribution law for `fcNodesValid`. -/
theorem fcNodesValid_append {n : Nat} (prev : List (CNF n))
    (ns₁ ns₂ : List (FCNode n)) :
    fcNodesValid prev (ns₁ ++ ns₂) =
      (fcNodesValid prev ns₁ && fcNodesValid (prev ++ ns₁.map FCNode.formula) ns₂) := by
  induction ns₁ generalizing prev with
  | nil => simp only [List.nil_append, List.map_nil, List.append_nil, fcNodesValid, Bool.true_and]
  | cons nd ns ih =>
      rw [List.cons_append, List.map_cons, fcNodesValid, fcNodesValid, ih]
      simp only [List.append_assoc, List.singleton_append, Bool.and_assoc]

/-- Prefix extraction lemma for `fcNodesValid`: every node at index `i < nodes.length` satisfies
`fcNodeValid` against the formulas of `nodes.take i`. -/
theorem fcNodesValid_at {n : Nat} {nodes : List (FCNode n)} (hv : fcNodesValid [] nodes = true)
    {i : Nat} {nd : FCNode n} (hget : nodes[i]? = some nd) :
    fcNodeValid ((nodes.take i).map FCNode.formula) nd = true := by
  obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hget
  have hsplit : nodes = nodes.take i ++ [nd] ++ nodes.drop (i + 1) := by
    have hdrop : nodes.drop i = nd :: nodes.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi, hval]
    rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]
  rw [hsplit, fcNodesValid_append, fcNodesValid_append] at hv
  simp only [List.nil_append, fcNodesValid, Bool.and_eq_true] at hv
  exact hv.1.2.1

/-- Strong-induction evaluation soundness for `fcNodesValid`: every node in a valid `FCNode` DAG
has an unsatisfiable residual CNF. -/
theorem fcNodesValid_unsat_at {n : Nat} {nodes : List (FCNode n)}
    (hv : fcNodesValid [] nodes = true) :
    ∀ i (_hi : i < nodes.length) (nd : FCNode n), nodes[i]? = some nd →
      CNF.Unsatisfiable nd.formula := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi nd hget a
      have hloc := fcNodesValid_at hv hget
      let prevF := (nodes.take i).map FCNode.formula
      change fcNodeValid prevF nd = true at hloc
      cases hF : CNF.eval nd.formula a with
      | false => rfl
      | true =>
          exfalso
          cases nd with
          | emptyClause F =>
              have hnil : [] ∈ F := of_decide_eq_true hloc
              have hc := (CNF.eval_eq_true_iff F a).mp hF [] hnil
              cases hc
          | unitProp F l child =>
              simp only [fcNodeValid, Bool.and_eq_true, decide_eq_true_eq] at hloc
              obtain ⟨hunit, hch⟩ := hloc
              have hl : l.eval a = true := by
                have hc := (CNF.eval_eq_true_iff F a).mp hF [l] hunit
                simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hc
                exact hc
              rcases hgetC : prevF[child]? with _ | F'
              · rw [hgetC] at hch; cases hch
              · rw [hgetC] at hch
                have hFeq : F' = canonRestrictCNF F l := of_decide_eq_true hch
                have hlt : child < i := by
                  have h1 := (List.getElem?_eq_some_iff.mp hgetC).1
                  dsimp only [prevF] at h1
                  rw [List.length_map, List.length_take] at h1; omega
                have hgetN : nodes[child]? = some nodes[child] :=
                  List.getElem?_eq_getElem (Nat.lt_trans hlt hi)
                have hF'eq : nodes[child].formula = F' := by
                  dsimp only [prevF] at hgetC
                  rw [List.getElem?_map, List.getElem?_take_of_lt hlt, hgetN] at hgetC
                  exact Option.some.inj hgetC
                dsimp only [FCNode.formula] at hF
                have hsat := eval_canonRestrictCNF_of_true hF hl
                have huns := ih child hlt (Nat.lt_trans hlt hi) nodes[child] hgetN a
                rw [hF'eq, hFeq, hsat] at huns; cases huns
          | branch F v iF iT =>
              dsimp only [fcNodeValid] at hloc
              rcases hgetF : prevF[iF]? with _ | FF
              · rw [hgetF] at hloc; cases hloc
              · rcases hgetT : prevF[iT]? with _ | FT
                · rw [hgetF, hgetT] at hloc; cases hloc
                · rw [hgetF, hgetT] at hloc
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
                  have hltF : iF < i := by
                    have h1 := (List.getElem?_eq_some_iff.mp hgetF).1
                    dsimp only [prevF] at h1
                    rw [List.length_map, List.length_take] at h1; omega
                  have hltT : iT < i := by
                    have h1 := (List.getElem?_eq_some_iff.mp hgetT).1
                    dsimp only [prevF] at h1
                    rw [List.length_map, List.length_take] at h1; omega
                  dsimp only [FCNode.formula] at hF
                  cases hav : a v with
                  | false =>
                      have hgetN : nodes[iF]? = some nodes[iF] :=
                        List.getElem?_eq_getElem (Nat.lt_trans hltF hi)
                      have hFFeq : nodes[iF].formula = FF := by
                        dsimp only [prevF] at hgetF
                        rw [List.getElem?_map, List.getElem?_take_of_lt hltF, hgetN] at hgetF
                        exact Option.some.inj hgetF
                      have hl : (⟨v, false⟩ : Lit n).eval a = true := by
                        dsimp only [Lit.eval]; rw [hav]; rfl
                      have hsat := eval_canonRestrictCNF_of_true hF hl
                      have huns := ih iF hltF (Nat.lt_trans hltF hi) nodes[iF] hgetN a
                      rw [hFFeq, hloc.1, hsat] at huns; cases huns
                  | true =>
                      have hgetN : nodes[iT]? = some nodes[iT] :=
                        List.getElem?_eq_getElem (Nat.lt_trans hltT hi)
                      have hFTeq : nodes[iT].formula = FT := by
                        dsimp only [prevF] at hgetT
                        rw [List.getElem?_map, List.getElem?_take_of_lt hltT, hgetN] at hgetT
                        exact Option.some.inj hgetT
                      have hl : (⟨v, true⟩ : Lit n).eval a = true := by
                        dsimp only [Lit.eval]; rw [hav]; rfl
                      have hsat := eval_canonRestrictCNF_of_true hF hl
                      have huns := ih iT hltT (Nat.lt_trans hltT hi) nodes[iT] hgetN a
                      rw [hFTeq, hloc.2, hsat] at huns; cases huns

/-- **100% Choice-Free Semantic Soundness of `FormulaCacheProof`:**
every valid syntactic formula-caching refutation certifies `cnf.Unsatisfiable`. -/
theorem formulaCache_sound {n : Nat} {cnf : CNF n} (P : FormulaCacheProof cnf) :
    CNF.Unsatisfiable cnf := by
  intro a
  have hpos : 0 < P.nodes.length := P.one_le_size
  have hget : P.nodes[P.nodes.length - 1]? = some (P.nodes.getLast P.nonempty) := by
    rw [List.getElem?_eq_getElem (by omega), List.getLast_eq_getElem]
  have huns := fcNodesValid_unsat_at P.valid (P.nodes.length - 1) (by omega) _ hget a
  rw [P.root_formula, eval_canonCNF] at huns
  exact huns

/-- Word-level soundness of `FormulaCacheProof` wired to `OptimalProofSystems.unSatWord`. -/
theorem formulaCache_sound_unSatWord {n : Nat} {cnf : CNF n} (P : FormulaCacheProof cnf) :
    unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (formulaCache_sound P)

/-- Syntactic Formula Caching packaged as a `CNFProofSystem`. -/
def formulaCacheSystem : CNFProofSystem where
  Proof := FormulaCacheProof
  size := FormulaCacheProof.size
  sound := formulaCache_sound

/-- A node in a **Component Caching (`CompCacheProof`)** DAG, extending `FCNode` with
connected-component splitting (`compSplit F F₁ F₂ child`, modeling `#SAT` / `Decision-DNNF`
component decomposition). -/
inductive CCNode (n : Nat) where
  | emptyClause (F : CNF n)
  | unitProp (F : CNF n) (l : Lit n) (child : Nat)
  | branch (F : CNF n) (v : Fin n) (onFalse onTrue : Nat)
  | compSplit (F F₁ F₂ : CNF n) (child : Nat)
  deriving DecidableEq, Repr

/-- Residual CNF formula attached to a `CCNode`. -/
def CCNode.formula {n : Nat} : CCNode n → CNF n
  | .emptyClause F => F
  | .unitProp F _ _ => F
  | .branch F _ _ _ => F
  | .compSplit F _ _ _ => F

/-- Local validity check for a single `CCNode` relative to strictly earlier formulas `prev`. -/
def ccNodeValid {n : Nat} (prev : List (CNF n)) : CCNode n → Bool
  | .emptyClause F => decide ([] ∈ F)
  | .unitProp F l child =>
      decide ([l] ∈ F) &&
      match prev[child]? with
      | some F' => decide (F' = canonRestrictCNF F l)
      | none => false
  | .branch F v iF iT =>
      match prev[iF]?, prev[iT]? with
      | some FF, some FT =>
          decide (FF = canonRestrictCNF F ⟨v, false⟩) &&
          decide (FT = canonRestrictCNF F ⟨v, true⟩)
      | _, _ => false
  | .compSplit F F₁ F₂ child =>
      isCompSplit F F₁ F₂ &&
      match prev[child]? with
      | some F' => decide (F' = canonCNF F₁)
      | none => false

/-- Validate a topologically ordered list of `CCNode`s. -/
def ccNodesValid {n : Nat} : List (CNF n) → List (CCNode n) → Bool
  | _, [] => true
  | prev, nd :: nds =>
      ccNodeValid prev nd && ccNodesValid (prev ++ [nd.formula]) nds

/-- Valid **Component Caching (`CompCacheProof cnf`)** / Decision-DNNF refutation:
a topologically ordered DAG of `CCNode`s whose root carries `canonCNF cnf`. -/
structure CompCacheProof {n : Nat} (cnf : CNF n) where
  nodes : List (CCNode n)
  valid : ccNodesValid [] nodes = true
  nonempty : nodes ≠ []
  root_formula : (nodes.getLast nonempty).formula = canonCNF cnf

/-- Number of cached DAG nodes in a `CompCacheProof`. -/
def CompCacheProof.size {n : Nat} {cnf : CNF n} (P : CompCacheProof cnf) : Nat :=
  P.nodes.length

/-- Every `CompCacheProof` has size at least `1`. -/
theorem CompCacheProof.one_le_size {n : Nat} {cnf : CNF n} (P : CompCacheProof cnf) :
    1 ≤ P.size :=
  List.length_pos_of_ne_nil P.nonempty

/-- Append distribution law for `ccNodesValid`. -/
theorem ccNodesValid_append {n : Nat} (prev : List (CNF n))
    (ns₁ ns₂ : List (CCNode n)) :
    ccNodesValid prev (ns₁ ++ ns₂) =
      (ccNodesValid prev ns₁ && ccNodesValid (prev ++ ns₁.map CCNode.formula) ns₂) := by
  induction ns₁ generalizing prev with
  | nil => simp only [List.nil_append, List.map_nil, List.append_nil, ccNodesValid, Bool.true_and]
  | cons nd ns ih =>
      rw [List.cons_append, List.map_cons, ccNodesValid, ccNodesValid, ih]
      simp only [List.append_assoc, List.singleton_append, Bool.and_assoc]

/-- Prefix extraction lemma for `ccNodesValid`. -/
theorem ccNodesValid_at {n : Nat} {nodes : List (CCNode n)} (hv : ccNodesValid [] nodes = true)
    {i : Nat} {nd : CCNode n} (hget : nodes[i]? = some nd) :
    ccNodeValid ((nodes.take i).map CCNode.formula) nd = true := by
  obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hget
  have hsplit : nodes = nodes.take i ++ [nd] ++ nodes.drop (i + 1) := by
    have hdrop : nodes.drop i = nd :: nodes.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi, hval]
    rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]
  rw [hsplit, ccNodesValid_append, ccNodesValid_append] at hv
  simp only [List.nil_append, ccNodesValid, Bool.and_eq_true] at hv
  exact hv.1.2.1

/-- Strong-induction soundness for `ccNodesValid`. -/
theorem ccNodesValid_unsat_at {n : Nat} {nodes : List (CCNode n)}
    (hv : ccNodesValid [] nodes = true) :
    ∀ i (_hi : i < nodes.length) (nd : CCNode n), nodes[i]? = some nd →
      CNF.Unsatisfiable nd.formula := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi nd hget a
      have hloc := ccNodesValid_at hv hget
      let prevF := (nodes.take i).map CCNode.formula
      change ccNodeValid prevF nd = true at hloc
      cases hF : CNF.eval nd.formula a with
      | false => rfl
      | true =>
          exfalso
          cases nd with
          | emptyClause F =>
              have hnil : [] ∈ F := of_decide_eq_true hloc
              have hc := (CNF.eval_eq_true_iff F a).mp hF [] hnil
              cases hc
          | unitProp F l child =>
              simp only [ccNodeValid, Bool.and_eq_true, decide_eq_true_eq] at hloc
              obtain ⟨hunit, hch⟩ := hloc
              have hl : l.eval a = true := by
                have hc := (CNF.eval_eq_true_iff F a).mp hF [l] hunit
                simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false] at hc
                exact hc
              rcases hgetC : prevF[child]? with _ | F'
              · rw [hgetC] at hch; cases hch
              · rw [hgetC] at hch
                have hFeq : F' = canonRestrictCNF F l := of_decide_eq_true hch
                have hlt : child < i := by
                  have h1 := (List.getElem?_eq_some_iff.mp hgetC).1
                  dsimp only [prevF] at h1
                  rw [List.length_map, List.length_take] at h1; omega
                have hgetN : nodes[child]? = some nodes[child] :=
                  List.getElem?_eq_getElem (Nat.lt_trans hlt hi)
                have hF'eq : nodes[child].formula = F' := by
                  dsimp only [prevF] at hgetC
                  rw [List.getElem?_map, List.getElem?_take_of_lt hlt, hgetN] at hgetC
                  exact Option.some.inj hgetC
                dsimp only [CCNode.formula] at hF
                have hsat := eval_canonRestrictCNF_of_true hF hl
                have huns := ih child hlt (Nat.lt_trans hlt hi) nodes[child] hgetN a
                rw [hF'eq, hFeq, hsat] at huns; cases huns
          | branch F v iF iT =>
              dsimp only [ccNodeValid] at hloc
              rcases hgetF : prevF[iF]? with _ | FF
              · rw [hgetF] at hloc; cases hloc
              · rcases hgetT : prevF[iT]? with _ | FT
                · rw [hgetF, hgetT] at hloc; cases hloc
                · rw [hgetF, hgetT] at hloc
                  simp only [Bool.and_eq_true, decide_eq_true_eq] at hloc
                  have hltF : iF < i := by
                    have h1 := (List.getElem?_eq_some_iff.mp hgetF).1
                    dsimp only [prevF] at h1
                    rw [List.length_map, List.length_take] at h1; omega
                  have hltT : iT < i := by
                    have h1 := (List.getElem?_eq_some_iff.mp hgetT).1
                    dsimp only [prevF] at h1
                    rw [List.length_map, List.length_take] at h1; omega
                  dsimp only [CCNode.formula] at hF
                  cases hav : a v with
                  | false =>
                      have hgetN : nodes[iF]? = some nodes[iF] :=
                        List.getElem?_eq_getElem (Nat.lt_trans hltF hi)
                      have hFFeq : nodes[iF].formula = FF := by
                        dsimp only [prevF] at hgetF
                        rw [List.getElem?_map, List.getElem?_take_of_lt hltF, hgetN] at hgetF
                        exact Option.some.inj hgetF
                      have hl : (⟨v, false⟩ : Lit n).eval a = true := by
                        dsimp only [Lit.eval]; rw [hav]; rfl
                      have hsat := eval_canonRestrictCNF_of_true hF hl
                      have huns := ih iF hltF (Nat.lt_trans hltF hi) nodes[iF] hgetN a
                      rw [hFFeq, hloc.1, hsat] at huns; cases huns
                  | true =>
                      have hgetN : nodes[iT]? = some nodes[iT] :=
                        List.getElem?_eq_getElem (Nat.lt_trans hltT hi)
                      have hFTeq : nodes[iT].formula = FT := by
                        dsimp only [prevF] at hgetT
                        rw [List.getElem?_map, List.getElem?_take_of_lt hltT, hgetN] at hgetT
                        exact Option.some.inj hgetT
                      have hl : (⟨v, true⟩ : Lit n).eval a = true := by
                        dsimp only [Lit.eval]; rw [hav]; rfl
                      have hsat := eval_canonRestrictCNF_of_true hF hl
                      have huns := ih iT hltT (Nat.lt_trans hltT hi) nodes[iT] hgetN a
                      rw [hFTeq, hloc.2, hsat] at huns; cases huns
          | compSplit F F₁ F₂ child =>
              simp only [ccNodeValid, Bool.and_eq_true] at hloc
              obtain ⟨hsp, hch⟩ := hloc
              rcases hgetC : prevF[child]? with _ | F'
              · rw [hgetC] at hch; cases hch
              · rw [hgetC] at hch
                have hFeq : F' = canonCNF F₁ := of_decide_eq_true hch
                have hlt : child < i := by
                  have h1 := (List.getElem?_eq_some_iff.mp hgetC).1
                  dsimp only [prevF] at h1
                  rw [List.length_map, List.length_take] at h1; omega
                have hgetN : nodes[child]? = some nodes[child] :=
                  List.getElem?_eq_getElem (Nat.lt_trans hlt hi)
                have hF'eq : nodes[child].formula = F' := by
                  dsimp only [prevF] at hgetC
                  rw [List.getElem?_map, List.getElem?_take_of_lt hlt, hgetN] at hgetC
                  exact Option.some.inj hgetC
                have hsat1 : CNF.eval (canonCNF F₁) a = true := by
                  rw [eval_canonCNF]; exact eval_of_isCompSplit hsp hF
                have huns := ih child hlt (Nat.lt_trans hlt hi) nodes[child] hgetN a
                rw [hF'eq, hFeq, hsat1] at huns; cases huns

/-- **100% Choice-Free Semantic Soundness of `CompCacheProof`:**
every valid component-caching (Decision-DNNF) refutation certifies `cnf.Unsatisfiable`. -/
theorem compCache_sound {n : Nat} {cnf : CNF n} (P : CompCacheProof cnf) :
    CNF.Unsatisfiable cnf := by
  intro a
  have hpos : 0 < P.nodes.length := P.one_le_size
  have hget : P.nodes[P.nodes.length - 1]? = some (P.nodes.getLast P.nonempty) := by
    rw [List.getElem?_eq_getElem (by omega), List.getLast_eq_getElem]
  have huns := ccNodesValid_unsat_at P.valid (P.nodes.length - 1) (by omega) _ hget a
  rw [P.root_formula, eval_canonCNF] at huns
  exact huns

/-- Word-level soundness of `CompCacheProof` wired to `OptimalProofSystems.unSatWord`. -/
theorem compCache_sound_unSatWord {n : Nat} {cnf : CNF n} (P : CompCacheProof cnf) :
    unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (compCache_sound P)

/-- Component Caching packaged as a `CNFProofSystem`. -/
def compCacheSystem : CNFProofSystem where
  Proof := CompCacheProof
  size := CompCacheProof.size
  sound := compCache_sound

/-- Embed a single `FCNode` into `CCNode`. -/
def FCNode.toCCNode {n : Nat} : FCNode n → CCNode n
  | .emptyClause F => .emptyClause F
  | .unitProp F l child => .unitProp F l child
  | .branch F v iF iT => .branch F v iF iT

private theorem fcNodesValid_toCC {n : Nat} (prev : List (CNF n)) (nds : List (FCNode n))
    (hv : fcNodesValid prev nds = true) :
    ccNodesValid prev (nds.map FCNode.toCCNode) = true := by
  induction nds generalizing prev with
  | nil => rfl
  | cons nd ns ih =>
      simp only [fcNodesValid, Bool.and_eq_true] at hv
      have hform : nd.toCCNode.formula = nd.formula := by cases nd <;> rfl
      have h1 : ccNodeValid prev nd.toCCNode = true := by
        cases nd <;> exact hv.1
      simp only [List.map_cons, ccNodesValid, Bool.and_eq_true, hform]
      exact ⟨h1, ih (prev ++ [nd.formula]) hv.2⟩

/-- **Exact Size-Preserving Embedding `FormulaCache → CompCache`:**
every `FormulaCacheProof cnf` embeds into `CompCacheProof cnf` with identical node count. -/
def formulaCacheToCompCache {n : Nat} {cnf : CNF n} (P : FormulaCacheProof cnf) :
    CompCacheProof cnf where
  nodes := P.nodes.map FCNode.toCCNode
  valid := fcNodesValid_toCC [] P.nodes P.valid
  nonempty := fun h => P.nonempty (List.map_eq_nil_iff.mp h)
  root_formula := by
    rw [List.getLast_map]
    have hform : (P.nodes.getLast P.nonempty).toCCNode.formula =
        (P.nodes.getLast P.nonempty).formula := by
      cases P.nodes.getLast P.nonempty <;> rfl
    rw [hform, P.root_formula]

/-- `formulaCacheToCompCache` preserves proof size identically. -/
theorem formulaCacheToCompCache_size {n : Nat} {cnf : CNF n} (P : FormulaCacheProof cnf) :
    (formulaCacheToCompCache P).size = P.size :=
  List.length_map _

/-- **`FormulaCache ≤_p CompCache`:** Component Caching `p`-simulates Syntactic Formula Caching. -/
theorem compCache_p_simulates_formulaCache :
    PSimulates compCacheSystem formulaCacheSystem :=
  ⟨1, 1, fun P => ⟨formulaCacheToCompCache P, by
    have hsz := formulaCacheToCompCache_size P
    dsimp only [compCacheSystem, formulaCacheSystem]
    simp only [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-! ### Uncached DPLL (`DPLLRefutation`) Equivalence with `TreeRes` & Embedding into `FormulaCache` -/

/-- Uncached DPLL (`DPLLRefutation`) packaged as a `CNFProofSystem` (node count `d.tree.size`). -/
def dpllNoCacheSystem : CNFProofSystem where
  Proof := DPLLRefutation
  size := fun d => d.tree.size
  sound := fun d => dpll_sound d.valid

/-- **`TreeRes ≡_p DPLL_no_cache`:** Tree-Like Resolution and uncached DPLL are linearly
`p`-equivalent. -/
theorem treeRes_p_equiv_dpllNoCache :
    PSimulates treeResSystem dpllNoCacheSystem ∧ PSimulates dpllNoCacheSystem treeResSystem := by
  constructor
  · refine ⟨2, 1, fun d => ⟨d.toTreeRes, ?_⟩⟩
    have h1 : d.toTreeRes.tree.leaves ≤ d.tree.leaves :=
      dpllToTreeRes_leaves_le d.tree (emptyAssign _)
    have h2 : d.toTreeRes.tree.size ≤ 2 * d.toTreeRes.tree.leaves := by
      suffices ∀ (t : TreeResTree _), t.size + 1 = 2 * t.leaves by
        have := this d.toTreeRes.tree; omega
      intro t
      induction t with
      | leaf _ => rfl
      | resolve _ _ _ _ ihL ihR => simp only [TreeResTree.size, TreeResTree.leaves]; omega
    have h3 : d.tree.leaves ≤ d.tree.size := d.tree.leaves_le_size
    dsimp only [treeResSystem, dpllNoCacheSystem]
    simp only [Nat.pow_one]; omega
  · refine ⟨2, 1, fun t => ⟨t.toDPLL, ?_⟩⟩
    have h1 : t.toDPLL.tree.leaves ≤ t.tree.leaves :=
      treeResToDPLL_leaves_le t.tree (emptyAssign _)
    have h2 : t.toDPLL.tree.size ≤ 2 * t.toDPLL.tree.leaves :=
      dpllTree_size_le_two_mul_leaves t.toDPLL.tree
    have h3 : t.tree.leaves ≤ t.tree.size := t.tree.leaves_le_size
    dsimp only [treeResSystem, dpllNoCacheSystem]
    simp only [Nat.pow_one]; omega

/-- Shift child indices of a `FCNode` by an offset `off`. -/
def shiftFCNode {n : Nat} (off : Nat) : FCNode n → FCNode n
  | .emptyClause F => .emptyClause F
  | .unitProp F l c => .unitProp F l (c + off)
  | .branch F v iF iT => .branch F v (iF + off) (iT + off)

private theorem shiftFCNode_formula {n : Nat} (off : Nat) (nd : FCNode n) :
    (shiftFCNode off nd).formula = nd.formula := by
  cases nd <;> rfl

private theorem fcNodesValid_shift {n : Nat} (pref : List (CNF n)) (nds : List (FCNode n))
    (acc : List (CNF n)) (hv : fcNodesValid acc nds = true) :
    fcNodesValid (pref ++ acc) (nds.map (shiftFCNode pref.length)) = true := by
  induction nds generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      simp only [fcNodesValid, Bool.and_eq_true] at hv
      have h1 : fcNodeValid (pref ++ acc) (shiftFCNode pref.length nd) = true := by
        cases nd with
        | emptyClause F => exact hv.1
        | unitProp F l c =>
            simp only [shiftFCNode, fcNodeValid, Bool.and_eq_true] at hv ⊢
            refine ⟨hv.1.1, ?_⟩
            rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
            exact hv.1.2
        | branch F v iF iT =>
            dsimp only [shiftFCNode, fcNodeValid] at hv ⊢
            rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel,
              List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
            exact hv.1
      simp only [List.map_cons, fcNodesValid, Bool.and_eq_true, shiftFCNode_formula,
        List.append_assoc]
      exact ⟨h1, ih (acc ++ [nd.formula]) hv.2⟩

/-- Post-order compilation of a `DPLLTree n` into a `FCNode n` DAG relative to `(cnf, ρ)`. -/
def dpllToFCNodes {n : Nat} (cnf : CNF n) : DPLLTree n → PartialAssign n → List (FCNode n)
  | .falsified _, ρ => [.emptyClause (residualUnderPartial cnf ρ)]
  | .branch v l r, ρ =>
      let nl := dpllToFCNodes cnf l (assignSet ρ v false)
      let nr := dpllToFCNodes cnf r (assignSet ρ v true)
      nl ++ nr.map (shiftFCNode nl.length) ++
        [.branch (residualUnderPartial cnf ρ) v (nl.length - 1) (nl.length + nr.length - 1)]

/-- `dpllToFCNodes` preserves exact node count (`length = t.size`). -/
theorem dpllToFCNodes_length {n : Nat} (cnf : CNF n) (t : DPLLTree n) (ρ : PartialAssign n) :
    (dpllToFCNodes cnf t ρ).length = t.size := by
  induction t generalizing ρ with
  | falsified _ => rfl
  | branch v l r ihL ihR =>
      simp only [dpllToFCNodes, List.length_append, List.length_map, List.length_singleton,
        DPLLTree.size, ihL, ihR]
      omega

private theorem dpllToFCNodes_spec {n : Nat} (cnf : CNF n) (t : DPLLTree n) :
    ∀ (ρ : PartialAssign n), t.isValid cnf ρ = true →
      let nds := dpllToFCNodes cnf t ρ
      fcNodesValid [] nds = true ∧
      ∃ hne : nds ≠ [], (nds.getLast hne).formula = residualUnderPartial cnf ρ := by
  induction t with
  | falsified c =>
      intro ρ hv
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hnil : [] ∈ residualUnderPartial cnf ρ := by
        refine mem_residualUnderPartial_iff.mpr ⟨c, hv.1, fun l hl heq => ?_, ?_⟩
        · have hf := (Clause.falsifiedBy_iff ρ c).mp hv.2 l hl
          rw [heq, Option.some.injEq] at hf
          cases hs : l.sign <;> simp only [hs, Bool.not_true, Bool.not_false] at hf <;> cases hf
        · symm
          refine List.filter_eq_nil_iff.mpr fun l hl => ?_
          have hf := (Clause.falsifiedBy_iff ρ c).mp hv.2 l hl
          dsimp only [Lit.falsifiedBy]
          rw [hf]; simp
      refine ⟨by simp only [dpllToFCNodes, fcNodesValid, fcNodeValid, decide_eq_true hnil,
        Bool.and_true], List.cons_ne_nil _ _, rfl⟩
  | branch v l r ihL ihR =>
      intro ρ hv
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      obtain ⟨hvL, hneL, hlastL⟩ := ihL (assignSet ρ v false) hlv
      obtain ⟨hvR, hneR, hlastR⟩ := ihR (assignSet ρ v true) hrv
      let nl := dpllToFCNodes cnf l (assignSet ρ v false)
      let nr := dpllToFCNodes cnf r (assignSet ρ v true)
      have hposL : 0 < nl.length := List.length_pos_of_ne_nil hneL
      have hposR : 0 < nr.length := List.length_pos_of_ne_nil hneR
      let pref := nl ++ nr.map (shiftFCNode nl.length)
      let prefF := pref.map FCNode.formula
      let rootNd := FCNode.branch (residualUnderPartial cnf ρ) v
        (nl.length - 1) (nl.length + nr.length - 1)
      have hvPref : fcNodesValid [] pref = true := by
        dsimp only [pref]
        rw [fcNodesValid_append, hvL, Bool.true_and, List.nil_append]
        have hsh := fcNodesValid_shift (nl.map FCNode.formula) nr [] hvR
        rw [List.append_nil, List.length_map] at hsh
        exact hsh
      have hgetL : prefF[nl.length - 1]? =
          some (residualUnderPartial cnf (assignSet ρ v false)) := by
        dsimp only [prefF, pref]
        rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; omega),
          List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
          ← List.getLast_eq_getElem hneL, hlastL]
      have hgetR : prefF[nl.length + nr.length - 1]? =
          some (residualUnderPartial cnf (assignSet ρ v true)) := by
        dsimp only [prefF, pref]
        rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
          List.length_map]
        have hsub : nl.length + nr.length - 1 - nl.length = nr.length - 1 := by omega
        rw [hsub, List.map_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
          Option.map_some, Function.comp_apply, shiftFCNode_formula,
          ← List.getLast_eq_getElem hneR, hlastR]
      have hvAll : fcNodesValid [] (pref ++ [rootNd]) = true := by
        rw [fcNodesValid_append, hvPref, Bool.true_and, List.nil_append]
        simp only [fcNodesValid, Bool.and_true]
        change fcNodeValid prefF rootNd = true
        dsimp only [rootNd, fcNodeValid]
        rw [hgetL, hgetR]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(canonRestrictCNF_residualUnderPartial cnf ρ v hnone false).symm,
          (canonRestrictCNF_residualUnderPartial cnf ρ v hnone true).symm⟩
      refine ⟨hvAll, List.append_ne_nil_of_right_ne_nil pref (List.cons_ne_nil _ _), ?_⟩
      change ((pref ++ [rootNd]).getLast _).formula = residualUnderPartial cnf ρ
      rw [List.getLast_append_singleton]; rfl

/-- Compile any uncached `DPLLRefutation cnf` into a `FormulaCacheProof cnf` of exact size
`d.tree.size`. -/
def dpllToFormulaCache {n : Nat} {cnf : CNF n} (d : DPLLRefutation cnf) :
    FormulaCacheProof cnf :=
  have hsp := dpllToFCNodes_spec cnf d.tree (emptyAssign n) d.valid
  { nodes := dpllToFCNodes cnf d.tree (emptyAssign n)
    valid := hsp.1
    nonempty := hsp.2.choose
    root_formula := by
      rw [hsp.2.choose_spec, residualUnderPartial_empty] }

/-- `dpllToFormulaCache` preserves exact node count (`size = d.tree.size`). -/
theorem dpllToFormulaCache_size {n : Nat} {cnf : CNF n} (d : DPLLRefutation cnf) :
    (dpllToFormulaCache d).size = d.tree.size :=
  dpllToFCNodes_length cnf d.tree (emptyAssign n)

/-- **`DPLL_no_cache ≤_p FormulaCache`:** Formula Caching linearly `p`-simulates uncached DPLL. -/
theorem formulaCache_p_simulates_dpllNoCache :
    PSimulates formulaCacheSystem dpllNoCacheSystem :=
  ⟨1, 1, fun d => ⟨dpllToFormulaCache d, by
    have hsz := dpllToFormulaCache_size d
    dsimp only [formulaCacheSystem, dpllNoCacheSystem]
    simp only [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- **`TreeRes ≤_p FormulaCache`:** Formula Caching linearly `p`-simulates Tree-Like Resolution. -/
theorem formulaCache_p_simulates_treeRes :
    PSimulates formulaCacheSystem treeResSystem :=
  PSimulates.trans formulaCache_p_simulates_dpllNoCache treeRes_p_equiv_dpllNoCache.2

/-- Direct constructive completeness of `DPLLRefutation`: every unsatisfiable `cnf : CNF n` admits
a `DPLLRefutation cnf` (tracking assigned prefix `i < k`). -/
def completeDPLLTreeAux {n : Nat} (cnf : CNF n) (k : Nat) (ρ : PartialAssign n)
    (hset : ∀ i : Fin n, i.val < k → (ρ i).isSome = true)
    (hfree : ∀ i : Fin n, k ≤ i.val → ρ i = none)
    (huns : ∀ a : Assignment n, PartialAssign.Extends ρ a → CNF.eval cnf a = false) :
    { t : DPLLTree n // t.isValid cnf ρ = true } :=
  if hk : k < n then
    let v : Fin n := ⟨k, hk⟩
    have hnone : ρ v = none := hfree v (Nat.le_refl k)
    let left := completeDPLLTreeAux cnf (k + 1) (assignSet ρ v false)
      (fun i hi => by
        by_cases heq : i = v
        · subst heq; simp only [assignSet_self, Option.isSome_some]
        · rw [assignSet_ne ρ heq]; exact hset i (by
            have : i.val ≠ k := fun h => heq (Fin.ext h); omega))
      (fun i hi => by
        have hne : i ≠ v := fun heq => by rw [heq] at hi; exact Nat.not_succ_le_self k hi
        rw [assignSet_ne ρ hne]; exact hfree i (Nat.le_of_succ_le hi))
      (fun a hext => huns a (extends_assignSet_elim hnone hext).1)
    let right := completeDPLLTreeAux cnf (k + 1) (assignSet ρ v true)
      (fun i hi => by
        by_cases heq : i = v
        · subst heq; simp only [assignSet_self, Option.isSome_some]
        · rw [assignSet_ne ρ heq]; exact hset i (by
            have : i.val ≠ k := fun h => heq (Fin.ext h); omega))
      (fun i hi => by
        have hne : i ≠ v := fun heq => by rw [heq] at hi; exact Nat.not_succ_le_self k hi
        rw [assignSet_ne ρ hne]; exact hfree i (Nat.le_of_succ_le hi))
      (fun a hext => huns a (extends_assignSet_elim hnone hext).1)
    ⟨.branch v left.val right.val, by
      simp only [DPLLTree.isValid, hnone, Option.isNone_none, Bool.true_and,
        left.property, right.property, Bool.and_self]⟩
  else
    let a₀ : Assignment n := fun i => (ρ i).getD false
    have hallSome : ∀ i : Fin n, ρ i = some (a₀ i) := by
      intro i
      have hs := hset i (by omega)
      cases hi : ρ i with
      | none => rw [hi] at hs; cases hs
      | some b => simp only [a₀, hi, Option.getD_some]
    have hext₀ : PartialAssign.Extends ρ a₀ := fun i b hb => by
      have := hallSome i; rw [hb] at this; exact (Option.some.inj this).symm
    have hfal₀ : CNF.eval cnf a₀ = false := huns a₀ hext₀
    have hex : ∃ c ∈ cnf, Clause.falsifiedBy ρ c = true := by
      have hfind : ∀ l : CNF n, CNF.eval l a₀ = false →
          ∃ c ∈ l, Clause.eval c a₀ = false := by
        intro l
        induction l with
        | nil => intro h; cases h
        | cons c cs ih =>
            intro h
            cases hc : Clause.eval c a₀ with
            | false => exact ⟨c, List.mem_cons_self, hc⟩
            | true =>
                simp only [CNF.eval, List.all_cons, hc, Bool.true_and] at h
                obtain ⟨c', hc', hfc'⟩ := ih h
                exact ⟨c', List.mem_cons_of_mem c hc', hfc'⟩
      obtain ⟨c, hc, hfc⟩ := hfind cnf hfal₀
      refine ⟨c, hc, falsifiedBy_of_forall_eval_false fun a ha => ?_⟩
      have haeq : a = a₀ := funext fun i => ha i (a₀ i) (hallSome i)
      rwa [haeq]
    match hfind : cnf.find? (fun c => Clause.falsifiedBy ρ c) with
    | some c =>
        ⟨.falsified c, by
          have hmem := List.mem_of_find?_eq_some hfind
          have hpf := List.find?_some hfind
          simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hmem, hpf⟩⟩
    | none =>
        False.elim (by
          obtain ⟨c, hc, hfc⟩ := hex
          have := List.find?_eq_none.mp hfind c hc
          rw [hfc] at this; exact this rfl)
termination_by n - k

/-- **100% Choice-Free Completeness of Uncached DPLL:** every unsatisfiable `cnf : CNF n` admits
a `DPLLRefutation cnf`. -/
def dpll_complete {n : Nat} {cnf : CNF n} (huns : CNF.Unsatisfiable cnf) :
    DPLLRefutation cnf :=
  let res := completeDPLLTreeAux cnf 0 (emptyAssign n)
    (fun _ hi => by omega) (fun _ _ => rfl) (fun a _ => huns a)
  ⟨res.val, res.property⟩

/-- **100% Choice-Free Completeness of `FormulaCacheProof`:** every unsatisfiable `cnf : CNF n`
admits a `FormulaCacheProof cnf`. -/
def formulaCache_complete {n : Nat} {cnf : CNF n} (huns : CNF.Unsatisfiable cnf) :
    FormulaCacheProof cnf :=
  dpllToFormulaCache (dpll_complete huns)

/-- **100% Choice-Free Completeness of `CompCacheProof`:** every unsatisfiable `cnf : CNF n`
admits a `CompCacheProof cnf`. -/
def compCache_complete {n : Nat} {cnf : CNF n} (huns : CNF.Unsatisfiable cnf) :
    CompCacheProof cnf :=
  formulaCacheToCompCache (formulaCache_complete huns)

/-! ## Section 3: Active-Clause-Set & Subsumption-Aware Formula Caching (`ActiveCacheProof`,
`ActiveCompCacheProof`, `FullCacheProof`) -/

/-- Active-clause residual state `(clauses, vars)` tracking the subset `clauses ⊆ F₀` of
still-unsatisfied original clauses together with the list `vars` of remaining unassigned
variables (Bacchus–Dalmao–Pitassi / BIPS provenance-tracked clause-set cache key). -/
structure ActiveState (n : Nat) where
  clauses : CNF n
  vars : List (Fin n)
  deriving DecidableEq, Repr

/-- Residual literals of an original clause `c` whose variables remain unassigned in `V`. -/
def residualClause {n : Nat} (V : List (Fin n)) (c : Clause n) : Clause n :=
  c.filter (fun l => decide (l.var ∈ V))

/-- Initial active state of `cnf` with all `n` variables unassigned. -/
def initActiveState {n : Nat} (cnf : CNF n) : ActiveState n :=
  ⟨cnf, List.finRange n⟩

/-- Update an `ActiveState` by setting variable `v` to `b`: remove clauses satisfied by `⟨v, b⟩`
and remove `v` from the unassigned variable list. -/
def restrictActiveState {n : Nat} (st : ActiveState n) (v : Fin n) (b : Bool) : ActiveState n :=
  ⟨st.clauses.filter (fun c => decide (⟨v, b⟩ ∉ c)),
   st.vars.filter (fun u => decide (u ≠ v))⟩

/-- Decidable check that `U₁` and `U₂` share no unassigned variables in `V`. -/
def activeVarDisjoint {n : Nat} (V : List (Fin n)) (U₁ U₂ : CNF n) : Bool :=
  U₁.all fun c₁ => (residualClause V c₁).all fun l₁ =>
    U₂.all fun c₂ => (residualClause V c₂).all fun l₂ => decide (l₁.var ≠ l₂.var)

/-- Decidable soundness condition for projecting `(U, V)` onto a sub-state `(U₁, V₁)` (used by both
component splitting and subsumption weakening): `U₁ ⊆ U`, `V₁ ⊆ V`, and every unassigned literal
of every `c ∈ U₁` remains in `V₁`. -/
def activeSubState {n : Nat} (sub sup : ActiveState n) : Bool :=
  cnfSubsetBool sub.clauses sup.clauses &&
  sub.vars.all (fun v => decide (v ∈ sup.vars)) &&
  sub.clauses.all (fun c => (residualClause sup.vars c).all (fun l => decide (l.var ∈ sub.vars)))

/-- Decidable check that `st` splits into variable-disjoint components `U₁, U₂` and projects to
`sub` with `sub.clauses = U₁`. -/
def isActiveCompSplit {n : Nat} (st sub : ActiveState n) (U₁ U₂ : CNF n) : Bool :=
  decide (sub.clauses = U₁) &&
  cnfSubsetBool U₁ st.clauses && cnfSubsetBool U₂ st.clauses &&
  st.clauses.all (fun c => decide (c ∈ U₁) || decide (c ∈ U₂)) &&
  activeVarDisjoint st.vars U₁ U₂ &&
  activeSubState sub st

/-- A node in a provenance-tracked **Subsumption-Aware Formula Caching (`FullCacheProof`)** DAG:
supports empty-clause leaves, unit propagation, variable branching, connected-component splitting,
and clause-subset subsumption weakening. -/
inductive FullCacheNode (n : Nat) where
  | emptyClause (st : ActiveState n) (c : Clause n)
  | unitProp (st : ActiveState n) (c : Clause n) (l : Lit n) (child : Nat)
  | branch (st : ActiveState n) (v : Fin n) (onFalse onTrue : Nat)
  | compSplit (st : ActiveState n) (U₁ U₂ : CNF n) (child : Nat)
  | subsume (st : ActiveState n) (child : Nat)
  deriving DecidableEq, Repr

/-- Active state attached to a `FullCacheNode`. -/
def FullCacheNode.state {n : Nat} : FullCacheNode n → ActiveState n
  | .emptyClause st _ => st
  | .unitProp st _ _ _ => st
  | .branch st _ _ _ => st
  | .compSplit st _ _ _ => st
  | .subsume st _ => st

/-- Check whether a `FullCacheNode` uses only syntactic formula-caching rules (no `compSplit` and
no `subsume`). -/
def FullCacheNode.isPureFC {n : Nat} : FullCacheNode n → Bool
  | .emptyClause _ _ => true
  | .unitProp _ _ _ _ => true
  | .branch _ _ _ _ => true
  | .compSplit _ _ _ _ => false
  | .subsume _ _ => false

/-- Check whether a `FullCacheNode` uses only component-caching rules (no arbitrary `subsume`). -/
def FullCacheNode.isCompCache {n : Nat} : FullCacheNode n → Bool
  | .subsume _ _ => false
  | _ => true

/-- Local validity check for a `FullCacheNode` relative to `cnf` and earlier states `prev`. -/
def fullCacheNodeValid {n : Nat} (cnf : CNF n) (prev : List (ActiveState n)) :
    FullCacheNode n → Bool
  | .emptyClause st c =>
      cnfSubsetBool st.clauses cnf && decide (c ∈ st.clauses) &&
      decide (residualClause st.vars c = [])
  | .unitProp st c l child =>
      cnfSubsetBool st.clauses cnf && decide (c ∈ st.clauses) &&
      decide (residualClause st.vars c = [l]) && decide (l.var ∈ st.vars) &&
      match prev[child]? with
      | some st' => decide (st' = restrictActiveState st l.var l.sign)
      | none => false
  | .branch st v iF iT =>
      cnfSubsetBool st.clauses cnf && decide (v ∈ st.vars) &&
      match prev[iF]?, prev[iT]? with
      | some stF, some stT =>
          decide (stF = restrictActiveState st v false) &&
          decide (stT = restrictActiveState st v true)
      | _, _ => false
  | .compSplit st U₁ U₂ child =>
      cnfSubsetBool st.clauses cnf &&
      match prev[child]? with
      | some sub => isActiveCompSplit st sub U₁ U₂
      | none => false
  | .subsume st child =>
      cnfSubsetBool st.clauses cnf &&
      match prev[child]? with
      | some sub => activeSubState sub st
      | none => false

/-- Validate a topologically ordered list of `FullCacheNode`s. -/
def fullCacheNodesValid {n : Nat} (cnf : CNF n) :
    List (ActiveState n) → List (FullCacheNode n) → Bool
  | _, [] => true
  | prev, nd :: nds =>
      fullCacheNodeValid cnf prev nd && fullCacheNodesValid cnf (prev ++ [nd.state]) nds

/-- Valid **Subsumption-Aware Formula Caching Refutation (`FullCacheProof cnf`)**:
a topologically ordered DAG of `FullCacheNode`s whose root carries `initActiveState cnf`. -/
structure FullCacheProof {n : Nat} (cnf : CNF n) where
  nodes : List (FullCacheNode n)
  valid : fullCacheNodesValid cnf [] nodes = true
  nonempty : nodes ≠ []
  root_state : (nodes.getLast nonempty).state = initActiveState cnf

/-- Node count of a `FullCacheProof`. -/
def FullCacheProof.size {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) : Nat :=
  P.nodes.length

/-- Provenance-tracked **Active Component Caching Refutation (`ActiveCompCacheProof cnf`)**:
a `FullCacheProof cnf` with no arbitrary `subsume` nodes (only `emptyClause`, `unitProp`,
`branch`, and `compSplit`). -/
structure ActiveCompCacheProof {n : Nat} (cnf : CNF n) extends FullCacheProof cnf where
  no_subsume : nodes.all FullCacheNode.isCompCache = true

/-- Provenance-tracked **Active Formula Caching Refutation (`ActiveCacheProof cnf`)**:
a `FullCacheProof cnf` using only `emptyClause`, `unitProp`, and `branch`. -/
structure ActiveCacheProof {n : Nat} (cnf : CNF n) extends FullCacheProof cnf where
  pure_fc : nodes.all FullCacheNode.isPureFC = true

/-- Append distribution law for `fullCacheNodesValid`. -/
theorem fullCacheNodesValid_append {n : Nat} (cnf : CNF n) (prev : List (ActiveState n))
    (ns₁ ns₂ : List (FullCacheNode n)) :
    fullCacheNodesValid cnf prev (ns₁ ++ ns₂) =
      (fullCacheNodesValid cnf prev ns₁ &&
        fullCacheNodesValid cnf (prev ++ ns₁.map FullCacheNode.state) ns₂) := by
  induction ns₁ generalizing prev with
  | nil =>
      simp only [List.nil_append, List.map_nil, List.append_nil, fullCacheNodesValid, Bool.true_and]
  | cons nd ns ih =>
      rw [List.cons_append, List.map_cons, fullCacheNodesValid, fullCacheNodesValid, ih]
      simp only [List.append_assoc, List.singleton_append, Bool.and_assoc]

/-- Prefix extraction lemma for `fullCacheNodesValid`. -/
theorem fullCacheNodesValid_at {n : Nat} {cnf : CNF n} {nodes : List (FullCacheNode n)}
    (hv : fullCacheNodesValid cnf [] nodes = true) {i : Nat} {nd : FullCacheNode n}
    (hget : nodes[i]? = some nd) :
    fullCacheNodeValid cnf ((nodes.take i).map FullCacheNode.state) nd = true := by
  obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hget
  have hsplit : nodes = nodes.take i ++ [nd] ++ nodes.drop (i + 1) := by
    have hdrop : nodes.drop i = nd :: nodes.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi, hval]
    rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]
  rw [hsplit, fullCacheNodesValid_append, fullCacheNodesValid_append] at hv
  simp only [List.nil_append, fullCacheNodesValid, Bool.and_eq_true] at hv
  exact hv.1.2.1

/-! ### Compiling `FullCacheProof` (and `ActiveCompCacheProof`, `ActiveCacheProof`) Linearly to
`SearchROBP` (`≤ 2 * P.size`) -/

private structure FCToROBPState (n : Nat) where
  nodes : List (ROBPNode n)
  idxMap : List Nat

private def fcToROBPStep {n : Nat} (st : FCToROBPState n) : FullCacheNode n → FCToROBPState n
  | .emptyClause _ c =>
      { nodes := st.nodes ++ [.sink c]
        idxMap := st.idxMap ++ [st.nodes.length] }
  | .unitProp _ c l child =>
      let jC := st.idxMap.getD child 0
      let sinkIdx := st.nodes.length
      let br := if l.sign then ROBPNode.branch l.var sinkIdx jC
                else ROBPNode.branch l.var jC sinkIdx
      { nodes := st.nodes ++ [.sink c, br]
        idxMap := st.idxMap ++ [sinkIdx + 1] }
  | .branch _ v iF iT =>
      let jF := st.idxMap.getD iF 0
      let jT := st.idxMap.getD iT 0
      { nodes := st.nodes ++ [.branch v jF jT]
        idxMap := st.idxMap ++ [st.nodes.length] }
  | .compSplit _ _ _ child =>
      { nodes := st.nodes
        idxMap := st.idxMap ++ [st.idxMap.getD child 0] }
  | .subsume _ child =>
      { nodes := st.nodes
        idxMap := st.idxMap ++ [st.idxMap.getD child 0] }

private def fcToROBPRun {n : Nat} (st : FCToROBPState n) :
    List (FullCacheNode n) → FCToROBPState n
  | [] => st
  | nd :: nds => fcToROBPRun (fcToROBPStep st nd) nds

private theorem robpQueriedAt_append_prefix {n : Nat} (ns₁ ns₂ : List (ROBPNode n))
    {i : Nat} (hi : i < ns₁.length) :
    robpQueriedAt (ns₁ ++ ns₂) i = robpQueriedAt ns₁ i := by
  dsimp only [robpQueriedAt]
  rw [robpQueriedRun_append, robpQueriedRun_getD_prefix]
  rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]
  exact hi

private theorem robpEvalAt_append_prefix {n : Nat} {cnf : CNF n} {ns₁ ns₂ : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] (ns₁ ++ ns₂) = true) (a : Assignment n) {i : Nat}
    (hi : i < ns₁.length) :
    robpEvalAt (ns₁ ++ ns₂) a i = robpEvalAt ns₁ a i := by
  have htake := robpEvalAt_take hv a ns₁.length i hi
    (by rw [List.length_append]; omega)
  rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length] at htake
  exact htake.symm

private theorem getD_append_left_any {α : Type} (l₁ l₂ : List α) (i : Nat) (d : α)
    (hi : i < l₁.length) : (l₁ ++ l₂).getD i d = l₁.getD i d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem getD_append_self_any {α : Type} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl

private theorem fcToROBP_invariant {n : Nat} (cnf : CNF n) (nds : List (FullCacheNode n)) :
    ∀ (prev : List (ActiveState n)) (st : FCToROBPState n),
      st.idxMap.length = prev.length →
      robpNodesValid cnf [] st.nodes = true →
      (∀ k, k < prev.length → st.idxMap.getD k 0 < st.nodes.length) →
      (∀ k, k < prev.length →
        ∀ u ∈ robpQueriedAt st.nodes (st.idxMap.getD k 0),
          u ∈ (prev.getD k ⟨[], []⟩).vars) →
      (∀ k, k < prev.length → ∀ (a : Assignment n),
        (∀ c ∈ (prev.getD k ⟨[], []⟩).clauses,
          Clause.eval (residualClause (prev.getD k ⟨[], []⟩).vars c) a = true) → False) →
      (∀ k, k < prev.length → ∀ (a : Assignment n),
        let cOut := robpEvalAt st.nodes a (st.idxMap.getD k 0)
        cOut ∈ (prev.getD k ⟨[], []⟩).clauses ∧
        Clause.eval (residualClause (prev.getD k ⟨[], []⟩).vars cOut) a = false) →
      fullCacheNodesValid cnf prev nds = true →
      let st' := fcToROBPRun st nds
      st'.idxMap.length = prev.length + nds.length ∧
      st'.nodes.length ≤ st.nodes.length + 2 * nds.length ∧
      robpNodesValid cnf [] st'.nodes = true ∧
      (∀ k, k < prev.length + nds.length → st'.idxMap.getD k 0 < st'.nodes.length) ∧
      (∀ k, k < prev.length + nds.length →
        ∀ u ∈ robpQueriedAt st'.nodes (st'.idxMap.getD k 0),
          u ∈ ((prev ++ nds.map FullCacheNode.state).getD k ⟨[], []⟩).vars) ∧
      (∀ k, k < prev.length + nds.length → ∀ (a : Assignment n),
        let cOut := robpEvalAt st'.nodes a (st'.idxMap.getD k 0)
        let stK := (prev ++ nds.map FullCacheNode.state).getD k ⟨[], []⟩
        cOut ∈ stK.clauses ∧ Clause.eval (residualClause stK.vars cOut) a = false) := by
  induction nds with
  | nil =>
      intro prev st hlen hv hlt hq _ hsem _
      simp only [fcToROBPRun, List.length_nil, List.map_nil, List.append_nil, Nat.add_zero,
        Nat.mul_zero]
      exact ⟨hlen, Nat.le_refl _, hv, hlt, hq, hsem⟩
  | cons nd rest ih =>
      intro prev st hlen hv hlt hq huns hsem hvalid
      simp only [fullCacheNodesValid, Bool.and_eq_true] at hvalid
      obtain ⟨hnd, hrest⟩ := hvalid
      let st1 := fcToROBPStep st nd
      have hStep :
          st1.idxMap.length = prev.length + 1 ∧
          st1.nodes.length ≤ st.nodes.length + 2 ∧
          robpNodesValid cnf [] st1.nodes = true ∧
          (∀ k, k < prev.length + 1 → st1.idxMap.getD k 0 < st1.nodes.length) ∧
          (∀ k, k < prev.length + 1 →
            ∀ u ∈ robpQueriedAt st1.nodes (st1.idxMap.getD k 0),
              u ∈ ((prev ++ [nd.state]).getD k ⟨[], []⟩).vars) ∧
          (∀ k, k < prev.length + 1 → ∀ a : Assignment n,
            let cOut := robpEvalAt st1.nodes a (st1.idxMap.getD k 0)
            let stK := (prev ++ [nd.state]).getD k ⟨[], []⟩
            cOut ∈ stK.clauses ∧ Clause.eval (residualClause stK.vars cOut) a = false) := by
        -- Helper to lift invariants for `k < prev.length` when appending `extra` ROBP nodes.
        have liftOld : ∀ (extra : List (ROBPNode n)) (newIdx : Nat)
            (hv1 : robpNodesValid cnf [] (st.nodes ++ extra) = true)
            (k : Nat) (hk : k < prev.length),
            let st' : FCToROBPState n := ⟨st.nodes ++ extra, st.idxMap ++ [newIdx]⟩
            st'.idxMap.getD k 0 < st'.nodes.length ∧
            (∀ u ∈ robpQueriedAt st'.nodes (st'.idxMap.getD k 0),
              u ∈ ((prev ++ [nd.state]).getD k ⟨[], []⟩).vars) ∧
            (∀ a : Assignment n,
              let cOut := robpEvalAt st'.nodes a (st'.idxMap.getD k 0)
              let stK := (prev ++ [nd.state]).getD k ⟨[], []⟩
              cOut ∈ stK.clauses ∧ Clause.eval (residualClause stK.vars cOut) a = false) := by
          intro extra newIdx hv1 k hk
          have hk' : k < st.idxMap.length := hlen ▸ hk
          have hj : st.idxMap.getD k 0 < st.nodes.length := hlt k hk
          refine ⟨?_, ?_, ?_⟩
          · rw [getD_append_left_any _ _ k 0 hk', List.length_append]; omega
          · intro u hu
            rw [getD_append_left_any _ _ k 0 hk', robpQueriedAt_append_prefix _ _ hj] at hu
            rw [getD_append_left_any _ _ k ⟨[], []⟩ hk]
            exact hq k hk u hu
          · intro a
            rw [getD_append_left_any _ _ k 0 hk', robpEvalAt_append_prefix hv1 a hj,
              getD_append_left_any _ _ k ⟨[], []⟩ hk]
            exact hsem k hk a
        cases nd with
        | emptyClause stN c =>
            simp only [fullCacheNodeValid, Bool.and_eq_true, cnfSubsetBool_iff,
              decide_eq_true_eq] at hnd
            obtain ⟨⟨hsub, hcMem⟩, hresNil⟩ := hnd
            have hcCnf : c ∈ cnf := hsub c hcMem
            have hv1 : robpNodesValid cnf [] (st.nodes ++ [.sink c]) = true := by
              rw [robpNodesValid_append, hv, Bool.true_and]
              simp only [robpNodesValid, robpNodeValid, decide_eq_true hcCnf, Bool.and_true]
            refine ⟨by simp only [st1, fcToROBPStep, List.length_append, List.length_singleton, hlen],
              by simp only [st1, fcToROBPStep, List.length_append, List.length_singleton]; omega,
              hv1, ?_, ?_, ?_⟩
            · intro k hk
              by_cases hlt' : k < prev.length
              · exact (liftOld [.sink c] st.nodes.length hv1 k hlt').1
              · have heq : k = prev.length := by omega
                subst heq
                dsimp only [st1, fcToROBPStep]
                rw [← hlen, getD_append_self_any, List.length_append, List.length_singleton]; omega
            · intro k hk u hu
              by_cases hlt' : k < prev.length
              · exact (liftOld [.sink c] st.nodes.length hv1 k hlt').2.1 u hu
              · have heq : k = prev.length := by omega
                subst heq
                dsimp only [st1, fcToROBPStep] at hu
                rw [← hlen, getD_append_self_any] at hu
                let ns1 := st.nodes ++ [ROBPNode.sink c]
                have hget : ns1[st.nodes.length]? = some (.sink c) := by
                  dsimp only [ns1]
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                have hloc := robpNodesValid_at hv1 hget
                rw [hloc.2] at hu; cases hu
            · intro k hk a
              by_cases hlt' : k < prev.length
              · exact (liftOld [.sink c] st.nodes.length hv1 k hlt').2.2 a
              · have heq : k = prev.length := by omega
                subst heq
                dsimp only [st1, fcToROBPStep]
                rw [getD_append_self_any]; rw [← hlen, getD_append_self_any]
                let ns1 := st.nodes ++ [ROBPNode.sink c]
                have hget : ns1[st.nodes.length]? = some (.sink c) := by
                  dsimp only [ns1]
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                rw [robpEvalAt_sink hget]
                exact ⟨hcMem, by dsimp only [FullCacheNode.state]; rw [hresNil]; rfl⟩
        | unitProp stN c l child =>
            simp only [fullCacheNodeValid, Bool.and_eq_true, cnfSubsetBool_iff,
              decide_eq_true_eq] at hnd
            obtain ⟨⟨⟨⟨hsub, hcMem⟩, hresUnit⟩, hlvMem⟩, hch⟩ := hnd
            rcases hgetC : prev[child]? with _ | stC
            · rw [hgetC] at hch; cases hch
            · rw [hgetC] at hch
              have hstCeq : stC = restrictActiveState stN l.var l.sign := of_decide_eq_true hch
              have hchLt : child < prev.length := (List.getElem?_eq_some_iff.mp hgetC).1
              have hgetD_C : prev.getD child ⟨[], []⟩ = restrictActiveState stN l.var l.sign := by
                rw [List.getD_eq_getElem?_getD, hgetC, Option.getD_some, hstCeq]
              have hcCnf : c ∈ cnf := hsub c hcMem
              let jC := st.idxMap.getD child 0
              have hjC_lt : jC < st.nodes.length := hlt child hchLt
              have hqC : ∀ u ∈ robpQueriedAt st.nodes jC,
                  u ∈ (restrictActiveState stN l.var l.sign).vars := by
                intro u hu
                have := hq child hchLt u hu; rwa [hgetD_C] at this
              have hlNotInQ : l.var ∉ robpQueriedAt st.nodes jC := by
                intro hm
                have h1 := hqC l.var hm
                dsimp only [restrictActiveState] at h1
                have h2 := (List.mem_filter.mp h1).2
                exact of_decide_eq_true h2 rfl
              let sinkIdx := st.nodes.length
              let br := if l.sign then ROBPNode.branch l.var sinkIdx jC
                        else ROBPNode.branch l.var jC sinkIdx
              have hvSink : robpNodesValid cnf [] (st.nodes ++ [.sink c]) = true := by
                rw [robpNodesValid_append, hv, Bool.true_and]
                simp only [robpNodesValid, robpNodeValid, decide_eq_true hcCnf, Bool.and_true]
              have hqSinkAt : robpQueriedAt (st.nodes ++ [.sink c]) sinkIdx = [] := by
                let nsS := st.nodes ++ [ROBPNode.sink c]
                have hget : nsS[sinkIdx]? = some (.sink c) := by
                  dsimp only [nsS, sinkIdx]
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                exact (robpNodesValid_at hvSink hget).2
              have hqJAt : robpQueriedAt (st.nodes ++ [.sink c]) jC = robpQueriedAt st.nodes jC :=
                robpQueriedAt_append_prefix _ _ hjC_lt
              have hv1 : robpNodesValid cnf [] (st.nodes ++ [.sink c, br]) = true := by
                have hsp : st.nodes ++ [.sink c, br] = (st.nodes ++ [.sink c]) ++ [br] := by
                  simp only [List.append_assoc, List.singleton_append]
                rw [hsp, robpNodesValid_append, hvSink, Bool.true_and]
                have hrlen : (robpQueriedRun [] (st.nodes ++ [.sink c])).length = sinkIdx + 1 := by
                  rw [robpQueriedRun_length, List.length_nil, Nat.zero_add, List.length_append,
                    List.length_singleton]
                have hmemF : ∀ (xs : List (Fin n)), l.var ∉ xs → memBool l.var xs = false := by
                  intro xs hnm
                  cases hm : memBool l.var xs with
                  | false => rfl
                  | true =>
                      exfalso
                      have hmem : l.var ∈ xs := by
                        clear hnm
                        induction xs with
                        | nil => cases hm
                        | cons y ys ihy =>
                            dsimp only [memBool, List.any_cons] at hm
                            rcases (Bool.or_eq_true _ _).mp hm with h1 | h2
                            · exact (of_decide_eq_true h1) ▸ List.mem_cons_self
                            · exact List.mem_cons_of_mem y (ihy h2)
                      exact hnm hmem
                cases hls : l.sign
                · simp only [br, hls, Bool.false_eq_true, ↓reduceIte, robpNodesValid,
                    robpNodeValid, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq,
                    Bool.not_eq_true', hrlen]
                  change (((jC < sinkIdx + 1 ∧ sinkIdx < sinkIdx + 1) ∧
                    memBool l.var (robpQueriedAt (st.nodes ++ [.sink c]) jC) = false) ∧
                    memBool l.var (robpQueriedAt (st.nodes ++ [.sink c]) sinkIdx) = false)
                  rw [hqJAt, hqSinkAt]
                  exact ⟨⟨⟨by omega, by omega⟩, hmemF _ hlNotInQ⟩, rfl⟩
                · simp only [br, hls, ↓reduceIte, robpNodesValid, robpNodeValid, Bool.and_true,
                    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hrlen]
                  change (((sinkIdx < sinkIdx + 1 ∧ jC < sinkIdx + 1) ∧
                    memBool l.var (robpQueriedAt (st.nodes ++ [.sink c]) sinkIdx) = false) ∧
                    memBool l.var (robpQueriedAt (st.nodes ++ [.sink c]) jC) = false)
                  rw [hqJAt, hqSinkAt]
                  exact ⟨⟨⟨by omega, by omega⟩, rfl⟩, hmemF _ hlNotInQ⟩
              let ns2 := st.nodes ++ [.sink c, br]
              have hgetBr : ns2[sinkIdx + 1]? = some br := by
                dsimp only [ns2, sinkIdx]
                rw [List.getElem?_append_right (by omega)]
                have hsub1 : st.nodes.length + 1 - st.nodes.length = 1 := by omega
                rw [hsub1]; rfl
              have hgetSk : ns2[sinkIdx]? = some (.sink c) := by
                dsimp only [ns2, sinkIdx]
                rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
              refine ⟨by simp only [st1, fcToROBPStep, List.length_append, List.length_singleton, hlen],
                by simp only [st1, fcToROBPStep, List.length_append, List.length_cons,
                  List.length_nil]; omega,
                hv1, ?_, ?_, ?_⟩
              · intro k hk
                by_cases hlt' : k < prev.length
                · exact (liftOld [.sink c, br] (sinkIdx + 1) hv1 k hlt').1
                · have heq : k = prev.length := by omega
                  subst heq
                  dsimp only [st1, fcToROBPStep]
                  rw [← hlen, getD_append_self_any]
                  simp only [List.length_append, List.length_cons, List.length_nil]; omega
              · intro k hk u hu
                by_cases hlt' : k < prev.length
                · exact (liftOld [.sink c, br] (sinkIdx + 1) hv1 k hlt').2.1 u hu
                · have heq : k = prev.length := by omega
                  subst heq
                  dsimp only [st1, fcToROBPStep] at hu
                  rw [← hlen, getD_append_self_any] at hu
                  rw [getD_append_self_any]
                  dsimp only [FullCacheNode.state]
                  have hqSk2 : robpQueriedAt (st.nodes ++ [.sink c, br]) sinkIdx = [] :=
                    (robpNodesValid_at hv1 hgetSk).2
                  have hqJ2 : robpQueriedAt (st.nodes ++ [.sink c, br]) jC =
                      robpQueriedAt st.nodes jC :=
                    robpQueriedAt_append_prefix _ _ hjC_lt
                  cases hls : l.sign
                  · have hbrEq : br = ROBPNode.branch l.var jC sinkIdx := by
                      simp only [br, hls, Bool.false_eq_true, ↓reduceIte]
                    rw [hbrEq] at hgetBr
                    have hloc := robpNodesValid_at hv1 hgetBr
                    change u ∈ robpQueriedAt ns2 (sinkIdx + 1) at hu
                    rw [hloc.2.2.2.2, hqJ2, hqSk2, List.append_nil] at hu
                    rcases List.mem_cons.mp hu with rfl | hu'
                    · exact hlvMem
                    · exact (List.mem_filter.mp (hqC u hu')).1
                  · have hbrEq : br = ROBPNode.branch l.var sinkIdx jC := by
                      simp only [br, hls, ↓reduceIte]
                    rw [hbrEq] at hgetBr
                    have hloc := robpNodesValid_at hv1 hgetBr
                    change u ∈ robpQueriedAt ns2 (sinkIdx + 1) at hu
                    rw [hloc.2.2.2.2, hqJ2, hqSk2, List.nil_append] at hu
                    rcases List.mem_cons.mp hu with rfl | hu'
                    · exact hlvMem
                    · exact (List.mem_filter.mp (hqC u hu')).1
              · intro k hk a
                by_cases hlt' : k < prev.length
                · exact (liftOld [.sink c, br] (sinkIdx + 1) hv1 k hlt').2.2 a
                · have heq : k = prev.length := by omega
                  subst heq
                  dsimp only [st1, fcToROBPStep]
                  rw [getD_append_self_any]; rw [← hlen, getD_append_self_any]
                  dsimp only [FullCacheNode.state]
                  have hEvalCh : ∀ (hlTrue : a l.var = l.sign),
                      let cOut := robpEvalAt st.nodes a jC
                      cOut ∈ stN.clauses ∧ Clause.eval (residualClause stN.vars cOut) a = false := by
                    intro hlTrue
                    obtain ⟨hcOutMem, hcOutFal⟩ := hsem child hchLt a
                    rw [hgetD_C] at hcOutMem hcOutFal
                    obtain ⟨hcInN, hNotSat⟩ := List.mem_filter.mp hcOutMem
                    refine ⟨hcInN, ?_⟩
                    cases hev : Clause.eval (residualClause stN.vars (robpEvalAt st.nodes a jC)) a with
                    | false => rfl
                    | true =>
                        exfalso
                        obtain ⟨x, hxR, hxE⟩ := (Clause.eval_eq_true_iff _ a).mp hev
                        obtain ⟨hxC, hxV⟩ := List.mem_filter.mp hxR
                        by_cases hxv : x.var = l.var
                        · have hxs : x.sign = l.sign := by
                            dsimp only [Lit.eval] at hxE
                            rw [hxv, hlTrue] at hxE
                            exact (beq_iff_eq.mp hxE).symm
                          have hxeq : x = l := by
                            cases x; cases l; simp only [Lit.mk.injEq]; exact ⟨hxv, hxs⟩
                          exact (of_decide_eq_true hNotSat) (hxeq ▸ hxC)
                        · have hxV' : x.var ∈ (restrictActiveState stN l.var l.sign).vars :=
                            List.mem_filter.mpr ⟨of_decide_eq_true hxV, decide_eq_true hxv⟩
                          have hT : Clause.eval
                              (residualClause (restrictActiveState stN l.var l.sign).vars
                                (robpEvalAt st.nodes a jC)) a = true :=
                            (Clause.eval_eq_true_iff _ a).mpr
                              ⟨x, List.mem_filter.mpr ⟨hxC, decide_eq_true hxV'⟩, hxE⟩
                          rw [hT] at hcOutFal; cases hcOutFal
                  change let cOut := robpEvalAt ns2 a (sinkIdx + 1)
                    cOut ∈ stN.clauses ∧ Clause.eval (residualClause stN.vars cOut) a = false
                  cases hls : l.sign
                  · have hbrEq : br = ROBPNode.branch l.var jC sinkIdx := by
                      simp only [br, hls, Bool.false_eq_true, ↓reduceIte]
                    have hgetBr' : ns2[sinkIdx + 1]? = some (ROBPNode.branch l.var jC sinkIdx) := by
                      rwa [← hbrEq]
                    rw [robpEvalAt_branch hv1 hgetBr']
                    cases hav : a l.var with
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [robpEvalAt_append_prefix hv1 a hjC_lt]
                        exact hEvalCh (by rw [hav, hls])
                    | true =>
                        simp only [↓reduceIte]
                        rw [robpEvalAt_sink hgetSk]
                        refine ⟨hcMem, ?_⟩
                        rw [hresUnit]
                        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                          Lit.eval, hav, hls]; rfl
                  · have hbrEq : br = ROBPNode.branch l.var sinkIdx jC := by
                      simp only [br, hls, ↓reduceIte]
                    have hgetBr' : ns2[sinkIdx + 1]? = some (ROBPNode.branch l.var sinkIdx jC) := by
                      rwa [← hbrEq]
                    rw [robpEvalAt_branch hv1 hgetBr']
                    cases hav : a l.var with
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [robpEvalAt_sink hgetSk]
                        refine ⟨hcMem, ?_⟩
                        rw [hresUnit]
                        simp only [Clause.eval, List.any_cons, List.any_nil, Bool.or_false,
                          Lit.eval, hav, hls]; rfl
                    | true =>
                        simp only [↓reduceIte]
                        rw [robpEvalAt_append_prefix hv1 a hjC_lt]
                        exact hEvalCh (by rw [hav, hls])
        | branch stN v iF iT =>
            simp only [fullCacheNodeValid, Bool.and_eq_true, cnfSubsetBool_iff,
              decide_eq_true_eq] at hnd
            obtain ⟨⟨_, hvMem⟩, hch⟩ := hnd
            rcases hgetF : prev[iF]? with _ | stF
            · rw [hgetF] at hch; cases hch
            · rcases hgetT : prev[iT]? with _ | stT
              · rw [hgetF, hgetT] at hch; cases hch
              · rw [hgetF, hgetT] at hch
                simp only [Bool.and_eq_true, decide_eq_true_eq] at hch
                have hiFLt : iF < prev.length := (List.getElem?_eq_some_iff.mp hgetF).1
                have hiTLt : iT < prev.length := (List.getElem?_eq_some_iff.mp hgetT).1
                have hgetD_F : prev.getD iF ⟨[], []⟩ = restrictActiveState stN v false := by
                  rw [List.getD_eq_getElem?_getD, hgetF, Option.getD_some, hch.1]
                have hgetD_T : prev.getD iT ⟨[], []⟩ = restrictActiveState stN v true := by
                  rw [List.getD_eq_getElem?_getD, hgetT, Option.getD_some, hch.2]
                let jF := st.idxMap.getD iF 0
                let jT := st.idxMap.getD iT 0
                have hjF_lt : jF < st.nodes.length := hlt iF hiFLt
                have hjT_lt : jT < st.nodes.length := hlt iT hiTLt
                have hqF : ∀ u ∈ robpQueriedAt st.nodes jF,
                    u ∈ (restrictActiveState stN v false).vars := fun u hu => by
                  have := hq iF hiFLt u hu; rwa [hgetD_F] at this
                have hqT : ∀ u ∈ robpQueriedAt st.nodes jT,
                    u ∈ (restrictActiveState stN v true).vars := fun u hu => by
                  have := hq iT hiTLt u hu; rwa [hgetD_T] at this
                have hvNotF : v ∉ robpQueriedAt st.nodes jF := fun hm =>
                  of_decide_eq_true (List.mem_filter.mp (hqF v hm)).2 rfl
                have hvNotT : v ∉ robpQueriedAt st.nodes jT := fun hm =>
                  of_decide_eq_true (List.mem_filter.mp (hqT v hm)).2 rfl
                have hmemF : ∀ (xs : List (Fin n)), v ∉ xs → memBool v xs = false := by
                  intro xs hnm
                  cases hm : memBool v xs with
                  | false => rfl
                  | true =>
                      exfalso
                      have hmem : v ∈ xs := by
                        clear hnm
                        induction xs with
                        | nil => cases hm
                        | cons y ys ihy =>
                            dsimp only [memBool, List.any_cons] at hm
                            rcases (Bool.or_eq_true _ _).mp hm with h1 | h2
                            · exact (of_decide_eq_true h1) ▸ List.mem_cons_self
                            · exact List.mem_cons_of_mem y (ihy h2)
                      exact hnm hmem
                have hrlen : (robpQueriedRun [] st.nodes).length = st.nodes.length := by
                  rw [robpQueriedRun_length, List.length_nil, Nat.zero_add]
                have hv1 : robpNodesValid cnf [] (st.nodes ++ [.branch v jF jT]) = true := by
                  rw [robpNodesValid_append, hv, Bool.true_and]
                  simp only [robpNodesValid, robpNodeValid, Bool.and_true, Bool.and_eq_true,
                    decide_eq_true_eq, Bool.not_eq_true', hrlen]
                  exact ⟨⟨⟨hjF_lt, hjT_lt⟩, hmemF _ hvNotF⟩, hmemF _ hvNotT⟩
                let nsB := st.nodes ++ [ROBPNode.branch v jF jT]
                have hgetBr : nsB[st.nodes.length]? = some (.branch v jF jT) := by
                  dsimp only [nsB]
                  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
                refine ⟨by simp only [st1, fcToROBPStep, List.length_append, List.length_singleton, hlen],
                  by simp only [st1, fcToROBPStep, List.length_append, List.length_singleton]; omega,
                  hv1, ?_, ?_, ?_⟩
                · intro k hk
                  by_cases hlt' : k < prev.length
                  · exact (liftOld [.branch v jF jT] st.nodes.length hv1 k hlt').1
                  · have heq : k = prev.length := by omega
                    subst heq
                    dsimp only [st1, fcToROBPStep]
                    rw [← hlen, getD_append_self_any, List.length_append,
                      List.length_singleton]; omega
                · intro k hk u hu
                  by_cases hlt' : k < prev.length
                  · exact (liftOld [.branch v jF jT] st.nodes.length hv1 k hlt').2.1 u hu
                  · have heq : k = prev.length := by omega
                    subst heq
                    dsimp only [st1, fcToROBPStep] at hu
                    rw [← hlen, getD_append_self_any] at hu
                    rw [getD_append_self_any]
                    dsimp only [FullCacheNode.state]
                    have hloc := robpNodesValid_at hv1 hgetBr
                    rw [hloc.2.2.2.2, robpQueriedAt_append_prefix _ _ hjF_lt,
                      robpQueriedAt_append_prefix _ _ hjT_lt] at hu
                    rcases List.mem_cons.mp hu with rfl | hlr
                    · exact hvMem
                    · rcases List.mem_append.mp hlr with huF | huT
                      · exact (List.mem_filter.mp (hqF u huF)).1
                      · exact (List.mem_filter.mp (hqT u huT)).1
                · intro k hk a
                  by_cases hlt' : k < prev.length
                  · exact (liftOld [.branch v jF jT] st.nodes.length hv1 k hlt').2.2 a
                  · have heq : k = prev.length := by omega
                    subst heq
                    dsimp only [st1, fcToROBPStep]
                    rw [getD_append_self_any]; rw [← hlen, getD_append_self_any]
                    dsimp only [FullCacheNode.state]
                    rw [robpEvalAt_branch hv1 hgetBr]
                    have liftSide : ∀ (b : Bool) (cOut : Clause n),
                        a v = b →
                        cOut ∈ (restrictActiveState stN v b).clauses →
                        Clause.eval (residualClause (restrictActiveState stN v b).vars cOut) a = false →
                        cOut ∈ stN.clauses ∧ Clause.eval (residualClause stN.vars cOut) a = false := by
                      intro b cOut havb hmemB hfalB
                      obtain ⟨hcN, hNotSat⟩ := List.mem_filter.mp hmemB
                      refine ⟨hcN, ?_⟩
                      cases hev : Clause.eval (residualClause stN.vars cOut) a with
                      | false => rfl
                      | true =>
                          exfalso
                          obtain ⟨x, hxR, hxE⟩ := (Clause.eval_eq_true_iff _ a).mp hev
                          obtain ⟨hxC, hxV⟩ := List.mem_filter.mp hxR
                          by_cases hxv : x.var = v
                          · have hxs : x.sign = b := by
                              dsimp only [Lit.eval] at hxE
                              rw [hxv, havb] at hxE
                              exact (beq_iff_eq.mp hxE).symm
                            have hxeq : x = ⟨v, b⟩ := by
                              cases x; simp only [Lit.mk.injEq]; exact ⟨hxv, hxs⟩
                            exact (of_decide_eq_true hNotSat) (hxeq ▸ hxC)
                          · have hxV' : x.var ∈ (restrictActiveState stN v b).vars :=
                              List.mem_filter.mpr ⟨of_decide_eq_true hxV, decide_eq_true hxv⟩
                            have hT : Clause.eval
                                (residualClause (restrictActiveState stN v b).vars cOut) a = true :=
                              (Clause.eval_eq_true_iff _ a).mpr
                                ⟨x, List.mem_filter.mpr ⟨hxC, decide_eq_true hxV'⟩, hxE⟩
                            rw [hT] at hfalB; cases hfalB
                    cases hav : a v with
                    | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte]
                        rw [robpEvalAt_append_prefix hv1 a hjF_lt]
                        have hsF := hsem iF hiFLt a
                        rw [hgetD_F] at hsF
                        exact liftSide false _ hav hsF.1 hsF.2
                    | true =>
                        simp only [↓reduceIte]
                        rw [robpEvalAt_append_prefix hv1 a hjT_lt]
                        have hsT := hsem iT hiTLt a
                        rw [hgetD_T] at hsT
                        exact liftSide true _ hav hsT.1 hsT.2
        | compSplit stN U₁ U₂ child =>
            simp only [fullCacheNodeValid, Bool.and_eq_true] at hnd
            obtain ⟨_, hch⟩ := hnd
            rcases hgetC : prev[child]? with _ | sub
            · rw [hgetC] at hch; cases hch
            · rw [hgetC] at hch
              simp only [isActiveCompSplit, Bool.and_eq_true] at hch
              have hsubSt : activeSubState sub stN = true := hch.2
              simp only [activeSubState, Bool.and_eq_true, cnfSubsetBool_iff, List.all_eq_true,
                decide_eq_true_eq] at hsubSt
              have hchLt : child < prev.length := (List.getElem?_eq_some_iff.mp hgetC).1
              have hgetD_C : prev.getD child ⟨[], []⟩ = sub := by
                rw [List.getD_eq_getElem?_getD, hgetC, Option.getD_some]
              refine ⟨by simp only [st1, fcToROBPStep, List.length_append, List.length_singleton, hlen],
                by simp only [st1, fcToROBPStep]; omega,
                hv, ?_, ?_, ?_⟩
              · intro k hk
                by_cases hlt' : k < prev.length
                · dsimp only [st1, fcToROBPStep]
                  rw [getD_append_left_any _ _ k 0 (hlen ▸ hlt')]; exact hlt k hlt'
                · have heq : k = prev.length := by omega
                  subst heq
                  dsimp only [st1, fcToROBPStep]
                  rw [← hlen, getD_append_self_any]; exact hlt child hchLt
              · intro k hk u hu
                by_cases hlt' : k < prev.length
                · dsimp only [st1, fcToROBPStep] at hu
                  rw [getD_append_left_any _ _ k 0 (hlen ▸ hlt')] at hu
                  rw [getD_append_left_any _ _ k ⟨[], []⟩ hlt']
                  exact hq k hlt' u hu
                · have heq : k = prev.length := by omega
                  subst heq
                  dsimp only [st1, fcToROBPStep] at hu
                  rw [← hlen, getD_append_self_any] at hu
                  rw [getD_append_self_any]
                  dsimp only [FullCacheNode.state]
                  have huSub := hq child hchLt u hu
                  rw [hgetD_C] at huSub
                  exact hsubSt.1.2 u huSub
              · intro k hk a
                by_cases hlt' : k < prev.length
                · dsimp only [st1, fcToROBPStep]
                  rw [getD_append_left_any _ _ k 0 (hlen ▸ hlt'), getD_append_left_any _ _ k ⟨[], []⟩ hlt']
                  exact hsem k hlt' a
                · have heq : k = prev.length := by omega
                  subst heq
                  dsimp only [st1, fcToROBPStep]
                  rw [getD_append_self_any]; rw [← hlen, getD_append_self_any]
                  dsimp only [FullCacheNode.state]
                  have hsC := hsem child hchLt a
                  rw [hgetD_C] at hsC
                  refine ⟨hsubSt.1.1 _ hsC.1, ?_⟩
                  cases hev : Clause.eval (residualClause stN.vars
                      (robpEvalAt st.nodes a (st.idxMap.getD child 0))) a with
                  | false => rfl
                  | true =>
                      exfalso
                      obtain ⟨x, hxR, hxE⟩ := (Clause.eval_eq_true_iff _ a).mp hev
                      have hxSub : x.var ∈ sub.vars := hsubSt.2 _ hsC.1 x hxR
                      have hxC : x ∈ robpEvalAt st.nodes a (st.idxMap.getD child 0) :=
                        (List.mem_filter.mp hxR).1
                      have hT : Clause.eval (residualClause sub.vars
                          (robpEvalAt st.nodes a (st.idxMap.getD child 0))) a = true :=
                        (Clause.eval_eq_true_iff _ a).mpr
                          ⟨x, List.mem_filter.mpr ⟨hxC, decide_eq_true hxSub⟩, hxE⟩
                      have hsC2 := hsC.2; rw [hT] at hsC2; cases hsC2
        | subsume stN child =>
            simp only [fullCacheNodeValid, Bool.and_eq_true] at hnd
            obtain ⟨_, hch⟩ := hnd
            rcases hgetC : prev[child]? with _ | sub
            · rw [hgetC] at hch; cases hch
            · rw [hgetC] at hch
              have hsubSt : activeSubState sub stN = true := hch
              simp only [activeSubState, Bool.and_eq_true, cnfSubsetBool_iff, List.all_eq_true,
                decide_eq_true_eq] at hsubSt
              have hchLt : child < prev.length := (List.getElem?_eq_some_iff.mp hgetC).1
              have hgetD_C : prev.getD child ⟨[], []⟩ = sub := by
                rw [List.getD_eq_getElem?_getD, hgetC, Option.getD_some]
              refine ⟨by simp only [st1, fcToROBPStep, List.length_append, List.length_singleton, hlen],
                by simp only [st1, fcToROBPStep]; omega,
                hv, ?_, ?_, ?_⟩
              · intro k hk
                by_cases hlt' : k < prev.length
                · dsimp only [st1, fcToROBPStep]
                  rw [getD_append_left_any _ _ k 0 (hlen ▸ hlt')]; exact hlt k hlt'
                · have heq : k = prev.length := by omega
                  subst heq
                  dsimp only [st1, fcToROBPStep]
                  rw [← hlen, getD_append_self_any]; exact hlt child hchLt
              · intro k hk u hu
                by_cases hlt' : k < prev.length
                · dsimp only [st1, fcToROBPStep] at hu
                  rw [getD_append_left_any _ _ k 0 (hlen ▸ hlt')] at hu
                  rw [getD_append_left_any _ _ k ⟨[], []⟩ hlt']
                  exact hq k hlt' u hu
                · have heq : k = prev.length := by omega
                  subst heq
                  dsimp only [st1, fcToROBPStep] at hu
                  rw [← hlen, getD_append_self_any] at hu
                  rw [getD_append_self_any]
                  dsimp only [FullCacheNode.state]
                  have huSub := hq child hchLt u hu
                  rw [hgetD_C] at huSub
                  exact hsubSt.1.2 u huSub
              · intro k hk a
                by_cases hlt' : k < prev.length
                · dsimp only [st1, fcToROBPStep]
                  rw [getD_append_left_any _ _ k 0 (hlen ▸ hlt'), getD_append_left_any _ _ k ⟨[], []⟩ hlt']
                  exact hsem k hlt' a
                · have heq : k = prev.length := by omega
                  subst heq
                  dsimp only [st1, fcToROBPStep]
                  rw [getD_append_self_any]; rw [← hlen, getD_append_self_any]
                  dsimp only [FullCacheNode.state]
                  have hsC := hsem child hchLt a
                  rw [hgetD_C] at hsC
                  refine ⟨hsubSt.1.1 _ hsC.1, ?_⟩
                  cases hev : Clause.eval (residualClause stN.vars
                      (robpEvalAt st.nodes a (st.idxMap.getD child 0))) a with
                  | false => rfl
                  | true =>
                      exfalso
                      obtain ⟨x, hxR, hxE⟩ := (Clause.eval_eq_true_iff _ a).mp hev
                      have hxSub : x.var ∈ sub.vars := hsubSt.2 _ hsC.1 x hxR
                      have hxC : x ∈ robpEvalAt st.nodes a (st.idxMap.getD child 0) :=
                        (List.mem_filter.mp hxR).1
                      have hT : Clause.eval (residualClause sub.vars
                          (robpEvalAt st.nodes a (st.idxMap.getD child 0))) a = true :=
                        (Clause.eval_eq_true_iff _ a).mpr
                          ⟨x, List.mem_filter.mpr ⟨hxC, decide_eq_true hxSub⟩, hxE⟩
                      have hsC2 := hsC.2; rw [hT] at hsC2; cases hsC2
      have hrec := ih (prev ++ [nd.state]) st1
        (by rw [List.length_append, List.length_singleton]; exact hStep.1)
        hStep.2.2.1
        (fun k hk => hStep.2.2.2.1 k (by rw [List.length_append, List.length_singleton] at hk; exact hk))
        (fun k hk => hStep.2.2.2.2.1 k (by rw [List.length_append, List.length_singleton] at hk; exact hk))
        (fun k hk a hsat => by
          have hs := hStep.2.2.2.2.2 k (by rw [List.length_append, List.length_singleton] at hk; exact hk) a
          have hT := hsat _ hs.1
          have hs2 := hs.2; rw [hT] at hs2; cases hs2)
        (fun k hk => hStep.2.2.2.2.2 k (by rw [List.length_append, List.length_singleton] at hk; exact hk))
        hrest
      have hAppEq : prev ++ [nd.state] ++ rest.map FullCacheNode.state =
          prev ++ (nd :: rest).map FullCacheNode.state := by
        simp only [List.map_cons, List.append_assoc, List.singleton_append]
      have hLenEq : (prev ++ [nd.state]).length + rest.length =
          prev.length + (nd :: rest).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      rw [hAppEq, hLenEq] at hrec
      refine ⟨hrec.1, by
        have h1 : st1.nodes.length ≤ st.nodes.length + 2 := hStep.2.1
        have h2 : (fcToROBPRun st1 rest).nodes.length ≤ st1.nodes.length + 2 * rest.length := hrec.2.1
        change (fcToROBPRun st1 rest).nodes.length ≤ st.nodes.length + 2 * (rest.length + 1)
        omega,
        hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2⟩

/-- **Linear Compilation `FullCacheProof → SearchROBP` (`≤ 2 * P.size`):**
every subsumption-aware formula-caching refutation compiles linearly into a read-once branching
program refutation `SearchROBP cnf`. -/
def fullCacheToSearchROBP {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) : SearchROBP cnf :=
  let st := fcToROBPRun ⟨[], []⟩ P.nodes
  let rootIdx := st.idxMap.getD (P.nodes.length - 1) 0
  let trimmed := st.nodes.take (rootIdx + 1)
  have hinv := fcToROBP_invariant cnf P.nodes [] ⟨[], []⟩ rfl rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) P.valid
  have hpos : 0 < P.nodes.length := List.length_pos_of_ne_nil P.nonempty
  have hrootLt : rootIdx < st.nodes.length := hinv.2.2.2.1 (P.nodes.length - 1) (by omega)
  have htrimLen : trimmed.length = rootIdx + 1 := by
    dsimp only [trimmed]; rw [List.length_take]; omega
  { nodes := trimmed
    valid := robpNodesValid_take hinv.2.2.1 (rootIdx + 1)
    nonempty := by intro h; rw [h] at htrimLen; cases htrimLen
    correct := fun a => by
      rw [htrimLen, Nat.add_sub_cancel]
      rw [robpEvalAt_take hinv.2.2.1 a (rootIdx + 1) rootIdx (Nat.lt_succ_self _) hrootLt]
      have hsem := hinv.2.2.2.2.2 (P.nodes.length - 1) (by omega) a
      have hlastSt : ([] ++ P.nodes.map FullCacheNode.state).getD (P.nodes.length - 1) ⟨[], []⟩ =
          initActiveState cnf := by
        rw [List.nil_append, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_eq_getElem (by omega), Option.map_some, Option.getD_some,
          ← List.getLast_eq_getElem P.nonempty, P.root_state]
      rw [hlastSt] at hsem
      have hresId : residualClause (initActiveState cnf).vars (robpEvalAt st.nodes a rootIdx) =
          robpEvalAt st.nodes a rootIdx := by
        dsimp only [residualClause, initActiveState]
        exact List.filter_eq_self.mpr fun l _ => decide_eq_true (List.mem_finRange l.var)
      rw [← hresId]
      exact hsem.2 }

/-- Exact linear size bound `(fullCacheToSearchROBP P).size ≤ 2 * P.size`. -/
theorem fullCacheToSearchROBP_size_le {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) :
    (fullCacheToSearchROBP P).size ≤ 2 * P.size := by
  have hinv := fcToROBP_invariant cnf P.nodes [] ⟨[], []⟩ rfl rfl
    (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h)
    (fun _ h => by cases h) P.valid
  have htake : (fullCacheToSearchROBP P).size ≤ (fcToROBPRun ⟨[], []⟩ P.nodes).nodes.length := by
    dsimp only [fullCacheToSearchROBP, SearchROBP.size]
    rw [List.length_take]
    exact Nat.min_le_right _ _
  have hle : (fcToROBPRun ⟨[], []⟩ P.nodes).nodes.length ≤ 2 * P.nodes.length := by
    have := hinv.2.1; simp only [List.length_nil, Nat.zero_add] at this; exact this
  exact Nat.le_trans htake hle

/-- **100% Choice-Free Semantic Soundness of `FullCacheProof`:**
every valid subsumption-aware formula-caching refutation certifies `cnf.Unsatisfiable`. -/
theorem fullCache_sound {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) :
    CNF.Unsatisfiable cnf :=
  searchROBP_sound (fullCacheToSearchROBP P)

/-- **100% Choice-Free Semantic Soundness of `ActiveCompCacheProof`.** -/
theorem activeCompCache_sound {n : Nat} {cnf : CNF n} (P : ActiveCompCacheProof cnf) :
    CNF.Unsatisfiable cnf :=
  fullCache_sound P.toFullCacheProof

/-- **100% Choice-Free Semantic Soundness of `ActiveCacheProof`.** -/
theorem activeCache_sound {n : Nat} {cnf : CNF n} (P : ActiveCacheProof cnf) :
    CNF.Unsatisfiable cnf :=
  fullCache_sound P.toFullCacheProof

/-- Provenance-tracked Active Formula Caching packaged as a `CNFProofSystem`. -/
def activeCacheSystem : CNFProofSystem where
  Proof := ActiveCacheProof
  size := fun P => P.size
  sound := activeCache_sound

/-- Provenance-tracked Active Component Caching packaged as a `CNFProofSystem`. -/
def activeCompCacheSystem : CNFProofSystem where
  Proof := ActiveCompCacheProof
  size := fun P => P.size
  sound := activeCompCache_sound

/-- Subsumption-Aware Formula Caching (`FullCacheProof`) packaged as a `CNFProofSystem`. -/
def fullCacheSystem : CNFProofSystem where
  Proof := FullCacheProof
  size := FullCacheProof.size
  sound := fullCache_sound

/-- Every `ActiveCacheProof` is an `ActiveCompCacheProof` of identical size. -/
def activeCacheToActiveCompCache {n : Nat} {cnf : CNF n} (P : ActiveCacheProof cnf) :
    ActiveCompCacheProof cnf where
  toFullCacheProof := P.toFullCacheProof
  no_subsume := List.all_eq_true.mpr fun nd hnd => by
    have hp := List.all_eq_true.mp P.pure_fc nd hnd
    cases nd <;> first | rfl | cases hp

/-- **`ActiveCache ≤_p ActiveCompCache`:** Active Component Caching `p`-simulates Active Formula
Caching with identical size. -/
theorem activeCompCache_p_simulates_activeCache :
    PSimulates activeCompCacheSystem activeCacheSystem :=
  ⟨1, 1, fun P => ⟨activeCacheToActiveCompCache P, by
    dsimp only [activeCompCacheSystem, activeCacheSystem, activeCacheToActiveCompCache]
    simp only [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- **`ActiveCompCache ≤_p FullCache`:** Subsumption-Aware Formula Caching `p`-simulates Active
Component Caching with identical size. -/
theorem fullCache_p_simulates_activeCompCache :
    PSimulates fullCacheSystem activeCompCacheSystem :=
  ⟨1, 1, fun P => ⟨P.toFullCacheProof, by
    dsimp only [fullCacheSystem, activeCompCacheSystem]
    simp only [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-! ### Compiling Uncached DPLL (`DPLLRefutation`) into `ActiveCacheProof` -/

/-- Active state obtained from `cnf` by applying partial assignment `ρ`. -/
def activeStateUnderPartial {n : Nat} (cnf : CNF n) (ρ : PartialAssign n) : ActiveState n :=
  ⟨cnf.filter (fun c => !(c.any (fun l => ρ l.var == some l.sign))),
   (List.finRange n).filter (fun u => (ρ u).isNone)⟩

private theorem activeStateUnderPartial_empty {n : Nat} (cnf : CNF n) :
    activeStateUnderPartial cnf (emptyAssign n) = initActiveState cnf := by
  dsimp only [activeStateUnderPartial, initActiveState]
  congr 1
  · refine List.filter_eq_self.mpr fun c _ => ?_
    cases hany : c.any (fun l => emptyAssign n l.var == some l.sign) with
    | false => rfl
    | true =>
        exfalso
        obtain ⟨l, _, hl⟩ := List.any_eq_true.mp hany
        simp only [emptyAssign, beq_iff_eq] at hl; cases hl
  · exact List.filter_eq_self.mpr fun _ _ => rfl

private theorem restrictActiveState_underPartial {n : Nat} (cnf : CNF n) (ρ : PartialAssign n)
    (v : Fin n) (hnone : ρ v = none) (b : Bool) :
    restrictActiveState (activeStateUnderPartial cnf ρ) v b =
      activeStateUnderPartial cnf (assignSet ρ v b) := by
  dsimp only [restrictActiveState, activeStateUnderPartial]
  congr 1
  · rw [List.filter_filter]
    refine List.filter_congr fun c _ => ?_
    cases h1 : c.any (fun l => assignSet ρ v b l.var == some l.sign) with
    | false =>
        have h0 : c.any (fun l => ρ l.var == some l.sign) = false := by
          cases ha : c.any (fun l => ρ l.var == some l.sign) with
          | false => rfl
          | true =>
              exfalso
              obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp ha
              have heq := beq_iff_eq.mp hle
              have hne : l.var ≠ v := fun hv => by rw [hv, hnone] at heq; cases heq
              have ht : c.any (fun l => assignSet ρ v b l.var == some l.sign) = true :=
                List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr (by rw [assignSet_ne ρ hne]; exact heq)⟩
              rw [ht] at h1; cases h1
        have hnm : ⟨v, b⟩ ∉ c := fun hm => by
          have ht : c.any (fun l => assignSet ρ v b l.var == some l.sign) = true :=
            List.any_eq_true.mpr ⟨⟨v, b⟩, hm, beq_iff_eq.mpr (by rw [assignSet_self])⟩
          rw [ht] at h1; cases h1
        simp only [h0, hnm, not_false_eq_true, decide_true, Bool.not_false, Bool.and_true,
          Bool.true_and]
    | true =>
        obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp h1
        have heq := beq_iff_eq.mp hle
        by_cases hv : l.var = v
        · rw [hv, assignSet_self, Option.some.injEq] at heq
          have hleq : l = ⟨v, b⟩ := by cases l; simp only [Lit.mk.injEq]; exact ⟨hv, heq.symm⟩
          have hm : ⟨v, b⟩ ∈ c := hleq ▸ hl
          simp only [hm, not_true_eq_false, decide_false, Bool.and_false, Bool.false_and,
            Bool.not_true]
        · rw [assignSet_ne ρ hv] at heq
          have h0 : c.any (fun l => ρ l.var == some l.sign) = true :=
            List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr heq⟩
          simp only [h0, Bool.not_true, Bool.false_and, Bool.and_false]
  · rw [List.filter_filter]
    refine List.filter_congr fun u _ => ?_
    by_cases hu : u = v
    · subst hu; simp only [assignSet_self, Option.isNone_some, ne_eq, not_true_eq_false,
        decide_false, Bool.and_false, Bool.false_and]
    · rw [assignSet_ne ρ hu]
      simp only [hu, ne_eq, not_false_eq_true, decide_true, Bool.and_true, Bool.true_and]

/-- Shift child indices of a `FullCacheNode` by `off`. -/
def shiftFullCacheNode {n : Nat} (off : Nat) : FullCacheNode n → FullCacheNode n
  | .emptyClause st c => .emptyClause st c
  | .unitProp st c l ch => .unitProp st c l (ch + off)
  | .branch st v iF iT => .branch st v (iF + off) (iT + off)
  | .compSplit st U₁ U₂ ch => .compSplit st U₁ U₂ (ch + off)
  | .subsume st ch => .subsume st (ch + off)

private theorem shiftFullCacheNode_state {n : Nat} (off : Nat) (nd : FullCacheNode n) :
    (shiftFullCacheNode off nd).state = nd.state := by
  cases nd <;> rfl

private theorem shiftFullCacheNode_pureFC {n : Nat} (off : Nat) (nd : FullCacheNode n) :
    (shiftFullCacheNode off nd).isPureFC = nd.isPureFC := by
  cases nd <;> rfl

private theorem fullCacheNodesValid_shift {n : Nat} (cnf : CNF n) (pref : List (ActiveState n))
    (nds : List (FullCacheNode n)) (acc : List (ActiveState n))
    (hv : fullCacheNodesValid cnf acc nds = true) :
    fullCacheNodesValid cnf (pref ++ acc) (nds.map (shiftFullCacheNode pref.length)) = true := by
  induction nds generalizing acc with
  | nil => rfl
  | cons nd ns ih =>
      simp only [fullCacheNodesValid, Bool.and_eq_true] at hv
      have h1 : fullCacheNodeValid cnf (pref ++ acc)
          (shiftFullCacheNode pref.length nd) = true := by
        cases nd with
        | emptyClause st c => exact hv.1
        | unitProp st c l ch =>
            simp only [shiftFullCacheNode, fullCacheNodeValid, Bool.and_eq_true] at hv ⊢
            refine ⟨hv.1.1, ?_⟩
            rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
            exact hv.1.2
        | branch st v iF iT =>
            simp only [shiftFullCacheNode, fullCacheNodeValid, Bool.and_eq_true] at hv ⊢
            refine ⟨hv.1.1, ?_⟩
            rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel,
              List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
            exact hv.1.2
        | compSplit st U₁ U₂ ch =>
            simp only [shiftFullCacheNode, fullCacheNodeValid, Bool.and_eq_true] at hv ⊢
            refine ⟨hv.1.1, ?_⟩
            rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
            exact hv.1.2
        | subsume st ch =>
            simp only [shiftFullCacheNode, fullCacheNodeValid, Bool.and_eq_true] at hv ⊢
            refine ⟨hv.1.1, ?_⟩
            rw [List.getElem?_append_right (Nat.le_add_left _ _), Nat.add_sub_cancel]
            exact hv.1.2
      simp only [List.map_cons, fullCacheNodesValid, Bool.and_eq_true, shiftFullCacheNode_state,
        List.append_assoc]
      exact ⟨h1, ih (acc ++ [nd.state]) hv.2⟩

/-- Post-order compilation of a `DPLLTree n` into a pure `FullCacheNode n` DAG. -/
def dpllToActiveNodes {n : Nat} (cnf : CNF n) :
    DPLLTree n → PartialAssign n → List (FullCacheNode n)
  | .falsified c, ρ => [.emptyClause (activeStateUnderPartial cnf ρ) c]
  | .branch v l r, ρ =>
      let nl := dpllToActiveNodes cnf l (assignSet ρ v false)
      let nr := dpllToActiveNodes cnf r (assignSet ρ v true)
      nl ++ nr.map (shiftFullCacheNode nl.length) ++
        [.branch (activeStateUnderPartial cnf ρ) v (nl.length - 1) (nl.length + nr.length - 1)]

/-- `dpllToActiveNodes` preserves exact node count (`length = t.size`). -/
theorem dpllToActiveNodes_length {n : Nat} (cnf : CNF n) (t : DPLLTree n) (ρ : PartialAssign n) :
    (dpllToActiveNodes cnf t ρ).length = t.size := by
  induction t generalizing ρ with
  | falsified _ => rfl
  | branch _ l r ihL ihR =>
      simp only [dpllToActiveNodes, List.length_append, List.length_map, List.length_singleton,
        DPLLTree.size, ihL, ihR]; omega

private theorem dpllToActiveNodes_spec {n : Nat} (cnf : CNF n) (t : DPLLTree n) :
    ∀ (ρ : PartialAssign n), t.isValid cnf ρ = true →
      let nds := dpllToActiveNodes cnf t ρ
      fullCacheNodesValid cnf [] nds = true ∧
      nds.all FullCacheNode.isPureFC = true ∧
      ∃ hne : nds ≠ [], (nds.getLast hne).state = activeStateUnderPartial cnf ρ := by
  induction t with
  | falsified c =>
      intro ρ hv
      simp only [DPLLTree.isValid, Bool.and_eq_true, decide_eq_true_eq] at hv
      have hsub : cnfSubsetBool (activeStateUnderPartial cnf ρ).clauses cnf = true :=
        cnfSubsetBool_iff.mpr fun d hd => (List.mem_filter.mp hd).1
      have hcMem : c ∈ (activeStateUnderPartial cnf ρ).clauses := by
        refine List.mem_filter.mpr ⟨hv.1, ?_⟩
        cases hany : c.any (fun l => ρ l.var == some l.sign) with
        | false => rfl
        | true =>
            exfalso
            obtain ⟨l, hl, hle⟩ := List.any_eq_true.mp hany
            have h1 := beq_iff_eq.mp hle
            have h2 := (Clause.falsifiedBy_iff ρ c).mp hv.2 l hl
            rw [h1, Option.some.injEq] at h2
            cases hs : l.sign <;> simp only [hs, Bool.not_true, Bool.not_false] at h2 <;> cases h2
      have hresNil : residualClause (activeStateUnderPartial cnf ρ).vars c = [] := by
        refine List.filter_eq_nil_iff.mpr fun l hl => ?_
        have hf := (Clause.falsifiedBy_iff ρ c).mp hv.2 l hl
        have hnm : l.var ∉ (activeStateUnderPartial cnf ρ).vars := fun hm => by
          have hn := (List.mem_filter.mp hm).2
          rw [hf] at hn; cases hn
        simp only [hnm, decide_false, Bool.false_eq_true, not_false_eq_true]
      refine ⟨by simp only [dpllToActiveNodes, fullCacheNodesValid, fullCacheNodeValid, hsub,
        decide_eq_true hcMem, decide_eq_true hresNil, Bool.and_true],
        rfl, List.cons_ne_nil _ _, rfl⟩
  | branch v l r ihL ihR =>
      intro ρ hv
      simp only [DPLLTree.isValid, Bool.and_eq_true, Option.isNone_iff_eq_none] at hv
      obtain ⟨⟨hnone, hlv⟩, hrv⟩ := hv
      obtain ⟨hvL, hpL, hneL, hlastL⟩ := ihL (assignSet ρ v false) hlv
      obtain ⟨hvR, hpR, hneR, hlastR⟩ := ihR (assignSet ρ v true) hrv
      let nl := dpllToActiveNodes cnf l (assignSet ρ v false)
      let nr := dpllToActiveNodes cnf r (assignSet ρ v true)
      have hposL : 0 < nl.length := List.length_pos_of_ne_nil hneL
      have hposR : 0 < nr.length := List.length_pos_of_ne_nil hneR
      let pref := nl ++ nr.map (shiftFullCacheNode nl.length)
      let prefS := pref.map FullCacheNode.state
      let rootNd := FullCacheNode.branch (activeStateUnderPartial cnf ρ) v
        (nl.length - 1) (nl.length + nr.length - 1)
      have hvPref : fullCacheNodesValid cnf [] pref = true := by
        dsimp only [pref]
        rw [fullCacheNodesValid_append, hvL, Bool.true_and, List.nil_append]
        have hsh := fullCacheNodesValid_shift cnf (nl.map FullCacheNode.state) nr [] hvR
        rw [List.append_nil, List.length_map] at hsh
        exact hsh
      have hgetL : prefS[nl.length - 1]? =
          some (activeStateUnderPartial cnf (assignSet ρ v false)) := by
        dsimp only [prefS, pref]
        rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; omega),
          List.getElem?_map, List.getElem?_eq_getElem (by omega), Option.map_some,
          ← List.getLast_eq_getElem hneL, hlastL]
      have hgetR : prefS[nl.length + nr.length - 1]? =
          some (activeStateUnderPartial cnf (assignSet ρ v true)) := by
        dsimp only [prefS, pref]
        rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
          List.length_map]
        have hsub : nl.length + nr.length - 1 - nl.length = nr.length - 1 := by omega
        rw [hsub, List.map_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
          Option.map_some, Function.comp_apply, shiftFullCacheNode_state,
          ← List.getLast_eq_getElem hneR, hlastR]
      have hsub : cnfSubsetBool (activeStateUnderPartial cnf ρ).clauses cnf = true :=
        cnfSubsetBool_iff.mpr fun d hd => (List.mem_filter.mp hd).1
      have hvMem : v ∈ (activeStateUnderPartial cnf ρ).vars :=
        List.mem_filter.mpr ⟨List.mem_finRange v, by rw [hnone]; rfl⟩
      have hvAll : fullCacheNodesValid cnf [] (pref ++ [rootNd]) = true := by
        rw [fullCacheNodesValid_append, hvPref, Bool.true_and, List.nil_append]
        simp only [fullCacheNodesValid, Bool.and_true]
        change fullCacheNodeValid cnf prefS rootNd = true
        dsimp only [rootNd, fullCacheNodeValid]
        rw [hgetL, hgetR]
        simp only [hsub, decide_eq_true hvMem, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨(restrictActiveState_underPartial cnf ρ v hnone false).symm,
          (restrictActiveState_underPartial cnf ρ v hnone true).symm⟩
      have hpAll : (pref ++ [rootNd]).all FullCacheNode.isPureFC = true := by
        simp only [pref, rootNd, List.all_append, List.all_map, List.all_cons, List.all_nil,
          FullCacheNode.isPureFC, Bool.and_true, Bool.and_eq_true]
        refine ⟨hpL, List.all_eq_true.mpr fun x hx => ?_⟩
        rw [Function.comp_apply, shiftFullCacheNode_pureFC]
        exact List.all_eq_true.mp hpR x hx
      refine ⟨hvAll, hpAll, List.append_ne_nil_of_right_ne_nil pref (List.cons_ne_nil _ _), ?_⟩
      change ((pref ++ [rootNd]).getLast _).state = activeStateUnderPartial cnf ρ
      rw [List.getLast_append_singleton]; rfl

/-- Compile any `DPLLRefutation cnf` into a pure `ActiveCacheProof cnf` of exact size
`d.tree.size`. -/
def dpllToActiveCache {n : Nat} {cnf : CNF n} (d : DPLLRefutation cnf) : ActiveCacheProof cnf :=
  have hsp := dpllToActiveNodes_spec cnf d.tree (emptyAssign n) d.valid
  { nodes := dpllToActiveNodes cnf d.tree (emptyAssign n)
    valid := hsp.1
    nonempty := hsp.2.2.choose
    root_state := by rw [hsp.2.2.choose_spec, activeStateUnderPartial_empty]
    pure_fc := hsp.2.1 }

/-- **`DPLL_no_cache ≤_p ActiveCache`:** Active Formula Caching linearly `p`-simulates uncached
DPLL (`size = d.tree.size`). -/
theorem activeCache_p_simulates_dpllNoCache :
    PSimulates activeCacheSystem dpllNoCacheSystem :=
  ⟨1, 1, fun d => ⟨dpllToActiveCache d, by
    dsimp only [activeCacheSystem, dpllNoCacheSystem, dpllToActiveCache, FullCacheProof.size]
    rw [dpllToActiveNodes_length]; simp only [Nat.one_mul, Nat.pow_one]; omega⟩⟩

/-- **`TreeRes ≤_p ActiveCache`:** Active Formula Caching linearly `p`-simulates Tree-Like
Resolution. -/
theorem activeCache_p_simulates_treeRes :
    PSimulates activeCacheSystem treeResSystem :=
  PSimulates.trans activeCache_p_simulates_dpllNoCache treeRes_p_equiv_dpllNoCache.2

/-! ## Section 4: Read-Once Branching Program Refutations (`FBDDRefutation`) & BIPS Equivalence -/

/-- Falsified-clause **Read-Once Branching Program Refutation (`FBDDRefutation cnf`)**:
a topologically ordered read-once decision DAG (`ROBPNode n`) where no variable is queried twice
along any root-to-leaf path, and every leaf is labeled by a clause `c ∈ cnf` falsified by all
total assignments reaching that leaf. -/
structure FBDDRefutation {n : Nat} (cnf : CNF n) where
  toSearchROBP : SearchROBP cnf

/-- Number of nodes in an `FBDDRefutation`. -/
def FBDDRefutation.size {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) : Nat :=
  B.toSearchROBP.size

/-- Every `FBDDRefutation` has size at least `1`. -/
theorem FBDDRefutation.one_le_size {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) :
    1 ≤ B.size :=
  B.toSearchROBP.one_le_size

/-- **100% Choice-Free Semantic Soundness of `FBDDRefutation`:**
every valid read-once branching program refutation certifies `cnf.Unsatisfiable`. -/
theorem fbddRefutation_sound {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) :
    CNF.Unsatisfiable cnf :=
  searchROBP_sound B.toSearchROBP

/-- Word-level soundness of `FBDDRefutation` wired to `OptimalProofSystems.unSatWord`. -/
theorem fbddRefutation_sound_unSatWord {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) :
    unSatWord (encodeFormula cnf.toFormula) = true :=
  (CNF.unsat_iff_unSatWord cnf).mp (fbddRefutation_sound B)

/-- `FBDDRefutation` packaged as a `CNFProofSystem`. -/
def fbddSystem : CNFProofSystem where
  Proof := FBDDRefutation
  size := FBDDRefutation.size
  sound := fbddRefutation_sound

/-- **Exact Size-Preserving Compilation `RegularRes → FBDDRefutation` (`B.size ≤ π.size`).** -/
def regularResToFBDD {n : Nat} {cnf : CNF n} (π : RegularResProof cnf) : FBDDRefutation cnf :=
  ⟨regularResToSearchROBP π⟩

/-- **Exact Size-Preserving Compilation `FBDDRefutation → RegularRes` (`π.size = B.size`).** -/
def fbddToRegularRes {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) : RegularResProof cnf :=
  searchROBPToRegularRes B.toSearchROBP

/-- `fbddToRegularRes` preserves exact size (`π.size = B.size`). -/
theorem fbddToRegularRes_size_eq {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) :
    (fbddToRegularRes B).size = B.size := by
  dsimp only [fbddToRegularRes, searchROBPToRegularRes, RegularResProof.size,
    FBDDRefutation.size, SearchROBP.size]
  exact robpToDAGStepsAux_length [] B.toSearchROBP.nodes

/-- **Exact Bidirectional Equivalence `FBDDRefutation ↔ RegularResProof`:**
every `RegularResProof cnf` compiles to an `FBDDRefutation cnf` of size `≤ π.size`, and every
`FBDDRefutation cnf` compiles to a `RegularResProof cnf` of exact size `= B.size`. -/
theorem fbdd_regularRes_exact_equiv {n : Nat} (cnf : CNF n) :
    (∀ π : RegularResProof cnf, ∃ B : FBDDRefutation cnf, B.size ≤ π.size) ∧
    (∀ B : FBDDRefutation cnf, ∃ π : RegularResProof cnf, π.size = B.size) :=
  ⟨fun π => let ⟨B, hB⟩ := regularRes_to_searchROBP π; ⟨⟨B⟩, hB⟩,
   fun B => ⟨fbddToRegularRes B, fbddToRegularRes_size_eq B⟩⟩

/-- **`FBDD ≡_p RegularRes`:** Read-Once Branching Program Refutations and Regular Resolution
`p`-simulate each other with linear (`1×`) size bounds. -/
theorem fbdd_p_equiv_regularRes :
    PSimulates fbddSystem regularResSystem ∧ PSimulates regularResSystem fbddSystem := by
  constructor
  · refine ⟨1, 1, fun π => ?_⟩
    obtain ⟨B, hB⟩ := regularRes_to_searchROBP π
    refine ⟨⟨B⟩, ?_⟩
    dsimp only [fbddSystem, regularResSystem, FBDDRefutation.size]
    simp only [Nat.one_mul, Nat.pow_one]; omega
  · refine ⟨1, 1, fun B => ⟨fbddToRegularRes B, ?_⟩⟩
    have hsz := fbddToRegularRes_size_eq B
    dsimp only [fbddSystem, regularResSystem]
    simp only [Nat.one_mul, Nat.pow_one]; omega

/-- **Ordered Resolution / OBDD-Search Embedding (`OrderedRes ≡_p OBDD_search ≤_p FBDD`):**
every `OrderedResProof π cnf` compiles via `OrderedSearchROBP π.reverse cnf` into an
`FBDDRefutation cnf` of size `≤ p.size`. -/
theorem orderedRes_to_fbdd {n : Nat} {π : VarOrder n} {cnf : CNF n}
    (p : OrderedResProof π cnf) :
    ∃ (O : OrderedSearchROBP π.reverse cnf) (B : FBDDRefutation cnf),
      O.size ≤ p.size ∧ B.size = O.size := by
  obtain ⟨O, hO⟩ := orderedRes_to_orderedSearchROBP p
  exact ⟨O, ⟨O.toSearchROBP⟩, hO, rfl⟩

/-- **`OrderedRes ≤_p FBDD`:** Read-Once Branching Program Refutations linearly `p`-simulate
Ordered Resolution (across arbitrary variable orderings). -/
theorem fbdd_p_simulates_orderedRes :
    PSimulates fbddSystem orderedResSystem := by
  refine ⟨1, 1, fun p => ?_⟩
  obtain ⟨O, B, hO, hB⟩ := orderedRes_to_fbdd p.2
  refine ⟨B, ?_⟩
  dsimp only [fbddSystem, orderedResSystem]
  simp only [Nat.one_mul, Nat.pow_one]; omega

/-- **Linear Compilation `FullCacheProof → FBDDRefutation` (`B.size ≤ 2 * P.size`).** -/
def fullCacheToFBDD {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) : FBDDRefutation cnf :=
  ⟨fullCacheToSearchROBP P⟩

/-- Exact linear size bound `(fullCacheToFBDD P).size ≤ 2 * P.size`. -/
theorem fullCacheToFBDD_size_le {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf) :
    (fullCacheToFBDD P).size ≤ 2 * P.size :=
  fullCacheToSearchROBP_size_le P

/-- **`FullCache ≤_p FBDD`:** `FBDDRefutation` linearly `p`-simulates `FullCacheProof` (`≤ 2 * S`). -/
theorem fbdd_p_simulates_fullCache :
    PSimulates fbddSystem fullCacheSystem :=
  ⟨2, 1, fun P => ⟨fullCacheToFBDD P, by
    have h := fullCacheToFBDD_size_le P
    dsimp only [fbddSystem, fullCacheSystem]
    simp only [Nat.pow_one]; omega⟩⟩

/-- **`ActiveCompCache ≤_p FBDD`:** `FBDDRefutation` linearly `p`-simulates
`ActiveCompCacheProof` (`≤ 2 * S`). -/
theorem fbdd_p_simulates_activeCompCache :
    PSimulates fbddSystem activeCompCacheSystem :=
  PSimulates.trans fbdd_p_simulates_fullCache fullCache_p_simulates_activeCompCache

/-- **`ActiveCache ≤_p FBDD`:** `FBDDRefutation` linearly `p`-simulates `ActiveCacheProof`
(`≤ 2 * S`). -/
theorem fbdd_p_simulates_activeCache :
    PSimulates fbddSystem activeCacheSystem :=
  PSimulates.trans fbdd_p_simulates_activeCompCache activeCompCache_p_simulates_activeCache

/-! ### Reverse BIPS Compilation: `FBDDRefutation → FullCacheProof` (`≤ 3 * B.size + 1`) -/

/-- Direct inductive reachability predicate from `start` to `target` in an ROBP DAG:
equivalent to `∃ tr, ROBPPath nodes start target tr`. -/
def ROBPReachable {n : Nat} (nodes : List (ROBPNode n)) (start target : Nat) : Prop :=
  ∃ tr : List (Fin n × Bool), ROBPPath nodes start target tr

/-- Collect all sink clauses reachable below each node index of a `ROBPNode` list. -/
def robpNodeSinks {n : Nat} (prev : List (CNF n)) : ROBPNode n → CNF n
  | .sink c => [c]
  | .branch _ iF iT => prev.getD iF [] ++ prev.getD iT []

/-- Bottom-up accumulation of reachable sink clauses for every node in `nodes`. -/
def robpSinksRun {n : Nat} : List (CNF n) → List (ROBPNode n) → List (CNF n)
  | prev, [] => prev
  | prev, nd :: nds => robpSinksRun (prev ++ [robpNodeSinks prev nd]) nds

/-- Reachable sink clauses below node index `i` in `nodes`. -/
def robpSinksAt {n : Nat} (nodes : List (ROBPNode n)) (i : Nat) : CNF n :=
  (robpSinksRun [] nodes).getD i []

private theorem robpSinksRun_length {n : Nat} (prev : List (CNF n)) (nds : List (ROBPNode n)) :
    (robpSinksRun prev nds).length = prev.length + nds.length := by
  induction nds generalizing prev with
  | nil => exact (Nat.add_zero _).symm
  | cons nd ns ih =>
      rw [robpSinksRun, ih, List.length_append, List.length_singleton, List.length_cons]; omega

private theorem robpSinksRun_append {n : Nat} (prev : List (CNF n))
    (ns₁ ns₂ : List (ROBPNode n)) :
    robpSinksRun prev (ns₁ ++ ns₂) = robpSinksRun (robpSinksRun prev ns₁) ns₂ := by
  induction ns₁ generalizing prev with
  | nil => rfl
  | cons nd ns ih => exact ih _

private theorem robpSinksRun_getD_prefix {n : Nat} (nds : List (ROBPNode n))
    (prev : List (CNF n)) (i : Nat) (hi : i < prev.length) :
    (robpSinksRun prev nds).getD i [] = prev.getD i [] := by
  induction nds generalizing prev with
  | nil => rfl
  | cons nd ns ih =>
      rw [robpSinksRun, ih _ (by rw [List.length_append, List.length_singleton]; omega),
        List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem robpSinksAt_eq {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) {i : Nat} {nd : ROBPNode n}
    (hget : nodes[i]? = some nd) :
    match nd with
    | .sink c => robpSinksAt nodes i = [c]
    | .branch _ iF iT => robpSinksAt nodes i = robpSinksAt nodes iF ++ robpSinksAt nodes iT := by
  obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hget
  have hsplit : nodes = nodes.take i ++ [nd] ++ nodes.drop (i + 1) := by
    have hdrop : nodes.drop i = nd :: nodes.drop (i + 1) := by
      rw [List.drop_eq_getElem_cons hi, hval]
    rw [List.append_assoc, List.singleton_append, ← hdrop, List.take_append_drop]
  have hlenTake : (robpSinksRun [] (nodes.take i)).length = i := by
    rw [robpSinksRun_length, List.length_nil, Nat.zero_add, List.length_take]
    exact Nat.min_eq_left (Nat.le_of_lt hi)
  have hAt : robpSinksAt nodes i = robpNodeSinks (robpSinksRun [] (nodes.take i)) nd := by
    dsimp only [robpSinksAt]
    conv_lhs => rw [hsplit]
    rw [robpSinksRun_append, robpSinksRun_append]
    dsimp only [robpSinksRun]
    rw [robpSinksRun_getD_prefix _ _ i (by rw [List.length_append, List.length_singleton, hlenTake]; omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlenTake]),
      hlenTake, Nat.sub_self]
    rfl
  have hPref : ∀ j, j < i → (robpSinksRun [] (nodes.take i)).getD j [] = robpSinksAt nodes j := by
    intro j hj
    symm
    dsimp only [robpSinksAt]
    conv_lhs => rw [hsplit]
    rw [robpSinksRun_append, robpSinksRun_append]
    rw [robpSinksRun_getD_prefix (nodes.drop (i + 1)) _ j (by
      rw [robpSinksRun_length, hlenTake, List.length_singleton]; omega)]
    rw [robpSinksRun_getD_prefix [nd] _ j (by rw [hlenTake]; exact hj)]
  have hloc := robpNodesValid_at hv hget
  cases nd with
  | sink c => exact hAt
  | branch v iF iT =>
      obtain ⟨hiF, hiT, _, _, _⟩ := hloc
      rw [hAt]
      dsimp only [robpNodeSinks]
      rw [hPref iF hiF, hPref iT hiT]

/-- Every sink clause `c ∈ robpSinksAt nodes i` is reached by an explicit `ROBPPath` from `i` to
some `.sink c` node. -/
private theorem mem_robpSinksAt_imp_path {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) :
    ∀ i, i < nodes.length → ∀ c ∈ robpSinksAt nodes i,
      ∃ s tr, s < nodes.length ∧ nodes[s]? = some (.sink c) ∧ ROBPPath nodes i s tr := by
  intro i
  induction i using Nat.strongRecOn with
  | ind i ih =>
      intro hi c hc
      rcases hget : nodes[i]? with _ | nd
      · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
      · have hsEq := robpSinksAt_eq hv hget
        have hloc := robpNodesValid_at hv hget
        cases nd with
        | sink c₀ =>
            rw [hsEq, List.mem_singleton] at hc; subst hc
            exact ⟨i, [], hi, hget, .refl i⟩
        | branch v iF iT =>
            obtain ⟨hiF, hiT, _, _, _⟩ := hloc
            rw [hsEq, List.mem_append] at hc
            rcases hc with hcF | hcT
            · obtain ⟨s, tr, hs, hgs, hp⟩ := ih iF hiF (Nat.lt_trans hiF hi) c hcF
              exact ⟨s, (v, false) :: tr, hs, hgs, .stepFalse hget hp⟩
            · obtain ⟨s, tr, hs, hgs, hp⟩ := ih iT hiT (Nat.lt_trans hiT hi) c hcT
              exact ⟨s, (v, true) :: tr, hs, hgs, .stepTrue hget hp⟩

/-- Every sink clause `c ∈ robpSinksAt nodes i` belongs to `cnf`. -/
private theorem mem_robpSinksAt_mem_cnf {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) {i : Nat} (hi : i < nodes.length)
    {c : Clause n} (hc : c ∈ robpSinksAt nodes i) : c ∈ cnf := by
  obtain ⟨s, _, _, hgs, _⟩ := mem_robpSinksAt_imp_path hv i hi c hc
  exact (robpNodesValid_at hv hgs).1

/-- Concatenation of two `ROBPPath`s. -/
private theorem robpPath_trans {n : Nat} {nodes : List (ROBPNode n)}
    {u v w : Nat} {tr₁ tr₂ : List (Fin n × Bool)}
    (p₁ : ROBPPath nodes u v tr₁) (p₂ : ROBPPath nodes v w tr₂) :
    ROBPPath nodes u w (tr₁ ++ tr₂) := by
  induction p₁ with
  | refl _ => exact p₂
  | stepFalse hget _ ih => exact .stepFalse hget (ih p₂)
  | stepTrue hget _ ih => exact .stepTrue hget (ih p₂)

/-- Construct a total assignment agreeing with a `ROBPPath` trace `tr` (using the first occurrence
of each variable, with default `d` elsewhere). -/
private def assignOfTrace {n : Nat} (tr : List (Fin n × Bool)) (d : Fin n → Bool) :
    Assignment n :=
  fun u => match tr.find? (fun p => decide (p.1 = u)) with
    | some (_, b) => b
    | none => d u

/-- Every `(v, b)` in a valid `ROBPPath` trace appears at most once (by read-once disjointness),
so `assignOfTrace tr d` satisfies every step in `tr` and equals `d u` outside `tr`. -/
private theorem robpPath_var_in_queried {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) {u w : Nat} {tr : List (Fin n × Bool)}
    (hp : ROBPPath nodes u w tr) :
    ∀ p ∈ tr, p.1 ∈ robpQueriedAt nodes u := by
  induction hp with
  | refl _ => intro _ h; cases h
  | stepFalse hget _ ih =>
      intro p hm
      have hloc := robpNodesValid_at hv hget
      rw [hloc.2.2.2.2]
      rcases List.mem_cons.mp hm with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ih p htail))
  | stepTrue hget _ ih =>
      intro p hm
      have hloc := robpNodesValid_at hv hget
      rw [hloc.2.2.2.2]
      rcases List.mem_cons.mp hm with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih p htail))

private theorem robpPath_trace_nodup {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) :
    ∀ {u w : Nat} {tr : List (Fin n × Bool)},
      ROBPPath nodes u w tr → (tr.map Prod.fst).Nodup := by
  intro u w tr hp
  induction hp with
  | refl _ => exact List.nodup_nil
  | @stepFalse u iF iT w v tr hget hp' ih =>
      obtain ⟨_, _, hninF, _, _⟩ := robpNodesValid_at hv hget
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
      obtain ⟨⟨v', b'⟩, hmem, heq⟩ := List.mem_map.mp hm
      dsimp only at heq; subst heq
      exact hninF (robpPath_var_in_queried hv hp' (v', b') hmem)
  | @stepTrue u iF iT w v tr hget hp' ih =>
      obtain ⟨_, _, _, hninT, _⟩ := robpNodesValid_at hv hget
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih⟩
      obtain ⟨⟨v', b'⟩, hmem, heq⟩ := List.mem_map.mp hm
      dsimp only at heq; subst heq
      exact hninT (robpPath_var_in_queried hv hp' (v', b') hmem)

private theorem assignOfTrace_mem {n : Nat} {tr : List (Fin n × Bool)}
    (hnd : (tr.map Prod.fst).Nodup) (d : Fin n → Bool) {v : Fin n} {b : Bool}
    (hm : (v, b) ∈ tr) : assignOfTrace tr d v = b := by
  induction tr with
  | nil => cases hm
  | cons p ps ih =>
      obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
      dsimp only [assignOfTrace, List.find?]
      rcases List.mem_cons.mp hm with rfl | hm'
      · simp only [decide_true]
      · have hne : p.1 ≠ v := fun heq => hnot (heq ▸ List.mem_map.mpr ⟨(v, b), hm', rfl⟩)
        simp only [hne, decide_false]
        exact ih hnd' hm'

private theorem assignOfTrace_not_mem {n : Nat} {tr : List (Fin n × Bool)}
    (d : Fin n → Bool) {v : Fin n} (hnm : v ∉ tr.map Prod.fst) :
    assignOfTrace tr d v = d v := by
  induction tr with
  | nil => rfl
  | cons p ps ih =>
      dsimp only [assignOfTrace, List.find?]
      have hne : p.1 ≠ v := fun heq => hnm (heq ▸ List.mem_cons_self)
      simp only [hne, decide_false]
      exact ih (fun hm => hnm (List.mem_cons_of_mem p.1 hm))

/-- **Read-Once Sink Locality Lemma:** Along any root-to-sink path `tr` in `B : SearchROBP cnf`
ending at `.sink c`, every literal `l ∈ c` must be falsified by `tr` (in particular `(l.var, !l.sign) ∈ tr`). -/
private theorem searchROBP_path_falsifies_sink {n : Nat} {cnf : CNF n} (B : SearchROBP cnf)
    {s : Nat} {c : Clause n} {tr : List (Fin n × Bool)}
    (hp : ROBPPath B.nodes (B.nodes.length - 1) s tr) (hgs : B.nodes[s]? = some (.sink c))
    {l : Lit n} (hl : l ∈ c) : (l.var, !l.sign) ∈ tr := by
  have hnd := robpPath_trace_nodup B.valid hp
  -- Test against `assignOfTrace tr (fun _ => l.sign)`.
  let a := assignOfTrace tr (fun _ => l.sign)
  have hagree : ∀ p ∈ tr, a p.1 = p.2 := fun p hp' => assignOfTrace_mem hnd _ hp'
  have hev : robpEvalAt B.nodes a (B.nodes.length - 1) = c := by
    rw [robpPath_eval_eq B.valid hp hagree, robpEvalAt_sink hgs]
  have hfal := B.correct a
  rw [hev] at hfal
  have hlFal : l.eval a = false := by
    cases hle : l.eval a with
    | false => rfl
    | true =>
        have hT : Clause.eval c a = true := (Clause.eval_eq_true_iff c a).mpr ⟨l, hl, hle⟩
        rw [hT] at hfal; cases hfal
  by_cases hmem : l.var ∈ tr.map Prod.fst
  · obtain ⟨⟨v', b'⟩, hm', heq⟩ := List.mem_map.mp hmem
    dsimp only at heq; subst heq
    have ha : a l.var = b' := assignOfTrace_mem hnd (fun _ => l.sign) hm'
    dsimp only [Lit.eval] at hlFal
    rw [ha] at hlFal
    have hbeq : b' = !l.sign := by
      cases hb : b' <;> cases hs : l.sign <;> simp only [hb, hs] at hlFal ⊢ <;>
        first | rfl | cases hlFal
    exact hbeq ▸ hm'
  · exfalso
    have ha : a l.var = l.sign := assignOfTrace_not_mem (fun _ => l.sign) hmem
    dsimp only [Lit.eval] at hlFal
    rw [ha] at hlFal
    cases hs : l.sign <;> simp only [hs] at hlFal <;> cases hlFal

/-- Top-down reachability propagation step over a topologically ordered `ROBPNode` list. -/
private def markReachableStep {n : Nat} (nodes : List (ROBPNode n)) (k : Nat)
    (reach : List Nat) : List Nat :=
  if k ∈ reach then
    match nodes[k]? with
    | some (.branch _ iF iT) => iF :: iT :: reach
    | _ => reach
  else reach

private def reachListAux {n : Nat} (nodes : List (ROBPNode n)) : Nat → List Nat → List Nat
  | 0, reach => reach
  | k + 1, reach => reachListAux nodes k (markReachableStep nodes k reach)

private theorem reachListAux_mono {n : Nat} (nodes : List (ROBPNode n)) :
    ∀ k reach x, x ∈ reach → x ∈ reachListAux nodes k reach
  | 0, _, _, hx => hx
  | k + 1, reach, x, hx => by
      dsimp only [reachListAux]
      apply reachListAux_mono
      unfold markReachableStep
      split_ifs
      · cases nodes[k]? with
        | none => exact hx
        | some nd =>
            cases nd with
            | sink _ => exact hx
            | branch _ iF iT => exact List.mem_cons_of_mem iF (List.mem_cons_of_mem iT hx)
      · exact hx

private theorem reachListAux_only_below {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) :
    ∀ k reach x, x ∈ reachListAux nodes k reach → x ∉ reach → x < k
  | 0, _, _, hx, hnr => False.elim (hnr hx)
  | k + 1, reach, x, hx, hnr => by
      by_cases hxr : x ∈ markReachableStep nodes k reach
      · dsimp only [markReachableStep] at hxr
        split_ifs at hxr
        · cases hget : nodes[k]? with
          | none => rw [hget] at hxr; exact False.elim (hnr hxr)
          | some nd =>
              rw [hget] at hxr
              cases nd with
              | sink _ => exact False.elim (hnr hxr)
              | branch v iF iT =>
                  obtain ⟨hiF, hiT, _, _, _⟩ := robpNodesValid_at hv hget
                  rcases List.mem_cons.mp hxr with rfl | hxr'
                  · omega
                  · rcases List.mem_cons.mp hxr' with rfl | hxr''
                    · omega
                    · exact False.elim (hnr hxr'')
        · exact False.elim (hnr hxr)
      · have hlt := reachListAux_only_below hv k (markReachableStep nodes k reach) x hx hxr
        omega

private theorem reachListAux_branch_children {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) :
    ∀ k reach u v iF iT, u < k → u ∈ reachListAux nodes k reach →
      nodes[u]? = some (.branch v iF iT) →
      iF ∈ reachListAux nodes k reach ∧ iT ∈ reachListAux nodes k reach
  | 0, _, _, _, _, _, hu, _, _ => by omega
  | k + 1, reach, u, v, iF, iT, hu, hmem, hget => by
      by_cases huk : u = k
      · subst huk
        have huIn : u ∈ reach := by
          by_contra hnr
          have hlt := reachListAux_only_below hv u (markReachableStep nodes u reach) u hmem
          -- First check if `u ∈ markReachableStep nodes u reach`:
          have hnm : u ∉ markReachableStep nodes u reach := by
            unfold markReachableStep
            split_ifs
            exact hnr
          have hlt' := hlt hnm
          omega
        have hstep : markReachableStep nodes u reach = iF :: iT :: reach := by
          unfold markReachableStep
          simp only [huIn, ↓reduceIte, hget]
        dsimp only [reachListAux]
        rw [hstep]
        exact ⟨reachListAux_mono nodes u _ iF List.mem_cons_self,
          reachListAux_mono nodes u _ iT (List.mem_cons_of_mem iF List.mem_cons_self)⟩
      · exact reachListAux_branch_children hv k (markReachableStep nodes k reach) u v iF iT
          (by omega) hmem hget

private theorem reachListAux_sound_path {n : Nat} {cnf : CNF n} {nodes : List (ROBPNode n)}
    (hv : robpNodesValid cnf [] nodes = true) (root : Nat) :
    ∀ k reach,
      (∀ x ∈ reach, ROBPReachable nodes root x) →
      ∀ x ∈ reachListAux nodes k reach, ROBPReachable nodes root x
  | 0, _, h, x, hx => h x hx
  | k + 1, reach, h, x, hx => by
      refine reachListAux_sound_path hv root k (markReachableStep nodes k reach) ?_ x hx
      intro y hy
      dsimp only [markReachableStep] at hy
      split_ifs at hy with hk
      · cases hget : nodes[k]? with
        | none => rw [hget] at hy; exact h y hy
        | some nd =>
            rw [hget] at hy
            cases nd with
            | sink _ => exact h y hy
            | branch v iF iT =>
                obtain ⟨tr, hp⟩ := h k hk
                rcases List.mem_cons.mp hy with hyF | hy'
                · rw [hyF]
                  exact ⟨tr ++ [(v, false)],
                    robpPath_trans hp (.stepFalse hget (.refl iF))⟩
                · rcases List.mem_cons.mp hy' with hyT | hy''
                  · rw [hyT]
                    exact ⟨tr ++ [(v, true)],
                      robpPath_trans hp (.stepTrue hget (.refl iT))⟩
                  · exact h y hy''
      · exact h y hy

/-- Compile a `SearchROBP cnf` into a `FullCacheProof cnf` of size `≤ 3 * B.size + 1` by
emitting nodes only for root-reachable indices of `B`. -/
private def robpToFullCacheReachAux {n : Nat} {cnf : CNF n} (B : SearchROBP cnf)
    (reach : List Nat) : (k : Nat) → List (FullCacheNode n) × List Nat
  | 0 => ([], [])
  | k + 1 =>
      let (acc, idxMap) := robpToFullCacheReachAux B reach k
      if k ∈ reach then
        let stK : ActiveState n := ⟨robpSinksAt B.nodes k, robpQueriedAt B.nodes k⟩
        match B.nodes[k]? with
        | some (.sink c) =>
            (acc ++ [.emptyClause stK c], idxMap ++ [acc.length])
        | some (.branch v iF iT) =>
            let jF := idxMap.getD iF 0
            let jT := idxMap.getD iT 0
            let stF := restrictActiveState stK v false
            let stT := restrictActiveState stK v true
            (acc ++ [.subsume stF jF, .subsume stT jT, .branch stK v acc.length (acc.length + 1)],
             idxMap ++ [acc.length + 2])
        | none => (acc, idxMap ++ [0])
      else (acc, idxMap ++ [0])

private theorem robpToFullCacheReachAux_spec {n : Nat} {cnf : CNF n} (B : SearchROBP cnf)
    (reach : List Nat)
    (hclosed : ∀ u v iF iT, u < B.nodes.length → u ∈ reach →
      B.nodes[u]? = some (.branch v iF iT) → iF ∈ reach ∧ iT ∈ reach)
    (hsound : ∀ u ∈ reach, ROBPReachable B.nodes (B.nodes.length - 1) u) :
    ∀ k, k ≤ B.nodes.length →
      let res := robpToFullCacheReachAux B reach k
      res.1.length ≤ 3 * k ∧
      res.2.length = k ∧
      fullCacheNodesValid cnf [] res.1 = true ∧
      (∀ u, u < k → u ∈ reach →
        res.2.getD u 0 < res.1.length ∧
        (let stMap := res.1.map FullCacheNode.state; stMap[res.2.getD u 0]?) =
          some ⟨robpSinksAt B.nodes u, robpQueriedAt B.nodes u⟩) := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨Nat.le_refl 0, rfl, rfl, fun _ h _ => by omega⟩
  | succ k ih =>
      intro hk
      obtain ⟨hLen, hMapLen, hvAcc, hSpec⟩ := ih (Nat.le_of_succ_le hk)
      dsimp only [robpToFullCacheReachAux]
      generalize robpToFullCacheReachAux B reach k = prevRes at hLen hMapLen hvAcc hSpec ⊢
      rcases prevRes with ⟨acc, idxMap⟩
      dsimp only at hLen hMapLen hvAcc hSpec ⊢
      by_cases hkr : k ∈ reach
      · simp only [hkr, ↓reduceIte]
        rcases hget : B.nodes[k]? with _ | nd
        · exfalso; have := List.getElem?_eq_none_iff.mp hget; omega
        · have hsubK : cnfSubsetBool (robpSinksAt B.nodes k) cnf = true :=
            cnfSubsetBool_iff.mpr fun c hc => mem_robpSinksAt_mem_cnf B.valid hk hc
          have hloc := robpNodesValid_at B.valid hget
          have hsEq := robpSinksAt_eq B.valid hget
          cases nd with
          | sink c =>
              have hresNil : residualClause (robpQueriedAt B.nodes k) c = [] := by
                rw [hloc.2]; exact List.filter_eq_nil_iff.mpr fun _ _ => by simp
              have hcMem : c ∈ robpSinksAt B.nodes k := by rw [hsEq]; exact List.mem_cons_self
              have hv1 : fullCacheNodesValid cnf []
                  (acc ++ [.emptyClause ⟨robpSinksAt B.nodes k, robpQueriedAt B.nodes k⟩ c]) = true := by
                rw [fullCacheNodesValid_append, hvAcc, Bool.true_and, List.nil_append]
                simp only [fullCacheNodesValid, fullCacheNodeValid, hsubK, decide_eq_true hcMem,
                  decide_eq_true hresNil, Bool.and_true]
              refine ⟨by rw [List.length_append, List.length_singleton]; omega,
                by rw [List.length_append, List.length_singleton, hMapLen], hv1, ?_⟩
              intro u hu hur
              by_cases huk : u < k
              · obtain ⟨hjLt, hjSt⟩ := hSpec u huk hur
                rw [getD_append_left_any _ _ u 0 (hMapLen ▸ huk)]
                refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_⟩
                rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact hjLt)]
                exact hjSt
              · have heq : u = k := by omega
                subst heq
                rw [← hMapLen, getD_append_self_any]
                refine ⟨by rw [List.length_append, List.length_singleton]; omega, ?_⟩
                rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]),
                  List.length_map, Nat.sub_self]; rfl
          | branch v iF iT =>
              obtain ⟨hiF, hiT, hninF, hninT, hqEq⟩ := hloc
              obtain ⟨hiFr, hiTr⟩ := hclosed k v iF iT hk hkr hget
              obtain ⟨hjFLt, hjFSt⟩ := hSpec iF hiF hiFr
              obtain ⟨hjTLt, hjTSt⟩ := hSpec iT hiT hiTr
              let stK : ActiveState n := ⟨robpSinksAt B.nodes k, robpQueriedAt B.nodes k⟩
              let stF := restrictActiveState stK v false
              let stT := restrictActiveState stK v true
              -- Prove `activeSubState ⟨robpSinksAt B.nodes iF, robpQueriedAt B.nodes iF⟩ stF = true`
              -- and symmetrically for `iT` using `searchROBP_path_falsifies_sink`!
              have hside : ∀ (b : Bool) (iC : Nat) (hiC : iC < k)
                  (hSubSinks : ∀ c ∈ robpSinksAt B.nodes iC, c ∈ robpSinksAt B.nodes k)
                  (hSubQ : ∀ w ∈ robpQueriedAt B.nodes iC, w ∈ robpQueriedAt B.nodes k)
                  (hNotV : v ∉ robpQueriedAt B.nodes iC)
                  (hStep : ∀ s tr, ROBPPath B.nodes iC s tr →
                    ROBPPath B.nodes k s ((v, b) :: tr)),
                  activeSubState ⟨robpSinksAt B.nodes iC, robpQueriedAt B.nodes iC⟩
                    (restrictActiveState stK v b) = true := by
                intro b iC hiC hSubSinks hSubQ hNotV hStep
                simp only [activeSubState, Bool.and_eq_true, cnfSubsetBool_iff, List.all_eq_true,
                  decide_eq_true_eq]
                obtain ⟨trRoot, hpRoot⟩ := hsound k hkr
                refine ⟨⟨fun c hc => ?_, fun w hw => ?_⟩, fun c hc l hl => ?_⟩
                · refine List.mem_filter.mpr ⟨hSubSinks c hc, decide_eq_true fun hvb => ?_⟩
                  obtain ⟨s, trS, _, hgs, hpS⟩ :=
                    mem_robpSinksAt_imp_path B.valid iC (Nat.lt_trans hiC hk) c hc
                  have hpFull := robpPath_trans hpRoot (hStep s trS hpS)
                  have hfal := searchROBP_path_falsifies_sink B hpFull hgs hvb
                  have hnd := robpPath_trace_nodup B.valid hpFull
                  have hmem1 : (v, b) ∈ trRoot ++ (v, b) :: trS :=
                    List.mem_append_right _ List.mem_cons_self
                  have hmem2 : (v, !b) ∈ trRoot ++ (v, b) :: trS := hfal
                  -- Two entries with the same variable `v` and opposite signs contradict `Nodup`!
                  have heqB : b = !b := by
                    have h1 := assignOfTrace_mem hnd (fun _ => false) hmem1
                    have h2 := assignOfTrace_mem hnd (fun _ => false) hmem2
                    rw [h1] at h2; exact h2
                  cases b <;> cases heqB
                · exact List.mem_filter.mpr ⟨hSubQ w hw,
                    decide_eq_true fun heq => hNotV (heq ▸ hw)⟩
                · obtain ⟨hlC, hlV⟩ := List.mem_filter.mp hl
                  obtain ⟨hlVK, hlNeV⟩ := List.mem_filter.mp (of_decide_eq_true hlV)
                  obtain ⟨s, trS, _, hgs, hpS⟩ :=
                    mem_robpSinksAt_imp_path B.valid iC (Nat.lt_trans hiC hk) c hc
                  have hpFull := robpPath_trans hpRoot (hStep s trS hpS)
                  have hfal := searchROBP_path_falsifies_sink B hpFull hgs hlC
                  rcases List.mem_append.mp hfal with hInRoot | hInTail
                  · exfalso
                    exact robpPath_disjoint_queried B.valid hpRoot (l.var, !l.sign) hInRoot hlVK
                  · rcases List.mem_cons.mp hInTail with hEqV | hInS
                    · exfalso
                      exact (of_decide_eq_true hlNeV) (congrArg Prod.fst hEqV)
                    · exact robpPath_var_in_queried B.valid hpS (l.var, !l.sign) hInS
              have hsubF := hside false iF hiF
                (fun c hc => by rw [hsEq]; exact List.mem_append_left _ hc)
                (fun w hw => by rw [hqEq]; exact List.mem_cons_of_mem _ (List.mem_append_left _ hw))
                hninF (fun s tr hp => .stepFalse hget hp)
              have hsubT := hside true iT hiT
                (fun c hc => by rw [hsEq]; exact List.mem_append_right _ hc)
                (fun w hw => by rw [hqEq]; exact List.mem_cons_of_mem _ (List.mem_append_right _ hw))
                hninT (fun s tr hp => .stepTrue hget hp)
              have hsubFC : cnfSubsetBool stF.clauses cnf = true :=
                cnfSubsetBool_iff.mpr fun c hc =>
                  cnfSubsetBool_iff.mp hsubK c (List.mem_filter.mp hc).1
              have hsubTC : cnfSubsetBool stT.clauses cnf = true :=
                cnfSubsetBool_iff.mpr fun c hc =>
                  cnfSubsetBool_iff.mp hsubK c (List.mem_filter.mp hc).1
              have hvMemK : v ∈ stK.vars := by dsimp only [stK]; rw [hqEq]; exact List.mem_cons_self
              let extra : List (FullCacheNode n) :=
                [.subsume stF (idxMap.getD iF 0), .subsume stT (idxMap.getD iT 0),
                 .branch stK v acc.length (acc.length + 1)]
              have hv1 : fullCacheNodesValid cnf [] (acc ++ extra) = true := by
                rw [fullCacheNodesValid_append, hvAcc, Bool.true_and, List.nil_append]
                simp only [extra, fullCacheNodesValid, fullCacheNodeValid, Bool.and_true,
                  Bool.and_eq_true, hsubFC, hsubTC, hsubK, decide_eq_true hvMemK, true_and]
                let m0 := acc.map FullCacheNode.state
                let m1 := m0 ++ [stF]
                let m2 := m1 ++ [stT]
                have hjT2 : m1[idxMap.getD iT 0]? =
                    some ⟨robpSinksAt B.nodes iT, robpQueriedAt B.nodes iT⟩ := by
                  dsimp only [m1, m0]
                  rw [List.getElem?_append_left (by rw [List.length_map]; exact hjTLt)]
                  exact hjTSt
                have hm1Len : m1.length = acc.length + 1 := by
                  dsimp only [m1, m0]
                  rw [List.length_append, List.length_map, List.length_singleton]
                have hgetF2 : m2[acc.length]? = some stF := by
                  dsimp only [m2]
                  rw [List.getElem?_append_left (by omega : acc.length < m1.length)]
                  dsimp only [m1, m0]
                  rw [List.getElem?_append_right (by rw [List.length_map]),
                    List.length_map, Nat.sub_self]; rfl
                have hgetT2 : m2[acc.length + 1]? = some stT := by
                  dsimp only [m2]
                  rw [List.getElem?_append_right (by omega : m1.length ≤ acc.length + 1),
                    hm1Len, Nat.sub_self]; rfl
                refine ⟨by rw [hjFSt]; exact hsubF, ?_, hsubK, ?_⟩
                · dsimp only [FullCacheNode.state]
                  change (match m1[idxMap.getD iT 0]? with
                    | some sub => activeSubState sub stT
                    | none => false) = true
                  rw [hjT2]; exact hsubT
                · dsimp only [FullCacheNode.state]
                  change (match m2[acc.length]?, m2[acc.length + 1]? with
                    | some stF, some stT =>
                      decide (stF = restrictActiveState stK v false) &&
                      decide (stT = restrictActiveState stK v true)
                    | _, _ => false) = true
                  rw [hgetF2, hgetT2]
                  simp only [stF, stT, decide_true, Bool.and_self]
              refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
                by rw [List.length_append, List.length_singleton, hMapLen], hv1, ?_⟩
              intro u hu hur
              by_cases huk : u < k
              · obtain ⟨hjLt, hjSt⟩ := hSpec u huk hur
                rw [getD_append_left_any _ _ u 0 (hMapLen ▸ huk)]
                refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
                  ?_⟩
                rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; exact hjLt)]
                exact hjSt
              · have heq : u = k := by omega
                subst heq
                rw [← hMapLen, getD_append_self_any]
                refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; omega,
                  ?_⟩
                rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
                  List.length_map]
                have hsub2 : acc.length + 2 - acc.length = 2 := by omega
                rw [hsub2]; rfl
      · simp only [hkr, ↓reduceIte]
        refine ⟨by omega, by rw [List.length_append, List.length_singleton, hMapLen], hvAcc, ?_⟩
        intro u hu hur
        have huk : u < k := by
          by_cases heq : u = k
          · subst heq; exact False.elim (hkr hur)
          · omega
        rw [getD_append_left_any _ _ u 0 (hMapLen ▸ huk)]
        exact hSpec u huk hur

/-- **Reverse BIPS Compilation (`FBDDRefutation → FullCacheProof`, size `≤ 3 * B.size + 1`):**
every read-once branching program refutation `B : FBDDRefutation cnf` compiles linearly into a
subsumption-aware formula-caching refutation `FullCacheProof cnf`. -/
def fbddToFullCache {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) : FullCacheProof cnf :=
  let S := B.toSearchROBP
  let root := S.nodes.length - 1
  let reach := reachListAux S.nodes S.nodes.length [root]
  have hpos : 0 < S.nodes.length := S.one_le_size
  have hclosed : ∀ u v iF iT, u < S.nodes.length → u ∈ reach →
      S.nodes[u]? = some (.branch v iF iT) → iF ∈ reach ∧ iT ∈ reach :=
    fun u v iF iT hu hur hg =>
      reachListAux_branch_children S.valid S.nodes.length [root] u v iF iT hu hur hg
  have hsound : ∀ u ∈ reach, ROBPReachable S.nodes root u :=
    reachListAux_sound_path S.valid root S.nodes.length [root] fun x hx => by
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨[], .refl root⟩
  have hrootIn : root ∈ reach :=
    reachListAux_mono S.nodes S.nodes.length [root] root List.mem_cons_self
  have hsp := robpToFullCacheReachAux_spec S reach hclosed hsound S.nodes.length (Nat.le_refl _)
  let res := robpToFullCacheReachAux S reach S.nodes.length
  let jRoot := res.2.getD root 0
  have hrootSpec := hsp.2.2.2 root (by omega) hrootIn
  -- Root subsumption check: every literal of every sink reachable from root is queried in `B`.
  have hrootSub : activeSubState ⟨robpSinksAt S.nodes root, robpQueriedAt S.nodes root⟩
      (initActiveState cnf) = true := by
    simp only [activeSubState, initActiveState, Bool.and_eq_true, cnfSubsetBool_iff,
      List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨fun c hc => mem_robpSinksAt_mem_cnf S.valid (by omega) hc,
      fun v _ => decide_eq_true (List.mem_finRange v)⟩, fun c hc l hl => ?_⟩
    have hlC : l ∈ c := (List.mem_filter.mp hl).1
    obtain ⟨s, trS, _, hgs, hpS⟩ := mem_robpSinksAt_imp_path S.valid root (by omega) c hc
    have hfal := searchROBP_path_falsifies_sink S hpS hgs hlC
    exact robpPath_var_in_queried S.valid hpS (l.var, !l.sign) hfal
  { nodes := res.1 ++ [.subsume (initActiveState cnf) jRoot]
    valid := by
      rw [fullCacheNodesValid_append, hsp.2.2.1, Bool.true_and, List.nil_append]
      simp only [fullCacheNodesValid, fullCacheNodeValid, Bool.and_true, Bool.and_eq_true,
        cnfSubsetBool_iff]
      refine ⟨fun _ hc => hc, ?_⟩
      rw [hrootSpec.2]
      exact hrootSub
    nonempty := List.append_ne_nil_of_right_ne_nil res.1 (List.cons_ne_nil _ _)
    root_state := by rw [List.getLast_append_singleton]; rfl }

/-- Exact linear size bound `(fbddToFullCache B).size ≤ 3 * B.size + 1`. -/
theorem fbddToFullCache_size_le {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf) :
    (fbddToFullCache B).size ≤ 3 * B.size + 1 := by
  dsimp only [fbddToFullCache, FullCacheProof.size, FBDDRefutation.size, SearchROBP.size]
  let S := B.toSearchROBP
  let root := S.nodes.length - 1
  let reach := reachListAux S.nodes S.nodes.length [root]
  have hclosed : ∀ u v iF iT, u < S.nodes.length → u ∈ reach →
      S.nodes[u]? = some (.branch v iF iT) → iF ∈ reach ∧ iT ∈ reach :=
    fun u v iF iT hu hur hg =>
      reachListAux_branch_children S.valid S.nodes.length [root] u v iF iT hu hur hg
  have hsound : ∀ u ∈ reach, ROBPReachable S.nodes root u :=
    reachListAux_sound_path S.valid root S.nodes.length [root] fun x hx => by
      rcases List.mem_singleton.mp hx with rfl
      exact ⟨[], .refl root⟩
  have hsp := robpToFullCacheReachAux_spec S reach hclosed hsound S.nodes.length (Nat.le_refl _)
  rw [List.length_append, List.length_singleton]
  have h1 : (robpToFullCacheReachAux S reach S.nodes.length).1.length ≤ 3 * S.nodes.length := hsp.1
  dsimp only [S, reach, root] at h1
  omega

/-- **`FBDD ≤_p FullCache`:** Subsumption-Aware Formula Caching linearly `p`-simulates `FBDD`
(`≤ 3 * S + 1`). -/
theorem fullCache_p_simulates_fbdd :
    PSimulates fullCacheSystem fbddSystem :=
  ⟨4, 1, fun B => ⟨fbddToFullCache B, by
    have h := fbddToFullCache_size_le B
    dsimp only [fullCacheSystem, fbddSystem]
    simp only [Nat.pow_one]; omega⟩⟩

/-- **BIPS Equivalence (`regularRes_le_fbdd_and_fc`):**
Unites the exact linear equivalences and embeddings between `RegularRes`, `FBDDRefutation`,
`FullCacheProof` (subsumption-aware formula caching), `ActiveCompCacheProof`, and
`ActiveCacheProof`:
1. Every `RegularResProof cnf` compiles to an `FBDDRefutation cnf` of size `≤ π.size` and a
   `FullCacheProof cnf` of size `≤ 3 * π.size + 1`;
2. Every `FBDDRefutation cnf` compiles to a `RegularResProof cnf` of exact size `= B.size` and
   a `FullCacheProof cnf` of size `≤ 3 * B.size + 1`;
3. Every `FullCacheProof cnf` (and hence every `ActiveCompCacheProof cnf` and `ActiveCacheProof cnf`)
   compiles to an `FBDDRefutation cnf` and a `RegularResProof cnf` of size `≤ 2 * P.size`;
4. Consequently `RegularRes ≡_p FBDDRefutation ≡_p FullCacheProof`. -/
theorem regularRes_le_fbdd_and_fc :
    (∀ {n : Nat} {cnf : CNF n} (π : RegularResProof cnf),
      ∃ (B : FBDDRefutation cnf) (P : FullCacheProof cnf),
        B.size ≤ π.size ∧ P.size ≤ 3 * π.size + 1) ∧
    (∀ {n : Nat} {cnf : CNF n} (B : FBDDRefutation cnf),
      ∃ (π : RegularResProof cnf) (P : FullCacheProof cnf),
        π.size = B.size ∧ P.size ≤ 3 * B.size + 1) ∧
    (∀ {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf),
      ∃ (B : FBDDRefutation cnf) (π : RegularResProof cnf),
        B.size ≤ 2 * P.size ∧ π.size ≤ 2 * P.size) ∧
    (PSimulates fbddSystem regularResSystem ∧ PSimulates regularResSystem fbddSystem) ∧
    (PSimulates fullCacheSystem fbddSystem ∧ PSimulates fbddSystem fullCacheSystem) ∧
    (PSimulates fullCacheSystem regularResSystem ∧ PSimulates regularResSystem fullCacheSystem) := by
  refine ⟨?_, ?_, ?_, fbdd_p_equiv_regularRes,
    ⟨fullCache_p_simulates_fbdd, fbdd_p_simulates_fullCache⟩,
    ⟨PSimulates.trans fullCache_p_simulates_fbdd fbdd_p_equiv_regularRes.1,
     PSimulates.trans fbdd_p_equiv_regularRes.2 fbdd_p_simulates_fullCache⟩⟩
  · intro n cnf π
    obtain ⟨B, hB⟩ := (fbdd_regularRes_exact_equiv cnf).1 π
    refine ⟨B, fbddToFullCache B, hB, ?_⟩
    have h1 := fbddToFullCache_size_le B; omega
  · intro n cnf B
    exact ⟨fbddToRegularRes B, fbddToFullCache B,
      fbddToRegularRes_size_eq B, fbddToFullCache_size_le B⟩
  · intro n cnf P
    let B := fullCacheToFBDD P
    let π := fbddToRegularRes B
    have h1 : B.size ≤ 2 * P.size := fullCacheToFBDD_size_le P
    have h2 : π.size = B.size := fbddToRegularRes_size_eq B
    exact ⟨B, π, h1, h2 ▸ h1⟩

/-- **Canonical Memoized-DPLL & Caching Simulation Spine:**
bundles choice-free soundness, completeness, and every linear simulation across the syntactic
and provenance-tracked caching hierarchies alongside `TreeRes`, `DPLL_no_cache`, `OrderedRes`,
`FBDDRefutation`, and `RegularRes`. -/
theorem canonical_caching_simulation_spine :
    (PSimulates treeResSystem dpllNoCacheSystem ∧ PSimulates dpllNoCacheSystem treeResSystem) ∧
    PSimulates formulaCacheSystem dpllNoCacheSystem ∧
    PSimulates compCacheSystem formulaCacheSystem ∧
    PSimulates activeCacheSystem dpllNoCacheSystem ∧
    PSimulates activeCompCacheSystem activeCacheSystem ∧
    PSimulates fullCacheSystem activeCompCacheSystem ∧
    (PSimulates fullCacheSystem fbddSystem ∧ PSimulates fbddSystem fullCacheSystem) ∧
    (PSimulates fbddSystem regularResSystem ∧ PSimulates regularResSystem fbddSystem) ∧
    PSimulates fbddSystem orderedResSystem ∧
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable ↔ Nonempty (FormulaCacheProof cnf)) ∧
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable ↔ Nonempty (CompCacheProof cnf)) ∧
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable ↔ Nonempty (FBDDRefutation cnf)) :=
  ⟨treeRes_p_equiv_dpllNoCache,
   formulaCache_p_simulates_dpllNoCache,
   compCache_p_simulates_formulaCache,
   activeCache_p_simulates_dpllNoCache,
   activeCompCache_p_simulates_activeCache,
   fullCache_p_simulates_activeCompCache,
   ⟨fullCache_p_simulates_fbdd, fbdd_p_simulates_fullCache⟩,
   fbdd_p_equiv_regularRes,
   fbdd_p_simulates_orderedRes,
   fun {_ _} => ⟨fun h => ⟨formulaCache_complete h⟩, fun ⟨P⟩ => formulaCache_sound P⟩,
   fun {_ _} => ⟨fun h => ⟨compCache_complete h⟩, fun ⟨P⟩ => compCache_sound P⟩,
   fun {_ _} => ⟨fun h => ⟨fullCacheToFBDD (dpllToActiveCache (dpll_complete h)).toFullCacheProof⟩,
     fun ⟨B⟩ => fbddRefutation_sound B⟩⟩

end PNP.FormulaCachingAndFBDDCore
