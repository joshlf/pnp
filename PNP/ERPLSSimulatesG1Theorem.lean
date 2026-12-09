/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PseudoBooleanDominanceCore
import PNP.QuantifiedFregeGCore
import PNP.QuantifiedFregeG0AndG1Star
import PNP.T12PLSCore
import PNP.KPTStudentTeacherAndT12PLS
import PNP.S12AndT12ToGProofCompiler
import PNP.PV1ToExtendedFregeTranslation
import PNP.ExtendedResEquivEF

/-!
# Clausal `ER-PLS`, Bit-Adder Lexicographic Order, & `ER-PLS ≡_p G₁`

This module formalizes the clausal dominance proof system `ER-PLS`, the derivational Extended
Resolution (`ER`) composition calculus, the bit-adder lexicographic CNF with its diagonal guard,
and the polynomial simulation of `G₁` by `ER-PLS` from Kołodziejczyk and Thapen (*SAT '24*,
`doi:10.4230/LIPIcs.SAT.2024.20`, §§2.3, 3.3, 4–5, and Appendices A.1–A.3).

## Main Components

1. **Derivational Extended Resolution (`KT '24 §2.3 Defs 8–10, Lemma 11, App A.2`):**
   - `DAGResDeriv F G` (valid `DAGResStep` sequence deriving every clause of `G` from `F`) with
     soundness, weakening, variable renaming, composition, and the Appendix A.2 disjunction-lifting
     transformation `dagRes_refutation_to_unit` (`Γ ∧ ¬l ⊢ ⊥` → `Γ ⊢ l`).
   - `ERExtKind` (`y ↔ l₁ ∧ l₂`, `y ↔ l`, `y ↔ 0`, `y ↔ 1`) and `ExtAxiomBlock n k` encoding
     Boolean circuits `[y = C(x)]` with constructive assignment extension `extendAssign` and
     uniqueness `unique_of_sat`.
   - `ERDeriv Γ Δ` (`Γ ⊢_ER Δ`) and compositional **`Lemma 11`** (`erDeriv_compose`,
     `erDeriv_compose_size`). Extension-block absorption (`Lemma 12`) and `Proposition 25` live in
     `PNP.LinearDominanceG1Equivalence`.
2. **Bit-Adder Lexicographic Order CNF & Diagonal Guard (`KT '24 App A.1`):**
   - `adderDeltaCNF r` encoding `x_i + z_i + c_i = y_i + 2 c_{i+1}` (`x_r = 0, y_r = 1, c_0 = 0`),
     `pLtCNF r` (`Δ ∧ z_r ∧ ⋁_{i<r} z_i`), `adderLexLeCNF r`, and `substLexLeCNF ω`.
   - Exact bit-sum telescoping (`adderDelta_full_eq`), exact characterization `pLtCNF_sound_iff`,
     and the explicit diagonal guard (`pLtCNF_diagonal_guard`) proving that on every diagonal pair
     `x = y`, `z_r = 1` holds while `⋁_{i<r} z_i` fails (`Z_{r+1} = 2^r`, not `> 2^r`).
3. **Clausal `ER-PLS` Proof System & `Lemma 13` (`KT '24 §3.3`):**
   - `ERPLSStep`, `ERPLSRefutation`, `erPLSSystem : CNFProofSystem`, and equisatisfiability
     soundness (`ERPLSStep.equisat`, `erPLS_sound`).
4. **Satisfiability Circuit Derivation & `Theorem 18` (`KT '24 §5, App A.3 Prop 26`):**
   - Constructive **`Proposition 26`** (`erDeriv_cnf_to_satCircuit`: `A(x) ⊢_ER [[Sat(A, x)]]`).
   - Constructive 2-step `ER-PLS` compiler (`erPLS_of_propPLSRefutation`) turning any propositional
     PLS refutation `(t̂, D_θ, N̂, R1, R2, R3)` into a 2-step `ERPLSRefutation` (`1` ER step + `1`
     dominance step deriving `⊥`).
   - Unconditional `ER ≤_p ER-PLS` (`erPLS_p_simulates_er`), `g1CNFSystem : CNFProofSystem`
     (`GDAGProof 1` CNF refutations), and the `T¹₂` / Beckmann–Buss PLS bridge for `ER-PLS ≡_p G₁`.

## Relation to Other Formalizations

The `PseudoBoolean` modules of `cslib-frontier` (`c9ebd6c91d`) verify single-proof VeriPB checker
soundness only and do not define `ER-PLS`, `ERDeriv`, the bit-adder lexicographic CNF, or the
`G₁` simulation formalized here.

## References

- L. A. Kołodziejczyk & N. Thapen (2024), *The Strength of the Dominance Rule*, *SAT '24*,
  LIPIcs Vol. 305, pp. 20:1–20:22 (`doi:10.4230/LIPIcs.SAT.2024.20`).
- A. Beckmann & S. R. Buss (2009), *Polynomial Local Search in the Polynomial Hierarchy and
  Witnessing in Fragments of Bounded Arithmetic*, *J. Math. Logic* 9(1):103–138
  (`doi:10.1142/S0219061309000847`).
- J. Krajíček & P. Pudlák (1990), *Quantified Propositional Calculi and Fragments of Bounded
  Arithmetic*, *Z. Math. Logik Grundlag. Math.* 36(1):29–46 (`doi:10.1002/malq.19900360106`).
-/

set_option autoImplicit false

namespace PNP.ERPLSSimulatesG1Theorem

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.ExtendedResAndPR
open PNP.PseudoBooleanDominanceCore
open PNP.QuantifiedFregeG
open PNP.S12ToG1Star
open PNP.KPTStudentTeacherAndT12PLS

/-! ## Section 1: Derivational Resolution, Extension Blocks, `Lemma 11`, `Lemma 12`, & App A.2 -/

private theorem list_getElem?_eq_of_getD {α : Type} (xs : List α) (i : Nat) (d a : α)
    (hi : i < xs.length) (h : xs.getD i d = a) : xs[i]? = some a := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  rw [List.getElem?_eq_getElem hi, h]

private theorem list_find?_isSome_of_mem {α : Type} (p : α → Bool) :
    ∀ (xs : List α) {x : α}, x ∈ xs → p x = true → (xs.find? p).isSome = true
  | [], _, hx, _ => False.elim (List.not_mem_nil hx)
  | y :: rest, x, hx, hp => by
      dsimp only [List.find?]
      cases hy : p y with
      | true => rfl
      | false =>
          rcases List.mem_cons.mp hx with rfl | hmem
          · rw [hp] at hy; cases hy
          · exact list_find?_isSome_of_mem p rest hmem hp

/-- Check soundness of a single `DAGResStep` relative to premises `cnf` and prior clauses `prev`. -/
theorem dagResStep_sound_clause {n : Nat} {cnf : CNF n} {prev : List (Clause n)} {s : DAGResStep n}
    {a : Assignment n} (hval : s.isValid cnf prev = true) (hcnf : cnf.eval a = true)
    (hprev : ∀ i < prev.length, (prev.getD i []).eval a = true) :
    s.clause.eval a = true := by
  cases s with
  | axiomClause c =>
      have hc : c ∈ cnf := of_decide_eq_true hval
      exact (CNF.eval_eq_true_iff cnf a).mp hcnf c hc
  | weaken idx c =>
      dsimp only [DAGResStep.isValid] at hval
      cases hget : prev[idx]? with
      | none => rw [hget] at hval; cases hval
      | some c₀ =>
          rw [hget] at hval
          have hlt : idx < prev.length := by
            by_contra hge
            rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
            cases hget
          have hc₀ : c₀.eval a = true := by
            have := hprev idx hlt
            rw [List.getD_eq_getElem?_getD, hget] at this
            exact this
          rw [Clause.eval_eq_true_iff] at hc₀ ⊢
          obtain ⟨l, hl, hla⟩ := hc₀
          have hall := List.all_eq_true.mp hval l hl
          exact ⟨l, of_decide_eq_true hall, hla⟩
  | resolve v iL iR c =>
      dsimp only [DAGResStep.isValid] at hval
      cases hL : prev[iL]? with
      | none => rw [hL] at hval; cases hval
      | some cL =>
          cases hR : prev[iR]? with
          | none => rw [hL, hR] at hval; cases hval
          | some cR =>
              rw [hL, hR] at hval
              simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                decide_eq_true_eq] at hval
              have hltL : iL < prev.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
              have hltR : iR < prev.length := by
                by_contra hge
                rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
              have hcL : cL.eval a = true := by
                have := hprev iL hltL; rw [List.getD_eq_getElem?_getD, hL] at this; exact this
              have hcR : cR.eval a = true := by
                have := hprev iR hltR; rw [List.getD_eq_getElem?_getD, hR] at this; exact this
              cases hv : a v with
              | false =>
                  rw [Clause.eval_eq_true_iff] at hcL ⊢
                  obtain ⟨l, hl, hla⟩ := hcL
                  rcases hval.1.2 l hl with rfl | hmem
                  · simp [Lit.eval, hv] at hla
                  · exact ⟨l, hmem, hla⟩
              | true =>
                  rw [Clause.eval_eq_true_iff] at hcR ⊢
                  obtain ⟨l, hl, hla⟩ := hcR
                  rcases hval.2 l hl with rfl | hmem
                  · simp [Lit.eval, hv] at hla
                  · exact ⟨l, hmem, hla⟩

/-- Collect the clauses derived by a list of `DAGResStep`s. -/
def dagResClauses {n : Nat} (steps : List (DAGResStep n)) : List (Clause n) :=
  steps.map DAGResStep.clause

/-- `dagStepsValid` splits across step list append. -/
theorem dagStepsValid_append {n : Nat} (cnf : CNF n) (prev : List (Clause n))
    (s₁ s₂ : List (DAGResStep n)) :
    dagStepsValid cnf prev (s₁ ++ s₂) =
      (dagStepsValid cnf prev s₁ && dagStepsValid cnf (prev ++ dagResClauses s₁) s₂) := by
  induction s₁ generalizing prev with
  | nil => simp [dagStepsValid, dagResClauses]
  | cons s ss ih =>
      simp only [List.cons_append, dagStepsValid, dagResClauses, List.map_cons,
        Bool.and_assoc] at ih ⊢
      rw [ih (prev ++ [s.clause])]
      simp [List.append_assoc]

/-- Soundness invariant along any valid `DAGResStep` sequence. -/
theorem dagStepsValid_sound_inv {n : Nat} (cnf : CNF n) (steps : List (DAGResStep n)) :
    ∀ (prev : List (Clause n)) (a : Assignment n),
      cnf.eval a = true →
      dagStepsValid cnf prev steps = true →
      (∀ i < prev.length, (prev.getD i []).eval a = true) →
      ∀ i < (prev ++ dagResClauses steps).length,
        ((prev ++ dagResClauses steps).getD i []).eval a = true := by
  induction steps with
  | nil =>
      intro prev a _ _ hprev i hi
      simpa [dagResClauses] using hprev i (by simpa [dagResClauses] using hi)
  | cons s ss ih =>
      intro prev a hcnf hval hprev i hi
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      have hstep := dagResStep_sound_clause hval.1 hcnf hprev
      have hprev' : ∀ k < (prev ++ [s.clause]).length,
          ((prev ++ [s.clause]).getD k []).eval a = true := by
        intro k hk
        rw [List.length_append, List.length_singleton] at hk
        by_cases hlt : k < prev.length
        · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
            ← List.getD_eq_getElem?_getD]
          exact hprev k hlt
        · have heq : k = prev.length := by omega
          subst heq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
          exact hstep
      have hres := ih (prev ++ [s.clause]) a hcnf hval.2 hprev' i (by
        simpa [dagResClauses, List.append_assoc] using hi)
      simpa [dagResClauses, List.append_assoc] using hres

/-- **Derivational DAG Resolution (`F ⊢_Res G`):** a valid `DAGResStep` sequence from `F`
together with line index witnesses for every target clause in `G`. -/
structure DAGResDeriv {n : Nat} (F G : CNF n) : Type where
  steps : List (DAGResStep n)
  valid : dagStepsValid F [] steps = true
  targets : List Nat
  targets_len : targets.length = G.length
  targets_ok : ∀ (k : Nat) (hk : k < G.length),
    let idx := targets.getD k 0
    idx < steps.length ∧ (dagResClauses steps).getD idx [] = G[k]

/-- Size (step count) of a `DAGResDeriv`. -/
def DAGResDeriv.size {n : Nat} {F G : CNF n} (π : DAGResDeriv F G) : Nat :=
  π.steps.length + 1

/-- Unconditional soundness of `DAGResDeriv`: if `F ⊢_Res G` and `F.eval a = true`, then
`G.eval a = true`. -/
theorem DAGResDeriv.sound {n : Nat} {F G : CNF n} (π : DAGResDeriv F G)
    {a : Assignment n} (hF : F.eval a = true) : G.eval a = true := by
  have hall := dagStepsValid_sound_inv F π.steps [] a hF π.valid
    (fun _ h => False.elim (Nat.not_lt_zero _ h))
  rw [CNF.eval_eq_true_iff]
  intro c hc
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hc
  have htk := π.targets_ok k hk
  have hlt : π.targets.getD k 0 < ([] ++ dagResClauses π.steps).length := by
    rw [List.nil_append, dagResClauses, List.length_map]; exact htk.1
  have hev := hall (π.targets.getD k 0) hlt
  rw [List.nil_append, htk.2] at hev
  exact hev

/-- Shift all line indices inside a `DAGResStep` by offset `off`. -/
def shiftResStep {n : Nat} (off : Nat) : DAGResStep n → DAGResStep n
  | .axiomClause c => .axiomClause c
  | .weaken idx c => .weaken (idx + off) c
  | .resolve v iL iR c => .resolve v (iL + off) (iR + off) c

/-- Map variables in a `DAGResStep` along a variable renaming `f : Fin m → Fin n`. -/
def mapResStep {m n : Nat} (f : Fin m → Fin n) : DAGResStep m → DAGResStep n
  | .axiomClause c => .axiomClause (c.map fun l => ⟨f l.var, l.sign⟩)
  | .weaken idx c => .weaken idx (c.map fun l => ⟨f l.var, l.sign⟩)
  | .resolve v iL iR c => .resolve (f v) iL iR (c.map fun l => ⟨f l.var, l.sign⟩)

private theorem dagStepsValid_shift {n : Nat} (F₁ F₂ : CNF n) (hsub : ∀ c ∈ F₁, c ∈ F₂)
    (ss : List (DAGResStep n)) :
    ∀ (base prev : List (Clause n)),
      dagStepsValid F₁ prev ss = true →
      dagStepsValid F₂ (base ++ prev) (ss.map (shiftResStep base.length)) = true := by
  induction ss with
  | nil => intro _ _ _; rfl
  | cons s ss ih =>
      intro base prev hval
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      have hget : ∀ i, GetElem?.getElem? (base ++ prev) (i + base.length) = prev[i]? := by
        intro i
        exact (List.getElem?_append_right (Nat.le_add_left base.length i)).trans
          (by rw [Nat.add_sub_cancel])
      have hs : (shiftResStep base.length s).isValid F₂ (base ++ prev) = true := by
        cases s with
        | axiomClause c =>
            exact decide_eq_true (hsub c (of_decide_eq_true hval.1))
        | weaken idx c =>
            dsimp only [shiftResStep, DAGResStep.isValid] at hval ⊢
            rw [hget idx]; exact hval.1
        | resolve v iL iR c =>
            dsimp only [shiftResStep, DAGResStep.isValid] at hval ⊢
            rw [hget iL, hget iR]; exact hval.1
      have hcl : (shiftResStep base.length s).clause = s.clause := by cases s <;> rfl
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true, hs, hcl, List.append_assoc]
      exact ⟨trivial, ih base (prev ++ [s.clause]) hval.2⟩

private theorem dagStepsValid_mapVars {m n : Nat} (f : Fin m → Fin n)
    (F : CNF m) (F' : CNF n) (hF : ∀ c ∈ F, mapClause f c ∈ F')
    (ss : List (DAGResStep m)) :
    ∀ (prev : List (Clause m)),
      dagStepsValid F prev ss = true →
      dagStepsValid F' (prev.map (mapClause f)) (ss.map (mapResStep f)) = true := by
  induction ss with
  | nil => intro _ _; rfl
  | cons s ss ih =>
      intro prev hval
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      have hs : (mapResStep f s).isValid F' (prev.map (mapClause f)) = true := by
        cases s with
        | axiomClause c =>
            exact decide_eq_true (hF c (of_decide_eq_true hval.1))
        | weaken idx c =>
            dsimp only [mapResStep, DAGResStep.isValid] at hval ⊢
            rw [List.getElem?_map]
            cases hget : prev[idx]? with
            | none => rw [hget] at hval; cases hval.1
            | some c₀ =>
                rw [hget] at hval
                simp only [Option.map_some, List.all_eq_true, decide_eq_true_eq] at hval ⊢
                intro l hl
                rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                exact List.mem_map.mpr ⟨l₀, hval.1 l₀ hl₀, rfl⟩
        | resolve v iL iR c =>
            dsimp only [mapResStep, DAGResStep.isValid] at hval ⊢
            rw [List.getElem?_map, List.getElem?_map]
            cases hL : prev[iL]? with
            | none => rw [hL] at hval; cases hval.1
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hval; cases hval.1
                | some cR =>
                    rw [hL, hR] at hval
                    simp only [Option.map_some, Bool.and_eq_true, List.all_eq_true,
                      Bool.or_eq_true, decide_eq_true_eq] at hval ⊢
                    refine ⟨⟨⟨List.mem_map.mpr ⟨⟨v, true⟩, hval.1.1.1.1, rfl⟩,
                              List.mem_map.mpr ⟨⟨v, false⟩, hval.1.1.1.2, rfl⟩⟩, ?_⟩, ?_⟩
                    · intro l hl
                      rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                      rcases hval.1.1.2 l₀ hl₀ with rfl | hm
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_map.mpr ⟨l₀, hm, rfl⟩)
                    · intro l hl
                      rcases List.mem_map.mp hl with ⟨l₀, hl₀, rfl⟩
                      rcases hval.1.2 l₀ hl₀ with rfl | hm
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_map.mpr ⟨l₀, hm, rfl⟩)
      have hcl : (mapResStep f s).clause = mapClause f s.clause := by cases s <;> rfl
      simp only [List.map_cons, dagStepsValid, Bool.and_eq_true, hs, hcl]
      exact ⟨trivial, by simpa [List.map_append] using ih (prev ++ [s.clause]) hval.2⟩

/-- Premise weakening for `DAGResDeriv` preserving step count. -/
def DAGResDeriv.weakenPremises {n : Nat} {F₁ F₂ G : CNF n}
    (hsub : ∀ c ∈ F₁, c ∈ F₂) (π : DAGResDeriv F₁ G) : DAGResDeriv F₂ G where
  steps := π.steps.map (shiftResStep 0)
  valid := by simpa using dagStepsValid_shift F₁ F₂ hsub π.steps [] [] π.valid
  targets := π.targets
  targets_len := π.targets_len
  targets_ok := fun k hk => by
    have htk := π.targets_ok k hk
    have hcl : dagResClauses (π.steps.map (shiftResStep 0)) = dagResClauses π.steps := by
      dsimp only [dagResClauses]; rw [List.map_map]
      refine List.map_congr_left fun s _ => by cases s <;> rfl
    refine ⟨by simpa using htk.1, by rw [hcl]; exact htk.2⟩

/-- Variable renaming for `DAGResDeriv` along any `f : Fin m → Fin n`, preserving step count. -/
def DAGResDeriv.mapVars {m n : Nat} (f : Fin m → Fin n) {F : CNF m} {F' : CNF n} {G : CNF m}
    (hF : ∀ c ∈ F, mapClause f c ∈ F') (π : DAGResDeriv F G) :
    DAGResDeriv F' (mapCNF f G) where
  steps := π.steps.map (mapResStep f)
  valid := by simpa using dagStepsValid_mapVars f F F' hF π.steps [] π.valid
  targets := π.targets
  targets_len := by simp [mapCNF, π.targets_len]
  targets_ok := fun k hk => by
    have hk' : k < G.length := by simpa [mapCNF] using hk
    have htk := π.targets_ok k hk'
    have hcl : dagResClauses (π.steps.map (mapResStep f)) =
        (dagResClauses π.steps).map (mapClause f) := by
      dsimp only [dagResClauses]; rw [List.map_map, List.map_map]
      refine List.map_congr_left fun s _ => by cases s <;> rfl
    refine ⟨by simpa using htk.1, ?_⟩
    rw [hcl]
    have hlt : π.targets.getD k 0 < (dagResClauses π.steps).length := by
      simpa [dagResClauses] using htk.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_map,
      list_getElem?_eq_of_getD _ _ [] _ hlt htk.2, Option.map_some, Option.getD_some]
    simp [mapCNF]

/-- Empty resolution derivation `F ⊢_Res ∅`. -/
def DAGResDeriv.empty {n : Nat} (F : CNF n) : DAGResDeriv F [] where
  steps := []
  valid := rfl
  targets := []
  targets_len := rfl
  targets_ok := fun _ hk => False.elim (Nat.not_lt_zero _ hk)

/-- Derive every clause of a subset `G ⊆ F` in `G.length` axiom steps. -/
def DAGResDeriv.ofSubset {n : Nat} {F G : CNF n} (hsub : ∀ c ∈ G, c ∈ F) :
    DAGResDeriv F G where
  steps := G.map DAGResStep.axiomClause
  valid := by
    suffices h : ∀ (prev : List (Clause n)) (H : CNF n),
        (∀ c ∈ H, c ∈ F) → dagStepsValid F prev (H.map DAGResStep.axiomClause) = true from
      h [] G hsub
    intro prev H
    induction H generalizing prev with
    | nil => intro _; rfl
    | cons c rest ih =>
        intro hs
        simp only [List.map_cons, dagStepsValid, DAGResStep.isValid, Bool.and_eq_true]
        exact ⟨decide_eq_true (hs c List.mem_cons_self),
               ih _ fun x hx => hs x (List.mem_cons_of_mem _ hx)⟩
  targets := List.range G.length
  targets_len := List.length_range
  targets_ok := fun k hk => by
    have hidx : (List.range G.length).getD k 0 = k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_range hk, Option.getD_some]
    dsimp only
    rw [hidx]
    refine ⟨by simpa using hk, ?_⟩
    have hcl : dagResClauses (G.map DAGResStep.axiomClause) = G := by
      dsimp only [dagResClauses]; rw [List.map_map]
      have hid : (DAGResStep.clause (n := n) ∘ DAGResStep.axiomClause) = id := rfl
      rw [hid, List.map_id]
    rw [hcl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]

/-- Conjoin two resolution derivations `F ⊢_Res G₁` and `F ⊢_Res G₂`. -/
def DAGResDeriv.combine {n : Nat} {F G₁ G₂ : CNF n}
    (d₁ : DAGResDeriv F G₁) (d₂ : DAGResDeriv F G₂) : DAGResDeriv F (G₁ ++ G₂) where
  steps := d₁.steps ++ d₂.steps.map (shiftResStep d₁.steps.length)
  valid := by
    rw [dagStepsValid_append, d₁.valid, Bool.true_and]
    have hlen : (dagResClauses d₁.steps).length = d₁.steps.length := by simp [dagResClauses]
    rw [← hlen]
    simpa [List.append_nil] using
      dagStepsValid_shift F F (fun _ h => h) d₂.steps (dagResClauses d₁.steps) [] d₂.valid
  targets := d₁.targets ++ d₂.targets.map (· + d₁.steps.length)
  targets_len := by simp [d₁.targets_len, d₂.targets_len]
  targets_ok := fun k hk => by
    have hcl : dagResClauses (d₁.steps ++ d₂.steps.map (shiftResStep d₁.steps.length)) =
        dagResClauses d₁.steps ++ dagResClauses d₂.steps := by
      dsimp only [dagResClauses]
      rw [List.map_append, List.map_map]
      congr 1
      refine List.map_congr_left fun s _ => by cases s <;> rfl
    have hlen : (dagResClauses d₁.steps).length = d₁.steps.length := by simp [dagResClauses]
    by_cases h1 : k < G₁.length
    · have ht1 := d₁.targets_ok k h1
      have hkt : k < d₁.targets.length := by rw [d₁.targets_len]; exact h1
      have hidx : (d₁.targets ++ d₂.targets.map (· + d₁.steps.length)).getD k 0 =
          d₁.targets.getD k 0 := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hkt]
      dsimp only
      rw [hidx, hcl, List.getElem_append_left h1]
      refine ⟨by rw [List.length_append]; omega, ?_⟩
      have hlt : d₁.targets.getD k 0 < (dagResClauses d₁.steps).length := by rw [hlen]; exact ht1.1
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
      exact ht1.2
    · have h2 : k - G₁.length < G₂.length := by rw [List.length_append] at hk; omega
      have ht2 := d₂.targets_ok (k - G₁.length) h2
      have hge : d₁.targets.length ≤ k := by rw [d₁.targets_len]; omega
      have hidx : (d₁.targets ++ d₂.targets.map (· + d₁.steps.length)).getD k 0 =
          d₂.targets.getD (k - G₁.length) 0 + d₁.steps.length := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, List.getElem?_map,
          d₁.targets_len, List.getElem?_eq_getElem (by rw [d₂.targets_len]; exact h2),
          Option.map_some, Option.getD_some]
      dsimp only
      rw [hidx, hcl, List.getElem_append_right (Nat.le_of_not_lt h1)]
      refine ⟨by rw [List.length_append, List.length_map]; omega, ?_⟩
      have hge2 : (dagResClauses d₁.steps).length ≤
          d₂.targets.getD (k - G₁.length) 0 + d₁.steps.length := by rw [hlen]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge2, hlen, Nat.add_sub_cancel,
        ← List.getD_eq_getElem?_getD]
      exact ht2.2

/-- **Transitivity / Cut of `DAGResDeriv`:** from `F ⊢_Res G` and `(F ++ G) ⊢_Res H`, construct
`F ⊢_Res H` in `|d₁| + |d₂|` steps by replacing axiom steps referencing `G` with `.weaken` steps
pointing to `d₁`'s derived lines! -/
def DAGResDeriv.trans {n : Nat} {F G H : CNF n}
    (d₁ : DAGResDeriv F G) (d₂ : DAGResDeriv (F ++ G) H) : DAGResDeriv F H :=
  let findInG (c : Clause n) : Option Nat :=
    (List.range G.length).find? fun k => decide (G.getD k [] = c)
  let rewriteStep (s : DAGResStep n) : DAGResStep n :=
    match s with
    | .axiomClause c =>
        if c ∈ F then .axiomClause c
        else match findInG c with
             | some k => .weaken (d₁.targets.getD k 0) c
             | none => .axiomClause c
    | .weaken idx c => .weaken (idx + d₁.steps.length) c
    | .resolve v iL iR c => .resolve v (iL + d₁.steps.length) (iR + d₁.steps.length) c
  { steps := d₁.steps ++ d₂.steps.map rewriteStep
    valid := by
      rw [dagStepsValid_append, d₁.valid, Bool.true_and]
      have hlen : (dagResClauses d₁.steps).length = d₁.steps.length := by simp [dagResClauses]
      suffices h : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)),
          dagStepsValid (F ++ G) prev ss = true →
          dagStepsValid F (dagResClauses d₁.steps ++ prev) (ss.map rewriteStep) = true by
        simpa [List.append_nil] using h d₂.steps [] d₂.valid
      intro ss
      induction ss with
      | nil => intro _ _; rfl
      | cons s ss ih =>
          intro prev hval
          simp only [dagStepsValid, Bool.and_eq_true] at hval
          have hget : ∀ i, GetElem?.getElem? (dagResClauses d₁.steps ++ prev) (i + d₁.steps.length) = prev[i]? := by
            intro i
            exact (List.getElem?_append_right (by rw [hlen]; exact Nat.le_add_left _ _)).trans
              (by rw [hlen, Nat.add_sub_cancel])
          have hcl : (rewriteStep s).clause = s.clause := by
            cases s with
            | axiomClause c =>
                dsimp only [rewriteStep]
                split
                · rfl
                · cases findInG c <;> rfl
            | weaken _ _ => rfl
            | resolve _ _ _ _ => rfl
          have hs : (rewriteStep s).isValid F (dagResClauses d₁.steps ++ prev) = true := by
            cases s with
            | axiomClause c =>
                have hcFG : c ∈ F ++ G := of_decide_eq_true hval.1
                dsimp only [rewriteStep]
                by_cases hcF : c ∈ F
                · simp [hcF, DAGResStep.isValid]
                · simp only [hcF, ↓reduceIte]
                  have hcG : c ∈ G := by
                    rcases List.mem_append.mp hcFG with h1 | h2
                    · exact absurd h1 hcF
                    · exact h2
                  obtain ⟨k₀, hk₀, hGk₀⟩ := List.getElem_of_mem hcG
                  have hsome : (findInG c).isSome = true := by
                    dsimp only [findInG]
                    exact list_find?_isSome_of_mem _ (List.range G.length)
                      (List.mem_range.mpr hk₀) (by
                        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk₀,
                          Option.getD_some, hGk₀]
                        exact decide_eq_true rfl)
                  cases hf : findInG c with
                  | none => rw [hf] at hsome; cases hsome
                  | some k =>
                      have hmem := List.mem_of_find?_eq_some hf
                      have hpred := List.find?_some hf
                      have hk : k < G.length := List.mem_range.mp hmem
                      have hGk : G[k] = c := by
                        have hp := of_decide_eq_true hpred
                        rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk,
                          Option.getD_some] at hp
                      have htk := d₁.targets_ok k hk
                      have hlt : d₁.targets.getD k 0 < (dagResClauses d₁.steps).length := by
                        rw [hlen]; exact htk.1
                      dsimp only [DAGResStep.isValid]
                      rw [List.getElem?_append_left hlt,
                        list_getElem?_eq_of_getD _ _ [] _ hlt (htk.2.trans hGk), List.all_eq_true]
                      intro l hl; exact decide_eq_true hl
            | weaken idx c =>
                dsimp only [rewriteStep, DAGResStep.isValid] at hval ⊢
                rw [hget idx]; exact hval.1
            | resolve v iL iR c =>
                dsimp only [rewriteStep, DAGResStep.isValid] at hval ⊢
                rw [hget iL, hget iR]; exact hval.1
          simp only [List.map_cons, dagStepsValid, Bool.and_eq_true, hs, hcl, List.append_assoc]
          exact ⟨trivial, ih (prev ++ [s.clause]) hval.2⟩
    targets := d₂.targets.map (· + d₁.steps.length)
    targets_len := by simp [d₂.targets_len]
    targets_ok := fun k hk => by
      have htk := d₂.targets_ok k hk
      have hcl : dagResClauses (d₁.steps ++ d₂.steps.map rewriteStep) =
          dagResClauses d₁.steps ++ dagResClauses d₂.steps := by
        dsimp only [dagResClauses]
        rw [List.map_append, List.map_map]
        congr 1
        refine List.map_congr_left fun s _ => by
          cases s with
          | axiomClause c =>
              dsimp only [Function.comp_def, rewriteStep]
              by_cases hc : c ∈ F
              · simp [hc]
              · simp only [hc, ↓reduceIte]; cases findInG c <;> rfl
          | weaken _ _ => rfl
          | resolve _ _ _ _ => rfl
      have hlen : (dagResClauses d₁.steps).length = d₁.steps.length := by simp [dagResClauses]
      have hkt : k < d₂.targets.length := by rw [d₂.targets_len]; exact hk
      have hidx : (d₂.targets.map (· + d₁.steps.length)).getD k 0 =
          d₂.targets.getD k 0 + d₁.steps.length := by
        simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hkt,
          Option.map_some, Option.getD_some]
      dsimp only
      rw [hidx, hcl]
      refine ⟨by rw [List.length_append, List.length_map]; omega, ?_⟩
      have hge : (dagResClauses d₁.steps).length ≤ d₂.targets.getD k 0 + d₁.steps.length := by
        rw [hlen]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right hge, hlen, Nat.add_sub_cancel,
        ← List.getD_eq_getElem?_getD]
      exact htk.2 }

private def liftUnitState {n : Nat} (Γ : CNF n) (l : Lit n)
    (out : List (DAGResStep n)) (env : List (Option Nat)) (s : DAGResStep n) :
    List (DAGResStep n) × List (Option Nat) :=
  match s with
  | .axiomClause c =>
      if c ∈ Γ then
        let m := out.length
        (out ++ [.axiomClause c, .weaken m (c ++ [l])], env ++ [some (m + 1)])
      else
        (out, env ++ [none])
  | .weaken idx c =>
      match env[idx]? with
      | some (some k) =>
          let m := out.length
          (out ++ [.weaken k (c ++ [l])], env ++ [some m])
      | _ => (out, env ++ [none])
  | .resolve v iL iR c =>
      if v = l.var then
        let src := if l.sign then iL else iR
        match env[src]? with
        | some (some k) =>
            let m := out.length
            (out ++ [.weaken k (c ++ [l])], env ++ [some m])
        | _ => (out, env ++ [none])
      else
        match env[iL]?, env[iR]? with
        | some (some kL), some (some kR) =>
            let m := out.length
            (out ++ [.resolve v kL kR (c ++ [l])], env ++ [some m])
        | _, _ => (out, env ++ [none])

private def liftUnitRun {n : Nat} (Γ : CNF n) (l : Lit n)
    (out : List (DAGResStep n)) (env : List (Option Nat)) :
    List (DAGResStep n) → List (DAGResStep n) × List (Option Nat)
  | [] => (out, env)
  | s :: ss =>
      let (out', env') := liftUnitState Γ l out env s
      liftUnitRun Γ l out' env' ss

private theorem liftUnitRun_inv {n : Nat} (Γ : CNF n) (l : Lit n)
    (ss : List (DAGResStep n)) :
    ∀ (prev : List (Clause n)) (out : List (DAGResStep n)) (env : List (Option Nat)),
      dagStepsValid (Γ ++ [[l.neg]]) prev ss = true →
      dagStepsValid Γ [] out = true →
      env.length = prev.length →
      (∀ i, i < prev.length →
        match env[i]? with
        | some (some k) => k < out.length ∧ (dagResClauses out).getD k [] = prev.getD i [] ++ [l]
        | _ => l.neg ∈ prev.getD i []) →
      let res := liftUnitRun Γ l out env ss
      dagStepsValid Γ [] res.1 = true ∧
      res.1.length ≤ out.length + 2 * ss.length ∧
      res.2.length = (prev ++ dagResClauses ss).length ∧
      (∀ i, i < (prev ++ dagResClauses ss).length →
        match res.2[i]? with
        | some (some k) =>
            k < res.1.length ∧
            (dagResClauses res.1).getD k [] = (prev ++ dagResClauses ss).getD i [] ++ [l]
        | _ => l.neg ∈ (prev ++ dagResClauses ss).getD i []) := by
  induction ss with
  | nil =>
      intro prev out env _ hout hlen hinv
      dsimp only [liftUnitRun]
      refine ⟨hout, by omega, by simpa [dagResClauses] using hlen, ?_⟩
      intro i hi
      simpa [dagResClauses] using hinv i (by simpa [dagResClauses] using hi)
  | cons s ss ih =>
      intro prev out env hval hout hlen hinv
      simp only [dagStepsValid, Bool.and_eq_true] at hval
      dsimp only [liftUnitRun]
      have hstep :
          let (out', env') := liftUnitState Γ l out env s
          dagStepsValid Γ [] out' = true ∧
          out'.length ≤ out.length + 2 ∧
          env'.length = (prev ++ [s.clause]).length ∧
          (∀ i, i < (prev ++ [s.clause]).length →
            match env'[i]? with
            | some (some k) =>
                k < out'.length ∧
                (dagResClauses out').getD k [] = (prev ++ [s.clause]).getD i [] ++ [l]
            | _ => l.neg ∈ (prev ++ [s.clause]).getD i []) := by
        have hlen_cl : (dagResClauses out).length = out.length := by simp [dagResClauses]
        have hpres : ∀ (extra : List (DAGResStep n)) (o : Option Nat),
            dagStepsValid Γ (dagResClauses out) extra = true →
            (match o with
             | some k => k < (out ++ extra).length ∧
                 (dagResClauses (out ++ extra)).getD k [] = s.clause ++ [l]
             | none => l.neg ∈ s.clause) →
            extra.length ≤ 2 →
            dagStepsValid Γ [] (out ++ extra) = true ∧
            (out ++ extra).length ≤ out.length + 2 ∧
            (env ++ [o]).length = (prev ++ [s.clause]).length ∧
            (∀ i, i < (prev ++ [s.clause]).length →
              match GetElem?.getElem? (env ++ [o]) i with
              | some (some k) =>
                  k < (out ++ extra).length ∧
                  (dagResClauses (out ++ extra)).getD k [] = (prev ++ [s.clause]).getD i [] ++ [l]
              | _ => l.neg ∈ (prev ++ [s.clause]).getD i []) := by
          intro extra o hex ho hexlen
          refine ⟨by rw [dagStepsValid_append, hout, Bool.true_and]; simpa using hex,
                  by rw [List.length_append]; omega,
                  by simp [hlen], ?_⟩
          intro i hi
          rw [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < prev.length
          · have hlt_e : i < env.length := by omega
            rw [List.getElem?_append_left hlt_e, List.getD_eq_getElem?_getD,
              List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
            have hi_old := hinv i hlt
            cases he : env[i]? with
            | none => rw [he] at hi_old; exact hi_old
            | some opt =>
                cases opt with
                | none => rw [he] at hi_old; exact hi_old
                | some k =>
                    rw [he] at hi_old
                    refine ⟨by rw [List.length_append]; omega, ?_⟩
                    have hlt_cl : k < (dagResClauses out).length := by rw [hlen_cl]; exact hi_old.1
                    dsimp only [dagResClauses] at hlt_cl ⊢
                    rw [List.map_append, List.getD_eq_getElem?_getD,
                      List.getElem?_append_left hlt_cl, ← List.getD_eq_getElem?_getD]
                    exact hi_old.2
          · have heq : i = prev.length := by omega
            subst heq
            have hidx_e : GetElem?.getElem? (env ++ [o]) prev.length = some o := by
              rw [List.getElem?_append_right (by omega), hlen, Nat.sub_self, List.getElem?_cons_zero]
            have hidx_p : (prev ++ [s.clause]).getD prev.length [] = s.clause := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hidx_e, hidx_p]
            cases o with
            | none => exact ho
            | some k => exact ho
        cases s with
        | axiomClause c =>
            dsimp only [liftUnitState]
            by_cases hcΓ : c ∈ Γ
            · simp only [hcΓ, ↓reduceIte]
              apply hpres [.axiomClause c, .weaken out.length (c ++ [l])] (some (out.length + 1))
              · simp only [dagStepsValid, DAGResStep.isValid, Bool.and_eq_true, Bool.and_true]
                refine ⟨decide_eq_true hcΓ, ?_⟩
                rw [List.getElem?_append_right (by rw [hlen_cl]),
                  hlen_cl, Nat.sub_self, List.getElem?_cons_zero]
                rw [List.all_eq_true]
                intro x hx; exact decide_eq_true (List.mem_append.mpr (Or.inl hx))
              · refine ⟨by simp, ?_⟩
                dsimp only [dagResClauses]
                rw [List.map_append, List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by simp), List.length_map]
                have hsub : out.length + 1 - out.length = 1 := by omega
                rw [hsub]; rfl
              · simp
            · simp only [hcΓ, ↓reduceIte]
              have hcMem : c ∈ Γ ++ [[l.neg]] := of_decide_eq_true hval.1
              have hclneg : c = [l.neg] := by
                rcases List.mem_append.mp hcMem with h1 | h2
                · exact absurd h1 hcΓ
                · simpa using h2
              simpa using hpres [] none rfl (by rw [hclneg]; exact List.mem_cons_self) (by simp)
        | weaken idx c =>
            dsimp only [liftUnitState, DAGResStep.isValid] at hval ⊢
            cases hget : prev[idx]? with
            | none => rw [hget] at hval; cases hval.1
            | some c₀ =>
                rw [hget] at hval
                have hidx : idx < prev.length := by
                  by_contra hge
                  rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget; cases hget
                have hc₀ : prev.getD idx [] = c₀ := by
                  rw [List.getD_eq_getElem?_getD, hget]; rfl
                have hi := hinv idx hidx
                rw [hc₀] at hi
                cases he : env[idx]? with
                | none =>
                    rw [he] at hi
                    have hmem : l.neg ∈ c := of_decide_eq_true (List.all_eq_true.mp hval.1 l.neg hi)
                    simpa using hpres [] none rfl hmem (by simp)
                | some opt =>
                    cases opt with
                    | none =>
                        rw [he] at hi
                        have hmem : l.neg ∈ c := of_decide_eq_true (List.all_eq_true.mp hval.1 l.neg hi)
                        simpa using hpres [] none rfl hmem (by simp)
                    | some k =>
                        rw [he] at hi
                        apply hpres [.weaken k (c ++ [l])] (some out.length)
                        · simp only [dagStepsValid, DAGResStep.isValid, Bool.and_true]
                          have hlt_cl : k < (dagResClauses out).length := by rw [hlen_cl]; exact hi.1
                          rw [list_getElem?_eq_of_getD _ _ [] _ hlt_cl hi.2, List.all_eq_true]
                          intro x hx
                          rcases List.mem_append.mp hx with h1 | h2
                          · exact decide_eq_true (List.mem_append.mpr
                              (Or.inl (of_decide_eq_true (List.all_eq_true.mp hval.1 x h1))))
                          · exact decide_eq_true (List.mem_append.mpr (Or.inr h2))
                        · refine ⟨by simp, ?_⟩
                          dsimp only [dagResClauses]
                          rw [List.map_append, List.getD_eq_getElem?_getD,
                            List.getElem?_append_right (by simp), List.length_map, Nat.sub_self]
                          rfl
                        · simp
        | resolve v iL iR c =>
            dsimp only [liftUnitState, DAGResStep.isValid] at hval ⊢
            cases hL : prev[iL]? with
            | none => rw [hL] at hval; cases hval.1
            | some cL =>
                cases hR : prev[iR]? with
                | none => rw [hL, hR] at hval; cases hval.1
                | some cR =>
                    rw [hL, hR] at hval
                    simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
                      decide_eq_true_eq] at hval
                    have hiL : iL < prev.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hL; cases hL
                    have hiR : iR < prev.length := by
                      by_contra hge
                      rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hR; cases hR
                    have hcL : prev.getD iL [] = cL := by
                      rw [List.getD_eq_getElem?_getD, hL]; rfl
                    have hcR : prev.getD iR [] = cR := by
                      rw [List.getD_eq_getElem?_getD, hR]; rfl
                    have hinvL := hinv iL hiL; rw [hcL] at hinvL
                    have hinvR := hinv iR hiR; rw [hcR] at hinvR
                    by_cases hv : v = l.var
                    · simp only [hv, ↓reduceIte]
                      cases hsign : l.sign with
                      | true =>
                          simp only [↓reduceIte]
                          have hl_eq : (⟨l.var, true⟩ : Lit n) = l := by
                            rcases l with ⟨lv, ls⟩; simp at hsign; subst hsign; rfl
                          have hneg_ne : l.neg ≠ ⟨v, true⟩ := by
                            intro h; subst hv
                            have : (!l.sign) = true := congrArg Lit.sign h
                            rw [hsign] at this; cases this
                          cases heL : env[iL]? with
                          | none =>
                              rw [heL] at hinvL
                              have hmc : l.neg ∈ c := by
                                rcases hval.1.1.2 l.neg hinvL with h1 | h2
                                · exact absurd h1 hneg_ne
                                · exact h2
                              have hr := hpres [] none rfl hmc (by simp)
                              simpa only [List.append_nil, hv] using hr
                          | some opt =>
                              cases opt with
                              | none =>
                                  rw [heL] at hinvL
                                  have hmc : l.neg ∈ c := by
                                    rcases hval.1.1.2 l.neg hinvL with h1 | h2
                                    · exact absurd h1 hneg_ne
                                    · exact h2
                                  have hr := hpres [] none rfl hmc (by simp)
                                  simpa only [List.append_nil, hv] using hr
                              | some k =>
                                  rw [heL] at hinvL
                                  apply hpres [.weaken k (c ++ [l])] (some out.length)
                                  · simp only [dagStepsValid, DAGResStep.isValid, Bool.and_true]
                                    have hlt_cl : k < (dagResClauses out).length := by
                                      rw [hlen_cl]; exact hinvL.1
                                    rw [list_getElem?_eq_of_getD _ _ [] _ hlt_cl hinvL.2,
                                      List.all_eq_true]
                                    intro x hx
                                    rcases List.mem_append.mp hx with h1 | h2
                                    · rcases hval.1.1.2 x h1 with rfl | hxc
                                      · subst hv; rw [hl_eq]
                                        exact decide_eq_true (List.mem_append.mpr
                                          (Or.inr List.mem_cons_self))
                                      · exact decide_eq_true (List.mem_append.mpr (Or.inl hxc))
                                    · exact decide_eq_true (List.mem_append.mpr (Or.inr h2))
                                  · refine ⟨by simp, ?_⟩
                                    dsimp only [dagResClauses]
                                    rw [List.map_append, List.getD_eq_getElem?_getD,
                                      List.getElem?_append_right (by simp), List.length_map,
                                      Nat.sub_self]
                                    rfl
                                  · simp
                      | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          have hl_eq : (⟨l.var, false⟩ : Lit n) = l := by
                            rcases l with ⟨lv, ls⟩; simp at hsign; subst hsign; rfl
                          have hneg_ne : l.neg ≠ ⟨v, false⟩ := by
                            intro h; subst hv
                            have : (!l.sign) = false := congrArg Lit.sign h
                            rw [hsign] at this; cases this
                          cases heR : env[iR]? with
                          | none =>
                              rw [heR] at hinvR
                              have hmc : l.neg ∈ c := by
                                rcases hval.1.2 l.neg hinvR with h1 | h2
                                · exact absurd h1 hneg_ne
                                · exact h2
                              have hr := hpres [] none rfl hmc (by simp)
                              simpa only [List.append_nil, hv] using hr
                          | some opt =>
                              cases opt with
                              | none =>
                                  rw [heR] at hinvR
                                  have hmc : l.neg ∈ c := by
                                    rcases hval.1.2 l.neg hinvR with h1 | h2
                                    · exact absurd h1 hneg_ne
                                    · exact h2
                                  have hr := hpres [] none rfl hmc (by simp)
                                  simpa only [List.append_nil, hv] using hr
                              | some k =>
                                  rw [heR] at hinvR
                                  apply hpres [.weaken k (c ++ [l])] (some out.length)
                                  · simp only [dagStepsValid, DAGResStep.isValid, Bool.and_true]
                                    have hlt_cl : k < (dagResClauses out).length := by
                                      rw [hlen_cl]; exact hinvR.1
                                    rw [list_getElem?_eq_of_getD _ _ [] _ hlt_cl hinvR.2,
                                      List.all_eq_true]
                                    intro x hx
                                    rcases List.mem_append.mp hx with h1 | h2
                                    · rcases hval.1.2 x h1 with rfl | hxc
                                      · subst hv; rw [hl_eq]
                                        exact decide_eq_true (List.mem_append.mpr
                                          (Or.inr List.mem_cons_self))
                                      · exact decide_eq_true (List.mem_append.mpr (Or.inl hxc))
                                    · exact decide_eq_true (List.mem_append.mpr (Or.inr h2))
                                  · refine ⟨by simp, ?_⟩
                                    dsimp only [dagResClauses]
                                    rw [List.map_append, List.getD_eq_getElem?_getD,
                                      List.getElem?_append_right (by simp), List.length_map,
                                      Nat.sub_self]
                                    rfl
                                  · simp
                    · simp only [hv, ↓reduceIte]
                      have hneT : l.neg ≠ ⟨v, true⟩ := fun h => hv (congrArg Lit.var h).symm
                      have hneF : l.neg ≠ ⟨v, false⟩ := fun h => hv (congrArg Lit.var h).symm
                      cases heL : env[iL]? with
                      | none =>
                          rw [heL] at hinvL
                          have hmc : l.neg ∈ c := by
                            rcases hval.1.1.2 l.neg hinvL with h1 | h2
                            · exact absurd h1 hneT
                            · exact h2
                          simpa using hpres [] none rfl hmc (by simp)
                      | some optL =>
                          cases optL with
                          | none =>
                              rw [heL] at hinvL
                              have hmc : l.neg ∈ c := by
                                rcases hval.1.1.2 l.neg hinvL with h1 | h2
                                · exact absurd h1 hneT
                                · exact h2
                              simpa using hpres [] none rfl hmc (by simp)
                          | some kL =>
                              rw [heL] at hinvL
                              cases heR : env[iR]? with
                              | none =>
                                  rw [heR] at hinvR
                                  have hmc : l.neg ∈ c := by
                                    rcases hval.1.2 l.neg hinvR with h1 | h2
                                    · exact absurd h1 hneF
                                    · exact h2
                                  simpa using hpres [] none rfl hmc (by simp)
                              | some optR =>
                                  cases optR with
                                  | none =>
                                      rw [heR] at hinvR
                                      have hmc : l.neg ∈ c := by
                                        rcases hval.1.2 l.neg hinvR with h1 | h2
                                        · exact absurd h1 hneF
                                        · exact h2
                                      simpa using hpres [] none rfl hmc (by simp)
                                  | some kR =>
                                      rw [heR] at hinvR
                                      apply hpres [.resolve v kL kR (c ++ [l])] (some out.length)
                                      · simp only [dagStepsValid, DAGResStep.isValid, Bool.and_true]
                                        have hltL : kL < (dagResClauses out).length := by
                                          rw [hlen_cl]; exact hinvL.1
                                        have hltR : kR < (dagResClauses out).length := by
                                          rw [hlen_cl]; exact hinvR.1
                                        rw [list_getElem?_eq_of_getD _ _ [] _ hltL hinvL.2,
                                          list_getElem?_eq_of_getD _ _ [] _ hltR hinvR.2]
                                        simp only [Bool.and_eq_true, List.all_eq_true,
                                          Bool.or_eq_true, decide_eq_true_eq]
                                        refine ⟨⟨⟨List.mem_append.mpr (Or.inl hval.1.1.1.1),
                                                  List.mem_append.mpr (Or.inl hval.1.1.1.2)⟩, ?_⟩, ?_⟩
                                        · intro x hx
                                          rcases List.mem_append.mp hx with h1 | h2
                                          · rcases hval.1.1.2 x h1 with rfl | hxc
                                            · exact Or.inl rfl
                                            · exact Or.inr (List.mem_append.mpr (Or.inl hxc))
                                          · exact Or.inr (List.mem_append.mpr (Or.inr h2))
                                        · intro x hx
                                          rcases List.mem_append.mp hx with h1 | h2
                                          · rcases hval.1.2 x h1 with rfl | hxc
                                            · exact Or.inl rfl
                                            · exact Or.inr (List.mem_append.mpr (Or.inl hxc))
                                          · exact Or.inr (List.mem_append.mpr (Or.inr h2))
                                      · refine ⟨by simp, ?_⟩
                                        dsimp only [dagResClauses]
                                        rw [List.map_append, List.getD_eq_getElem?_getD,
                                          List.getElem?_append_right (by simp), List.length_map,
                                          Nat.sub_self]
                                        rfl
                                      · simp
      rcases hst : liftUnitState Γ l out env s with ⟨out', env'⟩
      rw [hst] at hstep
      have hrec := ih (prev ++ [s.clause]) out' env' hval.2 hstep.1 hstep.2.2.1 hstep.2.2.2
      refine ⟨hrec.1, by simp only [List.length_cons]; omega,
        by simpa [dagResClauses, List.append_assoc] using hrec.2.2.1, ?_⟩
      intro i hi
      simpa [dagResClauses, List.append_assoc] using
        hrec.2.2.2 i (by simpa [dagResClauses, List.append_assoc] using hi)

/-- **Appendix A.2 Refutation-to-Derivation Compiler (`KT '24 Proposition 17` core):**
Given a DAG Resolution refutation `(Γ ++ [[l.neg]]) ⊢_Res [[]]`, constructively build a
resolution derivation `Γ ⊢_Res [[l]]` of size at most `2 * |π|`. -/
def dagRes_refutation_to_unit {n : Nat} {Γ : CNF n} (l : Lit n)
    (π : DAGResDeriv (Γ ++ [[l.neg]]) [[]]) : DAGResDeriv Γ [[l]] :=
  let res := liftUnitRun Γ l [] [] π.steps
  let t := π.targets.getD 0 0
  let outIdx := match res.2[t]? with | some (some k) => k | _ => 0
  { steps := res.1
    valid := (liftUnitRun_inv Γ l π.steps [] [] [] π.valid rfl rfl
      (fun _ h => False.elim (Nat.not_lt_zero _ h))).1
    targets := [outIdx]
    targets_len := rfl
    targets_ok := fun j hj => by
      have hj0 : j = 0 := by simp at hj; exact hj
      subst hj0
      have hinv := liftUnitRun_inv Γ l π.steps [] [] [] π.valid rfl rfl
        (fun _ h => False.elim (Nat.not_lt_zero _ h))
      have ht := π.targets_ok 0 (by simp)
      have ht_len : t < ([] ++ dagResClauses π.steps).length := by
        rw [List.nil_append, dagResClauses, List.length_map]; exact ht.1
      have hres_t := hinv.2.2.2 t ht_len
      have hcl_t : ([] ++ dagResClauses π.steps).getD t [] = [] := by
        rw [List.nil_append]; exact ht.2
      rw [hcl_t] at hres_t
      dsimp only [outIdx]
      cases he : res.2[t]? with
      | none => rw [he] at hres_t; cases hres_t
      | some opt =>
          cases opt with
          | none => rw [he] at hres_t; cases hres_t
          | some k =>
              rw [he] at hres_t
              simpa using hres_t }

/-- Linear size bound for `dagRes_refutation_to_unit`: at most `2 * π.steps.length` steps. -/
theorem dagRes_refutation_to_unit_size {n : Nat} {Γ : CNF n} (l : Lit n)
    (π : DAGResDeriv (Γ ++ [[l.neg]]) [[]]) :
    (dagRes_refutation_to_unit l π).steps.length ≤ 2 * π.steps.length := by
  have h := (liftUnitRun_inv Γ l π.steps [] [] [] π.valid rfl rfl
    (fun _ h => False.elim (Nat.not_lt_zero _ h))).2.1
  simpa [dagRes_refutation_to_unit] using h

/-! ### Extension Axiom Blocks (`KT '24 §2.3 Defs 8–10`) & `ERDeriv` (`Lemmas 11–12`) -/

/-- Kinds of extension axioms allowed in derivational `ER` (`KT '24 §2.3`):
`andGate l₁ l₂` (`y ↔ l₁ ∧ l₂`), `copyLit l` (`y ↔ l`), and `constBit b` (`y ↔ b`). -/
inductive ERExtKind (N : Nat) where
  | andGate (l₁ l₂ : Lit N)
  | copyLit (l : Lit N)
  | constBit (b : Bool)
  deriving DecidableEq, Repr

/-- Boolean value computed by an `ERExtKind` under assignment `a`. -/
def ERExtKind.eval {N : Nat} (a : Assignment N) : ERExtKind N → Bool
  | .andGate l₁ l₂ => l₁.eval a && l₂.eval a
  | .copyLit l => l.eval a
  | .constBit b => b

/-- Clauses encoding `z ↔ kind` (`3` clauses for `andGate`, `2` for `copyLit`, `1` for `constBit`). -/
def ERExtKind.clauses {N : Nat} (z : Fin N) : ERExtKind N → CNF N
  | .andGate l₁ l₂ =>
      [[l₁.neg, l₂.neg, ⟨z, true⟩], [⟨z, false⟩, l₁], [⟨z, false⟩, l₂]]
  | .copyLit l =>
      [[l.neg, ⟨z, true⟩], [⟨z, false⟩, l]]
  | .constBit b =>
      [[⟨z, b⟩]]

/-- Check whether every input literal in an `ERExtKind` has variable strictly below `bound`. -/
def ERExtKind.varsBelow {N : Nat} (bound : Nat) : ERExtKind N → Bool
  | .andGate l₁ l₂ => decide (l₁.var.val < bound) && decide (l₂.var.val < bound)
  | .copyLit l => decide (l.var.val < bound)
  | .constBit _ => true

/-- `ERExtKind.clauses z k` is satisfied by `a` iff `a z = k.eval a`. -/
theorem ERExtKind.clauses_eval_iff {N : Nat} (z : Fin N) (k : ERExtKind N) (a : Assignment N) :
    (k.clauses z).eval a = true ↔ a z = k.eval a := by
  cases k with
  | andGate l₁ l₂ =>
      simp only [ERExtKind.clauses, ERExtKind.eval, CNF.eval, List.all_cons, List.all_nil,
        Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true,
        Bool.or_eq_true, lit_eval_neg]
      have hz : (⟨z, true⟩ : Lit N).eval a = a z := by simp [Lit.eval]
      have hzn : (⟨z, false⟩ : Lit N).eval a = !(a z) := by cases h : a z <;> simp [Lit.eval, h]
      rw [hz, hzn]
      cases a z <;> cases l₁.eval a <;> cases l₂.eval a <;> decide
  | copyLit l =>
      simp only [ERExtKind.clauses, ERExtKind.eval, CNF.eval, List.all_cons, List.all_nil,
        Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.and_true, Bool.and_eq_true,
        Bool.or_eq_true, lit_eval_neg]
      have hz : (⟨z, true⟩ : Lit N).eval a = a z := by simp [Lit.eval]
      have hzn : (⟨z, false⟩ : Lit N).eval a = !(a z) := by cases h : a z <;> simp [Lit.eval, h]
      rw [hz, hzn]
      cases a z <;> cases l.eval a <;> decide
  | constBit b =>
      simp only [ERExtKind.clauses, ERExtKind.eval, CNF.eval, List.all_cons, List.all_nil,
        Clause.eval_cons, Clause.eval_nil, Bool.or_false, Bool.and_true, Lit.eval]
      cases a z <;> cases b <;> decide

/-- Map variables of an `ERExtKind` along `f : Fin M → Fin N`. -/
def ERExtKind.mapVars {M N : Nat} (f : Fin M → Fin N) : ERExtKind M → ERExtKind N
  | .andGate l₁ l₂ => .andGate ⟨f l₁.var, l₁.sign⟩ ⟨f l₂.var, l₂.sign⟩
  | .copyLit l => .copyLit ⟨f l.var, l.sign⟩
  | .constBit b => .constBit b

/-- Sequential validity check for a list of `ERExtKind` definitions starting at index `n + idx`. -/
def extKindsValid (n k : Nat) : Nat → List (ERExtKind (n + k)) → Bool
  | _, [] => true
  | idx, d :: rest => d.varsBelow (n + idx) && extKindsValid n k (idx + 1) rest

/-- Collect all CNF clauses for a list of `ERExtKind` definitions starting at `n + idx`. -/
def extKindsClauses (n k : Nat) : Nat → List (ERExtKind (n + k)) → CNF (n + k)
  | _, [] => []
  | idx, d :: rest =>
      if h : n + idx < n + k then
        d.clauses ⟨n + idx, h⟩ ++ extKindsClauses n k (idx + 1) rest
      else []

/-- **Circuit Extension Axiom Block (`KT '24 Definitions 9–10`):**
defines `k` new variables `n, ..., n + k - 1` sequentially over `n` input variables. -/
structure ExtAxiomBlock (n k : Nat) : Type where
  defs : List (ERExtKind (n + k))
  defs_len : defs.length = k
  valid : extKindsValid n k 0 defs = true

/-- All clauses in an `ExtAxiomBlock`. -/
def ExtAxiomBlock.clauses {n k : Nat} (B : ExtAxiomBlock n k) : CNF (n + k) :=
  extKindsClauses n k 0 B.defs

private def bitsToAssign (N : Nat) (bs : List Bool) : Assignment N :=
  fun v => bs.getD v.val false

private def extWordAux {N : Nat} (acc : List Bool) : List (ERExtKind N) → List Bool
  | [] => acc
  | d :: rest => extWordAux (acc ++ [d.eval (bitsToAssign N acc)]) rest

/-- Constructive assignment extension for an `ExtAxiomBlock`, evaluating each gate in order. -/
def ExtAxiomBlock.extendAssign {n k : Nat} (B : ExtAxiomBlock n k) (a : Assignment n) :
    Assignment (n + k) :=
  bitsToAssign (n + k) (extWordAux ((List.finRange n).map a) B.defs)

private theorem extWordAux_prefix {N : Nat} (acc : List Bool) (ds : List (ERExtKind N))
    (i : Nat) (hi : i < acc.length) :
    (extWordAux acc ds).getD i false = acc.getD i false := by
  induction ds generalizing acc with
  | nil => rfl
  | cons d rest ih =>
      have hi' : i < (acc ++ [d.eval (bitsToAssign N acc)]).length := by
        rw [List.length_append, List.length_singleton]; omega
      dsimp only [extWordAux]
      rw [ih _ hi']
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

/-- `ExtAxiomBlock.extendAssign` preserves all `n` base variables. -/
theorem ExtAxiomBlock.extendAssign_base {n k : Nat} (B : ExtAxiomBlock n k)
    (a : Assignment n) (v : Fin n) :
    B.extendAssign a (Fin.castAdd k v) = a v := by
  dsimp only [ExtAxiomBlock.extendAssign, bitsToAssign, Fin.val_castAdd]
  have hv : v.val < ((List.finRange n).map a).length := by simp
  rw [extWordAux_prefix _ _ _ hv]
  simp [List.getD_eq_getElem?_getD]

private theorem extKind_eval_congr {N : Nat} {bound : Nat} {d : ERExtKind N}
    (hb : d.varsBelow bound = true) {a₁ a₂ : Assignment N}
    (hag : ∀ u : Fin N, u.val < bound → a₁ u = a₂ u) :
    d.eval a₁ = d.eval a₂ := by
  cases d with
  | andGate l₁ l₂ =>
      simp only [ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq] at hb
      simp only [ERExtKind.eval, Lit.eval, hag l₁.var hb.1, hag l₂.var hb.2]
  | copyLit l =>
      have hl : l.var.val < bound := of_decide_eq_true hb
      simp only [ERExtKind.eval, Lit.eval, hag l.var hl]
  | constBit _ => rfl

private theorem extWordAux_sat_inv {n k : Nat} (idx : Nat) (acc : List Bool)
    (ds : List (ERExtKind (n + k))) (hacc : acc.length = n + idx)
    (hval : extKindsValid n k idx ds = true) (hlen : idx + ds.length ≤ k) :
    (extKindsClauses n k idx ds).eval (bitsToAssign (n + k) (extWordAux acc ds)) = true := by
  induction ds generalizing idx acc with
  | nil => rfl
  | cons d rest ih =>
      simp only [extKindsValid, Bool.and_eq_true] at hval
      have hlt : n + idx < n + k := by rw [List.length_cons] at hlen; omega
      set cur := bitsToAssign (n + k) acc
      set bit := d.eval cur
      set acc' := acc ++ [bit]
      set full := bitsToAssign (n + k) (extWordAux acc' rest)
      have hacc' : acc'.length = n + (idx + 1) := by
        rw [List.length_append, List.length_singleton, hacc]; omega
      have hlen' : (idx + 1) + rest.length ≤ k := by rw [List.length_cons] at hlen; omega
      dsimp only [extKindsClauses, extWordAux]
      simp only [hlt, ↓reduceDIte]
      have hcnf_app : ∀ (F G : CNF (n + k)), (F ++ G).eval full = (F.eval full && G.eval full) := by
        intro F G; simp [CNF.eval, List.all_append]
      rw [hcnf_app, Bool.and_eq_true]
      constructor
      · rw [ERExtKind.clauses_eval_iff]
        have hfull_z : full ⟨n + idx, hlt⟩ = bit := by
          dsimp only [full, bitsToAssign]
          rw [extWordAux_prefix acc' rest (n + idx) (by rw [hacc']; omega)]
          dsimp only [acc']
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hacc,
            Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
        have hagree : ∀ u : Fin (n + k), u.val < n + idx → full u = cur u := by
          intro u hu
          dsimp only [full, cur, bitsToAssign]
          rw [extWordAux_prefix acc' rest u.val (by rw [hacc']; omega)]
          have hu' : u.val < acc.length := by rw [hacc]; exact hu
          dsimp only [acc']
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hu', ← List.getD_eq_getElem?_getD]
        rw [hfull_z]
        exact (extKind_eval_congr hval.1 hagree).symm
      · exact ih (idx + 1) acc' hacc' hval.2 hlen'

/-- `ExtAxiomBlock.extendAssign` satisfies every clause of `B.clauses`. -/
theorem ExtAxiomBlock.extendAssign_sat {n k : Nat} (B : ExtAxiomBlock n k) (a : Assignment n) :
    B.clauses.eval (B.extendAssign a) = true :=
  extWordAux_sat_inv 0 ((List.finRange n).map a) B.defs (by simp) B.valid
    (by have := B.defs_len; omega)

/-- **Uniqueness of Circuit Evaluation (`KT '24 §2.3`):**
any two assignments satisfying `B.clauses` that agree on the `n` base inputs must agree on all
`n + k` variables. -/
theorem ExtAxiomBlock.unique_of_sat {n k : Nat} (B : ExtAxiomBlock n k)
    {β₁ β₂ : Assignment (n + k)}
    (h1 : B.clauses.eval β₁ = true) (h2 : B.clauses.eval β₂ = true)
    (hbase : ∀ i : Fin n, β₁ (Fin.castAdd k i) = β₂ (Fin.castAdd k i)) :
    β₁ = β₂ := by
  have hind : ∀ (m : Nat), m ≤ k → ∀ v : Fin (n + k), v.val < n + m → β₁ v = β₂ v := by
    intro m
    induction m with
    | zero =>
        intro _ v hv
        have hlt : v.val < n := by omega
        have heq : Fin.castAdd k ⟨v.val, hlt⟩ = v := Fin.ext rfl
        rw [← heq]; exact hbase ⟨v.val, hlt⟩
    | succ m ih =>
        intro hm v hv
        by_cases hlt : v.val < n + m
        · exact ih (by omega) v hlt
        · have heq : v.val = n + m := by omega
          have hmem_def : ∀ (idx : Nat) (ds : List (ERExtKind (n + k)))
              (hval : extKindsValid n k idx ds = true)
              (hsub : ∀ c ∈ extKindsClauses n k idx ds, c.eval β₁ = true ∧ c.eval β₂ = true)
              (j : Nat) (hj : j < ds.length) (hbound : idx + j < k),
              let d := ds[j]
              d.varsBelow (n + idx + j) = true ∧
              (d.clauses ⟨n + idx + j, by omega⟩).eval β₁ = true ∧
              (d.clauses ⟨n + idx + j, by omega⟩).eval β₂ = true := by
            intro idx ds
            induction ds generalizing idx with
            | nil => intro _ _ _ hj; cases hj
            | cons d rest ihr =>
                intro hval hsub j hj hbound
                simp only [extKindsValid, Bool.and_eq_true] at hval
                have hlt0 : n + idx < n + k := by omega
                dsimp only [extKindsClauses] at hsub
                simp only [hlt0, ↓reduceDIte] at hsub
                cases j with
                | zero =>
                    refine ⟨by simpa using hval.1, ?_, ?_⟩
                    · rw [CNF.eval_eq_true_iff]
                      intro c hc; exact (hsub c (List.mem_append.mpr (Or.inl hc))).1
                    · rw [CNF.eval_eq_true_iff]
                      intro c hc; exact (hsub c (List.mem_append.mpr (Or.inl hc))).2
                | succ j' =>
                    have hj' : j' < rest.length := by simp at hj; omega
                    have hrec := ihr (idx + 1) hval.2
                      (fun c hc => hsub c (List.mem_append.mpr (Or.inr hc))) j' hj' (by omega)
                    have ha : n + (idx + 1) + j' = n + idx + (j' + 1) := by omega
                    simpa [ha] using hrec
          have hsub : ∀ c ∈ B.clauses, c.eval β₁ = true ∧ c.eval β₂ = true := fun c hc =>
            ⟨(CNF.eval_eq_true_iff B.clauses β₁).mp h1 c hc,
             (CNF.eval_eq_true_iff B.clauses β₂).mp h2 c hc⟩
          have hm_lt : m < B.defs.length := by rw [B.defs_len]; omega
          have hd := hmem_def 0 B.defs B.valid hsub m hm_lt (by omega)
          have hveq : v = ⟨n + 0 + m, by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hveq]
          rw [(ERExtKind.clauses_eval_iff _ _ β₁).mp hd.2.1,
              (ERExtKind.clauses_eval_iff _ _ β₂).mp hd.2.2]
          exact extKind_eval_congr hd.1 (fun u hu => ih (by omega) u (by omega))
  funext v
  exact hind k (Nat.le_refl k) v v.isLt

/-- Embed `Fin (n + k)` into `Fin (n + e)` by fixing `0..n-1` and mapping `n + j` to `outVar j`. -/
def embedOutVars {n k e : Nat} (outVar : Fin k → Fin (n + e)) : Fin (n + k) → Fin (n + e) :=
  fun v => if h : v.val < n then ⟨v.val, by omega⟩ else outVar ⟨v.val - n, by omega⟩

/-- **Derivational Extended Resolution (`KT '24 §2.3 Definition 8`):**
an ER derivation `Γ ⊢_ER Δ` over `n` old variables and `k` new output variables introduces
`extCount` extension variables sequentially via an `ExtAxiomBlock n extCount`, designates `k`
output positions `outVar : Fin k → Fin (n + extCount)`, and derives `mapCNF (embedOutVars outVar) Δ`
by DAG Resolution from `liftCNF extCount Γ ++ extBlock.clauses`. -/
structure ERDeriv {n k : Nat} (Γ : CNF n) (Δ : CNF (n + k)) : Type where
  extCount : Nat
  extBlock : ExtAxiomBlock n extCount
  outVar : Fin k → Fin (n + extCount)
  resDeriv : DAGResDeriv (liftCNF extCount Γ ++ extBlock.clauses)
    (mapCNF (embedOutVars outVar) Δ)

/-- Size of an `ERDeriv` (`extCount + resDeriv.size`). -/
def ERDeriv.size {n k : Nat} {Γ : CNF n} {Δ : CNF (n + k)} (π : ERDeriv Γ Δ) : Nat :=
  π.extCount + π.resDeriv.size

/-- **Soundness of Derivational Extended Resolution (`KT '24 §2.3`):**
every assignment `a` satisfying `Γ` extends to an assignment `β` agreeing with `a` on the `n` old
variables and satisfying `Δ`. -/
theorem ERDeriv.sound {n k : Nat} {Γ : CNF n} {Δ : CNF (n + k)} (π : ERDeriv Γ Δ)
    {a : Assignment n} (hΓ : Γ.eval a = true) :
    ∃ β : Assignment (n + k), (∀ i : Fin n, β (Fin.castAdd k i) = a i) ∧ Δ.eval β = true := by
  let βFull := π.extBlock.extendAssign a
  have hbase : (liftCNF π.extCount Γ).eval βFull = true := by
    rw [liftCNF_eval]
    have heq : (fun i : Fin n => βFull (Fin.castAdd π.extCount i)) = a := by
      funext i; exact π.extBlock.extendAssign_base a i
    simpa [heq] using hΓ
  have hext : π.extBlock.clauses.eval βFull = true := π.extBlock.extendAssign_sat a
  have hprem : (liftCNF π.extCount Γ ++ π.extBlock.clauses).eval βFull = true := by
    simp [CNF.eval, List.all_append]
    exact ⟨by simpa [CNF.eval] using hbase, by simpa [CNF.eval] using hext⟩
  have hconcl := π.resDeriv.sound hprem
  rw [mapCNF_eval] at hconcl
  refine ⟨fun v => βFull (embedOutVars π.outVar v), ?_, hconcl⟩
  intro i
  dsimp only [embedOutVars]
  simp only [Fin.val_castAdd, i.isLt, ↓reduceDIte]
  exact π.extBlock.extendAssign_base a i

/-- Refutation soundness for `ERDeriv Γ [[]]`: certifies `Γ.Unsatisfiable`. -/
theorem ERDeriv.sound_unsat {n : Nat} {Γ : CNF n} (π : ERDeriv (k := 0) Γ [[]]) :
    Γ.Unsatisfiable := by
  intro a
  cases hΓ : Γ.eval a with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨β, _, hbot⟩ := π.sound hΓ
      simp [CNF.eval, Clause.eval] at hbot

/-- Glue an `ExtAxiomBlock (n + k₁) e₂` after an `ExtAxiomBlock n e₁`, redirecting the `k₁`
intermediate inputs through `outVar : Fin k₁ → Fin (n + e₁)`. -/
def glueExtBlocks {n k₁ e₁ e₂ : Nat} (B₁ : ExtAxiomBlock n e₁)
    (outVar : Fin k₁ → Fin (n + e₁)) (B₂ : ExtAxiomBlock (n + k₁) e₂) :
    ExtAxiomBlock n (e₁ + e₂) :=
  let lift1 : Fin (n + e₁) → Fin (n + (e₁ + e₂)) := fun v => ⟨v.val, by omega⟩
  let map2 : Fin (n + k₁ + e₂) → Fin (n + (e₁ + e₂)) := fun v =>
    if h1 : v.val < n then ⟨v.val, by omega⟩
    else if h2 : v.val < n + k₁ then ⟨(outVar ⟨v.val - n, by omega⟩).val, by omega⟩
    else ⟨n + e₁ + (v.val - (n + k₁)), by omega⟩
  { defs := B₁.defs.map (ERExtKind.mapVars lift1) ++ B₂.defs.map (ERExtKind.mapVars map2)
    defs_len := by simp [B₁.defs_len, B₂.defs_len]
    valid := by
      have hval_app : ∀ (idx : Nat) (l₁ l₂ : List (ERExtKind (n + (e₁ + e₂)))),
          extKindsValid n (e₁ + e₂) idx (l₁ ++ l₂) =
            (extKindsValid n (e₁ + e₂) idx l₁ &&
             extKindsValid n (e₁ + e₂) (idx + l₁.length) l₂) := by
        intro idx l₁ l₂
        induction l₁ generalizing idx with
        | nil => simp [extKindsValid]
        | cons d rest ih =>
            simp only [List.cons_append, extKindsValid, List.length_cons, Bool.and_assoc]
            rw [ih (idx + 1)]
            have ha : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
            rw [ha]
      have hmap1 : ∀ (idx : Nat) (ds : List (ERExtKind (n + e₁))),
          extKindsValid n e₁ idx ds = true →
          extKindsValid n (e₁ + e₂) idx (ds.map (ERExtKind.mapVars lift1)) = true := by
        intro idx ds
        induction ds generalizing idx with
        | nil => intro _; rfl
        | cons d rest ih =>
            intro hv
            simp only [extKindsValid, List.map_cons, Bool.and_eq_true] at hv ⊢
            refine ⟨?_, ih (idx + 1) hv.2⟩
            cases d with
            | andGate l₁ l₂ => simpa [ERExtKind.mapVars, ERExtKind.varsBelow, lift1] using hv.1
            | copyLit l => simpa [ERExtKind.mapVars, ERExtKind.varsBelow, lift1] using hv.1
            | constBit _ => rfl
      have hmap2_lt : ∀ (idx : Nat) (v : Fin (n + k₁ + e₂)),
          v.val < n + k₁ + idx → (map2 v).val < n + (e₁ + idx) := by
        intro idx v hv
        dsimp only [map2]
        by_cases h1 : v.val < n
        · simp only [h1, ↓reduceDIte]; omega
        · simp only [h1, ↓reduceDIte]
          by_cases h2 : v.val < n + k₁
          · simp only [h2, ↓reduceDIte]
            have := (outVar ⟨v.val - n, by omega⟩).isLt
            omega
          · simp only [h2, ↓reduceDIte]; omega
      have hmap2 : ∀ (idx : Nat) (ds : List (ERExtKind (n + k₁ + e₂))),
          extKindsValid (n + k₁) e₂ idx ds = true →
          extKindsValid n (e₁ + e₂) (e₁ + idx) (ds.map (ERExtKind.mapVars map2)) = true := by
        intro idx ds
        induction ds generalizing idx with
        | nil => intro _; rfl
        | cons d rest ih =>
            intro hv
            simp only [extKindsValid, List.map_cons, Bool.and_eq_true] at hv ⊢
            refine ⟨?_, ?_⟩
            · cases d with
              | andGate l₁ l₂ =>
                  simp only [ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq] at hv
                  simp only [ERExtKind.mapVars, ERExtKind.varsBelow, Bool.and_eq_true,
                    decide_eq_true_eq]
                  exact ⟨hmap2_lt idx l₁.var hv.1.1, hmap2_lt idx l₂.var hv.1.2⟩
              | copyLit l =>
                  simp only [ERExtKind.varsBelow, decide_eq_true_eq] at hv
                  simp only [ERExtKind.mapVars, ERExtKind.varsBelow, decide_eq_true_eq]
                  exact hmap2_lt idx l.var hv.1
              | constBit _ => rfl
            · have ha : e₁ + idx + 1 = e₁ + (idx + 1) := by omega
              rw [ha]; exact ih (idx + 1) hv.2
      rw [hval_app, Bool.and_eq_true]
      refine ⟨hmap1 0 B₁.defs B₁.valid, ?_⟩
      have hlen : 0 + (B₁.defs.map (ERExtKind.mapVars lift1)).length = e₁ + 0 := by
        simp [B₁.defs_len]
      rw [hlen]
      exact hmap2 0 B₂.defs B₂.valid }

private theorem extKindsClauses_append {n k : Nat} (idx : Nat)
    (l₁ l₂ : List (ERExtKind (n + k))) (hlen : idx + l₁.length ≤ k) :
    extKindsClauses n k idx (l₁ ++ l₂) =
      extKindsClauses n k idx l₁ ++
      extKindsClauses n k (idx + l₁.length) l₂ := by
  induction l₁ generalizing idx with
  | nil => simp [extKindsClauses]
  | cons d rest ih =>
      have hlt : n + idx < n + k := by simp at hlen; omega
      simp only [List.cons_append, extKindsClauses, hlt, ↓reduceDIte, List.length_cons,
        List.append_assoc]
      rw [ih (idx + 1) (by simp at hlen; omega)]
      have ha : idx + 1 + rest.length = idx + (rest.length + 1) := by omega
      rw [ha]

private theorem extKind_clauses_mapVars {M N : Nat} (f : Fin M → Fin N)
    (z : Fin M) (d : ERExtKind M) :
    mapCNF f (d.clauses z) = (d.mapVars f).clauses (f z) := by
  cases d <;> rfl

private theorem glueExtBlocks_clauses_left {n k₁ e₁ e₂ : Nat} (B₁ : ExtAxiomBlock n e₁)
    (outVar : Fin k₁ → Fin (n + e₁)) (B₂ : ExtAxiomBlock (n + k₁) e₂) :
    ∀ c ∈ B₁.clauses,
      mapClause (fun v : Fin (n + e₁) => (⟨v.val, by omega⟩ : Fin (n + (e₁ + e₂)))) c ∈
        (glueExtBlocks B₁ outVar B₂).clauses := by
  let lift1 : Fin (n + e₁) → Fin (n + (e₁ + e₂)) := fun v => ⟨v.val, by omega⟩
  have hpart : (glueExtBlocks B₁ outVar B₂).clauses =
      mapCNF lift1 B₁.clauses ++
      extKindsClauses n (e₁ + e₂) e₁ (B₂.defs.map (ERExtKind.mapVars fun v =>
        if h1 : v.val < n then ⟨v.val, by omega⟩
        else if h2 : v.val < n + k₁ then ⟨(outVar ⟨v.val - n, by omega⟩).val, by omega⟩
        else ⟨n + e₁ + (v.val - (n + k₁)), by omega⟩)) := by
    dsimp only [glueExtBlocks, ExtAxiomBlock.clauses]
    rw [extKindsClauses_append 0 _ _ (by simp [B₁.defs_len])]
    have hlen : 0 + (B₁.defs.map (ERExtKind.mapVars lift1)).length = e₁ := by simp [B₁.defs_len]
    rw [hlen]
    congr 1
    suffices h : ∀ (idx : Nat) (ds : List (ERExtKind (n + e₁))),
        idx + ds.length ≤ e₁ →
        extKindsClauses n (e₁ + e₂) idx (ds.map (ERExtKind.mapVars lift1)) =
          mapCNF lift1 (extKindsClauses n e₁ idx ds) from
      h 0 B₁.defs (by have := B₁.defs_len; omega)
    intro idx ds
    induction ds generalizing idx with
    | nil => intro _; rfl
    | cons d rest ih =>
        intro hl
        have h1 : n + idx < n + e₁ := by simp at hl; omega
        have h2 : n + idx < n + (e₁ + e₂) := by omega
        simp only [List.map_cons, extKindsClauses, h1, h2, ↓reduceDIte, mapCNF, List.map_append]
        congr 1
        · exact (extKind_clauses_mapVars lift1 ⟨n + idx, h1⟩ d).symm
        · exact ih (idx + 1) (by simp at hl; omega)
  intro c hc
  rw [hpart]
  exact List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨c, hc, rfl⟩))

private theorem glueExtBlocks_clauses_right {n k₁ e₁ e₂ : Nat} (B₁ : ExtAxiomBlock n e₁)
    (outVar : Fin k₁ → Fin (n + e₁)) (B₂ : ExtAxiomBlock (n + k₁) e₂) :
    let map2 : Fin (n + k₁ + e₂) → Fin (n + (e₁ + e₂)) := fun v =>
      if h1 : v.val < n then ⟨v.val, by omega⟩
      else if h2 : v.val < n + k₁ then ⟨(outVar ⟨v.val - n, by omega⟩).val, by omega⟩
      else ⟨n + e₁ + (v.val - (n + k₁)), by omega⟩
    ∀ c ∈ B₂.clauses, mapClause map2 c ∈ (glueExtBlocks B₁ outVar B₂).clauses := by
  intro map2 c hc
  let lift1 : Fin (n + e₁) → Fin (n + (e₁ + e₂)) := fun v => ⟨v.val, by omega⟩
  have hpart : (glueExtBlocks B₁ outVar B₂).clauses =
      extKindsClauses n (e₁ + e₂) 0 (B₁.defs.map (ERExtKind.mapVars lift1)) ++
      mapCNF map2 B₂.clauses := by
    dsimp only [glueExtBlocks, ExtAxiomBlock.clauses]
    rw [extKindsClauses_append 0 _ _ (by simp [B₁.defs_len])]
    have hlen : 0 + (B₁.defs.map (ERExtKind.mapVars lift1)).length = e₁ := by simp [B₁.defs_len]
    rw [hlen]
    congr 1
    suffices h : ∀ (idx : Nat) (ds : List (ERExtKind (n + k₁ + e₂))),
        idx + ds.length ≤ e₂ →
        extKindsClauses n (e₁ + e₂) (e₁ + idx) (ds.map (ERExtKind.mapVars map2)) =
          mapCNF map2 (extKindsClauses (n + k₁) e₂ idx ds) from
      h 0 B₂.defs (by have := B₂.defs_len; omega)
    intro idx ds
    induction ds generalizing idx with
    | nil => intro _; rfl
    | cons d rest ih =>
        intro hl
        have h1 : n + k₁ + idx < n + k₁ + e₂ := by simp at hl; omega
        have h2 : n + (e₁ + idx) < n + (e₁ + e₂) := by omega
        simp only [List.map_cons, extKindsClauses, h1, h2, ↓reduceDIte, mapCNF, List.map_append]
        congr 1
        · have hz : map2 ⟨n + k₁ + idx, h1⟩ = ⟨n + (e₁ + idx), h2⟩ := by
            apply Fin.ext
            have hn1 : ¬(n + k₁ + idx < n) := by omega
            have hn2 : ¬(n + k₁ + idx < n + k₁) := by omega
            simp only [map2, hn1, hn2, ↓reduceDIte]
            omega
          rw [← hz]
          exact (extKind_clauses_mapVars map2 ⟨n + k₁ + idx, h1⟩ d).symm
        · have ha : e₁ + idx + 1 = e₁ + (idx + 1) := by omega
          rw [ha]
          exact ih (idx + 1) (by simp at hl; omega)
  rw [hpart]
  exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨c, hc, rfl⟩))

/-- **`Lemma 11` (`KT '24 §2.3` — Compositional Cut for `ERDeriv`):**
Given `d₁ : Γ ⊢_ER B` (over `n` old and `k₁` new variables) and `d₂ : (Γ ∧ B) ⊢_ER Δ`
(over `n + k₁` variables and `k₂` further variables), constructively build `Γ ⊢_ER Δ`
(over `n` old and `k₁ + k₂` new variables) with linear size `|d₁| + |d₂|`. -/
def erDeriv_compose {n k₁ k₂ : Nat} {Γ : CNF n} {B : CNF (n + k₁)}
    {Δ : CNF (n + k₁ + k₂)}
    (d₁ : ERDeriv Γ B) (d₂ : ERDeriv (liftCNF k₁ Γ ++ B) Δ) :
    ERDeriv Γ (mapCNF (fun v : Fin (n + k₁ + k₂) => (⟨v.val, by omega⟩ : Fin (n + (k₁ + k₂)))) Δ) :=
  let lift1 : Fin (n + d₁.extCount) → Fin (n + (d₁.extCount + d₂.extCount)) :=
    fun v => ⟨v.val, by omega⟩
  let map2 : Fin (n + k₁ + d₂.extCount) → Fin (n + (d₁.extCount + d₂.extCount)) := fun v =>
    if h1 : v.val < n then ⟨v.val, by omega⟩
    else if h2 : v.val < n + k₁ then ⟨(d₁.outVar ⟨v.val - n, by omega⟩).val, by omega⟩
    else ⟨n + d₁.extCount + (v.val - (n + k₁)), by omega⟩
  let outVarCombined : Fin (k₁ + k₂) → Fin (n + (d₁.extCount + d₂.extCount)) := fun j =>
    if h : j.val < k₁ then lift1 (d₁.outVar ⟨j.val, h⟩)
    else map2 (d₂.outVar ⟨j.val - k₁, by omega⟩)
  let Bblock := glueExtBlocks d₁.extBlock d₁.outVar d₂.extBlock
  let F := liftCNF (d₁.extCount + d₂.extCount) Γ ++ Bblock.clauses
  let d₁Lift : DAGResDeriv F (mapCNF lift1 (mapCNF (embedOutVars d₁.outVar) B)) :=
    d₁.resDeriv.mapVars lift1 fun c hc => by
      rcases List.mem_append.mp hc with hΓ | hExt
      · refine List.mem_append.mpr (Or.inl ?_)
        rcases List.mem_map.mp hΓ with ⟨c₀, hc₀, rfl⟩
        refine List.mem_map.mpr ⟨c₀, hc₀, ?_⟩
        dsimp only [liftClause, mapClause]; rw [List.map_map]
        refine List.map_congr_left fun l _ => rfl
      · exact List.mem_append.mpr (Or.inr (glueExtBlocks_clauses_left _ _ _ c hExt))
  let d₂Lift : DAGResDeriv (F ++ mapCNF lift1 (mapCNF (embedOutVars d₁.outVar) B))
      (mapCNF map2 (mapCNF (embedOutVars d₂.outVar) Δ)) :=
    d₂.resDeriv.mapVars map2 fun c hc => by
      rcases List.mem_append.mp hc with hGB | hExt2
      · rcases List.mem_map.mp hGB with ⟨c₁, hc₁, rfl⟩
        rcases List.mem_append.mp hc₁ with hΓ1 | hB1
        · refine List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl ?_)))
          rcases List.mem_map.mp hΓ1 with ⟨c₀, hc₀, rfl⟩
          refine List.mem_map.mpr ⟨c₀, hc₀, ?_⟩
          dsimp only [liftClause, mapClause]; rw [List.map_map, List.map_map]
          refine List.map_congr_left fun l _ => ?_
          simp only [Function.comp_def, liftLit, Fin.val_castAdd, l.var.isLt, ↓reduceDIte, map2]
          rfl
        · refine List.mem_append.mpr (Or.inr ?_)
          refine List.mem_map.mpr ⟨mapClause (embedOutVars d₁.outVar) c₁,
            List.mem_map.mpr ⟨c₁, hB1, rfl⟩, ?_⟩
          dsimp only [liftClause, mapClause]; rw [List.map_map, List.map_map]
          refine List.map_congr_left fun l _ => ?_
          dsimp only [Function.comp_def, liftLit, embedOutVars, lift1, map2]
          by_cases hln : l.var.val < n
          · simp [hln]
          · have hlt : l.var.val < n + k₁ := l.var.isLt
            simp [hln, hlt]
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr
          (Or.inr (glueExtBlocks_clauses_right _ _ _ c hExt2))))
  have hgoal_eq : mapCNF map2 (mapCNF (embedOutVars d₂.outVar) Δ) =
      mapCNF (embedOutVars outVarCombined)
        (mapCNF (fun v : Fin (n + k₁ + k₂) => (⟨v.val, by omega⟩ : Fin (n + (k₁ + k₂)))) Δ) := by
    dsimp only [mapCNF]; rw [List.map_map, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    dsimp only [Function.comp_def, mapClause]; rw [List.map_map, List.map_map]
    refine List.map_congr_left fun l _ => ?_
    dsimp only [Function.comp_def, embedOutVars, outVarCombined, lift1, map2]
    by_cases h1 : l.var.val < n
    · have h1' : l.var.val < n + k₁ := by omega
      simp [h1, h1']
    · by_cases h2 : l.var.val < n + k₁
      · have hk : l.var.val - n < k₁ := by omega
        simp [h1, h2, hk]
      · have hnk : ¬(l.var.val - n < k₁) := by omega
        have hsub : l.var.val - n - k₁ = l.var.val - (n + k₁) := by omega
        simp only [h1, h2, hnk, ↓reduceDIte, hsub]
  { extCount := d₁.extCount + d₂.extCount
    extBlock := Bblock
    outVar := outVarCombined
    resDeriv := hgoal_eq ▸ d₁Lift.trans d₂Lift }

/-- Exact linear size bound for `erDeriv_compose` (`Lemma 11`). -/
theorem erDeriv_compose_size {n k₁ k₂ : Nat} {Γ : CNF n} {B : CNF (n + k₁)}
    {Δ : CNF (n + k₁ + k₂)}
    (d₁ : ERDeriv Γ B) (d₂ : ERDeriv (liftCNF k₁ Γ ++ B) Δ) :
    (erDeriv_compose d₁ d₂).size ≤ d₁.size + d₂.size := by
  dsimp only [erDeriv_compose, ERDeriv.size, DAGResDeriv.size]
  have hcast : ∀ {N : Nat} {F G₁ G₂ : CNF N} (h : G₁ = G₂) (p : DAGResDeriv F G₁),
      (h ▸ p).steps.length = p.steps.length := by
    intro _ _ _ _ h _; cases h; rfl
  rw [hcast]
  simp only [DAGResDeriv.trans, DAGResDeriv.mapVars, List.length_append, List.length_map]
  omega


/-! ## Section 2: Clausal `ER-PLS` Proof System & `Lemma 13` (`KT '24 §3.3`) -/

/-- **Single Transition of Clausal `ER-PLS` (`KT '24 §3.3`):**
- `erRule`: from `Γ` on `n` variables, derive `Γ ∧ Δ` on `n + k` variables via `ERDeriv Γ Δ`.
- `domRule`: from `Γ` on `n` variables and clause `C` on `n` variables, given an extension block
  `Δ` over `n; k`, a variable substitution `ω : Fin n → Fin (n + k)`, and two `ERDeriv`s:
  `(a)` `Γ ∧ Δ ∧ ¬C ⊢_ER Γ↾ω` and
  `(b)` `Γ ∧ Δ ∧ ¬C ∧ [x ≤_lex x↾ω] ⊢_ER ⊥`,
  derive `Γ ∧ C` on `n` variables! -/
inductive ERPLSStep : (Σ n : Nat, CNF n) → (Σ n : Nat, CNF n) → Type where
  | erRule {n k : Nat} (Γ : CNF n) (Δ : CNF (n + k)) (deriv : ERDeriv Γ Δ) :
      ERPLSStep ⟨n, Γ⟩ ⟨n + k, liftCNF k Γ ++ Δ⟩
  | domRule {n k : Nat} (Γ : CNF n) (C : Clause n) (Δ : ExtAxiomBlock n k)
      (ω : Fin n → Fin (n + k))
      (derivA : ERDeriv (k := 0) (liftCNF k Γ ++ Δ.clauses ++ liftCNF k (clauseNegCNF C))
        (liftCNF 0 (mapCNF ω Γ)))
      (derivB : ERDeriv (k := 0)
        (liftCNF (2 * n + 3) (liftCNF k Γ ++ Δ.clauses ++ liftCNF k (clauseNegCNF C)) ++
          substLexLeCNF ω)
        [[]]) :
      ERPLSStep ⟨n, Γ⟩ ⟨n, C :: Γ⟩

/-- Size of a single `ERPLSStep`, charging new variables, introduced clauses, and derivation steps. -/
def ERPLSStep.size {s₁ s₂ : Σ n : Nat, CNF n} : ERPLSStep s₁ s₂ → Nat
  | .erRule (k := k) _ Δ d => k + cnfSize Δ + d.size + 1
  | .domRule (k := k) _ C _ _ dA dB => k + C.length + dA.size + dB.size + 1

/-- **`Lemma 13` (`KT '24 §3.3` — Equisatisfiability of `ER-PLS` Steps):**
if `⟨n₂, Γ₂⟩` is derived from `⟨n₁, Γ₁⟩` by an `ERPLSStep`, then `Γ₁` is satisfiable iff `Γ₂` is
satisfiable. -/
theorem ERPLSStep.equisat {s₁ s₂ : Σ n : Nat, CNF n} (step : ERPLSStep s₁ s₂) :
    (∃ a : Assignment s₁.1, s₁.2.eval a = true) ↔ (∃ b : Assignment s₂.1, s₂.2.eval b = true) := by
  cases step with
  | erRule Γ Δ deriv =>
      constructor
      · rintro ⟨a, hΓ⟩
        obtain ⟨β, hβa, hΔ⟩ := deriv.sound hΓ
        refine ⟨β, ?_⟩
        rw [CNF.eval_eq_true_iff]
        intro c hc
        rcases List.mem_append.mp hc with h1 | h2
        · have hl : (liftCNF _ Γ).eval β = true := by
            rw [liftCNF_eval]; simpa [funext hβa] using hΓ
          exact (CNF.eval_eq_true_iff _ β).mp hl c h1
        · exact (CNF.eval_eq_true_iff _ β).mp hΔ c h2
      · rintro ⟨β, hsat⟩
        refine ⟨fun i => β (Fin.castAdd _ i), ?_⟩
        rw [← liftCNF_eval]
        rw [CNF.eval_eq_true_iff] at hsat ⊢
        intro c hc; exact hsat c (List.mem_append.mpr (Or.inl hc))
  | domRule Γ C Δ ω derivA derivB =>
      constructor
      · intro hsat
        -- Choose a lexicographically minimal satisfying assignment α of Γ (`KT '24 Prop 3 / Lem 13`).
        have hmin_ex : ∃ α : Assignment _, Γ.eval α = true ∧
            ∀ α' : Assignment _, Γ.eval α' = true → lexVal α ≤ lexVal α' := by
          obtain ⟨a₀, ha₀⟩ := hsat
          suffices h : ∀ B, ∀ α, Γ.eval α = true → lexVal α ≤ B →
              ∃ m, Γ.eval m = true ∧ ∀ α', Γ.eval α' = true → lexVal m ≤ lexVal α' from
            h (lexVal a₀) a₀ ha₀ (Nat.le_refl _)
          intro B; induction B with
          | zero =>
              intro α hα h0; exact ⟨α, hα, fun _ _ => by omega⟩
          | succ B ih =>
              intro α hα hle
              by_cases hlt : ∃ β, Γ.eval β = true ∧ lexVal β ≤ B
              · obtain ⟨β, hβ, hβle⟩ := hlt; exact ih β hβ hβle
              · refine ⟨α, hα, fun α' hα' => ?_⟩
                by_contra hgt
                exact hlt ⟨α', hα', by omega⟩
        obtain ⟨α, hαΓ, hαMin⟩ := hmin_ex
        refine ⟨α, ?_⟩
        cases hC : C.eval α with
        | true => simp only [CNF.eval, List.all_cons, hC, Bool.true_and]; exact hαΓ
        | false =>
            exfalso
            let β := Δ.extendAssign α
            have hβ_base : ∀ i, β (Fin.castAdd _ i) = α i := Δ.extendAssign_base α
            have hβ_prem : (liftCNF _ Γ ++ Δ.clauses ++ liftCNF _ (clauseNegCNF C)).eval β = true := by
              rw [CNF.eval_eq_true_iff]
              intro c hc
              rcases List.mem_append.mp hc with h12 | hneg
              · rcases List.mem_append.mp h12 with hΓc | hΔc
                · have hl : (liftCNF _ Γ).eval β = true := by
                    rw [liftCNF_eval]; simpa [funext hβ_base] using hαΓ
                  exact (CNF.eval_eq_true_iff _ β).mp hl c hΓc
                · exact (CNF.eval_eq_true_iff _ β).mp (Δ.extendAssign_sat α) c hΔc
              · have hl : (liftCNF _ (clauseNegCNF C)).eval β = true := by
                  rw [liftCNF_eval]; simp [funext hβ_base, hC]
                exact (CNF.eval_eq_true_iff _ β).mp hl c hneg
            obtain ⟨β', hβ'eq, hΓω⟩ := derivA.sound hβ_prem
            have hβ'_eq_β : (fun v => β' (Fin.castAdd 0 v)) = β := funext hβ'eq
            have hα'Γ : Γ.eval (fun i => β (ω i)) = true := by
              rw [liftCNF_eval, hβ'_eq_β, mapCNF_eval] at hΓω
              exact hΓω
            have hle : lexVal α ≤ lexVal (fun i => β (ω i)) := hαMin _ hα'Γ
            have hle' : lexVal (fun i => β (Fin.castAdd _ i)) ≤ lexVal (fun i => β (ω i)) := by
              simpa [funext hβ_base] using hle
            obtain ⟨γ, hγβ, hlex⟩ := (substLexLeCNF_sound_iff ω β).mpr hle'
            have hγ_prem :
                (liftCNF _ (liftCNF _ Γ ++ Δ.clauses ++ liftCNF _ (clauseNegCNF C)) ++
                  substLexLeCNF ω).eval γ = true := by
              rw [CNF.eval_eq_true_iff]
              intro c hc
              rcases List.mem_append.mp hc with h1 | h2
              · have hl : (liftCNF _ (liftCNF _ Γ ++ Δ.clauses ++ liftCNF _ (clauseNegCNF C))).eval γ = true := by
                  rw [liftCNF_eval]; simpa [funext hγβ] using hβ_prem
                exact (CNF.eval_eq_true_iff _ γ).mp hl c h1
              · exact (CNF.eval_eq_true_iff _ γ).mp hlex c h2
            have hunsat := derivB.sound_unsat γ
            rw [hγ_prem] at hunsat
            cases hunsat
      · rintro ⟨a, ha⟩
        simp only [CNF.eval, List.all_cons, Bool.and_eq_true] at ha
        exact ⟨a, by simpa [CNF.eval] using ha.2⟩

/-- Multi-step derivation chain in `ER-PLS`. -/
inductive ERPLSChain : (Σ n : Nat, CNF n) → (Σ n : Nat, CNF n) → Type where
  | nil (s : Σ n : Nat, CNF n) : ERPLSChain s s
  | cons {s₁ s₂ s₃ : Σ n : Nat, CNF n} (step : ERPLSStep s₁ s₂) (rest : ERPLSChain s₂ s₃) :
      ERPLSChain s₁ s₃

/-- Total size of an `ERPLSChain`. -/
def ERPLSChain.size {s₁ s₂ : Σ n : Nat, CNF n} : ERPLSChain s₁ s₂ → Nat
  | .nil _ => 1
  | .cons step rest => step.size + rest.size

/-- Equisatisfiability along any `ERPLSChain`. -/
theorem ERPLSChain.equisat {s₁ s₂ : Σ n : Nat, CNF n} (ch : ERPLSChain s₁ s₂) :
    (∃ a : Assignment s₁.1, s₁.2.eval a = true) ↔ (∃ b : Assignment s₂.1, s₂.2.eval b = true) := by
  induction ch with
  | nil _ => exact Iff.rfl
  | cons step _ ih => exact step.equisat.trans ih

/-- **Clausal `ER-PLS` Refutation (`KT '24 §3.3`):**
a chain of `ERPLSStep`s starting from `⟨n, Γ⟩` and reaching a formula containing the empty clause `[]`. -/
structure ERPLSRefutation {n : Nat} (Γ : CNF n) : Type where
  finalState : Σ m : Nat, CNF m
  chain : ERPLSChain ⟨n, Γ⟩ finalState
  hasBot : [] ∈ finalState.2

/-- Unconditional soundness of `ER-PLS` (`KT '24 Lemma 13`). -/
theorem erPLS_sound {n : Nat} {Γ : CNF n} (π : ERPLSRefutation Γ) : Γ.Unsatisfiable := by
  intro a
  cases hΓ : Γ.eval a with
  | false => rfl
  | true =>
      exfalso
      obtain ⟨b, hb⟩ := π.chain.equisat.mp ⟨a, hΓ⟩
      have hbot := (CNF.eval_eq_true_iff _ b).mp hb [] π.hasBot
      cases hbot

/-- Clausal `ER-PLS` proof system packaged as a `CNFProofSystem`. -/
def erPLSSystem : CNFProofSystem where
  Proof := fun cnf => ERPLSRefutation cnf
  size := fun π => π.chain.size
  sound := fun π => erPLS_sound π

/-! ## Section 4: `Proposition 26`, 2-Step `ER-PLS` Compiler, `ER ≤_p ER-PLS`, & `Theorem 18` -/

/-- Helper establishing validity of a `DAGResStep.weaken` step from index bounds and literal
containment. -/
theorem dagStep_valid_weaken {N : Nat} {Γ : CNF N} {prev : List (Clause N)}
    {i : Nat} {c : Clause N} (hi : i < prev.length)
    (hsub : ∀ l ∈ prev.getD i [], l ∈ c) :
    (DAGResStep.weaken i c).isValid Γ prev = true := by
  dsimp only [DAGResStep.isValid]
  rw [List.getElem?_eq_getElem hi, List.all_eq_true]
  intro l hl
  have hget : prev.getD i [] = prev[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact decide_eq_true (hsub l (hget ▸ hl))

/-- Helper establishing validity of a `DAGResStep.resolve` step from index bounds, pivot literals,
and literal containment. -/
theorem dagStep_valid_resolve {N : Nat} {Γ : CNF N} {prev : List (Clause N)}
    {v : Fin N} {iL iR : Nat} {c : Clause N}
    (hL : iL < prev.length) (hR : iR < prev.length)
    (hpos : ⟨v, true⟩ ∈ prev.getD iL []) (hneg : ⟨v, false⟩ ∈ prev.getD iR [])
    (hsubL : ∀ l ∈ prev.getD iL [], l ≠ ⟨v, true⟩ → l ∈ c)
    (hsubR : ∀ l ∈ prev.getD iR [], l ≠ ⟨v, false⟩ → l ∈ c) :
    (DAGResStep.resolve v iL iR c).isValid Γ prev = true := by
  dsimp only [DAGResStep.isValid]
  rw [List.getElem?_eq_getElem hL, List.getElem?_eq_getElem hR]
  have hgL : prev.getD iL [] = prev[iL] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hL, Option.getD_some]
  have hgR : prev.getD iR [] = prev[iR] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hR, Option.getD_some]
  rw [hgL] at hpos hsubL
  rw [hgR] at hneg hsubR
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true]
  refine ⟨⟨⟨hpos, hneg⟩, fun l hl => ?_⟩, fun l hl => ?_⟩
  · by_cases heq : l = ⟨v, true⟩
    · exact Or.inl heq
    · exact Or.inr (hsubL l hl heq)
  · by_cases heq : l = ⟨v, false⟩
    · exact Or.inl heq
    · exact Or.inr (hsubR l hl heq)

/-! ### `Proposition 26` (`KT '24 App A.3` — Satisfiability Evaluation Circuit `A(x) ⊢_ER [[Sat(A, x)]]`) -/

/-- Number of gate variables introduced by the clause-falsity chain for clause `c`. -/
def clauseNegGateCount {n : Nat} (c : Clause n) : Nat := c.length + 1

/-- Total number of gate variables in the Tseitin satisfiability evaluation circuit for `A : CNF n`:
one initial `true` accumulator plus `(c.length + 1) + 1` gates per clause `c ∈ A`. -/
def satCircuitLen {n : Nat} : CNF n → Nat
  | [] => 1
  | c :: rest => satCircuitLen rest + clauseNegGateCount c + 1

private theorem one_le_satCircuitLen {n : Nat} (A : CNF n) : 1 ≤ satCircuitLen A := by
  cases A <;> simp [satCircuitLen]

/-- Build the `c.length + 1` gate definitions computing `w_c ↔ ∧_{l ∈ c} ¬l` starting at variable
index `base`, inside ambient dimension `N` (`base + c.length < N`). -/
def clauseNegDefs {n N : Nat} (hn : n ≤ N) (base : Nat) :
    (c : Clause n) → base + c.length < N → List (ERExtKind N)
  | [], _ => [.constBit true]
  | l :: ls, hlt =>
      clauseNegDefs hn base ls (by simp at hlt; omega) ++
      [.andGate ⟨⟨l.var.val, by omega⟩, !l.sign⟩ ⟨⟨base + ls.length, by simp at hlt; omega⟩, true⟩]

private theorem clauseNegDefs_len {n N : Nat} (hn : n ≤ N) (base : Nat) :
    ∀ (c : Clause n) (hlt : base + c.length < N),
      (clauseNegDefs hn base c hlt).length = clauseNegGateCount c
  | [], _ => rfl
  | l :: ls, hlt => by
      dsimp only [clauseNegDefs, clauseNegGateCount]
      rw [List.length_append, List.length_singleton, clauseNegDefs_len hn base ls]
      dsimp only [clauseNegGateCount]; simp

private theorem extKindsValid_app {n k : Nat} (idx : Nat) (ds₁ ds₂ : List (ERExtKind (n + k))) :
    extKindsValid n k idx (ds₁ ++ ds₂) =
      (extKindsValid n k idx ds₁ && extKindsValid n k (idx + ds₁.length) ds₂) := by
  induction ds₁ generalizing idx with
  | nil => simp [extKindsValid]
  | cons d rest ih =>
      simp only [List.cons_append, extKindsValid, ih (idx + 1), List.length_cons, Bool.and_assoc]
      congr 2; congr 1; omega

private theorem clauseNegDefs_valid {n k : Nat} (idx : Nat) :
    ∀ (c : Clause n) (hlt : n + idx + c.length < n + k),
      extKindsValid n k idx (clauseNegDefs (by omega) (n + idx) c hlt) = true
  | [], _ => rfl
  | l :: ls, hlt => by
      dsimp only [clauseNegDefs]
      rw [extKindsValid_app, clauseNegDefs_valid idx ls, Bool.true_and, clauseNegDefs_len]
      simp only [extKindsValid, ERExtKind.varsBelow, Bool.and_true, Bool.and_eq_true, clauseNegGateCount]
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩

private theorem clauseNegDefs_eval {n k : Nat} (idx : Nat) (a : Assignment (n + k)) :
    ∀ (c : Clause n) (hlt : n + idx + c.length < n + k),
      (extKindsClauses n k idx (clauseNegDefs (by omega) (n + idx) c hlt)).eval a = true →
      a ⟨n + idx + c.length, hlt⟩ = !(c.eval (fun i => a (Fin.castAdd k i)))
  | [], hlt, hsat => by
      dsimp only [clauseNegDefs, extKindsClauses] at hsat
      have h0 : n + idx < n + k := by simp at hlt; omega
      simp only [h0, ↓reduceDIte, ERExtKind.clauses] at hsat
      simp [CNF.eval, Clause.eval, Lit.eval] at hsat
      simpa using hsat
  | l :: ls, hlt, hsat => by
      dsimp only [clauseNegDefs] at hsat
      have hsp := extKindsClauses_append (n := n) (k := k) idx
        (clauseNegDefs (by omega) (n + idx) ls (by simp at hlt; omega))
        [.andGate ⟨⟨l.var.val, by omega⟩, !l.sign⟩ ⟨⟨n + idx + ls.length, by simp at hlt; omega⟩, true⟩]
        (by rw [clauseNegDefs_len]; dsimp only [clauseNegGateCount]; simp at hlt; omega)
      rw [hsp, clauseNegDefs_len] at hsat
      have hboth :
          (extKindsClauses n k idx (clauseNegDefs (by omega) (n + idx) ls (by simp at hlt; omega))).eval a = true ∧
          (extKindsClauses n k (idx + clauseNegGateCount ls)
            [.andGate ⟨⟨l.var.val, by omega⟩, !l.sign⟩
              ⟨⟨n + idx + ls.length, by simp at hlt; omega⟩, true⟩]).eval a = true := by
        simpa [CNF.eval, List.all_append, Bool.and_eq_true] using hsat
      have ih := clauseNegDefs_eval idx a ls (by simp at hlt; omega) hboth.1
      have hlast := hboth.2
      have hlt_last : n + (idx + clauseNegGateCount ls) < n + k := by
        dsimp only [clauseNegGateCount]; simp at hlt; omega
      dsimp only [extKindsClauses] at hlast
      simp only [hlt_last, ↓reduceDIte, List.append_nil] at hlast
      rw [ERExtKind.clauses_eval_iff] at hlast
      have hfin : (⟨n + idx + (l :: ls).length, hlt⟩ : Fin (n + k)) =
          ⟨n + (idx + clauseNegGateCount ls), hlt_last⟩ := by
        apply Fin.ext; dsimp only [clauseNegGateCount]; simp; omega
      rw [hfin, hlast]
      simp only [ERExtKind.eval, Clause.eval_cons, Lit.eval]
      rw [ih]
      have hl_eq : a ⟨l.var.val, by omega⟩ = a (Fin.castAdd k l.var) := rfl
      rw [hl_eq]
      cases l.sign <;> cases a (Fin.castAdd k l.var) <;>
        cases Clause.eval ls (fun i => a (Fin.castAdd k i)) <;> rfl

/-- Constructive linear-size DAG Resolution derivation of `[⟨w_c, false⟩]` (`¬w_c`) from
`liftClause k c` and the extension clauses of `clauseNegDefs`. -/
private theorem dagRes_clauseNeg_linear {n k : Nat} (idx : Nat) (c : Clause n)
    (hlt : n + idx + c.length < n + k) (F : CNF (n + k)) (hc : liftClause k c ∈ F)
    (hcl : ∀ cl ∈ extKindsClauses n k idx (clauseNegDefs (by omega) (n + idx) c hlt), cl ∈ F) :
    ∃ d : DAGResDeriv F [[⟨⟨n + idx + c.length, hlt⟩, false⟩]],
      d.steps.length ≤ 9 * c.length + 3 := by
  let wTop : Fin (n + k) := ⟨n + idx + c.length, hlt⟩
  have hElim : ∀ (ls : Clause n) (hl : n + idx + ls.length < n + k) (hle : ls.length ≤ c.length)
      (G : CNF (n + k)),
      (∀ cl ∈ extKindsClauses n k idx (clauseNegDefs (by omega) (n + idx) ls hl), cl ∈ G) →
      (liftClause k ls ++ [⟨wTop, false⟩]) ∈ G →
      (ls.length < c.length → [⟨wTop, false⟩, ⟨⟨n + idx + ls.length, hl⟩, true⟩] ∈ G) →
      ∃ d : DAGResDeriv G [[⟨wTop, false⟩]], d.steps.length ≤ 9 * ls.length + 1 := by
    intro ls; induction ls with
    | nil =>
        intro hl _ G _ hmem _
        refine ⟨DAGResDeriv.ofSubset (fun cl h => by
          simp only [List.mem_singleton] at h; subst h; simpa [liftClause] using hmem),
          by simp [DAGResDeriv.ofSubset]⟩
    | cons l rest ih =>
        intro hl hle G hclG hmem hlink
        have hl_r : n + idx + rest.length < n + k := by simp at hl; omega
        let wCur : Fin (n + k) := ⟨n + idx + (l :: rest).length, hl⟩
        let wPrev : Fin (n + k) := ⟨n + idx + rest.length, hl_r⟩
        let lL : Lit (n + k) := ⟨Fin.castAdd k l.var, l.sign⟩
        have hlt_g : n + (idx + clauseNegGateCount rest) < n + k := by
          dsimp only [clauseNegGateCount]; simp at hl; omega
        have hw_eq : (⟨n + (idx + clauseNegGateCount rest), hlt_g⟩ : Fin (n + k)) = wCur := by
          apply Fin.ext; dsimp only [wCur, clauseNegGateCount]; simp; omega
        have hsp := extKindsClauses_append (n := n) (k := k) idx
          (clauseNegDefs (by omega) (n + idx) rest hl_r)
          [.andGate ⟨⟨l.var.val, by omega⟩, !l.sign⟩ ⟨wPrev, true⟩]
          (by rw [clauseNegDefs_len]; dsimp only [clauseNegGateCount]; simp at hl; omega)
        have hcl_sp : ∀ cl ∈ extKindsClauses n k idx (clauseNegDefs (by omega) (n + idx) rest hl_r) ++
            extKindsClauses n k (idx + clauseNegGateCount rest)
              [.andGate ⟨⟨l.var.val, by omega⟩, !l.sign⟩ ⟨wPrev, true⟩], cl ∈ G := by
          intro cl hm; apply hclG; dsimp only [clauseNegDefs]; rw [hsp, clauseNegDefs_len]; exact hm
        have hmem_l : [⟨wCur, false⟩, lL.neg] ∈ G := by
          apply hcl_sp; refine List.mem_append.mpr (Or.inr ?_)
          dsimp only [extKindsClauses]; simp only [hlt_g, ↓reduceDIte, List.append_nil, hw_eq]
          have : (⟨⟨l.var.val, by omega⟩, !l.sign⟩ : Lit (n + k)) = lL.neg := rfl
          rw [this]; simp [ERExtKind.clauses]
        have hmem_p : [⟨wCur, false⟩, ⟨wPrev, true⟩] ∈ G := by
          apply hcl_sp; refine List.mem_append.mpr (Or.inr ?_)
          dsimp only [extKindsClauses]; simp only [hlt_g, ↓reduceDIte, List.append_nil, hw_eq]
          simp [ERExtKind.clauses]
        have hStep : ∃ d1 : DAGResDeriv G [liftClause k rest ++ [⟨wTop, false⟩],
            [⟨wTop, false⟩, ⟨wPrev, true⟩]], d1.steps.length ≤ 9 := by
          have hpair : ∃ dp : DAGResDeriv G [[⟨wTop, false⟩, lL.neg], [⟨wTop, false⟩, ⟨wPrev, true⟩]],
              dp.steps.length ≤ 5 := by
            by_cases htop : (l :: rest).length < c.length
            · have hlk := hlink htop
              refine ⟨{
                steps := [.axiomClause [⟨wTop, false⟩, ⟨wCur, true⟩],
                          .axiomClause [⟨wCur, false⟩, lL.neg],
                          .resolve wCur 0 1 [⟨wTop, false⟩, lL.neg],
                          .axiomClause [⟨wCur, false⟩, ⟨wPrev, true⟩],
                          .resolve wCur 0 3 [⟨wTop, false⟩, ⟨wPrev, true⟩]]
                valid := by
                  simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
                  refine ⟨decide_eq_true hlk, decide_eq_true hmem_l,
                    dagStep_valid_resolve (v := wCur) (iL := 0) (iR := 1) (by simp) (by simp)
                      (by simp) (by simp)
                      (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)
                      (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all),
                    decide_eq_true hmem_p,
                    dagStep_valid_resolve (v := wCur) (iL := 0) (iR := 3) (by simp) (by simp)
                      (by simp) (by simp)
                      (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)
                      (fun x hx hne => by simp at hx; rcases hx with rfl | rfl <;> simp_all)⟩
                targets := [2, 4], targets_len := rfl
                targets_ok := fun t ht => match t with
                  | 0 => ⟨by simp, rfl⟩ | 1 => ⟨by simp, rfl⟩ | t + 2 => by simp at ht }, by simp⟩
            · have hwtop : wCur = wTop := Fin.ext (by dsimp only [wCur, wTop]; omega)
              rw [hwtop] at hmem_l hmem_p
              exact ⟨DAGResDeriv.ofSubset (fun x hx => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
                rcases hx with rfl | rfl <;> assumption), by simp [DAGResDeriv.ofSubset]⟩
          obtain ⟨dp, hdp⟩ := hpair
          let m := dp.steps.length
          let iLneg := dp.targets.getD 0 0
          let iPrev := dp.targets.getD 1 0
          have ht0 := dp.targets_ok 0 (by simp)
          have ht1 := dp.targets_ok 1 (by simp)
          have hlen_cl : (dagResClauses dp.steps).length = m := by simp [m, dagResClauses]
          let wNegLit : Lit (n + k) := ⟨wTop, false⟩
          let resC : Clause (n + k) :=
            (liftClause k (l :: rest) ++ [wNegLit]).filter (fun x => decide (x ≠ lL)) ++ [wNegLit]
          let dExt : DAGResDeriv G [liftClause k rest ++ [wNegLit], [wNegLit, ⟨wPrev, true⟩]] :=
            { steps := dp.steps ++
                [ .axiomClause (liftClause k (l :: rest) ++ [wNegLit])
                , .resolve lL.var (if l.sign then m else iLneg) (if l.sign then iLneg else m) resC
                , .weaken (m + 1) (liftClause k rest ++ [wNegLit]) ]
              valid := by
                rw [dagStepsValid_append, dp.valid, Bool.true_and, List.nil_append]
                have hgetLneg : (dagResClauses dp.steps ++ [liftClause k (l :: rest) ++ [wNegLit]]).getD
                    iLneg [] = [wNegLit, lL.neg] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_cl]; exact ht0.1),
                    ← List.getD_eq_getElem?_getD]; exact ht0.2
                have hgetM : (dagResClauses dp.steps ++ [liftClause k (l :: rest) ++ [wNegLit]]).getD
                    m [] = liftClause k (l :: rest) ++ [wNegLit] := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_cl]),
                    hlen_cl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                have hgetRes : (dagResClauses dp.steps ++ [liftClause k (l :: rest) ++ [wNegLit], resC]).getD
                    (m + 1) [] = resC := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_cl]; omega),
                    hlen_cl, Nat.add_sub_cancel_left]; rfl
                have hlen1 :
                    (dagResClauses dp.steps ++ [liftClause k (l :: rest) ++ [wNegLit]]).length =
                      m + 1 := by
                  rw [List.length_append, hlen_cl]; rfl
                have hlen2 : (dagResClauses dp.steps ++ [liftClause k (l :: rest) ++ [wNegLit], resC]).length =
                    m + 2 := by rw [List.length_append, hlen_cl]; rfl
                simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true,
                  List.append_assoc, List.cons_append, List.nil_append]
                refine ⟨decide_eq_true hmem, ?_, ?_⟩
                · cases hs : l.sign with
                  | true =>
                      simp only [↓reduceIte]
                      exact dagStep_valid_resolve (v := lL.var) (by rw [hlen1]; omega)
                        (by rw [hlen1]; exact Nat.lt_succ_of_lt ht0.1)
                        (by rw [hgetM]; simp only [liftClause, liftLit, List.map_cons, List.cons_append, List.mem_cons]
                            exact Or.inl (by rcases l with ⟨lv, ls⟩; dsimp only [lL] at hs ⊢; subst hs; rfl))
                        (by rw [hgetLneg]; simp [lL, Lit.neg, hs])
                        (fun x hx hne => by
                          rw [hgetM] at hx
                          exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr
                            ⟨hx, decide_eq_true (by simpa [lL, hs] using hne)⟩)))
                        (fun x hx hne => by
                          rw [hgetLneg] at hx; simp at hx
                          rcases hx with rfl | rfl
                          · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
                          · exact False.elim (hne (by simp [lL, Lit.neg, hs])))
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      exact dagStep_valid_resolve (v := lL.var)
                        (by rw [hlen1]; exact Nat.lt_succ_of_lt ht0.1) (by rw [hlen1]; omega)
                        (by rw [hgetLneg]; simp [lL, Lit.neg, hs])
                        (by rw [hgetM]; simp only [liftClause, liftLit, List.map_cons, List.cons_append, List.mem_cons]
                            exact Or.inl (by rcases l with ⟨lv, ls⟩; dsimp only [lL] at hs ⊢; subst hs; rfl))
                        (fun x hx hne => by
                          rw [hgetLneg] at hx; simp at hx
                          rcases hx with rfl | rfl
                          · exact List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))
                          · exact False.elim (hne (by simp [lL, Lit.neg, hs])))
                        (fun x hx hne => by
                          rw [hgetM] at hx
                          exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr
                            ⟨hx, decide_eq_true (by simpa [lL, hs] using hne)⟩)))
                · exact dagStep_valid_weaken (by rw [hlen2]; omega) (fun x hx => by
                    rw [hgetRes] at hx
                    simp only [resC, List.mem_append, List.mem_filter,
                      decide_eq_true_eq, liftClause, List.map_cons, List.cons_append, List.mem_cons] at hx ⊢
                    rcases hx with ⟨hmemx, hne⟩ | hlast
                    · rcases hmemx with rfl | h1 | h2
                      · exact False.elim (hne rfl)
                      · exact Or.inl h1
                      · rcases h2 with rfl | hnil
                        · exact Or.inr (Or.inl rfl)
                        · cases hnil
                    · rcases hlast with rfl | hnil
                      · exact Or.inr (Or.inl rfl)
                      · cases hnil)
              targets := [m + 2, iPrev]
              targets_len := rfl
              targets_ok := fun t ht => match t with
                | 0 => ⟨by simp [m], by
                    dsimp only [dagResClauses, List.getD, List.getElem?_cons_zero, Option.getD_some]
                    rw [List.map_append,
                      List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_add_right dp.steps.length 2),
                      List.length_map]; dsimp only [m]; rw [Nat.add_sub_cancel_left]; rfl⟩
                | 1 => ⟨by simp [m]; omega, by
                    dsimp only [dagResClauses]
                    rw [List.map_append, List.getD_eq_getElem?_getD,
                      List.getElem?_append_left (by rw [List.length_map]; exact ht1.1),
                      ← List.getD_eq_getElem?_getD]; exact ht1.2⟩
                | t + 2 => by simp at ht }
          exact ⟨dExt, by simp [dExt, m]; omega⟩
        obtain ⟨d1, hd1⟩ := hStep
        let G' := G ++ [liftClause k rest ++ [⟨wTop, false⟩], [⟨wTop, false⟩, ⟨wPrev, true⟩]]
        obtain ⟨d2, hd2⟩ := ih hl_r (by simp only [List.length_cons] at hle; omega) G'
          (fun cl hm => List.mem_append.mpr (Or.inl (hcl_sp cl (List.mem_append.mpr (Or.inl hm)))))
          (List.mem_append.mpr (Or.inr List.mem_cons_self))
          (fun _ => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ List.mem_cons_self)))
        let m1 := d1.steps.length
        let trStep : DAGResStep (n + k) → DAGResStep (n + k)
          | .axiomClause cl =>
              if cl = liftClause k rest ++ [⟨wTop, false⟩] then .weaken (d1.targets.getD 0 0) cl
              else if cl = [⟨wTop, false⟩, ⟨wPrev, true⟩] then .weaken (d1.targets.getD 1 0) cl
              else .axiomClause cl
          | .weaken i cl => .weaken (i + m1) cl
          | .resolve v iL iR cl => .resolve v (iL + m1) (iR + m1) cl
        have htr_cl_one : ∀ s : DAGResStep (n + k), (trStep s).clause = s.clause := by
          intro s; cases s with
          | axiomClause cl =>
              dsimp only [trStep]
              by_cases h0 : cl = liftClause k rest ++ [⟨wTop, false⟩]
              · simp only [h0, ↓reduceIte, DAGResStep.clause]
              · simp only [h0, ↓reduceIte]
                by_cases h1 : cl = [⟨wTop, false⟩, ⟨wPrev, true⟩] <;> simp only [h1, ↓reduceIte, DAGResStep.clause]
          | weaken _ _ => rfl
          | resolve _ _ _ _ => rfl
        have htr_cl : ∀ ss, dagResClauses (ss.map trStep) = dagResClauses ss := by
          intro ss; induction ss with
          | nil => rfl
          | cons s sr ihs =>
              simp only [List.map_cons, dagResClauses] at ihs ⊢
              rw [ihs, htr_cl_one s]
        have htr_val : ∀ (prev : List (Clause (n + k))) (ss : List (DAGResStep (n + k))),
            dagStepsValid G' prev ss = true →
            dagStepsValid G (dagResClauses d1.steps ++ prev) (ss.map trStep) = true := by
          intro prev ss; induction ss generalizing prev with
          | nil => intro _; rfl
          | cons s sr ihs =>
              intro hv; simp only [dagStepsValid, Bool.and_eq_true] at hv
              simp only [List.map_cons, dagStepsValid, Bool.and_eq_true, htr_cl_one s]
              refine ⟨?_, by rw [List.append_assoc]; exact ihs (prev ++ [s.clause]) hv.2⟩
              have hlen1 : (dagResClauses d1.steps).length = m1 := by simp [m1, dagResClauses]
              cases s with
              | axiomClause cl =>
                  have hmem' : cl ∈ G' := of_decide_eq_true hv.1
                  dsimp only [trStep]
                  by_cases h0 : cl = liftClause k rest ++ [⟨wTop, false⟩]
                  · simp only [h0, ↓reduceIte]
                    have ht0 := d1.targets_ok 0 (by simp)
                    refine dagStep_valid_weaken (by rw [List.length_append, hlen1]; omega) (fun x hx => ?_)
                    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen1]; exact ht0.1),
                      ← List.getD_eq_getElem?_getD, ht0.2] at hx; exact hx
                  · simp only [h0, ↓reduceIte]
                    by_cases h1 : cl = [⟨wTop, false⟩, ⟨wPrev, true⟩]
                    · simp only [h1, ↓reduceIte]
                      have ht1 := d1.targets_ok 1 (by simp)
                      refine dagStep_valid_weaken (by rw [List.length_append, hlen1]; omega) (fun x hx => ?_)
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen1]; exact ht1.1),
                        ← List.getD_eq_getElem?_getD, ht1.2] at hx; exact hx
                    · simp only [h1, ↓reduceIte, DAGResStep.isValid, decide_eq_true_eq]
                      rcases List.mem_append.mp hmem' with hG | hnew
                      · exact hG
                      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hnew
                        rcases hnew with rfl | rfl
                        · exact False.elim (h0 rfl)
                        · exact False.elim (h1 rfl)
              | weaken i cl =>
                  dsimp only [trStep, DAGResStep.isValid] at hv ⊢
                  rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1, Nat.add_sub_cancel]
                  exact hv.1
              | resolve v iL iR cl =>
                  dsimp only [trStep, DAGResStep.isValid] at hv ⊢
                  rw [List.getElem?_append_right (by rw [hlen1]; omega),
                      List.getElem?_append_right (by rw [hlen1]; omega),
                      hlen1, Nat.add_sub_cancel, Nat.add_sub_cancel]
                  exact hv.1
        refine ⟨{
          steps := d1.steps ++ d2.steps.map trStep
          valid := by
            rw [dagStepsValid_append, d1.valid, Bool.true_and, List.nil_append]
            simpa using htr_val [] d2.steps d2.valid
          targets := [d2.targets.getD 0 0 + m1]
          targets_len := rfl
          targets_ok := fun t ht => match t with
            | 0 => by
                have ht2 := d2.targets_ok 0 (by simp)
                have hlen1 : (dagResClauses d1.steps).length = m1 := by simp [m1, dagResClauses]
                refine ⟨by
                    have hlt2 : d2.targets.getD 0 0 < d2.steps.length := ht2.1
                    rw [List.getD_eq_getElem?_getD] at hlt2
                    dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
                    rw [List.length_append, List.length_map]; dsimp only [m1]; omega, ?_⟩
                dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
                rw [dagResClauses, List.map_append, ← dagResClauses, ← dagResClauses, htr_cl,
                  List.getElem?_append_right (by rw [hlen1]; exact Nat.le_add_left m1 _),
                  hlen1, Nat.add_sub_cancel, ← List.getD_eq_getElem?_getD]
                exact ht2.2
            | t + 1 => by simp at ht }, by
              simp only [List.length_append, List.length_map, List.length_cons]
              omega⟩
  let F0 := F ++ [liftClause k c ++ [⟨wTop, false⟩]]
  obtain ⟨dRun, hdRun⟩ := hElim c hlt (Nat.le_refl _) F0
    (fun cl hm => List.mem_append.mpr (Or.inl (hcl cl hm)))
    (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))
    (fun h => False.elim (Nat.lt_irrefl _ h))
  let tr0 : DAGResStep (n + k) → DAGResStep (n + k)
    | .axiomClause cl =>
        if cl = liftClause k c ++ [⟨wTop, false⟩] then .weaken 1 cl else .axiomClause cl
    | .weaken i cl => .weaken (i + 2) cl
    | .resolve v iL iR cl => .resolve v (iL + 2) (iR + 2) cl
  let p0 : List (DAGResStep (n + k)) :=
    [.axiomClause (liftClause k c), .weaken 0 (liftClause k c ++ [⟨wTop, false⟩])]
  have hp0_val : dagStepsValid F [] p0 = true := by
    simp only [p0, dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
    exact ⟨decide_eq_true hc, dagStep_valid_weaken (by simp) (fun x hx => List.mem_append.mpr (Or.inl hx))⟩
  have htr0_one : ∀ s : DAGResStep (n + k), (tr0 s).clause = s.clause := by
    intro s; cases s with
    | axiomClause cl =>
        dsimp only [tr0]
        by_cases h : cl = liftClause k c ++ [⟨wTop, false⟩] <;> simp only [h, ↓reduceIte, DAGResStep.clause]
    | weaken _ _ => rfl | resolve _ _ _ _ => rfl
  have htr0_cl : ∀ ss, dagResClauses (ss.map tr0) = dagResClauses ss := by
    intro ss; induction ss with
    | nil => rfl
    | cons s sr ihs =>
        simp only [List.map_cons, dagResClauses] at ihs ⊢
        rw [ihs, htr0_one s]
  have htr0_val : ∀ (prev : List (Clause (n + k))) (ss : List (DAGResStep (n + k))),
      dagStepsValid F0 prev ss = true →
      dagStepsValid F (dagResClauses p0 ++ prev) (ss.map tr0) = true := by
    intro prev ss; induction ss generalizing prev with
    | nil => intro _; rfl
    | cons s sr ihs =>
        intro hv; simp only [dagStepsValid, Bool.and_eq_true] at hv
        simp only [List.map_cons, dagStepsValid, Bool.and_eq_true, htr0_one s]
        refine ⟨?_, by rw [List.append_assoc]; exact ihs (prev ++ [s.clause]) hv.2⟩
        cases s with
        | axiomClause cl =>
            have hmem' : cl ∈ F0 := of_decide_eq_true hv.1
            dsimp only [tr0]
            by_cases h0 : cl = liftClause k c ++ [⟨wTop, false⟩]
            · simp only [h0, ↓reduceIte]
              exact dagStep_valid_weaken (by simp [p0, dagResClauses])
                (fun x hx => by simpa [p0, dagResClauses, DAGResStep.clause] using hx)
            · simp only [h0, ↓reduceIte, DAGResStep.isValid, decide_eq_true_eq]
              rcases List.mem_append.mp hmem' with hF | hnew
              · exact hF
              · exact False.elim (h0 (List.mem_singleton.mp hnew))
        | weaken i cl =>
            dsimp only [tr0, DAGResStep.isValid] at hv ⊢
            rw [List.getElem?_append_right (by simp [p0, dagResClauses])]
            simpa [p0, dagResClauses] using hv.1
        | resolve v iL iR cl =>
            dsimp only [tr0, DAGResStep.isValid] at hv ⊢
            rw [List.getElem?_append_right (by simp [p0, dagResClauses]),
                List.getElem?_append_right (by simp [p0, dagResClauses])]
            simpa [p0, dagResClauses] using hv.1
  refine ⟨{
    steps := p0 ++ dRun.steps.map tr0
    valid := by
      rw [dagStepsValid_append, hp0_val, Bool.true_and, List.nil_append]
      simpa using htr0_val [] dRun.steps dRun.valid
    targets := [dRun.targets.getD 0 0 + 2]
    targets_len := rfl
    targets_ok := fun t ht => match t with
      | 0 => by
          have ht0 := dRun.targets_ok 0 (by simp)
          refine ⟨by
              have hlt0 : dRun.targets.getD 0 0 < dRun.steps.length := ht0.1
              rw [List.getD_eq_getElem?_getD] at hlt0
              dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
              rw [List.length_append, List.length_map]; dsimp only [p0]; simp; omega, ?_⟩
          have hlen0 : (dagResClauses p0).length = 2 := rfl
          dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]
          rw [dagResClauses, List.map_append, ← dagResClauses, ← dagResClauses, htr0_cl,
            List.getElem?_append_right (by rw [hlen0]; exact Nat.le_add_left 2 _),
            hlen0, Nat.add_sub_cancel, ← List.getD_eq_getElem?_getD]
          exact ht0.2
      | t + 1 => by simp at ht }, by
        have hp0len : p0.length = 2 := rfl
        rw [List.length_append, List.length_map, hp0len]; omega⟩

/-- Build all gate definitions for the Tseitin satisfiability evaluation circuit of `A : CNF n`
inside `N` variables (`n + satCircuitLen A ≤ N`). -/
def satCircuitDefsAux {n N : Nat} (hn : n ≤ N) :
    (A : CNF n) → n + satCircuitLen A ≤ N → List (ERExtKind N)
  | [], _ => [.constBit true]
  | c :: rest, hlt =>
      let prevLen := satCircuitLen rest
      let base := n + prevLen
      satCircuitDefsAux hn rest (by dsimp only [satCircuitLen] at hlt; omega) ++
      clauseNegDefs hn base c (by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega) ++
      [.andGate ⟨⟨base + c.length, by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega⟩, false⟩
                ⟨⟨n + prevLen - 1, by
                  have := one_le_satCircuitLen rest
                  dsimp only [satCircuitLen] at hlt; omega⟩, true⟩]

private theorem satCircuitDefsAux_len {n N : Nat} (hn : n ≤ N) :
    ∀ (A : CNF n) (hlt : n + satCircuitLen A ≤ N),
      (satCircuitDefsAux hn A hlt).length = satCircuitLen A
  | [], _ => rfl
  | c :: rest, hlt => by
      dsimp only [satCircuitDefsAux, satCircuitLen]
      rw [List.length_append, List.length_append, List.length_singleton,
        satCircuitDefsAux_len hn rest, clauseNegDefs_len]

private theorem satCircuitDefsAux_valid {n k : Nat} :
    ∀ (A : CNF n) (hlt : n + satCircuitLen A ≤ n + k),
      extKindsValid n k 0 (satCircuitDefsAux (by omega) A hlt) = true
  | [], _ => rfl
  | c :: rest, hlt => by
      dsimp only [satCircuitDefsAux]
      rw [extKindsValid_app, extKindsValid_app, satCircuitDefsAux_valid rest, Bool.true_and,
        satCircuitDefsAux_len, Nat.zero_add, clauseNegDefs_valid, Bool.true_and,
        List.length_append, satCircuitDefsAux_len, clauseNegDefs_len]
      simp only [extKindsValid, ERExtKind.varsBelow, Bool.and_true, Bool.and_eq_true, clauseNegGateCount]
      have := one_le_satCircuitLen rest
      exact ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩

/-- The `ExtAxiomBlock` for the Tseitin satisfiability evaluation circuit `[[Sat(A, x)]]`. -/
def satCircuitBlock {n : Nat} (A : CNF n) : ExtAxiomBlock n (satCircuitLen A) where
  defs := satCircuitDefsAux (by omega) A (Nat.le_refl _)
  defs_len := satCircuitDefsAux_len (by omega) A (Nat.le_refl _)
  valid := satCircuitDefsAux_valid A (Nat.le_refl _)

/-- Output variable of `satCircuitBlock A` (the final accumulator bit). -/
def satCircuitOut {n : Nat} (A : CNF n) : Fin (n + satCircuitLen A) :=
  ⟨n + satCircuitLen A - 1, by have := one_le_satCircuitLen A; omega⟩

/-- Semantic correctness of `satCircuitBlock A`: extending `a : Assignment n` across
`satCircuitBlock A` sets `satCircuitOut A` to `A.eval a`. -/
theorem satCircuitBlock_eval {n : Nat} (A : CNF n) (a : Assignment n) :
    (satCircuitBlock A).extendAssign a (satCircuitOut A) = A.eval a := by
  have hgo : ∀ (B : CNF n) (hlt : n + satCircuitLen B ≤ n + satCircuitLen A)
      (β : Assignment (n + satCircuitLen A)),
      (extKindsClauses n (satCircuitLen A) 0 (satCircuitDefsAux (by omega) B hlt)).eval β = true →
      β ⟨n + satCircuitLen B - 1, by have := one_le_satCircuitLen B; omega⟩ =
        B.eval (fun i => β (Fin.castAdd (satCircuitLen A) i)) := by
    intro B; induction B with
    | nil =>
        intro hlt β hsat
        dsimp only [satCircuitDefsAux, extKindsClauses, satCircuitLen] at hsat ⊢
        have h0 : n + 0 < n + satCircuitLen A := by simp [satCircuitLen] at hlt; omega
        simp only [h0, ↓reduceDIte, ERExtKind.clauses] at hsat
        simp [CNF.eval, Clause.eval, Lit.eval] at hsat
        have hfin : (⟨n + 1 - 1, by omega⟩ : Fin (n + satCircuitLen A)) = ⟨n + 0, h0⟩ := by
          apply Fin.ext; dsimp only; omega
        rw [hfin]; exact hsat
    | cons c rest ih =>
        intro hlt β hsat
        dsimp only [satCircuitDefsAux] at hsat
        have hsp1 := extKindsClauses_append (n := n) (k := satCircuitLen A) 0
          (satCircuitDefsAux (by omega) rest (by dsimp only [satCircuitLen] at hlt; omega) ++
            clauseNegDefs (by omega) (n + satCircuitLen rest) c
              (by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega))
          [.andGate ⟨⟨n + satCircuitLen rest + c.length,
              by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega⟩, false⟩
            ⟨⟨n + satCircuitLen rest - 1,
              by have := one_le_satCircuitLen rest; dsimp only [satCircuitLen] at hlt; omega⟩, true⟩]
          (by rw [List.length_append, satCircuitDefsAux_len, clauseNegDefs_len]
              dsimp only [satCircuitLen, clauseNegGateCount] at hlt ⊢; omega)
        have hsp2 := extKindsClauses_append (n := n) (k := satCircuitLen A) 0
          (satCircuitDefsAux (by omega) rest (by dsimp only [satCircuitLen] at hlt; omega))
          (clauseNegDefs (by omega) (n + satCircuitLen rest) c
            (by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega))
          (by rw [satCircuitDefsAux_len]; dsimp only [satCircuitLen] at hlt; omega)
        rw [hsp1, hsp2, List.length_append, satCircuitDefsAux_len, clauseNegDefs_len,
          Nat.zero_add, Nat.zero_add] at hsat
        have h3 : (extKindsClauses n (satCircuitLen A) 0
              (satCircuitDefsAux (by omega) rest (by dsimp only [satCircuitLen] at hlt; omega))).eval β = true ∧
            (extKindsClauses n (satCircuitLen A) (satCircuitLen rest)
              (clauseNegDefs (by omega) (n + satCircuitLen rest) c
                (by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega))).eval β = true ∧
            (extKindsClauses n (satCircuitLen A) (satCircuitLen rest + clauseNegGateCount c)
              [.andGate ⟨⟨n + satCircuitLen rest + c.length,
                  by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega⟩, false⟩
                ⟨⟨n + satCircuitLen rest - 1,
                  by have := one_le_satCircuitLen rest; dsimp only [satCircuitLen] at hlt; omega⟩,
                  true⟩]).eval β = true := by
          simpa [CNF.eval, List.all_append, Bool.and_eq_true, and_assoc] using hsat
        have hrest := ih (by dsimp only [satCircuitLen] at hlt; omega) β h3.1
        have hc := clauseNegDefs_eval (satCircuitLen rest) β c
          (by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega) h3.2.1
        have hlast := h3.2.2
        have hlt_l : n + (satCircuitLen rest + clauseNegGateCount c) < n + satCircuitLen A := by
          dsimp only [satCircuitLen] at hlt; omega
        dsimp only [extKindsClauses] at hlast
        simp only [hlt_l, ↓reduceDIte, List.append_nil] at hlast
        rw [ERExtKind.clauses_eval_iff] at hlast
        have hfin : (⟨n + satCircuitLen (c :: rest) - 1, by have := one_le_satCircuitLen (c :: rest); omega⟩ :
            Fin (n + satCircuitLen A)) = ⟨n + (satCircuitLen rest + clauseNegGateCount c), hlt_l⟩ := by
          apply Fin.ext; dsimp only [satCircuitLen]; omega
        rw [hfin, hlast]
        dsimp only [ERExtKind.eval, Lit.eval]
        rw [hc, hrest]
        have hcnf_cons : CNF.eval (c :: rest) (fun i => β (Fin.castAdd (satCircuitLen A) i)) =
            (Clause.eval c (fun i => β (Fin.castAdd (satCircuitLen A) i)) &&
             CNF.eval rest (fun i => β (Fin.castAdd (satCircuitLen A) i))) := rfl
        rw [hcnf_cons]
        cases Clause.eval c (fun i => β (Fin.castAdd (satCircuitLen A) i)) <;>
          cases CNF.eval rest (fun i => β (Fin.castAdd (satCircuitLen A) i)) <;> rfl
  have hsat := (satCircuitBlock A).extendAssign_sat a
  have h := hgo A (Nat.le_refl _) ((satCircuitBlock A).extendAssign a) hsat
  have hbase : (fun i => (satCircuitBlock A).extendAssign a (Fin.castAdd (satCircuitLen A) i)) = a :=
    funext ((satCircuitBlock A).extendAssign_base a)
  rw [hbase] at h
  exact h

/-- **`Proposition 26` (`KT '24 App A.3` — Satisfiability Evaluation Circuit Derivation):**
for every CNF `A` on `n` variables, there is a linear-size ER derivation `A(x) ⊢_ER [[Sat(A, x)]]`
deriving the positive unit clause of `satCircuitOut A` in `O(cnfSize A + A.length + 1)` steps. -/
theorem erDeriv_cnf_to_satCircuit {n : Nat} (A : CNF n) :
    ∃ π : ERDeriv (k := 1) A [[⟨Fin.last n, true⟩]],
      π.extCount = satCircuitLen A ∧
      π.size ≤ 10 * cnfSize A + 12 * A.length + 12 := by
  let K := satCircuitLen A
  let prem : CNF (n + K) := liftCNF K A ++ (satCircuitBlock A).clauses
  have hgo : ∀ (B : CNF n) (hlt : n + satCircuitLen B ≤ n + K),
      (∀ c ∈ B, c ∈ A) →
      (∀ cl ∈ extKindsClauses n K 0 (satCircuitDefsAux (by omega) B hlt), cl ∈ prem) →
      ∃ d : DAGResDeriv prem [[⟨⟨n + satCircuitLen B - 1, by have := one_le_satCircuitLen B; omega⟩, true⟩]],
        d.steps.length ≤ 9 * cnfSize B + 10 * B.length + 2 := by
    intro B; induction B with
    | nil =>
        intro hlt _ hcl
        have h0 : n + 0 < n + K := by simp [satCircuitLen] at hlt; omega
        have hmem : [⟨⟨n + satCircuitLen ([] : CNF n) - 1, by omega⟩, true⟩] ∈ prem := by
          apply hcl; dsimp only [satCircuitDefsAux, extKindsClauses]
          simp only [h0, ↓reduceDIte, List.append_nil, ERExtKind.clauses]
          have hfin : (⟨n + satCircuitLen ([] : CNF n) - 1, by omega⟩ : Fin (n + K)) = ⟨n + 0, h0⟩ := by
            apply Fin.ext; dsimp only [satCircuitLen]; omega
          rw [hfin]; exact List.mem_singleton.mpr rfl
        exact ⟨DAGResDeriv.ofSubset (fun cl h => by
          simp only [List.mem_singleton] at h; subst h; exact hmem), by simp [DAGResDeriv.ofSubset]⟩
    | cons c rest ih =>
        intro hlt hsubB hcl
        have hsp1 := extKindsClauses_append (n := n) (k := K) 0
          (satCircuitDefsAux (by omega) rest (by dsimp only [satCircuitLen] at hlt; omega) ++
            clauseNegDefs (by omega) (n + satCircuitLen rest) c
              (by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega))
          [.andGate ⟨⟨n + satCircuitLen rest + c.length,
              by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega⟩, false⟩
            ⟨⟨n + satCircuitLen rest - 1,
              by have := one_le_satCircuitLen rest; dsimp only [satCircuitLen] at hlt; omega⟩, true⟩]
          (by rw [List.length_append, satCircuitDefsAux_len, clauseNegDefs_len]
              dsimp only [satCircuitLen, clauseNegGateCount] at hlt ⊢; omega)
        have hsp2 := extKindsClauses_append (n := n) (k := K) 0
          (satCircuitDefsAux (by omega) rest (by dsimp only [satCircuitLen] at hlt; omega))
          (clauseNegDefs (by omega) (n + satCircuitLen rest) c
            (by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega))
          (by rw [satCircuitDefsAux_len]; dsimp only [satCircuitLen] at hlt; omega)
        have hcl_sp : ∀ cl ∈ extKindsClauses n K 0
              (satCircuitDefsAux (by omega) rest (by dsimp only [satCircuitLen] at hlt; omega)) ++
            extKindsClauses n K (satCircuitLen rest)
              (clauseNegDefs (by omega) (n + satCircuitLen rest) c
                (by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega)) ++
            extKindsClauses n K (satCircuitLen rest + clauseNegGateCount c)
              [.andGate ⟨⟨n + satCircuitLen rest + c.length,
                  by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega⟩, false⟩
                ⟨⟨n + satCircuitLen rest - 1,
                  by have := one_le_satCircuitLen rest; dsimp only [satCircuitLen] at hlt; omega⟩, true⟩],
            cl ∈ prem := by
          intro cl hm; apply hcl; dsimp only [satCircuitDefsAux]
          rw [hsp1, hsp2, List.length_append, satCircuitDefsAux_len, clauseNegDefs_len,
            Nat.zero_add, Nat.zero_add]; exact hm
        obtain ⟨dRest, hdRest⟩ := ih (by dsimp only [satCircuitLen] at hlt; omega)
          (fun x hx => hsubB x (List.mem_cons_of_mem c hx))
          (fun cl hm => hcl_sp cl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm)))))
        have hc_in : liftClause K c ∈ prem :=
          List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨c, hsubB c List.mem_cons_self, rfl⟩))
        obtain ⟨dNegC, hdNegC⟩ := dagRes_clauseNeg_linear (satCircuitLen rest) c
          (by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega) prem hc_in
          (fun cl hm => hcl_sp cl (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr hm)))))
        let wC : Fin (n + K) := ⟨n + satCircuitLen rest + c.length,
          by dsimp only [satCircuitLen, clauseNegGateCount] at hlt; omega⟩
        let aPrev : Fin (n + K) := ⟨n + satCircuitLen rest - 1,
          by have := one_le_satCircuitLen rest; dsimp only [satCircuitLen] at hlt; omega⟩
        let aCur : Fin (n + K) := ⟨n + satCircuitLen (c :: rest) - 1,
          by have := one_le_satCircuitLen (c :: rest); omega⟩
        have hlt_l : n + (satCircuitLen rest + clauseNegGateCount c) < n + K := by
          dsimp only [satCircuitLen] at hlt; omega
        have hfin : (⟨n + (satCircuitLen rest + clauseNegGateCount c), hlt_l⟩ : Fin (n + K)) = aCur := by
          apply Fin.ext; dsimp only [aCur, satCircuitLen]; omega
        have hgate_cl : [⟨wC, true⟩, ⟨aPrev, false⟩, ⟨aCur, true⟩] ∈ prem := by
          apply hcl_sp; refine List.mem_append.mpr (Or.inr ?_)
          dsimp only [extKindsClauses]; simp only [hlt_l, ↓reduceDIte, List.append_nil, hfin]
          simp [ERExtKind.clauses, Lit.neg, wC, aPrev]
        -- Combine `dRest` (`[aPrev]`) and `dNegC` (`[¬wC]`) and resolve twice with `[wC, ¬aPrev, aCur]`!
        let dBoth := DAGResDeriv.combine dRest dNegC
        let m := dBoth.steps.length
        let iPrev := dBoth.targets.getD 0 0
        let iNegC := dBoth.targets.getD 1 0
        have ht0 := dBoth.targets_ok 0 (by simp)
        have ht1 := dBoth.targets_ok 1 (by simp)
        have hlen_cl : (dagResClauses dBoth.steps).length = m := by simp [m, dagResClauses]
        let gateCl : Clause (n + K) := [⟨wC, true⟩, ⟨aPrev, false⟩, ⟨aCur, true⟩]
        let midCl : Clause (n + K) := [⟨aPrev, false⟩, ⟨aCur, true⟩]
        refine ⟨{
          steps := dBoth.steps ++
            [ .axiomClause gateCl
            , .resolve wC m iNegC midCl
            , .resolve aPrev iPrev (m + 1) [⟨aCur, true⟩] ]
          valid := by
            rw [dagStepsValid_append, dBoth.valid, Bool.true_and, List.nil_append]
            have hget0 : ∀ extra, (dagResClauses dBoth.steps ++ extra).getD iPrev [] = [⟨aPrev, true⟩] := by
              intro extra; rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hlen_cl]; exact ht0.1), ← List.getD_eq_getElem?_getD]
              exact ht0.2
            have hget1 : ∀ extra, (dagResClauses dBoth.steps ++ extra).getD iNegC [] = [⟨wC, false⟩] := by
              intro extra; rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hlen_cl]; exact ht1.1), ← List.getD_eq_getElem?_getD]
              exact ht1.2
            have hgetM : (dagResClauses dBoth.steps ++ [gateCl]).getD m [] = gateCl := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_cl]),
                hlen_cl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            have hgetM1 : (dagResClauses dBoth.steps ++ [gateCl, midCl]).getD (m + 1) [] = midCl := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_cl]; omega),
                hlen_cl, Nat.add_sub_cancel_left]; rfl
            simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true,
              List.append_assoc, List.cons_append, List.nil_append]
            refine ⟨decide_eq_true hgate_cl, ?_, ?_⟩
            · exact dagStep_valid_resolve (v := wC)
                (by rw [List.length_append, hlen_cl]; simp)
                (by rw [List.length_append, hlen_cl]; omega)
                (by rw [hgetM]; simp [gateCl]) (by rw [hget1]; simp)
                (fun x hx hne => by
                  rw [hgetM] at hx; simp [gateCl] at hx; rcases hx with rfl | rfl | rfl <;> simp_all [midCl])
                (fun x hx hne => by rw [hget1] at hx; simp at hx; exact False.elim (hne hx))
            · exact dagStep_valid_resolve (v := aPrev)
                (by rw [List.length_append, hlen_cl]; omega)
                (by rw [List.length_append, hlen_cl]; simp)
                (by rw [hget0]; simp) (by rw [hgetM1]; simp [midCl])
                (fun x hx hne => by rw [hget0] at hx; simp at hx; exact False.elim (hne hx))
                (fun x hx hne => by rw [hgetM1] at hx; simp [midCl] at hx; rcases hx with rfl | rfl <;> simp_all)
          targets := [m + 2], targets_len := rfl
          targets_ok := fun t ht => match t with
            | 0 => ⟨by simp [m], by
                dsimp only [dagResClauses, List.getD, List.getElem?_cons_zero, Option.getD_some]
                rw [List.map_append,
                  List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_add_right dBoth.steps.length 2),
                  List.length_map]; dsimp only [m]; rw [Nat.add_sub_cancel_left]; rfl⟩
            | t + 1 => by simp at ht }, by
          have hm : m = dRest.steps.length + dNegC.steps.length := by simp [m, dBoth, DAGResDeriv.combine]
          have hsz : cnfSize (c :: rest) = c.length + 1 + cnfSize rest := rfl
          simp only [List.length_append, List.length_cons, List.length_nil] at *; omega⟩
  obtain ⟨dA, hdA⟩ := hgo A (Nat.le_refl _) (fun _ h => h) (fun cl hm => List.mem_append.mpr (Or.inr hm))
  have hout : mapCNF (embedOutVars (k := 1) (fun _ => satCircuitOut A)) [[⟨Fin.last n, true⟩]] =
      [[⟨satCircuitOut A, true⟩]] := by
    dsimp only [mapCNF, mapClause, embedOutVars, Fin.last, List.map]
    have hn : ¬(n < n) := Nat.lt_irrefl n
    rw [dite_eq_right hn]
  have hlen_bound : ∀ B : CNF n, satCircuitLen B ≤ cnfSize B + 2 * B.length + 1 := by
    intro B; induction B with
    | nil => simp [satCircuitLen, cnfSize]
    | cons c rest ih =>
        have hsz : cnfSize (c :: rest) = c.length + 1 + cnfSize rest := rfl
        dsimp only [satCircuitLen, clauseNegGateCount]
        simp only [List.length_cons]; omega
  refine ⟨{ extCount := K, extBlock := satCircuitBlock A, outVar := fun _ => satCircuitOut A
            resDeriv := hout.symm ▸ dA }, rfl, ?_⟩
  have hcast : ∀ {G₁ G₂ : CNF (n + K)} (h : G₁ = G₂) (d : DAGResDeriv prem G₁),
      (h ▸ d).size = d.size := by intro _ _ h d; cases h; rfl
  have hKA := hlen_bound A
  dsimp only [ERDeriv.size]
  rw [hcast hout.symm dA]; dsimp only [DAGResDeriv.size, K]; omega

/-! ### 2-Step `ER-PLS` Compiler (`KT '24 §5`) & `ER ≤_p ER-PLS` -/

/-- **Propositional PLS Refutation Certificate (`KT '24 §5`):**
bundles the three polynomial-size `ER` derivations `(R1, R2, R3)` witnessing a propositional
Polynomial Local Search reduction for an unsatisfiable CNF `A`:
- `initDeriv` (`R1`): `A(x) ⊢_ER D_θ(x, s)` producing initial candidate `s = t̂(x)`;
- `dR2` (`R2`): `A(x) ∧ D_θ(x, s) ∧ stepBlock ⊢_ER D_θ(x, N̂(x, s))`;
- `dR3` (`R3`): `A(x) ∧ D_θ(x, s) ∧ stepBlock ∧ [(x, s) ≤_lex (x, N̂(x, s))] ⊢_ER ⊥`. -/
structure PropPLSRefutation {n : Nat} (A : CNF n) : Type where
  r : Nat
  domCNF : CNF (n + r)
  initDeriv : ERDeriv (k := r) A domCNF
  stepK : Nat
  stepBlock : ExtAxiomBlock (n + r) stepK
  nextState : Fin r → Fin (n + r + stepK)
  dR2 : ERDeriv (k := 0)
    (liftCNF stepK (liftCNF r A ++ domCNF) ++ stepBlock.clauses)
    (liftCNF 0 (mapCNF (fun v : Fin (n + r) =>
      if h : v.val < n then ⟨v.val, by omega⟩ else nextState ⟨v.val - n, by omega⟩) domCNF))
  dR3 : ERDeriv (k := 0)
    (liftCNF (2 * (n + r) + 3) (liftCNF stepK (liftCNF r A ++ domCNF) ++ stepBlock.clauses) ++
      substLexLeCNF (fun v : Fin (n + r) =>
        if h : v.val < n then ⟨v.val, by omega⟩ else nextState ⟨v.val - n, by omega⟩))
    [[]]

/-- Variable substitution `ω_step` fixing `x` (`0..n-1`) and mapping `s ↦ N̂(x, s)`. -/
abbrev PropPLSRefutation.nextMap {n : Nat} {A : CNF n} (P : PropPLSRefutation A) :
    Fin (n + P.r) → Fin (n + P.r + P.stepK) :=
  fun v => if h : v.val < n then ⟨v.val, by omega⟩ else P.nextState ⟨v.val - n, by omega⟩

private def castERPrem {m : Nat} {X Y G : CNF m} (h : X = Y) (d : ERDeriv (k := 0) X G) :
    ERDeriv (k := 0) Y G := h ▸ d

private theorem castERPrem_size {m : Nat} {X Y G : CNF m} (h : X = Y) (d : ERDeriv (k := 0) X G) :
    (castERPrem h d).size = d.size := by cases h; rfl

private def castDAGTarget {m : Nat} {F G₁ G₂ : CNF m} (h : G₁ = G₂) (d : DAGResDeriv F G₁) :
    DAGResDeriv F G₂ := h ▸ d

private theorem castDAGTarget_size {m : Nat} {F G₁ G₂ : CNF m} (h : G₁ = G₂) (d : DAGResDeriv F G₁) :
    (castDAGTarget h d).size = d.size := by cases h; rfl

/-- **2-Step `ER-PLS` Compiler (`KT '24 §5`):**
compiles any `PropPLSRefutation A` into a concrete 2-step `ERPLSRefutation A` consisting of
exactly one `ERPLSStep.erRule` (initializing `s = t̂(x)` and `D_θ`) followed by one
`ERPLSStep.domRule` (with target clause `C = []`, immediately deriving `⊥`). -/
def erPLS_of_propPLSRefutation {n : Nat} {A : CNF n} (P : PropPLSRefutation A) :
    ERPLSRefutation A :=
  let Γ₁ : CNF (n + P.r) := liftCNF P.r A ++ P.domCNF
  let step1 : ERPLSStep ⟨n, A⟩ ⟨n + P.r, Γ₁⟩ := ERPLSStep.erRule A P.domCNF P.initDeriv
  let prem : CNF (n + P.r + P.stepK) := liftCNF P.stepK Γ₁ ++ P.stepBlock.clauses
  have hnegNil : prem ++ liftCNF P.stepK (clauseNegCNF ([] : Clause (n + P.r))) = prem := by
    simp [clauseNegCNF, liftCNF]
  have hmapA : mapCNF P.nextMap (liftCNF P.r A) = liftCNF P.stepK (liftCNF P.r A) := by
    suffices hgo : ∀ (X : CNF n), mapCNF P.nextMap (liftCNF P.r X) = liftCNF P.stepK (liftCNF P.r X) from hgo A
    intro X; induction X with
    | nil => rfl
    | cons c rest ih =>
        simp only [mapCNF, liftCNF, List.map_cons] at ih ⊢
        refine congrArg₂ List.cons ?_ ih
        induction c with
        | nil => rfl
        | cons l ls ihl =>
            simp only [mapClause, liftClause, List.map_cons] at ihl ⊢
            refine congrArg₂ List.cons ?_ ihl
            dsimp only [PropPLSRefutation.nextMap, liftLit, Fin.val_castAdd]
            rw [dite_eq_left l.var.isLt]; rfl
  have hmapΓ₁ : liftCNF 0 (mapCNF P.nextMap Γ₁) =
      liftCNF 0 (liftCNF P.stepK (liftCNF P.r A)) ++ liftCNF 0 (mapCNF P.nextMap P.domCNF) := by
    dsimp only [Γ₁, mapCNF, liftCNF]; rw [List.map_append, List.map_append]; congr 1
    exact congrArg (liftCNF 0) hmapA
  let e₂ := P.dR2.extCount
  have hsubA : ∀ c ∈ mapCNF (embedOutVars (k := 0) P.dR2.outVar) (liftCNF 0 (liftCNF P.stepK (liftCNF P.r A))),
      c ∈ liftCNF e₂ prem ++ P.dR2.extBlock.clauses := by
    intro c hc
    refine List.mem_append.mpr (Or.inl ?_)
    have heq : ∀ (X : CNF (n + P.r + P.stepK)),
        mapCNF (embedOutVars (k := 0) P.dR2.outVar) (liftCNF 0 X) = liftCNF e₂ X := by
      intro X; induction X with
      | nil => rfl
      | cons cl rest ih =>
          simp only [mapCNF, liftCNF, List.map_cons] at ih ⊢
          refine congrArg₂ List.cons ?_ ih
          induction cl with
          | nil => rfl
          | cons l ls ihl =>
              simp only [mapClause, liftClause, List.map_cons] at ihl ⊢
              refine congrArg₂ List.cons ?_ ihl
              dsimp only [embedOutVars, liftLit, Fin.val_castAdd]
              rw [dite_eq_left l.var.isLt]; rfl
    rw [heq] at hc
    rcases List.mem_map.mp hc with ⟨cl, hcl, rfl⟩
    refine List.mem_map.mpr ⟨cl, List.mem_append.mpr (Or.inl ?_), rfl⟩
    dsimp only [Γ₁, liftCNF] at hcl ⊢; rw [List.map_append]; exact List.mem_append.mpr (Or.inl hcl)
  have hGeq : mapCNF (embedOutVars (k := 0) P.dR2.outVar) (liftCNF 0 (mapCNF P.nextMap Γ₁)) =
      mapCNF (embedOutVars (k := 0) P.dR2.outVar) (liftCNF 0 (liftCNF P.stepK (liftCNF P.r A))) ++
      mapCNF (embedOutVars (k := 0) P.dR2.outVar) (liftCNF 0 (mapCNF P.nextMap P.domCNF)) := by
    rw [hmapΓ₁]; simp [mapCNF]
  let dA_raw : ERDeriv (k := 0) prem (liftCNF 0 (mapCNF P.nextMap Γ₁)) :=
    { extCount := e₂
      extBlock := P.dR2.extBlock
      outVar := P.dR2.outVar
      resDeriv := castDAGTarget hGeq.symm (DAGResDeriv.combine (DAGResDeriv.ofSubset hsubA) P.dR2.resDeriv) }
  have hnegB : liftCNF (2 * (n + P.r) + 3) (prem ++ liftCNF P.stepK (clauseNegCNF ([] : Clause (n + P.r)))) ++
      substLexLeCNF P.nextMap = liftCNF (2 * (n + P.r) + 3) prem ++ substLexLeCNF P.nextMap := by
    rw [hnegNil]
  let step2 : ERPLSStep ⟨n + P.r, Γ₁⟩ ⟨n + P.r, [] :: Γ₁⟩ :=
    ERPLSStep.domRule Γ₁ [] P.stepBlock P.nextMap (castERPrem hnegNil.symm dA_raw) (castERPrem hnegB.symm P.dR3)
  { finalState := ⟨n + P.r, [] :: Γ₁⟩
    chain := .cons step1 (.cons step2 (.nil _))
    hasBot := List.mem_cons_self }

/-- Explicit linear size bound for the 2-step `ER-PLS` compiler `erPLS_of_propPLSRefutation`. -/
theorem erPLS_of_propPLSRefutation_size {n : Nat} {A : CNF n} (P : PropPLSRefutation A) :
    (erPLS_of_propPLSRefutation P).chain.size ≤
      P.r + cnfSize P.domCNF + P.initDeriv.size + P.stepBlock.defs.length +
        P.dR2.size + P.dR3.size + A.length + 5 := by
  dsimp only [erPLS_of_propPLSRefutation, PropPLSRefutation.nextMap, ERPLSChain.size, ERPLSStep.size]
  rw [castERPrem_size, castERPrem_size]
  dsimp only [ERDeriv.size]
  rw [castDAGTarget_size, P.stepBlock.defs_len]
  simp only [DAGResDeriv.size, DAGResDeriv.combine, DAGResDeriv.ofSubset,
    List.length_append, List.length_map, List.length_nil, mapCNF, liftCNF]
  omega

private def erToErPLSStepPair {N : Nat} (prem : CNF N) (m : Nat) :
    DAGResStep N → List (DAGResStep N)
  | .axiomClause c =>
      let c' := (prem.find? (fun p => p.all (fun l => decide (l ∈ c)))).getD c
      [.axiomClause c', .weaken m c]
  | .weaken i c => [.weaken (2 * i + 1) c, .weaken m c]
  | .resolve v iL iR c => [.resolve v (2 * iL + 1) (2 * iR + 1) c, .weaken m c]

private def erToErPLSSteps {N : Nat} (prem : CNF N)
    (out : List (DAGResStep N)) : List (DAGResStep N) → List (DAGResStep N)
  | [] => out
  | s :: ss => erToErPLSSteps prem (out ++ erToErPLSStepPair prem out.length s) ss

/-- **Unconditional Simulation `ER ≤_p ER-PLS` (`erPLS_p_simulates_er`):**
every Tseitin Extended Resolution refutation `ERProof cnf` compiles directly into a 1-step
`ERPLSRefutation cnf` of linear size `≤ 3 * π.size + 2 * cnfSize cnf + 10`. -/
theorem erPLS_p_simulates_er : PSimulates erPLSSystem erSystem := by
  refine ⟨6, 1, fun {n} {cnf} π => ?_⟩
  change ERProof cnf at π
  let k := π.extCount
  let B : ExtAxiomBlock n k :=
    { defs := π.extDefs.map (fun d => .andGate d.lit1 d.lit2)
      defs_len := by simp [k, π.extLen]
      valid := by
        have hgo : ∀ idx ds, erExtDefsValid n k idx ds = true →
            extKindsValid n k idx (ds.map (fun d => .andGate d.lit1 d.lit2)) = true := by
          intro idx ds; induction ds generalizing idx with
          | nil => intro _; rfl
          | cons d rest ih =>
              intro hv
              simp only [erExtDefsValid, Bool.and_eq_true, List.map_cons, extKindsValid,
                ERExtKind.varsBelow] at hv ⊢
              exact ⟨⟨hv.1.1, hv.1.2⟩, ih (idx + 1) hv.2⟩
        exact hgo 0 π.extDefs π.extValid }
  let prem : CNF (n + k) := liftCNF k cnf ++ B.clauses
  have hperm : ∀ c ∈ erExtendedCNF cnf π.extDefs, ∃ c' ∈ prem, ∀ l ∈ c', l ∈ c := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · exact ⟨c, List.mem_append.mpr (Or.inl h1), fun _ h => h⟩
    · have hgo : ∀ idx ds, c ∈ erAllExtClauses n k idx ds →
          ∃ c' ∈ extKindsClauses n k idx (ds.map (fun d => .andGate d.lit1 d.lit2)), ∀ l ∈ c', l ∈ c := by
        intro idx ds; induction ds generalizing idx with
        | nil => intro h; cases h
        | cons d rest ih =>
            intro h
            dsimp only [erAllExtClauses] at h
            simp only [List.map_cons, extKindsClauses]
            by_cases hlt : n + idx < n + k
            · simp only [hlt, ↓reduceDIte] at h ⊢
              rcases List.mem_append.mp h with hd | hr
              · simp only [tseitinAndClauses, List.mem_cons, List.not_mem_nil, or_false] at hd
                rcases hd with rfl | rfl | rfl
                · exact ⟨[⟨⟨n + idx, hlt⟩, false⟩, d.lit1],
                    List.mem_append.mpr (Or.inl (by simp [ERExtKind.clauses])), fun _ h => h⟩
                · exact ⟨[⟨⟨n + idx, hlt⟩, false⟩, d.lit2],
                    List.mem_append.mpr (Or.inl (by simp [ERExtKind.clauses])), fun _ h => h⟩
                · exact ⟨[d.lit1.neg, d.lit2.neg, ⟨⟨n + idx, hlt⟩, true⟩],
                    List.mem_append.mpr (Or.inl (by simp [ERExtKind.clauses])),
                    fun x hx => by simp at hx ⊢; tauto⟩
              · obtain ⟨c', hc', hsub⟩ := ih (idx + 1) hr
                exact ⟨c', List.mem_append.mpr (Or.inr hc'), hsub⟩
            · simp only [hlt, ↓reduceDIte] at h; cases h
      obtain ⟨c', hc', hsub⟩ := hgo 0 π.extDefs h2
      exact ⟨c', List.mem_append.mpr (Or.inr hc'), hsub⟩
  have hgo_inv : ∀ (ss : List (DAGResStep (n + k))) (prev : List (Clause (n + k)))
      (out : List (DAGResStep (n + k))),
      dagStepsValid (erExtendedCNF cnf π.extDefs) prev ss = true →
      dagStepsValid prem [] out = true →
      out.length = 2 * prev.length →
      (∀ i < prev.length, (dagResClauses out).getD (2 * i + 1) [] = prev.getD i []) →
      let res := erToErPLSSteps prem out ss
      dagStepsValid prem [] res = true ∧
      res.length = 2 * (prev ++ dagResClauses ss).length ∧
      (∀ i < (prev ++ dagResClauses ss).length,
        (dagResClauses res).getD (2 * i + 1) [] = (prev ++ dagResClauses ss).getD i []) := by
    intro ss; induction ss with
    | nil =>
        intro prev out _ hout hlen hinv
        refine ⟨hout, ?_, ?_⟩
        · simpa [erToErPLSSteps, dagResClauses] using hlen
        · intro i hi; simpa [erToErPLSSteps, dagResClauses] using hinv i (by simpa [dagResClauses] using hi)
    | cons s sr ih =>
        intro prev out hv hout hlen hinv
        simp only [dagStepsValid, Bool.and_eq_true] at hv
        let m := out.length
        have hcl_len : (dagResClauses out).length = out.length := by simp [dagResClauses]
        let pair : List (DAGResStep (n + k)) := erToErPLSStepPair prem out.length s
        have hpair_val : dagStepsValid prem (dagResClauses out) pair = true ∧
            pair.length = 2 ∧ (dagResClauses pair).getD 1 [] = s.clause := by
          cases s with
          | axiomClause c =>
              dsimp only [DAGResStep.isValid] at hv
              have hc : c ∈ erExtendedCNF cnf π.extDefs := of_decide_eq_true hv.1
              obtain ⟨c₀, hc₀, hsub₀⟩ := hperm c hc
              have hsome : (prem.find? (fun p => p.all (fun l => decide (l ∈ c)))).isSome = true :=
                list_find?_isSome_of_mem _ prem hc₀ (List.all_eq_true.mpr (fun l hl => decide_eq_true (hsub₀ l hl)))
              cases hf : prem.find? (fun p => p.all (fun l => decide (l ∈ c))) with
              | none => rw [hf] at hsome; cases hsome
              | some c' =>
                  have hc'_mem : c' ∈ prem := List.mem_of_find?_eq_some hf
                  have hc'_sub : ∀ l ∈ c', l ∈ c := by
                    have hp := List.find?_some hf
                    intro l hl; exact of_decide_eq_true ((List.all_eq_true.mp hp) l hl)
                  refine ⟨?_, rfl, rfl⟩
                  dsimp only [pair, erToErPLSStepPair]; rw [hf, Option.getD_some]
                  simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
                  refine ⟨decide_eq_true hc'_mem, dagStep_valid_weaken (by rw [List.length_append, hcl_len]; simp) ?_⟩
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hcl_len]),
                    hcl_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                  exact hc'_sub
          | weaken i c =>
              dsimp only [DAGResStep.isValid] at hv
              cases hi : prev[i]? with
              | none => rw [hi] at hv; cases hv.1
              | some ci =>
                  rw [hi] at hv
                  have hilt : i < prev.length := by
                    by_contra hge; rw [List.getElem?_eq_none (by omega)] at hi; cases hi
                  have hci : prev.getD i [] = ci := by rw [List.getD_eq_getElem?_getD, hi, Option.getD_some]
                  have hsub : ∀ l ∈ ci, l ∈ c := fun l hl => of_decide_eq_true ((List.all_eq_true.mp hv.1) l hl)
                  refine ⟨?_, rfl, rfl⟩
                  dsimp only [pair, erToErPLSStepPair]
                  simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
                  refine ⟨dagStep_valid_weaken (by rw [hcl_len, hlen]; omega) ?_,
                    dagStep_valid_weaken (by rw [List.length_append, hcl_len]; simp) (fun l hl => by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hcl_len]),
                        hcl_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hl; exact hl)⟩
                  rw [hinv i hilt, hci]; exact hsub
          | resolve v iL iR c =>
              dsimp only [DAGResStep.isValid] at hv
              cases hL : prev[iL]? with
              | none => rw [hL] at hv; cases hv.1
              | some cL =>
                  cases hR : prev[iR]? with
                  | none => rw [hL, hR] at hv; cases hv.1
                  | some cR =>
                      rw [hL, hR] at hv
                      have hiL : iL < prev.length := by
                        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hL; cases hL
                      have hiR : iR < prev.length := by
                        by_contra hge; rw [List.getElem?_eq_none (by omega)] at hR; cases hR
                      have hcL : prev.getD iL [] = cL := by rw [List.getD_eq_getElem?_getD, hL, Option.getD_some]
                      have hcR : prev.getD iR [] = cR := by rw [List.getD_eq_getElem?_getD, hR, Option.getD_some]
                      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hv
                      refine ⟨?_, rfl, rfl⟩
                      dsimp only [pair, erToErPLSStepPair]
                      simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true]
                      refine ⟨dagStep_valid_resolve (v := v) (by rw [hcl_len, hlen]; omega)
                        (by rw [hcl_len, hlen]; omega)
                        (by rw [hinv iL hiL, hcL]; exact hv.1.1.1.1)
                        (by rw [hinv iR hiR, hcR]; exact hv.1.1.1.2)
                        (fun l hl hne => by
                          rw [hinv iL hiL, hcL] at hl
                          rcases hv.1.1.2 l hl with heq | hmem; exact False.elim (hne heq); exact hmem)
                        (fun l hl hne => by
                          rw [hinv iR hiR, hcR] at hl
                          rcases hv.1.2 l hl with heq | hmem; exact False.elim (hne heq); exact hmem),
                        dagStep_valid_weaken (by rw [List.length_append, hcl_len]; simp) (fun l hl => by
                          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hcl_len]),
                            hcl_len, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some] at hl; exact hl)⟩
        have hstep := ih (prev ++ [s.clause]) (out ++ pair) hv.2
          (by rw [dagStepsValid_append, hout, Bool.true_and, List.nil_append]; exact hpair_val.1)
          (by rw [List.length_append, List.length_append, List.length_singleton, hlen, hpair_val.2.1]; omega)
          (fun i hi => by
            rw [List.length_append, List.length_singleton] at hi
            by_cases hlt : i < prev.length
            · rw [dagResClauses, List.map_append, ← dagResClauses, List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hcl_len, hlen]; omega), ← List.getD_eq_getElem?_getD,
                hinv i hlt]
              conv_rhs => rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
            · have heq : i = prev.length := by omega
              subst heq
              rw [dagResClauses, List.map_append, ← dagResClauses, ← dagResClauses,
                List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hcl_len, hlen]; omega),
                hcl_len, hlen]
              have hsub : 2 * prev.length + 1 - 2 * prev.length = 1 := by omega
              rw [hsub, ← List.getD_eq_getElem?_getD, hpair_val.2.2,
                List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _),
                Nat.sub_self, List.getElem?_cons_zero, Option.getD_some])
        have hcat : prev ++ [s.clause] ++ dagResClauses sr = prev ++ dagResClauses (s :: sr) := by
          simp [dagResClauses, List.append_assoc]
        dsimp only [erToErPLSSteps]
        rw [← hcat]; exact hstep
  have hres := hgo_inv π.resProof.steps [] [] π.resProof.valid rfl rfl (fun _ h => by cases h)
  have hne : π.resProof.steps.length ≠ 0 := by
    intro h0; exact π.resProof.nonempty (List.eq_nil_of_length_eq_zero h0)
  have hlast_cl : (dagResClauses π.resProof.steps).getD (π.resProof.steps.length - 1) [] = [] := by
    have hlt : π.resProof.steps.length - 1 < (dagResClauses π.resProof.steps).length := by
      simp [dagResClauses]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    have hlast_eq : (π.resProof.steps[π.resProof.steps.length - 1]'(by omega)).clause = [] := by
      rw [← List.getLast_eq_getElem π.resProof.nonempty]; exact π.resProof.last_nil
    simpa [dagResClauses] using hlast_eq
  let dER : ERDeriv (k := 0) cnf [[]] :=
    { extCount := k, extBlock := B, outVar := fun i => Fin.elim0 i
      resDeriv :=
        { steps := erToErPLSSteps prem [] π.resProof.steps
          valid := hres.1
          targets := [2 * (π.resProof.steps.length - 1) + 1]
          targets_len := rfl
          targets_ok := fun t ht => match t with
            | 0 => by
                have hlen_cl : (dagResClauses π.resProof.steps).length = π.resProof.steps.length := by
                  simp [dagResClauses]
                have hres_len : (erToErPLSSteps prem [] π.resProof.steps).length = 2 * π.resProof.steps.length := by
                  simpa [dagResClauses] using hres.2.1
                refine ⟨by dsimp only [List.getD, List.getElem?_cons_zero, Option.getD_some]; rw [hres_len]; omega, ?_⟩
                have hgt := hres.2.2 (π.resProof.steps.length - 1) (by rw [List.nil_append, hlen_cl]; omega)
                rw [List.nil_append, hlast_cl] at hgt; exact hgt
            | t + 1 => by simp [mapCNF] at ht } }
  let ref : ERPLSRefutation cnf :=
    { finalState := ⟨n + 0, liftCNF 0 cnf ++ [[]]⟩
      chain := .cons (ERPLSStep.erRule cnf [[]] dER) (.nil _)
      hasBot := List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)) }
  refine ⟨ref, ?_⟩
  have hlen : (erToErPLSSteps prem [] π.resProof.steps).length = 2 * π.resProof.steps.length := by
    simpa [dagResClauses] using hres.2.1
  have hsz_ref : ref.chain.size = k + (2 * π.resProof.steps.length + 1) + 3 := by
    dsimp only [ref, ERPLSChain.size, ERPLSStep.size, ERDeriv.size, DAGResDeriv.size, dER]
    have hc1 : cnfSize ([[]] : CNF (n + 0)) = 1 := rfl
    rw [hlen, hc1]; omega
  have hsz_er : π.size = k + π.resProof.steps.length := rfl
  simp only [erPLSSystem, erSystem, Nat.pow_one]
  omega

/-! ### `g1CNFSystem` & `Theorem 18` (`ER-PLS ≡_p G₁`, `KT '24 §5`) -/

/-- DAG `G₁` quantified propositional refutations of CNFs packaged as a `CNFProofSystem`, using
the canonical `clauseToFrege` → `fregeToQForm` embedding from `QuantifiedFregeG0AndG1Star`. -/
def g1CNFSystem : CNFProofSystem where
  Proof := fun cnf => GDAGProof 1 (cnf.map (fun c => fregeToQForm (clauseToFrege c))) []
  size := fun π => gDagSize π
  sound := fun {n} {cnf} π a => by
    cases hc : cnf.eval a with
    | false => rfl
    | true =>
        exfalso
        have hval := gDagProof_sound π (assignToEnv a)
        have hhyps : ∀ γ ∈ cnf.map (fun c => fregeToQForm (clauseToFrege c)),
            qEval (assignToEnv a) γ = true := by
          intro γ hγ
          rcases List.mem_map.mp hγ with ⟨c, hcm, rfl⟩
          rw [qEval_fregeToQForm, clauseToFrege_eval]
          exact (CNF.eval_eq_true_iff cnf a).mp hc c hcm
        obtain ⟨δ, hδ, _⟩ := hval hhyps
        cases hδ

/-- **`Theorem 18` (`KT '24 §5` — `ER-PLS` / `T¹₂` / `PLS` / `G₁` Bridge):**
unifies the four unconditional formal pillars underlying `ER-PLS ≡_p G₁`:
1. **`ER ≤_p ER-PLS`** (`erPLS_p_simulates_er`);
2. **2-step propositional PLS compilation** (`erPLS_of_propPLSRefutation` + `erDeriv_cnf_to_satCircuit`);
3. **Beckmann–Buss `T¹₂` → `PV₁-PLS` witnessing** (`t12_sequent_pls_witnessing`) paired with
   Cook's `PV₁` → `ER` translation (`efProof_of_pv1SeqProof` + `er_p_simulates_ef`);
4. **Krajíček–Pudlák `T¹₂` → `G₁` polynomial compilation** (`t12_proof_compiles_to_poly_g1`). -/
theorem erPLS_g1_t12_pls_equivalence_bridge :
    PSimulates erPLSSystem erSystem ∧
    (∀ {n : Nat} (A : CNF n),
      ∃ π : ERDeriv (k := 1) A [[⟨Fin.last n, true⟩]],
        π.extCount = satCircuitLen A ∧ π.size ≤ 10 * cnfSize A + 12 * A.length + 12) ∧
    (∀ {n : Nat} {A : CNF n} (P : PropPLSRefutation A),
      ∃ π : ERPLSRefutation A,
        π.chain.size ≤ P.r + cnfSize P.domCNF + P.initDeriv.size + P.stepBlock.defs.length +
          P.dR2.size + P.dR3.size + A.length + 5) ∧
    (∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}, T12Proof Γ Δ →
      ∃ P : PV1PLSInstance (ctx + 1), WitnessesSequent Γ Δ P) ∧
    (∀ {ctx : Nat} {Γ Δ : List (Sigma1bFormula ctx)}, T12Proof Γ Δ →
      ∃ c k : Nat, ∀ (m : Fin ctx → Nat),
        ∃ p : GDAGProof 1 (translateT12Seq m Γ) (translateT12Seq m Δ),
          gDagSize p ≤ c * (maxBitBound m + 2) ^ k) :=
  ⟨erPLS_p_simulates_er,
   fun A => erDeriv_cnf_to_satCircuit A,
   fun P => ⟨erPLS_of_propPLSRefutation P, erPLS_of_propPLSRefutation_size P⟩,
   fun π => t12_sequent_pls_witnessing π,
   fun π => t12_proof_compiles_to_poly_g1 π⟩

/-- **`Theorem 18` Conditional Equivalence Form (`erPLS_p_equiv_g1_of_t12_reflection`):**
given the `T¹₂` `G₁`-reflection compiler (`G₁` refutations → polynomial `PropPLSRefutation`s) and
the `T¹₂` `ER-PLS`-soundness compiler (`ER-PLS` refutations → polynomial `G₁` refutations),
`erPLSSystem` and `g1CNFSystem` are polynomially equivalent (`ER-PLS ≡_p G₁`). -/
theorem erPLS_p_equiv_g1_of_t12_reflection
    (hG1ToPLS : ∃ c k : Nat, ∀ {n : Nat} {cnf : CNF n} (π : g1CNFSystem.Proof cnf),
      ∃ P : PropPLSRefutation cnf,
        P.r + cnfSize P.domCNF + P.initDeriv.size + P.stepBlock.defs.length +
          P.dR2.size + P.dR3.size ≤
          c * (g1CNFSystem.size π + cnfSize cnf + n + 2) ^ k)
    (hERPLSToG1 : PSimulates g1CNFSystem erPLSSystem) :
    PSimulates erPLSSystem g1CNFSystem ∧ PSimulates g1CNFSystem erPLSSystem := by
  refine ⟨?_, hERPLSToG1⟩
  obtain ⟨c, k, hcomp⟩ := hG1ToPLS
  refine ⟨c + 6, k + 1, fun {n} {cnf} π => ?_⟩
  obtain ⟨P, hP⟩ := hcomp π
  refine ⟨erPLS_of_propPLSRefutation P, ?_⟩
  have hsz := erPLS_of_propPLSRefutation_size P
  have hAlen : cnf.length ≤ cnfSize cnf := cnf_length_le_cnfSize cnf
  set M := g1CNFSystem.size π + cnfSize cnf + n + 2
  have hM2 : 2 ≤ M := by omega
  have hMk : 1 ≤ M ^ k := Nat.one_le_pow k M (by omega)
  have hM_le_pow : M ≤ M ^ (k + 1) := by
    rw [Nat.pow_succ]
    calc M = 1 * M := (Nat.one_mul M).symm
      _ ≤ M ^ k * M := Nat.mul_le_mul_right M hMk
  have hpow_le : M ^ k ≤ M ^ (k + 1) := by
    rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
  dsimp only [erPLSSystem]
  calc (erPLS_of_propPLSRefutation P).chain.size
      ≤ c * M ^ k + cnf.length + 5 := by omega
    _ ≤ c * M ^ (k + 1) + M + 5 * 1 := by
        have := Nat.mul_le_mul_left c hpow_le; omega
    _ ≤ c * M ^ (k + 1) + M ^ (k + 1) + 5 * M ^ (k + 1) := by
        have h1 : 1 ≤ M ^ (k + 1) := Nat.one_le_pow (k + 1) M (by omega)
        have h5 : 5 * 1 ≤ 5 * M ^ (k + 1) := Nat.mul_le_mul_left 5 h1
        omega
    _ = (c + 6) * M ^ (k + 1) := by ring


/-! ### `Proposition 25` (`KT '24 App A.1` — From `Γ ∧ [x ≤_lex x↾ω] ⊢ ⊥` to `Γ ⊢ [x↾ω <_{lex} x]`) -/

/-- The strict lexicographic CNF `[x↾ω <_{lex} x]` in `(n + k) + (2*n + 3)` variables
(matching the exact variable layout of `substLexLeCNF ω`). -/
def substLexLtCNF {n k : Nat} (ω : Fin n → Fin (n + k)) : CNF (n + k + (2 * n + 3)) :=
  let M := n + k + (2 * n + 3)
  let swapRev : Fin (4 * n + 1) → Fin (4 * n + 1 + 2) := fun v =>
    if h1 : v.val < n then ⟨n + (n - 1 - v.val), by omega⟩
    else if h2 : v.val < 2 * n then ⟨n - 1 - (v.val - n), by omega⟩
    else ⟨v.val, by omega⟩
  let mapIdx : Fin (4 * n + 1 + 2) → Fin M := fun v =>
    if h1 : v.val < n then ⟨v.val, by omega⟩
    else if h2 : v.val < 2 * n then ⟨(ω ⟨v.val - n, by omega⟩).val, by omega⟩
    else ⟨n + k + (v.val - 2 * n), by omega⟩
  mapCNF mapIdx (mapCNF swapRev (pLtCNF n))

/-- The non-negated prefix of `substLexLeCNF ω` (the bit-adder + `d` + `w` definitions, omitting
only the final unit clause `[¬w]`). -/
def substLexLeDefsCNF {n k : Nat} (ω : Fin n → Fin (n + k)) : CNF (n + k + (2 * n + 3)) :=
  let M := n + k + (2 * n + 3)
  let swapRev : Fin (4 * n + 1) → Fin (4 * n + 1 + 2) := fun v =>
    if h1 : v.val < n then ⟨n + (n - 1 - v.val), by omega⟩
    else if h2 : v.val < 2 * n then ⟨n - 1 - (v.val - n), by omega⟩
    else ⟨v.val, by omega⟩
  let dVar : Fin (4 * n + 1 + 2) := ⟨4 * n + 1, by omega⟩
  let wVar : Fin (4 * n + 1 + 2) := ⟨4 * n + 2, by omega⟩
  let zR : Fin (4 * n + 1 + 2) := ⟨2 * n + n, by omega⟩
  let dClause : Clause (4 * n + 1 + 2) :=
    ⟨dVar, false⟩ :: (List.finRange n).map (fun i => ⟨⟨2 * n + i.val, by omega⟩, true⟩)
  let dBack : CNF (4 * n + 1 + 2) :=
    (List.finRange n).map (fun i => [⟨⟨2 * n + i.val, by omega⟩, false⟩, ⟨dVar, true⟩])
  let wClauses : CNF (4 * n + 1 + 2) :=
    [ [⟨zR, false⟩, ⟨dVar, false⟩, ⟨wVar, true⟩]
    , [⟨wVar, false⟩, ⟨zR, true⟩]
    , [⟨wVar, false⟩, ⟨dVar, true⟩] ]
  let mapIdx : Fin (4 * n + 1 + 2) → Fin M := fun v =>
    if h1 : v.val < n then ⟨v.val, by omega⟩
    else if h2 : v.val < 2 * n then ⟨(ω ⟨v.val - n, by omega⟩).val, by omega⟩
    else ⟨n + k + (v.val - 2 * n), by omega⟩
  mapCNF mapIdx (mapCNF swapRev (adderDeltaCNF n) ++ (dClause :: dBack) ++ wClauses)

/-- **`Proposition 25` (`KT '24 App A.1`):**
from any DAG Resolution refutation `Γ ∧ [x ≤_lex x↾ω] ⊢ ⊥`, construct in linear size
`≤ 2 * |d| + 20` a DAG Resolution derivation `Γ ∧ defs(ω) ⊢ [x↾ω <_{lex} x]` via Appendix A.2
disjunction lifting (`dagRes_refutation_to_unit`) on the negated output literal `[¬w]`. -/
theorem dagRes_neg_le_to_lt {n k : Nat} {Γ : CNF (n + k)} (ω : Fin n → Fin (n + k))
    (d : DAGResDeriv (liftCNF (2 * n + 3) Γ ++ substLexLeCNF ω) [[]]) :
    ∃ d' : DAGResDeriv (liftCNF (2 * n + 3) Γ ++ substLexLeDefsCNF ω) (substLexLtCNF ω),
      d'.steps.length ≤ 2 * d.steps.length + 2 * (adderDeltaCNF n).length + 12 := by
  let M := n + k + (2 * n + 3)
  let wM : Fin M := ⟨n + k + (2 * n + 2), by omega⟩
  let dM : Fin M := ⟨n + k + (2 * n + 1), by omega⟩
  let zRM : Fin M := ⟨n + k + n, by omega⟩
  let prem := liftCNF (2 * n + 3) Γ ++ substLexLeDefsCNF ω
  have hsplit : liftCNF (2 * n + 3) Γ ++ substLexLeCNF ω = prem ++ [[⟨wM, false⟩]] := by
    have hle : substLexLeCNF ω = substLexLeDefsCNF ω ++ [[⟨wM, false⟩]] := by
      dsimp only [substLexLeCNF, substLexLeDefsCNF, adderLexLeCNF, mapCNF]
      have h1 : ([ [⟨⟨2 * n + n, by omega⟩, false⟩, ⟨⟨4 * n + 1, by omega⟩, false⟩,
                    ⟨⟨4 * n + 2, by omega⟩, true⟩]
                 , [⟨⟨4 * n + 2, by omega⟩, false⟩, ⟨⟨2 * n + n, by omega⟩, true⟩]
                 , [⟨⟨4 * n + 2, by omega⟩, false⟩, ⟨⟨4 * n + 1, by omega⟩, true⟩]
                 , [⟨⟨4 * n + 2, by omega⟩, false⟩] ] : CNF (4 * n + 1 + 2)) =
                [ [⟨⟨2 * n + n, by omega⟩, false⟩, ⟨⟨4 * n + 1, by omega⟩, false⟩,
                   ⟨⟨4 * n + 2, by omega⟩, true⟩]
                , [⟨⟨4 * n + 2, by omega⟩, false⟩, ⟨⟨2 * n + n, by omega⟩, true⟩]
                , [⟨⟨4 * n + 2, by omega⟩, false⟩, ⟨⟨4 * n + 1, by omega⟩, true⟩] ] ++
                [[⟨⟨4 * n + 2, by omega⟩, false⟩]] := rfl
      rw [h1, ← List.append_assoc, List.map_append]
      congr 1
      dsimp only [mapClause, List.map]
      have hn1 : ¬(4 * n + 2 < n) := by omega
      have hn2 : ¬(4 * n + 2 < 2 * n) := by omega
      simp only [hn1, hn2, ↓reduceDIte]
      have hfin : (⟨n + k + (4 * n + 2 - 2 * n), by omega⟩ : Fin M) = wM := by
        apply Fin.ext; dsimp only [wM]; omega
      rw [hfin]
    rw [hle, List.append_assoc]
  let d1 : DAGResDeriv prem [[⟨wM, true⟩]] :=
    dagRes_refutation_to_unit ⟨wM, true⟩ (hsplit ▸ d)
  have hd1_len : d1.steps.length ≤ 2 * d.steps.length := by
    have hsz := dagRes_refutation_to_unit_size ⟨wM, true⟩ (hsplit ▸ d)
    have hcast_prem : ∀ {A B G : CNF M} (h : A = B) (p : DAGResDeriv A G),
        (h ▸ p).steps.length = p.steps.length := by intro _ _ _ h _; cases h; rfl
    rw [hcast_prem hsplit d] at hsz; exact hsz
  -- Now resolve `[wM]` with `[¬wM, zRM]` → `[zRM]`, `[¬wM, dM]` → `[dM]`, and `[¬dM, z_0..z_{n-1}]` → `[z_0..z_{n-1}]`!
  let mapIdx : Fin (4 * n + 1 + 2) → Fin M := fun v =>
    if h1 : v.val < n then ⟨v.val, by omega⟩
    else if h2 : v.val < 2 * n then ⟨(ω ⟨v.val - n, by omega⟩).val, by omega⟩
    else ⟨n + k + (v.val - 2 * n), by omega⟩
  have hm_w : mapIdx ⟨4 * n + 2, by omega⟩ = wM := by
    dsimp only [mapIdx, wM]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; apply Fin.ext; dsimp only; omega
  have hm_d : mapIdx ⟨4 * n + 1, by omega⟩ = dM := by
    dsimp only [mapIdx, dM]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; apply Fin.ext; dsimp only; omega
  have hm_zR : mapIdx ⟨2 * n + n, by omega⟩ = zRM := by
    dsimp only [mapIdx, zRM]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]; apply Fin.ext; dsimp only; omega
  let disjM : Clause M := (List.finRange n).map (fun i => ⟨⟨n + k + i.val, by omega⟩, true⟩)
  have hmem_wz : [⟨wM, false⟩, ⟨zRM, true⟩] ∈ prem := by
    refine List.mem_append.mpr (Or.inr ?_)
    dsimp only [substLexLeDefsCNF, mapCNF]
    refine List.mem_map.mpr ⟨[⟨⟨4 * n + 2, by omega⟩, false⟩, ⟨⟨2 * n + n, by omega⟩, true⟩],
      List.mem_append.mpr (Or.inr (by simp)), ?_⟩
    change ([⟨mapIdx ⟨4 * n + 2, by omega⟩, false⟩, ⟨mapIdx ⟨2 * n + n, by omega⟩, true⟩] : Clause M) = _
    rw [hm_w, hm_zR]
  have hmem_wd : [⟨wM, false⟩, ⟨dM, true⟩] ∈ prem := by
    refine List.mem_append.mpr (Or.inr ?_)
    dsimp only [substLexLeDefsCNF, mapCNF]
    refine List.mem_map.mpr ⟨[⟨⟨4 * n + 2, by omega⟩, false⟩, ⟨⟨4 * n + 1, by omega⟩, true⟩],
      List.mem_append.mpr (Or.inr (by simp)), ?_⟩
    change ([⟨mapIdx ⟨4 * n + 2, by omega⟩, false⟩, ⟨mapIdx ⟨4 * n + 1, by omega⟩, true⟩] : Clause M) = _
    rw [hm_w, hm_d]
  have hmem_dcl : (⟨dM, false⟩ :: disjM) ∈ prem := by
    refine List.mem_append.mpr (Or.inr ?_)
    dsimp only [substLexLeDefsCNF, mapCNF]
    refine List.mem_map.mpr ⟨⟨⟨4 * n + 1, by omega⟩, false⟩ ::
        (List.finRange n).map (fun i => ⟨⟨2 * n + i.val, by omega⟩, true⟩),
      List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr List.mem_cons_self))), ?_⟩
    simp only [mapClause, List.map_cons, List.map_map]
    change (⟨mapIdx ⟨4 * n + 1, by omega⟩, false⟩ ::
      ((List.finRange n).map fun i => ⟨mapIdx ⟨2 * n + i.val, by omega⟩, true⟩) : Clause M) = _
    rw [hm_d]; congr 1
    apply List.map_congr_left; intro i _
    dsimp only [mapIdx]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  -- Combine `adderDeltaCNF` axioms from `prem` with `dPost` to match `substLexLtCNF ω`!
  let swapRev : Fin (4 * n + 1) → Fin (4 * n + 1 + 2) := fun v =>
    if h1 : v.val < n then ⟨n + (n - 1 - v.val), by omega⟩
    else if h2 : v.val < 2 * n then ⟨n - 1 - (v.val - n), by omega⟩
    else ⟨v.val, by omega⟩
  have hlt_eq : substLexLtCNF ω =
      mapCNF mapIdx (mapCNF swapRev (adderDeltaCNF n)) ++ [[⟨zRM, true⟩], disjM] := by
    dsimp only [substLexLtCNF, pLtCNF, mapCNF]
    rw [List.map_append, List.map_append]
    congr 1
    simp only [adderStrictDisjClause, mapClause, adderZ, List.map_cons, List.map_nil, List.map_map]
    change ([[⟨mapIdx (swapRev ⟨2 * n + n, by omega⟩), true⟩],
      (List.finRange n).map fun i => ⟨mapIdx (swapRev ⟨2 * n + i.val, by omega⟩), true⟩] : CNF M) = _
    have hsr : swapRev ⟨2 * n + n, by omega⟩ = ⟨2 * n + n, by omega⟩ := by
      dsimp only [swapRev]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    rw [hsr, hm_zR]; congr 1; congr 1
    apply List.map_congr_left; intro i _
    have hsr_i : swapRev ⟨2 * n + i.val, by omega⟩ = ⟨2 * n + i.val, by omega⟩ := by
      dsimp only [swapRev]; rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    rw [hsr_i]
    dsimp only [mapIdx]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    congr 1; exact Fin.ext (by dsimp only; omega)
  let dDelta : DAGResDeriv prem (mapCNF mapIdx (mapCNF swapRev (adderDeltaCNF n))) :=
    DAGResDeriv.ofSubset (fun c hc => List.mem_append.mpr (Or.inr (by
      dsimp only [substLexLeDefsCNF, mapCNF]
      rw [List.map_append, List.map_append]
      exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc))))))
  -- Avoid `ofSubset` on `prem` (which would add `|prem|` steps) by directly running `d1` then `dPost`
  -- inside a direct combined step list!
  let dTwo : DAGResDeriv prem [[⟨zRM, true⟩], disjM] :=
    { steps := d1.steps ++
        [ .axiomClause [⟨wM, false⟩, ⟨zRM, true⟩]
        , .resolve wM (d1.targets.getD 0 0) d1.steps.length [⟨zRM, true⟩]
        , .axiomClause [⟨wM, false⟩, ⟨dM, true⟩]
        , .resolve wM (d1.targets.getD 0 0) (d1.steps.length + 2) [⟨dM, true⟩]
        , .axiomClause (⟨dM, false⟩ :: disjM)
        , .resolve dM (d1.steps.length + 3) (d1.steps.length + 4) disjM ]
      valid := by
        have ht0 := d1.targets_ok 0 (by simp)
        have hlen_cl : (dagResClauses d1.steps).length = d1.steps.length := by simp [dagResClauses]
        have hget0 : (dagResClauses d1.steps).getD (d1.targets.getD 0 0) [] = [⟨wM, true⟩] := ht0.2
        have hget_append : ∀ (extra : List (Clause M)) (idx : Nat), idx < d1.steps.length →
            (dagResClauses d1.steps ++ extra).getD idx [] = (dagResClauses d1.steps).getD idx [] := by
          intro extra idx hidx
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hlen_cl]; exact hidx),
            ← List.getD_eq_getElem?_getD]
        have hget_at : ∀ (extra : List (Clause M)) (j : Nat), j < extra.length →
            (dagResClauses d1.steps ++ extra).getD (d1.steps.length + j) [] = extra.getD j [] := by
          intro extra j hj
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hlen_cl]; omega),
            hlen_cl, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]
        rw [dagStepsValid_append, d1.valid, Bool.true_and, List.nil_append]
        have hlen_a : ∀ (extra : List (Clause M)),
            (dagResClauses d1.steps ++ extra).length = d1.steps.length + extra.length := by
          intro extra; rw [List.length_append, hlen_cl]
        simp only [dagStepsValid, DAGResStep.clause, Bool.and_eq_true, Bool.and_true,
          List.append_assoc, List.cons_append, List.nil_append]
        refine ⟨decide_eq_true hmem_wz, ?_, decide_eq_true hmem_wd, ?_,
          decide_eq_true hmem_dcl, ?_⟩
        · have ht0_lt : d1.targets.getD 0 0 < d1.steps.length := ht0.1
          have h0 : (dagResClauses d1.steps ++ [([⟨wM, false⟩, ⟨zRM, true⟩] : Clause M)]).getD d1.steps.length [] =
              ([⟨wM, false⟩, ⟨zRM, true⟩] : Clause M) := by
            simpa [Nat.add_zero] using hget_at [([⟨wM, false⟩, ⟨zRM, true⟩] : Clause M)] 0 (by simp)
          exact dagStep_valid_resolve (v := wM) (by rw [hlen_a]; exact Nat.lt_trans ht0_lt (by simp))
            (by rw [hlen_a]; simp)
            (by rw [hget_append _ _ ht0_lt, hget0]; simp)
            (by rw [h0]; simp)
            (fun x hx hne => by rw [hget_append _ _ ht0_lt, hget0] at hx; simp at hx; exact False.elim (hne hx))
            (fun x hx hne => by rw [h0] at hx; simp at hx; rcases hx with rfl | rfl <;> simp_all)
        · have ht0_lt : d1.targets.getD 0 0 < d1.steps.length := ht0.1
          exact dagStep_valid_resolve (v := wM) (by rw [hlen_a]; exact Nat.lt_trans ht0_lt (by simp))
            (by rw [hlen_a]; simp)
            (by rw [hget_append _ _ ht0_lt, hget0]; simp)
            (by
              have h2 := hget_at [[⟨wM, false⟩, ⟨zRM, true⟩], [⟨zRM, true⟩], [⟨wM, false⟩, ⟨dM, true⟩]] 2 (by simp)
              rw [h2]; simp)
            (fun x hx hne => by rw [hget_append _ _ ht0_lt, hget0] at hx; simp at hx; exact False.elim (hne hx))
            (fun x hx hne => by
              have h2 := hget_at [[⟨wM, false⟩, ⟨zRM, true⟩], [⟨zRM, true⟩], [⟨wM, false⟩, ⟨dM, true⟩]] 2 (by simp)
              rw [h2] at hx; simp at hx; rcases hx with rfl | rfl <;> simp_all)
        · exact dagStep_valid_resolve (v := dM) (by rw [hlen_a]; simp) (by rw [hlen_a]; simp)
            (by
              have h3 := hget_at [[⟨wM, false⟩, ⟨zRM, true⟩], [⟨zRM, true⟩], [⟨wM, false⟩, ⟨dM, true⟩],
                [⟨dM, true⟩], ⟨dM, false⟩ :: disjM] 3 (by simp)
              rw [h3]; simp)
            (by
              have h4 := hget_at [[⟨wM, false⟩, ⟨zRM, true⟩], [⟨zRM, true⟩], [⟨wM, false⟩, ⟨dM, true⟩],
                [⟨dM, true⟩], ⟨dM, false⟩ :: disjM] 4 (by simp)
              rw [h4]; simp)
            (fun x hx hne => by
              have h3 := hget_at [[⟨wM, false⟩, ⟨zRM, true⟩], [⟨zRM, true⟩], [⟨wM, false⟩, ⟨dM, true⟩],
                [⟨dM, true⟩], ⟨dM, false⟩ :: disjM] 3 (by simp)
              rw [h3] at hx; simp at hx; exact False.elim (hne hx))
            (fun x hx hne => by
              have h4 := hget_at [[⟨wM, false⟩, ⟨zRM, true⟩], [⟨zRM, true⟩], [⟨wM, false⟩, ⟨dM, true⟩],
                [⟨dM, true⟩], ⟨dM, false⟩ :: disjM] 4 (by simp)
              rw [h4] at hx; simp at hx; rcases hx with rfl | hmem; exact False.elim (hne rfl); exact hmem)
      targets := [d1.steps.length + 1, d1.steps.length + 5]
      targets_len := rfl
      targets_ok := fun t ht => by
        match t with
        | 0 =>
            refine ⟨by simp, ?_⟩
            dsimp only [dagResClauses, List.getD, List.getElem?_cons_zero, Option.getD_some]
            rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
              List.length_map, Nat.add_sub_cancel_left]; rfl
        | 1 =>
            refine ⟨by simp, ?_⟩
            dsimp only [dagResClauses, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
            rw [List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
              List.length_map, Nat.add_sub_cancel_left]; rfl
        | t + 2 => simp at ht }
  let dComb := DAGResDeriv.combine dDelta dTwo
  refine ⟨hlt_eq.symm ▸ dComb, ?_⟩
  have h1 : dComb.steps.length = dDelta.steps.length + dTwo.steps.length := by
    simp [dComb, DAGResDeriv.combine]
  have h2 : dDelta.steps.length = (adderDeltaCNF n).length := by
    simp [dDelta, DAGResDeriv.ofSubset, mapCNF]
  have h3 : dTwo.steps.length = d1.steps.length + 6 := by simp [dTwo]
  have hcast_tgt : ∀ {G₁ G₂ : CNF M} (h : G₁ = G₂) (p : DAGResDeriv prem G₁),
      (h ▸ p).steps.length = p.steps.length := by intro _ _ h _; cases h; rfl
  rw [hcast_tgt hlt_eq.symm dComb, h1, h2, h3]; omega

/-- Extension gate clauses for bit-adder cell 0 (`0=x, 1=y, 2=t1, 3=t2, 4=z, 5=co`). -/
def cell0ExtClauses : CNF 6 :=
  (ERExtKind.andGate ⟨0, true⟩ ⟨1, true⟩).clauses 2 ++
  (ERExtKind.andGate ⟨0, false⟩ ⟨1, false⟩).clauses 3 ++
  (ERExtKind.andGate ⟨2, false⟩ ⟨3, false⟩).clauses 4 ++
  (ERExtKind.andGate ⟨0, true⟩ ⟨4, true⟩).clauses 5

/-- 18-step `DAGResDeriv` compiling `cell0ExtClauses` to `bitEqClauses 0 1 4 5 none`. -/
def cell0DAGResDeriv : DAGResDeriv cell0ExtClauses (bitEqClauses 0 1 4 5 none) where
  steps := cell0ExtClauses.map DAGResStep.axiomClause ++ [
    .resolve 2 6 1 [⟨0, true⟩, ⟨3, true⟩, ⟨4, true⟩], .resolve 3 12 5 [⟨0, true⟩, ⟨4, true⟩, ⟨1, false⟩],
    .resolve 2 0 7 [⟨0, false⟩, ⟨4, false⟩, ⟨1, false⟩], .resolve 2 6 2 [⟨1, true⟩, ⟨3, true⟩, ⟨4, true⟩],
    .resolve 3 15 4 [⟨0, false⟩, ⟨4, true⟩, ⟨1, true⟩], .resolve 3 3 8 [⟨0, true⟩, ⟨4, false⟩, ⟨1, true⟩]
  ]
  valid := by decide
  targets := [13, 14, 16, 17, 9, 10, 11]
  targets_len := by decide
  targets_ok := by decide

/-- Extension gate clauses for bit-adder cell `i ≥ 1` (`0=x, 1=y, 2=ci, 3..7,9..13=aux, 8=z, 14=co`). -/
def cell1ExtClauses : CNF 15 :=
  (ERExtKind.andGate ⟨0, true⟩ ⟨1, true⟩).clauses 3 ++
  (ERExtKind.andGate ⟨0, false⟩ ⟨1, false⟩).clauses 4 ++
  (ERExtKind.andGate ⟨3, false⟩ ⟨4, false⟩).clauses 5 ++
  (ERExtKind.andGate ⟨5, true⟩ ⟨2, true⟩).clauses 6 ++
  (ERExtKind.andGate ⟨5, false⟩ ⟨2, false⟩).clauses 7 ++
  (ERExtKind.andGate ⟨6, false⟩ ⟨7, false⟩).clauses 8 ++
  (ERExtKind.andGate ⟨0, true⟩ ⟨8, true⟩).clauses 9 ++
  (ERExtKind.andGate ⟨0, true⟩ ⟨2, true⟩).clauses 10 ++
  (ERExtKind.andGate ⟨8, true⟩ ⟨2, true⟩).clauses 11 ++
  (ERExtKind.andGate ⟨9, false⟩ ⟨10, false⟩).clauses 12 ++
  (ERExtKind.andGate ⟨12, true⟩ ⟨11, false⟩).clauses 13 ++
  (ERExtKind.copyLit ⟨13, false⟩).clauses 14

/-- 72-step `DAGResDeriv` compiling `cell1ExtClauses` to `bitEqClauses 0 1 8 14 (some 2)`. -/
def cell1DAGResDeriv : DAGResDeriv cell1ExtClauses (bitEqClauses 0 1 8 14 (some 2)) where
  steps := cell1ExtClauses.map DAGResStep.axiomClause ++ [
    .resolve 3 6 1 [⟨4, true⟩, ⟨5, true⟩, ⟨0, true⟩], .resolve 4 35 5 [⟨5, true⟩, ⟨0, true⟩, ⟨1, false⟩],
    .resolve 3 0 7 [⟨0, false⟩, ⟨1, false⟩, ⟨5, false⟩], .resolve 3 6 2 [⟨4, true⟩, ⟨5, true⟩, ⟨1, true⟩],
    .resolve 4 38 4 [⟨5, true⟩, ⟨1, true⟩, ⟨0, false⟩], .resolve 4 3 8 [⟨0, true⟩, ⟨1, true⟩, ⟨5, false⟩],
    .resolve 6 15 10 [⟨7, true⟩, ⟨8, true⟩, ⟨5, true⟩], .resolve 7 41 14 [⟨8, true⟩, ⟨5, true⟩, ⟨2, false⟩],
    .resolve 6 9 16 [⟨5, false⟩, ⟨2, false⟩, ⟨8, false⟩], .resolve 6 15 11 [⟨7, true⟩, ⟨8, true⟩, ⟨2, true⟩],
    .resolve 7 44 13 [⟨8, true⟩, ⟨2, true⟩, ⟨5, false⟩], .resolve 7 12 17 [⟨5, true⟩, ⟨2, true⟩, ⟨8, false⟩],
    .resolve 5 36 45 [⟨0, true⟩, ⟨8, true⟩, ⟨2, true⟩, ⟨1, false⟩],
    .resolve 5 46 37 [⟨0, false⟩, ⟨8, false⟩, ⟨2, true⟩, ⟨1, false⟩],
    .resolve 5 42 37 [⟨0, false⟩, ⟨8, true⟩, ⟨2, false⟩, ⟨1, false⟩],
    .resolve 5 36 43 [⟨0, true⟩, ⟨8, false⟩, ⟨2, false⟩, ⟨1, false⟩],
    .resolve 5 39 45 [⟨0, false⟩, ⟨8, true⟩, ⟨2, true⟩, ⟨1, true⟩],
    .resolve 5 46 40 [⟨0, true⟩, ⟨8, false⟩, ⟨2, true⟩, ⟨1, true⟩],
    .resolve 5 42 40 [⟨0, true⟩, ⟨8, true⟩, ⟨2, false⟩, ⟨1, true⟩],
    .resolve 5 39 43 [⟨0, false⟩, ⟨8, false⟩, ⟨2, false⟩, ⟨1, true⟩],
    .resolve 9 18 28 [⟨0, false⟩, ⟨8, false⟩, ⟨12, false⟩],
    .resolve 12 31 55 [⟨13, false⟩, ⟨0, false⟩, ⟨8, false⟩],
    .resolve 13 33 56 [⟨0, false⟩, ⟨8, false⟩, ⟨14, true⟩],
    .resolve 10 21 29 [⟨0, false⟩, ⟨2, false⟩, ⟨12, false⟩],
    .resolve 12 31 58 [⟨13, false⟩, ⟨0, false⟩, ⟨2, false⟩],
    .resolve 13 33 59 [⟨0, false⟩, ⟨2, false⟩, ⟨14, true⟩],
    .resolve 11 24 32 [⟨8, false⟩, ⟨2, false⟩, ⟨13, false⟩],
    .resolve 13 33 61 [⟨8, false⟩, ⟨2, false⟩, ⟨14, true⟩],
    .resolve 12 27 30 [⟨9, true⟩, ⟨10, true⟩, ⟨11, true⟩, ⟨13, true⟩],
    .resolve 13 63 34 [⟨9, true⟩, ⟨10, true⟩, ⟨11, true⟩, ⟨14, false⟩],
    .resolve 9 64 19 [⟨10, true⟩, ⟨11, true⟩, ⟨14, false⟩, ⟨0, true⟩],
    .resolve 10 65 22 [⟨11, true⟩, ⟨14, false⟩, ⟨0, true⟩], .resolve 11 66 25 [⟨0, true⟩, ⟨8, true⟩, ⟨14, false⟩],
    .resolve 11 66 26 [⟨0, true⟩, ⟨2, true⟩, ⟨14, false⟩],
    .resolve 9 64 20 [⟨10, true⟩, ⟨11, true⟩, ⟨14, false⟩, ⟨8, true⟩],
    .resolve 10 69 23 [⟨11, true⟩, ⟨14, false⟩, ⟨8, true⟩, ⟨2, true⟩],
    .resolve 11 70 25 [⟨8, true⟩, ⟨2, true⟩, ⟨14, false⟩]
  ]
  valid := by decide
  targets := [47, 48, 49, 50, 51, 52, 53, 54, 57, 60, 62, 67, 68, 71]
  targets_len := by decide
  targets_ok := by decide


/-! ### Single-Block Bit-Adder & OR-Chain Extension Compiler (`adderExtBlock`) -/

/-- Variable map from the compact `2 * n + 3` adder variables of `substLexLeDefsCNF ω` into the
uniform 12-slot-per-cell topological extension block `adderExtBlock ω` (`13 * n + 3` vars). -/
def adderVarMap (n k : Nat) : Fin (n + k + (2 * n + 3)) → Fin (n + k + (13 * n + 3)) := fun v =>
  if h1 : v.val < n + k then ⟨v.val, by omega⟩
  else if h2 : v.val < n + k + n then ⟨n + k + 12 * (v.val - (n + k)) + 5, by omega⟩
  else if h3 : v.val = n + k + n then ⟨n + k + 12 * n, by omega⟩
  else if h4 : v.val < n + k + (2 * n + 1) then ⟨n + k + 12 * (v.val - (n + k + n + 1)) + 11, by omega⟩
  else if h5 : v.val = n + k + (2 * n + 1) then ⟨n + k + 13 * n + 1, by omega⟩
  else ⟨n + k + 13 * n + 2, by omega⟩

/-- The `12` extension definitions for bit-adder cell `j < n` (at slots `12*j .. 12*j+11`),
placing `z_j` at `+5` and `c_j` at `+11` uniformly for both `j = 0` and `j ≥ 1`. -/
def adderCellDefs {n k : Nat} (ω : Fin n → Fin (n + k)) (j : Fin n) :
    List (ERExtKind (n + k + (13 * n + 3))) :=
  let vx : Fin (n + k + (13 * n + 3)) := ⟨(ω ⟨n - 1 - j.val, by omega⟩).val, by omega⟩
  let vy : Fin (n + k + (13 * n + 3)) := ⟨n - 1 - j.val, by omega⟩
  let base := n + k + 12 * j.val
  if hj : j.val = 0 then
    [ .constBit false, .constBit false, .constBit false
    , .andGate ⟨vx, true⟩ ⟨vy, true⟩
    , .andGate ⟨vx, false⟩ ⟨vy, false⟩
    , .andGate ⟨⟨base + 3, by omega⟩, false⟩ ⟨⟨base + 4, by omega⟩, false⟩
    , .constBit false, .constBit false, .constBit false, .constBit false, .constBit false
    , .andGate ⟨vx, true⟩ ⟨⟨base + 5, by omega⟩, true⟩ ]
  else
    let vci : Fin (n + k + (13 * n + 3)) := ⟨n + k + 12 * (j.val - 1) + 11, by omega⟩
    [ .andGate ⟨vx, true⟩ ⟨vy, true⟩
    , .andGate ⟨vx, false⟩ ⟨vy, false⟩
    , .andGate ⟨⟨base + 0, by omega⟩, false⟩ ⟨⟨base + 1, by omega⟩, false⟩
    , .andGate ⟨⟨base + 2, by omega⟩, true⟩ ⟨vci, true⟩
    , .andGate ⟨⟨base + 2, by omega⟩, false⟩ ⟨vci, false⟩
    , .andGate ⟨⟨base + 3, by omega⟩, false⟩ ⟨⟨base + 4, by omega⟩, false⟩
    , .andGate ⟨vx, true⟩ ⟨⟨base + 5, by omega⟩, true⟩
    , .andGate ⟨vx, true⟩ ⟨vci, true⟩
    , .andGate ⟨⟨base + 5, by omega⟩, true⟩ ⟨vci, true⟩
    , .andGate ⟨⟨base + 6, by omega⟩, false⟩ ⟨⟨base + 7, by omega⟩, false⟩
    , .andGate ⟨⟨base + 9, by omega⟩, true⟩ ⟨⟨base + 8, by omega⟩, false⟩
    , .copyLit ⟨⟨base + 10, by omega⟩, false⟩ ]

/-- List of `13 * n + 3` topological extension definitions for `adderExtBlock ω`. -/
def adderExtDefs {n k : Nat} (ω : Fin n → Fin (n + k)) :
    List (ERExtKind (n + k + (13 * n + 3))) :=
  ((List.finRange n).flatMap (adderCellDefs ω)) ++
  [if hn : n = 0 then .constBit true else .copyLit ⟨⟨n + k + 12 * (n - 1) + 11, by omega⟩, false⟩] ++
  ((List.finRange n).map fun i =>
    if hi : i.val = 0 then .copyLit ⟨⟨n + k + 12 * 0 + 5, by omega⟩, false⟩
    else .andGate ⟨⟨n + k + 12 * n + i.val, by omega⟩, true⟩
                  ⟨⟨n + k + 12 * i.val + 5, by omega⟩, false⟩) ++
  [ if hn : n = 0 then .constBit false else .copyLit ⟨⟨n + k + 12 * n + n, by omega⟩, false⟩
  , .andGate ⟨⟨n + k + 12 * n, by omega⟩, true⟩ ⟨⟨n + k + 13 * n + 1, by omega⟩, true⟩ ]

/-- Single topological `ExtAxiomBlock (n + k) (13 * n + 3)` defining all bit-adder cells,
`z_n`, the OR-chain `d ↔ ⋁_{i<n} z_i`, and `w ↔ z_n ∧ d` for `substLexLeDefsCNF ω`. -/
def adderExtBlock {n k : Nat} (ω : Fin n → Fin (n + k)) : ExtAxiomBlock (n + k) (13 * n + 3) where
  defs := adderExtDefs ω
  defs_len := by
    dsimp only [adderExtDefs]
    have hcell : ∀ j : Fin n, (adderCellDefs ω j).length = 12 := fun j => by
      dsimp only [adderCellDefs]; split_ifs <;> rfl
    have hflat : ∀ xs : List (Fin n), (xs.flatMap (adderCellDefs ω)).length = 12 * xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons x rest ih => simp [List.flatMap_cons, hcell x, ih]; omega
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
      List.length_finRange, hflat]; omega
  valid := by
    dsimp only [adderExtDefs]
    have hv_app : ∀ (idx : Nat) (a b : List (ERExtKind (n + k + (13 * n + 3)))),
        extKindsValid (n + k) (13 * n + 3) idx a = true →
        extKindsValid (n + k) (13 * n + 3) (idx + a.length) b = true →
        extKindsValid (n + k) (13 * n + 3) idx (a ++ b) = true := by
      intro idx a; induction a generalizing idx with
      | nil => intro _ _ hb; simpa using hb
      | cons d ar ih =>
          intro b ha hb
          simp only [List.cons_append, extKindsValid, Bool.and_eq_true] at ha ⊢
          exact ⟨ha.1, ih (idx + 1) b ha.2 (by simpa [Nat.add_assoc, Nat.add_comm 1] using hb)⟩
    have hcell_len : ∀ j : Fin n, (adderCellDefs ω j).length = 12 := fun j => by
      dsimp only [adderCellDefs]; split_ifs <;> rfl
    have hflat_len : ∀ xs : List (Fin n), (xs.flatMap (adderCellDefs ω)).length = 12 * xs.length := by
      intro xs; induction xs with
      | nil => rfl
      | cons x rest ihr => simp [List.flatMap_cons, hcell_len x, ihr]; omega
    have hcells : ∀ (m : Nat) (hm : m ≤ n),
        extKindsValid (n + k) (13 * n + 3) 0
          (((List.finRange n).take m).flatMap (adderCellDefs ω)) = true := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m' ih =>
          intro hm
          have htake : (List.finRange n).take (m' + 1) = (List.finRange n).take m' ++ [⟨m', by omega⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]; rfl
          rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
          have hlen_t : (((List.finRange n).take m').flatMap (adderCellDefs ω)).length = 12 * m' := by
            rw [hflat_len, List.length_take, List.length_finRange]; omega
          refine hv_app 0 _ _ (ih (by omega)) ?_
          rw [Nat.zero_add, hlen_t]; dsimp only [adderCellDefs]
          split_ifs with h0
          · simp only [extKindsValid, ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨trivial, trivial, trivial, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
              ⟨by omega, by omega⟩, trivial, trivial, trivial, trivial, trivial, ⟨by omega, by omega⟩, trivial⟩
          · simp only [extKindsValid, ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
              ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
              ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩,
              ⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by omega, trivial⟩
    have hcells_all : extKindsValid (n + k) (13 * n + 3) 0
        ((List.finRange n).flatMap (adderCellDefs ω)) = true := by
      simpa [List.take_of_length_le (by simp : (List.finRange n).length ≤ n)] using hcells n (Nat.le_refl _)
    have hcells_len : ((List.finRange n).flatMap (adderCellDefs ω)).length = 12 * n := by
      rw [hflat_len, List.length_finRange]
    have hzn : extKindsValid (n + k) (13 * n + 3) (12 * n)
        [if hn : n = 0 then .constBit true else .copyLit ⟨⟨n + k + 12 * (n - 1) + 11, by omega⟩, false⟩] = true := by
      split_ifs with hn
      · rfl
      · simp only [extKindsValid, ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨by omega, trivial⟩
    have hor : ∀ (m : Nat) (hm : m ≤ n),
        extKindsValid (n + k) (13 * n + 3) (12 * n + 1)
          (((List.finRange n).take m).map fun i =>
            if hi : i.val = 0 then .copyLit ⟨⟨n + k + 12 * 0 + 5, by omega⟩, false⟩
            else .andGate ⟨⟨n + k + 12 * n + i.val, by omega⟩, true⟩
                          ⟨⟨n + k + 12 * i.val + 5, by omega⟩, false⟩) = true := by
      intro m; induction m with
      | zero => intro _; rfl
      | succ m' ih =>
          intro hm
          have htake : (List.finRange n).take (m' + 1) = (List.finRange n).take m' ++ [⟨m', by omega⟩] := by
            rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
            rfl
          rw [htake, List.map_append, List.map_cons, List.map_nil]
          refine hv_app _ _ _ (ih (by omega)) ?_
          have hlen_m : (((List.finRange n).take m').map fun i : Fin n =>
              if hi : i.val = 0 then (ERExtKind.copyLit ⟨⟨n + k + 12 * 0 + 5, by omega⟩, false⟩ :
                ERExtKind (n + k + (13 * n + 3)))
              else .andGate ⟨⟨n + k + 12 * n + i.val, by omega⟩, true⟩
                            ⟨⟨n + k + 12 * i.val + 5, by omega⟩, false⟩).length = m' := by
            rw [List.length_map, List.length_take, List.length_finRange, Nat.min_eq_left (by omega)]
          rw [hlen_m]
          split_ifs with h0
          · simp only [extKindsValid, ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨by omega, trivial⟩
          · simp only [extKindsValid, ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨⟨by omega, by omega⟩, trivial⟩
    have hor_all : extKindsValid (n + k) (13 * n + 3) (12 * n + 1)
        ((List.finRange n).map fun i : Fin n =>
          if hi : i.val = 0 then (ERExtKind.copyLit ⟨⟨n + k + 12 * 0 + 5, by omega⟩, false⟩ :
            ERExtKind (n + k + (13 * n + 3)))
          else .andGate ⟨⟨n + k + 12 * n + i.val, by omega⟩, true⟩
                        ⟨⟨n + k + 12 * i.val + 5, by omega⟩, false⟩) = true := by
      simpa [List.take_of_length_le (by simp : (List.finRange n).length ≤ n)] using hor n (Nat.le_refl _)
    have hdw : extKindsValid (n + k) (13 * n + 3) (12 * n + 1 + n)
        [ if hn : n = 0 then (.constBit false : ERExtKind (n + k + (13 * n + 3)))
          else .copyLit ⟨⟨n + k + 12 * n + n, by omega⟩, false⟩
        , .andGate ⟨⟨n + k + 12 * n, by omega⟩, true⟩ ⟨⟨n + k + 13 * n + 1, by omega⟩, true⟩ ] = true := by
      split_ifs with hn <;> simp only [extKindsValid, ERExtKind.varsBelow, Bool.and_eq_true, decide_eq_true_eq]
      · exact ⟨trivial, ⟨by omega, by omega⟩, trivial⟩
      · exact ⟨by omega, ⟨by omega, by omega⟩, trivial⟩
    refine hv_app 0 _ _ (hv_app 0 _ _ (hv_app 0 _ _ hcells_all ?_) ?_) ?_
    · rw [Nat.zero_add, hcells_len]; exact hzn
    · rw [Nat.zero_add, List.length_append, hcells_len, List.length_singleton]; exact hor_all
    · rw [Nat.zero_add, List.length_append, List.length_append, hcells_len, List.length_singleton,
        List.length_map, List.length_finRange]; exact hdw

/-- Lookup helper: every extension definition at index `idx` of `B.defs` contributes its clauses
to `B.clauses`. -/
theorem extBlock_clauses_at {n k : Nat} (B : ExtAxiomBlock n k) (idx : Nat)
    (hidx : idx < k) (d : ERExtKind (n + k)) (hget : B.defs[idx]? = some d) :
    ∀ c ∈ d.clauses ⟨n + idx, by omega⟩, c ∈ B.clauses := by
  have hgo : ∀ (start : Nat) (ds : List (ERExtKind (n + k))) (j : Nat)
      (hsj : start + j < k), ds[j]? = some d →
      ∀ c ∈ d.clauses ⟨n + (start + j), by omega⟩, c ∈ extKindsClauses n k start ds := by
    intro start ds; induction ds generalizing start with
    | nil => intro j _ h; simp at h
    | cons hd tl ih =>
        intro j hj hget c hc
        cases j with
        | zero =>
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
            dsimp only [extKindsClauses]
            have hlt : n + start < n + k := by omega
            simp only [hlt, ↓reduceDIte]
            exact List.mem_append.mpr (Or.inl (by simpa using hc))
        | succ j' =>
            dsimp only [extKindsClauses]
            have hlt : n + start < n + k := by omega
            simp only [hlt, ↓reduceDIte]
            refine List.mem_append.mpr (Or.inr ?_)
            exact ih (start + 1) j' (by omega) (by simpa using hget) c
              (by simpa [Nat.add_assoc, Nat.add_comm 1] using hc)
  simpa [ExtAxiomBlock.clauses] using hgo 0 B.defs idx (by omega) hget


end PNP.ERPLSSimulatesG1Theorem
