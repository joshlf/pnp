/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BlackboardSpaceSimulations
import PNP.PebblingSubstitutionTimeSpace
import PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-!
# Algebraic Pebbling & Nullstellensatz Blackboard Space Core

Formalizes configurational Blackboard Nullstellensatz (`NSSpaceProof F cnf`) over every field
`[Field F]` alongside `PCRSpaceProof F` upper bounds and simulations for pebbling-substituted
XOR formulas (`pebXorCNF G` and `pebXorCNF (csTradeoffDAG k L m)`):

1. **Blackboard Nullstellensatz (`NSSpaceStep`, `NSSpaceProof`, `nsMonomialSpace`,
   `nsSpaceMaxDegree`):**
   - Unlike `PCRSpaceStep`, `NSSpaceStep` does not allow multiplying arbitrary derived blackboard
     polynomials by variables (`mulVarStep`); only pure monomial multiples of input clauses
     (`axiomMulStep`), Boolean axioms (`boolMulStep`), and twin-variable axioms (`twinMulStep`)
     may enter the blackboard alongside linear combinations (`linCombStep`) and memory erasures
     (`erase`).
   - `nsSpace_to_pcrSpace`: every `NSSpaceProof F cnf` compiles into a `PCRSpaceProof F cnf`
     preserving degree (`pcrSpaceMaxDegree ≤ nsSpaceMaxDegree`) and adding at most `6` to
     monomial space (`pcrMonomialSpace ≤ nsMonomialSpace + 6`).
   - `nsSpaceProof_sound`: soundness (`cnf.Unsatisfiable`) over every `[Field F]`.
2. **Esteban–Torán Tree-Resolution Simulation & Blackboard Resolution Bridge:**
   - `treeRes_to_nsSpace`: heavy-child-first simulation compiling any `TreeResProof cnf` into an
     `NSSpaceProof F cnf` with `nsMonomialSpace ≤ Nat.clog 2 p.tree.leaves + 8`.
   - `resSpace_to_pcrSpace`: direct space-preserving `ResSpaceProof cnf → PCRSpaceProof F cnf`
     simulation (`pcrMonomialSpace ≤ resClauseSpace + 6`).
3. **Constructive `PCR` Pebbling Upper Bounds Over Every Field:**
   - `pcrSimExactResolve`: width-exact `PCR` resolution simulator achieving degree
     `≤ max cL.length (max cR.length (c.length + 1))` and space overhead `≤ 6`.
   - `pcr_pebXorCNF_linear_size_const_degree`: over every `[Field F]`, `pebXorCNF G` has a
     `PCRSpaceProof F` of length `≤ 1000 * G.numVerts + 200` and degree `≤ 6`.
   - `pcr_csTradeoff_const_space_const_degree`: over every `[Field F]`, `pebXorCNF
     (csTradeoffDAG k L m)` has a `PCRSpaceProof F` of monomial space `≤ 22` and degree `≤ 6`.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.AlgebraicPebblingSpaceCore

open PNP.FiniteSearch PNP.SATCertificate
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.BlackboardProofSpaceCore
open PNP.BlackboardSpaceSimulations
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas

/-! ## Section 1: List, `MvPolynomial`, and Trace Utilities -/

private theorem bb_foldl_max_le {α : Type*} (f : α → Nat) (xs : List α) (init bound : Nat)
    (hinit : init ≤ bound) (hall : ∀ x ∈ xs, f x ≤ bound) :
    xs.foldl (fun acc x => max acc (f x)) init ≤ bound := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
      exact ih (max init (f x)) (max_le hinit (hall x List.mem_cons_self))
        (fun y hy => hall y (List.mem_cons_of_mem x hy))

private theorem bb_mem_le_foldl_max {α : Type*} (f : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) (init : Nat) :
    f x ≤ xs.foldl (fun acc y => max acc (f y)) init := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      have hmono : ∀ (zs : List α) (z0 : Nat), z0 ≤ zs.foldl (fun acc u => max acc (f u)) z0 := by
        intro zs z0
        induction zs generalizing z0 with
        | nil => exact le_refl _
        | cons z zs' ihz => exact le_trans (le_max_left z0 _) (ihz _)
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact le_trans (le_max_right init _) (hmono ys _)
      · exact ih hmem (max init (f y))

private theorem nodup_range_snoc (k r : Nat) (hr : k ≤ r) :
    (List.range k ++ [r]).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.nodup_range, List.nodup_singleton r, fun a ha b hb heq => ?_⟩
  rw [List.mem_range] at ha
  rw [List.mem_singleton] at hb
  omega

private theorem map_range_getD_eq {α : Type*} (xs : List α) (d : α) (n : Nat) (hn : n ≤ xs.length) :
    (List.range n).map (fun i => xs.getD i d) = xs.take n := by
  induction xs generalizing n with
  | nil =>
      cases n with
      | zero => rfl
      | succ k => simp at hn
  | cons x xs ih =>
      cases n with
      | zero => rfl
      | succ m =>
          have hm : m ≤ xs.length := by simpa using hn
          rw [List.range_succ_eq_map, List.map_cons, List.map_map]
          simp only [Function.comp_def, List.getD_cons_succ, List.getD_cons_zero, List.take_succ_cons]
          congr 1
          exact ih m hm

private theorem map_range_snoc_getD {α : Type*} (base scratch : List α) (x d : α)
    (idx : Nat) (hidx : (base ++ scratch ++ [x]).getD idx d = x) :
    (List.range base.length ++ [idx]).map (fun i => (base ++ scratch ++ [x]).getD i d) =
      base ++ [x] := by
  rw [List.map_append, List.map_singleton, hidx]
  congr 1
  have hlen : base.length ≤ (base ++ scratch ++ [x]).length := by simp
  have h1 := map_range_getD_eq (base ++ scratch ++ [x]) d base.length hlen
  rw [List.append_assoc, List.take_left' rfl] at h1
  simpa [List.append_assoc] using h1

private theorem cfgPCRMonomialSpace_append_singleton_le {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) (p : SparsePoly F m) {B : Nat} (hp : (pcrPolyMonomials p).card ≤ B) :
    cfgPCRMonomialSpace (cfg ++ [p]) ≤ cfgPCRMonomialSpace cfg + B := by
  dsimp only [cfgPCRMonomialSpace]
  rw [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
  omega

private theorem card_pcrPolyMonomials_pcrClausePoly_le_one {F : Type} [CommRing F] {n : Nat}
    (c : Clause n) : (pcrPolyMonomials (pcrClausePoly F c)).card ≤ 1 := by
  simpa [pcrClausePoly] using card_pcrPolyMonomials_le_length (pcrClausePoly F c)

private theorem pcrTwinLitVar_true {n : Nat} (v : Fin n) :
    pcrTwinLitVar ⟨v, true⟩ = ⟨n + v.val, by have := v.isLt; omega⟩ := rfl

private theorem pcrTwinLitVar_false {n : Nat} (v : Fin n) :
    pcrTwinLitVar ⟨v, false⟩ = ⟨v.val, by have := v.isLt; omega⟩ := rfl

private theorem cfgPCRMonomialSpace_erase_le {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F m)) (keep : List Nat) (hnodup : keep.Nodup)
    (hlt : ∀ i ∈ keep, i < cfg.length) :
    cfgPCRMonomialSpace (keep.map (fun i => cfg.getD i [])) ≤ cfgPCRMonomialSpace cfg := by
  classical
  dsimp only [cfgPCRMonomialSpace]
  let f : Fin cfg.length → Nat := fun j => (pcrPolyMonomials (cfg[j.val]'j.isLt)).card
  let toFin : { x : Nat // x ∈ keep } → Fin cfg.length := fun x => ⟨x.1, hlt x.1 x.2⟩
  have hinj : Function.Injective toFin := fun a b hab => Subtype.ext (congrArg Fin.val hab)
  have hndFin : (keep.attach.map toFin).Nodup := (List.nodup_attach.mpr hnodup).map hinj
  have hL : (List.map (fun p => (pcrPolyMonomials p).card)
      (keep.map (fun i => cfg.getD i []))).sum =
      ∑ j ∈ (keep.attach.map toFin).toFinset, f j := by
    rw [List.sum_toFinset _ hndFin, List.map_map, List.map_map]
    congr 1
    have hstep : ∀ (ks : List Nat) (hks : ∀ i ∈ ks, i < cfg.length),
        List.map ((fun p => (pcrPolyMonomials p).card) ∘ fun i => cfg.getD i []) ks =
        List.map (fun x : { x : Nat // x ∈ ks } =>
          (pcrPolyMonomials (cfg[x.1]'(hks x.1 x.2))).card) ks.attach := by
      intro ks hks
      induction ks with
      | nil => rfl
      | cons k ks' ihk =>
          simp only [List.map_cons, List.attach_cons, List.map_map, Function.comp_def]
          congr 1
          · have hk : k < cfg.length := hks k List.mem_cons_self
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
            rfl
          · exact ihk (fun y hy => hks y (List.mem_cons_of_mem k hy))
    exact hstep keep hlt
  have hR : (cfg.map (fun p => (pcrPolyMonomials p).card)).sum = ∑ j : Fin cfg.length, f j := by
    have hofFn : cfg.map (fun p => (pcrPolyMonomials p).card) = List.ofFn f := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp [f]
    rw [hofFn, List.sum_ofFn]
  rw [hL, hR]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem prod_map_X_eq_monomial {F : Type} [CommRing F] {m : Nat} (mon : List (Fin m)) :
    ((mon.map MvPolynomial.X).prod : MvPolynomial (Fin m) F) =
      MvPolynomial.monomial (mon.foldr (fun v acc => acc + Finsupp.single v 1) 0) 1 := by
  induction mon with
  | nil => simp
  | cons v vs ih =>
      simp only [List.map_cons, List.prod_cons, List.foldr_cons, ih]
      rw [← pow_one (MvPolynomial.X v : MvPolynomial (Fin m) F),
        MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]

private theorem eval_monomial_exp_sum {m : Nat} (mon : List (Fin m)) :
    ((mon.foldr (fun v acc => acc + Finsupp.single v 1) (0 : Fin m →₀ Nat)).sum fun _ e => e) =
      mon.length := by
  induction mon with
  | nil => simp
  | cons v vs ih =>
      simp only [List.foldr_cons, List.length_cons]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih,
        Finsupp.sum_single_index rfl]

private theorem totalDegree_monomial_mul_clausePoly {F : Type} [Field F] {n : Nat}
    (mon : List (Fin (2 * n))) (c : Clause n) :
    ((mon.map MvPolynomial.X).prod * sparsePolyToMvPoly (pcrClausePoly F c)).totalDegree =
      mon.length + c.length := by
  have hmap : c.map (fun l => MvPolynomial.X (pcrTwinLitVar l) :
      Lit n → MvPolynomial (Fin (2 * n)) F) = (c.map pcrTwinLitVar).map MvPolynomial.X := by
    rw [List.map_map]; rfl
  rw [sparsePolyToMvPoly_pcrClausePoly, hmap, ← List.prod_append, ← List.map_append,
    prod_map_X_eq_monomial]
  rw [MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : F) ≠ 0)]
  simpa [List.length_append, List.length_map] using eval_monomial_exp_sum (mon ++ c.map pcrTwinLitVar)

private theorem totalDegree_monomial_mul_bool {F : Type} [Field F] {m : Nat}
    (mon : List (Fin m)) (v : Fin m) :
    ((mon.map (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F)).prod *
        (MvPolynomial.X v ^ 2 - MvPolynomial.X v)).totalDegree =
      mon.length + 2 := by
  let s : Fin m →₀ Nat := mon.foldr (fun u acc => acc + Finsupp.single u 1) 0
  have hhs : ((mon.map MvPolynomial.X).prod : MvPolynomial (Fin m) F) = MvPolynomial.monomial s 1 :=
    prod_map_X_eq_monomial mon
  have hexp : ((mon.map MvPolynomial.X).prod * (MvPolynomial.X v ^ 2 - MvPolynomial.X v) :
      MvPolynomial (Fin m) F) =
      MvPolynomial.monomial (s + Finsupp.single v 2) 1 -
        MvPolynomial.monomial (s + Finsupp.single v 1) 1 := by
    rw [hhs, mul_sub, MvPolynomial.X_pow_eq_monomial,
      ← pow_one (MvPolynomial.X v : MvPolynomial (Fin m) F), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hexp]
  apply le_antisymm
  · rw [sub_eq_add_neg, ← (MvPolynomial.monomial (s + Finsupp.single v 1)).map_neg (1 : F)]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · rw [MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : F) ≠ 0)]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), eval_monomial_exp_sum,
        Finsupp.sum_single_index rfl]
    · rw [MvPolynomial.totalDegree_monomial _ (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0))]
      rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), eval_monomial_exp_sum,
        Finsupp.sum_single_index rfl]
      omega
  · have hne : s + Finsupp.single v 2 ≠ s + Finsupp.single v 1 := by
      intro h
      have hv := congrArg (fun f : Fin m →₀ Nat => f v) h
      simp at hv
    have hcoeff : (MvPolynomial.monomial (s + Finsupp.single v 2) (1 : F) -
        MvPolynomial.monomial (s + Finsupp.single v 1) 1).coeff (s + Finsupp.single v 2) = 1 := by
      simp [MvPolynomial.coeff_monomial, hne.symm]
    have hmem : s + Finsupp.single v 2 ∈
        (MvPolynomial.monomial (s + Finsupp.single v 2) (1 : F) -
          MvPolynomial.monomial (s + Finsupp.single v 1) 1).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    have hle := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), eval_monomial_exp_sum,
      Finsupp.sum_single_index rfl] at hle
    exact hle

private theorem totalDegree_monomial_mul_twin {F : Type} [Field F] {m : Nat}
    (mon : List (Fin m)) {v₁ v₂ : Fin m} (hvne : v₁ ≠ v₂) :
    ((mon.map (MvPolynomial.X : Fin m → MvPolynomial (Fin m) F)).prod *
        (MvPolynomial.X v₁ + MvPolynomial.X v₂ - 1)).totalDegree =
      mon.length + 1 := by
  let s : Fin m →₀ Nat := mon.foldr (fun u acc => acc + Finsupp.single u 1) 0
  have hhs : ((mon.map MvPolynomial.X).prod : MvPolynomial (Fin m) F) = MvPolynomial.monomial s 1 :=
    prod_map_X_eq_monomial mon
  have hexp : ((mon.map MvPolynomial.X).prod * (MvPolynomial.X v₁ + MvPolynomial.X v₂ - 1) :
      MvPolynomial (Fin m) F) =
      MvPolynomial.monomial (s + Finsupp.single v₁ 1) 1 +
        MvPolynomial.monomial (s + Finsupp.single v₂ 1) 1 -
        MvPolynomial.monomial s 1 := by
    rw [hhs, mul_sub, mul_add, mul_one,
      ← pow_one (MvPolynomial.X v₁ : MvPolynomial (Fin m) F), MvPolynomial.X_pow_eq_monomial,
      ← pow_one (MvPolynomial.X v₂ : MvPolynomial (Fin m) F), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, MvPolynomial.monomial_mul_monomial, one_mul]
  rw [hexp]
  apply le_antisymm
  · rw [sub_eq_add_neg, ← (MvPolynomial.monomial s).map_neg (1 : F)]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
    · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
      · rw [MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : F) ≠ 0),
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), eval_monomial_exp_sum,
          Finsupp.sum_single_index rfl]
      · rw [MvPolynomial.totalDegree_monomial _ (one_ne_zero : (1 : F) ≠ 0),
          Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), eval_monomial_exp_sum,
          Finsupp.sum_single_index rfl]
    · rw [MvPolynomial.totalDegree_monomial _ (neg_ne_zero.mpr (one_ne_zero : (1 : F) ≠ 0)),
        eval_monomial_exp_sum]
      omega
  · have hne12 : s + Finsupp.single v₁ 1 ≠ s + Finsupp.single v₂ 1 := by
      intro h
      have hv := congrArg (fun f : Fin m →₀ Nat => f v₁) h
      simp [hvne] at hv
    have hne1s : s + Finsupp.single v₁ 1 ≠ s := by
      intro h
      have hv := congrArg (fun f : Fin m →₀ Nat => f v₁) h
      simp at hv
    have hcoeff : (MvPolynomial.monomial (s + Finsupp.single v₁ 1) (1 : F) +
        MvPolynomial.monomial (s + Finsupp.single v₂ 1) 1 -
        MvPolynomial.monomial s 1).coeff (s + Finsupp.single v₁ 1) = 1 := by
      simp [MvPolynomial.coeff_monomial, hne12.symm, hne1s.symm]
    have hmem : s + Finsupp.single v₁ 1 ∈
        (MvPolynomial.monomial (s + Finsupp.single v₁ 1) (1 : F) +
          MvPolynomial.monomial (s + Finsupp.single v₂ 1) 1 -
          MvPolynomial.monomial s 1).support :=
      MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; exact one_ne_zero)
    have hle := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), eval_monomial_exp_sum,
      Finsupp.sum_single_index rfl] at hle
    exact hle

private theorem pcrPolyDegree_append {F : Type} [CommRing F] {m : Nat}
    (p q : SparsePoly F m) :
    pcrPolyDegree (p ++ q) ≤ max (pcrPolyDegree p) (pcrPolyDegree q) := by
  dsimp only [pcrPolyDegree]
  have hadd : sparsePolyToMvPoly (p ++ q) = sparsePolyToMvPoly p + sparsePolyToMvPoly q := by
    dsimp only [sparsePolyToMvPoly, SparsePoly.evalHom]
    rw [List.map_append, List.sum_append]
  rw [hadd]
  exact MvPolynomial.totalDegree_add _ _

private theorem pcrPolyDegree_le_of_all_len {F : Type} [CommRing F] {m : Nat}
    (p : SparsePoly F m) (d : Nat) (h : ∀ tm ∈ p, tm.2.length ≤ d) :
    pcrPolyDegree p ≤ d := by
  induction p with
  | nil =>
      dsimp only [pcrPolyDegree, sparsePolyToMvPoly, SparsePoly.evalHom]
      simp
  | cons tm rest ih =>
      rcases tm with ⟨c, mon⟩
      have hhead : pcrPolyDegree [(c, mon)] ≤ d := by
        dsimp only [pcrPolyDegree, sparsePolyToMvPoly, SparsePoly.evalHom]
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, Nat.zero_add]
        have hmon : (mon.map MvPolynomial.X : List (MvPolynomial (Fin m) F)).prod.totalDegree ≤
            mon.length := by
          clear ih h c
          induction mon with
          | nil => simp
          | cons v vs ihv =>
              simp only [List.map_cons, List.prod_cons, List.length_cons]
              refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
              have hv : (MvPolynomial.X v : MvPolynomial (Fin m) F).totalDegree ≤ 1 :=
                totalDegree_X_le_one _
              omega
        exact le_trans hmon (h (c, mon) List.mem_cons_self)
      have htail := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      exact le_trans (pcrPolyDegree_append [(c, mon)] rest) (max_le hhead htail)

private theorem pcrTraceMaxDegree_le_of_step_poly {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F (2 * m))) (ss : List (PCRSpaceStep F m)) (D : Nat)
    (hcfg : cfgPCRMaxDegree cfg ≤ D)
    (hstep : ∀ s ∈ ss, match s with
      | .zeroStep | .erase _ => True
      | .axiomClause _ p | .boolStep _ p | .twinStep _ p
      | .linCombStep _ _ _ _ p | .mulVarStep _ _ p => pcrPolyDegree p ≤ D) :
    pcrTraceMaxDegree cfg ss ≤ D := by
  refine bb_foldl_max_le cfgPCRMaxDegree (pcrSpaceTrace cfg ss) 0 D (Nat.zero_le D) ?_
  intro c hc
  induction ss generalizing cfg with
  | nil =>
      dsimp only [pcrSpaceTrace] at hc
      rw [List.mem_singleton] at hc; subst hc; exact hcfg
  | cons s rest ih =>
      dsimp only [pcrSpaceTrace] at hc
      rcases List.mem_cons.mp hc with rfl | htail
      · exact hcfg
      · refine ih (s.next cfg) ?_ (fun s' hs' => hstep s' (List.mem_cons_of_mem s hs')) htail
        have hcur := hstep s List.mem_cons_self
        cases s with
        | zeroStep =>
            dsimp only [PCRSpaceStep.next, cfgPCRMaxDegree] at hcfg ⊢
            rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            refine max_le hcfg ?_
            dsimp only [pcrPolyDegree, sparsePolyToMvPoly, SparsePoly.evalHom]
            simp
        | axiomClause _ p | boolStep _ p | twinStep _ p
        | linCombStep _ _ _ _ p | mulVarStep _ _ p =>
            dsimp only [PCRSpaceStep.next, cfgPCRMaxDegree] at hcfg ⊢
            rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            exact max_le hcfg hcur
        | erase keep =>
            dsimp only [PCRSpaceStep.next, cfgPCRMaxDegree] at hcfg ⊢
            refine bb_foldl_max_le id _ 0 D (Nat.zero_le D) ?_
            intro d hd
            rw [List.mem_map] at hd
            obtain ⟨q, hq, rfl⟩ := hd
            rw [List.mem_map] at hq
            obtain ⟨i, _, rfl⟩ := hq
            by_cases hi : i < cfg.length
            · have heq : cfg.getD i [] = cfg[i]'hi := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
              rw [heq]
              exact le_trans (bb_mem_le_foldl_max id
                (List.mem_map.mpr ⟨cfg[i]'hi, List.getElem_mem hi, rfl⟩) 0) hcfg
            · have heq : cfg.getD i [] = [] := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
              rw [heq]
              dsimp only [pcrPolyDegree, sparsePolyToMvPoly, SparsePoly.evalHom]
              simp

private theorem pcrTraceMaxDegree_append_le {F : Type} [CommRing F] {m : Nat}
    (cfg : List (SparsePoly F (2 * m))) (s₁ s₂ : List (PCRSpaceStep F m)) {D : Nat}
    (h1 : pcrTraceMaxDegree cfg s₁ ≤ D)
    (h2 : pcrTraceMaxDegree (pcrSpaceRun cfg s₁) s₂ ≤ D) :
    pcrTraceMaxDegree cfg (s₁ ++ s₂) ≤ D := by
  refine bb_foldl_max_le cfgPCRMaxDegree (pcrSpaceTrace cfg (s₁ ++ s₂)) 0 D (Nat.zero_le D) ?_
  intro c hc
  rcases mem_pcrSpaceTrace_append cfg s₁ s₂ hc with hL | hR
  · exact le_trans (bb_mem_le_foldl_max cfgPCRMaxDegree hL 0) h1
  · exact le_trans (bb_mem_le_foldl_max cfgPCRMaxDegree hR 0) h2

/-! ## Section 2: Genuine Blackboard Nullstellensatz (`NSSpaceProof`) -/

/-- A single configuration transition step in Blackboard Nullstellensatz (`NS`) over `Fin n`.
Unlike `PCRSpaceStep`, `NSSpaceStep` omits `mulVarStep` on arbitrary blackboard polynomials:
only monomial multiples of input clauses, Boolean axioms, and twin-literal axioms may be added,
alongside linear combinations of stored polynomials and memory erasure. -/
inductive NSSpaceStep (F : Type) (n : Nat) where
  | zeroStep
  | axiomMulStep (c : Clause n) (mon : List (Fin (2 * n))) (p : SparsePoly F (2 * n))
  | boolMulStep (v : Fin (2 * n)) (mon : List (Fin (2 * n))) (p : SparsePoly F (2 * n))
  | twinMulStep (v : Fin n) (mon : List (Fin (2 * n))) (p : SparsePoly F (2 * n))
  | linCombStep (a b : F) (i j : Nat) (p : SparsePoly F (2 * n))
  | erase (keep : List Nat)

/-- Apply one `NSSpaceStep` to a Nullstellensatz blackboard configuration `cfg`. -/
def NSSpaceStep.next {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n))) :
    NSSpaceStep F n → List (SparsePoly F (2 * n))
  | .zeroStep => cfg ++ [[]]
  | .axiomMulStep _ _ p => cfg ++ [p]
  | .boolMulStep _ _ p => cfg ++ [p]
  | .twinMulStep _ _ p => cfg ++ [p]
  | .linCombStep _ _ _ _ p => cfg ++ [p]
  | .erase keep => keep.map (fun i => cfg.getD i [])

/-- Validity predicate for a single `NSSpaceStep` against `cnf` and `cfg`. -/
noncomputable def NSSpaceStep.Valid {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (cfg : List (SparsePoly F (2 * n))) : NSSpaceStep F n → Prop
  | .zeroStep => True
  | .axiomMulStep c mon p =>
      c ∈ cnf ∧
      sparsePolyToMvPoly p =
        (mon.map MvPolynomial.X).prod * sparsePolyToMvPoly (pcrClausePoly F c)
  | .boolMulStep v mon p =>
      sparsePolyToMvPoly p =
        (mon.map MvPolynomial.X).prod * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)
  | .twinMulStep v mon p =>
      sparsePolyToMvPoly p =
        (mon.map MvPolynomial.X).prod *
          (MvPolynomial.X ⟨v.val, by omega⟩ + MvPolynomial.X ⟨n + v.val, by omega⟩ - 1)
  | .linCombStep a b i j p =>
      ∃ (hi : i < cfg.length) (hj : j < cfg.length),
        sparsePolyToMvPoly p =
          MvPolynomial.C a * sparsePolyToMvPoly (cfg[i]'hi) +
          MvPolynomial.C b * sparsePolyToMvPoly (cfg[j]'hj)
  | .erase keep => keep.Nodup ∧ ∀ i ∈ keep, i < cfg.length

/-- Final Nullstellensatz blackboard configuration after executing `ss` from `cfg`. -/
def nsSpaceRun {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n))) :
    List (NSSpaceStep F n) → List (SparsePoly F (2 * n))
  | [] => cfg
  | s :: ss => nsSpaceRun (s.next cfg) ss

/-- Trace of Nullstellensatz configurations `[𝕄₀, ..., 𝕄_T]` generated from `cfg` by `ss`. -/
def nsSpaceTrace {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n))) :
    List (NSSpaceStep F n) → List (List (SparsePoly F (2 * n)))
  | [] => [cfg]
  | s :: ss => cfg :: nsSpaceTrace (s.next cfg) ss

/-- Sequential validity of an `NSSpaceStep` list starting from `cfg`. -/
noncomputable def nsSpaceValid {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (cfg : List (SparsePoly F (2 * n))) : List (NSSpaceStep F n) → Prop
  | [] => True
  | s :: ss => s.Valid cnf cfg ∧ nsSpaceValid cnf (s.next cfg) ss

/-- `nsSpaceRun` distributes over step list concatenation. -/
theorem nsSpaceRun_append {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n)))
    (s₁ s₂ : List (NSSpaceStep F n)) :
    nsSpaceRun cfg (s₁ ++ s₂) = nsSpaceRun (nsSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons s ss ih => simp only [List.cons_append, nsSpaceRun, ih]

/-- `nsSpaceValid` splits across step list concatenation. -/
theorem nsSpaceValid_append {F : Type} [CommRing F] {n : Nat} (cnf : CNF n)
    (cfg : List (SparsePoly F (2 * n))) (s₁ s₂ : List (NSSpaceStep F n)) :
    nsSpaceValid cnf cfg (s₁ ++ s₂) ↔
      nsSpaceValid cnf cfg s₁ ∧ nsSpaceValid cnf (nsSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => simp [nsSpaceValid, nsSpaceRun]
  | cons s ss ih => simp only [List.cons_append, nsSpaceValid, nsSpaceRun, ih, and_assoc]

/-- Splitting `nsSpaceTrace` along `s₁ ++ s₂`. -/
theorem mem_nsSpaceTrace_append {F : Type} {n : Nat} (cfg : List (SparsePoly F (2 * n)))
    (s₁ s₂ : List (NSSpaceStep F n)) {m : List (SparsePoly F (2 * n))}
    (hm : m ∈ nsSpaceTrace cfg (s₁ ++ s₂)) :
    m ∈ nsSpaceTrace cfg s₁ ∨ m ∈ nsSpaceTrace (nsSpaceRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons s ss ih =>
      simp only [List.cons_append, nsSpaceTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih (s.next cfg) hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Maximum term space attained along `nsSpaceTrace cfg ss`. -/
noncomputable def nsTraceTermSpace {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (ss : List (NSSpaceStep F n)) : Nat :=
  (nsSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgPCRTermSpace m)) 0

/-- Maximum monomial space attained along `nsSpaceTrace cfg ss`. -/
noncomputable def nsTraceMonomialSpace {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (ss : List (NSSpaceStep F n)) : Nat :=
  (nsSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgPCRMonomialSpace m)) 0

/-- Maximum polynomial degree attained along `nsSpaceTrace cfg ss`. -/
noncomputable def nsTraceMaxDegree {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (ss : List (NSSpaceStep F n)) : Nat :=
  (nsSpaceTrace cfg ss).foldl (fun acc m => max acc (cfgPCRMaxDegree m)) 0

/-- Bound `nsTraceTermSpace` uniformly across all trace configurations. -/
theorem nsTraceTermSpace_le {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (ss : List (NSSpaceStep F n)) (B : Nat)
    (h : ∀ m ∈ nsSpaceTrace cfg ss, cfgPCRTermSpace m ≤ B) :
    nsTraceTermSpace cfg ss ≤ B :=
  bb_foldl_max_le cfgPCRTermSpace (nsSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Bound `nsTraceMonomialSpace` uniformly across all trace configurations. -/
theorem nsTraceMonomialSpace_le {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (ss : List (NSSpaceStep F n)) (B : Nat)
    (h : ∀ m ∈ nsSpaceTrace cfg ss, cfgPCRMonomialSpace m ≤ B) :
    nsTraceMonomialSpace cfg ss ≤ B :=
  bb_foldl_max_le cfgPCRMonomialSpace (nsSpaceTrace cfg ss) 0 B (Nat.zero_le B) h

/-- Composition bound for `nsTraceMonomialSpace` along `s₁ ++ s₂`. -/
theorem nsTraceMonomialSpace_append_le {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (s₁ s₂ : List (NSSpaceStep F n)) {B : Nat}
    (h1 : nsTraceMonomialSpace cfg s₁ ≤ B)
    (h2 : nsTraceMonomialSpace (nsSpaceRun cfg s₁) s₂ ≤ B) :
    nsTraceMonomialSpace cfg (s₁ ++ s₂) ≤ B := by
  apply nsTraceMonomialSpace_le
  intro m hm
  rcases mem_nsSpaceTrace_append cfg s₁ s₂ hm with hL | hR
  · exact le_trans (bb_mem_le_foldl_max cfgPCRMonomialSpace hL 0) h1
  · exact le_trans (bb_mem_le_foldl_max cfgPCRMonomialSpace hR 0) h2

/-- A configurational blackboard Nullstellensatz (`NS`) refutation of `cnf` over field `F`
starting from `𝕄₀ = []`. -/
structure NSSpaceProof (F : Type) [Field F] {n : Nat} (cnf : CNF n) where
  steps : List (NSSpaceStep F n)
  valid : nsSpaceValid cnf [] steps
  derives_one : ∃ p ∈ nsSpaceRun [] steps, sparsePolyToMvPoly p = 1

/-- Term space of an `NSSpaceProof` (`max_t |terms(𝕄_t)|`). -/
noncomputable def nsTermSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : NSSpaceProof F cnf) : Nat :=
  nsTraceTermSpace [] π.steps

/-- Monomial space of an `NSSpaceProof` (`max_t ∑_{p ∈ 𝕄_t} |monomials(p)|`). -/
noncomputable def nsMonomialSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : NSSpaceProof F cnf) : Nat :=
  nsTraceMonomialSpace [] π.steps

/-- Maximum polynomial degree attained along an `NSSpaceProof`. -/
noncomputable def nsSpaceMaxDegree {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : NSSpaceProof F cnf) : Nat :=
  nsTraceMaxDegree [] π.steps

/-- Step count (length) of an `NSSpaceProof`. -/
def nsLength {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : NSSpaceProof F cnf) : Nat :=
  π.steps.length

/-- Every configuration in an `NSSpaceProof` trace has monomial space `≤ nsMonomialSpace π`. -/
theorem cfgPCRMonomialSpace_le_nsMonomialSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : NSSpaceProof F cnf) {m : List (SparsePoly F (2 * n))}
    (hm : m ∈ nsSpaceTrace [] π.steps) :
    cfgPCRMonomialSpace m ≤ nsMonomialSpace π :=
  bb_mem_le_foldl_max cfgPCRMonomialSpace hm 0

/-- Every configuration in an `NSSpaceProof` trace has degree `≤ nsSpaceMaxDegree π`. -/
theorem cfgPCRMaxDegree_le_nsSpaceMaxDegree {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : NSSpaceProof F cnf) {m : List (SparsePoly F (2 * n))}
    (hm : m ∈ nsSpaceTrace [] π.steps) :
    cfgPCRMaxDegree m ≤ nsSpaceMaxDegree π :=
  bb_mem_le_foldl_max cfgPCRMaxDegree hm 0

/-- Term space is always bounded above by monomial space: `nsTermSpace π ≤ nsMonomialSpace π`. -/
theorem nsTermSpace_le_nsMonomialSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : NSSpaceProof F cnf) :
    nsTermSpace π ≤ nsMonomialSpace π := by
  apply nsTraceTermSpace_le
  intro m hm
  exact le_trans (cfgPCRTermSpace_le_cfgPCRMonomialSpace m)
    (cfgPCRMonomialSpace_le_nsMonomialSpace π hm)

private theorem list_forall₂_poly_monomialSpace_eq {F : Type} [CommRing F] {m : Nat}
    {xs ys : List (SparsePoly F m)}
    (hrel : List.Forall₂ (fun p q => sparsePolyToMvPoly p = sparsePolyToMvPoly q) xs ys) :
    cfgPCRMonomialSpace xs = cfgPCRMonomialSpace ys := by
  induction hrel with
  | nil => rfl
  | @cons x y _ _ hxy _ ih =>
      simp only [cfgPCRMonomialSpace, List.map_cons, List.sum_cons] at ih ⊢
      have hcard : (pcrPolyMonomials x).card = (pcrPolyMonomials y).card := by
        dsimp only [pcrPolyMonomials]; rw [hxy]
      omega

private theorem list_forall₂_poly_maxDegree_eq {F : Type} [CommRing F] {m : Nat}
    {xs ys : List (SparsePoly F m)}
    (hrel : List.Forall₂ (fun p q => sparsePolyToMvPoly p = sparsePolyToMvPoly q) xs ys) :
    cfgPCRMaxDegree xs = cfgPCRMaxDegree ys := by
  dsimp only [cfgPCRMaxDegree]
  have hmap : xs.map pcrPolyDegree = ys.map pcrPolyDegree := by
    induction hrel with
    | nil => rfl
    | cons hxy _ ih =>
        simp only [List.map_cons, ih]
        congr 1
        dsimp only [pcrPolyDegree]; rw [hxy]
  rw [hmap]

private noncomputable def pcrBuildMonomialProd {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (ax : SparsePoly F (2 * n)) (D : Nat) :
    ∀ (rem acc : List (Fin (2 * n))) (cur : SparsePoly F (2 * n)),
      sparsePolyToMvPoly cur = (acc.map MvPolynomial.X).prod * sparsePolyToMvPoly ax →
      cur.length ≤ 3 →
      pcrPolyDegree cur ≤ D →
      (∀ suf : List (Fin (2 * n)), suf.length ≤ rem.length + acc.length →
        ((suf.map MvPolynomial.X).prod * sparsePolyToMvPoly ax).totalDegree ≤ D) →
      { out : List (PCRSpaceStep F n) × SparsePoly F (2 * n) //
        pcrSpaceValid cnf (base ++ [cur]) out.1 ∧
        pcrSpaceRun (base ++ [cur]) out.1 = base ++ [out.2] ∧
        sparsePolyToMvPoly out.2 =
          ((rem.reverse ++ acc).map MvPolynomial.X).prod * sparsePolyToMvPoly ax ∧
        pcrTraceMonomialSpace (base ++ [cur]) out.1 ≤ cfgPCRMonomialSpace base + 6 ∧
        pcrTraceMaxDegree (base ++ [cur]) out.1 ≤ max (cfgPCRMaxDegree base) D }
  | [], acc, cur, hcur, hcardLen, hdeg, _ =>
      ⟨([], cur), trivial, rfl, by simpa using hcur,
        by
          apply pcrTraceMonomialSpace_le
          intro m hm
          simp only [pcrSpaceTrace, List.mem_singleton] at hm
          subst hm
          exact le_trans (cfgPCRMonomialSpace_append_singleton_le base cur
            (le_trans (card_pcrPolyMonomials_le_length cur) hcardLen)) (by omega),
        by
          apply pcrTraceMaxDegree_le_of_step_poly
          · dsimp only [cfgPCRMaxDegree]
            rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            exact max_le (le_max_left _ _) (le_trans hdeg (le_max_right _ _))
          · intro s hs; cases hs⟩
  | u :: us, acc, cur, hcur, hcardLen, hdeg, hbound => by
      let nextPoly : SparsePoly F (2 * n) := cur.map (fun tm => (tm.1, u :: tm.2))
      have hnextMv : sparsePolyToMvPoly nextPoly =
          MvPolynomial.X u * sparsePolyToMvPoly cur := by
        clear hcur hcardLen hdeg hbound
        dsimp only [nextPoly, sparsePolyToMvPoly, SparsePoly.evalHom]
        induction cur with
        | nil => simp
        | cons tm rest ih =>
            simp only [List.map_cons, List.sum_cons, List.prod_cons, mul_add, ih]
            congr 1
            ring
      have hnextLen : nextPoly.length ≤ 3 := by
        simpa [nextPoly] using hcardLen
      have hcard : (pcrPolyMonomials cur).card ≤ 3 :=
        le_trans (card_pcrPolyMonomials_le_length cur) hcardLen
      have hnextCard : (pcrPolyMonomials nextPoly).card ≤ 3 :=
        le_trans (card_pcrPolyMonomials_le_length nextPoly) hnextLen
      have hnextDeg : pcrPolyDegree nextPoly ≤ D := by
        dsimp only [pcrPolyDegree]
        rw [hnextMv, hcur, ← mul_assoc, ← List.prod_cons, ← List.map_cons]
        exact hbound (u :: acc) (by simp)
      let s1 : PCRSpaceStep F n := .mulVarStep u base.length nextPoly
      have hs1 : s1.Valid cnf (base ++ [cur]) := by
        refine ⟨by simp, ?_⟩
        simp only [List.getElem_append_right (Nat.le_refl base.length), Nat.sub_self,
          List.getElem_cons_zero]
        exact hnextMv
      let cfg1 := base ++ [cur, nextPoly]
      have hcfg1 : s1.next (base ++ [cur]) = cfg1 := by
        simp [s1, PCRSpaceStep.next, List.append_assoc, cfg1]
      let keep := List.range base.length ++ [base.length + 1]
      let s2 : PCRSpaceStep F n := .erase keep
      have hs2 : s2.Valid cnf cfg1 := by
        refine ⟨nodup_range_snoc base.length (base.length + 1) (by omega), fun i hi => ?_⟩
        simp only [cfg1, List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_append.mp hi with h1 | h2
        · have := List.mem_range.mp h1; omega
        · simp only [List.mem_singleton] at h2; omega
      have hcfg2 : s2.next cfg1 = base ++ [nextPoly] := by
        dsimp only [s2, PCRSpaceStep.next, keep]
        have := map_range_snoc_getD base [cur] nextPoly [] (base.length + 1) (by simp)
        simpa [cfg1, List.append_assoc] using this
      have hnextEqAcc : sparsePolyToMvPoly nextPoly =
          ((u :: acc).map MvPolynomial.X).prod * sparsePolyToMvPoly ax := by
        rw [hnextMv, hcur, ← mul_assoc, ← List.prod_cons, ← List.map_cons]
      have hbound' : ∀ suf : List (Fin (2 * n)), suf.length ≤ us.length + (u :: acc).length →
          ((suf.map MvPolynomial.X).prod * sparsePolyToMvPoly ax).totalDegree ≤ D := by
        intro suf hsuf
        exact hbound suf (by simp only [List.length_cons] at hsuf ⊢; omega)
      let tail := pcrBuildMonomialProd cnf base ax D us (u :: acc) nextPoly
        hnextEqAcc hnextLen hnextDeg hbound'
      refine ⟨([s1, s2] ++ tail.1.1, tail.1.2), ?_, ?_, ?_, ?_, ?_⟩
      · rw [pcrSpaceValid_append]
        refine ⟨⟨hs1, by rw [hcfg1]; exact hs2, trivial⟩, ?_⟩
        dsimp only [pcrSpaceRun]; rw [hcfg1, hcfg2]; exact tail.2.1
      · rw [pcrSpaceRun_append]
        dsimp only [pcrSpaceRun]; rw [hcfg1, hcfg2]; exact tail.2.2.1
      · rw [tail.2.2.2.1]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      · apply pcrTraceMonomialSpace_append_le
        · apply pcrTraceMonomialSpace_le
          intro m hm
          dsimp only [pcrSpaceTrace] at hm
          rw [hcfg1, hcfg2] at hm
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          have h1 := cfgPCRMonomialSpace_append_singleton_le base cur hcard
          have h2 : cfgPCRMonomialSpace cfg1 ≤ cfgPCRMonomialSpace (base ++ [cur]) + 3 := by
            have := cfgPCRMonomialSpace_append_singleton_le (base ++ [cur]) nextPoly hnextCard
            simpa [cfg1, List.append_assoc] using this
          have h3 := cfgPCRMonomialSpace_append_singleton_le base nextPoly hnextCard
          rcases hm with rfl | rfl | rfl <;> omega
        · dsimp only [pcrSpaceRun]; rw [hcfg1, hcfg2]; exact tail.2.2.2.2.1
      · apply pcrTraceMaxDegree_append_le
        · apply pcrTraceMaxDegree_le_of_step_poly
          · dsimp only [cfgPCRMaxDegree]
            rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
              List.foldl_nil]
            exact max_le (le_max_left _ _) (le_trans hdeg (le_max_right _ _))
          · intro s hs
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
            rcases hs with rfl | rfl
            · exact le_trans hnextDeg (le_max_right _ _)
            · trivial
        · dsimp only [pcrSpaceRun]; rw [hcfg1, hcfg2]; exact tail.2.2.2.2.2

private noncomputable def pcrSimNSAxMul {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (c : Clause n) (hc : c ∈ cnf)
    (mon : List (Fin (2 * n))) (p : SparsePoly F (2 * n))
    (hp : sparsePolyToMvPoly p =
      (mon.map MvPolynomial.X).prod * sparsePolyToMvPoly (pcrClausePoly F c)) :
    { out : List (PCRSpaceStep F n) × SparsePoly F (2 * n) //
      pcrSpaceValid cnf base out.1 ∧
      pcrSpaceRun base out.1 = base ++ [out.2] ∧
      sparsePolyToMvPoly out.2 = sparsePolyToMvPoly p ∧
      pcrTraceMonomialSpace base out.1 ≤ cfgPCRMonomialSpace base + 6 ∧
      pcrTraceMaxDegree base out.1 ≤ max (cfgPCRMaxDegree base) (pcrPolyDegree p) } := by
  let ax := pcrClausePoly F c
  let s0 : PCRSpaceStep F n := .axiomClause c ax
  have hs0 : s0.Valid cnf base := ⟨hc, rfl⟩
  have haxCard : (pcrPolyMonomials ax).card ≤ 3 :=
    le_trans (card_pcrPolyMonomials_pcrClausePoly_le_one _) (by omega)
  let D := pcrPolyDegree p
  have hpDeg : D = mon.length + c.length := by
    dsimp only [D, pcrPolyDegree]
    rw [hp]
    exact totalDegree_monomial_mul_clausePoly mon c
  have haxDeg : pcrPolyDegree ax ≤ D := by
    dsimp only [pcrPolyDegree, ax]
    have h0 := totalDegree_monomial_mul_clausePoly (F := F) ([] : List (Fin (2 * n))) c
    simp only [List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.zero_add] at h0
    rw [h0, hpDeg]; omega
  have hbound : ∀ suf : List (Fin (2 * n)), suf.length ≤ mon.reverse.length + 0 →
      ((suf.map MvPolynomial.X).prod * sparsePolyToMvPoly ax).totalDegree ≤ D := by
    intro suf hsuf
    rw [totalDegree_monomial_mul_clausePoly]
    rw [hpDeg]
    rw [List.length_reverse] at hsuf
    omega
  let tail := pcrBuildMonomialProd cnf base ax D mon.reverse [] ax
    (by simp) (by simp [ax, pcrClausePoly]) haxDeg hbound
  refine ⟨([s0] ++ tail.1.1, tail.1.2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pcrSpaceValid_append]
    exact ⟨⟨hs0, trivial⟩, by simp only [pcrSpaceRun, s0, PCRSpaceStep.next]; exact tail.2.1⟩
  · rw [pcrSpaceRun_append]
    simpa [pcrSpaceRun, s0, PCRSpaceStep.next] using tail.2.2.1
  · rw [tail.2.2.2.1, hp]
    simp [ax]
  · apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_le
      intro m hm
      simp only [pcrSpaceTrace, s0, PCRSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · omega
      · exact le_trans (cfgPCRMonomialSpace_append_singleton_le base ax haxCard) (by omega)
    · simpa [pcrSpaceRun, s0, PCRSpaceStep.next] using tail.2.2.2.2.1
  · apply pcrTraceMaxDegree_append_le
    · apply pcrTraceMaxDegree_le_of_step_poly _ _ _ (le_max_left _ _)
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact le_trans haxDeg (le_max_right _ _)
    · simpa [pcrSpaceRun, s0, PCRSpaceStep.next] using tail.2.2.2.2.2

private noncomputable def pcrSimNSBoolMul {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (v : Fin (2 * n))
    (mon : List (Fin (2 * n))) (p : SparsePoly F (2 * n))
    (hp : sparsePolyToMvPoly p =
      (mon.map MvPolynomial.X).prod * (MvPolynomial.X v ^ 2 - MvPolynomial.X v)) :
    { out : List (PCRSpaceStep F n) × SparsePoly F (2 * n) //
      pcrSpaceValid cnf base out.1 ∧
      pcrSpaceRun base out.1 = base ++ [out.2] ∧
      sparsePolyToMvPoly out.2 = sparsePolyToMvPoly p ∧
      pcrTraceMonomialSpace base out.1 ≤ cfgPCRMonomialSpace base + 6 ∧
      pcrTraceMaxDegree base out.1 ≤ max (cfgPCRMaxDegree base) (pcrPolyDegree p) } := by
  let ax : SparsePoly F (2 * n) := [(1, [v, v]), (-1, [v])]
  have haxMv : sparsePolyToMvPoly ax = MvPolynomial.X v ^ 2 - MvPolynomial.X v := by
    simp only [ax, sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one,
      map_one, map_neg, one_mul, neg_one_mul]
    ring
  let s0 : PCRSpaceStep F n := .boolStep v ax
  have hs0 : s0.Valid cnf base := haxMv
  have haxCard : (pcrPolyMonomials ax).card ≤ 3 :=
    le_trans (card_pcrPolyMonomials_le_length ax) (by simp [ax])
  let D := pcrPolyDegree p
  have hpDeg : D = mon.length + 2 := by
    dsimp only [D, pcrPolyDegree]
    rw [hp]
    exact totalDegree_monomial_mul_bool mon v
  have haxDeg : pcrPolyDegree ax ≤ D := by
    dsimp only [pcrPolyDegree]
    rw [haxMv]
    have h0 := totalDegree_monomial_mul_bool (F := F) ([] : List (Fin (2 * n))) v
    simp only [List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.zero_add] at h0
    rw [h0, hpDeg]; omega
  have hbound : ∀ suf : List (Fin (2 * n)), suf.length ≤ mon.reverse.length + 0 →
      ((suf.map MvPolynomial.X).prod * sparsePolyToMvPoly ax).totalDegree ≤ D := by
    intro suf hsuf
    rw [List.length_reverse] at hsuf
    rw [haxMv, totalDegree_monomial_mul_bool, hpDeg]
    omega
  let tail := pcrBuildMonomialProd cnf base ax D mon.reverse [] ax
    (by simp) (by simp [ax]) haxDeg hbound
  refine ⟨([s0] ++ tail.1.1, tail.1.2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pcrSpaceValid_append]
    exact ⟨⟨hs0, trivial⟩, by simp only [pcrSpaceRun, s0, PCRSpaceStep.next]; exact tail.2.1⟩
  · rw [pcrSpaceRun_append]
    simpa [pcrSpaceRun, s0, PCRSpaceStep.next] using tail.2.2.1
  · rw [tail.2.2.2.1, hp, haxMv]
    simp
  · apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_le
      intro m hm
      simp only [pcrSpaceTrace, s0, PCRSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · omega
      · exact le_trans (cfgPCRMonomialSpace_append_singleton_le base ax haxCard) (by omega)
    · simpa [pcrSpaceRun, s0, PCRSpaceStep.next] using tail.2.2.2.2.1
  · apply pcrTraceMaxDegree_append_le
    · apply pcrTraceMaxDegree_le_of_step_poly _ _ _ (le_max_left _ _)
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact le_trans haxDeg (le_max_right _ _)
    · simpa [pcrSpaceRun, s0, PCRSpaceStep.next] using tail.2.2.2.2.2

private noncomputable def pcrSimNSTwinMul {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (v : Fin n)
    (mon : List (Fin (2 * n))) (p : SparsePoly F (2 * n))
    (hp : sparsePolyToMvPoly p =
      (mon.map MvPolynomial.X).prod *
        (MvPolynomial.X ⟨v.val, by omega⟩ + MvPolynomial.X ⟨n + v.val, by omega⟩ - 1)) :
    { out : List (PCRSpaceStep F n) × SparsePoly F (2 * n) //
      pcrSpaceValid cnf base out.1 ∧
      pcrSpaceRun base out.1 = base ++ [out.2] ∧
      sparsePolyToMvPoly out.2 = sparsePolyToMvPoly p ∧
      pcrTraceMonomialSpace base out.1 ≤ cfgPCRMonomialSpace base + 6 ∧
      pcrTraceMaxDegree base out.1 ≤ max (cfgPCRMaxDegree base) (pcrPolyDegree p) } := by
  let v₁ : Fin (2 * n) := ⟨v.val, by omega⟩
  let v₂ : Fin (2 * n) := ⟨n + v.val, by omega⟩
  have hvne : v₁ ≠ v₂ := by
    intro h
    have hv := congrArg Fin.val h
    dsimp only [v₁, v₂] at hv
    have := v.isLt
    omega
  let ax : SparsePoly F (2 * n) := [(1, [v₁]), (1, [v₂]), (-1, [])]
  have haxMv : sparsePolyToMvPoly ax = MvPolynomial.X v₁ + MvPolynomial.X v₂ - 1 := by
    simp only [ax, sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one,
      map_one, map_neg, one_mul, neg_one_mul]
    ring
  let s0 : PCRSpaceStep F n := .twinStep v ax
  have hs0 : s0.Valid cnf base := haxMv
  have haxCard : (pcrPolyMonomials ax).card ≤ 3 :=
    le_trans (card_pcrPolyMonomials_le_length ax) (by simp [ax])
  let D := pcrPolyDegree p
  have hpDeg : D = mon.length + 1 := by
    dsimp only [D, pcrPolyDegree]
    rw [hp]
    exact totalDegree_monomial_mul_twin mon hvne
  have haxDeg : pcrPolyDegree ax ≤ D := by
    dsimp only [pcrPolyDegree]
    rw [haxMv]
    have h0 := totalDegree_monomial_mul_twin (F := F) ([] : List (Fin (2 * n))) hvne
    simp only [List.map_nil, List.prod_nil, one_mul, List.length_nil, Nat.zero_add] at h0
    rw [h0, hpDeg]; omega
  have hbound : ∀ suf : List (Fin (2 * n)), suf.length ≤ mon.reverse.length + 0 →
      ((suf.map MvPolynomial.X).prod * sparsePolyToMvPoly ax).totalDegree ≤ D := by
    intro suf hsuf
    rw [List.length_reverse] at hsuf
    rw [haxMv, totalDegree_monomial_mul_twin _ hvne, hpDeg]
    omega
  let tail := pcrBuildMonomialProd cnf base ax D mon.reverse [] ax
    (by simp) (by simp [ax]) haxDeg hbound
  refine ⟨([s0] ++ tail.1.1, tail.1.2), ?_, ?_, ?_, ?_, ?_⟩
  · rw [pcrSpaceValid_append]
    exact ⟨⟨hs0, trivial⟩, by simp only [pcrSpaceRun, s0, PCRSpaceStep.next]; exact tail.2.1⟩
  · rw [pcrSpaceRun_append]
    simpa [pcrSpaceRun, s0, PCRSpaceStep.next] using tail.2.2.1
  · rw [tail.2.2.2.1, hp, haxMv]
    simp [v₁, v₂]
  · apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_le
      intro m hm
      simp only [pcrSpaceTrace, s0, PCRSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · omega
      · exact le_trans (cfgPCRMonomialSpace_append_singleton_le base ax haxCard) (by omega)
    · simpa [pcrSpaceRun, s0, PCRSpaceStep.next] using tail.2.2.2.2.1
  · apply pcrTraceMaxDegree_append_le
    · apply pcrTraceMaxDegree_le_of_step_poly _ _ _ (le_max_left _ _)
      intro s hs
      simp only [List.mem_singleton] at hs
      subst hs
      exact le_trans haxDeg (le_max_right _ _)
    · simpa [pcrSpaceRun, s0, PCRSpaceStep.next] using tail.2.2.2.2.2

private theorem list_forall₂_append {α β : Type*} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact List.Forall₂.cons ha ih

private theorem list_forall₂_getElem {α β : Type*} {R : α → β → Prop}
    {xs : List α} {ys : List β} (hrel : List.Forall₂ R xs ys) {i : Nat}
    (hx : i < xs.length) (hy : i < ys.length) : R (xs[i]'hx) (ys[i]'hy) := by
  induction hrel generalizing i with
  | nil => simp at hx
  | cons ha _ ih =>
      cases i with
      | zero => exact ha
      | succ k => exact ih (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

private theorem nsSpaceTrace_head_mem {F : Type} {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (ss : List (NSSpaceStep F n)) :
    cfg ∈ nsSpaceTrace cfg ss := by
  cases ss <;> simp [nsSpaceTrace]

private noncomputable def nsToPcrAux {F : Type} [Field F] {n : Nat} (cnf : CNF n) :
    ∀ (nsCfg pcrCfg : List (SparsePoly F (2 * n))),
      List.Forall₂ (fun p q => sparsePolyToMvPoly p = sparsePolyToMvPoly q) pcrCfg nsCfg →
      ∀ (ss : List (NSSpaceStep F n)), nsSpaceValid cnf nsCfg ss →
      ∀ (S D : Nat), nsTraceMonomialSpace nsCfg ss ≤ S → nsTraceMaxDegree nsCfg ss ≤ D →
      { pSteps : List (PCRSpaceStep F n) //
        pcrSpaceValid cnf pcrCfg pSteps ∧
        List.Forall₂ (fun p q => sparsePolyToMvPoly p = sparsePolyToMvPoly q)
          (pcrSpaceRun pcrCfg pSteps) (nsSpaceRun nsCfg ss) ∧
        pcrTraceMonomialSpace pcrCfg pSteps ≤ S + 6 ∧
        pcrTraceMaxDegree pcrCfg pSteps ≤ D }
  | nsCfg, pcrCfg, hrel, [], _, S, D, hSp, hDeg =>
      ⟨[], trivial, hrel,
        by
          apply pcrTraceMonomialSpace_le
          intro m hm
          simp only [pcrSpaceTrace, List.mem_singleton] at hm
          subst hm
          rw [list_forall₂_poly_monomialSpace_eq hrel]
          have h0 : cfgPCRMonomialSpace nsCfg ≤ nsTraceMonomialSpace nsCfg ([] : List (NSSpaceStep F n)) :=
            bb_mem_le_foldl_max cfgPCRMonomialSpace List.mem_cons_self 0
          omega,
        by
          apply pcrTraceMaxDegree_le_of_step_poly
          · rw [list_forall₂_poly_maxDegree_eq hrel]
            exact le_trans (bb_mem_le_foldl_max cfgPCRMaxDegree List.mem_cons_self 0) hDeg
          · intro s hs; cases hs⟩
  | nsCfg, pcrCfg, hrel, s :: ss, hval, S, D, hSp, hDeg => by
      have hSp_cur : cfgPCRMonomialSpace nsCfg ≤ S :=
        le_trans (bb_mem_le_foldl_max cfgPCRMonomialSpace List.mem_cons_self 0) hSp
      have hSp_tail : nsTraceMonomialSpace (s.next nsCfg) ss ≤ S := by
        apply nsTraceMonomialSpace_le
        intro m hm
        exact le_trans (bb_mem_le_foldl_max cfgPCRMonomialSpace (List.mem_cons_of_mem _ hm) 0) hSp
      have hDeg_cur : cfgPCRMaxDegree nsCfg ≤ D :=
        le_trans (bb_mem_le_foldl_max cfgPCRMaxDegree List.mem_cons_self 0) hDeg
      have hDeg_tail : nsTraceMaxDegree (s.next nsCfg) ss ≤ D := by
        refine bb_foldl_max_le cfgPCRMaxDegree (nsSpaceTrace (s.next nsCfg) ss) 0 D
          (Nat.zero_le D) ?_
        intro c hc
        exact le_trans (bb_mem_le_foldl_max cfgPCRMaxDegree (List.mem_cons_of_mem _ hc) 0) hDeg
      have hpcr_cur_sp : cfgPCRMonomialSpace pcrCfg = cfgPCRMonomialSpace nsCfg :=
        list_forall₂_poly_monomialSpace_eq hrel
      have hpcr_cur_deg : cfgPCRMaxDegree pcrCfg = cfgPCRMaxDegree nsCfg :=
        list_forall₂_poly_maxDegree_eq hrel
      cases s with
      | zeroStep =>
          have hrel' : List.Forall₂ (fun p q => sparsePolyToMvPoly p = sparsePolyToMvPoly q)
              (pcrCfg ++ [[]]) (nsCfg ++ [[]]) :=
            list_forall₂_append hrel (List.Forall₂.cons rfl List.Forall₂.nil)
          let tail := nsToPcrAux cnf (nsCfg ++ [[]]) (pcrCfg ++ [[]]) hrel' ss hval.2 S D hSp_tail hDeg_tail
          refine ⟨[.zeroStep] ++ tail.1, ?_, ?_, ?_, ?_⟩
          · rw [pcrSpaceValid_append]; exact ⟨⟨trivial, trivial⟩, tail.2.1⟩
          · rw [pcrSpaceRun_append]; exact tail.2.2.1
          · apply pcrTraceMonomialSpace_append_le
            · apply pcrTraceMonomialSpace_le
              intro m hm
              simp only [pcrSpaceTrace, PCRSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · omega
              · have := cfgPCRMonomialSpace_append_singleton_le pcrCfg ([] : SparsePoly F (2 * n))
                  (B := 0) (by simp [pcrPolyMonomials, sparsePolyToMvPoly, SparsePoly.evalHom])
                omega
            · exact tail.2.2.2.1
          · apply pcrTraceMaxDegree_append_le
            · apply pcrTraceMaxDegree_le_of_step_poly _ _ _ (by omega)
              intro st hst; simp only [List.mem_singleton] at hst; subst hst; trivial
            · exact tail.2.2.2.2
      | axiomMulStep c mon p =>
          have hSp_next : cfgPCRMonomialSpace (nsCfg ++ [p]) ≤ S :=
            le_trans (bb_mem_le_foldl_max cfgPCRMonomialSpace
              (List.mem_cons_of_mem _ (nsSpaceTrace_head_mem _ ss)) 0) hSp
          have hDeg_next : cfgPCRMaxDegree (nsCfg ++ [p]) ≤ D :=
            le_trans (bb_mem_le_foldl_max cfgPCRMaxDegree
              (List.mem_cons_of_mem _ (nsSpaceTrace_head_mem _ ss)) 0) hDeg
          have hpDeg : pcrPolyDegree p ≤ D := by
            have := bb_mem_le_foldl_max id
              (List.mem_map.mpr ⟨p, by simp, rfl⟩ : pcrPolyDegree p ∈ (nsCfg ++ [p]).map pcrPolyDegree) 0
            exact le_trans this hDeg_next
          let blk := pcrSimNSAxMul cnf pcrCfg c hval.1.1 mon p hval.1.2
          let q := blk.1.2
          have hqRun : pcrSpaceRun pcrCfg blk.1.1 = pcrCfg ++ [q] := blk.2.2.1
          have hqEq : sparsePolyToMvPoly q = sparsePolyToMvPoly p := blk.2.2.2.1
          have hqSp : pcrTraceMonomialSpace pcrCfg blk.1.1 ≤ cfgPCRMonomialSpace pcrCfg + 6 :=
            blk.2.2.2.2.1
          have hqDeg : pcrTraceMaxDegree pcrCfg blk.1.1 ≤
              max (cfgPCRMaxDegree pcrCfg) (pcrPolyDegree p) := blk.2.2.2.2.2
          have hrel' : List.Forall₂ (fun a b => sparsePolyToMvPoly a = sparsePolyToMvPoly b)
              (pcrCfg ++ [q]) (nsCfg ++ [p]) :=
            list_forall₂_append hrel (List.Forall₂.cons hqEq List.Forall₂.nil)
          let tail := nsToPcrAux cnf (nsCfg ++ [p]) (pcrCfg ++ [q]) hrel' ss hval.2 S D hSp_tail hDeg_tail
          refine ⟨blk.1.1 ++ tail.1, ?_, ?_, ?_, ?_⟩
          · rw [pcrSpaceValid_append]; exact ⟨blk.2.1, by rw [hqRun]; exact tail.2.1⟩
          · rw [pcrSpaceRun_append, hqRun]; exact tail.2.2.1
          · apply pcrTraceMonomialSpace_append_le
            · omega
            · rw [hqRun]; exact tail.2.2.2.1
          · apply pcrTraceMaxDegree_append_le
            · exact le_trans hqDeg (max_le (by omega) hpDeg)
            · rw [hqRun]; exact tail.2.2.2.2
      | boolMulStep v mon p =>
          have hDeg_next : cfgPCRMaxDegree (nsCfg ++ [p]) ≤ D :=
            le_trans (bb_mem_le_foldl_max cfgPCRMaxDegree
              (List.mem_cons_of_mem _ (nsSpaceTrace_head_mem _ ss)) 0) hDeg
          have hpDeg : pcrPolyDegree p ≤ D := by
            have := bb_mem_le_foldl_max id
              (List.mem_map.mpr ⟨p, by simp, rfl⟩ : pcrPolyDegree p ∈ (nsCfg ++ [p]).map pcrPolyDegree) 0
            exact le_trans this hDeg_next
          let blk := pcrSimNSBoolMul cnf pcrCfg v mon p hval.1
          let q := blk.1.2
          have hqRun : pcrSpaceRun pcrCfg blk.1.1 = pcrCfg ++ [q] := blk.2.2.1
          have hqEq : sparsePolyToMvPoly q = sparsePolyToMvPoly p := blk.2.2.2.1
          have hqSp : pcrTraceMonomialSpace pcrCfg blk.1.1 ≤ cfgPCRMonomialSpace pcrCfg + 6 :=
            blk.2.2.2.2.1
          have hqDeg : pcrTraceMaxDegree pcrCfg blk.1.1 ≤
              max (cfgPCRMaxDegree pcrCfg) (pcrPolyDegree p) := blk.2.2.2.2.2
          have hrel' : List.Forall₂ (fun a b => sparsePolyToMvPoly a = sparsePolyToMvPoly b)
              (pcrCfg ++ [q]) (nsCfg ++ [p]) :=
            list_forall₂_append hrel (List.Forall₂.cons hqEq List.Forall₂.nil)
          let tail := nsToPcrAux cnf (nsCfg ++ [p]) (pcrCfg ++ [q]) hrel' ss hval.2 S D hSp_tail hDeg_tail
          refine ⟨blk.1.1 ++ tail.1, ?_, ?_, ?_, ?_⟩
          · rw [pcrSpaceValid_append]; exact ⟨blk.2.1, by rw [hqRun]; exact tail.2.1⟩
          · rw [pcrSpaceRun_append, hqRun]; exact tail.2.2.1
          · apply pcrTraceMonomialSpace_append_le
            · omega
            · rw [hqRun]; exact tail.2.2.2.1
          · apply pcrTraceMaxDegree_append_le
            · exact le_trans hqDeg (max_le (by omega) hpDeg)
            · rw [hqRun]; exact tail.2.2.2.2
      | twinMulStep v mon p =>
          have hDeg_next : cfgPCRMaxDegree (nsCfg ++ [p]) ≤ D :=
            le_trans (bb_mem_le_foldl_max cfgPCRMaxDegree
              (List.mem_cons_of_mem _ (nsSpaceTrace_head_mem _ ss)) 0) hDeg
          have hpDeg : pcrPolyDegree p ≤ D := by
            have := bb_mem_le_foldl_max id
              (List.mem_map.mpr ⟨p, by simp, rfl⟩ : pcrPolyDegree p ∈ (nsCfg ++ [p]).map pcrPolyDegree) 0
            exact le_trans this hDeg_next
          let blk := pcrSimNSTwinMul cnf pcrCfg v mon p hval.1
          let q := blk.1.2
          have hqRun : pcrSpaceRun pcrCfg blk.1.1 = pcrCfg ++ [q] := blk.2.2.1
          have hqEq : sparsePolyToMvPoly q = sparsePolyToMvPoly p := blk.2.2.2.1
          have hqSp : pcrTraceMonomialSpace pcrCfg blk.1.1 ≤ cfgPCRMonomialSpace pcrCfg + 6 :=
            blk.2.2.2.2.1
          have hqDeg : pcrTraceMaxDegree pcrCfg blk.1.1 ≤
              max (cfgPCRMaxDegree pcrCfg) (pcrPolyDegree p) := blk.2.2.2.2.2
          have hrel' : List.Forall₂ (fun a b => sparsePolyToMvPoly a = sparsePolyToMvPoly b)
              (pcrCfg ++ [q]) (nsCfg ++ [p]) :=
            list_forall₂_append hrel (List.Forall₂.cons hqEq List.Forall₂.nil)
          let tail := nsToPcrAux cnf (nsCfg ++ [p]) (pcrCfg ++ [q]) hrel' ss hval.2 S D hSp_tail hDeg_tail
          refine ⟨blk.1.1 ++ tail.1, ?_, ?_, ?_, ?_⟩
          · rw [pcrSpaceValid_append]; exact ⟨blk.2.1, by rw [hqRun]; exact tail.2.1⟩
          · rw [pcrSpaceRun_append, hqRun]; exact tail.2.2.1
          · apply pcrTraceMonomialSpace_append_le
            · omega
            · rw [hqRun]; exact tail.2.2.2.1
          · apply pcrTraceMaxDegree_append_le
            · exact le_trans hqDeg (max_le (by omega) hpDeg)
            · rw [hqRun]; exact tail.2.2.2.2
      | linCombStep a b i j p =>
          let st : PCRSpaceStep F n := .linCombStep a b i j p
          have hst : st.Valid cnf pcrCfg := by
            obtain ⟨hi, hj, hp⟩ := hval.1
            have hlenEq : pcrCfg.length = nsCfg.length := hrel.length_eq
            have hi' : i < pcrCfg.length := hlenEq ▸ hi
            have hj' : j < pcrCfg.length := hlenEq ▸ hj
            have hiEq : sparsePolyToMvPoly (pcrCfg[i]'hi') = sparsePolyToMvPoly (nsCfg[i]'hi) :=
              list_forall₂_getElem hrel hi' hi
            have hjEq : sparsePolyToMvPoly (pcrCfg[j]'hj') = sparsePolyToMvPoly (nsCfg[j]'hj) :=
              list_forall₂_getElem hrel hj' hj
            exact ⟨hi', hj', by rw [hiEq, hjEq]; exact hp⟩
          have hrel' : List.Forall₂ (fun x y => sparsePolyToMvPoly x = sparsePolyToMvPoly y)
              (pcrCfg ++ [p]) (nsCfg ++ [p]) :=
            list_forall₂_append hrel (List.Forall₂.cons rfl List.Forall₂.nil)
          have hSp_next : cfgPCRMonomialSpace (nsCfg ++ [p]) ≤ S :=
            le_trans (bb_mem_le_foldl_max cfgPCRMonomialSpace
              (List.mem_cons_of_mem _ (nsSpaceTrace_head_mem _ ss)) 0) hSp
          have hDeg_next : cfgPCRMaxDegree (nsCfg ++ [p]) ≤ D :=
            le_trans (bb_mem_le_foldl_max cfgPCRMaxDegree
              (List.mem_cons_of_mem _ (nsSpaceTrace_head_mem _ ss)) 0) hDeg
          have hpDeg : pcrPolyDegree p ≤ D := by
            have := bb_mem_le_foldl_max id
              (List.mem_map.mpr ⟨p, by simp, rfl⟩ : pcrPolyDegree p ∈ (nsCfg ++ [p]).map pcrPolyDegree) 0
            exact le_trans this hDeg_next
          let tail := nsToPcrAux cnf (nsCfg ++ [p]) (pcrCfg ++ [p]) hrel' ss hval.2 S D hSp_tail hDeg_tail
          refine ⟨[st] ++ tail.1, ?_, ?_, ?_, ?_⟩
          · rw [pcrSpaceValid_append]; exact ⟨⟨hst, trivial⟩, tail.2.1⟩
          · rw [pcrSpaceRun_append]; exact tail.2.2.1
          · apply pcrTraceMonomialSpace_append_le
            · apply pcrTraceMonomialSpace_le
              intro m hm
              simp only [pcrSpaceTrace, st, PCRSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · omega
              · rw [list_forall₂_poly_monomialSpace_eq hrel']; omega
            · exact tail.2.2.2.1
          · apply pcrTraceMaxDegree_append_le
            · apply pcrTraceMaxDegree_le_of_step_poly _ _ _ (by omega)
              intro q hq; simp only [List.mem_singleton] at hq; subst hq; exact hpDeg
            · exact tail.2.2.2.2
      | erase keep =>
          have hlenEq : pcrCfg.length = nsCfg.length := hrel.length_eq
          let st : PCRSpaceStep F n := .erase keep
          have hst : st.Valid cnf pcrCfg :=
            ⟨hval.1.1, fun i hi => hlenEq ▸ hval.1.2 i hi⟩
          have hrel' : List.Forall₂ (fun x y => sparsePolyToMvPoly x = sparsePolyToMvPoly y)
              (keep.map (fun i => pcrCfg.getD i [])) (keep.map (fun i => nsCfg.getD i [])) := by
            apply List.forall₂_map_left_iff.mpr
            apply List.forall₂_map_right_iff.mpr
            rw [List.forall₂_same]
            intro i hi
            have hi_ns : i < nsCfg.length := hval.1.2 i hi
            have hi_pcr : i < pcrCfg.length := hlenEq ▸ hi_ns
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_pcr,
              List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_ns]
            exact list_forall₂_getElem hrel hi_pcr hi_ns
          let tail := nsToPcrAux cnf (keep.map (fun i => nsCfg.getD i []))
            (keep.map (fun i => pcrCfg.getD i [])) hrel' ss hval.2 S D hSp_tail hDeg_tail
          refine ⟨[st] ++ tail.1, ?_, ?_, ?_, ?_⟩
          · rw [pcrSpaceValid_append]; exact ⟨⟨hst, trivial⟩, tail.2.1⟩
          · rw [pcrSpaceRun_append]; exact tail.2.2.1
          · apply pcrTraceMonomialSpace_append_le
            · apply pcrTraceMonomialSpace_le
              intro m hm
              simp only [pcrSpaceTrace, st, PCRSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl
              · omega
              · rw [list_forall₂_poly_monomialSpace_eq hrel']
                have hnextSp : cfgPCRMonomialSpace (keep.map (fun i => nsCfg.getD i [])) ≤ S :=
                  le_trans (bb_mem_le_foldl_max cfgPCRMonomialSpace
                    (List.mem_cons_of_mem nsCfg
                      (nsSpaceTrace_head_mem (keep.map (fun i => nsCfg.getD i [])) ss)) 0) hSp
                omega
            · exact tail.2.2.2.1
          · apply pcrTraceMaxDegree_append_le
            · apply pcrTraceMaxDegree_le_of_step_poly _ _ _ (by omega)
              intro q hq; simp only [List.mem_singleton] at hq; subst hq; trivial
            · exact tail.2.2.2.2

/-- **Nullstellensatz-to-`PCR` Blackboard Simulation (`nsSpace_to_pcrSpace`):**
Every `NSSpaceProof F cnf` compiles over the same field `[Field F]` into a `PCRSpaceProof F cnf`
with `pcrMonomialSpace π' ≤ nsMonomialSpace π + 6`, `pcrTermSpace π' ≤ nsMonomialSpace π + 6`,
and `pcrSpaceMaxDegree π' ≤ nsSpaceMaxDegree π`. -/
noncomputable def nsSpace_to_pcrSpace {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : NSSpaceProof F cnf) :
    { π' : PCRSpaceProof F cnf //
      pcrMonomialSpace π' ≤ nsMonomialSpace π + 6 ∧
      pcrTermSpace π' ≤ nsMonomialSpace π + 6 ∧
      pcrSpaceMaxDegree π' ≤ nsSpaceMaxDegree π } := by
  let sim := nsToPcrAux cnf [] [] List.Forall₂.nil π.steps π.valid
    (nsMonomialSpace π) (nsSpaceMaxDegree π) le_rfl le_rfl
  have hder : ∃ q ∈ pcrSpaceRun [] sim.1, sparsePolyToMvPoly q = 1 := by
    obtain ⟨p, hpMem, hpOne⟩ := π.derives_one
    have hrel := sim.2.2.1
    rw [List.forall₂_iff_get] at hrel
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hpMem
    let finRun := pcrSpaceRun [] sim.1
    have hlen : finRun.length = (nsSpaceRun [] π.steps).length := hrel.1
    have hi' : i < finRun.length := by omega
    exact ⟨finRun[i]'hi', List.getElem_mem hi', ((hrel.2 i hi' hi).trans hpOne)⟩
  let π' : PCRSpaceProof F cnf := ⟨sim.1, sim.2.1, hder⟩
  exact ⟨π', sim.2.2.2.1, le_trans (pcrTermSpace_le_pcrMonomialSpace π') sim.2.2.2.1,
    sim.2.2.2.2⟩

/-- **Soundness of Blackboard Nullstellensatz (`nsSpaceProof_sound`):**
If `cnf` admits an `NSSpaceProof F cnf` over any field `[Field F]`, then `cnf` is unsatisfiable. -/
theorem nsSpaceProof_sound {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    (π : NSSpaceProof F cnf) : cnf.Unsatisfiable :=
  pcrSpace_sound (nsSpace_to_pcrSpace π).1

/-! ## Section 3: Esteban–Torán Tree-Resolution to `NSSpaceProof` & Resolution to `PCR` -/

private noncomputable def nsNormalizeClause {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) :
    ∀ (seen rem target : Clause n),
      seen.Nodup → target.Nodup → (∀ l, l ∈ seen ++ rem ↔ l ∈ target) →
      { steps : List (NSSpaceStep F n) //
        nsSpaceValid cnf (base ++ [pcrClausePoly F (seen ++ rem)]) steps ∧
        nsSpaceRun (base ++ [pcrClausePoly F (seen ++ rem)]) steps =
          base ++ [pcrClausePoly F target] ∧
        nsTraceMonomialSpace (base ++ [pcrClausePoly F (seen ++ rem)]) steps ≤
          cfgPCRMonomialSpace base + 4 }
  | seen, [], target, hseenNd, htargNd, hequiv => by
      have hperm : seen.Perm target := (List.perm_ext_iff_of_nodup hseenNd htargNd).mpr fun x => by
        simpa using hequiv x
      let cfg := base ++ [pcrClausePoly F (seen ++ [])]
      let pTgt := pcrClausePoly F target
      let s1 : NSSpaceStep F n := .linCombStep 1 0 base.length base.length pTgt
      have hs1 : s1.Valid cnf cfg := by
        refine ⟨by simp [cfg], by simp [cfg], ?_⟩
        simp only [cfg, List.getElem_append_right (Nat.le_refl base.length), Nat.sub_self,
          List.getElem_cons_zero, map_one, map_zero, one_mul, zero_mul, add_zero]
        simp only [pTgt, List.append_nil, sparsePolyToMvPoly_pcrClausePoly]
        exact (hperm.map (fun l => MvPolynomial.X (pcrTwinLitVar l))).prod_eq.symm
      let keep := List.range base.length ++ [base.length + 1]
      let s2 : NSSpaceStep F n := .erase keep
      have hs2 : s2.Valid cnf (cfg ++ [pTgt]) := by
        refine ⟨nodup_range_snoc base.length (base.length + 1) (by omega), fun i hi => ?_⟩
        simp only [cfg, List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_append.mp hi with h1 | h2
        · have := List.mem_range.mp h1; omega
        · simp only [List.mem_singleton] at h2; omega
      have hnext2 : s2.next (cfg ++ [pTgt]) = base ++ [pTgt] := by
        dsimp only [s2, NSSpaceStep.next, keep]
        have := map_range_snoc_getD base [pcrClausePoly F (seen ++ [])] pTgt []
          (base.length + 1) (by simp)
        simpa [cfg, List.append_assoc] using this
      refine ⟨[s1, s2], ⟨hs1, hs2, trivial⟩, hnext2, ?_⟩
      apply nsTraceMonomialSpace_le
      intro m hm
      have htr : nsSpaceTrace cfg [s1, s2] = [cfg, cfg ++ [pTgt], base ++ [pTgt]] := by
        dsimp only [nsSpaceTrace]
        rw [show s1.next cfg = cfg ++ [pTgt] from rfl, hnext2]
      rw [htr] at hm
      have h1 := cfgPCRMonomialSpace_append_singleton_le base (pcrClausePoly F (seen ++ []))
        (card_pcrPolyMonomials_pcrClausePoly_le_one _)
      have h2 := cfgPCRMonomialSpace_append_singleton_le cfg pTgt
        (card_pcrPolyMonomials_pcrClausePoly_le_one _)
      have h3 := cfgPCRMonomialSpace_append_singleton_le base pTgt
        (card_pcrPolyMonomials_pcrClausePoly_le_one _)
      dsimp only [cfg] at h2 hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> omega
  | seen, l :: rest, target, hseenNd, htargNd, hequiv => by
      by_cases hl : l ∈ seen
      · let other := seen.erase l ++ rest
        have hpermOrig : (seen ++ l :: rest).Perm (l :: l :: other) :=
          ((List.perm_cons_erase hl).append_right _).trans (by
            simp only [other, List.cons_append]
            exact List.Perm.cons l (List.perm_middle : (seen.erase l ++ l :: rest).Perm _))
        have hpermNext : (seen ++ rest).Perm (l :: other) := by
          simpa [other, List.cons_append] using (List.perm_cons_erase hl).append_right rest
        let u := pcrTwinLitVar l; let otherMon := other.map pcrTwinLitVar
        let pBool : SparsePoly F (2 * n) := [(1, u :: u :: otherMon), (-1, u :: otherMon)]
        have hpBool : sparsePolyToMvPoly pBool =
            (otherMon.map MvPolynomial.X).prod * (MvPolynomial.X u ^ 2 - MvPolynomial.X u) := by
          simp only [pBool, sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons, List.map_nil, List.sum_cons,
            List.sum_nil, add_zero, List.prod_cons, map_one, map_neg, one_mul, neg_one_mul]; ring
        let sBool : NSSpaceStep F n := .boolMulStep u otherMon pBool
        have hsBool : sBool.Valid cnf (base ++ [pcrClausePoly F (seen ++ l :: rest)]) := hpBool
        let cfg1 := (base ++ [pcrClausePoly F (seen ++ l :: rest)]) ++ [pBool]
        let pNext := pcrClausePoly F (seen ++ rest)
        let sSub : NSSpaceStep F n := .linCombStep 1 (-1) base.length (base.length + 1) pNext
        have hsSub : sSub.Valid cnf cfg1 := by
          refine ⟨by simp [cfg1], by simp [cfg1], ?_⟩
          have hget0 : cfg1[base.length]'(by simp [cfg1]) = pcrClausePoly F (seen ++ l :: rest) := by
            simp [cfg1, List.append_assoc]
          have hget1 : cfg1[base.length + 1]'(by simp [cfg1]) = pBool := by simp [cfg1, List.length_append]
          rw [hget0, hget1, sparsePolyToMvPoly_pcrClausePoly, sparsePolyToMvPoly_pcrClausePoly, hpBool]
          have hL : ((seen ++ l :: rest).map (fun x => (MvPolynomial.X (pcrTwinLitVar x) :
              MvPolynomial (Fin (2 * n)) F))).prod =
              MvPolynomial.X u * MvPolynomial.X u * (otherMon.map MvPolynomial.X).prod := by
            simpa [u, otherMon, List.map_cons, List.prod_cons, mul_assoc, List.map_map, Function.comp_def] using
              (hpermOrig.map (fun x => (MvPolynomial.X (pcrTwinLitVar x) : MvPolynomial (Fin (2 * n)) F))).prod_eq
          have hR : ((seen ++ rest).map (fun x => (MvPolynomial.X (pcrTwinLitVar x) :
              MvPolynomial (Fin (2 * n)) F))).prod =
              MvPolynomial.X u * (otherMon.map MvPolynomial.X).prod := by
            simpa [u, otherMon, List.map_cons, List.prod_cons, List.map_map, Function.comp_def] using
              (hpermNext.map (fun x => (MvPolynomial.X (pcrTwinLitVar x) : MvPolynomial (Fin (2 * n)) F))).prod_eq
          rw [hL, hR]; simp only [map_one, map_neg, one_mul, neg_mul]; ring
        let cfg2 := cfg1 ++ [pNext]; let keep := List.range base.length ++ [base.length + 2]
        let sEr : NSSpaceStep F n := .erase keep
        have hsEr : sEr.Valid cnf cfg2 := by
          refine ⟨nodup_range_snoc base.length (base.length + 2) (by omega), fun i hi => ?_⟩
          simp only [cfg2, cfg1, List.length_append, List.length_cons, List.length_nil]
          rcases List.mem_append.mp hi with h1 | h2
          · have := List.mem_range.mp h1; omega
          · simp only [List.mem_singleton] at h2; omega
        have hnextEr : sEr.next cfg2 = base ++ [pNext] := by
          dsimp only [sEr, NSSpaceStep.next, keep]
          have := map_range_snoc_getD base [pcrClausePoly F (seen ++ l :: rest), pBool] pNext []
            (base.length + 2) (by simp)
          simpa [cfg2, cfg1, List.append_assoc] using this
        have hequiv' : ∀ x, x ∈ seen ++ rest ↔ x ∈ target := fun x => by
          rw [← hequiv x]; simp only [List.mem_append, List.mem_cons]
          exact ⟨fun h => h.elim Or.inl (fun h => Or.inr (Or.inr h)),
            fun h => h.elim Or.inl (fun h => h.elim (fun he => he ▸ Or.inl hl) Or.inr)⟩
        let tail := nsNormalizeClause cnf base seen rest target hseenNd htargNd hequiv'
        have hrun1 : nsSpaceRun (base ++ [pcrClausePoly F (seen ++ l :: rest)]) [sBool, sSub, sEr] =
            base ++ [pNext] := hnextEr
        refine ⟨[sBool, sSub, sEr] ++ tail.1, ?_, by rw [nsSpaceRun_append, hrun1]; exact tail.2.2.1, ?_⟩
        · rw [nsSpaceValid_append]; refine ⟨⟨hsBool, hsSub, hsEr, trivial⟩, ?_⟩
          rw [hrun1]; exact tail.2.1
        · apply nsTraceMonomialSpace_append_le
          · apply nsTraceMonomialSpace_le; intro m hm
            have htr : nsSpaceTrace (base ++ [pcrClausePoly F (seen ++ l :: rest)]) [sBool, sSub, sEr] =
                [base ++ [pcrClausePoly F (seen ++ l :: rest)], cfg1, cfg2, base ++ [pNext]] := by
              dsimp only [nsSpaceTrace]
              rw [show sBool.next (base ++ [pcrClausePoly F (seen ++ l :: rest)]) = cfg1 from rfl,
                show sSub.next cfg1 = cfg2 from rfl, hnextEr]
            rw [htr] at hm
            have hc1 := cfgPCRMonomialSpace_append_singleton_le base
              (pcrClausePoly F (seen ++ l :: rest)) (card_pcrPolyMonomials_pcrClausePoly_le_one _)
            have hc2 := cfgPCRMonomialSpace_append_singleton_le
              (base ++ [pcrClausePoly F (seen ++ l :: rest)]) pBool (B := 2)
              (le_trans (card_pcrPolyMonomials_le_length pBool) (by simp [pBool]))
            have hc3 := cfgPCRMonomialSpace_append_singleton_le cfg1 pNext
              (card_pcrPolyMonomials_pcrClausePoly_le_one _)
            have hc4 := cfgPCRMonomialSpace_append_singleton_le base pNext
              (card_pcrPolyMonomials_pcrClausePoly_le_one _)
            dsimp only [cfg2, cfg1] at hc3 hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl <;> omega
          · rw [hrun1]; exact tail.2.2.2
      · let seen' := l :: seen
        have hseen'Nd : seen'.Nodup := List.nodup_cons.mpr ⟨hl, hseenNd⟩
        have hpermMove : (seen ++ l :: rest).Perm (seen' ++ rest) := by
          simp only [seen', List.cons_append]
          exact List.perm_middle
        have hequiv' : ∀ x, x ∈ seen' ++ rest ↔ x ∈ target := by
          intro x
          rw [← hequiv x]
          exact hpermMove.symm.mem_iff
        let cfg := base ++ [pcrClausePoly F (seen ++ l :: rest)]
        let pNext := pcrClausePoly F (seen' ++ rest)
        let sMove : NSSpaceStep F n := .linCombStep 1 0 base.length base.length pNext
        have hsMove : sMove.Valid cnf cfg := by
          refine ⟨by simp [cfg], by simp [cfg], ?_⟩
          simp only [cfg, List.getElem_append_right (Nat.le_refl base.length), Nat.sub_self,
            List.getElem_cons_zero, map_one, map_zero, one_mul, zero_mul, add_zero,
            pNext, sparsePolyToMvPoly_pcrClausePoly]
          exact (hpermMove.map (fun x => MvPolynomial.X (pcrTwinLitVar x))).prod_eq.symm
        let keep := List.range base.length ++ [base.length + 1]
        let sEr : NSSpaceStep F n := .erase keep
        have hsEr : sEr.Valid cnf (cfg ++ [pNext]) := by
          refine ⟨nodup_range_snoc base.length (base.length + 1) (by omega), fun i hi => ?_⟩
          simp only [cfg, List.length_append, List.length_cons, List.length_nil]
          rcases List.mem_append.mp hi with h1 | h2
          · have := List.mem_range.mp h1; omega
          · simp only [List.mem_singleton] at h2; omega
        have hnextEr : sEr.next (cfg ++ [pNext]) = base ++ [pNext] := by
          dsimp only [sEr, NSSpaceStep.next, keep]
          have := map_range_snoc_getD base [pcrClausePoly F (seen ++ l :: rest)] pNext []
            (base.length + 1) (by simp)
          simpa [cfg, List.append_assoc] using this
        let tail := nsNormalizeClause cnf base seen' rest target hseen'Nd htargNd hequiv'
        have hrun1 : nsSpaceRun cfg [sMove, sEr] = base ++ [pNext] := hnextEr
        refine ⟨[sMove, sEr] ++ tail.1, ?_, ?_, ?_⟩
        · rw [nsSpaceValid_append]
          refine ⟨⟨hsMove, hsEr, trivial⟩, ?_⟩
          rw [hrun1]; exact tail.2.1
        · rw [nsSpaceRun_append, hrun1]; exact tail.2.2.1
        · apply nsTraceMonomialSpace_append_le
          · apply nsTraceMonomialSpace_le
            intro m hm
            have htr : nsSpaceTrace cfg [sMove, sEr] = [cfg, cfg ++ [pNext], base ++ [pNext]] := by
              dsimp only [nsSpaceTrace]
              rw [show sMove.next cfg = cfg ++ [pNext] from rfl, hnextEr]
            rw [htr] at hm
            have hc1 := cfgPCRMonomialSpace_append_singleton_le base
              (pcrClausePoly F (seen ++ l :: rest)) (card_pcrPolyMonomials_pcrClausePoly_le_one _)
            have hc2 := cfgPCRMonomialSpace_append_singleton_le cfg pNext
              (card_pcrPolyMonomials_pcrClausePoly_le_one _)
            have hc3 := cfgPCRMonomialSpace_append_singleton_le base pNext
              (card_pcrPolyMonomials_pcrClausePoly_le_one _)
            dsimp only [cfg] at hc2 hm
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl <;> omega
          · rw [hrun1]; exact tail.2.2.2

private theorem clog2_add_one_le_of_mul_two {a b : Nat} (ha : 1 ≤ a) (hle : 2 * a ≤ b) :
    Nat.clog 2 a + 1 ≤ Nat.clog 2 b := by
  have h1 : Nat.clog 2 a + 1 = Nat.clog 2 (2 * a) := by
    rw [Nat.clog_of_two_le (b := 2) (n := 2 * a) (le_refl 2) (by omega)]
    have hdiv : (2 * a + 2 - 1) / 2 = a := by omega
    rw [hdiv]
  rw [h1]
  exact Nat.clog_mono_right 2 hle

private noncomputable def treeResToNSAux {F : Type} [Field F] {n : Nat} (cnf : CNF n) :
    ∀ (t : TreeResTree n), t.isValid cnf = true →
      ∀ (base : List (SparsePoly F (2 * n))) (S : Clause n),
        S.Nodup → (∀ l ∈ t.rootClause, l ∈ S) →
        { steps : List (NSSpaceStep F n) //
          nsSpaceValid cnf base steps ∧
          nsSpaceRun base steps = base ++ [pcrClausePoly F S] ∧
          nsTraceMonomialSpace base steps ≤ cfgPCRMonomialSpace base + Nat.clog 2 t.leaves + 8 }
  | .leaf c, hval, base, S, hSNd, hsub => by
      have hcMem : c ∈ cnf := of_decide_eq_true hval
      let extras := S.filter (fun l => decide (l ∉ c))
      let mon := extras.map pcrTwinLitVar
      let pStart := pcrClausePoly F (extras ++ c)
      let s0 : NSSpaceStep F n := .axiomMulStep c mon pStart
      have hs0 : s0.Valid cnf base := by
        refine ⟨hcMem, ?_⟩
        simp only [pStart, mon, sparsePolyToMvPoly_pcrClausePoly, List.map_append,
          List.prod_append, List.map_map, Function.comp_def]
      have hequiv : ∀ l, l ∈ ([] ++ (extras ++ c)) ↔ l ∈ S := by
        intro l
        simp only [List.nil_append, List.mem_append, extras, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro (⟨h1, _⟩ | h2)
          · exact h1
          · exact hsub l h2
        · intro hlS
          by_cases hlc : l ∈ c
          · exact Or.inr hlc
          · exact Or.inl ⟨hlS, hlc⟩
      let norm := nsNormalizeClause cnf base [] (extras ++ c) S List.nodup_nil hSNd hequiv
      refine ⟨[s0] ++ norm.1, ?_, ?_, ?_⟩
      · rw [nsSpaceValid_append]; exact ⟨⟨hs0, trivial⟩, norm.2.1⟩
      · rw [nsSpaceRun_append]; exact norm.2.2.1
      · apply nsTraceMonomialSpace_append_le
        · apply nsTraceMonomialSpace_le
          intro m hm
          simp only [nsSpaceTrace, s0, NSSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
          have hc1 := cfgPCRMonomialSpace_append_singleton_le base pStart
            (card_pcrPolyMonomials_pcrClausePoly_le_one _)
          rcases hm with rfl | rfl <;> omega
        · exact le_trans norm.2.2.2 (by omega)
  | .resolve v c l r, hval, base, S, hSNd, hsub => by
      simp only [TreeResTree.isValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        Bool.or_eq_true] at hval
      obtain ⟨⟨⟨⟨⟨hlv, hrv⟩, _⟩, _⟩, hsubL⟩, hsubR⟩ := hval
      by_cases hPos : ⟨v, true⟩ ∈ S
      · have hsubL' : ∀ lt ∈ l.rootClause, lt ∈ S := by
          intro lt hlt
          rcases hsubL lt hlt with rfl | hinc
          · exact hPos
          · exact hsub lt hinc
        let outL := treeResToNSAux cnf l hlv base S hSNd hsubL'
        have hleaf : Nat.clog 2 l.leaves ≤ Nat.clog 2 (TreeResTree.resolve v c l r).leaves :=
          Nat.clog_mono_right 2 (by simp [TreeResTree.leaves])
        exact ⟨outL.1, outL.2.1, outL.2.2.1, le_trans outL.2.2.2 (by omega)⟩
      · by_cases hNeg : ⟨v, false⟩ ∈ S
        · have hsubR' : ∀ lt ∈ r.rootClause, lt ∈ S := by
            intro lt hlt
            rcases hsubR lt hlt with rfl | hinc
            · exact hNeg
            · exact hsub lt hinc
          let outR := treeResToNSAux cnf r hrv base S hSNd hsubR'
          have hleaf : Nat.clog 2 r.leaves ≤ Nat.clog 2 (TreeResTree.resolve v c l r).leaves :=
            Nat.clog_mono_right 2 (by simp [TreeResTree.leaves])
          exact ⟨outR.1, outR.2.1, outR.2.2.1, le_trans outR.2.2.2 (by omega)⟩
        · let SL := ⟨v, true⟩ :: S
          let SR := ⟨v, false⟩ :: S
          have hSLNd : SL.Nodup := List.nodup_cons.mpr ⟨hPos, hSNd⟩
          have hSRNd : SR.Nodup := List.nodup_cons.mpr ⟨hNeg, hSNd⟩
          have hsubSL : ∀ lt ∈ l.rootClause, lt ∈ SL := fun lt hlt => by
            rcases hsubL lt hlt with rfl | hinc
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub lt hinc)
          have hsubSR : ∀ lt ∈ r.rootClause, lt ∈ SR := fun lt hlt => by
            rcases hsubR lt hlt with rfl | hinc
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hsub lt hinc)
          let mon := S.map pcrTwinLitVar
          let v1 : Fin (2 * n) := ⟨v.val, by omega⟩
          let v2 : Fin (2 * n) := ⟨n + v.val, by omega⟩
          let pTwin : SparsePoly F (2 * n) := [(1, v1 :: mon), (1, v2 :: mon), (-1, mon)]
          have hpTwin : sparsePolyToMvPoly pTwin =
              (mon.map MvPolynomial.X).prod * (MvPolynomial.X v1 + MvPolynomial.X v2 - 1) := by
            simp only [pTwin, sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, List.prod_cons, map_one, map_neg, one_mul,
              neg_one_mul]
            ring
          have hcardTwin : (pcrPolyMonomials pTwin).card ≤ 3 :=
            le_trans (card_pcrPolyMonomials_le_length pTwin) (by simp [pTwin])
          let pL := pcrClausePoly F SL
          let pR := pcrClausePoly F SR
          let pS := pcrClausePoly F S
          let pSum : SparsePoly F (2 * n) := [(1, v1 :: mon), (1, v2 :: mon)]
          have hmapX : (S.map (fun l => (MvPolynomial.X (pcrTwinLitVar l) :
              MvPolynomial (Fin (2 * n)) F))).prod = (mon.map MvPolynomial.X).prod := by
            simp only [mon, List.map_map, Function.comp_def]
          have hpSum : sparsePolyToMvPoly pSum =
              sparsePolyToMvPoly pL + sparsePolyToMvPoly pR := by
            have hpS_eq : sparsePolyToMvPoly pS = (mon.map MvPolynomial.X).prod := by
              rw [show pS = pcrClausePoly F S from rfl, sparsePolyToMvPoly_pcrClausePoly]
              exact hmapX
            have hpL_eq : sparsePolyToMvPoly pL = MvPolynomial.X v2 * (mon.map MvPolynomial.X).prod := by
              rw [show pL = pcrClausePoly F SL from rfl, sparsePolyToMvPoly_pcrClausePoly]
              simp only [SL, List.map_cons, List.prod_cons, pcrTwinLitVar_true, v2, hmapX]
            have hpR_eq : sparsePolyToMvPoly pR = MvPolynomial.X v1 * (mon.map MvPolynomial.X).prod := by
              rw [show pR = pcrClausePoly F SR from rfl, sparsePolyToMvPoly_pcrClausePoly]
              simp only [SR, List.map_cons, List.prod_cons, pcrTwinLitVar_false, v1, hmapX]
            rw [hpL_eq, hpR_eq]
            simp only [pSum, sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons, List.map_nil,
              List.sum_cons, List.sum_nil, add_zero, List.prod_cons, map_one, one_mul]
            ring
          have hcardSum : (pcrPolyMonomials pSum).card ≤ 2 :=
            le_trans (card_pcrPolyMonomials_le_length pSum) (by simp [pSum])
          have htLeaves : (TreeResTree.resolve v c l r).leaves = l.leaves + r.leaves := rfl
          let combine (base2 : List (SparsePoly F (2 * n))) (q1 q2 : SparsePoly F (2 * n))
              (hrun : base2 = base ++ [q1, q2])
              (hq1 : (pcrPolyMonomials q1).card ≤ 1)
              (hq2 : (pcrPolyMonomials q2).card ≤ 1)
              (hsum : sparsePolyToMvPoly q1 + sparsePolyToMvPoly q2 =
                sparsePolyToMvPoly pL + sparsePolyToMvPoly pR) :
              { steps : List (NSSpaceStep F n) //
                nsSpaceValid cnf base2 steps ∧
                nsSpaceRun base2 steps = base ++ [pS] ∧
                nsTraceMonomialSpace base2 steps ≤ cfgPCRMonomialSpace base + 8 } := by
            let s1 : NSSpaceStep F n := .linCombStep 1 1 base.length (base.length + 1) pSum
            have hs1 : s1.Valid cnf base2 := by
              refine ⟨by simp [hrun], by simp [hrun], ?_⟩
              have hget1 : base2[base.length]'(by simp [hrun]) = q1 := by
                simp [hrun, List.append_assoc]
              have hget2 : base2[base.length + 1]'(by simp [hrun]) = q2 := by
                simp [hrun, List.append_assoc]
              rw [hget1, hget2]
              simp only [map_one, one_mul, hsum, hpSum]
            let cfgA := base2 ++ [pSum]
            let s2 : NSSpaceStep F n := .twinMulStep v mon pTwin
            have hs2 : s2.Valid cnf cfgA := hpTwin
            let cfgB := cfgA ++ [pTwin]
            let s3 : NSSpaceStep F n :=
              .linCombStep 1 (-1) (base.length + 2) (base.length + 3) pS
            have hs3 : s3.Valid cnf cfgB := by
              refine ⟨by simp [cfgB, cfgA, hrun], by simp [cfgB, cfgA, hrun], ?_⟩
              have hgetA : cfgB[base.length + 2]'(by simp [cfgB, cfgA, hrun]) = pSum := by
                simp [cfgB, cfgA, hrun, List.append_assoc]
              have hgetB : cfgB[base.length + 3]'(by simp [cfgB, cfgA, hrun]) = pTwin := by
                simp [cfgB, cfgA, hrun, List.length_append]
              rw [hgetA, hgetB, hpSum, hpTwin]
              simp only [pL, pR, pS, SL, SR, sparsePolyToMvPoly_pcrClausePoly,
                List.map_cons, List.prod_cons, pcrTwinLitVar_true, pcrTwinLitVar_false,
                v1, v2, hmapX, map_one, map_neg, one_mul, neg_mul]
              ring
            let cfgC := cfgB ++ [pS]
            let keep := List.range base.length ++ [base.length + 4]
            let s4 : NSSpaceStep F n := .erase keep
            have hs4 : s4.Valid cnf cfgC := by
              refine ⟨nodup_range_snoc base.length (base.length + 4) (by omega), fun i hi => ?_⟩
              simp only [cfgC, cfgB, cfgA, hrun, List.length_append, List.length_cons, List.length_nil]
              rcases List.mem_append.mp hi with h1 | h2
              · have := List.mem_range.mp h1; omega
              · simp only [List.mem_singleton] at h2; omega
            have hnext4 : s4.next cfgC = base ++ [pS] := by
              dsimp only [s4, NSSpaceStep.next, keep]
              have := map_range_snoc_getD base [q1, q2, pSum, pTwin] pS []
                (base.length + 4) (by simp)
              simpa [cfgC, cfgB, cfgA, hrun, List.append_assoc] using this
            refine ⟨[s1, s2, s3, s4], ⟨hs1, hs2, hs3, hs4, trivial⟩, hnext4, ?_⟩
            apply nsTraceMonomialSpace_le
            intro m hm
            have htr : nsSpaceTrace base2 [s1, s2, s3, s4] =
                [base2, cfgA, cfgB, cfgC, base ++ [pS]] := by
              simp only [nsSpaceTrace, s1, s2, s3, NSSpaceStep.next, cfgA, cfgB, cfgC]
              have h4 : s4.next cfgC = base ++ [pS] := hnext4
              change [base2, base2 ++ [pSum], base2 ++ [pSum] ++ [pTwin],
                  base2 ++ [pSum] ++ [pTwin] ++ [pS], s4.next cfgC] =
                [base2, base2 ++ [pSum], base2 ++ [pSum] ++ [pTwin],
                  base2 ++ [pSum] ++ [pTwin] ++ [pS], base ++ [pS]]
              rw [h4]
            rw [htr] at hm
            have hc0 : cfgPCRMonomialSpace base2 ≤ cfgPCRMonomialSpace base + 2 := by
              have ha := cfgPCRMonomialSpace_append_singleton_le base q1 hq1
              have hb := cfgPCRMonomialSpace_append_singleton_le (base ++ [q1]) q2 hq2
              have heq : base2 = (base ++ [q1]) ++ [q2] := by simpa [List.append_assoc] using hrun
              rw [heq]; omega
            have hc1 : cfgPCRMonomialSpace cfgA ≤ cfgPCRMonomialSpace base + 4 := by
              dsimp only [cfgA]
              have := cfgPCRMonomialSpace_append_singleton_le base2 pSum hcardSum
              omega
            have hc2 : cfgPCRMonomialSpace cfgB ≤ cfgPCRMonomialSpace base + 7 := by
              dsimp only [cfgB]
              have := cfgPCRMonomialSpace_append_singleton_le cfgA pTwin hcardTwin
              omega
            have hc3 : cfgPCRMonomialSpace cfgC ≤ cfgPCRMonomialSpace base + 8 := by
              dsimp only [cfgC]
              have := cfgPCRMonomialSpace_append_singleton_le cfgB pS
                (card_pcrPolyMonomials_pcrClausePoly_le_one _)
              omega
            have hc4 : cfgPCRMonomialSpace (base ++ [pS]) ≤ cfgPCRMonomialSpace base + 1 :=
              cfgPCRMonomialSpace_append_singleton_le base pS
                (card_pcrPolyMonomials_pcrClausePoly_le_one _)
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl <;> omega
          by_cases hrl : r.leaves ≤ l.leaves
          · let outL := treeResToNSAux cnf l hlv base SL hSLNd hsubSL
            let outR := treeResToNSAux cnf r hrv (base ++ [pL]) SR hSRNd hsubSR
            let comb := combine ((base ++ [pL]) ++ [pR]) pL pR (by simp [List.append_assoc])
              (card_pcrPolyMonomials_pcrClausePoly_le_one _)
              (card_pcrPolyMonomials_pcrClausePoly_le_one _) rfl
            have hRlog : Nat.clog 2 r.leaves + 1 ≤ Nat.clog 2 (l.leaves + r.leaves) :=
              clog2_add_one_le_of_mul_two r.one_le_leaves (by omega)
            have hLlog : Nat.clog 2 l.leaves ≤ Nat.clog 2 (l.leaves + r.leaves) :=
              Nat.clog_mono_right 2 (by omega)
            refine ⟨outL.1 ++ outR.1 ++ comb.1, ?_, ?_, ?_⟩
            · rw [nsSpaceValid_append, nsSpaceValid_append]
              exact ⟨⟨outL.2.1, by rw [outL.2.2.1]; exact outR.2.1⟩,
                by rw [nsSpaceRun_append, outL.2.2.1, outR.2.2.1]; exact comb.2.1⟩
            · rw [nsSpaceRun_append, nsSpaceRun_append, outL.2.2.1, outR.2.2.1]; exact comb.2.2.1
            · rw [htLeaves]
              apply nsTraceMonomialSpace_append_le
              · apply nsTraceMonomialSpace_append_le
                · exact le_trans outL.2.2.2 (by omega)
                · rw [outL.2.2.1]
                  have hb1 := cfgPCRMonomialSpace_append_singleton_le base pL
                    (card_pcrPolyMonomials_pcrClausePoly_le_one _)
                  exact le_trans outR.2.2.2 (by omega)
              · rw [nsSpaceRun_append, outL.2.2.1, outR.2.2.1]
                exact le_trans comb.2.2.2 (by omega)
          · let outR := treeResToNSAux cnf r hrv base SR hSRNd hsubSR
            let outL := treeResToNSAux cnf l hlv (base ++ [pR]) SL hSLNd hsubSL
            let comb := combine ((base ++ [pR]) ++ [pL]) pR pL (by simp [List.append_assoc])
              (card_pcrPolyMonomials_pcrClausePoly_le_one _)
              (card_pcrPolyMonomials_pcrClausePoly_le_one _) (add_comm _ _)
            have hLlog : Nat.clog 2 l.leaves + 1 ≤ Nat.clog 2 (l.leaves + r.leaves) :=
              clog2_add_one_le_of_mul_two l.one_le_leaves (by omega)
            have hRlog : Nat.clog 2 r.leaves ≤ Nat.clog 2 (l.leaves + r.leaves) :=
              Nat.clog_mono_right 2 (by omega)
            refine ⟨outR.1 ++ outL.1 ++ comb.1, ?_, ?_, ?_⟩
            · rw [nsSpaceValid_append, nsSpaceValid_append]
              exact ⟨⟨outR.2.1, by rw [outR.2.2.1]; exact outL.2.1⟩,
                by rw [nsSpaceRun_append, outR.2.2.1, outL.2.2.1]; exact comb.2.1⟩
            · rw [nsSpaceRun_append, nsSpaceRun_append, outR.2.2.1, outL.2.2.1]; exact comb.2.2.1
            · rw [htLeaves]
              apply nsTraceMonomialSpace_append_le
              · apply nsTraceMonomialSpace_append_le
                · exact le_trans outR.2.2.2 (by omega)
                · rw [outR.2.2.1]
                  have hb1 := cfgPCRMonomialSpace_append_singleton_le base pR
                    (card_pcrPolyMonomials_pcrClausePoly_le_one _)
                  exact le_trans outL.2.2.2 (by omega)
              · rw [nsSpaceRun_append, outR.2.2.1, outL.2.2.1]
                exact le_trans comb.2.2.2 (by omega)

/-- **Esteban–Torán Simulation of Tree-Like Resolution in `NSSpaceProof` (`treeRes_to_nsSpace`):**
Every `TreeResProof cnf` compiles over any field `[Field F]` into a Blackboard Nullstellensatz
refutation `NSSpaceProof F cnf` with `nsMonomialSpace π ≤ Nat.clog 2 p.tree.leaves + 8`
(hence `≤ Nat.clog 2 p.tree.size + 8`). -/
noncomputable def treeRes_to_nsSpace (F : Type) [Field F] {n : Nat} {cnf : CNF n}
    (p : TreeResProof cnf) :
    { π : NSSpaceProof F cnf //
      nsMonomialSpace π ≤ Nat.clog 2 p.tree.leaves + 8 ∧
      nsMonomialSpace π ≤ Nat.clog 2 p.tree.size + 8 } := by
  let out := @treeResToNSAux F _ n cnf p.tree p.valid [] [] List.nodup_nil
    (fun l hl => by rw [p.root_nil] at hl; simp at hl)
  let π : NSSpaceProof F cnf :=
    { steps := out.1
      valid := out.2.1
      derives_one := ⟨pcrClausePoly F ([] : Clause n),
        by rw [out.2.2.1]; simp,
        by simp [sparsePolyToMvPoly_pcrClausePoly]⟩ }
  have h0 : cfgPCRMonomialSpace ([] : List (SparsePoly F (2 * n))) = 0 := by
    simp [cfgPCRMonomialSpace]
  have hsp : nsMonomialSpace π ≤ Nat.clog 2 p.tree.leaves + 8 := by
    dsimp only [nsMonomialSpace, π]
    exact le_trans out.2.2.2 (by rw [h0]; omega)
  exact ⟨π, hsp, le_trans hsp (by
    exact Nat.add_le_add_right (Nat.clog_mono_right 2 p.tree.leaves_le_size) 8)⟩

/-- **Space-Preserving Simulation of Blackboard Resolution in `PCR` (`resSpace_to_pcrSpace`):**
Every `ResSpaceProof cnf` compiles over every field `[Field F]` into a `PCRSpaceProof F cnf`
with `pcrMonomialSpace π' ≤ resClauseSpace π + 6` and `pcrTermSpace π' ≤ resClauseSpace π + 6`. -/
noncomputable def resSpace_to_pcrSpace (F : Type) [Field F] {n : Nat} {cnf : CNF n}
    (π : ResSpaceProof cnf) :
    { π' : PCRSpaceProof F cnf //
      pcrMonomialSpace π' ≤ resClauseSpace π + 6 ∧
      pcrTermSpace π' ≤ resClauseSpace π + 6 } :=
  pcr_simulates_res_preserving_space F π

/-! ## Section 4: Direct `PCR` Pebbling Upper Bounds Over Every Field (`deg ≤ 6`) -/

private structure MulPolyProps {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (ax : SparsePoly F (2 * n)) (B D : Nat)
    (rem acc : List (Fin (2 * n))) (cur outPoly : SparsePoly F (2 * n))
    (steps : List (PCRSpaceStep F n)) : Prop where
  valid : pcrSpaceValid cnf (base ++ [cur]) steps
  run : pcrSpaceRun (base ++ [cur]) steps = base ++ [outPoly]
  mvEq : sparsePolyToMvPoly outPoly =
    ((rem.reverse ++ acc).map MvPolynomial.X).prod * sparsePolyToMvPoly ax
  len : outPoly.length ≤ 3
  terms : ∀ tm ∈ outPoly, tm.2.length ≤ rem.length + acc.length + B
  stepsLe : steps.length ≤ 2 * rem.length
  monSp : pcrTraceMonomialSpace (base ++ [cur]) steps ≤ cfgPCRMonomialSpace base + 6
  maxDeg : pcrTraceMaxDegree (base ++ [cur]) steps ≤ max (cfgPCRMaxDegree base) D

private noncomputable def pcrMulPolyByVars {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (ax : SparsePoly F (2 * n)) (B D : Nat)
    (haxLen : ax.length ≤ 3) (haxTerms : ∀ tm ∈ ax, tm.2.length ≤ B) :
    ∀ (rem acc : List (Fin (2 * n))) (cur : SparsePoly F (2 * n)),
      sparsePolyToMvPoly cur = (acc.map MvPolynomial.X).prod * sparsePolyToMvPoly ax →
      cur.length ≤ 3 →
      (∀ tm ∈ cur, tm.2.length ≤ acc.length + B) →
      rem.length + acc.length + B ≤ D →
      { out : List (PCRSpaceStep F n) × SparsePoly F (2 * n) //
        MulPolyProps cnf base ax B D rem acc cur out.2 out.1 }
  | [], acc, cur, hcur, hcurLen, hcurTerms, hD =>
      ⟨([], cur),
        { valid := trivial
          run := rfl
          mvEq := by simpa using hcur
          len := hcurLen
          terms := fun tm htm => le_trans (hcurTerms tm htm) (by simp)
          stepsLe := by simp
          monSp := by
            apply pcrTraceMonomialSpace_le
            intro m hm
            simp only [pcrSpaceTrace, List.mem_singleton] at hm
            subst hm
            exact le_trans (cfgPCRMonomialSpace_append_singleton_le base cur
              (le_trans (card_pcrPolyMonomials_le_length cur) hcurLen)) (by omega)
          maxDeg := by
            apply pcrTraceMaxDegree_le_of_step_poly
            · dsimp only [cfgPCRMaxDegree]
              rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
                List.foldl_nil]
              have hcDeg : pcrPolyDegree cur ≤ D :=
                pcrPolyDegree_le_of_all_len cur D fun tm htm =>
                  le_trans (hcurTerms tm htm) (by simp at hD; exact hD)
              exact max_le (le_max_left _ _) (le_trans hcDeg (le_max_right _ _))
            · intro s hs; cases hs }⟩
  | u :: us, acc, cur, hcur, hcurLen, hcurTerms, hD => by
      let nextPoly : SparsePoly F (2 * n) := cur.map (fun tm => (tm.1, u :: tm.2))
      have hnextMv : sparsePolyToMvPoly nextPoly =
          MvPolynomial.X u * sparsePolyToMvPoly cur := by
        clear hcur hcurLen hcurTerms hD
        dsimp only [nextPoly, sparsePolyToMvPoly, SparsePoly.evalHom]
        induction cur with
        | nil => simp
        | cons tm rest ih =>
            simp only [List.map_cons, List.sum_cons, List.prod_cons, mul_add, ih]
            congr 1; ring
      have hnextLen : nextPoly.length ≤ 3 := by simpa [nextPoly] using hcurLen
      have hnextTerms : ∀ tm ∈ nextPoly, tm.2.length ≤ (u :: acc).length + B := by
        intro tm htm
        rw [List.mem_map] at htm
        obtain ⟨tm₀, htm₀, rfl⟩ := htm
        have := hcurTerms tm₀ htm₀
        simp only [List.length_cons] at this ⊢; omega
      have hcurDeg : pcrPolyDegree cur ≤ D :=
        pcrPolyDegree_le_of_all_len cur D fun tm htm =>
          le_trans (hcurTerms tm htm) (by simp only [List.length_cons] at hD; omega)
      have hnextDeg : pcrPolyDegree nextPoly ≤ D :=
        pcrPolyDegree_le_of_all_len nextPoly D fun tm htm =>
          le_trans (hnextTerms tm htm) (by simp only [List.length_cons] at hD ⊢; omega)
      have hcard : (pcrPolyMonomials cur).card ≤ 3 :=
        le_trans (card_pcrPolyMonomials_le_length cur) hcurLen
      have hnextCard : (pcrPolyMonomials nextPoly).card ≤ 3 :=
        le_trans (card_pcrPolyMonomials_le_length nextPoly) hnextLen
      let s1 : PCRSpaceStep F n := .mulVarStep u base.length nextPoly
      have hs1 : s1.Valid cnf (base ++ [cur]) := by
        refine ⟨by simp, ?_⟩
        simp only [List.getElem_append_right (Nat.le_refl base.length), Nat.sub_self,
          List.getElem_cons_zero]
        exact hnextMv
      let cfg1 := base ++ [cur, nextPoly]
      have hcfg1 : s1.next (base ++ [cur]) = cfg1 := by
        simp [s1, PCRSpaceStep.next, List.append_assoc, cfg1]
      let keep := List.range base.length ++ [base.length + 1]
      let s2 : PCRSpaceStep F n := .erase keep
      have hs2 : s2.Valid cnf cfg1 := by
        refine ⟨nodup_range_snoc base.length (base.length + 1) (by omega), fun i hi => ?_⟩
        simp only [cfg1, List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_append.mp hi with h1 | h2
        · have := List.mem_range.mp h1; omega
        · simp only [List.mem_singleton] at h2; omega
      have hcfg2 : s2.next cfg1 = base ++ [nextPoly] := by
        dsimp only [s2, PCRSpaceStep.next, keep]
        have := map_range_snoc_getD base [cur] nextPoly [] (base.length + 1) (by simp)
        simpa [cfg1, List.append_assoc] using this
      have hnextEqAcc : sparsePolyToMvPoly nextPoly =
          ((u :: acc).map MvPolynomial.X).prod * sparsePolyToMvPoly ax := by
        rw [hnextMv, hcur, ← mul_assoc, ← List.prod_cons, ← List.map_cons]
      have hD' : us.length + (u :: acc).length + B ≤ D := by
        simp only [List.length_cons] at hD ⊢; omega
      let tail := pcrMulPolyByVars cnf base ax B D haxLen haxTerms us (u :: acc) nextPoly
        hnextEqAcc hnextLen hnextTerms hD'
      have hrun2 : pcrSpaceRun (base ++ [cur]) [s1, s2] = base ++ [nextPoly] := by
        dsimp only [pcrSpaceRun]; rw [hcfg1, hcfg2]
      refine ⟨([s1, s2] ++ tail.1.1, tail.1.2),
        { valid := by
            rw [pcrSpaceValid_append]
            refine ⟨⟨hs1, by rw [hcfg1]; exact hs2, trivial⟩, ?_⟩
            rw [hrun2]; exact tail.2.valid
          run := by rw [pcrSpaceRun_append, hrun2]; exact tail.2.run
          mvEq := by
            rw [tail.2.mvEq]
            simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
          len := tail.2.len
          terms := fun tm htm => by
            have := tail.2.terms tm htm
            simp only [List.length_cons] at this ⊢; omega
          stepsLe := by
            have := tail.2.stepsLe
            simp only [List.length_append, List.length_cons, List.length_nil]
            omega
          monSp := by
            apply pcrTraceMonomialSpace_append_le
            · apply pcrTraceMonomialSpace_le
              intro m hm
              have htr : pcrSpaceTrace (base ++ [cur]) [s1, s2] =
                  [base ++ [cur], cfg1, base ++ [nextPoly]] := by
                dsimp only [pcrSpaceTrace]; rw [hcfg1, hcfg2]
              rw [htr] at hm
              have h1 := cfgPCRMonomialSpace_append_singleton_le base cur hcard
              have h2 : cfgPCRMonomialSpace cfg1 ≤ cfgPCRMonomialSpace (base ++ [cur]) + 3 := by
                have := cfgPCRMonomialSpace_append_singleton_le (base ++ [cur]) nextPoly hnextCard
                simpa [cfg1, List.append_assoc] using this
              have h3 := cfgPCRMonomialSpace_append_singleton_le base nextPoly hnextCard
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl <;> omega
            · rw [hrun2]; exact tail.2.monSp
          maxDeg := by
            apply pcrTraceMaxDegree_append_le
            · apply pcrTraceMaxDegree_le_of_step_poly
              · dsimp only [cfgPCRMaxDegree]
                rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
                  List.foldl_nil]
                exact max_le (le_max_left _ _) (le_trans hcurDeg (le_max_right _ _))
              · intro s hs
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl
                · exact le_trans hnextDeg (le_max_right _ _)
                · trivial
            · rw [hrun2]; exact tail.2.maxDeg }⟩

private structure MulClauseProps {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (D : Nat) (extras cur : Clause n)
    (steps : List (PCRSpaceStep F n)) : Prop where
  valid : pcrSpaceValid cnf (base ++ [pcrClausePoly F cur]) steps
  run : pcrSpaceRun (base ++ [pcrClausePoly F cur]) steps =
    base ++ [pcrClausePoly F (extras.reverse ++ cur)]
  stepsLe : steps.length ≤ 2 * extras.length
  monSp : pcrTraceMonomialSpace (base ++ [pcrClausePoly F cur]) steps ≤ cfgPCRMonomialSpace base + 2
  maxDeg : pcrTraceMaxDegree (base ++ [pcrClausePoly F cur]) steps ≤ max (cfgPCRMaxDegree base) D

private noncomputable def pcrMulClauseVars {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (D : Nat) :
    ∀ (extras cur : Clause n), extras.length + cur.length ≤ D →
      { steps : List (PCRSpaceStep F n) // MulClauseProps cnf base D extras cur steps }
  | [], cur, hD =>
      ⟨[],
        { valid := trivial, run := rfl, stepsLe := by simp,
          monSp := by
            apply pcrTraceMonomialSpace_le; intro m hm
            simp only [pcrSpaceTrace, List.mem_singleton] at hm; subst hm
            exact le_trans (cfgPCRMonomialSpace_append_singleton_le base (pcrClausePoly F cur)
              (card_pcrPolyMonomials_pcrClausePoly_le_one _)) (by omega)
          maxDeg := by
            apply pcrTraceMaxDegree_le_of_step_poly
            · dsimp only [cfgPCRMaxDegree]
              rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
              have hcDeg : pcrPolyDegree (pcrClausePoly F cur) ≤ D :=
                pcrPolyDegree_le_of_all_len (pcrClausePoly F cur) D fun tm htm => by
                  simp only [pcrClausePoly, List.mem_singleton] at htm; subst htm; simp at hD ⊢; exact hD
              exact max_le (le_max_left _ _) (le_trans hcDeg (le_max_right _ _))
            · intro s hs; cases hs }⟩
  | l :: ls, cur, hD => by
      let u := pcrTwinLitVar l; let pCur := pcrClausePoly F cur; let pNext := pcrClausePoly F (l :: cur)
      have hcurDeg : pcrPolyDegree pCur ≤ D := pcrPolyDegree_le_of_all_len pCur D fun tm htm => by
        simp only [pCur, pcrClausePoly, List.mem_singleton] at htm; subst htm; simp at hD ⊢; omega
      have hnextDeg : pcrPolyDegree pNext ≤ D := pcrPolyDegree_le_of_all_len pNext D fun tm htm => by
        simp only [pNext, pcrClausePoly, List.mem_singleton] at htm; subst htm; simp at hD ⊢; omega
      let s1 : PCRSpaceStep F n := .mulVarStep u base.length pNext
      have hs1 : s1.Valid cnf (base ++ [pCur]) := by
        refine ⟨by simp, ?_⟩
        simp only [List.getElem_append_right (Nat.le_refl base.length), Nat.sub_self,
          List.getElem_cons_zero, pCur, pNext, u, sparsePolyToMvPoly_pcrClausePoly, List.map_cons, List.prod_cons]
      let cfg1 := base ++ [pCur, pNext]
      have hcfg1 : s1.next (base ++ [pCur]) = cfg1 := by simp [s1, PCRSpaceStep.next, cfg1, List.append_assoc]
      let keep := List.range base.length ++ [base.length + 1]; let s2 : PCRSpaceStep F n := .erase keep
      have hs2 : s2.Valid cnf cfg1 := by
        refine ⟨nodup_range_snoc base.length (base.length + 1) (by omega), fun i hi => ?_⟩
        simp only [cfg1, List.length_append, List.length_cons, List.length_nil]
        rcases List.mem_append.mp hi with h1 | h2
        · have := List.mem_range.mp h1; omega
        · simp only [List.mem_singleton] at h2; omega
      have hcfg2 : s2.next cfg1 = base ++ [pNext] := by
        dsimp only [s2, PCRSpaceStep.next, keep]
        simpa [cfg1, List.append_assoc] using map_range_snoc_getD base [pCur] pNext [] (base.length + 1) (by simp)
      let tail := pcrMulClauseVars cnf base D ls (l :: cur) (by simp only [List.length_cons] at hD ⊢; omega)
      have hrun2 : pcrSpaceRun (base ++ [pCur]) [s1, s2] = base ++ [pNext] := by
        dsimp only [pcrSpaceRun]; rw [hcfg1, hcfg2]
      refine ⟨[s1, s2] ++ tail.1,
        { valid := by
            rw [pcrSpaceValid_append]
            refine ⟨⟨hs1, by rw [hcfg1]; exact hs2, trivial⟩, by rw [hrun2]; exact tail.2.valid⟩
          run := by rw [pcrSpaceRun_append, hrun2, tail.2.run]; simp [List.reverse_cons, List.append_assoc]
          stepsLe := by
            have := tail.2.stepsLe; simp only [List.length_append, List.length_cons, List.length_nil]; omega
          monSp := by
            apply pcrTraceMonomialSpace_append_le
            · apply pcrTraceMonomialSpace_le; intro m hm
              have htr : pcrSpaceTrace (base ++ [pCur]) [s1, s2] = [base ++ [pCur], cfg1, base ++ [pNext]] := by
                dsimp only [pcrSpaceTrace]; rw [hcfg1, hcfg2]
              rw [htr] at hm
              have h1 := cfgPCRMonomialSpace_append_singleton_le base pCur
                (card_pcrPolyMonomials_pcrClausePoly_le_one _)
              have h2 : cfgPCRMonomialSpace cfg1 ≤ cfgPCRMonomialSpace (base ++ [pCur]) + 1 := by
                simpa [cfg1, List.append_assoc] using cfgPCRMonomialSpace_append_singleton_le
                  (base ++ [pCur]) pNext (card_pcrPolyMonomials_pcrClausePoly_le_one _)
              have h3 := cfgPCRMonomialSpace_append_singleton_le base pNext
                (card_pcrPolyMonomials_pcrClausePoly_le_one _)
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl <;> omega
            · rw [hrun2]; exact tail.2.monSp
          maxDeg := by
            apply pcrTraceMaxDegree_append_le
            · apply pcrTraceMaxDegree_le_of_step_poly
              · dsimp only [cfgPCRMaxDegree]
                rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
                exact max_le (le_max_left _ _) (le_trans hcurDeg (le_max_right _ _))
              · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
                rcases hs with rfl | rfl
                · exact le_trans hnextDeg (le_max_right _ _)
                · trivial
            · rw [hrun2]; exact tail.2.maxDeg }⟩

private theorem perm_filter_add_pivot {n : Nat} (p : Lit n) (c₀ c : Clause n)
    (hc₀Nd : c₀.Nodup) (hcNd : c.Nodup) (hp0 : p ∈ c₀) (hpnot : p ∉ c)
    (hsub : ∀ l ∈ c₀, l = p ∨ l ∈ c) :
    ((c.filter (fun l => decide (l ∉ c₀))).reverse ++ c₀).Perm (p :: c) := by
  let ext := c.filter (fun l => decide (l ∉ c₀))
  have hnd : (ext.reverse ++ c₀).Nodup := by
    rw [List.nodup_append]
    refine ⟨List.nodup_reverse.mpr (hcNd.filter _), hc₀Nd, fun a ha b hb heq => ?_⟩
    subst heq; rw [List.mem_reverse, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2 hb
  refine (List.perm_ext_iff_of_nodup hnd (List.nodup_cons.mpr ⟨hpnot, hcNd⟩)).mpr fun l => ?_
  simp only [List.mem_append, List.mem_reverse, List.mem_filter, decide_eq_true_eq, List.mem_cons, ext]
  constructor
  · rintro (⟨h1, _⟩ | h2)
    · exact Or.inr h1
    · exact hsub l h2
  · rintro (rfl | hlc)
    · exact Or.inr hp0
    · by_cases h0 : l ∈ c₀ <;> [exact Or.inr h0; exact Or.inl ⟨hlc, h0⟩]

/-- **Exact-Width `PCR` Resolution Simulator (`pcrSimExactResolve`):**
Derives `pcrClausePoly F c` from `base[iL] = pcrClausePoly F cL` and `base[iR] = pcrClausePoly F cR`
over any `[Field F]` without literal duplication, attaining degree `≤ max (cfgPCRMaxDegree base) D`
whenever `c.length + 1 ≤ D`, monomial space `≤ cfgPCRMonomialSpace base + 6`, and length
`≤ 6 * c.length + 7`. -/
noncomputable def pcrSimExactResolve {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (v : Fin n) (iL iR D : Nat) (cL cR c : Clause n)
    (hiL : iL < base.length) (hiR : iR < base.length)
    (hLeq : base[iL]'hiL = pcrClausePoly F cL) (hReq : base[iR]'hiR = pcrClausePoly F cR)
    (hcLNd : cL.Nodup) (hcRNd : cR.Nodup) (hcNd : c.Nodup)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hnotL : ⟨v, true⟩ ∉ c) (hnotR : ⟨v, false⟩ ∉ c)
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c) (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (hcD : c.length + 1 ≤ D) :
    { steps : List (PCRSpaceStep F n) //
      pcrSpaceValid cnf base steps ∧
      pcrSpaceRun base steps = base ++ [pcrClausePoly F c] ∧
      steps.length ≤ 6 * c.length + 7 ∧
      pcrTraceMonomialSpace base steps ≤ cfgPCRMonomialSpace base + 6 ∧
      pcrTraceMaxDegree base steps ≤ max (cfgPCRMaxDegree base) D } := by
  let v₁ : Fin (2 * n) := pcrTwinLitVar ⟨v, false⟩
  let v₂ : Fin (2 * n) := pcrTwinLitVar ⟨v, true⟩
  let twinAx : SparsePoly F (2 * n) := [(1, [v₁]), (1, [v₂]), (-1, [])]
  have htwinMv : sparsePolyToMvPoly twinAx = MvPolynomial.X v₁ + MvPolynomial.X v₂ - 1 := by
    simp only [twinAx, sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.prod_cons, List.prod_nil, mul_one,
      map_one, map_neg, one_mul, neg_one_mul]
    ring
  have htwinDeg : pcrPolyDegree twinAx ≤ D :=
    pcrPolyDegree_le_of_all_len twinAx D fun tm htm => by
      simp only [twinAx, List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl | rfl <;> simp <;> omega
  let sTwin : PCRSpaceStep F n := .twinStep v twinAx
  have hsTwin : sTwin.Valid cnf base := by
    simpa [sTwin, PCRSpaceStep.Valid, v₁, v₂, pcrTwinLitVar_false, pcrTwinLitVar_true] using htwinMv
  let monC := c.map pcrTwinLitVar
  have hmonCLen : monC.length = c.length := by simp [monC]
  let mulTwin := pcrMulPolyByVars cnf base twinAx 1 D (by simp [twinAx])
    (fun tm htm => by
      simp only [twinAx, List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl | rfl <;> simp)
    monC.reverse [] twinAx (by simp) (by simp [twinAx])
    (fun tm htm => by
      simp only [twinAx, List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl | rfl <;> simp)
    (by simp [hmonCLen]; omega)
  let qTwin := mulTwin.1.2
  have hqTwinCard : (pcrPolyMonomials qTwin).card ≤ 3 :=
    le_trans (card_pcrPolyMonomials_le_length qTwin) mulTwin.2.len
  have hqTwinDeg : pcrPolyDegree qTwin ≤ D :=
    pcrPolyDegree_le_of_all_len qTwin D fun tm htm =>
      le_trans (mulTwin.2.terms tm htm) (by simp [hmonCLen]; omega)
  have hqTwinMv : sparsePolyToMvPoly qTwin =
      (monC.map MvPolynomial.X).prod * (MvPolynomial.X v₁ + MvPolynomial.X v₂ - 1) := by
    rw [mulTwin.2.mvEq, List.append_nil, List.reverse_reverse, htwinMv]
  let ph1 := [sTwin] ++ mulTwin.1.1
  let base1 := base ++ [qTwin]
  have hph1Val : pcrSpaceValid cnf base ph1 := by
    rw [show ph1 = [sTwin] ++ mulTwin.1.1 from rfl, pcrSpaceValid_append]
    exact ⟨⟨hsTwin, trivial⟩, by simp only [pcrSpaceRun, sTwin, PCRSpaceStep.next]; exact mulTwin.2.valid⟩
  have hph1Run : pcrSpaceRun base ph1 = base1 := by
    rw [show ph1 = [sTwin] ++ mulTwin.1.1 from rfl, pcrSpaceRun_append]
    simpa [pcrSpaceRun, sTwin, PCRSpaceStep.next, base1] using mulTwin.2.run
  have hph1Sp : pcrTraceMonomialSpace base ph1 ≤ cfgPCRMonomialSpace base + 6 := by
    apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_le
      intro m hm
      simp only [pcrSpaceTrace, sTwin, PCRSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
      have hc := cfgPCRMonomialSpace_append_singleton_le base twinAx (B := 3)
        (le_trans (card_pcrPolyMonomials_le_length twinAx) (by simp [twinAx]))
      rcases hm with rfl | rfl <;> omega
    · simpa [pcrSpaceRun, sTwin, PCRSpaceStep.next] using mulTwin.2.monSp
  have hph1Deg : pcrTraceMaxDegree base ph1 ≤ max (cfgPCRMaxDegree base) D := by
    apply pcrTraceMaxDegree_append_le
    · apply pcrTraceMaxDegree_le_of_step_poly _ _ _ (le_max_left _ _)
      intro s hs; simp only [List.mem_singleton] at hs; subst hs
      exact le_trans htwinDeg (le_max_right _ _)
    · simpa [pcrSpaceRun, sTwin, PCRSpaceStep.next] using mulTwin.2.maxDeg
  have hbase1Sp : cfgPCRMonomialSpace base1 ≤ cfgPCRMonomialSpace base + 3 :=
    cfgPCRMonomialSpace_append_singleton_le base qTwin hqTwinCard
  have hbase1Deg : cfgPCRMaxDegree base1 ≤ max (cfgPCRMaxDegree base) D := by
    dsimp only [cfgPCRMaxDegree, base1]
    rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact max_le (le_max_left _ _) (le_trans hqTwinDeg (le_max_right _ _))
  -- Phase 2: copy and weaken `cL` with `L'`, form `qMid = (1 - X v₁) * ∏ c`
  let L' := c.filter (fun l => decide (l ∉ cL))
  have hLperm : (L'.reverse ++ cL).Perm (⟨v, true⟩ :: c) :=
    perm_filter_add_pivot ⟨v, true⟩ cL c hcLNd hcNd hvL hnotL hsubL
  have hLlen : L'.length + cL.length = c.length + 1 := by
    have := hLperm.length_eq
    simpa [List.length_append, List.length_reverse] using this
  let sCopyL : PCRSpaceStep F n := .linCombStep 1 0 iL iL (pcrClausePoly F cL)
  have hsCopyL : sCopyL.Valid cnf base1 := by
    refine ⟨by simp [base1]; omega, by simp [base1]; omega, ?_⟩
    have hget : base1[iL]'(by simp [base1]; omega) = pcrClausePoly F cL := by
      dsimp only [base1]
      rw [List.getElem_append_left hiL, hLeq]
    rw [hget]
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero]
  have hcLDeg : pcrPolyDegree (pcrClausePoly F cL) ≤ D :=
    pcrPolyDegree_le_of_all_len _ D fun tm htm => by
      simp only [pcrClausePoly, List.mem_singleton] at htm
      subst htm; simp only [List.length_map]; omega
  let mulL := pcrMulClauseVars cnf base1 D L' cL (by omega)
  let cLext := L'.reverse ++ cL
  let pLext := pcrClausePoly F cLext
  let base12 := base1 ++ [pLext]
  let qMid : SparsePoly F (2 * n) := [(1, monC), (-1, v₁ :: monC)]
  have hqMidCard : (pcrPolyMonomials qMid).card ≤ 2 :=
    le_trans (card_pcrPolyMonomials_le_length qMid) (by simp [qMid])
  have hqMidDeg : pcrPolyDegree qMid ≤ D :=
    pcrPolyDegree_le_of_all_len qMid D fun tm htm => by
      simp only [qMid, List.mem_cons, List.not_mem_nil, or_false] at htm
      rcases htm with rfl | rfl <;> simp [hmonCLen] <;> omega
  have hqMidMv : sparsePolyToMvPoly qMid =
      (monC.map MvPolynomial.X).prod - MvPolynomial.X v₁ * (monC.map MvPolynomial.X).prod := by
    simp only [qMid, sparsePolyToMvPoly, SparsePoly.evalHom, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, List.prod_cons, map_one, map_neg, one_mul,
      neg_one_mul]
    ring
  let sDiff : PCRSpaceStep F n := .linCombStep 1 (-1) (base.length + 1) base.length qMid
  have hsDiff : sDiff.Valid cnf base12 := by
    refine ⟨by simp [base12, base1], by simp [base12, base1], ?_⟩
    have hg1 : base12[base.length + 1]'(by simp [base12, base1]) = pLext := by
      simp [base12, base1, List.append_assoc]
    have hg0 : base12[base.length]'(by simp [base12, base1]) = qTwin := by
      simp [base12, base1, List.append_assoc]
    have hpLextMv : sparsePolyToMvPoly pLext =
        MvPolynomial.X v₂ * (monC.map MvPolynomial.X).prod := by
      rw [show pLext = pcrClausePoly F cLext from rfl, sparsePolyToMvPoly_pcrClausePoly]
      have h1 := (hLperm.map (fun l => (MvPolynomial.X (pcrTwinLitVar l) :
        MvPolynomial (Fin (2 * n)) F))).prod_eq
      rw [h1]
      simp only [List.map_cons, List.prod_cons, v₂, monC, List.map_map, Function.comp_def]
    rw [hg1, hg0, hpLextMv, hqTwinMv, hqMidMv]
    simp only [map_one, map_neg, one_mul, neg_mul]
    ring
  let keepMid := List.range base.length ++ [base.length + 2]
  let sErMid : PCRSpaceStep F n := .erase keepMid
  have hsErMid : sErMid.Valid cnf (base12 ++ [qMid]) := by
    refine ⟨nodup_range_snoc base.length (base.length + 2) (by omega), fun i hi => ?_⟩
    simp only [base12, base1, List.length_append, List.length_cons, List.length_nil]
    rcases List.mem_append.mp hi with h1 | h2
    · have := List.mem_range.mp h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hErMidRun : sErMid.next (base12 ++ [qMid]) = base ++ [qMid] := by
    dsimp only [sErMid, PCRSpaceStep.next, keepMid]
    have := map_range_snoc_getD base [qTwin, pLext] qMid [] (base.length + 2) (by simp)
    simpa [base12, base1, List.append_assoc] using this
  let ph2 := [sCopyL] ++ mulL.1 ++ [sDiff, sErMid]
  let base2 := base ++ [qMid]
  have hph2Val : pcrSpaceValid cnf base1 ph2 := by
    rw [show ph2 = ([sCopyL] ++ mulL.1) ++ [sDiff, sErMid] by simp [ph2, List.append_assoc]]
    rw [pcrSpaceValid_append, pcrSpaceValid_append]
    refine ⟨⟨⟨hsCopyL, trivial⟩, by simp only [pcrSpaceRun, sCopyL, PCRSpaceStep.next]; exact mulL.2.valid⟩, ?_⟩
    have hr : pcrSpaceRun base1 ([sCopyL] ++ mulL.1) = base12 := by
      rw [pcrSpaceRun_append]
      simpa [pcrSpaceRun, sCopyL, PCRSpaceStep.next, base12, pLext, cLext] using mulL.2.run
    rw [hr]
    exact ⟨hsDiff, hsErMid, trivial⟩
  have hph2Run : pcrSpaceRun base1 ph2 = base2 := by
    rw [show ph2 = ([sCopyL] ++ mulL.1) ++ [sDiff, sErMid] by simp [ph2, List.append_assoc]]
    rw [pcrSpaceRun_append base1 ([sCopyL] ++ mulL.1) [sDiff, sErMid]]
    have hr : pcrSpaceRun base1 ([sCopyL] ++ mulL.1) = base12 := by
      rw [pcrSpaceRun_append]
      simpa [pcrSpaceRun, sCopyL, PCRSpaceStep.next, base12, pLext, cLext] using mulL.2.run
    rw [hr]
    simpa [pcrSpaceRun, sDiff, PCRSpaceStep.next, base2] using hErMidRun
  have hph2Sp : pcrTraceMonomialSpace base1 ph2 ≤ cfgPCRMonomialSpace base + 6 := by
    rw [show ph2 = ([sCopyL] ++ mulL.1) ++ [sDiff, sErMid] by simp [ph2, List.append_assoc]]
    apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_append_le
      · apply pcrTraceMonomialSpace_le
        intro m hm
        simp only [pcrSpaceTrace, sCopyL, PCRSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
        have hc := cfgPCRMonomialSpace_append_singleton_le base1 (pcrClausePoly F cL)
          (card_pcrPolyMonomials_pcrClausePoly_le_one _)
        rcases hm with rfl | rfl <;> omega
      · simp only [pcrSpaceRun, sCopyL, PCRSpaceStep.next]
        exact le_trans mulL.2.monSp (by omega)
    · have hr : pcrSpaceRun base1 ([sCopyL] ++ mulL.1) = base12 := by
        rw [pcrSpaceRun_append]
        simpa [pcrSpaceRun, sCopyL, PCRSpaceStep.next, base12, pLext, cLext] using mulL.2.run
      rw [hr]
      apply pcrTraceMonomialSpace_le
      intro m hm
      have htr : pcrSpaceTrace base12 [sDiff, sErMid] = [base12, base12 ++ [qMid], base ++ [qMid]] := by
        dsimp only [pcrSpaceTrace]
        rw [show sDiff.next base12 = base12 ++ [qMid] from rfl, hErMidRun]
      rw [htr] at hm
      have h12 : cfgPCRMonomialSpace base12 ≤ cfgPCRMonomialSpace base + 4 := by
        dsimp only [base12]
        have := cfgPCRMonomialSpace_append_singleton_le base1 pLext
          (card_pcrPolyMonomials_pcrClausePoly_le_one _)
        omega
      have h13 : cfgPCRMonomialSpace (base12 ++ [qMid]) ≤ cfgPCRMonomialSpace base + 6 := by
        have := cfgPCRMonomialSpace_append_singleton_le base12 qMid hqMidCard
        omega
      have h14 : cfgPCRMonomialSpace (base ++ [qMid]) ≤ cfgPCRMonomialSpace base + 2 :=
        cfgPCRMonomialSpace_append_singleton_le base qMid hqMidCard
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> omega
  have hph2Deg : pcrTraceMaxDegree base1 ph2 ≤ max (cfgPCRMaxDegree base) D := by
    rw [show ph2 = ([sCopyL] ++ mulL.1) ++ [sDiff, sErMid] by simp [ph2, List.append_assoc]]
    apply pcrTraceMaxDegree_append_le
    · apply pcrTraceMaxDegree_append_le
      · apply pcrTraceMaxDegree_le_of_step_poly _ _ _ hbase1Deg
        intro s hs; simp only [List.mem_singleton] at hs; subst hs
        exact le_trans hcLDeg (le_max_right _ _)
      · simp only [pcrSpaceRun, sCopyL, PCRSpaceStep.next]
        exact le_trans mulL.2.maxDeg (max_le hbase1Deg (le_max_right _ _))
    · have hr : pcrSpaceRun base1 ([sCopyL] ++ mulL.1) = base12 := by
        rw [pcrSpaceRun_append]
        simpa [pcrSpaceRun, sCopyL, PCRSpaceStep.next, base12, pLext, cLext] using mulL.2.run
      rw [hr]
      apply pcrTraceMaxDegree_le_of_step_poly
      · dsimp only [cfgPCRMaxDegree, base12]
        rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hpLextDeg : pcrPolyDegree pLext ≤ D :=
          pcrPolyDegree_le_of_all_len _ D fun tm htm => by
            simp only [pLext, pcrClausePoly, List.mem_singleton] at htm
            subst htm; simp only [List.length_map, cLext, List.length_append, List.length_reverse]
            omega
        exact max_le hbase1Deg (le_trans hpLextDeg (le_max_right _ _))
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact le_trans hqMidDeg (le_max_right _ _)
        · trivial
  -- Phase 3: copy and weaken `cR` with `R'`, add `qMid + pRext = pcrClausePoly F c`
  let R' := c.filter (fun l => decide (l ∉ cR))
  have hRperm : (R'.reverse ++ cR).Perm (⟨v, false⟩ :: c) :=
    perm_filter_add_pivot ⟨v, false⟩ cR c hcRNd hcNd hvR hnotR hsubR
  have hRlen : R'.length + cR.length = c.length + 1 := by
    have := hRperm.length_eq
    simpa [List.length_append, List.length_reverse] using this
  have hbase2Sp : cfgPCRMonomialSpace base2 ≤ cfgPCRMonomialSpace base + 2 :=
    cfgPCRMonomialSpace_append_singleton_le base qMid hqMidCard
  have hbase2Deg : cfgPCRMaxDegree base2 ≤ max (cfgPCRMaxDegree base) D := by
    dsimp only [cfgPCRMaxDegree, base2]
    rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact max_le (le_max_left _ _) (le_trans hqMidDeg (le_max_right _ _))
  let sCopyR : PCRSpaceStep F n := .linCombStep 1 0 iR iR (pcrClausePoly F cR)
  have hsCopyR : sCopyR.Valid cnf base2 := by
    refine ⟨by simp [base2]; omega, by simp [base2]; omega, ?_⟩
    have hget : base2[iR]'(by simp [base2]; omega) = pcrClausePoly F cR := by
      dsimp only [base2]
      rw [List.getElem_append_left hiR, hReq]
    rw [hget]
    simp only [map_one, map_zero, one_mul, zero_mul, add_zero]
  have hcRDeg : pcrPolyDegree (pcrClausePoly F cR) ≤ D :=
    pcrPolyDegree_le_of_all_len _ D fun tm htm => by
      simp only [pcrClausePoly, List.mem_singleton] at htm
      subst htm; simp only [List.length_map]; omega
  let mulR := pcrMulClauseVars cnf base2 D R' cR (by omega)
  let cRext := R'.reverse ++ cR
  let pRext := pcrClausePoly F cRext
  let base23 := base2 ++ [pRext]
  let pOut := pcrClausePoly F c
  have hpOutDeg : pcrPolyDegree pOut ≤ D :=
    pcrPolyDegree_le_of_all_len pOut D fun tm htm => by
      simp only [pOut, pcrClausePoly, List.mem_singleton] at htm
      subst htm; simp only [List.length_map]; omega
  let sAdd : PCRSpaceStep F n := .linCombStep 1 1 base.length (base.length + 1) pOut
  have hsAdd : sAdd.Valid cnf base23 := by
    refine ⟨by simp [base23, base2], by simp [base23, base2], ?_⟩
    have hg0 : base23[base.length]'(by simp [base23, base2]) = qMid := by
      simp [base23, base2, List.append_assoc]
    have hg1 : base23[base.length + 1]'(by simp [base23, base2]) = pRext := by
      simp [base23, base2, List.append_assoc]
    have hpRextMv : sparsePolyToMvPoly pRext =
        MvPolynomial.X v₁ * (monC.map MvPolynomial.X).prod := by
      rw [show pRext = pcrClausePoly F cRext from rfl, sparsePolyToMvPoly_pcrClausePoly]
      have h1 := (hRperm.map (fun l => (MvPolynomial.X (pcrTwinLitVar l) :
        MvPolynomial (Fin (2 * n)) F))).prod_eq
      rw [h1]
      simp only [List.map_cons, List.prod_cons, v₁, monC, List.map_map, Function.comp_def]
    have hpOutMv : sparsePolyToMvPoly pOut = (monC.map MvPolynomial.X).prod := by
      rw [show pOut = pcrClausePoly F c from rfl, sparsePolyToMvPoly_pcrClausePoly]
      simp only [monC, List.map_map, Function.comp_def]
    rw [hg0, hg1, hqMidMv, hpRextMv, hpOutMv]
    simp only [map_one, one_mul]
    ring
  let keepFin := List.range base.length ++ [base.length + 2]
  let sErFin : PCRSpaceStep F n := .erase keepFin
  have hsErFin : sErFin.Valid cnf (base23 ++ [pOut]) := by
    refine ⟨nodup_range_snoc base.length (base.length + 2) (by omega), fun i hi => ?_⟩
    simp only [base23, base2, List.length_append, List.length_cons, List.length_nil]
    rcases List.mem_append.mp hi with h1 | h2
    · have := List.mem_range.mp h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hErFinRun : sErFin.next (base23 ++ [pOut]) = base ++ [pOut] := by
    dsimp only [sErFin, PCRSpaceStep.next, keepFin]
    have := map_range_snoc_getD base [qMid, pRext] pOut [] (base.length + 2) (by simp)
    simpa [base23, base2, List.append_assoc] using this
  let ph3 := [sCopyR] ++ mulR.1 ++ [sAdd, sErFin]
  have hph3Val : pcrSpaceValid cnf base2 ph3 := by
    rw [show ph3 = ([sCopyR] ++ mulR.1) ++ [sAdd, sErFin] by simp [ph3, List.append_assoc]]
    rw [pcrSpaceValid_append, pcrSpaceValid_append]
    refine ⟨⟨⟨hsCopyR, trivial⟩, by simp only [pcrSpaceRun, sCopyR, PCRSpaceStep.next]; exact mulR.2.valid⟩, ?_⟩
    have hr : pcrSpaceRun base2 ([sCopyR] ++ mulR.1) = base23 := by
      rw [pcrSpaceRun_append]
      simpa [pcrSpaceRun, sCopyR, PCRSpaceStep.next, base23, pRext, cRext] using mulR.2.run
    rw [hr]
    exact ⟨hsAdd, hsErFin, trivial⟩
  have hph3Run : pcrSpaceRun base2 ph3 = base ++ [pOut] := by
    rw [show ph3 = ([sCopyR] ++ mulR.1) ++ [sAdd, sErFin] by simp [ph3, List.append_assoc]]
    rw [pcrSpaceRun_append base2 ([sCopyR] ++ mulR.1) [sAdd, sErFin]]
    have hr : pcrSpaceRun base2 ([sCopyR] ++ mulR.1) = base23 := by
      rw [pcrSpaceRun_append]
      simpa [pcrSpaceRun, sCopyR, PCRSpaceStep.next, base23, pRext, cRext] using mulR.2.run
    rw [hr]
    simpa [pcrSpaceRun, sAdd, PCRSpaceStep.next] using hErFinRun
  have hph3Sp : pcrTraceMonomialSpace base2 ph3 ≤ cfgPCRMonomialSpace base + 6 := by
    rw [show ph3 = ([sCopyR] ++ mulR.1) ++ [sAdd, sErFin] by simp [ph3, List.append_assoc]]
    apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_append_le
      · apply pcrTraceMonomialSpace_le
        intro m hm
        simp only [pcrSpaceTrace, sCopyR, PCRSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
        have hc := cfgPCRMonomialSpace_append_singleton_le base2 (pcrClausePoly F cR)
          (card_pcrPolyMonomials_pcrClausePoly_le_one _)
        rcases hm with rfl | rfl <;> omega
      · simp only [pcrSpaceRun, sCopyR, PCRSpaceStep.next]
        exact le_trans mulR.2.monSp (by omega)
    · have hr : pcrSpaceRun base2 ([sCopyR] ++ mulR.1) = base23 := by
        rw [pcrSpaceRun_append]
        simpa [pcrSpaceRun, sCopyR, PCRSpaceStep.next, base23, pRext, cRext] using mulR.2.run
      rw [hr]
      apply pcrTraceMonomialSpace_le
      intro m hm
      have htr : pcrSpaceTrace base23 [sAdd, sErFin] = [base23, base23 ++ [pOut], base ++ [pOut]] := by
        dsimp only [pcrSpaceTrace]
        rw [show sAdd.next base23 = base23 ++ [pOut] from rfl, hErFinRun]
      rw [htr] at hm
      have h23 : cfgPCRMonomialSpace base23 ≤ cfgPCRMonomialSpace base + 3 := by
        dsimp only [base23]
        have := cfgPCRMonomialSpace_append_singleton_le base2 pRext
          (card_pcrPolyMonomials_pcrClausePoly_le_one _)
        omega
      have h24 : cfgPCRMonomialSpace (base23 ++ [pOut]) ≤ cfgPCRMonomialSpace base + 4 := by
        have := cfgPCRMonomialSpace_append_singleton_le base23 pOut
          (card_pcrPolyMonomials_pcrClausePoly_le_one _)
        omega
      have h25 : cfgPCRMonomialSpace (base ++ [pOut]) ≤ cfgPCRMonomialSpace base + 1 :=
        cfgPCRMonomialSpace_append_singleton_le base pOut
          (card_pcrPolyMonomials_pcrClausePoly_le_one _)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl <;> omega
  have hph3Deg : pcrTraceMaxDegree base2 ph3 ≤ max (cfgPCRMaxDegree base) D := by
    rw [show ph3 = ([sCopyR] ++ mulR.1) ++ [sAdd, sErFin] by simp [ph3, List.append_assoc]]
    apply pcrTraceMaxDegree_append_le
    · apply pcrTraceMaxDegree_append_le
      · apply pcrTraceMaxDegree_le_of_step_poly _ _ _ hbase2Deg
        intro s hs; simp only [List.mem_singleton] at hs; subst hs
        exact le_trans hcRDeg (le_max_right _ _)
      · simp only [pcrSpaceRun, sCopyR, PCRSpaceStep.next]
        exact le_trans mulR.2.maxDeg (max_le hbase2Deg (le_max_right _ _))
    · have hr : pcrSpaceRun base2 ([sCopyR] ++ mulR.1) = base23 := by
        rw [pcrSpaceRun_append]
        simpa [pcrSpaceRun, sCopyR, PCRSpaceStep.next, base23, pRext, cRext] using mulR.2.run
      rw [hr]
      apply pcrTraceMaxDegree_le_of_step_poly
      · dsimp only [cfgPCRMaxDegree, base23]
        rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hpRextDeg : pcrPolyDegree pRext ≤ D :=
          pcrPolyDegree_le_of_all_len _ D fun tm htm => by
            simp only [pRext, pcrClausePoly, List.mem_singleton] at htm
            subst htm; simp only [List.length_map, cRext, List.length_append, List.length_reverse]
            omega
        exact max_le hbase2Deg (le_trans hpRextDeg (le_max_right _ _))
      · intro s hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
        rcases hs with rfl | rfl
        · exact le_trans hpOutDeg (le_max_right _ _)
        · trivial
  have hlenL' : L'.length ≤ c.length := List.length_filter_le _ _
  have hlenR' : R'.length ≤ c.length := List.length_filter_le _ _
  refine ⟨ph1 ++ ph2 ++ ph3, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pcrSpaceValid_append, pcrSpaceValid_append]
    exact ⟨⟨hph1Val, by rw [hph1Run]; exact hph2Val⟩,
      by rw [pcrSpaceRun_append, hph1Run, hph2Run]; exact hph3Val⟩
  · rw [pcrSpaceRun_append base (ph1 ++ ph2) ph3, pcrSpaceRun_append base ph1 ph2,
      hph1Run, hph2Run]
    exact hph3Run
  · have h1 := mulTwin.2.stepsLe
    have h2 := mulL.2.stepsLe
    have h3 := mulR.2.stepsLe
    simp only [ph1, ph2, ph3, List.length_append, List.length_cons, List.length_nil,
      List.length_reverse, hmonCLen] at h1 ⊢
    omega
  · apply pcrTraceMonomialSpace_append_le
    · apply pcrTraceMonomialSpace_append_le base ph1 ph2 hph1Sp
        (by rw [hph1Run]; exact hph2Sp)
    · rw [pcrSpaceRun_append, hph1Run, hph2Run]; exact hph3Sp
  · apply pcrTraceMaxDegree_append_le
    · apply pcrTraceMaxDegree_append_le base ph1 ph2 hph1Deg
        (by rw [hph1Run]; exact hph2Deg)
    · rw [pcrSpaceRun_append, hph1Run, hph2Run]; exact hph3Deg

private structure PCRRunProp {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (cfg₁ cfg₂ : List (SparsePoly F (2 * n))) (B D L : Nat)
    (steps : List (PCRSpaceStep F n)) : Prop where
  valid : pcrSpaceValid cnf cfg₁ steps
  run : pcrSpaceRun cfg₁ steps = cfg₂
  lenLe : steps.length ≤ L
  monLe : pcrTraceMonomialSpace cfg₁ steps ≤ B
  degLe : pcrTraceMaxDegree cfg₁ steps ≤ D

private theorem pcrCompose {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    {c₁ c₂ c₃ : List (SparsePoly F (2 * n))} {B D L₁ L₂ : Nat}
    {s₁ s₂ : List (PCRSpaceStep F n)}
    (h1 : PCRRunProp cnf c₁ c₂ B D L₁ s₁) (h2 : PCRRunProp cnf c₂ c₃ B D L₂ s₂) :
    PCRRunProp cnf c₁ c₃ B D (L₁ + L₂) (s₁ ++ s₂) :=
  { valid := (pcrSpaceValid_append cnf c₁ s₁ s₂).mpr ⟨h1.valid, h1.run ▸ h2.valid⟩
    run := by rw [pcrSpaceRun_append, h1.run, h2.run]
    lenLe := by rw [List.length_append]; exact Nat.add_le_add h1.lenLe h2.lenLe
    monLe := pcrTraceMonomialSpace_append_le c₁ s₁ s₂ h1.monLe (h1.run ▸ h2.monLe)
    degLe := pcrTraceMaxDegree_append_le c₁ s₁ s₂ h1.degLe (h1.run ▸ h2.degLe) }

private theorem pcrRunProp_mono {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    {c₁ c₂ : List (SparsePoly F (2 * n))} {B B' D D' L L' : Nat}
    {s : List (PCRSpaceStep F n)} (h : PCRRunProp cnf c₁ c₂ B D L s)
    (hB : B ≤ B') (hD : D ≤ D') (hL : L ≤ L') :
    PCRRunProp cnf c₁ c₂ B' D' L' s :=
  { valid := h.valid, run := h.run, lenLe := le_trans h.lenLe hL,
    monLe := le_trans h.monLe hB, degLe := le_trans h.degLe hD }

private noncomputable def pcrStepAxiom {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (c : Clause n) (hc : c ∈ cnf)
    (D : Nat) (hcD : c.length ≤ D) (hdegBase : cfgPCRMaxDegree base ≤ D) :
    { steps : List (PCRSpaceStep F n) //
      PCRRunProp cnf base (base ++ [pcrClausePoly F c])
        (cfgPCRMonomialSpace base + 1) D 1 steps } := by
  let p := pcrClausePoly F c; let s : PCRSpaceStep F n := .axiomClause c p
  have hpDeg : pcrPolyDegree p ≤ D := pcrPolyDegree_le_of_all_len p D fun tm htm => by
    simp only [p, pcrClausePoly, List.mem_singleton] at htm; subst htm; simp only [List.length_map]; exact hcD
  refine ⟨[s],
    { valid := ⟨⟨hc, rfl⟩, trivial⟩, run := rfl, lenLe := le_refl 1
      monLe := by
        apply pcrTraceMonomialSpace_le; intro m hm
        simp only [pcrSpaceTrace, s, PCRSpaceStep.next, List.mem_cons, List.not_mem_nil, or_false] at hm
        have hc1 := cfgPCRMonomialSpace_append_singleton_le base p (card_pcrPolyMonomials_pcrClausePoly_le_one _)
        rcases hm with rfl | rfl <;> omega
      degLe := pcrTraceMaxDegree_le_of_step_poly base [s] D hdegBase fun st hst => by
        simp only [List.mem_singleton] at hst; subst hst; exact hpDeg }⟩

private theorem nodup_range_two (k a b : Nat) (ha : k ≤ a) (hb : k ≤ b) (hab : a ≠ b) :
    (List.range k ++ [a, b]).Nodup := by
  rw [List.nodup_append]; refine ⟨List.nodup_range, by simp [hab], fun x hx y hy heq => ?_⟩
  rw [List.mem_range] at hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl <;> omega

private noncomputable def pcrEraseKeepRun {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (cfg out : List (SparsePoly F (2 * n))) (keep : List Nat)
    (hnd : keep.Nodup) (hlt : ∀ i ∈ keep, i < cfg.length)
    (hmap : keep.map (fun i => cfg.getD i []) = out)
    (B D : Nat) (hB : cfgPCRMonomialSpace cfg ≤ B) (hD : cfgPCRMaxDegree cfg ≤ D) :
    { steps : List (PCRSpaceStep F n) // PCRRunProp cnf cfg out B D 1 steps } := by
  let s : PCRSpaceStep F n := .erase keep
  refine ⟨[s],
    { valid := ⟨⟨hnd, hlt⟩, trivial⟩, run := hmap, lenLe := le_refl 1
      monLe := by
        apply pcrTraceMonomialSpace_le; intro m hm
        have htr : pcrSpaceTrace cfg [s] = [cfg, out] := by
          dsimp only [pcrSpaceTrace]; rw [show s.next cfg = out from hmap]
        rw [htr] at hm
        have her := cfgPCRMonomialSpace_erase_le cfg keep hnd hlt
        rw [show keep.map (fun i => cfg.getD i []) = out from hmap] at her
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl | rfl <;> omega
      degLe := by
        apply pcrTraceMaxDegree_le_of_step_poly cfg [s] D hD
        intro st hst; simp only [List.mem_singleton] at hst; subst hst; trivial }⟩

private theorem peb_mem_true {G : PebDAG} {v : Fin G.numVerts} (hp : G.parents v = none)
    {c : Clause (2 * G.numVerts)} (hc : c ∈ pebXorTrueClauses G v) : c ∈ pebXorCNF G := by
  simp only [pebXorCNF, List.mem_append, List.mem_flatMap]
  left; exact ⟨v, List.mem_finRange v, by simpa [pebXorVertexClauses, hp] using hc⟩

private theorem peb_mem_internal {G : PebDAG} {u w v : Fin G.numVerts}
    (hp : G.parents v = some (u, w)) {c : Clause (2 * G.numVerts)}
    (hc : c ∈ pebXorInternalClauses G u w v) : c ∈ pebXorCNF G := by
  simp only [pebXorCNF, List.mem_append, List.mem_flatMap]
  left; exact ⟨v, List.mem_finRange v, by simpa [pebXorVertexClauses, hp] using hc⟩

private theorem peb_mem_false {G : PebDAG} {c : Clause (2 * G.numVerts)}
    (hc : c ∈ pebXorFalseClauses G G.sink) : c ∈ pebXorCNF G := by
  simp only [pebXorCNF, List.mem_append]; exact Or.inr hc

private theorem peb_prop_mem_internal (G : PebDAG) (u w v : Fin G.numVerts)
    (au aw av : Bool) : pebXorPropClause G u w v au aw av ∈ pebXorInternalClauses G u w v := by
  dsimp only [pebXorInternalClauses]
  rw [List.mem_map]
  refine ⟨(au, aw, av), ?_, rfl⟩
  cases au <;> cases aw <;> cases av <;> simp

private theorem nodup_xor_pair {G : PebDAG} (a : Fin G.numVerts) (sa sb : Bool) :
    ([⟨xorVarX a, sa⟩, ⟨xorVarY a, sb⟩] : Clause (2 * G.numVerts)).Nodup := by
  simp [List.nodup_cons, Lit.mk.injEq]

private theorem nodup_xor_three {G : PebDAG} {w v : Fin G.numVerts} (hwv : w ≠ v)
    (sw sx sy : Bool) :
    ([⟨xorVarY w, sw⟩, ⟨xorVarX v, sx⟩, ⟨xorVarY v, sy⟩] :
      Clause (2 * G.numVerts)).Nodup := by
  simp [List.nodup_cons, Lit.mk.injEq, hwv, hwv.symm]

private theorem nodup_xor_four {G : PebDAG} {w v : Fin G.numVerts} (hwv : w ≠ v)
    (s1 s2 sx sy : Bool) :
    ([⟨xorVarX w, s1⟩, ⟨xorVarY w, s2⟩, ⟨xorVarX v, sx⟩, ⟨xorVarY v, sy⟩] :
      Clause (2 * G.numVerts)).Nodup := by
  simp [List.nodup_cons, Lit.mk.injEq, hwv, hwv.symm]

private theorem nodup_xor_five {G : PebDAG} {u w v : Fin G.numVerts}
    (huw : u ≠ w) (huv : u ≠ v) (hwv : w ≠ v) (su s1 s2 sx sy : Bool) :
    ([⟨xorVarY u, su⟩, ⟨xorVarX w, s1⟩, ⟨xorVarY w, s2⟩,
      ⟨xorVarX v, sx⟩, ⟨xorVarY v, sy⟩] : Clause (2 * G.numVerts)).Nodup := by
  simp [List.nodup_cons, Lit.mk.injEq, huw, huv, hwv, huw.symm, huv.symm, hwv.symm]

private theorem nodup_xor_prop {G : PebDAG} {u w v : Fin G.numVerts}
    (huw : u ≠ w) (huv : u ≠ v) (hwv : w ≠ v) (au aw av : Bool) :
    (pebXorPropClause G u w v au aw av).Nodup := by
  dsimp only [pebXorPropClause]
  simp [List.nodup_cons, Lit.mk.injEq, huw, huv, hwv, huw.symm, huv.symm, hwv.symm]

private noncomputable def pcrEraseTail1 {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base scratch : List (SparsePoly F (2 * n))) (x : SparsePoly F (2 * n))
    (B D : Nat) (hB : cfgPCRMonomialSpace (base ++ scratch ++ [x]) ≤ B)
    (hD : cfgPCRMaxDegree (base ++ scratch ++ [x]) ≤ D) :
    { steps : List (PCRSpaceStep F n) //
      PCRRunProp cnf (base ++ scratch ++ [x]) (base ++ [x]) B D 1 steps } := by
  let idx := base.length + scratch.length
  let keep := List.range base.length ++ [idx]
  have hkeepNd : keep.Nodup := nodup_range_snoc base.length idx (by omega)
  have hkeepLt : ∀ i ∈ keep, i < (base ++ scratch ++ [x]).length := fun i hi => by
    simp only [keep, List.length_append, List.length_cons, List.length_nil] at hi ⊢
    rcases List.mem_append.mp hi with h1 | h2
    · have := List.mem_range.mp h1; omega
    · simp only [List.mem_singleton] at h2; omega
  have hidx : (base ++ scratch ++ [x]).getD idx [] = x := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [idx])]
    simp only [Option.getD_some, idx]
    rw [List.getElem_append_right (by simp)]
    simp
  exact pcrEraseKeepRun cnf (base ++ scratch ++ [x]) (base ++ [x]) keep hkeepNd hkeepLt
    (map_range_snoc_getD base scratch x [] idx hidx) B D hB hD

private noncomputable def pcrEraseMid2 {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (a scr b : SparsePoly F (2 * n))
    (B D : Nat) (hB : cfgPCRMonomialSpace (base ++ [a, scr, b]) ≤ B)
    (hD : cfgPCRMaxDegree (base ++ [a, scr, b]) ≤ D) :
    { steps : List (PCRSpaceStep F n) //
      PCRRunProp cnf (base ++ [a, scr, b]) (base ++ [a, b]) B D 1 steps } := by
  let keep := List.range base.length ++ [base.length, base.length + 2]
  have hkeepNd : keep.Nodup :=
    nodup_range_two base.length base.length (base.length + 2) (by omega) (by omega) (by omega)
  have hkeepLt : ∀ i ∈ keep, i < (base ++ [a, scr, b]).length := fun i hi => by
    simp only [keep, List.length_append, List.length_cons, List.length_nil] at hi ⊢
    rcases List.mem_append.mp hi with h1 | h2
    · have := List.mem_range.mp h1; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
      rcases h2 with rfl | rfl <;> omega
  have hmap : keep.map (fun i => (base ++ [a, scr, b]).getD i []) = base ++ [a, b] := by
    have ha : (base ++ [a, scr, b]).getD base.length [] = a := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
      simp only [Option.getD_some]; rw [List.getElem_append_right (by omega)]; simp
    have hb : (base ++ [a, scr, b]).getD (base.length + 2) [] = b := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp)]
      simp only [Option.getD_some]; rw [List.getElem_append_right (by omega)]; simp
    dsimp only [keep]
    rw [List.map_append, List.map_cons, List.map_singleton, ha, hb]
    congr 1
    have h1 := map_range_getD_eq (base ++ [a, scr, b]) [] base.length (by simp)
    simpa [List.append_assoc, List.take_left' rfl] using h1
  exact pcrEraseKeepRun cnf (base ++ [a, scr, b]) (base ++ [a, b]) keep hkeepNd hkeepLt hmap B D hB hD

private theorem cfgPCRMaxDegree_append_clausePoly_le {F : Type} [CommRing F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (c : Clause n) {D : Nat}
    (hcfg : cfgPCRMaxDegree cfg ≤ D) (hc : c.length ≤ D) :
    cfgPCRMaxDegree (cfg ++ [pcrClausePoly F c]) ≤ D := by
  dsimp only [cfgPCRMaxDegree]
  rw [List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
  have hd : pcrPolyDegree (pcrClausePoly F c) ≤ D :=
    pcrPolyDegree_le_of_all_len _ D fun tm htm => by
      simp only [pcrClausePoly, List.mem_singleton] at htm
      subst htm; simp only [List.length_map]; exact hc
  exact max_le hcfg hd

private theorem cfgPCRMonomialSpace_append_clausePoly_le {F : Type} [Field F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n))) (c : Clause n) :
    cfgPCRMonomialSpace (cfg ++ [pcrClausePoly F c]) ≤ cfgPCRMonomialSpace cfg + 1 :=
  cfgPCRMonomialSpace_append_singleton_le cfg _ (card_pcrPolyMonomials_pcrClausePoly_le_one _)

private noncomputable def pcrExactResProp {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (base : List (SparsePoly F (2 * n))) (v : Fin n) (iL iR D B : Nat) (cL cR c : Clause n)
    (hiL : iL < base.length) (hiR : iR < base.length)
    (hLeq : base[iL]'hiL = pcrClausePoly F cL) (hReq : base[iR]'hiR = pcrClausePoly F cR)
    (hcLNd : cL.Nodup) (hcRNd : cR.Nodup) (hcNd : c.Nodup)
    (hvL : ⟨v, true⟩ ∈ cL) (hvR : ⟨v, false⟩ ∈ cR)
    (hnotL : ⟨v, true⟩ ∉ c) (hnotR : ⟨v, false⟩ ∉ c)
    (hsubL : ∀ l ∈ cL, l = ⟨v, true⟩ ∨ l ∈ c) (hsubR : ∀ l ∈ cR, l = ⟨v, false⟩ ∨ l ∈ c)
    (hcD : c.length + 1 ≤ D) (hB : cfgPCRMonomialSpace base + 6 ≤ B) (hDB : cfgPCRMaxDegree base ≤ D) :
    { steps : List (PCRSpaceStep F n) //
      PCRRunProp cnf base (base ++ [pcrClausePoly F c]) B D (6 * c.length + 7) steps } :=
  let r := pcrSimExactResolve cnf base v iL iR D cL cR c hiL hiR hLeq hReq hcLNd hcRNd hcNd
    hvL hvR hnotL hnotR hsubL hsubR hcD
  ⟨r.1,
    { valid := r.2.1, run := r.2.2.1, lenLe := r.2.2.2.1,
      monLe := le_trans r.2.2.2.2.1 hB, degLe := le_trans r.2.2.2.2.2 (max_le hDB (le_refl D)) }⟩

private noncomputable def pcrDeriveHalfU {F : Type} [Field F]
    (G : PebDAG) (u w v : Fin G.numVerts) (hp : G.parents v = some (u, w)) (aw av : Bool)
    (base : List (SparsePoly F (2 * (2 * G.numVerts)))) (iPu iNu : Nat)
    (hiPu : iPu < base.length) (hiNu : iNu < base.length)
    (hPu : base[iPu]'hiPu = pcrClausePoly F [⟨xorVarX u, true⟩, ⟨xorVarY u, true⟩])
    (hNu : base[iNu]'hiNu = pcrClausePoly F [⟨xorVarX u, false⟩, ⟨xorVarY u, false⟩])
    (hdegBase : cfgPCRMaxDegree base ≤ 6) :
    let outC : Clause (2 * G.numVerts) :=
      [⟨xorVarX w, aw⟩, ⟨xorVarY w, !aw⟩, ⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩]
    { steps : List (PCRSpaceStep F (2 * G.numVerts)) //
      PCRRunProp (pebXorCNF G) base (base ++ [pcrClausePoly F outC])
        (cfgPCRMonomialSpace base + 8) 6 112 steps } := by
  intro outC
  have huw : u ≠ w := G.distinct_parents v u w hp
  have huv : u ≠ v := fun h => by have := (G.acyclic v u w hp).1; subst h; omega
  have hwv : w ≠ v := fun h => by have := (G.acyclic v u w hp).2; subst h; omega
  let P0 := pebXorPropClause G u w v false aw av
  let P1 := pebXorPropClause G u w v true aw av
  let U0 : Clause (2 * G.numVerts) := ⟨xorVarY u, true⟩ :: outC
  let U1 : Clause (2 * G.numVerts) := ⟨xorVarY u, false⟩ :: outC
  let p0 := pcrClausePoly F P0; let p1 := pcrClausePoly F P1
  let pU0 := pcrClausePoly F U0; let pU1 := pcrClausePoly F U1; let pOut := pcrClausePoly F outC
  have hP0_cnf : P0 ∈ pebXorCNF G := peb_mem_internal hp (peb_prop_mem_internal G u w v false aw av)
  have hP1_cnf : P1 ∈ pebXorCNF G := peb_mem_internal hp (peb_prop_mem_internal G u w v true aw av)
  let d0 := pcrStepAxiom (pebXorCNF G) base P0 hP0_cnf 6 (by simp [P0, pebXorPropClause]) hdegBase
  let cfg1 := base ++ [p0]
  have hcfg1Sp : cfgPCRMonomialSpace cfg1 ≤ cfgPCRMonomialSpace base + 1 :=
    cfgPCRMonomialSpace_append_clausePoly_le base P0
  have hcfg1Deg : cfgPCRMaxDegree cfg1 ≤ 6 :=
    cfgPCRMaxDegree_append_clausePoly_le base P0 hdegBase (by simp [P0, pebXorPropClause])
  let r0 := pcrExactResProp (pebXorCNF G) cfg1 (xorVarX u) iPu base.length 6
    (cfgPCRMonomialSpace base + 8) [⟨xorVarX u, true⟩, ⟨xorVarY u, true⟩] P0 U0
    (by simp [cfg1]; omega) (by simp [cfg1])
    (by dsimp only [cfg1]; rw [List.getElem_append_left hiPu, hPu]) (by simp [cfg1, p0])
    (nodup_xor_pair u true true) (nodup_xor_prop huw huv hwv false aw av)
    (nodup_xor_five huw huv hwv true aw (!aw) av av) (by simp) (by simp [P0, pebXorPropClause])
    (fun h => by simp only [U0, outC, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, huw, huv, huw.symm, huv.symm,
      false_and, and_false, false_or, or_false] at h)
    (fun h => by simp only [U0, outC, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, huw, huv, huw.symm, huv.symm,
      false_and, and_false, false_or, or_false] at h)
    (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> simp [U0])
    (fun l hl => by
      simp only [P0, pebXorPropClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (by simp [U0, outC]))
    (by simp [U0, outC]) (by omega) hcfg1Deg
  have hcfg1U0Sp : cfgPCRMonomialSpace (base ++ [p0] ++ [pU0]) ≤ cfgPCRMonomialSpace base + 8 := by
    have := cfgPCRMonomialSpace_append_clausePoly_le cfg1 U0
    rw [show base ++ [p0] ++ [pU0] = cfg1 ++ [pU0] from rfl]
    dsimp only [pU0]; omega
  let e0 := pcrEraseTail1 (pebXorCNF G) base [p0] pU0 (cfgPCRMonomialSpace base + 8) 6 hcfg1U0Sp
    (cfgPCRMaxDegree_append_clausePoly_le cfg1 U0 hcfg1Deg (by simp [U0, outC]))
  let baseU0 := base ++ [pU0]
  have hU0Sp : cfgPCRMonomialSpace baseU0 ≤ cfgPCRMonomialSpace base + 1 :=
    cfgPCRMonomialSpace_append_clausePoly_le base U0
  have hU0Deg : cfgPCRMaxDegree baseU0 ≤ 6 :=
    cfgPCRMaxDegree_append_clausePoly_le base U0 hdegBase (by simp [U0, outC])
  let d1 := pcrStepAxiom (pebXorCNF G) baseU0 P1 hP1_cnf 6 (by simp [P1, pebXorPropClause]) hU0Deg
  let cfg2 := baseU0 ++ [p1]
  have hcfg2Sp : cfgPCRMonomialSpace cfg2 ≤ cfgPCRMonomialSpace base + 2 :=
    le_trans (cfgPCRMonomialSpace_append_clausePoly_le baseU0 P1) (by omega)
  have hcfg2Deg : cfgPCRMaxDegree cfg2 ≤ 6 :=
    cfgPCRMaxDegree_append_clausePoly_le baseU0 P1 hU0Deg (by simp [P1, pebXorPropClause])
  let r1 := pcrExactResProp (pebXorCNF G) cfg2 (xorVarX u) (base.length + 1) iNu 6
    (cfgPCRMonomialSpace base + 8) P1 [⟨xorVarX u, false⟩, ⟨xorVarY u, false⟩] U1
    (by simp [cfg2, baseU0]) (by simp [cfg2, baseU0]; omega) (by simp [cfg2, baseU0, p1])
    (by dsimp only [cfg2, baseU0]; rw [List.getElem_append_left (by simp; omega), List.getElem_append_left hiNu, hNu])
    (nodup_xor_prop huw huv hwv true aw av) (nodup_xor_pair u false false)
    (nodup_xor_five huw huv hwv false aw (!aw) av av) (by simp [P1, pebXorPropClause]) (by simp)
    (fun h => by simp only [U1, outC, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, huw, huv, huw.symm, huv.symm,
      false_and, and_false, false_or, or_false] at h)
    (fun h => by simp only [U1, outC, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, huw, huv, huw.symm, huv.symm,
      false_and, and_false, false_or, or_false] at h)
    (fun l hl => by
      simp only [P1, pebXorPropClause, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact Or.inl rfl | exact Or.inr (by simp [U1, outC]))
    (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> simp [U1])
    (by simp [U1, outC]) (by omega) hcfg2Deg
  have h23Sp : cfgPCRMonomialSpace (base ++ [pU0, p1, pU1]) ≤ cfgPCRMonomialSpace base + 8 := by
    have := cfgPCRMonomialSpace_append_clausePoly_le cfg2 U1
    rw [show base ++ [pU0, p1, pU1] = cfg2 ++ [pU1] by simp [cfg2, baseU0, List.append_assoc]]
    dsimp only [pU1] at this ⊢; omega
  have h23Deg : cfgPCRMaxDegree (base ++ [pU0, p1, pU1]) ≤ 6 := by
    rw [show base ++ [pU0, p1, pU1] = cfg2 ++ [pU1] by simp [cfg2, baseU0, List.append_assoc]]
    exact cfgPCRMaxDegree_append_clausePoly_le cfg2 U1 hcfg2Deg (by simp [U1, outC])
  let e1 := pcrEraseMid2 (pebXorCNF G) base pU0 p1 pU1 (cfgPCRMonomialSpace base + 8) 6 h23Sp h23Deg
  let baseU01 := base ++ [pU0, pU1]
  have hU01Sp : cfgPCRMonomialSpace baseU01 ≤ cfgPCRMonomialSpace base + 2 := by
    have := cfgPCRMonomialSpace_append_clausePoly_le baseU0 U1
    rw [show baseU01 = baseU0 ++ [pU1] by simp [baseU01, baseU0, List.append_assoc]]
    dsimp only [pU1] at this ⊢; omega
  have hU01Deg : cfgPCRMaxDegree baseU01 ≤ 6 := by
    rw [show baseU01 = baseU0 ++ [pU1] by simp [baseU01, baseU0, List.append_assoc]]
    exact cfgPCRMaxDegree_append_clausePoly_le baseU0 U1 hU0Deg (by simp [U1, outC])
  let r2 := pcrExactResProp (pebXorCNF G) baseU01 (xorVarY u) base.length (base.length + 1) 6
    (cfgPCRMonomialSpace base + 8) U0 U1 outC (by simp [baseU01]) (by simp [baseU01])
    (by dsimp only [baseU01]; rw [List.getElem_append_right (by omega)]; simp [pU0])
    (by dsimp only [baseU01]; rw [List.getElem_append_right (by omega)]; simp [pU1])
    (nodup_xor_five huw huv hwv true aw (!aw) av av) (nodup_xor_five huw huv hwv false aw (!aw) av av)
    (nodup_xor_four hwv aw (!aw) av av) (by simp [U0]) (by simp [U1])
    (fun h => by simp only [outC, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, huw, huv, huw.symm, huv.symm,
      false_and, and_false, false_or, or_false] at h)
    (fun h => by simp only [outC, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, huw, huv, huw.symm, huv.symm,
      false_and, and_false, false_or, or_false] at h)
    (fun _ hl => by simp only [U0, outC, List.mem_cons] at hl ⊢; tauto)
    (fun _ hl => by simp only [U1, outC, List.mem_cons] at hl ⊢; tauto)
    (by simp [outC]) (by omega) hU01Deg
  have hOutScrSp : cfgPCRMonomialSpace (base ++ [pU0, pU1] ++ [pOut]) ≤ cfgPCRMonomialSpace base + 8 := by
    have := cfgPCRMonomialSpace_append_clausePoly_le baseU01 outC
    rw [show base ++ [pU0, pU1] ++ [pOut] = baseU01 ++ [pOut] from rfl]
    dsimp only [pOut]; omega
  let e2 := pcrEraseTail1 (pebXorCNF G) base [pU0, pU1] pOut (cfgPCRMonomialSpace base + 8) 6
    hOutScrSp (cfgPCRMaxDegree_append_clausePoly_le baseU01 outC hU01Deg (by simp [outC]))
  have hr0P : PCRRunProp (pebXorCNF G) cfg1 (base ++ [p0] ++ [pU0]) (cfgPCRMonomialSpace base + 8) 6 37 r0.1 :=
    pcrRunProp_mono r0.2 (le_refl _) (le_refl 6) (by dsimp [U0, outC]; omega)
  have hr1P : PCRRunProp (pebXorCNF G) cfg2 (base ++ [pU0, p1, pU1]) (cfgPCRMonomialSpace base + 8) 6 37 r1.1 :=
    { valid := r1.2.valid, run := by simpa [cfg2, baseU0, List.append_assoc] using r1.2.run,
      lenLe := le_trans r1.2.lenLe (by simp [U1, outC]), monLe := r1.2.monLe, degLe := r1.2.degLe }
  have hr2P :
      PCRRunProp (pebXorCNF G) baseU01 (base ++ [pU0, pU1] ++ [pOut]) (cfgPCRMonomialSpace base + 8) 6 31 r2.1 :=
    pcrRunProp_mono r2.2 (le_refl _) (le_refl 6) (by dsimp [outC]; omega)
  have hall := pcrCompose (pcrCompose (pcrCompose
      (pcrRunProp_mono d0.2 (by omega) (le_refl 6) (le_refl 1)) hr0P) e0.2)
    (pcrCompose (pcrCompose (pcrRunProp_mono d1.2 (by omega) (le_refl 6) (le_refl 1)) hr1P)
      (pcrCompose e1.2 (pcrCompose hr2P e2.2)))
  exact ⟨_, pcrRunProp_mono hall (le_refl _) (le_refl 6) (by omega)⟩

private noncomputable def xorPairP (F : Type) [Field F] (G : PebDAG) (v : Fin G.numVerts) :
    SparsePoly F (2 * (2 * G.numVerts)) :=
  pcrClausePoly F [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]

private noncomputable def xorPairN (F : Type) [Field F] (G : PebDAG) (v : Fin G.numVerts) :
    SparsePoly F (2 * (2 * G.numVerts)) :=
  pcrClausePoly F [⟨xorVarX v, false⟩, ⟨xorVarY v, false⟩]

private theorem xorPairP_card {F : Type} [Field F] (G : PebDAG) (v : Fin G.numVerts) :
    (pcrPolyMonomials (xorPairP F G v)).card ≤ 1 :=
  card_pcrPolyMonomials_pcrClausePoly_le_one _

private theorem xorPairN_card {F : Type} [Field F] (G : PebDAG) (v : Fin G.numVerts) :
    (pcrPolyMonomials (xorPairN F G v)).card ≤ 1 :=
  card_pcrPolyMonomials_pcrClausePoly_le_one _

private theorem xorPairP_deg {F : Type} [Field F] (G : PebDAG) (v : Fin G.numVerts) :
    pcrPolyDegree (xorPairP F G v) ≤ 6 :=
  pcrPolyDegree_le_of_all_len _ 6 fun tm htm => by
    simp only [xorPairP, pcrClausePoly, List.mem_singleton] at htm
    subst htm; simp

private theorem xorPairN_deg {F : Type} [Field F] (G : PebDAG) (v : Fin G.numVerts) :
    pcrPolyDegree (xorPairN F G v) ≤ 6 :=
  pcrPolyDegree_le_of_all_len _ 6 fun tm htm => by
    simp only [xorPairN, pcrClausePoly, List.mem_singleton] at htm
    subst htm; simp

private structure PCRSpProp {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (cfg₁ cfg₂ : List (SparsePoly F (2 * n))) (B D : Nat)
    (steps : List (PCRSpaceStep F n)) : Prop where
  valid : pcrSpaceValid cnf cfg₁ steps
  run : pcrSpaceRun cfg₁ steps = cfg₂
  monLe : pcrTraceMonomialSpace cfg₁ steps ≤ B
  degLe : pcrTraceMaxDegree cfg₁ steps ≤ D

private theorem pcrSpCompose {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    {c₁ c₂ c₃ : List (SparsePoly F (2 * n))} {B D : Nat} {s₁ s₂ : List (PCRSpaceStep F n)}
    (h1 : PCRSpProp cnf c₁ c₂ B D s₁) (h2 : PCRSpProp cnf c₂ c₃ B D s₂) :
    PCRSpProp cnf c₁ c₃ B D (s₁ ++ s₂) :=
  { valid := (pcrSpaceValid_append cnf c₁ s₁ s₂).mpr ⟨h1.valid, h1.run ▸ h2.valid⟩
    run := by rw [pcrSpaceRun_append, h1.run, h2.run]
    monLe := pcrTraceMonomialSpace_append_le c₁ s₁ s₂ h1.monLe (h1.run ▸ h2.monLe)
    degLe := pcrTraceMaxDegree_append_le c₁ s₁ s₂ h1.degLe (h1.run ▸ h2.degLe) }

private theorem PCRRunProp.toSp {F : Type} [Field F] {n : Nat} {cnf : CNF n}
    {c₁ c₂ : List (SparsePoly F (2 * n))} {B D L : Nat} {s : List (PCRSpaceStep F n)}
    (h : PCRRunProp cnf c₁ c₂ B D L s) : PCRSpProp cnf c₁ c₂ B D s :=
  ⟨h.valid, h.run, h.monLe, h.degLe⟩

private noncomputable def pcrEraseKeep {F : Type} [Field F] {n : Nat} (cnf : CNF n)
    (cfg : List (SparsePoly F (2 * n))) (keep : List Nat)
    (hnd : keep.Nodup) (hlt : ∀ i ∈ keep, i < cfg.length)
    (B D : Nat) (hB : cfgPCRMonomialSpace cfg ≤ B) (hD : cfgPCRMaxDegree cfg ≤ D) :
    { steps : List (PCRSpaceStep F n) //
      PCRSpProp cnf cfg (keep.map fun i => cfg.getD i []) B D steps } :=
  let e := pcrEraseKeepRun cnf cfg (keep.map fun i => cfg.getD i []) keep hnd hlt rfl B D hB hD
  ⟨e.1, e.2.toSp⟩

private theorem nodup_range_list (n : Nat) (xs : List Nat) (hnd : xs.Nodup)
    (hge : ∀ x ∈ xs, n ≤ x) : (List.range n ++ xs).Nodup :=
  List.nodup_append.mpr ⟨List.nodup_range, hnd, fun _ ha _ hb heq => by
    have := List.mem_range.mp ha; have := hge _ hb; omega⟩

private theorem getD_append_right {α : Type*} (base rest : List α) (j : Nat) (d : α) :
    (base ++ rest).getD (base.length + j) d = rest.getD j d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _)]

private theorem map_range_list_getD {α : Type*} (base rest : List α) (d : α)
    (idxs : List Nat) (out : List α)
    (hidxs : idxs.map (fun i => (base ++ rest).getD i d) = out) :
    (List.range base.length ++ idxs).map (fun i => (base ++ rest).getD i d) = base ++ out := by
  rw [List.map_append, hidxs]; congr 1
  simpa [List.take_left' rfl] using map_range_getD_eq (base ++ rest) d base.length (by simp)

private noncomputable def pcrDeriveOneTarget {F : Type} [Field F]
    (G : PebDAG) (u w v : Fin G.numVerts) (hp : G.parents v = some (u, w)) (av : Bool)
    (base : List (SparsePoly F (2 * (2 * G.numVerts)))) (iPu iNu iPw iNw : Nat)
    (hiPu : iPu < base.length) (hiNu : iNu < base.length)
    (hiPw : iPw < base.length) (hiNw : iNw < base.length)
    (hPu : base[iPu]'hiPu = xorPairP F G u) (hNu : base[iNu]'hiNu = xorPairN F G u)
    (hPw : base[iPw]'hiPw = xorPairP F G w) (hNw : base[iNw]'hiNw = xorPairN F G w)
    (hdegBase : cfgPCRMaxDegree base ≤ 6) :
    { steps : List (PCRSpaceStep F (2 * G.numVerts)) //
      PCRRunProp (pebXorCNF G) base
        (base ++ [pcrClausePoly F [⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩]])
        (cfgPCRMonomialSpace base + 10) 6 294 steps } := by
  have hwv : w ≠ v := fun h => by have := (G.acyclic v u w hp).2; subst h; omega
  let W0 : Clause (2 * G.numVerts) := [⟨xorVarX w, true⟩, ⟨xorVarY w, false⟩, ⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩]
  let W1 : Clause (2 * G.numVerts) := [⟨xorVarX w, false⟩, ⟨xorVarY w, true⟩, ⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩]
  let M0 : Clause (2 * G.numVerts) := [⟨xorVarY w, false⟩, ⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩]
  let M1 : Clause (2 * G.numVerts) := [⟨xorVarY w, true⟩, ⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩]
  let outV : Clause (2 * G.numVerts) := [⟨xorVarX v, av⟩, ⟨xorVarY v, av⟩]
  let pW0 := pcrClausePoly F W0; let pW1 := pcrClausePoly F W1
  let pM0 := pcrClausePoly F M0; let pM1 := pcrClausePoly F M1; let pOutV := pcrClausePoly F outV
  let hu := pcrDeriveHalfU G u w v hp true av base iPu iNu hiPu hiNu
    (by rw [hPu]; rfl) (by rw [hNu]; rfl) hdegBase
  let base1 := base ++ [pW0]
  have hb1Sp : cfgPCRMonomialSpace base1 ≤ cfgPCRMonomialSpace base + 1 :=
    cfgPCRMonomialSpace_append_clausePoly_le base W0
  have hb1Deg : cfgPCRMaxDegree base1 ≤ 6 :=
    cfgPCRMaxDegree_append_clausePoly_le base W0 hdegBase (by simp [W0])
  let hd := pcrDeriveHalfU G u w v hp false av base1 iPu iNu (by simp [base1]; omega)
    (by simp [base1]; omega) (by dsimp only [base1]; rw [List.getElem_append_left hiPu, hPu]; rfl)
    (by dsimp only [base1]; rw [List.getElem_append_left hiNu, hNu]; rfl) hb1Deg
  let base2 := base ++ [pW0, pW1]
  have hb2Sp : cfgPCRMonomialSpace base2 ≤ cfgPCRMonomialSpace base + 2 := by
    have := cfgPCRMonomialSpace_append_clausePoly_le base1 W1
    dsimp only [base2, pW1] at this ⊢
    rw [show base ++ [pW0, pcrClausePoly F W1] = base1 ++ [pcrClausePoly F W1] by
      simp [base1, pW0, List.append_assoc]]
    omega
  have hb2Deg : cfgPCRMaxDegree base2 ≤ 6 := by
    rw [show base2 = base1 ++ [pW1] by simp [base2, base1, List.append_assoc]]
    exact cfgPCRMaxDegree_append_clausePoly_le base1 W1 hb1Deg (by simp [W1])
  let r0 := pcrExactResProp (pebXorCNF G) base2 (xorVarX w) base.length iNw 6
    (cfgPCRMonomialSpace base + 10) W0 [⟨xorVarX w, false⟩, ⟨xorVarY w, false⟩] M0
    (by simp [base2]) (by simp [base2]; omega)
    (by dsimp only [base2]; rw [List.getElem_append_right (by omega)]; simp [pW0])
    (by dsimp only [base2]; rw [List.getElem_append_left hiNw, hNw]; rfl)
    (nodup_xor_four hwv true false av av) (nodup_xor_pair w false false)
    (nodup_xor_three hwv false av av) (by simp [W0]) (by simp)
    (fun h => by simp only [M0, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, hwv, hwv.symm, false_and,
      and_false, false_or, or_false] at h)
    (fun h => by simp only [M0, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, hwv, hwv.symm, false_and,
      and_false, false_or, or_false] at h)
    (fun l hl => by
      simp only [W0, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;>
        [exact Or.inl rfl; exact Or.inr (by simp [M0]); exact Or.inr (by simp [M0]); exact Or.inr (by simp [M0])])
    (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> simp [M0])
    (by simp [M0]) (by omega) hb2Deg
  let base3 := base2 ++ [pM0]
  have hb3Sp : cfgPCRMonomialSpace base3 ≤ cfgPCRMonomialSpace base + 3 :=
    le_trans (cfgPCRMonomialSpace_append_clausePoly_le base2 M0) (by omega)
  have hb3Deg : cfgPCRMaxDegree base3 ≤ 6 :=
    cfgPCRMaxDegree_append_clausePoly_le base2 M0 hb2Deg (by simp [M0])
  let r1 := pcrExactResProp (pebXorCNF G) base3 (xorVarX w) iPw (base.length + 1) 6
    (cfgPCRMonomialSpace base + 10) [⟨xorVarX w, true⟩, ⟨xorVarY w, true⟩] W1 M1
    (by simp [base3, base2]; omega) (by simp [base3, base2])
    (by dsimp only [base3, base2]; rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left hiPw, hPw]; rfl)
    (by dsimp only [base3, base2]; rw [List.getElem_append_left (by simp),
      List.getElem_append_right (by omega)]; simp [pW1])
    (nodup_xor_pair w true true) (nodup_xor_four hwv false true av av)
    (nodup_xor_three hwv true av av) (by simp) (by simp [W1])
    (fun h => by simp only [M1, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, hwv, hwv.symm, false_and,
      and_false, false_or, or_false] at h)
    (fun h => by simp only [M1, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, hwv, hwv.symm, false_and,
      and_false, false_or, or_false] at h)
    (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> simp [M1])
    (fun l hl => by
      simp only [W1, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;>
        [exact Or.inl rfl; exact Or.inr (by simp [M1]); exact Or.inr (by simp [M1]); exact Or.inr (by simp [M1])])
    (by simp [M1]) (by omega) hb3Deg
  let base4 := base3 ++ [pM1]
  have hb4Sp : cfgPCRMonomialSpace base4 ≤ cfgPCRMonomialSpace base + 4 :=
    le_trans (cfgPCRMonomialSpace_append_clausePoly_le base3 M1) (by omega)
  have hb4Deg : cfgPCRMaxDegree base4 ≤ 6 :=
    cfgPCRMaxDegree_append_clausePoly_le base3 M1 hb3Deg (by simp [M1])
  let r2 := pcrExactResProp (pebXorCNF G) base4 (xorVarY w)
    (base.length + 3) (base.length + 2) 6 (cfgPCRMonomialSpace base + 10) M1 M0 outV
    (by simp [base4, base3, base2]) (by simp [base4, base3, base2])
    (by dsimp only [base4, base3, base2]; rw [List.getElem_append_right (by simp)]; simp [pM1])
    (by dsimp only [base4, base3, base2]; rw [List.getElem_append_left (by simp),
      List.getElem_append_right (by simp)]; simp [pM0])
    (nodup_xor_three hwv true av av) (nodup_xor_three hwv false av av) (nodup_xor_pair v av av)
    (by simp [M1]) (by simp [M0])
    (fun h => by simp only [outV, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, hwv, hwv.symm, false_and,
      and_false, false_or, or_false] at h)
    (fun h => by simp only [outV, List.mem_cons, List.not_mem_nil, Lit.mk.injEq, xorVarX_eq_iff,
      xorVarY_eq_iff, xorVarX_ne_xorVarY, xorVarY_ne_xorVarX, hwv, hwv.symm, false_and,
      and_false, false_or, or_false] at h)
    (fun _ hl => by simp only [M1, outV, List.mem_cons] at hl ⊢; exact hl)
    (fun _ hl => by simp only [M0, outV, List.mem_cons] at hl ⊢; exact hl)
    (by simp [outV]) (by omega) hb4Deg
  have hfinSp : cfgPCRMonomialSpace (base ++ [pW0, pW1, pM0, pM1] ++ [pOutV]) ≤
      cfgPCRMonomialSpace base + 10 := by
    have := cfgPCRMonomialSpace_append_clausePoly_le base4 outV
    dsimp only [pOutV] at this ⊢
    rw [show base ++ [pW0, pW1, pM0, pM1] ++ [pcrClausePoly F outV] = base4 ++ [pcrClausePoly F outV] by
      simp [base4, base3, base2, List.append_assoc]]
    omega
  have hfinDeg : cfgPCRMaxDegree (base ++ [pW0, pW1, pM0, pM1] ++ [pOutV]) ≤ 6 := by
    rw [show base ++ [pW0, pW1, pM0, pM1] ++ [pOutV] = base4 ++ [pOutV] by
      simp [base4, base3, base2, List.append_assoc]]
    exact cfgPCRMaxDegree_append_clausePoly_le base4 outV hb4Deg (by simp [outV])
  let eFin := pcrEraseTail1 (pebXorCNF G) base [pW0, pW1, pM0, pM1] pOutV
    (cfgPCRMonomialSpace base + 10) 6 hfinSp hfinDeg
  have hhdP : PCRRunProp (pebXorCNF G) base1 base2 (cfgPCRMonomialSpace base + 10) 6 112 hd.1 :=
    { valid := hd.2.valid, run := by simpa [base2, base1, List.append_assoc] using hd.2.run,
      lenLe := hd.2.lenLe, monLe := le_trans hd.2.monLe (by omega), degLe := hd.2.degLe }
  have hr0P : PCRRunProp (pebXorCNF G) base2 base3 (cfgPCRMonomialSpace base + 10) 6 25 r0.1 :=
    pcrRunProp_mono r0.2 (le_refl _) (le_refl 6) (by dsimp [M0]; omega)
  have hr1P : PCRRunProp (pebXorCNF G) base3 base4 (cfgPCRMonomialSpace base + 10) 6 25 r1.1 :=
    pcrRunProp_mono r1.2 (le_refl _) (le_refl 6) (by dsimp [M1]; omega)
  have hr2P : PCRRunProp (pebXorCNF G) base4 (base ++ [pW0, pW1, pM0, pM1] ++ [pOutV])
      (cfgPCRMonomialSpace base + 10) 6 19 r2.1 :=
    { valid := r2.2.valid, run := by simpa [base4, base3, base2, List.append_assoc] using r2.2.run,
      lenLe := by have := r2.2.lenLe; dsimp [outV] at this; omega,
      monLe := r2.2.monLe, degLe := r2.2.degLe }
  have hall := pcrCompose (pcrCompose (pcrRunProp_mono hu.2 (by omega) (le_refl 6) (le_refl 112)) hhdP)
    (pcrCompose (pcrCompose hr0P hr1P) (pcrCompose hr2P eFin.2))
  exact ⟨_, pcrRunProp_mono hall (le_refl _) (le_refl 6) (by omega)⟩

private noncomputable def pcrDeriveVertPair {F : Type} [Field F]
    (G : PebDAG) (u w v : Fin G.numVerts) (hp : G.parents v = some (u, w))
    (base : List (SparsePoly F (2 * (2 * G.numVerts)))) (iPu iNu iPw iNw : Nat)
    (hiPu : iPu < base.length) (hiNu : iNu < base.length)
    (hiPw : iPw < base.length) (hiNw : iNw < base.length)
    (hPu : base[iPu]'hiPu = xorPairP F G u) (hNu : base[iNu]'hiNu = xorPairN F G u)
    (hPw : base[iPw]'hiPw = xorPairP F G w) (hNw : base[iNw]'hiNw = xorPairN F G w)
    (hdegBase : cfgPCRMaxDegree base ≤ 6) :
    { steps : List (PCRSpaceStep F (2 * G.numVerts)) //
      PCRRunProp (pebXorCNF G) base (base ++ [xorPairP F G v, xorPairN F G v])
        (cfgPCRMonomialSpace base + 11) 6 588 steps } := by
  let rP := pcrDeriveOneTarget G u w v hp true base iPu iNu iPw iNw
    hiPu hiNu hiPw hiNw hPu hNu hPw hNw hdegBase
  let baseP := base ++ [xorPairP F G v]
  have hbasePSp : cfgPCRMonomialSpace baseP ≤ cfgPCRMonomialSpace base + 1 :=
    cfgPCRMonomialSpace_append_singleton_le base (xorPairP F G v) (xorPairP_card G v)
  have hbasePDeg : cfgPCRMaxDegree baseP ≤ 6 :=
    cfgPCRMaxDegree_append_clausePoly_le base [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] hdegBase (by simp)
  let rN := pcrDeriveOneTarget G u w v hp false baseP iPu iNu iPw iNw
    (by simp [baseP]; omega) (by simp [baseP]; omega)
    (by simp [baseP]; omega) (by simp [baseP]; omega)
    (by dsimp only [baseP]; rw [List.getElem_append_left hiPu, hPu])
    (by dsimp only [baseP]; rw [List.getElem_append_left hiNu, hNu])
    (by dsimp only [baseP]; rw [List.getElem_append_left hiPw, hPw])
    (by dsimp only [baseP]; rw [List.getElem_append_left hiNw, hNw]) hbasePDeg
  have hrN' : PCRRunProp (pebXorCNF G) baseP (base ++ [xorPairP F G v, xorPairN F G v])
      (cfgPCRMonomialSpace base + 11) 6 294 rN.1 :=
    { valid := rN.2.valid
      run := by simpa [baseP, xorPairP, xorPairN, List.append_assoc] using rN.2.run
      lenLe := rN.2.lenLe, monLe := le_trans rN.2.monLe (by omega), degLe := rN.2.degLe }
  exact ⟨_, pcrRunProp_mono (pcrCompose (pcrRunProp_mono rP.2 (by omega) (le_refl 6) (le_refl 294))
    hrN') (le_refl _) (le_refl 6) (by omega)⟩

private noncomputable def pcrFinishAtSink {F : Type} [Field F]
    (G : PebDAG) (base : List (SparsePoly F (2 * (2 * G.numVerts)))) (iPs iNs : Nat)
    (hiPs : iPs < base.length) (hiNs : iNs < base.length)
    (hPs : base[iPs]'hiPs = xorPairP F G G.sink) (hNs : base[iNs]'hiNs = xorPairN F G G.sink)
    (hdegBase : cfgPCRMaxDegree base ≤ 6) :
    { steps : List (PCRSpaceStep F (2 * G.numVerts)) //
      PCRRunProp (pebXorCNF G) base
        (base ++ [pcrClausePoly F [⟨xorVarX G.sink, true⟩, ⟨xorVarY G.sink, false⟩],
          pcrClausePoly F [⟨xorVarY G.sink, false⟩],
          pcrClausePoly F [⟨xorVarX G.sink, false⟩, ⟨xorVarY G.sink, true⟩],
          pcrClausePoly F [⟨xorVarY G.sink, true⟩], pcrClausePoly F ([] : Clause (2 * G.numVerts))])
        (cfgPCRMonomialSpace base + 10) 6 35 steps } := by
  let F0 : Clause (2 * G.numVerts) := [⟨xorVarX G.sink, true⟩, ⟨xorVarY G.sink, false⟩]
  let F1 : Clause (2 * G.numVerts) := [⟨xorVarX G.sink, false⟩, ⟨xorVarY G.sink, true⟩]
  let M0 : Clause (2 * G.numVerts) := [⟨xorVarY G.sink, false⟩]
  let M1 : Clause (2 * G.numVerts) := [⟨xorVarY G.sink, true⟩]
  have hF0 : F0 ∈ pebXorCNF G := peb_mem_false (by simp [pebXorFalseClauses, F0])
  have hF1 : F1 ∈ pebXorCNF G := peb_mem_false (by simp [pebXorFalseClauses, F1])
  let d0 := pcrStepAxiom (pebXorCNF G) base F0 hF0 6 (by simp [F0]) hdegBase
  let b1 := base ++ [pcrClausePoly F F0]
  have hb1Sp : cfgPCRMonomialSpace b1 ≤ cfgPCRMonomialSpace base + 1 :=
    cfgPCRMonomialSpace_append_clausePoly_le base F0
  have hb1Deg : cfgPCRMaxDegree b1 ≤ 6 := cfgPCRMaxDegree_append_clausePoly_le base F0 hdegBase (by simp [F0])
  let r0 := pcrExactResProp (pebXorCNF G) b1 (xorVarX G.sink) base.length iNs 6
    (cfgPCRMonomialSpace base + 10) F0 [⟨xorVarX G.sink, false⟩, ⟨xorVarY G.sink, false⟩] M0
    (by simp [b1]) (by simp [b1]; omega)
    (by dsimp only [b1]; rw [List.getElem_append_right (by omega)]; simp)
    (by dsimp only [b1]; rw [List.getElem_append_left hiNs, hNs]; rfl)
    (nodup_xor_pair G.sink true false) (nodup_xor_pair G.sink false false) (List.nodup_singleton _)
    (by simp [F0]) (by simp)
    (fun h => by simp [M0, Lit.mk.injEq, xorVarX_ne_xorVarY] at h)
    (fun h => by simp [M0, Lit.mk.injEq, xorVarX_ne_xorVarY] at h)
    (fun l hl => by
      simp only [F0, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [M0])
    (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> simp [M0])
    (by simp [M0]) (by omega) hb1Deg
  let b2 := b1 ++ [pcrClausePoly F M0]
  have hb2Sp : cfgPCRMonomialSpace b2 ≤ cfgPCRMonomialSpace base + 2 :=
    le_trans (cfgPCRMonomialSpace_append_clausePoly_le b1 M0) (by omega)
  have hb2Deg : cfgPCRMaxDegree b2 ≤ 6 := cfgPCRMaxDegree_append_clausePoly_le b1 M0 hb1Deg (by simp [M0])
  let d1 := pcrStepAxiom (pebXorCNF G) b2 F1 hF1 6 (by simp [F1]) hb2Deg
  let b3 := b2 ++ [pcrClausePoly F F1]
  have hb3Sp : cfgPCRMonomialSpace b3 ≤ cfgPCRMonomialSpace base + 3 :=
    le_trans (cfgPCRMonomialSpace_append_clausePoly_le b2 F1) (by omega)
  have hb3Deg : cfgPCRMaxDegree b3 ≤ 6 := cfgPCRMaxDegree_append_clausePoly_le b2 F1 hb2Deg (by simp [F1])
  let r1 := pcrExactResProp (pebXorCNF G) b3 (xorVarX G.sink) iPs (base.length + 2) 6
    (cfgPCRMonomialSpace base + 10) [⟨xorVarX G.sink, true⟩, ⟨xorVarY G.sink, true⟩] F1 M1
    (by simp [b3, b2, b1]; omega) (by simp [b3, b2, b1])
    (by dsimp only [b3, b2, b1]; rw [List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_append_left hiPs, hPs]; rfl)
    (by dsimp only [b3, b2, b1]; rw [List.getElem_append_right (by simp)]; simp)
    (nodup_xor_pair G.sink true true) (nodup_xor_pair G.sink false true) (List.nodup_singleton _)
    (by simp) (by simp [F1])
    (fun h => by simp [M1, Lit.mk.injEq, xorVarX_ne_xorVarY] at h)
    (fun h => by simp [M1, Lit.mk.injEq, xorVarX_ne_xorVarY] at h)
    (fun l hl => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hl; rcases hl with rfl | rfl <;> simp [M1])
    (fun l hl => by
      simp only [F1, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> simp [M1])
    (by simp [M1]) (by omega) hb3Deg
  let b4 := b3 ++ [pcrClausePoly F M1]
  have hb4Sp : cfgPCRMonomialSpace b4 ≤ cfgPCRMonomialSpace base + 4 :=
    le_trans (cfgPCRMonomialSpace_append_clausePoly_le b3 M1) (by omega)
  have hb4Deg : cfgPCRMaxDegree b4 ≤ 6 := cfgPCRMaxDegree_append_clausePoly_le b3 M1 hb3Deg (by simp [M1])
  let r2 := pcrExactResProp (pebXorCNF G) b4 (xorVarY G.sink) (base.length + 3) (base.length + 1) 6
    (cfgPCRMonomialSpace base + 10) M1 M0 [] (by simp [b4, b3, b2, b1]) (by simp [b4, b3, b2, b1])
    (by dsimp only [b4, b3, b2, b1]; rw [List.getElem_append_right (by simp)]; simp [M1])
    (by dsimp only [b4, b3, b2, b1]
        rw [List.getElem_append_left (by simp), List.getElem_append_left (by simp),
          List.getElem_append_right (by simp)]; simp [M0])
    (List.nodup_singleton _) (List.nodup_singleton _) List.nodup_nil
    (by simp [M1]) (by simp [M0]) (by simp) (by simp)
    (fun _ hl => by simp only [M1, List.mem_singleton] at hl; exact Or.inl hl)
    (fun _ hl => by simp only [M0, List.mem_singleton] at hl; exact Or.inl hl)
    (by simp) (by omega) hb4Deg
  have hr0P : PCRRunProp (pebXorCNF G) b1 b2 (cfgPCRMonomialSpace base + 10) 6 13 r0.1 :=
    pcrRunProp_mono r0.2 (le_refl _) (le_refl 6) (by dsimp [M0]; omega)
  have hr1P : PCRRunProp (pebXorCNF G) b3 b4 (cfgPCRMonomialSpace base + 10) 6 13 r1.1 :=
    pcrRunProp_mono r1.2 (le_refl _) (le_refl 6) (by dsimp [M1]; omega)
  have hr2P : PCRRunProp (pebXorCNF G) b4
      (base ++ [pcrClausePoly F F0, pcrClausePoly F M0, pcrClausePoly F F1,
        pcrClausePoly F M1, pcrClausePoly F ([] : Clause (2 * G.numVerts))])
      (cfgPCRMonomialSpace base + 10) 6 7 r2.1 :=
    { valid := r2.2.valid,
      run := by simpa [b4, b3, b2, b1, List.append_assoc] using r2.2.run,
      lenLe := by have := r2.2.lenLe; simp at this; omega,
      monLe := r2.2.monLe, degLe := r2.2.degLe }
  have hall := pcrCompose (pcrCompose (pcrRunProp_mono d0.2 (by omega) (le_refl 6) (le_refl 1)) hr0P)
    (pcrCompose (pcrRunProp_mono d1.2 (by omega) (le_refl 6) (le_refl 1)) (pcrCompose hr1P hr2P))
  exact ⟨_, pcrRunProp_mono hall (le_refl _) (le_refl 6) (by omega)⟩

private theorem cfgPCRMonomialSpace_le_len {F : Type} [Field F] {n : Nat}
    (cfg : List (SparsePoly F (2 * n)))
    (h1 : ∀ p ∈ cfg, (pcrPolyMonomials p).card ≤ 1) :
    cfgPCRMonomialSpace cfg ≤ cfg.length := by
  induction cfg with
  | nil => simp [cfgPCRMonomialSpace]
  | cons p ps ih =>
      simp only [cfgPCRMonomialSpace, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have := h1 p List.mem_cons_self
      have := ih fun q hq => h1 q (List.mem_cons_of_mem p hq)
      omega

private noncomputable def pcrAxiomVertPair {F : Type} [Field F] (G : PebDAG)
    (v : Fin G.numVerts) (hp : G.parents v = none)
    (base : List (SparsePoly F (2 * (2 * G.numVerts))))
    (hdegBase : cfgPCRMaxDegree base ≤ 6) :
    { steps : List (PCRSpaceStep F (2 * G.numVerts)) //
      PCRRunProp (pebXorCNF G) base (base ++ [xorPairP F G v, xorPairN F G v])
        (cfgPCRMonomialSpace base + 2) 6 2 steps } := by
  let cP : Clause (2 * G.numVerts) := [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
  let cN : Clause (2 * G.numVerts) := [⟨xorVarX v, false⟩, ⟨xorVarY v, false⟩]
  have hcP : cP ∈ pebXorCNF G := peb_mem_true hp (by simp [pebXorTrueClauses, cP])
  have hcN : cN ∈ pebXorCNF G := peb_mem_true hp (by simp [pebXorTrueClauses, cN])
  let d0 := pcrStepAxiom (pebXorCNF G) base cP hcP 6 (by simp [cP]) hdegBase
  have hdeg1 := cfgPCRMaxDegree_append_clausePoly_le base cP hdegBase (by simp [cP])
  let d1 := pcrStepAxiom (pebXorCNF G) (base ++ [pcrClausePoly F cP]) cN hcN 6 (by simp [cN]) hdeg1
  have hsp1 : cfgPCRMonomialSpace (base ++ [pcrClausePoly F cP]) ≤ cfgPCRMonomialSpace base + 1 :=
    cfgPCRMonomialSpace_append_singleton_le _ _ (card_pcrPolyMonomials_pcrClausePoly_le_one _)
  have hc : PCRRunProp (pebXorCNF G) base
      ((base ++ [pcrClausePoly F cP]) ++ [pcrClausePoly F cN])
      (cfgPCRMonomialSpace base + 2) 6 2 (d0.1 ++ d1.1) :=
    pcrCompose (pcrRunProp_mono d0.2 (by omega) (le_refl 6) (le_refl 1))
      (pcrRunProp_mono d1.2 (by omega) (le_refl 6) (le_refl 1))
  exact ⟨_, { valid := hc.valid
              run := by simpa [xorPairP, xorPairN, cP, cN, List.append_assoc] using hc.run
              lenLe := hc.lenLe, monLe := hc.monLe, degLe := hc.degLe }⟩

private noncomputable def pcrVertPairCfg (F : Type) [Field F] (G : PebDAG) :
    Nat → List (SparsePoly F (2 * (2 * G.numVerts)))
  | 0 => []
  | k + 1 =>
      if hk : k < G.numVerts then pcrVertPairCfg F G k ++ [xorPairP F G ⟨k, hk⟩, xorPairN F G ⟨k, hk⟩]
      else pcrVertPairCfg F G k

private theorem pcrVertPairCfg_len (F : Type) [Field F] (G : PebDAG) :
    ∀ k, k ≤ G.numVerts → (pcrVertPairCfg F G k).length = 2 * k
  | 0, _ => by simp [pcrVertPairCfg]
  | k + 1, hk => by
      have hk1 : k < G.numVerts := by omega
      simp [pcrVertPairCfg, hk1, pcrVertPairCfg_len F G k (by omega)]; omega

private theorem pcrVertPairCfg_get (F : Type) [Field F] (G : PebDAG) :
    ∀ k (hk : k ≤ G.numVerts) i (_hi : i < k),
      (GetElem.getElem (pcrVertPairCfg F G k) (2 * i) (by rw [pcrVertPairCfg_len F G k hk]; omega)) =
        xorPairP F G ⟨i, by omega⟩ ∧
      (GetElem.getElem (pcrVertPairCfg F G k) (2 * i + 1) (by rw [pcrVertPairCfg_len F G k hk]; omega)) =
        xorPairN F G ⟨i, by omega⟩
  | 0, _, i, hi => by omega
  | k + 1, hk, i, hi => by
      have hk1 : k < G.numVerts := by omega
      have hlenk := pcrVertPairCfg_len F G k (by omega)
      simp only [pcrVertPairCfg, hk1, ↓reduceDIte]
      by_cases hik : i < k
      · have ih := pcrVertPairCfg_get F G k (by omega) i hik
        rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
        exact ih
      · have heq : i = k := by omega
        subst heq
        constructor
        · rw [List.getElem_append_right (by omega)]; simp [hlenk]
        · rw [List.getElem_append_right (by omega)]; simp [hlenk]

private theorem pcrVertPairCfg_each_card (F : Type) [Field F] (G : PebDAG) :
    ∀ k, ∀ p ∈ pcrVertPairCfg F G k, (pcrPolyMonomials p).card ≤ 1
  | 0, _, hp => by simp [pcrVertPairCfg] at hp
  | k + 1, p, hp => by
      dsimp only [pcrVertPairCfg] at hp
      split_ifs at hp with hk
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with h | rfl | rfl <;> [exact pcrVertPairCfg_each_card F G k p h;
          exact xorPairP_card G ⟨k, hk⟩; exact xorPairN_card G ⟨k, hk⟩]
      · exact pcrVertPairCfg_each_card F G k p hp

private theorem pcrVertPairCfg_deg (F : Type) [Field F] (G : PebDAG) :
    ∀ k, cfgPCRMaxDegree (pcrVertPairCfg F G k) ≤ 6
  | 0 => by simp [pcrVertPairCfg, cfgPCRMaxDegree]
  | k + 1 => by
      dsimp only [pcrVertPairCfg]; split_ifs with hk
      · have h1 := cfgPCRMaxDegree_append_clausePoly_le (pcrVertPairCfg F G k)
          [⟨xorVarX ⟨k, hk⟩, true⟩, ⟨xorVarY ⟨k, hk⟩, true⟩] (pcrVertPairCfg_deg F G k) (by simp)
        simpa [xorPairP, xorPairN, List.append_assoc] using cfgPCRMaxDegree_append_clausePoly_le _
          [⟨xorVarX ⟨k, hk⟩, false⟩, ⟨xorVarY ⟨k, hk⟩, false⟩] h1 (by simp)
      · exact pcrVertPairCfg_deg F G k

private noncomputable def pcrBuildVertSlots (F : Type) [Field F] (G : PebDAG) :
    ∀ k (_hk : k ≤ G.numVerts),
      { steps : List (PCRSpaceStep F (2 * G.numVerts)) //
        PCRRunProp (pebXorCNF G) [] (pcrVertPairCfg F G k) (2 * G.numVerts + 11) 6
          (588 * k) steps }
  | 0, _ =>
      ⟨[],
        { valid := trivial, run := rfl, lenLe := by simp,
          monLe := by simp [pcrTraceMonomialSpace, pcrSpaceTrace, cfgPCRMonomialSpace],
          degLe := by simp [pcrTraceMaxDegree, pcrSpaceTrace, cfgPCRMaxDegree] }⟩
  | k + 1, hk => by
      have hk1 : k < G.numVerts := by omega
      have hlenk := pcrVertPairCfg_len F G k (by omega)
      have hspBase : cfgPCRMonomialSpace (pcrVertPairCfg F G k) ≤ 2 * G.numVerts :=
        le_trans (cfgPCRMonomialSpace_le_len (pcrVertPairCfg F G k)
          (pcrVertPairCfg_each_card F G k)) (by omega)
      have hdegBase := pcrVertPairCfg_deg F G k
      let prev := pcrBuildVertSlots F G k (by omega)
      let v : Fin G.numVerts := ⟨k, hk1⟩
      have heqCfg : pcrVertPairCfg F G (k + 1) =
          pcrVertPairCfg F G k ++ [xorPairP F G v, xorPairN F G v] := by
        simp [pcrVertPairCfg, hk1, v]
      let step : { s : List (PCRSpaceStep F (2 * G.numVerts)) //
          PCRRunProp (pebXorCNF G) (pcrVertPairCfg F G k) (pcrVertPairCfg F G (k + 1))
            (2 * G.numVerts + 11) 6 588 s } :=
        match hp : G.parents v with
        | none => by
            let ax := pcrAxiomVertPair G v hp (pcrVertPairCfg F G k) hdegBase
            exact ⟨ax.1,
              { valid := ax.2.valid, run := by rw [heqCfg]; exact ax.2.run,
                lenLe := le_trans ax.2.lenLe (by omega),
                monLe := le_trans ax.2.monLe (by omega), degLe := ax.2.degLe }⟩
        | some (u, w) => by
            have huv : u.val < k := (G.acyclic v u w hp).1
            have hwv : w.val < k := (G.acyclic v u w hp).2
            have gu := pcrVertPairCfg_get F G k (by omega) u.val huv
            have gw := pcrVertPairCfg_get F G k (by omega) w.val hwv
            let der := pcrDeriveVertPair G u w v hp (pcrVertPairCfg F G k)
              (2 * u.val) (2 * u.val + 1) (2 * w.val) (2 * w.val + 1)
              (by omega) (by omega) (by omega) (by omega)
              (by simpa [Fin.eta] using gu.1) (by simpa [Fin.eta] using gu.2)
              (by simpa [Fin.eta] using gw.1) (by simpa [Fin.eta] using gw.2) hdegBase
            exact ⟨der.1,
              { valid := der.2.valid, run := by rw [heqCfg]; exact der.2.run,
                lenLe := der.2.lenLe, monLe := le_trans der.2.monLe (by omega), degLe := der.2.degLe }⟩
      exact ⟨_, pcrRunProp_mono (pcrCompose prev.2 step.2) (le_refl _) (le_refl 6) (by omega)⟩

/-- **Linear-Size Constant-Degree `PCR` Pebbling Refutation Over Every Field
(`pcr_pebXorCNF_linear_size_const_degree`):** For every pebbling DAG `G` and every field
`[Field F]`, `pebXorCNF G` admits a `PCRSpaceProof F` refutation of step length at most
`1000 * G.numVerts + 200` and maximum polynomial degree at most `6`. -/
theorem pcr_pebXorCNF_linear_size_const_degree (F : Type) [Field F] (G : PebDAG) :
    ∃ π : PCRSpaceProof F (pebXorCNF G),
      π.steps.length ≤ 1000 * G.numVerts + 200 ∧ pcrSpaceMaxDegree π ≤ 6 := by
  let slots := pcrBuildVertSlots F G G.numVerts (le_refl G.numVerts)
  have hlen := pcrVertPairCfg_len F G G.numVerts (le_refl G.numVerts)
  have hs := G.sink.isLt
  have gs := pcrVertPairCfg_get F G G.numVerts (le_refl G.numVerts) G.sink.val hs
  have hsp : cfgPCRMonomialSpace (pcrVertPairCfg F G G.numVerts) ≤ 2 * G.numVerts :=
    le_trans (cfgPCRMonomialSpace_le_len (pcrVertPairCfg F G G.numVerts)
      (pcrVertPairCfg_each_card F G G.numVerts)) (by omega)
  let fin := pcrFinishAtSink G (pcrVertPairCfg F G G.numVerts) (2 * G.sink.val) (2 * G.sink.val + 1)
    (by omega) (by omega) (by simpa [Fin.eta] using gs.1) (by simpa [Fin.eta] using gs.2)
    (pcrVertPairCfg_deg F G G.numVerts)
  have hall := pcrCompose slots.2 (pcrRunProp_mono fin.2 (by omega) (le_refl 6) (le_refl 35))
  have hder : ∃ q ∈ pcrSpaceRun [] (slots.1 ++ fin.1), sparsePolyToMvPoly q = 1 :=
    ⟨pcrClausePoly F ([] : Clause (2 * G.numVerts)),
      by rw [hall.run]; simp,
      by simp [sparsePolyToMvPoly_pcrClausePoly]⟩
  exact ⟨⟨slots.1 ++ fin.1, hall.valid, hder⟩, le_trans hall.lenLe (by omega), hall.degLe⟩

private theorem csBaseP (k L m : Nat) (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    (csTradeoffDAG k L m hk hL hm).parents (csBaseVert k L m) = none := by
  simp [csTradeoffDAG, csTradeoffParents, csBaseVert]

private theorem csChainP {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (i : Fin k) (t : Fin (L + 1)) :
    (t.val = 0 → (csTradeoffDAG k L m hk hL hm).parents (csChainVert k L m i t) = none) ∧
    (t.val = 1 → (csTradeoffDAG k L m hk hL hm).parents (csChainVert k L m i t) =
      some (csChainVert k L m i ⟨0, by omega⟩, csBaseVert k L m)) ∧
    (2 ≤ t.val → (csTradeoffDAG k L m hk hL hm).parents (csChainVert k L m i t) =
      some (csChainVert k L m i ⟨t.val - 1, by omega⟩, csChainVert k L m i ⟨0, by omega⟩)) := by
  have hi : i.val + 1 ≤ k := i.isLt; have ht : t.val < L + 1 := t.isLt
  have hmul : i.val * (L + 1) + (L + 1) ≤ k * (L + 1) := by
    simpa [Nat.succ_mul] using Nat.mul_le_mul_right (L + 1) hi
  have h0 : ¬ (csChainVert k L m i t).val = 0 := by dsimp [csChainVert]; omega
  have hch : (csChainVert k L m i t).val ≤ k * (L + 1) := by dsimp [csChainVert]; omega
  have hc : i.val * (L + 1) = (L + 1) * i.val := Nat.mul_comm _ _
  have hdv : ((csChainVert k L m i t).val - 1) / (L + 1) = i.val ∧
      ((csChainVert k L m i t).val - 1) % (L + 1) = t.val := by
    have h1 : (csChainVert k L m i t).val - 1 = t.val + (L + 1) * i.val := by
      dsimp [csChainVert]; omega
    rw [h1, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]
    exact ⟨rfl, rfl⟩
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    (dsimp only [csTradeoffDAG, csTradeoffParents]; simp only [h0, hch, ↓reduceDIte, hdv.1, hdv.2])
  · simp [h]
  · simp [h]
  · have h1 : ¬ t.val = 0 := by omega
    have h2 : ¬ t.val = 1 := by omega
    simp [h1, h2]

private def csSpV {k L m : Nat} (hk : 2 ≤ k) (_hL : 1 ≤ L) (_hm : 1 ≤ m)
    (sp : Nat) (hsp : sp < m * k) :=
  csSpineVert k L m ⟨sp / k, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hsp)⟩
    ⟨sp % k, Nat.mod_lt _ (by omega)⟩

private theorem csSpineP {k L m : Nat} (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m)
    (sp : Nat) (hsp : sp < m * k) :
    (sp = 0 → (csTradeoffDAG k L m hk hL hm).parents (csSpV hk hL hm sp hsp) =
      some (csBaseVert k L m, csChainVert k L m ⟨0, by omega⟩ ⟨L, by omega⟩)) ∧
    (∀ hp : 0 < sp, (csTradeoffDAG k L m hk hL hm).parents (csSpV hk hL hm sp hsp) =
      some (csSpV hk hL hm (sp - 1) (by omega),
        csChainVert k L m ⟨sp % k, Nat.mod_lt _ (by omega)⟩ ⟨L, by omega⟩)) := by
  have hval : (csSpV hk hL hm sp hsp).val = 1 + k * (L + 1) + sp := by
    dsimp [csSpV, csSpineVert]; have := Nat.div_add_mod sp k; rw [Nat.mul_comm k _] at this; omega
  have h0 : ¬ (csSpV hk hL hm sp hsp).val = 0 := by omega
  have hch : ¬ (csSpV hk hL hm sp hsp).val ≤ k * (L + 1) := by omega
  have hsub : (csSpV hk hL hm sp hsp).val - (1 + k * (L + 1)) = sp := by omega
  refine ⟨fun h => ?_, fun h => ?_⟩ <;>
    (dsimp only [csTradeoffDAG, csTradeoffParents]; simp only [h0, hch, ↓reduceDIte, hsub])
  · simp [h]
  · have : ¬ sp = 0 := by omega
    simp [this, csSpV]

private theorem cfg_append_pair_sp_deg {F : Type} [Field F] (G : PebDAG)
    (c : List (SparsePoly F (2 * (2 * G.numVerts)))) (v : Fin G.numVerts)
    {S : Nat} (hS : cfgPCRMonomialSpace c ≤ S) (hD : cfgPCRMaxDegree c ≤ 6) :
    cfgPCRMonomialSpace (c ++ [xorPairP F G v, xorPairN F G v]) ≤ S + 2 ∧
    cfgPCRMaxDegree (c ++ [xorPairP F G v, xorPairN F G v]) ≤ 6 := by
  have hs1 := cfgPCRMonomialSpace_append_clausePoly_le c [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩]
  have hs2 := cfgPCRMonomialSpace_append_clausePoly_le (c ++ [xorPairP F G v])
    [⟨xorVarX v, false⟩, ⟨xorVarY v, false⟩]
  have hd1 := cfgPCRMaxDegree_append_clausePoly_le c
    [⟨xorVarX v, true⟩, ⟨xorVarY v, true⟩] hD (by simp)
  have hd2 := cfgPCRMaxDegree_append_clausePoly_le (c ++ [xorPairP F G v])
    [⟨xorVarX v, false⟩, ⟨xorVarY v, false⟩] hd1 (by simp)
  simp only [xorPairP, xorPairN, List.append_assoc, List.singleton_append] at hs2 hd2 ⊢
  exact ⟨by omega, hd2⟩

private theorem getD_append_right_zero {α : Type*} (base rest : List α) (d : α) :
    (base ++ rest).getD base.length d = rest.getD 0 d := by simpa using getD_append_right base rest 0 d

private noncomputable def csBuildChainLoop {F : Type} [Field F] {k L m : Nat}
    (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) (i : Fin k)
    (pref : List (SparsePoly F (2 * (2 * (csTradeoffDAG k L m hk hL hm).numVerts))))
    (hpref : pref.length ≥ 2 ∧ cfgPCRMonomialSpace pref ≤ 4 ∧ cfgPCRMaxDegree pref ≤ 6 ∧
      (∀ (hl : 0 < pref.length) (hl2 : 1 < pref.length),
        pref[0]'hl = xorPairP F _ (csBaseVert k L m) ∧
        pref[1]'hl2 = xorPairN F _ (csBaseVert k L m))) :
    ∀ d (_hd : d + 1 ≤ L),
      { s : List (PCRSpaceStep F (2 * (csTradeoffDAG k L m hk hL hm).numVerts)) //
        PCRSpProp (pebXorCNF (csTradeoffDAG k L m hk hL hm)) pref
          (pref ++ [xorPairP F _ (csChainVert k L m i ⟨0, by omega⟩),
            xorPairN F _ (csChainVert k L m i ⟨0, by omega⟩),
            xorPairP F _ (csChainVert k L m i ⟨d + 1, by omega⟩),
            xorPairN F _ (csChainVert k L m i ⟨d + 1, by omega⟩)]) 22 6 s }
  | 0, _ => by
      let G := csTradeoffDAG k L m hk hL hm
      let v0 := csChainVert k L m i ⟨0, by omega⟩; let v1 := csChainVert k L m i ⟨1, by omega⟩
      have h0 : 0 < pref.length := by have := hpref.1; omega
      have h1 : 1 < pref.length := by have := hpref.1; omega
      let a0 := pcrAxiomVertPair G v0 ((csChainP hk hL hm i ⟨0, by omega⟩).1 rfl) pref hpref.2.2.1
      let b0 := pref ++ [xorPairP F G v0, xorPairN F G v0]
      have hb0 := cfg_append_pair_sp_deg G pref v0 hpref.2.1 hpref.2.2.1
      let d1 := pcrDeriveVertPair G v0 (csBaseVert k L m) v1 ((csChainP hk hL hm i ⟨1, by omega⟩).2.1 rfl)
        b0 pref.length (pref.length + 1) 0 1 (by simp [b0]) (by simp [b0]) (by simp [b0]) (by simp [b0])
        (by dsimp [b0]; simp) (by dsimp [b0]; simp)
        (by dsimp only [b0]; rw [List.getElem_append_left h0]; exact (hpref.2.2.2 h0 h1).1)
        (by dsimp only [b0]; rw [List.getElem_append_left h1]; exact (hpref.2.2.2 h0 h1).2) hb0.2
      have ha0 : PCRSpProp (pebXorCNF G) pref b0 22 6 a0.1 :=
        (pcrRunProp_mono (B' := 22) a0.2 (by have := hpref.2.1; omega) (le_refl 6) (le_refl 2)).toSp
      have hd1 : PCRSpProp (pebXorCNF G) b0 (b0 ++ [xorPairP F G v1, xorPairN F G v1]) 22 6 d1.1 :=
        (pcrRunProp_mono (B' := 22) d1.2 (by have := hb0.1; dsimp only [b0]; omega) (le_refl 6) (le_refl 588)).toSp
      have hc := pcrSpCompose ha0 hd1
      exact ⟨_,
        { valid := hc.valid,
          run := by
            dsimp only [b0, v0, v1, G] at *
            rw [hc.run]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
          monLe := hc.monLe, degLe := hc.degLe }⟩
  | d + 1, hd => by
      let G := csTradeoffDAG k L m hk hL hm
      let prev := csBuildChainLoop hk hL hm i pref hpref d (by omega)
      let v0 := csChainVert k L m i ⟨0, by omega⟩
      let vd := csChainVert k L m i ⟨d + 1, by omega⟩; let vn := csChainVert k L m i ⟨d + 2, by omega⟩
      let b := pref ++ [xorPairP F G v0, xorPairN F G v0, xorPairP F G vd, xorPairN F G vd]
      have hb0 := cfg_append_pair_sp_deg G pref v0 hpref.2.1 hpref.2.2.1
      have hb1 := cfg_append_pair_sp_deg G (pref ++ [xorPairP F G v0, xorPairN F G v0]) vd hb0.1 hb0.2
      have hbeq : b = (pref ++ [xorPairP F G v0, xorPairN F G v0]) ++ [xorPairP F G vd, xorPairN F G vd] := by
        simp [b, List.append_assoc]
      have hbSp : cfgPCRMonomialSpace b ≤ 8 := by rw [hbeq]; exact hb1.1
      have hbDeg : cfgPCRMaxDegree b ≤ 6 := by rw [hbeq]; exact hb1.2
      let dn := pcrDeriveVertPair G vd v0 vn ((csChainP hk hL hm i ⟨d + 2, by omega⟩).2.2 (by dsimp; omega))
        b (pref.length + 2) (pref.length + 3) pref.length (pref.length + 1)
        (by simp [b]) (by simp [b]) (by simp [b]) (by simp [b])
        (by simp [b]) (by simp [b]) (by simp [b]) (by simp [b]) hbDeg
      let b2 := b ++ [xorPairP F G vn, xorPairN F G vn]; have hb2 := cfg_append_pair_sp_deg G b vn hbSp hbDeg
      let idxs := [pref.length, pref.length + 1, pref.length + 4, pref.length + 5]
      let keep := List.range pref.length ++ idxs
      have hnd : keep.Nodup :=
        nodup_range_list pref.length idxs (by simp [idxs]) (by intro x hx; simp [idxs] at hx; omega)
      have hlt : ∀ z ∈ keep, z < b2.length := fun z hz => by
        simp only [keep, idxs, b2, b, List.mem_append, List.mem_range, List.mem_cons,
          List.not_mem_nil, or_false, List.length_append, List.length_cons, List.length_nil] at hz ⊢; omega
      let er := pcrEraseKeep (pebXorCNF G) b2 keep hnd hlt 22 6 (by have := hb2.1; dsimp only [b2]; omega) hb2.2
      let out := pref ++ [xorPairP F G v0, xorPairN F G v0, xorPairP F G vn, xorPairN F G vn]
      have hmap : keep.map (fun z => b2.getD z []) = out := by
        have hb2eq : b2 = pref ++ [xorPairP F G v0, xorPairN F G v0, xorPairP F G vd,
            xorPairN F G vd, xorPairP F G vn, xorPairN F G vn] := by simp [b2, b, List.append_assoc]
        rw [hb2eq]
        exact map_range_list_getD pref _ [] idxs _ (by
          dsimp only [idxs]
          rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, List.map_nil,
            getD_append_right_zero, getD_append_right, getD_append_right, getD_append_right]; rfl)
      have hdn : PCRSpProp (pebXorCNF G) b b2 22 6 dn.1 :=
        (pcrRunProp_mono (B' := 22) dn.2 (by omega) (le_refl 6) (le_refl 588)).toSp
      have hc := pcrSpCompose prev.2 (pcrSpCompose hdn er.2)
      exact ⟨_, { valid := hc.valid, run := by rw [hc.run, hmap],
                  monLe := hc.monLe, degLe := hc.degLe }⟩

private noncomputable def csBuildSpine {F : Type} [Field F] {k L m : Nat}
    (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    ∀ sp (hsp : sp < m * k),
      { s : List (PCRSpaceStep F (2 * (csTradeoffDAG k L m hk hL hm).numVerts)) //
        PCRSpProp (pebXorCNF (csTradeoffDAG k L m hk hL hm)) []
          [xorPairP F _ (csBaseVert k L m), xorPairN F _ (csBaseVert k L m),
           xorPairP F _ (csSpV hk hL hm sp hsp), xorPairN F _ (csSpV hk hL hm sp hsp)] 22 6 s }
  | 0, hsp => by
      let G := csTradeoffDAG k L m hk hL hm; let bV := csBaseVert k L m
      let aB := pcrAxiomVertPair (F := F) G bV (csBaseP k L m hk hL hm) [] (by simp [cfgPCRMaxDegree])
      have haBSp : PCRSpProp (pebXorCNF G) [] [xorPairP F G bV, xorPairN F G bV] 22 6 aB.1 :=
        (pcrRunProp_mono (B' := 22) aB.2 (by simp [cfgPCRMonomialSpace]) (le_refl 6) (le_refl 2)).toSp
      let p0 := [xorPairP F G bV, xorPairN F G bV]
      have hp0 := cfg_append_pair_sp_deg (F := F) G [] bV (S := 0)
        (by simp [cfgPCRMonomialSpace]) (by simp [cfgPCRMaxDegree])
      let ch := csBuildChainLoop (F := F) hk hL hm ⟨0, by omega⟩ p0
        ⟨by simp [p0], by have h : cfgPCRMonomialSpace p0 ≤ 0 + 2 := hp0.1; omega,
          hp0.2, fun _ _ => ⟨rfl, rfl⟩⟩ (L - 1) (by omega)
      have hLfin : (⟨L - 1 + 1, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
      let c00 := csChainVert k L m ⟨0, by omega⟩ ⟨0, by omega⟩
      let c0L := csChainVert k L m ⟨0, by omega⟩ ⟨L, by omega⟩
      let p1 := p0 ++ [xorPairP F G c00, xorPairN F G c00, xorPairP F G c0L, xorPairN F G c0L]
      have chP : PCRSpProp (pebXorCNF G) p0 p1 22 6 ch.1 := by simpa [hLfin, p1, c00, c0L] using ch.2
      have hp1a := cfg_append_pair_sp_deg G p0 c00 hp0.1 hp0.2
      have hp1b := cfg_append_pair_sp_deg G (p0 ++ [xorPairP F G c00, xorPairN F G c00]) c0L hp1a.1 hp1a.2
      have hp1eq : p1 = (p0 ++ [xorPairP F G c00, xorPairN F G c00]) ++ [xorPairP F G c0L, xorPairN F G c0L] := by
        simp [p1, List.append_assoc]
      have hp1Sp : cfgPCRMonomialSpace p1 ≤ 6 := by rw [hp1eq]; exact hp1b.1
      have hp1Deg : cfgPCRMaxDegree p1 ≤ 6 := by rw [hp1eq]; exact hp1b.2
      let s0 := csSpV hk hL hm 0 hsp
      let der := pcrDeriveVertPair G bV c0L s0 ((csSpineP hk hL hm 0 hsp).1 rfl) p1 0 1 4 5
        (by simp [p1, p0]) (by simp [p1, p0]) (by simp [p1, p0]) (by simp [p1, p0])
        rfl rfl (by simp [p1, p0]) (by simp [p1, p0]) hp1Deg
      let p2 := p1 ++ [xorPairP F G s0, xorPairN F G s0]; have hp2 := cfg_append_pair_sp_deg G p1 s0 hp1Sp hp1Deg
      let er := pcrEraseKeep (pebXorCNF G) p2 [0, 1, 6, 7] (by decide)
        (fun z hz => by simp [p2, p1, p0] at hz ⊢; omega) 22 6
        (by have := hp2.1; dsimp only [p2]; omega) hp2.2
      have hder : PCRSpProp (pebXorCNF G) p1 p2 22 6 der.1 :=
        (pcrRunProp_mono (B' := 22) der.2 (by omega) (le_refl 6) (le_refl 588)).toSp
      have hc := pcrSpCompose haBSp (pcrSpCompose chP (pcrSpCompose hder er.2))
      exact ⟨_,
        { valid := hc.valid, run := by simpa [p2, p1, p0, List.getD_eq_getElem?_getD] using hc.run,
          monLe := hc.monLe, degLe := hc.degLe }⟩
  | sp + 1, hsp => by
      let G := csTradeoffDAG k L m hk hL hm; let bV := csBaseVert k L m
      let spP := csSpV hk hL hm sp (by omega); let spN := csSpV hk hL hm (sp + 1) hsp
      let prev := csBuildSpine (F := F) hk hL hm sp (by omega)
      have hb0 := cfg_append_pair_sp_deg (F := F) G [] bV (S := 0)
        (by simp [cfgPCRMonomialSpace]) (by simp [cfgPCRMaxDegree])
      let p0 := [xorPairP F G bV, xorPairN F G bV, xorPairP F G spP, xorPairN F G spP]
      have hp0 := cfg_append_pair_sp_deg G [xorPairP F G bV, xorPairN F G bV] spP hb0.1 hb0.2
      let iC : Fin k := ⟨(sp + 1) % k, Nat.mod_lt _ (by omega)⟩
      let ch := csBuildChainLoop (F := F) hk hL hm iC p0
        ⟨by simp [p0], by have h : cfgPCRMonomialSpace p0 ≤ 0 + 2 + 2 := hp0.1; omega,
          hp0.2, fun _ _ => ⟨rfl, rfl⟩⟩ (L - 1) (by omega)
      have hLfin : (⟨L - 1 + 1, by omega⟩ : Fin (L + 1)) = ⟨L, by omega⟩ := Fin.ext (by dsimp; omega)
      let c0 := csChainVert k L m iC ⟨0, by omega⟩; let cL := csChainVert k L m iC ⟨L, by omega⟩
      let p1 := p0 ++ [xorPairP F G c0, xorPairN F G c0, xorPairP F G cL, xorPairN F G cL]
      have chP : PCRSpProp (pebXorCNF G) p0 p1 22 6 ch.1 := by simpa [hLfin, p1, c0, cL] using ch.2
      have hp1a := cfg_append_pair_sp_deg G p0 c0 hp0.1 hp0.2
      have hp1b := cfg_append_pair_sp_deg G (p0 ++ [xorPairP F G c0, xorPairN F G c0]) cL hp1a.1 hp1a.2
      have hp1eq : p1 = (p0 ++ [xorPairP F G c0, xorPairN F G c0]) ++ [xorPairP F G cL, xorPairN F G cL] := by
        simp [p1, List.append_assoc]
      have hp1Sp : cfgPCRMonomialSpace p1 ≤ 8 := by rw [hp1eq]; exact hp1b.1
      have hp1Deg : cfgPCRMaxDegree p1 ≤ 6 := by rw [hp1eq]; exact hp1b.2
      let der := pcrDeriveVertPair G spP cL spN ((csSpineP hk hL hm (sp + 1) hsp).2 (by omega)) p1 2 3 6 7
        (by simp [p1, p0]) (by simp [p1, p0]) (by simp [p1, p0]) (by simp [p1, p0])
        rfl rfl (by simp [p1, p0]) (by simp [p1, p0]) hp1Deg
      let p2 := p1 ++ [xorPairP F G spN, xorPairN F G spN]; have hp2 := cfg_append_pair_sp_deg G p1 spN hp1Sp hp1Deg
      let er := pcrEraseKeep (pebXorCNF G) p2 [0, 1, 8, 9] (by decide)
        (fun z hz => by simp [p2, p1, p0] at hz ⊢; omega) 22 6
        (by have := hp2.1; dsimp only [p2]; omega) hp2.2
      have hder : PCRSpProp (pebXorCNF G) p1 p2 22 6 der.1 :=
        (pcrRunProp_mono (B' := 22) der.2 (by omega) (le_refl 6) (le_refl 588)).toSp
      have hc := pcrSpCompose prev.2 (pcrSpCompose chP (pcrSpCompose hder er.2))
      exact ⟨_,
        { valid := hc.valid, run := by simpa [p2, p1, p0, List.getD_eq_getElem?_getD] using hc.run,
          monLe := hc.monLe, degLe := hc.degLe }⟩

/-- **Constant-Space Constant-Degree `PCR` Pebbling Refutation on `csTradeoffDAG` Over Every
Field (`pcr_csTradeoff_const_space_const_degree`):** For all `k ≥ 2`, `L ≥ 1`, `m ≥ 1`, and
every field `[Field F]`, `pebXorCNF (csTradeoffDAG k L m)` admits a `PCRSpaceProof F`
refutation with `pcrMonomialSpace π ≤ 22` and `pcrSpaceMaxDegree π ≤ 6`. -/
theorem pcr_csTradeoff_const_space_const_degree (F : Type) [Field F] (k L m : Nat)
    (hk : 2 ≤ k) (hL : 1 ≤ L) (hm : 1 ≤ m) :
    ∃ π : PCRSpaceProof F (pebXorCNF (csTradeoffDAG k L m hk hL hm)),
      pcrMonomialSpace π ≤ 22 ∧ pcrSpaceMaxDegree π ≤ 6 := by
  let G := csTradeoffDAG k L m hk hL hm; have hmk : 0 < m * k := Nat.mul_pos (by omega) (by omega)
  let sp := csBuildSpine (F := F) hk hL hm (m * k - 1) (by omega)
  have hdiv : (m * k - 1) / k = m - 1 ∧ (m * k - 1) % k = k - 1 := by
    rw [show m * k - 1 = (k - 1) + k * (m - 1) by
      have hmul : (m - 1 + 1) * k = m * k := by rw [Nat.sub_add_cancel hm]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at hmul; omega]
    exact ⟨by simp [Nat.add_mul_div_left _ _ (by omega : 0 < k), Nat.div_eq_of_lt (by omega : k - 1 < k)],
      by simp [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : k - 1 < k)]⟩
  have hsink : csSpV hk hL hm (m * k - 1) (by omega) = G.sink := by
    dsimp [csSpV, G, csTradeoffDAG]; congr 1 <;> ext <;> simp [hdiv.1, hdiv.2]
  let cfg := [xorPairP F G (csBaseVert k L m), xorPairN F G (csBaseVert k L m),
    xorPairP F G G.sink, xorPairN F G G.sink]
  have hb0 := cfg_append_pair_sp_deg (F := F) G [] (csBaseVert k L m) (S := 0)
    (by simp [cfgPCRMonomialSpace]) (by simp [cfgPCRMaxDegree])
  have hcfg := cfg_append_pair_sp_deg G
    [xorPairP F G (csBaseVert k L m), xorPairN F G (csBaseVert k L m)] G.sink hb0.1 hb0.2
  have hspP : PCRSpProp (pebXorCNF G) [] cfg 22 6 sp.1 := by simpa [hsink, cfg] using sp.2
  let fin := pcrFinishAtSink G cfg 2 3 (by simp [cfg]) (by simp [cfg]) (by simp [cfg]) (by simp [cfg]) hcfg.2
  have hfinP : PCRSpProp (pebXorCNF G) cfg _ 22 6 fin.1 :=
    (pcrRunProp_mono (B' := 22) fin.2 (by have h : cfgPCRMonomialSpace cfg ≤ 0 + 2 + 2 := hcfg.1; omega)
      (le_refl 6) (le_refl 35)).toSp
  have hall := pcrSpCompose hspP hfinP
  exact ⟨⟨sp.1 ++ fin.1, hall.valid,
    ⟨pcrClausePoly F [], by rw [hall.run]; simp,
      by simp [pcrClausePoly, sparsePolyToMvPoly, SparsePoly.evalHom]⟩⟩, hall.monLe, hall.degLe⟩

end PNP.AlgebraicPebblingSpaceCore
