/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ResXorExtensibleSpaceCore
import PNP.OrderingPrincipleSeparation

/-!
# Ordering Principle `Ordering_n` & Repaired Dense Linear Ordering `DLO_n` Bounds (`GOR '24` §3)

Formalizes Sections 3.2.2 and 3.2.3 of Gryaznov, Ovcharov, and Riazanov (*ACM Trans. Comput.
Theory*, 2024, `doi:10.1145/3675415`; full preprint `arXiv:2404.08370v2`,
`doi:10.48550/arXiv.2404.08370`):

1. **Affine Substitution & Gaussian Pivot Elimination (`Section 1`):**
   - Uniform `linLitAffineMap` with exact semantic pullback `linLitAffineMap_eval`, handling
     constant freezing, index permutations, upper-triangular orientation normalization, and
     element gluing in a single reusable layer.
   - Pivot elimination `splitOnPivot` (`|B| = |eqs| - 1`, exact solution equivalence modulo `f`).

2. **Total Ordering Principle `Ordering_n` (`Section 2`, `Lem 3.5`, `Thm 3.6`, `[GOR24-E2]`):**
   - Encodes `orderingCNF n` (asymmetry, totality `x_{ij} ∨ x_{ji}`, transitivity, and
     non-minimality `NM_i := ⋁_{j ≠ i} x_{ji}`) and `orderAxiomsCNF n` (`ORDER_n`).
   - Proves `(n - 2)`-extensibility (`orderingCNF_extensible`, `Lem 3.5`, `[GOR24-E2]` non-vacuous
     for `3 ≤ n`), yielding `2 ^ (n - 2)` tree-like `Res(⊕)` size/leaf lower bounds and `n - 2`
     semantic/syntactic blackboard `Res(⊕)` clause-space lower bounds (`orderingCNF_treeResXor_and_space_lb`,
     `Thm 3.6`).

3. **Dense Linear Ordering Principle `DLO_n` (`Section 3`, Repaired `Prop 3.8`, `Lem 3.7`, `Thm 3.9`,
   `[GOR24-E1]`):**
   - Encodes `dloCNF n` (`WORDER_n` = order axioms + witness semantics `¬z_{ikj} ∨ x_{ik}`,
     `¬z_{ikj} ∨ x_{kj}`, plus density clauses `D_{ij} := ¬x_{ij} ∨ ⋁_{k ≠ i, j} z_{ikj}`).
   - Implements the `[GOR24-E1]`-repaired gluing invariant for `Prop 3.8` (`dlo_prop_3_8`): upfront
     substitution `z_{abc} := 0` for `(a, c) ≠ (s, t)`, `i = t` and `j = s` zero-fixes, and
     adjacent-placement witness preservation `τ(z_{sjt}) := τ'(z_{sit})`.
   - Deduces `⌊(n - 3) / 3⌋`-extensibility (`dloCNF_extensible`, `Lem 3.7`), yielding
     `2 ^ ((n - 3) / 3)` tree-like `Res(⊕)` size/leaf bounds and `(n - 3) / 3` blackboard space
     lower bounds (`dloCNF_treeResXor_and_space_lb`, `Thm 3.9`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.ResXorDLOAndOrderingLowerBounds

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding nodup_length_le_of_subset
open PNP.OrderingPrincipleSeparation (gtVar decodeGtVar gtVar_injective decodeGtVar_gtVar
  gtVar_decodeGtVar gtAsymClause gtAsymClauses gtTransClause gtTransClauses)
open PNP.ResXorLinearAlgebraCore
open PNP.ResXorExtensibleSpaceCore

/-! ## Section 1: Affine Variable Substitution & Gaussian Pivot Elimination -/

section AffineMapAndPivot

/-- Simultaneously substitute each variable `i : Fin N` by `(r i).1 : Option (Fin M)` XOR `(r i).2`
(`none` substitutes a constant `(r i).2`; `some j` substitutes `x_j ⊕ (r i).2`). -/
def linLitAffineMap {N M : Nat} (r : Fin N → Option (Fin M) × Bool) (l : LinLit N) : LinLit M :=
  ⟨fun j => (List.finRange N).foldr
      (fun i acc => if (r i).1 == some j then xor (l.vec i) acc else acc) false,
   (List.finRange N).foldr
      (fun i acc => if l.vec i && (r i).2 then !acc else acc) l.rhs⟩

/-- Exact assignment pullback paired with `linLitAffineMap`. -/
def pullbackAffine {N M : Nat} (r : Fin N → Option (Fin M) × Bool) (a : F2Vec M) : F2Vec N :=
  fun i => match (r i).1 with
    | some j => xor (a j) (r i).2
    | none => (r i).2

private theorem foldr_xor_cond_swap_aff {α β : Type} (l₁ : List α) (l₂ : List β) (f : α → β → Bool) :
    l₁.foldr (fun x acc => xor (l₂.foldr (fun y acc' => xor (f x y) acc') false) acc) false =
      l₂.foldr (fun y acc' => xor (l₁.foldr (fun x acc => xor (f x y) acc) false) acc') false := by
  have hdist : ∀ (g h : β → Bool),
      l₂.foldr (fun y acc => xor (xor (g y) (h y)) acc) false =
        xor (l₂.foldr (fun y acc => xor (g y) acc) false)
            (l₂.foldr (fun y acc => xor (h y) acc) false) := by
    intro g h
    induction l₂ with
    | nil => rfl
    | cons y ys ih =>
        simp only [List.foldr_cons, ih]
        cases g y <;> cases h y <;>
          cases (ys.foldr (fun y acc => xor (g y) acc) false) <;>
          cases (ys.foldr (fun y acc => xor (h y) acc) false) <;> rfl
  induction l₁ with
  | nil =>
      have hzero : ∀ l : List β, l.foldr (fun _ acc => acc) false = false := fun l => by
        induction l with
        | nil => rfl
        | cons _ _ ih => simp [ih]
      simp [hzero]
  | cons x xs ih =>
      simp only [List.foldr_cons, ih]
      exact (hdist (fun y => f x y) (fun y => xs.foldr (fun x' acc => xor (f x' y) acc) false)).symm

private theorem foldr_xor_ite_single_aff {M : Nat} (g : Fin M → Bool) (r_i : Option (Fin M))
    (v_i : Bool) :
    ∀ (L : List (Fin M)), L.Nodup → (∀ j : Fin M, r_i = some j → j ∈ L) →
      L.foldr (fun j acc => xor ((if r_i == some j then v_i else false) && g j) acc) false =
        (v_i && match r_i with | some j => g j | none => false) := by
  intro L hnd hmem
  cases r_i with
  | none =>
      induction L with
      | nil => simp
      | cons _ _ ih => simp [ih]
  | some j =>
      have hjL : j ∈ L := hmem j rfl
      clear hmem
      induction L with
      | nil => cases hjL
      | cons x xs ih =>
          obtain ⟨hx_nin, hxs_nd⟩ := List.nodup_cons.mp hnd
          simp only [List.foldr_cons]
          rcases List.mem_cons.mp hjL with hjx | hjxs
          · subst hjx; clear hjL
            have hrest : xs.foldr (fun y acc =>
                xor ((if some j == some y then v_i else false) && g y) acc) false = false := by
              clear ih hnd
              induction xs with
              | nil => rfl
              | cons y ys ihy =>
                  obtain ⟨_, hys_nd⟩ := List.nodup_cons.mp hxs_nd
                  have hne : j ≠ y := fun h => hx_nin (h ▸ List.mem_cons_self)
                  have hb : (some j == some y) = false :=
                    beq_false_of_ne (by intro h; injection h with h'; exact hne h')
                  simp only [List.foldr_cons, hb, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
                    Bool.false_xor]
                  exact ihy hys_nd (fun hm => hx_nin (List.mem_cons_of_mem _ hm))
            rw [hrest, Bool.xor_false]; simp
          · clear hjL
            have hne : x ≠ j := fun h => hx_nin (h ▸ hjxs)
            have hb : (some j == some x) = false :=
              beq_false_of_ne (by intro h; injection h with h'; exact hne h'.symm)
            simp only [hb, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_xor]
            exact ih hxs_nd hjxs

private theorem foldr_const_rhs_split {N : Nat} (l_vec : Fin N → Bool) (c : Fin N → Bool) :
    ∀ (L : List (Fin N)) (b₀ : Bool),
      L.foldr (fun i acc => if l_vec i && c i then !acc else acc) b₀ =
        xor (L.foldr (fun i acc => xor (l_vec i && c i) acc) false) b₀ := by
  intro L b₀
  induction L with
  | nil => simp
  | cons i is ih =>
      simp only [List.foldr_cons, ih]
      cases l_vec i && c i <;> cases b₀ <;>
        cases (is.foldr (fun i acc => xor (l_vec i && c i) acc) false) <;> rfl

/-- Semantic pullback identity for `linLitAffineMap`. -/
theorem linLitAffineMap_eval {N M : Nat} (r : Fin N → Option (Fin M) × Bool)
    (l : LinLit N) (a : F2Vec M) :
    (linLitAffineMap r l).eval a = l.eval (pullbackAffine r a) := by
  dsimp only [LinLit.eval, linLitAffineMap, f2Dot, pullbackAffine]
  have hdot1 : (List.finRange M).foldr (fun j acc =>
      xor ((List.finRange N).foldr
        (fun i acc' => if (r i).1 == some j then xor (l.vec i) acc' else acc') false && a j) acc) false =
      (List.finRange N).foldr (fun i acc =>
        xor (l.vec i && match (r i).1 with | some j => a j | none => false) acc) false := by
    have h1 : (List.finRange M).foldr (fun j acc =>
        xor ((List.finRange N).foldr
          (fun i acc' => if (r i).1 == some j then xor (l.vec i) acc' else acc') false && a j) acc) false =
        (List.finRange M).foldr (fun j acc =>
          xor ((List.finRange N).foldr
            (fun i acc' => xor ((if (r i).1 == some j then l.vec i else false) && a j) acc') false) acc) false := by
      congr 1; funext j acc; congr 1
      induction List.finRange N with
      | nil => simp
      | cons i is ih =>
          simp only [List.foldr_cons]
          by_cases h : ((r i).1 == some j) = true
          · have hxor : ∀ b c d : Bool, (xor b c && d) = xor (b && d) (c && d) := by decide
            simp only [h, ↓reduceIte]; rw [hxor, ih]
          · simp only [h, Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.false_xor]
            exact ih
    rw [h1, ← foldr_xor_cond_swap_aff]
    congr 1; funext i acc; congr 1
    exact foldr_xor_ite_single_aff a (r i).1 (l.vec i) (List.finRange M) (List.nodup_finRange M)
      (fun j _ => List.mem_finRange j)
  have hdot2 : (List.finRange N).foldr (fun i acc =>
      xor (l.vec i && match (r i).1 with | some j => xor (a j) (r i).2 | none => (r i).2) acc) false =
      xor ((List.finRange N).foldr (fun i acc =>
            xor (l.vec i && match (r i).1 with | some j => a j | none => false) acc) false)
          ((List.finRange N).foldr (fun i acc => xor (l.vec i && (r i).2) acc) false) := by
    induction List.finRange N with
    | nil => rfl
    | cons i is ih =>
        simp only [List.foldr_cons, ih]
        cases hri : (r i).1 with
        | none =>
            simp only [hri]
            cases l.vec i <;> cases (r i).2 <;>
              cases (is.foldr (fun i acc =>
                xor (l.vec i && match (r i).1 with | some j => a j | none => false) acc) false) <;>
              cases (is.foldr (fun i acc => xor (l.vec i && (r i).2) acc) false) <;> rfl
        | some j =>
            simp only [hri]
            cases l.vec i <;> cases (r i).2 <;> cases a j <;>
              cases (is.foldr (fun i acc =>
                xor (l.vec i && match (r i).1 with | some j => a j | none => false) acc) false) <;>
              cases (is.foldr (fun i acc => xor (l.vec i && (r i).2) acc) false) <;> rfl
  rw [hdot1, hdot2, foldr_const_rhs_split]
  cases ((List.finRange N).foldr (fun i acc =>
    xor (l.vec i && match (r i).1 with | some j => a j | none => false) acc) false) <;>
    cases ((List.finRange N).foldr (fun i acc => xor (l.vec i && (r i).2) acc) false) <;>
    cases l.rhs <;> rfl

/-- Variables outside `active` (`∀ i ∉ active, ...`) retain zero coefficients under `linLitAffineMap`
whenever no active coordinate maps to them. -/
theorem linLitAffineMap_vec_eq_false {N M : Nat} (r : Fin N → Option (Fin M) × Bool)
    (l : LinLit N) (j : Fin M)
    (h : ∀ i : Fin N, l.vec i = true → (r i).1 ≠ some j) :
    (linLitAffineMap r l).vec j = false := by
  dsimp only [linLitAffineMap]
  have h0 : ∀ L : List (Fin N), (∀ i ∈ L, l.vec i = true → (r i).1 ≠ some j) →
      L.foldr (fun i acc => if (r i).1 == some j then xor (l.vec i) acc else acc) false = false := by
    intro L hL
    induction L with
    | nil => rfl
    | cons i is ih =>
        simp only [List.foldr_cons]
        have hrec := ih fun x hx => hL x (List.mem_cons_of_mem _ hx)
        rw [hrec]
        by_cases hr : ((r i).1 == some j) = true
        · have hl0 : l.vec i = false := by
            cases hv : l.vec i with
            | false => rfl
            | true => exact absurd (eq_of_beq hr) (hL i List.mem_cons_self hv)
          simp [hr, hl0]
        · simp [hr]
  exact h0 (List.finRange N) fun i _ => h i

/-- Gaussian elimination of a single variable `v` from a list of linear equations `eqs`.
If `v` appears with coefficient `true` in at least one equation, returns `(f, B)` where
`f.vec v = true`, `∀ e ∈ B, e.vec v = false`, `B.length = eqs.length - 1`, and for any `a`,
`(∀ e ∈ eqs, e.eval a = true) ↔ (f.eval a = true ∧ ∀ e ∈ B, e.eval a = true)`. -/
def splitOnPivot {N : Nat} (v : Fin N) (eqs : List (LinLit N)) :
    Option (LinLit N × List (LinLit N)) :=
  match eqs.filter (fun e => e.vec v) with
  | [] => none
  | f :: rest => some (f, eqs.filter (fun e => !(e.vec v)) ++ rest.map (fun e => e.add f))

/-- Exact specification of `splitOnPivot`. -/
theorem splitOnPivot_spec {N : Nat} (v : Fin N) (eqs : List (LinLit N))
    (happ : eqs.any (fun e => e.vec v) = true) :
    ∃ f B, splitOnPivot v eqs = some (f, B) ∧
      f.vec v = true ∧
      (∀ e ∈ B, e.vec v = false) ∧
      B.length + 1 = eqs.length ∧
      (∀ w : Fin N, (∀ e ∈ eqs, e.vec w = false) → f.vec w = false ∧ ∀ e ∈ B, e.vec w = false) ∧
      (∀ a : F2Vec N, (∀ e ∈ eqs, e.eval a = true) ↔ (f.eval a = true ∧ ∀ e ∈ B, e.eval a = true)) := by
  let withV := eqs.filter (fun e => e.vec v)
  let withoutV := eqs.filter (fun e => !(e.vec v))
  have hsplit : withV.length + withoutV.length = eqs.length := by
    dsimp only [withV, withoutV]
    clear * -
    induction eqs with
    | nil => rfl
    | cons e es ih =>
        simp only [List.filter_cons, List.length_cons]
        cases e.vec v <;> simp <;> omega
  have hne : withV ≠ [] := by
    obtain ⟨e, he, hv⟩ := List.any_eq_true.mp happ
    intro hem
    have hm : e ∈ withV := List.mem_filter.mpr ⟨he, hv⟩
    rw [hem] at hm; cases hm
  cases hw : withV with
  | nil => exact absurd hw hne
  | cons f rest =>
      let B := withoutV ++ rest.map (fun e => e.add f)
      have hfm : f ∈ withV := hw ▸ List.mem_cons_self
      have hf_mem : f ∈ eqs := (List.mem_filter.mp hfm).1
      have hf_v : f.vec v = true := (List.mem_filter.mp hfm).2
      have hrest_mem : ∀ e ∈ rest, e ∈ eqs ∧ e.vec v = true := fun e he =>
        List.mem_filter.mp (hw ▸ List.mem_cons_of_mem _ he)
      have hsp : splitOnPivot v eqs = some (f, B) := by
        dsimp only [splitOnPivot]
        have hw' : eqs.filter (fun e => e.vec v) = f :: rest := hw
        rw [hw']
      refine ⟨f, B, hsp, hf_v, ?_, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.mp he with h1 | h2
        · have hfalse := (List.mem_filter.mp h1).2
          simpa using hfalse
        · obtain ⟨e₀, he0, rfl⟩ := List.mem_map.mp h2
          dsimp only [LinLit.add, f2Add]
          rw [(hrest_mem e₀ he0).2, hf_v]; rfl
      · dsimp only [B]; rw [List.length_append, List.length_map]
        rw [hw, List.length_cons] at hsplit; omega
      · intro w hw0
        refine ⟨hw0 f hf_mem, fun e he => ?_⟩
        rcases List.mem_append.mp he with h1 | h2
        · exact hw0 e (List.mem_filter.mp h1).1
        · obtain ⟨e₀, he0, rfl⟩ := List.mem_map.mp h2
          dsimp only [LinLit.add, f2Add]
          rw [hw0 e₀ (hrest_mem e₀ he0).1, hw0 f hf_mem]; rfl
      · intro a
        constructor
        · intro ha
          refine ⟨ha f hf_mem, fun e he => ?_⟩
          rcases List.mem_append.mp he with h1 | h2
          · exact ha e (List.mem_filter.mp h1).1
          · obtain ⟨e₀, he0, rfl⟩ := List.mem_map.mp h2
            exact LinLit.eval_add_of_true (ha e₀ (hrest_mem e₀ he0).1) (ha f hf_mem)
        · rintro ⟨hf_a, hBa⟩ e he
          by_cases hev : e.vec v = true
          · have hem : e ∈ f :: rest := hw ▸ List.mem_filter.mpr ⟨he, hev⟩
            rcases List.mem_cons.mp hem with rfl | hrest
            · exact hf_a
            · have hadd := hBa (e.add f) (List.mem_append_right _ (List.mem_map.mpr ⟨e, hrest, rfl⟩))
              rwa [LinLit.eval_add_eq_of_true hf_a] at hadd
          · have hfb : (!e.vec v) = true := by
              cases hv : e.vec v with
              | false => rfl
              | true => exact absurd hv hev
            exact hBa e (List.mem_append_left _ (List.mem_filter.mpr ⟨he, hfb⟩))

end AffineMapAndPivot

/-! ## Section 2: Ordering Principle `Ordering_n` (`GOR '24` `Lem 3.5` & `Thm 3.6`) -/

section OrderingPrinciple

/-- Totality clause `x_{i, j} ∨ x_{j, i}` (`i ≠ j`) of `Ordering_n`. -/
def ordTotClause (n : Nat) (i j : Fin n) : Clause (n * n) :=
  [⟨gtVar n i j, true⟩, ⟨gtVar n j i, true⟩]

/-- All totality clauses `{x_{i, j} ∨ x_{j, i} : i ≠ j}` of `Ordering_n`. -/
def ordTotClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i ≠ j)).map fun j => ordTotClause n i j

/-- Non-minimality clause `NM_i := ⋁_{j ≠ i} x_{j, i}` asserting `i` has a predecessor. -/
def ordNoMinClause (n : Nat) (i : Fin n) : Clause (n * n) :=
  ((List.finRange n).filter fun j => decide (j ≠ i)).map fun j => ⟨gtVar n j i, true⟩

/-- All non-minimality clauses `{NM_i : i < n}` of `Ordering_n`. -/
def ordNoMinClauses (n : Nat) : CNF (n * n) :=
  (List.finRange n).map (ordNoMinClause n)

/-- Proper strict-total-order axioms `ORDER_n` (asymmetry, totality, transitivity). -/
def orderAxiomsCNF (n : Nat) : CNF (n * n) :=
  gtAsymClauses n ++ ordTotClauses n ++ gtTransClauses n

/-- Full `Ordering_n` CNF formula (`ORDER_n` together with non-minimality axioms `{NM_i}`). -/
def orderingCNF (n : Nat) : CNF (n * n) :=
  orderAxiomsCNF n ++ ordNoMinClauses n

private theorem ordNoMinClause_not_mem_orderAxioms {n : Nat} (i : Fin n) :
    ordNoMinClause n i ∉ orderAxiomsCNF n := by
  intro hm
  have hcol : ∀ l ∈ ordNoMinClause n i, (decodeGtVar n l.var).2 = i ∧ l.sign = true := by
    intro l hl
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨by simp [decodeGtVar_gtVar], rfl⟩
  rcases List.mem_append.mp hm with h12 | h3
  · rcases List.mem_append.mp h12 with h1 | h2
    · obtain ⟨a, _, hm1⟩ := List.mem_flatMap.mp h1
      obtain ⟨b, _, heq⟩ := List.mem_map.mp hm1
      have hbad : (⟨gtVar n a b, false⟩ : Lit (n * n)) ∈ ordNoMinClause n i := by
        rw [← heq]; exact List.mem_cons_self
      exact Bool.false_ne_true (hcol _ hbad).2
    · obtain ⟨a, _, hm2⟩ := List.mem_flatMap.mp h2
      obtain ⟨b, hbf, heq⟩ := List.mem_map.mp hm2
      have hab : a ≠ b := of_decide_eq_true (List.mem_filter.mp hbf).2
      have hbad1 : (⟨gtVar n a b, true⟩ : Lit (n * n)) ∈ ordNoMinClause n i := by
        rw [← heq]; exact List.mem_cons_self
      have hbad2 : (⟨gtVar n b a, true⟩ : Lit (n * n)) ∈ ordNoMinClause n i := by
        rw [← heq]; exact List.mem_cons_of_mem _ List.mem_cons_self
      have hb : b = i := by simpa [decodeGtVar_gtVar] using (hcol _ hbad1).1
      have ha : a = i := by simpa [decodeGtVar_gtVar] using (hcol _ hbad2).1
      exact hab (ha.trans hb.symm)
  · obtain ⟨a, _, hm3⟩ := List.mem_flatMap.mp h3
    obtain ⟨b, _, hm3'⟩ := List.mem_flatMap.mp hm3
    obtain ⟨c, _, heq⟩ := List.mem_map.mp hm3'
    have hbad : (⟨gtVar n a b, false⟩ : Lit (n * n)) ∈ ordNoMinClause n i := by
      rw [← heq]; exact List.mem_cons_self
    exact Bool.false_ne_true (hcol _ hbad).2

/-- Exact semantic characterization of `ORDER_n`-proper assignments (`IsFProper (orderAxiomsCNF n) σ`). -/
theorem orderAxiomsCNF_proper_iff (n : Nat) (σ : F2Vec (n * n)) :
    IsFProper (orderAxiomsCNF n) σ ↔
      (∀ (i j : Fin n), i ≠ j →
        (σ (gtVar n i j) = true ↔ σ (gtVar n j i) = false)) ∧
      (∀ (i j k : Fin n), i ≠ j → j ≠ k → i ≠ k →
        σ (gtVar n i j) = true → σ (gtVar n j k) = true → σ (gtVar n i k) = true) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro i j hij
      have hasym : gtAsymClause n i j ∈ orderAxiomsCNF n := by
        refine List.mem_append_left _ (List.mem_append_left _ ?_)
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij.symm⟩, rfl⟩⟩
      have htot : ordTotClause n i j ∈ orderAxiomsCNF n := by
        refine List.mem_append_left _ (List.mem_append_right _ ?_)
        exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij⟩, rfl⟩⟩
      have h1 := h _ hasym
      have h2 := h _ htot
      simp only [gtAsymClause, ordTotClause, Clause.eval_cons, Clause.eval_nil, Lit.eval,
        beq_true, beq_false, Bool.or_false, Bool.or_eq_true, Bool.not_eq_true'] at h1 h2
      constructor
      · intro hij_t
        rcases h1 with hf | hf
        · rw [hij_t] at hf; cases hf
        · exact hf
      · intro hji_f
        rcases h2 with ht | ht
        · exact ht
        · rw [hji_f] at ht; cases ht
    · intro i j k hij hjk hik h1 h2
      have htr : gtTransClause n i j k ∈ orderAxiomsCNF n := by
        refine List.mem_append_right _ ?_
        refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩
        refine List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hij.symm⟩, ?_⟩
        refine List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, ?_⟩, rfl⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hik.symm, hjk.symm⟩
      have htrv := h _ htr
      simp only [gtTransClause, Clause.eval_cons, Clause.eval_nil, Lit.eval, beq_true, beq_false,
        Bool.or_false, Bool.or_eq_true, Bool.not_eq_true'] at htrv
      rcases htrv with hf | hf | ht
      · rw [h1] at hf; cases hf
      · rw [h2] at hf; cases hf
      · exact ht
  · rintro ⟨hasymTot, htrans⟩ C hC
    rcases List.mem_append.mp hC with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨i, _, hm1⟩ := List.mem_flatMap.mp h1
        obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hm1
        have hij : i ≠ j := (of_decide_eq_true (List.mem_filter.mp hjf).2).symm
        simp only [gtAsymClause, Clause.eval_cons, Clause.eval_nil, Lit.eval, beq_false,
          Bool.or_false, Bool.or_eq_true, Bool.not_eq_true']
        cases hval : σ (gtVar n i j) with
        | false => exact Or.inl rfl
        | true => exact Or.inr ((hasymTot i j hij).mp hval)
      · obtain ⟨i, _, hm2⟩ := List.mem_flatMap.mp h2
        obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hm2
        have hij : i ≠ j := of_decide_eq_true (List.mem_filter.mp hjf).2
        simp only [ordTotClause, Clause.eval_cons, Clause.eval_nil, Lit.eval, beq_true,
          Bool.or_false, Bool.or_eq_true]
        cases hval : σ (gtVar n j i) with
        | true => exact Or.inr rfl
        | false => exact Or.inl ((hasymTot i j hij).mpr hval)
    · obtain ⟨i, _, hm3⟩ := List.mem_flatMap.mp h3
      obtain ⟨j, hjf, hm3'⟩ := List.mem_flatMap.mp hm3
      obtain ⟨k, hkf, rfl⟩ := List.mem_map.mp hm3'
      have hij : i ≠ j := (of_decide_eq_true (List.mem_filter.mp hjf).2).symm
      obtain ⟨hki, hkj⟩ := Bool.and_eq_true_iff.mp (List.mem_filter.mp hkf).2
      have hik : i ≠ k := (of_decide_eq_true hki).symm
      have hjk : j ≠ k := (of_decide_eq_true hkj).symm
      simp only [gtTransClause, Clause.eval_cons, Clause.eval_nil, Lit.eval, beq_true, beq_false,
        Bool.or_false, Bool.or_eq_true, Bool.not_eq_true']
      cases h1 : σ (gtVar n i j) with
      | false => exact Or.inl rfl
      | true =>
          cases h2 : σ (gtVar n j k) with
          | false => exact Or.inr (Or.inl rfl)
          | true => exact Or.inr (Or.inr (htrans i j k hij hjk hik h1 h2))

/-- In-degree of element `i` under an `ORDER_n`-proper assignment `σ`. -/
def orderInDeg (n : Nat) (σ : F2Vec (n * n)) (i : Fin n) : Nat :=
  ((List.finRange n).filter fun j => decide (j ≠ i) && σ (gtVar n j i)).length

/-- Exact order-reflection property of `orderInDeg`: for `i ≠ j`, `x_{i, j} = true ↔ inDeg i < inDeg j`. -/
theorem orderInDeg_lt_iff {n : Nat} {σ : F2Vec (n * n)} (hσ : IsFProper (orderAxiomsCNF n) σ)
    {i j : Fin n} (hne : i ≠ j) :
    σ (gtVar n i j) = true ↔ orderInDeg n σ i < orderInDeg n σ j := by
  have hp := (orderAxiomsCNF_proper_iff n σ).mp hσ
  have himp : ∀ a b : Fin n, a ≠ b → σ (gtVar n a b) = true →
      orderInDeg n σ a < orderInDeg n σ b := by
    intro a b hab htrue
    let la := (List.finRange n).filter fun k => decide (k ≠ a) && σ (gtVar n k a)
    let lb := (List.finRange n).filter fun k => decide (k ≠ b) && σ (gtVar n k b)
    have ha_nin : a ∉ la := fun hm => by
      have := (List.mem_filter.mp hm).2
      simp at this
    have hsub : ∀ k ∈ a :: la, k ∈ lb := by
      intro k hk
      rcases List.mem_cons.mp hk with hka | hkla
      · rw [hka]
        exact List.mem_filter.mpr ⟨List.mem_finRange a, Bool.and_eq_true_iff.mpr ⟨decide_eq_true hab, htrue⟩⟩
      · have hkp := Bool.and_eq_true_iff.mp (List.mem_filter.mp hkla).2
        have hka : k ≠ a := of_decide_eq_true hkp.1
        have hkσ : σ (gtVar n k a) = true := hkp.2
        have hkb : k ≠ b := fun heq => by
          subst heq
          have hb_f := (hp.1 a k hab).mp htrue
          rw [hkσ] at hb_f; cases hb_f
        exact List.mem_filter.mpr ⟨List.mem_finRange k,
          Bool.and_eq_true_iff.mpr ⟨decide_eq_true hkb, hp.2 k a b hka hab hkb hkσ htrue⟩⟩
    have hnd : (a :: la).Nodup := List.nodup_cons.mpr ⟨ha_nin, (List.nodup_finRange n).filter _⟩
    have hlen := PigeonholeTreeResolution.nodup_length_le_of_subset (a :: la) lb hnd hsub
    simpa [orderInDeg, la, lb] using hlen
  constructor
  · exact himp i j hne
  · intro hlt
    cases hij : σ (gtVar n i j) with
    | true => rfl
    | false =>
        exfalso
        have hji : σ (gtVar n j i) = true := (hp.1 j i hne.symm).mpr hij
        have hgt := himp j i hne.symm hji
        omega

/-- `orderInDeg n σ` is injective on `Fin n` for every `ORDER_n`-proper `σ`. -/
theorem orderInDeg_inj {n : Nat} {σ : F2Vec (n * n)} (hσ : IsFProper (orderAxiomsCNF n) σ) :
    Function.Injective (orderInDeg n σ) := by
  intro i j heq
  by_contra hne
  have hp := ((orderAxiomsCNF_proper_iff n σ).mp hσ).1 i j hne
  cases hij : σ (gtVar n i j) with
  | true => have := (orderInDeg_lt_iff hσ hne).mp hij; omega
  | false =>
      have hji : σ (gtVar n j i) = true :=
        (((orderAxiomsCNF_proper_iff n σ).mp hσ).1 j i (Ne.symm hne)).mpr hij
      have := (orderInDeg_lt_iff hσ (Ne.symm hne)).mp hji; omega

/-- Dense rank compression mapping any injective `rk : Fin n → Nat` to an order-preserving
bijection `Fin n ≃ Fin n`. -/
noncomputable def rankEquiv {n : Nat} (rk : Fin n → Nat) (hinj : Function.Injective rk) : Fin n ≃ Fin n :=
  let toIdx : Fin n → Fin n := fun x =>
    ⟨((List.finRange n).filter fun y => decide (rk y < rk x)).length, by
      let flt := (List.finRange n).filter fun y => decide (rk y < rk x)
      have hx_nin : x ∉ flt := fun hm => by
        have := of_decide_eq_true (List.mem_filter.mp hm).2
        exact Nat.lt_irrefl _ this
      have hnd : (x :: flt).Nodup := List.nodup_cons.mpr ⟨hx_nin, (List.nodup_finRange n).filter _⟩
      have hsub : ∀ y ∈ x :: flt, y ∈ List.finRange n := fun y _ => List.mem_finRange y
      have hlen := PigeonholeTreeResolution.nodup_length_le_of_subset (x :: flt) (List.finRange n) hnd hsub
      simp only [List.length_cons, List.length_finRange] at hlen
      dsimp only [flt] at hlen
      omega⟩
  have hmono : ∀ x y : Fin n, rk x < rk y → (toIdx x).val < (toIdx y).val := by
    intro x y hxy
    let fx := (List.finRange n).filter fun z => decide (rk z < rk x)
    let fy := (List.finRange n).filter fun z => decide (rk z < rk y)
    have hx_nin : x ∉ fx := fun hm => Nat.lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp hm).2)
    have hsub : ∀ z ∈ x :: fx, z ∈ fy := by
      intro z hz
      rcases List.mem_cons.mp hz with hzx | hzx
      · rw [hzx]
        exact List.mem_filter.mpr ⟨List.mem_finRange x, decide_eq_true hxy⟩
      · have hlt := of_decide_eq_true (List.mem_filter.mp hzx).2
        exact List.mem_filter.mpr ⟨List.mem_finRange z, decide_eq_true (lt_trans hlt hxy)⟩
    have hnd : (x :: fx).Nodup := List.nodup_cons.mpr ⟨hx_nin, (List.nodup_finRange n).filter _⟩
    have hlen := PigeonholeTreeResolution.nodup_length_le_of_subset (x :: fx) fy hnd hsub
    simpa [toIdx, fx, fy] using hlen
  have htoIdx_inj : Function.Injective toIdx := by
    intro x y heq
    by_contra hne
    have hrk : rk x ≠ rk y := fun h => hne (hinj h)
    rcases Nat.lt_or_gt_of_ne hrk with hlt | hgt
    · have := hmono x y hlt; rw [heq] at this; exact Nat.lt_irrefl _ this
    · have := hmono y x hgt; rw [heq] at this; exact Nat.lt_irrefl _ this
  Equiv.ofBijective toIdx ((Fintype.bijective_iff_injective_and_card toIdx).mpr ⟨htoIdx_inj, rfl⟩)

/-- Exact order preservation of `rankEquiv`. -/
theorem rankEquiv_lt_iff {n : Nat} {rk : Fin n → Nat} (hinj : Function.Injective rk)
    (x y : Fin n) : ((rankEquiv rk hinj) x).val < ((rankEquiv rk hinj) y).val ↔ rk x < rk y := by
  have hmono : ∀ a b : Fin n, rk a < rk b → ((rankEquiv rk hinj) a).val < ((rankEquiv rk hinj) b).val := by
    intro a b hab
    let fx := (List.finRange n).filter fun z => decide (rk z < rk a)
    let fy := (List.finRange n).filter fun z => decide (rk z < rk b)
    have ha_nin : a ∉ fx := fun hm => Nat.lt_irrefl _ (of_decide_eq_true (List.mem_filter.mp hm).2)
    have hsub : ∀ z ∈ a :: fx, z ∈ fy := by
      intro z hz
      rcases List.mem_cons.mp hz with hza | hza
      · rw [hza]
        exact List.mem_filter.mpr ⟨List.mem_finRange a, decide_eq_true hab⟩
      · exact List.mem_filter.mpr ⟨List.mem_finRange z,
          decide_eq_true (lt_trans (of_decide_eq_true (List.mem_filter.mp hza).2) hab)⟩
    have hnd : (a :: fx).Nodup := List.nodup_cons.mpr ⟨ha_nin, (List.nodup_finRange n).filter _⟩
    have hlen := PigeonholeTreeResolution.nodup_length_le_of_subset (a :: fx) fy hnd hsub
    change fx.length + 1 ≤ fy.length
    exact hlen
  constructor
  · intro hlt
    by_contra hge
    have hle : rk y ≤ rk x := Nat.le_of_not_lt hge
    rcases Nat.eq_or_lt_of_le hle with heq | hgt
    · have hxy : y = x := hinj heq; subst hxy; exact Nat.lt_irrefl _ hlt
    · have := hmono y x hgt; omega
  · exact hmono x y

/-- Construct an `ORDER_n`-proper assignment `F2Vec (n * n)` from diagonal values `diag` and an
injective ranking `rk : Fin n → Nat`. -/
def orderVec (n : Nat) (diag : Fin n → Bool) (rk : Fin n → Nat) : F2Vec (n * n) :=
  fun v =>
    let p := decodeGtVar n v
    if p.1 = p.2 then diag p.1 else decide (rk p.1 < rk p.2)

/-- `orderVec n diag rk` is always `ORDER_n`-proper when `rk` is injective. -/
theorem orderVec_proper {n : Nat} (diag : Fin n → Bool) {rk : Fin n → Nat}
    (hinj : Function.Injective rk) :
    IsFProper (orderAxiomsCNF n) (orderVec n diag rk) := by
  refine (orderAxiomsCNF_proper_iff n _).mpr ⟨?_, ?_⟩
  · intro i j hij
    have hji : j ≠ i := hij.symm
    have hne : rk i ≠ rk j := fun h => hij (hinj h)
    simp only [orderVec, decodeGtVar_gtVar, hij, hji, ↓reduceIte, decide_eq_true_eq, decide_eq_false_iff_not]
    omega
  · intro i j k hij hjk hik
    simp only [orderVec, decodeGtVar_gtVar, hij, hjk, hik, ↓reduceIte, decide_eq_true_eq]
    exact lt_trans

/-- Non-minimality evaluation on `orderVec`: `NM_i` holds iff some `j ≠ i` precedes `i`. -/
theorem orderVec_eval_noMin_iff {n : Nat} (diag : Fin n → Bool) {rk : Fin n → Nat}
    (_hinj : Function.Injective rk) (i : Fin n) :
    (ordNoMinClause n i).eval (orderVec n diag rk) = true ↔ ∃ j : Fin n, j ≠ i ∧ rk j < rk i := by
  refine (Clause.eval_eq_true_iff _ _).trans ?_
  constructor
  · rintro ⟨l, hl, hla⟩
    obtain ⟨j, hjf, rfl⟩ := List.mem_map.mp hl
    have hjne : j ≠ i := of_decide_eq_true (List.mem_filter.mp hjf).2
    simp only [Lit.eval, orderVec, decodeGtVar_gtVar, hjne, ↓reduceIte, beq_true,
      decide_eq_true_eq] at hla
    exact ⟨j, hjne, hla⟩
  · rintro ⟨j, hjne, hrk⟩
    refine ⟨⟨gtVar n j i, true⟩,
      List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_finRange j, decide_eq_true hjne⟩, rfl⟩, ?_⟩
    simp [Lit.eval, orderVec, decodeGtVar_gtVar, hjne, hrk]

private def upperTriPairs (n : Nat) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i.val < j.val)).map fun j => (i, j)

private theorem mem_upperTriPairs_iff {n : Nat} (i j : Fin n) :
    (i, j) ∈ upperTriPairs n ↔ i.val < j.val := by
  dsimp only [upperTriPairs]
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨i', ⟨j', hlt, heq⟩⟩
    injection heq with hi hj; subst hi; subst hj; exact hlt
  · intro hlt
    exact ⟨i, j, hlt, rfl⟩

private theorem list_max_nat_mem {α : Type} (key : α → Nat) :
    ∀ (l : List α), l ≠ [] →
      ∃ x ∈ l, ∀ y ∈ l, key y ≤ key x
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun y hy => by
      rcases List.mem_singleton.mp hy with rfl; exact le_rfl⟩
  | a :: b :: rest, _ => by
      obtain ⟨x, hx, hmax⟩ := list_max_nat_mem key (b :: rest) (List.cons_ne_nil _ _)
      by_cases hax : key x ≤ key a
      · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · exact le_trans (hmax y hy') hax
      · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hmax y hy'

private theorem list_min_nat_mem {α : Type} (key : α → Nat) :
    ∀ (l : List α), l ≠ [] →
      ∃ x ∈ l, ∀ y ∈ l, key x ≤ key y
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self, fun y hy => by
      rcases List.mem_singleton.mp hy with rfl; exact le_rfl⟩
  | a :: b :: rest, _ => by
      obtain ⟨x, hx, hmin⟩ := list_min_nat_mem key (b :: rest) (List.cons_ne_nil _ _)
      by_cases hax : key a ≤ key x
      · refine ⟨a, List.mem_cons_self, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact le_rfl
        · exact le_trans hax (hmin y hy')
      · refine ⟨x, List.mem_cons_of_mem _ hx, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · omega
        · exact hmin y hy'

private def glueOrd (n : Nat) (i j : Fin (n + 1)) (hij : i.val < j.val)
    (k : Fin (n + 1)) : Fin n :=
  if hkj : k.val < j.val then ⟨k.val, by have := j.isLt; omega⟩
  else if hkeq : k = j then ⟨i.val, by have := j.isLt; omega⟩
  else ⟨k.val - 1, by have := k.isLt; omega⟩

private theorem glueOrd_zero {n : Nat} {i j : Fin (n + 1)} (hij : i.val < j.val)
    (h0n : 0 < n) : glueOrd n i j hij ⟨0, by omega⟩ = ⟨0, h0n⟩ := by
  have hjpos : 0 < j.val := by omega
  simp [glueOrd, hjpos]

private theorem glueOrd_val_lt {n : Nat} {i j k : Fin (n + 1)} (hij : i.val < j.val)
    (h : k.val < j.val) : (glueOrd n i j hij k).val = k.val := by
  simp [glueOrd, h]

private theorem glueOrd_val_eq {n : Nat} {i j : Fin (n + 1)} (hij : i.val < j.val) :
    (glueOrd n i j hij j).val = i.val := by
  simp [glueOrd]

private theorem glueOrd_val_gt {n : Nat} {i j k : Fin (n + 1)} (hij : i.val < j.val)
    (h : j.val < k.val) : (glueOrd n i j hij k).val = k.val - 1 := by
  have h1 : ¬ k.val < j.val := by omega
  have h2 : k ≠ j := fun heq => by subst heq; omega
  simp [glueOrd, h1, h2]

private theorem glueOrd_ne_of_ne_pair {n : Nat} {i j : Fin (n + 1)} (hij : i.val < j.val)
    {a b : Fin (n + 1)} (hab : a.val < b.val) (hne : (a, b) ≠ (i, j)) :
    glueOrd n i j hij a ≠ glueOrd n i j hij b := by
  intro heq
  have hv := congrArg Fin.val heq
  rcases Nat.lt_trichotomy a.val j.val with ha | ha | ha <;>
    rcases Nat.lt_trichotomy b.val j.val with hb | hb | hb
  · rw [glueOrd_val_lt hij ha, glueOrd_val_lt hij hb] at hv; omega
  · have hbe : b = j := Fin.ext hb
    subst hbe
    rw [glueOrd_val_lt hij ha, glueOrd_val_eq hij] at hv
    exact hne (Prod.ext (Fin.ext hv) rfl)
  · rw [glueOrd_val_lt hij ha, glueOrd_val_gt hij hb] at hv; omega
  · omega
  · omega
  · have hae : a = j := Fin.ext ha
    subst hae
    rw [glueOrd_val_eq hij, glueOrd_val_gt hij hb] at hv; omega
  · omega
  · omega
  · rw [glueOrd_val_gt hij ha, glueOrd_val_gt hij hb] at hv; omega

private theorem glueOrd_lt_of_clean {n : Nat} {i j : Fin (n + 1)} (hij : i.val < j.val)
    {a b : Fin (n + 1)} (hab : a.val < b.val) (hclean : ¬ (i.val ≤ a.val ∧ b.val ≤ j.val)) :
    (glueOrd n i j hij a).val < (glueOrd n i j hij b).val := by
  rcases Nat.lt_trichotomy a.val j.val with ha | ha | ha <;>
    rcases Nat.lt_trichotomy b.val j.val with hb | hb | hb
  · rw [glueOrd_val_lt hij ha, glueOrd_val_lt hij hb]; exact hab
  · have hbe : b = j := Fin.ext hb
    subst hbe
    rw [glueOrd_val_lt hij ha, glueOrd_val_eq hij]; omega
  · rw [glueOrd_val_lt hij ha, glueOrd_val_gt hij hb]; omega
  · omega
  · omega
  · have hae : a = j := Fin.ext ha
    subst hae
    rw [glueOrd_val_eq hij, glueOrd_val_gt hij hb]; omega
  · omega
  · omega
  · rw [glueOrd_val_gt hij ha, glueOrd_val_gt hij hb]; omega

private theorem f2Dot_add_right_local {N : Nat} (a b c : F2Vec N) :
    f2Dot a (f2Add b c) = xor (f2Dot a b) (f2Dot a c) := by
  dsimp only [f2Dot, f2Add]
  induction List.finRange N with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.foldr_cons, ih]
      cases a x <;> cases b x <;> cases c x <;>
        cases (xs.foldr (fun i acc => xor (a i && b i) acc) false) <;>
        cases (xs.foldr (fun i acc => xor (a i && c i) acc) false) <;> rfl

private theorem f2Dot_flip_one {N : Nat} {v : Fin N} (f : LinLit N) (hf : f.vec v = true)
    {a b : F2Vec N} (hv_a : a v = true) (hv_b : b v = false)
    (heq : ∀ w : Fin N, w ≠ v → f.vec w = true → a w = b w) :
    f.eval a = !(f.eval b) := by
  have hcongr : f2Dot f.vec a = f2Dot f.vec (f2Add b (f2Unit N v)) := by
    refine f2Dot_congr_on_supp fun w hfw => ?_
    by_cases hw : w = v
    · subst hw; simp [f2Add, f2Unit, hv_a, hv_b]
    · simp [f2Add, f2Unit, heq w hw hfw, hw]
  dsimp only [LinLit.eval]
  rw [hcongr, f2Dot_add_right_local, f2Dot_unit_right, hf]
  cases f2Dot f.vec b <;> cases f.rhs <;> rfl

private theorem f2Dot_congr_eq {N : Nat} (v_eq : LinLit N) {a b : F2Vec N}
    (h : ∀ w : Fin N, v_eq.vec w = true → a w = b w) :
    v_eq.eval a = v_eq.eval b := by
  dsimp only [LinLit.eval]
  congr 1
  exact f2Dot_congr_on_supp h

private theorem order_core : ∀ (n : Nat) (hn : 2 ≤ n)
    (eqs : List (LinLit (n * n))),
      eqs.length < n - 2 ∨ n = 2 ∧ eqs = [] →
      (∀ e ∈ eqs, ∀ (i j : Fin n), j.val ≤ i.val → e.vec (gtVar n i j) = false) →
      (∀ e ∈ eqs, e.eval (fun v => let p := decodeGtVar n v; decide (p.1.val < p.2.val)) = true) →
      ∃ rk : Fin n → Nat, Function.Injective rk ∧
        (∃ j : Fin n, j.val ≠ 0 ∧ rk j < rk ⟨0, by omega⟩) ∧
        ∀ e ∈ eqs, e.eval (fun v => let p := decodeGtVar n v; decide (rk p.1 < rk p.2)) = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn eqs hbound hupper hσ0
      by_cases hn2 : n = 2
      · subst hn2
        have hnil : eqs = [] := by
          rcases hbound with hlt | ⟨_, he⟩
          · simp at hlt
          · exact he
        subst hnil
        refine ⟨fun i => 1 - i.val, ?_, ?_, fun _ h => by cases h⟩
        · intro a b hab
          have ha := a.isLt; have hb := b.isLt
          dsimp only at hab
          exact Fin.ext (by omega)
        · exact ⟨⟨1, by omega⟩, by dsimp; omega, by dsimp; omega⟩
      · have hn3 : 3 ≤ n := by omega
        have hlt_len : eqs.length < n - 2 := by
          rcases hbound with hlt | ⟨h2, _⟩
          · exact hlt
          · exact absurd h2 hn2
        let σ₀ : F2Vec (n * n) := fun v => let p := decodeGtVar n v; decide (p.1.val < p.2.val)
        let activePairs := (upperTriPairs n).filter fun pr =>
          eqs.any fun e => e.vec (gtVar n pr.1 pr.2)
        by_cases hact : activePairs = []
        · have hall0 : ∀ e ∈ eqs, e.vec = f2Zero (n * n) := fun e he => by
            funext v
            let p := decodeGtVar n v
            have hv : v = gtVar n p.1 p.2 := (gtVar_decodeGtVar n v).symm
            rw [hv]
            by_cases hlt : p.1.val < p.2.val
            · by_contra hnt
              have hmem : (p.1, p.2) ∈ activePairs := List.mem_filter.mpr
                ⟨(mem_upperTriPairs_iff p.1 p.2).mpr hlt,
                 List.any_eq_true.mpr ⟨e, he, Bool.eq_true_of_not_eq_false hnt⟩⟩
              rw [hact] at hmem; cases hmem
            · exact hupper e he p.1 p.2 (Nat.le_of_not_lt hlt)
          refine ⟨fun i => n - 1 - i.val, ?_, ?_, fun e he => ?_⟩
          · intro a b hab
            have ha := a.isLt; have hb := b.isLt
            dsimp only at hab
            exact Fin.ext (by omega)
          · refine ⟨⟨1, by omega⟩, by dsimp; omega, ?_⟩
            dsimp only
            omega
          · have h0 := hσ0 e he
            dsimp only [LinLit.eval] at h0 ⊢
            rw [hall0 e he, f2Dot_zero_left] at h0 ⊢
            exact h0
        · obtain ⟨pr0, hpr0_mem, hmaxI⟩ := list_max_nat_mem (fun pr : Fin n × Fin n => pr.1.val) activePairs hact
          let i := pr0.1
          let rowPairs := activePairs.filter fun pr => decide (pr.1 = i)
          have hrow_ne : rowPairs ≠ [] := fun hem => by
            have hm : pr0 ∈ rowPairs := List.mem_filter.mpr ⟨hpr0_mem, decide_eq_true rfl⟩
            rw [hem] at hm; cases hm
          obtain ⟨pr1, hpr1_mem, hminJ⟩ := list_min_nat_mem (fun pr : Fin n × Fin n => pr.2.val) rowPairs hrow_ne
          have hpr1_act : pr1 ∈ activePairs := (List.mem_filter.mp hpr1_mem).1
          have hpr1_i : pr1.1 = i := of_decide_eq_true (List.mem_filter.mp hpr1_mem).2
          let j := pr1.2
          have hij : i.val < j.val := by
            have h := (mem_upperTriPairs_iff pr1.1 pr1.2).mp (List.mem_filter.mp hpr1_act).1
            rwa [hpr1_i] at h
          have happ_ij : eqs.any (fun e => e.vec (gtVar n i j)) = true := by
            have h := (List.mem_filter.mp hpr1_act).2
            rwa [← hpr1_i]
          have hno_between : ∀ (u w : Fin n), u.val < w.val → i.val ≤ u.val → w.val ≤ j.val →
              (u, w) ≠ (i, j) → ∀ e ∈ eqs, e.vec (gtVar n u w) = false := by
            intro u w huw hiu hwj hne e he
            by_contra hnt
            have huw_act : (u, w) ∈ activePairs := List.mem_filter.mpr
              ⟨(mem_upperTriPairs_iff u w).mpr huw,
               List.any_eq_true.mpr ⟨e, he, Bool.eq_true_of_not_eq_false hnt⟩⟩
            have hle_i : u.val ≤ i.val := hmaxI (u, w) huw_act
            have hui : u = i := Fin.ext (le_antisymm hle_i hiu)
            have huw_row : (u, w) ∈ rowPairs := List.mem_filter.mpr ⟨huw_act, decide_eq_true hui⟩
            have hle_j : j.val ≤ w.val := hminJ (u, w) huw_row
            have hwj_eq : w = j := Fin.ext (le_antisymm hwj hle_j)
            exact hne (Prod.ext hui hwj_eq)
          by_cases hi0 : i.val = 0
          · -- `i = 0`: only `x_{0, k}` (`k ≥ 1`, `n - 1` variables) appear in `eqs`.
            have hrow0 : ∀ e ∈ eqs, ∀ (u w : Fin n), u.val ≠ 0 → e.vec (gtVar n u w) = false := by
              intro e he u w hu0
              by_cases huw : u.val < w.val
              · by_contra hnt
                have huw_act : (u, w) ∈ activePairs := List.mem_filter.mpr
                  ⟨(mem_upperTriPairs_iff u w).mpr huw,
                   List.any_eq_true.mpr ⟨e, he, Bool.eq_true_of_not_eq_false hnt⟩⟩
                have := hmaxI (u, w) huw_act
                dsimp only [i] at this
                omega
              · exact hupper e he u w (Nat.le_of_not_lt huw)
            let zeroFin : Fin n := ⟨0, by omega⟩
            let posFin : List (Fin n) := (List.finRange n).filter (fun k => decide (1 ≤ k.val))
            let coords0 : List (Fin (n * n)) := posFin.map (gtVar n zeroFin)
            have hnd_pos : posFin.Nodup := (List.nodup_finRange n).filter _
            have hnd0 : coords0.Nodup := hnd_pos.map fun k₁ k₂ heq => (gtVar_injective heq).2
            have hlen_pos : posFin.length = n - 1 := by
              have hsplit : ((List.finRange n).filter (fun k : Fin n => decide (k.val = 0))).length +
                  posFin.length = n := by
                have := List.length_finRange (n := n)
                suffices h : ∀ l : List (Fin n),
                    (l.filter fun k => decide (k.val = 0)).length +
                    (l.filter fun k => decide (1 ≤ k.val)).length = l.length by
                  simpa [posFin, this] using h (List.finRange n)
                intro l
                induction l with
                | nil => rfl
                | cons x xs ihx =>
                    simp only [List.filter_cons, List.length_cons]
                    by_cases hx0 : x.val = 0
                    · simp only [hx0, decide_true, ↓reduceIte, show ¬ (1 ≤ 0) by omega,
                        decide_false, Bool.false_eq_true, List.length_cons]; omega
                    · have h1x : 1 ≤ x.val := by omega
                      simp only [hx0, decide_false, Bool.false_eq_true, ↓reduceIte,
                        decide_eq_true h1x, List.length_cons]; omega
              have h0len : ((List.finRange n).filter (fun k : Fin n => decide (k.val = 0))).length = 1 := by
                have hperm : ((List.finRange n).filter (fun k : Fin n => decide (k.val = 0))).Perm [zeroFin] := by
                  refine (List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (List.nodup_singleton _)).mpr
                    fun k => ?_
                  simp only [List.mem_filter, List.mem_finRange, decide_eq_true_eq, true_and, List.mem_singleton]
                  exact ⟨fun hk => Fin.ext hk, fun hk => by subst hk; rfl⟩
                rw [hperm.length_eq, List.length_singleton]
              omega
            have hlen0 : eqs.length < coords0.length := by
              have hcl : coords0.length = n - 1 := by simp [coords0, hlen_pos]
              omega
            obtain ⟨h, ⟨v₀, hv₀_mem, hv₀_true⟩, hout, hker⟩ :=
              f2_exists_nonzero_supported_hom_of_lt coords0 hnd0 (eqs.map LinLit.vec) (by simpa using hlen0)
            let τ₀ : F2Vec (n * n) := f2Add σ₀ h
            have hτ0_sat : ∀ e ∈ eqs, e.eval τ₀ = true := fun e he => by
              have hdot : f2Dot e.vec h = false := hker e.vec (List.mem_map.mpr ⟨e, he, rfl⟩)
              have h0 := hσ0 e he
              dsimp only [LinLit.eval, τ₀] at h0 ⊢
              rw [f2Dot_add_right_local, hdot, Bool.xor_false]; exact h0
            let beforeZero : Fin n → Bool := fun x => decide (1 ≤ x.val) && !τ₀ (gtVar n zeroFin x)
            let rk : Fin n → Nat := fun x =>
              if x.val = 0 then n else if beforeZero x then x.val else n + 1 + x.val
            have hinj : Function.Injective rk := by
              intro a b heq
              dsimp only [rk] at heq
              by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
              · exact Fin.ext (ha0.trans hb0.symm)
              · simp only [ha0, hb0, ↓reduceIte] at heq
                split_ifs at heq <;> omega
              · simp only [ha0, hb0, ↓reduceIte] at heq
                split_ifs at heq <;> omega
              · simp only [ha0, hb0, ↓reduceIte] at heq
                split_ifs at heq <;> exact Fin.ext (by omega)
            obtain ⟨k₀, hk0_pos, hk0_eq⟩ := List.mem_map.mp hv₀_mem
            have hk0_ge1 : 1 ≤ k₀.val := of_decide_eq_true (List.mem_filter.mp hk0_pos).2
            have hk0_bef : beforeZero k₀ = true := by
              have hσk : σ₀ (gtVar n zeroFin k₀) = true := by
                simp only [σ₀, decodeGtVar_gtVar, decide_eq_true_eq]
                exact hk0_ge1
              have hτk : τ₀ (gtVar n zeroFin k₀) = false := by
                simp [τ₀, f2Add, hk0_eq ▸ hv₀_true, hσk]
              simp [beforeZero, hk0_ge1, hτk]
            refine ⟨rk, hinj, ⟨k₀, by omega, by simp [rk, show k₀.val ≠ 0 by omega, hk0_bef]⟩, fun e he => ?_⟩
            rw [← hτ0_sat e he]
            refine f2Dot_congr_eq e fun v hv => ?_
            let p := decodeGtVar n v
            have hv' : v = gtVar n p.1 p.2 := (gtVar_decodeGtVar n v).symm
            rw [hv'] at hv ⊢
            have hp0 : p.1.val = 0 := by
              by_contra hnz
              have hbad := hrow0 e he p.1 p.2 hnz
              rw [hv] at hbad; cases hbad
            have hp_lt : p.1.val < p.2.val := by
              by_contra hge
              have hbad := hupper e he p.1 p.2 (Nat.le_of_not_lt hge)
              rw [hv] at hbad; cases hbad
            have hp1_eq : p.1 = zeroFin := Fin.ext hp0
            have hp2_ge1 : 1 ≤ p.2.val := by omega
            dsimp only
            rw [decodeGtVar_gtVar]
            simp only [rk, hp0, ↓reduceIte, show p.2.val ≠ 0 by omega]
            rw [hp1_eq]
            by_cases hbef : beforeZero p.2 = true
            · have hτf : τ₀ (gtVar n zeroFin p.2) = false := by
                have := Bool.and_eq_true_iff.mp hbef
                simpa using this.2
              have hnlt : ¬ n < p.2.val := by omega
              simp [hbef, hτf, hnlt]
            · have hτt : τ₀ (gtVar n zeroFin p.2) = true := by
                cases hvt : τ₀ (gtVar n zeroFin p.2) with
                | true => rfl
                | false =>
                    exfalso; apply hbef
                    simp [beforeZero, hp2_ge1, hvt]
              have hlt_n : n < n + 1 + p.2.val := by omega
              simp [hbef, hτt, hlt_n]
          · -- `i ≥ 1`: glue `j ↦ i` after splitting on pivot `x_{i, j}`.
            have hin_lt : 3 ≤ n - 1 ∨ n - 1 = 2 := by omega
            have hn1 : 2 ≤ n - 1 := by omega
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            obtain ⟨f, B, _, hf_v, hBv, hBlen, hBzero, hsplit⟩ :=
              splitOnPivot_spec (gtVar (m + 1) i j) eqs happ_ij
            have hfB_upper : ∀ e ∈ f :: B, ∀ (u w : Fin (m + 1)), w.val ≤ u.val →
                e.vec (gtVar (m + 1) u w) = false := fun e he u w hwu => by
              rcases List.mem_cons.mp he with rfl | heB
              · exact (hBzero _ fun e₀ he0 => hupper e₀ he0 u w hwu).1
              · exact (hBzero _ fun e₀ he0 => hupper e₀ he0 u w hwu).2 e heB
            have hfB_betw : ∀ (u w : Fin (m + 1)), u.val < w.val → i.val ≤ u.val → w.val ≤ j.val →
                (u, w) ≠ (i, j) → ∀ e ∈ f :: B, e.vec (gtVar (m + 1) u w) = false :=
              fun u w huw hiu hwj hne e he => by
              rcases List.mem_cons.mp he with rfl | heB
              · exact (hBzero _ fun e₀ he0 => hno_between u w huw hiu hwj hne e₀ he0).1
              · exact (hBzero _ fun e₀ he0 => hno_between u w huw hiu hwj hne e₀ he0).2 e heB
            let rGlue : Fin ((m + 1) * (m + 1)) → Option (Fin (m * m)) × Bool := fun v =>
              let p := decodeGtVar (m + 1) v
              if p.1.val < p.2.val then
                (some (gtVar m (glueOrd m i j hij p.1) (glueOrd m i j hij p.2)), false)
              else (none, false)
            let B' := B.map (linLitAffineMap rGlue)
            have hB'_len : B'.length < m - 2 ∨ m = 2 ∧ B' = [] := by
              by_cases hm2 : m = 2
              · have hBl0 : B.length = 0 := by omega
                exact Or.inr ⟨hm2, by simp [B', List.length_eq_zero_iff.mp hBl0]⟩
              · exact Or.inl (by simp [B']; omega)
            have hB'_upper : ∀ e' ∈ B', ∀ (u' w' : Fin m), w'.val ≤ u'.val →
                e'.vec (gtVar m u' w') = false := by
              intro e' he' u' w' hwu
              obtain ⟨e, heB, rfl⟩ := List.mem_map.mp he'
              refine linLitAffineMap_vec_eq_false rGlue e (gtVar m u' w') fun v hv => ?_
              have hv' : v = gtVar (m + 1) (decodeGtVar (m + 1) v).1 (decodeGtVar (m + 1) v).2 :=
                (gtVar_decodeGtVar (m + 1) v).symm
              rw [hv'] at hv
              dsimp only [rGlue]
              by_cases hp_lt : (decodeGtVar (m + 1) v).1.val < (decodeGtVar (m + 1) v).2.val
              · simp only [hp_lt, ↓reduceIte]
                intro hsome
                injection hsome with hvar
                have hpr := gtVar_injective hvar
                have hclean : ¬ (i.val ≤ (decodeGtVar (m + 1) v).1.val ∧
                    (decodeGtVar (m + 1) v).2.val ≤ j.val) := by
                  rintro ⟨hiu, hwj⟩
                  have hne : ((decodeGtVar (m + 1) v).1, (decodeGtVar (m + 1) v).2) ≠ (i, j) := by
                    intro heq
                    have h1 := congrArg Prod.fst heq
                    have h2 := congrArg Prod.snd heq
                    dsimp only at h1 h2
                    rw [h1, h2, hBv e heB] at hv; cases hv
                  have hbad := hfB_betw (decodeGtVar (m + 1) v).1 (decodeGtVar (m + 1) v).2
                    hp_lt hiu hwj hne e (List.mem_cons_of_mem _ heB)
                  rw [hv] at hbad; cases hbad
                have hgl := glueOrd_lt_of_clean hij hp_lt hclean
                rw [hpr.1, hpr.2] at hgl
                omega
              · simp [hp_lt]
            let σ₀' : F2Vec (m * m) := fun v => let p := decodeGtVar m v; decide (p.1.val < p.2.val)
            have hB'_sat : ∀ e' ∈ B', e'.eval σ₀' = true := by
              intro e' he'
              obtain ⟨e, heB, rfl⟩ := List.mem_map.mp he'
              rw [linLitAffineMap_eval]
              have hBe : e.eval σ₀ = true := ((hsplit σ₀).mp hσ0).2 e heB
              rw [← hBe]
              refine f2Dot_congr_eq e fun v hv => ?_
              have hv' : v = gtVar (m + 1) (decodeGtVar (m + 1) v).1 (decodeGtVar (m + 1) v).2 :=
                (gtVar_decodeGtVar (m + 1) v).symm
              rw [hv'] at hv
              have hp_lt : (decodeGtVar (m + 1) v).1.val < (decodeGtVar (m + 1) v).2.val := by
                by_contra hge
                have hbad := hfB_upper e (List.mem_cons_of_mem _ heB)
                  (decodeGtVar (m + 1) v).1 (decodeGtVar (m + 1) v).2 (Nat.le_of_not_lt hge)
                rw [hv] at hbad; cases hbad
              have hclean : ¬ (i.val ≤ (decodeGtVar (m + 1) v).1.val ∧
                  (decodeGtVar (m + 1) v).2.val ≤ j.val) := by
                rintro ⟨hiu, hwj⟩
                have hne : ((decodeGtVar (m + 1) v).1, (decodeGtVar (m + 1) v).2) ≠ (i, j) := by
                  intro heq
                  have h1 := congrArg Prod.fst heq
                  have h2 := congrArg Prod.snd heq
                  dsimp only at h1 h2
                  rw [h1, h2, hBv e heB] at hv; cases hv
                have hbad := hfB_betw (decodeGtVar (m + 1) v).1 (decodeGtVar (m + 1) v).2
                  hp_lt hiu hwj hne e (List.mem_cons_of_mem _ heB)
                rw [hv] at hbad; cases hbad
              have hgl := glueOrd_lt_of_clean hij hp_lt hclean
              simp only [pullbackAffine, rGlue, hp_lt, ↓reduceIte, σ₀', σ₀, decodeGtVar_gtVar]
              rw [Bool.xor_false, decide_eq_true hgl]
              rfl
            obtain ⟨rk', hrk'_inj, ⟨b', hb'0, hb'lt⟩, hrk'_sat⟩ :=
              ih m (Nat.lt_succ_self m) hn1 B' hB'_len hB'_upper hB'_sat
            let rk₁ : Fin (m + 1) → Nat := fun x =>
              if x = j then 2 * rk' (glueOrd m i j hij i) + 1 else 2 * rk' (glueOrd m i j hij x)
            let rk₂ : Fin (m + 1) → Nat := fun x =>
              if x = i then 2 * rk' (glueOrd m i j hij i) + 1
              else if x = j then 2 * rk' (glueOrd m i j hij i)
              else 2 * rk' (glueOrd m i j hij x)
            have hinj₁ : Function.Injective rk₁ := by
              intro a b hab
              dsimp only [rk₁] at hab
              by_cases ha : a = j <;> by_cases hb : b = j
              · exact ha.trans hb.symm
              · simp only [ha, hb, ↓reduceIte] at hab; omega
              · simp only [ha, hb, ↓reduceIte] at hab; omega
              · simp only [ha, hb, ↓reduceIte] at hab
                have hge : glueOrd m i j hij a = glueOrd m i j hij b := hrk'_inj (by omega)
                by_contra hne
                cases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with
                | inl hlt =>
                    have hnp : (a, b) ≠ (i, j) := fun h => hb (congrArg Prod.snd h)
                    exact glueOrd_ne_of_ne_pair hij hlt hnp hge
                | inr hgt =>
                    have hnp : (b, a) ≠ (i, j) := fun h => ha (congrArg Prod.snd h)
                    exact glueOrd_ne_of_ne_pair hij hgt hnp hge.symm
            have hinj₂ : Function.Injective rk₂ := by
              intro a b hab
              dsimp only [rk₂] at hab
              have hgi : glueOrd m i j hij j = glueOrd m i j hij i := by
                simp [glueOrd, Nat.lt_irrefl, hij]
              by_cases hai : a = i <;> by_cases hbi : b = i
              · exact hai.trans hbi.symm
              · simp only [hai, hbi, ↓reduceIte] at hab
                split_ifs at hab <;> omega
              · simp only [hai, hbi, ↓reduceIte] at hab
                split_ifs at hab <;> omega
              · simp only [hai, hbi, ↓reduceIte] at hab
                by_cases haj : a = j <;> by_cases hbj : b = j
                · exact haj.trans hbj.symm
                · simp only [haj, hbj, ↓reduceIte] at hab
                  have heq' : glueOrd m i j hij i = glueOrd m i j hij b := hrk'_inj (by omega)
                  have heq'' : glueOrd m i j hij j = glueOrd m i j hij b := hgi.trans heq'
                  exfalso
                  rcases Nat.lt_or_gt_of_ne (fun h => hbj (Fin.ext h)) with hlt | hgt
                  · exact glueOrd_ne_of_ne_pair hij hlt
                      (fun h => hbi (congrArg Prod.fst h)) heq''.symm
                  · exact glueOrd_ne_of_ne_pair hij hgt (fun h => hbj (congrArg Prod.snd h)) heq''
                · simp only [haj, hbj, ↓reduceIte] at hab
                  have heq' : glueOrd m i j hij a = glueOrd m i j hij i := hrk'_inj (by omega)
                  have heq'' : glueOrd m i j hij a = glueOrd m i j hij j := heq'.trans hgi.symm
                  exfalso
                  rcases Nat.lt_or_gt_of_ne (fun h => haj (Fin.ext h)) with hlt | hgt
                  · exact glueOrd_ne_of_ne_pair hij hlt
                      (fun h => hai (congrArg Prod.fst h)) heq''
                  · exact glueOrd_ne_of_ne_pair hij hgt (fun h => haj (congrArg Prod.snd h)) heq''.symm
                · simp only [haj, hbj, ↓reduceIte] at hab
                  have heq' : glueOrd m i j hij a = glueOrd m i j hij b := hrk'_inj (by omega)
                  by_contra hne
                  rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
                  · exact glueOrd_ne_of_ne_pair hij hlt (fun h => hbj (congrArg Prod.snd h)) heq'
                  · exact glueOrd_ne_of_ne_pair hij hgt (fun h => haj (congrArg Prod.snd h)) heq'.symm
            -- Check agreement of `rk₁` and `rk₂` with `rk'` on all `(a, b) ≠ (i, j)` with `a < b`:
            have hagree : ∀ (r_fn : Fin (m + 1) → Nat),
                (∀ a b : Fin (m + 1), a.val < b.val → (a, b) ≠ (i, j) →
                  (r_fn a < r_fn b ↔ rk' (glueOrd m i j hij a) < rk' (glueOrd m i j hij b))) →
                ∀ e ∈ B, e.eval (fun v => let p := decodeGtVar (m + 1) v; decide (r_fn p.1 < r_fn p.2)) = true := by
              intro r_fn hrel e heB
              have he'_sat := hrk'_sat (linLitAffineMap rGlue e) (List.mem_map.mpr ⟨e, heB, rfl⟩)
              rw [linLitAffineMap_eval] at he'_sat
              rw [← he'_sat]
              refine f2Dot_congr_eq e fun v hv => ?_
              have hv' : v = gtVar (m + 1) (decodeGtVar (m + 1) v).1 (decodeGtVar (m + 1) v).2 :=
                (gtVar_decodeGtVar (m + 1) v).symm
              rw [hv'] at hv ⊢
              have hp_lt : (decodeGtVar (m + 1) v).1.val < (decodeGtVar (m + 1) v).2.val := by
                by_contra hge
                have hbad := hfB_upper e (List.mem_cons_of_mem _ heB)
                  (decodeGtVar (m + 1) v).1 (decodeGtVar (m + 1) v).2 (Nat.le_of_not_lt hge)
                rw [hv] at hbad; cases hbad
              have hne_ij : ((decodeGtVar (m + 1) v).1, (decodeGtVar (m + 1) v).2) ≠ (i, j) := by
                intro heq
                have h1 := congrArg Prod.fst heq
                have h2 := congrArg Prod.snd heq
                dsimp only at h1 h2
                rw [h1, h2, hBv e heB] at hv; cases hv
              simp only [pullbackAffine, rGlue, hp_lt, ↓reduceIte, decodeGtVar_gtVar, Bool.xor_false]
              exact decide_eq_decide.mpr
                (hrel (decodeGtVar (m + 1) v).1 (decodeGtVar (m + 1) v).2 hp_lt hne_ij)
            have hrel₁ : ∀ a b : Fin (m + 1), a.val < b.val → (a, b) ≠ (i, j) →
                (rk₁ a < rk₁ b ↔ rk' (glueOrd m i j hij a) < rk' (glueOrd m i j hij b)) := by
              intro a b hab hne
              dsimp only [rk₁]
              have hgne := glueOrd_ne_of_ne_pair hij hab hne
              have hrkne : rk' (glueOrd m i j hij a) ≠ rk' (glueOrd m i j hij b) :=
                fun h => hgne (hrk'_inj h)
              by_cases ha : a = j <;> by_cases hb : b = j
              · subst ha; subst hb; exact absurd hab (Nat.lt_irrefl _)
              · subst ha
                have hgi : glueOrd m i j hij j = glueOrd m i j hij i := by
                  simp [glueOrd, Nat.lt_irrefl, hij]
                rw [hgi] at hrkne ⊢
                simp only [hb, ↓reduceIte]
                omega
              · subst hb
                have hgi : glueOrd m i j hij j = glueOrd m i j hij i := by
                  simp [glueOrd, Nat.lt_irrefl, hij]
                rw [hgi] at hrkne ⊢
                simp only [ha, ↓reduceIte]
                omega
              · simp only [ha, hb, ↓reduceIte]; omega
            have hrel₂ : ∀ a b : Fin (m + 1), a.val < b.val → (a, b) ≠ (i, j) →
                (rk₂ a < rk₂ b ↔ rk' (glueOrd m i j hij a) < rk' (glueOrd m i j hij b)) := by
              intro a b hab hne
              dsimp only [rk₂]
              have hgne := glueOrd_ne_of_ne_pair hij hab hne
              have hrkne : rk' (glueOrd m i j hij a) ≠ rk' (glueOrd m i j hij b) :=
                fun h => hgne (hrk'_inj h)
              have hgi : glueOrd m i j hij j = glueOrd m i j hij i := by
                simp [glueOrd, Nat.lt_irrefl, hij]
              by_cases hai : a = i <;> by_cases hbi : b = i
              · exfalso; rw [hai, hbi] at hab; exact Nat.lt_irrefl _ hab
              · have hbj : b ≠ j := fun h => hne (Prod.ext hai h)
                simp only [hai, hbi, hbj, ↓reduceIte]
                rw [hai] at hrkne
                omega
              · by_cases haj : a = j
                · exfalso; rw [haj, hbi] at hab; exact absurd hab (by omega)
                · simp only [hai, hbi, haj, ↓reduceIte]
                  rw [hbi] at hrkne
                  omega
              · by_cases haj : a = j <;> by_cases hbj : b = j
                · exfalso; rw [haj, hbj] at hab; exact Nat.lt_irrefl _ hab
                · have hij_ne : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
                  simp only [hai, hbi, haj, hbj, hij_ne.symm, ↓reduceIte]
                  rw [haj] at hrkne
                  rw [hgi] at hrkne ⊢
                  omega
                · have hij_ne : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
                  simp only [hai, hbi, haj, hbj, hij_ne.symm, ↓reduceIte]
                  rw [hbj] at hrkne
                  rw [hgi] at hrkne ⊢
                  omega
                · simp only [hai, hbi, haj, hbj, ↓reduceIte]
                  omega
            have hB_sat₁ := hagree rk₁ hrel₁
            have hB_sat₂ := hagree rk₂ hrel₂
            -- Also check `∃ w ≠ 0, rk w < rk 0` for BOTH `rk₁` and `rk₂`:
            have hb'_pre : ∃ w : Fin (m + 1), w.val ≠ 0 ∧ w ≠ j ∧
                glueOrd m i j hij w = b' := by
              by_cases hbj : b'.val < j.val
              · refine ⟨⟨b'.val, by omega⟩, by simpa using hb'0,
                  fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega, ?_⟩
                simp [glueOrd, hbj]
              · have hb'_lt : b'.val < m := b'.isLt
                refine ⟨⟨b'.val + 1, by omega⟩, by dsimp; omega,
                  fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega, ?_⟩
                have hge1 : ¬ b'.val + 1 < j.val := by omega
                have hne1 : (⟨b'.val + 1, by omega⟩ : Fin (m + 1)) ≠ j :=
                  fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
                simp [glueOrd, hge1, hne1]
            obtain ⟨w, hw0, hwj, hwb'⟩ := hb'_pre
            have h0_gl : glueOrd m i j hij ⟨0, by omega⟩ = ⟨0, by omega⟩ :=
              glueOrd_zero hij (by omega)
            have hlt₁ : rk₁ w < rk₁ ⟨0, by omega⟩ := by
              have h0j : (⟨0, by omega⟩ : Fin (m + 1)) ≠ j :=
                fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega
              dsimp only [rk₁]
              simp only [hwj, h0j, ↓reduceIte, hwb', h0_gl]
              omega
            have hlt₂ : rk₂ w < rk₂ ⟨0, by omega⟩ := by
              have h0i : (⟨0, by omega⟩ : Fin (m + 1)) ≠ i := fun h => by
                have hv := congrArg Fin.val h
                dsimp only at hv
                exact hi0 hv.symm
              have h0j : (⟨0, by omega⟩ : Fin (m + 1)) ≠ j := fun h => by
                have hv := congrArg Fin.val h
                dsimp only at hv
                omega
              dsimp only [rk₂]
              by_cases hwi : w = i
              · simp only [hwi, h0i, h0j, ↓reduceIte, hwb', h0_gl]
                rw [hwi] at hwb'
                rw [hwb']
                omega
              · simp only [hwi, hwj, h0i, h0j, ↓reduceIte, hwb', h0_gl]
                omega
            -- Check `f.eval` flips between `rk₁` and `rk₂`!
            have hflip : f.eval (fun v => let p := decodeGtVar (m + 1) v; decide (rk₁ p.1 < rk₁ p.2)) =
                !(f.eval (fun v => let p := decodeGtVar (m + 1) v; decide (rk₂ p.1 < rk₂ p.2))) := by
              refine f2Dot_flip_one f hf_v ?_ ?_ fun u hu hfu => ?_
              · simp only [decodeGtVar_gtVar, decide_eq_true_eq]
                dsimp only [rk₁]
                have hij_ne : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
                simp [hij_ne]
              · simp only [decodeGtVar_gtVar, decide_eq_false_iff_not]
                dsimp only [rk₂]
                have hij_ne : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
                simp [hij_ne, hij_ne.symm]
              · have hp_lt : (decodeGtVar (m + 1) u).1.val < (decodeGtVar (m + 1) u).2.val := by
                  by_contra hge
                  have hbad := hfB_upper f List.mem_cons_self
                    (decodeGtVar (m + 1) u).1 (decodeGtVar (m + 1) u).2 (Nat.le_of_not_lt hge)
                  rw [gtVar_decodeGtVar] at hbad
                  rw [hbad] at hfu; cases hfu
                have hp_ne : ((decodeGtVar (m + 1) u).1, (decodeGtVar (m + 1) u).2) ≠ (i, j) := by
                  intro heq
                  apply hu
                  calc u = gtVar (m + 1) (decodeGtVar (m + 1) u).1 (decodeGtVar (m + 1) u).2 :=
                        (gtVar_decodeGtVar (m + 1) u).symm
                    _ = gtVar (m + 1) i j := by rw [congrArg Prod.fst heq, congrArg Prod.snd heq]
                have h1 := hrel₁ (decodeGtVar (m + 1) u).1 (decodeGtVar (m + 1) u).2 hp_lt hp_ne
                have h2 := hrel₂ (decodeGtVar (m + 1) u).1 (decodeGtVar (m + 1) u).2 hp_lt hp_ne
                exact decide_eq_decide.mpr (h1.trans h2.symm)
            cases hf1 : f.eval (fun v => let p := decodeGtVar (m + 1) v; decide (rk₁ p.1 < rk₁ p.2)) with
            | true =>
                exact ⟨rk₁, hinj₁, ⟨w, hw0, hlt₁⟩, (hsplit _).mpr ⟨hf1, hB_sat₁⟩⟩
            | false =>
                have hf2 : f.eval (fun v => let p := decodeGtVar (m + 1) v; decide (rk₂ p.1 < rk₂ p.2)) = true := by
                  rw [hf1] at hflip
                  cases hf2' : f.eval (fun v => let p := decodeGtVar (m + 1) v; decide (rk₂ p.1 < rk₂ p.2)) <;>
                    simp [hf2'] at hflip ⊢
                exact ⟨rk₂, hinj₂, ⟨w, hw0, hlt₂⟩, (hsplit _).mpr ⟨hf2, hB_sat₂⟩⟩

/-- **`GOR '24` Lemma 3.5:** `Ordering_n` is `(n - 2)`-extensible with respect to `ORDER_n`. -/
theorem orderingCNF_extensible (n : Nat) :
    IsMExtensible (orderingCNF n) (orderAxiomsCNF n) (n - 2) := by
  refine ⟨fun _ hC => List.mem_append_left _ hC, ?_, ?_⟩
  · refine ⟨orderVec n (fun _ => false) Fin.val, orderVec_proper _ Fin.val_injective⟩
  · intro eqs σ hlt hσF hσeq C hC hCF
    rcases List.mem_append.mp hC with hO | hNM
    · exact False.elim (hCF hO)
    · obtain ⟨i₀, _, rfl⟩ := List.mem_map.mp hNM
      by_cases hsat : (ordNoMinClause n i₀).eval σ = true
      · exact ⟨σ, hσF, hσeq, hsat⟩
      · have hn2 : 2 ≤ n := by omega
        -- Normalize `σ` via `π := rankEquiv (orderInDeg n σ) (orderInDeg_inj hσF)`!
        let π := rankEquiv (orderInDeg n σ) (orderInDeg_inj hσF)
        have hπ_lt : ∀ a b : Fin n, a ≠ b → (σ (gtVar n a b) = true ↔ (π a).val < (π b).val) := by
          intro a b hab
          exact (orderInDeg_lt_iff hσF hab).trans (rankEquiv_lt_iff (orderInDeg_inj hσF) a b).symm
        have hi0_min : π i₀ = ⟨0, by omega⟩ := by
          ext
          by_contra hnz
          let z := π.symm ⟨0, by omega⟩
          have hz_ne : z ≠ i₀ := fun heq => by
            apply hnz
            have h0 := congrArg (fun x => (π x).val) heq
            simpa [z] using h0.symm
          have hltz : (π z).val < (π i₀).val := by
            have hz0 : (π z).val = 0 := congrArg Fin.val (π.apply_symm_apply ⟨0, by omega⟩)
            rw [hz0]
            exact Nat.pos_of_ne_zero (by simpa using hnz)
          have hσz : σ (gtVar n z i₀) = true := (hπ_lt z i₀ hz_ne).mpr hltz
          apply hsat
          refine (Clause.eval_eq_true_iff _ _).mpr ?_
          exact ⟨⟨gtVar n z i₀, true⟩,
            List.mem_map.mpr ⟨z, List.mem_filter.mpr ⟨List.mem_finRange z, decide_eq_true hz_ne⟩, rfl⟩,
            by simp [Lit.eval, hσz]⟩
        -- Build affine normalization map `rNorm` sending `x_{a,b}` to upper-triangular coords:
        let rNorm : Fin (n * n) → Option (Fin (n * n)) × Bool := fun v =>
          let p := decodeGtVar n v
          let u := π p.1
          let w := π p.2
          if p.1 = p.2 then (none, σ v)
          else if u.val < w.val then (some (gtVar n u w), false)
          else (some (gtVar n w u), true)
        let eqsNorm := eqs.map (linLitAffineMap rNorm)
        have hnorm_len : eqsNorm.length < n - 2 ∨ n = 2 ∧ eqsNorm = [] := Or.inl (by simp [eqsNorm, hlt])
        have hnorm_upper : ∀ e ∈ eqsNorm, ∀ (u w : Fin n), w.val ≤ u.val →
            e.vec (gtVar n u w) = false := by
          intro e he u w hwu
          obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
          refine linLitAffineMap_vec_eq_false rNorm e₀ (gtVar n u w) fun v _ => ?_
          dsimp only [rNorm]
          by_cases h1 : (decodeGtVar n v).1 = (decodeGtVar n v).2
          · simp [h1]
          · by_cases h2 : (π (decodeGtVar n v).1).val < (π (decodeGtVar n v).2).val
            · simp only [h1, h2, ↓reduceIte]
              intro hsome; injection hsome with hvar
              have hpr := gtVar_injective hvar
              rw [← hpr.1, ← hpr.2] at hwu; omega
            · have h3 : (π (decodeGtVar n v).2).val < (π (decodeGtVar n v).1).val := by
                have hne : (π (decodeGtVar n v).1).val ≠ (π (decodeGtVar n v).2).val :=
                  fun h => h1 (π.injective (Fin.ext h))
                omega
              simp only [h1, h2, ↓reduceIte]
              intro hsome; injection hsome with hvar
              have hpr := gtVar_injective hvar
              rw [← hpr.1, ← hpr.2] at hwu; omega
        let σ₀ : F2Vec (n * n) := fun v => let p := decodeGtVar n v; decide (p.1.val < p.2.val)
        have hnorm_sat : ∀ e ∈ eqsNorm, e.eval σ₀ = true := by
          intro e he
          obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
          rw [linLitAffineMap_eval]
          have hpull : pullbackAffine rNorm σ₀ = σ := by
            funext v
            dsimp only [pullbackAffine, rNorm]
            by_cases h1 : (decodeGtVar n v).1 = (decodeGtVar n v).2
            · simp [h1]
            · by_cases h2 : (π (decodeGtVar n v).1).val < (π (decodeGtVar n v).2).val
              · simp only [h1, h2, ↓reduceIte, σ₀, decodeGtVar_gtVar, decide_eq_true h2]
                have hst := (hπ_lt (decodeGtVar n v).1 (decodeGtVar n v).2 h1).mpr h2
                conv_rhs => rw [← gtVar_decodeGtVar n v]
                rw [hst]; rfl
              · have h3 : (π (decodeGtVar n v).2).val < (π (decodeGtVar n v).1).val := by
                  have hne : (π (decodeGtVar n v).1).val ≠ (π (decodeGtVar n v).2).val :=
                    fun h => h1 (π.injective (Fin.ext h))
                  omega
                simp only [h1, h2, ↓reduceIte, σ₀, decodeGtVar_gtVar, decide_eq_true h3]
                have hsf : σ v = false := by
                  cases hs : σ v with
                  | false => rfl
                  | true =>
                      exfalso
                      have hs' : σ (gtVar n (decodeGtVar n v).1 (decodeGtVar n v).2) = true := by
                        rwa [gtVar_decodeGtVar]
                      exact absurd ((hπ_lt (decodeGtVar n v).1 (decodeGtVar n v).2 h1).mp hs') h2
                rw [hsf]; rfl
          rw [hpull]
          exact hσeq e₀ he₀
        obtain ⟨rk, hrk_inj, ⟨j_min, hj0, hjlt⟩, hrk_sat⟩ :=
          order_core n hn2 eqsNorm hnorm_len hnorm_upper hnorm_sat
        let diag : Fin n → Bool := fun x => σ (gtVar n x x)
        let τ := orderVec n diag (rk ∘ π)
        have hτ_inj : Function.Injective (rk ∘ π) := hrk_inj.comp π.injective
        refine ⟨τ, orderVec_proper diag hτ_inj, fun e₀ he₀ => ?_, ?_⟩
        · have hsat' := hrk_sat (linLitAffineMap rNorm e₀) (List.mem_map.mpr ⟨e₀, he₀, rfl⟩)
          rw [linLitAffineMap_eval] at hsat'
          have hpull : pullbackAffine rNorm (fun v => let p := decodeGtVar n v; decide (rk p.1 < rk p.2)) = τ := by
            funext v
            dsimp only [pullbackAffine, rNorm, τ, orderVec, Function.comp_def]
            by_cases h1 : (decodeGtVar n v).1 = (decodeGtVar n v).2
            · simp only [h1, ↓reduceIte, diag]
              have hveq : gtVar n (decodeGtVar n v).2 (decodeGtVar n v).2 = v := by
                calc gtVar n (decodeGtVar n v).2 (decodeGtVar n v).2
                    = gtVar n (decodeGtVar n v).1 (decodeGtVar n v).2 :=
                        congrArg (fun a => gtVar n a (decodeGtVar n v).2) h1.symm
                  _ = v := gtVar_decodeGtVar n v
              rw [hveq]
            · have hne : rk (π (decodeGtVar n v).1) ≠ rk (π (decodeGtVar n v).2) :=
                fun h => h1 (π.injective (hrk_inj h))
              by_cases h2 : (π (decodeGtVar n v).1).val < (π (decodeGtVar n v).2).val
              · simp [h1, h2, decodeGtVar_gtVar]
              · have h3 : (π (decodeGtVar n v).2).val < (π (decodeGtVar n v).1).val := by
                  have hne' : (π (decodeGtVar n v).1).val ≠ (π (decodeGtVar n v).2).val :=
                    fun h => h1 (π.injective (Fin.ext h))
                  omega
                simp only [h1, h2, ↓reduceIte, decodeGtVar_gtVar, decide_eq_true_eq]
                cases hlt' : decide (rk (π (decodeGtVar n v).2) < rk (π (decodeGtVar n v).1)) with
                | true =>
                    have hlt'' : rk (π (decodeGtVar n v).2) < rk (π (decodeGtVar n v).1) :=
                      of_decide_eq_true hlt'
                    simp [show ¬ rk (π (decodeGtVar n v).1) < rk (π (decodeGtVar n v).2) by omega]
                | false =>
                    have hge'' : rk (π (decodeGtVar n v).1) ≤ rk (π (decodeGtVar n v).2) :=
                      Nat.le_of_not_lt (of_decide_eq_false hlt')
                    have hlt''' : rk (π (decodeGtVar n v).1) < rk (π (decodeGtVar n v).2) :=
                      Nat.lt_of_le_of_ne hge'' hne
                    simp [hlt''']
          rw [← hpull]; exact hsat'
        · refine (orderVec_eval_noMin_iff diag hτ_inj i₀).mpr ?_
          let j₀ := π.symm j_min
          have hj0_ne : j₀ ≠ i₀ := fun heq => by
            apply hj0
            have h1 := congrArg (fun x => (π x).val) heq
            simp only [j₀, Equiv.apply_symm_apply, hi0_min] at h1
            exact h1
          refine ⟨j₀, hj0_ne, ?_⟩
          simpa [Function.comp_def, j₀, hi0_min] using hjlt

/-- **`GOR '24` Theorem 3.6 (`[GOR24-E2]`):** Unconditional `2 ^ (n - 2)` tree-like `Res(⊕)`
size/leaf lower bound and `n - 2` semantic/syntactic blackboard `Res(⊕)` space lower bound for
`Ordering_n` (explicitly non-vacuous for all `n ≥ 3`). -/
theorem orderingCNF_treeResXor_and_space_lb (n : Nat) :
    (∀ π : TreeResXorProof (orderingCNF n), 2 ^ (n - 2) ≤ π.leaves ∧ 2 ^ (n - 2) ≤ π.size) ∧
    (∀ π : ResXorSemSpaceProof (orderingCNF n), n - 2 ≤ resXorSemClauseSpace π) ∧
    (∀ π : ResXorSpaceProof (orderingCNF n), n - 2 ≤ resXorClauseSpace π) :=
  ⟨fun π => extensible_treeResXor_lb (orderingCNF_extensible n) π,
   fun π => extensible_resXorSemSpace_lb (orderingCNF_extensible n) π,
   fun π => extensible_resXorSpace_lb (orderingCNF_extensible n) π⟩

/-- Non-vacuity specialization (`3 ≤ n`) of `Ordering_n` (`GOR '24` Theorem 3.6, `[GOR24-E2]`):
guarantees `2 ≤ 2 ^ (n - 2)` tree-like size/leaf count and `1 ≤ n - 2 ≤ Space`. -/
theorem orderingCNF_nonvacuous_lb {n : Nat} (hn : 3 ≤ n) :
    1 ≤ n - 2 ∧
    (∀ π : TreeResXorProof (orderingCNF n), 2 ^ (n - 2) ≤ π.size ∧ 2 ≤ π.size) ∧
    (∀ π : ResXorSemSpaceProof (orderingCNF n), n - 2 ≤ resXorSemClauseSpace π ∧ 1 ≤ resXorSemClauseSpace π) := by
  have h1 : 1 ≤ n - 2 := by omega
  have h2 : 2 ≤ 2 ^ (n - 2) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (n - 2) := Nat.pow_le_pow_right (by decide) h1
  refine ⟨h1, fun π => ?_, fun π => ?_⟩
  · have h := (orderingCNF_treeResXor_and_space_lb n).1 π
    exact ⟨h.2, le_trans h2 h.2⟩
  · have h := (orderingCNF_treeResXor_and_space_lb n).2.1 π
    exact ⟨h, le_trans h1 h⟩

end OrderingPrinciple

/-! ## Section 3: Dense Linear Ordering Principle `DLO_n` (`GOR '24` `Prop 3.8`, `Lem 3.7`, `Thm 3.9`) -/

section DenseLinearOrdering

private theorem nat_mul_add_div {a b n : Nat} (hn : 0 < n) (hb : b < n) :
    (a * n + b) / n = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt hb, Nat.zero_add]

private theorem nat_mul_add_mod {a b n : Nat} (hb : b < n) :
    (a * n + b) % n = b := by
  rw [Nat.add_comm, Nat.mul_comm a n, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

private theorem triple_bound {n : Nat} (i k j : Fin n) :
    (i.val * n + k.val) * n + j.val < n * n * n := by
  have hi := i.isLt
  have hk := k.isLt
  have hj := j.isLt
  have h1 : i.val * n + k.val < n * n := by
    have h2 : (i.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hi
    rw [Nat.add_mul, Nat.one_mul] at h2
    omega
  have h3 : (i.val * n + k.val + 1) * n ≤ n * n * n := Nat.mul_le_mul_right n h1
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

/-- Variable index for the ordering predicate `x_{i, j}` (`i ≺ j`) inside `DLO_n`. -/
def dloXVar (n : Nat) (i j : Fin n) : Fin (n * n + n * n * n) :=
  ⟨(gtVar n i j).val, by have := (gtVar n i j).isLt; omega⟩

/-- Variable index for the witness predicate `z_{i, k, j}` inside `DLO_n`. -/
def dloZVar (n : Nat) (i k j : Fin n) : Fin (n * n + n * n * n) :=
  ⟨n * n + ((i.val * n + k.val) * n + j.val), by have := triple_bound i k j; omega⟩

/-- Sum-type decoder for variables of `DLO_n`, distinguishing `x_{i, j}` from `z_{i, k, j}`. -/
def dloDecode (n : Nat) (v : Fin (n * n + n * n * n)) :
    Sum (Fin n × Fin n) (Fin n × Fin n × Fin n) :=
  if hv : v.val < n * n then
    Sum.inl (decodeGtVar n ⟨v.val, hv⟩)
  else
    let hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · exfalso; exact absurd v.isLt (by omega)
      · exact hpos
    let off := v.val - n * n
    let q := off / n
    let j := off % n
    let i := q / n
    let k := q % n
    have hoff : off < n * n * n := by have := v.isLt; omega
    have hq : q < n * n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_assoc] at hoff)
    Sum.inr (⟨i, Nat.div_lt_of_lt_mul hq⟩, ⟨k, Nat.mod_lt _ hn⟩, ⟨j, Nat.mod_lt _ hn⟩)

/-- Decoding `dloXVar n i j` recovers `Sum.inl (i, j)`. -/
theorem dloDecode_dloXVar {n : Nat} (i j : Fin n) :
    dloDecode n (dloXVar n i j) = Sum.inl (i, j) := by
  have hlt : (dloXVar n i j).val < n * n := (gtVar n i j).isLt
  simp only [dloDecode, hlt, ↓reduceDIte]
  congr 1
  exact decodeGtVar_gtVar n i j

/-- Decoding `dloZVar n i k j` recovers `Sum.inr (i, k, j)`. -/
theorem dloDecode_dloZVar {n : Nat} (i k j : Fin n) :
    dloDecode n (dloZVar n i k j) = Sum.inr (i, k, j) := by
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hnlt : ¬ (dloZVar n i k j).val < n * n := by dsimp [dloZVar]; omega
  simp only [dloDecode, hnlt, ↓reduceDIte]
  have hoff : (dloZVar n i k j).val - n * n = (i.val * n + k.val) * n + j.val := by
    dsimp [dloZVar]; omega
  have hq : ((i.val * n + k.val) * n + j.val) / n = i.val * n + k.val :=
    nat_mul_add_div hn j.isLt
  have hj : ((i.val * n + k.val) * n + j.val) % n = j.val := nat_mul_add_mod j.isLt
  have hi : (i.val * n + k.val) / n = i.val := nat_mul_add_div hn k.isLt
  have hk : (i.val * n + k.val) % n = k.val := nat_mul_add_mod k.isLt
  congr 1
  ext <;> simp [hoff, hq, hj, hi, hk]

/-- Encoding back from `dloDecode n v` is a left inverse on every variable `v`. -/
theorem dloVar_decode (n : Nat) (v : Fin (n * n + n * n * n)) :
    Sum.elim (fun p => dloXVar n p.1 p.2) (fun t => dloZVar n t.1 t.2.1 t.2.2) (dloDecode n v) = v := by
  dsimp only [dloDecode]
  by_cases hv : v.val < n * n
  · simp only [hv, ↓reduceDIte]
    ext
    dsimp only [Sum.elim, dloXVar]
    exact congrArg Fin.val (gtVar_decodeGtVar n ⟨v.val, hv⟩)
  · simp only [hv, ↓reduceDIte]
    ext
    dsimp only [Sum.elim, dloZVar]
    have h1 : ((v.val - n * n) / n / n) * n + (v.val - n * n) / n % n = (v.val - n * n) / n := by
      simpa [Nat.mul_comm] using Nat.div_add_mod ((v.val - n * n) / n) n
    have h2 : ((v.val - n * n) / n) * n + (v.val - n * n) % n = v.val - n * n := by
      simpa [Nat.mul_comm] using Nat.div_add_mod (v.val - n * n) n
    rw [h1, h2]
    omega

/-- `dloXVar n` is injective in both vertex indices `(a, b)`. -/
theorem dloXVar_injective {n : Nat} {a b c d : Fin n}
    (h : dloXVar n a b = dloXVar n c d) : a = c ∧ b = d := by
  have h' := congrArg (dloDecode n) h
  rw [dloDecode_dloXVar, dloDecode_dloXVar] at h'
  injection h' with hp
  exact Prod.mk.inj hp

/-- `dloZVar n` is injective in all three witness indices `(i, k, j)`. -/
theorem dloZVar_injective {n : Nat} {a₁ c₁ b₁ a₂ c₂ b₂ : Fin n}
    (h : dloZVar n a₁ c₁ b₁ = dloZVar n a₂ c₂ b₂) : a₁ = a₂ ∧ c₁ = c₂ ∧ b₁ = b₂ := by
  have h' := congrArg (dloDecode n) h
  rw [dloDecode_dloZVar, dloDecode_dloZVar] at h'
  injection h' with hp
  exact ⟨congrArg Prod.fst hp, congrArg (fun t => t.2.1) hp, congrArg (fun t => t.2.2) hp⟩

/-- No ordering variable `dloXVar` equals any density witness variable `dloZVar`. -/
theorem dloXVar_ne_dloZVar {n : Nat} (a b i k j : Fin n) :
    dloXVar n a b ≠ dloZVar n i k j := by
  intro h
  have h' := congrArg (dloDecode n) h
  rw [dloDecode_dloXVar, dloDecode_dloZVar] at h'
  cases h'

/-- Lift a clause on the `n * n` ordering variables to `DLO_n`. -/
def dloLiftClause {n : Nat} (C : Clause (n * n)) : Clause (n * n + n * n * n) :=
  C.map fun l => ⟨⟨l.var.val, by have := l.var.isLt; omega⟩, l.sign⟩

/-- Semantics clause `¬ z_{i, k, j} ∨ x_{i, k}` for `z`-witnesses in `DLO_n`. -/
def dloZSem1Clause (n : Nat) (i k j : Fin n) : Clause (n * n + n * n * n) :=
  [⟨dloZVar n i k j, false⟩, ⟨dloXVar n i k, true⟩]

/-- Semantics clause `¬ z_{i, k, j} ∨ x_{k, j}` for `z`-witnesses in `DLO_n`. -/
def dloZSem2Clause (n : Nat) (i k j : Fin n) : Clause (n * n + n * n * n) :=
  [⟨dloZVar n i k j, false⟩, ⟨dloXVar n k j, true⟩]

/-- All `z`-witness semantics clauses `¬ z_{i, k, j} ∨ x_{i, k}` and `¬ z_{i, k, j} ∨ x_{k, j}`
for all pairwise distinct `i, k, j : Fin n`. -/
def dloZSemClauses (n : Nat) : CNF (n * n + n * n * n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun k =>
      ((List.finRange n).filter fun j => decide (i ≠ k ∧ k ≠ j ∧ i ≠ j)).flatMap fun j =>
        [dloZSem1Clause n i k j, dloZSem2Clause n i k j]

/-- Axioms `WORDER_n` (`GOR '24` §3.3): linear-order axioms (`ORDER_n`) together with `z`-witness
semantics (`dloZSemClauses`). -/
def worderAxiomsCNF (n : Nat) : CNF (n * n + n * n * n) :=
  (orderAxiomsCNF n).map dloLiftClause ++ dloZSemClauses n

/-- Density clause `D_{i, j} := ¬ x_{i, j} ∨ ⋁_{k ∉ {i, j}} z_{i, k, j}` for `i ≠ j`. -/
def dloDensityClause (n : Nat) (i j : Fin n) : Clause (n * n + n * n * n) :=
  ⟨dloXVar n i j, false⟩ ::
    ((List.finRange n).filter fun k => decide (k ≠ i ∧ k ≠ j)).map fun k =>
      ⟨dloZVar n i k j, true⟩

/-- All density clauses `{D_{i, j} : i ≠ j}` of `DLO_n`. -/
def dloDensityClauses (n : Nat) : CNF (n * n + n * n * n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter fun j => decide (i ≠ j)).map fun j => dloDensityClause n i j

/-- Dense linear ordering principle `DLO_n` (`GOR '24` §3.3, Theorem 3.9). -/
def dloCNF (n : Nat) : CNF (n * n + n * n * n) :=
  worderAxiomsCNF n ++ dloDensityClauses n

private theorem dloLiftClause_eval {n : Nat} (C : Clause (n * n))
    (σ : F2Vec (n * n + n * n * n)) :
    (dloLiftClause C).eval σ = C.eval (fun v => σ ⟨v.val, by have := v.isLt; omega⟩) := by
  induction C with
  | nil => rfl
  | cons l ls ih =>
      simp only [dloLiftClause, List.map_cons, Clause.eval, Lit.eval, List.any_cons] at ih ⊢
      rw [ih]

/-- Characterization of `WORDER_n`-proper assignments `σ`. -/
theorem worderAxiomsCNF_proper_iff {n : Nat} {σ : F2Vec (n * n + n * n * n)} :
    IsFProper (worderAxiomsCNF n) σ ↔
      IsFProper (orderAxiomsCNF n) (fun v => σ ⟨v.val, by have := v.isLt; omega⟩) ∧
      ∀ i k j : Fin n, i ≠ k → k ≠ j → i ≠ j →
        σ (dloZVar n i k j) = true →
        σ (dloXVar n i k) = true ∧ σ (dloXVar n k j) = true := by
  constructor
  · intro hF
    refine ⟨fun C hC => ?_, fun i k j hik hkj hij hz => ?_⟩
    · have h1 := hF (dloLiftClause C) (List.mem_append_left _ (List.mem_map.mpr ⟨C, hC, rfl⟩))
      rwa [dloLiftClause_eval] at h1
    · have hm1 : dloZSem1Clause n i k j ∈ dloZSemClauses n :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
            List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr
              ⟨List.mem_finRange j, decide_eq_true ⟨hik, hkj, hij⟩⟩, by simp⟩⟩⟩
      have hm2 : dloZSem2Clause n i k j ∈ dloZSemClauses n :=
        List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
          List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
            List.mem_flatMap.mpr ⟨j, List.mem_filter.mpr
              ⟨List.mem_finRange j, decide_eq_true ⟨hik, hkj, hij⟩⟩, by simp⟩⟩⟩
      have h1 := hF _ (List.mem_append_right _ hm1)
      have h2 := hF _ (List.mem_append_right _ hm2)
      simp only [dloZSem1Clause, dloZSem2Clause, Clause.eval, Lit.eval,
        List.any_cons, List.any_nil, Bool.or_false] at h1 h2
      cases hσ1 : σ (dloXVar n i k) <;> cases hσ2 : σ (dloXVar n k j) <;>
        simp [hz, hσ1, hσ2] at h1 h2 ⊢
  · rintro ⟨hOrd, hZ⟩ C hC
    rcases List.mem_append.mp hC with hL | hS
    · obtain ⟨C₀, hC0, rfl⟩ := List.mem_map.mp hL
      rw [dloLiftClause_eval]
      exact hOrd C₀ hC0
    · obtain ⟨i, _, hS1⟩ := List.mem_flatMap.mp hS
      obtain ⟨k, _, hS2⟩ := List.mem_flatMap.mp hS1
      obtain ⟨j, hflt, hmem⟩ := List.mem_flatMap.mp hS2
      obtain ⟨hik, hkj, hij⟩ := of_decide_eq_true (List.mem_filter.mp hflt).2
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · simp only [dloZSem1Clause, Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false]
        cases hz : σ (dloZVar n i k j)
        · simp
        · simp [(hZ i k j hik hkj hij hz).1]
      · rcases List.mem_cons.mp hmem' with rfl | hnil
        · simp only [dloZSem2Clause, Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false]
          cases hz : σ (dloZVar n i k j)
          · simp
          · simp [(hZ i k j hik hkj hij hz).2]
        · cases hnil

/-- Canonical `WORDER_n`-proper assignment induced by diagonal flags, injective rank function
`rk : Fin n → Nat`, and witness predicate `zFn : Fin n → Fin n → Fin n → Bool`. -/
def dloVec (n : Nat) (diag : Fin n → Bool) (rk : Fin n → Nat)
    (zFn : Fin n → Fin n → Fin n → Bool) : F2Vec (n * n + n * n * n) := fun v =>
  match dloDecode n v with
  | .inl (i, j) => if i = j then diag i else decide (rk i < rk j)
  | .inr (i, k, j) => zFn i k j

/-- Evaluation of `dloVec` on `dloXVar n i j` matches the strict-order rank matrix. -/
theorem dloVec_xVar {n : Nat} (diag : Fin n → Bool) (rk : Fin n → Nat)
    (zFn : Fin n → Fin n → Fin n → Bool) (i j : Fin n) :
    dloVec n diag rk zFn (dloXVar n i j) = if i = j then diag i else decide (rk i < rk j) := by
  dsimp only [dloVec]
  rw [dloDecode_dloXVar]

/-- Evaluation of `dloVec` on `dloZVar n i k j` equals `zFn i k j`. -/
theorem dloVec_zVar {n : Nat} (diag : Fin n → Bool) (rk : Fin n → Nat)
    (zFn : Fin n → Fin n → Fin n → Bool) (i k j : Fin n) :
    dloVec n diag rk zFn (dloZVar n i k j) = zFn i k j := by
  dsimp only [dloVec]
  rw [dloDecode_dloZVar]

/-- `dloVec` is proper for `worderAxiomsCNF n` when `rk` is injective and `zFn` is sound. -/
theorem dloVec_proper {n : Nat} (diag : Fin n → Bool) {rk : Fin n → Nat}
    (hrk : Function.Injective rk) {zFn : Fin n → Fin n → Fin n → Bool}
    (hz : ∀ i k j : Fin n, i ≠ k → k ≠ j → i ≠ j → zFn i k j = true →
      rk i < rk k ∧ rk k < rk j) :
    IsFProper (worderAxiomsCNF n) (dloVec n diag rk zFn) := by
  refine worderAxiomsCNF_proper_iff.mpr ⟨?_, ?_⟩
  · have heq : (fun v : Fin (n * n) => dloVec n diag rk zFn ⟨v.val, by have := v.isLt; omega⟩) =
        orderVec n diag rk := by
      funext v
      have hv : (⟨v.val, by have := v.isLt; omega⟩ : Fin (n * n + n * n * n)) =
          dloXVar n (decodeGtVar n v).1 (decodeGtVar n v).2 := by
        ext; exact (congrArg Fin.val (gtVar_decodeGtVar n v)).symm
      rw [hv, dloVec_xVar]
      rfl
    rw [heq]
    exact orderVec_proper diag hrk
  · intro i k j hik hkj hij hzt
    rw [dloVec_zVar] at hzt
    obtain ⟨h1, h2⟩ := hz i k j hik hkj hij hzt
    simp only [dloVec_xVar, hik, hkj, ↓reduceIte, decide_eq_true h1, decide_eq_true h2]
    exact ⟨trivial, trivial⟩

/-- Density clause `i < j` is satisfied under `dloVec` iff `rk j < rk i` or `∃ k` witness holds. -/
theorem dloVec_eval_density_iff {n : Nat} (diag : Fin n → Bool) {rk : Fin n → Nat}
    (hrk : Function.Injective rk) (zFn : Fin n → Fin n → Fin n → Bool) {i j : Fin n} (hij : i ≠ j) :
    (dloDensityClause n i j).eval (dloVec n diag rk zFn) = true ↔
      (rk j < rk i ∨ ∃ k : Fin n, k ≠ i ∧ k ≠ j ∧ zFn i k j = true) := by
  rw [Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨l, hl, hsat⟩
    rcases List.mem_cons.mp hl with rfl | hmap
    · refine Or.inl ?_
      have hne : rk i ≠ rk j := fun h => hij (hrk h)
      by_cases hlt : rk i < rk j
      · simp [Lit.eval, dloVec_xVar, hij, hlt] at hsat
      · omega
    · obtain ⟨k, hflt, rfl⟩ := List.mem_map.mp hmap
      obtain ⟨hki, hkj⟩ := of_decide_eq_true (List.mem_filter.mp hflt).2
      refine Or.inr ⟨k, hki, hkj, ?_⟩
      simpa [Lit.eval, dloVec_zVar] using hsat
  · rintro (hji | ⟨k, hki, hkj, hzk⟩)
    · refine ⟨⟨dloXVar n i j, false⟩, List.mem_cons_self, ?_⟩
      have hnlt : ¬ rk i < rk j := by omega
      simp [Lit.eval, dloVec_xVar, hij, hnlt]
    · refine ⟨⟨dloZVar n i k j, true⟩, List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨k, List.mem_filter.mpr ⟨List.mem_finRange k, decide_eq_true ⟨hki, hkj⟩⟩, rfl⟩), ?_⟩
      simp [Lit.eval, dloVec_zVar, hzk]

private def glueOrdLeft (n : Nat) (i j : Fin (n + 1)) (hij : i.val < j.val)
    (k : Fin (n + 1)) : Fin n :=
  if hki : k = i then ⟨j.val - 1, by have := j.isLt; omega⟩
  else if hlt : k.val < i.val then ⟨k.val, by have := j.isLt; omega⟩
  else ⟨k.val - 1, by have := k.isLt; have := Fin.ext_iff.not.mp hki; omega⟩

private theorem glueOrdLeft_val_eq {n : Nat} {i j : Fin (n + 1)} (hij : i.val < j.val) :
    (glueOrdLeft n i j hij i).val = j.val - 1 := by
  simp [glueOrdLeft]

private theorem glueOrdLeft_val_lt {n : Nat} {i j k : Fin (n + 1)} (hij : i.val < j.val)
    (h : k.val < i.val) : (glueOrdLeft n i j hij k).val = k.val := by
  have hki : k ≠ i := fun heq => by subst heq; omega
  simp [glueOrdLeft, hki, h]

private theorem glueOrdLeft_val_gt {n : Nat} {i j k : Fin (n + 1)} (hij : i.val < j.val)
    (h : i.val < k.val) : (glueOrdLeft n i j hij k).val = k.val - 1 := by
  have hki : k ≠ i := fun heq => by subst heq; omega
  have hnlt : ¬ k.val < i.val := by omega
  simp [glueOrdLeft, hki, hnlt]

private theorem glueOrdLeft_ne_of_ne_pair {n : Nat} {i j : Fin (n + 1)} (hij : i.val < j.val)
    {a b : Fin (n + 1)} (hab : a.val < b.val) (hne : (a, b) ≠ (i, j)) :
    glueOrdLeft n i j hij a ≠ glueOrdLeft n i j hij b := by
  intro heq
  have hv := congrArg Fin.val heq
  rcases Nat.lt_trichotomy a.val i.val with ha | ha | ha <;>
    rcases Nat.lt_trichotomy b.val i.val with hb | hb | hb
  · rw [glueOrdLeft_val_lt hij ha, glueOrdLeft_val_lt hij hb] at hv; omega
  · have hbi : b = i := Fin.ext hb; subst hbi
    rw [glueOrdLeft_val_lt hij ha, glueOrdLeft_val_eq hij] at hv; omega
  · rw [glueOrdLeft_val_lt hij ha, glueOrdLeft_val_gt hij hb] at hv; omega
  · omega
  · omega
  · have hai : a = i := Fin.ext ha; subst hai
    rw [glueOrdLeft_val_eq hij, glueOrdLeft_val_gt hij hb] at hv
    have hb_eq : b.val = j.val := by omega
    exact hne (Prod.ext rfl (Fin.ext hb_eq))
  · omega
  · omega
  · rw [glueOrdLeft_val_gt hij ha, glueOrdLeft_val_gt hij hb] at hv; omega

private theorem glueOrdLeft_lt_of_clean {n : Nat} {i j : Fin (n + 1)} (hij : i.val < j.val)
    {a b : Fin (n + 1)} (hab : a.val < b.val) (hclean : ¬ (i.val ≤ a.val ∧ b.val ≤ j.val)) :
    (glueOrdLeft n i j hij a).val < (glueOrdLeft n i j hij b).val := by
  rcases Nat.lt_trichotomy a.val i.val with ha | ha | ha <;>
    rcases Nat.lt_trichotomy b.val i.val with hb | hb | hb
  · rw [glueOrdLeft_val_lt hij ha, glueOrdLeft_val_lt hij hb]; exact hab
  · have hbi : b = i := Fin.ext hb; subst hbi
    rw [glueOrdLeft_val_lt hij ha, glueOrdLeft_val_eq hij]; omega
  · rw [glueOrdLeft_val_lt hij ha, glueOrdLeft_val_gt hij hb]; omega
  · omega
  · omega
  · have hai : a = i := Fin.ext ha; subst hai
    rw [glueOrdLeft_val_eq hij, glueOrdLeft_val_gt hij hb]; omega
  · omega
  · omega
  · rw [glueOrdLeft_val_gt hij ha, glueOrdLeft_val_gt hij hb]; omega

private theorem dlo_glue_step
    (m : Nat) (hm3 : 3 ≤ m)
    (ih : ∀ (s' t' : Fin m), s'.val < t'.val →
      ∀ (eqs' : List (LinLit (m * m + m * m * m))),
        eqs'.length ≤ m - 3 →
        (∀ e ∈ eqs', ∀ a b : Fin m, b.val ≤ a.val → e.vec (dloXVar m a b) = false) →
        (∀ e ∈ eqs', ∀ a c b : Fin m, ¬ (a = s' ∧ b = t' ∧ c ≠ s' ∧ c ≠ t') →
          e.vec (dloZVar m a c b) = false) →
        (∀ e ∈ eqs', e.eval (dloVec m (fun _ => false) Fin.val (fun _ _ _ => false)) = true) →
        ∃ (rk' : Fin m → Nat) (zW' : Fin m → Bool),
          Function.Injective rk' ∧
          (rk' s' < rk' t' → ∃ w' : Fin m, w' ≠ s' ∧ w' ≠ t' ∧
            rk' s' < rk' w' ∧ rk' w' < rk' t' ∧ zW' w' = true) ∧
          (∀ w' : Fin m, zW' w' = true → w' ≠ s' ∧ w' ≠ t' ∧ rk' s' < rk' w' ∧ rk' w' < rk' t') ∧
          ∀ e ∈ eqs', e.eval
            (dloVec m (fun _ => false) rk' (fun a c b => decide (a = s' ∧ b = t') && zW' c)) = true)
    (s t i j pivot : Fin (m + 1)) (hst : s.val < t.val) (hij : i.val < j.val)
    (g : Fin (m + 1) → Fin m) (hg_st : (g s).val < (g t).val) (hg_eq : g i = g j)
    (hg_ne : ∀ a b : Fin (m + 1), a.val < b.val → (a, b) ≠ (i, j) → g a ≠ g b)
    (hg_surj : ∀ w' : Fin m, ∃ w : Fin (m + 1), w ≠ pivot ∧ g w = w')
    (eqs : List (LinLit ((m + 1) * (m + 1) + (m + 1) * (m + 1) * (m + 1))))
    (hlen : eqs.length ≤ (m + 1) - 3)
    (happ_ij : eqs.any (fun e => e.vec (dloXVar (m + 1) i j)) = true)
    (hupper : ∀ e ∈ eqs, ∀ a b : Fin (m + 1), b.val ≤ a.val →
      e.vec (dloXVar (m + 1) a b) = false)
    (hzOnly : ∀ e ∈ eqs, ∀ a c b : Fin (m + 1), ¬ (a = s ∧ b = t ∧ c ≠ s ∧ c ≠ t) →
      e.vec (dloZVar (m + 1) a c b) = false)
    (hclean_eqs : ∀ e ∈ eqs, ∀ a b : Fin (m + 1), a.val < b.val → (a, b) ≠ (i, j) →
      e.vec (dloXVar (m + 1) a b) = true → (g a).val < (g b).val)
    (hσ0 : ∀ e ∈ eqs, e.eval
      (dloVec (m + 1) (fun _ => false) Fin.val (fun _ _ _ => false)) = true) :
    ∃ (rk : Fin (m + 1) → Nat) (zW : Fin (m + 1) → Bool),
      Function.Injective rk ∧
      (rk s < rk t → ∃ w : Fin (m + 1), w ≠ s ∧ w ≠ t ∧
        rk s < rk w ∧ rk w < rk t ∧ zW w = true) ∧
      (∀ w : Fin (m + 1), zW w = true → w ≠ s ∧ w ≠ t ∧ rk s < rk w ∧ rk w < rk t) ∧
      ∀ e ∈ eqs, e.eval
        (dloVec (m + 1) (fun _ => false) rk (fun a c b => decide (a = s ∧ b = t) && zW c)) = true := by
  obtain ⟨f, B, _, hf_v, hBv, hBlen, hBzero, hsplit⟩ :=
    splitOnPivot_spec (dloXVar (m + 1) i j) eqs happ_ij
  have hfB_upper : ∀ e ∈ f :: B, ∀ a b : Fin (m + 1), b.val ≤ a.val →
      e.vec (dloXVar (m + 1) a b) = false := fun e he a b hba => by
    rcases List.mem_cons.mp he with rfl | heB
    · exact (hBzero _ fun e₀ he0 => hupper e₀ he0 a b hba).1
    · exact (hBzero _ fun e₀ he0 => hupper e₀ he0 a b hba).2 e heB
  have hfB_zOnly : ∀ e ∈ f :: B, ∀ a c b : Fin (m + 1), ¬ (a = s ∧ b = t ∧ c ≠ s ∧ c ≠ t) →
      e.vec (dloZVar (m + 1) a c b) = false := fun e he a c b hn => by
    rcases List.mem_cons.mp he with rfl | heB
    · exact (hBzero _ fun e₀ he0 => hzOnly e₀ he0 a c b hn).1
    · exact (hBzero _ fun e₀ he0 => hzOnly e₀ he0 a c b hn).2 e heB
  have hB_clean : ∀ e ∈ B, ∀ a b : Fin (m + 1), a.val < b.val → (a, b) ≠ (i, j) →
      e.vec (dloXVar (m + 1) a b) = true → (g a).val < (g b).val := fun e heB a b hab hne hv => by
    by_contra hbad
    have hall : ∀ e₀ ∈ eqs, e₀.vec (dloXVar (m + 1) a b) = false := fun e₀ he0 => by
      cases hc : e₀.vec (dloXVar (m + 1) a b)
      · rfl
      · exact absurd (hclean_eqs e₀ he0 a b hab hne hc) hbad
    rw [(hBzero _ hall).2 e heB] at hv; cases hv
  let s' := g s
  let t' := g t
  let rGlue : Fin ((m + 1) * (m + 1) + (m + 1) * (m + 1) * (m + 1)) →
      Option (Fin (m * m + m * m * m)) × Bool := fun v =>
    match dloDecode (m + 1) v with
    | .inl (a, b) => if a.val < b.val then (some (dloXVar m (g a) (g b)), false) else (none, false)
    | .inr (a, c, b) =>
        if a = s ∧ b = t ∧ c ≠ s ∧ c ≠ t then
          if g c = s' ∨ g c = t' then (none, false) else (some (dloZVar m s' (g c) t'), false)
        else (none, false)
  let B' := B.map (linLitAffineMap rGlue)
  have hB'_len : B'.length ≤ m - 3 := by simp [B']; omega
  have hB'_upper : ∀ e' ∈ B', ∀ a' b' : Fin m, b'.val ≤ a'.val → e'.vec (dloXVar m a' b') = false := by
    intro e' he' a' b' hba
    obtain ⟨e, heB, rfl⟩ := List.mem_map.mp he'
    refine linLitAffineMap_vec_eq_false rGlue e (dloXVar m a' b') fun v hv => ?_
    dsimp only [rGlue]
    match hd : dloDecode (m + 1) v with
    | .inl (a, b) =>
        have hv_eq : v = dloXVar (m + 1) a b := by rw [← dloVar_decode (m + 1) v, hd]; rfl
        rw [hv_eq] at hv
        dsimp only
        by_cases hab : a.val < b.val
        · simp only [hab, ↓reduceIte]
          intro hsome; injection hsome with hvar
          have hpr := dloXVar_injective hvar
          have hne : (a, b) ≠ (i, j) := fun heq => by
            injection heq with ha hb
            rw [ha, hb, hBv e heB] at hv; cases hv
          have hgl := hB_clean e heB a b hab hne hv
          rw [hpr.1, hpr.2] at hgl
          omega
        · simp only [hab, Bool.false_eq_true, ↓reduceIte]
          intro h; cases h
    | .inr (a, c, b) =>
        dsimp only
        split_ifs with hst_c hgc
        · intro h; cases h
        · intro hsome; injection hsome with hvar
          exact absurd hvar.symm (dloXVar_ne_dloZVar a' b' s' (g c) t')
        · intro h; cases h
  have hB'_zOnly : ∀ e' ∈ B', ∀ a' c' b' : Fin m, ¬ (a' = s' ∧ b' = t' ∧ c' ≠ s' ∧ c' ≠ t') →
      e'.vec (dloZVar m a' c' b') = false := by
    intro e' he' a' c' b' hna
    obtain ⟨e, heB, rfl⟩ := List.mem_map.mp he'
    refine linLitAffineMap_vec_eq_false rGlue e (dloZVar m a' c' b') fun v _ => ?_
    dsimp only [rGlue]
    match hd : dloDecode (m + 1) v with
    | .inl (a, b) =>
        dsimp only
        by_cases hab : a.val < b.val
        · simp only [hab, ↓reduceIte]
          intro hsome; injection hsome with hvar
          exact absurd hvar (dloXVar_ne_dloZVar _ _ _ _ _)
        · simp only [hab, Bool.false_eq_true, ↓reduceIte]
          intro h; cases h
    | .inr (a, c, b) =>
        dsimp only
        split_ifs with hst_c hgc
        · intro h; cases h
        · intro hsome; injection hsome with hvar
          obtain ⟨ha', hc', hb'⟩ := dloZVar_injective hvar
          exfalso; apply hna
          refine ⟨ha'.symm, hb'.symm, ?_, ?_⟩ <;> intro heq <;> apply hgc <;>
            [exact Or.inl (hc'.trans heq); exact Or.inr (hc'.trans heq)]
        · intro h; cases h
  let σ₀ := dloVec (m + 1) (fun _ => false) Fin.val (fun _ _ _ => false)
  let σ₀' := dloVec m (fun _ => false) Fin.val (fun _ _ _ => false)
  have hB'_σ0 : ∀ e' ∈ B', e'.eval σ₀' = true := by
    intro e' he'
    obtain ⟨e, heB, rfl⟩ := List.mem_map.mp he'
    rw [linLitAffineMap_eval]
    have hBe : e.eval σ₀ = true := ((hsplit σ₀).mp hσ0).2 e heB
    rw [← hBe]
    refine f2Dot_congr_eq e fun v hv => ?_
    dsimp only [pullbackAffine, rGlue]
    match hd : dloDecode (m + 1) v with
    | .inl (a, b) =>
        have hv_eq : v = dloXVar (m + 1) a b := by rw [← dloVar_decode (m + 1) v, hd]; rfl
        rw [hv_eq] at hv ⊢
        dsimp only
        have hab : a.val < b.val := by
          by_contra hge
          have hbad := hfB_upper e (List.mem_cons_of_mem _ heB) a b (Nat.le_of_not_lt hge)
          rw [hbad] at hv; cases hv
        have hne : (a, b) ≠ (i, j) := fun heq => by
          injection heq with ha hb
          rw [ha, hb, hBv e heB] at hv; cases hv
        have hgl := hB_clean e heB a b hab hne hv
        have hgne : g a ≠ g b := fun h => by have := congrArg Fin.val h; omega
        have hane : a ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hab
        simp only [hab, ↓reduceIte, Bool.xor_false, σ₀', σ₀, dloVec_xVar, hgne, hane,
          decide_eq_true hgl, decide_eq_true hab]
        rfl
    | .inr (a, c, b) =>
        have hv_eq : v = dloZVar (m + 1) a c b := by rw [← dloVar_decode (m + 1) v, hd]; rfl
        rw [hv_eq]
        dsimp only
        split_ifs with hst_c hgc
        · simp [σ₀, dloVec_zVar]
        · simp [σ₀', σ₀, dloVec_zVar]
        · simp [σ₀, dloVec_zVar]
  obtain ⟨rk', zW', hrk'_inj, hdz', hzW'_inv, hrk'_sat⟩ :=
    ih s' t' hg_st B' hB'_len hB'_upper hB'_zOnly hB'_σ0
  let rk₁ : Fin (m + 1) → Nat := fun x =>
    if x = i then 2 * rk' (g i) else if x = j then 2 * rk' (g i) + 1 else 2 * rk' (g x)
  let rk₂ : Fin (m + 1) → Nat := fun x =>
    if x = i then 2 * rk' (g i) + 1 else if x = j then 2 * rk' (g i) else 2 * rk' (g x)
  let zW : Fin (m + 1) → Bool := fun k =>
    if g k = s' ∨ g k = t' then false else zW' (g k)
  have hbounds₁ : ∀ x : Fin (m + 1), rk₁ x = 2 * rk' (g x) ∨ rk₁ x = 2 * rk' (g x) + 1 := fun x => by
    dsimp only [rk₁]
    by_cases hxi : x = i
    · subst hxi; simp
    · by_cases hxj : x = j
      · subst hxj; simp [hxi, hg_eq]
      · simp [hxi, hxj]
  have hbounds₂ : ∀ x : Fin (m + 1), rk₂ x = 2 * rk' (g x) ∨ rk₂ x = 2 * rk' (g x) + 1 := fun x => by
    dsimp only [rk₂]
    by_cases hxi : x = i
    · subst hxi; simp
    · by_cases hxj : x = j
      · subst hxj; simp [hxi, hg_eq]
      · simp [hxi, hxj]
  have hij_ne : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
  have hinj₁ : Function.Injective rk₁ := by
    intro a b hab
    have hba := hbounds₁ a; have hbb := hbounds₁ b
    have hge : g a = g b := hrk'_inj (by omega)
    dsimp only [rk₁] at hab
    by_cases hai : a = i <;> by_cases hbi : b = i
    · exact hai.trans hbi.symm
    · by_cases hbj : b = j
      · rw [hai, hbj] at hab; simp [hij_ne.symm] at hab
      · have hge_ib : g i = g b := hrk'_inj (by simp [hai, hbi, hbj] at hab; omega)
        exfalso
        rcases Nat.lt_or_gt_of_ne (fun h => hbi (Fin.ext h)) with hlt | hgt
        · exact hg_ne b i hlt (fun h => hij.ne (congrArg Fin.val (congrArg Prod.snd h))) hge_ib.symm
        · exact hg_ne i b hgt (fun h => hbj (congrArg Prod.snd h)) hge_ib
    · by_cases haj : a = j
      · rw [hbi, haj] at hab; simp [hij_ne.symm] at hab
      · have hge_ai : g a = g i := hrk'_inj (by simp [hai, hbi, haj] at hab; omega)
        exfalso
        rcases Nat.lt_or_gt_of_ne (fun h => hai (Fin.ext h)) with hlt | hgt
        · exact hg_ne a i hlt (fun h => hij.ne (congrArg Fin.val (congrArg Prod.snd h))) hge_ai
        · exact hg_ne i a hgt (fun h => haj (congrArg Prod.snd h)) hge_ai.symm
    · by_cases haj : a = j <;> by_cases hbj : b = j
      · exact haj.trans hbj.symm
      · exfalso
        have heq_gi : g i = g b := by rw [hg_eq, ← haj, hge]
        rcases Nat.lt_or_gt_of_ne (fun h => hbi (Fin.ext h)) with hlt | hgt
        · exact hg_ne b i hlt (fun h => hij.ne (congrArg Fin.val (congrArg Prod.snd h))) heq_gi.symm
        · exact hg_ne i b hgt (fun h => hbj (congrArg Prod.snd h)) heq_gi
      · exfalso
        have heq_gi : g a = g i := by rw [hge, hbj, hg_eq]
        rcases Nat.lt_or_gt_of_ne (fun h => hai (Fin.ext h)) with hlt | hgt
        · exact hg_ne a i hlt (fun h => hij.ne (congrArg Fin.val (congrArg Prod.snd h))) heq_gi
        · exact hg_ne i a hgt (fun h => haj (congrArg Prod.snd h)) heq_gi.symm
      · by_contra hne
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact hg_ne a b hlt (fun h => hbj (congrArg Prod.snd h)) hge
        · exact hg_ne b a hgt (fun h => haj (congrArg Prod.snd h)) hge.symm
  have hinj₂ : Function.Injective rk₂ := by
    intro a b hab
    have hba := hbounds₂ a; have hbb := hbounds₂ b
    have hge : g a = g b := hrk'_inj (by omega)
    dsimp only [rk₂] at hab
    by_cases hai : a = i <;> by_cases hbi : b = i
    · exact hai.trans hbi.symm
    · have hbj : b ≠ j := fun hb => by rw [hai, hb] at hab; simp [hij_ne] at hab; omega
      simp [hai, hbi, hbj] at hab; omega
    · have haj : a ≠ j := fun ha => by rw [hbi, ha] at hab; simp [hij_ne] at hab; omega
      simp [hai, hbi, haj] at hab; omega
    · by_cases haj : a = j <;> by_cases hbj : b = j
      · exact haj.trans hbj.symm
      · exfalso
        have heq_gi : g i = g b := by rw [hg_eq, ← haj, hge]
        rcases Nat.lt_or_gt_of_ne (fun h => hbi (Fin.ext h)) with hlt | hgt
        · exact hg_ne b i hlt (fun h => hij.ne (congrArg Fin.val (congrArg Prod.snd h))) heq_gi.symm
        · exact hg_ne i b hgt (fun h => hbj (congrArg Prod.snd h)) heq_gi
      · exfalso
        have heq_gi : g a = g i := by rw [hge, hbj, hg_eq]
        rcases Nat.lt_or_gt_of_ne (fun h => hai (Fin.ext h)) with hlt | hgt
        · exact hg_ne a i hlt (fun h => hij.ne (congrArg Fin.val (congrArg Prod.snd h))) heq_gi
        · exact hg_ne i a hgt (fun h => haj (congrArg Prod.snd h)) heq_gi.symm
      · by_contra hne
        rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
        · exact hg_ne a b hlt (fun h => hbj (congrArg Prod.snd h)) hge
        · exact hg_ne b a hgt (fun h => haj (congrArg Prod.snd h)) hge.symm
  have hrel : ∀ (rk_b : Fin (m + 1) → Nat),
      (∀ x, rk_b x = 2 * rk' (g x) ∨ rk_b x = 2 * rk' (g x) + 1) →
      ∀ a b : Fin (m + 1), a.val < b.val → (a, b) ≠ (i, j) →
      (rk_b a < rk_b b ↔ rk' (g a) < rk' (g b)) := fun rk_b hbnd a b hab hne => by
    have hga := hbnd a; have hgb := hbnd b
    have hgne := hg_ne a b hab hne
    have hrkne : rk' (g a) ≠ rk' (g b) := fun h => hgne (hrk'_inj h)
    omega
  have hagree : ∀ (rk_b : Fin (m + 1) → Nat),
      (∀ x, rk_b x = 2 * rk' (g x) ∨ rk_b x = 2 * rk' (g x) + 1) →
      ∀ e ∈ B, e.eval (dloVec (m + 1) (fun _ => false) rk_b
        (fun a c b => decide (a = s ∧ b = t) && zW c)) = true := by
    intro rk_b hbnd e heB
    have he'_sat := hrk'_sat (linLitAffineMap rGlue e) (List.mem_map.mpr ⟨e, heB, rfl⟩)
    rw [linLitAffineMap_eval] at he'_sat
    rw [← he'_sat]
    refine f2Dot_congr_eq e fun v hv => ?_
    dsimp only [pullbackAffine, rGlue]
    match hd : dloDecode (m + 1) v with
    | .inl (a, b) =>
        have hv_eq : v = dloXVar (m + 1) a b := by rw [← dloVar_decode (m + 1) v, hd]; rfl
        rw [hv_eq] at hv ⊢
        dsimp only
        have hab : a.val < b.val := by
          by_contra hge
          have hbad := hfB_upper e (List.mem_cons_of_mem _ heB) a b (Nat.le_of_not_lt hge)
          rw [hbad] at hv; cases hv
        have hne : (a, b) ≠ (i, j) := fun heq => by
          injection heq with ha hb
          rw [ha, hb, hBv e heB] at hv; cases hv
        have hane : a ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hab
        have hgne : g a ≠ g b := hg_ne a b hab hne
        simp only [hab, ↓reduceIte, Bool.xor_false, dloVec_xVar, hane, hgne]
        exact decide_eq_decide.mpr (hrel rk_b hbnd a b hab hne)
    | .inr (a, c, b) =>
        have hv_eq : v = dloZVar (m + 1) a c b := by rw [← dloVar_decode (m + 1) v, hd]; rfl
        rw [hv_eq] at hv ⊢
        dsimp only
        have hst_c : a = s ∧ b = t ∧ c ≠ s ∧ c ≠ t := by
          by_contra hna
          have hbad := hfB_zOnly e (List.mem_cons_of_mem _ heB) a c b hna
          rw [hbad] at hv; cases hv
        rcases hst_c with ⟨has, hbt, hcs, hct⟩
        have houter : a = s ∧ b = t ∧ c ≠ s ∧ c ≠ t := ⟨has, hbt, hcs, hct⟩
        have hst_ab : decide (a = s ∧ b = t) = true := decide_eq_true ⟨has, hbt⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true houter)]
        by_cases hgc : g c = s' ∨ g c = t'
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hgc)]
          simp only [dloVec_zVar, zW, hst_ab, Bool.true_and, and_self, decide_true]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hgc)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hgc)]
          simp only [dloVec_zVar, zW, Bool.xor_false, hst_ab, Bool.true_and, and_self, decide_true]
          rw [ite_eq_right_of_eq_false _ _ (eq_false hgc)]
  have hB_sat₁ := hagree rk₁ hbounds₁
  have hB_sat₂ := hagree rk₂ hbounds₂
  have hw_inv : ∀ (rk_b : Fin (m + 1) → Nat),
      (∀ x, rk_b x = 2 * rk' (g x) ∨ rk_b x = 2 * rk' (g x) + 1) →
      (rk_b s < rk_b t → ∃ w : Fin (m + 1), w ≠ s ∧ w ≠ t ∧
        rk_b s < rk_b w ∧ rk_b w < rk_b t ∧ zW w = true) ∧
      (∀ w : Fin (m + 1), zW w = true → w ≠ s ∧ w ≠ t ∧ rk_b s < rk_b w ∧ rk_b w < rk_b t) := by
    intro rk_b hbnd
    have hs_b := hbnd s; have ht_b := hbnd t
    have hst_ne : rk' s' ≠ rk' t' := fun h => by
      have := congrArg Fin.val (hrk'_inj h); omega
    refine ⟨fun hst_rk => ?_, fun w hzw => ?_⟩
    · have hst' : rk' s' < rk' t' := by dsimp only [s', t'] at *; omega
      obtain ⟨w', hw's, hw't, hsw', hw't', hzw'⟩ := hdz' hst'
      obtain ⟨w, _, hgw⟩ := hg_surj w'
      have hws : w ≠ s := fun h => hw's (hgw.symm.trans (h ▸ rfl))
      have hwt : w ≠ t := fun h => hw't (hgw.symm.trans (h ▸ rfl))
      have hzw : zW w = true := by
        simp [zW, hgw, hw's, hw't, hzw']
      have hw_b := hbnd w
      rw [hgw] at hw_b
      refine ⟨w, hws, hwt, ?_, ?_, hzw⟩ <;> dsimp only [s', t'] at * <;> omega
    · dsimp only [zW] at hzw
      by_cases hgc : g w = s' ∨ g w = t'
      · simp [hgc] at hzw
      · simp only [hgc, ↓reduceIte] at hzw
        obtain ⟨hgws, hgwt, hsw', hwt'⟩ := hzW'_inv (g w) hzw
        have hws : w ≠ s := fun h => hgc (Or.inl (h ▸ rfl))
        have hwt : w ≠ t := fun h => hgc (Or.inr (h ▸ rfl))
        have hw_b := hbnd w
        refine ⟨hws, hwt, ?_, ?_⟩ <;> dsimp only [s', t'] at * <;> omega
  have hflip : f.eval (dloVec (m + 1) (fun _ => false) rk₁
      (fun a c b => decide (a = s ∧ b = t) && zW c)) =
      !(f.eval (dloVec (m + 1) (fun _ => false) rk₂
      (fun a c b => decide (a = s ∧ b = t) && zW c))) := by
    refine f2Dot_flip_one f hf_v ?_ ?_ fun u hu hfu => ?_
    · have hij_ne : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
      dsimp only [rk₁]
      simp [dloVec_xVar, hij_ne, hij_ne.symm]
    · have hij_ne : i ≠ j := fun h => hij.ne (congrArg Fin.val h)
      dsimp only [rk₂]
      simp [dloVec_xVar, hij_ne, hij_ne.symm]
    · match hd : dloDecode (m + 1) u with
      | .inl (a, b) =>
          have hu_eq : u = dloXVar (m + 1) a b := by rw [← dloVar_decode (m + 1) u, hd]; rfl
          rw [hu_eq] at hu hfu ⊢
          have hab : a.val < b.val := by
            by_contra hge
            have hbad := hfB_upper f List.mem_cons_self a b (Nat.le_of_not_lt hge)
            rw [hbad] at hfu; cases hfu
          have hne : (a, b) ≠ (i, j) := fun heq => by
            injection heq with ha hb
            apply hu; rw [ha, hb]
          have hane : a ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hab
          simp only [dloVec_xVar, hane, ↓reduceIte]
          exact decide_eq_decide.mpr
            ((hrel rk₁ hbounds₁ a b hab hne).trans (hrel rk₂ hbounds₂ a b hab hne).symm)
      | .inr (a, c, b) =>
          have hu_eq : u = dloZVar (m + 1) a c b := by rw [← dloVar_decode (m + 1) u, hd]; rfl
          rw [hu_eq]
          simp [dloVec_zVar]
  cases hf1 : f.eval (dloVec (m + 1) (fun _ => false) rk₁
      (fun a c b => decide (a = s ∧ b = t) && zW c)) with
  | true =>
      obtain ⟨h1, h2⟩ := hw_inv rk₁ hbounds₁
      exact ⟨rk₁, zW, hinj₁, h1, h2, (hsplit _).mpr ⟨hf1, hB_sat₁⟩⟩
  | false =>
      have hf2 : f.eval (dloVec (m + 1) (fun _ => false) rk₂
          (fun a c b => decide (a = s ∧ b = t) && zW c)) = true := by
        rw [hf1] at hflip
        cases hf2' : f.eval (dloVec (m + 1) (fun _ => false) rk₂
            (fun a c b => decide (a = s ∧ b = t) && zW c))
        · rw [hf2'] at hflip; cases hflip
        · rfl
      obtain ⟨h1, h2⟩ := hw_inv rk₂ hbounds₂
      exact ⟨rk₂, zW, hinj₂, h1, h2, (hsplit _).mpr ⟨hf2, hB_sat₂⟩⟩

private theorem dlo_norm_core : ∀ (n : Nat), 3 ≤ n → ∀ (s t : Fin n), s.val < t.val →
    ∀ (eqs : List (LinLit (n * n + n * n * n))),
      eqs.length ≤ n - 3 →
      (∀ e ∈ eqs, ∀ a b : Fin n, b.val ≤ a.val → e.vec (dloXVar n a b) = false) →
      (∀ e ∈ eqs, ∀ a c b : Fin n, ¬ (a = s ∧ b = t ∧ c ≠ s ∧ c ≠ t) →
        e.vec (dloZVar n a c b) = false) →
      (∀ e ∈ eqs, e.eval (dloVec n (fun _ => false) Fin.val (fun _ _ _ => false)) = true) →
      ∃ (rk : Fin n → Nat) (zW : Fin n → Bool),
        Function.Injective rk ∧
        (rk s < rk t → ∃ w : Fin n, w ≠ s ∧ w ≠ t ∧
          rk s < rk w ∧ rk w < rk t ∧ zW w = true) ∧
        (∀ w : Fin n, zW w = true → w ≠ s ∧ w ≠ t ∧ rk s < rk w ∧ rk w < rk t) ∧
        ∀ e ∈ eqs, e.eval
          (dloVec n (fun _ => false) rk (fun a c b => decide (a = s ∧ b = t) && zW c)) = true := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn s t hst eqs hlen hupper hzOnly hσ0
      by_cases hn3 : n = 3
      · subst hn3
        have hnil : eqs = [] := List.length_eq_zero_iff.mp (by omega)
        subst hnil
        let rk : Fin 3 → Nat := fun k => if k = s then 0 else if k = t then 2 else 1
        let zW : Fin 3 → Bool := fun k => decide (k ≠ s ∧ k ≠ t)
        have hinj : Function.Injective rk := by
          intro a b hab
          have ha := a.isLt; have hb := b.isLt
          have hs := s.isLt; have ht := t.isLt
          have hst_ne : s ≠ t := fun h => hst.ne (congrArg Fin.val h)
          dsimp only [rk] at hab
          by_cases has : a = s <;> by_cases hbs : b = s
          · exact has.trans hbs.symm
          · by_cases hbt : b = t <;> simp [has, hbs, hbt, hst_ne.symm] at hab
          · by_cases hat : a = t <;> simp [has, hbs, hat, hst_ne.symm] at hab
          · by_cases hat : a = t <;> by_cases hbt : b = t
            · exact hat.trans hbt.symm
            · simp [has, hbs, hat, hbt, hst_ne, hst_ne.symm] at hab
            · simp [has, hbs, hat, hbt, hst_ne, hst_ne.symm] at hab
            · have h₁ : a.val ≠ s.val := fun h => has (Fin.ext h)
              have h₂ : a.val ≠ t.val := fun h => hat (Fin.ext h)
              have h₃ : b.val ≠ s.val := fun h => hbs (Fin.ext h)
              have h₄ : b.val ≠ t.val := fun h => hbt (Fin.ext h)
              exact Fin.ext (by omega)
        let w₀ : Fin 3 :=
          if s.val ≠ 0 ∧ t.val ≠ 0 then ⟨0, by decide⟩
          else if s.val ≠ 1 ∧ t.val ≠ 1 then ⟨1, by decide⟩
          else ⟨2, by decide⟩
        have hw0_s : w₀ ≠ s := by
          intro h; have hv := congrArg Fin.val h; dsimp only [w₀] at hv
          split_ifs at hv <;> simp only at hv <;> omega
        have hw0_t : w₀ ≠ t := by
          intro h; have hv := congrArg Fin.val h; dsimp only [w₀] at hv
          split_ifs at hv <;> simp only at hv <;> omega
        refine ⟨rk, zW, hinj, ?_, ?_, fun _ h => by cases h⟩
        · intro _; refine ⟨w₀, hw0_s, hw0_t, ?_, ?_, by simp [zW, hw0_s, hw0_t]⟩
          · simp [rk, hw0_s, hw0_t]
          · have hst_ne : s ≠ t := fun h => hst.ne (congrArg Fin.val h)
            simp [rk, hw0_s, hw0_t, hst_ne.symm]
        · intro w hzw
          obtain ⟨hws, hwt⟩ := of_decide_eq_true hzw
          have hst_ne : s ≠ t := fun h => hst.ne (congrArg Fin.val h)
          refine ⟨hws, hwt, ?_, ?_⟩ <;> simp [rk, hws, hwt, hst_ne.symm]
      · have hn4 : 4 ≤ n := by omega
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have hm3 : 3 ≤ m := by omega
        let activePairs := (upperTriPairs (m + 1)).filter fun pr =>
          eqs.any fun e => e.vec (dloXVar (m + 1) pr.1 pr.2)
        let rightPairs := activePairs.filter fun pr => decide (t.val ≤ pr.1.val)
        by_cases hrt : rightPairs ≠ []
        · obtain ⟨pr0, hpr0_mem, hmaxI⟩ :=
            list_max_nat_mem (fun pr : Fin (m + 1) × Fin (m + 1) => pr.1.val) rightPairs hrt
          let i := pr0.1
          let rowPairs := rightPairs.filter fun pr => decide (pr.1 = i)
          have hrow_ne : rowPairs ≠ [] := fun hem => by
            have hm : pr0 ∈ rowPairs := List.mem_filter.mpr ⟨hpr0_mem, decide_eq_true rfl⟩
            rw [hem] at hm; cases hm
          obtain ⟨pr1, hpr1_mem, hminJ⟩ :=
            list_min_nat_mem (fun pr : Fin (m + 1) × Fin (m + 1) => pr.2.val) rowPairs hrow_ne
          have hpr1_rt : pr1 ∈ rightPairs := (List.mem_filter.mp hpr1_mem).1
          have hpr1_i : pr1.1 = i := of_decide_eq_true (List.mem_filter.mp hpr1_mem).2
          have hpr1_act : pr1 ∈ activePairs := (List.mem_filter.mp hpr1_rt).1
          let j := pr1.2
          have hij : i.val < j.val := by
            have h := (mem_upperTriPairs_iff pr1.1 pr1.2).mp (List.mem_filter.mp hpr1_act).1
            rwa [hpr1_i] at h
          have hti : t.val ≤ i.val := by
            have h := of_decide_eq_true (List.mem_filter.mp hpr1_rt).2
            rwa [hpr1_i] at h
          have happ_ij : eqs.any (fun e => e.vec (dloXVar (m + 1) i j)) = true := by
            have h := (List.mem_filter.mp hpr1_act).2
            rwa [← hpr1_i]
          have hclean_eqs : ∀ e ∈ eqs, ∀ a b : Fin (m + 1), a.val < b.val → (a, b) ≠ (i, j) →
              e.vec (dloXVar (m + 1) a b) = true → (glueOrd m i j hij a).val < (glueOrd m i j hij b).val := by
            intro e he a b hab hne hvec
            refine glueOrd_lt_of_clean hij hab ?_
            rintro ⟨hia, hbj⟩
            have hta : t.val ≤ a.val := le_trans hti hia
            have hab_act : (a, b) ∈ activePairs := List.mem_filter.mpr
              ⟨(mem_upperTriPairs_iff a b).mpr hab, List.any_eq_true.mpr ⟨e, he, hvec⟩⟩
            have hab_rt : (a, b) ∈ rightPairs :=
              List.mem_filter.mpr ⟨hab_act, decide_eq_true hta⟩
            have hai : a.val ≤ i.val := hmaxI (a, b) hab_rt
            have ha_eq : a = i := Fin.ext (le_antisymm hai hia)
            have hab_row : (a, b) ∈ rowPairs :=
              List.mem_filter.mpr ⟨hab_rt, decide_eq_true ha_eq⟩
            have hjb : j.val ≤ b.val := hminJ (a, b) hab_row
            exact hne (Prod.ext ha_eq (Fin.ext (le_antisymm hbj hjb)))
          have hg_eq : glueOrd m i j hij i = glueOrd m i j hij j :=
            Fin.ext ((glueOrd_val_lt hij hij).trans (glueOrd_val_eq hij).symm)
          have hg_st : (glueOrd m i j hij s).val < (glueOrd m i j hij t).val := by
            rw [glueOrd_val_lt hij (by omega), glueOrd_val_lt hij (by omega)]; exact hst
          refine dlo_glue_step m hm3 (fun s' t' hst' eqs' h1 h2 h3 h4 =>
              ih m (Nat.lt_succ_self m) hm3 s' t' hst' eqs' h1 h2 h3 h4)
            s t i j j hst hij (glueOrd m i j hij) hg_st hg_eq
            (fun a b => glueOrd_ne_of_ne_pair hij) ?_
            eqs hlen happ_ij hupper hzOnly hclean_eqs hσ0
          · intro w'
            by_cases hbw : w'.val < j.val
            · refine ⟨⟨w'.val, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
                Fin.ext (glueOrd_val_lt hij (by dsimp; omega))⟩
            · have hw'_lt : w'.val < m := w'.isLt
              refine ⟨⟨w'.val + 1, by omega⟩,
                fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
                Fin.ext (glueOrd_val_gt hij (by dsimp; omega))⟩
        · have hright_empty : rightPairs = [] := by
            cases hr : rightPairs with
            | nil => rfl
            | cons x xs => exact absurd (hr ▸ List.cons_ne_nil x xs) hrt
          have hno_right : ∀ a b : Fin (m + 1), t.val ≤ a.val → a.val < b.val →
              ∀ e ∈ eqs, e.vec (dloXVar (m + 1) a b) = false := by
            intro a b hta hab e he
            by_contra hnt
            have hm : (a, b) ∈ rightPairs := List.mem_filter.mpr
              ⟨List.mem_filter.mpr ⟨(mem_upperTriPairs_iff a b).mpr hab,
                List.any_eq_true.mpr ⟨e, he, Bool.eq_true_of_not_eq_false hnt⟩⟩,
               decide_eq_true hta⟩
            rw [hright_empty] at hm; cases hm
          let leftPairs := activePairs.filter fun pr => decide (pr.2.val ≤ s.val)
          by_cases hlt : leftPairs ≠ []
          · obtain ⟨pr0, hpr0_mem, hminJ⟩ :=
              list_min_nat_mem (fun pr : Fin (m + 1) × Fin (m + 1) => pr.2.val) leftPairs hlt
            let j := pr0.2
            let colPairs := leftPairs.filter fun pr => decide (pr.2 = j)
            have hcol_ne : colPairs ≠ [] := fun hem => by
              have hm : pr0 ∈ colPairs := List.mem_filter.mpr ⟨hpr0_mem, decide_eq_true rfl⟩
              rw [hem] at hm; cases hm
            obtain ⟨pr1, hpr1_mem, hmaxI⟩ :=
              list_max_nat_mem (fun pr : Fin (m + 1) × Fin (m + 1) => pr.1.val) colPairs hcol_ne
            have hpr1_lt : pr1 ∈ leftPairs := (List.mem_filter.mp hpr1_mem).1
            have hpr1_j : pr1.2 = j := of_decide_eq_true (List.mem_filter.mp hpr1_mem).2
            have hpr1_act : pr1 ∈ activePairs := (List.mem_filter.mp hpr1_lt).1
            let i := pr1.1
            have hij : i.val < j.val := by
              have h := (mem_upperTriPairs_iff pr1.1 pr1.2).mp (List.mem_filter.mp hpr1_act).1
              rwa [hpr1_j] at h
            have hjs : j.val ≤ s.val := by
              have h := of_decide_eq_true (List.mem_filter.mp hpr1_lt).2
              rwa [hpr1_j] at h
            have happ_ij : eqs.any (fun e => e.vec (dloXVar (m + 1) i j)) = true := by
              have h := (List.mem_filter.mp hpr1_act).2
              rwa [← hpr1_j]
            have hclean_eqs : ∀ e ∈ eqs, ∀ a b : Fin (m + 1), a.val < b.val → (a, b) ≠ (i, j) →
                e.vec (dloXVar (m + 1) a b) = true →
                (glueOrdLeft m i j hij a).val < (glueOrdLeft m i j hij b).val := by
              intro e he a b hab hne hvec
              refine glueOrdLeft_lt_of_clean hij hab ?_
              rintro ⟨hia, hbj⟩
              have hbs : b.val ≤ s.val := le_trans hbj hjs
              have hab_act : (a, b) ∈ activePairs := List.mem_filter.mpr
                ⟨(mem_upperTriPairs_iff a b).mpr hab, List.any_eq_true.mpr ⟨e, he, hvec⟩⟩
              have hab_lt : (a, b) ∈ leftPairs :=
                List.mem_filter.mpr ⟨hab_act, decide_eq_true hbs⟩
              have hjb : j.val ≤ b.val := hminJ (a, b) hab_lt
              have hb_eq : b = j := Fin.ext (le_antisymm hbj hjb)
              have hab_col : (a, b) ∈ colPairs :=
                List.mem_filter.mpr ⟨hab_lt, decide_eq_true hb_eq⟩
              have hai : a.val ≤ i.val := hmaxI (a, b) hab_col
              exact hne (Prod.ext (Fin.ext (le_antisymm hai hia)) hb_eq)
            have hg_eq : glueOrdLeft m i j hij i = glueOrdLeft m i j hij j :=
              Fin.ext ((glueOrdLeft_val_eq hij).trans (glueOrdLeft_val_gt hij hij).symm)
            have hg_st : (glueOrdLeft m i j hij s).val < (glueOrdLeft m i j hij t).val := by
              rw [glueOrdLeft_val_gt hij (by omega), glueOrdLeft_val_gt hij (by omega)]; omega
            refine dlo_glue_step m hm3 (fun s' t' hst' eqs' h1 h2 h3 h4 =>
                ih m (Nat.lt_succ_self m) hm3 s' t' hst' eqs' h1 h2 h3 h4)
              s t i j i hst hij (glueOrdLeft m i j hij) hg_st hg_eq
              (fun a b => glueOrdLeft_ne_of_ne_pair hij) ?_
              eqs hlen happ_ij hupper hzOnly hclean_eqs hσ0
            · intro w'
              by_cases hwi : w'.val < i.val
              · refine ⟨⟨w'.val, by omega⟩, fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
                  Fin.ext (glueOrdLeft_val_lt hij (by dsimp; omega))⟩
              · have hw'_lt : w'.val < m := w'.isLt
                refine ⟨⟨w'.val + 1, by omega⟩,
                  fun h => by have hv := congrArg Fin.val h; dsimp only at hv; omega,
                  Fin.ext (glueOrdLeft_val_gt hij (by dsimp; omega))⟩
          · have hleft_empty : leftPairs = [] := by
              cases hl : leftPairs with
              | nil => rfl
              | cons x xs => exact absurd (hl ▸ List.cons_ne_nil x xs) hlt
            have hno_left : ∀ a b : Fin (m + 1), b.val ≤ s.val → a.val < b.val →
                ∀ e ∈ eqs, e.vec (dloXVar (m + 1) a b) = false := by
              intro a b hbs hab e he
              by_contra hnt
              have hm : (a, b) ∈ leftPairs := List.mem_filter.mpr
                ⟨List.mem_filter.mpr ⟨(mem_upperTriPairs_iff a b).mpr hab,
                  List.any_eq_true.mpr ⟨e, he, Bool.eq_true_of_not_eq_false hnt⟩⟩,
                 decide_eq_true hbs⟩
              rw [hleft_empty] at hm; cases hm
            let rk0 : Fin (m + 1) → Nat := fun x =>
              if x = s then 0 else if x = t then m + 2 else x.val + 1
            have hinj0 : Function.Injective rk0 := by
              intro a b hab
              dsimp only [rk0] at hab
              have hs_ne_t : s ≠ t := fun h => hst.ne (congrArg Fin.val h)
              by_cases has : a = s <;> by_cases hbs : b = s
              · exact has.trans hbs.symm
              · by_cases hbt : b = t <;> simp only [has, hbs, hbt, hs_ne_t.symm, ↓reduceIte] at hab <;> omega
              · by_cases hat : a = t <;> simp only [has, hbs, hat, hs_ne_t.symm, ↓reduceIte] at hab <;> omega
              · by_cases hat : a = t <;> by_cases hbt : b = t
                · exact hat.trans hbt.symm
                · have hs_ne_t : s ≠ t := fun h => hst.ne (congrArg Fin.val h)
                  simp only [has, hbs, hat, hbt, hs_ne_t.symm, ↓reduceIte] at hab
                  have := b.isLt; omega
                · have hs_ne_t : s ≠ t := fun h => hst.ne (congrArg Fin.val h)
                  simp only [has, hbs, hat, hbt, hs_ne_t.symm, ↓reduceIte] at hab
                  have := a.isLt; omega
                · simp only [has, hbs, hat, hbt, ↓reduceIte] at hab
                  exact Fin.ext (by omega)
            let midList := (List.finRange (m + 1)).filter fun k => decide (k ≠ s ∧ k ≠ t)
            let coordsZ := midList.map fun k => dloZVar (m + 1) s k t
            have hnd_mid : midList.Nodup := (List.nodup_finRange (m + 1)).filter _
            have hndZ : coordsZ.Nodup := hnd_mid.map fun k₁ k₂ heq => (dloZVar_injective heq).2.1
            have hlen_mid : midList.length + 2 = m + 1 := by
              have hs_ne_t : s ≠ t := fun h => hst.ne (congrArg Fin.val h)
              have hfilter1 : ∀ (a : Fin (m + 1)) (L : List (Fin (m + 1))), L.Nodup → a ∈ L →
                  (L.filter fun k => decide (k ≠ a)).length + 1 = L.length := by
                intro a L hnd haL
                induction L with
                | nil => cases haL
                | cons y ys ihy =>
                    obtain ⟨hy_nin, hys_nd⟩ := List.nodup_cons.mp hnd
                    rcases List.mem_cons.mp haL with rfl | hya
                    · have hn_mem : ∀ z ∈ ys, decide (z ≠ a) = true := fun z hz =>
                        decide_eq_true fun h => hy_nin (h ▸ hz)
                      simp only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
                        Bool.false_eq_true, ↓reduceIte, List.filter_eq_self.mpr hn_mem, List.length_cons]
                    · have hya_ne : y ≠ a := fun h => hy_nin (h ▸ hya)
                      have hrec := ihy hys_nd hya
                      simp only [List.filter_cons, decide_eq_true hya_ne, ↓reduceIte, List.length_cons]
                      omega
              let L1 := (List.finRange (m + 1)).filter fun k => decide (k ≠ s)
              have hL1_len : L1.length + 1 = m + 1 := by
                simpa [L1, List.length_finRange] using
                  hfilter1 s (List.finRange (m + 1)) (List.nodup_finRange _) (List.mem_finRange s)
              have ht_L1 : t ∈ L1 := List.mem_filter.mpr ⟨List.mem_finRange t, decide_eq_true hs_ne_t.symm⟩
              have hL1_nd : L1.Nodup := (List.nodup_finRange (m + 1)).filter _
              have hL2_len : (L1.filter fun k => decide (k ≠ t)).length + 1 = L1.length :=
                hfilter1 t L1 hL1_nd ht_L1
              have hperm_mid : midList.Perm (L1.filter fun k => decide (k ≠ t)) := by
                refine (List.perm_ext_iff_of_nodup hnd_mid (hL1_nd.filter _)).mpr fun y => ?_
                simp only [midList, L1, List.mem_filter, decide_eq_true_eq]
                exact ⟨fun ⟨hy, hys, hyt⟩ => ⟨⟨hy, hys⟩, hyt⟩,
                  fun ⟨⟨hy, hys⟩, hyt⟩ => ⟨hy, hys, hyt⟩⟩
              rw [hperm_mid.length_eq]; omega
            have hlenZ : eqs.length < coordsZ.length := by
              have hcl : coordsZ.length = m - 1 := by simp [coordsZ]; omega
              omega
            obtain ⟨h_ker, ⟨v₀, hv₀_mem, hv₀_true⟩, hout, hker⟩ :=
              f2_exists_nonzero_supported_hom_of_lt coordsZ hndZ (eqs.map LinLit.vec) (by simpa using hlenZ)
            let zW : Fin (m + 1) → Bool := fun k =>
              decide (k ≠ s ∧ k ≠ t) && h_ker (dloZVar (m + 1) s k t)
            let τ₀ := dloVec (m + 1) (fun _ => false) rk0
              (fun a c b => decide (a = s ∧ b = t) && zW c)
            have hτ0_sat : ∀ e ∈ eqs, e.eval τ₀ = true := fun e he => by
              have hdot : f2Dot e.vec h_ker = false := hker e.vec (List.mem_map.mpr ⟨e, he, rfl⟩)
              have h_eval_σ0_rk : e.eval (dloVec (m + 1) (fun _ => false) rk0 (fun _ _ _ => false)) = true := by
                rw [← hσ0 e he]
                refine f2Dot_congr_eq e fun v hv => ?_
                match hd : dloDecode (m + 1) v with
                | .inr (a, c, b) =>
                    have hv_eq : v = dloZVar (m + 1) a c b := by rw [← dloVar_decode (m + 1) v, hd]; rfl
                    rw [hv_eq]; simp [dloVec_zVar]
                | .inl (a, b) =>
                    have hv_eq : v = dloXVar (m + 1) a b := by rw [← dloVar_decode (m + 1) v, hd]; rfl
                    rw [hv_eq] at hv ⊢
                    have hab : a.val < b.val := by
                      by_contra hge
                      have hbad := hupper e he a b (Nat.le_of_not_lt hge)
                      rw [hbad] at hv; cases hv
                    have hne : a ≠ b := fun h => by subst h; exact Nat.lt_irrefl _ hab
                    have hta : a ≠ t := fun h => by
                      subst h; have := hno_right a b le_rfl hab e he; rw [this] at hv; cases hv
                    have hbs : b ≠ s := fun h => by
                      subst h; have := hno_left a b le_rfl hab e he; rw [this] at hv; cases hv
                    have hrk_eq : rk0 a < rk0 b := by
                      dsimp only [rk0]
                      have hs_ne_t : s ≠ t := fun h => hst.ne (congrArg Fin.val h)
                      by_cases has : a = s <;> by_cases hbt : b = t
                      · simp only [has, hbt, hs_ne_t.symm, ↓reduceIte]; omega
                      · have : b.val < m + 1 := b.isLt; simp [has, hbt, hbs, hs_ne_t.symm]
                      · have : a.val < m + 1 := a.isLt; simp [has, hbs, hta, hbt, hs_ne_t.symm]; omega
                      · simp [has, hbs, hta, hbt, hs_ne_t.symm]; exact hab
                    simp [dloVec_xVar, hne, hab, hrk_eq]
              have hτ0_eq' : τ₀ = f2Add (dloVec (m + 1) (fun _ => false) rk0 (fun _ _ _ => false)) h_ker := by
                funext v
                match hd : dloDecode (m + 1) v with
                | .inl (a, b) =>
                    have hv_eq : v = dloXVar (m + 1) a b := by rw [← dloVar_decode (m + 1) v, hd]; rfl
                    rw [hv_eq]
                    have hne_z : dloXVar (m + 1) a b ∉ coordsZ := fun hm => by
                      obtain ⟨k, _, hk_eq⟩ := List.mem_map.mp hm
                      exact dloXVar_ne_dloZVar a b s k t hk_eq.symm
                    simp [f2Add, τ₀, dloVec_xVar, hout _ hne_z]
                | .inr (a, c, b) =>
                    have hv_eq : v = dloZVar (m + 1) a c b := by rw [← dloVar_decode (m + 1) v, hd]; rfl
                    rw [hv_eq]
                    simp only [f2Add, τ₀, dloVec_zVar, Bool.false_xor]
                    by_cases hcond : a = s ∧ b = t ∧ c ≠ s ∧ c ≠ t
                    · rcases hcond with ⟨has, hbt, hcs, hct⟩
                      simp [zW, has, hbt, hcs, hct]
                    · have hne_z : dloZVar (m + 1) a c b ∉ coordsZ := fun hm => by
                        obtain ⟨k, hk_flt, hk_eq⟩ := List.mem_map.mp hm
                        obtain ⟨rfl, rfl, rfl⟩ := dloZVar_injective hk_eq
                        obtain ⟨hks, hkt⟩ := of_decide_eq_true (List.mem_filter.mp hk_flt).2
                        exact hcond ⟨rfl, rfl, hks, hkt⟩
                      have h0 := hout _ hne_z
                      dsimp only [zW]
                      rw [h0]
                      by_cases hab : a = s ∧ b = t
                      · have hnc : ¬ (c ≠ s ∧ c ≠ t) := fun h => hcond ⟨hab.1, hab.2, h.1, h.2⟩
                        rw [decide_eq_true hab, Bool.true_and, decide_eq_false hnc, Bool.false_and]
                      · rw [decide_eq_false hab, Bool.false_and]
              dsimp only [LinLit.eval] at h_eval_σ0_rk ⊢
              rw [hτ0_eq', f2Dot_add_right_local, hdot, Bool.xor_false]
              exact h_eval_σ0_rk
            obtain ⟨k₀, hk0_flt, hk0_eq⟩ := List.mem_map.mp hv₀_mem
            obtain ⟨hk0_s, hk0_t⟩ := of_decide_eq_true (List.mem_filter.mp hk0_flt).2
            have hk0_zw : zW k₀ = true := by
              have h1 := hk0_eq ▸ hv₀_true
              simp [zW, hk0_s, hk0_t, h1]
            have hbw : ∀ w : Fin (m + 1), w ≠ s → w ≠ t → rk0 s < rk0 w ∧ rk0 w < rk0 t := by
              intro w hws hwt
              have hw_lt := w.isLt
              have hs_ne_t : s ≠ t := fun h => hst.ne (congrArg Fin.val h)
              simp [rk0, hws, hwt, hs_ne_t.symm]; omega
            refine ⟨rk0, zW, hinj0, fun _ => ?_, fun w hzw => ?_, hτ0_sat⟩
            · obtain ⟨h1, h2⟩ := hbw k₀ hk0_s hk0_t
              exact ⟨k₀, hk0_s, hk0_t, h1, h2, hk0_zw⟩
            · obtain ⟨hws, hwt⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hzw).1
              obtain ⟨h1, h2⟩ := hbw w hws hwt
              exact ⟨hws, hwt, h1, h2⟩

/-- **`GOR '24` Proposition 3.8 (repaired, `[GOR24-E1]`):** Given `eqs` (`≤ n - 3` equations) and
a `WORDER_n`-proper solution `σ` setting every `z_{i, k, j} = 0`, for every density clause
`D_{s, t}` there is a `WORDER_n`-proper solution `τ` of `eqs` satisfying `D_{s, t}` with
`τ(z_{i, k, j}) = 1` only when `i = s ∧ j = t`. -/
theorem dlo_prop_3_8 {n : Nat} (hn : 3 ≤ n)
    (eqs : List (LinLit (n * n + n * n * n))) (hlen : eqs.length ≤ n - 3)
    {σ : F2Vec (n * n + n * n * n)} (hσF : IsFProper (worderAxiomsCNF n) σ)
    (hσeq : ∀ e ∈ eqs, e.eval σ = true)
    (hσZ0 : ∀ i k j : Fin n, σ (dloZVar n i k j) = false)
    {s t : Fin n} (hst : s ≠ t) :
    ∃ τ : F2Vec (n * n + n * n * n),
      IsFProper (worderAxiomsCNF n) τ ∧
      (∀ e ∈ eqs, e.eval τ = true) ∧
      (dloDensityClause n s t).eval τ = true ∧
      ∀ i k j : Fin n, τ (dloZVar n i k j) = true → i = s ∧ j = t := by
  by_cases hsat : (dloDensityClause n s t).eval σ = true
  · refine ⟨σ, hσF, hσeq, hsat, fun i k j hz => ?_⟩
    rw [hσZ0] at hz; cases hz
  · have hσ_st : σ (dloXVar n s t) = true := by
      cases hsx : σ (dloXVar n s t)
      · exfalso; apply hsat
        refine (Clause.eval_eq_true_iff _ _).mpr ⟨⟨dloXVar n s t, false⟩, List.mem_cons_self, ?_⟩
        simp [Lit.eval, hsx]
      · rfl
    let σOrd : F2Vec (n * n) := fun v => σ ⟨v.val, by have := v.isLt; omega⟩
    have hσOrdF : IsFProper (orderAxiomsCNF n) σOrd := (worderAxiomsCNF_proper_iff.mp hσF).1
    let π := rankEquiv (orderInDeg n σOrd) (orderInDeg_inj hσOrdF)
    have hπ_lt : ∀ a b : Fin n, a ≠ b → (σ (dloXVar n a b) = true ↔ (π a).val < (π b).val) := by
      intro a b hab
      have hx : σ (dloXVar n a b) = σOrd (gtVar n a b) := rfl
      rw [hx]
      exact (orderInDeg_lt_iff hσOrdF hab).trans (rankEquiv_lt_iff (orderInDeg_inj hσOrdF) a b).symm
    have hπ_st : (π s).val < (π t).val := (hπ_lt s t hst).mp hσ_st
    let diag : Fin n → Bool := fun a => σ (dloXVar n a a)
    let rNorm : Fin (n * n + n * n * n) → Option (Fin (n * n + n * n * n)) × Bool := fun v =>
      match dloDecode n v with
      | .inl (a, b) =>
          if a = b then (none, diag a)
          else if (π a).val < (π b).val then (some (dloXVar n (π a) (π b)), false)
          else (some (dloXVar n (π b) (π a)), true)
      | .inr (a, c, b) =>
          if a = s ∧ b = t ∧ c ≠ s ∧ c ≠ t then (some (dloZVar n (π s) (π c) (π t)), false)
          else (none, false)
    let eqsNorm := eqs.map (linLitAffineMap rNorm)
    have hnorm_len : eqsNorm.length ≤ n - 3 := by simp [eqsNorm, hlen]
    have hnorm_upper : ∀ e ∈ eqsNorm, ∀ a' b' : Fin n, b'.val ≤ a'.val →
        e.vec (dloXVar n a' b') = false := by
      intro e he a' b' hba
      obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
      refine linLitAffineMap_vec_eq_false rNorm e₀ (dloXVar n a' b') fun v _ => ?_
      dsimp only [rNorm]
      match hd : dloDecode n v with
      | .inl (a, b) =>
          dsimp only
          by_cases hab : a = b
          · simp [hab]
          · by_cases hlt : (π a).val < (π b).val
            · simp only [hab, hlt, ↓reduceIte]
              intro hsome; injection hsome with hvar
              obtain ⟨ha', hb'⟩ := dloXVar_injective hvar
              rw [← ha', ← hb'] at hba; omega
            · have hgt : (π b).val < (π a).val := by
                have hne : (π a).val ≠ (π b).val := fun h => hab (π.injective (Fin.ext h))
                omega
              simp only [hab, hlt, ↓reduceIte]
              intro hsome; injection hsome with hvar
              obtain ⟨ha', hb'⟩ := dloXVar_injective hvar
              rw [← ha', ← hb'] at hba; omega
      | .inr (a, c, b) =>
          dsimp only
          split_ifs with hcond
          · intro hsome; injection hsome with hvar
            exact absurd hvar.symm (dloXVar_ne_dloZVar a' b' _ _ _)
          · intro h; cases h
    have hnorm_zOnly : ∀ e ∈ eqsNorm, ∀ a' c' b' : Fin n,
        ¬ (a' = π s ∧ b' = π t ∧ c' ≠ π s ∧ c' ≠ π t) → e.vec (dloZVar n a' c' b') = false := by
      intro e he a' c' b' hna
      obtain ⟨e₀, _, rfl⟩ := List.mem_map.mp he
      refine linLitAffineMap_vec_eq_false rNorm e₀ (dloZVar n a' c' b') fun v _ => ?_
      dsimp only [rNorm]
      match hd : dloDecode n v with
      | .inl (a, b) =>
          dsimp only
          by_cases hab : a = b
          · simp [hab]
          · by_cases hlt : (π a).val < (π b).val
            · simp only [hab, hlt, ↓reduceIte]
              intro hsome; injection hsome with hvar
              exact absurd hvar (dloXVar_ne_dloZVar _ _ _ _ _)
            · simp only [hab, hlt, ↓reduceIte]
              intro hsome; injection hsome with hvar
              exact absurd hvar (dloXVar_ne_dloZVar _ _ _ _ _)
      | .inr (a, c, b) =>
          dsimp only
          split_ifs with hcond
          · intro hsome; injection hsome with hvar
            obtain ⟨ha', hc', hb'⟩ := dloZVar_injective hvar
            exfalso; apply hna
            refine ⟨ha'.symm, hb'.symm, ?_, ?_⟩ <;> intro heq <;>
              [exact hcond.2.2.1 (π.injective (hc'.trans heq));
               exact hcond.2.2.2 (π.injective (hc'.trans heq))]
          · intro h; cases h
    let σ₀ := dloVec n (fun _ => false) Fin.val (fun _ _ _ => false)
    have hnorm_sat : ∀ e ∈ eqsNorm, e.eval σ₀ = true := by
      intro e he
      obtain ⟨e₀, he0, rfl⟩ := List.mem_map.mp he
      rw [linLitAffineMap_eval]
      have hpull : pullbackAffine rNorm σ₀ = σ := by
        funext v
        dsimp only [pullbackAffine, rNorm]
        match hd : dloDecode n v with
        | .inl (a, b) =>
            have hv_eq : v = dloXVar n a b := by rw [← dloVar_decode n v, hd]; rfl
            rw [hv_eq]
            dsimp only
            by_cases hab : a = b
            · simp [hab, diag]
            · by_cases hlt : (π a).val < (π b).val
              · have hpa_ne : π a ≠ π b := fun h => hab (π.injective h)
                simp only [hab, hlt, ↓reduceIte, Bool.xor_false, σ₀, dloVec_xVar, hpa_ne,
                  decide_eq_true hlt]
                exact ((hπ_lt a b hab).mpr hlt).symm
              · have hgt : (π b).val < (π a).val := by
                  have hne : (π a).val ≠ (π b).val := fun h => hab (π.injective (Fin.ext h))
                  omega
                have hpb_ne : π b ≠ π a := fun h => hab (π.injective h.symm)
                simp only [hab, hlt, ↓reduceIte, σ₀, dloVec_xVar, hpb_ne, decide_eq_true hgt]
                cases hs : σ (dloXVar n a b)
                · rfl
                · exfalso; exact absurd ((hπ_lt a b hab).mp hs) hlt
        | .inr (a, c, b) =>
            have hv_eq : v = dloZVar n a c b := by rw [← dloVar_decode n v, hd]; rfl
            rw [hv_eq]
            dsimp only
            split_ifs
            · simp [σ₀, dloVec_zVar, hσZ0 a c b]
            · simp [hσZ0 a c b]
      rw [hpull]
      exact hσeq e₀ he0
    obtain ⟨rk, zW', hrk_inj, hdz, hzW_inv, hrk_sat⟩ :=
      dlo_norm_core n hn (π s) (π t) hπ_st eqsNorm hnorm_len hnorm_upper hnorm_zOnly hnorm_sat
    let zFn : Fin n → Fin n → Fin n → Bool := fun a c b =>
      decide (a = s ∧ b = t ∧ c ≠ s ∧ c ≠ t) && zW' (π c)
    let τ := dloVec n diag (rk ∘ π) zFn
    have hτ_inj : Function.Injective (rk ∘ π) := hrk_inj.comp π.injective
    refine ⟨τ, dloVec_proper diag hτ_inj fun i k j hik hkj hij hzt => ?_, fun e₀ he0 => ?_, ?_, ?_⟩
    · dsimp only [zFn] at hzt
      have hb := Bool.and_eq_true_iff.mp hzt
      obtain ⟨rfl, rfl, _, _⟩ := of_decide_eq_true hb.1
      obtain ⟨_, _, h1, h2⟩ := hzW_inv (π k) hb.2
      exact ⟨h1, h2⟩
    · have hsat' := hrk_sat (linLitAffineMap rNorm e₀) (List.mem_map.mpr ⟨e₀, he0, rfl⟩)
      rw [linLitAffineMap_eval] at hsat'
      have hpull : pullbackAffine rNorm
          (dloVec n (fun _ => false) rk (fun a' c' b' => decide (a' = π s ∧ b' = π t) && zW' c')) = τ := by
        funext v
        dsimp only [pullbackAffine, rNorm, τ, Function.comp_def]
        match hd : dloDecode n v with
        | .inl (a, b) =>
            have hv_eq : v = dloXVar n a b := by rw [← dloVar_decode n v, hd]; rfl
            rw [hv_eq]
            dsimp only
            by_cases hab : a = b
            · simp [hab, dloVec_xVar, diag]
            · have hne : rk (π a) ≠ rk (π b) := fun h => hab (π.injective (hrk_inj h))
              by_cases hlt : (π a).val < (π b).val
              · have hpa_ne : π a ≠ π b := fun h => hab (π.injective h)
                simp [hab, hlt, dloVec_xVar, hpa_ne]
              · have hpb_ne : π b ≠ π a := fun h => hab (π.injective h.symm)
                simp only [hab, hlt, ↓reduceIte, dloVec_xVar, hpb_ne]
                by_cases hrkb : rk (π b) < rk (π a)
                · simp [hrkb, show ¬ rk (π a) < rk (π b) by omega]
                · have hrka : rk (π a) < rk (π b) := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hrkb) hne
                  simp [hrkb, hrka]
        | .inr (a, c, b) =>
            have hv_eq : v = dloZVar n a c b := by rw [← dloVar_decode n v, hd]; rfl
            rw [hv_eq]
            dsimp only
            by_cases hcond : a = s ∧ b = t ∧ c ≠ s ∧ c ≠ t
            · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
              simp only [dloVec_zVar, zFn, Bool.xor_false, decide_eq_true hcond, Bool.true_and,
                eq_self, and_self, decide_true]
            · rw [ite_eq_right_of_eq_false _ _ (eq_false hcond)]
              simp only [dloVec_zVar, zFn, decide_eq_false hcond, Bool.false_and]
      rw [← hpull]; exact hsat'
    · refine (dloVec_eval_density_iff diag hτ_inj zFn hst).mpr ?_
      by_cases hrkst : rk (π t) < rk (π s)
      · exact Or.inl hrkst
      · have hne_st : rk (π s) ≠ rk (π t) := fun h => hst (π.injective (hrk_inj h))
        have hrkst' : rk (π s) < rk (π t) := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hrkst) hne_st
        obtain ⟨w', _, _, _, _, hzw'⟩ := hdz hrkst'
        let w := π.symm w'
        obtain ⟨hws, hwt, _, _⟩ := hzW_inv w' hzw'
        have hws' : w ≠ s := fun h => hws (by simpa [w] using congrArg π h)
        have hwt' : w ≠ t := fun h => hwt (by simpa [w] using congrArg π h)
        exact Or.inr ⟨w, hws', hwt', by simp [zFn, hws', hwt', w, hzw']⟩
    · intro i k j hz
      dsimp only [τ] at hz
      rw [dloVec_zVar] at hz
      dsimp only [zFn] at hz
      obtain ⟨rfl, rfl, _, _⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp hz).1
      exact ⟨rfl, rfl⟩

private def allZTriples (n : Nat) : List (Fin n × Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    (List.finRange n).flatMap fun k =>
      (List.finRange n).map fun j => (i, k, j)

private theorem mem_allZTriples {n : Nat} (i k j : Fin n) :
    (i, k, j) ∈ allZTriples n :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
    List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
      List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩⟩

private theorem nodup_allZTriples (n : Nat) : (allZTriples n).Nodup := by
  dsimp only [allZTriples]
  have h1 : ∀ i : Fin n, ((List.finRange n).flatMap fun k =>
      (List.finRange n).map fun j => (i, k, j)).Nodup := fun i => by
    refine List.nodup_flatMap.mpr ⟨fun k _ => (List.nodup_finRange n).map (fun j₁ j₂ h => ?_), ?_⟩
    · exact congrArg (fun t => t.2.2) h
    · exact (List.nodup_finRange n).pairwise_of_forall_ne fun k₁ _ k₂ _ hne p hp1 hp2 => by
        obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hp1
        obtain ⟨j₂, _, h2⟩ := List.mem_map.mp hp2
        exact hne (congrArg (fun t => t.2.1) h2.symm)
  refine List.nodup_flatMap.mpr ⟨fun i _ => h1 i, ?_⟩
  exact (List.nodup_finRange n).pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp1 hp2 => by
    obtain ⟨k₁, _, hk1⟩ := List.mem_flatMap.mp hp1
    obtain ⟨j₁, _, rfl⟩ := List.mem_map.mp hk1
    obtain ⟨k₂, _, hk2⟩ := List.mem_flatMap.mp hp2
    obtain ⟨j₂, _, h2⟩ := List.mem_map.mp hk2
    exact hne (congrArg Prod.fst h2.symm)

private theorem dlo_min_z_sol {n : Nat}
    (eqs : List (LinLit (n * n + n * n * n))) :
    ∀ (w : Nat) (σ : F2Vec (n * n + n * n * n)),
      IsFProper (worderAxiomsCNF n) σ →
      (∀ e ∈ eqs, e.eval σ = true) →
      ((allZTriples n).filter fun t => σ (dloZVar n t.1 t.2.1 t.2.2)).length ≤ w →
      ∃ σm : F2Vec (n * n + n * n * n),
        IsFProper (worderAxiomsCNF n) σm ∧
        (∀ e ∈ eqs, e.eval σm = true) ∧
        ((allZTriples n).filter fun t => σm (dloZVar n t.1 t.2.1 t.2.2)).length ≤ eqs.length := by
  intro w
  induction w using Nat.strong_induction_on with
  | h w ih =>
      intro σ hσF hσeq hle
      let suppT := (allZTriples n).filter fun t => σ (dloZVar n t.1 t.2.1 t.2.2)
      by_cases hdone : suppT.length ≤ eqs.length
      · exact ⟨σ, hσF, hσeq, hdone⟩
      · let coords := suppT.map fun t => dloZVar n t.1 t.2.1 t.2.2
        have hnd_t : suppT.Nodup := (nodup_allZTriples n).filter _
        have hnd_c : coords.Nodup := hnd_t.map fun t₁ t₂ heq => by
          obtain ⟨h1, h2, h3⟩ := dloZVar_injective heq
          exact Prod.ext h1 (Prod.ext h2 h3)
        have hlen_c : eqs.length < coords.length := by simp [coords]; omega
        obtain ⟨h_ker, ⟨v₀, hv₀_mem, hv₀_true⟩, hout, hker⟩ :=
          f2_exists_nonzero_supported_hom_of_lt coords hnd_c (eqs.map LinLit.vec) (by simpa using hlen_c)
        let σ' := f2Add σ h_ker
        have hσ'F : IsFProper (worderAxiomsCNF n) σ' := by
          have hx_eq : ∀ a b : Fin n, σ' (dloXVar n a b) = σ (dloXVar n a b) := fun a b => by
            have hnin : dloXVar n a b ∉ coords := fun hm => by
              obtain ⟨t, _, hk⟩ := List.mem_map.mp hm
              exact dloXVar_ne_dloZVar a b t.1 t.2.1 t.2.2 hk.symm
            simp [σ', f2Add, hout _ hnin]
          refine worderAxiomsCNF_proper_iff.mpr ⟨?_, ?_⟩
          · have heq : (fun v : Fin (n * n) => σ' ⟨v.val, by have := v.isLt; omega⟩) =
                (fun v : Fin (n * n) => σ ⟨v.val, by have := v.isLt; omega⟩) := by
              funext v
              have hv : (⟨v.val, by have := v.isLt; omega⟩ : Fin (n * n + n * n * n)) =
                  dloXVar n (decodeGtVar n v).1 (decodeGtVar n v).2 := by
                ext; exact (congrArg Fin.val (gtVar_decodeGtVar n v)).symm
              rw [hv, hx_eq]
            rw [heq]
            exact (worderAxiomsCNF_proper_iff.mp hσF).1
          · intro i k j hik hkj hij hzt'
            have hzt : σ (dloZVar n i k j) = true := by
              cases hzs : σ (dloZVar n i k j) with
              | true => rfl
              | false =>
                  have hnin : dloZVar n i k j ∉ coords := fun hm => by
                    obtain ⟨t, ht_flt, hk⟩ := List.mem_map.mp hm
                    obtain ⟨rfl, rfl, rfl⟩ := dloZVar_injective hk
                    have htrue := (List.mem_filter.mp ht_flt).2
                    rw [hzs] at htrue; cases htrue
                  simp [σ', f2Add, hout _ hnin, hzs] at hzt'
            obtain ⟨hx1, hx2⟩ := (worderAxiomsCNF_proper_iff.mp hσF).2 i k j hik hkj hij hzt
            rw [hx_eq i k, hx_eq k j]
            exact ⟨hx1, hx2⟩
        have hσ'eq : ∀ e ∈ eqs, e.eval σ' = true := fun e he => by
          have hdot : f2Dot e.vec h_ker = false := hker e.vec (List.mem_map.mpr ⟨e, he, rfl⟩)
          have h0 := hσeq e he
          dsimp only [LinLit.eval, σ'] at h0 ⊢
          rw [f2Dot_add_right_local, hdot, Bool.xor_false]; exact h0
        let suppT' := (allZTriples n).filter fun t => σ' (dloZVar n t.1 t.2.1 t.2.2)
        have hsub : ∀ t ∈ suppT', t ∈ suppT := fun t ht => by
          obtain ⟨ht_mem, ht_σ'⟩ := List.mem_filter.mp ht
          refine List.mem_filter.mpr ⟨ht_mem, ?_⟩
          cases hzt : σ (dloZVar n t.1 t.2.1 t.2.2) with
          | true => rfl
          | false =>
              have hnin : dloZVar n t.1 t.2.1 t.2.2 ∉ coords := fun hm => by
                obtain ⟨t', ht'_flt, hk⟩ := List.mem_map.mp hm
                obtain ⟨h1, h2, h3⟩ := dloZVar_injective hk
                have hteq : t' = t := Prod.ext h1 (Prod.ext h2 h3)
                subst hteq
                have htrue := (List.mem_filter.mp ht'_flt).2
                rw [hzt] at htrue; cases htrue
              simp [σ', f2Add, hout _ hnin, hzt] at ht_σ'
        obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ := List.mem_map.mp hv₀_mem
        have ht₀_σ : σ (dloZVar n t₀.1 t₀.2.1 t₀.2.2) = true := (List.mem_filter.mp ht₀_mem).2
        have ht₀_nin : t₀ ∉ suppT' := fun hm => by
          have htrue := (List.mem_filter.mp hm).2
          have hf' : h_ker (dloZVar n t₀.1 t₀.2.1 t₀.2.2) = true := ht₀_eq ▸ hv₀_true
          simp [σ', f2Add, ht₀_σ, hf'] at htrue
        have hstrict : suppT'.length < suppT.length := by
          have hnd_t' : (t₀ :: suppT').Nodup := List.nodup_cons.mpr ⟨ht₀_nin, (nodup_allZTriples n).filter _⟩
          have hsub' : ∀ x ∈ t₀ :: suppT', x ∈ suppT := fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact ht₀_mem
            · exact hsub x hx'
          have hle_len := PigeonholeTreeResolution.nodup_length_le_of_subset (t₀ :: suppT') suppT hnd_t' hsub'
          simpa using hle_len
        change suppT.length ≤ w at hle
        exact ih suppT'.length (by omega) σ' hσ'F hσ'eq le_rfl

/-- **`GOR '24` Lemma 3.7 (using repaired Prop 3.8, `[GOR24-E1]`):** `DLO_n` is
`⌊(n - 3) / 3⌋`-extensible with respect to `WORDER_n`. -/
theorem dloCNF_extensible (n : Nat) :
    IsMExtensible (dloCNF n) (worderAxiomsCNF n) ((n - 3) / 3) := by
  refine ⟨fun _ hC => List.mem_append_left _ hC, ?_, ?_⟩
  · refine ⟨dloVec n (fun _ => false) Fin.val (fun _ _ _ => false),
      dloVec_proper _ Fin.val_injective fun _ _ _ _ _ _ hz => by cases hz⟩
  · intro eqs σ hlt hσF hσeq C hC hCF
    rcases List.mem_append.mp hC with hW | hD
    · exact False.elim (hCF hW)
    · obtain ⟨s, _, hD1⟩ := List.mem_flatMap.mp hD
      obtain ⟨t, ht_flt, rfl⟩ := List.mem_map.mp hD1
      have hst : s ≠ t := of_decide_eq_true (List.mem_filter.mp ht_flt).2
      have hn6 : 6 ≤ n := by omega
      have hn3 : 3 ≤ n := by omega
      let supp0 := (allZTriples n).filter fun tr => σ (dloZVar n tr.1 tr.2.1 tr.2.2)
      obtain ⟨σm, hσmF, hσmeq, hσmlen⟩ := dlo_min_z_sol eqs supp0.length σ hσF hσeq le_rfl
      let suppT := (allZTriples n).filter fun tr => σm (dloZVar n tr.1 tr.2.1 tr.2.2)
      let distinctT := suppT.filter fun tr => decide (tr.1 ≠ tr.2.1 ∧ tr.2.1 ≠ tr.2.2 ∧ tr.1 ≠ tr.2.2)
      let xEq1 : Fin n → Fin n → LinLit (n * n + n * n * n) := fun a b =>
        ⟨f2Unit (n * n + n * n * n) (dloXVar n a b), true⟩
      let forcedX := distinctT.flatMap fun tr => [xEq1 tr.1 tr.2.1, xEq1 tr.2.1 tr.2.2]
      let rFixZ : Fin (n * n + n * n * n) → Option (Fin (n * n + n * n * n)) × Bool := fun v =>
        match dloDecode n v with
        | .inl _ => (some v, false)
        | .inr tr => if σm (dloZVar n tr.1 tr.2.1 tr.2.2) then (none, true) else (some v, false)
      let C_eqs := eqs.map (linLitAffineMap rFixZ) ++ forcedX
      have hC_len : C_eqs.length ≤ n - 3 := by
        have hfx : forcedX.length = 2 * distinctT.length := by
          dsimp only [forcedX]
          induction distinctT with
          | nil => rfl
          | cons _ _ ihd => simp [ihd]; omega
        have hdle : distinctT.length ≤ suppT.length := List.length_filter_le _ _
        change suppT.length ≤ eqs.length at hσmlen
        simp only [C_eqs, List.length_append, List.length_map, hfx]
        omega
      let σZero : F2Vec (n * n + n * n * n) := fun v =>
        match dloDecode n v with
        | .inl _ => σm v
        | .inr _ => false
      have hσZero_Z0 : ∀ i k j : Fin n, σZero (dloZVar n i k j) = false := fun i k j => by
        dsimp only [σZero]; rw [dloDecode_dloZVar]
      have hσZero_F : IsFProper (worderAxiomsCNF n) σZero := by
        refine worderAxiomsCNF_proper_iff.mpr ⟨?_, fun i k j _ _ _ hz => by rw [hσZero_Z0] at hz; cases hz⟩
        have heq : (fun v : Fin (n * n) => σZero ⟨v.val, by have := v.isLt; omega⟩) =
            (fun v : Fin (n * n) => σm ⟨v.val, by have := v.isLt; omega⟩) := by
          funext v
          have hv : (⟨v.val, by have := v.isLt; omega⟩ : Fin (n * n + n * n * n)) =
              dloXVar n (decodeGtVar n v).1 (decodeGtVar n v).2 := by
            ext; exact (congrArg Fin.val (gtVar_decodeGtVar n v)).symm
          dsimp only [σZero]
          rw [hv, dloDecode_dloXVar]
        rw [heq]
        exact (worderAxiomsCNF_proper_iff.mp hσmF).1
      have hpull_m : pullbackAffine rFixZ σZero = σm := by
        funext v
        dsimp only [pullbackAffine, rFixZ]
        match hd : dloDecode n v with
        | .inl (a, b) =>
            have hv_eq : v = dloXVar n a b := by rw [← dloVar_decode n v, hd]; rfl
            rw [hv_eq]
            dsimp only [σZero]
            rw [dloDecode_dloXVar]
            exact Bool.xor_false _
        | .inr (a, c, b) =>
            have hv_eq : v = dloZVar n a c b := by rw [← dloVar_decode n v, hd]; rfl
            rw [hv_eq]
            dsimp only
            by_cases hz : σm (dloZVar n a c b) = true
            · simp [hz]
            · simp [hz, σZero, dloDecode_dloZVar]
      have hC_sat : ∀ e ∈ C_eqs, e.eval σZero = true := fun e he => by
        rcases List.mem_append.mp he with he_eqs | he_fx
        · obtain ⟨e₀, he0, rfl⟩ := List.mem_map.mp he_eqs
          rw [linLitAffineMap_eval, hpull_m]
          exact hσmeq e₀ he0
        · obtain ⟨tr, htr_mem, htr_eq⟩ := List.mem_flatMap.mp he_fx
          have htr_sup : tr ∈ suppT := (List.mem_filter.mp htr_mem).1
          obtain ⟨h12, h23, h13⟩ := of_decide_eq_true (List.mem_filter.mp htr_mem).2
          have hzt : σm (dloZVar n tr.1 tr.2.1 tr.2.2) = true := (List.mem_filter.mp htr_sup).2
          obtain ⟨hx1, hx2⟩ := (worderAxiomsCNF_proper_iff.mp hσmF).2 tr.1 tr.2.1 tr.2.2 h12 h23 h13 hzt
          rcases List.mem_cons.mp htr_eq with rfl | hmem'
          · simp only [xEq1, LinLit.eval, f2Dot_unit_left, σZero, dloDecode_dloXVar, hx1]; rfl
          · rcases List.mem_cons.mp hmem' with rfl | hnil
            · simp only [xEq1, LinLit.eval, f2Dot_unit_left, σZero, dloDecode_dloXVar, hx2]; rfl
            · cases hnil
      obtain ⟨τ₀, hτ0F, hτ0eq, hτ0D, _⟩ :=
        dlo_prop_3_8 hn3 C_eqs hC_len hσZero_F hC_sat hσZero_Z0 hst
      let τ := pullbackAffine rFixZ τ₀
      have hτ_x : ∀ a b : Fin n, τ (dloXVar n a b) = τ₀ (dloXVar n a b) := fun a b => by
        dsimp only [τ, pullbackAffine, rFixZ]
        rw [dloDecode_dloXVar]
        exact Bool.xor_false _
      refine ⟨τ, ?_, fun e he => ?_, ?_⟩
      · refine worderAxiomsCNF_proper_iff.mpr ⟨?_, fun i k j hik hkj hij hzt => ?_⟩
        · have heq : (fun v : Fin (n * n) => τ ⟨v.val, by have := v.isLt; omega⟩) =
              (fun v : Fin (n * n) => τ₀ ⟨v.val, by have := v.isLt; omega⟩) := by
            funext v
            have hv : (⟨v.val, by have := v.isLt; omega⟩ : Fin (n * n + n * n * n)) =
                dloXVar n (decodeGtVar n v).1 (decodeGtVar n v).2 := by
              ext; exact (congrArg Fin.val (gtVar_decodeGtVar n v)).symm
            rw [hv, hτ_x]
          rw [heq]
          exact (worderAxiomsCNF_proper_iff.mp hτ0F).1
        · rw [hτ_x i k, hτ_x k j]
          by_cases hzm : σm (dloZVar n i k j) = true
          · have hdt : (i, k, j) ∈ distinctT := List.mem_filter.mpr
              ⟨List.mem_filter.mpr ⟨mem_allZTriples i k j, hzm⟩, decide_eq_true ⟨hik, hkj, hij⟩⟩
            have hm1 : xEq1 i k ∈ C_eqs := List.mem_append_right _
              (List.mem_flatMap.mpr ⟨(i, k, j), hdt, List.mem_cons_self⟩)
            have hm2 : xEq1 k j ∈ C_eqs := List.mem_append_right _
              (List.mem_flatMap.mpr ⟨(i, k, j), hdt, List.mem_cons_of_mem _ List.mem_cons_self⟩)
            have h1 := hτ0eq _ hm1
            have h2 := hτ0eq _ hm2
            simp only [xEq1, LinLit.eval, f2Dot_unit_left] at h1 h2
            cases hx1 : τ₀ (dloXVar n i k) <;> cases hx2 : τ₀ (dloXVar n k j) <;>
              simp [hx1, hx2] at h1 h2 ⊢
          · have hzt0 : τ₀ (dloZVar n i k j) = true := by
              dsimp only [τ, pullbackAffine, rFixZ] at hzt
              rw [dloDecode_dloZVar] at hzt
              simpa [hzm] using hzt
            exact (worderAxiomsCNF_proper_iff.mp hτ0F).2 i k j hik hkj hij hzt0
      · have hsat' := hτ0eq (linLitAffineMap rFixZ e) (List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩))
        rwa [linLitAffineMap_eval] at hsat'
      · rw [Clause.eval_eq_true_iff] at hτ0D ⊢
        obtain ⟨l, hl, hsatl⟩ := hτ0D
        refine ⟨l, hl, ?_⟩
        rcases List.mem_cons.mp hl with rfl | hmap
        · simpa [Lit.eval, hτ_x] using hsatl
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hmap
          dsimp only [Lit.eval] at hsatl ⊢
          dsimp only [τ, pullbackAffine, rFixZ]
          rw [dloDecode_dloZVar]
          by_cases hzm : σm (dloZVar n s k t) = true
          · simp [hzm]
          · simpa [hzm] using hsatl

/-- **`GOR '24` Theorem 3.9 (`[GOR24-E1]`):** Unconditional `2 ^ ⌊(n - 3) / 3⌋` tree-like `Res(⊕)`
size/leaf lower bound and `⌊(n - 3) / 3⌋` semantic/syntactic blackboard `Res(⊕)` space lower bound
for `DLO_n` (explicitly non-vacuous for all `n ≥ 6`). -/
theorem dloCNF_treeResXor_and_space_lb (n : Nat) :
    (∀ π : TreeResXorProof (dloCNF n), 2 ^ ((n - 3) / 3) ≤ π.leaves ∧ 2 ^ ((n - 3) / 3) ≤ π.size) ∧
    (∀ π : ResXorSemSpaceProof (dloCNF n), (n - 3) / 3 ≤ resXorSemClauseSpace π) ∧
    (∀ π : ResXorSpaceProof (dloCNF n), (n - 3) / 3 ≤ resXorClauseSpace π) :=
  ⟨fun π => extensible_treeResXor_lb (dloCNF_extensible n) π,
   fun π => extensible_resXorSemSpace_lb (dloCNF_extensible n) π,
   fun π => extensible_resXorSpace_lb (dloCNF_extensible n) π⟩

/-- Non-vacuity specialization (`6 ≤ n`) of `DLO_n` (`GOR '24` Theorem 3.9, `[GOR24-E1]`):
guarantees `2 ≤ 2 ^ ⌊(n - 3) / 3⌋` tree-like size/leaf count and `1 ≤ ⌊(n - 3) / 3⌋ ≤ Space`. -/
theorem dloCNF_nonvacuous_lb {n : Nat} (hn : 6 ≤ n) :
    1 ≤ (n - 3) / 3 ∧
    (∀ π : TreeResXorProof (dloCNF n), 2 ^ ((n - 3) / 3) ≤ π.size ∧ 2 ≤ π.size) ∧
    (∀ π : ResXorSemSpaceProof (dloCNF n),
      (n - 3) / 3 ≤ resXorSemClauseSpace π ∧ 1 ≤ resXorSemClauseSpace π) := by
  have h1 : 1 ≤ (n - 3) / 3 := by omega
  have h2 : 2 ≤ 2 ^ ((n - 3) / 3) := by
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ ((n - 3) / 3) := Nat.pow_le_pow_right (by decide) h1
  refine ⟨h1, fun π => ?_, fun π => ?_⟩
  · have h := (dloCNF_treeResXor_and_space_lb n).1 π
    exact ⟨h.2, le_trans h2 h.2⟩
  · have h := (dloCNF_treeResXor_and_space_lb n).2.1 π
    exact ⟨h, le_trans h1 h⟩

end DenseLinearOrdering

end PNP.ResXorDLOAndOrderingLowerBounds

