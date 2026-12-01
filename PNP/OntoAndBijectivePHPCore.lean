/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 or MIT licenses as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/
import PNP.PigeonholeTreeResolution
import PNP.DAGResolutionWidthSize
import PNP.AC0FregeTseitinCore
import PNP.IdealProofSystemCore
import PNP.PolynomialCalculusPHPCore
import PNP.AlgebraicProofCore
import PNP.AlgebraicProofSimulations
import PNP.BoundedDepthFregeAndInterpolation
import PNP.RazborovPCPHPLowerBound
import PNP.BussFregePHPPolyProof

/-!
# Onto, Bijective (`OntoFPHP`), & Bounded-Degree Graph Pigeonhole Principles

Formalizes the 4-tier Pigeonhole CNF hierarchy (`PHP`, `FPHP`, `OntoPHP`, `OntoFPHP`),
clause-subset monotonicity lifters across propositional and algebraic proof systems,
bipartite graph bijective pigeonhole formulas `graphBijectivePHPCNF G`, all-ring constant-degree
Nullstellensatz and Polynomial Calculus collapses, and dense `OntoFPHP` polynomial refutations
in Cutting Planes and `LinearIPS`:
-
1. **4-Tier Hierarchy & Subset Lifters:**
   `phpCNF`, `fphpCNF`, `ontoPHPCNF`, and `bijectivePHPCNF` (`= fOntoPhpCNF`), with choice-free
   unsatisfiability and monotone lifting of `TreeResProof`, `DAGResProof`, `CPProof`,
   `AC0FregeRefutation`, `IdealProofSystem.NSProof`, `PolynomialCalculusPHP.PCProof`, and
   `AlgebraicProofCore.PCRProof`.
2. **Bipartite Graph Bijective PHP (`BipartitePHPGraph L R`):**
   Parameterized bipartite graph `graphBijectivePHPCNF G` with pigeon totality, hole
   injectivity, pigeon functionality, and hole surjectivity clauses, choice-free
   unsatisfiability when `R < L`, bounded clause width `max Δ 2`, and linear CNF size.
3. **All-Ring Constant-Degree Algebraic Collapse:**
   For every commutative ring `R` and any `(R_holes + 1, R_holes)` graph `G` of maximum degree
   `Δ`, explicit `NSProof` of degree `≤ Δ` and `O(R_holes)` size (for constant `Δ`) and
   `PolynomialCalculusPHP.PCProof` of degree `≤ max Δ 2` and polynomial size, alongside linear
   degree-`1` `NSProof` on `ontoFPHPAxioms R (n + 1) n`.
4. **Dense `OntoFPHP` Polynomial Upper Bounds:**
   Explicit `O(n^3)` Cutting Planes and all-ring `O(n^4)` `LinearIPS` refutations of dense
   `bijectivePHPCNF n`.
-/

set_option linter.unusedSectionVars false

namespace PNP.OntoAndBijectivePHPCore

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution
open PNP.DAGResolutionWidthSize
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregeTseitinCore
open PNP.IdealProofSystem
open PNP.PolynomialCalculusPHP
open PNP.BoundedDepthFregeAndInterpolation
open PNP.BussFregePHP

/-! ## Section 1: The 4-Tier Pigeonhole CNF Hierarchy & Monotonicity Lifters -/

/-- Functional Pigeonhole Principle CNF (`FPHP_n^{n+1}`): relational `phpCNF n` extended with
functionality clauses `¬x_{i, j₁} ∨ ¬x_{i, j₂}` (`j₁ < j₂`). -/
def fphpCNF (n : Nat) : CNF ((n + 1) * n) :=
  phpCNF n ++ pigeonFuncCNF n

/-- Onto (surjective) Pigeonhole Principle CNF (`OntoPHP_n^{n+1}`): relational `phpCNF n`
extended with hole surjectivity clauses `⋁_{i ≤ n} x_{i, j}`. -/
def ontoPHPCNF (n : Nat) : CNF ((n + 1) * n) :=
  phpCNF n ++ ontoHoleCNF n

/-- Bijective Functional-Onto Pigeonhole Principle CNF (`OntoFPHP_n^{n+1}`): matches
`fOntoPhpCNF n = phpCNF n ++ ontoHoleCNF n ++ pigeonFuncCNF n`. -/
def bijectivePHPCNF (n : Nat) : CNF ((n + 1) * n) :=
  fOntoPhpCNF n

/-- Every clause of `phpCNF n` belongs to `fphpCNF n`. -/
theorem phpCNF_subset_fphpCNF (n : Nat) :
    ∀ c ∈ phpCNF n, c ∈ fphpCNF n :=
  fun _ hc => List.mem_append_left _ hc

/-- Every clause of `phpCNF n` belongs to `ontoPHPCNF n`. -/
theorem phpCNF_subset_ontoPHPCNF (n : Nat) :
    ∀ c ∈ phpCNF n, c ∈ ontoPHPCNF n :=
  fun _ hc => List.mem_append_left _ hc

/-- Every clause of `fphpCNF n` belongs to `bijectivePHPCNF n`. -/
theorem fphpCNF_subset_bijectivePHPCNF (n : Nat) :
    ∀ c ∈ fphpCNF n, c ∈ bijectivePHPCNF n := by
  intro c hc
  rcases List.mem_append.mp hc with hphp | hfunc
  · exact List.mem_append_left _ (List.mem_append_left _ hphp)
  · exact List.mem_append_right _ hfunc

/-- Every clause of `ontoPHPCNF n` belongs to `bijectivePHPCNF n`. -/
theorem ontoPHPCNF_subset_bijectivePHPCNF (n : Nat) :
    ∀ c ∈ ontoPHPCNF n, c ∈ bijectivePHPCNF n := by
  intro c hc
  rcases List.mem_append.mp hc with hphp | honto
  · exact List.mem_append_left _ (List.mem_append_left _ hphp)
  · exact List.mem_append_left _ (List.mem_append_right _ honto)

/-- Every clause of `phpCNF n` belongs to `bijectivePHPCNF n`. -/
theorem phpCNF_subset_bijectivePHPCNF (n : Nat) :
    ∀ c ∈ phpCNF n, c ∈ bijectivePHPCNF n :=
  fun c hc => fphpCNF_subset_bijectivePHPCNF n c (phpCNF_subset_fphpCNF n c hc)

/-- Clause-subset monotonicity of CNF unsatisfiability (`100%` `Classical.choice`-free). -/
theorem cnf_unsat_of_subset {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (hu : cnf₁.Unsatisfiable) :
    cnf₂.Unsatisfiable := by
  intro a
  cases hev : cnf₂.eval a with
  | false => rfl
  | true =>
      have hev₁ : cnf₁.eval a = true :=
        (CNF.eval_eq_true_iff cnf₁ a).mpr fun c hc =>
          (CNF.eval_eq_true_iff cnf₂ a).mp hev c (hsub c hc)
      have hfalse := hu a
      rw [hev₁] at hfalse
      cases hfalse

/-- `fphpCNF n` is unsatisfiable (`[propext, Quot.sound]`). -/
theorem fphpCNF_unsat (n : Nat) : (fphpCNF n).Unsatisfiable :=
  cnf_unsat_of_subset (phpCNF_subset_fphpCNF n) (phpCNF_unsat n)

/-- `ontoPHPCNF n` is unsatisfiable (`[propext, Quot.sound]`). -/
theorem ontoPHPCNF_unsat (n : Nat) : (ontoPHPCNF n).Unsatisfiable :=
  cnf_unsat_of_subset (phpCNF_subset_ontoPHPCNF n) (phpCNF_unsat n)

/-- `bijectivePHPCNF n` is unsatisfiable (`[propext, Quot.sound]`). -/
theorem bijectivePHPCNF_unsat (n : Nat) : (bijectivePHPCNF n).Unsatisfiable :=
  cnf_unsat_of_subset (phpCNF_subset_bijectivePHPCNF n) (phpCNF_unsat n)

/-- Upper bound on the literal-weighted `cnfSize` of `bijectivePHPCNF n`:
at most `12 * (n + 2) ^ 3`. -/
theorem cnfSize_bijectivePHPCNF_le (n : Nat) :
    cnfSize (bijectivePHPCNF n) ≤ 12 * (n + 2) ^ 3 := by
  have hphp := cnfSize_phpCNF_le n
  have honto : cnfSize (ontoHoleCNF n) ≤ n * (n + 2) := by
    have h := cnfSize_le (n + 2) (ontoHoleCNF n) fun c hc => by
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hc
      simp [ontoHoleClause]
    have hlen : (ontoHoleCNF n).length = n := by
      simp [ontoHoleCNF]
    rw [hlen] at h
    exact h
  have hfuncLen : (pigeonFuncCNF n).length ≤ (n + 1) * (n * n) := by
    unfold pigeonFuncCNF
    have h := length_flatMap_le (fun i : Fin (n + 1) =>
      (List.finRange n).flatMap fun j₁ =>
        ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
          pigeonFuncClause n i j₁ j₂) (n * n) (List.finRange (n + 1)) fun i _ => by
      have hi := length_flatMap_le (fun j₁ : Fin n =>
        ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
          pigeonFuncClause n i j₁ j₂) n (List.finRange n) fun j₁ _ => by
        have hfl : ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).length ≤ n :=
          Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
        simpa [List.length_map] using hfl
      simpa [List.length_finRange] using hi
    simpa [List.length_finRange] using h
  have hfunc : cnfSize (pigeonFuncCNF n) ≤ (n + 1) * (n * n) * 3 := by
    have h := cnfSize_le 3 (pigeonFuncCNF n) fun c hc => by
      obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hc
      obtain ⟨j₁, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp h2
      exact Nat.le_refl 3
    exact Nat.le_trans h (Nat.mul_le_mul_right 3 hfuncLen)
  have hcube : (n + 1) * (n * n) * 3 ≤ 3 * (n + 2) ^ 3 := by
    have h1 : n ≤ n + 2 := by omega
    have h2 : n + 1 ≤ n + 2 := by omega
    calc (n + 1) * (n * n) * 3
        ≤ (n + 2) * ((n + 2) * (n + 2)) * 3 :=
          Nat.mul_le_mul_right 3 (Nat.mul_le_mul h2 (Nat.mul_le_mul h1 h1))
      _ = 3 * (n + 2) ^ 3 := by ring
  have honto_cube : n * (n + 2) ≤ (n + 2) ^ 3 := by
    have hsq : n ≤ (n + 2) ^ 2 := by
      nlinarith
    calc n * (n + 2) ≤ (n + 2) ^ 2 * (n + 2) := Nat.mul_le_mul_right (n + 2) hsq
      _ = (n + 2) ^ 3 := by ring
  unfold bijectivePHPCNF fOntoPhpCNF
  rw [cnfSize_append, cnfSize_append]
  omega

/-- Every clause of `bijectivePHPCNF n` has length at most `n + 1`. -/
theorem bijectivePHPCNF_width_le (n : Nat) :
    ∀ c ∈ bijectivePHPCNF n, c.length ≤ n + 1 := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | hfunc
  · rcases List.mem_append.mp h1 with hphp | honto
    · rcases List.mem_append.mp hphp with htot | hinj
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
        simp [phpTotalityClause]
      · obtain ⟨i₁, _, h2⟩ := List.mem_flatMap.mp hinj
        obtain ⟨i₂, _, h3⟩ := List.mem_flatMap.mp h2
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp h3
        cases n with
        | zero => exact Fin.elim0 j
        | succ m =>
            change (phpInjectivityClause (m + 1) i₁ i₂ j).length ≤ m + 2
            simp [phpInjectivityClause]
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp honto
      simp [ontoHoleClause]
  · obtain ⟨i, _, h2⟩ := List.mem_flatMap.mp hfunc
    obtain ⟨j₁, _, h3⟩ := List.mem_flatMap.mp h2
    obtain ⟨j₂, _, rfl⟩ := List.mem_map.mp h3
    cases n with
    | zero => exact Fin.elim0 j₁
    | succ m =>
        change (pigeonFuncClause (m + 1) i j₁ j₂).length ≤ m + 2
        simp [pigeonFuncClause]

-- Computable first index of a clause `c` inside a list `xs`.
private def clauseIndexIn {n : Nat} (c : Clause n) : List (Clause n) → Nat
  | [] => 0
  | x :: xs => if c = x then 0 else clauseIndexIn c xs + 1

private theorem clauseIndexIn_spec {n : Nat} (c : Clause n) :
    ∀ (xs : List (Clause n)), c ∈ xs →
      ∃ hlt : clauseIndexIn c xs < xs.length, xs[clauseIndexIn c xs]'hlt = c
  | [], h => nomatch h
  | x :: xs, h => by
      by_cases hcx : c = x
      · subst hcx
        refine ⟨by simp [clauseIndexIn], ?_⟩
        simp [clauseIndexIn]
      · have hxs : c ∈ xs := by
          rcases List.mem_cons.mp h with rfl | hr
          · exact absurd rfl hcx
          · exact hr
        obtain ⟨hlt, heq⟩ := clauseIndexIn_spec c xs hxs
        refine ⟨by simp [clauseIndexIn, hcx, hlt], ?_⟩
        simp [clauseIndexIn, hcx, heq]

/-- Lift a `TreeResProof` from `cnf₁` to any superset `cnf₂`, preserving the exact tree. -/
def treeResProof_lift_subset {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (t : TreeResProof cnf₁) :
    TreeResProof cnf₂ :=
  { tree := t.tree
    valid := by
      have hmono : ∀ (tr : TreeResTree n), tr.isValid cnf₁ = true → tr.isValid cnf₂ = true := by
        intro tr
        induction tr with
        | leaf c =>
            intro hv
            exact decide_eq_true (hsub c (of_decide_eq_true hv))
        | resolve v c l r ihL ihR =>
            intro hv
            simp only [TreeResTree.isValid, Bool.and_eq_true] at hv ⊢
            exact ⟨⟨⟨⟨⟨ihL hv.1.1.1.1.1, ihR hv.1.1.1.1.2⟩, hv.1.1.1.2⟩,
              hv.1.1.2⟩, hv.1.2⟩, hv.2⟩
      exact hmono t.tree t.valid
    root_nil := t.root_nil }

/-- Lift a `DAGResProof` from `cnf₁` to any superset `cnf₂`, preserving steps, size, and width. -/
def dagResProof_lift_subset {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (π : DAGResProof cnf₁) :
    DAGResProof cnf₂ :=
  { steps := π.steps
    valid := by
      have hmono : ∀ (ss : List (DAGResStep n)) (prev : List (Clause n)),
          dagStepsValid cnf₁ prev ss = true → dagStepsValid cnf₂ prev ss = true := by
        intro ss
        induction ss with
        | nil => intro _ hv; exact hv
        | cons s ss ih =>
            intro prev hv
            simp only [dagStepsValid, Bool.and_eq_true] at hv ⊢
            have hs : s.isValid cnf₂ prev = true := by
              cases s with
              | axiomClause c => exact decide_eq_true (hsub c (of_decide_eq_true hv.1))
              | weaken _ _ => exact hv.1
              | resolve _ _ _ _ => exact hv.1
            exact ⟨hs, ih (prev ++ [s.clause]) hv.2⟩
      exact hmono π.steps [] π.valid
    nonempty := π.nonempty
    last_nil := π.last_nil }

/-- Lift a Cutting Planes refutation `CPProof` from `cnf₁` to any superset `cnf₂`,
preserving steps and proof size. -/
def cpProof_lift_subset {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (π : CPProof cnf₁) :
    CPProof cnf₂ :=
  { steps := π.steps
    valid := by
      have hmono : ∀ (ss : List (CPStep n)) (prev : List (CPLineq n)),
          cpStepsValid cnf₁ prev ss = true → cpStepsValid cnf₂ prev ss = true := by
        intro ss
        induction ss with
        | nil => intro _ hv; exact hv
        | cons s ss ih =>
            intro prev hv
            simp only [cpStepsValid, Bool.and_eq_true] at hv ⊢
            have hs : s.isValid cnf₂ prev = true := by
              cases s with
              | axiomNonneg _ => exact hv.1
              | axiomUpper _ => exact hv.1
              | axiomClause c => exact decide_eq_true (hsub c (of_decide_eq_true hv.1))
              | add _ _ => exact hv.1
              | scale _ _ => exact hv.1
              | div _ _ => exact hv.1
            exact ⟨hs, ih (prev ++ [s.ineq prev]) hv.2⟩
      exact hmono π.steps [] π.valid
    nonempty := π.nonempty
    last_contra := π.last_contra }

/-- Lift an `AC0FregeRefutation` from `cnf₁` to any superset `cnf₂`, preserving steps, depth,
and symbol size. -/
def ac0FregeRefutation_lift_subset {n d : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (π : AC0FregeRefutation cnf₁ d) :
    AC0FregeRefutation cnf₂ d :=
  { steps := π.steps
    valid := by
      have hmono : ∀ (ss : List (AC0FregeStep n)) (prev : List (AC0Sequent n)),
          ac0FregeStepsValid cnf₁ prev ss = true → ac0FregeStepsValid cnf₂ prev ss = true := by
        intro ss
        induction ss with
        | nil => intro _ hv; exact hv
        | cons s ss ih =>
            intro prev hv
            simp only [ac0FregeStepsValid, Bool.and_eq_true] at hv ⊢
            have hs : s.isValid cnf₂ prev = true := by
              cases s with
              | hyp c => exact decide_eq_true (hsub c (of_decide_eq_true hv.1))
              | ax _ | constFalseL | constTrueR | struct _ _ _ | cut _ _ _ _ _
              | negL _ _ _ _ | negR _ _ _ _ | andL _ _ _ _ _ | andR _ _ _ _
              | orL _ _ _ _ | orR _ _ _ _ _ => exact hv.1
            exact ⟨hs, ih (prev ++ [s.sequent]) hv.2⟩
      exact hmono π.steps [] π.valid
    nonempty := π.nonempty
    last_eq := π.last_eq
    depth_le := π.depth_le
    no_xor := π.no_xor }

-- Helper: `SparsePoly.evalHom` is additive under list concatenation `++`.
private theorem sparsePoly_evalHom_append {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (p q : SparsePoly R n) (x : Fin n → S) :
    (p ++ q).evalHom ι x = p.evalHom ι x + q.evalHom ι x := by
  simp [SparsePoly.evalHom]

-- Helper: `SparsePoly.symbolSize` is additive under list concatenation `++`.
private theorem sparsePoly_symbolSize_append {R : Type} {n : Nat}
    (p q : SparsePoly R n) :
    (p ++ q).symbolSize = p.symbolSize + q.symbolSize := by
  simp [SparsePoly.symbolSize]

-- Helper: `sparsePolyToMvPoly` maps `++` to polynomial addition.
private theorem sparsePolyToMvPoly_append {R : Type} [CommRing R] {n : Nat}
    (p q : SparsePoly R n) :
    sparsePolyToMvPoly (p ++ q) = sparsePolyToMvPoly p + sparsePolyToMvPoly q :=
  sparsePoly_evalHom_append MvPolynomial.C p q MvPolynomial.X

-- Helper: product degree of a concatenated `SparsePoly` list respects a uniform bound `D`.
private theorem flatMap_deg_add_le {R : Type} [CommRing R] {n : Nat} {α : Type}
    (f : α → SparsePoly R n) (aDeg D : Nat) :
    ∀ (us : List α),
      (∀ u ∈ us, sparsePolyToMvPoly (f u) = 0 ∨
        (sparsePolyToMvPoly (f u)).totalDegree + aDeg ≤ D) →
      sparsePolyToMvPoly (us.flatMap f) = 0 ∨
        (sparsePolyToMvPoly (us.flatMap f)).totalDegree + aDeg ≤ D
  | [], _ => Or.inl (by simp [sparsePolyToMvPoly, SparsePoly.evalHom])
  | u :: us, hf => by
      have ih := flatMap_deg_add_le f aDeg D us (fun v hv => hf v (List.mem_cons_of_mem _ hv))
      have hu := hf u List.mem_cons_self
      simp only [List.flatMap_cons, sparsePolyToMvPoly_append]
      by_cases h0 : sparsePolyToMvPoly (f u) + sparsePolyToMvPoly (us.flatMap f) = 0
      · exact Or.inl h0
      · right
        rcases hu with hu0 | hu_le
        · rw [hu0, zero_add] at h0 ⊢
          rcases ih with h1 | h1
          · exact absurd h1 h0
          · exact h1
        · rcases ih with h1 | h1
          · rw [h1, add_zero] at h0 ⊢
            exact hu_le
          · have hadd := MvPolynomial.totalDegree_add
              (sparsePolyToMvPoly (f u)) (sparsePolyToMvPoly (us.flatMap f))
            have hmax : max (sparsePolyToMvPoly (f u)).totalDegree
                (sparsePolyToMvPoly (us.flatMap f)).totalDegree + aDeg ≤ D := by
              omega
            omega

-- Helper: `symbolSize` of `us.flatMap f` equals the sum of `SparsePoly.symbolSize (f u)`.
private theorem symbolSize_flatMap {R : Type} {n : Nat} {α : Type} (f : α → SparsePoly R n) :
    ∀ us : List α,
      SparsePoly.symbolSize (us.flatMap f) = (us.map fun u => SparsePoly.symbolSize (f u)).sum
  | [] => rfl
  | u :: us => by
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons]
      rw [sparsePoly_symbolSize_append, symbolSize_flatMap f us]

-- Helper: summing filtered sums over `Fin M` reconstructs the full sum over `List.finRange L`.
private theorem sum_filter_finRange_eq {S : Type} [AddCommMonoid S] {L M : Nat}
    (g : Fin L → Nat) (hg : ∀ j : Fin L, g j < M) (f : Fin L → S) :
    ((List.finRange M).map fun k =>
      (((List.finRange L).filter fun j => decide (g j = k.val)).map f).sum).sum =
      ((List.finRange L).map f).sum := by
  classical
  have hfinSum : ∀ (N : Nat) (h : Fin N → S),
      ((List.finRange N).map h).sum = ∑ i : Fin N, h i := by
    intro N h
    let s : Finset (Fin N) := ⟨↑(List.finRange N), List.nodup_finRange N⟩
    have hs_univ : s = Finset.univ := by
      ext x
      change x ∈ (↑(List.finRange N) : Multiset (Fin N)) ↔ x ∈ Finset.univ
      simp
    rw [← hs_univ, Finset.sum_eq_multiset_sum]
    simp [s]
  have h1 : ∀ k : Fin M,
      (((List.finRange L).filter fun j => decide (g j = k.val)).map f).sum =
        ∑ j : Fin L, if g j = k.val then f j else 0 := by
    intro k
    have hfold : ∀ (xs : List (Fin L)),
        ((xs.filter fun j => decide (g j = k.val)).map f).sum =
          (xs.map fun j => if g j = k.val then f j else 0).sum := by
      intro xs
      induction xs with
      | nil => simp
      | cons x xs ih =>
          by_cases hx : g x = k.val
          · simp [hx, ih]
          · simp [hx, ih]
    rw [hfold]
    exact hfinSum L (fun j => if g j = k.val then f j else 0)
  rw [hfinSum L f]
  trans ((List.finRange M).map fun k => ∑ j : Fin L, if g j = k.val then f j else 0).sum
  · apply congrArg List.sum
    apply List.map_congr_left
    intro k _
    exact h1 k
  rw [hfinSum M _, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hiff : ∀ x : Fin M, (g j = x.val) ↔ (x = ⟨g j, hg j⟩) := fun x =>
    ⟨fun h => Fin.ext h.symm, fun h => (congrArg Fin.val h).symm⟩
  have heq : (∑ x : Fin M, if g j = x.val then f j else 0) =
      ∑ x : Fin M, if x = ⟨g j, hg j⟩ then f j else 0 := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [hiff x]
  rw [heq]
  simp

/-- Lift an `NSProof` over `cnfToPolySystem R cnf₁` to `cnfToPolySystem R cnf₂` whenever
`cnf₁ ⊆ cnf₂`, preserving Nullstellensatz degree and adding at most `cnf₂.length`. -/
noncomputable def nsProof_lift_subset {R : Type} [CommRing R] {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (π : NSProof R (cnfToPolySystem R cnf₁)) :
    NSProof R (cnfToPolySystem R cnf₂) :=
  let targetIdx : Fin cnf₁.length → Nat := fun j => clauseIndexIn (cnf₁[j.val]'j.isLt) cnf₂
  let polyAt : Fin cnf₁.length → SparsePoly R n := fun j =>
    π.axPolys[j.val]'(by rw [π.axLen]; simp only [cnfToPolySystem, List.length_map]; exact j.isLt)
  let axPolys₂ : List (SparsePoly R n) :=
    (List.finRange cnf₂.length).map fun k =>
      ((List.finRange cnf₁.length).filter fun j =>
        decide (targetIdx j = k.val)).flatMap polyAt
  { axPolys := axPolys₂
    axLen := by simp [axPolys₂, cnfToPolySystem]
    boolPolys := π.boolPolys
    sum_eq_one := fun {S} [CommRing S] ι x => by
      have hsum := π.sum_eq_one ι x
      rw [← hsum]
      congr 1
      let sys₂ := cnfToPolySystem R cnf₂
      have hterm :
          ((List.finRange sys₂.length).map fun k =>
            SparsePoly.evalHom ι
              (axPolys₂[k.val]'(by
                simp only [axPolys₂, sys₂, cnfToPolySystem, List.length_map, List.length_finRange]
                simpa [sys₂, cnfToPolySystem] using k.isLt)) x *
              (sys₂[k.val]'k.isLt).evalHom ι x) =
          ((List.finRange cnf₂.length).map fun k =>
            (((List.finRange cnf₁.length).filter fun j =>
              decide (targetIdx j = k.val)).map fun j =>
                SparsePoly.evalHom ι (polyAt j) x *
                  (clauseToCircuit R cnf₁[j.val]).evalHom ι x).sum) := by
        refine List.ext_getElem (by simp [sys₂, cnfToPolySystem]) fun k hk1 hk2 => ?_
        have hk₂ : k < cnf₂.length := by simpa [sys₂, cnfToPolySystem] using hk1
        simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast]
        have hax_eq : axPolys₂[k]'(by simp [axPolys₂]; exact hk₂) =
            ((List.finRange cnf₁.length).filter fun j =>
              decide (targetIdx j = k)).flatMap polyAt := by
          simp [axPolys₂]
        have hcirc : (sys₂[k]'(by simp [sys₂, cnfToPolySystem]; exact hk₂)) =
            clauseToCircuit R cnf₂[k] := by
          simp [sys₂, cnfToPolySystem]
        rw [hax_eq, hcirc]
        clear hk1 hk2 hax_eq hcirc
        let js := (List.finRange cnf₁.length).filter fun j => decide (targetIdx j = k)
        have hjs : ∀ j ∈ js, cnf₂[k] = cnf₁[j.val] := by
          intro j hj
          have hjf : targetIdx j = k := of_decide_eq_true (List.mem_filter.mp hj).2
          have hmem : cnf₁[j.val] ∈ cnf₂ := hsub cnf₁[j.val] (List.getElem_mem _)
          obtain ⟨_, heq⟩ := clauseIndexIn_spec cnf₁[j.val] cnf₂ hmem
          have heqidx : targetIdx j = clauseIndexIn cnf₁[j.val] cnf₂ := rfl
          subst hjf
          simpa [heqidx] using heq
        have hflat : ∀ xs : List (Fin cnf₁.length),
            (∀ j ∈ xs, cnf₂[k] = cnf₁[j.val]) →
            SparsePoly.evalHom ι (xs.flatMap polyAt) x *
              (clauseToCircuit R cnf₂[k]).evalHom ι x =
            (xs.map fun j =>
              SparsePoly.evalHom ι (polyAt j) x *
                (clauseToCircuit R cnf₁[j.val]).evalHom ι x).sum := by
          intro xs
          induction xs with
          | nil => intro _; simp [SparsePoly.evalHom]
          | cons j jr ih =>
              intro hxs
              simp only [List.flatMap_cons, sparsePoly_evalHom_append, add_mul,
                List.map_cons, List.sum_cons]
              congr 1
              · rw [hxs j List.mem_cons_self]
              · exact ih fun j' hj' => hxs j' (List.mem_cons_of_mem _ hj')
        exact hflat js hjs
      rw [hterm]
      have hgt : ∀ j : Fin cnf₁.length, targetIdx j < cnf₂.length := fun j =>
        (clauseIndexIn_spec cnf₁[j.val] cnf₂ (hsub _ (List.getElem_mem _))).1
      rw [sum_filter_finRange_eq targetIdx hgt
        (fun j => SparsePoly.evalHom ι (polyAt j) x *
          (clauseToCircuit R cnf₁[j.val]).evalHom ι x)]
      refine congrArg List.sum (List.ext_getElem (by simp [cnfToPolySystem]) fun j _ hj2 => ?_)
      simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, cnfToPolySystem, polyAt] }

private theorem nsProof_lift_subset_axPolys_getElem {R : Type} [CommRing R] {n : Nat}
    {cnf₁ cnf₂ : CNF n} (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂)
    (π : NSProof R (cnfToPolySystem R cnf₁)) (k : Nat)
    (hk₁ : k < (nsProof_lift_subset hsub π).axPolys.length) (hk₂ : k < cnf₂.length) :
    (nsProof_lift_subset hsub π).axPolys[k]'hk₁ =
      ((List.finRange cnf₁.length).filter fun j =>
        decide (clauseIndexIn (cnf₁[j.val]'j.isLt) cnf₂ = k)).flatMap
          (fun j =>
            π.axPolys[j.val]'(by rw [π.axLen]; simp only [cnfToPolySystem, List.length_map]; exact j.isLt)) := by
  have heq : (nsProof_lift_subset hsub π).axPolys[k]'hk₁ = (nsProof_lift_subset hsub π).axPolys.getD k [] :=
    (List.getD_eq_getElem _ _ hk₁).symm
  rw [heq]
  dsimp only [nsProof_lift_subset]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hk₂]), List.getElem_map, List.getElem_finRange]
  rfl

/-- `nsProof_lift_subset` preserves Nullstellensatz degree: `degree ≤ π.degree`. -/
theorem nsProof_lift_subset_degree_le {R : Type} [CommRing R] {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (π : NSProof R (cnfToPolySystem R cnf₁)) :
    (nsProof_lift_subset hsub π).degree ≤ π.degree := by
  let _ := Classical.propDecidable
  let sys₁ := cnfToPolySystem R cnf₁; let sys₂ := cnfToPolySystem R cnf₂
  change (nsProof_lift_subset hsub π).degree ≤ π.degree; conv_lhs => unfold NSProof.degree
  apply max_le
  · apply foldr_max_le fun d hd => ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hd; dsimp only
    split_ifs with h0
    · exact Nat.zero_le _
    · push Not at h0
      have hk₂ : k.val < cnf₂.length := by simpa [cnfToPolySystem] using k.isLt
      have hax_k := nsProof_lift_subset_axPolys_getElem hsub π k.val
        (by rw [(nsProof_lift_subset hsub π).axLen]; exact k.isLt) hk₂
      have hc_k : (sys₂[k.val]'k.isLt) = clauseToCircuit R (cnf₂[k.val]'hk₂) := by simp [sys₂, cnfToPolySystem]
      change _ + (sys₂[k.val]'k.isLt).toMvPoly.totalDegree ≤ π.degree
      rw [hax_k, hc_k] at h0 ⊢
      have hbound := flatMap_deg_add_le
        (fun j : Fin cnf₁.length =>
          π.axPolys[j.val]'(by rw [π.axLen]; simp only [cnfToPolySystem, List.length_map]; exact j.isLt))
        (clauseToCircuit R (cnf₂[k.val]'hk₂)).toMvPoly.totalDegree π.degree
        ((List.finRange cnf₁.length).filter fun j => decide (clauseIndexIn (cnf₁[j.val]'j.isLt) cnf₂ = k.val))
        fun j hj => by
          have hjf : clauseIndexIn (cnf₁[j.val]'j.isLt) cnf₂ = k.val := of_decide_eq_true (List.mem_filter.mp hj).2
          obtain ⟨hlt_idx, heq⟩ := clauseIndexIn_spec (cnf₁[j.val]'j.isLt) cnf₂ (hsub _ (List.getElem_mem j.isLt))
          have hck : (cnf₁[j.val]'j.isLt) = cnf₂[k.val]'hk₂ := heq.symm.trans (by congr 1)
          let j' : Fin sys₁.length := ⟨j.val, by simp [sys₁, cnfToPolySystem]⟩
          by_cases hpz : sparsePolyToMvPoly (π.axPolys[j'.val]'(by rw [π.axLen]; exact j'.isLt)) = 0
          · exact Or.inl hpz
          · right
            have hax_eq : (sys₁[j'.val]'j'.isLt) = clauseToCircuit R (cnf₂[k.val]'hk₂) := by
              simp [sys₁, cnfToPolySystem, j', hck]
            have hd := π.axDeg_le_degree j' hpz (by rw [hax_eq]; exact h0.2)
            rwa [hax_eq] at hd
      have hnil_neq : ¬ (sparsePolyToMvPoly
          (((List.finRange cnf₁.length).filter fun j =>
            decide (clauseIndexIn (cnf₁[j.val]'j.isLt) cnf₂ = k.val)).flatMap
              (fun j : Fin cnf₁.length =>
                π.axPolys[j.val]'(by
                  rw [π.axLen]; simp only [cnfToPolySystem, List.length_map]; exact j.isLt))) = 0) := by
        convert h0.1
      convert (hbound.resolve_left hnil_neq)
  · apply foldr_max_le fun d hd => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hd; dsimp only
    split_ifs with h0; · exact Nat.zero_le _
    · push Not at h0; exact π.boolDeg_le_degree i h0.1 h0.2

/-- `nsProof_lift_subset` preserves the multiplier `symbolSize` sum and adds at most `cnf₂.length`. -/
theorem nsProof_lift_subset_size_le {R : Type} [CommRing R] {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (π : NSProof R (cnfToPolySystem R cnf₁)) :
    (nsProof_lift_subset hsub π).size ≤ π.size + cnf₂.length := by
  let targetIdx : Fin cnf₁.length → Nat := fun j => clauseIndexIn cnf₁[j.val] cnf₂
  let polyAt : Fin cnf₁.length → SparsePoly R n := fun j => π.axPolys[j.val]'(by rw [π.axLen]; simp [cnfToPolySystem])
  have hsum_eq : ((nsProof_lift_subset hsub π).axPolys.map SparsePoly.symbolSize).sum =
      (π.axPolys.map SparsePoly.symbolSize).sum := by
    have hmap : ((nsProof_lift_subset hsub π).axPolys.map SparsePoly.symbolSize) =
        ((List.finRange cnf₂.length).map fun k =>
          (((List.finRange cnf₁.length).filter fun j =>
            decide (targetIdx j = k.val)).map fun j => SparsePoly.symbolSize (polyAt j)).sum) := by
      dsimp only [nsProof_lift_subset]; simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left fun k _ => symbolSize_flatMap polyAt _
    rw [hmap, sum_filter_finRange_eq targetIdx (fun j =>
      (clauseIndexIn_spec cnf₁[j.val] cnf₂ (hsub _ (List.getElem_mem _))).1) _]
    exact congrArg List.sum (List.ext_getElem (by simp [π.axLen, cnfToPolySystem]) fun j _ _ => by simp [polyAt])
  unfold NSProof.size
  change _ + _ + (cnfToPolySystem R cnf₂).length + n + 1 ≤ _ + _ + (cnfToPolySystem R cnf₁).length + n + 1 + cnf₂.length
  rw [hsum_eq]; simp only [cnfToPolySystem, List.length_map]
  have hbool : (nsProof_lift_subset hsub π).boolPolys = π.boolPolys := rfl
  rw [hbool]; omega

/-- Lift a `PolynomialCalculusPHP.PCProof` from `cnfToPolySystem R cnf₁` to `cnfToPolySystem R cnf₂`
for `cnf₁ ⊆ cnf₂`, preserving every line, `size`, `monomialCount`, and `degree`. -/
noncomputable def pcProof_lift_subset {R : Type} [CommRing R] {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂)
    (π : PNP.PolynomialCalculusPHP.PCProof R (cnfToPolySystem R cnf₁)) :
    PNP.PolynomialCalculusPHP.PCProof R (cnfToPolySystem R cnf₂) :=
  let remapRule : PCRule R n → PCRule R n := fun r =>
    match r with
    | .axiomStep idx =>
        .axiomStep (if h : idx < cnf₁.length then clauseIndexIn cnf₁[idx] cnf₂ else cnf₂.length)
    | other => other
  let remapLine : PCLine R n → PCLine R n := fun l => ⟨remapRule l.rule, l.poly⟩
  have hval : ∀ (prev : List (SparsePoly R n)) (ls : List (PCLine R n)),
      PCValid (cnfToPolySystem R cnf₁) prev ls →
      PCValid (cnfToPolySystem R cnf₂) prev (ls.map remapLine) := by
    intro prev ls
    induction ls generalizing prev with
    | nil => intro _; trivial
    | cons l ls ih =>
        intro hv
        refine ⟨?_, ?_⟩
        · have hl := hv.1
          cases hrule : l.rule with
          | zeroStep | boolStep _ | linCombStep _ _ _ _ | mulVarStep _ _ =>
              simpa [PCLine.Valid, remapLine, remapRule, hrule] using hl
          | axiomStep idx =>
              simp only [PCLine.Valid, hrule] at hl
              obtain ⟨hidx, hpoly⟩ := hl
              have hidx₁ : idx < cnf₁.length := by simpa [cnfToPolySystem] using hidx
              obtain ⟨hlt₂, heq₂⟩ := clauseIndexIn_spec cnf₁[idx] cnf₂ (hsub _ (List.getElem_mem hidx₁))
              have hax : (if h : idx < cnf₁.length then clauseIndexIn cnf₁[idx] cnf₂ else cnf₂.length) =
                  clauseIndexIn cnf₁[idx] cnf₂ := by simp [hidx₁]
              simp only [PCLine.Valid, remapLine, remapRule, hrule, hax]
              exact ⟨by simpa [cnfToPolySystem] using hlt₂, by simpa [cnfToPolySystem, heq₂] using hpoly⟩
        · exact ih (prev ++ [l.poly]) hv.2
  { lines := π.lines.map remapLine
    valid := hval [] π.lines π.valid
    nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
    derives_one := by
      have hne : π.lines.map remapLine ≠ [] := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
      have hlast : (π.lines.map remapLine).getLast hne = remapLine (π.lines.getLast π.nonempty) :=
        List.getLast_map (f := remapLine) (l := π.lines) hne
      rw [hlast]
      exact π.derives_one }

/-- `pcProof_lift_subset` preserves exact `size`, `monomialCount`, and `degree`. -/
theorem pcProof_lift_subset_metrics {R : Type} [CommRing R] {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂)
    (π : PNP.PolynomialCalculusPHP.PCProof R (cnfToPolySystem R cnf₁)) :
    (pcProof_lift_subset hsub π).size = π.size ∧
    (pcProof_lift_subset hsub π).monomialCount = π.monomialCount ∧
    (pcProof_lift_subset hsub π).degree = π.degree := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [pcProof_lift_subset, PNP.PolynomialCalculusPHP.PCProof.size,
      PNP.PolynomialCalculusPHP.PCProof.monomialCount,
      PNP.PolynomialCalculusPHP.PCProof.degree, List.map_map, Function.comp_def]

private theorem algPCRProof_lift_lines_eq {R : Type} [CommRing R] {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (steps : List (PNP.AlgebraicProofCore.PCStep R (2 * n))) :
    PNP.AlgebraicProofCore.pcLines (PNP.AlgebraicProofCore.pcrAxioms R cnf₂)
      (steps.map fun s => match s with
        | .axiomStep idx => .axiomStep (if idx < cnf₁.length then
            clauseIndexIn (cnf₁.getD idx []) cnf₂ else cnf₂.length + (idx - cnf₁.length))
        | other => other) =
    PNP.AlgebraicProofCore.pcLines (PNP.AlgebraicProofCore.pcrAxioms R cnf₁) steps := by
  have hgetD : ∀ idx : Nat,
      (PNP.AlgebraicProofCore.pcrAxioms R cnf₂).getD
        (if idx < cnf₁.length then clauseIndexIn (cnf₁.getD idx []) cnf₂
         else cnf₂.length + (idx - cnf₁.length)) 0 =
      (PNP.AlgebraicProofCore.pcrAxioms R cnf₁).getD idx 0 := by
    intro idx
    by_cases h₁ : idx < cnf₁.length
    · have hc₁ : cnf₁.getD idx [] = cnf₁[idx] := by simp [List.getD_eq_getElem?_getD, h₁]
      obtain ⟨hlt₂, heq₂⟩ := clauseIndexIn_spec cnf₁[idx] cnf₂ (hsub _ (List.getElem_mem h₁))
      simp only [PNP.AlgebraicProofCore.pcrAxioms, h₁, ↓reduceIte, hc₁, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simp [hlt₂]), List.getElem?_append_left (by simp [h₁]),
        List.getElem?_eq_getElem (by simp [hlt₂]), List.getElem?_eq_getElem (by simp [h₁])]
      simp [heq₂]
    · simp only [PNP.AlgebraicProofCore.pcrAxioms, h₁, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simp), List.getElem?_append_right (by simp; omega)]
      simp
  have haux : ∀ (ss : List (PNP.AlgebraicProofCore.PCStep R (2 * n)))
      (acc : List (MvPolynomial (Fin (2 * n)) R)),
      PNP.AlgebraicProofCore.pcLinesAux (PNP.AlgebraicProofCore.pcrAxioms R cnf₂) acc
        (ss.map fun s => match s with
          | .axiomStep idx => .axiomStep (if idx < cnf₁.length then
              clauseIndexIn (cnf₁.getD idx []) cnf₂ else cnf₂.length + (idx - cnf₁.length))
          | other => other) =
      PNP.AlgebraicProofCore.pcLinesAux (PNP.AlgebraicProofCore.pcrAxioms R cnf₁) acc ss := by
    intro ss
    induction ss with
    | nil => intro acc; rfl
    | cons s ss ih =>
        intro acc
        simp only [List.map_cons, PNP.AlgebraicProofCore.pcLinesAux]
        have hev : PNP.AlgebraicProofCore.pcEvalStep (PNP.AlgebraicProofCore.pcrAxioms R cnf₂) acc
            (match s with
            | .axiomStep idx => .axiomStep (if idx < cnf₁.length then
                clauseIndexIn (cnf₁.getD idx []) cnf₂ else cnf₂.length + (idx - cnf₁.length))
            | other => other) =
            PNP.AlgebraicProofCore.pcEvalStep (PNP.AlgebraicProofCore.pcrAxioms R cnf₁) acc s := by
          cases s with
          | axiomStep idx => exact hgetD idx
          | boolStep _ | lincomb _ _ _ | mulVar _ _ => rfl
        rw [hev]; exact ih _
  exact haux steps []

/-- Lift an `AlgebraicProofCore.PCRProof` from `cnf₁` to `cnf₂` whenever `cnf₁ ⊆ cnf₂`, preserving
derived lines, `size`, and `deg`. -/
noncomputable def algPCRProof_lift_subset {R : Type} [CommRing R] {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (π : PNP.AlgebraicProofCore.PCRProof R cnf₁) :
    PNP.AlgebraicProofCore.PCRProof R cnf₂ where
  steps := π.steps.map fun s => match s with
    | .axiomStep idx => .axiomStep (if idx < cnf₁.length then
        clauseIndexIn (cnf₁.getD idx []) cnf₂ else cnf₂.length + (idx - cnf₁.length))
    | other => other
  last_one := by rw [algPCRProof_lift_lines_eq hsub π.steps]; exact π.last_one

/-- `algPCRProof_lift_subset` preserves exact `size` and `deg`. -/
theorem algPCRProof_lift_subset_metrics {R : Type} [CommRing R] {n : Nat} {cnf₁ cnf₂ : CNF n}
    (hsub : ∀ c ∈ cnf₁, c ∈ cnf₂) (π : PNP.AlgebraicProofCore.PCRProof R cnf₁) :
    (algPCRProof_lift_subset hsub π).size = π.size ∧
    (algPCRProof_lift_subset hsub π).deg = π.deg := by
  have hlines := algPCRProof_lift_lines_eq hsub π.steps
  refine ⟨?_, ?_⟩
  · dsimp only [PNP.AlgebraicProofCore.PCProof.size, algPCRProof_lift_subset]; rw [hlines]
  · dsimp only [PNP.AlgebraicProofCore.PCProof.deg, algPCRProof_lift_subset]; rw [hlines]

/-! ## Section 2: Bipartite Graph Bijective Pigeonhole Principles (`BipartitePHPGraph`) -/

/-- Simple bipartite graph on `L` pigeons and `R` holes encoded by a Boolean adjacency matrix
`adj : Fin L → Fin R → Bool`. -/
structure BipartitePHPGraph (L R : Nat) where
  adj : Fin L → Fin R → Bool

/-- Canonical duplicate-free edge list `(i, j)` of `G : BipartitePHPGraph L R` ordered
lexicographically by pigeon `i` then hole `j`. -/
def BipartitePHPGraph.edges {L R : Nat} (G : BipartitePHPGraph L R) : List (Fin L × Fin R) :=
  (List.finRange L).flatMap fun i =>
    ((List.finRange R).filter fun j => G.adj i j).map fun j => (i, j)

/-- Exact membership characterization for `G.edges`: `(i, j) ∈ G.edges ↔ G.adj i j = true`. -/
theorem BipartitePHPGraph.mem_edges_iff {L R : Nat} (G : BipartitePHPGraph L R)
    (i : Fin L) (j : Fin R) : (i, j) ∈ G.edges ↔ G.adj i j = true := by
  unfold BipartitePHPGraph.edges
  constructor
  · intro h
    obtain ⟨i', _, hi'⟩ := List.mem_flatMap.mp h
    obtain ⟨j', hj', heq⟩ := List.mem_map.mp hi'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    exact (List.mem_filter.mp hj').2
  · intro hadj
    refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨List.mem_finRange j, hadj⟩

-- Helper: `List.flatMap` over disjoint-range images preserves `Nodup`.
private theorem nodup_flatMap_finRange {α β : Type} (xs : List α) (hxs : xs.Nodup)
    (f : α → List β) (hf : ∀ a, (f a).Nodup)
    (hdisj : ∀ a₁ a₂ b, b ∈ f a₁ → b ∈ f a₂ → a₁ = a₂) :
    (xs.flatMap f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      rw [List.nodup_cons] at hxs
      rw [List.flatMap_cons, List.nodup_append]
      refine ⟨hf a, ih hxs.2, ?_⟩
      intro b hb₁ b' hb₂ hbb'
      subst hbb'
      obtain ⟨a₂, ha₂, hb₂'⟩ := List.mem_flatMap.mp hb₂
      have heq := hdisj a a₂ b hb₁ hb₂'
      subst heq
      exact hxs.1 ha₂

/-- `G.edges` is duplicate-free (`Nodup`). -/
theorem BipartitePHPGraph.edges_nodup {L R : Nat} (G : BipartitePHPGraph L R) :
    G.edges.Nodup := by
  unfold BipartitePHPGraph.edges
  refine nodup_flatMap_finRange (List.finRange L) (List.nodup_finRange L) _ ?_ ?_
  · intro i
    refine ((List.nodup_finRange R).filter _).map fun j₁ j₂ h => ?_
    exact (Prod.mk.inj h).2
  · intro i₁ i₂ p hp₁ hp₂
    obtain ⟨j₁, _, h₁⟩ := List.mem_map.mp hp₁
    obtain ⟨j₂, _, h₂⟩ := List.mem_map.mp hp₂
    exact (Prod.mk.inj (h₁.trans h₂.symm)).1

/-- Number of edges (Boolean variables) of `G : BipartitePHPGraph L R`. -/
def BipartitePHPGraph.numEdges {L R : Nat} (G : BipartitePHPGraph L R) : Nat :=
  G.edges.length

/-- Pigeon endpoint `Fin L` of edge `e : Fin G.numEdges`. -/
def BipartitePHPGraph.src {L R : Nat} (G : BipartitePHPGraph L R) (e : Fin G.numEdges) : Fin L :=
  (G.edges[e.val]'e.isLt).1

/-- Hole endpoint `Fin R` of edge `e : Fin G.numEdges`. -/
def BipartitePHPGraph.dst {L R : Nat} (G : BipartitePHPGraph L R) (e : Fin G.numEdges) : Fin R :=
  (G.edges[e.val]'e.isLt).2

/-- Every edge `e : Fin G.numEdges` satisfies `G.adj (G.src e) (G.dst e) = true`. -/
theorem BipartitePHPGraph.adj_src_dst {L R : Nat} (G : BipartitePHPGraph L R)
    (e : Fin G.numEdges) : G.adj (G.src e) (G.dst e) = true := by
  rw [← G.mem_edges_iff]
  exact List.getElem_mem e.isLt

/-- Edge endpoints `(G.src e, G.dst e)` uniquely determine edge index `e`. -/
theorem BipartitePHPGraph.src_dst_inj {L R : Nat} (G : BipartitePHPGraph L R)
    {e₁ e₂ : Fin G.numEdges} (hs : G.src e₁ = G.src e₂) (hd : G.dst e₁ = G.dst e₂) :
    e₁ = e₂ := by
  have heq : G.edges[e₁.val]'e₁.isLt = G.edges[e₂.val]'e₂.isLt := Prod.ext hs hd
  have hval := (List.nodup_iff_injective_getElem.mp G.edges_nodup) heq
  exact Fin.ext (congrArg Fin.val hval)

-- Computable lookup returning the index of `(i, j)` in a list of pairs.
private def pairIndexIn {L R : Nat} (p : Fin L × Fin R) : List (Fin L × Fin R) → Option Nat
  | [] => none
  | q :: qs => if p = q then some 0 else (pairIndexIn p qs).map (· + 1)

private theorem pairIndexIn_spec {L R : Nat} (p : Fin L × Fin R) :
    ∀ (xs : List (Fin L × Fin R)),
      (∀ k, pairIndexIn p xs = some k → ∃ h : k < xs.length, xs[k]'h = p) ∧
      (pairIndexIn p xs = none → p ∉ xs)
  | [] => ⟨(fun _ h => by simp [pairIndexIn] at h), (fun _ h => by simp at h)⟩
  | q :: qs => by
      have ih := pairIndexIn_spec p qs
      constructor
      · intro k hk
        by_cases hpq : p = q
        · simp only [pairIndexIn, hpq, ↓reduceIte, Option.some.injEq] at hk
          subst hk
          exact ⟨Nat.zero_lt_succ _, hpq.symm⟩
        · simp only [pairIndexIn, hpq, ↓reduceIte, Option.map_eq_some_iff] at hk
          obtain ⟨k', hk', rfl⟩ := hk
          obtain ⟨hlt, heq⟩ := ih.1 k' hk'
          exact ⟨Nat.succ_lt_succ hlt, heq⟩
      · intro hn hmem
        by_cases hpq : p = q
        · simp [pairIndexIn, hpq] at hn
        · simp only [pairIndexIn, hpq, ↓reduceIte, Option.map_eq_none_iff] at hn
          rcases List.mem_cons.mp hmem with rfl | hr
          · exact absurd rfl hpq
          · exact ih.2 hn hr

/-- Edge variable index `Fin G.numEdges` corresponding to `(i, j)` if `G.adj i j = true`. -/
def BipartitePHPGraph.edgeOf {L R : Nat} (G : BipartitePHPGraph L R)
    (i : Fin L) (j : Fin R) : Option (Fin G.numEdges) :=
  match h : pairIndexIn (i, j) G.edges with
  | some k => some ⟨k, ((pairIndexIn_spec (i, j) G.edges).1 k h).1⟩
  | none => none

/-- `G.edgeOf i j = some e` iff `G.src e = i ∧ G.dst e = j`. -/
theorem BipartitePHPGraph.edgeOf_some_iff {L R : Nat} (G : BipartitePHPGraph L R)
    (i : Fin L) (j : Fin R) (e : Fin G.numEdges) :
    G.edgeOf i j = some e ↔ G.src e = i ∧ G.dst e = j := by
  dsimp only [BipartitePHPGraph.edgeOf]; split
  · rename_i k hk; constructor
    · intro he; obtain rfl := Option.some.inj he
      have heq := ((pairIndexIn_spec (i, j) G.edges).1 k hk).2
      exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    · rintro ⟨hs, hd⟩
      have hk_spec := (pairIndexIn_spec (i, j) G.edges).1 k hk
      have hk_fin : (⟨k, hk_spec.1⟩ : Fin G.edges.length) = ⟨e.val, e.isLt⟩ :=
        (List.nodup_iff_injective_getElem.mp G.edges_nodup) (hk_spec.2.trans (Prod.ext hs hd).symm)
      exact congrArg some (Fin.ext (congrArg Fin.val hk_fin))
  · rename_i hk; constructor
    · intro he; cases he
    · rintro ⟨rfl, rfl⟩
      exact False.elim ((pairIndexIn_spec (G.src e, G.dst e) G.edges).2 hk (List.getElem_mem e.isLt))

/-- If `G.adj i j = true`, then `G.edgeOf i j = some e` for some edge `e`. -/
theorem BipartitePHPGraph.exists_edgeOf_of_adj {L R : Nat} (G : BipartitePHPGraph L R)
    {i : Fin L} {j : Fin R} (hadj : G.adj i j = true) : ∃ e : Fin G.numEdges, G.edgeOf i j = some e := by
  have hmem := (G.mem_edges_iff i j).mpr hadj
  cases h : G.edgeOf i j with
  | some e => exact ⟨e, rfl⟩
  | none =>
      exfalso; unfold BipartitePHPGraph.edgeOf at h; split at h
      · cases h
      · rename_i hnone; exact (pairIndexIn_spec (i, j) G.edges).2 hnone hmem

/-- List of edge indices incident to pigeon `i : Fin L`. -/
def BipartitePHPGraph.pigeonEdges {L R : Nat} (G : BipartitePHPGraph L R) (i : Fin L) : List (Fin G.numEdges) :=
  (List.finRange G.numEdges).filter fun e => decide (G.src e = i)

/-- List of edge indices incident to hole `j : Fin R`. -/
def BipartitePHPGraph.holeEdges {L R : Nat} (G : BipartitePHPGraph L R) (j : Fin R) : List (Fin G.numEdges) :=
  (List.finRange G.numEdges).filter fun e => decide (G.dst e = j)

/-- Membership in `G.pigeonEdges i` characterizes `G.src e = i`. -/
@[simp] theorem BipartitePHPGraph.mem_pigeonEdges_iff {L R : Nat} (G : BipartitePHPGraph L R)
    (i : Fin L) (e : Fin G.numEdges) : e ∈ G.pigeonEdges i ↔ G.src e = i := by simp [BipartitePHPGraph.pigeonEdges]

/-- Membership in `G.holeEdges j` characterizes `G.dst e = j`. -/
@[simp] theorem BipartitePHPGraph.mem_holeEdges_iff {L R : Nat} (G : BipartitePHPGraph L R)
    (j : Fin R) (e : Fin G.numEdges) : e ∈ G.holeEdges j ↔ G.dst e = j := by simp [BipartitePHPGraph.holeEdges]

/-- `G.pigeonEdges i` is duplicate-free. -/
theorem BipartitePHPGraph.pigeonEdges_nodup {L R : Nat} (G : BipartitePHPGraph L R)
    (i : Fin L) : (G.pigeonEdges i).Nodup := (List.nodup_finRange G.numEdges).filter _

/-- `G.holeEdges j` is duplicate-free. -/
theorem BipartitePHPGraph.holeEdges_nodup {L R : Nat} (G : BipartitePHPGraph L R)
    (j : Fin R) : (G.holeEdges j).Nodup := (List.nodup_finRange G.numEdges).filter _

/-- Pairwise negative binary clauses `¬x_u ∨ ¬x_v` emitted in order along `l : List (Fin n)`. -/
def pairwiseNegClauses {n : Nat} : List (Fin n) → CNF n
  | [] => []
  | u :: us => (us.map fun v => [⟨u, false⟩, ⟨v, false⟩]) ++ pairwiseNegClauses us

/-- All clauses emitted by `pairwiseNegClauses` have exact width `2`. -/
theorem pairwiseNegClauses_length {n : Nat} :
    ∀ (l : List (Fin n)) (c : Clause n), c ∈ pairwiseNegClauses l → c.length = 2
  | [], _, hc => nomatch hc
  | _ :: us, c, hc => by
      rcases List.mem_append.mp hc with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; rfl
      · exact pairwiseNegClauses_length us c h2

/-- Number of clauses emitted by `pairwiseNegClauses l` is at most `l.length * l.length`. -/
theorem pairwiseNegClauses_count_le {n : Nat} :
    ∀ l : List (Fin n), (pairwiseNegClauses l).length ≤ l.length * l.length
  | [] => Nat.zero_le _
  | _ :: us => by
      have ih := pairwiseNegClauses_count_le us
      simp only [pairwiseNegClauses, List.length_append, List.length_map, List.length_cons]; nlinarith

/-- If `pairwiseNegClauses l` evaluates to `true` under `a`, then at most one variable in `l`
is set to `true`. -/
theorem mem_pairwiseNegClauses_unique {n : Nat} {a : Assignment n} :
    ∀ {l : List (Fin n)}, (pairwiseNegClauses l).eval a = true →
      ∀ {u v : Fin n}, u ∈ l → v ∈ l → a u = true → a v = true → u = v
  | [], _, u, _, hu, _, _, _ => nomatch hu
  | w :: ws, hev, u, v, hu, hv, hau, hav => by
      have hhead : ∀ z ∈ ws, a w = true → a z = true → False := by
        intro z hz haw haz
        have hmem : [⟨w, false⟩, ⟨z, false⟩] ∈ pairwiseNegClauses (w :: ws) :=
          List.mem_append_left _ (List.mem_map.mpr ⟨z, hz, rfl⟩)
        have hc := (CNF.eval_eq_true_iff _ a).mp hev _ hmem
        simp [Clause.eval, Lit.eval, haw, haz] at hc
      have htail : (pairwiseNegClauses ws).eval a = true :=
        (CNF.eval_eq_true_iff _ a).mpr fun c hc =>
          (CNF.eval_eq_true_iff _ a).mp hev c (List.mem_append_right _ hc)
      rcases List.mem_cons.mp hu with rfl | hu'
      · rcases List.mem_cons.mp hv with rfl | hv'
        · rfl
        · exact absurd hav (fun h => hhead v hv' hau h)
      · rcases List.mem_cons.mp hv with rfl | hv'
        · exact absurd hau (fun h => hhead u hu' hav h)
        · exact mem_pairwiseNegClauses_unique htail hu' hv' hau hav

/-- Pigeon totality clauses `⋁_{e ∈ ∂(i)} x_e` for `G : BipartitePHPGraph L R`. -/
def graphTotalityClauses {L R : Nat} (G : BipartitePHPGraph L R) : CNF G.numEdges :=
  (List.finRange L).map fun i => (G.pigeonEdges i).map fun e => ⟨e, true⟩

/-- Hole injectivity clauses `¬x_{e₁} ∨ ¬x_{e₂}` along `G.holeEdges j` for `j : Fin R`. -/
def graphHoleInjClauses {L R : Nat} (G : BipartitePHPGraph L R) : CNF G.numEdges :=
  (List.finRange R).flatMap fun j => pairwiseNegClauses (G.holeEdges j)

/-- Pigeon functionality clauses `¬x_{e₁} ∨ ¬x_{e₂}` along `G.pigeonEdges i` for `i : Fin L`. -/
def graphFuncClauses {L R : Nat} (G : BipartitePHPGraph L R) : CNF G.numEdges :=
  (List.finRange L).flatMap fun i => pairwiseNegClauses (G.pigeonEdges i)

/-- Hole surjectivity (onto) clauses `⋁_{e ∈ ∂(j)} x_e` for `G : BipartitePHPGraph L R`. -/
def graphOntoClauses {L R : Nat} (G : BipartitePHPGraph L R) : CNF G.numEdges :=
  (List.finRange R).map fun j => (G.holeEdges j).map fun e => ⟨e, true⟩

/-- Full bijective graph Pigeonhole Principle CNF (`graphBijectivePHPCNF G`):
pigeon totality, hole injectivity, pigeon functionality, and hole surjectivity. -/
def graphBijectivePHPCNF {L R : Nat} (G : BipartitePHPGraph L R) : CNF G.numEdges :=
  graphTotalityClauses G ++ graphHoleInjClauses G ++ graphFuncClauses G ++ graphOntoClauses G

-- Computable extraction of the first `true` edge inside a list under `a`.
private def findTrueEdge {n : Nat} (a : Assignment n) : List (Fin n) → Option (Fin n)
  | [] => none
  | e :: es => if a e then some e else findTrueEdge a es

private theorem findTrueEdge_of_clause_eval {n : Nat} (a : Assignment n) :
    ∀ es : List (Fin n), Clause.eval (es.map fun e => (⟨e, true⟩ : Lit n)) a = true →
      ∃ e : Fin n, findTrueEdge a es = some e ∧ e ∈ es ∧ a e = true
  | [], h => by cases h
  | e :: es, h => by
      by_cases hae : a e = true
      · exact ⟨e, by simp [findTrueEdge, hae], List.mem_cons_self, hae⟩
      · have hes : Clause.eval (es.map fun e => (⟨e, true⟩ : Lit n)) a = true := by
          simp only [List.map_cons, Clause.eval_cons, Lit.eval, hae, beq_true, Bool.false_or] at h; exact h
        obtain ⟨e', he', hm, ha'⟩ := findTrueEdge_of_clause_eval a es hes
        exact ⟨e', by simp [findTrueEdge, hae, he'], List.mem_cons_of_mem _ hm, ha'⟩

/-- **Choice-Free Unsatisfiability of `graphBijectivePHPCNF` (`[propext, Quot.sound]`):**
Whenever `R < L`, `graphBijectivePHPCNF G` is unsatisfiable for *every* bipartite graph
`G : BipartitePHPGraph L R` (even if some vertices have small or zero degree). -/
theorem graphBijectivePHPCNF_unsat {L R : Nat} (G : BipartitePHPGraph L R) (hRL : R < L) :
    (graphBijectivePHPCNF G).Unsatisfiable := by
  intro a
  cases hev : (graphBijectivePHPCNF G).eval a with
  | false => rfl
  | true =>
      exfalso
      have htot : ∀ i : Fin L, ∃ e : Fin G.numEdges, findTrueEdge a (G.pigeonEdges i) = some e ∧
          G.src e = i ∧ a e = true := by
        intro i
        have hmem : ((G.pigeonEdges i).map fun e => (⟨e, true⟩ : Lit G.numEdges)) ∈ graphBijectivePHPCNF G :=
          List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)))
        obtain ⟨e, hf, hm, ha⟩ := findTrueEdge_of_clause_eval a (G.pigeonEdges i)
          ((CNF.eval_eq_true_iff _ a).mp hev _ hmem)
        exact ⟨e, hf, (G.mem_pigeonEdges_iff i e).mp hm, ha⟩
      let fEdge : Fin L → Fin G.numEdges := fun i =>
        match findTrueEdge a (G.pigeonEdges i) with
        | some e => e
        | none => ⟨0, by obtain ⟨e, _⟩ := htot i; exact Nat.lt_of_le_of_lt (Nat.zero_le _) e.isLt⟩
      have hf_spec : ∀ i : Fin L, G.src (fEdge i) = i ∧ a (fEdge i) = true := by
        intro i; obtain ⟨e, hfind, hs, ha⟩ := htot i
        have hfE : fEdge i = e := by simp [fEdge, hfind]
        rw [hfE]; exact ⟨hs, ha⟩
      have hf_inj : Function.Injective (fun i => G.dst (fEdge i)) := by
        intro i₁ i₂ hfeq
        have hj := (G.mem_holeEdges_iff (G.dst (fEdge i₁)) (fEdge i₁)).mpr rfl
        have hj₂ : fEdge i₂ ∈ G.holeEdges (G.dst (fEdge i₁)) :=
          (G.mem_holeEdges_iff (G.dst (fEdge i₁)) (fEdge i₂)).mpr hfeq.symm
        have hinj_eval : (pairwiseNegClauses (G.holeEdges (G.dst (fEdge i₁)))).eval a = true := by
          refine (CNF.eval_eq_true_iff _ a).mpr fun c hc => (CNF.eval_eq_true_iff _ a).mp hev _ ?_
          exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
            (List.mem_flatMap.mpr ⟨G.dst (fEdge i₁), List.mem_finRange _, hc⟩)))
        have heq_edge : fEdge i₁ = fEdge i₂ :=
          mem_pairwiseNegClauses_unique hinj_eval hj hj₂ (hf_spec i₁).2 (hf_spec i₂).2
        rw [← (hf_spec i₁).1, ← (hf_spec i₂).1, heq_edge]
      have hlen := nodup_length_le_of_subset ((List.finRange L).map fun i => G.dst (fEdge i))
        (List.finRange R) ((List.nodup_finRange L).map hf_inj) fun x _ => List.mem_finRange x
      simp only [List.length_map, List.length_finRange] at hlen; omega

/-- Maximum left and right degree predicate `G.MaxDegree Δ` on a bipartite graph `G`. -/
def BipartitePHPGraph.MaxDegree {L R : Nat} (G : BipartitePHPGraph L R) (Δ : Nat) : Prop :=
  (∀ i : Fin L, (G.pigeonEdges i).length ≤ Δ) ∧ (∀ j : Fin R, (G.holeEdges j).length ≤ Δ)

/-- Every clause of `graphBijectivePHPCNF G` has width at most `max Δ 2` when `G.MaxDegree Δ`. -/
theorem graphBijectivePHPCNF_width_le {L R Δ : Nat} {G : BipartitePHPGraph L R} (hdeg : G.MaxDegree Δ) :
    ∀ c ∈ graphBijectivePHPCNF G, c.length ≤ max Δ 2 := by
  intro c hc
  rcases List.mem_append.mp hc with h1 | honto
  · rcases List.mem_append.mp h1 with h2 | hfunc
    · rcases List.mem_append.mp h2 with htot | hinj
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot; simpa using Nat.le_trans (hdeg.1 i) (Nat.le_max_left Δ 2)
      · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hinj; rw [pairwiseNegClauses_length _ c hj]; exact Nat.le_max_right Δ 2
    · obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hfunc; rw [pairwiseNegClauses_length _ c hi]; exact Nat.le_max_right Δ 2
  · obtain ⟨j, _, rfl⟩ := List.mem_map.mp honto; simpa using Nat.le_trans (hdeg.2 j) (Nat.le_max_left Δ 2)

/-- Clause-count bound on `graphBijectivePHPCNF G` when `G.MaxDegree Δ`:
at most `(L + R) * (1 + Δ * Δ)`. -/
theorem graphBijectivePHPCNF_length_le {L R Δ : Nat} {G : BipartitePHPGraph L R} (hdeg : G.MaxDegree Δ) :
    (graphBijectivePHPCNF G).length ≤ (L + R) * (1 + Δ * Δ) := by
  have h1 : (graphTotalityClauses G).length = L := by simp [graphTotalityClauses]
  have h4 : (graphOntoClauses G).length = R := by simp [graphOntoClauses]
  have h2 : (graphHoleInjClauses G).length ≤ R * (Δ * Δ) := by
    simpa [graphHoleInjClauses] using length_flatMap_le
      (fun j : Fin R => pairwiseNegClauses (G.holeEdges j)) (Δ * Δ) (List.finRange R)
      fun j _ => Nat.le_trans (pairwiseNegClauses_count_le _) (Nat.mul_le_mul (hdeg.2 j) (hdeg.2 j))
  have h3 : (graphFuncClauses G).length ≤ L * (Δ * Δ) := by
    simpa [graphFuncClauses] using length_flatMap_le
      (fun i : Fin L => pairwiseNegClauses (G.pigeonEdges i)) (Δ * Δ) (List.finRange L)
      fun i _ => Nat.le_trans (pairwiseNegClauses_count_le _) (Nat.mul_le_mul (hdeg.1 i) (hdeg.1 i))
  unfold graphBijectivePHPCNF; simp only [List.length_append, h1, h4]; nlinarith

/-- Literal-weighted `cnfSize` bound for `graphBijectivePHPCNF G` when `G.MaxDegree Δ`. -/
theorem cnfSize_graphBijectivePHPCNF_le {L R Δ : Nat} {G : BipartitePHPGraph L R}
    (hdeg : G.MaxDegree Δ) :
    cnfSize (graphBijectivePHPCNF G) ≤ (L + R) * (1 + Δ * Δ) * (max Δ 2 + 1) := by
  have h := cnfSize_le (max Δ 2 + 1) (graphBijectivePHPCNF G) fun c hc =>
    Nat.succ_le_succ (graphBijectivePHPCNF_width_le hdeg c hc)
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (graphBijectivePHPCNF_length_le hdeg))

/-- Number of edges `G.numEdges` is at most `L * Δ` when left degree is `≤ Δ`. -/
theorem BipartitePHPGraph.numEdges_le {L R Δ : Nat} {G : BipartitePHPGraph L R}
    (hdeg : ∀ i : Fin L, (G.pigeonEdges i).length ≤ Δ) :
    G.numEdges ≤ L * Δ := by
  have hsum : G.numEdges =
      ((List.finRange L).map fun i => (G.pigeonEdges i).length).sum := by
    let g : Fin G.numEdges → Nat := fun e => (G.src e).val
    have hg : ∀ e : Fin G.numEdges, g e < L := fun e => (G.src e).isLt
    have hs := sum_filter_finRange_eq g hg (fun _ => (1 : Nat))
    have hmap1 : ∀ i : Fin L,
        (((List.finRange G.numEdges).filter fun e => decide (g e = i.val)).map
          fun _ => (1 : Nat)).sum = (G.pigeonEdges i).length := by
      intro i
      have hfilt : (List.finRange G.numEdges).filter (fun e => decide (g e = i.val)) =
          G.pigeonEdges i := by
        apply List.filter_congr
        intro e _
        simp [g, Fin.ext_iff]
      rw [hfilt]
      clear hfilt
      induction G.pigeonEdges i with
      | nil => simp
      | cons _ _ ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
          omega
    have hones : ∀ xs : List (Fin G.numEdges), (xs.map fun _ => (1 : Nat)).sum = xs.length := by
      intro xs
      induction xs with
      | nil => simp
      | cons _ _ ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
          omega
    conv_lhs => rw [← List.length_finRange (n := G.numEdges)]
    rw [← hones (List.finRange G.numEdges), ← hs]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    exact hmap1 i
  rw [hsum]
  have hle : ∀ (xs : List (Fin L)),
      (xs.map fun i => (G.pigeonEdges i).length).sum ≤ xs.length * Δ := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih =>
        have hx := hdeg x
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        omega
  simpa using hle (List.finRange L)

/-- Complete bipartite graph `K_{L, R}` (`adj _ _ := true`). -/
def completeBipartiteGraph (L R : Nat) : BipartitePHPGraph L R where
  adj _ _ := true

/-! ## Section 3: All-Ring Constant-Degree `NS` & `PC` Collapse (`graphBijectivePHPCNF`) -/

-- Multiply a `SparsePoly R n` by `(1 - x_u)`.
private def sparsePolyMulOneSub {R : Type} [CommRing R] {n : Nat}
    (u : Fin n) (p : SparsePoly R n) : SparsePoly R n :=
  p.flatMap fun (c, m) => [(c, m), (-c, u :: m)]

private theorem sparsePolyMulOneSub_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (u : Fin n) (p : SparsePoly R n) (x : Fin n → S) :
    SparsePoly.evalHom ι (sparsePolyMulOneSub u p) x = (1 - x u) * SparsePoly.evalHom ι p x := by
  induction p with
  | nil => simp [sparsePolyMulOneSub, SparsePoly.evalHom]
  | cons t ts ih =>
      rcases t with ⟨c, m⟩
      simp only [sparsePolyMulOneSub, List.flatMap_cons, List.cons_append, List.nil_append,
        SparsePoly.evalHom, List.map_cons, List.sum_cons, List.prod_cons, map_neg] at ih ⊢
      rw [ih]; ring

private theorem sparsePolyMulOneSub_length {R : Type} [CommRing R] {n : Nat}
    (u : Fin n) (p : SparsePoly R n) : (sparsePolyMulOneSub u p).length = 2 * p.length := by
  induction p with
  | nil => simp [sparsePolyMulOneSub]
  | cons _ _ ih => simp only [sparsePolyMulOneSub, List.flatMap_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢; omega

private theorem sparsePolyMulOneSub_monomial_len {R : Type} [CommRing R] {n : Nat}
    (u : Fin n) (d : Nat) (p : SparsePoly R n) (hp : ∀ t ∈ p, t.2.length ≤ d) :
    ∀ t ∈ sparsePolyMulOneSub u p, t.2.length ≤ d + 1 := by
  intro t ht
  obtain ⟨⟨c, m⟩, hm, ht'⟩ := List.mem_flatMap.mp ht
  rcases List.mem_cons.mp ht' with rfl | ht''
  · exact Nat.le_succ_of_le (hp _ hm)
  · simp only [List.mem_singleton] at ht''; subst ht''; simp [hp _ hm]

-- Canonical sparse multiplier list matching `pairwiseNegClauses l`.
private def pairMults (R : Type) [CommRing R] {n : Nat} : List (Fin n) → List (SparsePoly R n)
  | [] => []
  | u :: us => (us.map fun _ => [(-(1 : R), [])]) ++ (pairMults R us).map (sparsePolyMulOneSub u)

private theorem pairMults_length (R : Type) [CommRing R] {n : Nat} :
    ∀ l : List (Fin n), (pairMults R l).length = (pairwiseNegClauses l).length
  | [] => rfl
  | u :: us => by simp [pairMults, pairwiseNegClauses, pairMults_length R us]

private theorem pairMults_term_bounds (R : Type) [CommRing R] {n : Nat} :
    ∀ l : List (Fin n),
      (∀ q ∈ pairMults R l, q.length ≤ 2 ^ l.length) ∧
      (∀ q ∈ pairMults R l, ∀ t ∈ q, t.2.length + 2 ≤ l.length)
  | [] => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | u :: us => by
      obtain ⟨ihLen, ihDeg⟩ := pairMults_term_bounds R us
      refine ⟨fun q hq => ?_, fun q hq t ht => ?_⟩
      · rcases List.mem_append.mp hq with hhead | htail
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hhead
          have h1 : 1 ≤ 2 ^ (us.length + 1) := Nat.one_le_pow _ 2 (by omega)
          simpa [List.length_cons] using h1
        · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp htail
          have hpow : 2 ^ (u :: us).length = 2 * 2 ^ us.length := by
            simp [List.length_cons, Nat.pow_succ, Nat.mul_comm]
          rw [sparsePolyMulOneSub_length, hpow]; exact Nat.mul_le_mul_left 2 (ihLen q₀ hq₀)
      · rcases List.mem_append.mp hq with hhead | htail
        · obtain ⟨_, hv, rfl⟩ := List.mem_map.mp hhead
          simp only [List.mem_singleton] at ht; subst ht
          have := List.length_pos_of_mem hv; simp only [List.length_nil, List.length_cons]; omega
        · obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp htail
          have hle := sparsePolyMulOneSub_monomial_len u (us.length - 2) q₀
            (fun t₀ ht₀ => by have := ihDeg q₀ hq₀ t₀ ht₀; omega) t ht
          cases us with
          | nil => simp [pairMults] at hq₀
          | cons _ vs => cases vs with | nil => simp [pairMults] at hq₀ | cons _ _ =>
              simp only [List.length_cons] at hle ⊢; omega

-- Helper: `SparsePoly.symbolSize` of a `SparsePoly` bounded by term count and monomial length.
private theorem sparsePoly_symbolSize_le_of_bounds {R : Type} {n : Nat} (p : SparsePoly R n)
    (M D : Nat) (hLen : p.length ≤ M) (hDeg : ∀ t ∈ p, t.2.length ≤ D) :
    SparsePoly.symbolSize p ≤ M * (D + 1) := by
  have haux : ∀ xs : SparsePoly R n, (∀ t ∈ xs, t.2.length ≤ D) →
      SparsePoly.symbolSize xs ≤ xs.length * (D + 1) := by
    intro xs hts; induction xs with
    | nil => simp [SparsePoly.symbolSize]
    | cons t ts ih =>
        have ht := hts t List.mem_cons_self
        have hrs := ih fun t' ht' => hts t' (List.mem_cons_of_mem _ ht')
        simp only [SparsePoly.symbolSize, List.map_cons, List.sum_cons, List.length_cons,
          Nat.add_mul, Nat.one_mul] at hrs ⊢; omega
  exact Nat.le_trans (haux p hDeg) (Nat.mul_le_mul_right (D + 1) hLen)

-- Helper: total `SparsePoly.symbolSize` sum over `pairMults R l`.
private theorem pairMults_symbolSize_sum_le (R : Type) [CommRing R] {n : Nat}
    (l : List (Fin n)) :
    ((pairMults R l).map SparsePoly.symbolSize).sum ≤
      l.length * l.length * (l.length + 1) * 2 ^ l.length := by
  obtain ⟨hLen, hDeg⟩ := pairMults_term_bounds R l
  have h1 : ∀ xs : List (SparsePoly R n),
      (∀ q ∈ xs, SparsePoly.symbolSize q ≤ (l.length + 1) * 2 ^ l.length) →
      (xs.map SparsePoly.symbolSize).sum ≤ xs.length * ((l.length + 1) * 2 ^ l.length) := by
    intro xs hx; induction xs with
    | nil => simp
    | cons x xs ih =>
        have hxa := hx x List.mem_cons_self; have hxs := ih fun q hq => hx q (List.mem_cons_of_mem _ hq)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        calc SparsePoly.symbolSize x + (xs.map SparsePoly.symbolSize).sum
            ≤ (l.length + 1) * 2 ^ l.length + xs.length * ((l.length + 1) * 2 ^ l.length) := Nat.add_le_add hxa hxs
          _ = (xs.length + 1) * ((l.length + 1) * 2 ^ l.length) := by ring
  have hbound := h1 (pairMults R l) fun q hq => by
    have hs := sparsePoly_symbolSize_le_of_bounds q (2 ^ l.length) l.length (hLen q hq)
      fun t ht => by have := hDeg q hq t ht; omega
    simpa [Nat.mul_comm] using hs
  have hcnt : (pairMults R l).length ≤ l.length * l.length := by
    rw [pairMults_length]; exact pairwiseNegClauses_count_le l
  calc ((pairMults R l).map SparsePoly.symbolSize).sum
      ≤ (pairMults R l).length * ((l.length + 1) * 2 ^ l.length) := hbound
    _ ≤ (l.length * l.length) * ((l.length + 1) * 2 ^ l.length) := Nat.mul_le_mul_right _ hcnt
    _ = l.length * l.length * (l.length + 1) * 2 ^ l.length := by ring

-- Helper: `evalHom` of `clauseToCircuit R (l.map fun v => ⟨v, true⟩)` equals `∏ (1 - x_v)`.
private theorem evalHom_posClause_eq {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ l : List (Fin n),
      (clauseToCircuit R (l.map fun v => (⟨v, true⟩ : Lit n))).evalHom ι x =
        (l.map fun v => 1 - x v).prod
  | [] => by simp [evalHom_clauseToCircuit]
  | u :: us => by
      have ih := evalHom_posClause_eq ι x us
      rw [evalHom_clauseToCircuit] at ih ⊢
      simp only [List.map_cons, List.prod_cons, ↓reduceIte]
      exact congrArg ((1 - x u) * ·) ih

private theorem zipWith_append_lists {α β γ : Type} (f : α → β → γ)
    (a₁ a₂ : List α) (b₁ b₂ : List β) (h : a₁.length = b₁.length) :
    List.zipWith f (a₁ ++ a₂) (b₁ ++ b₂) = List.zipWith f a₁ b₁ ++ List.zipWith f a₂ b₂ := by
  induction a₁ generalizing b₁ with
  | nil => cases b₁ <;> simp at h ⊢
  | cons a a₁ ih =>
      cases b₁ with
      | nil => simp at h
      | cons b b₁ =>
          simp only [List.cons_append, List.zipWith_cons_cons]
          congr 1
          exact ih b₁ (Nat.succ.inj h)

-- Helper: `List.zipWith` commutes with `flatMap` under pointwise length agreement.
private theorem zipWith_flatMap {α β γ δ : Type} (f : β → γ → δ)
    (g : α → List β) (h : α → List γ) (hlen : ∀ a, (g a).length = (h a).length) :
    ∀ xs : List α,
      List.zipWith f (xs.flatMap g) (xs.flatMap h) =
        xs.flatMap fun a => List.zipWith f (g a) (h a)
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons]
      rw [zipWith_append_lists f (g x) (xs.flatMap g) (h x) (xs.flatMap h) (hlen x),
        zipWith_flatMap f g h hlen xs]

-- Helper: `List.sum` distributes over `List.flatMap`.
private theorem sum_flatMap {α S : Type} [AddCommMonoid S] (g : α → List S) :
    ∀ xs : List α, (xs.flatMap g).sum = (xs.map fun a => (g a).sum).sum
  | [] => rfl
  | x :: xs => by simp [List.flatMap_cons, List.sum_append, sum_flatMap g xs]

-- Helper: map-weighted indexed sum over `Fin P.length` equals `List.zipWith ... |>.sum`.
private theorem sum_finRange_eq_zipWith {α β S : Type} [AddCommMonoid S]
    (f : α → β → S) (xs : List α) (ys : List β) (hLen : xs.length = ys.length) :
    ((List.finRange ys.length).map fun k =>
      f (xs[k.val]'(by rw [hLen]; exact k.isLt)) (ys[k.val]'k.isLt)).sum =
      (List.zipWith f xs ys).sum := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp
      | cons _ _ => simp at hLen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hLen
      | cons y ys =>
          simp only [List.length_cons, List.finRange_succ, List.map_cons, List.sum_cons,
            List.zipWith_cons_cons]
          congr 1
          rw [List.map_map]
          exact ih ys (Nat.succ.inj hLen)

private theorem flatMap_length_eq_of {α β γ : Type} (g : α → List β) (h : α → List γ)
    (hg : ∀ a, (g a).length = (h a).length) :
    ∀ xs : List α, (xs.flatMap g).length = (xs.flatMap h).length
  | [] => rfl
  | x :: xs => by
      simp only [List.flatMap_cons, List.length_append, hg x, flatMap_length_eq_of g h hg xs]

-- Core telescoping identity: `∏ (1 - x_v) + ∑ pairMults * pairClauses = 1 - ∑ x_v`.
private theorem list_totality_pairs_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ l : List (Fin n),
      (clauseToCircuit R (l.map fun v => (⟨v, true⟩ : Lit n))).evalHom ι x +
        (List.zipWith (fun q c =>
            SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
          (pairMults R l) (pairwiseNegClauses l)).sum =
      1 - (l.map x).sum
  | [] => by simp [evalHom_clauseToCircuit, pairMults, pairwiseNegClauses]
  | u :: us => by
      have ih := list_totality_pairs_evalHom ι x us
      have hpos :
          (clauseToCircuit R ((u :: us).map fun v => (⟨v, true⟩ : Lit n))).evalHom ι x =
          (1 - x u) * (clauseToCircuit R (us.map fun v => (⟨v, true⟩ : Lit n))).evalHom ι x := by
        rw [evalHom_posClause_eq, evalHom_posClause_eq]
        simp [List.map_cons, List.prod_cons]
      have hhead :
          (List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
            (us.map fun _ => ([(-(1 : R), [])] : SparsePoly R n))
            (us.map fun v => [⟨u, false⟩, ⟨v, false⟩])).sum = -(x u * (us.map x).sum) := by
        clear ih hpos
        induction us with
        | nil => simp
        | cons v vs ihv =>
            simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ihv]
            have h1 : SparsePoly.evalHom ι ([(-(1 : R), [])] : SparsePoly R n) x *
                (clauseToCircuit R [⟨u, false⟩, ⟨v, false⟩]).evalHom ι x = -(x u * x v) := by
              rw [evalHom_clauseToCircuit]; simp [SparsePoly.evalHom]
            rw [h1]; ring
      have htail :
          (List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
            ((pairMults R us).map (sparsePolyMulOneSub u)) (pairwiseNegClauses us)).sum =
          (1 - x u) * (List.zipWith (fun q c =>
            SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
            (pairMults R us) (pairwiseNegClauses us)).sum := by
        have hlen := pairMults_length R us; revert hlen
        generalize pairMults R us = qs; generalize pairwiseNegClauses us = cs; intro hlen
        induction qs generalizing cs with
        | nil => cases cs <;> simp at hlen ⊢
        | cons q qs ihq =>
            cases cs with
            | nil => simp at hlen
            | cons c cs =>
                simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons,
                  sparsePolyMulOneSub_evalHom, ihq cs (Nat.succ.inj hlen)]; ring
      dsimp only [pairMults, pairwiseNegClauses]
      rw [zipWith_append_lists _ _ _ _ _ (by simp [List.length_map]), List.sum_append,
        hpos, hhead, htail]
      have hid : (1 - x u) * ((clauseToCircuit R (us.map fun v => (⟨v, true⟩ : Lit n))).evalHom ι x +
          (List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
            (pairMults R us) (pairwiseNegClauses us)).sum) = (1 - x u) * (1 - (us.map x).sum) := by
        rw [ih]
      simp only [List.map_cons, List.sum_cons]
      calc (1 - x u) * (clauseToCircuit R (us.map fun v => (⟨v, true⟩ : Lit n))).evalHom ι x +
            (-(x u * (us.map x).sum) + (1 - x u) * (List.zipWith (fun q c =>
              SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
              (pairMults R us) (pairwiseNegClauses us)).sum)
          = (1 - x u) * ((clauseToCircuit R (us.map fun v => (⟨v, true⟩ : Lit n))).evalHom ι x +
              (List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
                (pairMults R us) (pairwiseNegClauses us)).sum) - x u * (us.map x).sum := by ring
        _ = 1 - (x u + (us.map x).sum) := by rw [hid]; ring

-- Helper: partition sum of edge variables by `pigeonEdges` equals full variable sum.
private theorem sum_pigeonEdges_eq {L R : Nat} {S : Type} [AddCommMonoid S]
    (G : BipartitePHPGraph L R) (x : Fin G.numEdges → S) :
    ((List.finRange L).map fun i => ((G.pigeonEdges i).map x).sum).sum =
      ((List.finRange G.numEdges).map x).sum := by
  let g : Fin G.numEdges → Nat := fun e => (G.src e).val
  have hg : ∀ e : Fin G.numEdges, g e < L := fun e => (G.src e).isLt
  have hs := sum_filter_finRange_eq g hg x
  rw [← hs]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i _
  congr 1
  dsimp only [BipartitePHPGraph.pigeonEdges]
  apply congrArg (List.map x)
  apply List.filter_congr
  intro e _
  simp [g, Fin.ext_iff]

-- Helper: partition sum of edge variables by `holeEdges` equals full variable sum.
private theorem sum_holeEdges_eq {L R : Nat} {S : Type} [AddCommMonoid S]
    (G : BipartitePHPGraph L R) (x : Fin G.numEdges → S) :
    ((List.finRange R).map fun j => ((G.holeEdges j).map x).sum).sum =
      ((List.finRange G.numEdges).map x).sum := by
  have hs := sum_filter_finRange_eq (fun e => (G.dst e).val) (fun e => (G.dst e).isLt) x
  rw [← hs]; congr 1; apply List.map_congr_left; intro j _; congr 1
  dsimp only [BipartitePHPGraph.holeEdges]; congr 1; apply List.filter_congr; intro e _; simp [Fin.ext_iff]

private theorem sparsePolyToMvPoly_totalDegree_le {R : Type} [CommRing R] {n : Nat}
    (p : SparsePoly R n) (D : Nat) (h : ∀ t ∈ p, t.2.length ≤ D) : (sparsePolyToMvPoly p).totalDegree ≤ D := by
  induction p with
  | nil => simp [sparsePolyToMvPoly, SparsePoly.evalHom]
  | cons t ts ih =>
      rcases t with ⟨c, m⟩
      have hts := ih fun t' ht' => h t' (List.mem_cons_of_mem _ ht')
      have hterm : ((MvPolynomial.C c * (m.map (MvPolynomial.X (R := R))).prod) :
          MvPolynomial (Fin n) R).totalDegree ≤ D := by
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, Nat.zero_add]
        have hm_deg : ∀ vs : List (Fin n), (vs.map (MvPolynomial.X (R := R))).prod.totalDegree ≤ vs.length := by
          intro vs; induction vs with
          | nil => simp
          | cons v _ ihv =>
              simp only [List.map_cons, List.prod_cons, List.length_cons] at ihv ⊢
              have hx := totalDegree_X_le_one (R := R) v
              exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)
        exact le_trans (hm_deg m) (h _ List.mem_cons_self)
      have hsum_eq : sparsePolyToMvPoly ((c, m) :: ts) =
          MvPolynomial.C c * (m.map MvPolynomial.X).prod + sparsePolyToMvPoly ts := rfl
      rw [hsum_eq]; exact le_trans (MvPolynomial.totalDegree_add _ _) (max_le hterm hts)

private theorem clauseToCircuit_totalDegree_le (R : Type) [CommRing R] {n : Nat} (c : Clause n) :
    (clauseToCircuit R c).toMvPoly.totalDegree ≤ c.length :=
  le_trans (clauseToCircuit R c).totalDegree_toMvPoly_le (clauseToCircuit_bounds R c).2

private theorem sparsePolyScale_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (r : R) (p : SparsePoly R n) (x : Fin n → S) :
    SparsePoly.evalHom ι (sparsePolyScale r p) x = ι r * SparsePoly.evalHom ι p x := by
  induction p with
  | nil => simp [sparsePolyScale, SparsePoly.evalHom]
  | cons t _ ih =>
      rcases t with ⟨c, m⟩
      simp only [sparsePolyScale, SparsePoly.evalHom, List.map_cons, List.sum_cons, map_mul] at ih ⊢
      rw [ih]; ring

private theorem sparsePolyScale_symbolSize {R : Type} [CommRing R] {n : Nat}
    (r : R) (p : SparsePoly R n) : SparsePoly.symbolSize (sparsePolyScale r p) = SparsePoly.symbolSize p := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [sparsePolyScale, SparsePoly.symbolSize, List.map_cons, List.sum_cons] at ih ⊢; omega

private theorem sparsePolyScale_totalDegree_le {R : Type} [CommRing R] {n : Nat}
    (r : R) (p : SparsePoly R n) : (sparsePolyToMvPoly (sparsePolyScale r p)).totalDegree ≤
      (sparsePolyToMvPoly p).totalDegree := by
  rw [sparsePolyToMvPoly_scale]; refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_; simp

private def graphBijectiveNSAxPolys (R : Type) [CommRing R] (R_holes : Nat)
    (G : BipartitePHPGraph (R_holes + 1) R_holes) : List (SparsePoly R G.numEdges) :=
  ((List.finRange (R_holes + 1)).map fun _ => ([(1, [])] : SparsePoly R G.numEdges)) ++
  ((List.finRange R_holes).flatMap fun j =>
    (pairMults R (G.holeEdges j)).map (sparsePolyScale (-1))) ++
  ((List.finRange (R_holes + 1)).flatMap fun i => pairMults R (G.pigeonEdges i)) ++
  ((List.finRange R_holes).map fun _ => ([(-(1 : R), [])] : SparsePoly R G.numEdges))

private theorem graphBijectiveNSAxPolys_len (R : Type) [CommRing R] (R_holes : Nat)
    (G : BipartitePHPGraph (R_holes + 1) R_holes) :
    (graphBijectiveNSAxPolys R R_holes G).length =
      (cnfToPolySystem R (graphBijectivePHPCNF G)).length := by
  have h1 : ((List.finRange R_holes).flatMap fun j =>
      (pairMults R (G.holeEdges j)).map (sparsePolyScale (-1))).length =
      (graphHoleInjClauses G).length := by
    simp only [graphHoleInjClauses]
    exact flatMap_length_eq_of _ _ (fun j => by simp [pairMults_length]) _
  have h2 : ((List.finRange (R_holes + 1)).flatMap fun i =>
      pairMults R (G.pigeonEdges i)).length = (graphFuncClauses G).length := by
    simp only [graphFuncClauses]
    exact flatMap_length_eq_of _ _ (fun i => pairMults_length R (G.pigeonEdges i)) _
  simp only [graphBijectiveNSAxPolys, cnfToPolySystem, graphBijectivePHPCNF, List.length_map,
    List.length_append, h1, h2]
  simp [graphTotalityClauses, graphOntoClauses]

private theorem list_map_add_sum {α S : Type} [AddCommMonoid S] (xs : List α) (f g : α → S) :
    (xs.map f).sum + (xs.map g).sum = (xs.map fun a => f a + g a).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ← ih, add_assoc, add_left_comm]

private theorem list_map_sub_sum {α S : Type} [CommRing S] (xs : List α) (f g : α → S) :
    (xs.map fun a => f a - g a).sum = (xs.map f).sum - (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]; ring

private theorem list_map_neg_sum {α S : Type} [CommRing S] (xs : List α) (f : α → S) :
    (xs.map fun a => -f a).sum = -(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih]; ring

private theorem list_map_const_one_sum {α S : Type} [CommRing S] (xs : List α) :
    (xs.map fun _ => (1 : S)).sum = (xs.length : S) := by
  induction xs with
  | nil => simp
  | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, ih]; ring

private theorem zipWith_getElem_mem {α β : Type} :
    ∀ (xs : List α) (ys : List β) (idx : Nat) (h1 : idx < xs.length) (h2 : idx < ys.length),
      (xs[idx]'h1, ys[idx]'h2) ∈ List.zipWith Prod.mk xs ys
  | [], _, idx, h1, _ => by cases h1
  | _ :: _, [], _, _, h2 => by cases h2
  | _ :: _, _ :: _, 0, _, _ => List.mem_cons_self
  | _ :: xs, _ :: ys, k + 1, h1, h2 =>
      List.mem_cons_of_mem _ (zipWith_getElem_mem xs ys k
        (Nat.lt_of_succ_lt_succ h1) (Nat.lt_of_succ_lt_succ h2))

private theorem sum_finRange_eq_finset_sum {m : Nat} {S : Type} [AddCommMonoid S] (f : Fin m → S) :
    ((List.finRange m).map f).sum = ∑ i : Fin m, f i := by
  classical
  let s : Finset (Fin m) := ⟨↑(List.finRange m), List.nodup_finRange m⟩
  have hs : s = Finset.univ := by ext v; change v ∈ (↑(List.finRange m) : Multiset (Fin m)) ↔ _; simp
  rw [← hs, Finset.sum_eq_multiset_sum]; simp [s]

private theorem zipWith_clauseToCircuit_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ (qs : List (SparsePoly R n)) (cs : List (Clause n)), qs.length = cs.length →
      (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
        qs (cs.map (clauseToCircuit R))).sum =
      (List.zipWith (fun q cl => SparsePoly.evalHom ι q x * (clauseToCircuit R cl).evalHom ι x)
        qs cs).sum
  | [], [], _ => rfl
  | q :: qs, cl :: cls, hlen => by
      simp [zipWith_clauseToCircuit_evalHom ι x qs cls (Nat.succ.inj hlen)]
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

private theorem zipWith_scale_clauseToCircuit_evalHom {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) (c : R) :
    ∀ (qs : List (SparsePoly R n)) (cs : List (Clause n)), qs.length = cs.length →
      (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
        (qs.map (sparsePolyScale c)) (cs.map (clauseToCircuit R))).sum =
      ι c * (List.zipWith (fun q cl => SparsePoly.evalHom ι q x * (clauseToCircuit R cl).evalHom ι x)
        qs cs).sum
  | [], [], _ => by simp
  | q :: qs, cl :: cls, hlen => by
      have ih := zipWith_scale_clauseToCircuit_evalHom ι x c qs cls (Nat.succ.inj hlen)
      simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, sparsePolyScale_evalHom, ih]
      change ι c * _ * _ + ι c * _ = _
      ring
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

/-- **Explicit Linear-Size Constant-Degree `NSProof` on Bounded-Degree `graphBijectivePHPCNF G`:**
For *every* commutative ring `R` and any `(R_holes + 1, R_holes)` bipartite graph `G`,
constructs a Nullstellensatz refutation of `graphBijectivePHPCNF G` (with zero Boolean axioms
needed), whose degree is `≤ Δ` and whose size is `O(R_holes)` when `G.MaxDegree Δ`. -/
noncomputable def nsProof_graphBijectivePHP (R : Type) [CommRing R] (R_holes : Nat)
    (G : BipartitePHPGraph (R_holes + 1) R_holes) :
    NSProof R (cnfToPolySystem R (graphBijectivePHPCNF G)) where
  axPolys := graphBijectiveNSAxPolys R R_holes G
  axLen := graphBijectiveNSAxPolys_len R R_holes G
  boolPolys _ := []
  sum_eq_one := fun {S} [CommRing S] ι x => by
    have hbool : ((List.finRange G.numEdges).map fun i =>
        SparsePoly.evalHom ι ([] : SparsePoly R G.numEdges) x * (x i ^ 2 - x i)).sum = 0 :=
      List.sum_eq_zero fun y hy => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; simp [SparsePoly.evalHom]
    rw [hbool, add_zero,
      sum_finRange_eq_zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
        (graphBijectiveNSAxPolys R R_holes G) (cnfToPolySystem R (graphBijectivePHPCNF G))
        (graphBijectiveNSAxPolys_len R R_holes G)]
    unfold graphBijectiveNSAxPolys cnfToPolySystem graphBijectivePHPCNF
    simp only [List.map_append]
    have hlen1 : ((List.finRange (R_holes + 1)).map
          (fun _ => ([(1, [])] : SparsePoly R G.numEdges))).length =
        ((graphTotalityClauses G).map (clauseToCircuit R)).length := by simp [graphTotalityClauses]
    have hlen2 : ((List.finRange R_holes).flatMap fun j =>
          (pairMults R (G.holeEdges j)).map (sparsePolyScale (-1))).length =
        ((graphHoleInjClauses G).map (clauseToCircuit R)).length := by
      simp only [graphHoleInjClauses, List.map_flatMap]
      exact flatMap_length_eq_of _ _ (fun j => by simp [pairMults_length]) _
    have hlen3 : ((List.finRange (R_holes + 1)).flatMap fun i =>
          pairMults R (G.pigeonEdges i)).length =
        ((graphFuncClauses G).map (clauseToCircuit R)).length := by
      simp only [graphFuncClauses, List.map_flatMap]
      exact flatMap_length_eq_of _ _ (fun i => by simp [pairMults_length]) _
    rw [zipWith_append_lists _ _ _ _ _ (by simp only [List.length_append, hlen1, hlen2, hlen3]),
      zipWith_append_lists _ _ _ _ _ (by simp only [List.length_append, hlen1, hlen2]),
      zipWith_append_lists _ _ _ _ _ hlen1]
    simp only [List.sum_append]
    have hzipMap : ∀ {α : Type} (c : R) (xs : List α) (f : α → List (Fin G.numEdges)),
        (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
          (xs.map fun _ => ([(c, [])] : SparsePoly R G.numEdges))
          (xs.map fun a => clauseToCircuit R ((f a).map fun e => ⟨e, true⟩))).sum =
        (xs.map fun a => ι c * (clauseToCircuit R ((f a).map fun e => ⟨e, true⟩)).evalHom ι x).sum := by
      intro α c xs f
      induction xs with
      | nil => simp
      | cons a xs ih =>
          simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, ih]
          congr 1; simp [SparsePoly.evalHom]
    have htot : (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
          ((List.finRange (R_holes + 1)).map fun _ => ([(1, [])] : SparsePoly R G.numEdges))
          ((graphTotalityClauses G).map (clauseToCircuit R))).sum =
        ((List.finRange (R_holes + 1)).map fun i =>
          (clauseToCircuit R ((G.pigeonEdges i).map fun e => ⟨e, true⟩)).evalHom ι x).sum := by
      unfold graphTotalityClauses; rw [List.map_map]
      change (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
        ((List.finRange (R_holes + 1)).map fun _ => ([(1, [])] : SparsePoly R G.numEdges))
        ((List.finRange (R_holes + 1)).map fun i =>
          clauseToCircuit R ((G.pigeonEdges i).map fun e => ⟨e, true⟩))).sum = _
      rw [hzipMap]; simp
    have honto : (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
          ((List.finRange R_holes).map fun _ => ([(-(1 : R), [])] : SparsePoly R G.numEdges))
          ((graphOntoClauses G).map (clauseToCircuit R))).sum =
        ((List.finRange R_holes).map fun j =>
          -(clauseToCircuit R ((G.holeEdges j).map fun e => ⟨e, true⟩)).evalHom ι x).sum := by
      unfold graphOntoClauses; rw [List.map_map]
      change (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
        ((List.finRange R_holes).map fun _ => ([(-(1 : R), [])] : SparsePoly R G.numEdges))
        ((List.finRange R_holes).map fun j =>
          clauseToCircuit R ((G.holeEdges j).map fun e => ⟨e, true⟩))).sum = _
      rw [hzipMap]; simp
    have hfunc : (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
          ((List.finRange (R_holes + 1)).flatMap fun i => pairMults R (G.pigeonEdges i))
          ((graphFuncClauses G).map (clauseToCircuit R))).sum =
        ((List.finRange (R_holes + 1)).map fun i =>
          (List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
            (pairMults R (G.pigeonEdges i)) (pairwiseNegClauses (G.pigeonEdges i))).sum).sum := by
      unfold graphFuncClauses
      rw [List.map_flatMap, zipWith_flatMap _ _ _ (fun i => by simp [pairMults_length]), sum_flatMap]
      exact congrArg List.sum (List.map_congr_left fun i _ =>
        zipWith_clauseToCircuit_evalHom ι x _ _ (pairMults_length R (G.pigeonEdges i)))
    have hinj : (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
          ((List.finRange R_holes).flatMap fun j =>
            (pairMults R (G.holeEdges j)).map (sparsePolyScale (-1)))
          ((graphHoleInjClauses G).map (clauseToCircuit R))).sum =
        ((List.finRange R_holes).map fun j =>
          -(List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
            (pairMults R (G.holeEdges j)) (pairwiseNegClauses (G.holeEdges j))).sum).sum := by
      unfold graphHoleInjClauses
      rw [List.map_flatMap, zipWith_flatMap _ _ _ (fun j => by simp [pairMults_length]), sum_flatMap]
      refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
      rw [zipWith_scale_clauseToCircuit_evalHom ι x (-1) _ _ (pairMults_length R (G.holeEdges j))]
      simp
    rw [htot, hinj, hfunc, honto]
    have hcombL :
        ((List.finRange (R_holes + 1)).map fun i =>
          (clauseToCircuit R ((G.pigeonEdges i).map fun e => ⟨e, true⟩)).evalHom ι x).sum +
        ((List.finRange (R_holes + 1)).map fun i =>
          (List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
            (pairMults R (G.pigeonEdges i)) (pairwiseNegClauses (G.pigeonEdges i))).sum).sum =
        ((List.finRange (R_holes + 1)).map fun i => 1 - ((G.pigeonEdges i).map x).sum).sum := by
      rw [list_map_add_sum]
      exact congrArg List.sum (List.map_congr_left fun i _ =>
        list_totality_pairs_evalHom ι x (G.pigeonEdges i))
    have hcombR :
        ((List.finRange R_holes).map fun j =>
          -(List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
            (pairMults R (G.holeEdges j)) (pairwiseNegClauses (G.holeEdges j))).sum).sum +
        ((List.finRange R_holes).map fun j =>
          -(clauseToCircuit R ((G.holeEdges j).map fun e => ⟨e, true⟩)).evalHom ι x).sum =
        ((List.finRange R_holes).map fun j => -(1 - ((G.holeEdges j).map x).sum)).sum := by
      rw [list_map_add_sum]
      refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
      have hid := list_totality_pairs_evalHom ι x (G.holeEdges j)
      calc -(List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
              (pairMults R (G.holeEdges j)) (pairwiseNegClauses (G.holeEdges j))).sum +
            -(clauseToCircuit R ((G.holeEdges j).map fun e => ⟨e, true⟩)).evalHom ι x
          = -((clauseToCircuit R ((G.holeEdges j).map fun e => ⟨e, true⟩)).evalHom ι x +
              (List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
                (pairMults R (G.holeEdges j)) (pairwiseNegClauses (G.holeEdges j))).sum) := by ring
        _ = -(1 - ((G.holeEdges j).map x).sum) := by rw [hid]
    have hsL : ((List.finRange (R_holes + 1)).map fun i => 1 - ((G.pigeonEdges i).map x).sum).sum =
        ((R_holes + 1 : Nat) : S) - ((List.finRange G.numEdges).map x).sum := by
      rw [list_map_sub_sum, sum_pigeonEdges_eq, list_map_const_one_sum, List.length_finRange]
    have hsR : ((List.finRange R_holes).map fun j => -(1 - ((G.holeEdges j).map x).sum)).sum =
        -((R_holes : S) - ((List.finRange G.numEdges).map x).sum) := by
      rw [list_map_neg_sum, list_map_sub_sum, sum_holeEdges_eq, list_map_const_one_sum, List.length_finRange]
    let a := ((List.finRange (R_holes + 1)).map fun i =>
      (clauseToCircuit R ((G.pigeonEdges i).map fun e => ⟨e, true⟩)).evalHom ι x).sum
    let b := ((List.finRange R_holes).map fun j =>
      -(List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
        (pairMults R (G.holeEdges j)) (pairwiseNegClauses (G.holeEdges j))).sum).sum
    let c := ((List.finRange (R_holes + 1)).map fun i =>
      (List.zipWith (fun q c => SparsePoly.evalHom ι q x * (clauseToCircuit R c).evalHom ι x)
        (pairMults R (G.pigeonEdges i)) (pairwiseNegClauses (G.pigeonEdges i))).sum).sum
    let d := ((List.finRange R_holes).map fun j =>
      -(clauseToCircuit R ((G.holeEdges j).map fun e => ⟨e, true⟩)).evalHom ι x).sum
    have hrearr : ((a + b) + c) + d = (a + c) + (b + d) := by ring
    change ((a + b) + c) + d = 1
    rw [hrearr, hcombL, hcombR, hsL, hsR, Nat.cast_add, Nat.cast_one]; ring

private theorem zipWith_map_map {α β γ δ : Type} (h : β → γ → δ) (f : α → β) (g : α → γ) :
    ∀ xs : List α, List.zipWith h (xs.map f) (xs.map g) = xs.map fun a => h (f a) (g a)
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_map h f g xs]

private theorem sparsePolyMulOneSub_totalDegree_le {R : Type} [CommRing R] {n : Nat}
    (u : Fin n) (q : SparsePoly R n) :
    (sparsePolyToMvPoly (sparsePolyMulOneSub u q)).totalDegree ≤
      (sparsePolyToMvPoly q).totalDegree + 1 := by
  have heq : sparsePolyToMvPoly (sparsePolyMulOneSub u q) =
      (1 - MvPolynomial.X u) * sparsePolyToMvPoly q :=
    sparsePolyMulOneSub_evalHom MvPolynomial.C u q MvPolynomial.X
  rw [heq]
  have h1 : (1 - MvPolynomial.X u : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
    rw [totalDegree_neg_eq]
    exact totalDegree_X_le_one u
  have hm := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X u) (sparsePolyToMvPoly q)
  omega

private theorem pairMults_pairwiseNegClauses_deg_le (R : Type) [CommRing R] {n : Nat} :
    ∀ l : List (Fin n),
      ∀ pr ∈ List.zipWith Prod.mk (pairMults R l)
        ((pairwiseNegClauses l).map (clauseToCircuit R)),
        (sparsePolyToMvPoly pr.1).totalDegree + pr.2.toMvPoly.totalDegree ≤ l.length
  | [], pr, h => by simp [pairMults, pairwiseNegClauses] at h
  | u :: us, pr, h => by
      dsimp only [pairMults, pairwiseNegClauses] at h
      simp only [List.map_append] at h
      rw [zipWith_append_lists _ _ _ _ _ (by simp [List.length_map])] at h
      rcases List.mem_append.mp h with hhead | htail
      · rw [List.map_map, zipWith_map_map] at hhead
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hhead
        have hp0 : (sparsePolyToMvPoly ([(-(1 : R), [])] : SparsePoly R n)).totalDegree ≤ 0 :=
          sparsePolyToMvPoly_totalDegree_le _ 0 (fun t ht => by simp at ht; simp [ht])
        have hc2 : (clauseToCircuit R [⟨u, false⟩, ⟨v, false⟩]).toMvPoly.totalDegree ≤ 2 :=
          le_trans (clauseToCircuit_totalDegree_le R _) (by simp)
        have hus : 1 ≤ us.length := List.length_pos_of_mem hv
        simp only [List.length_cons, Function.comp_def] at hp0 hc2 ⊢
        omega
      · have hpair_zip : ∀ (qs : List (SparsePoly R n)) (cs : List (AlgCircuit R n)),
            pr ∈ List.zipWith Prod.mk (qs.map (sparsePolyMulOneSub u)) cs →
            ∃ q, (q, pr.2) ∈ List.zipWith Prod.mk qs cs ∧ pr.1 = sparsePolyMulOneSub u q := by
          intro qs cs hmem
          induction qs generalizing cs with
          | nil => cases cs <;> simp at hmem
          | cons q qs ihq =>
              cases cs with
              | nil => simp at hmem
              | cons c cs =>
                  rcases List.mem_cons.mp hmem with h0 | hrest
                  · obtain ⟨h1, h2⟩ := Prod.mk.inj h0
                    refine ⟨q, ?_, h1⟩
                    rw [← h2]
                    exact List.mem_cons_self
                  · obtain ⟨q', hq', heq⟩ := ihq cs hrest
                    exact ⟨q', List.mem_cons_of_mem _ hq', heq⟩
        obtain ⟨q, hq_zip, hpr1⟩ := hpair_zip _ _ htail
        have ih := pairMults_pairwiseNegClauses_deg_le R us (q, pr.2) hq_zip
        have hd1 := sparsePolyMulOneSub_totalDegree_le u q
        rw [hpr1]
        simp only [List.length_cons]
        dsimp only at ih
        omega

private theorem nsProof_degree_le_of_pair {R : Type} [CommRing R] {n d : Nat}
    {axioms : List (AlgCircuit R n)} (π : NSProof R axioms) (axP : List (SparsePoly R n))
    (haxEq : π.axPolys = axP) (haxLen : axP.length = axioms.length)
    (hbool : ∀ i : Fin n, π.boolPolys i = [])
    (hpair : ∀ pr ∈ List.zipWith Prod.mk axP axioms,
      sparsePolyToMvPoly pr.1 = 0 ∨ (sparsePolyToMvPoly pr.1).totalDegree + pr.2.toMvPoly.totalDegree ≤ d) :
    π.degree ≤ d := by
  conv_lhs => unfold NSProof.degree
  apply max_le
  · apply foldr_max_le fun deg hdeg => ?_
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hdeg
    dsimp only
    have hidx : π.axPolys[k.val]'(by rw [π.axLen]; exact k.isLt) = axP[k.val]'(by rw [haxLen]; exact k.isLt) := by
      simp [haxEq]
    rw [hidx]
    split_ifs with h0
    · exact Nat.zero_le _
    · have hzip := zipWith_getElem_mem axP axioms k.val (by rw [haxLen]; exact k.isLt) k.isLt
      exact (hpair _ hzip).resolve_left (not_or.mp h0).1
  · apply foldr_max_le fun deg hdeg => ?_
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hdeg
    dsimp only
    rw [hbool i]
    have hz : sparsePolyToMvPoly ([] : SparsePoly R n) = 0 := by simp [sparsePolyToMvPoly, SparsePoly.evalHom]
    rw [hz]
    simp only [true_or, ↓reduceIte, Nat.zero_le]

/-- **Constant Degree Bound (`≤ Δ`) for `nsProof_graphBijectivePHP`:**
When `G.MaxDegree Δ`, every product term in `nsProof_graphBijectivePHP R R_holes G` has total
degree at most `Δ` over every `[CommRing R]`. -/
theorem nsProof_graphBijectivePHP_degree_le (R : Type) [CommRing R] {R_holes Δ : Nat}
    {G : BipartitePHPGraph (R_holes + 1) R_holes} (hdeg : G.MaxDegree Δ) :
    (nsProof_graphBijectivePHP R R_holes G).degree ≤ Δ := by
  refine nsProof_degree_le_of_pair (nsProof_graphBijectivePHP R R_holes G)
    (graphBijectiveNSAxPolys R R_holes G) rfl (graphBijectiveNSAxPolys_len R R_holes G)
    (fun _ => rfl) fun pr hpr => Or.inr ?_
  have hlen1 : ((List.finRange (R_holes + 1)).map
        (fun _ => ([(1, [])] : SparsePoly R G.numEdges))).length =
      ((graphTotalityClauses G).map (clauseToCircuit R)).length := by simp [graphTotalityClauses]
  have hlen2 : ((List.finRange R_holes).flatMap fun j =>
        (pairMults R (G.holeEdges j)).map (sparsePolyScale (-1))).length =
      ((graphHoleInjClauses G).map (clauseToCircuit R)).length := by
    simp only [graphHoleInjClauses, List.map_flatMap]
    exact flatMap_length_eq_of _ _ (fun j => by simp [pairMults_length]) _
  have hlen3 : ((List.finRange (R_holes + 1)).flatMap fun i =>
        pairMults R (G.pigeonEdges i)).length =
      ((graphFuncClauses G).map (clauseToCircuit R)).length := by
    simp only [graphFuncClauses, List.map_flatMap]
    exact flatMap_length_eq_of _ _ (fun i => by simp [pairMults_length]) _
  unfold graphBijectiveNSAxPolys cnfToPolySystem graphBijectivePHPCNF at hpr
  simp only [List.map_append] at hpr
  rw [zipWith_append_lists _ _ _ _ _ (by simp only [List.length_append, hlen1, hlen2, hlen3]),
    zipWith_append_lists _ _ _ _ _ (by simp only [List.length_append, hlen1, hlen2]),
    zipWith_append_lists _ _ _ _ _ hlen1] at hpr
  rcases List.mem_append.mp hpr with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · unfold graphTotalityClauses at h1
        rw [List.map_map, zipWith_map_map] at h1
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
        have hleft0 : (sparsePolyToMvPoly ([(1, [])] : SparsePoly R G.numEdges)).totalDegree ≤ 0 :=
          sparsePolyToMvPoly_totalDegree_le _ 0 (fun t ht => by simp at ht; simp [ht])
        have hright : (clauseToCircuit R ((G.pigeonEdges i).map fun e => ⟨e, true⟩)).toMvPoly.totalDegree ≤ Δ :=
          le_trans (clauseToCircuit_totalDegree_le R _) (by simpa using hdeg.1 i)
        dsimp only [Function.comp_def] at hright ⊢; omega
      · simp only [graphHoleInjClauses, List.map_flatMap] at h2
        rw [zipWith_flatMap _ _ _ (fun j => by simp [pairMults_length])] at h2
        obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp h2
        have hscale_zip : ∀ (qs : List (SparsePoly R G.numEdges)) (cs : List (AlgCircuit R G.numEdges)),
            pr ∈ List.zipWith Prod.mk (qs.map (sparsePolyScale (-1))) cs →
            ∃ q, (q, pr.2) ∈ List.zipWith Prod.mk qs cs ∧ pr.1 = sparsePolyScale (-1) q := by
          intro qs cs hmem
          induction qs generalizing cs with
          | nil => cases cs <;> simp at hmem
          | cons q qs ihq =>
              cases cs with
              | nil => simp at hmem
              | cons c cs =>
                  rcases List.mem_cons.mp hmem with hhead | hrest
                  · rw [← (Prod.mk.inj hhead).2]
                    exact ⟨q, List.mem_cons_self, (Prod.mk.inj hhead).1⟩
                  · obtain ⟨q', hq', heq⟩ := ihq cs hrest
                    exact ⟨q', List.mem_cons_of_mem _ hq', heq⟩
        obtain ⟨q, hq_zip, hpr1⟩ := hscale_zip _ _ hj
        have hdeg_q := pairMults_pairwiseNegClauses_deg_le R (G.holeEdges j) (q, pr.2) hq_zip
        have hs_deg := sparsePolyScale_totalDegree_le (-1) q
        rw [hpr1]; have hle := hdeg.2 j; dsimp only at hdeg_q ⊢; omega
    · simp only [graphFuncClauses, List.map_flatMap] at h3
      rw [zipWith_flatMap _ _ _ (fun i => by simp [pairMults_length])] at h3
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp h3
      exact le_trans (pairMults_pairwiseNegClauses_deg_le R (G.pigeonEdges i) pr hi) (hdeg.1 i)
  · unfold graphOntoClauses at h4
    rw [List.map_map, zipWith_map_map] at h4
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h4
    have hleft0 : (sparsePolyToMvPoly ([(-(1 : R), [])] : SparsePoly R G.numEdges)).totalDegree ≤ 0 :=
      sparsePolyToMvPoly_totalDegree_le _ 0 (fun t ht => by simp at ht; simp [ht])
    have hright : (clauseToCircuit R ((G.holeEdges j).map fun e => ⟨e, true⟩)).toMvPoly.totalDegree ≤ Δ :=
      le_trans (clauseToCircuit_totalDegree_le R _) (by simpa using hdeg.2 j)
    dsimp only [Function.comp_def] at hright ⊢; omega

private theorem constSparsePoly_map_symbolSize_sum {R : Type} [CommRing R] {n : Nat} {α : Type*}
    (c : R) (xs : List α) :
    ((xs.map fun _ => ([(c, [])] : SparsePoly R n)).map SparsePoly.symbolSize).sum = xs.length := by
  induction xs with
  | nil => simp
  | cons _ xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, ih, SparsePoly.symbolSize,
        List.map_nil, List.sum_nil, List.length_nil]
      omega

private theorem pairMults_list_symbolSize_sum_le {R : Type} [CommRing R] {n Δ : Nat} {α : Type*}
    (edges : α → List (Fin n)) (hdeg : ∀ a, (edges a).length ≤ Δ) (xs : List α) :
    ((xs.flatMap fun a => pairMults R (edges a)).map SparsePoly.symbolSize).sum ≤
      xs.length * (Δ * Δ * (Δ + 1) * 2 ^ Δ) := by
  rw [List.map_flatMap]
  induction xs with
  | nil => simp
  | cons a as ih =>
      have hle := hdeg a
      have ha := pairMults_symbolSize_sum_le R (edges a)
      have hmon : (edges a).length * (edges a).length * ((edges a).length + 1) * 2 ^ (edges a).length ≤
          Δ * Δ * (Δ + 1) * 2 ^ Δ :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hle hle) (by omega))
          (Nat.pow_le_pow_right (by omega) hle)
      simp only [List.flatMap_cons, List.sum_append, List.length_cons, Nat.add_mul, Nat.one_mul] at ih ⊢
      omega

private theorem list_flatMap_scale_symbolSize_sum {R : Type} [CommRing R] {n : Nat} {α : Type*}
    (c : R) (f : α → List (SparsePoly R n)) (xs : List α) :
    ((xs.flatMap fun a => (f a).map (sparsePolyScale c)).map SparsePoly.symbolSize).sum =
      ((xs.flatMap f).map SparsePoly.symbolSize).sum := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, ih]
      congr 1; simp only [List.map_map]
      congr 1; apply List.map_congr_left; intro p _; exact sparsePolyScale_symbolSize c p

/-- **Linear Size Bound (`O(R_holes)` for constant `Δ`) for `nsProof_graphBijectivePHP`:**
When `G.MaxDegree Δ`, the total Nullstellensatz symbol size of `nsProof_graphBijectivePHP`
is at most `(2 * R_holes + 1) * (3 + 2 * Δ + Δ * Δ * (Δ + 2) * 2 ^ Δ)`. -/
theorem nsProof_graphBijectivePHP_size_le (R : Type) [CommRing R] {R_holes Δ : Nat}
    {G : BipartitePHPGraph (R_holes + 1) R_holes} (hdeg : G.MaxDegree Δ) :
    (nsProof_graphBijectivePHP R R_holes G).size ≤
      (2 * R_holes + 1) * (3 + 2 * Δ + Δ * Δ * (Δ + 2) * 2 ^ Δ) := by
  have hax_sum :
      ((graphBijectiveNSAxPolys R R_holes G).map SparsePoly.symbolSize).sum ≤
        (2 * R_holes + 1) * (1 + Δ * Δ * (Δ + 1) * 2 ^ Δ) := by
    unfold graphBijectiveNSAxPolys
    simp only [List.map_append, List.sum_append]
    have h1 := constSparsePoly_map_symbolSize_sum (R := R) (n := G.numEdges) (1 : R)
      (List.finRange (R_holes + 1))
    have h4 := constSparsePoly_map_symbolSize_sum (R := R) (n := G.numEdges) (-1 : R)
      (List.finRange R_holes)
    have h3 := pairMults_list_symbolSize_sum_le (R := R) G.pigeonEdges hdeg.1
      (List.finRange (R_holes + 1))
    have h2 : (((List.finRange R_holes).flatMap fun j =>
          (pairMults R (G.holeEdges j)).map (sparsePolyScale (-1))).map SparsePoly.symbolSize).sum ≤
        R_holes * (Δ * Δ * (Δ + 1) * 2 ^ Δ) := by
      rw [list_flatMap_scale_symbolSize_sum]
      simpa using pairMults_list_symbolSize_sum_le (R := R) G.holeEdges hdeg.2 (List.finRange R_holes)
    rw [List.length_finRange] at h1 h4 h3
    rw [h1, h4]
    nlinarith
  have hbool : ((List.finRange G.numEdges).map fun _ =>
      SparsePoly.symbolSize ([] : SparsePoly R G.numEdges)).sum = 0 :=
    List.sum_eq_zero fun y hy => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      rfl
  have hlen_ax : (cnfToPolySystem R (graphBijectivePHPCNF G)).length ≤
      (2 * R_holes + 1) * (1 + Δ * Δ) := by
    simpa [cnfToPolySystem, List.length_map, show (R_holes + 1) + R_holes = 2 * R_holes + 1 by omega]
      using graphBijectivePHPCNF_length_le hdeg
  have hnum_ed : G.numEdges ≤ (2 * R_holes + 1) * Δ :=
    Nat.le_trans (G.numEdges_le hdeg.1) (Nat.mul_le_mul_right Δ (by omega))
  have hpow1 : 1 ≤ 2 ^ Δ := Nat.one_le_pow Δ 2 (by omega)
  unfold NSProof.size
  change ((graphBijectiveNSAxPolys R R_holes G).map SparsePoly.symbolSize).sum +
    ((List.finRange G.numEdges).map fun _ =>
      SparsePoly.symbolSize ([] : SparsePoly R G.numEdges)).sum +
    (cnfToPolySystem R (graphBijectivePHPCNF G)).length + G.numEdges + 1 ≤ _
  rw [hbool, add_zero]
  have hsq_pow : Δ * Δ ≤ Δ * Δ * 2 ^ Δ := Nat.le_mul_of_pos_right _ hpow1
  have h1_le : 1 ≤ 2 * R_holes + 1 := by omega
  nlinarith

-- Support-cardinality bounds for `MvPolynomial` and `mvPolyToSparsePoly`.
private theorem mvPoly_add_support_card_le {R : Type} [CommRing R] {n : Nat}
    (p q : MvPolynomial (Fin n) R) :
    (p + q).support.card ≤ p.support.card + q.support.card :=
  le_trans (Finset.card_le_card MvPolynomial.support_add) (Finset.card_union_le _ _)

private theorem mvPoly_C_mul_support_card_le {R : Type} [CommRing R] {n : Nat}
    (c : R) (p : MvPolynomial (Fin n) R) :
    (MvPolynomial.C c * p).support.card ≤ p.support.card := by
  classical
  refine Finset.card_le_card fun e he => ?_
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C_mul] at he
  exact MvPolynomial.mem_support_iff.mpr fun h0 => he (by simp [h0])

private theorem mvPoly_X_mul_support_card_le {R : Type} [CommRing R] {n : Nat}
    (v : Fin n) (p : MvPolynomial (Fin n) R) :
    (MvPolynomial.X v * p).support.card ≤ p.support.card := by
  classical
  have hsub : (MvPolynomial.X v * p).support ⊆ p.support.image (· + Finsupp.single v 1) := by
    intro e he
    rw [MvPolynomial.mem_support_iff, mul_comm, MvPolynomial.X] at he
    have hnz : ∃ e₀ ∈ p.support, e = e₀ + Finsupp.single v 1 := by
      by_cases hv : 1 ≤ e v
      · have heq : e = (e - Finsupp.single v 1) + Finsupp.single v 1 := by
          ext w
          simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
            Finsupp.single_apply]
          split_ifs with hw
          · subst hw; omega
          · omega
        have hc : (p * MvPolynomial.monomial (Finsupp.single v 1) 1).coeff e =
            p.coeff (e - Finsupp.single v 1) := by
          conv_lhs => rw [heq, MvPolynomial.coeff_mul_monomial']
          simp
        rw [hc] at he
        exact ⟨e - Finsupp.single v 1, MvPolynomial.mem_support_iff.mpr he, heq⟩
      · exfalso
        apply he
        rw [MvPolynomial.as_sum p, Finset.sum_mul, MvPolynomial.coeff_sum]
        apply Finset.sum_eq_zero
        intro e₀ _
        rw [MvPolynomial.monomial_mul_monomial, mul_one, MvPolynomial.coeff_monomial]
        split_ifs with hmatch
        · exfalso
          have hev := congrArg (fun f : Fin n →₀ Nat => f v) hmatch
          simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_same] at hev
          omega
        · rfl
    obtain ⟨e₀, he₀, rfl⟩ := hnz
    exact Finset.mem_image.mpr ⟨e₀, he₀, rfl⟩
  exact le_trans (Finset.card_le_card hsub) Finset.card_image_le

private theorem mvPoly_C_support_card_le {R : Type} [CommRing R] {n : Nat} (c : R) :
    (MvPolynomial.C c : MvPolynomial (Fin n) R).support.card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  simp only [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at ha hb
  split_ifs at ha with ha0 <;> split_ifs at hb with hb0
  · exact ha0.symm.trans hb0
  all_goals contradiction

private theorem clauseToCircuit_support_card_le (R : Type) [CommRing R] {n : Nat} :
    ∀ c : Clause n, (clauseToCircuit R c).toMvPoly.support.card ≤ 2 ^ c.length
  | [] => by
      have heq : (clauseToCircuit R ([] : Clause n)).toMvPoly = MvPolynomial.C (1 : R) := by
        unfold AlgCircuit.toMvPoly; rw [evalHom_clauseToCircuit]; simp
      rw [heq]; simpa using mvPoly_C_support_card_le (n := n) (1 : R)
  | l :: ls => by
      have ih := clauseToCircuit_support_card_le R ls
      have heq : (clauseToCircuit R (l :: ls)).toMvPoly =
          (if l.sign then 1 - MvPolynomial.X l.var else MvPolynomial.X l.var) *
            (clauseToCircuit R ls).toMvPoly := by
        unfold AlgCircuit.toMvPoly
        rw [evalHom_clauseToCircuit, evalHom_clauseToCircuit]
        simp [List.map_cons, List.prod_cons]
      rw [heq]
      cases hsign : l.sign
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.pow_succ]
        have hx := mvPoly_X_mul_support_card_le l.var (clauseToCircuit R ls).toMvPoly
        omega
      · simp only [↓reduceIte, List.length_cons, Nat.pow_succ]
        have hsub_eq : (1 - MvPolynomial.X l.var) * (clauseToCircuit R ls).toMvPoly =
            (clauseToCircuit R ls).toMvPoly +
              MvPolynomial.C (-1) * (MvPolynomial.X l.var * (clauseToCircuit R ls).toMvPoly) := by
          simp only [map_neg, map_one]; ring
        rw [hsub_eq]
        have h1 := mvPoly_add_support_card_le (clauseToCircuit R ls).toMvPoly
          (MvPolynomial.C (-1) * (MvPolynomial.X l.var * (clauseToCircuit R ls).toMvPoly))
        have h2 := mvPoly_C_mul_support_card_le (-1 : R)
          (MvPolynomial.X l.var * (clauseToCircuit R ls).toMvPoly)
        have h3 := mvPoly_X_mul_support_card_le l.var (clauseToCircuit R ls).toMvPoly
        omega

private theorem mvPolyToSparsePoly_symbolSize_le {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    SparsePoly.symbolSize (mvPolyToSparsePoly p) ≤ p.support.card * (p.totalDegree + 1) := by
  refine sparsePoly_symbolSize_le_of_bounds (mvPolyToSparsePoly p) p.support.card p.totalDegree ?_ ?_
  · simp [mvPolyToSparsePoly]
  · intro t ht
    unfold mvPolyToSparsePoly at ht
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp ht
    have hlen : ((List.finRange n).flatMap fun v => List.replicate (e v) v).length =
        ∑ v : Fin n, e v := by
      have hgen : ∀ (vs : List (Fin n)) (f : Fin n → Nat),
          ((vs.flatMap fun v => List.replicate (f v) v).length) = (vs.map f).sum := by
        intro vs f; induction vs with | nil => simp | cons u us ihu =>
          simp [List.flatMap_cons, List.length_replicate, ihu]
      rw [hgen, sum_finRange_eq_finset_sum]
    rw [hlen]
    have hsub : ∑ v : Fin n, e v = e.sum fun _ k => k :=
      (Finset.sum_subset (Finset.subset_univ _) fun v _ hv => by
        simp only [Finsupp.mem_support_iff, not_not] at hv; exact hv).symm
    rw [hsub]
    exact MvPolynomial.le_totalDegree (Finset.mem_toList.mp he)

-- Bundled trace builder for `PolynomialCalculusPHP.PCProof` tracking degree and support size.
private structure GraphPCTrace (R : Type) [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (maxDeg maxCard : Nat) where
  lines : List (PCLine R n)
  valid : PCValid axioms [] lines
  degLe : ∀ l ∈ lines, (sparsePolyToMvPoly l.poly).totalDegree ≤ maxDeg
  symLe : ∀ l ∈ lines, SparsePoly.symbolSize l.poly ≤ maxCard * (maxDeg + 1)

private structure GraphPCOut (R : Type) [CommRing R] {n : Nat}
    (axioms : List (AlgCircuit R n)) (maxDeg maxCard : Nat)
    (base : GraphPCTrace R axioms maxDeg maxCard)
    (target : MvPolynomial (Fin n) R) (extraBound : Nat) where
  trace : GraphPCTrace R axioms maxDeg maxCard
  idx : Nat
  idx_lt : idx < trace.lines.length
  base_le : base.lines.length ≤ trace.lines.length
  len_le : trace.lines.length ≤ base.lines.length + extraBound
  prevEq : ∀ k, (hk : k < base.lines.length) →
    trace.lines[k]'(Nat.lt_of_lt_of_le hk base_le) = base.lines[k]'hk
  eq_target : sparsePolyToMvPoly (trace.lines[idx]'idx_lt).poly = target

private noncomputable def GraphPCTrace.push {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {maxDeg maxCard : Nat}
    (tr : GraphPCTrace R axioms maxDeg maxCard) (rule : PCRule R n)
    (p : MvPolynomial (Fin n) R)
    (hval : (PCLine.mk rule (mvPolyToSparsePoly p)).Valid axioms (tr.lines.map PCLine.poly))
    (hdeg : p.totalDegree ≤ maxDeg) (hcard : p.support.card ≤ maxCard) :
    GraphPCOut R axioms maxDeg maxCard tr p 1 :=
  let line : PCLine R n := ⟨rule, mvPolyToSparsePoly p⟩
  let tr' : GraphPCTrace R axioms maxDeg maxCard :=
    { lines := tr.lines ++ [line]
      valid := pcValid_append axioms [] tr.lines [line] tr.valid ⟨by simpa using hval, trivial⟩
      degLe := fun l hl => by
        rcases List.mem_append.mp hl with h1 | h2
        · exact tr.degLe l h1
        · simp only [List.mem_singleton] at h2; subst h2
          simpa [line, sparsePolyToMvPoly_mvPolyToSparsePoly] using hdeg
      symLe := fun l hl => by
        rcases List.mem_append.mp hl with h1 | h2
        · exact tr.symLe l h1
        · simp only [List.mem_singleton] at h2; subst h2
          exact le_trans (mvPolyToSparsePoly_symbolSize_le p)
            (Nat.mul_le_mul hcard (Nat.succ_le_succ hdeg)) }
  { trace := tr'
    idx := tr.lines.length
    idx_lt := by simp [tr']
    base_le := by simp [tr']
    len_le := by simp [tr']
    prevEq := fun k hk => by simp [tr', List.getElem_append_left hk]
    eq_target := by
      simp only [tr', List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
        List.getElem_cons_zero]
      exact sparsePolyToMvPoly_mvPolyToSparsePoly p }

private noncomputable def GraphPCOut.compose {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {maxDeg maxCard b1 b2 : Nat}
    {base : GraphPCTrace R axioms maxDeg maxCard} {p1 p2 : MvPolynomial (Fin n) R}
    (o1 : GraphPCOut R axioms maxDeg maxCard base p1 b1)
    (o2 : GraphPCOut R axioms maxDeg maxCard o1.trace p2 b2) :
    GraphPCOut R axioms maxDeg maxCard base p2 (b1 + b2) where
  trace := o2.trace
  idx := o2.idx
  idx_lt := o2.idx_lt
  base_le := Nat.le_trans o1.base_le o2.base_le
  len_le := by have h1 := o1.len_le; have h2 := o2.len_le; omega
  prevEq := fun k hk =>
    (o2.prevEq k (Nat.lt_of_lt_of_le hk o1.base_le)).trans (o1.prevEq k hk)
  eq_target := o2.eq_target

private noncomputable def pcTraceEmitZero {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {maxDeg maxCard : Nat}
    (tr : GraphPCTrace R axioms maxDeg maxCard) :
    GraphPCOut R axioms maxDeg maxCard tr 0 1 :=
  tr.push .zeroStep 0 (by simp [PCLine.Valid, sparsePolyToMvPoly_mvPolyToSparsePoly])
    (by simp) (by simp)

private noncomputable def pcTraceEmitAxiom {R : Type} [CommRing R] {n : Nat}
    {cnf : CNF n} {maxDeg maxCard : Nat}
    (tr : GraphPCTrace R (cnfToPolySystem R cnf) maxDeg maxCard)
    (c : Clause n) (hc : c ∈ cnf)
    (hdeg : (clauseToCircuit R c).toMvPoly.totalDegree ≤ maxDeg)
    (hcard : (clauseToCircuit R c).toMvPoly.support.card ≤ maxCard) :
    GraphPCOut R (cnfToPolySystem R cnf) maxDeg maxCard tr (clauseToCircuit R c).toMvPoly 1 :=
  let j := clauseIndexIn c cnf
  tr.push (.axiomStep j) (clauseToCircuit R c).toMvPoly
    (by
      obtain ⟨hlt, heq⟩ := clauseIndexIn_spec c cnf hc
      let axs := cnfToPolySystem R cnf
      have hlen : j < axs.length := by simp [axs, cnfToPolySystem, j, hlt]
      refine ⟨hlen, ?_⟩
      change sparsePolyToMvPoly (mvPolyToSparsePoly (clauseToCircuit R c).toMvPoly) = (axs[j]'hlen).toMvPoly
      have hmem : axs[j]'hlen = clauseToCircuit R c := by
        simp only [axs, cnfToPolySystem, List.getElem_map]; exact congrArg (clauseToCircuit R) heq
      rw [hmem, sparsePolyToMvPoly_mvPolyToSparsePoly])
    hdeg hcard

private noncomputable def pcTraceEmitLinComb {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {maxDeg maxCard : Nat}
    (tr : GraphPCTrace R axioms maxDeg maxCard) (a b : R) (i j : Nat)
    (hi : i < tr.lines.length) (hj : j < tr.lines.length)
    (hdeg : (MvPolynomial.C a * sparsePolyToMvPoly (tr.lines[i]'hi).poly +
      MvPolynomial.C b * sparsePolyToMvPoly (tr.lines[j]'hj).poly).totalDegree ≤ maxDeg)
    (hcard : (MvPolynomial.C a * sparsePolyToMvPoly (tr.lines[i]'hi).poly +
      MvPolynomial.C b * sparsePolyToMvPoly (tr.lines[j]'hj).poly).support.card ≤ maxCard) :
    GraphPCOut R axioms maxDeg maxCard tr
      (MvPolynomial.C a * sparsePolyToMvPoly (tr.lines[i]'hi).poly +
        MvPolynomial.C b * sparsePolyToMvPoly (tr.lines[j]'hj).poly) 1 :=
  tr.push (.linCombStep a b i j) _
    ⟨by simp [hi], by simp [hj], by simp [sparsePolyToMvPoly_mvPolyToSparsePoly]⟩
    hdeg hcard

private theorem pcTraceEmitLinComb_len {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {maxDeg maxCard : Nat}
    (tr : GraphPCTrace R axioms maxDeg maxCard) (a b : R) (i j : Nat)
    (hi : i < tr.lines.length) (hj : j < tr.lines.length) (hd hc) :
    (pcTraceEmitLinComb tr a b i j hi hj hd hc).trace.lines.length = tr.lines.length + 1 := by
  simp [pcTraceEmitLinComb, GraphPCTrace.push]

private theorem pcTraceEmitLinComb_idx {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {maxDeg maxCard : Nat}
    (tr : GraphPCTrace R axioms maxDeg maxCard) (a b : R) (i j : Nat)
    (hi : i < tr.lines.length) (hj : j < tr.lines.length) (hd hc) :
    (pcTraceEmitLinComb tr a b i j hi hj hd hc).idx = tr.lines.length := rfl

private noncomputable def pcTraceEmitOneSubMul {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {maxDeg maxCard : Nat}
    (tr : GraphPCTrace R axioms maxDeg maxCard) (v : Fin n) (i : Nat) (hi : i < tr.lines.length)
    (hdegX : (MvPolynomial.X v * sparsePolyToMvPoly (tr.lines[i]'hi).poly).totalDegree ≤ maxDeg)
    (hdegSub : ((1 - MvPolynomial.X v) * sparsePolyToMvPoly (tr.lines[i]'hi).poly).totalDegree ≤
      maxDeg)
    (hcardX : (MvPolynomial.X v * sparsePolyToMvPoly (tr.lines[i]'hi).poly).support.card ≤ maxCard)
    (hcardSub : ((1 - MvPolynomial.X v) *
      sparsePolyToMvPoly (tr.lines[i]'hi).poly).support.card ≤ maxCard) :
    GraphPCOut R axioms maxDeg maxCard tr
      ((1 - MvPolynomial.X v) * sparsePolyToMvPoly (tr.lines[i]'hi).poly) 2 :=
  let o1 := tr.push (.mulVarStep v i)
    (MvPolynomial.X v * sparsePolyToMvPoly (tr.lines[i]'hi).poly)
    ⟨by simp [hi], by simp [sparsePolyToMvPoly_mvPolyToSparsePoly]⟩ hdegX hcardX
  let hi' : i < o1.trace.lines.length := Nat.lt_of_lt_of_le hi o1.base_le
  let p := sparsePolyToMvPoly (tr.lines[i]'hi).poly
  have heq_sub : MvPolynomial.C (1 : R) * sparsePolyToMvPoly (o1.trace.lines[i]'hi').poly +
      MvPolynomial.C (-1 : R) * sparsePolyToMvPoly (o1.trace.lines[o1.idx]'o1.idx_lt).poly =
      (1 - MvPolynomial.X v) * p := by
    rw [o1.prevEq i hi, o1.eq_target]; simp only [map_one, one_mul, map_neg]; ring
  let o2 := pcTraceEmitLinComb o1.trace 1 (-1) i o1.idx hi' o1.idx_lt
    (by rw [heq_sub]; exact hdegSub) (by rw [heq_sub]; exact hcardSub)
  { trace := o2.trace
    idx := o2.idx
    idx_lt := o2.idx_lt
    base_le := Nat.le_trans o1.base_le o2.base_le
    len_le := by have h1 := o1.len_le; have h2 := o2.len_le; omega
    prevEq := fun k hk =>
      (o2.prevEq k (Nat.lt_of_lt_of_le hk o1.base_le)).trans (o1.prevEq k hk)
    eq_target := by rw [o2.eq_target, heq_sub] }

private theorem mvPoly_oneSubProd_deg_le {R : Type} [CommRing R] {n : Nat} :
    ∀ xs : List (Fin n),
      (xs.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod.totalDegree ≤
        xs.length
  | [] => by simp
  | a :: xs => by
      have iha := mvPoly_oneSubProd_deg_le (R := R) xs
      have ha : (1 - MvPolynomial.X a : MvPolynomial (Fin n) R).totalDegree ≤ 1 := by
        rw [sub_eq_add_neg]
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
        rw [totalDegree_neg_eq]; exact totalDegree_X_le_one a
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      exact le_trans (MvPolynomial.totalDegree_mul _ _) (by omega)

private theorem mvPoly_oneSubProd_mul_card_le {R : Type} [CommRing R] {n : Nat}
    (p : MvPolynomial (Fin n) R) :
    ∀ xs : List (Fin n),
      ((xs.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod * p).support.card ≤
        p.support.card * 2 ^ xs.length
  | [] => by simp
  | a :: xs => by
      have iha := mvPoly_oneSubProd_mul_card_le p xs
      have heq : ((a :: xs).map fun v =>
            (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod * p =
          ((xs.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod * p) +
          MvPolynomial.C (-1 : R) * (MvPolynomial.X a *
            ((xs.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod * p)) := by
        simp only [List.map_cons, List.prod_cons, map_neg, map_one]; ring
      rw [heq]
      have h1 := mvPoly_add_support_card_le
        ((xs.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod * p)
        (MvPolynomial.C (-1 : R) * (MvPolynomial.X a *
          ((xs.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod * p)))
      have h2 := mvPoly_C_mul_support_card_le (-1 : R)
        (MvPolynomial.X a *
          ((xs.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod * p))
      have h3 := mvPoly_X_mul_support_card_le a
        ((xs.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod * p)
      have hb2 : p.support.card * 2 ^ xs.length + p.support.card * 2 ^ xs.length =
          p.support.card * 2 ^ (a :: xs).length := by
        simp only [List.length_cons, Nat.pow_succ]; ring
      omega

private theorem mvPoly_sparsePoly_mul_card_le {R : Type} [CommRing R] {n : Nat}
    (sp : SparsePoly R n) (p : MvPolynomial (Fin n) R) :
    (sparsePolyToMvPoly sp * p).support.card ≤ sp.length * p.support.card := by
  induction sp with
  | nil => simp [sparsePolyToMvPoly, SparsePoly.evalHom]
  | cons t ts ih =>
      rcases t with ⟨c, m⟩
      have heq : sparsePolyToMvPoly ((c, m) :: ts) * p =
          MvPolynomial.C c * ((m.map MvPolynomial.X).prod * p) +
          sparsePolyToMvPoly ts * p := by
        change (MvPolynomial.C c * (m.map MvPolynomial.X).prod + sparsePolyToMvPoly ts) * p = _
        ring
      rw [heq]
      have hmons : ∀ (ms : List (Fin n)) (r : MvPolynomial (Fin n) R),
          ((ms.map MvPolynomial.X).prod * r).support.card ≤ r.support.card := by
        intro ms r
        induction ms with
        | nil => simp
        | cons v ms' ihm =>
            simp only [List.map_cons, List.prod_cons, mul_assoc]
            exact le_trans (mvPoly_X_mul_support_card_le v _) ihm
      have h1 := mvPoly_add_support_card_le (MvPolynomial.C c * ((m.map MvPolynomial.X).prod * p))
        (sparsePolyToMvPoly ts * p)
      have h2 := mvPoly_C_mul_support_card_le c ((m.map MvPolynomial.X).prod * p)
      have h3 := hmons m p
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem mvPoly_one_sub_list_deg_card_le {R : Type} [CommRing R] {n : Nat} :
    ∀ xs : List (Fin n),
      (1 - (xs.map (MvPolynomial.X (R := R))).sum).totalDegree ≤ 1 ∧
      (1 - (xs.map (MvPolynomial.X (R := R))).sum).support.card ≤ xs.length + 1
  | [] => by
      refine ⟨by simp, ?_⟩
      simp only [List.map_nil, List.sum_nil, sub_zero, List.length_nil, Nat.zero_add]
      rw [← MvPolynomial.C_1]
      exact mvPoly_C_support_card_le (n := n) (1 : R)
  | a :: xs => by
      have ih := mvPoly_one_sub_list_deg_card_le (R := R) xs
      have heq : 1 - ((a :: xs).map (MvPolynomial.X (R := R))).sum =
          (1 - (xs.map MvPolynomial.X).sum) + MvPolynomial.C (-1 : R) * MvPolynomial.X a := by
        simp only [List.map_cons, List.sum_cons, map_neg, map_one]; ring
      rw [heq]
      refine ⟨?_, ?_⟩
      · refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ih.1 ?_)
        refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
        rw [MvPolynomial.totalDegree_C, Nat.zero_add]
        exact totalDegree_X_le_one a
      · have h1 := mvPoly_add_support_card_le (1 - (xs.map (MvPolynomial.X (R := R))).sum)
          (MvPolynomial.C (-1 : R) * MvPolynomial.X a)
        have h2 := mvPoly_C_mul_support_card_le (-1 : R) (MvPolynomial.X a : MvPolynomial (Fin n) R)
        have h3 : (MvPolynomial.X a : MvPolynomial (Fin n) R).support.card ≤ 1 := by
          simpa only [mul_one] using le_trans (mvPoly_X_mul_support_card_le a (1 : MvPolynomial (Fin n) R))
            (by rw [← MvPolynomial.C_1]; exact mvPoly_C_support_card_le (n := n) (1 : R))
        simp only [List.length_cons]
        omega

private noncomputable def pcTraceEmitPrefMul {R : Type} [CommRing R] {n : Nat}
    {axioms : List (AlgCircuit R n)} {maxDeg maxCard : Nat} :
    ∀ (pref : List (Fin n)) (tr : GraphPCTrace R axioms maxDeg maxCard) (i : Nat)
      (hi : i < tr.lines.length) (p : MvPolynomial (Fin n) R),
      sparsePolyToMvPoly (tr.lines[i]'hi).poly = p →
      p.totalDegree + pref.length ≤ maxDeg →
      p.support.card * 2 ^ pref.length ≤ maxCard →
      GraphPCOut R axioms maxDeg maxCard tr
        ((pref.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod * p)
        (2 * pref.length)
  | [], tr, i, hi, p, hp, _, _ =>
      { trace := tr, idx := i, idx_lt := hi, base_le := le_refl _, len_le := by simp
        prevEq := fun _ _ => rfl, eq_target := by simpa using hp }
  | u :: pref, tr, i, hi, p, hp, hdeg, hcard => by
      have hp_deg : p.totalDegree + pref.length ≤ maxDeg := by simp at hdeg; omega
      have hp_card : p.support.card * 2 ^ pref.length ≤ maxCard :=
        le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by simp))) hcard
      let ih := pcTraceEmitPrefMul pref tr i hi p hp hp_deg hp_card
      let pPref := (pref.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod
      have hq_deg : (pPref * p).totalDegree ≤ pref.length + p.totalDegree :=
        le_trans (MvPolynomial.totalDegree_mul _ _)
          (Nat.add_le_add (mvPoly_oneSubProd_deg_le pref) (le_refl _))
      have hq_card := mvPoly_oneSubProd_mul_card_le p pref
      have hdegX : (MvPolynomial.X u *
          sparsePolyToMvPoly (ih.trace.lines[ih.idx]'ih.idx_lt).poly).totalDegree ≤ maxDeg := by
        rw [ih.eq_target]
        have hm := MvPolynomial.totalDegree_mul (MvPolynomial.X u) (pPref * p)
        have hx := totalDegree_X_le_one (R := R) u
        simp only [List.length_cons] at hdeg; dsimp only [pPref] at hm hq_deg; omega
      have hdegSub : ((1 - MvPolynomial.X u) *
          sparsePolyToMvPoly (ih.trace.lines[ih.idx]'ih.idx_lt).poly).totalDegree ≤ maxDeg := by
        rw [ih.eq_target]
        have hm := MvPolynomial.totalDegree_mul (1 - MvPolynomial.X u) (pPref * p)
        have h1u := mvPoly_oneSubProd_deg_le (R := R) [u]
        simp only [List.map_singleton, List.prod_singleton, List.length_singleton] at h1u
        simp only [List.length_cons] at hdeg; dsimp only [pPref] at hm hq_deg; omega
      have hcardX : (MvPolynomial.X u *
          sparsePolyToMvPoly (ih.trace.lines[ih.idx]'ih.idx_lt).poly).support.card ≤ maxCard := by
        rw [ih.eq_target]
        refine le_trans (mvPoly_X_mul_support_card_le u (pPref * p)) (le_trans hq_card ?_)
        exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by simp))) hcard
      have hcardSub : ((1 - MvPolynomial.X u) *
          sparsePolyToMvPoly (ih.trace.lines[ih.idx]'ih.idx_lt).poly).support.card ≤ maxCard := by
        rw [ih.eq_target]
        have h1 := mvPoly_oneSubProd_mul_card_le (pPref * p) [u]
        simp only [List.map_singleton, List.prod_singleton, List.length_singleton, Nat.pow_one] at h1
        have hle : ((1 - MvPolynomial.X u) * (pPref * p)).support.card ≤
            p.support.card * 2 ^ (u :: pref).length := by
          calc _ ≤ (pPref * p).support.card * 2 := h1
            _ ≤ (p.support.card * 2 ^ pref.length) * 2 := Nat.mul_le_mul_right 2 hq_card
            _ = p.support.card * 2 ^ (u :: pref).length := by
                simp only [List.length_cons, Nat.pow_succ]; ring
        exact le_trans hle hcard
      let o2 := pcTraceEmitOneSubMul ih.trace u ih.idx ih.idx_lt hdegX hdegSub hcardX hcardSub
      exact
        { trace := o2.trace, idx := o2.idx, idx_lt := o2.idx_lt
          base_le := Nat.le_trans ih.base_le o2.base_le
          len_le := by have h1 := ih.len_le; have h2 := o2.len_le; simp; omega
          prevEq := fun k hk => (o2.prevEq k (Nat.lt_of_lt_of_le hk ih.base_le)).trans (ih.prevEq k hk)
          eq_target := by
            rw [o2.eq_target, ih.eq_target]
            simp only [List.map_cons, List.prod_cons]; ring }

private theorem mvPoly_singlePairSum_card_le {R : Type} [CommRing R] {n : Nat}
    (pref : List (Fin n)) (u : Fin n) :
    ∀ xs : List (Fin n),
      ((pref.map fun w => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X w).prod *
        (List.zipWith (fun q c => sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)
          (xs.map fun _ => [(-(1 : R), [])])
          (xs.map fun w => [⟨u, false⟩, ⟨w, false⟩])).sum).support.card ≤
      xs.length * (4 * 2 ^ pref.length)
  | [] => by simp
  | z :: zs => by
      have ihz := mvPoly_singlePairSum_card_le (R := R) pref u zs
      let pPref := (pref.map fun w => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X w).prod
      have heq : pPref * (List.zipWith (fun q c =>
            sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)
          ((z :: zs).map fun _ => [(-(1 : R), [])])
          ((z :: zs).map fun w => [⟨u, false⟩, ⟨w, false⟩])).sum =
          pPref * (List.zipWith (fun q c =>
            sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)
          (zs.map fun _ => [(-(1 : R), [])])
          (zs.map fun w => [⟨u, false⟩, ⟨w, false⟩])).sum +
          MvPolynomial.C (-1 : R) * (pPref * (clauseToCircuit R [⟨u, false⟩, ⟨z, false⟩]).toMvPoly) := by
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
        have hs : sparsePolyToMvPoly ([(-(1 : R), [])] : SparsePoly R n) = -1 := by
          simp [sparsePolyToMvPoly, SparsePoly.evalHom]
        rw [hs]; simp only [map_neg, map_one]; ring
      rw [heq]
      have h1 := mvPoly_add_support_card_le
        (pPref * (List.zipWith (fun q c => sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)
          (zs.map fun _ => [(-(1 : R), [])])
          (zs.map fun w => [⟨u, false⟩, ⟨w, false⟩])).sum)
        (MvPolynomial.C (-1 : R) * (pPref * (clauseToCircuit R [⟨u, false⟩, ⟨z, false⟩]).toMvPoly))
      have h2 := mvPoly_C_mul_support_card_le (-1 : R)
        (pPref * (clauseToCircuit R [⟨u, false⟩, ⟨z, false⟩]).toMvPoly)
      have hp_one : (pPref * (clauseToCircuit R [⟨u, false⟩, ⟨z, false⟩]).toMvPoly).support.card ≤
          4 * 2 ^ pref.length := by
        have h1' := mvPoly_oneSubProd_mul_card_le (clauseToCircuit R [⟨u, false⟩, ⟨z, false⟩]).toMvPoly pref
        have h2' := clauseToCircuit_support_card_le R [⟨u, false⟩, ⟨z, false⟩]
        simp only [List.length_cons, List.length_nil] at h2'
        dsimp only [pPref]
        calc _ ≤ (clauseToCircuit R [⟨u, false⟩, ⟨z, false⟩]).toMvPoly.support.card * 2 ^ pref.length := h1'
          _ ≤ 2 ^ 2 * 2 ^ pref.length := Nat.mul_le_mul_right _ h2'
          _ = 4 * 2 ^ pref.length := by norm_num
      dsimp only [pPref] at h1 h2 hp_one ⊢
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

private theorem mvPoly_pairSum_card_le {R : Type} [CommRing R] {n : Nat}
    {Δ maxCard : Nat} (hCard : 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ ≤ maxCard)
    (pref l : List (Fin n)) (hpl : pref.length + l.length ≤ Δ) :
    ((pref.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod *
      (List.zipWith (fun q c => sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)
        (pairMults R l) (pairwiseNegClauses l)).sum).support.card ≤ maxCard := by
  have hsum_card : ∀ (qs : List (SparsePoly R n)) (cs : List (Clause n)),
      qs.length = cs.length → (∀ q ∈ qs, q.length ≤ 2 ^ l.length) →
      (∀ c ∈ cs, c.length ≤ 2) →
      ((pref.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod *
        (List.zipWith (fun q c => sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly) qs cs).sum).support.card ≤
      qs.length * (4 * 2 ^ (pref.length + l.length)) := by
    intro qs cs hqclen hq hcs
    induction qs generalizing cs with
    | nil => cases cs <;> simp at hqclen ⊢
    | cons q qs ihq =>
        cases cs with
        | nil => simp at hqclen
        | cons c cs =>
            simp only [List.zipWith_cons_cons, List.sum_cons, mul_add, List.length_cons,
              Nat.add_mul, Nat.one_mul]
            have h1 := mvPoly_add_support_card_le
              ((pref.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod *
                (sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly))
              ((pref.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod *
                (List.zipWith (fun q c => sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly) qs cs).sum)
            have ihq' := ihq cs (Nat.succ.inj hqclen)
              (fun q' hq' => hq q' (List.mem_cons_of_mem _ hq'))
              (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc'))
            have hterm : ((pref.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod *
                  (sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)).support.card ≤
                4 * 2 ^ (pref.length + l.length) := by
              have h1' := mvPoly_oneSubProd_mul_card_le (sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly) pref
              have h2' := mvPoly_sparsePoly_mul_card_le q (clauseToCircuit R c).toMvPoly
              have h3' := hq q List.mem_cons_self
              have h4' : (clauseToCircuit R c).toMvPoly.support.card ≤ 4 :=
                le_trans (clauseToCircuit_support_card_le R c)
                  (le_trans (Nat.pow_le_pow_right (by omega) (hcs c List.mem_cons_self)) (by norm_num))
              have hpow : 2 ^ l.length * 2 ^ pref.length = 2 ^ (pref.length + l.length) := by
                rw [← Nat.pow_add, Nat.add_comm]
              calc _ ≤ (sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly).support.card * 2 ^ pref.length := h1'
                _ ≤ (q.length * (clauseToCircuit R c).toMvPoly.support.card) * 2 ^ pref.length :=
                    Nat.mul_le_mul_right _ h2'
                _ ≤ (2 ^ l.length * 4) * 2 ^ pref.length :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul h3' h4')
                _ = 4 * 2 ^ (pref.length + l.length) := by rw [← hpow]; ring
            omega
  have hlen_l := pairMults_length R l
  have hb := hsum_card (pairMults R l) (pairwiseNegClauses l) hlen_l
    (pairMults_term_bounds R l).1 (fun c hc => by rw [pairwiseNegClauses_length l c hc])
  have hcnt : (pairMults R l).length ≤ l.length * l.length := by
    rw [hlen_l]; exact pairwiseNegClauses_count_le l
  have hpow : 2 ^ (pref.length + l.length) ≤ 2 ^ Δ := Nat.pow_le_pow_right (by omega) hpl
  have hl0 : l.length ≤ Δ := by omega
  have hdl : Δ * Δ ≤ (Δ + 1) * (Δ + 1) := by nlinarith
  refine le_trans hb ?_
  calc (pairMults R l).length * (4 * 2 ^ (pref.length + l.length))
      ≤ (Δ * Δ) * (4 * 2 ^ Δ) :=
        Nat.mul_le_mul (le_trans hcnt (Nat.mul_le_mul hl0 hl0)) (Nat.mul_le_mul_left 4 hpow)
    _ ≤ ((Δ + 1) * (Δ + 1)) * (4 * 2 ^ Δ) := Nat.mul_le_mul_right _ hdl
    _ = 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ := by ring
    _ ≤ 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ := Nat.le_add_right _ _
    _ ≤ maxCard := hCard

private noncomputable def pcTraceEmitPairHead {R : Type} [CommRing R] {n : Nat}
    {cnf : CNF n} (Δ maxDeg maxCard : Nat) (hΔ : max Δ 2 ≤ maxDeg)
    (hCard : 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ ≤ maxCard)
    (pref : List (Fin n)) (u : Fin n) :
    ∀ (vs : List (Fin n)) (cur : GraphPCTrace R (cnfToPolySystem R cnf) maxDeg maxCard),
      pref.length + 1 + vs.length ≤ Δ →
      (∀ v ∈ vs, [⟨u, false⟩, ⟨v, false⟩] ∈ cnf) →
      GraphPCOut R (cnfToPolySystem R cnf) maxDeg maxCard cur
        ((pref.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod *
          (List.zipWith (fun q c => sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)
            (vs.map fun _ => [(-(1 : R), [])])
            (vs.map fun v => [⟨u, false⟩, ⟨v, false⟩])).sum)
        (vs.length * (2 * Δ + 3) + 1)
  | [], cur, _, _ =>
      let oz := pcTraceEmitZero cur
      { trace := oz.trace, idx := oz.idx, idx_lt := oz.idx_lt, base_le := oz.base_le
        len_le := by have := oz.len_le; omega
        prevEq := oz.prevEq, eq_target := by rw [oz.eq_target]; simp }
  | v :: vs, cur, hvlen, hvs => by
      have h2d : 2 ≤ maxDeg := le_trans (le_max_right Δ 2) hΔ
      have hd : Δ ≤ maxDeg := le_trans (le_max_left Δ 2) hΔ
      have hpowΔ : 1 ≤ 2 ^ Δ := Nat.one_le_pow Δ 2 (by omega)
      let ihv := pcTraceEmitPairHead Δ maxDeg maxCard hΔ hCard pref u vs cur
        (by simp only [List.length_cons] at hvlen ⊢; omega)
        (fun w hw => hvs w (List.mem_cons_of_mem _ hw))
      have hc_mem := hvs v List.mem_cons_self
      have hdeg_2 : (clauseToCircuit R [⟨u, false⟩, ⟨v, false⟩]).toMvPoly.totalDegree ≤ 2 := by
        simpa using clauseToCircuit_totalDegree_le R [⟨u, false⟩, ⟨v, false⟩]
      have hcard_4 : (clauseToCircuit R [⟨u, false⟩, ⟨v, false⟩]).toMvPoly.support.card ≤ 4 := by
        simpa using clauseToCircuit_support_card_le R [⟨u, false⟩, ⟨v, false⟩]
      have h4le : 4 * 2 ^ Δ ≤ maxCard := by
        have h4d : 1 ≤ (Δ + 1) * (Δ + 1) := by nlinarith
        calc 4 * 2 ^ Δ ≤ 4 * ((Δ + 1) * (Δ + 1)) * 2 ^ Δ := by nlinarith
          _ ≤ 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ := by nlinarith
          _ ≤ maxCard := hCard
      have hcard_ax : (clauseToCircuit R [⟨u, false⟩, ⟨v, false⟩]).toMvPoly.support.card ≤ maxCard :=
        le_trans hcard_4 (le_trans (Nat.le_mul_of_pos_right 4 hpowΔ) h4le)
      let oa := pcTraceEmitAxiom ihv.trace [⟨u, false⟩, ⟨v, false⟩] hc_mem (le_trans hdeg_2 h2d) hcard_ax
      have hp2 : pref.length + 2 ≤ Δ := by simp only [List.length_cons] at hvlen; omega
      have hax_deg : (clauseToCircuit R [⟨u, false⟩, ⟨v, false⟩]).toMvPoly.totalDegree +
          pref.length ≤ maxDeg := by omega
      have hp : pref.length ≤ Δ := by omega
      have hpow : 2 ^ pref.length ≤ 2 ^ Δ := Nat.pow_le_pow_right (by omega) hp
      have hax_card : (clauseToCircuit R [⟨u, false⟩, ⟨v, false⟩]).toMvPoly.support.card *
          2 ^ pref.length ≤ maxCard := le_trans (Nat.mul_le_mul hcard_4 hpow) h4le
      let op := pcTraceEmitPrefMul pref oa.trace oa.idx oa.idx_lt _ oa.eq_target hax_deg hax_card
      have hih_lt : ihv.idx < op.trace.lines.length :=
        Nat.lt_of_lt_of_le ihv.idx_lt (Nat.le_trans oa.base_le op.base_le)
      have hih_eq : sparsePolyToMvPoly (op.trace.lines[ihv.idx]'hih_lt).poly =
          sparsePolyToMvPoly (ihv.trace.lines[ihv.idx]'ihv.idx_lt).poly := by
        rw [op.prevEq ihv.idx (Nat.lt_of_lt_of_le ihv.idx_lt oa.base_le), oa.prevEq ihv.idx ihv.idx_lt]
      let pPref := (pref.map fun w => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X w).prod
      have hcomb_eq : MvPolynomial.C (1 : R) *
            sparsePolyToMvPoly (op.trace.lines[ihv.idx]'hih_lt).poly +
          MvPolynomial.C (-1 : R) *
            sparsePolyToMvPoly (op.trace.lines[op.idx]'op.idx_lt).poly =
          pPref * (List.zipWith (fun q c => sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)
            ((v :: vs).map fun _ => [(-(1 : R), [])])
            ((v :: vs).map fun w => [⟨u, false⟩, ⟨w, false⟩])).sum := by
        rw [hih_eq, ihv.eq_target, op.eq_target]
        simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons, map_one, one_mul, map_neg]
        have hs : sparsePolyToMvPoly ([(-(1 : R), [])] : SparsePoly R n) = -1 := by
          simp [sparsePolyToMvPoly, SparsePoly.evalHom]
        rw [hs]; dsimp only [pPref]; ring
      have hcomb_deg : (MvPolynomial.C (1 : R) *
            sparsePolyToMvPoly (op.trace.lines[ihv.idx]'hih_lt).poly +
          MvPolynomial.C (-1 : R) *
            sparsePolyToMvPoly (op.trace.lines[op.idx]'op.idx_lt).poly).totalDegree ≤ maxDeg := by
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, Nat.zero_add]
          exact op.trace.degLe _ (List.getElem_mem hih_lt)
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, Nat.zero_add]
          exact op.trace.degLe _ (List.getElem_mem op.idx_lt)
      have hcomb_card : (MvPolynomial.C (1 : R) *
            sparsePolyToMvPoly (op.trace.lines[ihv.idx]'hih_lt).poly +
          MvPolynomial.C (-1 : R) *
            sparsePolyToMvPoly (op.trace.lines[op.idx]'op.idx_lt).poly).support.card ≤ maxCard := by
        rw [hcomb_eq]
        refine le_trans (mvPoly_singlePairSum_card_le pref u (v :: vs)) ?_
        have hvl : (v :: vs).length ≤ Δ := by omega
        have hdl : Δ ≤ (Δ + 1) * (Δ + 1) := by nlinarith
        calc (v :: vs).length * (4 * 2 ^ pref.length)
            ≤ Δ * (4 * 2 ^ Δ) := Nat.mul_le_mul hvl (Nat.mul_le_mul_left 4 hpow)
          _ ≤ ((Δ + 1) * (Δ + 1)) * (4 * 2 ^ Δ) := Nat.mul_le_mul_right _ hdl
          _ = 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ := by ring
          _ ≤ 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ := Nat.le_add_right _ _
          _ ≤ maxCard := hCard
      let oc := pcTraceEmitLinComb op.trace 1 (-1) ihv.idx op.idx hih_lt op.idx_lt hcomb_deg hcomb_card
      exact
        { trace := oc.trace, idx := oc.idx, idx_lt := oc.idx_lt
          base_le := Nat.le_trans ihv.base_le (Nat.le_trans oa.base_le (Nat.le_trans op.base_le oc.base_le))
          len_le := by
            have h1 := ihv.len_le; have h2 := oa.len_le; have h3 := op.len_le; have h4 := oc.len_le
            have hstep : 1 + 2 * pref.length + 1 ≤ 2 * Δ + 3 := by omega
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul]; omega
          prevEq := fun k hk => by
            have h1 : k < ihv.trace.lines.length := Nat.lt_of_lt_of_le hk ihv.base_le
            have h2 : k < oa.trace.lines.length := Nat.lt_of_lt_of_le h1 oa.base_le
            have h3 : k < op.trace.lines.length := Nat.lt_of_lt_of_le h2 op.base_le
            exact (oc.prevEq k h3).trans ((op.prevEq k h2).trans ((oa.prevEq k h1).trans (ihv.prevEq k hk)))
          eq_target := by rw [oc.eq_target, hcomb_eq] }

private noncomputable def pcTraceEmitPairSum {R : Type} [CommRing R] {n : Nat}
    {cnf : CNF n} (Δ maxDeg maxCard : Nat) (hΔ : max Δ 2 ≤ maxDeg)
    (hCard : 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ ≤ maxCard) :
    ∀ (pref l : List (Fin n)) (tr : GraphPCTrace R (cnfToPolySystem R cnf) maxDeg maxCard),
      pref.length + l.length ≤ Δ →
      (∀ c ∈ pairwiseNegClauses l, c ∈ cnf) →
      GraphPCOut R (cnfToPolySystem R cnf) maxDeg maxCard tr
        ((pref.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod *
          (List.zipWith (fun q c => sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)
            (pairMults R l) (pairwiseNegClauses l)).sum)
        ((l.length + 1) * ((Δ + 1) * (2 * Δ + 4) + 2))
  | pref, [], tr, _, _ => by
      let oz := pcTraceEmitZero tr
      exact
        { trace := oz.trace, idx := oz.idx, idx_lt := oz.idx_lt, base_le := oz.base_le
          len_le := by
            have h1 := oz.len_le
            have hp : 1 ≤ (([] : List (Fin n)).length + 1) * ((Δ + 1) * (2 * Δ + 4) + 2) := by
              simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega
            omega
          prevEq := oz.prevEq
          eq_target := by rw [oz.eq_target]; simp [pairMults, pairwiseNegClauses] }
  | pref, u :: us, tr, hlen, hsub => by
      have hus_mem : ∀ v ∈ us, [⟨u, false⟩, ⟨v, false⟩] ∈ cnf := fun v hv =>
        hsub _ (List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩))
      have hsub_us : ∀ c ∈ pairwiseNegClauses us, c ∈ cnf := fun c hc =>
        hsub c (List.mem_append_right _ hc)
      let oHead := pcTraceEmitPairHead Δ maxDeg maxCard hΔ hCard pref u us tr
        (by simp only [List.length_cons] at hlen; omega) hus_mem
      let oTail := pcTraceEmitPairSum Δ maxDeg maxCard hΔ hCard (u :: pref) us oHead.trace
        (by simp only [List.length_cons] at hlen ⊢; omega) hsub_us
      have hhead_lt : oHead.idx < oTail.trace.lines.length :=
        Nat.lt_of_lt_of_le oHead.idx_lt oTail.base_le
      have hhead_eq : sparsePolyToMvPoly (oTail.trace.lines[oHead.idx]'hhead_lt).poly =
          sparsePolyToMvPoly (oHead.trace.lines[oHead.idx]'oHead.idx_lt).poly :=
        by rw [oTail.prevEq oHead.idx oHead.idx_lt]
      have hfinal_eq : MvPolynomial.C (1 : R) *
            sparsePolyToMvPoly (oTail.trace.lines[oHead.idx]'hhead_lt).poly +
          MvPolynomial.C (1 : R) *
            sparsePolyToMvPoly (oTail.trace.lines[oTail.idx]'oTail.idx_lt).poly =
          ((pref.map fun v => (1 : MvPolynomial (Fin n) R) - MvPolynomial.X v).prod *
            (List.zipWith (fun q c => sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)
              (pairMults R (u :: us)) (pairwiseNegClauses (u :: us))).sum) := by
        rw [hhead_eq, oHead.eq_target, oTail.eq_target]
        simp only [map_one, one_mul, List.map_cons, List.prod_cons, pairMults, pairwiseNegClauses]
        rw [zipWith_append_lists _ _ _ _ _ (by simp [List.length_map]), List.sum_append]
        have hlen_us := pairMults_length R us
        have htail_eq :
            (List.zipWith (fun q c => sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)
              ((pairMults R us).map (sparsePolyMulOneSub u)) (pairwiseNegClauses us)).sum =
            (1 - MvPolynomial.X u) *
              (List.zipWith (fun q c => sparsePolyToMvPoly q * (clauseToCircuit R c).toMvPoly)
                (pairMults R us) (pairwiseNegClauses us)).sum := by
          revert hlen_us
          generalize pairMults R us = qs; generalize pairwiseNegClauses us = cs
          intro hlen_us
          induction qs generalizing cs with
          | nil => cases cs <;> simp at hlen_us ⊢
          | cons q qs ihq =>
              cases cs with
              | nil => simp at hlen_us
              | cons c cs =>
                  simp only [List.map_cons, List.zipWith_cons_cons, List.sum_cons]
                  have hs : sparsePolyToMvPoly (sparsePolyMulOneSub u q) =
                      (1 - MvPolynomial.X u) * sparsePolyToMvPoly q :=
                    sparsePolyMulOneSub_evalHom MvPolynomial.C u q MvPolynomial.X
                  rw [hs, ihq cs (Nat.succ.inj hlen_us)]; ring
        rw [htail_eq]; ring
      have hsum_deg : (MvPolynomial.C (1 : R) *
            sparsePolyToMvPoly (oTail.trace.lines[oHead.idx]'hhead_lt).poly +
          MvPolynomial.C (1 : R) *
            sparsePolyToMvPoly (oTail.trace.lines[oTail.idx]'oTail.idx_lt).poly).totalDegree ≤ maxDeg := by
        refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ?_ ?_)
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, Nat.zero_add]
          exact oTail.trace.degLe _ (List.getElem_mem hhead_lt)
        · refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
          rw [MvPolynomial.totalDegree_C, Nat.zero_add]
          exact oTail.trace.degLe _ (List.getElem_mem oTail.idx_lt)
      have hsum_card : (MvPolynomial.C (1 : R) *
            sparsePolyToMvPoly (oTail.trace.lines[oHead.idx]'hhead_lt).poly +
          MvPolynomial.C (1 : R) *
            sparsePolyToMvPoly (oTail.trace.lines[oTail.idx]'oTail.idx_lt).poly).support.card ≤ maxCard := by
        rw [hfinal_eq]; exact mvPoly_pairSum_card_le hCard pref (u :: us) hlen
      let oc := pcTraceEmitLinComb oTail.trace 1 1 oHead.idx oTail.idx hhead_lt oTail.idx_lt
        hsum_deg hsum_card
      exact
        { trace := oc.trace, idx := oc.idx, idx_lt := oc.idx_lt
          base_le := Nat.le_trans oHead.base_le (Nat.le_trans oTail.base_le oc.base_le)
          len_le := by
            have h1 := oHead.len_le; have h2 := oTail.len_le; have h3 := oc.len_le
            simp only [List.length_cons] at h1 hlen ⊢
            nlinarith
          prevEq := fun k hk => by
            have h1 : k < oHead.trace.lines.length := Nat.lt_of_lt_of_le hk oHead.base_le
            have h2 : k < oTail.trace.lines.length := Nat.lt_of_lt_of_le h1 oTail.base_le
            exact (oc.prevEq k h2).trans ((oTail.prevEq k h1).trans (oHead.prevEq k hk))
          eq_target := by rw [oc.eq_target, hfinal_eq] }

private noncomputable def pcTraceEmitLinearSumFromList {R : Type} [CommRing R] {n : Nat}
    {cnf : CNF n} (Δ maxDeg maxCard : Nat) (hΔ : max Δ 2 ≤ maxDeg)
    (hCard : 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ ≤ maxCard)
    (l : List (Fin n)) (tr : GraphPCTrace R (cnfToPolySystem R cnf) maxDeg maxCard)
    (hl : l.length ≤ Δ)
    (hpos : l.map (fun v => (⟨v, true⟩ : Lit n)) ∈ cnf)
    (hpairs : ∀ c ∈ pairwiseNegClauses l, c ∈ cnf) :
    GraphPCOut R (cnfToPolySystem R cnf) maxDeg maxCard tr
      (1 - (l.map MvPolynomial.X).sum)
      ((l.length + 1) * ((Δ + 1) * (2 * Δ + 4) + 2) + 2) :=
  let oAx := pcTraceEmitAxiom tr (l.map fun v => (⟨v, true⟩ : Lit n)) hpos
    (le_trans (clauseToCircuit_totalDegree_le R _) (by simpa using le_trans hl (le_trans (le_max_left Δ 2) hΔ)))
    (le_trans (clauseToCircuit_support_card_le R _) (by
      have hpow : 2 ^ (l.map fun v => (⟨v, true⟩ : Lit n)).length ≤ 2 ^ Δ := by
        simpa using Nat.pow_le_pow_right (by omega) hl
      have h1pow : 1 ≤ 2 ^ Δ := Nat.one_le_pow Δ 2 (by omega)
      calc 2 ^ (l.map fun v => (⟨v, true⟩ : Lit n)).length ≤ 2 ^ Δ := hpow
        _ ≤ 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ := Nat.le_add_left _ _
        _ ≤ maxCard := hCard))
  let oPairs := pcTraceEmitPairSum Δ maxDeg maxCard hΔ hCard [] l oAx.trace
    (by simpa using hl) hpairs
  let hax_lt : oAx.idx < oPairs.trace.lines.length :=
    Nat.lt_of_lt_of_le oAx.idx_lt oPairs.base_le
  have hax_eq : sparsePolyToMvPoly (oPairs.trace.lines[oAx.idx]'hax_lt).poly =
      sparsePolyToMvPoly (oAx.trace.lines[oAx.idx]'oAx.idx_lt).poly := by
    rw [oPairs.prevEq oAx.idx oAx.idx_lt]
  have hsum_eq : MvPolynomial.C (1 : R) *
        sparsePolyToMvPoly (oPairs.trace.lines[oAx.idx]'hax_lt).poly +
      MvPolynomial.C (1 : R) *
        sparsePolyToMvPoly (oPairs.trace.lines[oPairs.idx]'oPairs.idx_lt).poly =
      1 - (l.map MvPolynomial.X).sum := by
    rw [hax_eq, oAx.eq_target, oPairs.eq_target]
    simp only [map_one, one_mul, List.map_nil, List.prod_nil]
    have hid := list_totality_pairs_evalHom (MvPolynomial.C : R →+* MvPolynomial (Fin n) R) MvPolynomial.X l
    simpa [AlgCircuit.toMvPoly, sparsePolyToMvPoly] using hid
  have hdeg_lin : (1 - (l.map (MvPolynomial.X (R := R))).sum).totalDegree ≤ maxDeg :=
    le_trans (mvPoly_one_sub_list_deg_card_le l).1 (le_trans (by omega) hΔ)
  have hcard_lin : (1 - (l.map (MvPolynomial.X (R := R))).sum).support.card ≤ maxCard := by
    have hpow1 : 1 ≤ 2 ^ Δ := Nat.one_le_pow Δ 2 (by omega)
    have hs := (mvPoly_one_sub_list_deg_card_le (R := R) l).2
    have hdl : Δ + 1 ≤ 4 * (Δ + 1) * (Δ + 1) := by nlinarith
    calc (1 - (l.map (MvPolynomial.X (R := R))).sum).support.card ≤ l.length + 1 := hs
      _ ≤ Δ + 1 := Nat.succ_le_succ hl
      _ ≤ (4 * (Δ + 1) * (Δ + 1)) * 1 := by omega
      _ ≤ (4 * (Δ + 1) * (Δ + 1)) * 2 ^ Δ := Nat.mul_le_mul_left _ hpow1
      _ ≤ 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ := by nlinarith
      _ ≤ maxCard := hCard
  let oc := pcTraceEmitLinComb oPairs.trace 1 1 oAx.idx oPairs.idx hax_lt oPairs.idx_lt
    (by rw [hsum_eq]; exact hdeg_lin) (by rw [hsum_eq]; exact hcard_lin)
  { trace := oc.trace, idx := oc.idx, idx_lt := oc.idx_lt
    base_le := Nat.le_trans oAx.base_le (Nat.le_trans oPairs.base_le oc.base_le)
    len_le := by have h1 := oAx.len_le; have h2 := oPairs.len_le; have h3 := oc.len_le; omega
    prevEq := fun k hk => by
      have h1 : k < oAx.trace.lines.length := Nat.lt_of_lt_of_le hk oAx.base_le
      have h2 : k < oPairs.trace.lines.length := Nat.lt_of_lt_of_le h1 oPairs.base_le
      exact (oc.prevEq k h2).trans ((oPairs.prevEq k h1).trans (oAx.prevEq k hk))
    eq_target := by rw [oc.eq_target, hsum_eq] }

private noncomputable def pcTraceEmitSignedNbrs {R : Type} [CommRing R] {n : Nat}
    {cnf : CNF n} (Δ maxDeg maxCard K : Nat) (hΔ : max Δ 2 ≤ maxDeg)
    (hC1 : 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ ≤ maxCard) (hC2 : K * (Δ + 1) ≤ maxCard)
    (p0 : MvPolynomial (Fin n) R) (k0 : Nat) (tr0 : GraphPCTrace R (cnfToPolySystem R cnf) maxDeg maxCard)
    (i0 : Nat) (hi0 : i0 < tr0.lines.length) (hpi0 : sparsePolyToMvPoly (tr0.lines[i0]'hi0).poly = p0)
    (hp0_deg : p0.totalDegree ≤ 1) (hp0_card : p0.support.card ≤ k0 * (Δ + 1)) :
    ∀ (items : List (List (Fin n) × R)), k0 + items.length ≤ K →
      (∀ x ∈ items, x.1.length ≤ Δ ∧ x.1.map (fun v => (⟨v, true⟩ : Lit n)) ∈ cnf ∧
        (∀ c ∈ pairwiseNegClauses x.1, c ∈ cnf)) →
      GraphPCOut R (cnfToPolySystem R cnf) maxDeg maxCard tr0
        (p0 + (items.map fun x => MvPolynomial.C x.2 * (1 - (x.1.map MvPolynomial.X).sum)).sum)
        (items.length * ((Δ + 1) * ((Δ + 1) * (2 * Δ + 4) + 2) + 3))
  | [], _, _ =>
      { trace := tr0, idx := i0, idx_lt := hi0, base_le := le_refl _, len_le := by simp
        prevEq := fun _ _ => rfl, eq_target := by simp [hpi0] }
  | (l, sgn) :: rest, hk, hitems => by
      have hhd := hitems (l, sgn) List.mem_cons_self
      let hl := hhd.1; let hpos := hhd.2.1; let hpairs := hhd.2.2
      let oR := pcTraceEmitSignedNbrs Δ maxDeg maxCard K hΔ hC1 hC2
        p0 k0 tr0 i0 hi0 hpi0 hp0_deg hp0_card rest
        (by simp only [List.length_cons] at hk; omega)
        (fun x hx => hitems x (List.mem_cons_of_mem _ hx))
      let oL := pcTraceEmitLinearSumFromList Δ maxDeg maxCard hΔ hC1 l oR.trace hl hpos hpairs
      have hj' : oR.idx < oL.trace.lines.length := Nat.lt_of_lt_of_le oR.idx_lt oL.base_le
      have hj_eq : sparsePolyToMvPoly (oL.trace.lines[oR.idx]'hj').poly =
          p0 + (rest.map fun x => MvPolynomial.C x.2 * (1 - (x.1.map MvPolynomial.X).sum)).sum := by
        rw [oL.prevEq oR.idx oR.idx_lt, oR.eq_target]
      have hitem_deg : ∀ xs : List (List (Fin n) × R),
          (p0 + (xs.map fun x => MvPolynomial.C x.2 * (1 - (x.1.map MvPolynomial.X).sum)).sum).totalDegree ≤ 1 := by
        intro xs
        induction xs with
        | nil => simpa using hp0_deg
        | cons x xs ihxs =>
            rw [show p0 + ((x :: xs).map fun y => MvPolynomial.C y.2 * (1 - (y.1.map MvPolynomial.X).sum)).sum =
                (p0 + (xs.map fun y => MvPolynomial.C y.2 * (1 - (y.1.map MvPolynomial.X).sum)).sum) +
                  MvPolynomial.C x.2 * (1 - (x.1.map MvPolynomial.X).sum) by simp; ring]
            refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le ihxs ?_)
            refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
            rw [MvPolynomial.totalDegree_C, Nat.zero_add]
            exact (mvPoly_one_sub_list_deg_card_le x.1).1
      have hitem_card : ∀ xs : List (List (Fin n) × R), (∀ x ∈ xs, x.1.length ≤ Δ) →
          (p0 + (xs.map fun x => MvPolynomial.C x.2 * (1 - (x.1.map MvPolynomial.X).sum)).sum).support.card ≤
            (k0 + xs.length) * (Δ + 1) := by
        intro xs hxs
        induction xs with
        | nil => simpa using hp0_card
        | cons x xs ihxs =>
            rw [show p0 + ((x :: xs).map fun y => MvPolynomial.C y.2 * (1 - (y.1.map MvPolynomial.X).sum)).sum =
                (p0 + (xs.map fun y => MvPolynomial.C y.2 * (1 - (y.1.map MvPolynomial.X).sum)).sum) +
                  MvPolynomial.C x.2 * (1 - (x.1.map MvPolynomial.X).sum) by simp; ring]
            have h1 := mvPoly_add_support_card_le
              (p0 + (xs.map fun y => MvPolynomial.C y.2 * (1 - (y.1.map MvPolynomial.X).sum)).sum)
              (MvPolynomial.C x.2 * (1 - (x.1.map MvPolynomial.X).sum))
            have h2 := mvPoly_C_mul_support_card_le x.2 (1 - (x.1.map (MvPolynomial.X (R := R))).sum)
            have h3 := (mvPoly_one_sub_list_deg_card_le (R := R) x.1).2
            have h4 := hxs x List.mem_cons_self
            have h5 := ihxs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
            simp only [List.length_cons, Nat.add_mul, Nat.one_mul] at h5 ⊢
            omega
      have htgt_eq : MvPolynomial.C (1 : R) * sparsePolyToMvPoly (oL.trace.lines[oR.idx]'hj').poly +
            MvPolynomial.C sgn * sparsePolyToMvPoly (oL.trace.lines[oL.idx]'oL.idx_lt).poly =
          p0 + (((l, sgn) :: rest).map fun x => MvPolynomial.C x.2 * (1 - (x.1.map MvPolynomial.X).sum)).sum := by
        rw [hj_eq, oL.eq_target]; simp only [map_one, one_mul, List.map_cons, List.sum_cons]; ring
      have htgt_deg : (MvPolynomial.C (1 : R) * sparsePolyToMvPoly (oL.trace.lines[oR.idx]'hj').poly +
            MvPolynomial.C sgn * sparsePolyToMvPoly (oL.trace.lines[oL.idx]'oL.idx_lt).poly).totalDegree ≤ maxDeg := by
        rw [htgt_eq]; exact le_trans (hitem_deg ((l, sgn) :: rest)) (le_trans (by omega) hΔ)
      have htgt_card : (MvPolynomial.C (1 : R) * sparsePolyToMvPoly (oL.trace.lines[oR.idx]'hj').poly +
            MvPolynomial.C sgn *
              sparsePolyToMvPoly (oL.trace.lines[oL.idx]'oL.idx_lt).poly).support.card ≤ maxCard := by
        rw [htgt_eq]
        refine le_trans (hitem_card ((l, sgn) :: rest) (fun x hx => (hitems x hx).1)) ?_
        exact le_trans (Nat.mul_le_mul_right (Δ + 1) hk) hC2
      let oc := pcTraceEmitLinComb oL.trace 1 sgn oR.idx oL.idx hj' oL.idx_lt htgt_deg htgt_card
      exact
        { trace := oc.trace, idx := oc.idx, idx_lt := oc.idx_lt
          base_le := Nat.le_trans oR.base_le (Nat.le_trans oL.base_le oc.base_le)
          len_le := by
            let B := (Δ + 1) * (2 * Δ + 4) + 2
            have h1 : oR.trace.lines.length ≤ tr0.lines.length + rest.length * ((Δ + 1) * B + 3) := oR.len_le
            have h2 : oL.trace.lines.length ≤ oR.trace.lines.length + ((l.length + 1) * B + 2) := oL.len_le
            have h3 : oc.trace.lines.length ≤ oL.trace.lines.length + 1 := oc.len_le
            have hmul : (l.length + 1) * B ≤ (Δ + 1) * B := Nat.mul_le_mul_right B (Nat.succ_le_succ hl)
            have hadd : (rest.length + 1) * ((Δ + 1) * B + 3) =
                rest.length * ((Δ + 1) * B + 3) + ((Δ + 1) * B + 3) := by
              rw [Nat.add_mul, Nat.one_mul]
            exact show oc.trace.lines.length ≤ tr0.lines.length + (rest.length + 1) * ((Δ + 1) * B + 3) by
              omega
          prevEq := fun k hk => by
            have h1 : k < oR.trace.lines.length := Nat.lt_of_lt_of_le hk oR.base_le
            have h2 : k < oL.trace.lines.length := Nat.lt_of_lt_of_le h1 oL.base_le
            exact (oc.prevEq k h2).trans ((oL.prevEq k h1).trans (oR.prevEq k hk))
          eq_target := by rw [oc.eq_target, htgt_eq] }

private noncomputable def pcProof_from_one_out {R : Type} [CommRing R] (R_holes Δ maxDeg maxCard : Nat)
    (G : BipartitePHPGraph (R_holes + 1) R_holes)
    (hmaxDeg : maxDeg = max Δ 2)
    (hC2 : (2 * R_holes + 1) * (Δ + 1) ≤ maxCard)
    (tr₀ : GraphPCTrace R (cnfToPolySystem R (graphBijectivePHPCNF G)) maxDeg maxCard)
    (htr₀ : tr₀.lines.length = 0)
    (o0 : GraphPCOut R (cnfToPolySystem R (graphBijectivePHPCNF G)) maxDeg maxCard tr₀ 0 1)
    (target : MvPolynomial (Fin G.numEdges) R)
    (htarget : target = 1)
    (k : Nat) (hk : k = 2 * R_holes + 1)
    (oF : GraphPCOut R (cnfToPolySystem R (graphBijectivePHPCNF G)) maxDeg maxCard o0.trace target
      (k * ((Δ + 1) * ((Δ + 1) * (2 * Δ + 4) + 2) + 3))) :
    { π : PNP.PolynomialCalculusPHP.PCProof R (cnfToPolySystem R (graphBijectivePHPCNF G)) //
      π.degree ≤ max Δ 2 ∧
      π.size ≤ ((2 * R_holes + 1) * ((Δ + 1) * ((Δ + 1) * (2 * Δ + 4) + 2) + 3) + 2) *
        (maxCard * (max Δ 2 + 1) + 1) + 1 } := by
  have heqF : sparsePolyToMvPoly (oF.trace.lines[oF.idx]'oF.idx_lt).poly = 1 :=
    oF.eq_target.trans htarget
  let oFinal := pcTraceEmitLinComb oF.trace 1 0 oF.idx oF.idx oF.idx_lt oF.idx_lt
    (by rw [heqF]; simp)
    (by
      rw [heqF]; simp only [map_one, one_mul, map_zero, zero_mul, add_zero]
      have h1max : 1 ≤ (2 * R_holes + 1) * (Δ + 1) := Nat.mul_pos (by omega) (by omega)
      exact le_trans (mvPoly_C_support_card_le (n := G.numEdges) (1 : R)) (le_trans h1max hC2))
  have hFinal_ne : oFinal.trace.lines ≠ [] :=
    List.ne_nil_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) oFinal.idx_lt)
  have hFinal_one : sparsePolyToMvPoly (oFinal.trace.lines.getLast hFinal_ne).poly = 1 := by
    rw [List.getLast_eq_getElem hFinal_ne]
    have hidx : oFinal.trace.lines.length - 1 = oFinal.idx := by
      dsimp only [oFinal]
      rw [pcTraceEmitLinComb_len, pcTraceEmitLinComb_idx]
      simp
    have heq := oFinal.eq_target
    let idxLast := oFinal.trace.lines.length - 1
    have hLastLt : idxLast < oFinal.trace.lines.length :=
      Nat.sub_lt (List.length_pos_of_ne_nil hFinal_ne) Nat.one_pos
    calc sparsePolyToMvPoly (oFinal.trace.lines[idxLast]'hLastLt).poly
        = sparsePolyToMvPoly (oFinal.trace.lines[oFinal.idx]'oFinal.idx_lt).poly := by
          simp only [idxLast, hidx]
      _ = MvPolynomial.C (1 : R) * sparsePolyToMvPoly (oF.trace.lines[oF.idx]'oF.idx_lt).poly +
          MvPolynomial.C (0 : R) * sparsePolyToMvPoly (oF.trace.lines[oF.idx]'oF.idx_lt).poly := heq
      _ = 1 := by rw [heqF]; simp
  let π : PNP.PolynomialCalculusPHP.PCProof R (cnfToPolySystem R (graphBijectivePHPCNF G)) :=
    { lines := oFinal.trace.lines, valid := oFinal.trace.valid, nonempty := hFinal_ne, derives_one := hFinal_one }
  refine ⟨π, ?_, ?_⟩
  · unfold PNP.PolynomialCalculusPHP.PCProof.degree
    rw [← hmaxDeg]
    exact foldr_max_le fun d hd => by
      obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hd; exact oFinal.trace.degLe l hl
  · have hlen_tr : oFinal.trace.lines.length ≤
        (2 * R_holes + 1) * ((Δ + 1) * ((Δ + 1) * (2 * Δ + 4) + 2) + 3) + 2 := by
      have h0 := o0.len_le; have hF := oF.len_le; have h1 := oFinal.len_le
      have hk_mul : k * ((Δ + 1) * ((Δ + 1) * (2 * Δ + 4) + 2) + 3) =
          (2 * R_holes + 1) * ((Δ + 1) * ((Δ + 1) * (2 * Δ + 4) + 2) + 3) :=
        congrArg (· * _) hk
      omega
    have hsum : (π.lines.map fun l => SparsePoly.symbolSize l.poly + 1).sum ≤
        π.lines.length * (maxCard * (max Δ 2 + 1) + 1) := by
      have hgen : ∀ ls : List (PNP.PolynomialCalculusPHP.PCLine R G.numEdges),
          (∀ l ∈ ls, SparsePoly.symbolSize l.poly + 1 ≤ maxCard * (maxDeg + 1) + 1) →
          (ls.map fun l => SparsePoly.symbolSize l.poly + 1).sum ≤
            ls.length * (maxCard * (maxDeg + 1) + 1) := by
        intro ls hsym
        induction ls with
        | nil => simp
        | cons l ls ih =>
            have h1 := hsym l List.mem_cons_self
            have h2 := ih (fun x hx => hsym x (List.mem_cons_of_mem _ hx))
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega
      rw [← hmaxDeg]
      exact hgen oFinal.trace.lines fun l hl => Nat.succ_le_succ (oFinal.trace.symLe l hl)
    unfold PNP.PolynomialCalculusPHP.PCProof.size
    calc (π.lines.map fun l => SparsePoly.symbolSize l.poly + 1).sum + 1
        ≤ π.lines.length * (maxCard * (max Δ 2 + 1) + 1) + 1 := Nat.succ_le_succ hsum
      _ ≤ _ := Nat.succ_le_succ (Nat.mul_le_mul_right _ hlen_tr)

/-- **Explicit Constant-Degree Polynomial-Size `PCProof` on Bounded-Degree `graphBijectivePHPCNF G`:**
Over *every* commutative ring `R`, for any `(R_holes + 1, R_holes)` bipartite graph `G` with
`G.MaxDegree Δ`, constructs a `PolynomialCalculusPHP.PCProof` refutation of
`graphBijectivePHPCNF G` with degree `≤ max Δ 2` and size polynomial in `R_holes + 1` (for fixed `Δ`). -/
noncomputable def pcProof_graphBijectivePHP (R : Type) [CommRing R] {R_holes Δ : Nat}
    (G : BipartitePHPGraph (R_holes + 1) R_holes) (hdeg : G.MaxDegree Δ) :
    { π : PNP.PolynomialCalculusPHP.PCProof R (cnfToPolySystem R (graphBijectivePHPCNF G)) //
      π.degree ≤ max Δ 2 ∧
      π.size ≤ ((2 * R_holes + 1) * ((Δ + 1) * ((Δ + 1) * (2 * Δ + 4) + 2) + 3) + 2) *
        (max (4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ) ((2 * R_holes + 1) * (Δ + 1)) *
          (max Δ 2 + 1) + 1) + 1 } := by
  let maxDeg := max Δ 2
  let maxCard := max (4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ) ((2 * R_holes + 1) * (Δ + 1))
  have hΔ : max Δ 2 ≤ maxDeg := le_refl _
  have hC1 : 4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ ≤ maxCard := le_max_left _ _
  have hC2 : (2 * R_holes + 1) * (Δ + 1) ≤ maxCard := le_max_right _ _
  let tr₀ : GraphPCTrace R (cnfToPolySystem R (graphBijectivePHPCNF G)) maxDeg maxCard :=
    { lines := [], valid := trivial, degLe := fun _ h => by simp at h, symLe := fun _ h => by simp at h }
  let o0 := pcTraceEmitZero tr₀
  let items : List (List (Fin G.numEdges) × R) :=
    ((List.finRange (R_holes + 1)).map fun i => (G.pigeonEdges i, 1)) ++
    ((List.finRange R_holes).map fun j => (G.holeEdges j, -1))
  have hil : items.length = 2 * R_holes + 1 := by
    dsimp only [items]
    simp only [List.length_append, List.length_map, List.length_finRange]; omega
  have hitems_len : 0 + items.length ≤ 2 * R_holes + 1 := by omega
  have hitems_ok : ∀ x ∈ items, x.1.length ≤ Δ ∧
      x.1.map (fun v => (⟨v, true⟩ : Lit G.numEdges)) ∈ graphBijectivePHPCNF G ∧
      (∀ c ∈ pairwiseNegClauses x.1, c ∈ graphBijectivePHPCNF G) := by
    intro x hx
    rcases List.mem_append.mp hx with hL | hR
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hL
      exact ⟨hdeg.1 i,
        List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩))),
        fun c hc => List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨i, List.mem_finRange i, hc⟩))⟩
    · obtain ⟨h, _, rfl⟩ := List.mem_map.mp hR
      exact ⟨hdeg.2 h,
        List.mem_append_right _ (List.mem_map.mpr ⟨h, List.mem_finRange h, rfl⟩),
        fun c hc => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨h, List.mem_finRange h, hc⟩)))⟩
  have hsum1 : (0 : MvPolynomial (Fin G.numEdges) R) +
      (items.map fun x => MvPolynomial.C x.2 * (1 - (x.1.map MvPolynomial.X).sum)).sum = 1 := by
    dsimp only [items]
    simp only [zero_add, List.map_append, List.sum_append, List.map_map, Function.comp_def,
      map_one, one_mul, map_neg]
    have hL := sum_pigeonEdges_eq G (MvPolynomial.X (R := R))
    have hR := sum_holeEdges_eq G (MvPolynomial.X (R := R))
    rw [list_map_sub_sum, list_map_const_one_sum, hL, List.length_finRange]
    have hRneg : ((List.finRange R_holes).map fun x =>
        -(1 - ((G.holeEdges x).map (MvPolynomial.X (R := R))).sum)).sum =
        -((R_holes : MvPolynomial (Fin G.numEdges) R) -
          ((List.finRange G.numEdges).map MvPolynomial.X).sum) := by
      rw [list_map_neg_sum, list_map_sub_sum, list_map_const_one_sum, hR, List.length_finRange]
    have hm : ∀ (xs : List (Fin R_holes)) (f : Fin R_holes → MvPolynomial (Fin G.numEdges) R),
        (xs.map fun j => -1 * (1 - f j)).sum = (xs.map fun j => -(1 - f j)).sum := by
      intro xs f; congr 1; exact List.map_congr_left fun j _ => by ring
    rw [hm, hRneg, Nat.cast_add, Nat.cast_one]; ring
  exact pcProof_from_one_out (R := R) R_holes Δ maxDeg maxCard G rfl hC2 tr₀ rfl o0 _ hsum1
    items.length hil
    (pcTraceEmitSignedNbrs Δ maxDeg maxCard (2 * R_holes + 1)
      hΔ hC1 hC2 0 0 o0.trace o0.idx o0.idx_lt o0.eq_target (by simp) (by simp) items hitems_len hitems_ok)

private theorem sum_zipWith_nil_left {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (ι : R →+* S) (x : Fin n → S) :
    ∀ (ps : List (SparsePoly R n)) (cs : List (AlgCircuit R n)),
      (∀ p ∈ ps, p = []) →
      (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x) ps cs).sum = 0
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | p :: ps, c :: cs, hp => by
      have hp0 := hp p List.mem_cons_self
      simp only [List.zipWith_cons_cons, List.sum_cons, hp0, SparsePoly.evalHom, List.map_nil,
        List.sum_nil, zero_mul, zero_add]
      exact sum_zipWith_nil_left ι x ps cs fun q hq => hp q (List.mem_cons_of_mem _ hq)

private theorem zipWith_pair_fst_zero_of_nil {R : Type} [CommRing R] {n : Nat} (pr : SparsePoly R n × AlgCircuit R n) :
    ∀ (ps : List (SparsePoly R n)) (cs : List (AlgCircuit R n)),
      (∀ p ∈ ps, p = []) → pr ∈ List.zipWith Prod.mk ps cs → sparsePolyToMvPoly pr.1 = 0
  | [], _, _, hp => by simp at hp
  | _ :: _, [], _, hp => by simp at hp
  | p :: ps, _ :: cs, hps, hp => by
      rcases List.mem_cons.mp hp with rfl | hr
      · simp [hps p List.mem_cons_self, sparsePolyToMvPoly, SparsePoly.evalHom]
      · exact zipWith_pair_fst_zero_of_nil pr ps cs (fun q hq => hps q (List.mem_cons_of_mem _ hq)) hr

/-- **Linear Degree-`1` Nullstellensatz Refutation of `ontoFPHPAxioms R (n + 1) n`:**
When hole surjectivity is included algebraically as `1 - ∑_{i ≤ n} x_{i, j}`,
`ontoFPHPAxioms R (n + 1) n` admits a degree-`1` Nullstellensatz refutation over *every*
commutative ring `R` using only `+1` on pigeons and `-1` on holes. -/
noncomputable def ontoFPHPAxioms_ns_linear (R : Type) [CommRing R] (n : Nat) :
    { π : NSProof R (ontoFPHPAxioms R (n + 1) n) // π.degree ≤ 1 ∧ π.axPolys.length =
      (ontoFPHPAxioms R (n + 1) n).length } := by
  let axP : List (SparsePoly R ((n + 1) * n)) :=
    (List.finRange (n + 1)).map (fun _ => [(1, [])]) ++
    (List.finRange (fphpColBlock R (n + 1) n).length).map (fun _ => []) ++
    (List.finRange (fphpFuncBlock R (n + 1) n).length).map (fun _ => []) ++
    (List.finRange n).map (fun _ => [(-(1 : R), [])])
  have haxLen : axP.length = (ontoFPHPAxioms R (n + 1) n).length := by
    simp [axP, ontoFPHPAxioms, fphpAxioms, fphpPigeonBlock]
  let π : NSProof R (ontoFPHPAxioms R (n + 1) n) :=
    { axPolys := axP
      axLen := haxLen
      boolPolys := fun _ => []
      sum_eq_one := fun {S} [CommRing S] ι x => by
        have hbool : ((List.finRange ((n + 1) * n)).map fun i =>
            SparsePoly.evalHom ι ([] : SparsePoly R ((n + 1) * n)) x * (x i ^ 2 - x i)).sum = 0 :=
          List.sum_eq_zero fun y hy => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy; simp [SparsePoly.evalHom]
        rw [hbool, add_zero,
          sum_finRange_eq_zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
            axP (ontoFPHPAxioms R (n + 1) n) haxLen]
        dsimp only [axP, ontoFPHPAxioms, fphpAxioms, fphpPigeonBlock]
        rw [zipWith_append_lists _ _ _ _ _ (by simp [List.length_map]),
          zipWith_append_lists _ _ _ _ _ (by simp [List.length_map]),
          zipWith_append_lists _ _ _ _ _ (by simp [List.length_map])]
        simp only [List.sum_append]
        have hcol := sum_zipWith_nil_left ι x
          ((List.finRange (fphpColBlock R (n + 1) n).length).map fun _ => ([] : SparsePoly R ((n + 1) * n)))
          (fphpColBlock R (n + 1) n) (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl)
        have hfunc := sum_zipWith_nil_left ι x
          ((List.finRange (fphpFuncBlock R (n + 1) n).length).map fun _ => ([] : SparsePoly R ((n + 1) * n)))
          (fphpFuncBlock R (n + 1) n) (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl)
        rw [hcol, hfunc, add_zero, add_zero]
        have hpig : (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
            ((List.finRange (n + 1)).map fun _ => ([(1, [])] : SparsePoly R ((n + 1) * n)))
            ((List.finRange (n + 1)).map (fphpPigeonCircuit R (n + 1) n))).sum =
            ((n + 1 : Nat) : S) - ∑ i : Fin (n + 1), ∑ j : Fin n, x (phpVarIdx (n + 1) n i j) := by
          rw [zipWith_map_map]
          have h1 : ((List.finRange (n + 1)).map fun i =>
              SparsePoly.evalHom ι ([(1, [])] : SparsePoly R ((n + 1) * n)) x *
                (fphpPigeonCircuit R (n + 1) n i).evalHom ι x) =
              ((List.finRange (n + 1)).map fun i => 1 - ∑ j : Fin n, x (phpVarIdx (n + 1) n i j)) := by
            refine List.map_congr_left fun i _ => ?_
            rw [evalHom_fphpPigeonCircuit, sum_finRange_eq_finset_sum]
            have hs : SparsePoly.evalHom ι ([(1, [])] : SparsePoly R ((n + 1) * n)) x = 1 := by
              simp [SparsePoly.evalHom]
            rw [hs, one_mul]
          rw [h1, sum_finRange_eq_finset_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul, mul_one]
        have hhole : (List.zipWith (fun q C => SparsePoly.evalHom ι q x * AlgCircuit.evalHom ι C x)
            ((List.finRange n).map fun _ => ([(-(1 : R), [])] : SparsePoly R ((n + 1) * n)))
            ((List.finRange n).map (fphpHoleCircuit R (n + 1) n))).sum =
            -((n : S) - ∑ j : Fin n, ∑ i : Fin (n + 1), x (phpVarIdx (n + 1) n i j)) := by
          rw [zipWith_map_map]
          have h1 : ((List.finRange n).map fun j =>
              SparsePoly.evalHom ι ([(-(1 : R), [])] : SparsePoly R ((n + 1) * n)) x *
                (fphpHoleCircuit R (n + 1) n j).evalHom ι x) =
              ((List.finRange n).map fun j => -(1 - ∑ i : Fin (n + 1), x (phpVarIdx (n + 1) n i j))) := by
            refine List.map_congr_left fun j _ => ?_
            rw [evalHom_fphpHoleCircuit, sum_finRange_eq_finset_sum]
            have hs : SparsePoly.evalHom ι ([(-(1 : R), [])] : SparsePoly R ((n + 1) * n)) x = -1 := by
              simp [SparsePoly.evalHom]
            rw [hs, neg_one_mul]
          rw [h1, sum_finRange_eq_finset_sum, Finset.sum_neg_distrib, Finset.sum_sub_distrib,
            Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
        rw [hpig, hhole, Finset.sum_comm (f := fun j i => x (phpVarIdx (n + 1) n i j)),
          Nat.cast_add, Nat.cast_one]
        ring }
  refine ⟨π, ?_, haxLen⟩
  refine nsProof_degree_le_of_pair π axP rfl haxLen (fun _ => rfl) fun pr hmem => ?_
  dsimp only [axP, ontoFPHPAxioms, fphpAxioms, fphpPigeonBlock] at hmem
  rw [zipWith_append_lists _ _ _ _ _ (by simp [List.length_map]),
    zipWith_append_lists _ _ _ _ _ (by simp [List.length_map]),
    zipWith_append_lists _ _ _ _ _ (by simp [List.length_map])] at hmem
  rcases List.mem_append.mp hmem with h123 | h4
  · rcases List.mem_append.mp h123 with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · rw [zipWith_map_map] at h1
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp h1
        right
        have hp0 : (sparsePolyToMvPoly ([(1, [])] : SparsePoly R ((n + 1) * n))).totalDegree ≤ 0 :=
          sparsePolyToMvPoly_totalDegree_le _ 0 (fun t ht => by simp at ht; simp [ht])
        have hc1 := totalDegree_fphpPigeonCircuit_le (R := R) (n + 1) n i
        dsimp only; omega
      · exact Or.inl (zipWith_pair_fst_zero_of_nil pr _ _
          (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl) h2)
    · exact Or.inl (zipWith_pair_fst_zero_of_nil pr _ _
        (fun p hp => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hp; rfl) h3)
  · rw [zipWith_map_map] at h4
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h4
    right
    have hp0 : (sparsePolyToMvPoly ([(-(1 : R), [])] : SparsePoly R ((n + 1) * n))).totalDegree ≤ 0 :=
      sparsePolyToMvPoly_totalDegree_le _ 0 (fun t ht => by simp at ht; simp [ht])
    have hc1 : (fphpHoleCircuit R (n + 1) n j).toMvPoly.totalDegree ≤ 1 := by
      have heq : (fphpHoleCircuit R (n + 1) n j).toMvPoly =
          1 - ∑ i : Fin (n + 1), MvPolynomial.X (phpVarIdx (n + 1) n i j) := by
        unfold AlgCircuit.toMvPoly; rw [evalHom_fphpHoleCircuit, sum_finRange_eq_finset_sum]
      rw [heq, sub_eq_add_neg]
      refine le_trans (MvPolynomial.totalDegree_add _ _) (max_le (by simp) ?_)
      rw [totalDegree_neg_eq]
      exact le_trans (MvPolynomial.totalDegree_finsetSum _ _)
        (Finset.sup_le fun i _ => totalDegree_X_le_one _)
    dsimp only; omega

/-- **All-Ring Constant-Degree Collapse of `graphBijectivePHPCNF G`:**
Combines choice-free unsatisfiability, bounded clause width `≤ max Δ 2`, linear CNF size,
linear-size degree-`≤ Δ` Nullstellensatz refutations (`NSProof`), and constant-degree
polynomial-size Polynomial Calculus refutations (`PCProof`) across *every* `[CommRing R]`
(including every field `F` regardless of characteristic). -/
theorem graphBijectivePHPCNF_ns_and_pc_collapse (R : Type) [CommRing R] {R_holes Δ : Nat}
    (G : BipartitePHPGraph (R_holes + 1) R_holes) (hdeg : G.MaxDegree Δ) :
    (graphBijectivePHPCNF G).Unsatisfiable ∧
    (∀ c ∈ graphBijectivePHPCNF G, c.length ≤ max Δ 2) ∧
    (cnfSize (graphBijectivePHPCNF G) ≤ (2 * R_holes + 1) * (1 + Δ * Δ) * (max Δ 2 + 1)) ∧
    (∃ π_NS : NSProof R (cnfToPolySystem R (graphBijectivePHPCNF G)),
      π_NS.degree ≤ Δ ∧
      π_NS.size ≤ (2 * R_holes + 1) * (3 + 2 * Δ + Δ * Δ * (Δ + 2) * 2 ^ Δ)) ∧
    (∃ π_PC : PNP.PolynomialCalculusPHP.PCProof R (cnfToPolySystem R (graphBijectivePHPCNF G)),
      π_PC.degree ≤ max Δ 2 ∧
      π_PC.size ≤ ((2 * R_holes + 1) * ((Δ + 1) * ((Δ + 1) * (2 * Δ + 4) + 2) + 3) + 2) *
        (max (4 * (Δ + 1) * (Δ + 1) * 2 ^ Δ + 2 ^ Δ) ((2 * R_holes + 1) * (Δ + 1)) *
          (max Δ 2 + 1) + 1) + 1) := by
  obtain ⟨π_PC, hdeg_PC, hsz_PC⟩ := pcProof_graphBijectivePHP R G hdeg
  exact ⟨graphBijectivePHPCNF_unsat G (Nat.lt_succ_self R_holes),
    graphBijectivePHPCNF_width_le hdeg,
    by simpa [show (R_holes + 1) + R_holes = 2 * R_holes + 1 by omega] using
      cnfSize_graphBijectivePHPCNF_le hdeg,
    ⟨nsProof_graphBijectivePHP R R_holes G,
      nsProof_graphBijectivePHP_degree_le R hdeg,
      nsProof_graphBijectivePHP_size_le R hdeg⟩,
    ⟨π_PC, hdeg_PC, hsz_PC⟩⟩

/-! ## Section 4: Polynomial-Size Dense `OntoFPHP` Refutations (`CP`, `LinearIPS`, `PCR`) -/

/-- **Cubic-Size Cutting Planes Refutation of `bijectivePHPCNF n`:**
Every dense bijective PHP formula admits a Cutting Planes refutation of size at most `3 * (n + 1) ^ 3`. -/
theorem cp_refutes_bijectivePHPCNF_cubic (n : Nat) :
    ∃ π : CPProof (bijectivePHPCNF n), π.size ≤ 3 * (n + 1) ^ 3 := by
  obtain ⟨π₀, hsz⟩ := php_cuttingPlanes_poly_refutation n
  exact ⟨cpProof_lift_subset (phpCNF_subset_bijectivePHPCNF n) π₀, hsz⟩

private theorem local_evalAlgGates_length {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cMap : R → S) (vMap : Fin n → S) : ∀ (vals : List S) (gs : List (AlgGate R n)),
    (evalAlgGates cMap vMap vals gs).length = vals.length + gs.length
  | _, [] => (Nat.add_zero _).symm
  | vals, _ :: gs => by rw [evalAlgGates, local_evalAlgGates_length]; simp; omega

private theorem local_evalAlgGates_append {R S : Type} [Zero S] [Add S] [Mul S] {n : Nat}
    (cMap : R → S) (vMap : Fin n → S) : ∀ (vals : List S) (gs₁ gs₂ : List (AlgGate R n)),
    evalAlgGates cMap vMap vals (gs₁ ++ gs₂) =
      evalAlgGates cMap vMap (evalAlgGates cMap vMap vals gs₁) gs₂
  | _, [], _ => rfl
  | vals, g :: gs₁, gs₂ =>
    local_evalAlgGates_append cMap vMap (vals ++ [evalAlgGate cMap vMap vals g]) gs₁ gs₂

private theorem getD_append_self_len {S : Type} (xs : List S) (a d : S) :
    (xs ++ [a]).getD xs.length d = a := by
  simp [List.getD_eq_getElem?_getD]

private def negAlgCircuit (R : Type) [CommRing R] {n : Nat} (C : AlgCircuit R n) : AlgCircuit R n :=
  if C.out < C.gates.length then
    { gates := C.gates ++ [.const (-1), .mul C.out C.gates.length], out := C.gates.length + 1 }
  else AlgCircuit.const n 0

private theorem evalHom_negAlgCircuit {R S : Type} [CommRing R] [CommRing S] {n : Nat}
    (C : AlgCircuit R n) (ι : R →+* S) (x : Fin n → S) :
    (negAlgCircuit R C).evalHom ι x = -(C.evalHom ι x) := by
  unfold negAlgCircuit; split_ifs with hlt
  · unfold AlgCircuit.evalHom; rw [local_evalAlgGates_append]
    set vals := evalAlgGates (⇑ι) x [] C.gates
    have hlen : vals.length = C.gates.length := by
      simpa using local_evalAlgGates_length (⇑ι) x [] C.gates
    simp only [evalAlgGates, evalAlgGate]
    have hv1 : (vals ++ [ι (-1)]).getD C.out 0 = vals.getD C.out 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : C.out < vals.length)]
    have hv2 : (vals ++ [ι (-1)]).getD C.gates.length 0 = ι (-1) := by
      rw [← hlen]; exact getD_append_self_len vals _ 0
    have hl : (vals ++ [ι (-1)]).length = C.gates.length + 1 := by simp [hlen]
    rw [← hl, getD_append_self_len, hv1, hv2, map_neg, map_one, mul_neg_one]
  · rw [AlgCircuit.evalHom_const, map_zero]
    have h0 : C.evalHom ι x = 0 := by
      unfold AlgCircuit.evalHom; have hlen := local_evalAlgGates_length (⇑ι) x [] C.gates
      simp only [List.length_nil, zero_add] at hlen
      have hge : (evalAlgGates (⇑ι) x [] C.gates).length ≤ C.out := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
    rw [h0, neg_zero]

private theorem numGates_negAlgCircuit_le {R : Type} [CommRing R] {n : Nat}
    (C : AlgCircuit R n) : (negAlgCircuit R C).numGates ≤ C.numGates + 2 := by
  unfold negAlgCircuit; split_ifs
  · simp [AlgCircuit.numGates]
  · simp only [AlgCircuit.numGates, AlgCircuit.const, List.length_singleton]; omega

private theorem list_mul_sum_comm {α S : Type} [CommRing S] (c : S) (xs : List α) (f : α → S) :
    c * (xs.map f).sum = (xs.map fun a => c * f a).sum := by
  induction xs with | nil => simp | cons _ _ ih => simp [mul_add, ih]

private theorem prod_one_sub_nat_eq {S : Type} [CommRing S] :
    ∀ (k : Nat) (f : Nat → S),
      ((List.finRange k).map fun j => 1 - f j.val).prod =
        (1 - ((List.finRange k).map fun j => f j.val).sum) +
        ((List.finRange k).map fun j₁ =>
          ((List.finRange j₁.val).map fun t => 1 - f t.val).prod *
          (((List.finRange k).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
            f j₁.val * f j₂.val).sum).sum
  | 0, _ => by simp
  | k + 1, f => by
      have ih := prod_one_sub_nat_eq k (fun t => f (t + 1))
      rw [List.finRange_succ]; simp only [List.map_cons, List.prod_cons, List.sum_cons]
      have hfilt0 : (((0 : Fin (k + 1)) :: (List.finRange k).map Fin.succ).filter
          fun j₂ => decide ((0 : Fin (k + 1)).val < j₂.val)) = (List.finRange k).map Fin.succ := by
        rw [List.filter_cons]; simp only [Fin.val_zero, Nat.lt_irrefl, decide_false, Bool.false_eq_true,
          ↓reduceIte]
        exact List.filter_eq_self.mpr fun a ha => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha; simp
      have hfl : ∀ (u : Fin k),
          (((0 : Fin (k + 1)) :: (List.finRange k).map Fin.succ).filter fun j₂ : Fin (k + 1) =>
            decide ((Fin.succ u).val < j₂.val)) =
          ((List.finRange k).filter fun j₂ : Fin k => decide (u.val < j₂.val)).map Fin.succ := by
        intro u; rw [List.filter_cons]
        have hlt0 : decide ((Fin.succ u).val < (0 : Fin (k + 1)).val) = false :=
          decide_eq_false (by simp [Fin.val_succ])
        rw [hlt0]; simp only [Bool.false_eq_true, ↓reduceIte, List.filter_map]
        exact congrArg (List.map Fin.succ) (List.filter_congr fun _ _ => by simp [Fin.val_succ])
      rw [hfilt0]; simp only [Fin.val_zero, List.finRange_zero, List.map_nil, List.prod_nil, one_mul,
        List.map_map, Function.comp_def, Fin.val_succ]
      have htail : ((List.finRange k).map fun x : Fin k =>
          ((List.finRange (x.val + 1)).map fun t => 1 - f t.val).prod *
          ((((0 : Fin (k + 1)) :: (List.finRange k).map Fin.succ).filter fun j₂ =>
            decide (x.val + 1 < j₂.val)).map fun j₂ => f (x.val + 1) * f j₂.val).sum).sum =
          (1 - f 0) * ((List.finRange k).map fun x : Fin k =>
            ((List.finRange x.val).map fun t => 1 - f (t.val + 1)).prod *
            (((List.finRange k).filter fun j₂ => decide (x.val < j₂.val)).map fun j₂ =>
              f (x.val + 1) * f (j₂.val + 1)).sum).sum := by
        rw [list_mul_sum_comm]; congr 1; apply List.map_congr_left; intro x _
        have hfx := hfl x
        rw [Fin.val_succ] at hfx
        rw [hfx, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map, List.map_map]
        simp only [Function.comp_def, Fin.val_zero, Fin.val_succ, mul_assoc]
      rw [htail, ih, ← list_mul_sum_comm (f 0)]; ring

private theorem bij_line_balance {S : Type} [CommRing S] (m : Nat) (g : Fin m → S) :
    ((List.finRange m).map fun k => 1 - g k).prod -
      ((List.finRange m).map fun j₁ =>
        ((List.finRange j₁.val).map fun t => 1 - g ⟨t.val, lt_trans t.isLt j₁.isLt⟩).prod *
        (((List.finRange m).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
          g j₁ * g j₂).sum).sum =
      1 - ((List.finRange m).map g).sum := by
  have h := prod_one_sub_nat_eq m (fun t => if ht : t < m then g ⟨t, ht⟩ else 0)
  have hL : ((List.finRange m).map fun j : Fin m => 1 - (if ht : j.val < m then g ⟨j.val, ht⟩ else 0)).prod =
      ((List.finRange m).map fun k => 1 - g k).prod := by simp
  have hS : ((List.finRange m).map fun j : Fin m => if ht : j.val < m then g ⟨j.val, ht⟩ else 0).sum =
      ((List.finRange m).map g).sum := by simp
  have hP : ((List.finRange m).map fun j₁ : Fin m =>
      ((List.finRange j₁.val).map fun t : Fin j₁.val =>
        1 - if ht : t.val < m then g ⟨t.val, ht⟩ else 0).prod *
      (((List.finRange m).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
        (if ht : j₁.val < m then g ⟨j₁.val, ht⟩ else 0) *
        (if ht : j₂.val < m then g ⟨j₂.val, ht⟩ else 0)).sum).sum =
      ((List.finRange m).map fun j₁ =>
        ((List.finRange j₁.val).map fun t => 1 - g ⟨t.val, lt_trans t.isLt j₁.isLt⟩).prod *
        (((List.finRange m).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
          g j₁ * g j₂).sum).sum := by
    congr 1; apply List.map_congr_left; intro j₁ _
    refine congrArg₂ (· * ·) (congrArg List.prod (List.map_congr_left fun t _ => ?_))
      (congrArg List.sum (List.map_congr_left fun j₂ _ => ?_))
    · simp [lt_trans t.isLt j₁.isLt]
    · simp
  rw [hL, hS, hP] at h; rw [h]; ring

private theorem sum_flatMap_swap {α β S : Type} [AddCommMonoid S]
    (xs : List α) (ys : List β) (g : α → β → S) :
    (xs.flatMap fun a => ys.map (g a)).sum = (ys.map fun b => (xs.map fun a => g a b).sum).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp only [List.flatMap_cons, List.sum_append, ih, List.map_cons, List.sum_cons, list_map_add_sum]

private theorem sum_numGates_le {R : Type} {n : Nat} (cs : List (AlgCircuit R n)) (B : Nat)
    (hB : ∀ c ∈ cs, c.numGates ≤ B) : (cs.map AlgCircuit.numGates).sum ≤ cs.length * B := by
  induction cs with
  | nil => simp
  | cons c _ ih =>
      have := hB c List.mem_cons_self; have := ih fun d hd => hB d (List.mem_cons_of_mem _ hd)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- **Quartic-Size All-Ring `LinearIPS` Refutation of `bijectivePHPCNF n`:**
Over *every* nontrivial commutative ring `R`, `bijectivePHPCNF n` has a `LinearIPSProof`
of gate size at most `20 * (n + 2) ^ 4`. -/
theorem linearIPS_refutes_bijectivePHPCNF_quartic (R : Type) [CommRing R] (n : Nat) :
    ∃ π : LinearIPSProof R (cnfToPolySystem R (bijectivePHPCNF n)),
      π.size ≤ 20 * (n + 2) ^ 4 := by
  let N := (n + 1) * n
  let mTot : List (AlgCircuit R N) := (List.finRange (n + 1)).map fun _ => AlgCircuit.const N 1
  let mInj : List (AlgCircuit R N) := (List.finRange (n + 1)).flatMap fun i₁ =>
    ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun _ =>
      (List.finRange n).map fun j => clauseToCircuit R
        ((List.finRange i₁.val).map fun t => (⟨phpVar n ⟨t.val, by omega⟩ j, true⟩ : Lit N))
  let mOnto : List (AlgCircuit R N) := (List.finRange n).map fun _ => AlgCircuit.const N (-1)
  let mFunc : List (AlgCircuit R N) := (List.finRange (n + 1)).flatMap fun i =>
    (List.finRange n).flatMap fun j₁ =>
      ((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun _ =>
        negAlgCircuit R (clauseToCircuit R
          ((List.finRange j₁.val).map fun t => (⟨phpVar n i ⟨t.val, by omega⟩, true⟩ : Lit N)))
  let mults := ((mTot ++ mInj) ++ mOnto) ++ mFunc
  have hmInj_len : mInj.length = ((List.finRange (n + 1)).flatMap fun i₁ =>
      ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
        (List.finRange n).map fun j => phpInjectivityClause n i₁ i₂ j).length :=
    flatMap_length_eq_of _ _ (fun _ => flatMap_length_eq_of _ _ (fun _ => by simp) _) (List.finRange (n + 1))
  have hmFunc_len : mFunc.length = (pigeonFuncCNF n).length :=
    flatMap_length_eq_of _ _ (fun _ => flatMap_length_eq_of _ _ (fun _ => by simp) _) (List.finRange (n + 1))
  have hmLen : mults.length = (cnfToPolySystem R (bijectivePHPCNF n)).length := by
    simp only [mults, mTot, mOnto, cnfToPolySystem, bijectivePHPCNF, fOntoPhpCNF, phpCNF, ontoHoleCNF,
      List.map_append, List.length_append, List.length_map, hmInj_len, hmFunc_len]
  refine ⟨⟨mults, hmLen, fun _ => AlgCircuit.const N 0, ?_⟩, ?_⟩
  · intro S _ ι x
    have hzw := sum_finRange_eq_zipWith (f := fun M C => M.evalHom ι x * C.evalHom ι x) mults
      (cnfToPolySystem R (bijectivePHPCNF n)) hmLen
    have hbool : ((List.finRange N).map fun i =>
        (AlgCircuit.const N (0 : R)).evalHom ι x * (x i ^ 2 - x i)).sum = 0 :=
      List.sum_eq_zero fun _ h => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp h; simp
    rw [hzw, hbool, add_zero]
    have hsplit : (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mults
        (cnfToPolySystem R (bijectivePHPCNF n))).sum =
        (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mTot
          (((List.finRange (n + 1)).map (phpTotalityClause n)).map (clauseToCircuit R))).sum +
        (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mInj
          ((((List.finRange (n + 1)).flatMap fun i₁ =>
            ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
              (List.finRange n).map fun j => phpInjectivityClause n i₁ i₂ j)).map (clauseToCircuit R))).sum +
        (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mOnto
          ((ontoHoleCNF n).map (clauseToCircuit R))).sum +
        (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mFunc
          ((pigeonFuncCNF n).map (clauseToCircuit R))).sum := by
      simp only [mults, cnfToPolySystem, bijectivePHPCNF, fOntoPhpCNF, phpCNF, List.map_append]
      have hmTot_l : mTot.length =
          (((List.finRange (n + 1)).map (phpTotalityClause n)).map (clauseToCircuit R)).length := by simp [mTot]
      have hmOnto_l : mOnto.length = ((ontoHoleCNF n).map (clauseToCircuit R)).length := by
        simp [mOnto, ontoHoleCNF]
      rw [zipWith_append_lists _ _ _ _ _ (by simp [List.length_append, hmTot_l, hmInj_len, hmOnto_l]),
        List.sum_append,
        zipWith_append_lists _ _ _ _ _ (by simp [List.length_append, hmTot_l, hmInj_len]),
        List.sum_append, zipWith_append_lists _ _ _ _ _ hmTot_l, List.sum_append]
    have hTot : (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mTot
        (((List.finRange (n + 1)).map (phpTotalityClause n)).map (clauseToCircuit R))).sum =
        ((List.finRange (n + 1)).map fun i => ((List.finRange n).map fun j => 1 - x (phpVar n i j)).prod).sum := by
      dsimp only [mTot]; rw [List.map_map, zipWith_map_map]; congr 1
      exact List.map_congr_left fun i _ => by
        simp [evalHom_clauseToCircuit, phpTotalityClause, Function.comp_def]
    have hFunc : (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mFunc
        ((pigeonFuncCNF n).map (clauseToCircuit R))).sum =
        -((List.finRange (n + 1)).map fun i => ((List.finRange n).map fun j₁ =>
          ((List.finRange j₁.val).map fun t => 1 - x (phpVar n i ⟨t.val, lt_trans t.isLt j₁.isLt⟩)).prod *
          (((List.finRange n).filter fun j₂ => decide (j₁.val < j₂.val)).map fun j₂ =>
            x (phpVar n i j₁) * x (phpVar n i j₂)).sum).sum).sum := by
      dsimp only [mFunc, pigeonFuncCNF]
      simp only [List.map_flatMap]
      rw [zipWith_flatMap _ _ _ (fun _ => flatMap_length_eq_of _ _ (fun _ => by simp) _),
        sum_flatMap, ← list_map_neg_sum]
      congr 1; apply List.map_congr_left; intro i _
      rw [zipWith_flatMap _ _ _ (fun _ => by simp), sum_flatMap, ← list_map_neg_sum]
      congr 1; apply List.map_congr_left; intro j₁ _
      rw [List.map_map, zipWith_map_map, list_mul_sum_comm, ← list_map_neg_sum]
      congr 1; exact List.map_congr_left fun j₂ _ => by
        simp [evalHom_negAlgCircuit, evalHom_clauseToCircuit, pigeonFuncClause, Function.comp_def]
    have hOnto : (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mOnto
        ((ontoHoleCNF n).map (clauseToCircuit R))).sum =
        -((List.finRange n).map fun j => ((List.finRange (n + 1)).map fun i => 1 - x (phpVar n i j)).prod).sum := by
      dsimp only [mOnto, ontoHoleCNF]; rw [List.map_map, zipWith_map_map, ← list_map_neg_sum]
      congr 1; exact List.map_congr_left fun j _ => by
        simp [evalHom_clauseToCircuit, ontoHoleClause, Function.comp_def]
    have hInj : (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mInj
        ((((List.finRange (n + 1)).flatMap fun i₁ =>
          ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
            (List.finRange n).map fun j => phpInjectivityClause n i₁ i₂ j)).map (clauseToCircuit R))).sum =
        ((List.finRange n).map fun j => ((List.finRange (n + 1)).map fun i₁ =>
          ((List.finRange i₁.val).map fun t => 1 - x (phpVar n ⟨t.val, lt_trans t.isLt i₁.isLt⟩ j)).prod *
          (((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).map fun i₂ =>
            x (phpVar n i₁ j) * x (phpVar n i₂ j)).sum).sum).sum := by
      dsimp only [mInj]
      simp only [List.map_flatMap]
      rw [zipWith_flatMap _ _ _ (fun _ => flatMap_length_eq_of _ _ (fun _ => by simp) _), sum_flatMap]
      have hmid : ((List.finRange (n + 1)).map fun i₁ =>
          (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x)
            (((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun _ =>
              (List.finRange n).map fun j => clauseToCircuit R
                ((List.finRange i₁.val).map fun t => (⟨phpVar n ⟨t.val, by omega⟩ j, true⟩ : Lit N)))
            (((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
              ((List.finRange n).map fun j => phpInjectivityClause n i₁ i₂ j).map
                (clauseToCircuit R))).sum).sum =
          ((List.finRange (n + 1)).flatMap fun i₁ => (List.finRange n).map fun j =>
            ((List.finRange i₁.val).map fun t => 1 - x (phpVar n ⟨t.val, lt_trans t.isLt i₁.isLt⟩ j)).prod *
            (((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).map fun i₂ =>
              x (phpVar n i₁ j) * x (phpVar n i₂ j)).sum).sum := by
        rw [sum_flatMap]; congr 1; apply List.map_congr_left; intro i₁ _
        rw [zipWith_flatMap _ _ _ (fun _ => by simp), sum_flatMap]
        have hstep : ∀ i₂, (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x)
            ((List.finRange n).map fun j => clauseToCircuit R ((List.finRange i₁.val).map fun t =>
              (⟨phpVar n ⟨t.val, by omega⟩ j, true⟩ : Lit N))) (((List.finRange n).map fun j =>
              phpInjectivityClause n i₁ i₂ j).map (clauseToCircuit R))).sum = ((List.finRange n).map fun j =>
              ((List.finRange i₁.val).map fun t => 1 - x (phpVar n ⟨t.val, lt_trans t.isLt i₁.isLt⟩ j)).prod *
              (x (phpVar n i₁ j) * x (phpVar n i₂ j))).sum := fun i₂ => by
          rw [List.map_map, zipWith_map_map]; congr 1
          exact List.map_congr_left fun j _ => by
            simp [evalHom_clauseToCircuit, phpInjectivityClause, Function.comp_def]
        rw [List.map_congr_left fun i₂ _ => hstep i₂, ← sum_flatMap, sum_flatMap_swap]
        congr 1; apply List.map_congr_left; intro j _; rw [← list_mul_sum_comm]
      rw [hmid, sum_flatMap_swap]
    have hPigeon : ((List.finRange (n + 1)).map fun i =>
        ((List.finRange n).map fun j => 1 - x (phpVar n i j)).prod).sum +
        (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mFunc
          ((pigeonFuncCNF n).map (clauseToCircuit R))).sum =
        ((List.finRange (n + 1)).map fun i => 1 - ((List.finRange n).map fun j => x (phpVar n i j)).sum).sum := by
      rw [hFunc, ← sub_eq_add_neg, ← list_map_sub_sum]
      congr 1; exact List.map_congr_left fun i _ => bij_line_balance n fun j => x (phpVar n i j)
    have hHole : (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mOnto
        ((ontoHoleCNF n).map (clauseToCircuit R))).sum +
        (List.zipWith (fun M C => M.evalHom ι x * C.evalHom ι x) mInj
          ((((List.finRange (n + 1)).flatMap fun i₁ =>
            ((List.finRange (n + 1)).filter fun i₂ => decide (i₁.val < i₂.val)).flatMap fun i₂ =>
              (List.finRange n).map fun j => phpInjectivityClause n i₁ i₂ j)).map (clauseToCircuit R))).sum =
        -((List.finRange n).map fun j => 1 - ((List.finRange (n + 1)).map fun i => x (phpVar n i j)).sum).sum := by
      rw [hOnto, hInj, neg_add_eq_sub, ← neg_sub, ← list_map_sub_sum]
      congr 2; exact List.map_congr_left fun j _ => bij_line_balance (n + 1) fun i => x (phpVar n i j)
    have hSwap : ((List.finRange (n + 1)).map fun i => ((List.finRange n).map fun j => x (phpVar n i j)).sum).sum =
        ((List.finRange n).map fun j => ((List.finRange (n + 1)).map fun i => x (phpVar n i j)).sum).sum := by
      have h1 := sum_flatMap_swap (List.finRange (n + 1)) (List.finRange n) fun i j => x (phpVar n i j)
      rwa [sum_flatMap] at h1
    rw [hsplit, show ∀ a b c d : S, a + b + c + d = (a + d) + (c + b) by intros; ring, hTot, hPigeon, hHole]
    rw [list_map_sub_sum, list_map_sub_sum, list_map_const_one_sum, list_map_const_one_sum,
      List.length_finRange, List.length_finRange, hSwap, Nat.cast_add, Nat.cast_one]; ring
  · unfold LinearIPSProof.size sumSubNumGates; simp only [mults, List.map_append, List.sum_append]
    have hTot : (mTot.map AlgCircuit.numGates).sum ≤ n + 1 :=
      le_trans (sum_numGates_le mTot 1 fun _ hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl) (by simp [mTot])
    have hOnto : (mOnto.map AlgCircuit.numGates).sum ≤ n :=
      le_trans (sum_numGates_le mOnto 1 fun _ hc => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hc; rfl) (by simp [mOnto])
    have hmInj_l : mInj.length ≤ (n + 1) * ((n + 1) * n) := by
      refine le_trans (length_flatMap_le _ ((n + 1) * n) (List.finRange (n + 1)) fun _ _ => ?_) (by simp)
      refine le_trans (length_flatMap_le _ n _ fun _ _ => by simp) ?_
      exact Nat.mul_le_mul_right n ((List.length_filter_le _ _).trans (by simp))
    have hInj : (mInj.map AlgCircuit.numGates).sum ≤ (n + 1) * ((n + 1) * n) * (4 * n + 7) := by
      refine le_trans (sum_numGates_le mInj (4 * n + 7) fun c hc => ?_) (Nat.mul_le_mul_right _ hmInj_l)
      obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hc; obtain ⟨_, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
      have hb := (clauseToCircuit_bounds R ((List.finRange i₁.val).map fun t =>
        (⟨phpVar n ⟨t.val, by omega⟩ j, true⟩ : Lit N))).1
      have hi : i₁.val ≤ n := Nat.le_of_lt_succ i₁.isLt
      simp only [List.length_map, List.length_finRange] at hb; omega
    have hmFunc_l : mFunc.length ≤ (n + 1) * (n * n) := by
      refine le_trans (length_flatMap_le _ (n * n) (List.finRange (n + 1)) fun _ _ => ?_) (by simp)
      refine le_trans (length_flatMap_le _ n (List.finRange n) fun _ _ => ?_) (by simp)
      simp only [List.length_map]
      exact (List.length_filter_le _ _).trans (by simp)
    have hFunc : (mFunc.map AlgCircuit.numGates).sum ≤ (n + 1) * (n * n) * (4 * n + 5) := by
      refine le_trans (sum_numGates_le mFunc (4 * n + 5) fun c hc => ?_) (Nat.mul_le_mul_right _ hmFunc_l)
      obtain ⟨i, _, h1⟩ := List.mem_flatMap.mp hc; obtain ⟨j₁, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2
      have h1 := numGates_negAlgCircuit_le (clauseToCircuit R
        ((List.finRange j₁.val).map fun t => (⟨phpVar n i ⟨t.val, by omega⟩, true⟩ : Lit N)))
      have h2 := (clauseToCircuit_bounds R ((List.finRange j₁.val).map fun t =>
        (⟨phpVar n i ⟨t.val, by omega⟩, true⟩ : Lit N))).1
      have hj : j₁.val ≤ n := Nat.le_of_lt j₁.isLt
      simp only [List.length_map, List.length_finRange] at h2; omega
    have hBool : ((List.finRange N).map fun _ => (AlgCircuit.const N (0 : R)).numGates).sum = N := by
      have h : ∀ xs : List (Fin N), (xs.map fun _ => (AlgCircuit.const N (0 : R)).numGates).sum = xs.length := by
        intro xs
        induction xs with
        | nil => simp
        | cons _ _ ih => simp [AlgCircuit.const, AlgCircuit.numGates]; omega
      simpa using h (List.finRange N)
    have hBoolN : ((List.finRange ((n + 1) * n)).map fun _ : Fin ((n + 1) * n) =>
        (AlgCircuit.const N (0 : R)).numGates).sum = N := by dsimp only [N] at hBool ⊢; exact hBool
    rw [hBoolN]
    have hAx : (cnfToPolySystem R (bijectivePHPCNF n)).length = mults.length := hmLen.symm
    have hmL : mults.length ≤ 2 * (n + 2) ^ 3 := by
      simp only [mults, List.length_append, mTot, mOnto, List.length_map, List.length_finRange]
      have : (n + 1) + (n + 1) * ((n + 1) * n) + n + (n + 1) * (n * n) ≤ 2 * (n + 2) ^ 3 := by nlinarith
      omega
    have hB1 : (n + 1) * ((n + 1) * n) * (4 * n + 7) ≤ 7 * (n + 2) ^ 4 := by nlinarith
    have hB2 : (n + 1) * (n * n) * (4 * n + 5) ≤ 4 * (n + 2) ^ 4 := by
      have h3 : (n + 1) * (n * n) ≤ (n + 2) ^ 3 := by nlinarith
      have h4 : 4 * n + 5 ≤ 4 * (n + 2) := by omega
      exact le_trans (Nat.mul_le_mul h3 h4) (by ring_nf; exact le_refl _)
    have hP : N ≤ (n + 2) ^ 4 ∧ (n + 2) ^ 3 ≤ (n + 2) ^ 4 ∧ 1 ≤ (n + 2) ^ 4 ∧
        n + 1 ≤ (n + 2) ^ 4 ∧ n ≤ (n + 2) ^ 4 := by
      dsimp only [N]; refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith
    omega

end PNP.OntoAndBijectivePHPCore
