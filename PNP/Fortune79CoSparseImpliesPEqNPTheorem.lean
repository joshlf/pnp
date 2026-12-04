/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Fortune79TreePruningCollapseCore

/-!
# Fortune (1979) Main Collapse Theorems, Tally Corollary, Self-Reducible Generalization, and Sharpness Witnesses

Building on `PNP.Fortune79SparseCoNPGraphCore` and `PNP.Fortune79TreePruningCollapseCore`,
this module proves the flagship theorems of Steven Fortune, *"A Note on Sparse Complete Sets"*,
*SIAM Journal on Computing* **8**(3):431–433 (1979), `doi:10.1137/0208034`, together with
concrete non-vacuity and sharpness witnesses:

1. **Concrete Polynomial-Time `SAT` Decider & Collapse in `Fortune79ComplexityWorld`:**
   - `fortune79_unsat_sparse_implies_poly_sat_solver` and
     `fortune79_sat_cosparse_implies_poly_sat_solver`: construct explicit polynomial-step
     `SAT` deciders with explicit `O(n · p(q(n)))` evaluation-call bounds and polynomial
     total comparison work.
   - `Fortune79ComplexityWorld`: axiomatizes `P`, `NP`, `coNP`, Cook–Levin completeness of
     `satWordCNF`, and lifting of polynomial-step CNF deciders into `InP satWordCNF` (shown
     consistent via `collapsedWorld`), proving:
     * `fortune79_sparse_conp_hard_implies_p_eq_np`,
     * `fortune79_cosparse_np_hard_implies_p_eq_np`,
     * contrapositive sparse-completeness barriers `fortune79_no_sparse_conp_hard_of_p_ne_np`
       and `fortune79_no_cosparse_np_hard_of_p_ne_np`.
2. **Fortune–Berman Tally Corollary (`fortune79_tally_np_or_conp_hard_implies_p_eq_np`):**
   Instantiates Fortune's theorem on tally sets `T ⊆ 1*` (which are `(n + 1)`-sparse) and
   co-tally sets `Tᶜ`, giving explicit `O(n · q(n))` `SAT` decision and `P = NP = coNP`.
3. **General Disjunctive Downward Self-Reducible Languages (`fortune79_self_reducible_collapse`):**
   Generalizes Fortune's frontier-deduplication algorithm to arbitrary `k`-branching disjunctive
   downward self-reducible languages (`DisjunctiveSelfReducible`), instantiated concretely on
   both `SAT` (`satDSR`, `k = 2`) and Graph 3-Coloring (`threeColoringDSR`, `k = 3`).
4. **Concrete Non-Vacuity & Sharpness Witnesses:**
   - Verified 3-variable `SAT` and `UNSAT` CNF witnesses (`witnessSat3`, `witnessUnsat3`) under
     a concrete `2`-sparse reduction demonstrating both duplicate-label pruning and overflow
     short-circuiting.
   - `sparsity_essential_exponential_frontier`: proves that dropping sparsity allows an
     injective reduction `UNSAT ≤_m^p UNSAT` whose deduplicated frontier has exact exponential
     size `2 ^ n` on an `n + 1`-variable unsatisfiable CNF family `expUnsatCNF n`.
   - `sat_sparse_overflow_ambiguous_vs_fortune`: proves why Fortune's one-sided `"overflow ⇒ SAT"`
     criterion fails for `SAT ≤_m^p S` (sparse `NP`-hardness, later resolved by Mahaney 1982),
     by exhibiting a `1`-sparse set `S` and reduction `SAT ≤_m^p S` that overflows simultaneously
     on a satisfiable formula and an unsatisfiable formula.
-/

set_option autoImplicit false

namespace PNP.Fortune79

/-! ## Section 1: Concrete Polynomial-Time `SAT` Solver from `UNSAT ≤_m^p S` -/

/-- Explicit polynomial evaluation-call bound dominating
`2 * φ.numVars * (p(q(cnfSize φ)) + 1) + 1` as a function of `n = cnfSize φ`. -/
def fortuneStepPoly (p q : PolyBound) : PolyBound :=
  let pq := p.comp q
  ⟨2 * (pq.coeff + 1) + 1, pq.deg + 1⟩

/-- `fortuneStepPoly p q` dominates `2 * φ.numVars * (p.eval (q.eval (cnfSize φ)) + 1) + 1`. -/
theorem fortuneStepPoly_dominates (p q : PolyBound) (φ : CNFFormula) :
    2 * φ.numVars * (p.eval (q.eval (cnfSize φ)) + 1) + 1 ≤
      (fortuneStepPoly p q).eval (cnfSize φ) := by
  let n := cnfSize φ
  let pq := p.comp q
  have hnv : φ.numVars ≤ n := Nat.le_of_lt (numVars_lt_cnfSize φ)
  have hcomp : p.eval (q.eval n) ≤ pq.eval n := PolyBound.eval_comp_ge p q n
  have hpow1 : 1 ≤ (n + 1) ^ pq.deg := Nat.one_le_pow pq.deg (n + 1) (Nat.succ_pos n)
  have hpq1 : pq.eval n + 1 ≤ (pq.coeff + 1) * (n + 1) ^ pq.deg := by
    unfold PolyBound.eval
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left hpow1 _
  have hnv1 : φ.numVars ≤ n + 1 := Nat.le_succ_of_le hnv
  have hmul : 2 * φ.numVars * (p.eval (q.eval n) + 1) ≤
      2 * (pq.coeff + 1) * (n + 1) ^ (pq.deg + 1) := by
    calc
      2 * φ.numVars * (p.eval (q.eval n) + 1)
          ≤ 2 * (n + 1) * ((pq.coeff + 1) * (n + 1) ^ pq.deg) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 hnv1)
              (Nat.le_trans (Nat.add_le_add_right hcomp 1) hpq1)
      _ = 2 * (pq.coeff + 1) * ((n + 1) ^ pq.deg * (n + 1)) := by ac_rfl
      _ = 2 * (pq.coeff + 1) * (n + 1) ^ (pq.deg + 1) := by rw [Nat.pow_succ]
  have hpow2 : 1 ≤ (n + 1) ^ (pq.deg + 1) := Nat.one_le_pow _ (n + 1) (Nat.succ_pos n)
  unfold fortuneStepPoly PolyBound.eval
  dsimp only
  rw [Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add hmul hpow2

/-- Explicit polynomial-time `SAT` decider synthesized from a polynomial sparsity bound `p`
and a reduction `R : UnsatManyOneRed S`. -/
def fortuneSatPolyDecider {S : Word → Bool} (p : PolyBound) (R : UnsatManyOneRed S)
    (φ : CNFFormula) : Bool :=
  fortuneDecideSAT R.reduce (p.eval (R.lenBound.eval (cnfSize φ))) φ

/-- Step count of `fortuneSatPolyDecider p R φ`. -/
def fortuneSatPolyDeciderSteps {S : Word → Bool} (p : PolyBound) (R : UnsatManyOneRed S)
    (φ : CNFFormula) : Nat :=
  fortuneDecideSATSteps R.reduce (p.eval (R.lenBound.eval (cnfSize φ))) φ

/-- **Concrete Fortune (1979) `SAT` Solver Theorem (`UNSAT ≤_m^p S`, `S` sparse):**
Yields an explicit computable `SAT` decider with exact soundness/completeness on all
well-formed CNF formulas and explicit polynomial step bound `fortuneStepPoly p R.lenBound`. -/
theorem fortune79_unsat_sparse_implies_poly_sat_solver
    {S : Word → Bool} {p : PolyBound}
    (hS : IsSparse S p.eval) (R : UnsatManyOneRed S) :
    (∀ φ : CNFFormula, WellFormedCNF φ →
      (fortuneSatPolyDecider p R φ = true ↔ IsSat φ)) ∧
    (∀ φ : CNFFormula,
      fortuneSatPolyDeciderSteps p R φ ≤
        2 * φ.numVars * (p.eval (R.lenBound.eval (cnfSize φ)) + 1) + 1) ∧
    (∀ φ : CNFFormula,
      fortuneSatPolyDeciderSteps p R φ ≤ (fortuneStepPoly p R.lenBound).eval (cnfSize φ)) := by
  refine ⟨fun φ hWF => ?_, fun φ => ?_, fun φ => ?_⟩
  · exact fortune79_sat_decider_correct hS R.correct hWF
      (fun ψ hsz => Nat.le_trans (R.len_le ψ) (R.lenBound.eval_mono hsz))
      (Nat.le_refl _)
  · exact fortune79_sat_decider_poly_steps R.reduce _ φ
  · exact Nat.le_trans (fortune79_sat_decider_poly_steps R.reduce _ φ)
      (fortuneStepPoly_dominates p R.lenBound φ)

/-- **Dual Co-Sparse `SAT` Solver Theorem (`SAT ≤_m^p C`, `C` co-sparse):**
Converts `SAT ≤_m^p C` into `UNSAT ≤_m^p Cᶜ` and applies Fortune's tree-pruning solver. -/
theorem fortune79_sat_cosparse_implies_poly_sat_solver
    {C : Word → Bool} {p : PolyBound}
    (hC : IsCoSparse C p.eval) (R : SatManyOneRed C) :
    let R' := R.toUnsatCompl
    (∀ φ : CNFFormula, WellFormedCNF φ →
      (fortuneSatPolyDecider p R' φ = true ↔ IsSat φ)) ∧
    (∀ φ : CNFFormula,
      fortuneSatPolyDeciderSteps p R' φ ≤ (fortuneStepPoly p R.lenBound).eval (cnfSize φ)) := by
  have h := fortune79_unsat_sparse_implies_poly_sat_solver hC R.toUnsatCompl
  exact ⟨h.1, h.2.2⟩

/-- Word-level polynomial-time `SAT` decider on `satWordCNF` derived from
`R : PolyManyOneRed unsatWordCNF S` and sparsity bound `p`. -/
def fortuneSatWordDecider {S : Word → Bool} (p : PolyBound)
    (R : PolyManyOneRed unsatWordCNF S) (w : Word) : Bool :=
  match decCNF w with
  | some φ =>
      if isWellFormedCNF φ then
        fortuneSatPolyDecider p (UnsatManyOneRed.ofWordRed R) φ
      else
        false
  | none => false

/-- `fortuneSatWordDecider p R` decides `satWordCNF` identically on all binary words `w`. -/
theorem fortuneSatWordDecider_eq_satWordCNF
    {S : Word → Bool} {p : PolyBound}
    (hS : IsSparse S p.eval) (R : PolyManyOneRed unsatWordCNF S) (w : Word) :
    fortuneSatWordDecider p R w = satWordCNF w := by
  unfold fortuneSatWordDecider satWordCNF
  cases hdec : decCNF w with
  | none => rfl
  | some φ =>
      dsimp only
      cases hwf : isWellFormedCNF φ with
      | false => rfl
      | true =>
          simp only [↓reduceIte, Bool.true_and]
          have hWF : WellFormedCNF φ := (isWellFormedCNF_iff φ).mp hwf
          have h1 := (fortune79_unsat_sparse_implies_poly_sat_solver hS
            (UnsatManyOneRed.ofWordRed R)).1 φ hWF
          have h2 := isSatDec_iff hWF
          cases hf : fortuneSatPolyDecider p (UnsatManyOneRed.ofWordRed R) φ <;>
          cases hs : isSatDec φ
          · rfl
          · exfalso
            have := h1.mpr (h2.mp hs)
            rw [hf] at this; cases this
          · exfalso
            have := h2.mpr (h1.mp hf)
            rw [hs] at this; cases this
          · rfl

/-! ## Section 2: `Fortune79ComplexityWorld` and Flagship `P = NP = coNP` Collapse -/

/-- A polynomial-time CNF `SAT` solver certificate packaging a computable decider,
its step-count function, soundness/completeness on all well-formed CNF formulas, and a
uniform polynomial step bound. -/
structure PolyCNFDeciderCert where
  -- Computable CNF satisfiability decider.
  decide : CNFFormula → Bool
  -- Exact evaluation-step count on each CNF formula.
  steps : CNFFormula → Nat
  -- Polynomial bound on `steps φ` in terms of `cnfSize φ`.
  stepBound : PolyBound
  -- Soundness and completeness on all well-formed CNF formulas.
  correct : ∀ φ : CNFFormula, WellFormedCNF φ → (decide φ = true ↔ IsSat φ)
  -- Uniform polynomial step bound witness.
  steps_le : ∀ φ : CNFFormula, steps φ ≤ stepBound.eval (cnfSize φ)

/-- Propositional existence of a polynomial-time many-one reduction `L₁ ≤_m^p L₂`. -/
def PolyManyOneReduces (L₁ L₂ : Word → Bool) : Prop :=
  Nonempty (PolyManyOneRed L₁ L₂)

/-- Complexity-theoretic world for lifting Fortune (1979)'s concrete polynomial-step `SAT`
solver to `P = NP = coNP`. -/
structure Fortune79ComplexityWorld where
  -- Deterministic polynomial-time languages `P`.
  InP : (Word → Bool) → Prop
  -- Nondeterministic polynomial-time languages `NP`.
  InNP : (Word → Bool) → Prop
  -- Co-nondeterministic polynomial-time languages `coNP`.
  InCoNP : (Word → Bool) → Prop
  -- Characterization `L ∈ coNP ↔ Lᶜ ∈ NP`.
  inCoNP_iff : ∀ L : Word → Bool, InCoNP L ↔ InNP (langCompl L)
  -- Inclusion `P ⊆ NP`.
  P_subset_NP : ∀ L : Word → Bool, InP L → InNP L
  -- Closure of `P` under complementation.
  P_closed_compl : ∀ L : Word → Bool, InP L → InP (langCompl L)
  -- Downward closure of `P` under polynomial-time many-one reductions `≤_m^p`.
  P_closed_polyRed : ∀ {L₁ L₂ : Word → Bool}, PolyManyOneReduces L₁ L₂ → InP L₂ → InP L₁
  -- Canonical CNF satisfiability `satWordCNF` belongs to `NP`.
  satWord_inNP : InNP satWordCNF
  -- Cook–Levin `NP`-completeness of `satWordCNF` under `≤_m^p`.
  satWord_np_complete : ∀ L : Word → Bool, InNP L → PolyManyOneReduces L satWordCNF
  -- Realizability axiom: any explicit polynomial-step CNF `SAT` solver places `satWordCNF ∈ P`.
  satWord_inP_of_cert : PolyCNFDeciderCert → InP satWordCNF

/-- Constant-output witness reduction mapping any language `L` into `satWordCNF` (used
solely to verify non-vacuous consistency of `Fortune79ComplexityWorld`). -/
private def constSatRed (L : Word → Bool) : PolyManyOneRed L satWordCNF where
  map := fun w => if L w then encCNF ⟨0, []⟩ else encCNF ⟨0, [[]]⟩
  lenBound := PolyBound.const (max (encCNF ⟨0, []⟩).length (encCNF ⟨0, [[]]⟩).length)
  timeBound := PolyBound.const 1
  map_len_le := fun w => by
    rw [PolyBound.eval_const]
    cases L w
    · exact Nat.le_max_right _ _
    · exact Nat.le_max_left _ _
  correct := fun w => by
    cases hL : L w with
    | true =>
        simp only [↓reduceIte]
        have hsat : satWordCNF (encCNF ⟨0, []⟩) = true := by decide
        exact hsat.symm
    | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hunsat : satWordCNF (encCNF ⟨0, [[]]⟩) = false := by decide
        exact hunsat.symm

/-- Non-vacuity witness: `Fortune79ComplexityWorld` is inhabited (consistent) via the
collapsed world where `P = NP = coNP`. -/
def collapsedWorld : Fortune79ComplexityWorld where
  InP := fun _ => True
  InNP := fun _ => True
  InCoNP := fun _ => True
  inCoNP_iff := fun _ => Iff.rfl
  P_subset_NP := fun _ _ => trivial
  P_closed_compl := fun _ _ => trivial
  P_closed_polyRed := fun _ _ => trivial
  satWord_inNP := trivial
  satWord_np_complete := fun L _ => ⟨constSatRed L⟩
  satWord_inP_of_cert := fun _ => trivial

/-- A language `C` is `NP`-hard in world `W` under `≤_m^p`. -/
def Fortune79ComplexityWorld.NPHard (W : Fortune79ComplexityWorld) (C : Word → Bool) : Prop :=
  ∀ L : Word → Bool, W.InNP L → PolyManyOneReduces L C

/-- A language `S` is `coNP`-hard in world `W` under `≤_m^p`. -/
def Fortune79ComplexityWorld.CoNPHard (W : Fortune79ComplexityWorld) (S : Word → Bool) : Prop :=
  ∀ L : Word → Bool, W.InCoNP L → PolyManyOneReduces L S

/-- `unsatWordCNF` belongs to `coNP` in every `Fortune79ComplexityWorld`. -/
theorem Fortune79ComplexityWorld.unsatWord_inCoNP (W : Fortune79ComplexityWorld) :
    W.InCoNP unsatWordCNF := by
  rw [W.inCoNP_iff]
  change W.InNP (langCompl (langCompl satWordCNF))
  rw [langCompl_involutive]
  exact W.satWord_inNP

/-- Duality of hardness: `C` is `NP`-hard iff `Cᶜ` is `coNP`-hard. -/
theorem Fortune79ComplexityWorld.npHard_iff_coNPHard_compl (W : Fortune79ComplexityWorld)
    (C : Word → Bool) :
    W.NPHard C ↔ W.CoNPHard (langCompl C) := by
  constructor
  · intro hC L hL
    have hLc : W.InNP (langCompl L) := (W.inCoNP_iff L).mp hL
    rcases hC (langCompl L) hLc with ⟨R⟩
    have Rc : PolyManyOneRed (langCompl (langCompl L)) (langCompl C) := R.compl
    rw [langCompl_involutive] at Rc
    exact ⟨Rc⟩
  · intro hCc L hL
    have hLc : W.InCoNP (langCompl L) := by
      rw [W.inCoNP_iff, langCompl_involutive]
      exact hL
    rcases hCc (langCompl L) hLc with ⟨R⟩
    have Rc : PolyManyOneRed (langCompl (langCompl L)) (langCompl (langCompl C)) := R.compl
    rw [langCompl_involutive, langCompl_involutive] at Rc
    exact ⟨Rc⟩

/-- In any `Fortune79ComplexityWorld`, `satWordCNF ∈ P` implies `P = NP = coNP`. -/
theorem Fortune79ComplexityWorld.sat_inP_implies_p_eq_np_eq_conp (W : Fortune79ComplexityWorld)
    (hsat : W.InP satWordCNF) :
    (∀ L : Word → Bool, W.InP L ↔ W.InNP L) ∧
    (∀ L : Word → Bool, W.InP L ↔ W.InCoNP L) := by
  have hPNP : ∀ L : Word → Bool, W.InP L ↔ W.InNP L := fun L =>
    ⟨W.P_subset_NP L, fun hL => W.P_closed_polyRed (W.satWord_np_complete L hL) hsat⟩
  refine ⟨hPNP, fun L => ?_⟩
  rw [W.inCoNP_iff, ← hPNP (langCompl L)]
  constructor
  · exact W.P_closed_compl L
  · intro h
    have h2 := W.P_closed_compl (langCompl L) h
    rwa [langCompl_involutive] at h2

/-- **Fortune (1979) Main Theorem (Sparse `coNP`-Hard Version):**
If ANY polynomially sparse language `S` is `coNP`-hard under `≤_m^p`, then `satWordCNF ∈ P`
and `P = NP = coNP`. -/
theorem fortune79_sparse_conp_hard_implies_p_eq_np
    (W : Fortune79ComplexityWorld) {S : Word → Bool}
    (hS : IsPolySparse S) (hhard : W.CoNPHard S) :
    W.InP satWordCNF ∧
    (∀ L : Word → Bool, W.InP L ↔ W.InNP L) ∧
    (∀ L : Word → Bool, W.InP L ↔ W.InCoNP L) := by
  rcases hS with ⟨p, hSp⟩
  rcases hhard unsatWordCNF W.unsatWord_inCoNP with ⟨hRedWord⟩
  let R : UnsatManyOneRed S := UnsatManyOneRed.ofWordRed hRedWord
  have hSolver := fortune79_unsat_sparse_implies_poly_sat_solver hSp R
  let cert : PolyCNFDeciderCert :=
    { decide := fortuneSatPolyDecider p R
      steps := fortuneSatPolyDeciderSteps p R
      stepBound := fortuneStepPoly p R.lenBound
      correct := hSolver.1
      steps_le := hSolver.2.2 }
  have hSatP : W.InP satWordCNF := W.satWord_inP_of_cert cert
  exact ⟨hSatP, W.sat_inP_implies_p_eq_np_eq_conp hSatP⟩

/-- **Fortune (1979) Main Theorem (Co-Sparse `NP`-Hard Version):**
If ANY polynomially co-sparse language `C` is `NP`-hard under `≤_m^p`, then `satWordCNF ∈ P`
and `P = NP = coNP`. -/
theorem fortune79_cosparse_np_hard_implies_p_eq_np
    (W : Fortune79ComplexityWorld) {C : Word → Bool}
    (hC : IsPolyCoSparse C) (hhard : W.NPHard C) :
    W.InP satWordCNF ∧
    (∀ L : Word → Bool, W.InP L ↔ W.InNP L) ∧
    (∀ L : Word → Bool, W.InP L ↔ W.InCoNP L) := by
  exact fortune79_sparse_conp_hard_implies_p_eq_np W hC
    ((W.npHard_iff_coNPHard_compl C).mp hhard)

/-- **Contrapositive Sparse Completeness Barrier (`coNP`-Hard):**
If `P ≠ NP` (specifically `satWordCNF ∉ P`), then NO polynomially sparse language can be
`coNP`-hard under `≤_m^p`. -/
theorem fortune79_no_sparse_conp_hard_of_p_ne_np
    (W : Fortune79ComplexityWorld) (hsep : ¬W.InP satWordCNF)
    {S : Word → Bool} (hS : IsPolySparse S) : ¬W.CoNPHard S :=
  fun hhard => hsep (fortune79_sparse_conp_hard_implies_p_eq_np W hS hhard).1

/-- **Contrapositive Co-Sparse Completeness Barrier (`NP`-Hard):**
If `P ≠ NP` (`satWordCNF ∉ P`), then NO polynomially co-sparse language can be `NP`-hard
under `≤_m^p`. -/
theorem fortune79_no_cosparse_np_hard_of_p_ne_np
    (W : Fortune79ComplexityWorld) (hsep : ¬W.InP satWordCNF)
    {C : Word → Bool} (hC : IsPolyCoSparse C) : ¬W.NPHard C :=
  fun hhard => hsep (fortune79_cosparse_np_hard_implies_p_eq_np W hC hhard).1

/-! ## Section 3: Fortune–Berman Tally Corollary -/

/-- **Concrete Tally `SAT` Solver (`O(n · q(n))`):**
If `UNSAT ≤_m^p T` for any tally language `T ⊆ 1*`, then Fortune's tree-pruning algorithm
decides `SAT` with linear sparsity threshold `q(|φ|) + 1` in at most
`2 * φ.numVars * (q(|φ|) + 2) + 1` evaluation calls. -/
theorem fortune79_tally_concrete_sat_solver
    {T : Word → Bool} (hT : IsTally T) (R : UnsatManyOneRed T) :
    (∀ φ : CNFFormula, WellFormedCNF φ →
      (fortuneDecideSAT R.reduce (R.lenBound.eval (cnfSize φ) + 1) φ = true ↔ IsSat φ)) ∧
    (∀ φ : CNFFormula,
      fortuneDecideSATSteps R.reduce (R.lenBound.eval (cnfSize φ) + 1) φ ≤
        2 * φ.numVars * (R.lenBound.eval (cnfSize φ) + 2) + 1) := by
  have hSp : IsSparse T (fun n => n + 1) := isTally_isSparse hT
  refine ⟨fun φ hWF => ?_, fun φ => ?_⟩
  · exact fortune79_sat_decider_correct hSp R.correct hWF
      (fun ψ hsz => Nat.le_trans (R.len_le ψ) (R.lenBound.eval_mono hsz))
      (Nat.le_refl _)
  · exact fortune79_sat_decider_poly_steps R.reduce (R.lenBound.eval (cnfSize φ) + 1) φ

/-- **Fortune–Berman Tally Corollary:**
If ANY tally language `T ⊆ 1*` is `coNP`-hard under `≤_m^p`, OR if its complement `Tᶜ`
(a co-tally language) is `NP`-hard under `≤_m^p`, then `satWordCNF ∈ P` and `P = NP = coNP`. -/
theorem fortune79_tally_np_or_conp_hard_implies_p_eq_np
    (W : Fortune79ComplexityWorld) {T : Word → Bool} (hT : IsTally T)
    (hhard : W.CoNPHard T ∨ W.NPHard (langCompl T)) :
    W.InP satWordCNF ∧
    (∀ L : Word → Bool, W.InP L ↔ W.InNP L) ∧
    (∀ L : Word → Bool, W.InP L ↔ W.InCoNP L) := by
  have hSp : IsPolySparse T := isTally_isPolySparse hT
  rcases hhard with hco | hnp
  · exact fortune79_sparse_conp_hard_implies_p_eq_np W hSp hco
  · have hco : W.CoNPHard T := by
      have h := (W.npHard_iff_coNPHard_compl (langCompl T)).mp hnp
      rwa [langCompl_involutive] at h
    exact fortune79_sparse_conp_hard_implies_p_eq_np W hSp hco

/-! ## Section 4: Extension to General Disjunctive Downward Self-Reducible Languages -/

/-- Abstract interface for a `k`-branching disjunctive downward self-reducible language
(encompassing `SAT`, `3-Coloring`, `Clique`, `HamiltonianPath`, etc.). -/
structure DisjunctiveSelfReducible (α : Type) where
  -- Well-formedness predicate on problem instances.
  wf : α → Prop
  -- Instance encoding size (non-increasing along downward self-reduction).
  size : α → Nat
  -- Self-reduction tree depth (decreases by 1 at each branching step).
  depth : α → Nat
  -- Uniform upper bound `k` on branching factor per node.
  branchFactor : Nat
  -- Target language predicate `x ∈ L`.
  mem : α → Prop
  -- Computable decision oracle for `mem` (used only in correctness proofs, never by the solver).
  decMem : α → Bool
  -- Equivalence between `decMem` and `mem` on well-formed instances.
  decMem_iff : ∀ x : α, wf x → (decMem x = true ↔ mem x)
  -- Direct base-case evaluator when `depth x = 0`.
  baseEval : α → Bool
  -- Downward self-reduction children for an interior instance (`depth x > 0`).
  children : α → List α
  -- Every node expands into at most `branchFactor` children.
  children_length_le : ∀ x : α, (children x).length ≤ branchFactor
  -- Children of positive-depth instances inherit well-formedness.
  children_wf : ∀ x : α, wf x → depth x > 0 → ∀ y ∈ children x, wf y
  -- Each child strictly decrements `depth` by `1`.
  children_depth : ∀ {x : α} {d : Nat}, depth x = d + 1 → ∀ y ∈ children x, depth y = d
  -- Children never exceed parent `size`.
  children_size_le : ∀ x : α, ∀ y ∈ children x, size y ≤ size x
  -- Exactness of `baseEval` at depth `0`.
  base_correct : ∀ x : α, wf x → depth x = 0 → (baseEval x = true ↔ mem x)
  -- Disjunctive self-reducibility: `x ∈ L ↔ ∃ y ∈ children x, y ∈ L`.
  disjunctive_split : ∀ x : α, wf x → depth x > 0 → (mem x ↔ ∃ y ∈ children x, mem y)

/-- Expands a frontier `F` in a `DisjunctiveSelfReducible` system by flat-mapping `D.children`. -/
def expandDSR {α : Type} (D : DisjunctiveSelfReducible α) (F : List α) : List α :=
  F.flatMap D.children

/-- Expanding a frontier in `D` produces at most `D.branchFactor * F.length` children. -/
private theorem expandDSR_length_le {α : Type} (D : DisjunctiveSelfReducible α) :
    ∀ F : List α, (expandDSR D F).length ≤ D.branchFactor * F.length
  | [] => Nat.le_refl 0
  | x :: xs => by
      have ih := expandDSR_length_le D xs
      have hx := D.children_length_le x
      simp only [expandDSR, List.flatMap_cons, List.length_append, List.length_cons]
      have hmul : D.branchFactor * (xs.length + 1) = D.branchFactor + D.branchFactor * xs.length := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
      change (D.children x).length + (expandDSR D xs).length ≤ D.branchFactor * (xs.length + 1)
      omega

/-- Generalized Fortune (1979) breadth-first pruning loop for any `DisjunctiveSelfReducible`
language `D`, returning `(verdict, evalCalls)`. -/
def fortuneLoopDSR {α : Type} (D : DisjunctiveSelfReducible α)
    (f : α → Word) (bound : Nat) : Nat → List α → Bool × Nat
  | 0, F =>
      (F.any D.baseEval, F.length)
  | 1, F =>
      if F.length > bound then
        (true, 0)
      else
        let leaves := expandDSR D F
        (leaves.any D.baseEval, leaves.length)
  | d + 2, F =>
      if F.length > bound then
        (true, 0)
      else
        let ch := expandDSR D F
        let nextF := dedupByLabel f ch
        if nextF.length > bound then
          (true, ch.length)
        else
          let res := fortuneLoopDSR D f bound (d + 1) nextF
          (res.1, ch.length + res.2)

/-- Generalized Fortune (1979) decider for any `DisjunctiveSelfReducible` language `D`. -/
def fortuneDecideDSR {α : Type} (D : DisjunctiveSelfReducible α)
    (f : α → Word) (bound : Nat) (x : α) : Bool :=
  (fortuneLoopDSR D f bound (D.depth x) [x]).1

/-- Evaluation-call count for `fortuneDecideDSR`. -/
def fortuneDecideDSRSteps {α : Type} (D : DisjunctiveSelfReducible α)
    (f : α → Word) (bound : Nat) (x : α) : Nat :=
  (fortuneLoopDSR D f bound (D.depth x) [x]).2

/-- Helper: duplicate-label pruning preserves membership existence in any `D`. -/
private theorem dsr_dedup_preserves_mem {α : Type} (D : DisjunctiveSelfReducible α)
    {S : Word → Bool} {f : α → Word}
    (hred : ∀ y : α, D.wf y → (¬D.mem y ↔ S (f y) = true))
    (F : List α) (hWF : ∀ y ∈ F, D.wf y) :
    (∃ y ∈ dedupByLabel f F, D.mem y) ↔ (∃ y ∈ F, D.mem y) := by
  constructor
  · rintro ⟨y, hmem, hy⟩
    exact ⟨y, mem_of_mem_dedupByLabel f hmem, hy⟩
  · rintro ⟨y, hmem, hy⟩
    obtain ⟨y', hmem', heq⟩ := dedupByLabel_covers_images f hmem
    have hWF' : D.wf y' := hWF y' (mem_of_mem_dedupByLabel f hmem')
    refine ⟨y', hmem', ?_⟩
    rw [← D.decMem_iff y' hWF']
    cases hd : D.decMem y' with
    | true => rfl
    | false =>
        have hnot' : ¬D.mem y' := fun hm => by
          have ht := (D.decMem_iff y' hWF').mpr hm
          rw [hd] at ht; cases ht
        have hSy' : S (f y') = true := (hred y' hWF').mp hnot'
        rw [heq] at hSy'
        exact absurd hy ((hred y (hWF y hmem)).mpr hSy')

/-- Helper: overflow on a `Nodup`-labeled frontier in `D` certifies `∃ y ∈ F, D.mem y`. -/
private theorem dsr_overflow_implies_mem {α : Type} (D : DisjunctiveSelfReducible α)
    {S : Word → Bool} {p : Nat → Nat} {f : α → Word} {m : Nat}
    (hS : IsSparse S p)
    (hred : ∀ y : α, D.wf y → (¬D.mem y ↔ S (f y) = true))
    {F : List α} (hnodup : (F.map f).Nodup)
    (hWF : ∀ y ∈ F, D.wf y) (hlen : ∀ y ∈ F, (f y).length ≤ m)
    (hcard : p m < F.length) :
    ∃ y ∈ F, D.mem y := by
  have hcard' : p m < (F.map f).length := by rw [List.length_map]; exact hcard
  have hlen' : ∀ q ∈ F.map f, q.length ≤ m := by
    intro q hq
    rw [List.mem_map] at hq
    rcases hq with ⟨y, hy, rfl⟩
    exact hlen y hy
  obtain ⟨q, hq_mem, hq_false⟩ := sparse_pigeonhole_exists_false hS hnodup hlen' hcard'
  rw [List.mem_map] at hq_mem
  rcases hq_mem with ⟨y, hy, rfl⟩
  refine ⟨y, hy, ?_⟩
  rw [← D.decMem_iff y (hWF y hy)]
  cases hd : D.decMem y with
  | true => rfl
  | false =>
      have hnot : ¬D.mem y := fun hm => by
        have ht := (D.decMem_iff y (hWF y hy)).mpr hm
        rw [hd] at ht; cases ht
      have ht := (hred y (hWF y hy)).mp hnot
      rw [hq_false] at ht; cases ht

/-- Helper: `expandDSR` preserves membership existence when all nodes have positive depth. -/
private theorem expandDSR_preserves_mem {α : Type} (D : DisjunctiveSelfReducible α)
    {F : List α} (hWF : ∀ y ∈ F, D.wf y) (hpos : ∀ y ∈ F, D.depth y > 0) :
    (∃ z ∈ expandDSR D F, D.mem z) ↔ (∃ y ∈ F, D.mem y) := by
  constructor
  · rintro ⟨z, hz, hmemz⟩
    simp only [expandDSR, List.mem_flatMap] at hz
    rcases hz with ⟨y, hy, hzy⟩
    exact ⟨y, hy, (D.disjunctive_split y (hWF y hy) (hpos y hy)).mpr ⟨z, hzy, hmemz⟩⟩
  · rintro ⟨y, hy, hmemy⟩
    obtain ⟨z, hzy, hmemz⟩ := (D.disjunctive_split y (hWF y hy) (hpos y hy)).mp hmemy
    exact ⟨z, List.mem_flatMap.mpr ⟨y, hy, hzy⟩, hmemz⟩

/-- Inductive correctness invariant for `fortuneLoopDSR`. -/
private theorem fortuneLoopDSR_correct {α : Type} (D : DisjunctiveSelfReducible α)
    {S : Word → Bool} {p : Nat → Nat} {f : α → Word} {m bound : Nat}
    (hS : IsSparse S p)
    (hred : ∀ y : α, D.wf y → (¬D.mem y ↔ S (f y) = true))
    (hpb : p m ≤ bound) :
    ∀ (d : Nat) (F : List α),
      (F.map f).Nodup →
      (∀ y ∈ F, D.wf y) →
      (∀ y ∈ F, D.depth y = d) →
      (∀ y ∈ F, (f y).length ≤ m) →
      (∀ z : α, (∃ y ∈ F, D.size z ≤ D.size y) → (f z).length ≤ m) →
      ((fortuneLoopDSR D f bound d F).1 = true ↔ ∃ y ∈ F, D.mem y)
  | 0, F, _, hWF, hD, _, _ => by
      simp only [fortuneLoopDSR, List.any_eq_true]
      constructor
      · rintro ⟨y, hy, hb⟩
        exact ⟨y, hy, (D.base_correct y (hWF y hy) (hD y hy)).mp hb⟩
      · rintro ⟨y, hy, hm⟩
        exact ⟨y, hy, (D.base_correct y (hWF y hy) (hD y hy)).mpr hm⟩
  | 1, F, hnodup, hWF, hD, hlen, _ => by
      simp only [fortuneLoopDSR]
      split
      · rename_i hgt
        simp only [true_iff]
        exact dsr_overflow_implies_mem D hS hred hnodup hWF hlen (by omega)
      · have hWFch : ∀ z ∈ expandDSR D F, D.wf z := by
          intro z hz
          simp only [expandDSR, List.mem_flatMap] at hz
          rcases hz with ⟨y, hy, hzy⟩
          exact D.children_wf y (hWF y hy) (by rw [hD y hy]; omega) z hzy
        have hDch : ∀ z ∈ expandDSR D F, D.depth z = 0 := by
          intro z hz
          simp only [expandDSR, List.mem_flatMap] at hz
          rcases hz with ⟨y, hy, hzy⟩
          exact D.children_depth (hD y hy) z hzy
        rw [List.any_eq_true]
        have hbase : (∃ z ∈ expandDSR D F, D.baseEval z = true) ↔
            (∃ z ∈ expandDSR D F, D.mem z) := by
          constructor
          · rintro ⟨z, hz, hb⟩; exact ⟨z, hz, (D.base_correct z (hWFch z hz) (hDch z hz)).mp hb⟩
          · rintro ⟨z, hz, hm⟩; exact ⟨z, hz, (D.base_correct z (hWFch z hz) (hDch z hz)).mpr hm⟩
        rw [hbase]
        exact expandDSR_preserves_mem D hWF (fun y hy => by rw [hD y hy]; omega)
  | d + 2, F, hnodup, hWF, hD, hlen, hlenSub => by
      simp only [fortuneLoopDSR]
      split
      · rename_i hgt
        simp only [true_iff]
        exact dsr_overflow_implies_mem D hS hred hnodup hWF hlen (by omega)
      · have hWFch : ∀ z ∈ expandDSR D F, D.wf z := by
          intro z hz
          simp only [expandDSR, List.mem_flatMap] at hz
          rcases hz with ⟨y, hy, hzy⟩
          exact D.children_wf y (hWF y hy) (by rw [hD y hy]; omega) z hzy
        have hDch : ∀ z ∈ expandDSR D F, D.depth z = d + 1 := by
          intro z hz
          simp only [expandDSR, List.mem_flatMap] at hz
          rcases hz with ⟨y, hy, hzy⟩
          exact D.children_depth (hD y hy) z hzy
        have hlench : ∀ z ∈ expandDSR D F, (f z).length ≤ m := by
          intro z hz
          simp only [expandDSR, List.mem_flatMap] at hz
          rcases hz with ⟨y, hy, hzy⟩
          exact hlenSub z ⟨y, hy, D.children_size_le y z hzy⟩
        split
        · rename_i hgtNext
          simp only [true_iff]
          obtain ⟨z, hz_dedup, hmemz⟩ := dsr_overflow_implies_mem D hS hred
            (dedupByLabel_map_nodup f (expandDSR D F))
            (fun z hz => hWFch z (mem_of_mem_dedupByLabel f hz))
            (fun z hz => hlench z (mem_of_mem_dedupByLabel f hz))
            (by omega)
          exact (expandDSR_preserves_mem D hWF (fun y hy => by rw [hD y hy]; omega)).mp
            ⟨z, mem_of_mem_dedupByLabel f hz_dedup, hmemz⟩
        · have hlenSubNext :
              ∀ w : α, (∃ z ∈ dedupByLabel f (expandDSR D F), D.size w ≤ D.size z) →
                (f w).length ≤ m := by
            rintro w ⟨z, hz_dedup, hsz⟩
            have hz := mem_of_mem_dedupByLabel f hz_dedup
            simp only [expandDSR, List.mem_flatMap] at hz
            rcases hz with ⟨y, hy, hzy⟩
            exact hlenSub w ⟨y, hy, Nat.le_trans hsz (D.children_size_le y z hzy)⟩
          have ih := fortuneLoopDSR_correct D hS hred hpb (d + 1)
            (dedupByLabel f (expandDSR D F))
            (dedupByLabel_map_nodup f (expandDSR D F))
            (fun z hz => hWFch z (mem_of_mem_dedupByLabel f hz))
            (fun z hz => hDch z (mem_of_mem_dedupByLabel f hz))
            (fun z hz => hlench z (mem_of_mem_dedupByLabel f hz))
            hlenSubNext
          dsimp only
          rw [ih, dsr_dedup_preserves_mem D hred (expandDSR D F) hWFch,
              expandDSR_preserves_mem D hWF (fun y hy => by rw [hD y hy]; omega)]

/-- Inductive step bound for `fortuneLoopDSR`. -/
private theorem fortuneLoopDSR_steps_le {α : Type} (D : DisjunctiveSelfReducible α)
    (f : α → Word) (bound : Nat) :
    ∀ (d : Nat) (F : List α),
      (fortuneLoopDSR D f bound (d + 1) F).2 ≤ D.branchFactor * (d + 1) * bound
  | 0, F => by
      simp only [fortuneLoopDSR]
      split
      · exact Nat.zero_le _
      · rename_i hle
        have hF : F.length ≤ bound := by omega
        have h1 := expandDSR_length_le D F
        have h2 : D.branchFactor * F.length ≤ D.branchFactor * bound :=
          Nat.mul_le_mul_left D.branchFactor hF
        simpa [Nat.mul_one] using Nat.le_trans h1 h2
  | d + 1, F => by
      simp only [fortuneLoopDSR]
      split
      · exact Nat.zero_le _
      · rename_i hle
        have hF : F.length ≤ bound := by omega
        have hch : (expandDSR D F).length ≤ D.branchFactor * bound :=
          Nat.le_trans (expandDSR_length_le D F) (Nat.mul_le_mul_left D.branchFactor hF)
        split
        · have h1 : D.branchFactor ≤ D.branchFactor * (d + 1 + 1) :=
            Nat.le_mul_of_pos_right D.branchFactor (by omega)
          exact Nat.le_trans hch (Nat.mul_le_mul_right bound h1)
        · have ih := fortuneLoopDSR_steps_le D f bound d (dedupByLabel f (expandDSR D F))
          have hsum :
              D.branchFactor * bound + D.branchFactor * (d + 1) * bound =
              D.branchFactor * (d + 1 + 1) * bound := by
            have : D.branchFactor * (d + 1 + 1) =
                D.branchFactor + D.branchFactor * (d + 1) := by
              rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
            rw [this, Nat.add_mul]
          omega

/-- **Generalized Fortune (1979) Self-Reducible Collapse Theorem:**
For ANY `k`-branching disjunctive downward self-reducible language `D`, if its complement
`¬D.mem` reduces via `f` to a `p`-sparse language `S` with `p m ≤ bound`, then
`fortuneDecideDSR D f bound x` decides `D.mem x` exactly in at most
`D.branchFactor * D.depth x * (bound + 1) + 1` evaluation calls! -/
theorem fortune79_self_reducible_collapse {α : Type} (D : DisjunctiveSelfReducible α)
    {S : Word → Bool} {p : Nat → Nat} {f : α → Word} {m bound : Nat}
    (hS : IsSparse S p)
    (hred : ∀ y : α, D.wf y → (¬D.mem y ↔ S (f y) = true))
    {x : α} (hWF : D.wf x)
    (hlen : ∀ y : α, D.size y ≤ D.size x → (f y).length ≤ m)
    (hpb : p m ≤ bound) :
    (fortuneDecideDSR D f bound x = true ↔ D.mem x) ∧
    fortuneDecideDSRSteps D f bound x ≤ D.branchFactor * D.depth x * (bound + 1) + 1 := by
  refine ⟨?_, ?_⟩
  · unfold fortuneDecideDSR
    have hloop := fortuneLoopDSR_correct D hS hred hpb (D.depth x) [x]
      (by simp)
      (by intro y h; simp only [List.mem_singleton] at h; subst h; exact hWF)
      (by intro y h; simp only [List.mem_singleton] at h; subst h; rfl)
      (by intro y h; simp only [List.mem_singleton] at h; subst h; exact hlen y (Nat.le_refl _))
      (by
        rintro z ⟨y, h, hsz⟩
        simp only [List.mem_singleton] at h
        subst h
        exact hlen z hsz)
    simpa using hloop
  · unfold fortuneDecideDSRSteps
    cases hd : D.depth x with
    | zero => simp [fortuneLoopDSR]
    | succ d =>
        have hstep := fortuneLoopDSR_steps_le D f bound d [x]
        have hmono : D.branchFactor * (d + 1) * bound ≤ D.branchFactor * (d + 1) * (bound + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ bound)
        omega

/-- Instantiation 1 of `DisjunctiveSelfReducible`: Boolean CNF `SAT` (`branchFactor = 2`). -/
def satDSR : DisjunctiveSelfReducible CNFFormula where
  wf := WellFormedCNF
  size := cnfSize
  depth := fun φ => φ.numVars
  branchFactor := 2
  mem := IsSat
  decMem := isSatDec
  decMem_iff := fun _ hWF => isSatDec_iff hWF
  baseEval := evalCNF (fun _ => false)
  children := fun φ => [restrictVar0 φ false, restrictVar0 φ true]
  children_length_le := fun _ => Nat.le_refl 2
  children_wf := fun _ hWF _ _ hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact wellFormedCNF_restrictVar0 hWF false
    · exact wellFormedCNF_restrictVar0 hWF true
  children_depth := fun h _ hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl <;> simp [restrictVar0, h]
  children_size_le := fun φ _ hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · exact cnfSize_restrictVar0_le φ false
    · exact cnfSize_restrictVar0_le φ true
  base_correct := fun _ hWF h0 => (isSat_iff_eval_zero hWF h0).symm
  disjunctive_split := fun φ _ _ => by
    simp [sat_or_split φ]

/-- A partial Graph 3-Coloring instance: `numVerts` vertices, edge list `edges`, and a
partial coloring `assigned` assigning colors in `Fin 3` to vertices `0, ..., assigned.length - 1`. -/
structure Graph3ColInstance where
  -- Number of vertices `0, ..., numVerts - 1`.
  numVerts : Nat
  -- Undirected edges `(u, v)`.
  edges : List (Nat × Nat)
  -- Colors already assigned to vertices `0, ..., assigned.length - 1` (in reverse or prefix order).
  assigned : List (Fin 3)
  deriving DecidableEq, Repr

/-- Well-formedness of a partial 3-coloring instance: `assigned.length ≤ numVerts`. -/
def Graph3ColInstance.wf (G : Graph3ColInstance) : Prop :=
  G.assigned.length ≤ G.numVerts

/-- Checks whether a full vertex coloring `c : Nat → Fin 3` is proper for `G.edges` and
agrees with the partial assignment `G.assigned`. -/
def isValid3Col (G : Graph3ColInstance) (c : Nat → Fin 3) : Bool :=
  G.edges.all (fun e => decide (c e.1 ≠ c e.2)) &&
  (List.range G.assigned.length).all (fun i =>
    match G.assigned[i]? with
    | some col => decide (c i = col)
    | none => true)

/-- Existence of a valid extension of the partial 3-coloring `G`. -/
def Is3Colorable (G : Graph3ColInstance) : Prop :=
  ∃ c : Nat → Fin 3, isValid3Col G c = true

/-- Extends `G.assigned` by assigning color `col` to vertex `G.assigned.length`. -/
def Graph3ColInstance.assignNext (G : Graph3ColInstance) (col : Fin 3) : Graph3ColInstance where
  numVerts := G.numVerts
  edges := G.edges
  assigned := G.assigned ++ [col]

/-- Direct evaluator at a complete coloring (`assigned.length = numVerts`). -/
def eval3ColComplete (G : Graph3ColInstance) : Bool :=
  G.edges.all fun e =>
    decide ((G.assigned[e.1]?.getD 0) ≠ (G.assigned[e.2]?.getD 0))

/-- Decidable 3-colorability recursion over `d` remaining uncolored vertices. -/
def is3ColFuel : Nat → Graph3ColInstance → Bool
  | 0, G => eval3ColComplete G
  | d + 1, G =>
      is3ColFuel d (G.assignNext 0) ||
      is3ColFuel d (G.assignNext 1) ||
      is3ColFuel d (G.assignNext 2)

/-- Well-formedness requiring all edge endpoints to lie in `0 .. numVerts - 1` as well. -/
def Graph3ColInstance.wfFull (G : Graph3ColInstance) : Prop :=
  G.assigned.length ≤ G.numVerts ∧ ∀ e ∈ G.edges, e.1 < G.numVerts ∧ e.2 < G.numVerts

/-- Helper: checking prefix agreement on `G.assigned ++ [col]`. -/
private theorem isValid3Col_assignNext_iff (G : Graph3ColInstance) (col : Fin 3)
    (c : Nat → Fin 3) :
    isValid3Col (G.assignNext col) c = true ↔
      isValid3Col G c = true ∧ c G.assigned.length = col := by
  unfold isValid3Col Graph3ColInstance.assignNext
  dsimp only
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, List.length_append,
    List.length_singleton]
  constructor
  · rintro ⟨hedges, hpref⟩
    have hlast := hpref G.assigned.length (by omega)
    rw [List.getElem?_append_right (Nat.le_refl _)] at hlast
    simp only [Nat.sub_self, List.getElem?_cons_zero, decide_eq_true_eq] at hlast
    refine ⟨⟨hedges, fun i hi => ?_⟩, hlast⟩
    have hi' := hpref i (by omega)
    rwa [List.getElem?_append_left hi] at hi'
  · rintro ⟨⟨hedges, hpref⟩, hlast⟩
    refine ⟨hedges, fun i hi => ?_⟩
    by_cases hlt : i < G.assigned.length
    · rw [List.getElem?_append_left hlt]
      exact hpref i hlt
    · have heq : i = G.assigned.length := by omega
      subst heq
      rw [List.getElem?_append_right (Nat.le_refl _)]
      simp [hlast]

/-- Disjunctive 3-way split for `Is3Colorable`. -/
theorem is3Colorable_or_split (G : Graph3ColInstance) :
    Is3Colorable G ↔
      Is3Colorable (G.assignNext 0) ∨
      Is3Colorable (G.assignNext 1) ∨
      Is3Colorable (G.assignNext 2) := by
  constructor
  · rintro ⟨c, hc⟩
    match hval : c G.assigned.length with
    | ⟨0, _⟩ =>
        left
        exact ⟨c, (isValid3Col_assignNext_iff G 0 c).mpr ⟨hc, hval⟩⟩
    | ⟨1, _⟩ =>
        right; left
        exact ⟨c, (isValid3Col_assignNext_iff G 1 c).mpr ⟨hc, hval⟩⟩
    | ⟨2, _⟩ =>
        right; right
        exact ⟨c, (isValid3Col_assignNext_iff G 2 c).mpr ⟨hc, hval⟩⟩
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨c, ((isValid3Col_assignNext_iff G 0 c).mp hc).1⟩
    · exact ⟨c, ((isValid3Col_assignNext_iff G 1 c).mp hc).1⟩
    · exact ⟨c, ((isValid3Col_assignNext_iff G 2 c).mp hc).1⟩

/-- Base correctness of `eval3ColComplete` when every vertex has been assigned a color. -/
private theorem eval3ColComplete_iff {G : Graph3ColInstance}
    (hWF : G.wfFull) (hdone : G.numVerts - G.assigned.length = 0) :
    eval3ColComplete G = true ↔ Is3Colorable G := by
  have hlen : G.assigned.length = G.numVerts := by
    have := hWF.1; omega
  constructor
  · intro hev
    let c : Nat → Fin 3 := fun i => G.assigned[i]?.getD 0
    refine ⟨c, ?_⟩
    unfold isValid3Col
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range]
    refine ⟨?_, fun i hi => ?_⟩
    · simp only [eval3ColComplete, List.all_eq_true] at hev
      exact hev
    · cases hg : G.assigned[i]? with
      | none => rfl
      | some col =>
          simp only [c, hg, Option.getD_some, decide_eq_true_eq]
  · rintro ⟨c, hc⟩
    unfold isValid3Col at hc
    simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hc
    obtain ⟨hedges, hpref⟩ := hc
    simp only [eval3ColComplete, List.all_eq_true, decide_eq_true_eq]
    intro e he
    have hbd := hWF.2 e he
    have h1 : e.1 < G.assigned.length := by omega
    have h2 : e.2 < G.assigned.length := by omega
    have hp1 := hpref e.1 h1
    have hp2 := hpref e.2 h2
    rw [List.getElem?_eq_getElem h1] at hp1 ⊢
    rw [List.getElem?_eq_getElem h2] at hp2 ⊢
    simp only [decide_eq_true_eq] at hp1 hp2
    have hne : c e.1 ≠ c e.2 := by
      have := hedges e he
      simpa [decide_eq_true_eq] using this
    simp only [Option.getD_some]
    rw [← hp1, ← hp2]
    exact hne

/-- Correctness of `is3ColFuel` on well-formed 3-coloring instances. -/
private theorem is3ColFuel_iff :
    ∀ (d : Nat) (G : Graph3ColInstance),
      G.wfFull → G.numVerts - G.assigned.length = d →
      (is3ColFuel d G = true ↔ Is3Colorable G)
  | 0, G, hWF, h0 => eval3ColComplete_iff hWF h0
  | d + 1, G, hWF, hd => by
      simp only [is3ColFuel, Bool.or_eq_true]
      have hwf0 : (G.assignNext 0).wfFull :=
        ⟨by simp [Graph3ColInstance.assignNext]; omega, hWF.2⟩
      have hwf1 : (G.assignNext 1).wfFull :=
        ⟨by simp [Graph3ColInstance.assignNext]; omega, hWF.2⟩
      have hwf2 : (G.assignNext 2).wfFull :=
        ⟨by simp [Graph3ColInstance.assignNext]; omega, hWF.2⟩
      have hd0 : (G.assignNext 0).numVerts - (G.assignNext 0).assigned.length = d := by
        simp [Graph3ColInstance.assignNext]; omega
      have hd1 : (G.assignNext 1).numVerts - (G.assignNext 1).assigned.length = d := by
        simp [Graph3ColInstance.assignNext]; omega
      have hd2 : (G.assignNext 2).numVerts - (G.assignNext 2).assigned.length = d := by
        simp [Graph3ColInstance.assignNext]; omega
      rw [is3ColFuel_iff d _ hwf0 hd0, is3ColFuel_iff d _ hwf1 hd1, is3ColFuel_iff d _ hwf2 hd2,
          is3Colorable_or_split G]
      exact or_assoc

/-- Instantiation 2 of `DisjunctiveSelfReducible`: Graph 3-Coloring (`branchFactor = 3`),
demonstrating Fortune's collapse theorem on a non-`SAT` `NP`-complete problem. -/
def threeColoringDSR : DisjunctiveSelfReducible Graph3ColInstance where
  wf := Graph3ColInstance.wfFull
  size := fun G => G.numVerts + G.edges.length
  depth := fun G => G.numVerts - G.assigned.length
  branchFactor := 3
  mem := Is3Colorable
  decMem := fun G => is3ColFuel (G.numVerts - G.assigned.length) G
  decMem_iff := fun G hWF => is3ColFuel_iff (G.numVerts - G.assigned.length) G hWF rfl
  baseEval := eval3ColComplete
  children := fun G => [G.assignNext 0, G.assignNext 1, G.assignNext 2]
  children_length_le := fun _ => Nat.le_refl 3
  children_wf := fun G hWF hpos _ hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;>
      exact ⟨by simp [Graph3ColInstance.assignNext]; omega, hWF.2⟩
  children_depth := fun h _ hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> (simp [Graph3ColInstance.assignNext]; omega)
  children_size_le := fun G _ hy => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> exact Nat.le_refl _
  base_correct := fun _ hWF h0 => eval3ColComplete_iff hWF h0
  disjunctive_split := fun G _ _ => by
    simp [is3Colorable_or_split G]

/-! ## Section 5: Concrete Non-Vacuity & Sharpness Witnesses -/

/-- Concrete 3-variable satisfiable CNF witness:
`(x_0 ∨ x_1 ∨ x_2) ∧ (¬x_0 ∨ ¬x_1 ∨ ¬x_2)`. -/
def witnessSat3 : CNFFormula where
  numVars := 3
  clauses :=
    [ [⟨0, true⟩, ⟨1, true⟩, ⟨2, true⟩],
      [⟨0, false⟩, ⟨1, false⟩, ⟨2, false⟩] ]

/-- Concrete 3-variable unsatisfiable CNF witness:
`(x_0 ∨ x_1) ∧ (x_0 ∨ ¬x_1) ∧ (¬x_0 ∨ x_2) ∧ (¬x_0 ∨ ¬x_2)`. -/
def witnessUnsat3 : CNFFormula where
  numVars := 3
  clauses :=
    [ [⟨0, true⟩, ⟨1, true⟩],
      [⟨0, true⟩, ⟨1, false⟩],
      [⟨0, false⟩, ⟨2, true⟩],
      [⟨0, false⟩, ⟨2, false⟩] ]

/-- Concrete `2`-sparse target language `S₂ = {[true], [false, true]}`. -/
def sparseTwo (w : Word) : Bool :=
  (w == [true]) || (w == [false, true])

/-- `sparseTwo` is `2`-sparse (`census sparseTwo n ≤ 2` for every length bound `n`). -/
theorem sparseTwo_isSparse : IsSparse sparseTwo (fun _ => 2) := by
  refine isSparse_of_nodup_bound fun _ qs hnodup hmem => ?_
  have hsub : ∀ q ∈ qs, q ∈ ([[true], [false, true]] : List Word) := by
    intro q hq
    have hs := (hmem q hq).2
    simp only [sparseTwo, Bool.or_eq_true, beq_iff_eq] at hs
    rcases hs with rfl | rfl <;> simp
  exact nodup_length_le_of_subset hnodup hsub

/-- Concrete reduction `redTwo` mapping `UNSAT` formulas into `sparseTwo` (`[true]` for
even clause count, `[false, true]` for odd) and `SAT` formulas injectively to
`false :: false :: encCNF ψ` (always outside `sparseTwo`). -/
def redTwo (ψ : CNFFormula) : Word :=
  if isSatDec ψ then
    false :: false :: encCNF ψ
  else if ψ.clauses.length % 2 = 0 then
    [true]
  else
    [false, true]

/-- `redTwo` is an exact reduction from `UNSAT` to `sparseTwo` on all well-formed CNF formulas. -/
theorem redTwo_correct (ψ : CNFFormula) (hWF : WellFormedCNF ψ) :
    IsUnsat ψ ↔ sparseTwo (redTwo ψ) = true := by
  rw [isUnsat_iff_not_isSat, ← isSatDec_iff hWF]
  unfold redTwo
  cases hdec : isSatDec ψ with
  | true =>
      simp [sparseTwo]
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, not_false_eq_true, true_iff]
      split <;> rfl

/-- **Concrete Execution Receipt (3-Variable `SAT` Witness):**
On `witnessSat3` with the `2`-sparse reduction `redTwo`:
1. `witnessSat3` is well-formed and satisfiable;
2. Level 1 keeps `2` subformulas (`≤ 2`), Level 2 expands to `4` children, deduplicates
   duplicate empty-clause tautologies (`4 → 3` via duplicate-label pruning), and immediately
   triggers the overflow short-circuit `3 > 2 ⇒ none` (`"SAT"`);
3. `fortuneDecideSAT redTwo 2 witnessSat3 = true` in `6` evaluation calls (`≤ 2 * 3 * 3 + 1`). -/
theorem witnessSat3_execution_receipt :
    WellFormedCNF witnessSat3 ∧
    IsSat witnessSat3 ∧
    (dedupByLabel redTwo ((satTree witnessSat3).frontierAt 2)).length = 3 ∧
    fortuneTraceLevel redTwo 2 witnessSat3 2 = none ∧
    fortuneDecideSAT redTwo 2 witnessSat3 = true ∧
    fortuneDecideSATSteps redTwo 2 witnessSat3 = 6 := by
  have hWF : WellFormedCNF witnessSat3 :=
    (isWellFormedCNF_iff witnessSat3).mp (by decide)
  have hSat : IsSat witnessSat3 :=
    (isSatDec_iff hWF).mp (by decide)
  refine ⟨hWF, hSat, by decide, by decide, by decide, by decide⟩

/-- **Concrete Execution Receipt (3-Variable `UNSAT` Witness):**
On `witnessUnsat3` with the `2`-sparse reduction `redTwo`:
1. `witnessUnsat3` is well-formed and unsatisfiable;
2. Level 1 collides both `UNSAT` branches onto `[true]` and prunes `2 → 1`;
3. `fortuneTraceLevel` stays within frontier width `≤ 2` without overflowing;
4. `fortuneDecideSAT redTwo 2 witnessUnsat3 = false` in `6` evaluation calls. -/
theorem witnessUnsat3_execution_receipt :
    WellFormedCNF witnessUnsat3 ∧
    IsUnsat witnessUnsat3 ∧
    (dedupByLabel redTwo ((satTree witnessUnsat3).frontierAt 1)).length = 1 ∧
    fortuneTraceLevel redTwo 2 witnessUnsat3 2 ≠ none ∧
    fortuneDecideSAT redTwo 2 witnessUnsat3 = false ∧
    fortuneDecideSATSteps redTwo 2 witnessUnsat3 = 6 := by
  have hWF : WellFormedCNF witnessUnsat3 :=
    (isWellFormedCNF_iff witnessUnsat3).mp (by decide)
  have hUnsat : IsUnsat witnessUnsat3 :=
    (isUnsat_iff_not_isSat witnessUnsat3).mpr fun hs => by
      have h := (isSatDec_iff hWF).mpr hs
      exact Bool.false_ne_true (Eq.trans (by decide : isSatDec witnessUnsat3 = false).symm h)
  refine ⟨hWF, hUnsat, by decide, by decide, by decide, by decide⟩

/-! ### Sharpness Counterexample 1: Sparsity Is Essential (Exponential `2^n` Frontier) -/

/-- Marker clause for variable `i < n`: `[x_i, x_n, ..., x_n]` with `i + 2` trailing copies
of `x_n`. Restricting `x_i = true` drops the clause; restricting `x_i = false` leaves a
distinctive all-`x_0` clause of unique length `i + 2` at depth `n`. -/
def expMarkerClause (n i : Nat) : Clause :=
  ⟨i, true⟩ :: List.replicate (i + 2) ⟨n, true⟩

/-- Parametric `(n + 1)`-variable unsatisfiable CNF family whose `2 ^ n` depth-`n`
restrictions are pairwise distinct. -/
def expUnsatCNF (n : Nat) : CNFFormula where
  numVars := n + 1
  clauses :=
    [[⟨n, true⟩], [⟨n, false⟩]] ++ (List.range n).map (expMarkerClause n)

/-- `expUnsatCNF n` is well-formed for every `n`. -/
theorem expUnsatCNF_wellFormed (n : Nat) : WellFormedCNF (expUnsatCNF n) := by
  intro c hc ℓ hℓ
  simp only [expUnsatCNF, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range] at hc
  rcases hc with (rfl | rfl) | ⟨i, hi, rfl⟩
  · simp only [List.mem_singleton] at hℓ; subst hℓ; dsimp [expUnsatCNF]; omega
  · simp only [List.mem_singleton] at hℓ; subst hℓ; dsimp [expUnsatCNF]; omega
  · simp only [expMarkerClause, List.mem_cons, List.mem_replicate] at hℓ
    rcases hℓ with rfl | ⟨_, rfl⟩ <;> (dsimp [expUnsatCNF]; omega)

/-- `expUnsatCNF n` is unsatisfiable for every `n` (clauses `[x_n]` and `[¬x_n]` conflict). -/
theorem expUnsatCNF_unsat (n : Nat) : IsUnsat (expUnsatCNF n) := by
  intro σ
  unfold evalCNF expUnsatCNF
  dsimp only
  simp only [List.all_append, List.all_cons, evalClause, List.any_cons, List.any_nil,
    Bool.or_false, evalLiteral, ↓reduceIte, Bool.false_eq_true]
  cases σ n <;> rfl

/-- Shifting a literal `⟨k + m, pos⟩` down by `m` steps produces `⟨k, pos⟩`. -/
private theorem shiftClause_replicate (k m : Nat) (pos : Bool) :
    ∀ t : Nat,
      shiftClause (List.replicate t ⟨k + 1, pos⟩) = List.replicate t ⟨k, pos⟩
  | 0 => rfl
  | t + 1 => by
      simp only [List.replicate_succ, shiftClause, shiftClause_replicate k m pos t]

/-- Helper: checking `clauseSatByVar0 b` on a clause with all variables strictly positive. -/
private theorem clauseSatByVar0_pos_vars (b : Bool) (c : Clause)
    (hpos : ∀ ℓ ∈ c, ℓ.var > 0) : clauseSatByVar0 b c = false := by
  unfold clauseSatByVar0
  rw [List.any_eq_false]
  intro ℓ hℓ
  have hv := hpos ℓ hℓ
  have hne : decide (ℓ.var = 0) = false := decide_eq_false (by omega)
  simp [hne]

/-- Helper: restricting an empty clause list always yields an empty clause list. -/
private theorem restrictPath_empty_clauses :
    ∀ (ws : List Bool) (k : Nat), (restrictPath ⟨k, []⟩ ws).clauses = []
  | [], _ => rfl
  | _ :: ws, k => restrictPath_empty_clauses ws (k - 1)

/-- Helper: restricting a pure replicated-`⟨k, true⟩` clause along `cs` shifts its variable
index down by `cs.length`. -/
private theorem restrictPath_replicate_clauses (r : Nat) :
    ∀ (cs : List Bool) (k : Nat), cs.length ≤ k →
      (restrictPath ⟨k + 1, [List.replicate r ⟨k, true⟩]⟩ cs).clauses =
        [List.replicate r ⟨k - cs.length, true⟩]
  | [], _, _ => rfl
  | _ :: _, 0, hk => by simp only [List.length_cons] at hk; omega
  | c' :: cs', k' + 1, hk => by
      simp only [List.length_cons] at hk ⊢
      have hn : clauseSatByVar0 c' (List.replicate r ⟨k' + 1, true⟩) = false :=
        clauseSatByVar0_pos_vars c' _ (fun ℓ hℓ => by
          rw [List.mem_replicate] at hℓ; rcases hℓ with ⟨_, rfl⟩; exact Nat.succ_pos k')
      simp only [restrictPath, restrictVar0, List.filterMap_cons, hn,
        Bool.false_eq_true, ↓reduceIte, List.filterMap_nil,
        shiftClause_replicate k' 0 true r]
      have hres := restrictPath_replicate_clauses r cs' k' (by omega)
      have hsub : k' + 1 - (cs'.length + 1) = k' - cs'.length := by omega
      rw [hsub]
      exact hres

/-- Helper: effect of restricting a single marker clause at offset `j` along a bit-string `bs`. -/
private theorem restrictMarkerStep :
    ∀ (m : Nat) (bs : List Bool) (j r : Nat) (hj : j < bs.length),
      bs.length ≤ m →
      (restrictPath ⟨m + 1, [⟨j, true⟩ :: List.replicate r ⟨m, true⟩]⟩ bs).clauses =
        if bs[j]'hj then [] else [List.replicate r ⟨m - bs.length, true⟩]
  | _, [], _, _, hlt, _ => by cases hlt
  | 0, _ :: _, _, _, _, hle => by simp only [List.length_cons] at hle; omega
  | m' + 1, b :: bs, 0, r, _, hle => by
      simp only [List.length_cons] at hle
      simp only [restrictPath, restrictVar0, List.length_cons, List.getElem_cons_zero]
      cases b with
      | true =>
          have hsat : clauseSatByVar0 true (⟨0, true⟩ :: List.replicate r ⟨m' + 1, true⟩) = true := by
            simp [clauseSatByVar0]
          simp only [List.filterMap_cons, hsat, ↓reduceIte, List.filterMap_nil]
          exact restrictPath_empty_clauses bs (m' + 1)
      | false =>
          have hnot : clauseSatByVar0 false (⟨0, true⟩ :: List.replicate r ⟨m' + 1, true⟩) = false := by
            unfold clauseSatByVar0
            rw [List.any_eq_false]
            intro ℓ hℓ
            simp only [List.mem_cons, List.mem_replicate] at hℓ
            rcases hℓ with rfl | ⟨_, rfl⟩
            · simp
            · simp
          simp only [List.filterMap_cons, hnot, Bool.false_eq_true, ↓reduceIte, List.filterMap_nil,
            shiftClause, shiftClause_replicate m' 0 true r]
          have hfin := restrictPath_replicate_clauses r bs m' (by omega)
          have hsub : m' + 1 - (bs.length + 1) = m' - bs.length := by omega
          rw [hsub]
          exact hfin
  | m' + 1, b :: bs, j + 1, r, hlt, hle => by
      simp only [List.length_cons] at hlt hle ⊢
      have hnot : clauseSatByVar0 b (⟨j + 1, true⟩ :: List.replicate r ⟨m' + 1, true⟩) = false :=
        clauseSatByVar0_pos_vars b _ (fun ℓ hℓ => by
          simp only [List.mem_cons, List.mem_replicate] at hℓ
          rcases hℓ with rfl | ⟨_, rfl⟩
          · exact Nat.succ_pos j
          · exact Nat.succ_pos m')
      simp only [restrictPath, restrictVar0, List.filterMap_cons, hnot, Bool.false_eq_true,
        ↓reduceIte, List.filterMap_nil, shiftClause, shiftClause_replicate m' 0 true r,
        List.getElem_cons_succ]
      have ih := restrictMarkerStep m' bs j r (by omega) (by omega)
      have hsub : m' + 1 - (bs.length + 1) = m' - bs.length := by omega
      rw [hsub]
      exact ih

/-- `restrictPath` distributes over appending clause lists (at fixed `numVars`). -/
private theorem restrictPath_clauses_append (nv : Nat) (cs₁ cs₂ : List Clause) :
    ∀ bs : List Bool,
      (restrictPath ⟨nv, cs₁ ++ cs₂⟩ bs).clauses =
        (restrictPath ⟨nv, cs₁⟩ bs).clauses ++ (restrictPath ⟨nv, cs₂⟩ bs).clauses
  | [] => rfl
  | b :: bs => by
      simp only [restrictPath, restrictVar0, List.filterMap_append]
      exact restrictPath_clauses_append (nv - 1) _ _ bs

/-- Characterization of clause membership in `restrictPath ⟨nv, cs⟩ bs` via single-clause
restrictions. -/
private theorem mem_restrictPath_clauses_iff (nv : Nat) (cs : List Clause) (bs : List Bool)
    (c' : Clause) :
    c' ∈ (restrictPath ⟨nv, cs⟩ bs).clauses ↔
      ∃ c ∈ cs, c' ∈ (restrictPath ⟨nv, [c]⟩ bs).clauses := by
  induction cs with
  | nil =>
      have hnil : ∀ (k : Nat) (ws : List Bool), (restrictPath ⟨k, []⟩ ws).clauses = [] := by
        intro k ws
        induction ws generalizing k with
        | nil => rfl
        | cons w ws ih => simpa [restrictPath, restrictVar0] using ih (k - 1)
      simp [hnil nv bs]
  | cons c cs ih =>
      have happ := restrictPath_clauses_append nv [c] cs bs
      simp only [List.singleton_append] at happ
      rw [happ, List.mem_append, ih]
      simp

/-- On `expUnsatCNF n`, distinct length-`n` prefixes yield distinct residual CNF formulas! -/
theorem expUnsatCNF_restrictPath_injective (n : Nat) {bs₁ bs₂ : List Bool}
    (h1 : bs₁.length = n) (h2 : bs₂.length = n)
    (heq : restrictPath (expUnsatCNF n) bs₁ = restrictPath (expUnsatCNF n) bs₂) :
    bs₁ = bs₂ := by
  apply List.ext_getElem (by omega)
  intro i hi₁ hi₂
  have hin : i < n := by omega
  let target : Clause := List.replicate (i + 2) ⟨0, true⟩
  have hiff : ∀ (bs : List Bool) (hlen : bs.length = n),
      target ∈ (restrictPath (expUnsatCNF n) bs).clauses ↔ bs[i]'(by omega) = false := by
    intro bs hlen
    unfold expUnsatCNF
    rw [mem_restrictPath_clauses_iff]
    constructor
    · rintro ⟨c, hc_mem, hc_in⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hc_mem
      rcases hc_mem with (rfl | rfl) | ⟨j, hj, rfl⟩
      · exfalso
        -- Restricting a length-1 clause `[⟨n, true⟩]` always produces clauses of length ≤ 1.
        have hlen1 : ∀ (k : Nat) (ws : List Bool) (c0 : Clause),
            c0.length ≤ 1 → ∀ d ∈ (restrictPath ⟨k, [c0]⟩ ws).clauses, d.length ≤ 1 := by
          intro k ws
          induction ws generalizing k with
          | nil =>
              intro c0 h0 d hd
              simp only [restrictPath, List.mem_singleton] at hd
              subst hd; exact h0
          | cons w ws ih =>
              intro c0 h0 d hd
              simp only [restrictPath, restrictVar0, List.filterMap_cons, List.filterMap_nil] at hd
              cases hsat : clauseSatByVar0 w c0 with
              | true =>
                  simp only [hsat, ↓reduceIte] at hd
                  have hnil : ∀ (k' : Nat) (xs : List Bool), (restrictPath ⟨k', []⟩ xs).clauses = [] := by
                    intro k' xs; induction xs generalizing k' with
                    | nil => rfl
                    | cons _ _ ih' => simpa [restrictPath, restrictVar0] using ih' (k' - 1)
                  rw [hnil] at hd; cases hd
              | false =>
                  simp only [hsat, Bool.false_eq_true, ↓reduceIte] at hd
                  have hsc : (shiftClause c0).length ≤ 1 := by
                    cases c0 with
                    | nil => simp [shiftClause]
                    | cons ℓ ls =>
                        simp only [List.length_cons] at h0
                        have hls : ls = [] := List.eq_nil_of_length_eq_zero (by omega)
                        subst hls
                        rcases ℓ with ⟨v, p⟩
                        cases v <;> simp [shiftClause]
                  exact ih (k - 1) (shiftClause c0) hsc d hd
        have hle1 := hlen1 (n + 1) bs [⟨n, true⟩] (Nat.le_refl 1) target hc_in
        simp only [target, List.length_replicate] at hle1
        omega
      · exfalso
        have hlen1 : ∀ (k : Nat) (ws : List Bool) (c0 : Clause),
            c0.length ≤ 1 → ∀ d ∈ (restrictPath ⟨k, [c0]⟩ ws).clauses, d.length ≤ 1 := by
          intro k ws
          induction ws generalizing k with
          | nil =>
              intro c0 h0 d hd
              simp only [restrictPath, List.mem_singleton] at hd
              subst hd; exact h0
          | cons w ws ih =>
              intro c0 h0 d hd
              simp only [restrictPath, restrictVar0, List.filterMap_cons, List.filterMap_nil] at hd
              cases hsat : clauseSatByVar0 w c0 with
              | true =>
                  simp only [hsat, ↓reduceIte] at hd
                  have hnil : ∀ (k' : Nat) (xs : List Bool), (restrictPath ⟨k', []⟩ xs).clauses = [] := by
                    intro k' xs; induction xs generalizing k' with
                    | nil => rfl
                    | cons _ _ ih' => simpa [restrictPath, restrictVar0] using ih' (k' - 1)
                  rw [hnil] at hd; cases hd
              | false =>
                  simp only [hsat, Bool.false_eq_true, ↓reduceIte] at hd
                  have hsc : (shiftClause c0).length ≤ 1 := by
                    cases c0 with
                    | nil => simp [shiftClause]
                    | cons ℓ ls =>
                        simp only [List.length_cons] at h0
                        have hls : ls = [] := List.eq_nil_of_length_eq_zero (by omega)
                        subst hls
                        rcases ℓ with ⟨v, p⟩
                        cases v <;> simp [shiftClause]
                  exact ih (k - 1) (shiftClause c0) hsc d hd
        have hle1 := hlen1 (n + 1) bs [⟨n, false⟩] (Nat.le_refl 1) target hc_in
        simp only [target, List.length_replicate] at hle1
        omega
      · have hstep := restrictMarkerStep n bs j (j + 2) (by omega) (by omega)
        rw [expMarkerClause, hstep] at hc_in
        cases hbj : bs[j]'(by omega) with
        | true => simp [hbj] at hc_in
        | false =>
            simp only [hbj, Bool.false_eq_true, ↓reduceIte, List.mem_singleton] at hc_in
            have hlen_eq := congrArg List.length hc_in
            simp only [target, List.length_replicate] at hlen_eq
            have hji : j = i := by omega
            subst hji
            exact hbj
    · intro hbi
      refine ⟨expMarkerClause n i, ?_, ?_⟩
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hin, rfl⟩)
      · have hstep := restrictMarkerStep n bs i (i + 2) (by omega) (by omega)
        rw [expMarkerClause, hstep, hbi]
        have hsub : n - bs.length = 0 := by omega
        simp [target, hsub]
  have h1' := hiff bs₁ h1
  have h2' := hiff bs₂ h2
  rw [heq] at h1'
  have hbool : (bs₁[i]'hi₁ = false) ↔ (bs₂[i]'hi₂ = false) := h1'.symm.trans h2'
  cases hb1 : bs₁[i]'hi₁ <;> cases hb2 : bs₂[i]'hi₂
  · rfl
  · exact absurd (hbool.mp hb1) (by rw [hb2]; decide)
  · exact absurd (hbool.mpr hb2) (by rw [hb1]; decide)
  · rfl

/-- Helper: when a list's labels under `f` are already `Nodup`, `dedupByLabel` keeps every element. -/
private theorem dedupByLabelAux_of_nodup {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ (seen : List β) (xs : List α),
      (xs.map f).Nodup →
      (∀ x ∈ xs, f x ∉ seen) →
      dedupByLabelAux f seen xs = xs
  | _, [], _, _ => rfl
  | seen, x :: xs, hnodup, hdisj => by
      simp only [List.map_cons, List.nodup_cons] at hnodup
      have hx : f x ∉ seen := hdisj x List.mem_cons_self
      simp only [dedupByLabelAux, hx, ↓reduceIte]
      refine congrArg (x :: ·) (dedupByLabelAux_of_nodup f (f x :: seen) xs hnodup.2 ?_)
      intro y hy hmem
      rcases List.mem_cons.mp hmem with hfy | hseen
      · exact hnodup.1 (List.mem_map.mpr ⟨y, hy, hfy⟩)
      · exact hdisj y (List.mem_cons_of_mem x hy) hseen

/-- **Sharpness Theorem 1 (Sparsity Is Essential — Exact `2 ^ n` Frontier Blowup):**
With the dense target language `unsatWordCNF` and its injective reduction `encCNF`,
every `expUnsatCNF n` is well-formed and unsatisfiable, yet its deduplicated depth-`n`
frontier has exact exponential cardinality `2 ^ n` (zero duplicate collapses!). -/
theorem sparsity_essential_exponential_frontier (n : Nat) :
    WellFormedCNF (expUnsatCNF n) ∧
    IsUnsat (expUnsatCNF n) ∧
    (∀ ψ : CNFFormula, WellFormedCNF ψ → (IsUnsat ψ ↔ unsatWordCNF (encCNF ψ) = true)) ∧
    (dedupByLabel encCNF ((satTree (expUnsatCNF n)).frontierAt n)).length = 2 ^ n := by
  refine ⟨expUnsatCNF_wellFormed n, expUnsatCNF_unsat n,
          fun ψ hWF => (unsatWordCNF_encCNF_iff hWF).symm, ?_⟩
  have hle : n ≤ (expUnsatCNF n).numVars := by simp [expUnsatCNF]
  rw [satTree_frontierAt_eq hle]
  have hnodup : (((wordsOfLen n).map (restrictPath (expUnsatCNF n))).map encCNF).Nodup := by
    rw [List.map_map]
    have hwn := wordsOfLen_nodup n
    have hinj : ∀ a ∈ wordsOfLen n, ∀ b ∈ wordsOfLen n,
        (encCNF ∘ restrictPath (expUnsatCNF n)) a =
        (encCNF ∘ restrictPath (expUnsatCNF n)) b → a = b := by
      intro a ha b hb heq
      have h1 := (mem_wordsOfLen_iff n a).mp ha
      have h2 := (mem_wordsOfLen_iff n b).mp hb
      exact expUnsatCNF_restrictPath_injective n h1 h2 (encCNF_injective heq)
    clear hle
    have hgen : ∀ {xs : List Word}, xs.Nodup →
        (∀ a ∈ xs, ∀ b ∈ xs,
          (encCNF ∘ restrictPath (expUnsatCNF n)) a =
          (encCNF ∘ restrictPath (expUnsatCNF n)) b → a = b) →
        (xs.map (encCNF ∘ restrictPath (expUnsatCNF n))).Nodup := by
      intro xs
      induction xs with
      | nil => intro _ _; simp
      | cons a xs ih =>
          intro hnd hi
          rw [List.nodup_cons] at hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hnd.2 (fun u hu v hv => hi u (List.mem_cons_of_mem a hu)
            v (List.mem_cons_of_mem a hv))⟩
          intro hmem
          rw [List.mem_map] at hmem
          rcases hmem with ⟨b, hb, hba⟩
          have hab := hi a List.mem_cons_self b (List.mem_cons_of_mem a hb) hba.symm
          subst hab
          exact hnd.1 hb
    exact hgen hwn hinj
  have hdedup :
      dedupByLabel encCNF ((wordsOfLen n).map (restrictPath (expUnsatCNF n))) =
      (wordsOfLen n).map (restrictPath (expUnsatCNF n)) :=
    dedupByLabelAux_of_nodup encCNF [] _ hnodup (fun _ _ h => by cases h)
  rw [hdedup, List.length_map, wordsOfLen_length]

/-! ### Sharpness Counterexample 2: Why `NP`-Hard Sparse Sets Needed Mahaney (1982) -/

/-- A `1`-sparse target language `S₁ = {[true]}`. -/
def sparseOne (w : Word) : Bool :=
  w == [true]

/-- `sparseOne` is `1`-sparse (`census sparseOne n ≤ 1` for all `n`). -/
theorem sparseOne_isSparse : IsSparse sparseOne (fun _ => 1) := by
  refine isSparse_of_nodup_bound fun _ qs hnodup hmem => ?_
  have hsub : ∀ q ∈ qs, q ∈ ([[true]] : List Word) := by
    intro q hq
    have hs := (hmem q hq).2
    simp only [sparseOne, beq_iff_eq] at hs
    subst hs; simp
  exact nodup_length_le_of_subset hnodup hsub

/-- Reduction `SAT ≤_m^p sparseOne`: maps every satisfiable CNF formula to `[true]`, and
every unsatisfiable CNF formula injectively to `false :: encCNF ψ` (in the dense
complement `sparseOneᶜ`). -/
def satToSparseOne (ψ : CNFFormula) : Word :=
  if isSatDec ψ then [true] else false :: encCNF ψ

/-- `satToSparseOne` is an exact reduction `SAT ≤_m^p sparseOne` on well-formed CNF formulas. -/
theorem satToSparseOne_correct (ψ : CNFFormula) (hWF : WellFormedCNF ψ) :
    IsSat ψ ↔ sparseOne (satToSparseOne ψ) = true := by
  rw [← isSatDec_iff hWF]
  unfold satToSparseOne
  cases isSatDec ψ <;> simp [sparseOne]

/-- Satisfiable 2-variable formula with one satisfiable branch and multiple distinct
unsatisfiable branches at depth 2. -/
def mahaneyContrastSat : CNFFormula where
  numVars := 2
  clauses :=
    [ [⟨0, true⟩],
      [⟨1, true⟩],
      [⟨0, false⟩, ⟨1, true⟩, ⟨1, true⟩] ]

/-- Unsatisfiable 2-variable formula whose depth-2 frontier contains multiple distinct
unsatisfiable residual formulas. -/
def mahaneyContrastUnsat : CNFFormula where
  numVars := 2
  clauses :=
    [ [⟨0, true⟩],
      [⟨0, false⟩],
      [⟨1, true⟩, ⟨1, true⟩] ]

/-- **Sharpness Theorem 2 (Why `SAT ≤_m^p S` Needed Mahaney 1982):**
Under `SAT ≤_m^p S` with a `1`-sparse set `S` (`sparseOne`), a deduplicated frontier
overflow (`length > 1`) occurs on BOTH a satisfiable formula (`mahaneyContrastSat`) AND
an unsatisfiable formula (`mahaneyContrastUnsat`). Unlike Fortune (1979)'s `UNSAT ≤_m^p S`
setting (where overflow unconditionally certifies `IsSat φ`), overflow under `SAT ≤_m^p S`
only implies "at least one branch is `UNSAT`" and cannot decide the root. -/
theorem sat_sparse_overflow_ambiguous_vs_fortune :
    IsSparse sparseOne (fun _ => 1) ∧
    (∀ ψ : CNFFormula, WellFormedCNF ψ → (IsSat ψ ↔ sparseOne (satToSparseOne ψ) = true)) ∧
    WellFormedCNF mahaneyContrastSat ∧
    IsSat mahaneyContrastSat ∧
    1 < (dedupByLabel satToSparseOne ((satTree mahaneyContrastSat).frontierAt 2)).length ∧
    WellFormedCNF mahaneyContrastUnsat ∧
    IsUnsat mahaneyContrastUnsat ∧
    1 < (dedupByLabel satToSparseOne ((satTree mahaneyContrastUnsat).frontierAt 2)).length := by
  have hWF1 : WellFormedCNF mahaneyContrastSat :=
    (isWellFormedCNF_iff mahaneyContrastSat).mp (by decide)
  have hSat1 : IsSat mahaneyContrastSat :=
    (isSatDec_iff hWF1).mp (by decide)
  have hWF2 : WellFormedCNF mahaneyContrastUnsat :=
    (isWellFormedCNF_iff mahaneyContrastUnsat).mp (by decide)
  have hUnsat2 : IsUnsat mahaneyContrastUnsat :=
    (isUnsat_iff_not_isSat mahaneyContrastUnsat).mpr fun hs => by
      have h := (isSatDec_iff hWF2).mpr hs
      exact Bool.false_ne_true (Eq.trans (by decide : isSatDec mahaneyContrastUnsat = false).symm h)
  refine ⟨sparseOne_isSparse, satToSparseOne_correct,
          hWF1, hSat1, by decide, hWF2, hUnsat2, by decide⟩

end PNP.Fortune79
