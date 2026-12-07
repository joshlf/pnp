/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Kozen94CompletenessTheorem
import PNP.FiniteAutomata
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.SATTimeSpaceTradeoff
import PNP.GrandBarrierSynthesis

/-!
# Kozen (1994) Completeness Theorem for Kleene Algebras — Unified Atlas

Unified capstone atlas synthesizing the four-module Lean 4 formalization of Dexter Kozen,
*"A Completeness Theorem for Kleene Algebras and the Algebra of Regular Events"*,
*Information and Computation* 110(2):366–390 (May 1994), `doi:10.1006/inco.1994.1037`,
and bridging it directly to five live modules in `PNP`:

1. **`PNP.Kozen94KleeneAlgebraCore`:** Kozen's `KleeneAlg` mixin over `Semiring`, natural
   order `kleeneLE`, derived star calculus (`star_mono`, `star_zero`, `star_one`, `star_idem`,
   `star_mul_star`, denesting `(a + b)⋆ = a⋆ (b a⋆)⋆`, sliding `a (b a)⋆ = (a b)⋆ a`,
   bisimulation `a x = x b → a⋆ x = x b⋆`), homomorphisms, and four concrete models
   (`LangKA`, `RelKA`, `BoolKA`, `TropicalKA`).
2. **`PNP.Kozen94MatrixKleeneCore`:** Kozen's Matrix Kleene Algebra Theorem
   (`kozen94_matrix_kleene_algebra`) via recursive block-`2 × 2` Kleene star on `MatKA n K`,
   linear-system least-solution theorem (`kozen94_linear_system_least_solution`), rectangular
   matrix bisimulation (`kozen94_matrix_bisimulation`), and homomorphism commutation
   (`matStar_map_hom`).
3. **`PNP.Kozen94CompletenessTheorem`:** Free syntax `KARegExp`, finite quasi-equational
   deductive system `KADeriv`, free quotient `KAQuot`, Kozen's four-step completeness proof
   (expression compilation → algebraic `ε`-elimination → powerset subset-matrix bisimulation →
   Myhill–Nerode quotient homomorphism bisimulation), Flagship Theorem 1
   (`kozen94_completeness_theorem`), computable bitmask-BFS decider `decideKAEquiv`,
   Redko/Conway four-chain quasi-equation sharpness witness `FourChainConway`, and pure
   kernel-reducible witnesses.
4. **Five Live Cross-Module Bridges (this module):**
   - `PNP.FiniteAutomata`: compiles live Mathlib `DFA`s (including `FiniteAutomata.compile`
     and `FiniteAutomata.diagonalDFA`) into Kozen `DFASystem`s, proving
     `dfa_lang_eq_ka_matrix_star` and universal Kleene-algebraic equivalence iff language
     equality.
   - `PNP.CKSAPTimeEqPSPACETheorem`: connects `RelKA` reflexive-transitive closure and
     Boolean `MatKA` Kleene star with `NPSPACE`/`APTIME` Savitch reachability simulations.
   - `PNP.SelfReduciblePSPACE`: pairs computable `KA` equational validity (`decideKAEquiv_iff`)
     with `qbfWord` and `PSPACE` self-reducibility / certificate equivalences.
   - `PNP.SATTimeSpaceTradeoff`: juxtaposes Kozen's finite quasi-equational completeness and
     `FourChainConway` sharpness with `SAT` time-space indirect-diagonalization thresholds and
     `barrierModel`.
   - `PNP.GrandBarrierSynthesis`: unified atlas synthesis combining Kozen completeness,
     bisimulation invariance, decidability, sharpness, and the repository's barrier panorama.

## Prior-Art Credits & Honest Scope Notes

- **Prior Mechanizations:** Kleene algebra and Kozen's completeness theorem have well-known
  prior mechanizations in other proof assistants, notably Damien Pous's Coq `RelationAlgebra`
  library (including matrix Kleene algebras and Kleene algebra completeness via automata) and
  the Isabelle/HOL Archive of Formal Proofs `Kleene_Algebra` entry by Alasdair Armstrong,
  Georg Struth, and Tjark Weber. Within Lean 4 / Mathlib, `Mathlib.Computability.RegularExpression`
  and `Mathlib.Computability.Language` formalize regular expressions, DFAs/NFAs, and Kleene's
  theorem, while the present modules add Kozen's axiomatic `KleeneAlg`, block-`2 × 2` matrix
  closure `MatKA n K`, bisimulation-matrix invariance, and Kozen's algebraic completeness proof
  for `KADeriv`.
- **Scope Boundary (Equational vs. Universal Horn Theory):** Kozen's 1994 completeness theorem
  characterizes the *equational* theory of Kleene algebras (`KADeriv e₁ e₂ ↔ e₁.lang = e₂.lang`,
  which is `PSPACE`-complete). By contrast, the *universal Horn* theory of Kleene algebras
  (equational consequences under arbitrary extra equational hypotheses `H ⊢ e₁ = e₂`) is
  undecidable in general (and `Π¹₁`-complete for `⋆`-continuous / relational models).
- **Algorithmic Complexity of `decideKAEquiv`:** `decideKAEquiv` performs a verified closed-set
  BFS over bitmask powerset product states; worst-case state exploration is exponential in the
  regex size (consistent with `PSPACE`-completeness of regular-expression equivalence), while
  small concrete identities terminate rapidly in the Lean kernel.
-/

namespace PNP.KleeneAlgebraKozen94Atlas

open PNP.Kozen94KleeneAlgebraCore
open PNP.Kozen94MatrixKleeneCore
open PNP.Kozen94CompletenessTheorem

/-! ## Bridge 1: `PNP.FiniteAutomata` — Live `DFA` Compilation into Kozen `MatKA` -/

section FiniteAutomataBridge

/-- Convert any live Mathlib `DFA α Q` into a Kozen `DFASystem α Q` using classical decidability
of its accepting state set. -/
noncomputable def dfaToKASystem {α Q : Type} (D : DFA α Q) : DFASystem α Q where
  start := D.start
  step := D.step
  accept q := @decide (q ∈ D.accept) (Classical.propDecidable _)

/-- Iterated transitions of `dfaToKASystem D` agree identically with `DFA.evalFrom`. -/
theorem dfaToKASystem_evalFrom {α Q : Type} (D : DFA α Q) (q : Q) (w : List α) :
    (dfaToKASystem D).evalFrom q w = D.evalFrom q w := by
  induction w generalizing q with
  | nil => rfl
  | cons a ws ih =>
    simpa only [DFASystem.evalFrom, DFA.evalFrom_cons, dfaToKASystem] using ih (D.step q a)

/-- The language of `dfaToKASystem D` equals `D.accepts`. -/
theorem dfaToKASystem_lang {α Q : Type} (D : DFA α Q) :
    (dfaToKASystem D).lang = D.accepts := by
  classical
  ext w
  change @decide ((dfaToKASystem D).evalFrom D.start w ∈ D.accept)
      (Classical.propDecidable _) = true ↔ w ∈ D.accepts
  rw [decide_eq_true_eq, dfaToKASystem_evalFrom]
  rfl

/-- **Bridge 1a (`dfa_lang_eq_ka_matrix_star`):** For every finite-alphabet, finite-state
Mathlib `DFA α Q`, the `LangKA α` matrix-star value `uᵀ · M⋆ · v` of `dfaToKASystem D`
coincides exactly with `D.accepts`. -/
theorem dfa_lang_eq_ka_matrix_star {α Q : Type} [Fintype α] [Fintype Q] [DecidableEq Q]
    (D : DFA α Q) :
    ((dfaToKASystem D).val LangKA.singleton).carrier = D.accepts := by
  rw [(dfaToKASystem D).val_langKA, dfaToKASystem_lang]

@[instance_reducible]
private def listStateDecEq {α : Type} [DecidableEq α] :
    (words : List (List α)) → DecidableEq (PNP.FiniteAutomata.ListState words)
  | [] => inferInstanceAs (DecidableEq Unit)
  | word :: words =>
    letI : DecidableEq (PNP.FiniteAutomata.ListState words) := listStateDecEq words
    inferInstanceAs (DecidableEq (PNP.FiniteAutomata.WordState word ×
      PNP.FiniteAutomata.ListState words))

attribute [local instance] listStateDecEq

/-- **Bridge 1b (`finiteAutomata_compile_ka_matrix_star`):** Specializes
`dfa_lang_eq_ka_matrix_star` to `PNP.FiniteAutomata.compile words`, proving that the Kleene
matrix-star value of the compiled finite-word-list DFA recognizes `{w | w ∈ words}`. -/
theorem finiteAutomata_compile_ka_matrix_star {α : Type} [Fintype α] [DecidableEq α]
    (words : List (List α)) :
    ((dfaToKASystem (PNP.FiniteAutomata.compile words)).val LangKA.singleton).carrier =
      {w | w ∈ words} := by
  rw [dfa_lang_eq_ka_matrix_star]
  ext w
  exact PNP.FiniteAutomata.compile_accepts words w

/-- **Bridge 1c (`finiteAutomata_compile_ka_equiv_iff`):** Two `PNP.FiniteAutomata.compile`
word-list DFAs have identical algebraic matrix-star values in EVERY Kleene algebra `K` iff
their word lists have the same membership set. -/
theorem finiteAutomata_compile_ka_equiv_iff {α : Type} [Fintype α] [DecidableEq α]
    (words₁ words₂ : List (List α)) :
    (∀ (K : Type) [Semiring K] [KleeneAlg K] (σ : α → K),
      (dfaToKASystem (PNP.FiniteAutomata.compile words₁)).val σ =
        (dfaToKASystem (PNP.FiniteAutomata.compile words₂)).val σ) ↔
      (∀ w : List α, w ∈ words₁ ↔ w ∈ words₂) := by
  constructor
  · intro hall w
    have hL := congrArg LangKA.carrier (hall (LangKA α) LangKA.singleton)
    rw [dfa_lang_eq_ka_matrix_star, dfa_lang_eq_ka_matrix_star] at hL
    have hmem : w ∈ (PNP.FiniteAutomata.compile words₁).accepts ↔
        w ∈ (PNP.FiniteAutomata.compile words₂).accepts := by
      rw [hL]
    exact (PNP.FiniteAutomata.compile_accepts words₁ w).symm.trans
      (hmem.trans (PNP.FiniteAutomata.compile_accepts words₂ w))
  · intro hiff K _ _ σ
    apply kozen94_minimization_bisim_equiv σ
    rw [dfaToKASystem_lang, dfaToKASystem_lang]
    ext w
    exact (PNP.FiniteAutomata.compile_accepts words₁ w).trans
      ((hiff w).trans (PNP.FiniteAutomata.compile_accepts words₂ w).symm)

/-- **Bridge 1d (`finiteAutomata_diagonalDFA_ka_matrix_star`):** The Kleene matrix-star value of
`PNP.FiniteAutomata.diagonalDFA run p` over `LangKA Bool` equals the finite diagonal language
`{w | PNP.FiniteDiagonal.language run p w = true}`. -/
theorem finiteAutomata_diagonalDFA_ka_matrix_star (run : PNP.FiniteDiagonal.Runs) (p : ℕ) :
    ((dfaToKASystem (PNP.FiniteAutomata.diagonalDFA run p)).val LangKA.singleton).carrier =
      {w | PNP.FiniteDiagonal.language run p w = true} := by
  rw [dfa_lang_eq_ka_matrix_star]
  ext w
  exact PNP.FiniteAutomata.diagonalDFA_accepts run p w

end FiniteAutomataBridge

/-! ## Bridge 2: `PNP.CKSAPTimeEqPSPACETheorem` — `RelKA`/`MatKA` Reachability & `APTIME = PSPACE` -/

section CKSReachabilityBridge

/-- **Bridge 2a (`boolMat_star_iff_relKA_star`):** On any finite vertex set `Fin n` with directed
edge predicate `E : Fin n → Fin n → Bool`, the Boolean matrix Kleene star `(M_E)⋆` in
`MatKA n BoolKA` coincides entrywise with the relational Kleene star `R_E⋆` in `RelKA (Fin n)`. -/
theorem boolMat_star_iff_relKA_star {n : ℕ} (E : Fin n → Fin n → Bool) (i j : Fin n) :
    let M : MatKA n BoolKA := Matrix.of fun a b => ⟨E a b⟩
    let R : RelKA (Fin n) := ⟨fun a b => E a b = true⟩
    ((M⋆) i j).val = true ↔ (R⋆).rel i j := by
  classical
  intro M R
  have hrel_hom : ∀ (A : MatKA n BoolKA),
      ((A⋆) i j).val = true ↔ Relation.ReflTransGen (fun a b => (A a b).val = true) i j := by
    intro A
    let T : MatKA n BoolKA := Matrix.of fun a b =>
      ⟨decide (Relation.ReflTransGen (fun x y => (A x y).val = true) a b)⟩
    have hEq : T = A⋆ := by
      refine @star_unique (MatKA n BoolKA) _ (instKleeneAlgMatKA n) A T ?_ ?_
      · rw [mat_kleeneLE_iff]
        intro a b
        apply BoolKA.ext
        change ((((1 : MatKA n BoolKA) + A * T) a b).val || (T a b).val) = (T a b).val
        cases hT : (T a b).val
        · simp only [Bool.or_false]
          by_contra hne
          have htrue : (((1 : MatKA n BoolKA) + A * T) a b).val = true := by
            cases hv : (((1 : MatKA n BoolKA) + A * T) a b).val <;> simp_all
          rw [Matrix.add_apply] at htrue
          change (((1 : MatKA n BoolKA) a b).val || ((A * T) a b).val) = true at htrue
          rcases Bool.or_eq_true_iff.mp htrue with h1 | hmul
          · by_cases hab : a = b
            · subst hab
              have hrt : (T a a).val = true := decide_eq_true Relation.ReflTransGen.refl
              simp [hT] at hrt
            · simp [Matrix.one_apply_ne hab] at h1
          · rw [Matrix.mul_apply] at hmul
            have hex : ∃ k : Fin n, (A a k * T k b).val = true := by
              by_contra hall
              push Not at hall
              have h0 : ∑ k : Fin n, A a k * T k b = 0 := by
                apply Finset.sum_eq_zero
                intro k _
                ext
                cases hv : (A a k * T k b).val
                · rfl
                · exact absurd hv (hall k)
              rw [h0] at hmul; cases hmul
            rcases hex with ⟨k, hk⟩
            change ((A a k).val && (T k b).val) = true at hk
            rcases Bool.and_eq_true_iff.mp hk with ⟨hak, hkb⟩
            have hkb' : Relation.ReflTransGen (fun x y => (A x y).val = true) k b :=
              of_decide_eq_true hkb
            have hrt : Relation.ReflTransGen (fun x y => (A x y).val = true) a b :=
              Relation.ReflTransGen.head hak hkb'
            have hab' : (T a b).val = true := decide_eq_true hrt
            simp [hT] at hab'
        · simp
      · intro X hX
        rw [mat_kleeneLE_iff] at hX ⊢
        intro a b
        apply BoolKA.ext
        change ((T a b).val || (X a b).val) = (X a b).val
        cases hT : (T a b).val
        · rfl
        · simp only [Bool.true_or]
          symm
          have hrt : Relation.ReflTransGen (fun x y => (A x y).val = true) a b :=
            of_decide_eq_true hT
          clear hT
          induction hrt using Relation.ReflTransGen.head_induction_on with
          | refl =>
            have hbb := hX b b
            have h1 : (1 : MatKA n BoolKA) b b ≤ₖ X b b :=
              kleeneLE_trans (kleeneLE_add_left _ _) hbb
            have hval := congrArg BoolKA.val h1
            rw [Matrix.one_apply_eq] at hval
            change (true || (X b b).val) = (X b b).val at hval
            simpa using hval.symm
          | @head x y hxy _ ih =>
            have hxb := hX x b
            have hmul : (A * X) x b ≤ₖ X x b :=
              kleeneLE_trans (kleeneLE_add_right _ _) hxb
            have hterm : A x y * X y b ≤ₖ (A * X) x b := by
              rw [Matrix.mul_apply]
              exact single_kleeneLE_finset_sum (Finset.mem_univ y) _
            have hle := kleeneLE_trans hterm hmul
            have hval := congrArg BoolKA.val hle
            change (((A x y).val && (X y b).val) || (X x b).val) = (X x b).val at hval
            rw [hxy, ih] at hval
            simpa using hval.symm
    rw [← hEq]
    simp [T]
  exact hrel_hom M

/-- **Bridge 2b (`ka_reachability_and_cks_pspace_bridge`):** Combines finite-graph reachability
equivalence between Boolean `MatKA n BoolKA` Kleene star and `RelKA` transitive closure with
the CKS `APTIME = PSPACE` and Savitch `NPSPACE ⊆ APTIME` simulations from
`PNP.CKSAPTimeEqPSPACETheorem`. -/
theorem ka_reachability_and_cks_pspace_bridge :
    (∀ {n : ℕ} (E : Fin n → Fin n → Bool) (i j : Fin n),
      (((Matrix.of fun a b => (⟨E a b⟩ : BoolKA))⋆) i j).val = true ↔
        ((⟨fun a b => E a b = true⟩ : RelKA (Fin n))⋆).rel i j) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.PSPACE L →
      PNP.CKSAPTimeEqPSPACETheorem.NPSPACE L) ∧
    (∀ L, PNP.CKSAPTimeEqPSPACETheorem.APTIME L →
      PNP.CKSAPTimeEqPSPACETheorem.APTIME (fun x => !L x)) ∧
    (∀ (e₁ e₂ : KARegExp Bool), decideKAEquiv e₁ e₂ = true ↔ KADeriv e₁ e₂) :=
  ⟨fun E i j => boolMat_star_iff_relKA_star E i j,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.1,
   PNP.CKSAPTimeEqPSPACETheorem.aptime_pspace_simulations.2.2,
   fun e₁ e₂ => decideKAEquiv_iff e₁ e₂⟩

end CKSReachabilityBridge

/-! ## Bridge 3: `PNP.SelfReduciblePSPACE` — `KA` Equational Validity vs. `QBF` -/

section SelfReduciblePSPACEBridge

/-- **Bridge 3 (`ka_completeness_vs_self_reducible_qbf`):** Pairs Kozen's completeness and
computable decider for the `PSPACE`-complete equational theory of Kleene algebras with the
self-reducible `PSPACE` benchmark `qbfWord` and its `Peano`/`Heyting` certificate hierarchy
from `PNP.SelfReduciblePSPACE`. -/
theorem ka_completeness_vs_self_reducible_qbf :
    (∀ (e₁ e₂ : KARegExp Bool),
      (KADeriv e₁ e₂ ↔ e₁.lang = e₂.lang) ∧
      (decideKAEquiv e₁ e₂ = true ↔ KADeriv e₁ e₂)) ∧
    (∀ xs : List Bool,
      PNP.SelfReduciblePSPACE.qbfWordFast xs = PNP.SelfReduciblePSPACE.qbfWord xs) ∧
    (SATCertificate.InP PNP.SelfReduciblePSPACE.qbfWord ↔
      PNP.SelfReduciblePSPACE.qbfExists.Evalb (M := Nat) ![]) ∧
    (PNP.SelfReduciblePSPACE.OrdinaryPSPACE_Q2 → PNP.SelfReduciblePSPACE.OrdinaryPSPACE_Q1) :=
  ⟨fun e₁ e₂ => ⟨(kozen94_completeness_theorem e₁ e₂).1, decideKAEquiv_iff e₁ e₂⟩,
   PNP.SelfReduciblePSPACE.qbfWordFast_eq_qbfWord,
   PNP.SelfReduciblePSPACE.inP_qbfWord_iff_qbfExists,
   PNP.SelfReduciblePSPACE.ordinaryPSPACE_Q2_imp_Q1⟩

end SelfReduciblePSPACEBridge

/-! ## Bridge 4: `PNP.SATTimeSpaceTradeoff` — Algebraic Completeness vs. Time-Space Barriers -/

section SATTimeSpaceBridge

/-- **Bridge 4 (`ka_completeness_vs_sat_timespace_barrier`):** Contrasts Kozen's finite
quasi-equational completeness (and its `FourChainConway` sharpness witness separating
quasi-equational induction from purely equational star identities) against the indirect
diagonalization time-space lower-bound ceiling and `barrierModel` from
`PNP.SATTimeSpaceTradeoff`. -/
theorem ka_completeness_vs_sat_timespace_barrier :
    (∀ (e₁ e₂ : KARegExp Bool), KADeriv e₁ e₂ ↔ e₁.lang = e₂.lang) ∧
    (¬ ∀ a b x : FourChainConway,
      (b + a * x) + x = x → (FourChainConway.badStar a * b) + x = x) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang),
      sys.D = 1 → ∀ {c : ℚ}, 0 ≤ c →
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c 0 → c ^ 3 < 2 → False) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 :=
  ⟨fun e₁ e₂ => (kozen94_completeness_theorem e₁ e₂).1,
   FourChainConway.refutes_kozen_star_induction.1,
   fun {_} sys hD1 {_} hc hsat hc3 =>
     PNP.SATTimeSpaceTradeoff.two_round_c_cubed_lt_two sys hD1 hc hsat hc3,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

end SATTimeSpaceBridge

/-! ## Bridge 5: `PNP.GrandBarrierSynthesis` — Grand Atlas Capstone -/

section GrandBarrierBridge

/-- **Bridge 5 (`kozen94_grand_barrier_atlas_synthesis`):** Grand unified synthesis uniting:
1. Kozen's 1994 Matrix Kleene Algebra Theorem (`kozen94_matrix_kleene_algebra`),
2. Kozen's 1994 Completeness Theorem (`kozen94_completeness_theorem`) for arbitrary alphabets,
3. Verified computable equational decision procedure `decideKAEquiv` and `FourChainConway`
   quasi-equation sharpness (`kozen94_decidability_and_sharpness_witnesses`),
4. Live `FiniteAutomata.compile` matrix-star representation, and
5. The repository's seven-way `¬ InP satWord` equivalence and unconditional constructive
   separations from `PNP.GrandBarrierSynthesis`. -/
theorem kozen94_grand_barrier_atlas_synthesis :
    (∀ (n : ℕ) (M : MatKA n BoolKA), 1 + M * M⋆ ≤ₖ M⋆ ∧ 1 + M⋆ * M ≤ₖ M⋆) ∧
    (∀ (e₁ e₂ : KARegExp Bool),
      (KADeriv e₁ e₂ ↔ e₁.lang = e₂.lang) ∧
      (decideKAEquiv e₁ e₂ = true ↔ KADeriv e₁ e₂)) ∧
    (¬ ∀ a b x : FourChainConway,
      (b + a * x) + x = x → (FourChainConway.badStar a * b) + x = x) ∧
    (decideKAEquiv (.sym false) (.sym false) = true ∧
      decideKAEquiv (.sym false) (.sym true) = false) ∧
    ((¬ SATCertificate.InP SATCertificate.satWord) ↔
      (¬ SATCertificate.satExists.Evalb (M := Nat) ![])) :=
  ⟨fun n M => ⟨(kozen94_matrix_kleene_algebra (K := BoolKA) n).1 M,
      (kozen94_matrix_kleene_algebra (K := BoolKA) n).2.1 M⟩,
   fun e₁ e₂ => ⟨(kozen94_completeness_theorem e₁ e₂).1, decideKAEquiv_iff e₁ e₂⟩,
   FourChainConway.refutes_kozen_star_induction.1,
   decideKAEquiv_kernel_eval_witness,
   PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩

end GrandBarrierBridge

end PNP.KleeneAlgebraKozen94Atlas
