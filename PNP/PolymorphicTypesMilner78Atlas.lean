/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Milner78TypeSystemAndSubstCore
import PNP.Milner78AlgorithmWAndUnifyCore
import PNP.Milner78PrincipalTypeAndBlowupTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Polymorphic Type Inference and `let`-Polymorphism (Milner 1978 Atlas)

This capstone atlas synthesizes the complete four-module formalization of Robin Milner,
*"A theory of type polymorphism in programming"*, *Journal of Computer and System Sciences*
**17**(3):348–375 (December 1978), `doi:10.1016/0022-0000(78)90014-4`, together with the
Damas–Milner principal type-scheme theorem (1982), the Mairson / Kfoury–Tiuryn–Urzyczyn
doubly-exponential `2^{2^k}` type-size blowup (1990), and five live cross-module bridges across
the repository:

1. **Core ML Type System, Substitution Stability & Semantic Type Soundness
   (`PNP.Milner78TypeSystemAndSubstCore`):**
   - Expressions (`var`, `litBool`, `litInt`, `lam`, `app`, `letIn`, `pair`, `fst`, `snd`),
     monotypes (`tVar`, `tBase`, `tArr`, `tProd`), and capture-free locally nameless polymorphic
     type schemes (`TypeScheme`).
   - Declarative Hindley–Milner typing (`HMHasType`), generalization strengthening
     (`hmHasType_env_more_general`), full substitution stability (`hmHasType_subst`), weakening
     (`hmHasType_weaken`), polymorphic term substitution (`hmHasType_term_subst`), and Milner's
     call-by-value semantic type soundness *"Well-typed programs cannot go wrong"*
     (`milner78_type_soundness`).
2. **Robinson Unification (`MGU`) & Milner's Algorithm `W`
   (`PNP.Milner78AlgorithmWAndUnifyCore`):**
   - Self-contained primitive-recursive Robinson unification `hmUnify` with occurs-check, proving
     soundness, completeness, idempotence, universal most-general unifier (`compSubst U S = U`),
     and variable-support confinement (`hmUnify_mgu`).
   - Computable Algorithm `W` (`algoW`) with fresh-variable threading (`algoW_fresh`),
     unconditional soundness (`milner78_algoW_sound`), and completeness & principality
     (`milner78_algoW_complete_principal`, `milner78_algoW_principal_env`).
3. **Damas–Milner Principal Type Theorem, Decidability, `2^{2^k}` Blowup & STLC Sharpness
   (`PNP.Milner78PrincipalTypeAndBlowupTheorem`):**
   - Existence and uniqueness (up to `SchemeEquiv`) of principal type schemes and decidability
     of Hindley–Milner typability (`milner78_principal_type_and_decidability`).
   - Linear-size `7 * k + 6` nested-`let` family `letBlowup k` forcing every valid type (and
     Algorithm `W`'s principal type) to have node size `≥ 2 ^ (2 ^ k)`
     (`milner78_let_polymorphism_doubly_exp_type_size`).
   - Strict expressiveness separation between `let`-polymorphic Hindley–Milner and monomorphic
     `STLC` (`hm_strictly_more_expressive_than_stlc`), plus nine kernel-verified `rfl` traces of
     `algoW` (`milner78_algoW_kernel_traces`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles bounded `letBlowup` AST-size witnesses into
     exact finite automata via `FiniteAutomata.compile` and proves that the unary language of
     doubly-exponential principal type sizes `doublyExpTypeSizeLang` is **non-regular**
     (`doublyExpTypeSizeLang_not_regular`, `bridge_finite_automata_hm_witness_dfa`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Contrasts decidable rank-1 Hindley–Milner type
     inference (`hmTypableClosed_iff`) against primitive-recursive Peano proof verification
     (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`) where provability (like System F
     type inference) is undecidable (`bridge_peano_proof_checker_vs_hm_inference`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Pairs the `2 ^ (2 ^ k)` principal type-size
     blowup of `let`-polymorphism against the Chandra–Kozen–Stockmeyer alternating complexity
     hierarchy (`aptime_pspace_simulations`, `qbfATM_eval`) (`bridge_cks_hierarchy_vs_hm_blowup`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Contrasts syntax-directed compositional inference
     (`algoW`) and STLC-vs-HM expressiveness against `PSPACE`-complete `TQBF` local-test
     self-reducibility (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`)
     (`bridge_self_reducible_pspace_vs_hm`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete Milner (1978) development
     with the repository's unconditional constructive complexity separations and consistency-
     conditional four-barrier synthesis (`milner_1978_grand_atlas_synthesis`,
     `milner_1978_four_barrier_bridge`).

## Prior Art & Honest Scope Disclosure

- **Mechanized Prior Art:** Hindley–Milner type inference and Algorithm `W` have celebrated prior
  mechanizations in Isabelle/HOL by Wolfgang Naraschewski and Tobias Nipkow (*Type Inference
  Verified: Algorithm W in Isabelle/HOL*, *J. Automated Reasoning* 23(3–4):299–318, 1999) and in
  Coq by Catherine Dubois and Valérie Ménissier-Morain (*Certification of a Type Inference Tool
  for ML: Damas–Milner within Coq*, *J. Automated Reasoning* 23(3–4):319–346, 1999). Our locally
  nameless `SchemeBody` separation of free (`fVar`) and generic bound (`bVar`) type variables is
  directly inspired by Naraschewski and Nipkow's representation. General finite-set and list
  infrastructure is drawn from Mathlib.
- **Scope Notes:** We formalize pure functional Core ML (`var`, `litBool`, `litInt`, `lam`, `app`,
  `letIn`, `pair`, `fst`, `snd`) without mutable references (hence without Wright's value
  restriction). Theorem `milner78_let_polymorphism_doubly_exp_type_size` proves an unconditional
  `2 ^ (2 ^ k)` syntactic lower bound on every valid monotype (and Algorithm `W`'s principal type)
  of `letBlowup k`, directly explaining the doubly-exponential size blowup of explicit type
  representation; a full Turing-machine reduction establishing `DEXPTIME`-completeness of ML
  typability (Mairson 1990; Kfoury–Tiuryn–Urzyczyn 1990) is not mechanized here.

## References

- R. Milner, *A theory of type polymorphism in programming*, *J. Comput. System Sci.*
  17(3):348–375, 1978, `doi:10.1016/0022-0000(78)90014-4`.
- L. Damas and R. Milner, *Principal type-schemes for functional programs*, POPL 1982, 207–212.
- J. A. Robinson, *A machine-oriented logic based on the resolution principle*, *J. ACM*
  12(1):23–41, 1965.
- H. G. Mairson, *Deciding ML typability is complete for deterministic exponential time*,
  POPL 1990, 382–401.
- A. J. Kfoury, J. Tiuryn, and P. Urzyczyn, *ML typability is DEXPTIME-complete*,
  CAAP 1990, LNCS 431, 206–220.
- W. Naraschewski and T. Nipkow, *Type Inference Verified: Algorithm W in Isabelle/HOL*,
  *J. Automated Reasoning* 23(3–4):299–318, 1999.
- C. Dubois and V. Ménissier-Morain, *Certification of a Type Inference Tool for ML: Damas–Milner
  within Coq*, *J. Automated Reasoning* 23(3–4):319–346, 1999.
-/

namespace PNP.PolymorphicTypesMilner78Atlas

open PNP.Milner78TypeSystemAndSubstCore
open PNP.Milner78AlgorithmWAndUnifyCore
open PNP.Milner78PrincipalTypeAndBlowupTheorem
open PNP.FiniteAutomata (compile compile_accepts decideWord decideWord_iff)
open PNP.ComputablePeanoProof (checkProofPeanoNat checkProofPeanoNat_primrec
  primrecPred_proof_peano primrecRel_proof_peano)
open PNP.CKSAPTimeEqPSPACETheorem (APTIME PSPACE NPSPACE aptime_pspace_simulations
  qbfATM qbfATM_eval)
open PNP.SelfReduciblePSPACE (evalQBF qbfLocalTest passesQBFLocalTests_iff_correct
  encodeQBF decodeQBF decodeQBF_encodeQBF)
open PNP.GrandBarrierSynthesis (unconditional_constructive_separations_choice_free
  four_barrier_and_escape_route_synthesis)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Witness DFAs & Non-Regularity of `2^{2^k}`) -/

/-- Unary language of doubly-exponential principal type leaf counts `{ 1^{2^{2^k}} | k ∈ ℕ }`
matching `monoLeaves (iterPair k (tVar 0)) = 2 ^ (2 ^ k)`. -/
def doublyExpTypeSizeLang : Language Bool :=
  { w | ∃ k : ℕ, w = List.replicate (2 ^ (2 ^ k)) true }

/-- Helper: `n < 2 ^ n` for all `n : ℕ`. -/
private theorem lt_two_pow_self (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ]
    omega

/-- The unary language `doublyExpTypeSizeLang` of doubly-exponential `letBlowup` principal
type sizes is non-regular: no finite-state `DFA Bool Q` accepts it. -/
theorem doublyExpTypeSizeLang_not_regular :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = doublyExpTypeSizeLang := by
  rintro ⟨Q, _, D, hacc⟩
  let q := Fintype.card Q
  let f : Fin (q + 1) → Q := fun i => D.eval (List.replicate i.val true)
  have hcard : Fintype.card Q < Fintype.card (Fin (q + 1)) := by simp [q]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hord : ∃ a b : ℕ, a < b ∧ b ≤ q ∧
      D.eval (List.replicate a true) = D.eval (List.replicate b true) := by
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact ⟨i.val, j.val, hlt, Nat.lt_succ_iff.mp j.isLt, hfeq⟩
    · exact absurd (Fin.ext heq) hij
    · exact ⟨j.val, i.val, hgt, Nat.lt_succ_iff.mp i.isLt, hfeq.symm⟩
  obtain ⟨a, b, hab, hbq, heval_ab⟩ := hord
  let p := b - a
  have hp_pos : 1 ≤ p := by omega
  have hp_le_q : p ≤ q := by omega
  let k := q + 1
  have hq_lt_pow : q < 2 ^ (2 ^ k) := by
    have h1 : k < 2 ^ k := lt_two_pow_self k
    have h2 : 2 ^ k < 2 ^ (2 ^ k) := lt_two_pow_self (2 ^ k)
    omega
  have ha_le : a ≤ 2 ^ (2 ^ k) := by omega
  have hw_mem : List.replicate (2 ^ (2 ^ k)) true ∈ D.accepts := by
    rw [hacc]
    exact ⟨k, rfl⟩
  have hsplit1 : List.replicate (2 ^ (2 ^ k)) true =
      List.replicate a true ++ List.replicate (2 ^ (2 ^ k) - a) true := by
    rw [← List.replicate_add, Nat.add_sub_of_le ha_le]
  have hsplit2 : List.replicate (2 ^ (2 ^ k) + p) true =
      List.replicate b true ++ List.replicate (2 ^ (2 ^ k) - a) true := by
    rw [← List.replicate_add]
    congr 1
    omega
  have heval_eq :
      D.eval (List.replicate (2 ^ (2 ^ k) + p) true) =
        D.eval (List.replicate (2 ^ (2 ^ k)) true) := by
    rw [hsplit2, hsplit1]
    change D.evalFrom D.start (List.replicate b true ++ List.replicate (2 ^ (2 ^ k) - a) true) =
      D.evalFrom D.start (List.replicate a true ++ List.replicate (2 ^ (2 ^ k) - a) true)
    rw [D.evalFrom_of_append, D.evalFrom_of_append]
    change D.evalFrom (D.eval (List.replicate b true)) _ =
      D.evalFrom (D.eval (List.replicate a true)) _
    rw [heval_ab]
  have hpump_mem : List.replicate (2 ^ (2 ^ k) + p) true ∈ D.accepts := by
    change D.eval (List.replicate (2 ^ (2 ^ k) + p) true) ∈ D.accept
    rw [heval_eq]
    exact hw_mem
  rw [hacc] at hpump_mem
  rcases hpump_mem with ⟨m, hm⟩
  have hlen := congrArg List.length hm
  simp only [List.length_replicate] at hlen
  have hpow_gt : 2 ^ (2 ^ k) < 2 ^ (2 ^ m) := by omega
  have hexp_gt : 2 ^ k < 2 ^ m := by
    by_contra hle
    have hle' : 2 ^ m ≤ 2 ^ k := Nat.not_lt.mp hle
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hle'
    omega
  have hkm : k + 1 ≤ m := by
    by_contra hlt
    have hle : m ≤ k := by omega
    have := Nat.pow_le_pow_right (by omega : 0 < 2) hle
    omega
  have hexp_ge : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega : 0 < 2) hkm
  have hpow_ge : 2 ^ (2 ^ (k + 1)) ≤ 2 ^ (2 ^ m) :=
    Nat.pow_le_pow_right (by omega : 0 < 2) hexp_ge
  have hsq : 2 ^ (2 ^ (k + 1)) = 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
    rw [← Nat.pow_add]
    congr 1
    rw [Nat.pow_succ]
    omega
  have hge2 : 2 ≤ 2 ^ (2 ^ k) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by omega) this
  have hdouble : 2 ^ (2 ^ k) + 2 ^ (2 ^ k) ≤ 2 ^ (2 ^ k) * 2 ^ (2 ^ k) := by
    have h := Nat.mul_le_mul_left (2 ^ (2 ^ k)) hge2
    omega
  omega

/-- Finite list of unary AST-size witnesses `[1^{exprSize (letBlowup 0)}, ...,
1^{exprSize (letBlowup (N-1))}]`. -/
def blowupASTSizeWitnesses (N : ℕ) : List (List Bool) :=
  (List.range N).map (fun k => List.replicate (exprSize (letBlowup k)) true)

/-- **Bridge 1 (`bridge_finite_automata_hm_witness_dfa`):**
Unites exact finite-automaton compilation of bounded `letBlowup` AST-size witnesses via
`FiniteAutomata.compile` / `FiniteAutomata.decideWord` with the non-regularity of the unbounded
doubly-exponential principal type-size language `doublyExpTypeSizeLang`. -/
theorem bridge_finite_automata_hm_witness_dfa (N : ℕ) :
    (∀ input : List Bool,
      input ∈ (compile (blowupASTSizeWitnesses N)).accepts ↔
        input ∈ blowupASTSizeWitnesses N) ∧
    (∀ input : List Bool,
      decideWord (blowupASTSizeWitnesses N) input = true ↔
        input ∈ blowupASTSizeWitnesses N) ∧
    (∀ k : ℕ, monoLeaves (iterPair k (.tVar 0)) = 2 ^ (2 ^ k)) ∧
    (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = doublyExpTypeSizeLang) :=
  ⟨compile_accepts (blowupASTSizeWitnesses N),
   decideWord_iff (blowupASTSizeWitnesses N),
   fun k => by simp [monoLeaves_iterPair, monoLeaves],
   doublyExpTypeSizeLang_not_regular⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (Decidable ML Inference vs. PA Proofs) -/

/-- **Bridge 2 (`bridge_peano_proof_checker_vs_hm_inference`):**
Contrasts decidable rank-1 Hindley–Milner type inference (`hmTypableClosed_iff` and
`milner78_principal_type_and_decidability`) against primitive-recursive Peano arithmetic proof
checking (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`, `primrecRel_proof_peano`). -/
theorem bridge_peano_proof_checker_vs_hm_inference :
    (∀ e : Expr, (∃ τ, HMHasType [] e τ) ↔ hmTypableClosed e = true) ∧
    (∀ e : Expr, (∃ τ, HMHasType [] e τ) →
      ∃ σ : TypeScheme,
        algoWPrincipalScheme e = some σ ∧
        IsPrincipalSchemeClosed e σ ∧
        ∀ σ', IsPrincipalSchemeClosed e σ' → SchemeEquiv σ σ') ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat => Bootstrapping.Proof Peano p.1 p.2) ∧
    PrimrecRel (Bootstrapping.Proof (V := Nat) Peano) :=
  ⟨milner78_principal_type_and_decidability.1,
   milner78_principal_type_and_decidability.2.1,
   checkProofPeanoNat_primrec,
   primrecPred_proof_peano,
   primrecRel_proof_peano⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (`2^{2^k}` Blowup vs. CKS Hierarchy) -/

/-- **Bridge 3 (`bridge_cks_hierarchy_vs_hm_blowup`):**
Pairs the doubly-exponential `2 ^ (2 ^ k)` principal type-size blowup of linear-size `letBlowup k`
and `hmTypableClosed` decidability with the Chandra–Kozen–Stockmeyer `APTIME = PSPACE`
alternating simulation hierarchy (`aptime_pspace_simulations`, `qbfATM_eval`). -/
theorem bridge_cks_hierarchy_vs_hm_blowup :
    (∀ k : ℕ,
      exprSize (letBlowup k) = 7 * k + 6 ∧
      (∀ τ : MonoType, HMHasType [] (letBlowup k) τ → 2 ^ (2 ^ k) ≤ monoSize τ)) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      qbfATM.eval qs.length ⟨qs, f⟩ = evalQBF qs f) :=
  ⟨fun k => ⟨(milner78_let_polymorphism_doubly_exp_type_size k).1,
     (milner78_let_polymorphism_doubly_exp_type_size k).2.2⟩,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2,
   qbfATM_eval⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Algorithm `W` vs. `TQBF` Self-Reducibility) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_vs_hm`):**
Pairs Milner's syntax-directed compositional type inference (`milner78_algoW_sound`,
`milner78_algoW_complete_principal`) and strict STLC-vs-HM expressiveness separation against
`PSPACE`-complete `TQBF` local-test self-reducibility (`passesQBFLocalTests_iff_correct`,
`decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_vs_hm :
    (∀ {n n' : ℕ} {Γ : TypeEnv} {e : Expr} {S : TSubst} {τ : MonoType},
      algoW n Γ e = some (S, τ, n') → HMHasType (applyEnv S Γ) e τ) ∧
    (HMHasType [] letIdPolyExpr (.tProd (.tBase .bool) (.tBase .int)) ∧
      (¬ ∃ τ, STLCHasType [] letIdPolyExpr τ) ∧
      (¬ ∃ τ, HMHasType [] lamIdMonoExpr τ)) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun hW => milner78_algoW_sound hW,
   ⟨hm_strictly_more_expressive_than_stlc.2.1,
    hm_strictly_more_expressive_than_stlc.2.2.1,
    hm_strictly_more_expressive_than_stlc.2.2.2.2.1⟩,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`milner_1978_grand_atlas_synthesis`):**
Unites all flagship theorems of the Milner (1978) / Damas–Milner (1982) / Mairson–KTU (1990)
polymorphic type-inference formalization with non-regularity of doubly-exponential type sizes and
the repository's unconditional constructive complexity separations. -/
theorem milner_1978_grand_atlas_synthesis :
    -- (1) Milner's Semantic Type Soundness ("Well-Typed Programs Cannot Go Wrong"):
    ((∀ {e e' : Expr} {τ : MonoType},
        HMHasType [] e τ → StepStar e e' → ¬ IsStuck e') ∧
      (IsStuck (.app (.litBool true) (.litInt 0)) ∧
        ¬ ∃ τ, HMHasType [] (.app (.litBool true) (.litInt 0)) τ)) ∧
    -- (2) Robinson MGU Unification + Algorithm `W` Soundness & Completeness/Principality:
    ((∀ τ₁ τ₂ : MonoType,
        (∀ S, hmUnify τ₁ τ₂ = some S →
          applySubst S τ₁ = applySubst S τ₂ ∧ IsIdempotentSubst S ∧
          ∀ U, applySubst U τ₁ = applySubst U τ₂ → compSubst U S = U) ∧
        (∀ U, applySubst U τ₁ = applySubst U τ₂ → ∃ S, hmUnify τ₁ τ₂ = some S)) ∧
      (∀ {n n' : ℕ} {Γ : TypeEnv} {e : Expr} {S : TSubst} {τ : MonoType},
        algoW n Γ e = some (S, τ, n') → HMHasType (applyEnv S Γ) e τ)) ∧
    -- (3) Damas–Milner Principal Type Theorem & Decidability of Closed ML Typability:
    ((∀ e : Expr, (∃ τ, HMHasType [] e τ) ↔ hmTypableClosed e = true) ∧
      (∀ e : Expr, (∃ τ, HMHasType [] e τ) →
        ∃ σ : TypeScheme,
          algoWPrincipalScheme e = some σ ∧
          IsPrincipalSchemeClosed e σ ∧
          ∀ σ', IsPrincipalSchemeClosed e σ' → SchemeEquiv σ σ')) ∧
    -- (4) Doubly-Exponential `2^{2^k}` Blowup, STLC Sharpness, Kernel Traces & Non-Regularity:
    ((∀ k : ℕ,
        exprSize (letBlowup k) = 7 * k + 6 ∧
        (∀ τ : MonoType, HMHasType [] (letBlowup k) τ → 2 ^ (2 ^ k) ≤ monoSize τ)) ∧
      (HMHasType [] letIdPolyExpr (.tProd (.tBase .bool) (.tBase .int)) ∧
        ¬ ∃ τ, STLCHasType [] letIdPolyExpr τ) ∧
      (¬ ∃ τ, HMHasType [] selfAppExpr τ) ∧
      (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = doublyExpTypeSizeLang)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` constructive core (`diagonalHardLang ∉ P/poly`):
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun ht hs => milner78_type_soundness ht hs, stuck_app_bool_not_typable⟩,
   ⟨fun τ₁ τ₂ =>
      let h := hmUnify_mgu τ₁ τ₂
      ⟨fun S hS =>
        let r := h.1 S hS
        ⟨r.1, r.2.1, r.2.2.2⟩, h.2⟩,
    fun hW => milner78_algoW_sound hW⟩,
   ⟨milner78_principal_type_and_decidability.1, milner78_principal_type_and_decidability.2.1⟩,
   ⟨fun k => ⟨(milner78_let_polymorphism_doubly_exp_type_size k).1,
      (milner78_let_polymorphism_doubly_exp_type_size k).2.2⟩,
    ⟨letIdPolyExpr_hm_typable, letIdPolyExpr_not_stlc_typable⟩,
    selfAppExpr_not_hm_typable,
    doublyExpTypeSizeLang_not_regular⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`milner_1978_four_barrier_bridge`):**
Pairs Milner's semantic type soundness, Damas–Milner decidability, and `2^{2^k}` type-size blowup
with the repository's four-barrier synthesis (`four_barrier_and_escape_route_synthesis`). -/
theorem milner_1978_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ {e e' : Expr} {τ : MonoType}, HMHasType [] e τ → StepStar e e' → ¬ IsStuck e') ∧
    (∀ e : Expr, (∃ τ, HMHasType [] e τ) ↔ hmTypableClosed e = true) ∧
    (∀ k : ℕ, ∀ τ : MonoType, HMHasType [] (letBlowup k) τ → 2 ^ (2 ^ k) ≤ monoSize τ) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) :=
  ⟨fun ht hs => milner78_type_soundness ht hs,
   hmTypableClosed_iff,
   fun k => (milner78_let_polymorphism_doubly_exp_type_size k).2.2,
   four_barrier_and_escape_route_synthesis.1.1.1⟩

end PNP.PolymorphicTypesMilner78Atlas
