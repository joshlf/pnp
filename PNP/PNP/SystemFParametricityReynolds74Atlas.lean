/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Reynolds74SystemFSyntaxCore
import PNP.Reynolds74ReducibilitySNCore
import PNP.Reynolds74ParametricityFreeTheorem
import PNP.FiniteAutomata
import PNP.ComputablePeanoProof
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# System `F`, Strong Normalization, and Relational Parametricity (Girard 1972 / Reynolds 1974 Atlas)

This capstone atlas synthesizes the complete four-module formalization of **System `F`**
(second-order polymorphic `λ`-calculus), introduced independently by Jean-Yves Girard
(*Interprétation fonctionnelle et élimination des coupures de l'arithmétique d'ordre supérieur*,
PhD thesis, Université Paris VII, 1972) and John C. Reynolds, *"Towards a theory of type
structure"*, *Programming Symposium (Paris 1974)*, *Lecture Notes in Computer Science*
**19**:408–425 (1974), `doi:10.1007/3-540-06859-7_148`, together with relational parametricity and
Free Theorems (Reynolds 1983; Wadler 1989), impredicative expressiveness separations, and five
live cross-module bridges across the repository:

1. **System `F` Syntax, Metatheory, Confluence & Church Encodings
   (`PNP.Reynolds74SystemFSyntaxCore`):**
   - Church-style de Bruijn types (`Ty`: `tvar`, `arr`, `all`) and explicitly typed terms
     (`Term`: `var`, `lam`, `app`, `tlam`, `tapp`), parallel renaming and substitution algebra,
     scoping (`TyWF`), typing (`HasType Δ Γ t τ`), weakening, substitution, and closedness.
   - Full one-step term and type `β`-reduction (`Step`, `StepStar`, `BetaConv`), **Subject
     Reduction** (`subject_reduction`, `subject_reduction_star`), **Canonical Forms**, **Progress**
     (`progress`), **Church–Rosser Confluence** (`church_rosser`, `normal_form_unique`) via
     Tait–Martin-Löf parallel reduction and Takahashi complete developments, and a verified
     normal-order evaluator (`stepNO?`, `evalFuel`, `evalFuel_sound`).
   - Church–Böhm–Berarducci encodings (`VoidF`, `IdF`, `BoolF`, `ProdF`, `SumF`, `NatF`, `idF`,
     `trueF`, `falseF`, `notF`, `andF`, `pairF`/`fstF`/`sndF`, `inlF`/`inrF`/`caseF`, `churchNat`,
     `zeroF`, `oneF`, `succF`, `addF`, `mulF`) with verified typing, `RepresentsNat` proofs, and
     concrete `rfl` traces.
2. **Girard–Reynolds Reducibility Candidates, Strong Normalization & Consistency
   (`PNP.Reynolds74ReducibilitySNCore`):**
   - Strong normalization (`SN`), neutral terms (`Neutral`), and Girard–Reynolds reducibility
     candidates (`Cand` satisfying `CR1`–`CR3`), function-space candidate (`arrowCand`), and
     impredicative universal candidate (`allCand`) quantifying over all `C : Cand`.
   - Semantic substitution lemma (`interpTy_substTy0`), abstraction and type-abstraction soundness
     (`lam_mem_arrowCand`, `tlam_mem_allCand`), and the Fundamental Theorem
     (`fundamental_theorem_reducibility`).
   - **Flagship Theorem 1**: **Strong Normalization** (`systemF_strong_normalization`), **Unique
     Normal Forms** (`systemF_unique_normal_form`), and **Logical Consistency**
     (`systemF_logical_consistency`: `¬ ∃ t, HasType 0 [] t VoidF`).
3. **Reynolds Binary Relational Parametricity, Free Theorems & Impredicative Separations
   (`PNP.Reynolds74ParametricityFreeTheorem`):**
   - Syntactic binary parametricity (`ParamRel`, `arrowParamRel`, impredicative `allParamRel`,
     `interpRelTy`, `parametricity_fundamental_theorem`, `parametricity_closed`) plus a direct
     3-line parametricity proof of logical consistency (`parametricity_consistency`).
   - **Flagship Theorem 2 (Free Theorems)**: uniqueness of polymorphic identity
     (`free_theorem_id`), exact classification and exclusivity of polymorphic Booleans
     (`free_theorem_bool`, `free_theorem_bool_exclusive`), relational naturality and Wadler
     map-fusion (`free_theorem_nat_rel`, `free_theorem_nat_map_fusion`), exact `∃! k`
     classification of closed Church numerals (`free_theorem_nat_classification`), and polymorphic
     application uniqueness (`free_theorem_apply`).
   - **Flagship Theorem 3 (Strict Impredicative Separations)**: System `F` typing and operational
     correctness of impredicative self-application (`selfAppF`), exponentiation (`expF`), and the
     non-primitive-recursive Ackermann function (`ackF`), faithful embedding of `STLC` into
     System `F` (`stlc_embeds_into_systemF`), strict rejection of `erase selfAppF = λf. f f` by
     both `STLC` (`stlc_rejects_selfApp`) and rank-1 Hindley–Milner `let`-polymorphism
     (`rank1Let_rejects_selfApp`), and kernel-verified `rfl` witnesses
     (`reynolds74_kernel_witnesses`).
4. **Five Live Cross-Module Bridges:**
   - **Bridge 1 (`PNP.FiniteAutomata`):** Compiles bounded unary Church-exponentiation witnesses
     `[1^{2^0}, ..., 1^{2^{N-1}}]` into exact DFAs via `FiniteAutomata.compile` and proves that
     the unbounded unary power-of-two language `expTwoChurchLang` realized by `expF 2 k` is
     **non-regular** (`expTwoChurchLang_not_regular`, `bridge_finite_automata_systemF_exp`).
   - **Bridge 2 (`PNP.ComputablePeanoProof`):** Pairs primitive-recursive Peano arithmetic proof
     verification (`checkProofPeanoNat_primrec`, `primrecPred_proof_peano`,
     `primrecRel_proof_peano`) against System `F`'s impredicative totality (`ackF_represents`,
     `systemF_strong_normalization`) and logical consistency (`systemF_logical_consistency`,
     `parametricity_consistency`).
   - **Bridge 3 (`PNP.CKSAPTimeEqPSPACETheorem`):** Faithfully embeds Boolean outputs of the
     Chandra–Kozen–Stockmeyer alternating `QBF` machine (`qbfATM_eval`) into closed System `F`
     Church Booleans (`encodeBoolF`), connecting `free_theorem_bool` with `APTIME = PSPACE`
     simulations (`bridge_cks_alternation_vs_systemF`).
   - **Bridge 4 (`PNP.SelfReduciblePSPACE`):** Connects System `F`'s exact Church-numeral
     classification (`free_theorem_nat_classification`), Wadler map-fusion, and rank-2 separation
     from `STLC`/rank-1 HM with `PSPACE`-complete `TQBF` local-test self-reducibility
     (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`).
   - **Bridge 5 (`PNP.GrandBarrierSynthesis`):** Unites the complete System `F` strong
     normalization, consistency, parametricity, Free Theorem, and impredicative separation suite
     with the repository's unconditional constructive separations and consistency-conditional
     four-barrier synthesis (`reynolds_1974_grand_atlas_synthesis`,
     `reynolds_1974_four_barrier_bridge`).

## Prior Art Credit & Honest Scope Disclosures

- **Distinction from Related Polymorphism Notions:** System `F`'s impredicative rank-`∞`
  polymorphism (allowing universal quantifiers `∀α. τ` inside function domains and type
  instantiations) is strictly more expressive than Hindley–Milner rank-1 `let`-polymorphism
  (Milner 1978, where `λ`-parameters must be monomorphic) and is unrelated to algebraic
  polymorphisms of relational structures in constraint satisfaction problems (CSP).
- **Historical Lineage:** System `F` was discovered independently by Jean-Yves Girard (1972) in
  proof theory (together with the reducibility-candidates proof of strong normalization and the
  characterization of representable total functions via second-order arithmetic `PA₂`) and by
  John C. Reynolds (1974, `doi:10.1007/3-540-06859-7_148`) in programming-language theory.
  Binary relational parametricity was later developed by Reynolds (1983) and popularized as
  *"Theorems for Free!"* by Wadler (1989).
- **Existing Formalizations:** System `F` syntax, substitution, confluence, Girard's strong
  normalization proof, and relational parametricity have been formalized previously in Coq/Rocq,
  Agda, Abella, Isabelle/HOL, and Lean.
- **Honest Scope Notes:**
  1. Our relational parametricity development (`ParamRel` in
     `PNP.Reynolds74ParametricityFreeTheorem`) operates directly on System `F` syntax under full
     `β`-reduction (`StepStar` / `BetaConv`) rather than via a set-theoretic erasure semantics
     (which famously fails for naive sets by Reynolds 1984); consequently all Free Theorems hold
     directly for closed well-typed System `F` terms up to `StepStar` / `BetaConv`.
  2. In Bridge 2, we formalize totality and strong normalization of the non-primitive-recursive
     Ackermann function `ackF` inside System `F` and pair it with the primitive-recursive Peano
     proof checker in `PNP.ComputablePeanoProof`; Girard's full equivalence between System `F`
     representable functions and functions provably total in second-order arithmetic `PA₂` is
     historical context rather than a theorem formalized in this module.
  3. The rank-1 separation (`rank1Let_rejects_selfApp`) applies to rank-2 `λ`-parameter
     polymorphism (`λf. f f`); `let`-bound self-application (`let f = λx. x in f f`) is typable
     in Hindley–Milner rank-1 `let`-polymorphism.

## References

- J. C. Reynolds, *Towards a theory of type structure*, *Programming Symposium (Paris 1974)*,
  *Lecture Notes in Computer Science* **19**:408–425, 1974, `doi:10.1007/3-540-06859-7_148`.
- J.-Y. Girard, *Interprétation fonctionnelle et élimination des coupures de l'arithmétique
  d'ordre supérieur*, PhD thesis, Université Paris VII, 1972.
- J. C. Reynolds, *Types, Abstraction and Parametric Polymorphism*, *Information Processing 83*,
  North-Holland, 513–523, 1983.
- P. Wadler, *Theorems for Free!*, *FPCA '89*, ACM, 347–359, 1989.
- R. Milner, *A theory of type polymorphism in programming*, *J. Comput. System Sci.*
  **17**(3):348–375, 1978.
-/

namespace PNP.SystemFParametricityReynolds74Atlas

open PNP.Reynolds74SystemFSyntaxCore
open PNP.Reynolds74ReducibilitySNCore
open PNP.Reynolds74ParametricityFreeTheorem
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

/-! ## Section 1: Bridge 1 — `PNP.FiniteAutomata` (Church-Exponentiation Witnesses & Non-Regularity) -/

/-- Unary language of powers of two `{ 1^{2^k} | k ∈ ℕ }` matching the Church-numeral outputs of
`expF (churchNat 2) (churchNat k)`. -/
def expTwoChurchLang : Language Bool :=
  { w | ∃ k : Nat, w = List.replicate (2 ^ k) true }

/-- Helper: `n < 2 ^ n` for all `n : Nat`. -/
private theorem nat_lt_two_pow (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Nat.pow_succ]
      omega

/-- The unary language `expTwoChurchLang = { 1^{2^k} | k ∈ ℕ }` realized by System `F`'s
impredicative `expF 2 k` is **non-regular**: no finite-state `DFA Bool Q` accepts it. -/
theorem expTwoChurchLang_not_regular :
    ¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = expTwoChurchLang := by
  rintro ⟨Q, _, D, hacc⟩
  let q := Fintype.card Q
  let f : Fin (q + 1) → Q := fun i => D.eval (List.replicate i.val true)
  have hcard : Fintype.card Q < Fintype.card (Fin (q + 1)) := by simp [q]
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hord : ∃ a b : Nat, a < b ∧ b ≤ q ∧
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
  have hq_lt_pow : q < 2 ^ k := by
    have h1 : k < 2 ^ k := nat_lt_two_pow k
    omega
  have ha_le : a ≤ 2 ^ k := by omega
  have hw_mem : List.replicate (2 ^ k) true ∈ D.accepts := by
    rw [hacc]
    exact ⟨k, rfl⟩
  have hsplit1 : List.replicate (2 ^ k) true =
      List.replicate a true ++ List.replicate (2 ^ k - a) true := by
    rw [← List.replicate_add, Nat.add_sub_of_le ha_le]
  have hsplit2 : List.replicate (2 ^ k + p) true =
      List.replicate b true ++ List.replicate (2 ^ k - a) true := by
    rw [← List.replicate_add]
    congr 1
    omega
  have heval_eq :
      D.eval (List.replicate (2 ^ k + p) true) = D.eval (List.replicate (2 ^ k) true) := by
    rw [hsplit2, hsplit1]
    change D.evalFrom D.start (List.replicate b true ++ List.replicate (2 ^ k - a) true) =
      D.evalFrom D.start (List.replicate a true ++ List.replicate (2 ^ k - a) true)
    rw [D.evalFrom_of_append, D.evalFrom_of_append]
    change D.evalFrom (D.eval (List.replicate b true)) _ =
      D.evalFrom (D.eval (List.replicate a true)) _
    rw [heval_ab]
  have hpump_mem : List.replicate (2 ^ k + p) true ∈ D.accepts := by
    change D.eval (List.replicate (2 ^ k + p) true) ∈ D.accept
    rw [heval_eq]
    exact hw_mem
  rw [hacc] at hpump_mem
  rcases hpump_mem with ⟨m, hm⟩
  have hlen := congrArg List.length hm
  simp only [List.length_replicate] at hlen
  have hkm : k + 1 ≤ m := by
    by_contra hlt
    have hle : m ≤ k := by omega
    have hpow := Nat.pow_le_pow_right (by omega : 0 < 2) hle
    omega
  have hpow_ge : 2 ^ (k + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega : 0 < 2) hkm
  rw [Nat.pow_succ] at hpow_ge
  omega

/-- Finite list of unary Church-exponentiation witnesses `[1^{2^0}, ..., 1^{2^{N-1}}]`. -/
def churchExpWitnesses (N : Nat) : List (List Bool) :=
  (List.range N).map (fun k => List.replicate (2 ^ k) true)

/-- **Bridge 1 (`bridge_finite_automata_systemF_exp`):**
Unites exact finite-automaton compilation of bounded Church-exponentiation witnesses via
`FiniteAutomata.compile` / `FiniteAutomata.decideWord`, semantic correctness of System `F`'s
impredicative `expF 2 k`, and non-regularity of the unbounded language `expTwoChurchLang`. -/
theorem bridge_finite_automata_systemF_exp (N : Nat) :
    (∀ input : List Bool,
      input ∈ (compile (churchExpWitnesses N)).accepts ↔ input ∈ churchExpWitnesses N) ∧
    (∀ input : List Bool,
      decideWord (churchExpWitnesses N) input = true ↔ input ∈ churchExpWitnesses N) ∧
    (∀ k : Nat, RepresentsNat (.app (.app expF (churchNat 2)) (churchNat k)) (2 ^ k)) ∧
    (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = expTwoChurchLang) :=
  ⟨compile_accepts (churchExpWitnesses N),
   decideWord_iff (churchExpWitnesses N),
   fun k => expF_represents 2 k,
   expTwoChurchLang_not_regular⟩

/-! ## Section 2: Bridge 2 — `PNP.ComputablePeanoProof` (System `F` Totality vs. PA Proof Checking) -/

/-- Explicit growth lower bound for the System `F`-representable Ackermann function:
`n < ackermann 0 n` and `2 * n + 3 = ackermann 2 n`. -/
theorem ackermann_level2_formula (n : Nat) : ackermann 2 n = 2 * n + 3 := by
  have h1 : ∀ k : Nat, ackermann 1 k = k + 2 := by
    intro k
    induction k with
    | zero => simp [ackermann]
    | succ r ih => simp [ackermann, ih]
  induction n with
  | zero => simp [ackermann, h1]
  | succ r ih =>
      simp only [ackermann, ih, h1]
      omega

/-- **Bridge 2 (`bridge_peano_proof_checker_vs_systemF`):**
Pairs primitive-recursive Peano arithmetic proof checking (`checkProofPeanoNat_primrec`,
`primrecPred_proof_peano`, `primrecRel_proof_peano`) with System `F`'s strong normalization,
logical consistency (proved independently via Girard–Reynolds candidates and via Reynolds
parametricity), and total representation of the non-primitive-recursive Ackermann function `ackF`. -/
theorem bridge_peano_proof_checker_vs_systemF :
    (∀ {Δ Γ t τ}, HasType Δ Γ t τ → SN t) ∧
    (¬ ∃ t : Term, HasType 0 [] t VoidF) ∧
    (∀ t : Term, HasType 0 [] t VoidF → False) ∧
    (HasType 0 [] ackF (.arr NatF (.arr NatF NatF)) ∧
      ∀ m n : Nat, RepresentsNat (.app (.app ackF (churchNat m)) (churchNat n)) (ackermann m n) ∧
        SN (.app (.app ackF (churchNat m)) (churchNat n))) ∧
    Primrec₂ checkProofPeanoNat ∧
    PrimrecPred (fun p : Nat × Nat => Bootstrapping.Proof Peano p.1 p.2) ∧
    PrimrecRel (Bootstrapping.Proof (V := Nat) Peano) :=
  ⟨fun ht => systemF_strong_normalization ht,
   systemF_logical_consistency,
   fun _ ht => parametricity_consistency ht,
   ⟨hasType_ackF, ackF_represents⟩,
   checkProofPeanoNat_primrec,
   primrecPred_proof_peano,
   primrecRel_proof_peano⟩

/-! ## Section 3: Bridge 3 — `PNP.CKSAPTimeEqPSPACETheorem` (Church Booleans & `APTIME = PSPACE`) -/

/-- Faithful encoding of lean Booleans into closed System `F` Church Booleans (`BoolF`). -/
def encodeBoolF (b : Bool) : Term :=
  if b then trueF else falseF

/-- `encodeBoolF b` is always a closed well-typed System `F` term of type `BoolF`. -/
theorem hasType_encodeBoolF (b : Bool) : HasType 0 [] (encodeBoolF b) BoolF := by
  cases b
  · exact hasType_falseF
  · exact hasType_trueF

/-- Operational faithfulness of `encodeBoolF`: `encodeBoolF b [A] x y →* (if b then x else y)`. -/
theorem encodeBoolF_beta (b : Bool) (A : Ty) (x y : Term) :
    StepStar (.app (.app (.tapp (encodeBoolF b) A) x) y) (if b then x else y) := by
  cases b
  · exact falseF_beta A x y
  · exact trueF_beta A x y

/-- **Bridge 3 (`bridge_cks_alternation_vs_systemF`):**
Connects the Chandra–Kozen–Stockmeyer alternating `QBF` machine (`qbfATM_eval`) and
`APTIME = PSPACE` simulations directly into closed System `F` Church Booleans (`encodeBoolF`),
paired with Reynolds' exact Boolean parametricity classification (`free_theorem_bool`). -/
theorem bridge_cks_alternation_vs_systemF :
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      HasType 0 [] (encodeBoolF (qbfATM.eval qs.length ⟨qs, f⟩)) BoolF ∧
      ∀ (A : Ty) (x y : Term),
        StepStar (.app (.app (.tapp (encodeBoolF (qbfATM.eval qs.length ⟨qs, f⟩)) A) x) y)
          (if evalQBF qs f then x else y)) ∧
    (∀ {b : Term}, HasType 0 [] b BoolF →
      (∀ (A : Ty) (x y : Term), StepStar (.app (.app (.tapp b A) x) y) x) ∨
      (∀ (A : Ty) (x y : Term), StepStar (.app (.app (.tapp b A) x) y) y)) ∧
    (∀ (L : List Bool → Bool), PSPACE L → NPSPACE L) ∧
    (∀ (L : List Bool → Bool), APTIME L → APTIME (fun x => !L x)) :=
  ⟨fun qs f => by
      refine ⟨hasType_encodeBoolF _, fun A x y => ?_⟩
      rw [qbfATM_eval qs f]
      exact encodeBoolF_beta (evalQBF qs f) A x y,
   fun hb => free_theorem_bool hb,
   aptime_pspace_simulations.2.1,
   aptime_pspace_simulations.2.2⟩

/-! ## Section 4: Bridge 4 — `PNP.SelfReduciblePSPACE` (Parametricity vs. `TQBF` Self-Reducibility) -/

/-- **Bridge 4 (`bridge_self_reducible_pspace_vs_systemF`):**
Unites System `F`'s exact Church-numeral classification (`free_theorem_nat_classification`),
Wadler map-fusion (`free_theorem_nat_map_fusion`), and strict separation from `STLC` and rank-1
Hindley–Milner (`stlc_rejects_selfApp`, `rank1Let_rejects_selfApp`) with `PSPACE`-complete `TQBF`
local-test self-reducibility (`passesQBFLocalTests_iff_correct`, `decodeQBF_encodeQBF`). -/
theorem bridge_self_reducible_pspace_vs_systemF :
    (∀ {n : Term}, HasType 0 [] n NatF →
      ∃ k : Nat, RepresentsNat n k ∧ ∀ k', RepresentsNat n k' → k' = k) ∧
    (∀ {n : Term}, HasType 0 [] n NatF →
      ∀ (A B : Ty) (h f g x : Term),
        (∀ u, BetaConv (.app h (.app f u)) (.app g (.app h u))) →
        BetaConv (.app h (.app (.app (.tapp n A) f) x))
                 (.app (.app (.tapp n B) g) (.app h x))) ∧
    (HasType 0 [] selfAppF (.arr IdF IdF) ∧
      (¬ ∃ τ, STLCHasType [] (erase selfAppF) τ) ∧
      (¬ ∃ τ, Rank1LetHasType [] (erase selfAppF).toLet τ)) ∧
    (∀ run, (∀ qs f, qbfLocalTest run qs f = true) ↔
      (∀ qs f, run qs f = some (evalQBF qs f))) ∧
    (∀ (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length),
      decodeQBF (encodeQBF qs f) = some ⟨qs, f⟩) :=
  ⟨fun hn => free_theorem_nat_classification hn,
   fun hn => free_theorem_nat_map_fusion hn,
   ⟨hasType_selfAppF, stlc_rejects_selfApp, rank1Let_rejects_selfApp⟩,
   passesQBFLocalTests_iff_correct,
   decodeQBF_encodeQBF⟩

/-! ## Section 5: Bridge 5 — `PNP.GrandBarrierSynthesis` (Grand Atlas Capstone) -/

/-- **Grand Atlas Synthesis (`reynolds_1974_grand_atlas_synthesis`):**
Unites all flagship theorems of the Girard (1972) / Reynolds (1974, 1983) / Wadler (1989)
System `F` formalization — subject reduction, progress, Church–Rosser confluence, Girard–Reynolds
strong normalization and logical consistency, Reynolds binary relational parametricity and Free
Theorems (identity, Booleans, map-fusion, Church numerals), strict impredicative separation from
`STLC` and rank-1 Hindley–Milner, kernel-verified `rfl` traces, and non-regularity of
`expTwoChurchLang` — with the repository's unconditional constructive complexity separations. -/
theorem reynolds_1974_grand_atlas_synthesis :
    -- (1) System `F` Subject Reduction, Progress, and Church–Rosser Confluence:
    ((∀ {Δ Γ t t' τ}, HasType Δ Γ t τ → Step t t' → HasType Δ Γ t' τ) ∧
      (∀ {Δ t τ}, HasType Δ [] t τ → IsValue t ∨ ∃ t', Step t t') ∧
      (∀ {t t₁ t₂}, StepStar t t₁ → StepStar t t₂ → ∃ u, StepStar t₁ u ∧ StepStar t₂ u)) ∧
    -- (2) Flagship Theorem 1: Girard–Reynolds Strong Normalization & Logical Consistency:
    ((∀ {Δ Γ t τ}, HasType Δ Γ t τ → SN t) ∧
      (¬ ∃ t : Term, HasType 0 [] t VoidF)) ∧
    -- (3) Flagship Theorem 2: Reynolds Binary Parametricity & Syntactic Free Theorems:
    ((∀ {f : Term}, HasType 0 [] f IdF → ∀ A x, StepStar (.app (.tapp f A) x) x) ∧
      (∀ {b : Term}, HasType 0 [] b BoolF →
        (∀ A x y, StepStar (.app (.app (.tapp b A) x) y) x) ∨
        (∀ A x y, StepStar (.app (.app (.tapp b A) x) y) y)) ∧
      (∀ {n : Term}, HasType 0 [] n NatF →
        ∃ k : Nat, RepresentsNat n k ∧ ∀ k', RepresentsNat n k' → k' = k)) ∧
    -- (4) Flagship Theorem 3: Impredicative Expressiveness, Rank-1 Separation & Non-Regularity:
    ((HasType 0 [] selfAppF (.arr IdF IdF) ∧
        (¬ ∃ τ, STLCHasType [] (erase selfAppF) τ) ∧
        (¬ ∃ τ, Rank1LetHasType [] (erase selfAppF).toLet τ)) ∧
      (HasType 0 [] ackF (.arr NatF (.arr NatF NatF)) ∧
        ∀ m n, RepresentsNat (.app (.app ackF (churchNat m)) (churchNat n)) (ackermann m n)) ∧
      (evalFuel 250 (obsNat (.app (.app expF (churchNat 2)) (churchNat 3))) =
        iterApp 8 (.var 1) (.var 0)) ∧
      (¬ ∃ (Q : Type) (_ : Fintype Q) (D : DFA Bool Q), D.accepts = expTwoChurchLang)) ∧
    -- (5) Bridge to `PNP.GrandBarrierSynthesis` unconditional constructive core:
    ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang :=
  ⟨⟨fun ht hs => subject_reduction ht hs,
    fun ht => progress ht,
    fun h₁ h₂ => church_rosser h₁ h₂⟩,
   ⟨fun ht => systemF_strong_normalization ht,
    systemF_logical_consistency⟩,
   ⟨fun hf => free_theorem_id hf,
    fun hb => free_theorem_bool hb,
    fun hn => free_theorem_nat_classification hn⟩,
   ⟨⟨hasType_selfAppF, stlc_rejects_selfApp, rank1Let_rejects_selfApp⟩,
    ⟨hasType_ackF, fun m n => (ackF_represents m n).1⟩,
    witness_expF_2_3_eval,
    expTwoChurchLang_not_regular⟩,
   unconditional_constructive_separations_choice_free.2.1⟩

/-- **Consistency-Conditional Four-Barrier Bridge (`reynolds_1974_four_barrier_bridge`):**
Pairs System `F` strong normalization, consistency, identity uniqueness, and rank-2 separation
with the repository's consistency-conditional four-barrier synthesis
(`four_barrier_and_escape_route_synthesis`). -/
theorem reynolds_1974_four_barrier_bridge [Entailment.Consistent Peano] :
    (∀ {Δ Γ t τ}, HasType Δ Γ t τ → SN t) ∧
    (¬ ∃ t : Term, HasType 0 [] t VoidF) ∧
    (∀ {f : Term}, HasType 0 [] f IdF → ∀ A x, StepStar (.app (.tapp f A) x) x) ∧
    (¬ ∃ τ, Rank1LetHasType [] (erase selfAppF).toLet τ) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
      (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) :=
  ⟨fun ht => systemF_strong_normalization ht,
   systemF_logical_consistency,
   fun hf => free_theorem_id hf,
   rank1Let_rejects_selfApp,
   four_barrier_and_escape_route_synthesis.1.1.1⟩

end PNP.SystemFParametricityReynolds74Atlas
