/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CircularResolutionFlowCore
import PNP.SheraliAdamsPHPLowerBound
import PNP.AtseriasManevaCFISheraliAdamsLowerBound
import PNP.GalesiLauriaPCDegreeOptimalityLB
import PNP.ExpanderSoSLowerBounds
import PNP.AtseriasHakoniemiSizeDegree

/-!
# From Circular Resolution (`CircRes`) to Sherali–Adams (`SA`) & Lower-Bound Transfers

This module formalizes the forward direction of Atserias and Lauria's (SAT 2019; ACM Trans.
Comput. Logic 2023) equivalence between Circular Resolution (`CircRes`) and Sherali–Adams
(`SA`), together with immediate unconditional width and size lower-bound transfers from
published `SA` obstructions to `CircRes`:

1. **Canonical Clause Falsifying-Junta Encoding (`cclauseJunta`, `cclausePoly`):**
   - Encodes every canonical clause `C : CClause n` as the falsifying literal-conjunction
     junta `∏_{l ∈ C} (1 - l)` (`cclauseJunta C`, `cclausePoly C`), proving exact degree
     `(cclauseJunta C).deg = C.width` and Boolean indicator evaluation
     `(cclausePoly C).eval a = if C.eval a then 0 else 1`.
   - Proves the exact algebraic multilinear identities modulo `x_v² = x_v` for all four
     `CircRes` rules: Symmetric Split and Symmetric Resolution
     (`cclausePoly base ≡ cclausePoly (base ∨ x) + cclausePoly (base ∨ ¬x)`),
     Weakening (`cclausePoly base ≡ cclausePoly (base ∨ l) + cclausePoly (base ∨ ¬l)`),
     and Axiom annihilation (`cclausePoly C · clausePoly C ≡ -cclausePoly C`).

2. **Junta-Axiom Sherali–Adams (`SAJuntaProof`) with Exact `degree ≤ width`:**
   - Formalizes monomial/junta-axiom Sherali–Adams (`SAJuntaProof cnf`), proves its
     soundness (`saJunta_sound`) and degree-`+1` embedding into linear-clause
     `SheraliAdamsCore.SAProof` (`SAJuntaProof.toSAProof`).
   - Compiles every `CircResProof cnf` into `SAJuntaProof cnf` (`circResToSAJunta`,
     `circRes_to_saJunta`) with **exact** `degree ≤ π.width` (zero `+1` slack),
     `termCount ≤ 4 * π.size`, and `denom = inflow(⊥) - outflow(⊥) > 0`.

3. **Forward Simulation into Published `SheraliAdamsCore.SAProof` (`circRes_to_sheraliAdams`):**
   - Compiles every `CircResProof cnf` into `SheraliAdamsCore.SAProof cnf` (`circResToSA`)
     with `degree ≤ π.width + 1`, `termCount ≤ 4 * π.size`, and explicit polynomial
     binary size bounded by `O(π.size · (log₂(totalFlow π) + π.width + maxRawClauseLen cnf))`,
     plus rational-flow lifting (`circResRat_to_sheraliAdams`).

4. **Immediate Lower-Bound Transfers to `CircRes`:**
   - General `SAPseudoExpectation` width & Atserias–Hakoniemi size lower bounds
     (`sa_degree_lb_implies_circRes_width_lb`, `sa_pseudoExpectation_implies_circRes_size_lb`).
   - Unconditional linear `CircRes` width lower bounds on `phpCNF n` (both `n ≤ π.width + 1`
     via `SA` and exact `n ≤ π.width`), Atserias–Maneva CFI Graph Isomorphism
     (`n / 256 ≤ π.width + 1`), and Galesi–Lauria Graph Ordering `GT_n` (`(n + 1) / 4 ≤ π.width`).
   - Unconditional `2^Ω(n)` exponential `CircRes` **size** lower bound on explicit expander
     `𝔽₂`-linear systems (`expander_circRes_exp_size_lb`).

## References

- Albert Atserias and Massimo Lauria (2019), *Circular (Yet Sound) Proofs in Propositional
  Logic*, Proc. SAT 2019, LNCS 11628, pp. 1–18, doi:10.1007/978-3-030-24258-9_1.
- Albert Atserias and Massimo Lauria (2023), *Circular (Yet Sound) Proofs in Propositional
  Logic*, ACM Trans. Comput. Logic 24(3), Article 20, pp. 1–26, doi:10.1145/3579997.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.CircularResolutionToSheraliAdams

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.OptimalProofSystems
open PNP.SheraliAdamsCore
open PNP.CircularResolutionFlowCore
open PNP.ThresholdAndNaturalProofsFrontier (intSum intSum_nil intSum_cons intSum_append intSum_map
  intSum_congr intSum_add intSum_sub intSum_neg intSum_mul_left intSum_mul_right intSum_const
  intSum_comm)

/-! ## Section 1: Clause Falsifying-Junta Encoding & Exact `CircRes` Algebraic Identities -/

/-- Falsifying literal-conjunction junta `∏_{l ∈ C} (1 - l)` of a canonical clause `C`. -/
def cclauseJunta {n : Nat} (C : CClause n) : JuntaTerm n :=
  ⟨C.lits.map negLit⟩

/-- Multilinear polynomial encoding `∏_{l ∈ C} (1 - l)` of a canonical clause `C`. -/
def cclausePoly {n : Nat} (C : CClause n) : MLPoly n :=
  (cclauseJunta C).toMLPoly

/-- The falsifying junta of `⊥` (`CClause.empty n`) is `JuntaTerm.one n`. -/
@[simp] theorem cclauseJunta_empty (n : Nat) :
    cclauseJunta (CClause.empty n) = JuntaTerm.one n := rfl

/-- The falsifying polynomial of `⊥` (`CClause.empty n`) is `MLPoly.one n`. -/
@[simp] theorem cclausePoly_empty (n : Nat) :
    cclausePoly (CClause.empty n) = MLPoly.one n := rfl

/-- Literal length of `cclauseJunta C` equals `C.width`. -/
@[simp] theorem cclauseJunta_lits_length {n : Nat} (C : CClause n) :
    (cclauseJunta C).lits.length = C.width :=
  List.length_map _

private theorem length_dedupLits_of_nodup {α : Type} [DecidableEq α] :
    ∀ {xs : List α}, xs.Nodup → (dedupLits xs).length = xs.length
  | [], _ => rfl
  | x :: rest, hnd => by
      obtain ⟨hx_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [dedupLits]
      have hfalse : memBool x rest = false := by
        cases hm : memBool x rest with
        | false => rfl
        | true =>
            exfalso
            have hmem : x ∈ dedupLits (x :: rest) := mem_dedupLits.mpr List.mem_cons_self
            dsimp only [dedupLits] at hmem
            rw [hm] at hmem
            simp only [↓reduceIte] at hmem
            exact hx_nin (mem_dedupLits.mp hmem)
      rw [hfalse]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons,
        length_dedupLits_of_nodup hrest_nd]

/-- Exact junta degree: `(cclauseJunta C).deg = C.width`. -/
@[simp] theorem cclauseJunta_deg {n : Nat} (C : CClause n) :
    (cclauseJunta C).deg = C.width := by
  have hnd : (C.lits.map negLit).Nodup :=
    (nodup_of_isClauseSorted C.sorted).map fun l₁ l₂ h => by
      have := congrArg negLit h
      simpa only [negLit_negLit] using this
  dsimp only [cclauseJunta, JuntaTerm.deg, CClause.width]
  rw [length_dedupLits_of_nodup hnd, List.length_map]

/-- Inserting a fresh literal `l ∉ C.lits` increases `C.width` by exactly `1`. -/
theorem width_insert_of_not_mem {n : Nat} {l : Lit n} {C : CClause n} (hl : l ∉ C.lits) :
    (C.insert l).width = C.width + 1 := by
  have hle := CClause.width_insert_le l C
  have hnd : (l :: C.lits).Nodup :=
    List.nodup_cons.mpr ⟨hl, nodup_of_isClauseSorted C.sorted⟩
  have hsub : ∀ x ∈ l :: C.lits, x ∈ (C.insert l).lits := fun x hx =>
    (CClause.mem_insert l x C).mpr (List.mem_cons.mp hx)
  have hge := nodup_length_le_of_subset (l :: C.lits) (C.insert l).lits hnd hsub
  simp only [List.length_cons] at hge
  dsimp only [CClause.width] at hle ⊢
  omega

/-- Boolean indicator evaluation: `(cclausePoly C).eval a = 1` iff `a` falsifies `C`,
and `0` iff `a` satisfies `C`. -/
theorem cclausePoly_eval {n : Nat} (C : CClause n) (a : Assignment n) :
    (cclausePoly C).eval a = if C.eval a then 0 else 1 := by
  dsimp only [cclausePoly]
  rw [JuntaTerm.toMLPoly_eval]
  have hneg_eval : ∀ l : Lit n, (negLit l).eval a = !(l.eval a) := fun l => by
    rcases l with ⟨v, (_ | _)⟩ <;> cases h : a v <;> simp [negLit, Lit.eval, h]
  cases hC : C.eval a with
  | true =>
      obtain ⟨l, hl, hlt⟩ := (CClause.eval_eq_true_iff C a).mp hC
      have hfalse : (cclauseJunta C).evalBool a = false := by
        cases hb : (cclauseJunta C).evalBool a with
        | false => rfl
        | true =>
            exfalso
            have hall := List.all_eq_true.mp hb (negLit l) (List.mem_map.mpr ⟨l, hl, rfl⟩)
            rw [hneg_eval, hlt] at hall
            cases hall
      rw [hfalse]
      rfl
  | false =>
      have htrue : (cclauseJunta C).evalBool a = true := by
        refine List.all_eq_true.mpr fun x hx => ?_
        obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hx
        rw [hneg_eval]
        cases hlt : l.eval a with
        | false => rfl
        | true =>
            exfalso
            have hct := (CClause.eval_eq_true_iff C a).mpr ⟨l, hl, hlt⟩
            rw [hC] at hct
            cases hct
      rw [htrue]
      rfl

/-- Canonicalization equivalence: `cclausePoly (CClause.ofClause c)` is multilinearly
equivalent to `(falsifyingJunta c).toMLPoly`. -/
theorem cclausePoly_ofClause_equiv {n : Nat} (c : Clause n) :
    (cclausePoly (CClause.ofClause c)).Equiv (falsifyingJunta c).toMLPoly := by
  refine JuntaTerm.toMLPoly_equiv_of_mem_iff fun x => ?_
  dsimp only [cclauseJunta, falsifyingJunta]
  simp only [List.mem_map, CClause.mem_ofClause, mem_dedupLits]

/-- Multiplicative insertion identity: `cclausePoly (C.insert l) ≡ cclausePoly C · litPoly (¬l)`. -/
theorem cclausePoly_insert_equiv {n : Nat} (l : Lit n) (C : CClause n) :
    (cclausePoly (C.insert l)).Equiv ((cclausePoly C).mul (litPoly (negLit l))) := by
  have hmem : ∀ x : Lit n, x ∈ (cclauseJunta (C.insert l)).lits ↔
      x ∈ ((cclauseJunta C).mul (JuntaTerm.ofLit (negLit l))).lits := by
    intro x
    dsimp only [cclauseJunta, JuntaTerm.mul, JuntaTerm.ofLit]
    rw [List.mem_append, List.mem_singleton]
    constructor
    · intro hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      rcases (CClause.mem_insert l w C).mp hw with rfl | hwC
      · exact Or.inr rfl
      · exact Or.inl (List.mem_map.mpr ⟨w, hwC, rfl⟩)
    · rintro (hx | rfl)
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
        exact List.mem_map.mpr ⟨w, (CClause.mem_insert l w C).mpr (Or.inr hw), rfl⟩
      · exact List.mem_map.mpr ⟨l, (CClause.mem_insert l l C).mpr (Or.inl rfl), rfl⟩
  exact (JuntaTerm.toMLPoly_equiv_of_mem_iff hmem).trans
    ((JuntaTerm.toMLPoly_mul_equiv (cclauseJunta C) (JuntaTerm.ofLit (negLit l))).trans
      (MLPoly.equiv_mul (MLPoly.Equiv.refl _) (JuntaTerm.toMLPoly_ofLit_equiv (negLit l))))

/-- **Exact Algebraic Identity of Symmetric Split:**
`cclausePoly base ≡ cclausePoly (base ∨ x_v) + cclausePoly (base ∨ ¬x_v)` modulo `x² = x`. -/
theorem cclausePoly_split_equiv {n : Nat} (base : CClause n) (v : Fin n) :
    (cclausePoly base).Equiv
      ((cclausePoly (base.insert ⟨v, true⟩)).add (cclausePoly (base.insert ⟨v, false⟩))) := by
  have hpart : ((litPoly (negLit ⟨v, true⟩)).add (litPoly (negLit ⟨v, false⟩))).Equiv
      (MLPoly.one n) := by
    have h := litPoly_add_negLit_equiv (⟨v, false⟩ : Lit n)
    simpa only [negLit, Bool.not_false, Bool.not_true] using h
  refine (MLPoly.mul_one_equiv (cclausePoly base)).symm.trans ?_
  refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) hpart.symm).trans ?_
  refine (MLPoly.mul_add_equiv (cclausePoly base) _ _).trans ?_
  exact MLPoly.equiv_add (cclausePoly_insert_equiv ⟨v, true⟩ base).symm
    (cclausePoly_insert_equiv ⟨v, false⟩ base).symm

/-- **Exact Algebraic Identity of Symmetric Resolution:**
`cclausePoly (base ∨ x_v) + cclausePoly (base ∨ ¬x_v) ≡ cclausePoly base` modulo `x² = x`. -/
theorem cclausePoly_symRes_equiv {n : Nat} (base : CClause n) (v : Fin n) :
    ((cclausePoly (base.insert ⟨v, true⟩)).add (cclausePoly (base.insert ⟨v, false⟩))).Equiv
      (cclausePoly base) :=
  (cclausePoly_split_equiv base v).symm

/-- **Exact Algebraic Identity of Weakening:**
`cclausePoly base ≡ cclausePoly (base ∨ l) + cclausePoly (base ∨ ¬l)` modulo `x² = x`. -/
theorem cclausePoly_weaken_equiv {n : Nat} (base : CClause n) (l : Lit n) :
    (cclausePoly base).Equiv
      ((cclausePoly (base.insert l)).add (cclausePoly (base.insert (negLit l)))) := by
  have hpart : ((litPoly (negLit l)).add (litPoly (negLit (negLit l)))).Equiv (MLPoly.one n) :=
    litPoly_add_negLit_equiv (negLit l)
  refine (MLPoly.mul_one_equiv (cclausePoly base)).symm.trans ?_
  refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) hpart.symm).trans ?_
  refine (MLPoly.mul_add_equiv (cclausePoly base) _ _).trans ?_
  exact MLPoly.equiv_add (cclausePoly_insert_equiv l base).symm
    (cclausePoly_insert_equiv (negLit l) base).symm

/-- **Exact Algebraic Identity of Axiom Clauses:**
`cclausePoly (ofClause c) · clausePoly c ≡ -cclausePoly (ofClause c)` modulo `x² = x`. -/
theorem cclausePoly_axiom_equiv {n : Nat} (c : Clause n) :
    ((cclausePoly (CClause.ofClause c)).mul (clausePoly c)).Equiv
      (cclausePoly (CClause.ofClause c)).neg := by
  refine (MLPoly.equiv_mul (cclausePoly_ofClause_equiv c) (MLPoly.Equiv.refl _)).trans ?_
  refine (falsifyingJunta_mul_clausePoly_equiv c).trans ?_
  exact MLPoly.equiv_scale (-1) (cclausePoly_ofClause_equiv c).symm

/-! ## Section 2: Junta-Axiom Sherali–Adams (`SAJuntaProof`) & Embedding into `SAProof` -/

/-- Junta-axiom term `coeff · junta · (-falsifyingJunta clause)` in junta-axiom Sherali–Adams. -/
structure SAJuntaAxTerm (n : Nat) where
  coeff : Nat
  junta : JuntaTerm n
  clause : Clause n
  deriving DecidableEq, Repr

/-- Multilinear polynomial of a junta-axiom Sherali–Adams combination `(axiomTerms, juntaTerms)`. -/
def saJuntaCombPoly {n : Nat} (axiomTerms : List (SAJuntaAxTerm n))
    (juntaTerms : List (SAJuntaTerm n)) : MLPoly n :=
  (axiomTerms.foldr
      (fun t acc =>
        (((t.junta.mul (falsifyingJunta t.clause)).toMLPoly.neg).scale t.coeff).add acc)
      (MLPoly.zero n)).add
    (juntaTerms.foldr
      (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
      (MLPoly.zero n))

/-- Exact degree of a junta-axiom Sherali–Adams combination. -/
def saJuntaCombDegree {n : Nat} (axiomTerms : List (SAJuntaAxTerm n))
    (juntaTerms : List (SAJuntaTerm n)) : Nat :=
  max
    (axiomTerms.foldl (fun d t => max d (t.junta.mul (falsifyingJunta t.clause)).deg) 0)
    (juntaTerms.foldl (fun d h => max d h.junta.deg) 0)

/-- Junta-axiom Sherali–Adams refutation (`SAJuntaProof cnf`), encoding each clause `C ∈ cnf`
as `-∏_{l ∈ C} (1 - l) ≥ 0` so clause width matches polynomial degree identically. -/
structure SAJuntaProof {n : Nat} (cnf : CNF n) where
  denom : Nat
  denom_pos : 0 < denom
  axiomTerms : List (SAJuntaAxTerm n)
  juntaTerms : List (SAJuntaTerm n)
  clauses_valid : axiomTerms.all (fun t => decide (t.clause ∈ cnf)) = true
  refutes : (saJuntaCombPoly axiomTerms juntaTerms).equivBool
    (MLPoly.const n (-(denom : Int))) = true
  deriving DecidableEq, Repr

/-- Exact degree of an `SAJuntaProof`. -/
def SAJuntaProof.degree {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf) : Nat :=
  saJuntaCombDegree σ.axiomTerms σ.juntaTerms

/-- Total number of axiom and pure-junta terms in an `SAJuntaProof`. -/
def SAJuntaProof.termCount {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf) : Nat :=
  σ.axiomTerms.length + σ.juntaTerms.length

private theorem foldl_max_ge {α : Type} (xs : List α) (f : α → Nat) (init : Nat) :
    init ≤ xs.foldl (fun d x => max d (f x)) init ∧
    (∀ x ∈ xs, f x ≤ xs.foldl (fun d y => max d (f y)) init) := by
  induction xs generalizing init with
  | nil => exact ⟨Nat.le_refl init, (fun _ h => nomatch h)⟩
  | cons a rest ih =>
      obtain ⟨h1, h2⟩ := ih (max init (f a))
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact Nat.le_trans (Nat.le_max_right _ _) h1
      · exact h2 x hmem

private theorem foldl_max_le {α : Type} (xs : List α) (f : α → Nat) (init B : Nat)
    (hinit : init ≤ B) (hall : ∀ x ∈ xs, f x ≤ B) :
    xs.foldl (fun d x => max d (f x)) init ≤ B := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons a rest ih =>
      exact ih (max init (f a))
        (Nat.max_le.mpr ⟨hinit, hall a List.mem_cons_self⟩)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- Upper-bound characterization of `saJuntaCombDegree axT juT ≤ B`. -/
theorem saJuntaCombDegree_le_iff {n : Nat} (axT : List (SAJuntaAxTerm n))
    (juT : List (SAJuntaTerm n)) (B : Nat) :
    saJuntaCombDegree axT juT ≤ B ↔
      (∀ t ∈ axT, (t.junta.mul (falsifyingJunta t.clause)).deg ≤ B) ∧
      (∀ h ∈ juT, h.junta.deg ≤ B) := by
  dsimp only [saJuntaCombDegree]
  rw [Nat.max_le]
  exact ⟨fun ⟨h1, h2⟩ =>
      ⟨fun t ht => Nat.le_trans
        ((foldl_max_ge axT (fun x => (x.junta.mul (falsifyingJunta x.clause)).deg) 0).2 t ht) h1,
       fun h hh => Nat.le_trans ((foldl_max_ge juT (fun x => x.junta.deg) 0).2 h hh) h2⟩,
    fun ⟨h1, h2⟩ =>
      ⟨foldl_max_le axT (fun x => (x.junta.mul (falsifyingJunta x.clause)).deg) 0 B
          (Nat.zero_le B) h1,
       foldl_max_le juT (fun x => x.junta.deg) 0 B (Nat.zero_le B) h2⟩⟩

private theorem junta_mul_falsifying_mul_clausePoly_equiv {n : Nat} (J : JuntaTerm n)
    (c : Clause n) :
    ((J.mul (falsifyingJunta c)).toMLPoly.mul (clausePoly c)).Equiv
      (J.mul (falsifyingJunta c)).toMLPoly.neg := by
  have h1 := JuntaTerm.toMLPoly_mul_equiv J (falsifyingJunta c)
  have h2 := falsifyingJunta_mul_clausePoly_equiv c
  refine (MLPoly.equiv_mul h1 (MLPoly.Equiv.refl _)).trans ?_
  refine (MLPoly.mul_assoc_equiv J.toMLPoly (falsifyingJunta c).toMLPoly (clausePoly c)).trans ?_
  refine (MLPoly.equiv_mul (MLPoly.Equiv.refl _) h2).trans ?_
  have hneg : (J.toMLPoly.mul (falsifyingJunta c).toMLPoly.neg).Equiv
      (J.toMLPoly.mul (falsifyingJunta c).toMLPoly).neg := by
    dsimp only [MLPoly.neg]
    refine (MLPoly.mul_comm_equiv _ _).trans ?_
    refine (MLPoly.scale_mul_equiv (-1) _ _).trans ?_
    exact MLPoly.equiv_scale (-1) (MLPoly.mul_comm_equiv _ _)
  exact hneg.trans (MLPoly.equiv_scale (-1) h1.symm)

/-- Embed any junta-axiom `SAJuntaProof cnf` into published `SheraliAdamsCore.SAProof cnf`,
preserving `denom` and `termCount` identically and shifting degree by at most `+1`. -/
def SAJuntaProof.toSAProof {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf) : SAProof cnf where
  denom := σ.denom
  denom_pos := σ.denom_pos
  axiomTerms := σ.axiomTerms.map fun t =>
    ⟨t.coeff, t.junta.mul (falsifyingJunta t.clause), t.clause⟩
  juntaTerms := σ.juntaTerms
  clauses_valid := by
    refine List.all_eq_true.mpr fun t ht => ?_
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    exact List.all_eq_true.mp σ.clauses_valid t₀ ht₀
  refutes := by
    have href := (MLPoly.equivBool_eq_true_iff _ _).mp σ.refutes
    refine (MLPoly.equivBool_eq_true_iff _ _).mpr ?_
    have hax_eq :
        ((σ.axiomTerms.map fun t =>
            (⟨t.coeff, t.junta.mul (falsifyingJunta t.clause), t.clause⟩ : SAAxiomTerm n)).foldr
          (fun t acc => ((t.junta.toMLPoly.mul (clausePoly t.clause)).scale t.coeff).add acc)
          (MLPoly.zero n)).Equiv
        (σ.axiomTerms.foldr
          (fun t acc =>
            (((t.junta.mul (falsifyingJunta t.clause)).toMLPoly.neg).scale t.coeff).add acc)
          (MLPoly.zero n)) := by
      induction σ.axiomTerms with
      | nil => exact MLPoly.Equiv.refl _
      | cons t rest ih =>
          simp only [List.map_cons, List.foldr_cons]
          exact MLPoly.equiv_add
            (MLPoly.equiv_scale (t.coeff : Int)
              (junta_mul_falsifying_mul_clausePoly_equiv t.junta t.clause))
            ih
    exact (MLPoly.equiv_add hax_eq (MLPoly.Equiv.refl _)).trans href

/-- `SAJuntaProof.toSAProof` preserves `denom`. -/
@[simp] theorem SAJuntaProof.toSAProof_denom {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf) :
    σ.toSAProof.denom = σ.denom := rfl

/-- `SAJuntaProof.toSAProof` preserves `termCount`. -/
@[simp] theorem SAJuntaProof.toSAProof_termCount {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf) :
    σ.toSAProof.termCount = σ.termCount := by
  dsimp only [SAProof.termCount, SAJuntaProof.termCount, SAJuntaProof.toSAProof]
  rw [List.length_map]

/-- Degree bound for `SAJuntaProof.toSAProof`: `σ.toSAProof.degree ≤ σ.degree + 1`. -/
theorem SAJuntaProof.toSAProof_degree_le {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf) :
    σ.toSAProof.degree ≤ σ.degree + 1 := by
  dsimp only [SAProof.degree, SAJuntaProof.toSAProof]
  rw [saCombDegree_le_iff]
  have hdeg := (saJuntaCombDegree_le_iff σ.axiomTerms σ.juntaTerms σ.degree).mp (Nat.le_refl _)
  refine ⟨fun t ht => ?_, fun h hh => Nat.le_trans (hdeg.2 h hh) (Nat.le_succ _)⟩
  obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
  have h1 := hdeg.1 t₀ ht₀
  have h2 : clauseAxDeg t₀.clause ≤ 1 := by dsimp only [clauseAxDeg]; split_ifs <;> omega
  dsimp only
  omega

/-- Unconditional soundness of junta-axiom Sherali–Adams (`SAJuntaProof`). -/
theorem saJunta_sound {n : Nat} {cnf : CNF n} (σ : SAJuntaProof cnf) : cnf.Unsatisfiable :=
  sa_cnf_sound σ.toSAProof

/-! ## Section 3: Forward Simulation `CircRes → SAJunta` & `CircRes → SAProof` -/

private def stepAxTerms {n : Nat} (s : CircResStep n) : List (SAJuntaAxTerm n) :=
  match s.rule with
  | .axiomRule c => [⟨s.flow, JuntaTerm.one n, c⟩]
  | _ => []

private def stepWeakTerms {n : Nat} (s : CircResStep n) : List (SAJuntaTerm n) :=
  match s.rule with
  | .weaken base l =>
      if l ∈ base.lits then [] else [⟨s.flow, cclauseJunta (base.insert (negLit l))⟩]
  | _ => []

private def surplusJuntaTerms {n : Nat} (steps : List (CircResStep n)) : List (SAJuntaTerm n) :=
  ((activeClauses steps).filter (fun C => decide (C ≠ CClause.empty n))).map
    (fun C => ⟨inflow steps C - outflow steps C, cclauseJunta C⟩)

private theorem foldr_ax_append_coeff {n : Nat} (xs ys : List (SAJuntaAxTerm n)) (m : Monomial n) :
    ((xs ++ ys).foldr
      (fun t acc =>
        (((t.junta.mul (falsifyingJunta t.clause)).toMLPoly.neg).scale t.coeff).add acc)
      (MLPoly.zero n)).coeff m =
    (xs.foldr
      (fun t acc =>
        (((t.junta.mul (falsifyingJunta t.clause)).toMLPoly.neg).scale t.coeff).add acc)
      (MLPoly.zero n)).coeff m +
    (ys.foldr
      (fun t acc =>
        (((t.junta.mul (falsifyingJunta t.clause)).toMLPoly.neg).scale t.coeff).add acc)
      (MLPoly.zero n)).coeff m := by
  induction xs with
  | nil => simp only [List.nil_append, List.foldr_nil, MLPoly.coeff_zero, Int.zero_add]
  | cons x rest ih => simp only [List.cons_append, List.foldr_cons, MLPoly.coeff_add, ih]; omega

private theorem foldr_ju_append_coeff {n : Nat} (xs ys : List (SAJuntaTerm n)) (m : Monomial n) :
    ((xs ++ ys).foldr
      (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
      (MLPoly.zero n)).coeff m =
    (xs.foldr
      (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
      (MLPoly.zero n)).coeff m +
    (ys.foldr
      (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
      (MLPoly.zero n)).coeff m := by
  induction xs with
  | nil => simp only [List.nil_append, List.foldr_nil, MLPoly.coeff_zero, Int.zero_add]
  | cons x rest ih => simp only [List.cons_append, List.foldr_cons, MLPoly.coeff_add, ih]; omega

private theorem single_step_junta_coeff {n : Nat} (s : CircResStep n) (m : Monomial n) :
    (saJuntaCombPoly (stepAxTerms s) (stepWeakTerms s)).coeff m =
      (s.flow : Int) *
        (intSum s.rule.premises (fun C => (cclausePoly C).coeff m) -
         intSum s.rule.conclusions (fun C => (cclausePoly C).coeff m)) := by
  rcases s with ⟨r, w⟩
  cases r with
  | axiomRule c =>
      dsimp only [saJuntaCombPoly, stepAxTerms, stepWeakTerms, CircResRule.premises,
        CircResRule.conclusions]
      simp only [List.foldr_cons, List.foldr_nil, MLPoly.coeff_add, MLPoly.coeff_zero,
        MLPoly.coeff_scale, MLPoly.neg, intSum_nil, intSum_cons, Int.add_zero, Int.zero_add]
      have heq : ((JuntaTerm.one n).mul (falsifyingJunta c)).toMLPoly.coeff m =
          (cclausePoly (CClause.ofClause c)).coeff m := by
        have h1 : ((JuntaTerm.one n).mul (falsifyingJunta c)) = falsifyingJunta c := rfl
        rw [h1]
        exact (cclausePoly_ofClause_equiv c m).symm
      rw [heq]
      ring
  | split base v =>
      dsimp only [saJuntaCombPoly, stepAxTerms, stepWeakTerms, CircResRule.premises,
        CircResRule.conclusions]
      simp only [List.foldr_nil, MLPoly.coeff_add, MLPoly.coeff_zero, intSum_cons, intSum_nil,
        Int.add_zero]
      have hsp := cclausePoly_split_equiv base v m
      rw [MLPoly.coeff_add] at hsp
      rw [hsp]
      ring
  | symRes base v =>
      dsimp only [saJuntaCombPoly, stepAxTerms, stepWeakTerms, CircResRule.premises,
        CircResRule.conclusions]
      simp only [List.foldr_nil, MLPoly.coeff_add, MLPoly.coeff_zero, intSum_cons, intSum_nil,
        Int.add_zero]
      have hsr := cclausePoly_symRes_equiv base v m
      rw [MLPoly.coeff_add] at hsr
      rw [hsr]
      ring
  | weaken base l =>
      dsimp only [saJuntaCombPoly, stepAxTerms, stepWeakTerms, CircResRule.premises,
        CircResRule.conclusions]
      split_ifs with hl
      · simp only [List.foldr_nil, MLPoly.coeff_add, MLPoly.coeff_zero, intSum_cons, intSum_nil,
          Int.add_zero]
        rw [CClause.insert_eq_self_of_mem hl]
        ring
      · simp only [List.foldr_cons, List.foldr_nil, MLPoly.coeff_add, MLPoly.coeff_zero,
          MLPoly.coeff_scale, intSum_cons, intSum_nil, Int.add_zero, Int.zero_add]
        have hwk := cclausePoly_weaken_equiv base l m
        rw [MLPoly.coeff_add] at hwk
        dsimp only [cclausePoly] at hwk ⊢
        rw [hwk]
        ring

private theorem intSum_countEq_mul {α : Type} [DecidableEq α] (S xs : List α)
    (hnd : S.Nodup) (hsub : ∀ x ∈ xs, x ∈ S) (g : α → Int) :
    intSum S (fun C => (countEq xs C : Int) * g C) = intSum xs g := by
  induction xs with
  | nil =>
      have hz : ∀ C ∈ S, ((countEq ([] : List α) C : Nat) : Int) * g C = 0 := fun C _ => by
        simp only [countEq, Int.ofNat_zero, Int.zero_mul]
      rw [intSum_congr (g := fun _ => (0 : Int)) hz, intSum_const, Int.mul_zero, intSum_nil]
  | cons y ys ih =>
      have hy : y ∈ S := hsub y List.mem_cons_self
      have hys : ∀ x ∈ ys, x ∈ S := fun x hx => hsub x (List.mem_cons_of_mem y hx)
      have hsplit : intSum S (fun C => (countEq (y :: ys) C : Int) * g C) =
          intSum S (fun C => (if y = C then g C else 0) + (countEq ys C : Int) * g C) :=
        intSum_congr fun C _ => by
          dsimp only [countEq]
          split_ifs <;> push_cast <;> ring
      have hsingle : intSum S (fun C => if y = C then g C else 0) = g y := by
        have hgen : ∀ (l : List α), l.Nodup → y ∈ l →
            intSum l (fun C => if y = C then g C else 0) = g y := by
          intro l
          induction l with
          | nil => intro _ hm; cases hm
          | cons z zs ihs =>
              intro hl_nd hmem_l
              obtain ⟨hz_nin, hzs_nd⟩ := List.nodup_cons.mp hl_nd
              rw [intSum_cons]
              rcases List.mem_cons.mp hmem_l with hyz | hmem
              · subst hyz
                simp only [↓reduceIte]
                have hz0 : intSum zs (fun C => if y = C then g C else 0) = 0 := by
                  have hz' : ∀ C ∈ zs, (if y = C then g C else 0) = 0 := fun C hC => by
                    have hne : y ≠ C := fun heq => hz_nin (heq ▸ hC)
                    simp only [hne, ↓reduceIte]
                  rw [intSum_congr (g := fun _ => (0 : Int)) hz', intSum_const, Int.mul_zero]
                rw [hz0, Int.add_zero]
              · have hne : y ≠ z := fun heq => hz_nin (heq ▸ hmem)
                simp only [hne, ↓reduceIte, Int.zero_add]
                exact ihs hzs_nd hmem
        exact hgen S hnd hy
      rw [hsplit, intSum_add, hsingle, ih hys, intSum_cons]

private theorem steps_junta_sum_coeff {n : Nat} (steps : List (CircResStep n)) (m : Monomial n) :
    (saJuntaCombPoly (steps.flatMap stepAxTerms) (steps.flatMap stepWeakTerms)).coeff m =
      intSum steps (fun s => (s.flow : Int) *
        (intSum s.rule.premises (fun C => (cclausePoly C).coeff m) -
         intSum s.rule.conclusions (fun C => (cclausePoly C).coeff m))) := by
  induction steps with
  | nil =>
      simp only [List.flatMap_nil, saJuntaCombPoly, List.foldr_nil, MLPoly.coeff_add,
        MLPoly.coeff_zero, intSum_nil, Int.add_zero]
  | cons s rest ih =>
      rw [List.flatMap_cons, List.flatMap_cons, intSum_cons]
      dsimp only [saJuntaCombPoly] at ih ⊢
      rw [MLPoly.coeff_add, foldr_ax_append_coeff, foldr_ju_append_coeff]
      have h1 := single_step_junta_coeff s m
      dsimp only [saJuntaCombPoly] at h1
      rw [MLPoly.coeff_add] at h1 ih
      omega

private theorem surplus_foldr_coeff {n : Nat} (xs : List (CClause n))
    (steps : List (CircResStep n)) (m : Monomial n) :
    ((xs.map fun C => (⟨inflow steps C - outflow steps C, cclauseJunta C⟩ : SAJuntaTerm n)).foldr
      (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc)
      (MLPoly.zero n)).coeff m =
    intSum xs (fun C => ((inflow steps C - outflow steps C : Nat) : Int) *
      (cclausePoly C).coeff m) := by
  induction xs with
  | nil =>
      simp only [List.map_nil, List.foldr_nil, MLPoly.coeff_zero, intSum_nil]
  | cons C rest ih =>
      simp only [List.map_cons, List.foldr_cons, MLPoly.coeff_add, MLPoly.coeff_scale,
        intSum_cons, ih]
      rfl

private theorem intSum_filter_eq {α : Type} (xs : List α) (p : α → Bool) (f : α → Int) :
    intSum (xs.filter p) f = intSum xs (fun x => if p x then f x else 0) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
      rw [List.filter_cons, intSum_cons]
      cases hp : p x with
      | true => simp only [↓reduceIte, intSum_cons, ih]
      | false => simp only [Bool.false_eq_true, ↓reduceIte, Int.zero_add, ih]

/-- **Atserias–Lauria Forward Compiler (`circResToSAJunta`):**
Compiles any flow-balanced `CircResProof cnf` into an explicit junta-axiom
`SAJuntaProof cnf` with exact `degree ≤ π.width`, `termCount ≤ 4 * π.size`, and
`denom = inflow(⊥) - outflow(⊥) > 0`. -/
def circResToSAJunta {n : Nat} {cnf : CNF n} (π : CircResProof cnf) : SAJuntaProof cnf where
  denom := inflow π.steps (CClause.empty n) - outflow π.steps (CClause.empty n)
  denom_pos := Nat.sub_pos_of_lt π.empty_net_pos
  axiomTerms := π.steps.flatMap stepAxTerms
  juntaTerms := π.steps.flatMap stepWeakTerms ++ surplusJuntaTerms π.steps
  clauses_valid := by
    refine List.all_eq_true.mpr fun t ht => ?_
    obtain ⟨s, hs, hst⟩ := List.mem_flatMap.mp ht
    have hv := π.axioms_valid s hs
    cases hr : s.rule with
    | axiomRule c =>
        dsimp only [stepAxTerms] at hst
        rw [hr] at hst hv
        obtain rfl := List.mem_singleton.mp hst
        exact hv
    | split _ _ => dsimp only [stepAxTerms] at hst; rw [hr] at hst; cases hst
    | symRes _ _ => dsimp only [stepAxTerms] at hst; rw [hr] at hst; cases hst
    | weaken _ _ => dsimp only [stepAxTerms] at hst; rw [hr] at hst; cases hst
  refutes := by
    refine (MLPoly.equivBool_eq_true_iff _ _).mpr fun m => ?_
    let S := dedupLits (CClause.empty n :: activeClauses π.steps)
    have hS_nd : S.Nodup := nodup_dedupLits _
    have h_emp_S : CClause.empty n ∈ S := mem_dedupLits.mpr List.mem_cons_self
    have h_prem_S : ∀ s ∈ π.steps, ∀ C ∈ s.rule.premises, C ∈ S := fun s hs C hC =>
      mem_dedupLits.mpr (List.mem_cons_of_mem _ (mem_activeClauses_of_premise hs hC))
    have h_conc_S : ∀ s ∈ π.steps, ∀ C ∈ s.rule.conclusions, C ∈ S := fun s hs C hC =>
      mem_dedupLits.mpr (List.mem_cons_of_mem _ (mem_activeClauses_of_conclusion hs hC))
    -- 1. Swap step sum to clause sum over `S`:
    have hout_swap : intSum S (fun C => (outflow π.steps C : Int) * (cclausePoly C).coeff m) =
        intSum π.steps (fun s => (s.flow : Int) *
          intSum s.rule.premises (fun C => (cclausePoly C).coeff m)) := by
      dsimp only [outflow]
      calc intSum S (fun C => (natSum π.steps (fun s => s.flow * countEq s.rule.premises C) : Int) *
            (cclausePoly C).coeff m)
          = intSum S (fun C => intSum π.steps
              (fun s => (s.flow : Int) * ((countEq s.rule.premises C : Int) *
                (cclausePoly C).coeff m))) := by
              refine intSum_congr fun C _ => ?_
              rw [natSum_intCast, intSum_mul_right]
              exact intSum_congr fun s _ => by push_cast; ring
        _ = intSum π.steps (fun s => intSum S
              (fun C => (s.flow : Int) * ((countEq s.rule.premises C : Int) *
                (cclausePoly C).coeff m))) := intSum_comm S π.steps _
        _ = intSum π.steps (fun s => (s.flow : Int) *
              intSum s.rule.premises (fun C => (cclausePoly C).coeff m)) := by
              refine intSum_congr fun s hs => ?_
              rw [← intSum_mul_left,
                intSum_countEq_mul S s.rule.premises hS_nd (h_prem_S s hs)]
    have hin_swap : intSum S (fun C => (inflow π.steps C : Int) * (cclausePoly C).coeff m) =
        intSum π.steps (fun s => (s.flow : Int) *
          intSum s.rule.conclusions (fun C => (cclausePoly C).coeff m)) := by
      dsimp only [inflow]
      calc intSum S (fun C => (natSum π.steps (fun s => s.flow * countEq s.rule.conclusions C) : Int) *
            (cclausePoly C).coeff m)
          = intSum S (fun C => intSum π.steps
              (fun s => (s.flow : Int) * ((countEq s.rule.conclusions C : Int) *
                (cclausePoly C).coeff m))) := by
              refine intSum_congr fun C _ => ?_
              rw [natSum_intCast, intSum_mul_right]
              exact intSum_congr fun s _ => by push_cast; ring
        _ = intSum π.steps (fun s => intSum S
              (fun C => (s.flow : Int) * ((countEq s.rule.conclusions C : Int) *
                (cclausePoly C).coeff m))) := intSum_comm S π.steps _
        _ = intSum π.steps (fun s => (s.flow : Int) *
              intSum s.rule.conclusions (fun C => (cclausePoly C).coeff m)) := by
              refine intSum_congr fun s hs => ?_
              rw [← intSum_mul_left,
                intSum_countEq_mul S s.rule.conclusions hS_nd (h_conc_S s hs)]
    have hsteps_eq :
        (saJuntaCombPoly (π.steps.flatMap stepAxTerms) (π.steps.flatMap stepWeakTerms)).coeff m =
          intSum S (fun C => ((outflow π.steps C : Int) - (inflow π.steps C : Int)) *
            (cclausePoly C).coeff m) := by
      rw [steps_junta_sum_coeff]
      have hsub : intSum π.steps (fun s => (s.flow : Int) *
            (intSum s.rule.premises (fun C => (cclausePoly C).coeff m) -
             intSum s.rule.conclusions (fun C => (cclausePoly C).coeff m))) =
          intSum π.steps (fun s => (s.flow : Int) *
            intSum s.rule.premises (fun C => (cclausePoly C).coeff m)) -
          intSum π.steps (fun s => (s.flow : Int) *
            intSum s.rule.conclusions (fun C => (cclausePoly C).coeff m)) := by
        rw [← intSum_sub]
        exact intSum_congr fun s _ => by ring
      rw [hsub, ← hout_swap, ← hin_swap, ← intSum_sub]
      exact intSum_congr fun C _ => by ring
    -- 2. Express the surplus junta sum over `S` as well:
    have hsurp_eq :
        ((surplusJuntaTerms π.steps).foldr
          (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).coeff m =
        intSum S (fun C => if C = CClause.empty n then 0 else
          ((inflow π.steps C - outflow π.steps C : Nat) : Int) * (cclausePoly C).coeff m) := by
      dsimp only [surplusJuntaTerms]
      rw [surplus_foldr_coeff, intSum_filter_eq]
      -- Note `S` differs from `activeClauses π.steps` at most by inserting `CClause.empty n`,
      -- whose summand is `0`!
      have hS_def : S = if memBool (CClause.empty n) (activeClauses π.steps) = true
          then dedupLits (activeClauses π.steps)
          else CClause.empty n :: dedupLits (activeClauses π.steps) := rfl
      have hdedup_id : dedupLits (activeClauses π.steps) = activeClauses π.steps := by
        have hgen : ∀ (xs : List (CClause n)), xs.Nodup → dedupLits xs = xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons x rest ih =>
              intro hnd
              obtain ⟨hx_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
              dsimp only [dedupLits]
              have hfalse : memBool x rest = false := by
                cases hm : memBool x rest with
                | false => rfl
                | true =>
                    exfalso
                    have hmem : x ∈ dedupLits (x :: rest) := mem_dedupLits.mpr List.mem_cons_self
                    dsimp only [dedupLits] at hmem
                    rw [hm] at hmem
                    simp only [↓reduceIte] at hmem
                    exact hx_nin (mem_dedupLits.mp hmem)
              rw [hfalse]
              simp only [Bool.false_eq_true, ↓reduceIte, ih hrest_nd]
        exact hgen _ (nodup_activeClauses π.steps)
      rw [hS_def, hdedup_id]
      split_ifs
      · refine intSum_congr fun C _ => ?_
        by_cases hC : C = CClause.empty n <;> simp [hC]
      · rw [intSum_cons]
        simp only [↓reduceIte, Int.zero_add]
        refine intSum_congr fun C _ => ?_
        by_cases hC : C = CClause.empty n <;> simp [hC]
    -- 3. Combine both sums: every `C ≠ ⊥` cancels identically and `⊥` leaves `-denom · 1`!
    dsimp only [saJuntaCombPoly] at hsteps_eq ⊢
    rw [MLPoly.coeff_add, foldr_ju_append_coeff]
    rw [MLPoly.coeff_add] at hsteps_eq
    have hcomb :
        ((π.steps.flatMap stepAxTerms).foldr
            (fun t acc =>
              (((t.junta.mul (falsifyingJunta t.clause)).toMLPoly.neg).scale t.coeff).add acc)
            (MLPoly.zero n)).coeff m +
        (((π.steps.flatMap stepWeakTerms).foldr
            (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).coeff m +
         ((surplusJuntaTerms π.steps).foldr
            (fun h acc => (h.junta.toMLPoly.scale h.coeff).add acc) (MLPoly.zero n)).coeff m) =
        intSum S (fun C =>
          ((outflow π.steps C : Int) - (inflow π.steps C : Int)) * (cclausePoly C).coeff m +
          (if C = CClause.empty n then 0 else
            ((inflow π.steps C - outflow π.steps C : Nat) : Int) * (cclausePoly C).coeff m)) := by
      rw [← Int.add_assoc, hsteps_eq, hsurp_eq, ← intSum_add]
    rw [hcomb]
    have hpoint : ∀ C ∈ S,
        ((outflow π.steps C : Int) - (inflow π.steps C : Int)) * (cclausePoly C).coeff m +
        (if C = CClause.empty n then 0 else
          ((inflow π.steps C - outflow π.steps C : Nat) : Int) * (cclausePoly C).coeff m) =
        if C = CClause.empty n then
          -(((inflow π.steps (CClause.empty n) - outflow π.steps (CClause.empty n) : Nat) : Int)) *
            (MLPoly.one n).coeff m
        else 0 := fun C _ => by
      by_cases hC : C = CClause.empty n
      · subst hC
        simp only [↓reduceIte, Int.add_zero, cclausePoly_empty]
        have hlt := π.empty_net_pos
        have hsub : ((inflow π.steps (CClause.empty n) - outflow π.steps (CClause.empty n) : Nat) : Int) =
            (inflow π.steps (CClause.empty n) : Int) - (outflow π.steps (CClause.empty n) : Int) :=
          Int.ofNat_sub (Nat.le_of_lt hlt)
        rw [hsub]
        ring
      · simp only [hC, ↓reduceIte]
        have hle := π.nonempty_balanced C hC
        have hsub : ((inflow π.steps C - outflow π.steps C : Nat) : Int) =
            (inflow π.steps C : Int) - (outflow π.steps C : Int) :=
          Int.ofNat_sub hle
        rw [hsub]
        ring
    rw [intSum_congr hpoint]
    -- Single nonzero element `CClause.empty n ∈ S` in duplicate-free `S`:
    have hsingle : ∀ (l : List (CClause n)), l.Nodup → CClause.empty n ∈ l →
        intSum l (fun C => if C = CClause.empty n then
          -(((inflow π.steps (CClause.empty n) - outflow π.steps (CClause.empty n) : Nat) : Int)) *
            (MLPoly.one n).coeff m
        else 0) =
        -(((inflow π.steps (CClause.empty n) - outflow π.steps (CClause.empty n) : Nat) : Int)) *
          (MLPoly.one n).coeff m := by
      intro l
      induction l with
      | nil => intro _ hm; cases hm
      | cons C rest ih =>
          intro hnd hmem
          obtain ⟨hC_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
          rw [intSum_cons]
          rcases List.mem_cons.mp hmem with rfl | hrest
          · simp only [↓reduceIte]
            have hz : intSum rest (fun D => if D = CClause.empty n then
                -(((inflow π.steps (CClause.empty n) - outflow π.steps (CClause.empty n) : Nat) : Int)) *
                  (MLPoly.one n).coeff m
              else 0) = 0 := by
              have hz' : ∀ D ∈ rest, (if D = CClause.empty n then
                  -(((inflow π.steps (CClause.empty n) - outflow π.steps (CClause.empty n) : Nat) : Int)) *
                    (MLPoly.one n).coeff m
                else 0) = 0 := fun D hD => by
                have hne : D ≠ CClause.empty n := fun heq => hC_nin (heq ▸ hD)
                simp only [hne, ↓reduceIte]
              rw [intSum_congr (g := fun _ => (0 : Int)) hz', intSum_const, Int.mul_zero]
            rw [hz, Int.add_zero]
          · have hne : C ≠ CClause.empty n := fun heq => hC_nin (heq ▸ hrest)
            simp only [hne, ↓reduceIte, Int.zero_add]
            exact ih hrest_nd hrest
    rw [hsingle S hS_nd h_emp_S, MLPoly.coeff_one, MLPoly.coeff_const]
    split_ifs <;> omega

/-- **Exact Width-to-Degree Forward Theorem (`circRes_to_saJunta`):**
Every `CircResProof cnf` compiles via `circResToSAJunta π` into a junta-axiom
`SAJuntaProof cnf` with:
1. Exact degree preservation `(circResToSAJunta π).degree ≤ π.width` (zero `+1` slack),
2. Linear term count `(circResToSAJunta π).termCount ≤ 4 * π.size`, and
3. Exact denominator `denom = inflow(⊥) - outflow(⊥)`. -/
theorem circRes_to_saJunta {n : Nat} {cnf : CNF n} (π : CircResProof cnf) :
    (circResToSAJunta π).degree ≤ π.width ∧
    (circResToSAJunta π).termCount ≤ 4 * π.size ∧
    (circResToSAJunta π).denom =
      inflow π.steps (CClause.empty n) - outflow π.steps (CClause.empty n) := by
  refine ⟨?_, ?_, rfl⟩
  · dsimp only [SAJuntaProof.degree, circResToSAJunta, CircResProof.width]
    rw [saJuntaCombDegree_le_iff]
    constructor
    · intro t ht
      obtain ⟨s, hs, hst⟩ := List.mem_flatMap.mp ht
      have hsw := maxWidth_le_circStepsWidth hs
      cases hr : s.rule with
      | axiomRule c =>
          dsimp only [stepAxTerms] at hst
          rw [hr] at hst hsw
          obtain rfl := List.mem_singleton.mp hst
          have h1 : ((JuntaTerm.one n).mul (falsifyingJunta c)).deg = (falsifyingJunta c).deg := rfl
          rw [h1]
          have h2 := falsifyingJunta_deg_le c
          dsimp only [CircResRule.maxWidth] at hsw
          rw [CClause.ofClause_width] at hsw
          exact Nat.le_trans h2 hsw
      | split _ _ => dsimp only [stepAxTerms] at hst; rw [hr] at hst; cases hst
      | symRes _ _ => dsimp only [stepAxTerms] at hst; rw [hr] at hst; cases hst
      | weaken _ _ => dsimp only [stepAxTerms] at hst; rw [hr] at hst; cases hst
    · intro h hh
      rcases List.mem_append.mp hh with hwk | hsurp
      · obtain ⟨s, hs, hsh⟩ := List.mem_flatMap.mp hwk
        have hsw := maxWidth_le_circStepsWidth hs
        cases hr : s.rule with
        | weaken base l =>
            dsimp only [stepWeakTerms] at hsh
            rw [hr] at hsh hsw
            dsimp only at hsh
            split_ifs at hsh with hl
            · cases hsh
            · obtain rfl := List.mem_singleton.mp hsh
              rw [cclauseJunta_deg]
              have h1 := CClause.width_insert_le (negLit l) base
              have h2 := width_insert_of_not_mem hl
              dsimp only [CircResRule.maxWidth] at hsw
              have h3 : (base.insert l).width ≤ max base.width (base.insert l).width :=
                Nat.le_max_right _ _
              omega
        | axiomRule _ => dsimp only [stepWeakTerms] at hsh; rw [hr] at hsh; cases hsh
        | split _ _ => dsimp only [stepWeakTerms] at hsh; rw [hr] at hsh; cases hsh
        | symRes _ _ => dsimp only [stepWeakTerms] at hsh; rw [hr] at hsh; cases hsh
      · dsimp only [surplusJuntaTerms] at hsurp
        obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hsurp
        rw [cclauseJunta_deg]
        exact width_le_circStepsWidth_of_mem_active (List.mem_filter.mp hC).1
  · dsimp only [SAJuntaProof.termCount, circResToSAJunta, CircResProof.size]
    rw [List.length_append]
    have hdisj : (π.steps.flatMap stepAxTerms).length + (π.steps.flatMap stepWeakTerms).length ≤
        π.steps.length := by
      induction π.steps with
      | nil => exact Nat.le_refl 0
      | cons s rest ih =>
          rw [List.flatMap_cons, List.flatMap_cons, List.length_append, List.length_append,
            List.length_cons]
          have h1 : (stepAxTerms s).length + (stepWeakTerms s).length ≤ 1 := by
            rcases s with ⟨r, w⟩
            cases r with
            | axiomRule _ => simp [stepAxTerms, stepWeakTerms]
            | split _ _ => simp [stepAxTerms, stepWeakTerms]
            | symRes _ _ => simp [stepAxTerms, stepWeakTerms]
            | weaken base l =>
                dsimp only [stepAxTerms, stepWeakTerms]
                split_ifs <;> simp
          omega
    have hsurp_len : (surplusJuntaTerms π.steps).length ≤ 3 * π.steps.length := by
      dsimp only [surplusJuntaTerms]
      rw [List.length_map]
      exact Nat.le_trans (List.length_filter_le _ _) (length_activeClauses_le π.steps)
    omega

/-- Compile any flow-balanced `CircResProof cnf` directly into published
`SheraliAdamsCore.SAProof cnf`. -/
def circResToSA {n : Nat} {cnf : CNF n} (π : CircResProof cnf) : SAProof cnf :=
  (circResToSAJunta π).toSAProof

private theorem inflow_le_two_mul_totalFlow {n : Nat} (steps : List (CircResStep n))
    (C : CClause n) : inflow steps C ≤ 2 * natSum steps (fun s => s.flow) := by
  dsimp only [inflow]
  rw [← natSum_mul_left]
  refine natSum_le_natSum fun s _ => ?_
  have hc : countEq s.rule.conclusions C ≤ 2 := by
    cases s.rule with
    | axiomRule c => dsimp only [CircResRule.conclusions, countEq]; split_ifs <;> omega
    | split base v => dsimp only [CircResRule.conclusions, countEq]; split_ifs <;> omega
    | symRes base v => dsimp only [CircResRule.conclusions, countEq]; split_ifs <;> omega
    | weaken base l => dsimp only [CircResRule.conclusions, countEq]; split_ifs <;> omega
  have h1 : s.flow * countEq s.rule.conclusions C ≤ s.flow * 2 := Nat.mul_le_mul_left s.flow hc
  omega

private theorem log2_mono {a b : Nat} (h : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Nat.zero_le _
  · by_cases hlt : Nat.log2 b < Nat.log2 a
    · exfalso
      have hge : Nat.log2 b + 1 ≤ Nat.log2 a := hlt
      have h1 := Nat.log2_self_le (Nat.ne_of_gt ha)
      have h2 := Nat.lt_log2_self (n := b)
      have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ (Nat.log2 a) := Nat.pow_le_pow_right (by decide) hge
      omega
    · omega

private theorem foldl_ax_bound {n : Nat} (ts : List (SAAxiomTerm n)) (B : Nat)
    (h : ∀ t ∈ ts, (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1 ≤ B) :
    ts.foldl (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1) 0 ≤
      ts.length * B := by
  have hgen : ∀ (xs : List (SAAxiomTerm n)) (init : Nat),
      (∀ t ∈ xs, (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1 ≤ B) →
      xs.foldl (fun s t => s + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1)
        init ≤ init + xs.length * B := by
    intro xs
    induction xs with
    | nil => intro init _; simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
    | cons t rest ih =>
        intro init hall
        simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
        have ht := hall t List.mem_cons_self
        have hrec := ih (init + (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1)
          (fun x hx => hall x (List.mem_cons_of_mem _ hx))
        omega
  simpa only [Nat.zero_add] using hgen ts 0 h

private theorem foldl_ju_bound {n : Nat} (hs : List (SAJuntaTerm n)) (B : Nat)
    (h : ∀ x ∈ hs, (Nat.log2 x.coeff + 1) + x.junta.lits.length + 1 ≤ B) :
    hs.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length + 1) 0 ≤
      hs.length * B := by
  have hgen : ∀ (xs : List (SAJuntaTerm n)) (init : Nat),
      (∀ x ∈ xs, (Nat.log2 x.coeff + 1) + x.junta.lits.length + 1 ≤ B) →
      xs.foldl (fun s x => s + (Nat.log2 x.coeff + 1) + x.junta.lits.length + 1)
        init ≤ init + xs.length * B := by
    intro xs
    induction xs with
    | nil => intro init _; simp only [List.foldl_nil, List.length_nil, Nat.zero_mul, Nat.add_zero, Nat.le_refl]
    | cons x rest ih =>
        intro init hall
        simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
        have hx := hall x List.mem_cons_self
        have hrec := ih (init + (Nat.log2 x.coeff + 1) + x.junta.lits.length + 1)
          (fun y hy => hall y (List.mem_cons_of_mem _ hy))
        omega
  simpa only [Nat.zero_add] using hgen hs 0 h

private theorem clause_length_le_maxRawClauseLen {n : Nat} {cnf : CNF n} {c : Clause n}
    (hc : c ∈ cnf) : c.length ≤ maxRawClauseLen cnf :=
  (foldl_max_ge cnf List.length 0).2 c hc

private theorem flow_le_totalFlow {n : Nat} {steps : List (CircResStep n)}
    {s : CircResStep n} (hs : s ∈ steps) : s.flow ≤ natSum steps (fun x => x.flow) := by
  induction steps with
  | nil => cases hs
  | cons x rest ih =>
      rw [natSum_cons]
      rcases List.mem_cons.mp hs with rfl | hmem
      · omega
      · have := ih hmem; omega

/-- **Atserias–Lauria Forward Simulation (`circRes_to_sheraliAdams`):**
Every flow-balanced `CircResProof cnf` compiles via `circResToSA π` into a published
`SheraliAdamsCore.SAProof cnf` with:
1. `(circResToSA π).degree ≤ π.width + 1`,
2. `(circResToSA π).termCount ≤ 4 * π.size`, and
3. Binary size `(circResToSA π).size ≤ (4 * π.size + 1) * (Nat.log2 (2 * π.totalFlow) + π.width +
   maxRawClauseLen cnf + 3)`
   (explicitly polynomial in `π.size`, `π.width`, formula size, and flow bit-length). -/
theorem circRes_to_sheraliAdams {n : Nat} {cnf : CNF n} (π : CircResProof cnf) :
    (circResToSA π).degree ≤ π.width + 1 ∧
    (circResToSA π).termCount ≤ 4 * π.size ∧
    (circResToSA π).size ≤
      (4 * π.size + 1) * (Nat.log2 (2 * π.totalFlow) + π.width + maxRawClauseLen cnf + 3) := by
  obtain ⟨hdeg, htc, hden⟩ := circRes_to_saJunta π
  refine ⟨Nat.le_trans (SAJuntaProof.toSAProof_degree_le _) (Nat.add_le_add_right hdeg 1),
    by simpa only [circResToSA, SAJuntaProof.toSAProof_termCount] using htc, ?_⟩
  let B := Nat.log2 (2 * π.totalFlow) + π.width + maxRawClauseLen cnf + 3
  have hden_le : (circResToSA π).denom ≤ 2 * π.totalFlow := by
    dsimp only [circResToSA, SAJuntaProof.toSAProof_denom]
    rw [hden]
    exact Nat.le_trans (Nat.sub_le _ _) (inflow_le_two_mul_totalFlow π.steps _)
  have hden_log : Nat.log2 (circResToSA π).denom + 1 ≤ B := by
    have := log2_mono hden_le
    dsimp only [B]; omega
  have hax_all : ∀ t ∈ (circResToSA π).axiomTerms,
      (Nat.log2 t.coeff + 1) + t.junta.lits.length + t.clause.length + 1 ≤ B := by
    intro t ht
    dsimp only [circResToSA, SAJuntaProof.toSAProof, circResToSAJunta] at ht
    obtain ⟨t₀, ht₀, rfl⟩ := List.mem_map.mp ht
    obtain ⟨s, hs, hst⟩ := List.mem_flatMap.mp ht₀
    have hsw := maxWidth_le_circStepsWidth hs
    have hsf := flow_le_totalFlow hs
    have hval := π.axioms_valid s hs
    cases hr : s.rule with
    | axiomRule c =>
        dsimp only [stepAxTerms] at hst
        rw [hr] at hst hsw hval
        obtain rfl := List.mem_singleton.mp hst
        have hcf : s.flow ≤ 2 * π.totalFlow := by dsimp only [CircResProof.totalFlow]; omega
        have hlog := log2_mono hcf
        have hcl := clause_length_le_maxRawClauseLen (of_decide_eq_true hval)
        have hjl : ((JuntaTerm.one n).mul (falsifyingJunta c)).lits.length = clauseWidth c := by
          simp only [JuntaTerm.mul, JuntaTerm.one, List.nil_append, falsifyingJunta_lits_length]
        dsimp only [CircResRule.maxWidth] at hsw
        rw [CClause.ofClause_width] at hsw
        dsimp only [CircResProof.width, B] at hlog hcl hjl hsw ⊢
        omega
    | split _ _ => dsimp only [stepAxTerms] at hst; rw [hr] at hst; cases hst
    | symRes _ _ => dsimp only [stepAxTerms] at hst; rw [hr] at hst; cases hst
    | weaken _ _ => dsimp only [stepAxTerms] at hst; rw [hr] at hst; cases hst
  have hju_all : ∀ h ∈ (circResToSA π).juntaTerms,
      (Nat.log2 h.coeff + 1) + h.junta.lits.length + 1 ≤ B := by
    intro h hh
    dsimp only [circResToSA, SAJuntaProof.toSAProof, circResToSAJunta] at hh
    rcases List.mem_append.mp hh with hwk | hsurp
    · obtain ⟨s, hs, hsh⟩ := List.mem_flatMap.mp hwk
      have hsw := maxWidth_le_circStepsWidth hs
      have hsf := flow_le_totalFlow hs
      cases hr : s.rule with
      | weaken base l =>
          dsimp only [stepWeakTerms] at hsh
          rw [hr] at hsh hsw
          dsimp only at hsh
          split_ifs at hsh with hl
          · cases hsh
          · obtain rfl := List.mem_singleton.mp hsh
            have hcf : s.flow ≤ 2 * π.totalFlow := by dsimp only [CircResProof.totalFlow]; omega
            have hlog := log2_mono hcf
            have hjl : (cclauseJunta (base.insert (negLit l))).lits.length ≤ π.width := by
              rw [cclauseJunta_lits_length]
              have h1 := CClause.width_insert_le (negLit l) base
              have h2 := width_insert_of_not_mem hl
              dsimp only [CircResRule.maxWidth] at hsw
              have h3 : (base.insert l).width ≤ max base.width (base.insert l).width :=
                Nat.le_max_right _ _
              dsimp only [CircResProof.width]
              omega
            dsimp only [B]; omega
      | axiomRule _ => dsimp only [stepWeakTerms] at hsh; rw [hr] at hsh; cases hsh
      | split _ _ => dsimp only [stepWeakTerms] at hsh; rw [hr] at hsh; cases hsh
      | symRes _ _ => dsimp only [stepWeakTerms] at hsh; rw [hr] at hsh; cases hsh
    · dsimp only [surplusJuntaTerms] at hsurp
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hsurp
      have hcf : inflow π.steps C - outflow π.steps C ≤ 2 * π.totalFlow :=
        Nat.le_trans (Nat.sub_le _ _) (inflow_le_two_mul_totalFlow π.steps C)
      have hlog := log2_mono hcf
      have hjl : (cclauseJunta C).lits.length ≤ π.width := by
        rw [cclauseJunta_lits_length]
        exact width_le_circStepsWidth_of_mem_active (List.mem_filter.mp hC).1
      dsimp only [B]; omega
  have h1 := foldl_ax_bound (circResToSA π).axiomTerms B hax_all
  have h2 := foldl_ju_bound (circResToSA π).juntaTerms B hju_all
  have htc' : (circResToSA π).axiomTerms.length + (circResToSA π).juntaTerms.length ≤ 4 * π.size := by
    dsimp only [circResToSA, SAJuntaProof.toSAProof]
    rw [List.length_map]
    exact htc
  have hsum_mul : ((circResToSA π).axiomTerms.length + (circResToSA π).juntaTerms.length) * B ≤
      (4 * π.size) * B := Nat.mul_le_mul_right B htc'
  dsimp only [SAProof.size]
  rw [Nat.add_mul] at hsum_mul
  rw [show (4 * π.size + 1) * B = 4 * π.size * B + B by ring]
  omega

/-- Rational-flow forward simulation (`circResRat_to_sheraliAdams`): every `CircResProofRat cnf`
compiles (via denominator clearing and `circResToSA`) into an `SAProof cnf` with
`degree ≤ π.width + 1` and `termCount ≤ 4 * π.size`. -/
theorem circResRat_to_sheraliAdams {n : Nat} {cnf : CNF n} (π : CircResProofRat cnf) :
    ∃ σ : SAProof cnf, σ.degree ≤ π.width + 1 ∧ σ.termCount ≤ 4 * π.size := by
  have h := circRes_to_sheraliAdams π.toInt
  exact ⟨circResToSA π.toInt, by simpa only [CircResProofRat.toInt_width] using h.1,
    by simpa only [CircResProofRat.toInt_size] using h.2.1⟩

/-! ## Section 4: Unconditional `SA`-to-`CircRes` Width & Size Lower-Bound Transfers -/

/-- **General `SA`-Degree to `CircRes`-Width Transfer (`sa_degree_lb_implies_circRes_width_lb`):**
If `cnf` possesses a degree-`d` `SAPseudoExpectation`, then every `CircResProof cnf` requires
width `d ≤ π.width` (since `π.width + 1 > d`). -/
theorem sa_degree_lb_implies_circRes_width_lb {n d : Nat} {cnf : CNF n}
    (E : SAPseudoExpectation d cnf) (π : CircResProof cnf) : d ≤ π.width := by
  by_contra hlt
  have hdeg : (circResToSA π).degree ≤ d := by
    have h1 := (circRes_to_sheraliAdams π).1
    omega
  exact sa_pseudoExpectation_blocks_sa_refutation E (circResToSA π) hdeg

/-- **General `SA`-to-`CircRes` Size-Degree Tradeoff Transfer
(`sa_pseudoExpectation_implies_circRes_size_lb`):**
Transfers Atserias–Hakoniemi's `SA` size-degree lower bound directly to `CircRes`: any
degree-`d` `SAPseudoExpectation` forces `2 ^ ((d - k - 1) / ((2 * n + k) / (k + 1))) ≤ 4 * π.size`. -/
theorem sa_pseudoExpectation_implies_circRes_size_lb {n d k : Nat} {cnf : CNF n} (hn : 0 < n)
    (E : SAPseudoExpectation d cnf) (hk : k + 1 ≤ d) (π : CircResProof cnf) :
    2 ^ ((d - k - 1) / ((2 * n + k) / (k + 1))) ≤ 4 * π.size := by
  have h1 := AtseriasHakoniemiSizeDegree.sa_degree_to_size_lb hn E hk (circResToSA π)
  have h2 := (circRes_to_sheraliAdams π).2.1
  exact Nat.le_trans h1 h2

/-- **Unconditional Linear `CircRes` Width Lower Bound on `phpCNF n` (`php_circRes_width_lb`):**
Every `CircResProof (phpCNF n)` requires width `n ≤ π.width + 1` via `SA` degree transfer
(`php_sherali_adams_degree_lower_bound`) AND exact width `n ≤ π.width` (every refutation must
use at least one pigeon totality clause of exact width `n`). -/
theorem php_circRes_width_lb (n : Nat) (π : CircResProof (phpCNF n)) :
    n ≤ π.width + 1 ∧ n ≤ π.width := by
  have hsa : n ≤ π.width + 1 :=
    Nat.le_trans (SheraliAdamsPHPLowerBound.php_sherali_adams_degree_lower_bound n (circResToSA π))
      (circRes_to_sheraliAdams π).1
  refine ⟨hsa, ?_⟩
  -- Under the all-false assignment `z0`, every injectivity clause is satisfied, so if no
  -- totality clause appeared as an axiom step, all steps would preserve `falsInd z0`,
  -- contradicting `outflow ⊥ < inflow ⊥` by the exact same double-counting as `circRes_sound`.
  let z0 : Assignment ((n + 1) * n) := fun _ => false
  by_contra hlt
  have hno_tot : ∀ s ∈ π.steps, ∀ c : Clause ((n + 1) * n),
      s.rule = .axiomRule c → c.eval z0 = true := by
    intro s hs c hr
    have hv := π.axioms_valid s hs
    rw [hr] at hv
    have hmem : c ∈ phpCNF n := of_decide_eq_true hv
    dsimp only [phpCNF] at hmem
    rcases List.mem_append.mp hmem with htot | hinj
    · exfalso
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp htot
      have hsw := maxWidth_le_circStepsWidth hs
      rw [hr] at hsw
      dsimp only [CircResRule.maxWidth] at hsw
      rw [CClause.ofClause_width] at hsw
      have htw : clauseWidth (phpTotalityClause n i) = n := by
        have hnd : (phpTotalityClause n i).Nodup := by
          dsimp only [phpTotalityClause]
          exact (List.nodup_finRange n).map fun j₁ j₂ heq =>
            (phpVar_inj (congrArg Lit.var heq)).2
        dsimp only [clauseWidth]
        rw [length_dedupLits_of_nodup hnd]
        simp only [phpTotalityClause, List.length_map, List.length_finRange]
      dsimp only [CircResProof.width] at hlt
      omega
    · obtain ⟨i₁, _, h1⟩ := List.mem_flatMap.mp hinj
      obtain ⟨i₂, _, h2⟩ := List.mem_flatMap.mp h1
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h2
      simp [phpInjectivityClause, Clause.eval, Lit.eval, z0]
  -- Construct a valid `CircResProof` of the injectivity-only subformula satisfied by `z0`:
  let subCNF : CNF ((n + 1) * n) := (phpCNF n).filter (fun c => c.eval z0)
  have hsub_sat : subCNF.eval z0 = true :=
    (CNF.eval_eq_true_iff subCNF z0).mpr fun c hc => (List.mem_filter.mp hc).2
  let πSub : CircResProof subCNF :=
    { steps := π.steps
      flows_pos := π.flows_pos
      axioms_valid := fun s hs => by
        cases hr : s.rule with
        | axiomRule c =>
            have hv := π.axioms_valid s hs
            rw [hr] at hv
            have hmem : c ∈ subCNF :=
              List.mem_filter.mpr ⟨of_decide_eq_true hv, hno_tot s hs c hr⟩
            exact decide_eq_true hmem
        | split _ _ => rfl
        | symRes _ _ => rfl
        | weaken _ _ => rfl
      empty_net_pos := π.empty_net_pos
      nonempty_balanced := π.nonempty_balanced }
  have hunsat := circRes_sound πSub z0
  rw [hsub_sat] at hunsat
  cases hunsat

/-- **Unconditional Linear `CircRes` Width Lower Bound on Atserias–Maneva CFI Graph Isomorphism
(`cfi_circRes_width_lb`):**
For every `n ≥ 256`, every `CircResProof` of the non-isomorphic CFI expander pair
`graphIsoCNF (cfiExpanderGraph0 n) (cfiExpanderGraph1 n)` requires width `n / 256 ≤ π.width + 1`
(`Ω(N)` linear in vertex count `N ≤ 182 * n`). -/
theorem cfi_circRes_width_lb (n : Nat) (hn : 256 ≤ n) :
    let G₀ := AtseriasManevaCFISheraliAdamsLowerBound.cfiExpanderGraph0 n (by omega)
    let G₁ := AtseriasManevaCFISheraliAdamsLowerBound.cfiExpanderGraph1 n (by omega)
    ∀ π : CircResProof (AtseriasManevaSAToCountingLogicSandwich.graphIsoCNF G₀ G₁),
      n / 256 ≤ π.width + 1 := by
  intro G₀ G₁ π
  have hcfi := (AtseriasManevaCFISheraliAdamsLowerBound.atserias_maneva_cfi_linear_sa_lower_bound
    n hn).2.2.2.2.2.2.2.2.2
  exact Nat.le_trans (hcfi (circResToSA π)) (circRes_to_sheraliAdams π).1

/-- **Unconditional `Ω(n)` (`Ω(√N)`) `CircRes` Width Lower Bound on Galesi–Lauria `GT_n`
(`gt_circRes_width_lb`):**
For every `n ≥ 2`, every `CircResProof (gtCNF n)` requires width `(n + 1) / 4 ≤ π.width`. -/
theorem gt_circRes_width_lb {n : Nat} (hn : 2 ≤ n)
    (π : CircResProof (OrderingPrincipleSeparation.gtCNF n)) :
    (n + 1) / 4 ≤ π.width := by
  have h1 := GalesiLauriaPCDegreeOptimalityLB.gtCNF_sa_rank_lb hn (circResToSA π)
  have h2 := (circRes_to_sheraliAdams π).1
  omega

/-- **Unconditional `2^Ω(n)` Exponential `CircRes` Size Lower Bound on Explicit Expander
`𝔽₂`-Linear Systems (`expander_circRes_exp_size_lb`):**
There exists a universal constant `C ≥ 1` such that for every `n ≥ C` and every inconsistent
right-hand side `b`, every `CircResProof` of `f2LinearSystemCNF (explicitExpanderMat n) b`
satisfies `2 ^ (n / C) ≤ 4 * π.size` (hence `2 ^ (n / C) ≤ 4 * π.bitSize`). -/
theorem expander_circRes_exp_size_lb :
    ∃ C : Nat, 1 ≤ C ∧ ∀ (n : Nat) (_hn : C ≤ n) (b : Fin (2 * n) → Bool),
      (∀ x : Fin n → Bool,
        ExtendedFregeTFNPWitnessing.f2MatVec (ABSRWGenerator.explicitExpanderMat n) x ≠ b) →
      (AC02FregeWRPBarrier.f2LinearSystemCNF
        (ABSRWGenerator.explicitExpanderMat n) b).Unsatisfiable ∧
      ∀ π : CircResProof (AC02FregeWRPBarrier.f2LinearSystemCNF
          (ABSRWGenerator.explicitExpanderMat n) b),
        2 ^ (n / C) ≤ 4 * π.size ∧ 2 ^ (n / C) ≤ 4 * π.bitSize := by
  obtain ⟨C, hC, hmain⟩ := ExpanderSoSLowerBounds.expander_sa_exp_size_lb
  refine ⟨C, hC, fun n hn b hunsat => ?_⟩
  obtain ⟨hcnf_unsat, hlb⟩ := hmain n hn b hunsat
  refine ⟨hcnf_unsat, fun π => ?_⟩
  have h1 := (hlb (circResToSA π)).1
  have h2 := (circRes_to_sheraliAdams π).2.1
  have hsz := Nat.le_trans h1 h2
  exact ⟨hsz, Nat.le_trans hsz (Nat.mul_le_mul_left 4 π.size_le_bitSize)⟩

end PNP.CircularResolutionToSheraliAdams
