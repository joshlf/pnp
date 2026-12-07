/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PRWithoutNewVarsEquiv
import PNP.BitPigeonholeCPLowerBound

/-!
# Substitution Redundancy & Deletion-Based Interference Systems Without New Variables

This module develops the clausal proof systems studied by Samuel R. Buss and Neil Thapen,
*"DRAT and Propagation Redundancy Proofs Without New Variables"* (*SAT* 2019; *Logical Methods in
Computer Science* 17(2):12, 2021, `doi:10.23638/LMCS-17(2:12)2021`), on top of the `RUP` / `RAT` /
`SPR` / `PR` infrastructure of `PNP.ExtendedResAndPRCore`.

## Main Results

1. **Substitutions & Substitution Redundancy (`SR`, Buss–Thapen Definition 1.13):**
   - `LitSubst n` maps each variable to a Boolean constant or a literal; `substLit`, the reduction
     `reduceCNFSubst σ F` (`F|_σ`), and the pull-back assignment `composeAssign α σ`.
   - Exact pull-back identity `eval_reduceCNFSubst_eq_composeAssign`
     (`(F|_σ)(α) = F(α ∘ σ)`, Buss–Thapen Lemma 1.1).
   - `SRStep F C σ` (`σ ⊨ C` and `F ∧ ¬C ⊢_1 F|_σ` via `RUP` certificates for `C ∨ D'`),
     `srStep_preserves_sat` (Buss–Thapen Theorem 1.15), and the exact embedding
     `prStep_to_srStep` of propagation redundancy (`reduceCNFSubst_toSubst`).
2. **Proof Systems Without New Variables, With & Without Deletion (Buss–Thapen Definitions 1.16–1.18):**
   - Deletion-free `SR⁻` (`SRProof`) beside the existing `RAT⁻` / `SPR⁻` / `PR⁻` systems.
   - Generic clause-addition rules (`AddRule`) and deletion proofs (`DelProof`), instantiated as
     `DRAT⁻`, `DSPR⁻`, `DPR⁻`, `DSR⁻`, all over the fixed variable universe `Fin n` of the input.
   - Unconditional soundness of all eight systems and the embedding chains
     `RUP ≤_p RAT⁻ ≤_p SPR⁻ ≤_p PR⁻ ≤_p SR⁻ ≤_p DSR⁻` and
     `RAT⁻ ≤_p DRAT⁻ ≤_p DSPR⁻ ≤_p DPR⁻ ≤_p DSR⁻` (`deletion_substitution_embedding_chains`).
3. **Bit Pigeonhole Principle (`bitPHPCNF m`, Buss–Thapen §4.2):** `2 ^ m + 1` pigeons, `2 ^ m`
   holes, `m` bit variables per pigeon, and one width-`2m` clause per pair of pigeons and hole;
   unsatisfiability (`bitPHPCNF_unsat`) and a polynomial clause count (`bitPHPCNF_length`).

## Conventions

"Without new variables" means every clause and witness ranges over the variable universe `Fin n`
of the input formula (as in `PNP.ExtendedResAndPRCore`). The separate predicate
`clauseVarsInCNF` records the stricter syntactic reading; for `bitPHPCNF m` with `m ≥ 1` every
variable occurs syntactically (`occursInCNF_bitPHPCNF`), so the two readings coincide there.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

namespace PNP.BussThapen

open PNP.FiniteSearch
open PNP.SATCertificate hiding Word
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing hiding Word
open PNP.BussFregePHP
open PNP.OptimalProofSystems
open PNP.ExtendedResAndPR

private theorem ite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : p) :
    (if p then a else b) = a := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

private theorem ite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a b : α} (hp : ¬p) :
    (if p then a else b) = b := by
  cases inst with
  | isTrue h => exact absurd h hp
  | isFalse _ => rfl

private theorem dite_pos_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : p) : (if h : p then a h else b h) = a hp := by
  cases inst with
  | isTrue _ => rfl
  | isFalse h => exact absurd hp h

private theorem dite_neg_eq {α : Type} {p : Prop} [inst : Decidable p] {a : p → α} {b : ¬p → α}
    (hp : ¬p) : (if h : p then a h else b h) = b hp := by
  cases inst with
  | isTrue h => exact absurd h hp
  | isFalse _ => rfl

/-! ## Section 1: Substitutions and Substitution Redundancy (`SR`) -/

/-- Image of a variable under a substitution: a Boolean constant or a literal. -/
inductive SubstVal (n : Nat) where
  | const (b : Bool)
  | ofLit (l : Lit n)
  deriving DecidableEq, Repr

/-- Substitution over `Fin n` (Buss–Thapen §1.1), mapping each variable to `SubstVal n`. -/
abbrev LitSubst (n : Nat) := Fin n → SubstVal n

/-- Complement of a substitution value. -/
def SubstVal.neg {n : Nat} : SubstVal n → SubstVal n
  | .const b => .const (!b)
  | .ofLit l => .ofLit l.neg

/-- Value of a substitution value under a total assignment. -/
def SubstVal.eval {n : Nat} (α : Assignment n) : SubstVal n → Bool
  | .const b => b
  | .ofLit l => l.eval α

/-- Evaluating a complemented substitution value negates its value. -/
@[simp] theorem SubstVal.eval_neg {n : Nat} (α : Assignment n) (s : SubstVal n) :
    s.neg.eval α = !(s.eval α) := by
  cases s with
  | const b => rfl
  | ofLit l => exact lit_eval_neg l α

/-- Image of a literal under a substitution (`σ(x)` for `x`, `¬σ(x)` for `¬x`). -/
def substLit {n : Nat} (σ : LitSubst n) (l : Lit n) : SubstVal n :=
  if l.sign then σ l.var else (σ l.var).neg

/-- Pull-back assignment `α ∘ σ`: variable `v` receives the value of `σ v` under `α`. -/
def composeAssign {n : Nat} (α : Assignment n) (σ : LitSubst n) : Assignment n :=
  fun v => (σ v).eval α

/-- Literal-level pull-back: `l(α ∘ σ) = σ(l)(α)`. -/
theorem lit_eval_composeAssign {n : Nat} (α : Assignment n) (σ : LitSubst n) (l : Lit n) :
    l.eval (composeAssign α σ) = (substLit σ l).eval α := by
  rcases l with ⟨v, (_ | _)⟩ <;> dsimp only [Lit.eval, composeAssign, substLit]
  · rw [ite_neg_eq (by decide), SubstVal.eval_neg]
    cases (σ v).eval α <;> rfl
  · rw [ite_pos_eq rfl]
    cases (σ v).eval α <;> rfl

/-- Literal part of a substitution image (`none` for constants). -/
def litImage {n : Nat} (σ : LitSubst n) (l : Lit n) : Option (Lit n) :=
  match substLit σ l with
  | .ofLit m => some m
  | .const _ => none

/-- Test whether `σ` maps literal `l` to the constant `true`. -/
def mapsToTrue {n : Nat} (σ : LitSubst n) (l : Lit n) : Bool :=
  substLit σ l == .const true

/-- Clause restriction `D|_σ` under a substitution: `none` if some literal of `D` is mapped to `true`,
otherwise the literal images with false constants removed. -/
def reduceClauseSubst {n : Nat} (σ : LitSubst n) (D : Clause n) : Option (Clause n) :=
  if D.any (mapsToTrue σ) then none else some (D.filterMap (litImage σ))

/-- CNF restriction `F|_σ = {D|_σ : D ∈ F, σ ⊭ D}`. -/
def reduceCNFSubst {n : Nat} (σ : LitSubst n) (F : CNF n) : CNF n :=
  F.filterMap (reduceClauseSubst σ)

/-- If `substLit σ l` is not the constant `true`, it evaluates to `true` under `α` only via a literal
image. -/
private theorem substLit_eval_true_cases {n : Nat} {σ : LitSubst n} {l : Lit n} {α : Assignment n}
    (hnt : mapsToTrue σ l = false) (hev : (substLit σ l).eval α = true) :
    ∃ m, litImage σ l = some m ∧ m.eval α = true := by
  dsimp only [mapsToTrue, litImage] at hnt ⊢
  cases hs : substLit σ l with
  | const b =>
      rw [hs] at hnt hev
      cases b
      · cases hev
      · cases hnt
  | ofLit m =>
      rw [hs] at hev
      exact ⟨m, rfl, hev⟩

/-- Clause-level pull-back for an unsatisfied clause:
`(D|_σ)(α) = D(α ∘ σ)` whenever no literal of `D` is mapped to `true`. -/
theorem eval_filterMap_litImage {n : Nat} (σ : LitSubst n) (D : Clause n) (α : Assignment n)
    (hno : D.any (mapsToTrue σ) = false) :
    Clause.eval (D.filterMap (litImage σ)) α = D.eval (composeAssign α σ) := by
  apply Bool.eq_iff_iff.mpr
  rw [Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  constructor
  · rintro ⟨m, hm, hme⟩
    obtain ⟨l, hl, himg⟩ := List.mem_filterMap.mp hm
    refine ⟨l, hl, ?_⟩
    rw [lit_eval_composeAssign]
    dsimp only [litImage] at himg
    cases hs : substLit σ l with
    | const b => rw [hs] at himg; cases himg
    | ofLit m' =>
        rw [hs] at himg
        injection himg with hmm
        subst hmm
        exact hme
  · rintro ⟨l, hl, hle⟩
    rw [lit_eval_composeAssign] at hle
    have hnt : mapsToTrue σ l = false := by
      cases h : mapsToTrue σ l with
      | false => rfl
      | true =>
          have : D.any (mapsToTrue σ) = true := List.any_eq_true.mpr ⟨l, hl, h⟩
          rw [hno] at this; cases this
    obtain ⟨m, hm, hme⟩ := substLit_eval_true_cases hnt hle
    exact ⟨m, List.mem_filterMap.mpr ⟨l, hl, hm⟩, hme⟩

/-- A clause with a literal mapped to `true` is satisfied by every pull-back `α ∘ σ`. -/
theorem eval_composeAssign_of_mapsToTrue {n : Nat} {σ : LitSubst n} {D : Clause n}
    (h : D.any (mapsToTrue σ) = true) (α : Assignment n) :
    D.eval (composeAssign α σ) = true := by
  obtain ⟨l, hl, ht⟩ := List.any_eq_true.mp h
  refine (Clause.eval_eq_true_iff D _).mpr ⟨l, hl, ?_⟩
  rw [lit_eval_composeAssign]
  dsimp only [mapsToTrue] at ht
  rw [beq_iff_eq.mp ht]
  rfl

/-- **Substitution pull-back identity (Buss–Thapen Lemma 1.1):**
`(F|_σ)(α) = F(α ∘ σ)` for every CNF `F`, substitution `σ`, and assignment `α`. -/
theorem eval_reduceCNFSubst_eq_composeAssign {n : Nat} (σ : LitSubst n) (F : CNF n)
    (α : Assignment n) :
    (reduceCNFSubst σ F).eval α = F.eval (composeAssign α σ) := by
  induction F with
  | nil => rfl
  | cons D Ds ih =>
      dsimp only [reduceCNFSubst, List.filterMap_cons, reduceClauseSubst]
      cases hD : D.any (mapsToTrue σ) with
      | true =>
          rw [ite_pos_eq rfl]
          change CNF.eval (reduceCNFSubst σ Ds) α =
            (D.eval (composeAssign α σ) && CNF.eval Ds (composeAssign α σ))
          rw [eval_composeAssign_of_mapsToTrue hD α, Bool.true_and]
          exact ih
      | false =>
          rw [ite_neg_eq (by decide)]
          change (Clause.eval (D.filterMap (litImage σ)) α && CNF.eval (reduceCNFSubst σ Ds) α) =
            (D.eval (composeAssign α σ) && CNF.eval Ds (composeAssign α σ))
          rw [ih, eval_filterMap_litImage σ D α hD]

/-- Clause-level semantic satisfaction `σ ⊨ C` (Buss–Thapen §1.1): some literal of `C` is mapped
to `true`, or the literal image `σ(C)` is tautological. -/
def substSatClause {n : Nat} (σ : LitSubst n) (C : Clause n) : Bool :=
  C.any (mapsToTrue σ) || isTautClause (C.filterMap (litImage σ))

/-- A tautological clause is satisfied by every assignment. -/
theorem eval_of_isTautClause {n : Nat} {C : Clause n} (h : isTautClause C = true)
    (α : Assignment n) : C.eval α = true := by
  obtain ⟨l, hl, hnl⟩ := List.any_eq_true.mp h
  cases hle : l.eval α with
  | true => exact (Clause.eval_eq_true_iff C α).mpr ⟨l, hl, hle⟩
  | false =>
      refine (Clause.eval_eq_true_iff C α).mpr ⟨l.neg, memBool_iff.mp hnl, ?_⟩
      rw [lit_eval_neg, hle]; rfl

/-- If `σ ⊨ C`, then every pull-back `α ∘ σ` satisfies `C`. -/
theorem eval_composeAssign_of_substSatClause {n : Nat} {σ : LitSubst n} {C : Clause n}
    (h : substSatClause σ C = true) (α : Assignment n) :
    C.eval (composeAssign α σ) = true := by
  dsimp only [substSatClause] at h
  cases hany : C.any (mapsToTrue σ) with
  | true => exact eval_composeAssign_of_mapsToTrue hany α
  | false =>
      rw [hany, Bool.false_or] at h
      rw [← eval_filterMap_litImage σ C α hany]
      exact eval_of_isTautClause h α

/-- **Substitution Redundancy Step (`SRStep F C σ`, Buss–Thapen Definition 1.13):** a substitution
`σ` over `Fin n` with `σ ⊨ C` together with `RUP` certificates witnessing `F ⊢_1 C ∨ D'` for every
`D' ∈ F|_σ` (equivalently `F|_{¬C} ⊢_1 F|_σ`, Buss–Thapen Lemma 1.5). -/
structure SRStep {n : Nat} (F : CNF n) (C : Clause n) (σ : LitSubst n) where
  sat_clause : substSatClause σ C = true
  certs : List (Clause n × RUPCert n)
  valid_certs :
    (reduceCNFSubst σ F).all (fun D' =>
      certs.any (fun p => decide (p.1 = D') && p.2.isValid F (C ++ D'))) = true

/-- Satisfiability of a CNF (existence of a satisfying total assignment). -/
def CNFSat {n : Nat} (F : CNF n) : Prop :=
  ∃ α : Assignment n, F.eval α = true

/-- Repair lemma for `SRStep`: if `α ⊨ F` and `α ⊭ C`, then `α ∘ σ ⊨ C ∧ F`. -/
theorem srStep_repair {n : Nat} {F : CNF n} {C : Clause n} {σ : LitSubst n}
    (st : SRStep F C σ) (α : Assignment n) (hF : F.eval α = true) (hC : C.eval α = false) :
    C.eval (composeAssign α σ) = true ∧ F.eval (composeAssign α σ) = true := by
  refine ⟨eval_composeAssign_of_substSatClause st.sat_clause α, ?_⟩
  rw [← eval_reduceCNFSubst_eq_composeAssign σ F α, CNF.eval_eq_true_iff]
  intro D' hD'
  have hall := List.all_eq_true.mp st.valid_certs D' hD'
  obtain ⟨⟨p1, cert⟩, _, hpair⟩ := List.any_eq_true.mp hall
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
  have hcert : cert.isValid F (C ++ D') = true := hpair.1 ▸ hpair.2
  have hCD := rupCert_sound hcert α hF
  obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff (C ++ D') α).mp hCD
  rcases List.mem_append.mp hl with hlC | hlD'
  · have htrue : C.eval α = true := (Clause.eval_eq_true_iff C α).mpr ⟨l, hlC, hle⟩
    rw [hC] at htrue; cases htrue
  · exact (Clause.eval_eq_true_iff D' α).mpr ⟨l, hlD', hle⟩

/-- **Satisfiability preservation of `SR` (Buss–Thapen Theorem 1.15, `srStep_preserves_sat`):**
`F` is satisfiable iff `C :: F` is, constructively via the pull-back `α ∘ σ`. -/
theorem srStep_preserves_sat {n : Nat} {F : CNF n} {C : Clause n} {σ : LitSubst n}
    (st : SRStep F C σ) : CNFSat F ↔ CNFSat (C :: F) := by
  constructor
  · rintro ⟨α, hF⟩
    cases hC : C.eval α with
    | true => exact ⟨α, by change (C.eval α && F.eval α) = true; rw [hC, hF]; rfl⟩
    | false =>
        obtain ⟨h1, h2⟩ := srStep_repair st α hF hC
        exact ⟨composeAssign α σ,
          by change (C.eval (composeAssign α σ) && F.eval (composeAssign α σ)) = true; rw [h1, h2]; rfl⟩
  · rintro ⟨β, hCF⟩
    change (C.eval β && F.eval β) = true at hCF
    exact ⟨β, (Bool.and_eq_true_iff.mp hCF).2⟩

/-- Partial assignments as substitutions: assigned variables go to constants, the rest are fixed. -/
def PartialAssign.toSubst {n : Nat} (ω : PartialAssign n) : LitSubst n :=
  fun v => match ω v with
    | some b => .const b
    | none => .ofLit ⟨v, true⟩

/-- Literal image of a partial assignment viewed as a substitution. -/
theorem substLit_toSubst {n : Nat} (ω : PartialAssign n) (l : Lit n) :
    substLit (PartialAssign.toSubst ω) l =
      match ω l.var with
      | some b => .const (b == l.sign)
      | none => .ofLit l := by
  rcases l with ⟨v, (_ | _)⟩ <;> dsimp only [substLit, PartialAssign.toSubst]
  · rw [ite_neg_eq (by decide)]
    cases ω v with
    | some b => cases b <;> rfl
    | none => rfl
  · rw [ite_pos_eq rfl]
    cases ω v with
    | some b => cases b <;> rfl
    | none => rfl

/-- `mapsToTrue` for `toSubst ω` is exactly "`ω` satisfies the literal". -/
theorem mapsToTrue_toSubst {n : Nat} (ω : PartialAssign n) (l : Lit n) :
    mapsToTrue (PartialAssign.toSubst ω) l = (ω l.var == some l.sign) := by
  dsimp only [mapsToTrue]
  rw [substLit_toSubst]
  cases ω l.var with
  | none => rfl
  | some b => cases b <;> cases l.sign <;> rfl

/-- The `SR` clause restriction under `toSubst ω` coincides with the `PR` restriction under `ω`. -/
theorem reduceClauseSubst_toSubst {n : Nat} (ω : PartialAssign n) (D : Clause n) :
    reduceClauseSubst (PartialAssign.toSubst ω) D = reduceClause ω D := by
  have hany : D.any (mapsToTrue (PartialAssign.toSubst ω)) =
      D.any (fun l => ω l.var == some l.sign) := by
    congr 1; funext l; exact mapsToTrue_toSubst ω l
  have hfm : ∀ (E : Clause n), (∀ l ∈ E, ω l.var ≠ some l.sign) →
      E.filterMap (litImage (PartialAssign.toSubst ω)) =
        E.filter (fun l => !(l.falsifiedBy ω)) := by
    intro E
    induction E with
    | nil => intro _; rfl
    | cons l ls ih =>
        intro hE
        have hl := hE l List.mem_cons_self
        have hrest := ih (fun m hm => hE m (List.mem_cons_of_mem _ hm))
        rw [List.filterMap_cons, List.filter_cons, hrest]
        dsimp only [litImage, Lit.falsifiedBy]
        rw [substLit_toSubst]
        rcases Option.eq_none_or_eq_some (ω l.var) with hω | ⟨b, hω⟩
        · simp only [hω]; rfl
        · rw [hω] at hl
          have hb : b = !l.sign := by
            cases b <;> cases hs : l.sign <;> first | rfl | exact absurd (by rw [hs]) hl
          subst hb
          simp only [hω, beq_self_eq_true, Bool.not_true]
          rfl
  unfold reduceClauseSubst reduceClause
  rw [hany]
  by_cases h : D.any (fun l => ω l.var == some l.sign) = true
  · have hev : evalClausePartial ω D = some true := by
      unfold evalClausePartial; rw [ite_pos_eq h]
    rw [ite_pos_eq h, hev]; rfl
  · have hev : (evalClausePartial ω D == some true) = false := by
      unfold evalClausePartial; rw [ite_neg_eq h]; cases D.falsifiedBy ω <;> rfl
    have hno : ∀ l ∈ D, ω l.var ≠ some l.sign := fun l hl heq =>
      h (List.any_eq_true.mpr ⟨l, hl, beq_iff_eq.mpr heq⟩)
    rw [ite_neg_eq h, hev, ite_neg_eq (by decide), hfm D hno]

/-- The `SR` CNF restriction under `toSubst ω` is literally the `PR` restriction `reduceCNF ω F`. -/
theorem reduceCNFSubst_toSubst {n : Nat} (ω : PartialAssign n) (F : CNF n) :
    reduceCNFSubst (PartialAssign.toSubst ω) F = reduceCNF ω F := by
  dsimp only [reduceCNFSubst, reduceCNF]
  congr 1
  funext D
  exact reduceClauseSubst_toSubst ω D

/-- `ω ⊨ C` (`evalClausePartial ω C = some true`) implies `toSubst ω ⊨ C`. -/
theorem substSatClause_toSubst {n : Nat} {ω : PartialAssign n} {C : Clause n}
    (h : evalClausePartial ω C = some true) :
    substSatClause (PartialAssign.toSubst ω) C = true := by
  obtain ⟨l, hl, hlv⟩ := (evalClausePartial_eq_some_true_iff ω C).mp h
  dsimp only [substSatClause]
  have : C.any (mapsToTrue (PartialAssign.toSubst ω)) = true :=
    List.any_eq_true.mpr ⟨l, hl, by rw [mapsToTrue_toSubst, hlv]; exact beq_self_eq_true _⟩
  rw [this, Bool.true_or]

/-- **`PR` is a special case of `SR` (`prStep_to_srStep`, Buss–Thapen §1.2):** a `PRStep F C ω`
is an `SRStep F C (toSubst ω)` with the identical certificate list. -/
def prStep_to_srStep {n : Nat} {F : CNF n} {C : Clause n} {ω : PartialAssign n}
    (st : PRStep F C ω) : SRStep F C (PartialAssign.toSubst ω) where
  sat_clause := substSatClause_toSubst st.sat_clause
  certs := st.certs
  valid_certs := by rw [reduceCNFSubst_toSubst]; exact st.valid_certs

/-! ## Section 2: Proof Systems Without New Variables, With and Without Deletion -/

/-- Single line of a deletion-free `SR⁻` derivation: a `RUP` step or an `SR` step. -/
inductive SRLine (n : Nat) where
  | rup (C : Clause n) (cert : RUPCert n)
  | sr (C : Clause n) (σ : LitSubst n) (certs : List (Clause n × RUPCert n))

/-- Clause added by an `SRLine`. -/
def SRLine.clause {n : Nat} : SRLine n → Clause n
  | .rup C _ => C
  | .sr C _ _ => C

/-- Certificate size of an `SRLine` (same measure as `PRLine.size`). -/
def SRLine.size {n : Nat} : SRLine n → Nat
  | .rup _ cert => cert.size
  | .sr _ _ certs => certsSize certs + 1

/-- Local validity of an `SRLine` relative to the current CNF `F`. -/
def SRLine.isValid {n : Nat} (F : CNF n) : SRLine n → Bool
  | .rup C cert => cert.isValid F C
  | .sr C σ certs =>
      substSatClause σ C &&
      (reduceCNFSubst σ F).all (fun D' =>
        certs.any (fun p => decide (p.1 = D') && p.2.isValid F (C ++ D')))

/-- Appending a clause true under `α` to a CNF true under `α` keeps it true. -/
theorem eval_append_singleton {n : Nat} {F : CNF n} {C : Clause n} {α : Assignment n}
    (hF : F.eval α = true) (hC : C.eval α = true) : (F ++ [C]).eval α = true := by
  refine (CNF.eval_eq_true_iff _ α).mpr fun D hD => ?_
  rcases List.mem_append.mp hD with h1 | h2
  · exact (CNF.eval_eq_true_iff F α).mp hF D h1
  · obtain rfl := List.mem_singleton.mp h2; exact hC

/-- Satisfiability preservation of a single valid `RUP` step. -/
theorem rup_preserves_sat {n : Nat} {F : CNF n} {C : Clause n} {cert : RUPCert n}
    (hv : cert.isValid F C = true) (α : Assignment n) (hF : F.eval α = true) :
    ∃ β : Assignment n, (F ++ [C]).eval β = true :=
  ⟨α, eval_append_singleton hF (rupCert_sound hv α hF)⟩

/-- Satisfiability preservation of a single valid `PR` step. -/
theorem pr_preserves_sat {n : Nat} {F : CNF n} {C : Clause n} {ω : PartialAssign n}
    (st : PRStep F C ω) (α : Assignment n) (hF : F.eval α = true) :
    ∃ β : Assignment n, (F ++ [C]).eval β = true := by
  rcases prStep_preserves_sat st α hF with ⟨hC, hF'⟩ | ⟨hC, hF'⟩
  · exact ⟨α, eval_append_singleton hF' hC⟩
  · exact ⟨patchAssign α ω, eval_append_singleton hF' hC⟩

/-- Satisfiability preservation of a single valid `SR` step. -/
theorem sr_preserves_sat {n : Nat} {F : CNF n} {C : Clause n} {σ : LitSubst n}
    (st : SRStep F C σ) (α : Assignment n) (hF : F.eval α = true) :
    ∃ β : Assignment n, (F ++ [C]).eval β = true := by
  cases hC : C.eval α with
  | true => exact ⟨α, eval_append_singleton hF hC⟩
  | false =>
      obtain ⟨h1, h2⟩ := srStep_repair st α hF hC
      exact ⟨composeAssign α σ, eval_append_singleton h2 h1⟩

/-- **Abstract clause-addition rule:** a line type with its added clause, size, a Boolean validity
check against the current CNF, and a proof that valid lines preserve satisfiability. -/
structure AddRule where
  Line : Nat → Type
  clause : ∀ {n : Nat}, Line n → Clause n
  size : ∀ {n : Nat}, Line n → Nat
  isValid : ∀ {n : Nat}, CNF n → Line n → Bool
  preserves : ∀ {n : Nat} {F : CNF n} {l : Line n}, isValid F l = true →
    ∀ α : Assignment n, F.eval α = true → ∃ β : Assignment n, (F ++ [clause l]).eval β = true

/-- `RAT` lines (`RATLine`) as an `AddRule`. -/
abbrev ratRule : AddRule where
  Line := RATLine
  clause := RATLine.clause
  size := RATLine.size
  isValid := RATLine.isValid
  preserves := by
    intro n F l hv α hF
    cases l with
    | rup C cert => exact rup_preserves_sat hv α hF
    | rat C ℓ certs =>
        have hm : ℓ ∈ C := memBool_iff.mp (Bool.and_eq_true_iff.mp hv).1
        have hc := (Bool.and_eq_true_iff.mp hv).2
        exact pr_preserves_sat (ratStep_to_sprStep ⟨hm, certs, hc⟩).2.toPRStep α hF

/-- `SPR` lines (`SPRLine`) as an `AddRule`. -/
abbrev sprRule : AddRule where
  Line := SPRLine
  clause := SPRLine.clause
  size := SPRLine.size
  isValid := SPRLine.isValid
  preserves := by
    intro n F l hv α hF
    cases l with
    | rup C cert => exact rup_preserves_sat hv α hF
    | spr C ω certs =>
        simp only [SPRLine.isValid, Bool.and_eq_true] at hv
        exact pr_preserves_sat ⟨beq_iff_eq.mp hv.1.2, certs, hv.2⟩ α hF

/-- `PR` lines (`PRLine`) as an `AddRule`. -/
abbrev prRule : AddRule where
  Line := PRLine
  clause := PRLine.clause
  size := PRLine.size
  isValid := PRLine.isValid
  preserves := by
    intro n F l hv α hF
    cases l with
    | rup C cert => exact rup_preserves_sat hv α hF
    | pr C ω certs =>
        simp only [PRLine.isValid, Bool.and_eq_true] at hv
        exact pr_preserves_sat ⟨beq_iff_eq.mp hv.1, certs, hv.2⟩ α hF

/-- `SR` lines (`SRLine`) as an `AddRule`. -/
abbrev srRule : AddRule where
  Line := SRLine
  clause := SRLine.clause
  size := SRLine.size
  isValid := SRLine.isValid
  preserves := by
    intro n F l hv α hF
    cases l with
    | rup C cert => exact rup_preserves_sat hv α hF
    | sr C σ certs =>
        simp only [SRLine.isValid, Bool.and_eq_true] at hv
        exact sr_preserves_sat ⟨hv.1, certs, hv.2⟩ α hF

/-- Sequential validity of deletion-free `R`-lines starting from `F`. -/
def addLinesValid (R : AddRule) {n : Nat} : CNF n → List (R.Line n) → Bool
  | _, [] => true
  | F, l :: ls => R.isValid F l && addLinesValid R (F ++ [R.clause l]) ls

/-- **Deletion-free refutation for rule `R` without new variables:** `R`-lines over `Fin n` whose
last added clause is `[]`. -/
structure AddProof (R : AddRule) {n : Nat} (cnf : CNF n) where
  lines : List (R.Line n)
  valid : addLinesValid R cnf lines = true
  nonempty : lines ≠ []
  last_nil : R.clause (lines.getLast nonempty) = []

/-- Size of an `AddProof` (sum of line sizes). -/
def AddProof.size {R : AddRule} {n : Nat} {cnf : CNF n} (π : AddProof R cnf) : Nat :=
  π.lines.foldl (fun acc l => acc + R.size l) 0

/-- Unconditional soundness of deletion-free `R`-refutations. -/
theorem addProof_sound {R : AddRule} {n : Nat} {cnf : CNF n} (π : AddProof R cnf) :
    cnf.Unsatisfiable := by
  intro α
  cases hα : cnf.eval α with
  | false => rfl
  | true =>
      exfalso
      have hinv : ∀ (ls : List (R.Line n)) (F : CNF n) (hne : ls ≠ []),
          (∃ γ : Assignment n, F.eval γ = true) → addLinesValid R F ls = true →
          ∃ β : Assignment n, (R.clause (ls.getLast hne)).eval β = true := by
        intro ls
        induction ls with
        | nil => intro _ hne; exact False.elim (hne rfl)
        | cons hd tl ih =>
            intro F _ ⟨γ, hγ⟩ hv
            simp only [addLinesValid, Bool.and_eq_true] at hv
            obtain ⟨γ', hγ'⟩ := R.preserves hv.1 γ hγ
            cases tl with
            | nil =>
                exact ⟨γ', (CNF.eval_eq_true_iff _ γ').mp hγ' (R.clause hd)
                  (List.mem_append_right F List.mem_cons_self)⟩
            | cons h2 t2 => exact ih (F ++ [R.clause hd]) (List.cons_ne_nil _ _) ⟨γ', hγ'⟩ hv.2
      obtain ⟨β, hbot⟩ := hinv π.lines cnf π.nonempty ⟨α, hα⟩ π.valid
      rw [π.last_nil] at hbot
      cases hbot

/-- Deletion-free `R`-refutations packaged as a `CNFProofSystem`. -/
def addSystem (R : AddRule) : CNFProofSystem where
  Proof := AddProof R
  size := AddProof.size
  sound := addProof_sound

/-- Line of a deletion-allowed derivation: an `R`-addition or the deletion of a clause. -/
inductive DelLine (R : AddRule) (n : Nat) where
  | add (l : R.Line n)
  | del (C : Clause n)

/-- CNF after executing a `DelLine` (append the added clause, or erase one copy of `C`). -/
def DelLine.next {R : AddRule} {n : Nat} (F : CNF n) : DelLine R n → CNF n
  | .add l => F ++ [R.clause l]
  | .del C => F.erase C

/-- Local validity of a `DelLine` (deletion is always allowed in refutation systems). -/
def DelLine.isValid {R : AddRule} {n : Nat} (F : CNF n) : DelLine R n → Bool
  | .add l => R.isValid F l
  | .del _ => true

/-- Size of a `DelLine` (`1` per deletion). -/
def DelLine.size {R : AddRule} {n : Nat} : DelLine R n → Nat
  | .add l => R.size l
  | .del _ => 1

/-- Test whether a `DelLine` adds the empty clause. -/
def DelLine.addsNil {R : AddRule} {n : Nat} : DelLine R n → Bool
  | .add l => decide (R.clause l = [])
  | .del _ => false

/-- Sequential validity of `DelLine`s starting from `F`. -/
def delLinesValid {R : AddRule} {n : Nat} : CNF n → List (DelLine R n) → Bool
  | _, [] => true
  | F, d :: ds => d.isValid F && delLinesValid (d.next F) ds

/-- **Deletion-allowed refutation for rule `R` without new variables (Buss–Thapen Definition 1.17):**
additions and deletions over `Fin n` whose last line adds `[]`. -/
structure DelProof (R : AddRule) {n : Nat} (cnf : CNF n) where
  lines : List (DelLine R n)
  valid : delLinesValid cnf lines = true
  nonempty : lines ≠ []
  last_nil : (lines.getLast nonempty).addsNil = true

/-- Size of a `DelProof` (sum of line sizes). -/
def DelProof.size {R : AddRule} {n : Nat} {cnf : CNF n} (π : DelProof R cnf) : Nat :=
  π.lines.foldl (fun acc d => acc + d.size) 0

/-- Executing a valid `DelLine` preserves satisfiability. -/
theorem delLine_preserves_sat {R : AddRule} {n : Nat} {F : CNF n} {d : DelLine R n}
    (hv : d.isValid F = true) (α : Assignment n) (hF : F.eval α = true) :
    ∃ β : Assignment n, (d.next F).eval β = true := by
  cases d with
  | add l => exact R.preserves hv α hF
  | del C =>
      refine ⟨α, (CNF.eval_eq_true_iff _ α).mpr fun D hD => ?_⟩
      exact (CNF.eval_eq_true_iff F α).mp hF D (List.mem_of_mem_erase hD)

/-- Every CNF along a valid deletion derivation from a satisfiable start is satisfiable. -/
theorem delLinesValid_sat {R : AddRule} {n : Nat} :
    ∀ (ds : List (DelLine R n)) (F : CNF n), CNFSat F → delLinesValid F ds = true →
      ∀ (d : DelLine R n) (pre post : List (DelLine R n)), ds = pre ++ d :: post →
        CNFSat ((pre ++ [d]).foldl (fun G e => e.next G) F)
  | [], _, _, _, _, pre, post, h => by cases pre <;> cases h
  | e :: es, F, ⟨γ, hγ⟩, hv, d, pre, post, h => by
      simp only [delLinesValid, Bool.and_eq_true] at hv
      obtain ⟨γ', hγ'⟩ := delLine_preserves_sat hv.1 γ hγ
      cases pre with
      | nil =>
          injection h with hde _
          subst hde
          exact ⟨γ', hγ'⟩
      | cons p ps =>
          injection h with hpe hrest
          subst hpe
          exact delLinesValid_sat es (e.next F) ⟨γ', hγ'⟩ hv.2 d ps post hrest

/-- Unconditional soundness of deletion-allowed `R`-refutations. -/
theorem delProof_sound {R : AddRule} {n : Nat} {cnf : CNF n} (π : DelProof R cnf) :
    cnf.Unsatisfiable := by
  intro α
  cases hα : cnf.eval α with
  | false => rfl
  | true =>
      exfalso
      have hsplit := (List.dropLast_append_getLast π.nonempty).symm
      have hsat := delLinesValid_sat π.lines cnf ⟨α, hα⟩ π.valid _ _ [] hsplit
      obtain ⟨β, hβ⟩ := hsat
      have hlast := π.last_nil
      revert hβ hlast
      generalize π.lines.getLast π.nonempty = d
      intro hβ hlast
      cases d with
      | del C => cases hlast
      | add l =>
          have hnil : R.clause l = [] := of_decide_eq_true hlast
          rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at hβ
          have hmem : R.clause l ∈ DelLine.next (List.foldl (fun G e => e.next G) cnf
              π.lines.dropLast) (DelLine.add l) :=
            List.mem_append_right _ List.mem_cons_self
          have hev := (CNF.eval_eq_true_iff _ β).mp hβ _ hmem
          rw [hnil] at hev
          cases hev

/-- Deletion-allowed `R`-refutations packaged as a `CNFProofSystem`. -/
def delSystem (R : AddRule) : CNFProofSystem where
  Proof := DelProof R
  size := DelProof.size
  sound := delProof_sound

/-- `RAT⁻`: `RAT` without new variables and without deletion (the existing `ratSystem`). -/
abbrev ratNoDelSystem : CNFProofSystem := ratSystem
/-- `SPR⁻`: `SPR` without new variables and without deletion (the existing `sprSystem`). -/
abbrev sprNoDelSystem : CNFProofSystem := sprSystem
/-- `PR⁻`: `PR` without new variables and without deletion (the existing `prSystem`). -/
abbrev prNoDelSystem : CNFProofSystem := prSystem
/-- `SR⁻`: substitution redundancy without new variables and without deletion. -/
abbrev srNoDelSystem : CNFProofSystem := addSystem srRule
/-- `DRAT⁻`: `RAT` with deletion, without new variables. -/
abbrev dratNoNewVarsSystem : CNFProofSystem := delSystem ratRule
/-- `DSPR⁻`: `SPR` with deletion, without new variables. -/
abbrev dsprNoNewVarsSystem : CNFProofSystem := delSystem sprRule
/-- `DPR⁻`: `PR` with deletion, without new variables. -/
abbrev dprNoNewVarsSystem : CNFProofSystem := delSystem prRule
/-- `DSR⁻`: `SR` with deletion, without new variables. -/
abbrev dsrNoNewVarsSystem : CNFProofSystem := delSystem srRule

/-- `SR⁻` refutations (deletion-free, over `Fin n`). -/
abbrev SRNoNewVarsProof {n : Nat} (cnf : CNF n) : Type := AddProof srRule cnf
/-- `DRAT⁻` refutations. -/
abbrev DRATNoNewVarsProof {n : Nat} (cnf : CNF n) : Type := DelProof ratRule cnf
/-- `DSPR⁻` refutations. -/
abbrev DSPRNoNewVarsProof {n : Nat} (cnf : CNF n) : Type := DelProof sprRule cnf
/-- `DPR⁻` refutations. -/
abbrev DPRNoNewVarsProof {n : Nat} (cnf : CNF n) : Type := DelProof prRule cnf
/-- `DSR⁻` refutations. -/
abbrev DSRNoNewVarsProof {n : Nat} (cnf : CNF n) : Type := DelProof srRule cnf

/-- Soundness of `SR⁻`. -/
theorem srNoNewVars_sound {n : Nat} {cnf : CNF n} (π : SRNoNewVarsProof cnf) :
    cnf.Unsatisfiable := addProof_sound π
/-- Soundness of `DRAT⁻`. -/
theorem dratNoNewVars_sound {n : Nat} {cnf : CNF n} (π : DRATNoNewVarsProof cnf) :
    cnf.Unsatisfiable := delProof_sound π
/-- Soundness of `DSPR⁻`. -/
theorem dsprNoNewVars_sound {n : Nat} {cnf : CNF n} (π : DSPRNoNewVarsProof cnf) :
    cnf.Unsatisfiable := delProof_sound π
/-- Soundness of `DPR⁻`. -/
theorem dprNoNewVars_sound {n : Nat} {cnf : CNF n} (π : DPRNoNewVarsProof cnf) :
    cnf.Unsatisfiable := delProof_sound π
/-- Soundness of `DSR⁻`. -/
theorem dsrNoNewVars_sound {n : Nat} {cnf : CNF n} (π : DSRNoNewVarsProof cnf) :
    cnf.Unsatisfiable := delProof_sound π

/-! ## Section 3: Polynomial Embeddings Between the Systems -/

/-- Identity conversion of a `RATProof` into a deletion-free `AddProof ratRule`. -/
def ratProof_to_addProof {n : Nat} {cnf : CNF n} (π : RATProof cnf) : AddProof ratRule cnf where
  lines := π.lines
  valid := by
    have h : ∀ (ls : List (RATLine n)) (F : CNF n),
        ratLinesValid F ls = addLinesValid ratRule F ls := by
      intro ls
      induction ls with
      | nil => intro _; rfl
      | cons l ls ih => intro F; simp only [ratLinesValid, addLinesValid, ih]
    rw [← h]; exact π.valid
  nonempty := π.nonempty
  last_nil := π.last_nil

/-- Deletion-free proofs embed into deletion proofs (every line becomes an addition). -/
def addProof_to_delProof {R : AddRule} {n : Nat} {cnf : CNF n} (π : AddProof R cnf) :
    DelProof R cnf where
  lines := π.lines.map DelLine.add
  valid := by
    have h : ∀ (ls : List (R.Line n)) (F : CNF n),
        addLinesValid R F ls = true → delLinesValid F (ls.map DelLine.add) = true := by
      intro ls
      induction ls with
      | nil => intro _ _; rfl
      | cons l ls ih =>
          intro F hv
          simp only [addLinesValid, Bool.and_eq_true] at hv
          simp only [List.map_cons, delLinesValid, DelLine.isValid, DelLine.next, hv.1,
            Bool.true_and]
          exact ih _ hv.2
    exact h π.lines cnf π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    rw [List.getLast_map]
    dsimp only [DelLine.addsNil]
    exact decide_eq_true π.last_nil

/-- `addProof_to_delProof` preserves size exactly. -/
theorem addProof_to_delProof_size {R : AddRule} {n : Nat} {cnf : CNF n} (π : AddProof R cnf) :
    (addProof_to_delProof π).size = π.size := by
  dsimp only [addProof_to_delProof, DelProof.size, AddProof.size]
  suffices h : ∀ (ls : List (R.Line n)) (init : Nat),
      (ls.map DelLine.add).foldl (fun acc d => acc + d.size) init =
        ls.foldl (fun acc l => acc + R.size l) init from h π.lines 0
  intro ls
  induction ls with
  | nil => intro _; rfl
  | cons l ls ih => intro init; exact ih (init + R.size l)

/-- `PR` lines as `SR` lines via `PartialAssign.toSubst`. -/
def prLineToSRLine {n : Nat} : PRLine n → SRLine n
  | .rup C cert => .rup C cert
  | .pr C ω certs => .sr C (PartialAssign.toSubst ω) certs

/-- `prLineToSRLine` preserves clause, validity, and size. -/
theorem prLineToSRLine_spec {n : Nat} (F : CNF n) (l : PRLine n) (hv : l.isValid F = true) :
    (prLineToSRLine l).clause = l.clause ∧ (prLineToSRLine l).isValid F = true ∧
      (prLineToSRLine l).size = l.size := by
  cases l with
  | rup C cert => exact ⟨rfl, hv, rfl⟩
  | pr C ω certs =>
      refine ⟨rfl, ?_, rfl⟩
      simp only [PRLine.isValid, Bool.and_eq_true] at hv
      simp only [prLineToSRLine, SRLine.isValid, Bool.and_eq_true]
      exact ⟨substSatClause_toSubst (beq_iff_eq.mp hv.1), by rw [reduceCNFSubst_toSubst]; exact hv.2⟩

/-- Embed a `PRProof` into an `SR⁻` proof of identical size. -/
def prProof_to_srProof {n : Nat} {cnf : CNF n} (π : PRProof cnf) : SRNoNewVarsProof cnf where
  lines := π.lines.map prLineToSRLine
  valid := by
    have h : ∀ (ls : List (PRLine n)) (F : CNF n),
        prLinesValid F ls = true → addLinesValid srRule F (ls.map prLineToSRLine) = true := by
      intro ls
      induction ls with
      | nil => intro _ _; rfl
      | cons l ls ih =>
          intro F hv
          simp only [prLinesValid, Bool.and_eq_true] at hv
          obtain ⟨hcl, hvl, _⟩ := prLineToSRLine_spec F l hv.1
          simp only [List.map_cons, addLinesValid, Bool.and_eq_true]
          refine ⟨hvl, ?_⟩
          rw [hcl]; exact ih _ hv.2
    exact h π.lines cnf π.valid
  nonempty := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
  last_nil := by
    rw [List.getLast_map]
    have : (prLineToSRLine (π.lines.getLast π.nonempty)).clause =
        (π.lines.getLast π.nonempty).clause := by
      cases π.lines.getLast π.nonempty <;> rfl
    exact this.trans π.last_nil

/-- `prProof_to_srProof` preserves size exactly. -/
theorem prProof_to_srProof_size {n : Nat} {cnf : CNF n} (π : PRProof cnf) :
    (prProof_to_srProof π).size = π.size := by
  dsimp only [prProof_to_srProof, AddProof.size, PRProof.size]
  suffices h : ∀ (ls : List (PRLine n)) (init : Nat),
      (ls.map prLineToSRLine).foldl (fun acc l => acc + srRule.size l) init =
        ls.foldl (fun acc l => acc + l.size) init from h π.lines 0
  intro ls
  induction ls with
  | nil => intro _; rfl
  | cons l ls ih =>
      intro init
      have hsz : srRule.size (prLineToSRLine l) = l.size := by cases l <;> rfl
      rw [List.map_cons, List.foldl_cons, List.foldl_cons, hsz]; exact ih _

/-- Convert one deletion line by an `R → S` line converter `conv` (deletions are kept). -/
def convDelLine {R S : AddRule} (conv : ∀ {n : Nat}, CNF n → R.Line n → S.Line n) {n : Nat}
    (F : CNF n) : DelLine R n → DelLine S n
  | .add l => .add (conv F l)
  | .del C => .del C

/-- Convert a whole deletion derivation, threading the current CNF. -/
def convDelLines {R S : AddRule} (conv : ∀ {n : Nat}, CNF n → R.Line n → S.Line n) {n : Nat} :
    CNF n → List (DelLine R n) → List (DelLine S n)
  | _, [] => []
  | F, d :: ds => convDelLine conv F d :: convDelLines conv (d.next F) ds

private theorem foldl_add_shift {β : Type} (f : β → Nat) :
    ∀ (xs : List β) (init : Nat),
      xs.foldl (fun acc x => acc + f x) init = init + xs.foldl (fun acc x => acc + f x) 0
  | [], init => (Nat.add_zero init).symm
  | x :: xs, init => by
      simp only [List.foldl_cons, Nat.zero_add]
      rw [foldl_add_shift f xs (init + f x), foldl_add_shift f xs (f x), Nat.add_assoc]

/-- Length bound for executing a deletion line. -/
theorem delLine_next_length {R : AddRule} {n : Nat} (F : CNF n) (d : DelLine R n) :
    (d.next F).length ≤ F.length + 1 := by
  cases d with
  | add l => simp only [DelLine.next, List.length_append, List.length_singleton]; omega
  | del C =>
      have := List.length_erase_le (l := F) (a := C)
      simp only [DelLine.next]; omega

/-- Specification of `convDelLines` under a converter that preserves clauses and validity and has
size at most `(|F| + 1) * (size + 1)`. -/
theorem convDelLines_spec {R S : AddRule} (conv : ∀ {n : Nat}, CNF n → R.Line n → S.Line n)
    (hconv : ∀ {n : Nat} (F : CNF n) (l : R.Line n), R.isValid F l = true →
      S.clause (conv F l) = R.clause l ∧ S.isValid F (conv F l) = true ∧
        S.size (conv F l) ≤ (F.length + 1) * (R.size l + 1)) {n : Nat} :
    ∀ (ds : List (DelLine R n)) (F : CNF n), delLinesValid F ds = true →
      delLinesValid F (convDelLines conv F ds) = true ∧
      (convDelLines conv F ds).map DelLine.addsNil = ds.map DelLine.addsNil ∧
      (convDelLines conv F ds).foldl (fun acc d => acc + d.size) 0 ≤
        (F.length + ds.length + 1) * (ds.foldl (fun acc d => acc + d.size) 0 + ds.length)
  | [], _, _ => ⟨rfl, rfl, Nat.zero_le _⟩
  | d :: ds, F, hv => by
      simp only [delLinesValid, Bool.and_eq_true] at hv
      have hnext : (convDelLine conv F d).next F = d.next F ∧
          (convDelLine conv F d).isValid F = true ∧
          (convDelLine conv F d).addsNil = d.addsNil ∧
          (convDelLine conv F d).size ≤ (F.length + 1) * (d.size + 1) := by
        cases d with
        | add l =>
            obtain ⟨hcl, hvl, hsz⟩ := hconv F l hv.1
            refine ⟨?_, hvl, ?_, hsz⟩
            · simp only [convDelLine, DelLine.next, hcl]
            · simp only [convDelLine, DelLine.addsNil, hcl]
        | del C =>
            refine ⟨rfl, rfl, rfl, ?_⟩
            simp only [convDelLine, DelLine.size]
            exact Nat.le_trans (by omega) (Nat.mul_le_mul_right 2 (by omega : 1 ≤ F.length + 1))
      obtain ⟨hnx, hvd, han, hszd⟩ := hnext
      obtain ⟨hv_rest, hmap_rest, hsz_rest⟩ := convDelLines_spec conv hconv ds (d.next F) hv.2
      have hlen := delLine_next_length F d
      refine ⟨?_, ?_, ?_⟩
      · simp only [convDelLines, delLinesValid, hvd, Bool.true_and, hnx]; exact hv_rest
      · simp only [convDelLines, List.map_cons, han, hnx, hmap_rest]
      · simp only [convDelLines, List.foldl_cons, Nat.zero_add, List.length_cons]
        rw [foldl_add_shift, foldl_add_shift (fun d => d.size) ds]
        have hA : (d.next F).length + ds.length + 1 ≤ F.length + (ds.length + 1) + 1 := by omega
        have hrest' := Nat.le_trans hsz_rest (Nat.mul_le_mul_right _ hA)
        have hB : F.length + 1 ≤ F.length + (ds.length + 1) + 1 := by omega
        have hd' := Nat.le_trans hszd (Nat.mul_le_mul_right _ hB)
        have hadd := Nat.add_le_add hd' hrest'
        rw [← Nat.mul_add] at hadd
        exact Nat.le_trans hadd (Nat.mul_le_mul_left _ (by omega))

/-- Convert a deletion proof along a line converter, with a quadratic size bound. -/
def convDelProof {R S : AddRule} (conv : ∀ {n : Nat}, CNF n → R.Line n → S.Line n)
    (hconv : ∀ {n : Nat} (F : CNF n) (l : R.Line n), R.isValid F l = true →
      S.clause (conv F l) = R.clause l ∧ S.isValid F (conv F l) = true ∧
        S.size (conv F l) ≤ (F.length + 1) * (R.size l + 1))
    {n : Nat} {cnf : CNF n} (π : DelProof R cnf) : DelProof S cnf :=
  have hspec := convDelLines_spec conv hconv π.lines cnf π.valid
  have hne : convDelLines conv cnf π.lines ≠ [] := fun h => by
    have hm := hspec.2.1; rw [h, List.map_nil] at hm
    exact π.nonempty (List.map_eq_nil_iff.mp hm.symm)
  { lines := convDelLines conv cnf π.lines
    valid := hspec.1
    nonempty := hne
    last_nil := by
      have hm := congrArg (fun l : List Bool => l.getLast?) hspec.2.1
      have hne1 : (convDelLines conv cnf π.lines).map DelLine.addsNil ≠ [] :=
        fun h => hne (List.map_eq_nil_iff.mp h)
      have hne2 : π.lines.map DelLine.addsNil ≠ [] := fun h => π.nonempty (List.map_eq_nil_iff.mp h)
      rw [List.getLast?_eq_some_getLast hne1, List.getLast?_eq_some_getLast hne2,
        List.getLast_map, List.getLast_map, Option.some.injEq] at hm
      exact hm.trans π.last_nil }

/-- Size bound for `convDelProof`. -/
theorem convDelProof_size {R S : AddRule} (conv : ∀ {n : Nat}, CNF n → R.Line n → S.Line n)
    (hconv : ∀ {n : Nat} (F : CNF n) (l : R.Line n), R.isValid F l = true →
      S.clause (conv F l) = R.clause l ∧ S.isValid F (conv F l) = true ∧
        S.size (conv F l) ≤ (F.length + 1) * (R.size l + 1))
    {n : Nat} {cnf : CNF n} (π : DelProof R cnf) :
    (convDelProof conv hconv π).size ≤
      (cnf.length + π.lines.length + 1) * (π.size + π.lines.length) :=
  (convDelLines_spec conv hconv π.lines cnf π.valid).2.2

/-- If every `R`-line has size `≥ 1`, then the number of lines of a deletion proof is at most its
size. -/
theorem delProof_lines_le_size {R : AddRule} (hpos : ∀ {n : Nat} (l : R.Line n), 1 ≤ R.size l)
    {n : Nat} {cnf : CNF n} (π : DelProof R cnf) : π.lines.length ≤ π.size := by
  have hfold : ∀ (xs : List (DelLine R n)) (init : Nat),
      init + xs.length ≤ xs.foldl (fun acc x => acc + x.size) init := by
    intro xs
    induction xs with
    | nil => intro init; exact Nat.le_of_eq (Nat.add_zero init)
    | cons x xs ih =>
        intro init
        simp only [List.length_cons, List.foldl_cons]
        have hx : 1 ≤ x.size := by cases x with
          | add l => exact hpos l
          | del _ => exact Nat.le_refl 1
        have hrec := ih (init + x.size)
        omega
  have h0 := hfold π.lines 0
  rwa [Nat.zero_add] at h0

/-- Generic `p`-simulation through `convDelProof` for rules with positive line sizes. -/
theorem pSimulates_delSystem_of_conv {R S : AddRule}
    (conv : ∀ {n : Nat}, CNF n → R.Line n → S.Line n)
    (hconv : ∀ {n : Nat} (F : CNF n) (l : R.Line n), R.isValid F l = true →
      S.clause (conv F l) = R.clause l ∧ S.isValid F (conv F l) = true ∧
        S.size (conv F l) ≤ (F.length + 1) * (R.size l + 1))
    (hpos : ∀ {n : Nat} (l : R.Line n), 1 ≤ R.size l) :
    PSimulates (delSystem S) (delSystem R) := by
  refine ⟨2, 2, fun {n cnf} (π : DelProof R cnf) => ⟨convDelProof conv hconv π, ?_⟩⟩
  change (convDelProof conv hconv π).size ≤ 2 * (π.size + cnfSize cnf + n + 2) ^ 2
  have h1 := convDelProof_size conv hconv π
  have hlen := delProof_lines_le_size hpos π
  have hclen : cnf.length ≤ cnfSize cnf := cnf_length_le_cnfSize cnf
  let Z := π.size + cnfSize cnf + n + 2
  have hA : cnf.length + π.lines.length + 1 ≤ Z := by dsimp only [Z]; omega
  have hB : π.size + π.lines.length ≤ 2 * Z := by dsimp only [Z]; omega
  calc (convDelProof conv hconv π).size
      ≤ (cnf.length + π.lines.length + 1) * (π.size + π.lines.length) := h1
    _ ≤ Z * (2 * Z) := Nat.mul_le_mul hA hB
    _ = 2 * Z ^ 2 := by rw [Nat.mul_left_comm, Nat.pow_two]

/-- `RAT` line sizes are positive. -/
theorem ratRule_size_pos {n : Nat} (l : ratRule.Line n) : 1 ≤ ratRule.size l := by
  change 1 ≤ RATLine.size l
  cases l with
  | rup _ c => cases c <;> dsimp only [RATLine.size, RUPCert.size] <;> omega
  | rat _ _ _ => dsimp only [RATLine.size]; omega

/-- `SPR` line sizes are positive. -/
theorem sprRule_size_pos {n : Nat} (l : sprRule.Line n) : 1 ≤ sprRule.size l := by
  change 1 ≤ SPRLine.size l
  cases l with
  | rup _ c => cases c <;> dsimp only [SPRLine.size, RUPCert.size] <;> omega
  | spr _ _ _ => dsimp only [SPRLine.size]; omega

/-- `PR` line sizes are positive. -/
theorem prRule_size_pos {n : Nat} (l : prRule.Line n) : 1 ≤ prRule.size l := by
  change 1 ≤ PRLine.size l
  cases l with
  | rup _ c => cases c <;> dsimp only [PRLine.size, RUPCert.size] <;> omega
  | pr _ _ _ => dsimp only [PRLine.size]; omega

/-- `SR` line sizes are positive. -/
theorem srRule_size_pos {n : Nat} (l : srRule.Line n) : 1 ≤ srRule.size l := by
  change 1 ≤ SRLine.size l
  cases l with
  | rup _ c => cases c <;> dsimp only [SRLine.size, RUPCert.size] <;> omega
  | sr _ _ _ => dsimp only [SRLine.size]; omega

/-- Specification of the public `ratLineToSPRLine` compiler (clause, validity, size). -/
theorem ratLineToSPRLine_spec' {n : Nat} (F : CNF n) (l : RATLine n)
    (hv : l.isValid F = true) :
    (ratLineToSPRLine F l).clause = l.clause ∧
    (ratLineToSPRLine F l).isValid F = true ∧
    (ratLineToSPRLine F l).size ≤ (F.length + 1) * (l.size + 1) := by
  cases l with
  | rup C cert =>
      refine ⟨rfl, hv, ?_⟩
      dsimp only [ratLineToSPRLine, SPRLine.size, RATLine.size]
      calc cert.size ≤ 1 * (cert.size + 1) := by rw [Nat.one_mul]; omega
        _ ≤ (F.length + 1) * (cert.size + 1) := Nat.mul_le_mul_right _ (Nat.succ_pos _)
  | rat C ℓ certs =>
      dsimp only [ratLineToSPRLine]
      rw [dite_pos_eq hv]
      have hm : ℓ ∈ C := memBool_iff.mp (Bool.and_eq_true_iff.mp hv).1
      have hc := (Bool.and_eq_true_iff.mp hv).2
      let out := ratStep_to_sprStep ⟨hm, certs, hc⟩
      refine ⟨rfl, ?_, ?_⟩
      · dsimp only [SPRLine.isValid]
        refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩, out.2.toPRStep.valid_certs⟩
        · exact List.all_eq_true.mpr fun v _ => decide_eq_true (out.2.dom_eq_vars v)
        · exact beq_iff_eq.mpr out.2.toPRStep.sat_clause
      · dsimp only [SPRLine.size, RATLine.size]
        have hcert_le : ∀ p ∈ out.2.toPRStep.certs, p.2.size ≤ certsSize certs + 1 := by
          intro p hp
          dsimp only [out, ratStep_to_sprStep] at hp
          by_cases ht : isTautClause C = true
          · rw [dite_pos_eq ht] at hp
            obtain ⟨D', _, rfl⟩ := List.mem_map.mp hp
            dsimp only [mkTautOrChain, firstTautLit]
            cases C.find? (fun x : Lit n => memBool x.neg C) <;>
              dsimp only [RUPCert.size, List.length_nil, List.length_cons] <;> omega
          · rw [dite_neg_eq ht] at hp
            obtain ⟨D, _, hmk⟩ := List.mem_filterMap.mp hp
            cases hrd : reduceClause (assignSet (assignNegClause C) ℓ.var ℓ.sign) D with
            | none => rw [hrd] at hmk; cases hmk
            | some D' =>
                rw [hrd] at hmk; dsimp only at hmk
                by_cases htCD : isTautClause (C ++ D') = true
                · rw [ite_pos_eq htCD] at hmk; injection hmk with hpeq; subst hpeq
                  dsimp only [mkTautOrChain, firstTautLit]
                  cases (C ++ D').find? (fun x : Lit n => memBool x.neg (C ++ D')) <;>
                    dsimp only [RUPCert.size, List.length_nil, List.length_cons] <;> omega
                · rw [ite_neg_eq htCD] at hmk
                  by_cases hneg : memBool ℓ.neg D = true
                  · rw [ite_pos_eq hneg] at hmk
                    cases hf : certs.find? (fun q =>
                        decide (q.1 = D) &&
                        q.2.isValid F (C ++ D.filter (fun m => decide (m ≠ ℓ.neg)))) with
                    | none =>
                        rw [hf] at hmk; injection hmk with hpeq; subst hpeq
                        dsimp only [RUPCert.size, List.length_nil]; omega
                    | some q =>
                        rw [hf] at hmk; injection hmk with hpeq; subst hpeq
                        have hqmem : q ∈ certs := List.mem_of_find?_eq_some hf
                        have hqle : q.2.size ≤ certsSize certs := by
                          clear * - hqmem
                          induction certs with
                          | nil => cases hqmem
                          | cons x xs ih =>
                              rw [certsSize_cons]
                              rcases List.mem_cons.mp hqmem with rfl | hrest
                              · exact Nat.le_add_right _ _
                              · exact Nat.le_trans (ih hrest) (Nat.le_add_left _ _)
                        dsimp only
                        omega
                  · rw [ite_neg_eq hneg] at hmk; injection hmk with hpeq; subst hpeq
                    dsimp only [RUPCert.size, List.length_nil]; omega
        have hlen_le : out.2.toPRStep.certs.length ≤ F.length := by
          dsimp only [out, ratStep_to_sprStep]
          by_cases ht : isTautClause C = true
          · rw [dite_pos_eq ht, List.length_map]; exact List.length_filterMap_le _ _
          · rw [dite_neg_eq ht]; exact List.length_filterMap_le _ _
        have hsum_le : ∀ (xs : List (Clause n × RUPCert n)),
            (∀ p ∈ xs, p.2.size ≤ certsSize certs + 1) →
            certsSize xs ≤ xs.length * (certsSize certs + 1) := by
          intro xs
          induction xs with
          | nil => intro _; exact Nat.zero_le _
          | cons x xs ih =>
              intro hall
              rw [certsSize_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
              have hx := hall x List.mem_cons_self
              have hxs := ih (fun y hy => hall y (List.mem_cons_of_mem _ hy))
              omega
        have hcs := Nat.le_trans (hsum_le _ hcert_le) (Nat.mul_le_mul_right _ hlen_le)
        dsimp only [out] at hcs
        have hmul : F.length * (certsSize certs + 1) ≤ F.length * (certsSize certs + 1 + 1) :=
          Nat.mul_le_mul_left F.length (Nat.le_succ _)
        rw [Nat.add_mul, Nat.one_mul]
        omega

/-- `RAT⁻ ≤_p DRAT⁻` (no deletion is a special case of deletion), size preserved. -/
theorem drat_p_simulates_ratNoDel : PSimulates dratNoNewVarsSystem ratNoDelSystem :=
  ⟨1, 1, fun {n cnf} (π : RATProof cnf) =>
    ⟨addProof_to_delProof (ratProof_to_addProof π), by
      change (addProof_to_delProof (ratProof_to_addProof π)).size ≤ _
      rw [addProof_to_delProof_size, Nat.pow_one, Nat.one_mul]
      change π.lines.foldl (fun acc l => acc + RATLine.size l) 0 ≤ _
      change π.size ≤ π.size + cnfSize cnf + n + 2
      omega⟩⟩

/-- `PR⁻ ≤_p SR⁻`, size preserved. -/
theorem srNoDel_p_simulates_prNoDel : PSimulates srNoDelSystem prNoDelSystem :=
  ⟨1, 1, fun {n cnf} (π : PRProof cnf) =>
    ⟨prProof_to_srProof π, by
      change (prProof_to_srProof π).size ≤ _
      rw [prProof_to_srProof_size, Nat.pow_one, Nat.one_mul]
      change π.size ≤ π.size + cnfSize cnf + n + 2
      omega⟩⟩

/-- `SR⁻ ≤_p DSR⁻`, size preserved. -/
theorem dsr_p_simulates_srNoDel : PSimulates dsrNoNewVarsSystem srNoDelSystem :=
  ⟨1, 1, fun {n cnf} (π : AddProof srRule cnf) =>
    ⟨addProof_to_delProof π, by
      change (addProof_to_delProof π).size ≤ _
      rw [addProof_to_delProof_size, Nat.pow_one, Nat.one_mul]
      change π.size ≤ π.size + cnfSize cnf + n + 2
      omega⟩⟩

/-- `DRAT⁻ ≤_p DSPR⁻` via the Heule–Kiesl–Biere `RAT → SPR` line compiler. -/
theorem dspr_p_simulates_drat : PSimulates dsprNoNewVarsSystem dratNoNewVarsSystem :=
  pSimulates_delSystem_of_conv (R := ratRule) (S := sprRule)
    (fun F l => ratLineToSPRLine F l) (fun F l hv => ratLineToSPRLine_spec' F l hv)
    ratRule_size_pos

/-- Generic size bound `s ≤ (a + 1) * (s + 1)`. -/
private theorem le_mul_succ_succ (a s : Nat) : s ≤ (a + 1) * (s + 1) :=
  Nat.le_trans (Nat.le_succ s) (Nat.le_mul_of_pos_left _ (Nat.succ_pos a))

/-- `DSPR⁻ ≤_p DPR⁻` (every `SPR` line is a `PR` line). -/
theorem dpr_p_simulates_dspr : PSimulates dprNoNewVarsSystem dsprNoNewVarsSystem :=
  pSimulates_delSystem_of_conv (R := sprRule) (S := prRule)
    (fun _ l => sprLineToPRLine l)
    (fun F l hv => by
      refine ⟨by cases l <;> rfl, ?_, ?_⟩
      · cases l with
        | rup _ _ => exact hv
        | spr C ω certs =>
            change SPRLine.isValid F (.spr C ω certs) = true at hv
            dsimp only [SPRLine.isValid] at hv
            have hv1 := Bool.and_eq_true_iff.mp hv
            have hv11 := Bool.and_eq_true_iff.mp hv1.1
            exact Bool.and_eq_true_iff.mpr ⟨hv11.2, hv1.2⟩
      · have : prRule.size (sprLineToPRLine l) = sprRule.size l := by cases l <;> rfl
        rw [this]; exact le_mul_succ_succ _ _)
    sprRule_size_pos

/-- `DPR⁻ ≤_p DSR⁻` (every `PR` line is an `SR` line). -/
theorem dsr_p_simulates_dpr : PSimulates dsrNoNewVarsSystem dprNoNewVarsSystem :=
  pSimulates_delSystem_of_conv (R := prRule) (S := srRule)
    (fun _ l => prLineToSRLine l)
    (fun F l hv => by
      obtain ⟨hcl, hvl, hsz⟩ := prLineToSRLine_spec F l hv
      refine ⟨hcl, hvl, ?_⟩
      change SRLine.size (prLineToSRLine l) ≤ _
      rw [hsz]; exact le_mul_succ_succ _ _)
    prRule_size_pos

/-- **Embedding chains without new variables (Buss–Thapen Figure 1, easy directions):**
`DAGRes ≡_p RUP ≤_p RAT⁻ ≤_p SPR⁻ ≤_p PR⁻ ≤_p SR⁻ ≤_p DSR⁻` and
`RAT⁻ ≤_p DRAT⁻ ≤_p DSPR⁻ ≤_p DPR⁻ ≤_p DSR⁻`. -/
theorem deletion_substitution_embedding_chains :
    (PSimulates rupSystem dagResSystem ∧ PSimulates dagResSystem rupSystem) ∧
    PSimulates ratNoDelSystem rupSystem ∧
    PSimulates sprNoDelSystem ratNoDelSystem ∧
    PSimulates prNoDelSystem sprNoDelSystem ∧
    PSimulates srNoDelSystem prNoDelSystem ∧
    PSimulates dsrNoNewVarsSystem srNoDelSystem ∧
    PSimulates dratNoNewVarsSystem ratNoDelSystem ∧
    PSimulates dsprNoNewVarsSystem dratNoNewVarsSystem ∧
    PSimulates dprNoNewVarsSystem dsprNoNewVarsSystem ∧
    PSimulates dsrNoNewVarsSystem dprNoNewVarsSystem := by
  obtain ⟨h1, h2, h3⟩ := interference_hierarchy_p_simulations
  exact ⟨dagRes_p_equiv_rup, h1, h2, h3, srNoDel_p_simulates_prNoDel, dsr_p_simulates_srNoDel,
    drat_p_simulates_ratNoDel, dspr_p_simulates_drat, dpr_p_simulates_dspr, dsr_p_simulates_dpr⟩

/-! ## Section 4: `RUP` Certificate Toolkit (Subsumption & Single Resolution) -/

/-- On a non-tautological clause, `firstTautLit` returns `none`. -/
theorem firstTautLit_eq_none {n : Nat} {c : Clause n} (h : isTautClause c = false) :
    firstTautLit c = none := by
  dsimp only [firstTautLit]
  cases hf : c.find? (fun l => memBool l.neg c) with
  | none => rfl
  | some l =>
      exfalso
      have hp := List.find?_some (p := fun x : Lit n => memBool x.neg c) hf
      have hm := List.mem_of_find?_eq_some hf
      have ht : isTautClause c = true := List.any_eq_true.mpr ⟨l, hm, hp⟩
      rw [h] at ht; cases ht

/-- Subsumption certificate: `CD` follows by `RUP` from any `E ∈ F` with `E ⊆ CD`. -/
def subsumeCert {n : Nat} (CD E : Clause n) : RUPCert n :=
  mkTautOrChain CD (.chain [] E)

/-- Validity of `subsumeCert`: if `E ∈ F` and every literal of `E` lies in `CD`, then `F ⊢_1 CD`. -/
theorem subsumeCert_valid {n : Nat} {F : CNF n} {CD E : Clause n} (hE : E ∈ F)
    (hsub : ∀ l ∈ E, l ∈ CD) : (subsumeCert CD E).isValid F CD = true := by
  cases ht : isTautClause CD with
  | true => exact (taut_find_valid _ ht).2
  | false =>
      dsimp only [subsumeCert, mkTautOrChain]
      rw [firstTautLit_eq_none ht]
      dsimp only [RUPCert.isValid, unitPropChain]
      refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hE, ?_⟩
      exact (Clause.falsifiedBy_iff _ E).mpr fun l hl =>
        assignNegClause_falsifies_of_not_taut ht l (hsub l hl)

/-- `subsumeCert` has size at most `2`. -/
theorem subsumeCert_size_le {n : Nat} (CD E : Clause n) : (subsumeCert CD E).size ≤ 2 := by
  dsimp only [subsumeCert, mkTautOrChain, firstTautLit]
  cases CD.find? (fun x : Lit n => memBool x.neg CD) <;>
    dsimp only [RUPCert.size, List.length_nil] <;> omega

/-- `assignNegClause R` leaves every variable not occurring in `R` unassigned. -/
theorem assignNegClause_eq_none {n : Nat} {R : Clause n} {v : Fin n} (hv : ∀ l ∈ R, l.var ≠ v) :
    assignNegClause R v = none := by
  cases h : assignNegClause R v with
  | none => rfl
  | some b => exact absurd rfl (hv _ (assignNegClause_some_mem h))

/-- Single-resolution certificate: resolving `A ∋ p` with `B ∋ ¬p` into `R`. -/
def resolveCert {n : Nat} (R A B : Clause n) (p : Lit n) : RUPCert n :=
  mkTautOrChain R (.chain [(A, p)] B)

/-- `resolveCert` has size at most `2`. -/
theorem resolveCert_size_le {n : Nat} (R A B : Clause n) (p : Lit n) :
    (resolveCert R A B p).size ≤ 2 := by
  dsimp only [resolveCert, mkTautOrChain, firstTautLit]
  cases R.find? (fun x : Lit n => memBool x.neg R) <;>
    dsimp only [RUPCert.size, List.length_nil, List.length_cons] <;> omega

/-- **Validity of a single resolution step as `RUP` (Buss–Thapen Lemma 1.4):** if `A, B ∈ F`,
`p ∈ A`, `¬p ∈ B`, every other literal of `A` and `B` lies in `R`, and `p`'s variable does not occur
in `R`, then `F ⊢_1 R`. -/
theorem resolveCert_valid {n : Nat} {F : CNF n} {R A B : Clause n} {p : Lit n}
    (hA : A ∈ F) (hB : B ∈ F) (hpA : p ∈ A)
    (hAR : ∀ l ∈ A, l = p ∨ l ∈ R) (hBR : ∀ l ∈ B, l = p.neg ∨ l ∈ R)
    (hpR : ∀ l ∈ R, l.var ≠ p.var) : (resolveCert R A B p).isValid F R = true := by
  cases ht : isTautClause R with
  | true => exact (taut_find_valid _ ht).2
  | false =>
      dsimp only [resolveCert, mkTautOrChain]
      rw [firstTautLit_eq_none ht]
      have hfal := assignNegClause_falsifies_of_not_taut ht
      have hnone : assignNegClause R p.var = none := assignNegClause_eq_none hpR
      have hunit : (memBool A F && isUnitClauseUnder (assignNegClause R) A p) = true := by
        refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hA, ?_⟩
        refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hpA, List.all_eq_true.mpr fun l hl => ?_⟩
        rcases hAR l hl with rfl | hlR
        · simp only [decide_true, Bool.true_or]
        · have : l.falsifiedBy (assignNegClause R) = true := beq_iff_eq.mpr (hfal l hlR)
          rw [this, Bool.or_true]
      have hchain : unitPropChain F (assignNegClause R) [(A, p)] =
          some (assignSet (assignNegClause R) p.var p.sign) := by
        dsimp only [unitPropChain]
        rw [hunit, ite_pos_eq rfl, hnone]
      dsimp only [RUPCert.isValid]
      rw [hchain]
      refine Bool.and_eq_true_iff.mpr ⟨memBool_iff.mpr hB, ?_⟩
      refine (Clause.falsifiedBy_iff _ B).mpr fun l hl => ?_
      rcases hBR l hl with rfl | hlR
      · dsimp only [Lit.neg]; rw [assignSet_self, Bool.not_not]
      · rw [assignSet_ne _ (hpR l hlR)]; exact hfal l hlR

/-! ## Section 5: The Bit Pigeonhole Principle `BPHP` (Buss–Thapen §4.2) -/

/-- Variable for bit `i` of pigeon `x` in `bitPHPCNF m` (`x * m + i`). -/
def bpVar (m : Nat) (x : Fin (2 ^ m + 1)) (i : Fin m) : Fin ((2 ^ m + 1) * m) :=
  ⟨x.val * m + i.val, by
    have hx := x.isLt
    have hi := i.isLt
    calc x.val * m + i.val < x.val * m + m := by omega
      _ = (x.val + 1) * m := by rw [Nat.add_mul, Nat.one_mul]
      _ ≤ (2 ^ m + 1) * m := Nat.mul_le_mul_right m hx⟩

/-- Pigeon owning a variable of `bitPHPCNF m` (`v / m`). -/
def bpPigeon (m : Nat) (v : Fin ((2 ^ m + 1) * m)) : Fin (2 ^ m + 1) :=
  ⟨v.val / m, by
    have hv := v.isLt
    have hm : 0 < m := by
      have h0 : 0 < (2 ^ m + 1) * m := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
      exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at h0; exact Nat.lt_irrefl 0 h0)
    exact (Nat.div_lt_iff_lt_mul hm).mpr hv⟩

/-- Bit position of a variable of `bitPHPCNF m` (`v % m`). -/
def bpBit (m : Nat) (v : Fin ((2 ^ m + 1) * m)) : Fin m :=
  ⟨v.val % m, by
    have hv := v.isLt
    have hm : 0 < m := by
      have h0 : 0 < (2 ^ m + 1) * m := Nat.lt_of_le_of_lt (Nat.zero_le _) hv
      exact Nat.pos_of_ne_zero (fun h => by rw [h, Nat.mul_zero] at h0; exact Nat.lt_irrefl 0 h0)
    exact Nat.mod_lt _ hm⟩

/-- Pigeon of `bpVar m x i` is `x`. -/
@[simp] theorem bpPigeon_bpVar (m : Nat) (x : Fin (2 ^ m + 1)) (i : Fin m) :
    bpPigeon m (bpVar m x i) = x := by
  apply Fin.ext
  dsimp only [bpPigeon, bpVar]
  have hi := i.isLt
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]

/-- Bit position of `bpVar m x i` is `i`. -/
@[simp] theorem bpBit_bpVar (m : Nat) (x : Fin (2 ^ m + 1)) (i : Fin m) :
    bpBit m (bpVar m x i) = i := by
  apply Fin.ext
  dsimp only [bpBit, bpVar]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]

/-- Every variable is `bpVar` of its pigeon and bit position. -/
@[simp] theorem bpVar_bpPigeon_bpBit (m : Nat) (v : Fin ((2 ^ m + 1) * m)) :
    bpVar m (bpPigeon m v) (bpBit m v) = v := by
  apply Fin.ext
  dsimp only [bpVar, bpPigeon, bpBit]
  rw [Nat.mul_comm]; exact Nat.div_add_mod v.val m

/-- `bpVar` is injective. -/
theorem bpVar_inj {m : Nat} {x x' : Fin (2 ^ m + 1)} {i i' : Fin m}
    (h : bpVar m x i = bpVar m x' i') : x = x' ∧ i = i' := by
  refine ⟨?_, ?_⟩
  · have := congrArg (bpPigeon m) h; rwa [bpPigeon_bpVar, bpPigeon_bpVar] at this
  · have := congrArg (bpBit m) h; rwa [bpBit_bpVar, bpBit_bpVar] at this

/-- Bit `i` of hole `y`. -/
def holeBit {m : Nat} (y : Fin (2 ^ m)) (i : Fin m) : Bool :=
  Nat.testBit y.val i.val

/-- Literal "bit `i` of pigeon `x` differs from bit `i` of hole `y`". -/
def holeLit (m : Nat) (x : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) (i : Fin m) :
    Lit ((2 ^ m + 1) * m) :=
  ⟨bpVar m x i, !(holeBit y i)⟩

/-- Clause `(x ↛ y)`: pigeon `x` is not mapped to hole `y`. -/
def notAtHole (m : Nat) (x : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) : Clause ((2 ^ m + 1) * m) :=
  (List.finRange m).map (holeLit m x y)

/-- `BPHP` clause `(x ↛ y) ∨ (x' ↛ y)`. -/
def bitPHPClause (m : Nat) (x x' : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) :
    Clause ((2 ^ m + 1) * m) :=
  notAtHole m x y ++ notAtHole m x' y

/-- **Bit Pigeonhole Principle `BPHP_{2^m}` (`bitPHPCNF m`):** for all pigeons `x < x'` and every
hole `y`, the clause `(x ↛ y) ∨ (x' ↛ y)`. -/
def bitPHPCNF (m : Nat) : CNF ((2 ^ m + 1) * m) :=
  (List.finRange (2 ^ m + 1)).flatMap fun x =>
    (List.finRange (2 ^ m + 1)).flatMap fun x' =>
      if x < x' then (List.finRange (2 ^ m)).map (bitPHPClause m x x') else []

/-- Membership in `bitPHPCNF m`. -/
theorem mem_bitPHPCNF {m : Nat} {D : Clause ((2 ^ m + 1) * m)} :
    D ∈ bitPHPCNF m ↔ ∃ x x' y, x < x' ∧ D = bitPHPClause m x x' y := by
  dsimp only [bitPHPCNF]
  simp only [List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨x, x', hD⟩
    by_cases hlt : x < x'
    · rw [ite_pos_eq hlt] at hD
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hD
      exact ⟨x, x', y, hlt, rfl⟩
    · rw [ite_neg_eq hlt] at hD; cases hD
  · rintro ⟨x, x', y, hlt, rfl⟩
    exact ⟨x, x', by rw [ite_pos_eq hlt]; exact List.mem_map.mpr ⟨y, List.mem_finRange y, rfl⟩⟩

/-- Hole occupied by pigeon `x` under assignment `α` (binary decoding of its bits). -/
def holeOf (m : Nat) (α : Assignment ((2 ^ m + 1) * m)) (x : Fin (2 ^ m + 1)) : Fin (2 ^ m) :=
  PNP.BitPigeonholeCPLowerBound.bitDecode m (fun i => α (bpVar m x i))

/-- Bits of `holeOf` are the pigeon's bits. -/
theorem holeBit_holeOf (m : Nat) (α : Assignment ((2 ^ m + 1) * m)) (x : Fin (2 ^ m + 1))
    (i : Fin m) : holeBit (holeOf m α x) i = α (bpVar m x i) :=
  PNP.BitPigeonholeCPLowerBound.bitDecode_testBit m _ i

/-- Holes are determined by their bits. -/
theorem hole_ext {m : Nat} {y y' : Fin (2 ^ m)} (h : ∀ i : Fin m, holeBit y i = holeBit y' i) :
    y = y' := by
  have hy := (PNP.BitPigeonholeCPLowerBound.bitDecode_eq_iff m (fun i => holeBit y i) y).mpr
    (fun _ => rfl)
  have hy' := (PNP.BitPigeonholeCPLowerBound.bitDecode_eq_iff m (fun i => holeBit y i) y').mpr
    (fun i => h i)
  exact hy.symm.trans hy'

/-- `(x ↛ y)` is false under `α` iff pigeon `x` sits in hole `y`. -/
theorem notAtHole_eval_false_iff (m : Nat) (α : Assignment ((2 ^ m + 1) * m))
    (x : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) :
    (notAtHole m x y).eval α = false ↔ holeOf m α x = y := by
  constructor
  · intro h
    apply hole_ext
    intro i
    rw [holeBit_holeOf]
    have hmem : holeLit m x y i ∈ notAtHole m x y :=
      List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩
    cases hl : (holeLit m x y i).eval α with
    | true =>
        have : (notAtHole m x y).eval α = true :=
          (Clause.eval_eq_true_iff _ α).mpr ⟨_, hmem, hl⟩
        rw [h] at this; cases this
    | false =>
        dsimp only [holeLit, Lit.eval] at hl
        cases ha : α (bpVar m x i) <;> cases hb : holeBit y i <;> rw [ha, hb] at hl <;>
          first | rfl | cases hl
  · rintro rfl
    cases hev : (notAtHole m x (holeOf m α x)).eval α with
    | false => rfl
    | true =>
        obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ α).mp hev
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
        dsimp only [holeLit, Lit.eval] at hle
        rw [holeBit_holeOf] at hle
        cases ha : α (bpVar m x i) <;> rw [ha] at hle <;> cases hle

/-- **Unsatisfiability of `BPHP` (`bitPHPCNF_unsat`):** `2 ^ m + 1` pigeons cannot occupy distinct
holes among `2 ^ m`. -/
theorem bitPHPCNF_unsat (m : Nat) : (bitPHPCNF m).Unsatisfiable := by
  intro α
  cases hev : (bitPHPCNF m).eval α with
  | false => rfl
  | true =>
      exfalso
      have hcard : Fintype.card (Fin (2 ^ m)) < Fintype.card (Fin (2 ^ m + 1)) := by
        simp only [Fintype.card_fin]; omega
      obtain ⟨x, x', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (holeOf m α) hcard
      have key : ∀ a b : Fin (2 ^ m + 1), a < b → holeOf m α a = holeOf m α b → False := by
        intro a b hab hh
        have hmem : bitPHPClause m a b (holeOf m α a) ∈ bitPHPCNF m :=
          mem_bitPHPCNF.mpr ⟨a, b, _, hab, rfl⟩
        have htrue := (CNF.eval_eq_true_iff _ α).mp hev _ hmem
        have h1 := (notAtHole_eval_false_iff m α a (holeOf m α a)).mpr rfl
        have h2 := (notAtHole_eval_false_iff m α b (holeOf m α a)).mpr hh.symm
        dsimp only [bitPHPClause] at htrue
        obtain ⟨l, hl, hle⟩ := (Clause.eval_eq_true_iff _ α).mp htrue
        rcases List.mem_append.mp hl with hl1 | hl2
        · have : (notAtHole m a (holeOf m α a)).eval α = true :=
            (Clause.eval_eq_true_iff _ α).mpr ⟨l, hl1, hle⟩
          rw [h1] at this; cases this
        · have : (notAtHole m b (holeOf m α a)).eval α = true :=
            (Clause.eval_eq_true_iff _ α).mpr ⟨l, hl2, hle⟩
          rw [h2] at this; cases this
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact key x x' hlt heq
      · exact key x' x hgt heq.symm

/-- Every `BPHP` clause has width exactly `2 * m`. -/
theorem bitPHPClause_length (m : Nat) (x x' : Fin (2 ^ m + 1)) (y : Fin (2 ^ m)) :
    (bitPHPClause m x x' y).length = 2 * m := by
  dsimp only [bitPHPClause, notAtHole]
  rw [List.length_append, List.length_map, List.length_map, List.length_finRange]; omega

private theorem length_flatMap_le {α β : Type} (f : α → List β) (b : Nat) :
    ∀ (l : List α), (∀ a ∈ l, (f a).length ≤ b) → (l.flatMap f).length ≤ l.length * b
  | [], _ => Nat.zero_le _
  | a :: as, h => by
      rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul,
        Nat.add_comm (as.length * b)]
      exact Nat.add_le_add (h a List.mem_cons_self)
        (length_flatMap_le f b as (fun x hx => h x (List.mem_cons_of_mem _ hx)))

/-- Clause count of `bitPHPCNF m`: at most `(2 ^ m + 1) ^ 2 * 2 ^ m`. -/
theorem bitPHPCNF_length (m : Nat) :
    (bitPHPCNF m).length ≤ (2 ^ m + 1) * (2 ^ m + 1) * 2 ^ m := by
  dsimp only [bitPHPCNF]
  have h := length_flatMap_le (fun x : Fin (2 ^ m + 1) => (List.finRange (2 ^ m + 1)).flatMap
      fun x' => if x < x' then (List.finRange (2 ^ m)).map (bitPHPClause m x x') else [])
      ((2 ^ m + 1) * 2 ^ m) (List.finRange (2 ^ m + 1)) (by
    intro x _
    have h2 := length_flatMap_le (fun x' : Fin (2 ^ m + 1) =>
        if x < x' then (List.finRange (2 ^ m)).map (bitPHPClause m x x') else [])
        (2 ^ m) (List.finRange (2 ^ m + 1)) (by
      intro x' _
      by_cases hlt : x < x'
      · rw [ite_pos_eq hlt, List.length_map, List.length_finRange]
      · rw [ite_neg_eq hlt]; exact Nat.zero_le _)
    rw [List.length_finRange] at h2
    exact h2)
  rw [List.length_finRange, ← Nat.mul_assoc] at h
  exact h

/-- Symbol size of `bitPHPCNF m`: at most `(2 ^ m + 1) ^ 2 * 2 ^ m * (2 * m + 1)`. -/
theorem cnfSize_bitPHPCNF_le (m : Nat) :
    cnfSize (bitPHPCNF m) ≤ (2 ^ m + 1) * (2 ^ m + 1) * 2 ^ m * (2 * m + 1) := by
  have h := cnfSize_le (2 * m + 1) (bitPHPCNF m) (by
    intro c hc
    obtain ⟨x, x', y, _, rfl⟩ := mem_bitPHPCNF.mp hc
    rw [bitPHPClause_length])
  exact Nat.le_trans h (Nat.mul_le_mul_right _ (bitPHPCNF_length m))

/-- For `m ≥ 1`, every variable of `bitPHPCNF m` occurs syntactically in it. -/
theorem occursInCNF_bitPHPCNF {m : Nat} (v : Fin ((2 ^ m + 1) * m)) :
    occursInCNF v (bitPHPCNF m) = true := by
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  let x := bpPigeon m v
  let i := bpBit m v
  let y : Fin (2 ^ m) := ⟨0, by omega⟩
  have hocc : ∀ a b : Fin (2 ^ m + 1), a < b → (a = x ∨ b = x) →
      occursInCNF v (bitPHPCNF m) = true := by
    intro a b hab hx
    refine List.any_eq_true.mpr ⟨bitPHPClause m a b y, mem_bitPHPCNF.mpr ⟨a, b, y, hab, rfl⟩, ?_⟩
    refine List.any_eq_true.mpr ⟨holeLit m x y i, ?_, ?_⟩
    · dsimp only [bitPHPClause]
      rcases hx with rfl | rfl
      · exact List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
      · exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    · exact decide_eq_true (bpVar_bpPigeon_bpBit m v)
  by_cases hx0 : x.val = 0
  · exact hocc x ⟨1, by omega⟩ (by rw [Fin.lt_def, hx0]; exact Nat.one_pos) (Or.inl rfl)
  · exact hocc ⟨0, by omega⟩ x (by rw [Fin.lt_def]; exact Nat.pos_of_ne_zero hx0) (Or.inr rfl)

end PNP.BussThapen
