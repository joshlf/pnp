/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.AA96PSelectiveLinearCutCore
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Agrawal–Arvind (1996): `CNF-SAT` Disjunctive Self-Reducibility and Bit-Indexed OR-Pruning Core

This module formalizes the second pillar of Manindra Agrawal and V. Arvind, *"Quasi-linear
truth-table reductions to `p`-selective sets"*, *Theoretical Computer Science* **158**(1–2):361–370
(1996), `doi:10.1016/0304-3975(95)00167-0`: disjunctive `CNF-SAT` self-reducibility, the
polynomial-time Tseitin circuit-to-`CNF` compiler, bit-indexed OR-compression with pigeonhole
frontier pruning, pure-`ℕ` quasi-linear exponent arithmetic, and the concrete clocked
`WordProg` frontier solver.

## Main Components

1. **Concrete `CNF` syntax, semantics, self-reduction, and encoding (Section 1).** Defines `Lit`,
   `Clause`, `CNF`, evaluation `CNF.eval`, satisfiability `CNF.sat`, computable decision
   `CNF.satBool`, variable substitution `CNF.substVar`, canonical encoding/decoding
   `encodeCNF`/`decodeCNF`, `cnfSatLang`, and the `WordProg` implementations `cnfSubstVarProg`
   and `normCNFProg`.
2. **Linear-size `CNF` disjunction `CNF.orDisj` (Section 2).** Implements selector-variable
   disjunction `CNF.orDisj` with exact soundness (`CNF.sat_orDisj_iff`), exact binary encoding
   length bound (`CNF.encode_orDisj_length_le`), and polynomial-time `WordProg` `cnfOrDisjProg`.
3. **Tseitin circuit-to-`CNF` compilation (Section 3).** Compiles any `BoolCircuit` into an
   equisatisfiable `CNF` formula (`tseitinCNF`, `tseitinCNF_sat_iff`) via an explicit `WordProg`
   `tseitinProg`, proving `inNP_reducesM_cnfSatLang : ∀ L, InNP L → ReducesM L cnfSatLang`.
4. **Bit-indexed OR-compression and pigeonhole elimination (Section 4).** Proves
   `aa96_unattained_index_safe_to_drop` and `aa96_bit_indexed_prune_step`: whenever a candidate
   list of length `< 2 ^ r` contains the true `r`-bit satisfiability vector of the bit-indexed
   disjunctions `Ψ_b = orDisj { φ_u | u.testBit b = true }`, any missing index `u* < 2 ^ r` can
   be safely deleted from the `2 ^ r`-formula frontier without losing satisfiability.
5. **Pure-`ℕ` quasi-linear exponent arithmetic (Section 5).** Proves
   `aa96_quasilinear_threshold_exists`: for every `d ≥ 2`, `C ≥ 1`, and `q` obeying
   `q(N) ^ d ≤ C * N ^ (d - 1)`, choosing `r(m) = d * (Nat.log 2 m + 1) + 1` makes
   `Q + 1 < 2 ^ r(m)` for all `m ≥ m₀`.
6. **Concrete self-reduction frontier-pruning `WordProg` (Section 6).** Constructs
   `aa96FrontierSatProg` and proves `aa96_frontier_sat_prog_sound`: given any polynomial-time
   candidate-vector enumerator `enumP` producing `< 2 ^ r` vectors containing the true vector on
   every `2 ^ r`-formula frontier of encoding length `≤ m`, `aa96FrontierSatProg` decides
   `CNF-SAT` on all canonical inputs of length `m`.
-/

set_option autoImplicit false

namespace PNP.AA96

/-! ## Section 1: Concrete `CNF` Formulas, Self-Reduction, Encoding, and `cnfSatLang` -/

/-- A propositional literal consisting of a variable index and polarity (`true` = positive). -/
structure Lit where
  -- Natural-number variable identifier.
  var : Nat
  -- Polarity (`true` for positive literal `x_var`, `false` for negated literal `¬x_var`).
  pos : Bool
  deriving DecidableEq, Repr

/-- A disjunctive clause represented as a list of literals. -/
abbrev Clause : Type := List Lit

/-- A conjunctive normal form formula represented as a list of clauses. -/
abbrev CNF : Type := List Clause

/-- Evaluates a literal under a Boolean assignment `α`. -/
def Lit.eval (α : Nat → Bool) (l : Lit) : Bool :=
  if l.pos then α l.var else !(α l.var)

/-- Evaluates a clause as the disjunction of its literals under `α`. -/
def Clause.eval (α : Nat → Bool) (c : Clause) : Bool :=
  c.any (Lit.eval α)

/-- Evaluates a `CNF` formula as the conjunction of its clauses under `α`. -/
def CNF.eval (α : Nat → Bool) (φ : CNF) : Bool :=
  φ.all (Clause.eval α)

/-- Satisfiability of a `CNF` formula. -/
def CNF.sat (φ : CNF) : Prop :=
  ∃ α : Nat → Bool, φ.eval α = true

/-- Substitutes `v := b` into `φ`: drops clauses satisfied by `⟨v, b⟩` and removes the falsified
literal `⟨v, !b⟩` from all remaining clauses. -/
def CNF.substVar (φ : CNF) (v : Nat) (b : Bool) : CNF :=
  (φ.filter fun c => !decide (Lit.mk v b ∈ c)).map fun c =>
    c.filter fun l => decide (l ≠ Lit.mk v (!b))

/-- The list of all variable indices occurring in `φ` (in clause/literal order). -/
def CNF.vars (φ : CNF) : List Nat :=
  φ.flatMap fun c => c.map Lit.var

/-- Helper: substituting `v := b` in a single clause that does not contain `⟨v, b⟩` preserves
evaluation under the updated assignment `α[v := b]`. -/
theorem Clause.eval_substVar (α : Nat → Bool) (c : Clause) (v : Nat) (b : Bool)
    (hnot : Lit.mk v b ∉ c) :
    Clause.eval α (c.filter fun l => decide (l ≠ Lit.mk v (!b))) =
      Clause.eval (fun u => if u = v then b else α u) c := by
  apply Bool.eq_iff_iff.mpr
  simp only [Clause.eval, List.any_eq_true, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨l, ⟨hlc, hne⟩, hleval⟩
    refine ⟨l, hlc, ?_⟩
    by_cases hv : l.var = v
    · cases hp : l.pos with
      | true =>
        cases hb : b with
        | true =>
          have : l = Lit.mk v b := by cases l; simp_all
          exact False.elim (hnot (this ▸ hlc))
        | false =>
          have : l = Lit.mk v (!b) := by cases l; simp_all
          exact False.elim (hne this)
      | false =>
        cases hb : b with
        | false =>
          have : l = Lit.mk v b := by cases l; simp_all
          exact False.elim (hnot (this ▸ hlc))
        | true =>
          have : l = Lit.mk v (!b) := by cases l; simp_all
          exact False.elim (hne this)
    · simp only [Lit.eval, hv, ↓reduceIte] at hleval ⊢
      exact hleval
  · rintro ⟨l, hlc, hleval⟩
    by_cases hv : l.var = v
    · cases hp : l.pos with
      | true =>
        cases hb : b with
        | true =>
          have : l = Lit.mk v b := by cases l; simp_all
          exact False.elim (hnot (this ▸ hlc))
        | false =>
          simp [Lit.eval, hv, hp, hb] at hleval
      | false =>
        cases hb : b with
        | false =>
          have : l = Lit.mk v b := by cases l; simp_all
          exact False.elim (hnot (this ▸ hlc))
        | true =>
          simp [Lit.eval, hv, hp, hb] at hleval
    · refine ⟨l, ⟨hlc, fun h => hv (by rw [h])⟩, ?_⟩
      simp only [Lit.eval, hv, ↓reduceIte] at hleval ⊢
      exact hleval

/-- Substituting `v := b` into `φ` commutes with evaluation under `α[v := b]`. -/
theorem CNF.eval_substVar (α : Nat → Bool) (φ : CNF) (v : Nat) (b : Bool) :
    (φ.substVar v b).eval α = φ.eval (fun u => if u = v then b else α u) := by
  apply Bool.eq_iff_iff.mpr
  simp only [CNF.eval, CNF.substVar, List.all_eq_true, List.mem_map, List.mem_filter,
    Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · intro hall c hc
    by_cases hmem : Lit.mk v b ∈ c
    · simp only [Clause.eval, List.any_eq_true]
      refine ⟨Lit.mk v b, hmem, ?_⟩
      cases b <;> simp [Lit.eval]
    · have hsub := hall _ ⟨c, ⟨hc, hmem⟩, rfl⟩
      rwa [Clause.eval_substVar α c v b hmem] at hsub
  · rintro hall _ ⟨c, ⟨hc, hnot⟩, rfl⟩
    rw [Clause.eval_substVar α c v b hnot]
    exact hall c hc

/-- Disjunctive self-reducibility of `CNF-SAT`: `φ` is satisfiable iff `φ[v := false]` or
`φ[v := true]` is satisfiable. -/
theorem CNF.sat_iff_substVar_or (φ : CNF) (v : Nat) :
    φ.sat ↔ (φ.substVar v false).sat ∨ (φ.substVar v true).sat := by
  constructor
  · rintro ⟨α, hα⟩
    cases hv : α v with
    | false =>
      left
      refine ⟨α, ?_⟩
      rw [CNF.eval_substVar]
      have hfun : (fun u => if u = v then false else α u) = α := by
        funext u; by_cases h : u = v <;> simp [h, hv]
      rwa [hfun]
    | true =>
      right
      refine ⟨α, ?_⟩
      rw [CNF.eval_substVar]
      have hfun : (fun u => if u = v then true else α u) = α := by
        funext u; by_cases h : u = v <;> simp [h, hv]
      rwa [hfun]
  · rintro (⟨α, hα⟩ | ⟨α, hα⟩)
    · rw [CNF.eval_substVar] at hα
      exact ⟨_, hα⟩
    · rw [CNF.eval_substVar] at hα
      exact ⟨_, hα⟩

/-- Substituting variable `v` removes `v` from `φ.vars` and introduces no new variables. -/
theorem CNF.mem_vars_substVar {φ : CNF} {v u : Nat} {b : Bool}
    (hu : u ∈ (φ.substVar v b).vars) :
    u ∈ φ.vars ∧ u ≠ v := by
  simp only [CNF.vars, CNF.substVar, List.mem_flatMap, List.mem_map, List.mem_filter,
    Bool.not_eq_true', decide_eq_false_iff_not] at hu ⊢
  rcases hu with ⟨c', ⟨c, ⟨hc, hnot⟩, rfl⟩, l, hl, rfl⟩
  rw [List.mem_filter, decide_eq_true_eq] at hl
  obtain ⟨hlc, hne⟩ := hl
  refine ⟨⟨c, hc, ⟨l, hlc, rfl⟩⟩, ?_⟩
  intro hlv
  cases hlpos : l.pos with
  | true =>
    cases hb : b with
    | true =>
      have : l = Lit.mk v b := by cases l; simp_all
      exact hnot (this ▸ hlc)
    | false =>
      have : l = Lit.mk v (!b) := by cases l; simp_all
      exact hne this
  | false =>
    cases hb : b with
    | false =>
      have : l = Lit.mk v b := by cases l; simp_all
      exact hnot (this ▸ hlc)
    | true =>
      have : l = Lit.mk v (!b) := by cases l; simp_all
      exact hne this

/-- A variable-free `CNF` formula is satisfiable iff it contains no clauses (`φ = []`). -/
theorem CNF.sat_of_no_vars {φ : CNF} (hno : ∀ u, u ∉ φ.vars) :
    φ.sat ↔ φ = [] := by
  constructor
  · rintro ⟨α, hα⟩
    cases φ with
    | nil => rfl
    | cons c cs =>
      have hc : Clause.eval α c = true := by
        simp only [CNF.eval, List.all_cons, Bool.and_eq_true] at hα
        exact hα.1
      simp only [Clause.eval, List.any_eq_true] at hc
      obtain ⟨l, hlc, _⟩ := hc
      exfalso
      apply hno l.var
      simp only [CNF.vars, List.mem_flatMap, List.mem_map]
      exact ⟨c, List.mem_cons_self .., ⟨l, hlc, rfl⟩⟩
  · rintro rfl
    exact ⟨fun _ => false, rfl⟩

/-- Computable recursive `CNF` satisfiability checker branching on a given variable list. -/
def CNF.satAux : List Nat → CNF → Bool
  | [], φ => φ.isEmpty
  | v :: vs, φ => CNF.satAux vs (φ.substVar v false) || CNF.satAux vs (φ.substVar v true)

/-- Soundness and completeness of `CNF.satAux` whenever `vs` covers all variables of `φ`. -/
theorem CNF.satAux_eq_true_iff :
    ∀ (vs : List Nat) (φ : CNF),
      (∀ u ∈ φ.vars, u ∈ vs) → (CNF.satAux vs φ = true ↔ φ.sat)
  | [], φ, hcov => by
    have hno : ∀ u, u ∉ φ.vars := fun u hu => List.not_mem_nil (hcov u hu)
    rw [CNF.satAux, CNF.sat_of_no_vars hno]
    cases φ <;> simp
  | v :: vs, φ, hcov => by
    simp only [CNF.satAux, Bool.or_eq_true]
    have hsub : ∀ (b : Bool) (u : Nat), u ∈ (φ.substVar v b).vars → u ∈ vs := by
      intro b u hu
      obtain ⟨huφ, hne⟩ := CNF.mem_vars_substVar hu
      have hmem := hcov u huφ
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact False.elim (hne rfl)
      · exact hrest
    rw [CNF.satAux_eq_true_iff vs _ (hsub false), CNF.satAux_eq_true_iff vs _ (hsub true),
      ← CNF.sat_iff_substVar_or φ v]

/-- Computable `CNF` satisfiability decider. -/
def CNF.satBool (φ : CNF) : Bool :=
  CNF.satAux φ.vars φ

/-- `φ.satBool = true` iff `φ.sat`. -/
@[simp] theorem CNF.satBool_eq_true_iff (φ : CNF) : φ.satBool = true ↔ φ.sat :=
  CNF.satAux_eq_true_iff φ.vars φ (fun _ h => h)

/-- Canonical encoding of a literal `⟨var, pos⟩` as `pairWord (natToBits var) [pos]`. -/
def encodeLit (l : Lit) : Word :=
  pairWord (natToBits l.var) [l.pos]

/-- Total structural decoder inverting `encodeLit`. -/
def decodeLit (w : Word) : Lit :=
  ⟨natOfBits (fstWord w), wordToBool (sndWord w)⟩

/-- `decodeLit` is a left inverse to `encodeLit`. -/
@[simp] theorem decodeLit_encodeLit (l : Lit) : decodeLit (encodeLit l) = l := by
  cases l; simp [encodeLit, decodeLit]

/-- Canonical encoding of a clause as an encoded list of encoded literals. -/
def encodeClause (c : Clause) : Word :=
  encodeWordList (c.map encodeLit)

/-- Total structural decoder inverting `encodeClause`. -/
def decodeClause (w : Word) : Clause :=
  (decodeWordList w).map decodeLit

/-- `decodeClause` is a left inverse to `encodeClause`. -/
@[simp] theorem decodeClause_encodeClause (c : Clause) : decodeClause (encodeClause c) = c := by
  simp [encodeClause, decodeClause, List.map_map, Function.comp_def]

/-- Canonical encoding of a `CNF` formula as an encoded list of encoded clauses. -/
def encodeCNF (φ : CNF) : Word :=
  encodeWordList (φ.map encodeClause)

/-- Total structural decoder inverting `encodeCNF`. -/
def decodeCNF (w : Word) : CNF :=
  (decodeWordList w).map decodeClause

/-- `decodeCNF` is a left inverse to `encodeCNF`. -/
@[simp] theorem decodeCNF_encodeCNF (φ : CNF) : decodeCNF (encodeCNF φ) = φ := by
  simp [encodeCNF, decodeCNF, List.map_map, Function.comp_def]

/-- The decision language `CNF-SAT` on binary words via `decodeCNF`. -/
def cnfSatLang : Lang :=
  fun w => (decodeCNF w).satBool

/-- `cnfSatLang (encodeCNF φ) = φ.satBool` for every `CNF` formula `φ`. -/
@[simp] theorem cnfSatLang_encodeCNF (φ : CNF) : cnfSatLang (encodeCNF φ) = φ.satBool := by
  simp [cnfSatLang]

/-- `cnfSatLang w = true` iff `(decodeCNF w).sat`. -/
theorem cnfSatLang_iff (w : Word) : cnfSatLang w = true ↔ (decodeCNF w).sat := by
  simp [cnfSatLang]

/-- Substituting a variable never increases the canonical encoding length of a `CNF` formula. -/
theorem CNF.encode_substVar_length_le (φ : CNF) (v : Nat) (b : Bool) :
    (encodeCNF (φ.substVar v b)).length ≤ (encodeCNF φ).length := by
  unfold encodeCNF CNF.substVar
  have haux : ∀ (cs : CNF),
      (encodeWordList
        (((cs.filter fun c => !decide (Lit.mk v b ∈ c)).map fun c =>
            c.filter fun l => decide (l ≠ Lit.mk v (!b))).map encodeClause)).length ≤
      (encodeWordList (cs.map encodeClause)).length := by
    intro cs
    induction cs with
    | nil => simp
    | cons c rest ih =>
      simp only [List.filter_cons, List.map_cons, encodeWordList_cons_length]
      split
      · simp only [List.map_cons, encodeWordList_cons_length]
        have hc : (encodeClause (c.filter fun l => decide (l ≠ Lit.mk v (!b)))).length ≤
            (encodeClause c).length := by
          unfold encodeClause
          have hf := encodeWordList_filter_length_le
            (fun w => decide (w ≠ encodeLit (Lit.mk v (!b)))) (c.map encodeLit)
          have heq : (c.filter fun l => decide (l ≠ Lit.mk v (!b))).map encodeLit =
              (c.map encodeLit).filter fun w => decide (w ≠ encodeLit (Lit.mk v (!b))) := by
            rw [List.filter_map]
            congr 1
            apply List.filter_congr
            intro l _
            simp only [Function.comp_apply]
            apply Bool.eq_iff_iff.mpr
            simp only [decide_eq_true_eq, ne_eq]
            constructor
            · intro hne heq
              exact hne (by have := congrArg decodeLit heq; simpa using this)
            · intro hne heq
              exact hne (congrArg encodeLit heq)
          rw [heq]
          exact hf
        omega
      · omega
  exact haux φ

/-- Concrete `WordProg` canonicalizing any binary word `w` into `encodeCNF (decodeCNF w)`. -/
def normCNFProg : WordProg :=
  let normLit : WordProg :=
    WordProg.pair
      (WordProg.canonBin (WordProg.comp .fst .snd))
      (WordProg.ite (WordProg.comp .snd .snd) (.const [true]) (.const [false]))
  let normClause : WordProg :=
    WordProg.comp (WordProg.mapList normLit) (WordProg.pair (.const []) .snd)
  WordProg.comp (WordProg.mapList normClause) (WordProg.pair (.const []) .id)

/-- `normCNFProg.eval w` equals `encodeCNF (decodeCNF w)` for every binary word `w`. -/
@[simp] theorem normCNFProg_eval (w : Word) :
    normCNFProg.eval w = encodeCNF (decodeCNF w) := by
  unfold normCNFProg encodeCNF decodeCNF
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, encodeClause, decodeClause, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  simp only [Function.comp_apply, encodeLit, decodeLit]
  cases wordToBool (sndWord l) <;> rfl

/-- Concrete `WordProg` computing `encodeCNF (φ.substVar v b)` from
`pairWord (pairWord (natToBits v) [b]) (encodeCNF φ)`. -/
def cnfSubstVarProg : WordProg :=
  -- Input: `pairWord (pairWord vBits [b]) encCNF`.
  let litPos : WordProg := .fst
  let litNeg : WordProg :=
    WordProg.pair (WordProg.comp .fst .fst)
      (WordProg.notB (WordProg.comp .snd .fst))
  -- Predicate on `pairWord litPos clauseEnc`: `!(litPos ∈ clauseEnc)`.
  let keepClause : WordProg :=
    WordProg.notB (WordProg.anyList (WordProg.eqW .fst .snd))
  -- Filter clauses not containing `litPos`:
  let filteredClauses : WordProg :=
    WordProg.comp (WordProg.filterList keepClause) (WordProg.pair litPos .snd)
  -- Strip `litNeg` from a single clause `pairWord litNeg clauseEnc`:
  let stripNeg : WordProg :=
    WordProg.filterList (WordProg.notB (WordProg.eqW .fst .snd))
  WordProg.comp (WordProg.mapList stripNeg) (WordProg.pair litNeg filteredClauses)

/-- `cnfSubstVarProg` computes `encodeCNF (φ.substVar v b)` exactly. -/
theorem cnfSubstVarProg_eval (v : Nat) (b : Bool) (φ : CNF) :
    cnfSubstVarProg.eval (pairWord (pairWord (natToBits v) [b]) (encodeCNF φ)) =
      encodeCNF (φ.substVar v b) := by
  unfold cnfSubstVarProg encodeCNF CNF.substVar
  simp only [WordProg.eval, WordProg.notB, fstWord_pairWord, sndWord_pairWord,
    decodeWordList_encodeWordList, wordToBool_singleton]
  have hneg_lit :
      pairWord (natToBits v) (if b = true then [false] else [true]) = encodeLit (Lit.mk v (!b)) := by
    cases b <;> rfl
  have hpos_lit : pairWord (natToBits v) [b] = encodeLit (Lit.mk v b) := rfl
  rw [hneg_lit]
  -- Step 1: show the filtered clause list matches.
  have hfilt :
      (φ.map encodeClause).filter
        (fun c =>
          wordToBool
            (if ((decodeWordList c).any fun l => decide (pairWord (natToBits v) [b] = l)) = true
             then [false] else [true])) =
      (φ.filter fun c => !decide (Lit.mk v b ∈ c)).map encodeClause := by
    rw [List.filter_map]
    apply congrArg (List.map encodeClause)
    apply List.filter_congr
    intro c _
    simp only [Function.comp_apply, encodeClause, decodeWordList_encodeWordList, hpos_lit]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, List.any_map]
    by_cases hmem : Lit.mk v b ∈ c
    · have hany :
          ((c.any fun l => decide (encodeLit (Lit.mk v b) = encodeLit l))) = true := by
        rw [List.any_eq_true]
        exact ⟨Lit.mk v b, hmem, by simp⟩
      have hany' :
          (List.any c ((fun l => decide (encodeLit (Lit.mk v b) = l)) ∘ encodeLit)) = true := hany
      rw [hany']
      simp [hmem]
    · have hany :
          ((c.any fun l => decide (encodeLit (Lit.mk v b) = encodeLit l))) = false := by
        rw [List.any_eq_false]
        intro l hl
        simp only [decide_eq_true_eq]
        intro heq
        have hle : Lit.mk v b = l := by
          have := congrArg decodeLit heq
          simpa using this
        exact hmem (hle ▸ hl)
      have hany' :
          (List.any c ((fun l => decide (encodeLit (Lit.mk v b) = l)) ∘ encodeLit)) = false := hany
      rw [hany']
      simp [hmem]
  rw [hfilt, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro c _
  simp only [Function.comp_apply, encodeClause, decodeWordList_encodeWordList]
  congr 1
  rw [List.filter_map]
  apply congrArg (List.map encodeLit)
  apply List.filter_congr
  intro l _
  simp only [Function.comp_apply]
  apply Bool.eq_iff_iff.mpr
  by_cases hle : l = Lit.mk v (!b)
  · subst hle; simp
  · have hne : encodeLit (Lit.mk v (!b)) ≠ encodeLit l := by
      intro heq
      have := congrArg decodeLit heq
      simp at this
      exact hle this.symm
    simp [hle, hne]

/-! ## Section 2: Linear-Size `CNF` Disjunction `CNF.orDisj` and `cnfOrDisjProg` -/

/-- Shifts a literal's variable to `2 * var` (leaving odd indices free for fresh selector vars). -/
def Lit.shiftEven (l : Lit) : Lit :=
  ⟨2 * l.var, l.pos⟩

/-- Shifts every literal in a clause to an even variable index. -/
def Clause.shiftEven (c : Clause) : Clause :=
  c.map Lit.shiftEven

/-- Evaluates `c.shiftEven` under `β` as `c` evaluated under `v ↦ β (2 * v)`. -/
theorem Clause.eval_shiftEven (β : Nat → Bool) (c : Clause) :
    c.shiftEven.eval β = c.eval (fun v => β (2 * v)) := by
  simp only [Clause.shiftEven, Clause.eval, List.any_map]
  rfl

/-- Linear-size selector-variable `CNF` disjunction of a list of formulas `fs`:
introduces fresh odd selector variables `2 * i + 1` (`i < |fs|`), shifts all original variables
to even indices `2 * v`, requires at least one selector to be `true`, and guards every clause of
`fs[i]` with `¬s_i`. -/
def CNF.orDisj (fs : List CNF) : CNF :=
  let selClause : Clause := (List.range fs.length).map fun i => ⟨2 * i + 1, true⟩
  let bodyClauses : List Clause :=
    fs.zipIdx.flatMap fun p =>
      p.1.map fun c => ⟨2 * p.2 + 1, false⟩ :: c.shiftEven
  selClause :: bodyClauses

/-- Exact soundness and completeness of `CNF.orDisj`:
`(CNF.orDisj fs).sat ↔ ∃ φ ∈ fs, φ.sat`. -/
theorem CNF.sat_orDisj_iff (fs : List CNF) :
    (CNF.orDisj fs).sat ↔ ∃ φ ∈ fs, φ.sat := by
  constructor
  · rintro ⟨β, hβ⟩
    simp only [CNF.orDisj, CNF.eval, List.all_cons, Bool.and_eq_true] at hβ
    obtain ⟨hsel, hbody⟩ := hβ
    simp only [Clause.eval, List.any_map, List.any_eq_true, List.mem_range,
      Function.comp_apply, Lit.eval, ↓reduceIte] at hsel
    obtain ⟨i, hi_lt, hβi⟩ := hsel
    refine ⟨fs[i]'hi_lt, List.getElem_mem hi_lt, fun v => β (2 * v), ?_⟩
    simp only [CNF.eval, List.all_eq_true]
    intro c hc
    have hmem_zip : (fs[i]'hi_lt, i) ∈ fs.zipIdx := by
      have hlen_zip : i < fs.zipIdx.length := by simp [hi_lt]
      have hget : fs.zipIdx[i]'hlen_zip = (fs[i]'hi_lt, i) := by simp
      rw [← hget]
      exact List.getElem_mem hlen_zip
    have hcl_mem : (⟨2 * i + 1, false⟩ :: c.shiftEven) ∈
        fs.zipIdx.flatMap fun p => p.1.map fun c => ⟨2 * p.2 + 1, false⟩ :: c.shiftEven := by
      rw [List.mem_flatMap]
      exact ⟨(fs[i]'hi_lt, i), hmem_zip, List.mem_map.mpr ⟨c, hc, rfl⟩⟩
    have hcl_eval : Clause.eval β (⟨2 * i + 1, false⟩ :: c.shiftEven) = true := by
      rw [List.all_eq_true] at hbody
      exact hbody _ hcl_mem
    have hcl_eval' : Clause.eval β c.shiftEven = true := by
      simpa [Clause.eval, Lit.eval, hβi] using hcl_eval
    rwa [Clause.eval_shiftEven] at hcl_eval'
  · rintro ⟨φ, hφ_mem, α, hα⟩
    obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hφ_mem
    let β : Nat → Bool := fun n =>
      if n % 2 = 0 then α (n / 2) else decide (n / 2 = i)
    refine ⟨β, ?_⟩
    simp only [CNF.orDisj, CNF.eval, List.all_cons, Bool.and_eq_true]
    constructor
    · simp only [Clause.eval, List.any_map, List.any_eq_true, List.mem_range,
        Function.comp_apply, Lit.eval, ↓reduceIte]
      refine ⟨i, hi_lt, ?_⟩
      simp only [β]
      have hdiv : (2 * i + 1) / 2 = i := by omega
      simp [hdiv]
    · rw [List.all_eq_true]
      intro cl hcl
      rw [List.mem_flatMap] at hcl
      obtain ⟨⟨ψ, j⟩, hzip, hmap⟩ := hcl
      rw [List.mem_map] at hmap
      obtain ⟨c, hc, rfl⟩ := hmap
      have hcl_cons : Clause.eval β (⟨2 * j + 1, false⟩ :: c.shiftEven) =
          (!β (2 * j + 1) || Clause.eval β c.shiftEven) := by
        simp [Clause.eval, Lit.eval]
      rw [hcl_cons, Bool.or_eq_true]
      by_cases hji : j = i
      · subst hji
        right
        rw [Clause.eval_shiftEven]
        have hψ : ψ = fs[j]'hi_lt := by
          have hmem := List.mem_zipIdx hzip
          have hj_lt : j < fs.length := by omega
          exact (by simpa using hmem.2.2)
        subst hψ
        have hfun : (fun v => β (2 * v)) = α := by
          funext v
          simp only [β]
          have hmod : (2 * v) % 2 = 0 := by omega
          have hdiv : (2 * v) / 2 = v := by omega
          simp [hmod, hdiv]
        rw [hfun]
        rw [CNF.eval, List.all_eq_true] at hα
        exact hα c hc
      · left
        simp only [β]
        have hdiv : (2 * j + 1) / 2 = j := by omega
        simp [hdiv, hji]

/-- Encoding length of a shifted literal `l.shiftEven` is at most `(encodeLit l).length + 2`. -/
theorem encodeLit_shiftEven_length_le (l : Lit) :
    (encodeLit l.shiftEven).length ≤ (encodeLit l).length + 2 := by
  simp only [encodeLit, Lit.shiftEven, pairWord_length, List.length_singleton]
  rw [natToBits_two_mul]
  split
  · simp
  · simp only [List.length_cons]; omega

/-- Encoding length of a shifted clause `c.shiftEven` is at most `2 * (encodeClause c).length`. -/
theorem encodeClause_shiftEven_length_le (c : Clause) :
    (encodeClause c.shiftEven).length ≤ 2 * (encodeClause c).length := by
  unfold encodeClause Clause.shiftEven
  induction c with
  | nil => simp
  | cons l ls ih =>
    simp only [List.map_cons, encodeWordList_cons_length]
    have hl := encodeLit_shiftEven_length_le l
    have hpos : 2 ≤ (encodeLit l).length := by
      simp [encodeLit, pairWord_length]
    omega

/-- Encoding length of a selector literal `⟨2 * i + 1, b⟩` for `i < k`. -/
theorem encodeLit_selector_length_le {i k : Nat} (hi : i < k) (b : Bool) :
    (encodeLit ⟨2 * i + 1, b⟩).length ≤ 2 * Nat.log 2 (k + 1) + 6 := by
  simp only [encodeLit, pairWord_length, natToBits_two_mul_add_one,
    List.length_cons, List.length_nil]
  have h1 := natToBits_length_le_log i
  have h2 : Nat.log 2 i ≤ Nat.log 2 (k + 1) := Nat.log_mono_right (by omega)
  omega

/-- Every clause `c ∈ φ` contributes `c` bounded by `encodeCNF φ`, and `φ.length ≤ (encodeCNF φ).length`. -/
theorem CNF.length_le_encodeCNF (φ : CNF) : φ.length ≤ (encodeCNF φ).length := by
  have h := decodeWordList_length_le (encodeCNF φ)
  simpa [encodeCNF] using h

/-- Encoding length bound for guarding every clause of `φ` with selector `⟨2 * i + 1, false⟩`
and shifting variables to even indices. -/
theorem encodeWordList_guarded_clauses_le (φ : CNF) {i k : Nat} (hi : i < k) :
    (encodeWordList ((φ.map fun c => ⟨2 * i + 1, false⟩ :: c.shiftEven).map encodeClause)).length ≤
      2 * (encodeCNF φ).length + φ.length * (8 * Nat.log 2 (k + 1) + 32) + 1 := by
  induction φ with
  | nil => simp [encodeCNF]
  | cons c cs ih =>
    simp only [List.map_cons, encodeWordList_cons_length, encodeCNF, List.length_cons,
      Nat.add_mul, Nat.one_mul] at ih ⊢
    have hsel := encodeLit_selector_length_le hi false
    have hsh := encodeClause_shiftEven_length_le c
    have hcl : (encodeClause (⟨2 * i + 1, false⟩ :: c.shiftEven)).length =
        2 * (encodeLit ⟨2 * i + 1, false⟩).length + 2 + (encodeClause c.shiftEven).length := by
      simp [encodeClause]
    omega

/-- **Exact Binary Encoding Length Bound for `CNF.orDisj` (`CNF.encode_orDisj_length_le`):**
For any list `fs` of `CNF` formulas each of encoding length at most `maxLen`,
`(encodeCNF (CNF.orDisj fs)).length ≤ 80 * (fs.length * (maxLen + 1) * (Nat.log 2 (fs.length + 1) + 1) + 1)`. -/
theorem CNF.encode_orDisj_length_le (fs : List CNF) (maxLen : Nat)
    (hmax : ∀ φ ∈ fs, (encodeCNF φ).length ≤ maxLen) :
    (encodeCNF (CNF.orDisj fs)).length ≤
      80 * (fs.length * (maxLen + 1) * (Nat.log 2 (fs.length + 1) + 1) + 1) := by
  set k := fs.length
  set L := Nat.log 2 (k + 1) + 1
  unfold CNF.orDisj encodeCNF
  simp only [List.map_cons, encodeWordList_cons_length]
  -- Bound the selector clause `selClause`.
  have hsel_len :
      (encodeClause ((List.range k).map fun i => ⟨2 * i + 1, true⟩)).length ≤
        k * (4 * L + 10) + 1 := by
    unfold encodeClause
    rw [List.map_map]
    have hfor : ∀ w ∈ (List.range k).map (encodeLit ∘ fun i => ⟨2 * i + 1, true⟩),
        w.length ≤ 2 * L + 4 := by
      intro w hw
      rw [List.mem_map] at hw
      obtain ⟨i, hi, rfl⟩ := hw
      have hi_lt : i < k := List.mem_range.mp hi
      have := encodeLit_selector_length_le hi_lt true
      simp only [Function.comp_apply]
      omega
    have hle := encodeWordList_length_le_of_forall hfor
    simp only [List.length_map, List.length_range] at hle
    have hmul : k * (2 * (2 * L + 4) + 2) = k * (4 * L + 10) := by ring
    omega
  -- Bound the body clauses list.
  have hbody_len :
      (encodeWordList
        ((fs.zipIdx.flatMap fun p => p.1.map fun c => ⟨2 * p.2 + 1, false⟩ :: c.shiftEven).map
          encodeClause)).length ≤
        k * (maxLen * (8 * L + 26) + 1) + 1 := by
    rw [List.map_flatMap]
    have haux : ∀ (ps : List (CNF × Nat)),
        (∀ p ∈ ps, (encodeCNF p.1).length ≤ maxLen ∧ p.2 < k) →
        (encodeWordList (ps.flatMap fun p =>
          (p.1.map fun c => ⟨2 * p.2 + 1, false⟩ :: c.shiftEven).map encodeClause)).length ≤
          ps.length * (maxLen * (8 * L + 26) + 1) + 1 := by
      intro ps
      induction ps with
      | nil => intro _; simp
      | cons p rest ih =>
        intro hp
        simp only [List.flatMap_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
        have happ := encodeWordList_append_length
          ((p.1.map fun c => ⟨2 * p.2 + 1, false⟩ :: c.shiftEven).map encodeClause)
          (rest.flatMap fun q =>
            (q.1.map fun c => ⟨2 * q.2 + 1, false⟩ :: c.shiftEven).map encodeClause)
        have ⟨hφ_le, hi_lt⟩ := hp p (List.mem_cons_self ..)
        have hlen_φ : p.1.length ≤ maxLen := le_trans (CNF.length_le_encodeCNF p.1) hφ_le
        have hguard := encodeWordList_guarded_clauses_le p.1 hi_lt
        have hmul1 : p.1.length * (8 * Nat.log 2 (k + 1) + 32) ≤ maxLen * (8 * L + 24) := by
          have h1 : 8 * Nat.log 2 (k + 1) + 32 = 8 * L + 24 := by omega
          rw [h1]
          exact Nat.mul_le_mul_right _ hlen_φ
        have hih := ih (fun q hq => hp q (List.mem_cons_of_mem p hq))
        nlinarith
    have hzip_ok : ∀ p ∈ fs.zipIdx, (encodeCNF p.1).length ≤ maxLen ∧ p.2 < k := by
      intro p hp
      have hmem := List.mem_zipIdx hp
      have hi_lt : p.2 < k := by simp [k]; omega
      have hget : p.1 = fs[p.2]'hi_lt := by simpa using hmem.2.2
      exact ⟨hmax p.1 (hget ▸ List.getElem_mem hi_lt), hi_lt⟩
    have hres := haux fs.zipIdx hzip_ok
    simpa [k] using hres
  have h1 : 1 ≤ L := by omega
  nlinarith

/-- Corollary of `CNF.encode_orDisj_length_le` when `fs.length ≤ 2 ^ r`. -/
theorem CNF.encode_orDisj_length_le_pow2 (fs : List CNF) (r maxLen : Nat)
    (hlen : fs.length ≤ 2 ^ r) (hmax : ∀ φ ∈ fs, (encodeCNF φ).length ≤ maxLen) :
    (encodeCNF (CNF.orDisj fs)).length ≤
      80 * (2 ^ r * (maxLen + 1) * (r + 2) + 1) := by
  have hbase := CNF.encode_orDisj_length_le fs maxLen hmax
  have hlog : Nat.log 2 (fs.length + 1) + 1 ≤ r + 2 := by
    have h1 : fs.length + 1 < 2 ^ (r + 1) + 1 := by
      have hpow : 2 ^ r + 1 ≤ 2 ^ (r + 1) := by
        rw [pow_succ]
        have : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
        omega
      omega
    have h2 : Nat.log 2 (fs.length + 1) ≤ r + 1 := by
      by_cases hz : fs.length + 1 < 2 ^ (r + 1)
      · have hlt := Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) hz
        change Nat.log 2 (fs.length + 1) < r + 1 at hlt
        omega
      · have heq : fs.length + 1 = 2 ^ (r + 1) := by omega
        rw [heq, Nat.log_pow (by decide)]
    omega
  have hmul1 : fs.length * (maxLen + 1) ≤ 2 ^ r * (maxLen + 1) :=
    Nat.mul_le_mul_right _ hlen
  have hmul2 : fs.length * (maxLen + 1) * (Nat.log 2 (fs.length + 1) + 1) ≤
      2 ^ r * (maxLen + 1) * (r + 2) :=
    Nat.mul_le_mul hmul1 hlog
  omega

/-- Concrete `WordProg` computing `encodeCNF (CNF.orDisj fs)` from
`encodeWordList (fs.map encodeCNF)`. -/
def cnfOrDisjProg : WordProg :=
  -- Input: `w = encodeWordList (fs.map encodeCNF)`.
  -- Selector literal `⟨2 * i + 1, true⟩` from `pairWord [] (unary i)`:
  let mkSelLit : WordProg :=
    WordProg.pair (WordProg.app (.const [true]) (WordProg.natToBitsU .snd)) (.const [true])
  let selClause : WordProg :=
    WordProg.comp (WordProg.mapList mkSelLit)
      (WordProg.pair (.const []) (WordProg.rangeList (WordProg.lenList .id)))
  -- Shift literal `l` to `l.shiftEven`: `pairWord (if vBits = [] then [] else false :: vBits) pos`:
  let shiftLit : WordProg :=
    WordProg.pair
      (WordProg.ite (WordProg.eqW (WordProg.comp .fst .snd) (.const []))
        (.const [])
        (WordProg.app (.const [false]) (WordProg.comp .fst .snd)))
      (WordProg.comp .snd .snd)
  -- Guard a clause `c` with `guardLit` (input `pairWord guardLit c`):
  let guardClause : WordProg :=
    WordProg.consList .fst
      (WordProg.comp (WordProg.mapList shiftLit) (WordProg.pair (.const []) .snd))
  -- For an indexed entry `pairWord [] (pairWord (unary i) encPhi)`:
  let guardFormula : WordProg :=
    WordProg.comp (WordProg.mapList guardClause)
      (WordProg.pair
        (WordProg.pair
          (WordProg.app (.const [true]) (WordProg.natToBitsU (WordProg.comp .fst .snd)))
          (.const [false]))
        (WordProg.comp .snd .snd))
  let bodyClauses : WordProg :=
    WordProg.comp (WordProg.flatMapList guardFormula)
      (WordProg.pair (.const []) (WordProg.enumList .id))
  WordProg.consList selClause bodyClauses

/-- `cnfOrDisjProg` computes `encodeCNF (CNF.orDisj fs)` exactly on every list of encoded CNFs. -/
theorem cnfOrDisjProg_eval (fs : List CNF) :
    cnfOrDisjProg.eval (encodeWordList (fs.map encodeCNF)) = encodeCNF (CNF.orDisj fs) := by
  unfold cnfOrDisjProg CNF.orDisj encodeCNF
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList,
    List.length_map, unary_length, List.map_cons, List.map_map]
  congr 1
  congr 1
  · -- Selector clause equality
    simp only [encodeClause, List.map_map]
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, encodeLit, natToBits_two_mul_add_one, unary_length]
    rfl
  · -- Body clauses equality
    rw [List.zipIdx_map, List.map_map, List.flatMap_map, List.map_flatMap]
    apply List.flatMap_congr
    intro p _
    rcases p with ⟨φ, i⟩
    simp only [Function.comp_apply, Prod.map_apply, id_eq, fstWord_pairWord, sndWord_pairWord,
      unary_length, decodeWordList_encodeWordList, List.map_map]
    apply List.map_congr_left
    intro c _
    simp only [Function.comp_apply, encodeClause, Clause.shiftEven, List.map_cons,
      decodeWordList_encodeWordList, List.map_map]
    congr 1
    congr 1
    · simp [encodeLit, natToBits_two_mul_add_one]
    · apply List.map_congr_left
      intro l _
      simp only [Function.comp_apply, encodeLit, Lit.shiftEven, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, natToBits_two_mul]
      cases hv : l.var with
      | zero => simp [natToBits]
      | succ k =>
        have hne : natToBits (k + 1) ≠ [] := by rw [natToBits]; simp
        simp [hne]

/-! ## Section 3: Concrete Tseitin Circuit-to-`CNF` Compiler (`inNP_reducesM_cnfSatLang`) -/

/-- Wire variable helper for Tseitin compilation: wire `a` at gate `i` uses odd variable
`2 * (a + 1) + 1` when `a < i`, and the constant-`false` variable `1` otherwise. -/
def tseitinWireVar (i a : Nat) : Nat :=
  if a < i then 2 * (a + 1) + 1 else 1

/-- Clauses encoding a single gate `g` at index `i` (output variable `w = 2 * (i + 1) + 1`). -/
def tseitinGateClauses (i : Nat) (g : GateOp) : CNF :=
  let w := 2 * (i + 1) + 1
  match g with
  | .const true => [[⟨w, true⟩]]
  | .const false => [[⟨w, false⟩]]
  | .input idx => [[⟨w, false⟩, ⟨2 * idx, true⟩], [⟨w, true⟩, ⟨2 * idx, false⟩]]
  | .notG a =>
    let wa := tseitinWireVar i a
    [[⟨w, false⟩, ⟨wa, false⟩], [⟨w, true⟩, ⟨wa, true⟩]]
  | .andG a b =>
    let wa := tseitinWireVar i a
    let wb := tseitinWireVar i b
    [[⟨w, false⟩, ⟨wa, true⟩], [⟨w, false⟩, ⟨wb, true⟩], [⟨w, true⟩, ⟨wa, false⟩, ⟨wb, false⟩]]
  | .orG a b =>
    let wa := tseitinWireVar i a
    let wb := tseitinWireVar i b
    [[⟨w, true⟩, ⟨wa, false⟩], [⟨w, true⟩, ⟨wb, false⟩], [⟨w, false⟩, ⟨wa, true⟩, ⟨wb, true⟩]]

/-- Complete Tseitin `CNF` compilation of an acyclic Boolean circuit `C`. -/
def tseitinCNF (C : BoolCircuit) : CNF :=
  match C with
  | [] => [[]]
  | _ :: _ =>
    let falseClause : Clause := [⟨1, false⟩]
    let outClause : Clause := [⟨2 * C.length + 1, true⟩]
    let gateClauses : CNF := C.zipIdx.flatMap fun p => tseitinGateClauses p.2 p.1
    falseClause :: outClause :: gateClauses

/-- Helper: length of `BoolCircuit.evalWires.go`. -/
private theorem evalWires_go_length (α : Nat → Bool) :
    ∀ (gs : List GateOp) (acc : List Bool),
      (BoolCircuit.evalWires.go α acc gs).length = acc.length + gs.length
  | [], acc => by simp [BoolCircuit.evalWires.go]
  | h :: hs, acc => by
    unfold BoolCircuit.evalWires.go
    rw [evalWires_go_length α hs (acc ++ [h.eval α acc])]
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

/-- Helper: length of `BoolCircuit.evalWires`. -/
theorem BoolCircuit.evalWires_length (α : Nat → Bool) (C : BoolCircuit) :
    (BoolCircuit.evalWires α C).length = C.length := by
  cases C with
  | nil => rfl
  | cons g gs =>
    unfold BoolCircuit.evalWires
    rw [evalWires_go_length α gs [g.eval α []]]
    simp only [List.length_cons, List.length_nil]
    omega

/-- Helper characterizing `BoolCircuit.evalWires.go` wire values. -/
private theorem evalWires_go_spec (α : Nat → Bool) :
    ∀ (gs : List GateOp) (acc : List Bool),
      (∀ j (hj : j < acc.length),
        (BoolCircuit.evalWires.go α acc gs)[j]'(by rw [evalWires_go_length]; omega) = acc[j]'hj) ∧
      (∀ k (hk : k < gs.length),
        (BoolCircuit.evalWires.go α acc gs)[acc.length + k]'(by rw [evalWires_go_length]; omega) =
          (gs[k]'hk).eval α ((BoolCircuit.evalWires.go α acc gs).take (acc.length + k)))
  | [], acc => by
    exact ⟨fun j hj => rfl, fun k hk => by cases hk⟩
  | h :: hs, acc => by
    unfold BoolCircuit.evalWires.go
    have ⟨hpref, hnew⟩ := evalWires_go_spec α hs (acc ++ [h.eval α acc])
    refine ⟨?_, ?_⟩
    · intro j hj
      have hj' : j < (acc ++ [h.eval α acc]).length := by simp; omega
      have h1 := hpref j hj'
      rw [List.getElem_append_left hj] at h1
      exact h1
    · intro k hk
      cases k with
      | zero =>
        have hj' : acc.length < (acc ++ [h.eval α acc]).length := by simp
        have h1 := hpref acc.length hj'
        have h2 : (acc ++ [h.eval α acc])[acc.length]'hj' = h.eval α acc := by
          rw [List.getElem_append_right (le_refl _)]
          simp
        have htake : (BoolCircuit.evalWires.go α (acc ++ [h.eval α acc]) hs).take acc.length = acc := by
          apply List.ext_getElem
          · rw [List.length_take, evalWires_go_length]; simp; omega
          · intro j h1 h2
            rw [List.getElem_take]
            have hj2 : j < (acc ++ [h.eval α acc]).length := by simp; omega
            have hp := hpref j hj2
            rw [List.getElem_append_left h2] at hp
            exact hp
        simpa [htake] using h1.trans h2
      | succ k' =>
        have hk' : k' < hs.length := by simpa using hk
        have h1 := hnew k' hk'
        have hidx : (acc ++ [h.eval α acc]).length + k' = acc.length + (k' + 1) := by
          simp only [List.length_append, List.length_cons, List.length_nil]
          omega
        simp only [hidx] at h1
        exact h1

/-- Characterizes every wire `i < C.length` of `BoolCircuit.evalWires α C` in terms of earlier
wires. -/
theorem BoolCircuit.evalWires_spec (α : Nat → Bool) (C : BoolCircuit) :
    ∀ (i : Nat) (hi : i < C.length),
      (BoolCircuit.evalWires α C)[i]'(by rw [BoolCircuit.evalWires_length]; exact hi) =
        (C[i]'hi).eval α ((BoolCircuit.evalWires α C).take i) := by
  cases C with
  | nil => intro i hi; cases hi
  | cons g gs =>
    have ⟨hpref, hnew⟩ := evalWires_go_spec α gs [g.eval α []]
    intro i hi
    cases i with
    | zero =>
      have h0 := hpref 0 (by simp)
      simpa [BoolCircuit.evalWires] using h0
    | succ k =>
      have hk : k < gs.length := by simpa using hi
      have h1 := hnew k hk
      simpa [BoolCircuit.evalWires, Nat.add_comm] using h1

/-- Exact evaluation of `tseitinGateClauses`: they hold under `β` (assuming `β 1 = false`) iff
`β (2 * (i + 1) + 1)` matches `g.eval` using the earlier wire values `j ↦ β (2 * (j + 1) + 1)`. -/
theorem tseitinGateClauses_eval_iff (β : Nat → Bool) (hβ1 : β 1 = false) (i : Nat) (g : GateOp)
    (vals : List Bool) (hlen : vals.length = i)
    (hvals : ∀ j (hj : j < i), vals[j]'(by omega) = β (2 * (j + 1) + 1)) :
    (tseitinGateClauses i g).eval β = true ↔
      β (2 * (i + 1) + 1) = g.eval (fun idx => β (2 * idx)) vals := by
  have hgetD : ∀ a : Nat, vals.getD a false = β (tseitinWireVar i a) := by
    intro a
    unfold tseitinWireVar
    by_cases ha : a < i
    · simp only [ha, ↓reduceIte]
      have ha' : a < vals.length := by omega
      have hget : vals.getD a false = vals[a]'ha' := by
        simp [List.getD, ha']
      rw [hget, hvals a ha]
    · simp only [ha, ↓reduceIte, hβ1]
      have ha' : vals.length ≤ a := by omega
      simp [List.getD, show ¬(a < vals.length) by omega]
  cases g with
  | const b =>
    cases b <;> simp [tseitinGateClauses, CNF.eval, Clause.eval, Lit.eval, GateOp.eval]
  | input idx =>
    simp only [tseitinGateClauses, CNF.eval, Clause.eval, Lit.eval, GateOp.eval,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false,
      Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, ↓reduceIte]
    cases β (2 * (i + 1) + 1) <;> cases β (2 * idx) <;> decide
  | notG a =>
    simp only [tseitinGateClauses, CNF.eval, Clause.eval, Lit.eval, GateOp.eval, hgetD a,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false,
      Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, ↓reduceIte]
    cases β (2 * (i + 1) + 1) <;> cases β (tseitinWireVar i a) <;> decide
  | andG a b =>
    simp only [tseitinGateClauses, CNF.eval, Clause.eval, Lit.eval, GateOp.eval, hgetD a, hgetD b,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false,
      Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, ↓reduceIte]
    cases β (2 * (i + 1) + 1) <;> cases β (tseitinWireVar i a) <;> cases β (tseitinWireVar i b) <;>
      decide
  | orG a b =>
    simp only [tseitinGateClauses, CNF.eval, Clause.eval, Lit.eval, GateOp.eval, hgetD a, hgetD b,
      List.all_cons, List.all_nil, List.any_cons, List.any_nil, Bool.and_true, Bool.or_false,
      Bool.and_eq_true, Bool.or_eq_true, Bool.false_eq_true, ↓reduceIte]
    cases β (2 * (i + 1) + 1) <;> cases β (tseitinWireVar i a) <;> cases β (tseitinWireVar i b) <;>
      decide

/-- Helper: `getLastD` on a nonempty Boolean list equals its final element. -/
private theorem list_getLastD_eq_getElem :
    ∀ (xs : List Bool) (hne : xs ≠ []),
      xs.getLastD false = xs[xs.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) (by decide))
  | [], hne => False.elim (hne rfl)
  | [b], _ => rfl
  | _ :: b :: bs, _ => by
    have hne' : b :: bs ≠ [] := List.cons_ne_nil _ _
    have ih := list_getLastD_eq_getElem (b :: bs) hne'
    simpa [List.getLastD] using ih

/-- **Tseitin Equisatisfiability Theorem (`tseitinCNF_sat_iff`):**
For every acyclic Boolean circuit `C`, `(tseitinCNF C).sat ↔ C.sat`. -/
theorem tseitinCNF_sat_iff (C : BoolCircuit) :
    (tseitinCNF C).sat ↔ C.sat := by
  cases C with
  | nil =>
    constructor
    · rintro ⟨β, hβ⟩; simp [tseitinCNF, CNF.eval, Clause.eval] at hβ
    · rintro ⟨α, hα⟩; simp [BoolCircuit.eval, BoolCircuit.evalWires] at hα
  | cons g gs =>
    set C' := g :: gs
    have hpos : 0 < C'.length := by simp [C']
    constructor
    · rintro ⟨β, hβ⟩
      simp only [tseitinCNF, C', CNF.eval, List.all_cons, Bool.and_eq_true] at hβ
      obtain ⟨hfalse, hout, hgates⟩ := hβ
      have hβ1 : β 1 = false := by
        simpa [Clause.eval, Lit.eval] using hfalse
      have hβout : β (2 * C'.length + 1) = true := by
        simpa [C', Clause.eval, Lit.eval] using hout
      let α : Nat → Bool := fun idx => β (2 * idx)
      have hwlen : (BoolCircuit.evalWires α C').length = C'.length :=
        BoolCircuit.evalWires_length α C'
      have hwspec := BoolCircuit.evalWires_spec α C'
      have hagree : ∀ i (hi : i < C'.length),
          (BoolCircuit.evalWires α C')[i]'(by omega) = β (2 * (i + 1) + 1) := by
        intro i
        induction i using Nat.strong_induction_on with
        | h i ih =>
          intro hi
          rw [hwspec i hi]
          have hmem_zip : (C'[i]'hi, i) ∈ C'.zipIdx := by
            have hlt : i < C'.zipIdx.length := by simp [hi]
            have hget : C'.zipIdx[i]'hlt = (C'[i]'hi, i) := by simp
            rw [← hget]
            exact List.getElem_mem hlt
          have hg_eval : (tseitinGateClauses i (C'[i]'hi)).eval β = true := by
            rw [CNF.eval, List.all_eq_true]
            intro cl hcl
            rw [List.all_eq_true] at hgates
            exact hgates cl (List.mem_flatMap.mpr ⟨(C'[i]'hi, i), hmem_zip, hcl⟩)
          have htake_len : ((BoolCircuit.evalWires α C').take i).length = i := by
            rw [List.length_take]; omega
          have htake_vals : ∀ j (hj : j < i),
              ((BoolCircuit.evalWires α C').take i)[j]'(by omega) = β (2 * (j + 1) + 1) := by
            intro j hj
            rw [List.getElem_take]
            exact ih j hj (lt_trans hj hi)
          have hiff := (tseitinGateClauses_eval_iff β hβ1 i (C'[i]'hi)
            ((BoolCircuit.evalWires α C').take i) htake_len htake_vals).mp hg_eval
          exact hiff.symm
      refine ⟨α, ?_⟩
      change (BoolCircuit.evalWires α C').getLastD false = true
      have hne : BoolCircuit.evalWires α C' ≠ [] := by
        intro hemp; have := congrArg List.length hemp; simp [hwlen, C'] at this
      have hlast : (BoolCircuit.evalWires α C').getLastD false =
          (BoolCircuit.evalWires α C')[C'.length - 1]'(by omega) := by
        rw [list_getLastD_eq_getElem _ hne]
        congr 1
        omega
      rw [hlast, hagree (C'.length - 1) (by omega)]
      have hidx : 2 * (C'.length - 1 + 1) + 1 = 2 * C'.length + 1 := by omega
      rw [hidx]
      exact hβout
    · rintro ⟨α, hα⟩
      have hwlen : (BoolCircuit.evalWires α C').length = C'.length :=
        BoolCircuit.evalWires_length α C'
      have hwspec := BoolCircuit.evalWires_spec α C'
      let β : Nat → Bool := fun n =>
        if n % 2 = 0 then α (n / 2)
        else if n = 1 then false
        else (BoolCircuit.evalWires α C').getD ((n - 1) / 2 - 1) false
      have hβ1 : β 1 = false := by simp [β]
      have hβeven : (fun idx => β (2 * idx)) = α := by
        funext idx
        simp only [β]
        have hmod : (2 * idx) % 2 = 0 := by omega
        have hdiv : (2 * idx) / 2 = idx := by omega
        simp [hmod, hdiv]
      have hβwire : ∀ j (hj : j < C'.length),
          β (2 * (j + 1) + 1) = (BoolCircuit.evalWires α C')[j]'(by omega) := by
        intro j hj
        simp only [β]
        have h1 : ¬ ((2 * (j + 1) + 1) % 2 = 0) := by omega
        have h2 : ¬ (2 * (j + 1) + 1 = 1) := by omega
        simp only [h1, h2, ↓reduceIte]
        have hidx : (2 * (j + 1) + 1 - 1) / 2 - 1 = j := by omega
        rw [hidx]
        simp [List.getD, show j < (BoolCircuit.evalWires α C').length by omega]
      refine ⟨β, ?_⟩
      simp only [tseitinCNF, C', CNF.eval, List.all_cons, Bool.and_eq_true]
      refine ⟨by simp [Clause.eval, Lit.eval, hβ1], ?_, ?_⟩
      · simp only [Clause.eval, Lit.eval, List.any_cons, List.any_nil, Bool.or_false, ↓reduceIte]
        have hne : BoolCircuit.evalWires α C' ≠ [] := by
          intro hemp; have := congrArg List.length hemp; simp [hwlen, C'] at this
        have hlast : (BoolCircuit.evalWires α C').getLastD false =
            (BoolCircuit.evalWires α C')[C'.length - 1]'(by omega) := by
          rw [list_getLastD_eq_getElem _ hne]
          congr 1
          omega
        have hidx : 2 * C'.length + 1 = 2 * ((C'.length - 1) + 1) + 1 := by omega
        change β (2 * C'.length + 1) = true
        rw [hidx, hβwire (C'.length - 1) (by omega), ← hlast]
        exact hα
      · rw [List.all_eq_true]
        intro cl hcl
        rw [List.mem_flatMap] at hcl
        obtain ⟨⟨gate, i⟩, hzip, hgcl⟩ := hcl
        have hmem := List.mem_zipIdx hzip
        have hi_lt : i < C'.length := by
          have : i < (g :: gs).length := by omega
          exact this
        have hget : gate = C'[i]'hi_lt := by simpa using hmem.2.2
        subst hget
        have htake_len : ((BoolCircuit.evalWires α C').take i).length = i := by
          rw [List.length_take]; omega
        have htake_vals : ∀ j (hj : j < i),
            ((BoolCircuit.evalWires α C').take i)[j]'(by omega) = β (2 * (j + 1) + 1) := by
          intro j hj
          rw [List.getElem_take, hβwire j (lt_trans hj hi_lt)]
        have hg_ok : (tseitinGateClauses i (C'[i]'hi_lt)).eval β = true := by
          rw [tseitinGateClauses_eval_iff β hβ1 i (C'[i]'hi_lt)
            ((BoolCircuit.evalWires α C').take i) htake_len htake_vals, hβeven, hβwire i hi_lt]
          exact hwspec i hi_lt
        rw [CNF.eval, List.all_eq_true] at hg_ok
        exact hg_ok cl hgcl

/-- Concrete `WordProg` computing `encodeCNF (tseitinCNF (decodeCircuit w))` in polynomial time. -/
def tseitinProg : WordProg :=
  -- Helper: given `pairWord (unary i) aBits`, returns `natToBits (tseitinWireVar i (natOfBits aBits))`.
  let wireVarBits : WordProg :=
    let inRange : WordProg :=
      WordProg.comp
        (WordProg.anyList (WordProg.eqW .fst (WordProg.natToBitsU .snd)))
        (WordProg.pair (WordProg.canonBin .snd) (WordProg.rangeList .fst))
    -- If `a < i`, emit `true :: natToBits (a + 1)`? Wait: `2 * (a + 1) + 1`!
    -- Even simpler: find `unary a` inside `rangeList (unary i)` matching `canonBin aBits`,
    -- then `app [true] (natToBitsU (app [true] unaryA))` = `natToBits (2 * (a + 1) + 1)`!
    let matchIdx : WordProg :=
      WordProg.headList
        (WordProg.comp
          (WordProg.filterList (WordProg.eqW .fst (WordProg.natToBitsU .snd)))
          (WordProg.pair (WordProg.canonBin .snd) (WordProg.rangeList .fst)))
    WordProg.ite inRange
      (WordProg.app (.const [true]) (WordProg.natToBitsU (WordProg.app (.const [true]) matchIdx)))
      (.const (natToBits 1))
  -- Build single-literal clause `encodeClause [⟨vBits, b⟩]` from `vBits : WordProg`, `b : Bool`:
  let lit1 (v : WordProg) (b : Bool) : WordProg :=
    WordProg.consList (WordProg.pair v (.const [b])) (.const (encodeWordList []))
  let lit2 (v1 : WordProg) (b1 : Bool) (v2 : WordProg) (b2 : Bool) : WordProg :=
    WordProg.consList (WordProg.pair v1 (.const [b1])) (lit1 v2 b2)
  let lit3 (v1 : WordProg) (b1 : Bool) (v2 : WordProg) (b2 : Bool) (v3 : WordProg) (b3 : Bool) :
      WordProg :=
    WordProg.consList (WordProg.pair v1 (.const [b1])) (lit2 v2 b2 v3 b3)
  let cnf1 (c1 : WordProg) : WordProg :=
    WordProg.consList c1 (.const (encodeWordList []))
  let cnf2 (c1 c2 : WordProg) : WordProg :=
    WordProg.consList c1 (cnf1 c2)
  let cnf3 (c1 c2 c3 : WordProg) : WordProg :=
    WordProg.consList c1 (cnf2 c2 c3)
  -- For an indexed gate `pairWord [] (pairWord (unary i) gateWord)`:
  let idxU : WordProg := WordProg.comp .fst .snd
  let gWord : WordProg := WordProg.comp .snd .snd
  let tag : WordProg := WordProg.comp .fst gWord
  let body : WordProg := WordProg.comp .snd gWord
  let wBits : WordProg :=
    WordProg.app (.const [true]) (WordProg.natToBitsU (WordProg.app (.const [true]) idxU))
  let idxBits : WordProg := WordProg.canonBin body
  let evenIdxBits : WordProg :=
    WordProg.ite (WordProg.eqW idxBits (.const []))
      (.const [])
      (WordProg.app (.const [false]) idxBits)
  let wa1 : WordProg := WordProg.comp wireVarBits (WordProg.pair idxU body)
  let wa2 : WordProg := WordProg.comp wireVarBits (WordProg.pair idxU (WordProg.comp .fst body))
  let wb2 : WordProg := WordProg.comp wireVarBits (WordProg.pair idxU (WordProg.comp .snd body))
  let gateClausesProg : WordProg :=
    WordProg.ite (WordProg.eqW tag (.const [false, false, false]))
      (WordProg.ite body (cnf1 (lit1 wBits true)) (cnf1 (lit1 wBits false)))
      (WordProg.ite (WordProg.eqW tag (.const [false, false, true]))
        (cnf2 (lit2 wBits false evenIdxBits true) (lit2 wBits true evenIdxBits false))
        (WordProg.ite (WordProg.eqW tag (.const [false, true, false]))
          (cnf2 (lit2 wBits false wa1 false) (lit2 wBits true wa1 true))
          (WordProg.ite (WordProg.eqW tag (.const [false, true, true]))
            (cnf3 (lit2 wBits false wa2 true) (lit2 wBits false wb2 true)
              (lit3 wBits true wa2 false wb2 false))
            (WordProg.ite (WordProg.eqW tag (.const [true, false, false]))
              (cnf3 (lit2 wBits true wa2 false) (lit2 wBits true wb2 false)
                (lit3 wBits false wa2 true wb2 true))
              (cnf1 (lit1 wBits false))))))
  let allGates : WordProg :=
    WordProg.comp (WordProg.flatMapList gateClausesProg)
      (WordProg.pair (.const []) (WordProg.enumList .id))
  let lenC : WordProg := WordProg.lenList .id
  let outVarBits : WordProg :=
    WordProg.app (.const [true]) (WordProg.natToBitsU lenC)
  let outClause : WordProg := lit1 outVarBits true
  let falseClause : WordProg := lit1 (.const (natToBits 1)) false
  WordProg.ite (WordProg.lenLt (.const []) lenC)
    (WordProg.consList falseClause (WordProg.consList outClause allGates))
    (.const (encodeCNF [[]]))

/-- Helper: filtering `range i` for `natToBits j = natToBits a` returns `[unary a]` when `a < i`
and `[]` otherwise. -/
private theorem filter_range_natToBits (i a : Nat) :
    ((List.range i).map unary).filter
      (fun u => decide (natToBits a = natToBits u.length)) =
    if a < i then [unary a] else [] := by
  have haux : ∀ (n : Nat),
      ((List.range n).map unary).filter
        (fun u => decide (natToBits a = natToBits u.length)) =
      if a < n then [unary a] else [] := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.map_singleton, List.filter_append, ih,
        List.filter_cons, List.filter_nil, unary_length]
      have hinj : (natToBits a = natToBits k) ↔ a = k := by
        constructor
        · intro h; have := congrArg natOfBits h; simpa using this
        · rintro rfl; rfl
      by_cases hlt : a < k
      · have hne : a ≠ k := by omega
        have hlt2 : a < k + 1 := by omega
        simp [hlt, hlt2, hinj, hne]
      · by_cases heq : a = k
        · subst heq
          simp
        · have hnot : ¬(a < k + 1) := by omega
          simp [hlt, hnot, hinj, heq]
  exact haux i

/-- `tseitinProg.eval w` equals `encodeCNF (tseitinCNF (decodeCircuit w))` for every word `w`. -/
theorem tseitinProg_eval (w : Word) :
    tseitinProg.eval w = encodeCNF (tseitinCNF (decodeCircuit w)) := by
  -- Helper proving `wireVarBits` evaluates to `natToBits (tseitinWireVar i (natOfBits aBits))`.
  have hwire : ∀ (i : Nat) (aBits : Word),
      (if (((List.range i).map unary).any fun u =>
            decide (natToBits (natOfBits aBits) = natToBits u.length)) = true
       then [true] ++ natToBits (1 + ((((List.range i).map unary).filter fun u =>
              decide (natToBits (natOfBits aBits) = natToBits u.length)).headD []).length)
       else natToBits 1) =
      natToBits (tseitinWireVar i (natOfBits aBits)) := by
    intro i aBits
    set a := natOfBits aBits
    have hfilt := filter_range_natToBits i a
    have hany :
        (((List.range i).map unary).any fun u => decide (natToBits a = natToBits u.length)) =
          decide (a < i) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_map, List.mem_range, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨j, hj, rfl⟩, heq⟩
        have hja : a = j := by have := congrArg natOfBits heq; simpa using this
        omega
      · intro hlt
        exact ⟨unary a, ⟨a, hlt, rfl⟩, by simp⟩
    rw [hany, hfilt]
    unfold tseitinWireVar
    by_cases hlt : a < i
    · simp only [hlt, decide_true, ↓reduceIte, List.headD_cons, unary_length, List.cons_append,
        List.nil_append]
      have h1 : 1 + a = a + 1 := Nat.add_comm 1 a
      rw [h1, ← natToBits_two_mul_add_one]
    · simp [hlt]
  unfold tseitinProg decodeCircuit
  cases hdec : decodeWordList w with
  | nil =>
    simp [WordProg.eval, hdec, tseitinCNF]
  | cons g0 gs0 =>
    have htseitin_cons :
        tseitinCNF ((g0 :: gs0).map decodeGate) =
        [{ var := 1, pos := false }] ::
          [{ var := 2 * ((g0 :: gs0).map decodeGate).length + 1, pos := true }] ::
            ((g0 :: gs0).map decodeGate).zipIdx.flatMap fun p => tseitinGateClauses p.2 p.1 := rfl
    rw [htseitin_cons]
    simp only [WordProg.eval, hdec, List.length_cons, unary_length, List.length_nil,
      Nat.zero_lt_succ, decide_true, wordToBool_singleton, ↓reduceIte,
      encodeCNF, decodeWordList_encodeWordList, fstWord_pairWord, sndWord_pairWord]
    have hmap2 : ∀ (c1 c2 : Clause) (cs : CNF),
        (c1 :: c2 :: cs).map encodeClause =
          encodeClause c1 :: encodeClause c2 :: cs.map encodeClause := fun _ _ _ => rfl
    rw [hmap2]
    congr 1
    congr 1
    congr 1
    · simp [encodeClause, encodeLit, natToBits_two_mul_add_one]
    · rw [List.map_flatMap, List.zipIdx_map, List.flatMap_map, List.flatMap_map]
      apply List.flatMap_congr
      intro p _
      rcases p with ⟨gw, i⟩
      simp only [Prod.map_apply, id_eq, fstWord_pairWord, sndWord_pairWord, unary_length]
      have hwBits : [true] ++ natToBits (1 + i) = natToBits (2 * (i + 1) + 1) := by
        simp only [List.cons_append, List.nil_append]
        rw [Nat.add_comm 1 i, ← natToBits_two_mul_add_one]
      have hlen_succ : ([true] ++ unary i).length = 1 + i := by simp; omega
      unfold decodeGate
      by_cases ht0 : fstWord gw = [false, false, false]
      · simp only [ht0, decide_true, ↓reduceIte, hlen_succ, hwBits]
        cases wordToBool (sndWord gw) <;>
          simp [tseitinGateClauses, encodeClause, encodeLit]
      · simp only [ht0, decide_false, Bool.false_eq_true, ↓reduceIte]
        by_cases ht1 : fstWord gw = [false, false, true]
        · simp only [ht1, decide_true, ↓reduceIte, hlen_succ, hwBits, tseitinGateClauses,
            List.map_cons, List.map_nil, encodeClause, encodeLit, decodeWordList_encodeWordList]
          have heven :
              (if decide (natToBits (natOfBits (sndWord gw)) = []) = true then []
               else [false] ++ natToBits (natOfBits (sndWord gw))) =
              natToBits (2 * natOfBits (sndWord gw)) := by
            rw [natToBits_two_mul]
            cases h0 : natOfBits (sndWord gw) with
            | zero => simp [natToBits]
            | succ k =>
              have hne : natToBits (k + 1) ≠ [] := by rw [natToBits]; simp
              simp [hne]
          rw [heven]
        · simp only [ht1, decide_false, Bool.false_eq_true, ↓reduceIte]
          by_cases ht2 : fstWord gw = [false, true, false]
          · simp only [ht2, decide_true, ↓reduceIte, hlen_succ, hwBits, tseitinGateClauses,
              List.map_cons, List.map_nil, encodeClause, encodeLit, decodeWordList_encodeWordList,
              List.length_append, List.length_cons, List.length_nil]
            rw [hwire i (sndWord gw)]
          · simp only [ht2, decide_false, Bool.false_eq_true, ↓reduceIte]
            by_cases ht3 : fstWord gw = [false, true, true]
            · simp only [ht3, decide_true, ↓reduceIte, hlen_succ, hwBits, tseitinGateClauses,
                List.map_cons, List.map_nil, encodeClause, encodeLit, decodeWordList_encodeWordList,
                List.length_append, List.length_cons, List.length_nil]
              rw [hwire i (fstWord (sndWord gw)), hwire i (sndWord (sndWord gw))]
            · simp only [ht3, decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases ht4 : fstWord gw = [true, false, false]
              · simp only [ht4, decide_true, ↓reduceIte, hlen_succ, hwBits, tseitinGateClauses,
                  List.map_cons, List.map_nil, encodeClause, encodeLit,
                  decodeWordList_encodeWordList, List.length_append, List.length_cons,
                  List.length_nil]
                rw [hwire i (fstWord (sndWord gw)), hwire i (sndWord (sndWord gw))]
              · simp [ht4, tseitinGateClauses, encodeClause, encodeLit, natToBits_two_mul_add_one]

/-- **Mechanized Tseitin `NP`-Completeness Transfer (`inNP_reducesM_cnfSatLang`):**
Every language in `InNP` polynomial-time many-one reduces to `cnfSatLang`. -/
theorem inNP_reducesM_cnfSatLang {L : Lang} (hL : InNP L) : ReducesM L cnfSatLang := by
  obtain ⟨gen, _, _, hgen⟩ := hL
  let redProg : WordProg := WordProg.comp tseitinProg gen
  obtain ⟨Tr, hTr⟩ := redProg.exists_clock
  refine ⟨redProg, Tr, fun w => (hTr w).1, fun w => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [hgen w]
  simp only [redProg, WordProg.eval, tseitinProg_eval, cnfSatLang_encodeCNF,
    CNF.satBool_eq_true_iff]
  exact (tseitinCNF_sat_iff (decodeCircuit (gen.eval w))).symm

/-! ## Section 4: Bit-Indexed OR-Compression and Pigeonhole Frontier Elimination -/

/-- The `r`-bit binary vector `(u.testBit 0, ..., u.testBit (r - 1))` as a `Word`. -/
def bitVec (r u : Nat) : Word :=
  (List.range r).map (Nat.testBit u)

/-- `bitVec r` is injective on `{0, ..., 2 ^ r - 1}`. -/
theorem bitVec_inj {r u v : Nat} (hu : u < 2 ^ r) (hv : v < 2 ^ r)
    (heq : bitVec r u = bitVec r v) : u = v := by
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < r
  · have hlen : b < (bitVec r u).length := by simp [bitVec, hb]
    have hget := congrArg (fun l => l.getD b false) heq
    simp [bitVec, List.getD, hb] at hget
    exact hget
  · have h1 : u < 2 ^ b := lt_of_lt_of_le hu (Nat.pow_le_pow_right (by decide) (by omega))
    have h2 : v < 2 ^ b := lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow h1, Nat.testBit_lt_two_pow h2]

/-- The `b`-th bit-indexed OR-disjunction `Ψ_b = orDisj { φ_u | u.testBit b = true }`. -/
def bitIndexedDisj (F : List CNF) (b : Nat) : CNF :=
  CNF.orDisj ((F.zipIdx.filter fun p => p.2.testBit b).map Prod.fst)

/-- The list of all `r` bit-indexed OR-disjunctions `[Ψ_0, ..., Ψ_{r-1}]`. -/
def bitIndexedDisjs (F : List CNF) (r : Nat) : List CNF :=
  (List.range r).map (bitIndexedDisj F)

/-- Exact length bound on every bit-indexed OR-disjunction when `|F| ≤ 2 ^ r` and every formula
in `F` has encoding length at most `maxLen`. -/
theorem bitIndexedDisj_encode_length_le (F : List CNF) (r b maxLen : Nat)
    (hF : F.length ≤ 2 ^ r) (hmax : ∀ φ ∈ F, (encodeCNF φ).length ≤ maxLen) :
    (encodeCNF (bitIndexedDisj F b)).length ≤
      80 * (2 ^ r * (maxLen + 1) * (r + 2) + 1) := by
  unfold bitIndexedDisj
  refine CNF.encode_orDisj_length_le_pow2 _ r maxLen ?_ ?_
  · rw [List.length_map]
    exact le_trans (List.length_filter_le _ _) (by simpa using hF)
  · intro φ hφ
    rw [List.mem_map] at hφ
    obtain ⟨⟨ψ, idx⟩, hmem, rfl⟩ := hφ
    have hzip := List.mem_zipIdx (List.mem_of_mem_filter hmem)
    have hlt : idx < F.length := by omega
    have hget : ψ = F[idx]'hlt := by simpa using hzip.2.2
    exact hmax ψ (hget ▸ List.getElem_mem hlt)

/-- **Pigeonhole Missing Index Lemma (`aa96_pigeonhole_missing_index`):**
Whenever `cands : List Word` has strictly fewer than `2 ^ r` vectors, there is a computable
index `u < 2 ^ r` (in fact the head of the filtered range) whose `r`-bit vector `bitVec r u`
does not appear in `cands`. -/
theorem aa96_pigeonhole_missing_index (r : Nat) (cands : List Word)
    (hlt : cands.length < 2 ^ r) :
    ((List.range (2 ^ r)).filter fun u => !decide (bitVec r u ∈ cands)) ≠ [] := by
  intro hemp
  have hsub : ((List.range (2 ^ r)).map (bitVec r)).toFinset ⊆ cands.toFinset := by
    intro v hv
    rw [List.mem_toFinset, List.mem_map] at hv
    obtain ⟨u, hu_range, rfl⟩ := hv
    rw [List.mem_toFinset]
    by_contra hnot
    have hmem : u ∈ (List.range (2 ^ r)).filter fun u => !decide (bitVec r u ∈ cands) := by
      rw [List.mem_filter]
      exact ⟨hu_range, by simp [hnot]⟩
    rw [hemp] at hmem
    cases hmem
  have hnodup : ((List.range (2 ^ r)).map (bitVec r)).Nodup := by
    rw [List.nodup_map_iff_inj_on List.nodup_range]
    intro u hu v hv heq
    exact bitVec_inj (List.mem_range.mp hu) (List.mem_range.mp hv) heq
  have hcard1 : ((List.range (2 ^ r)).map (bitVec r)).toFinset.card = 2 ^ r := by
    rw [List.toFinset_card_of_nodup hnodup, List.length_map, List.length_range]
  have hcard2 : cands.toFinset.card ≤ cands.length := List.toFinset_card_le cands
  have hle : ((List.range (2 ^ r)).map (bitVec r)).toFinset.card ≤ cands.toFinset.card :=
    Finset.card_le_card hsub
  omega

/-- **Agrawal–Arvind Unattained Index Safe-Deletion Lemma (`aa96_unattained_index_safe_to_drop`):**
If `F` has length `2 ^ r`, `u < 2 ^ r`, and `bitVec r u` differs from the true satisfiability
vector `(SAT Ψ_0, ..., SAT Ψ_{r-1})`, then deleting `F[u]` preserves satisfiability of the
frontier: `(∃ φ ∈ F, φ.sat) ↔ (∃ φ ∈ F.eraseIdx u, φ.sat)`. -/
theorem aa96_unattained_index_safe_to_drop (F : List CNF) (r u : Nat)
    (hF : F.length = 2 ^ r) (hu : u < 2 ^ r)
    (hne : bitVec r u ≠ (bitIndexedDisjs F r).map CNF.satBool) :
    (∃ φ ∈ F, φ.sat) ↔ (∃ φ ∈ F.eraseIdx u, φ.sat) := by
  constructor
  · intro hsat
    by_contra hnone
    -- If every `φ ∈ F.eraseIdx u` is unsatisfiable, then `F[u]` must be the UNIQUE
    -- satisfiable formula in `F`, forcing `(SAT Ψ_0, ..., SAT Ψ_{r-1}) = bitVec r u`.
    have hnot_other : ∀ (v : Nat) (hv : v < F.length), v ≠ u → ¬ (F[v]'hv).sat := by
      intro v hv hvne hvsat
      apply hnone
      refine ⟨F[v]'hv, ?_, hvsat⟩
      have hv_mem : F[v]'hv ∈ F.eraseIdx u := by
        by_cases hlt : v < u
        · have hv' : v < (F.eraseIdx u).length := by
            rw [List.length_eraseIdx_of_lt (by omega)]; omega
          have hget : (F.eraseIdx u)[v]'hv' = F[v]'hv := List.getElem_eraseIdx_of_lt hv' hlt
          rw [← hget]
          exact List.getElem_mem hv'
        · have hgt : u < v := by omega
          have hv' : v - 1 < (F.eraseIdx u).length := by
            rw [List.length_eraseIdx_of_lt (by omega)]; omega
          have hget : (F.eraseIdx u)[v - 1]'hv' = F[v]'hv := by
            rw [List.getElem_eraseIdx_of_ge hv' (by omega)]
            congr 1; omega
          rw [← hget]
          exact List.getElem_mem hv'
      exact hv_mem
    have hu_lt : u < F.length := by omega
    have hu_sat : (F[u]'hu_lt).sat := by
      obtain ⟨φ, hφ_mem, hφ_sat⟩ := hsat
      obtain ⟨v, hv_lt, rfl⟩ := List.getElem_of_mem hφ_mem
      by_cases hvu : v = u
      · subst hvu; exact hφ_sat
      · exact False.elim (hnot_other v hv_lt hvu hφ_sat)
    apply hne
    unfold bitVec bitIndexedDisjs
    rw [List.map_map]
    apply List.map_congr_left
    intro b _
    simp only [Function.comp_apply]
    apply Bool.eq_iff_iff.mpr
    rw [CNF.satBool_eq_true_iff, bitIndexedDisj, CNF.sat_orDisj_iff]
    constructor
    · intro hbit
      refine ⟨F[u]'hu_lt, ?_, hu_sat⟩
      rw [List.mem_map]
      refine ⟨(F[u]'hu_lt, u), List.mem_filter.mpr ⟨?_, hbit⟩, rfl⟩
      have hlt : u < F.zipIdx.length := by simp [hu_lt]
      have hget : F.zipIdx[u]'hlt = (F[u]'hu_lt, u) := by simp
      rw [← hget]
      exact List.getElem_mem hlt
    · rintro ⟨φ, hφ_mem, hφ_sat⟩
      rw [List.mem_map] at hφ_mem
      obtain ⟨⟨ψ, v⟩, hfilt, rfl⟩ := hφ_mem
      have ⟨hzip, hbit⟩ := List.mem_filter.mp hfilt
      have hmem := List.mem_zipIdx hzip
      have hv_lt : v < F.length := by omega
      have hget : ψ = F[v]'hv_lt := by simpa using hmem.2.2
      by_cases hvu : v = u
      · rwa [← hvu]
      · exact False.elim (hnot_other v hv_lt hvu (hget ▸ hφ_sat))
  · rintro ⟨φ, hφ_mem, hφ_sat⟩
    exact ⟨φ, List.mem_of_mem_eraseIdx hφ_mem, hφ_sat⟩

/-- Pure semantic single frontier-pruning step given a candidate-vector enumerator
`candsFn : List Word → List Word`. -/
def pruneStepList (candsFn : List Word → List Word) (r : Nat) (F : List CNF) : List CNF :=
  if F.length < 2 ^ r then F
  else
    let headF := F.take (2 ^ r)
    let tailF := F.drop (2 ^ r)
    let disjsEnc := (bitIndexedDisjs headF r).map encodeCNF
    let cands := candsFn disjsEnc
    let missing := (List.range (2 ^ r)).filter fun u => !decide (bitVec r u ∈ cands)
    let uStar := missing.headD 0
    headF.eraseIdx uStar ++ tailF

/-- **Bit-Indexed OR-Compression Pruning Step Theorem (`aa96_bit_indexed_prune_step`):**
Whenever `F.length ≥ 2 ^ r`, `candsFn` returns `< 2 ^ r` candidate vectors on `bitIndexedDisjs`,
and the true satisfiability vector lies in `candsFn`, `pruneStepList` shrinks `|F|` by exactly `1`,
keeps only formulas from `F`, and preserves satisfiability. -/
theorem aa96_bit_indexed_prune_step (candsFn : List Word → List Word) (r : Nat) (F : List CNF)
    (hge : 2 ^ r ≤ F.length)
    (hlt : (candsFn ((bitIndexedDisjs (F.take (2 ^ r)) r).map encodeCNF)).length < 2 ^ r)
    (hmem : (bitIndexedDisjs (F.take (2 ^ r)) r).map CNF.satBool ∈
      candsFn ((bitIndexedDisjs (F.take (2 ^ r)) r).map encodeCNF)) :
    let F' := pruneStepList candsFn r F
    F'.length = F.length - 1 ∧
    (∀ ψ ∈ F', ψ ∈ F) ∧
    ((∃ φ ∈ F, φ.sat) ↔ (∃ φ ∈ F', φ.sat)) := by
  set headF := F.take (2 ^ r)
  set tailF := F.drop (2 ^ r)
  set cands := candsFn ((bitIndexedDisjs headF r).map encodeCNF)
  set missing := (List.range (2 ^ r)).filter fun u => !decide (bitVec r u ∈ cands)
  have hhead_len : headF.length = 2 ^ r := by
    simp [headF, List.length_take, Nat.min_eq_left hge]
  have hne_miss : missing ≠ [] := aa96_pigeonhole_missing_index r cands hlt
  have hu_mem : missing.headD 0 ∈ missing := by
    cases h : missing with
    | nil => exact False.elim (hne_miss h)
    | cons u us => simp
  have ⟨hu_range, hu_not⟩ := List.mem_filter.mp hu_mem
  have hu_lt : missing.headD 0 < 2 ^ r := List.mem_range.mp hu_range
  have hu_notin : bitVec r (missing.headD 0) ∉ cands := by simpa using hu_not
  have hne_vec : bitVec r (missing.headD 0) ≠ (bitIndexedDisjs headF r).map CNF.satBool := by
    intro heq
    exact hu_notin (heq ▸ hmem)
  have hnot_lt : ¬(F.length < 2 ^ r) := by omega
  have hF'_eq : pruneStepList candsFn r F = headF.eraseIdx (missing.headD 0) ++ tailF := by
    simp [pruneStepList, hnot_lt, headF, tailF, cands, missing]
  dsimp only
  rw [hF'_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [List.length_append, List.length_eraseIdx_of_lt (by omega), hhead_len]
    simp only [tailF, List.length_drop]
    have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
    omega
  · intro ψ hψ
    rcases List.mem_append.mp hψ with h1 | h2
    · exact List.mem_of_mem_take (List.mem_of_mem_eraseIdx h1)
    · exact List.mem_of_mem_drop h2
  · have hsplit : F = headF ++ tailF := (List.take_append_drop (2 ^ r) F).symm
    have hdrop := aa96_unattained_index_safe_to_drop headF r (missing.headD 0) hhead_len hu_lt hne_vec
    conv_lhs => rw [hsplit]
    simp only [List.mem_append]
    constructor
    · rintro ⟨φ, hφ1 | hφ2, hsat⟩
      · obtain ⟨ψ, hψ, hψsat⟩ := hdrop.mp ⟨φ, hφ1, hsat⟩
        exact ⟨ψ, Or.inl hψ, hψsat⟩
      · exact ⟨φ, Or.inr hφ2, hsat⟩
    · rintro ⟨φ, hφ1 | hφ2, hsat⟩
      · obtain ⟨ψ, hψ, hψsat⟩ := hdrop.mpr ⟨φ, hφ1, hsat⟩
        exact ⟨ψ, Or.inl hψ, hψsat⟩
      · exact ⟨φ, Or.inr hφ2, hsat⟩

/-! ## Section 5: Pure-`ℕ` Quasi-Linear Exponent Arithmetic -/

/-- Elementary pure-`ℕ` inequality: `m * m ≤ 2 ^ m` for every `m ≥ 4`. -/
theorem sq_le_two_pow (m : Nat) (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have hih := ih hk
      have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ, mul_comm]
      have hstep : 2 * k + 1 ≤ k * k := by nlinarith
      nlinarith
    · have hk3 : k = 3 := by omega
      subst hk3; decide

/-- Elementary pure-`ℕ` polynomial-vs-exponential domination: for any constants `K, B, E`,
there exists an explicit threshold `L₀` such that `K * (L + B) ^ E < 2 ^ L` for all `L ≥ L₀`. -/
theorem poly_lt_two_pow (K B E : Nat) :
    ∃ L₀ : Nat, ∀ L ≥ L₀, K * (L + B) ^ E < 2 ^ L := by
  let s₀ : Nat := max 4 (K + 2 * E + B + 4)
  refine ⟨(E + 1) * s₀, fun L hL => ?_⟩
  let s : Nat := L / (E + 1)
  have hs_ge : s₀ ≤ s := by
    have hpos : 0 < E + 1 := Nat.succ_pos E
    exact (Nat.le_div_iff_mul_le hpos).mpr (by simpa [Nat.mul_comm] using hL)
  have hs_ge4 : 4 ≤ s := le_trans (le_max_left _ _) hs_ge
  have hs_big : K + 2 * E + B + 4 ≤ s := le_trans (le_max_right _ _) hs_ge
  have hL_ge : s * (E + 1) ≤ L := by
    have := Nat.div_mul_le_self L (E + 1)
    exact this
  have hL_lt : L < (s + 1) * (E + 1) := by
    have hmod := Nat.div_add_mod L (E + 1)
    have hrem : L % (E + 1) < E + 1 := Nat.mod_lt L (Nat.succ_pos E)
    have hs_def : s = L / (E + 1) := rfl
    nlinarith
  have hsq : s * s ≤ 2 ^ s := sq_le_two_pow s hs_ge4
  have hK_lt : K < 2 ^ s := by
    have := Nat.lt_two_pow_self (n := s)
    omega
  have hLB_le : L + B ≤ 2 ^ s := by
    have hlin : (s + 1) * (E + 1) + B ≤ (E + 2) * s := by nlinarith
    have hmul : (E + 2) * s ≤ s * s := Nat.mul_le_mul_right s (by omega)
    omega
  have hpow_le : (L + B) ^ E ≤ (2 ^ s) ^ E := Nat.pow_le_pow_left hLB_le E
  have hpow_pos : 0 < (2 ^ s) ^ E := by
    have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 (by decide)
    have h2 : 1 ≤ (2 ^ s) ^ E := Nat.one_le_pow E (2 ^ s) (by omega)
    omega
  calc
    K * (L + B) ^ E ≤ K * (2 ^ s) ^ E := Nat.mul_le_mul_left K hpow_le
    _ < 2 ^ s * (2 ^ s) ^ E := Nat.mul_lt_mul_of_pos_right hK_lt hpow_pos
    _ = (2 ^ s) ^ (E + 1) := by rw [pow_succ, mul_comm]
    _ = 2 ^ (s * (E + 1)) := by rw [← pow_mul]
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) hL_ge

/-- Helper: `a ^ d < b ^ d` implies `a < b`. -/
private theorem lt_of_pow_lt_pow_left_nat {a b d : Nat} (h : a ^ d < b ^ d) :
    a < b := by
  by_contra hge
  have hle : b ≤ a := Nat.le_of_not_lt hge
  have hpow : b ^ d ≤ a ^ d := Nat.pow_le_pow_left hle d
  omega

/-- **Agrawal–Arvind Quasi-Linear Threshold Theorem (`aa96_quasilinear_threshold_exists`):**
For every integer `d ≥ 2`, `C ≥ 1`, `C_or ≥ 1`, and any query bound `q : Nat → Nat` obeying
`∀ N, q N ^ d ≤ C * N ^ (d - 1)` (i.e., `q(N) = O(N^{1 - 1/d})`), setting
`r(m) := d * (Nat.log 2 m + 1) + 1` guarantees an explicit threshold `m₀ ≥ 2` such that for all
`m ≥ m₀`, the combined query budget plus one is strictly less than `2 ^ r(m)`:
`r(m) * q (C_or * (2 ^ r(m) * (m + 1) * (r(m) + 2) + 1)) + 1 < 2 ^ r(m)`. -/
theorem aa96_quasilinear_threshold_exists {d C C_or : Nat}
    (hd : 2 ≤ d) (_hC : 1 ≤ C) (_hCor : 1 ≤ C_or) {q : Nat → Nat}
    (hq : ∀ N : Nat, q N ^ d ≤ C * N ^ (d - 1)) :
    ∃ m₀ : Nat, 2 ≤ m₀ ∧ ∀ m ≥ m₀,
      let r := d * (Nat.log 2 m + 1) + 1
      r * q (C_or * (2 ^ r * (m + 1) * (r + 2) + 1)) + 1 < 2 ^ r := by
  -- Constant `K` absorbing `2^d * C * (4 * C_or)^{d - 1} * d^{2d - 1}`.
  let K : Nat := 2 ^ d * C * (4 * C_or) ^ (d - 1) * d ^ (2 * d - 1) + 1
  obtain ⟨L₀, hL₀⟩ := poly_lt_two_pow K 5 (2 * d - 1)
  refine ⟨max 2 (2 ^ L₀), le_max_left _ _, fun m hm => ?_⟩
  have hm2 : 2 ≤ m := le_trans (le_max_left _ _) hm
  have hmL : 2 ^ L₀ ≤ m := le_trans (le_max_right _ _) hm
  set L := Nat.log 2 m
  have hL_ge : L₀ ≤ L := by
    have h1 := Nat.log_mono_right (b := 2) hmL
    rw [Nat.log_pow (by decide)] at h1
    exact h1
  set r := d * (L + 1) + 1
  set N := C_or * (2 ^ r * (m + 1) * (r + 2) + 1)
  have hr_pos : 1 ≤ r := by omega
  -- Compare `(r * q N + 1) ^ d < (2 ^ r) ^ d` and take `d`-th roots.
  apply lt_of_pow_lt_pow_left_nat (d := d)
  by_cases hq0 : q N = 0
  · rw [hq0, Nat.mul_zero, Nat.zero_add, one_pow]
    have h2r : 2 ≤ 2 ^ r := by
      have : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr_pos
      simpa using this
    have h2d : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
    have h1lt : 1 < 2 ^ d := by simp at h2d; omega
    exact lt_of_lt_of_le h1lt (Nat.pow_le_pow_left h2r d)
  · have hq_pos : 1 ≤ q N := by omega
    have hstep1 : (r * q N + 1) ^ d ≤ (2 * r * q N) ^ d := by
      apply Nat.pow_le_pow_left
      have h1 : 1 ≤ r * q N := Nat.mul_pos hr_pos hq_pos
      nlinarith
    have hN_le : N ≤ 4 * C_or * 2 ^ r * m * (r + 2) := by
      have h1 : m + 1 ≤ 2 * m := by omega
      have h2 : 1 ≤ 2 ^ r * (m + 1) * (r + 2) :=
        Nat.mul_pos (Nat.mul_pos (Nat.one_le_pow r 2 (by decide)) (Nat.succ_pos m)) (Nat.succ_pos _)
      have h3 : 2 ^ r * (m + 1) * (r + 2) + 1 ≤ 2 * (2 ^ r * (m + 1) * (r + 2)) := by omega
      have h4 : 2 * (2 ^ r * (m + 1) * (r + 2)) ≤ 4 * 2 ^ r * m * (r + 2) := by
        have hmul1 : 2 ^ r * (m + 1) ≤ 2 ^ r * (2 * m) := Nat.mul_le_mul_left _ h1
        have hmul2 : 2 ^ r * (m + 1) * (r + 2) ≤ 2 ^ r * (2 * m) * (r + 2) :=
          Nat.mul_le_mul_right _ hmul1
        nlinarith
      have h5 : C_or * (2 ^ r * (m + 1) * (r + 2) + 1) ≤
          C_or * (4 * 2 ^ r * m * (r + 2)) := Nat.mul_le_mul_left C_or (le_trans h3 h4)
      calc
        N = C_or * (2 ^ r * (m + 1) * (r + 2) + 1) := rfl
        _ ≤ C_or * (4 * 2 ^ r * m * (r + 2)) := h5
        _ = 4 * C_or * 2 ^ r * m * (r + 2) := by ring
    have hLHS_le :
        (2 * r * q N) ^ d ≤
          2 ^ d * C * (4 * C_or) ^ (d - 1) * r ^ d * (r + 2) ^ (d - 1) *
            m ^ (d - 1) * (2 ^ r) ^ (d - 1) := by
      have hqN := hq N
      have hNpow : N ^ (d - 1) ≤ (4 * C_or * 2 ^ r * m * (r + 2)) ^ (d - 1) :=
        Nat.pow_le_pow_left hN_le (d - 1)
      calc
        (2 * r * q N) ^ d = 2 ^ d * r ^ d * q N ^ d := by rw [mul_pow, mul_pow]
        _ ≤ 2 ^ d * r ^ d * (C * N ^ (d - 1)) := Nat.mul_le_mul_left _ hqN
        _ ≤ 2 ^ d * r ^ d * (C * (4 * C_or * 2 ^ r * m * (r + 2)) ^ (d - 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left C hNpow)
        _ = 2 ^ d * C * (4 * C_or) ^ (d - 1) * r ^ d * (r + 2) ^ (d - 1) *
              m ^ (d - 1) * (2 ^ r) ^ (d - 1) := by
          repeat rw [mul_pow]
          ring
    -- Bound `r ^ d * (r + 2) ^ (d - 1) ≤ d ^ (2 * d - 1) * (L + 5) ^ (2 * d - 1)`.
    have hr2_le : r + 2 ≤ d * (L + 5) := by
      have : r + 2 = d * (L + 1) + 3 := by omega
      nlinarith
    have hr_le : r ≤ d * (L + 5) := by omega
    have hr_prod : r ^ d * (r + 2) ^ (d - 1) ≤ d ^ (2 * d - 1) * (L + 5) ^ (2 * d - 1) := by
      have h1 : r ^ d ≤ (d * (L + 5)) ^ d := Nat.pow_le_pow_left hr_le d
      have h2 : (r + 2) ^ (d - 1) ≤ (d * (L + 5)) ^ (d - 1) :=
        Nat.pow_le_pow_left hr2_le (d - 1)
      have hexp : d + (d - 1) = 2 * d - 1 := by omega
      calc
        r ^ d * (r + 2) ^ (d - 1) ≤ (d * (L + 5)) ^ d * (d * (L + 5)) ^ (d - 1) :=
          Nat.mul_le_mul h1 h2
        _ = (d * (L + 5)) ^ (d + (d - 1)) := (pow_add _ _ _).symm
        _ = (d * (L + 5)) ^ (2 * d - 1) := by rw [hexp]
        _ = d ^ (2 * d - 1) * (L + 5) ^ (2 * d - 1) := mul_pow _ _ _
    -- Compare against `2 ^ r = 2 * (2 ^ (L + 1)) ^ d > 2 * m ^ d = 2 * m * m ^ (d - 1)`.
    have hm_lt_pow : m < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) m
    have h2L_le_m : 2 ^ L ≤ m := Nat.pow_log_le_self 2 (by omega)
    have hpoly_lt : K * (L + 5) ^ (2 * d - 1) < 2 ^ L := hL₀ L hL_ge
    have hcore_lt :
        2 ^ d * C * (4 * C_or) ^ (d - 1) * r ^ d * (r + 2) ^ (d - 1) < m := by
      have hmul := Nat.mul_le_mul_left (2 ^ d * C * (4 * C_or) ^ (d - 1)) hr_prod
      have hK_ge : 2 ^ d * C * (4 * C_or) ^ (d - 1) * d ^ (2 * d - 1) ≤ K := by
        dsimp only [K]; omega
      have hle2 :
          2 ^ d * C * (4 * C_or) ^ (d - 1) * (d ^ (2 * d - 1) * (L + 5) ^ (2 * d - 1)) ≤
            K * (L + 5) ^ (2 * d - 1) := by
        rw [← mul_assoc]
        exact Nat.mul_le_mul_right _ hK_ge
      have hle1 :
          2 ^ d * C * (4 * C_or) ^ (d - 1) * r ^ d * (r + 2) ^ (d - 1) ≤
            K * (L + 5) ^ (2 * d - 1) := by
        calc
          2 ^ d * C * (4 * C_or) ^ (d - 1) * r ^ d * (r + 2) ^ (d - 1)
              = 2 ^ d * C * (4 * C_or) ^ (d - 1) * (r ^ d * (r + 2) ^ (d - 1)) := by ring
          _ ≤ 2 ^ d * C * (4 * C_or) ^ (d - 1) * (d ^ (2 * d - 1) * (L + 5) ^ (2 * d - 1)) := hmul
          _ ≤ K * (L + 5) ^ (2 * d - 1) := hle2
      exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hpoly_lt h2L_le_m)
    have hmd_le_2r : m ^ d ≤ 2 ^ r := by
      calc
        m ^ d ≤ (2 ^ (L + 1)) ^ d := Nat.pow_le_pow_left (le_of_lt hm_lt_pow) d
        _ = 2 ^ ((L + 1) * d) := (pow_mul 2 (L + 1) d).symm
        _ = 2 ^ (d * (L + 1)) := by rw [mul_comm]
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    have hm_pos : 0 < m ^ (d - 1) * (2 ^ r) ^ (d - 1) := by
      have h1 : 1 ≤ m ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
      have h2 : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by decide)
      have h3 : 1 ≤ (2 ^ r) ^ (d - 1) := Nat.one_le_pow _ _ (by omega)
      exact Nat.mul_pos (by omega) (by omega)
    have hpow_d : m * m ^ (d - 1) = m ^ d := by
      have : 1 + (d - 1) = d := by omega
      calc
        m * m ^ (d - 1) = m ^ 1 * m ^ (d - 1) := by simp
        _ = m ^ (1 + (d - 1)) := (pow_add m 1 (d - 1)).symm
        _ = m ^ d := by rw [this]
    have h2r_d : 2 ^ r * (2 ^ r) ^ (d - 1) = (2 ^ r) ^ d := by
      have : 1 + (d - 1) = d := by omega
      calc
        2 ^ r * (2 ^ r) ^ (d - 1) = (2 ^ r) ^ 1 * (2 ^ r) ^ (d - 1) := by simp
        _ = (2 ^ r) ^ (1 + (d - 1)) := (pow_add (2 ^ r) 1 (d - 1)).symm
        _ = (2 ^ r) ^ d := by rw [this]
    calc
      (r * q N + 1) ^ d ≤ (2 * r * q N) ^ d := hstep1
      _ ≤ 2 ^ d * C * (4 * C_or) ^ (d - 1) * r ^ d * (r + 2) ^ (d - 1) *
            (m ^ (d - 1) * (2 ^ r) ^ (d - 1)) := by
          simpa only [mul_assoc] using hLHS_le
      _ < m * (m ^ (d - 1) * (2 ^ r) ^ (d - 1)) := Nat.mul_lt_mul_of_pos_right hcore_lt hm_pos
      _ = m ^ d * (2 ^ r) ^ (d - 1) := by rw [← mul_assoc, hpow_d]
      _ ≤ 2 ^ r * (2 ^ r) ^ (d - 1) := Nat.mul_le_mul_right _ hmd_le_2r
      _ = (2 ^ r) ^ d := h2r_d

/-! ## Section 6: Concrete Polynomial-Time Self-Reduction Frontier-Pruning `WordProg` -/

/-- Concrete `WordProg` computing `encodeWordList ((bitIndexedDisjs F r).map encodeCNF)` from
`pairWord (unary r) (encodeWordList (F.map encodeCNF))`. -/
def bitIndexedDisjsProg : WordProg :=
  -- Input: `pairWord (unary r) encF`.
  -- For `pairWord encF (unary b)`:
  let oneDisj : WordProg :=
    -- Filter `enumList encF` keeping `(unary u, encPhi)` with `u.testBit b = true`:
    let keepBit : WordProg := WordProg.testBitU (WordProg.comp .fst .snd) .fst
    let filtered : WordProg :=
      WordProg.comp (WordProg.filterList keepBit)
        (WordProg.pair .snd (WordProg.enumList .fst))
    let formulas : WordProg :=
      WordProg.comp (WordProg.mapList (WordProg.comp .snd .snd))
        (WordProg.pair (.const []) filtered)
    WordProg.comp cnfOrDisjProg formulas
  WordProg.comp (WordProg.mapList oneDisj)
    (WordProg.pair .snd (WordProg.rangeList .fst))

/-- `bitIndexedDisjsProg` computes `encodeWordList ((bitIndexedDisjs F r).map encodeCNF)`
identically for every frontier `F` and bit-width `r`. -/
theorem bitIndexedDisjsProg_eval (F : List CNF) (r : Nat) :
    bitIndexedDisjsProg.eval (pairWord (unary r) (encodeWordList (F.map encodeCNF))) =
      encodeWordList ((bitIndexedDisjs F r).map encodeCNF) := by
  unfold bitIndexedDisjsProg bitIndexedDisjs
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList,
    unary_length, List.map_map]
  congr 1
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_apply, unary_length, bitIndexedDisj]
  have hinner :
      (((F.map encodeCNF).zipIdx.map fun x => pairWord (unary x.2) x.1).filter fun x =>
          wordToBool [Nat.testBit (fstWord x).length b]).map sndWord =
      ((F.zipIdx.filter fun p => p.2.testBit b).map Prod.fst).map encodeCNF := by
    rw [List.zipIdx_map, List.map_map, List.filter_map, List.map_map, List.map_map]
    have hfilt :
        F.zipIdx.filter
          ((fun x => wordToBool [Nat.testBit (fstWord x).length b]) ∘
            (fun x => pairWord (unary x.2) x.1) ∘ Prod.map encodeCNF id) =
        F.zipIdx.filter fun p => p.2.testBit b := by
      apply List.filter_congr
      intro p _
      simp [Function.comp_apply]
    rw [hfilt]
    apply List.map_congr_left
    intro p _
    simp [Function.comp_apply]
  rw [hinner, cnfOrDisjProg_eval]

/-- Concrete `WordProg` computing `bitVec r u` from `pairWord (unary r) (unary u)`. -/
def bitVecProg : WordProg :=
  WordProg.comp (WordProg.mapBits (WordProg.testBitU .fst .snd))
    (WordProg.pair .snd (WordProg.rangeList .fst))

/-- `bitVecProg` evaluates to `bitVec r u`. -/
@[simp] theorem bitVecProg_eval (r u : Nat) :
    bitVecProg.eval (pairWord (unary r) (unary u)) = bitVec r u := by
  unfold bitVecProg bitVec
  simp [WordProg.eval, List.map_map, Function.comp_def]

/-- Concrete `WordProg` performing one frontier-pruning step `pruneStepList` using candidate
enumerator `enumP : WordProg`. Input: `pairWord (pairWord (unary r) (unary M)) encF`. -/
def pruneStepProg (enumP : WordProg) : WordProg :=
  let rU : WordProg := WordProg.comp .fst .fst
  let mU : WordProg := WordProg.comp .snd .fst
  let encF : WordProg := .snd
  let headF : WordProg := WordProg.takeList mU encF
  let tailF : WordProg := WordProg.dropList mU encF
  let disjs : WordProg := WordProg.comp bitIndexedDisjsProg (WordProg.pair rU headF)
  let cands : WordProg := WordProg.comp enumP disjs
  -- Predicate on `pairWord (pairWord rU cands) (unary u)`: `bitVec r u ∉ cands`.
  let isMissing : WordProg :=
    WordProg.notB
      (WordProg.comp (WordProg.anyList (WordProg.eqW .fst .snd))
        (WordProg.pair
          (WordProg.comp bitVecProg (WordProg.pair (WordProg.comp .fst .fst) .snd))
          (WordProg.comp .snd .fst)))
  let missingList : WordProg :=
    WordProg.comp (WordProg.filterList isMissing)
      (WordProg.pair (WordProg.pair rU cands) (WordProg.rangeList mU))
  let uStar : WordProg := WordProg.headList missingList
  WordProg.ite (WordProg.lenLt (WordProg.lenList encF) mU)
    encF
    (WordProg.appendList (WordProg.eraseIdxList uStar headF) tailF)

/-- Helper: `List.map` commutes with `List.eraseIdx`. -/
private theorem list_map_eraseIdx {α β : Type} (f : α → β) :
    ∀ (xs : List α) (i : Nat), (xs.eraseIdx i).map f = (xs.map f).eraseIdx i
  | [], _ => rfl
  | _ :: xs, 0 => rfl
  | x :: xs, i + 1 => by
    simp only [List.eraseIdx_cons_succ, List.map_cons]
    exact congrArg (f x :: ·) (list_map_eraseIdx f xs i)

/-- `pruneStepProg enumP` agrees identically with `pruneStepList` whenever `M = 2 ^ r`. -/
theorem pruneStepProg_eval (enumP : WordProg) (r : Nat) (F : List CNF) :
    (pruneStepProg enumP).eval
      (pairWord (pairWord (unary r) (unary (2 ^ r))) (encodeWordList (F.map encodeCNF))) =
    encodeWordList
      ((pruneStepList (fun xs => decodeWordList (enumP.eval (encodeWordList xs))) r F).map
        encodeCNF) := by
  unfold pruneStepProg pruneStepList
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, decodeWordList_encodeWordList,
    unary_length, List.length_map, wordToBool_singleton]
  by_cases hlt : F.length < 2 ^ r
  · simp [hlt]
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have htake : (F.map encodeCNF).take (2 ^ r) = (F.take (2 ^ r)).map encodeCNF :=
      List.map_take.symm
    have hdrop : (F.map encodeCNF).drop (2 ^ r) = (F.drop (2 ^ r)).map encodeCNF :=
      List.map_drop.symm
    rw [htake, hdrop, bitIndexedDisjsProg_eval]
    set cands :=
      decodeWordList (enumP.eval (encodeWordList ((bitIndexedDisjs (F.take (2 ^ r)) r).map encodeCNF)))
    have hmiss :
        (((List.range (2 ^ r)).map unary).filter fun u =>
          wordToBool
            (WordProg.notB
              (WordProg.comp (WordProg.anyList (WordProg.eqW .fst .snd))
                (WordProg.pair
                  (WordProg.comp bitVecProg (WordProg.pair (WordProg.comp .fst .fst) .snd))
                  (WordProg.comp .snd .fst))) |>.eval
              (pairWord
                (pairWord (unary r)
                  (enumP.eval (encodeWordList ((bitIndexedDisjs (F.take (2 ^ r)) r).map encodeCNF))))
                u))) =
        ((List.range (2 ^ r)).filter fun u => !decide (bitVec r u ∈ cands)).map unary := by
      rw [List.filter_map]
      apply congrArg (List.map unary)
      apply List.filter_congr
      intro u _
      simp only [Function.comp_apply, WordProg.notB, WordProg.eval, fstWord_pairWord,
        sndWord_pairWord, bitVecProg_eval, wordToBool_singleton]
      apply Bool.eq_iff_iff.mpr
      have hany :
          (cands.any fun v => decide (bitVec r u = v)) = decide (bitVec r u ∈ cands) := by
        apply Bool.eq_iff_iff.mpr
        rw [List.any_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨v, hv, heq⟩; have : bitVec r u = v := by simpa using heq
          rwa [this]
        · intro hmem; exact ⟨bitVec r u, hmem, by simp⟩
      change wordToBool (if (cands.any fun v => decide (bitVec r u = v)) = true then [false] else [true]) = true ↔ _
      rw [hany]
      cases decide (bitVec r u ∈ cands) <;> simp
    rw [hmiss]
    have hhead :
        ((((List.range (2 ^ r)).filter fun u => !decide (bitVec r u ∈ cands)).map unary).headD []).length =
        ((List.range (2 ^ r)).filter fun u => !decide (bitVec r u ∈ cands)).headD 0 := by
      cases ((List.range (2 ^ r)).filter fun u => !decide (bitVec r u ∈ cands)) <;> simp
    rw [hhead, List.map_append, list_map_eraseIdx]

/-- Applies a step function `f` `n` times starting from `x`. -/
def iterN {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | n + 1, x => iterN f n (f x)

/-- Pure semantic expansion + `2 ^ r`-step pruning for one variable `v`. -/
def expandAndPrune (candsFn : List Word → List Word) (r : Nat) (v : Nat) (F : List CNF) :
    List CNF :=
  let expanded := F.flatMap fun ψ => [ψ.substVar v false, ψ.substVar v true]
  iterN (pruneStepList candsFn r) (2 ^ r) expanded

/-- Pure semantic self-reduction frontier loop iterating over a list of variables `vs`. -/
def frontierLoop (candsFn : List Word → List Word) (r : Nat) : List Nat → List CNF → List CNF
  | [], F => F
  | v :: vs, F => frontierLoop candsFn r vs (expandAndPrune candsFn r v F)

/-- Helper `WordProg` extracting the list of variable bitstrings appearing in an encoded CNF. -/
private def aa96VarsProg : WordProg :=
  WordProg.comp
    (WordProg.flatMapList
      (WordProg.comp (WordProg.mapList (WordProg.comp .fst .snd)) (WordProg.pair (.const []) .snd)))
    (WordProg.pair (.const []) .id)

/-- Helper `WordProg` computing the unary frontier clamp length `(2 * M + 2) * (2 * |w| + 4) + 2`. -/
private def aa96ClampProg (d c₀ : Nat) : WordProg :=
  let mU : WordProg := WordProg.pow2Log d c₀ .id
  WordProg.app
    (WordProg.mulLen
      (WordProg.app (WordProg.app mU mU) (.const (unary 2)))
      (WordProg.app (WordProg.app .id .id) (.const (unary 4))))
    (.const (unary 2))

/-- Helper `WordProg` executing one outer self-reduction level (expand on variable `k` + `M` prune
steps). -/
private def aa96OuterStepProg (enumP : WordProg) (d c₀ : Nat) : WordProg :=
  let rU : WordProg :=
    WordProg.app (WordProg.mulLen (.const (unary d)) (WordProg.log2Len .id)) (.const (unary c₀))
  let mU : WordProg := WordProg.pow2Log d c₀ .id
  let orig : WordProg := .fst
  let kU : WordProg := WordProg.comp .fst .snd
  let accF : WordProg := WordProg.comp .snd .snd
  let vBits : WordProg := WordProg.nthList kU (WordProg.comp aa96VarsProg orig)
  let expandOne : WordProg :=
    WordProg.consList
      (WordProg.comp cnfSubstVarProg
        (WordProg.pair (WordProg.pair .fst (.const [false])) .snd))
      (WordProg.consList
        (WordProg.comp cnfSubstVarProg
          (WordProg.pair (WordProg.pair .fst (.const [true])) .snd))
        (.const (encodeWordList [])))
  let expandedF : WordProg :=
    WordProg.comp (WordProg.flatMapList expandOne) (WordProg.pair vBits accF)
  let rU_in : WordProg := WordProg.comp rU orig
  let mU_in : WordProg := WordProg.comp mU orig
  let clamp_in : WordProg := WordProg.comp (aa96ClampProg d c₀) orig
  let innerStep : WordProg :=
    WordProg.comp (pruneStepProg enumP)
      (WordProg.pair
        (WordProg.pair (WordProg.comp rU_in .fst) (WordProg.comp mU_in .fst))
        (WordProg.comp .snd .snd))
  WordProg.iter mU_in clamp_in expandedF innerStep

/-- Concrete `WordProg` executing the full Agrawal–Arvind self-reduction frontier pruning
algorithm on canonical `encodeCNF φ` using candidate enumerator `enumP` and exponent parameters
`(d, c₀)` (`r(m) = d * (Nat.log 2 m + 1) + c₀`). -/
def aa96FrontierSatProg (enumP : WordProg) (d c₀ : Nat) : WordProg :=
  let initF : WordProg := WordProg.consList .id (.const (encodeWordList []))
  let finalF : WordProg :=
    WordProg.iter (WordProg.lenList aa96VarsProg) (aa96ClampProg d c₀) initF
      (aa96OuterStepProg enumP d c₀)
  WordProg.comp (WordProg.anyList (WordProg.eqW .fst .snd))
    (WordProg.pair (.const (encodeCNF [])) finalF)

/-- Helper: `iterN` of `pruneStepList` preserves the frontier invariant and shrinks any
frontier of size `< 2 * 2 ^ r` down to size `< 2 ^ r` in `2 ^ r` steps. -/
private theorem iter_pruneStepList_spec (candsFn : List Word → List Word) (r m : Nat)
    (hvalid : ∀ H : List CNF, H.length = 2 ^ r → (∀ ψ ∈ H, (encodeCNF ψ).length ≤ m) →
      (candsFn ((bitIndexedDisjs H r).map encodeCNF)).length < 2 ^ r ∧
      (bitIndexedDisjs H r).map CNF.satBool ∈ candsFn ((bitIndexedDisjs H r).map encodeCNF)) :
    ∀ (steps : Nat) (F : List CNF),
      (∀ ψ ∈ F, (encodeCNF ψ).length ≤ m) →
      let F' := iterN (pruneStepList candsFn r) steps F
      F'.length ≤ max (2 ^ r - 1) (F.length - steps) ∧
      (∀ ψ ∈ F', ψ ∈ F) ∧
      ((∃ φ ∈ F, φ.sat) ↔ (∃ φ ∈ F', φ.sat)) := by
  intro steps
  induction steps with
  | zero =>
    intro F _
    exact ⟨by simp [iterN], fun _ h => h, Iff.rfl⟩
  | succ s ih =>
    intro F hFlen
    dsimp only [iterN]
    by_cases hlt : F.length < 2 ^ r
    · have heq : pruneStepList candsFn r F = F := by simp [pruneStepList, hlt]
      rw [heq]
      obtain ⟨hlen1, hsub1, hsat1⟩ := ih F hFlen
      exact ⟨by omega, hsub1, hsat1⟩
    · have hge : 2 ^ r ≤ F.length := by omega
      have hhead_len : (F.take (2 ^ r)).length = 2 ^ r := by
        rw [List.length_take]; omega
      have hhead_max : ∀ ψ ∈ F.take (2 ^ r), (encodeCNF ψ).length ≤ m :=
        fun ψ hψ => hFlen ψ (List.mem_of_mem_take hψ)
      obtain ⟨hcands_lt, hcands_mem⟩ := hvalid (F.take (2 ^ r)) hhead_len hhead_max
      obtain ⟨hstep_len, hstep_sub, hstep_sat⟩ :=
        aa96_bit_indexed_prune_step candsFn r F hge hcands_lt hcands_mem
      have hF1len : ∀ ψ ∈ pruneStepList candsFn r F, (encodeCNF ψ).length ≤ m :=
        fun ψ hψ => hFlen ψ (hstep_sub ψ hψ)
      obtain ⟨hlen1, hsub1, hsat1⟩ := ih (pruneStepList candsFn r F) hF1len
      refine ⟨?_, fun ψ hψ => hstep_sub ψ (hsub1 ψ hψ), hstep_sat.trans hsat1⟩
      have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
      omega

/-- Helper: `expandAndPrune` preserves frontier size `< 2 ^ r`, encoding length `≤ m`,
satisfiability, and removes variable `v` from all formulas in the frontier. -/
theorem expandAndPrune_spec (candsFn : List Word → List Word) (r m v : Nat) (F : List CNF)
    (hvalid : ∀ H : List CNF, H.length = 2 ^ r → (∀ ψ ∈ H, (encodeCNF ψ).length ≤ m) →
      (candsFn ((bitIndexedDisjs H r).map encodeCNF)).length < 2 ^ r ∧
      (bitIndexedDisjs H r).map CNF.satBool ∈ candsFn ((bitIndexedDisjs H r).map encodeCNF))
    (hF_card : F.length < 2 ^ r) (hF_len : ∀ ψ ∈ F, (encodeCNF ψ).length ≤ m) :
    let F' := expandAndPrune candsFn r v F
    F'.length < 2 ^ r ∧
    (∀ ψ ∈ F', (encodeCNF ψ).length ≤ m) ∧
    (∀ ψ ∈ F', ∀ u ∈ ψ.vars, (∃ χ ∈ F, u ∈ χ.vars) ∧ u ≠ v) ∧
    ((∃ φ ∈ F, φ.sat) ↔ (∃ φ ∈ F', φ.sat)) := by
  set expF := F.flatMap fun ψ => [ψ.substVar v false, ψ.substVar v true]
  have hexp_len : expF.length = 2 * F.length := by
    have haux : ∀ L : List CNF,
        (L.flatMap fun ψ => [ψ.substVar v false, ψ.substVar v true]).length = 2 * L.length := by
      intro L
      induction L with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
        omega
    exact haux F
  have hexp_max : ∀ ψ ∈ expF, (encodeCNF ψ).length ≤ m := by
    intro ψ hψ
    rw [List.mem_flatMap] at hψ
    obtain ⟨χ, hχ, hmem⟩ := hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact le_trans (CNF.encode_substVar_length_le χ v false) (hF_len χ hχ)
    · exact le_trans (CNF.encode_substVar_length_le χ v true) (hF_len χ hχ)
  have hexp_vars : ∀ ψ ∈ expF, ∀ u ∈ ψ.vars, (∃ χ ∈ F, u ∈ χ.vars) ∧ u ≠ v := by
    intro ψ hψ u hu
    rw [List.mem_flatMap] at hψ
    obtain ⟨χ, hχ, hmem⟩ := hψ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · obtain ⟨h1, h2⟩ := CNF.mem_vars_substVar hu
      exact ⟨⟨χ, hχ, h1⟩, h2⟩
    · obtain ⟨h1, h2⟩ := CNF.mem_vars_substVar hu
      exact ⟨⟨χ, hχ, h1⟩, h2⟩
  have hexp_sat : (∃ φ ∈ F, φ.sat) ↔ (∃ φ ∈ expF, φ.sat) := by
    constructor
    · rintro ⟨φ, hφ, hsat⟩
      rcases (CNF.sat_iff_substVar_or φ v).mp hsat with h0 | h1
      · exact ⟨φ.substVar v false, List.mem_flatMap.mpr ⟨φ, hφ, by simp⟩, h0⟩
      · exact ⟨φ.substVar v true, List.mem_flatMap.mpr ⟨φ, hφ, by simp⟩, h1⟩
    · rintro ⟨ψ, hψ, hsat⟩
      rw [List.mem_flatMap] at hψ
      obtain ⟨φ, hφ, hmem⟩ := hψ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨φ, hφ, (CNF.sat_iff_substVar_or φ v).mpr (Or.inl hsat)⟩
      · exact ⟨φ, hφ, (CNF.sat_iff_substVar_or φ v).mpr (Or.inr hsat)⟩
  obtain ⟨hcard', hsub', hsat'⟩ := iter_pruneStepList_spec candsFn r m hvalid (2 ^ r) expF hexp_max
  have hpow_pos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by decide)
  change (iterN (pruneStepList candsFn r) (2 ^ r) expF).length < 2 ^ r ∧
    (∀ ψ ∈ iterN (pruneStepList candsFn r) (2 ^ r) expF, (encodeCNF ψ).length ≤ m) ∧
    (∀ ψ ∈ iterN (pruneStepList candsFn r) (2 ^ r) expF,
      ∀ u ∈ ψ.vars, (∃ χ ∈ F, u ∈ χ.vars) ∧ u ≠ v) ∧
    ((∃ φ ∈ F, φ.sat) ↔ (∃ φ ∈ iterN (pruneStepList candsFn r) (2 ^ r) expF, φ.sat))
  refine ⟨by omega, fun ψ hψ => hexp_max ψ (hsub' ψ hψ),
    fun ψ hψ => hexp_vars ψ (hsub' ψ hψ), hexp_sat.trans hsat'⟩

/-- Helper: `iterEval` of `pruneStepProg enumP` agrees identically with `iterN` of
`pruneStepList` when every intermediate frontier fits inside `clampLen`. -/
private theorem iterEval_pruneStep_eq (enumP : WordProg) (orig : Word) (r m clampLen : Nat)
    (hclamp : ∀ F : List CNF, F.length ≤ 2 * 2 ^ r → (∀ ψ ∈ F, (encodeCNF ψ).length ≤ m) →
      (encodeWordList (F.map encodeCNF)).length ≤ clampLen)
    (candsFn : List Word → List Word)
    (hcands : candsFn = fun xs => decodeWordList (enumP.eval (encodeWordList xs)))
    (stepFn : Word → Word)
    (hstep : ∀ (j : Nat) (acc : Word),
      stepFn (pairWord orig (pairWord (unary j) acc)) =
        (pruneStepProg enumP).eval (pairWord (pairWord (unary r) (unary (2 ^ r))) acc)) :
    ∀ (steps : Nat) (F : List CNF),
      F.length ≤ 2 * 2 ^ r → (∀ ψ ∈ F, (encodeCNF ψ).length ≤ m) →
      iterEval stepFn orig clampLen steps (encodeWordList (F.map encodeCNF)) =
        encodeWordList ((iterN (pruneStepList candsFn r) steps F).map encodeCNF) := by
  intro steps
  induction steps with
  | zero =>
    intro F hFcard hFmax
    simp only [iterEval, iterN]
    exact List.take_of_length_le (hclamp F hFcard hFmax)
  | succ s ih =>
    intro F hFcard hFmax
    simp only [iterEval, iterN, hstep, pruneStepProg_eval, ← hcands]
    set F1 := pruneStepList candsFn r F
    have hF1_card : F1.length ≤ F.length := by
      unfold F1 pruneStepList
      split
      · exact le_refl _
      · rw [List.length_append]
        have h1 := List.length_eraseIdx_le (F.take (2 ^ r))
          (((List.range (2 ^ r)).filter fun u =>
            !decide (bitVec r u ∈ candsFn ((bitIndexedDisjs (F.take (2 ^ r)) r).map encodeCNF))).headD 0)
        have h2 : (F.take (2 ^ r)).length + (F.drop (2 ^ r)).length = F.length := by
          rw [← List.length_append, List.take_append_drop]
        omega
    have hF1_max : ∀ ψ ∈ F1, (encodeCNF ψ).length ≤ m := by
      intro ψ hψ
      unfold F1 pruneStepList at hψ
      split at hψ
      · exact hFmax ψ hψ
      · rcases List.mem_append.mp hψ with h1 | h2
        · exact hFmax ψ (List.mem_of_mem_take (List.mem_of_mem_eraseIdx h1))
        · exact hFmax ψ (List.mem_of_mem_drop h2)
    rw [List.take_of_length_le (hclamp F1 (le_trans hF1_card hFcard) hF1_max)]
    exact ih F1 (le_trans hF1_card hFcard) hF1_max

/-- **Self-Reduction Frontier-Pruning Soundness Theorem (`aa96_frontier_sat_prog_sound`):**
Fix `(d, c₀)` and any candidate enumerator `enumP : WordProg`. Suppose that on canonical
`CNF` inputs of length `m`, with `r = d * (Nat.log 2 m + 1) + c₀`, `enumP` outputs strictly
fewer than `2 ^ r` candidate vectors on every `2 ^ r`-formula frontier of encoding length `≤ m`
and always includes the true satisfiability vector of the bit-indexed OR-disjunctions.
Then `(aa96FrontierSatProg enumP d c₀).accepts (encodeCNF φ) = φ.satBool` for EVERY `φ` with
`(encodeCNF φ).length = m`. -/
theorem aa96_frontier_sat_prog_sound (enumP : WordProg) (d c₀ m : Nat)
    (hvalid : ∀ H : List CNF, H.length = 2 ^ (d * (Nat.log 2 m + 1) + c₀) →
      (∀ ψ ∈ H, (encodeCNF ψ).length ≤ m) →
      let disjs := bitIndexedDisjs H (d * (Nat.log 2 m + 1) + c₀)
      let cands := decodeWordList (enumP.eval (encodeWordList (disjs.map encodeCNF)))
      cands.length < 2 ^ (d * (Nat.log 2 m + 1) + c₀) ∧
      disjs.map CNF.satBool ∈ cands)
    (φ : CNF) (hlen : (encodeCNF φ).length = m) :
    (aa96FrontierSatProg enumP d c₀).accepts (encodeCNF φ) = φ.satBool := by
  set r := d * (Nat.log 2 m + 1) + c₀
  set M := 2 ^ r
  set candsFn : List Word → List Word := fun xs => decodeWordList (enumP.eval (encodeWordList xs))
  set clampLen := (2 * M + 2) * (2 * m + 4) + 2
  have hclamp : ∀ F : List CNF, F.length ≤ 2 * M → (∀ ψ ∈ F, (encodeCNF ψ).length ≤ m) →
      (encodeWordList (F.map encodeCNF)).length ≤ clampLen := by
    intro F hFcard hFmax
    have h1 := encodeWordList_length_le_of_forall (xs := F.map encodeCNF) (M := m) (by
      intro w hw; rw [List.mem_map] at hw; obtain ⟨ψ, hψ, rfl⟩ := hw; exact hFmax ψ hψ)
    rw [List.length_map] at h1
    have h2 : F.length * (2 * m + 2) ≤ (2 * M + 2) * (2 * m + 4) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  -- Show `aa96VarsProg.eval (encodeCNF φ) = encodeWordList (φ.vars.map natToBits)`.
  have hvars_eval : aa96VarsProg.eval (encodeCNF φ) = encodeWordList (φ.vars.map natToBits) := by
    unfold aa96VarsProg
    simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, encodeCNF,
      decodeWordList_encodeWordList, CNF.vars, List.map_flatMap, List.flatMap_map]
    congr 1
    apply List.flatMap_congr
    intro c _
    simp only [encodeClause, decodeWordList_encodeWordList, List.map_map]
    apply List.map_congr_left
    intro l _
    simp [encodeLit]
  have hclamp_eval : ((aa96ClampProg d c₀).eval (encodeCNF φ)).length = clampLen := by
    unfold aa96ClampProg
    simp only [WordProg.eval, List.length_append, unary_length, hlen]
    dsimp only [clampLen, M, r]
    ring
  -- Evaluate the outer `iterEval` by induction on `k ≤ φ.vars.length`.
  have houter :
      ∀ (k : Nat) (hk : k ≤ φ.vars.length) (F : List CNF),
        F.length < M →
        (∀ ψ ∈ F, (encodeCNF ψ).length ≤ m) →
        (∀ ψ ∈ F, ∀ u ∈ ψ.vars, u ∈ φ.vars.take k) →
        ((∃ ψ ∈ F, ψ.sat) ↔ φ.sat) →
        ∃ F_end : List CNF,
          iterEval (aa96OuterStepProg enumP d c₀).eval
            (encodeCNF φ) clampLen k (encodeWordList (F.map encodeCNF)) =
            encodeWordList (F_end.map encodeCNF) ∧
          (∀ ψ ∈ F_end, ∀ u, u ∉ ψ.vars) ∧
          ((∃ ψ ∈ F_end, ψ.sat) ↔ φ.sat) := by
    intro k
    induction k with
    | zero =>
      intro _ F hFcard hFmax hFvars hFsat
      refine ⟨F, ?_, ?_, hFsat⟩
      · simp only [iterEval]
        exact List.take_of_length_le (hclamp F (by omega) hFmax)
      · intro ψ hψ u hu
        have := hFvars ψ hψ u hu
        simp at this
    | succ k' ih =>
      intro hk F hFcard hFmax hFvars hFsat
      have hk'_lt : k' < φ.vars.length := by omega
      set v := φ.vars[k']'hk'_lt
      simp only [iterEval]
      set expF := F.flatMap fun ψ => [ψ.substVar v false, ψ.substVar v true]
      have hexp_len : expF.length ≤ 2 * M := by
        have hlen_e : ∀ L : List CNF,
            (L.flatMap fun ψ => [ψ.substVar v false, ψ.substVar v true]).length = 2 * L.length := by
          intro L
          induction L with
          | nil => simp
          | cons a as iha =>
            simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil]
            omega
        have := hlen_e F
        change expF.length = 2 * F.length at this
        omega
      have hexp_max : ∀ ψ ∈ expF, (encodeCNF ψ).length ≤ m := by
        intro ψ hψ
        rw [List.mem_flatMap] at hψ
        obtain ⟨χ, hχ, hmem⟩ := hψ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl
        · exact le_trans (CNF.encode_substVar_length_le χ v false) (hFmax χ hχ)
        · exact le_trans (CNF.encode_substVar_length_le χ v true) (hFmax χ hχ)
      have hv_get : (φ.vars.map natToBits).getD k' [] = natToBits v := by
        simp [List.getD, hk'_lt, v]
      have hstep_eval :
          (aa96OuterStepProg enumP d c₀).eval
            (pairWord (encodeCNF φ) (pairWord (unary k') (encodeWordList (F.map encodeCNF)))) =
          encodeWordList ((expandAndPrune candsFn r v F).map encodeCNF) := by
        unfold aa96OuterStepProg
        simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, unary_length, hlen,
          hvars_eval, decodeWordList_encodeWordList, hclamp_eval]
        rw [hv_get]
        have hexp_eq :
            encodeWordList ((F.map encodeCNF).flatMap fun x =>
              [cnfSubstVarProg.eval (pairWord (pairWord (natToBits v) [false]) x),
               cnfSubstVarProg.eval (pairWord (pairWord (natToBits v) [true]) x)]) =
            encodeWordList (expF.map encodeCNF) := by
          congr 1
          rw [List.flatMap_map, List.map_flatMap]
          apply List.flatMap_congr
          intro ψ _
          simp [cnfSubstVarProg_eval]
        rw [hexp_eq]
        refine iterEval_pruneStep_eq enumP _ r m clampLen hclamp candsFn rfl _ ?_ M expF
          hexp_len hexp_max
        intro j acc
        simp only [fstWord_pairWord, sndWord_pairWord, hlen]
        have hr_eq : unary (d * (Nat.log 2 m + 1)) ++ unary c₀ = unary r := by
          unfold unary
          rw [List.replicate_append_replicate]
        rw [hr_eq]
      rw [hstep_eval]
      obtain ⟨hcard', hmax', hvars', hsat'⟩ :=
        expandAndPrune_spec candsFn r m v F hvalid hFcard hFmax
      have htake_eq : (encodeWordList ((expandAndPrune candsFn r v F).map encodeCNF)).take clampLen =
          encodeWordList ((expandAndPrune candsFn r v F).map encodeCNF) :=
        List.take_of_length_le (hclamp _ (by omega) hmax')
      rw [htake_eq]
      have hvars_take : ∀ ψ ∈ expandAndPrune candsFn r v F, ∀ u ∈ ψ.vars, u ∈ φ.vars.take k' := by
        intro ψ hψ u hu
        obtain ⟨⟨χ, hχ, huχ⟩, hne⟩ := hvars' ψ hψ u hu
        have hmem := hFvars χ hχ u huχ
        rw [List.take_succ_eq_append_getElem hk'_lt, List.mem_append, List.mem_singleton] at hmem
        rcases hmem with h1 | h2
        · exact h1
        · exact False.elim (hne h2)
      exact ih (by omega) (expandAndPrune candsFn r v F) hcard' hmax' hvars_take
        (hsat'.symm.trans hFsat)
  -- Apply `houter` at `k = φ.vars.length` and `F = [φ]`.
  have hM_gt1 : 1 < M := by
    by_cases hr0 : r = 0
    · exfalso
      have hM1 : M = 1 := by simp [M, hr0]
      have hlen1 : ([φ]).length = 2 ^ (d * (Nat.log 2 m + 1) + c₀) := by
        simpa [M] using hM1.symm
      have ⟨hc_lt, hc_mem⟩ := hvalid [φ] hlen1 (fun ψ hψ => by
        simp only [List.mem_singleton] at hψ; subst hψ; exact le_of_eq hlen)
      have hc_pos : 1 ≤ (decodeWordList (enumP.eval (encodeWordList
          ((bitIndexedDisjs [φ] r).map encodeCNF)))).length :=
        List.length_pos_of_mem hc_mem
      have hc_lt' : (decodeWordList (enumP.eval (encodeWordList
          ((bitIndexedDisjs [φ] r).map encodeCNF)))).length < 1 := by
        simpa [M, hM1] using hc_lt
      omega
    · have hr1 : 1 ≤ r := by omega
      have hpow : 2 ^ 1 ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr1
      simp only [pow_one] at hpow
      dsimp only [M]
      omega
  obtain ⟨F_end, hFend_eq, hFend_novars, hFend_sat⟩ :=
    houter φ.vars.length (le_refl _) [φ] (by simpa using hM_gt1)
      (fun ψ hψ => by simp only [List.mem_singleton] at hψ; subst hψ; exact le_of_eq hlen)
      (fun ψ hψ u hu => by simp only [List.mem_singleton] at hψ; subst hψ; simpa using hu)
      (by simp)
  -- Unfold `aa96FrontierSatProg` and match with `hFend_eq`.
  apply Bool.eq_iff_iff.mpr
  rw [CNF.satBool_eq_true_iff]
  unfold aa96FrontierSatProg
  simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
    hvars_eval, hclamp_eval, decodeWordList_encodeWordList, List.length_map, unary_length]
  have hinit : encodeWordList [encodeCNF φ] = encodeWordList ([φ].map encodeCNF) := rfl
  rw [hinit, hFend_eq, decodeWordList_encodeWordList, wordToBool_singleton, List.any_eq_true]
  rw [← hFend_sat]
  constructor
  · rintro ⟨w, hw, heq⟩
    rw [List.mem_map] at hw
    obtain ⟨ψ, hψ, rfl⟩ := hw
    have hψ_nil : ψ = [] := by
      have : encodeCNF [] = encodeCNF ψ := by simpa using heq
      have hdec := congrArg decodeCNF this
      simpa using hdec.symm
    exact ⟨ψ, hψ, (CNF.sat_of_no_vars (hFend_novars ψ hψ)).mpr hψ_nil⟩
  · rintro ⟨ψ, hψ, hψsat⟩
    have hψ_nil : ψ = [] := (CNF.sat_of_no_vars (hFend_novars ψ hψ)).mp hψsat
    exact ⟨encodeCNF ψ, List.mem_map.mpr ⟨ψ, hψ, rfl⟩, by simp [hψ_nil]⟩

end PNP.AA96
